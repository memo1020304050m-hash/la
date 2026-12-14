"""
Smart Donation & Aid Distribution System
========================================
نظام التبرعات الذكي وتوزيع المساعدات  (Python + Streamlit + Plotly + SQLite)

التشغيل:   streamlit run app.py

خريطة الملف (كل شيء في ملف واحد ليسهل الرجوع إليه):
  1) الإعدادات والثوابت       -> Constants
  2) التحقق من المدخلات        -> Validators   (validate_*)
  3) قاعدة البيانات SQLite      -> Database     (SCHEMA, get_conn, transaction)
  4) الكلاسات                   -> Classes      (Person, Donor, Donation, Beneficiary,
                                               AI_System, AdvancedAI, Notification, Payment)
  5) الباركود Code 39          -> barcode_svg
  6) النظام                     -> DonationSystem  (كل العمليات: تبرع، توزيع، تقارير)
  7) الشكل CSS + مكونات       -> UI helpers
  8) الصفحات                   -> page_*
  9) القائمة الجانبية          -> st.navigation

الصور (اختيارية): مجلد assets/ بجانب الملف
  assets/categories/<Type>.jpg   صورة بانر لكل مجال (Medical, Food, ...)
  assets/uploads/                صور التبرعات المرفوعة من صفحة «تبرع جديد»
  وإذا لم تتوفر صورة تُعرض صورة افتراضية ملوّنة.

ملاحظات:
  * فحص الاحتيال = Rule-Based (قواعد وشروط) وليس ذكاء اصطناعي حقيقي.
  * الدفع والرسائل SMS = محاكاة تعليمية، لا تتم معاملة مالية ولا رسالة حقيقية.
"""
import base64
import csv
import hashlib
import hmac
import html
import io
import os
import random
import re
import secrets
import sqlite3
from contextlib import contextmanager
from datetime import date, datetime, timedelta
from urllib.parse import quote

import streamlit as st
import plotly.graph_objects as go

# =====================================================================
# 1) الثوابت  Constants
# =====================================================================
BASE_DIR = os.path.dirname(os.path.abspath(__file__))
DB_PATH = os.path.join(BASE_DIR, "data", "donations.db")
ASSETS_DIR = os.path.join(BASE_DIR, "assets")
CATEGORY_DIR = os.path.join(ASSETS_DIR, "categories")
UPLOAD_DIR = os.path.join(ASSETS_DIR, "uploads")
IMAGE_EXTS = (".jpg", ".jpeg", ".png", ".webp")
MAX_IMAGE_BYTES = 2 * 1024 * 1024   # أقصى حجم للصورة المرفوعة

BARCODE_START = 6866099865          # أول رقم تتبع
DEFAULT_SAFE_LIMIT = 10_000_000      # الحد الآمن الافتراضي: 10 مليون (المسؤول يعدله من الموقع)
DEFAULT_GOAL = 1_000_000            # هدف التبرعات الافتراضي (يتعدل من الإعدادات)

# قواعد تعليمية قابلة للتعديل (وليست تقييماً طبياً أو اجتماعياً حقيقياً)
CRITICAL_ABOVE = 20000              # أكبر من 20000  -> Critical
HIGH_ABOVE = 10000                  # أكبر من 10000  -> High  (وما عدا ذلك Normal)
AI_SYSTEM_LIMIT = 10_000_000         # AI_System::fraud  (10 مليون أو أكثر مشبوه)
FINANCIAL_RATIO = 0.7               # AdvancedAI: Financial وأكبر من 70% من الحد الآمن

CURRENCY = "د.ع"

# تسجيل الدخول: للمسؤول فقط (الزائر يتبرع ويتتبع دون حساب)
DEFAULT_ADMIN = "admin"
DEFAULT_ADMIN_PASSWORD = os.environ.get("ADMIN_PASSWORD", "admin123")   # غيّرها قبل أي استخدام حقيقي
PBKDF2_ROUNDS = 200_000             # كلفة التشفير (كل ما زادت صارت أبطأ على المخترق)

TYPES = {                           # المفتاح الإنجليزي : (العربي, ايموجي)
    "Medical": ("طبي", "🏥"),
    "Food": ("غذائي", "🍞"),
    "Education": ("تعليمي", "🎓"),
    "Financial": ("مالي", "💵"),
    "Emergency": ("طوارئ", "🚨"),
}
SUBTYPES = {                        # الأنواع الفرعية (تظهر عند الحاجة فقط)
    "Medical": ["الأدوية", "العمليات الجراحية", "العلاج الطارئ"],
    "Food": ["المواد الغذائية الأساسية", "السلال الغذائية الشهرية"],
}
PAYMENT_METHODS = ["Cash", "Visa", "ZainCash", "PayPal"]   # محاكاة

STATUS = {                          # الحالة : (العربي, اللون)
    "Pending": ("قيد الانتظار", "#F5B94A"),
    "Accepted": ("مقبول", "#3DD6C6"),
    "Partially Distributed": ("موزّع جزئياً", "#6C8CFF"),
    "Distributed": ("موزّع بالكامل", "#7BE495"),
    "Suspicious": ("مشبوه - قيد المراجعة", "#FF9F43"),
    "Blocked": ("محظور", "#FF6B81"),
    "Rejected": ("مرفوض", "#B0B7D6"),
}
RECEIVED = ("Accepted", "Partially Distributed", "Distributed")   # تُحسب ضمن "المستلم"
PROCESSING = ("Pending", "Accepted", "Partially Distributed")     # بانتظار التوزيع
PROBLEM = ("Suspicious", "Blocked", "Rejected")
TRANSITIONS = {                     # التغييرات اليدوية المسموحة للمسؤول
    "Pending": ["Accepted", "Rejected"],
    "Suspicious": ["Accepted", "Blocked", "Rejected"],
    "Accepted": ["Rejected"],       # فقط إذا لم يجرِ عليه توزيع
}
PRIORITY_AR = {"Critical": "حرجة", "High": "عالية", "Normal": "عادية"}
PRIORITY_RANK = {"Critical": 3, "High": 2, "Normal": 1}

NEED_LEVELS = {"Low": ("منخفض", 1), "Medium": ("متوسط", 2), "High": ("عالٍ", 3)}
BEN_STATUS = {"Waiting": "بانتظار المساعدة", "Received": "استلم مساعدة", "Inactive": "غير فعّال"}
BEN_PRIORITY_AR = {"Urgent": "عاجلة", "High": "عالية", "Normal": "عادية"}

# عناوين البانر لكل مجال (للعرض فقط) وألوان الصورة الافتراضية
TYPE_BANNER = {"Medical": "الصحة والطب", "Food": "السلال الغذائية", "Education": "الدعم التعليمي",
               "Financial": "الصدقات والدعم المالي", "Emergency": "الإغاثة والطوارئ"}
TYPE_COLORS = {"Medical": ("#1D6FA5", "#3DD6C6"), "Food": ("#B8741A", "#F5B94A"),
               "Education": ("#3B55E6", "#6C8CFF"), "Financial": ("#2A8C5A", "#7BE495"),
               "Emergency": ("#B3394D", "#FF8A9B")}

PALETTE = ["#6C8CFF", "#3DD6C6", "#F5B94A", "#FF6B81", "#B58CFF", "#7BE495"]


def _ensure_theme_config():
    """ينشئ .streamlit/config.toml (ثيم داكن) إن لم يكن موجوداً، ويُفعَّل عند التشغيل القادم."""
    path = os.path.join(BASE_DIR, ".streamlit", "config.toml")
    if os.path.exists(path):
        return
    try:
        os.makedirs(os.path.dirname(path), exist_ok=True)
        with open(path, "w", encoding="utf-8") as f:
            f.write('[theme]\nbase = "dark"\nprimaryColor = "#6C8CFF"\n'
                    'backgroundColor = "#0B1437"\nsecondaryBackgroundColor = "#141E4D"\n'
                    'textColor = "#F2F5FF"\n\n[browser]\ngatherUsageStats = false\n')
    except OSError:
        pass


_ensure_theme_config()

st.set_page_config(page_title="Smart Donation", page_icon="💙", layout="wide",
                   initial_sidebar_state="expanded")


# =====================================================================
# 2) التحقق من المدخلات  Validators
# =====================================================================
class ValidationError(Exception):
    """خطأ مفهوم للمستخدم (رسالة عربية تُعرض في الموقع)."""


def clean(text):
    return " ".join(str(text or "").split())


def validate_name(name):
    name = clean(name)
    if len(name) < 3:
        raise ValidationError("يجب أن يكون الاسم 3 أحرف على الأقل.")
    if len(name) > 60:
        raise ValidationError("الاسم طويل جداً (الحد الأقصى 60 حرفاً).")
    if not re.fullmatch(r"[A-Za-z؀-ۿ ]+", name):
        raise ValidationError("يجب أن يحتوي الاسم على أحرف فقط (دون أرقام أو رموز).")
    return name


def validate_national_id(value):
    value = clean(value)
    if not re.fullmatch(r"\d{5,20}", value):
        raise ValidationError("يجب أن يتكون رقم التعريف من أرقام فقط (من 5 إلى 20 رقماً).")
    return value


def validate_phone(value, required=True):
    value = re.sub(r"[ \-()]", "", str(value or ""))
    if not value:
        if required:
            raise ValidationError("رقم الهاتف مطلوب.")
        return ""
    if not re.fullmatch(r"\+?\d{10,15}", value):
        raise ValidationError("رقم الهاتف غير صحيح (أرقام فقط، من 10 إلى 15 رقم).")
    return value


def validate_email(value):
    value = clean(value)
    if not value:
        return ""
    if not re.fullmatch(r"[^@\s]+@[^@\s]+\.[^@\s]+", value):
        raise ValidationError("البريد الإلكتروني غير صحيح.")
    return value


def validate_amount(value):
    try:
        number = float(value)
    except (TypeError, ValueError):
        raise ValidationError("يجب أن يكون المبلغ رقماً.")
    if number != int(number):
        raise ValidationError("يجب أن يكون المبلغ عدداً صحيحاً (دون كسور).")
    number = int(number)
    if number <= 0:
        raise ValidationError("يجب أن يكون المبلغ أكبر من صفر (المبلغ السالب مرفوض).")
    if number > 1_000_000_000:
        raise ValidationError("المبلغ كبير جداً.")
    return number


def validate_username(value):
    value = clean(value)
    if not re.fullmatch(r"[A-Za-z0-9_]{3,30}", value):
        raise ValidationError("اسم المستخدم من 3 إلى 30 حرفاً إنجليزياً أو أرقاماً أو _ دون مسافات.")
    return value


def validate_password(value):
    value = str(value or "")
    if len(value) < 6:
        raise ValidationError("يجب أن تكون كلمة المرور 6 أحرف على الأقل.")
    if len(value) > 100:
        raise ValidationError("كلمة المرور طويلة جداً.")
    return value


def hash_password(password, salt):
    """نخزّن قيمة الـ hash فقط وليس كلمة المرور نفسها. والـ salt يجعل الكلمة نفسها تعطي hash مختلفاً لكل مستخدم."""
    return hashlib.pbkdf2_hmac("sha256", password.encode("utf-8"), bytes.fromhex(salt), PBKDF2_ROUNDS).hex()


def validate_barcode(value):
    value = clean(value)
    if not re.fullmatch(r"\d{10,12}", value):
        raise ValidationError("يجب أن يتكون رقم التتبع من أرقام فقط (10 أرقام تقريباً).")
    return int(value)


# =====================================================================
# 3) قاعدة البيانات  Database (SQLite)
# =====================================================================
SCHEMA = """
CREATE TABLE IF NOT EXISTS donors(
    id          INTEGER PRIMARY KEY AUTOINCREMENT,
    national_id TEXT NOT NULL UNIQUE,
    name        TEXT NOT NULL,
    phone       TEXT NOT NULL,
    email       TEXT,
    is_demo     INTEGER NOT NULL DEFAULT 0,
    created_at  TEXT NOT NULL
);
CREATE TABLE IF NOT EXISTS donations(
    id                INTEGER PRIMARY KEY AUTOINCREMENT,
    barcode           INTEGER NOT NULL UNIQUE,
    donor_id          INTEGER NOT NULL REFERENCES donors(id),
    amount            INTEGER NOT NULL CHECK(amount > 0),
    type              TEXT NOT NULL,
    subtype           TEXT,
    payment_method    TEXT NOT NULL,
    notes             TEXT,
    priority          TEXT NOT NULL,
    status            TEXT NOT NULL,
    suspicious_reason TEXT,
    is_demo           INTEGER NOT NULL DEFAULT 0,
    created_at        TEXT NOT NULL,
    image_path        TEXT
);
CREATE TABLE IF NOT EXISTS beneficiaries(
    id          INTEGER PRIMARY KEY AUTOINCREMENT,
    national_id TEXT NOT NULL UNIQUE,
    name        TEXT NOT NULL,
    phone       TEXT,
    need_type   TEXT NOT NULL,
    need_level  TEXT NOT NULL,
    family_size INTEGER NOT NULL DEFAULT 1,
    priority    TEXT NOT NULL,
    status      TEXT NOT NULL DEFAULT 'Waiting',
    is_demo     INTEGER NOT NULL DEFAULT 0,
    created_at  TEXT NOT NULL
);
CREATE TABLE IF NOT EXISTS distributions(
    id             INTEGER PRIMARY KEY AUTOINCREMENT,
    donation_id    INTEGER NOT NULL REFERENCES donations(id),
    beneficiary_id INTEGER NOT NULL REFERENCES beneficiaries(id),
    amount         INTEGER NOT NULL CHECK(amount > 0),
    note           TEXT,
    created_at     TEXT NOT NULL
);
CREATE TABLE IF NOT EXISTS tracking_history(
    id          INTEGER PRIMARY KEY AUTOINCREMENT,
    donation_id INTEGER NOT NULL REFERENCES donations(id),
    event       TEXT NOT NULL,
    details     TEXT,
    created_at  TEXT NOT NULL
);
CREATE TABLE IF NOT EXISTS payments(
    id          INTEGER PRIMARY KEY AUTOINCREMENT,
    donation_id INTEGER NOT NULL REFERENCES donations(id),
    method      TEXT NOT NULL,
    amount      INTEGER NOT NULL,
    status      TEXT NOT NULL,
    simulated   INTEGER NOT NULL DEFAULT 1,
    created_at  TEXT NOT NULL
);
CREATE TABLE IF NOT EXISTS notifications(
    id          INTEGER PRIMARY KEY AUTOINCREMENT,
    donation_id INTEGER REFERENCES donations(id),
    phone       TEXT,
    message     TEXT NOT NULL,
    simulated   INTEGER NOT NULL DEFAULT 1,
    created_at  TEXT NOT NULL
);
CREATE TABLE IF NOT EXISTS users(
    id            INTEGER PRIMARY KEY AUTOINCREMENT,
    username      TEXT NOT NULL UNIQUE,
    password_hash TEXT NOT NULL,
    salt          TEXT NOT NULL,
    role          TEXT NOT NULL CHECK(role IN ('admin','donor')),
    donor_id      INTEGER REFERENCES donors(id),
    created_at    TEXT NOT NULL
);
CREATE TABLE IF NOT EXISTS settings(
    key   TEXT PRIMARY KEY,
    value TEXT NOT NULL
);
CREATE INDEX IF NOT EXISTS idx_donations_donor ON donations(donor_id);
CREATE INDEX IF NOT EXISTS idx_tracking_donation ON tracking_history(donation_id);
CREATE INDEX IF NOT EXISTS idx_dist_donation ON distributions(donation_id);
"""


@contextmanager
def get_conn():
    """يفتح اتصالاً بقاعدة البيانات ويغلقه تلقائياً."""
    os.makedirs(os.path.dirname(DB_PATH), exist_ok=True)
    conn = sqlite3.connect(DB_PATH, timeout=10, isolation_level=None)  # None = نتحكم بالـ transaction يدوياً
    conn.row_factory = sqlite3.Row
    conn.execute("PRAGMA foreign_keys = ON")
    try:
        yield conn
    finally:
        conn.close()


@contextmanager
def transaction(conn):
    """كل ما داخل الـ with يُنفَّذ بالكامل أو لا يُنفَّذ إطلاقاً (COMMIT أو ROLLBACK)."""
    conn.execute("BEGIN IMMEDIATE")
    try:
        yield
    except BaseException:
        conn.execute("ROLLBACK")
        raise
    else:
        conn.execute("COMMIT")


def init_db():
    with get_conn() as conn:
        conn.executescript(SCHEMA)
        # قواعد البيانات الأقدم ليس فيها عمود الصورة: نضيفه مرة واحدة
        cols = [r["name"] for r in conn.execute("PRAGMA table_info(donations)")]
        if "image_path" not in cols:
            conn.execute("ALTER TABLE donations ADD COLUMN image_path TEXT")


def now_str():
    return datetime.now().strftime("%Y-%m-%d %H:%M:%S")


def get_setting(conn, key, default):
    row = conn.execute("SELECT value FROM settings WHERE key=?", (key,)).fetchone()
    return row["value"] if row else default


def set_setting(conn, key, value):
    conn.execute("INSERT INTO settings(key,value) VALUES(?,?) "
                 "ON CONFLICT(key) DO UPDATE SET value=excluded.value", (key, str(value)))


# =====================================================================
# 4) الكلاسات  Classes
# =====================================================================
class Person:
    """الأصل: اسم + رقم تعريف + هاتف."""

    def __init__(self, name, national_id, phone=""):
        self.name = name
        self.national_id = national_id
        self.phone = phone

    def display(self):
        return f"{self.name} ({self.national_id})"


class Donor(Person):
    """المتبرع يرث من Person ويضيف البريد الإلكتروني."""

    def __init__(self, name, national_id, phone, email=""):
        super().__init__(name, national_id, phone)
        self.email = email

    @classmethod
    def create(cls, name, national_id, phone, email=""):
        """يتحقق من كل شيء قبل إرجاع الكائن."""
        return cls(validate_name(name), validate_national_id(national_id),
                   validate_phone(phone), validate_email(email))


class Beneficiary(Person):
    """المستفيد. evaluate() = تقييم الأولوية، لكنه الآن يعتمد على بيانات الاحتياج وليس على المبلغ.
    القواعد: نقاط الاحتياج + طبي/طارئ + حجم الأسرة."""

    def __init__(self, name, national_id, phone, need_type, need_level, family_size):
        super().__init__(name, national_id, phone)
        self.need_type = need_type
        self.need_level = need_level
        self.family_size = family_size

    @classmethod
    def create(cls, name, national_id, phone, need_type, need_level, family_size):
        if need_type not in TYPES:
            raise ValidationError("نوع الاحتياج غير صحيح.")
        if need_level not in NEED_LEVELS:
            raise ValidationError("مستوى الاحتياج غير صحيح.")
        try:
            family_size = int(family_size)
        except (TypeError, ValueError):
            raise ValidationError("يجب أن يكون عدد أفراد الأسرة رقماً.")
        if not 1 <= family_size <= 30:
            raise ValidationError("عدد أفراد الأسرة من 1 إلى 30.")
        return cls(validate_name(name), validate_national_id(national_id),
                   validate_phone(phone, required=False), need_type, need_level, family_size)

    def evaluate(self):
        """يُرجع (الأولوية, النقاط, الأسباب). القواعد بسيطة وقابلة للشرح:
        مستوى الاحتياج (1-3) + 1 إذا طبي/طوارئ + 1 إذا كانت الأسرة 6 أفراد أو أكثر."""
        label, score = NEED_LEVELS[self.need_level]
        reasons = [f"مستوى الاحتياج {label}: +{score}"]
        if self.need_type in ("Medical", "Emergency"):
            score += 1
            reasons.append("احتياج طبي/طارئ: +1")
        if self.family_size >= 6:
            score += 1
            reasons.append("أسرة 6 أفراد أو أكثر: +1")
        priority = "Urgent" if score >= 4 else "High" if score == 3 else "Normal"
        return priority, score, reasons


class Donation:
    """قواعد التبرع: الأولوية والتحقق من النوع."""

    @staticmethod
    def set_priority(amount):
        """set_priority(): >20000 Critical ، >10000 High ، وغير ذلك Normal."""
        if amount > CRITICAL_ABOVE:
            return "Critical"
        if amount > HIGH_ABOVE:
            return "High"
        return "Normal"

    @staticmethod
    def check_type(dtype, subtype):
        if dtype not in TYPES:
            raise ValidationError("نوع التبرع غير صحيح.")
        options = SUBTYPES.get(dtype)
        if options:
            if subtype not in options:
                raise ValidationError("اختر النوع الفرعي المناسب لنوع التبرع.")
            return subtype
        return None


class AI_System:
    """fraud(): المبلغ 10 مليون أو أكثر؟ (فحص بسيط قائم على شرط وليس ذكاءً اصطناعياً حقيقياً)."""

    @staticmethod
    def fraud(amount):
        return amount >= AI_SYSTEM_LIMIT


class AdvancedAI:
    """detect(): يعتمد على الحد الآمن + المبلغ + النوع. Rule-Based Fraud Detection.
    (شروط برمجية وليس ذكاء اصطناعي)."""

    def __init__(self, safe_limit):
        self.safe_limit = safe_limit

    def detect(self, amount, dtype):
        reasons = []
        if amount >= self.safe_limit:
            reasons.append(f"المبلغ ({amount:,}) يساوي الحد الآمن ({self.safe_limit:,}) أو أكثر.")
        if dtype == "Financial" and amount >= self.safe_limit * FINANCIAL_RATIO:
            reasons.append(f"تبرع مالي يساوي أو أكبر من {int(FINANCIAL_RATIO * 100)}% من الحد الآمن "
                           f"({int(self.safe_limit * FINANCIAL_RATIO):,}).")
        return reasons


def check_donation(amount, dtype, safe_limit):
    """يشغّل الفحصين معاً ويجمع كل الأسباب،
    فلا تسقط أي قاعدة."""
    reasons = AdvancedAI(safe_limit).detect(amount, dtype)
    if AI_System.fraud(amount):
        reasons.append(f"المبلغ {AI_SYSTEM_LIMIT:,} أو أكثر (قاعدة AI_System).")
    return bool(reasons), reasons


class Notification:
    """send_sms(): محاكاة فقط. نخزّن الرسالة في جدول notifications ونعرضها في الموقع."""

    @staticmethod
    def send_sms(conn, donation_id, phone, message, at):
        conn.execute("INSERT INTO notifications(donation_id,phone,message,simulated,created_at) "
                     "VALUES(?,?,?,1,?)", (donation_id, phone, message, at))


class Payment:
    """record(): نسجّل طريقة الدفع كمحاكاة (لا توجد بوابة دفع حقيقية)."""

    @staticmethod
    def record(conn, donation_id, method, amount, on_hold, at):
        status = "محاكاة - معلّق (قيد المراجعة)" if on_hold else "محاكاة - مدفوع"
        conn.execute("INSERT INTO payments(donation_id,method,amount,status,simulated,created_at) "
                     "VALUES(?,?,?,?,1,?)", (donation_id, method, amount, status, at))
        return status


# =====================================================================
# 5) الباركود  Code 39  (رسم SVG بدون مكتبات)
# =====================================================================
# كل رمز = 9 عناصر (خط، فراغ، خط، ...)  n = رفيع ، w = عريض
CODE39 = {
    "0": "nnnwwnwnn", "1": "wnnwnnnnw", "2": "nnwwnnnnw", "3": "wnwwnnnnn",
    "4": "nnnwwnnnw", "5": "wnnwwnnnn", "6": "nnwwwnnnn", "7": "nnnwnnwnw",
    "8": "wnnwnnwnn", "9": "nnwwnnwnn", "*": "nwnnwnwnn",
}


def barcode_svg(code, narrow=2, height=64):
    """يرسم باركود Code 39 يمكن قراءته غالباً بتطبيقات مسح الباركود من الشاشة."""
    text = "*" + str(code) + "*"
    x, rects = 14, []
    for ch in text:
        for i, el in enumerate(CODE39[ch]):
            w = narrow * 3 if el == "w" else narrow
            if i % 2 == 0:                       # الأعمدة الزوجية = خط أسود
                rects.append(f'<rect x="{x}" y="10" width="{w}" height="{height}" fill="#000"/>')
            x += w
        x += narrow                              # فراغ بين الرموز
    width = x + 14 - narrow
    total_h = height + 40
    return (f'<div class="bc-box"><svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {width} {total_h}" '
            f'style="max-width:100%;height:auto" role="img" aria-label="barcode {code}">'
            f'<rect width="{width}" height="{total_h}" rx="12" fill="#fff"/>{"".join(rects)}'
            f'<text x="{width / 2}" y="{height + 31}" text-anchor="middle" font-family="monospace" '
            f'font-size="18" fill="#000">{code}</text></svg></div>')


# =====================================================================
# 6) النظام  DonationSystem  (كل عمليات النظام مع قاعدة البيانات)
# =====================================================================
def _demo_sql(include_demo, alias=""):
    return "" if include_demo else f" AND {alias}is_demo = 0"


class DonationSystem:

    # ---------------- الإعدادات ----------------
    def get_safe_limit(self):
        with get_conn() as c:
            return int(get_setting(c, "safe_limit", DEFAULT_SAFE_LIMIT))

    def set_safe_limit(self, value):
        value = validate_amount(value)
        with get_conn() as c:
            set_setting(c, "safe_limit", value)
        return value

    def get_goal(self):
        with get_conn() as c:
            return int(get_setting(c, "goal", DEFAULT_GOAL))

    def set_goal(self, value):
        value = validate_amount(value)
        with get_conn() as c:
            set_setting(c, "goal", value)
        return value

    # ---------------- المتبرعون ----------------
    def add_donor(self, name, national_id, phone, email="", is_demo=False, created_at=None):
        donor = Donor.create(name, national_id, phone, email)
        with get_conn() as c:
            with transaction(c):
                if c.execute("SELECT 1 FROM donors WHERE national_id=?", (donor.national_id,)).fetchone():
                    raise ValidationError("رقم التعريف هذا مسجل سابقاً لمتبرع آخر.")
                cur = c.execute("INSERT INTO donors(national_id,name,phone,email,is_demo,created_at) "
                                "VALUES(?,?,?,?,?,?)",
                                (donor.national_id, donor.name, donor.phone, donor.email,
                                 int(is_demo), created_at or now_str()))
                return cur.lastrowid

    def list_donors(self, search="", include_demo=True):
        sql = ("SELECT d.*, (SELECT COUNT(*) FROM donations x WHERE x.donor_id=d.id) AS donations_count, "
               "(SELECT COALESCE(SUM(amount),0) FROM donations x WHERE x.donor_id=d.id "
               "AND x.status IN ('Accepted','Partially Distributed','Distributed')) AS total_amount "
               "FROM donors d WHERE 1=1" + _demo_sql(include_demo, "d."))
        params = []
        search = clean(search)
        if search:
            sql += " AND (d.name LIKE ? OR d.national_id LIKE ?)"
            params += [f"%{search}%", f"%{search}%"]
        sql += " ORDER BY d.id DESC"
        with get_conn() as c:
            return [dict(r) for r in c.execute(sql, params)]

    # ---------------- المستخدمين (تسجيل الدخول) ----------------
    def create_user(self, username, password, role, donor_id=None):
        username = validate_username(username)
        password = validate_password(password)
        salt = secrets.token_hex(16)
        try:
            with get_conn() as c:
                with transaction(c):
                    c.execute("INSERT INTO users(username,password_hash,salt,role,donor_id,created_at) "
                              "VALUES(?,?,?,?,?,?)",
                              (username, hash_password(password, salt), salt, role, donor_id, now_str()))
        except sqlite3.IntegrityError:
            raise ValidationError("اسم المستخدم هذا مستخدم سابقاً.")

    def ensure_admin(self):
        """إذا لم يوجد أي مستخدم ننشئ حساب المسؤول الافتراضي."""
        with get_conn() as c:
            n = c.execute("SELECT COUNT(*) AS n FROM users").fetchone()["n"]
        if n == 0:
            self.create_user(DEFAULT_ADMIN, DEFAULT_ADMIN_PASSWORD, "admin")

    def login(self, username, password):
        """يُرجع بيانات المستخدم إن صحّت، وإلا يُرجع خطأً عاماً واحداً (لا نكشف هل الاسم موجود)."""
        with get_conn() as c:
            row = c.execute("SELECT * FROM users WHERE username=?", (clean(username),)).fetchone()
        ok = False
        if row:
            ok = hmac.compare_digest(hash_password(str(password or ""), row["salt"]), row["password_hash"])
        if not ok:
            raise ValidationError("اسم المستخدم أو كلمة المرور غير صحيحة.")
        return {"id": row["id"], "username": row["username"], "role": row["role"], "donor_id": row["donor_id"]}

    def default_admin_unchanged(self):
        """True إذا كان المسؤول ما يزال بكلمة المرور الافتراضية (للتنبيه)."""
        try:
            self.login(DEFAULT_ADMIN, DEFAULT_ADMIN_PASSWORD)
            return True
        except ValidationError:
            return False

    def get_or_create_donor(self, name, national_id, phone, email=""):
        """متبرع من الواجهة العامة: إن كان رقم التعريف مسجلاً سابقاً نستخدمه (بشرط تطابق الهاتف)، وإلا نسجله."""
        donor = Donor.create(name, national_id, phone, email)
        with get_conn() as c:
            row = c.execute("SELECT * FROM donors WHERE national_id=? AND is_demo=0", (donor.national_id,)).fetchone()
        if row:
            if row["phone"] != donor.phone:
                raise ValidationError("رقم التعريف مسجل برقم هاتف مختلف.")
            return row["id"]
        return self.add_donor(name, national_id, phone, email)

    def get_donor(self, donor_id):
        with get_conn() as c:
            row = c.execute("SELECT * FROM donors WHERE id=?", (donor_id,)).fetchone()
            return dict(row) if row else None

    # ---------------- التبرعات ----------------
    def _next_barcode(self, conn):
        """يُستدعى داخل transaction. يُخزَّن الرقم في الإعدادات كي لا يتكرر حتى لو حُذفت البيانات التجريبية."""
        last = int(get_setting(conn, "last_barcode", BARCODE_START - 1))
        row = conn.execute("SELECT MAX(barcode) AS m FROM donations").fetchone()
        if row["m"] and row["m"] > last:
            last = row["m"]
        nxt = last + 1
        set_setting(conn, "last_barcode", nxt)
        return nxt

    def _log(self, conn, donation_id, event, details="", at=None):
        conn.execute("INSERT INTO tracking_history(donation_id,event,details,created_at) VALUES(?,?,?,?)",
                     (donation_id, event, details, at or now_str()))

    def add_donation(self, donor_id, amount, dtype, subtype, method, notes="",
                     is_demo=False, created_at=None, image_path=None):
        """يسجّل التبرع بكل خطواته داخل transaction واحدة."""
        amount = validate_amount(amount)
        subtype = Donation.check_type(dtype, subtype)
        if method not in PAYMENT_METHODS:
            raise ValidationError("طريقة الدفع غير صحيحة.")
        notes = clean(notes)
        if len(notes) > 300:
            raise ValidationError("الملاحظات طويلة (الحد الأقصى 300 حرف).")
        at = created_at or now_str()

        with get_conn() as c:
            with transaction(c):
                donor = c.execute("SELECT * FROM donors WHERE id=?", (donor_id,)).fetchone()
                if not donor:
                    raise ValidationError("اختر متبرعاً مسجلاً.")
                if donor["is_demo"] and not is_demo:
                    raise ValidationError("هذا متبرع تجريبي، ولا يمكن تسجيل تبرع حقيقي له.")
                safe_limit = int(get_setting(c, "safe_limit", DEFAULT_SAFE_LIMIT))

                barcode = self._next_barcode(c)                              # (1) رقم تتبع فريد
                priority = Donation.set_priority(amount)                     # (2) الأولوية
                cur = c.execute(
                    "INSERT INTO donations(barcode,donor_id,amount,type,subtype,payment_method,notes,"
                    "priority,status,is_demo,created_at,image_path) VALUES(?,?,?,?,?,?,?,?,?,?,?,?)",
                    (barcode, donor_id, amount, dtype, subtype, method, notes, priority,
                     "Pending", int(is_demo), at, image_path))
                did = cur.lastrowid
                self._log(c, did, "تم إنشاء التبرع", f"{TYPES[dtype][0]} - {amount:,} {CURRENCY}", at)
                self._log(c, did, "تم توليد رقم التتبع (الباركود)", str(barcode), at)

                suspicious, reasons = check_donation(amount, dtype, safe_limit)   # (3) الفحص
                pay_status = Payment.record(c, did, method, amount, suspicious, at)
                self._log(c, did, "تم تسجيل الدفع (محاكاة)", f"{method} - {pay_status}", at)
                self._log(c, did, "تم فحص التبرع (Rule-Based)",
                          "تم اكتشاف اشتباه" if suspicious else "لا توجد مؤشرات اشتباه", at)

                if suspicious:                                               # (4) تحديد الحالة
                    status, reason = "Suspicious", " | ".join(reasons)
                    self._log(c, did, "وُضع التبرع قيد المراجعة", reason, at)
                else:
                    status, reason = "Accepted", None
                    self._log(c, did, "تم قبول التبرع", "", at)
                c.execute("UPDATE donations SET status=?, suspicious_reason=? WHERE id=?",
                          (status, reason, did))

                sms = [f"شكراً {donor['name']}، تم تسجيل تبرعك برقم التتبع {barcode}."]
                sms.append("تبرعك قيد المراجعة من الإدارة." if suspicious else "تم قبول تبرعك. شكراً لك.")
                for text in sms:
                    Notification.send_sms(c, did, donor["phone"], text, at)

        return {"id": did, "barcode": barcode, "status": status, "priority": priority,
                "suspicious": suspicious, "reasons": reasons, "donor_name": donor["name"],
                "amount": amount, "type": dtype, "subtype": subtype, "payment_method": method,
                "payment_status": pay_status, "sms": sms, "created_at": at}

    _SORTS = {"date": "d.id", "amount": "d.amount", "status": "d.status", "donor": "p.name",
              "priority": "CASE d.priority WHEN 'Critical' THEN 3 WHEN 'High' THEN 2 ELSE 1 END"}

    def list_donations(self, search="", dtype=None, status=None, donor_id=None,
                       sort="date", descending=True, include_demo=True, only_status=None):
        sql = ("SELECT d.*, p.name AS donor_name, "
               "COALESCE((SELECT SUM(amount) FROM distributions x WHERE x.donation_id=d.id),0) AS distributed "
               "FROM donations d JOIN donors p ON p.id=d.donor_id WHERE 1=1" + _demo_sql(include_demo, "d."))
        params = []
        search = clean(search)
        if search:
            sql += " AND (CAST(d.barcode AS TEXT) LIKE ? OR p.name LIKE ? OR d.notes LIKE ?)"
            params += [f"%{search}%"] * 3
        if dtype:
            sql += " AND d.type = ?"
            params.append(dtype)
        if status:
            sql += " AND d.status = ?"
            params.append(status)
        if only_status:
            sql += " AND d.status IN (%s)" % ",".join("?" * len(only_status))
            params += list(only_status)
        if donor_id:
            sql += " AND d.donor_id = ?"
            params.append(donor_id)
        sql += f" ORDER BY {self._SORTS.get(sort, 'd.id')} {'DESC' if descending else 'ASC'}, d.id DESC"
        with get_conn() as c:
            rows = [dict(r) for r in c.execute(sql, params)]
        for r in rows:
            r["remaining"] = r["amount"] - r["distributed"]
        return rows

    def get_donation(self, donation_id=None, barcode=None):
        sql = ("SELECT d.*, p.name AS donor_name, p.phone AS donor_phone, p.national_id AS donor_national_id, "
               "COALESCE((SELECT SUM(amount) FROM distributions x WHERE x.donation_id=d.id),0) AS distributed "
               "FROM donations d JOIN donors p ON p.id=d.donor_id WHERE ")
        with get_conn() as c:
            if barcode is not None:
                row = c.execute(sql + "d.barcode=?", (barcode,)).fetchone()
            else:
                row = c.execute(sql + "d.id=?", (donation_id,)).fetchone()
        if not row:
            return None
        row = dict(row)
        row["remaining"] = row["amount"] - row["distributed"]
        return row

    def history(self, donation_id):
        """سجل التتبع لهذا التبرع فقط، مرتب زمنياً."""
        with get_conn() as c:
            return [dict(r) for r in c.execute(
                "SELECT * FROM tracking_history WHERE donation_id=? ORDER BY id ASC", (donation_id,))]

    def donation_distributions(self, donation_id):
        with get_conn() as c:
            return [dict(r) for r in c.execute(
                "SELECT x.*, b.name AS beneficiary_name FROM distributions x "
                "JOIN beneficiaries b ON b.id=x.beneficiary_id WHERE x.donation_id=? ORDER BY x.id",
                (donation_id,))]

    def payments_of(self, donation_id):
        with get_conn() as c:
            return [dict(r) for r in c.execute("SELECT * FROM payments WHERE donation_id=?", (donation_id,))]

    def change_status(self, donation_id, new_status, note=""):
        """تغيير الحالة بيد المسؤول، مع قواعد واضحة للانتقال."""
        note = clean(note)
        with get_conn() as c:
            with transaction(c):
                don = c.execute("SELECT d.*, p.phone AS phone FROM donations d "
                                "JOIN donors p ON p.id=d.donor_id WHERE d.id=?", (donation_id,)).fetchone()
                if not don:
                    raise ValidationError("التبرع غير موجود.")
                allowed = TRANSITIONS.get(don["status"], [])
                if new_status not in allowed:
                    raise ValidationError(f"لا يمكن نقل التبرع من «{STATUS[don['status']][0]}» "
                                          f"إلى «{STATUS.get(new_status, (new_status,))[0]}».")
                if new_status == "Rejected":
                    done = c.execute("SELECT COALESCE(SUM(amount),0) AS s FROM distributions "
                                     "WHERE donation_id=?", (donation_id,)).fetchone()["s"]
                    if done > 0:
                        raise ValidationError("لا يمكن رفض تبرع جرى عليه توزيع.")
                c.execute("UPDATE donations SET status=? WHERE id=?", (new_status, donation_id))
                if new_status == "Accepted":
                    c.execute("UPDATE payments SET status=? WHERE donation_id=?",
                              ("محاكاة - مدفوع", donation_id))
                    msg = "تم قبول تبرعك بعد المراجعة. شكراً لك."
                else:
                    c.execute("UPDATE payments SET status=? WHERE donation_id=?",
                              ("محاكاة - ملغي", donation_id))
                    msg = "للأسف لم يتم قبول تبرعك بعد المراجعة."
                self._log(c, donation_id,
                          f"المسؤول غيّر الحالة: {STATUS[don['status']][0]} ← {STATUS[new_status][0]}",
                          note)
                Notification.send_sms(c, donation_id, don["phone"], msg, now_str())

    # ---------------- المستفيدون ----------------
    def add_beneficiary(self, name, national_id, phone, need_type, need_level, family_size,
                        is_demo=False, created_at=None):
        ben = Beneficiary.create(name, national_id, phone, need_type, need_level, family_size)
        priority, _, _ = ben.evaluate()
        with get_conn() as c:
            with transaction(c):
                if c.execute("SELECT 1 FROM beneficiaries WHERE national_id=?", (ben.national_id,)).fetchone():
                    raise ValidationError("رقم التعريف هذا مسجل سابقاً لمستفيد آخر.")
                cur = c.execute(
                    "INSERT INTO beneficiaries(national_id,name,phone,need_type,need_level,family_size,"
                    "priority,status,is_demo,created_at) VALUES(?,?,?,?,?,?,?,?,?,?)",
                    (ben.national_id, ben.name, ben.phone, need_type, need_level, ben.family_size,
                     priority, "Waiting", int(is_demo), created_at or now_str()))
                return cur.lastrowid

    def list_beneficiaries(self, search="", include_demo=True, need_type=None):
        sql = ("SELECT b.*, COALESCE((SELECT SUM(amount) FROM distributions x WHERE x.beneficiary_id=b.id),0) "
               "AS received_total FROM beneficiaries b WHERE 1=1" + _demo_sql(include_demo, "b."))
        params = []
        search = clean(search)
        if search:
            sql += " AND (b.name LIKE ? OR b.national_id LIKE ?)"
            params += [f"%{search}%"] * 2
        if need_type:
            sql += " AND b.need_type=?"
            params.append(need_type)
        sql += (" ORDER BY CASE b.priority WHEN 'Urgent' THEN 3 WHEN 'High' THEN 2 ELSE 1 END DESC, b.id DESC")
        with get_conn() as c:
            return [dict(r) for r in c.execute(sql, params)]

    def get_beneficiary(self, ben_id):
        with get_conn() as c:
            row = c.execute("SELECT * FROM beneficiaries WHERE id=?", (ben_id,)).fetchone()
            return dict(row) if row else None

    def beneficiary_distributions(self, ben_id):
        with get_conn() as c:
            return [dict(r) for r in c.execute(
                "SELECT x.*, d.barcode, d.type, d.subtype FROM distributions x "
                "JOIN donations d ON d.id=x.donation_id WHERE x.beneficiary_id=? ORDER BY x.id DESC",
                (ben_id,))]

    def set_beneficiary_status(self, ben_id, status):
        """يدوياً فقط: بانتظار أو غير فعّال. وتصبح حالة «استلم» فقط عن طريق تسجيل توزيع."""
        if status not in ("Waiting", "Inactive"):
            raise ValidationError("الحالة اليدوية: بانتظار أو غير فعّال فقط.")
        with get_conn() as c:
            c.execute("UPDATE beneficiaries SET status=? WHERE id=?", (status, ben_id))

    # ---------------- التوزيع ----------------
    def record_distribution(self, donation_id, beneficiary_id, amount, note="", created_at=None):
        """تسجيل توزيع حقيقي: يجب أن يكون التبرع مقبولاً، المبلغ لا يزيد عن المتبقي، المستفيد فعّال."""
        amount = validate_amount(amount)
        note = clean(note)
        at = created_at or now_str()
        with get_conn() as c:
            with transaction(c):
                don = c.execute("SELECT d.*, p.phone AS phone FROM donations d "
                                "JOIN donors p ON p.id=d.donor_id WHERE d.id=?", (donation_id,)).fetchone()
                ben = c.execute("SELECT * FROM beneficiaries WHERE id=?", (beneficiary_id,)).fetchone()
                if not don:
                    raise ValidationError("التبرع غير موجود.")
                if not ben:
                    raise ValidationError("اختر مستفيداً مسجلاً.")
                if don["status"] not in ("Accepted", "Partially Distributed"):
                    raise ValidationError(f"لا يمكن التوزيع: حالة التبرع «{STATUS[don['status']][0]}». "
                                          "يجب أن يكون مقبول أو موزّع جزئياً.")
                if ben["status"] == "Inactive":
                    raise ValidationError("المستفيد غير فعّال.")
                if bool(don["is_demo"]) != bool(ben["is_demo"]):
                    raise ValidationError("لا يمكن الخلط بين بيانات تجريبية وحقيقية.")
                done = c.execute("SELECT COALESCE(SUM(amount),0) AS s FROM distributions WHERE donation_id=?",
                                 (donation_id,)).fetchone()["s"]
                remaining = don["amount"] - done
                if amount > remaining:
                    raise ValidationError(f"المبلغ أكبر من المتبقي من هذا التبرع ({remaining:,} {CURRENCY}).")
                c.execute("INSERT INTO distributions(donation_id,beneficiary_id,amount,note,created_at) "
                          "VALUES(?,?,?,?,?)", (donation_id, beneficiary_id, amount, note, at))
                new_status = "Distributed" if done + amount == don["amount"] else "Partially Distributed"
                c.execute("UPDATE donations SET status=? WHERE id=?", (new_status, donation_id))
                c.execute("UPDATE beneficiaries SET status='Received' WHERE id=?", (beneficiary_id,))
                self._log(c, donation_id, "تم تسجيل التوزيع",
                          f"{amount:,} {CURRENCY} إلى {ben['name']}. المتبقي {remaining - amount:,}", at)
                Notification.send_sms(c, donation_id, don["phone"],
                                      f"تم توزيع {amount:,} {CURRENCY} من تبرعك رقم {don['barcode']}. شكراً لك.", at)
        return new_status

    def suggest_distribution(self, donation_id, top=3):
        """اقتراح توزيع بقواعد واضحة (وليست ذكاءً اصطناعياً): والمسؤول هو من يقرر ويعتمد.
        النقاط = أولوية المستفيد (عاجلة 30، عالية 20، عادية 10) + 5 إذا نوع احتياجه يطابق نوع التبرع
        + 3 إذا لم يستلم مساعدة بعد + حجم الأسرة (حتى 10). يُوزَّع المبلغ المقترح بنسبة النقاط (من مضاعفات 500)."""
        don = self.get_donation(donation_id=donation_id)
        if not don or don["status"] not in ("Accepted", "Partially Distributed") or don["remaining"] <= 0:
            return []
        rank = {"Urgent": 3, "High": 2, "Normal": 1}
        scored = []
        for b in self.list_beneficiaries(include_demo=True):
            if b["status"] == "Inactive" or bool(b["is_demo"]) != bool(don["is_demo"]):
                continue
            score = rank[b["priority"]] * 10
            reasons = [f"أولوية {BEN_PRIORITY_AR[b['priority']]}: +{rank[b['priority']] * 10}"]
            if b["need_type"] == don["type"]:
                score += 5
                reasons.append("نوع الاحتياج يطابق التبرع: +5")
            if b["status"] == "Waiting":
                score += 3
                reasons.append("لم يستلم مساعدة بعد: +3")
            fam = min(b["family_size"], 10)
            score += fam
            reasons.append(f"حجم الأسرة {b['family_size']}: +{fam}")
            scored.append({"beneficiary": b, "score": score, "reasons": reasons})
        scored.sort(key=lambda x: (-x["score"], x["beneficiary"]["id"]))
        picks = scored[:top]
        if not picks:
            return []
        remaining, total = don["remaining"], sum(x["score"] for x in picks)
        for x in picks:
            share = remaining * x["score"] // total
            x["amount"] = max(500, share // 500 * 500) if remaining >= 500 else remaining
        while sum(x["amount"] for x in picks) > remaining:      # لا نسمح بأن يتجاوز المجموع المتبقي
            biggest = max(picks, key=lambda x: x["amount"])
            if biggest["amount"] <= 500:
                picks = picks[:1]
                picks[0]["amount"] = min(picks[0]["amount"], remaining)
                break
            biggest["amount"] -= 500
        return picks

    # ---------------- الإحصائيات والتقارير ----------------
    def stats(self, include_demo=True):
        """كل الأرقام تُحسب مباشرة من SQLite (وليست أرقاماً ثابتة)."""
        dm, dm_d = _demo_sql(include_demo), _demo_sql(include_demo, "d.")
        rec = ",".join(f"'{s}'" for s in RECEIVED)
        proc = ",".join(f"'{s}'" for s in PROCESSING)
        prob = ",".join(f"'{s}'" for s in PROBLEM)
        with get_conn() as c:
            one = lambda sql: c.execute(sql).fetchone()[0]
            s = {
                "received": one(f"SELECT COALESCE(SUM(amount),0) FROM donations WHERE status IN ({rec}){dm}"),
                "count": one(f"SELECT COUNT(*) FROM donations WHERE 1=1{dm}"),
                "donors": one(f"SELECT COUNT(*) FROM donors WHERE 1=1{dm}"),
                "beneficiaries": one(f"SELECT COUNT(*) FROM beneficiaries WHERE 1=1{dm}"),
                "distributed_count": one(f"SELECT COUNT(*) FROM donations WHERE status='Distributed'{dm}"),
                "partial_count": one(f"SELECT COUNT(*) FROM donations WHERE status='Partially Distributed'{dm}"),
                "processing": one(f"SELECT COUNT(*) FROM donations WHERE status IN ({proc}){dm}"),
                "problem": one(f"SELECT COUNT(*) FROM donations WHERE status IN ({prob}){dm}"),
                "under_review_amount": one(f"SELECT COALESCE(SUM(amount),0) FROM donations "
                                           f"WHERE status='Suspicious'{dm}"),
                "distributed_amount": one(f"SELECT COALESCE(SUM(x.amount),0) FROM distributions x "
                                          f"JOIN donations d ON d.id=x.donation_id WHERE 1=1{dm_d}"),
                "goal": int(get_setting(c, "goal", DEFAULT_GOAL)),
            }
            s["remaining"] = s["received"] - s["distributed_amount"]
            s["goal_pct"] = (s["received"] / s["goal"] * 100) if s["goal"] else 0
            s["by_type"] = [(r[0], r[1], r[2]) for r in c.execute(
                f"SELECT d.type, COALESCE(SUM(CASE WHEN d.status IN ({rec}) THEN d.amount END),0), COUNT(*) "
                f"FROM donations d WHERE 1=1{dm_d} GROUP BY d.type")]
            s["by_status"] = [(r[0], r[1]) for r in c.execute(
                f"SELECT status, COUNT(*) FROM donations WHERE 1=1{dm} GROUP BY status")]
            s["recv_vs_dist"] = [(r[0], r[1], r[2]) for r in c.execute(
                f"SELECT d.type, COALESCE(SUM(CASE WHEN d.status IN ({rec}) THEN d.amount END),0), "
                f"COALESCE((SELECT SUM(x.amount) FROM distributions x JOIN donations d2 ON d2.id=x.donation_id "
                f"WHERE d2.type=d.type{_demo_sql(include_demo, 'd2.')}),0) "
                f"FROM donations d WHERE 1=1{dm_d} GROUP BY d.type")]
        return s

    def by_period(self, include_demo=True, period="month"):
        fmt = "%Y-%m" if period == "month" else "%Y-%m-%d"
        rec = ",".join(f"'{s}'" for s in RECEIVED)
        with get_conn() as c:
            return [(r[0], r[1], r[2]) for r in c.execute(
                f"SELECT strftime('{fmt}', created_at) AS p, "
                f"COALESCE(SUM(CASE WHEN status IN ({rec}) THEN amount END),0), COUNT(*) "
                f"FROM donations WHERE 1=1{_demo_sql(include_demo)} GROUP BY p ORDER BY p")]

    def recent_notifications(self, limit=8, include_demo=True):
        with get_conn() as c:
            return [dict(r) for r in c.execute(
                "SELECT n.*, d.barcode FROM notifications n LEFT JOIN donations d ON d.id=n.donation_id "
                f"WHERE 1=1{_demo_sql(include_demo, 'd.')} ORDER BY n.id DESC LIMIT ?", (limit,))]

    def report(self, date_from, date_to, types, include_demo=True):
        """تقرير مفلتر بالتاريخ والنوع. date_from/date_to من نوع date."""
        d_from = f"{date_from} 00:00:00"
        d_to = f"{date_to} 23:59:59"
        types = list(types) if types else list(TYPES)
        marks = ",".join("?" * len(types))
        base = f"d.created_at BETWEEN ? AND ? AND d.type IN ({marks}){_demo_sql(include_demo, 'd.')}"
        params = [d_from, d_to] + types
        rec = ",".join(f"'{s}'" for s in RECEIVED)
        with get_conn() as c:
            q = lambda sql, p=params: c.execute(sql, p).fetchall()
            total = q(f"SELECT COALESCE(SUM(d.amount),0) FROM donations d WHERE d.status IN ({rec}) AND {base}")[0][0]
            r = {
                "total": total,
                "count": q(f"SELECT COUNT(*) FROM donations d WHERE {base}")[0][0],
                "donors": q(f"SELECT COUNT(DISTINCT d.donor_id) FROM donations d WHERE {base}")[0][0],
                "max": q(f"SELECT COALESCE(MAX(d.amount),0) FROM donations d WHERE d.status IN ({rec}) AND {base}")[0][0],
                "distributed": q(f"SELECT COALESCE(SUM(x.amount),0) FROM distributions x "
                                 f"JOIN donations d ON d.id=x.donation_id WHERE {base}")[0][0],
                "served": q(f"SELECT COUNT(DISTINCT x.beneficiary_id) FROM distributions x "
                            f"JOIN donations d ON d.id=x.donation_id WHERE {base}")[0][0],
                "by_type": [tuple(x) for x in q(
                    f"SELECT d.type, COUNT(*), COALESCE(SUM(CASE WHEN d.status IN ({rec}) THEN d.amount END),0) "
                    f"FROM donations d WHERE {base} GROUP BY d.type")],
                "by_status": [tuple(x) for x in q(
                    f"SELECT d.status, COUNT(*), COALESCE(SUM(d.amount),0) FROM donations d "
                    f"WHERE {base} GROUP BY d.status")],
                "type_dist": [tuple(x) for x in q(
                    f"SELECT d.type, COALESCE(SUM(d.amount),0) FROM donations d WHERE d.status IN ({rec}) "
                    f"AND {base} GROUP BY d.type")],
            }
            r["remaining"] = r["total"] - r["distributed"]
            # لكل نوع: المستلم والموزع (للمقارنة)
            dist_by_type = dict((x[0], x[1]) for x in q(
                f"SELECT d.type, COALESCE(SUM(x.amount),0) FROM distributions x "
                f"JOIN donations d ON d.id=x.donation_id WHERE {base} GROUP BY d.type"))
            r["recv_vs_dist"] = [(t, a, dist_by_type.get(t, 0)) for t, a in r["type_dist"]]
            rows = q(f"SELECT d.barcode, p.name, d.amount, d.type, d.subtype, d.priority, d.status, "
                     f"d.created_at FROM donations d JOIN donors p ON p.id=d.donor_id "
                     f"WHERE {base} ORDER BY d.id", params)
            r["rows"] = [tuple(x) for x in rows]
        return r

    # ---------------- بيانات تجريبية (مع علامة is_demo) ----------------
    def has_demo(self):
        with get_conn() as c:
            return c.execute("SELECT 1 FROM donors WHERE is_demo=1 LIMIT 1").fetchone() is not None

    def seed_demo(self):
        """يضيف بيانات تجريبية واضحة (is_demo=1) عبر دوال النظام الحقيقية نفسها."""
        if self.has_demo():
            raise ValidationError("البيانات التجريبية محمّلة من قبل.")
        rnd = random.Random(2024)
        names = ["أحمد حسين", "زينب علي", "محمد كاظم", "سارة حيدر", "علي عباس", "فاطمة جاسم",
                 "حسن رضا", "مريم صالح"]
        donors = [self.add_donor(n, f"99000000{i:02d}", f"0770000{i:04d}", "", True,
                                 (datetime.now() - timedelta(days=170)).strftime("%Y-%m-%d %H:%M:%S"))
                  for i, n in enumerate(names, 1)]
        bens = [("كريم ناصر", "Food", "High", 7), ("هدى فاضل", "Medical", "High", 4),
                ("يوسف مهدي", "Education", "Medium", 5), ("نور الهدى", "Emergency", "Medium", 6),
                ("باسم رعد", "Financial", "Low", 3), ("إيمان سعد", "Medical", "Medium", 2)]
        ben_ids = [self.add_beneficiary(n, f"88000000{i:02d}", "", t, lv, fs, True)
                   for i, (n, t, lv, fs) in enumerate(bens, 1)]
        types = list(TYPES)
        for _ in range(30):
            dtype = rnd.choice(types)
            sub = rnd.choice(SUBTYPES[dtype]) if dtype in SUBTYPES else None
            amount = rnd.choice([2000, 3500, 5000, 8000, 12000, 15000, 22000, 28000, 35000, 45000, 60000])
            when = datetime.now() - timedelta(days=rnd.randint(1, 160), hours=rnd.randint(0, 20))
            res = self.add_donation(rnd.choice(donors), amount, dtype, sub, rnd.choice(PAYMENT_METHODS),
                                    "بيانات تجريبية", True, when.strftime("%Y-%m-%d %H:%M:%S"))
            if res["status"] == "Accepted" and rnd.random() < 0.65:
                part = amount if rnd.random() < 0.5 else amount // 2
                dist_at = min(datetime.now(), when + timedelta(days=rnd.randint(1, 10)))
                self.record_distribution(res["id"], rnd.choice(ben_ids), part, "توزيع تجريبي",
                                         dist_at.strftime("%Y-%m-%d %H:%M:%S"))
        return True

    def remove_demo(self):
        """يحذف فقط الصفوف المعلّمة is_demo=1، ولا تُمَسّ البيانات الحقيقية."""
        with get_conn() as c:
            with transaction(c):
                ids = "(SELECT id FROM donations WHERE is_demo=1)"
                for table in ("tracking_history", "payments", "notifications", "distributions"):
                    c.execute(f"DELETE FROM {table} WHERE donation_id IN {ids}")
                c.execute("DELETE FROM donations WHERE is_demo=1")
                c.execute("DELETE FROM beneficiaries WHERE is_demo=1")
                c.execute("DELETE FROM donors WHERE is_demo=1")


system = DonationSystem()


# =====================================================================
# 7) الشكل  CSS + مكونات
# =====================================================================
CSS = """
<style>
@import url('https://fonts.googleapis.com/css2?family=Cairo:wght@400;600;700;800&display=swap');
.stApp, .stApp p, .stApp label, .stApp li, .stApp a, .stApp input, .stApp textarea, .stApp button,
.stApp h1, .stApp h2, .stApp h3, .stApp h4, .stApp td, .stApp th { font-family: 'Cairo', sans-serif; }
.stApp { direction: rtl; color: #F2F5FF;
    background: radial-gradient(1200px 600px at 80% -10%, #2B3FA8 0%, transparent 60%),
                linear-gradient(180deg, #0B1437 0%, #101B4F 100%); }
.block-container { padding-top: 1.2rem; padding-bottom: 4rem; max-width: 1150px; }
#MainMenu, footer { visibility: hidden; }
header[data-testid="stHeader"] { background: transparent; }
h1, h2, h3, h4, [data-testid="stWidgetLabel"] p, [data-testid="stMarkdownContainer"] p { color: #F2F5FF; }
[data-testid="stCaptionContainer"] { color: #B9C4F5; }
[data-testid="stWidgetLabel"], .stMarkdown, [data-testid="stMarkdownContainer"] { text-align: right; }
input, textarea { direction: rtl; text-align: right; color: #fff !important; -webkit-text-fill-color: #fff !important; }
[data-baseweb="input"] > div, [data-baseweb="base-input"], [data-baseweb="select"] > div, [data-baseweb="textarea"] {
    background: rgba(255,255,255,.08) !important; border-color: rgba(255,255,255,.18) !important;
    border-radius: 14px !important; color: #fff !important; }
[data-baseweb="select"] div, [data-baseweb="select"] span { color: #fff; }
[data-baseweb="popover"] ul, [data-baseweb="menu"] { background: #16225F !important; color: #fff !important; }
[data-baseweb="popover"] li { color: #fff !important; }
button[role="tab"] { color: #CDD6FF; font-weight: 700; }
button[role="tab"][aria-selected="true"] { color: #fff; }
[data-testid="stExpander"] { border: 1px solid rgba(255,255,255,.14); border-radius: 16px; background: rgba(255,255,255,.04); }
section[data-testid="stSidebar"] { background: linear-gradient(180deg, #0E1A5C, #0B1437); border-left: 1px solid rgba(255,255,255,.08); }
section[data-testid="stSidebar"] * { direction: rtl; }
.stButton > button, .stFormSubmitButton > button, .stDownloadButton > button {
    border-radius: 16px; border: 0; font-weight: 700; padding: .55rem 1.3rem;
    background: linear-gradient(135deg, #3B55E6, #6C8CFF); color: #fff; }
.stButton > button:hover, .stFormSubmitButton > button:hover { filter: brightness(1.12); color:#fff; }
.js-plotly-plot { direction: ltr; }

.hero { background: linear-gradient(135deg, #3B55E6 0%, #6C8CFF 55%, #3DD6C6 120%); border-radius: 28px;
    padding: 24px 22px; margin-bottom: 16px; box-shadow: 0 18px 40px rgba(60,85,230,.35); position: relative; overflow: hidden; }
.hero::after { content: ""; position: absolute; left: -40px; top: -40px; width: 160px; height: 160px;
    background: rgba(255,255,255,.14); border-radius: 50%; }
.hero h1 { margin: 0; font-size: 1.55rem; font-weight: 800; color: #fff; }
.hero p { margin: 6px 0 0; color: rgba(255,255,255,.9); font-size: .95rem; }
.hero .ico { font-size: 2rem; margin-bottom: 2px; }

.cards { display: grid; grid-template-columns: repeat(2, 1fr); gap: 12px; margin-bottom: 14px; }
@media (min-width: 900px) { .cards { grid-template-columns: repeat(4, 1fr); } }
.card { background: linear-gradient(160deg, rgba(255,255,255,.12), rgba(255,255,255,.04));
    border: 1px solid rgba(255,255,255,.14); border-radius: 22px; padding: 14px 16px; }
.card .ci { font-size: 1.4rem; }
.card .num { font-size: 1.45rem; font-weight: 800; color: #fff; line-height: 1.25; }
.card .lbl { font-size: .82rem; color: rgba(255,255,255,.72); }
.card.gold .num { color: #F5B94A; } .card.teal .num { color: #3DD6C6; } .card.red .num { color: #FF6B81; }

.sec { font-weight: 700; font-size: 1.1rem; margin: 20px 0 8px; color: #fff; }
.note { background: rgba(245,185,74,.12); border: 1px dashed #F5B94A; border-radius: 16px;
    padding: 10px 14px; color: #FFE7B3; font-size: .88rem; margin: 6px 0; }
.sim { background: rgba(108,140,255,.14); border: 1px dashed #6C8CFF; border-radius: 16px;
    padding: 10px 14px; color: #D8E0FF; font-size: .88rem; margin: 6px 0; }
.warn { background: rgba(255,107,129,.14); border: 1px solid #FF6B81; border-radius: 16px;
    padding: 12px 14px; color: #FFD3DA; margin: 8px 0; }
.badge { display: inline-block; padding: 2px 12px; border-radius: 999px; font-size: .82rem; font-weight: 700; color: #0B1437; }
.kv { display: grid; grid-template-columns: repeat(2, 1fr); gap: 10px; margin: 8px 0 12px; }
@media (min-width: 900px) { .kv { grid-template-columns: repeat(4, 1fr); } }
.kv > div { background: rgba(255,255,255,.07); border-radius: 16px; padding: 10px 14px; }
.kv small { display: block; color: #B9C4F5; font-size: .78rem; }
.kv b { font-size: 1.02rem; color: #fff; word-break: break-word; }
.bc-box { text-align: center; direction: ltr; margin: 10px 0; }
.bc-box svg { max-width: 360px; }
.tl { position: relative; margin: 8px 0 8px; padding-right: 8px; }
.tl-item { position: relative; padding: 0 28px 16px 0; border-right: 2px solid rgba(255,255,255,.2); margin-right: 8px; }
.tl-item:last-child { border-right-color: transparent; padding-bottom: 0; }
.tl-item::before { content: ""; position: absolute; right: -9px; top: 3px; width: 16px; height: 16px; border-radius: 50%;
    background: #6C8CFF; box-shadow: 0 0 0 4px rgba(108,140,255,.25); }
.tl-item b { color: #fff; } .tl-item span { display: block; color: #CDD6FF; font-size: .9rem; }
.tl-item small { color: #8E9BDA; direction: ltr; unicode-bidi: plaintext; }

/* صفحة مجالات التبرع */
.ex-banner { position: relative; border-radius: 28px; min-height: 230px; overflow: hidden; margin: 6px 0 18px;
    background-size: cover; background-position: center; box-shadow: 0 18px 40px rgba(0,0,0,.35); }
.ex-banner .shade { position: absolute; inset: 0; background: linear-gradient(180deg, rgba(11,20,55,.15) 0%, rgba(11,20,55,.88) 100%); }
.ex-banner .txt { position: relative; padding: 70px 22px 18px; }
.ex-banner h2 { margin: 0 0 4px; font-size: 1.8rem; font-weight: 800; color: #fff; }
.ex-banner p { margin: 0 0 10px; color: rgba(255,255,255,.9); font-size: .92rem; }
.ex-pills { display: flex; flex-wrap: wrap; gap: 8px; }
.ex-pills span { background: rgba(255,255,255,.18); border: 1px solid rgba(255,255,255,.35); border-radius: 999px;
    padding: 4px 14px; font-size: .82rem; color: #fff; backdrop-filter: blur(4px); }
.ch-grid { display: grid; grid-template-columns: repeat(2, 1fr); gap: 12px; margin-bottom: 8px; }
@media (min-width: 900px) { .ch-grid { grid-template-columns: repeat(4, 1fr); } }
.ch { background: #fff; border-radius: 20px; overflow: hidden; color: #0B1437; box-shadow: 0 8px 22px rgba(0,0,0,.18); }
.ch .pic { height: 92px; background-size: cover; background-position: center; }
.ch .b { padding: 10px 14px 12px; }
.ch .b b { display: block; color: #0B1437; font-size: .98rem; }
.ch .b small { color: #55608F; font-size: .8rem; }
[data-testid="stVerticalBlockBorderWrapper"]:has(.vcard-mark) { background: transparent; border: 0; padding: 0; }
.vcard { position: relative; display: grid; grid-template-columns: 84px 1fr; gap: 12px; align-items: start;
    color: #0B1437; background: #F7F9FF; border: 1px solid #DCE4FA; border-radius: 22px; padding: 14px 16px; margin-bottom: 6px; }
.vcard * { color: #0B1437; }
.vcard .thumb { width: 84px; height: 84px; border-radius: 16px; background-size: cover; background-position: center; }
.vcard .tags { display: flex; flex-wrap: wrap; gap: 6px; margin-bottom: 6px; }
.vcard .urgent { background: #E5484D; color: #fff !important; border-radius: 10px; padding: 1px 10px; font-size: .78rem; font-weight: 700; }
.vcard .urgent.high { background: #F5B94A; color: #0B1437 !important; }
.vcard .chip { background: #E2ECFF; color: #1D4ED8 !important; border-radius: 999px; padding: 1px 12px; font-size: .78rem; }
.vcard .ttl { font-weight: 700; font-size: 1rem; line-height: 1.5; }
.vcard .nums { display: grid; grid-template-columns: 1fr auto; gap: 10px; align-items: center; margin-top: 10px;
    border-top: 1px solid #DCE4FA; padding-top: 10px; grid-column: 1 / -1; }
.vcard .nums div { font-size: .88rem; line-height: 1.8; }
.vcard .nums .k { color: #55608F !important; }
.vcard .ring { width: 64px; height: 64px; border-radius: 50%; display: flex; align-items: center; justify-content: center; }
.vcard .ring span { width: 48px; height: 48px; border-radius: 50%; background: #F7F9FF; display: flex;
    align-items: center; justify-content: center; font-weight: 800; font-size: .85rem; }
</style>
"""


def esc(x):
    return html.escape("" if x is None else str(x))


def fmt_money(n):
    return f"{int(round(n or 0)):,} {CURRENCY}"


def report_insights(rows):
    """تحليلات إضافية تُحسب من صفوف التقرير (barcode, donor, amount, type, subtype, priority, status, created_at)."""
    month, donors, prio = {}, {}, {}
    suspicious = 0
    for _, name, amount, _, _, priority, status, created in rows:
        prio[priority] = prio.get(priority, 0) + 1
        if status == "Suspicious":
            suspicious += 1
        if status in RECEIVED:
            m = str(created)[:7]
            month[m] = month.get(m, 0) + amount
            donors[name] = donors.get(name, 0) + amount
    top = sorted(donors.items(), key=lambda kv: -kv[1])[:5]
    return {"monthly": sorted(month.items()), "top_donors": top, "priority": prio,
            "suspicious": suspicious, "suspicious_pct": (suspicious / len(rows) * 100) if rows else 0,
            "avg": (sum(donors.values()) / len(rows)) if rows and donors else 0}


def current_user():
    return st.session_state.get("user")


def is_admin():
    u = current_user()
    return bool(u and u["role"] == "admin")


def logout():
    st.session_state.pop("user", None)
    st.rerun()


def include_demo():
    return bool(st.session_state.get("show_demo", True))


def setup(admin_only=False):
    """تُستدعى في أول كل صفحة: قاعدة البيانات + الشكل + القائمة الجانبية."""
    init_db()
    st.markdown(CSS, unsafe_allow_html=True)
    if admin_only and not is_admin():
        st.error("هذه الصفحة للمسؤول فقط.")        # حماية إضافية حتى لو أحد وصل للصفحة بالرابط
        st.stop()
    with st.sidebar:
        st.markdown("### 💙 Smart Donation")
        u = current_user()
        if u:
            st.caption(f"👤 {u['username']} (مسؤول)")
            if st.button("تسجيل الخروج", key="logout_btn"):
                logout()
        if is_admin():
            st.toggle("إظهار البيانات التجريبية 🧪", value=True, key="show_demo",
                      help="البيانات التجريبية معلّمة ومنفصلة، يمكنك إخفاؤها أو حذفها من الإعدادات.")
        st.caption("⚠️ الدفع والرسائل SMS في الموقع محاكاة تعليمية، وفحص الاشتباه Rule-Based (قواعد برمجية) وليس ذكاءً اصطناعياً.")


def hero(title, subtitle, icon="💙"):
    st.markdown(f'<div class="hero"><div class="ico">{icon}</div><h1>{esc(title)}</h1>'
                f'<p>{esc(subtitle)}</p></div>', unsafe_allow_html=True)


def stat_cards(items):
    h = '<div class="cards">'
    for emoji, num, label, color in items:
        h += (f'<div class="card {color}"><div class="ci">{emoji}</div>'
              f'<div class="num">{esc(num)}</div><div class="lbl">{esc(label)}</div></div>')
    st.markdown(h + "</div>", unsafe_allow_html=True)


def section(text):
    st.markdown(f'<div class="sec">{esc(text)}</div>', unsafe_allow_html=True)


def note(text):
    st.markdown(f'<div class="note">{text}</div>', unsafe_allow_html=True)


def sim_note(text):
    st.markdown(f'<div class="sim">{text}</div>', unsafe_allow_html=True)


def status_badge(status):
    label, color = STATUS.get(status, (status, "#ccc"))
    return f'<span class="badge" style="background:{color}">{esc(label)}</span>'


def kv(pairs):
    h = '<div class="kv">'
    for k, v in pairs:
        h += f"<div><small>{esc(k)}</small><b>{v}</b></div>"     # v يجي جاهز (مُهرَّب) من المنادي
    st.markdown(h + "</div>", unsafe_allow_html=True)


def timeline(events):
    h = '<div class="tl">'
    for e in events:
        det = f"<span>{esc(e['details'])}</span>" if e.get("details") else ""
        h += f'<div class="tl-item"><b>{esc(e["event"])}</b>{det}<small>{esc(e["created_at"])}</small></div>'
    st.markdown(h + "</div>", unsafe_allow_html=True)


def show_table(rows):
    """يعرض جدولاً. نجرّب width الجديد، وإذا كانت النسخة قديمة نرجع إلى القديم."""
    if not rows:
        st.info("لا توجد بيانات للعرض.")
        return
    try:
        st.dataframe(rows, hide_index=True, width="stretch")
    except TypeError:
        st.dataframe(rows, hide_index=True, use_container_width=True)


def show_chart(fig):
    fig.update_layout(paper_bgcolor="rgba(0,0,0,0)", plot_bgcolor="rgba(0,0,0,0)",
                      font=dict(family="Cairo, sans-serif", color="#F2F5FF"),
                      margin=dict(l=10, r=10, t=40, b=10), legend=dict(orientation="h", y=-0.15))
    try:
        st.plotly_chart(fig, width="stretch")
    except TypeError:
        st.plotly_chart(fig, use_container_width=True)


def type_label(t):
    return f"{TYPES[t][1]} {TYPES[t][0]} ({t})" if t in TYPES else str(t)


def donation_rows(rows):
    out = []
    for r in rows:
        out.append({"الباركود": str(r["barcode"]), "المتبرع": r["donor_name"], "المبلغ": r["amount"],
                    "النوع": TYPES[r["type"]][0], "النوع الفرعي": r["subtype"] or "—",
                    "الأولوية": PRIORITY_AR[r["priority"]], "الحالة": STATUS[r["status"]][0],
                    "الموزّع": r["distributed"], "المتبقي": r["remaining"],
                    "التاريخ": r["created_at"], "تجريبي": "🧪" if r["is_demo"] else ""})
    return out


# ---------------------- الصور (اختيارية) ----------------------
@st.cache_data(show_spinner=False)
def _file_uri(path, mtime, max_side):
    """يحوّل ملف صورة إلى data URI مصغّر ليُعرض داخل البطاقات."""
    try:
        from PIL import Image
        img = Image.open(path).convert("RGB")
        img.thumbnail((max_side, max_side))
        buf = io.BytesIO()
        img.save(buf, "JPEG", quality=82)
        data, mime = buf.getvalue(), "image/jpeg"
    except Exception:
        with open(path, "rb") as f:
            data = f.read()
        mime = "image/png"
    return f"data:{mime};base64," + base64.b64encode(data).decode()


def default_image(dtype):
    """صورة افتراضية: تدرّج لوني + أيقونة المجال."""
    c1, c2 = TYPE_COLORS.get(dtype, ("#3B55E6", "#6C8CFF"))
    emoji = TYPES.get(dtype, ("", "💙"))[1]
    svg = ('<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 400 240">'
           f'<defs><linearGradient id="g" x1="0" y1="0" x2="1" y2="1"><stop offset="0" stop-color="{c1}"/>'
           f'<stop offset="1" stop-color="{c2}"/></linearGradient></defs>'
           f'<rect width="400" height="240" fill="url(#g)"/>'
           f'<text x="200" y="150" font-size="96" text-anchor="middle">{emoji}</text></svg>')
    return "data:image/svg+xml;utf8," + quote(svg)


def category_image(dtype, max_side=900):
    for ext in IMAGE_EXTS:
        p = os.path.join(CATEGORY_DIR, dtype + ext)
        if os.path.isfile(p):
            return _file_uri(p, os.path.getmtime(p), max_side)
    return default_image(dtype)


def donation_image(row, max_side=240):
    """صورة التبرع إن وُجدت، وإلا صورة المجال."""
    rel = row.get("image_path")
    if rel:
        p = os.path.realpath(os.path.join(ASSETS_DIR, rel))
        if p.startswith(os.path.realpath(ASSETS_DIR) + os.sep) and os.path.isfile(p):
            return _file_uri(p, os.path.getmtime(p), max_side)
    return category_image(row["type"], max_side)


def save_upload(file):
    """يحفظ الصورة المرفوعة في مجلد assets/uploads ويرجع مسارها النسبي."""
    if file is None:
        return None
    ext = os.path.splitext((file.name or "").lower())[1]
    if ext not in IMAGE_EXTS:
        raise ValidationError("نوع الصورة غير مدعوم (JPG أو PNG أو WEBP).")
    data = file.getvalue()
    if len(data) > MAX_IMAGE_BYTES:
        raise ValidationError("حجم الصورة أكبر من 2 ميجابايت.")
    os.makedirs(UPLOAD_DIR, exist_ok=True)
    name = f"{datetime.now():%Y%m%d%H%M%S}_{os.urandom(3).hex()}{ext}"
    with open(os.path.join(UPLOAD_DIR, name), "wb") as f:
        f.write(data)
    return "uploads/" + name


def mask_phone(p):
    p = p or ""
    return p[:4] + "****" + p[-3:] if len(p) >= 8 else "****"


# ---------------------- مكونات مشتركة بين الصفحات ----------------------
def donation_details(donation_id, key):
    """تفاصيل تبرع كاملة + سجل التتبع + أزرار الإدارة (تغيير الحالة، توزيع)."""
    don = system.get_donation(donation_id=donation_id)
    if not don or not is_admin():
        st.error("التبرع غير موجود.")
        return
    st.markdown(status_badge(don["status"]) + f" &nbsp; **{esc(don['donor_name'])}**", unsafe_allow_html=True)
    st.markdown(barcode_svg(don["barcode"]), unsafe_allow_html=True)
    kv([("المبلغ", esc(fmt_money(don["amount"]))), ("النوع", esc(type_label(don["type"]))),
        ("النوع الفرعي", esc(don["subtype"] or "—")), ("الأولوية", esc(PRIORITY_AR[don["priority"]])),
        ("طريقة الدفع (محاكاة)", esc(don["payment_method"])), ("تاريخ التسجيل", esc(don["created_at"])),
        ("تم توزيعه", esc(fmt_money(don["distributed"]))), ("المتبقي", esc(fmt_money(don["remaining"])))])
    if don["notes"]:
        st.caption(f"ملاحظات: {don['notes']}")
    if don["suspicious_reason"]:
        st.markdown(f'<div class="warn">⚠️ <b>سبب الاشتباه (Rule-Based):</b><br>{esc(don["suspicious_reason"])}</div>',
                    unsafe_allow_html=True)
    section("سجل التتبع")
    timeline(system.history(donation_id))
    dists = system.donation_distributions(donation_id)
    if dists:
        section("عمليات التوزيع")
        show_table([{"المستفيد": d["beneficiary_name"], "المبلغ": d["amount"],
                     "ملاحظة": d["note"] or "—", "التاريخ": d["created_at"]} for d in dists])

    # ----- إدارة (للمسؤول فقط) -----
    if not is_admin():
        return
    allowed = list(TRANSITIONS.get(don["status"], []))
    if don["status"] == "Accepted" and don["distributed"] > 0:
        allowed = []
    if allowed:
        with st.expander("🛠️ تحديث حالة التبرع (المسؤول)"):
            new = st.selectbox("الحالة الجديدة", allowed, format_func=lambda s: STATUS[s][0], key=f"ns_{key}")
            why = st.text_input("ملاحظة (اختياري)", key=f"nn_{key}")
            if st.button("حفظ الحالة", key=f"bs_{key}"):
                try:
                    system.change_status(donation_id, new, why)
                    st.toast("تم تحديث الحالة ✅")
                    st.rerun()
                except ValidationError as e:
                    st.error(str(e))
    if don["status"] in ("Accepted", "Partially Distributed"):
        with st.expander("📦 تسجيل عملية توزيع", expanded=False):
            distribution_form(don, key)
    elif don["status"] in ("Suspicious", "Blocked", "Rejected"):
        st.info("لا يمكن توزيع هذا التبرع في حالته الحالية.")


def distribution_form(don, key):
    bens = [b for b in system.list_beneficiaries(include_demo=True)
            if b["status"] != "Inactive" and bool(b["is_demo"]) == bool(don["is_demo"])]
    if not bens:
        st.warning("لا يوجد مستفيدون فعّالون. أضف مستفيداً من صفحة المستفيدين.")
        return
    st.caption(f"المتبقي من هذا التبرع: {fmt_money(don['remaining'])}")
    picks = system.suggest_distribution(don["id"])
    suggested = {x["beneficiary"]["id"]: x for x in picks}
    if picks:
        st.markdown("**💡 اقتراح التوزيع** (قواعد واضحة، والقرار النهائي للمسؤول)")
        show_table([{"المستفيد": x["beneficiary"]["name"], "النقاط": x["score"],
                     "المبلغ المقترح": x["amount"], "السبب": " · ".join(x["reasons"])} for x in picks])
        bens = sorted(bens, key=lambda b: (b["id"] not in suggested, 0))     # المقترحين أول القائمة
    ben = st.selectbox("المستفيد", bens, key=f"db_{key}", format_func=lambda b: (
        ("⭐ " if b["id"] in suggested else "") +
        f"{b['name']} - {NEED_LEVELS[b['need_level']][0]} - أولوية {BEN_PRIORITY_AR[b['priority']]}"))
    default_amount = suggested[ben["id"]]["amount"] if ben["id"] in suggested else min(don["remaining"], 1000)
    amount = st.number_input("المبلغ الموزّع", min_value=1, max_value=max(1, don["remaining"]),
                             value=max(1, min(don["remaining"], default_amount)), step=500,
                             key=f"da_{key}_{ben['id']}")
    memo = st.text_input("ملاحظة (اختياري)", key=f"dn_{key}")
    if st.button("✅ تسجيل التوزيع", key=f"dbtn_{key}"):
        try:
            new_status = system.record_distribution(don["id"], ben["id"], amount, memo)
            st.toast(f"تم تسجيل التوزيع. الحالة الجديدة: {STATUS[new_status][0]}")
            st.rerun()
        except ValidationError as e:
            st.error(str(e))


# =====================================================================
# 8) الصفحات  Pages
# =====================================================================
def page_dashboard():
    setup(admin_only=True)
    hero("Smart Donation & Aid Distribution System", "لوحة التحكم: كل الأرقام تُحسب مباشرة من قاعدة البيانات", "📊")
    s = system.stats(include_demo())
    stat_cards([
        ("💰", fmt_money(s["received"]), "إجمالي التبرعات المستلمة", "gold"),
        ("🧾", s["count"], "عدد التبرعات المسجلة", ""),
        ("🤝", s["donors"], "عدد المتبرعين", "teal"),
        ("🏠", s["beneficiaries"], "عدد المستفيدين", ""),
        ("📦", s["distributed_count"], "تبرعات تم توزيعها بالكامل", "teal"),
        ("⏳", s["processing"], "قيد المعالجة (بانتظار التوزيع)", "gold"),
        ("⚠️", s["problem"], "مشبوهة / محظورة / مرفوضة", "red"),
        ("🎯", f"{s['goal_pct']:.1f}%", f"من الهدف ({fmt_money(s['goal'])})", ""),
    ])
    st.caption("«المستلمة» = التبرعات المقبولة + الموزّعة جزئياً + الموزّعة بالكامل. وتُحتسب المشبوهة منفصلة إلى أن تُقبل.")
    if s["count"] == 0:
        note("لا توجد تبرعات بعد. سجّل متبرعاً وتبرعاً، أو حمّل بيانات تجريبية من صفحة «الإعدادات».")

    c1, c2 = st.columns(2)
    with c1:
        section("🎯 نسبة تحقيق الهدف")
        fig = go.Figure(go.Indicator(
            mode="gauge+number", value=round(s["goal_pct"], 1), number={"suffix": "%"},
            gauge={"axis": {"range": [0, max(100, s["goal_pct"])]}, "bar": {"color": PALETTE[1]},
                   "bgcolor": "rgba(255,255,255,.08)"}))
        show_chart(fig)
    with c2:
        section("🧩 توزيع التبرعات حسب النوع")
        data = [(TYPES[t][0], a) for t, a, _ in s["by_type"] if a > 0]
        if data:
            fig = go.Figure(go.Pie(labels=[d[0] for d in data], values=[d[1] for d in data], hole=.6,
                                   marker=dict(colors=PALETTE)))
            show_chart(fig)
        else:
            st.info("لا توجد تبرعات مستلمة للعرض.")
    c3, c4 = st.columns(2)
    with c3:
        section("📌 التبرعات حسب الحالة")
        if s["by_status"]:
            fig = go.Figure(go.Bar(x=[STATUS[k][0] for k, _ in s["by_status"]], y=[v for _, v in s["by_status"]],
                                   marker_color=[STATUS[k][1] for k, _ in s["by_status"]]))
            show_chart(fig)
        else:
            st.info("لا توجد بيانات.")
    with c4:
        section("📅 التبرعات حسب الفترة")
        period = st.radio("الفترة", ["شهري", "يومي"], horizontal=True, label_visibility="collapsed")
        rows = system.by_period(include_demo(), "month" if period == "شهري" else "day")
        if rows:
            fig = go.Figure(go.Scatter(x=[r[0] for r in rows], y=[r[1] for r in rows], fill="tozeroy",
                                       mode="lines+markers", line=dict(color=PALETTE[0])))
            show_chart(fig)
        else:
            st.info("لا توجد بيانات.")
    section("⚖️ المبلغ المستلم مقابل الموزّع (حسب النوع)")
    if s["recv_vs_dist"]:
        names = [TYPES[t][0] for t, _, _ in s["recv_vs_dist"]]
        fig = go.Figure([go.Bar(name="المستلم", x=names, y=[r for _, r, _ in s["recv_vs_dist"]], marker_color=PALETTE[0]),
                         go.Bar(name="الموزّع", x=names, y=[d for _, _, d in s["recv_vs_dist"]], marker_color=PALETTE[1])])
        fig.update_layout(barmode="group")
        show_chart(fig)
        kv([("المستلم", esc(fmt_money(s["received"]))), ("الموزّع", esc(fmt_money(s["distributed_amount"]))),
            ("المتبقي", esc(fmt_money(s["remaining"]))), ("قيد المراجعة", esc(fmt_money(s["under_review_amount"])))])
    with st.expander("🔔 آخر الإشعارات (محاكاة SMS)"):
        sim_note("هذه رسائل <b>محاكاة</b> تُحفظ داخل الموقع فقط، ولا تُرسل أي رسائل SMS حقيقية.")
        nots = system.recent_notifications(8, include_demo())
        show_table([{"الوقت": n["created_at"], "الباركود": str(n["barcode"] or ""), "إلى": mask_phone(n["phone"]),
                     "الرسالة": n["message"]} for n in nots])


if hasattr(st, "dialog"):
    @st.dialog("تفاصيل التبرع", width="large")
    def details_dialog(donation_id):
        donation_details(donation_id, f"ex{donation_id}")


def donation_card(r):
    """بطاقة تبرع: شارة، عنوان، صورة صغيرة، المبالغ والنسبة، وزر عرض."""
    pct = int(round(100 * r["distributed"] / r["amount"])) if r["amount"] else 0
    tags = ""
    if r["priority"] == "Critical":
        tags += '<span class="urgent">حالة عاجلة</span>'
    elif r["priority"] == "High":
        tags += '<span class="urgent high">أولوية عالية</span>'
    tags += status_badge(r["status"])
    tags += f'<span class="chip">{esc(r["subtype"] or TYPES[r["type"]][0])}</span>'
    title = r["notes"] if r.get("notes") and r["notes"] != "بيانات تجريبية" else \
        f"تبرع {TYPES[r['type']][0]} رقم {r['barcode']}"
    html_card = (
        '<span class="vcard-mark"></span><div class="vcard">'
        f'<div class="thumb" style="background-image:url(\'{donation_image(r)}\')"></div>'
        f'<div><div class="tags">{tags}</div><div class="ttl">{esc(title)}</div>'
        f'<div class="k" style="font-size:.82rem;color:#55608F">المتبرع: {esc(r["donor_name"])}</div></div>'
        '<div class="nums"><div>'
        f'<span class="k">المبلغ:</span> <b>{esc(fmt_money(r["amount"]))}</b><br>'
        f'<span class="k">الموزّع:</span> <b>{esc(fmt_money(r["distributed"]))}</b> · '
        f'<span class="k">المتبقي:</span> <b>{esc(fmt_money(r["remaining"]))}</b></div>'
        f'<div class="ring" style="background:conic-gradient(#0A84C6 {pct}%, #E3E8F5 0)"><span>{pct}%</span></div>'
        '</div></div>')
    with st.container(border=True):
        st.markdown(html_card, unsafe_allow_html=True)
        if st.button("عرض", key=f"ex_view_{r['id']}"):
            if hasattr(st, "dialog"):
                details_dialog(r["id"])
            else:
                st.session_state["ex_open"] = r["id"]


def page_explore():
    setup(admin_only=True)
    dtype = st.radio("المجال", list(TYPES), horizontal=True, key="ex_type", label_visibility="collapsed",
                     format_func=lambda t: f"{TYPES[t][1]} {TYPES[t][0]}")
    rows = system.list_donations(dtype=dtype, include_demo=include_demo())
    total = sum(r["amount"] for r in rows)
    remaining = sum(r["remaining"] for r in rows if r["status"] in RECEIVED)
    channels = SUBTYPES.get(dtype) or [TYPES[dtype][0]]

    # ----- البانر العلوي -----
    st.markdown(
        f'<div class="ex-banner" style="background-image:url(\'{category_image(dtype)}\')"><div class="shade"></div>'
        f'<div class="txt"><h2>{esc(TYPE_BANNER[dtype])}</h2>'
        f'<p>إجمالي التبرعات: {esc(fmt_money(total))}</p><div class="ex-pills">'
        f'<span>قنوات التبرع · {len(channels)}</span><span>التبرعات · {len(rows)}</span>'
        f'<span>المتبقي للتوزيع · {esc(fmt_money(remaining))}</span></div></div></div>',
        unsafe_allow_html=True)

    # ----- قنوات التبرع (الأنواع الفرعية) -----
    section("قنوات التبرع")
    cards = '<div class="ch-grid">'
    for name in channels:
        sel = [r for r in rows if r["subtype"] == name] if dtype in SUBTYPES else rows
        cards += (f'<div class="ch"><div class="pic" style="background-image:url(\'{default_image(dtype)}\')"></div>'
                  f'<div class="b"><b>{esc(name)}</b><small>{len(sel)} تبرع · '
                  f'{esc(fmt_money(sum(r["amount"] for r in sel)))}</small></div></div>')
    st.markdown(cards + "</div>", unsafe_allow_html=True)

    # ----- التبرعات -----
    section("التبرعات")
    c1, c2 = st.columns(2)
    prio = c1.selectbox("الأولوية", [None] + list(PRIORITY_AR), key="ex_prio",
                        format_func=lambda p: "الكل" if p is None else PRIORITY_AR[p])
    chan = None
    if dtype in SUBTYPES:
        chan = c2.selectbox("القناة", [None] + SUBTYPES[dtype], key="ex_chan",
                            format_func=lambda c: "الكل" if c is None else c)
    shown = [r for r in rows if (not prio or r["priority"] == prio) and (not chan or r["subtype"] == chan)]
    if not shown:
        st.info("لا توجد تبرعات في هذا المجال حالياً. سجّل تبرعاً من صفحة «تبرع جديد» أو حمّل بيانات تجريبية من الإعدادات.")
        return
    limit = st.session_state.get("ex_limit", 6)
    for r in shown[:limit]:
        donation_card(r)
    if len(shown) > limit and st.button("عرض المزيد", key="ex_more"):
        st.session_state["ex_limit"] = limit + 6
        st.rerun()
    if not hasattr(st, "dialog") and st.session_state.get("ex_open"):
        section("تفاصيل التبرع")
        donation_details(st.session_state["ex_open"], "exopen")


def page_donors():
    setup(admin_only=True)
    hero("المتبرعون", "تسجيل المتبرعين والبحث وعرض تبرعاتهم", "🤝")
    tab_add, tab_list, tab_det = st.tabs(["➕ إضافة متبرع", "📋 القائمة والبحث", "🔎 تفاصيل متبرع"])
    with tab_add:
        with st.form("donor_form", clear_on_submit=True):
            name = st.text_input("اسم المتبرع *")
            nid = st.text_input("رقم التعريف (ID) *", help="أرقام فقط، ولا يجوز تكراره.")
            phone = st.text_input("رقم الهاتف *", placeholder="07701234567")
            email = st.text_input("البريد الإلكتروني (اختياري)")
            ok = st.form_submit_button("حفظ المتبرع")
        if ok:
            try:
                system.add_donor(name, nid, phone, email)
                st.success("تم تسجيل المتبرع بنجاح ✅")
                st.toast("تمت الإضافة")
            except ValidationError as e:
                st.error(str(e))
    with tab_list:
        q = st.text_input("ابحثي بالاسم أو رقم التعريف", key="donor_q")
        rows = system.list_donors(q, include_demo())
        st.caption(f"عدد النتائج: {len(rows)}")
        show_table([{"#": r["id"], "الاسم": r["name"], "رقم التعريف": r["national_id"], "الهاتف": r["phone"],
                     "البريد الإلكتروني": r["email"] or "—", "عدد التبرعات": r["donations_count"],
                     "مجموع المستلم": r["total_amount"], "تجريبي": "🧪" if r["is_demo"] else ""} for r in rows])
    with tab_det:
        donors = system.list_donors("", include_demo())
        if not donors:
            st.info("لا يوجد متبرعون بعد.")
        else:
            d = st.selectbox("اختر متبرعاً", donors, format_func=lambda r: f"{r['name']} - {r['national_id']}",
                             key="donor_pick")
            kv([("الاسم", esc(d["name"])), ("رقم التعريف", esc(d["national_id"])), ("الهاتف", esc(d["phone"])),
                ("البريد الإلكتروني", esc(d["email"] or "—"))])
            kv([("عدد تبرعاته", esc(d["donations_count"])), ("مجموع المستلم منه", esc(fmt_money(d["total_amount"])))])
            section("تبرعات هذا المتبرع")
            show_table(donation_rows(system.list_donations(donor_id=d["id"], include_demo=True)))


def page_new_donation():
    setup()
    hero("تبرع جديد", "سجّل تبرعاً واحصل على رقم تتبع وباركود", "💝")
    sim_note("💳 طرق الدفع (Cash / Visa / ZainCash / PayPal) <b>محاكاة تعليمية</b>: لا تتم أي معاملة مالية حقيقية.")
    if is_admin():
        donors = system.list_donors("", include_demo=False)      # التبرع الحقيقي فقط لمتبرعين حقيقيين
        if not donors:
            st.warning("يجب تسجيل متبرع أولاً من صفحة «المتبرعون».")
            return
        donor = st.selectbox("المتبرع *", donors, format_func=lambda r: f"{r['name']} - {r['national_id']}", key="nd_donor")
        donor_info = None
    else:                                                        # زائر: يدخل بياناته بنفسه
        section("بيانات المتبرع")
        d1, d2 = st.columns(2)
        with d1:
            p_name = st.text_input("الاسم الكامل *", key="nd_pname")
            p_nid = st.text_input("رقم التعريف (ID) *", key="nd_pnid")
        with d2:
            p_phone = st.text_input("رقم الهاتف *", placeholder="07701234567", key="nd_pphone")
            p_email = st.text_input("البريد الإلكتروني (اختياري)", key="nd_pemail")
        donor_info = (p_name, p_nid, p_phone, p_email)
    c1, c2 = st.columns(2)
    with c1:
        amount = st.number_input(f"مبلغ التبرع ({CURRENCY}) *", min_value=1, value=10000, step=1000, key="nd_amount")
        dtype = st.selectbox("نوع التبرع *", list(TYPES), format_func=type_label, key="nd_type")
    with c2:
        method = st.selectbox("طريقة الدفع (محاكاة) *", PAYMENT_METHODS, key="nd_method")
        subtype = None
        if dtype in SUBTYPES:                                  # يظهر فقط للطبي والغذائي
            subtype = st.selectbox("النوع الفرعي *", SUBTYPES[dtype], key=f"nd_sub_{dtype}")
        else:
            st.caption("هذا النوع ليس له أنواع فرعية.")
    notes = st.text_area("ملاحظات (اختياري)", key="nd_notes", max_chars=300)
    photo = st.file_uploader("صورة للتبرع (اختياري)", type=[e.strip(".") for e in IMAGE_EXTS], key="nd_photo")
    pr = Donation.set_priority(int(amount))
    st.caption(f"الأولوية المتوقعة: {PRIORITY_AR[pr]}  ← قواعد تعليمية قابلة للتعديل (أكبر من {CRITICAL_ABOVE:,} حرجة، "
               f"أكبر من {HIGH_ABOVE:,} عالية، وما عدا ذلك عادية) وليست تقييماً طبياً أو اجتماعياً حقيقياً.")
    if st.button("💝 تسجيل التبرع", key="nd_save"):
        saved = None
        try:
            saved = save_upload(photo)
            donor_id = donor["id"] if donor_info is None else system.get_or_create_donor(*donor_info)
            res = system.add_donation(donor_id, amount, dtype, subtype, method, notes, image_path=saved)
        except ValidationError as e:
            if saved and os.path.isfile(os.path.join(ASSETS_DIR, saved)):
                os.remove(os.path.join(ASSETS_DIR, saved))         # لا نترك صورة بلا تبرع
            st.error(str(e))
            return
        if res["suspicious"]:
            st.warning("تم حفظ التبرع لكنه وُضع **قيد المراجعة** (مشبوه حسب القواعد).")
        else:
            st.success("تم تسجيل التبرع وقبوله بنجاح ✅")
        st.toast("تم الحفظ بنجاح")
        section("📄 التقرير النهائي")
        st.markdown(status_badge(res["status"]), unsafe_allow_html=True)
        st.markdown(barcode_svg(res["barcode"]), unsafe_allow_html=True)
        kv([("المتبرع", esc(res["donor_name"])), ("المبلغ", esc(fmt_money(res["amount"]))),
            ("النوع", esc(type_label(res["type"]))), ("النوع الفرعي", esc(res["subtype"] or "—")),
            ("الأولوية", esc(PRIORITY_AR[res["priority"]])), ("الدفع (محاكاة)", esc(res["payment_method"])),
            ("حالة الدفع", esc(res["payment_status"])), ("رقم التتبع", esc(res["barcode"]))])
        if res["suspicious"]:
            st.markdown('<div class="warn">⚠️ <b>سبب الاشتباه:</b><br>' + "<br>".join(esc(r) for r in res["reasons"])
                        + "</div>", unsafe_allow_html=True)
        sim_note("📱 <b>رسائل SMS محاكاة (لم تُرسل فعلياً):</b><br>" + "<br>".join(esc(m) for m in res["sms"]))
        st.caption("احفظ رقم التتبع، فيمكنك البحث به من صفحة «تتبع بالباركود».")


def page_login():
    setup()
    hero("دخول المسؤول", "هذه الصفحة لإدارة النظام فقط", "🔐")
    with st.form("login_form"):
        username = st.text_input("اسم المستخدم")
        password = st.text_input("كلمة المرور", type="password")
        ok = st.form_submit_button("دخول")
    if ok:
        try:
            st.session_state["user"] = system.login(username, password)
            st.rerun()
        except ValidationError as e:
            st.error(str(e))
    if system.default_admin_unchanged():
        st.caption(f"حساب المسؤول للتجربة: **{DEFAULT_ADMIN}** / **{DEFAULT_ADMIN_PASSWORD}**")


def page_beneficiaries():
    setup(admin_only=True)
    hero("المستفيدون", "إدارة المستفيدين وتسجيل توزيع المساعدات", "🏠")
    tabs = st.tabs(["➕ إضافة مستفيد", "📋 القائمة والبحث", "🔎 تفاصيل مستفيد", "📦 توزيع مساعدة"])
    with tabs[0]:
        c1, c2 = st.columns(2)
        with c1:
            name = st.text_input("اسم المستفيد *", key="b_name")
            nid = st.text_input("رقم التعريف *", key="b_id")
            phone = st.text_input("رقم الهاتف (اختياري)", key="b_phone")
        with c2:
            ntype = st.selectbox("نوع الاحتياج *", list(TYPES), format_func=type_label, key="b_type")
            level = st.selectbox("مستوى الاحتياج *", list(NEED_LEVELS), format_func=lambda k: NEED_LEVELS[k][0],
                                 key="b_level")
            fam = st.number_input("عدد أفراد الأسرة *", min_value=1, max_value=30, value=4, key="b_fam")
        prio, score, why = Beneficiary("x", "0", "", ntype, level, int(fam)).evaluate()
        st.caption(f"الأولوية المحسوبة: **{BEN_PRIORITY_AR[prio]}** ({score} نقاط) = " + "، ".join(why))
        st.caption("أولوية المستفيد تعتمد على بيانات احتياجه، وليس على مبلغ التبرع.")
        if st.button("حفظ المستفيد", key="b_save"):
            try:
                system.add_beneficiary(name, nid, phone, ntype, level, int(fam))
                st.success("تم تسجيل المستفيد ✅")
            except ValidationError as e:
                st.error(str(e))
    with tabs[1]:
        c1, c2 = st.columns([2, 1])
        q = c1.text_input("ابحثي بالاسم أو رقم التعريف", key="b_q")
        nt = c2.selectbox("نوع الاحتياج", [None] + list(TYPES), key="b_filter",
                          format_func=lambda t: "الكل" if t is None else TYPES[t][0])
        rows = system.list_beneficiaries(q, include_demo(), nt)
        st.caption(f"عدد النتائج: {len(rows)}")
        show_table([{"#": r["id"], "الاسم": r["name"], "رقم التعريف": r["national_id"],
                     "الاحتياج": TYPES[r["need_type"]][0], "المستوى": NEED_LEVELS[r["need_level"]][0],
                     "الأسرة": r["family_size"], "الأولوية": BEN_PRIORITY_AR[r["priority"]],
                     "الحالة": BEN_STATUS[r["status"]], "المستلم (المجموع)": r["received_total"],
                     "تجريبي": "🧪" if r["is_demo"] else ""} for r in rows])
    with tabs[2]:
        bens = system.list_beneficiaries("", include_demo())
        if not bens:
            st.info("لا يوجد مستفيدون بعد.")
        else:
            b = st.selectbox("اختر مستفيداً", bens, format_func=lambda r: f"{r['name']} - {r['national_id']}",
                             key="b_pick")
            kv([("الاسم", esc(b["name"])), ("رقم التعريف", esc(b["national_id"])), ("الهاتف", esc(b["phone"] or "—")),
                ("الاحتياج", esc(TYPES[b["need_type"]][0])), ("المستوى", esc(NEED_LEVELS[b["need_level"]][0])),
                ("الأسرة", esc(b["family_size"])), ("الأولوية", esc(BEN_PRIORITY_AR[b["priority"]])),
                ("الحالة", esc(BEN_STATUS[b["status"]]))])
            kv([("مجموع ما استلمه", esc(fmt_money(b["received_total"])))])
            show_table([{"الباركود": str(d["barcode"]), "نوع التبرع": TYPES[d["type"]][0], "المبلغ": d["amount"],
                         "ملاحظة": d["note"] or "—", "التاريخ": d["created_at"]}
                        for d in system.beneficiary_distributions(b["id"])])
            new = st.selectbox("تحديث حالة المستفيد يدوياً", ["Waiting", "Inactive"],
                               format_func=lambda s: BEN_STATUS[s], key="b_newstatus")
            st.caption("تتحقق حالة «استلم مساعدة» فقط عند تسجيل توزيع فعلي، ولا نفترضها.")
            if st.button("حفظ الحالة", key="b_setstatus"):
                system.set_beneficiary_status(b["id"], new)
                st.toast("تم التحديث")
                st.rerun()
    with tabs[3]:
        dons = system.list_donations(include_demo=include_demo(), only_status=("Accepted", "Partially Distributed"))
        if not dons:
            st.info("لا توجد تبرعات مقبولة بانتظار التوزيع.")
        else:
            d = st.selectbox("اختر تبرعاً مقبولاً", dons, key="dist_pick", format_func=lambda r: (
                f"{r['barcode']} - {r['donor_name']} - المتبقي {r['remaining']:,}"))
            distribution_form(d, "ben_page")


def page_donations():
    setup(admin_only=True)
    hero("التبرعات", "جدول كل التبرعات مع البحث والتصفية والإدارة", "🧾")
    donors = system.list_donors("", include_demo())
    c1, c2, c3 = st.columns(3)
    q = c1.text_input("بحث (باركود / متبرع / ملاحظات)", key="dn_q")
    dtype = c2.selectbox("النوع", [None] + list(TYPES), key="dn_type",
                         format_func=lambda t: "الكل" if t is None else TYPES[t][0])
    status = c3.selectbox("الحالة", [None] + list(STATUS), key="dn_status",
                          format_func=lambda s: "الكل" if s is None else STATUS[s][0])
    c4, c5, c6 = st.columns(3)
    donor = c4.selectbox("المتبرع", [None] + donors, key="dn_donor",
                         format_func=lambda d: "الكل" if d is None else d["name"])
    sort = c5.selectbox("الترتيب حسب", ["date", "amount", "priority", "status", "donor"], key="dn_sort",
                        format_func=lambda s: {"date": "التاريخ", "amount": "المبلغ", "priority": "الأولوية",
                                               "status": "الحالة", "donor": "المتبرع"}[s])
    order = c6.radio("الاتجاه", ["تنازلي", "تصاعدي"], horizontal=True, key="dn_order")
    rows = system.list_donations(q, dtype, status, donor["id"] if donor else None, sort,
                                 order == "تنازلي", include_demo())
    st.caption(f"عدد النتائج: {len(rows)}")
    show_table(donation_rows(rows))
    if rows:
        section("🔎 تفاصيل تبرع")
        pick = st.selectbox("اختر تبرع", rows, key="dn_pick", format_func=lambda r: (
            f"{r['barcode']} - {r['donor_name']} - {r['amount']:,} - {STATUS[r['status']][0]}"))
        donation_details(pick["id"], f"dn{pick['id']}")


def page_tracking():
    setup()
    hero("تتبع بالباركود", "أدخل رقم التتبع لتعرف مسار التبرع كاملاً", "🔎")
    code = st.text_input("رقم التتبع (الباركود)", placeholder=str(BARCODE_START), key="trk_code")
    if not code:
        st.info("أدخل رقم التتبع الذي ظهر بعد تسجيل التبرع.")
        return
    try:
        number = validate_barcode(code)
    except ValidationError as e:
        st.error(str(e))
        return
    don = system.get_donation(barcode=number)
    if not don:
        st.error("لم يُعثر على تبرع بهذا الرقم. تأكد من الرقم.")
        return
    st.markdown(status_badge(don["status"]), unsafe_allow_html=True)
    st.markdown(barcode_svg(don["barcode"]), unsafe_allow_html=True)
    st.caption("الباركود مرسوم بصيغة Code 39 (رسم SVG من الكود نفسه). وتعتمد قراءته بتطبيق المسح على جودة الشاشة.")
    kv([("المبلغ", esc(fmt_money(don["amount"]))), ("النوع", esc(type_label(don["type"]))),
        ("النوع الفرعي", esc(don["subtype"] or "—")), ("الأولوية", esc(PRIORITY_AR[don["priority"]])),
        ("المتبرع (بيانات مخفية جزئياً)", esc(f"{don['donor_name']} - {mask_phone(don['donor_phone'])}")),
        ("تاريخ التسجيل", esc(don["created_at"])), ("تم توزيعه", esc(fmt_money(don["distributed"]))),
        ("المتبقي", esc(fmt_money(don["remaining"])))])
    if don["suspicious_reason"]:
        st.markdown(f'<div class="warn">⚠️ <b>سبب الاشتباه:</b><br>{esc(don["suspicious_reason"])}</div>',
                    unsafe_allow_html=True)
    section("السجل الزمني الكامل (لهذا التبرع فقط)")
    timeline(system.history(don["id"]))


def page_reports():
    setup(admin_only=True)
    hero("التقارير", "حسابات مبنية على بيانات قاعدة البيانات مع فلترة بالتاريخ والنوع", "📈")
    c1, c2 = st.columns([1, 1])
    today = date.today()
    rng = c1.date_input("الفترة", value=(today - timedelta(days=365), today), key="rp_dates")
    types = c2.multiselect("الأنواع", list(TYPES), default=list(TYPES), format_func=lambda t: TYPES[t][0], key="rp_types")
    if isinstance(rng, (tuple, list)):
        if len(rng) != 2:
            st.info("اختر تاريخ البداية والنهاية.")
            return
        d_from, d_to = rng
    else:
        d_from = d_to = rng
    r = system.report(d_from, d_to, types, include_demo())
    stat_cards([
        ("💰", fmt_money(r["total"]), "المجموع النهائي (التبرعات المستلمة)", "gold"),
        ("🧾", r["count"], "عدد التبرعات", ""),
        ("🤝", r["donors"], "عدد المتبرعين", "teal"),
        ("🏆", fmt_money(r["max"]), "أعلى تبرع", "gold"),
        ("📦", fmt_money(r["distributed"]), "إجمالي الموزّع", "teal"),
        ("🧮", fmt_money(r["remaining"]), "إجمالي المتبقي", ""),
        ("🏠", r["served"], "مستفيدون استلموا مساعدة", "teal"),
        ("⚖️", f"{(r['distributed'] / r['total'] * 100) if r['total'] else 0:.1f}%", "نسبة الموزّع من المستلم", ""),
    ])
    st.caption("المجموع النهائي = التبرعات المقبولة والموزّعة فقط. المشبوهة والمحظورة والمرفوضة لا تدخل في المجموع.")
    a, b = st.columns(2)
    with a:
        section("إجمالي حسب النوع")
        show_table([{"النوع": TYPES[t][0], "العدد": n, "المبلغ المستلم": s} for t, n, s in r["by_type"]])
    with b:
        section("إجمالي حسب الحالة")
        show_table([{"الحالة": STATUS[s][0], "العدد": n, "المبلغ": a_} for s, n, a_ in r["by_status"]])
    if r["recv_vs_dist"]:
        section("المستلم مقابل الموزّع")
        names = [TYPES[t][0] for t, _, _ in r["recv_vs_dist"]]
        fig = go.Figure([go.Bar(name="المستلم", x=names, y=[x[1] for x in r["recv_vs_dist"]], marker_color=PALETTE[0]),
                         go.Bar(name="الموزّع", x=names, y=[x[2] for x in r["recv_vs_dist"]], marker_color=PALETTE[1])])
        fig.update_layout(barmode="group")
        show_chart(fig)
    if r["rows"]:
        ins = report_insights(r["rows"])
        section("📊 تحليل أعمق")
        m1, m2, m3 = st.columns(3)
        m1.metric("تبرعات مشتبهة", f"{ins['suspicious']} ({ins['suspicious_pct']:.1f}%)")
        m2.metric("متوسط التبرع", fmt_money(ins["avg"]))
        m3.metric("أكبر متبرع", ins["top_donors"][0][0] if ins["top_donors"] else "—")
        a2, b2 = st.columns(2)
        with a2:
            if ins["monthly"]:
                fig = go.Figure(go.Scatter(x=[m for m, _ in ins["monthly"]], y=[v for _, v in ins["monthly"]],
                                           mode="lines+markers", line=dict(color=PALETTE[0], width=3)))
                fig.update_layout(title="الاتجاه الشهري (المستلم)")
                show_chart(fig)
        with b2:
            if ins["top_donors"]:
                fig = go.Figure(go.Bar(x=[v for _, v in ins["top_donors"]][::-1],
                                       y=[n for n, _ in ins["top_donors"]][::-1], orientation="h",
                                       marker_color=PALETTE[1]))
                fig.update_layout(title="أعلى 5 متبرعين")
                show_chart(fig)
        if ins["priority"]:
            fig = go.Figure(go.Pie(labels=[PRIORITY_AR[k] for k in ins["priority"]],
                                   values=list(ins["priority"].values()), hole=0.55))
            fig.update_layout(title="التبرعات حسب الأولوية")
            show_chart(fig)
        buf = io.StringIO()
        w = csv.writer(buf)
        w.writerow(["barcode", "donor", "amount", "type", "subtype", "priority", "status", "created_at"])
        w.writerows(r["rows"])
        st.download_button("⬇️ تنزيل التقرير CSV", buf.getvalue().encode("utf-8-sig"), "report.csv", "text/csv")


def page_settings():
    setup(admin_only=True)
    hero("الإعدادات (المسؤول)", "الحد الآمن، الهدف، والبيانات التجريبية", "⚙️")
    note("هذه الصفحة للمسؤول فقط. تسجيل الدخول تعليمي وبسيط: كلمات المرور مشفّرة، لكن لا يوجد تحديد لمحاولات الدخول ولا HTTPS.")
    if system.default_admin_unchanged():
        st.warning("حساب المسؤول ما يزال بكلمة المرور الافتراضية. غيّرها بتعيين المتغير ADMIN_PASSWORD قبل إنشاء قاعدة البيانات.")
    section("🛡️ كشف الاشتباه (Rule-Based Fraud Detection)")
    st.markdown("القواعد: ① **AI_System**: المبلغ 10 مليون أو أكثر. ② **AdvancedAI**: المبلغ يساوي **الحد الآمن** أو أكثر. "
                "③ **AdvancedAI**: تبرع مالي يساوي 70% من الحد الآمن أو أكثر. "
                "هذه شروط برمجية (If/Else) و**ليست ذكاءً اصطناعياً حقيقياً**. يُحفظ التبرع المشبوه بحالة «مشبوه» مع السبب ولا يُحذف.")
    limit = st.number_input(f"الحد الآمن ({CURRENCY})", min_value=1, value=system.get_safe_limit(), step=5000, key="st_limit")
    if st.button("حفظ الحد الآمن", key="st_save_limit"):
        try:
            system.set_safe_limit(limit)
            st.success("تم حفظ الحد الآمن. ينطبق على التبرعات الجديدة.")
        except ValidationError as e:
            st.error(str(e))
    section("🎯 هدف التبرعات")
    goal = st.number_input(f"الهدف ({CURRENCY})", min_value=1, value=system.get_goal(), step=100000, key="st_goal")
    if st.button("حفظ الهدف", key="st_save_goal"):
        system.set_goal(goal)
        st.success("تم حفظ الهدف.")
    section("🧪 البيانات التجريبية")
    st.caption("تُضاف بعلامة is_demo ولا تختلط بالحقيقية (ويمكن إخفاؤها من القائمة الجانبية).")
    c1, c2 = st.columns(2)
    if c1.button("➕ تحميل بيانات تجريبية", key="st_seed"):
        try:
            system.seed_demo()
            st.success("تم تحميل البيانات التجريبية 🧪")
        except ValidationError as e:
            st.warning(str(e))
    sure = c2.checkbox("أؤكد حذف التجريبية", key="st_sure")
    if c2.button("🗑️ حذف البيانات التجريبية", key="st_rm") and sure:
        system.remove_demo()
        st.success("تم حذف البيانات التجريبية فقط.")


# =====================================================================
# 9) القائمة الجانبية  Navigation
# =====================================================================
init_db()
system.ensure_admin()
if not is_admin():                      # زائر: تبرع وتتبع فقط + دخول المسؤول
    pages = [
        st.Page(page_new_donation, title="تبرع جديد", icon=":material/volunteer_activism:", default=True, url_path="new-donation"),
        st.Page(page_tracking, title="تتبع بالباركود", icon=":material/qr_code_scanner:", url_path="tracking"),
        st.Page(page_login, title="دخول المسؤول", icon=":material/login:", url_path="login"),
    ]
else:
    pages = [
        st.Page(page_dashboard, title="لوحة التحكم", icon=":material/dashboard:", default=True, url_path="dashboard"),
        st.Page(page_explore, title="مجالات التبرع", icon=":material/category:", url_path="explore"),
        st.Page(page_donors, title="المتبرعون", icon=":material/groups:", url_path="donors"),
        st.Page(page_new_donation, title="تبرع جديد", icon=":material/volunteer_activism:", url_path="new-donation"),
        st.Page(page_beneficiaries, title="المستفيدون", icon=":material/diversity_1:", url_path="beneficiaries"),
        st.Page(page_donations, title="التبرعات", icon=":material/receipt_long:", url_path="donations"),
        st.Page(page_tracking, title="تتبع بالباركود", icon=":material/qr_code_scanner:", url_path="tracking"),
        st.Page(page_reports, title="التقارير", icon=":material/bar_chart:", url_path="reports"),
        st.Page(page_settings, title="الإعدادات", icon=":material/settings:", url_path="settings"),
    ]
pg = st.navigation(pages)
pg.run()
