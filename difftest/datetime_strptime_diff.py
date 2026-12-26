"""Differential test: the Lean model of `LocaleTime`, `_findall`, `_fixmonths` and
`_strptime_time` (lean/PyLean/Datetime/StrptimeLocale.lean) vs. Lib/_strptime.py.

Usage: python3 difftest/datetime_strptime_diff.py [--cases N] [--seed S]

`LocaleTime` reads the C locale through `time.strftime`, `calendar`'s name tables,
`_getlang()` and `time.tzname`/`time.daylight`. The model takes these as an environment, so a
case carries the environment as tables (see StrptimeLocaleDiff.lean):

* fake locales, generated at random: name tables, `%c %x %X %r` formats, AM/PM strings,
  alternative digits, time zone names, and failures of any of these, served to the real
  `_strptime` by replacing its `time`, `calendar` and `_getlang` globals with a small
  strftime over the tables; every `time.strftime` call is recorded and sent to the model;
* real locales: every locale of `locale -a`, and every locale compiled into
  $STRPTIME_LOCPATH (default ~/pf/tmp/strploc, built with `localedef`), each under several
  `TZ` values and hash seeds, run in a subprocess with LC_ALL and TZ set; the subprocess
  records the real calls the same way.

`STRP_MODULE=name` tests another copy of `_strptime` on `sys.path` (for mutants).
"""

import concurrent.futures
import json
import os
import random
import subprocess
import sys
import time
import warnings

import common

STRP = os.environ.get("STRP_MODULE", "_strptime")
_strptime = __import__(STRP)
LocaleTime = _strptime.LocaleTime


def S(s):
    return [ord(c) for c in s]


def res_of(thunk):
    try:
        return {"ok": thunk()}
    except Exception as e:
        return {"exc": type(e).__name__, "msg": str(e)}


def enc_res(r, enc):
    return {"ok": enc(r["ok"])} if "ok" in r else r


class Recorder:
    """Stands in for the `time`, `calendar` and `_getlang` that `_strptime` uses, either
    serving a fake locale (`fake`) or passing through to the real modules, and records
    every answer for the model."""

    struct_time = time.struct_time

    def __init__(self, fake=None):
        self.fake = fake
        self.sf = []
        self.reads = {"tzname": [], "daylight": []}
        self.lang = []
        self.tzset_res = {"ok": None}
        self.names = {k: [] for k in ("day_abbr", "day_name", "month_abbr", "month_name")}

    # time
    def strftime(self, fmt, tt):
        tt = tuple(tt)
        try:
            v = self.fake.strftime(fmt, tt) if self.fake else time.strftime(fmt, tt)
        except Exception as e:
            self.sf.append([S(fmt), list(tt), {"exc": type(e).__name__, "msg": str(e)}])
            raise
        self.sf.append([S(fmt), list(tt), {"ok": S(v)}])
        return v

    def tzset(self):
        if self.fake:
            k = self.fake.tzset
            if k == "attr":
                self.tzset_res = {"exc": "AttributeError", "msg": "tzset"}
                raise AttributeError("tzset")
            if k == "val":
                self.tzset_res = {"exc": "ValueError", "msg": "tzset failed"}
                raise ValueError("tzset failed")
        else:
            time.tzset()

    def _read(self, k):
        n = len(self.reads[k])
        if self.fake:
            v = getattr(self.fake, k + ("0" if n == 0 else "1"))
        else:
            v = getattr(time, k)
        self.reads[k].append(v)
        return v

    tzname = property(lambda self: self._read("tzname"))
    daylight = property(lambda self: self._read("daylight"))

    # _getlang
    def getlang(self):
        n = len(self.lang)
        try:
            v = self.fake.lang(n) if self.fake else REAL_GETLANG()
        except Exception as e:
            self.lang.append({"exc": type(e).__name__, "msg": str(e)})
            raise
        self.lang.append({"ok": v})
        return v

    def env(self):
        tz = self.reads["tzname"]
        dl = self.reads["daylight"]
        if self.fake:
            tz0, dl0 = self.fake.tzname0, self.fake.daylight0
            tz1, dl1 = self.fake.tzname1, self.fake.daylight1
        else:
            tz0 = tz[0] if tz else time.tzname
            dl0 = dl[0] if dl else time.daylight
            tz1 = tz[1] if len(tz) > 1 else tz0
            dl1 = dl[1] if len(dl) > 1 else dl0
        names = {}
        for k, n in (("day_abbr", 7), ("day_name", 7), ("month_abbr", 13), ("month_name", 13)):
            if self.fake:
                names[k] = [enc_res(res_of(lambda i=i: self.fake.name(k, i)), S) for i in range(n)]
            else:
                names[k] = self.names[k]
        lang = [enc_res(r, lambda v: [None if x is None else S(x) for x in v]) for r in self.lang]
        if self.fake:
            lang = [enc_res(res_of(lambda i=i: self.fake.lang(i)), lambda v: [None if x is None else S(x) for x in v])
                    for i in range(2)]
        # frozenset orders of this process, built as __calc_timezone builds them
        orders = [[S(x) for x in frozenset({"utc", "gmt", tz0[0].lower()})],
                  [S(x) for x in frozenset({tz0[1].lower()})]]
        return {"sf": self.sf, "da": names["day_abbr"], "dn": names["day_name"], "ma": names["month_abbr"],
                "mn": names["month_name"], "lang": lang, "tzset": self.tzset_res,
                "tz0": [S(tz0[0]), S(tz0[1])], "dl0": dl0, "tz1": [S(tz1[0]), S(tz1[1])], "dl1": dl1,
                "orders": orders}


class Names:
    def __init__(self, rec, key):
        self.rec, self.key = rec, key

    def __getitem__(self, i):
        if self.rec.fake:
            return self.rec.fake.name(self.key, i)
        try:
            v = getattr(REAL_CAL, self.key)[i]
        except Exception as e:
            self.rec.names[self.key].append({"exc": type(e).__name__, "msg": str(e)})
            raise
        self.rec.names[self.key].append({"ok": S(v)})
        return v


class Cal:
    def __init__(self, rec):
        for k in ("day_abbr", "day_name", "month_abbr", "month_name"):
            setattr(self, k, Names(rec, k))


import calendar as REAL_CAL  # noqa: E402

REAL_GETLANG = _strptime._getlang


def run_patched(rec, thunk):
    saved = (_strptime.time, _strptime.calendar, _strptime._getlang)
    _strptime.time, _strptime.calendar, _strptime._getlang = rec, Cal(rec), rec.getlang
    try:
        return res_of(thunk)
    finally:
        _strptime.time, _strptime.calendar, _strptime._getlang = saved


def enc_alt(a):
    if a is None:
        return {"t": "none"}
    return {"t": "tup" if isinstance(a, tuple) else "lst", "v": [S(x) for x in a]}


def enc_lt(lt):
    return {"lang": [None if x is None else S(x) for x in lt.lang], "aw": [S(x) for x in lt.a_weekday],
            "fw": [S(x) for x in lt.f_weekday], "am": [S(x) for x in lt.a_month], "fm": [S(x) for x in lt.f_month],
            "ap": [S(x) for x in lt.am_pm], "alt": enc_alt(lt.LC_alt_digits), "tz": enc_tz(lt),
            "dt": [S(lt.LC_date_time), S(lt.LC_date), S(lt.LC_time), S(lt.LC_time_ampm)]}


def enc_tz(lt):
    return [S(lt.tzname[0]), S(lt.tzname[1]), lt.daylight, [S(x) for x in lt.timezone[0]],
            [S(x) for x in lt.timezone[1]]]


# ---------------------------------------------------------------- fake locales

WORDS = ["Mon", "Monday", "Tue", "Mar", "March", "mars", "Mär", "März", "dec", "İstanbul", "Ağustos", "Şubat",
         "Kasım", "i̇la", "Mi̇", "Σάββατο", "ΣΑΒ", "ΜΆΡ", "Straße", "ẞX", "юни", "Март", "月", "3月", "十二月",
         "Ene.", "ene", "AM", "PM", "am", "pm", "a.m.", "p.m.", "UTC", "GMT", "-03", "+0530", "CET", "1999", "99",
         "22", "17", "03", "3", "2", "10", "11", "00", "44", "55", "76", "%", "%d", "a%b", "", " ", "x", "X", "de",
         "W", "Wed", "Wednesday", "mer.", "mercredi", "mié", "ﬁ", "ǅ", "ΐ", "٣", "٢٢", "۱۷", "१०"]
ALT_SETS = ["0123456789", "٠١٢٣٤٥٦٧٨٩", "۰۱۲۳۴۵۶۷۸۹", "०१२३४५६७८९", "၀၁၂၃၄၅၆၇၈၉", "০১২৩৪৫৬৭৮৯",
            "𝟎𝟏𝟐𝟑𝟒𝟓𝟔𝟕𝟖𝟗", "٠١٢٣٤٥٦٧٨9"]
LZH = list(_strptime.lzh_TW_alt_digits)
DIRS = ["%a", "%A", "%b", "%B", "%d", "%e", "%m", "%y", "%Y", "%H", "%I", "%M", "%S", "%p", "%Z", "%j", "%C",
        "%U", "%W", "%w", "%Od", "%Om", "%Oy", "%OH", "%OM", "%OS", "%OI", "%OC", "%Ow", "%Ey", "%EC", "%%",
        "%R", "%T", "%D", "%h", "%n"]
LITS = [" ", " ", "/", "-", ".", ",", ":", "de", "г.", "年", "月", "日", "T", "11", "00", "utc", "pm", "1",
        "x", "Mar", " -03", "%%", "İ", " "]
REAL_FMTS = {"c": ["%a %b %e %H:%M:%S %Y", "%a %d %b %Y %r %Z", "%A %d %B %Y %H:%M:%S", "%Y年%m月%d日 %H時%M分%S秒",
                   "%a %d %b %Y %I:%M:%S %p", "%Oy/%Om/%Od %OH:%OM:%OS", "%Y m. %B %d d. %H:%M:%S"],
             "x": ["%m/%d/%y", "%Y-%m-%d", "%d.%m.%Y", "%d/%m/%Y", "%Oy/%Om/%Od", "%e %B %Y", "%d %b %Y"],
             "X": ["%H:%M:%S", "%I:%M:%S %p", "%OH:%OM:%OS", "%H.%M.%S", "%p %I:%M:%S", "%H:%M:%S %Z"],
             "r": ["%I:%M:%S %p", "%I:%M:%S ", "%p %OI:%OM:%OS", "", "%H:%M:%S"]}
TZS = ["UTC", "GMT", "-03", "+0530", "CET", "CEST", "EST", "EDT", "XXX", "utc+1", "UTC+1", "", "İST", "Σ",
       "pm", "1999", "17", "%", "MAR", "-02", "Mar", "+03", "11"]


def rword(rng):
    k = rng.random()
    if k < 0.6:
        return rng.choice(WORDS)
    if k < 0.9:
        return rng.choice(WORDS) + rng.choice(["", " ", ".", "-"]) + rng.choice(WORDS)
    return "".join(rng.choice("aAbİi̇ıI0123%. ٣") for _ in range(rng.randint(0, 4)))


def rfmt(rng, k):
    if rng.random() < 0.5:
        return rng.choice(REAL_FMTS[k])
    return "".join(rng.choice(DIRS) if rng.random() < 0.6 else rng.choice(LITS) for _ in range(rng.randint(0, 7)))


class FakeLocale:
    def __init__(self, rng):
        self.rng = rng
        base_d = [rword(rng) for _ in range(7)]
        base_m = [rword(rng) for _ in range(12)]
        if rng.random() < 0.5:   # distinct, realistic names
            base_d = ["Monday", "Tuesday", "Wednesday", "Thursday", "Friday", "Saturday", "Sunday"]
            base_m = ["January", "February", "March", "April", "May", "June", "July", "August", "September",
                      "October", "November", "December"]
            if rng.random() < 0.3:
                base_m = ["Ocak", "Şubat", "Mart", "Nisan", "Mayıs", "Haziran", "Temmuz", "Ağustos", "Eylül",
                          "Ekim", "Kasım", "Aralık"]
            if rng.random() < 0.2:
                base_m = [f"{i}月" for i in range(1, 13)]
        self.day_name = list(base_d)
        self.day_abbr = [d[:rng.choice([3, 3, 2, 10])] for d in base_d]
        self.month_name = list(base_m)
        self.month_abbr = [m[:rng.choice([3, 3, 4, 10])] for m in base_m]
        for t in (self.day_name, self.day_abbr, self.month_name, self.month_abbr):
            if rng.random() < 0.15:
                i = rng.randrange(len(t))
                t[i] = rword(rng)
        self.ampm = rng.choice([["AM", "PM"], ["am", "pm"], ["", ""], [" ", " "], ["a.m.", "p.m."],
                                [rword(rng), rword(rng)], ["午前", "午後"], ["ص", "م"]])
        self.fmts = {k: rfmt(rng, k) for k in "cxXr"}
        k = rng.random()
        if k < 0.35:
            self.alt = None
        elif k < 0.8:
            ds = rng.choice(ALT_SETS)
            lead = rng.random() < 0.7
            self.alt = [(ds[n // 10] + ds[n % 10]) if (lead or n >= 10) else ds[n] for n in range(100)]
            if rng.random() < 0.3:
                self.alt = self.alt[:rng.randint(1, 100)]
        else:
            self.alt = LZH
        self.translate = rng.choice([None, None, None] + ALT_SETS) if rng.random() < 0.3 else None
        self.tzname0 = (rng.choice(TZS), rng.choice(TZS))
        self.daylight0 = rng.choice([0, 0, 1, 1, 2, -1])
        self.tzname1, self.daylight1 = self.tzname0, self.daylight0
        if rng.random() < 0.1:
            self.tzname1 = (rng.choice(TZS), self.tzname0[1])
        if rng.random() < 0.1:
            self.daylight1 = rng.choice([0, 1])
        self.tzset = rng.choice([None] * 18 + ["attr", "val"])
        lang = rng.choice([(None, None), ("en_US", "UTF-8"), ("sv_SE", "UTF-8"), ("tr_TR", None)])
        self.langs = [lang, lang]
        if rng.random() < 0.1:
            self.langs[1] = ("de_DE", "UTF-8")
        self.lang_fail = rng.choice([None] * 30 + [0, 1])
        self.fail = None
        if rng.random() < 0.08:
            self.fail = (rng.choice(["%p", "%x%X", "%x %X", "%c", "%x", "%X", "%r", "%OC", "%Oy", "%OI"]),
                         rng.choice([None, (1999, 3, 17, 22, 44, 55, 2, 76, 0), (1999, 1, 3, 1, 1, 1, 6, 3, 0),
                                     (1999, 7, 17, 22, 44, 55, 2, 76, 0), (1999, 3, 17, 22, 44, 55, 5, 76, 0)]))
        self.name_fail = []
        while rng.random() < 0.08:
            self.name_fail.append((rng.choice(["day_abbr", "day_name", "month_abbr", "month_name"]), rng.randrange(13)))

    def lang(self, i):
        if self.lang_fail == i:
            raise ValueError("unknown locale: xx")
        return self.langs[i]

    def name(self, key, i):
        if (key, i) in self.name_fail:
            raise ValueError(f"no name {key} {i}")
        if key.startswith("month"):
            if i == 0:
                return ""
            return getattr(self, key)[i - 1]
        return getattr(self, key)[i]

    def num(self, n, width, alt):
        if alt and self.alt is not None and n < len(self.alt):
            return self.alt[n]
        if width == "e":
            return "%2d" % n
        return str(n).zfill(width)

    def render(self, fmt, tt, depth=0):
        y, mo, d, h, mi, s, wd, yd, dst = tt
        out = []
        i = 0
        while i < len(fmt):
            c = fmt[i]
            if c != "%" or i + 1 >= len(fmt):
                out.append(c)
                i += 1
                continue
            j = i + 1
            alt = False
            if fmt[j] in "OE" and j + 1 < len(fmt):
                alt = fmt[j] == "O"
                j += 1
            k = fmt[j]
            i = j + 1
            if k in "cxXr" and depth < 2:
                out.append(self.render(self.fmts[k], tt, depth + 1))
            elif k == "T":
                out.append(self.render("%H:%M:%S", tt, depth + 1))
            elif k == "R":
                out.append(self.render("%H:%M", tt, depth + 1))
            elif k == "D":
                out.append(self.render("%m/%d/%y", tt, depth + 1))
            elif k == "a":
                out.append(self.day_abbr[wd % 7])
            elif k == "A":
                out.append(self.day_name[wd % 7])
            elif k in "bh":
                out.append(self.month_abbr[(mo - 1) % 12])
            elif k == "B":
                out.append(self.month_name[(mo - 1) % 12])
            elif k == "p":
                out.append(self.ampm[h >= 12])
            elif k == "Z":
                out.append(self.tzname0[dst > 0])
            elif k == "n":
                out.append("\n")
            elif k == "%":
                out.append("%")
            else:
                v = {"d": (d, 2), "e": (d, "e"), "m": (mo, 2), "y": (y % 100, 2), "Y": (y, 1), "H": (h, 2),
                     "I": ((h + 11) % 12 + 1, 2), "M": (mi, 2), "S": (s, 2), "j": (yd, 3), "C": (y // 100, 2),
                     "w": ((wd + 1) % 7, 1), "U": ((yd + 6 - (wd + 1) % 7) // 7, 2),
                     "W": ((yd + 6 - wd) // 7, 2)}.get(k)
                if v is None:
                    out.append("%" + ("O" if alt else "") + k)
                else:
                    out.append(self.num(v[0], v[1], alt))
        r = "".join(out)
        if self.translate and depth == 0:
            r = r.translate({48 + n: self.translate[n] for n in range(10)})
        return r

    def strftime(self, fmt, tt):
        if self.fail and self.fail[0] == fmt and (self.fail[1] is None or self.fail[1] == tt):
            raise ValueError("fake strftime failure")
        return self.render(fmt, tt)


# ---------------------------------------------------------------- real locales

REAL_TZ = ["UTC", "America/Sao_Paulo", "Europe/Berlin", "Asia/Tokyo", "Asia/Kolkata", "America/New_York",
           "Etc/GMT+5", "Asia/Dubai", "Pacific/Chatham", "<UTC+1>-1", "EST5EDT", "Europe/Istanbul"]
REAL = None


def probe_main():
    """Subprocess body: LocaleTime() in the real locale, with the calls recorded."""
    import locale
    locale.setlocale(locale.LC_ALL, "")
    rec = Recorder()
    r = run_patched(rec, lambda: enc_lt(LocaleTime()))
    print(json.dumps({"env": rec.env(), "py": r}))


def real_cases(rng):
    locs = []
    try:
        for l in subprocess.run(["locale", "-a"], capture_output=True, text=True).stdout.split():
            locs.append((l, None))
    except OSError:
        pass
    lp = os.path.expanduser(os.environ.get("STRPTIME_LOCPATH", "~/pf/tmp/strploc"))
    if os.path.isdir(lp):
        locs += [(l, lp) for l in sorted(os.listdir(lp))]
    jobs = []
    for l, path in locs:
        for tz in rng.sample(REAL_TZ, 4) + ["America/Sao_Paulo"]:
            env = dict(os.environ, LC_ALL=l, TZ=tz, PYTHONHASHSEED=str(rng.randrange(2 ** 32)))
            if path:
                env["LOCPATH"] = path
            jobs.append(env)

    def run(env):
        p = subprocess.run([sys.executable, os.path.abspath(__file__), "--probe"], env=env,
                           capture_output=True, text=True, timeout=60)
        if p.returncode != 0:
            return None
        d = json.loads(p.stdout)
        return {"mod": "datetime", "fn": "slt_init", "env": d["env"], "_py": d["py"],
                "_where": [env["LC_ALL"], env["TZ"]]}

    with concurrent.futures.ThreadPoolExecutor(8) as ex:
        out = [c for c in ex.map(run, jobs) if c]
    return out


# ---------------------------------------------------------------- cases

def rand_list(rng, fl, key, n):
    t = []
    for i in range(n):
        try:
            t.append(fl.name(key, i).lower())
        except ValueError:
            t.append(rword(rng).lower())
    if rng.random() < 0.1:
        t = t[:rng.randint(0, n)]
    if rng.random() < 0.2 and t:
        t[rng.randrange(len(t))] = rword(rng).lower()
    return t


def rand_alt(rng):
    k = rng.random()
    if k < 0.3:
        return None
    if k < 0.45:
        return ()
    if k < 0.6:
        return tuple(LZH)
    ds = rng.choice(ALT_SETS)
    a = [ds[n // 10] + ds[n % 10] for n in range(100)]
    if rng.random() < 0.3:
        a[:10] = ds
    if rng.random() < 0.3:
        a = a[:rng.randint(0, 100)]
    return a if rng.random() < 0.8 else tuple(a)


def method_case(rng, fn):
    fl = FakeLocale(rng)
    rec = Recorder(fl)
    obj = object.__new__(LocaleTime)
    c = {"mod": "datetime", "fn": fn}
    if fn == "slt_weekday":
        r = run_patched(rec, lambda: (obj._LocaleTime__calc_weekday(),
                                      [[S(x) for x in obj.a_weekday], [S(x) for x in obj.f_weekday]])[1])
    elif fn == "slt_month":
        r = run_patched(rec, lambda: (obj._LocaleTime__calc_month(),
                                      [[S(x) for x in obj.a_month], [S(x) for x in obj.f_month]])[1])
    elif fn == "slt_ampm":
        r = run_patched(rec, lambda: (obj._LocaleTime__calc_am_pm(), [S(x) for x in obj.am_pm])[1])
    elif fn == "slt_alt":
        r = run_patched(rec, lambda: (obj._LocaleTime__calc_alt_digits(), enc_alt(obj.LC_alt_digits))[1])
    elif fn == "slt_tz":
        r = run_patched(rec, lambda: (obj._LocaleTime__calc_timezone(), enc_tz(obj))[1])
    elif fn in ("slt_fmt_month", "slt_fmt_weekday"):
        mon = fn == "slt_fmt_month"
        f = rand_list(rng, fl, "month_name" if mon else "day_name", 13 if mon else 7)
        a = rand_list(rng, fl, "month_abbr" if mon else "day_abbr", 13 if mon else 7)
        if rng.random() < 0.3:
            a = list(f)
        d = rng.choice(["%c", "%x", "%X", "%r"])
        if mon:
            obj.f_month, obj.a_month = f, a
        else:
            obj.f_weekday, obj.a_weekday = f, a
        meth = obj._LocaleTime__find_month_format if mon else obj._LocaleTime__find_weekday_format

        def go():
            lst, fmt = meth(d)
            return None if lst is None else [[S(x) for x in lst], S(fmt)]
        r = run_patched(rec, go)
        c.update(f=[S(x) for x in f], a=[S(x) for x in a], d=S(d))
    else:  # slt_dt
        obj.f_weekday = rand_list(rng, fl, "day_name", 7)
        obj.a_weekday = rand_list(rng, fl, "day_abbr", 7)
        obj.f_month = rand_list(rng, fl, "month_name", 13)
        obj.a_month = rand_list(rng, fl, "month_abbr", 13)
        obj.am_pm = [x.lower().strip() for x in fl.ampm]
        if rng.random() < 0.05:
            obj.am_pm = obj.am_pm[:rng.randint(0, 1)]
        obj.LC_alt_digits = fl.alt if rng.random() < 0.6 else rand_alt(rng)
        if isinstance(obj.LC_alt_digits, list) and rng.random() < 0.5:
            obj.LC_alt_digits = list(obj.LC_alt_digits)
        tzs = [[t.lower() for t in rng.sample(TZS, rng.randint(0, 3))] for _ in range(rng.choice([2, 2, 1, 3]))]
        obj.timezone = tuple(tzs)
        r = run_patched(rec, lambda: (obj._LocaleTime__calc_date_time(),
                                      [S(obj.LC_date_time), S(obj.LC_date), S(obj.LC_time), S(obj.LC_time_ampm)])[1])
        c.update(fw=[S(x) for x in obj.f_weekday], aw=[S(x) for x in obj.a_weekday], fm=[S(x) for x in obj.f_month],
                 am=[S(x) for x in obj.a_month], ap=[S(x) for x in obj.am_pm], alt=enc_alt(obj.LC_alt_digits),
                 tz=[[S(t) for t in x] for x in tzs])
    c["env"] = rec.env()
    c["_py"] = r
    return c


def init_case(rng):
    fl = FakeLocale(rng)
    rec = Recorder(fl)
    r = run_patched(rec, lambda: enc_lt(LocaleTime()))
    return {"mod": "datetime", "fn": "slt_init", "env": rec.env(), "_py": r}


ALPH = ["a", "b", "ab", "aa", "i̇", "İ", "x", "%", "١"]


def findall_case(rng):
    h = "".join(rng.choice(ALPH) for _ in range(rng.randint(0, 10)))
    n = "".join(rng.choice(ALPH) for _ in range(rng.choice([0, 1, 1, 1, 2, 3])))
    if rng.random() < 0.3 and h:
        i = rng.randrange(len(h))
        n = h[i:i + rng.randint(1, 3)]
    return {"mod": "datetime", "fn": "slt_findall", "h": S(h), "n": S(n),
            "_py": res_of(lambda: list(_strptime._findall(h, n)))}


def fix_case(rng):
    ms = [rng.choice(["mart", "i̇", "Mi̇mi̇", "İ", "ii̇", "i̇̇", "kasım", "", "ı̇", "İ", "i̇i̇i̇",
                      rword(rng).lower()]) for _ in range(rng.randint(0, 6))]
    return {"mod": "datetime", "fn": "slt_fix", "months": [S(m) for m in ms],
            "_py": res_of(lambda: [S(x) for x in _strptime._fixmonths(ms)])}


DT = None


def struct_case(rng):
    global DT
    if DT is None:
        import datetime_diff
        DT = datetime_diff
    c = DT.gen_strp_tail(rng, {"mod": "datetime", "lt": DT.LOCALE})
    if c is None:
        return None
    c["fn"] = "slt_struct"

    def go():
        with warnings.catch_warnings():
            warnings.simplefilter("ignore")
            st = _strptime._strptime_time(c["s"], c["format"])
        return list(st) + [st.tm_zone, st.tm_gmtoff]
    c["_py"] = res_of(go)
    return c


# ---------------------------------------------------------------- the whole call

def enc_exc(e):
    return {"exc": type(e).__name__, "msg": str(e.args[0] if type(e) is KeyError else e)}


class Boom(Exception):
    pass


ERRS = [ValueError("e1"), KeyError("e2"), KeyError("\\s"), TypeError("e3"), Boom("e4"), UserWarning("e5"), KeyError("a\\b\\c")]
ZONES = [("UTC", "UTC", 0), ("CET", "CEST", 1), ("CET", "CET", 1), ("GMT", "GMT", 1), ("EST", "EDT", 1), ("CET", "CEST", 0),
         ("X", "X", 0), ("utc", "x.y", 1)]
LANGS = [(None, None), ("en_US", "UTF-8"), ("tr_TR", None)]
WHOLE_KEYS = sorted(dict(_strptime.TimeRE())) + ["Q", "", "-d", "E", "Ez", "\\s"]
DIRECTIVES = list("aAbBcCdDefFGHIjklmMnpPrRStTuUVwWxXyYzZ%") + ["Od", "Oe", "OC", "Oy", "Om", "OH", "OI", "OM", "OS", "Ow", "Op", ":z",
                                                               "", "Q", "E", "-d", "5Y", "\\", ":", "_^e", " ", "\n", "Ey", "O", "0#d", "O:", "%Y"]
SEPS = ["", " ", "  ", "/", "-", ":", ".", "'", "\t\n", "[", "\\", "(", "\u2003", "é", "|", "%", "\x1c", "^$*+?){]}"]
GOOD = ["%Y-%m-%d", "%d %B %Y %H:%M:%S", "%d/%m/%y", "%H:%M", "%I:%M %p", "%Y %j", "%Y %U %w", "%Y %W %a", "%G %V %u", "%G-W%V-%A",
        "%Y-%m-%dT%H:%M:%S.%f%z", "%Y%:z", "%Y %Z", "%b %e", "%m %e", "%Oy %OC", "%OC%Oy %Om", "%C %y", "%V %Y", "%V %a", "%G %j", "%G %Y",
        "%V %u %Y", "%j %Y %a", "%U %a", "%W %w %y", "%f", "%z", "%:z", "%Z", "%Oy", "%Y %Od %Om", "%d %d %Y", "%d", "%Q", "abc", "%",
        "%c", "%x", "%X", "%r", "%F", "%D", "%T", "%R", "%e", "%Y %U", "%G %V %w %f", "%y %U %a", "%Oy %U %w", "%y %OC %W %a"]


def whole_format(rng):
    k = rng.random()
    if k < 0.6:
        return rng.choice(GOOD)
    if k < 0.7:
        return rng.choice(SEPS) + rng.choice(GOOD) + rng.choice(SEPS)
    return "".join(rng.choice(SEPS) + ("%" + rng.choice(DIRECTIVES) if rng.random() < 0.8 else rng.choice("ab"))
                   for _ in range(rng.randint(0, 4)))


def whole_data(rng, fmt, lt):
    """A text that the format often matches."""
    alt = lt.LC_alt_digits or [str(i) for i in range(100)]

    def number(lo, hi, w):
        n = rng.choice([lo, hi, rng.randint(lo, hi), rng.randint(lo, hi)])
        return rng.choice([str(n).zfill(w), str(n).zfill(w), str(n), "%2d" % n])

    def o(lo, hi):
        n = rng.randint(lo, hi)
        return alt[n] if n < len(alt) and rng.random() < 0.8 else str(n).zfill(2)

    def off(colon):
        c = ":" if colon else rng.choice(["", ":"])
        r = rng.choice("+-") + "%02d" % rng.choice([0, 5, 23, 24, 99]) + c + "%02d" % rng.randint(0, 59)
        if rng.random() < 0.6:
            r += rng.choice([c, c, "", ":"]) + "%02d" % rng.randint(0, 59)
            if rng.random() < 0.5:
                r += "." + str(rng.randint(0, 999999))[:rng.randint(1, 6)]
        return rng.choice([r, r, r, r, "Z", "", "+٠٥٣٠"])

    def case(x):
        return rng.choice([x, x, x.upper(), x.title(), x.replace("i̇", "İ")])

    def one(d):
        if d in ("d", "e"):
            return number(1, 31, 2) if rng.random() < 0.7 else "29"
        if d == "m":
            return number(1, 12, 2) if rng.random() < 0.6 else "2"
        if d == "f":
            return str(rng.randint(0, 999999))[:rng.randint(1, 6)]
        t = {"H": (0, 23, 2), "k": (0, 23, 2), "I": (1, 12, 2), "l": (1, 12, 2), "j": (0, 366, 3), "M": (0, 59, 2), "S": (0, 61, 2),
             "U": (0, 53, 2), "W": (0, 53, 2), "V": (0, 53, 2), "w": (0, 6, 1), "u": (1, 7, 1)}.get(d)
        if t:
            return number(*t)
        if d == "y":
            return rng.choice(["68", "69", "00", "99", "%02d" % rng.randint(0, 99)])
        if d in ("Y", "G"):
            return rng.choice(["0000", "0001", "9999", "1900", "2000", "2020", "%04d" % rng.randint(1, 9999)])
        names = {"A": lt.f_weekday, "a": lt.a_weekday, "B": lt.f_month[1:], "b": lt.a_month[1:], "p": lt.am_pm, "P": lt.am_pm, "Op": lt.am_pm,
                 "Z": [x for z in lt.timezone for x in z]}.get(d)
        if names:
            return case(rng.choice(names))
        if d == "z":
            return off(False)
        if d == ":z":
            return off(True)
        if d in ("n", "t"):
            return rng.choice(["", " ", "\n "])
        lo, hi = {"Od": (1, 31), "Oe": (1, 31), "Om": (1, 12), "Ow": (0, 6), "Oy": (0, 99), "OC": (0, 99), "OH": (0, 23), "OI": (1, 12),
                  "OM": (0, 59), "OS": (0, 61)}.get(d, (0, 0))
        if d.startswith("O") and len(d) == 2:
            return o(lo, hi)
        ex = {"F": "%Y-%m-%d", "D": "%m/%d/%y", "T": "%H:%M:%S", "R": "%H:%M", "r": lt.LC_time_ampm, "X": lt.LC_time, "x": lt.LC_date,
              "c": lt.LC_date_time, "%": "%%"}.get(d)
        if ex == "%%":
            return "%"
        return whole_data(rng, ex, lt) if ex and "%c" not in ex else d
    out = REAL_RE.sub(r"%(:z|O.|.)", lambda m: one(m[1]), fmt, flags=REAL_RE.S)
    k = rng.random()
    if k < 0.08:
        out += rng.choice(["x", ":", ":30", " ", "00", "'\n\x7f"])
    elif k < 0.12:
        out = out[1:]
    elif k < 0.15:
        out = rng.choice(["", "é'\"", "\\x", "\U0001f600"])
    return out


import re as REAL_RE  # noqa: E402

BASE_LOCALES = None


class PlainLocale:
    """The attributes of a `LocaleTime`, with a scripted truth test."""

    ATTRS = ("lang", "tzname", "daylight", "a_weekday", "f_weekday", "a_month", "f_month", "am_pm", "LC_alt_digits", "timezone",
             "LC_date_time", "LC_date", "LC_time", "LC_time_ampm")

    def __init__(self, lt):
        for k in self.ATTRS:
            setattr(self, k, getattr(lt, k))


def locale_obj(rng):
    """A `LocaleTime` of the C locale or of a random one, with its zone and language from the small pools, so that the cache often fits."""
    global BASE_LOCALES
    if BASE_LOCALES is None:
        BASE_LOCALES = [PlainLocale(LocaleTime())]
        while len(BASE_LOCALES) < 400:
            fl = FakeLocale(rng)
            r = run_patched(Recorder(fl), LocaleTime)
            if "ok" in r:
                BASE_LOCALES.append(PlainLocale(r["ok"]))
    lt = PlainLocale(rng.choice(BASE_LOCALES) if rng.random() < 0.6 else BASE_LOCALES[0])
    a, b, d = rng.choice(ZONES)
    lt.lang, lt.tzname, lt.daylight = rng.choice(LANGS), (a, b), d
    # iterated once here, so that both sides see one order
    lt.timezone = (sorted({"utc", "gmt", a.lower()}), [b.lower()] if d else [])
    if rng.random() < 0.15:
        lt.LC_alt_digits = rng.choice([None, (), LZH, [str(i) for i in range(50)]])
    if rng.random() < 0.08:
        k = rng.choice(["LC_date_time", "LC_date", "LC_time", "LC_time_ampm"])
        setattr(lt, k, rng.choice(["%Q", "%d %m", "%e", "%", "%D", "%r", "%c", "%e %d", "%H%\n"]))
    return lt


def enc_obj(lt):
    return {"lang": list(lt.lang), "zone": [*lt.tzname, lt.daylight], "fw": list(lt.f_weekday), "aw": list(lt.a_weekday),
            "fm": list(lt.f_month), "am": list(lt.a_month), "ap": list(lt.am_pm), "tz": [list(z) for z in lt.timezone],
            "alt": None if lt.LC_alt_digits is None else list(lt.LC_alt_digits), "dt": lt.LC_date_time, "d": lt.LC_date,
            "t": lt.LC_time, "ta": lt.LC_time_ampm, "amb": False}


class FakeTime:
    pass


def whole_case(rng):
    given = locale_obj(rng)
    now = FakeTime()
    now.tzname, now.daylight = given.tzname, given.daylight
    answers, log = [], []
    fail = rng.choice([0, 0, 0, 0.06])
    lang = [given.lang]
    c = {"mod": "datetime", "fn": "slt_whole", "given": enc_obj(given), "keys": WHOLE_KEYS, "tz": [*now.tzname, now.daylight],
         "answers": answers}

    def call(what, kind, thunk, enc):
        log.append(what)
        a = {}
        answers.append(a)
        if rng.random() < 0.04:
            x, y, now.daylight = rng.choice(ZONES)
            now.tzname = (x, y)
            a["tz"] = [x, y, now.daylight]
        try:
            if rng.random() < fail:
                raise rng.choice(ERRS)
            v = thunk()
        except Exception as e:
            a.update(enc_exc(e))
            raise
        a.update(k=kind, v=enc(v))
        return v

    def getlang():
        if rng.random() < 0.06:
            lang[0] = rng.choice(LANGS)
        return call("getlang", "lang", lambda: lang[0], list)

    def new_locale():
        def mk():
            lt = locale_obj(rng)
            if rng.random() < 0.7:
                lt.lang, lt.tzname, lt.daylight = lang[0], now.tzname, now.daylight
            return lt
        return call("LocaleTime", "locale", mk, enc_obj)

    def warn(msg, category, **kw):
        assert category is DeprecationWarning and list(kw) == ["skip_file_prefixes"]
        def go():
            if rng.random() < 0.3:
                raise DeprecationWarning(msg)
        return call("warn " + msg, "unit", go, lambda v: None)

    class Rx:
        def __init__(self, rx, n):
            self.rx, self.n = rx, n

        def match(self, s):
            return call(f"match {self.n} {s}", "found", lambda: self.rx.match(s),
                        lambda m: m and {"end": m.end(), "groups": [[k, v] for k, v in m.groupdict().items()]})

    count = [0]

    def re_compile(p, flags):
        def go():
            rx = REAL_RE.compile(p, flags)
            count[0] += 1
            return Rx(rx, count[0])
        return call(f"compile {int(flags)} {p}", "regex", go, lambda r: r.n)

    class Given(PlainLocale):
        def __bool__(self):
            return call("bool", "bool", lambda: rng.random() < 0.8, bool)

    outs = []

    def do(thunk, enc):
        try:
            v = thunk()
        except Exception as e:
            r = enc_exc(e)
            outs.append([r["exc"], r["msg"]])
            return None
        outs.append(["ok", enc(v)])
        return v

    names = ("time", "_getlang", "LocaleTime", "re_compile", "_TimeRE_cache", "_regex_cache")
    saved = {k: getattr(_strptime, k) for k in names}
    old_warn = warnings.warn
    ops = c["ops"] = []
    _strptime.time, _strptime._getlang, _strptime.LocaleTime, _strptime.re_compile = now, getlang, new_locale, re_compile
    _strptime._regex_cache = {}
    warnings.warn = warn
    try:
        tre = do(lambda: _strptime.TimeRE(Given(given)), lambda t: [t.get(k) for k in WHOLE_KEYS])
        if tre is not None:
            _strptime._TimeRE_cache = tre
            fmts = [whole_format(rng) for _ in range(rng.choice([1, 2, 3, 8]))]
            for _ in range(rng.choice([1, 2, 3, 12])):
                fmt = rng.choice(fmts)
                k = rng.random()
                if k < 0.08:
                    ops.append(["pattern", fmt])
                    do(lambda: _strptime._TimeRE_cache.pattern(fmt), str)
                elif k < 0.12:
                    ops.append(["compile", fmt])
                    do(lambda: _strptime._TimeRE_cache.compile(fmt), lambda r: r.n)
                else:
                    args = [whole_data(rng, fmt, _strptime._TimeRE_cache.locale_time), fmt]
                    for i in (0, 1):
                        if rng.random() < 0.02:
                            args[i] = rng.choice([3, None, b"x", [], 1.5, str])
                    ops.append(["strptime"] + [{"s": a} if isinstance(a, str) else {"cls": str(type(a))} for a in args])
                    do(lambda: _strptime._strptime(*args), lambda r: [list(r[0]), r[1], r[2]])
        keys = list(_strptime._regex_cache)
    finally:
        warnings.warn = old_warn
        for k, v in saved.items():
            setattr(_strptime, k, v)
    c["_py"] = {"ok": [[[a, "~" if isinstance(b, str) and b.startswith("invalid literal") else b] for a, b in outs], log, keys]}
    return c


def helper_case(rng):
    k = rng.random()
    if k < 0.35:
        xs = [rng.choice(["", "a", "abc", "a.b", "x y", "bb", "q-r", "c#", "é|", "~&", "z\n", "i̇", "\\", rword(rng)]) for _ in range(rng.randint(0, 6))]
        if rng.random() < 0.15:
            xs = [""] * rng.randint(0, 3)
        d, alt = rng.choice("dmyZ"), rng.choice([None, None, "", "[0-9]", "a|b"])
        return {"mod": "datetime", "fn": "slt_seq", "xs": xs, "d": d, "alt": alt,
                "_py": res_of(lambda: _strptime.TimeRE._TimeRE__seqToRE(None, iter(xs), d, alt))}
    if k < 0.65:
        y = rng.choice([0, 1, 9999, 10000, -1, 2 ** 31 - 1, 2 ** 31, -2 ** 31 - 1, 2 ** 70] + [rng.randint(1, 9999)] * 20)
        w, d, mon = rng.choice([0, 0, 1, 53, rng.randint(0, 53), rng.randint(-9, 99)]), rng.randint(0, 6), rng.random() < 0.5
        return {"mod": "datetime", "fn": "slt_julian", "y": y, "w": w, "d": d, "mon": mon,
                "_py": res_of(lambda: _strptime._calc_julian_from_U_or_W(y, w, d, mon))}
    name = rng.choice([None, "", "UTC", "CET", "é"])
    g = rng.choice([0, 0, 86399, -86399, 86400, -86400, 86401, -86401, 86400 * 999999999, 86400 * 10 ** 9, -86400 * 10 ** 9,
                    -86400 * 999999999, 86400 * 2 ** 31, -86400 * 2 ** 31 - 1, rng.randint(-90000, 90000), 10 ** 30])
    u = rng.choice([0, 0, 1, -1, 999999, -999999, 1000000, rng.randint(-999999, 999999)])

    def go():
        t = _strptime._parse_tz(name, g, u)
        o = t.utcoffset(None)
        nm = t.__getinitargs__()[1:]
        return [0 if t is _strptime.datetime_timezone.utc else 1, [o.days, o.seconds, o.microseconds], nm[0] if nm else None]
    return {"mod": "datetime", "fn": "slt_parse_tz", "name": name, "g": g, "u": u, "_py": res_of(go)}


METHODS = ["slt_weekday", "slt_month", "slt_ampm", "slt_alt", "slt_tz", "slt_fmt_month", "slt_fmt_weekday",
           "slt_dt", "slt_dt"]


def gen_case(rng):
    global REAL
    if REAL is None and os.environ.get("STRP_NOREAL"):
        REAL = []
    if REAL is None:
        REAL = real_cases(random.Random(rng.random()))
        print(f"real locale cases: {len(REAL)} "
              f"({len({tuple(c['_where']) for c in REAL})} locale/TZ pairs)", file=sys.stderr)
    k = rng.random()
    if os.environ.get("STRP_NOREAL"):
        k = 0.12 + 0.88 * k
    only = os.environ.get("STRP_ONLY")
    if only == "whole" or (not only and rng.random() < 0.35):
        return whole_case(rng) if rng.random() < 0.8 else helper_case(rng)
    if k < 0.12 and REAL:
        return dict(rng.choice(REAL))
    if k < 0.4:
        return init_case(rng)
    if k < 0.75:
        return method_case(rng, rng.choice(METHODS))
    if k < 0.83:
        return findall_case(rng)
    if k < 0.9:
        return fix_case(rng)
    return struct_case(rng)


def run_python(c):
    return c["_py"]


if __name__ == "__main__":
    if sys.argv[1:] == ["--probe"]:
        probe_main()
    else:
        common.main(gen_case, run_python, default_cases=17000)
