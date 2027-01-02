"""The conversions, strftime(), the time zone and the module of Modules/timemodule.c: lean/PyLean/CoreLibs/Tmk against the C functions.

A case is one call, with the answers of the calls that it makes: the answers are taken in turn from a short list, and the calls that fail are given by their number. Compared are the result, what is stored, and the calls with their arguments in order. corelibs_tmk_shim.c compiles the file as a whole."""

import common
from corelibs_cln import build

shim = build("corelibs_tmk_shim")
COUNT = {}
FNS = "tuple seconds gmtime localtime fromtuple check grow strftime strptime asctimeof asctime ctime mktime zone gmtoff initzone tzset exec clear free init".split()
WEIGHT = [4, 3, 5, 5, 10, 14, 8, 20, 2, 4, 12, 5, 9, 2, 1, 10, 9, 14, 1, 1, 1]
OBJECTS = set("newstruct long float decodelocale str malloc realloc fromwide writer finish importattr call import pair newtype moduledef".split())
YES = {"parse", "parseof", "unpack", "istuple"}
INT = [0, 1, -1, 2**31 - 1, -2**31, -2**31 + 1, 2**31 - 2, 2**31 - 6, 2**31 - 1900, -2**31 + 1899, -2**31 + 1900]
ZONES = [None, b"", b"UTC", b"CEST", b"CET", b"<+0330>", b"abcdefghi", b"abcdefghij", "Zeit für Ö".encode(), b"\xff\xfe"]
FORMATS = ["", "%Y", "%d.%m.%Y", "%%", "é", "é%Y", "%Yé", "a\0b", "\0", "%é", "%", "%Y %é %H\0%M", "Zeit: %H Uhr für %A", "\u20ac%j\U0001f600", "x" * 9, "%Z", "\x7f\x80"]
CONVERT = ("gmtime", "localtime", "ctime", "seconds")


def wild(rng):
    return rng.choice(INT) if rng.random() < .4 else rng.randint(-2**31, 2**31 - 1) if rng.random() < .3 else rng.randint(-12, 400)


def sane(rng):
    return [rng.choice([126, 70, -1900, 2**31 - 1, rng.randint(-3000, 9000)]), rng.randrange(12), rng.randint(1, 31), rng.randrange(24), rng.randrange(60), rng.randrange(62), rng.randrange(7), rng.randrange(366), rng.randint(-1, 1),
            rng.choice([0, 3600, -18000, 7200, 172800, -172800]) if rng.random() < .97 else rng.choice([172801, -172801, 2**40])]


def nine(rng, bad):
    """the ints of a time tuple"""
    x = [rng.choice([2026, 1970, 0, -1, 9999]), rng.randint(0, 12), rng.randint(0, 31), rng.randrange(24), rng.randrange(60), rng.randrange(62), rng.randint(0, 9), rng.randint(0, 366), rng.choice([-1, 0, 1, 2, -2, 7])]
    if rng.random() < bad:
        i = rng.choice([0, 1, 2, 3, 4, 5, 6, 6, 7, 7, 8])
        x[i] = wild(rng)
    if rng.random() < .05:
        x[0] = rng.choice([-2**31, -2**31 + 1899, -2**31 + 1900])
    return x


def check_tm(rng):
    """around the borders of checktm()"""
    t = sane(rng)
    for _ in range(rng.choice([0, 1, 1, 1, 2])):
        i = rng.randrange(1, 8)
        t[i] = rng.choice([-2, -1, 0, 1, 11, 12, 13, 23, 24, 31, 32, 59, 60, 61, 62, 365, 366, wild(rng)])
    return t


def gen_case(rng):
    f = rng.choices(FNS, WEIGHT)[0]
    bad = rng.choice([0, .3, .6])
    zone_fn = f in ("initzone", "tzset", "exec")
    pool = []
    for _ in range(rng.choice([1, 2, 3, 5, 5])):
        t = sane(rng)
        if f == "mktime":
            t[6] = rng.choice([-1, -1, 3])
        v = rng.choice([-1, -1, 0, rng.randint(-2**62, 2**62)]) if f == "mktime" else rng.choice([0, -1, 1767312000, -31557600, 15778800, rng.randint(-2**40, 2**40)]) if zone_fn else rng.choice([0, -1, -2**63, 2**63 - 1, rng.randint(-2**36, 2**36)])
        text = [] if rng.random() < .45 else [rng.choice([32, 65, 233, 8364, 0x1F600]) for _ in range(rng.randint(1, 5))]
        pool.append([rng.randrange(10, 99), v, rng.randrange(2), rng.choice([0, 1, *[rng.randrange(10, 99)] * 3]) if f != "strftime" else rng.choice([0, rng.randrange(10, 99)]), nine(rng, bad), text, t, rng.choice(ZONES)])
    place = [18, 19, 20, 21, 22, rng.randrange(23)] if f == "exec" else [8, 9, 10, 11, 12, rng.randrange(5)] if f in ("initzone", "tzset") else [0, 1, 1, 1, 2, 4, 23, 23, rng.randrange(25)] if f in CONVERT else [0, 1, 19, 19, 21] if f == "tuple" else [0, 2, 3, 6, 6, 9, 9, 9, 13, 16, 20, rng.randrange(30)] if f == "strftime" else [0, 1, 2, 3, 4, 5, 6, 7, 7, 7, 8, 8, 9, 9, rng.randrange(12)] if f in ("asctime", "mktime", "fromtuple") else [0, 1, 2, 3, 4, 5, 6, 7, rng.randrange(36)]
    fails = [[rng.choice(place), rng.choice([-1, -1, 1, 75])] for _ in range(rng.choice([0, 0, 1, 1, 2]))]
    if f in CONVERT:
        fails = [x if x[1] in (-1, 75) or x[0] else [x[0], -1] for x in fails]
    chars = [ord(c) for c in rng.choice(FORMATS)] if rng.random() < .8 else [rng.choice([37, 37, 89, 97, 0, 233, 8364]) for _ in range(rng.randrange(20))]
    n = rng.randint(-2**40, 2**40)
    if f == "zone":
        n = rng.randint(1, 9)
    elif f == "grow":
        chars = [c for c in chars if 0 < c < 128] or [37]
        n = rng.choice([1, 8, 255, 256, 1024, 1024, 4096, 2**61 - 1, 2**61, 2**60, 2**63 - 1])
    tm = [wild(rng) for _ in range(9)] + [rng.randint(-2**62, 2**62)] if f in ("tuple", "gmtoff", "zone") else check_tm(rng) if f == "check" else sane(rng)
    if f == "asctimeof" and rng.random() < .5:
        for i in (0, 2, 3, 4, 5):
            tm[i] = wild(rng)
    o = rng.choice([1, 20, rng.randrange(10, 99)])
    if f in ("grow", "clear", "free", "exec") and rng.random() < .5:
        o = 0
    return dict(mod="corelibs", fn="tmk.run", f=f, n=n, o=o, chars=chars, tm=tm, zone=z if (z := rng.choice(ZONES)) is None else list(z), fails=fails, pool=[[*p[:7], None if p[7] is None else list(p[7])] for p in pool])


def nums(x):
    return "-" if x is None else "[" + ",".join(map(str, x)) + "]"


def show(a):
    """a tuple is a list of characters, or a time"""
    if isinstance(a, tuple):
        return " ".join(map(str, [*a[:9], nums(a[9]), a[10]])) if len(a) == 11 and isinstance(a[9], (bytes, type(None))) else nums(a)
    return nums(a) if isinstance(a, bytes) or a is None else str(a)


def run_python(c):
    log = []
    pool = [(o, v, yes, arg, tuple(xs), tuple(text), tuple(tm), None if z is None else bytes(z)) for o, v, yes, arg, xs, text, tm, z in c["pool"]]
    fails = {}
    for i, e in c["fails"]:
        fails.setdefault(i, e)

    def told(what, *a):
        o, v, yes, arg, xs, text, tm, zone = pool[len(log) % len(pool)]
        fail = fails.get(len(log), 0)
        log.append(" ".join([what, *map(show, a)]))
        assert len(log) < 2000
        if what in OBJECTS:
            r = 0 if fail else o
        elif what == "getitem":
            r = o if yes else 1
        elif what in YES:
            r = 0 if fail else 1
        elif what == "occurred":
            r = 1 if fail else 0
        elif what == "isstruct":
            r = yes
        else:
            r = v if what in ("time", "aslong", "mktime") else fail
        return r, arg if what in ("parse", "unpack") else v, xs, text, tm, zone

    f = c["f"]
    r = shim.run(told, f, c["n"], c["o"], tuple(c["chars"]), tuple(c["tm"]), None if c["zone"] is None else bytes(c["zone"]))
    if f == "seconds":
        shown = "1 %d" % r[1] if r[0] else "0 -"
    elif f in ("exec", "clear", "grow", "free"):
        shown = " ".join("-" if x == -12345 else str(x) for x in r)
    else:
        shown = show(r)
    k = "%s %s" % (f, shown.split()[0] if shown.split()[0] in ("0", "-1") and f not in ("check", "fromtuple", "gmtoff", "clear") or shown == "0" else "fine")
    raised = [x for x in log if x.startswith(("raise", "nomemory"))]
    if not k.endswith("fine") and log:
        k += " " + raised[0] if raised else " after " + [x for x in log if not x.startswith(("decref", "free", "discard"))][-1].split()[0]
    COUNT[k] = COUNT.get(k, 0) + 1
    return {"ok": [shown, *log]}


if __name__ == "__main__":
    try:
        common.main(gen_case, run_python, 3000)
    finally:
        for k, n in sorted(COUNT.items()):
            print("%7d %s" % (n, k))
