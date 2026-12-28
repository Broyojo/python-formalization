"""Difftest of calendar.main(args) (Lib/calendar.py:879-993) from the command line, against lean/PyLean/CoreLibs/CalStat/CalCmd.lean.

The command line is any mixture of the options, by the short, the long and an abbreviated name, with the value in the next word, joined
with '=' or to the letter, twice, unknown, with '--' and -h, and of words that int() takes or not. The real argparse reads it. Compared are
every write to sys.stdout (or to its buffer), the exception with its text, the exit status, and the message on stderr; the usage and the
help are compared with format_usage() and format_help(). Some streams have no write or no buffer, or fail, and get_theme may raise.

Run: python3 difftest/calendar_main_diff.py --cases 20000 --seed 1
"""

import argparse
import calendar
import contextlib
import difflib
import io
import sys

import common
import corelibs_diff as cd

INTS = [("w", "width"), ("l", "lines"), ("s", "spacing"), ("m", "months"), ("f", "first-weekday")]
STRS = [("c", "css"), ("L", "locale"), ("e", "encoding"), ("t", "type")]
NUMS = ["0", "1", "2", "3", "4", "6", "7", "12", "-1", "-3", "+3", " 7 ", "1_0", "x", "", "1.5", "\u0661", "0x10", "-", "--", "13"]
WIDE = ["-99999999999999999999", "99999999999999999999", "-999999999999999999", "-419244183493398901", "-419244183493398900", "-1" + "0" * 30, "-9" * 1 + "9" * 4300, "-400000000000000000"]
YEARS = ["2024", "2023", "1", "0", "-1", "9999", "10000", "1900", "2000", "x", "", "12", "20 24", "9" * 4301, "1_999", "+2000"]
MONTHS = ["1", "2", "7", "12", "0", "13", "-1", "x", "", "02", " 3"]
TEXTS = {"c": ["a.css", "", "x&y.css", "-", "a b", "é.css", "--"], "L": ["C", "C", "xx", "", "nope"], "e": ["utf-8", "ascii", "latin-1", "nope", ""],
         "t": ["text", "html", "html", "htm", "tex", "HTML", "", "zzz", "txt"]}


def cps(s):
    return [ord(c) for c in s]


def gen_case(rng):
    words = []
    for _ in range(rng.choice([0, 0, 1, 1, 1, 2, 2, 3, 4])):
        s, l = rng.choice(INTS + STRS + STRS)
        v = rng.choice(TEXTS[s] if s in TEXTS else NUMS[:8] if rng.random() < 0.7 else NUMS)
        if s == "m" and rng.random() < 0.3 or s == "s" and rng.random() < 0.1:
            v = rng.choice(WIDE) if s == "m" else rng.choice(WIDE[:1])
        if rng.random() < 0.15:
            l = l[:rng.randint(1, len(l))]
        words += rng.choice([["-" + s, v], ["--" + l, v], ["--" + l + "=" + v], ["-" + s + v], ["-" + s + "=" + v]])
        if s == "L" and rng.random() < 0.7:
            words += ["-e", rng.choice(TEXTS["e"][:3])]
    if rng.random() < 0.6:
        i = rng.randint(0, len(words))
        words[i:i] = [rng.choice(YEARS[:9] if rng.random() < 0.8 else YEARS)]
        if rng.random() < 0.6:
            i = rng.randint(i + 1, len(words))
            words[i:i] = [rng.choice(MONTHS)]
    if rng.random() < 0.12:
        i = rng.randint(0, len(words))
        words[i:i] = [rng.choice(["-h", "--help", "--he", "--", "-x", "--foo", "-hx", "third", "-w", "--type", "-", "a b", "-a b", "--l=2", "--l"])]
    ints, hints = {}, {}
    # every end of a word: '-w3', '--width=3', '-w=3'
    for x in {w[i:] for w in words for i in range(min(len(w), 20) + 1)}:
        try:
            ints[x] = int(x)
        except ValueError:
            pass
        near = difflib.get_close_matches(x, ["text", "html"], 1)
        if near:
            hints[x] = near[0]
    r = rng.random()
    return {"mod": "corelibs", "fn": "calstat.cmd", "argv": [cps(w) for w in words], "none": rng.random() < 0.3,
            "intk": [cps(k) for k in ints], "intv": [cd.big(v) if hasattr(cd, "big") else v for v in ints.values()],
            "hintk": [cps(k) for k in hints], "hintv": [cps(v) for v in hints.values()],
            "today": [rng.choice([2024, 2000, 1999]), rng.randint(1, 12), rng.randint(1, 28)],
            "nobuf": 0.04 > r, "nowrite": 0.04 <= r < 0.08, "wfail": 0.08 <= r < 0.12, "gtfail": 0.12 <= r < 0.16}


def run_python(c):
    argv = ["".join(map(chr, w)) for w in c["argv"]]
    today = c["today"]

    class D(cd.calstat_dt.date):
        @classmethod
        def today(cls):
            return cls(*today)
    said, P, log = [], argparse.ArgumentParser, []

    def say(self, message, file=None):
        said.append((self, message, file))
    out, err = cd.calstat_Out(log, c), io.StringIO()
    saved = calendar.datetime, cd.calstat_colorize.get_theme, P._print_message, sys.argv
    calendar.datetime = cd.calstat_types.SimpleNamespace(date=D, MINYEAR=1, MAXYEAR=9999)

    def gt(**k):  # argparse has its own theme, used for the usage only
        if c["gtfail"]:
            raise ValueError("I/O operation on closed file.")
        return cd.calstat_THEME
    cd.calstat_colorize.get_theme = gt
    P._print_message = say
    sys.argv = ["calendar.py"] + (argv if c["none"] else ["bad", "words"])
    try:
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            try:
                r = calendar.main(None if c["none"] else argv)
                res = {"log": log, "ret": None if r is None else repr(r)}
            except SystemExit as e:
                res = {"log": log, "exc": "SystemExit", "msg": str(e.code)}
            except Exception as e:
                res = {"log": log, "exc": type(e).__name__, "msg": "~" if isinstance(e, UnicodeEncodeError) else str(e)}
    finally:
        calendar.datetime, cd.calstat_colorize.get_theme, P._print_message, sys.argv = saved
    assert err.getvalue() == ""
    if not said:
        return {"ok": [res, []]}
    parser, last, file = said[-1]
    if len(said) == 1:
        assert last == parser.format_help() and file is out
        return {"ok": [res, [cps("help")]]}
    assert [m for _, m, _ in said[:-1]] == [parser.format_usage()] and file is err
    assert last.startswith(parser.prog + ": error: ") and last.endswith("\n")
    return {"ok": [res, [cps(last[len(parser.prog) + 9:-1])]]}


if __name__ == "__main__":
    common.main(gen_case, run_python)
