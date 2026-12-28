"""Differential test: get_qcontent, get_dtext, get_no_fold_literal, get_section, parse_mime_version, get_msg_id, parse_message_id and parse_message_ids of
email._header_value_parser, and the parse methods of MIMEVersionHeader, UnstructuredHeader, ContentTransferEncodingHeader, MessageIDHeader and ReferencesHeader.

Token, rest, defects, attributes and exceptions are compared, for texts made for each function. The kwds are compared in their order,
with defects that were there before. The bodies are in lean/PyLean/TextLibs/EmailMime.lean, EmailLex.lean, Em/HvMime.lean and Em/HvMsg.lean.

Usage: python3 difftest/textlibs_email_hv.py --cases 20000 --seed 1
"""

import sys

import common
from email import errors, headerregistry

import textlibs_diff as T

sys.setrecursionlimit(5000)
A = T.EmailArea
CF = [" ", "\t", "(c)", " (a\\)b) ", "(", "(x(y)) ", "  ", " \x0b", " \n"]
LEX = ["a", "b", "\\", "\\\\", '\\"', "\\ ", '"', "[", "]", "\\]", " ", "\t", "\x00", "\x7f", "\n", "\udc80", "é", "@", "z."]
NUM = ["1", "0", "10", "01", "007", "²", "٣", "1²", "x", "-1", "", "", "12a", "9" * 20, "1", "0"]
MSG = ["<", ">", "@", "a", "b.c", "[1.2]", "[", "]", "(c)", " ", ",", "a@b", "<a@b>", "<a.b@[x]>", '"q"', "a .b", "=?utf-8?q?b?=", "<a@b", "<a>", "x"]
CTE = ["7bit", "base64", "Quoted-Printable", ";", " ", "(c)", "x y", "a;b", "=", "é", "\x00", ",", '"q"', "="]


def cf(r):
    return r.choice(CF) if r.random() < 0.3 else ""


def number(r):
    x = r.random()
    return "1" * r.choice([640, 4300, 4301]) if x < 0.01 else r.choice(NUM)


def text(r, fn):
    if r.random() < 0.15:
        return T.email_text(r, r.choice([3, 6, 10]))
    if fn in ("get_qcontent", "get_dtext", "get_no_fold_literal"):
        return ("[" if fn == "get_no_fold_literal" and r.random() < 0.9 else "") + "".join(r.choice(LEX if r.random() < 0.6 else LEX[:2]) for _ in range(r.randint(0, 9))) + r.choice(["", "", "]"])
    if fn == "get_section":
        return ("*" if r.random() < 0.9 else "") + "".join(number(r) for _ in range(r.randint(1, 2))) + r.choice(["", "=x", "*=x", " "])
    if fn in ("parse_mime_version", "emh.mv"):
        return cf(r) + number(r) + cf(r) + ("." if r.random() < 0.8 else "") + cf(r) + number(r) + cf(r) + r.choice(["", "", "", ".1", "x", " y"])
    if fn == "emh.cte":
        return cf(r) + "".join(r.choice(CTE if r.random() < 0.6 else CTE[:3]) for _ in range(r.randint(0, 3))) + cf(r)
    if fn == "emh.un":
        return "".join(r.choice(LEX + MSG) for _ in range(r.randint(0, 8)))
    if r.random() < 0.4:
        return cf(r) + "<" + r.choice(["a", "b.c", '"q"', "a .b", "", "a."]) + r.choice(["@", "@", "@", ""]) + r.choice(["b", "b.c", "[1.2]", "[ 1]", "[1", "b .c", "[1 ]", "", "(c)b"]) + r.choice([">", ">", ">", ""]) + cf(r) + r.choice(["", "", ",", "x", "<a@b>"])
    return "".join(r.choice(MSG) for _ in range(r.randint(0, 6)))


LEXERS = ["get_qcontent", "get_dtext", "get_no_fold_literal", "get_section", "parse_mime_version", "get_msg_id", "parse_message_id", "parse_message_ids"]
CLS = {"emh.mv": headerregistry.MIMEVersionHeader, "emh.un": headerregistry.UnstructuredHeader, "emh.cte": headerregistry.ContentTransferEncodingHeader,
       "emh.mid": headerregistry.MessageIDHeader, "emh.ref": headerregistry.ReferencesHeader}


def kwds(fn, v, d0):
    kw = {"defects": [errors.HeaderDefect(m) for m in d0]}
    exc = None
    try:
        CLS[fn].parse(v, kw)
    except Exception as e:
        exc = T.email_exc_j(e)

    def enc(k, x):
        if k == "defects":
            return [T.email_defect_j(d) for d in x]
        if x is None:
            return None
        return T.email_tok_j(x) if k == "parse_tree" else T.email_av(x)["s"] if isinstance(x, str) else T.email_av(x)
    return {"ok": [[[k, enc(k, x)] for k, x in kw.items()], exc]}


def step(r):
    fn = r.choice(LEXERS + list(CLS) * 2)
    v = text(r, fn)
    d0 = r.choice([[], [], ["before"]])
    table, orig = {}, T._EW.decode

    def rec(s):
        try:
            out = orig(s)
        except (ValueError, KeyError):
            table[s] = {"caught": 0}
            raise
        except Exception as e:
            table[s] = {"raise": [type(e).__name__, T.cps(str(e))]}
            raise
        table[s] = {"ok": [T.cps(out[0]), T.cps(out[1]), T.cps(out[2]), [T.email_defect_j(d) for d in out[3]]]}
        return out
    c = {"mod": "textlibs", "fn": fn if fn in CLS else "email." + fn, "v": T.cps(v), "maxd": 4300, "d0": [T.cps(d) for d in d0]}
    T._EW.decode = rec
    try:
        c["_py"] = kwds(fn, v, d0) if fn in CLS else A.run(c)
    finally:
        T._EW.decode = orig
    c["dec"] = [[T.cps(k), o] for k, o in table.items()]
    return c


if __name__ == "__main__":
    common.main(step, lambda c: c["_py"])
