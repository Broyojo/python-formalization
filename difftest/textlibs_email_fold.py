"""Differential test: _refold_parse_tree and fold of the token lists that the parsers of email._header_value_parser make (and of any list inside of them), and fold of the headers that
email.headerregistry.HeaderRegistry makes.

Content-Type and Content-Disposition with parameters are among them (quoted, extended, in sections, long, not ASCII). The text or the exception is compared, for policies with and without a limit, with utf8 and without, and with several line ends.
The bodies are in lean/PyLean/TextLibs/EmailFold.lean, the MimeParameters in Em/FoldMp.lean, the laws in Em/FoldMp.lean and Em/FoldHead.lean.

Usage: python3 difftest/textlibs_email_fold.py --cases 20000 --seed 1
"""

import sys

import common
from email import headerregistry

import textlibs_diff as T

sys.setrecursionlimit(5000)
F = T.EmailFoldArea
HVP = T.HVP
OVER = (HVP.MsgID, HVP.MessageID, HVP.InvalidMessageID)  # they have a fold of their own
KIND = {"Subject": "get_unstructured", "To": "get_address_list", "Cc": "get_address_list", "Reply-To": "get_address_list", "X-Any": "get_unstructured", "Message-ID": "parse_message_id",
        "References": "parse_message_ids", "MIME-Version": "parse_mime_version", "Content-Transfer-Encoding": "parse_content_transfer_encoding_header",
        "Content-Type": "parse_content_type_header", "Content-Disposition": "parse_content_disposition_header"}
MIME = ("Content-Type", "Content-Disposition")
REG = headerregistry.HeaderRegistry()
PLAIN = ["Hello", " ", "world", ", ", "a b", "Re: x", "<a@b.c>", "Bob <b@c>", "1.0", "7bit", "<i@d>"]


WORDS = ["Hello", "world", "a", "x" * 30, "y" * 90, "café", "日本", "\U0001F600" * 3, "über", "ü" * 40, "[tag]", "1.0", "(x)", "a,b", "z" * 23, "é" * 9]


def plain(r):
    """Words with blanks between them: what TextLaw speaks of"""
    return r.choice(["", "", " "]).join(["", r.choice(WORDS)]) + "".join(r.choice([" ", " ", " ", "  ", "\t", " " * 7]) + r.choice(WORDS) for _ in range(r.randint(0, 9)))


def mime(r):
    front = r.choice(["text/plain", "text/plain", "text/html", "attachment", "inline", "multipart/mixed", "text /plain", "text", "a/b c", "x" * 60 + "/y", "", "(c) text/plain (d)", "té/x"])
    out = front
    for _ in range(r.randint(0, 4)):
        out += r.choice([";", "; ", "; ", "; ", " ; ", ";(c) "])
        if r.random() < 0.3:
            out += T.emp_param(r)
        else:
            out += r.choice(["charset", "charset", "filename", "name", "boundary", "a", "n" * 30, "n" * 70]) + "="
            v = "".join(r.choice(WORDS + [" ", " ", ".txt", "\"", "\\", ";", "'", "%", "\udcff", "utf-8", "us-ascii"]) for _ in range(r.randint(1, 5)))
            out += r.choice(["utf-8", "x", '"' + v.replace("\\", "\\\\").replace('"', '\\"') + '"', '"' + v.replace("\\", "\\\\").replace('"', '\\"') + '"', v])
    return out


def text(r):
    x = r.random()
    if x < 0.3:
        return "".join(r.choice(PLAIN) for _ in range(r.randint(0, 5)))
    if x < 0.75:
        return "".join(r.choice(T.EMAIL_FOLD_WORDS) + r.choice(["", " ", ",", ", ", " "]) for _ in range(r.randint(0, 6)))
    return T.email_text(r, r.choice([3, 6, 10, 16]))


def sub(r, tree):
    path = []
    while r.random() < 0.6:
        at = [i for i, k in enumerate(tree) if isinstance(k, HVP.TokenList)]
        if not at:
            break
        i = r.choice(at)
        path.append(i)
        tree = tree[i]
    return path, tree


def text_law(name, words, pol):
    """TextLaw (Em/FoldHead.lean) as it stands, on the interpreter"""
    v = "".join(words)
    lim = pol.max_line_length or sys.maxsize
    ws = words[::2]
    if lim < 25 or lim < len(name) + 2 or any(len(b) >= lim for b in words[1::2]):
        return
    out = REG(name, v).fold(policy=pol)
    sep = pol.linesep
    assert out.endswith(sep), (v, out)
    ls = out[:-len(sep)].split(sep)
    assert all(len(x) <= lim and "\n" not in x and "\r" not in x and (pol.utf8 or x.isascii()) for x in ls), (v, out)
    assert all(x[0] in " \t" for x in ls[1:]), (v, out)
    whole = "".join(ls)
    assert whole.startswith(name + ": "), (v, out)
    back = whole[len(name) + 2:]
    assert str(HVP.get_unstructured(back)) == v, (v, out)
    if all((pol.utf8 or w.isascii()) and len(w) < lim for w in ws):
        assert back == v, (v, out)


def step(r):
    if r.random() < 0.5:
        words = [r.choice(WORDS)]
        for _ in range(r.randint(0, 12)):
            words += [r.choice([" ", " ", "  ", "\t", " " * 7]), "".join(r.choice(WORDS + ["=", "?", "é", "\u2028", "\xa0"]) for _ in range(r.randint(1, 3))).lstrip()]
            if not words[-1] or "=?" in words[-1]:
                words = words[:-2]
        text_law(r.choice(["Subject", "X-Any", "X" * 20]), words, F.policy({"mll": r.choice([0, 25, 26, 30, 40, 78, 78, 100]), "utf8": r.random() < 0.3, "ls": T.cps(r.choice(["\n", "\r\n"]))}))
    while True:
        hname = r.choice(list(KIND) + ["Content-Type", "Content-Disposition"] * 2)
        v = mime(r) if hname in MIME and r.random() < 0.9 else plain(r) if hname in ("Subject", "X-Any") and r.random() < 0.6 else text(r)
        c = {"mod": "textlibs", "v": T.cps(v), "maxd": 4300, "mll": r.choice([0, 78, 78, 78, 10, 12, 14, 16, 20, 25, 30, 40, 60, 100]), "utf8": r.random() < 0.3, "ls": T.cps(r.choice(["\n", "\r\n", "\r\n", "\r"]))}
        table, orig = {}, T._EW.decode

        def rec(s):
            try:
                out = orig(s)
            except (ValueError, KeyError):
                table.setdefault(s, {"caught": 0})
                raise
            except Exception as e:
                table.setdefault(s, {"raise": [type(e).__name__, T.cps(str(e))]})
                raise
            table.setdefault(s, {"ok": [T.cps(out[0]), T.cps(out[1]), T.cps(out[2]), [T.email_defect_j(d) for d in out[3]]]})
            return out
        codec, last = {}, [None]
        olookup, ou2b = T._codecs.lookup, T._uparse.unquote_to_bytes

        def u2b(x):
            last[0] = ou2b(x)
            return last[0]

        def lk(cs):
            if last[0] is not None:
                codec.setdefault((cs, last[0]), None)
            return olookup(cs)
        T._EW.decode, T._codecs.lookup, T._uparse.unquote_to_bytes = rec, lk, u2b
        try:
            try:
                if r.random() < 0.5:
                    name = hname
                    x = REG(name, v)
                    c.update(fn="emr.header", name=T.cps(name), pfn=KIND[name], path=[])
                    go = x.fold
                    tree = x._parse_tree
                    if KIND[name] == "get_address_list" and T.email_tok_j(tree) != T.email_tok_j(HVP.get_address_list(v)[0]):
                        continue
                else:
                    pfn = KIND[hname]
                    path, tree = sub(r, T.EMAIL_FOLD_PARSERS[pfn](v))
                    c.update(fn="emr.tree", name=[], pfn=pfn, path=path)
                    go = tree.fold if not isinstance(tree, OVER) and r.random() < 0.7 else lambda policy: HVP._refold_parse_tree(tree, policy=policy)
            except Exception:
                continue
            c["_py"] = {"ok": F.timed(lambda: {"f": T.cps(go(policy=F.policy(c)))})}
        finally:
            T._EW.decode, T._codecs.lookup, T._uparse.unquote_to_bytes = orig, olookup, ou2b
        rows = []
        for cs, b in codec:
            try:
                olookup(cs)
                o = {"ok": T.cps(b.decode(cs, "surrogateescape"))}
            except (LookupError, UnicodeEncodeError):
                o = {"caught": 0}
            except Exception as e:
                o = {"raise": [type(e).__name__, T.cps(str(e))]}
            rows.append([T.cps(cs), list(b), o])
        c["codec"] = rows
        c["dec"] = [[T.cps(k), o] for k, o in table.items()]
        return c


if __name__ == "__main__":
    common.main(step, lambda c: c["_py"])
