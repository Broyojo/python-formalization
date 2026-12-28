"""Differential test: _refold_parse_tree and fold of the token lists that the parsers of email._header_value_parser make (and of any list inside of them), and fold of the headers that
email.headerregistry.HeaderRegistry makes.

The text or the exception is compared, for policies with and without a limit, with utf8 and without, and with several line ends.
The bodies are in lean/PyLean/TextLibs/EmailFold.lean, the laws in lean/PyLean/TextLibs/Em/FoldTree.lean.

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
        "References": "parse_message_ids", "MIME-Version": "parse_mime_version", "Content-Transfer-Encoding": "parse_content_transfer_encoding_header"}
REG = headerregistry.HeaderRegistry()
PLAIN = ["Hello", " ", "world", ", ", "a b", "Re: x", "<a@b.c>", "Bob <b@c>", "1.0", "7bit", "<i@d>"]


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


def step(r):
    while True:
        v = text(r)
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
        T._EW.decode = rec
        try:
            try:
                if r.random() < 0.5:
                    name = r.choice(list(KIND))
                    x = REG(name, v)
                    c.update(fn="emr.header", name=T.cps(name), pfn=KIND[name], path=[])
                    go = x.fold
                    tree = x._parse_tree
                    if KIND[name] == "get_address_list" and T.email_tok_j(tree) != T.email_tok_j(HVP.get_address_list(v)[0]):
                        continue
                else:
                    pfn = r.choice(["get_unstructured", "get_address_list", "get_address_list", *KIND.values()])
                    path, tree = sub(r, T.EMAIL_FOLD_PARSERS[pfn](v))
                    c.update(fn="emr.tree", name=[], pfn=pfn, path=path)
                    go = tree.fold if not isinstance(tree, OVER) and r.random() < 0.7 else lambda policy: HVP._refold_parse_tree(tree, policy=policy)
            except Exception:
                continue
            if T.email_has_mp(tree):
                continue
            c["_py"] = {"ok": F.timed(lambda: {"f": T.cps(go(policy=F.policy(c)))})}
        finally:
            T._EW.decode = orig
        c["dec"] = [[T.cps(k), o] for k, o in table.items()]
        return c


if __name__ == "__main__":
    common.main(step, lambda c: c["_py"])
