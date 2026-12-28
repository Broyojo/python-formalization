"""re._parser.parse_template on templates of many pieces, with real compiled patterns as the second argument.

Usage: python3 difftest/re_template_diff.py --cases 20000 --seed 1"""

import re
import re._parser as P

from common import main
from textlibs_re_parser import cps, enc_exc, env, mk, src

PIECES = [r"\g<1>", r"\g<0>", r"\g<2>", r"\g<n>", r"\g<n>", r"\g<é>", r"\g<zz>", r"\g<01>", r"\g<12>", r"\g<_x1>", r"\g<+1>", r"\g<1 >", r"\g< n>", r"\g<n", r"\g<", r"\g", r"\g<>", r"\g<1a>", r"\g<a.b>", r"\g<99>",
          r"\g<1073741822>", r"\g<1073741823>", "\\g<" + "0" * 700 + "1>", "\\g<" + "9" * 5000 + ">", "\\g<१>", "\\g<a\\>b>", "\\g<\ud800>", "\\g<\U0001d4db>", "\\G<1>",
          r"\0", r"\00", r"\000", r"\07", r"\08", r"\018", r"\0777", r"\1", r"\2", r"\10", r"\12", r"\18", r"\81", r"\101", r"\377", r"\400", r"\777", r"\1018", r"\128", r"\189", r"\812", r"\99", r"\100",
          r"\a", r"\b", r"\f", r"\n", r"\r", r"\t", r"\v", "\\\\", r"\q", r"\x41", r"\N", r"\Z", r"\d", r"\.", r"\-", r"\ ", "\\\n", "\\é", "\\€", "\\[", "\\`", "\\{", "\\@", "\\/", "\\:",
          "a", "b c", "", "0", "7", "8", "g<1>", "<", ">", "é", "ÿ", "Ā", "\U0001f600", "\0", "\n"]
GOOD = [p for p in PIECES if p in (r"\g<1>", r"\g<0>", r"\g<n>", r"\g<01>", r"\0", r"\07", r"\0777", r"\1", r"\101", r"\1018", r"\a", r"\n", "\\\\", r"\.", "a", "b c", "", "0", "7", "8", "é", ">", "\\é")]
PATS = [re.compile(p) for p in ("x", "(x)", "(?P<n>x)", "(?P<n>x)(?P<é>y)", "(?P<n>x)(?P<_x1>y)" + "()" * 10, "()" * 98 + "(?P<zz>)", "()" * 120)]


def gen(r):
    pool = GOOD if r.random() < .6 else PIECES
    t = "".join(r.choice(pool if r.random() < .9 else PIECES) for _ in range(r.choice([0, 1, 1, 2, 3, 4, 6])))
    if r.random() < .04:
        t += "\\"
    k = r.randrange(len(PATS))
    return {"mod": "textlibs", "fn": "re.ptpl", "werr": False, "names": [], "maxd": r.choice([4300, 4300, 640, 0]), "src": src(r, t), "pat": k, "groups": PATS[k].groups, "gi": [[cps(n), i] for n, i in PATS[k].groupindex.items()]}


def run(c):
    s = mk(c["src"])
    with env(c, []):
        try:
            res = [{"g": x} if isinstance(x, int) else {type(x).__name__: cps(x)} for x in P.parse_template(s, PATS[c["pat"]])]
        except Exception as e:
            res = enc_exc(e, s)
    return {"ok": res}


if __name__ == "__main__":
    main(gen, run)
