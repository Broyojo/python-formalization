"""Difftest of the text in the format spec of f-strings and t-strings (`_PyPegen_decoded_constant_from_token`,
Parser/action_helpers.c:1457-1482): raw and plain prefixes, every escape, bad escapes, text in and outside ASCII,
fields in the spec and strings in the fields. The tree with every location, or the exception with its text, or the
warnings with their lines are compared with the running interpreter's `compile`.

Run: python3 difftest/pygrammar_fspec_diff.py --cases 20000 --seed 1
"""

import common
import pygrammar_diff as pg

PIECES = [">3", ".2f", " ", "é", "ж中", "\U0001f600", "\\t", "\\n", "\\\\", "\\x41", "\\xe9", "\\x4", "\\u00e9", "\\u12", "\\U0001f600",
          "\\U00110000", "\\N{BULLET}", "\\N{nope}", "\\N", "\\101", "\\7", "\\777", "\\d", "\\é", "\\'", '\\"', "\\a\\b\\f\\r\\v", "\\\n", "\n",
          "\\ud800", "{y}", "{y!r}", "{y:{z}}", "{'s'}", "%Y-%m", "\\{", "\\}", "{{", "}}", "x", "0", "\\0", "\\x", "\x7f", "\x80", "�"]


def gen(rng):
    while True:
        out = []
        for _ in range(rng.choice([1, 1, 1, 2])):
            pre = rng.choice(["f", "f", "t", "rf", "Rt", "fR", "F", "tr"])
            q = rng.choice(["'", '"', "'''", '"""'])
            spec = "".join(rng.choice(PIECES) for _ in range(rng.randrange(0, 5)))
            body = rng.choice(["", "", "a", "é\\t"]) + "{" + rng.choice(["x", "x!r", "x=", "f'{x:\\t}'"]) + ":" + spec + "}" + rng.choice(["", "", "b", "{y:\\d}"])
            out.append(pre + q + body + q)
        c = pg.make_case(rng.choice(["", "x = ", "\n\n"]) + rng.choice([" ", " + ", "\n"]).join(out) + "\n", rng)
        if c is None:
            continue
        c["mode"] = "exec"
        if rng.random() < 0.3:
            c["fn"] = "peg.warn"
        return c


if __name__ == "__main__":
    common.main(gen, pg.run_python_peg, default_cases=20000)
