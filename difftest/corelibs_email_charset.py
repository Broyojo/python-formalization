"""Differential test: Lib/email/charset.py and _encoded_words.py against lean/PyLean/CoreLibs/EmailRest/Charset.lean. See corelibs_email_steps.py for how the functions run.

Usage: python3 difftest/corelibs_email_charset.py --cases 20000 --seed 1
"""

import email._encoded_words
import email.charset

import common
import corelibs_email_steps as E
from corelibs_email_steps import args_, flag, kwds, maybe, none, ns, obj, pick, rnd

enc = lambda: rnd(None, 1, 2, 3, obj())
char = E.Module(email.charset, consts={"QP": 1, "BASE64": 2, "SHORTEST": 3, "UNKNOWN8BIT": "unknown-8bit", "EMPTYSTRING": "", "RFC2047_CHROME_LEN": 7, "DEFAULT_CHARSET": "us-ascii"}, lists={"header_encode_lines": ["lines", "current_line"]},
                kinds={".header_encoding": enc, ".body_encoding": enc, "_._get_encoder(_)": none})
case = char.case
case("add_charset", ns(1, *[lambda: rnd(E.LEFT, None, 1, 2, 3, obj())] * 2, maybe), weight=2)
case("add_alias", ns(2))
case("add_codec", ns(2))
case("_encode", ns(1, lambda: rnd("unknown-8bit", "utf-8", obj())))
case("Charset.__init__", ns(1, lambda: rnd(E.LEFT, "UTF-8", obj(), obj())), weight=8, raises=["UnicodeError", "UnicodeEncodeError", "UnicodeDecodeError", "LookupError"] * 2, kinds={"items": lambda: tuple(obj() for _ in range(rnd(3, 3, 3, 3, 3, 3, 3, 2, 4)))})
case("Charset.__repr__", ns(1))
case("Charset.__eq__", ns(1, lambda: rnd("UTF-8", None, 1, obj(), obj())), weight=2, kinds={"_.lower()": lambda: rnd("a", "", obj())})
case("Charset.get_body_encoding", ns(1), weight=2)
case("Charset.get_output_charset", ns(1))
case("Charset.header_encode", ns(2), weight=2)
case("Charset.header_encode_lines", ns(3), weight=10, odds={"_ > _": .4})
case("Charset._get_encoder", ns(2), weight=3)
case("Charset.body_encode", ns(1, lambda: rnd("", "a", obj(), obj(), obj())), weight=4, odds={"truth": .85, "isinstance(_, str)": .6})
word = E.Module(email._encoded_words, lists={"decode": []}, kinds={"_.lower()": lambda: rnd("q", "b", "unknown-8bit", obj())})
case = word.case
case("decode_q", ns(1))
case("_QByteMap.__missing__", ns(1, lambda: rnd(65, 0, 255, obj())), weight=2)
case("encode_q", ns(1), weight=2)
case("len_q", ns(1), weight=2)
case("decode_b", ns(1), weight=8, raises=["binascii.Error"] * 9, ints={"len(_)": range(9)})
case("encode_b", ns(1))
case("len_b", ns(1), weight=2, ints={"len(_)": range(20)})
case("decode", ns(1), weight=10, raises=["UnicodeDecodeError"] * 4 + ["LookupError", "UnicodeEncodeError"] * 2, kinds={"_.split(_)": lambda: rnd(*[tuple(obj() for _ in range(5))] * 5, obj(), obj(), (obj(),) * 4, (obj(),) * 6),
     "_.partition(_)": lambda: rnd((rnd("x-y", "it's"), "", ""), (obj(), "*", obj()), obj()), "_(_)": lambda: rnd((obj(), obj()), (obj(), obj()), obj())})
case("encode", ns(1, lambda: rnd(E.LEFT, "unknown-8bit", "utf-8", obj()), lambda: rnd(E.LEFT, None, "q", "b", obj()), lambda: rnd(E.LEFT, "", "en", obj())), weight=6)
MODS = dict(charset=char, _encoded_words=word)
for n, m in MODS.items():
    assert set(m.main) == set(m.fns), (n, set(m.main) ^ set(m.fns))
gen_case = E.make(key="emailrest", **MODS)

if __name__ == "__main__":
    common.main(gen_case, lambda c: c["py"])
