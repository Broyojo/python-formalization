"""Differential test: Lib/email/header.py against lean/PyLean/CoreLibs/EmailRest/Header.lean. See corelibs_email_steps.py for how the functions run.

Usage: python3 difftest/corelibs_email_header.py --cases 20000 --seed 1
"""

import email.header

import common
import corelibs_email_steps as E
from corelibs_email_steps import maybe, none, ns, obj, rnd

E.L.xclass("HeaderParseError", "errors.MessageParseError")
cset = lambda: rnd(None, "us-ascii", "utf-8", "unknown-8bit", obj(), obj())
pair = lambda: tuple([obj(), cset()]) if rnd(*[1] * 30, 0) else rnd((obj(),), (obj(),) * 3)
text = lambda: rnd("", " ", "a", obj(), obj())
head = E.Module(email.header, consts={"SPACE": " ", "BSPACE": b" ", "EMPTYSTRING": "", "NL": "\n", "MAXLINELEN": 78, "FWS": " \t", "_charset.UNKNOWN8BIT": "unknown-8bit"},
                lists={"decode_header": ["words", "droplist", "decoded_words", "collapsed"], "__str__": ["uchunks"], "_normalize": ["chunks", "last_chunk"]},
                kinds={"next": pair, "items": pair, "_.pop()": lambda: rnd((obj(), obj()), (obj(), obj()), obj()), "_.header_encoding": none, ".header_encoding": none}, ints={"_.part_count()": range(5), "._initial_size": range(-1, 3), "len(_)": range(9)})
case = head.case
encs = lambda: rnd("q", "b", obj())
case("decode_header", ns(1), weight=24, odds={"hasattr(_, '_chunks')": .1, "truth": .75}, raises=["binascii.Error"] * 4, kinds={"_.lower()": encs, "_.isspace()": lambda: rnd(True, True, obj())})
case("make_header", ns(1, maybe, maybe, maybe), weight=5)
case("Header.__init__", ns(1, *[maybe] * 6), weight=4)
case("Header.__str__", ns(1), weight=14, odds={"_ == _": .3})
case("Header.__eq__", ns(2))
case("Header.append", ns(2, maybe, maybe), weight=8, raises=["UnicodeEncodeError"] * 9)
case("Header._nonctext", ns(1, text), weight=2)
case("Header.encode", ns(1, maybe, lambda: rnd(E.LEFT, None, 0, 5, obj()), maybe), weight=24, odds={"_ == _": .3, "truth": .6})
case("Header._normalize", ns(1), weight=5)
case("_ValueFormatter.__init__", ns(5))
case("_ValueFormatter._str", ns(2))
case("_ValueFormatter.__str__", ns(1))
case("_ValueFormatter.newline", ns(1), weight=4)
case("_ValueFormatter.add_transition", ns(1))
case("_ValueFormatter.feed", ns(4), weight=6, raises=["IndexError"] * 6)
case("_ValueFormatter._maxlengths", ns(1), weight=2, kinds={"yield _": E.closed})
case("_ValueFormatter._ascii_split", ns(1, text, text, obj), weight=5, kinds={"next": text})
case("_ValueFormatter._append_chunk", ns(3), weight=20, odds={"_ > _": .8}, kinds={"_[_]": lambda: rnd("", " ", obj(), obj())})
case("_Accumulator.__init__", ns(1, maybe))
case("_Accumulator.push", ns(3))
case("_Accumulator.pop_from", ns(1, maybe))
case("_Accumulator.pop", ns(1))
case("_Accumulator.__len__", ns(1), weight=2)
case("_Accumulator.__str__", ns(1), weight=2)
case("_Accumulator.reset", ns(1, maybe))
case("_Accumulator.is_onlyws", ns(1), weight=2)
case("_Accumulator.part_count", ns(1))
assert set(head.main) == set(head.fns), set(head.main) ^ set(head.fns)
gen_case = E.make(key="emailrest", header=head)

if __name__ == "__main__":
    common.main(gen_case, lambda c: c["py"])
