"""Differential test: Lib/email/contentmanager.py and headerregistry.py against lean/PyLean/CoreLibs/EmailRest/Content.lean and HeaderReg.lean. See corelibs_email_steps.py for how the functions run.

Usage: python3 difftest/corelibs_email_content.py --cases 20000 --seed 1
"""

import email.contentmanager
import email.headerregistry

import common
import corelibs_email_steps as E
from corelibs_email_steps import args_, exn, flag, kwds, maybe, none, ns, obj, rnd

KW = kwds("x", "charset", "cte")
DEFECT = "email.errors.HeaderDefect"
content = E.Module(email.contentmanager, consts={}, kinds={"getattr(_, '__module__', _)": lambda: rnd("", "m", obj())}, ints={"len(_)": range(14)})
case = content.case
name = lambda: rnd("text", "text/plain", obj())
case("ContentManager.__init__", ns(1))
case("ContentManager.add_get_handler", ns(3))
case("ContentManager.add_set_handler", ns(3))
case("ContentManager.get_content", ns(2, args_, KW), weight=6, odds={"_ in _": .3})
case("ContentManager.set_content", ns(3, args_, KW), weight=3, odds={"_ == _": .3})
case("ContentManager._find_set_handler", ns(3), weight=14, odds={"_ in _": .12, "truth": .8})
case("get_text_content", ns(1, maybe))
case("get_non_text_content", ns(1))
case("get_message_content", ns(1))
case("get_and_fixup_unknown_message_content", ns(1))
case("_prepare_set", ns(4), weight=20, odds={"truth": .5}, raises=[DEFECT] * 9, kinds={"_[_]": lambda: exn(rnd(DEFECT, DEFECT, "ValueError"))})
case("_finalize_set", ns(1, none, none, none, none), weight=6)
cte = lambda: rnd(None, None, None, "7bit", "8bit", "quoted-printable", "base64", "x", obj())
case("_encode_text", ns(2, cte, obj), weight=24, odds={"_ <= _": .7, "_ == _": .5}, raises=["UnicodeDecodeError"] * 6)
sub = lambda: rnd(E.LEFT, "partial", "rfc822", "external-body", "x", obj())
some = lambda: rnd(E.LEFT, None, "7bit", "8bit", "quoted-printable", "base64", "x", obj())
rest = [maybe] * 5
case("set_text_content", ns(2, maybe, maybe, some, *rest), weight=5)
case("set_message_content", ns(2, sub, some, *rest), weight=8)
case("set_bytes_content", ns(4, some, *rest), weight=8)
assert set(content.main) == set(content.fns), set(content.main) ^ set(content.fns)

reg = E.Module(email.headerregistry, lists={"parse": ["groups"]}, kinds={"_ == _": lambda: rnd(True, False, obj())}, ints={"len(_)": [0, 1, 1, 1, 2]})
case = reg.case
word = lambda: rnd(E.LEFT, "", "a", "a\nb", "\r", None, obj(), obj())
case("Address.__init__", ns(1, word, word, word, maybe), weight=14, odds={"truth": .3, "_ in _": .15}, raises=[DEFECT], kinds={"_[_]": lambda: exn(rnd(DEFECT, "ValueError"))})
for n in ("Address.display_name", "Address.username", "Address.domain", "Group.display_name", "Group.addresses", "BaseHeader.name", "DateHeader.datetime", "AddressHeader.groups", "MIMEVersionHeader.major", "MIMEVersionHeader.minor",
          "MIMEVersionHeader.version", "ContentTypeHeader.maintype", "ContentTypeHeader.subtype", "ContentDispositionHeader.content_disposition", "ContentTransferEncodingHeader.cte", "BaseHeader.defects", "BaseHeader.__reduce__", "ParameterizedMIMEHeader.params"):
    case(n, ns(1))
case("Address.addr_spec", ns(1), weight=3)
case("Address.__repr__", ns(1))
case("Address.__str__", ns(1), weight=4)
case("Address.__eq__", ns(2), weight=4, odds={"isinstance(_, Address)": .8})
case("Group.__init__", ns(1, maybe, maybe), weight=2)
case("Group.__repr__", ns(1))
case("Group.__str__", ns(1), weight=7, kinds={".display_name": lambda: rnd(None, obj())})
case("Group.__eq__", ns(2), weight=2, odds={"isinstance(_, Group)": .8})
case("BaseHeader.__new__", ns(3), weight=4)
case("BaseHeader.init", ns(4))
case("BaseHeader._reconstruct", ns(2))
case("BaseHeader.fold", ns(2), weight=3)
case("_reconstruct_header", ns(3))
case("UnstructuredHeader.parse", ns(3))
case("DateHeader.parse", ns(3), weight=6, odds={"truth": .8, "isinstance(_, str)": .7}, raises=["ValueError"] * 6)
P = ("datetime", "groups", "params", "version", "major", "minor", "parse_tree", "defects")


def kw(*need):
    """Mostly with the names that the body takes off, in any order"""
    def g():
        l = [n for n in P if n in need and rnd(1, 1, 1, 1, 0) or n not in need and rnd(1, 0, 0)]
        E.S.rng.shuffle(l)
        return E.Pairs((n, obj()) for n in l)
    return g


for n, k in (("DateHeader", ["datetime"]), ("AddressHeader", ["groups"]), ("MIMEVersionHeader", ["version", "major", "minor"]), ("ParameterizedMIMEHeader", ["params"]), ("ContentTypeHeader", []), ("ContentDispositionHeader", []), ("ContentTransferEncodingHeader", [])):
    case(n + ".init", ns(1, args_, kw(*k)), weight=2, kinds={".content_disposition": none})
case("AddressHeader.value_parser", ns(1))
case("AddressHeader.parse", ns(3), weight=20, odds={"isinstance(_, str)": .6, "_ in _": .5})
case("AddressHeader.addresses", ns(1), weight=4, kinds={"._addresses": lambda: rnd(None, None, obj())})
case("SingleAddressHeader.address", ns(1), weight=2)
case("MIMEVersionHeader.parse", ns(3), weight=6, kinds={".minor": none})
case("ParameterizedMIMEHeader.parse", ns(3), weight=6, kinds={".params": lambda: rnd(None, obj(), obj(), obj()) if all(x[0] != ".params" for x in E.S.log) else obj()})
for n in ("ContentTransferEncodingHeader", "MessageIDHeader", "ReferencesHeader"):
    case(n + ".parse", ns(3))
case("ContentTypeHeader.content_type", ns(1))
case("HeaderRegistry.__init__", ns(1, maybe, maybe, lambda: rnd(E.LEFT, True, False, obj())), weight=2)
case("HeaderRegistry.map_to_type", ns(3))
case("HeaderRegistry.__getitem__", ns(2), weight=2)
case("HeaderRegistry.__call__", ns(3))
assert set(reg.main) == set(reg.fns), set(reg.main) ^ set(reg.fns)
gen_case = E.make(key="emailrest", content=content, headerregistry=reg)

if __name__ == "__main__":
    common.main(gen_case, lambda c: c["py"])
