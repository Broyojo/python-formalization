"""Differential test: Lib/email/_policybase.py and Lib/email/policy.py against lean/PyLean/CoreLibs/EmailMod. See corelibs_email_steps.py for how the functions run.

Usage: python3 difftest/corelibs_email.py --cases 20000 --seed 1
"""

import email._policybase as B
import email.policy as P

import common
import corelibs_email_steps as E
from corelibs_email_steps import flag, kwds, maybe, none, ns, obj, pick, rnd

KW = kwds("linesep", "max_line_length", "x", "header_factory", "utf8")
base = E.Module(B, lists={"__repr__": ["args"], "_fold": ["parts"]}, odds={"isinstance(_, str)": .7, "hasattr(_, _)": .7})
case = base.case
case("validate_header_name", ns(1))
case("_PolicyBase.__init__", ns(1, KW), weight=2, odds={"hasattr(_, _)": .85})
case("_PolicyBase.__repr__", ns(1), weight=2)
case("_PolicyBase.clone", ns(1, KW), weight=3, odds={"hasattr(_, _)": .85})
case("_PolicyBase.__setattr__", ns(1, pick("x", "linesep"), obj))
case("_PolicyBase.__add__", ns(2))
case("_append_doc", ns(1, none))
case("_extend_docstrings", ns(1), weight=8, odds={"truth": .7}, kinds={".__doc__": none, "_.startswith(_)": obj})
case("Policy.handle_defect", ns(2, E.exn), weight=2)
case("Policy.register_defect", ns(3))
case("Policy.header_max_count", ns(2))
case("Policy.header_source_parse", ns(2))
for n in ("header_store_parse", "header_fetch_parse", "fold", "fold_binary"):
    case("Policy." + n, ns(3))
case("Compat32._sanitize_header", ns(3), weight=2)
case("Compat32.header_source_parse", ns(2), weight=2)
case("Compat32.header_store_parse", ns(3))
case("Compat32.header_fetch_parse", ns(3))
case("Compat32.fold", ns(3))
case("Compat32.fold_binary", ns(3))
case("Compat32._fold", ns(2, none, flag), weight=5, kinds={".max_line_length": lambda: rnd(None, 78, obj()), "header.Header(_, header_name=_)": none})
new = E.Module(P, odds={"isinstance(_, str)": .7})
case = new.case
case("EmailPolicy.__init__", ns(1, KW), weight=2)
case("EmailPolicy.header_max_count", ns(2))
case("EmailPolicy.header_source_parse", ns(2), weight=2)
case("EmailPolicy.header_store_parse", ns(1, pick("To", "x", E.ob(1)), obj), weight=4, kinds={"_.lower()": lambda: rnd("to", "x", obj())})
case("EmailPolicy.header_fetch_parse", ns(3), weight=2)
case("EmailPolicy.fold", ns(3))
case("EmailPolicy.fold_binary", ns(3), weight=2)
case("EmailPolicy._fold", ns(1, pick("Subject", E.ob(1)), obj, lambda: rnd(E.LEFT, True, False)), weight=12,
     kinds={".refold_source": lambda: rnd("all", "long", "long", "long", "none", obj()), ".max_line_length": lambda: rnd(None, 0, 78, 78, obj())}, ints={"len(_)": [0, 1, 40, 69, 70, 76, 78, 79]}, odds={"hasattr(_, 'name')": .15, "_ > _": .2, "_ == _": .3})
assert set(base.main) == set(base.fns) and set(new.main) == set(new.fns), (set(base.main) ^ set(base.fns), set(new.main) ^ set(new.fns))
gen_case = E.make(base, new)

if __name__ == "__main__":
    common.main(gen_case, lambda c: c["py"])
