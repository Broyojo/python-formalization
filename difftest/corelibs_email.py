"""Differential test: Lib/email/_policybase.py, policy.py and message.py against lean/PyLean/CoreLibs/EmailMod. See corelibs_email_steps.py for how the functions run.

Usage: python3 difftest/corelibs_email.py --cases 20000 --seed 1
"""

import email._policybase as B
import email.message as M
import email.policy as P

import common
import corelibs_email_steps as E
from steplib import S
from corelibs_email_steps import args_, flag, kwds, maybe, none, ns, obj, pick, rnd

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

COUNT = {"_.count(_)": "n", "_.count(_, _, _)": "n", "_.find(_, _)": "n", "_.find(_, _, _)": "n"}
msg = E.Module(M, lists={n: v.split() for n, v in {"_parseparam": "plist", "_decode_uu": "decoded_lines", "__delitem__": "newheaders", "get_all": "values", "add_header": "parts", "_get_params_preserve": "params", "set_boundary": "newparams newheaders parts",
                                              "iter_attachments": "attachments seen", "_make_multipart": "keep_headers part_headers"}.items()},
               consts={"SEMISPACE": "; "}, kinds=COUNT, ints={"_.count(_)": [1, 1, 1, 0, 2]}, odds={"_ in _": .7, "_ == _": .5})
case = msg.case
name = pick("To", "Subject", E.ob(1))
seps = {"_.find(_, _)": [0, 1, 2, 3, 4, 7, -1, -1], "_.find(_, _, _)": [-1, 0, 2, 3], "_.count(_, _, _)": [0, 0, 1, 2]}
case("_splitparam", ns(1), kinds={"items": lambda: tuple(obj() for _ in range(rnd(3, 3, 3, 3, 3, 2, 4)))})
case("_formatparam", ns(1, maybe, lambda: rnd(E.LEFT, True, False, E.ob(1))), weight=4, raises=["UnicodeEncodeError"] * 3, ints={"len(_)": [1, 3, 3, 0]}, odds={"isinstance(_, tuple)": .3})
case("_parseparam", ns(1), weight=8, ints=seps)
case("_unquotevalue", ns(1))
case("_decode_uu", ns(1), weight=8, raises=["binascii.Error"] * 3, kinds={"items": lambda: tuple(obj() for _ in range(rnd(3, 3, 3, 3, 3, 2))), "_[_]": "n"}, ints={"_[_]": [0, 32, 33, 77, 96, 255]}, odds={"truth": .8, "_ == _": .2})
case("Message.__init__", ns(1, maybe), weight=2)
case("Message.__str__", ns(1))
case("Message.as_string", ns(1, maybe, maybe, maybe))
case("Message.__bytes__", ns(1))
case("Message.as_bytes", ns(1, maybe, maybe))
case("Message.is_multipart", ns(1))
case("Message.set_unixfrom", ns(2))
case("Message.get_unixfrom", ns(1))
case("Message.attach", ns(2), weight=2, raises=["AttributeError"] * 3, kinds={"._payload": none})
case("Message.get_payload", ns(1, lambda: rnd(None, None, None, 0, obj(), E.LEFT), lambda: rnd(E.LEFT, True, True, True, False, obj())), weight=14, raises=["UnicodeEncodeError", "LookupError"],
     kinds={"_.lower()": lambda: rnd("quoted-printable", "base64", "base64", "x-uuencode", "uue", "7bit", obj()), ".cte": lambda: rnd("base64", "uuencode", "x-uue", "8bit", obj())}, odds={"_ == _": .3, "truth": .6, "isinstance(_, str)": .7})
case("Message.set_payload", ns(2, maybe), weight=5)
case("Message.set_charset", ns(1, none), weight=6, raises=["TypeError"] * 2 + ["UnicodeError"], odds={"_ in _": .4})
case("Message.get_charset", ns(1))
case("Message.__len__", ns(1))
case("Message.__getitem__", ns(2), kinds={"_.get(_)": none})
case("Message.__setitem__", ns(1, name, obj), weight=3, kinds={"_.header_max_count(_)": lambda: rnd(None, 1, 1, 2, obj())})
case("Message.__delitem__", ns(2), weight=2)
case("Message.__contains__", ns(2), weight=2)
case("Message.__iter__", ns(1))
case("Message.keys", ns(1))
case("Message.values", ns(1))
case("Message.items", ns(1))
case("Message.get", ns(2, maybe), weight=2)
case("Message.set_raw", ns(3))
case("Message.raw_items", ns(1))
case("Message.get_all", ns(2, maybe), weight=2)
case("Message.add_header", ns(1, name, none, lambda: E.Pairs((k, none()) for k in S.rng.sample(["file_name", "size", "x"], S.rng.randrange(4)))), weight=2)
case("Message.replace_header", ns(3), weight=4, ints={"len(_)": [0, 1, 2, 3, 3]}, odds={"_ == _": .3})
case("Message.get_content_type", ns(1), weight=2)
case("Message.get_content_maintype", ns(1))
case("Message.get_content_subtype", ns(1))
case("Message.get_default_type", ns(1))
case("Message.set_default_type", ns(2))
case("Message._get_params_preserve", ns(3), weight=4)
case("Message.get_params", ns(1, maybe, maybe, maybe), weight=3)
case("Message.get_param", ns(2, maybe, maybe, maybe), weight=3)
case("Message.set_param", ns(3, maybe, maybe, maybe, maybe, maybe), weight=9, odds={"_ in _": .5, "isinstance(_, tuple)": .3}, kinds={"_.get(_)": none})
case("Message.del_param", ns(2, maybe, maybe), weight=4, odds={"_ in _": .9})
case("Message.set_type", ns(2, maybe, maybe), weight=4)
case("Message.get_filename", ns(1, maybe), weight=2)
case("Message.get_boundary", ns(1, maybe), weight=2)
case("Message.set_boundary", ns(2), weight=6)
case("Message.get_content_charset", ns(1, maybe), weight=5, raises=["LookupError", "UnicodeError", "UnicodeError"], odds={"isinstance(_, tuple)": .7})
case("Message.get_charsets", ns(1, maybe))
case("Message.get_content_disposition", ns(1), kinds={"_.get(_)": none})
two = {"items": lambda: tuple(rnd("text", "multipart", "multipart", "related", "html", "alternative", "mixed", obj()) for _ in range(rnd(*[2] * 9, 1, 3)))}
some = lambda n, *v: {**two, n: lambda: tuple(rnd(*v) for _ in range(2)) if S.rng.random() < .9 else (obj(),)}
case("MIMEPart.__init__", ns(1, maybe))
case("MIMEPart.as_string", ns(1, maybe, maybe, maybe))
case("MIMEPart.__str__", ns(1))
case("MIMEPart.is_attachment", ns(1), kinds={"_.get(_)": none})
case("MIMEPart._find_body", ns(2, lambda: rnd(obj(), ("related", "html"))), weight=12, kinds={"items": lambda: rnd(("text", "html"), ("text", obj()), *[("multipart", "related")] * 4, *[("multipart", "mixed")] * 2, ("image", "png"), (obj(), obj()), ("a",))}, odds={"truth": .6}, never={"_.is_attachment()"})
case("MIMEPart.get_body", ns(1, lambda: rnd(E.LEFT, obj())), weight=3, items={"next": lambda: rnd((0, obj()), (1, obj()), (2, obj()), (3, obj()), obj())})
case("MIMEPart.iter_attachments", ns(1), weight=14, raises=["AttributeError"], kinds={"items": lambda: rnd(("text", "html"), ("text", "plain"), ("multipart", obj()), *[("multipart", "related")] * 4, *[("multipart", "mixed")] * 5, ("multipart", "alternative"), (obj(), obj()), ("a",))})
case("MIMEPart.iter_parts", ns(1))
case("MIMEPart.get_content", ns(1, args_, KW, maybe), weight=2)
case("MIMEPart.set_content", ns(1, args_, KW, maybe), weight=2)
case("MIMEPart._make_multipart", ns(1, pick("mixed", "related", E.ob(2)), lambda: rnd(("alternative", "mixed"), (), obj()), none), weight=6, kinds={"_.get_content_maintype()": lambda: rnd("text", "multipart", obj())}, odds={"_ in _": .3})
for n in ("related", "alternative", "mixed"):
    case("MIMEPart.make_" + n, ns(1, maybe))
case("MIMEPart._add_multipart", ns(1, pick("mixed", "related"), args_, KW, maybe), weight=5, kinds={"_.get_content_maintype()": lambda: rnd("text", "multipart", "multipart", obj()), "_.get_content_subtype()": lambda: rnd("mixed", "related", obj())})
for n in ("add_related", "add_alternative", "add_attachment"):
    case("MIMEPart." + n, ns(1, args_, KW))
case("MIMEPart.clear", ns(1))
case("MIMEPart.clear_content", ns(1), weight=2)
case("EmailMessage.set_content", ns(1, args_, KW), weight=2)
assert set(msg.main) == set(msg.fns) - {"MIMEPart.walk"}, set(msg.main) ^ set(msg.fns)
assert set(base.main) == set(base.fns) and set(new.main) == set(new.fns), (set(base.main) ^ set(base.fns), set(new.main) ^ set(new.fns))
gen_case = E.make(base, new, msg)

if __name__ == "__main__":
    common.main(gen_case, lambda c: c["py"])
