"""Differential test: Lib/email/_policybase.py, policy.py, message.py, feedparser.py and generator.py against lean/PyLean/CoreLibs/EmailMod. See corelibs_email_steps.py for how the functions run.

Usage: python3 difftest/corelibs_email.py --cases 20000 --seed 1
"""

import email._policybase as B
import email.feedparser as F
import email.generator as G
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

NEED = E.Mod("NeedMoreData")
LINE = lambda: rnd(NEED, obj(), obj(), obj())
feed = E.Module(F, lists={"_parsegen": "headers lines preamble epilogue".split(), "_parse_headers": ["lastvalue"]}, consts={"EMPTYSTRING": "", "NL": "\n"}, kinds={"_.find(_)": "n"}, plain=("reversed", "assert"))
case = feed.case
case("BufferedSubFile.__init__", ns(1))
case("BufferedSubFile.push_eof_matcher", ns(2))
case("BufferedSubFile.pop_eof_matcher", ns(1))
case("BufferedSubFile.close", ns(1))
case("BufferedSubFile.readline", ns(1), weight=2)
case("BufferedSubFile.unreadline", ns(1, LINE))
case("BufferedSubFile.push", ns(2), weight=3)
case("BufferedSubFile.pushlines", ns(2))
case("BufferedSubFile.__iter__", ns(1))
case("BufferedSubFile.__next__", ns(1), kinds={"_.readline()": lambda: rnd("", "x", obj(), NEED)})
case("FeedParser.__init__", ns(1, maybe, lambda: rnd(E.LEFT, obj())), weight=2, raises=["TypeError"] * 3, kinds={".message_factory": none})
case("FeedParser._set_headersonly", ns(1))
case("FeedParser.feed", ns(2))
case("FeedParser._call_parse", ns(1), raises=["StopIteration"] * 3)
case("FeedParser.close", ns(1), weight=3)
case("FeedParser._new_message", ns(1), weight=3, kinds={"._cur": none})
case("FeedParser._pop_message", ns(1))
kind = lambda t: dict(kinds={"_.readline()": lambda: rnd(NEED, "", *[obj() for _ in range(14)]), "_.lower()": lambda: rnd("8bit", "8bit", "7bit", "binary", "base64", obj()), "_.group(_)": lambda: rnd(None, None, obj()), "next": LINE, "_.get_content_type()": lambda: rnd("message/delivery-status" if t == "status" else "x/y"),
                             "_.get_content_maintype()": lambda: rnd(t, t, t, "text", obj()), "_.get_boundary()": lambda: rnd(None, *[obj() for _ in range(15)]), ".epilogue": lambda: rnd(None, "", obj(), obj()), "._headersonly": lambda: t == "raw" or rnd(*[False] * 9, obj())},
                      odds={"truth": .65, "_ == _": .12, "_.startswith(_)": .8})
for t, w in [("multipart", 60), ("status", 6), ("message", 4), ("raw", 3), ("text", 3)]:
    feed.fns[f"FeedParser._parsegen/{t}"] = feed.fns["FeedParser._parsegen"]
    case(f"FeedParser._parsegen/{t}", ns(1), weight=w, **kind(t))
case("FeedParser._parse_headers", ns(1, lambda: tuple(obj() for _ in range(rnd(0, 1, 1, 2, 3, 3, 4)))), weight=16, odds={"_ in _": .35, "truth": .6}, ints={"_.find(_)": [0, 1, 3, 3, 7, -1]})
case("BytesFeedParser.feed", ns(2))
assert {n.split("/")[0] for n in feed.fns} == {n.split("/")[0] for n in feed.main} and set(feed.main) ^ set(feed.fns) == {"FeedParser._parsegen"}, set(feed.main) ^ set(feed.fns)

gen = E.Module(G, lists={"_handle_multipart": ["msgtexts"], "_handle_message_delivery_status": ["blocks"]}, consts={"UNDERSCORE": "_", "NL": "\n"})
case = gen.case
case("Generator.__init__", ns(2, lambda: rnd(E.LEFT, None, False, True, obj()), maybe, maybe), weight=3)
case("Generator.write", ns(2))
case("Generator.flatten", ns(2, lambda: rnd(E.LEFT, True, False, obj()), maybe), weight=5, kinds={".policy": lambda: rnd(None, obj()), ".maxheaderlen": lambda: rnd(None, 0, obj())})
case("Generator.clone", ns(2))
case("Generator._new_buffer", ns(1))
case("Generator._encode", ns(2))
case("Generator._write_lines", ns(2), weight=2, odds={"truth": .7})
case("Generator._write", ns(2), weight=6, kinds={"_.get(_)": none, "getattr(_, '_write_headers', _)": none, "._munge_cte": lambda: rnd(None, obj(), obj())})
case("Generator._dispatch", ns(2), weight=3, kinds={"getattr(_, _, _)": none})
case("Generator._write_headers", ns(2), weight=4, odds={"truth": .6})
case("Generator._handle_text", ns(2), weight=5, kinds={"_.get_payload()": lambda: rnd(None, *[obj() for _ in range(6)]), "_.get_param(_)": none}, odds={"isinstance(_, str)": .85})
case("Generator._handle_multipart", ns(2), weight=16, kinds={"_.get_payload()": lambda: rnd(None, *[obj() for _ in range(6)]), ".preamble": none, ".epilogue": none}, odds={"isinstance(_, str)": .1, "isinstance(_, list)": .8})
case("Generator._handle_multipart_signed", ns(2), weight=2)
case("Generator._handle_message_delivery_status", ns(2), weight=5, odds={"truth": .8})
case("Generator._handle_message", ns(2), weight=2)
case("Generator._make_boundary", ns(1, lambda: rnd(E.LEFT, None, obj(), obj(), obj())), weight=3, odds={"truth": .6})
case("Generator._compile_re", ns(3))
case("BytesGenerator.write", ns(2))
case("BytesGenerator._new_buffer", ns(1))
case("BytesGenerator._encode", ns(2))
case("BytesGenerator._write_headers", ns(2), weight=4, odds={"truth": .6})
case("BytesGenerator._handle_text", ns(2), weight=4, kinds={"._payload": lambda: rnd(None, *[obj() for _ in range(5)]), ".cte_type": lambda: rnd("7bit", "8bit", "8bit", obj())}, odds={"truth": .7})
case("BytesGenerator._compile_re", ns(3))
case("DecodedGenerator.__init__", ns(2, maybe, maybe, maybe, maybe))
case("DecodedGenerator._dispatch", ns(2), weight=5, kinds={"_.get_content_maintype()": lambda: rnd("text", "multipart", "image", "image", obj())})
assert set(gen.main) == set(gen.fns), set(gen.main) ^ set(gen.fns)
assert set(base.main) == set(base.fns) and set(new.main) == set(new.fns), (set(base.main) ^ set(base.fns), set(new.main) ^ set(new.fns))
gen_case = E.make(base, new, msg, feed, gen)

if __name__ == "__main__":
    common.main(gen_case, lambda c: c["py"])
