"""Differential test: Lib/email/encoders.py, errors.py, iterators.py, parser.py, __init__.py and mime/*.py against lean/PyLean/CoreLibs/EmailRest. See corelibs_email_steps.py for how the functions run.

Usage: python3 difftest/corelibs_email_small.py --cases 20000 --seed 1
"""

import email
import email.encoders
import email.errors
import email.iterators
import email.mime.application
import email.mime.audio
import email.mime.base
import email.mime.image
import email.mime.message
import email.mime.multipart
import email.mime.nonmultipart
import email.mime.text
import email.parser

import common
import corelibs_email_steps as E
from corelibs_email_steps import args_, flag, kwds, maybe, none, ns, obj, pick, rnd

KW = kwds("policy", "_class", "x", "name", "charset")
enc = E.Module(email.encoders)
enc.case("_qencode", ns(1))
enc.case("encode_base64", ns(1), weight=2)
enc.case("encode_quopri", ns(1), weight=2)
enc.case("encode_7or8bit", ns(1), weight=2, kinds={"_.get_payload(decode=_)": none}, raises=["UnicodeError", "UnicodeEncodeError"] * 3)
enc.case("encode_noop", ns(1))
err = E.Module(email.errors)
err.case("MessageDefect.__init__", ns(1, maybe), weight=2)
err.case("HeaderDefect.__init__", ns(1, args_, KW))
err.case("NonPrintableDefect.__init__", ns(2))
err.case("NonPrintableDefect.__str__", ns(1))
it = E.Module(email.iterators, globs=("sys.stdout",))
it.case("walk", ns(1), weight=2, odds={"truth": .8})
it.case("body_line_iterator", ns(1, lambda: rnd(E.LEFT, True, False, obj())), weight=3, odds={"isinstance(_, str)": .7})
it.case("typed_subpart_iterator", ns(1, lambda: rnd(E.LEFT, "text", "image", obj()), lambda: rnd(E.LEFT, None, "plain", obj())), weight=4, odds={"_ == _": .7},
        kinds={"_.get_content_maintype()": lambda: rnd("text", "image", obj()), "_.get_content_subtype()": lambda: rnd("plain", "html", obj())})
it.case("_structure", ns(1, maybe, lambda: rnd(E.LEFT, 0, 1, 2, obj()), lambda: rnd(E.LEFT, True, False, obj())), weight=5, odds={"truth": .7}, kinds={"_.get_content_type()": lambda: rnd("text/plain", obj())})
par = E.Module(email.parser)
par.case("Parser.__init__", ns(1, maybe, maybe))
par.case("Parser.parse", ns(2, lambda: rnd(E.LEFT, True, False, obj())), weight=4, odds={"truth": .7})
for n in ("Parser.parsestr", "BytesParser.parse", "BytesParser.parsebytes"):
    par.case(n, ns(2, lambda: rnd(E.LEFT, True, False, obj())), weight=2)
for n in ("HeaderParser.parse", "HeaderParser.parsestr", "BytesHeaderParser.parse", "BytesHeaderParser.parsebytes"):
    par.case(n, ns(2, lambda: rnd(E.LEFT, True, False, obj())))
par.case("BytesParser.__init__", ns(1, args_, KW))
top = E.Module(email)
for n in ("message_from_string", "message_from_bytes", "message_from_file", "message_from_binary_file"):
    top.case(n, ns(1, args_, KW))
sub = lambda: rnd(E.LEFT, None, None, "x", obj())
app, audio, base, image, message, multi, nonmulti, text = (E.Module(getattr(email.mime, m), globs=("_rules",)) for m in ("application", "audio", "base", "image", "message", "multipart", "nonmultipart", "text"))
app.case("MIMEApplication.__init__", ns(2, sub, maybe, maybe, KW), weight=2)
for m, c in ((audio, "MIMEAudio"), (image, "MIMEImage")):
    m.case(c + ".__init__", ns(2, sub, maybe, maybe, KW), weight=3, kinds={"_what(_)": none})
    m.case("_what", ns(1), weight=2)
    m.case("rule", ns(1))
for n in ("_aiff", "_au", "_wav"):
    audio.case(n, ns(1), weight=2 if n != "_au" else 1, odds={"truth": .8, "_ != _": .25})
for n in ("jpeg", "png", "gif", "tiff", "rgb", "pbm", "pgm", "ppm", "rast", "xbm", "bmp", "webp", "exr"):
    p = n in ("pbm", "pgm", "ppm")
    image.case("_" + n, ns(1), weight=3 if p else 1, odds={"truth": .8, "_ == _": .8 if p else .4, "_ in _": .8}, ints={"len(_)": [0, 2, 3, 3, 4, 9]})
base.case("MIMEBase.__init__", ns(3, KW, maybe), weight=2)
message.case("MIMEMessage.__init__", ns(2, maybe, maybe), weight=2, odds={"isinstance(_, message.Message)": .8})
multi.case("MIMEMultipart.__init__", ns(1, maybe, maybe, lambda: rnd(E.LEFT, None, [], (), obj(), obj()), maybe, KW), weight=4, odds={"truth": .7})
nonmulti.case("MIMENonMultipart.attach", ns(2))
text.case("MIMEText.__init__", ns(2, maybe, lambda: rnd(E.LEFT, None, "utf-8", obj()), maybe), weight=3, raises=["UnicodeEncodeError"] * 3)
MODS = dict(encoders=enc, errors=err, iterators=it, parser=par, init=top, application=app, audio=audio, base=base, image=image, message=message, multipart=multi, nonmultipart=nonmulti, text=text)
for n, m in MODS.items():
    assert set(m.main) == set(m.fns), (n, set(m.main) ^ set(m.fns))
gen_case = E.make(key="emailrest", **MODS)

if __name__ == "__main__":
    common.main(gen_case, lambda c: c["py"])
