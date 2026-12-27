import PyLean.Registry
import PyLean.CoreLibs.EmailRest.SmallLaws

/-! Laws of the rest of the email package -/

namespace PyLean.CoreLibs.EmailRest
open PyLean.Registry
def lawWorld : String := "The mirrored body, the same as that of the row, runs in a world whose steps answer as Python does; that they do is an assumption, tested on CPython by difftest/corelibs_email_laws.py. A loop has more passes than it needs. "

def lawEntries : List Entry := [
  { id := "email-walk-rows-law", pyFile := "Lib/email/iterators.py", pyFns := ["walk"]
    statement := "For every tree of messages, of any depth and width: the generator `walk` of iterators.py yields the messages at a list of places in which every place of the tree is, none twice; a message comes before all messages inside it, and those before all of later parts."
    source := "Lib/email/iterators.py:19-28; Doc/library/email.message.rst:472-477", status := .proven, prop := ``WalkGenInOrder, thm := some ``walkGenInOrder_proven
    notes := lawWorld ++ "The body is that of the row, with its steps `yield` and `yield from`; the `walk()` of a part gives all that the same generator yields for it. email-walk-law says the same of a function that gives a list. Assumptions: the caller only asks for the next item, and the tree does not change while it is walked. `walkAfter_wrong` refutes it for a generator that yields a message after its parts. Direct test: email-walk-law." },
  { id := "email-encoders-law", pyFile := "Lib/email/encoders.py", pyFns := ["encode_base64", "encode_quopri", "encode_7or8bit"]
    statement := "For a message with any headers but one of an encoding, whose payload was set to some bytes: `encode_base64` makes the payload the base64 of the bytes and adds a header `Content-Transfer-Encoding: base64`; `encode_quopri` the same with quoted-printable; `encode_7or8bit` leaves the payload and adds `7bit` if all bytes are below 128 or there is no payload, and else `8bit`. All other headers stay, and the default type stays."
    source := "Lib/email/encoders.py:25-61; Doc/library/email.encoders.rst:32-62", status := .proven, prop := ``EncodersLaw, thm := some ``encodersLaw_proven
    notes := lawWorld ++ "The base64 of the bytes and what `_qencode` gives are any functions. Hypothesis: `get_payload(decode=True)` gives the bytes that were set, as it does without a header of an encoding; bytes and the text that `set_payload` makes of them by ascii with surrogateescape are one value here. `bitsSwapped_wrong` refutes the law for the two names the other way round. Direct test: email-mime-law." },
  { id := "email-mime-law", pyFile := "Lib/email/mime/base.py", pyFns := ["MIMEBase.__init__"]
    statement := "The classes set the headers that they document. A new message of each class has first `Content-Type`, the main type, `/`, the subtype and the parameters, then `MIME-Version: 1.0`. MIMEApplication, MIMEAudio and MIMEImage then have `Content-Transfer-Encoding: base64` and as payload the base64 of the data; the subtype is the one that is given; if none is, `octet-stream` for application, and for the other two what `_what` finds, or a TypeError before anything is set. None as the subtype of application is a TypeError. MIMEMessage has the one message as its list of parts and the default type message/rfc822, and is a TypeError for anything else. MIMEText has the charset that is given in its header, or `us-ascii` for a text of ascii and `utf-8` for any other, and its payload is set with the same charset. MIMEMultipart has its subparts, in order, as its list of parts, an empty list if there are none."
    source := "Lib/email/mime/base.py:17-29, application.py:16-37, audio.py:16-45, image.py:16-43, message.py:16-33, multipart.py:15-47, text.py:15-40; Doc/library/email.mime.rst", status := .proven, prop := ``MimeLaw, thm := some ``mimeLaw_proven
    notes := lawWorld ++ "The bodies of all seven `__init__` run on the mirrored body of MIMEBase and of `encode_base64`. The text that `add_header` makes of the parameters, base64 and `_what` are any functions; the methods of Message are functions of SmallLaws.lean (their bodies are in other entries). Limits: the policy, the encoder and the boundary are left out; for a text, that `set_payload` with a charset adds the header of the encoding is not said here. `appEarly_wrong`, `textAscii_wrong` and `multiNoList_wrong` refute parts of the law for wrong functions. Direct test: email-mime-law." }
]
end PyLean.CoreLibs.EmailRest
