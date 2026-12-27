import PyLean.CoreLibs.EmailMod.Base

/-! Lib/email/mime/*.py, CPython 3.15.2, over the world of steps. A constant of bytes is `W.glob` with its text. `params` is the `**_params` of a definition, passed on as `**_`. -/

namespace PyLean.CoreLibs.EmailRest

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Op (fmt join over)
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.Cli (raise tryX cs)

section
variable {U O : Type} (W : World U O)

/-! ### The classes -/

/-- Lib/email/mime/base.py:17-29 -/
def baseInit : O × O × O × Option O × O → M U O Unit := fun (self, maintype, subtype, policy, params) => do
  let policy := policy.getD W.none
  let policy := if W.isNone policy = true then W.glob "email.policy.compat32" else policy
  do_ W "message.Message.__init__(_, policy=_)" [self, policy]
  let ctype ← fmt W "%s/%s" (W.tup [maintype, subtype])
  do_ W "_.add_header(_, _, **_)" [self, W.s "Content-Type", ctype, params]
  putItem W self (W.s "MIME-Version") (W.s "1.0")
/-- Lib/email/mime/nonmultipart.py:16-21 -/
def nonMultiAttach : O × O → M U O Unit := fun _ => fail W "errors.MultipartConversionError" (cs "Cannot attach additional subparts to non-multipart/*")
structure DataArgs (O : Type) where
  self : O
  data : O
  subtype : Option O
  encoder : Option O
  policy : Option O
  params : O
/-- The call of the base class, `set_payload` and the encoder, as application.py:34-37, audio.py:42-45 and image.py:40-43 have them -/
def dataInit (main : String) (a : DataArgs O) (subtype : O) : M U O Unit := do
  do_ W "MIMENonMultipart.__init__(_, _, _, policy=_, **_)" [a.self, W.s main, subtype, a.policy.getD W.none, a.params]
  do_ W "_.set_payload(_)" [a.self, a.data]
  do_ W "_(_)" [a.encoder.getD (W.glob "encoders.encode_base64"), a.self]
/-- Lib/email/mime/application.py:16-37 -/
def applicationInit : DataArgs O → M U O Unit := fun a => do
  let subtype := a.subtype.getD (W.s "octet-stream")
  if W.isNone subtype = true then fail W "TypeError" (cs "Invalid application MIME subtype") else dataInit W "application" a subtype
/-- With a subtype that is None or left out, `_what` is asked; audio.py:38-45 and image.py:37-43 -/
def guessInit (main text : String) (a : DataArgs O) : M U O Unit := do
  let subtype := a.subtype.getD W.none
  let subtype ← if W.isNone subtype = true then W.call "_what(_)" [a.data] else pure subtype
  if W.isNone subtype = true then fail W "TypeError" (cs text) else dataInit W main a subtype
/-- Lib/email/mime/audio.py:16-45 -/
def audioInit : DataArgs O → M U O Unit := guessInit W "audio" "Could not find audio MIME subtype"
/-- Lib/email/mime/image.py:16-43 -/
def imageInit : DataArgs O → M U O Unit := guessInit W "image" "Could not guess image MIME subtype"
/-- Lib/email/mime/message.py:16-33 -/
def messageInit : O × O × Option O × Option O → M U O Unit := fun (self, msg, subtype, policy) => do
  do_ W "MIMENonMultipart.__init__(_, _, _, policy=_)" [self, W.s "message", subtype.getD (W.s "rfc822"), policy.getD W.none]
  if (← W.test "isinstance(_, message.Message)" [msg]) = false then fail W "TypeError" (cs "Argument is not an instance of Message") else
  do_ W "message.Message.attach(_, _)" [self, msg]
  do_ W "_.set_default_type(_)" [self, W.s "message/rfc822"]
structure MultiArgs (O : Type) where
  self : O
  subtype : Option O
  boundary : Option O
  subparts : Option O
  policy : Option O
  params : O
/-- Lib/email/mime/multipart.py:15-47 -/
def multipartInit (n : Nat) : MultiArgs O → M U O Unit := fun a => do
  do_ W "MIMEBase.__init__(_, _, _, policy=_, **_)" [a.self, W.s "multipart", a.subtype.getD (W.s "mixed"), a.policy.getD W.none, a.params]
  W.setattr "_payload" a.self (W.lst [])
  let subparts := a.subparts.getD W.none
  if (← W.truth subparts) = true then over W n subparts () fun _ p => do_ W "_.attach(_)" [a.self, p]
  let boundary := a.boundary.getD W.none
  if (← W.truth boundary) = true then do_ W "_.set_boundary(_)" [a.self, boundary]
/-- Lib/email/mime/text.py:15-40 -/
def textInit : O × O × Option O × Option O × Option O → M U O Unit := fun (self, text, subtype, charset, policy) => do
  let charset := charset.getD W.none
  let charset ← if W.isNone charset = false then pure charset else
    tryX (do do_ W "_.encode(_)" [text, W.s "us-ascii"]; return W.s "us-ascii") (on W "UnicodeEncodeError" fun _ => return W.s "utf-8")
  let c ← W.text charset
  do_ W "MIMENonMultipart.__init__(_, _, _, policy=_, charset=_)" [self, W.s "text", subtype.getD (W.s "plain"), policy.getD W.none, W.str c]
  do_ W "_.set_payload(_, _)" [self, text, charset]

/-! ### The rules -/

/-- Lib/email/mime/audio.py:55-65 -/
def audioWhat (n : Nat) : O → M U O O := fun data => do
  overE W n (← W.call "_rules" []) () (fun _ f => do
    let res ← W.call "_(_)" [f, data]
    if (← W.truth res) = true then return .inr res else return .inl ()) fun _ => W.none
/-- Lib/email/mime/image.py:50-55 -/
def imageWhat (n : Nat) : O → M U O O := audioWhat W n
/-- Lib/email/mime/audio.py:68-70 -/
def audioRule : O → M U O O := fun f => do
  do_ W "_rules.append(_)" [f]
  return f
/-- Lib/email/mime/image.py:58-60 -/
def imageRule : O → M U O O := audioRule W
/-- Lib/email/mime/audio.py:74-80 -/
def aiff : O → M U O O := fun h => do
  if (← asks W "_.startswith(_)" [h, W.glob "b'FORM'"]) = false then return W.none
  if (← W.test "_ in {b'AIFC', b'AIFF'}" [← W.call "_[_:_]" [h, W.int 8, W.int 12]]) = true then return W.s "x-aiff" else return W.none
/-- `if h.startswith(t): return v`, else None -/
def starts (t v : String) : O → M U O O := fun h => do
  if (← asks W "_.startswith(_)" [h, W.glob t]) = true then return W.s v else return W.none
/-- Lib/email/mime/audio.py:84-88 -/
def au : O → M U O O := starts W "b'.snd'" "basic"
/-- Lib/email/mime/audio.py:92-97 -/
def wav : O → M U O O := fun h => do
  if (← asks W "_.startswith(_)" [h, W.glob "b'RIFF'"]) = false then return W.none
  if (← W.test "_ != _" [← W.call "_[_:_]" [h, W.int 8, W.int 12], W.glob "b'WAVE'"]) = true then return W.none
  if (← W.test "_ != _" [← W.call "_[_:_]" [h, W.int 12, W.int 16], W.glob "b'fmt '"]) = true then return W.none
  return W.s "x-wav"
/-- `x in (a, b)` for two constants of bytes -/
def either (x : O) (a b : String) : M U O Bool := orB (W.test "_ == _" [x, W.glob a]) (W.test "_ == _" [x, W.glob b])
/-- Lib/email/mime/image.py:64-69 -/
def jpeg : O → M U O O := fun h => do
  if (← either W (← W.call "_[_:_]" [h, W.int 6, W.int 10]) "b'JFIF'" "b'Exif'") = true then return W.s "jpeg"
  if (← W.test "_ == _" [← W.call "_[:_]" [h, W.int 4], W.glob "b'\\xff\\xd8\\xff\\xdb'"]) = true then return W.s "jpeg"
  return W.none
/-- Lib/email/mime/image.py:73-75 -/
def png : O → M U O O := starts W "b'\\x89PNG\\r\\n\\x1a\\n'" "png"
/-- Lib/email/mime/image.py:79-82 -/
def gif : O → M U O O := fun h => do
  if (← either W (← W.call "_[:_]" [h, W.int 6]) "b'GIF87a'" "b'GIF89a'") = true then return W.s "gif" else return W.none
/-- Lib/email/mime/image.py:86-89 -/
def tiff : O → M U O O := fun h => do
  if (← either W (← W.call "_[:_]" [h, W.int 2]) "b'MM'" "b'II'") = true then return W.s "tiff" else return W.none
/-- Lib/email/mime/image.py:93-96 -/
def rgb : O → M U O O := starts W "b'\\x01\\xda'" "rgb"
/-- `P`, one of two digits and a blank, as image.py:102-104, 110-112 and 118-120 have them; `80` is `ord(b'P')`. -/
def portable (digits v : String) : O → M U O O := fun h => do
  if (← W.num "len(_)" [h]) < 3 then return W.none
  if (← W.test "_ == _" [← idx W h (W.int 0), W.int 80]) = false then return W.none
  if (← W.test "_ in _" [← idx W h (W.int 1), W.glob digits]) = false then return W.none
  if (← W.test "_ in _" [← idx W h (W.int 2), W.glob "b' \\t\\n\\r'"]) = false then return W.none
  return W.s v
/-- Lib/email/mime/image.py:100-104 -/
def pbm : O → M U O O := portable W "b'14'" "pbm"
/-- Lib/email/mime/image.py:108-112 -/
def pgm : O → M U O O := portable W "b'25'" "pgm"
/-- Lib/email/mime/image.py:116-120 -/
def ppm : O → M U O O := portable W "b'36'" "ppm"
/-- Lib/email/mime/image.py:124-127 -/
def rast : O → M U O O := starts W "b'Y\\xa6j\\x95'" "rast"
/-- Lib/email/mime/image.py:131-134 -/
def xbm : O → M U O O := starts W "b'#define '" "xbm"
/-- Lib/email/mime/image.py:138-140 -/
def bmp : O → M U O O := starts W "b'BM'" "bmp"
/-- Lib/email/mime/image.py:144-146 -/
def webp : O → M U O O := fun h => do
  if (← asks W "_.startswith(_)" [h, W.glob "b'RIFF'"]) = false then return W.none
  if (← W.test "_ == _" [← W.call "_[_:_]" [h, W.int 8, W.int 12], W.glob "b'WEBP'"]) = true then return W.s "webp" else return W.none
/-- Lib/email/mime/image.py:150-152 -/
def exr : O → M U O O := starts W "b'v/1\\x01'" "exr"
end
end PyLean.CoreLibs.EmailRest
