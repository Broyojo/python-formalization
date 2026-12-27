import PyLean.CoreLibs.EmailRest.Mime

/-! Functions that one could write in place of those of Lib/email/mime/*.py, each with one mistake of meaning. They are refuted in MimeWrong.lean. -/

set_option linter.unusedVariables false

namespace PyLean.CoreLibs.EmailRest

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Op (fmt join over)
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.Cli (raise tryX cs)

section
variable {U O : Type} (W : World U O)

/-- loses the parameters -/
def baseNoParams : O × O × O × Option O × O → M U O Unit := fun (self, m, sub, policy, _) => do
  let policy := policy.getD W.none
  let policy := if W.isNone policy = true then W.glob "email.policy.compat32" else policy
  do_ W "message.Message.__init__(_, policy=_)" [self, policy]
  do_ W "_.add_header(_, _)" [self, W.s "Content-Type", ← fmt W "%s/%s" (W.tup [m, sub])]
  putItem W self (W.s "MIME-Version") (W.s "1.0")
/-- passes None on as the policy -/
def baseNonePolicy : O × O × O × Option O × O → M U O Unit := fun (self, m, sub, policy, params) => do
  do_ W "message.Message.__init__(_, policy=_)" [self, policy.getD W.none]
  do_ W "_.add_header(_, _, **_)" [self, W.s "Content-Type", ← fmt W "%s/%s" (W.tup [m, sub]), params]
  putItem W self (W.s "MIME-Version") (W.s "1.0")
/-- attaches after all -/
def attachDoes : O × O → M U O Unit := fun (self, p) => do_ W "message.Message.attach(_, _)" [self, p]
/-- takes None for the default subtype -/
def appNone : DataArgs O → M U O Unit := fun a =>
  let sub := a.subtype.getD W.none
  dataInit W "application" a (if W.isNone sub = true then W.s "octet-stream" else sub)
/-- lets the encoder run before there is a payload -/
def dataEarly (main : String) (a : DataArgs O) (sub : O) : M U O Unit := do
  do_ W "MIMENonMultipart.__init__(_, _, _, policy=_, **_)" [a.self, W.s main, sub, a.policy.getD W.none, a.params]
  do_ W "_(_)" [a.encoder.getD (W.glob "encoders.encode_base64"), a.self]
  do_ W "_.set_payload(_)" [a.self, a.data]
/-- lets the encoder run before there is a payload -/
def appEarly : DataArgs O → M U O Unit := fun a =>
  let sub := a.subtype.getD (W.s "octet-stream")
  if W.isNone sub = true then fail W "TypeError" (cs "Invalid application MIME subtype") else dataEarly W "application" a sub
/-- asks `_what` even if a subtype is given -/
def guessAlways (main text : String) (a : DataArgs O) : M U O Unit := do
  let sub ← W.call "_what(_)" [a.data]
  if W.isNone sub = true then fail W "TypeError" (cs text) else dataInit W main a sub
/-- takes a type that says nothing if none is found -/
def guessPlain (main : String) (a : DataArgs O) : M U O Unit := do
  let sub := a.subtype.getD W.none
  let sub ← if W.isNone sub = true then W.call "_what(_)" [a.data] else pure sub
  dataInit W main a (if W.isNone sub = true then W.s "octet-stream" else sub)
/-- asks `_what` even if a subtype is given -/
def audioAlways : DataArgs O → M U O Unit := guessAlways W "audio" "Could not find audio MIME subtype"
/-- takes `octet-stream` if no type is found -/
def audioPlain : DataArgs O → M U O Unit := guessPlain W "audio"
/-- asks `_what` even if a subtype is given -/
def imageAlways : DataArgs O → M U O Unit := guessAlways W "image" "Could not guess image MIME subtype"
/-- takes `octet-stream` if no type is found -/
def imagePlain : DataArgs O → M U O Unit := guessPlain W "image"
/-- attaches by the method of the object, which always raises -/
def msgOwnAttach : O × O × Option O × Option O → M U O Unit := fun (self, msg, subtype, policy) => do
  do_ W "MIMENonMultipart.__init__(_, _, _, policy=_)" [self, W.s "message", subtype.getD (W.s "rfc822"), policy.getD W.none]
  if (← W.test "isinstance(_, message.Message)" [msg]) = false then fail W "TypeError" (cs "Argument is not an instance of Message") else
  do_ W "_.attach(_)" [self, msg]
  do_ W "_.set_default_type(_)" [self, W.s "message/rfc822"]
/-- takes anything for a message -/
def msgAny : O × O × Option O × Option O → M U O Unit := fun (self, msg, subtype, policy) => do
  do_ W "MIMENonMultipart.__init__(_, _, _, policy=_)" [self, W.s "message", subtype.getD (W.s "rfc822"), policy.getD W.none]
  do_ W "message.Message.attach(_, _)" [self, msg]
  do_ W "_.set_default_type(_)" [self, W.s "message/rfc822"]
/-- does not make the payload a list, so an empty one is no multipart -/
def multiNoList (n : Nat) : MultiArgs O → M U O Unit := fun a => do
  do_ W "MIMEBase.__init__(_, _, _, policy=_, **_)" [a.self, W.s "multipart", a.subtype.getD (W.s "mixed"), a.policy.getD W.none, a.params]
  let subparts := a.subparts.getD W.none
  if (← W.truth subparts) = true then over W n subparts () fun _ p => do_ W "_.attach(_)" [a.self, p]
  let boundary := a.boundary.getD W.none
  if (← W.truth boundary) = true then do_ W "_.set_boundary(_)" [a.self, boundary]
/-- takes the subparts as the payload, so the list of the caller is that of the message -/
def multiShares (_ : Nat) : MultiArgs O → M U O Unit := fun a => do
  do_ W "MIMEBase.__init__(_, _, _, policy=_, **_)" [a.self, W.s "multipart", a.subtype.getD (W.s "mixed"), a.policy.getD W.none, a.params]
  let subparts := a.subparts.getD W.none
  if (← W.truth subparts) = true then W.setattr "_payload" a.self subparts else W.setattr "_payload" a.self (W.lst [])
  let boundary := a.boundary.getD W.none
  if (← W.truth boundary) = true then do_ W "_.set_boundary(_)" [a.self, boundary]
/-- always says `us-ascii` if no charset is given -/
def textAscii : O × O × Option O × Option O × Option O → M U O Unit := fun (self, text, subtype, charset, policy) =>
  let c := charset.getD W.none
  textInit W (self, text, subtype, some (if W.isNone c = true then W.s "us-ascii" else c), policy)
/-- always says `utf-8` if no charset is given -/
def textUtf8 : O × O × Option O × Option O × Option O → M U O Unit := fun (self, text, subtype, charset, policy) =>
  let c := charset.getD W.none
  textInit W (self, text, subtype, some (if W.isNone c = true then W.s "utf-8" else c), policy)

/-- gives the last rule that knows the data -/
def whatLast (n : Nat) : O → M U O O := fun data => do
  overE W n (← W.call "_rules" []) W.none (fun b f => do
    let res ← W.call "_(_)" [f, data]
    if (← W.truth res) = true then return .inl res else return .inl b) fun b => b
/-- gives the first result that is not None, an empty text too -/
def whatNone (n : Nat) : O → M U O O := fun data => do
  overE W n (← W.call "_rules" []) () (fun _ f => do
    let res ← W.call "_(_)" [f, data]
    if W.isNone res = false then return .inr res else return .inl ()) fun _ => W.none
/-- gives None, so the name of the rule is gone -/
def ruleNone : O → M U O O := fun f => do
  do_ W "_rules.append(_)" [f]
  return W.none
/-- puts the rule in front -/
def ruleFront : O → M U O O := fun f => do
  do_ W "_rules.insert(_, _)" [W.int 0, f]
  return f
/-- a rule that is true if the bytes are anywhere in the data -/
def has (t v : String) : O → M U O O := fun h => do
  if (← W.test "_ in _" [W.glob t, h]) = true then return W.s v else return W.none
/-- a rule that says the opposite -/
def startsNot (t v : String) : O → M U O O := fun h => do
  if (← asks W "_.startswith(_)" [h, W.glob t]) = true then return W.none else return W.s v
/-- knows every file of the kind FORM -/
def aiffForm : O → M U O O := starts W "b'FORM'" "x-aiff"
/-- looks at the length, bytes 4 to 8 -/
def aiffPlace : O → M U O O := fun h => do
  if (← asks W "_.startswith(_)" [h, W.glob "b'FORM'"]) = false then return W.none
  if (← W.test "_ in {b'AIFC', b'AIFF'}" [← W.call "_[_:_]" [h, W.int 4, W.int 8]]) = true then return W.s "x-aiff" else return W.none
/-- looks for `.snd` anywhere -/
def auHas : O → M U O O := has W "b'.snd'" "basic"
/-- gives the extension for the subtype -/
def auName : O → M U O O := starts W "b'.snd'" "x-au"
/-- knows every file of the kind RIFF, so webp too -/
def wavRiff : O → M U O O := starts W "b'RIFF'" "x-wav"
/-- does not look for `fmt ` -/
def wavShort : O → M U O O := fun h => do
  if (← asks W "_.startswith(_)" [h, W.glob "b'RIFF'"]) = false then return W.none
  if (← W.test "_ != _" [← W.call "_[_:_]" [h, W.int 8, W.int 12], W.glob "b'WAVE'"]) = true then return W.none
  return W.s "x-wav"
/-- does not know raw JPEG -/
def jpegMarked : O → M U O O := fun h => do
  if (← either W (← W.call "_[_:_]" [h, W.int 6, W.int 10]) "b'JFIF'" "b'Exif'") = true then return W.s "jpeg" else return W.none
/-- does not know Exif -/
def jpegJfif : O → M U O O := fun h => do
  if (← W.test "_ == _" [← W.call "_[_:_]" [h, W.int 6, W.int 10], W.glob "b'JFIF'"]) = true then return W.s "jpeg"
  if (← W.test "_ == _" [← W.call "_[:_]" [h, W.int 4], W.glob "b'\\xff\\xd8\\xff\\xdb'"]) = true then return W.s "jpeg"
  return W.none
/-- knows only the first four bytes -/
def pngShort : O → M U O O := starts W "b'\\x89PNG'" "png"
/-- looks for the bytes anywhere -/
def pngHas : O → M U O O := has W "b'\\x89PNG\\r\\n\\x1a\\n'" "png"
/-- knows only the later version -/
def gif89 : O → M U O O := fun h => do
  if (← W.test "_ == _" [← W.call "_[:_]" [h, W.int 6], W.glob "b'GIF89a'"]) = true then return W.s "gif" else return W.none
/-- reads three bytes, which are never one of the two -/
def gifThree : O → M U O O := fun h => do
  if (← either W (← W.call "_[:_]" [h, W.int 3]) "b'GIF87a'" "b'GIF89a'") = true then return W.s "gif" else return W.none
/-- knows only Intel byte order -/
def tiffIntel : O → M U O O := starts W "b'II'" "tiff"
/-- gives the extension with one f -/
def tiffName : O → M U O O := fun h => do
  if (← either W (← W.call "_[:_]" [h, W.int 2]) "b'MM'" "b'II'") = true then return W.s "tif" else return W.none
/-- has the two bytes the other way round -/
def rgbTurned : O → M U O O := starts W "b'\\xda\\x01'" "rgb"
/-- says the opposite -/
def rgbNot : O → M U O O := startsNot W "b'\\x01\\xda'" "rgb"
/-- does not look at the length, so a short one is an IndexError -/
def pnmShort (digits v : String) : O → M U O O := fun h => do
  if (← W.test "_ == _" [← idx W h (W.int 0), W.int 80]) = false then return W.none
  if (← W.test "_ in _" [← idx W h (W.int 1), W.glob digits]) = false then return W.none
  if (← W.test "_ in _" [← idx W h (W.int 2), W.glob "b' \\t\\n\\r'"]) = false then return W.none
  return W.s v
/-- does not look for the blank after the digit -/
def pnmBlank (digits v : String) : O → M U O O := fun h => do
  if (← W.num "len(_)" [h]) < 3 then return W.none
  if (← W.test "_ == _" [← idx W h (W.int 0), W.int 80]) = false then return W.none
  if (← W.test "_ in _" [← idx W h (W.int 1), W.glob digits]) = false then return W.none
  return W.s v
/-- does not look at the length, so data of two bytes is an IndexError -/
def pbmShort : O → M U O O := pnmShort W "b'14'" "pbm"
/-- takes the digits of the graymap -/
def pbmDigits : O → M U O O := portable W "b'25'" "pbm"
/-- does not look for the blank after the digit -/
def pgmBlank : O → M U O O := pnmBlank W "b'25'" "pgm"
/-- knows only the raw form -/
def pgmRaw : O → M U O O := portable W "b'5'" "pgm"
/-- does not look at the length, so data of two bytes is an IndexError -/
def ppmShort : O → M U O O := pnmShort W "b'36'" "ppm"
/-- does not look for the blank after the digit -/
def ppmBlank : O → M U O O := pnmBlank W "b'36'" "ppm"
/-- knows only two of the four bytes -/
def rastShort : O → M U O O := starts W "b'Y\\xa6'" "rast"
/-- looks for the bytes anywhere -/
def rastHas : O → M U O O := has W "b'Y\\xa6j\\x95'" "rast"
/-- does not ask for the blank -/
def xbmBlank : O → M U O O := starts W "b'#define'" "xbm"
/-- looks for the word anywhere -/
def xbmHas : O → M U O O := has W "b'#define '" "xbm"
/-- looks for the bytes anywhere -/
def bmpHas : O → M U O O := has W "b'BM'" "bmp"
/-- gives the older name -/
def bmpName : O → M U O O := starts W "b'BM'" "x-ms-bmp"
/-- knows every file of the kind RIFF, so wav too -/
def webpRiff : O → M U O O := starts W "b'RIFF'" "webp"
/-- does not look for RIFF -/
def webpOnly : O → M U O O := fun h => do
  if (← W.test "_ == _" [← W.call "_[_:_]" [h, W.int 8, W.int 12], W.glob "b'WEBP'"]) = true then return W.s "webp" else return W.none
/-- looks for the bytes anywhere -/
def exrHas : O → M U O O := has W "b'v/1\\x01'" "exr"
/-- gives a name with x- -/
def exrName : O → M U O O := starts W "b'v/1\\x01'" "x-exr"
end
end PyLean.CoreLibs.EmailRest
