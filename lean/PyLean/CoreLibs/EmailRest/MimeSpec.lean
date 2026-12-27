import PyLean.CoreLibs.EmailRest.Mime

/-! What the functions of Lib/email/mime/*.py do: every step in its order, and the outcome. Each statement holds for only one function. -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.EmailRest

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Op (over over_is Over fmt join)
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.Cli (raise Tries tries_congr cs)

section
variable {U O : Type} (W : World U O)

/-- The `__init__` of Message with the policy, which is compat32 of `email.policy` if it is None or left out; then `add_header('Content-Type', '<maintype>/<subtype>', **_params)` and the header `MIME-Version` with `1.0`. The parameters are passed on as they are. -/
def BaseInitIs (a : O × O × O × Option O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let p := a.2.2.2.1.getD W.none; let p := if W.isNone p = true then W.glob "email.policy.compat32" else p
  then! W.call "message.Message.__init__(_, policy=_)" [a.1, p]; after t := W.call "_ % _" [W.s "%s/%s", W.tup [a.2.1, a.2.2.1]]; then! W.call "_.add_header(_, _, **_)" [a.1, W.s "Content-Type", t, a.2.2.2.2]; then! W.call "_[_] = _" [a.1, W.s "MIME-Version", W.s "1.0"]; gives ()
theorem baseInit_only : Only (fun a s R => BaseInitIs W a s (Ret R) (Err R)) (baseInit W) := by same_e baseInit BaseInitIs []
/-- A MultipartConversionError `Cannot attach additional subparts to non-multipart/*`, for all arguments; they are not looked at and nothing changes. The body is constant. -/
def NonMultiAttachIs (_ : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  raises "errors.MultipartConversionError" (cs "Cannot attach additional subparts to non-multipart/*")
theorem nonMultiAttach_only : Only (fun a s R => NonMultiAttachIs W a s (Ret R) (Err R)) (nonMultiAttach W) := by same_e nonMultiAttach NonMultiAttachIs []
/-- A subtype that is given as None is a TypeError `Invalid application MIME subtype`, before anything is called; one that is left out is `octet-stream`. Then the `__init__` of MIMENonMultipart with `application`, the subtype, the policy (None if left out) and the parameters as they are; `set_payload` of the data as it is; and the encoder, which is `encode_base64` if left out, is called with the message. -/
def ApplicationInitIs (a : DataArgs O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let sub := a.subtype.getD (W.s "octet-stream")
  if W.isNone sub = true then raises "TypeError" (cs "Invalid application MIME subtype") else then! W.call "MIMENonMultipart.__init__(_, _, _, policy=_, **_)" [a.self, W.s "application", sub, a.policy.getD W.none, a.params]; then! W.call "_.set_payload(_)" [a.self, a.data]; then! W.call "_(_)" [a.encoder.getD (W.glob "encoders.encode_base64"), a.self]; gives ()
theorem applicationInit_only : Only (fun a s R => ApplicationInitIs W a s (Ret R) (Err R)) (applicationInit W) := by same_e applicationInit ApplicationInitIs [dataInit]
/-- If the subtype is None or left out, `_what` is asked for the data; if that is None too, it is a TypeError `Could not find audio MIME subtype`, and nothing else has been called. Then the `__init__` of MIMENonMultipart with `audio`, the subtype, the policy (None if left out) and the parameters as they are; `set_payload` of the data as it is; and the encoder, which is `encode_base64` if left out, is called with the message. -/
def AudioInitIs (a : DataArgs O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let sub := a.subtype.getD W.none
  let go (sub : O) (s : U) : Prop := if W.isNone sub = true then raises "TypeError" (cs "Could not find audio MIME subtype") else then! W.call "MIMENonMultipart.__init__(_, _, _, policy=_, **_)" [a.self, W.s "audio", sub, a.policy.getD W.none, a.params]; then! W.call "_.set_payload(_)" [a.self, a.data]; then! W.call "_(_)" [a.encoder.getD (W.glob "encoders.encode_base64"), a.self]; gives ()
  if W.isNone sub = true then after t := W.call "_what(_)" [a.data]; go t s else go sub s
theorem audioInit_only : Only (fun a s R => AudioInitIs W a s (Ret R) (Err R)) (audioInit W) := by same_e audioInit AudioInitIs [guessInit, dataInit]
/-- If the subtype is None or left out, `_what` is asked for the data; if that is None too, it is a TypeError `Could not guess image MIME subtype`, and nothing else has been called. Then the `__init__` of MIMENonMultipart with `image`, the subtype, the policy (None if left out) and the parameters as they are; `set_payload` of the data as it is; and the encoder, which is `encode_base64` if left out, is called with the message. -/
def ImageInitIs (a : DataArgs O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let sub := a.subtype.getD W.none
  let go (sub : O) (s : U) : Prop := if W.isNone sub = true then raises "TypeError" (cs "Could not guess image MIME subtype") else then! W.call "MIMENonMultipart.__init__(_, _, _, policy=_, **_)" [a.self, W.s "image", sub, a.policy.getD W.none, a.params]; then! W.call "_.set_payload(_)" [a.self, a.data]; then! W.call "_(_)" [a.encoder.getD (W.glob "encoders.encode_base64"), a.self]; gives ()
  if W.isNone sub = true then after t := W.call "_what(_)" [a.data]; go t s else go sub s
theorem imageInit_only : Only (fun a s R => ImageInitIs W a s (Ret R) (Err R)) (imageInit W) := by same_e imageInit ImageInitIs [guessInit, dataInit]
/-- The `__init__` of MIMENonMultipart with `message`, the subtype, `rfc822` if left out, and the policy, None if left out. Only then: if the argument is no Message, a TypeError `Argument is not an instance of Message`. Else `attach` of Message, not that of the object, puts it in, and the default type becomes `message/rfc822`. -/
def MessageInitIs (a : O × O × Option O × Option O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  then! W.call "MIMENonMultipart.__init__(_, _, _, policy=_)" [a.1, W.s "message", a.2.2.1.getD (W.s "rfc822"), a.2.2.2.getD W.none]; after b := W.test "isinstance(_, message.Message)" [a.2.1];
  if b = false then raises "TypeError" (cs "Argument is not an instance of Message") else then! W.call "message.Message.attach(_, _)" [a.1, a.2.1]; then! W.call "_.set_default_type(_)" [a.1, W.s "message/rfc822"]; gives ()
theorem messageInit_only : Only (fun a s R => MessageInitIs W a s (Ret R) (Err R)) (messageInit W) := by same_e messageInit MessageInitIs []
/-- The `__init__` of MIMEBase with `multipart`, the subtype, `mixed` if left out, the policy, None if left out, and the parameters as they are. `_payload` is a new empty list. If the subparts are true, each of them is given to `attach` of the object, one after the other. Then, if the boundary is true, `set_boundary` gets it. -/
def MultipartInitIs (n : Nat) (a : MultiArgs O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let subs := a.subparts.getD W.none; let bound := a.boundary.getD W.none
  let last (s : U) : Prop := after b := W.truth bound; if b = true then then! W.call "_.set_boundary(_)" [a.self, bound]; gives () else gives ()
  then! W.call "MIMEBase.__init__(_, _, _, policy=_, **_)" [a.self, W.s "multipart", a.subtype.getD (W.s "mixed"), a.policy.getD W.none, a.params]; put "_payload" a.self (W.lst []);
  after b := W.truth subs; if b = true then Over W h n subs () (fun _ p s k => then! W.call "_.attach(_)" [a.self, p]; gives ()) s fun _ s => last s else last s
theorem multipartInit_only (n : Nat) : Only (fun a s R => MultipartInitIs W n a s (Ret R) (Err R)) (multipartInit W n) := by same_e multipartInit MultipartInitIs []
/-- A charset that is None or left out is `us-ascii` if `encode('us-ascii')` of the text works, and `utf-8` if that raises a UnicodeEncodeError; any other exception goes on. Then the `__init__` of MIMENonMultipart with `text`, the subtype, `plain` if left out, the policy, None if left out, and `charset`, the text of the charset; and `set_payload` of the text with the charset itself. -/
def TextInitIs (a : O × O × Option O × Option O × Option O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let go (c : O) (s : U) : Prop := after t := W.text c; then! W.call "MIMENonMultipart.__init__(_, _, _, policy=_, charset=_)" [a.1, W.s "text", a.2.2.1.getD (W.s "plain"), a.2.2.2.2.getD W.none, W.str t]; then! W.call "_.set_payload(_, _)" [a.1, a.2.1, c]; gives ()
  let c := a.2.2.2.1.getD W.none
  if W.isNone c = false then go c s else after u := W.call "_.encode(_)" [a.2.1, W.s "us-ascii"] except "UnicodeEncodeError" as e => go (W.s "utf-8") s; go (W.s "us-ascii") s
theorem textInit_only : Only (fun a s R => TextInitIs W a s (Ret R) (Err R)) (textInit W) := by same_e textInit TextInitIs []
/-- The rules of the list `_rules`, as it is then, are called one after the other with the data. The value is the first result that is true, and no rule after it is called; None if there is none. -/
def AudioWhatIs (n : Nat) (data : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after r := W.call "_rules" []; OverE W h n r () (fun _ f s k => after v := W.call "_(_)" [f, data]; after b := W.truth v; if b = true then gives (.inr v) else gives (.inl ())) (fun _ => W.none) s k
theorem audioWhat_only (n : Nat) : Only (fun a s R => AudioWhatIs W n a s (Ret R) (Err R)) (audioWhat W n) := by same_e audioWhat AudioWhatIs []
/-- The rules of the list `_rules`, as it is then, are called one after the other with the data. The value is the first result that is true, and no rule after it is called; None if there is none. -/
def ImageWhatIs (n : Nat) (data : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after r := W.call "_rules" []; OverE W h n r () (fun _ f s k => after v := W.call "_(_)" [f, data]; after b := W.truth v; if b = true then gives (.inr v) else gives (.inl ())) (fun _ => W.none) s k
theorem imageWhat_only (n : Nat) : Only (fun a s R => ImageWhatIs W n a s (Ret R) (Err R)) (imageWhat W n) := by same_e imageWhat ImageWhatIs [audioWhat]
/-- The function is put at the end of `_rules`, and is the value. -/
def AudioRuleIs (f : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  then! W.call "_rules.append(_)" [f]; gives f
theorem audioRule_only : Only (fun a s R => AudioRuleIs W a s (Ret R) (Err R)) (audioRule W) := by same_e audioRule AudioRuleIs []
/-- The function is put at the end of `_rules`, and is the value. -/
def ImageRuleIs (f : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  then! W.call "_rules.append(_)" [f]; gives f
theorem imageRule_only : Only (fun a s R => ImageRuleIs W a s (Ret R) (Err R)) (imageRule W) := by same_e imageRule ImageRuleIs [audioRule]
/-- `x-aiff` if the data starts with `FORM` and the bytes 8 to 12 are `AIFC` or `AIFF`, else None; if it does not start so, no more is read. -/
def AiffIs (d : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  ask b := "_.startswith(_)" [d, W.glob "b'FORM'"]; if b = false then gives W.none else after x := W.call "_[_:_]" [d, W.int 8, W.int 12]; after b := W.test "_ in {b'AIFC', b'AIFF'}" [x]; if b = true then gives (W.s "x-aiff") else gives W.none
theorem aiff_only : Only (fun a s R => AiffIs W a s (Ret R) (Err R)) (aiff W) := by same_e aiff AiffIs []
/-- `basic` if the data starts with `.snd`, else None -/
def AuIs (d : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  ask b := "_.startswith(_)" [d, W.glob "b'.snd'"]; if b = true then gives (W.s "basic") else gives W.none
theorem au_only : Only (fun a s R => AuIs W a s (Ret R) (Err R)) (au W) := by same_e au AuIs [starts]
/-- `x-wav` if the data starts with `RIFF`, the bytes 8 to 12 are `WAVE` and the bytes 12 to 16 are `fmt `, else None; the first of these that fails ends it. -/
def WavIs (d : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  ask b := "_.startswith(_)" [d, W.glob "b'RIFF'"]; if b = false then gives W.none else after x := W.call "_[_:_]" [d, W.int 8, W.int 12]; after b := W.test "_ != _" [x, W.glob "b'WAVE'"]; if b = true then gives W.none else after x := W.call "_[_:_]" [d, W.int 12, W.int 16]; after b := W.test "_ != _" [x, W.glob "b'fmt '"]; if b = true then gives W.none else gives (W.s "x-wav")
theorem wav_only : Only (fun a s R => WavIs W a s (Ret R) (Err R)) (wav W) := by same_e wav WavIs []
/-- `jpeg` if the bytes 6 to 10 are `JFIF` or `Exif`, or else the first four are `ff d8 ff db`; else None. -/
def JpegIs (d : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let raw (s : U) : Prop := after x := W.call "_[:_]" [d, W.int 4]; after b := W.test "_ == _" [x, W.glob "b'\\xff\\xd8\\xff\\xdb'"]; if b = true then gives (W.s "jpeg") else gives W.none
  after x := W.call "_[_:_]" [d, W.int 6, W.int 10]; after b := W.test "_ == _" [x, W.glob "b'JFIF'"]; if b = true then gives (W.s "jpeg") else after b := W.test "_ == _" [x, W.glob "b'Exif'"]; if b = true then gives (W.s "jpeg") else raw s
theorem jpeg_only : Only (fun a s R => JpegIs W a s (Ret R) (Err R)) (jpeg W) := by same_e jpeg JpegIs [either]
/-- `png` if the data starts with the eight bytes `89 P N G 0d 0a 1a 0a`, else None -/
def PngIs (d : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  ask b := "_.startswith(_)" [d, W.glob "b'\\x89PNG\\r\\n\\x1a\\n'"]; if b = true then gives (W.s "png") else gives W.none
theorem png_only : Only (fun a s R => PngIs W a s (Ret R) (Err R)) (png W) := by same_e png PngIs [starts]
/-- `gif` if the first six bytes are `GIF87a` or `GIF89a`, else None -/
def GifIs (d : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after x := W.call "_[:_]" [d, W.int 6]; after b := W.test "_ == _" [x, W.glob "b'GIF87a'"]; if b = true then gives (W.s "gif") else after b := W.test "_ == _" [x, W.glob "b'GIF89a'"]; if b = true then gives (W.s "gif") else gives W.none
theorem gif_only : Only (fun a s R => GifIs W a s (Ret R) (Err R)) (gif W) := by same_e gif GifIs [either]
/-- `tiff` if the first two bytes are `MM` or `II`, else None -/
def TiffIs (d : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after x := W.call "_[:_]" [d, W.int 2]; after b := W.test "_ == _" [x, W.glob "b'MM'"]; if b = true then gives (W.s "tiff") else after b := W.test "_ == _" [x, W.glob "b'II'"]; if b = true then gives (W.s "tiff") else gives W.none
theorem tiff_only : Only (fun a s R => TiffIs W a s (Ret R) (Err R)) (tiff W) := by same_e tiff TiffIs [either]
/-- `rgb` if the data starts with the bytes `01 da`, else None -/
def RgbIs (d : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  ask b := "_.startswith(_)" [d, W.glob "b'\\x01\\xda'"]; if b = true then gives (W.s "rgb") else gives W.none
theorem rgb_only : Only (fun a s R => RgbIs W a s (Ret R) (Err R)) (rgb W) := by same_e rgb RgbIs [starts]
/-- `pbm` if there are three bytes or more, the first is `P`, the second `1` or `4`, and the third a blank, a tab, a newline or a carriage return; else None. The first of these that fails ends it. -/
def PbmIs (d : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after n := W.num "len(_)" [d]; if n < 3 then gives W.none else after x := W.call "_[_]" [d, W.int 0]; after b := W.test "_ == _" [x, W.int 80]; if b = false then gives W.none else after x := W.call "_[_]" [d, W.int 1]; after b := W.test "_ in _" [x, W.glob "b'14'"]; if b = false then gives W.none else after x := W.call "_[_]" [d, W.int 2]; after b := W.test "_ in _" [x, W.glob "b' \\t\\n\\r'"]; if b = false then gives W.none else gives (W.s "pbm")
theorem pbm_only : Only (fun a s R => PbmIs W a s (Ret R) (Err R)) (pbm W) := by same_e pbm PbmIs [portable]
/-- `pgm` if there are three bytes or more, the first is `P`, the second `2` or `5`, and the third a blank, a tab, a newline or a carriage return; else None. The first of these that fails ends it. -/
def PgmIs (d : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after n := W.num "len(_)" [d]; if n < 3 then gives W.none else after x := W.call "_[_]" [d, W.int 0]; after b := W.test "_ == _" [x, W.int 80]; if b = false then gives W.none else after x := W.call "_[_]" [d, W.int 1]; after b := W.test "_ in _" [x, W.glob "b'25'"]; if b = false then gives W.none else after x := W.call "_[_]" [d, W.int 2]; after b := W.test "_ in _" [x, W.glob "b' \\t\\n\\r'"]; if b = false then gives W.none else gives (W.s "pgm")
theorem pgm_only : Only (fun a s R => PgmIs W a s (Ret R) (Err R)) (pgm W) := by same_e pgm PgmIs [portable]
/-- `ppm` if there are three bytes or more, the first is `P`, the second `3` or `6`, and the third a blank, a tab, a newline or a carriage return; else None. The first of these that fails ends it. -/
def PpmIs (d : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after n := W.num "len(_)" [d]; if n < 3 then gives W.none else after x := W.call "_[_]" [d, W.int 0]; after b := W.test "_ == _" [x, W.int 80]; if b = false then gives W.none else after x := W.call "_[_]" [d, W.int 1]; after b := W.test "_ in _" [x, W.glob "b'36'"]; if b = false then gives W.none else after x := W.call "_[_]" [d, W.int 2]; after b := W.test "_ in _" [x, W.glob "b' \\t\\n\\r'"]; if b = false then gives W.none else gives (W.s "ppm")
theorem ppm_only : Only (fun a s R => PpmIs W a s (Ret R) (Err R)) (ppm W) := by same_e ppm PpmIs [portable]
/-- `rast` if the data starts with the bytes `59 a6 6a 95`, else None -/
def RastIs (d : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  ask b := "_.startswith(_)" [d, W.glob "b'Y\\xa6j\\x95'"]; if b = true then gives (W.s "rast") else gives W.none
theorem rast_only : Only (fun a s R => RastIs W a s (Ret R) (Err R)) (rast W) := by same_e rast RastIs [starts]
/-- `xbm` if the data starts with `#define ` with the blank, else None -/
def XbmIs (d : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  ask b := "_.startswith(_)" [d, W.glob "b'#define '"]; if b = true then gives (W.s "xbm") else gives W.none
theorem xbm_only : Only (fun a s R => XbmIs W a s (Ret R) (Err R)) (xbm W) := by same_e xbm XbmIs [starts]
/-- `bmp` if the data starts with `BM`, else None -/
def BmpIs (d : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  ask b := "_.startswith(_)" [d, W.glob "b'BM'"]; if b = true then gives (W.s "bmp") else gives W.none
theorem bmp_only : Only (fun a s R => BmpIs W a s (Ret R) (Err R)) (bmp W) := by same_e bmp BmpIs [starts]
/-- `webp` if the data starts with `RIFF` and the bytes 8 to 12 are `WEBP`, else None -/
def WebpIs (d : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  ask b := "_.startswith(_)" [d, W.glob "b'RIFF'"]; if b = false then gives W.none else after x := W.call "_[_:_]" [d, W.int 8, W.int 12]; after b := W.test "_ == _" [x, W.glob "b'WEBP'"]; if b = true then gives (W.s "webp") else gives W.none
theorem webp_only : Only (fun a s R => WebpIs W a s (Ret R) (Err R)) (webp W) := by same_e webp WebpIs []
/-- `exr` if the data starts with the bytes `76 2f 31 01`, else None -/
def ExrIs (d : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  ask b := "_.startswith(_)" [d, W.glob "b'v/1\\x01'"]; if b = true then gives (W.s "exr") else gives W.none
theorem exr_only : Only (fun a s R => ExrIs W a s (Ret R) (Err R)) (exr W) := by same_e exr ExrIs [starts]
end
end PyLean.CoreLibs.EmailRest
