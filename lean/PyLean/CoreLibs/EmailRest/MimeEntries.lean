import PyLean.Registry
import PyLean.CoreLibs.EmailRest.MimeWrong

/-! Registry entries of Lib/email/mime/base.py, Lib/email/mime/nonmultipart.py, Lib/email/mime/application.py, Lib/email/mime/audio.py, Lib/email/mime/image.py, Lib/email/mime/message.py, Lib/email/mime/multipart.py, Lib/email/mime/text.py -/

namespace PyLean.CoreLibs.EmailRest

open PyLean PyLean.Registry
open PyLean.TextLibs.Sh

def EmailMimeBaseRun : Prop := ∀ {U O : Type} (W : World U O),
  (Only (fun a s R => BaseInitIs W a s (Ret R) (Err R)) (baseInit W))
theorem emailMimeBaseRun_proven : EmailMimeBaseRun := fun {U O} W =>
  baseInit_only W
def EmailMimeNonmultipartRun : Prop := ∀ {U O : Type} (W : World U O),
  (Only (fun a s R => NonMultiAttachIs W a s (Ret R) (Err R)) (nonMultiAttach W))
theorem emailMimeNonmultipartRun_proven : EmailMimeNonmultipartRun := fun {U O} W =>
  nonMultiAttach_only W
def EmailMimeApplicationRun : Prop := ∀ {U O : Type} (W : World U O),
  (Only (fun a s R => ApplicationInitIs W a s (Ret R) (Err R)) (applicationInit W))
theorem emailMimeApplicationRun_proven : EmailMimeApplicationRun := fun {U O} W =>
  applicationInit_only W
def EmailMimeAudioRun : Prop := ∀ {U O : Type} (W : World U O),
  (Only (fun a s R => AudioInitIs W a s (Ret R) (Err R)) (audioInit W)) ∧
  (∀ n : Nat, Only (fun a s R => AudioWhatIs W n a s (Ret R) (Err R)) (audioWhat W n)) ∧
  (Only (fun a s R => AudioRuleIs W a s (Ret R) (Err R)) (audioRule W)) ∧
  (Only (fun a s R => AiffIs W a s (Ret R) (Err R)) (aiff W)) ∧
  (Only (fun a s R => AuIs W a s (Ret R) (Err R)) (au W)) ∧
  (Only (fun a s R => WavIs W a s (Ret R) (Err R)) (wav W))
theorem emailMimeAudioRun_proven : EmailMimeAudioRun := fun {U O} W =>
  ⟨audioInit_only W, audioWhat_only W, audioRule_only W, aiff_only W, au_only W, wav_only W⟩
def EmailMimeImageRun : Prop := ∀ {U O : Type} (W : World U O),
  (Only (fun a s R => ImageInitIs W a s (Ret R) (Err R)) (imageInit W)) ∧
  (∀ n : Nat, Only (fun a s R => ImageWhatIs W n a s (Ret R) (Err R)) (imageWhat W n)) ∧
  (Only (fun a s R => ImageRuleIs W a s (Ret R) (Err R)) (imageRule W)) ∧
  (Only (fun a s R => JpegIs W a s (Ret R) (Err R)) (jpeg W)) ∧
  (Only (fun a s R => PngIs W a s (Ret R) (Err R)) (png W)) ∧
  (Only (fun a s R => GifIs W a s (Ret R) (Err R)) (gif W)) ∧
  (Only (fun a s R => TiffIs W a s (Ret R) (Err R)) (tiff W)) ∧
  (Only (fun a s R => RgbIs W a s (Ret R) (Err R)) (rgb W)) ∧
  (Only (fun a s R => PbmIs W a s (Ret R) (Err R)) (pbm W)) ∧
  (Only (fun a s R => PgmIs W a s (Ret R) (Err R)) (pgm W)) ∧
  (Only (fun a s R => PpmIs W a s (Ret R) (Err R)) (ppm W)) ∧
  (Only (fun a s R => RastIs W a s (Ret R) (Err R)) (rast W)) ∧
  (Only (fun a s R => XbmIs W a s (Ret R) (Err R)) (xbm W)) ∧
  (Only (fun a s R => BmpIs W a s (Ret R) (Err R)) (bmp W)) ∧
  (Only (fun a s R => WebpIs W a s (Ret R) (Err R)) (webp W)) ∧
  (Only (fun a s R => ExrIs W a s (Ret R) (Err R)) (exr W))
theorem emailMimeImageRun_proven : EmailMimeImageRun := fun {U O} W =>
  ⟨imageInit_only W, imageWhat_only W, imageRule_only W, jpeg_only W, png_only W, gif_only W, tiff_only W, rgb_only W, pbm_only W, pgm_only W, ppm_only W, rast_only W, xbm_only W, bmp_only W, webp_only W, exr_only W⟩
def EmailMimeMessageRun : Prop := ∀ {U O : Type} (W : World U O),
  (Only (fun a s R => MessageInitIs W a s (Ret R) (Err R)) (messageInit W))
theorem emailMimeMessageRun_proven : EmailMimeMessageRun := fun {U O} W =>
  messageInit_only W
def EmailMimeMultipartRun : Prop := ∀ {U O : Type} (W : World U O),
  (∀ n : Nat, Only (fun a s R => MultipartInitIs W n a s (Ret R) (Err R)) (multipartInit W n))
theorem emailMimeMultipartRun_proven : EmailMimeMultipartRun := fun {U O} W =>
  multipartInit_only W
def EmailMimeTextRun : Prop := ∀ {U O : Type} (W : World U O),
  (Only (fun a s R => TextInitIs W a s (Ret R) (Err R)) (textInit W))
theorem emailMimeTextRun_proven : EmailMimeTextRun := fun {U O} W =>
  textInit_only W

def mimeEntries : List Entry := [
  { id := "email-mime-base", pyFile := "Lib/email/mime/base.py", pyFns := ["MIMEBase.__init__"]
    statement := "For every outside, all arguments and every number of passes: each function returns or raises exactly what is said here, with these calls, attribute reads and changes in this order and no others; an exception of any step goes on at once unless a text says otherwise. MIMEBase.__init__: The `__init__` of Message with the policy, which is compat32 of `email.policy` if it is None or left out; then `add_header('Content-Type', '<maintype>/<subtype>', **_params)` and the header `MIME-Version` with `1.0`. The parameters are passed on as they are."
    source := "Lib/email/mime/base.py:17-29", status := .proven, prop := ``EmailMimeBaseRun, thm := some ``emailMimeBaseRun_proven
    notes := "The steps are those of the source text, each one a call, an attribute, an operator or the truth of an object of the outside, which can give anything, raise anything and change everything. What a called function of the package does is not said here, only that it is called and with what. Difftest: corelibs_email_small.py runs the source of the real module with such an outside. Wrong functions, at least three for each that is not constant, are refuted in MimeWrong.lean." },
  { id := "email-mime-nonmultipart", pyFile := "Lib/email/mime/nonmultipart.py", pyFns := ["MIMENonMultipart.attach"]
    statement := "For every outside, all arguments and every number of passes: each function returns or raises exactly what is said here, with these calls, attribute reads and changes in this order and no others; an exception of any step goes on at once unless a text says otherwise. MIMENonMultipart.attach: A MultipartConversionError `Cannot attach additional subparts to non-multipart/*`, for all arguments; they are not looked at and nothing changes. The body is constant."
    source := "Lib/email/mime/nonmultipart.py:16-21", status := .proven, prop := ``EmailMimeNonmultipartRun, thm := some ``emailMimeNonmultipartRun_proven
    notes := "The steps are those of the source text, each one a call, an attribute, an operator or the truth of an object of the outside, which can give anything, raise anything and change everything. What a called function of the package does is not said here, only that it is called and with what. Difftest: corelibs_email_small.py runs the source of the real module with such an outside. Wrong functions, at least three for each that is not constant, are refuted in MimeWrong.lean." },
  { id := "email-mime-application", pyFile := "Lib/email/mime/application.py", pyFns := ["MIMEApplication.__init__"]
    statement := "For every outside, all arguments and every number of passes: each function returns or raises exactly what is said here, with these calls, attribute reads and changes in this order and no others; an exception of any step goes on at once unless a text says otherwise. MIMEApplication.__init__: A subtype that is given as None is a TypeError `Invalid application MIME subtype`, before anything is called; one that is left out is `octet-stream`. Then the `__init__` of MIMENonMultipart with `application`, the subtype, the policy (None if left out) and the parameters as they are; `set_payload` of the data as it is; and the encoder, which is `encode_base64` if left out, is called with the message."
    source := "Lib/email/mime/application.py:16-37", status := .proven, prop := ``EmailMimeApplicationRun, thm := some ``emailMimeApplicationRun_proven
    notes := "The steps are those of the source text, each one a call, an attribute, an operator or the truth of an object of the outside, which can give anything, raise anything and change everything. What a called function of the package does is not said here, only that it is called and with what. Difftest: corelibs_email_small.py runs the source of the real module with such an outside. Wrong functions, at least three for each that is not constant, are refuted in MimeWrong.lean." },
  { id := "email-mime-audio", pyFile := "Lib/email/mime/audio.py", pyFns := ["MIMEAudio.__init__", "_what", "rule", "_aiff", "_au", "_wav"]
    statement := "For every outside, all arguments and every number of passes: each function returns or raises exactly what is said here, with these calls, attribute reads and changes in this order and no others; an exception of any step goes on at once unless a text says otherwise. MIMEAudio.__init__: If the subtype is None or left out, `_what` is asked for the data; if that is None too, it is a TypeError `Could not find audio MIME subtype`, and nothing else has been called. Then the `__init__` of MIMENonMultipart with `audio`, the subtype, the policy (None if left out) and the parameters as they are; `set_payload` of the data as it is; and the encoder, which is `encode_base64` if left out, is called with the message. _what: The rules of the list `_rules`, as it is then, are called one after the other with the data. The value is the first result that is true, and no rule after it is called; None if there is none. rule: The function is put at the end of `_rules`, and is the value. _aiff: `x-aiff` if the data starts with `FORM` and the bytes 8 to 12 are `AIFC` or `AIFF`, else None; if it does not start so, no more is read. _au: `basic` if the data starts with `.snd`, else None. _wav: `x-wav` if the data starts with `RIFF`, the bytes 8 to 12 are `WAVE` and the bytes 12 to 16 are `fmt `, else None; the first of these that fails ends it."
    source := "Lib/email/mime/audio.py:16-45, 55-65, 68-70, 74-80, 84-88, 92-97", status := .proven, prop := ``EmailMimeAudioRun, thm := some ``emailMimeAudioRun_proven
    notes := "The steps are those of the source text, each one a call, an attribute, an operator or the truth of an object of the outside, which can give anything, raise anything and change everything. What a called function of the package does is not said here, only that it is called and with what. Difftest: corelibs_email_small.py runs the source of the real module with such an outside. Wrong functions, at least three for each that is not constant, are refuted in MimeWrong.lean." },
  { id := "email-mime-image", pyFile := "Lib/email/mime/image.py", pyFns := ["MIMEImage.__init__", "_what", "rule", "_jpeg", "_png", "_gif", "_tiff", "_rgb", "_pbm", "_pgm", "_ppm", "_rast", "_xbm", "_bmp", "_webp", "_exr"]
    statement := "For every outside, all arguments and every number of passes: each function returns or raises exactly what is said here, with these calls, attribute reads and changes in this order and no others; an exception of any step goes on at once unless a text says otherwise. MIMEImage.__init__: If the subtype is None or left out, `_what` is asked for the data; if that is None too, it is a TypeError `Could not guess image MIME subtype`, and nothing else has been called. Then the `__init__` of MIMENonMultipart with `image`, the subtype, the policy (None if left out) and the parameters as they are; `set_payload` of the data as it is; and the encoder, which is `encode_base64` if left out, is called with the message. _what: The rules of the list `_rules`, as it is then, are called one after the other with the data. The value is the first result that is true, and no rule after it is called; None if there is none. rule: The function is put at the end of `_rules`, and is the value. _jpeg: `jpeg` if the bytes 6 to 10 are `JFIF` or `Exif`, or else the first four are `ff d8 ff db`; else None. _png: `png` if the data starts with the eight bytes `89 P N G 0d 0a 1a 0a`, else None. _gif: `gif` if the first six bytes are `GIF87a` or `GIF89a`, else None. _tiff: `tiff` if the first two bytes are `MM` or `II`, else None. _rgb: `rgb` if the data starts with the bytes `01 da`, else None. _pbm: `pbm` if there are three bytes or more, the first is `P`, the second `1` or `4`, and the third a blank, a tab, a newline or a carriage return; else None. The first of these that fails ends it. _pgm: `pgm` if there are three bytes or more, the first is `P`, the second `2` or `5`, and the third a blank, a tab, a newline or a carriage return; else None. The first of these that fails ends it. _ppm: `ppm` if there are three bytes or more, the first is `P`, the second `3` or `6`, and the third a blank, a tab, a newline or a carriage return; else None. The first of these that fails ends it. _rast: `rast` if the data starts with the bytes `59 a6 6a 95`, else None. _xbm: `xbm` if the data starts with `#define ` with the blank, else None. _bmp: `bmp` if the data starts with `BM`, else None. _webp: `webp` if the data starts with `RIFF` and the bytes 8 to 12 are `WEBP`, else None. _exr: `exr` if the data starts with the bytes `76 2f 31 01`, else None."
    source := "Lib/email/mime/image.py:16-43, 50-55, 58-60, 64-69, 73-75, 79-82, 86-89, 93-96, 100-104, 108-112, 116-120, 124-127, 131-134, 138-140, 144-146, 150-152", status := .proven, prop := ``EmailMimeImageRun, thm := some ``emailMimeImageRun_proven
    notes := "The steps are those of the source text, each one a call, an attribute, an operator or the truth of an object of the outside, which can give anything, raise anything and change everything. What a called function of the package does is not said here, only that it is called and with what. Difftest: corelibs_email_small.py runs the source of the real module with such an outside. Wrong functions, at least three for each that is not constant, are refuted in MimeWrong.lean." },
  { id := "email-mime-message", pyFile := "Lib/email/mime/message.py", pyFns := ["MIMEMessage.__init__"]
    statement := "For every outside, all arguments and every number of passes: each function returns or raises exactly what is said here, with these calls, attribute reads and changes in this order and no others; an exception of any step goes on at once unless a text says otherwise. MIMEMessage.__init__: The `__init__` of MIMENonMultipart with `message`, the subtype, `rfc822` if left out, and the policy, None if left out. Only then: if the argument is no Message, a TypeError `Argument is not an instance of Message`. Else `attach` of Message, not that of the object, puts it in, and the default type becomes `message/rfc822`."
    source := "Lib/email/mime/message.py:16-33", status := .proven, prop := ``EmailMimeMessageRun, thm := some ``emailMimeMessageRun_proven
    notes := "The steps are those of the source text, each one a call, an attribute, an operator or the truth of an object of the outside, which can give anything, raise anything and change everything. What a called function of the package does is not said here, only that it is called and with what. Difftest: corelibs_email_small.py runs the source of the real module with such an outside. Wrong functions, at least three for each that is not constant, are refuted in MimeWrong.lean." },
  { id := "email-mime-multipart", pyFile := "Lib/email/mime/multipart.py", pyFns := ["MIMEMultipart.__init__"]
    statement := "For every outside, all arguments and every number of passes: each function returns or raises exactly what is said here, with these calls, attribute reads and changes in this order and no others; an exception of any step goes on at once unless a text says otherwise. MIMEMultipart.__init__: The `__init__` of MIMEBase with `multipart`, the subtype, `mixed` if left out, the policy, None if left out, and the parameters as they are. `_payload` is a new empty list. If the subparts are true, each of them is given to `attach` of the object, one after the other. Then, if the boundary is true, `set_boundary` gets it."
    source := "Lib/email/mime/multipart.py:15-47", status := .proven, prop := ``EmailMimeMultipartRun, thm := some ``emailMimeMultipartRun_proven
    notes := "The steps are those of the source text, each one a call, an attribute, an operator or the truth of an object of the outside, which can give anything, raise anything and change everything. What a called function of the package does is not said here, only that it is called and with what. Difftest: corelibs_email_small.py runs the source of the real module with such an outside. Wrong functions, at least three for each that is not constant, are refuted in MimeWrong.lean." },
  { id := "email-mime-text", pyFile := "Lib/email/mime/text.py", pyFns := ["MIMEText.__init__"]
    statement := "For every outside, all arguments and every number of passes: each function returns or raises exactly what is said here, with these calls, attribute reads and changes in this order and no others; an exception of any step goes on at once unless a text says otherwise. MIMEText.__init__: A charset that is None or left out is `us-ascii` if `encode('us-ascii')` of the text works, and `utf-8` if that raises a UnicodeEncodeError; any other exception goes on. Then the `__init__` of MIMENonMultipart with `text`, the subtype, `plain` if left out, the policy, None if left out, and `charset`, the text of the charset; and `set_payload` of the text with the charset itself."
    source := "Lib/email/mime/text.py:15-40", status := .proven, prop := ``EmailMimeTextRun, thm := some ``emailMimeTextRun_proven
    notes := "The steps are those of the source text, each one a call, an attribute, an operator or the truth of an object of the outside, which can give anything, raise anything and change everything. What a called function of the package does is not said here, only that it is called and with what. Difftest: corelibs_email_small.py runs the source of the real module with such an outside. Wrong functions, at least three for each that is not constant, are refuted in MimeWrong.lean." }
]
end PyLean.CoreLibs.EmailRest
