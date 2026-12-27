import PyLean.TextLibs.Sh.Mutant
import PyLean.CoreLibs.EmailRest.RTape
import PyLean.CoreLibs.EmailRest.MimeWrongDefs
import PyLean.CoreLibs.EmailRest.MimeSpec

/-! Wrong functions: none of them fulfils the statement of the function that it is named after. -/

namespace PyLean.CoreLibs.EmailRest
open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod
open PyLean.TextLibs.Op (none_)

/-- A `MIMEBase.__init__` that loses the parameters -/
theorem MIMEBase___init___wrong1 : Refuted (baseInit_only rW) (baseNoParams rW) :=
  bad (baseInit_only rW), (ob 4, ob 0, ob 2, none, lstV []), { tape := [] }
/-- A `MIMEBase.__init__` that passes None on as the policy -/
theorem MIMEBase___init___wrong2 : Refuted (baseInit_only rW) (baseNonePolicy rW) :=
  bad (baseInit_only rW), (ob 4, ob 0, ob 2, none, lstV []), { tape := [] }
/-- A `MIMEBase.__init__` that does not have the step `message.Message.__init__(_, policy=_)`, as if it gave None, no or 0 -/
theorem MIMEBase___init___wrong3 : Refuted (baseInit_only rW) (baseInit (skip "message.Message.__init__(_, policy=_)" rW)) :=
  bad (baseInit_only rW), (ob 4, ob 0, ob 2, none, lstV []), { tape := [] }
/-- A `MIMENonMultipart.attach` that attaches after all -/
theorem MIMENonMultipart_attach_wrong1 : Refuted (nonMultiAttach_only rW) (attachDoes rW) :=
  bad (nonMultiAttach_only rW), (ob 4, ob 1), { tape := [] }
/-- A `MIMEApplication.__init__` that takes None for the default subtype -/
theorem MIMEApplication___init___wrong1 : Refuted (applicationInit_only rW) (appNone rW) :=
  bad (applicationInit_only rW), ⟨ob 1, ob 2, some (none_), some (none_), some (ob 2), lstV []⟩, { tape := [] }
/-- A `MIMEApplication.__init__` that lets the encoder run before there is a payload -/
theorem MIMEApplication___init___wrong2 : Refuted (applicationInit_only rW) (appEarly rW) :=
  bad (applicationInit_only rW), ⟨ob 0, ob 5, some (tx "x"), some (none_), some (ob 2), lstV []⟩, { tape := [] }
/-- A `MIMEApplication.__init__` that does not have the step `_(_)`, as if it gave None, no or 0 -/
theorem MIMEApplication___init___wrong3 : Refuted (applicationInit_only rW) (applicationInit (skip "_(_)" rW)) :=
  bad (applicationInit_only rW), ⟨ob 0, ob 5, some (tx "x"), some (none_), some (ob 2), lstV []⟩, { tape := [] }
/-- A `MIMEAudio.__init__` that asks `_what` even if a subtype is given -/
theorem MIMEAudio___init___wrong1 : Refuted (audioInit_only rW) (audioAlways rW) :=
  bad (audioInit_only rW), ⟨ob 3, ob 4, some (tx "x"), none, some (ob 4), lstV []⟩, { tape := [] }
/-- A `MIMEAudio.__init__` that takes `octet-stream` if no type is found -/
theorem MIMEAudio___init___wrong2 : Refuted (audioInit_only rW) (audioPlain rW) :=
  bad (audioInit_only rW), ⟨ob 3, ob 1, some (none_), some (none_), some (ob 1), lstV []⟩, { tape := [] }
/-- A `MIMEAudio.__init__` that does not have the step `_(_)`, as if it gave None, no or 0 -/
theorem MIMEAudio___init___wrong3 : Refuted (audioInit_only rW) (audioInit (skip "_(_)" rW)) :=
  bad (audioInit_only rW), ⟨ob 3, ob 4, some (tx "x"), none, some (ob 4), lstV []⟩, { tape := [] }
/-- A `MIMEImage.__init__` that asks `_what` even if a subtype is given -/
theorem MIMEImage___init___wrong1 : Refuted (imageInit_only rW) (imageAlways rW) :=
  bad (imageInit_only rW), ⟨ob 0, ob 5, some (ob 4), some (ob 5), some (none_), lstV []⟩, { tape := [] }
/-- A `MIMEImage.__init__` that takes `octet-stream` if no type is found -/
theorem MIMEImage___init___wrong2 : Refuted (imageInit_only rW) (imagePlain rW) :=
  bad (imageInit_only rW), ⟨ob 1, ob 5, some (none_), none, some (ob 5), lstV []⟩, { tape := [] }
/-- A `MIMEImage.__init__` that does not have the step `_what(_)`, as if it gave None, no or 0 -/
theorem MIMEImage___init___wrong3 : Refuted (imageInit_only rW) (imageInit (skip "_what(_)" rW)) :=
  bad (imageInit_only rW), ⟨ob 1, ob 5, some (none_), none, some (ob 5), lstV []⟩, { tape := [] }
/-- A `MIMEMessage.__init__` that attaches by the method of the object, which always raises -/
theorem MIMEMessage___init___wrong1 : Refuted (messageInit_only rW) (msgOwnAttach rW) :=
  bad (messageInit_only rW), (ob 3, ob 2, some (none_), some (ob 0)), { tape := [ok (ob 5), yes] }
/-- A `MIMEMessage.__init__` that takes anything for a message -/
theorem MIMEMessage___init___wrong2 : Refuted (messageInit_only rW) (msgAny rW) :=
  bad (messageInit_only rW), (ob 3, ob 2, some (none_), some (ob 0)), { tape := [] }
/-- A `MIMEMessage.__init__` that does not have the step `MIMENonMultipart.__init__(_, _, _, policy=_)`, as if it gave None, no or 0 -/
theorem MIMEMessage___init___wrong3 : Refuted (messageInit_only rW) (messageInit (skip "MIMENonMultipart.__init__(_, _, _, policy=_)" rW)) :=
  bad (messageInit_only rW), (ob 3, ob 2, some (none_), some (ob 0)), { tape := [] }
/-- A `MIMEMultipart.__init__` that does not make the payload a list, so an empty one is no multipart -/
theorem MIMEMultipart___init___wrong1 : Refuted (multipartInit_only rW EmailMod.fuel) (multiNoList rW EmailMod.fuel) :=
  bad (multipartInit_only rW EmailMod.fuel), ⟨ob 0, some (none_), some (none_), none, none, lstV []⟩, { tape := [] }
/-- A `MIMEMultipart.__init__` that takes the subparts as the payload, so the list of the caller is that of the message -/
theorem MIMEMultipart___init___wrong2 : Refuted (multipartInit_only rW EmailMod.fuel) (multiShares rW EmailMod.fuel) :=
  bad (multipartInit_only rW EmailMod.fuel), ⟨ob 2, none, some (none_), some (ob 5), some (none_), lstV []⟩, { tape := [] }
/-- A `MIMEMultipart.__init__` that does not have the step `_payload`, as if it gave None, no or 0 -/
theorem MIMEMultipart___init___wrong3 : Refuted (multipartInit_only rW EmailMod.fuel) (multipartInit (skip "_payload" rW) EmailMod.fuel) :=
  bad (multipartInit_only rW EmailMod.fuel), ⟨ob 0, some (none_), some (none_), none, none, lstV []⟩, { tape := [] }
/-- A `MIMEText.__init__` that always says `us-ascii` if no charset is given -/
theorem MIMEText___init___wrong1 : Refuted (textInit_only rW) (textAscii rW) :=
  bad (textInit_only rW), (ob 1, ob 1, some (ob 1), none, some (none_)), { tape := [] }
/-- A `MIMEText.__init__` that always says `utf-8` if no charset is given -/
theorem MIMEText___init___wrong2 : Refuted (textInit_only rW) (textUtf8 rW) :=
  bad (textInit_only rW), (ob 1, ob 1, some (ob 1), none, some (none_)), { tape := [] }
/-- A `MIMEText.__init__` that does not have the step `MIMENonMultipart.__init__(_, _, _, policy=_, charset=_)`, as if it gave None, no or 0 -/
theorem MIMEText___init___wrong3 : Refuted (textInit_only rW) (textInit (skip "MIMENonMultipart.__init__(_, _, _, policy=_, charset=_)" rW)) :=
  bad (textInit_only rW), (ob 1, ob 1, some (ob 1), none, some (none_)), { tape := [] }
/-- A `_what` that gives the last rule that knows the data -/
theorem audio__what_wrong1 : Refuted (audioWhat_only rW EmailMod.fuel) (whatLast rW EmailMod.fuel) :=
  bad (audioWhat_only rW EmailMod.fuel), (ob 3), { tape := [ok (ob 4), ok (ob 5), item (ob 5), ok (ob 0), yes] }
/-- A `_what` that gives the first result that is not None, an empty text too -/
theorem audio__what_wrong2 : Refuted (audioWhat_only rW EmailMod.fuel) (whatNone rW EmailMod.fuel) :=
  bad (audioWhat_only rW EmailMod.fuel), (ob 3), { tape := [ok (ob 4), ok (ob 5), item (ob 5), ok (ob 0)] }
/-- A `_what` that takes the opposite of each truth of an object -/
theorem audio__what_wrong3 : Refuted (audioWhat_only rW EmailMod.fuel) (audioWhat (denyAll rW) EmailMod.fuel) :=
  bad (audioWhat_only rW EmailMod.fuel), (ob 3), { tape := [ok (ob 4), ok (ob 5), item (ob 5)] }
/-- A `_what` that gives the last rule that knows the data -/
theorem image__what_wrong1 : Refuted (imageWhat_only rW EmailMod.fuel) (whatLast rW EmailMod.fuel) :=
  bad (imageWhat_only rW EmailMod.fuel), (ob 1), { tape := [ok (ob 4), ok (ob 4), item (ob 2), ok (ob 3), yes] }
/-- A `_what` that gives the first result that is not None, an empty text too -/
theorem image__what_wrong2 : Refuted (imageWhat_only rW EmailMod.fuel) (whatNone rW EmailMod.fuel) :=
  bad (imageWhat_only rW EmailMod.fuel), (ob 5), { tape := [ok (ob 5), ok (ob 2), item (ob 4), ok (ob 2)] }
/-- A `_what` that does not have the step `_rules`, as if it gave None, no or 0 -/
theorem image__what_wrong3 : Refuted (imageWhat_only rW EmailMod.fuel) (imageWhat (skip "_rules" rW) EmailMod.fuel) :=
  bad (imageWhat_only rW EmailMod.fuel), (ob 5), { tape := [] }
/-- A `rule` that gives None, so the name of the rule is gone -/
theorem audio_rule_wrong1 : Refuted (audioRule_only rW) (ruleNone rW) :=
  bad (audioRule_only rW), (ob 4), { tape := [] }
/-- A `rule` that puts the rule in front -/
theorem audio_rule_wrong2 : Refuted (audioRule_only rW) (ruleFront rW) :=
  bad (audioRule_only rW), (ob 4), { tape := [] }
/-- A `rule` that does not have the step `_rules.append(_)`, as if it gave None, no or 0 -/
theorem audio_rule_wrong3 : Refuted (audioRule_only rW) (audioRule (skip "_rules.append(_)" rW)) :=
  bad (audioRule_only rW), (ob 4), { tape := [] }
/-- A `rule` that gives None, so the name of the rule is gone -/
theorem image_rule_wrong1 : Refuted (imageRule_only rW) (ruleNone rW) :=
  bad (imageRule_only rW), (ob 1), { tape := [] }
/-- A `rule` that puts the rule in front -/
theorem image_rule_wrong2 : Refuted (imageRule_only rW) (ruleFront rW) :=
  bad (imageRule_only rW), (ob 1), { tape := [] }
/-- A `rule` that does not have the step `_rules.append(_)`, as if it gave None, no or 0 -/
theorem image_rule_wrong3 : Refuted (imageRule_only rW) (imageRule (skip "_rules.append(_)" rW)) :=
  bad (imageRule_only rW), (ob 1), { tape := [] }
/-- A `_aiff` that knows every file of the kind FORM -/
theorem _aiff_wrong1 : Refuted (aiff_only rW) (aiffForm rW) :=
  bad (aiff_only rW), (ob 0), { tape := [ok (ob 3), yes] }
/-- A `_aiff` that looks at the length, bytes 4 to 8 -/
theorem _aiff_wrong2 : Refuted (aiff_only rW) (aiffPlace rW) :=
  bad (aiff_only rW), (ob 0), { tape := [ok (ob 3), yes] }
/-- A `_aiff` that does not have the step `_[_:_]`, as if it gave None, no or 0 -/
theorem _aiff_wrong3 : Refuted (aiff_only rW) (aiff (skip "_[_:_]" rW)) :=
  bad (aiff_only rW), (ob 0), { tape := [ok (ob 3), yes] }
/-- A `_au` that looks for `.snd` anywhere -/
theorem _au_wrong1 : Refuted (au_only rW) (auHas rW) :=
  bad (au_only rW), (ob 1), { tape := [] }
/-- A `_au` that gives the extension for the subtype -/
theorem _au_wrong2 : Refuted (au_only rW) (auName rW) :=
  bad (au_only rW), (ob 1), { tape := [ok (ob 0), yes] }
/-- A `_au` that takes the opposite of each truth of an object -/
theorem _au_wrong3 : Refuted (au_only rW) (au (denyAll rW)) :=
  bad (au_only rW), (ob 1), { tape := [] }
/-- A `_wav` that knows every file of the kind RIFF, so webp too -/
theorem _wav_wrong1 : Refuted (wav_only rW) (wavRiff rW) :=
  bad (wav_only rW), (ob 2), { tape := [ok (ob 4), yes] }
/-- A `_wav` that does not look for `fmt ` -/
theorem _wav_wrong2 : Refuted (wav_only rW) (wavShort rW) :=
  bad (wav_only rW), (ob 2), { tape := [ok (ob 4), yes] }
/-- A `_wav` that takes the opposite of `_ != _` -/
theorem _wav_wrong3 : Refuted (wav_only rW) (wav (deny "_ != _" rW)) :=
  bad (wav_only rW), (ob 2), { tape := [ok (ob 4), yes] }
/-- A `_jpeg` that does not know raw JPEG -/
theorem _jpeg_wrong1 : Refuted (jpeg_only rW) (jpegMarked rW) :=
  bad (jpeg_only rW), (ob 0), { tape := [] }
/-- A `_jpeg` that does not know Exif -/
theorem _jpeg_wrong2 : Refuted (jpeg_only rW) (jpegJfif rW) :=
  bad (jpeg_only rW), (ob 0), { tape := [] }
/-- A `_jpeg` that does not have the step `_[:_]`, as if it gave None, no or 0 -/
theorem _jpeg_wrong3 : Refuted (jpeg_only rW) (jpeg (skip "_[:_]" rW)) :=
  bad (jpeg_only rW), (ob 0), { tape := [] }
/-- A `_png` that knows only the first four bytes -/
theorem _png_wrong1 : Refuted (png_only rW) (pngShort rW) :=
  bad (png_only rW), (ob 1), { tape := [] }
/-- A `_png` that looks for the bytes anywhere -/
theorem _png_wrong2 : Refuted (png_only rW) (pngHas rW) :=
  bad (png_only rW), (ob 1), { tape := [] }
/-- A `_png` that does not have the step `_.startswith(_)`, as if it gave None, no or 0 -/
theorem _png_wrong3 : Refuted (png_only rW) (png (skip "_.startswith(_)" rW)) :=
  bad (png_only rW), (ob 1), { tape := [] }
/-- A `_gif` that knows only the later version -/
theorem _gif_wrong1 : Refuted (gif_only rW) (gif89 rW) :=
  bad (gif_only rW), (ob 1), { tape := [] }
/-- A `_gif` that reads three bytes, which are never one of the two -/
theorem _gif_wrong2 : Refuted (gif_only rW) (gifThree rW) :=
  bad (gif_only rW), (ob 1), { tape := [] }
/-- A `_gif` that takes the opposite of `_ == _` -/
theorem _gif_wrong3 : Refuted (gif_only rW) (gif (deny "_ == _" rW)) :=
  bad (gif_only rW), (ob 1), { tape := [] }
/-- A `_tiff` that knows only Intel byte order -/
theorem _tiff_wrong1 : Refuted (tiff_only rW) (tiffIntel rW) :=
  bad (tiff_only rW), (ob 1), { tape := [] }
/-- A `_tiff` that gives the extension with one f -/
theorem _tiff_wrong2 : Refuted (tiff_only rW) (tiffName rW) :=
  bad (tiff_only rW), (ob 4), { tape := [ok (ob 5), yes] }
/-- A `_tiff` that does not have the step `_[:_]`, as if it gave None, no or 0 -/
theorem _tiff_wrong3 : Refuted (tiff_only rW) (tiff (skip "_[:_]" rW)) :=
  bad (tiff_only rW), (ob 1), { tape := [] }
/-- A `_rgb` that has the two bytes the other way round -/
theorem _rgb_wrong1 : Refuted (rgb_only rW) (rgbTurned rW) :=
  bad (rgb_only rW), (ob 4), { tape := [] }
/-- A `_rgb` that says the opposite -/
theorem _rgb_wrong2 : Refuted (rgb_only rW) (rgbNot rW) :=
  bad (rgb_only rW), (ob 4), { tape := [] }
/-- A `_rgb` that takes the opposite of each truth of an object -/
theorem _rgb_wrong3 : Refuted (rgb_only rW) (rgb (denyAll rW)) :=
  bad (rgb_only rW), (ob 4), { tape := [] }
/-- A `_pbm` that does not look at the length, so data of two bytes is an IndexError -/
theorem _pbm_wrong1 : Refuted (pbm_only rW) (pbmShort rW) :=
  bad (pbm_only rW), (ob 4), { tape := [] }
/-- A `_pbm` that takes the digits of the graymap -/
theorem _pbm_wrong2 : Refuted (pbm_only rW) (pbmDigits rW) :=
  bad (pbm_only rW), (ob 1), { tape := [is 3, ok (ob 5), yes] }
/-- A `_pbm` that does not have the step `_ == _`, as if it gave None, no or 0 -/
theorem _pbm_wrong3 : Refuted (pbm_only rW) (pbm (skip "_ == _" rW)) :=
  bad (pbm_only rW), (ob 1), { tape := [is 3] }
/-- A `_pgm` that does not look for the blank after the digit -/
theorem _pgm_wrong1 : Refuted (pgm_only rW) (pgmBlank rW) :=
  bad (pgm_only rW), (ob 1), { tape := [is 3, ok (ob 4), yes, ok (ob 1), yes] }
/-- A `_pgm` that knows only the raw form -/
theorem _pgm_wrong2 : Refuted (pgm_only rW) (pgmRaw rW) :=
  bad (pgm_only rW), (ob 1), { tape := [is 3, ok (ob 4), yes] }
/-- A `_pgm` that takes the opposite of `_ == _` -/
theorem _pgm_wrong3 : Refuted (pgm_only rW) (pgm (deny "_ == _" rW)) :=
  bad (pgm_only rW), (ob 1), { tape := [is 3] }
/-- A `_ppm` that does not look at the length, so data of two bytes is an IndexError -/
theorem _ppm_wrong1 : Refuted (ppm_only rW) (ppmShort rW) :=
  bad (ppm_only rW), (ob 4), { tape := [] }
/-- A `_ppm` that does not look for the blank after the digit -/
theorem _ppm_wrong2 : Refuted (ppm_only rW) (ppmBlank rW) :=
  bad (ppm_only rW), (ob 0), { tape := [is 9, ok (ob 4), yes, ok (ob 5), yes] }
/-- A `_ppm` that does not have the step `_ in _`, as if it gave None, no or 0 -/
theorem _ppm_wrong3 : Refuted (ppm_only rW) (ppm (skip "_ in _" rW)) :=
  bad (ppm_only rW), (ob 4), { tape := [is 9, ok (ob 2), yes] }
/-- A `_rast` that knows only two of the four bytes -/
theorem _rast_wrong1 : Refuted (rast_only rW) (rastShort rW) :=
  bad (rast_only rW), (ob 2), { tape := [] }
/-- A `_rast` that looks for the bytes anywhere -/
theorem _rast_wrong2 : Refuted (rast_only rW) (rastHas rW) :=
  bad (rast_only rW), (ob 2), { tape := [] }
/-- A `_rast` that takes the opposite of each truth of an object -/
theorem _rast_wrong3 : Refuted (rast_only rW) (rast (denyAll rW)) :=
  bad (rast_only rW), (ob 2), { tape := [] }
/-- A `_xbm` that does not ask for the blank -/
theorem _xbm_wrong1 : Refuted (xbm_only rW) (xbmBlank rW) :=
  bad (xbm_only rW), (ob 4), { tape := [] }
/-- A `_xbm` that looks for the word anywhere -/
theorem _xbm_wrong2 : Refuted (xbm_only rW) (xbmHas rW) :=
  bad (xbm_only rW), (ob 4), { tape := [] }
/-- A `_xbm` that does not have the step `_.startswith(_)`, as if it gave None, no or 0 -/
theorem _xbm_wrong3 : Refuted (xbm_only rW) (xbm (skip "_.startswith(_)" rW)) :=
  bad (xbm_only rW), (ob 4), { tape := [] }
/-- A `_bmp` that looks for the bytes anywhere -/
theorem _bmp_wrong1 : Refuted (bmp_only rW) (bmpHas rW) :=
  bad (bmp_only rW), (ob 0), { tape := [] }
/-- A `_bmp` that gives the older name -/
theorem _bmp_wrong2 : Refuted (bmp_only rW) (bmpName rW) :=
  bad (bmp_only rW), (ob 0), { tape := [ok (ob 1), yes] }
/-- A `_bmp` that takes the opposite of each truth of an object -/
theorem _bmp_wrong3 : Refuted (bmp_only rW) (bmp (denyAll rW)) :=
  bad (bmp_only rW), (ob 0), { tape := [] }
/-- A `_webp` that knows every file of the kind RIFF, so wav too -/
theorem _webp_wrong1 : Refuted (webp_only rW) (webpRiff rW) :=
  bad (webp_only rW), (ob 0), { tape := [ok (ob 4), yes] }
/-- A `_webp` that does not look for RIFF -/
theorem _webp_wrong2 : Refuted (webp_only rW) (webpOnly rW) :=
  bad (webp_only rW), (ob 5), { tape := [] }
/-- A `_webp` that takes the opposite of each truth of an object -/
theorem _webp_wrong3 : Refuted (webp_only rW) (webp (denyAll rW)) :=
  bad (webp_only rW), (ob 5), { tape := [] }
/-- A `_exr` that looks for the bytes anywhere -/
theorem _exr_wrong1 : Refuted (exr_only rW) (exrHas rW) :=
  bad (exr_only rW), (ob 1), { tape := [] }
/-- A `_exr` that gives a name with x- -/
theorem _exr_wrong2 : Refuted (exr_only rW) (exrName rW) :=
  bad (exr_only rW), (ob 1), { tape := [ok (ob 0), yes] }
/-- A `_exr` that takes the opposite of each truth of an object -/
theorem _exr_wrong3 : Refuted (exr_only rW) (exr (denyAll rW)) :=
  bad (exr_only rW), (ob 1), { tape := [] }
end PyLean.CoreLibs.EmailRest
