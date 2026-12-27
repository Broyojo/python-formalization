import PyLean.CoreLibs.EmailRest.RTape
import PyLean.CoreLibs.EmailRest.Mime

/-! The functions of Lib/email/mime/base.py, Lib/email/mime/nonmultipart.py, Lib/email/mime/application.py, Lib/email/mime/audio.py, Lib/email/mime/image.py, Lib/email/mime/message.py, Lib/email/mime/multipart.py, Lib/email/mime/text.py by their names, for the difftest and for telling wrong functions apart -/

namespace PyLean.CoreLibs.EmailRest

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod

def mimeIn (W : World St V) (fn : String) (l : List V) : Option (M St V V) :=
  let x : Args := ⟨l⟩
  match fn with
  | "base:MIMEBase.__init__" => unit (baseInit W (x.v 0, x.v 1, x.v 2, x.o 4, x.v 3))
  | "nonmultipart:MIMENonMultipart.attach" => unit (nonMultiAttach W (x.v 0, x.v 1))
  | "application:MIMEApplication.__init__" => unit (applicationInit W ⟨x.v 0, x.v 1, x.o 2, x.o 3, x.o 4, x.v 5⟩)
  | "audio:MIMEAudio.__init__" => unit (audioInit W ⟨x.v 0, x.v 1, x.o 2, x.o 3, x.o 4, x.v 5⟩)
  | "image:MIMEImage.__init__" => unit (imageInit W ⟨x.v 0, x.v 1, x.o 2, x.o 3, x.o 4, x.v 5⟩)
  | "message:MIMEMessage.__init__" => unit (messageInit W (x.v 0, x.v 1, x.o 2, x.o 3))
  | "multipart:MIMEMultipart.__init__" => unit (multipartInit W EmailMod.fuel ⟨x.v 0, x.o 1, x.o 2, x.o 3, x.o 4, x.v 5⟩)
  | "text:MIMEText.__init__" => unit (textInit W (x.v 0, x.v 1, x.o 2, x.o 3, x.o 4))
  | "audio:_what" => audioWhat W EmailMod.fuel (x.v 0)
  | "image:_what" => imageWhat W EmailMod.fuel (x.v 0)
  | "audio:rule" => audioRule W (x.v 0)
  | "image:rule" => imageRule W (x.v 0)
  | "audio:_aiff" => aiff W (x.v 0)
  | "audio:_au" => au W (x.v 0)
  | "audio:_wav" => wav W (x.v 0)
  | "image:_jpeg" => jpeg W (x.v 0)
  | "image:_png" => png W (x.v 0)
  | "image:_gif" => gif W (x.v 0)
  | "image:_tiff" => tiff W (x.v 0)
  | "image:_rgb" => rgb W (x.v 0)
  | "image:_pbm" => pbm W (x.v 0)
  | "image:_pgm" => pgm W (x.v 0)
  | "image:_ppm" => ppm W (x.v 0)
  | "image:_rast" => rast W (x.v 0)
  | "image:_xbm" => xbm W (x.v 0)
  | "image:_bmp" => bmp W (x.v 0)
  | "image:_webp" => webp W (x.v 0)
  | "image:_exr" => exr W (x.v 0)
  | _ => none
end PyLean.CoreLibs.EmailRest
