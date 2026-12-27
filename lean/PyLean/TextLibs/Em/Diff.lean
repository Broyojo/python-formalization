import PyLean.JsonMod.AnyDiff
import PyLean.TextLibs.Em.QuoReal

/-! The cases `em.` of difftest/textlibs_email_quo.py: the bodies on scripted objects, and on texts with everything real. -/

namespace PyLean.TextLibs.Em

open Lean PyLean PyLean.JsonMod PyLean.JsonMod.Any PyLean.Diff PyLean.TextLibs.Gp
open PyLean.JsonMod.DecObj (JM)

def run (fn : String) (j : Json) : Except String Json := do
  let st ← getSt j
  let args ← (← (← field j "args").getArr?).toList.mapM decV
  let real := (j.getObjValAs? Bool "real").toOption.getD false
  let a := args.headD .none
  let b := args.getD 1 .none
  let c := args.getD 2 .none
  let d := args.getD 3 .none
  let out (r : JM St V V) : Json := outJson encV (r st)
  let n := 100000
  let W := if real then emQ else em
  match (fn.drop 3).toString with
  | "quoprimime.header_check" => return out (checkP "_QUOPRI_HEADER_MAP" W a)
  | "quoprimime.body_check" => return out (checkP "_QUOPRI_BODY_MAP" W a)
  | "quoprimime.header_length" => return out (lengthP "_QUOPRI_HEADER_MAP" n W a)
  | "quoprimime.body_length" => return out (lengthP "_QUOPRI_BODY_MAP" n W a)
  | "quoprimime._max_append" => return out (maxAppendP W (a, b, c, d))
  | "quoprimime.unquote" => return out (unquoteP W a)
  | "quoprimime.quote" => return out (quoteP W a)
  | "quoprimime._unquote_match" => return out (unquoteMatchP W a)
  | "quoprimime.header_encode" => return out (headerEncodeP W (a, b))
  | "quoprimime.header_decode" => return out (headerDecodeP W a)
  | "quoprimime.body_encode" => return out (bodyEncodeP n W (a, b, c))
  | "quoprimime.decode" => return out (decodeP n W (a, b))
  | "base64mime.header_length" => return out (b64LengthP W a)
  | "base64mime.header_encode" => return out (b64HeaderP W (a, b))
  | "base64mime.body_encode" => return out (b64BodyP W (a, b, c))
  | "base64mime.decode" => return out (b64DecodeP W a)
  | _ => throw s!"unknown fn {fn}"

end PyLean.TextLibs.Em
