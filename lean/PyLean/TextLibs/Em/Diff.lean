import PyLean.JsonMod.AnyDiff
import PyLean.TextLibs.Em.QuoReal
import PyLean.TextLibs.Em.AddrTape

/-! The cases `em.` of difftest/textlibs_email_quo.py and textlibs_email_addr.py: the bodies on scripted objects, and on texts with everything real. -/

namespace PyLean.TextLibs.Em

open Lean PyLean PyLean.JsonMod PyLean.JsonMod.Any PyLean.Diff PyLean.TextLibs.Gp
open PyLean.JsonMod.DecObj (JM Out)

/-- What a call on the real parser gives, with the position and the comments after it. -/
def atEnd (r : Out Ps V V) : Out St V V :=
  match r with
  | (.ok v, s) => (.ok (.tup (.chain [v, .int s.pos, .list (.chain (s.heap.getD s.cl []))])), { tape := [] })
  | (.error e, _) => (.error e, { tape := [] })

/-- A result that is a list of the function. -/
def snapOut (r : Out St V V) : Out St V V :=
  match r with
  | (.ok v, s) => (.ok (snapL s v), s)
  | r => r

def runAddr (fn : String) (real : Bool) (a b c d : V) (st : St) : Option (Out St V V) :=
  let n := 100000
  let W := adS
  let D := if real then dtQ else dtS
  match fn with
  | "at" => match a, b, c with
    | .str t, .int p, .str name => some (atEnd (methods 1000 (adW 1000 300) (strOf name) [] { field := t, pos := p }))
    | _, _, _ => none
  | "all" => match a with
    | .str t => some (atEnd (addresses 1000 300 t))
    | _ => none
  | "__init__" => some (adInitP W (a, b) st)
  | "gotonext" => some (gotonextP n W a st)
  | "getaddrlist" => some (getaddrlistP n W a st)
  | "getaddress" => some (getaddressP n W a st)
  | "getrouteaddr" => some (getrouteaddrP n W a st)
  | "getaddrspec" => some (getaddrspecP n W a st)
  | "getdomain" => some (getdomainP n W a st)
  | "getdelimited" => some (getdelimitedP n W (a, b, c, d) st)
  | "getquote" => some (getquoteP W a st)
  | "getcomment" => some (getcommentP W a st)
  | "getdomainliteral" => some (getdomainliteralP W a st)
  | "getatom" => some (getatomP n W (a, b) st)
  | "getphraselist" => some (getphraselistP n W a st)
  | "AddressList.__init__" => some (alInitP W (a, b) st)
  | "AddressList.__len__" => some (alLenP W a st)
  | "AddressList.__add__" => some (alAddP n W (a, b) st)
  | "AddressList.__iadd__" => some (alIaddP n W (a, b) st)
  | "AddressList.__sub__" => some (alSubP n W (a, b) st)
  | "AddressList.__isub__" => some (alIsubP n W (a, b) st)
  | "AddressList.__getitem__" => some (alItemP W (a, b) st)
  | "_parsedate_tz" => some (snapOut (parsedateTzP (if real then dtQ0 else D) a st))
  | "parsedate_tz" => some (snapOut (parsedateTz1P (if real then dtQ1 else D) a st))
  | "parsedate" => some (snapOut (parsedateP D a st))
  | "mktime_tz" => some (snapOut (mktimeTzP D a st))
  | "quote" => some (snapOut (quoteStrP D a st))
  | _ => none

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
  if fn.startsWith "em.addr." then
    match runAddr (fn.drop 8).toString real a b c d st with
    | some r => return outJson encV r
    | none => throw s!"unknown fn {fn}"
  else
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
