import PyLean.DiffCore
import PyLean.CoreLibs.ValMod.Request
import PyLean.CoreLibs.ValMod.DateParse

/-! `valmod.*` difftest cases, see difftest/corelibs_values.py: a body of the model, run in the world of values that its statement uses, on real arguments. -/

namespace PyLean.CoreLibs.ValMod

open Lean PyLean PyLean.Diff
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.NetMod

def natsIn (j : Json) : Except String (List Nat) := do (← j.getArr?).toList.mapM Json.getNat?
partial def vIn (j : Json) : Except String V := match j with
  | .null => .ok .none
  | .bool b => .ok (.bool b)
  | .num _ => .int <$> j.getInt?
  | .obj _ =>
    match j.getObjVal? "s", j.getObjVal? "b", j.getObjVal? "t", j.getObjVal? "l", j.getObjVal? "d" with
    | .ok v, _, _, _, _ => .str <$> natsIn v
    | _, .ok v, _, _, _ => .byt <$> natsIn v
    | _, _, .ok v, _, _ => do .ok (.tup (← (← v.getArr?).toList.mapM vIn))
    | _, _, _, .ok v, _ => do .ok (.lst (← (← v.getArr?).toList.mapM vIn))
    | _, _, _, _, .ok v => do .ok (.dct (← (← v.getArr?).toList.mapM pair))
    | _, _, _, _, _ => match j.getObjVal? "o", j.getObjVal? "m", j.getObjVal? "f" with
      | .ok v, _, _ => do .ok (.obj (← getStr j "c") (← (← v.getArr?).toList.mapM fun p => do .ok (← (← p.getArrVal? 0).getStr?, ← vIn (← p.getArrVal? 1))))
      | _, .ok v, _ => do .ok (.mat (← natsIn (← v.getArrVal? 0)) (← (← v.getArrVal? 1).getNat?) (← (← v.getArrVal? 2).getNat?) (← (← (← v.getArrVal? 3).getArr?).toList.mapM vIn))
      | _, _, .ok v => .flt <$> v.getInt?
      | _, _, _ => .error "value"
  | _ => .error "value"
where pair (p : Json) : Except String (V × V) := do .ok (← vIn (← p.getArrVal? 0), ← vIn (← p.getArrVal? 1))
partial def vOut : V → Json
  | .none => .null
  | .bool b => toJson b
  | .int n => toJson n
  | .flt n => Json.mkObj [("f", toJson n)]
  | .str t => Json.mkObj [("s", toJson t)]
  | .byt t => Json.mkObj [("b", toJson t)]
  | .tup l => Json.mkObj [("t", Json.arr (l.map vOut).toArray)]
  | .lst l => Json.mkObj [("l", Json.arr (l.map vOut).toArray)]
  | .dct l => Json.mkObj [("d", Json.arr (l.map fun p => Json.arr #[vOut p.1, vOut p.2]).toArray)]
  | .obj c l => Json.mkObj [("c", toJson c), ("o", Json.arr (l.map fun p => Json.arr #[toJson p.1, vOut p.2]).toArray)]
  | .mat t i j g => Json.mkObj [("m", Json.arr #[toJson t, toJson i, toJson j, Json.arr (g.map vOut).toArray])]
  | .exc c l => Json.mkObj [("x", toJson c), ("a", Json.arr (l.map vOut).toArray)]
  | .name s => Json.mkObj [("name", toJson s)]
  | .clo s l => Json.mkObj [("clo", toJson s), ("a", Json.arr (l.map vOut).toArray)]
/-- `nf` maps a character to its NFKC form, `ip` has the texts that `ipaddress.ip_address` takes, with true for IPv4. -/
structure Ctx where
  nf : T → T
  ip : T → Option Bool
def ctxIn (j : Json) : Except String Ctx := do
  let nf ← match j.getObjVal? "nf" with
    | .ok v => (← v.getArr?).toList.mapM fun p => do .ok (← (← p.getArrVal? 0).getNat?, ← natsIn (← p.getArrVal? 1))
    | .error _ => .ok []
  let ip ← match j.getObjVal? "ip" with
    | .ok v => (← v.getArr?).toList.mapM fun p => do .ok (← natsIn (← p.getArrVal? 0), ← (← p.getArrVal? 1).getBool?)
    | .error _ => .ok []
  .ok ⟨fun t => t.flatMap fun c => (List.lookup c nf).getD [c], fun t => List.lookup t ip⟩
def msgOf : List V → String
  | [.str t] => UnicodeObj.toLeanString t
  | [] => ""
  | _ => "~"
def outcome : R Unit → Json
  | (.ok v, _) => Json.mkObj [("ok", vOut v)]
  | (.error (.exc c l), _) => Json.mkObj [("exc", toJson c), ("msg", toJson (msgOf l))]
  | (.error _, _) => Json.mkObj [("exc", toJson "?"), ("msg", toJson "?")]
abbrev Fns := Ctx → String → List V → Option (M Unit V V)
def hostRun : Fns := fun c fn a => match fn, a with
  | "is_HDN", [t] => some (isHDN W0 t)
  | "liberal_is_HDN", [t] => some (liberalIsHDN W0 t)
  | "domain_match", [a, b] => some (domainMatch W1 (a, b))
  | "user_domain_match", [a, b] => some (userDomainMatch W1 (a, b))
  | "reach", [t] => some (reach W1 t)
  | "strip_quotes", [t] => some (stripQuotes W0 t)
  | "unmatched", [t] => some (unmatched Wm t)
  | "uppercase_escaped_char", [t] => some (uppercaseEscapedChar Wm t)
  | "escape_path", [t] => some (escapePath Wp t)
  | "request_host", [r] => some (requestHost (W2 c.nf c.ip) r)
  | "eff_request_host", [r] => some (effRequestHost (W3 c.nf c.ip) r)
  | "request_path", [r] => some (requestPath (W2 c.nf c.ip) r)
  | "request_port", [r] => some (requestPort (W2 c.nf c.ip) r)
  | "is_third_party", [r] => some (isThirdParty (W3 c.nf c.ip) r)
  | _, _ => none
/-- The first argument is what the clock says: the seconds, or the year. -/
def dateRun : Fns := fun _ fn a => match fn, a with
  | "_timegm", [t] => some (cjTimegm Wd t)
  | "time2isoz", [.int now, t] => some (time2isoz (Wn now) (some t))
  | "time2netscape", [.int now, t] => some (time2netscape (Wn now) (some t))
  | "offset_from_tz_string", [t] => some (offsetFromTz Wz t)
  | "_str2time", [.int cy, d, m, y, h, i, s, z] => some (str2time (Wp0 cy) (d, m, y, h, i, s, z))
  | "http2time", [.int cy, t] => some (http2time (Wpt cy) t)
  | "iso2time", [.int cy, t] => some (iso2time (Wpt cy) t)
  | _, _ => none
def runs : List Fns := [hostRun, dateRun]
def handler : Handler := fun fn j => some do
  let a ← (← (← field j "a").getArr?).toList.mapM vIn
  let c ← ctxIn j
  match runs.findSome? fun f => f c fn a with
  | some m => .ok (outcome (m ()))
  | none => .error s!"no {fn}"
end PyLean.CoreLibs.ValMod
