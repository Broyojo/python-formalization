import PyLean.DiffCore
import PyLean.CoreLibs.Gta.Real
import PyLean.UnicodeObj.CodecUtf8

/-! Difftest of Gta, difftest/corelibs_gta.py: the answer, each target, the exception that is set, and what was called, in order -/

namespace PyLean.CoreLibs.Gta.Diff

open Lean PyLean PyLean.Diff
open PyLean.CoreLibs.Gta PyLean.CoreLibs.Gta.Real

abbrev X := Except String
def nats (j : Json) : X (List Nat) := do (← j.getArr?).toList.mapM Json.getNat?
def text (j : Json) : X T := return cs (← j.getStr?)
def orNull {α : Type} (f : Json → X α) : Json → X (Option α) | .null => return none | j => return some (← f j)
def int? (j : Json) : X Int := do match (← j.getStr?).toInt? with | some i => return i | none => throw "int"
def f64 (j : Json) : X Binary64.F64 := return .ofBits (← j.getNat?)
def act (j : Json) : X Act := do match ← j.getArr? with
  | #[.str "val", o] => return .val (← o.getNat?)
  | #[_, k] => return .exc (← k.getNat?)
  | _ => throw "act"
def val (j : Json) : X Val := do match ← j.getArr? with
  | #[.str "none"] => return .none
  | #[.str "int", i] => return .int (← int? i)
  | #[.str "bool", b] => return .bool (← b.getBool?)
  | #[.str "isub", k, i] => return .intSub (← k.getNat?) (← int? i)
  | #[.str "float", x] => return .float (← f64 x)
  | #[.str "cplx", x, y] => return .cplx (← f64 x) (← f64 y)
  | #[.str "str", k, t] => return .str (← orNull Json.getNat? k) (← nats t)
  | #[.str "bytes", k, t] => return .bytes (← orNull Json.getNat? k) (← nats t)
  | #[.str "ba", t] => return .ba (← nats t)
  | #[.str "tup", k, l] => return .tup (← orNull Json.getNat? k) (← nats l)
  | #[.str "list", l] => return .list (← nats l)
  | #[.str "dict", k, l] => return .dict (← orNull Json.getNat? k) (← (← l.getArr?).toList.mapM fun p => do match ← nats p with | [a, b] => return (a, b) | _ => throw "pair")
  | #[.str "typ", c] => return .typ (← c.getStr?)
  | #[.str "cls", k, _] => return .cls (← k.getNat?)
  | #[.str "obj", k, m] =>
    let a (n : String) : X (Option Act) := do orNull act ((m.getObjVal? n).toOption.getD .null)
    let items ← orNull (fun j => do match ← j.getArr? with | #[l, e] => return (← nats l, ← orNull Json.getNat? e) | _ => throw "items") ((m.getObjVal? "items").toOption.getD .null)
    return .obj (← k.getNat?) { index := ← a "index", float := ← a "float", complex := ← a "complex", bool := ← a "bool", len := ← a "len", items := items, buffer := ← a "buffer" }
  | _ => throw s!"val {j}"
def va (j : Json) : X (VA O × Option (Cell O)) := do match ← j.getArr? with
  | #[.str "adr", a] => return (.adr (← a.getNat?), none)
  | #[.str "len", a, i] => return (.adr (← a.getNat?), some (.num "Py_ssize_t" (← int? i)))
  | #[.str "room", a, _] => return (.adr (← a.getNat?), some (.room []))
  | #[.str "nul", a] => return (.adr (← a.getNat?), some .null)
  | #[.str "enc", t] => return (match ← orNull text t with | some t => .enc t | none => .adr 0, none)
  | #[.str "typ", o] => return (.typ (← o.getNat?), none)
  | #[.str "conv", f] => return (.conv (← f.getNat?), none)
  | _ => throw "va"
/-- An object of the case, or a new one -/
def showO (n : Nat) (o : O) : String := if o < n then s!"v{o}" else "?"
def showB (b : B) : String := s!"{b}"
/-- `full` for a pointer whose length is told; else the text ends at its first NUL. -/
def cell (n : Nat) (full : Bool) : Cell O → String
  | .num t n => s!"{t} {n}" | .flt b => s!"float {b}" | .dbl x => s!"double {x.bits}" | .cpl x y => s!"complex {x.bits} {y.bits}" | .obj o => showO n o | .str _ b => s!"ptr {if full then b else b.takeWhile (· ≠ 0)}"
  | .fresh b => s!"ptr {b}" | .room b => s!"room {b}" | .null => "NULL" | .released => "released"
  | .buf b => s!"buffer {(b.obj.map (showO n)).getD "NULL"} {(b.data.map showB).getD "NULL"} {b.ro}"
/-- The exception as Python shows it: that of PyUnicode_FromString() by the strict decoder of UnicodeObj -/
def exc : Option (Exc O) → String
  | none => "-" | some (.out k) => s!"x{k}" | some (.new c t) => s!"{c}: {String.ofList t}"
  | some (.undecodable b) => match UnicodeObj.utf8Decode b .strict with
    | .error e => match e with | .named c m => s!"{c}: {m}" | _ => "?"
    | .ok _ => "?"
def ret : Ret → String | .yes => "1" | .no => "0" | .fatal t => s!"fatal {t}"
def line (n : Nat) (full : List Nat) (r : String) (s : R) (targets : List Nat) : String :=
  let m := targets.map fun a => match s.mem.find? (·.1 = a) with | some (_, c) => cell n (a ∈ full) c | none => "-"
  s!"{r} {m} {exc s.cur} {s.out.log.reverse}"
def step (G : Cfg) (tab : List Val) (o : Json) : X String := do
  let g (k : String) : Json := (o.getObjVal? k).toOption.getD .null
  let W := Real.world G
  let op ← (g "op").getStr?
  let va ← (← orNull (fun j => do (← j.getArr?).toList.mapM va) (g "va")) |>.getD [] |> pure
  let mem := va.filterMap fun | (.adr a, some c) => some (a, c) | _ => none
  let cur ← orNull Json.getNat? (g "cur")
  let s : R := { cur := cur.map .out, mem := mem, out := { tab := tab } }
  let args := va.map (·.1)
  let targets := (args.filter fun | .adr a => a ≠ 0 | _ => false).map VA.toAdr
  let letters ← (← orNull (fun j => do (← j.getArr?).toList.mapM (orNull Json.getStr?)) (g "letters")) |>.getD [] |> pure
  let line := line tab.length ((List.range letters.length).filter fun i => letters.getD i none = some "nn")
  let fin (r : Ret × R) : String := line (ret r.1) r.2 targets
  let bool (r : Bool × R) : String := line (if r.1 then "1" else "0") r.2 targets
  let a ← orNull Json.getNat? (g "args")
  let a0 := a.getD 0
  let items := W.items a0 s
  let name ← orNull text (g "name")
  let i (k : String) : X Int := int? (g k)
  match op with
  | "parse" => return fin (parse_ W a (← text (g "f")) args s)
  | "parseS" => return fin (parseSizeT_ W a (← text (g "f")) args s)
  | "tuple" => return fin (parseTuple_ W a0 (← text (g "f")) args s)
  | "tupleS" => return fin (parseTupleSizeT_ W a0 (← text (g "f")) args s)
  | "stack" => return fin (parseStack_ W items (← text (g "f")) args s)
  | "array" => return fin (parseArray_ W items (← text (g "f")) args s)
  | "va" => return fin (vaParse_ W a0 (← text (g "f")) args s)
  | "vaS" => return fin (vaParseSizeT_ W a0 (← text (g "f")) args s)
  | "check" => return bool (checkPositional_ name (← i "n") (← i "min") (← i "max") s)
  | "unpack" => return bool (unpackTuple_ W a0 name (← i "min") (← i "max") targets s)
  | "nokw" => return bool (noKeywords_ W (name.getD []) a s)
  | "nopos" => return bool (noPositional_ W (name.getD []) a s)
  | "nokwnames" => return bool (noKwnames_ W (cs "range") a s)
  | "validate" => return bool (validateKeywords_ W a0 s)
  | "bad" => return line "1" (badArgument_ W (name.getD []) (← text (g "display")) (← text (g "expected")) a0 s) []
  | _ => throw op
def go (j : Json) : X Json := do
  let arr (k : String) : X (List Json) := do return (← (← j.getObjVal? k).getArr?).toList
  let G : Cfg := { names := ← (← arr "names").mapM text, error := ← (← j.getObjVal? "error").getBool? }
  let tab ← (← arr "vals").mapM val
  return Json.mkObj [("ok", .arr ((← (← arr "ops").mapM (step G tab)).toArray.map .str))]
def handler : Handler := fun fn j => if fn = "run" then some (go j) else none
end PyLean.CoreLibs.Gta.Diff
