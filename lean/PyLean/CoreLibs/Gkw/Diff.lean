import PyLean.CoreLibs.Gta.Diff
import PyLean.CoreLibs.Gkw.Real

/-! Difftest of Gkw, difftest/corelibs_gkw.py: the answer, each target, the exception that is set, what was called, and the parser or the array afterwards -/

namespace PyLean.CoreLibs.Gkw.Diff

open Lean PyLean PyLean.Diff
open PyLean.CoreLibs.Gta PyLean.CoreLibs.Gta.Real PyLean.CoreLibs.Gta.Diff

def showT : Option T → String | none => "NULL" | some t => String.ofList t
def showParser (s : R) (x : Parser O) : String :=
  let W := Gkw.Real.world {}
  s!"parser {showT x.fname} {showT x.custom} {x.once} {x.owned} {x.pos} {x.min} {x.max} {match x.kwtuple with | none => "NULL" | some t => s!"{(W.items t s).map fun o => String.ofList (W.text o s)}"}"
def step (G : Gkw.Real.Kcfg) (tab : List Val) (o : Json) : X String := do
  let g (k : String) : Json := (o.getObjVal? k).toOption.getD .null
  let W := Gkw.Real.world G
  let op ← (g "op").getStr?
  let va ← (← orNull (fun j => do (← j.getArr?).toList.mapM va) (g "va")) |>.getD [] |> pure
  let mem := va.filterMap fun | (.adr a, some c) => some (a, c) | _ => none
  let cur ← orNull Json.getNat? (g "cur")
  let s : R := { cur := cur.map .out, mem := mem, out := { tab := tab } }
  let vas := va.map (·.1)
  let targets := (vas.filter fun | .adr a => a ≠ 0 | _ => false).map VA.toAdr
  let letters ← (← orNull (fun j => do (← j.getArr?).toList.mapM (orNull Json.getStr?)) (g "letters")) |>.getD [] |> pure
  let line := line tab.length ((List.range letters.length).filter fun i => letters.getD i none = some "nn")
  let bool (r : Bool × R) : String := line (if r.1 then "1" else "0") r.2 targets
  let args ← orNull Json.getNat? (g "args")
  let kw ← orNull Json.getNat? (g "kw")
  let names ← orNull Json.getNat? (g "kwnames")
  let f ← orNull text (g "f")
  let l ← orNull (fun j => do (← j.getArr?).toList.mapM text) (g "kwlist")
  let nargs := (← orNull Json.getNat? (g "nargs")).getD 0
  let arr := args.map fun a => W.items a s
  let p : Parser O := { format := f, keywords := l.getD [], fname := ← orNull text (g "fname"), kwtuple := ← orNull Json.getNat? (g "kwtuple") }
  let R : Reg O := ⟨[(1, p)], none⟩
  let parser : Option Nat := if (g "null") == .bool true then none else some 1
  let three (r : Bool × Gta.Real.R × Reg O) : String := bool (r.1, r.2.1) ++ " " ++ showParser r.2.1 (r.2.2.get 1)
  let n (k : String) : X Nat := (g k).getNat?
  match op with
  | "kw" => return bool (parseTupleAndKeywords_ W args kw f l vas s)
  | "kwS" => return bool (parseTupleAndKeywordsSizeT_ W args kw f l vas s)
  | "vakw" => return bool (vaParseTupleAndKeywords_ W args kw f l vas s)
  | "vakwS" => return bool (vaParseTupleAndKeywordsSizeT_ W args kw f l vas s)
  | "arraykw" => return bool (parseArrayAndKeywords_ W arr nargs names f l vas s)
  | "fast" => return three (parseTupleAndKeywordsFast_ W args kw parser vas s R)
  | "fast2" =>
    -- a parser that is ready, or that has failed once
    let (_, s1, R) := parserInit_ W 1 s R
    return three (parseTupleAndKeywordsFast_ W args kw parser vas s1.clear R)
  | "stackkw" => return three (parseStackAndKeywords_ W (arr.getD []) nargs names parser vas s R)
  | "unpack" =>
    let (a, b, s, R) := unpackKeywords_ W arr nargs kw names parser (← n "minpos") (← n "maxpos") (← n "minkw") ((← n "varpos") ≠ 0) [] s R
    let cells := (List.range (← n "nbuf")).map fun i => match b.find? (·.1 = i) with | none => "-" | some (_, none) => "NULL" | some (_, some o) => showO tab.length o
    return s!"{match a with | .null => "NULL" | .args => "args" | .buf => "buf"} {cells} {exc s.cur} {s.out.log.reverse} {showParser s (R.get 1)}"
  | _ => throw op
def go (j : Json) : X Json := do
  let arr (k : String) : X (List Json) := do return (← (← j.getObjVal? k).getArr?).toList
  let strs ← (← arr "strs").mapM fun p => do
    let #[k, a] ← p.getArr? | throw "strs"
    return ((← k.getNat?), (← act a))
  let names ← (← arr "names").mapM text
  let error ← (← j.getObjVal? "error").getBool?
  let interned ← nats (← j.getObjVal? "interned")
  let G : Gkw.Real.Kcfg := { names := names, error := error, interned := interned, strs := strs }
  let tab ← (← arr "vals").mapM val
  return Json.mkObj [("ok", .arr ((← (← arr "ops").mapM (step G tab)).toArray.map .str))]
def handler : Handler := fun fn j => if fn = "run" then some (go j) else none
end PyLean.CoreLibs.Gkw.Diff
