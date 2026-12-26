import PyLean.TextLibs.CsvObjWorld
import PyLean.DiffCore

/-! The `csv.dicts` cases of difftest/textlibs_diff.py: the bodies of `CsvObj.lean` in the world of `CsvObjWorld.lean`, over
elements that say how they hash, compare and print. Several calls run on one `DictReader` or `DictWriter`. -/

namespace PyLean.TextLibs.Csv.Obj.Real

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Functools.Eff

structure Elem where
  id : Nat
  cls : Nat
  hash : Option PyExc
  str : Option PyExc
  repr : Option PyExc
  deriving Inhabited

def hashExc (what : String) : PyExc → PyExc
  | .typeError m => .typeError s!"cannot use 'textlibs_csv_obj.E' as {what} ({m})"
  | e => e

def ops : KOps Elem where
  eq a b := a.cls == b.cls
  hashD k := k.hash.map (hashExc "a dict key")
  hashS k := k.hash.map (hashExc "a set element")
  repr k := match k.repr with
    | some e => .error e
    | none => .ok s!"r{k.id}"
  text k := k.str
  order l := l

def decE (j : Json) : Except String PyExc := do
  let a ← j.getArr?
  let m ← a[1]!.getStr?
  return match (← a[0]!.getStr?) with
    | "ValueError" => .valueError m
    | "TypeError" => .typeError m
    | c => .named c m

def decElem (j : Json) : Except String Elem := do
  let e (k : String) : Except String (Option PyExc) := match j.getObjVal? k with
    | .ok x => some <$> decE x
    | .error _ => pure none
  return ⟨← getNat j "i", ← getNat j "c", ← e "h", ← e "s", ← e "r"⟩

def list {α : Type} (f : Json → Except String α) (j : Json) : Except String (List α) := do (← j.getArr?).toList.mapM f

def orExc {α : Type} (f : Json → Except String α) (j : Json) : Except String (Py α) := do
  match j.getObjVal? "x" with
  | .ok x => return .error (← decE x)
  | .error _ => return .ok (← f j)

def decDict : Json → Except String (List (Elem × Cell Elem)) := list fun p => do
  let a ← p.getArr?
  return (← decElem a[0]!, .el (← decElem a[1]!))

def encC : Cell Elem → Json
  | .el k => toJson k.id
  | .rest l => toJson (l.map (·.id))

def encD (d : List (Elem × Cell Elem)) : Json := Json.arr (d.map fun p => Json.arr #[toJson p.1.id, encC p.2]).toArray

/-- The parts of the message about wrong fields sorted, since the order is that of a set. -/
def encX (e : PyExc) : Json :=
  let pre := "dict contains fields not in fieldnames: "
  let m := e.message
  if m.startsWith pre then
    Json.arr #[toJson e.className, toJson pre, toJson ((m.drop pre.length).toString.splitOn ", ").mergeSort]
  else Json.arr #[toJson e.className, toJson m]

def runDicts (j : Json) : Except String Json := do
  let names : Option (List Elem) ← match (← field j "names") with
    | .null => pure none
    | x => some <$> list decElem x
  let rk ← decElem (← field j "restkey")
  let rv ← decElem (← field j "restval")
  let fuel := 1000
  if let .ok ev := j.getObjVal? "events" then
    let evs ← list (fun e => do
      return (⟨← orExc (list decElem) (← field e "r"), ← getNat e "l"⟩ : Event Elem)) ev
    let mut s : S Elem := { names := names, restkey := rk, restval := rv, events := evs }
    let mut out : Array Json := #[]
    for _ in [0:← getNat j "n"] do
      let (r, s') := readerNext (WR ops) fuel .self s
      s := s'
      let r := match r with
        | .ok .dict => Json.mkObj [("ok", encD s.d)]
        | .ok _ => Json.str "?"
        | .error e => Json.mkObj [("x", encX e)]
      out := out.push (Json.arr #[r, toJson s.line, toJson (s.names.map fun l => l.map (·.id))])
    return Json.mkObj [("ok", Json.arr out)]
  let mut s : S Elem := { names := names, restkey := rk, restval := rv, raises := ← getBool j "raise" }
  let mut out : Array Json := #[]
  for o in (← (← field j "ops").getArr?) do
    let a ← o.getArr?
    let before := s.written.length
    let (r, s') ← (match a[0]! with
      | .str "row" => do
        let d ← decDict a[1]!
        pure (writerow (W1 ops fuel) .self .dict { s with d := d })
      | .str "rows" => match a[1]! with
        | .null => pure (writerows (W1 ops fuel) .self .none s)
        | x => do
          let l ← list (orExc decDict) x
          pure (writerows (W1 ops fuel) .self (.dicts l) s)
      | _ => pure (writeheader (W2 ops fuel) .self s) : Except String (Py (V Elem) × S Elem))
    s := s'
    let r := match r with
      | .ok _ => Json.str "ok"
      | .error e => encX e
    out := out.push (Json.arr #[r, Json.arr ((s.written.drop before).map fun l => Json.arr (l.map encC).toArray).toArray])
  return Json.mkObj [("ok", Json.arr out)]

end PyLean.TextLibs.Csv.Obj.Real
