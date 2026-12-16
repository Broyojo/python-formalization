import PyLean.DiffCore
import PyLean.StrSearch.Diff
import PyLean.UnicodeObj.WriterCore

/-! Difftest handler for the private `_PyUnicodeWriter` (`fn` names start with `uw_`):
`difftest/unicodeobj_diff.py`, slice `writer`. -/

namespace PyLean.UnicodeObj.WriterCoreDiff

open Lean PyLean PyLean.Diff PyLean.StrSearch PyLean.UnicodeObj PyLean.UnicodeObj.WCore

/-- The allocator of the difftest: a request of 2**50 bytes or more fails, nothing else does. The
generator asks for at most a few thousand characters, or for more than 2**60. -/
def diffAlloc : Alloc
  | .obj n => decide (2 ^ 50 ≤ n)
  | .writer => false

def getOp (j : Json) : Except String CwOp := do
  match ← getStr j "op" with
  | "prepare" => return .prepare (← getNat j "n") (← getNat j "m")
  | "kind" => return .prepareKind (← getNat j "k")
  | "char" => return .char (← getNat j "c")
  | "str" => return .str (← getSeq j "s")
  | "sub" => return .sub (← getSeq j "s") (← getNat j "a") (← getNat j "b")
  | "ascii" => return .ascii (← getSeq j "s") (← getInt j "n")
  | "latin1" => return .latin1 (← getSeq j "s") (← getNat j "n")
  | "over" => return .setOverallocate (← getBool j "v")
  | "minlen" => return .setMinLength (← getNat j "n")
  | o => throw s!"bad op {o}"

/-- What the difftest can tell of an object's identity: the empty string, a `LATIN1` singleton
(a caller's one-character str below 256 is one too), one of the case's arguments, or new. -/
def tagOf (o : SObj) : String :=
  match o.origin with
  | .empty => "empty"
  | .latin1 => "latin1"
  | .arg => if o.chars.length = 1 ∧ o.chars.headD 0 < 256 then "latin1" else "arg"
  | .fresh => "fresh"

/-- `[PyUnicode_KIND, str.isascii()]` of an object. -/
def kindJ (o : SObj) : Json := Json.arr #[toJson (kindOf o.maxv), toJson (decide (o.maxv < 128))]

def stateJ (w : CW) : Json :=
  Json.arr #[toJson w.pos, toJson w.size, toJson w.kind, toJson w.maxchar, toJson w.readonly,
    toJson (match w.buffer with | none => "none" | some b => tagOf b)]

def objJ (o : SObj) : Json := Json.arr #[toJson o.chars, kindJ o, toJson (tagOf o)]

def startOf (j : Json) : Except String Start := do
  match ← getStr j "t" with
  | "init" => return .init
  | "create" => return .create (← getInt j "n")
  | o => throw s!"bad start {o}"

def runCore (st : Start) (ops : List CwOp) : Py Json := do
  let F := Bodies.real.link
  let w0 ← F.start diffAlloc st
  let rec go : CW → List CwOp → List Json × CW
    | w, [] => ([], w)
    | w, op :: t =>
      let (w', r) := F.step diffAlloc w op
      let (js, wf) := go w' t
      (Json.arr #[encPy (fun (_ : Unit) => Json.null) r, stateJ w'] :: js, wf)
  let (steps, wf) := go w0 ops
  let fin := (F.finish diffAlloc wf).2
  return Json.arr #[stateJ w0, Json.arr steps.toArray, encPy objJ fin]

def handler : Handler := fun fn j =>
  match fn with
  | "uw_core" => some do
    let ops ← (← (← field j "ops").getArr?).toList.mapM getOp
    return encPy (fun (x : Json) => x) (runCore (← startOf (← field j "start")) ops)
  | "uw_asciidec" => some do
    return encPy objJ (decodeAscii Bodies.real.link diffAlloc (← getSeq j "b") (← getStr j "h"))
  | _ => none

end PyLean.UnicodeObj.WriterCoreDiff
