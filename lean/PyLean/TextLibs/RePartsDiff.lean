import PyLean.DiffCore
import PyLean.TextLibs.ReInfoExact
import PyLean.TextLibs.RePrefixDiff

/-! `re.parts` difftest cases: one helper of `Lib/re/_compiler.py` called by itself, on arguments that `re.compile` need not
make; `RePartsArea` in `difftest/textlibs_diff.py`. -/

namespace PyLean.TextLibs.Re

open Lean PyLean PyLean.Diff

def natArr (j : Json) : Except String (List Nat) := do (← j.getArr?).toList.mapM Json.getNat?

/-- An item: `["l", c]`, `["r", lo, hi]`, `["u", lo, hi]`, `["n"]`, `["s", words]`, `["b", words]`, `["c", value, name]` and
`["o", value, name]`. -/
def decXItem (j : Json) : Except String XItem := do
  let a := (← j.getArr?)
  let at_ (i : Nat) : Json := a.getD i Json.null
  match ← (at_ 0).getStr? with
  | "l" => return .lit (← (at_ 1).getNat?)
  | "r" => return .rng (← (at_ 1).getNat?) (← (at_ 2).getNat?)
  | "u" => return .rngUni (← (at_ 1).getNat?) (← (at_ 2).getNat?)
  | "s" => return .charset (← natArr (at_ 1))
  | "b" => return .big (← natArr (at_ 1))
  | "c" => return .cat (← (at_ 1).getNat?) (← (at_ 2).getStr?)
  | "o" => return .other (← (at_ 1).getNat?) (← (at_ 2).getStr?)
  | _ => return .neg

def toCItem : XItem → Except String CItem
  | .lit c => pure (.lit c)
  | .rng a b => pure (.rng a b)
  | .rngUni a b => pure (.rngUni a b)
  | .neg => pure .neg
  | .charset d => pure (.charset d)
  | .big d => pure (.big d)
  | .cat _ n => do return .cat (← catOfName n)
  | .other _ n => throw s!"item {n}"

def encXItem : XItem → Json
  | .lit c => Json.arr #["l", toJson c]
  | .rng a b => Json.arr #["r", toJson a, toJson b]
  | .rngUni a b => Json.arr #["u", toJson a, toJson b]
  | .neg => Json.arr #["n"]
  | .charset d => Json.arr #["s", toJson d]
  | .big d => Json.arr #["b", toJson d]
  | .cat c n => Json.arr #["c", toJson c, toJson n]
  | .other c n => Json.arr #["o", toJson c, toJson n]

/-- `null`; `"ascii"` or `"unicode"`, the functions of `_sre`; or tables: `fixup` and `fixes` as pairs, and the cased ones. -/
def decCase (j : Json) : Except String (Option CaseFns) := do
  match j with
  | .null => return none
  | .str "ascii" => return caseFor FLAG_IGNORECASE
  | .str _ => return caseFor (FLAG_IGNORECASE ||| FLAG_UNICODE)
  | _ =>
    let low ← (← (← field j "low").getArr?).toList.mapM natArr
    let cased ← natArr (← field j "cased")
    let fixes ← (← (← field j "fixes").getArr?).toList.mapM natArr
    return some
      { iscased := fun c => cased.contains c
        tolower := fun c => ((low.find? fun p => p.head? = some c).bind (·[1]?)).getD c
        fixes := fixes.map fun p => (p.headD 0, p.tail) }

/-- The outcome with the list `code` as it is left. -/
def encCode (r : Py Unit × List Nat) : Json :=
  Json.mkObj [("ok", Json.arr #[toJson r.2, match r.1 with
    | .ok _ => Json.null
    | .error e => Json.arr #[toJson e.className, toJson e.message]])]

def runParts (j : Json) : Except String Json := do
  match ← getStr j "kind" with
  | "combine" =>
    return Json.mkObj [("ok", toJson (combineFlagsE (← getInt j "f") (← getInt j "a") (← getInt j "d") (← getInt j "t")))]
  | "bitmap" => return encPy toJson (mkBitmapE (← natArr (← field j "bits")) (← getInt j "cb"))
  | "codes" => return encPy toJson (bytesToCodesE (← natArr (← field j "b")))
  | "charset" =>
    let items ← (← (← field j "items").getArr?).toList.mapM decXItem
    return encCode (compileCharsetE items (← getNat j "flags") (← natArr (← field j "code")))
  | "optimize" =>
    let items ← (← (← field j "items").getArr?).toList.mapM fun x => do toCItem (← decXItem x)
    let (r, h) := optimizeCharset items (← decCase (← field j "case"))
    return Json.mkObj [("ok", Json.arr #[Json.arr (r.map fun x => encXItem (ofCItem x)).toArray, toJson h])]
  | "simple" => return Json.mkObj [("ok", toJson (simple (← decNodes (← field j "tree"))))]
  | "info" =>
    return encCode (compileInfoE (← getNat j "lo", ← getNat j "hi") (← decNodes (← field j "tree")) (← getNat j "flags")
      (← natArr (← field j "code")))
  | k => throw s!"kind {k}"

end PyLean.TextLibs.Re
