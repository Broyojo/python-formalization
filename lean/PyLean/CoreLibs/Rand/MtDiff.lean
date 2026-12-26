import PyLean.CoreLibs.Rand.ParseArgsDiff
import PyLean.CoreLibs.Rand.Diff
import PyLean.CoreLibs.Rand.MtObjects

/-! Difftest of the entry points of `Modules/_randommodule.c` on scripted objects (`MtObjects.lean`), for cases with
`"fn": "rand.obj"`, made and run by difftest/corelibs_rand_obj.py. A script is what a `__hash__` or an `__index__` does: a
line in a log, `draw` words from the same generator, a new seed for it, and then its result or exception. The outcome, the
log and the state of the generator are compared. Entropy, clocks and pid are not reached: no case seeds with `None`. -/

namespace PyLean.CoreLibs.Rand

open Lean PyLean PyLean.Diff
open PyLean.MathInt (Eff IdxRet)

abbrev OS := State × List String

def objNote (t : String) : Eff OS Unit := fun s => (.ok (), (s.1, t :: s.2))

def objWorld (werr : Bool) : RWorld (List String) where
  urandom := fun s => (.error (.named "<entropy>" ""), s)
  time := fun s => (.error (.named "<clock>" ""), s)
  monotonic := fun s => (.error (.named "<clock>" ""), s)
  pid _ := 0
  malloc n _ := podMalloc n
  warn t := if werr then Eff.throw (.named "DeprecationWarning" t) else objNote ("warn " ++ t)

def objExc (c m : String) : PyExc :=
  match c with
  | "ValueError" => .valueError m
  | "TypeError" => .typeError m
  | "OverflowError" => .overflowError m
  | c => .named c m

/-- The side effects of a script, then its exception or `ret`. -/
def script {α : Type} (name : String) (j : Json) (ret : Json → Except String α) : Except String (Eff OS α) := do
  let draw ← getNat j "draw"
  let seed ← match j.getObjVal? "reseed" with
    | .ok v => some <$> decInt v
    | .error _ => pure none
  let act : Eff OS Unit := do
    objNote name
    writeSelf (advance draw)
    match seed with
    | some n => seedChunks (objWorld false) n.natAbs
    | none => pure ()
  match j.getObjVal? "exc" with
  | .ok e => do
    let a ← e.getArr?
    let e := objExc (← (a.getD 0 .null).getStr?) (← (a.getD 1 .null).getStr?)
    return do act; Eff.throw e
  | .error _ => do
    let r ← ret (← field j "ret")
    return do act; pure r

def decIdxRet (j : Json) : Except String IdxRet :=
  match j.getObjVal? "i", j.getObjVal? "s", j.getObjVal? "o" with
  | .ok n, _, _ => return .int (← decInt n)
  | _, .ok n, _ => return .sub "m.ISub" (← decInt n)
  | _, _, .ok t => return .other (← t.getStr?)
  | _, _, _ => throw "bad result of __index__"

def decObj (j : Json) : Except String (PObj OS) :=
  match j.getObjVal? "i", j.getObjVal? "s", j.getObjVal? "o", j.getObjVal? "x" with
  | .ok n, _, _, _ => return .int (← decInt n)
  | _, .ok n, _, _ => return .sub "m.ISub" (← decInt n)
  | _, _, .ok t, _ => return .noIndex (← t.getStr?)
  | _, _, _, .ok x => return .index "m.Index" (← script "index" x decIdxRet)
  | _, _, _, _ => return .none

def decSeed (j : Json) : Except String (SArg OS) :=
  match j.getObjVal? "i", j.getObjVal? "s", j.getObjVal? "h" with
  | .ok n, _, _ => return .int (← decInt n)
  | _, .ok n, _ => return .sub (← decInt n)
  | _, _, .ok x => return .other (← script "hash" x decInt)
  | _, _, _ => throw "bad seed"

def runObj (j : Json) : Except String Json := do
  let s : OS := (mkState (← getInt j "seed") (← getNat j "burn"), [])
  let W := objWorld (← getBool j "werr")
  let out {α : Type} (e : α → Json) (r : Py α × OS) : Except String Json := do
    return Json.mkObj [("ok", Json.arr #[← enc e r.1 r.2.1, toJson r.2.2.reverse])]
  let unit : Unit → Json := fun _ => .null
  match ← getStr j "m" with
  | "seed" => out unit (seedMethodE W (← (← getArr j "args").mapM decSeed) s)
  | "init" => out unit (initE W (← getBool j "own") (← getNat j "nkw") (← (← getArr j "args").mapM decSeed) s)
  | "bits" => out encNat (getrandbitsE W (← decObj (← field j "k")) s)
  | "random" =>
    let r := randomF64 s.1
    out encF (.ok r.1, (r.2, s.2))
  | "set" =>
    if ← getBool j "list" then return ← out unit (setstateE W .notTuple s)
    let base ← getArr j "words"
    let base ← base.mapM decInt
    let n ← getNat j "len"
    let xs : List (PObj OS) := (List.range n).map fun i => .int (base.getD (i % base.length) 0)
    let xs ← (← getArr j "put").foldlM (init := xs) fun xs p => do
      let a ← p.getArr?
      return xs.set (← (a.getD 0 .null).getNat?) (← decObj (a.getD 1 .null))
    out unit (setstateE W (.tuple xs) s)
  | m => throw s!"unknown entry point {m}"

def handler : Handler := fun fn j => Cli.runCli fn j <|> some (if fn = "obj" then runObj j else run fn j)

end PyLean.CoreLibs.Rand
