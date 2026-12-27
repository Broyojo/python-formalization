import PyLean.CoreLibs.InspectMod.ObjDiff
import PyLean.CoreLibs.InspectMod.Whole

/-! Difftest of Whole.lean, difftest/corelibs_inspect_whole_diff.py. 10 is the function, 11 a method of it with the object 77, 12 a partial object of it, 20 what it wraps, 5 an int. -/

namespace PyLean.CoreLibs.InspectMod

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli

def decKind (s : String) (o : Nat) (c : Cls) : Bool := match c with
  | .function => o = 20 ∨ o = 10 ∧ s ≠ "duck"
  | .method => o = 11
  | .code => o = 19
  | .str => o = 28 | .tuple => o = 29 | .dict => o = 30
  | _ => false
def getW (s : String) (l : List (String × Nat)) (o : Nat) (n : String) : OM Nat := do
  if s = "duck" ∧ o = 10 ∨ o = 18 then note s!"get {o} {n}"
  match (if o = 11 then (if n = "__func__" then some 10 else if n = "__self__" then some 77 else if n = "__name__" then l.lookup n else none) else if o = 12 then (if n = "func" then some 10 else none) else l.lookup n) with
  | some v => pure v
  | none => attrErr
def wholeHandler (fn : String) (j : Json) : Option (Except String Json) :=
  if fn ≠ "whole" then none else some do
    let what ← getStr j "what"; let s ← getStr j "kind"
    let l ← decAttrs (← field j "attrs")
    let obj ← getNat j "obj"
    let raises ← getStr j "raise"
    let st ← decSt j
    let ps ← decPs j "ps"; let ret ← optNat (← field j "ret")
    let on (o : Option Nat) : String := match o with | none => "None" | some n => toString n
    let nn : Nat → String := fun n => if n = 0 then "None" else if n = 1 then "False" else toString n
    let G : Fam Tape.St Nat := fun o => { QT [] [] false with
      isinst := fun o c => pure (decKind s o c)
      callable := fun o => o ≠ 5
      repr := fun o => pure (cs (if o = 5 then "5" else s!"<{o}>"))
      get := getW s l
      unwrapM := fun o => pure (if s = "wrapper" ∧ o = 10 then 20 else o)
      isSig := fun _ => pure false
      isPm := fun _ => pure false
      isPartial := fun o => pure (o = 12)
      partial_ := fun g _ => pure g
      fromFunction := fun f => do
        if what ≠ "call" then note s!"function {f} {o.cls} {o.skip} {nn o.globals} {nn o.locals} {nn o.evalStr} {nn o.fmt}"
        if raises = "ValueError" then err "ValueError" (cs "x") else if raises = "own" then raise (.user 5) else pure 600
      bound := fun g => do note s!"bound {g}"; pure 601 }
    let F : Full0 Nat := ⟨1, 2, 3, fun e => match e with | .user _ => false | _ => true, fun _ => ⟨ps, ret⟩⟩
    let ask : AskI Nat := ⟨obj, ← getBool j "follow", ← getNat j "globals", ← getNat j "locals", ← getNat j "eval", ← getNat j "fmt"⟩
    let cls ← getNat j "cls"
    let args ← decL (·.getNat?) (← field j "args"); let kw ← decKw (← field j "kw")
    let names ← decL dec (← field j "names")
    let codeV : Code := ⟨names, ← getNat j "nargs", ← getNat j "nkw", ← getBool j "va", ← getBool j "vk"⟩
    let encFull (g : Full Nat) : Json := .arr #[encStrs g.args, encOS g.varargs, encOS g.varkw, nums g.defaults, encStrs g.kwonly, encKw g.kwdefaults, encKw g.anns]
    let encS (s : Sig Nat) : Json := .arr #[.arr (s.params.map fun p => encSlots p.slots).toArray, encO s.ret]
    let n : Nat → Json := fun (n : Nat) => n
    let out ← match what with
      | "from" => pure (run st (fromCallableO G 9 (cls, ask)) n)
      | "signature" => pure (run st (signatureO G 3 9 ask) n)
      | "full" => pure (run st (getfullargspecO G F 0 9 (obj, ask.fmt)) encFull)
      | "call" => pure (run st (getcallargsO G F 0 9 (G ⟨false, 0, 0, 0, 0, 0⟩).toI (fun _ => cs "f") ⟨obj, args, kw⟩) encArgs)
      | "values" => pure (run st (getargvaluesO { (G ⟨false, 0, 0, 0, 0, 0⟩).toI with isinst := fun o c => pure (o = 19 ∧ c = .code) } (fun _ => codeV) 18) fun g => .arr #[encStrs g.1.1, encOS g.1.2.1, encOS g.1.2.2, n g.2])
      | _ => do
        let anns ← decKw (← field j "anns"); let ds ← decL (·.getNat?) (← field j "d"); let kds ← decKw (← field j "kwd")
        let W : FQ1 Tape.St Nat := { (G ⟨false, 0, 0, 0, 0, 0⟩).toI with
          truth := fun o => pure (o ≠ 0 ∧ (o ≠ 29 ∨ ds ≠ []))
          fromStr := fun c f t k => do note s!"fromstr {c} {f} {t} {k}"; pure 602
          codeOf := fun _ => do pure (codeV, ← (getNat j "npos").toOption.elim (err "bad" []) pure)
          anns := fun f g l e m => do note s!"annotations {f} {nn g} {nn l} {nn e} {nn m}"; pure anns
          seq := fun _ => pure ds
          dict := fun _ => pure kds }
        pure (run st (fromFunctionO W (obj, ⟨← getBool j "skip", ask.globals, ask.locals, ask.evalStr, ask.fmt, cls⟩)) fun r => match r with | .given u => u | .new c g => .arr #[n c, encS g])
    return Json.mkObj [("ok", out)]
end PyLean.CoreLibs.InspectMod
