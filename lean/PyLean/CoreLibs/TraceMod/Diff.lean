import PyLean.CoreLibs.ProfMod.Diff
import PyLean.CoreLibs.TraceMod.Model
import PyLean.CoreLibs.TraceMod.HookDiff

/-! `trace.*` cases, see difftest/corelibs_trace.py. -/

namespace PyLean.CoreLibs.TraceMod
open Lean PyLean.Diff PyLean.CoreLibs.PstatsMod

def jpairs {A : Type} (f : Json → J A) (j : Json) : J (Dict A Int) := do (← jl j).mapM fun p => do return (← f (← p.getArrVal? 0), ← (← p.getArrVal? 1).getInt?)
def ppairs {A : Type} (f : A → Json) (d : Dict A Int) : Json := .arr (d.map fun p => .arr #[f p.1, toJson p.2]).toArray
def jint? (j : Json) : J (Option Int) := match j with | .null => return none | j => do return some (← j.getInt?)
def pint? : Option Int → Json | none => .null | some n => toJson n
def jres (j : Json) : J (Results Txt Txt Txt) := do return ⟨← jpairs jt (← j.getArrVal? 0), ← jpairs jt (← j.getArrVal? 1), ← jpairs jt (← j.getArrVal? 2)⟩
/-- A code object is [lines, constants]. -/
partial def jconst (j : Json) : J Const := do match j with
  | .null => return .other
  | j => return .code (← (← jl (← j.getArrVal? 0)).mapM jint?) (← (← jl (← j.getArrVal? 1)).mapM jconst)
def pnames : Names → Json | .given n => toJson n | .newGlobals => "g" | .newLocals => "l"
def phook : Option Global → Json | none => .null | some .lt => "globaltrace_lt" | some .countfuncs => "globaltrace_countfuncs" | some .trackcallers => "globaltrace_trackcallers"
def jhook (j : Json) : J (Option Global) := do match j with
  | .null => return none | j => match ← j.getStr? with | "globaltrace_lt" => return some .lt | "globaltrace_countfuncs" => return some .countfuncs | _ => return some .trackcallers
def runTrace (fn : String) (j : Json) : J Json := do
  let g := field j
  let ok (l : List Json) : J Json := return Json.mkObj [("ok", .arr l.toArray)]
  match fn with
  | "names" =>
    let mut s : Ignore := ⟨← (← jl (← g "mods")).mapM jt, ← (← jl (← g "dirs")).mapM jt, [(tx "<string>", 1)]⟩
    let mut out : Array Json := #[]
    for q in ← jl (← g "asks") do
      let (r, s') := names s (← jopt jt (← q.getArrVal? 0)) (← jt (← q.getArrVal? 1))
      s := s'; out := out.push (.arr #[toJson r, ppairs pt s.known])
    ok [.arr out]
  | "ignored" => ok [.bool (isIgnored (← jt (← g "name")))]
  | "update" =>
    let a ← jres (← g "a")
    let b : Results Txt Txt Txt ← (match ← g "b" with | .null => pure a | b => jres b)
    let r := update a b
    ok [ppairs pt r.counts, ppairs pt r.called, ppairs pt r.callers]
  | "lines" =>
    let strs ← (← jl (← g "strs")).mapM jint?
    match ← jconst (← g "code") with
    | .other => throw "code"
    | .code l c => ok [ppairs pint? (linesOf l strs), ppairs pint? (findLines l c strs)]
  | "count" =>
    let d ← jpairs (fun p => do return (← jt (← p.getArrVal? 0), ← (← p.getArrVal? 1).getInt?)) (← g "counts")
    let r := localCount 0 d (← jt (← g "why")) (← jt (← g "file")) (← getInt j "line")
    ok [toJson r.1, ppairs (fun k => .arr #[pt k.1, toJson k.2]) r.2]
  | "run" =>
    let opt (k : String) : J (Option Exc) := do match ← g k with | .null => return none | n => return some (.ext (← n.getNat?))
    let t1 ← opt "t1"; let t0 ← opt "t0"; let s1 ← opt "s1"; let s0 ← opt "s0"; let x ← opt "x"
    let W : World (List Json) := {
      thread := fun b w => (if b.isSome then t1 else t0, w ++ [.arr #["thread", phook b]]), sys := fun b w => (if b.isSome then s1 else s0, w ++ [.arr #["sys", phook b]])
      exec := fun c g l w => (match x with | some e => .error e | none => .ok (), w ++ [.arr #["exec", pt c, pnames g, pnames l]])
      call := fun n a k w => (match x with | some e => .error e | none => .ok (.obj (n + 100)), w ++ [ProfMod.pargs n a k]), main := 0 }
    let n ← jhook (← g "hook")
    let cmd ← jt (← g "cmd")
    match ← getStr j "which" with
    | "run" => let r := run W n cmd []; ok [pres ProfMod.pref r.1, .arr r.2.toArray]
    | "runctx" => let r := runctx W n cmd (← jopt (·.getNat?) (← g "g")) (← jopt (·.getNat?) (← g "l")) []; ok [pres ProfMod.pref r.1, .arr r.2.toArray]
    | _ => let (a, k) ← ProfMod.jargs j; let r := runfunc W n 3 a k []; ok [pres ProfMod.pref r.1, .arr r.2.toArray]
  | _ => runFiles fn j
def handler : Handler := fun fn j => some (runTrace fn j)
end PyLean.CoreLibs.TraceMod
