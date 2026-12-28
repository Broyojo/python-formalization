import PyLean.CoreLibs.PstatsMod.LoadDiff
import PyLean.CoreLibs.LsprofMod.Module

/-! `lsprof.*` cases, see difftest/corelibs_lsprof.py. -/

namespace PyLean.CoreLibs.LsprofMod
open Lean PyLean.Diff PyLean.Binary64 PyLean.CoreLibs.PstatsMod

/-- What happened; what the next steps of sys.monitoring raise; what the next calls of a timer do: (answer, calls into the profiler from the timer, calls from the unraisable hook); whether sys.monitoring is gone -/
structure Wo where
  log : Array Json := #[]
  script : List (Option Nat) := []
  answers : List (Ans × List Json × List Json) := []
  hook : List Json := []
  lost : Bool := false
def Wo.op (e : Array Json) (w : Wo) : Option Exc × Wo :=
  let w := { w with log := w.log.push (.arr e) }
  match w.script with
  | some n :: s => (some (.ext n), { w with script := s })
  | none :: s => (none, { w with script := s })
  | [] => (none, w)
def jans (j : Json) : J Ans := do match ← jl j with
  | [k, v] => match k with
    | "e" => return .raised (.ext (← v.getNat?)) | "i" => return .int (← ji v) | "f" => return .float (F64.ofBits (← v.getNat?)) | "x" => return .index (.ok (← ji v)) | "xe" => return .index (.error (.ext (← v.getNat?)))
    | "xt" => return .index (.error (← jtold v)) | "o" => return .other (← jt v) | _ => throw "ans"
  | [k, ty, v] => if k == "l" then return .asFloat (← jt ty) (.ok (F64.ofBits (← v.getNat?))) else return .asFloat (← jt ty) (.error (.ext (← v.getNat?)))
  | _ => throw "ans"
def jcfn (j : Json) : J CFn := do match ← jl j with
  | [ml, n, s, m] =>
    let s ← (do match s with | .null => return none | .arr #[] => return some none | .arr #[.null] => return some (some (.error (.ext 0))) | .arr #[t] => return some (some (.ok (← jt t))) | _ => throw "self")
    let m ← (do match ← jl m with | [] => return ModRef.none | [k] => if k == "o" then return .other else return .module (.error (.ext 0)) | [k, v] => if k == "s" then return .str (← jt v) else return .module (.ok (← jt v)) | _ => throw "module")
    return ⟨← ml.getNat?, ← jt n, s, m⟩
  | _ => throw "cfn"
def jcallable (j : Json) : J Callable := do match ← jl j with
  | [k, f] => if k == "c" then return .cfunc (← jcfn f) else return .descr (← jopt jcfn f)
  | _ => return .other
def world0 : World Wo where
  clock w := (0, w)
  timer _ p w := (.int 0, p.flags, w)
  unraisable _ _ p w := (p.flags, w)
  monitoring w := if w.lost then (some (runtime "lost sys.monitoring"), w) else (none, w)
  mon m w := match m with
    | .use t n => w.op #["use", toJson t, pt n] | .attr n => w.op #["attr", pt n] | .set t e => w.op #["set", toJson t, toJson e] | .free t => w.op #["free", toJson t]
    | .register t e c => w.op #["register", toJson t, toJson e, (match c with | some n => pt n | none => .null)]
  missing w := match w.op #["MISSING"] with | (some e, w) => (.error e, w) | (none, w) => (.ok 0, w)
def pf (x : F64) : Json := if x.isNaN then "nan" else toJson x.bits
def puser : User → Json | .code n => .arr #["c", toJson n] | .text t => .arr #["t", pt t]
def sorted (l : List Json) : Json := .arr ((l.map fun j => (j.compress, j)).toArray.qsort (fun a b => a.1 < b.1) |>.map (·.2))
/-- Without a scripted timer the times are the clock's; they are not compared. -/
def pstat (times : Bool) (s : Stat) : Json :=
  let t (x : F64) : Json := if times then pf x else .null
  .arr #[puser s.user, toJson s.count, toJson s.recs, t s.total, t s.inline, match s.calls with | none => .null | some l => sorted (l.map fun s => .arr #[puser s.user, toJson s.count, toJson s.recs, t s.total, t s.inline])]
/-- One call on the profiler -/
def call (W : World Wo) (times : Bool) (op : Json) (p : Prof) (w : Wo) : J (Json × Prof × Wo) := do
  let f ← getStr op "op"
  let done (r : R Unit × Prof × Wo) : J (Json × Prof × Wo) := return (pres unit r.1, r.2)
  match f with
  | "start" => done (pyStart W p (← getNat op "code") w)
  | "throw" => done (pyThrow W p (← getNat op "code") w)
  | "return" => done (pyReturn W p (← getNat op "code") w)
  | "ccall" => done (cCall W p (← jcallable (← field op "f")) (← getNat op "arg") w)
  | "creturn" => done (cReturn W p (← jcallable (← field op "f")) (← getNat op "arg") w)
  | "getstats" => let r := getstats p; return (pres (fun l => sorted (l.map (pstat times))) r.1, r.2, w)
  | "enable" => match ← jl (← field op "args") with
    | [] => done (enable W p (w := w)) | [a, b] => done (enable W p (← a.getBool?) (← b.getBool?) w) | _ => throw "enable"
  | "disable" => done (disable W p w)
  | "clear" => let r := clear p; done (r.1, r.2, w)
  | "init" => match ← jl (← field op "args") with
    | [] => done (init W p (w := w))
    | [t, u, a, b] => done (init W p (← jopt (·.getNat?) t) (F64.ofBits (← u.getNat?)) (← a.getBool?) (← b.getBool?) w)
    | _ => throw "init"
  | "lose" => return (.null, p, { w with lost := true })
  | "find" => return (.null, p, { w with lost := false })
  | "nomem" => return (.null, { p with flags := { p.flags with nomem := true } }, w)
  | _ => throw f
/-- The calls that a timer or the hook makes on the profiler `p` that they find -/
def inner (ops : List Json) (p : Prof) (w : Wo) : Flags × Wo := ops.foldl (fun (fl, w) op => match call world0 false op { p with flags := fl } w with
  | .ok (a, p, w) => (p.flags, { w with log := w.log.push (.arr #["inner", a]) })
  | .error e => (fl, { w with log := w.log.push (.str e) })) (p.flags, w)
def world : World Wo := { world0 with
  timer := fun id p w =>
    let w := { w with log := w.log.push (.arr #["timer", toJson id]) }
    match w.answers with
    | (a, ops, hook) :: l => let r := inner ops p { w with answers := l, hook := hook }; (a, r.1, r.2)
    | [] => (.int 0, p.flags, { w with hook := [] })
  unraisable := fun id e p w => inner w.hook p { w with log := w.log.push (.arr #["unraisable", toJson id, pexc e]) } }
def handler : Handler := fun fn j => some do
  match fn with
  | "module" =>
    let T : Types (List TypeSpec) := ⟨fun s w => (.ok w.length, w ++ [s]), fun _ w => (none, w)⟩
    let r := exec T {} []
    let show' : TypeSpec → Json
      | .spec n d ms b g i => .arr #[pt n, pt d, .arr (ms.map pt).toArray, .bool b, .bool g, .bool i]
      | .seq n d fs k => .arr #[pt n, (match d with | some d => pt d | none => .null), .arr (fs.map fun x => .arr #[pt x.1, pt x.2]).toArray, toJson k]
    let st := (getState r.2.1).1
    return Json.mkObj [("ok", .arr #[.arr (r.2.2.map show').toArray, toJson [st.profiler, st.entry, st.subentry], pt pyInit.name, pt pyInit.doc, .arr (pyInit.methods.map pt).toArray])]
  | "calls" =>
    let answers ← (← jl (← field j "answers")).mapM fun a => do match ← jl a with | [a, b, c] => return (← jans a, ← jl b, ← jl c) | _ => throw "answers"
    let times ← getBool j "times"
    let mut p : Prof := {}
    let mut w : Wo := { answers := answers, script := ← (← jl (← field j "script")).mapM (jopt (·.getNat?)) }
    let mut out : Array Json := #[]
    for op in ← jl (← field j "ops") do
      let (a, p', w') ← call world times op p w
      out := out.push a; p := p'; w := w'
    if let .ok e := j.getObjVal? "end" then
      let bad ← jopt (·.getNat?) e
      let G : Gone Wo := ⟨fun w => (bad.map .ext, { w with log := w.log.push (.arr #["setprofile"]) }), fun e w => { w with log := w.log.push (.arr #["destroying", pexc e]) }⟩
      w := dealloc world G p w
    return Json.mkObj [("ok", .arr #[.arr out, .arr w.log])]
  | _ => throw fn
end PyLean.CoreLibs.LsprofMod
