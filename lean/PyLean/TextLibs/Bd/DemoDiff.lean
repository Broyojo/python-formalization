import PyLean.TextLibs.Bd.TracerDiff
import PyLean.TextLibs.Bd.DemoWrong

/-! `bd.demo` difftest cases, see difftest/textlibs_bdb.py -/

namespace PyLean.TextLibs.Bd.Demo

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli PyLean.TextLibs.Bd

/-- sys.stdout, what the files got, and what each write does to sys.stdout -/
structure F where
  std : Std
  out : List (Nat × T) := []
  script : List String := []
def rstd (s : String) : Std := if s = "lost" then .lost else if s = "none" then .none else if s = "other" then .file 2 else .file 1
def ioF : IO F :=
  { std := fun s => s.2.std
    wr := fun f t s =>
      let a := (s.2.script[s.2.out.length % (max 1 s.2.script.length)]?).getD ""
      let s1 : S F := (s.1, { s.2 with out := s.2.out ++ [(f, t)], std := if a = "" ∨ a = "raise" then s.2.std else rstd a })
      if a = "raise" then (.error (err "OSError" (cs "full")), s1) else (.ok (), s1) }
/-- `flt n` is the float n/2 -/
inductive V | int (n : Int) | flt (n : Int) | text (t : T) | nil | bad
def ofE {α β : Type} (e : Except E α) (s : β) : Except E α × β := (e, s)
def opsV : Ops F V :=
  { str := fun v => match v with
      | .int n => intS n
      | .flt n => pure' ((if n < 0 then cs "-" else []) ++ num (n.natAbs / 2) ++ (if n % 2 = 0 then cs ".0" else cs ".5"))
      | .text t => pure' t
      | .nil => pure' (cs "None")
      | .bad => fun s => (.error (err "KeyError" (cs "str")), s)
    int := .int
    bin := fun op v b s => match op, b with
      | .mul, .int k => (match v with
        | .int n => (.ok (.int (n * k)), s)
        | .text t => (.ok (.text (List.replicate k.toNat t).flatten), s)
        | .bad => (.ok .bad, s)
        | .nil | .flt _ => (.error (err "TypeError" (cs "unsupported operand type(s) for *: 'NoneType' and 'int'")), s))
      | .truediv, .int 2 => (match v with
        | .int n => if n.natAbs ≥ 2 ^ 1025 then (.error (err "OverflowError" (cs "integer division result too large for a float")), s) else (.ok (.flt n), s)
        | .text _ => (.error (err "TypeError" (cs "unsupported operand type(s) for /: 'str' and 'int'")), s)
        | .bad => (.error (err "TypeError" (cs "unsupported operand type(s) for /: 'NoText' and 'int'")), s)
        | _ => (.error (err "TypeError" (cs "unsupported operand type(s) for /: 'NoneType' and 'int'")), s))
      | _, _ => (.error (err "NOT ASKED" []), s) }
def rv (j : Json) : Except String V := do match ← (← Dom.ix j 0).getStr? with
  | "int" => return .int (← ri (← Dom.ix j 1))
  | "text" => return .text (← rt (← Dom.ix j 1))
  | "bad" => return .bad
  | _ => return .nil
def jres {α : Type} (g : α → Json) (r : Res F α) : List Json := [match r.1 with | .ok v => g v | .error e => je e, jl (r.2.2.out.map fun p => jl [jn p.1, jt p.2]), toJson (match r.2.2.std with | .lost => "lost" | .none => "none" | .file 1 => "file" | .file _ => "other")]
def dgetT (l : List (T × List T)) (f : T) : List T := (dget f l).getD []
def runDemo (j : Json) : Except String Json := do
  let ok (l : List Json) : Json := Json.mkObj [("ok", jl l)]
  let op ← (← field j "op").getStr?
  let fs : Except String F := do return { std := rstd (← (← field j "std").getStr?), script := ← rl (·.getStr?) (← field j "script") }
  let unit : Unit → Json := fun _ => .null
  match op with
  | "bpprint" =>
    let a ← field j "bp"; let i (k : Nat) := Dom.ix a k
    let b : BP := { file := ← rt (← i 0), line := ← ri (← i 1), temp := ← rb (← i 2), cond := ← ro rt (← i 3), func := ← ro rt (← i 4), enabled := ← rb (← i 5), ignore := ← ri (← i 6), hits := (← ri (← i 7)).toNat, number := (← ri (← i 8)).toNat }
    let out ← ro rn (← field j "out")
    return ok (jres unit (bpprint ioF b out ({ fr := fun _ => { line := 0, code := ⟨[], [], 0, false, []⟩ } }, ← fs)))
  | "foo" => return ok (jres unit (foo ioF opsV (← rv (← field j "arg")) ({}, ← fs)))
  | "bar" => return ok (jres (fun v => match (opsV.str v ({}, { std := .none })).1 with | .ok t => jt t | _ => .null) (bar ioF opsV (← rv (← field j "arg")) ({}, ← fs)))
  | "tdb" =>
    let files ← rl (fun p => do return (← rt (← Dom.ix p 0), ← rl rt (← Dom.ix p 1))) (← field j "files")
    let name ← rt (← field j "name"); let file ← rt (← field j "file"); let line ← ri (← field j "line")
    let w : W := { fr := fun _ => { line := line, code := ⟨file, name, 1, false, []⟩ }, cwd := ← rt (← field j "cwd"), files := dgetT files, breaks := if ← rb (← field j "breaks") then [(cs "/q", [1])] else [], on := some .dispatch, quitting := true }
    let a := opsV.str (← rv (← field j "arg"))
    let s : S F := (w, ← fs)
    let r := match ← (← field j "meth").getStr? with
      | "call" => userCall ioF 0 a s | "line" => userLine ioF 0 s | "return" => userReturn ioF a s | _ => userException ioF none a s
    return ok (jres unit r ++ [jl [toJson r.2.1.quitting, ji r.2.1.stopl, jm r.2.1.on, jl (r.2.1.cache.map fun p => jl [jt p.1, jt p.2])]])
  | "set_trace" =>
    let bps ← rl (fun p => do return (← rt (← Dom.ix p 0), ← ri (← Dom.ix p 1))) (← field j "bps")
    let frames ← rl (fun p => do return (← rb (← Dom.ix p 0), ← rb (← Dom.ix p 1), ← rb (← Dom.ix p 2))) (← field j "frames")
    let n := frames.length
    let w : W := { quitting := true, stopl := 7, fr := fun i => let (t, l, o) := frames.getD (n - 1 - i) (false, true, false); { back := if 0 < i then some (i - 1) else none, line := 1, code := ⟨[], [], 0, false, []⟩, trace := t, lns := l, ops := o } }
    let w := bps.foldl (fun w p => (mkBp p.1 p.2 false none none w).2) w
    let (r, w) := modSetTrace (n - 1) w
    let ix := fun (o : Option Nat) => jo (fun i => jn (n - 1 - i)) o
    return ok [match r with | .ok () => .null | .error e => je e, jl (w.breaks.map fun p => jl [jt p.1, jl (p.2.map ji)]), jl [ix w.bot, ix w.stopf, ix w.retf, ji w.stopl, toJson w.quitting, ix w.cmdf, jo ji w.cmdl, toJson w.opcodes, ix w.enter, jm w.on],
      jl ((List.range n).map fun i => let f := w.fr (n - 1 - i); jl [toJson f.trace, toJson f.lns, toJson f.ops]), jl (w.saved.map fun p => jl [ix (some p.1), toJson p.2.1, toJson p.2.2])]
  | "test" =>
    let files ← rl (fun p => do return (← rt (← Dom.ix p 0), ← rl rt (← Dom.ix p 1))) (← field j "files")
    let evs ← rl (fun p => do
      let a (i : Nat) := Dom.ix p i
      let chain ← rl rn (← a 1); let fr ← rframe (← a 2)
      return (← (← a 0).getStr?, chain, fr, ← rt (← a 3))) (← field j "events")
    -- The text that is printed is kept as the lines of a file "<out>".
    let k := cs "<out>"
    let putT := fun (t : T) (w : W) => { w with files := fun f => if f = k then w.files k ++ [t] else w.files f }
    let d := dbg true fun _ w => (.ok (), w)
    let tell := fun (u : User F) (c : Call) (w : W) =>
      let s : S F := (w, { std := .file 1 })
      let r := match c with | .call f a => u.call f (pure' (a.getD (cs "None"))) s | .line f => u.line f s | .ret _ v => u.ret (pure' v) s | .exc _ e => u.exc none (pure' e.cls) s | _ => (.ok (), s)
      putT (r.2.2.out.flatMap (·.2)) r.2.1
    let prog : User F → Nat → Nat → W → R Nat := fun u _ _ w => evs.foldl (fun (r : R Nat) p => bnd r fun _ w =>
      let (e, chain, x, v) := p
      if e = "text" then (.ok 0, putT v w) else
      let w := (chain.zip (chain.drop 1 |>.map some |>.concat none)).foldl (fun w q => w.setFr q.1 fun y => { y with back := q.2 }) w
      let f := chain.headD 0
      let w := w.setFr f fun y => { y with line := x.line, code := x.code, mod := x.mod }
      let n := w.log.length
      bnd (traceDispatch d f (match e with | "call" => .call none | "line" => .line | "return" => .ret v | _ => .other) w) fun _ w => (.ok 0, (w.log.drop n).foldl (fun w c => tell u c w) w)) (.ok 0, w)
    let (r, w) := test ioF (fun t u => if t = cs "import bdb; bdb.foo(10)" then .code (prog u) else .bad (err "SyntaxError" t)) { files := dgetT files, cwd := ← rt (← field j "cwd") }
    return ok [match r with | .ok () => .null | .error e => je e, jt (w.files k).flatten, jm w.on]
  | x => throw x
def run (f : String) (j : Json) : Except String Json := if f = "bd.demo" then runDemo j else Tr.run f j
end PyLean.TextLibs.Bd.Demo
