import PyLean.TextLibs.Bd.Diff
import PyLean.TextLibs.Bd.TracerWrong

/-! `bd.tracer`, `bd.monitor`, `bd.backend` difftest cases, see difftest/textlibs_bdb.py -/

namespace PyLean.TextLibs.Bd.Tr

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli PyLean.TextLibs.Bd

def names : List (String × Ev) := [("PY_START", .start), ("PY_RESUME", .resume), ("PY_THROW", .throw), ("LINE", .line), ("JUMP", .jump), ("PY_RETURN", .ret), ("PY_YIELD", .yield), ("PY_UNWIND", .unwind), ("RAISE", .raise), ("STOP_ITERATION", .stop), ("INSTRUCTION", .instr)]
def rev (j : Json) : Except String Ev := do match names.lookup (← j.getStr?) with | some e => return e | none => throw "event"
def jes (es : Es) : Json := jl ((names.filter fun p => es p.2).map fun p => toJson p.1)
/-- A trace function: its number; every third is false -/
def fn (i : Nat) : Fn := ⟨i, i % 3 != 2⟩
def rfn (j : Json) : Except String (Option Fn) := do return (← ro rn j).map fn
def rarg (j : Json) : Except String EvArg := do
  if j.isNull then return .none
  match ← (← Dom.ix j 0).getStr? with
  | "val" => return .val (← rn (← Dom.ix j 1))
  | "jump" => return .jump (← ri (← Dom.ix j 1)) (← ri (← Dom.ix j 2)) (← rl (fun p => do return (← ri (← Dom.ix p 0), ← ro ri (← Dom.ix p 1))) (← Dom.ix j 3))
  | _ => return .exc (← rn (← Dom.ix j 1)) (← ro (rl rn) (← Dom.ix j 2))
/-- What a trace function does to the state -/
def rmut (n t me : Nat) (j : Json) : Except String (M → M) := do
  let a (i : Nat) := Dom.ix j i
  match ← (← a 0).getStr? with
  | "trace" => let f ← rn (← a 1); let g ← rfn (← a 2); return fun m => m.setFr f fun x => { x with trace := g }
  | "lines" => let f ← rn (← a 1); let b ← rb (← a 2); return fun m => m.setFr f fun x => { x with lines := b }
  | "ops" => let f ← rn (← a 1); let b ← rb (← a 2); return fun m => m.setFr f fun x => { x with ops := b }
  | "disable" => return disableEvent
  | "stop" => return stopTrace
  | "restart" => return restart
  | "start" => let g ← rn (← a 1); return fun m => (startTrace me t n 0 (fn g) m).2
  | "free" => return fun m => if m.tool.isSome = true then freeTool m else m
  | x => throw x
def jcall (p : Nat × Nat × String × TArg) : Json := jl [jn p.1, jn p.2.1, toJson p.2.2.1, match p.2.2.2 with | .none => .null | .val v => jl [toJson "val", jn v] | .exc x => jl [toJson "exc", jn x]]
def jrv : Except E Rv → Json | .ok .none => .null | .ok .disable => toJson "DISABLE" | .error e => je e
/-- The fields of a tracer -/
structure Fields where
  func : Option Fn := none
  off : Bool := false
  thread : Option Nat := none
  on : Bool := false
def fieldsOf (m : M) : Fields := ⟨m.func, m.off, m.thread, m.on⟩
def withF (m : M) (x : Fields) : M := { m with func := x.func, off := x.off, thread := x.thread, on := x.on }
def runT (j : Json) : Except String Json := do
  let frames ← rl (fun p => do return (← rfn (← Dom.ix p 0), ← rb (← Dom.ix p 1), ← rb (← Dom.ix p 2), ← rn (← Dom.ix p 3), ← ro rn (← Dom.ix p 4))) (← field j "frames")
  let n := frames.length
  let script (t me : Nat) : Except String World := do
    let res (q : Json) : Except String (Except E (Option Fn)) := match q with | .str _ => pure (.error (err "ValueError" (cs "boom"))) | q => do let f ← rfn q; pure (.ok f)
    let l ← rl (fun p => do return (← rl (rmut (n + 1) t me) (← Dom.ix p 0), ← res (← Dom.ix p 1))) (← field j "script")
    return fun g f s a m =>
      let (muts, r) := (l[m.log.length % l.length]?).getD ([], .ok none)
      (r, muts.foldl (fun m g => g m) { m with log := m.log ++ [(g.id, f, s, a)] })
  let fr (me : Nat) : Nat → Fr := fun i => match frames[i]? with
    | some (t, l, o, c, w) => { trace := t, lines := l, ops := o, code := c, back := if i + 1 < n then some (i + 1) else none, own := w == some me }
    | none => {}
  let step (o : Json) (s : M × List Fields) : Except String (Json × M × List Fields) := do
    let a (i : Nat) := Dom.ix o i
    let m := s.1
    let me ← rn (← a 1)
    let m := withF { m with fr := fun i => { m.fr i with own := (fr me i).own } } (s.2.getD me {})
    let back (r : Json) (m : M) : Json × M × List Fields := (r, m, s.2.set me (fieldsOf m))
    match ← (← a 0).getStr? with
    | "start" => let t ← rn (← a 3); let (r, m) := startTrace me t (n + 1) 0 (fn (← rn (← a 2))) m; return back (match r with | .ok () => .null | .error e => je e) m
    | "init" => return back .null (init m)
    | "stop" => return back .null (stopTrace m)
    | "disable" => return back .null (disableEvent m)
    | "restart" => return back .null (restart m)
    | "update" => return back .null (update (n + 1) (some (← rn (← a 2))) m)
    | "take" => return back .null (if m.tool = none then { m with tool := some "other" } else m)
    | "free" => return back .null (if m.tool.isSome = true then freeTool m else m)
    | "local" => let k ← rn (← a 2); return back .null (if m.tool.isSome = true then (setLocal k (fun e => e == .line) m).2 else m)
    | "set" => let f ← rn (← a 2); let g ← rfn (← a 3); let l ← rb (← a 4); let p ← rb (← a 5); return back .null (m.setFr f fun x => { x with trace := g, lines := l, ops := p })
    | "lineno" => let s ← rl (fun p => do return (← ri (← Dom.ix p 0), ← ro ri (← Dom.ix p 1))) (← a 2); return back (jo ji (getLineno s (← ri (← a 3)))) m
    | "fire" =>
      let t ← rn (← a 3); let w ← script t me
      let (r, m) := fire w (n + 1) t (← rev (← a 2)) 0 (m.fr 0).code (← rarg (← a 4)) m
      return back (jrv r) m
    | x => throw x
  let codes ← rn (← field j "codes")
  let look (s : M × List Fields) : Json := let m := s.1
    jl [jo toJson m.tool, jl (names.map fun p => jo jn (m.cb p.2)), jes m.glob, jl ((List.range codes).map fun k => jes (m.loc k)), jn m.restarts, jl ((List.range n).map fun i => jl [jo (fun (g : Fn) => jn g.id) (m.fr i).trace, toJson (m.fr i).lines, toJson (m.fr i).ops]),
      jl (s.2.map fun x => jl [jo (fun (g : Fn) => jn g.id) x.func, toJson x.off, jo jn x.thread, toJson x.on])]
  let ops ← rl pure (← field j "ops")
  let (out, s) ← ops.foldlM (fun (out, s) o => do let (r, s) ← step o s; return (out ++ [jl [r, look s]], s)) (([], ({ fr := fr 0 }, [{}, {}])) : List Json × M × List Fields)
  return Json.mkObj [("ok", jl [jl out, jl (s.1.log.map jcall)])]
/-- The events of a program that runs under the tracer. An event comes when it is set, for all code or for this code, and is not disabled at its place. -/
def runMon (j : Json) : Except String Json := do
  let raw ← rl (fun p => do return (← rev (← Dom.ix p 0), ← rl (fun q => do return (← rn (← Dom.ix q 0), ← rn (← Dom.ix q 1))) (← Dom.ix p 1), ← rn (← Dom.ix p 2), ← rarg (← Dom.ix p 3))) (← field j "raw")
  let ans ← rl (fun p => do return (← rfn (← Dom.ix p 0), ← rb (← Dom.ix p 1), ← rb (← Dom.ix p 2))) (← field j "answers")
  let dis ← rl rn (← field j "disable")
  let w : World := fun g f s a m =>
    let m := if dis.contains m.log.length = true then disableEvent m else m
    let m := { m with log := m.log ++ [(g.id, f, s, a)] }
    match ans[(m.fr f).code]? with
    | some (some r, l, o) => if s = "call" then (.ok (some r), m.setFr f fun x => { x with lines := l, ops := o }) else (.ok (some r), m)
    | _ => (.ok none, m)
  let m := (startTrace 0 1 1 0 (fn 0) { fr := fun _ => {} }).2
  let step (s : M × List (Ev × Nat × Nat)) (e : Ev × List (Nat × Nat) × Nat × EvArg) : M × List (Ev × Nat × Nat) :=
    let (ev, chain, off, a) := e
    match chain with
    | [] => s
    | (f, k) :: _ =>
      let m := { s.1 with fr := fun x => match chain.findIdx? fun p => p.1 == x with
        | some i => { s.1.fr x with code := (chain.getD i (0, 0)).2, back := (chain[i + 1]?).map (·.1) }
        | none => s.1.fr x }
      if (m.glob ev || m.loc k ev) && (m.cb ev).isSome && !s.2.contains (ev, k, off) then
        let (r, m') := fire w (chain.length + 1) 1 ev f k a m
        -- call_callback sets the events of the code, and then the walk once for each frame. An event that a code object had not for a moment, and has again, comes at every place: DISABLE is forgotten (Python/instrumentation.c:1846-1858).
        let mid := (callback w ev f k a m).2.loc
        let steps := if m'.on && (m'.fr f).trace.isSome then (chain.foldl (fun (g, l) (c, _) => let g := walk 1 (some c) g; (g, g.loc :: l)) ({ m' with loc := mid }, [m.loc, mid])).2 else [m.loc, mid]
        let s2 := s.2.filter fun d => m'.glob d.1 || steps.all fun l => l d.2.1 d.1
        match r with
        | .ok .disable => (m', (ev, k, off) :: s2)
        | _ => (m', s2)
      else (m, s.2)
  let (m, _) := raw.foldl step (m, [])
  let none ← ro rn (← field j "none")
  return Json.mkObj [("ok", jl (m.log.map fun p => jcall (match p.2.2.2 with | .val v => if none = some v then (p.1, p.2.1, p.2.2.1, .none) else p | _ => p)))]
def runB (j : Json) : Except String Json := do
  let w0 : W := { mon := ← rb (← field j "mon"), fr := fun _ => { line := 0, code := ⟨[], [], 0, false, []⟩ } }
  let look (w : W) := jl [jm w.on, jm w.tool]
  return Json.mkObj [("ok", jl [look (Bd.startTrace w0), look (Bd.stopTrace (Bd.startTrace w0))])]
def run (f : String) (j : Json) : Except String Json := match f with
  | "bd.tracer" => runT j
  | "bd.monitor" => runMon j
  | "bd.backend" => runB j
  | _ => Bd.run f j
end PyLean.TextLibs.Bd.Tr
