import PyLean.DiffCore
import PyLean.TextLibs.Dom.Diff
import PyLean.TextLibs.Bd.Run

/-! `bd.*` difftest cases, see difftest/textlibs_bdb.py -/

namespace PyLean.TextLibs.Bd

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli

def rt (j : Json) : Except String T := Dom.rt j
/-- An int; a long one comes, and goes back, as a text: a sign and the digits to the base 16. -/
def ri (j : Json) : Except String Int := match j with
  | .str s => pure (let n : Nat := (s.toList.drop 1).foldl (fun n c => 16 * n + (if c.isDigit then c.toNat - 48 else c.toNat - 87)) 0; if s.startsWith "-" then -(n : Int) else n)
  | _ => j.getInt?
def ro (f : Json → Except String α) (j : Json) : Except String (Option α) := if j.isNull then pure none else some <$> f j
def rl (f : Json → Except String α) (j : Json) : Except String (List α) := do (← j.getArr?).toList.mapM f
def rn (j : Json) : Except String Nat := j.getNat?
def rb (j : Json) : Except String Bool := j.getBool?
def jt (t : T) : Json := Dom.jt t
def jo (f : α → Json) : Option α → Json | none => .null | some a => f a
def jl (l : List Json) : Json := .arr l.toArray
def ji (i : Int) : Json := if i.natAbs < 10 ^ 100 then toJson i else .str ((if i < 0 then "-" else "+") ++ String.ofList (Nat.toDigits 16 i.natAbs))
def jn (i : Nat) : Json := toJson i
def jarg : Arg → Json | .s t => jt t | .k (f, l) => jl [jt f, ji l]
def je (e : E) : Json := jl [toJson "exc", toJson e.cls, jl (e.args.map jarg)]

/-- fnmatch for `*` and `?` -/
def star : List Nat → List Nat → Bool
  | [], s => s.isEmpty
  | c :: p, s => if c = 42 then (List.range (s.length + 1)).any fun i => star p (s.drop i) else match s with | d :: r => (c == 63 || c == d) && star p r | [] => false
/-- The conditions of the test, in frame f -/
def cond (f : Nat) (t : T) : Ans :=
  if t = cs "True" ∨ t = cs "[0]" then .yes else if t = cs "0" ∨ t = cs "''" then .no else if t = cs "n" then (if f % 2 = 1 then .yes else .no) else .raises
def rnum (j : Json) : Except String Num := match j with
  | .null => pure .none
  | .arr _ => do return .int (← ri (← Dom.ix j 0))
  | _ => .text <$> rt j
def rexc (j : Json) : Except String Exc := do return ⟨← rt (← Dom.ix j 0), ← rb (← Dom.ix j 1)⟩
abbrev Op := W → R Json
def uj (r : R Unit) : R Json := bnd r fun _ w => (.ok .null, w)
def bj (r : R Bool) : R Json := bnd r fun b w => (.ok (toJson b), w)
def oj (r : R (Option T)) : R Json := bnd r fun b w => (.ok (jo jt b), w)
def w0 (f : W → W) : Op := fun w => (.ok .null, f w)
def rop (d : Dbg) (j : Json) : Except String Op := do
  let a (i : Nat) := Dom.ix j i
  let t (i : Nat) := do rt (← a i)
  let n (i : Nat) := do rn (← a i)
  let z (i : Nat) := do ri (← a i)
  let pr {α} (f : α → Json) (p : α × W) : R Json := (.ok (f p.1), p.2)
  match ← (← a 0).getStr? with
  | "set" => let f ← t 1; let l ← z 2; let b ← rb (← a 3); let c ← ro rt (← a 4); let u ← ro rt (← a 5); return fun w => oj (setBreak f l b c u w)
  | "clear" => let f ← t 1; let l ← z 2; return fun w => oj (clearBreak f l w)
  | "clearnum" => let x ← rnum (← a 1); return fun w => oj (clearByNumber x w)
  | "clearfile" => let f ← t 1; return fun w => oj (clearFile f w)
  | "clearall" => return fun w => oj (clearAll w)
  | "getnum" => let x ← rnum (← a 1); return fun w => match getByNumber x w with | .ok i => (.ok (jn i), w) | .error m => (.error (err "ValueError" m), w)
  | "get" => let f ← t 1; let l ← z 2; return fun w => pr toJson (getBreak f l w)
  | "gets" => let f ← t 1; let l ← z 2; return fun w => bnd (getBreaks f l w) fun x w => (.ok (jl (x.map jn)), w)
  | "getfile" => let f ← t 1; return fun w => pr (fun l => jl (l.map ji)) (getFileBreaks f w)
  | "canonic" => let f ← t 1; return fun w => pr jt (canonic f w)
  | "load" => return w0 loadBreaks
  | "prune" => let f ← t 1; let l ← z 2; return fun w => uj (prune f l w)
  | "reset" => return w0 clearBreakpoints
  | "deleteMe" => let i ← n 1; return fun w => if i < w.top then uj (deleteMe i w) else (.ok .null, w)
  | "enable" => let i ← n 1; return w0 fun w => if i < w.top then enable i w else w
  | "disable" => let i ← n 1; return w0 fun w => if i < w.top then disable i w else w
  | "ignore" => let i ← n 1; let k ← z 2; return w0 fun w => if i < w.top then w.setBp i fun b => { b with ignore := k } else w
  | "format" => let i ← n 1; return fun w => if i < w.top then bnd (bpformat (w.bp i), w) fun a w => bnd (bpstr (w.bp i), w) fun b w => (.ok (jl [jt a, jt b]), w) else (.ok .null, w)
  | "mk" => let f ← t 1; let l ← z 2; return fun w => (.ok .null, (mkBp f l false none none w).2)
  | "hits" => let i ← n 1; let k ← z 2; return w0 fun w => if i < w.top then w.setBp i fun b => { b with hits := k.toNat } else w
  | "number" => let i ← n 1; let k ← z 2; return w0 fun w => if i < w.top then w.setBp i fun b => { b with number := k.toNat } else w
  | "switch" => let b ← rb (← a 1); return w0 (if b then startTrace else stopTrace)
  | "cd" => let f ← t 1; return w0 fun w => { w with cwd := f }
  | "until" => let f ← n 1; let l ← ro ri (← a 2); return w0 (setUntil f l)
  | "step" => return w0 setStep
  | "stepinstr" => return w0 setStepinstr
  | "next" => let f ← n 1; return w0 (setNext f)
  | "return" => let f ← n 1; return w0 (setReturn f)
  | "continue" => let f ← ro rn (← a 1); return w0 (setContinue f)
  | "quit" => return w0 setQuit
  | "line" => let f ← n 1; let l ← z 2; return w0 fun w => w.setFr f fun x => { x with line := l }
  | "stop" => let f ← n 1; return fun w => (.ok (toJson (stopHere d f w)), w)
  | "break" => let f ← n 1; return fun w => bj (breakHere (d.ev f) d.doClear f w)
  | "any" => let f ← n 1; return fun w => pr toJson (breakAnywhere f w)
  | "settrace" => let c ← ro rn (← a 1); let f ← ro rn (← a 2); return w0 (setTrace c f)
  | "newbdb" => let s ← ro (rl rt) (← a 1); let b ← t 2; return fun w => uj (mkBdb s b w)
  | "resetbdb" => return w0 reset
  | "quitexc" => return fun w => (.error quit, w)
  | "raise" => return fun w => (.error (err "KeyError" (cs "boom")), w)
  | "event" =>
    let f ← n 1
    let e ← match ← (← a 2).getStr? with
      | "line" => pure Event.line
      | "call" => Event.call <$> ro rt (← a 3)
      | "return" => Event.ret <$> rt (← a 3)
      | "exception" => Event.exc <$> rexc (← a 3)
      | "opcode" => pure Event.opcode
      | _ => pure Event.other
    return fun w => bj (traceDispatch d f e w)
  | "stack" =>
    let f ← ro rn (← a 1); let l ← rl (fun p => do return (← rn (← Dom.ix p 0), ← ri (← Dom.ix p 1))) (← a 2)
    return fun w => let (s, i) := getStack f l w; (.ok (jl [jl (s.map fun p => jl [jn p.1, ji p.2]), jn i]), w)
  | "entry" => let f ← n 1; let l ← ro ri (← a 2); let r ← ro rt (← a 3); let p ← t 4; return fun w => bnd (formatEntry f l r p w) fun t w => (.ok (jt t), w)
  | x => throw x
def runOps : List Op → W → R Unit
  | [], w => (.ok (), w)
  | o :: r, w => bnd (o w) fun _ w => runOps r w
/-- Programs: they tell their namespaces, run a script, and give 7. -/
def rprog (d : Dbg) (j : Json) : Except String (T → W → R Nat) := do
  let l ← rl (rop d) j
  return fun t w => bnd (runOps l (say (.call 0 (some t)) w)) fun _ w => (.ok 7, w)
def spaceT (x y : Nat) : T := cs (if y = 2 then "l" else if x = 1 ∧ y = 1 then "g" else if x = 0 ∧ y = 0 then "m" else "?")
def rrun (d : Dbg) (j : Json) : Except String Op := do
  let p ← rprog d (← Dom.ix j 5)
  let sp := fun (i : Nat) (v : Nat) => do return if ← rb (← Dom.ix j i) then some v else none
  let g ← sp 2 1; let l ← sp 3 2
  let bad ← rb (← Dom.ix j 4)
  let q := fun x y => p (spaceT x y)
  let e := err "SyntaxError" (cs "source code string cannot contain null bytes")
  let on := fun (r : R (Option Nat)) => (bnd r fun v w => (.ok (jo jn v), w) : R Json)
  match ← (← Dom.ix j 1).getStr? with
  | "run" => return fun w => uj (runCmd (if bad then .bad e else .code q) g l w)
  | "runctx" => return fun w => uj (runctx (if bad then .bad e else .code q) g l w)
  | "runeval" => return fun w => on (runeval (if bad then fun _ _ w => (.error e, w) else q) g l w)
  | _ =>
    let args ← rl rn (← Dom.ix j 6); let kwds ← rl (fun p => do return (← rt (← Dom.ix p 0), ← rn (← Dom.ix p 1))) (← Dom.ix j 7)
    let tell := fun (a : Args) => a.args.flatMap (fun (n : Nat) => num n ++ cs ",") ++ cs ";" ++ a.kwds.flatMap (fun p => p.1 ++ cs "=" ++ num p.2 ++ cs ",")
    return fun w => on (runcall (fun a => p (tell a)) ⟨args, kwds⟩ w)
def isUser : Call → Bool | .restart | .disable => false | _ => true
def dbg (base : Bool) (user : Call → W → R Unit) : Dbg :=
  { fnm := fun m p => star p m, ev := cond, doClear := if base = true then doClear0 else fun t w => bnd (clearByNumber (.text t) w) fun _ w => (.ok (), w), user := user }
def jcall : Call → Json
  | .line f => jl [toJson "line", jn f] | .call f a => jl [toJson "call", jn f, jo jt a] | .ret f v => jl [toJson "return", jn f, jt v]
  | .exc f e => jl [toJson "exception", jn f, jt e.cls, toJson e.tb] | .opcode f => jl [toJson "opcode", jn f] | .restart => toJson "restart" | .disable => toJson "disable"
def jm : Option Meth → Json | none => .null | some .dispatch => toJson "trace_dispatch" | some _ => toJson "other"
def dumpBp (b : BP) : Json := jl [jt b.file, ji b.line, toJson b.temp, jo jt b.cond, jo jt b.func, jo ji b.first, toJson b.enabled, ji b.ignore, ji b.hits, ji b.number]
def dumpW (frames : Nat) (w : W) : Json :=
  jl [jn w.next, jl (w.bplist.map fun p => jl [jt p.1.1, ji p.1.2, jl (p.2.map jn)]), jl (w.bynum.map (jo jn)), jl ((List.range w.top).map fun i => dumpBp (w.bp i)),
    jl (w.breaks.map fun p => jl [jt p.1, jl (p.2.map ji)]), jl (w.cache.map fun p => jl [jt p.1, jt p.2]),
    jl [jo jn w.stopf, jo jn w.retf, ji w.stopl, toJson w.quitting, jo jn w.cmdf, jo ji w.cmdl, jo jn w.bot, jo jn w.enter, toJson w.opcodes, jo jn w.returning, jo (fun (n : Nat) => ji n) w.current],
    jl (w.saved.map fun p => jl [jn p.1, toJson p.2.1, toJson p.2.2]), jl ((List.range frames).map fun i => jl [ji (w.fr i).line, toJson (w.fr i).trace, toJson (w.fr i).ops, toJson (w.fr i).lns]), jl [jm w.on, jm w.tool], jl (w.log.map jcall)]
def rframe (j : Json) : Except String Fr := do
  let a (i : Nat) := Dom.ix j i
  return { back := ← ro rn (← a 0), line := ← ri (← a 1), code := ⟨← rt (← a 2), ← rt (← a 3), ← ri (← a 4), ← rb (← a 5), ← rl ri (← a 6)⟩, mod := ← ro rt (← a 7), trace := ← rb (← a 8), ops := ← rb (← a 9), lns := ← rb (← a 10) }
def run (fn : String) (j : Json) : Except String Json := do
  if fn ≠ "bd.run" then throw s!"unknown {fn}"
  let frames ← rl rframe (← field j "frames")
  let files ← rl (fun p => do return (← rt (← Dom.ix p 0), ← rl rt (← Dom.ix p 1))) (← field j "files")
  let base ← rb (← field j "base")
  let inner := dbg base fun _ w => (.ok (), w)
  let scripts ← rl (rl (rop inner)) (← field j "scripts")
  let d := dbg base fun _ w => match scripts[(w.log.filter isUser).length - 1]? with | some s => runOps s w | none => (.ok (), w)
  let ops ← rl (fun j => do if (← (← Dom.ix j 0).getStr?) = "run" then rrun d j else rop d j) (← field j "ops")
  let bot ← ro rn (← field j "bot")
  let w : W :=
    { skip := ← rl rt (← field j "skip"), mon := ← rb (← field j "mon"), cwd := ← rt (← field j "cwd"), files := fun f => (dget f files).getD [], bot := bot, on := (if ← rb (← field j "on") then some .dispatch else none), tool := (if ← rb (← field j "tool") then some .dispatch else none),
      saved := ← rl (fun p => do return (← rn (← Dom.ix p 0), ← rb (← Dom.ix p 1), ← rb (← Dom.ix p 2))) (← field j "saved"),
      fr := fun i => frames.getD i { line := 0, code := ⟨[], [], 0, false, []⟩ } }
  let (out, w) := ops.foldl (fun (out, w) o => match o w with | (.ok v, w) => (out ++ [v], w) | (.error e, w) => (out ++ [je e], w)) ([], w)
  return Json.mkObj [("ok", jl [jl out, dumpW frames.length w])]
end PyLean.TextLibs.Bd
