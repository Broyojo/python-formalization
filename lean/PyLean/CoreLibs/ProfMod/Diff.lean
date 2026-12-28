import PyLean.CoreLibs.PstatsMod.LoadDiff
import PyLean.CoreLibs.ProfMod.Run
import PyLean.CoreLibs.ProfMod.Main
import PyLean.CoreLibs.ProfMod.Copy

/-! `prof.*` cases, see difftest/corelibs_profile.py. -/

namespace PyLean.CoreLibs.ProfMod
open Lean PyLean.Diff PyLean.Binary64 PyLean.CoreLibs.PstatsMod

inductive Reading where
  | num (x : Num) | tuple (l : List Num) | err (e : Nat)
structure Wd where
  clock : List Reading := []
  log : List Json := []
  writes : Nat := 0
def Wd.add (w : Wd) (j : Json) : Wd := { w with log := j :: w.log }
def tick (w : Wd) : Option Reading × Wd := match w.clock with | [] => (none, w) | r :: l => (some r, { w with clock := l })
def numTick (name : String) (w : Wd) : R Num × Wd := match tick (w.add name) with
  | (some (.num x), w) => (.ok x, w) | (some (.err n), w) => (.error (.ext n), w) | (_, w) => (.error (.ext 98), w)
def jnums (j : Json) : J (List Num) := do (← jl j).mapM jnum
def jreading (j : Json) : J Reading := do match ← jl j with
  | [k, v] => if k == "n" then return .num (← jnum v) else if k == "l" then return .tuple (← jnums v) else return .err (← v.getNat?)
  | _ => throw "reading"
def dummy : PstatsMod.World Wd := {
  write := fun _ _ w => (none, w), opens := fun _ _ w => (.ok 0, w), load := fun _ w => (.ok [], w), dump := fun _ _ w => (.ok (), w), close := fun _ w => (none, w), stamp := fun _ w => (none, w)
  create := fun _ w => (none, w), getStats := fun _ w => (.ok [], w), clear := fun _ w => (none, w), repr := id, reprObj := fun _ => [], reprCls := fun _ => tx "<class 'pstats.Stats'>"
  isOS := fun _ => false, isExc := fun _ => true, str := fun _ => [], cls := fun _ => [], arg1 := fun _ => none, split := fun t => [t], toInt := fun _ => none, toFloat := fun _ => none }
/-- An event with the `f_back` of every frame at that time -/
structure Ev where
  how : String
  frame : Nat
  ev : Event
  back : List Frame
def jev (j : Json) : J Ev := do
  let g := field j
  let nm : J (R Txt) := do match ← g "name" with | .null => return .error (.ext 50) | n => return .ok (← jt n)
  let ev ← match ← getStr j "ev" with
    | "call" => pure Event.call | "exception" => pure .exception | "return" => pure .ret | "c_call" => do pure (.cCall (← nm)) | "c_exception" => pure .cException | "c_return" => pure .cReturn
    | n => pure (.other (tx n))
  return ⟨← getStr j "how", ← getNat j "frame", ev, ← (← jl (← g "back")).mapM fun | .null => return .none | n => do return .real (← n.getNat?)⟩
def envOf (codes : List Func) (e : Ev) : Env := ⟨fun n => e.back.getD n .none, fun n => codes.getD n ⟨[], 0, []⟩⟩
def fire (T : Timers Wd) (codes : List Func) (e : Ev) (s : Prof) (w : Wd) : R Unit × (Prof × Wd) :=
  let E := envOf codes e
  match e.how with
  | "two" => traceDispatch T E (.real e.frame) e.ev s w
  | "i" => traceDispatchI T s.clock E (.real e.frame) e.ev s w
  | "mac" => traceDispatchMac T s.clock E (.real e.frame) e.ev s w
  | "l" => traceDispatchL T s.clock E (.real e.frame) e.ev s w
  | _ => dispatcher T E (.real e.frame) e.ev s w
def fires (T : Timers Wd) (codes : List Func) : List Ev → Prof → Wd → R Unit × (Prof × Wd)
  | [], s, w => (.ok (), (s, w))
  | e :: l, s, w => match fire T codes e s w with | (.ok _, (s, w)) => fires T codes l s w | r => r
def pst (s : Stats) : Json := .arr (s.map fun p => .arr #[pfun p.1, pentry p.2]).toArray
def pprof (s : Prof) : Json := .arr #[
  .arr (s.timings.map fun p => .arr #[pfun p.1, .arr #[toJson p.2.cc, toJson p.2.ns, pnum p.2.tt, pnum p.2.ct, .arr (p.2.callers.map fun q => .arr #[pfun q.1, toJson q.2]).toArray]]).toArray,
  .arr (s.cur.map fun c => .arr #[pnum c.pt, pnum c.it, pnum c.et, pfun c.fn, toJson c.frame.key]).toArray, pt s.cmd, pt s.cName, pnum s.bias, pnum s.t,
  (match s.stats with | none => .null | some st => pst st), (match s.clock with | .cpu | .scalar => "i" | .two => "two" | .many => "l")]
def numText : Num → Txt | .i n => 1 :: 105 :: dec n | .f x => 1 :: 102 :: (if x.isNaN then tx "nan" else digits x.bits)

def pref : Ref → Json | .none => .null | .self => "self" | .obj n => toJson n
def jref (j : Json) : J Ref := do match j with | .null => return .none | .str _ => return .self | n => return .obj (← n.getNat?)
def jargs (j : Json) : J (List Ref × List (Txt × Ref)) := do
  return (← (← jl (← field j "args")).mapM jref, ← (← jl (← field j "kw")).mapM fun p => do return (← jt (← p.getArrVal? 0), ← jref (← p.getArrVal? 1)))
def pargs (n : Nat) (a : List Ref) (k : List (Txt × Ref)) : Json := .arr #["call", toJson n, .arr (a.map pref).toArray, .arr (k.map fun p => .arr #[pt p.1, pref p.2]).toArray]
def phook : Option Hook → Json | none => "off" | some .dispatch => .arr #["hook", "two"] | some .i => .arr #["hook", "i"] | some .mac => .arr #["hook", "mac"] | some .l => .arr #["hook", "l"]
def jworld (j : Json) : J (World Wd × List Func × Wd) := do
  let g := field j
  let opt (k : String) : J (Option Exc) := do match ← g k with | .null => return none | n => return some (.ext (← n.getNat?))
  let codes ← (← jl (← g "codes")).mapM jfun
  let sums ← (← jl (← g "sums")).mapM fun p => do return (← jnums (← p.getArrVal? 0), ← jnum (← p.getArrVal? 1))
  let T : Timers Wd := { cpu := numTick "cpu", scalar := numTick "timer", sum := fun l => ((sums.find? fun p => decide (p.1 = l)).map (·.2)).getD (.i 0)
                         parts := fun w => match tick (w.add "timer") with | (some (.tuple l), w) => (.ok l, w) | (some (.err n), w) => (.error (.ext n), w) | (_, w) => (.error (.ext 98), w) }
  let prog ← (← jl (← g "prog")).mapM jev
  let progx ← opt "progx"
  let on ← opt "on"; let off ← opt "off"; let openx ← opt "openx"; let dumpx ← opt "dumpx"; let closex ← opt "closex"; let reprx ← opt "reprx"
  let fail := (← g "fail").getNat?.toOption
  let play (s : Prof) (w : Wd) : R Unit × (Prof × Wd) := match fires T codes prog s w with
    | (.ok _, r) => (match progx with | some e => .error e | none => .ok (), r)
    | r => r
  let res (x : Option Exc) : R Unit := match x with | none => .ok () | some e => .error e
  return ({
    T := T
    ps := { dummy with
      write := fun _ t w => if some w.writes = fail then (some 7, { w with writes := w.writes + 1 }) else (none, { w.add (.arr #["write", pt t]) with writes := w.writes + 1 })
      opens := fun t _ w => (match openx with | some e => .error e | none => .ok 0, w.add (.arr #["open", pt t]))
      dump := fun _ s w => (res dumpx, w.add (.arr #["dump", pst s])), close := fun _ w => (closex, w.add "close") }
    setprofile := fun h w => (if h.isSome then on else off, w.add (phook h))
    exec := fun c a b s w => play s (w.add (.arr #["exec", pt c, toJson a, toJson b]))
    call := fun n a k s w => match play s (w.add (pargs n a k)) with | (.ok _, r) => (.ok (.obj (n + 100)), r) | (.error e, r) => (.error e, r)
    reprFunc := fun n w => (match reprx with | some e => .error e | none => .ok (tx "<func " ++ digits n ++ tx ">"), w)
    main := 0, work := fun _ w => (.ok (), w), globals := 1, locals := 2, num := numText }, codes, { clock := ← (← jl (← g "clock")).mapM jreading })
def plog (w : Wd) : Json := .arr w.log.reverse.toArray
def jsort (j : Json) : J SortArg := do match ← jl j with
  | [k, v] => if k == "tuple" then return .tuple (← (← jl v).mapM jfield) else return .one (← jfield v)
  | _ => throw "sort"
def timerArg (s : String) : TimerArg := match s with | "off" => .off | "scalar" => .scalar | _ => .parts

/-- One call of a method, with its answer -/
def step (W : World Wd) (codes : List Func) (j : Json) (s : Prof) (w : Wd) : J (Json × Prof × Wd) := do
  let g := field j
  let fin (r : R Unit × (Prof × Wd)) : J (Json × Prof × Wd) := return (pres unit r.1, r.2)
  let handler (r : R Nat × Prof) : J (Json × Prof × Wd) := return (pres toJson r.1, r.2, w)
  match ← getStr j "op" with
  | "event" => fin (fire W.T codes (← jev j) s w)
  | "handler" =>
    let e ← jev j
    let t ← jnum (← g "t")
    let E := envOf codes e
    match e.ev with
    | .call => handler (onCall E (.real e.frame) t s) | .exception => handler (onException E (.real e.frame) t s) | .cCall _ => handler (onCCall (.real e.frame) t s) | _ => handler (onReturn E (.real e.frame) t s)
  | "set_cmd" => let r := setCmd (← jt (← g "cmd")) s; fin (r.1, (r.2, w))
  | "simulate" => let r := simulateCall (← jt (← g "cmd")) s; fin (r.1.map fun _ => (), (r.2, w))
  | "complete" => fin (cmdComplete W.T s w)
  | "snapshot" => fin (.ok (), (snapshot s, w))
  | "create" => fin (createStats W.T s w)
  | "run" => do let r := run W (← jt (← g "cmd")) s w; return (pres pref r.1, r.2)
  | "runctx" => do let r := runctx W (← jt (← g "cmd")) 5 6 s w; return (pres pref r.1, r.2)
  | "runcall" => do let (a, k) ← jargs j; let r := runcall W 3 a k s w; return (pres pref r.1, r.2)
  | "print" => match ← g "sort" with | .null => fin (printPlain W ⟨fun _ => .ok none, fun _ => []⟩ s w) | j => fin (printStats W ⟨fun _ => .ok none, fun _ => []⟩ (← jsort j) s w)
  | "dump" => fin (dumpStats W (← jt (← g "cmd")) s w)
  | "calibrate" => do let r := calibrate W (← getBool j "exact") (← jnum (← g "cls")) (← getInt j "m") (← getBool j "verbose") s w; return (pres pnum r.1, r.2)
  | o => throw o
def runProf (fn : String) (j : Json) : J Json := do
  let g := field j
  match fn with
  | "object" =>
    let (W, codes, w) ← jworld j
    match newProfile W.T (← jnum (← g "clsbias")) (timerArg (← getStr j "timer")) (← jopt jnum (← g "bias")) w with
    | (.error e, w) => return Json.mkObj [("ok", .arr #[pexc e, .arr #[], plog w])]
    | (.ok s, w) =>
      let mut s := s
      let mut w := w
      let mut out : Array Json := #[pprof s]
      for o in ← jl (← g "ops") do
        let (r, s', w') ← step W codes o s w
        s := s'; w := w'
        out := out.push (.arr #[r, pprof s])
      return Json.mkObj [("ok", .arr #[.null, .arr out, plog w])]
  | "utils" =>
    let opt (k : String) : J (Option Exc) := do match ← g k with | .null => return none | n => return some (.ext (← n.getNat?))
    let newx ← opt "newx"; let runx ← opt "runx"; let showx ← opt "showx"
    let res (x : Option Exc) : R Unit := match x with | none => .ok () | some e => .error e
    let arg (a : SortArg) : Json := match a with
      | .one (.int _ n) => toJson n | .one (.text t) => pt t | .tuple l => .arr #["tuple", .arr (l.map fun | .int _ n => toJson n | .text t => pt t | _ => .null).toArray] | _ => .null
    let C : Cls Wd := { new := fun w => (match newx with | some e => .error e | none => .ok 4, w.add "new"), run := fun p t w => (res runx, w.add (.arr #["run", toJson p, pt t]))
                        runctx := fun p t a b w => (res runx, w.add (.arr #["runctx", toJson p, pt t, toJson a, toJson b])), dump := fun p t w => (res showx, w.add (.arr #["dump", toJson p, pt t]))
                        print := fun p s w => (res showx, w.add (.arr #["print", toJson p, arg s])), isExit := fun e => decide (e = .ext 6) }
    let cmd ← jt (← g "cmd")
    let file ← jopt jt (← g "file")
    let sort ← jopt jsort (← g "sort")
    let sort' := sort.getD (.one (.int false (-1)))
    let r := match ← getStr j "which" with
      | "run" => utilsRun C cmd file sort' {} | "runctx" => utilsRunctx C cmd 5 6 file sort' {}
      | "mrun" => (match file, sort with | none, none => (moduleRun C cmd : Wd → R Unit × Wd) | f, some s => moduleRun C cmd f s | f, none => (moduleRun C cmd f : Wd → R Unit × Wd)) {}
      | "mrunctx" => (match file, sort with | none, none => (moduleRunctx C cmd 5 6 : Wd → R Unit × Wd) | f, some s => moduleRunctx C cmd 5 6 f s | f, none => (moduleRunctx C cmd 5 6 f : Wd → R Unit × Wd)) {}
      | _ => utilsShow C 4 file sort' {}
    return Json.mkObj [("ok", .arr #[pres unit r.1, plog r.2])]
  | "code" =>
    let c := newFakeCode (← jt (← g "file")) (← getInt j "line") (← jt (← g "name"))
    let reprs ← table j "reprs" jt
    return Json.mkObj [("ok", .arr #[pres pt (reprFakeCode (fun t => (reprs.lookup t).getD []) c), pt c.file, toJson c.line, pt c.name, toJson c.first])]
  | "copy" =>
    let mem ← (← jl (← g "mem")).mapM fun d => do (← jl d).mapM fun p => do return (← jfun (← p.getArrVal? 0), ← (← p.getArrVal? 1).getInt?)
    let tim ← (← jl (← g "timings")).mapM fun p => do match ← jl p with
      | [k, a, b, c, d, e] => return (← jfun k, (⟨← a.getInt?, ← b.getInt?, ← jnum c, ← jnum d, ← e.getNat?⟩ : Tuple))
      | _ => throw "timings"
    let r := snapshotHeld ⟨tim, none, fun a => mem.getD a [], mem.length⟩
    let ptuple (p : Func × Tuple) : Json := .arr #[pfun p.1, toJson p.2.cc, toJson p.2.n, pnum p.2.tt, pnum p.2.ct, toJson p.2.callers]
    return Json.mkObj [("ok", .arr #[.arr (r.timings.map ptuple).toArray, .arr ((r.stats.getD []).map ptuple).toArray,
      .arr ((List.range r.next).map fun a => .arr ((r.mem a).map fun q => .arr #[pfun q.1, toJson q.2]).toArray).toArray])]
  | "script" =>
    let entry (k : String) : J Entry := do jentry (← g k)
    let rest ← (← jl (← g "rest")).mapM fun p => do let f ← jfun (← p.getArrVal? 0); return (⟨f.file, f.line, .text f.name, ← jentry (← p.getArrVal? 1)⟩ : ProfMod.Item)
    let word ← jt (← g "word")
    match sortDefault.find? fun p => decide (p.1 = word) with
    | none => throw "word"
    | some (_, sel, _) => return Json.mkObj [("ok", pres (fun l => .arr (l.map fun (p : ProfMod.Item) => .arr #[pt p.file, toJson p.line, match p.name with | .text t => pt t | .code n _ => toJson n]).toArray)
        (sortItems sel [] (scriptStats 77 (← jt (← g "repr")) (← entry "e") (← entry "f") rest)))]
  | _ => throw fn
/-! ### `cProfile` and the two `main`s -/

def jcode (j : Json) : J CP.Code := do match ← jl j with
  | [i, t] => return .text (← i.getNat?) (← jt t)
  | [i, f, l, n] => return .code (← i.getNat?) (← jt f) (← l.getInt?) (← jt n)
  | _ => throw "code"
def jsub (j : Json) : J CP.Sub := do match ← jl j with
  | [c, a, b, t, i] => return ⟨← jcode c, ← a.getInt?, ← b.getInt?, ← jnum t, ← jnum i⟩
  | _ => throw "sub"
def jcentry (j : Json) : J CP.CEntry := do match ← jl j with
  | [c, a, b, t, i, l] => return ⟨← jcode c, ← a.getInt?, ← b.getInt?, ← jnum t, ← jnum i, ← jopt (fun l => do (← jl l).mapM jsub) l⟩
  | _ => throw "entry"
def runC (j : Json) : J Json := do
  let g := field j
  let opt (k : String) : J (Option Exc) := do match ← g k with | .null => return none | n => return some (.ext (← n.getNat?))
  let on ← opt "on"; let off ← opt "off"; let getx ← opt "getx"; let progx ← opt "progx"; let openx ← opt "openx"; let dumpx ← opt "dumpx"; let closex ← opt "closex"
  let l ← (← jl (← g "entries")).mapM jcentry
  let fail := (← g "fail").getNat?.toOption
  let res (x : Option Exc) : R Unit := match x with | none => .ok () | some e => .error e
  let W : CP.World Wd := {
    ps := { dummy with
      write := fun _ t w => if some w.writes = fail then (some 7, { w with writes := w.writes + 1 }) else (none, { w.add (.arr #["write", pt t]) with writes := w.writes + 1 })
      opens := fun t _ w => (match openx with | some e => .error e | none => .ok 0, w.add (.arr #["open", pt t]))
      dump := fun _ s w => (res dumpx, w.add (.arr #["dump", pst s])), close := fun _ w => (closex, w.add "close") }
    enable := fun w => (on, w.add "on"), disable := fun w => (off, w.add "off")
    getstats := fun w => (match getx with | some e => .error e | none => .ok l, w.add "get")
    exec := fun c a b s w => (res progx, (s, w.add (.arr #["exec", pt c, toJson a, toJson b])))
    call := fun n a k s w => ((res progx).map fun _ => .obj (n + 100), (s, w.add (pargs n a k)))
    main := 0 }
  let mut s : CP.Obj := none
  let mut w : Wd := {}
  let mut out : Array Json := #[]
  for o in ← jl (← g "ops") do
    let cmd ← jt (← field o "cmd")
    let fin (r : R Unit × (CP.Obj × Wd)) : Json × CP.Obj × Wd := (pres unit r.1, r.2)
    let ans (r : R Ref × (CP.Obj × Wd)) : Json × CP.Obj × Wd := (pres pref r.1, r.2)
    let (r, s', w') ← (do match ← getStr o "op" with
      | "snapshot" => return fin (CP.snapshotStats W s w)
      | "create" => return fin (CP.createStats W s w)
      | "enter" => return ans (CP.enter W s w)
      | "exit" => return ans (CP.exit W (← jargs o).1 s w)
      | "run" => return ans (CP.run W cmd s w)
      | "runctx" => return ans (CP.runctx W cmd 5 6 s w)
      | "runcall" => let (a, k) ← jargs o; return ans (CP.runcall W 3 a k s w)
      | "print" => match ← field o "sort" with | .null => return fin (CP.printPlain W ⟨fun _ => .ok none, fun _ => []⟩ s w) | j => return fin (CP.printStats W ⟨fun _ => .ok none, fun _ => []⟩ (← jsort j) s w)
      | "dump" => return fin (CP.dumpStats W cmd s w)
      | o => throw o : J (Json × CP.Obj × Wd))
    s := s'; w := w'
    out := out.push (.arr #[r, match s with | none => .null | some st => pst st])
  return Json.mkObj [("ok", .arr #[.arr out, plog w, .arr (l.map fun e => pfun (CP.label e.code)).toArray])]

def pval : M.Val → Json | .none => .null | .false => .bool false | .int n => toJson n | .text t => .arr #["t", pt t]
def jval (j : Json) : J M.Val := do match j with
  | .null => return .none | .bool _ => return .false | .num _ => return .int (← j.getInt?) | j => return .text (← jt (← j.getArrVal? 1))
def pparser (p : M.Parser) : Json := .arr #[pt p.usage, .bool p.interspersed, .arr (p.options.map fun o =>
  .arr #[.arr (o.names.map pt).toArray, pt o.dest, pt o.help, pval o.default, .bool o.storeTrue, .arr (o.choices.map pt).toArray]).toArray]
def pgv : M.GV → Json
  | .none => .null | .text t => .arr #["t", pt t] | .runModule => "run_module" | .spec a b => .arr #["spec", pt a, pt b] | .other n => toJson n
def jgv (j : Json) : J M.GV := do match j with
  | .null => return .none | .num _ => return .other (← j.getNat?)
  | j => match ← jl j with | [_, t] => return .text (← jt t) | [_, a, b] => return .spec (← jt a) (← jt b) | _ => throw "gv"
def runMain (j : Json) : J Json := do
  let g := field j
  let opt (k : String) : J (Option Exc) := do match ← g k with | .null => return none | n => return some (.ext (← n.getNat?))
  let usagex ← opt "usagex"; let absx ← opt "absx"; let openx ← opt "openx"; let readx ← opt "readx"; let compx ← opt "compx"; let closex ← opt "closex"; let runx ← opt "runx"
  let new ← (← jl (← g "new")).mapM fun p => do return (← jt (← p.getArrVal? 0), ← jgv (← p.getArrVal? 1))
  let abs ← jt (← g "abs")
  let add ← (← jl (← g "addpath")).mapM jt
  let code ← jt (← g "code")
  let errno ← jopt (·.getInt?) (← g "errno")
  let parsed : Option (M.Opts × List Txt) ← (do match ← g "parsed" with
    | .null => return none
    | p => match ← jl p with
      | [o, m, s, l] => return some (⟨← jopt jt o, ← m.getBool?, ← jval s⟩, ← (← jl l).mapM jt)
      | _ => throw "parsed")
  let W : M.World Wd := {
    usage := fun p w => (usagex, w.add (.arr #["usage", pparser p]))
    parse := fun p l w => (match parsed with | some r => .ok r | none => .error (.raised (tx "SystemExit") code), w.add (.arr #["parse", pparser p, .arr (l.map pt).toArray]))
    abspath := fun f w => (match absx with | some e => .error e | none => .ok abs, w.add (.arr #["abspath", pt f]))
    opens := fun f w => (match openx with | some e => .error e | none => .ok 0, w.add (.arr #["open", pt f]))
    read := fun f w => (match readx with | some e => .error e | none => .ok 11, w.add "read")
    compile := fun s n c w => (match compx with | some e => .error e | none => .ok 12, w.add (.arr #["compile", toJson s, pt n, .bool c]))
    close := fun _ w => (closex, w.add "close")
    fromSpec := fun _ _ => new
    runctx := fun p g o s y w => (match runx with | some e => .error e | none => .ok (), ({ y with path := add ++ y.path },
      w.add (.arr #["runctx", (match p with | .text t => .arr #["t", pt t] | .code n => toJson n), .str (if g.which = .module then "module" else "own"), .arr (g.names.map fun p => .arr #[pt p.1, pgv p.2]).toArray, (match o with | none => .null | some o => pt o), pval s])))
    broken := fun e => if e = .ext 9 then some errno else none }
  let s : M.Sys := { argv := ← (← jl (← g "argv")).mapM jt, path := ← (← jl (← g "path")).mapM jt }
  let (r, s, w) := M.main W (← getBool j "c") s {}
  return Json.mkObj [("ok", .arr #[pres pparser r, .arr #[.arr (s.argv.map pt).toArray, .arr (s.path.map pt).toArray, .bool s.stdout, .bool s.newMain], plog w])]
def handler : Handler := fun fn j => some (match fn with | "cprofile" => runC j | "main" => runMain j | _ => runProf fn j)
end PyLean.CoreLibs.ProfMod
