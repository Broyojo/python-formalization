import PyLean.TextLibs.Dom.DiffBuilder
import PyLean.TextLibs.Dom.PullEnd

/-! `domp.*` difftest cases, see difftest/textlibs_dom_pull.py -/

namespace PyLean.TextLibs.Dom.Pull

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli PyLean.TextLibs.Dom PyLean.TextLibs.Dom.Bld

/-- Calls that the fakes of the test see: those of a fake, and of functions but `len` -/
def seen : Call → Bool | .meth (.obj _ _) _ _ | .get (.obj _ _) _ | .put (.obj _ _) _ _ => true | .fn n _ => n ≠ "len" | _ => false
def tyName : V → String | .none => "NoneType" | .bool _ => "bool" | .int _ => "int" | .str _ => "str" | .obj _ _ => "Fake"
/-- The answers by their number; other values than fakes have none of the attributes. -/
def world (answers : Array (Except E V)) : World := fun l c => match c with
  | .fn "len" [.str t] => .ok (.int t.length)
  | .fn "len" [v] => .error (err "TypeError" s!"object of type '{tyName v}' has no len()")
  | .put (.obj _ _) _ _ | .fn _ _ | .meth (.obj _ _) _ _ | .get (.obj _ _) _ => answers.getD (l.filter seen).length (.ok .none)
  | .meth o n _ | .get o n => .error (err "AttributeError" s!"'{tyName o}' object has no attribute '{n}'")
  | .put o n _ => .error (err "AttributeError" s!"'{tyName o}' object has no attribute '{n}' and no __dict__ for setting new attributes")
def jvs (l : List V) : Json := jp (l.map jv)
def jcall (c : Call) : List Json := if seen c then [match c with
  | .meth o n a => jp [toJson "meth", jv o, toJson n, jvs a] | .get o n => jp [toJson "get", jv o, toJson n] | .put o n v => jp [toJson "put", jv o, toJson n, jv v] | .fn n a => jp [toJson "fn", toJson n, jvs a]] else []
def jlog (l : Log) : Json := jp (l.flatMap jcall)
def jev (e : Ev) : Json := jp [toJson e.1, jvs e.2]
def keys : List (Option T) := [some xmlNS, some xmlnsNS, some (cs "u"), some (cs "v"), some [], none]
def jdict (d : Dict) : Json := jp (keys.map fun k => match d k with | none => jp [] | some x => jp [jo jt x])
def jpd (pend : Bool) (p : PD) : Json := jp ([jv p.factory, jv p.document, jv p.locator, jp (p.q.map jev), jo jn p.last, jo jev p.lastEv, jvs p.stack, jp (p.ctxs.map jdict), jdict p.cur, toJson p.shared,
  jo (fun l => jp (l.map fun x => jp [jt x.1, jv x.2])) p.xmlns, jp (p.given.map fun x => jp [jo jt x.1.1, jt x.1.2, jv x.2])] ++ if pend then [jo (fun l => jp (l.map jev)) p.pending] else [])
def ot (j : Json) : Except String (Option T) := ro rt j
def rev (j : Json) : Except String Ev := do return (← (← ix j 0).getStr?, ← rl rv (← ix j 1))
def runSeq (sax : Bool) (w : World) (last : Bool) : List Json → PD → Log → List Json → Except String (List Json × Log)
  | [], _, l, out => .ok (out.reverse, l)
  | s :: r, p, l, out => do
    let a (i : Nat) := ix s i
    let (f, p) ← (match ← (← a 0).getStr? with
      | "start" => do
        let as ← rl (fun p => do return (← rt (← ix p 0), ← rv (← ix p 1))) (← a 2)
        let n ← rt (← a 1)
        return (if sax then sStartElement w n as else startElement w n as, p)
      | "startNS" => do
        let as ← rl (fun p => do return ((← ot (← ix p 0), ← rt (← ix p 1)), ← rv (← ix p 2))) (← a 4)
        let (u, n, t) := (← ot (← a 1), ← rt (← a 2), ← ot (← a 3))
        return (if sax then sStartElementNS w u n t else startElementNS w u n t, { p with given := as })
      | "end" => return (if (match a 1 with | .ok (.bool true) => true | _ => false) then endElementNS else endElement, p)
      | "comment" => return (comment w (← rv (← a 1)), p)
      | "pi" => do let (t, d) := (← rv (← a 1), ← rv (← a 2)); return (if sax then sProcInst w t d else procInst w t d, p)
      | "chars" => do let t ← rv (← a 1); return (if sax then sCharacters w t else characters w t, p)
      | "white" => do let t ← rv (← a 1); return (if sax then sIgnorable w t else ignorableWhitespace w t, p)
      | "startDoc" => return (startDocument w, p)
      | "endDoc" => return (endDocument, p)
      | "clear" => return (clear, p)
      | "pop" => return (popC, p)
      | "locator" => return (setLocator (← rv (← a 1)), p)
      | "map" => return (startPrefixMapping (← ot (← a 1)) (← ot (← a 2)), p)
      | "unmap" => return (endPrefixMapping none, p)
      | x => throw x : Except String (M PD V × PD))
    let (z, p, l) := f p l
    runSeq sax w last r p l (jp [jr jv z, jpd (last || !r.isEmpty) p] :: out)
def jds (p : DS) : Json := jp [jv p.stream, jv p.parser, jv p.bufsize, jo (jpd true) p.pull, jo (jpd true) p.dropped, jn p.mode]
def runStream (w : FWorld) (q : World) : List Json → DS → Log → List Json → Except String (List Json × Log)
  | [], _, l, out => .ok (out.reverse, l)
  | s :: r, p, l, out => do
    let a (i : Nat) := ix s i
    let ev (z : Except E (Option Ev) × DS × Log) : Json × DS × Log := (jr (jo jev) z.1, z.2)
    let vv (z : Except E V × DS × Log) : Json × DS × Log := (jr jv z.1, z.2)
    let (j, p, l) ← (match ← (← a 0).getStr? with
      | "get" => return ev ((if p.mode = 0 then getEvent w 40 else if p.mode = 1 then slurp w else emitF) p l)
      | "emit" => return ev (emitF p l)
      | "clear" => return vv (streamClear p l)
      | "reset" => return vv (reset q p l)
      | "init" => return vv (streamInit q (← rv (← a 1)) (← rv (← a 2)) (← rv (← a 3)) p l)
      | x => throw x : Except String (Json × DS × Log))
    runStream w q r p l (jp [j, jds p] :: out)
def run (fn : String) (j : Json) : Except String Json := do
  let a ← field j "a"
  let ok (v : Json) : Except String Json := .ok (Json.mkObj [("ok", v)])
  let answers := (← (← ls (← ix a 0)).mapM (rans rv)).toArray
  let w := world answers
  let fin (r : Except E V × Unit × Log) : Except String Json := ok (jp [jr jv r.1, jlog r.2.2])
  match fn with
  | "domp.pull" =>
    let (out, l) ← runSeq (← (← ix a 1).getBool?) w (← (← ix a 2).getBool?) (← ls (← ix a 4)) (pdInit (← rv (← ix a 3))) [] []
    ok (jp [jp out, jlog l])
  | "domp.stream" =>
    let effs := (← rl (rl rev) (← ix a 1)).toArray
    let fw : FWorld := fun l c => (w l c, match c with
      | .meth (.obj _ _) _ _ => fun d => (effs.getD (l.filter seen).length []).foldl PD.emit d
      | _ => id)
    let (out, l) ← runStream fw w (← ls (← ix a 2)) {} [] []
    ok (jp [jp out, jlog l])
  | "domp.next" => fin (next w (.obj 0 true) () [])
  | "domp.expand" =>
    let pairs ← rl rev (← ix a 1)
    let pair : V → String × V := fun v => match v with | .obj n _ => (match pairs[n - 100]? with | some (t, [x]) => (t, x) | _ => ("", .none)) | _ => ("", .none)
    fin (expandNode w pair (.obj 0 true) (← rv (← ix a 2)) 60 () [])
  | "domp.parse" => fin (parse w (← rv (← ix a 1)) (← rv (← ix a 2)) (← rv (← ix a 3)) () [])
  | "domp.parseString" => fin (parseString w (← rv (← ix a 1)) (← rv (← ix a 2)) () [])
  | "domp.warning" => fin (ehWarning w (← rv (← ix a 1)) () [])
  | "domp.error" => ok (jr jv (ehError (← ro rerr (← ix a 1))))
  | _ => .error s!"unknown {fn}"
end PyLean.TextLibs.Dom.Pull
