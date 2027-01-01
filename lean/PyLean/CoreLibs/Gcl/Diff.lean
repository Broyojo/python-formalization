import PyLean.DiffCore
import PyLean.CoreLibs.Gcl.Real
import PyLean.CoreLibs.Gta.Diff

/-! Difftest of Gcl, difftest/corelibs_gcl.py: after each call the answer, the exception, what was called, and the generators with their frames -/

namespace PyLean.CoreLibs.Gcl.Diff

open Lean PyLean PyLean.Diff
open PyLean.CoreLibs.Flp (Exc T cs)
open PyLean.CoreLibs.Gcl.Real
open PyLean.CoreLibs.Gta.Diff (nats orNull int?)

abbrev J := Except String
def bit (b : Bool) : String := if b then "1" else "0"
def tok (o : O) : String := if o.startsWith "code" then "code" else o
def sOpt : Option O → String | none => "NULL" | some o => tok o
def sExc : X → String | .out e => e | .msg c t => s!"{c}: {String.ofList t}" | .key k => s!"key {k}"
def below (r : IFr O) : List (Option O) := r.fast.take (r.sp.getD 0)
def sIfr (r : IFr O) : String := s!"{r.owner} {tok r.code} {sOpt r.func} {sOpt r.globals} {sOpt r.locals} [{", ".intercalate ((below r).map sOpt)}] {r.lasti} {bit r.obj.isSome} {bit !r.prev.isEmpty}"
def sBare (r : IFr O) : String := s!"({r.sp.getD 0}, {bit r.func.isSome}, {bit r.locals.isSome}, {bit r.obj.isSome}, {bit !r.prev.isEmpty})"
def sAns : Ans O → String
  | .value v none => tok v
  | .value v (some e) => s!"{tok v} left {sExc e}"
  | .null none => "NULL"
  | .null (some e) => "raise " ++ sExc e
def own (k : Nat) (s : R) : Bool := (s.objs s!"n{k}").frame == s!"d{k}"
def sGen (s : R) (k : Nat) : String :=
  let g := s.gens s!"g{k}"; let r := s.ifr s!"f{k}"; let n := s.objs s!"n{k}"
  s!"S{g.state} {bit g.exc.isSome} " ++ (if g.state ≠ 5 then sIfr r else sBare r) ++
    (if s.out.held.contains k then s!" / {bit (own k s)} {sOpt n.back} {bit n.tracked}" ++ (if own k s then " " ++ sIfr (s.ifr n.frame) else "") else "")
/-- The arguments that a frame still has: that of a generator that is not cleared, or that of a frame object that is held -/
def living (s : R) (gens vals : Nat) : List O :=
  let l := (List.range gens).flatMap fun k => (if (s.gens s!"g{k}").state ≠ 5 then below (s.ifr s!"f{k}") else []) ++ (if s.out.held.contains k && own k s then below (s.ifr s!"d{k}") else [])
  ((List.range vals).map (s!"v{·}")).filter fun v => l.contains (some v) || l.contains (some ("c:" ++ v))
def alive (s : R) (gens vals : Nat) : String := "alive " ++ " ".intercalate (living s gens vals)
/-- The arguments that die in a call, in this order: each at the last reference that is given up. A function in a variable holds the cell of the first argument, which stands in the first place and goes last. -/
def dying (s s' : R) (gens vals : Nat) : List O :=
  let l := (s'.dropped.drop s.dropped.length).map fun o => if o.startsWith "c:" then (o.drop 2).toString else o
  let rec last : List O → List O | [] => [] | o :: l => if l.contains o then last l else o :: last l
  (last l).filter fun o => o.startsWith "v" && !(living s' gens vals).contains o
def step (W : World O Out) (o : Json) (s : R) : J (String × R) := do
  let k ← (← o.getObjVal? "g").getNat?
  let g := s!"g{k}"
  let u (r : Except X Unit × R) : String × R := match r with | (.ok (), s) => ("None", s) | (.error e, s) => ("raise " ++ sExc e, s)
  match ← (← o.getObjVal? "op").getStr? with
  | "close" => let (r, s) := close_ W g s; return (sAns r, s)
  | "clear" => return if !s.out.held.contains k then ("no frame", s) else if own k s then ("None", clearLocals_ s!"d{k}" s) else u (genClear_ W g s)
  | "hold" =>
    if s.out.held.contains k then return ("frame", s)
    if (s.gens g).state = 5 then return ("None", s)
    let s := (frameObject_ W s!"f{k}" s).2
    return ("frame", { s with out := { s.out with held := k :: s.out.held } })
  | "drop" => return ("None", { s with out := { s.out with held := s.out.held.filter (· ≠ k) } })
  | op => throw op
def objs0 : O → FObj O := fun n => ⟨s!"f{num n}", none, false⟩
def blank : IFr O := ⟨0, "", none, none, none, none, [], none, 0, none, []⟩
def go (j : Json) : J Json := do
  let arr (j : Json) (k : String) : J (List Json) := do return (← (← j.getObjVal? k).getArr?).toList
  let N (j : Json) (k : String) : J Nat := do (← j.getObjVal? k).getNat?
  let S (j : Json) (k : String) : J String := do (← j.getObjVal? k).getStr?
  let B (j : Json) (k : String) : J Bool := do (← j.getObjVal? k).getBool?
  let word (t : String) : Option O := if t = "NULL" then none else some t
  let gs ← arr j "gens"
  let rs ← gs.mapM fun g => do
    let kind := match ← S g "kind" with | "coro" => 1 | "agen" => 2 | _ => 0
    let p ← S g "point"
    let react ← S g "react"
    return ({ kind := kind, coroutine := kind == 1, first := ← N g "first", unit := (← N g "op", ← N g "arg"), react := if p = "try" || p = "fromtry" then some react else none
              arg0 := s!"v{(← nats (← g.getObjVal? "args")).headD 0}", closes := ← B g "closes", bad := ← orNull Json.getNat? (← g.getObjVal? "bad") } : Recipe)
  let ifrs ← gs.zipIdx.mapM fun (g, k) => do
    let fast ← (← arr g "fast").mapM fun x => do return word (← x.getStr?)
    match ← arr g "rest" with
    | [ow, _, fn, gl, lo, la, ob, pr] =>
      return ({ owner := ← ow.getNat?, code := s!"code{k}", func := word (← fn.getStr?), globals := word (← gl.getStr?), builtins := none, locals := word (← lo.getStr?), fast := fast, sp := some fast.length, lasti := ← la.getInt?
                obj := if (← ob.getNat?) = 1 then some s!"n{k}" else none, prev := if (← pr.getNat?) = 1 then ["x"] else [] } : IFr O)
    | _ => throw "rest"
  let patched ← gs.mapM fun g => B g "patch"
  let states ← gs.mapM fun g => N g "state"
  let W := world rs
  let room : IFr O := { blank with fast := List.replicate 60 none }
  let mut s : R := { ifr := fun f => if f.startsWith "d" then room else (ifrs[num f]?).getD blank, objs := objs0, gens := fun g => ⟨(states[num g]?).getD 5, none⟩, prof := none, seq := 0, out := { tool := ← B j "tool" } }
  let mut out := #[]
  let mut gone : List Nat := []
  let vals ← N j "vals"
  for o in ← arr j "ops" do
    let k ← N o "g"
    if gone.contains k then out := out.push (.str "skip"); continue
    let prof ← orNull Json.getNat? (← o.getObjVal? "prof")
    s := { s with prof := prof.map (s!"f{·}"), out := { s.out with log := [] } }
    let seq := s.seq
    let slow := (← S o "op") = "close" && (s.gens s!"g{k}").state = 2 && !(patched.getD k false)
    let whole := (← S o "op") ∈ ["close", "clear"] && (s.gens s!"g{k}").state ≠ 5 && !(s.out.held.contains k && own k s)
    let old := s
    let (r, s') ← step W o s
    s := s'
    if slow || s.out.log.contains "thrown" || s.out.log.contains "unwind" then gone := k :: gone
    let shown := "[" ++ ", ".intercalate (s.out.log.map fun t => if t.contains '\'' then "\"" ++ t ++ "\"" else "'" ++ t ++ "'") ++ "]"
    let p := if gone.contains k then [] else [s!"{match s.prof with | none => "NULL" | some f => "G" ++ toString (num f)} +{s.seq - seq}"]
    let l := (List.range gs.length).map fun i => if gone.contains i then "lost" else sGen s i
    out := out.push (.str (" | ".intercalate ([r, shown] ++ p ++ l ++ (if gone.contains k then [] else [s!"memory {bit ((old.ifr s!"f{k}").fast == (s.ifr s!"f{k}").fast)}"]) ++
      (if gone.isEmpty then [alive s gs.length vals] ++ (if whole then ["died " ++ " ".intercalate (dying old s gs.length vals)] else []) else []))))
  return Json.mkObj [("ok", .arr out)]

/-- A function whose frame object is held returns to those that have called it. -/
def ret (j : Json) : J Json := do
  let bools (k : String) : J (List Bool) := do (← (← j.getObjVal? k).getArr?).toList.mapM (·.getBool?)
  let via ← bools "via"
  let object ← bools "object"
  let held ← (← j.getObjVal? "held").getBool?
  let fast ← (← (← j.getObjVal? "fast").getArr?).toList.mapM fun x => do let t ← x.getStr?; return if t = "NULL" then none else some t
  let prev := (List.range via.length).tail.flatMap fun k => (if via.getD k false then ["i"] else []) ++ [s!"f{k}"]
  let W := world []
  let r (f : O) : IFr O := if f = "i" then { blank with owner := 3 } else if f.startsWith "d" then { blank with fast := List.replicate 60 none } else
    { blank with fast := if f = "f0" then fast else [], sp := some (if f = "f0" then fast.length else 0), lasti := 9, prev := if f = "f0" then prev else [], obj := if object.getD (num f) false || (held && f = "f0") then some s!"n{num f}" else none }
  let s : R := { ifr := r, objs := objs0, gens := fun _ => ⟨5, none⟩, prof := none, seq := 0, out := { held := if held then [0] else [] } }
  let s := clearExceptCode_ W "f0" s
  if !held then return Json.mkObj [("ok", .arr #[.str "None"])]
  let o := s.objs "n0"; let q := s.ifr o.frame
  return Json.mkObj [("ok", .arr #[.str s!"{bit (o.frame == "d0")} {q.owner} {bit !q.prev.isEmpty} [{", ".intercalate ((below q).map sOpt)}] {bit q.obj.isSome} back {match o.back with | none => "NULL" | some b => "F" ++ toString (num b)} {bit o.tracked}"])]
def handler : Handler := fun fn j => if fn = "run" then some (go j) else if fn = "ret" then some (ret j) else none
end PyLean.CoreLibs.Gcl.Diff
