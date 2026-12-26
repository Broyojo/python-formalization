import PyLean.DiffCore
import PyLean.DictSet.OdObjLaw

/-! The cases of difftest/dictset_odict_any.py. A program of operations on one od and one iterator answers with the outcome and the
calls of `__hash__` and `__eq__` of every operation, and with the entries of the dict at the end. -/

namespace PyLean.DictSet.OdObj

open Lean PyLean PyLean.JsonMod PyLean.Diff
open PyLean.JsonMod.DecObj (JM Exn Out)

inductive Ob
  | key (n : Nat)
  | val (n : Nat)
  | pair (a b : Ob)
  | err (n : Nat)
  | keyErr (o : Ob)
  deriving DecidableEq, Inhabited

/-- `acts`: does the next call raise? With no act left, or muted, a call does not. -/
structure Wk where
  muted : Bool := false
  acts : List Bool := []
  calls : Nat := 0
  log : Array Json := #[]

partial def encOb : Ob → Json
  | .key n => Json.arr #["k", toJson n]
  | .val n => toJson n
  | .pair a b => Json.arr #["p", encOb a, encOb b]
  | .err n => Json.arr #["err", toJson n]
  | .keyErr o => Json.arr #["KeyError", encOb o]

def call {α : Type} (what : Json) (a : α) : JM Wk Ob α := fun w =>
  if w.muted then (.ok a, w) else
  let w' := { w with acts := w.acts.tail, calls := w.calls + 1, log := w.log.push what }
  if w.acts.head?.getD false then (.error (.obj (.err w.calls)), w') else (.ok a, w')

def poolKeys (hash cls : Array Nat) : Keys Wk Ob where
  eq
    | .key a, .key b => call (Json.arr #["eq", toJson a, toJson b]) (cls[a]! == cls[b]!)
    | _, _ => pure false
  hash
    | .key a => call (Json.arr #["hash", toJson a]) hash[a]!
    | _ => pure 0

/-- The slots of an index table of size `2 ^ lg` that a lookup of `hash` meets, up to an empty one, and where that is. -/
def slots (table : Array (Option Nat)) (hash : Nat) : Nat → Nat → Nat → List Nat × Nat
  | 0, _, i => ([], i)
  | n + 1, perturb, i => match table[i]! with
    | none => ([], i)
    | some ix =>
      let perturb := perturb / 32
      let (l, e) := slots table hash n perturb ((i * 5 + perturb + 1) % table.size)
      (ix :: l, e)

/-- The table after `n` insertions, which are in the order of the entries also after it has grown. Deleted entries stay named. -/
def tableOf (hashes : List Nat) : Array (Option Nat) :=
  let n := hashes.length
  let size := if n ≤ 5 then 8 else if n ≤ 10 then 16 else 32
  (hashes.zipIdx).foldl (fun t (h, ix) => t.set! (slots t h 1000 h (h % size)).2 (some ix)) (.replicate size none)

def encOut (r : Except (Exn Ob) (Option Ob)) : Json := match r with
  | .ok none => Json.null
  | .ok (some o) => encOb o
  | .error (.obj o) => Json.arr #["raise", encOb o]
  | .error (.py (.keyError m)) => Json.arr #["raise", "KeyError", m]
  | .error (.py (.named n m)) => Json.arr #["raise", n, m]
  | .error _ => "?"

def kindOf (j : Json) : Except String Kind := do
  let a ← j.getArr?
  return ⟨← a[0]!.getBool?, ← a[1]!.getBool?, ← a[2]!.getBool?⟩

def runOps (j : Json) : Except String Json := do
  let nats (n : String) : Except String (Array Nat) := do (← (← field j n).getArr?).mapM (·.getNat?)
  let hash ← nats "hash"
  let cls ← nats "cls"
  let init ← nats "init"
  let table := tableOf (init.toList.map fun k => hash[k]!)
  let probe (h : Int) := (slots table h.toNat 1000 h.toNat (h.toNat % table.size)).1
  let W := dictW (poolKeys hash cls) probe .pair fun o => .obj (.keyErr (o.getD (.val 0)))
  let acts ← (← (← field j "acts").getArr?).mapM (·.getBool?)
  let nodes : List (Nd Ob) := init.toList.map fun k => ⟨k, .key k, hash[k]!⟩
  let mut s : OdS Wk Ob :=
    { ents := init.toList.map fun k => some (.key k, (hash[k]! : Int), .val (100 + k)), nodes := nodes,
      fast := nodes.map some ++ [none, none], st := nodes.length, w := { acts := acts.toList } }
  let mut kind : Kind := ⟨true, false, false⟩
  let mut res : Array Json := #[]
  let mute (b : Bool) (s : OdS Wk Ob) : OdS Wk Ob := { s with w := { s.w with muted := b } }
  for op in ← (← field j "ops").getArr? do
    let a ← op.getArr?
    let name ← a[0]!.getStr?
    let before := s.w.log.size
    let mut r : Except (Exn Ob) (Option Ob) := .ok none
    match name with
    | "del" | "ddel" =>
      let k ← a[1]!.getNat?
      let h : Int := hash[k]!
      let (_, s') := (do
        if name = "del" then
          if let some n ← findHashP W (.key k) h then W.clearNode n (.key k) h
        let _ ← W.dictPop (.key k) h
        pure () : JM (OdS Wk Ob) Ob Unit) (mute true s)
      s := mute false s'
    | "set" =>
      let k ← a[1]!.getNat?
      let v ← a[2]!.getNat?
      let (i, s') := lookupD (poolKeys hash cls) probe (.key k) hash[k]! (mute true s)
      s := mute false s'
      if let .ok (some i) := i then
        s := { s with ents := s.ents.modify i fun e => e.map fun (k, h, _) => (k, h, .val v) }
    | "iter" =>
      kind ← kindOf a[1]!
      s := { s with it := startIt kind s }
    | "next" => (r, s) := iternextP W kind s
    | "pop" =>
      let k := Ob.key (← a[1]!.getNat?)
      let f ← match a[2]! with
        | .null => pure none
        | v => some <$> .val <$> v.getNat?
      (r, s) := (do
        let h ← W.hash k
        some <$> popkeyP W k f h : JM (OdS Wk Ob) Ob (Option Ob)) s
    | "popitem" =>
      let last ← a[1]!.getBool?
      (r, s) := (do
        let p ← popitemP W last
        return some (.pair p.1 p.2) : JM (OdS Wk Ob) Ob (Option Ob)) s
    | _ => throw s!"unknown op {name}"
    res := res.push (Json.arr #[encOut r, Json.arr (s.w.log.extract before s.w.log.size)])
  let ents := s.ents.filterMap fun e => e.map fun (k, _, v) => Json.arr #[encOb k, encOb v]
  return Json.mkObj [("ok", Json.arr #[Json.arr res, Json.arr ents.toArray])]

/-! ### `odict_dealloc`: objects with a reference count, whose finalizer is in the log -/

structure Heap where
  refs : List (Nat × Nat)
  log : Array Json := #[]

def dropRef (o : Nat) (h : Heap) : Heap :=
  let n := (h.refs.lookup o).getD 0
  { refs := (o, n - 1) :: h.refs.filter (·.1 ≠ o),
    log := if n = 1 then h.log.push (Json.arr #["del", toJson o]) else h.log }

def runDealloc (j : Json) : Except String Json := do
  let nats (n : String) : Except String (List Nat) := do return (← (← (← field j n).getArr?).mapM (·.getNat?)).toList
  let ents ← nats "ents"
  let nodes ← nats "nodes"
  let inst ← match ← field j "inst" with
    | .null => pure none
    | v => some <$> v.getNat?
  let refs ← (← (← field j "refs").getArr?).toList.mapM fun r => match r with
    | .null => pure (TypeObj.MethObj.WRef.basic : TypeObj.MethObj.WRef Heap Nat)
    | r => do
      let i ← r.getArrVal? 0 >>= (·.getNat?)
      let raises ← r.getArrVal? 1 >>= (·.getBool?)
      return .cb fun alive h => ({ h with log := h.log.push (Json.arr #["cb", toJson i, toJson alive]) },
        if raises then some { cls := "ValueError", msg := toString i } else none)
  let d : DeadOd Heap Nat := {
    drop := dropRef, instDict := inst, weakrefs := fun _ => refs, nodeKeys := nodes,
    dictDealloc := fun h => ents.foldl (fun h o => dropRef o h) h }
  let all := ents ++ nodes ++ inst.toList
  let start : Heap := { refs := all.eraseDups.map fun o => (o, all.count o) }
  let (h, xs) := odictDealloc d start
  return Json.mkObj [("ok", Json.arr #[Json.arr h.log, Json.arr (xs.toArray.map fun e => toJson e.msg)])]

def runOd (fn : String) (j : Json) : Except String Json :=
  if fn = "odany.ops" then runOps j else runDealloc j

end PyLean.DictSet.OdObj
