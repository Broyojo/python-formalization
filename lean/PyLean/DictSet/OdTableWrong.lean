import PyLean.DictSet.OdTable

/-! Wrong functions for the statements of OdNode.lean and OdTable.lean, each refuted by the statement of the function it is a wrong
version of, on a small od: node `n` has the key `10 * n` and the hash 5. -/

namespace PyLean.DictSet.OdObj

open PyLean PyLean.JsonMod PyLean.JsonMod.Any
open PyLean.JsonMod.DecObj (JM Exn Out Then raise lift bind_run pure_run raise_run ite_run)

/-- An od with this list; the table is made for the keys object 1 and has the nodes in order. -/
def odOf (l : List Nat) (state : Nat := 7) : OdF Nat Nat Nat where
  first := l.head?
  last := l.getLast?
  next n := (l.idxOf? n).bind fun i => l[i + 1]?
  prev n := (l.idxOf? n).bind fun i => if i = 0 then none else l[i - 1]?
  key n := 10 * n
  hash _ := 5
  fast i := l[i]?
  fastSize := 8
  sentinel := some 1
  state := state

/-- Fields that can be compared. -/
def show' (od : OdF Nat Nat Nat) : List (Option Nat) × List Nat :=
  ([od.first, od.last, od.sentinel] ++ (List.range 6).map od.next ++ (List.range 6).map od.prev ++ (List.range 6).map od.fast,
    [od.fastSize, od.state] ++ (List.range 6).map od.key)

theorem odOf_nil : Lists (odOf []) [] := ⟨rfl, rfl, trivial, .nil⟩
theorem odOf_3 : Lists (odOf [1, 2, 3]) [1, 2, 3] := ⟨rfl, rfl, by simp only [Seg]; decide, by decide⟩

/-! ### The pointers -/

section
variable {O N K : Type} [DecidableEq N]

/-- At the other end; the old first node is not told; `od_state` stays; the end is only set in an empty list. -/
def ahW1 (n : N) (od : OdF O N K) : OdF O N K := addTail n od
def ahW2 (n : N) (od : OdF O N K) : OdF O N K := { addHead n od with prev := upd od.prev n none }
def ahW3 (n : N) (od : OdF O N K) : OdF O N K := { addHead n od with state := od.state }
def atW1 (n : N) (od : OdF O N K) : OdF O N K := addHead n od
def atW2 (n : N) (od : OdF O N K) : OdF O N K := { addTail n od with prev := od.prev }
def atW3 (n : N) (od : OdF O N K) : OdF O N K := { addTail n od with first := od.first }
/-- The last node stays the last; the node keeps its pointers; the neighbour before is not told; `od_state` stays. -/
def rmW1 (n : N) (od : OdF O N K) : OdF O N K := { removeNode n od with last := od.last }
def rmW2 (n : N) (od : OdF O N K) : OdF O N K := { removeNode n od with next := upd (removeNode n od).next n (od.next n) }
def rmW3 (n : N) (od : OdF O N K) : OdF O N K := { removeNode n od with next := upd od.next n none }
def rmW4 (n : N) (od : OdF O N K) : OdF O N K := { removeNode n od with state := od.state }
end

theorem ahW1_refuted : ¬AddHeadIs ahW1 := fun h => absurd (congrArg show' (addHead_unique h (odOf [1, 2, 3]) _ 4 odOf_3 (by decide))) (by decide)
theorem ahW2_refuted : ¬AddHeadIs ahW2 := fun h => absurd (congrArg show' (addHead_unique h (odOf [1, 2, 3]) _ 4 odOf_3 (by decide))) (by decide)
theorem ahW3_refuted : ¬AddHeadIs ahW3 := fun h => absurd (congrArg show' (addHead_unique h (odOf [1, 2, 3]) _ 4 odOf_3 (by decide))) (by decide)
theorem atW1_refuted : ¬AddTailIs atW1 := fun h => absurd (congrArg show' (addTail_unique h (odOf [1, 2, 3]) _ 4 odOf_3 (by decide))) (by decide)
theorem atW2_refuted : ¬AddTailIs atW2 := fun h => absurd (congrArg show' (addTail_unique h (odOf [1, 2, 3]) _ 4 odOf_3 (by decide))) (by decide)
theorem atW3_refuted : ¬AddTailIs atW3 := fun h => absurd (congrArg show' (addTail_unique h (odOf []) _ 4 odOf_nil (by decide))) (by decide)
theorem rmW1_refuted : ¬RemoveNodeIs rmW1 := fun h => absurd (congrArg show' (removeNode_unique h (odOf [1, 2, 3]) _ 3 odOf_3 (by decide))) (by decide)
theorem rmW2_refuted : ¬RemoveNodeIs rmW2 := fun h => absurd (congrArg show' (removeNode_unique h (odOf [1, 2, 3]) _ 2 odOf_3 (by decide))) (by decide)
theorem rmW3_refuted : ¬RemoveNodeIs rmW3 := fun h => absurd (congrArg show' (removeNode_unique h (odOf [1, 2, 3]) _ 2 odOf_3 (by decide))) (by decide)
theorem rmW4_refuted : ¬RemoveNodeIs rmW4 := fun h => absurd (congrArg show' (removeNode_unique h (odOf [1, 2, 3]) _ 4 odOf_3 (by decide))) (by decide)

/-! ### The functions that call others -/

/-- An od, the dict as the keys of its entries, its keys object, and what was let go. A lookup of 88 raises; there is no memory if
`full`. -/
structure TS where
  od : OdF Nat Nat Nat
  dict : List Nat
  keys : Nat := 1
  full : Bool := false
  log : List Nat := []

def tsWorld : NodeW TS Nat Nat Nat where
  ow := {
    keyError := fun k => .obj (k.getD 0)
    lookup := fun k _ s => if k = 88 then (.error (.obj 88), s) else (.ok (s.dict.idxOf? k), { s with log := s.log ++ [k] })
    keys := (·.keys)
    nentries := fun _ s => s.dict.length
    getIndex := fun _ _ => raise .fuel
    fastAt := fun i s => s.od.fast i
    first := (·.od.first), last := (·.od.last), next := fun n s => s.od.next n, prev := fun n s => s.od.prev n
    key := fun n s => s.od.key n, hashOf := fun n s => s.od.hash n
    odState := (·.od.state), size := (·.dict.length)
    hash := fun _ => pure 5
    clearNode := fun _ _ _ => raise .fuel
    dictPop := fun _ _ => pure none
    newRefNull := raise .fuel
    getItemRef := fun _ => pure none
    it := fun _ => ⟨false, none, 0, 0⟩, setIt := fun _ s => s
    resultFree := fun _ => false, recycle := fun a _ => pure a, newPair := fun a _ => pure a }
  log2 _ _ := 3
  od := (·.od)
  setOd od s := { s with od := od }
  newTable _ s := if s.full then (.error (.py (.named "MemoryError" "")), s) else (.ok (), s)
  newNode s := if s.full then (.error (.py (.named "MemoryError" "")), s) else (.ok 5, s)
  drop k s := { s with log := s.log ++ [1000 + k] }

theorem tsMem : Mem tsWorld := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

def view {α : Type} (r : Out TS Nat α) : Except (Exn Nat) α × (List (Option Nat) × List Nat) × List Nat := (r.1, show' r.2.od, r.2.log)

/-- `{10: _, 20: _, 30: _}`; the same with a table for another keys object. -/
def t3 : TS := { od := odOf [1, 2, 3], dict := [10, 20, 30] }
def tStale : TS := { t3 with od := { odOf [1, 2, 3] with fast := fun _ => none }, keys := 2 }
def t0 : TS := { od := odOf [], dict := [] }

section
variable {σ O N K : Type} [DecidableEq N] [DecidableEq K]

/-- No node in the table; the sentinel stays; the size stays; the table is there though a lookup raised. -/
def rsW1 (W : NodeW σ O N K) (n : Nat) : JM σ O Unit := do
  resizeP W n
  change (modOd W fun od => { od with fast := fun _ => none })
def rsW2 (W : NodeW σ O N K) (n : Nat) : JM σ O Unit := do
  let old ← read fun s => (W.od s).sentinel
  resizeP W n
  change (modOd W fun od => { od with sentinel := old })
def rsW3 (W : NodeW σ O N K) (n : Nat) : JM σ O Unit := do
  resizeP W n
  change (modOd W fun od => { od with fastSize := 2 * od.fastSize })
def rsW4 (W : NodeW σ O N K) (n : Nat) : JM σ O Unit := orElse (resizeP W n) (modOd W fun od => { od with fast := fun _ => none })

/-- Never a resize; always one; the index of the lookup for an empty table; an exception of the resize ignored. -/
def giW1 (W : NodeW σ O N K) (_ : Nat) (k : O) (h : Int) : JM σ O Nat := indexRawP W.ow k h
def giW2 (W : NodeW σ O N K) (n : Nat) (k : O) (h : Int) : JM σ O Nat := do
  resizeP W n
  indexRawP W.ow k h
def giW3 (W : NodeW σ O N K) (n : Nat) (k : O) (h : Int) : JM σ O Nat := fun s => match getIndexP W n k h s with
  | (.error _, s) => (.ok 0, s)
  | r => r

/-- A second node for a key that has one; the node is not put into the table; at the head of the list; a wrong hash. -/
def anW1 (W : NodeW σ O N K) (n : Nat) (k : O) (h : Int) : JM σ O Unit := do
  let i ← getIndexP W n k h
  let node ← W.newNode
  change (modOd W fun od => { addTail node { od with key := upd od.key node k, hash := upd od.hash node h } with fast := upd od.fast i (some node) })
def anW2 (W : NodeW σ O N K) (n : Nat) (k : O) (h : Int) : JM σ O Unit := do
  let i ← getIndexP W n k h
  let old ← read fun s => (W.od s).fast i
  addNewP W n k h
  change (modOd W fun od => { od with fast := upd od.fast i old })
def anW3 (W : NodeW σ O N K) (n : Nat) (k : O) (h : Int) : JM σ O Unit := do
  let i ← getIndexP W n k h
  if (← read fun s => (W.od s).fast i).isSome then return ()
  let node ← W.newNode
  change (modOd W fun od => { addHead node { od with key := upd od.key node k, hash := upd od.hash node h } with fast := upd od.fast i (some node) })

/-- The place in the table keeps the node; the key is not let go; the node that is passed is not looked at; a `KeyError` for a key
without a node; the key is let go first. -/
def cnW1 (W : NodeW σ O N K) (n : Nat) (x : Option N) (k : O) (h : Int) : JM σ O Unit := do
  let t ← read fun s => (W.od s).fast
  clearNodeP W n x k h
  change (modOd W fun od => { od with fast := t })
def cnW2 (W : NodeW σ O N K) (n : Nat) (x : Option N) (k : O) (h : Int) : JM σ O Unit := clearNodeP { W with drop := fun _ s => s } n x k h
def cnW3 (W : NodeW σ O N K) (n : Nat) (_ : Option N) (k : O) (h : Int) : JM σ O Unit := clearNodeP W n none k h
def cnW4 (W : NodeW σ O N K) (n : Nat) (x : Option N) (k : O) (h : Int) : JM σ O Unit := do
  let i ← getIndexP W n k h
  if (← read fun s => (W.od s).fast i).isNone then raise (W.ow.keyError (some k))
  clearNodeP W n x k h

/-- The table stays; the state stays; only the first key is let go. -/
def caW1 (W : NodeW σ O N K) (n : Nat) : JM σ O Unit := do
  let od ← read W.od
  clearNodesP W n
  change (modOd W fun o => { o with fast := od.fast, fastSize := od.fastSize, sentinel := od.sentinel })
def caW2 (W : NodeW σ O N K) (n : Nat) : JM σ O Unit := do
  let od ← read W.od
  clearNodesP W n
  change (modOd W fun o => { o with state := od.state })
def caW3 (W : NodeW σ O N K) (_ : Nat) : JM σ O Unit := do
  let f ← read fun s => (W.od s).first
  change (modOd W fun od => { od with fast := fun _ => none, fastSize := 0, sentinel := none, first := none, last := none })
  if let some n := f then change fun s => W.drop ((W.od s).key n) s
  change (modOd W fun od => { od with state := bump od.state })
end

theorem rsW1_refuted : ¬ResizeIs rsW1 := fun h => absurd (congrArg view (resize_unique h tsWorld tsMem 9 tStale)) (by decide +kernel)
theorem rsW2_refuted : ¬ResizeIs rsW2 := fun h => absurd (congrArg view (resize_unique h tsWorld tsMem 9 tStale)) (by decide +kernel)
theorem rsW3_refuted : ¬ResizeIs rsW3 := fun h => absurd (congrArg view (resize_unique h tsWorld tsMem 9 tStale)) (by decide +kernel)
theorem rsW4_refuted : ¬ResizeIs rsW4 := fun h => absurd (congrArg view (resize_unique h tsWorld tsMem 9 { t3 with full := true })) (by decide +kernel)
theorem giW1_refuted : ¬GetIndexIs giW1 := fun h => absurd (congrArg view (getIndex_unique h tsWorld tsMem 9 20 5 tStale)) (by decide +kernel)
theorem giW2_refuted : ¬GetIndexIs giW2 := fun h => absurd (congrArg view (getIndex_unique h tsWorld tsMem 9 20 5 t3)) (by decide +kernel)
theorem giW3_refuted : ¬GetIndexIs giW3 := fun h => absurd (congrArg view (getIndex_unique h tsWorld tsMem 9 88 5 t3)) (by decide +kernel)
theorem anW1_refuted : ¬AddNewIs anW1 := fun h => absurd (congrArg view (addNew_unique h tsWorld tsMem 9 20 5 t3)) (by decide +kernel)
theorem anW2_refuted : ¬AddNewIs anW2 := fun h => absurd (congrArg view (addNew_unique h tsWorld tsMem 9 40 5 t3)) (by decide +kernel)
theorem anW3_refuted : ¬AddNewIs anW3 := fun h => absurd (congrArg view (addNew_unique h tsWorld tsMem 9 40 5 t3)) (by decide +kernel)
theorem cnW1_refuted : ¬ClearNodeIs cnW1 := fun h => absurd (congrArg view (clearNode_unique h tsWorld tsMem 9 none 20 5 t3)) (by decide +kernel)
theorem cnW2_refuted : ¬ClearNodeIs cnW2 := fun h => absurd (congrArg view (clearNode_unique h tsWorld tsMem 9 none 20 5 t3)) (by decide +kernel)
theorem cnW3_refuted : ¬ClearNodeIs cnW3 := fun h => absurd (congrArg view (clearNode_unique h tsWorld tsMem 9 (some 1) 20 5 t3)) (by decide +kernel)
theorem cnW4_refuted : ¬ClearNodeIs cnW4 := fun h => absurd (congrArg view (clearNode_unique h tsWorld tsMem 9 none 40 5 t3)) (by decide +kernel)
theorem caW1_refuted : ¬ClearNodesIs caW1 := fun h => absurd (congrArg view (clearNodes_unique h tsWorld tsMem 9 t3)) (by decide +kernel)
theorem caW2_refuted : ¬ClearNodesIs caW2 := fun h => absurd (congrArg view (clearNodes_unique h tsWorld tsMem 9 t3)) (by decide +kernel)
theorem caW3_refuted : ¬ClearNodesIs caW3 := fun h => absurd (congrArg view (clearNodes_unique h tsWorld tsMem 9 t3)) (by decide +kernel)

section
variable {σ O N K : Type}
/-- Only the lengths; an answer false before the test of `od_state`; the keys of `b` on the left. -/
def keW1 (a b : σ → OdF O N K) (eq : O → O → JM σ O Bool) (n : Nat) : JM σ O Bool := keysEqualP a b (fun x y => do let _ ← eq x y; pure true) n
def keW2 (a b : σ → OdF O N K) (eq : O → O → JM σ O Bool) (n : Nat) : JM σ O Bool :=
  keysEqualP (fun s => { a s with state := 0 }) (fun s => { b s with state := 0 }) eq n
def keW3 (a b : σ → OdF O N K) (eq : O → O → JM σ O Bool) (n : Nat) : JM σ O Bool := keysEqualP b a eq n
end

/-- `==` counts the calls in `od_state`, or not. -/
def tEq (count : Bool) (x y : Nat) : JM TS Nat Bool := fun s =>
  (.ok (x = y), { s with log := s.log ++ [x, y], od := { s.od with state := if count then s.od.state + 1 else s.od.state } })

theorem keW1_refuted : ¬KeysEqualIs @keW1 := fun h =>
  absurd (congrArg view (keysEqual_unique h (·.od) (fun _ => odOf [1, 3, 2]) (tEq false) 9 t3)) (by decide +kernel)
theorem keW2_refuted : ¬KeysEqualIs @keW2 := fun h =>
  absurd (congrArg view (keysEqual_unique h (·.od) (fun _ => odOf [1, 3, 2]) (tEq true) 9 t3)) (by decide +kernel)
theorem keW3_refuted : ¬KeysEqualIs @keW3 := fun h =>
  absurd (congrArg view (keysEqual_unique h (·.od) (fun _ => odOf [1, 3, 2]) (tEq false) 9 t3)) (by decide +kernel)

end PyLean.DictSet.OdObj
