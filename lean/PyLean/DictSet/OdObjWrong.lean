import PyLean.DictSet.OdObjLaw

/-! Wrong functions for the bodies of OdObj.lean, each refuted by the statement of the body it is a wrong version of, on a small
od whose keys are numbers. -/

namespace PyLean.DictSet.OdObj

open PyLean PyLean.JsonMod PyLean.JsonMod.Any
open PyLean.JsonMod.DecObj (JM Exn Out Then raise lift bind_run pure_run raise_run ite_run)

/-! ### The od: three keys with one hash, and the state counts the calls of `hash` and `==` -/

/-- `hash` gives 5, for 99 it raises; `==` with 88 raises; 10 and 20 are equal to 1 and 2. -/
def numKeys : Keys Nat Nat where
  eq a b s := if b = 88 then (.error (.obj 88), s + 1) else (.ok (a = b || a * 10 = b), s + 1)
  hash a s := if a = 99 then (.error (.obj 99), s + 100) else (.ok 5, s + 100)
def numKeyErr : Option Nat → Exn Nat
  | some k => .obj (1000 + k)
  | none => .obj 999
abbrev NW : OdWorld (OdS Nat Nat) Nat (Nd Nat) Unit := dictW numKeys (fun _ => [0, 1, 2]) (fun a b => 10000 * a + b) numKeyErr

def nd (n : Nat) : Nd Nat := ⟨n, n, 5⟩
/-- `od = {1: 71, 2: 72, 3: 73}`, with an iterator. -/
def od3 (i : It Nat := ⟨true, some 2, 3, 3⟩) : OdS Nat Nat :=
  ⟨[some (1, 5, 71), some (2, 5, 72), some (3, 5, 73)], [nd 1, nd 2, nd 3], [some (nd 1), some (nd 2), some (nd 3), none], 3, i, 0⟩
def od0 : OdS Nat Nat := ⟨[], [], [none, none], 0, ⟨true, none, 0, 0⟩, 0⟩

section
variable {σ O N K : Type}

/-! ### The lookups -/

/-- 0 for a key that is not there; an exception taken for a key that is not there; always the next free index. -/
def rawW1 (W : OdWorld σ O N K) (k : O) (h : Int) : JM σ O Nat := indexRawP { W with nentries := fun _ _ => 0 } k h
def rawW2 (W : OdWorld σ O N K) (k : O) (h : Int) : JM σ O Nat := fun s => match indexRawP W k h s with
  | (.error _, s) => (.ok (W.nentries (W.keys s) s), s)
  | r => r
def rawW3 (W : OdWorld σ O N K) (_ : O) (_ : Int) : JM σ O Nat := read fun s => W.nentries (W.keys s) s

theorem rawW1_refuted : ¬IndexRawIs rawW1 := fun h => absurd (indexRaw_unique h NW 4 5 od3) (by decide +kernel)
theorem rawW2_refuted : ¬IndexRawIs rawW2 := fun h => absurd (indexRaw_unique h NW 88 5 od3) (by decide +kernel)
theorem rawW3_refuted : ¬IndexRawIs rawW3 := fun h => absurd (indexRaw_unique h NW 1 5 od3) (by decide +kernel)

/-- A lookup for an empty list too; an exception swallowed; always the first node. -/
def fhW1 (W : OdWorld σ O N K) (k : O) (h : Int) : JM σ O (Option N) := do
  let i ← W.getIndex k h
  read (W.fastAt i)
def fhW2 (W : OdWorld σ O N K) (k : O) (h : Int) : JM σ O (Option N) := fun s => match findHashP W k h s with
  | (.error _, s) => (.ok none, s)
  | r => r
def fhW3 (W : OdWorld σ O N K) (k : O) (h : Int) : JM σ O (Option N) := do
  let _ ← findHashP W k h
  read W.first

/-- An od without nodes whose dict has a key. -/
def odNoNodes : OdS Nat Nat := { od3 with nodes := [] }

theorem fhW1_refuted : ¬FindHashIs fhW1 := fun h => absurd (findHash_unique h NW 20 5 odNoNodes) (by decide +kernel)
theorem fhW2_refuted : ¬FindHashIs fhW2 := fun h => absurd (findHash_unique h NW 88 5 od3) (by decide +kernel)
theorem fhW3_refuted : ¬FindHashIs fhW3 := fun h => absurd (findHash_unique h NW 2 5 od3) (by decide +kernel)

/-- `hash` for an empty list too; `hash` called twice; an exception of `hash` swallowed. -/
def fnW1 (W : OdWorld σ O N K) (k : O) : JM σ O (Option N) := do
  let h ← W.hash k
  findHashP W k h
def fnW2 (W : OdWorld σ O N K) (k : O) : JM σ O (Option N) := do
  if (← read W.first).isNone then return none
  let _ ← W.hash k
  findP W k
def fnW3 (W : OdWorld σ O N K) (k : O) : JM σ O (Option N) := fun s => match findP W k s with
  | (.error _, s) => (.ok none, s)
  | r => r

theorem fnW1_refuted : ¬FindIs fnW1 := fun h => absurd (find_unique h NW 1 od0) (by decide +kernel)
theorem fnW2_refuted : ¬FindIs fnW2 := fun h => absurd (find_unique h NW 1 od3) (by decide +kernel)
theorem fnW3_refuted : ¬FindIs fnW3 := fun h => absurd (find_unique h NW 99 od3) (by decide +kernel)

/-! ### `pop` and `popitem` -/

/-- The entry stays in the dict; the node stays in the list; no `KeyError`; `failobj` not looked at; the dict first. -/
def pkW1 (W : OdWorld σ O N K) (k : O) (f : Option O) (h : Int) : JM σ O O :=
  popkeyP { W with dictPop := fun k h => do
    match ← W.lookup k h with
    | none => pure none
    | some _ => W.getItemRef k } k f h
def pkW2 (W : OdWorld σ O N K) (k : O) (f : Option O) (h : Int) : JM σ O O := popkeyP { W with clearNode := fun _ _ _ => pure () } k f h
def pkW3 (W : OdWorld σ O N K) (k : O) (f : Option O) (h : Int) : JM σ O O := popkeyP W k (some (f.getD k)) h
def pkW4 (W : OdWorld σ O N K) (k : O) (_ : Option O) (h : Int) : JM σ O O := popkeyP W k none h
def pkW5 (W : OdWorld σ O N K) (k : O) (f : Option O) (h : Int) : JM σ O O := do
  match ← W.dictPop k h with
  | some v => do
    if let some n ← findHashP W k h then W.clearNode n k h
    pure v
  | none => popkeyP W k f h

theorem pkW1_refuted : ¬PopkeyIs pkW1 := fun h => absurd (popkey_unique h NW 1 none 5 od3) (by decide +kernel)
theorem pkW2_refuted : ¬PopkeyIs pkW2 := fun h => absurd (popkey_unique h NW 1 none 5 od3) (by decide +kernel)
theorem pkW3_refuted : ¬PopkeyIs pkW3 := fun h => absurd (popkey_unique h NW 4 none 5 od3) (by decide +kernel)
theorem pkW4_refuted : ¬PopkeyIs pkW4 := fun h => absurd (popkey_unique h NW 4 (some 6) 5 od3) (by decide +kernel)
theorem pkW5_refuted : ¬PopkeyIs pkW5 := fun h => absurd (popkey_unique h NW 1 none 5 od3) (by decide +kernel)

/-- Always the last pair; key and value swapped; nothing removed; another text for an empty od. -/
def piW1 (W : OdWorld σ O N K) (_ : Bool) : JM σ O (O × O) := popitemP W true
def piW2 (W : OdWorld σ O N K) (last : Bool) : JM σ O (O × O) := do
  let p ← popitemP W last
  return (p.2, p.1)
def piW3 (W : OdWorld σ O N K) (last : Bool) : JM σ O (O × O) := fun s => ((popitemP W last s).1, s)
def piW4 (W : OdWorld σ O N K) (last : Bool) : JM σ O (O × O) := do
  if (← read W.first).isNone then raise (.py (.keyError "'popitem(): dictionary is empty'"))
  popitemP W last

theorem piW1_refuted : ¬PopitemIs piW1 := fun h => absurd (popitem_unique h NW false od3) (by decide +kernel)
theorem piW2_refuted : ¬PopitemIs piW2 := fun h => absurd (popitem_unique h NW true od3) (by decide +kernel)
theorem piW3_refuted : ¬PopitemIs piW3 := fun h => absurd (popitem_unique h NW true od3) (by decide +kernel)
theorem piW4_refuted : ¬PopitemIs piW4 := fun h => absurd (popitem_unique h NW true od0) (by decide +kernel)

/-! ### The iterator -/

/-- Always forwards; no test of `od_state`; a changed size lets the od go; the key stays the current one after a `KeyError`; the
new key is the result. -/
def nkW1 (W : OdWorld σ O N K) (_ : Bool) : JM σ O (Option O) := nextkeyP W false
def nkW2 (W : OdWorld σ O N K) (r : Bool) : JM σ O (Option O) := nextkeyP { W with odState := fun s => (W.it s).st } r
def nkW3 (W : OdWorld σ O N K) (r : Bool) : JM σ O (Option O) := fun s => match nextkeyP W r s with
  | (.error e, s) => (.error e, if (W.it s).size = -1 then dropOd W s else s)
  | x => x
def nkW4 (W : OdWorld σ O N K) (r : Bool) : JM σ O (Option O) := fun s => match nextkeyP W r s with
  | (.error e, s') => (.error e, if (W.it s').cur.isNone then W.setIt (W.it s) s' else s')
  | x => x
def nkW5 (W : OdWorld σ O N K) (r : Bool) : JM σ O (Option O) := do
  let _ ← nextkeyP W r
  read fun s => (W.it s).cur

theorem nkW1_refuted : ¬NextkeyIs nkW1 := fun h => absurd (nextkey_unique h NW true od3) (by decide +kernel)
theorem nkW2_refuted : ¬NextkeyIs nkW2 := fun h => absurd (nextkey_unique h NW false (od3 ⟨true, some 2, 3, 2⟩)) (by decide +kernel)
theorem nkW3_refuted : ¬NextkeyIs nkW3 := fun h => absurd (nextkey_unique h NW false (od3 ⟨true, some 2, 2, 3⟩)) (by decide +kernel)
theorem nkW4_refuted : ¬NextkeyIs nkW4 := fun h => absurd (nextkey_unique h NW false (od3 ⟨true, some 4, 3, 3⟩)) (by decide +kernel)
theorem nkW5_refuted : ¬NextkeyIs nkW5 := fun h => absurd (nextkey_unique h NW false od3) (by decide +kernel)

/-- Keys for `values()`; the pair swapped; a missing entry is the end; the iterator goes on after a `KeyError`. -/
def inW1 (W : OdWorld σ O N K) (k : Kind) : JM σ O (Option O) := iternextP W { k with values := k.values && k.keys }
def inW2 (W : OdWorld σ O N K) (k : Kind) : JM σ O (Option O) := iternextP { W with newPair := fun a b => W.newPair b a } k
def inW3 (W : OdWorld σ O N K) (k : Kind) : JM σ O (Option O) := do
  match ← nextkeyP W k.reversed with
  | none => return none
  | some key =>
    if k.values = false then return some key
    match ← orElse (W.getItemRef key) (dropBoth W) with
    | none => return none
    | some v => if k.keys then return some (← W.newPair key v) else return some v
def inW4 (W : OdWorld σ O N K) (k : Kind) : JM σ O (Option O) := do
  match ← nextkeyP W k.reversed with
  | none => return none
  | some key =>
    if k.values = false then return some key
    match ← W.getItemRef key with
    | none => raise (W.keyError (some key))
    | some v => if k.keys then return some (← W.newPair key v) else return some v

/-- An od with a node for 2 whose entry says 2 is not in the dict any more: the free index has the node. -/
def odGone : OdS Nat Nat := { od3 with ents := [some (1, 5, 71)], fast := [some (nd 1), some (nd 2), none, none], it := ⟨true, some 2, 1, 3⟩ }

theorem inW1_refuted : ¬IternextIs inW1 := fun h => absurd (iternext_unique h NW ⟨false, true, false⟩ od3) (by decide +kernel)
theorem inW2_refuted : ¬IternextIs inW2 := fun h => absurd (iternext_unique h NW ⟨true, true, false⟩ od3) (by decide +kernel)
theorem inW3_refuted : ¬IternextIs inW3 := fun h => absurd (iternext_unique h NW ⟨false, true, false⟩ odGone) (by decide +kernel)
theorem inW4_refuted : ¬IternextIs inW4 := fun h => absurd (iternext_unique h NW ⟨false, true, false⟩ odGone) (by decide +kernel)

end

/-! ### `odict_dealloc` -/

open PyLean.TypeObj.MethObj (WRef ftClearWeakrefs)

section
variable {σ α : Type}

/-- No callback; the callbacks before the `__dict__`; the nodes before the callbacks; the dict first. -/
def dW1 (d : DeadOd σ α) (s : σ) : σ × List (TypeObj.ObjProto.Exn α) := odictDealloc { d with weakrefs := fun _ => [] } s
def dW2 (d : DeadOd σ α) (s : σ) : σ × List (TypeObj.ObjProto.Exn α) :=
  let (s, xs) := ftClearWeakrefs (d.weakrefs s) s
  ((odictDealloc { d with weakrefs := fun _ => [] } s).1, xs)
def dW3 (d : DeadOd σ α) (s : σ) : σ × List (TypeObj.ObjProto.Exn α) :=
  odictDealloc { d with nodeKeys := [], instDict := none } (d.nodeKeys.foldl (fun s k => d.drop k s)
    (d.instDict.toList.foldl (fun s k => d.drop k s) s))
def dW4 (d : DeadOd σ α) (s : σ) : σ × List (TypeObj.ObjProto.Exn α) :=
  odictDealloc { d with dictDealloc := id } (d.dictDealloc s)

/-- The state is the log. -/
def dead3 : DeadOd (List Nat) Nat where
  drop o s := s ++ [o]
  instDict := some 7
  weakrefs _ := [.basic, .cb fun alive s => (s ++ [if alive then 0 else 50], none)]
  nodeKeys := [1, 2]
  dictDealloc s := s ++ [90]

theorem dW1_refuted : ¬DeallocIs @dW1 := fun h =>
  absurd (congrArg Prod.fst ((h _ _ dead3 []).trans (dealloc_is _ _ dead3 []).symm)) (by decide +kernel)
theorem dW2_refuted : ¬DeallocIs @dW2 := fun h =>
  absurd (congrArg Prod.fst ((h _ _ dead3 []).trans (dealloc_is _ _ dead3 []).symm)) (by decide +kernel)
theorem dW3_refuted : ¬DeallocIs @dW3 := fun h =>
  absurd (congrArg Prod.fst ((h _ _ dead3 []).trans (dealloc_is _ _ dead3 []).symm)) (by decide +kernel)
theorem dW4_refuted : ¬DeallocIs @dW4 := fun h =>
  absurd (congrArg Prod.fst ((h _ _ dead3 []).trans (dealloc_is _ _ dead3 []).symm)) (by decide +kernel)

end
end PyLean.DictSet.OdObj
