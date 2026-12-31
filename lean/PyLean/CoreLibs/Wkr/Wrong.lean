import PyLean.CoreLibs.Wkr.Proofs
import PyLean.CoreLibs.Hamt.NodeWrong

/-! Functions that a person could write in the place of those of Objects/weakrefobject.c, and that the laws refuse -/

namespace PyLean.CoreLibs.Wkr

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt
open PyLean.CoreLibs.Cvar (step)

/-- The weak references, the list of each object, the objects on their way out, the pending exception, and a log of what is asked of the outside -/
structure WS where
  wr : List (Nat × (Ty × Ref Nat))
  lists : List (Nat × List Nat)
  zero : List Nat
  exc : Option Nat
  log : List (List Nat) := []
def note (l : List Nat) (s : WS) : WS := { s with log := s.log ++ [l] }
instance : Code String := ⟨fun s => s.toList.map fun c => (c.toNat : Int)⟩
/-- With the class and the text of an exception -/
instance {α : Type} [Code α] : Code (Except (Exc Nat) α) := ⟨fun x => match x with | .ok a => -15 :: code a | .error (.out e) => [-16, e] | .error (.new c t) => -17 :: code c ++ code t⟩
instance : Code Ty := ⟨fun t => match t with | .ref => [1] | .proxy => [2] | .callable => [3] | .sub n => [4, n]⟩
instance : Code (Ref Nat) := ⟨fun x => code x.obj ++ code x.cb ++ [x.hash]⟩
instance : Code WS := ⟨fun s => code s.wr ++ -31 :: code s.lists ++ -32 :: code s.zero ++ -33 :: code s.exc ++ -34 :: code s.log⟩
def rf (n : Nat) (s : WS) : Ty × Ref Nat := (s.wr.lookup n).getD (.ref, ⟨none, none, -1⟩)
def codes (t : String) : List Nat := t.toList.map Char.toNat
/-- The methods of the object 3 raise. 5 has no list, 4 is no iterator and has a long name, 2 can be called. The callback 51 raises. -/
def A0 : World Nat Nat WS where
  isWr o s := (s.wr.lookup o).isSome
  ty o s := (rf o s).1
  ref o s := (rf o s).2
  putRef o x s := { s with wr := s.wr.map fun p => if p.1 = o then (o, (p.2.1, x)) else p }
  newRef t x s := (200 + s.wr.length, { s with wr := s.wr ++ [(200 + s.wr.length, (t, x))] })
  supports o _ := decide (o < 10 ∧ o ≠ 5)
  list o s := (s.lists.lookup o).getD []
  putList o l s := { s with lists := s.lists.map fun p => if p.1 = o then (o, l) else p }
  zero o s := decide (o ∈ s.zero)
  drop o := note [1, o]
  free o := note [2, o]
  none := 900
  notImpl := 902
  ofBool b := if b then 904 else 903
  tpName o _ := if o = 4 then String.ofList (List.replicate 210 'x') else "T"
  fullName _ _ := "m.T"
  addr o := o
  isStr o _ := decide (o = 60)
  isIter o _ := decide (o ≠ 4)
  callable o _ := decide (o = 2)
  text _ _ := "nm"
  hash o s := (if o = 3 then .error 1 else .ok (70 + o), note [3, o] s)
  name o s := (if o = 3 then .error 2 else .ok (if o = 2 then none else if o = 4 then some 61 else some 60), note [4, o] s)
  compare a b c s := (if a = 3 then .error 3 else .ok 80, note [5, a, b, match c with | .lt => 0 | .le => 1 | .eq => 2 | .ne => 3 | .gt => 4 | .ge => 5] s)
  api f a s := (if a.head? = some 3 then .error 4 else .ok 81, note (6 :: codes f ++ a) s)
  method o m s := (if o = 3 then .error 5 else .ok 82, note (7 :: o :: codes m) s)
  setAttr o n v s := (if o = 3 then .error 6 else .ok (), note (8 :: o :: n :: v.toList) s)
  truth o s := (if o = 3 then .error 7 else .ok (o = 2), note [9, o] s)
  contains o v s := (if o = 3 then .error 8 else .ok true, note [10, o, v] s)
  length o s := (if o = 3 then .error 9 else .ok 6, note [11, o] s)
  setItem o k v s := (if o = 3 then .error 10 else .ok (), note [12, o, k, v] s)
  delItem o k s := (if o = 3 then .error 11 else .ok (), note [13, o, k] s)
  iter o s := (if o = 3 then .error 12 else .ok 83, note [14, o] s)
  next o s := (if o = 3 then .error 13 else .ok (some 84), note [15, o] s)
  call c r s := (if c = 51 then .error 14 else .ok 85, note [16, c, r] s)
  unraisable e t o := note (17 :: e :: t.length :: o.toList)
  takeExc s := (s.exc, { s with exc := none })
  putExc e s := { s with exc := e }
  newTuple n s := (.ok (), note [18, n] s)
  file := "w.c"
/-- No memory for a tuple -/
def A1 : World Nat Nat WS := { A0 with newTuple := fun n s => (.error 15, note [18, n] s) }
/-- The objects 1, 2, 3, 4 live, 8 and 9 are on their way out. The references 105, 106, 107, 114 are dead. -/
def s0 : WS where
  wr := [(100, .ref, ⟨some 1, none, -1⟩), (101, .proxy, ⟨some 1, none, -1⟩), (102, .ref, ⟨some 1, some 50, -1⟩), (103, .sub 0, ⟨some 1, none, -1⟩), (104, .ref, ⟨some 1, some 51, -1⟩), (105, .ref, ⟨none, none, 33⟩), (106, .ref, ⟨none, none, -1⟩), (107, .proxy, ⟨none, none, -1⟩),
    (108, .ref, ⟨some 3, none, -1⟩), (109, .proxy, ⟨some 3, none, -1⟩), (110, .callable, ⟨some 2, none, -1⟩), (111, .ref, ⟨some 9, none, -1⟩), (112, .proxy, ⟨some 4, none, -1⟩), (114, .ref, ⟨none, some 50, -1⟩), (115, .ref, ⟨some 4, none, -1⟩), (116, .proxy, ⟨some 1, some 50, -1⟩), (117, .proxy, ⟨some 9, none, -1⟩),
    (120, .ref, ⟨some 8, none, -1⟩), (121, .proxy, ⟨some 8, none, -1⟩), (122, .ref, ⟨some 8, some 51, -1⟩), (123, .ref, ⟨some 8, some 50, -1⟩), (124, .sub 0, ⟨some 8, none, -1⟩)]
  lists := [(1, [100, 101, 116, 104, 102, 103]), (2, [110]), (3, [108, 109]), (4, [115, 112]), (8, [120, 121, 122, 123, 124]), (9, [111, 117])]
  zero := [8, 9]
  exc := some 44
/-- The references 100 and 123 are on their way out too. -/
def sOut : WS := { s0 with zero := [8, 9, 100, 123] }
def rdiff {α : Type} [Code α] (p q : L Nat WS α) (n : Nat) (s : WS) : Bool := match p.run n s, q.run n s with | some y, some z => decide (code y ≠ code z) | _, _ => false
theorem noC {α : Type} [Code α] {A : Res Nat WS α → Prop} {p q : L Nat WS α} {s} (h : ∀ y, A y ↔ Gives p s y) (g : ∀ y, A y ↔ Gives q s y) (d : rdiff q p 30 s = true) : False := by
  unfold rdiff at d
  cases hq : q.run 30 s with
  | none => rw [hq] at d; cases d
  | some y => cases hp : p.run 30 s with
    | none => rw [hq, hp] at d; cases d
    | some z =>
      rw [hq, hp] at d
      have := gives_one ⟨30, hp⟩ ((h y).1 ((g y).2 ⟨30, hq⟩))
      subst this; exact absurd rfl (of_decide_eq_true d)
section
variable {O E S : Type}
/-- The reference with other fields -/
def modRef (W : World O E S) (r : O) (f : Ref O → Ref O) : L E S Unit := step fun s => W.putRef r (f (W.ref r s)) s
/-- An exception of the outside is taken for the answer x. -/
def calm {α : Type} (x : α) (f : Op E S α) : Op E S α := fun s => match f s with | (.error _, s) => (.ok x, s) | r => r
/-- What is given back is forgotten. -/
def keeps (W : World O E S) : World O E S := { W with drop := fun _ s => s }
/-- Nothing is on its way out. -/
def allLive (W : World O E S) : World O E S := { W with zero := fun _ _ => false }
/-- x for a dead weak reference -/
def whenDead {α : Type} (W : World O E S) (r : O) (x : L E S α) (p : L E S α) : L E S α := withS fun s => if W.isWr r s = true ∧ (getRef W r s).isNone = true then x else p
/-- What a weak reference leads to, or the object -/
def through (W : World O E S) (x : O) (s : S) : O := (getRef W x s).getD x
variable [DecidableEq O]
/-- PyObject_ClearWeakRefs() with other callbacks -/
def clearWith (W : World O E S) (f : List (O × Option O) → List (O × Option O)) (o : Option O) : L E S Unit := match o with
  | none => return ()
  | some o => do
    clearBasics W o
    let n ← count_ W o
    let exc ← make W.takeExc
    let _ ← try_ (W.newTuple (n * 2))
    let items ← collect W o
    callAll W (f items)
    step (dropItems W items)
    step (W.putExc exc)
/-- Each callback is called when its reference goes. -/
def clearAtOnce (W : World O E S) (o : O) : L E S Unit := loop (fun _ : Unit => withS fun s => match W.list o s with
  | [] => return .inr ()
  | r :: _ => do
    match ← clearHeld_ W r true with
    | none => return .inl ()
    | some cb => do callback_ W r cb; return .inl ()) ()
/-- The callbacks go too. -/
def clearBoth (W : World O E S) (o : O) : L E S Unit := loop (fun _ : Unit => withS fun s => match W.list o s with
  | [] => return .inr ()
  | r :: _ => do clear_ W r; return .inl ()) ()
def clearFirst (W : World O E S) (o : O) : L E S Unit := withS fun s => match W.list o s with | [] => return () | r :: _ => clearRef_ W r
end
/-- One less -/
theorem count_wrong1 : ¬Law { fns with count := fun W o => do let n ← count_ W o; return n - 1 } := fun q => noC (fun y => law.count A0 1 s0 y) (fun y => q.count A0 1 s0 y) (by decide +kernel)
/-- Only those with a callback -/
theorem count_wrong2 : ¬Law { fns with count := fun W o => withS fun s => return ((W.list o s).filter fun r => (W.ref r s).cb.isSome).length } := fun q => noC (fun y => law.count A0 1 s0 y) (fun y => q.count A0 1 s0 y) (by decide +kernel)
/-- An object that has no list is refused -/
theorem count_wrong3 : ¬Law { fns with count := fun W o => withS fun s => if W.supports o s = false then fail "TypeError" "no list" else count_ W o } := fun q => noC (fun y => law.count A0 5 s0 y) (fun y => q.count A0 5 s0 y) (by decide +kernel)
/-- The hash 0 -/
theorem init_wrong1 : ¬Law { fns with init := fun o cb => ⟨some o, cb, 0⟩ } := fun q => absurd (q.init 1 (some 2)).2.2 (by decide +kernel)
/-- The callback is dropped -/
theorem init_wrong2 : ¬Law { fns with init := fun o _ => ⟨some o, none, -1⟩ } := fun q => absurd (q.init 1 (some 2)).2.1 (by decide +kernel)
/-- It begins dead -/
theorem init_wrong3 : ¬Law { fns with init := fun _ cb => ⟨none, cb, -1⟩ } := fun q => absurd (q.init 1 (some 2)).1 (by decide +kernel)
/-- The callback stays in it -/
theorem clearHeld_wrong1 : ¬Law { fns with clearHeld := fun W r w => withS fun s => do let _ ← clearHeld_ W r false; return if w = true then (W.ref r s).cb else none } := fun q => noC (fun y => (law.clearHeld A0 102 s0 y).1) (fun y => (q.clearHeld A0 102 s0 y).1) (by decide +kernel)
/-- It stays in the list -/
theorem clearHeld_wrong2 : ¬Law { fns with clearHeld := fun W r w => withS fun s => do modRef W r fun x => { x with obj := none, cb := if w = true then none else x.cb }; return if w = true then (W.ref r s).cb else none } := fun q => noC (fun y => (law.clearHeld A0 102 s0 y).1) (fun y => (q.clearHeld A0 102 s0 y).1) (by decide +kernel)
/-- The callback goes when it is not asked for -/
theorem clearHeld_wrong3 : ¬Law { fns with clearHeld := fun W r _ => clearHeld_ W r true } := fun q => noC (fun y => (law.clearHeld A0 102 s0 y).2) (fun y => (q.clearHeld A0 102 s0 y).2) (by decide +kernel)
/-- A dead one keeps its callback -/
theorem clearHeld_wrong4 : ¬Law { fns with clearHeld := fun W r w => withS fun s => if (W.ref r s).obj.isNone = true then return none else clearHeld_ W r w } := fun q => noC (fun y => (law.clearHeld A0 114 s0 y).1) (fun y => (q.clearHeld A0 114 s0 y).1) (by decide +kernel)
/-- The callback is not given back -/
theorem clear_wrong1 : ¬Law { fns with clear := fun W r => do let _ ← clearHeld_ W r true; return () } := fun q => noC (fun y => law.clear A0 102 s0 y) (fun y => q.clear A0 102 s0 y) (by decide +kernel)
/-- The callback stays -/
theorem clear_wrong2 : ¬Law { fns with clear := fun W r => clearRef_ W r } := fun q => noC (fun y => law.clear A0 102 s0 y) (fun y => q.clear A0 102 s0 y) (by decide +kernel)
/-- The callback is called -/
theorem clear_wrong3 : ¬Law { fns with clear := fun W r => do match ← clearHeld_ W r true with | none => return () | some cb => callback_ W r cb } := fun q => noC (fun y => law.clear A0 102 s0 y) (fun y => q.clear A0 102 s0 y) (by decide +kernel)
/-- The callback is not given back -/
theorem gcClear_wrong1 : ¬Law { fns with gcClear := fun W r => do let _ ← clearHeld_ W r true; return () } := fun q => noC (fun y => law.gcClear A0 102 s0 y) (fun y => q.gcClear A0 102 s0 y) (by decide +kernel)
/-- The callback stays -/
theorem gcClear_wrong2 : ¬Law { fns with gcClear := fun W r => clearRef_ W r } := fun q => noC (fun y => law.gcClear A0 102 s0 y) (fun y => q.gcClear A0 102 s0 y) (by decide +kernel)
/-- The callback is called -/
theorem gcClear_wrong3 : ¬Law { fns with gcClear := fun W r => do match ← clearHeld_ W r true with | none => return () | some cb => callback_ W r cb } := fun q => noC (fun y => law.gcClear A0 102 s0 y) (fun y => q.gcClear A0 102 s0 y) (by decide +kernel)
/-- It is freed -/
theorem gcClear_wrong4 : ¬Law { fns with gcClear := fun W r => dealloc_ W r } := fun q => noC (fun y => law.gcClear A0 102 s0 y) (fun y => q.gcClear A0 102 s0 y) (by decide +kernel)
/-- The callback goes -/
theorem clearRef_wrong1 : ¬Law { fns with clearRef := fun W r => clear_ W r } := fun q => noC (fun y => law.clearRef A0 102 s0 y) (fun y => q.clearRef A0 102 s0 y) (by decide +kernel)
/-- One with a callback stays alive -/
theorem clearRef_wrong2 : ¬Law { fns with clearRef := fun W r => withS fun s => if (W.ref r s).cb.isSome = true then return () else clearRef_ W r } := fun q => noC (fun y => law.clearRef A0 102 s0 y) (fun y => q.clearRef A0 102 s0 y) (by decide +kernel)
/-- It stays in the list -/
theorem clearRef_wrong3 : ¬Law { fns with clearRef := fun W r => modRef W r fun x => { x with obj := none } } := fun q => noC (fun y => law.clearRef A0 102 s0 y) (fun y => q.clearRef A0 102 s0 y) (by decide +kernel)
/-- It is not freed -/
theorem dealloc_wrong1 : ¬Law { fns with dealloc := fun W r => clear_ W r } := fun q => noC (fun y => law.dealloc A0 102 s0 y) (fun y => q.dealloc A0 102 s0 y) (by decide +kernel)
/-- It is freed first -/
theorem dealloc_wrong2 : ¬Law { fns with dealloc := fun W r => do step (W.free r); clear_ W r } := fun q => noC (fun y => law.dealloc A0 102 s0 y) (fun y => q.dealloc A0 102 s0 y) (by decide +kernel)
/-- The callback is not given back -/
theorem dealloc_wrong3 : ¬Law { fns with dealloc := fun W r => do clearRef_ W r; step (W.free r) } := fun q => noC (fun y => law.dealloc A0 102 s0 y) (fun y => q.dealloc A0 102 s0 y) (by decide +kernel)
/-- The callback is called -/
theorem dealloc_wrong4 : ¬Law { fns with dealloc := fun W r => do (match ← clearHeld_ W r true with | none => return () | some cb => callback_ W r cb); step (W.free r) } := fun q => noC (fun y => law.dealloc A0 102 s0 y) (fun y => q.dealloc A0 102 s0 y) (by decide +kernel)
/-- It is not freed -/
theorem proxyDealloc_wrong1 : ¬Law { fns with proxyDealloc := fun W r => clear_ W r } := fun q => noC (fun y => law.proxyDealloc A0 116 s0 y) (fun y => q.proxyDealloc A0 116 s0 y) (by decide +kernel)
/-- It is freed first -/
theorem proxyDealloc_wrong2 : ¬Law { fns with proxyDealloc := fun W r => do step (W.free r); clear_ W r } := fun q => noC (fun y => law.proxyDealloc A0 116 s0 y) (fun y => q.proxyDealloc A0 116 s0 y) (by decide +kernel)
/-- The callback is not given back -/
theorem proxyDealloc_wrong3 : ¬Law { fns with proxyDealloc := fun W r => do clearRef_ W r; step (W.free r) } := fun q => noC (fun y => law.proxyDealloc A0 116 s0 y) (fun y => q.proxyDealloc A0 116 s0 y) (by decide +kernel)
/-- The callback is called -/
theorem proxyDealloc_wrong4 : ¬Law { fns with proxyDealloc := fun W r => do (match ← clearHeld_ W r true with | none => return () | some cb => callback_ W r cb); step (W.free r) } := fun q => noC (fun y => law.proxyDealloc A0 116 s0 y) (fun y => q.proxyDealloc A0 116 s0 y) (by decide +kernel)
/-- ReferenceError for a dead one -/
theorem vectorcall_wrong1 : ¬Law { fns with vectorcall := fun W r a k => if a.length = 0 ∧ k.length = 0 then whenDead W r (fail "ReferenceError" "weakly-referenced object no longer exists") (vectorcall_ W r a k) else vectorcall_ W r a k } := fun q => noC (fun y => law.vectorcall A0 106 [] [] s0 y) (fun y => q.vectorcall A0 106 [] [] s0 y) (by decide +kernel)
/-- Arguments are not looked at -/
theorem vectorcall_wrong2 : ¬Law { fns with vectorcall := fun W r _ k => vectorcall_ W r [] k } := fun q => noC (fun y => law.vectorcall A0 100 [1] [] s0 y) (fun y => q.vectorcall A0 100 [1] [] s0 y) (by decide +kernel)
/-- The arguments are counted before the keywords -/
theorem vectorcall_wrong3 : ¬Law { fns with vectorcall := fun W r a k => if a.length ≠ 0 then vectorcall_ W r a [] else vectorcall_ W r a k } := fun q => noC (fun y => law.vectorcall A0 100 [1] [("a", 2)] s0 y) (fun y => q.vectorcall A0 100 [1] [("a", 2)] s0 y) (by decide +kernel)
/-- An object on its way out is given -/
theorem vectorcall_wrong4 : ¬Law { fns with vectorcall := fun W r a k => vectorcall_ (allLive W) r a k } := fun q => noC (fun y => law.vectorcall A0 111 [] [] s0 y) (fun y => q.vectorcall A0 111 [] [] s0 y) (by decide +kernel)
/-- It is not kept -/
theorem hashHeld_wrong1 : ¬Law { fns with hashHeld := fun W r => withS fun s => do let h ← hash_ W r; modRef W r fun x => { x with hash := (W.ref r s).hash }; return h } := fun q => noC (fun y => law.hashHeld A0 100 s0 y) (fun y => q.hashHeld A0 100 s0 y) (by decide +kernel)
/-- A dead one has none even when it is known -/
theorem hashHeld_wrong2 : ¬Law { fns with hashHeld := fun W r => whenDead W r (fail "TypeError" "weak object has gone away") (hash_ W r) } := fun q => noC (fun y => law.hashHeld A0 105 s0 y) (fun y => q.hashHeld A0 105 s0 y) (by decide +kernel)
/-- 0 for a dead one -/
theorem hashHeld_wrong3 : ¬Law { fns with hashHeld := fun W r => withS fun s => if (W.ref r s).hash = -1 then whenDead W r (return 0) (hash_ W r) else hash_ W r } := fun q => noC (fun y => law.hashHeld A0 106 s0 y) (fun y => q.hashHeld A0 106 s0 y) (by decide +kernel)
/-- An exception is dropped -/
theorem hashHeld_wrong4 : ¬Law { fns with hashHeld := fun W r => hash_ { W with hash := fun o => calm 0 (W.hash o) } r } := fun q => noC (fun y => law.hashHeld A0 108 s0 y) (fun y => q.hashHeld A0 108 s0 y) (by decide +kernel)
/-- It is not kept -/
theorem hash_wrong1 : ¬Law { fns with hash := fun W r => withS fun s => do let h ← hash_ W r; modRef W r fun x => { x with hash := (W.ref r s).hash }; return h } := fun q => noC (fun y => law.hash A0 100 s0 y) (fun y => q.hash A0 100 s0 y) (by decide +kernel)
/-- A dead one has none even when it is known -/
theorem hash_wrong2 : ¬Law { fns with hash := fun W r => whenDead W r (fail "TypeError" "weak object has gone away") (hash_ W r) } := fun q => noC (fun y => law.hash A0 105 s0 y) (fun y => q.hash A0 105 s0 y) (by decide +kernel)
/-- 0 for a dead one -/
theorem hash_wrong3 : ¬Law { fns with hash := fun W r => withS fun s => if (W.ref r s).hash = -1 then whenDead W r (return 0) (hash_ W r) else hash_ W r } := fun q => noC (fun y => law.hash A0 106 s0 y) (fun y => q.hash A0 106 s0 y) (by decide +kernel)
/-- An exception is dropped -/
theorem hash_wrong4 : ¬Law { fns with hash := fun W r => hash_ { W with hash := fun o => calm 0 (W.hash o) } r } := fun q => noC (fun y => law.hash A0 108 s0 y) (fun y => q.hash A0 108 s0 y) (by decide +kernel)
/-- The name is left out -/
theorem repr_wrong1 : ¬Law { fns with repr := fun W r => repr_ { W with name := fun _ s => (.ok none, s) } r } := fun q => noC (fun y => law.repr A0 100 s0 y) (fun y => q.repr A0 100 s0 y) (by decide +kernel)
/-- An exception of the name is dropped -/
theorem repr_wrong2 : ¬Law { fns with repr := fun W r => repr_ { W with name := fun o => calm none (W.name o) } r } := fun q => noC (fun y => law.repr A0 108 s0 y) (fun y => q.repr A0 108 s0 y) (by decide +kernel)
/-- A name that is not a str is shown -/
theorem repr_wrong3 : ¬Law { fns with repr := fun W r => repr_ { W with isStr := fun _ _ => true } r } := fun q => noC (fun y => law.repr A0 115 s0 y) (fun y => q.repr A0 115 s0 y) (by decide +kernel)
/-- ReferenceError for a dead one -/
theorem repr_wrong4 : ¬Law { fns with repr := fun W r => whenDead W r (fail "ReferenceError" "weakly-referenced object no longer exists") (repr_ W r) } := fun q => noC (fun y => law.repr A0 106 s0 y) (fun y => q.repr A0 106 s0 y) (by decide +kernel)
/-- The object is not given back -/
theorem repr_wrong5 : ¬Law { fns with repr := fun W r => repr_ (keeps W) r } := fun q => noC (fun y => law.repr A0 100 s0 y) (fun y => q.repr A0 100 s0 y) (by decide +kernel)
/-- Only identity counts -/
theorem compare_wrong1 : ¬Law { fns with compare := fun W v w _ => return W.ofBool (decide (v = w)) } := fun q => noC (fun y => law.compare A0 100 102 .eq s0 y) (fun y => q.compare A0 100 102 .eq s0 y) (by decide +kernel)
/-- Two dead ones are equal -/
theorem compare_wrong2 : ¬Law { fns with compare := fun W v w c => withS fun s => if (getRef W v s).isNone = true ∧ (getRef W w s).isNone = true then return W.ofBool (decide (c = .eq)) else compare_ W v w c } := fun q => noC (fun y => law.compare A0 105 106 .eq s0 y) (fun y => q.compare A0 105 106 .eq s0 y) (by decide +kernel)
/-- `!=` asks for `==` -/
theorem compare_wrong3 : ¬Law { fns with compare := fun W v w _ => compare_ W v w .eq } := fun q => noC (fun y => law.compare A0 100 102 .ne s0 y) (fun y => q.compare A0 100 102 .ne s0 y) (by decide +kernel)
/-- TypeError for `<` -/
theorem compare_wrong4 : ¬Law { fns with compare := fun W v w c => if c = .lt then fail "TypeError" "no order" else compare_ W v w c } := fun q => noC (fun y => law.compare A0 100 102 .lt s0 y) (fun y => q.compare A0 100 102 .lt s0 y) (by decide +kernel)
/-- `<` goes to the objects -/
theorem compare_wrong5 : ¬Law { fns with compare := fun W v w c => withS fun s => op (W.compare (through W v s) (through W w s) c) } := fun q => noC (fun y => law.compare A0 100 102 .lt s0 y) (fun y => q.compare A0 100 102 .lt s0 y) (by decide +kernel)
/-- The live one is not given back -/
theorem compare_wrong6 : ¬Law { fns with compare := fun W v w c => compare_ (keeps W) v w c } := fun q => noC (fun y => law.compare A0 100 106 .eq s0 y) (fun y => q.compare A0 100 106 .eq s0 y) (by decide +kernel)
/-- No proxy behind a reference -/
theorem basics_wrong1 : ¬Law { fns with basics := fun W l s => ((basics_ W l s).1, none) } := fun q => absurd (((q.basics A0 [100, 101] s0).2 101).trans ((law.basics A0 [100, 101] s0).2 101).symm) (by decide +kernel)
/-- The callback is not looked at -/
theorem basics_wrong2 : ¬Law { fns with basics := fun W l s => match l with | h :: _ => if isRefTy (W.ty h s) = true then (some h, none) else (none, none) | [] => (none, none) } := fun q => absurd (((q.basics A0 [102] s0).1 102).trans ((law.basics A0 [102] s0).1 102).symm) (by decide +kernel)
/-- One of a subclass is basic -/
theorem basics_wrong3 : ¬Law { fns with basics := fun W l s => match l with | h :: _ => if (W.ref h s).cb.isNone = true then (some h, none) else (none, none) | [] => (none, none) } := fun q => absurd (((q.basics A0 [103] s0).1 103).trans ((law.basics A0 [103] s0).1 103).symm) (by decide +kernel)
/-- A callable proxy is not basic -/
theorem basics_wrong4 : ¬Law { fns with basics := fun W l s => ((basics_ W l s).1, match (basics_ W l s).2 with | some p => if W.ty p s = .callable then none else some p | none => none) } := fun q => absurd (((q.basics A0 [110] s0).2 110).trans ((law.basics A0 [110] s0).2 110).symm) (by decide +kernel)
/-- At the head -/
theorem insertAfter_wrong1 : ¬Law { fns with insertAfter := fun new _ l => new :: l } := fun q => absurd (q.insertAfter 9 1 [5] [7] (by decide)) (by decide +kernel)
/-- At the end -/
theorem insertAfter_wrong2 : ¬Law { fns with insertAfter := fun new _ l => l ++ [new] } := fun q => absurd (q.insertAfter 9 1 [5] [7] (by decide)) (by decide +kernel)
/-- In the place of the other -/
theorem insertAfter_wrong3 : ¬Law { fns with insertAfter := fun new prev l => l.map fun x => if x = prev then new else x } := fun q => absurd (q.insertAfter 9 1 [5] [7] (by decide)) (by decide +kernel)
/-- At the end -/
theorem insertHead_wrong1 : ¬Law { fns with insertHead := fun new l => l ++ [new] } := fun q => absurd (q.insertHead 9 [5, 7]) (by decide +kernel)
/-- Twice -/
theorem insertHead_wrong2 : ¬Law { fns with insertHead := fun new l => new :: new :: l } := fun q => absurd (q.insertHead 9 [5, 7]) (by decide +kernel)
/-- In the place of the first -/
theorem insertHead_wrong3 : ¬Law { fns with insertHead := fun new l => new :: l.tail } := fun q => absurd (q.insertHead 9 [5, 7]) (by decide +kernel)
/-- The callback is not looked at -/
theorem reuse_wrong1 : ¬Law { fns with reuse := fun W l t _ s => reuse_ W l t none s } := fun q => absurd ((q.reuse A0 [100] .ref (some 50) s0 100).trans (law.reuse A0 [100] .ref (some 50) s0 100).symm) (by decide +kernel)
/-- A subclass gets the basic one -/
theorem reuse_wrong2 : ¬Law { fns with reuse := fun W l t cb s => match t with | .sub _ => reuse_ W l .ref cb s | t => reuse_ W l t cb s } := fun q => absurd ((q.reuse A0 [100] (.sub 0) none s0 100).trans (law.reuse A0 [100] (.sub 0) none s0 100).symm) (by decide +kernel)
/-- One on its way out is used -/
theorem reuse_wrong3 : ¬Law { fns with reuse := fun W l t cb s => reuse_ (allLive W) l t cb s } := fun q => absurd ((q.reuse A0 [100] .ref none sOut 100).trans (law.reuse A0 [100] .ref none sOut 100).symm) (by decide +kernel)
/-- A proxy is asked for and the reference given -/
theorem reuse_wrong4 : ¬Law { fns with reuse := fun W l _ cb s => reuse_ W l .ref cb s } := fun q => absurd ((q.reuse A0 [100, 101] .proxy none s0 100).trans (law.reuse A0 [100, 101] .proxy none s0 100).symm) (by decide +kernel)
/-- The callback is not looked at -/
theorem isBasicRef_wrong1 : ¬Law { fns with isBasicRef := fun W r s => isRefTy (W.ty r s) } := fun q => absurd ((q.isBasicRef A0 102 s0).trans (law.isBasicRef A0 102 s0).symm) (by decide +kernel)
/-- One of a subclass -/
theorem isBasicRef_wrong2 : ¬Law { fns with isBasicRef := fun W r s => (W.ref r s).cb.isNone && !isProxyTy (W.ty r s) } := fun q => absurd ((q.isBasicRef A0 103 s0).trans (law.isBasicRef A0 103 s0).symm) (by decide +kernel)
/-- A proxy -/
theorem isBasicRef_wrong3 : ¬Law { fns with isBasicRef := fun W r s => (W.ref r s).cb.isNone } := fun q => absurd ((q.isBasicRef A0 101 s0).trans (law.isBasicRef A0 101 s0).symm) (by decide +kernel)
/-- The callback is not looked at -/
theorem isBasicProxy_wrong1 : ¬Law { fns with isBasicProxy := fun W r s => isProxyTy (W.ty r s) } := fun q => absurd ((q.isBasicProxy A0 116 s0).trans (law.isBasicProxy A0 116 s0).symm) (by decide +kernel)
/-- Not a callable one -/
theorem isBasicProxy_wrong2 : ¬Law { fns with isBasicProxy := fun W r s => (W.ref r s).cb.isNone && decide (W.ty r s = .proxy) } := fun q => absurd ((q.isBasicProxy A0 110 s0).trans (law.isBasicProxy A0 110 s0).symm) (by decide +kernel)
/-- A reference -/
theorem isBasicProxy_wrong3 : ¬Law { fns with isBasicProxy := fun W r s => (W.ref r s).cb.isNone } := fun q => absurd ((q.isBasicProxy A0 100 s0).trans (law.isBasicProxy A0 100 s0).symm) (by decide +kernel)
/-- No proxies -/
theorem isBasic_wrong1 : ¬Law { fns with isBasic := isBasicRef_ } := fun q => absurd ((q.isBasic A0 101 s0).trans (law.isBasic A0 101 s0).symm) (by decide +kernel)
/-- No references -/
theorem isBasic_wrong2 : ¬Law { fns with isBasic := isBasicProxy_ } := fun q => absurd ((q.isBasic A0 100 s0).trans (law.isBasic A0 100 s0).symm) (by decide +kernel)
/-- The callback is not looked at -/
theorem isBasic_wrong3 : ¬Law { fns with isBasic := fun W r s => isRefTy (W.ty r s) || isProxyTy (W.ty r s) } := fun q => absurd ((q.isBasic A0 102 s0).trans (law.isBasic A0 102 s0).symm) (by decide +kernel)
/-- Always at the head -/
theorem insert_wrong1 : ¬Law { fns with insert := fun _ new l _ => new :: l } := fun q => absurd ((q.insert A0 102 [100, 101] s0 (insert_ A0 102 [100, 101] s0)).symm.trans (law.insert A0 102 [100, 101] s0 (insert_ A0 102 [100, 101] s0))) (by decide +kernel)
/-- At the end -/
theorem insert_wrong2 : ¬Law { fns with insert := fun _ new l _ => l ++ [new] } := fun q => absurd ((q.insert A0 102 [100, 101, 104] s0 (insert_ A0 102 [100, 101, 104] s0)).symm.trans (law.insert A0 102 [100, 101, 104] s0 (insert_ A0 102 [100, 101, 104] s0))) (by decide +kernel)
/-- A basic reference behind the proxy -/
theorem insert_wrong3 : ¬Law { fns with insert := fun W new l s => insertAfter_ new ((basics_ W l s).2.getD new) l } := fun q => absurd ((q.insert A0 100 [101, 104] s0 (insert_ A0 100 [101, 104] s0)).symm.trans (law.insert A0 100 [101, 104] s0 (insert_ A0 100 [101, 104] s0))) (by decide +kernel)
/-- A basic proxy at the head -/
theorem insert_wrong4 : ¬Law { fns with insert := fun W new l s => if isBasicProxy_ W new s = true then new :: l else insert_ W new l s } := fun q => absurd ((q.insert A0 101 [100] s0 (insert_ A0 101 [100] s0)).symm.trans (law.insert A0 101 [100] s0 (insert_ A0 101 [100] s0))) (by decide +kernel)
/-- The callback is dropped -/
theorem alloc_wrong1 : ¬Law { fns with alloc := fun W t o _ => alloc_ W t o none } := fun q => noC (fun y => law.alloc A0 .ref 1 (some 50) s0 y) (fun y => q.alloc A0 .ref 1 (some 50) s0 y) (by decide +kernel)
/-- The class is dropped -/
theorem alloc_wrong2 : ¬Law { fns with alloc := fun W _ o cb => alloc_ W .ref o cb } := fun q => noC (fun y => law.alloc A0 .proxy 1 (some 50) s0 y) (fun y => q.alloc A0 .proxy 1 (some 50) s0 y) (by decide +kernel)
/-- It is dead -/
theorem alloc_wrong3 : ¬Law { fns with alloc := fun W t _ cb => make (W.newRef t ⟨none, cb, -1⟩) } := fun q => noC (fun y => law.alloc A0 .ref 1 (some 50) s0 y) (fun y => q.alloc A0 .ref 1 (some 50) s0 y) (by decide +kernel)
/-- The hash 0 -/
theorem alloc_wrong4 : ¬Law { fns with alloc := fun W t o cb => make (W.newRef t ⟨some o, cb, 0⟩) } := fun q => noC (fun y => law.alloc A0 .ref 1 (some 50) s0 y) (fun y => q.alloc A0 .ref 1 (some 50) s0 y) (by decide +kernel)
/-- Always a new one -/
theorem create_wrong1 : ¬Law { fns with create := fun W t o cb => allocIn W t o cb } := fun q => noC (fun y => law.create A0 .ref 1 none s0 y) (fun y => q.create A0 .ref 1 none s0 y) (by decide +kernel)
/-- None is a callback -/
theorem create_wrong2 : ¬Law { fns with create := fun W t o cb => if cb = some W.none then allocIn W t o cb else create_ W t o cb } := fun q => noC (fun y => law.create A0 .ref 1 (some 900) s0 y) (fun y => q.create A0 .ref 1 (some 900) s0 y) (by decide +kernel)
/-- The callback is dropped -/
theorem create_wrong3 : ¬Law { fns with create := fun W t o _ => create_ W t o none } := fun q => noC (fun y => law.create A0 .ref 1 (some 50) s0 y) (fun y => q.create A0 .ref 1 (some 50) s0 y) (by decide +kernel)
/-- None for an object that has no list -/
theorem create_wrong4 : ¬Law { fns with create := fun W t o cb => withS fun s => if W.supports o s = false then return W.none else create_ W t o cb } := fun q => noC (fun y => law.create A0 .ref 5 none s0 y) (fun y => q.create A0 .ref 5 none s0 y) (by decide +kernel)
/-- A subclass gets the basic one -/
theorem create_wrong5 : ¬Law { fns with create := fun W t o cb => create_ W (match t with | .sub _ => .ref | t => t) o cb } := fun q => noC (fun y => law.create A0 (.sub 0) 1 none s0 y) (fun y => q.create A0 (.sub 0) 1 none s0 y) (by decide +kernel)
/-- It is not put into the list -/
theorem create_wrong6 : ¬Law { fns with create := fun W t o cb => alloc_ W t o cb } := fun q => noC (fun y => law.create A0 .ref 1 (some 50) s0 y) (fun y => q.create A0 .ref 1 (some 50) s0 y) (by decide +kernel)
/-- The callback is dropped -/
theorem parse_wrong1 : ¬Law { fns with parse := fun n a => do let p ← parse_ n a; return (p.1, none) } := fun q => noC (fun y => law.parse "f" [1, 50] s0 y) (fun y => q.parse "f" [1, 50] s0 y) (by decide +kernel)
/-- A third one is not looked at -/
theorem parse_wrong2 : ¬Law { fns with parse := fun n a => parse_ n (a.take 2) } := fun q => noC (fun y => law.parse "f" [1, 50, 3] s0 y) (fun y => q.parse "f" [1, 50, 3] s0 y) (by decide +kernel)
/-- Another name -/
theorem parse_wrong3 : ¬Law { fns with parse := fun _ a => parse_ "ref" a } := fun q => noC (fun y => law.parse "f" ([] : List Nat) s0 y) (fun y => q.parse "f" ([] : List Nat) s0 y) (by decide +kernel)
/-- Keywords are refused -/
theorem new_wrong1 : ¬Law { fns with new := fun W t a k => if k.length ≠ 0 then fail "TypeError" "ref() takes no keyword arguments" else new_ W t a k } := fun q => noC (fun y => law.new A0 .ref [1] [("a", 2)] s0 y) (fun y => q.new A0 .ref [1] [("a", 2)] s0 y) (by decide +kernel)
/-- The callback is dropped -/
theorem new_wrong2 : ¬Law { fns with new := fun W t a k => new_ W t (a.take 1) k } := fun q => noC (fun y => law.new A0 .ref [1, 50] [] s0 y) (fun y => q.new A0 .ref [1, 50] [] s0 y) (by decide +kernel)
/-- The class is dropped -/
theorem new_wrong3 : ¬Law { fns with new := fun W _ a k => new_ W .ref a k } := fun q => noC (fun y => law.new A0 (.sub 0) [1] [] s0 y) (fun y => q.new A0 (.sub 0) [1] [] s0 y) (by decide +kernel)
/-- Keywords are not looked at -/
theorem refInit_wrong1 : ¬Law { fns with refInit := fun W r a _ => refInit_ W r a [] } := fun q => noC (fun y => law.refInit A0 100 [1] [("a", 2)] s0 y) (fun y => q.refInit A0 100 [1] [("a", 2)] s0 y) (by decide +kernel)
/-- The number of arguments is not looked at -/
theorem refInit_wrong2 : ¬Law { fns with refInit := fun W r _ k => refInit_ W r [r] k } := fun q => noC (fun y => law.refInit A0 100 [] [] s0 y) (fun y => q.refInit A0 100 [] [] s0 y) (by decide +kernel)
/-- The arguments are counted first -/
theorem refInit_wrong3 : ¬Law { fns with refInit := fun W r a k => do let _ ← parse_ "__init__" a; refInit_ W r a k } := fun q => noC (fun y => law.refInit A0 100 [] [("a", 2)] s0 y) (fun y => q.refInit A0 100 [] [("a", 2)] s0 y) (by decide +kernel)
/-- The name of the other function -/
theorem refInit_wrong4 : ¬Law { fns with refInit := fun _ _ a _ => do let _ ← parse_ "__new__" a; return () } := fun q => noC (fun y => law.refInit A0 100 [] [] s0 y) (fun y => q.refInit A0 100 [] [] s0 y) (by decide +kernel)
/-- TypeError -/
theorem check_wrong1 : ¬Law { fns with check := fun o => match o with | none => fail "TypeError" "weakly-referenced object no longer exists" | some o => return o } := fun q => noC (fun y => law.check (none : Option Nat) s0 y) (fun y => q.check (none : Option Nat) s0 y) (by decide +kernel)
/-- Another text -/
theorem check_wrong2 : ¬Law { fns with check := fun o => match o with | none => fail "ReferenceError" "dead" | some o => return o } := fun q => noC (fun y => law.check (none : Option Nat) s0 y) (fun y => q.check (none : Option Nat) s0 y) (by decide +kernel)
/-- A live one is refused -/
theorem check_wrong3 : ¬Law { fns with check := fun _ => fail "ReferenceError" "weakly-referenced object no longer exists" } := fun q => noC (fun y => law.check (some 1) s0 y) (fun y => q.check (some 1) s0 y) (by decide +kernel)
/-- A reference is followed too -/
theorem unwrap_wrong1 : ¬Law { fns with unwrap := fun W x => withS fun s => return through W x s } := fun q => noC (fun y => law.unwrap A0 100 s0 y) (fun y => q.unwrap A0 100 s0 y) (by decide +kernel)
/-- The proxy itself -/
theorem unwrap_wrong2 : ¬Law { fns with unwrap := fun _ x => return x } := fun q => noC (fun y => law.unwrap A0 101 s0 y) (fun y => q.unwrap A0 101 s0 y) (by decide +kernel)
/-- A dead proxy itself -/
theorem unwrap_wrong3 : ¬Law { fns with unwrap := fun W x => whenDead W x (return x) (unwrap_ W x) } := fun q => noC (fun y => law.unwrap A0 107 s0 y) (fun y => q.unwrap A0 107 s0 y) (by decide +kernel)
/-- An object on its way out is given -/
theorem unwrap_wrong4 : ¬Law { fns with unwrap := fun W x => unwrap_ (allLive W) x } := fun q => noC (fun y => law.unwrap A0 117 s0 y) (fun y => q.unwrap A0 117 s0 y) (by decide +kernel)
/-- Another function of the C API -/
theorem unary_wrong1 : ¬Law { fns with unary := fun W _ x => unary_ W "PyNumber_Positive" x } := fun q => noC (fun y => law.unary (.neg, "PyNumber_Negative") (by decide) A0 101 s0 y) (fun y => q.unary (.neg, "PyNumber_Negative") (by decide) A0 101 s0 y) (by decide +kernel)
/-- The proxy goes on -/
theorem unary_wrong2 : ¬Law { fns with unary := fun W n x => op (W.api (unName n) [x]) } := fun q => noC (fun y => law.unary (.neg, "PyNumber_Negative") (by decide) A0 101 s0 y) (fun y => q.unary (.neg, "PyNumber_Negative") (by decide) A0 101 s0 y) (by decide +kernel)
/-- None for a dead one -/
theorem unary_wrong3 : ¬Law { fns with unary := fun W n x => whenDead W x (return W.none) (unary_ W (unName n) x) } := fun q => noC (fun y => law.unary (.neg, "PyNumber_Negative") (by decide) A0 107 s0 y) (fun y => q.unary (.neg, "PyNumber_Negative") (by decide) A0 107 s0 y) (by decide +kernel)
/-- An exception is dropped -/
theorem unary_wrong4 : ¬Law { fns with unary := fun W n x => unary_ { W with api := fun f a => calm W.none (W.api f a) } (unName n) x } := fun q => noC (fun y => law.unary (.neg, "PyNumber_Negative") (by decide) A0 109 s0 y) (fun y => q.unary (.neg, "PyNumber_Negative") (by decide) A0 109 s0 y) (by decide +kernel)
/-- The object is not given back -/
theorem unary_wrong5 : ¬Law { fns with unary := fun W n x => unary_ (keeps W) (unName n) x } := fun q => noC (fun y => law.unary (.neg, "PyNumber_Negative") (by decide) A0 101 s0 y) (fun y => q.unary (.neg, "PyNumber_Negative") (by decide) A0 101 s0 y) (by decide +kernel)
/-- The two are exchanged -/
theorem binary_wrong1 : ¬Law { fns with binary := fun W n x y => binary_ W (binName n) y x } := fun q => noC (fun y => law.binary (.iadd, "PyNumber_InPlaceAdd") (by decide) A0 101 5 s0 y) (fun y => q.binary (.iadd, "PyNumber_InPlaceAdd") (by decide) A0 101 5 s0 y) (by decide +kernel)
/-- A second proxy goes on -/
theorem binary_wrong2 : ¬Law { fns with binary := fun W n x y => do let x ← unwrap_ W x; opDrop W (W.api (binName n) [x, y]) [x, y] } := fun q => noC (fun y => law.binary (.iadd, "PyNumber_InPlaceAdd") (by decide) A0 1 101 s0 y) (fun y => q.binary (.iadd, "PyNumber_InPlaceAdd") (by decide) A0 1 101 s0 y) (by decide +kernel)
/-- The second one is looked at first -/
theorem binary_wrong3 : ¬Law { fns with binary := fun W n x y => do let y ← unwrap_ W y; let x ← unwrapNext W [y] x; opDrop W (W.api (binName n) [x, y]) [x, y] } := fun q => noC (fun y => law.binary (.iadd, "PyNumber_InPlaceAdd") (by decide) A0 101 107 s0 y) (fun y => q.binary (.iadd, "PyNumber_InPlaceAdd") (by decide) A0 101 107 s0 y) (by decide +kernel)
/-- Not in place -/
theorem binary_wrong4 : ¬Law { fns with binary := fun W n x y => binary_ W (binName (if n = .iadd then .add else n)) x y } := fun q => noC (fun y => law.binary (.iadd, "PyNumber_InPlaceAdd") (by decide) A0 101 5 s0 y) (fun y => q.binary (.iadd, "PyNumber_InPlaceAdd") (by decide) A0 101 5 s0 y) (by decide +kernel)
/-- NotImplemented for a dead one -/
theorem binary_wrong5 : ¬Law { fns with binary := fun W n x y => whenDead W x (return W.notImpl) (binary_ W (binName n) x y) } := fun q => noC (fun y => law.binary (.iadd, "PyNumber_InPlaceAdd") (by decide) A0 107 5 s0 y) (fun y => q.binary (.iadd, "PyNumber_InPlaceAdd") (by decide) A0 107 5 s0 y) (by decide +kernel)
/-- The third one is dropped -/
theorem ternary_wrong1 : ¬Law { fns with ternary := fun W n x v _ => ternary_ W (terName n) x v none } := fun q => noC (fun y => law.ternary (.pow, "PyNumber_Power") (by decide) A0 101 5 (some 6) s0 y) (fun y => q.ternary (.pow, "PyNumber_Power") (by decide) A0 101 5 (some 6) s0 y) (by decide +kernel)
/-- A third proxy goes on -/
theorem ternary_wrong2 : ¬Law { fns with ternary := fun W n x v w => do let x ← unwrap_ W x; let v ← unwrapNext W [x] v; opDrop W (W.api (terName n) (x :: v :: w.toList)) (x :: v :: w.toList) } := fun q => noC (fun y => law.ternary (.pow, "PyNumber_Power") (by decide) A0 1 5 (some 101) s0 y) (fun y => q.ternary (.pow, "PyNumber_Power") (by decide) A0 1 5 (some 101) s0 y) (by decide +kernel)
/-- None for a third one that is missing -/
theorem ternary_wrong3 : ¬Law { fns with ternary := fun W n x v w => ternary_ W (terName n) x v (some (w.getD W.none)) } := fun q => noC (fun y => law.ternary (.pow, "PyNumber_Power") (by decide) A0 101 5 none s0 y) (fun y => q.ternary (.pow, "PyNumber_Power") (by decide) A0 101 5 none s0 y) (by decide +kernel)
/-- A dead one goes on as None -/
theorem ternary_wrong4 : ¬Law { fns with ternary := fun W n x v w => whenDead W x (ternary_ W (terName n) W.none v w) (ternary_ W (terName n) x v w) } := fun q => noC (fun y => law.ternary (.pow, "PyNumber_Power") (by decide) A0 107 5 none s0 y) (fun y => q.ternary (.pow, "PyNumber_Power") (by decide) A0 107 5 none s0 y) (by decide +kernel)
/-- Another method -/
theorem method_wrong1 : ¬Law { fns with method := fun W _ x => method_ W "__str__" x } := fun q => noC (fun y => law.method (.bytes, "__bytes__") (by decide) A0 101 s0 y) (fun y => q.method (.bytes, "__bytes__") (by decide) A0 101 s0 y) (by decide +kernel)
/-- The proxy goes on -/
theorem method_wrong2 : ¬Law { fns with method := fun W n x => op (W.method x (metName n)) } := fun q => noC (fun y => law.method (.bytes, "__bytes__") (by decide) A0 101 s0 y) (fun y => q.method (.bytes, "__bytes__") (by decide) A0 101 s0 y) (by decide +kernel)
/-- None for a dead one -/
theorem method_wrong3 : ¬Law { fns with method := fun W n x => whenDead W x (return W.none) (method_ W (metName n) x) } := fun q => noC (fun y => law.method (.bytes, "__bytes__") (by decide) A0 107 s0 y) (fun y => q.method (.bytes, "__bytes__") (by decide) A0 107 s0 y) (by decide +kernel)
/-- That of a reference -/
theorem proxyRepr_wrong1 : ¬Law { fns with proxyRepr := fun W x => repr_ W x } := fun q => noC (fun y => law.proxyRepr A0 101 s0 y) (fun y => q.proxyRepr A0 101 s0 y) (by decide +kernel)
/-- ReferenceError for a dead one -/
theorem proxyRepr_wrong2 : ¬Law { fns with proxyRepr := fun W x => whenDead W x (fail "ReferenceError" "weakly-referenced object no longer exists") (proxyRepr_ W x) } := fun q => noC (fun y => law.proxyRepr A0 107 s0 y) (fun y => q.proxyRepr A0 107 s0 y) (by decide +kernel)
/-- The type is not named -/
theorem proxyRepr_wrong3 : ¬Law { fns with proxyRepr := fun W x => proxyRepr_ { W with fullName := fun _ _ => "object" } x } := fun q => noC (fun y => law.proxyRepr A0 101 s0 y) (fun y => q.proxyRepr A0 101 s0 y) (by decide +kernel)
/-- The object is not given back -/
theorem proxyRepr_wrong4 : ¬Law { fns with proxyRepr := fun W x => proxyRepr_ (keeps W) x } := fun q => noC (fun y => law.proxyRepr A0 101 s0 y) (fun y => q.proxyRepr A0 101 s0 y) (by decide +kernel)
/-- On the proxy itself -/
theorem setattr_wrong1 : ¬Law { fns with setattr := fun W x n v => op (W.setAttr x n v) } := fun q => noC (fun y => law.setattr A0 101 60 (some 5) s0 y) (fun y => q.setattr A0 101 60 (some 5) s0 y) (by decide +kernel)
/-- A proxy as the value is followed -/
theorem setattr_wrong2 : ¬Law { fns with setattr := fun W x n v => withS fun s => setattr_ W x n (v.map fun v => through W v s) } := fun q => noC (fun y => law.setattr A0 101 60 (some 110) s0 y) (fun y => q.setattr A0 101 60 (some 110) s0 y) (by decide +kernel)
/-- None is set in place of `del` -/
theorem setattr_wrong3 : ¬Law { fns with setattr := fun W x n v => setattr_ W x n (some (v.getD W.none)) } := fun q => noC (fun y => law.setattr A0 101 60 none s0 y) (fun y => q.setattr A0 101 60 none s0 y) (by decide +kernel)
/-- Nothing for a dead one -/
theorem setattr_wrong4 : ¬Law { fns with setattr := fun W x n v => whenDead W x (return ()) (setattr_ W x n v) } := fun q => noC (fun y => law.setattr A0 107 60 (some 5) s0 y) (fun y => q.setattr A0 107 60 (some 5) s0 y) (by decide +kernel)
/-- The two are exchanged -/
theorem proxyCompare_wrong1 : ¬Law { fns with proxyCompare := fun W x v c => proxyCompare_ W v x c } := fun q => noC (fun y => law.proxyCompare A0 101 110 .lt s0 y) (fun y => q.proxyCompare A0 101 110 .lt s0 y) (by decide +kernel)
/-- A second proxy goes on -/
theorem proxyCompare_wrong2 : ¬Law { fns with proxyCompare := fun W x v c => do let x ← unwrap_ W x; opDrop W (W.compare x v c) [x, v] } := fun q => noC (fun y => law.proxyCompare A0 101 110 .lt s0 y) (fun y => q.proxyCompare A0 101 110 .lt s0 y) (by decide +kernel)
/-- NotImplemented for a dead one -/
theorem proxyCompare_wrong3 : ¬Law { fns with proxyCompare := fun W x v c => whenDead W v (return W.notImpl) (proxyCompare_ W x v c) } := fun q => noC (fun y => law.proxyCompare A0 101 107 .eq s0 y) (fun y => q.proxyCompare A0 101 107 .eq s0 y) (by decide +kernel)
/-- Always `==` -/
theorem proxyCompare_wrong4 : ¬Law { fns with proxyCompare := fun W x v _ => proxyCompare_ W x v .eq } := fun q => noC (fun y => law.proxyCompare A0 101 110 .lt s0 y) (fun y => q.proxyCompare A0 101 110 .lt s0 y) (by decide +kernel)
/-- False for a dead one -/
theorem bool_wrong1 : ¬Law { fns with bool := fun W x => whenDead W x (return false) (bool_ W x) } := fun q => noC (fun y => law.bool A0 107 s0 y) (fun y => q.bool A0 107 s0 y) (by decide +kernel)
/-- The object is not asked -/
theorem bool_wrong2 : ¬Law { fns with bool := fun W x => do let _ ← referent_ W x; return true } := fun q => noC (fun y => law.bool A0 101 s0 y) (fun y => q.bool A0 101 s0 y) (by decide +kernel)
/-- An exception is True -/
theorem bool_wrong3 : ¬Law { fns with bool := fun W x => bool_ { W with truth := fun o => calm true (W.truth o) } x } := fun q => noC (fun y => law.bool A0 109 s0 y) (fun y => q.bool A0 109 s0 y) (by decide +kernel)
/-- A proxy as the value is followed -/
theorem contains_wrong1 : ¬Law { fns with contains := fun W x v => withS fun s => contains_ W x (through W v s) } := fun q => noC (fun y => law.contains A0 101 110 s0 y) (fun y => q.contains A0 101 110 s0 y) (by decide +kernel)
/-- False for a dead one -/
theorem contains_wrong2 : ¬Law { fns with contains := fun W x v => whenDead W x (return false) (contains_ W x v) } := fun q => noC (fun y => law.contains A0 107 5 s0 y) (fun y => q.contains A0 107 5 s0 y) (by decide +kernel)
/-- An exception is False -/
theorem contains_wrong3 : ¬Law { fns with contains := fun W x v => contains_ { W with contains := fun o v => calm false (W.contains o v) } x v } := fun q => noC (fun y => law.contains A0 109 5 s0 y) (fun y => q.contains A0 109 5 s0 y) (by decide +kernel)
/-- 0 for a dead one -/
theorem length_wrong1 : ¬Law { fns with length := fun W x => whenDead W x (return 0) (length_ W x) } := fun q => noC (fun y => law.length A0 107 s0 y) (fun y => q.length A0 107 s0 y) (by decide +kernel)
/-- An exception is 0 -/
theorem length_wrong2 : ¬Law { fns with length := fun W x => length_ { W with length := fun o => calm 0 (W.length o) } x } := fun q => noC (fun y => law.length A0 109 s0 y) (fun y => q.length A0 109 s0 y) (by decide +kernel)
/-- The object is not given back -/
theorem length_wrong3 : ¬Law { fns with length := fun W x => length_ (keeps W) x } := fun q => noC (fun y => law.length A0 101 s0 y) (fun y => q.length A0 101 s0 y) (by decide +kernel)
/-- None is set in place of `del` -/
theorem setitem_wrong1 : ¬Law { fns with setitem := fun W x k v => setitem_ W x k (some (v.getD W.none)) } := fun q => noC (fun y => law.setitem A0 101 5 none s0 y) (fun y => q.setitem A0 101 5 none s0 y) (by decide +kernel)
/-- A proxy as the key is followed -/
theorem setitem_wrong2 : ¬Law { fns with setitem := fun W x k v => withS fun s => setitem_ W x (through W k s) v } := fun q => noC (fun y => law.setitem A0 101 110 (some 6) s0 y) (fun y => q.setitem A0 101 110 (some 6) s0 y) (by decide +kernel)
/-- Nothing for a dead one -/
theorem setitem_wrong3 : ¬Law { fns with setitem := fun W x k v => whenDead W x (return ()) (setitem_ W x k v) } := fun q => noC (fun y => law.setitem A0 107 5 (some 6) s0 y) (fun y => q.setitem A0 107 5 (some 6) s0 y) (by decide +kernel)
/-- An exception is dropped -/
theorem setitem_wrong4 : ¬Law { fns with setitem := fun W x k v => setitem_ { W with setItem := fun o k v => calm () (W.setItem o k v) } x k v } := fun q => noC (fun y => law.setitem A0 109 5 (some 6) s0 y) (fun y => q.setitem A0 109 5 (some 6) s0 y) (by decide +kernel)
/-- The proxy itself -/
theorem iter_wrong1 : ¬Law { fns with iter := fun _ x => return x } := fun q => noC (fun y => law.iter A0 101 s0 y) (fun y => q.iter A0 101 s0 y) (by decide +kernel)
/-- None for a dead one -/
theorem iter_wrong2 : ¬Law { fns with iter := fun W x => whenDead W x (return W.none) (iter_ W x) } := fun q => noC (fun y => law.iter A0 107 s0 y) (fun y => q.iter A0 107 s0 y) (by decide +kernel)
/-- An exception is None -/
theorem iter_wrong3 : ¬Law { fns with iter := fun W x => iter_ { W with iter := fun o => calm W.none (W.iter o) } x } := fun q => noC (fun y => law.iter A0 109 s0 y) (fun y => q.iter A0 109 s0 y) (by decide +kernel)
/-- The type is not checked -/
theorem iternext_wrong1 : ¬Law { fns with iternext := fun W x => iternext_ { W with isIter := fun _ _ => true } x } := fun q => noC (fun y => law.iternext A0 112 s0 y) (fun y => q.iternext A0 112 s0 y) (by decide +kernel)
/-- The name is not cut -/
theorem iternext_wrong2 : ¬Law { fns with iternext := fun W x => do let o ← referent_ W x; withS fun s => if W.isIter o s = false then do step (W.drop o); fail "TypeError" s!"Weakref proxy referenced a non-iterator '{W.tpName o s}' object" else opDrop W (W.next o) [o] } := fun q => noC (fun y => law.iternext A0 112 s0 y) (fun y => q.iternext A0 112 s0 y) (by decide +kernel)
/-- An exception is the end -/
theorem iternext_wrong3 : ¬Law { fns with iternext := fun W x => iternext_ { W with next := fun o => calm none (W.next o) } x } := fun q => noC (fun y => law.iternext A0 109 s0 y) (fun y => q.iternext A0 109 s0 y) (by decide +kernel)
/-- A dead one is the end -/
theorem iternext_wrong4 : ¬Law { fns with iternext := fun W x => whenDead W x (return none) (iternext_ W x) } := fun q => noC (fun y => law.iternext A0 107 s0 y) (fun y => q.iternext A0 107 s0 y) (by decide +kernel)
/-- A proxy -/
theorem newRef_wrong1 : ¬Law { fns with newRef := fun W o cb => create_ W .proxy o cb } := fun q => noC (fun y => law.newRef A0 1 none s0 y) (fun y => q.newRef A0 1 none s0 y) (by decide +kernel)
/-- The callback is dropped -/
theorem newRef_wrong2 : ¬Law { fns with newRef := fun W o _ => create_ W .ref o none } := fun q => noC (fun y => law.newRef A0 1 (some 50) s0 y) (fun y => q.newRef A0 1 (some 50) s0 y) (by decide +kernel)
/-- Always a new one -/
theorem newRef_wrong3 : ¬Law { fns with newRef := fun W o cb => allocIn W .ref o cb } := fun q => noC (fun y => law.newRef A0 1 none s0 y) (fun y => q.newRef A0 1 none s0 y) (by decide +kernel)
/-- Never a callable one -/
theorem newProxy_wrong1 : ¬Law { fns with newProxy := fun W o cb => create_ W .proxy o cb } := fun q => noC (fun y => law.newProxy A0 2 (some 50) s0 y) (fun y => q.newProxy A0 2 (some 50) s0 y) (by decide +kernel)
/-- Always a callable one -/
theorem newProxy_wrong2 : ¬Law { fns with newProxy := fun W o cb => create_ W .callable o cb } := fun q => noC (fun y => law.newProxy A0 1 (some 50) s0 y) (fun y => q.newProxy A0 1 (some 50) s0 y) (by decide +kernel)
/-- The callback is dropped -/
theorem newProxy_wrong3 : ¬Law { fns with newProxy := fun W o _ => newProxy_ W o none } := fun q => noC (fun y => law.newProxy A0 1 (some 50) s0 y) (fun y => q.newProxy A0 1 (some 50) s0 y) (by decide +kernel)
/-- A reference -/
theorem newProxy_wrong4 : ¬Law { fns with newProxy := fun W o cb => create_ W .ref o cb } := fun q => noC (fun y => law.newProxy A0 1 none s0 y) (fun y => q.newProxy A0 1 none s0 y) (by decide +kernel)
/-- NULL is dead -/
theorem isDead_wrong1 : ¬Law { fns with isDead := fun W r => match r with | none => return true | r => isDead_ W r } := fun q => noC (fun y => law.isDead A0 none s0 y) (fun y => q.isDead A0 none s0 y) (by decide +kernel)
/-- Another object is not dead -/
theorem isDead_wrong2 : ¬Law { fns with isDead := fun W r => withS fun s => match r with | some r => if W.isWr r s = false then return false else isDead_ W (some r) | none => isDead_ W none } := fun q => noC (fun y => law.isDead A0 (some 5) s0 y) (fun y => q.isDead A0 (some 5) s0 y) (by decide +kernel)
/-- One whose object is on its way out is alive -/
theorem isDead_wrong3 : ¬Law { fns with isDead := fun W r => isDead_ (allLive W) r } := fun q => noC (fun y => law.isDead A0 (some 111) s0 y) (fun y => q.isDead A0 (some 111) s0 y) (by decide +kernel)
/-- Another line -/
theorem isDead_wrong4 : ¬Law { fns with isDead := fun W r => match r with | none => badCall W 969 | r => isDead_ W r } := fun q => noC (fun y => law.isDead A0 none s0 y) (fun y => q.isDead A0 none s0 y) (by decide +kernel)
/-- NULL is dead -/
theorem getRef_wrong1 : ¬Law { fns with getRef := fun W r => match r with | none => return none | r => getRef_ W r } := fun q => noC (fun y => law.getRef A0 none s0 y) (fun y => q.getRef A0 none s0 y) (by decide +kernel)
/-- None for a dead one -/
theorem getRef_wrong2 : ¬Law { fns with getRef := fun W r => match r with | some r => whenDead W r (return some W.none) (getRef_ W (some r)) | none => getRef_ W none } := fun q => noC (fun y => law.getRef A0 (some 106) s0 y) (fun y => q.getRef A0 (some 106) s0 y) (by decide +kernel)
/-- An object on its way out is given -/
theorem getRef_wrong3 : ¬Law { fns with getRef := fun W r => getRef_ (allLive W) r } := fun q => noC (fun y => law.getRef A0 (some 111) s0 y) (fun y => q.getRef A0 (some 111) s0 y) (by decide +kernel)
/-- The type is named -/
theorem getRef_wrong4 : ¬Law { fns with getRef := fun W r => withS fun s => match r with | some r => if W.isWr r s = false then fail "TypeError" s!"expected a weakref, got {W.fullName r s}" else getRef_ W (some r) | none => getRef_ W none } := fun q => noC (fun y => law.getRef A0 (some 5) s0 y) (fun y => q.getRef A0 (some 5) s0 y) (by decide +kernel)
/-- ReferenceError for a dead one -/
theorem getObject_wrong1 : ¬Law { fns with getObject := fun W r => match r with | some r => whenDead W r (fail "ReferenceError" "weakly-referenced object no longer exists") (getObject_ W (some r)) | none => getObject_ W none } := fun q => noC (fun y => law.getObject A0 (some 106) s0 y) (fun y => q.getObject A0 (some 106) s0 y) (by decide +kernel)
/-- TypeError for another object -/
theorem getObject_wrong2 : ¬Law { fns with getObject := fun W r => withS fun s => match r with | some r => if W.isWr r s = false then fail "TypeError" "expected a weakref" else getObject_ W (some r) | none => getObject_ W none } := fun q => noC (fun y => law.getObject A0 (some 5) s0 y) (fun y => q.getObject A0 (some 5) s0 y) (by decide +kernel)
/-- The object is not given back -/
theorem getObject_wrong3 : ¬Law { fns with getObject := fun W r => getObject_ (keeps W) r } := fun q => noC (fun y => law.getObject A0 (some 100) s0 y) (fun y => q.getObject A0 (some 100) s0 y) (by decide +kernel)
/-- Its exception comes out -/
theorem callback_wrong1 : ¬Law { fns with callback := fun W r cb => do let x ← op (W.call cb r); step (W.drop x) } := fun q => noC (fun y => law.callback A0 104 51 s0 y) (fun y => q.callback A0 104 51 s0 y) (by decide +kernel)
/-- Its exception is not told -/
theorem callback_wrong2 : ¬Law { fns with callback := fun W r cb => callback_ { W with unraisable := fun _ _ _ s => s } r cb } := fun q => noC (fun y => law.callback A0 104 51 s0 y) (fun y => q.callback A0 104 51 s0 y) (by decide +kernel)
/-- It gets itself -/
theorem callback_wrong3 : ¬Law { fns with callback := fun W _ cb => callback_ W cb cb } := fun q => noC (fun y => law.callback A0 102 50 s0 y) (fun y => q.callback A0 102 50 s0 y) (by decide +kernel)
/-- Its answer is not given back -/
theorem callback_wrong4 : ¬Law { fns with callback := fun W r cb => callback_ (keeps W) r cb } := fun q => noC (fun y => law.callback A0 102 50 s0 y) (fun y => q.callback A0 102 50 s0 y) (by decide +kernel)
/-- Each callback is called when its reference goes -/
theorem clearWeakRefs_wrong1 : ¬Law { fns with clearWeakRefs := fun W o => match o with | none => badCall W 1044 | some o => clearAtOnce W o } := fun q => noC (fun y => law.clearWeakRefs A0 (some 8) s0 y) (fun y => q.clearWeakRefs A0 (some 8) s0 y) (by decide +kernel)
/-- The oldest callback first -/
theorem clearWeakRefs_wrong2 : ¬Law { fns with clearWeakRefs := fun W o => clearWith W List.reverse o } := fun q => noC (fun y => law.clearWeakRefs A0 (some 8) s0 y) (fun y => q.clearWeakRefs A0 (some 8) s0 y) (by decide +kernel)
/-- One callback only -/
theorem clearWeakRefs_wrong3 : ¬Law { fns with clearWeakRefs := fun W o => clearWith W (List.take 1) o } := fun q => noC (fun y => law.clearWeakRefs A0 (some 8) s0 y) (fun y => q.clearWeakRefs A0 (some 8) s0 y) (by decide +kernel)
/-- The pending exception is lost -/
theorem clearWeakRefs_wrong4 : ¬Law { fns with clearWeakRefs := fun W o => clearWeakRefs_ { W with putExc := fun _ s => s } o } := fun q => noC (fun y => law.clearWeakRefs A0 (some 8) s0 y) (fun y => q.clearWeakRefs A0 (some 8) s0 y) (by decide +kernel)
/-- A failing PyTuple_New is not told -/
theorem clearWeakRefs_wrong5 : ¬Law { fns with clearWeakRefs := fun W o => clearWeakRefs_ { W with unraisable := fun _ _ _ s => s } o } := fun q => noC (fun y => law.clearWeakRefs A1 (some 8) s0 y) (fun y => q.clearWeakRefs A1 (some 8) s0 y) (by decide +kernel)
/-- A live object is taken -/
theorem clearWeakRefs_wrong6 : ¬Law { fns with clearWeakRefs := fun W o => clearWeakRefs_ { W with zero := fun _ _ => true } o } := fun q => noC (fun y => law.clearWeakRefs A0 (some 1) s0 y) (fun y => q.clearWeakRefs A0 (some 1) s0 y) (by decide +kernel)
/-- Nothing for NULL -/
theorem clearWeakRefs_wrong7 : ¬Law { fns with clearWeakRefs := fun W o => match o with | none => return () | o => clearWeakRefs_ W o } := fun q => noC (fun y => law.clearWeakRefs A0 none s0 y) (fun y => q.clearWeakRefs A0 none s0 y) (by decide +kernel)
/-- The callback of a reference on its way out is called -/
theorem clearWeakRefs_wrong8 : ¬Law { fns with clearWeakRefs := fun W o => clearWeakRefs_ { W with zero := fun r s => W.zero r s && !W.isWr r s } o } := fun q => noC (fun y => law.clearWeakRefs A0 (some 8) sOut y) (fun y => q.clearWeakRefs A0 (some 8) sOut y) (by decide +kernel)
/-- The callbacks are called -/
theorem clearNoCallbacks_wrong1 : ¬Law { fns with clearNoCallbacks := fun W o => clearAtOnce W o } := fun q => noC (fun y => law.clearNoCallbacks A0 8 s0 y) (fun y => q.clearNoCallbacks A0 8 s0 y) (by decide +kernel)
/-- Only the first one -/
theorem clearNoCallbacks_wrong2 : ¬Law { fns with clearNoCallbacks := fun W o => clearFirst W o } := fun q => noC (fun y => law.clearNoCallbacks A0 8 s0 y) (fun y => q.clearNoCallbacks A0 8 s0 y) (by decide +kernel)
/-- The callbacks go too -/
theorem clearNoCallbacks_wrong3 : ¬Law { fns with clearNoCallbacks := fun W o => clearBoth W o } := fun q => noC (fun y => law.clearNoCallbacks A0 8 s0 y) (fun y => q.clearNoCallbacks A0 8 s0 y) (by decide +kernel)
/-- SystemError for an object that has no list -/
theorem clearNoCallbacks_wrong4 : ¬Law { fns with clearNoCallbacks := fun W o => withS fun s => if W.supports o s = true then clearAll_ W o else badCall W 1120 } := fun q => noC (fun y => law.clearNoCallbacks A0 5 s0 y) (fun y => q.clearNoCallbacks A0 5 s0 y) (by decide +kernel)
/-- The callbacks are called -/
theorem clearStatic_wrong1 : ¬Law { fns with clearStatic := fun W o => clearAtOnce W o } := fun q => noC (fun y => law.clearStatic A0 8 s0 y) (fun y => q.clearStatic A0 8 s0 y) (by decide +kernel)
/-- Only the first one -/
theorem clearStatic_wrong2 : ¬Law { fns with clearStatic := fun W o => clearFirst W o } := fun q => noC (fun y => law.clearStatic A0 8 s0 y) (fun y => q.clearStatic A0 8 s0 y) (by decide +kernel)
/-- The callbacks go too -/
theorem clearStatic_wrong3 : ¬Law { fns with clearStatic := fun W o => clearBoth W o } := fun q => noC (fun y => law.clearStatic A0 8 s0 y) (fun y => q.clearStatic A0 8 s0 y) (by decide +kernel)
/-- The callbacks are called -/
theorem clearAll_wrong1 : ¬Law { fns with clearAll := fun W o => clearAtOnce W o } := fun q => noC (fun y => law.clearAll A0 8 s0 y) (fun y => q.clearAll A0 8 s0 y) (by decide +kernel)
/-- Only the first one -/
theorem clearAll_wrong2 : ¬Law { fns with clearAll := fun W o => clearFirst W o } := fun q => noC (fun y => law.clearAll A0 8 s0 y) (fun y => q.clearAll A0 8 s0 y) (by decide +kernel)
/-- The callbacks go too -/
theorem clearAll_wrong3 : ¬Law { fns with clearAll := fun W o => clearBoth W o } := fun q => noC (fun y => law.clearAll A0 8 s0 y) (fun y => q.clearAll A0 8 s0 y) (by decide +kernel)
/-- Never -/
theorem isDead0_wrong1 : ¬Law { fns with isDead0 := fun _ _ => return false } := fun q => noC (fun y => law.isDead0 A0 106 s0 y) (fun y => q.isDead0 A0 106 s0 y) (by decide +kernel)
/-- One whose object is on its way out is alive -/
theorem isDead0_wrong2 : ¬Law { fns with isDead0 := fun W r => isDead0_ (allLive W) r } := fun q => noC (fun y => law.isDead0 A0 111 s0 y) (fun y => q.isDead0 A0 111 s0 y) (by decide +kernel)
/-- The opposite -/
theorem isDead0_wrong3 : ¬Law { fns with isDead0 := fun W r => do let b ← isDead0_ W r; return !b } := fun q => noC (fun y => law.isDead0 A0 100 s0 y) (fun y => q.isDead0 A0 100 s0 y) (by decide +kernel)
end PyLean.CoreLibs.Wkr
