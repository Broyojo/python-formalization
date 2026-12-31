import PyLean.CoreLibs.Sml.Proofs
import PyLean.CoreLibs.Hamt.NodeWrong

/-! Functions that a person could write in the place of those of the three files, and that the laws refuse -/

namespace PyLean.CoreLibs.Sml

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt
open PyLean.CoreLibs.Cvar (step)

/-- The cells, reversed objects, namespaces and dicts, and a log of what is asked of the outside -/
structure GS where
  cells : List (Nat × Option Nat)
  revs : List (Nat × Rev Nat)
  nss : List (Nat × Nat)
  ds : List (Nat × List (Nat × Nat))
  tups : List (Nat × List Nat) := []
  log : List (List Nat) := []
def note (l : List Nat) (s : GS) : GS := { s with log := s.log ++ [l] }
instance {α : Type} [Code α] : Code (Except (Exc Nat) α) := ⟨fun x => match x with | .ok a => -15 :: code a | .error (.out e) => [-16, e] | .error (.new c t) => -17 :: ((c.toList ++ t.toList).map fun c => (c.toNat : Int))⟩
instance : Code String := ⟨fun s => s.toList.map fun c => (c.toNat : Int)⟩
instance : Code Unit := ⟨fun _ => [0]⟩
instance : Code (Rev Nat) := ⟨fun r => r.index :: code r.seq⟩
instance : Code GS := ⟨fun s => code s.cells ++ -31 :: code s.revs ++ -32 :: code s.nss ++ -33 :: code s.ds ++ -34 :: code s.tups ++ -35 :: code s.log⟩
def texts : List (Nat × String) := [(500, "a"), (501, "b"), (502, "")]
def dictOf (d : Nat) (s : GS) : List (Nat × Nat) := (s.ds.lookup d).getD []
def set {α : Type} (l : List (Nat × α)) (k : Nat) (v : α) : List (Nat × α) := l.map fun p => if p.1 = k then (k, v) else p
/-- What is asked of 32 raises 1; the errors 2 and 3 are an IndexError and a StopIteration. 60 has three items, 61 raises 2 for an item, 62 raises 1 and uses 202 up, 63 raises 1 for its size, 64 has `__reversed__`, 65 has None there, 66 is no sequence. -/
def A0 : World Nat Nat GS where
  notImpl := 9
  none := 7
  ofBool b := if b then 12 else 11
  typeOf o _ := if o = 300 then 50 else if o = 301 then 51 else if o = 302 then 52 else if 200 ≤ o ∧ o < 210 then 53 else 54
  tpName o _ := if o = 300 then "types.SimpleNamespace" else if o = 301 then "X" else "int0123456789012345678901234567890123456789012345678901234567890123456789012345678901234567890"
  shortName o _ := if o = 300 then "SimpleNamespace" else "X"
  fullName o _ := if o = 302 then "m.Y" else "int"
  addr o _ := if o < 100 then "0x1" else "0x2"
  newTuple l s := (600 + s.tups.length, { s with tups := s.tups ++ [(600 + s.tups.length, l)] })
  int n s := (700 + n.toNat, note [1, n.toNat] s)
  richCmp a b c s := (if a = 32 then .error 1 else .ok (if c = .eq then (if a = b then 12 else 11) else 13), note [2, a, b] s)
  repr o s := (if o = 32 then .error 1 else .ok s!"<{o}>", note [3, o] s)
  isCell o s := (s.cells.lookup o).isSome
  cell o s := (s.cells.lookup o).getD none
  putCell o v s := { s with cells := set s.cells o v }
  special o s := (if o = 32 then .error 1 else .ok (if o = 64 then some 70 else if o = 65 then some 7 else none), note [4, o] s)
  callNo o s := (if o = 32 then .error 1 else .ok (if o = 50 then 303 else if o = 51 then 303 else if o = 52 then 3 else 71), note [5, o] s)
  isSeq o _ := decide (60 ≤ o ∧ o < 66)
  size o s := (if o = 63 then .error 1 else .ok 3, note [6, o] s)
  getItem o i s := (if o = 61 then .error 2 else if o = 62 then .error 1 else if o = 60 then .ok (i.toNat + 20) else .ok 5, note [7, o, i.toNat] (if o = 59 then { s with revs := set s.revs 206 ⟨-1, none⟩ } else s))
  asSsize o s := (if o = 32 then .error 1 else .ok (if o = 40 then -5 else if o = 41 then 50 else if o = 42 then -1 else (o : Int)), note [8, o] s)
  matches_ e n := (e = 2 && n = "IndexError") || (e = 3 && n = "StopIteration")
  rev o s := (s.revs.lookup o).getD ⟨-1, none⟩
  newRev t r s := (250, note [9, t] { s with revs := s.revs ++ [(250, r)] })
  putRev o r s := { s with revs := set s.revs o r }
  nsType := 50
  isNs o _ := decide (300 ≤ o ∧ o < 400)
  dict o s := (s.nss.lookup o).getD 0
  alloc t s := (350, note [10, t] { s with nss := s.nss ++ [(350, 0)] })
  putDict o d s := { s with nss := set s.nss o d }
  newDict s := (450, { s with ds := s.ds ++ [(450, [])] })
  exactDict o _ := decide (400 ≤ o ∧ o < 405)
  toDict o s := (if o = 32 then .error 1 else .ok (if o = 33 then 404 else 403), note [11, o] s)
  strKeys d s := (dictOf d s).all fun p => p.1 != 503
  update d e s := (if e = 32 then .error 1 else .ok (), note [12, d, e] { s with ds := set s.ds d (dictOf d s ++ dictOf e s) })
  keys d s := (dictOf d s).map (·.1)
  get d k s := (.ok (if k = 501 ∧ d = 401 then none else (dictOf d s).lookup k), note [13, d, k] s)
  isStr o _ := (texts.lookup o).isSome
  text o _ := (texts.lookup o).getD ""
  enter o s := (.ok (decide (o = 303)), note [14, o] s)
  leave o := note [15, o]
def s0 : GS where
  cells := [(100, none), (101, some 1), (102, some 2), (103, none), (104, some 32)]
  revs := [(200, ⟨2, some 60⟩), (201, ⟨-1, none⟩), (202, ⟨1, none⟩), (203, ⟨0, some 61⟩), (204, ⟨0, some 62⟩), (205, ⟨7, some 60⟩), (206, ⟨1, some 59⟩), (207, ⟨0, some 60⟩)]
  nss := [(300, 400), (301, 401), (302, 402), (303, 402), (304, 405)]
  ds := [(400, [(500, 1), (501, 2)]), (401, [(500, 1), (501, 2), (502, 3), (503, 4)]), (402, []), (403, [(501, 3)]), (404, [(503, 1)]), (405, [(500, 32)])]
def rdiff {α : Type} [Code α] (p q : L Nat GS α) (n : Nat) (s : GS) : Bool := match p.run n s, q.run n s with | some y, some z => decide (code y ≠ code z) | _, _ => false
theorem noC {α : Type} [Code α] {A : Res Nat GS α → Prop} {p q : L Nat GS α} {s} (h : ∀ y, A y ↔ Gives p s y) (g : ∀ y, A y ↔ Gives q s y) (d : rdiff q p 30 s = true) : False := by
  unfold rdiff at d
  cases hq : q.run 30 s with
  | none => rw [hq] at d; cases d
  | some y => cases hp : p.run 30 s with
    | none => rw [hq, hp] at d; cases d
    | some z =>
      rw [hq, hp] at d
      have := gives_one ⟨30, hp⟩ ((h y).1 ((g y).2 ⟨30, hq⟩))
      subst this; exact absurd rfl (of_decide_eq_true d)
/-- An exception of the outside is taken for the answer x. -/
def calm {E S α : Type} (x : α) (f : Op E S α) : Op E S α := fun s => match f s with | (.error _, s) => (.ok x, s) | r => r
/-- One question of the outside, and what is made of its answer -/
def andThen {E S α β : Type} (f : Op E S α) (g : α → Op E S β) : Op E S β := fun s => match f s with | (.error e, s) => (.error e, s) | (.ok a, s) => g a s

/-- None for what is no cell -/
theorem cellGet_wrong1 : ¬Law { fns with cellGet := fun W c => withS fun s => return W.cell c s } := fun q => noC (fun y => law.cellGet A0 1 s0 y) (fun y => q.cellGet A0 1 s0 y) (by decide +kernel)
/-- ValueError for an empty cell -/
theorem cellGet_wrong2 : ¬Law { fns with cellGet := fun W c => withS fun s => if W.isCell c s = true ∧ W.cell c s = none then fail "ValueError" "Cell is empty" else cellGet_ W c } := fun q => noC (fun y => law.cellGet A0 100 s0 y) (fun y => q.cellGet A0 100 s0 y) (by decide +kernel)
/-- The line of PyCell_Set() -/
theorem cellGet_wrong3 : ¬Law { fns with cellGet := fun W c => withS fun s => if W.isCell c s = false then fail "SystemError" "Objects/cellobject.c:69: bad argument to internal function" else cellGet_ W c } := fun q => noC (fun y => law.cellGet A0 1 s0 y) (fun y => q.cellGet A0 1 s0 y) (by decide +kernel)
/-- Nothing for what is no cell -/
theorem cellSet_wrong1 : ¬Law { fns with cellSet := fun W c v => withS fun s => if W.isCell c s = false then return () else cellSet_ W c v } := fun q => noC (fun y => law.cellSet A0 1 (some 2) s0 y) (fun y => q.cellSet A0 1 (some 2) s0 y) (by decide +kernel)
/-- NULL is not stored -/
theorem cellSet_wrong2 : ¬Law { fns with cellSet := fun W c v => if v.isNone then return () else cellSet_ W c v } := fun q => noC (fun y => law.cellSet A0 101 none s0 y) (fun y => q.cellSet A0 101 none s0 y) (by decide +kernel)
/-- Only an empty cell is written -/
theorem cellSet_wrong3 : ¬Law { fns with cellSet := fun W c v => withS fun s => if (W.cell c s).isSome then return () else cellSet_ W c v } := fun q => noC (fun y => law.cellSet A0 101 (some 2) s0 y) (fun y => q.cellSet A0 101 (some 2) s0 y) (by decide +kernel)
/-- An empty one is greater -/
theorem cellCompare_wrong1 : ¬Law { fns with cellCompare := fun W a b c => cellCompare_ W b a c } := fun q => noC (fun y => law.cellCompare A0 none (some 1) .lt s0 y) (fun y => q.cellCompare A0 none (some 1) .lt s0 y) (by decide +kernel)
/-- NotImplemented for an empty one -/
theorem cellCompare_wrong2 : ¬Law { fns with cellCompare := fun W a b c => if a.isNone || b.isNone then return W.notImpl else cellCompare_ W a b c } := fun q => noC (fun y => law.cellCompare A0 none (some 1) .lt s0 y) (fun y => q.cellCompare A0 none (some 1) .lt s0 y) (by decide +kernel)
/-- Two empty ones are not equal -/
theorem cellCompare_wrong3 : ¬Law { fns with cellCompare := fun W a b c => if a.isNone && b.isNone then return W.ofBool (decide (c = .ne)) else cellCompare_ W a b c } := fun q => noC (fun y => law.cellCompare A0 none none .eq s0 y) (fun y => q.cellCompare A0 none none .eq s0 y) (by decide +kernel)
/-- An exception is dropped -/
theorem cellCompare_wrong4 : ¬Law { fns with cellCompare := fun W a b c => cellCompare_ { W with richCmp := fun a b c => calm (W.ofBool false) (W.richCmp a b c) } a b c } := fun q => noC (fun y => law.cellCompare A0 (some 32) (some 1) .eq s0 y) (fun y => q.cellCompare A0 (some 32) (some 1) .eq s0 y) (by decide +kernel)
/-- `==` in each case -/
theorem cellCompare_wrong5 : ¬Law { fns with cellCompare := fun W a b _ => cellCompare_ W a b .eq } := fun q => noC (fun y => law.cellCompare A0 (some 1) (some 2) .ne s0 y) (fun y => q.cellCompare A0 (some 1) (some 2) .ne s0 y) (by decide +kernel)
/-- False for another object -/
theorem cellRich_wrong1 : ¬Law { fns with cellRich := fun W a b c => withS fun s => if W.isCell b s = false then return W.ofBool false else cellRich_ W a b c } := fun q => noC (fun y => law.cellRich A0 101 1 .eq s0 y) (fun y => q.cellRich A0 101 1 .eq s0 y) (by decide +kernel)
/-- By identity -/
theorem cellRich_wrong2 : ¬Law { fns with cellRich := fun W a b c => withS fun s => if W.isCell b s = false then return W.notImpl else return W.ofBool (cmpInt 0 1 c) } := fun q => noC (fun y => law.cellRich A0 101 101 .eq s0 y) (fun y => q.cellRich A0 101 101 .eq s0 y) (by decide +kernel)
/-- The contents are compared with the other object -/
theorem cellRich_wrong3 : ¬Law { fns with cellRich := fun W a b c => withS fun s => cellCompare_ W (W.cell a s) (some b) c } := fun q => noC (fun y => law.cellRich A0 101 1 .eq s0 y) (fun y => q.cellRich A0 101 1 .eq s0 y) (by decide +kernel)
/-- Only == and != -/
theorem cellRich_wrong4 : ¬Law { fns with cellRich := fun W a b c => if c = .lt then return W.notImpl else cellRich_ W a b c } := fun q => noC (fun y => law.cellRich A0 100 101 .lt s0 y) (fun y => q.cellRich A0 100 101 .lt s0 y) (by decide +kernel)
/-- The name is not cut -/
theorem cellRepr_wrong1 : ¬Law { fns with cellRepr := fun W c => withS fun s => match W.cell c s with | none => cellRepr_ W c | some x => return s!"<cell at {W.addr c s}: {W.tpName x s} object at {W.addr x s}>" } := fun q => noC (fun y => law.cellRepr A0 101 s0 y) (fun y => q.cellRepr A0 101 s0 y) (by decide +kernel)
/-- The repr() of the contents -/
theorem cellRepr_wrong2 : ¬Law { fns with cellRepr := fun W c => withS fun s => match W.cell c s with | none => cellRepr_ W c | some x => do let t ← op (W.repr x); return s!"<cell at {W.addr c s}: {t}>" } := fun q => noC (fun y => law.cellRepr A0 101 s0 y) (fun y => q.cellRepr A0 101 s0 y) (by decide +kernel)
/-- None for an empty one -/
theorem cellRepr_wrong3 : ¬Law { fns with cellRepr := fun W c => withS fun s => if W.cell c s = none then return s!"<cell at {W.addr c s}: None>" else cellRepr_ W c } := fun q => noC (fun y => law.cellRepr A0 100 s0 y) (fun y => q.cellRepr A0 100 s0 y) (by decide +kernel)
/-- The two addresses change places -/
theorem cellRepr_wrong4 : ¬Law { fns with cellRepr := fun W c => withS fun s => cellRepr_ { W with addr := fun x s => if (W.cell c s).isSome then (if W.isCell x s then "0x1" else "0x2") else W.addr x s } c } := fun q => noC (fun y => law.cellRepr A0 101 s0 y) (fun y => q.cellRepr A0 101 s0 y) (by decide +kernel)
/-- None for an empty one -/
theorem cellContents_wrong1 : ¬Law { fns with cellContents := fun W c => withS fun s => return (W.cell c s).getD W.none } := fun q => noC (fun y => law.cellContents A0 100 s0 y) (fun y => q.cellContents A0 100 s0 y) (by decide +kernel)
/-- AttributeError -/
theorem cellContents_wrong2 : ¬Law { fns with cellContents := fun W c => withS fun s => match W.cell c s with | none => fail "AttributeError" "cell_contents" | some x => return x } := fun q => noC (fun y => law.cellContents A0 100 s0 y) (fun y => q.cellContents A0 100 s0 y) (by decide +kernel)
/-- The cell itself -/
theorem cellContents_wrong3 : ¬Law { fns with cellContents := fun _ c => return c } := fun q => noC (fun y => law.cellContents A0 101 s0 y) (fun y => q.cellContents A0 101 s0 y) (by decide +kernel)
/-- `del` is refused -/
theorem cellPut_wrong1 : ¬Law { fns with cellPut := fun W c v => if v.isNone then fail "TypeError" "cannot delete cell_contents" else cellPut_ W c v } := fun q => noC (fun y => law.cellPut A0 101 none s0 y) (fun y => q.cellPut A0 101 none s0 y) (by decide +kernel)
/-- `del` puts None there -/
theorem cellPut_wrong2 : ¬Law { fns with cellPut := fun W c v => cellPut_ W c (some (v.getD W.none)) } := fun q => noC (fun y => law.cellPut A0 101 none s0 y) (fun y => q.cellPut A0 101 none s0 y) (by decide +kernel)
/-- It is not written -/
theorem cellPut_wrong3 : ¬Law { fns with cellPut := fun _ _ _ => return () } := fun q => noC (fun y => law.cellPut A0 101 none s0 y) (fun y => q.cellPut A0 101 none s0 y) (by decide +kernel)
/-- The index is the size -/
theorem revNew_wrong1 : ¬Law { fns with revNew := fun W t q => revNew_ { W with newRev := fun t r => W.newRev t { r with index := r.index + 1 } } t q } := fun q => noC (fun y => law.revNew A0 53 60 s0 y) (fun y => q.revNew A0 53 60 s0 y) (by decide +kernel)
/-- `__reversed__` is not looked at -/
theorem revNew_wrong2 : ¬Law { fns with revNew := fun W t q => revNew_ { W with special := fun o => andThen (W.special o) fun _ s => (.ok none, s) } t q } := fun q => noC (fun y => law.revNew A0 53 64 s0 y) (fun y => q.revNew A0 53 64 s0 y) (by decide +kernel)
/-- None as `__reversed__` is none -/
theorem revNew_wrong3 : ¬Law { fns with revNew := fun W t q => revNew_ { W with special := fun o => andThen (W.special o) fun m s => (.ok (if m = some W.none then none else m), s) } t q } := fun q => noC (fun y => law.revNew A0 53 65 s0 y) (fun y => q.revNew A0 53 65 s0 y) (by decide +kernel)
/-- Each object is taken -/
theorem revNew_wrong4 : ¬Law { fns with revNew := fun W t q => revNew_ { W with isSeq := fun _ _ => true } t q } := fun q => noC (fun y => law.revNew A0 53 66 s0 y) (fun y => q.revNew A0 53 66 s0 y) (by decide +kernel)
/-- The name is not cut -/
theorem revNew_wrong5 : ¬Law { fns with revNew := fun W t q => withS fun s => if W.isSeq q s = false then do let _ ← op (W.special q); withS fun s => fail "TypeError" s!"'{W.tpName q s ++ W.tpName q s ++ W.tpName q s}' object is not reversible" else revNew_ W t q } := fun q => noC (fun y => law.revNew A0 53 66 s0 y) (fun y => q.revNew A0 53 66 s0 y) (by decide +kernel)
/-- An exception of `__len__` is dropped -/
theorem revNew_wrong6 : ¬Law { fns with revNew := fun W t q => revNew_ { W with size := fun o => calm 0 (W.size o) } t q } := fun q => noC (fun y => law.revNew A0 53 63 s0 y) (fun y => q.revNew A0 53 63 s0 y) (by decide +kernel)
/-- Keywords are dropped -/
theorem revVector_wrong1 : ¬Law { fns with revVector := fun W t a n _ => revVector_ W t a n none } := fun q => noC (fun y => law.revVector A0 53 [60] 1 (some ["x"]) s0 y) (fun y => q.revVector A0 53 [60] 1 (some ["x"]) s0 y) (by decide +kernel)
/-- The number is not looked at -/
theorem revVector_wrong2 : ¬Law { fns with revVector := fun W t a _ k => revVector_ W t a 1 k } := fun q => noC (fun y => law.revVector A0 53 [60, 61] 2 none s0 y) (fun y => q.revVector A0 53 [60, 61] 2 none s0 y) (by decide +kernel)
/-- The bit counts -/
theorem revVector_wrong3 : ¬Law { fns with revVector := fun W t a n k => if n ≠ 1 ∧ k = none then fail "TypeError" s!"reversed expected 1 argument, got {n}" else revVector_ W t a n k } := fun q => noC (fun y => law.revVector A0 53 [60] (1 + 2 ^ 63) none s0 y) (fun y => q.revVector A0 53 [60] (1 + 2 ^ 63) none s0 y) (by decide +kernel)
/-- An empty tuple of names is refused -/
theorem revVector_wrong4 : ¬Law { fns with revVector := fun W t a n k => if k.isSome then fail "TypeError" "reversed() takes no keyword arguments" else revVector_ W t a n k } := fun q => noC (fun y => law.revVector A0 53 [60] 1 (some []) s0 y) (fun y => q.revVector A0 53 [60] 1 (some []) s0 y) (by decide +kernel)
/-- It goes up -/
theorem revNext_wrong1 : ¬Law { fns with revNext := fun W r => revNext_ { W with putRev := fun o v s => W.putRev o { v with index := if v.index = -1 then -1 else v.index + 2 } s } r } := fun q => noC (fun y => law.revNext A0 200 s0 y) (fun y => q.revNext A0 200 s0 y) (by decide +kernel)
/-- The index stays -/
theorem revNext_wrong2 : ¬Law { fns with revNext := fun W r => revNext_ { W with putRev := fun o v s => W.putRev o { v with index := if v.index = -1 then -1 else v.index + 1 } s } r } := fun q => noC (fun y => law.revNext A0 200 s0 y) (fun y => q.revNext A0 200 s0 y) (by decide +kernel)
/-- IndexError comes out -/
theorem revNext_wrong3 : ¬Law { fns with revNext := fun W r => revNext_ { W with matches_ := fun e n => W.matches_ e n && n != "IndexError" } r } := fun q => noC (fun y => law.revNext A0 203 s0 y) (fun y => q.revNext A0 203 s0 y) (by decide +kernel)
/-- Each exception is the end -/
theorem revNext_wrong4 : ¬Law { fns with revNext := fun W r => revNext_ { W with matches_ := fun _ _ => true } r } := fun q => noC (fun y => law.revNext A0 204 s0 y) (fun y => q.revNext A0 204 s0 y) (by decide +kernel)
/-- The sequence is kept at the end -/
theorem revNext_wrong5 : ¬Law { fns with revNext := fun W r => revNext_ { W with putRev := fun o v s => W.putRev o { v with seq := (W.rev o s).seq } s } r } := fun q => noC (fun y => law.revNext A0 203 s0 y) (fun y => q.revNext A0 203 s0 y) (by decide +kernel)
/-- The index is read again behind the call -/
theorem revNext_wrong6 : ¬Law { fns with revNext := fun W r => withS fun s => match (W.rev r s).seq with | some q => (if 0 ≤ (W.rev r s).index then do let x ← op (W.getItem q (W.rev r s).index); withS fun s => step (W.putRev r { W.rev r s with index := (W.rev r s).index - 1 }); return some x else revNext_ W r) | none => revNext_ W r } := fun q => noC (fun y => law.revNext A0 206 s0 y) (fun y => q.revNext A0 206 s0 y) (by decide +kernel)
/-- The size is not asked for -/
theorem revLen_wrong1 : ¬Law { fns with revLen := fun W r => withS fun s => make (W.int ((W.rev r s).index + 1)) } := fun q => noC (fun y => law.revLen A0 205 s0 y) (fun y => q.revLen A0 205 s0 y) (by decide +kernel)
/-- The index -/
theorem revLen_wrong2 : ¬Law { fns with revLen := fun W r => withS fun s => if (W.rev r s).index = -1 then revLen_ W r else do let _ ← sizeN W (W.rev r s).seq; make (W.int (W.rev r s).index) } := fun q => noC (fun y => law.revLen A0 200 s0 y) (fun y => q.revLen A0 200 s0 y) (by decide +kernel)
/-- The size when it is less -/
theorem revLen_wrong3 : ¬Law { fns with revLen := fun W r => withS fun s => do let n ← sizeN W (W.rev r s).seq; make (W.int (min n ((W.rev r s).index + 1))) } := fun q => noC (fun y => law.revLen A0 205 s0 y) (fun y => q.revLen A0 205 s0 y) (by decide +kernel)
/-- The size is asked for at the end, too -/
theorem revLen_wrong4 : ¬Law { fns with revLen := fun W r => withS fun s => do let n ← sizeN W (W.rev r s).seq; make (W.int (if n < (W.rev r s).index + 1 then 0 else (W.rev r s).index + 1)) } := fun q => noC (fun y => law.revLen A0 201 s0 y) (fun y => q.revLen A0 201 s0 y) (by decide +kernel)
/-- Without the index -/
theorem revReduce_wrong1 : ¬Law { fns with revReduce := fun W r => withS fun s => match (W.rev r s).seq with | some q => do let u ← make (W.newTuple [q]); make (W.newTuple [W.typeOf r s, u]) | none => revReduce_ W r } := fun q => noC (fun y => law.revReduce A0 200 s0 y) (fun y => q.revReduce A0 200 s0 y) (by decide +kernel)
/-- The number of items that are left -/
theorem revReduce_wrong2 : ¬Law { fns with revReduce := fun W r => revReduce_ { W with int := fun n => W.int (n + 1) } r } := fun q => noC (fun y => law.revReduce A0 200 s0 y) (fun y => q.revReduce A0 200 s0 y) (by decide +kernel)
/-- (type, ()) for one that is used up -/
theorem revReduce_wrong3 : ¬Law { fns with revReduce := fun W r => withS fun s => if (W.rev r s).index = -1 then do let e ← make (W.newTuple []); make (W.newTuple [W.typeOf r s, e]) else revReduce_ W r } := fun q => noC (fun y => law.revReduce A0 201 s0 y) (fun y => q.revReduce A0 201 s0 y) (by decide +kernel)
/-- Always reversed -/
theorem revReduce_wrong4 : ¬Law { fns with revReduce := fun W r => revReduce_ { W with typeOf := fun _ _ => W.none } r } := fun q => noC (fun y => law.revReduce A0 200 s0 y) (fun y => q.revReduce A0 200 s0 y) (by decide +kernel)
/-- It is not limited -/
theorem revSet_wrong1 : ¬Law { fns with revSet := fun W r x => do let i ← op (W.asSsize x); withS fun s => if (W.rev r s).index ≠ -1 then do let _ ← sizeN W (W.rev r s).seq; withS fun s => step (W.putRev r { W.rev r s with index := i }); return W.none else return W.none } := fun q => noC (fun y => law.revSet A0 200 41 s0 y) (fun y => q.revSet A0 200 41 s0 y) (by decide +kernel)
/-- Up to the size -/
theorem revSet_wrong2 : ¬Law { fns with revSet := fun W r x => revSet_ { W with size := fun q => andThen (W.size q) fun n s => (.ok (n + 1), s) } r x } := fun q => noC (fun y => law.revSet A0 200 41 s0 y) (fun y => q.revSet A0 200 41 s0 y) (by decide +kernel)
/-- The state is not looked at for one that is used up -/
theorem revSet_wrong3 : ¬Law { fns with revSet := fun W r x => withS fun s => if (W.rev r s).index = -1 then return W.none else revSet_ W r x } := fun q => noC (fun y => law.revSet A0 201 32 s0 y) (fun y => q.revSet A0 201 32 s0 y) (by decide +kernel)
/-- One that is used up starts again -/
theorem revSet_wrong4 : ¬Law { fns with revSet := fun W r x => do let i ← op (W.asSsize x); withS fun s => if (W.rev r s).index = -1 then do step (W.putRev r ⟨i, none⟩); return W.none else revSet_ W r x } := fun q => noC (fun y => law.revSet A0 201 1 s0 y) (fun y => q.revSet A0 201 1 s0 y) (by decide +kernel)
/-- Not below 0 -/
theorem revSet_wrong5 : ¬Law { fns with revSet := fun W r x => revSet_ { W with asSsize := fun o => andThen (W.asSsize o) fun i s => (.ok (max 0 i), s) } r x } := fun q => noC (fun y => law.revSet A0 200 40 s0 y) (fun y => q.revSet A0 200 40 s0 y) (by decide +kernel)
/-- Always a SimpleNamespace -/
theorem nsNew_wrong1 : ¬Law { fns with nsNew := fun W _ => nsNew_ W W.nsType } := fun q => noC (fun y => law.nsNew A0 51 s0 y) (fun y => q.nsNew A0 51 s0 y) (by decide +kernel)
/-- Without a dict -/
theorem nsNew_wrong2 : ¬Law { fns with nsNew := fun W t => make (W.alloc t) } := fun q => noC (fun y => law.nsNew A0 51 s0 y) (fun y => q.nsNew A0 51 s0 y) (by decide +kernel)
/-- The dict of another namespace -/
theorem nsNew_wrong3 : ¬Law { fns with nsNew := fun W t => do let x ← make (W.alloc t); step (W.putDict x (W.none)); return x } := fun q => noC (fun y => law.nsNew A0 51 s0 y) (fun y => q.nsNew A0 51 s0 y) (by decide +kernel)
/-- Keywords are dropped -/
theorem nsInit_wrong1 : ¬Law { fns with nsInit := fun W x a _ => nsInit_ W x a none } := fun q => noC (fun y => law.nsInit A0 300 [] (some 403) s0 y) (fun y => q.nsInit A0 300 [] (some 403) s0 y) (by decide +kernel)
/-- The keywords go first -/
theorem nsInit_wrong2 : ¬Law { fns with nsInit := fun W x a k => do nsInit_ W x [] k; nsInit_ W x a none } := fun q => noC (fun y => law.nsInit A0 300 [401] (some 403) s0 y) (fun y => q.nsInit A0 300 [401] (some 403) s0 y) (by decide +kernel)
/-- Keys of the mapping are not checked -/
theorem nsInit_wrong3 : ¬Law { fns with nsInit := fun W x a k => match a with | [d] => withS fun s => if W.exactDict d s = true then do op (W.update (W.dict x s) d); nsInit_ W x [] k else nsInit_ W x a k | _ => nsInit_ W x a k } := fun q => noC (fun y => law.nsInit A0 300 [404] none s0 y) (fun y => q.nsInit A0 300 [404] none s0 y) (by decide +kernel)
/-- More arguments are dropped -/
theorem nsInit_wrong4 : ¬Law { fns with nsInit := fun W x a k => nsInit_ W x (a.take 1) k } := fun q => noC (fun y => law.nsInit A0 300 [403, 403] none s0 y) (fun y => q.nsInit A0 300 [403, 403] none s0 y) (by decide +kernel)
/-- The full name in the text -/
theorem nsInit_wrong5 : ¬Law { fns with nsInit := fun W x a k => nsInit_ { W with shortName := W.tpName } x a k } := fun q => noC (fun y => law.nsInit A0 300 [403, 403] none s0 y) (fun y => q.nsInit A0 300 [403, 403] none s0 y) (by decide +kernel)
/-- The mapping is not made a dict -/
theorem nsInit_wrong6 : ¬Law { fns with nsInit := fun W x a k => nsInit_ { W with exactDict := fun _ _ => true } x a k } := fun q => noC (fun y => law.nsInit A0 300 [33] none s0 y) (fun y => q.nsInit A0 300 [33] none s0 y) (by decide +kernel)
/-- The name of the class -/
theorem nsRepr_wrong1 : ¬Law { fns with nsRepr := fun W x => nsRepr_ { W with nsType := W.none } x } := fun q => noC (fun y => law.nsRepr A0 300 s0 y) (fun y => q.nsRepr A0 300 s0 y) (by decide +kernel)
/-- Always namespace -/
theorem nsRepr_wrong2 : ¬Law { fns with nsRepr := fun W x => nsRepr_ { W with typeOf := fun _ _ => W.nsType } x } := fun q => noC (fun y => law.nsRepr A0 301 s0 y) (fun y => q.nsRepr A0 301 s0 y) (by decide +kernel)
/-- An exception of a repr() is dropped -/
theorem nsRepr_wrong3 : ¬Law { fns with nsRepr := fun W x => nsRepr_ { W with repr := fun o => calm "?" (W.repr o) } x } := fun q => noC (fun y => law.nsRepr A0 304 s0 y) (fun y => q.nsRepr A0 304 s0 y) (by decide +kernel)
/-- It is not left behind an exception -/
theorem nsRepr_wrong4 : ¬Law { fns with nsRepr := fun W x => ⟨fun n s => match (nsRepr_ { W with leave := fun _ s => s } x).run n s with | some (.ok a, s) => some (.ok a, W.leave x s) | r => r, fun {n m s y} l h => by
    cases e : (nsRepr_ { W with leave := fun _ s => s } x).run n s with
    | none => rw [e] at h; cases h
    | some r => rw [(nsRepr_ { W with leave := fun _ s => s } x).mono l e]; rw [e] at h; exact h⟩ } := fun q => noC (fun y => law.nsRepr A0 304 s0 y) (fun y => q.nsRepr A0 304 s0 y) (by decide +kernel)
/-- Empty keys are written -/
theorem nsRepr_wrong5 : ¬Law { fns with nsRepr := fun W x => nsRepr_ { W with text := fun o s => if W.text o s = "" then "?" else W.text o s } x } := fun q => noC (fun y => law.nsRepr A0 301 s0 y) (fun y => q.nsRepr A0 301 s0 y) (by decide +kernel)
/-- One that is being written has no brackets -/
theorem nsRepr_wrong6 : ¬Law { fns with nsRepr := fun W x => do let i ← op (W.enter x); if i = true then return "..." else nsRepr_ W x } := fun q => noC (fun y => law.nsRepr A0 303 s0 y) (fun y => q.nsRepr A0 303 s0 y) (by decide +kernel)
/-- By identity -/
theorem nsCompare_wrong1 : ¬Law { fns with nsCompare := fun W a b c => withS fun s => if c = .eq ∧ W.isNs b s = true then return W.ofBool (cmpInt 0 1 c) else nsCompare_ W a b c } := fun q => noC (fun y => law.nsCompare A0 300 301 .eq s0 y) (fun y => q.nsCompare A0 300 301 .eq s0 y) (by decide +kernel)
/-- `!=` is `==` -/
theorem nsCompare_wrong2 : ¬Law { fns with nsCompare := fun W a b c => nsCompare_ W a b (if c = .ne then .eq else c) } := fun q => noC (fun y => law.nsCompare A0 300 301 .ne s0 y) (fun y => q.nsCompare A0 300 301 .ne s0 y) (by decide +kernel)
/-- `<` compares the dicts -/
theorem nsCompare_wrong3 : ¬Law { fns with nsCompare := fun W a b c => withS fun s => if c = .lt then op (W.richCmp (W.dict a s) (W.dict b s) c) else nsCompare_ W a b c } := fun q => noC (fun y => law.nsCompare A0 300 301 .lt s0 y) (fun y => q.nsCompare A0 300 301 .lt s0 y) (by decide +kernel)
/-- False for another object -/
theorem nsCompare_wrong4 : ¬Law { fns with nsCompare := fun W a b c => withS fun s => if W.isNs b s = false then return W.ofBool false else nsCompare_ W a b c } := fun q => noC (fun y => law.nsCompare A0 300 1 .eq s0 y) (fun y => q.nsCompare A0 300 1 .eq s0 y) (by decide +kernel)
/-- Without the dict -/
theorem nsReduce_wrong1 : ¬Law { fns with nsReduce := fun W x => withS fun s => do let e ← make (W.newTuple []); make (W.newTuple [W.typeOf x s, e]) } := fun q => noC (fun y => law.nsReduce A0 301 s0 y) (fun y => q.nsReduce A0 301 s0 y) (by decide +kernel)
/-- Always types.SimpleNamespace -/
theorem nsReduce_wrong2 : ¬Law { fns with nsReduce := fun W x => nsReduce_ { W with typeOf := fun _ _ => W.nsType } x } := fun q => noC (fun y => law.nsReduce A0 301 s0 y) (fun y => q.nsReduce A0 301 s0 y) (by decide +kernel)
/-- A copy of the dict -/
theorem nsReduce_wrong3 : ¬Law { fns with nsReduce := fun W x => withS fun s => do let e ← make (W.newTuple []); let d ← make W.newDict; op (W.update d (W.dict x s)); make (W.newTuple [W.typeOf x s, e, d]) } := fun q => noC (fun y => law.nsReduce A0 301 s0 y) (fun y => q.nsReduce A0 301 s0 y) (by decide +kernel)
/-- The dict is the argument -/
theorem nsReduce_wrong4 : ¬Law { fns with nsReduce := fun W x => withS fun s => do let e ← make (W.newTuple [W.dict x s]); make (W.newTuple [W.typeOf x s, e]) } := fun q => noC (fun y => law.nsReduce A0 301 s0 y) (fun y => q.nsReduce A0 301 s0 y) (by decide +kernel)
/-- Keywords are dropped -/
theorem nsReplace_wrong1 : ¬Law { fns with nsReplace := fun W x a _ => nsReplace_ W x a none } := fun q => noC (fun y => law.nsReplace A0 300 [] (some 403) s0 y) (fun y => q.nsReplace A0 300 [] (some 403) s0 y) (by decide +kernel)
/-- Arguments are dropped -/
theorem nsReplace_wrong2 : ¬Law { fns with nsReplace := fun W x _ k => nsReplace_ W x [] k } := fun q => noC (fun y => law.nsReplace A0 300 [1] none s0 y) (fun y => q.nsReplace A0 300 [1] none s0 y) (by decide +kernel)
/-- Always types.SimpleNamespace -/
theorem nsReplace_wrong3 : ¬Law { fns with nsReplace := fun W x a k => nsReplace_ { W with typeOf := fun _ _ => W.nsType } x a k } := fun q => noC (fun y => law.nsReplace A0 301 [] none s0 y) (fun y => q.nsReplace A0 301 [] none s0 y) (by decide +kernel)
/-- The answer of the type is not looked at -/
theorem nsReplace_wrong4 : ¬Law { fns with nsReplace := fun W x a k => nsReplace_ { W with isNs := fun _ _ => true } x a k } := fun q => noC (fun y => law.nsReplace A0 302 [] none s0 y) (fun y => q.nsReplace A0 302 [] none s0 y) (by decide +kernel)
/-- x itself is changed -/
theorem nsReplace_wrong5 : ¬Law { fns with nsReplace := fun W x a k => if a ≠ [] then nsReplace_ W x a k else do nsInit_ W x [] k; return x } := fun q => noC (fun y => law.nsReplace A0 300 [] (some 403) s0 y) (fun y => q.nsReplace A0 300 [] (some 403) s0 y) (by decide +kernel)
/-- Keys are checked -/
theorem nsReplace_wrong6 : ¬Law { fns with nsReplace := fun W x a k => do nsInit_ W x [] k; nsReplace_ W x a k } := fun q => noC (fun y => law.nsReplace A0 300 [] (some 404) s0 y) (fun y => q.nsReplace A0 300 [] (some 404) s0 y) (by decide +kernel)
/-- Keywords are dropped -/
theorem nsMake_wrong1 : ¬Law { fns with nsMake := fun W _ => nsMake_ W none } := fun q => noC (fun y => law.nsMake A0 (some 403) s0 y) (fun y => q.nsMake A0 (some 403) s0 y) (by decide +kernel)
/-- The dict itself, not a copy -/
theorem nsMake_wrong2 : ¬Law { fns with nsMake := fun W k => match k with | some k => do let x ← nsNew_ W W.nsType; step (W.putDict x k); return x | none => nsMake_ W none } := fun q => noC (fun y => law.nsMake A0 (some 403) s0 y) (fun y => q.nsMake A0 (some 403) s0 y) (by decide +kernel)
/-- An exception is dropped -/
theorem nsMake_wrong3 : ¬Law { fns with nsMake := fun W k => nsMake_ { W with update := fun d e => calm () (W.update d e) } k } := fun q => noC (fun y => law.nsMake A0 (some 32) s0 y) (fun y => q.nsMake A0 (some 32) s0 y) (by decide +kernel)
/-- Keys are checked -/
theorem nsMake_wrong4 : ¬Law { fns with nsMake := fun W k => do let x ← nsNew_ W W.nsType; nsInit_ W x [] k; return x } := fun q => noC (fun y => law.nsMake A0 (some 404) s0 y) (fun y => q.nsMake A0 (some 404) s0 y) (by decide +kernel)

/-- A reversed object that has a place has a sequence. -/
def Whole {O E S : Type} (W : World O E S) (r : O) (s : S) : Prop := 0 ≤ (W.rev r s).index → (W.rev r s).seq ≠ none
/-- When each question of the outside leaves a reversed object with a place and a sequence, or used up, so does next(). -/
def StaysUsedUp : Prop := ∀ {O E S : Type} (W : World O E S) (r : O) (s : S) (y : Res E S (Option O)), (∀ q i s, Whole W r s → Whole W r (W.getItem q i s).2) → Whole W r s → Gives (fns.revNext W r) s y → Whole W r y.2
theorem set_lookup (k : Nat) (v : Rev Nat) : ∀ l : List (Nat × Rev Nat), ((set l k v).lookup k).getD v = v
  | [] => rfl
  | p :: l => by
    by_cases e : p.1 = k
    · rw [show set (p :: l) k v = (k, v) :: set l k v by unfold set; rw [List.map_cons, if_pos e], List.lookup_cons_self]; rfl
    · rw [show set (p :: l) k v = p :: set l k v by unfold set; rw [List.map_cons, if_neg e], List.lookup_cons, show (k == p.1) = false from beq_eq_false_iff_ne.2 fun h => e h.symm]; exact set_lookup k v l
theorem staysUsedUp_refuted : ¬StaysUsedUp := fun p => by
  have h := p A0 206 s0 (.ok (some 5), A0.putRev 206 ⟨0, none⟩ (A0.getItem 59 1 s0).2) (fun q i s h => ?_) (fun _ => by decide) ((law.revNext A0 206 s0 _).1 ⟨fun _ => ⟨nofun, fun q e => ?_⟩, fun g => absurd (by decide) g⟩)
  · exact h (by decide) (by decide)
  · by_cases e : q = 59
    · subst e
      have a : A0.rev 206 (A0.getItem 59 i s).2 = ⟨-1, none⟩ := set_lookup 206 ⟨-1, none⟩ s.revs
      intro g; rw [a] at g; exact absurd g (by decide)
    · have a : (A0.getItem q i s).2.revs = s.revs := by
        show (if q = 59 then { s with revs := set s.revs 206 ⟨-1, none⟩ } else s).revs = s.revs; rw [if_neg e]
      show 0 ≤ (((A0.getItem q i s).2.revs.lookup 206).getD ⟨-1, none⟩).index → (((A0.getItem q i s).2.revs.lookup 206).getD ⟨-1, none⟩).seq ≠ none
      rw [a]; exact h
  · cases (show some 59 = some q from e); rfl
end PyLean.CoreLibs.Sml
