import PyLean.DictSet.OdOrder.Copy

/-!
The laws of this directory are about something (a heap with ods in step that is made by the programs themselves), they fix the pairs of an
od (`od_unique`), and functions that are wrong about the order do not fulfil them.
-/

namespace PyLean.DictSet.OdObj.Order

open PyLean PyLean.JsonMod PyLean.JsonMod.Any
open PyLean.JsonMod.DecObj (JM Exn Out Then raise lift bind_run pure_run raise_run ite_run)

section
variable {κ : Type} [DecidableEq κ] {C : Cfg κ}

/-- `list(od.items())`. -/
def itemsOf (C : Cfg κ) (fuel i : Nat) : M κ (List (Ob κ)) := listed C fuel (itemsIterP (world0 C) (some (.od i)))

theorem itemsOf_ok (F : Fine C) {s : S κ} {i fuel : Nat} {l} (D : Od C s i l) (hn : l.length < fuel) : (itemsOf C fuel i s).1 = .ok (pairs l) := by
  obtain ⟨_, _, _, _, ⟨s', h, _⟩, _⟩ := reversedOrder_proven κ C s i l fuel F D hn
  exact congrArg Prod.fst h

omit [DecidableEq κ] in
theorem pairs_inj : ∀ {l m : List (Ob κ × Ob κ)}, pairs l = pairs m → l = m
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [pairs] at h
  | _ :: _, [], h => by simp [pairs] at h
  | (a, b) :: l, (c, d) :: m, h => by
    simp only [pairs, List.map_cons, List.cons.injEq, Ob.cons.injEq, and_true] at h
    obtain ⟨⟨rfl, rfl⟩, h⟩ := h
    rw [pairs_inj (l := l) (m := m) h]

/-- An od in step has one list of pairs. -/
theorem od_unique (F : Fine C) {s : S κ} {i : Nat} {l m} (D : Od C s i l) (D' : Od C s i m) : l = m := by
  have a := itemsOf_ok (fuel := l.length + m.length + 1) F D (by omega)
  have b := itemsOf_ok (fuel := l.length + m.length + 1) F D' (by omega)
  exact pairs_inj (Except.ok.inj (a.symm.trans b))
end

/-! ### A heap -/

/-- Keys are atoms, equal if they are congruent modulo 10; a dict grows with its first entry. -/
def toyN : Ob Nat → Ob Nat
  | .atom a => .atom (a % 10)
  | a => a
def toyE (a b : Ob Nat) : Bool := decide (toyN a = toyN b)
def toyH (a : Ob Nat) : Int := match toyN a with
  | .atom a => (a : Nat)
  | _ => 0
def toy : Cfg Nat := ⟨toyE, toyH, fun a b => decide (a = b), fun l _ => List.range l.length, fun d => if d.ents.isEmpty then some 3 else none⟩

theorem toy_fine : Fine toy where
  refl a := decide_eq_true rfl
  symm a b h := decide_eq_true (of_decide_eq_true h).symm
  trans a b c h h' := decide_eq_true ((of_decide_eq_true h).trans (of_decide_eq_true h'))
  agree a b h := by show toyH a = toyH b; unfold toyH; rw [of_decide_eq_true h]
  reach l i x h := by
    have := (List.getElem?_eq_some_iff.1 h).1
    simpa [toy] using this

def A : Ob Nat := .atom 1
/-- Equal to `A`, another object. -/
def A' : Ob Nat := .atom 11
def B : Ob Nat := .atom 2
def V : Ob Nat := .str "v"
def X : Ob Nat := .str "x"

def bare : S Nat := ⟨fun _ => ⟨false, zeroF, ⟨[], 0, 0⟩⟩, 0, fun _ => {}, 0, ⟨false, none, 0, 0⟩, 0, 0⟩

/-- `OrderedDict([(A, V), (B, X)])`, at 0. -/
def make : M Nat Unit := do
  let _ ← newOdP (world toy)
  (world toy).setItem (.od 0) A V
  (world toy).setItem (.od 0) B X
@[irreducible] def heap : S Nat := (make bare).2

/-- The od at 0 has the pairs `(A, V)`, `(B, X)`, in this order: the hypotheses of the laws hold here. -/
theorem heap_od : Od toy heap 0 [(A, V), (B, X)] := by
  have F := toy_fine
  obtain ⟨s1, h1, h2, _⟩ := newOd_ok toy bare
  have e : bare.objs = 0 := rfl
  rw [e] at h1 h2
  obtain ⟨o, nb, kb, h3, _, _, h4⟩ := put_ok F h2 A V
  obtain ⟨o', nb', kb', h5, _, _, h6⟩ := put_ok F h4 B X
  have : heap = After (After s1 0 o nb kb) 0 o' nb' kb' := by
    have h3 : (world toy).setItem (.od 0) A V s1 = _ := h3
    have h5 : (world toy).setItem (.od 0) B X (After s1 0 o nb kb) = _ := h5
    simp only [heap, make, bind_run, h1, h3, h5]
  rw [this]
  exact h6

/-- The od and a second one with the same pairs in the other order, at 1, and a `dict` like that, at 2. -/
def make3 : M Nat Unit := do
  let _ ← newOdP (world toy)
  (world toy).setItem (.od 1) B X
  (world toy).setItem (.od 1) A V
  let _ ← newObj false
  change (withEnts 2 fun _ => [some (B, toyH B, X), some (A, toyH A, V)])
@[irreducible] def heap3 : S Nat := (make3 heap).2

theorem heap3_ok : Od toy heap3 0 [(A, V), (B, X)] ∧ Od toy heap3 1 [(B, X), (A, V)] ∧ Dct toy heap3 2 [(B, X), (A, V)] := by
  have F := toy_fine
  have e : heap.objs = 1 := by decide +kernel
  obtain ⟨s1, h1, h2, k1, _⟩ := newOd_ok toy heap
  rw [e] at h1 h2 k1
  have D1 := k1.1 0 _ (by decide) heap_od
  obtain ⟨o, nb, kb, h3, u1, u2, h4⟩ := put_ok F h2 B X
  have D2 := (keeps_after _ 1 o u1 u2).1 0 _ (by decide) D1
  obtain ⟨o', nb', kb', h5, v1, v2, h6⟩ := put_ok F h4 A V
  have D3 := (keeps_after _ 1 o' v1 v2).1 0 _ (by decide) D2
  have h3 : (world toy).setItem (.od 1) B X s1 = _ := h3
  have h5 : (world toy).setItem (.od 1) A V (After s1 1 o nb kb) = _ := h5
  have hs : heap3 = ((do let _ ← newObj false
                         change (withEnts 2 fun _ => [some (B, toyH B, X), some (A, toyH A, V)]) : M Nat Unit)
      (After (After s1 1 o nb kb) 1 o' nb' kb')).2 := by
    simp only [heap3, make3, bind_run, h1, h3, h5]
  have hn : (After (After s1 1 o nb kb) 1 o' nb' kb').objs = 2 := by
    have : s1.objs = 2 := by
      have : s1 = (newOdP (world toy) heap).2 := by rw [h1]
      rw [this]; decide +kernel
    exact this
  generalize After (After s1 1 o nb kb) 1 o' nb' kb' = t at hs hn h6 D3
  have g : ∀ j, j ≠ 2 → heap3.obj j = t.obj j := by
    intro j hj
    rw [hs]
    show upd (upd t.obj t.objs _) 2 _ j = _
    rw [hn, upd_ne _ _ hj, upd_ne _ _ hj]
  have go : heap3.objs = 3 := by rw [hs]; show t.objs + 1 = 3; rw [hn]
  have gn : heap3.nodes = t.nodes := by rw [hs]; rfl
  have gk : t.kids ≤ heap3.kids := by rw [hs]; exact Nat.le_succ _
  have g2 : (heap3.obj 2).isOd = false ∧ (heap3.obj 2).d.ents = [some (B, toyH B, X), some (A, toyH A, V)] := by
    rw [hs]
    simp [newObj, withEnts, modObj, change, bind_run, hn]
  refine ⟨od_congr D3 (g 0 (by decide +kernel)) (by omega) (by omega) gk, od_congr h6 (g 1 (by decide +kernel)) (by omega) (by omega) gk, ⟨by omega, g2.1, ?_, by rw [g2.2]; rfl⟩⟩
  rw [g2.2]
  refine ⟨fun j x h => ?_, fun a b x y h1 h2 h => ?_⟩
  · match j with
    | 0 => simp at h; subst h; rfl
    | 1 => simp at h; subst h; rfl
    | j + 2 => simp at h
  · match a, b with
    | 0, 0 | 1, 1 => rfl
    | 0, 1 => simp at h1 h2; subst h1 h2; exact absurd h (by decide +kernel)
    | 1, 0 => simp at h1 h2; subst h1 h2; exact absurd h (by decide +kernel)
    | a + 2, _ => simp at h1
    | _, b + 2 => simp at h2

/-- What a program gives, and the items of the od `i` after it. -/
def after (p : M Nat (Ob Nat)) (i : Nat) (s : S Nat) : Option (Ob Nat × List (Ob Nat)) :=
  match p s with
  | (.ok r, s') => match (itemsOf toy 9 i s').1 with
    | .ok l => some (r, l)
    | .error _ => none
  | (.error _, _) => none

theorem after_ok {p : M Nat (Ob Nat)} {i : Nat} {s s' : S Nat} {r : Ob Nat} {l} (h : p s = (.ok r, s')) (D : Od toy s' i l) (hl : l.length < 9) :
    after p i s = some (r, pairs l) := by
  simp only [after, h, itemsOf_ok toy_fine D hl]

/-! ### Wrong functions -/

abbrev W0 (i : Nat) := (world toy).od (.od i)
def unit (p : M Nat Unit) : M Nat (Ob Nat) := do p; return .none

/-- `od[A'] = X`, as `SetOrder` has it for the key that is there: the first pair keeps its place and its key. -/
theorem set_at (f : M Nat Unit) (h : ∃ s', f heap = (.ok (), s') ∧ Od toy s' 0 [(A, X), (B, X)]) : after (unit f) 0 heap = some (.none, pairs [(A, X), (B, X)]) := by
  obtain ⟨s', h1, h2⟩ := h
  exact after_ok (by simp only [unit, bind_run, h1, pure_run]) h2 (by decide +kernel)

/-- An assignment that puts the key at the end, one that keeps the old value, one that takes the new key object. -/
def setMovesP (fuel : Nat) (k v : Ob Nat) : M Nat Unit := do
  let _ ← popP (W0 0) fuel k (some .none)
  setItemP (W0 0) fuel k v
def setKeepsP (fuel : Nat) (k v : Ob Nat) : M Nat Unit := do
  let _ ← setdefaultP (world toy) fuel (.od 0) k v
def setNewKeyP (fuel : Nat) (k v : Ob Nat) : M Nat Unit := do
  setMovesP fuel k v
  let _ ← moveP (world toy) fuel (.od 0) k false

/-- The part of `SetOrder` for a key that is there, for any function. -/
def SetsInPlace (set : Nat → Ob Nat → Ob Nat → M Nat Unit) : Prop :=
  ∀ s l k v fuel, Od toy s 0 l → l.length < fuel → ∀ a p w b, l = a ++ (p, w) :: b → toy.e p k = true →
    ∃ s', set fuel k v s = (.ok (), s') ∧ Od toy s' 0 (a ++ (p, v) :: b) ∧ Keeps toy s s' 0

theorem set_wrong : SetsInPlace (setItemP (W0 0)) ∧ ¬SetsInPlace setMovesP ∧ ¬SetsInPlace setKeepsP ∧ ¬SetsInPlace setNewKeyP := by
  refine ⟨fun s l k v fuel D hn a p w b hl he => (((setOrder_proven Nat toy s 0 l k v fuel toy_fine D hn).1 a p w b hl he).1), ?_, ?_, ?_⟩ <;> intro h <;>
    · obtain ⟨s', h1, h2, _⟩ := h heap _ A' X 9 heap_od (by decide +kernel) [] A V [(B, X)] rfl (by decide +kernel)
      exact absurd (set_at _ ⟨s', h1, h2⟩) (by decide +kernel)

/-- `MoveOrder` for a key that is there, for any function. -/
def Moves (mv : Nat → Ob Nat → Bool → M Nat (Ob Nat)) : Prop :=
  ∀ s l k last fuel, Od toy s 0 l → l.length < fuel → ∀ a p w b, l = a ++ (p, w) :: b → toy.e p k = true →
    ∃ s', mv fuel k last s = (.ok .none, s') ∧ Od toy s' 0 (if last then a ++ b ++ [(p, w)] else (p, w) :: (a ++ b)) ∧ Keeps toy s s' 0

/-- `pop` and an assignment: this puts the object `k` into the od. -/
def movePopP (fuel : Nat) (k : Ob Nat) (_ : Bool) : M Nat (Ob Nat) := do
  let v ← popP (W0 0) fuel k none
  setItemP (W0 0) fuel k v
  return .none

theorem move_wrong : Moves (fun fuel k last => moveP (world toy) fuel (.od 0) k last) ∧ ¬Moves (fun fuel k _ => moveP (world toy) fuel (.od 0) k true) ∧
    ¬Moves (fun fuel k last => moveP (world toy) fuel (.od 0) k !last) ∧ ¬Moves (fun _ _ _ => pure .none) ∧ ¬Moves movePopP := by
  refine ⟨fun s l k last fuel D hn a p w b hl he => (moveOrder_proven Nat toy s 0 l k last fuel toy_fine D hn).1 a p w b hl he, ?_, ?_, ?_, ?_⟩ <;> intro h
  · obtain ⟨s', h1, h2, _⟩ := h heap _ B false 9 heap_od (by decide +kernel) [(A, V)] B X [] rfl (by decide +kernel)
    exact absurd (after_ok h1 h2 (by decide +kernel)) (by decide +kernel)
  · obtain ⟨s', h1, h2, _⟩ := h heap _ A' true 9 heap_od (by decide +kernel) [] A V [(B, X)] rfl (by decide +kernel)
    exact absurd (after_ok h1 h2 (by decide +kernel)) (by decide +kernel)
  · obtain ⟨s', h1, h2, _⟩ := h heap _ A' true 9 heap_od (by decide +kernel) [] A V [(B, X)] rfl (by decide +kernel)
    exact absurd (after_ok h1 h2 (by decide +kernel)) (by decide +kernel)
  · obtain ⟨s', h1, h2, _⟩ := h heap _ A' true 9 heap_od (by decide +kernel) [] A V [(B, X)] rfl (by decide +kernel)
    exact absurd (after_ok h1 h2 (by decide +kernel)) (by decide +kernel)

/-- `PopOrder` for a key that is there, for any function. -/
def Pops (pop : Nat → Ob Nat → Option (Ob Nat) → M Nat (Ob Nat)) : Prop :=
  ∀ s l k dflt fuel, Od toy s 0 l → l.length < fuel → ∀ a p w b, l = a ++ (p, w) :: b → toy.e p k = true →
    ∃ s', pop fuel k dflt s = (.ok w, s') ∧ Od toy s' 0 (a ++ b) ∧ Keeps toy s s' 0

/-- One that only reads the value, one that gives the default, one that takes the last pair. -/
def popReadsP (fuel : Nat) (k : Ob Nat) (_ : Option (Ob Nat)) : M Nat (Ob Nat) := setdefaultP (world toy) fuel (.od 0) k .none
def popDefaultP (fuel : Nat) (k : Ob Nat) (d : Option (Ob Nat)) : M Nat (Ob Nat) := do
  let v ← popP (W0 0) fuel k none
  return d.getD v
def popLastP (fuel : Nat) (k : Ob Nat) (_ : Option (Ob Nat)) : M Nat (Ob Nat) := do
  let v ← setdefaultP (world toy) fuel (.od 0) k .none
  let _ ← popP (W0 0) fuel B none
  return v

theorem pop_wrong : Pops (popP (W0 0)) ∧ ¬Pops popReadsP ∧ ¬Pops popDefaultP ∧ ¬Pops popLastP := by
  refine ⟨fun s l k dflt fuel D hn a p w b hl he => ?_, ?_, ?_, ?_⟩
  · obtain ⟨s', h1, h2, h3, _⟩ := (popOrder_proven Nat toy s 0 l k dflt fuel toy_fine D hn).1 a p w b hl he
    exact ⟨s', h1, h2, h3⟩
  all_goals
    intro h
    obtain ⟨s', h1, h2, _⟩ := h heap _ A' (some X) 9 heap_od (by decide +kernel) [] A V [(B, X)] rfl (by decide +kernel)
    exact absurd (after_ok h1 h2 (by decide +kernel)) (by decide +kernel)

/-- `UpdateOrder` for a list of pairs, for any function. -/
def Updates (up : Nat → Ob Nat → M Nat (Ob Nat)) : Prop :=
  ∀ s l ms fuel, Od toy s 0 l → ms.length < fuel → ∃ s' l', up fuel (.lst (.ofList (pairs ms))) s = (.ok .none, s') ∧ Od toy s' 0 l' ∧ Keeps toy s s' 0 ∧
    l'.map (·.1) = l.map (·.1) ++ newKeys toy (l.map (·.1)) (ms.map (·.1)) ∧ ∀ k, valueIn toy l' k = (valueIn toy ms.reverse k).or (valueIn toy l k)

/-- The pairs backwards; the first value of a key stays; the updated keys go to the end. -/
def backP : Ob Nat → Ob Nat
  | .lst a => .lst (.ofList a.toList.reverse)
  | a => a
def updBackP (fuel : Nat) (a : Ob Nat) : M Nat (Ob Nat) := updateP (world toy) fuel (.od 0) [backP a] none
def each (f : Ob Nat → Ob Nat → M Nat Unit) : List (Ob Nat) → M Nat (Ob Nat)
  | .cons k (.cons v .nil) :: l => do
    f k v
    each f l
  | _ => return .none
def updWith (f : Nat → Ob Nat → Ob Nat → M Nat Unit) (fuel : Nat) : Ob Nat → M Nat (Ob Nat)
  | .lst a => each (f fuel) a.toList
  | _ => raise .fuel

/-- The keys after an update of `heap` with `[(3, V), (A', X), (4, V)]`, and the value of `A`. -/
theorem update_wrong : Updates (fun fuel a => updateP (world toy) fuel (.od 0) [a] none) ∧ ¬Updates updBackP ∧ ¬Updates (updWith setKeepsP) ∧
    ¬Updates (updWith setMovesP) := by
  have F := toy_fine
  have key (up : Nat → Ob Nat → M Nat (Ob Nat)) (h : Updates up) :
      after (up 9 (.lst (.ofList (pairs [(.atom 3, V), (A', X), (.atom 4, V)])))) 0 heap = some (.none, pairs [(A, X), (B, X), (.atom 3, V), (.atom 4, V)]) := by
    obtain ⟨s', l', h1, h2, _, h3, h4⟩ := h heap _ [(.atom 3, V), (A', X), (.atom 4, V)] 9 heap_od (by decide +kernel)
    have h3 : l'.map (·.1) = [A, B, .atom 3, .atom 4] := h3
    have h5 := h4 A; have h6 := h4 B; have h7 := h4 (.atom 3); have h8 := h4 (.atom 4)
    match l', h3 with
    | [(_, v1), (_, v2), (_, v3), (_, v4)], h3 =>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h3
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h3
      have e1 : some v1 = some X := h5
      have e2 : some v2 = some X := h6
      have e3 : some v3 = some V := h7
      have e4 : some v4 = some V := h8
      cases e1; cases e2; cases e3; cases e4
      exact after_ok h1 h2 (by decide +kernel)
  refine ⟨fun s l ms fuel D hn => updateOrder_proven Nat toy s 0 l ms _ fuel F D hn (.inl rfl), ?_, ?_, ?_⟩ <;> intro h <;> exact absurd (key _ h) (by decide +kernel)

/-- `EqOrder` on `heap3`, for any function: with the od in the other order it is not equal, with the dict it is. -/
def Compares (cmp : Ob Nat → Ob Nat → CmpOp → M Nat (Ob Nat)) : Prop :=
  ∀ s i j l m, Od toy s i l → l.length < 9 → l.Perm m →
    (Od toy s j m → cmp (.od i) (.od j) .eq s = (.ok (.bool (decide (l = m))), s)) ∧ (Dct toy s j m → cmp (.od i) (.od j) .eq s = (.ok (.bool true), s))

/-- Equality as dicts, whatever the operands; equality of the items in order, whatever the operands; identity. -/
def eqDictP (a b : Ob Nat) (_ : CmpOp) : M Nat (Ob Nat) := (world toy).dictCompare a b false
def eqListP (a b : Ob Nat) (_ : CmpOp) : M Nat (Ob Nat) := fun s =>
  (.ok (.bool (decide (live (s.obj (addrOf a)).d.ents = live (s.obj (addrOf b)).d.ents))), s)
def eqIsP (a b : Ob Nat) (_ : CmpOp) : M Nat (Ob Nat) := pure (.bool (decide (a = b)))

theorem eq_wrong : Compares (fun a b op => richcompareP (world toy) 9 a b op) ∧ ¬Compares eqDictP ∧ ¬Compares eqListP ∧ ¬Compares eqIsP := by
  obtain ⟨D0, D1, D2⟩ := heap3_ok
  have hp : [(A, V), (B, X)].Perm [(B, X), (A, V)] := List.Perm.swap _ _ _
  refine ⟨fun s i j l m D hn hp => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := eqOrder_proven Nat toy s i j l m 9 toy_fine D hn
    exact ⟨fun D' => (this.1 D').2.2 hp, fun D' => (this.2 D').2.2 hp⟩
  · exact absurd (congrArg Prod.fst ((h heap3 0 1 _ _ D0 (by decide +kernel) hp).1 D1)) (by decide +kernel)
  · exact absurd (congrArg Prod.fst ((h heap3 0 2 _ _ D0 (by decide +kernel) hp).2 D2)) (by decide +kernel)
  · exact absurd (congrArg Prod.fst ((h heap3 0 2 _ _ D0 (by decide +kernel) hp).2 D2)) (by decide +kernel)

/-- `reversed` and `iter`, for any two functions. -/
def Reverses (it rv : Ob Nat → M Nat (NewIter (Ob Nat))) : Prop :=
  ∀ s l, Od toy s 0 l → l.length < 9 → (listed toy 9 (some <$> it (.od 0)) s).1 = .ok (l.map (·.1)) ∧
    (listed toy 9 (some <$> rv (.od 0)) s).1 = .ok (l.map (·.1)).reverse

theorem reversed_wrong : Reverses (odictIterP (world0 toy)) (odictReversedP (world0 toy)) ∧ ¬Reverses (odictIterP (world0 toy)) (odictIterP (world0 toy)) ∧
    ¬Reverses (odictReversedP (world0 toy)) (odictIterP (world0 toy)) ∧
    ¬Reverses (fun o => iterNewP (world0 toy) o ⟨true, true, false⟩) (fun o => iterNewP (world0 toy) o ⟨true, true, true⟩) := by
  refine ⟨fun s l D hn => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨⟨_, h1, _⟩, ⟨_, h2, _⟩, _⟩ := reversedOrder_proven Nat toy s 0 l 9 toy_fine D hn
    exact ⟨congrArg Prod.fst h1, congrArg Prod.fst h2⟩
  · exact absurd (h heap _ heap_od (by decide +kernel)).2 (by decide +kernel)
  · exact absurd (h heap _ heap_od (by decide +kernel)).1 (by decide +kernel)
  · exact absurd (h heap _ heap_od (by decide +kernel)).1 (by decide +kernel)

/-- `CopyOrder`, for any function. -/
def Copies (cp : Nat → Ob Nat → M Nat (Ob Nat)) : Prop :=
  ∀ s l fuel, Od toy s 0 l → l.length < fuel → ∃ s', cp fuel (.od 0) s = (.ok (.od s.objs), s') ∧ Od toy s' s.objs l ∧ Od toy s' 0 l

/-- The od itself; an empty one; one that is filled from the end. -/
def copyBackP (fuel : Nat) (o : Ob Nat) : M Nat (Ob Nat) := do
  let l ← listed toy fuel (itemsReversedP (world0 toy) (some o))
  let n ← newOdP (world toy)
  addPairsP (world toy) fuel n (.lst (.ofList l))
  return n

theorem copy_wrong : Copies (copyP (world toy)) ∧ ¬Copies (fun _ o => pure o) ∧ ¬Copies (fun _ _ => newOdP (world toy)) ∧ ¬Copies copyBackP := by
  refine ⟨fun s l fuel D hn => ?_, ?_, ?_, ?_⟩
  · obtain ⟨s', h1, h2, h3, _⟩ := copyOrder_proven Nat toy s 0 l fuel toy_fine D hn
    exact ⟨s', h1, h2, h3⟩
  all_goals
    intro h
    obtain ⟨s', h1, h2, _⟩ := h heap _ 9 heap_od (by decide +kernel)
    exact absurd (after_ok h1 h2 (by decide +kernel)) (by decide +kernel)

/-- `ReduceOrder`, for any function. -/
def Reduces (rd : Ob Nat → M Nat (Ob Nat)) : Prop :=
  ∀ s l fuel, Od toy s 0 l → l.length < fuel → ∃ s1 it s' n, rd (.od 0) s = (.ok (.ofList [.cls true, .nil, .none, .none, it]), s1) ∧
    rebuild toy fuel (.ofList [.cls true, .nil, .none, .none, it]) s1 = (.ok (.od n), s') ∧ s.objs ≤ n ∧ Od toy s' n l

/-- With the items backwards, with the keys instead of the items, and with the class `dict`. -/
def reduceWith (cls : Ob Nat) (kind : Kind) (o : Ob Nat) : M Nat (Ob Nat) := do
  let x ← iterNewP (world0 toy) o kind
  let it ← ofNew x
  return .ofList [cls, .nil, .none, .none, it]

theorem reduce_wrong : Reduces (reduceP (world toy)) ∧ ¬Reduces (reduceWith (.cls true) ⟨true, true, true⟩) ∧
    ¬Reduces (reduceWith (.cls true) ⟨true, false, false⟩) ∧ ¬Reduces (reduceWith (.cls false) ⟨true, true, false⟩) := by
  have key (rd) (h : Reduces rd) : after (do let t ← rd (.od 0); rebuild toy 9 t) 1 heap = some (.od 1, pairs [(A, V), (B, X)]) ∨
      ∃ n, n ≠ 1 ∧ ((do let t ← rd (.od 0); rebuild toy 9 t) heap).1 = .ok (.od n) := by
    obtain ⟨s1, it, s', n, h1, h2, _, h3⟩ := h heap _ 9 heap_od (by decide +kernel)
    have : (do let t ← rd (.od 0); rebuild toy 9 t) heap = (.ok (.od n), s') := by simp only [bind_run, h1, h2]
    by_cases hn : n = 1
    · subst hn; exact .inl (after_ok this h3 (by decide +kernel))
    · exact .inr ⟨n, hn, by rw [this]⟩
  refine ⟨fun s l fuel D hn => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨s1, it, s', n, h1, h2, h3, h4, _⟩ := reduceOrder_proven Nat toy s 0 l fuel toy_fine D hn
    exact ⟨s1, it, s', n, h1, h2, h3, h4⟩
  · rcases key _ h with h | ⟨n, hn, h⟩
    · exact absurd h (by decide +kernel)
    · have e2 : (match ((do let t ← reduceWith (.cls true) ⟨true, true, true⟩ (.od 0); rebuild toy 9 t) heap).1 with | .ok (.od n) => n | _ => 1) = 1 := by decide +kernel
      rw [h] at e2; exact hn e2
  · obtain ⟨s1, it, s', n, h1, h2, _⟩ := h heap _ 9 heap_od (by decide +kernel)
    have : ((do let t ← reduceWith (.cls true) ⟨true, false, false⟩ (.od 0); rebuild toy 9 t) heap).1 = .ok (.od n) := by simp only [bind_run, h1, h2]
    have e : (match ((do let t ← reduceWith (.cls true) ⟨true, false, false⟩ (.od 0); rebuild toy 9 t) heap).1 with | .ok _ => true | .error _ => false) = false := by decide +kernel
    rw [this] at e; cases e
  · obtain ⟨s1, it, s', n, h1, _⟩ := h heap _ 9 heap_od (by decide +kernel)
    have : (match (reduceWith (.cls false) ⟨true, true, false⟩ (.od 0) heap).1 with | .ok (.cons (.cls b) _) => b | _ => true) = false := by decide +kernel
    rw [h1] at this; cases this

end PyLean.DictSet.OdObj.Order
