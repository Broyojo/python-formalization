import PyLean.TextLibs.DifflibWrong
import PyLean.TextLibs.DifflibRatio

/-!
Wrong functions that the statements about the matches, the opcodes and the ratios of Lib/difflib.py reject.
-/

namespace PyLean.TextLibs.Difflib.Wrong

open PyLean PyLean.TextLibs.Difflib PyLean.Binary64

/-- A new matcher on `a` and `b`, with the table and the junk written out. -/
def mat (a b : List Nat) (b2j : DictO Nat (List Nat)) (bjunk : SetO Nat) : SMO Nat :=
  { a, b, isjunk := none, autojunk := true, b2j, bjunk, bpopular := [], blocks := none, opcodes := none, fullb := none }

/-! ### `find_longest_match` -/

/-- `find_longest_match` with other extensions after the best run, and another meaning of `ahi=None`. -/
def findW (ext : ∀ {α : Type}, Ops α → SMO α → Nat → Nat → Nat → Nat → Best → Py Best) (noneIs : Nat → Nat) {α : Type} (o : Ops α)
    (s : SMO α) (alo : Option Nat) (ahi : Option (Option Nat)) (blo : Option Nat) (bhi : Option (Option Nat)) : Py Best :=
  let ahi := (ahi.getD none).getD (noneIs s.a.length)
  let bhi := (bhi.getD none).getD s.b.length
  match outerO o s (blo.getD 0) bhi ahi (ahi - alo.getD 0) (alo.getD 0) [] (alo.getD 0, blo.getD 0, 0) with
  | .error e => .error e
  | .ok b => ext o s (alo.getD 0) ahi (blo.getD 0) bhi b

/-- The two loops over elements that are junk, or over those that are not. -/
def both {α : Type} (o : Ops α) (s : SMO α) (junk : Bool) (alo ahi blo bhi : Nat) (b : Best) : Py Best :=
  match extendLeftO o s junk alo blo (ahi + bhi + 1) b with
  | .error e => .error e
  | .ok b => extendRightO o s junk ahi bhi (ahi + bhi + 1) b

/-- 1 is plain, 2 is junk, 5 is popular. -/
def m521 : SMO Nat := mat [5, 2, 1] [5, 2, 1] [(1, 1, [2])] [(2, 2)]
def m51 : SMO Nat := mat [5, 1] [5, 1] [(1, 1, [1])] []

theorem wrongFind :
    -- no extension at all, so popular elements never count; none over junk; junk first; `ahi=None` as 0
    ¬FindIs (findW (fun _ _ _ _ _ _ b => .ok b) id) ∧
    ¬FindIs (findW (fun o s => both o s false) id) ∧
    ¬FindIs (findW (fun o s alo ahi blo bhi b => match both o s true alo ahi blo bhi b with
      | .error e => .error e
      | .ok b => both o s false alo ahi blo bhi b) id) ∧
    ¬FindIs (findW (fun o s alo ahi blo bhi b => match both o s false alo ahi blo bhi b with
      | .error e => .error e
      | .ok b => both o s true alo ahi blo bhi b) fun _ => 0) := by
  have i1 : Incr m521 := by unfold Incr; decide
  have i2 : Incr m51 := by unfold Incr; decide
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · differ (fun r => r.toOption), find_unique h nat m51 i2 none none none none
  · differ (fun r => r.toOption), find_unique h nat m521 i1 none none none none
  · differ (fun r => r.toOption), find_unique h nat m521 i1 none none none none
  · differ (fun r => r.toOption), find_unique h nat m521 i1 none none none none

/-! ### `get_matching_blocks` -/

/-- Two matches, `1` and `3`. -/
def m123 : SMO Nat := mat [1, 2, 3] [1, 4, 3] [(1, 1, [0]), (4, 4, [1]), (3, 3, [2])] []
def m9 : SMO Nat := mat [9] [1] [(1, 1, [0])] []

theorem wrongBlocks :
    -- only the last triple; only the first longest match; the cache not used; nothing cached; an exception that leaves a cache
    ¬BlocksIs (fun _ s => ({ s with blocks := some [(s.a.length, s.b.length, 0)] }, .ok [(s.a.length, s.b.length, 0)])) ∧
    ¬BlocksIs (fun o s => match findLongestO o s 0 s.a.length 0 s.b.length with
      | .error e => (s, .error e)
      | .ok x => ({ s with blocks := some [x, (s.a.length, s.b.length, 0)] }, .ok [x, (s.a.length, s.b.length, 0)])) ∧
    ¬BlocksIs (fun o s => blocksM o { s with blocks := none }) ∧
    ¬BlocksIs (fun o s => (s, (blocksM o s).2)) ∧
    ¬BlocksIs (fun o s => match blocksM o s with
      | (s, .error e) => ({ s with blocks := some [] }, .error e)
      | r => r) := by
  have i1 : Incr m123 := by unfold Incr; decide
  have i2 : Incr m9 := by unfold Incr; decide
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · differ (fun r => r.2.toOption), blocks_unique h nat m123 i1
  · differ (fun r => r.2.toOption), blocks_unique h nat m123 i1
  · differ (fun r => r.2.toOption), blocks_unique h nat { m123 with blocks := some [] } i1
  · differ (fun r => r.1.blocks), blocks_unique h nat m123 i1
  · differ (fun r => r.1.blocks), blocks_unique h nat m9 i2

/-! ### `get_opcodes` -/

theorem wrongOpcodes :
    -- one replace of everything; the cache not used; an exception that leaves no list in the cache; no equal opcodes
    ¬OpcodesIs (fun _ s => ({ s with opcodes := some [(.replace, 0, s.a.length, 0, s.b.length)] },
      .ok [(.replace, 0, s.a.length, 0, s.b.length)])) ∧
    ¬OpcodesIs (fun o s => getOpcodesO o { s with opcodes := none }) ∧
    ¬OpcodesIs (fun o s => match getOpcodesO o s with
      | (s, .error e) => ({ s with opcodes := none }, .error e)
      | r => r) ∧
    ¬OpcodesIs (fun o s => match getOpcodesO o s with
      | (s, .error e) => (s, .error e)
      | (s, .ok l) => (s, .ok (l.filter (·.1 != .equal)))) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · differ (fun r => r.2.toOption), opcodes_unique h nat m123
  · differ (fun r => r.2.toOption), opcodes_unique h nat { m123 with opcodes := some [] }
  · differ (fun r => r.1.opcodes), opcodes_unique h nat m9
  · differ (fun r => r.2.toOption), opcodes_unique h nat m123

/-! ### `get_grouped_opcodes` -/

/-- A matcher with these opcodes in its cache. -/
def ops (l : List Op) : SMO Nat := { m123 with opcodes := some l }

/-- 9 equal lines, a change, 9 equal lines. -/
def around1 : List Op := [(.equal, 0, 9, 0, 9), (.replace, 9, 10, 9, 10), (.equal, 10, 19, 10, 19)]

theorem wrongGrouped :
    -- no context; a default of 2; the cache left as it was; a lone equal group yielded; an exception that is not seen
    ¬GroupedIs GenG.fresh (fun o n s g => match groupedNext o n s g with
      | (s, .ok (some l), g) => (s, .ok (some (l.filter (·.1 != .equal))), g)
      | r => r) ∧
    ¬GroupedIs GenG.fresh (fun o n s g => groupedNext o (some (n.getD 2)) s g) ∧
    ¬GroupedIs GenG.fresh (fun o n s g => match groupedNext o n s g with
      | (s', r, g) => ({ s' with opcodes := s.opcodes }, r, g)) ∧
    ¬GroupedIs GenG.fresh (fun o n s g => match groupedNext o n s g with
      | (s, .ok none, .done) => (s, .ok (some (s.opcodes.getD [])), .done)
      | r => r) ∧
    ¬GroupedIs GenG.fresh (fun o n s g => match groupedNext o n s g with
      | (s, .error _, _) => (s, .ok none, .done)
      | r => r) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · differ (fun r => (r.2.toOption.getD none).getD []), grouped_unique h nat (ops around1) none 0
  · differ (fun r => (r.2.toOption.getD none).getD []), grouped_unique h nat (ops around1) none 0
  · differ (fun r => r.1.opcodes), grouped_unique h nat (ops around1) none 0
  · differ (fun r => (r.2.toOption.getD none).getD []), grouped_unique h nat (ops [(.equal, 0, 2, 0, 2)]) none 0
  · differ (fun r => r.2.toOption.isSome), grouped_unique h nat m9 none 0

/-! ### The ratios -/

theorem wrongRatio :
    -- no match at all; the number of blocks; the largest block; the blocks not cached
    ¬RatioIs (fun o s => ((blocksM o s).1, calcRatioPy 0 (s.a.length + s.b.length : Nat))) ∧
    ¬RatioIs (fun o s => match blocksM o s with
      | (s, .error e) => (s, .error e)
      | (s, .ok l) => (s, calcRatioPy (l.length : Nat) (s.a.length + s.b.length : Nat))) ∧
    ¬RatioIs (fun o s => match blocksM o s with
      | (s, .error e) => (s, .error e)
      | (s, .ok l) => (s, calcRatioPy ((l.map (·.2.2)).foldl max 0 : Nat) (s.a.length + s.b.length : Nat))) ∧
    ¬RatioIs (fun o s => (s, (ratioM o s).2)) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · differ (fun r => r.2.toOption.map (·.bits)), ratio_unique h nat m123
  · differ (fun r => r.2.toOption.map (·.bits)), ratio_unique h nat m123
  · differ (fun r => r.2.toOption.map (·.bits)), ratio_unique h nat m123
  · differ (fun r => r.1.blocks), ratio_unique h nat m123

/-- Numbers other than 9 are lawful. -/
theorem nat_lawful (l : List Nat) (h : 9 ∉ l) : Lawful nat l := by
  have hh : ∀ x ∈ l, nat.hash x = .ok x := fun x hx => ite_eq_right fun h9 => h (by rw [← h9]; exact hx)
  refine ⟨fun x hx => ⟨x, hh x hx⟩, fun x _ y _ => ⟨x == y, rfl⟩, fun x _ => by simp [nat], fun x _ y _ => ?_, ?_, ?_, ?_⟩
  · simp only [nat, Except.ok.injEq]; exact Bool.beq_comm
  · intro x _ y _ z _ h1 h2
    simp only [nat, Except.ok.injEq, beq_iff_eq] at h1 h2 ⊢
    exact h1.trans h2
  · intro x _ y _ h1
    simp only [nat, Except.ok.injEq, beq_iff_eq] at h1
    rw [h1]
  · intro x _ y _ h1
    simp only [nat, beq_iff_eq] at h1
    simp [nat, h1]

/-- On lawful elements one function satisfies `QuickIs`. -/
theorem quick_unique {f : ∀ {α : Type}, Ops α → SMO α → SMO α × Py F64} (h : QuickIs f) {α : Type} (o : Ops α) (s : SMO α) (c : List α)
    (hc : s.fullb = some (counts o c) ∨ s.fullb = none ∧ s.b = c) (L : Lawful o (s.a ++ c)) : f o s = quickM o s :=
  (((h α o s).1 c hc).1 L).trans (((quickBody_proven α o s).1 c hc).1 L).symm

def m11 : SMO Nat := mat [1, 1] [1, 2, 3] [(1, 1, [0]), (2, 2, [1]), (3, 3, [2])] []

theorem wrongQuick :
    -- as many matches as elements; as many as the shorter sequence; counts that are never used up; the cache not used
    ¬QuickIs (fun o s => ((quickM o s).1, calcRatioPy (s.a.length + s.b.length : Nat) (s.a.length + s.b.length : Nat))) ∧
    ¬QuickIs (fun o s => ((quickM o s).1, calcRatioPy (min s.a.length s.b.length : Nat) (s.a.length + s.b.length : Nat))) ∧
    ¬QuickIs (fun o s => ((quickM o s).1, calcRatioPy ((s.a.filter fun x => s.b.any fun y => isT (o.eq y x)).length : Nat)
      (s.a.length + s.b.length : Nat))) ∧
    ¬QuickIs (fun o s => quickM o { s with fullb := none }) ∧
    -- an exception that leaves no counts behind, so that the next call raises again
    ¬QuickIs (fun o s => match quickM o s with
      | (s', .error e) => ({ s' with fullb := s.fullb }, .error e)
      | r => r) := by
  have L : Lawful nat (m11.a ++ m11.b) := nat_lawful _ (by decide)
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · differ (fun r => r.2.toOption.map (·.bits)), quick_unique h nat m11 _ (.inr ⟨rfl, rfl⟩) L
  · differ (fun r => r.2.toOption.map (·.bits)), quick_unique h nat m11 _ (.inr ⟨rfl, rfl⟩) L
  · differ (fun r => r.2.toOption.map (·.bits)), quick_unique h nat m11 _ (.inr ⟨rfl, rfl⟩) L
  · differ (fun r => r.2.toOption.map (·.bits)), quick_unique h nat { m11 with fullb := some (counts nat [4]) } [4] (.inl rfl)
      (nat_lawful _ (by decide))
  · have := ((h Nat nat (mat [1] [2, 9] [] [])).2 [2] 9 [] (.typeError "unhashable") rfl rfl (nat_lawful _ (by decide)) (.inl rfl)).1
    differ (fun r => r.1.fullb), this

/-- `f` is `real_quick_ratio`: `2 * min(la, lb) / (la + lb)` rounded once, `1.0` for two empty sequences, and the matcher as it
was. Two sequences of `2**53` elements together do not fit in memory. -/
def RealQuickIs (f : ∀ {α : Type}, SMO α → SMO α × Py F64) : Prop :=
  ∀ (α : Type) (s : SMO α), s.a.length + s.b.length < 2 ^ 53 →
    f s = (s, .ok (if s.a = [] ∧ s.b = [] then F64.one else
      F64.ofRat (2 * ((min s.a.length s.b.length : Nat) : Rat) / ((s.a.length + s.b.length : Nat) : Rat))))

def RealQuickBody : Prop := RealQuickIs realQuickM
theorem realQuickBody_proven : RealQuickBody := by
  intro α s h
  simp only [realQuickM, ratio_float _ _ (show 2 * min s.a.length s.b.length ≤ s.a.length + s.b.length by omega) h]
  congr 2
  by_cases h0 : s.a.length + s.b.length = 0
  · rw [ite_eq_left h0, ite_eq_left ⟨List.length_eq_zero_iff.mp (by omega), List.length_eq_zero_iff.mp (by omega)⟩]
  · rw [ite_eq_right h0, ite_eq_right fun ⟨h1, h2⟩ => h0 (by simp [h1, h2])]

theorem wrongRealQuick :
    -- 1.0 always; the longer sequence; matches over the longer length; 0.0 for two empty sequences
    ¬RealQuickIs (fun s => (s, .ok F64.one)) ∧
    ¬RealQuickIs (fun s => (s, calcRatioPy (max s.a.length s.b.length : Nat) (s.a.length + s.b.length : Nat))) ∧
    ¬RealQuickIs (fun s => (s, calcRatioPy (min s.a.length s.b.length : Nat) (max s.a.length s.b.length : Nat))) ∧
    ¬RealQuickIs (fun s => (s, if s.a.length + s.b.length = 0 then .ok (F64.zero false) else (realQuickM s).2)) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · differ (fun r => r.2.toOption.map (·.bits)), h Nat m11 (by decide)
  · differ (fun r => r.2.toOption.map (·.bits)), h Nat m11 (by decide)
  · differ (fun r => r.2.toOption.map (·.bits)), h Nat m11 (by decide)
  · differ (fun r => r.2.toOption.map (·.bits)), h Nat (mat [] [] [] []) (by decide)

end PyLean.TextLibs.Difflib.Wrong
