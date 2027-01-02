import PyLean.CoreLibs.Ucg.Proofs

/-! Wrong functions that the laws for the grapheme clusters refute. -/

namespace PyLean.CoreLibs.Ucg
open PyLean.CoreLibs.Ucd (Tables Rec getrecord)
set_option maxRecDepth 40000

/-- Characters by their number: below 20 the break property is the number, 20 is pictographic, 21 a consonant, 22 a linker, 23 an extend of the conjuncts. -/
def T0 : Tables where
  index1 k := k
  index2 k := k
  records c := if c = 20 then ⟨0, 0, 0, 0, 0, 0, 0, 1⟩ else if c = 21 then ⟨0, 0, 0, 0, 0, 0, 2, 0⟩ else if c = 22 then ⟨0, 0, 0, 0, 0, 5, 1, 0⟩ else if c = 23 then ⟨0, 0, 0, 0, 0, 5, 3, 0⟩ else ⟨0, 0, 0, 0, 0, c, 0, 0⟩
  categoryNames _ := ""
  bidirectionalNames _ := ""
  widthNames _ := ""
  graphemeNames _ := ""
  incbNames _ := ""
  blocks := []
  blockNames _ := ""
  decompIndex1 _ := 0
  decompIndex2 _ := 0
  decompData _ := 0
  decompPrefix _ := ""
  toDecimal _ := 0
  toDigit _ := 0
  toNumeric _ := 0
  xidStart _ := 0
  xidContinue _ := 0
def i0 : Iter := init [0, 5, 0, 6, 6, 6] 0 6
abbrev F0 : Fns := fns
/-- The first step is the one of the model. -/
theorem first {F : Fns} (q : Law F) (h : F.pictAfter [] = 0 ∧ F.incbAfter [] = 0 ∧ F.riAfter [] = false) : ∃ it', F.next T0 i0 = (some 2, it') ∧ it'.start = 2 ∧ it'.pos = 3 ∧ it'.str = i0.str := by
  obtain ⟨n, it', e, a, b, no, yes, s, _, s1, s2, _⟩ := q.next T0 0 i0 (by decide) (by decide) (by decide) (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩
  have b2 : Boundary T0 i0.str 0 2 := by decide +kernel
  have n1 : ¬ Boundary T0 i0.str 0 1 := by decide +kernel
  have x : n = 2 := by
    rcases Nat.lt_trichotomy n 2 with h | h | h
    · have : n = 1 := by have : i0.start = 0 := rfl; omega
      subst this; exact absurd (yes (by decide)) n1
    · exact h
    · exact absurd b2 (no 2 (by decide) h)
  subst x
  exact ⟨it', e, s1, by rw [s2]; rfl, s⟩
theorem updatePict_wrong1 : ¬ Law { F0 with updatePict := fun s g p => if p then 1 else Ucg.updatePict s g p } := fun q => absurd ((q.pict 2 0).1) (by decide +kernel)
theorem updatePict_wrong2 : ¬ Law { F0 with updatePict := fun s g p => if p then Ucg.updatePict s g p else if g = 13 ∧ (s = 1 ∨ s = 3) then 2 else 0 } := fun q => absurd ((q.pict 1 5).2) (by decide +kernel)
theorem updatePict_wrong3 : ¬ Law { F0 with updatePict := fun s g p => if !p && g == 13 && s != 0 then 2 else Ucg.updatePict s g p } := fun q => absurd ((q.pict 2 13).2) (by decide +kernel)
theorem updatePict_wrong4 : ¬ Law { F0 with updatePict := fun s g p => if !p && s == 3 then 0 else Ucg.updatePict s g p } := fun q => absurd ((q.pict 3 13).2) (by decide +kernel)
theorem updateIncb_wrong1 : ¬ Law { F0 with updateIncb := fun s i => if i = 2 then 1 else Ucg.updateIncb s i } := fun q => absurd ((q.incb 2).1) (by decide +kernel)
theorem updateIncb_wrong2 : ¬ Law { F0 with updateIncb := fun s i => if i = 3 ∧ s ≠ 0 then 1 else Ucg.updateIncb s i } := fun q => absurd ((q.incb 2).2.2.1) (by decide +kernel)
theorem updateIncb_wrong3 : ¬ Law { F0 with updateIncb := fun s i => if i = 1 then 2 else Ucg.updateIncb s i } := fun q => absurd ((q.incb 0).2.1) (by decide +kernel)
theorem updateIncb_wrong4 : ¬ Law { F0 with updateIncb := fun s i => if i = 0 then s else Ucg.updateIncb s i } := fun q => absurd ((q.incb 1).2.2.2 0 (.inl rfl)) (by decide +kernel)
theorem updateRi_wrong1 : ¬ Law { F0 with updateRi := fun b g => if g = 6 then !b else b } := fun q => absurd (q.ri true 0) (by decide +kernel)
theorem updateRi_wrong2 : ¬ Law { F0 with updateRi := fun b g => g == 6 } := fun q => absurd (q.ri true 6) (by decide +kernel)
theorem updateRi_wrong3 : ¬ Law { F0 with updateRi := fun b g => b && g == 6 } := fun q => absurd (q.ri false 6) (by decide +kernel)
theorem graphemeBreak_wrong1 : ¬ Law { F0 with graphemeBreak := fun p c ep ri incb => p == 2 || Ucg.graphemeBreak p c ep ri incb } := fun q => absurd (q.graphemeBreak 2 3 0 false 0) (by decide +kernel)
theorem graphemeBreak_wrong2 : ¬ Law { F0 with graphemeBreak := fun p c ep ri incb => !(c == 5) && Ucg.graphemeBreak p c ep ri incb } := fun q => absurd (q.graphemeBreak 2 5 0 false 0) (by decide +kernel)
theorem graphemeBreak_wrong3 : ¬ Law { F0 with graphemeBreak := fun p c ep ri incb => !(p == 6 && c == 6) && Ucg.graphemeBreak p c ep ri incb } := fun q => absurd (q.graphemeBreak 6 6 0 true 0) (by decide +kernel)
theorem graphemeBreak_wrong4 : ¬ Law { F0 with graphemeBreak := fun p c ep ri incb => Ucg.graphemeBreak p c ep (!ri) incb } := fun q => absurd (q.graphemeBreak 6 6 0 true 0) (by decide +kernel)
theorem graphemeBreak_wrong5 : ¬ Law { F0 with graphemeBreak := fun p c ep ri incb => !(p == 11 && c == 11) && Ucg.graphemeBreak p c ep ri incb } := fun q => absurd (q.graphemeBreak 11 11 0 false 0) (by decide +kernel)
theorem graphemeBreak_wrong6 : ¬ Law { F0 with graphemeBreak := fun p c ep ri incb => Ucg.graphemeBreak p c 0 ri incb } := fun q => absurd (q.graphemeBreak 0 0 3 false 0) (by decide +kernel)
theorem graphemeBreak_wrong7 : ¬ Law { F0 with graphemeBreak := fun p c ep ri incb => Ucg.graphemeBreak p c ep ri 0 } := fun q => absurd (q.graphemeBreak 0 0 0 false 3) (by decide +kernel)
theorem graphemeBreak_wrong8 : ¬ Law { F0 with graphemeBreak := fun p c ep ri incb => !(c == 1) && Ucg.graphemeBreak p c ep ri incb } := fun q => absurd (q.graphemeBreak 0 1 0 false 0) (by decide +kernel)
theorem init_wrong1 : ¬ Law { F0 with init := fun s a b => { Ucg.init s a b with pos := 0 } } := fun q => absurd (q.init [7] 1 2) (by decide +kernel)
theorem init_wrong2 : ¬ Law { F0 with init := fun s a b => { Ucg.init s a b with ri := true } } := fun q => absurd (q.init [7] 1 2) (by decide +kernel)
theorem init_wrong3 : ¬ Law { F0 with init := fun s a b => { Ucg.init s a b with stop := s.length } } := fun q => absurd (q.init [7] 1 2) (by decide +kernel)
theorem next_wrong1 : ¬ Law { F0 with next := fun T it => let r := nextLoop T (it.stop - it.pos + 1) it; (some r.1, r.2) } := fun q => absurd (q.nextOver T0 (Ucg.init [] 0 0) (by decide)) (by decide +kernel)
theorem next_wrong2 : ¬ Law { F0 with next := fun T it => let r := nextBreak T it; (r.1.map fun _ => it.start + 1, r.2) } := fun q => by
  obtain ⟨it, e, s, p, _⟩ := first q ⟨rfl, rfl, rfl⟩
  have k : _ = some 2 := (congrArg (·.1) e)
  exact absurd k (by decide +kernel)
theorem next_wrong3 : ¬ Law { F0 with next := fun T it => let r := nextBreak T it; (r.1, { r.2 with pos := r.2.start }) } := fun q => by
  obtain ⟨it, e, s, p, _⟩ := first q ⟨rfl, rfl, rfl⟩
  have k : _ = 3 := (congrArg (·.2.pos) e).trans p
  exact absurd k (by decide +kernel)
theorem next_wrong4 : ¬ Law { F0 with next := fun T it => let r := nextBreak T it; (r.1, { r.2 with start := it.start }) } := fun q => by
  obtain ⟨it, e, s, p, _⟩ := first q ⟨rfl, rfl, rfl⟩
  have k : _ = 2 := (congrArg (·.2.start) e).trans s
  exact absurd k (by decide +kernel)
theorem iternext_wrong1 : ¬ Law { F0 with iternext := fun T m it => let r := Ucg.iternext T m it; (match r.1 with | .new s => .new { s with start := r.2.start } | x => x, r.2) } := fun q => absurd (q.iternext T0 true i0) (by decide +kernel)
theorem iternext_wrong2 : ¬ Law { F0 with iternext := fun T m it => let r := Ucg.iternext T m it; (match r.1 with | .noMemory => .over | x => x, r.2) } := fun q => absurd (q.iternext T0 false i0) (by decide +kernel)
theorem iternext_wrong3 : ¬ Law { F0 with iternext := fun T m it => let r := Ucg.iternext T m it; (r.1, if m then r.2 else it) } := fun q => absurd (q.iternext T0 false i0) (by decide +kernel)
theorem iternext_wrong4 : ¬ Law { F0 with iternext := fun T m it => let r := Ucg.iternext T m it; (match r.1 with | .new s => .new { s with str := segmentStr s } | x => x, r.2) } := fun q => absurd (q.iternext T0 true i0) (by decide +kernel)
theorem iter_wrong1 : ¬ Law { F0 with iter := fun m s a b => iterGraphemes m s (max 0 a) b } := fun q => absurd (q.iter [1, 2, 3] (-1) 3) (by decide +kernel)
theorem iter_wrong2 : ¬ Law { F0 with iter := fun m s a b => if m then .new (Ucg.init s (low s.length a).toNat (low s.length b).toNat) else .noMemory } := fun q => absurd (q.iter [1, 2, 3] 0 9) (by decide +kernel)
theorem iter_wrong3 : ¬ Law { F0 with iter := fun m s a b => if m then .new (Ucg.init s (min (s.length : Int) (low s.length a)).toNat (min (s.length : Int) (low s.length b)).toNat) else .noMemory } := fun q => absurd (q.iter [1, 2, 3] 5 9) (by decide +kernel)
theorem iter_wrong4 : ¬ Law { F0 with iter := fun m s a b => iterGraphemes true s a b } := fun q => absurd (q.noIter [] 0 0) (by decide +kernel)
theorem str_wrong1 : ¬ Law { F0 with str := fun s => s.str } := fun q => absurd (q.str [1, 2, 3] 1 2 [1] [2] [3] rfl rfl rfl) (by decide +kernel)
theorem str_wrong2 : ¬ Law { F0 with str := fun s => (s.str.drop s.start).take s.stop } := fun q => absurd (q.str [1, 2, 3] 1 2 [1] [2] [3] rfl rfl rfl) (by decide +kernel)
theorem str_wrong3 : ¬ Law { F0 with str := fun s => s.str.drop s.start } := fun q => absurd (q.str [1, 2, 3] 1 2 [1] [2] [3] rfl rfl rfl) (by decide +kernel)
theorem repr_wrong1 : ¬ Law { F0 with repr := fun s => s!"<Segment {s.start}:{s.stop - s.start}>" } := fun q => absurd (q.repr ⟨[1, 2, 3], 1, 2⟩) (by decide +kernel)
theorem repr_wrong2 : ¬ Law { F0 with repr := fun s => s!"<Segment {s.start}, {s.stop}>" } := fun q => absurd (q.repr ⟨[1, 2, 3], 1, 2⟩) (by decide +kernel)
theorem repr_wrong3 : ¬ Law { F0 with repr := fun s => s!"<unicodedata.Segment {s.start}:{s.stop}>" } := fun q => absurd (q.repr ⟨[1, 2, 3], 1, 2⟩) (by decide +kernel)

end PyLean.CoreLibs.Ucg
