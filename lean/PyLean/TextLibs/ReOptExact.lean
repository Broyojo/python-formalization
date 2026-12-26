import PyLean.TextLibs.ReParts

/-!
The exact result of `_optimize_charset` (`Lib/re/_compiler.py:248-395`), for every charset and every triple of `iscased`,
`fixup` and `fixes`: `optimizeCharset` of `ReCompile.lean`, which goes through the source step by step with a map of 256 or
65536 bytes, gives what `expected` says from the set of the code points that the items mark.
-/

namespace PyLean.TextLibs.Re

open PyLean

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ### What the items mark -/

/-- `fixup(c)`, or `c` without a `fixup`. -/
def lowF : Option CaseFns → Nat → Nat
  | none, c => c
  | some cf, c => cf.tolower c
/-- `iscased(c)`; without a `fixup` it is not asked. -/
def casedF : Option CaseFns → Nat → Bool
  | none, _ => false
  | some cf, c => cf.iscased c
/-- The code points that a character marks: itself, or `fixup(c)` and then the characters that `fixes` has for that. -/
def points : Option CaseFns → Nat → List Nat
  | none, c => [c]
  | some cf, c => cf.tolower c :: (cf.fixes.lookup (cf.tolower c)).getD []

/-- All are below `n`, and the ones before the first that is not. -/
def allBelow (n : Nat) (l : List Nat) : Bool := l.all fun x => decide (x < n)
def below (n : Nat) (l : List Nat) : List Nat := l.takeWhile fun x => decide (x < n)

/-- What the items so far say: how many are `NEGATE`; the items that are kept as they are, for the end of the result; the
marked code points; whether one was found at 256 or above, which makes the map 65536 long; and whether one is cased. -/
structure Marked where
  negs : Nat := 0
  tail : List CItem := []
  marks : List Nat := []
  wide : Bool := false
  cased : Bool := false

/-- A `LITERAL`. Its code points are marked, those from the first above `0xffff` on excepted; if there is one, the literal
`fixup(c)` is kept too. The character that first finds the map too short goes through `fixup` a second time. -/
def seeLit (f : Option CaseFns) (S : Marked) (c : Nat) : Marked :=
  let again := !S.wide && !allBelow 256 (points f c)
  let c2 := if again then lowF f c else c
  { S with
    wide := S.wide || again
    marks := S.marks ++ (if again then below 256 (points f c) else []) ++ below 65536 (points f c2)
    tail := S.tail ++ (if allBelow 65536 (points f c2) then [] else [.lit (lowF f c2)])
    cased := S.cased || casedF f (lowF f c2) }

/-- A range that is kept as it is, and whether a range counts as cased: when all of it is marked, one of its characters is
asked for; when it is kept, only whether there is a `fixup`. -/
def rngItem (f : Option CaseFns) (lo hi : Nat) : CItem := match f with
  | none => .rng lo hi
  | some cf => if cf.fixes = [] then .rng lo hi else .rngUni lo hi
def rngCased (f : Option CaseFns) (lo hi : Nat) (fits : Bool) : Bool := match f with
  | none => false
  | some cf => !fits || (List.range' lo (hi + 1 - lo)).any cf.iscased

/-- A `RANGE`: the same for all its characters in order. If one is above `0xffff`, the whole range is kept, as `RANGE_UNI_IGNORE`
when there are `fixes`, and with a `fixup` it then counts as cased without a look. -/
def seeRng (f : Option CaseFns) (S : Marked) (lo hi : Nat) : Marked :=
  let pts := (List.range' lo (hi + 1 - lo)).flatMap (points f)
  let fits := allBelow 65536 pts
  { S with
    wide := S.wide || !allBelow 256 pts
    marks := S.marks ++ below 65536 pts
    tail := S.tail ++ (if fits then [] else [rngItem f lo hi])
    cased := S.cased || rngCased f lo hi fits }

/-- All items in order. A category whose complement is kept already ends it all: the set is everything, so the result is
`[NEGATE]`, or nothing after a `NEGATE`. -/
def seeAll (f : Option CaseFns) : List CItem → Marked → List CItem ⊕ Marked
  | [], S => .inr S
  | .lit c :: r, S => seeAll f r (seeLit f S c)
  | .rng a b :: r, S => seeAll f r (seeRng f S a b)
  | .neg :: r, S => seeAll f r { S with negs := S.negs + 1 }
  | .cat k :: r, S =>
    if CItem.cat (chNegate k) ∈ S.tail then .inl (if S.negs = 0 then [.neg] else [])
    else seeAll f r { S with tail := S.tail ++ [.cat k] }
  | it :: r, S => seeAll f r { S with tail := S.tail ++ [it] }

/-! ### The compressed form -/

/-- The maximal runs `[a, b)` of the numbers `m` among `i, ..., i + k - 1`, in order. -/
def runsFrom (m : Nat → Bool) : (k i : Nat) → List (Nat × Nat)
  | 0, _ => []
  | k + 1, i =>
    if m i then
      match runsFrom m k (i + 1) with
      | (a, b) :: rs => if a = i + 1 then (i, b) :: rs else (i, i + 1) :: (a, b) :: rs
      | [] => [(i, i + 1)]
    else runsFrom m k (i + 1)

/-- The words of `BIGCHARSET` for 65536 bits: the number of different chunks of 256 bits; for each chunk, one byte each, the
number of the first chunk like it, counted among the different ones; and the different chunks in order, one bit each. -/
def bigWords (bits : List Bool) : List Nat :=
  let chunks := (List.range 256).map (chunkAt bits)
  let ds := chunks.eraseDups
  ds.length :: bytesToCodes (chunks.map ds.idxOf) ++ bitWords ds.flatten

/-- The result of `_optimize_charset`. With at most two runs of marked code points: the `NEGATE`s, a `LITERAL` or `RANGE` for
each run, and the kept items, if something is cased or that is shorter than `charset`, and else `charset` itself. With more
runs: one `CHARSET`, or `BIGCHARSET` for the long map, between the `NEGATE`s and the kept items. -/
def expected (charset : List CItem) (f : Option CaseFns) : List CItem × Bool :=
  match seeAll f charset {} with
  | .inl out => (out, false)
  | .inr S =>
    let size := if S.wide then 65536 else 256
    let marked (i : Nat) : Bool := decide (i ∈ S.marks)
    let runs := runsFrom marked size 0
    let negs := List.replicate S.negs CItem.neg
    if runs.length ≤ 2 then
      let out := negs ++ runs.map runItem ++ S.tail
      if S.cased = true ∨ out.length < charset.length then (out, S.cased) else (charset, S.cased)
    else
      let bits := (List.range size).map marked
      (negs ++ [if S.wide then .big (bigWords bits) else .charset (bitWords bits)] ++ S.tail, S.cased)

abbrev FnOptimize := List CItem → Option CaseFns → List CItem × Bool

/-- `g` is `_optimize_charset`: for every list of items and every `fixup`, `iscased` and `fixes`, exactly the pair `expected`. -/
def OptimizeIs (g : FnOptimize) : Prop := ∀ (charset : List CItem) (f : Option CaseFns), g charset f = expected charset f

/-! ### The loop -/

theorem allBelow_cons (n x : Nat) (l : List Nat) : allBelow n (x :: l) = (decide (x < n) && allBelow n l) := rfl
theorem below_cons (n x : Nat) (l : List Nat) : below n (x :: l) = if x < n then x :: below n l else [] := by
  simp only [below, List.takeWhile_cons, decide_eq_true_eq]

theorem below_all {n : Nat} : ∀ {l : List Nat}, allBelow n l = true → below n l = l
  | [], _ => rfl
  | x :: l, h => by
    simp only [allBelow_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [below_cons, if_pos h.1, below_all h.2]

theorem below_mem_app (n x : Nat) (a b : List Nat) : (x ∈ below n (a ++ b)) ↔ (x ∈ below n a ∨ (allBelow n a = true ∧ x ∈ below n b)) := by
  induction a with
  | nil => simp [below, allBelow]
  | cons y a ih =>
    rw [List.cons_append, below_cons, below_cons, allBelow_cons]
    by_cases h : y < n
    · simp [h, ih, or_assoc]
    · simp [h]

theorem allBelow_app (n : Nat) (a b : List Nat) : allBelow n (a ++ b) = (allBelow n a && allBelow n b) := by
  simp [allBelow, List.all_append]

theorem below_mono {n m x : Nat} (h : n ≤ m) : ∀ {l : List Nat}, x ∈ below n l → x ∈ below m l
  | [], hx => by simp [below] at hx
  | y :: l, hx => by
    rw [below_cons] at hx ⊢
    by_cases h1 : y < n
    · rw [if_pos h1] at hx
      rw [if_pos (by omega)]
      rcases List.mem_cons.1 hx with rfl | hx
      · simp
      · exact List.mem_cons_of_mem _ (below_mono h hx)
    · rw [if_neg h1] at hx
      simp at hx

theorem allBelow_mono {n m : Nat} (h : n ≤ m) {l : List Nat} (hl : allBelow n l = true) : allBelow m l = true := by
  simp only [allBelow, List.all_eq_true, decide_eq_true_eq] at hl ⊢
  exact fun x hx => Nat.lt_of_lt_of_le (hl x hx) h

theorem setAll_spec : ∀ (l : List Nat) (cm : Array Bool), ∃ cm', cmSetAll cm l = (cm', !allBelow cm.size l) ∧ cm'.size = cm.size ∧
    ∀ x, cmAt cm' x = (cmAt cm x || decide (x ∈ below cm.size l))
  | [], cm => ⟨cm, rfl, rfl, fun x => by simp [below]⟩
  | k :: ks, cm => by
    by_cases h : k < cm.size
    · obtain ⟨c, h1, h2, h3⟩ := setAll_spec ks (cm.set! k true)
      rw [size_set] at h1 h2 h3
      refine ⟨c, ?_, h2, fun x => ?_⟩
      · simp only [cmSetAll, cmSet_some h, h1, allBelow_cons, decide_eq_true h, Bool.true_and]
      · rw [h3, cmAt_set _ _ _ h, below_cons, if_pos h]
        rw [Bool.eq_iff_iff]
        simp [or_assoc]
    · refine ⟨cm, ?_, rfl, fun x => ?_⟩
      · simp only [cmSetAll, cmSet_none (Nat.le_of_not_lt h), allBelow_cons, decide_eq_false h, Bool.false_and, Bool.not_false]
      · rw [below_cons, if_neg h]
        simp

theorem litPass_spec (f : Option CaseFns) (st : OSt) (av : Nat) : ∃ cm',
    literalPass f st av = ({ st with cm := cm', cased := st.cased || (allBelow st.cm.size (points f av) && casedF f (lowF f av)) },
      lowF f av, !allBelow st.cm.size (points f av)) ∧
    cm'.size = st.cm.size ∧ ∀ x, cmAt cm' x = (cmAt st.cm x || decide (x ∈ below st.cm.size (points f av))) := by
  obtain ⟨cm', h1, h2, h3⟩ := setAll_spec (points f av) st.cm
  refine ⟨cm', ?_, h2, h3⟩
  cases f with
  | none =>
    simp only [points, cmSetAll] at h1
    simp only [literalPass, points, lowF, casedF, Bool.and_false, Bool.or_false]
    cases h : cmSet st.cm av with
    | none =>
      rw [h] at h1
      simp only [Prod.mk.injEq] at h1
      rw [← h1.1, ← h1.2]
    | some c =>
      rw [h] at h1
      simp only [Prod.mk.injEq] at h1
      rw [← h1.1, ← h1.2]
  | some cf =>
    simp only [points, cmSetAll] at h1
    simp only [literalPass, points, lowF, casedF]
    cases h : cmSet st.cm (cf.tolower av) with
    | none =>
      rw [h] at h1
      simp only [Prod.mk.injEq] at h1
      have e : allBelow st.cm.size (cf.tolower av :: (cf.fixes.lookup (cf.tolower av)).getD []) = false := by
        rw [← Bool.not_eq_true', ← h1.2]
      simp only [e, Bool.false_and, Bool.or_false, Bool.not_false]
      rw [← h1.1]
    | some c =>
      rw [h] at h1
      simp only at h1 ⊢
      rw [h1]
      cases allBelow st.cm.size (cf.tolower av :: (cf.fixes.lookup (cf.tolower av)).getD []) <;> simp

theorem rangeMark_spec (f : Option CaseFns) : ∀ (n i : Nat) (cm : Array Bool), ∃ cm',
    rangeMark f n i cm = (cm', !allBelow cm.size ((List.range' i n).flatMap (points f))) ∧ cm'.size = cm.size ∧
    ∀ x, cmAt cm' x = (cmAt cm x || decide (x ∈ below cm.size ((List.range' i n).flatMap (points f))))
  | 0, i, cm => ⟨cm, rfl, rfl, fun x => by simp [below]⟩
  | n + 1, i, cm => by
    obtain ⟨c1, h1, h2, h3⟩ := setAll_spec (points f i) cm
    obtain ⟨c2, h4, h5, h6⟩ := rangeMark_spec f n (i + 1) c1
    rw [h2] at h4 h5 h6
    have hs : rangeMark f (n + 1) i cm = bif allBelow cm.size (points f i) then rangeMark f n (i + 1) c1 else (c1, true) := by
      cases f with
      | none =>
        simp only [points, cmSetAll] at h1
        simp only [rangeMark, points]
        cases h : cmSet cm i with
        | none =>
          rw [h] at h1
          simp only [Prod.mk.injEq] at h1
          have e : allBelow cm.size [i] = false := by rw [← Bool.not_eq_true', ← h1.2]
          rw [e, ← h1.1]
          rfl
        | some c =>
          rw [h] at h1
          simp only [Prod.mk.injEq] at h1
          have e : allBelow cm.size [i] = true := by rw [← Bool.not_eq_false', ← h1.2]
          rw [e, ← h1.1]
          rfl
      | some cf =>
        simp only [points, cmSetAll] at h1
        simp only [rangeMark, points]
        cases h : cmSet cm (cf.tolower i) with
        | none =>
          rw [h] at h1
          simp only [Prod.mk.injEq] at h1
          have e : allBelow cm.size (cf.tolower i :: (cf.fixes.lookup (cf.tolower i)).getD []) = false := by
            rw [← Bool.not_eq_true', ← h1.2]
          rw [e, ← h1.1]
          rfl
        | some c =>
          rw [h] at h1
          simp only at h1 ⊢
          rw [h1]
          cases allBelow cm.size (cf.tolower i :: (cf.fixes.lookup (cf.tolower i)).getD []) <;> simp
    rw [hs, List.range'_succ, List.flatMap_cons, allBelow_app]
    cases he : allBelow cm.size (points f i) with
    | true =>
      refine ⟨c2, ?_, h5, fun x => ?_⟩
      · rw [cond_true, h4, Bool.true_and]
      · rw [h6, h3, Bool.eq_iff_iff]
        simp only [Bool.or_eq_true, decide_eq_true_eq, below_mem_app, he, true_and, or_assoc]
    | false =>
      refine ⟨c1, by simp, h2, fun x => ?_⟩
      rw [h3, Bool.eq_iff_iff]
      simp only [Bool.or_eq_true, decide_eq_true_eq, below_mem_app, he, Bool.false_eq_true, false_and, or_false]

theorem anyRange_range (p : Nat → Bool) : ∀ n i, anyRange p n i = (List.range' i n).any p
  | 0, _ => rfl
  | n + 1, i => by rw [anyRange, anyRange_range p n, List.range'_succ, List.any_cons]

/-- The state of the model holds what `S` says. -/
structure Holds (st : OSt) (S : Marked) : Prop where
  out : st.out = List.replicate S.negs CItem.neg
  tail : st.tail = S.tail
  cased : st.cased = S.cased
  size : st.cm.size = if S.wide then 65536 else 256
  at_ : ∀ x, cmAt st.cm x = decide (x ∈ S.marks)

theorem lit_holds {wd : OSt → OSt} (hw : WdOk wd) (f : Option CaseFns) (st : OSt) (S : Marked) (h : Holds st S) (av : Nat) :
    Holds (doLiteralW wd f st av) (seeLit f S av) := by
  have finish : ∀ (b : Bool) (av : Nat), (match f with
      | some cf => b || cf.iscased av
      | none => b) = (b || casedF f av) := by intro b av; cases f <;> simp [casedF]
  obtain ⟨c1, h1, h2, h3⟩ := litPass_spec f st av
  unfold doLiteralW
  rw [h1]
  cases hs : S.wide with
  | true =>
    have hsz : st.cm.size = 65536 := by rw [h.size, hs]; rfl
    rw [hsz] at h2 h3
    simp only [hsz]
    have hr : seeLit f S av = { S with marks := S.marks ++ below 65536 (points f av), tail := S.tail ++ (if allBelow 65536 (points f av) then [] else [.lit (lowF f av)]), cased := S.cased || casedF f (lowF f av) } := by
      simp [seeLit, hs]
    rw [hr]
    have hat : ∀ x, cmAt c1 x = decide (x ∈ S.marks ++ below 65536 (points f av)) := by
      intro x; rw [h3, h.at_, Bool.eq_iff_iff]; simp
    cases hb : allBelow 65536 (points f av) with
    | true => exact ⟨h.out, by simp [h.tail], by simp [h.cased], by simp [h2, hs], hat⟩
    | false =>
      have hne : (c1.size == 256) = false := by rw [h2]; rfl
      simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, if_false, hne, finish, Bool.false_and, Bool.or_false]
      exact ⟨h.out, by simp [h.tail], by cases f <;> simp [h.cased, casedF], by simp [h2, hs], hat⟩
  | false =>
    have hsz : st.cm.size = 256 := by rw [h.size, hs]; rfl
    rw [hsz] at h2 h3
    simp only [hsz]
    cases hb : allBelow 256 (points f av) with
    | true =>
      have hr : seeLit f S av = { S with marks := S.marks ++ below 65536 (points f av), tail := S.tail ++ [], cased := S.cased || casedF f (lowF f av) } := by
        simp [seeLit, hs, hb, allBelow_mono (by decide : 256 ≤ 65536) hb]
      rw [hr]
      refine ⟨h.out, by simp [h.tail], by simp [h.cased], by simp [h2, hs], fun x => ?_⟩
      show cmAt c1 x = _
      rw [h3, h.at_, Bool.eq_iff_iff, below_all hb, below_all (allBelow_mono (by decide : 256 ≤ 65536) hb)]
      simp
    | false =>
      have hr : seeLit f S av = { S with wide := true, marks := S.marks ++ below 256 (points f av) ++ below 65536 (points f (lowF f av)), tail := S.tail ++ (if allBelow 65536 (points f (lowF f av)) then [] else [.lit (lowF f (lowF f av))]), cased := S.cased || casedF f (lowF f (lowF f av)) } := by
        simp [seeLit, hs, hb]
      rw [hr]
      have he : (c1.size == 256) = true := by rw [h2]; rfl
      simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, if_false, he, if_true, Bool.false_and, Bool.or_false]
      generalize hst1 : ({ out := st.out, tail := st.tail, cm := c1, cased := st.cased } : OSt) = st1
      have w1 : (wd st1).cm.size = 65536 := hw.size _ (by rw [← hst1]; exact h2)
      obtain ⟨c2, h4, h5, h6⟩ := litPass_spec f (wd st1) (lowF f av)
      rw [h4]
      rw [w1] at h5 h6
      simp only [w1]
      have hat : ∀ x, cmAt c2 x = decide (x ∈ S.marks ++ below 256 (points f av) ++ below 65536 (points f (lowF f av))) := by
        intro x
        rw [h6, hw.at_, ← hst1]
        show (cmAt c1 x || _) = _
        rw [h3, h.at_, Bool.eq_iff_iff]
        simp [or_assoc]
      have o1 : (wd st1).out = List.replicate S.negs CItem.neg := by rw [hw.out, ← hst1]; exact h.out
      have o2 : (wd st1).tail = S.tail := by rw [hw.tail, ← hst1]; exact h.tail
      have o3 : (wd st1).cased = S.cased := by rw [hw.cased, ← hst1]; exact h.cased
      cases hb2 : allBelow 65536 (points f (lowF f av)) with
      | true => exact ⟨o1, by simp [o2], by simp [o3], by simp [h5], hat⟩
      | false =>
        simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, if_false, finish, Bool.false_and, Bool.or_false]
        exact ⟨o1, by simp [o2], by cases f <;> simp [o3, casedF], by simp [h5], hat⟩

/-- The two ends of a pass over a range, and `doRangeW` through them. -/
def rngOk (f : Option CaseFns) (lo hi : Nat) (s : OSt) (cm : Array Bool) : OSt :=
  { s with cm := cm, cased := s.cased || rngCased f lo hi true }
def rngKeep (f : Option CaseFns) (lo hi : Nat) (s : OSt) (cm : Array Bool) : OSt :=
  { s with cm := cm, cased := s.cased || rngCased f lo hi false, tail := s.tail ++ [rngItem f lo hi] }

theorem doRange_eq (wd : OSt → OSt) (f : Option CaseFns) (st : OSt) (lo hi : Nat) (c1 : Array Bool) (e1 : Bool)
    (h1 : rangeMark f (hi + 1 - lo) lo st.cm = (c1, e1)) (c2 : Array Bool) (e2 : Bool)
    (h2 : rangeMark f (hi + 1 - lo) lo (wd { st with cm := c1 }).cm = (c2, e2)) :
    doRangeW wd f st lo hi = if e1 = false then rngOk f lo hi st c1 else if (c1.size == 256) = true then
      (if e2 = false then rngOk f lo hi (wd { st with cm := c1 }) c2 else rngKeep f lo hi (wd { st with cm := c1 }) c2)
      else rngKeep f lo hi st c1 := by
  obtain ⟨o, t, c0, cs⟩ := st
  rcases hw : wd { out := o, tail := t, cm := c1, cased := cs } with ⟨o', t', c', cs'⟩
  simp only [hw] at h2
  simp only at h1
  unfold doRangeW rngOk rngKeep
  by_cases hz : c1.size = 256
  · cases f <;> cases e1 <;> cases e2 <;> cases cs <;> cases cs' <;> simp [h1, h2, hw, hz, rngCased, rngItem, anyRange_range]
  · cases f <;> cases e1 <;> cases cs <;> simp [h1, hz, rngCased, rngItem, anyRange_range]

theorem rng_holds {wd : OSt → OSt} (hw : WdOk wd) (f : Option CaseFns) (st : OSt) (S : Marked) (h : Holds st S) (lo hi : Nat) :
    Holds (doRangeW wd f st lo hi) (seeRng f S lo hi) := by
  obtain ⟨c1, h1, h2, h3⟩ := rangeMark_spec f (hi + 1 - lo) lo st.cm
  have big : 256 ≤ 65536 := by decide
  obtain ⟨c2, h4, h5, h6⟩ := rangeMark_spec f (hi + 1 - lo) lo (wd { st with cm := c1 }).cm
  rw [doRange_eq wd f st lo hi c1 _ h1 c2 _ h4]
  unfold seeRng
  generalize hp : (List.range' lo (hi + 1 - lo)).flatMap (points f) = pts at *
  cases hs : S.wide with
  | true =>
    have hsz : st.cm.size = 65536 := by rw [h.size, hs]; rfl
    rw [hsz] at h2 h3
    have hat : ∀ x, cmAt c1 x = decide (x ∈ S.marks ++ below 65536 pts) := by
      intro x; rw [h3, h.at_, Bool.eq_iff_iff]; simp
    have hne : (c1.size == 256) = false := by rw [h2]; rfl
    simp only [hsz, hne]
    cases hb : allBelow 65536 pts with
    | true => exact ⟨h.out, by simp [rngOk, h.tail], by simp [rngOk, h.cased], by simp [rngOk, h2], hat⟩
    | false => exact ⟨h.out, by simp [rngKeep, h.tail], by simp [rngKeep, h.cased], by simp [rngKeep, h2], hat⟩
  | false =>
    have hsz : st.cm.size = 256 := by rw [h.size, hs]; rfl
    rw [hsz] at h2 h3
    have he : (c1.size == 256) = true := by rw [h2]; rfl
    simp only [hsz, he]
    cases hb : allBelow 256 pts with
    | true =>
      have hb2 := allBelow_mono big hb
      simp only [hb2]
      refine ⟨h.out, by simp [rngOk, h.tail], by simp [rngOk, h.cased], by simp [rngOk, h2], fun x => ?_⟩
      show cmAt c1 x = _
      rw [h3, h.at_, Bool.eq_iff_iff, below_all hb, below_all hb2]
      simp
    | false =>
      have w1 : (wd { st with cm := c1 }).cm.size = 65536 := hw.size _ h2
      rw [w1] at h5 h6
      have hat : ∀ x, cmAt c2 x = decide (x ∈ S.marks ++ below 65536 pts) := by
        intro x
        rw [h6, hw.at_]
        show (cmAt c1 x || _) = _
        rw [h3, h.at_, Bool.eq_iff_iff]
        have := @below_mono 256 65536 x big pts
        simp only [Bool.or_eq_true, decide_eq_true_eq, List.mem_append]
        constructor
        · rintro ((h | h) | h)
          · exact .inl h
          · exact .inr (this h)
          · exact .inr h
        · rintro (h | h)
          · exact .inl (.inl h)
          · exact .inr h
      have o1 : (wd { st with cm := c1 }).out = List.replicate S.negs CItem.neg := by rw [hw.out]; exact h.out
      have o2 : (wd { st with cm := c1 }).tail = S.tail := by rw [hw.tail]; exact h.tail
      have o3 : (wd { st with cm := c1 }).cased = S.cased := by rw [hw.cased]; exact h.cased
      simp only [w1]
      cases hb2 : allBelow 65536 pts with
      | true => exact ⟨o1, by simp [rngOk, o2], by simp [rngOk, o3], by simp [rngOk, h5], hat⟩
      | false => exact ⟨o1, by simp [rngKeep, o2], by simp [rngKeep, o3], by simp [rngKeep, h5], hat⟩

/-- The two loops end alike. -/
def SameEnd : List CItem ⊕ OSt → List CItem ⊕ Marked → Prop
  | .inl a, .inl b => a = b
  | .inr st, .inr S => Holds st S
  | _, _ => False

theorem loop_holds (f : Option CaseFns) : ∀ (r : List CItem) (st : OSt) (S : Marked), Holds st S →
    SameEnd (optLoop f r st) (seeAll f r S)
  | [], st, S, h => h
  | it :: r, st, S, h => by
    have keep : ∀ x : CItem, Holds { st with tail := st.tail ++ [x] } { S with tail := S.tail ++ [x] } := fun x =>
      ⟨h.out, by simp [h.tail], h.cased, h.size, h.at_⟩
    cases it with
    | lit c => exact loop_holds f r _ _ (lit_holds widen_ok f st S h c)
    | rng a b => exact loop_holds f r _ _ (rng_holds widen_ok f st S h a b)
    | neg => exact loop_holds f r _ _ ⟨by simp [h.out, List.replicate_succ'], h.tail, h.cased, h.size, h.at_⟩
    | cat k =>
      have e : (!st.tail.isEmpty ∧ CItem.cat (chNegate k) ∈ st.tail) ↔ CItem.cat (chNegate k) ∈ S.tail := by
        rw [h.tail]
        constructor
        · exact fun h => h.2
        · intro h
          refine ⟨?_, h⟩
          cases hs : S.tail with
          | nil => rw [hs] at h; simp at h
          | cons _ _ => rfl
      simp only [optLoop, seeAll, e]
      by_cases hm : CItem.cat (chNegate k) ∈ S.tail
      · simp only [if_pos hm, SameEnd, h.out]
        cases S.negs with
        | zero => rfl
        | succ n => simp [List.replicate_succ]
      · simp only [if_neg hm]
        exact loop_holds f r _ _ (keep _)
    | rngUni a b => exact loop_holds f r _ _ (keep _)
    | charset d => exact loop_holds f r _ _ (keep _)
    | big d => exact loop_holds f r _ _ (keep _)

/-! ### The runs -/

theorem runsFrom_none (m : Nat → Bool) : ∀ k i, (∀ x, i ≤ x → x < i + k → m x = false) → runsFrom m k i = []
  | 0, _, _ => rfl
  | k + 1, i, h => by
    rw [runsFrom, h i (Nat.le_refl _) (by omega)]
    exact runsFrom_none m k (i + 1) fun x h1 h2 => h x (by omega) (by omega)

theorem runsFrom_skip (m : Nat → Bool) : ∀ d k i, (∀ x, i ≤ x → x < i + d → m x = false) →
    runsFrom m (d + k) i = runsFrom m k (i + d)
  | 0, k, i, _ => by rw [Nat.zero_add]; rfl
  | d + 1, k, i, h => by
    rw [show d + 1 + k = (d + k) + 1 by omega, runsFrom, h i (Nat.le_refl _) (by omega)]
    simp only [Bool.false_eq_true, if_false]
    rw [runsFrom_skip m d k (i + 1) fun x h1 h2 => h x (by omega) (by omega)]
    congr 1
    omega

theorem runsFrom_ge (m : Nat → Bool) : ∀ k i, ∀ r ∈ runsFrom m k i, i ≤ r.1
  | 0, _, r, h => by simp [runsFrom] at h
  | k + 1, i, r, h => by
    have ih := runsFrom_ge m k (i + 1)
    rw [runsFrom] at h
    split at h
    · split at h
      · rename_i a b rs e
        rw [e] at ih
        split at h
        · rcases List.mem_cons.1 h with rfl | h
          · exact Nat.le_refl _
          · have := ih r (List.mem_cons_of_mem _ h); omega
        · rcases List.mem_cons.1 h with rfl | h
          · exact Nat.le_refl _
          · have := ih r h; omega
      · simp at h
        subst h
        exact Nat.le_refl _
    · have := ih r h; omega

/-- A run of `d + 1` from `i` that ends before the last place. -/
theorem runsFrom_run (m : Nat → Bool) : ∀ d k i, (∀ x, i ≤ x → x < i + d + 1 → m x = true) → m (i + d + 1) = false →
    runsFrom m (d + 1 + (k + 1)) i = (i, i + d + 1) :: runsFrom m (k + 1) (i + d + 1)
  | 0, k, i, h, he => by
    rw [show 0 + 1 + (k + 1) = (k + 1) + 1 by omega, runsFrom, h i (Nat.le_refl _) (by omega), if_pos rfl]
    have hf : runsFrom m (k + 1) (i + 0 + 1) = runsFrom m k (i + 1 + 1) := by
      show runsFrom m (k + 1) (i + 1) = _
      rw [runsFrom, show m (i + 1) = false from he]
      rfl
    rw [hf]
    cases hr : runsFrom m k (i + 1 + 1) with
    | nil => rfl
    | cons r rs =>
      obtain ⟨a, b⟩ := r
      have := runsFrom_ge m k (i + 1 + 1) (a, b) (by rw [hr]; simp)
      simp only at this
      simp only [show ¬ a = i + 1 by omega, if_false]
  | d + 1, k, i, h, he => by
    have ih := runsFrom_run m d k (i + 1) (fun x h1 h2 => h x (by omega) (by omega)) (by rw [← he]; congr 1; omega)
    rw [show d + 1 + 1 + (k + 1) = (d + 1 + (k + 1)) + 1 by omega, runsFrom, h i (Nat.le_refl _) (by omega), if_pos rfl, ih]
    simp only [if_true]
    rw [show i + 1 + d + 1 = i + (d + 1) + 1 by omega]

/-- A run up to the end. -/
theorem runsFrom_end (m : Nat → Bool) : ∀ d i, (∀ x, i ≤ x → x < i + d + 1 → m x = true) → runsFrom m (d + 1) i = [(i, i + d + 1)]
  | 0, i, h => by
    rw [runsFrom, h i (Nat.le_refl _) (by omega), if_pos rfl]
    rfl
  | d + 1, i, h => by
    rw [runsFrom, h i (Nat.le_refl _) (by omega), if_pos rfl, runsFrom_end m d (i + 1) fun x h1 h2 => h x (by omega) (by omega)]
    simp only [if_true]
    rw [show i + 1 + d + 1 = i + (d + 1) + 1 by omega]

theorem cmRuns_exact (cm : Array Bool) : ∀ (fuel : Nat) (runs : List (Nat × Nat)) (q : Nat), 1 ≤ fuel → q ≤ cm.size → runs.length + fuel = 3 →
    cmRuns cm fuel runs q = if (runs ++ runsFrom (cmAt cm) (cm.size - q) q).length ≤ 2 then
      some (runs ++ runsFrom (cmAt cm) (cm.size - q) q) else none
  | 0, _, _, h, _, _ => by omega
  | fuel + 1, runs, q, _, hq, hl => by
    simp only [cmRuns]
    cases h1 : cmFind cm true cm.size q with
    | none =>
      have h2 := cmFind_none cm true _ q (by omega) h1
      rw [runsFrom_none _ _ _ fun x h3 h4 => by simpa using h2 x h3 (by omega), List.append_nil, if_pos (by omega)]
    | some p =>
      obtain ⟨h2, h3, h4, h5⟩ := cmFind_some cm true _ q p h1
      have e1 : runsFrom (cmAt cm) (cm.size - q) q = runsFrom (cmAt cm) (cm.size - p) p := by
        rw [show cm.size - q = (p - q) + (cm.size - p) by omega,
          runsFrom_skip _ (p - q) _ q fun x h6 h7 => by simpa using h5 x h6 (by omega), show q + (p - q) = p by omega]
      rw [e1]
      simp only
      cases h7 : cmFind cm false cm.size p with
      | none =>
        have h8 := cmFind_none cm false _ p (by omega) h7
        have e2 : runsFrom (cmAt cm) (cm.size - p) p = [(p, cm.size)] := by
          have := runsFrom_end (cmAt cm) (cm.size - p - 1) p fun x h9 h10 => by simpa using h8 x h9 (by omega)
          rw [show cm.size - p - 1 + 1 = cm.size - p by omega, show p + (cm.size - p - 1) + 1 = cm.size by omega] at this
          exact this
        rw [e2]
        by_cases h9 : runs.length ≥ 2
        · rw [if_pos h9, if_neg (by simp; omega)]
        · rw [if_neg h9, if_pos (by simp; omega)]
      | some q2 =>
        obtain ⟨h8, h9, h10, h11⟩ := cmFind_some cm false _ p q2 h7
        have hpq : p < q2 := by
          by_cases hc : p = q2
          · subst hc; rw [h4] at h10; cases h10
          · omega
        have e2 : runsFrom (cmAt cm) (cm.size - p) p = (p, q2) :: runsFrom (cmAt cm) (cm.size - q2) q2 := by
          have := runsFrom_run (cmAt cm) (q2 - p - 1) (cm.size - q2 - 1) p (fun x h12 h13 => by simpa using h11 x h12 (by omega))
            (by rw [show p + (q2 - p - 1) + 1 = q2 by omega]; exact h10)
          rw [show q2 - p - 1 + 1 + (cm.size - q2 - 1 + 1) = cm.size - p by omega, show p + (q2 - p - 1) + 1 = q2 by omega,
            show cm.size - q2 - 1 + 1 = cm.size - q2 by omega] at this
          exact this
        rw [e2]
        by_cases h12 : runs.length ≥ 2
        · rw [if_pos h12, if_neg (by simp; omega)]
        · rw [if_neg h12]
          simp only
          rw [cmRuns_exact cm fuel (runs ++ [(p, q2)]) q2 (by omega) (by omega) (by simp; omega)]
          simp only [List.append_assoc, List.singleton_append]

/-! ### `BIGCHARSET` -/

theorem idxOf_snoc {c : List Bool} (l : List (List Bool)) (x : List Bool) (h : c ∈ l) : (l ++ [x]).idxOf c = l.idxOf c := by
  rw [List.idxOf_append, if_pos h]

theorem eraseDups_snoc (l : List (List Bool)) (c : List Bool) :
    (l ++ [c]).eraseDups = if c ∈ l then l.eraseDups else l.eraseDups ++ [c] := by
  rw [List.eraseDups_append]
  by_cases h : c ∈ l
  · simp [h, List.removeAll]
  · simp [h, List.removeAll, List.eraseDups_cons]

theorem go2_exact : ∀ (i : Nat) (rest : List Bool) (seen : List (List Bool)) (comps : List (List Bool × Nat)) (mapping : List Nat),
    (∀ c, comps.lookup c = if c ∈ seen then some (seen.eraseDups.idxOf c) else none) →
    mapping.reverse = seen.map seen.eraseDups.idxOf →
    bigCharset.go2 i rest comps mapping seen.eraseDups.length seen.eraseDups.flatten =
      let all := seen ++ (List.range i).map (chunkAt rest)
      (all.eraseDups.length, all.map all.eraseDups.idxOf, all.eraseDups.flatten)
  | 0, rest, seen, comps, mapping, _, hm => by simp [bigCharset.go2, hm]
  | i + 1, rest, seen, comps, mapping, hc, hm => by
    have e0 : (List.range (i + 1)).map (chunkAt rest) = rest.take 256 :: (List.range i).map (chunkAt (rest.drop 256)) := by
      have z : chunkAt rest 0 = rest.take 256 := by simp only [chunkAt, Nat.zero_mul, List.drop_zero]
      simp only [List.range_succ_eq_map, List.map_cons, List.map_map, z, List.cons.injEq, true_and]
      apply List.map_congr_left
      intro k _
      simp only [Function.comp, chunkAt, List.drop_drop, Nat.succ_eq_add_one]
      rw [show (k + 1) * 256 = 256 + k * 256 by omega]
    have e1 : seen ++ (List.range (i + 1)).map (chunkAt rest) = (seen ++ [rest.take 256]) ++ (List.range i).map (chunkAt (rest.drop 256)) := by
      rw [e0]; simp
    rw [e1]
    generalize hch : rest.take 256 = c
    have hold : ∀ x ∈ seen, (seen ++ [c]).eraseDups.idxOf x = seen.eraseDups.idxOf x := by
      intro x hx
      rw [eraseDups_snoc]
      split
      · rfl
      · exact idxOf_snoc _ _ (List.mem_eraseDups.2 hx)
    by_cases hmem : c ∈ seen
    · have hl : comps.lookup c = some (seen.eraseDups.idxOf c) := by rw [hc, if_pos hmem]
      have e : (seen ++ [c]).eraseDups = seen.eraseDups := by rw [eraseDups_snoc, if_pos hmem]
      have ih := go2_exact i (rest.drop 256) (seen ++ [c]) comps (seen.eraseDups.idxOf c :: mapping) (fun x => by
        rw [hc, e]
        by_cases hx : x ∈ seen
        · simp [hx]
        · have : x ≠ c := fun h => hx (h ▸ hmem)
          simp [hx, this]) (by rw [List.reverse_cons, hm, e]; simp)
      rw [e] at ih
      simp only [bigCharset.go2, hch, hl]
      exact ih
    · have hl : comps.lookup c = none := by rw [hc, if_neg hmem]
      have e : (seen ++ [c]).eraseDups = seen.eraseDups ++ [c] := by rw [eraseDups_snoc, if_neg hmem]
      have hnd : c ∉ seen.eraseDups := fun h => hmem (List.mem_eraseDups.1 h)
      have hidx : (seen.eraseDups ++ [c]).idxOf c = seen.eraseDups.length := by
        rw [List.idxOf_append, if_neg hnd]; simp
      have ih := go2_exact i (rest.drop 256) (seen ++ [c]) ((c, seen.eraseDups.length) :: comps) (seen.eraseDups.length :: mapping) (fun x => by
        rw [List.lookup_cons, hc]
        by_cases hx : x = c
        · subst hx
          simp [e, hidx]
        · have : (x == c) = false := by simpa using hx
          simp only [this]
          by_cases hs : x ∈ seen
          · rw [if_pos hs, if_pos (by simp [hs]), hold x hs]
          · rw [if_neg hs, if_neg (by simp [hs, hx])]) (by
        rw [List.reverse_cons, hm, List.map_append]
        congr 1
        · exact (List.map_congr_left fun x hx => hold x hx).symm
        · simp [e, hidx])
      rw [e] at ih
      simp only [bigCharset.go2, hch, hl]
      simp only [List.length_append, List.length_singleton, List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil] at ih
      exact ih

theorem flatten_len (n : Nat) : ∀ l : List (List Bool), (∀ x ∈ l, x.length = n) → l.flatten.length = l.length * n
  | [], _ => by simp
  | x :: l, h => by
    rw [List.flatten_cons, List.length_append, h x (by simp), flatten_len n l fun y hy => h y (by simp [hy]), List.length_cons,
      Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem bigCharset_exact (cm : Array Bool) (h : cm.size = 65536) : bigCharset cm = bigWords cm.toList := by
  have hb : cm.toList.length = 65536 := by simpa using h
  have := go2_exact 256 cm.toList [] [] [] (fun c => by simp) rfl
  have e : bigCharset.go2 256 cm.toList [] [] 0 [] = _ := this
  unfold bigCharset
  simp only [e, List.nil_append]
  unfold bigWords
  simp only
  rw [mkBitmap_words]
  rw [flatten_len 256 _ fun x hx => ?_]
  · omega
  · have hx := List.mem_eraseDups.1 hx
    simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    simp only [chunkAt, List.length_take, List.length_drop, hb]
    omega

/-! ### The law -/

theorem toList_eq (cm : Array Bool) : cm.toList = (List.range cm.size).map (cmAt cm) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have h3 : i < cm.size := by simpa using h1
    simp [cmAt, Array.getD_eq_getD_getElem?, h3]

/-- `_optimize_charset`, `Lib/re/_compiler.py:248-395`, is as `OptimizeIs` says. -/
def OptimizeCharsetExact : Prop := OptimizeIs optimizeCharset

theorem optimizeExact_proven : OptimizeCharsetExact := by
  intro charset f
  have h0 : Holds ({} : OSt) ({} : Marked) := ⟨rfl, rfl, rfl, by simp, fun x => by
    show cmAt (Array.replicate 256 false) x = _
    simp only [cmAt, Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
    split <;> simp⟩
  have hl := loop_holds f charset {} {} h0
  unfold optimizeCharset expected
  cases h1 : optLoop f charset {} with
  | inl a =>
    cases h2 : seeAll f charset {} with
    | inl b => rw [h1, h2] at hl; exact congrArg (·, false) hl
    | inr S => rw [h1, h2] at hl; exact hl.elim
  | inr st =>
    cases h2 : seeAll f charset {} with
    | inl b => rw [h1, h2] at hl; exact hl.elim
    | inr S =>
      rw [h1, h2] at hl
      have hs : Holds st S := hl
      have hat : cmAt st.cm = fun i => decide (i ∈ S.marks) := funext hs.at_
      have hr := cmRuns_exact st.cm 3 [] 0 (by omega) (Nat.zero_le _) rfl
      rw [List.nil_append, Nat.sub_zero, hat, hs.size] at hr
      simp only
      rw [hr]
      by_cases hle : (runsFrom (fun i => decide (i ∈ S.marks)) (if S.wide then 65536 else 256) 0).length ≤ 2
      · simp only [if_pos hle, hs.out, hs.tail, hs.cased]
        rfl
      · simp only [if_neg hle, hs.out, hs.tail, hs.cased]
        cases hw : S.wide with
        | true =>
          have hz : st.cm.size = 65536 := by rw [hs.size, hw]; rfl
          have hne : (st.cm.size == 256) = false := by rw [hz]; rfl
          rw [hne, bigCharset_exact _ hz, toList_eq, hz, hat]
          rfl
        | false =>
          have hz : st.cm.size = 256 := by rw [hs.size, hw]; rfl
          have he : (st.cm.size == 256) = true := by rw [hz]; rfl
          rw [he, mkBitmap_words _ (by simp [hz]), toList_eq, hz, hat]
          rfl

/-- Without a `fixup` nothing counts as cased: the `assert not hascased` of `_compile_info` holds. -/
theorem optimize_uncased (charset : List CItem) : (optimizeCharset charset none).2 = false := by
  have key : ∀ (r : List CItem) (S S' : Marked), S.cased = false → seeAll none r S = .inr S' → S'.cased = false := by
    intro r
    induction r with
    | nil => intro S S' h e; simp only [seeAll, Sum.inr.injEq] at e; rw [← e]; exact h
    | cons it r ih =>
      intro S S' h e
      cases it with
      | cat k =>
        simp only [seeAll] at e
        split at e
        · cases e
        · refine ih _ S' ?_ e; exact h
      | lit c => exact ih _ _ (by simp [seeLit, casedF, h]) e
      | rng a b => exact ih _ _ (by simp [seeRng, rngCased, h]) e
      | _ => refine ih _ S' ?_ e; exact h
  rw [optimizeExact_proven]
  unfold expected
  cases h : seeAll none charset {} with
  | inl b => rfl
  | inr S =>
    have hc := key charset {} S rfl h
    simp only [hc]
    repeat' split
    all_goals rfl

end PyLean.TextLibs.Re
