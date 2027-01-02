import PyLean.CoreLibs.Ucg.Laws

/-! The grapheme clusters of the model obey the laws. -/

namespace PyLean.CoreLibs.Ucg
open PyLean.CoreLibs.Ucd (Tables Rec getrecord)

theorem pict_law (s g : Nat) : updatePict s g true = (if s = 2 then 3 else 1) ∧ updatePict s g false = (if s = 1 ∨ s = 3 then (if g = 5 then 1 else if g = 13 then 2 else 0) else 0) := ⟨rfl, rfl⟩
/-- The state is Started or Matched just when a pictographic character comes before, with any number of Extend after it. -/
theorem pict_open (l : List Rec) : (fns.pictAfter l = 1 ∨ fns.pictAfter l = 3) ↔ isPict (l.dropWhile extends').head? = true := by
  induction l with
  | nil => simp [Fns.pictAfter, isPict]
  | cons c l ih =>
    show (updatePict (fns.pictAfter l) c.grapheme (c.pict != 0) = 1 ∨ updatePict (fns.pictAfter l) c.grapheme (c.pict != 0) = 3) ↔ _
    by_cases p : c.pict = 0
    · have b : (c.pict != 0) = false := by simp [p]
      rw [b, (pict_law _ _).2]
      by_cases g : c.grapheme = 5
      · have e : extends' c = true := by simp [extends', p, g]
        rw [List.dropWhile_cons_of_pos e, ← ih]
        by_cases o : fns.pictAfter l = 1 ∨ fns.pictAfter l = 3 <;> simp [o, g]
      · have e : ¬ extends' c = true := by simp [extends', g]
        rw [List.dropWhile_cons_of_neg e]
        by_cases o : fns.pictAfter l = 1 ∨ fns.pictAfter l = 3
        · by_cases z : c.grapheme = 13 <;> simp [o, g, z, isPict, p]
        · simp [o, isPict, p]
    · have b : (c.pict != 0) = true := by simp [p]
      have e : ¬ extends' c = true := by simp [extends', p]
      rw [b, (pict_law _ _).1, List.dropWhile_cons_of_neg e]
      by_cases o : fns.pictAfter l = 2 <;> simp [o, isPict, p]
theorem pict_zwj (l : List Rec) : fns.pictAfter l = 2 ↔ emojiBefore l = true := by
  cases l with
  | nil => simp [Fns.pictAfter, emojiBefore]
  | cons c l =>
    have o := pict_open l
    show updatePict (fns.pictAfter l) c.grapheme (c.pict != 0) = 2 ↔ (c.grapheme == 13 && c.pict == 0 && isPict (l.dropWhile extends').head?) = true
    by_cases p : c.pict = 0
    · have b : (c.pict != 0) = false := by simp [p]
      rw [b, (pict_law _ _).2]
      by_cases x : fns.pictAfter l = 1 ∨ fns.pictAfter l = 3
      · rw [if_pos x, o.1 x]
        by_cases g : c.grapheme = 5
        · simp [g]
        · by_cases z : c.grapheme = 13 <;> simp [g, z, p]
      · have : isPict (l.dropWhile extends').head? = false := by
          cases h : isPict (l.dropWhile extends').head? with
          | false => rfl
          | true => exact absurd (o.2 h) x
        rw [if_neg x, this]; simp
    · have b : (c.pict != 0) = true := by simp [p]
      rw [b, (pict_law _ _).1]
      by_cases x : fns.pictAfter l = 2 <;> simp [x, p]
theorem pict_matched (c : Rec) (l : List Rec) : fns.pictAfter (c :: l) = 3 ↔ c.pict ≠ 0 ∧ emojiBefore l = true := by
  rw [← pict_zwj]
  show updatePict (fns.pictAfter l) c.grapheme (c.pict != 0) = 3 ↔ _
  by_cases p : c.pict = 0
  · have b : (c.pict != 0) = false := by simp [p]
    rw [b, (pict_law _ _).2]
    simp only [p, ne_eq, not_true_eq_false, false_and, iff_false]
    split
    · split
      · omega
      · split <;> omega
    · omega
  · have b : (c.pict != 0) = true := by simp [p]
    rw [b, (pict_law _ _).1]
    by_cases x : fns.pictAfter l = 2 <;> simp [x, p]

theorem incb_law (s : Nat) : updateIncb s 2 = (if s = 2 then 3 else 1) ∧ updateIncb s 1 = (if s = 0 then 0 else 2) ∧ updateIncb s 3 = (if s = 0 then 0 else if s = 2 then 2 else 1) ∧ ∀ i, i = 0 ∨ 3 < i → updateIncb s i = 0 := by
  refine ⟨by simp [updateIncb], ?_, ?_, ?_⟩
  · by_cases h : s = 0 <;> simp [updateIncb, h]
  · by_cases h : s = 0 <;> simp [updateIncb, h]
  · intro i h
    have a : i ≠ 1 := by omega
    have b : i ≠ 2 := by omega
    have c : i ≠ 3 := by omega
    simp [updateIncb, a, b, c]
def consonant (l : List Rec) : Bool := (l.dropWhile joins).head?.any (·.incb == 2)
def linked (l : List Rec) : Bool := (l.takeWhile joins).any (·.incb == 1)
theorem incb_state (l : List Rec) : (fns.incbAfter l ≠ 0 ↔ consonant l = true) ∧ (fns.incbAfter l = 2 ↔ consonant l = true ∧ linked l = true) := by
  induction l with
  | nil => simp [Fns.incbAfter, consonant]
  | cons c l ih =>
    have e : fns.incbAfter (c :: l) = updateIncb (fns.incbAfter l) c.incb := rfl
    rw [e]
    obtain ⟨i1, i2⟩ := ih
    have i2' : fns.incbAfter l = 2 ↔ fns.incbAfter l ≠ 0 ∧ linked l = true := by rw [i2, i1]
    obtain ⟨l2, l1, l3, l0⟩ := incb_law (fns.incbAfter l)
    by_cases h1 : c.incb = 1
    · have j : joins c = true := by simp [joins, h1]
      have a : consonant (c :: l) = consonant l := by simp [consonant, List.dropWhile_cons, j]
      have b : linked (c :: l) = true := by simp [linked, List.takeWhile_cons, j, h1]
      rw [h1, l1, a, b, ← i1]
      by_cases z : fns.incbAfter l = 0 <;> simp [z]
    · by_cases h3 : c.incb = 3
      · have j : joins c = true := by simp [joins, h3]
        have a : consonant (c :: l) = consonant l := by simp [consonant, List.dropWhile_cons, j]
        have b : linked (c :: l) = linked l := by simp [linked, List.takeWhile_cons, j, h3]
        rw [h3, l3, a, b, ← i1, ← i2']
        by_cases z : fns.incbAfter l = 0
        · simp [z]
        · by_cases y : fns.incbAfter l = 2 <;> simp [z, y]
      · have j : joins c = false := by simp [joins, h1, h3]
        have b : linked (c :: l) = false := by simp [linked, List.takeWhile_cons, j]
        have a : consonant (c :: l) = (c.incb == 2) := by simp [consonant, List.dropWhile_cons, j]
        rw [a, b]
        by_cases h2 : c.incb = 2
        · rw [h2, l2]
          by_cases y : fns.incbAfter l = 2 <;> simp [y]
        · rw [l0 _ (by omega)]; simp [h2]
theorem incb_matched (c : Rec) (l : List Rec) : fns.incbAfter (c :: l) = 3 ↔ c.incb = 2 ∧ conjunctBefore l = true := by
  have e : fns.incbAfter (c :: l) = updateIncb (fns.incbAfter l) c.incb := rfl
  have k : conjunctBefore l = true ↔ fns.incbAfter l = 2 := by
    rw [(incb_state l).2]; show (linked l && consonant l) = true ↔ _; simp [and_comm]
  rw [e, k]
  obtain ⟨l2, l1, l3, l0⟩ := incb_law (fns.incbAfter l)
  by_cases h2 : c.incb = 2
  · rw [h2, l2]; by_cases y : fns.incbAfter l = 2 <;> simp [y]
  · simp only [h2, false_and, iff_false]
    by_cases h1 : c.incb = 1
    · rw [h1, l1]; split <;> omega
    · by_cases h3 : c.incb = 3
      · rw [h3, l3]; split
        · omega
        · split <;> omega
      · rw [l0 _ (by omega)]; omega
theorem ri_law (b : Bool) (g : Nat) : updateRi b g = (decide (g = 6) && !b) := by
  unfold updateRi RI; by_cases h : g = 6 <;> simp [h]
theorem ri_odd (l : List Rec) : fns.riAfter l = decide (indicators l % 2 = 1) := by
  induction l with
  | nil => simp [Fns.riAfter, indicators]
  | cons c l ih =>
    show updateRi (fns.riAfter l) c.grapheme = _
    rw [ri_law, ih]
    by_cases h : c.grapheme = 6
    · have : indicators (c :: l) = indicators l + 1 := by simp [indicators, List.takeWhile_cons, h]
      rw [this]
      by_cases o : indicators l % 2 = 1
      · have : ¬ (indicators l + 1) % 2 = 1 := by omega
        simp [h, o, this]
      · have : (indicators l + 1) % 2 = 1 := by omega
        simp [h, o, this]
    · have : indicators (c :: l) = 0 := by simp [indicators, List.takeWhile_cons, h]
      simp [h, this]
theorem break_law (p c ep : Nat) (ri : Bool) (incb : Nat) : Ucg.graphemeBreak p c ep ri incb = false ↔ p = 2 ∧ c = 3 ∨
    ¬ control p ∧ ¬ control c ∧ (hangul p c ∨ c = 5 ∨ c = 13 ∨ c = 7 ∨ p = 1 ∨ incb = 3 ∨ ep = 3 ∨ p = 6 ∧ c = 6 ∧ ri = false) := by
  unfold Ucg.graphemeBreak control hangul
  have f {c : Prop} [Decidable c] {x : Bool} : (if c then false else x) = false ↔ c ∨ x = false := by by_cases h : c <;> simp [h]
  have g {c : Prop} [Decidable c] {x : Bool} : (if c then true else x) = false ↔ ¬ c ∧ x = false := by by_cases h : c <;> simp [h]
  have k {c : Prop} [Decidable c] : (if c then ri else true) = false ↔ c ∧ ri = false := by by_cases h : c <;> simp [h]
  rw [f, g, g, f, f, f, f, f, f, f, f, k]
  simp only [CR, LF, CONTROL, HL, HV, HT, LV, LVT, EXTEND, ZWJ, SPACINGMARK, PREPEND, RI]
  have z : (p = 6 ∧ c = p ∧ ri = false) ↔ (p = 6 ∧ c = 6 ∧ ri = false) := by constructor <;> (rintro ⟨rfl, h, r⟩; exact ⟨rfl, h, r⟩)
  simp only [or_assoc, and_assoc, z]

variable (T : Tables)
theorem before_succ (str : List Nat) (a i : Nat) (h : a ≤ i) (k : i < str.length) : before T str a (i + 1) = getrecord T (str.getD i 0) :: before T str a i := by
  unfold before
  have e : i + 1 - a = (i - a) + 1 := by omega
  have g : (str.drop a)[i - a]? = some (str.getD i 0) := by
    rw [List.getElem?_drop, show a + (i - a) = i by omega]; simp [List.getD_eq_getElem?_getD, k]
  rw [e, List.take_add_one, g]; simp
/-- One character more is read. -/
def more (it : Iter) : Iter :=
  let r := getrecord T (it.str.getD it.pos 0)
  { it with gcb := r.grapheme, ep := updatePict it.ep r.grapheme (r.pict != 0), ri := updateRi it.ri r.grapheme, incb := updateIncb it.incb r.incb, pos := it.pos + 1 }
theorem more_read (a : Nat) (it : Iter) (h : a ≤ it.pos) (k : it.pos < it.str.length) (r : Read T fns a it) : Read T fns a (more T it) := by
  unfold Read at r ⊢
  obtain ⟨_, r2, r3, r4⟩ := r
  show (more T it).gcb = (match before T it.str a (it.pos + 1) with | c :: _ => c.grapheme | [] => 0) ∧ (more T it).ep = fns.pictAfter (before T it.str a (it.pos + 1)) ∧ (more T it).incb = fns.incbAfter (before T it.str a (it.pos + 1)) ∧ (more T it).ri = fns.riAfter (before T it.str a (it.pos + 1))
  rw [before_succ T _ _ _ h k]
  refine ⟨rfl, ?_, ?_, ?_⟩
  · show updatePict it.ep _ _ = updatePict _ _ _; rw [r2]
  · show updateIncb it.incb _ = updateIncb _ _; rw [r3]
  · show updateRi it.ri _ = updateRi _ _; rw [r4]
theorem more_break (a : Nat) (it : Iter) (h : a < it.pos) (k : it.pos < it.str.length) (r : Read T fns a it) :
    Ucg.graphemeBreak it.gcb (more T it).gcb (more T it).ep (more T it).ri (more T it).incb = true ↔ Boundary T it.str a it.pos := by
  have m := more_read T a it (by omega) k r
  unfold Read at m r
  obtain ⟨_, m2, m3, m4⟩ := m
  obtain ⟨r1, _⟩ := r
  change (more T it).ep = fns.pictAfter (before T it.str a (it.pos + 1)) at m2
  change (more T it).incb = fns.incbAfter (before T it.str a (it.pos + 1)) at m3
  change (more T it).ri = fns.riAfter (before T it.str a (it.pos + 1)) at m4
  rw [before_succ T _ _ _ (by omega) k] at m2 m3 m4
  change _ = updateRi (fns.riAfter _) _ at m4
  have pre := before_succ T it.str a (it.pos - 1) (by omega) (by omega)
  rw [show it.pos - 1 + 1 = it.pos by omega] at pre
  have g : it.gcb = (getrecord T (it.str.getD (it.pos - 1) 0)).grapheme := by rw [r1, pre]
  have w : (Ucg.graphemeBreak it.gcb (more T it).gcb (more T it).ep (more T it).ri (more T it).incb = false) ↔ Joined (before T it.str a it.pos) (getrecord T (it.str.getD (it.pos - 1) 0)) (getrecord T (it.str.getD it.pos 0)) := by
    rw [break_law, m2, m3, pict_matched, incb_matched]
    have c : (more T it).gcb = (getrecord T (it.str.getD it.pos 0)).grapheme := rfl
    have q : (getrecord T (it.str.getD it.pos 0)).grapheme = 6 → ((more T it).ri = false ↔ indicators (before T it.str a it.pos) % 2 = 1) := by
      intro z
      rw [m4, ri_law, ri_odd, z]; simp
    rw [c, g]
    unfold Joined
    generalize getrecord T (it.str.getD it.pos 0) = x at q ⊢
    generalize getrecord T (it.str.getD (it.pos - 1) 0) = y
    by_cases z : x.grapheme = 6
    · rw [q z]
    · simp only [z, false_and, and_false, or_false]
  unfold Boundary
  rw [← w]; simp
theorem loop_law (a n : Nat) (it : Iter) (h1 : a ≤ it.start) (h2 : it.start ≤ it.pos) (h3 : it.pos ≤ it.stop) (h4 : it.stop ≤ it.str.length) (h5 : it.start < it.stop) (h6 : it.stop - it.pos < n)
    (r : Read T fns a it) (no : ∀ i, it.start < i → i < it.pos → ¬ Boundary T it.str a i) :
    ∃ q it', nextLoop T n it = (q, it') ∧ it.start < q ∧ q ≤ it.stop ∧ (∀ i, it.start < i → i < q → ¬ Boundary T it.str a i) ∧ (q < it.stop → Boundary T it.str a q) ∧
      it'.str = it.str ∧ it'.stop = it.stop ∧ it'.start = q ∧ it'.pos = (if q < it.stop then q + 1 else q) ∧ Read T fns a it' := by
  induction n generalizing it with
  | zero => omega
  | succ n ih =>
    by_cases lt : it.pos < it.stop
    · have e : nextLoop T (n + 1) it = if it.pos ≠ it.start ∧ Ucg.graphemeBreak it.gcb (more T it).gcb (more T it).ep (more T it).ri (more T it).incb = true then (it.pos, { more T it with start := it.pos }) else nextLoop T n (more T it) := by
        rw [nextLoop, if_pos lt]; rfl
      have rd := more_read T a it (by omega) (by omega) r
      rw [e]
      by_cases b : it.pos ≠ it.start ∧ Ucg.graphemeBreak it.gcb (more T it).gcb (more T it).ep (more T it).ri (more T it).incb = true
      · rw [if_pos b]
        refine ⟨_, _, rfl, by omega, by omega, no, fun _ => (more_break T a it (by omega) (by omega) r).1 b.2, rfl, rfl, rfl, ?_, rd⟩
        rw [if_pos lt]; rfl
      · rw [if_neg b]
        refine ih (more T it) h1 (show it.start ≤ it.pos + 1 by omega) (show it.pos + 1 ≤ it.stop by omega) h4 h5 (show it.stop - (it.pos + 1) < n by omega) rd ?_
        intro i i1 i2
        change it.start < i at i1
        change i < it.pos + 1 at i2
        by_cases z : i = it.pos
        · subst z
          intro y
          exact b ⟨by omega, (more_break T a it (by omega) (by omega) r).2 y⟩
        · exact no i i1 (by omega)
    · have : it.pos = it.stop := by omega
      rw [nextLoop, if_neg lt]
      refine ⟨_, _, rfl, by omega, by omega, no, fun _ => by omega, rfl, rfl, rfl, ?_, r⟩
      rw [if_neg lt]
theorem next_law (a : Nat) (it : Iter) (h1 : a ≤ it.start) (h2 : it.start ≤ it.pos) (h3 : it.pos ≤ it.start + 1) (h5 : it.start < it.stop) (h4 : it.stop ≤ it.str.length) (r : Read T fns a it) :
    ∃ q it', nextBreak T it = (some q, it') ∧ it.start < q ∧ q ≤ it.stop ∧ (∀ i, it.start < i → i < q → ¬ Boundary T it.str a i) ∧ (q < it.stop → Boundary T it.str a q) ∧
      it'.str = it.str ∧ it'.stop = it.stop ∧ it'.start = q ∧ it'.pos = (if q < it.stop then q + 1 else q) ∧ Read T fns a it' := by
  obtain ⟨q, it', e, rest⟩ := loop_law T a (it.stop - it.pos + 1) it h1 h2 (by omega) h4 h5 (by omega) r (fun i _ _ => by omega)
  refine ⟨q, it', ?_, rest⟩
  unfold nextBreak; rw [if_neg (by omega), e]
theorem all_law (a n : Nat) (it : Iter) (h1 : a ≤ it.start) (h2 : it.start ≤ it.pos) (h3 : it.pos ≤ it.start + 1) (h4 : it.stop ≤ it.str.length) (h6 : it.stop - it.start < n) (r : Read T fns a it) :
    fns.all T n it = if it.start < it.stop then (pairs it.start ((List.range' (it.start + 1) (it.stop - it.start - 1)).filter (fun i => decide (Boundary T it.str a i)) ++ [it.stop])).map (fun p => (⟨it.str, p.1, p.2⟩ : Segment)) else [] := by
  induction n generalizing it with
  | zero => omega
  | succ n ih =>
    have u : fns.all T (n + 1) it = match Ucg.iternext T true it with | (.new s, it) => s :: fns.all T n it | _ => [] := rfl
    by_cases lt : it.start < it.stop
    · obtain ⟨q, it', e, q1, q2, no, yes, s1, s2, s3, s4, rd⟩ := next_law T a it h1 h2 h3 lt h4 r
      have v : Ucg.iternext T true it = (.new ⟨it'.str, it.start, q⟩, it') := by unfold Ucg.iternext; rw [e]; rfl
      rw [u, v, if_pos lt]
      show (⟨it'.str, it.start, q⟩ : Segment) :: fns.all T n it' = _
      have nil : (List.range' (it.start + 1) (q - it.start - 1)).filter (fun i => decide (Boundary T it.str a i)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro i hi
        rw [List.mem_range'_1] at hi
        simpa using no i (by omega) (by omega)
      rw [ih it' (by omega) (by rw [s3, s4]; split <;> omega) (by rw [s3, s4]; split <;> omega) (by rw [s1, s2]; exact h4) (by omega) rd, s1, s2, s3]
      by_cases z : q < it.stop
      · rw [if_pos z]
        have sp : List.range' (it.start + 1) (it.stop - it.start - 1) = List.range' (it.start + 1) (q - it.start - 1) ++ q :: List.range' (q + 1) (it.stop - q - 1) := by
          have y := List.range'_append_1 (s := it.start + 1) (m := q - it.start - 1) (n := it.stop - q)
          rw [show it.start + 1 + (q - it.start - 1) = q by omega, show q - it.start - 1 + (it.stop - q) = it.stop - it.start - 1 by omega, show it.stop - q = it.stop - q - 1 + 1 by omega, List.range'_succ] at y
          rw [← y]
        rw [sp, List.filter_append, nil, List.filter_cons_of_pos (by simpa using yes z)]
        rfl
      · have : q = it.stop := by omega
        rw [if_neg z, this] 
        rw [this] at nil
        rw [nil]; rfl
    · have v : Ucg.iternext T true it = (.over, it) := by unfold Ucg.iternext nextBreak; rw [if_pos (by omega)]
      rw [u, v, if_neg lt]

theorem loop_str (n : Nat) (it : Iter) : (nextLoop T n it).2.str = it.str := by
  induction n generalizing it with
  | zero => rfl
  | succ n ih =>
    rw [nextLoop]
    split
    · dsimp only
      split
      · rfl
      · rw [ih]
    · rfl
theorem next_str (it : Iter) : (nextBreak T it).2.str = it.str := by
  unfold nextBreak
  split
  · rfl
  · exact loop_str T _ it

theorem law : Law fns where
  pict := pict_law
  pictMatched := pict_matched
  incb := incb_law
  incbMatched := incb_matched
  ri := ri_law
  riOdd := ri_odd
  graphemeBreak := break_law
  init _ _ _ := rfl
  nextOver T it h := by show nextBreak T it = _; unfold nextBreak; rw [if_pos h]
  next := next_law
  iternext T memory it := by
    show Ucg.iternext T memory it = ((match (nextBreak T it).1 with | none => .over | some q => if memory then .new ⟨it.str, it.start, q⟩ else .noMemory), (nextBreak T it).2)
    have s : (nextBreak T it).2.str = it.str := next_str T it
    unfold Ucg.iternext
    dsimp only
    rcases e : nextBreak T it with ⟨_ | q, it'⟩
    · rfl
    · rw [e] at s
      cases memory
      · rfl
      · simp at s; simp [s]
  noIter _ _ _ := rfl
  iter s a b := by
    show iterGraphemes true s a b = .new (Ucg.init s _ _)
    unfold iterGraphemes low
    simp only [Bool.not_true, Bool.false_eq_true, if_false]
    congr 2
    · split
      · split <;> omega
      · rfl
    · split <;> split <;> (try split) <;> omega
  all T s a b n h k := by
    have e := all_law T a n (Ucg.init s a b) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_succ _) h k (by simp [Read, before, Ucg.init, Fns.pictAfter, Fns.incbAfter, Fns.riAfter])
    exact e
  str s a b l m r h x y := by subst h; subst x; subst y; show segmentStr _ = _; simp [segmentStr]
  repr _ := rfl

end PyLean.CoreLibs.Ucg
