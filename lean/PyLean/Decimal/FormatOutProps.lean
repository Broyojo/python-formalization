import PyLean.Decimal.FormatOut

/-!
Properties of the `__format__` helpers of `_pydecimal` (FormatOut.lean): `_format_align`,
`_group_lengths` and `_insert_thousands_sep`, each stated against a description written from
the docstrings, not from the code.
-/

namespace PyLean.Decimal

open PyLean

/-! ## `_format_align` -/

/-- The padding `_format_align` adds, as the docstring describes it: `fill` repeated up to the
minimum width, all to the right for `<`, all to the left for `>`, between sign and digits for
`=`, and split evenly for `^` with the odd one on the right. Written as the three runs
`(left, middle, right)`. -/
def alignRuns (align : Nat) (p : Nat) : Option (Nat × Nat × Nat) :=
  if align = cp '<' then some (0, 0, p)
  else if align = cp '>' then some (p, 0, 0)
  else if align = cp '=' then some (0, p, 0)
  else if align = cp '^' then some (p / 2, 0, p - p / 2)
  else none

/-- For every sign, body and spec: `_format_align` gives `fill*a + sign + fill*b + body + fill*c`
with the runs of `alignRuns`, whose total is the shortfall `minimumwidth - len(sign) - len(body)`
(none when there is no shortfall), so the result has length `max(minimumwidth, len(sign) +
len(body))`; an alignment outside `<>=^` raises `ValueError('Unrecognised alignment field')`. -/
def FormatAlignExact : Prop :=
  ∀ (sign body : List Nat) (spec : FSpec),
    let p := spec.minimumwidth - sign.length - body.length
    match alignRuns spec.align p with
    | some (a, b, c) =>
      formatAlign sign body spec = .ok (List.replicate a spec.fill ++ sign ++
        List.replicate b spec.fill ++ body ++ List.replicate c spec.fill) ∧
      a + b + c = p ∧ a + b + c + sign.length + body.length = max spec.minimumwidth (sign.length + body.length)
    | none => formatAlign sign body spec = .error (.valueError "Unrecognised alignment field")

theorem formatAlignExact_proven : FormatAlignExact := by
  intro sign body spec
  simp only [alignRuns, formatAlign]
  by_cases h1 : spec.align = cp '<'
  · rw [if_pos h1, if_pos h1]; refine ⟨by simp, by omega, by omega⟩
  rw [if_neg h1, if_neg h1]
  by_cases h2 : spec.align = cp '>'
  · rw [if_pos h2, if_pos h2]; refine ⟨by simp, by omega, by omega⟩
  rw [if_neg h2, if_neg h2]
  by_cases h3 : spec.align = cp '='
  · rw [if_pos h3, if_pos h3]; refine ⟨by simp, by omega, by omega⟩
  rw [if_neg h3, if_neg h3]
  by_cases h4 : spec.align = cp '^'
  · rw [if_pos h4, if_pos h4]
    refine ⟨?_, by omega, by omega⟩
    simp only [List.take_replicate, List.drop_replicate, List.length_replicate, List.append_assoc]
    congr 2
    rw [Nat.min_eq_left (Nat.div_le_self _ _)]
  · rw [if_neg h4, if_neg h4]

/-! ## `_group_lengths` -/

/-- The `n`-th element the iterable yields, `none` past its end. -/
def GroupIter.nth (it : GroupIter) : Nat → Option Int
  | 0 => it.next.map (·.1)
  | n + 1 => match it.next with
    | some (_, it') => it'.nth n
    | none => none

theorem GroupIter.nth_eq (pre : List Int) (rep : Option Int) (n : Nat) :
    (GroupIter.mk pre rep).nth n = if h : n < pre.length then some pre[n] else rep := by
  induction pre generalizing n with
  | nil =>
    cases rep with
    | none => cases n <;> rfl
    | some x =>
      induction n with
      | zero => rfl
      | succ k ih => simpa [GroupIter.nth, GroupIter.next] using ih
  | cons x r ih =>
    cases n with
    | zero => simp [GroupIter.nth, GroupIter.next]
    | succ k => simp [GroupIter.nth, GroupIter.next, ih]

/-- For `CHAR_MAX ≠ 0` (it is 127 or 255): the localeconv forms the source comment lists
(:6383-6387) yield, element by element, an empty grouping nothing; `pre + [0]` (`pre` non-empty)
the elements of `pre` and then its last element forever; `pre + [CHAR_MAX]` the elements of
`pre` and then stop; and any other non-empty list raises
`ValueError('unrecognised format for grouping')` (`[0]` alone among them). -/
def GroupLengthsExact : Prop :=
  ∀ cm : Int, cm ≠ 0 →
    (∀ n, (groupLengths cm []).map (·.nth n) = .ok none) ∧
    (∀ (pre : List Int) (x : Int) (n : Nat),
      (groupLengths cm (pre ++ [x, 0])).map (·.nth n) =
        .ok (some (if h : n < (pre ++ [x]).length then (pre ++ [x])[n] else x))) ∧
    (∀ (pre : List Int) (n : Nat), (groupLengths cm (pre ++ [cm])).map (·.nth n) = .ok pre[n]?) ∧
    (∀ g : List Int, g ≠ [] → g.getLast? ≠ some cm → ¬ (g.getLast? = some 0 ∧ 2 ≤ g.length) →
      groupLengths cm g = .error (.valueError "unrecognised format for grouping"))

theorem groupLengthsExact_proven : GroupLengthsExact := by
  intro cm hcm
  refine ⟨fun n => ?_, fun pre x n => ?_, fun pre n => ?_, fun g hg h1 h2 => ?_⟩
  · simp only [groupLengths, ite_true]; cases n <;> rfl
  · have hne : pre ++ [x, 0] ≠ [] := by simp
    have hl : (pre ++ [x, 0]).getLast? = some 0 := by simp
    have hlen : 2 ≤ (pre ++ [x, 0]).length := by simp
    have hd : (pre ++ [x, 0]).dropLast = pre ++ [x] := by
      rw [show pre ++ [x, 0] = (pre ++ [x]) ++ [0] by simp, List.dropLast_concat]
    have hg : (pre ++ [x, 0])[(pre ++ [x, 0]).length - 2]? = some x := by
      simp [List.getElem?_append_right]
    rw [show groupLengths cm (pre ++ [x, 0]) = .ok ⟨pre ++ [x], some x⟩ by
      simp only [groupLengths, hne, ite_false, hl, hlen, and_self, ite_true, hd, hg]]
    simp only [Except.map, GroupIter.nth_eq, List.length_append, List.length_singleton]
    split <;> simp_all
  · have hne : pre ++ [cm] ≠ [] := by simp
    have hl : (pre ++ [cm]).getLast? = some cm := by simp
    have h0 : ¬ ((pre ++ [cm]).getLast? = some 0 ∧ 2 ≤ (pre ++ [cm]).length) := by
      rw [hl]; intro ⟨h, _⟩; exact hcm (Option.some.inj h)
    rw [show groupLengths cm (pre ++ [cm]) = .ok ⟨pre, none⟩ by
      simp [groupLengths, hcm]]
    simp only [Except.map, GroupIter.nth_eq]
    by_cases h : n < pre.length <;> simp [h]
  · simp only [groupLengths, hg, ite_false, h2, h1]

/-! ## `_insert_thousands_sep` -/

theorem length_padGroup (ds : List Nat) (l : Nat) : (padGroup ds l).length = l := by
  simp [padGroup]; omega

theorem take_append_padGroup (ds : List Nat) (l : Nat) :
    ds.take (ds.length - l) ++ padGroup ds l =
      List.replicate (l - ds.length) zeroCp ++ ds := by
  by_cases h : l ≤ ds.length
  · have : l - ds.length = 0 := by omega
    simp [padGroup, this, List.take_append_drop]
  · have : ds.length - l = 0 := by omega
    simp [padGroup, this]

theorem intercalate_concat (sep x : List Nat) (l : List (List Nat)) (hl : l ≠ []) :
    sep.intercalate (l ++ [x]) = sep.intercalate l ++ sep ++ x := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a r ih =>
    cases r with
    | nil =>
      rw [List.cons_append, List.nil_append, List.intercalate_cons_of_ne_nil (by simp),
        List.intercalate_singleton, List.intercalate_singleton]
    | cons b r' =>
      have e1 : sep.intercalate (a :: (b :: r' ++ [x])) = a ++ sep ++ sep.intercalate (b :: r' ++ [x]) :=
        List.intercalate_cons_of_ne_nil (by simp)
      have e2 : sep.intercalate (a :: b :: r') = a ++ sep ++ sep.intercalate (b :: r') :=
        List.intercalate_cons_of_ne_nil (by simp)
      rw [List.cons_append, e1, ih (by simp), e2]
      simp only [List.append_assoc]

/-- What `_insert_thousands_sep`'s docstring (:6395-6409) promises of the groups `gs`
(rightmost first) it joins with `sep`: read left to right they spell `digits` with `z` zeros
in front; every group but the leftmost has exactly the length the grouping gives for it; the
leftmost has at least one digit and at most its grouping length; the result is at least
`min_width` long; and the zeros are as few as possible: dropping one (and the separator after
it, when it was a group of its own) would leave the result shorter than `min_width`, unless the
result is a lone digit. -/
def LoopSpec (sep : List Nat) (it : GroupIter) (digits : List Nat) (mw : Int)
    (gs : List (List Nat)) : Prop :=
  ∃ z : Nat, ∃ last : List Nat, ∃ hne : gs ≠ [], gs.getLast hne = last ∧
    gs.reverse.flatten = List.replicate z zeroCp ++ digits ∧
    (∀ i (h : i + 1 < gs.length), it.nth i = some (gs[i].length : Int)) ∧
    1 ≤ last.length ∧ (∀ L, it.nth (gs.length - 1) = some L → (last.length : Int) ≤ L) ∧
    mw ≤ ((sep.intercalate gs.reverse).length : Int) ∧
    (0 < z → (gs.length = 1 ∧ last.length = 1) ∨
      ((sep.intercalate gs.reverse).length : Int) - 1 -
        (if 2 ≤ last.length then 0 else sep.length) < mw)

def groupLenErr : PyExc := .valueError "group length should be positive"

theorem nth_succ_of_next {it it' : GroupIter} {l : Int} (h : it.next = some (l, it')) (n : Nat) :
    it.nth (n + 1) = it'.nth n := by simp [GroupIter.nth, h]

theorem nth_zero_of_next {it it' : GroupIter} {l : Int} (h : it.next = some (l, it')) :
    it.nth 0 = some l := by simp [GroupIter.nth, h]

theorem nth_none_of_next {it : GroupIter} (h : it.next = none) (n : Nat) : it.nth n = none := by
  cases n <;> simp [GroupIter.nth, h]

theorem length_flatten_reverse_ge (gs : List (List Nat)) (h : gs ≠ []) :
    (gs.getLast h).length ≤ gs.reverse.flatten.length := by
  have e := List.dropLast_concat_getLast h
  conv => rhs; rw [← e]
  simp

/-- The sum of the first `k` grouping elements, each plus `w` (`w = 0`: the digits they cut;
`w = len(sep)`: the width they cover with a separator after each). -/
def GroupIter.prefSum (it : GroupIter) (w : Int) : Nat → Int
  | 0 => 0
  | k + 1 => it.prefSum w k + ((it.nth k).getD 0 + w)

/-- The loop reaches grouping element `k`: the elements before it are positive, and the groups
they cut (each of its full length, with a separator after it) leave digits or width over, so the
`break` at :6424 has not been taken. -/
def Reaches (sep : List Nat) (it : GroupIter) (ds : List Nat) (mw : Int) (k : Nat) : Prop :=
  (∀ j < k, ∃ Lj, it.nth j = some Lj ∧ 0 < Lj) ∧
  (k = 0 ∨ ¬ ((ds.length : Int) ≤ it.prefSum 0 k ∧ mw - it.prefSum sep.length k + sep.length ≤ 0))

theorem prefSum_succ_of_next {it it' : GroupIter} {l : Int} (h : it.next = some (l, it')) (w : Int) :
    ∀ k, it.prefSum w (k + 1) = (l + w) + it'.prefSum w k
  | 0 => by simp [GroupIter.prefSum, nth_zero_of_next h]
  | k + 1 => by
    rw [GroupIter.prefSum, prefSum_succ_of_next h w k, GroupIter.prefSum, nth_succ_of_next h]
    omega

theorem prefSum_nonneg (it : GroupIter) (w : Int) (hw : 0 ≤ w) :
    ∀ k, (∀ j < k, ∃ Lj, it.nth j = some Lj ∧ 0 < Lj) → 0 ≤ it.prefSum w k
  | 0, _ => by simp [GroupIter.prefSum]
  | k + 1, h => by
    have := prefSum_nonneg it w hw k (fun j hj => h j (by omega))
    obtain ⟨Lj, h1, h2⟩ := h k (by omega)
    simp only [GroupIter.prefSum, h1, Option.getD_some]; omega

/-- The loop of `_insert_thousands_sep` with enough fuel either raises the positive-length
`ValueError`, having reached a non-positive grouping element, or returns groups meeting
`LoopSpec`. -/
theorem itsLoop_spec (sep : List Nat) : ∀ (fuel : Nat) (it : GroupIter) (ds : List Nat) (mw : Int)
    (acc : List (List Nat)), ds.length + mw.toNat + 1 ≤ fuel →
    (∃ gs, itsLoop sep fuel it ds mw acc = .ok (acc ++ gs) ∧ LoopSpec sep it ds mw gs) ∨
    (itsLoop sep fuel it ds mw acc = .error groupLenErr ∧
      ∃ k L, it.nth k = some L ∧ L ≤ 0 ∧ Reaches sep it ds mw k) := by
  intro fuel
  induction fuel with
  | zero => intro it ds mw acc h; omega
  | succ f ih =>
    intro it ds mw acc hf
    rcases hn : it.next with _ | ⟨l, it'⟩
    · -- the iterable is exhausted: the `else` clause
      left
      simp only [itsLoop, hn]
      obtain ⟨L, hLdef⟩ : ∃ L : Int, max (max (ds.length : Int) mw) 1 = L := ⟨_, rfl⟩
      rw [hLdef]
      have hL : (L.toNat : Int) = L := Int.toNat_of_nonneg (by omega)
      refine ⟨[padGroup ds L.toNat], rfl, L.toNat - ds.length, padGroup ds L.toNat, by simp, rfl,
        ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have : ds.length - L.toNat = 0 := by omega
        simp [padGroup, this]
      · intro i h; simp at h
      · rw [length_padGroup]; omega
      · intro L' h; rw [nth_none_of_next hn] at h; cases h
      · simp only [List.reverse_singleton, List.intercalate_singleton, length_padGroup]; omega
      · intro hz
        simp only [List.reverse_singleton, List.intercalate_singleton, length_padGroup]
        by_cases h1 : L.toNat = 1
        · left; simp [length_padGroup, h1]
        · right; split <;> omega
    · simp only [itsLoop, hn]
      by_cases hl : l ≤ 0
      · right
        refine ⟨by simp [hl]; rfl, 0, l, nth_zero_of_next hn, hl, fun j hj => by omega, Or.inl rfl⟩
      rw [if_neg hl]
      obtain ⟨L, hLdef⟩ : ∃ L : Int, min (max (max (ds.length : Int) mw) 1) l = L := ⟨_, rfl⟩
      rw [hLdef]
      have hL1 : 1 ≤ L := by omega
      have hL : (L.toNat : Int) = L := Int.toNat_of_nonneg (by omega)
      have hlen' : (ds.take (ds.length - L.toNat)).length = ds.length - L.toNat := by
        simp [List.length_take]
      have hg0 := take_append_padGroup ds L.toNat
      have hg0len := length_padGroup ds L.toNat
      by_cases hstop : ds.take (ds.length - L.toNat) = [] ∧ mw - L ≤ 0
      · left
        rw [if_pos hstop]
        have hLge : ds.length ≤ L.toNat := by
          rcases hstop with ⟨h1, _⟩
          have := congrArg List.length h1; rw [hlen'] at this; simp at this; omega
        refine ⟨[padGroup ds L.toNat], rfl, L.toNat - ds.length, padGroup ds L.toNat, by simp, rfl,
          ?_, ?_, ?_, ?_, ?_, ?_⟩
        · have : ds.length - L.toNat = 0 := by omega
          simp [padGroup, this]
        · intro i h; simp at h
        · rw [hg0len]; omega
        · intro L' h
          simp only [List.length_singleton, Nat.sub_self, nth_zero_of_next hn, Option.some.injEq] at h
          rw [hg0len]; omega
        · simp only [List.reverse_singleton, List.intercalate_singleton, hg0len]; omega
        · intro hz
          simp only [List.reverse_singleton, List.intercalate_singleton, hg0len]
          by_cases h1 : L.toNat = 1
          · left; simp [hg0len, h1]
          · right; split <;> omega
      · rw [if_neg hstop]
        have hmeas : (ds.take (ds.length - L.toNat)).length + (mw - L - sep.length).toNat + 1 ≤ f := by
          rw [hlen']
          by_cases hc : L.toNat ≤ ds.length
          · omega
          · have : ds.take (ds.length - L.toNat) = [] := by simp; omega
            have : 0 < mw - L := by
              apply Classical.byContradiction; intro hh; exact hstop ⟨by assumption, by omega⟩
            omega
        rcases ih it' _ _ (acc ++ [padGroup ds L.toNat]) hmeas with ⟨gs', hr, z', last', hne', hlast', hfl', hii', hl1', hl2', hiv', hv'⟩ | ⟨hr, k, L', hk, hk0, hreach⟩
        · left
          refine ⟨padGroup ds L.toNat :: gs', by rw [hr]; simp, z' + (L.toNat - ds.length), last',
            by simp, ?_, ?_, ?_, hl1', ?_, ?_, ?_⟩
          · rw [List.getLast_cons hne', hlast']
          · rw [List.reverse_cons, List.flatten_append, hfl', List.flatten_singleton,
              List.append_assoc, hg0, ← List.append_assoc, List.replicate_append_replicate]
          · -- every group but the leftmost has its grouping length
            have hLl : L = l := by
              apply Classical.byContradiction; intro hne
              have : L = max (max (ds.length : Int) mw) 1 := by omega
              apply hstop
              refine ⟨?_, by omega⟩
              simp; omega
            intro i h
            cases i with
            | zero => rw [nth_zero_of_next hn]; simp [hg0len]; omega
            | succ j =>
              rw [nth_succ_of_next hn]
              simp only [List.getElem_cons_succ]
              exact hii' j (by simp at h; omega)
          · intro L' h
            have hpos : 0 < gs'.length := by cases gs' with | nil => exact absurd rfl hne' | cons _ _ => simp
            simp only [List.length_cons, Nat.add_sub_cancel] at h
            rw [show gs'.length = (gs'.length - 1) + 1 by omega, nth_succ_of_next hn] at h
            exact hl2' L' h
          · have hrev : gs'.reverse ≠ [] := by simpa using hne'
            rw [List.reverse_cons, intercalate_concat _ _ _ hrev]
            simp only [List.length_append, hg0len]
            omega
          · intro hz
            right
            have hrev : gs'.reverse ≠ [] := by simpa using hne'
            rw [List.reverse_cons, intercalate_concat _ _ _ hrev]
            simp only [List.length_append, hg0len]
            by_cases hz' : 0 < z'
            · rcases hv' hz' with ⟨h1, h2⟩ | h
              · -- the recursive call made a single '0' group: it started with no digits left
                have hfl1 := congrArg List.length hfl'
                have hlast1 : last' = gs'[0] := by
                  rw [← hlast']; exact List.getLast_eq_getElem hne' |>.trans (by simp [h1])
                have hone : gs'.reverse.flatten.length = 1 := by
                  obtain ⟨g, hg⟩ : ∃ g, gs' = [g] := by
                    match gs', h1 with
                    | [g], _ => exact ⟨g, rfl⟩
                  subst hg; simp at hlast'; subst hlast'; simpa using h2
                rw [hone] at hfl1
                simp [hlen'] at hfl1
                have hds : ds.length - L.toNat = 0 := by omega
                have hmw : 0 < mw - L := by
                  apply Classical.byContradiction; intro hh
                  exact hstop ⟨by simp; omega, by omega⟩
                have hr1 : (sep.intercalate gs'.reverse).length = 1 := by
                  obtain ⟨g, hg⟩ : ∃ g, gs' = [g] := by
                    match gs', h1 with
                    | [g], _ => exact ⟨g, rfl⟩
                  subst hg
                  have : g = last' := by simpa using hlast'
                  subst this; simpa using h2
                rw [hr1, h2]; simp; omega
              · revert h
                generalize ((if 2 ≤ last'.length then 0 else sep.length : Nat) : Int) = q
                intro h; omega
            · have hz0 : z' = 0 := by omega
              have hgt : ds.length < L.toNat := by omega
              have hds : ds.take (ds.length - L.toNat) = [] := by simp; omega
              have := length_flatten_reverse_ge gs' hne'
              rw [hfl', hz0, hds, hlast'] at this
              simp only [List.replicate_zero, List.nil_append, List.length_nil] at this; omega
        · right
          obtain ⟨hpos', hreach'⟩ := hreach
          have hLl : L = l := by
            apply Classical.byContradiction; intro hne
            have : L = max (max (ds.length : Int) mw) 1 := by omega
            apply hstop
            refine ⟨?_, by omega⟩
            simp; omega
          refine ⟨hr, k + 1, L', by rw [nth_succ_of_next hn]; exact hk, hk0, ?_, Or.inr ?_⟩
          · intro j hj
            cases j with
            | zero => exact ⟨l, nth_zero_of_next hn, by omega⟩
            | succ j => rw [nth_succ_of_next hn]; exact hpos' j (by omega)
          · rw [prefSum_succ_of_next hn, prefSum_succ_of_next hn]
            have hS := prefSum_nonneg it' 0 (by omega) k hpos'
            have hds : ((ds.take (ds.length - L.toNat)).length : Int) =
                ((ds.length - L.toNat : Nat) : Int) := by
              rw [hlen']
            rcases hreach' with h0 | h0
            · subst h0
              simp only [GroupIter.prefSum]
              intro ⟨h1, h2⟩
              apply hstop
              refine ⟨?_, by omega⟩
              simp; omega
            · intro ⟨h1, h2⟩
              apply h0
              refine ⟨?_, by omega⟩
              rw [hds]; omega

/-- Every group the loop appends is non-empty: each is `padGroup` of a length `>= 1`. -/
theorem itsLoop_nonempty (sep : List Nat) : ∀ (fuel : Nat) (it : GroupIter) (ds : List Nat) (mw : Int)
    (acc res : List (List Nat)), itsLoop sep fuel it ds mw acc = .ok res →
    (∀ g ∈ acc, g ≠ []) → ∀ g ∈ res, g ≠ [] := by
  intro fuel
  induction fuel with
  | zero => intro it ds mw acc res h; simp [itsLoop] at h
  | succ f ih =>
    intro it ds mw acc res h hacc
    have hpad : ∀ (n : Nat), 1 ≤ n → padGroup ds n ≠ [] := by
      intro n hn hc
      have := length_padGroup ds n
      rw [hc] at this; simp at this; omega
    rcases hn : it.next with _ | ⟨l, it'⟩
    · simp only [itsLoop, hn] at h
      cases h
      intro g hg
      simp only [List.mem_append, List.mem_singleton] at hg
      rcases hg with hg | rfl
      · exact hacc g hg
      · exact hpad _ (by omega)
    · simp only [itsLoop, hn] at h
      by_cases hl : l ≤ 0
      · rw [if_pos hl] at h; cases h
      rw [if_neg hl] at h
      have hacc' : ∀ g ∈ acc ++ [padGroup ds (min (max (max (ds.length : Int) mw) 1) l).toNat],
          g ≠ [] := by
        intro g hg
        simp only [List.mem_append, List.mem_singleton] at hg
        rcases hg with hg | rfl
        · exact hacc g hg
        · exact hpad _ (by omega)
      split at h
      · cases h; exact hacc'
      · exact ih _ _ _ _ _ h hacc'

/-- A reached non-positive grouping element raises: the loop gets to element `k` (every element
before it positive, no `break` before it) and raises there. -/
theorem itsLoop_reach_err (sep : List Nat) : ∀ (k fuel : Nat) (it : GroupIter) (ds : List Nat) (mw : Int)
    (acc : List (List Nat)) (L : Int), ds.length + mw.toNat + 1 ≤ fuel →
    it.nth k = some L → L ≤ 0 → Reaches sep it ds mw k →
    itsLoop sep fuel it ds mw acc = .error groupLenErr := by
  intro k
  induction k with
  | zero =>
    intro fuel it ds mw acc L hf hk hL _
    cases fuel with
    | zero => omega
    | succ f =>
      rcases hn : it.next with _ | ⟨l, it'⟩
      · rw [nth_none_of_next hn] at hk; cases hk
      · rw [nth_zero_of_next hn] at hk; cases hk
        simp [itsLoop, hn, hL]; rfl
  | succ k ih =>
    intro fuel it ds mw acc L hf hk hL hr
    obtain ⟨hpos, hreach⟩ := hr
    cases fuel with
    | zero => omega
    | succ f =>
      rcases hn : it.next with _ | ⟨l, it'⟩
      · rw [nth_none_of_next hn] at hk; cases hk
      obtain ⟨l0, hl0, hl0p⟩ := hpos 0 (by omega)
      rw [nth_zero_of_next hn] at hl0
      have hl0e : l0 = l := by simpa using hl0.symm
      subst hl0e
      have hk' : it'.nth k = some L := by rw [← nth_succ_of_next hn]; exact hk
      have hpos' : ∀ j < k, ∃ Lj, it'.nth j = some Lj ∧ 0 < Lj := by
        intro j hj; rw [← nth_succ_of_next hn]; exact hpos (j + 1) (by omega)
      have hS0 := prefSum_nonneg it' 0 (by omega) k hpos'
      have hSs := prefSum_nonneg it' (sep.length : Int) (by omega) k hpos'
      have e0 := prefSum_succ_of_next hn 0 k
      have es := prefSum_succ_of_next hn (sep.length : Int) k
      simp only [itsLoop, hn]
      rw [if_neg (by omega)]
      obtain ⟨M, hM⟩ : ∃ M : Int, min (max (max (ds.length : Int) mw) 1) l0 = M := ⟨_, rfl⟩
      rw [hM]
      have hM1 : 1 ≤ M := by omega
      have hMn : (M.toNat : Int) = M := Int.toNat_of_nonneg (by omega)
      have hlen' : (ds.take (ds.length - M.toNat)).length = ds.length - M.toNat := by
        simp
      have hreach0 := hreach
      rcases hreach0 with h0 | h0
      · omega
      by_cases hstop : ds.take (ds.length - M.toNat) = [] ∧ mw - M ≤ 0
      · exfalso; apply h0
        have hlen0 : ds.length - M.toNat = 0 := by
          have := congrArg List.length hstop.1; rw [hlen'] at this; simpa using this
        constructor <;> omega
      rw [if_neg hstop]
      have hML : M = l0 := by
        apply Classical.byContradiction; intro hne
        have hlt : M < l0 := by omega
        apply hstop
        have hm : M = max (max (ds.length : Int) mw) 1 := by omega
        have hlen0 : ds.length - M.toNat = 0 := by omega
        refine ⟨by rw [hlen0]; simp, by omega⟩
      subst hML
      apply ih f it' _ _ _ L _ hk' hL
      · refine ⟨hpos', ?_⟩
        rcases Nat.eq_zero_or_pos k with hk0 | hk0
        · left; exact hk0
        · right
          intro ⟨h1, h2⟩
          apply h0
          rw [hlen'] at h1
          constructor <;> omega
      · rw [hlen']
        have : ¬ (ds.length - M.toNat = 0 ∧ mw - M ≤ 0) := by
          intro ⟨a, b⟩; apply hstop; refine ⟨?_, b⟩
          rw [a]; simp
        omega

/-- For every grouping, separator, digit string and `min_width`: a grouping `_group_lengths`
refuses raises its error. Otherwise, when the loop reaches a grouping element `<= 0`
(`Reaches`: every element before it positive and the groups they cut leaving digits or width
over, so the `break` at :6424 was not taken), `ValueError('group length should be positive')` is
raised; an element after the `break` is never looked at (digits '12' under [3, 0, 0] give '12').
And the result is either that error at such an element, or the separator joining non-empty
groups meeting `LoopSpec` (the docstring's promises: the digits zero-padded as little as needed
to reach `min_width`, every group but the leftmost of its grouping length, no separator in
front). It never runs out of loop fuel. -/
def InsertThousandsSepExact : Prop :=
  ∀ (cm : Int) (digits : List Nat) (spec : FSpec) (mw : Int),
    match groupLengths cm spec.grouping with
    | .error e => insertThousandsSep cm digits spec mw = .error e
    | .ok it =>
      ((∃ k L, it.nth k = some L ∧ L ≤ 0 ∧ Reaches spec.thousandsSep it digits mw k) →
        insertThousandsSep cm digits spec mw = .error groupLenErr) ∧
      ((∃ gs, insertThousandsSep cm digits spec mw = .ok (spec.thousandsSep.intercalate gs.reverse) ∧
        LoopSpec spec.thousandsSep it digits mw gs ∧ ∀ g ∈ gs, g ≠ []) ∨
      (insertThousandsSep cm digits spec mw = .error groupLenErr ∧
        ∃ k L, it.nth k = some L ∧ L ≤ 0 ∧ Reaches spec.thousandsSep it digits mw k))

theorem insertThousandsSepExact_proven : InsertThousandsSepExact := by
  intro cm digits spec mw
  unfold insertThousandsSep
  cases hg : groupLengths cm spec.grouping with
  | error e => rfl
  | ok it =>
    simp only [bind, Except.bind]
    refine ⟨fun ⟨k, L, h1, h2, h3⟩ => ?_, ?_⟩
    · rw [itsLoop_reach_err spec.thousandsSep k _ it digits mw [] L (by simp [itsFuel]) h1 h2 h3]
    rcases itsLoop_spec spec.thousandsSep (itsFuel digits mw) it digits mw [] (by simp [itsFuel])
      with ⟨gs, h1, h2⟩ | ⟨h1, h2⟩
    · left
      refine ⟨gs, by rw [h1]; simp [pure, Except.pure], h2, ?_⟩
      have := itsLoop_nonempty spec.thousandsSep _ it digits mw [] _ h1 (by simp)
      simpa using this
    · right; exact ⟨by rw [h1], h2⟩

end PyLean.Decimal

namespace PyLean.Decimal

open PyLean

/-! ## `_format_number` and `_format_sign` -/

theorem chunks3_facts : ∀ (l : List Nat), (chunks3 l).flatten = l ∧
    (∀ c ∈ (chunks3 l).dropLast, c.length = 3) ∧ (∀ c ∈ (chunks3 l).getLast?, 1 ≤ c.length ∧ c.length ≤ 3)
  | a :: b :: c :: d :: r => by
    obtain ⟨h1, h2, h3⟩ := chunks3_facts (d :: r)
    have hne : chunks3 (d :: r) ≠ [] := by
      intro h; rw [h] at h1; simp at h1
    refine ⟨by simp [chunks3, h1], ?_, ?_⟩
    · simp only [chunks3]
      rw [List.dropLast_cons_of_ne_nil hne]
      intro x hx; simp at hx; rcases hx with rfl | hx; rfl; exact h2 x hx
    · simp only [chunks3]
      cases hc : chunks3 (d :: r) with
      | nil => exact absurd hc hne
      | cons y ys => rw [List.getLast?_cons_cons]; rw [hc] at h3; exact h3
  | [] => by simp [chunks3]
  | [a] => by simp [chunks3]
  | [a, b] => by simp [chunks3]
  | [a, b, c] => by simp [chunks3]

/-- The sign `_format_sign` gives, as the format-spec documentation describes the sign option:
`-` for a negative value; otherwise `+` under `'+'`, a space under `' '`, nothing under `'-'`. -/
def docSign (neg : Bool) (sign : Nat) : List Nat :=
  if neg then [cp '-'] else if sign = cp '+' then [cp '+'] else if sign = cp ' ' then [cp ' '] else []

/-- For every sign, digit strings, exponent and spec: `_format_number` puts together, from the
documented pieces, the sign of `docSign`; the fraction digits split into threes from the point
by the fractional separator (`chunks3_facts`); the decimal point when there is a fraction or `#`;
for a nonzero exponent or type `e`/`E`, the exponent letter (`E` for `E`/`G`, `e` for `e`/`g`)
and the signed exponent; `%` for type `%`; the integer digits through `_insert_thousands_sep`
with, under the `0` flag, the width left after the sign and the rest; and the alignment of
`_format_align`. The failures, in source order: a type of `None` raises, with exponent 0, the `in`
`TypeError` (`exp != 0 or ...` short-circuits, so a nonzero exponent skips the `in`) and,
with a nonzero exponent, `KeyError(None)` from the exponent-letter dict; an exponent part for any other type (`f`, `F`, `%`) raises `KeyError`; an exponent of more than 4300
digits raises the int/str-limit `ValueError`. -/
def FormatNumberExact : Prop :=
  ∀ (cm : Int) (neg : Bool) (ip fp : List Nat) (exp : Int) (spec : FSpec),
    let sign := docSign neg spec.sign
    let frac := if fp ≠ [] ∧ spec.fracSep ≠ [] then spec.fracSep.intercalate (chunks3 fp) else fp
    let frac := if frac ≠ [] ∨ spec.alt then spec.decimalPoint ++ frac else frac
    let addPct (F : List Nat) := if spec.type = some (cp '%') then F ++ [cp '%'] else F
    let finish (F : List Nat) : Py (List Nat) := do
      let I ← insertThousandsSep cm ip spec
        (if spec.zeropad then (spec.minimumwidth : Int) - F.length - sign.length else 0)
      formatAlign sign (I ++ F) spec
    formatSign neg spec = sign ∧
    formatNumber cm neg ip fp exp spec =
      match spec.type with
      | none =>
        if exp = 0 then .error (.typeError "'in <string>' requires string as left operand, not NoneType")
        else .error (.keyError "None")
      | some t =>
        if exp ≠ 0 ∨ t = cp 'e' ∨ t = cp 'E' then
          if t = cp 'E' ∨ t = cp 'G' ∨ t = cp 'e' ∨ t = cp 'g' then
            if maxStrDigits < numDigits exp.natAbs then .error (.valueError limitToStrMsg)
            else finish (addPct (frac ++ ((if t = cp 'E' ∨ t = cp 'G' then cp 'E' else cp 'e') ::
              (fmtSigned exp).map Char.toNat)))
          else .error (.keyError (cpsString [cp '\'', t, cp '\'']))
        else finish (addPct frac)

theorem formatSign_doc (neg : Bool) (spec : FSpec) : formatSign neg spec = docSign neg spec.sign := by
  unfold formatSign docSign
  cases neg
  · by_cases h1 : spec.sign = cp '+'
    · simp [h1]
    · by_cases h2 : spec.sign = cp ' '
      · simp [h2]
      · simp [h1, h2]
  · rfl

theorem eE_toList : "eE".toList = ['e', 'E'] := by decide

theorem formatNumberExact_proven : FormatNumberExact := by
  intro cm neg ip fp exp spec
  refine ⟨formatSign_doc neg spec, ?_⟩
  unfold formatNumber
  rw [formatSign_doc]
  rcases ht : spec.type with _ | t
  · by_cases h0 : exp = 0
    · simp [expOrE, typeIn, bind, Except.bind, h0]
    · simp [expOrE, typeIn, bind, Except.bind, h0, pure, Except.pure]; rfl
  · have hE0 : (typeIn (some t) "eE") = .ok (decide (t = cp 'e' ∨ t = cp 'E')) := by
      simp only [typeIn, eE_toList, List.any_cons, List.any_nil, Bool.or_false]
      by_cases h1 : t = cp 'e'
      · subst h1; decide
      · by_cases h2 : t = cp 'E'
        · subst h2; decide
        · simp [h1, h2, beq_iff_eq, Ne.symm h1, Ne.symm h2]
    have hE : expOrE exp (some t) =
        .ok (decide (exp ≠ 0 ∨ t = cp 'e' ∨ t = cp 'E')) := by
      by_cases h0 : exp = 0
      · simp [expOrE, h0, hE0]
      · simp [expOrE, h0]
    simp only [hE, bind, Except.bind]
    by_cases hx : exp ≠ 0 ∨ t = cp 'e' ∨ t = cp 'E'
    · have hx' : decide (exp ≠ 0 ∨ t = cp 'e' ∨ t = cp 'E') = true := by simpa using hx
      rw [if_pos hx', if_pos hx]
      by_cases hk1 : t = cp 'E' ∨ t = cp 'G'
      · have hk : t = cp 'E' ∨ t = cp 'G' ∨ t = cp 'e' ∨ t = cp 'g' := by omega
        rw [if_pos hk, if_pos hk1]
        by_cases hl : maxStrDigits < numDigits exp.natAbs
        · rw [if_pos hl]; simp [pure, Except.pure, fmtExp, strLimit, hl, bind, Except.bind]
        · rw [if_neg hl]; simp only [pure, Except.pure, fmtExp, strLimit, gt_iff_lt, hl, if_false,
            bind, Except.bind]; (try rw [ht]); (try rw [if_pos hk1])
      · by_cases hk2 : t = cp 'e' ∨ t = cp 'g'
        · have hk : t = cp 'E' ∨ t = cp 'G' ∨ t = cp 'e' ∨ t = cp 'g' := by omega
          rw [if_pos hk, if_neg hk1, if_pos hk2]
          by_cases hl : maxStrDigits < numDigits exp.natAbs
          · rw [if_pos hl]; simp [pure, Except.pure, fmtExp, strLimit, hl, bind, Except.bind]
          · rw [if_neg hl]; simp only [pure, Except.pure, fmtExp, strLimit, gt_iff_lt, hl, if_false,
              bind, Except.bind]; (try rw [ht]); (try rw [if_neg hk1])
        · have hk : ¬ (t = cp 'E' ∨ t = cp 'G' ∨ t = cp 'e' ∨ t = cp 'g') := by omega
          rw [if_neg hk, if_neg hk1, if_neg hk2]; rfl
    · have hx' : ¬ decide (exp ≠ 0 ∨ t = cp 'e' ∨ t = cp 'E') = true := by simpa using hx
      rw [if_neg hx', if_neg hx]
      (try rw [ht]); rfl

/-! ## `Decimal.__format__` (open) -/

/-- `d` (already at exponent `-p`) in fixed point with `p` fraction digits. -/
def fixedSpell (r : Dec) (p : Nat) : List Nat :=
  match r with
  | .fin neg q _ =>
    let ds := intDigits q
    let s := List.replicate (p + 1 - ds.length) zeroCp ++ ds
    (if neg then [cp '-'] else []) ++ s.take (s.length - p) ++
      (if p = 0 then [] else cp '.' :: s.drop (s.length - p))
  | _ => []

/-- `format(d, '.<p>f')` is `d` rescaled to `-p` and written in fixed point. -/
def FormatFixedExact : Prop :=
  ∀ (neg : Bool) (c : Nat) (e : Int) (p : Nat) (caps : Bool) (rnd : Rounding) (lc : Lconv),
    p ≤ maxStrDigits →
    pyFormatOut 127 (.fin neg c e) (cp '.' :: intDigits p ++ [cp 'f']) caps rnd lc =
      (rescale (.fin neg c e) (-p) rnd).map (fixedSpell · p)

end PyLean.Decimal
