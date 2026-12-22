import PyLean.UnicodeObj.SrSub
import PyLean.UnicodeObj.SrApiProps
import PyLean.UnicodeObj.MethSliceProps

/-!
The whole-body theorem of `unicode_subscript` (`SrSub.lean`) against the documented reading of
`s[i]` and `s[i:j:k]` (Python reference, "Common Sequence Operations", notes 3-5: an index counts
from the end when negative; the slice with step `k` holds the items of index `i + n*k` for
`0 <= n < len(range(*slice(i, j, k).indices(len(s))))`, `k` not zero), which uses
`slice.indices` (`_PySlice_GetLongIndices`, unbounded ints) where the C code uses the saturating
`PySlice_Unpack` and `PySlice_AdjustIndices`: the two are compared, not assumed equal.
-/

namespace PyLean.UnicodeObj.SubRepr

open PyLean PyLean.UnicodeObj PyLean.UnicodeObj.CatFill PyLean.UnicodeObj.RepTab

/-! ## The documented reading -/

/-- A field of a slice object as `slice.indices` reads it: `None`, or the value of
`__index__` (its exception); `TypeError` without `__index__`. -/
def fieldOf (x : Arg) : Py (Option Int) :=
  match x with
  | .none => .ok none
  | x => if x.hasIndex then (numberIndex x).map some
    else .error (.typeError "slice indices must be integers or have an __index__ method")

/-- The fields of a slice object, the step first (and refused when zero), then start and stop. -/
def sliceFields (r : SliceObj) : Py RangeSlice.Slice :=
  match fieldOf r.step with
  | .error e => .error e
  | .ok c =>
    if c = some 0 then .error (.valueError "slice step cannot be zero")
    else match fieldOf r.start with
      | .error e => .error e
      | .ok a => match fieldOf r.stop with
        | .error e => .error e
        | .ok b => .ok ⟨a, b, c⟩

/-- The characters `s[i + n*k]` for `0 <= n < len(range(i, j, k))`, `(i, j, k)` being
`slice.indices(len(s))`. -/
def slicePick (s : Str) (sl : RangeSlice.Slice) : Str :=
  match RangeSlice.sliceIndices sl s.length with
  | .error _ => []
  | .ok (i, j, k) =>
    (List.range (RangeSlice.computeRangeLengthSlow i j k).toNat).map fun (m : Nat) =>
      s.getD (i + m * k).toNat 0

/-- The one-character string: the cached `LATIN1` singleton below 256, else a new string of the
character's kind. -/
def charSpec (c : Nat) : TRes := if c < 256 then .latin1 c else .fresh (kindOfMax c) [c]

/-- `s[item]` as documented, with the object: an index through `__index__` (its exception), out
of `Py_ssize_t` an `IndexError` naming the type, counted from the end when negative,
`IndexError('string index out of range')` outside `[-len, len)`, else the one-character string;
`TypeError` for an object without `__index__`; a slice as `slicePick`, returned as the empty
singleton when empty, as `s` itself for the whole string with step 1 (an exact `str`; a new exact
copy of a subclass instance), through the one-character singletons for other step-1 slices, and
as a new string of the canonical kind for any other step. -/
def subscriptSpec (id : Nat) (tp : String) (s : Str) : SubItem → Py TRes
  | .obj a =>
    if a.hasIndex then
      match numberIndex a with
      | .error e => .error e
      | .ok v =>
        if v < ssizeMin ∨ v > ssizeMax then
          .error (.indexError s!"cannot fit '{tp200 a.tpName}' into an index-sized integer")
        else if -(s.length : Int) ≤ v ∧ v < s.length then
          .ok (charSpec (s.getD (if v < 0 then v + s.length else v).toNat 0))
        else .error strIndexError
    else .error (.typeError s!"string indices must be integers, not '{tp200 a.tpName}'")
  | .slice r =>
    match sliceFields r with
    | .error e => .error e
    | .ok sl =>
      let v := slicePick s sl
      if v = [] then .ok .empty
      else if sl.step.getD 1 = 1 then
        if v.length = s.length then
          .ok (if tp = "str" then .same id else .fresh (canonicalKind s) s)
        else .ok (Jrs.strNew v)
      else .ok (.fresh (canonicalKind v) v)

/-- For every `str` (type invariant: code points up to U+10FFFF and a length `PyUnicode_New`
accepts for any kind, `newLimit`), identity, type and item, `unicode_subscript` is the documented
reading. -/
def SubscriptExact : Prop :=
  ∀ (id : Nat) (tp : String) (s : Str) (item : SubItem), Str.Valid s → (s.length : Int) ≤ newLimit →
    subscriptT id tp s item = subscriptSpec id tp s item

/-! ## `PySlice_Unpack` against `slice.indices`' reading of the fields -/

theorem sliceIndexNotNone_eq (x : Arg) (hx : x ≠ .none) : sliceIndexNotNone x =
    match fieldOf x with
    | .error e => .error e
    | .ok o => .ok (RangeSlice.clampSsize (o.getD 0)) := by
  cases x with
  | none => exact absurd rfl hx
  | int v =>
    show (if -(2 ^ 30) < v ∧ v < 2 ^ 30 then .ok v else asSsizeClamp (.int v)) = _
    by_cases h : -(2 ^ 30) < v ∧ v < 2 ^ 30
    · rw [if_pos h]
      show _ = Except.ok (RangeSlice.clampSsize v)
      unfold RangeSlice.clampSsize ssizeMin ssizeMax
      rw [if_neg (by omega), if_neg (by omega)]
    · rw [if_neg h]; rfl
  | str _ => rfl
  | tuple _ => rfl
  | index tp r => cases r <;> rfl
  | other _ => rfl

theorem sIdx_eq (x : Arg) (d : Int) : sIdx x d =
    match fieldOf x with
    | .error e => .error e
    | .ok none => .ok d
    | .ok (some v) => .ok (RangeSlice.clampSsize v) := by
  cases x with
  | none => rfl
  | int v =>
    show sliceIndexNotNone (.int v) = _
    rw [sliceIndexNotNone_eq _ (by intro h; cases h)]; rfl
  | str _ => rfl
  | tuple _ => rfl
  | index tp r =>
    show sliceIndexNotNone (.index tp r) = _
    rw [sliceIndexNotNone_eq _ (by intro h; cases h)]
    cases r <;> rfl
  | other _ => rfl

theorem fieldOf_ne_none (x : Arg) (v : Option Int) (h : fieldOf x = .ok v) (hx : x ≠ .none) :
    v ≠ none := by
  cases x with
  | none => exact absurd rfl hx
  | int n => cases h; simp
  | index tp r => cases r <;> cases h; simp
  | str _ => cases h
  | tuple _ => cases h
  | other _ => cases h

theorem sStep_eq (x : Arg) : sStep x =
    match fieldOf x with
    | .error e => .error e
    | .ok none => .ok 1
    | .ok (some v) =>
      if RangeSlice.clampSsize v = 0 then .error stepZero
      else .ok (if RangeSlice.clampSsize v < -ssizeMax then -ssizeMax else RangeSlice.clampSsize v) := by
  by_cases hx : x = .none
  · subst hx; rfl
  · have e : sStep x = match sliceIndexNotNone x with
        | .error e => .error e
        | .ok st => if st = 0 then .error stepZero else .ok (if st < -ssizeMax then -ssizeMax else st) := by
      cases x <;> first | exact absurd rfl hx | rfl
    rw [e, sliceIndexNotNone_eq x hx]
    cases h : fieldOf x with
    | error e => rfl
    | ok o =>
      cases o with
      | none => exact absurd rfl (fieldOf_ne_none x none h hx)
      | some v => rfl

theorem clampSsize_zero (v : Int) : RangeSlice.clampSsize v = 0 ↔ v = 0 := by
  unfold RangeSlice.clampSsize ssizeMin ssizeMax
  split <;> (try split) <;> omega

/-- `PySlice_Unpack` reads the fields as `slice.indices` does, and saturates them. -/
theorem unpackObj_fields (r : SliceObj) : sliceUnpackT r =
    match sliceFields r with
    | .error e => .error e
    | .ok sl => RangeSlice.sliceUnpack sl := by
  unfold sliceUnpackT
  rw [sStep_eq]
  simp only [sIdx_eq]
  unfold sliceFields
  cases h1 : fieldOf r.step with
  | error e => rfl
  | ok c =>
    cases h2 : fieldOf r.start with
    | error e2 =>
      cases c with
      | none => rfl
      | some v => by_cases hv : v = 0 <;> simp [hv, clampSsize_zero, stepZero]
    | ok a =>
      cases h3 : fieldOf r.stop with
      | error e3 =>
        cases c with
        | none => cases a <;> rfl
        | some v => by_cases hv : v = 0 <;> cases a <;> simp [hv, clampSsize_zero, stepZero]
      | ok b =>
        cases c with
        | none => cases a <;> cases b <;> rfl
        | some v =>
          by_cases hv : v = 0
          · simp [hv, clampSsize_zero, stepZero]
          · have hc : RangeSlice.clampSsize v ≠ 0 := fun h => hv ((clampSsize_zero v).1 h)
            cases a <;> cases b <;>
              simp [RangeSlice.sliceUnpack, hc, hv, bind, Except.bind, pure, Except.pure]

/-! ## The whole body -/

theorem sliceFields_step {r : SliceObj} {sl : RangeSlice.Slice} (h : sliceFields r = .ok sl) :
    sl.step ≠ some 0 := by
  unfold sliceFields at h
  cases h1 : fieldOf r.step with
  | error e => rw [h1] at h; cases h
  | ok c =>
    rw [h1] at h
    simp only at h
    by_cases hc : c = some 0
    · rw [if_pos hc] at h; cases h
    · rw [if_neg hc] at h
      cases h2 : fieldOf r.start with
      | error e => rw [h2] at h; cases h
      | ok a =>
        rw [h2] at h
        cases h3 : fieldOf r.stop with
        | error e => rw [h3] at h; cases h
        | ok b => rw [h3] at h; cases h; exact hc

theorem getD_mem (s : Str) (p : Int) (h0 : 0 ≤ p) (h1 : p < s.length) : s.getD p.toNat 0 ∈ s := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
  exact List.getElem_mem _

theorem dropTake_eq (s : Str) (a L : Int) (ha : 0 ≤ a) (hL : 0 ≤ L) (h : a + L ≤ s.length) :
    (s.drop a.toNat).take L.toNat =
      ((List.range L.toNat).map fun (i : Nat) => a + (i : Int)).map fun p => s.getD p.toNat 0 := by
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, List.length_map, List.length_range]; omega
  · intro i h1 h2
    simp only [List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp at h1; omega)]
    simp only [Option.getD_some]
    congr 1
    omega

theorem kindOfMax_canonical_maxChar (s : Str) : kindOfMax (canonicalKind s).maxChar = canonicalKind s := by
  cases canonicalKind s <;> decide

theorem canonical_maxChar_le (s : Str) : (canonicalKind s).maxChar ≤ 0x10FFFF := by
  cases canonicalKind s <;> decide

theorem resultUnchanged_ok (id : Nat) (tp : String) (s : Str) (hne : s ≠ [])
    (hlim : (s.length : Int) ≤ newLimit) :
    resultUnchanged id tp s true = .ok (if tp = "str" then .same id else .fresh (canonicalKind s) s) := by
  unfold resultUnchanged
  by_cases ht : tp = "str"
  · rw [if_pos ht, if_pos ht]
  · rw [if_neg ht, if_neg ht]
    unfold unicodeCopyT maxCharValue
    rw [newObj_ok _ _ (canonical_maxChar_le s) hlim]
    have hl : s.length ≠ 0 := by intro h; exact hne (List.length_eq_zero_iff.1 h)
    simp only [bind, Except.bind, pure, Except.pure, newRes, hne, if_false, newKind, hl,
      maxCharValue, kindOfMax_canonical_maxChar]

theorem clampStep_one (c : Int) : RangeSlice.clampStep c = 1 ↔ c = 1 := by
  unfold RangeSlice.clampStep RangeSlice.clampSsize ssizeMin ssizeMax
  split <;> (try split) <;> (try split) <;> omega

theorem len_le (a b c n L : Int) (hn : 0 ≤ n) (hc : c ≠ 0) (hL : RangeSlice.IsLen a b c L)
    (hb : ∀ k, 0 ≤ k → k < L → 0 ≤ a + k * c ∧ a + k * c < n) : L ≤ n := by
  by_cases h0 : L ≤ 0
  · omega
  · have e0 := hb 0 (by omega) (by omega)
    have e1 := hb (L - 1) (by omega) (by omega)
    simp only [Int.zero_mul, Int.add_zero] at e0
    by_cases hp : 0 < c
    · have := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ c by omega) (show 0 ≤ L - 1 by omega)
      rw [Int.mul_one] at this
      omega
    · have := Int.mul_le_mul_of_nonneg_left (show c ≤ -1 by omega) (show 0 ≤ L - 1 by omega)
      omega

theorem sliceMaxChar_le (src sub : Str) (hv : Str.Valid sub) : sliceMaxChar src sub ≤ 0x10FFFF := by
  unfold sliceMaxChar
  split
  · omega
  · rcases sliceMaxLoop_spec (kindMaxcharLimit (canonicalKind src)) sub 0 with h | ⟨_, h⟩
    · rw [h]; exact foldl_max_le _ _ _ (Nat.zero_le _) hv
    · exact hv _ h

theorem slice_case (id : Nat) (tp : String) (s : Str) (r : SliceObj) (hv : Str.Valid s)
    (hlim : (s.length : Int) ≤ newLimit) :
    subscriptT id tp s (.slice r) = subscriptSpec id tp s (.slice r) := by
  have hlim' : newLimit < ssizeMax := by decide
  simp only [subscriptT, subscriptSpec]
  rw [unpackObj_fields]
  cases hf : sliceFields r with
  | error e => rfl
  | ok sl =>
    have h0 := sliceFields_step hf
    simp only
    obtain ⟨st, sp, k, hu, hk⟩ : ∃ st sp k, RangeSlice.sliceUnpack sl = .ok (st, sp, k) ∧
        k = RangeSlice.clampStep (sl.step.getD 1) := ⟨_, _, _, RangeSlice.sliceUnpack_eq sl h0, rfl⟩
    rw [hu]
    simp only
    obtain ⟨a, b, c, L, hidx, hL, hpos⟩ :=
      RangeSlice.listSliceIndices_proven sl s.length (by omega) (by omega) h0
    obtain ⟨a2, b2, c2, hidx2, hc2, hbnd⟩ := RangeSlice.indicesInBounds_proven sl s.length (by omega) h0
    rw [hidx] at hidx2
    simp only [Except.ok.injEq, Prod.mk.injEq] at hidx2
    obtain ⟨rfl, rfl, rfl⟩ := hidx2
    have hc0 : c ≠ 0 := by rw [hc2]; exact RangeSlice.step_getD_ne h0
    have hbnd' := hbnd L hL
    have hLs : L = RangeSlice.computeRangeLengthSlow a b c :=
      RangeSlice.isLen_unique hL (RangeSlice.slow_isLen a b c hc0)
    have hLn := len_le a b c s.length L (by omega) hc0 hL hbnd'
    -- the positions and the characters the documented reading takes
    generalize hP : (List.range L.toNat).map (fun (k : Nat) => a + (k : Int) * c) = P at hpos
    have hPmem : ∀ p ∈ P, 0 ≤ p ∧ p < s.length := by
      intro p hp
      rw [← hP] at hp
      simp only [List.mem_map, List.mem_range] at hp
      obtain ⟨k, hk, rfl⟩ := hp
      exact hbnd' k (by omega) (by omega)
    have hpick : slicePick s sl = P.map fun p => s.getD p.toNat 0 := by
      unfold slicePick
      rw [hidx]
      simp only
      rw [← hLs, ← hP, List.map_map]
      rfl
    have hPlen : P.length = L.toNat := by rw [← hP]; simp
    have hvmem : ∀ x ∈ P.map (fun p => s.getD p.toNat 0), x ∈ s := by
      intro x hx
      simp only [List.mem_map] at hx
      obtain ⟨p, hp, rfl⟩ := hx
      exact getD_mem s p (hPmem p hp).1 (hPmem p hp).2
    have hvv : Str.Valid (P.map fun p => s.getD p.toNat 0) := fun x hx => hv x (hvmem x hx)
    rw [hpick]
    -- the C path
    unfold RangeSlice.listSlicePositions at hpos
    rw [hu] at hpos
    simp only [bind, Except.bind, pure, Except.pure] at hpos
    have hk1 : k = 1 ↔ c = 1 := by rw [hk, hc2]; exact clampStep_one _
    rw [← hc2]
    generalize hadj : RangeSlice.adjustIndices (s.length : Int) st sp k = adj at hpos ⊢
    obtain ⟨a', b', L'⟩ := adj
    try simp only at hpos ⊢
    by_cases hle : L' ≤ 0
    · rw [if_pos hle] at hpos ⊢
      simp only [Except.ok.injEq] at hpos
      rw [← hpos]
      rfl
    · rw [if_neg hle] at hpos ⊢
      by_cases hone : k = 1
      · have hc1 : c = 1 := hk1.1 hone
        subst hone
        have hs1 := adjust_step1 s.length st sp (by omega)
        rw [hadj] at hs1
        simp only at hs1
        obtain ⟨ha0, han, hb0, hbn, hlen⟩ := hs1
        have hab : a' < b' := by
          by_cases h : a' < b'
          · exact h
          · rw [if_neg h] at hlen; omega
        rw [if_pos hab] at hlen
        rw [if_pos rfl] at hpos
        simp only [Except.ok.injEq] at hpos
        rw [← hlen] at hpos
        have hne : P.map (fun p => s.getD p.toNat 0) ≠ [] := by
          intro h
          have := congrArg List.length h
          simp only [List.length_map, List.length_nil, ← hpos, List.length_range] at this
          omega
        rw [if_neg hne, if_pos hc1]
        have hvl : (P.map fun p => s.getD p.toNat 0).length = L'.toNat := by
          rw [← hpos]; simp
        by_cases hwhole : a' = 0 ∧ L' = s.length
        · rw [if_pos ⟨hwhole.1, rfl, hwhole.2⟩, hvl, if_pos (by omega)]
          have hsne : s ≠ [] := by intro h; rw [h] at hwhole; simp at hwhole; omega
          exact resultUnchanged_ok id tp s hsne hlim
        · rw [if_neg (by omega), if_pos rfl, hvl, if_neg (by omega)]
          unfold substringT
          simp only
          rw [show min (a' + L') (s.length : Int) = a' + L' by omega]
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          rw [show a' + L' - a' = L' by omega, dropTake_eq s a' L' ha0 (by omega) (by omega), hpos]
      · have hc1 : c ≠ 1 := fun h => hone (hk1.2 h)
        rw [if_neg hone] at hpos
        simp only [Except.ok.injEq] at hpos
        have hLL : L'.toNat = L.toNat := by
          have := congrArg List.length hpos
          simp only [List.length_map, List.length_range] at this
          omega
        have hne : P.map (fun p => s.getD p.toNat 0) ≠ [] := by
          intro h
          have := congrArg List.length h
          simp only [List.length_map, List.length_nil, ← hpos, List.length_range] at this
          omega
        rw [if_neg hne, if_neg hc1, if_neg (by omega), if_neg hone]
        try simp only
        rw [hpos]
        rw [newObj_ok _ _ (sliceMaxChar_le s _ hvv) (by rw [hLL]; omega)]
        simp only [newKind, show L'.toNat ≠ 0 by omega, if_false]
        rw [sliceKind_proven s _ hv hne hvmem, copyUnits_id]
        intro x hx
        have h1 := foldl_max_mem _ 0 x hx
        have h2 : maxCharOf (P.map fun p => s.getD p.toNat 0) ≤ 0x10FFFF :=
          foldl_max_le _ _ _ (Nat.zero_le _) hvv
        exact Nat.le_trans h1 (kindOfMax_maxChar _ h2)

theorem obj_case (id : Nat) (tp : String) (s : Str) (a : Arg) (hv : Str.Valid s) :
    subscriptT id tp s (.obj a) = subscriptSpec id tp s (.obj a) := by
  simp only [subscriptT, subscriptSpec]
  unfold asSsizeIdx
  by_cases hi : a.hasIndex = true
  · rw [if_pos hi, if_pos hi]
    cases numberIndex a with
    | error e => rfl
    | ok v =>
      simp only
      by_cases hr : v < ssizeMin ∨ v > ssizeMax
      · rw [if_pos hr, if_pos hr]
      · rw [if_neg hr, if_neg hr]
        simp only
        unfold getitemT
        by_cases hin : -(s.length : Int) ≤ v ∧ v < s.length
        · rw [if_neg (by split <;> omega), if_pos hin]
          rw [unicodeCharT_ok _ (hv _ (getD_mem s _ (by split <;> omega) (by split <;> omega)))]
          rfl
        · rw [if_pos (by split <;> omega), if_neg hin]
  · rw [if_neg hi, if_neg hi]

theorem subscriptExact_proven : SubscriptExact := by
  intro id tp s item hv hlim
  cases item with
  | obj a => exact obj_case id tp s a hv
  | slice r => exact slice_case id tp s r hv hlim

end PyLean.UnicodeObj.SubRepr
