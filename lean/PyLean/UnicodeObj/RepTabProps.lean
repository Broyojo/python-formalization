import PyLean.UnicodeObj.RepTab
import PyLean.UnicodeObj.ConcatFillProps
import PyLean.UnicodeObj.MethPartition

/-!
Properties of `unicode_repeat`, `unicode_expandtabs_impl`, `unicode_str`, `unicode_getnewargs`
and `unicode_sizeof_impl` (model in `RepTab.lean`).
-/

namespace PyLean.UnicodeObj.RepTab

open PyLean PyLean.UnicodeObj PyLean.UnicodeObj.CatFill

/-! ## `PyUnicode_New` for the kind of a string -/

/-- The size limit of `PyUnicode_New(size, maxchar)` for the kind `k` it picks,
unicodeobject.c:1325-1326: `size <= (PY_SSIZE_T_MAX - struct_size) / char_size - 1`, with
`struct_size` 40 for ASCII and 56 for the other kinds. -/
def newFits (n : Int) (k : Kind) : Bool :=
  decide (n ≤ (ssizeMax - (if k = .ascii then 40 else 56)) / k.width - 1)

theorem newSizes_kind (k : Kind) :
    newSizes k.maxChar = ((k.width : Int), if k = .ascii then 40 else 56) := by
  cases k <;> rfl

theorem pnew_eq (k : Kind) (n : Nat) :
    pyUnicodeNew n k.maxChar = if n = 0 ∨ newFits n k then .ok () else .error memoryError := by
  by_cases h0 : n = 0
  · subst h0; simp [pyUnicodeNew]
  · have hn : ¬ ((n : Int) = 0) := by omega
    unfold pyUnicodeNew
    rw [if_neg hn, newSizes_kind]
    have hm : ¬ (k.maxChar ≥ 65536 ∧ k.maxChar > maxUnicode) := by
      cases k <;> simp [Kind.maxChar, maxUnicode]
    simp only []
    rw [if_neg hm, if_neg (show ¬ ((n : Int) < 0) by omega)]
    by_cases hf : (n : Int) ≤ (ssizeMax - (if k = .ascii then 40 else 56)) / k.width - 1
    · have h : newFits n k = true := by simp [newFits, hf]
      rw [if_pos (Or.inr h), if_neg (Int.not_lt.mpr hf)]
    · have h : newFits n k = false := by simp [newFits, hf]
      rw [if_pos (Int.not_le.mp hf), if_neg (fun hc => hc.elim h0 (fun e => by rw [h] at e; cases e))]

theorem kindOfMax_kind (k : Kind) : kindOfMax k.maxChar = k := by cases k <;> rfl

theorem newObj_kind_eq (k : Kind) (n : Nat) (ok : Bool) :
    newObj n k.maxChar ok =
      if n = 0 then .ok .ascii
      else if ok ∧ newFits n k then .ok k else .error memoryError := by
  unfold newObj
  rw [pnew_eq]
  by_cases h0 : n = 0
  · subst h0; simp [bind, Except.bind, pure, Except.pure, newKind]
  · by_cases hf : newFits n k <;> cases ok <;>
      simp [h0, hf, bind, Except.bind, pure, Except.pure, newKind, kindOfMax_kind, throw,
        throwThe, MonadExceptOf.throw]

theorem maxCharValue_eq (s : Str) : maxCharValue s = (canonicalKind s).maxChar := rfl

/-- The units of a valid string fit its canonical kind. -/
theorem unit_lt (s : Str) (hv : Str.Valid s) :
    ∀ c ∈ s, c < 256 ^ (canonicalKind s).width := by
  intro c hc
  have h1 := Nat.le_trans (foldl_max_mem s 0 c hc) (maxChar_kind s hv)
  have h2 := maxChar_lt (canonicalKind s)
  rw [show 256 = 2 ^ 8 from rfl, ← Nat.pow_mul]
  unfold maxCharOf at h1
  omega

theorem width_pos (k : Kind) : 1 ≤ k.width := by cases k <;> decide

/-! ## `_PyBytes_Repeat` -/

/-- `k` copies of `src`, one after the other. -/
def rep {α : Type} (k : Nat) (src : List α) : List α := (List.replicate k src).flatten

theorem rep_length {α : Type} (k : Nat) (src : List α) : (rep k src).length = k * src.length := by
  induction k with
  | zero => simp [rep]
  | succ k ih =>
    simp only [rep, List.replicate_succ, List.flatten_cons, List.length_append] at *
    rw [ih, Nat.succ_mul]; omega

theorem rep_add {α : Type} (a b : Nat) (src : List α) : rep a src ++ rep b src = rep (a + b) src := by
  simp only [rep]
  rw [← List.flatten_append, List.replicate_append_replicate]

theorem rep_take {α : Type} (src : List α) :
    ∀ (m j : Nat), m ≤ j → (rep j src).take (m * src.length) = rep m src := by
  intro m
  induction m with
  | zero => intro j _; simp [rep]
  | succ m ih =>
    intro j hj
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    simp only [rep, List.replicate_succ, List.flatten_cons] at *
    rw [List.take_append, Nat.succ_mul, List.take_of_length_le (by omega),
      show m * src.length + src.length - src.length = m * src.length by omega, ih j' (by omega)]

theorem repeatLoop_eq {α : Type} (src : List α) (hs : 1 ≤ src.length) (k : Nat) :
    ∀ (fuel j : Nat), 1 ≤ j → j ≤ k → k - j ≤ fuel →
      repeatLoop (k * src.length) fuel (rep j src) = rep k src := by
  intro fuel
  induction fuel with
  | zero =>
    intro j _ hjk hf
    have : j = k := by omega
    subst this; simp [repeatLoop]
  | succ f ih =>
    intro j hj hjk hf
    rw [repeatLoop, rep_length]
    by_cases hlt : j * src.length < k * src.length
    · rw [if_pos hlt]
      have hjk' : j < k := Nat.lt_of_mul_lt_mul_right hlt
      dsimp only
      have hmin : min (j * src.length) (k * src.length - j * src.length) =
          min j (k - j) * src.length := by
        rw [← Nat.sub_mul]
        rcases Nat.le_total j (k - j) with h | h
        · rw [Nat.min_eq_left h, Nat.min_eq_left (Nat.mul_le_mul_right _ h)]
        · rw [Nat.min_eq_right h, Nat.min_eq_right (Nat.mul_le_mul_right _ h)]
      rw [hmin, rep_take src _ j (Nat.min_le_left _ _), rep_add]
      exact ih _ (by omega) (by omega) (by omega)
    · rw [if_neg hlt]
      have : j = k := by
        rcases Nat.lt_or_ge j k with h | h
        · exact absurd (Nat.mul_lt_mul_of_pos_right h (by omega)) hlt
        · omega
      subst this; rfl

theorem bytesRepeat_eq {α : Type} (src : List α) (hs : src.length ≠ 1) (k : Nat) :
    bytesRepeat (k * src.length) src = rep k src := by
  unfold bytesRepeat
  by_cases h0 : k * src.length = 0
  · rw [if_pos h0]
    rcases Nat.mul_eq_zero.1 h0 with h | h
    · subst h; rfl
    · rw [List.eq_nil_of_length_eq_zero h]; simp [rep]
  · rw [if_neg h0]
    have hk : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · subst h; simp at h0
      · exact h
    have hl : 2 ≤ src.length := by
      rcases Nat.lt_or_ge src.length 2 with h | h
      · have : src.length ≠ 0 := fun h' => h0 (by rw [h']; simp)
        omega
      · exact h
    split
    · rename_i b; simp at hs
    · have hkl := Nat.le_mul_of_pos_right k (show 0 < src.length by omega)
      have := repeatLoop_eq src (by omega) k (k * src.length) 1 (Nat.le_refl _) hk (by omega)
      simpa [rep] using this

/-! ## Little-endian units -/

theorem leBytes_length (w c : Nat) : (leBytes w c).length = w := by
  induction w generalizing c with
  | zero => rfl
  | succ w ih => simp [leBytes, ih]

theorem leVal_leBytes (w c : Nat) : leVal (leBytes w c) = c % 256 ^ w := by
  induction w generalizing c with
  | zero => simp [leBytes, leVal, Nat.mod_one]
  | succ w ih =>
    simp only [leBytes, leVal, ih, Nat.pow_succ]
    rw [Nat.mul_comm (256 ^ w) 256, Nat.mod_mul]

theorem toLE_length (w : Nat) (s : Str) : (toLE w s).length = s.length * w := by
  induction s with
  | nil => simp [toLE]
  | cons c cs ih =>
    simp only [toLE, List.flatMap_cons, List.length_append, leBytes_length] at *
    rw [ih, List.length_cons, Nat.succ_mul]; omega

theorem fromLE_cons (w : Nat) (hw : 1 ≤ w) (b rest : List Nat) (hb : b.length = w) :
    fromLE w (b ++ rest) = leVal b :: fromLE w rest := by
  unfold fromLE
  rw [List.length_append, hb, show (w + rest.length) / w = rest.length / w + 1 by
    rw [Nat.add_comm, Nat.add_div_right _ (by omega)], List.range_succ_eq_map]
  simp only [List.map_cons, List.map_map, Nat.zero_mul, List.drop_zero]
  congr 1
  · rw [List.take_append, ← hb, List.take_length, Nat.sub_self, List.take_zero, List.append_nil]
  · apply List.map_congr_left
    intro i _
    simp only [Function.comp, Nat.succ_mul]
    rw [Nat.add_comm (i * w) w, ← List.drop_drop, List.drop_append_of_le_length (by omega),
      ← hb, List.drop_length, List.nil_append]

theorem fromLE_toLE (w : Nat) (hw : 1 ≤ w) (s : Str) (h : ∀ c ∈ s, c < 256 ^ w) :
    fromLE w (toLE w s) = s := by
  induction s with
  | nil => simp [toLE, fromLE]
  | cons c cs ih =>
    have e : toLE w (c :: cs) = leBytes w c ++ toLE w cs := by simp [toLE]
    rw [e, fromLE_cons w hw _ _ (leBytes_length w c), leVal_leBytes,
      Nat.mod_eq_of_lt (h c List.mem_cons_self), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem toLE_rep (w : Nat) (s : Str) (k : Nat) : toLE w (rep k s) = rep k (toLE w s) := by
  induction k with
  | zero => simp [rep, toLE]
  | succ k ih =>
    simp only [rep, List.replicate_succ, List.flatten_cons, toLE, List.flatMap_append] at *
    rw [ih]

theorem rep_singleton {α : Type} (k : Nat) (c : α) : rep k [c] = List.replicate k c := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [rep, List.replicate_succ, List.flatten_cons] at *; rw [ih]; rfl

theorem rep_valid (k : Nat) (s : Str) (hv : Str.Valid s) : ∀ c ∈ rep k s, c ∈ s := by
  intro c hc
  simp only [rep, List.mem_flatten, List.mem_replicate] at hc
  obtain ⟨l, ⟨_, rfl⟩, hl⟩ := hc
  exact hl

/-! ## `unicode_repeat` -/

/-- **`unicode_repeat` is `len` copies of the string, in its kind.** For every `str` argument
(identity `id`, type `tp`, code points `s`, valid) and every `Py_ssize_t` count `len` (the type of
the C parameter) and both outcomes of `PyObject_Malloc`:
* `len < 1` gives the empty-string singleton;
* `len = 1` gives the argument itself when it is an exact `str`, else a new exact `str` copy of
  its canonical kind (the empty singleton for `''`), or `MemoryError`;
* otherwise `OverflowError("repeated string is too long")` exactly when `len * len(s)` exceeds
  `PY_SSIZE_T_MAX`; else the empty singleton for `''`; else a new exact `str` of `s`'s canonical
  kind holding `len` copies of `s`, unless `PyUnicode_New` refuses the size or the allocation
  fails (`MemoryError`).

So both copy paths (the one-character fill, with its casts to the unit type, and the doubling
`memcpy` of `_PyBytes_Repeat` over the bytes) produce the repetition; wrong functions this
rejects: returning a copy for `len = 1` (`'ab' * 1 is 'ab'`), a fill that loses bits of a wide
character (`'\U0001f600' * 3`), a doubling that stops one copy short (`'ab' * 3 == 'ababab'`), an
overflow test with `>=` (`len * len(s) == PY_SSIZE_T_MAX` is a `MemoryError`, not an
`OverflowError`), a result in a wider kind (`sys.getsizeof('ab' * 2) == 45`). -/
def RepeatExact : Prop :=
  ∀ (id : Nat) (tp : String) (s : Str) (len : Int) (mallocOk : Bool),
    Str.Valid s → ssizeMin ≤ len → len ≤ ssizeMax →
    unicodeRepeat id tp s len mallocOk =
      if len < 1 then .ok .empty
      else if len = 1 then
        (if tp = "str" then .ok (.same id)
         else if s = [] then .ok .empty
         else if mallocOk ∧ newFits s.length (canonicalKind s) then
           .ok (.fresh (canonicalKind s) s)
         else .error memoryError)
      else if len * s.length > ssizeMax then .error (.overflowError "repeated string is too long")
      else if s = [] then .ok .empty
      else if mallocOk ∧ newFits (len * s.length) (canonicalKind s) then
        .ok (.fresh (canonicalKind s) (rep len.toNat s))
      else .error memoryError

theorem unicodeCopyT_eq (s : Str) (ok : Bool) :
    unicodeCopyT s ok =
      if s = [] then .ok .empty
      else if ok ∧ newFits s.length (canonicalKind s) then .ok (.fresh (canonicalKind s) s)
      else .error memoryError := by
  unfold unicodeCopyT
  rw [maxCharValue_eq, newObj_kind_eq]
  by_cases h : s = []
  · subst h; simp [bind, Except.bind, pure, Except.pure, newRes]
  · have hl : s.length ≠ 0 := fun h' => h (List.eq_nil_of_length_eq_zero h')
    rw [if_neg hl, if_neg h]
    split <;> simp [bind, Except.bind, pure, Except.pure, newRes, h]

theorem repeat_units (s : Str) (hv : Str.Valid s) (len : Int) (hl : 2 ≤ len) :
    (if s.length = 1 then
        (if (canonicalKind s).width = 1 then List.replicate len.toNat (s.getD 0 0 % 256)
         else if (canonicalKind s).width = 2 then List.replicate len.toNat (s.getD 0 0 % 65536)
         else List.replicate len.toNat (s.getD 0 0))
      else fromLE (canonicalKind s).width
        (bytesRepeat ((len * s.length).toNat * (canonicalKind s).width)
          (toLE (canonicalKind s).width s))) = rep len.toNat s := by
  have hu := unit_lt s hv
  split
  · rename_i h1
    obtain ⟨c, rfl⟩ : ∃ c, s = [c] := by
      match s, h1 with
      | [c], _ => exact ⟨c, rfl⟩
    have hc := hu c List.mem_cons_self
    simp only [List.getD_cons_zero, rep_singleton]
    split
    · rename_i hw; rw [hw] at hc; rw [Nat.mod_eq_of_lt (by simpa using hc)]
    · split
      · rename_i _ hw; rw [hw] at hc; rw [Nat.mod_eq_of_lt (by simpa using hc)]
      · rfl
  · rename_i h1
    have hw := width_pos (canonicalKind s)
    have e : (len * s.length).toNat * (canonicalKind s).width =
        len.toNat * (toLE (canonicalKind s).width s).length := by
      rw [toLE_length, Int.toNat_mul (by omega) (by omega), Int.toNat_natCast, Nat.mul_assoc]
    rw [e, bytesRepeat_eq, ← toLE_rep, fromLE_toLE _ hw _
      (fun c hc => hu c (rep_valid _ _ hv c hc))]
    rw [toLE_length]
    intro h
    rcases Nat.lt_or_ge s.length 2 with h2 | h2
    · rcases Nat.lt_or_ge s.length 1 with h3 | h3
      · simp [show s.length = 0 by omega] at h
      · exact h1 (by omega)
    · have := Nat.mul_le_mul h2 hw
      omega

theorem repeatExact_proven : RepeatExact := by
  intro id tp s len ok hv hmin hmax
  unfold unicodeRepeat
  by_cases h1 : len < 1
  · simp [h1, pure, Except.pure]
  rw [if_neg h1]
  simp only [ite_false, h1]
  by_cases h2 : len = 1
  · subst h2
    simp only [ite_true, bind, Except.bind]
    unfold resultUnchanged
    split
    · rfl
    · rw [unicodeCopyT_eq]
      repeat' split
      all_goals rfl
  rw [if_neg h2]
  simp only [h2, ite_false]
  have hlen : 2 ≤ len := by omega
  have hov : ((s.length : Int) > ssizeMax / len) ↔ len * s.length > ssizeMax := by
    constructor
    · intro h
      have := (Int.ediv_lt_iff_lt_mul (show (0 : Int) < len by omega)).1 h
      rw [Int.mul_comm]; exact this
    · intro h
      exact (Int.ediv_lt_iff_lt_mul (show (0 : Int) < len by omega)).2 (by rw [Int.mul_comm]; exact h)
  by_cases h3 : len * s.length > ssizeMax
  · rw [if_pos (hov.2 h3), if_pos h3]; rfl
  rw [if_neg (fun h => h3 (hov.1 h)), if_neg h3]
  simp only [bind, Except.bind, maxCharValue_eq, newObj_kind_eq]
  have hn : ((len * s.length).toNat : Int) = len * s.length := by
    rw [Int.toNat_of_nonneg (Int.mul_nonneg (by omega) (by omega))]
  by_cases h4 : s = []
  · subst h4
    simp [pure, Except.pure, newRes, bytesRepeat, fromLE]
  · have hl : s.length ≠ 0 := fun h' => h4 (List.eq_nil_of_length_eq_zero h')
    have hz : (len * s.length).toNat ≠ 0 := by
      have hp : 0 < len * s.length := Int.mul_pos (by omega) (by omega)
      omega
    rw [if_neg hz, if_neg h4, hn]
    by_cases hf : ok = true ∧ newFits (len * s.length) (canonicalKind s) = true
    · rw [if_pos hf, if_pos hf]
      simp only [pure, Except.pure, newRes]
      rw [repeat_units s hv len hlen]
      have : rep len.toNat s ≠ [] := by
        intro h; have := congrArg List.length h
        rw [rep_length, List.length_nil] at this
        rcases Nat.mul_eq_zero.1 this with h | h <;> omega
      rw [if_neg this]
    · rw [if_neg hf, if_neg hf]

/-! ## `unicode_expandtabs_impl` -/

/-- The next tab position after column `col`: the smallest multiple of `tabsize` above it. -/
def nextTab (tabsize col : Int) : Int := (col / tabsize + 1) * tabsize

/-- `str.expandtabs` as its documentation describes it ("the current column is set to zero and
the string is examined character by character. If the character is a tab (`\t`), one or more
space characters are inserted in the result until the current column is equal to the next tab
position. (The tab character itself is not copied.) If the character is a newline (`\n`) or
return (`\r`), it is copied and the current column is reset to zero. Any other character is
copied unchanged and the current column is incremented by one"), and, where the documentation
is silent, a tab size of zero or less deletes the tabs. -/
def etDoc (tabsize : Int) : List Nat → Int → Str
  | [], _ => []
  | c :: cs, col =>
    if c = 9 then
      if tabsize > 0 then
        List.replicate (nextTab tabsize col - col).toNat 32 ++ etDoc tabsize cs (nextTab tabsize col)
      else etDoc tabsize cs col
    else if c = 10 ∨ c = 13 then c :: etDoc tabsize cs 0
    else c :: etDoc tabsize cs (col + 1)

/-- A new string holding `out` as `_PyUnicode_Result` hands it back: the empty singleton, the
`LATIN1` singleton for one character below 256, else a new exact `str` of `out`'s canonical
kind. -/
def canonRes (out : Str) : TRes :=
  match out with
  | [] => .empty
  | [c] => if c < 256 then .latin1 c else .fresh (canonicalKind [c]) [c]
  | _ => .fresh (canonicalKind out) out

/-- **`str.expandtabs` is its documentation.** For every `str` argument (identity `id`, type
`tp`, valid code points `s`, a length that is a `Py_ssize_t`), every C `int` tab size (any integer) and both outcomes of
`PyObject_Malloc`, with `out` the documented expansion `etDoc tabsize s 0`:
* without a tab, the argument itself when it is an exact `str`, else an exact copy of its
  canonical kind (the empty singleton for `''`) or `MemoryError`;
* with a tab, `OverflowError("new string is too long")` exactly when `len(out)` exceeds
  `PY_SSIZE_T_MAX`; else `out` as `_PyUnicode_Result` returns it (the empty singleton, the
  `LATIN1` singleton, or a new string of `out`'s canonical kind), unless `PyUnicode_New` refuses
  `len(out)` characters of `s`'s kind or the allocation fails (`MemoryError`).

Both passes are covered: the first pass's size and overflow checks and the second pass's spaces
(`tabsize - line_pos % tabsize`, the distance to the next multiple). Wrong functions it rejects:
no column reset at `\r` (`'ab\r\tc'.expandtabs(4) == 'ab\r    c'`), a tab kept or one space
for `tabsize <= 0` (`'a\tb'.expandtabs(0) == 'ab'`), a copy when nothing changes (`s.expandtabs()
is s` for an exact `s` without tabs), a new object for a one-character Latin-1 result
(`'a\t'.expandtabs(0) is 'a'`), a result in a wider kind than its characters need, an overflow
test that misses the last character. -/
def ExpandtabsExact : Prop :=
  ∀ (id : Nat) (tp : String) (s : Str) (tabsize : Int) (mallocOk : Bool), Str.Valid s →
    (s.length : Int) ≤ ssizeMax →
    expandtabsImpl id tp s tabsize mallocOk =
      if 9 ∉ s then
        (if tp = "str" then .ok (.same id)
         else if s = [] then .ok .empty
         else if mallocOk ∧ newFits s.length (canonicalKind s) then
           .ok (.fresh (canonicalKind s) s)
         else .error memoryError)
      else if ((etDoc tabsize s 0).length : Int) > ssizeMax then
        .error (.overflowError "new string is too long")
      else if etDoc tabsize s 0 = [] then .ok .empty
      else if mallocOk ∧ newFits (etDoc tabsize s 0).length (canonicalKind s) then
        .ok (canonRes (etDoc tabsize s 0))
      else .error memoryError

theorem incr_bounds (t lp : Int) (ht : 0 < t) :
    1 ≤ t - lp % t ∧ t - lp % t ≤ t := by
  have h1 := Int.emod_nonneg lp (show t ≠ 0 by omega)
  have h2 := Int.emod_lt_of_pos lp ht
  omega

theorem incr_eq (t lp : Int) (ht : 0 < t) :
    t - lp % t = nextTab t lp - lp ∧ lp + (t - lp % t) = nextTab t lp := by
  have e := Int.mul_ediv_add_emod lp t
  unfold nextTab
  rw [Int.add_mul, Int.one_mul, Int.mul_comm (lp / t) t]
  omega

theorem etPass2_eq (t : Int) : ∀ (cs : List Nat) (lp : Int), 0 ≤ lp →
    etPass2 t cs lp = etDoc t cs lp := by
  intro cs
  induction cs with
  | nil => intro lp _; rfl
  | cons c cs ih =>
    intro lp hlp
    unfold etPass2 etDoc
    by_cases h9 : c = 9
    · rw [if_pos h9, if_pos h9]
      by_cases ht : t > 0
      · rw [if_pos ht, if_pos ht]
        obtain ⟨e1, e2⟩ := incr_eq t lp ht
        have hb := incr_bounds t lp ht
        dsimp only
        rw [ih _ (by omega), e2, e1]
      · rw [if_neg ht, if_neg ht, ih _ hlp]
    · rw [if_neg h9, if_neg h9]
      by_cases hn : c = 10 ∨ c = 13
      · rw [if_pos hn, if_pos hn, ih _ (by omega)]
      · rw [if_neg hn, if_neg hn, ih _ (by omega)]

theorem len2_tab (t : Int) (cs : List Nat) (lp : Int) (ht : t > 0) :
    ((etPass2 t (9 :: cs) lp).length : Int) =
      (t - lp % t) + (etPass2 t cs (lp + (t - lp % t))).length := by
  have hb := incr_bounds t lp ht
  rw [etPass2.eq_2, if_pos rfl, if_pos ht]
  simp only [List.length_append, List.length_replicate]
  omega

theorem len2_notab (t : Int) (cs : List Nat) (lp : Int) (ht : ¬ t > 0) :
    ((etPass2 t (9 :: cs) lp).length : Int) = (etPass2 t cs lp).length := by
  rw [etPass2.eq_2, if_pos rfl, if_neg ht]

theorem len2_other (t : Int) (c : Nat) (cs : List Nat) (lp : Int) (h9 : c ≠ 9) :
    ((etPass2 t (c :: cs) lp).length : Int) =
      1 + (etPass2 t cs (if c = 10 ∨ c = 13 then 0 else lp + 1)).length := by
  rw [etPass2.eq_2, if_neg h9]
  simp only [List.length_cons]
  omega

theorem etPass1_eq (t : Int) : ∀ (cs : List Nat) (found : Bool) (j lp : Int), 0 ≤ lp →
    j ≤ ssizeMax →
    etPass1 t cs found j lp =
      if j + (etPass2 t cs lp).length > ssizeMax then .error etOverflow
      else .ok (found || decide (9 ∈ cs), j + (etPass2 t cs lp).length) := by
  intro cs
  induction cs with
  | nil =>
    intro found j lp _ hj
    rw [etPass1.eq_1, etPass2.eq_1, if_neg (by simp; omega)]
    simp
  | cons c cs ih =>
    intro found j lp hlp hj
    rw [etPass1.eq_2]
    by_cases h9 : c = 9
    · subst h9
      rw [if_pos rfl]
      have hm : decide (9 ∈ 9 :: cs) = true := by simp
      rw [hm, Bool.or_true]
      by_cases ht : t > 0
      · rw [if_pos ht, len2_tab t cs lp ht]
        have hb := incr_bounds t lp ht
        dsimp only
        by_cases hov : j > ssizeMax - (t - lp % t)
        · rw [if_pos hov, if_pos (by omega)]
        · rw [if_neg hov, ih _ _ _ (by omega) (by omega), Bool.true_or, Int.add_assoc]
      · rw [if_neg ht, len2_notab t cs lp ht, ih _ _ _ hlp hj, Bool.true_or]
    · rw [if_neg h9, len2_other t c cs lp h9]
      have hm : decide (9 ∈ c :: cs) = decide (9 ∈ cs) := by
        simp [List.mem_cons, show (9 : Nat) ≠ c from fun e => h9 e.symm]
      rw [hm]
      by_cases hov : j > ssizeMax - 1
      · rw [if_pos hov, if_pos (by omega)]
      · rw [if_neg hov, ih _ _ _ (by split <;> omega) (by omega)]
        rw [show j + 1 + ((etPass2 t cs (if c = 10 ∨ c = 13 then 0 else lp + 1)).length : Int) =
          j + (1 + (etPass2 t cs (if c = 10 ∨ c = 13 then 0 else lp + 1)).length) by omega]

theorem etDoc_mem (t : Int) : ∀ (cs : List Nat) (col : Int), ∀ x ∈ etDoc t cs col, x ∈ cs ∨ x = 32 := by
  intro cs
  induction cs with
  | nil => intro col x hx; simp [etDoc] at hx
  | cons c cs ih =>
    intro col x hx
    unfold etDoc at hx
    split at hx
    · split at hx
      · rcases List.mem_append.1 hx with h | h
        · exact Or.inr (List.eq_of_mem_replicate h)
        · rcases ih _ x h with h | h
          · exact Or.inl (List.mem_cons_of_mem _ h)
          · exact Or.inr h
      · rcases ih _ x hx with h | h
        · exact Or.inl (List.mem_cons_of_mem _ h)
        · exact Or.inr h
    · split at hx <;>
      · rcases List.mem_cons.1 hx with h | h
        · exact Or.inl (h ▸ List.mem_cons_self)
        · rcases ih _ x h with h | h
          · exact Or.inl (List.mem_cons_of_mem _ h)
          · exact Or.inr h

theorem etDoc_keep (t : Int) : ∀ (cs : List Nat) (col : Int), ∀ x ∈ cs, x ≠ 9 → x ∈ etDoc t cs col := by
  intro cs
  induction cs with
  | nil => intro col x hx; simp at hx
  | cons c cs ih =>
    intro col x hx h9
    unfold etDoc
    rcases List.mem_cons.1 hx with rfl | h
    · rw [if_neg h9]; split <;> exact List.mem_cons_self
    · split
      · split
        · exact List.mem_append_right _ (ih _ x h h9)
        · exact ih _ x h h9
      · split <;> exact List.mem_cons_of_mem _ (ih _ x h h9)

theorem etDoc_notab (t : Int) : ∀ (cs : List Nat) (col : Int), 9 ∉ cs → etDoc t cs col = cs := by
  intro cs
  induction cs with
  | nil => intro _ _; rfl
  | cons c cs ih =>
    intro col h
    have h9 : c ≠ 9 := fun e => h (e ▸ List.mem_cons_self)
    have hcs : 9 ∉ cs := fun e => h (List.mem_cons_of_mem _ e)
    unfold etDoc
    rw [if_neg h9]
    split <;> rw [ih _ hcs]

/-- Characters taken from `s` plus spaces, keeping every non-tab character of `s`: the same
canonical kind as `s`. -/
theorem kind_keep (s out : Str) (hv : Str.Valid s) (hne : out ≠ [])
    (h1 : ∀ x ∈ out, x ∈ s ∨ x = 32) (h2 : ∀ x ∈ s, x ≠ 9 → x ∈ out) :
    canonicalKind out = canonicalKind s := by
  unfold canonicalKind maxCharOf
  have hle : ∀ x ∈ out, x ≤ max (s.foldl max 0) 32 := by
    intro x hx
    rcases h1 x hx with h | h
    · exact Nat.le_trans (foldl_max_mem s 0 x h) (Nat.le_max_left _ _)
    · subst h; exact Nat.le_max_right _ _
  have hmo := foldl_max_le out 0 _ (Nat.zero_le _) hle
  by_cases hm : s.foldl max 0 < 128
  · obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil out hne
    have : out.foldl max 0 < 128 := by omega
    simp only [kindOfMax, if_pos hm, if_pos this]
  · rcases foldl_max_mem_or s 0 with h | h
    · omega
    · have hin := h2 _ h (by omega)
      have hge := foldl_max_mem out 0 _ hin
      have : out.foldl max 0 = s.foldl max 0 := by omega
      rw [this]

theorem unicodeResult_canon (s out : Str) (hv : Str.Valid s) (hne : out ≠ [])
    (hk : canonicalKind out = canonicalKind s) :
    unicodeResult (canonicalKind s) out = canonRes out := by
  rw [← hk]
  match out, hne with
  | [c], _ =>
    have e : canonicalKind [c] = kindOfMax c := by simp [canonicalKind, maxCharOf]
    simp only [unicodeResult, canonRes, e]
    rcases kindOfMax_spec c with ⟨h, h'⟩ | ⟨h, h', _⟩ | ⟨h, h', _⟩ | ⟨h, h'⟩ <;> rw [h] <;>
      simp [Kind.width] <;> omega
  | _ :: _ :: _, _ => rfl

theorem expandtabsExact_proven : ExpandtabsExact := by
  intro id tp s t ok hv hlen
  unfold expandtabsImpl
  rw [etPass1_eq t s false 0 0 (Int.le_refl _) (by unfold ssizeMax; omega), etPass2_eq t s 0 (Int.le_refl _)]
  simp only [Int.zero_add, Bool.false_or]
  by_cases h9 : 9 ∈ s
  · by_cases hov : ((etDoc t s 0).length : Int) > ssizeMax
    · simp only [hov, h9, if_true, not_true_eq_false, if_false]; rfl
    simp only [hov, h9, if_false, not_true_eq_false, decide_true, bind, Except.bind,
      Bool.not_true, maxCharValue_eq, newObj_kind_eq, Int.toNat_natCast, Bool.false_eq_true,
      ite_false]
    by_cases h0 : etDoc t s 0 = []
    · rw [if_pos (by rw [h0]; rfl), if_pos h0, h0]; rfl
    · have hl : (etDoc t s 0).length ≠ 0 := fun h => h0 (List.eq_nil_of_length_eq_zero h)
      rw [if_neg hl, if_neg h0]
      by_cases hf : ok = true ∧ newFits (etDoc t s 0).length (canonicalKind s) = true
      · rw [if_pos hf, if_pos hf]
        simp only [pure, Except.pure]
        rw [unicodeResult_canon s _ hv h0 (kind_keep s _ hv h0 (etDoc_mem t s 0) (etDoc_keep t s 0))]
      · rw [if_neg hf, if_neg hf]
  · have hov : ¬ (((etDoc t s 0).length : Int) > ssizeMax) := by
      rw [etDoc_notab t s 0 h9]; omega
    simp only [hov, h9, if_false, not_false_eq_true, if_true, decide_false, bind, Except.bind,
      Bool.not_false, ite_true]
    unfold resultUnchanged
    split
    · rfl
    · rw [unicodeCopyT_eq]

/-! ## `unicode_str`, `unicode_getnewargs` -/

/-- **`str.__str__` returns the string itself, or an exact copy for a subclass.** For every
`str` argument (valid code points) and both outcomes of `PyObject_Malloc`: an exact `str` is
returned itself (a new reference); an instance of a subclass gives a new exact `str` with the
same code points in their canonical kind (the empty singleton for `''`), or `MemoryError` when
`PyUnicode_New` refuses the size or the allocation fails. Wrong functions it rejects: always
copying (`s.__str__() is s`), returning the subclass instance (`type(S('a').__str__()) is str`),
a copy through `_PyUnicode_Result` (a one-character copy is a new object, not `LATIN1`), a copy
in another kind. -/
def StrExact : Prop :=
  ∀ (id : Nat) (tp : String) (s : Str) (mallocOk : Bool),
    unicodeStr id tp s mallocOk =
      if tp = "str" then .ok (.same id)
      else if s = [] then .ok .empty
      else if mallocOk ∧ newFits s.length (canonicalKind s) then .ok (.fresh (canonicalKind s) s)
      else .error memoryError

theorem strExact_proven : StrExact := by
  intro id tp s ok
  unfold unicodeStr resultUnchanged
  split
  · rfl
  · rw [unicodeCopyT_eq]

/-- **`str.__getnewargs__` is a 1-tuple holding a new copy.** For every `str` argument, exact or
not, and both outcomes of `PyObject_Malloc` and of the tuple allocation: the item is a new exact
`str` with the same code points in their canonical kind, never the argument itself (the empty
singleton for `''`, which `PyUnicode_New(0, ·)` returns); `MemoryError` when the copy or the
tuple cannot be allocated, the copy's failure first. Wrong functions it rejects: `(self,)`
(`'ab'.__getnewargs__()[0] is not 'ab'`), the `LATIN1` singleton for one character
(`'a'.__getnewargs__()[0] is not 'a'`), a tuple built before the copy, a wider kind. -/
def GetnewargsExact : Prop :=
  ∀ (s : Str) (mallocOk tupleOk : Bool),
    unicodeGetnewargs s mallocOk tupleOk =
      if s = [] then (if tupleOk then .ok .empty else .error memoryError)
      else if mallocOk ∧ newFits s.length (canonicalKind s) then
        (if tupleOk then .ok (.fresh (canonicalKind s) s) else .error memoryError)
      else .error memoryError

theorem getnewargsExact_proven : GetnewargsExact := by
  intro s ok tok
  unfold unicodeGetnewargs
  rw [unicodeCopyT_eq]
  by_cases h : s = []
  · cases tok <;> simp [h, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw]
  · by_cases hf : ok = true ∧ newFits s.length (canonicalKind s) = true
    · cases tok <;> simp only [h, hf, if_true, if_false, bind, Except.bind, pure, Except.pure,
        throw, throwThe, MonadExceptOf.throw, Bool.not_true, Bool.not_false, Bool.false_eq_true,
        and_self] <;> rfl
    · simp only [h, hf, if_false, bind, Except.bind]

/-! ## `unicode_sizeof_impl` -/

/-- Bytes of the UTF-8 encoding of one code point (1 to 4). -/
def utf8Width (c : Nat) : Nat :=
  if c < 0x80 then 1 else if c < 0x800 then 2 else if c < 0x10000 then 3 else 4

theorem utf8EncodeChar_length (c : Nat) : (utf8EncodeChar c).length = utf8Width c := by
  unfold utf8EncodeChar utf8Width
  repeat' split
  all_goals rfl

theorem utf8_length (s : Str) :
    (s.flatMap utf8EncodeChar).length = (s.map utf8Width).sum := by
  induction s with
  | nil => rfl
  | cons c cs ih => simp [List.flatMap_cons, utf8EncodeChar_length, ih]

/-- **`str.__sizeof__` is the object's memory, by its layout.** For every string `s` (valid),
whether or not `PyUnicode_AsUTF8` was called on it (`asked`):
* an exact `str` takes 41 + len bytes when ASCII (`PyASCIIObject` and the data with its NUL), else
  56 + (len + 1) * width of its canonical kind (`PyCompactUnicodeObject`), plus the cached UTF-8
  with its NUL (the sum of the code points' UTF-8 widths, plus 1) when it was asked for and has
  no lone surrogate (else nothing is cached);
* an instance of a `str` subclass (made by `unicode_subtype_new`) takes 64 + (len + 1) * width
  (`PyUnicodeObject` and its data block), plus the cached UTF-8 likewise but only when the string
  is not ASCII (an ASCII one shares its data as its UTF-8).

Wrong functions it rejects: one byte less for the NUL (`sys.getsizeof('') == 41`), the
`PyCompactUnicodeObject` header for ASCII strings, a width of 4 for every kind
(`'ab\u0100'.__sizeof__() == 64`), counting the UTF-8 in characters rather than bytes, counting a
shared UTF-8 (`S('abc').__sizeof__() == 68` after `PyUnicode_AsUTF8`), forgetting the cached one
(`65` for `'ab\xe9'` after it). -/
def SizeofExact : Prop :=
  ∀ (s : Str) (asked : Bool), Str.Valid s →
    unicodeSizeof (exactObj s asked) =
      (if ∀ c ∈ s, c < 128 then 41 + (s.length : Int)
       else 56 + ((s.length : Int) + 1) * (canonicalKind s).width +
         (if asked = true ∧ ∀ c ∈ s, ¬ (0xD800 ≤ c ∧ c ≤ 0xDFFF) then ((s.map utf8Width).sum : Int) + 1
          else 0)) ∧
    unicodeSizeof (subObj s asked) =
      64 + ((s.length : Int) + 1) * (canonicalKind s).width +
        (if (∃ c ∈ s, 128 ≤ c) ∧ asked = true ∧ ∀ c ∈ s, ¬ (0xD800 ≤ c ∧ c ≤ 0xDFFF) then
          ((s.map utf8Width).sum : Int) + 1
         else 0)

theorem allAscii_iff (s : Str) : allAscii s = true ↔ ∀ c ∈ s, c < 128 := by
  simp [allAscii, List.all_eq_true]

theorem utf8Bytes_eq (s : Str) :
    utf8Bytes s = if ∀ c ∈ s, ¬ (0xD800 ≤ c ∧ c ≤ 0xDFFF) then some (s.flatMap utf8EncodeChar)
      else none := by
  unfold utf8Bytes
  by_cases h : ∀ c ∈ s, ¬ (0xD800 ≤ c ∧ c ≤ 0xDFFF)
  · rw [if_pos h, if_neg]
    simp only [List.any_eq_true, decide_eq_true_eq]
    intro ⟨c, hc, h'⟩; exact h c hc h'
  · rw [if_neg h, if_pos]
    simp only [List.any_eq_true, decide_eq_true_eq]
    rcases Classical.em (∃ c ∈ s, 0xD800 ≤ c ∧ c ≤ 0xDFFF) with h' | h'
    · exact h'
    · exact absurd (fun c hc hh => h' ⟨c, hc, hh⟩) h

theorem nonascii_exists (s : Str) (ha : ¬ allAscii s = true) : ∃ c ∈ s, 128 ≤ c := by
  rcases Classical.em (∃ c ∈ s, 128 ≤ c) with h | h
  · exact h
  · exact absurd ((allAscii_iff s).2 (fun c hc => by
      have : ¬ 128 ≤ c := fun h' => h ⟨c, hc, h'⟩
      omega)) ha

theorem sizeofExact_proven : SizeofExact := by
  intro s asked hv
  constructor
  · by_cases ha : allAscii s = true
    · rw [if_pos ((allAscii_iff s).1 ha)]
      simp [unicodeSizeof, exactObj, hasUtf8Memory, ha, asciiStructSize]
      omega
    · rw [if_neg (fun h => ha ((allAscii_iff s).2 h))]
      cases asked
      · rw [if_neg (fun h => Bool.false_ne_true h.1)]
        simp [unicodeSizeof, exactObj, hasUtf8Memory, ha, compactStructSize]
      · by_cases hs : ∀ c ∈ s, ¬ (0xD800 ≤ c ∧ c ≤ 0xDFFF)
        · have hu : utf8Bytes s = some (s.flatMap utf8EncodeChar) := by
            rw [utf8Bytes_eq, if_pos hs]
          rw [if_pos ⟨rfl, hs⟩]
          simp [unicodeSizeof, exactObj, hasUtf8Memory, ha, hu, compactStructSize, utf8EncodeChar_length]
          have e : List.map (fun a => utf8Width a) s = List.map utf8Width s := rfl
          rw [e]; omega
        · have hu : utf8Bytes s = none := by rw [utf8Bytes_eq, if_neg hs]
          rw [if_neg (fun h => hs h.2)]
          simp [unicodeSizeof, exactObj, hasUtf8Memory, ha, hu, compactStructSize]
  · by_cases ha : allAscii s = true
    · have hn : ¬ ∃ c ∈ s, 128 ≤ c := fun ⟨c, hc, h⟩ => by
        have := (allAscii_iff s).1 ha c hc; omega
      rw [if_neg (fun h => hn h.1)]
      simp [unicodeSizeof, subObj, hasUtf8Memory, ha, legacyStructSize]
    · have h1 := nonascii_exists s ha
      cases asked
      · rw [if_neg (fun h => Bool.false_ne_true h.2.1)]
        simp [unicodeSizeof, subObj, hasUtf8Memory, ha, legacyStructSize]
      · by_cases hs : ∀ c ∈ s, ¬ (0xD800 ≤ c ∧ c ≤ 0xDFFF)
        · have hu : utf8Bytes s = some (s.flatMap utf8EncodeChar) := by
            rw [utf8Bytes_eq, if_pos hs]
          rw [if_pos ⟨h1, rfl, hs⟩]
          simp [unicodeSizeof, subObj, hasUtf8Memory, ha, hu, legacyStructSize, utf8EncodeChar_length]
          have e : List.map (fun a => utf8Width a) s = List.map utf8Width s := rfl
          rw [e]; omega
        · have hu : utf8Bytes s = none := by rw [utf8Bytes_eq, if_neg hs]
          rw [if_neg (fun h => hs h.2.2)]
          simp [unicodeSizeof, subObj, hasUtf8Memory, ha, hu, legacyStructSize]

end PyLean.UnicodeObj.RepTab
