import PyLean.UnicodeObj.EncApi
import PyLean.UnicodeObj.CodecProps

/-!
`_Py_normalize_encoding` (unicodeobject.c:3523-3567) against the loop on a buffer that cannot
fill (`normKeep`, the one `_codecs._normalize_encoding` runs), the shortcut tests on its buffer
against the table of the twelve names, and the registry path's normalization against the fast
path's.
-/

namespace PyLean.UnicodeObj.Codecs

open PyLean PyLean.UnicodeObj

/-! ## The buffer limit -/

theorem normKeep_prefix (t : Bool) (cs : List Nat) :
    ∀ (p : Bool) (l : List Nat), ∃ r, normKeep t cs p l = l.reverse ++ r := by
  induction cs with
  | nil => intro p l; exact ⟨[], by simp [normKeep]⟩
  | cons c cs ih =>
    intro p l
    by_cases h0 : c = 0
    · exact ⟨[], by simp [normKeep, h0]⟩
    · by_cases hk : (pyIsAlnum c || c == 46) = true
      · by_cases hp : (p && !l.isEmpty) = true
        · obtain ⟨r, hr⟩ := ih false ((if t then cLower c else c) :: 95 :: l)
          refine ⟨[95, if t then cLower c else c] ++ r, ?_⟩
          simp only [normKeep, h0, hk, hp, if_false, if_true]
          rw [hr]; simp
        · obtain ⟨r, hr⟩ := ih false ((if t then cLower c else c) :: l)
          refine ⟨[if t then cLower c else c] ++ r, ?_⟩
          simp only [normKeep, h0, hk, if_false, if_true]
          rw [if_neg hp, hr]; simp
      · obtain ⟨r, hr⟩ := ih true l
        exact ⟨r, by simp only [normKeep, h0, hk, if_false]; rw [if_neg (by simpa using hk)]; exact hr⟩

theorem normKeep_length (t : Bool) (cs : List Nat) (p : Bool) (l : List Nat) :
    l.length ≤ (normKeep t cs p l).length := by
  obtain ⟨r, hr⟩ := normKeep_prefix t cs p l
  rw [hr]; simp

/-- The bounded loop is the unbounded one, or `none` when what that writes does not fit. -/
theorem normBounded_eq (t : Bool) (cs : List Nat) :
    ∀ (p : Bool) (room : Nat) (l : List Nat),
      normBounded t cs p room l =
        if (normKeep t cs p l).length ≤ l.length + room then some (normKeep t cs p l) else none := by
  induction cs with
  | nil => intro p room l; simp [normBounded, normKeep]
  | cons c cs ih =>
    intro p room l
    by_cases h0 : c = 0
    · simp [normBounded, normKeep, h0]
    · by_cases hk : (pyIsAlnum c || c == 46) = true
      · by_cases hp : (p && !l.isEmpty) = true
        · have hl := normKeep_length t cs false ((if t then cLower c else c) :: 95 :: l)
          simp only [List.length_cons] at hl
          have e1 : normKeep t (c :: cs) p l = normKeep t cs false ((if t then cLower c else c) :: 95 :: l) := by
            simp only [normKeep, h0, hk, hp, if_false, if_true]
          rw [e1]
          simp only [normBounded, h0, hk, hp, if_false, if_true]
          by_cases r0 : room = 0
          · rw [if_pos r0, if_neg (by omega)]
          · rw [if_neg r0]
            by_cases r1 : room - 1 = 0
            · rw [if_pos r1, if_neg (by omega)]
            · rw [if_neg r1, ih]
              simp only [List.length_cons, show l.length + 1 + 1 + (room - 2) = l.length + room by omega]
        · have hl := normKeep_length t cs false ((if t then cLower c else c) :: l)
          simp only [List.length_cons] at hl
          have e1 : normKeep t (c :: cs) p l = normKeep t cs false ((if t then cLower c else c) :: l) := by
            simp only [normKeep, h0, hk, if_false, if_true]; rw [if_neg hp]
          rw [e1]
          simp only [normBounded, h0, hk, if_false, if_true]
          rw [if_neg hp]
          by_cases r0 : room = 0
          · rw [if_pos r0, if_neg (by omega)]
          · rw [if_neg r0, ih]
            simp only [List.length_cons, show l.length + 1 + (room - 1) = l.length + room by omega]
      · have hk' : (pyIsAlnum c || c == 46) = false := by simpa using hk
        have e1 : normKeep t (c :: cs) p l = normKeep t cs true l := by
          simp only [normKeep, h0, hk', Bool.false_eq_true, if_false]
        rw [e1]
        simp only [normBounded, h0, hk', Bool.false_eq_true, if_false]
        exact ih true room l

/-- `_Py_normalize_encoding` returns 1 exactly when the normalized name has at most
`lower_len - 1` bytes, and then the buffer holds it. -/
theorem pyNormalizeEncoding_eq (enc : List Nat) (n : Nat) (t : Bool) :
    pyNormalizeEncoding enc n t =
      if (normKeep t enc false []).length ≤ n - 1 then some (normKeep t enc false []) else none := by
  unfold pyNormalizeEncoding
  rw [normBounded_eq]
  simp

/-! ## What the loop writes -/

theorem cLower_ne_zero (c : Nat) (h : c ≠ 0) : cLower c ≠ 0 := by
  unfold cLower; split <;> omega

/-- Nothing the loop writes is a NUL. -/
theorem normKeep_ne_zero (t : Bool) (cs : List Nat) :
    ∀ (p : Bool) (l : List Nat), (∀ x ∈ l, x ≠ 0) → ∀ x ∈ normKeep t cs p l, x ≠ 0 := by
  induction cs with
  | nil => intro p l hl x hx; simp [normKeep] at hx; exact hl x hx
  | cons c cs ih =>
    intro p l hl
    by_cases h0 : c = 0
    · intro x hx; simp [normKeep, h0] at hx; exact hl x hx
    · have hc : (if t then cLower c else c) ≠ 0 := by
        split
        · exact cLower_ne_zero c h0
        · exact h0
      by_cases hk : (pyIsAlnum c || c == 46) = true
      · by_cases hp : (p && !l.isEmpty) = true
        · simp only [normKeep, h0, hk, hp, if_false, if_true]
          apply ih
          intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | rfl | hx
          · exact hc
          · omega
          · exact hl x hx
        · simp only [normKeep, h0, hk, if_false, if_true]
          rw [if_neg hp]
          apply ih
          intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact hc
          · exact hl x hx
      · have hk' : (pyIsAlnum c || c == 46) = false := by simpa using hk
        simp only [normKeep, h0, hk', Bool.false_eq_true, if_false]
        exact ih true l hl

/-! ## The shortcut table -/

/-- The twelve names of the shortcuts, :3596-3626 (`PyUnicode_Decode`; the same tests are
:3853-3883 in `PyUnicode_AsEncodedString`): `utf8`/`utf_8`, `utf16`/`utf_16`,
`utf32`/`utf_32`, `ascii`/`us_ascii`, `latin1`/`latin_1`/`iso_8859_1`/`iso8859_1`. -/
def keyShortcut (o : List Nat) : Shortcut :=
  if o = lit "utf8" ∨ o = lit "utf_8" then .utf8
  else if o = lit "utf16" ∨ o = lit "utf_16" then .utf16
  else if o = lit "utf32" ∨ o = lit "utf_32" then .utf32
  else if o = lit "ascii" ∨ o = lit "us_ascii" then .ascii
  else if o = lit "latin1" ∨ o = lit "latin_1" ∨ o = lit "iso_8859_1" ∨ o = lit "iso8859_1" then .latin1
  else .registry

/-- The shortcut of a name, by the specification: the normalized name (lower case, every run of
characters other than ASCII letters, digits and `.` one `_`, none at the ends, up to the first
NUL), when it has at most ten bytes, looked up in the table of twelve names. -/
def specShortcut (enc : List Nat) : Shortcut :=
  let o := normKeep true enc false []
  if o.length ≤ 10 then keyShortcut o else .registry

theorem takeWhile_self (o : List Nat) (h : ∀ x ∈ o, x ≠ 0) : o.takeWhile (· ≠ 0) = o := by
  induction o with
  | nil => rfl
  | cons a o ih =>
    have ha : a ≠ 0 := h a List.mem_cons_self
    simp only [List.takeWhile_cons, ha, ne_eq, not_false_eq_true, decide_true]
    rw [ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    rfl

theorem getD_ne_zero_some {o : List Nat} {i v : Nat} (hv : v ≠ 0) (h : o.getD i 0 = v) :
    ∃ x r, o.drop i = x :: r ∧ x = v := by
  rw [List.getD_eq_getElem?_getD] at h
  rcases hx : o[i]? with _ | x
  · rw [hx] at h; simp at h; omega
  · rw [hx] at h
    simp only [Option.getD_some] at h
    refine ⟨x, o.drop (i + 1), ?_, h⟩
    rw [List.drop_eq_getElem_cons (by simp [List.getElem?_eq_some_iff] at hx; exact hx.1)]
    simp [List.getElem?_eq_some_iff] at hx
    rw [hx.2]

/-- On a buffer with no NUL before its end, the tests of :3596-3626 (and :3853-3883) are the
table. -/
theorem bufShortcut_eq (o : List Nat) (h : ∀ x ∈ o, x ≠ 0) : bufShortcut o = keyShortcut o := by
  have hc : ∀ s, cstrIs o s = (o == lit s) := by
    intro s; unfold cstrIs; rw [takeWhile_self o h]
  unfold bufShortcut
  simp only [hc]
  rcases o with _ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩
  · decide
  · have ha : a ≠ 0 := h a (by simp)
    simp [keyShortcut, lit, ha]
  · have ha : a ≠ 0 := h a (by simp)
    simp [keyShortcut, lit, ha]
  · have hr : ∀ x ∈ r, x ≠ 0 := fun x hx => h x (by simp [hx])
    by_cases hu : a = 117 ∧ b = 116 ∧ c = 102
    · obtain ⟨rfl, rfl, rfl⟩ := hu
      rcases r with _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, r⟩⟩⟩⟩
      · decide
      · have hd : d ≠ 0 := hr d (by simp)
        simp [keyShortcut, lit, hd]
        by_cases d95 : d = 95 <;> simp [d95]
      · have hd : d ≠ 0 := hr d (by simp)
        have he : e ≠ 0 := hr e (by simp)
        simp [keyShortcut, lit, hd, he]
        by_cases d95 : d = 95 <;> simp [d95, he] <;> omega
      · have hd : d ≠ 0 := hr d (by simp)
        have he : e ≠ 0 := hr e (by simp)
        have hf : f ≠ 0 := hr f (by simp)
        simp [keyShortcut, lit, hd, he, hf]
        by_cases d95 : d = 95 <;> simp [d95, he, hf] <;> omega
      · have hd : d ≠ 0 := hr d (by simp)
        have he : e ≠ 0 := hr e (by simp)
        have hf : f ≠ 0 := hr f (by simp)
        have hg : g ≠ 0 := hr g (by simp)
        simp [keyShortcut, lit, hd, he, hf, hg]
        by_cases d95 : d = 95 <;> simp [d95, he, hf, hg] <;> omega
    · have hu' : ¬ (a = 117 ∧ b = 116 ∧ c = 102) := hu
      rw [if_neg (by simpa using hu')]
      unfold keyShortcut
      have n1 : ¬ (a :: b :: c :: r = lit "utf8" ∨ a :: b :: c :: r = lit "utf_8") := by
        simp only [lit]; simp; omega
      have n2 : ¬ (a :: b :: c :: r = lit "utf16" ∨ a :: b :: c :: r = lit "utf_16") := by
        simp only [lit]; simp; omega
      have n3 : ¬ (a :: b :: c :: r = lit "utf32" ∨ a :: b :: c :: r = lit "utf_32") := by
        simp only [lit]; simp; omega
      rw [if_neg n1, if_neg n2, if_neg n3]
      simp only [beq_iff_eq, Bool.or_eq_true, or_assoc]

/-- The fast path's test of a name is `specShortcut`. -/
theorem fastShortcut_eq (enc : List Nat) : fastShortcut enc = specShortcut enc := by
  unfold fastShortcut specShortcut
  rw [pyNormalizeEncoding_eq]
  by_cases h : (normKeep true enc false []).length ≤ 10
  · simp only [show (11 : Nat) - 1 = 10 from rfl, if_pos h]
    exact bufShortcut_eq _ (normKeep_ne_zero true enc false [] (by simp))
  · simp only [show (11 : Nat) - 1 = 10 from rfl, if_neg h]

/-- The same, inside `PyUnicode_Decode` and `PyUnicode_AsEncodedString`. -/
theorem fastPick_eq {α : Type} (pick : Shortcut → Option α) (hr : pick .registry = none)
    (enc : List Nat) : fastPick pick enc = pick (specShortcut enc) := by
  unfold fastPick specShortcut
  rw [pyNormalizeEncoding_eq]
  by_cases h : (normKeep true enc false []).length ≤ 10
  · simp only [show (11 : Nat) - 1 = 10 from rfl, if_pos h]
    rw [bufShortcut_eq _ (normKeep_ne_zero true enc false [] (by simp))]
  · simp only [show (11 : Nat) - 1 = 10 from rfl, if_neg h, hr]

end PyLean.UnicodeObj.Codecs
