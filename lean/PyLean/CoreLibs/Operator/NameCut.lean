import PyLean.Core

/-!
The one cut of a C string in a message: `%.Ns` of `PyErr_Format`, CPython 3.15.2.

`unicode_fromformat_write_utf8`, Objects/unicodeobject.c:2622-2661, takes at most `N` bytes of the string (:2633-2636). If it took
exactly `N` it lets the UTF-8 decoder stop before an incomplete sequence at the end (:2637-2644), so a character that the cut divides is left
out as a whole and no U+FFFD appears. A `tp_name` is valid UTF-8 without NUL: `type_new_set_name` and `type.__name__ = ...` encode a `str` and
refuse NUL and lone surrogates. For such a string the result is the longest prefix of whole characters that has at most `N` bytes
(`cut_is_longest`). Models of messages with type names use `cut100` and `cut200`.
-/

namespace PyLean.NameCut

/-- The length in bytes of the UTF-8 form. -/
def bytes (l : List Char) : Nat := (l.map Char.utf8Size).sum

/-- Take characters while their UTF-8 form fits in the `n` bytes that are left. -/
def cutChars : Nat → List Char → List Char
  | _, [] => []
  | n, c :: cs => if c.utf8Size ≤ n then c :: cutChars (n - c.utf8Size) cs else []

/-- What `%.ns` prints of the C string `s`. -/
def cut (n : Nat) (s : String) : String := String.ofList (cutChars n s.toList)

/-- `%.100s` and `%.200s`. -/
def cut100 (s : String) : String := cut 100 s
def cut200 (s : String) : String := cut 200 s

/-- `_PyType_Name`, Objects/typeobject.c:1543-1554: the `tp_name` after its last dot. `os.fspath` prints this. -/
def short (s : String) : String := String.ofList (s.toList.reverse.takeWhile (· ≠ '.')).reverse

/-- What `short` gives: the end of the name that has no dot, all of the name or what follows a dot. -/
theorem short_spec (s : String) : '.' ∉ (short s).toList ∧
    ∃ p, s.toList = p ++ (short s).toList ∧ (p = [] ∨ p.getLast? = some '.') := by
  have h : s.toList = (s.toList.reverse.dropWhile (· ≠ '.')).reverse ++ (s.toList.reverse.takeWhile (· ≠ '.')).reverse := by
    rw [← List.reverse_append, List.takeWhile_append_dropWhile, List.reverse_reverse]
  refine ⟨?_, _, by simpa only [short, String.toList_ofList] using h, ?_⟩
  · simp only [short, String.toList_ofList, List.mem_reverse]
    intro hm
    have := List.all_eq_true.1 (List.all_takeWhile (p := (· ≠ '.')) (l := s.toList.reverse)) _ hm
    simp at this
  · cases hd : s.toList.reverse.dropWhile (· ≠ '.') with
    | nil => exact .inl rfl
    | cons c cs =>
      have := List.head?_dropWhile_not (· ≠ '.') s.toList.reverse
      rw [hd] at this
      right
      simp only [List.head?_cons] at this
      simp at this
      simp [this]

theorem cutChars_prefix (n : Nat) (l : List Char) : cutChars n l <+: l := by
  induction l generalizing n with
  | nil => simp [cutChars]
  | cons c cs ih =>
    unfold cutChars
    split
    · exact (List.prefix_cons_inj c).2 (ih _)
    · exact List.nil_prefix

theorem cutChars_bytes (n : Nat) (l : List Char) : bytes (cutChars n l) ≤ n := by
  induction l generalizing n with
  | nil => simp [cutChars, bytes]
  | cons c cs ih =>
    unfold cutChars
    split
    · rename_i h
      have := ih (n - c.utf8Size)
      simp only [bytes, List.map_cons, List.sum_cons] at this ⊢
      omega
    · simp [bytes]

/-- Every prefix that fits is a prefix of the cut. -/
theorem cutChars_longest (n : Nat) (l p : List Char) (hp : p <+: l) (hb : bytes p ≤ n) : p <+: cutChars n l := by
  induction l generalizing n p with
  | nil => simpa [cutChars] using hp
  | cons c cs ih =>
    cases p with
    | nil => exact List.nil_prefix
    | cons d ds =>
      obtain ⟨rfl, h⟩ := List.cons_prefix_cons.1 hp
      simp only [bytes, List.map_cons, List.sum_cons] at hb
      have hc : d.utf8Size ≤ n := by omega
      simp only [cutChars, hc, if_true]
      exact (List.prefix_cons_inj d).2 (ih _ _ h (by simp only [bytes]; omega))

/-- The cut of `s` at `n` bytes: a prefix of whole characters, of at most `n` bytes, and no longer prefix fits. -/
def IsCut (n : Nat) (s t : String) : Prop :=
  t.toList <+: s.toList ∧ bytes t.toList ≤ n ∧ ∀ p : List Char, p <+: s.toList → bytes p ≤ n → p.length ≤ t.toList.length

theorem cut_is_longest (n : Nat) (s : String) : IsCut n s (cut n s) := by
  refine ⟨?_, ?_, fun p hp hb => ?_⟩ <;> simp only [cut, String.toList_ofList]
  · exact cutChars_prefix n _
  · exact cutChars_bytes n _
  · exact (cutChars_longest n _ p hp hb).length_le

/-- `IsCut` leaves one answer. -/
theorem isCut_unique (n : Nat) (s t u : String) (h : IsCut n s t) (h' : IsCut n s u) : t = u := by
  have a := h.2.2 _ h'.1 h'.2.1
  have b := h'.2.2 _ h.1 h.2.1
  have e : t.toList.length = u.toList.length := by omega
  have := List.prefix_of_prefix_length_le h.1 h'.1 (by omega)
  exact String.toList_inj.1 (this.eq_of_length e)

/-- A name that fits is printed whole. -/
theorem cut_of_fits (n : Nat) (s : String) (h : bytes s.toList ≤ n) : cut n s = s := by
  refine isCut_unique n s _ _ (cut_is_longest n s) ⟨List.prefix_refl _, h, fun p hp _ => hp.length_le⟩

end PyLean.NameCut
