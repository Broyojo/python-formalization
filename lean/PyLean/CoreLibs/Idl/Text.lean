import PyLean.CoreLibs.Idl.Proofs

/-! get_encoded_name() with the real methods of str and bytes: what the encoded name is. A str is a list of code points, those of surrogates too, and a bytes object is a list of numbers. -/

namespace PyLean.CoreLibs.Idl
open PyLean.CoreLibs.Flp (T cs)

inductive Obj | str (l : List Nat) | bytes (l : List Nat) | encodeError
  deriving DecidableEq
/-- '-' (45) becomes '_' (95). -/
def dash (c : Nat) : Nat := if c = 45 then 95 else c
/-- The place of the last c, or -1 -/
def rfind (c : Nat) (l : List Nat) : Int := let k := (l.reverse.takeWhile (· ≠ c)).length; if k = l.length then -1 else ((l.length - 1 - k : Nat) : Int)
/-- The place of the first c, or -1 -/
def find1 (c : Nat) (l : List Nat) : Int := let k := (l.takeWhile (· ≠ c)).length; if k = l.length then -1 else (k : Int)
/-- What PyUnicode_GetLength(), PyUnicode_FindChar() in the whole text, from the end for a direction of -1, PyUnicode_Substring(), PyUnicode_AsEncodedString() with "ascii" and bytes.replace() do when memory is given; the codec "punycode" is told by a function of the text -/
def real (puny : List Nat → List Nat) : World Obj Unit where
  call c s := match c with
    | .substring (.str l) a b => (some (.str ((l.take b.toNat).drop a.toNat)), s)
    | .encode (.str l) codec => if codec = cs "ascii" then (if l.all (· < 128) then (some (.bytes l), s) else (none, { s with exc := some .encodeError })) else (some (.bytes (puny l)), s)
    | .replace (.bytes l) a b => (some (.bytes (l.map fun c => if c = a.toNat then b.toNat else c)), s)
    | _ => (none, s)
  num c s := match c with
    | .length (.str l) => (l.length, s)
    | .findChar (.str l) c a b d => (if a = 0 ∧ b = l.length then (if d = -1 then rfind c.toNat l else find1 c.toNat l) else -2, s)
    | _ => (-1, s)
  eff _ s := s
  utf8 _ s := (some 1, s)
  swap _ s := (none, s)
  init _ s := (none, s)
  flags _ := 2
  dlopen _ _ s := (none, s)
  dlerror s := (none, s)
  dlsym _ _ s := (none, s)
  isStr o := match o with | .str _ => true | _ => false
  isEncodeError o := o = .encodeError
  typeNull _ _ := false
  isDef _ _ := false
  isModule _ _ := false
  bytes o := match o with | .bytes l => l.map Char.ofNat | _ => []
/-- For every str l, and the part of it after the last dot, which is all of it when there is none: when this part is ASCII, the result is this part with '_' for each '-', with the prefixes for ASCII names, and the exception e that was set before stays; else it is its Punycode with '_' for each '-', with the other prefixes, and no exception is set. -/
def TextSays (F : Fns) : Prop := ∀ (puny : List Nat → List Nat) (l part : List Nat) (e : Option Obj), 46 ∉ part → (l = part ∨ ∃ before, l = before ++ 46 :: part) →
  F.encoded (real puny) (.str l) ⟨e, ()⟩ = if part.all (· < 128) then ((some (.bytes (part.map dash)), some false), ⟨e, ()⟩) else ((some (.bytes ((puny part).map dash)), some true), ⟨none, ()⟩)

theorem takeWhile_self {l : List Nat} (h : 46 ∉ l) : l.takeWhile (· ≠ 46) = l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.mem_cons, not_or] at h
    rw [List.takeWhile_cons_of_pos (by simpa using Ne.symm h.1), ih h.2]
theorem rfind_none {l : List Nat} (h : 46 ∉ l) : rfind 46 l = -1 := by
  unfold rfind
  rw [takeWhile_self (by simpa using h)]
  simp
theorem rfind_some {a l : List Nat} (h : 46 ∉ l) : rfind 46 (a ++ 46 :: l) = a.length := by
  unfold rfind
  have : (a ++ 46 :: l).reverse.takeWhile (· ≠ 46) = l.reverse := by
    rw [List.reverse_append, List.reverse_cons, List.append_assoc, List.takeWhile_append_of_pos]
    · simp
    · intro x hx
      simp only [ne_eq, decide_not, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
      rintro rfl; exact h (by simpa using hx)
  rw [this]
  simp only [List.length_reverse, List.length_append, List.length_cons]
  rw [ite_eq_right (by omega)]
  congr 1; omega
theorem short_real (puny : List Nat → List Nat) (m : List Nat) (e : Option Obj) : short_ (real puny) (.str m) ⟨e, ()⟩ =
    if m.all (· < 128) then ((some (.bytes (m.map dash)), some false), ⟨e, ()⟩) else ((some (.bytes ((puny m).map dash)), some true), ⟨none, ()⟩) := by
  unfold short_
  have ne : cs "punycode" ≠ cs "ascii" := by decide
  by_cases h : m.all (· < 128) = true
  · simp only [real, h, ite_true]; rfl
  · simp only [real, h, ite_true, ite_false, ne]; rfl
theorem textSays : TextSays fns := by
  intro puny l part e h hl
  show encoded_ (real puny) (.str l) ⟨e, ()⟩ = _
  rw [encoded_eq]
  have n0 : ¬((l.length : Int) < 0) := by omega
  have hn : ∀ s, (real puny).num (.length (.str l)) s = ((l.length : Int), s) := fun _ => rfl
  have hf : ∀ s, (real puny).num (.findChar (.str l) '.' 0 l.length (-1)) s = (rfind 46 l, s) := by intro s; simp [real]
  simp only [hn, n0, ite_false, hf]
  rcases hl with rfl | ⟨a, rfl⟩
  · simp only [rfind_none h]
    exact short_real puny l e
  · simp only [rfind_some h]
    have x : ¬((a.length : Int) < -1) := by omega
    have y : (0 : Int) ≤ a.length := by omega
    have c : ∀ s, (real puny).call (.substring (.str (a ++ 46 :: part)) ((a.length : Int) + 1) ((a ++ 46 :: part).length : Nat)) s = (some (.str part), s) := by
      intro s
      have z : ((a.length : Int) + 1).toNat = a.length + 1 := by omega
      simp only [real, z, Int.toNat_natCast, List.take_length]
      rw [← List.drop_drop, List.drop_left]; rfl
    simp only [x, y, ite_true, ite_false, c]
    exact short_real puny part e
theorem part_eq {l q : List Nat} (h : 46 ∉ q) (hq : l = q ∨ ∃ before, l = before ++ 46 :: q) : q = (l.reverse.takeWhile (· ≠ 46)).reverse := by
  rcases hq with rfl | ⟨a, rfl⟩
  · rw [takeWhile_self (by simpa using h), List.reverse_reverse]
  · rw [List.reverse_append, List.reverse_cons, List.append_assoc, List.takeWhile_append_of_pos]
    · simp
    · intro x hx
      simp only [ne_eq, decide_not, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
      rintro rfl; exact h (by simpa using hx)
/-- Each str has exactly one such part. -/
theorem part_unique (l : List Nat) : ∃ part, (46 ∉ part ∧ (l = part ∨ ∃ before, l = before ++ 46 :: part)) ∧ ∀ q, (46 ∉ q ∧ (l = q ∨ ∃ before, l = before ++ 46 :: q)) → q = part := by
  have ex : ∃ q : List Nat, 46 ∉ q ∧ (l = q ∨ ∃ before, l = before ++ 46 :: q) := by
    induction l with
    | nil => exact ⟨[], by simp, .inl rfl⟩
    | cons x l ih =>
      obtain ⟨q, h, hq⟩ := ih
      rcases hq with rfl | ⟨a, rfl⟩
      · by_cases e : x = 46
        · subst e; exact ⟨l, h, .inr ⟨[], rfl⟩⟩
        · exact ⟨x :: l, by simp [h, Ne.symm e], .inl rfl⟩
      · exact ⟨q, h, .inr ⟨x :: a, rfl⟩⟩
  obtain ⟨q, hq⟩ := ex
  exact ⟨q, hq, fun r hr => (part_eq hr.1 hr.2).trans (part_eq hq.1 hq.2).symm⟩
/-- pkg.my-mod gives my_mod. -/
theorem text_use (puny : List Nat → List Nat) : (encoded_ (real puny) (.str ((cs "pkg.my-mod").map Char.toNat)) ⟨none, ()⟩).1 = (some (.bytes ((cs "my_mod").map Char.toNat)), some false) := by
  have := textSays puny _ ((cs "my-mod").map Char.toNat) none (by decide) (.inr ⟨(cs "pkg").map Char.toNat, rfl⟩)
  rw [show fns.encoded = encoded_ from rfl] at this
  rw [show (cs "pkg.my-mod").map Char.toNat = (cs "pkg").map Char.toNat ++ 46 :: (cs "my-mod").map Char.toNat from by decide, this]; rfl
end PyLean.CoreLibs.Idl
