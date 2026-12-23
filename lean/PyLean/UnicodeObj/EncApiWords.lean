import PyLean.UnicodeObj.EncApiNorm

/-!
What `_Py_normalize_encoding` writes, by its documentation (encodings.normalize_encoding: "all
non-alphanumeric characters except the dot used for Python package names are collapsed and
replaced with a single underscore ... Leading and trailing underscores are removed"): the words
of the name, joined by `_`.
-/

namespace PyLean.UnicodeObj.Codecs

open PyLean PyLean.UnicodeObj

/-- A character kept in a name: an ASCII letter or digit (`Py_ISALNUM`) or `.`. -/
def keepC (c : Nat) : Bool := pyIsAlnum c || c == 46

/-- Whether a list starts with a kept character. -/
def startsKeep : List Nat → Bool
  | d :: _ => keepC d
  | [] => false

/-- The words of a name: its maximal runs of kept characters, in order. -/
def nameWords : List Nat → List (List Nat)
  | [] => []
  | c :: cs =>
    if keepC c then
      if startsKeep cs then
        match nameWords cs with
        | w :: ws => (c :: w) :: ws
        | [] => [[c]]
      else [c] :: nameWords cs
    else nameWords cs

/-- The documented normal form: the words before the first NUL, lower-cased when `toLower`,
joined by `_`. -/
def docNorm (toLower : Bool) (enc : List Nat) : List Nat :=
  [95].intercalate ((nameWords (enc.takeWhile (· ≠ 0))).map (List.map fun c => if toLower then cLower c else c))

theorem nameWords_ne_nil (cs : List Nat) (h : startsKeep cs = true) : nameWords cs ≠ [] := by
  cases cs with
  | nil => simp [startsKeep] at h
  | cons d r =>
    simp only [startsKeep] at h
    simp only [nameWords, h, if_true]
    split
    · split <;> simp
    · simp

/-- The invariant of the loop on a buffer that cannot fill, for a name with no NUL. -/
theorem normKeep_words (t : Bool) (cs : List Nat) (h : ∀ c ∈ cs, c ≠ 0) :
    ∀ (p : Bool) (l : List Nat),
      normKeep t cs p l = l.reverse ++
        ((if (!l.isEmpty && (p || !startsKeep cs) && !(nameWords cs).isEmpty) = true then [95] else []) ++
          [95].intercalate ((nameWords cs).map (List.map fun c => if t then cLower c else c))) := by
  induction cs with
  | nil => intro p l; simp [normKeep, nameWords]
  | cons c cs ih =>
    intro p l
    have h0 : c ≠ 0 := h c List.mem_cons_self
    have ih' := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    by_cases hk : keepC c = true
    · have hk' : (pyIsAlnum c || c == 46) = true := hk
      have e1 : normKeep t (c :: cs) p l =
          normKeep t cs false ((if t then cLower c else c) :: if (p && !l.isEmpty) = true then 95 :: l else l) := by
        simp only [normKeep, h0, hk', if_false, if_true]
      rw [e1, ih']
      have hsk : startsKeep (c :: cs) = true := hk
      have hne : (nameWords (c :: cs)).isEmpty = false := by
        simp only [nameWords, hk, if_true]
        split
        · split <;> simp
        · simp
      rw [hsk, hne]
      by_cases hs : startsKeep cs = true
      · obtain ⟨w, ws, hw⟩ : ∃ w ws, nameWords cs = w :: ws := by
          cases hcs : nameWords cs with
          | nil => exact absurd hcs (nameWords_ne_nil cs hs)
          | cons w ws => exact ⟨w, ws, rfl⟩
        have hn : nameWords (c :: cs) = (c :: w) :: ws := by
          simp only [nameWords, hk, hs, if_true, hw]
        rw [hn, hw, hs]
        by_cases hp : (p && !l.isEmpty) = true
        · rw [if_pos hp]
          have : (!l.isEmpty && (p || !true) && !false) = true := by
            simp only [Bool.and_eq_true] at hp; simp [hp.1, hp.2]
          rw [if_pos this]
          simp
        · rw [if_neg hp]
          have : ¬ (!l.isEmpty && (p || !true) && !false) = true := by
            intro h2; apply hp; simp only [Bool.not_true, Bool.or_false, Bool.not_false, Bool.and_true,
              Bool.and_eq_true] at h2 ⊢; exact ⟨h2.2, h2.1⟩
          rw [if_neg this]
          simp
      · have hs' : startsKeep cs = false := by simpa using hs
        have hn : nameWords (c :: cs) = [c] :: nameWords cs := by
          simp only [nameWords, hk, hs', if_true, Bool.false_eq_true, if_false]
        rw [hn, hs']
        have hI : [95].intercalate (List.map (List.map fun c => if t then cLower c else c) ([c] :: nameWords cs)) =
            [if t then cLower c else c] ++
              ((if (!(nameWords cs).isEmpty) = true then [95] else []) ++
                [95].intercalate ((nameWords cs).map (List.map fun c => if t then cLower c else c))) := by
          cases hcs : nameWords cs with
          | nil => simp
          | cons w ws => simp
        rw [hI]
        by_cases hp : (p && !l.isEmpty) = true
        · rw [if_pos hp]
          have : (!l.isEmpty && (p || !true) && !false) = true := by
            simp only [Bool.and_eq_true] at hp; simp [hp.1, hp.2]
          rw [if_pos this]
          simp
        · rw [if_neg hp]
          have : ¬ (!l.isEmpty && (p || !true) && !false) = true := by
            intro h2; apply hp; simp only [Bool.not_true, Bool.or_false, Bool.not_false, Bool.and_true,
              Bool.and_eq_true] at h2 ⊢; exact ⟨h2.2, h2.1⟩
          rw [if_neg this]
          simp
    · have hk' : (pyIsAlnum c || c == 46) = false := by simpa [keepC] using hk
      have hkf : keepC c = false := by simpa using hk
      have e1 : normKeep t (c :: cs) p l = normKeep t cs true l := by
        simp only [normKeep, h0, hk', Bool.false_eq_true, if_false]
      rw [e1, ih']
      have hn : nameWords (c :: cs) = nameWords cs := by simp only [nameWords, hkf, Bool.false_eq_true, if_false]
      have hsk : startsKeep (c :: cs) = false := hkf
      rw [hn, hsk]
      simp

/-- A NUL ends the name. -/
theorem normKeep_takeWhile (t : Bool) (cs : List Nat) :
    ∀ (p : Bool) (l : List Nat), normKeep t cs p l = normKeep t (cs.takeWhile (· ≠ 0)) p l := by
  induction cs with
  | nil => intro p l; rfl
  | cons c cs ih =>
    intro p l
    by_cases h0 : c = 0
    · subst h0; simp [normKeep]
    · have : (c :: cs).takeWhile (· ≠ 0) = c :: cs.takeWhile (· ≠ 0) := by
        simp [List.takeWhile_cons, h0]
      rw [this]
      simp only [normKeep, h0, if_false]
      split
      · exact ih _ _
      · exact ih _ _

theorem takeWhile_ne_zero (cs : List Nat) : ∀ c ∈ cs.takeWhile (· ≠ 0), c ≠ 0 := by
  induction cs with
  | nil => simp
  | cons d r ih =>
    intro c hc
    by_cases hd : d = 0
    · subst hd; simp at hc
    · have e : (d :: r).takeWhile (· ≠ 0) = d :: r.takeWhile (· ≠ 0) := by
        simp [hd]
      rw [e] at hc
      cases List.mem_cons.mp hc with
      | inl h => rw [h]; exact hd
      | inr h => exact ih c h

/-- The loop on a buffer that cannot fill writes the documented normal form. -/
theorem normKeep_doc (t : Bool) (enc : List Nat) : normKeep t enc false [] = docNorm t enc := by
  rw [normKeep_takeWhile, normKeep_words t _ (takeWhile_ne_zero enc)]
  simp [docNorm]

/-- The shortcut of a name by the documented normal form: when it has at most ten bytes, looked
up in the table of the twelve names. -/
def docShortcut (enc : List Nat) : Shortcut :=
  let o := docNorm true enc
  if o.length ≤ 10 then keyShortcut o else .registry

theorem specShortcut_doc (enc : List Nat) : specShortcut enc = docShortcut enc := by
  unfold specShortcut docShortcut
  rw [normKeep_doc]

end PyLean.UnicodeObj.Codecs
