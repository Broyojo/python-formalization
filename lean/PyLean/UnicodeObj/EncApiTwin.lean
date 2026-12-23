import PyLean.UnicodeObj.EncApiNorm
import PyLean.UnicodeObj.CodecProps

/-!
The twin of the fast path: every name `PyUnicode_Decode` and `PyUnicode_AsEncodedString` send to
a built-in codec is a name the codec registry resolves to the module of that same codec.
-/

namespace PyLean.UnicodeObj.Codecs

open PyLean PyLean.UnicodeObj

/-- The entries of Lib/encodings/aliases.py whose key is one of the twelve shortcut names (:34,
:495, :496, :501, :571, :586, :607). The other five (`utf_8`, `utf_16`, `utf_32`, `ascii`,
`latin_1`) are no key there: they are module names. -/
def fastAliases : List (Str × Str) :=
  [(lit "utf8", lit "utf_8"), (lit "utf16", lit "utf_16"), (lit "utf32", lit "utf_32"),
   (lit "us_ascii", lit "ascii"), (lit "latin1", lit "latin_1"), (lit "iso_8859_1", lit "latin_1"),
   (lit "iso8859_1", lit "latin_1")]

/-- The module of `Lib/encodings` behind each shortcut. -/
def moduleOf : Shortcut → String
  | .utf8 => "utf_8"
  | .utf16 => "utf_16"
  | .utf32 => "utf_32"
  | .ascii => "ascii"
  | .latin1 => "latin_1"
  | .registry => ""

/-- The module `encodings.search_function` imports when `_PyCodec_Lookup(enc)` asks it
(Python/codecs.c:133-218 with `normalizestring`, :87-115; Lib/encodings/__init__.py:68-100):
`normalizestring` (ASCII lower case, space to `-`), `normalize_encoding`, which is
`_codecs._normalize_encoding` (`_Py_normalize_encoding` with `to_lower` 0 on the UTF-8 of the
name), then `aliases[norm]`, else `norm`. Only the alias entries of the twelve shortcut names are
listed, so this is the module for a name that normalizes to one of them. -/
def searchModule (enc : List Nat) : Py Str :=
  match normalizestring enc with
  | .error e => .error e
  | .ok v =>
    match normalizeEncodingC v with
    | .error e => .error e
    | .ok norm => .ok ((fastAliases.lookup norm).getD norm)

/-- **Every name the fast path takes reaches the same codec through the registry.** For every
ASCII C string (the documented precondition of `encodings.normalize_encoding`: "encoding names
should be ASCII only"; non-ASCII names are deprecated there), when `PyUnicode_Decode` and
`PyUnicode_AsEncodedString` pick a built-in codec, `encodings.search_function` imports the module
of that codec: `utf_8`, `utf_16`, `utf_32`, `ascii` or `latin_1`, whose coders call the same C
functions. -/
def FastIsRegistry : Prop :=
  ∀ enc : List Nat, (∀ c ∈ enc, 0 < c ∧ c < 128) → enc.length ≤ ssizeMaxN →
    fastShortcut enc ≠ .registry → searchModule enc = .ok (lit (moduleOf (fastShortcut enc)))

/-- `normalizestring`'s map of one byte. -/
def nsMap (ch : Nat) : Nat := if ch = 32 then 45 else cLower ch

theorem nsMap_facts : ∀ c, c < 128 →
    (nsMap c = 0 ↔ c = 0) ∧ (pyIsAlnum (nsMap c) || nsMap c == 46) = (pyIsAlnum c || c == 46) ∧
    ((pyIsAlnum c || c == 46) = true → nsMap c = cLower c) ∧ nsMap c < 128 ∧ cLower c < 128 := by
  decide

theorem normKeep_nsMap (cs : List Nat) (h : ∀ c ∈ cs, c < 128) :
    ∀ (p : Bool) (l : List Nat), normKeep false (cs.map nsMap) p l = normKeep true cs p l := by
  induction cs with
  | nil => intro p l; rfl
  | cons c cs ih =>
    intro p l
    obtain ⟨h1, h2, h3, -, -⟩ := nsMap_facts c (h c List.mem_cons_self)
    have ih' := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    by_cases h0 : c = 0
    · subst h0
      have : nsMap 0 = 0 := by decide
      simp [normKeep, this]
    · have hn : ¬ nsMap c = 0 := fun e => h0 (h1.1 e)
      by_cases hk : (pyIsAlnum c || c == 46) = true
      · have hk2 : (pyIsAlnum (nsMap c) || nsMap c == 46) = true := by rw [h2]; exact hk
        simp only [List.map_cons, normKeep, hn, h0, hk, hk2, if_false, if_true, Bool.false_eq_true]
        rw [h3 hk, ih']
      · have hk' : (pyIsAlnum c || c == 46) = false := by simpa using hk
        have hk2 : (pyIsAlnum (nsMap c) || nsMap c == 46) = false := by rw [h2]; exact hk'
        simp only [List.map_cons, normKeep, hn, h0, hk', hk2, if_false, Bool.false_eq_true]
        exact ih' true l

theorem normKeep_ascii (t : Bool) (cs : List Nat) (h : ∀ c ∈ cs, c < 128) :
    ∀ (p : Bool) (l : List Nat), (∀ x ∈ l, x < 128) → ∀ x ∈ normKeep t cs p l, x < 128 := by
  induction cs with
  | nil => intro p l hl x hx; simp [normKeep] at hx; exact hl x hx
  | cons c cs ih =>
    intro p l hl
    have hc : c < 128 := h c List.mem_cons_self
    have hcl : (if t then cLower c else c) < 128 := by
      split
      · exact (nsMap_facts c hc).2.2.2.2
      · exact hc
    have ih' := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    by_cases h0 : c = 0
    · intro x hx; simp [normKeep, h0] at hx; exact hl x hx
    · by_cases hk : (pyIsAlnum c || c == 46) = true
      · by_cases hp : (p && !l.isEmpty) = true
        · simp only [normKeep, h0, hk, hp, if_false, if_true]
          apply ih'
          intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | rfl | hx
          · exact hcl
          · omega
          · exact hl x hx
        · simp only [normKeep, h0, hk, if_false, if_true]
          rw [if_neg hp]
          apply ih'
          intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact hcl
          · exact hl x hx
      · have hk' : (pyIsAlnum c || c == 46) = false := by simpa using hk
        simp only [normKeep, h0, hk', if_false, Bool.false_eq_true]
        exact ih' true l hl

theorem flatMap_utf8_ascii (s : List Nat) (h : ∀ c ∈ s, c < 128) : s.flatMap utf8EncodeChar = s := by
  induction s with
  | nil => rfl
  | cons c s ih =>
    have hc : c < 128 := h c List.mem_cons_self
    simp only [List.flatMap_cons, utf8EncodeChar, if_pos (show c < 0x80 by omega)]
    rw [ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    rfl

theorem utf8_ascii (s : List Nat) (h : ∀ c ∈ s, c < 128) :
    utf8Encode s .strict = .ok s ∧ utf8Decode s .strict = .ok s := by
  have hs : ∀ c ∈ s, c ≤ maxUnicode ∧ isSurrogate c = false := by
    intro c hc
    have := h c hc
    refine ⟨by unfold maxUnicode; omega, ?_⟩
    unfold isSurrogate; simp; omega
  have := utf8RoundTrip_proven s hs
  rw [flatMap_utf8_ascii s h] at this
  exact this

theorem keyShortcut_alias (o : List Nat) (h : keyShortcut o ≠ .registry) :
    (fastAliases.lookup o).getD o = lit (moduleOf (keyShortcut o)) := by
  unfold keyShortcut at h ⊢
  by_cases h1 : o = lit "utf8" ∨ o = lit "utf_8"
  · rw [if_pos h1]; rcases h1 with rfl | rfl <;> decide
  rw [if_neg h1] at h ⊢
  by_cases h2 : o = lit "utf16" ∨ o = lit "utf_16"
  · rw [if_pos h2]; rcases h2 with rfl | rfl <;> decide
  rw [if_neg h2] at h ⊢
  by_cases h3 : o = lit "utf32" ∨ o = lit "utf_32"
  · rw [if_pos h3]; rcases h3 with rfl | rfl <;> decide
  rw [if_neg h3] at h ⊢
  by_cases h4 : o = lit "ascii" ∨ o = lit "us_ascii"
  · rw [if_pos h4]; rcases h4 with rfl | rfl <;> decide
  rw [if_neg h4] at h ⊢
  by_cases h5 : o = lit "latin1" ∨ o = lit "latin_1" ∨ o = lit "iso_8859_1" ∨ o = lit "iso8859_1"
  · rw [if_pos h5]; rcases h5 with rfl | rfl | rfl | rfl <;> decide
  rw [if_neg h5] at h
  exact absurd rfl h

theorem fastIsRegistry_proven : FastIsRegistry := by
  intro enc henc hlen hk
  have ha : ∀ c ∈ enc, c < 128 := fun c hc => (henc c hc).2
  have hma : ∀ c ∈ enc.map nsMap, c < 128 := by
    intro c hc
    simp only [List.mem_map] at hc
    obtain ⟨d, hd, rfl⟩ := hc
    exact (nsMap_facts d (ha d hd)).2.2.2.1
  have hns : normalizestring enc = .ok (enc.map nsMap) := by
    unfold normalizestring
    rw [if_neg (by omega)]
    exact (utf8_ascii _ hma).2
  have hout := normKeep_ascii false (enc.map nsMap) hma false [] (by simp)
  have hnc : normalizeEncodingC (enc.map nsMap) = .ok (normKeep true enc false []) := by
    unfold normalizeEncodingC
    rw [(utf8_ascii _ hma).1]
    simp only
    rw [if_neg (by simp; omega)]
    rw [← normKeep_nsMap enc ha false []]
    exact (utf8_ascii _ hout).2
  unfold searchModule
  rw [hns]
  simp only
  rw [hnc]
  simp only [Except.ok.injEq]
  rw [fastShortcut_eq] at hk ⊢
  unfold specShortcut at hk ⊢
  by_cases hl : (normKeep true enc false []).length ≤ 10
  · simp only [if_pos hl] at hk ⊢
    exact keyShortcut_alias _ hk
  · simp only [if_neg hl] at hk
    exact absurd rfl hk

end PyLean.UnicodeObj.Codecs
