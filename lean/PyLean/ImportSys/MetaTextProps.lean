import PyLean.ImportSys.MetaText

/-!
Properties of `importlib.metadata`'s text bodies (CPython 3.15.2), over all strings. Each
docstring lists the branches of the body and the clause that fixes each.
-/

namespace PyLean.ImportSys.Meta

open PyLean.ImportSys.Rsrc PyLean.ImportSys.CachePath

/-! ### Small facts about the character classes -/

theorem isSp_93 : isSp 93 = false := by decide
theorem isSp_10 : isSp 10 = true := by decide
theorem isWC_58 : isWC 58 = false := by decide
theorem isWC_91 : isWC 91 = false := by decide
theorem isSp_58 : isSp 58 = false := by decide
theorem isSp_91 : isSp 91 = false := by decide

/-- The whitespace code points (`Py_UNICODE_ISSPACE` is true only on the table). -/
def spaceList : List Nat := [9, 10, 11, 12, 13, 28, 29, 30, 31, 32, 133, 160, 5760, 8192, 8193, 8194,
  8195, 8196, 8197, 8198, 8199, 8200, 8201, 8202, 8232, 8233, 8239, 8287, 12288]

theorem isSp_mem (c : Nat) (h : isSp c = true) : c ∈ spaceList := by
  unfold isSp UnicodeObj.isSpace UnicodeObj.isWhitespaceDb at h
  split at h
  · have : c ∈ UnicodeObj.asciiWhitespace := by simpa using h
    simp [UnicodeObj.asciiWhitespace] at this
    simp [spaceList]; omega
  · have : c ∈ UnicodeObj.Tables.whitespace := by simpa using h
    simpa [UnicodeObj.Tables.whitespace, spaceList] using this

theorem spaceList_notWC : ∀ c ∈ spaceList, isWC c = false := by decide

/-- No `[\w.]` code point is whitespace. -/
theorem isWC_not_sp (c : Nat) (h : isWC c = true) : isSp c = false := by
  cases hs : isSp c
  · rfl
  · have := spaceList_notWC c (isSp_mem c hs); rw [this] at h; cases h

theorem dropWhile_all {p : Nat → Bool} : ∀ (a b : UStr), (∀ c ∈ a, p c = true) →
    (b.head?.map p ≠ some true) → (a ++ b).dropWhile p = b
  | [], b, _, hb => by
    cases b with
    | nil => rfl
    | cons x xs => simp at hb; simp [List.dropWhile, hb]
  | x :: xs, b, ha, hb => by
    have hx : p x = true := ha x (by simp)
    simp only [List.cons_append, List.dropWhile, hx]
    exact dropWhile_all xs b (fun c hc => ha c (by simp [hc])) hb

theorem takeWhile_all {p : Nat → Bool} : ∀ (a b : UStr), (∀ c ∈ a, p c = true) →
    (b.head?.map p ≠ some true) → (a ++ b).takeWhile p = a
  | [], b, _, hb => by
    cases b with
    | nil => rfl
    | cons x xs => simp at hb; simp [List.takeWhile, hb]
  | x :: xs, b, ha, hb => by
    have hx : p x = true := ha x (by simp)
    simp only [List.cons_append, List.takeWhile, hx]
    rw [takeWhile_all xs b (fun c hc => ha c (by simp [hc])) hb]

theorem dropWhile_all_nil {p : Nat → Bool} (a : UStr) (ha : ∀ c ∈ a, p c = true) : a.dropWhile p = [] := by
  simpa using dropWhile_all (p := p) a [] ha (by simp)

theorem takeWhile_all_nil {p : Nat → Bool} (a : UStr) (ha : ∀ c ∈ a, p c = true) : a.takeWhile p = a := by
  simpa using takeWhile_all (p := p) a [] ha (by simp)

/-! ### The entry-point pattern -/

theorem lastCloseAux_spaces : ∀ (w : UStr) (j : Nat) (b : Option Nat), (∀ c ∈ w, isSp c = true) →
    lastCloseAux w j b = b
  | [], _, _, _ => rfl
  | c :: cs, j, b, hw => by
    have hc := hw c (by simp)
    have h93 : c ≠ 93 := by intro h; subst h; simp [isSp_93] at hc
    unfold lastCloseAux
    split
    · rfl
    · simp only [h93, false_and, ↓reduceIte]
      exact lastCloseAux_spaces cs (j + 1) b (fun x hx => hw x (by simp [hx]))

theorem lastCloseAux_close : ∀ (x w : UStr) (i : Nat) (b : Option Nat), 10 ∉ x →
    (∀ c ∈ w, isSp c = true) → lastCloseAux (x ++ 93 :: w) i b = some (i + x.length)
  | [], w, i, b, _, hw => by
    have hall : w.all isSp = true := by simpa using hw
    simp only [List.nil_append, lastCloseAux, show (93 : Nat) ≠ 10 by decide, ↓reduceIte, hall,
      and_self, List.length_nil, Nat.add_zero]
    exact lastCloseAux_spaces w (i + 1) _ hw
  | c :: cs, w, i, b, hx, hw => by
    have hc : c ≠ 10 := fun h => hx (by simp [h])
    simp only [List.cons_append, lastCloseAux, hc, ↓reduceIte]
    rw [lastCloseAux_close cs w (i + 1) _ (fun h => hx (by simp [h])) hw]
    simp; omega

/-- `EntryPoint.pattern.match(value)`, by case (`epParse`, `_match`, `__init__.py:239-249`):
1. a non-empty run of `[\w.]` alone is the module (no attribute, no extras);
2. followed by a newline, still (`$` matches before a final `\n`);
3. `module:attr` with both runs non-empty gives both;
4. `module[x]w` with `x` free of `\n` and `w` all whitespace takes `[x]` as the extras, up to
   the LAST `]` (so `x` may hold `]`: `[a] [b]` is one extras string);
5. a value whose first code point is not `[\w.]` does not match;
6. a module followed by a code point that is none of `[\w.]`, whitespace, `:` and `[` does not
   match;
7. `module:` with no attribute run after it (only whitespace) does not match. -/
def EpParseRules : Prop :=
  (∀ m : UStr, m ≠ [] → (∀ c ∈ m, isWC c = true) → epParse m = some (m, none, none)) ∧
  (∀ m : UStr, m ≠ [] → (∀ c ∈ m, isWC c = true) → epParse (m ++ [10]) = some (m, none, none)) ∧
  (∀ m a : UStr, m ≠ [] → a ≠ [] → (∀ c ∈ m, isWC c = true) → (∀ c ∈ a, isWC c = true) →
    epParse (m ++ 58 :: a) = some (m, some a, none)) ∧
  (∀ m x w : UStr, m ≠ [] → (∀ c ∈ m, isWC c = true) → 10 ∉ x → (∀ c ∈ w, isSp c = true) →
    epParse (m ++ 91 :: x ++ 93 :: w) = some (m, none, some (91 :: x ++ [93]))) ∧
  (∀ c s, isWC c = false → epParse (c :: s) = none) ∧
  (∀ m c s, m ≠ [] → (∀ x ∈ m, isWC x = true) → isWC c = false → isSp c = false → c ≠ 58 → c ≠ 91 →
    epParse (m ++ c :: s) = none) ∧
  (∀ m w, m ≠ [] → (∀ x ∈ m, isWC x = true) → (∀ x ∈ w, isSp x = true) → epParse (m ++ 58 :: w) = none)

theorem epParse_unfold (m : UStr) (hm : m ≠ []) (hw : ∀ c ∈ m, isWC c = true) (r : UStr)
    (hr : r.head?.map isWC ≠ some true) :
    (m ++ r).takeWhile isWC = m ∧ (m ++ r).dropWhile isWC = r ∧ ((m ++ r).takeWhile isWC = [] ↔ False) :=
  ⟨takeWhile_all m r hw hr, dropWhile_all m r hw hr, by rw [takeWhile_all m r hw hr]; simp [hm]⟩

theorem epParseRules_proven : EpParseRules := by
  refine ⟨fun m hm hw => ?_, fun m hm hw => ?_, fun m a hm ha hwm hwa => ?_, fun m x w hm hw hx hs => ?_,
    fun c s hc => ?_, fun m c s hm hw hc hs h58 h91 => ?_, fun m w hm hwm hws => ?_⟩
  · have := epParse_unfold m hm hw [] (by simp)
    simp only [List.append_nil] at this
    unfold epParse; simp [this, hm, extrasEnd, dollarOk]
  · have := epParse_unfold m hm hw [10] (by simp; decide)
    unfold epParse; simp [this, hm, isSp_10, extrasEnd, dollarOk]
  · have h1 := epParse_unfold m hm hwm (58 :: a) (by simp [isWC_58])
    unfold epParse; simp only [h1, hm, ↓reduceIte]
    have hd : (58 :: a).dropWhile isSp = 58 :: a := by simp [List.dropWhile, isSp_58]
    have hd2 : a.dropWhile isSp = a := by
      cases a with
      | nil => rfl
      | cons y ys => simp [List.dropWhile, isWC_not_sp y (hwa y (by simp))]
    simp only [hd, hd2, takeWhile_all_nil a hwa, dropWhile_all_nil a hwa, ha, ↓reduceIte]
    simp [extrasEnd, dollarOk]
  · have h1 := epParse_unfold m hm hw (91 :: (x ++ 93 :: w)) (by simp [isWC_91])
    simp only [List.cons_append]
    unfold epParse; simp only [h1, hm, ↓reduceIte]
    have hlc : lastClose (x ++ 93 :: w) = some x.length := by
      unfold lastClose; rw [lastCloseAux_close x w 0 none hx hs]; simp
    simp [h1, hm, List.dropWhile, isSp_91, extrasEnd, hlc]
    rw [List.take_append]; simp [List.take_of_length_le (Nat.le_succ x.length)]
  · unfold epParse; simp [List.takeWhile, hc]
  · have h1 := epParse_unfold m hm hw (c :: s) (by simp [hc])
    unfold epParse; simp only [h1, hm, ↓reduceIte]
    have h10 : c ≠ 10 := by intro h; subst h; simp [isSp_10] at hs
    simp [List.dropWhile, hs, h58, extrasEnd, h91, dollarOk, h10]
  · have h1 := epParse_unfold m hm hwm (58 :: w) (by simp [isWC_58])
    unfold epParse; simp only [h1, hm, ↓reduceIte]
    simp [List.dropWhile, isSp_58, dropWhile_all_nil w hws, extrasEnd, dollarOk]

end PyLean.ImportSys.Meta
