import PyLean.TextLibs.ReParserTok
import PyLean.UnicodeObj.TextProps

/-!
What each method of `Tokenizer` and `State` (`Lib/re/_parser.py:75-109`, `:230-310`) does, for every
text and every position. Everything is said by position: `tokAt s i` is the token that starts at
index `i` of the text, and a tokenizer stands at `i` when `next` is that token and `index` is its end.
-/

namespace PyLean.TextLibs.Re.Psr

open PyLean PyLean.TextLibs.Re
open PyLean.UnicodeObj (unicodeRepr pyUnicodeIsIdentifier isXidStart isXidContinue isIdentifierSpec_proven)

/-! ### Running a method -/

namespace M
variable {σ α β : Type}

theorem bind_app (m : M σ α) (f : α → M σ β) (s : σ) :
    (m >>= f) s = match m s with
      | (.ok a, s') => f a s'
      | (.error e, s') => (.error e, s') := rfl

theorem pure_app (a : α) (s : σ) : (Pure.pure a : M σ α) s = (.ok a, s) := rfl
theorem get_app (s : σ) : (M.get : M σ σ) s = (.ok s, s) := rfl
theorem modify_app (f : σ → σ) (s : σ) : (M.modify f) s = (.ok (), f s) := rfl
theorem raise_app (e : Exc) (s : σ) : (M.raise e : M σ α) s = (.error e, s) := rfl
theorem lift_app (r : Except Exc α) (s : σ) : (M.lift r : M σ α) s = (r, s) := rfl
theorem ite_app (c : Prop) [Decidable c] (a b : M σ α) (s : σ) :
    (if c then a else b) s = if c then a s else b s := by split <;> rfl
end M

/-- The value and the state left, or the exception. An exception of the tokenizer leaves `parse`, which
drops the tokenizer with it. -/
def obs {σ α : Type} (r : Except Exc α × σ) : Except Exc (α × σ) :=
  match r with
  | (.ok a, s) => .ok (a, s)
  | (.error e, _) => .error e

/-! ### Positions -/

/-- The token at index `i`: nothing at the end; a backslash takes the next character with it. -/
def tokAt (s : Str) (i : Nat) : Option Str :=
  match s.drop i with
  | [] => none
  | [c] => if c = 92 then none else some [c]
  | c :: d :: _ => if c = 92 then some [92, d] else some [c]

/-- Index `i` holds a backslash with nothing after it. -/
def lone (s : Str) (i : Nat) : Prop := s.drop i = [92]

instance (s : Str) (i : Nat) : Decidable (lone s i) := by unfold lone; infer_instance

/-- The end of the token at `i`. -/
def tokEnd (s : Str) (i : Nat) : Nat := i + ((tokAt s i).getD []).length

/-- `t` moved to the token at `i`. -/
def stand (t : Tk) (i : Nat) : Tk := { t with index := tokEnd t.dec i, next := tokAt t.dec i }

/-- `t` stands at `i`. -/
def At (t : Tk) (i : Nat) : Prop := ¬lone t.dec i ∧ t = stand t i

/-- `error("bad escape (end of pattern)", self.string, len(self.string) - 1)`. -/
def badEnd (t : Tk) : Exc :=
  .pat (lit "bad escape (end of pattern)") (some t.string) (some ((t.string.cps.length : Int) - 1))

theorem at_stand (t : Tk) (i : Nat) (h : ¬lone t.dec i) : At (stand t i) i := ⟨h, rfl⟩

theorem at_next {t : Tk} {i : Nat} (h : At t i) : t.next = tokAt t.dec i := congrArg Tk.next h.2
theorem at_index {t : Tk} {i : Nat} (h : At t i) : t.index = tokEnd t.dec i := congrArg Tk.index h.2

theorem stand_stand (t : Tk) (i j : Nat) : stand (stand t i) j = stand t j := rfl

theorem tokEnd_none {s : Str} {i : Nat} (h : tokAt s i = none) : tokEnd s i = i := by simp [tokEnd, h]

theorem tokAt_some {s : Str} {i : Nat} {x : Str} (h : tokAt s i = some x) :
    x ≠ [] ∧ s.drop i = x ++ s.drop (i + x.length) := by
  unfold tokAt at h
  have hd : ∀ k, s.drop (i + k) = (s.drop i).drop k := fun k => by rw [List.drop_drop]
  rw [hd]
  split at h
  · cases h
  · rename_i c hc
    split at h
    · cases h
    · cases h; simp [hc]
  · rename_i c d r hc
    split at h
    · rename_i h9; cases h; simp [hc, h9]
    · cases h; simp [hc]

theorem tokAt_none {s : Str} {i : Nat} (hl : ¬lone s i) (h : tokAt s i = none) : s.drop i = [] := by
  unfold tokAt at h
  unfold lone at hl
  split at h
  · assumption
  · rename_i c hc
    split at h
    · rename_i h9; exact absurd (by rw [hc, h9]) hl
    · cases h
  · split at h <;> cases h

theorem next_law (t : Tk) :
    next_ t = if lone t.dec t.index then (.error (badEnd t), t) else (.ok (), stand t t.index) := by
  unfold next_
  have h0 : t.dec[t.index]? = (t.dec.drop t.index).head? := by rw [List.head?_drop]
  have h1 : t.dec[t.index + 1]? = ((t.dec.drop t.index).drop 1).head? := by
    rw [List.drop_drop, List.head?_drop]
  rw [h0, h1]
  obtain ⟨x, hd⟩ : ∃ x, t.dec.drop t.index = x := ⟨_, rfl⟩
  have hl : lone t.dec t.index ↔ x = [92] := by rw [lone, hd]
  rcases x with _ | ⟨c, _ | ⟨d, r⟩⟩
  · simp [stand, tokEnd, tokAt, hd, hl]
  · by_cases hc : c = 92
    · simp [hc, hd, badEnd, hl]
    · simp [stand, tokEnd, tokAt, hd, hc, hl]
  · by_cases hc : c = 92
    · simp [stand, tokEnd, tokAt, hd, hc, hl]
    · simp [stand, tokEnd, tokAt, hd, hc, hl]

/-- `Tokenizer.__next`, `Lib/re/_parser.py:240-255`, for every text and index: it takes the token at
`index` (one character, or a backslash with the character after it) and moves `index` to its end; at the
end of the text `next` is `None` and `index` stays; a backslash with nothing after it is `PatternError('bad
escape (end of pattern)')` at `len(string) - 1`, and nothing changes. -/
def NextLaw : Prop :=
  ∀ t : Tk, next_ t = if lone t.dec t.index then (.error (badEnd t), t) else (.ok (), stand t t.index)

theorem nextLaw_proven : NextLaw := next_law

/-- `Tokenizer.__init__`, `Lib/re/_parser.py:231-239`: a `str` is its own text; a bytes-like object is
decoded one byte to one code point, with `istext` false; anything else is `TypeError`. The new tokenizer
stands at 0, or a lone backslash as the whole text is refused. -/
def InitLaw : Prop :=
  (∀ s, Tk.new (.str s) = if s = [92] then .error (badEnd ⟨true, .str s, s, 0, none⟩)
    else .ok (stand ⟨true, .str s, s, 0, none⟩ 0)) ∧
  (∀ s, Tk.new (.bytes s) = if s = [92] then .error (badEnd ⟨false, .bytes s, s, 0, none⟩)
    else .ok (stand ⟨false, .bytes s, s, 0, none⟩ 0)) ∧
  (∀ ty, Tk.new (.other ty) =
    .error (.type_ (lit "decoding to str: need a bytes-like object, " ++ ty ++ lit " found"))) ∧
  (∀ src t, Tk.new src = .ok t → At t 0)

theorem initLaw_proven : InitLaw := by
  have a : ∀ s, Tk.new (.str s) = if s = [92] then .error (badEnd ⟨true, .str s, s, 0, none⟩)
      else .ok (stand ⟨true, .str s, s, 0, none⟩ 0) := by
    intro s
    have hl : lone s 0 ↔ s = [92] := by simp [lone]
    by_cases h : s = [92]
    · have := hl.2 h
      simp only [Tk.new, next_law, Src.isStr, this, if_true]
      rw [if_pos h]
    · have := mt hl.1 h
      simp only [Tk.new, next_law, Src.isStr, this, h, if_false]
  have b : ∀ s, Tk.new (.bytes s) = if s = [92] then .error (badEnd ⟨false, .bytes s, s, 0, none⟩)
      else .ok (stand ⟨false, .bytes s, s, 0, none⟩ 0) := by
    intro s
    have hl : lone s 0 ↔ s = [92] := by simp [lone]
    by_cases h : s = [92]
    · have := hl.2 h
      simp only [Tk.new, next_law, Src.isStr, this, if_true]
      rw [if_pos h]
    · have := mt hl.1 h
      simp only [Tk.new, next_law, Src.isStr, this, h, if_false]
  refine ⟨a, b, fun _ => rfl, ?_⟩
  intro src t h
  cases src with
  | str s =>
    rw [a] at h
    split at h
    · cases h
    · cases h; exact at_stand _ _ (by simpa [lone] using ‹_›)
  | bytes s =>
    rw [b] at h
    split at h
    · cases h
    · cases h; exact at_stand _ _ (by simpa [lone] using ‹_›)
  | other ty => cases h

/-- `Tokenizer.seek`, `Lib/re/_parser.py:295-297`: whatever the tokenizer was, it now stands at `i`, or
raises for a lone backslash there. -/
def SeekLaw : Prop :=
  ∀ (t : Tk) (i : Nat), seek i t =
    if lone t.dec i then (.error (badEnd t), { t with index := i }) else (.ok (), stand t i)

theorem seekLaw_proven : SeekLaw := by
  intro t i
  simp only [seek, M.bind_app, M.modify_app, next_law]
  split <;> rfl

theorem tell_at {t : Tk} {i : Nat} (h : At t i) : t.tell = i := by
  rw [Tk.tell, at_next h, at_index h, tokEnd]; omega

/-- `Tokenizer.tell` and `Tokenizer.pos`, `Lib/re/_parser.py:290-294`: a tokenizer that stands at `i`
answers `i`, at a one-character token, at an escape, and at the end of the text; and every tokenizer the
constructor, `__next` or `seek` leaves stands somewhere: at 0, at the end of the last token, at the index
given. -/
def TellLaw : Prop :=
  (∀ t i, At t i → t.tell = i ∧ t.pos = i) ∧
  (∀ src t, Tk.new src = .ok t → t.tell = 0) ∧
  (∀ t t' i, At t i → next_ t = (.ok (), t') → t'.tell = tokEnd t.dec i ∧ t'.pos = tokEnd t.dec i) ∧
  (∀ (t t' : Tk) (i : Nat), seek i t = (.ok (), t') → t'.tell = i ∧ t'.pos = i)

theorem tellLaw_proven : TellLaw := by
  refine ⟨fun t i h => ⟨tell_at h, tell_at h⟩, fun src t h => by simpa using tell_at (initLaw_proven.2.2.2 src t h), ?_, ?_⟩
  · intro t t' i h hn
    rw [next_law] at hn
    split at hn
    · cases hn
    · rename_i hl
      cases hn
      have := at_stand t t.index hl
      rw [at_index h] at this ⊢
      exact ⟨tell_at this, tell_at this⟩
  · intro t t' i hn
    rw [seekLaw_proven] at hn
    split at hn
    · cases hn
    · rename_i hl
      cases hn
      exact ⟨tell_at (at_stand t i hl), tell_at (at_stand t i hl)⟩

/-- Moving on from the token at `i`. -/
theorem next_at {t : Tk} {i : Nat} (h : At t i) :
    next_ t = if lone t.dec (tokEnd t.dec i) then (.error (badEnd t), t)
      else (.ok (), stand t (tokEnd t.dec i)) := by
  rw [next_law, at_index h]

theorem get_at {t : Tk} {i : Nat} (h : At t i) :
    get_ t = if lone t.dec (tokEnd t.dec i) then (.error (badEnd t), t)
      else (.ok (tokAt t.dec i), stand t (tokEnd t.dec i)) := by
  simp only [get_, M.bind_app, M.get_app, next_at h]
  by_cases hl : lone t.dec (tokEnd t.dec i)
  · simp only [hl, if_true]
  · simp only [hl, if_false, M.pure_app, at_next h]

/-- `Tokenizer.get`, `Lib/re/_parser.py:261-264`: the token the tokenizer stands at, the backslash
included, and `None` at the end of the text; it then stands at the end of that token (at the end of the
text, where it was). When a lone backslash follows, it raises 'bad escape (end of pattern)' instead and
stays. -/
def GetLaw : Prop :=
  (∀ t i, At t i → get_ t = if lone t.dec (tokEnd t.dec i) then (.error (badEnd t), t)
    else (.ok (tokAt t.dec i), stand t (tokEnd t.dec i))) ∧
  (∀ t i, At t i → i ≥ t.dec.length → get_ t = (.ok none, t))

theorem getLaw_proven : GetLaw := by
  refine ⟨fun t i h => get_at h, fun t i h hi => ?_⟩
  have hd : t.dec.drop i = [] := List.drop_eq_nil_of_le hi
  have hn : tokAt t.dec i = none := by simp [tokAt, hd]
  rw [get_at h, tokEnd_none hn, if_neg h.1, hn, ← h.2]

/-- `Tokenizer.match`, `Lib/re/_parser.py:256-260`: `True`, and one character on, exactly when that
character is the token here (an escaped one is not); `False` and no change otherwise; the lone backslash
after a match raises. -/
def MatchLaw : Prop :=
  ∀ t i c, At t i → match_ c t =
    if tokAt t.dec i = some [c] then
      if lone t.dec (i + 1) then (.error (badEnd t), t) else (.ok true, stand t (i + 1))
    else (.ok false, t)

theorem match_at {t : Tk} {i : Nat} (h : At t i) (c : Nat) : match_ c t =
    if tokAt t.dec i = some [c] then
      if lone t.dec (i + 1) then (.error (badEnd t), t) else (.ok true, stand t (i + 1))
    else (.ok false, t) := by
  simp only [match_, M.bind_app, M.get_app, M.ite_app, at_next h, eq_comm (a := some [c])]
  split
  · rename_i he
    have : tokEnd t.dec i = i + 1 := by simp [tokEnd, he]
    rw [next_at h, this]
    by_cases hl : lone t.dec (i + 1)
    · simp only [hl, if_true]
    · simp only [hl, if_false, M.pure_app]
  · rfl

theorem matchLaw_proven : MatchLaw := fun _ _ c h => match_at h c

/-! ### `getwhile` -/

/-- What `getwhile` reads from `s`: the longest prefix of at most `n` characters of the set. A backslash
belongs to an escape, never to the set. -/
def whileText (set : Nat → Bool) (n : Nat) (s : Str) : Str :=
  (s.take n).takeWhile fun c => set c && c != 92

theorem tokAt_cons {s : Str} {i c : Nat} {r : Str} (h : s.drop i = c :: r) (hc : c ≠ 92) :
    tokAt s i = some [c] := by
  unfold tokAt
  rw [h]
  cases r <;> simp [hc]

theorem drop_succ {s : Str} {i c : Nat} {r : Str} (h : s.drop i = c :: r) : s.drop (i + 1) = r := by
  rw [← List.drop_drop, h]; rfl

theorem inSet_tokAt {s : Str} {i : Nat} (set : Nat → Bool) (hl : ¬lone s i) :
    inSet set (tokAt s i) = match s.drop i with
      | c :: _ => set c && c != 92
      | [] => false := by
  match h : s.drop i with
  | [] => simp [tokAt, h, inSet]
  | c :: r =>
    by_cases hc : c = 92
    · subst hc
      match r, h with
      | [], h => exact absurd h hl
      | d :: r, h => simp [tokAt, h, inSet]
    · simp [tokAt_cons h hc, inSet, hc]

theorem getwhile_at (set : Nat → Bool) : ∀ (n : Nat) (res : Str) (t : Tk) (i : Nat), At t i →
    getwhile set n res t =
      if lone t.dec (i + (whileText set n (t.dec.drop i)).length) then
        (.error (badEnd t), stand t (i + (whileText set n (t.dec.drop i)).length - 1))
      else (.ok (res ++ whileText set n (t.dec.drop i)),
        stand t (i + (whileText set n (t.dec.drop i)).length)) := by
  intro n
  induction n with
  | zero =>
    intro res t i h
    simp only [getwhile, whileText, List.take_zero, List.takeWhile_nil, List.length_nil, Nat.add_zero,
      if_neg h.1, M.pure_app, List.append_nil]
    rw [← h.2]
  | succ n ih =>
    intro res t i h
    simp only [getwhile, M.bind_app, M.get_app, M.ite_app, at_next h, inSet_tokAt set h.1]
    match hd : t.dec.drop i with
    | [] =>
      simp only [whileText, List.take_nil, List.takeWhile_nil, List.length_nil, Nat.add_zero, if_neg h.1,
        Bool.not_false, if_true, M.pure_app, List.append_nil]
      rw [← h.2]
    | c :: r =>
      by_cases hc : (set c && c != 92) = true
      · have h9 : c ≠ 92 := by simp at hc; exact hc.2
        have ht := tokAt_cons hd h9
        have he : tokEnd t.dec i = i + 1 := by simp [tokEnd, ht]
        have hr := drop_succ hd
        have hw : whileText set (n + 1) (c :: r) = c :: whileText set n r := by
          simp [whileText, List.takeWhile_cons, hc]
        simp only [hc, Bool.not_true, Bool.false_eq_true, if_false, next_at h, he, hw, List.length_cons, ht]
        by_cases hl : lone t.dec (i + 1)
        · have hr9 : r = [92] := by rw [← hr]; exact hl
          have hw0 : whileText set n r = [] := by
            rw [hr9]; cases n <;> simp [whileText, List.takeWhile_cons]
          simp only [hl, if_true, hw0, List.length_nil, Nat.zero_add, Nat.add_sub_cancel, ← h.2]
        · simp only [hl, if_false]
          rw [ih _ _ (i + 1) (at_stand t _ hl)]
          show (if lone t.dec (i + 1 + (whileText set n (t.dec.drop (i + 1))).length) then _ else _) = _
          rw [show (stand t (i + 1)).dec = t.dec from rfl, hr,
            show i + ((whileText set n r).length + 1) = i + 1 + (whileText set n r).length by omega]
          split <;> simp [stand_stand, badEnd, stand]
      · have hw : whileText set (n + 1) (c :: r) = [] := by simp [whileText, List.takeWhile_cons, hc]
        simp only [hc, hw, List.length_nil, Nat.add_zero, if_neg h.1, M.pure_app, List.append_nil]
        simp only [Bool.not_false, if_true]
        rw [← h.2]

/-- `Tokenizer.getwhile(n, charset)`, `Lib/re/_parser.py:265-273`: the longest run of at most `n`
characters of the set from here on, and the tokenizer stands right after it. When a lone backslash follows
a run that is not empty, reading its last character raises 'bad escape (end of pattern)'. -/
def GetwhileLaw : Prop :=
  ∀ set n t i, At t i →
    let r := whileText set n (t.dec.drop i)
    getwhile set n [] t =
      if lone t.dec (i + r.length) then (.error (badEnd t), stand t (i + r.length - 1))
      else (.ok r, stand t (i + r.length))

theorem getwhileLaw_proven : GetwhileLaw := fun set n t i h => by
  simpa using getwhile_at set n [] t i h

/-! ### `getuntil` -/

/-- The text up to the first `term` that no backslash escapes, and the rest from there on. The rest is
empty when there is none, and `[92]` when a lone backslash comes first. -/
def untilSplit (term : Nat) : Str → Str × Str
  | [] => ([], [])
  | [c] => if c = 92 ∨ c = term then ([], [c]) else ([c], [])
  | c :: d :: r =>
    if c = 92 then (92 :: d :: (untilSplit term r).1, (untilSplit term r).2)
    else if c = term then ([], c :: d :: r)
    else (c :: (untilSplit term (d :: r)).1, (untilSplit term (d :: r)).2)

/-- `PatternError(msg, string, pos)` as `Tokenizer.error` builds it. -/
def perr (t : Tk) (msg : Str) (pos : Int) : Exc :=
  .pat (if t.istext then msg else asciiEsc msg) (some t.string) (some pos)

theorem error_at {t : Tk} {i : Nat} (h : At t i) (msg : Str) (off : Int) :
    t.error msg off = perr t msg (i - off) := by
  cases hi : t.istext <;> simp [Tk.error, perr, tell_at h, hi]

theorem err_at {α : Type} {t : Tk} {i : Nat} (h : At t i) (msg : Str) (off : Int) :
    (err msg off : M Tk α) t = (.error (perr t msg (i - off)), t) := by
  rw [err, error_at h]

theorem perr_stand (t : Tk) (i : Nat) (msg : Str) (pos : Int) : perr (stand t i) msg pos = perr t msg pos := rfl
theorem badEnd_stand (t : Tk) (i : Nat) : badEnd (stand t i) = badEnd t := rfl
theorem dec_stand (t : Tk) (i : Nat) : (stand t i).dec = t.dec := rfl
theorem istext_stand (t : Tk) (i : Nat) : (stand t i).istext = t.istext := rfl

/-- What `getuntil(terminator, name)` gives from position `i`: the text up to the terminator, and the
position after it. -/
def untilSpec (term : Nat) (name : Str) (t : Tk) (i : Nat) : Except Exc (Str × Tk) :=
  let (r, rest) := untilSplit term (t.dec.drop i)
  match rest with
  | [] =>
    if r = [] then .error (perr t (lit "missing " ++ name) i)
    else .error (perr t (lit "missing " ++ [term] ++ lit ", unterminated name") i)
  | c :: rest =>
    if c = 92 ∨ rest = [92] then .error (badEnd t)
    else if r = [] then .error (perr t (lit "missing " ++ name) i)
    else .ok (r, stand t (i + r.length + 1))

/-- The same with `res` read before `i`. -/
def untilSpecR (term : Nat) (name : Str) (t : Tk) (i : Nat) (res : Str) : Except Exc (Str × Tk) :=
  let (r, rest) := untilSplit term (t.dec.drop i)
  match rest with
  | [] =>
    if res ++ r = [] then .error (perr t (lit "missing " ++ name) (i + r.length : Nat))
    else .error (perr t (lit "missing " ++ [term] ++ lit ", unterminated name") ((i : Int) - res.length))
  | c :: rest =>
    if c = 92 ∨ rest = [92] then .error (badEnd t)
    else if res ++ r = [] then .error (perr t (lit "missing " ++ name) (i + r.length : Nat))
    else .ok (res ++ r, stand t (i + r.length + 1))

theorem untilSplit_tok (term : Nat) (hterm : term ≠ 92) {s : Str} {i : Nat} {x : Str}
    (hx : tokAt s i = some x) (hne : x ≠ [term]) :
    untilSplit term (s.drop i) =
      (x ++ (untilSplit term (s.drop (i + x.length))).1, (untilSplit term (s.drop (i + x.length))).2) := by
  have h2 := (tokAt_some hx).2
  unfold tokAt at hx
  split at hx
  · cases hx
  · rename_i c hc
    split at hx
    · cases hx
    · rename_i h9
      cases hx
      have hr : s.drop (i + [c].length) = [] := by rw [hc] at h2; simpa using h2.symm
      rw [hr, hc]
      have : c ≠ term := fun h => hne (by rw [h])
      simp [untilSplit, h9, this]
  · rename_i c d r hc
    split at hx
    · rename_i h9
      cases hx
      have hr : s.drop (i + [92, d].length) = r := by rw [hc, h9] at h2; simpa using h2.symm
      rw [hr, hc]
      simp [untilSplit, h9]
    · rename_i h9
      cases hx
      have hr : s.drop (i + [c].length) = d :: r := by rw [hc] at h2; simpa using h2.symm
      rw [hr, hc]
      have : c ≠ term := fun h => hne (by rw [h])
      simp [untilSplit, h9, this]

theorem untilLoop_at (term : Nat) (name : Str) (hterm : term ≠ 92) : ∀ (fuel : Nat) (res : Str) (t : Tk) (i : Nat),
    At t i → t.dec.length - i + 1 ≤ fuel →
    obs (untilLoop term name fuel res t) = untilSpecR term name t i res := by
  intro fuel
  induction fuel with
  | zero => intro res t i _ hf; omega
  | succ fuel ih =>
    intro res t i h hf
    simp only [untilLoop, M.bind_app, M.get_app, next_at h, at_next h]
    cases hx : tokAt t.dec i with
    | none =>
      have hd := tokAt_none h.1 hx
      rw [tokEnd_none hx, if_neg h.1]
      simp only [untilSpecR, hd, untilSplit, List.append_nil, List.length_nil, Nat.add_zero, M.ite_app]
      by_cases hr : res = []
      · simp [hr, err_at (at_stand t i h.1), obs, perr_stand]
      · simp [hr, err_at (at_stand t i h.1), obs, perr_stand]
    | some x =>
      obtain ⟨hx0, hx1⟩ := tokAt_some hx
      have hlen : 0 < x.length := List.length_pos_iff.2 hx0
      have hle : tokEnd t.dec i = i + x.length := by simp [tokEnd, hx]
      have hil : i < t.dec.length := by
        rcases Nat.lt_or_ge i t.dec.length with h' | h'
        · exact h'
        · rw [List.drop_eq_nil_of_le h'] at hx1
          exact absurd (List.append_eq_nil_iff.1 hx1.symm).1 hx0
      rw [hle]
      by_cases ht : x = [term]
      · subst ht
        simp only [List.length_singleton]
        have hsp : untilSplit term (t.dec.drop i) = ([], term :: t.dec.drop (i + 1)) := by
          rw [hx1]
          simp only [List.length_singleton, List.singleton_append]
          cases t.dec.drop (i + 1) <;> simp [untilSplit, hterm]
        by_cases hl : lone t.dec (i + 1)
        · simp only [hl, if_true, obs, untilSpecR, hsp]
          have : t.dec.drop (i + 1) = [92] := hl
          simp [this]
        · have hl' : ¬t.dec.drop (i + 1) = [92] := hl
          simp only [hl, if_false, M.ite_app, if_true, untilSpecR, hsp, hterm, hl', or_self, List.append_nil,
            List.length_nil, Nat.add_zero]
          by_cases hr : res = []
          · simp only [hr, if_true, err_at (at_stand t (i + 1) hl), obs, perr_stand]
            congr 2
            omega
          · simp [hr, M.pure_app, obs]
      · have hsp := untilSplit_tok term hterm hx ht
        by_cases hl : lone t.dec (i + x.length)
        · have hd : t.dec.drop (i + x.length) = [92] := hl
          simp only [hl, if_true, obs, untilSpecR, hsp, hd]
          simp [untilSplit]
        · simp only [hl, if_false, ht, M.ite_app]
          rw [ih _ _ (i + x.length) (at_stand t _ hl) (by rw [dec_stand]; omega)]
          simp only [untilSpecR, dec_stand, hsp]
          obtain ⟨⟨r, rest⟩, hq⟩ : ∃ q, untilSplit term (t.dec.drop (i + x.length)) = q := ⟨_, rfl⟩
          simp only [hq]
          have e1 : (((i + x.length : Nat) : Int) - ((res ++ x).length : Int)) = (i : Int) - res.length := by
            simp only [List.length_append]; omega
          have hne : ∀ b, (res ++ x ++ b = []) = False := by intro b; simp [hx0]
          have hne' : ∀ b, (res ++ (x ++ b) = []) = False := by intro b; simp [hx0]
          cases rest with
          | nil => simp only [hne, hne', if_false, e1, perr_stand]
          | cons c rest =>
            simp only [hne, hne', if_false, badEnd_stand, stand_stand, List.append_assoc, List.length_append,
              Nat.add_assoc]

theorem getuntil_at (term : Nat) (name : Str) (hterm : term ≠ 92) {t : Tk} {i : Nat} (h : At t i) :
    obs (getuntil term name t) = untilSpec term name t i := by
  have := untilLoop_at term name hterm (t.dec.length + 2) [] t i h (by omega)
  rw [getuntil, this]
  simp only [untilSpecR, untilSpec, List.nil_append]
  obtain ⟨⟨r, rest⟩, hq⟩ : ∃ q, untilSplit term (t.dec.drop i) = q := ⟨_, rfl⟩
  simp only [hq]
  cases rest with
  | nil => by_cases hr : r = [] <;> simp [hr]
  | cons c rest =>
    by_cases hr : r = [] <;> simp [hr]

/-- `Tokenizer.getuntil(terminator, name)`, `Lib/re/_parser.py:274-289`, for every text, position and
terminator but the backslash. With the text cut at the first terminator that is not escaped: the text
before it, escapes with their backslash, and the tokenizer after it; 'missing NAME' at the position here
when that text is empty; 'missing T, unterminated name' at the position here when there is no terminator
('missing NAME' at the end of the text); 'bad escape (end of pattern)' when a lone backslash comes before
the terminator or right after it. `untilSplit` puts back together, and cuts only at the terminator, a
lone backslash or the end. -/
def GetuntilLaw : Prop :=
  (∀ term name t i, term ≠ 92 → At t i → obs (getuntil term name t) = untilSpec term name t i) ∧
  (∀ term s, (untilSplit term s).1 ++ (untilSplit term s).2 = s ∧
    ((untilSplit term s).2 = [] ∨ (untilSplit term s).2 = [92] ∨ ∃ r, (untilSplit term s).2 = term :: r))

theorem untilSplit_spec (term : Nat) : ∀ s, (untilSplit term s).1 ++ (untilSplit term s).2 = s ∧
    ((untilSplit term s).2 = [] ∨ (untilSplit term s).2 = [92] ∨ ∃ r, (untilSplit term s).2 = term :: r)
  | [] => by simp [untilSplit]
  | [c] => by
    unfold untilSplit
    split
    · rename_i h
      rcases h with h | h <;> simp [h]
    · simp
  | c :: d :: r => by
    have h1 := untilSplit_spec term r
    have h2 := untilSplit_spec term (d :: r)
    unfold untilSplit
    split
    · rename_i h; simp [h, h1]
    · split
      · rename_i h; simp [h]
      · simp [h2]

theorem getuntilLaw_proven : GetuntilLaw :=
  ⟨fun term name _ _ hterm h => getuntil_at term name hterm h, untilSplit_spec⟩

/-! ### Errors -/

/-- `Tokenizer.error(msg, offset)`, `Lib/re/_parser.py:299-302`: a `PatternError` that carries the pattern
object and the position `offset` before where the tokenizer stands (the end of the text included). For a
`str` pattern the message is `msg`; for a bytes pattern every character past ASCII is written as an escape
(two, four or eight hexadecimal digits), so the message is ASCII, and an ASCII message is unchanged. -/
def ErrorLaw : Prop :=
  (∀ t i msg off, At t i → t.error msg off =
    .pat (if t.istext then msg else asciiEsc msg) (some t.string) (some ((i : Int) - off))) ∧
  (∀ a b, asciiEsc (a ++ b) = asciiEsc a ++ asciiEsc b) ∧
  (∀ msg, (∀ c ∈ msg, c < 128) → asciiEsc msg = msg) ∧
  (∀ c, 128 ≤ c → asciiEsc [c] =
    if c < 0x100 then [92, 120] ++ UnicodeObj.hexDigits 2 c
    else if c < 0x10000 then [92, 117] ++ UnicodeObj.hexDigits 4 c
    else [92, 85] ++ UnicodeObj.hexDigits 8 c) ∧
  (∀ msg, ∀ c ∈ asciiEsc msg, c < 128)

theorem hexLower_lt (d : Nat) (h : d ≤ 15) : UnicodeObj.hexLower d < 128 := by
  unfold UnicodeObj.hexLower; split <;> omega

theorem hexDigits_ascii (w n : Nat) : ∀ c ∈ UnicodeObj.hexDigits w n, c < 128 := by
  intro c hc
  simp only [UnicodeObj.hexDigits, List.mem_map] at hc
  obtain ⟨i, _, rfl⟩ := hc
  exact hexLower_lt _ (Nat.and_le_right)

theorem errorLaw_proven : ErrorLaw := by
  refine ⟨fun t i msg off h => error_at h msg off, fun a b => by simp [asciiEsc], ?_, ?_, ?_⟩
  · intro msg h
    induction msg with
    | nil => rfl
    | cons c r ih =>
      have hc : c < 128 := h c (by simp)
      have := ih (fun x hx => h x (by simp [hx]))
      rw [show asciiEsc (c :: r) = asciiEsc [c] ++ asciiEsc r by simp [asciiEsc], this]
      simp [asciiEsc, hc]
  · intro c hc
    have : ¬c < 128 := by omega
    simp [asciiEsc, this]
  · intro msg c hc
    simp only [asciiEsc, List.mem_flatMap] at hc
    obtain ⟨x, _, hx⟩ := hc
    split at hx
    · simp at hx; omega
    · have pre : ∀ a w, a < 128 → c ∈ [92, a] ++ UnicodeObj.hexDigits w x → c < 128 := by
        intro a w ha h
        simp only [List.cons_append, List.nil_append, List.mem_cons] at h
        rcases h with h | h | h
        · omega
        · omega
        · exact hexDigits_ascii _ _ _ h
      split at hx
      · exact pre _ _ (by omega) hx
      · split at hx <;> exact pre _ _ (by omega) hx

/-- `Tokenizer.checkgroupname(name, offset)`, `Lib/re/_parser.py:304-310`, for every name: a bytes
pattern refuses a name with a character past ASCII, showing `ascii(name)`; otherwise exactly the
identifiers pass (an XID_Start character or `_`, then XID_Continue characters, so `é` passes in a `str`),
and any other name is refused showing `repr(name)`. The position is `len(name) + offset` before the
tokenizer's, and nothing is read. -/
def CheckNameLaw : Prop :=
  ∀ (t : Tk) (i : Nat) (name : Str) (off : Int), At t i →
    let ident := ∃ c r, name = c :: r ∧ (isXidStart c = true ∨ c = 95) ∧ ∀ d ∈ r, isXidContinue d = true
    let pos := (i : Int) - (name.length + off)
    (t.istext = false → (∃ c ∈ name, 128 ≤ c) → checkgroupname name off t =
      (.error (perr t (lit "bad character in group name " ++ asciiEsc (unicodeRepr name)) pos), t)) ∧
    ((t.istext = true ∨ ∀ c ∈ name, c < 128) → ident → checkgroupname name off t = (.ok (), t)) ∧
    ((t.istext = true ∨ ∀ c ∈ name, c < 128) → ¬ident → checkgroupname name off t =
      (.error (perr t (lit "bad character in group name " ++ unicodeRepr name) pos), t))

theorem checkgroupname_at {t : Tk} {i : Nat} (h : At t i) (name : Str) (off : Int) :
    checkgroupname name off t =
      if !(t.istext || name.all (· < 128)) then
        (.error (perr t (lit "bad character in group name " ++ asciiRepr name) ((i : Int) - (name.length + off))), t)
      else if !pyUnicodeIsIdentifier name then
        (.error (perr t (lit "bad character in group name " ++ unicodeRepr name) ((i : Int) - (name.length + off))), t)
      else (.ok (), t) := by
  simp only [checkgroupname, M.bind_app, M.get_app, M.ite_app, err_at h, M.pure_app]

theorem checkNameLaw_proven : CheckNameLaw := by
  intro t i name off h
  have hid := isIdentifierSpec_proven name
  have hsafe : (t.istext = true ∨ ∀ c ∈ name, c < 128) → (!(t.istext || name.all (· < 128))) = false := by
    intro h
    rcases h with h | h
    · simp [h]
    · have : name.all (· < 128) = true := by simpa using h
      simp [this]
  refine ⟨?_, ?_, ?_⟩
  · intro h1 ⟨c, hc, h2⟩
    have : name.all (· < 128) = false := by
      rw [Bool.eq_false_iff]
      intro ha
      have := List.all_eq_true.1 ha c hc
      simp at this; omega
    rw [checkgroupname_at h]
    simp [h1, this, asciiRepr]
  · intro h1 h2
    rw [checkgroupname_at h, hsafe h1, hid.2 h2]
    simp
  · intro h1 h2
    have : pyUnicodeIsIdentifier name = false := by
      rw [Bool.eq_false_iff]; exact fun ha => h2 (hid.1 ha)
    rw [checkgroupname_at h, hsafe h1, this]
    simp

/-! ### `State` -/

/-- `State.checkgroup`, `Lib/re/_parser.py:100-101`, for every number: true exactly for a group that exists
and has its width, that is one that is closed; false for an open group and for every number past the last
group. -/
def CheckgroupLaw : Prop :=
  ∀ (s : GS) (gid : Nat),
    (checkgroup s gid = true ↔ ∃ w, s.groupwidths[gid]? = some (some w)) ∧
    (gid ≥ s.groupwidths.length → checkgroup s gid = false) ∧
    (s.groupwidths[gid]? = some none → checkgroup s gid = false)

theorem checkgroup_iff (s : GS) (gid : Nat) :
    checkgroup s gid = true ↔ ∃ w, s.groupwidths[gid]? = some (some w) := by
  simp only [checkgroup, GS.groups, Bool.and_eq_true, decide_eq_true_eq, List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_ge gid s.groupwidths.length with h | h
  · rw [List.getElem?_eq_getElem h]
    cases s.groupwidths[gid] <;> simp [h]
  · rw [List.getElem?_eq_none h]
    simp

theorem checkgroupLaw_proven : CheckgroupLaw := by
  intro s gid
  refine ⟨checkgroup_iff s gid, fun h => ?_, fun h => ?_⟩
  · rw [Bool.eq_false_iff]
    intro hc
    obtain ⟨w, hw⟩ := (checkgroup_iff s gid).1 hc
    rw [List.getElem?_eq_none h] at hw
    cases hw
  · rw [Bool.eq_false_iff]
    intro hc
    obtain ⟨w, hw⟩ := (checkgroup_iff s gid).1 hc
    rw [h] at hw
    cases hw

/-- The state after the append of :88. -/
def GS.push (s : GS) : GS := { s with groupwidths := s.groupwidths ++ [none] }

/-- `State.opengroup(name)`, `Lib/re/_parser.py:86-97`, for every state and name. The new group is open
(its width is `None`) and gets the next number, the old length of `groupwidths`; a name is recorded for
it, and every earlier width, name and other field is as before. More than `MAXGROUPS` groups is
'too many groups', and a name in use is 'redefinition of group name ... as group ...; was group ...', both
without pattern or position, leaving the group appended and the names alone. -/
def OpengroupLaw : Prop :=
  ∀ (s : GS) (name : Option Str),
    let gid := s.groupwidths.length
    (gid + 1 > MAXGROUPS → opengroup name s = (.error (.pat (lit "too many groups") none none), s.push)) ∧
    (gid + 1 ≤ MAXGROUPS →
      opengroup none s = (.ok gid, s.push) ∧
      ∀ n,
        (∀ og, s.groupdict.lookup n = some og → opengroup (some n) s =
          (.error (.pat (lit "redefinition of group name " ++ unicodeRepr n ++ lit " as group " ++ dec gid
            ++ lit "; was group " ++ dec og) none none), s.push)) ∧
        (s.groupdict.lookup n = none →
          opengroup (some n) s = (.ok gid, { s.push with groupdict := s.groupdict ++ [(n, gid)] }) ∧
          (s.groupdict ++ [(n, gid)]).lookup n = some gid ∧
          ∀ m, m ≠ n → (s.groupdict ++ [(n, gid)]).lookup m = s.groupdict.lookup m)) ∧
    checkgroup s.push gid = false ∧ ∀ g, g ≠ gid → checkgroup s.push g = checkgroup s g

theorem lookup_snoc (n : Str) (g : Nat) (m : Str) : ∀ l : List (Str × Nat),
    (l ++ [(n, g)]).lookup m = (l.lookup m).or (if m = n then some g else none)
  | [] => by
    by_cases h : m = n
    · simp [List.lookup, h]
    · have : (m == n) = false := by simpa using h
      simp [List.lookup, h, this]
  | (k, v) :: r => by
    simp only [List.cons_append, List.lookup]
    cases m == k
    · exact lookup_snoc n g m r
    · rfl

theorem opengroupLaw_proven : OpengroupLaw := by
  intro s name gid
  have hlen : s.push.groups = gid + 1 := by simp [GS.push, GS.groups, gid]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    simp only [opengroup, M.bind_app, M.get_app, M.modify_app, M.ite_app, M.raise_app]
    show (if s.push.groups > MAXGROUPS then _ else _) = _
    rw [hlen, if_pos h]
    rfl
  · intro h
    have hn : ¬gid + 1 > MAXGROUPS := by omega
    constructor
    · simp only [opengroup, M.bind_app, M.get_app, M.modify_app, M.ite_app, M.raise_app, M.pure_app]
      show (if s.push.groups > MAXGROUPS then _ else _) = _
      rw [hlen, if_neg hn]
      rfl
    · intro n
      refine ⟨?_, ?_⟩
      · intro og hog
        simp only [opengroup, M.bind_app, M.get_app, M.modify_app, M.ite_app, M.raise_app, M.pure_app]
        show (if s.push.groups > MAXGROUPS then _ else _) = _
        rw [hlen, if_neg hn]
        show (match s.groupdict.lookup n with | some ogid => _ | none => _ : M GS Nat) s.push = _
        rw [hog]
        rfl
      · intro hno
        refine ⟨?_, ?_, ?_⟩
        · simp only [opengroup, M.bind_app, M.get_app, M.modify_app, M.ite_app, M.raise_app, M.pure_app]
          show (if s.push.groups > MAXGROUPS then _ else _) = _
          rw [hlen, if_neg hn]
          show (match s.groupdict.lookup n with | some ogid => _ | none => _ : M GS Nat) s.push = _
          rw [hno]
          rfl
        · rw [lookup_snoc, hno]; simp
        · intro m hm
          rw [lookup_snoc]; simp [hm]
  · refine (checkgroupLaw_proven _ _).2.2 ?_
    simp [GS.push, gid]
  · intro g hg
    rw [Bool.eq_iff_iff, checkgroup_iff, checkgroup_iff]
    simp only [GS.push]
    rcases Nat.lt_trichotomy g s.groupwidths.length with h | h | h
    · rw [List.getElem?_append_left h]
    · exact absurd h hg
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

/-- `State.closegroup(gid, p)`, `Lib/re/_parser.py:98-99`: `groupwidths[gid]` becomes `p.getwidth()`, taken
in the state before the store, and nothing else changes: the group is now closed and every other group is
as it was. An exception of `getwidth` comes first and stores nothing; a number past the last group is
`IndexError`. -/
def ClosegroupLaw : Prop :=
  ∀ (s : GS) (gid : Nat) (p : List Node),
    (∀ e, treeWidth s.groupwidths p = .error e → closegroup gid p s = (.error e, s)) ∧
    (∀ w, treeWidth s.groupwidths p = .ok w →
      (gid ≥ s.groupwidths.length →
        closegroup gid p s = (.error (.index (lit "list assignment index out of range")), s)) ∧
      (gid < s.groupwidths.length → ∃ s', closegroup gid p s = (.ok (), s') ∧
        s' = { s with groupwidths := s'.groupwidths } ∧ s'.groupwidths.length = s.groupwidths.length ∧
        s'.groupwidths[gid]? = some (some w) ∧ checkgroup s' gid = true ∧
        ∀ g, g ≠ gid → s'.groupwidths[g]? = s.groupwidths[g]? ∧ checkgroup s' g = checkgroup s g))

theorem closegroupLaw_proven : ClosegroupLaw := by
  intro s gid p
  refine ⟨fun e h => ?_, fun w h => ⟨fun hg => ?_, fun hg => ?_⟩⟩
  · simp [closegroup, M.bind_app, M.get_app, M.lift_app, h]
  · simp [closegroup, M.bind_app, M.get_app, M.lift_app, M.ite_app, M.raise_app, h, Nat.not_lt.2 hg]
  · refine ⟨{ s with groupwidths := s.groupwidths.set gid (some w) }, ?_, rfl, by simp, ?_, ?_, ?_⟩
    · simp [closegroup, M.bind_app, M.get_app, M.lift_app, M.ite_app, M.modify_app, h, hg]
    · simp [hg]
    · rw [checkgroup_iff]; exact ⟨w, by simp [hg]⟩
    · intro g hgg
      have e : (s.groupwidths.set gid (some w))[g]? = s.groupwidths[g]? := by
        rw [List.getElem?_set_ne (Ne.symm hgg)]
      refine ⟨e, ?_⟩
      rw [Bool.eq_iff_iff, checkgroup_iff, checkgroup_iff, e]

/-- `State.checklookbehindgroup(gid, source)`, `Lib/re/_parser.py:103-109`: outside a lookbehind it does
nothing. Inside one whose first own group would be `lb`: a group that is not closed, or does not exist, is
'cannot refer to an open group', tested before its number; a closed group from `lb` on is 'cannot refer to
group defined in the same lookbehind subpattern'; an earlier closed group passes. The error is at the
tokenizer's position, and nothing changes. -/
def LookbehindLaw : Prop :=
  ∀ (s : GS) (gid : Nat) (t : Tk) (i : Nat), At t i →
    (s.lookbehindgroups = none → checklookbehindgroup s gid t = (.ok (), t)) ∧
    ∀ lb, s.lookbehindgroups = some lb →
      (checkgroup s gid = false → checklookbehindgroup s gid t =
        (.error (perr t (lit "cannot refer to an open group") i), t)) ∧
      (checkgroup s gid = true → lb ≤ gid → checklookbehindgroup s gid t =
        (.error (perr t (lit "cannot refer to group defined in the same lookbehind subpattern") i), t)) ∧
      (checkgroup s gid = true → gid < lb → checklookbehindgroup s gid t = (.ok (), t))

theorem lookbehindLaw_proven : LookbehindLaw := by
  intro s gid t i h
  refine ⟨fun h1 => ?_, fun lb h1 => ⟨fun h2 => ?_, fun h2 h3 => ?_, fun h2 h3 => ?_⟩⟩
  · simp [checklookbehindgroup, h1, M.pure_app]
  · simp [checklookbehindgroup, h1, h2, err_at h, M.ite_app]
  · simp [checklookbehindgroup, h1, h2, h3, err_at h, M.ite_app]
  · simp [checklookbehindgroup, h1, h2, Nat.not_le.2 h3, M.ite_app, M.pure_app]

/-- `State.__init__`, `Lib/re/_parser.py:77-82`: flags 0 and one group, group 0, open. From it, the first
group opened is 1 whatever its name, so no name is taken; no group can be referred to, group 0 included;
no lookbehind is open, so `checklookbehindgroup` passes every number; and no conditional group number is
on record. -/
def StateInitLaw : Prop :=
  GS.init.flags = 0 ∧ GS.init.groups = 1 ∧ GS.init.groupwidths = [none] ∧
  (∀ name, (opengroup name GS.init).1 = .ok 1) ∧
  (∀ n : Str, GS.init.groupdict.lookup n = none) ∧
  (∀ g, checkgroup GS.init g = false) ∧
  (∀ g t, checklookbehindgroup GS.init g t = (.ok (), t)) ∧
  GS.init.grouprefpos = []

theorem stateInitLaw_proven : StateInitLaw := by
  refine ⟨rfl, rfl, rfl, ?_, fun _ => rfl, ?_, fun _ _ => rfl, rfl⟩
  · intro name
    have h := (opengroupLaw_proven GS.init name).2.1 (by decide)
    cases name with
    | none => rw [h.1]; rfl
    | some n => rw [((h.2 n).2 rfl).1]; rfl
  · intro g
    rw [Bool.eq_false_iff]
    intro hc
    obtain ⟨w, hw⟩ := (checkgroup_iff _ g).1 hc
    match g, hw with
    | 0, hw => cases hw
    | _ + 1, hw => cases hw

end PyLean.TextLibs.Re.Psr
