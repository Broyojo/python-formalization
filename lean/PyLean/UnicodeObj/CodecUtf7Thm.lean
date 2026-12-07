import PyLean.UnicodeObj.CodecUtf7Dec

/-!
The UTF-7 decoder against RFC 2152 (CodecUtf7Spec.lean), for every input, `final` flag and error
handler; and the standard handlers in closed form.
-/

namespace PyLean.UnicodeObj

open PyLean

/-- `PyUnicode_DecodeUTF7`, unicodeobject.c:4610-4615: the stateful decoder with `consumed` NULL,
so `final`, keeping only the text. -/
def pyDecodeUTF7 (b : Bytes) (H : DH) (fuel : Nat) : Py Str :=
  (utf7DecodeX b H true fuel).map Prod.fst

theorem prepend_err {w : Str} {x : U7Res} {o : Str} {s e : Nat} {r : String}
    (h : x.prepend w = .err o s e r) : ∃ o', x = .err o' s e r := by
  cases x with
  | done => simp [U7Res.prepend] at h
  | err o' s' e' r' => simp [U7Res.prepend] at h; obtain ⟨-, rfl, rfl, rfl⟩ := h; exact ⟨o', rfl⟩

/-- The span of every error `u7Spec` reports: one byte above 127 for "unexpected special
character"; otherwise it starts at a "+", and an "unterminated shift sequence" ends at the end of the
input. -/
def ErrShape (b : Bytes) (s e : Nat) (r : String) : Prop :=
  (r = "unexpected special character" ∧ e = s + 1 ∧ ∃ c, 128 ≤ c ∧ (b.drop s).take 1 = [c]) ∨
  (r ≠ "unexpected special character" ∧ (∃ t, (b.drop s).take (e - s) = 43 :: t) ∧
    (r = "unterminated shift sequence" → e = b.length))

theorem spec_err_shape (final : Bool) (b : Bytes) : ∀ (N pos : Nat) (rest : List Nat),
    rest.length ≤ N → rest = b.drop pos →
    ∀ o s e r, u7Spec final pos rest = .err o s e r → ErrShape b s e r := by
  intro N
  induction N with
  | zero =>
    intro pos rest hl hr o s e r h
    cases rest with
    | nil => rw [u7Spec] at h; cases h
    | cons => simp at hl
  | succ N ih =>
    intro pos rest hl hr o s e r h
    cases rest with
    | nil => rw [u7Spec] at h; cases h
    | cons c t =>
      simp only [List.length_cons] at hl
      rw [u7Spec] at h
      by_cases hc : c = 43
      · subst hc
        simp only [if_true] at h
        by_cases ha : t.head? = some 45
        · simp only [ha, if_true] at h
          obtain ⟨o', h'⟩ := prepend_err h
          obtain ⟨t', rfl⟩ : ∃ t', t = 45 :: t' := by
            cases t with
            | nil => simp at ha
            | cons d t' => simp at ha; exact ⟨t', by rw [ha]⟩
          exact ih (pos + 2) t' (by simp at hl; omega) (u7_drop_after (l1 := [43, 45]) (by simpa using hr)) o' s e r
            (by simpa using h')
        · simp only [ha, if_false] at h
          by_cases hb : t.head?.map isB64 = some false
          · simp only [hb, if_true] at h
            obtain ⟨rfl, rfl, rfl, rfl⟩ : [] = o ∧ pos = s ∧ pos + 2 = e ∧ "ill-formed sequence" = r := by
              simpa using h
            right
            refine ⟨by decide, ⟨t.take 1, ?_⟩, fun h => absurd h (by decide)⟩
            rw [← hr, show pos + 2 - pos = 1 + 1 by omega]
            rfl
          · simp only [hb, if_false] at h
            have hshape : ∀ k, (b.drop pos).take (k + 1) = 43 :: t.take k := by
              intro k; rw [← hr]; rfl
            split at h
            · rename_i heq
              split at h
              · cases h
              · split at h
                · simp at h
                  obtain ⟨-, rfl, rfl, rfl⟩ := h
                  right
                  refine ⟨by decide, ⟨t.take (t.takeWhile isB64).length, ?_⟩, fun _ => ?_⟩
                  · rw [show pos + 1 + (t.takeWhile isB64).length - pos = (t.takeWhile isB64).length + 1 by omega]
                    exact hshape _
                  · have ht : t.takeWhile isB64 = t := by
                      have := List.takeWhile_append_dropWhile (p := isB64) (l := t)
                      rw [heq, List.append_nil] at this; exact this
                    have hl := congrArg List.length hr
                    simp only [List.length_cons, List.length_drop] at hl
                    rw [ht]; omega
                · cases h
            · rename_i t0 rest' heq
              have hlen : t.length = (t.takeWhile isB64).length + (t0 :: rest').length := by
                rw [← heq, ← List.length_append, List.takeWhile_append_dropWhile]
              have hdrop : t0 :: rest' = b.drop (pos + 1 + (t.takeWhile isB64).length) := by
                rw [← heq]
                exact u7_drop_after (l1 := 43 :: t.takeWhile isB64) (l2 := t.dropWhile isB64)
                  (by rw [← hr]; simp [List.takeWhile_append_dropWhile]) |>.trans (by simp [Nat.add_assoc, Nat.add_comm 1])
              split at h
              · simp at h
                obtain ⟨-, rfl, rfl, rfl⟩ := h
                right
                refine ⟨by decide, ⟨t.take ((t.takeWhile isB64).length + 1), ?_⟩, fun h => absurd h (by decide)⟩
                rw [show pos + (t.takeWhile isB64).length + 2 - pos = ((t.takeWhile isB64).length + 1) + 1 by omega]
                exact hshape _
              · split at h
                · simp at h
                  obtain ⟨-, rfl, rfl, rfl⟩ := h
                  right
                  refine ⟨by decide, ⟨t.take ((t.takeWhile isB64).length + 1), ?_⟩, fun h => absurd h (by decide)⟩
                  rw [show pos + (t.takeWhile isB64).length + 2 - pos = ((t.takeWhile isB64).length + 1) + 1 by omega]
                  exact hshape _
                · split at h
                  · rename_i h45
                    subst h45
                    obtain ⟨o', h'⟩ := prepend_err h
                    have hr2 : rest' = b.drop (pos + (t.takeWhile isB64).length + 2) := by
                      rw [show pos + (t.takeWhile isB64).length + 2 = pos + 1 + (t.takeWhile isB64).length + [45].length by simp; omega]
                      exact u7_drop_after (l1 := [45]) (l2 := rest') (b := b) (pos := pos + 1 + (t.takeWhile isB64).length) (by simpa using hdrop)
                    exact ih _ rest' (by simp at hlen; omega) hr2 o' s e r h'
                  · obtain ⟨o', h'⟩ := prepend_err h
                    exact ih _ (t0 :: rest') (by simp at hlen ⊢; omega)
                      (hdrop.trans (by congr 1; omega)) o' s e r h'
      · simp only [hc, if_false] at h
        by_cases hd : c ≤ 127
        · simp only [hd, if_true] at h
          obtain ⟨o', h'⟩ := prepend_err h
          exact ih (pos + 1) t (by omega) (u7_drop_after (l1 := [c]) (by simpa using hr)) o' s e r h'
        · simp only [hd, if_false] at h
          obtain ⟨-, rfl, rfl, rfl⟩ : [] = o ∧ pos = s ∧ pos + 1 = e ∧ "unexpected special character" = r := by
            simpa using h
          left
          refine ⟨rfl, rfl, c, by omega, ?_⟩
          rw [← hr]; rfl

/-- `PyUnicode_DecodeUTF7Stateful`, for every byte string, `final` flag and error handler
(standard, missing, or a user function that may raise, return junk, return any position, or
replace `exc.object`):

* `utf7DecodeX` is `u7Run` from position 0 (the empty input gives `('', 0)` either way), and
  `PyUnicode_DecodeUTF7` is its text with `final`;
* `u7Run` from any position `q` is what RFC 2152 (`u7Spec`) reads from `q`: with no error, the
  text and the bytes consumed (with `final = false` and a shift open at the end, up to its "+");
  otherwise the handler is called once, with the span and reason `u7Spec` gives and the text
  before the error written, its exception is the result, and decoding goes on with `u7Run` at the
  position it returns, in the object it leaves, with its replacement written. `size` is the length
  of the object the call started with: an "unterminated shift sequence" is reported as ending
  there (`endinpos = size`, unicodeobject.c:4779), which is the end of the input unless a handler
  replaced `exc.object` with one of another length;
* every error span is one byte above 127 ("unexpected special character") or starts at a "+",
  and an "unterminated shift sequence" ends at the end of the input.

`k` is the number of rounds used before the call; with `fuel` above twice what is left, the
loop never runs out first. -/
def Utf7DecodeExact : Prop :=
  ∀ (H : DH) (final : Bool),
    (∀ (b : Bytes) (fuel : Nat), 0 < fuel → utf7DecodeX b H final fuel = u7Run H final b.length fuel b [] 0 []) ∧
    (∀ (b : Bytes) (fuel : Nat), 0 < fuel →
      pyDecodeUTF7 b H fuel = (u7Run H true b.length fuel b [] 0 []).map Prod.fst) ∧
    (∀ (size : Nat) (input : Bytes) (hist : List DecView) (q : Nat) (out : Str) (fuel : Nat),
      2 * (input.length - q) + 2 ≤ fuel →
      ∃ k, k ≤ 2 * (input.length - q) + 1 ∧
        u7Run H final size fuel input hist q out =
          U7Out H final size (fuel - k) input hist out (u7Spec final q (input.drop q))) ∧
    (∀ (input : Bytes) (q : Nat) (o : Str) (s e : Nat) (r : String),
      u7Spec final q (input.drop q) = .err o s e r → ErrShape input s e r)

theorem utf7DecodeX_run (H : DH) (final : Bool) (b : Bytes) (fuel : Nat) (hf : 0 < fuel) :
    utf7DecodeX b H final fuel = u7Run H final b.length fuel b [] 0 [] := by
  rw [utf7DecodeX_eq]
  unfold u7Run
  split
  · rename_i h
    have : b = [] := List.isEmpty_iff.mp h
    subst this
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp [utf7LoopX, u7Finish]
  · rfl

theorem utf7DecodeExact_proven : Utf7DecodeExact := by
  intro H final
  refine ⟨fun b fuel hf => utf7DecodeX_run H final b fuel hf,
    fun b fuel hf => by unfold pyDecodeUTF7; rw [utf7DecodeX_run H true b fuel hf], ?_, ?_⟩
  · intro size input hist q out fuel hf
    obtain ⟨k, hk, he⟩ := u7_main H final size input _ q (input.drop q) {} out hist fuel (Nat.le_refl _) rfl rfl
      (by simp; omega)
    exact ⟨k, by simpa using hk, he⟩
  · intro input q o s e r h
    exact spec_err_shape final input _ q (input.drop q) (Nat.le_refl _) rfl o s e r h

/-- With the strict handler (`errors='strict'`), the decoder raises
`UnicodeDecodeError('utf7', b, start, end, reason)` for exactly the first error RFC 2152 reading
finds, and otherwise returns the text and the bytes consumed. -/
def Utf7DecodeStrict : Prop :=
  ∀ (b : Bytes) (final : Bool) (fuel : Nat), 2 * b.length + 2 ≤ fuel →
    utf7DecodeX b (.std .strict) final fuel =
      match u7Spec final 0 b with
      | .done o n => .ok (o, n)
      | .err _ s e r => .error (decodeError "utf7" b s e r)

theorem utf7DecodeStrict_proven : Utf7DecodeStrict := by
  intro b final fuel hf
  rw [utf7DecodeX_run _ _ _ _ (by omega)]
  obtain ⟨k, -, hk⟩ := (utf7DecodeExact_proven (.std .strict) final).2.2.1 b.length b [] 0 [] fuel
    (by simp; omega)
  rw [hk]
  simp only [List.drop_zero]
  have hshape := fun o s e r h => spec_err_shape final b _ 0 b (Nat.le_refl _) rfl o s e r h
  revert hshape
  cases u7Spec final 0 b with
  | done o n => intro; rfl
  | err o s e r =>
    intro hshape
    have he : (if r = "unterminated shift sequence" then b.length else e) = e := by
      split
      · rename_i hr
        rcases hshape o s e r rfl with ⟨hr2, -⟩ | ⟨-, -, hu⟩
        · rw [hr] at hr2; exact absurd hr2 (by decide)
        · exact (hu hr).symm
      · rfl
    simp only [U7Out, he]
    rfl

/-- What each standard handler does at an error `u7Spec` reports, from `u7Resume`: strict raises
the `UnicodeDecodeError`; ignore goes on after the span, replace writes U+FFFD, backslashreplace
writes `\xhh` for each byte of the span; surrogateescape writes U+DC00+x for the byte of an
"unexpected special character" and goes on after it, and raises the error for every other reason
(those spans start with "+", below 128); surrogatepass raises it (UTF-7 is not one of its
encodings); xmlcharrefreplace and namereplace refuse a decode error with TypeError. With
`Utf7DecodeExact` applied again at the position it goes on from, this is the whole output. -/
def Utf7DecodeStd : Prop :=
  ∀ (size : Nat) (b : Bytes) (final : Bool) (q : Nat) (o : Str) (s e : Nat) (r : String),
    u7Spec final q (b.drop q) = .err o s e r →
    ∀ (fuel : Nat) (hist : List DecView) (out : Str),
      let res (h : ErrHandler) := u7Resume (.std h) final size fuel b hist r s e out
      let go (h : ErrHandler) (p : Nat) (w : Str) := u7Run (.std h) final size fuel b hist p (out ++ w)
      let err := decodeError "utf7" b s e r
      res .strict = .error err ∧
      res .ignore = go .ignore e [] ∧
      res .replace = go .replace e [0xFFFD] ∧
      res .backslashreplace =
        go .backslashreplace e (((b.drop s).take (e - s)).flatMap fun x => [0x5C, 0x78] ++ hexDigits 2 x) ∧
      res .surrogateescape =
        (if r = "unexpected special character" then go .surrogateescape (s + 1) [0xDC00 + b.getD s 0]
         else .error err) ∧
      res .surrogatepass = .error err ∧
      res .xmlcharrefreplace = .error (wrongExceptionType "UnicodeDecodeError") ∧
      res .namereplace = .error (wrongExceptionType "UnicodeDecodeError")

theorem utf7DecodeStd_proven : Utf7DecodeStd := by
  intro size b final q o s e r h fuel hist out
  have hs := spec_err_shape final b _ q (b.drop q) (Nat.le_refl _) rfl o s e r h
  simp only [u7Resume, handlerStep, decodeHandlerCall]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try (first | rfl | trivial | (simp; done))
  rcases hs with ⟨hr, he, c, hc, hb⟩ | ⟨hr, ⟨t, ht⟩, -⟩
  · subst he
    simp only [hr, if_true, show s + 1 - s = 1 by omega, hb]
    have hg : b.getD s 0 = c := by
      have : (b.drop s).head? = some c := by
        cases hd : b.drop s with
        | nil => rw [hd] at hb; simp at hb
        | cons x xs => rw [hd] at hb; simp at hb; simp [hb]
      rw [List.head?_drop] at this
      simp [List.getD_eq_getElem?_getD, this]
    have hn : ¬ c < 128 := by omega
    rw [hg]
    simp [escapeRun, hn]
    rw [Nat.add_comm c]
  · simp only [hr, if_false, ht]
    simp [escapeRun]

end PyLean.UnicodeObj
