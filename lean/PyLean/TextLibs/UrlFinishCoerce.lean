import PyLean.TextLibs.UrlSpecBytes
import PyLean.TextLibs.UrlExtra

/-!
`_coerce_args` on every argument list (the second loop too, when no argument is true),
`_encode_result` on the `str` that `urlunsplit`/`urlunparse` build from `bytes` components, and
`geturl()` of every `SplitResult` and `ParseResult` (and their `Bytes` twins), whatever its
`_keep_empty`.
-/

namespace PyLean.TextLibs.Url

open PyLean

set_option linter.unusedSimpArgs false

/-! ## `_coerce_args`, Lib/urllib/parse.py:120-141 -/

/-- The kind `_coerce_args` settles on: that of the first true argument (:126-129), else that of
the first argument that is not `None` (:134-138), and `None` when every argument is `None`.
`some true` is `str`. -/
def coerceKind (args : List Arg) : Option Bool :=
  match args.find? (fun a => a.truthy) with
  | some a => some a.isStr
  | none => (args.find? (fun a => a != .none)).map Arg.isStr

theorem firstNotNone_find (args : List Arg) :
    firstNotNone args = (args.find? (fun a => a != .none)).map Arg.isStr := by
  induction args with
  | nil => rfl
  | cons a r ih =>
    cases a with
    | none => simp [firstNotNone, ih]
    | str s => rfl
    | bytes b ba => rfl

theorem find_truthy_isStr (args : List Arg) (k : Bool) (hall : ∀ a ∈ args, a.truthy = true → a.isStr = k)
    (a : Arg) (h : args.find? (fun a => a.truthy) = some a) : a.isStr = k :=
  hall a (List.mem_of_find?_eq_some h) (by simpa using List.find?_some h)

theorem find_truthy_none (args : List Arg) (h : args.find? (fun a => a.truthy) = none) :
    ¬ ∃ a ∈ args, a.truthy = true := by
  rintro ⟨a, ha, ht⟩
  have := List.find?_eq_none.1 h a ha
  simp [ht] at this

/-- Without a true `str` next to a true non-`str`, `_coerce_args` takes the kind of
`coerceKind`: `bytes` decodes, anything else passes the arguments through. -/
theorem coerceArgs_noMix (args : List Arg)
    (hnm : ∀ a ∈ args, ∀ b ∈ args, a.truthy = true → b.truthy = true → a.isStr = b.isStr) :
    coerceArgs args = if coerceKind args = some false then (decodeArgs args).bind (fun vs => .ok (vs, true))
      else .ok (args.map Arg.toV, false) := by
  rcases hf : args.find? (fun a => a.truthy) with _ | a
  · have hno := find_truthy_none args hf
    have hck : coerceKind args = (args.find? (fun a => a != .none)).map Arg.isStr := by
      simp only [coerceKind, hf]
    rw [hck]
    have hm := mixLoop_same true args none (Or.inl rfl) (fun a ha ht => absurd ⟨a, ha, ht⟩ hno)
    rw [if_neg hno] at hm
    unfold coerceArgs
    simp only [bind, Except.bind, hm, firstNotNone_find]
    by_cases hk : (args.find? (fun a => a != .none)).map Arg.isStr = some false
    · rw [hk]
      simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, ite_true]
      rfl
    · have : ((args.find? (fun a => a != .none)).map Arg.isStr != some false) = true := by
        simpa using hk
      simp only [this, ite_true, hk, ite_false]
      rfl
  · have ha := List.mem_of_find?_eq_some hf
    have hat : a.truthy = true := by simpa using List.find?_some hf
    have hck : coerceKind args = some a.isStr := by simp only [coerceKind, hf]
    rw [hck]
    have hall : ∀ b ∈ args, b.truthy = true → b.isStr = a.isStr := fun b hb ht => hnm b hb a ha ht hat
    have hm := mixLoop_same a.isStr args none (Or.inl rfl) hall
    rw [if_pos ⟨a, ha, hat⟩] at hm
    unfold coerceArgs
    simp only [bind, Except.bind, hm]
    cases hs : a.isStr
    · simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, ite_true]
      rfl
    · simp only [ne_eq, reduceCtorEq, not_false_eq_true, bne_iff_ne, ite_true, Option.some.injEq,
        Bool.true_eq_false, ite_false]
      rfl

/-- For every list of arguments (`None`, `str`, `bytes`, `bytearray`): a true `str` next to a
true non-`str` raises `TypeError('Cannot mix str and non-str arguments')` (before any decoding);
otherwise the kind is that of the first true argument, or, when none is true, of the first one
that is not `None`. When that kind is not `bytes` (a `str`, or every argument `None`), the
arguments come back unchanged with the identity (`_noop`) as result coercion; when it is `bytes`,
each true one is decoded with ASCII, every other non-`None` one is `''`, `None` stays, and the
result coercion is `_encode_result`, and a true one with a byte from 128 raises
`UnicodeDecodeError` instead. In particular `urlsplit(b'')` gives a `bytes` result
(`SplitResultBytes(b'', b'', b'', b'', b'')`), `urlunsplit((b'', '', '', '', ''))` is `b''` and
`urlunsplit(('', b'', '', '', ''))` is `''`. Source: the comment at :121-125 ("noop for str
inputs, encoding function otherwise") and the docs ("Attempting to mix str data with bytes or
bytearray in a single function call will raise TypeError, while attempting to pass in non-ASCII
byte values will trigger UnicodeDecodeError"). -/
def CoerceWhole : Prop :=
  (∀ args : List Arg, (∃ a ∈ args, a.truthy = true ∧ a.isStr = true) →
    (∃ a ∈ args, a.truthy = true ∧ a.isStr = false) →
    coerceArgs args = .error (.typeError "Cannot mix str and non-str arguments")) ∧
  (∀ args : List Arg, (∀ a ∈ args, ∀ b ∈ args, a.truthy = true → b.truthy = true → a.isStr = b.isStr) →
    (coerceKind args ≠ some false → coerceArgs args = .ok (args.map Arg.toV, false)) ∧
    (coerceKind args = some false → (∀ a ∈ args, ∀ b ba, a = .bytes b ba → ∀ c ∈ b, c < 128) →
      coerceArgs args = .ok (args.map decodedV, true)) ∧
    (coerceKind args = some false → (∃ a ∈ args, ∃ b ba, a = .bytes b ba ∧ ∃ c ∈ b, 128 ≤ c) →
      (coerceArgs args).raises "UnicodeDecodeError")) ∧
  (∀ args : List Arg, (∃ a ∈ args, a.truthy = true) → coerceKind args = (args.find? (fun a => a.truthy)).map Arg.isStr) ∧
  (∀ args : List Arg, (∀ a ∈ args, a.truthy = false) → coerceKind args = (args.find? (fun a => a != .none)).map Arg.isStr) ∧
  urlsplit id (fun _ => none) (.bytes [] false) .none true false =
    .ok { fields := [some [], some [], some [], some [], some []], isBytes := true, keep := some false } ∧
  urlunsplit { parts := [.bytes [] false, .str [], .str [], .str [], .str []], keep := none } none = .ok (.bytes [] false) ∧
  urlunsplit { parts := [.str [], .bytes [] false, .str [], .str [], .str []], keep := none } none = .ok (.str [])

theorem coerceWhole_proven : CoerceWhole := by
  refine ⟨coerceSpec_proven.1, ?_, ?_, ?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · intro args hnm
    have hc := coerceArgs_noMix args hnm
    refine ⟨?_, ?_, ?_⟩
    · intro hk; rw [hc, if_neg hk]
    · intro hk ha
      have hs : ∀ a ∈ args, a.truthy = true → a.isStr = false := by
        intro a ha' ht
        rcases hf : args.find? (fun a => a.truthy) with _ | b
        · exact absurd ⟨a, ha', ht⟩ (find_truthy_none args hf)
        · simp only [coerceKind, hf] at hk
          have hb := List.mem_of_find?_eq_some hf
          have hbt : b.truthy = true := by simpa using List.find?_some hf
          rw [hnm a ha' b hb ht hbt]; simpa using hk
      rw [hc, if_pos hk, decodeArgs_ok args hs ha]; rfl
    · intro hk hn
      have hs : ∀ a ∈ args, a.truthy = true → a.isStr = false := by
        intro a ha' ht
        rcases hf : args.find? (fun a => a.truthy) with _ | b
        · exact absurd ⟨a, ha', ht⟩ (find_truthy_none args hf)
        · simp only [coerceKind, hf] at hk
          have hb := List.mem_of_find?_eq_some hf
          have hbt : b.truthy = true := by simpa using List.find?_some hf
          rw [hnm a ha' b hb ht hbt]; simpa using hk
      rw [hc, if_pos hk]
      exact raises_bind _ _ _ (decodeArgs_raises args hs hn)
  · intro args ⟨a, ha, ht⟩
    rcases hf : args.find? (fun a => a.truthy) with _ | b
    · exact absurd ⟨a, ha, ht⟩ (find_truthy_none args hf)
    · simp only [coerceKind, hf, Option.map_some]
  · intro args hall
    have : args.find? (fun a => a.truthy) = none := by
      rw [List.find?_eq_none]; intro a ha; simp [hall a ha]
    simp only [coerceKind, this]

/-! ## `urlunsplit`/`urlunparse` on `bytes` components: `_encode_result` on their `str` -/

/-- A part of an all-`bytes` tuple: `None`, or a `bytes`/`bytearray` of ASCII bytes. -/
def AsciiBytesPart (a : Arg) : Prop := a = .none ∨ ∃ b ba, a = .bytes b ba ∧ ∀ c ∈ b, c < 128

/-- The same tuple with each `bytes` part replaced by the `str` it decodes to. -/
def decodePart : Arg → Arg
  | .bytes b _ => .str b
  | a => a

/-- `s.encode('ascii')` of a `str` result as an `Arg`. -/
def encArg : Arg → Arg
  | .str s => .bytes s false
  | a => a

/-- A value of `urlunsplit`'s body: `None` or an ASCII `str`. -/
def AsciiO (o : Option Str) : Prop := ∀ t, o = some t → ∀ c ∈ t, c < 128

theorem urlunsplitCore_noneUrl (s n q f : Option Str) :
    ∃ e, urlunsplitCore (lift s) (lift n) none (lift q) (lift f) = .error e := by
  cases n <;> simp [urlunsplitCore, lift, add, truthy, sliceIsSlashes, bind, Except.bind, pure, Except.pure]

/-- `_urlunsplit` on `None`s and ASCII `str`s returns an ASCII `str` or raises. -/
theorem urlunsplitCore_asciiO (s n u q f : Option Str) (hs : AsciiO s) (hn : AsciiO n) (hu : AsciiO u)
    (hq : AsciiO q) (hf : AsciiO f) (r : Option V) (h : urlunsplitCore (lift s) (lift n) (lift u) (lift q) (lift f) = .ok r) :
    ∃ t, r = some (.s t) ∧ ∀ c ∈ t, c < 128 := by
  cases u with
  | none =>
    obtain ⟨e, he⟩ := urlunsplitCore_noneUrl s n q f
    have h' : urlunsplitCore (lift s) (lift n) none (lift q) (lift f) = .ok r := h
    rw [he] at h'; cases h'
  | some p =>
    have hl := urlunsplitCore_lift s n p q f
    simp only [lift, Option.map_some] at h hl
    rw [hl] at h; cases h
    refine ⟨_, rfl, unsplitPure_ascii s n p q f ?_⟩
    intro y hy t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl
    · exact hs t ht
    · exact hn t ht
    · exact hu t ht
    · exact hq t ht
    · exact hf t ht

end PyLean.TextLibs.Url
