import PyLean.TextLibs.UrlFinishCoerce

/-!
`_encode_result` on the `str` that `urlunsplit` and `urlunparse` build from `bytes` components:
their `bytes` path against their `str` path.
-/

namespace PyLean.TextLibs.Url

open PyLean

set_option linter.unusedSimpArgs false

theorem fixNetloc_liftO (s n u : Option Str) (hn : AsciiO n) :
    ∃ o, fixNetloc (lift s) (lift n) (lift u) = lift o ∧ AsciiO o := by
  unfold fixNetloc
  split
  · split
    · exact ⟨some [], rfl, fun t ht => by cases ht; simp⟩
    · exact ⟨none, rfl, fun t ht => by cases ht⟩
  · exact ⟨n, rfl, hn⟩

theorem noneIfFalse_liftO (x : Option Str) (hx : AsciiO x) : ∃ o, noneIfFalse (lift x) = lift o ∧ AsciiO o := by
  refine ⟨dropE x, noneIfFalse_lift x, ?_⟩
  intro t ht
  rcases x with _ | _ | ⟨a, r⟩ <;> simp [dropE] at ht
  subst ht; exact hx _ rfl

theorem pyStr_liftO (x : Option Str) (hx : AsciiO x) : ∀ c ∈ pyStr (lift x), c < 128 := by
  cases x with
  | none => exact allLt_lit _ rfl
  | some t => exact hx t rfl

/-- `_encode_result` (and `_noop`) on a value of `urlunsplit`'s body. -/
theorem coerceStr_ascii (t : Str) (ht : ∀ c ∈ t, c < 128) :
    coerceStr true (some (.s t)) = (coerceStr false (some (.s t))).map encArg := by
  simp [coerceStr, asciiEnc, ucs1Encode_below t 128 .strict noNames ht, Except.map, encArg]

/-- The body of `urlunsplit` after `_coerce_args`, :666-681, without `_coerce_result`. -/
def unsplitAfter (c : Comp) (keepEmpty : Option Bool) (vs : List (Option V)) : Py (Option V) :=
  match vs with
  | [scheme, netloc, url, query, fragment] => do
    let keep ← keepOf c keepEmpty
    let (scheme, netloc, query, fragment) := if !keep then
        (noneIfFalse scheme, fixNetloc scheme netloc url, noneIfFalse query, noneIfFalse fragment)
      else (scheme, netloc, query, fragment)
    urlunsplitCore scheme netloc url query fragment
  | _ => throw (unpackErr 6 (vs.length + 1))

/-- The body of `urlunparse` after `_coerce_args`, :636-654, without `_coerce_result`. -/
def unparseAfter (c : Comp) (keepEmpty : Option Bool) (vs : List (Option V)) : Py (Option V) :=
  match vs with
  | [scheme, netloc, url, params, query, fragment] => do
    let keep ← keepOf c keepEmpty
    let (scheme, netloc, params, query, fragment) := if !keep then
        (noneIfFalse scheme, fixNetloc scheme netloc url, noneIfFalse params, noneIfFalse query,
          noneIfFalse fragment)
      else (scheme, netloc, params, query, fragment)
    let url := if params.isSome then some (.s (pyStr url ++ [59] ++ pyStr params)) else url
    urlunsplitCore scheme netloc url query fragment
  | _ => throw (unpackErr 7 (vs.length + 1))

theorem urlunsplit_after (c : Comp) (ke : Option Bool) (vs : List (Option V)) (isB : Bool)
    (h : coerceArgs c.parts = .ok (vs, isB)) :
    urlunsplit c ke = (unsplitAfter c ke vs).bind (coerceStr isB) := by
  unfold urlunsplit unsplitAfter
  rw [h]
  simp only [bind, Except.bind]
  rcases vs with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, r⟩⟩⟩⟩⟩⟩ <;> try rfl
  all_goals
    cases keepOf c ke with
    | error e => rfl
    | ok keep =>
      simp only

theorem urlunparse_after (c : Comp) (ke : Option Bool) (vs : List (Option V)) (isB : Bool)
    (h : coerceArgs c.parts = .ok (vs, isB)) :
    urlunparse c ke = (unparseAfter c ke vs).bind (coerceStr isB) := by
  unfold urlunparse unparseAfter
  rw [h]
  simp only [bind, Except.bind]
  rcases vs with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, r⟩⟩⟩⟩⟩⟩⟩ <;> try rfl
  all_goals
    cases keepOf c ke with
    | error e => rfl
    | ok keep =>
      simp only

/-- The `str` a part decodes to. -/
def partO : Arg → Option Str
  | .bytes b _ => some b
  | .str s => some s
  | .none => none

theorem decodedV_lift (a : Arg) (ha : AsciiBytesPart a) : decodedV a = lift (partO a) := by
  rcases ha with rfl | ⟨b, ba, rfl, _⟩ <;> rfl

theorem toV_decodePart (a : Arg) (ha : AsciiBytesPart a) : (decodePart a).toV = decodedV a := by
  rcases ha with rfl | ⟨b, ba, rfl, _⟩ <;> rfl

theorem partO_ascii (a : Arg) (ha : AsciiBytesPart a) : AsciiO (partO a) := by
  rcases ha with rfl | ⟨b, ba, rfl, hb⟩
  · intro t ht; cases ht
  · intro t ht; cases ht; exact hb

theorem coerce_bytes_parts (parts : List Arg) (hp : ∀ a ∈ parts, AsciiBytesPart a) (hne : ∃ a ∈ parts, a ≠ .none) :
    coerceArgs parts = .ok (parts.map decodedV, true) ∧
    coerceArgs (parts.map decodePart) = .ok (parts.map decodedV, false) := by
  have hnotstr : ∀ a ∈ parts, a.isStr = false := by
    intro a ha; rcases hp a ha with rfl | ⟨b, ba, rfl, _⟩ <;> rfl
  have hnm : ∀ a ∈ parts, ∀ b ∈ parts, a.truthy = true → b.truthy = true → a.isStr = b.isStr := by
    intro a ha b hb _ _; rw [hnotstr a ha, hnotstr b hb]
  have hkind : coerceKind parts = some false := by
    rcases hf : parts.find? (fun a => a.truthy) with _ | a
    · obtain ⟨a, ha, han⟩ := hne
      rcases hg : parts.find? (fun a => a != .none) with _ | b
      · have := List.find?_eq_none.1 hg a ha; simp [han] at this
      · simp [coerceKind, hf, hg, hnotstr b (List.mem_of_find?_eq_some hg)]
    · simp [coerceKind, hf, hnotstr a (List.mem_of_find?_eq_some hf)]
  constructor
  · rw [(coerceWhole_proven.2.1 parts hnm).2.1 hkind (by
      intro a ha b ba hab
      rcases hp a ha with h | ⟨b', ba', h, hb⟩
      · rw [h] at hab; cases hab
      · rw [h] at hab; cases hab; exact hb)]
  · have hs : ∀ a ∈ parts.map decodePart, a.isStr = true ∨ a = .none := by
      intro a ha
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
      rcases hp x hx with rfl | ⟨b, ba, rfl, _⟩
      · exact Or.inr rfl
      · exact Or.inl rfl
    have hnm' : ∀ a ∈ parts.map decodePart, ∀ b ∈ parts.map decodePart, a.truthy = true → b.truthy = true →
        a.isStr = b.isStr := by
      intro a ha b hb hat hbt
      rcases hs a ha with h1 | h1
      · rcases hs b hb with h2 | h2
        · rw [h1, h2]
        · subst h2; cases hbt
      · subst h1; cases hat
    have hk' : coerceKind (parts.map decodePart) ≠ some false := by
      rcases hf : (parts.map decodePart).find? (fun a => a.truthy) with _ | a
      · rcases hg : (parts.map decodePart).find? (fun a => a != .none) with _ | b
        · simp [coerceKind, hf, hg]
        · rcases hs b (List.mem_of_find?_eq_some hg) with h | h
          · simp [coerceKind, hf, hg, h]
          · have := List.find?_some hg; subst h; simp at this
      · rcases hs a (List.mem_of_find?_eq_some hf) with h | h
        · simp [coerceKind, hf, h]
        · have := List.find?_some hf; subst h; simp [Arg.truthy] at this
    rw [(coerceWhole_proven.2.1 _ hnm').1 hk', List.map_map]
    congr 2
    apply List.map_congr_left
    intro a ha
    exact toV_decodePart a (hp a ha)

theorem unsplitAfter_ascii (c : Comp) (ke : Option Bool) (os : List (Option Str)) (ho : ∀ o ∈ os, AsciiO o)
    (r : Option V) (h : unsplitAfter c ke (os.map lift) = .ok r) : ∃ t, r = some (.s t) ∧ ∀ x ∈ t, x < 128 := by
  match os, ho, h with
  | [s, n, u, q, f], ho, h =>
    have hs := ho s (by simp); have hn := ho n (by simp); have hu := ho u (by simp)
    have hq := ho q (by simp); have hf := ho f (by simp)
    simp only [unsplitAfter, List.map_cons, List.map_nil, bind, Except.bind] at h
    cases hk : keepOf c ke with
    | error e => rw [hk] at h; cases h
    | ok keep =>
      rw [hk] at h
      cases keep
      · simp only [Bool.not_false, ite_true] at h
        obtain ⟨s', hs1, hs2⟩ := noneIfFalse_liftO s hs
        obtain ⟨n', hn1, hn2⟩ := fixNetloc_liftO s n u hn
        obtain ⟨q', hq1, hq2⟩ := noneIfFalse_liftO q hq
        obtain ⟨f', hf1, hf2⟩ := noneIfFalse_liftO f hf
        rw [hs1, hn1, hq1, hf1] at h
        exact urlunsplitCore_asciiO s' n' u q' f' hs2 hn2 hu hq2 hf2 r h
      · simp only [Bool.not_true, Bool.false_eq_true, ite_false] at h
        exact urlunsplitCore_asciiO s n u q f hs hn hu hq hf r h
  | [], _, h => simp [unsplitAfter, throw, throwThe, MonadExceptOf.throw] at h
  | [_], _, h => simp [unsplitAfter, throw, throwThe, MonadExceptOf.throw] at h
  | [_, _], _, h => simp [unsplitAfter, throw, throwThe, MonadExceptOf.throw] at h
  | [_, _, _], _, h => simp [unsplitAfter, throw, throwThe, MonadExceptOf.throw] at h
  | [_, _, _, _], _, h => simp [unsplitAfter, throw, throwThe, MonadExceptOf.throw] at h
  | _ :: _ :: _ :: _ :: _ :: _ :: _, _, h => simp [unsplitAfter, throw, throwThe, MonadExceptOf.throw] at h

theorem unparseAfter_ascii (c : Comp) (ke : Option Bool) (os : List (Option Str)) (ho : ∀ o ∈ os, AsciiO o)
    (r : Option V) (h : unparseAfter c ke (os.map lift) = .ok r) : ∃ t, r = some (.s t) ∧ ∀ x ∈ t, x < 128 := by
  match os, ho, h with
  | [s, n, u, a, q, f], ho, h =>
    have hs := ho s (by simp); have hn := ho n (by simp); have hu := ho u (by simp)
    have ha := ho a (by simp); have hq := ho q (by simp); have hf := ho f (by simp)
    have hurl : ∀ (a' : Option Str), AsciiO a' →
        ∃ u', (if (lift a').isSome = true then some (V.s (pyStr (lift u) ++ [59] ++ pyStr (lift a'))) else lift u) =
          lift u' ∧ AsciiO u' := by
      intro a' ha'
      cases a' with
      | none => exact ⟨u, rfl, hu⟩
      | some x =>
        refine ⟨some (pyStr (lift u) ++ [59] ++ pyStr (lift (some x))), rfl, ?_⟩
        intro t ht
        cases ht
        exact allLt_app (allLt_app (pyStr_liftO u hu) (allLt_lit _ rfl)) (pyStr_liftO _ ha')
    simp only [unparseAfter, List.map_cons, List.map_nil, bind, Except.bind] at h
    cases hk : keepOf c ke with
    | error e => rw [hk] at h; cases h
    | ok keep =>
      rw [hk] at h
      cases keep
      · simp only [Bool.not_false, ite_true] at h
        obtain ⟨s', hs1, hs2⟩ := noneIfFalse_liftO s hs
        obtain ⟨n', hn1, hn2⟩ := fixNetloc_liftO s n u hn
        obtain ⟨a', ha1, ha2⟩ := noneIfFalse_liftO a ha
        obtain ⟨q', hq1, hq2⟩ := noneIfFalse_liftO q hq
        obtain ⟨f', hf1, hf2⟩ := noneIfFalse_liftO f hf
        rw [hs1, hn1, ha1, hq1, hf1] at h
        obtain ⟨u', hu1, hu2⟩ := hurl a' ha2
        rw [hu1] at h
        exact urlunsplitCore_asciiO s' n' u' q' f' hs2 hn2 hu2 hq2 hf2 r h
      · simp only [Bool.not_true, Bool.false_eq_true, ite_false] at h
        obtain ⟨u', hu1, hu2⟩ := hurl a ha
        rw [hu1] at h
        exact urlunsplitCore_asciiO s n u' q f hs hn hu2 hq hf r h
  | [], _, h => simp [unparseAfter, throw, throwThe, MonadExceptOf.throw] at h
  | [_], _, h => simp [unparseAfter, throw, throwThe, MonadExceptOf.throw] at h
  | [_, _], _, h => simp [unparseAfter, throw, throwThe, MonadExceptOf.throw] at h
  | [_, _, _], _, h => simp [unparseAfter, throw, throwThe, MonadExceptOf.throw] at h
  | [_, _, _, _], _, h => simp [unparseAfter, throw, throwThe, MonadExceptOf.throw] at h
  | [_, _, _, _, _], _, h => simp [unparseAfter, throw, throwThe, MonadExceptOf.throw] at h
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, _, h => simp [unparseAfter, throw, throwThe, MonadExceptOf.throw] at h

/-- For every tuple of `None`s and ASCII `bytes`/`bytearray`s with at least one `bytes`, every
`keep_empty` and every `_keep_empty`: `urlunsplit` and `urlunparse` give what they give on the
tuple with each `bytes` decoded, encoded back by `_encode_result` (a `bytes`, never the `str`),
and raise the same errors; and a component with a byte from 128 raises `UnicodeDecodeError`.
With `BytesTwin` and `ParseBytesTwin` (the result objects of `urlsplit`, `urlparse`, `urldefrag`)
these are every use of `_encode_result`. Source: (a), the `bytes` path against the `str` path;
the docs' "Parsing ASCII Encoded Bytes" ("the return value will also always be bytes"). -/
def UnsplitBytesTwin : Prop :=
  (∀ (parts : List Arg) (k ke : Option Bool), (∀ a ∈ parts, AsciiBytesPart a) → (∃ a ∈ parts, a ≠ .none) →
    urlunsplit { parts, keep := k } ke = (urlunsplit { parts := parts.map decodePart, keep := k } ke).map encArg ∧
    urlunparse { parts, keep := k } ke = (urlunparse { parts := parts.map decodePart, keep := k } ke).map encArg) ∧
  (∀ (parts : List Arg) (k ke : Option Bool), (∀ a ∈ parts, a = .none ∨ ∃ b ba, a = .bytes b ba) →
    (∃ a ∈ parts, ∃ b ba, a = .bytes b ba ∧ ∃ c ∈ b, 128 ≤ c) →
    (urlunsplit { parts, keep := k } ke).raises "UnicodeDecodeError" ∧
    (urlunparse { parts, keep := k } ke).raises "UnicodeDecodeError")

theorem unsplitBytesTwin_proven : UnsplitBytesTwin := by
  refine ⟨?_, ?_⟩
  · intro parts k ke hp hne
    obtain ⟨hb, hs⟩ := coerce_bytes_parts parts hp hne
    have hvs : parts.map decodedV = (parts.map partO).map lift := by
      rw [List.map_map]; apply List.map_congr_left; intro a ha; exact decodedV_lift a (hp a ha)
    have ho : ∀ o ∈ parts.map partO, AsciiO o := by
      intro o ho; obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ho; exact partO_ascii a (hp a ha)
    constructor
    · rw [urlunsplit_after _ ke _ true hb, urlunsplit_after _ ke _ false hs]
      have heq : unsplitAfter { parts, keep := k } ke (parts.map decodedV) =
          unsplitAfter { parts := parts.map decodePart, keep := k } ke (parts.map decodedV) := rfl
      rw [heq]
      rcases hr : unsplitAfter { parts := parts.map decodePart, keep := k } ke (parts.map decodedV) with e | r
      · rfl
      · rw [hvs] at hr
        obtain ⟨t, rfl, ht⟩ := unsplitAfter_ascii _ ke _ ho r hr
        simp only [Except.bind]
        rw [coerceStr_ascii t ht]
    · rw [urlunparse_after _ ke _ true hb, urlunparse_after _ ke _ false hs]
      have heq : unparseAfter { parts, keep := k } ke (parts.map decodedV) =
          unparseAfter { parts := parts.map decodePart, keep := k } ke (parts.map decodedV) := rfl
      rw [heq]
      rcases hr : unparseAfter { parts := parts.map decodePart, keep := k } ke (parts.map decodedV) with e | r
      · rfl
      · rw [hvs] at hr
        obtain ⟨t, rfl, ht⟩ := unparseAfter_ascii _ ke _ ho r hr
        simp only [Except.bind]
        rw [coerceStr_ascii t ht]
  · intro parts k ke hp hbad
    have hnotstr : ∀ a ∈ parts, a.isStr = false := by
      intro a ha; rcases hp a ha with rfl | ⟨b, ba, rfl⟩ <;> rfl
    have hs : ∀ a ∈ parts, a.truthy = true → a.isStr = false := fun a ha _ => hnotstr a ha
    obtain ⟨a, ha, b, ba, rfl, c, hc, hc128⟩ := hbad
    have ht : (Arg.bytes b ba).truthy = true := by cases b <;> simp_all [Arg.truthy]
    have hco := coerce_decode parts ⟨_, ha, ht⟩ hs
    obtain ⟨e, he, hcl⟩ := decodeArgs_raises parts hs ⟨_, ha, b, ba, rfl, c, hc, hc128⟩
    constructor
    · refine ⟨e, ?_, hcl⟩
      unfold urlunsplit
      simp only [hco, he, bind, Except.bind]
    · refine ⟨e, ?_, hcl⟩
      unfold urlunparse
      simp only [hco, he, bind, Except.bind]

end PyLean.TextLibs.Url
