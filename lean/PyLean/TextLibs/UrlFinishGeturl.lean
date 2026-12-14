import PyLean.TextLibs.UrlFinishTwin

/-!
`geturl()` of every `SplitResult`/`ParseResult` and their `Bytes` twins, for every `_keep_empty`
(unset, `False`, `True`), and `port` on every netloc.
-/

namespace PyLean.TextLibs.Url

open PyLean

set_option linter.unusedSimpArgs false

/-! ## `geturl()`, Lib/urllib/parse.py:334-335 and :341-342 -/

/-- `_coerce_args` on `str`s and `None`s, all of them `None` allowed: the arguments as they are. -/
theorem coerce_strs (os : List (Option Str)) : coerceArgs (os.map toArgStr) = .ok (os.map lift, false) := by
  have hs : ∀ a ∈ os.map toArgStr, a.isStr = true ∨ a = .none := by
    intro a ha
    obtain ⟨x, _, rfl⟩ := List.mem_map.1 ha
    cases x <;> simp [toArgStr, Arg.isStr]
  have hnm : ∀ a ∈ os.map toArgStr, ∀ b ∈ os.map toArgStr, a.truthy = true → b.truthy = true →
      a.isStr = b.isStr := by
    intro a ha b hb hat hbt
    rcases hs a ha with h1 | h1
    · rcases hs b hb with h2 | h2
      · rw [h1, h2]
      · subst h2; cases hbt
    · subst h1; cases hat
  have hk : coerceKind (os.map toArgStr) ≠ some false := by
    rcases hf : (os.map toArgStr).find? (fun a => a.truthy) with _ | a
    · rcases hg : (os.map toArgStr).find? (fun a => a != .none) with _ | b
      · simp [coerceKind, hf, hg]
      · rcases hs b (List.mem_of_find?_eq_some hg) with h | h
        · simp [coerceKind, hf, hg, h]
        · have := List.find?_some hg; subst h; simp at this
    · rcases hs a (List.mem_of_find?_eq_some hf) with h | h
      · simp [coerceKind, hf, h]
      · have := List.find?_some hf; subst h; simp [Arg.truthy] at this
  rw [(coerceWhole_proven.2.1 _ hnm).1 hk, List.map_map]
  congr 2
  apply List.map_congr_left
  intro x _
  exact toV_toArgStr x

theorem urlunsplitCore_noneUrl_type (s n q f : Option Str) :
    (urlunsplitCore (lift s) (lift n) none (lift q) (lift f)).raises "TypeError" := by
  cases n <;> exact ⟨_, rfl, rfl⟩

theorem fixNetloc_none (s n : Option Str) :
    fixNetloc (lift s) (lift n) (lift (none : Option Str)) = lift (fixN s n []) := by
  unfold fixNetloc fixN
  rcases n with _ | _ | ⟨c, m⟩ <;> rcases s with _ | _ | ⟨d, x⟩ <;> simp [lift, truthy, inList, startsSlash]

/-- `if not x: x = None` and the netloc fix of :672-680 on the fields of a `str` result. -/
def splitNorm (k : Option Bool) (s n : Option Str) (p : Str) (q f : Option Str) : Str :=
  if k = some true then unsplitPure s n p q f else unsplitPure (dropE s) (fixN s n p) p (dropE q) (dropE f)

/-- For every `SplitResult` (`str` fields, `None` allowed) and every `_keep_empty` (unset,
`False`, `True`): `geturl()` is `urlunsplit(self)` with `keep_empty` unspecified, so it never
raises the `keep_empty=True` refusal: a result with `_keep_empty` true joins every component that
is not `None`; any other (a default `missing_as_none=False` result, or one built directly) first
drops the false components, keeping an empty netloc only for a `uses_netloc` scheme with an empty
or `/`-path; a `None` path raises `TypeError`. A `SplitResultBytes` with ASCII fields gives the
`bytes` of what the `str` result gives (errors included), and one with a byte from 128 raises
`UnicodeDecodeError`. Source: the docs of `geturl()` ("Return the re-combined version of the
original URL as a string. This may differ from the original URL in that ... empty components may
be dropped"), and the docs of `urlunsplit` and `missing_as_none`. -/
def SplitGeturlSpec : Prop :=
  (∀ (s n : Option Str) (p : Str) (q f : Option Str) (k : Option Bool),
    splitGeturl { fields := [s, n, some p, q, f], isBytes := false, keep := k } = .ok (.str (splitNorm k s n p q f))) ∧
  (∀ (s n q f : Option Str) (k : Option Bool),
    (splitGeturl { fields := [s, n, none, q, f], isBytes := false, keep := k }).raises "TypeError") ∧
  (∀ (fields : List (Option Str)) (k : Option Bool), fields.length = 5 → (∀ x, some x ∈ fields → ∀ c ∈ x, c < 128) →
    splitGeturl { fields, isBytes := true, keep := k } = (splitGeturl { fields, isBytes := false, keep := k }).map encArg) ∧
  (∀ (fields : List (Option Str)) (k : Option Bool), (∃ x, some x ∈ fields ∧ ∃ c ∈ x, 128 ≤ c) →
    (splitGeturl { fields, isBytes := true, keep := k }).raises "UnicodeDecodeError")

/-- `geturl()` of a `ParseResult` (:341-342): as for `SplitResult`, with `;params` appended to the
path when the params (after dropping a false one, unless `_keep_empty` is true) are not `None`; a
`None` path then reads `None` (`'%s;%s' % (url, params)`), and without params raises
`TypeError`. -/
def ParseGeturlSpec : Prop :=
  (∀ (s n : Option Str) (p : Str) (a q f : Option Str) (k : Option Bool),
    parseGeturl { fields := [s, n, some p, a, q, f], isBytes := false, keep := k } =
      .ok (.str (if k = some true then unsplitPure s n (p ++ opt 59 a) q f
        else unsplitPure (dropE s) (fixN s n p) (p ++ opt 59 (dropE a)) (dropE q) (dropE f)))) ∧
  (∀ (s n a q f : Option Str) (k : Option Bool), (if k = some true then a else dropE a) = none →
    (parseGeturl { fields := [s, n, none, a, q, f], isBytes := false, keep := k }).raises "TypeError") ∧
  (∀ (s n a q f : Option Str) (x : Str) (k : Option Bool), (if k = some true then a else dropE a) = some x →
    parseGeturl { fields := [s, n, none, a, q, f], isBytes := false, keep := k } =
      .ok (.str (if k = some true then unsplitPure s n (cs "None" ++ 59 :: x) q f
        else unsplitPure (dropE s) (fixN s n []) (cs "None" ++ 59 :: x) (dropE q) (dropE f)))) ∧
  (∀ (fields : List (Option Str)) (k : Option Bool), fields.length = 6 → (∀ x, some x ∈ fields → ∀ c ∈ x, c < 128) →
    parseGeturl { fields, isBytes := true, keep := k } = (parseGeturl { fields, isBytes := false, keep := k }).map encArg) ∧
  (∀ (fields : List (Option Str)) (k : Option Bool), (∃ x, some x ∈ fields ∧ ∃ c ∈ x, 128 ≤ c) →
    (parseGeturl { fields, isBytes := true, keep := k }).raises "UnicodeDecodeError")

theorem keepOf_none (c : Comp) : keepOf c none = .ok (c.keep.getD false) := rfl

theorem getD_false_iff (k : Option Bool) : (k.getD false = true) ↔ k = some true := by
  rcases k with _ | _ | _ <;> simp

theorem toComp_bytes (fields : List (Option Str)) (k : Option Bool) :
    ({ fields, isBytes := true, keep := k } : Res).toComp =
      { parts := fields.map (fun f => match f with | none => .none | some x => .bytes x false), keep := k } := by
  simp only [Res.toComp, ite_true]
  rfl

theorem decodePart_toComp (fields : List (Option Str)) :
    (fields.map (fun f => match f with | none => Arg.none | some x => .bytes x false)).map decodePart =
      fields.map toArgStr := by
  rw [List.map_map]; apply List.map_congr_left; intro x _; cases x <;> rfl

theorem bytes_geturl_common (fields : List (Option Str)) (k : Option Bool)
    (hasc : ∀ x, some x ∈ fields → ∀ c ∈ x, c < 128)
    (g : Comp → Option Bool → Py Arg) (hg : ∀ parts, (∀ a ∈ parts, AsciiBytesPart a) → (∃ a ∈ parts, a ≠ .none) →
      g { parts, keep := k } none = (g { parts := parts.map decodePart, keep := k } none).map encArg)
    (hnone : (∀ x ∈ fields, x = none) → ∃ e, g { parts := fields.map toArgStr, keep := k } none = .error e) :
    g ({ fields, isBytes := true, keep := k } : Res).toComp none =
      (g ({ fields, isBytes := false, keep := k } : Res).toComp none).map encArg := by
  rw [toComp_bytes, toComp_str]
  have hp : ∀ a ∈ fields.map (fun f => match f with | none => Arg.none | some x => .bytes x false), AsciiBytesPart a := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
    cases x with
    | none => exact Or.inl rfl
    | some t => exact Or.inr ⟨t, false, rfl, hasc t hx⟩
  by_cases hex : ∃ x, some x ∈ fields
  · obtain ⟨x, hx⟩ := hex
    rw [hg _ hp ⟨_, List.mem_map.2 ⟨some x, hx, rfl⟩, by simp⟩, decodePart_toComp]
  · have hall : ∀ x ∈ fields, x = none := by
      intro x hx; cases x with
      | none => rfl
      | some t => exact absurd ⟨t, hx⟩ hex
    have he : fields.map (fun f => match f with | none => Arg.none | some x => .bytes x false) = fields.map toArgStr := by
      apply List.map_congr_left; intro x hx; rw [hall x hx]; rfl
    obtain ⟨e, hge⟩ := hnone hall
    rw [he, hge]; rfl

theorem splitGeturlSpec_proven : SplitGeturlSpec := by
  have hU := unsplitSpec_proven.1
  have hnoneP : ∀ (s n q f : Option Str) (k : Option Bool),
      (urlunsplit { parts := [s, n, none, q, f].map toArgStr, keep := k } none).raises "TypeError" := by
    intro s n q f k
    rw [urlunsplit_after _ none _ false (coerce_strs [s, n, none, q, f])]
    apply raises_bind
    simp only [unsplitAfter, List.map_cons, List.map_nil, keepOf_none, bind, Except.bind]
    cases (k.getD false)
    · simp only [Bool.not_false, ite_true]
      rw [noneIfFalse_lift, fixNetloc_none, noneIfFalse_lift, noneIfFalse_lift]
      exact urlunsplitCore_noneUrl_type _ _ _ _
    · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
      exact urlunsplitCore_noneUrl_type _ _ _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s n p q f k
    unfold splitGeturl
    rw [toComp_str]
    unfold splitNorm
    by_cases hk : k = some true
    · rw [if_pos hk]; exact (hU s n p q f k none).2.1 (Or.inr ⟨rfl, hk⟩)
    · rw [if_neg hk]; exact (hU s n p q f k none).2.2 (Or.inr ⟨rfl, hk⟩)
  · intro s n q f k
    unfold splitGeturl
    rw [toComp_str]
    exact hnoneP s n q f k
  · intro fields k hlen hasc
    unfold splitGeturl
    apply bytes_geturl_common fields k hasc urlunsplit
    · intro parts hp hne; exact (unsplitBytesTwin_proven.1 parts k none hp hne).1
    · intro hall
      match fields, hlen, hall with
      | [a, b, c, d, e], _, hall =>
        rw [hall a (by simp), hall b (by simp), hall c (by simp), hall d (by simp), hall e (by simp)]
        obtain ⟨err, he, _⟩ := hnoneP none none none none k
        exact ⟨err, he⟩
  · intro fields k hbad
    unfold splitGeturl
    rw [toComp_bytes]
    refine (unsplitBytesTwin_proven.2 _ k none ?_ ?_).1
    · intro a ha
      obtain ⟨x, _, rfl⟩ := List.mem_map.1 ha
      cases x with
      | none => exact Or.inl rfl
      | some t => exact Or.inr ⟨t, false, rfl⟩
    · obtain ⟨x, hx, hc⟩ := hbad
      exact ⟨_, List.mem_map.2 ⟨some x, hx, rfl⟩, x, false, rfl, hc⟩

theorem parseGeturlSpec_proven : ParseGeturlSpec := by
  have hU := unsplitSpec_proven.2.1
  have hbody : ∀ (s n a q f : Option Str) (k : Option Bool),
      parseGeturl { fields := [s, n, none, a, q, f], isBytes := false, keep := k } =
        (unparseAfter { parts := [s, n, none, a, q, f].map toArgStr, keep := k } none
          ([s, n, none, a, q, f].map lift)).bind (coerceStr false) := by
    intro s n a q f k
    unfold parseGeturl
    rw [toComp_str, urlunparse_after _ none _ false (coerce_strs _)]
  have hpath : ∀ (s n a q f : Option Str) (k : Option Bool),
      unparseAfter { parts := [s, n, none, a, q, f].map toArgStr, keep := k } none ([s, n, none, a, q, f].map lift) =
        if k = some true then
          urlunsplitCore (lift s) (lift n) (if a.isSome then some (.s (cs "None" ++ 59 :: a.getD [])) else none)
            (lift q) (lift f)
        else
          urlunsplitCore (lift (dropE s)) (lift (fixN s n [])) (if (dropE a).isSome then
            some (.s (cs "None" ++ 59 :: (dropE a).getD [])) else none) (lift (dropE q)) (lift (dropE f)) := by
    intro s n a q f k
    simp only [unparseAfter, List.map_cons, List.map_nil, keepOf_none, bind, Except.bind]
    by_cases hk : k = some true
    · rw [if_pos hk, hk]
      simp only [Option.getD_some, Bool.not_true, Bool.false_eq_true, ite_false]
      cases a <;> rfl
    · rw [if_neg hk]
      have hk' : k.getD false = false := by
        cases h : k.getD false
        · rfl
        · exact absurd ((getD_false_iff k).1 h) hk
      rw [hk']
      simp only [Bool.not_false, ite_true]
      rw [noneIfFalse_lift, fixNetloc_none, noneIfFalse_lift, noneIfFalse_lift, noneIfFalse_lift]
      cases dropE a <;> rfl
  have c2 : ∀ (s n a q f : Option Str) (k : Option Bool), (if k = some true then a else dropE a) = none →
      (parseGeturl { fields := [s, n, none, a, q, f], isBytes := false, keep := k }).raises "TypeError" := by
    intro s n a q f k ha
    rw [hbody, hpath]
    apply raises_bind
    by_cases hk : k = some true
    · rw [if_pos hk] at ha ⊢; subst ha
      exact urlunsplitCore_noneUrl_type _ _ _ _
    · rw [if_neg hk] at ha ⊢; rw [ha]
      exact urlunsplitCore_noneUrl_type _ _ _ _
  refine ⟨?_, c2, ?_, ?_, ?_⟩
  · intro s n p a q f k
    unfold parseGeturl
    rw [toComp_str]
    by_cases hk : k = some true
    · rw [if_pos hk]; exact (hU s n p a q f k none).2.1 (Or.inr ⟨rfl, hk⟩)
    · rw [if_neg hk]; exact (hU s n p a q f k none).2.2 (Or.inr ⟨rfl, hk⟩)
  · intro s n a q f x k ha
    rw [hbody, hpath]
    by_cases hk : k = some true
    · rw [if_pos hk] at ha ⊢; subst ha
      rw [if_pos hk]
      have := urlunsplitCore_lift s n (cs "None" ++ 59 :: x) q f
      simp only [Option.isSome_some, ite_true, Option.getD_some]
      rw [this]; rfl
    · rw [if_neg hk] at ha ⊢; rw [ha]
      rw [if_neg hk]
      have := urlunsplitCore_lift (dropE s) (fixN s n []) (cs "None" ++ 59 :: x) (dropE q) (dropE f)
      simp only [Option.isSome_some, ite_true, Option.getD_some]
      rw [this]; rfl
  · intro fields k hlen hasc
    unfold parseGeturl
    apply bytes_geturl_common fields k hasc urlunparse
    · intro parts hp hne; exact (unsplitBytesTwin_proven.1 parts k none hp hne).2
    · intro hall
      match fields, hlen, hall with
      | [a, b, c, d, e, g], _, hall =>
        rw [hall a (by simp), hall b (by simp), hall c (by simp), hall d (by simp), hall e (by simp),
          hall g (by simp)]
        obtain ⟨err, he, _⟩ := c2 none none none none none k (by split <;> rfl)
        unfold parseGeturl at he
        rw [toComp_str] at he
        exact ⟨err, he⟩
  · intro fields k hbad
    unfold parseGeturl
    rw [toComp_bytes]
    refine (unsplitBytesTwin_proven.2 _ k none ?_ ?_).2
    · intro a ha
      obtain ⟨x, _, rfl⟩ := List.mem_map.1 ha
      cases x with
      | none => exact Or.inl rfl
      | some t => exact Or.inr ⟨t, false, rfl⟩
    · obtain ⟨x, hx, hc⟩ := hbad
      exact ⟨_, List.mem_map.2 ⟨some x, hx, rfl⟩, x, false, rfl, hc⟩

/-- `geturl()` on results of `urlsplit`/`urlparse` with `missing_as_none` false and true:
`'http://h/p?'` gives `'http://h/p'` from a default result and `'http://h/p?'` from a
`missing_as_none=True` one; `';x'` under `urlparse` gives `';x'` both ways. -/
def GeturlRuns : Prop :=
  ((urlsplit id (fun _ => none) (.str (cs "http://h/p?")) .none true false).bind splitGeturl = .ok (.str (cs "http://h/p"))) ∧
  ((urlsplit id (fun _ => none) (.str (cs "http://h/p?")) .none true true).bind splitGeturl = .ok (.str (cs "http://h/p?"))) ∧
  ((urlsplit id (fun _ => none) (.str (cs "file:///a")) .none true false).bind splitGeturl = .ok (.str (cs "file:///a"))) ∧
  ((urlsplit id (fun _ => none) (.bytes (cs "//h?#") false) .none true true).bind splitGeturl = .ok (.bytes (cs "//h?#") false)) ∧
  ((urlparse id (fun _ => none) (.str (cs "http://h/a;p?q#")) .none true false).bind parseGeturl = .ok (.str (cs "http://h/a;p?q"))) ∧
  ((urlparse id (fun _ => none) (.str (cs "http://h/a;?q#")) .none true true).bind parseGeturl = .ok (.str (cs "http://h/a;?q#"))) ∧
  splitGeturl { fields := [some (cs "http"), some [], some (cs "p"), none, none], isBytes := false, keep := none } =
    .ok (.str (cs "http:p")) ∧
  parseGeturl { fields := [none, none, none, some (cs "x"), none, none], isBytes := false, keep := none } =
    .ok (.str (cs "None;x"))

theorem geturlRuns_proven : GeturlRuns := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-! ## `port`, :197-207 -/

/-- What `port` does with the text `_hostinfo` gives (`None` without one): `None` stays `None`; a
string of ASCII digits `0`-`9` (both `isdigit()` and `isascii()`) becomes `int(port)`, with
`int`'s 4300-digit `ValueError`, and then must be in 0-65535; anything else raises
`ValueError('Port could not be cast to integer value as ...')`. -/
def portSpec : Option Str → Py (Option Nat)
  | none => .ok none
  | some p =>
    if (∀ c ∈ p, 48 ≤ c ∧ c ≤ 57) ∧ p ≠ [] then
      if 4300 < p.length then .error (.valueError (digitLimitMsg p.length))
      else if digitsVal p ≤ 65535 then .ok (some (digitsVal p))
      else .error (.valueError "Port out of range 0-65535")
    else .error (.valueError "~Port could not be cast to integer value")

/-- For every `str` or `bytes` result and every netloc (a `bytes` netloc has its code points
below 256, a type invariant): `port` is `portSpec` of the port text `_hostinfo` cuts out of the
netloc (which `NetlocAttrSpec` pins: after the last `@`, after the first `:` that follows the host
or the `]`, an empty port `None`). So `'h:abc'` and `'h:١'` (a Unicode digit) raise the cast
error, `'h:'` has no port, `'h:0'` is 0 and `'[::1]:65536'` raises the range error. Source: the
docs of `urlsplit` ("port: Port number as integer, if present"; "Reading the port attribute will
raise a ValueError if an invalid port is specified in the URL"). -/
def PortWhole : Prop :=
  (∀ (fields : List (Option Str)) (k : Option Bool) (b : Bool),
    (b = true → ∀ n, fields.getD 1 none = some n → Lt256 n) →
    port { fields, isBytes := b, keep := k } = portSpec (hostinfoS (fields.getD 1 none)).2) ∧
  ((urlsplit id (fun _ => none) (.str (cs "//h:abc")) .none true false).bind port =
    .error (.valueError "~Port could not be cast to integer value")) ∧
  ((urlsplit id (fun _ => none) (.str [47, 47, 104, 58, 1633]) .none true false).bind port =
    .error (.valueError "~Port could not be cast to integer value")) ∧
  ((urlsplit id (fun _ => none) (.str (cs "//h:")) .none true false).bind port = .ok none) ∧
  ((urlsplit id (fun _ => none) (.str (cs "//h:0")) .none true false).bind port = .ok (some 0)) ∧
  ((urlsplit id (fun _ => none) (.str (cs "//u:1@h:080")) .none true false).bind port = .ok (some 80)) ∧
  ((urlsplit id (fun h => if h = cs "::1" then some false else none) (.str (cs "//[::1]:65536")) .none true false).bind port =
    .error (.valueError "Port out of range 0-65535")) ∧
  ((urlsplit id (fun _ => none) (.bytes (cs "//h:65535") false) .none true false).bind port = .ok (some 65535))

theorem portOf_spec (x : Option Str) : portOf x = portSpec x := by
  cases x with
  | none => rfl
  | some p =>
    simp only [portOf, portSpec]
    have hiff : (!p.isEmpty && p.all isAsciiDigit) = true ↔ ((∀ c ∈ p, 48 ≤ c ∧ c ≤ 57) ∧ p ≠ []) := by
      simp [isAsciiDigit, List.all_eq_true, List.isEmpty_iff, and_comm]
    by_cases h : (∀ c ∈ p, 48 ≤ c ∧ c ≤ 57) ∧ p ≠ []
    · rw [if_pos (hiff.2 h), if_pos h]
      unfold intOfDigits
      by_cases hl : p.length > 4300
      · rw [if_pos hl, if_pos hl]; rfl
      · rw [if_neg hl, if_neg hl]
    · rw [if_neg (fun e => h (hiff.1 e)), if_neg h]

theorem portWhole_proven : PortWhole := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro fields k b hb
    have hport : port { fields, isBytes := b, keep := k } = port { fields, isBytes := false, keep := k } := by
      cases b
      · rfl
      · exact (netlocTwin_proven fields k (hb rfl)).2.2.1
    rw [hport]
    unfold port
    simp only [Res.netloc, Bool.false_eq_true, ite_false]
    exact portOf_spec _
  all_goals decide +kernel

end PyLean.TextLibs.Url
