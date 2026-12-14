import PyLean.TextLibs.UrlFinishJoin

/-!
The result methods 3.15 added (`__replace__`, `_replace`, `__getstate__`), `_Quoter.__repr__`,
`_to_bytes` and `unwrap`, on arguments of any type.
-/

namespace PyLean.TextLibs.Url

open PyLean

set_option linter.unusedSimpArgs false

/-! ## `_replace` and `__replace__`, :286-300 -/

/-- `kwds[name]` if present. -/
def kwGet {α : Type} (kw : List (String × α)) (n : String) : Option α := (kw.find? (·.1 == n)).map (·.2)

theorem kwPop_eq {α : Type} (kw : List (String × α)) (n : String) (d : α) :
    kwPop kw n d = ((kwGet kw n).getD d, kw.filter (·.1 != n)) := by
  unfold kwPop kwGet
  split
  · next k v h => rw [h]; rfl
  · next h =>
    rw [h]
    have hf : kw.filter (·.1 != n) = kw := by
      rw [List.filter_eq_self]
      intro a ha
      have := List.find?_eq_none.1 h a ha
      simpa using this
    rw [hf]; rfl

theorem zipWith_congr' {α β γ : Type} (f g : α → β → γ) :
    ∀ (l : List α) (m : List β), (∀ a ∈ l, ∀ b, f a b = g a b) → List.zipWith f l m = List.zipWith g l m
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | a :: l, b :: m, h => by
    simp only [List.zipWith_cons_cons]
    rw [h a List.mem_cons_self b, zipWith_congr' f g l m (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem popFields_eq {α : Type} : ∀ (names : List String) (xs : List α) (kw : List (String × α)),
    names.Nodup → names.length = xs.length →
    popFields names xs kw = (List.zipWith (fun n x => (kwGet kw n).getD x) names xs,
      kw.filter (fun p => !names.contains p.1))
  | [], [], kw, _, _ => by
    show ([], kw) = ([], kw.filter (fun _ => true))
    rw [List.filter_eq_self.2 (fun _ _ => rfl)]
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | n :: ns, x :: xs, kw, hnd, hl => by
    have hnd' := List.nodup_cons.1 hnd
    simp only [popFields, kwPop_eq]
    rw [popFields_eq ns xs _ hnd'.2 (by simpa using hl)]
    simp only [List.zipWith_cons_cons, Prod.mk.injEq, List.cons.injEq, true_and]
    constructor
    · apply zipWith_congr'
      intro m hm y
      have hmn : m ≠ n := fun e => hnd'.1 (e ▸ hm)
      congr 1
      unfold kwGet
      rw [List.find?_filter]
      congr 2
      funext p
      by_cases hp : p.1 = m
      · subst hp; simp [hmn]
      · simp [hp]
    · rw [List.filter_filter]
      congr 1
      funext p
      simp only [List.contains_cons, Bool.not_or, Bool.and_comm]
      cases h1 : (p.1 == n) <;> simp [bne, h1]

theorem resFieldNames_nodup (k : Nat) : (resFieldNames k).Nodup := by
  unfold resFieldNames
  split <;> decide

/-- For every result with fields of any type (`SplitResult`/`ParseResult`/`DefragResult` and
their `Bytes` twins, 5, 6 or 2 fields, a type invariant), every `_keep_empty` (any object or
unset) and every keyword dict (keys in any order, possibly not field names): `_replace(**kw)`
and `__replace__(**kw)` (what `copy.replace` calls) give a new result of the same class whose
field `i` is `kw[name_i]` when given and the old field otherwise, with `_keep_empty` copied
(still unset when it was unset), provided every keyword is a field name; otherwise they raise
`TypeError('Got unexpected field names: ...')`. Source: the docs of `namedtuple._replace` and
of `copy.replace`, and the 3.15 docs of `urlsplit` ("the missing_as_none setting is
preserved by `_replace()` and `copy.replace()`"). -/
def ReplaceWhole : Prop :=
  ∀ {α κ : Type} (r : ResG α κ) (kw : List (String × α)),
    r.fields.length = 2 ∨ r.fields.length = 5 ∨ r.fields.length = 6 →
    let names := resFieldNames r.fields.length
    let res : Py (ResG α κ) :=
      if kw.all (fun p => names.contains p.1) then
        .ok { fields := List.zipWith (fun n x => (kwGet kw n).getD x) names r.fields, isBytes := r.isBytes,
              keep := r.keep }
      else .error (.typeError "~Got unexpected field names")
    resReplace r kw = res ∧ resDunderReplace r kw = res

theorem ntReplace_eq {α : Type} (k : Nat) (xs : List α) (kw : List (String × α))
    (hk : k = 2 ∨ k = 5 ∨ k = 6) (hl : xs.length = k) :
    ntReplace (resFieldNames k) xs kw =
      if kw.all (fun p => (resFieldNames k).contains p.1) then
        .ok (List.zipWith (fun n x => (kwGet kw n).getD x) (resFieldNames k) xs)
      else .error (.typeError "~Got unexpected field names") := by
  have hlen : (resFieldNames k).length = xs.length := by
    rcases hk with rfl | rfl | rfl <;> simp [resFieldNames, hl]
  unfold ntReplace
  rw [popFields_eq _ _ _ (resFieldNames_nodup k) hlen]
  simp only [List.length_zipWith, hlen, Nat.min_self, bne_self_eq_false, Bool.false_eq_true, ite_false]
  by_cases ha : kw.all (fun p => (resFieldNames k).contains p.1) = true
  · rw [if_pos ha]
    have : kw.filter (fun p => !(resFieldNames k).contains p.1) = [] := by
      rw [List.filter_eq_nil_iff]
      intro p hp
      have := List.all_eq_true.1 ha p hp
      rw [this]; decide
    rw [this]; rfl
  · rw [if_neg ha]
    have : (kw.filter (fun p => !(resFieldNames k).contains p.1)).isEmpty = false := by
      simp only [List.all_eq_true, Classical.not_forall] at ha
      obtain ⟨p, hp, hc⟩ := ha
      cases hf : kw.filter (fun p => !(resFieldNames k).contains p.1) with
      | nil =>
        have := (List.filter_eq_nil_iff.1 hf) p hp
        cases hcp : (resFieldNames k).contains p.1
        · rw [hcp] at this; exact absurd rfl this
        · exact absurd hcp hc
      | cons _ _ => rfl
    rw [this]; rfl

theorem replaceWhole_proven : ReplaceWhole := by
  intro α κ r kw hk
  have e := ntReplace_eq r.fields.length r.fields kw hk rfl
  have body : ∀ (g : ResG α κ → Py (ResG α κ)),
      (∀ f, g f = (match r.keep with
        | some k => pure { f with keep := some k }
        | none => pure f)) →
      (ntReplace (resFieldNames r.fields.length) r.fields kw).bind
        (fun fields => g { fields, isBytes := r.isBytes, keep := none }) =
      if kw.all (fun p => (resFieldNames r.fields.length).contains p.1) then
        .ok { fields := List.zipWith (fun n x => (kwGet kw n).getD x) (resFieldNames r.fields.length) r.fields,
              isBytes := r.isBytes, keep := r.keep }
      else .error (.typeError "~Got unexpected field names") := by
    intro g hg
    rw [e]
    split
    · simp only [Except.bind, hg]
      cases r.keep <;> rfl
    · rfl
  exact ⟨body _ (fun _ => rfl), body _ (fun _ => rfl)⟩

/-- `_replace` keeps `missing_as_none=True`, so `geturl()` still writes the empty query, and a
default result still drops it: `urlsplit('http://h/p?', missing_as_none=True)._replace(path='/q')
.geturl() == 'http://h/q?'`, without `missing_as_none` `'http://h/q'`; `_replace(bogus=1)`
raises. -/
def ReplaceRuns : Prop :=
  ((urlsplit id (fun _ => none) (.str (cs "http://h/p?")) .none true true).bind (fun r =>
    (resReplace r.toG [("path", some (cs "/q"))]).bind (fun r' => splitGeturl r'.toRes))) = .ok (.str (cs "http://h/q?")) ∧
  ((urlsplit id (fun _ => none) (.str (cs "http://h/p?")) .none true false).bind (fun r =>
    (resDunderReplace r.toG [("path", some (cs "/q"))]).bind (fun r' => splitGeturl r'.toRes))) = .ok (.str (cs "http://h/q")) ∧
  ((urlsplit id (fun _ => none) (.str (cs "http://h/p")) .none true true).bind (fun r =>
    (resReplace r.toG [("bogus", some (cs "/q"))]).map (fun r' => r'.fields))) = .error (.typeError "~Got unexpected field names")

theorem replaceRuns_proven : ReplaceRuns := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-! ## `__getstate__`, :308-317 -/

/-- For every `_keep_empty` (any object, or unset) and every outcome of `v == False` (any
`bool`, or an exception): `__getstate__` raises `TypeError("'NoneType' object is not
subscriptable")` when the slot is unset (`object.__getstate__` gives `None`, and only
`LookupError` is caught); when the comparison raises a `LookupError` it gives
`(None, {'_keep_empty': v})`, and any other exception propagates; when `v == False` is true it
gives `None` (the default, so the state is dropped); otherwise `(None, {'_keep_empty': v})`.
For `bool` slots (what `urlsplit`/`urlparse`/`urldefrag` set): `False` gives `None` and `True`
`(None, {'_keep_empty': True})`. -/
def GetstateWhole : Prop :=
  (∀ {κ : Type} (eq : κ → Py Bool), resGetstate eq none = .error (.typeError "'NoneType' object is not subscriptable")) ∧
  (∀ {κ : Type} (eq : κ → Py Bool) (v : κ),
    resGetstate eq (some v) =
      match eq v with
      | .ok true => .ok .none
      | .ok false => .ok (.pair (some v))
      | .error e => if isLookupError e then .ok (.pair (some v)) else .error e) ∧
  resGetstate boolEqFalse (some false) = .ok .none ∧
  resGetstate boolEqFalse (some true) = .ok (.pair (some true))

theorem getstateWhole_proven : GetstateWhole := by
  refine ⟨fun _ => rfl, ?_, rfl, rfl⟩
  intro κ eq v
  unfold resGetstate objGetstate
  rcases h : eq v with e | b
  · simp only [h]
  · cases b <;> simp only [h] <;> rfl

/-- "Every result of the public classes can be pickled": `__getstate__` never raises on a
`bool` or unset `_keep_empty`. Refuted: a result whose slot is unset (built directly, as
`SplitResult('http', 'h', '/p', '', '')`, or unpickled from a default result, whose state was
`None`) raises `TypeError`. -/
def GetstateNeverRaises : Prop :=
  ∀ keep : Option Bool, ∃ s, resGetstate boolEqFalse keep = .ok s

theorem getstateNeverRaises_refuted : ¬GetstateNeverRaises := by
  intro h
  obtain ⟨s, hs⟩ := h none
  cases hs

/-! ## `_Quoter.__repr__`, :1011-1012 -/

theorem mapM_ok_length {β γ : Type} (f : β → Py γ) :
    ∀ (l : List β) (parts : List γ), l.mapM f = .ok parts → parts.length = l.length
  | [], parts, h => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h; subst h; rfl
  | a :: l, parts, h => by
    simp only [List.mapM_cons, bind, Except.bind, pure, Except.pure] at h
    rcases ha : f a with e | b
    · rw [ha] at h; cases h
    · rw [ha] at h
      simp only at h
      rcases hl : l.mapM f with e | bs
      · rw [hl] at h; cases h
      · rw [hl] at h
        simp only [Except.ok.injEq] at h
        subst h
        simp [mapM_ok_length f l bs hl]

theorem dictItems_eq {κ ν : Type} (rk : κ → Py Str) (rv : ν → Py Str) (g : κ × ν → Py Str)
    (hg : ∀ k v, g (k, v) = (rk k).bind (fun a => (rv v).bind (fun b => .ok (a ++ [58, 32] ++ b)))) :
    ∀ (first : Bool) (items : List (κ × ν)), items ≠ [] →
    dictItems rk rv first items =
      (items.mapM g).map (fun parts => (if first then [] else [44, 32]) ++ joinWith [44, 32] parts)
  | _, [], h => absurd rfl h
  | first, (k, v) :: r, _ => by
    simp only [dictItems, List.mapM_cons, hg]
    rcases hk : rk k with e | a
    · rfl
    · rcases hv : rv v with e | b
      · rfl
      · cases r with
        | nil => simp [dictItems, bind, Except.bind, pure, Except.pure, Except.map, joinWith]
        | cons p r' =>
          rw [dictItems_eq rk rv g hg false (p :: r') (by simp)]
          simp only [bind, Except.bind, pure, Except.pure]
          rcases hm : (p :: r').mapM g with e | parts
          · rfl
          · have hlen := mapM_ok_length _ _ _ hm
            obtain ⟨y, ys, rfl⟩ : ∃ y ys, parts = y :: ys := by
              cases parts with
              | nil => simp at hlen
              | cons y ys => exact ⟨y, ys, rfl⟩
            simp [Except.map, joinWith, List.append_assoc]

/-- For every dict of any key and value types, filled in any order, and every `repr` of the
keys and values (each may raise): `repr(quoter)` is `'<Quoter {'`, then `repr(key) + ': ' +
repr(value)` for each entry in insertion order joined by `', '`, then `'}>'`; the first `repr`
to raise, in the order key 1, value 1, key 2, ..., propagates. A `_Quoter(b'/')` that has looked
up `97`, `32`, `97` holds the entries `97: 'a'`, `32: '%20'` once each, in that order. Source:
`dict.__repr__` and `_Quoter.__missing__`'s docstring ("Cache the quoted value"). -/
def QuoterReprWhole : Prop :=
  (∀ {κ ν : Type} (rk : κ → Py Str) (rv : ν → Py Str) (items : List (κ × ν)),
    quoterRepr rk rv items =
      (items.mapM (fun (p : κ × ν) => do let a ← rk p.1; let b ← rv p.2; pure (a ++ cs ": " ++ b))).map
        (fun parts => cs "<Quoter {" ++ joinWith (cs ", ") parts ++ cs "}>")) ∧
  quoterAfter (cs "/") [97, 32, 97] = [(97, cs "a"), (32, cs "%20")] ∧
  quoterRepr (fun n => .ok (natRepr n)) strRepr (quoterAfter (cs "/") [97, 32, 97]) =
    .ok (cs "<Quoter {97: 'a', 32: '%20'}>") ∧
  quoterRepr (fun n => .ok (natRepr n)) strRepr (quoterAfter (cs "/") []) = .ok (cs "<Quoter {}>") ∧
  quoterRepr (fun (n : Nat) => if n = 32 then .error (.valueError "k") else .ok (natRepr n))
    (fun (_ : Str) => .error (.typeError "v")) [(32, cs "%20"), (97, cs "a")] = .error (.valueError "k")

theorem quoterReprWhole_proven : QuoterReprWhole := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  intro κ ν rk rv items
  unfold quoterRepr dictRepr
  cases items with
  | nil => rfl
  | cons p r =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false]
    have hc : cs ": " = [58, 32] := rfl
    have hd : cs ", " = [44, 32] := rfl
    rw [hc, hd]
    generalize hG : (fun (p : κ × ν) => do let a ← rk p.1; let b ← rv p.2; pure (a ++ [58, 32] ++ b)) = g
    have hg : ∀ k v, g (k, v) = (rk k).bind (fun a => (rv v).bind (fun b => .ok (a ++ [58, 32] ++ b))) := by
      intro k v; rw [← hG]; rfl
    rw [dictItems_eq rk rv g hg true (p :: r) (by simp)]
    rcases (p :: r).mapM g with e | parts
    · rfl
    · simp [Except.map, bind, Except.bind, pure, Except.pure, cs]

/-! ## `_to_bytes`, :1209-1220 -/

theorem ucs1Loop_strict_raises (input : Str) (limit : Nat) (nameOf : Nat → Option Str) :
    ∀ (rest : Str) (fuel pos : Nat) (out : Str), rest.length < fuel → (∃ c ∈ rest, limit ≤ c) →
      ∃ e, UnicodeObj.ucs1EncodeLoop input limit .strict nameOf fuel pos rest out = .error e
  | [], _, _, _, _, h => by obtain ⟨c, hc, _⟩ := h; simp at hc
  | _ :: _, 0, _, _, hf, _ => by simp at hf
  | c :: r, fuel + 1, pos, out, hf, h => by
    unfold UnicodeObj.ucs1EncodeLoop
    by_cases hc : c < limit
    · rw [if_pos hc]
      apply ucs1Loop_strict_raises input limit nameOf r fuel _ _ (by simp at hf; omega)
      obtain ⟨x, hx, hl⟩ := h
      rcases List.mem_cons.1 hx with rfl | hx
      · omega
      · exact ⟨x, hx, hl⟩
    · rw [if_neg hc]
      exact ⟨_, rfl⟩

/-- For every argument of any type: a `str` of ASCII characters is returned as it is (the
`encode`/`decode` round trip); a `str` with a character from 128 raises
`UnicodeError('URL ' + repr(url) + ' contains non-ASCII characters')`; any other object is
returned as it is. Source: the docstring (`to_bytes(u"URL") --> 'URL'`) and the comment "Most
URL schemes require ASCII". -/
def ToBytesWhole : Prop :=
  (∀ {α : Type} (s : Str), (∀ c ∈ s, c < 128) → toBytesG (α := α) (.str s) = .ok (.str s)) ∧
  (∀ {α : Type} (s : Str), (∃ c ∈ s, 128 ≤ c) →
    toBytesG (α := α) (.str s) = .error (.named "UnicodeError" "~URL contains non-ASCII characters")) ∧
  (∀ {α : Type} (a : α), toBytesG (.other a) = .ok (.other a))

theorem toBytesWhole_proven : ToBytesWhole := by
  refine ⟨?_, ?_, fun _ => rfl⟩
  · intro α s hs
    simp [toBytesG, asciiEnc, ucs1Encode_below s 128 .strict noNames hs, bind, Except.bind,
      utf8Decode_ascii s .strict hs]
  · intro α s hs
    obtain ⟨e, he⟩ := ucs1Loop_strict_raises s 128 noNames s (s.length + 1) 0 [] (by omega) hs
    have : asciiEnc s = .error e := he
    simp [toBytesG, this, bind, Except.bind]

/-! ## `unwrap`, :1223-1233 -/

theorem dropWhile_nonspace (c : Nat) (r : Str) (hc : UnicodeObj.isSpace c = false) :
    (c :: r).dropWhile UnicodeObj.isSpace = c :: r := by
  simp [List.dropWhile_cons, hc]

theorem stripWs_ends (c : Nat) (m : Str) (d : Nat) (hc : UnicodeObj.isSpace c = false)
    (hd : UnicodeObj.isSpace d = false) : stripWs (c :: m ++ [d]) = c :: m ++ [d] := by
  unfold stripWs rstripBy
  rw [List.cons_append, dropWhile_nonspace c _ hc, ← List.cons_append, List.reverse_append]
  simp [List.dropWhile_cons, hd]

/-- The code points `str.strip()` with no argument removes, which are those `str.isspace()`
accepts (`Py_UNICODE_ISSPACE`, Include/cpython/unicodeobject.h): written out, and compared on 3.15.2
with `[c for c in range(0x110000) if chr(c).strip() == '']`. -/
def pyWhitespace : List Nat := [9, 10, 11, 12, 13, 0x1C, 0x1D, 0x1E, 0x1F, 0x20, 0x85, 0xA0, 0x1680, 0x2000,
  0x2001, 0x2002, 0x2003, 0x2004, 0x2005, 0x2006, 0x2007, 0x2008, 0x2009, 0x200A, 0x2028, 0x2029, 0x202F,
  0x205F, 0x3000]

theorem isSpace_iff (c : Nat) : UnicodeObj.isSpace c = true ↔ c ∈ pyWhitespace := by
  unfold UnicodeObj.isSpace UnicodeObj.isWhitespaceDb
  by_cases h : c < 128
  · rw [if_pos h]
    simp only [List.elem_iff, UnicodeObj.asciiWhitespace, pyWhitespace, List.mem_cons, List.not_mem_nil,
      or_false, List.contains]
    constructor <;> intro h' <;> omega
  · rw [if_neg h]
    have : UnicodeObj.Tables.whitespace = pyWhitespace := rfl
    rw [this]
    simp only [List.elem_iff, List.contains]

/-- `s.strip() == t`, declaratively: `s` is `t` with a run of whitespace before and after it, and
`t` neither starts nor ends with whitespace. -/
def StripOf (s t : Str) : Prop :=
  ∃ pre suf : Str, s = pre ++ t ++ suf ∧ (∀ c ∈ pre, c ∈ pyWhitespace) ∧ (∀ c ∈ suf, c ∈ pyWhitespace) ∧
    (∀ c ∈ t.head?, c ∉ pyWhitespace) ∧ (∀ c ∈ t.getLast?, c ∉ pyWhitespace)

theorem dropWhile_pre (p : Nat → Bool) : ∀ (pre rest : Str), (∀ c ∈ pre, p c = true) →
    (pre ++ rest).dropWhile p = rest.dropWhile p
  | [], rest, _ => rfl
  | c :: r, rest, h => by
    rw [List.cons_append, List.dropWhile_cons, if_pos (h c (by simp))]
    exact dropWhile_pre p r rest (fun x hx => h x (by simp [hx]))

theorem dropWhile_head (p : Nat → Bool) : ∀ (s : Str) (c : Nat) (r : Str), s.dropWhile p = c :: r → p c = false
  | [], c, r, h => by simp at h
  | x :: s, c, r, h => by
    rw [List.dropWhile_cons] at h
    split at h
    · exact dropWhile_head p s c r h
    · next hx => cases h; simpa using hx

theorem takeWhile_allp (p : Nat → Bool) : ∀ (l : Str), ∀ c ∈ l.takeWhile p, p c = true
  | [] => by simp
  | x :: l => by
    intro c hc
    rw [List.takeWhile_cons] at hc
    split at hc
    · next hx =>
      rcases List.mem_cons.1 hc with rfl | hc
      · exact hx
      · exact takeWhile_allp p l c hc
    · simp at hc

theorem stripWs_of (pre t suf : Str) (hp : ∀ c ∈ pre, UnicodeObj.isSpace c = true)
    (hs : ∀ c ∈ suf, UnicodeObj.isSpace c = true) (hh : ∀ c ∈ t.head?, UnicodeObj.isSpace c = false)
    (hl : ∀ c ∈ t.getLast?, UnicodeObj.isSpace c = false) : stripWs (pre ++ t ++ suf) = t := by
  unfold stripWs rstripBy
  rw [List.append_assoc, dropWhile_pre _ pre _ hp]
  match t, hh, hl with
  | [], _, _ =>
    simp only [List.nil_append]
    rw [show suf = suf ++ [] by simp, dropWhile_pre _ suf [] hs]
    rfl
  | c :: r, hh, hl =>
    have hc : UnicodeObj.isSpace c = false := hh c (by simp)
    rw [List.cons_append, List.dropWhile_cons, if_neg (by simp [hc]), ← List.cons_append, List.reverse_append,
      dropWhile_pre _ suf.reverse _ (fun x hx => hs x (List.mem_reverse.1 hx))]
    have hne : (c :: r).reverse ≠ [] := by simp
    obtain ⟨d, r', hd⟩ : ∃ d r', (c :: r).reverse = d :: r' := by
      cases h : (c :: r).reverse with
      | nil => exact absurd h hne
      | cons d r' => exact ⟨d, r', rfl⟩
    have hdl : (c :: r).getLast? = some d := by
      rw [← List.head?_reverse, hd]; rfl
    have hdf : UnicodeObj.isSpace d = false := hl d (by simp [hdl])
    rw [hd, List.dropWhile_cons, if_neg (by simp [hdf]), ← hd, List.reverse_reverse]

/-- `stripWs`, the model of `str.strip()`, is exactly `StripOf`. -/
theorem stripOf_iff (s t : Str) : StripOf s t ↔ stripWs s = t := by
  have nsp : ∀ c, UnicodeObj.isSpace c = false ↔ c ∉ pyWhitespace := by
    intro c; rw [← isSpace_iff]; simp
  constructor
  · rintro ⟨pre, suf, rfl, hp, hs, hh, hl⟩
    exact stripWs_of pre t suf (fun c hc => (isSpace_iff c).2 (hp c hc)) (fun c hc => (isSpace_iff c).2 (hs c hc))
      (fun c hc => (nsp c).2 (hh c hc)) (fun c hc => (nsp c).2 (hl c hc))
  · rintro rfl
    unfold stripWs rstripBy
    let p := UnicodeObj.isSpace
    let u := s.dropWhile p
    refine ⟨s.takeWhile p, (u.reverse.takeWhile p).reverse, ?_, ?_, ?_, ?_, ?_⟩
    · have h1 : u = (u.reverse.dropWhile p).reverse ++ (u.reverse.takeWhile p).reverse := by
        rw [← List.reverse_append, List.takeWhile_append_dropWhile, List.reverse_reverse]
      conv => lhs; rw [← List.takeWhile_append_dropWhile (p := p) (l := s)]
      rw [List.append_assoc]
      show s.takeWhile p ++ u = _
      rw [← h1]
    · intro c hc; exact (isSpace_iff c).1 (takeWhile_allp _ _ c hc)
    · intro c hc; exact (isSpace_iff c).1 (takeWhile_allp _ _ c (List.mem_reverse.1 hc))
    · intro c hc
      have h1 : u = (u.reverse.dropWhile p).reverse ++ (u.reverse.takeWhile p).reverse := by
        rw [← List.reverse_append, List.takeWhile_append_dropWhile, List.reverse_reverse]
      obtain ⟨r, hr⟩ : ∃ r, (u.reverse.dropWhile p).reverse = c :: r := by
        cases h : (u.reverse.dropWhile p).reverse with
        | nil => rw [h] at hc; simp at hc
        | cons x r => rw [h] at hc; simp at hc; subst hc; exact ⟨r, rfl⟩
      rw [hr] at h1
      have : u = c :: (r ++ (u.reverse.takeWhile p).reverse) := by rw [List.cons_append] at h1; exact h1
      exact (nsp c).1 (dropWhile_head p s c _ this)
    · intro c hc
      rw [← List.head?_reverse, List.reverse_reverse] at hc
      obtain ⟨r, hr⟩ : ∃ r, u.reverse.dropWhile p = c :: r := by
        cases h : u.reverse.dropWhile p with
        | nil => rw [h] at hc; simp at hc
        | cons x r => rw [h] at hc; simp at hc; subst hc; exact ⟨r, rfl⟩
      exact (nsp c).1 (dropWhile_head p u.reverse c r hr)

theorem stripOf_exists (s : Str) : ∃ t, StripOf s t := ⟨stripWs s, (stripOf_iff s _).2 rfl⟩

/-- `unwrap` over every string, in primitive terms: `url = str(url).strip()` (`t1`), then when
`t1` starts with `<` and ends with `>` (`url[:1] == '<' and url[-1:] == '>'`) `t2` is
`url[1:-1].strip()` and otherwise `t1`, then when `t2` starts with `URL:` the result is
`t2[4:].strip()` and otherwise `t2`; every strip removes all of `pyWhitespace`, the Unicode
whitespace too. Runs on 3.15.2: `unwrap('\x1c<x>') == 'x'`, `unwrap('\u3000URL:x') == 'x'`,
`'\x85<URL:\xa0x\u2000>\u205f'` gives `'x'`, `'\u1680<\u2028>\u3000'` gives `''`,
`'\x1f\u202fURL:\u200a<y>\u2029'` gives `'<y>'` (one unwrap only), and `'\u200b<x>'` (U+200B is
not whitespace) is unchanged. -/
def UnwrapStrip : Prop :=
  (∀ s : Str, ∃ t, StripOf s t) ∧
  (∀ s t1 t2 t3 : Str, StripOf s t1 →
    ((t1.head? = some 60 ∧ t1.getLast? = some 62) → StripOf ((t1.drop 1).dropLast) t2) →
    (¬(t1.head? = some 60 ∧ t1.getLast? = some 62) → t2 = t1) →
    (t2.take 4 = cs "URL:" → StripOf (t2.drop 4) t3) → (t2.take 4 ≠ cs "URL:" → t3 = t2) →
    unwrap s = t3) ∧
  unwrap (cs "\x1c<x>") = cs "x" ∧ unwrap (cs "　URL:x") = cs "x" ∧
  unwrap (cs "\x85<URL:\xa0x > ") = cs "x" ∧ unwrap (cs " < >　") = [] ∧
  unwrap (cs "\x1f URL: <y> ") = cs "<y>" ∧ unwrap (cs "​<x>") = cs "​<x>"

theorem wrapped_iff (t : Str) : (t.take 1 == [60] && t.reverse.take 1 == [62]) = true ↔
    (t.head? = some 60 ∧ t.getLast? = some 62) := by
  rw [← List.head?_reverse]
  cases t with
  | nil => simp
  | cons a r =>
    cases h : (a :: r).reverse with
    | nil => simp at h
    | cons b r' => simp [h]

theorem unwrapStrip_proven : UnwrapStrip := by
  refine ⟨stripOf_exists, ?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩
  intro s t1 t2 t3 h1 hw hnw hu hnu
  rw [stripOf_iff] at h1
  unfold unwrap
  simp only [h1]
  have e2 : (if (t1.take 1 == [60] && t1.reverse.take 1 == [62]) = true then stripWs ((t1.drop 1).dropLast)
      else t1) = t2 := by
    split
    · next h => exact ((stripOf_iff _ _).1 (hw ((wrapped_iff t1).1 h)))
    · next h => exact (hnw (fun h' => h ((wrapped_iff t1).2 h'))).symm
  rw [e2]
  by_cases h4 : t2.take 4 = cs "URL:"
  · rw [if_pos (by simpa using h4)]; exact (stripOf_iff _ _).1 (hu h4)
  · rw [if_neg (by simpa using h4)]; exact (hnu h4).symm

/-- `UnwrapStrip` (the whole body over every string, in primitive terms), and: for every object
`unwrap` takes `str(url)` (its exception propagates), and for every
string `s` without whitespace at either end, `unwrap('<URL:' + s + '>') == s` and
`unwrap('<' + s + '>') == s` when `s` does not start with `URL:`, and `unwrap(s) == s` when `s`
is not wrapped (does not start with `<` and end with `>`, nor start with `URL:`). The concrete
runs strip whitespace outside and inside the brackets and after `URL:`, keep a lone `<` or `>`,
compare `URL:` case-sensitively and unwrap only once. Source: the docstring ("Transform a string
like '<URL:scheme://host/path>' into 'scheme://host/path'. The string is returned unchanged if
it's not a wrapped URL."). -/
def UnwrapWhole : Prop :=
  UnwrapStrip ∧
  (∀ {α : Type} (strOf : α → Py Str) (a : α), unwrapG strOf (.other a) = (strOf a).map unwrap) ∧
  (∀ {α : Type} (strOf : α → Py Str) (s : Str), unwrapG strOf (.str s) = .ok (unwrap s)) ∧
  (∀ (c : Nat) (m : Str) (d : Nat), UnicodeObj.isSpace c = false → UnicodeObj.isSpace d = false →
    unwrap (cs "<URL:" ++ c :: m ++ [d, 62]) = c :: m ++ [d]) ∧
  (∀ (c : Nat) (m : Str) (d : Nat), UnicodeObj.isSpace c = false → UnicodeObj.isSpace d = false →
    (c :: m ++ [d]).take 4 ≠ cs "URL:" → unwrap (60 :: c :: m ++ [d, 62]) = c :: m ++ [d]) ∧
  (∀ (c : Nat) (m : Str) (d : Nat), UnicodeObj.isSpace c = false → UnicodeObj.isSpace d = false →
    ¬(c = 60 ∧ d = 62) → (c :: m ++ [d]).take 4 ≠ cs "URL:" → unwrap (c :: m ++ [d]) = c :: m ++ [d]) ∧
  unwrap (cs "  <URL: scheme://h/p >\t") = cs "scheme://h/p" ∧ unwrap (cs "URL:  x") = cs "x" ∧
  unwrap (cs "<>") = [] ∧ unwrap (cs "<") = cs "<" ∧ unwrap (cs ">") = cs ">" ∧
  unwrap (cs "url:x") = cs "url:x" ∧ unwrap (cs "<URL:<x>>") = cs "<x>" ∧ unwrap (cs "< URL:x>") = cs "x"

theorem unwrap_wrapped (X : Str) (hX : stripWs X = X) :
    unwrap (60 :: X ++ [62]) = if X.take 4 == cs "URL:" then stripWs (X.drop 4) else X := by
  have h60 : UnicodeObj.isSpace 60 = false := by decide
  have h62 : UnicodeObj.isSpace 62 = false := by decide
  have c1 : ((60 :: X ++ [62]).take 1 == [60] && (60 :: X ++ [62]).reverse.take 1 == [62]) = true := by simp
  have c2 : ((60 :: X ++ [62]).drop 1).dropLast = X := by simp
  unfold unwrap
  rw [stripWs_ends 60 X 62 h60 h62]
  simp only [c1, c2, ite_true, hX]

theorem unwrap_plain (c : Nat) (m : Str) (d : Nat) (hc : UnicodeObj.isSpace c = false)
    (hd : UnicodeObj.isSpace d = false) (hw : ¬(c = 60 ∧ d = 62)) (hu : (c :: m ++ [d]).take 4 ≠ cs "URL:") :
    unwrap (c :: m ++ [d]) = c :: m ++ [d] := by
  have c1 : ((c :: m ++ [d]).take 1 == [60] && (c :: m ++ [d]).reverse.take 1 == [62]) = false := by
    rw [Bool.eq_false_iff]
    intro h
    apply hw
    simpa using h
  have c2 : ((c :: m ++ [d]).take 4 == cs "URL:") = false := by
    rw [beq_eq_false_iff_ne]; exact hu
  unfold unwrap
  rw [stripWs_ends c m d hc hd]
  simp only [c1, c2, Bool.false_eq_true, ite_false]

theorem unwrapWhole_proven : UnwrapWhole := by
  refine ⟨unwrapStrip_proven, ?_, fun _ _ => rfl, ?_, ?_, fun c m d hc hd hw hu => unwrap_plain c m d hc hd hw hu, ?_⟩
  · intro α strOf a
    cases h : strOf a <;> simp [unwrapG, h, Except.map, bind, Except.bind, pure, Except.pure]
  · intro c m d hc hd
    have h85 : UnicodeObj.isSpace 85 = false := by decide
    have e1 : cs "<URL:" ++ c :: m ++ [d, 62] = 60 :: (85 :: ([82, 76, 58] ++ c :: m) ++ [d]) ++ [62] := by
      simp [cs]
    rw [e1, unwrap_wrapped _ (stripWs_ends 85 _ d h85 hd)]
    have c3 : ((85 :: ([82, 76, 58] ++ c :: m) ++ [d]).take 4 == cs "URL:") = true := by simp [cs]
    have c4 : (85 :: ([82, 76, 58] ++ c :: m) ++ [d]).drop 4 = c :: m ++ [d] := by simp
    rw [if_pos c3, c4, stripWs_ends c m d hc hd]
  · intro c m d hc hd hu
    have e1 : 60 :: c :: m ++ [d, 62] = 60 :: (c :: m ++ [d]) ++ [62] := by simp
    have c2 : ((c :: m ++ [d]).take 4 == cs "URL:") = false := by
      rw [beq_eq_false_iff_ne]; exact hu
    rw [e1, unwrap_wrapped _ (stripWs_ends c m d hc hd), c2]
    rfl
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

end PyLean.TextLibs.Url
