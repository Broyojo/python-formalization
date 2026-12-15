import PyLean.TextLibs.StringModScan

/-! The `string.Template` rows: whole-body statements. -/

namespace PyLean.TextLibs.StringMod

open PyLean

/-! ## The mapping -/

/-- What `substitute` and `safe_substitute` look a name up in, for every `mapping` argument and
every `**kws`: with no `mapping`, the keyword dict (`KeyError(name)` when absent); with a
`mapping` and no keywords, `mapping[name]` itself; with both, `ChainMap(kws, mapping)`: the
keywords first, then `mapping[name]`, whose `KeyError` becomes `KeyError(name)` and whose other
exceptions pass. -/
def LookupSpec : Prop :=
  ∀ (V : Type) (kws : List (Str × V)) (get : Str → Py V) (k : Str),
    lookupOf .sentinel kws k = (match kws.lookup k with
      | some v => .ok v
      | none => .error (.keyError (UnicodeObj.toLeanString (UnicodeObj.unicodeRepr k)))) ∧
    lookupOf (.given get) [] k = get k ∧
    (kws ≠ [] → lookupOf (.given get) kws k = (match kws.lookup k with
      | some v => .ok v
      | none =>
        match get k with
        | .error (.keyError _) => .error (.keyError (UnicodeObj.toLeanString (UnicodeObj.unicodeRepr k)))
        | r => r))

theorem lookupSpec_proven : LookupSpec := by
  intro V kws get k
  refine ⟨rfl, rfl, fun h => ?_⟩
  cases kws with
  | nil => exact absurd rfl h
  | cons x xs => rfl

/-! ## substitute and safe_substitute -/

/-- The value `convert` gives for a name: `str(mapping[name])`. -/
def valOf {V : Type} (strV : V → Py Str) (mapping : MapArg V) (kws : List (Str × V)) (w : Str) :
    Py Str := do strV (← lookupOf mapping kws w)

def badTemplate : TObj → Option PyExc
  | .str _ => none
  | .bytes => some (.typeError "cannot use a string pattern on a bytes-like object")
  | .other tp => some (.typeError s!"expected string or bytes-like object, got '{tp}'")

theorem convertSub_esc {V : Type} (strV : V → Py Str) (get : Str → Py V) (s : Str) (pos : Nat) :
    convertSub strV get [36] s (escM pos) = .ok [36] := rfl

theorem convertSub_named {V : Type} (strV : V → Py Str) (get : Str → Py V) (s : Str) (pos d : Nat)
    (w : Str) : convertSub strV get [36] s (namedM pos (d :: w)) = (do strV (← get (d :: w))) := rfl

theorem convertSub_braced {V : Type} (strV : V → Py Str) (get : Str → Py V) (s : Str) (pos : Nat)
    (w : Str) (hw : w ≠ []) : convertSub strV get [36] s (bracedM pos w) = (do strV (← get w)) := by
  cases w with
  | nil => exact absurd rfl hw
  | cons d w => rfl

theorem convertSub_inv {V : Type} (strV : V → Py Str) (get : Str → Py V) (s : Str) (pos : Nat) :
    convertSub strV get [36] s (invM pos) = .error (tInvalid s (invM pos)) := rfl

/-- `Template(template).substitute(mapping, **kws)` for the default class, every template,
mapping and keywords: a `str` template is read with the documented syntax and the result is the
concatenation, in order, of each character outside a placeholder, `$` for `$$`,
`str(mapping[name])` for `$name` and `${name}` (the lookup of `LookupSpec`), the first exception
of a lookup or `str()` propagating, and an invalid `$` raising
`ValueError('Invalid placeholder in string: line L, col C')` with `(L, C)` the `lineColSpec` of the
text up to and including that `$`; a template that is not a `str` raises the `TypeError` of
`re`. -/
def SubstituteDefault : Prop :=
  ∀ (V : Type) (strV : V → Py Str) (mapping : MapArg V) (kws : List (Str × V)) (t : TObj),
    substitute patD strV [36] (tInit t) mapping kws =
      match t with
      | .str s => joinM (renderSub (valOf strV mapping kws) s) (piecesD 0 s)
      | .bytes => .error (.typeError "cannot use a string pattern on a bytes-like object")
      | .other tp => .error (.typeError s!"expected string or bytes-like object, got '{tp}'")

theorem substituteDefault_proven : SubstituteDefault := by
  intro V strV mapping kws t
  cases t with
  | bytes => rfl
  | other tp => rfl
  | str s =>
    show subWith s (convertSub strV (lookupOf mapping kws) [36] s) 0 (scanD 0 s) = _
    have := subWith_scanD s (convertSub strV (lookupOf mapping kws) [36] s)
      (renderSub (valOf strV mapping kws) s) (fun _ => rfl)
      (fun pos => convertSub_esc strV _ s pos)
      (fun pos d w => convertSub_named strV _ s pos d w)
      (fun pos w hw => convertSub_braced strV _ s pos w hw)
      (fun pos hpos => by
        rw [convertSub_inv]
        simp only [tInvalid, invM, renderSub]
        rw [invalidLC_spec s (pos + 1) hpos])
      s.length s 0 [] 0 (Nat.le_refl _) (by simp) (by simp)
    rw [this, map_nil_append]

/-- `Template(template).safe_substitute(mapping, **kws)` for the default class, every template,
mapping and keywords: like `SubstituteDefault`, except that a `KeyError` of the lookup or of
`str()` leaves the placeholder's own text (`$name` or `${name}`), other exceptions propagating, and
an invalid `$` stays `$`. -/
def SafeSubstituteDefault : Prop :=
  ∀ (V : Type) (strV : V → Py Str) (mapping : MapArg V) (kws : List (Str × V)) (t : TObj),
    safeSubstitute patD strV [36] (tInit t) mapping kws =
      match t with
      | .str s => joinM (renderSafe (valOf strV mapping kws)) (piecesD 0 s)
      | .bytes => .error (.typeError "cannot use a string pattern on a bytes-like object")
      | .other tp => .error (.typeError s!"expected string or bytes-like object, got '{tp}'")

theorem safeSubstituteDefault_proven : SafeSubstituteDefault := by
  intro V strV mapping kws t
  cases t with
  | bytes => rfl
  | other tp => rfl
  | str s =>
    show subWith s (convertSafe strV (lookupOf mapping kws) [36]) 0 (scanD 0 s) = _
    have := subWith_scanD s (convertSafe strV (lookupOf mapping kws) [36])
      (renderSafe (valOf strV mapping kws)) (fun _ => rfl)
      (fun _ => rfl) (fun _ _ _ => rfl)
      (fun pos w hw => by
        cases w with
        | nil => exact absurd rfl hw
        | cons d w => rfl)
      (fun _ _ => rfl)
      s.length s 0 [] 0 (Nat.le_refl _) (by simp) (by simp)
    rw [this, map_nil_append]

/-! ## is_valid and get_identifiers -/

theorem isValidLoop_scanD : ∀ (n : Nat) (r : List Nat) (p : Nat), r.length ≤ n →
    isValidLoop (scanD p r) = .ok ((piecesD p r).all fun x => !x.isBad) := by
  intro n
  induction n with
  | zero =>
    intro r p hr
    have : r = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [scanD.eq_def, piecesD.eq_def]; rfl
  | succ n ih =>
    intro r p hr
    cases r with
    | nil => rw [scanD.eq_def, piecesD.eq_def]; rfl
    | cons c t =>
      simp only [List.length_cons] at hr
      by_cases hc : c ≠ 36
      · rw [scanD_lit hc, piecesD_lit hc, ih t (p + 1) (by omega)]; rfl
      · have hc : c = 36 := by omega
        subst hc
        cases t with
        | nil => rw [scanD_end, piecesD_end]; rfl
        | cons d u =>
          simp only [List.length_cons] at hr
          by_cases hd : d = 36
          · subst hd
            rw [scanD_esc, piecesD_esc]
            show isValidLoop (scanD (p + 2) u) = _
            rw [ih u (p + 2) (by omega)]; rfl
          · by_cases hid : isIdStart d = true
            · rw [scanD_named hid, piecesD_named hid]
              show isValidLoop (scanD _ (dw u)) = _
              have hl := dropWhile_len_le isIdCont u
              rw [ih _ _ (by simp [dw] at hl ⊢; omega)]; rfl
            · have hid' : isIdStart d = false := by simpa using hid
              by_cases hb : d = 123 ∧ (bracedId u).isSome = true
              · obtain ⟨hb1, hb2⟩ := hb
                subst hb1
                rw [scanD_braced hb2, piecesD_braced hb2]
                show isValidLoop (scanD _ (dw u).tail) = _
                have hl := dropWhile_len_le isIdCont u
                have htl := List.length_tail (l := u.dropWhile isIdCont)
                rw [ih _ _ (by simp [dw] at hl htl ⊢; omega)]; rfl
              · rw [scanD_bad hd hid' hb, piecesD_bad hd hid' hb]; rfl

/-- `Template(template).is_valid()` for the default class and every template: `True` exactly
when reading the `str` template with the documented syntax finds no invalid `$` (it never raises
for a `str`); the `TypeError` of `re` for any other template. -/
def IsValidDefault : Prop :=
  ∀ t : TObj, isValid patD (tInit t) =
    match t with
    | .str s => .ok ((piecesD 0 s).all fun x => !x.isBad)
    | .bytes => .error (.typeError "cannot use a string pattern on a bytes-like object")
    | .other tp => .error (.typeError s!"expected string or bytes-like object, got '{tp}'")

theorem isValidDefault_proven : IsValidDefault := by
  intro t
  cases t with
  | bytes => rfl
  | other tp => rfl
  | str s => exact isValidLoop_scanD s.length s 0 (Nat.le_refl _)

theorem any_rev_beq (ids : List Str) (n : Str) : ids.reverse.any (fun b => n == b) = decide (n ∈ ids) := by
  by_cases h : n ∈ ids
  · simp only [h, decide_true, List.any_eq_true, List.mem_reverse, beq_iff_eq]
    exact ⟨n, h, rfl⟩
  · simp only [h, decide_false, List.any_eq_false, List.mem_reverse, beq_iff_eq]
    intro x hx e; subst e; exact h hx

theorem getIds_step (ids : List Str) (n : Str) (rest : List Piece) :
    List.eraseDupsBy.loop (· == ·) (n :: rest.filterMap Piece.ident?) ids.reverse =
      if n ∉ ids then List.eraseDupsBy.loop (· == ·) (rest.filterMap Piece.ident?) (ids ++ [n]).reverse
      else List.eraseDupsBy.loop (· == ·) (rest.filterMap Piece.ident?) ids.reverse := by
  rw [List.eraseDupsBy.loop, any_rev_beq]
  by_cases h : n ∈ ids
  · simp [h]
  · simp [h]

theorem getIdsLoop_some (ids : List Str) (m : TMatch) (ms : List TMatch) (n : Str)
    (h : namedOrBraced m = .ok (some n)) :
    getIdsLoop ids (m :: ms) = if n ∉ ids then getIdsLoop (ids ++ [n]) ms else getIdsLoop ids ms := by
  rw [getIdsLoop, h]; rfl

theorem getIdsLoop_scanD : ∀ (n : Nat) (r : List Nat) (p : Nat) (ids : List Str), r.length ≤ n →
    getIdsLoop ids (scanD p r) =
      .ok (List.eraseDupsBy.loop (· == ·) ((piecesD p r).filterMap Piece.ident?) ids.reverse) := by
  intro n
  induction n with
  | zero =>
    intro r p ids hr
    have : r = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [scanD.eq_def, piecesD.eq_def]
    simp [getIdsLoop, List.eraseDupsBy.loop]
  | succ n ih =>
    intro r p ids hr
    cases r with
    | nil =>
      rw [scanD.eq_def, piecesD.eq_def]
      simp [getIdsLoop, List.eraseDupsBy.loop]
    | cons c t =>
      simp only [List.length_cons] at hr
      by_cases hc : c ≠ 36
      · rw [scanD_lit hc, piecesD_lit hc, ih t (p + 1) ids (by omega)]; rfl
      · have hc : c = 36 := by omega
        subst hc
        cases t with
        | nil =>
          rw [scanD_end, piecesD_end]
          simp only [List.filterMap_cons, Piece.ident?, List.filterMap_nil, List.eraseDupsBy.loop,
            List.reverse_reverse]
          rfl
        | cons d u =>
          simp only [List.length_cons] at hr
          by_cases hd : d = 36
          · subst hd
            rw [scanD_esc, piecesD_esc]
            show getIdsLoop ids (scanD (p + 2) u) = _
            rw [ih u (p + 2) ids (by omega)]; rfl
          · by_cases hid : isIdStart d = true
            · rw [scanD_named hid, piecesD_named hid]
              have hl := dropWhile_len_le isIdCont u
              simp only [List.filterMap_cons, Piece.ident?]
              rw [getIds_step]
              show (if d :: tw u ∉ ids then getIdsLoop (ids ++ [d :: tw u]) _ else getIdsLoop ids _) = _
              by_cases hm : d :: tw u ∈ ids
              · simp only [hm, not_true_eq_false, ↓reduceIte]
                exact ih _ _ _ (by simp [dw] at hl ⊢; omega)
              · simp only [hm, not_false_eq_true, ↓reduceIte]
                exact ih _ _ _ (by simp [dw] at hl ⊢; omega)
            · have hid' : isIdStart d = false := by simpa using hid
              by_cases hb : d = 123 ∧ (bracedId u).isSome = true
              · obtain ⟨hb1, hb2⟩ := hb
                subst hb1
                rw [scanD_braced hb2, piecesD_braced hb2]
                have hl := dropWhile_len_le isIdCont u
                have htl := List.length_tail (l := u.dropWhile isIdCont)
                have hne := bracedId_ne hb2
                simp only [List.filterMap_cons, Piece.ident?]
                rw [getIds_step]
                have hnb : namedOrBraced (bracedM p (tw u)) = .ok (some (tw u)) := by
                  cases hh : tw u with
                  | nil => exact absurd hh hne
                  | cons x xs => simp only [namedOrBraced, bracedM, hh]; rfl
                rw [getIdsLoop_some _ _ _ _ hnb]
                by_cases hm : tw u ∈ ids
                · simp only [hm, not_true_eq_false, ↓reduceIte]
                  exact ih _ _ _ (by simp [dw] at hl htl ⊢; omega)
                · simp only [hm, not_false_eq_true, ↓reduceIte]
                  exact ih _ _ _ (by simp [dw] at hl htl ⊢; omega)
              · rw [scanD_bad hd hid' hb, piecesD_bad hd hid' hb]
                show getIdsLoop ids (scanD (p + 1) (d :: u)) = _
                rw [ih (d :: u) (p + 1) ids (by simp; omega)]; rfl

/-- `Template(template).get_identifiers()` for the default class and every template: the
identifiers of the placeholders (`$name` and `${name}`) of a `str` template, read with the
documented syntax, in order of first appearance and each once (it never raises for a `str`);
the `TypeError` of `re` for any other template. -/
def GetIdentifiersDefault : Prop :=
  ∀ t : TObj, getIdentifiers patD (tInit t) =
    match t with
    | .str s => .ok ((piecesD 0 s).filterMap Piece.ident?).eraseDups
    | .bytes => .error (.typeError "cannot use a string pattern on a bytes-like object")
    | .other tp => .error (.typeError s!"expected string or bytes-like object, got '{tp}'")

theorem getIdentifiersDefault_proven : GetIdentifiersDefault := by
  intro t
  cases t with
  | bytes => rfl
  | other tp => rfl
  | str s => exact getIdsLoop_scanD s.length s 0 [] (Nat.le_refl _)

/-! ## _invalid -/

/-- `_invalid(mo)` for every template and every match whose `invalid` group starts at a position
of the template: `ValueError('Invalid placeholder in string: line L, col C')` with `(L, C)` the
`lineColSpec` of `template[:i]`; runs: '$' line 1 col 1, 'x\n$', 'x\r\n$', 'x\x0b$', 'x\x85$' and
'x\u2028$' line 2 col 1, 'ab\r$' line 2 col 1, 'a\n\nbc$' line 3 col 3 (each checked on 3.15.2). -/
def InvalidSpec : Prop :=
  (∀ (tmpl : Str) (m : TMatch), m.invStart ≤ tmpl.length →
    tInvalid tmpl m = .valueError
      s!"Invalid placeholder in string: line {(lineColSpec (tmpl.take m.invStart)).1}, col {(lineColSpec (tmpl.take m.invStart)).2}") ∧
  lineColSpec (L "$") = (1, 1) ∧ lineColSpec (L "x\n$") = (2, 1) ∧ lineColSpec (L "x\r\n$") = (2, 1) ∧
  lineColSpec [120, 11, 36] = (2, 1) ∧ lineColSpec [120, 0x85, 36] = (2, 1) ∧
  lineColSpec [120, 0x2028, 36] = (2, 1) ∧ lineColSpec (L "ab\r$") = (2, 1) ∧
  lineColSpec (L "a\n\nbc$") = (3, 3)

theorem invalidSpec_proven : InvalidSpec := by
  refine ⟨fun tmpl m h => ?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  unfold tInvalid invalidMsg
  rw [invalidLC_spec tmpl m.invStart h]

/-! ## The class -/

/-- `_compile_pattern` for every class state and every `re.compile`: an `re.Pattern` in the
class's own `__dict__` is returned and nothing changes (no `re.compile`, `flags` untouched);
otherwise `cls.flags` becomes `re.IGNORECASE` if it is `None`, then `re.compile` gets the
class's own `pattern` (a string or other object), or for the descriptor the verbose pattern
`patternText` built from `re.escape(delimiter)` (each of ()[]{}?*+-|^$\.&~#, space, \t\n\r\v\f
preceded by a backslash), `idpattern` and `braceidpattern or idpattern`, with
`flags | re.VERBOSE`; on success the class's `pattern` is the compiled one, which is returned; an
exception of `re.compile` propagates with `flags` already set. The default `Template` compiles
the 3.15.2 text with flags 66. -/
def CompilePatternSpec : Prop :=
  ∀ (P : Type) (rc : PSrc → Nat → Py P) (cls : TCls P),
    let fl := cls.flags.getD reIgnorecase
    let cls1 := { cls with flags := some fl }
    let bid := match cls.braceidpattern with
      | some (c :: cs) => c :: cs
      | _ => cls.idpattern
    let text := L "\n            " ++ cls.delimiter.flatMap Fnmatch.reEscape1 ++
      L "(?:\n              (?P<escaped>" ++ cls.delimiter.flatMap Fnmatch.reEscape1 ++
      L ")  |   # Escape sequence of two delimiters\n              (?P<named>" ++ cls.idpattern ++
      L ")       |   # delimiter and a Python identifier\n              {(?P<braced>" ++ bid ++
      L ")} |   # delimiter and a braced identifier\n              (?P<invalid>)             # Other ill-formed delimiter exprs\n            )\n            "
    let after (r : Py P) : Py P × TCls P :=
      match r with
      | .ok p => (.ok p, { cls1 with pattern := .compiled p })
      | .error e => (.error e, cls1)
    compilePattern rc cls =
      match cls.pattern with
      | .compiled p => (.ok p, cls)
      | .sentinel => after (rc (.str text) (fl ||| 64))
      | .src o => after (rc o (fl ||| 64))

theorem compilePatternSpec_proven : CompilePatternSpec := by
  intro P rc cls
  rcases cls with ⟨pat, delim, idp, bidp, flags⟩
  cases flags <;> cases pat <;> rfl

/-- The default `Template` class: `re.compile` gets exactly the 3.15.2 pattern text (as
`Template.pattern.pattern` shows it) and `re.IGNORECASE | re.VERBOSE`. -/
def defaultCls (P : Type) : TCls P :=
  { pattern := .sentinel, delimiter := L "$", idpattern := L "(?a:[_a-z][_a-z0-9]*)",
    braceidpattern := none, flags := none }

def CompileDefault : Prop :=
  ∀ (P : Type) (rc : PSrc → Nat → Py P),
    compilePattern rc (defaultCls P) =
      match rc (.str (L "\n            \\$(?:\n              (?P<escaped>\\$)  |   # Escape sequence of two delimiters\n              (?P<named>(?a:[_a-z][_a-z0-9]*))       |   # delimiter and a Python identifier\n              {(?P<braced>(?a:[_a-z][_a-z0-9]*))} |   # delimiter and a braced identifier\n              (?P<invalid>)             # Other ill-formed delimiter exprs\n            )\n            ")) 66 with
      | .ok p => (.ok p, { defaultCls P with pattern := .compiled p, flags := some 2 })
      | .error e => (.error e, { defaultCls P with flags := some 2 })

theorem compileDefault_proven : CompileDefault := by
  intro P rc
  have h : patternText (reEscape (L "$")) (L "(?a:[_a-z][_a-z0-9]*)") (L "(?a:[_a-z][_a-z0-9]*)") =
    L "\n            \\$(?:\n              (?P<escaped>\\$)  |   # Escape sequence of two delimiters\n              (?P<named>(?a:[_a-z][_a-z0-9]*))       |   # delimiter and a Python identifier\n              {(?P<braced>(?a:[_a-z][_a-z0-9]*))} |   # delimiter and a braced identifier\n              (?P<invalid>)             # Other ill-formed delimiter exprs\n            )\n            " := by
    decide +kernel
  show (match rc (.str (patternText (reEscape (L "$")) (L "(?a:[_a-z][_a-z0-9]*)")
    (L "(?a:[_a-z][_a-z0-9]*)"))) (2 ||| 64) with
    | .ok p => _ | .error e => _) = _
  rw [h]; rfl

/-- `_TemplatePattern.__get__(instance, cls)` for every `cls._compile_pattern`: with `cls` None
the descriptor itself and nothing called; else what `cls._compile_pattern()` returns or raises,
with its effect on the class. With the default `_compile_pattern`, the access that compiles leaves
the compiled pattern in the class's own `__dict__`, so a later `_compile_pattern` returns the
same pattern without calling `re.compile` again or changing the class. -/
def TpGetSpec : Prop :=
  ∀ (P : Type) (compile : TCls P → Py P × TCls P) (cls : TCls P),
    tpGet compile none = (.ok .descr, none) ∧
    tpGet compile (some cls) =
      (match (compile cls).1 with
        | .ok p => .ok (.pat p)
        | .error e => .error e, some (compile cls).2) ∧
    ∀ (rc rc' : PSrc → Nat → Py P) (p : P) (c' : TCls P),
      tpGet (compilePattern rc) (some cls) = (.ok (.pat p), some c') →
      compilePattern rc' c' = (.ok p, c')

theorem tpGetSpec_proven : TpGetSpec := by
  intro P compile cls
  refine ⟨rfl, ?_, ?_⟩
  · show (GetRes.pat <$> (compile cls).1, some (compile cls).2) = _
    cases (compile cls).1 <;> rfl
  · intro rc rc' p c' h
    have h1 := compilePatternSpec_proven P rc cls
    simp only at h1
    have h' : tpGet (compilePattern rc) (some cls) =
        (GetRes.pat <$> (compilePattern rc cls).1, some (compilePattern rc cls).2) := rfl
    rw [h', h1] at h
    rcases cls with ⟨pat, delim, idp, bidp, flags⟩
    cases pat with
    | compiled q =>
      simp [Functor.map, Except.map] at h
      obtain ⟨h1, h2⟩ := h
      subst h1; subst h2; rfl
    | sentinel =>
      simp only at h
      split at h
      · simp [Functor.map, Except.map] at h
        obtain ⟨h1, h2⟩ := h
        subst h1; subst h2; rfl
      · simp [Functor.map, Except.map] at h
    | src o =>
      simp only at h
      split at h
      · simp [Functor.map, Except.map] at h
        obtain ⟨h1, h2⟩ := h
        subst h1; subst h2; rfl
      · simp [Functor.map, Except.map] at h

/-- `Template.__init_subclass__` for every `super().__init_subclass__()` and every
`cls._compile_pattern`: the super call first (its exception propagates, nothing compiled), then
`cls._compile_pattern()`, whose exception propagates and whose class effect stays; returns None.
With the default `_compile_pattern`, a subclass without its own `pattern` has, after a successful
class creation, a compiled pattern and `flags` not None. -/
def InitSubclassSpec : Prop :=
  ∀ (P : Type) (superInit : Py Unit) (compile : TCls P → Py P × TCls P) (cls : TCls P),
    initSubclass superInit compile cls =
      (match superInit with
        | .error e => (.error e, cls)
        | .ok () =>
          (match (compile cls).1 with
            | .ok _ => .ok ()
            | .error e => .error e, (compile cls).2)) ∧
    ∀ (rc : PSrc → Nat → Py P) (c' : TCls P),
      cls.pattern = .sentinel → initSubclass (.ok ()) (compilePattern rc) cls = (.ok (), c') →
      (∃ p, c'.pattern = .compiled p) ∧ c'.flags.isSome

theorem initSubclassSpec_proven : InitSubclassSpec := by
  intro P superInit compile cls
  refine ⟨?_, ?_⟩
  · cases superInit with
    | error e => rfl
    | ok u =>
      show ((fun _ => ()) <$> (compile cls).1, (compile cls).2) = _
      cases (compile cls).1 <;> rfl
  · intro rc c' hp h
    have h1 := compilePatternSpec_proven P rc cls
    simp only at h1
    have h' : initSubclass (.ok ()) (compilePattern rc) cls =
        ((fun _ => ()) <$> (compilePattern rc cls).1, (compilePattern rc cls).2) := rfl
    rw [h', h1, hp] at h
    simp only at h
    split at h
    · simp [Functor.map, Except.map] at h
      subst h
      exact ⟨⟨_, rfl⟩, rfl⟩
    · simp [Functor.map, Except.map] at h

end PyLean.TextLibs.StringMod
