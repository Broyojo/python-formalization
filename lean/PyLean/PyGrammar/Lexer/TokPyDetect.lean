import PyLean.PyGrammar.Lexer.TokPyRe

/-!
`detect_encoding`, `Lib/tokenize.py:359-455`, for every `readline`, filename and codec registry:
the whole body in terms of the declarative regex matches of `TokPyRe`, the registry's answers and
`_get_normal_name` (`NormalNameSpec`).
-/

namespace PyLean.PyGrammar.Lexer.TokPy

open PyLean PyLean.PyGrammar

/-- `nameMsg`: the plain message without a filename, else the message with `repr(filename)`,
or what `repr` raised. -/
theorem nameMsg_cases (fn : Option FObj) (plain : String) (w : String → String) :
    (fn = none → nameMsg fn plain w = .ok plain) ∧
    (∀ f r, fn = some f → f.repr = .ok r → nameMsg fn plain w = .ok (w r)) ∧
    (∀ f x, fn = some f → f.repr = .error x → nameMsg fn plain w = .error x) := by
  refine ⟨fun h => by subst h; rfl, fun f r h hr => by subst h; simp [nameMsg, hr, Except.map],
    fun f x h hr => by subst h; simp [nameMsg, hr, Except.map]⟩

/-- `check(line, encoding)`, `Lib/tokenize.py:389-399`: a NUL byte first (no filename, no
decoding), then `line.decode(encoding)`; only `UnicodeDecodeError` (or a subclass) becomes the
`SyntaxError`, raised inside the handler (so the decode error is its context), with
`repr(filename)` when there is a filename (an exception from `repr` propagates instead, with the
same context); any other exception of `decode` propagates. -/
def CheckSpecOf (check : Codecs → Option FObj → List Nat → List Nat → Except Exn Unit) :
    Prop :=
  ∀ (C : Codecs) (fn : Option FObj) (line enc : List Nat),
    (0 ∈ line → check C fn line enc = .error (synErr "source code cannot contain null bytes")) ∧
    (0 ∉ line → C.decode enc line = none → check C fn line enc = .ok ()) ∧
    (0 ∉ line → ∀ e, C.decode enc line = some e → e.isa "UnicodeDecodeError" = false →
      check C fn line enc = .error e) ∧
    (0 ∉ line → ∀ e, C.decode enc line = some e → e.isa "UnicodeDecodeError" = true →
      (fn = none → check C fn line enc =
        .error { synErr "invalid or missing encoding declaration" with ctx := some e.cls }) ∧
      (∀ f r, fn = some f → f.repr = .ok r → check C fn line enc =
        .error { synErr ("invalid or missing encoding declaration for " ++ r) with ctx := some e.cls }) ∧
      (∀ f x, fn = some f → f.repr = .error x → check C fn line enc =
        .error { x with ctx := some e.cls }))

/-- `CheckSpecOf` of the mirrored body. -/
def CheckSpec : Prop := CheckSpecOf check

theorem checkSpec_proven : CheckSpec := by
  intro C fn line enc
  have hc : 0 ∈ line → line.contains 0 = true := fun h => by simpa using h
  have hn : 0 ∉ line → ¬ line.contains 0 = true := fun h hc' => h (by simpa using hc')
  refine ⟨fun h => ?_, fun h hd => ?_, fun h e hd he => ?_, fun h e hd he => ?_⟩
  · unfold check; rw [if_pos (hc h)]
  · unfold check; rw [if_neg (hn h), hd]
  · unfold check; rw [if_neg (hn h), hd]; dsimp only; rw [if_neg (by simp [he])]
  · obtain ⟨n1, n2, n3⟩ := nameMsg_cases fn "invalid or missing encoding declaration"
      (fun r => "invalid or missing encoding declaration for " ++ r)
    refine ⟨fun hf => ?_, fun f r hf hr => ?_, fun f x hf hr => ?_⟩
    · unfold check; rw [if_neg (hn h), hd]; dsimp only; rw [if_pos he, n1 hf]; rfl
    · unfold check; rw [if_neg (hn h), hd]; dsimp only; rw [if_pos he, n2 f r hf hr]; rfl
    · unfold check; rw [if_neg (hn h), hd]; dsimp only; rw [if_pos he, n3 f x hf hr]; rfl

/-- `find_cookie(line)`, `Lib/tokenize.py:401-426`, in terms of `cookie_re` (`CookieRe`): no
match gives `None`; otherwise the group is normalized by `_get_normal_name`, then
`codecs.lookup` runs: a `LookupError` (or subclass) becomes `SyntaxError` inside the handler, with
the filename when there is one; any other exception propagates; and after a BOM only `utf-8` is
allowed, and becomes `utf-8-sig`. -/
def FindCookieSpecOf (findCookie : Codecs → Option FObj → Bool → List Nat → Except Exn (Option (List Nat))) :
    Prop :=
  ∀ (C : Codecs) (fn : Option FObj) (bom : Bool) (line : List Nat),
    ((∀ g, ¬ CookieRe line g) → findCookie C fn bom line = .ok none) ∧
    ∀ g, CookieRe line g →
      (∀ e, C.lookup (getNormalName g) = some e → e.isa "LookupError" = true →
        findCookie C fn bom line = .error (synIn e (nameMsg fn
          ("unknown encoding: " ++ strOf (getNormalName g))
          fun r => "unknown encoding for " ++ r ++ ": " ++ strOf (getNormalName g)))) ∧
      (∀ e, C.lookup (getNormalName g) = some e → e.isa "LookupError" = false →
        findCookie C fn bom line = .error e) ∧
      (C.lookup (getNormalName g) = none → bom = false →
        findCookie C fn bom line = .ok (some (getNormalName g))) ∧
      (C.lookup (getNormalName g) = none → bom = true → getNormalName g = lit "utf-8" →
        findCookie C fn bom line = .ok (some (lit "utf-8-sig"))) ∧
      (C.lookup (getNormalName g) = none → bom = true → getNormalName g ≠ lit "utf-8" →
        findCookie C fn bom line =
          .error (match nameMsg fn "encoding problem: utf-8"
              (fun r => "encoding problem for " ++ r ++ ": utf-8") with
            | .ok m => synErr m
            | .error x => x))

/-- `FindCookieSpecOf` of the mirrored body. -/
def FindCookieSpec : Prop := FindCookieSpecOf findCookie

theorem findCookieSpec_proven : FindCookieSpec := by
  intro C fn bom line
  refine ⟨fun h => ?_, fun g hg => ?_⟩
  · have : cookieGroup line = none := by
      cases hc : cookieGroup line with
      | none => rfl
      | some g => exact absurd ((cookieGroup_iff line g).1 hc) (h g)
    simp [findCookie, this]
  · have hc := (cookieGroup_iff line g).2 hg
    refine ⟨fun e hl he => ?_, fun e hl he => ?_, fun hl hb => ?_, fun hl hb hu => ?_,
      fun hl hb hu => ?_⟩
    · simp [findCookie, hc, hl, he]
    · simp [findCookie, hc, hl, he]
    · simp [findCookie, hc, hl, hb]
    · unfold findCookie; rw [hc]; dsimp only; rw [hl]; dsimp only
      rw [hu, if_pos hb]
      rfl
    · simp only [findCookie, hc, hl, hb, if_true]
      have : (getNormalName g != lit "utf-8") = true := by simpa using hu
      rw [if_pos this]
      cases nameMsg fn "encoding problem: utf-8" (fun r => "encoding problem for " ++ r ++ ": utf-8") <;> rfl

theorem getNormalName_ne_nil (g : List Nat) (hg : g ≠ []) : getNormalName g ≠ [] := by
  unfold getNormalName
  dsimp only
  split
  · simp [lit]
  · split
    · simp [lit]
    · exact hg

theorem findCoding_ne_nil : ∀ (l g : List Nat), findCoding l = some g → g ≠ [] := by
  intro l
  induction l with
  | nil => intro g h; simp [findCoding] at h
  | cons x r ih =>
    intro g h
    rw [findCoding_cons] at h
    cases hc : codingAt (x :: r) with
    | none => rw [hc] at h; exact ih g h
    | some g0 =>
      rw [hc] at h
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨_, _, _, _, _, _, hne, _, _⟩ := (codingAt_iff _ _).1 hc
      exact hne

/-- What `find_cookie` returns is never empty, so `if encoding:` only tests for `None`. -/
theorem findCookie_ne_nil (C : Codecs) (fn : Option FObj) (bom : Bool) (line enc : List Nat)
    (h : findCookie C fn bom line = .ok (some enc)) : enc ≠ [] := by
  unfold findCookie at h
  cases hg : cookieGroup line with
  | none => rw [hg] at h; simp at h
  | some g =>
    rw [hg] at h
    have hgne : g ≠ [] := by
      unfold cookieGroup at hg
      split at hg
      · exact findCoding_ne_nil _ _ hg
      · simp at hg
    simp only at h
    split at h
    · split at h <;> simp at h
    · split at h
      · split at h
        · split at h <;> simp at h
        · simp only [Except.ok.injEq, Option.some.injEq] at h
          rw [← h]; simp [lit]
      · simp only [Except.ok.injEq, Option.some.injEq] at h
        rw [← h]; exact getNormalName_ne_nil g hgne

theorem truthyEnc_of (C : Codecs) (fn : Option FObj) (bom : Bool) (line : List Nat) (r : Option (List Nat))
    (h : findCookie C fn bom line = .ok r) : truthyEnc r = r := by
  cases r with
  | none => rfl
  | some enc =>
    have := findCookie_ne_nil C fn bom line enc h
    simp [truthyEnc, this]

/-- The result of `check(line, enc)` then `return enc, lines`. -/
def ckRet (C : Codecs) (fn : Option FObj) (line enc : List Nat) (lines : List LVal) (n : Nat) :
    DEOut :=
  ((check C fn line enc).map (fun _ => (enc, lines)), n)

theorem checkRet_eq (C : Codecs) (fn : Option FObj) (line enc : List Nat) (lines : List LVal) (n : Nat) :
    checkRet C fn line enc lines n = ckRet C fn line enc lines n := by
  unfold checkRet ckRet
  cases check C fn line enc <;> rfl

/-- `read_or_stop()` on the `n`-th call returned `v`: `readline()` returned it, or raised
`StopIteration` (or a subclass) and `v` is `b''`. -/
def ReadIs (rl : Readline) (n : Nat) (v : LVal) : Prop :=
  rl n = .ok v ∨ (∃ e, rl n = .error e ∧ e.isa "StopIteration" = true ∧ v = .bytes [])

theorem readOrStop_of (rl : Readline) (n : Nat) (v : LVal) (h : ReadIs rl n v) :
    readOrStop rl n = .ok v := by
  rcases h with h | ⟨e, h, hs, rfl⟩ <;> simp [readOrStop, h, *]

/-- The BOM test of `Lib/tokenize.py:428-432`: `first` is what is left, `dflt` the default. -/
def BomSplit (b first dflt : List Nat) (bom : Bool) : Prop :=
  (b = bomUtf8 ++ first ∧ dflt = lit "utf-8-sig" ∧ bom = true) ∨
  ((¬ ∃ r, b = bomUtf8 ++ r) ∧ first = b ∧ dflt = lit "utf-8" ∧ bom = false)

/-- `detect_encoding(readline)`, `Lib/tokenize.py:359-455`, for every registry, filename and
`readline`, with the number of `readline` calls. The filename lookup comes first and only
`AttributeError` is caught. `readline` is called at most twice, the second time only when the
first line (BOM removed) is non-empty, has no cookie and is blank or a comment. The first line
must be `bytes` or `bytearray`; the second is looked at only if it is truthy, and then must be
too. The cookie of the first line wins; the second line's cookie is checked against both lines.
Every return value goes through `check` (`CheckSpec`), except an empty first line. -/
def DetectEncodingSpec : Prop :=
  ∀ (C : Codecs) (F : FnameOut) (rl : Readline),
    (∀ e, F = .error e → e.isa "AttributeError" = false → detectEncoding C F rl = (.error e, 0)) ∧
    ∀ fn : Option FObj, (F = .ok fn ∨ ∃ e, F = .error e ∧ e.isa "AttributeError" = true ∧ fn = none) →
    (∀ e, rl 0 = .error e → e.isa "StopIteration" = false → detectEncoding C F rl = (.error e, 1)) ∧
    (∀ s, rl 0 = .ok (.str s) → detectEncoding C F rl =
      (.error (typeErr "startswith first arg must be str or a tuple of str, not bytes"), 1)) ∧
    (∀ tp t, rl 0 = .ok (.other tp t) → detectEncoding C F rl =
      (.error (attrErr s!"'{tp}' object has no attribute 'startswith'"), 1)) ∧
    ∀ arr b, ReadIs rl 0 (mkB arr b) → ∀ first dflt bom, BomSplit b first dflt bom →
    let v1 := mkB arr first
    (first = [] → detectEncoding C F rl = (.ok (dflt, []), 1)) ∧
    (first ≠ [] →
      (∀ e, findCookie C fn bom first = .error e → detectEncoding C F rl = (.error e, 1)) ∧
      (∀ enc, findCookie C fn bom first = .ok (some enc) →
        detectEncoding C F rl = ckRet C fn first enc [v1] 1) ∧
      (findCookie C fn bom first = .ok none → ¬ BlankRe first →
        detectEncoding C F rl = ckRet C fn first dflt [v1] 1) ∧
      (findCookie C fn bom first = .ok none → BlankRe first →
        (∀ e, rl 1 = .error e → e.isa "StopIteration" = false →
          detectEncoding C F rl = (.error e, 2)) ∧
        (∀ v2, ReadIs rl 1 v2 → v2.truthy = false →
          detectEncoding C F rl = ckRet C fn first dflt [v1] 2) ∧
        (∀ s, rl 1 = .ok (.str s) → s ≠ [] → detectEncoding C F rl =
          (.error (typeErr "cannot use a bytes pattern on a string-like object"), 2)) ∧
        (∀ tp, rl 1 = .ok (.other tp true) → detectEncoding C F rl =
          (.error (typeErr s!"expected string or bytes-like object, got '{tp}'"), 2)) ∧
        (∀ arr2 s, rl 1 = .ok (mkB arr2 s) → s ≠ [] →
          (∀ e, findCookie C fn bom s = .error e → detectEncoding C F rl = (.error e, 2)) ∧
          (∀ enc, findCookie C fn bom s = .ok (some enc) →
            detectEncoding C F rl = ckRet C fn (first ++ s) enc [v1, mkB arr2 s] 2) ∧
          (findCookie C fn bom s = .ok none →
            detectEncoding C F rl = ckRet C fn (first ++ s) dflt [v1, mkB arr2 s] 2))))

/-- The body after the filename, for a known `fn`. -/
theorem detect_body (C : Codecs) (F : FnameOut) (rl : Readline) (fn : Option FObj)
    (hF : F = .ok fn ∨ ∃ e, F = .error e ∧ e.isa "AttributeError" = true ∧ fn = none) :
    detectEncoding C F rl =
      match readOrStop rl 0 with
      | .error e => (.error e, 1)
      | .ok (.bytes b) => afterFirst C fn rl false b
      | .ok (.barr b) => afterFirst C fn rl true b
      | .ok (.str _) =>
        (.error (typeErr "startswith first arg must be str or a tuple of str, not bytes"), 1)
      | .ok (.other tp _) => (.error (attrErr s!"'{tp}' object has no attribute 'startswith'"), 1) := by
  rcases hF with rfl | ⟨e, rfl, he, rfl⟩
  · rfl
  · unfold detectEncoding; dsimp only; rw [if_pos he]; rfl

theorem afterFirst_mkB (C : Codecs) (fn : Option FObj) (rl : Readline) (arr : Bool) (b : List Nat)
    (h : readOrStop rl 0 = .ok (mkB arr b)) (F : FnameOut)
    (hF : F = .ok fn ∨ ∃ e, F = .error e ∧ e.isa "AttributeError" = true ∧ fn = none) :
    detectEncoding C F rl = afterFirst C fn rl arr b := by
  rw [detect_body C F rl fn hF, h]
  cases arr <;> rfl

theorem bomSplit_eq (b first dflt : List Nat) (bom : Bool) (h : BomSplit b first dflt bom) :
    bomUtf8.isPrefixOf b = bom ∧ (if bom then b.drop 3 else b) = first ∧
      (if bom then lit "utf-8-sig" else lit "utf-8") = dflt := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨hn, rfl, rfl, rfl⟩
  · refine ⟨(isPrefixOf_iff _ _).2 ⟨_, rfl⟩, by simp [bomUtf8], rfl⟩
  · refine ⟨?_, rfl, rfl⟩
    cases hp : bomUtf8.isPrefixOf first with
    | false => rfl
    | true => exact absurd ((isPrefixOf_iff _ _).1 hp) hn

theorem detectEncodingSpec_proven : DetectEncodingSpec := by
  intro C F rl
  refine ⟨fun e hF he => by subst hF; simp [detectEncoding, he], fun fn hF => ?_⟩
  refine ⟨fun e h he => ?_, fun s h => ?_, fun tp t h => ?_, fun arr b hr first dflt bom hb => ?_⟩
  · rw [detect_body C F rl fn hF]; simp [readOrStop, h, he]
  · rw [detect_body C F rl fn hF]; simp [readOrStop, h]
  · rw [detect_body C F rl fn hF]; simp [readOrStop, h]
  have hA := afterFirst_mkB C fn rl arr b (readOrStop_of _ _ _ hr) F hF
  obtain ⟨hb1, hb2, hb3⟩ := bomSplit_eq b first dflt bom hb
  have hAF : afterFirst C fn rl arr b =
      (if first.isEmpty then (.ok (dflt, []), 1) else
      match findCookie C fn bom first with
      | .error e => (.error e, 1)
      | .ok r =>
        match truthyEnc r with
        | some enc => checkRet C fn first enc [mkB arr first] 1
        | none =>
          if !pyBlank first then checkRet C fn first dflt [mkB arr first] 1 else
          match readOrStop rl 1 with
          | .error e => (.error e, 2)
          | .ok v2 =>
            if !v2.truthy then checkRet C fn first dflt [mkB arr first] 2 else
            let rest (s : List Nat) : DEOut :=
              match findCookie C fn bom s with
              | .error e => (.error e, 2)
              | .ok r2 =>
                match truthyEnc r2 with
                | some enc => checkRet C fn (first ++ s) enc [mkB arr first, v2] 2
                | none => checkRet C fn (first ++ s) dflt [mkB arr first, v2] 2
            match v2 with
            | .bytes s => rest s
            | .barr s => rest s
            | .str _ => (.error (typeErr "cannot use a bytes pattern on a string-like object"), 2)
            | .other tp _ => (.error (typeErr s!"expected string or bytes-like object, got '{tp}'"), 2)) := by
    unfold afterFirst
    dsimp only
    rw [hb1, hb2, hb3]
    rfl
  rw [hA, hAF]
  dsimp only
  refine ⟨fun h0 => by simp [h0], fun hne => ?_⟩
  have hne' : first.isEmpty = false := by simpa using hne
  simp only [hne', Bool.false_eq_true, if_false]
  refine ⟨fun e he => by rw [he], fun enc he => ?_, fun he hbl => ?_, fun he hbl => ?_⟩
  · rw [he]
    simp only [truthyEnc_of C fn bom first _ he, checkRet_eq]
  · rw [he]
    have : pyBlank first = false := by
      cases hp : pyBlank first with
      | false => rfl
      | true => exact absurd ((pyBlank_iff first).1 hp) hbl
    simp only [truthyEnc, this, Bool.not_false, if_true, checkRet_eq]
  · rw [he]
    have hp : pyBlank first = true := (pyBlank_iff first).2 hbl
    simp only [truthyEnc, hp, Bool.not_true, Bool.false_eq_true, if_false]
    refine ⟨fun e h1 hs => by simp [readOrStop, h1, hs], fun v2 h1 ht => ?_, fun s h1 hs => ?_,
      fun tp h1 => ?_, fun arr2 s h1 hs => ?_⟩
    · rw [readOrStop_of _ _ _ h1]
      simp only [ht, Bool.not_false, if_true, checkRet_eq]
    · have : (LVal.str s).truthy = true := by simpa [LVal.truthy] using hs
      simp [readOrStop, h1, this]
    · simp [readOrStop, h1, LVal.truthy]
    · have hr1 : readOrStop rl 1 = .ok (mkB arr2 s) := by simp [readOrStop, h1]
      rw [hr1]
      have ht : (mkB arr2 s).truthy = true := by cases arr2 <;> simpa [mkB, LVal.truthy] using hs
      simp only [ht, Bool.not_true, Bool.false_eq_true, if_false]
      have hm : ∀ (f : List Nat → DEOut),
          (match mkB arr2 s with
            | .bytes s => f s
            | .barr s => f s
            | .str _ => (.error (typeErr "cannot use a bytes pattern on a string-like object"), 2)
            | .other tp _ =>
              (.error (typeErr s!"expected string or bytes-like object, got '{tp}'"), 2)) = f s := by
        intro f; cases arr2 <;> rfl
      rw [hm]
      refine ⟨fun e he2 => by simp only [he2], fun enc he2 => ?_, fun he2 => ?_⟩
      · have : enc.isEmpty = false := by simpa using findCookie_ne_nil C fn bom s enc he2
        simp only [he2, this, Bool.false_eq_true, if_false, checkRet_eq]
      · simp only [he2, checkRet_eq]

/-! ### Instances run on 3.15.2 -/

instance {α : Type} [DecidableEq α] : DecidableEq (Except Exn α)
  | .ok a, .ok b => if h : a = b then .isTrue (h ▸ rfl) else .isFalse (fun e => h (Except.ok.inj e))
  | .error a, .error b =>
    if h : a = b then .isTrue (h ▸ rfl) else .isFalse (fun e => h (Except.error.inj e))
  | .ok _, .error _ => .isFalse (fun e => nomatch e)
  | .error _, .ok _ => .isFalse (fun e => nomatch e)

/-- `readline` returning these lines, then `b""`. -/
def rlOf (l : List LVal) : Readline := fun n => .ok (l.getD n (.bytes []))

/-- Bytes of an ASCII-or-Latin-1 Lean string. -/
def bs (s : String) : List Nat := s.toList.map Char.toNat

def lookupErr (n : List Nat) : Exn := excOf "LookupError" ("unknown encoding: " ++ strOf n)
def udMro : List String := ["UnicodeDecodeError", "UnicodeError", "ValueError", "Exception", "BaseException"]
def udErr : Exn := { mro := udMro, msg := "'utf-8' codec can't decode" }

/-- A registry with CPython's answers for the names used below: `utf-8` and `utf-8-sig` refuse
invalid UTF-8 (here: any byte `>= 0x80` other than the BOM and `é`, enough for the inputs),
`iso-8859-1` decodes everything, `rot13` is found but `bytes.decode` refuses it as not a text
encoding, every other name is unknown. -/
def regEx : Codecs where
  lookup n := if n == lit "utf-8" || n == lit "utf-8-sig" || n == lit "iso-8859-1" || n == lit "rot13"
    then none else some (lookupErr n)
  decode n b :=
    if n == lit "iso-8859-1" then none
    else if n == lit "rot13" then
      some (excOf "LookupError"
        "'rot13' is not a text encoding; use codecs.decode() to handle arbitrary codecs")
    else if n == lit "utf-8" || n == lit "utf-8-sig" then
      if b.any (· == 0xFF) then some udErr else none
    else some (lookupErr n)

/-- Each runs on 3.15.2 with the real registry and gives the same result
(`scratch` check in the commit message of this file's introduction). -/
theorem detect_examples :
    -- BOM and a Latin-1 cookie: `encoding problem: utf-8`, no context
    detectEncoding regEx (.error (attrErr "")) (rlOf [.bytes (bomUtf8 ++ bs "# coding: latin-1\n")]) =
      (.error (synErr "encoding problem: utf-8"), 1) ∧
    -- BOM and a `utf-8` cookie: `utf-8-sig`, the line without the BOM
    detectEncoding regEx (.ok none) (rlOf [.bytes (bomUtf8 ++ bs "# coding: UTF_8\n")]) =
      (.ok (lit "utf-8-sig", [.bytes (bs "# coding: UTF_8\n")]), 1) ∧
    -- a blank first line, the cookie on the second, both lines returned
    detectEncoding regEx (.ok none) (rlOf [.barr (bs "#\n"), .bytes (bs "# coding: latin-1\n")]) =
      (.ok (lit "iso-8859-1", [.barr (bs "#\n"), .bytes (bs "# coding: latin-1\n")]), 2) ∧
    -- a code line stops the search: one call, the default
    detectEncoding regEx (.ok none) (rlOf [.bytes (bs "x = 1\n"), .bytes (bs "# coding: latin-1\n")]) =
      (.ok (lit "utf-8", [.bytes (bs "x = 1\n")]), 1) ∧
    -- a second line that is a `str` is an error only if it is non-empty
    detectEncoding regEx (.ok none) (rlOf [.bytes (bs "\n"), .str (lit "x")]) =
      (.error (typeErr "cannot use a bytes pattern on a string-like object"), 2) ∧
    detectEncoding regEx (.ok none) (rlOf [.bytes (bs "\n"), .other "NoneType" false]) =
      (.ok (lit "utf-8", [.bytes (bs "\n")]), 2) ∧
    -- invalid UTF-8 with a filename
    detectEncoding regEx (.ok (some { repr := .ok "'x.py'" })) (rlOf [.bytes [0xFF, 10]]) =
      (.error { synErr "invalid or missing encoding declaration for 'x.py'" with
        ctx := some "UnicodeDecodeError" }, 1) ∧
    -- an unknown cookie, no filename
    detectEncoding regEx (.error (attrErr "")) (rlOf [.bytes (bs "# coding: foo\n")]) =
      (.error { synErr "unknown encoding: foo" with ctx := some "LookupError" }, 1) ∧
    -- `rot13` is found, so `check` decodes with it and its LookupError propagates
    detectEncoding regEx (.error (attrErr "")) (rlOf [.bytes (bs "# coding: rot13\n")]) =
      (.error (excOf "LookupError"
        "'rot13' is not a text encoding; use codecs.decode() to handle arbitrary codecs"), 1) ∧
    -- a NUL byte in the second line, checked with the default
    detectEncoding regEx (.ok none) (rlOf [.bytes (bs "#\n"), .bytes [0]]) =
      (.error (synErr "source code cannot contain null bytes"), 2) ∧
    -- an empty file after a BOM
    detectEncoding regEx (.ok none) (rlOf [.bytes bomUtf8]) = (.ok (lit "utf-8-sig", []), 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The docstring, `Lib/tokenize.py:370-371`: "If the encoding cookie is an invalid charset, raise
a SyntaxError." For every registry whose `codecs.lookup` raises only `LookupError` and whose
`bytes.decode` raises only `UnicodeDecodeError` or `LookupError` (what CPython's registry does),
and every first line with a cookie, any exception `detect_encoding` raises is a `SyntaxError`.
False: a registered non-text codec (`rot13`) passes `codecs.lookup` in `find_cookie`, and
`check`'s `line.decode` raises `LookupError`, which `check` does not catch
(bug `pygrammar-tokenize-detect-noncodec`). -/
theorem lookupErr_isa (n : List Nat) : (lookupErr n).isa "LookupError" = true := rfl

def CookieCharsetSyntaxError : Prop :=
  ∀ (C : Codecs) (line g : List Nat) (e : Exn),
    (∀ n x, C.lookup n = some x → x.isa "LookupError" = true) →
    (∀ n b x, C.decode n b = some x → x.isa "UnicodeDecodeError" = true ∨ x.isa "LookupError" = true) →
    CookieRe line g →
    (detectEncoding C (.ok none) (rlOf [.bytes line])).1 = .error e →
    e.isa "SyntaxError" = true

theorem cookieCharsetSyntaxError_refuted : ¬ CookieCharsetSyntaxError := by
  intro h
  have hr : cookieGroup (bs "# coding: rot13\n") = some (lit "rot13") := by decide +kernel
  have := h regEx (bs "# coding: rot13\n") (lit "rot13")
    (excOf "LookupError"
      "'rot13' is not a text encoding; use codecs.decode() to handle arbitrary codecs")
    (fun n x hx => by
      unfold regEx at hx; dsimp only at hx
      split at hx
      · simp at hx
      · simp only [Option.some.injEq] at hx; subst hx; exact lookupErr_isa n)
    (fun n b x hx => by
      unfold regEx at hx; dsimp only at hx
      split at hx
      · simp at hx
      · split at hx
        · simp only [Option.some.injEq] at hx; subst hx; right; decide
        · split at hx
          · split at hx
            · simp only [Option.some.injEq] at hx; subst hx; left; decide
            · simp at hx
          · simp only [Option.some.injEq] at hx; subst hx; right; exact lookupErr_isa n)
    ((cookieGroup_iff _ _).1 hr) (by decide +kernel)
  exact absurd this (by decide)

end PyLean.PyGrammar.Lexer.TokPy
