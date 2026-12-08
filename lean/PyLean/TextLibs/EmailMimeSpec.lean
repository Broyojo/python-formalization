import PyLean.TextLibs.EmailMbList
import PyLean.TextLibs.EmailHeaders

/-!
`get_invalid_parameter` (:2300-2316), `_find_mime_parameters` (:2687-2701) and
`parse_content_transfer_encoding_header` (:2789-2818) of `Lib/email/_header_value_parser.py`
(CPython 3.15.2), over the items of `EmailMbList.lean` (`IM`: `PHRASE_ENDS` characters and the
phrases `PhraseCfwsSpec` reads).
-/

namespace PyLean.TextLibs.Email

open PyLean.UnicodeObj

/-! ## The scanning loop, over any token list -/

/-- `imLoop` of `EmailMbList.lean` for a token list of any class, type, defects and attributes. -/
theorem imLoopG (cfg : Cfg) (endc : Nat → Bool) (hend : ∀ c, endc c = true → isPhraseEnd c = true)
    (r : Str) (c0 : LC) (ty : String) (ds : List Defect) (a : List (String × AV)) :
    ∀ (is : List IM) (n : Nat) (K : List Tok), IMOk cfg endc is r → imFuel is n →
      ∃ ts, invalidMailboxLoop cfg endc n (imText is ++ r) (.node c0 ty K ds a) =
          invalidMailboxLoop cfg endc (n - is.length) r (.node c0 ty (K ++ ts) ds a) ∧
        IMIs cfg is r ts
  | [], n, K, _, _ => ⟨[], by simp [imText], rfl⟩
  | .sp c :: is, n, K, ⟨h1, h2, hok⟩, hf => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hf.1; simp at this; omega⟩
    obtain ⟨ts, f1, f2⟩ := imLoopG cfg endc hend r c0 ty ds a is m (K ++ [VT [c] "misplaced-special"])
      hok (imFuel_tail hf)
    refine ⟨VT [c] "misplaced-special" :: ts, ?_, ts, rfl, f2⟩
    simp only [imText, IM.text, List.cons_append, List.nil_append]
    simp only [invalidMailboxLoop, h1, h2, Bool.false_eq_true, ↓reduceIte, Tok.push]
    rw [f1]
    simp
  | .ph w ps :: is, n, K, ⟨h1, h2, h3, hok⟩, hf => by
    obtain ⟨hl, hq⟩ := hf.2 w ps (by simp)
    simp only [List.length_cons] at hl hq
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨t0, pts, e1, e2, e3⟩ := phraseCfwsSpec_proven.1 cfg m w ps (imText is ++ r) h1 h2 h3
      (by omega) (pqFuel_mono hq (by omega))
    obtain ⟨ts, f1, f2⟩ := imLoopG cfg endc hend r c0 ty ds a is m
      (K ++ [.node .phrase "phrase" (t0 :: pts) (pqDefects ps) []]) hok (imFuel_tail hf)
    refine ⟨.node .phrase "phrase" (t0 :: pts) (pqDefects ps) [] :: ts, ?_, t0, pts, ts, rfl, e2, e3, f2⟩
    obtain ⟨c, t, hct, hc⟩ := pw_head' cfg h1
    have hec : endc c = false := by
      cases h : endc c
      · rfl
      · rw [hend c h] at hc; cases hc
    have hv : imText (.ph w ps :: is) ++ r = c :: t := by
      have : w.text ++ (pqText ps ++ (imText is ++ r)) = c :: t := hct
      rw [← this]; simp [imText, IM.text]
    rw [hv]
    simp only [invalidMailboxLoop, hec, hc, Bool.false_eq_true, ↓reduceIte]
    have e1' : getPhrase cfg m (c :: t) =
        .ok (.node .phrase "phrase" (t0 :: pts) (pqDefects ps) [], imText is ++ r) := by
      rw [← hct]; simpa [List.append_assoc] using e1
    rw [e1']
    simp only [bind, Except.bind, Tok.push]
    rw [f1]
    simp

/-- `get_invalid_parameter`'s loop is `get_invalid_mailbox`'s with `endchars = ';'`
(:2308 `value[0] != ';'` against :1870 `value[0] not in endchars`). -/
theorem ipLoop_eq (cfg : Cfg) :
    ∀ (n : Nat) (v : Str) (t : Tok),
      invalidParameterLoop cfg n v t = invalidMailboxLoop cfg (· == 59) n v t
  | 0, _, _ => rfl
  | n + 1, v, t => by
    cases v with
    | nil => rfl
    | cons c rest =>
      simp only [invalidParameterLoop, invalidMailboxLoop, ipLoop_eq cfg n]

/-- `_find_mime_parameters`'s loop (:2691-2697) is the same loop. -/
theorem fpLoop_eq (cfg : Cfg) :
    ∀ (n : Nat) (v : Str) (t : Tok),
      findParamsLoop cfg n v t = invalidMailboxLoop cfg (· == 59) n v t
  | 0, _, _ => rfl
  | n + 1, v, t => by
    cases v with
    | nil => rfl
    | cons c rest =>
      simp only [findParamsLoop, invalidMailboxLoop, fpLoop_eq cfg n]

theorem semi_end : ∀ c, (c == 59) = true → isPhraseEnd c = true := by
  intro c h
  simp only [beq_iff_eq] at h
  subst h
  decide

/-- A non-`HeaderParseError` from `_ew.decode` in an encoded word after the items leaves the loop
(`InvalidMailboxSpec`'s second half, for any token list). -/
theorem imLoopRaise (cfg : Cfg) (endc : Nat → Bool) (hend : ∀ c, endc c = true → isPhraseEnd c = true)
    (c0 : LC) (ty : String) (K : List Tok) (ds : List Defect) (a : List (String × AV))
    (n : Nat) (is : List IM) (pre : List Seg) (u : Str) (e : EExc) :
    IMOk cfg endc is (segsText pre ++ u) → imFuel is n → OptCfws pre u →
    startsWith u (S "=?") = true → getEncodedWord cfg u "vtext" = .error e → e.isHpe = false →
    (segsText pre).length + is.length + 1 < n →
    invalidMailboxLoop cfg endc n (imText is ++ segsText pre ++ u) (.node c0 ty K ds a) = .error e := by
  intro hok hf hpre hs hew he hn
  obtain ⟨ts, f1, -⟩ := imLoopG cfg endc hend _ c0 ty ds a is n K hok hf
  rw [List.append_assoc, f1]
  obtain ⟨j, hj⟩ : ∃ j, n - is.length = j + 1 := ⟨n - is.length - 1, by omega⟩
  rw [hj]
  have hp := phraseSpec_proven.2.2 cfg j pre u e hpre hs hew he (by omega)
  obtain ⟨u', rfl⟩ := startsWith_eq_head hs
  obtain ⟨c, t, hct, hc1⟩ : ∃ c t, segsText pre ++ 61 :: 63 :: u' = c :: t ∧ isPhraseEnd c = false := by
    rcases hpre with ⟨rfl, _⟩ | ⟨hne, hok, _⟩
    · exact ⟨61, 63 :: u', rfl, rfl⟩
    · obtain ⟨c, t, hct, hc⟩ := segs_head hne hok (61 :: 63 :: u')
      refine ⟨c, t, hct, ?_⟩
      cases h : isPhraseEnd c
      · rfl
      · rw [(phraseEnd_facts h).2.2.1] at hc; cases hc
  have hec : endc c = false := by
    cases h : endc c
    · rfl
    · rw [hend c h] at hc1; cases hc1
  rw [hct] at hp ⊢
  simp only [invalidMailboxLoop, hec, hc1, Bool.false_eq_true, ↓reduceIte, hp]
  rfl

/-! ## `get_invalid_parameter` -/

/-- "Read everything up to the next ';'" (docstring :2301). For every `_ew.decode` (`cfg`), on
items (`IM`: `PHRASE_ENDS` characters other than `;`, and phrases as `PhraseCfwsSpec` reads them)
followed by a rest `r` that is empty or starts with `;`:
* it gives `r` and an `InvalidParameter` (token type `invalid-parameter`) of
  `ValueTerminal(c, 'misplaced-special')` for each special and the `Phrase` of each phrase, in
  order, with no defect of its own (:2307-2316); `,` is such a special, so it does not stop
  there as `get_invalid_mailbox` does;
* items followed by an encoded word (after optional CFWS) on which `_ew.decode` raises another
  exception than `HeaderParseError`: `get_phrase` raises it and so does `get_invalid_parameter`. -/
def InvalidParameterSpec : Prop :=
  (∀ (cfg : Cfg) (n : Nat) (is : List IM) (r : Str),
    IMOk cfg (· == 59) is r → (r = [] ∨ headIs (· == 59) r = true) → imFuel is n →
    ∃ ts, getInvalidParameter cfg n (imText is ++ r) =
        .ok (.node .invalidParameter "invalid-parameter" ts [] [], r) ∧ IMIs cfg is r ts) ∧
  (∀ (cfg : Cfg) (n : Nat) (is : List IM) (pre : List Seg) (u : Str) (e : EExc),
    IMOk cfg (· == 59) is (segsText pre ++ u) → imFuel is n → OptCfws pre u →
    startsWith u (S "=?") = true → getEncodedWord cfg u "vtext" = .error e → e.isHpe = false →
    (segsText pre).length + is.length + 1 < n →
    getInvalidParameter cfg n (imText is ++ segsText pre ++ u) = .error e)

theorem invalidParameterSpec_proven : InvalidParameterSpec := by
  refine ⟨?_, ?_⟩
  · intro cfg n is r hok hr hf
    obtain ⟨ts, f1, f2⟩ := imLoopG cfg (· == 59) semi_end r .invalidParameter "invalid-parameter" [] []
      is n [] hok hf
    refine ⟨ts, ?_, f2⟩
    unfold getInvalidParameter
    simp only [mkL, LC.defTy, ipLoop_eq]
    rw [f1, imEnd cfg (· == 59) (by have := hf.1; omega) hr]
    simp
  · intro cfg n is pre u e hok hf hpre hs hew he hn
    unfold getInvalidParameter
    simp only [mkL, LC.defTy, ipLoop_eq]
    exact imLoopRaise cfg (· == 59) semi_end _ _ [] [] [] n is pre u e hok hf hpre hs hew he hn

/-! ## `_find_mime_parameters` -/

/-- "Do our best to find the parameters in an invalid MIME header" (docstring :2688). For every
`_ew.decode`, every token list `tokenlist` (any class, type, elements, defects and attributes:
the callers pass a `ContentType` or `ContentDisposition` with defects) and items as in
`InvalidParameterSpec`:
1. items alone: they are appended to `tokenlist` and nothing else (:2691-2699);
2. items, then `;` and any `v`: after the items come `ValueTerminal(';', 'parameter-separator')`
   and `parse_mime_parameters(v)`, the text after the `;` (:2700-2701), and an exception it
   raises propagates;
3. an encoded word on which `_ew.decode` raises another exception than `HeaderParseError` after
   the items: it propagates;
4. `x; a=b` gives `[Phrase('x'), ';', MimeParameters([Parameter('a=b')])]` with no defect anywhere
   (handing `parse_mime_parameters` the `;` too would add 'parameter entry with no content').
-/
def FindMimeParamsSpec : Prop :=
  (∀ (cfg : Cfg) (n : Nat) (c0 : LC) (ty : String) (K : List Tok) (ds : List Defect)
      (a : List (String × AV)) (is : List IM),
    IMOk cfg (· == 59) is [] → imFuel is n →
    ∃ ts, findMimeParameters cfg n (.node c0 ty K ds a) (imText is) = .ok (.node c0 ty (K ++ ts) ds a) ∧
      IMIs cfg is [] ts) ∧
  (∀ (cfg : Cfg) (n : Nat) (c0 : LC) (ty : String) (K : List Tok) (ds : List Defect)
      (a : List (String × AV)) (is : List IM) (v : Str),
    IMOk cfg (· == 59) is (59 :: v) → imFuel is n →
    ∃ ts, findMimeParameters cfg n (.node c0 ty K ds a) (imText is ++ 59 :: v) =
        (do let mp ← parseMimeParameters cfg n v
            pure (.node c0 ty (K ++ ts ++ [VT [59] "parameter-separator", mp]) ds a)) ∧
      IMIs cfg is (59 :: v) ts) ∧
  (∀ (cfg : Cfg) (n : Nat) (c0 : LC) (ty : String) (K : List Tok) (ds : List Defect)
      (a : List (String × AV)) (is : List IM) (pre : List Seg) (u : Str) (e : EExc),
    IMOk cfg (· == 59) is (segsText pre ++ u) → imFuel is n → OptCfws pre u →
    startsWith u (S "=?") = true → getEncodedWord cfg u "vtext" = .error e → e.isHpe = false →
    (segsText pre).length + is.length + 1 < n →
    findMimeParameters cfg n (.node c0 ty K ds a) (imText is ++ segsText pre ++ u) = .error e) ∧
  ((findMimeParameters cfgCaught 50 (plainL []) (S "x; a=b")).toOption.map
      (fun t => (t.kids.map Tok.ty, (t.kids.getLast?.getD default).kids.map Tok.ty,
        t.allDefects.length)) =
    some (["phrase", "parameter-separator", "mime-parameters"], ["parameter"], 0))

theorem findMimeParamsSpec_proven : FindMimeParamsSpec := by
  refine ⟨?_, ?_, ?_, by decide +kernel⟩
  · intro cfg n c0 ty K ds a is hok hf
    obtain ⟨ts, f1, f2⟩ := imLoopG cfg (· == 59) semi_end [] c0 ty ds a is n K hok hf
    refine ⟨ts, ?_, f2⟩
    unfold findMimeParameters
    rw [fpLoop_eq, ← List.append_nil (imText is), f1, imEnd cfg (· == 59) (by have := hf.1; omega)
      (Or.inl rfl)]
    rfl
  · intro cfg n c0 ty K ds a is v hok hf
    obtain ⟨ts, f1, f2⟩ := imLoopG cfg (· == 59) semi_end (59 :: v) c0 ty ds a is n K hok hf
    refine ⟨ts, ?_, f2⟩
    unfold findMimeParameters
    rw [fpLoop_eq, f1, imEnd cfg (· == 59) (by have := hf.1; omega) (Or.inr (by simp [headIs]))]
    simp [bind, Except.bind, Tok.push, pure, Except.pure]
  · intro cfg n c0 ty K ds a is pre u e hok hf hpre hs hew he hn
    unfold findMimeParameters
    rw [fpLoop_eq, imLoopRaise cfg (· == 59) semi_end c0 ty K ds a n is pre u e hok hf hpre hs hew he hn]
    rfl

/-! ## `parse_content_transfer_encoding_header` -/

/-- `InvalidHeaderDefect("Extra text after content transfer encoding")`, :2810-2811. -/
def extraCte : Defect := invalidHeader (S "Extra text after content transfer encoding")

/-- The `while value:` loop of :2809-2817 over items: one defect per item, then the item. -/
theorem cteLoopG (cfg : Cfg) (c0 : LC) (ty : String) (a : List (String × AV)) :
    ∀ (is : List IM) (n : Nat) (K : List Tok) (ds : List Defect), IMOk cfg (fun _ => false) is [] →
      imFuel is n →
      ∃ ts, cteLoop cfg n (imText is) (.node c0 ty K ds a) =
          .ok (.node c0 ty (K ++ ts) (ds ++ List.replicate is.length extraCte) a) ∧
        IMIs cfg is [] ts
  | [], n, K, ds, _, hf => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hf.1; simp at this; omega⟩
    exact ⟨[], by simp [imText, cteLoop]; rfl, rfl⟩
  | .sp c :: is, n, K, ds, ⟨h1, _, hok⟩, hf => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hf.1; simp at this; omega⟩
    obtain ⟨ts, f1, f2⟩ := cteLoopG cfg c0 ty a is m (K ++ [VT [c] "misplaced-special"])
      (ds ++ [extraCte]) hok (imFuel_tail hf)
    refine ⟨VT [c] "misplaced-special" :: ts, ?_, ts, rfl, f2⟩
    simp only [imText, IM.text, List.cons_append, List.nil_append]
    simp only [cteLoop, h1, ↓reduceIte, Tok.push, Tok.addDefect]
    rw [show extraCte = invalidHeader (S "Extra text after content transfer encoding") from rfl] at f1
    rw [f1]
    simp [List.replicate_succ, extraCte]
  | .ph w ps :: is, n, K, ds, ⟨h1, h2, h3, hok⟩, hf => by
    obtain ⟨hl, hq⟩ := hf.2 w ps (by simp)
    simp only [List.length_cons] at hl hq
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨t0, pts, e1, e2, e3⟩ := phraseCfwsSpec_proven.1 cfg m w ps (imText is ++ []) h1 h2 h3
      (by omega) (pqFuel_mono hq (by omega))
    obtain ⟨ts, f1, f2⟩ := cteLoopG cfg c0 ty a is m
      (K ++ [.node .phrase "phrase" (t0 :: pts) (pqDefects ps) []]) (ds ++ [extraCte]) hok
      (imFuel_tail hf)
    refine ⟨.node .phrase "phrase" (t0 :: pts) (pqDefects ps) [] :: ts, ?_, t0, pts, ts, rfl, e2, e3, f2⟩
    obtain ⟨c, t, hct, hc⟩ := pw_head' cfg h1
    have hv : imText (.ph w ps :: is) = c :: t := by
      have : w.text ++ (pqText ps ++ (imText is ++ [])) = c :: t := hct
      rw [← this]; simp [imText, IM.text]
    rw [hv]
    simp only [cteLoop, hc, Bool.false_eq_true, ↓reduceIte]
    have e1' : getPhrase cfg m (c :: t) =
        .ok (.node .phrase "phrase" (t0 :: pts) (pqDefects ps) [], imText is) := by
      rw [← hct]; simpa [List.append_assoc] using e1
    rw [e1']
    simp only [bind, Except.bind, Tok.push, Tok.addDefect]
    rw [show extraCte = invalidHeader (S "Extra text after content transfer encoding") from rfl] at f1
    rw [f1]
    simp [List.replicate_succ, extraCte]

/-- `parse_content_transfer_encoding_header` (:2789-2818), "mechanism" (docstring :2790), for
every `_ew.decode` and value:
1. `''` gives a `ContentTransferEncoding` with only
   `HeaderMissingRequiredValue("Missing content transfer encoding")` (:2795-2798);
2. when `get_token` reads a token and leaves items (any number, `IMOk` with no stop character:
   the loop has no `;` stop), the token comes first, `cte` is `token.value.strip().lower()`
   (:2804-2805), and each item follows with one
   `InvalidHeaderDefect("Extra text after content transfer encoding")` per item (:2808-2817);
3. when `get_token` raises `HeaderParseError`, the value is kept whole: the defect
   `"Expected content transfer encoding but found {value!r}"` (:2801-2802), `cte` stays unset
   (the class default `7bit`), and each item of the value follows with its defect;
4. any other exception of `get_token` propagates (:2801 catches only `HeaderParseError`);
5. `base64 x;y` gives the token, `Phrase('x')`, `';'` and `Phrase('y')` with three defects
   (`;` does not stop this loop). -/
def CteSpec : Prop :=
  (∀ (cfg : Cfg) (n : Nat),
    parseCteHeader cfg n [] =
      .ok ((mkL .cte).addDefect (missingValue (S "Missing content transfer encoding")))) ∧
  (∀ (cfg : Cfg) (n : Nat) (value : Str) (tok : Tok) (is : List IM),
    value ≠ [] → getToken n value = .ok (tok, imText is) → IMOk cfg (fun _ => false) is [] →
    imFuel is n →
    ∃ ts, parseCteHeader cfg n value =
        (do let nm ← tokenName tok
            pure (.node .cte "content-transfer-encoding" (tok :: ts)
              (List.replicate is.length extraCte) [("cte", .s nm)])) ∧
      IMIs cfg is [] ts) ∧
  (∀ (cfg : Cfg) (n : Nat) (e : EExc) (is : List IM),
    imText is ≠ [] → getToken n (imText is) = .error e → e.isHpe = true →
    IMOk cfg (fun _ => false) is [] → imFuel is n →
    ∃ ts, parseCteHeader cfg n (imText is) =
        .ok (.node .cte "content-transfer-encoding" ts
          (invalidHeader (S "Expected content transfer encoding but found " ++ unicodeRepr (imText is))
            :: List.replicate is.length extraCte) []) ∧
      IMIs cfg is [] ts) ∧
  (∀ (cfg : Cfg) (n : Nat) (value : Str) (e : EExc),
    value ≠ [] → getToken n value = .error e → e.isHpe = false →
    parseCteHeader cfg n value = .error e) ∧
  ((parseCteHeader cfgCaught 50 (S "base64 x;y")).toOption.map
      (fun t => (t.kids.map Tok.ty, t.ds.length, t.getAttr "cte")) =
    some (["token", "phrase", "misplaced-special", "phrase"], 3, some (.s (S "base64"))))

theorem cteSpec_proven : CteSpec := by
  refine ⟨?_, ?_, ?_, ?_, by decide +kernel⟩
  · intro cfg n
    rfl
  · intro cfg n value tok is hne ht hok hf
    unfold parseCteHeader
    cases value with
    | nil => exact absurd rfl hne
    | cons x xs =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, ht]
      cases hn : tokenName tok with
      | error err =>
        obtain ⟨ts, -, f2⟩ := cteLoopG cfg .cte "content-transfer-encoding" [] is n [] [] hok hf
        exact ⟨ts, by simp [bind, Except.bind, hn], f2⟩
      | ok nm =>
        obtain ⟨ts, f1, f2⟩ := cteLoopG cfg .cte "content-transfer-encoding" [("cte", .s nm)] is n
          [tok] [] hok hf
        refine ⟨ts, ?_, f2⟩
        simp only [bind, Except.bind, hn, pure, Except.pure, mkL, LC.defTy, Tok.push, Tok.setAttr]
        simpa using f1
  · intro cfg n e is hne ht he hok hf
    obtain ⟨ts, f1, f2⟩ := cteLoopG cfg .cte "content-transfer-encoding" [] is n []
      [invalidHeader (S "Expected content transfer encoding but found " ++ unicodeRepr (imText is))]
      hok hf
    refine ⟨ts, ?_, f2⟩
    unfold parseCteHeader
    have hne' : (imText is).isEmpty = false := by
      cases h : imText is with
      | nil => exact absurd h hne
      | cons _ _ => rfl
    simp only [hne', Bool.false_eq_true, ↓reduceIte, ht, he, Bool.not_true, bind, Except.bind,
      pure, Except.pure, mkL, LC.defTy, Tok.addDefect]
    simpa using f1
  · intro cfg n value e hne ht he
    unfold parseCteHeader
    cases value with
    | nil => exact absurd rfl hne
    | cons x xs =>
      simp [ht, he, bind, Except.bind]
      rfl

end PyLean.TextLibs.Email
