import PyLean.TextLibs.EmailWords

/-!
`get_value` (:2472-2492) of `Lib/email/_header_value_parser.py` (CPython 3.15.2) against its
grammar `quoted-string / attribute` (an RFC 2231 extended attribute: `get_extended_attribute`).
-/

namespace PyLean.TextLibs.Email

open PyLean.UnicodeObj

/-- `get_value` after its optional leading CFWS, on a non-empty value. -/
def valueBranch (cfg : Cfg) (n : Nat) (c : Nat) (u : Str) : EPy (Tok × Str) :=
  if c == 34 then getQuotedString cfg n u else getExtendedAttribute n u

theorem getValue_eval (cfg : Cfg) (n : Nat) {pre : List Seg} {u : Str} (hpre : OptCfws pre u)
    (hn : (segsText pre).length < n) (c : Nat) (t : Str) (hu : u = c :: t) :
    ∃ kpre, CfwsToks pre kpre ∧ getValue cfg n (segsText pre ++ u) =
      (valueBranch cfg n c u >>= fun p => pure ((mkL .value).push (prependAll kpre p.1), p.2)) := by
  subst hu
  rcases hpre with ⟨rfl, hl⟩ | ⟨hne, hok, hf⟩
  · refine ⟨[], rfl, ?_⟩
    have hl' : isCfwsLeader c = false := by simpa [headIs] using hl
    unfold getValue valueBranch
    simp only [segsText, List.nil_append, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, headIs, hl',
      pure_bind]
    by_cases h1 : (c == 34) = true
    · simp only [h1, ↓reduceIte]; rfl
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]; rfl
  · obtain ⟨cs, h1, h2, _⟩ := cfwsSpec_proven.1 n pre (c :: t) hne hok hf hn
    obtain ⟨c0, t0, hct, hc⟩ := segs_head hne hok (c :: t)
    refine ⟨[.node .cfws "cfws" cs [] []], ?_, ?_⟩
    · cases pre with
      | nil => exact absurd rfl hne
      | cons g gs => exact ⟨cs, rfl, h2⟩
    · have hcf : getCfws n (c0 :: t0) = .ok (.node .cfws "cfws" cs [] [], c :: t) := by
        rw [← hct]; exact h1
      unfold getValue valueBranch
      rw [hct]
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, headIs, hc, hcf, pure_bind]
      dsimp only [bind, Except.bind]
      by_cases h1 : (c == 34) = true
      · simp only [h1, ↓reduceIte]; rfl
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]; rfl

/-- `value = quoted-string / attribute` (docstring :2473): for every `_ew.decode` (`cfg`), optional
CFWS `pre` and `post` and rest `r`:
* the empty value raises `HeaderParseError("Expected value but found end of string")`;
* CFWS and nothing raises `HeaderParseError("Expected value but found only <the CFWS text>")`
  (`format(leader)` is `str()` of the CFWSList);
* `quote_string(s)` for any text `s` (with no encoded word that decodes) gives `r` and the `Value`
  of the `QuotedString` of `pre`'s CFWSList, a bare quoted string whose `str()` is
  `quote_string(s)` and whose `value` is `s`, and `post`'s CFWSList;
* a run `m` of characters outside `EXTENDED_ATTRIBUTE_ENDS` gives `r` and the `Value` of the
  `Attribute` of `pre`'s CFWSList, `ValueTerminal(m, 'extended-attrtext')` with its
  `_validate_xtext` defects and `post`'s CFWSList;
* after the optional CFWS, a character of `EXTENDED_ATTRIBUTE_ENDS` other than `"` raises
  `HeaderParseError("expected token but found '<rest>'")`.
Fuel above the length of `s` and of the CFWS text suffices. -/
def ValueSpec : Prop :=
  (∀ (cfg : Cfg) (n : Nat), getValue cfg n [] =
    .error (.hpe (S "Expected value but found end of string"))) ∧
  (∀ (cfg : Cfg) (n : Nat) (pre : List Seg), pre ≠ [] → SegsOk pre → Follows pre [] →
    (segsText pre).length < n →
    getValue cfg n (segsText pre) =
      .error (.hpe (S "Expected value but found only " ++ segsText pre))) ∧
  (∀ (cfg : Cfg) (n : Nat) (pre : List Seg) (s : Str) (post : List Seg) (r : Str),
    (∀ x, cfg.dec x = .caught) → OptCfws pre (quoteString s) → OptCfws post r →
    s.length + 1 < n → (segsText pre ++ segsText post).length < n →
    ∃ b kpre kpost, getValue cfg n (segsText pre ++ quoteString s ++ segsText post ++ r) =
        .ok (.node .value "value" [.node .quotedString "quoted-string" (kpre ++ b :: kpost) [] []] [] [], r) ∧
      b.str = quoteString s ∧ b.value = .ok s ∧ CfwsToks pre kpre ∧ CfwsToks post kpost) ∧
  (∀ (cfg : Cfg) (n : Nat) (pre : List Seg) (m : Str) (post : List Seg) (r : Str),
    OptCfws pre m → m ≠ [] → (∀ x ∈ m, isExtAttributeEnd x = false) →
    OptCfws post r → (post = [] → r = [] ∨ headIs isExtAttributeEnd r = true) →
    (segsText pre ++ m ++ segsText post).length < n →
    ∃ ds kpre kpost, getValue cfg n (segsText pre ++ m ++ segsText post ++ r) =
        .ok (.node .value "value" [.node .attribute "attribute"
          (kpre ++ .term .val m "extended-attrtext" ds :: kpost) [] []] [] [], r) ∧
      XtextDefects m ds ∧ CfwsToks pre kpre ∧ CfwsToks post kpost) ∧
  (∀ (cfg : Cfg) (n : Nat) (pre : List Seg) (u : Str), OptCfws pre u → (segsText pre).length < n →
    headIs (fun c => isExtAttributeEnd c && c != 34) u = true →
    getValue cfg n (segsText pre ++ u) =
      .error (.hpe (S "expected token but found '" ++ u ++ S "'")))

theorem valueSpec_proven : ValueSpec := by
  refine ⟨fun _ _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro cfg n pre hne hok hf hn
    obtain ⟨cs, h1, _, hstr⟩ := cfwsSpec_proven.1 n pre [] hne hok hf hn
    obtain ⟨c0, t0, hct, hc⟩ := segs_head hne hok []
    simp only [List.append_nil] at hct h1
    have hcf : getCfws n (c0 :: t0) = .ok (.node .cfws "cfws" cs [] [], []) := by
      rw [← hct]; exact h1
    unfold getValue
    rw [hct]
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, headIs, hc, hcf, pure_bind]
    dsimp only [bind, Except.bind]
    simp only [List.isEmpty_nil, ↓reduceIte, Option.map_some, Option.getD_some]
    rw [hstr, hct]
    rfl
  · intro cfg n pre s post r hc hpre hpost hs hn
    have hlen1 : (segsText pre).length < n := by simp at hn; omega
    have hlen2 : (segsText post).length < n := by simp at hn; omega
    have hpre' : OptCfws pre (quoteString s ++ (segsText post ++ r)) := by
      rcases hpre with ⟨h1, _⟩ | ⟨h1, h2, h3⟩
      · exact .inl ⟨h1, by rw [quoteString_head]; rfl⟩
      · exact .inr ⟨h1, h2, follows_append _ (by simp [quoteString]) h3⟩
    obtain ⟨kpre, hk, h⟩ := getValue_eval cfg n hpre' hlen1 34 _ (quoteString_head s _)
    obtain ⟨b, kpost, q1, q2, q3, q4⟩ := getQuotedString_q hc n s hpost hs hlen2
    refine ⟨b, kpre, kpost, ?_, q2, q3, hk, q4⟩
    simp only [List.append_assoc]
    rw [h]
    simp only [valueBranch, show (34 == 34) = true by decide, ↓reduceIte]
    rw [q1]
    simp only [bind, Except.bind, pure, Except.pure, prependAll_node hk, mkL, LC.defTy, Tok.push,
      List.nil_append]
  · intro cfg n pre m post r hpre hne hm hpost hr hn
    obtain ⟨c, t, hct⟩ : ∃ c t, m ++ (segsText post ++ r) = c :: t := by
      cases m with
      | nil => exact absurd rfl hne
      | cons c m' => exact ⟨c, m' ++ (segsText post ++ r), rfl⟩
    have hc := hm c (by cases m with
      | nil => exact absurd rfl hne
      | cons c' m' => simp at hct; simp [hct.1])
    have hlen1 : (segsText pre).length < n := by simp at hn; omega
    have hpre' : OptCfws pre (m ++ (segsText post ++ r)) := by
      rcases hpre with ⟨h1, _⟩ | ⟨h1, h2, h3⟩
      · exact .inl ⟨h1, (leader_ends leader_extAttributeEnd hne hm).1⟩
      · exact .inr ⟨h1, h2, follows_append _ hne h3⟩
    obtain ⟨kpre, hk, h⟩ := getValue_eval cfg n hpre' hlen1 c t hct
    have hm0 : OptCfws [] m := .inl ⟨rfl, (leader_ends leader_extAttributeEnd hne hm (x := [])).1 |>.symm ▸
      (by simpa using (leader_ends leader_extAttributeEnd hne hm (x := [])).1)⟩
    obtain ⟨ds, kpre', kpost, a1, a2, a3, a4, _⟩ :=
      extAttributeSpec_proven.1 n [] m post r hm0 hne hm hpost hr (by simp [segsText] at hn ⊢; omega)
    simp only [CfwsToks] at a3
    subst a3
    refine ⟨ds, kpre, kpost, ?_, a2, hk, a4⟩
    simp only [List.append_assoc]
    rw [h]
    have h34 : (c == 34) = false := by
      cases h' : (c == 34)
      · rfl
      · simp at h'; subst h'; exact absurd hc (by decide)
    simp only [valueBranch, h34, Bool.false_eq_true, ↓reduceIte]
    simp only [segsText, List.nil_append, List.append_assoc] at a1
    rw [a1]
    simp only [bind, Except.bind, pure, Except.pure, prependAll_node hk, mkL, LC.defTy, Tok.push,
      List.nil_append]
  · intro cfg n pre u hpre hn hu
    cases u with
    | nil => simp [headIs] at hu
    | cons c t =>
      obtain ⟨kpre, _, h⟩ := getValue_eval cfg n hpre hn c t rfl
      rw [h]
      simp only [headIs, Bool.and_eq_true, bne_iff_ne, ne_eq] at hu
      have h34 : (c == 34) = false := by simpa using hu.2
      simp only [valueBranch, h34, Bool.false_eq_true, ↓reduceIte]
      have hpre0 : OptCfws [] (c :: t) := by
        refine .inl ⟨rfl, ?_⟩
        simp only [headIs]
        cases hl : isCfwsLeader c
        · rfl
        · -- a CFWS leader after the optional CFWS: only possible with no CFWS before
          rcases hpre with ⟨rfl, h0⟩ | ⟨_, _, hf⟩
          · simp [headIs, hl] at h0
          · rcases hf with h0 | ⟨h0, _⟩
            · cases h0
            · simp [headIs, hl] at h0
      have := (extAttributeSpec_proven.2 n [] (c :: t) hpre0 (by simp [segsText]; omega)).2
        (by simp [headIs, hu.1])
      simp only [segsText, List.nil_append] at this
      rw [this]
      rfl

end PyLean.TextLibs.Email
