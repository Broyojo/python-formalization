import PyLean.TextLibs.ReSearchProps
import PyLean.TextLibs.ReCharset3

/-!
`_get_charset_prefix`, `Lib/re/_compiler.py:481-523`, as `_compile_info` uses it (:543-549, :584):
the charset it returns is compiled with the pattern's own `flags` into the INFO block, and
`SRE(search)` skips every start position whose character that set rejects.

It is sound when no leading group switches between ASCII, LOCALE and UNICODE: wherever the
declarative semantics (`ReSem.lean`) finds a match, the first character is in the compiled set.
When a leading group does switch, it is not: `charsetPrefixSoundAll_refuted`, the open
python/cpython#158374, recorded as `bugs/textlibs-re-charset-prefix-type-flags.yaml`.
-/

namespace PyLean.TextLibs.Re

open PyLean

/-- What `SRE(charset)` reads of the flags the INFO charset is compiled with: only the category
codes, by `LOCALE` and `UNICODE` (`_compile_charset`, :237-243). `_optimize_charset(charset)` at
:546 runs without case functions, so nothing in the set folds case. -/
def sreFlags (flags : Nat) : Nat :=
  (if hasFlag flags FLAG_LOCALE then FLAG_LOCALE else 0) +
    (if hasFlag flags FLAG_UNICODE then FLAG_UNICODE else 0)

theorem sreFlags_I (f : Nat) : hasFlag (sreFlags f) FLAG_IGNORECASE = false := by
  unfold sreFlags; cases hasFlag f FLAG_LOCALE <;> cases hasFlag f FLAG_UNICODE <;> decide

theorem sreFlags_L (f : Nat) : hasFlag (sreFlags f) FLAG_LOCALE = hasFlag f FLAG_LOCALE := by
  unfold sreFlags; cases hasFlag f FLAG_LOCALE <;> cases hasFlag f FLAG_UNICODE <;> decide

theorem sreFlags_U (f : Nat) : hasFlag (sreFlags f) FLAG_UNICODE = hasFlag f FLAG_UNICODE := by
  unfold sreFlags; cases hasFlag f FLAG_LOCALE <;> cases hasFlag f FLAG_UNICODE <;> decide

theorem catCode_congr (a b : Nat) (k : Cat) (hL : hasFlag a FLAG_LOCALE = hasFlag b FLAG_LOCALE)
    (hU : hasFlag a FLAG_UNICODE = hasFlag b FLAG_UNICODE) : catCode a k = catCode b k := by
  unfold catCode; rw [hL, hU]

theorem compileCharset_sre (cs : List CItem) (f : Nat) : compileCharset cs (sreFlags f) = compileCharset cs f := by
  unfold compileCharset
  simp [catCode_congr (sreFlags f) f _ (sreFlags_L f) (sreFlags_U f)]

mutual
  /-- No leading group of the `while True` of :482-491 changes `LOCALE` or `UNICODE`. -/
  def sameType (flags : Nat) : List Node → Bool
    | [] => true
    | n :: _ => sameTypeNode flags n

  def sameTypeNode (flags : Nat) : Node → Bool
    | .subpattern _ a d q =>
      (hasFlag (combineFlags flags a d) FLAG_LOCALE == hasFlag flags FLAG_LOCALE) &&
        (hasFlag (combineFlags flags a d) FLAG_UNICODE == hasFlag flags FLAG_UNICODE) &&
        sameType (combineFlags flags a d) q
    | _ => true
end

/-- An uncased literal compares exactly, under any flags but `IGNORECASE|LOCALE`. -/
theorem litEq_uncased_eq (flags a c : Nat)
    (hloc : ¬(hasFlag flags FLAG_IGNORECASE = true ∧ hasFlag flags FLAG_LOCALE = true))
    (hun : match getIscased flags with
      | some f => f a = false
      | none => True) :
    litEq flags a c = (c == a) := by
  unfold litEq
  by_cases hi : hasFlag flags FLAG_IGNORECASE = true
  · have hl : hasFlag flags FLAG_LOCALE = false := by
      cases h1 : hasFlag flags FLAG_LOCALE
      · rfl
      · exact absurd ⟨hi, h1⟩ hloc
    simp only [hi, hl, Bool.not_true, Bool.false_eq_true, if_false]
    unfold getIscased at hun
    simp only [hi, Bool.not_true, Bool.false_eq_true, if_false] at hun
    unfold caseFor
    by_cases hu : hasFlag flags FLAG_UNICODE = true
    · simp only [hi, hl, hu, Bool.not_false, Bool.and_self, if_true] at hun ⊢
      simp [hun]
    · have hu' : hasFlag flags FLAG_UNICODE = false := by simpa using hu
      simp only [hi, hl, hu', Bool.not_false, Bool.and_self, if_true, Bool.false_eq_true, if_false]
        at hun ⊢
      simp [hun]
  · have hi' : hasFlag flags FLAG_IGNORECASE = false := by simpa using hi
    simp [hi']

theorem getIscased_I (flags : Nat) (h : hasFlag flags FLAG_IGNORECASE = true) :
    getIscased flags = some (if hasFlag flags FLAG_UNICODE then unicodeIscased else asciiIscased) := by
  unfold getIscased
  simp only [h, Bool.not_true, Bool.false_eq_true, if_false]
  split <;> simp_all

theorem litEq_noI (flags a c : Nat) (h : hasFlag flags FLAG_IGNORECASE = false) :
    litEq flags a c = (c == a) := by
  unfold litEq; simp [h]

theorem anyRange_false (p : Nat → Bool) : ∀ (n i : Nat), anyRange p n i = false →
    ∀ j, i ≤ j → j < i + n → p j = false := by
  intro n
  induction n with
  | zero => intro i _ j _ h; omega
  | succ n ih =>
    intro i h j h1 h2
    simp only [anyRange, Bool.or_eq_false_iff] at h
    by_cases hj : j = i
    · subst hj; exact h.1
    · exact ih (i + 1) h.2 j (by omega) (by omega)

theorem anyRange_congr (p q : Nat → Bool) : ∀ (n i : Nat), (∀ j, i ≤ j → j < i + n → p j = q j) →
    anyRange p n i = anyRange q n i := by
  intro n
  induction n with
  | zero => intro i _; rfl
  | succ n ih =>
    intro i h
    simp only [anyRange]
    rw [h i (by omega) (by omega), ih (i + 1) (fun j h1 h2 => h j (by omega) (by omega))]

theorem anyRange_eq (ch : Nat) : ∀ (n i : Nat),
    anyRange (fun x => ch == x) n i = (decide (i ≤ ch) && decide (ch < i + n)) := by
  intro n
  induction n with
  | zero => intro i; simp [anyRange] <;> omega
  | succ n ih =>
    intro i
    simp only [anyRange, ih]
    by_cases h1 : ch = i
    · subst h1; simp
    · have : (ch == i) = false := by simpa using h1
      rw [this, Bool.false_or]
      by_cases h2 : i + 1 ≤ ch <;> by_cases h3 : ch < i + 1 + n <;> simp [h2, h3] <;> omega

/-- One item of an `IN` set that `_get_charset_prefix` keeps hits the same characters under the
group's flags (the pattern body) and under what the INFO charset is compiled with. -/
theorem itemHit_same (flags fo : Nat) (it : SetItem) (ch : Nat)
    (hL : hasFlag flags FLAG_LOCALE = hasFlag fo FLAG_LOCALE)
    (hU : hasFlag flags FLAG_UNICODE = hasFlag fo FLAG_UNICODE)
    (hloc : ¬(hasFlag flags FLAG_IGNORECASE = true ∧ hasFlag flags FLAG_LOCALE = true))
    (hun : match getIscased flags with
      | some f => inCased f [it] = false
      | none => True) :
    itemHit flags it ch = itemHit (sreFlags fo) it ch := by
  cases it with
  | literal a =>
    simp only [itemHit]
    rw [litEq_noI _ _ _ (sreFlags_I fo), litEq_uncased_eq flags a ch hloc (by
      cases h : getIscased flags with
      | none => trivial
      | some f => rw [h] at hun; simpa [inCased] using hun)]
  | range lo hi =>
    simp only [itemHit, sreFlags_I, Bool.false_eq_true, if_false]
    split
    · rename_i hi'
      cases h : getIscased flags with
      | none => rw [getIscased_I _ hi'] at h; cases h
      | some f =>
        rw [h] at hun
        simp only [inCased, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff] at hun
        have hr : rangeCased f lo hi = false := hun.2
        unfold rangeCased at hr
        rw [anyRange_congr _ (fun x => ch == x) _ _ (fun j h1 h2 => by
          rw [litEq_uncased_eq flags j ch hloc (by rw [h]; exact anyRange_false f _ _ hr j h1 h2)]),
          anyRange_eq]
        by_cases h1 : lo ≤ ch <;> by_cases h2 : ch < lo + (hi + 1 - lo) <;> by_cases h3 : ch ≤ hi <;>
          simp [h1, h2, h3] <;> omega
    · rfl
  | category k =>
    simp only [itemHit]
    rw [catCode_congr flags (sreFlags fo) k (by rw [sreFlags_L, hL]) (by rw [sreFlags_U, hU])]
  | negate => rfl

theorem setHit_same (flags fo : Nat) (s : List SetItem) (ch : Nat)
    (hL : hasFlag flags FLAG_LOCALE = hasFlag fo FLAG_LOCALE)
    (hU : hasFlag flags FLAG_UNICODE = hasFlag fo FLAG_UNICODE)
    (hloc : ¬(hasFlag flags FLAG_IGNORECASE = true ∧ hasFlag flags FLAG_LOCALE = true))
    (hun : match getIscased flags with
      | some f => inCased f s = false
      | none => True) :
    setHit flags s ch = setHit (sreFlags fo) s ch := by
  have hany : s.any (fun it => itemHit flags it ch) = s.any (fun it => itemHit (sreFlags fo) it ch) := by
    induction s with
    | nil => rfl
    | cons it s ih =>
      have h1 : match getIscased flags with
          | some f => inCased f [it] = false
          | none => True := by
        cases h : getIscased flags with
        | none => trivial
        | some f =>
          rw [h] at hun
          simp only [inCased, List.any_cons, Bool.or_eq_false_iff] at hun
          simp [inCased, hun.1]
      have h2 : match getIscased flags with
          | some f => inCased f s = false
          | none => True := by
        cases h : getIscased flags with
        | none => trivial
        | some f =>
          rw [h] at hun
          simp only [inCased, List.any_cons, Bool.or_eq_false_iff] at hun
          exact hun.2
      simp only [List.any_cons]
      rw [itemHit_same flags fo it ch hL hU hloc h1, ih h2]
  unfold setHit
  rw [hany]

/-- `branchPrefix`: every alternative starts with an uncased literal, which is in the set; the
set holds literals only. -/
theorem branchPrefix_spec (cased : Nat → Bool) : ∀ (alts : List (List Node)) (acc cs : List SetItem),
    branchPrefix cased alts acc = some cs →
    (∀ x ∈ acc, x ∈ cs) ∧
    (∀ a ∈ alts, ∃ av rest, a = .literal av :: rest ∧ cased av = false ∧ SetItem.literal av ∈ cs) ∧
    ((∀ x ∈ acc, ∃ v, x = .literal v) → ∀ x ∈ cs, ∃ v, x = .literal v) := by
  intro alts
  induction alts with
  | nil =>
    intro acc cs h
    simp only [branchPrefix, Option.some.injEq] at h
    subst h
    exact ⟨fun x hx => hx, by simp, fun h => h⟩
  | cons a as ih =>
    intro acc cs h
    match a with
    | [] => simp [branchPrefix] at h
    | .literal av :: rest =>
      simp only [branchPrefix] at h
      split at h
      · cases h
      · rename_i hc
        obtain ⟨h1, h2, h3⟩ := ih _ _ h
        refine ⟨fun x hx => h1 x (by simp [hx]), fun b hb => ?_, fun hl => h3 (fun x hx => ?_)⟩
        · simp only [List.mem_cons] at hb
          rcases hb with hb | hb
          · subst hb
            exact ⟨av, rest, rfl, by simpa using hc, h1 _ (by simp)⟩
          · exact h2 b hb
        · simp only [List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | hx
          · exact hl x hx
          · exact ⟨av, hx⟩
    | .notLiteral _ :: _ => simp [branchPrefix] at h
    | .any :: _ => simp [branchPrefix] at h
    | .in_ _ :: _ => simp [branchPrefix] at h
    | .at_ _ :: _ => simp [branchPrefix] at h
    | .groupref _ :: _ => simp [branchPrefix] at h
    | .grouprefExists _ _ _ :: _ => simp [branchPrefix] at h
    | .branch _ :: _ => simp [branchPrefix] at h
    | .subpattern _ _ _ _ :: _ => simp [branchPrefix] at h
    | .repeat_ _ _ _ _ :: _ => simp [branchPrefix] at h
    | .atomic _ :: _ => simp [branchPrefix] at h
    | .assert_ _ _ :: _ => simp [branchPrefix] at h
    | .assertNot _ _ :: _ => simp [branchPrefix] at h
    | .failure :: _ => simp [branchPrefix] at h

theorem semAlts_some (c : SemCfg) : ∀ (f : Nat) (alts : List (List Node)) (flags pos : Nat) (st : SemSt)
    (k : Nat → SemSt → SemR) (r : Nat × SemSt), semAlts c f alts flags pos st k = some (some r) →
    ∃ a ∈ alts, ∃ f', semSeq c f' a flags pos st k = some (some r) := by
  intro f
  induction f with
  | zero => intro alts flags pos st k r h; simp [semAlts] at h
  | succ f ih =>
    intro alts flags pos st k r h
    match alts with
    | [] => simp [semAlts] at h
    | a :: as =>
      simp only [semAlts] at h
      split at h
      · cases h
      · obtain ⟨b, hb, f', h'⟩ := ih as flags pos st k r h
        exact ⟨b, by simp [hb], f', h'⟩
      · rename_i heq
        cases h
        exact ⟨a, by simp, f, heq⟩

theorem semSeq_lit_head (c : SemCfg) (f av : Nat) (rest : List Node) (flags pos : Nat) (st : SemSt)
    (k : Nat → SemSt → SemR) (r : Nat × SemSt)
    (h : semSeq c f (.literal av :: rest) flags pos st k = some (some r)) :
    pos < c.endp ∧ litEq flags av (c.ch pos) = true := by
  cases f with
  | zero => simp [semSeq] at h
  | succ f =>
    rw [sem_cons] at h
    cases f with
    | zero => simp [semNode] at h
    | succ f =>
      have hl : semNode c (f + 1) (.literal av) flags pos st
          (fun p st => semSeq c (f + 1) rest flags p st k) =
          if (decide (pos < c.endp) && litEq flags av (c.ch pos)) = true then
            semSeq c (f + 1) rest flags (pos + 1) st k
          else some none := by
        simp only [semNode] <;> rfl
      rw [hl] at h
      by_cases hc : (decide (pos < c.endp) && litEq flags av (c.ch pos)) = true
      · simpa using hc
      · rw [if_neg hc] at h; cases h

/-- What the theorem concludes, for the set `cs` found under outer flags `fo`. -/
def FirstIn (c : SemCfg) (fo : Nat) (cs : List SetItem) (pos : Nat) : Prop :=
  pos < c.endp ∧ setHit (sreFlags fo) cs (c.ch pos) = true

mutual
  theorem cp_sound_list (c : SemCfg) (fo : Nat) : ∀ (flags : Nat) (p : List Node) (cs : List SetItem),
      hasFlag flags FLAG_LOCALE = hasFlag fo FLAG_LOCALE →
      hasFlag flags FLAG_UNICODE = hasFlag fo FLAG_UNICODE →
      ¬(hasFlag flags FLAG_IGNORECASE = true ∧ hasFlag flags FLAG_LOCALE = true) →
      sameType flags p = true → charsetPrefix flags p = some cs →
      ∀ (f pos : Nat) (st : SemSt) (k : Nat → SemSt → SemR) (r : Nat × SemSt),
        semSeq c f p flags pos st k = some (some r) → FirstIn c fo cs pos
    | flags, [], cs, _, _, _, _, hcp, _, _, _, _, _, _ => by simp [charsetPrefix] at hcp
    | flags, n :: ns, cs, hL, hU, hloc, hst, hcp, f, pos, st, k, r, hs => by
      cases f with
      | zero => simp [semSeq] at hs
      | succ f =>
        rw [sem_cons] at hs
        exact cp_sound_node c fo flags n cs hL hU hloc (by simpa [sameType] using hst)
          (by simpa [charsetPrefix] using hcp) f pos st _ r hs

  theorem cp_sound_node (c : SemCfg) (fo : Nat) : ∀ (flags : Nat) (n : Node) (cs : List SetItem),
      hasFlag flags FLAG_LOCALE = hasFlag fo FLAG_LOCALE →
      hasFlag flags FLAG_UNICODE = hasFlag fo FLAG_UNICODE →
      ¬(hasFlag flags FLAG_IGNORECASE = true ∧ hasFlag flags FLAG_LOCALE = true) →
      sameTypeNode flags n = true → charsetPrefixNode flags n = some cs →
      ∀ (f pos : Nat) (st : SemSt) (k : Nat → SemSt → SemR) (r : Nat × SemSt),
        semNode c f n flags pos st k = some (some r) → FirstIn c fo cs pos
    | flags, .subpattern g a d q, cs, hL, hU, _, hst, hcp, f, pos, st, k, r, hs => by
      simp only [sameTypeNode, Bool.and_eq_true, beq_iff_eq] at hst
      obtain ⟨⟨hL1, hU1⟩, hst⟩ := hst
      simp only [charsetPrefixNode] at hcp
      split at hcp
      · cases hcp
      · rename_i hil
        have hloc1 : ¬(hasFlag (combineFlags flags a d) FLAG_IGNORECASE = true ∧
            hasFlag (combineFlags flags a d) FLAG_LOCALE = true) := by
          intro h; apply hil; simp [h.1, h.2]
        cases f with
        | zero => simp [semNode] at hs
        | succ f =>
          match g with
          | none =>
            have e : semNode c (f + 1) (.subpattern none a d q) flags pos st k =
                semSeq c f q (combineFlags flags a d) pos st k := by simp only [semNode] <;> rfl
            rw [e] at hs
            exact cp_sound_list c fo _ q cs (hL1.trans hL) (hU1.trans hU) hloc1 hst hcp f pos st k r hs
          | some 0 =>
            have e : semNode c (f + 1) (.subpattern (some 0) a d q) flags pos st k =
                semSeq c f q (combineFlags flags a d) pos st k := by simp only [semNode] <;> rfl
            rw [e] at hs
            exact cp_sound_list c fo _ q cs (hL1.trans hL) (hU1.trans hU) hloc1 hst hcp f pos st k r hs
          | some (g + 1) =>
            have e : semNode c (f + 1) (.subpattern (some (g + 1)) a d q) flags pos st k =
                semSeq c f q (combineFlags flags a d) pos (setMark st (2 * g) pos) (fun q st =>
                  k q { (setMark st (2 * g + 1) q) with last := some (g + 1) }) := by
              simp only [semNode] <;> rfl
            rw [e] at hs
            exact cp_sound_list c fo _ q cs (hL1.trans hL) (hU1.trans hU) hloc1 hst hcp f pos _ _ r hs
    | flags, .literal av, cs, hL, hU, hloc, _, hcp, f, pos, st, k, r, hs => by
      simp only [charsetPrefixNode] at hcp
      have hun : match getIscased flags with
          | some f => f av = false
          | none => True := by
        cases h : getIscased flags with
        | none => trivial
        | some g =>
          rw [h] at hcp
          simp only at hcp
          show g av = false
          cases hg : g av
          · rfl
          · simp [hg] at hcp
      have hcs : cs = [.literal av] := by
        cases h : getIscased flags with
        | none => rw [h] at hcp; simpa using hcp.symm
        | some g =>
          rw [h] at hcp hun
          simp only at hcp hun
          simp [hun] at hcp
          exact hcp.symm
      subst hcs
      cases f with
      | zero => simp [semNode] at hs
      | succ f =>
        have e : semNode c (f + 1) (.literal av) flags pos st k =
            if (decide (pos < c.endp) && litEq flags av (c.ch pos)) = true then k (pos + 1) st
            else some none := by simp only [semNode] <;> rfl
        rw [e] at hs
        by_cases hc : (decide (pos < c.endp) && litEq flags av (c.ch pos)) = true
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          have ha := litEq_uncased flags av _ hloc hun hc.2
          refine ⟨hc.1, ?_⟩
          simp [setHit, itemHit, litEq_noI _ _ _ (sreFlags_I fo), ha]
        · rw [if_neg hc] at hs; cases hs
    | flags, .in_ s, cs, hL, hU, hloc, _, hcp, f, pos, st, k, r, hs => by
      simp only [charsetPrefixNode] at hcp
      have hun : match getIscased flags with
          | some f => inCased f s = false
          | none => True := by
        cases h : getIscased flags with
        | none => trivial
        | some g =>
          rw [h] at hcp; simp only at hcp
          show inCased g s = false
          cases hg : inCased g s
          · rfl
          · simp [hg] at hcp
      have hcs : cs = s := by
        cases h : getIscased flags with
        | none => rw [h] at hcp; simpa using hcp.symm
        | some g =>
          rw [h] at hcp hun
          simp only at hcp hun
          simp [hun] at hcp
          exact hcp.symm
      subst hcs
      cases f with
      | zero => simp [semNode] at hs
      | succ f =>
        have e : semNode c (f + 1) (.in_ cs) flags pos st k =
            if (decide (pos < c.endp) && setHit flags cs (c.ch pos)) = true then k (pos + 1) st
            else some none := by simp only [semNode] <;> rfl
        rw [e] at hs
        by_cases hc : (decide (pos < c.endp) && setHit flags cs (c.ch pos)) = true
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          exact ⟨hc.1, by rw [← setHit_same flags fo cs _ hL hU hloc hun]; exact hc.2⟩
        · rw [if_neg hc] at hs; cases hs
    | flags, .branch alts, cs, _, _, hloc, _, hcp, f, pos, st, k, r, hs => by
      simp only [charsetPrefixNode] at hcp
      obtain ⟨_, h2, h3⟩ := branchPrefix_spec _ alts [] cs hcp
      have hlit := h3 (by simp)
      cases f with
      | zero => simp [semNode] at hs
      | succ f =>
        have e : semNode c (f + 1) (.branch alts) flags pos st k = semAlts c f alts flags pos st k := by
          simp only [semNode] <;> rfl
        rw [e] at hs
        obtain ⟨a, ha, f', h'⟩ := semAlts_some c f alts flags pos st k r hs
        obtain ⟨av, rest, rfl, hcas, hmem⟩ := h2 a ha
        obtain ⟨hp, heq⟩ := semSeq_lit_head c f' av rest flags pos st k r h'
        have hun : match getIscased flags with
            | some f => f av = false
            | none => True := by
          cases h : getIscased flags with
          | none => trivial
          | some g => rw [h] at hcas; simpa using hcas
        have ha := litEq_uncased flags av _ hloc hun heq
        refine ⟨hp, ?_⟩
        have hneg : cs.contains .negate = false := by
          cases hc : cs.contains .negate with
          | false => rfl
          | true =>
            obtain ⟨v, hv⟩ := hlit .negate (by simpa using hc)
            cases hv
        unfold setHit
        rw [hneg]
        simp only [Bool.false_eq_true, if_false, List.any_eq_true]
        exact ⟨_, hmem, by simp [itemHit, litEq_noI _ _ _ (sreFlags_I fo), ha]⟩
    | flags, .notLiteral _, cs, _, _, _, _, hcp, _, _, _, _, _, _ => by simp [charsetPrefixNode] at hcp
    | flags, .any, cs, _, _, _, _, hcp, _, _, _, _, _, _ => by simp [charsetPrefixNode] at hcp
    | flags, .at_ _, cs, _, _, _, _, hcp, _, _, _, _, _, _ => by simp [charsetPrefixNode] at hcp
    | flags, .groupref _, cs, _, _, _, _, hcp, _, _, _, _, _, _ => by simp [charsetPrefixNode] at hcp
    | flags, .grouprefExists _ _ _, cs, _, _, _, _, hcp, _, _, _, _, _, _ => by
      simp [charsetPrefixNode] at hcp
    | flags, .repeat_ _ _ _ _, cs, _, _, _, _, hcp, _, _, _, _, _, _ => by simp [charsetPrefixNode] at hcp
    | flags, .atomic _, cs, _, _, _, _, hcp, _, _, _, _, _, _ => by simp [charsetPrefixNode] at hcp
    | flags, .assert_ _ _, cs, _, _, _, _, hcp, _, _, _, _, _, _ => by simp [charsetPrefixNode] at hcp
    | flags, .assertNot _ _, cs, _, _, _, _, hcp, _, _, _, _, _, _ => by simp [charsetPrefixNode] at hcp
    | flags, .failure, cs, _, _, _, _, hcp, _, _, _, _, _, _ => by simp [charsetPrefixNode] at hcp
end

/-- `_get_charset_prefix`, `Lib/re/_compiler.py:481-523`, as `_compile_info` uses it.

Soundness: wherever the declarative semantics matches `p` under `flags`, the first character is
in the set `cs`, under the flags the INFO block reads (`setHit (sreFlags flags)`), and so `SRE(charset)`
on the words `_compile_info` writes, `compileCharset (optimizeCharset cs) flags` (:546, :584),
accepts it (`textlibs-re-charset-preserved`). Hypotheses: the guard of `_compile_info` (:539, no
charset under `IGNORECASE|LOCALE`); `sameType`, that no leading group switches between ASCII, LOCALE
and UNICODE (without it this is false, `charsetPrefixSoundAll_refuted`); and for the engine part
`NegHead cs`, the parser's invariant that `NEGATE` comes first, and enough fuel.

The other conjuncts pin what soundness alone cannot (returning `None` is always sound): without
IGNORECASE a leading `IN` is returned as it is; under IGNORECASE a range past U+FFFF gives `None`
(:518-519); a leading group whose flags have IGNORECASE and LOCALE gives `None` (:490-491); and a
group is looked through with the combined flags (:488-489). -/
def CharsetPrefixSound : Prop :=
  (∀ (c : SemCfg) (p : List Node) (flags f pos : Nat) (st : SemSt) (k : Nat → SemSt → SemR)
    (r : Nat × SemSt) (cs : List SetItem),
    ¬(hasFlag flags FLAG_IGNORECASE = true ∧ hasFlag flags FLAG_LOCALE = true) →
    sameType flags p = true → charsetPrefix flags p = some cs →
    semSeq c f p flags pos st k = some (some r) →
    pos < c.endp ∧ setHit (sreFlags flags) cs (c.ch pos) = true ∧
    ∀ (e : Env) (set fuel : Nat), NegHead cs →
      (optimizeCharset (cs.map ofSetItem) none).1.length + 1 ≤ fuel →
      Slice e set (compileCharset (optimizeCharset (cs.map ofSetItem) none).1 flags) →
      sreCharset e (c.ch pos) fuel set true = true) ∧
  (∀ (flags : Nat) (s : List SetItem) (rest : List Node), hasFlag flags FLAG_IGNORECASE = false →
    charsetPrefix flags (.in_ s :: rest) = some s) ∧
  (∀ (flags lo hi : Nat) (rest : List Node), hasFlag flags FLAG_IGNORECASE = true → hi > 0xffff →
    charsetPrefix flags (.in_ [.range lo hi] :: rest) = none) ∧
  (∀ (flags : Nat) (g : Option Nat) (a d : Nat) (q rest : List Node),
    hasFlag (combineFlags flags a d) FLAG_IGNORECASE = true →
    hasFlag (combineFlags flags a d) FLAG_LOCALE = true →
    charsetPrefix flags (.subpattern g a d q :: rest) = none) ∧
  (∀ (flags : Nat) (g : Option Nat) (a d : Nat) (q rest : List Node),
    ¬(hasFlag (combineFlags flags a d) FLAG_IGNORECASE = true ∧
      hasFlag (combineFlags flags a d) FLAG_LOCALE = true) →
    charsetPrefix flags (.subpattern g a d q :: rest) = charsetPrefix (combineFlags flags a d) q)

theorem charsetPrefixSound_proven : CharsetPrefixSound := by
  refine ⟨fun c p flags f pos st k r cs hloc hst hcp hs => ?_, ?_, ?_, ?_, ?_⟩
  · have h := cp_sound_list c flags flags p cs rfl rfl hloc hst hcp f pos st k r hs
    refine ⟨h.1, h.2, fun e set fuel hneg hf hsl => ?_⟩
    rw [← compileCharset_sre] at hsl
    rw [charsetPreserved_proven e (sreFlags flags) (c.ch pos) set fuel cs (sreFlags_I flags) hneg hf hsl]
    exact h.2
  · intro flags s rest h
    simp [charsetPrefix, charsetPrefixNode, getIscased, h]
  · intro flags lo hi rest h1 h2
    simp only [charsetPrefix, charsetPrefixNode, getIscased_I flags h1]
    simp [inCased, h2]
  · intro flags g a d q rest h1 h2
    simp [charsetPrefix, charsetPrefixNode, h1, h2]
  · intro flags g a d q rest h
    simp only [charsetPrefix, charsetPrefixNode]
    split
    · rename_i h'; exact absurd (by simpa using h') h
    · rfl

/-- The same soundness without `sameType`: false. `re.search(r'(?u:\w)', 'é', re.ASCII)` misses
the match `re.match` finds (python/cpython#158374, open): the group's `\w` is Unicode, the INFO
block's is ASCII. -/
def CharsetPrefixSoundAll : Prop :=
  ∀ (c : SemCfg) (p : List Node) (flags f pos : Nat) (st : SemSt) (k : Nat → SemSt → SemR)
    (r : Nat × SemSt) (cs : List SetItem),
    ¬(hasFlag flags FLAG_IGNORECASE = true ∧ hasFlag flags FLAG_LOCALE = true) →
    charsetPrefix flags p = some cs →
    semSeq c f p flags pos st k = some (some r) →
    pos < c.endp ∧ setHit (sreFlags flags) cs (c.ch pos) = true

/-- `(?u:\w)` under `re.ASCII` (flags 256, the group adds UNICODE, 32), on `'é'` (0xE9). -/
def cpWitCfg : SemCfg := ⟨#[0xE9], 1, [], false⟩
def cpWitPat : List Node := [.subpattern none 32 0 [.in_ [.category .word]]]

/-- Where a successful run stops. -/
def semStop : SemR → Option Nat
  | some (some (q, _)) => some q
  | _ => none

theorem semStop_some (x : SemR) (q : Nat) (h : semStop x = some q) : ∃ st, x = some (some (q, st)) := by
  match x with
  | some (some (q', st)) =>
    simp only [semStop, Option.some.injEq] at h
    exact ⟨st, by rw [h]⟩
  | some none => simp [semStop] at h
  | none => simp [semStop] at h

/-- The group's `\w` (Unicode, `CATEGORY_UNI_WORD`) takes `'é'`, the INFO block's (ASCII,
`CATEGORY_WORD`) does not. Run on 3.15.2: `re.match(r'(?u:\w)', 'é', re.ASCII)` matches,
`re.search` returns `None`, and `_code` writes `CATEGORY, CATEGORY_WORD` in the INFO block. -/
theorem cp_witness :
    charsetPrefix 256 cpWitPat = some [.category .word] ∧
    semStop (semSeq cpWitCfg 4 cpWitPat 256 0 { marks := #[] } done_) = some 1 ∧
    setHit (sreFlags 256) [.category .word] (cpWitCfg.ch 0) = false := by
  decide +kernel

theorem charsetPrefixSoundAll_refuted : ¬CharsetPrefixSoundAll := by
  intro h
  obtain ⟨st, hst⟩ := semStop_some _ _ cp_witness.2.1
  have := (h cpWitCfg cpWitPat 256 4 0 { marks := #[] } done_ (1, st) [.category .word]
    (by decide) cp_witness.1 hst).2
  rw [cp_witness.2.2] at this
  cases this

end PyLean.TextLibs.Re
