import PyLean.TextLibs.ReOptExact

/-!
`_simple` and `_compile_info` of `Lib/re/_compiler.py`: exactly which patterns the first accepts, and exactly the words that the
second adds to `code`.
-/

namespace PyLean.TextLibs.Re

open PyLean

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ### `_simple` -/

/-- A pattern of one item, which is a `LITERAL`, `NOT_LITERAL`, `ANY` or `IN`, or a group that does not capture around such a
pattern. -/
inductive UnitPat : List Node → Prop where
  | literal (c : Nat) : UnitPat [.literal c]
  | notLiteral (c : Nat) : UnitPat [.notLiteral c]
  | any : UnitPat [.any]
  | in_ (s : List SetItem) : UnitPat [.in_ s]
  | group (add del : Nat) (p : List Node) : UnitPat p → UnitPat [.subpattern none add del p]

/-- `g` is `_simple`: it accepts those patterns and no other, so it refuses the empty pattern, every pattern of two or more
items, every group that captures, and every other single item. -/
def SimpleIs (g : List Node → Bool) : Prop := ∀ p, g p = true ↔ UnitPat p

theorem simple_unit : ∀ p, simple p = true → UnitPat p
  | [], h => by simp [simple] at h
  | _ :: _ :: _, h => by simp [simple] at h
  | [.literal c], _ => .literal c
  | [.notLiteral c], _ => .notLiteral c
  | [.any], _ => .any
  | [.in_ s], _ => .in_ s
  | [.subpattern none a d p], h => .group a d p (simple_unit p (by simpa only [simple, simpleNode] using h))
  | [.subpattern (some _) _ _ _], h => by simp [simple, simpleNode] at h
  | [.repeat_ _ _ _ _], h => by simp [simple, simpleNode] at h
  | [.atomic _], h => by simp [simple, simpleNode] at h
  | [.failure], h => by simp [simple, simpleNode] at h
  | [.assert_ _ _], h => by simp [simple, simpleNode] at h
  | [.assertNot _ _], h => by simp [simple, simpleNode] at h
  | [.at_ _], h => by simp [simple, simpleNode] at h
  | [.branch _], h => by simp [simple, simpleNode] at h
  | [.groupref _], h => by simp [simple, simpleNode] at h
  | [.grouprefExists _ _ _], h => by simp [simple, simpleNode] at h

/-- `_simple`, `Lib/re/_compiler.py:412-419`, is as `SimpleIs` says. -/
def SimpleExact : Prop := SimpleIs simple

theorem simpleExact_proven : SimpleExact := by
  refine fun p => ⟨simple_unit p, fun h => ?_⟩
  induction h with
  | group a d p _ ih => simpa only [simple, simpleNode] using ih
  | _ => rfl

/-! ### `_compile_info` -/

/-- `Lib/re/_compiler.py:544-549`: the charset for the first character, `None` being `[]`, which the source treats alike. -/
def startSet (p : List Node) (flags : Nat) : Py (List CItem) :=
  match charsetPrefix flags p with
  | none => .ok []
  | some cs =>
    if cs.isEmpty then .ok []
    else
      let r := optimizeCharset (cs.map ofSetItem) none
      if r.2 then .error (.assertionError "") else .ok (if r.1 = [CItem.neg] then [] else r.1)

/-- `_compile_info`, `Lib/re/_compiler.py:525-585`: the outcome and the list `code` as it is left. `w` is `pattern.getwidth()`
and `p` is `pattern.data`. -/
def compileInfoE (w : Nat × Nat) (p : List Node) (flags : Nat) (code : List Nat) : Py Unit × List Nat :=
  let lo := w.1
  let hi := if w.2 > MAXCODE then MAXCODE else w.2                                        -- :529-531
  if lo = 0 then (.ok (), code ++ [OP_INFO, 4, 0, lo, hi])                                -- :532-534
  else
    let look := !(hasFlag flags FLAG_IGNORECASE && hasFlag flags FLAG_LOCALE)             -- :539
    let (pfx, skip, gotAll) :=                                                            -- :536-541
      if look then literalPrefix (treeSize p + 1) p flags [] none else ([], some 0, false)
    let charset : Py (List CItem) :=                                                      -- :538, :543
      if look && pfx.isEmpty then startSet p flags
      else .ok []
    match charset with
    | .error e => (.error e, code)
    | .ok charset =>
      let code := code ++ [OP_INFO]                                                       -- :556
      let at_ := code.length                                                              -- :557
      let code := code ++ [0]
      let mask := if !pfx.isEmpty then (if skip = none ∧ gotAll = true then 1 ||| 2 else 1) -- :559-565
        else if !charset.isEmpty then 4 else 0
      let code := code ++ [mask]                                                          -- :566
      let (code, pfx) := if lo < MAXCODE then (code ++ [lo], pfx) else (code ++ [MAXCODE], pfx.take MAXCODE) -- :568-572
      let code := code ++ [hi]                                                            -- :573
      let r : Py Unit × List Nat :=
        if !pfx.isEmpty then                                                              -- :575-582
          (.ok (), code ++ [pfx.length] ++ [skip.getD pfx.length] ++ pfx ++ overlapTable pfx)
        else if !charset.isEmpty then compileCharsetE (charset.map ofCItem) flags code    -- :583-584
        else (.ok (), code)
      match r with
      | (.error e, code) => (.error e, code)
      | (.ok _, code) => (.ok (), code.set at_ (code.length - at_))                       -- :585

/-- The charset of the first character that `_compile_info` uses: the one of `_get_charset_prefix`, optimized, unless that is
everything (`[NEGATE]`) or nothing. -/
def firstSet (p : List Node) (flags : Nat) : Option (List CItem) :=
  match charsetPrefix flags p with
  | none => none
  | some cs =>
    let c := (expected (cs.map ofSetItem) none).1
    if c = [] ∨ c = [.neg] then none else some c

abbrev FnInfo := Nat × Nat → List Node → Nat → List Nat → Py Unit × List Nat

/-- `g` is `_compile_info`, for every width `(lo, hi)`, pattern, flags and list `code`. It never raises and only adds these words
to `code`, `M` being `MAXCODE`, `2 ** 32 - 1`:
* `INFO, 4, 0, 0, min(hi, M)` when `lo` is 0;
* when `_get_literal_prefix` gives a prefix that is not empty: `INFO`, the skip `2 * len(P) + 6`, 3 if the prefix is the whole
  pattern and no group is in it and else 1, `min(lo, M)`, `min(hi, M)`, `len(P)`, the `prefix_skip` or `len(P)` for `None`, `P`
  and its overlap table; `P` is the prefix, cut to `M` characters when `lo >= M`;
* when not, and there is a charset `c` for the first character: `INFO`, the skip `len(W) + 4`, 4, `min(lo, M)`, `min(hi, M)` and
  `W`, the words of `c`;
* and otherwise `INFO, 4, 0, min(lo, M), min(hi, M)`. With `IGNORECASE` and `LOCALE` it is always this one. -/
def InfoIs (g : FnInfo) : Prop :=
  ∀ (lo hi : Nat) (p : List Node) (flags : Nat) (code : List Nat),
    let L := min lo MAXCODE
    let H := min hi MAXCODE
    let clash := flags.testBit 1 = true ∧ flags.testBit 2 = true
    let lp := literalPrefix (treeSize p + 1) p flags [] none
    (lo = 0 → g (lo, hi) p flags code = (.ok (), code ++ [14, 4, 0, 0, H])) ∧
    (lo ≠ 0 → ¬ clash → lp.1 ≠ [] →
      let P := if lo < MAXCODE then lp.1 else lp.1.take MAXCODE
      g (lo, hi) p flags code = (.ok (), code ++ [14, 2 * P.length + 6, if lp.2.1 = none ∧ lp.2.2 = true then 3 else 1, L, H, P.length,
        lp.2.1.getD P.length] ++ P ++ overlapTable P)) ∧
    (lo ≠ 0 → ¬ clash → lp.1 = [] → ∀ c, firstSet p flags = some c →
      g (lo, hi) p flags code = (.ok (), code ++ [14, (compileCharset c flags).length + 4, 4, L, H] ++ compileCharset c flags)) ∧
    (lo ≠ 0 → (clash ∨ (lp.1 = [] ∧ firstSet p flags = none)) → g (lo, hi) p flags code = (.ok (), code ++ [14, 4, 0, L, H]))

/-- `_compile_info` is as `InfoIs` says, and `compileInfoW`, which the models of `_code` and `compile` use, is what it adds, for
a literal prefix of at most `MAXCODE` characters. -/
def CompileInfoExact : Prop :=
  InfoIs compileInfoE ∧ ∀ (w : Nat × Nat) (p : List Node) (flags : Nat) (code : List Nat),
    (literalPrefix (treeSize p + 1) p flags [] none).1.length ≤ MAXCODE →
    compileInfoE w p flags code = (.ok (), code ++ compileInfoW w p flags)

theorem overlap_len (P : List Nat) : (overlapTable P).length = P.length := (overlapTableLaw_proven P).1

theorem hasIgnore (flags : Nat) : hasFlag flags FLAG_IGNORECASE = flags.testBit 1 := and_pow_ne flags 1

theorem clampMax (x : Nat) : (if x > MAXCODE then MAXCODE else x) = min x MAXCODE := by
  rw [Nat.min_def]
  split <;> split <;> omega

/-- The skip word: the list from the word after `INFO` on. -/
theorem patch (code body : List Nat) (n : Nat) (h : body.length + 1 = n) :
    (code ++ [OP_INFO] ++ [0] ++ body).set (code ++ [OP_INFO]).length ((code ++ [OP_INFO] ++ [0] ++ body).length - (code ++ [OP_INFO]).length) =
      code ++ [14, n] ++ body := by
  have e : (code ++ [OP_INFO] ++ [0] ++ body).length - (code ++ [OP_INFO]).length = n := by simp; omega
  rw [e, List.append_assoc (code ++ [OP_INFO]), List.set_append_right _ _ (Nat.le_refl _), Nat.sub_self]
  simp [OP_INFO]

theorem optimizeCharset_nil : (optimizeCharset [] none).1 = [] := by
  rw [optimizeExact_proven]
  have h : runsFrom (fun i => decide (i ∈ ([] : List Nat))) 256 0 = [] := runsFrom_none _ _ _ fun x _ _ => by simp
  unfold expected seeAll
  simp only [Bool.false_eq_true, if_false, h]
  simp

/-- The charset that the source has, as `firstSet`. -/
theorem charset_eq (p : List Node) (flags : Nat) : startSet p flags = .ok ((firstSet p flags).getD []) := by
  unfold startSet firstSet
  cases charsetPrefix flags p with
  | none => rfl
  | some cs =>
    cases cs with
    | nil =>
      have : (expected (([] : List SetItem).map ofSetItem) none).1 = [] := by
        rw [← optimizeExact_proven]
        have := optimizeCharset_nil
        exact this
      simp only [this, List.isEmpty_nil, if_true, true_or, Option.getD_none]
    | cons x cs =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, if_false, optimize_uncased]
      rw [optimizeExact_proven]
      generalize (expected ((x :: cs).map ofSetItem) none).1 = c
      by_cases h1 : c = [CItem.neg]
      · simp [h1]
      · by_cases h2 : c = []
        · simp [h2]
        · simp [h1, h2]

theorem firstSet_ne {p : List Node} {flags : Nat} {c : List CItem} (h : firstSet p flags = some c) : c ≠ [] := by
  unfold firstSet at h
  split at h
  · cases h
  · simp only at h
    split at h
    · cases h
    · rename_i hn
      simp only [Option.some.injEq] at h
      rw [← h]
      exact fun e => hn (.inl e)

theorem infoExact : InfoIs compileInfoE := by
  intro lo hi p flags code
  simp only
  generalize hlp : literalPrefix (treeSize p + 1) p flags [] none = lp
  obtain ⟨pfx, skip, all⟩ := lp
  refine ⟨fun h => ?_, fun h hc hp => ?_, fun h hc hp c hs => ?_, fun h hc => ?_⟩
  · subst h
    simp only [compileInfoE, if_true, clampMax, OP_INFO]
  · have hl : (!(flags.testBit 1 && flags.testBit 2)) = true := by
      cases h1 : flags.testBit 1 <;> cases h2 : flags.testBit 2 <;> simp_all
    have hie : pfx.isEmpty = false := by simpa using hp
    simp only [compileInfoE, h, if_false, hasIgnore, hasLocale, hl, if_true, hlp, hie, Bool.and_false, Bool.false_eq_true, clampMax, Bool.not_false]
    by_cases hlt : lo < MAXCODE
    · have hm : min lo MAXCODE = lo := Nat.min_eq_left (Nat.le_of_lt hlt)
      simp only [hlt, if_true, hie, Bool.not_false, hm]
      have := patch code ([if skip = none ∧ all = true then 1 ||| 2 else 1] ++ [lo] ++ [min hi MAXCODE] ++ [pfx.length] ++ [skip.getD pfx.length] ++ pfx ++ overlapTable pfx)
        (2 * pfx.length + 6) (by simp [overlap_len]; omega)
      simp only [List.append_assoc] at this ⊢
      rw [this]
      simp
    · have hm : min lo MAXCODE = MAXCODE := Nat.min_eq_right (by omega)
      have hi2 : (pfx.take MAXCODE).isEmpty = false := by
        cases pfx with
        | nil => simp at hp
        | cons x t => rfl
      simp only [hlt, if_false, hi2, Bool.not_false, if_true, hm]
      generalize pfx.take MAXCODE = P
      have := patch code ([if skip = none ∧ all = true then 1 ||| 2 else 1] ++ [MAXCODE] ++ [min hi MAXCODE] ++ [P.length] ++ [skip.getD P.length] ++ P ++ overlapTable P)
        (2 * P.length + 6) (by simp [overlap_len]; omega)
      simp only [List.append_assoc] at this ⊢
      rw [this]
      simp
  · have hl : (!(flags.testBit 1 && flags.testBit 2)) = true := by
      cases h1 : flags.testBit 1 <;> cases h2 : flags.testBit 2 <;> simp_all
    simp only at hp
    subst hp
    have hne : c.isEmpty = false := by simpa using firstSet_ne hs
    simp only [compileInfoE, h, if_false, hasIgnore, hasLocale, hl, if_true, hlp, List.isEmpty_nil, Bool.and_true, charset_eq, hs, Option.getD_some,
      hne, Bool.not_true, Bool.not_false, Bool.false_eq_true, clampMax, List.take_nil, compileCharsetExact_proven.2]
    have key : ∀ L, (code ++ [OP_INFO] ++ [0] ++ [4] ++ [L] ++ [min hi MAXCODE] ++ compileCharset c flags).set (code ++ [OP_INFO]).length
        ((code ++ [OP_INFO] ++ [0] ++ [4] ++ [L] ++ [min hi MAXCODE] ++ compileCharset c flags).length - (code ++ [OP_INFO]).length) =
        code ++ [14, (compileCharset c flags).length + 4, 4, L, min hi MAXCODE] ++ compileCharset c flags := by
      intro L
      have := patch code ([4] ++ [L] ++ [min hi MAXCODE] ++ compileCharset c flags) ((compileCharset c flags).length + 4) (by simp)
      simp only [List.append_assoc] at this ⊢
      rw [this]
      simp
    by_cases hlt : lo < MAXCODE
    · have hm : min lo MAXCODE = lo := Nat.min_eq_left (Nat.le_of_lt hlt)
      simp only [hlt, if_true, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, if_false, compileCharsetExact_proven.2, hm, key]
    · have hm : min lo MAXCODE = MAXCODE := Nat.min_eq_right (by omega)
      simp only [hlt, if_false, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, compileCharsetExact_proven.2, hm, key]
  · have key : ∀ L, (code ++ [OP_INFO] ++ [0] ++ [0] ++ [L] ++ [min hi MAXCODE]).set (code ++ [OP_INFO]).length
        ((code ++ [OP_INFO] ++ [0] ++ [0] ++ [L] ++ [min hi MAXCODE]).length - (code ++ [OP_INFO]).length) =
        code ++ [14, 4, 0, L, min hi MAXCODE] := by
      intro L
      have := patch code ([0] ++ [L] ++ [min hi MAXCODE]) 4 (by simp)
      simp only [List.append_assoc] at this ⊢
      rw [this]
      simp
    have fin : (.ok (), (if lo < MAXCODE then (code ++ [OP_INFO] ++ [0] ++ [0] ++ [lo] ++ [min hi MAXCODE]).set (code ++ [OP_INFO]).length
        ((code ++ [OP_INFO] ++ [0] ++ [0] ++ [lo] ++ [min hi MAXCODE]).length - (code ++ [OP_INFO]).length)
        else (code ++ [OP_INFO] ++ [0] ++ [0] ++ [MAXCODE] ++ [min hi MAXCODE]).set (code ++ [OP_INFO]).length
        ((code ++ [OP_INFO] ++ [0] ++ [0] ++ [MAXCODE] ++ [min hi MAXCODE]).length - (code ++ [OP_INFO]).length))) =
        ((.ok (), code ++ [14, 4, 0, min lo MAXCODE, min hi MAXCODE]) : Py Unit × List Nat) := by
      by_cases hlt : lo < MAXCODE
      · rw [if_pos hlt, key, Nat.min_eq_left (Nat.le_of_lt hlt)]
      · rw [if_neg hlt, key, show min lo MAXCODE = MAXCODE from Nat.min_eq_right (by omega)]
    rw [← fin]
    by_cases hcl : flags.testBit 1 = true ∧ flags.testBit 2 = true
    · simp only [compileInfoE, h, if_false, hasIgnore, hasLocale, hcl.1, hcl.2, Bool.and_self, Bool.not_true, Bool.false_eq_true, List.isEmpty_nil,
        Bool.false_and, clampMax, List.take_nil]
      by_cases hlt : lo < MAXCODE
      · simp only [hlt, if_true, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, if_false]
      · simp only [hlt, if_false, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true]
    · obtain ⟨hp, hs⟩ := hc.resolve_left hcl
      have hl : (!(flags.testBit 1 && flags.testBit 2)) = true := by
        cases h1 : flags.testBit 1 <;> cases h2 : flags.testBit 2 <;> simp_all
      simp only at hp
      subst hp
      simp only [compileInfoE, h, if_false, hasIgnore, hasLocale, hl, if_true, hlp, List.isEmpty_nil, Bool.and_true, charset_eq, hs, Option.getD_none,
        Bool.not_true, Bool.false_eq_true, clampMax, List.take_nil]
      by_cases hlt : lo < MAXCODE
      · simp only [hlt, if_true, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, if_false]
      · simp only [hlt, if_false, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true]

theorem compileInfoExact_proven : CompileInfoExact := by
  refine ⟨infoExact, fun w p flags code hP => ?_⟩
  obtain ⟨lo, hi⟩ := w
  obtain ⟨h1, h2, h3, h4⟩ := infoExact lo hi p flags code
  simp only at h1 h2 h3 h4
  generalize hlp : literalPrefix (treeSize p + 1) p flags [] none = lp at *
  obtain ⟨pfx, skip, all⟩ := lp
  simp only at h2 h3 h4 hP
  have loW : (if lo < MAXCODE then (lo, 0) else (MAXCODE, 0)) = (min lo MAXCODE, 0) := by
    rw [Nat.min_def]
    split <;> split <;> first | rfl | (congr 1; omega)
  by_cases h0 : lo = 0
  · rw [h1 h0]
    simp only [compileInfoW, h0, if_true, clampMax, OP_INFO]
  simp only [compileInfoW, h0, if_false, clampMax, hlp, loW]
  by_cases hcl : flags.testBit 1 = true ∧ flags.testBit 2 = true
  · rw [h4 h0 (.inl hcl)]
    simp [hasIgnore, hasLocale, hcl.1, hcl.2, OP_INFO]
  · have hl : (hasFlag flags FLAG_IGNORECASE && hasFlag flags FLAG_LOCALE) = false := by
      rw [hasIgnore, hasLocale]
      cases h1 : flags.testBit 1 <;> cases h2 : flags.testBit 2 <;> simp_all
    simp only [hl, Bool.false_eq_true, if_false, Bool.false_or]
    by_cases hp : pfx = []
    · subst hp
      unfold firstSet at h3 h4
      cases hq : charsetPrefix flags p with
      | none =>
        rw [hq] at h4
        rw [h4 h0 (.inr ⟨rfl, rfl⟩)]
        simp [OP_INFO]
      | some cs =>
        rw [hq] at h3 h4
        simp only [optimizeExact_proven _ none] at h3 h4 ⊢
        generalize (expected (cs.map ofSetItem) none).1 = c at *
        by_cases hc : c = [] ∨ c = [CItem.neg]
        · rw [h4 h0 (.inr ⟨trivial, by rw [if_pos hc]⟩)]
          rcases hc with rfl | rfl <;> simp [OP_INFO]
        · rw [h3 h0 hcl trivial c (by rw [if_neg hc])]
          have n1 : c ≠ [] := fun e => hc (.inl e)
          have n2 : c ≠ [CItem.neg] := fun e => hc (.inr e)
          simp [n1, n2, OP_INFO]
    · rw [h2 h0 hcl hp]
      have e : (if lo < MAXCODE then pfx else pfx.take MAXCODE) = pfx := by
        split
        · rfl
        · exact List.take_of_length_le hP
      rw [e]
      have hi : pfx.isEmpty = false := by simpa using hp
      cases skip <;> cases all <;> simp [hi, hp, OP_INFO, overlap_len] <;> omega

end PyLean.TextLibs.Re
