import PyLean.TextLibs.ReCompileEmit

/-!
`_compile` writes, after whatever `code` already held, exactly the words of `fragSeq`: every
`code[skip] = _len(code) - skip` lands on its own placeholder with the length of what follows it,
the `BRANCH` tails are patched to the word after the final `FAILURE`, nothing before the start is
touched, and an exception leaves the words written so far with their placeholders still `0`.
-/

namespace PyLean.TextLibs.Re

open PyLean

theorem set_mid (A B : List Nat) (a v i : Nat) (h : i = A.length) : (A ++ a :: B).set i v = A ++ v :: B := by
  subst h
  induction A with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem set_mid2 (A B : List Nat) (b a v i : Nat) (h : i = A.length + 1) :
    (A ++ b :: a :: B).set i v = A ++ b :: v :: B := by
  rw [show A ++ b :: a :: B = (A ++ [b]) ++ a :: B by simp, set_mid _ _ _ _ _ (by simp [h])]
  simp

theorem foldl_lits (l : List Nat) : ∀ code : List Nat,
    l.foldl (fun code k => code ++ [OP_LITERAL] ++ [k]) code = code ++ l.flatMap (fun k => [OP_LITERAL, k]) := by
  induction l with
  | nil => intro code; simp
  | cons x xs ih => intro code; rw [List.foldl_cons, ih]; simp

theorem emitLiteral_eq (flags : Nat) (isNot : Bool) (av : Nat) (code : List Nat) :
    emitLiteral flags isNot av code = code ++ compLiteral flags isNot av := by
  unfold emitLiteral compLiteral
  by_cases h1 : hasFlag flags FLAG_IGNORECASE = true
  · by_cases h2 : hasFlag flags FLAG_LOCALE = true
    · simp [h1, h2]
    · simp only [h1, h2, Bool.not_true, Bool.false_eq_true, if_false]
      cases hc : caseFor flags with
      | none => simp
      | some cf =>
        simp only
        by_cases h3 : cf.iscased av = true
        · simp only [h3, Bool.not_true, Bool.false_eq_true, if_false]
          by_cases h4 : cf.fixes.isEmpty = true
          · simp [h4]
          · simp only [h4, Bool.false_eq_true, if_false]
            cases hl : cf.fixes.lookup (cf.tolower av) with
            | none => simp
            | some extra =>
              simp only [foldl_lits]
              cases isNot <;>
                simp only [Bool.false_eq_true, if_false, if_true, List.append_assoc, List.cons_append,
                  List.nil_append, List.singleton_append] <;>
                rw [set_mid2 _ _ _ _ _ _ (by simp)] <;> simp <;> omega
        · simp [h3]
  · simp [h1]

theorem emitIn_eq (flags : Nat) (av : List SetItem) (code : List Nat) :
    emitIn flags av code = code ++ compIn flags av := by
  unfold emitIn compIn noFixes
  rcases h : optimizeCharset (av.map ofSetItem) (caseFor flags) with ⟨charset, hc⟩
  simp only [h]
  by_cases h1 : charset.isEmpty = true
  · simp [h1]
  · by_cases h2 : (charset == [CItem.neg]) = true
    · simp [h1, h2]
    · simp only [h1, h2, Bool.false_eq_true, if_false, List.append_assoc, List.cons_append,
        List.nil_append]
      rw [set_mid2 _ _ _ _ _ _ (by simp)]
      cases caseFor flags <;> simp <;> omega

/-- The `BRANCH` alternatives as `cmpAlts` leaves them: offsets to the next alternative written,
`JUMP` offsets still `0`. -/
def preAlts : List (List Nat) → List Nat
  | [] => []
  | c :: cs => [c.length + 3] ++ c ++ [OP_JUMP, 0] ++ preAlts cs

/-- Where those `JUMP` offsets are, the list starting at `n`. -/
def tailPos (n : Nat) : List (List Nat) → List Nat
  | [] => []
  | c :: cs => (n + c.length + 2) :: tailPos (n + c.length + 3) cs

theorem altWords_length (cs : List (List Nat)) : (altWords cs).length = (preAlts cs).length + 1 := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [altWords, preAlts, ih]; omega

/-- The `for tail in tail: code[tail] = _len(code) - tail` loop, :186-187. -/
theorem patch_alts (cs : List (List Nat)) : ∀ X : List Nat,
    (tailPos X.length cs).foldl (fun code t => code.set t (code.length - t)) (X ++ preAlts cs ++ [OP_FAILURE]) =
      X ++ altWords cs := by
  induction cs with
  | nil => intro X; simp [tailPos, preAlts, altWords]
  | cons c cs ih =>
    intro X
    simp only [tailPos, List.foldl_cons]
    have e : X ++ preAlts (c :: cs) ++ [OP_FAILURE] =
        (X ++ [c.length + 3] ++ c ++ [OP_JUMP]) ++ 0 :: (preAlts cs ++ [OP_FAILURE]) := by
      simp [preAlts]
    rw [e, set_mid _ _ _ _ _ (by simp; omega)]
    have e2 : (X ++ [c.length + 3] ++ c ++ [OP_JUMP]) ++
        (((X ++ [c.length + 3] ++ c ++ [OP_JUMP]) ++ 0 :: (preAlts cs ++ [OP_FAILURE])).length -
          (X.length + c.length + 2)) :: (preAlts cs ++ [OP_FAILURE]) =
        (X ++ [c.length + 3] ++ c ++ [OP_JUMP, (altWords cs).length + 1]) ++ preAlts cs ++ [OP_FAILURE] := by
      simp [altWords_length]; omega
    rw [e2, show X.length + c.length + 3 = (X ++ [c.length + 3] ++ c ++ [OP_JUMP, (altWords cs).length + 1]).length by
      simp; omega, ih]
    simp [altWords]

/-- The `GROUPREF_EXISTS` with an else branch, :206-215: `code[skipyes]` is written after the
`JUMP` and its placeholder, before the else branch is compiled; `code[skipno]` after it. -/
theorem gex_else (code y c : List Nat) (a : Nat) :
    let code0 := code ++ [OP_GROUPREF_EXISTS] ++ [a]
    let code3 := code0 ++ [0] ++ y ++ [OP_JUMP] ++ [0]
    let code4 := code3.set code0.length (code3.length - code0.length + 1)
    (code4 ++ c).set (code0 ++ [0] ++ y ++ [OP_JUMP]).length
        ((code4 ++ c).length - (code0 ++ [0] ++ y ++ [OP_JUMP]).length) =
      code ++ ([OP_GROUPREF_EXISTS, a, y.length + 4] ++ y ++ [OP_JUMP, c.length + 1] ++ c) := by
  intro code0 code3 code4
  have h3 : code3 = code0 ++ 0 :: (y ++ [OP_JUMP, 0]) := by simp [code3]
  have h4 : code4 = (code0 ++ (y.length + 4) :: y ++ [OP_JUMP]) ++ 0 :: [] := by
    simp only [code4]
    rw [h3, set_mid _ _ _ _ _ rfl]
    simp <;> omega
  rw [h4, List.append_assoc, List.cons_append, List.nil_append,
    set_mid _ _ _ _ _ (by simp [code0])]
  simp [code0] <;> omega

/-- `cmpAlts` against `fragAlts`. -/
def altsR (code tail : List Nat) : CR (List (List Nat)) → CR (List Nat × List Nat)
  | .ok cs => .ok (code ++ preAlts cs, tail ++ tailPos code.length cs)
  | .error ef => .error (ef.1, code ++ ef.2)

theorem thenR_app {β : Type} (code : List Nat) (r : CR (List Nat)) (k : List Nat → CR β) :
    thenR (appendR code r) k = match r with
      | .ok c => k (code ++ c)
      | .error ef => .error (ef.1, code ++ ef.2) := by
  cases r <;> rfl

mutual
  theorem seq_law (W : List CNode → Py (Nat × Nat)) : ∀ (flags : Nat) (p : List CNode) (code : List Nat),
      cmpSeq W flags p code = appendR code (fragSeq W flags p)
    | flags, [], code => by simp [cmpSeq, fragSeq, appendR]
    | flags, n :: ns, code => by
      rw [cmpSeq, fragSeq, node_law W flags n code, thenR_app]
      cases fragNode W flags n with
      | error ef => rfl
      | ok a =>
        simp only [fragThen]
        rw [seq_law W flags ns (code ++ a)]
        cases fragSeq W flags ns with
        | ok b => simp [appendR]
        | error ef => simp [appendR]

  theorem node_law (W : List CNode → Py (Nat × Nat)) : ∀ (flags : Nat) (n : CNode) (code : List Nat),
      cmpNode W flags n code = appendR code (fragNode W flags n)
    | flags, .lit isNot av, code => by simp [cmpNode, fragNode, appendR, emitLiteral_eq]
    | flags, .in_ av, code => by simp [cmpNode, fragNode, appendR, emitIn_eq]
    | flags, .any, code => by simp [cmpNode, fragNode, appendR]
    | flags, .repeat_ k mn mx p, code => by
      rw [cmpNode, fragNode]
      by_cases hs : simpleC p = true
      · simp only [hs, if_true]
        rw [seq_law W flags p, thenR_app]
        cases fragSeq W flags p with
        | ok c =>
          simp only [fragThen, appendR, List.append_assoc, List.cons_append, List.nil_append,
            List.singleton_append]
          rw [set_mid2 _ _ _ _ _ _ (by simp)]
          simp <;> omega
        | error ef => simp [fragThen, appendR]
      · simp only [hs, Bool.false_eq_true, if_false]
        rw [seq_law W flags p, thenR_app]
        cases fragSeq W flags p with
        | ok c =>
          simp only [fragThen, appendR, List.append_assoc, List.cons_append, List.nil_append,
            List.singleton_append]
          rw [set_mid2 _ _ _ _ _ _ (by simp)]
          simp <;> omega
        | error ef => simp [fragThen, appendR]
    | flags, .subpattern group add del p, code => by
      rw [cmpNode, fragNode]
      try simp only
      rw [seq_law W (combineFlags flags add del) p, thenR_app]
      cases fragSeq W (combineFlags flags add del) p with
      | ok c =>
        by_cases hg : group.any (· != 0) = true <;> simp [hg, fragThen, appendR, thenR]
      | error ef =>
        by_cases hg : group.any (· != 0) = true <;> simp [hg, fragThen, appendR, thenR]
    | flags, .atomic p, code => by
      rw [cmpNode, fragNode]
      try simp only
      rw [seq_law W flags p, thenR_app]
      cases fragSeq W flags p with
      | ok c =>
        simp only [fragThen, appendR, List.append_assoc, List.cons_append, List.nil_append,
          List.singleton_append]
        rw [set_mid2 _ _ _ _ _ _ (by simp)]
        simp <;> omega
      | error ef => simp [fragThen, appendR]
    | flags, .success, code => by simp [cmpNode, fragNode, appendR]
    | flags, .failure, code => by simp [cmpNode, fragNode, appendR]
    | flags, .assertion isNot d p, code => by
      rw [cmpNode, fragNode]
      try simp only
      generalize hop : (if isNot = true then OP_ASSERT_NOT else OP_ASSERT) = op
      have body : ∀ back : Nat,
          thenR (cmpSeq W flags p (code ++ [op] ++ [0] ++ [back]))
            (fun code' => .ok ((code' ++ [OP_SUCCESS]).set (code ++ [op]).length
              ((code' ++ [OP_SUCCESS]).length - (code ++ [op]).length))) =
          appendR code (fragThen (fragSeq W flags p) [op, 0, back]
            fun c => .ok ([op, c.length + 3, back] ++ c ++ [OP_SUCCESS])) := by
        intro back
        rw [seq_law W flags p, thenR_app]
        cases fragSeq W flags p with
        | ok c =>
          simp only [fragThen, appendR, List.append_assoc, List.cons_append, List.nil_append,
            List.singleton_append]
          rw [set_mid2 _ _ _ _ _ _ (by simp)]
          simp <;> omega
        | error ef => simp [fragThen, appendR]
      by_cases hd : d ≥ 0
      · simp only [hd, if_true]
        exact body 0
      · simp only [hd, if_false]
        cases W p with
        | error e => simp [withWidth, appendR]
        | ok w =>
          obtain ⟨lo, hi⟩ := w
          simp only [withWidth]
          by_cases h1 : lo > MAXCODE
          · simp [h1, appendR]
          · by_cases h2 : lo ≠ hi
            · simp [h1, h2, appendR]
            · simp only [h1, h2, if_false]
              exact body lo
    | flags, .at_ a, code => by simp [cmpNode, fragNode, appendR]
    | flags, .branch alts, code => by
      rw [cmpNode, fragNode]
      try simp only
      rw [alts_law W flags alts (code ++ [OP_BRANCH]) []]
      cases fragAlts W flags alts with
      | ok cs =>
        simp only [altsR, thenR, fragThen, List.nil_append]
        rw [patch_alts]
        simp [appendR]
      | error ef => simp [altsR, thenR, fragThen, appendR]
    | flags, .category c, code => by
      rw [cmpNode, fragNode]
      try simp only
      split
      · cases chLocale c <;> simp [chLookup, chFrag, appendR]
      · split
        · cases chUnicode c <;> simp [chLookup, chFrag, appendR]
        · simp [appendR]
    | flags, .groupref g, code => by simp [cmpNode, fragNode, appendR]
    | flags, .grouprefExists g yes no, code => by
      rw [cmpNode, fragNode]
      try simp only
      rw [seq_law W flags yes, thenR_app]
      cases fragSeq W flags yes with
      | error ef => simp [fragThen, appendR]
      | ok y =>
        simp only [fragThen]
        by_cases hl : (no.getD []).isEmpty = true
        · simp only [hl, if_true, appendR, List.append_assoc, List.cons_append, List.nil_append,
            List.singleton_append]
          rw [show code ++ OP_GROUPREF_EXISTS :: (g - 1) :: 0 :: y =
            (code ++ [OP_GROUPREF_EXISTS]) ++ (g - 1) :: 0 :: y by simp, set_mid2 _ _ _ _ _ _ (by simp)]
          simp <;> omega
        · simp only [hl, Bool.false_eq_true, if_false]
          rw [optseq_law W flags no, thenR_app]
          cases fragSeqOpt W flags no with
          | ok c => exact congrArg Except.ok (gex_else code y c (g - 1))
          | error ef =>
            simp only [appendR, List.append_assoc, List.cons_append, List.nil_append,
              List.singleton_append]
            rw [show code ++ OP_GROUPREF_EXISTS :: (g - 1) :: 0 :: (y ++ [OP_JUMP, 0]) =
              (code ++ [OP_GROUPREF_EXISTS]) ++ (g - 1) :: 0 :: (y ++ [OP_JUMP, 0]) by simp,
              set_mid2 _ _ _ _ _ _ (by simp)]
            simp <;> omega
    | flags, .other name, code => by simp [cmpNode, fragNode, appendR]

  theorem optseq_law (W : List CNode → Py (Nat × Nat)) : ∀ (flags : Nat) (no : Option (List CNode))
      (code : List Nat), cmpSeqOpt W flags no code = appendR code (fragSeqOpt W flags no)
    | flags, some l, code => by rw [cmpSeqOpt, fragSeqOpt, seq_law W flags l]
    | flags, none, code => by simp [cmpSeqOpt, fragSeqOpt, appendR]

  theorem alts_law (W : List CNode → Py (Nat × Nat)) : ∀ (flags : Nat) (as : List (List CNode))
      (code tail : List Nat), cmpAlts W flags as code tail = altsR code tail (fragAlts W flags as)
    | flags, [], code, tail => by simp [cmpAlts, fragAlts, altsR, preAlts, tailPos]
    | flags, a :: as, code, tail => by
      rw [cmpAlts, fragAlts]
      try simp only
      rw [seq_law W flags a, thenR_app]
      cases fragSeq W flags a with
      | error ef => simp [fragThen, altsR]
      | ok c =>
        simp only [fragThen]
        rw [show code ++ [0] ++ c ++ [OP_JUMP] ++ [0] = code ++ 0 :: (c ++ [OP_JUMP, 0]) by simp,
          set_mid _ _ _ _ _ rfl]
        rw [alts_law W flags as]
        cases fragAlts W flags as with
        | ok cs =>
          have e1 : (code ++ 0 :: (c ++ [OP_JUMP, 0])).length - code.length = c.length + 3 := by
            simp <;> omega
          have e2 : (code ++ (c.length + 3) :: (c ++ [OP_JUMP, 0])).length = code.length + c.length + 3 := by
            simp <;> omega
          have e3 : (code ++ [0] ++ c ++ [OP_JUMP]).length = code.length + c.length + 2 := by
            simp <;> omega
          simp only [e1, e2, e3, altsR, fragThen, preAlts, tailPos]
          simp
        | error ef =>
          simp [altsR, fragThen] <;> omega
end

/-- `_compile(code, pattern, flags)`, `Lib/re/_compiler.py:39-219`: for every tree, flags, starting
`code` and `getwidth` callback, the list `_compile` leaves is `code` followed by the words of
`fragSeq`, and an exception leaves `code` followed by the words written before it, placeholders
still `0`. `fragSeq` gives each opcode's words with every skip as the length of what it skips
(`REPEAT_ONE` n+4, `REPEAT` n+3, `ASSERT` n+3, `ATOMIC_GROUP` n+2, `GROUPREF_EXISTS` n+2 or n+4,
each `BRANCH` alternative n+3 and its `JUMP` to the word after the final `FAILURE`), so the result
never depends on what `code` held: `_code` (:590-603) and `_compile_info` may write first.
`compile_witness` pins five runs on 3.15.2, including the partial `code` of three exceptions. -/
def CompileLaw : Prop :=
  ∀ (W : List CNode → Py (Nat × Nat)) (flags : Nat) (p : List CNode) (code : List Nat),
    cmpSeq W flags p code = appendR code (fragSeq W flags p)

theorem compileLaw_proven : CompileLaw := fun W flags p code => seq_law W flags p code

/-- `code` as `_compile` left it, and the exception's class and message. -/
def crView : CR (List Nat) → List Nat × Option (String × String)
  | .ok code => (code, none)
  | .error ef => (ef.2, some (ef.1.className, ef.1.message))

/-- Runs of `_compiler._compile` on 3.15.2 (hand-built trees, `getwidth` as the parser computes it):
`[7]` then `ab*`; a repeat, a branch and a conditional; `(?<=a|bc)`, which raises
after `ASSERT, 0`; a `CATEGORY_UNI_DIGIT` under LOCALE (`KeyError` after `CATEGORY`); `SUCCESS`
then `RANGE` (unsupported); a 65537-wide negative lookbehind. -/
theorem compile_witness :
    crView (cmpSeq (fun _ => .ok (1, 1)) 0 [.lit false 97, .repeat_ .max 0 MAXREPEAT [.lit false 98]] [7]) =
      ([7, 16, 97, 24, 6, 0, 4294967295, 16, 98, 1], none) ∧
    crView (cmpSeq (fun _ => .ok (1, 1)) 0 [.lit false 97, .repeat_ .max 0 5 [.lit false 98, .any],
      .branch [[.lit false 1], [.lit false 2, .lit false 3]],
      .grouprefExists 1 [.lit false 4] (some [.lit false 5])] []) =
      ([16, 97, 23, 6, 0, 5, 16, 98, 2, 18, 7, 5, 16, 1, 15, 9, 7, 16, 2, 16, 3, 15, 2, 0, 12, 0, 6,
        16, 4, 15, 3, 16, 5], none) ∧
    crView (cmpSeq (fun _ => .ok (1, 2)) 0 [.assertion false (-1) [.branch [[.lit false 97], [.lit false 98, .lit false 99]]]] []) =
      ([4, 0], some ("PatternError", "look-behind requires fixed-width pattern")) ∧
    crView (cmpSeq (fun _ => .ok (1, 1)) 4 [.lit false 97, .category 10] [9]) =
      ([9, 16, 97, 8], some ("KeyError", "CATEGORY_UNI_DIGIT")) ∧
    crView (cmpSeq (fun _ => .ok (1, 1)) 0 [.success, .other "RANGE"] []) =
      ([1], some ("PatternError", "internal: unsupported operand type RANGE")) ∧
    crView (cmpSeq (fun _ => .ok (65537, 65537)) 0
      [.assertion true (-1) [.lit false 97, .repeat_ .max 65536 65536 [.lit false 98]]] []) =
      ([5, 12, 65537, 16, 97, 24, 6, 65536, 65536, 16, 98, 1, 1], none) := by
  decide +kernel

end PyLean.TextLibs.Re
