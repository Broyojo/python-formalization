import PyLean.TextLibs.ReCompile

/-!
Exact results of the two prefix searches of `Lib/re/_compiler.py` that `_compile_info` (:525-585)
calls, for every parse tree and every flags value.

* `_get_charset_prefix(pattern, flags)`, :481-523, modelled by `charsetPrefix`: the result is
  `None` or exactly the charset `cpSpec` gives (`CharsetPrefixLaw`).
* `_get_literal_prefix(pattern, flags)`, :450-479, modelled by `literalPrefix` (the loop, with the
  `prefix`/`prefix_skip` accumulators of :452-454): the triple `(prefix, prefix_skip, got_all)` is
  exactly `lpSeq flags pattern` (`LiteralPrefixLaw`).

Both specifications are written without the mirrors' accumulators and with `_get_iscased`
(:442-448) spelled out as `casedAt`, so a wrong `getIscased` breaks the laws too.
-/

namespace PyLean.TextLibs.Re

open PyLean

/-- `iscased and iscased(c)` under `flags`, with `_get_iscased` (:442-448) written out: `None`
(so false) without IGNORECASE, else `_sre.unicode_iscased` under UNICODE and `_sre.ascii_iscased`
otherwise. LOCALE is not looked at, as in the source. -/
def casedAt (flags c : Nat) : Bool :=
  hasFlag flags FLAG_IGNORECASE &&
    (if hasFlag flags FLAG_UNICODE then unicodeIscased c else asciiIscased c)

/-! ### `_get_charset_prefix` -/

mutual
  /-- Where the `while True` of :482-491 stops: `none` when it returns `None` (empty data, :483-484,
  or a leading group whose combined flags have IGNORECASE and LOCALE, :490-491), else the flags it
  ends with and the first `(op, av)` that is not a `SUBPATTERN`. -/
  def leadOf (flags : Nat) : List Node → Option (Nat × Node)
    | [] => none
    | n :: _ => leadNode flags n

  def leadNode (flags : Nat) : Node → Option (Nat × Node)
    | .subpattern _ a d q =>
      let f := combineFlags flags a d
      if hasFlag f FLAG_IGNORECASE && hasFlag f FLAG_LOCALE then none else leadOf f q
    | n => some (flags, n)
end

/-- One item of an `IN` set that makes :512-521 return `None` under IGNORECASE: a cased literal, or
a range ending past U+FFFF, or a range with a cased code point in `range(lo, hi + 1)`. -/
def itemBad (flags : Nat) : SetItem → Bool
  | .literal c => casedAt flags c
  | .range lo hi => decide (hi > 0xffff) || (List.range' lo (hi + 1 - lo)).any (casedAt flags)
  | _ => false

/-- The first item of one `BRANCH` alternative, if it is an uncased `LITERAL` (:502-508). -/
def altHead (flags : Nat) : List Node → Option SetItem
  | .literal av :: _ => if casedAt flags av then none else some (.literal av)
  | _ => none

/-- What :493-523 return for the head `n` under `flags`. -/
def headSpec (flags : Nat) : Node → Option (List SetItem)
  | .literal av => if casedAt flags av then none else some [.literal av]
  | .branch alts => alts.mapM (altHead flags)
  | .in_ s => if hasFlag flags FLAG_IGNORECASE && s.any (itemBad flags) then none else some s
  | _ => none

/-- The result of `_get_charset_prefix(pattern, flags)`. -/
def cpSpec (flags : Nat) (p : List Node) : Option (List SetItem) :=
  match leadOf flags p with
  | none => none
  | some (f, n) => headSpec f n

/-- `_get_charset_prefix(pattern, flags)`, `Lib/re/_compiler.py:481-523`: for every parse tree `p`
and every `flags`, the model returns exactly `cpSpec flags p`:

* `None` for empty data (:483-484); a leading `SUBPATTERN` is entered with
  `_combine_flags(flags, add, del)` (:488-489), and `None` if those flags have IGNORECASE and LOCALE
  (:490-491), whatever its group number;
* at the first other head, with `iscased` from the flags reached (:493): `LITERAL av` gives `None`
  if `av` is cased, else exactly `[(LITERAL, av)]` (:494-497); `BRANCH` gives exactly the list of
  every alternative's first `LITERAL`, in order, or `None` if some alternative is empty, does not
  start with a `LITERAL`, or starts with a cased one (:498-509); `IN` gives the set itself, unless
  under IGNORECASE an item is a cased literal, a range ending past 0xffff, or a range holding a
  cased code point, which give `None` (:510-522); every other head gives `None` (:523).

No hypotheses: every tree and every flags value. -/
def CharsetPrefixLaw : Prop :=
  ∀ (flags : Nat) (p : List Node), charsetPrefix flags p = cpSpec flags p

/-- `getIscased` as `casedAt`. -/
theorem getIscased_cases (flags : Nat) :
    (getIscased flags = none ∧ hasFlag flags FLAG_IGNORECASE = false ∧ ∀ c, casedAt flags c = false) ∨
    (∃ f, getIscased flags = some f ∧ hasFlag flags FLAG_IGNORECASE = true ∧ ∀ c, f c = casedAt flags c) := by
  unfold getIscased casedAt
  cases hi : hasFlag flags FLAG_IGNORECASE <;> cases hu : hasFlag flags FLAG_UNICODE <;> simp

theorem anyRange_range' (p : Nat → Bool) : ∀ (n i : Nat), anyRange p n i = (List.range' i n).any p := by
  intro n
  induction n with
  | zero => intro i; rfl
  | succ n ih => intro i; simp [anyRange, List.range'_succ, ih]

theorem inCased_eq (f : Nat → Bool) (flags : Nat) (hf : ∀ c, f c = casedAt flags c) (s : List SetItem) :
    inCased f s = s.any (itemBad flags) := by
  unfold inCased
  congr 1
  funext it
  cases it with
  | literal c => simp [itemBad, hf]
  | range lo hi =>
    simp only [itemBad, rangeCased, anyRange_range']
    congr 1
    congr 1
    funext c; exact hf c
  | category _ => rfl
  | negate => rfl

theorem branchPrefix_eq (flags : Nat) (cased : Nat → Bool) (hc : ∀ c, cased c = casedAt flags c) :
    ∀ (alts : List (List Node)) (acc : List SetItem),
    branchPrefix cased alts acc = (alts.mapM (altHead flags)).map (acc ++ ·) := by
  intro alts
  induction alts with
  | nil => intro acc; simp [branchPrefix]
  | cons a as ih =>
    intro acc
    match a with
    | [] => simp [branchPrefix, altHead]
    | .literal av :: rest =>
      simp only [branchPrefix, hc]
      by_cases h : casedAt flags av = true
      · simp [h, altHead]
      · simp only [h, ih, List.mapM_cons, altHead, Bool.false_eq_true, ↓reduceIte]
        cases List.mapM (altHead flags) as <;> simp
    | .notLiteral _ :: _ => simp [branchPrefix, altHead]
    | .any :: _ => simp [branchPrefix, altHead]
    | .in_ _ :: _ => simp [branchPrefix, altHead]
    | .at_ _ :: _ => simp [branchPrefix, altHead]
    | .groupref _ :: _ => simp [branchPrefix, altHead]
    | .grouprefExists _ _ _ :: _ => simp [branchPrefix, altHead]
    | .branch _ :: _ => simp [branchPrefix, altHead]
    | .subpattern _ _ _ _ :: _ => simp [branchPrefix, altHead]
    | .repeat_ _ _ _ _ :: _ => simp [branchPrefix, altHead]
    | .atomic _ :: _ => simp [branchPrefix, altHead]
    | .assert_ _ _ :: _ => simp [branchPrefix, altHead]
    | .assertNot _ _ :: _ => simp [branchPrefix, altHead]
    | .failure :: _ => simp [branchPrefix, altHead]

mutual
  theorem cpLaw_list : ∀ (flags : Nat) (p : List Node), charsetPrefix flags p = cpSpec flags p
    | flags, [] => by simp [charsetPrefix, cpSpec, leadOf]
    | flags, n :: _ => by
      have h := cpLaw_node flags n
      simp only [charsetPrefix, cpSpec, leadOf] at h ⊢
      exact h

  theorem cpLaw_node : ∀ (flags : Nat) (n : Node), charsetPrefixNode flags n =
      (match leadNode flags n with
        | none => none
        | some (f, m) => headSpec f m)
    | flags, .subpattern g a d q => by
      simp only [charsetPrefixNode, leadNode]
      split
      · rfl
      · rw [cpLaw_list]; rfl
    | flags, .literal av => by
      simp only [charsetPrefixNode, leadNode, headSpec]
      rcases getIscased_cases flags with ⟨h, _, h2⟩ | ⟨f, h, _, h2⟩
      · rw [h]; simp [h2]
      · rw [h]; simp [h2]
    | flags, .branch alts => by
      simp only [charsetPrefixNode, leadNode, headSpec]
      rw [branchPrefix_eq flags _ (fun c => by
        rcases getIscased_cases flags with ⟨h, _, h2⟩ | ⟨f, h, _, h2⟩
        · rw [h]; simp [h2]
        · rw [h]; simp [h2])]
      cases alts.mapM (altHead flags) <;> rfl
    | flags, .in_ s => by
      simp only [charsetPrefixNode, leadNode, headSpec]
      rcases getIscased_cases flags with ⟨h, hI, _⟩ | ⟨f, h, hI, h2⟩
      · rw [h]; simp [hI]
      · rw [h]
        simp only [inCased_eq f flags h2, hI, Bool.true_and]
    | flags, .notLiteral _ => rfl
    | flags, .any => rfl
    | flags, .at_ _ => rfl
    | flags, .groupref _ => rfl
    | flags, .grouprefExists _ _ _ => rfl
    | flags, .repeat_ _ _ _ _ => rfl
    | flags, .atomic _ => rfl
    | flags, .assert_ _ _ => rfl
    | flags, .assertNot _ _ => rfl
    | flags, .failure => rfl
end

theorem charsetPrefixLaw_proven : CharsetPrefixLaw := cpLaw_list

/-- Runs of `_compiler._get_charset_prefix(p, p.state.flags | flags)` on 3.15.2, `p` the
`_parser.parse` tree of the pattern (transcribed): `'ab'` -> `[(LITERAL, 97)]`; `'(?i)ab'` (34) ->
`None`; `'(?a)(?i)1b'` (258) -> `[(LITERAL, 49)]`; `'ab|cd|ef'` (32) -> `[(LITERAL, 97),
(LITERAL, 99), (LITERAL, 101)]`; `'(?a)(?i)1x|2y'` (258) -> `[(LITERAL, 49), (LITERAL, 50)]`;
`'(?ai)1x|by'` -> `None`; `'a|'` -> `None`; `'(?ai)[1-3\d]'` -> the set; `'(?ai)[0-9a]'` -> `None`;
`'(?i)[\U00010000-\U00010002]'` (34) -> `None`; `'(?:(?a:\w))'` -> `[(CATEGORY, CATEGORY_WORD)]`;
`b'(?iL:1)'` (0) -> `None`; `'(?i:(1a))'` -> `[(LITERAL, 49)]`; `'x*'` -> `None`; `''` -> `None`. -/
theorem charsetPrefix_witness :
    charsetPrefix 32 [.literal 97, .literal 98] = some [.literal 97] ∧
    charsetPrefix 34 [.literal 97, .literal 98] = none ∧
    charsetPrefix 258 [.literal 49, .literal 98] = some [.literal 49] ∧
    charsetPrefix 32 [.branch [[.literal 97, .literal 98], [.literal 99, .literal 100],
      [.literal 101, .literal 102]]] = some [.literal 97, .literal 99, .literal 101] ∧
    charsetPrefix 258 [.branch [[.literal 49, .literal 120], [.literal 50, .literal 121]]] =
      some [.literal 49, .literal 50] ∧
    charsetPrefix 258 [.branch [[.literal 49, .literal 120], [.literal 98, .literal 121]]] = none ∧
    charsetPrefix 32 [.branch [[.literal 97], []]] = none ∧
    charsetPrefix 258 [.in_ [.range 49 51, .category .digit]] = some [.range 49 51, .category .digit] ∧
    charsetPrefix 258 [.in_ [.range 48 57, .literal 97]] = none ∧
    charsetPrefix 34 [.in_ [.range 65536 65538]] = none ∧
    charsetPrefix 32 [.subpattern none 256 0 [.in_ [.category .word]]] = some [.category .word] ∧
    charsetPrefix 0 [.subpattern none 6 0 [.literal 49]] = none ∧
    charsetPrefix 32 [.subpattern none 2 0 [.subpattern (some 1) 0 0 [.literal 49, .literal 97]]] =
      some [.literal 49] ∧
    charsetPrefix 32 [.repeat_ .max 0 4294967295 [.literal 120]] = none ∧
    charsetPrefix 32 [] = none := by
  decide +kernel

/-! ### `_get_literal_prefix` -/

/-- A `(prefix, prefix_skip, got_all)` triple. -/
abbrev LPRes := List Nat × Option Nat × Bool

mutual
  /-- `_get_literal_prefix(pattern, flags)` without accumulators: the prefix found in `p`, the
  `prefix_skip` counted from the start of `p`, and whether the loop ran to the end. -/
  def lpSeq (flags : Nat) : List Node → LPRes
    | [] => ([], none, true)                                                   -- :477-478
    | n :: ns => lpNode flags n (lpSeq flags ns)

  /-- One `(op, av)` of :456-476, given the result `r` of the items after it. -/
  def lpNode (flags : Nat) : Node → LPRes → LPRes
    | .literal av, (P, s, g) =>                                                -- :457-460
      if casedAt flags av then ([], none, false) else (av :: P, s.map (· + 1), g)
    | .subpattern grp a d q, (P, s, g) =>                                      -- :461-474
      let f := combineFlags flags a d
      if hasFlag f FLAG_IGNORECASE && hasFlag f FLAG_LOCALE then ([], none, false)
      else
        let r1 := lpSeq f q
        let here : Option Nat := if grp.isSome then some 0 else r1.2.1
        if r1.2.2 then (r1.1 ++ P, here.or (s.map (· + r1.1.length)), g)
        else (r1.1, here, false)
    | _, _ => ([], none, false)                                                -- :475-476
end

/-- `_get_literal_prefix(pattern, flags)`, `Lib/re/_compiler.py:450-479`: for every parse tree `p`
and every `flags`, the model run as `_compile_info` runs it (fuel `treeSize p + 1`, or any more)
from the initial `prefix = []`, `prefix_skip = None` (:452-454) returns exactly `lpSeq flags p`:

* a `LITERAL av` is appended (:460), unless `av` is cased under `flags` (`_get_iscased`, :455),
  which stops the loop with `got_all` false (:458-459, :479);
* a `SUBPATTERN` with combined flags having IGNORECASE and LOCALE stops the loop (:463-465);
  otherwise its own prefix (under the combined flags, :466) is appended (:472), the first group met
  with no `prefix_skip` yet sets it: to the prefix length before it if the group is capturing
  (:468-469), else to that length plus the inner `prefix_skip` if there is one (:470-471), and an
  inner `got_all` false stops the loop (:473-474);
* every other opcode stops the loop (:475-476); running off the end gives `got_all` true
  (:477-478).

No hypotheses on the tree or the flags; the fuel bound is the model's, and `compileInfoW` passes
exactly `treeSize p + 1`. -/
def LiteralPrefixLaw : Prop :=
  ∀ (p : List Node) (flags fuel : Nat), treeSize p + 1 ≤ fuel →
    literalPrefix fuel p flags [] none = lpSeq flags p

/-- The loop from any `prefix`/`prefix_skip` state. -/
theorem lp_gen : ∀ (fuel : Nat) (p : List Node) (flags : Nat) (pfx : List Nat) (skip : Option Nat),
    treeSize p + 1 ≤ fuel →
    literalPrefix fuel p flags pfx skip =
      (pfx ++ (lpSeq flags p).1, skip.or ((lpSeq flags p).2.1.map (pfx.length + ·)), (lpSeq flags p).2.2) := by
  intro fuel
  induction fuel with
  | zero => intro p _ _ _ h; omega
  | succ fuel ih =>
    intro p flags pfx skip hf
    match p with
    | [] => cases skip <;> simp [literalPrefix, lpSeq]
    | n :: ns =>
      have hns : treeSize ns + 1 ≤ fuel := by
        have : 1 ≤ nodeSize n := by cases n <;> simp [nodeSize]
        simp only [treeSize] at hf; omega
      have IHns := ih ns flags
      cases n with
      | literal av =>
        simp only [literalPrefix, lpSeq, lpNode]
        rcases getIscased_cases flags with ⟨h, _, h2⟩ | ⟨f, h, _, h2⟩
        · rw [h]
          simp only [h2, Bool.false_eq_true, ↓reduceIte]
          rw [IHns _ _ hns]
          generalize lpSeq flags ns = r
          obtain ⟨P, S, G⟩ := r
          cases skip <;> cases S <;> simp <;> omega
        · rw [h]
          simp only [h2]
          by_cases hc : casedAt flags av = true
          · simp [hc]
          · simp only [hc, Bool.false_eq_true, ↓reduceIte]
            rw [IHns _ _ hns]
            generalize lpSeq flags ns = r
            obtain ⟨P, S, G⟩ := r
            cases skip <;> cases S <;> simp <;> omega
      | subpattern grp a d q =>
        have hq : treeSize q + 1 ≤ fuel := by simp only [treeSize, nodeSize] at hf; omega
        simp only [literalPrefix, lpSeq, lpNode]
        by_cases hil : (hasFlag (combineFlags flags a d) FLAG_IGNORECASE &&
            hasFlag (combineFlags flags a d) FLAG_LOCALE) = true
        · simp [hil]
        · simp only [hil, Bool.false_eq_true, ↓reduceIte]
          rw [ih q _ [] none hq]
          generalize lpSeq (combineFlags flags a d) q = r1
          obtain ⟨P1, S1, G1⟩ := r1
          cases G1
          · cases skip <;> cases grp <;> cases S1 <;> simp
          · simp only [↓reduceIte]
            rw [IHns _ _ hns]
            generalize lpSeq flags ns = r
            obtain ⟨P, S, G⟩ := r
            cases skip <;> cases grp <;> cases S1 <;> cases S <;> simp <;> omega
      | notLiteral _ => cases skip <;> simp [literalPrefix, lpSeq, lpNode]
      | any => cases skip <;> simp [literalPrefix, lpSeq, lpNode]
      | in_ _ => cases skip <;> simp [literalPrefix, lpSeq, lpNode]
      | at_ _ => cases skip <;> simp [literalPrefix, lpSeq, lpNode]
      | groupref _ => cases skip <;> simp [literalPrefix, lpSeq, lpNode]
      | grouprefExists _ _ _ => cases skip <;> simp [literalPrefix, lpSeq, lpNode]
      | branch _ => cases skip <;> simp [literalPrefix, lpSeq, lpNode]
      | repeat_ _ _ _ _ => cases skip <;> simp [literalPrefix, lpSeq, lpNode]
      | atomic _ => cases skip <;> simp [literalPrefix, lpSeq, lpNode]
      | assert_ _ _ => cases skip <;> simp [literalPrefix, lpSeq, lpNode]
      | assertNot _ _ => cases skip <;> simp [literalPrefix, lpSeq, lpNode]
      | failure => cases skip <;> simp [literalPrefix, lpSeq, lpNode]

theorem literalPrefixLaw_proven : LiteralPrefixLaw := by
  intro p flags fuel hf
  rw [lp_gen fuel p flags [] none hf]
  obtain ⟨P, s, g⟩ := lpSeq flags p
  cases s <;> simp

/-- The model as `_compile_info` runs it. -/
def lpRun (p : List Node) (flags : Nat) : List Nat × Option Nat × Bool := literalPrefix (treeSize p + 1) p flags [] none

/-- Runs of `_compiler._get_literal_prefix(p, p.state.flags | flags)` on 3.15.2 (trees as
`_parser.parse` gives them): `'ab'` -> `([97, 98], None, True)`; `'(?i)ab'` (34) ->
`([], None, False)`; `'(?a)(?i)1a2'` (258) -> `([49], None, False)`; `'ab(c)d'` ->
`([97, 98, 99, 100], 2, True)`; `'(?:ab)(c)x*'` -> `([97, 98, 99], 2, False)`; `'((a)b)c'` ->
`([97, 98, 99], 0, True)`; `'x(?:(a)b)'` -> `([120, 97, 98], 1, True)`; `'(?i:(1a))'` ->
`([49], 0, False)`; `b'(?iL:1)'` -> `([], None, False)`; `'a(?i:1b)c'` (256) ->
`([97, 49], None, False)`; `'(?i:a)bc'` (256) -> `([], None, False)`; `'ab|cd|ef'` ->
`([], None, False)`; `'(?:(?a:\w))'` -> `([], None, False)`; `'(a)(b)'` -> `([97, 98], 0, True)`;
`''` -> `([], None, True)`. -/
theorem literalPrefix_witness :
    lpRun [.literal 97, .literal 98] 32 = ([97, 98], none, true) ∧
    lpRun [.literal 97, .literal 98] 34 = ([], none, false) ∧
    lpRun [.literal 49, .literal 97, .literal 50] 258 = ([49], none, false) ∧
    lpRun [.literal 97, .literal 98, .subpattern (some 1) 0 0 [.literal 99], .literal 100] 32 =
      ([97, 98, 99, 100], some 2, true) ∧
    lpRun [.literal 97, .literal 98, .subpattern (some 1) 0 0 [.literal 99],
      .repeat_ .max 0 4294967295 [.literal 120]] 32 = ([97, 98, 99], some 2, false) ∧
    lpRun [.subpattern (some 1) 0 0 [.subpattern (some 2) 0 0 [.literal 97], .literal 98], .literal 99] 32 =
      ([97, 98, 99], some 0, true) ∧
    lpRun [.literal 120, .subpattern (some 1) 0 0 [.literal 97], .literal 98] 32 =
      ([120, 97, 98], some 1, true) ∧
    lpRun [.subpattern none 2 0 [.subpattern (some 1) 0 0 [.literal 49, .literal 97]]] 32 =
      ([49], some 0, false) ∧
    lpRun [.subpattern none 6 0 [.literal 49]] 0 = ([], none, false) ∧
    lpRun [.literal 97, .subpattern none 2 0 [.literal 49, .literal 98], .literal 99] 256 =
      ([97, 49], none, false) ∧
    lpRun [.subpattern none 2 0 [.literal 97], .literal 98, .literal 99] 256 = ([], none, false) ∧
    lpRun [.branch [[.literal 97, .literal 98], [.literal 99, .literal 100], [.literal 101, .literal 102]]] 32 =
      ([], none, false) ∧
    lpRun [.subpattern none 256 0 [.in_ [.category .word]]] 32 = ([], none, false) ∧
    lpRun [.subpattern (some 1) 0 0 [.literal 97], .subpattern (some 2) 0 0 [.literal 98]] 32 =
      ([97, 98], some 0, true) ∧
    lpRun [] 32 = ([], none, true) := by
  and_intros <;> decide +kernel

end PyLean.TextLibs.Re
