import PyLean.UnicodeObj.TextDedent
import PyLean.UnicodeObj.CapiWideUtf8

/-!
`_PyUnicode_Dedent(unicode)` (Objects/unicodeobject.c:13651-13721) as a whole, with
`search_longest_common_leading_whitespace` (:13572-13643). Its caller is `pymain_run_command`
(Modules/main.c:260), on the `-c` command, to which the command-line parser has appended `'\n'`.

The C code walks the UTF-8 bytes `PyUnicode_AsUTF8AndSize` gives (`CapiWide.asUtf8AndSize`: a
non-`str` is `TypeError`, a lone surrogate `UnicodeEncodeError`), and the loops of `TextDedent.lean`
run on those bytes. It returns the argument itself (`Py_NewRef(unicode)`, a subclass instance
included) when the input is empty or has no common margin, raises `MemoryError` when `PyMem_Malloc`
refuses (`mallocOk`), and otherwise builds the result with `PyUnicode_FromStringAndSize`
(`CapiNew.fromStringAndSize`, whose allocation failures CapiNew does not model). The copy
`memcpy`s a negative length for a last line that is blank, shorter than the margin and has no
`'\n'` (bugs/unicodeobj-text-dedent-negative-memcpy.yaml): undefined behaviour, `none`.

The comment above the function (3.15.2, :13645-13649) reads: "Unlike `textwrap.dedent`, this only
supports spaces and tabs and doesn't normalize empty lines"; the comment above the search
(:13565-13570): "searchs the longest common leading whitespace of all lines". `DedentSpec` states
both against a line-by-line description.
-/

namespace PyLean.UnicodeObj.DedentObj

open PyLean PyLean.UnicodeObj PyLean.UnicodeObj.CapiNew PyLean.UnicodeObj.CapiWide

/-! ## The model -/

/-- What `_PyUnicode_Dedent` returns: the argument, or a new `str`. -/
inductive DRes where
  | same
  | fresh (s : Str) (k : Kind)
  deriving Repr, DecidableEq

/-- `_PyUnicode_Dedent(unicode)`, :13651-13721; `none` is the negative `memcpy`. -/
def pyDedent (a : U8Arg) (mallocOk : Bool) : Option (Py DRes) :=
  match (asUtf8AndSize a true).r with                                   -- :13654-13657
  | .error e => some (.error e)
  | .ok src =>
    if src.length = 0 then some (.ok .same)                             -- :13659-13661
    else
      let wl := searchLeading (src.length + 1) src none                 -- :13668-13669
      if wl = 0 then some (.ok .same)                                   -- :13671-13673
      else if !mallocOk then some (.error memoryError)                  -- :13676-13680
      else
        match dedentLoop wl (src.length + 1) src [] with                -- :13683-13716
        | none => none
        | some dest =>
          some (match fromStringAndSize (some dest) dest.length (dest.length + 2) with  -- :13718
            | .error e => .error e
            | .ok (t, k) => .ok (.fresh t k))

/-! ## The line-by-line description -/

def isWs (c : Nat) : Bool := c == 32 || c == 9

/-- The lines of the buffer and whether a `'\n'` ends each (a final `'\n'` starts no line). -/
def splitLines : Nat → List Nat → List (List Nat × Bool)
  | 0, _ => []
  | _ + 1, [] => []
  | f + 1, src => let (l, nl, r) := nextLine src; (l, nl) :: splitLines f r

/-- A line's leading whitespace, and whether the line is only spaces and tabs (empty included). -/
def wsOf (l : List Nat) : List Nat := l.takeWhile isWs
def blankC (l : List Nat) : Bool := l.all isWs

/-- The longest common prefix of two lists. -/
def lcp : List Nat → List Nat → List Nat
  | a :: as, b :: bs => if a = b then a :: lcp as bs else []
  | _, _ => []

/-- The length of the longest common prefix of `start` (when there is one) and the lists `ws`;
0 for no list at all. -/
def marginFrom : Option (List Nat) → List (List Nat) → Nat
  | none, [] => 0
  | none, w :: ws => (ws.foldl lcp w).length
  | some st, ws => (ws.foldl lcp st).length

/-- The longest common prefix of the leading whitespace of the lines that are not only spaces and
tabs; 0 when there is none. -/
def marginSpec (src : List Nat) : Nat :=
  marginFrom none (((splitLines (src.length + 1) src).filter (fun p => !blankC p.1)).map (fun p => wsOf p.1))

/-- One line of the output: `'\n'` for a blank line ended by one, else the line without its first
`m` units (undefined behaviour when it is shorter), and its `'\n'`. -/
def outLine (m : Nat) (p : List Nat × Bool) : Option (List Nat) :=
  if blankC p.1 && p.2 then some [10]
  else if p.1.length < m then none
  else some (p.1.drop m ++ if p.2 then [10] else [])

def outSpec (m : Nat) (src : List Nat) : Option (List Nat) :=
  ((splitLines (src.length + 1) src).mapM (outLine m)).map List.flatten

/-! ## Lemmas -/

theorem nextLine_cons (c : Nat) (rest : List Nat) (hc : c ≠ 10) :
    nextLine (c :: rest) = (c :: (nextLine rest).1, (nextLine rest).2.1, (nextLine rest).2.2) := by
  conv => lhs; unfold nextLine
  split
  · next h => cases h
  · next h => exact absurd (List.cons.inj h).1 hc
  · next h =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj h
    generalize nextLine rest = q
    obtain ⟨a, b, d⟩ := q
    rfl

theorem nextLine_le : ∀ (l : List Nat), (nextLine l).2.2.length ≤ l.length
  | [] => by simp [nextLine]
  | c :: rest => by
    have ih := nextLine_le rest
    by_cases hc : c = 10
    · subst hc; simp [nextLine]
    · rw [nextLine_cons c rest hc]
      simp only [List.length_cons]
      omega

theorem nextLine_len : ∀ (src : List Nat), src ≠ [] → (nextLine src).2.2.length < src.length
  | [], h => absurd rfl h
  | c :: rest, _ => by
    have ih := nextLine_le rest
    by_cases hc : c = 10
    · subst hc; simp [nextLine]
    · rw [nextLine_cons c rest hc]
      simp only [List.length_cons]
      omega

theorem leadingEnd_shift : ∀ (l : List Nat) (i : Nat),
    leadingEnd l i = (leadingEnd l 0).map (· + i)
  | [], _ => rfl
  | c :: cs, i => by
    unfold leadingEnd
    split
    · simp
    · rw [leadingEnd_shift cs (i + 1), leadingEnd_shift cs (0 + 1)]
      simp [Option.map_map, Function.comp_def]
      congr 1
      funext x
      omega

theorem leadingEnd_none (l : List Nat) : leadingEnd l 0 = none ↔ blankC l = true := by
  induction l with
  | nil => simp [leadingEnd, blankC]
  | cons c cs ih =>
    unfold leadingEnd
    simp only [blankC, List.all_cons, Bool.and_eq_true]
    split
    · next h =>
      simp only [bne_iff_ne, ne_eq, Bool.and_eq_true] at h
      simp [isWs]
      omega
    · next h =>
      rw [leadingEnd_shift]
      simp only [Option.map_eq_none_iff, ih, blankC]
      simp only [bne_iff_ne, ne_eq, Bool.and_eq_true, not_and, Decidable.not_not] at h
      simp only [isWs, Bool.or_eq_true, beq_iff_eq, iff_and_self]
      intro _
      by_cases h1 : c = 32
      · exact .inl h1
      · exact .inr (h h1)

theorem leadingEnd_some (l : List Nat) (e : Nat) (h : leadingEnd l 0 = some e) :
    l.take e = wsOf l ∧ blankC l = false := by
  induction l generalizing e with
  | nil => simp [leadingEnd] at h
  | cons c cs ih =>
    unfold leadingEnd at h
    split at h
    · next hc =>
      simp only [Option.some.injEq] at h
      subst h
      simp only [bne_iff_ne, ne_eq, Bool.and_eq_true] at hc
      have : isWs c = false := by simp [isWs]; omega
      simp [wsOf, blankC, this]
    · next hc =>
      rw [leadingEnd_shift] at h
      obtain ⟨e', he', he⟩ := Option.map_eq_some_iff.1 h
      subst he
      simp only [bne_iff_ne, ne_eq, Bool.and_eq_true, not_and, Decidable.not_not] at hc
      have hw : isWs c = true := by
        simp only [isWs, Bool.or_eq_true, beq_iff_eq]
        by_cases h1 : c = 32
        · exact .inl h1
        · exact .inr (hc h1)
      obtain ⟨a, b⟩ := ih e' he'
      have e1 : (c :: cs).take (e' + (0 + 1)) = c :: cs.take e' := by simp
      have e2 : wsOf (c :: cs) = c :: wsOf cs := by simp [wsOf, List.takeWhile_cons, hw]
      have e3 : blankC (c :: cs) = blankC cs := by simp [blankC, hw]
      rw [e1, e2, e3, a, b]
      exact ⟨rfl, rfl⟩

theorem commonLen_lcp : ∀ (a b : List Nat), commonLen a b = (lcp a b).length ∧ a.take (commonLen a b) = lcp a b
  | [], _ => by simp [commonLen, lcp]
  | _ :: _, [] => by simp [commonLen, lcp]
  | x :: xs, y :: ys => by
    obtain ⟨h1, h2⟩ := commonLen_lcp xs ys
    by_cases h : x = y
    · subst h
      have c1 : commonLen (x :: xs) (x :: ys) = commonLen xs ys + 1 := by
        simp only [commonLen, beq_self_eq_true, if_true]; omega
      have c2 : lcp (x :: xs) (x :: ys) = x :: lcp xs ys := by simp [lcp]
      rw [c1, c2, List.take_succ_cons, h2, h1]
      simp
    · have c1 : commonLen (x :: xs) (y :: ys) = 0 := by simp [commonLen, h]
      have c2 : lcp (x :: xs) (y :: ys) = [] := by simp [lcp, h]
      rw [c1, c2]; simp

theorem lcp_nil : ∀ (l : List (List Nat)), l.foldl lcp [] = [] := by
  intro l
  induction l with
  | nil => rfl
  | cons a t ih => simp [List.foldl, lcp, ih]

/-- The search, from any state of `_start`, is the common prefix of what it has and the
leading whitespace of the lines still to come. -/
theorem search_eq : ∀ (f : Nat) (src : List Nat) (start : Option (List Nat)), src.length < f →
    searchLeading f src start =
      marginFrom start (((splitLines f src).filter (fun p => !blankC p.1)).map (fun p => wsOf p.1))
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | f + 1, [], start, _ => by
    cases start <;> simp [searchLeading, splitLines, marginFrom]
  | f + 1, c :: rest, start, hf => by
    have hl := nextLine_len (c :: rest) (by simp)
    generalize hn : nextLine (c :: rest) = q at hl
    obtain ⟨line, nl, r⟩ := q
    simp only at hl
    have ih := search_eq f r
    have hsplit : splitLines (f + 1) (c :: rest) = (line, nl) :: splitLines f r := by
      simp [splitLines, hn]
    unfold searchLeading
    simp only [hn]
    rw [hsplit]
    cases he : leadingEnd line 0 with
    | none =>
      have hb := (leadingEnd_none line).1 he
      simp only [List.filter_cons, hb, Bool.not_true, Bool.false_eq_true, if_false]
      exact ih start (by simp only [List.length_cons] at hf hl; omega)
    | some e =>
      obtain ⟨ht, hb⟩ := leadingEnd_some line e he
      simp only [List.filter_cons, hb, Bool.not_false, if_true, List.map_cons]
      cases e with
      | zero =>
        have : wsOf line = [] := by rw [← ht]; simp
        rw [this]
        cases start with
        | none => simp [lcp_nil, marginFrom]
        | some st =>
          simp only [List.foldl_cons]
          have : lcp st [] = [] := by cases st <;> rfl
          simp only [marginFrom, List.foldl_cons, this, lcp_nil]; rfl
      | succ e =>
        simp only
        rw [ht]
        cases start with
        | none =>
          simp only
          rw [ih (some (wsOf line)) (by simp only [List.length_cons] at hf hl; omega)]
          rfl
        | some st =>
          simp only [List.foldl_cons]
          obtain ⟨c1, c2⟩ := commonLen_lcp st (wsOf line)
          rw [c1]
          by_cases hz : (lcp st (wsOf line)).length = 0
          · rw [if_pos hz]
            have : lcp st (wsOf line) = [] := List.length_eq_zero_iff.1 hz
            simp only [marginFrom, List.foldl_cons, this, lcp_nil]; rfl
          · rw [if_neg hz, ← c1, c2, ih _ (by simp only [List.length_cons] at hf hl; omega)]
            rfl

theorem loop_eq : ∀ (m f : Nat) (src out : List Nat), src.length < f →
    dedentLoop m f src out = ((splitLines f src).mapM (outLine m)).map (fun ls => out ++ ls.flatten)
  | _, 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | m, f + 1, [], out, _ => by simp [dedentLoop, splitLines]
  | m, f + 1, c :: rest, out, hf => by
    have hl := nextLine_len (c :: rest) (by simp)
    generalize hn : nextLine (c :: rest) = q at hl
    obtain ⟨line, nl, r⟩ := q
    simp only at hl
    have hsplit : splitLines (f + 1) (c :: rest) = (line, nl) :: splitLines f r := by
      simp [splitLines, hn]
    have ih := loop_eq m f r
    unfold dedentLoop
    simp only [hn]
    rw [hsplit, List.mapM_cons]
    have pf : r.length < f := by simp only [List.length_cons] at hf hl; omega
    by_cases h1 : (line.all fun c => c == 32 || c == 9) && nl
    · have h1' : (blankC line && nl) = true := h1
      rw [if_pos h1, ih _ pf]
      have ho : outLine m (line, nl) = some [10] := by unfold outLine; rw [if_pos h1']
      rw [ho]
      generalize List.mapM (outLine m) (splitLines f r) = M
      cases M <;> simp
    · have h1' : ¬ (blankC line && nl) = true := h1
      rw [if_neg h1]
      by_cases h2 : line.length < m
      · rw [if_pos h2]
        have ho : outLine m (line, nl) = none := by unfold outLine; rw [if_neg h1', if_pos h2]
        rw [ho]; rfl
      · rw [if_neg h2, ih _ pf]
        have ho : outLine m (line, nl) = some (line.drop m ++ if nl then [10] else []) := by
          unfold outLine; rw [if_neg h1', if_neg h2]
        rw [ho]
        generalize List.mapM (outLine m) (splitLines f r) = M
        cases M <;> simp

/-! ## Properties -/

/-- `search_longest_common_leading_whitespace` and `_PyUnicode_Dedent` against the description in
their comments, for every buffer of units (the UTF-8 bytes the C code walks): the search returns the
length of the longest common prefix of the leading spaces and tabs of the lines that hold something
else (0 when a line has no indent, or every line is blank), and with a margin `m > 0` the copy gives
each line without its first `m` units and its `'\n'`, a blank line ended by `'\n'` as just `'\n'`,
and undefined behaviour exactly for a line shorter than `m` that is not such a blank line. Rejected:
the smallest indent ('  a\n\tb\n' has margin 0: the characters differ), the first line's indent
('    a\n  b\n' has margin 2), blank lines counted ('    a\n  \n    b\n' has margin 4), each
checked on 3.15.2 with `python -c` (`dedent_witnesses`). -/
def DedentSpec : Prop :=
  ∀ src : List Nat,
    searchLeading (src.length + 1) src none = marginSpec src ∧
    ∀ m, dedentLoop m (src.length + 1) src [] = outSpec m src

theorem dedentSpec_proven : DedentSpec := by
  intro src
  refine ⟨?_, fun m => ?_⟩
  · rw [search_eq _ _ _ (Nat.lt_succ_self _)]
    unfold marginSpec
    rfl
  · rw [loop_eq _ _ _ _ (Nat.lt_succ_self _)]
    unfold outSpec
    cases (splitLines (src.length + 1) src).mapM (outLine m) <;> simp

theorem dedent_witnesses :
    searchLeading 9 (lit "  a\n\tb\n") none = 0 ∧
    searchLeading 13 (lit "    a\n  b\n") none = 2 ∧
    searchLeading 18 (lit "    a\n  \n    b\n") none = 4 ∧
    dedentLoop 4 18 (lit "    a\n  \n    b\n") [] = some (lit "a\n\nb\n") := by
  decide

/-- `_PyUnicode_Dedent(unicode)` as a whole, for every argument and both outcomes of `PyMem_Malloc`:
a non-`str` is `TypeError('bad argument type for built-in operation')`; a `str` with a lone
surrogate raises `UnicodeEncodeError('utf-8', s, i, j, 'surrogates not allowed')` for the first run
of surrogates (`PyUnicode_AsUTF8AndSize`, whatever the cache state); otherwise, on its UTF-8 bytes,
a margin of 0 (`DedentSpec`: empty input, an unindented line, no common prefix, only blank lines)
returns the argument itself, blank lines and all, unlike `textwrap.dedent`; else `MemoryError` if
the buffer cannot be allocated, else the copy described by `outSpec`, decoded by
`PyUnicode_FromStringAndSize`. Rejected: normalising whitespace-only lines when the margin is 0
('a\n  \nb\n' comes back unchanged), a new object for margin 0, the margin applied before
`PyUnicode_AsUTF8AndSize` fails. -/
def DedentObjSpec : Prop :=
  (∀ mallocOk, pyDedent .nonStr mallocOk = some (.error badArgument)) ∧
  (∀ (pre : Str) (c : Nat) (r : Str) (filled mallocOk : Bool),
    (∀ x ∈ pre, isSurrogate x = false) → isSurrogate c = true → u8TooBig (pre ++ c :: r) = false →
    pyDedent (.str (pre ++ c :: r) filled) mallocOk =
      some (.error (encodeError "utf-8" (pre ++ c :: r) pre.length
        (pre.length + 1 + surRunLen r) "surrogates not allowed"))) ∧
  (∀ (a : U8Arg) (mallocOk : Bool) (src : Bytes), (asUtf8AndSize a true).r = .ok src →
    pyDedent a mallocOk =
      if marginSpec src = 0 then some (.ok .same)
      else if !mallocOk then some (.error memoryError)
      else (outSpec (marginSpec src) src).map fun dest =>
        match fromStringAndSize (some dest) dest.length (dest.length + 2) with
        | .error e => .error e
        | .ok (t, k) => .ok (.fresh t k))

theorem dedentObjSpec_proven : DedentObjSpec := by
  refine ⟨fun _ => rfl, fun pre c r filled ok hp hc ht => ?_, fun a ok src hr => ?_⟩
  · unfold pyDedent
    rw [(asU8_sur pre c r filled true hp hc).1, ht]
    rfl
  · unfold pyDedent
    rw [hr]
    simp only
    obtain ⟨h1, h2⟩ := dedentSpec_proven src
    rw [h1]
    by_cases h0 : src.length = 0
    · have : src = [] := List.length_eq_zero_iff.1 h0
      subst this
      simp [marginSpec, splitLines, marginFrom]
    · rw [if_neg h0]
      by_cases hm : marginSpec src = 0
      · simp [hm]
      · rw [if_neg hm, if_neg hm, h2]
        cases ok
        · rfl
        · simp only [Bool.not_true, Bool.false_eq_true, if_false]
          cases outSpec (marginSpec src) src <;> rfl

end PyLean.UnicodeObj.DedentObj
