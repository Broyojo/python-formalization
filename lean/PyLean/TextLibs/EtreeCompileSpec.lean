import PyLean.TextLibs.EtreeXPathProps

/-!
Independent specifications of the two compile steps of `xml.etree.ElementPath` (CPython 3.15.2)
whose earlier theorems restated the mirror: the signature dispatch of `prepare_predicate`
(Lib/xml/etree/ElementPath.py:246-344) and the token loop of `iterfind` (:383-399).

`predFormSpec` reads each predicate form off the source text and says directly what the compiled
step selects, as a test on one element (by identity, inputs kept in order), and which exception
compiling raises; it never builds a `Sel`, nor calls `predSelect`, `predTest` or `pyIdx`.
Positions are stated in list terms: `[n]` is the `n`-th element (`l[n-1]`), `[last()]` the last,
`[last()-k]` the element `k` places before the last.

`CompileSpec` is the token loop as a relation, one constructor per path through :388-399: the
operator's exception, the end of the tokens after a step, a `/` separator skipped, and the
tokenizer's exception passed through unchanged. The `except StopIteration` at :391-392 is
unreachable in 3.15.2: only `prepare_descendant` and `prepare_predicate` call `next()`, and both
catch `StopIteration` themselves (:186-189, :233-236), so no constructor raises
`SyntaxError("invalid path")`.
-/

namespace PyLean.TextLibs.Etree

open PyLean
open PyLean.UnicodeObj (isDecimalDigit)

/-! ## `prepare_predicate` (ElementPath.py:246-344) -/

/-- `re.match(r"\-?\d+$", p)` on a tag token (tag tokens hold no newline, so `$` is the end):
one or more decimal digits, optionally after one `-`. -/
def intLitSpec (p : S) : Bool :=
  (p ≠ [] && p.all isDecimalDigit) || (p.head? == some (ch '-') && p.tail ≠ [] && p.tail.all isDecimalDigit)

/-- `int(p)` (Objects/longobject.c, the shared model, 4300-digit limit). -/
def intSpec (p : S) : Py Int := (PyLean.LongObj.intOfStr 4300 p 10).map (·.toInt)

/-- A position step keeps `e` when `pick` chooses `e` (by identity) from
`parent.findall(e.tag)`, where `parent` is `e`'s parent in the context root's tree; an element
without a parent is dropped, and a raising `findall` raises. -/
def posSpec (pick : List XE → Option XE) (N : XNested) (root e : XE) : Py Bool :=
  match lastParent root e.id with
  | none => .ok false
  | some p => match N.findall p e.tag with
    | .error x => .error x
    | .ok l => .ok (match pick l with | some x => decide (x.id = e.id) | none => false)

/-- `signature` and `predicate` (:244) select the step. Each branch below is the source's branch
in the same order, with the test its `select` applies to each input element. -/
def predFormSpec (sig : S) (pred : List S) : Py (XNested → XE → XE → Py Bool) :=
  let p0 := pred.getD 0 []
  let p1 := pred.getD 1 []
  let p2 := pred.getD 2 []
  let value := pred.getLastD []
  -- [@attribute], :247-254: elem.get(key) is not None
  if sig = lit "@-" then .ok fun _ _ e => .ok (decide (e.get p1 ≠ none))
  -- [@attribute='value'], :255-267: get(key) == value
  else if sig = lit "@-='" then .ok fun _ _ e => .ok (decide (e.get p1 = some value))
  -- [@attribute!='value']: the attribute exists and differs
  else if sig = lit "@-!='" then
    .ok fun _ _ e => .ok (match e.get p1 with | some a => decide (a ≠ value) | none => false)
  -- [tag], :268-275: elem.find(tag) is not None
  else if sig = lit "-" ∧ intLitSpec p0 = false then
    .ok fun N _ e => match N.find e p0 with
      | .error x => .error x
      | .ok r => .ok (r ≠ none)
  -- [.='value'] / [tag='value'] / their negations, :276-305
  else if sig = lit ".='" ∨ sig = lit ".!='" ∨
      ((sig = lit "-='" ∨ sig = lit "-!='") ∧ intLitSpec p0 = false) then
    if p0 ≠ [] then
      if sig = lit ".!='" ∨ sig = lit "-!='" then
        -- some element iterfind yields before it ends has other text; else its exception, or no
        .ok fun N _ e => match N.iterfind e p0 with
          | .error x => .error x
          | .ok (l, err) =>
            if ∃ x ∈ l, N.itertext x ≠ value then .ok true
            else match err with
              | some x => .error x
              | none => .ok false
      else
        -- some element of findall(tag) has exactly this text
        .ok fun N _ e => match N.findall e (.str p0) with
          | .error x => .error x
          | .ok l => .ok (decide (∃ x ∈ l, N.itertext x = value))
    else if sig = lit ".!='" ∨ sig = lit "-!='" then .ok fun N _ e => .ok (decide (N.itertext e ≠ value))
    else .ok fun N _ e => .ok (decide (N.itertext e = value))
  -- [index], :306-312: the n-th, n >= 1
  else if sig = lit "-" then
    match intSpec p0 with
    | .error x => .error x
    | .ok n =>
      if n < 1 then .error (syntaxError (lit "XPath position >= 1 expected"))
      else .ok (posSpec fun l => l[(n - 1).toNat]?)
  -- [last()] and [last()-k], :313-324
  else if sig = lit "-()" ∨ sig = lit "-()-" then
    if p0 ≠ lit "last" then .error (syntaxError (lit "unsupported function"))
    else if sig = lit "-()" then .ok (posSpec fun l => l.getLast?)
    else match intSpec p2 with
      | .error _ => .error (syntaxError (lit "unsupported expression"))
      | .ok m =>
        -- predicate[2] carries the '-': m = -k, and k must be at least 1
        if m ≥ 0 then .error (syntaxError (lit "XPath offset from last() must be negative"))
        else .ok (posSpec fun l =>
          if (l.length : Int) + m - 1 ≥ 0 then l[((l.length : Int) + m - 1).toNat]? else none)
  else .error (syntaxError (lit "invalid predicate"))

/-- The signature of the predicate's parts: `-` for a tag, else the token type. -/
def sigOf (parts : List Tok) : S := (parts.map (fun t => if t.1 = [] then lit "-" else t.1)).flatten

/-- `prepare_predicate` reads the tokens up to the first `]` (none: it returns `None`, or the
tokenizer's exception propagates), and the predicate they form either raises what
`predFormSpec` says or compiles to a step that keeps exactly the input elements passing
`predFormSpec`'s test, in order, stopping at the first test that raises and otherwise re-raising
the input's exception; the step leaves a valid context on the same root. -/
def PreparePredicateExact2 : Prop :=
  ∀ (s : Stream),
    match s.toks.dropWhile (fun t => decide (t.1 ≠ lit "]")) with
    | [] => preparePredicate s = (match s.err with | some e => .error e | none => .ok (none, ⟨[], none⟩))
    | _ :: rest =>
      match predFormSpec (sigOf (predParts s.toks)) ((predParts s.toks).map (·.2)) with
      | .error x => preparePredicate s = .error x
      | .ok test => ∃ sel, preparePredicate s = .ok (some sel, ⟨rest, s.err⟩) ∧
          ∀ (N : XNested) (ctx : XCtx) (es : List XE) (err : Option PyExc), CtxOk ctx → Consistent ctx.root →
            (xrunSel N ctx sel (es, err)).1 = filterSpec (test N ctx.root) es err ∧
            (xrunSel N ctx sel (es, err)).2.root = ctx.root ∧ CtxOk (xrunSel N ctx sel (es, err)).2

theorem isIntLit_eq (p : S) : isIntLit p = intLitSpec p := by
  cases p with
  | nil => rfl
  | cons x ds =>
    unfold isIntLit intLitSpec
    by_cases hx : x = ch '-'
    · subst hx
      have hd : isDecimalDigit (ch '-') = false := by decide
      by_cases hd2 : ds = []
      · subst hd2; simp [hd]
      · simp [hd, hd2, List.all_eq]
    · have : (some x == some (ch '-')) = false := by simp [hx]
      simp [hx, this]

theorem pyIntOf_eq (p : S) : pyIntOf p = intSpec p := by
  unfold pyIntOf intSpec
  cases PyLean.LongObj.intOfStr 4300 p 10 <;> rfl

theorem pyIdx_nonneg (l : List XE) (i : Int) (h : 0 ≤ i) : pyIdx l i = l[i.toNat]? := by
  simp [pyIdx, h]

theorem pyIdx_neg (l : List XE) (i : Int) (h : i < 0) :
    pyIdx l i = if (l.length : Int) + i ≥ 0 then l[((l.length : Int) + i).toNat]? else none := by
  unfold pyIdx
  rw [if_neg (by omega)]

theorem pyIdx_last (l : List XE) : pyIdx l (-1) = l.getLast? := by
  rw [pyIdx_neg l (-1) (by omega), List.getLast?_eq_getElem?]
  cases l with
  | nil => simp
  | cons x xs =>
    simp only [List.length_cons]
    rw [if_pos (by omega)]
    have : ((↑(xs.length + 1) : Int) + -1).toNat = xs.length + 1 - 1 := by omega
    rw [this]

theorem idxTest_pos (N : XNested) (root : XE) (i : Int) (pick : List XE → Option XE)
    (h : ∀ l, pyIdx l i = pick l) : idxTest N root i = posSpec pick N root := by
  funext e
  unfold idxTest posSpec
  cases lastParent root e.id with
  | none => rfl
  | some p =>
    dsimp only
    cases N.findall p e.tag with
    | error x => rfl
    | ok l => dsimp only; rw [h l]; rfl

/-- The run part, from the existing generator theorems: an index step keeps `idxTest`, any other
predicate step `predSpec`. -/
theorem run_index (i : Int) (pick : List XE → Option XE) (h : ∀ l, pyIdx l i = pick l) :
    ∀ (N : XNested) (ctx : XCtx) (es : List XE) (err : Option PyExc), CtxOk ctx → Consistent ctx.root →
      (xrunSel N ctx (.index i) (es, err)).1 = filterSpec (posSpec pick N ctx.root) es err ∧
      (xrunSel N ctx (.index i) (es, err)).2.root = ctx.root ∧ CtxOk (xrunSel N ctx (.index i) (es, err)).2 := by
  intro N ctx es err hc hcons
  rw [preparePredicate_proven.2.1 N ctx i es err hc hcons, ← idxTest_pos N ctx.root i pick h]
  exact ⟨rfl, rfl, Or.inr rfl⟩

theorem run_pred (sel : Sel) (hs : IsPred sel) (hi : ∀ i, sel ≠ .index i) (test : XNested → XE → XE → Py Bool)
    (h : ∀ N root e, predSpec N sel e = test N root e) :
    ∀ (N : XNested) (ctx : XCtx) (es : List XE) (err : Option PyExc), CtxOk ctx → Consistent ctx.root →
      (xrunSel N ctx sel (es, err)).1 = filterSpec (test N ctx.root) es err ∧
      (xrunSel N ctx sel (es, err)).2.root = ctx.root ∧ CtxOk (xrunSel N ctx sel (es, err)).2 := by
  intro N ctx es err hc _
  rw [preparePredicate_proven.2.2 N ctx sel es err hs hi]
  have : predSpec N sel = test N ctx.root := funext (h N ctx.root)
  rw [this]
  exact ⟨rfl, rfl, hc⟩

/-- What the compile half of the dispatch must satisfy for one test. -/
def DispOk (r : Py Sel) (test : XNested → XE → XE → Py Bool) : Prop :=
  ∃ sel, r = .ok sel ∧
    ∀ (N : XNested) (ctx : XCtx) (es : List XE) (err : Option PyExc), CtxOk ctx → Consistent ctx.root →
      (xrunSel N ctx sel (es, err)).1 = filterSpec (test N ctx.root) es err ∧
      (xrunSel N ctx sel (es, err)).2.root = ctx.root ∧ CtxOk (xrunSel N ctx sel (es, err)).2

theorem dispOk_pred (sel : Sel) (hs : IsPred sel) (hi : ∀ i, sel ≠ .index i) (test : XNested → XE → XE → Py Bool)
    (h : ∀ N root e, predSpec N sel e = test N root e) : DispOk (.ok sel) test :=
  ⟨sel, rfl, run_pred sel hs hi test h⟩

theorem dispOk_index (i : Int) (pick : List XE → Option XE) (h : ∀ l, pyIdx l i = pick l) :
    DispOk (.ok (.index i)) (posSpec pick) :=
  ⟨.index i, rfl, run_index i pick h⟩

theorem textEq_ne_pos (tag value : S) (ht : tag ≠ []) :
    DispOk (.ok (.textEq tag value false)) (fun N _ e => match N.findall e (.str tag) with
      | .error x => .error x
      | .ok l => .ok (decide (∃ x ∈ l, N.itertext x = value))) := by
  refine dispOk_pred (.textEq tag value false) trivial (fun _ h => by cases h) _ ?_
  intro N root e
  simp only [predSpec, Bool.false_eq_true, ite_false, if_neg ht]
  rfl

theorem textEq_ne_neg (tag value : S) (ht : tag ≠ []) :
    DispOk (.ok (.textEq tag value true)) (fun N _ e => match N.iterfind e tag with
      | .error x => .error x
      | .ok (l, err) =>
        if ∃ x ∈ l, N.itertext x ≠ value then .ok true
        else match err with
          | some x => .error x
          | none => .ok false) := by
  refine dispOk_pred (.textEq tag value true) trivial (fun _ h => by cases h) _ ?_
  intro N root e
  simp only [predSpec, ite_true, if_neg ht]
  cases N.iterfind e tag with
  | error x => rfl
  | ok g =>
    obtain ⟨l, err⟩ := g
    simp only [List.any_eq_true, decide_eq_true_eq]
    rfl

theorem textEq_nil_pos (value : S) :
    DispOk (.ok (.textEq [] value false)) (fun N _ e => .ok (decide (N.itertext e = value))) := by
  refine dispOk_pred (.textEq [] value false) trivial (fun _ h => by cases h) _ ?_
  intro N root e
  simp [predSpec]

theorem textEq_nil_neg (value : S) :
    DispOk (.ok (.textEq [] value true)) (fun N _ e => .ok (decide (N.itertext e ≠ value))) := by
  refine dispOk_pred (.textEq [] value true) trivial (fun _ h => by cases h) _ ?_
  intro N root e
  simp only [predSpec, ite_true]
  by_cases hv : N.itertext e = value <;> simp [hv]

/-- Concrete signatures are distinct. -/
macro "psimp" : tactic => `(tactic| simp (config := {decide := true}) only [ite_true, ite_false,
  true_or, or_true, false_or, or_false, true_and, and_true, false_and, and_false, decide_true, decide_false,
  Bool.not_true, Bool.not_false, Bool.false_eq_true, ne_eq, not_true_eq_false, not_false_eq_true])

/-- The dispatch: `predSelect` agrees with `predFormSpec`. -/
theorem predSelect_spec (sig : S) (pred : List S) :
    match predFormSpec sig pred with
    | .error x => predSelect sig pred = .error x
    | .ok test => DispOk (predSelect sig pred) test := by
  have hg : ∀ i, pred.getD i [] = getD pred i := fun _ => rfl
  unfold predFormSpec predSelect
  simp only [hg, ← isIntLit_eq, ← pyIntOf_eq]
  by_cases h1 : sig = lit "@-"
  · subst h1
    psimp
    refine dispOk_pred (.attrHas (getD pred 1)) trivial (fun _ h => by cases h) _ ?_
    intro N root e
    simp only [predSpec]
    congr 1
    exact decide_eq_decide.2 (get_ne_none e _).symm
  by_cases h2 : sig = lit "@-='"
  · subst h2
    psimp
    exact dispOk_pred (.attrEq _ _ false) trivial (fun _ h => by cases h) _ (fun _ _ _ => rfl)
  by_cases h3 : sig = lit "@-!='"
  · subst h3
    psimp
    refine dispOk_pred (.attrEq _ _ true) trivial (fun _ h => by cases h) _ ?_
    intro N root e
    simp only [predSpec, ite_true]
    rfl
  by_cases h4 : sig = lit "-"
  · subst h4
    cases hi : isIntLit (getD pred 0)
    · simp only [hi]
      psimp
      refine dispOk_pred (.hasChild _) trivial (fun _ h => by cases h) _ ?_
      intro N root e
      simp only [predSpec]
      cases N.find e (getD pred 0) with
      | error x => rfl
      | ok r => cases r <;> rfl
    · simp only [hi]
      psimp
      cases pyIntOf (getD pred 0) with
      | error x => rfl
      | ok n =>
        simp only
        by_cases hn : n < 1
        · rw [if_pos hn, if_pos (by omega)]
        · rw [if_neg hn, if_neg (by omega)]
          exact dispOk_index _ _ (fun l => pyIdx_nonneg l _ (by omega))
  by_cases h5 : sig = lit ".='"
  · subst h5
    psimp
    by_cases ht : getD pred 0 = []
    · simp only [ht]; psimp; exact textEq_nil_pos _
    · simp only [ht]; psimp; exact textEq_ne_pos _ _ ht
  by_cases h6 : sig = lit ".!='"
  · subst h6
    psimp
    by_cases ht : getD pred 0 = []
    · simp only [ht]; psimp; exact textEq_nil_neg _
    · simp only [ht]; psimp; exact textEq_ne_neg _ _ ht
  by_cases h7 : sig = lit "-='"
  · subst h7
    cases hi : isIntLit (getD pred 0)
    · simp only [hi]
      psimp
      by_cases ht : getD pred 0 = []
      · simp only [ht]; psimp; exact textEq_nil_pos _
      · simp only [ht]; psimp; exact textEq_ne_pos _ _ ht
    · simp only [hi]
      psimp
  by_cases h8 : sig = lit "-!='"
  · subst h8
    cases hi : isIntLit (getD pred 0)
    · simp only [hi]
      psimp
      by_cases ht : getD pred 0 = []
      · simp only [ht]; psimp; exact textEq_nil_neg _
      · simp only [ht]; psimp; exact textEq_ne_neg _ _ ht
    · simp only [hi]
      psimp
  by_cases h9 : sig = lit "-()"
  · subst h9
    psimp
    by_cases hl : getD pred 0 = lit "last"
    · simp only [hl]
      psimp
      exact dispOk_index _ _ (fun l => pyIdx_last l)
    · simp only [hl]
      psimp
  by_cases h10 : sig = lit "-()-"
  · subst h10
    psimp
    by_cases hl : getD pred 0 = lit "last"
    · simp only [hl]
      psimp
      cases pyIntOf (getD pred 2) with
      | error x => rfl
      | ok m =>
        simp only
        by_cases hm : m ≥ 0
        · rw [if_pos hm, if_pos (by omega)]
        · rw [if_neg hm, if_neg (by omega)]
          refine dispOk_index _ _ (fun l => ?_)
          rw [pyIdx_neg l _ (by omega)]
          have : (l.length : Int) + (m - 1) = (l.length : Int) + m - 1 := by omega
          rw [this]
    · simp only [hl]
      psimp
  simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
  psimp

theorem preparePredicate_proven2 : PreparePredicateExact2 := by
  intro s
  rw [preparePredicate_eq]
  unfold predCompileSpec
  cases hd : s.toks.dropWhile (fun t => decide (t.1 ≠ lit "]")) with
  | nil => rfl
  | cons t rest =>
    simp only
    have hs := predSelect_spec (sigOf (predParts s.toks)) ((predParts s.toks).map (·.2))
    have hsig : (List.map (fun t => if t.1 = [] then lit "-" else t.1) (predParts s.toks)).flatten =
        sigOf (predParts s.toks) := rfl
    rw [hsig]
    revert hs
    cases predFormSpec (sigOf (predParts s.toks)) ((predParts s.toks).map (·.2)) with
    | error x => intro hs; rw [hs]
    | ok test =>
      intro hs
      obtain ⟨sel, h1, h2⟩ := hs
      exact ⟨sel, by rw [h1], h2⟩

/-! ## `iterfind`'s token loop (ElementPath.py:388-399) -/

/-- The loop, from `token` (already read) and the rest of the token stream, with the selectors
`acc` appended so far: its outcome. -/
inductive CompileSpec : Tok → Stream → List (Option Sel) → Py (List (Option Sel)) → Prop
  /-- `ops[token[0]](next, token)` raises (a `KeyError` for a token type outside `ops`, or what
  the operator raises): the exception propagates as it is. -/
  | opErr {t s acc e} : applyOp t s = .error e → CompileSpec t s acc (.error e)
  /-- the step is appended; `next()` finds no token: the loop ends. -/
  | done {t s acc sel s'} : applyOp t s = .ok (sel, s') → s'.next = .ok none →
      CompileSpec t s acc (.ok (acc ++ [sel]))
  /-- `next()` raises (the tokenizer's prefix `SyntaxError`): it propagates. -/
  | nextErr {t s acc sel s' e} : applyOp t s = .ok (sel, s') → s'.next = .error e →
      CompileSpec t s acc (.error e)
  /-- the next token is not `/`: it starts the next step. -/
  | step {t s acc sel s' t' s'' r} : applyOp t s = .ok (sel, s') → s'.next = .ok (some (t', s'')) →
      t'.1 ≠ lit "/" → CompileSpec t' s'' (acc ++ [sel]) r → CompileSpec t s acc r
  /-- a `/` is skipped; nothing follows it: the loop ends. -/
  | slashDone {t s acc sel s' t' s''} : applyOp t s = .ok (sel, s') → s'.next = .ok (some (t', s'')) →
      t'.1 = lit "/" → s''.next = .ok none → CompileSpec t s acc (.ok (acc ++ [sel]))
  /-- a `/` is skipped and the tokenizer raises. -/
  | slashErr {t s acc sel s' t' s'' e} : applyOp t s = .ok (sel, s') → s'.next = .ok (some (t', s'')) →
      t'.1 = lit "/" → s''.next = .error e → CompileSpec t s acc (.error e)
  /-- a `/` is skipped and the token after it starts the next step. -/
  | slash {t s acc sel s' t' s'' t2 s3 r} : applyOp t s = .ok (sel, s') → s'.next = .ok (some (t', s'')) →
      t'.1 = lit "/" → s''.next = .ok (some (t2, s3)) → CompileSpec t2 s3 (acc ++ [sel]) r →
      CompileSpec t s acc r

theorem compileSpec_det {t : Tok} {s : Stream} {acc : List (Option Sel)} {r r' : Py (List (Option Sel))}
    (h : CompileSpec t s acc r) (h' : CompileSpec t s acc r') : r = r' := by
  induction h generalizing r' with
  | opErr ha => cases h' <;> simp_all
  | done ha hn => cases h' <;> simp_all
  | nextErr ha hn => cases h' <;> simp_all
  | step ha hn ht _ ih =>
    cases h' with
    | opErr ha' => simp_all
    | done ha' hn' => simp_all
    | nextErr ha' hn' => simp_all
    | step ha' hn' ht' hr' =>
      rw [ha] at ha'; cases ha'; rw [hn] at hn'; cases hn'; exact ih hr'
    | slashDone ha' hn' ht' _ => rw [ha] at ha'; cases ha'; rw [hn] at hn'; cases hn'; exact absurd ht' ht
    | slashErr ha' hn' ht' _ => rw [ha] at ha'; cases ha'; rw [hn] at hn'; cases hn'; exact absurd ht' ht
    | slash ha' hn' ht' _ _ => rw [ha] at ha'; cases ha'; rw [hn] at hn'; cases hn'; exact absurd ht' ht
  | slashDone ha hn ht hn2 =>
    cases h' with
    | step ha' hn' ht' _ => rw [ha] at ha'; cases ha'; rw [hn] at hn'; cases hn'; exact absurd ht ht'
    | slashDone => simp_all
    | slashErr ha' hn' ht' hn2' => rw [ha] at ha'; cases ha'; rw [hn] at hn'; cases hn'; simp_all
    | slash ha' hn' ht' hn2' _ => rw [ha] at ha'; cases ha'; rw [hn] at hn'; cases hn'; simp_all
    | _ => simp_all
  | slashErr ha hn ht hn2 =>
    cases h' with
    | step ha' hn' ht' _ => rw [ha] at ha'; cases ha'; rw [hn] at hn'; cases hn'; exact absurd ht ht'
    | slashDone ha' hn' ht' hn2' => rw [ha] at ha'; cases ha'; rw [hn] at hn'; cases hn'; simp_all
    | slashErr ha' hn' ht' hn2' => rw [ha] at ha'; cases ha'; rw [hn] at hn'; cases hn'; simp_all
    | slash ha' hn' ht' hn2' _ => rw [ha] at ha'; cases ha'; rw [hn] at hn'; cases hn'; simp_all
    | _ => simp_all
  | slash ha hn ht hn2 _ ih =>
    cases h' with
    | step ha' hn' ht' _ => rw [ha] at ha'; cases ha'; rw [hn] at hn'; cases hn'; exact absurd ht ht'
    | slashDone ha' hn' ht' hn2' => rw [ha] at ha'; cases ha'; rw [hn] at hn'; cases hn'; simp_all
    | slashErr ha' hn' ht' hn2' => rw [ha] at ha'; cases ha'; rw [hn] at hn'; cases hn'; simp_all
    | slash ha' hn' ht' hn2' hr' =>
      rw [ha] at ha'; cases ha'; rw [hn] at hn'; cases hn'; rw [hn2] at hn2'; cases hn2'; exact ih hr'
    | _ => simp_all

theorem next_len (s : Stream) (t : Tok) (s' : Stream) (h : s.next = .ok (some (t, s'))) :
    s'.toks.length + 1 = s.toks.length := by
  obtain ⟨toks, err⟩ := s
  cases toks with
  | nil => cases err <;> simp [Stream.next] at h
  | cons x xs => simp only [Stream.next] at h; cases h; rfl

theorem dropWhile_len {α : Type} (p : α → Bool) (l : List α) : (l.dropWhile p).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.dropWhile_cons]; split <;> simp <;> omega

/-- An operator never adds tokens to the stream it returns. -/
theorem applyOp_len (t : Tok) (s : Stream) (sel : Option Sel) (s' : Stream) (h : applyOp t s = .ok (sel, s')) :
    s'.toks.length ≤ s.toks.length := by
  obtain ⟨ty, tag⟩ := t
  unfold applyOp at h
  simp only at h
  split at h
  · cases h; exact Nat.le_refl _
  split at h
  · cases h; exact Nat.le_refl _
  split at h
  · cases h; exact Nat.le_refl _
  split at h
  · cases h; exact Nat.le_refl _
  split at h
  · unfold prepareDescendant at h
    split at h
    · cases h
    · cases h; simp
    · rename_i hn
      have := next_len s _ _ hn
      split at h
      · cases h; omega
      · split at h
        · cases h; omega
        · cases h
  split at h
  · rw [preparePredicate_eq] at h
    unfold predCompileSpec at h
    have hl := dropWhile_len (fun t : Tok => decide (t.1 ≠ lit "]")) s.toks
    revert h hl
    cases s.toks.dropWhile (fun t : Tok => decide (t.1 ≠ lit "]")) with
    | nil =>
      intro h _
      cases hx : s.err <;> simp [hx] at h
      obtain ⟨_, rfl⟩ := h
      simp
    | cons x rest =>
      intro h hl
      simp only at h
      split at h
      · cases h; simp at hl ⊢; omega
      · cases h
  · cases h

theorem compileLoop_spec (n : Nat) : ∀ (t : Tok) (s : Stream) (acc : List (Option Sel)),
    s.toks.length + 1 ≤ n → CompileSpec t s acc (compileLoop n t s acc) := by
  induction n with
  | zero => intro t s acc h; omega
  | succ f ih =>
    intro t s acc hf
    unfold compileLoop
    cases ha : applyOp t s with
    | error e => exact .opErr ha
    | ok r =>
      obtain ⟨sel, s'⟩ := r
      have hl := applyOp_len t s sel s' ha
      simp only
      cases hn : s'.next with
      | error e => exact .nextErr ha hn
      | ok o =>
        cases o with
        | none => exact .done ha hn
        | some p =>
          obtain ⟨t', s''⟩ := p
          have hl2 := next_len s' t' s'' hn
          simp only
          by_cases hs : t'.1 = lit "/"
          · rw [if_pos hs]
            cases hn2 : s''.next with
            | error e => exact .slashErr ha hn hs hn2
            | ok o2 =>
              cases o2 with
              | none => exact .slashDone ha hn hs hn2
              | some p2 =>
                obtain ⟨t2, s3⟩ := p2
                have hl3 := next_len s'' t2 s3 hn2
                exact .slash ha hn hs hn2 (ih t2 s3 _ (by omega))
          · rw [if_neg hs]
            exact .step ha hn hs (ih t' s'' _ (by omega))

/-- The compile of `iterfind` on a cache miss (:381-399): an absolute path raises; a path with no
token returns `None`; otherwise the loop's one outcome under `CompileSpec`. -/
def CompileExact : Prop :=
  ∀ (path : S) (ns : List (S × S)),
    (path.head? = some (ch '/') →
      compileSels path ns = .error (syntaxError (lit "cannot use absolute path on element"))) ∧
    (path.head? ≠ some (ch '/') →
      match (xpathTokenizer path ns).next with
      | .error e => compileSels path ns = .error e
      | .ok none => compileSels path ns = .ok none
      | .ok (some (t, s)) =>
        (∃ r, CompileSpec t s [] r) ∧
        ∀ r, CompileSpec t s [] r → compileSels path ns = r.map some)

theorem compile_proven : CompileExact := by
  intro path ns
  refine ⟨fun h => by unfold compileSels; rw [if_pos h], fun h => ?_⟩
  have hc : compileSels path ns = match (xpathTokenizer path ns).next with
      | .error e => .error e
      | .ok none => .ok none
      | .ok (some (t, s)) => match compileLoop (s.toks.length + 2) t s [] with
        | .error e => .error e
        | .ok sels => .ok (some sels) := by
    unfold compileSels; rw [if_neg h]; rfl
  cases hn : (xpathTokenizer path ns).next with
  | error e => rw [hc, hn]
  | ok o =>
    cases o with
    | none => rw [hc, hn]
    | some p =>
      obtain ⟨t, s⟩ := p
      have hs := compileLoop_spec (s.toks.length + 2) t s [] (by omega)
      refine ⟨⟨_, hs⟩, fun r hr => ?_⟩
      rw [hc, hn, ← compileSpec_det hs hr]
      dsimp only
      cases compileLoop (s.toks.length + 2) t s [] <;> rfl

end PyLean.TextLibs.Etree
