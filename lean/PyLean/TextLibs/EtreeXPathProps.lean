import PyLean.TextLibs.EtreeXPath

/-!
Whole-body theorems for `xml.etree.ElementPath` (Lib/xml/etree/ElementPath.py, CPython 3.15.2),
one per function, over the model in `EtreeXPath.lean` and `EtreePath.lean`. Each states what the
function yields (the exact element sequence, by identity, with duplicates and order) and what it
raises, for every input, against a specification written independently of the mirror (filters,
`takeWhile`, prefixes and suffixes, the last parent in document order, ...).

Hypotheses are type invariants of an element graph: `NoSelf` (no element is its own descendant,
i.e. no cycles) and `Consistent` (an id names one element), and `NodupKeys` for a namespaces dict.
-/

namespace PyLean.TextLibs.Etree

open PyLean

/-! ## Fallible filters -/

def isErr {α : Type} : Py α → Bool
  | .error _ => true
  | .ok _ => false

def errOf {α : Type} : Py α → Option PyExc
  | .error x => some x
  | .ok _ => none

/-- A generator that tests each input element with `p`: the elements before the first failing
test that pass it; then the first failure, or, if no test fails, the input's own exception. -/
def filterSpec (p : XE → Py Bool) (es : List XE) (err : Option PyExc) : XGen :=
  ((es.takeWhile (fun e => !isErr (p e))).filter (fun e => decide (p e = .ok true)),
   match es.find? (fun e => isErr (p e)) with
   | some e => errOf (p e)
   | none => err)

theorem thenErr_cons (out : List XE) (r : XGen) (err : Option PyExc) :
    thenErr (out ++ r.1, r.2) err = (out ++ (thenErr r err).1, (thenErr r err).2) := rfl

theorem keepIf_filter (p : XE → Py Bool) (es : List XE) (err : Option PyExc) :
    thenErr (eachGen (keepIf p) es) err = filterSpec p es err := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    unfold filterSpec at ih ⊢
    cases h : p e with
    | error x =>
      simp only [eachGen, keepIf, h, thenErr, List.takeWhile_cons, isErr, Bool.not_true,
        List.find?_cons, errOf]
      rfl
    | ok b =>
      simp only [eachGen, keepIf, h]
      rw [thenErr_cons, ih]
      cases b <;> simp [isErr, h]

theorem eachGen_ok (g : XE → List XE) (es : List XE) :
    eachGen (fun e => .ok (g e)) es = (es.flatMap g, none) := by
  induction es with
  | nil => rfl
  | cons e es ih => simp only [eachGen, ih, List.flatMap_cons]

/-! ## `prepare_star` and `prepare_self` (ElementPath.py:172-181) -/

/-- `*` compiles without consuming a token, and its generator yields every child of every input
element, in order (duplicates kept), then re-raises the input's exception. -/
def PrepareStarExact : Prop :=
  ∀ (tag : S) (s : Stream) (N : XNested) (ctx : XCtx) (es : List XE) (err : Option PyExc),
    applyOp (lit "*", tag) s = .ok (some .star, s) ∧
    xrunSel N ctx .star (es, err) = ((es.flatMap XE.kids, err), ctx)

theorem prepareStar_proven : PrepareStarExact := by
  intro tag s N ctx es err
  refine ⟨by simp [applyOp, lit], ?_⟩
  simp only [xrunSel, eachGen_ok, thenErr]

/-- `.` compiles without consuming a token and yields its input unchanged, exception included. -/
def PrepareSelfExact : Prop :=
  ∀ (tag : S) (s : Stream) (N : XNested) (ctx : XCtx) (g : XGen),
    applyOp (lit ".", tag) s = .ok (some .self, s) ∧ xrunSel N ctx .self g = (g, ctx)

theorem prepareSelf_proven : PrepareSelfExact := by
  intro tag s N ctx g
  refine ⟨by simp [applyOp, lit], ?_⟩
  rfl

/-! ## `_is_wildcard_tag` and `_prepare_tag` (ElementPath.py:108-150) -/

/-- Which elements a wildcard tag selects, written with prefixes and suffixes. `{}*` reads the
first character of the tag, so an empty str tag raises `IndexError`. -/
def wildSpec (tag : S) : XTag → Py Bool
  | .fn _ => .ok false
  | .str el =>
    if tag = lit "{*}*" then .ok true
    else if tag = lit "{}*" then
      match el with
      | [] => .error (.indexError "string index out of range")
      | c :: _ => .ok (c ≠ ch '{')
    else if (lit "{*}").isPrefixOf tag then .ok (el = tag.drop 3 || (tag.drop 2).isSuffixOf el)
    else .ok (tag.dropLast.isPrefixOf el)

theorem take_beq_isPrefixOf (p l : S) : (l.take p.length == p) = p.isPrefixOf l := by
  rw [Bool.eq_iff_iff, beq_iff_eq, List.isPrefixOf_iff_prefix, List.prefix_iff_eq_take]
  exact eq_comm

theorem drop_beq_isSuffixOf (s l : S) : (l.drop (l.length - s.length) == s) = s.isSuffixOf l := by
  rw [Bool.eq_iff_iff, beq_iff_eq, List.isSuffixOf_iff_suffix, List.suffix_iff_eq_drop]
  exact eq_comm

theorem xtag_str_beq (a b : S) : (XTag.str a == XTag.str b) = decide (a = b) := by
  rw [Bool.eq_iff_iff]; simp

theorem isPrefixOf_take3 (tag : S) : (lit "{*}").isPrefixOf tag = (tag.take 3 == lit "{*}") := by
  have := take_beq_isPrefixOf (lit "{*}") tag
  simpa [lit] using this.symm

/-- `_is_wildcard_tag(tag)` is exactly "starts with `{*}` or ends with `}*`", and it is exactly
the set of tags `_prepare_tag` accepts: every other tag makes `_prepare_tag` raise
`RuntimeError("internal parser error, got <tag>")`. For an accepted tag, the returned `select`
filters its input generator by `wildSpec`, stopping at the first exception. -/
def PrepareTagExact : Prop :=
  ∀ tag : S,
    (isWildcard tag = ((lit "{*}").isPrefixOf tag || (lit "}*").isSuffixOf tag)) ∧
    ((isWildcard tag = false ∧
        prepareTag tag = .error (.named "RuntimeError" ("internal parser error, got " ++ strOf tag))) ∨
     (isWildcard tag = true ∧ ∃ w, prepareTag tag = .ok w ∧
        ∀ es err, wildRun w (es, err) = filterSpec (fun e => wildSpec tag e.tag) es err))

theorem isWildcard_eq (tag : S) :
    isWildcard tag = ((lit "{*}").isPrefixOf tag || (lit "}*").isSuffixOf tag) := by
  unfold isWildcard
  rw [isPrefixOf_take3]
  congr 1
  rw [← drop_beq_isSuffixOf]
  by_cases hl : tag.length ≥ 2
  · simp [hl, lit]
  · have h0 : tag.length - 2 = 0 := by omega
    have h1 : tag.length - (lit "}*").length = 0 := by simp [lit]; omega
    simp only [hl, decide_false, Bool.false_and, h1, List.drop_zero]
    symm
    rw [beq_eq_false_iff_ne]
    intro h
    have := congrArg List.length h
    simp [lit] at this
    omega

theorem wildRun_spec (w : WildSel) (tag : S) (h : ∀ t, wildTest w t = wildSpec tag t)
    (es : List XE) (err : Option PyExc) :
    wildRun w (es, err) = filterSpec (fun e => wildSpec tag e.tag) es err := by
  unfold wildRun
  have : (keepIf fun e => wildTest w e.tag) = (keepIf fun e => wildSpec tag e.tag) := by
    funext e; simp only [h]
  rw [this]
  exact keepIf_filter _ es err

theorem prepareTag_proven : PrepareTagExact := by
  intro tag
  refine ⟨isWildcard_eq tag, ?_⟩
  unfold prepareTag
  by_cases h1 : tag = lit "{*}*"
  · subst h1
    refine Or.inr ⟨by decide, .anyStr, rfl, wildRun_spec _ _ ?_⟩
    intro t; cases t <;> simp [wildTest, wildSpec]
  by_cases h2 : tag = lit "{}*"
  · subst h2
    refine Or.inr ⟨by decide, .noNs, rfl, wildRun_spec _ _ ?_⟩
    intro t
    cases t with
    | fn k => rfl
    | str el => cases el <;> simp [wildTest, wildSpec, lit, ch]
  by_cases h3 : tag.take 3 = lit "{*}"
  · have hp : (lit "{*}").isPrefixOf tag = true := by rw [isPrefixOf_take3, h3]; rfl
    refine Or.inr ⟨by rw [isWildcard_eq, hp]; rfl, .anyNs (tag.drop 3) (tag.drop 2), by simp [h1, h2, h3],
      wildRun_spec _ _ ?_⟩
    intro t
    cases t with
    | fn k => simp [wildTest, wildSpec]
    | str el =>
      simp only [wildTest, wildSpec, h1, h2, hp, ite_false, ite_true, drop_beq_isSuffixOf, xtag_str_beq]
  by_cases h4 : tag.drop (tag.length - 2) = lit "}*"
  · have hl : tag.length ≥ 2 := by
      refine Classical.byContradiction fun hl => ?_
      have h0 : tag.length - 2 = 0 := by omega
      rw [h0, List.drop_zero] at h4
      have := congrArg List.length h4
      simp [lit] at this
      omega
    have hw : isWildcard tag = true := by simp [isWildcard, hl, h4]
    have hp : (lit "{*}").isPrefixOf tag = false := by
      rw [isPrefixOf_take3]; simpa using h3
    refine Or.inr ⟨hw, .inNs (tag.take (tag.length - 1)), by simp [h1, h2, h3, h4], wildRun_spec _ _ ?_⟩
    intro t
    cases t with
    | fn k => simp [wildTest, wildSpec]
    | str el =>
      simp only [wildTest, wildSpec, h1, h2, hp, ite_false, Bool.false_eq_true]
      rw [take_beq_isPrefixOf, List.dropLast_eq_take]
  · refine Or.inl ⟨?_, by simp [h1, h2, h3, h4]⟩
    have hl : ¬ (tag.length ≥ 2 ∧ tag.drop (tag.length - 2) = lit "}*") := fun h => h4 h.2
    simp only [isWildcard]
    simp [h3, h4]

end PyLean.TextLibs.Etree
