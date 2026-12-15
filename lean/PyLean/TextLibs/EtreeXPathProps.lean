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

theorem xtag_beq (a b : XTag) : (a == b) = decide (a = b) := by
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

/-! ## `prepare_child` (ElementPath.py:153-170) -/

/-- `if tag[:2] == '{}': tag = tag[2:]`, as a prefix test. -/
def stripSpec (tag : S) : S := if (lit "{}").isPrefixOf tag then tag.drop 2 else tag

theorem stripEmptyNs_eq (tag : S) : stripEmptyNs tag = stripSpec tag := by
  have h := take_beq_isPrefixOf (lit "{}") tag
  have hl : (lit "{}").length = 2 := rfl
  rw [hl] at h
  unfold stripEmptyNs stripSpec
  rw [h]

/-- The children of the input elements, in order, that a step `tag` selects: for a wildcard tag
the `wildSpec` filter (which can raise), otherwise the children whose tag equals `tag` without a
leading `{}`. -/
def childSpec (tag : S) (es : List XE) (err : Option PyExc) : XGen :=
  if isWildcard tag then filterSpec (fun e => wildSpec tag e.tag) (es.flatMap XE.kids) err
  else ((es.flatMap XE.kids).filter (fun e => decide (e.tag = .str (stripSpec tag))), err)

/-- A tag token compiles without consuming another token, into a step whose generator yields
`childSpec`. -/
def PrepareChildExact : Prop :=
  ∀ (tag : S) (s : Stream) (N : XNested) (ctx : XCtx) (es : List XE) (err : Option PyExc),
    applyOp ([], tag) s = .ok (some (prepareChild tag), s) ∧
    xrunSel N ctx (prepareChild tag) (es, err) = (childSpec tag es err, ctx)

theorem prepareTag_ok (tag : S) (h : isWildcard tag = true) :
    ∃ w, prepareTag tag = .ok w ∧
      ∀ es err, wildRun w (es, err) = filterSpec (fun e => wildSpec tag e.tag) es err := by
  rcases (prepareTag_proven tag).2 with ⟨h', _⟩ | ⟨_, hw⟩
  · rw [h] at h'; cases h'
  · exact hw

theorem prepareChild_proven : PrepareChildExact := by
  intro tag s N ctx es err
  refine ⟨by simp [applyOp], ?_⟩
  unfold prepareChild childSpec
  cases hw : isWildcard tag
  · simp only [Bool.false_eq_true, ite_false, xrunSel, eachGen_ok, thenErr, stripEmptyNs_eq]
    rw [List.filter_flatMap]
    simp [xtag_beq]
  · obtain ⟨w, hp, hr⟩ := prepareTag_ok tag hw
    simp only [ite_true, xrunSel, hp, hr]

/-! ## `prepare_descendant` (ElementPath.py:183-212) -/

theorem XE.iter_eq (e : XE) : e.iter = e :: iterKids e.kids := by
  cases e; rfl

/-- Type invariant: no element is its own descendant (the graph has no cycles). -/
def NoSelf (e : XE) : Prop := ∀ d ∈ e.iter.tail, d.id ≠ e.id

theorem filter_noself (e : XE) (h : NoSelf e) (p : XE → Bool) :
    (e.iter.filter p).filter (fun d => decide (d.id ≠ e.id)) = e.iter.tail.filter p := by
  unfold NoSelf at h
  rw [XE.iter_eq] at h ⊢
  simp only [List.tail_cons] at h ⊢
  rw [List.filter_cons]
  have hself : ∀ d ∈ (iterKids e.kids).filter p, decide (d.id ≠ e.id) = true := by
    intro d hd; simpa using h d (List.mem_filter.1 hd).1
  cases p e
  · simp only [Bool.false_eq_true, ite_false]; exact List.filter_eq_self.2 hself
  · simp only [ite_true, List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
      ite_false]
    exact List.filter_eq_self.2 hself

/-- The proper descendants of the input elements, each element's in document order (an element
reached twice through shared subelements comes twice), selected like a child step: through
`wildSpec` for a wildcard tag, otherwise by tag, where `*` selects every element. -/
def descSpec (tag : S) (es : List XE) (err : Option PyExc) : XGen :=
  let ds := es.flatMap fun e => e.iter.tail
  if isWildcard tag then filterSpec (fun e => wildSpec tag e.tag) ds err
  else (ds.filter (fun d => decide (stripSpec tag = lit "*" ∨ d.tag = .str (stripSpec tag))), err)

/-- `//` reads the next token: at the end of the path it returns `None` (or the tokenizer's
exception propagates); a `*` or a tag token makes a step yielding `descSpec`; any other token
raises `SyntaxError("invalid descendant")`. -/
def PrepareDescendantExact : Prop :=
  ∀ (s : Stream) (N : XNested) (ctx : XCtx) (es : List XE) (err : Option PyExc),
    (∀ e ∈ es, NoSelf e) →
    match s.toks with
    | [] => prepareDescendant s = (match s.err with | some x => .error x | none => .ok (none, ⟨[], none⟩))
    | (ty, tag) :: rest =>
      if ty = lit "*" ∨ ty = [] then
        ∃ sel, prepareDescendant s = .ok (some sel, ⟨rest, s.err⟩) ∧
          xrunSel N ctx sel (es, err) = (descSpec (if ty = lit "*" then lit "*" else tag) es err, ctx)
      else prepareDescendant s = .error (syntaxError (lit "invalid descendant"))

theorem filter_true' {α : Type} (l : List α) : l.filter (fun _ => true) = l :=
  List.filter_eq_self.2 (by simp)

theorem flatMap_congr' {α β : Type} (l : List α) (f g : α → List β) (h : ∀ x ∈ l, f x = g x) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons]
    rw [h a (by simp), ih (fun x hx => h x (by simp [hx]))]

theorem desc_run (t : S) (hw : isWildcard t = false) (N : XNested) (ctx : XCtx) (es : List XE)
    (err : Option PyExc) (h : ∀ e ∈ es, NoSelf e) :
    xrunSel N ctx (.desc (stripEmptyNs t)) (es, err) = (descSpec t es err, ctx) := by
  simp only [xrunSel, eachGen_ok, thenErr, descSpec, hw, Bool.false_eq_true, ite_false, stripEmptyNs_eq]
  congr 2
  rw [List.filter_flatMap]
  apply flatMap_congr'
  intro e he
  unfold iterTag
  by_cases hs : stripSpec t = lit "*"
  · simp only [hs, ite_true, true_or, decide_true]
    have := filter_noself e (h e he) (fun _ => true)
    rw [filter_true'] at this
    rw [this, filter_true']
  · simp only [hs, ite_false, false_or]
    rw [filter_noself e (h e he)]
    simp only [xtag_beq]

theorem descW_run (t : S) (hw : isWildcard t = true) (N : XNested) (ctx : XCtx) (es : List XE)
    (err : Option PyExc) (h : ∀ e ∈ es, NoSelf e) :
    xrunSel N ctx (.descW t) (es, err) = (descSpec t es err, ctx) := by
  obtain ⟨w, hp, hr⟩ := prepareTag_ok t hw
  simp only [xrunSel, hp, descSpec, hw, ite_true]
  rw [← hr]
  congr 3
  apply flatMap_congr'
  intro e he
  have := filter_noself e (h e he) (fun _ => true)
  rw [filter_true', filter_true'] at this
  exact this

theorem prepareDescendant_proven : PrepareDescendantExact := by
  intro s N ctx es err h
  obtain ⟨toks, serr⟩ := s
  cases toks with
  | nil =>
    cases serr <;> rfl
  | cons tk rest =>
    obtain ⟨ty, tag⟩ := tk
    simp only
    by_cases h1 : ty = lit "*"
    · subst h1
      simp only [true_or, ite_true]
      refine ⟨.desc (lit "*"), rfl, ?_⟩
      have := desc_run (lit "*") (by decide) N ctx es err h
      simpa [stripEmptyNs, lit] using this
    by_cases h2 : ty = []
    · subst h2
      have h1' : ¬ lit "*" = ([] : S) := by decide
      simp only [or_true, ite_true, h1, ite_false]
      cases hw : isWildcard tag
      · refine ⟨.desc (stripEmptyNs tag), ?_, desc_run tag hw N ctx es err h⟩
        simp [prepareDescendant, Stream.next, hw, h1']
      · refine ⟨.descW tag, ?_, descW_run tag hw N ctx es err h⟩
        simp [prepareDescendant, Stream.next, hw, h1']
    · simp only [h1, h2, or_self, ite_false]
      simp [prepareDescendant, Stream.next, h1, h2]

/-! ## `get_parent_map` and `_SelectorContext.__init__` (ElementPath.py:98-105, 357-360) -/

/-- The parent of the element with id `k`: the last element, in `root.iter()` order, that has it
as a child (with shared subelements, the last of its parents). -/
def lastParent (root : XE) (k : Nat) : Option XE :=
  (root.iter.filter (fun p => p.kids.any (·.id == k))).getLast?

theorem pmGet_cons (x : Nat × XE) (t : PMap) (k : Nat) :
    pmGet (x :: t) k = if x.1 = k then some x.2 else pmGet t k := by
  unfold pmGet
  by_cases h : x.1 = k <;> simp [h]

theorem pmGet_map (m : PMap) (k k' : Nat) (v : XE) :
    pmGet (m.map (fun kv => if kv.1 == k then (kv.1, v) else kv)) k' =
      if k' = k ∧ m.any (·.1 == k) = true then some v else pmGet m k' := by
  induction m with
  | nil => simp [pmGet]
  | cons x t ih =>
    rw [List.map_cons, pmGet_cons, pmGet_cons, ih]
    by_cases h1 : x.1 = k
    · by_cases h2 : k' = k
      · subst h2; simp [h1]
      · have h3 : ¬ k = k' := fun h => h2 h.symm
        simp [h1, h2, h3]
    · have hb : (x.1 == k) = false := by simpa using h1
      by_cases h3 : x.1 = k'
      · subst h3; simp [h1, hb]
      · simp only [List.any_cons, hb, Bool.false_or]
        simp [h3]

theorem pmGet_append (m : PMap) (k k' : Nat) (v : XE) :
    pmGet (m ++ [(k, v)]) k' = match pmGet m k' with
      | some x => some x
      | none => if k' = k then some v else none := by
  induction m with
  | nil =>
    show pmGet [(k, v)] k' = (if k' = k then some v else none)
    rw [pmGet_cons]
    by_cases h : k' = k
    · subst h; simp
    · have h2 : ¬ k = k' := fun e => h e.symm
      simp [h, h2]; rfl
  | cons x t ih =>
    rw [List.cons_append, pmGet_cons, pmGet_cons, ih]
    by_cases h : x.1 = k' <;> simp [h]

theorem pmGet_none (m : PMap) (k : Nat) (h : ¬ m.any (·.1 == k) = true) : pmGet m k = none := by
  induction m with
  | nil => rfl
  | cons x t ih =>
    simp only [List.any_cons, Bool.or_eq_true, not_or] at h
    rw [pmGet_cons, ih h.2]
    have : ¬ x.1 = k := by simpa using h.1
    simp [this]

theorem pmGet_pmSet (m : PMap) (k k' : Nat) (v : XE) :
    pmGet (pmSet m k v) k' = if k' = k then some v else pmGet m k' := by
  unfold pmSet
  by_cases ha : m.any (·.1 == k) = true
  · rw [if_pos ha, pmGet_map]
    by_cases h : k' = k
    · rw [if_pos ⟨h, ha⟩, if_pos h]
    · rw [if_neg (fun hh => h hh.1), if_neg h]
  · rw [if_neg ha, pmGet_append]
    by_cases h : k' = k
    · subst h; rw [pmGet_none m k' ha]
    · cases pmGet m k' <;> simp [h]

theorem pmGet_kids (p : XE) (kids : List XE) (m : PMap) (k : Nat) :
    pmGet (kids.foldl (fun m e => pmSet m e.id p) m) k =
      if kids.any (·.id == k) then some p else pmGet m k := by
  induction kids generalizing m with
  | nil => simp
  | cons e es ih =>
    simp only [List.foldl_cons, ih, pmGet_pmSet, List.any_cons]
    by_cases h1 : es.any (·.id == k) = true
    · simp [h1]
    · by_cases h2 : k = e.id
      · subst h2; simp
      · have : (e.id == k) = false := by rw [beq_eq_false_iff_ne]; exact fun hh => h2 hh.symm
        simp [h1, h2, this]

theorem pmGet_fold (l : List XE) (m : PMap) (k : Nat) :
    pmGet (l.foldl (fun m p => p.kids.foldl (fun m e => pmSet m e.id p) m) m) k =
      match (l.filter (fun p => p.kids.any (·.id == k))).getLast? with
      | some p => some p
      | none => pmGet m k := by
  induction l generalizing m with
  | nil => rfl
  | cons p ps ih =>
    rw [List.foldl_cons, ih, pmGet_kids]
    by_cases hp : p.kids.any (·.id == k) = true
    · rw [List.filter_cons]
      simp only [hp, ite_true]
      cases hl : (ps.filter (fun p => p.kids.any (·.id == k))).getLast? with
      | some q => simp [List.getLast?_cons, hl]
      | none =>
        have h0 := List.getLast?_eq_none_iff.1 hl
        simp [h0, hp]
    · rw [List.filter_cons]
      simp only [hp, Bool.false_eq_true, ite_false]

theorem pmGet_build (root : XE) (k : Nat) : pmGet (buildParentMap root) k = lastParent root k := by
  unfold buildParentMap lastParent
  rw [pmGet_fold]
  cases (root.iter.filter (fun p => p.kids.any (·.id == k))).getLast? <;> rfl

/-- `get_parent_map(context)` returns `context.parent_map` unchanged when it is set; otherwise it
builds a map in which every element's parent is `lastParent`, stores it on the context and
returns it. -/
def GetParentMapExact : Prop :=
  ∀ ctx : XCtx,
    (∀ m, ctx.parentMap = some m → getParentMap ctx = (m, ctx)) ∧
    (ctx.parentMap = none →
      (getParentMap ctx).2 = { root := ctx.root, parentMap := some (getParentMap ctx).1 } ∧
      ∀ k, pmGet (getParentMap ctx).1 k = lastParent ctx.root k)

theorem getParentMap_proven : GetParentMapExact := by
  intro ctx
  obtain ⟨root, pm⟩ := ctx
  refine ⟨fun m h => by simp only at h; subst h; rfl, fun h => ?_⟩
  simp only at h; subst h
  exact ⟨rfl, pmGet_build root⟩

/-- `_SelectorContext(root)` holds `root` and no parent map, so the first `get_parent_map` on it
computes `lastParent` over `root`'s tree, and a second call returns that same map without
reading the tree again. -/
def SelectorContextExact : Prop :=
  ∀ root : XE,
    (selectorContext root).root = root ∧ (selectorContext root).parentMap = none ∧
    (∀ k, pmGet (getParentMap (selectorContext root)).1 k = lastParent root k) ∧
    getParentMap (getParentMap (selectorContext root)).2 = getParentMap (selectorContext root)

theorem selectorContext_proven : SelectorContextExact := by
  intro root
  exact ⟨rfl, rfl, pmGet_build root, rfl⟩

/-! ## `prepare_parent` (ElementPath.py:214-225) -/

/-- Keep the first occurrence of each element (by identity). -/
def dedupId (l : List XE) : List XE :=
  l.foldl (fun acc x => if acc.any (·.id == x.id) then acc else acc ++ [x]) []

/-- A context whose parent map, if set, is the one `get_parent_map` builds for its root. -/
def CtxOk (ctx : XCtx) : Prop := ctx.parentMap = none ∨ ctx.parentMap = some (buildParentMap ctx.root)

theorem parentLoop_eq (pm : PMap) (l acc : List XE) (seen : List Nat) (hs : acc.map (·.id) = seen) :
    acc ++ parentLoop pm seen l =
      (l.filterMap (fun e => pmGet pm e.id)).foldl
        (fun acc x => if acc.any (·.id == x.id) then acc else acc ++ [x]) acc := by
  induction l generalizing acc seen with
  | nil => simp [parentLoop]
  | cons e es ih =>
    simp only [parentLoop, List.filterMap_cons]
    cases hp : pmGet pm e.id with
    | none => exact ih acc seen hs
    | some p =>
      simp only [List.foldl_cons]
      have hmem : (acc.any (·.id == p.id) = true) ↔ p.id ∈ seen := by
        rw [← hs, List.any_eq_true, List.mem_map]; simp
      by_cases hin : p.id ∈ seen
      · simp only [hin, ite_true, hmem.2 hin]
        exact ih acc seen hs
      · have hf : acc.any (·.id == p.id) = false := by
          cases h : acc.any (·.id == p.id)
          · rfl
          · exact absurd (hmem.1 h) hin
        simp only [hin, ite_false, hf, Bool.false_eq_true]
        rw [← ih (acc ++ [p]) (seen ++ [p.id]) (by simp [hs])]
        simp

/-- `..` compiles without consuming a token; its generator yields the parent of each input
element that has one, each parent once, in order of first appearance, then re-raises the input's
exception; the context afterwards holds the root's parent map. -/
def PrepareParentExact : Prop :=
  ∀ (tag : S) (s : Stream) (N : XNested) (ctx : XCtx) (es : List XE) (err : Option PyExc),
    CtxOk ctx →
    applyOp (lit "..", tag) s = .ok (some .parent, s) ∧
    xrunSel N ctx .parent (es, err) =
      ((dedupId (es.filterMap (fun e => lastParent ctx.root e.id)), err),
       { root := ctx.root, parentMap := some (buildParentMap ctx.root) })

theorem getParentMap_ok (ctx : XCtx) (h : CtxOk ctx) :
    getParentMap ctx = (buildParentMap ctx.root,
      { root := ctx.root, parentMap := some (buildParentMap ctx.root) }) := by
  obtain ⟨root, pm⟩ := ctx
  rcases h with h | h <;> simp only at h <;> subst h <;> rfl

theorem prepareParent_proven : PrepareParentExact := by
  intro tag s N ctx es err hc
  refine ⟨by simp [applyOp, lit], ?_⟩
  simp only [xrunSel, getParentMap_ok ctx hc]
  have := parentLoop_eq (buildParentMap ctx.root) es [] [] rfl
  simp only [List.nil_append] at this
  have hf : (fun e : XE => pmGet (buildParentMap ctx.root) e.id) = (fun e => lastParent ctx.root e.id) :=
    funext fun e => pmGet_build ctx.root e.id
  rw [this, hf, dedupId]

/-! ## `prepare_predicate` (ElementPath.py:227-344) -/

theorem filterSpec_cons (p : XE → Py Bool) (e : XE) (es : List XE) (err : Option PyExc) :
    filterSpec p (e :: es) err = match p e with
      | .error x => ([], some x)
      | .ok true => (e :: (filterSpec p es err).1, (filterSpec p es err).2)
      | .ok false => filterSpec p es err := by
  unfold filterSpec
  cases h : p e with
  | error x => simp [h, isErr, errOf]
  | ok b => cases b <;> simp [h, isErr]

/-- The parts of a predicate: the tokens before the first `]`, without whitespace tokens, a
quoted string turned into `("'", text)`. -/
def normQ (t : Tok) : Tok :=
  if t.1 ≠ [] ∧ (t.1.head? = some (ch '\'') ∨ t.1.head? = some (ch '"')) then
    (lit "'", (t.1.drop 1).dropLast) else t

def predParts (toks : List Tok) : List Tok :=
  ((toks.takeWhile (fun t => decide (t.1 ≠ lit "]"))).filter (fun t => decide (t ≠ ([], [])))).map normQ

/-- `prepare_predicate`'s compile: the tokens up to the first `]` are the predicate, and the
signature of their types (`-` for a tag, `'` for a string) selects the step; without a `]` it
returns `None` (or the tokenizer's exception propagates). -/
def predCompileSpec (s : Stream) : Py (Option Sel × Stream) :=
  match s.toks.dropWhile (fun t => decide (t.1 ≠ lit "]")) with
  | _ :: rest =>
    let parts := predParts s.toks
    match predSelect (parts.map (fun t => if t.1 = [] then lit "-" else t.1)).flatten (parts.map (·.2)) with
    | .ok sel => .ok (some sel, ⟨rest, s.err⟩)
    | .error e => .error e
  | [] => match s.err with
    | some e => .error e
    | none => .ok (none, ⟨[], none⟩)

theorem predLoop_eq (toks : List Tok) (err : Option PyExc) (sig pred : List S) (f : Nat)
    (hf : toks.length < f) :
    predLoop f ⟨toks, err⟩ sig pred =
      match toks.dropWhile (fun t => decide (t.1 ≠ lit "]")) with
      | _ :: rest => .ok (some (sig ++ (predParts toks).map (fun t => if t.1 = [] then lit "-" else t.1),
          pred ++ (predParts toks).map (·.2), ⟨rest, err⟩))
      | [] => match err with
        | some e => .error e
        | none => .ok none := by
  induction toks generalizing sig pred f with
  | nil =>
    cases f with
    | zero => omega
    | succ f => cases err <;> rfl
  | cons t ts ih =>
    cases f with
    | zero => omega
    | succ f =>
      simp only [List.length_cons] at hf
      obtain ⟨ty, tag⟩ := t
      simp only [predLoop, Stream.next]
      by_cases hb : ty = lit "]"
      · subst hb
        simp [predParts]
      · simp only [hb, ite_false]
        have hd : List.dropWhile (fun t : Tok => decide (t.1 ≠ lit "]")) ((ty, tag) :: ts) =
            List.dropWhile (fun t : Tok => decide (t.1 ≠ lit "]")) ts := by
          simp [List.dropWhile_cons, hb]
        rw [hd]
        by_cases hw : ty = [] ∧ tag = []
        · obtain ⟨h1, h2⟩ := hw
          subst h1; subst h2
          rw [if_pos ⟨rfl, rfl⟩, ih sig pred f (by omega)]
          have : predParts (([], []) :: ts) = predParts ts := by
            simp [predParts, List.takeWhile_cons, hb]
          rw [this]
        · rw [if_neg hw, ih _ _ f (by omega)]
          have hne : ((ty, tag) : Tok) ≠ ([], []) := fun h => hw ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
          have : predParts ((ty, tag) :: ts) = normQ (ty, tag) :: predParts ts := by
            simp [predParts, List.takeWhile_cons, hb, hne]
          rw [this]
          cases List.dropWhile (fun t : Tok => decide (t.1 ≠ lit "]")) ts with
          | nil => rfl
          | cons _ _ =>
            simp only [normQ, List.map_cons, List.append_assoc, List.singleton_append]
            try (split <;> rfl)

theorem foldl_append_flatten (l : List S) (acc : S) : l.foldl (· ++ ·) acc = acc ++ l.flatten := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih => simp [ih]

theorem preparePredicate_eq (s : Stream) : preparePredicate s = predCompileSpec s := by
  obtain ⟨toks, err⟩ := s
  unfold preparePredicate predCompileSpec
  rw [predLoop_eq toks err [] [] _ (by simp)]
  cases List.dropWhile (fun t : Tok => decide (t.1 ≠ lit "]")) toks with
  | nil => cases err <;> rfl
  | cons _ _ =>
    simp only [List.nil_append, foldl_append_flatten]
    try rfl

/-- Type invariant: an id names one element of the tree. -/
def Consistent (root : XE) : Prop := ∀ x ∈ root.iter, ∀ y ∈ root.iter, x.id = y.id → x = y

/-- The position predicate keeps an element whose parent `p` (its `lastParent`) has it at
`index` of `p.findall(elem.tag)`, in Python's indexing; an element without a parent is dropped,
and a failing `findall` raises. -/
def idxTest (N : XNested) (root : XE) (i : Int) (e : XE) : Py Bool :=
  match lastParent root e.id with
  | none => .ok false
  | some p => match N.findall p e.tag with
    | .error x => .error x
    | .ok l => .ok (match pyIdx l i with | some x => decide (x.id = e.id) | none => false)

/-- The other predicates' tests: `[@k]` an attribute key, `[@k='v']`/`[@k!='v']` its value
(`!=` needs the attribute), `[tag]` a match of `find`, `[tag='v']` some match of `findall` whose
text is `v`, `[tag!='v']` some element `iterfind` yields before it ends whose text is not `v`
(the generator's exception is raised only if none does), `[.='v']`/`[.!='v']` the element's
own text. -/
def predSpec (N : XNested) : Sel → XE → Py Bool
  | .attrHas key, e => .ok (decide (key ∈ e.attrib.map Prod.fst))
  | .attrEq key value neg, e =>
    .ok (if neg then (match e.get key with | some a => decide (a ≠ value) | none => false)
      else decide (e.get key = some value))
  | .hasChild tag, e => match N.find e tag with
    | .ok r => .ok r.isSome
    | .error x => .error x
  | .textEq tag value neg, e =>
    if tag = [] then .ok (decide ((N.itertext e = value) ≠ neg))
    else if neg then match N.iterfind e tag with
      | .error x => .error x
      | .ok (l, err) => if l.any (fun x => decide (N.itertext x ≠ value)) then .ok true
        else match err with
          | some x => .error x
          | none => .ok false
    else match N.findall e (.str tag) with
      | .error x => .error x
      | .ok l => .ok (decide (∃ x ∈ l, N.itertext x = value))
  | _, _ => .ok false

/-- A selector `prepare_predicate` can return. -/
def IsPred : Sel → Prop
  | .attrHas _ | .attrEq _ _ _ | .hasChild _ | .textEq _ _ _ | .index _ => True
  | _ => False

theorem predSelect_isPred (sig : S) (pred : List S) (sel : Sel) (h : predSelect sig pred = .ok sel) :
    IsPred sel := by
  unfold predSelect at h
  repeat' split at h
  all_goals first
    | (cases h; trivial)
    | (simp only [reduceCtorEq] at h)
    | skip
  all_goals (repeat' split at h) <;> (try cases h) <;> trivial

theorem anyTextNe_eq (N : XNested) (value : S) (l : List XE) (err : Option PyExc) :
    anyTextNe N value (l, err) =
      if l.any (fun x => decide (N.itertext x ≠ value)) then .ok true
      else match err with
        | some x => .error x
        | none => .ok false := by
  induction l with
  | nil => cases err <;> simp [anyTextNe]
  | cons x xs ih =>
    unfold anyTextNe
    by_cases h : N.itertext x ≠ value
    · simp [h]
    · simp only [h, ite_false, ih, List.any_cons]
      simp [h]

theorem get_ne_none (e : XE) (key : S) : (e.get key ≠ none) ↔ key ∈ e.attrib.map Prod.fst := by
  unfold XE.get nsLookup
  constructor
  · intro h
    cases hf : e.attrib.find? (·.1 == key) with
    | none => rw [hf] at h; exact absurd rfl h
    | some y =>
      have hm := List.mem_of_find?_eq_some hf
      have h1 := List.find?_some hf
      simp only [beq_iff_eq] at h1
      exact List.mem_map.2 ⟨y, hm, h1⟩
  · intro h hn
    obtain ⟨y, hy, h1⟩ := List.mem_map.1 h
    rw [Option.map_eq_none_iff, List.find?_eq_none] at hn
    exact hn y hy (by simp [h1])

theorem predTest_eq (N : XNested) (sel : Sel) (hs : IsPred sel) (hi : ∀ i, sel ≠ .index i) (e : XE) :
    predTest N sel e = predSpec N sel e := by
  cases sel with
  | attrHas key =>
    simp only [predTest, predSpec]
    congr 1
    rw [decide_eq_decide]
    exact get_ne_none e key
  | attrEq key value neg =>
    cases neg <;> simp only [predTest, predSpec, Bool.false_eq_true, ite_false, ite_true]
    cases e.get key <;> rfl
  | hasChild tag =>
    simp only [predTest, predSpec]
    cases N.find e tag <;> rfl
  | textEq tag value neg =>
    cases neg
    · simp only [predTest, predSpec, Bool.false_eq_true, ite_false]
      by_cases ht : tag = []
      · simp [ht]
      · simp only [ht, ite_false]
        cases N.findall e (.str tag) with
        | error x => rfl
        | ok l =>
          simp only [Except.map]
          congr 1
          rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_iff]
          simp
    · simp only [predTest, predSpec, ite_true]
      by_cases ht : tag = []
      · simp [ht]
      · simp only [ht, ite_false]
        cases N.iterfind e tag with
        | error x => rfl
        | ok g => obtain ⟨l, err⟩ := g; exact anyTextNe_eq N value l err
  | index i => exact absurd rfl (hi i)
  | _ => exact absurd hs id

theorem icGet_append_self (c : ICache) (k : Nat × XTag) (v : Option XE) (h : icGet c k = none) :
    icGet (c ++ [(k, v)]) k = some v := by
  unfold icGet at h ⊢
  rw [List.find?_append]
  have : c.find? (·.1 == k) = none := by
    cases hf : c.find? (·.1 == k) with
    | none => rfl
    | some y => rw [hf] at h; cases h
  rw [this]; simp

theorem icGet_append_of_some (c : ICache) (k k' : Nat × XTag) (v : Option XE) (v' : Option XE)
    (h : icGet c k' = some v') : icGet (c ++ [(k, v)]) k' = some v' := by
  unfold icGet at h ⊢
  rw [List.find?_append]
  cases hf : c.find? (·.1 == k') with
  | none => rw [hf] at h; cases h
  | some y => rw [hf] at h; simpa using h

theorem icGet_append_cases (c : ICache) (k k' : Nat × XTag) (v v' : Option XE)
    (h : icGet (c ++ [(k, v)]) k' = some v') : icGet c k' = some v' ∨ (k' = k ∧ v' = v) := by
  unfold icGet at h ⊢
  rw [List.find?_append] at h
  cases hf : c.find? (·.1 == k') with
  | some y => rw [hf] at h; left; simpa using h
  | none =>
    rw [hf] at h
    right
    by_cases hk : k = k'
    · subst hk; simp at h; exact ⟨rfl, h.symm⟩
    · simp [hk] at h

theorem lastParent_mem (root : XE) (k : Nat) (p : XE) (h : lastParent root k = some p) : p ∈ root.iter := by
  unfold lastParent at h
  exact (List.mem_filter.1 (List.mem_of_getLast? h)).1

/-- The cache of the position predicate holds, for each key, `pyIdx` of a successful `findall`
on the tree element with that id. -/
def ICOk (N : XNested) (root : XE) (i : Int) (c : ICache) : Prop :=
  ∀ pid tag v, icGet c (pid, tag) = some v →
    ∃ p ∈ root.iter, p.id = pid ∧ ∃ l, N.findall p tag = .ok l ∧ v = pyIdx l i

theorem indexLoop_eq (N : XNested) (root : XE) (hc : Consistent root) (i : Int) (es : List XE)
    (c : ICache) (hok : ICOk N root i c) (err : Option PyExc) :
    thenErr (indexLoop N (buildParentMap root) i c es) err = filterSpec (idxTest N root i) es err := by
  induction es generalizing c with
  | nil => rfl
  | cons e es ih =>
    rw [filterSpec_cons]
    unfold indexLoop
    rw [pmGet_build]
    cases hp : lastParent root e.id with
    | none =>
      have hidx : idxTest N root i e = .ok false := by simp [idxTest, hp]
      rw [hidx]; exact ih c hok
    | some parent =>
      have hpm := lastParent_mem root e.id parent hp
      cases hg : icGet c (parent.id, e.tag) with
      | some v =>
        obtain ⟨p, hpi, hpid, l, hl, hv⟩ := hok parent.id e.tag v hg
        have hpe : p = parent := hc p hpi parent hpm hpid
        subst hpe hv
        have hidx : idxTest N root i e =
            .ok (match pyIdx l i with | some x => decide (x.id = e.id) | none => false) := by
          simp [idxTest, hp, hl]
        rw [hidx]
        simp only [hg]
        cases hx : pyIdx l i with
        | none => exact ih c hok
        | some x =>
          by_cases hxe : x.id = e.id
          · simp only [hxe, ite_true, decide_true]
            rw [← ih c hok]; rfl
          · simp only [hxe, ite_false, decide_false]; exact ih c hok
      | none =>
        cases hf : N.findall parent e.tag with
        | error x =>
          have hidx : idxTest N root i e = .error x := by simp [idxTest, hp, hf]
          rw [hidx]; simp only [hg, hf]; rfl
        | ok l =>
          have hidx : idxTest N root i e =
              .ok (match pyIdx l i with | some x => decide (x.id = e.id) | none => false) := by
            simp [idxTest, hp, hf]
          rw [hidx]
          have hok' : ICOk N root i (c ++ [((parent.id, e.tag), pyIdx l i)]) := by
            intro pid tag v hv
            rcases icGet_append_cases c _ _ _ _ hv with h1 | ⟨h1, h2⟩
            · exact hok pid tag v h1
            · cases h1; exact ⟨parent, hpm, rfl, l, hf, h2⟩
          simp only [hg, hf, icGet_append_self c _ _ hg]
          cases hx : pyIdx l i with
          | none => rw [hx] at hok'; exact ih _ hok'
          | some x =>
            rw [hx] at hok'
            by_cases hxe : x.id = e.id
            · simp only [hxe, ite_true, decide_true]
              rw [← ih _ hok']; rfl
            · simp only [hxe, ite_false, decide_false]; exact ih _ hok'

/-- `prepare_predicate` reads the predicate's tokens and compiles them as `predCompileSpec`
says; the step it returns yields the input elements that pass `predSpec` (or, for a position,
`idxTest`), stopping at the first test that raises, then re-raises the input's exception. A
position step leaves the root's parent map on the context. -/
def PreparePredicateExact : Prop :=
  (∀ s : Stream, preparePredicate s = predCompileSpec s) ∧
  (∀ (N : XNested) (ctx : XCtx) (i : Int) (es : List XE) (err : Option PyExc),
    CtxOk ctx → Consistent ctx.root →
    xrunSel N ctx (.index i) (es, err) =
      (filterSpec (idxTest N ctx.root i) es err,
       { root := ctx.root, parentMap := some (buildParentMap ctx.root) })) ∧
  (∀ (N : XNested) (ctx : XCtx) (sel : Sel) (es : List XE) (err : Option PyExc),
    IsPred sel → (∀ i, sel ≠ .index i) →
    xrunSel N ctx sel (es, err) = (filterSpec (predSpec N sel) es err, ctx))

theorem preparePredicate_proven : PreparePredicateExact := by
  refine ⟨preparePredicate_eq, ?_, ?_⟩
  · intro N ctx i es err hc hcons
    simp only [xrunSel, getParentMap_ok ctx hc]
    rw [indexLoop_eq N ctx.root hcons i es [] (fun _ _ _ h => by cases h) err]
  · intro N ctx sel es err hs hi
    have hf : predTest N sel = predSpec N sel := funext (predTest_eq N sel hs hi)
    cases sel with
    | attrHas k => simp only [xrunSel, hf, keepIf_filter]
    | attrEq k v n => simp only [xrunSel, hf, keepIf_filter]
    | hasChild t => simp only [xrunSel, hf, keepIf_filter]
    | textEq t v n => simp only [xrunSel, hf, keepIf_filter]
    | index i => exact absurd rfl (hi i)
    | _ => exact absurd hs id

/-! ## `xpath_tokenizer` (ElementPath.py:61-95) -/

/-- One `re.findall` match after namespace handling. A tag that is empty or starts with `{` is
kept. A tag holding `:` is `prefix:rest`, split at the first `:`, and becomes `{uri}rest` when the
dict maps the prefix, else raises `SyntaxError("prefix 'p' not found in prefix map")` (an empty or
absent dict maps nothing). Any other tag gets `{d}` in front when the dict maps `''` to a nonempty
`d`, except right after an `@` token. -/
def expandTok (ns : List (S × S)) (afterAt : Bool) (t : Tok) : Except PyExc Tok :=
  if t.2 = [] ∨ t.2.head? = some (ch '{') then .ok t
  else if ch ':' ∈ t.2 then
    match nsLookup ns (t.2.takeWhile (· ≠ ch ':')) with
    | some u => .ok (t.1, ch '{' :: u ++ ch '}' :: (t.2.dropWhile (· ≠ ch ':')).drop 1)
    | none => .error (prefixError (t.2.takeWhile (· ≠ ch ':')))
  else match nsLookup ns [] with
    | some d => if d ≠ [] ∧ afterAt = false then .ok (t.1, ch '{' :: d ++ ch '}' :: t.2) else .ok t
    | none => .ok t

/-- A generator yielding the `ok` tokens up to the first exception, which it raises. -/
def collect : List (Except PyExc Tok) → Stream
  | [] => ⟨[], none⟩
  | .error e :: _ => ⟨[], some e⟩
  | .ok t :: r => (collect r).cons t

/-- Every match, expanded, each told whether the match before it is the operator `@`. -/
def tokSpec (ns : List (S × S)) (ts : List Tok) : Stream :=
  collect ((ts.zip (false :: ts.map (fun t => t.1 == lit "@"))).map fun (t, a) => expandTok ns a t)

/-- Type of a match: an operator with an empty tag, or a tag (or whitespace) with an empty
operator. -/
theorem tokenizeF_shape (f : Nat) (s : S) : ∀ t ∈ tokenizeF f s, t.1 = [] ∨ t.2 = [] := by
  induction f generalizing s with
  | zero => intro t h; simp [tokenizeF] at h
  | succ f ih =>
    intro t h
    cases s with
    | nil => simp [tokenizeF] at h
    | cons x xs =>
      unfold tokenizeF at h
      split at h
      · rcases List.mem_cons.1 h with h | h
        · subst h; exact Or.inr rfl
        · exact ih _ t h
      · split at h
        · rcases List.mem_cons.1 h with h | h
          · subst h; exact Or.inl rfl
          · exact ih _ t h
        · split at h
          · rcases List.mem_cons.1 h with h | h
            · subst h; exact Or.inl rfl
            · exact ih _ t h
          · exact ih _ t h

theorem nsToks_eq (ns : List (S × S)) (d0 : Option S) (hd0 : nsLookup ns [] = d0) (ts : List Tok)
    (pa : Bool) (hs : ∀ t ∈ ts, t.1 = [] ∨ t.2 = []) :
    nsToks ns d0 pa ts =
      collect ((ts.zip (pa :: ts.map (fun t => t.1 == lit "@"))).map fun (t, a) => expandTok ns a t) := by
  induction ts generalizing pa with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨ty, tag⟩ := t
    have hrest : ∀ t ∈ ts, t.1 = [] ∨ t.2 = [] := fun t ht => hs t (List.mem_cons_of_mem _ ht)
    show nsToks ns d0 pa ((ty, tag) :: ts) =
      collect (expandTok ns pa (ty, tag) ::
        (ts.zip ((ty == lit "@") :: ts.map (fun t => t.1 == lit "@"))).map fun (t, a) => expandTok ns a t)
    unfold nsToks
    by_cases hc : tag ≠ [] ∧ tag.head? ≠ some (ch '{')
    · have hty : ty = [] := by
        rcases hs (ty, tag) (by simp) with h | h
        · exact h
        · exact absurd h hc.1
      have hat : (ty == lit "@") = false := by subst hty; rfl
      have hnot : ¬ (tag = [] ∨ tag.head? = some (ch '{')) := by
        rintro (h | h)
        · exact hc.1 h
        · exact hc.2 h
      rw [if_pos hc, hat]
      by_cases hcol : ch ':' ∈ tag
      · rw [if_pos hcol]
        by_cases hn : ns = []
        · subst hn
          have he : expandTok [] pa (ty, tag) = .error (prefixError (tag.takeWhile (· ≠ ch ':'))) := by
            simp [expandTok, hnot, hcol, nsLookup]
          rw [he]
          simp [splitColon, collect]
        · simp only [splitColon, hn, if_false]
          cases hl : nsLookup ns (tag.takeWhile (· ≠ ch ':')) with
          | none =>
            have he : expandTok ns pa (ty, tag) = .error (prefixError (tag.takeWhile (· ≠ ch ':'))) := by
              unfold expandTok; dsimp only; rw [if_neg hnot, if_pos hcol, hl]
            rw [he]
            simp [collect]
          | some u =>
            have he : expandTok ns pa (ty, tag) =
                .ok (ty, ch '{' :: u ++ ch '}' :: (tag.dropWhile (· ≠ ch ':')).drop 1) := by
              unfold expandTok; dsimp only; rw [if_neg hnot, if_pos hcol, hl]
            rw [he]
            simp only [collect]
            rw [ih false hrest]
      · rw [if_neg hcol]
        cases d0 with
        | none =>
          have he : expandTok ns pa (ty, tag) = .ok (ty, tag) := by
            simp [expandTok, hnot, hcol, hd0]
          rw [he]
          simp only [collect]
          rw [ih false hrest]
        | some d =>
          by_cases hdd : d ≠ [] ∧ pa = false
          · have he : expandTok ns pa (ty, tag) = .ok (ty, ch '{' :: d ++ ch '}' :: tag) := by
              simp [expandTok, hnot, hcol, hd0, hdd]
            have : (d ≠ [] ∧ (!pa) = true) := ⟨hdd.1, by simp [hdd.2]⟩
            rw [he]; dsimp only; rw [if_pos this]
            simp only [collect]
            rw [ih false hrest]
          · have he : expandTok ns pa (ty, tag) = .ok (ty, tag) := by
              have : ¬ (d ≠ [] ∧ pa = false) := hdd
              simp only [expandTok, hnot, hcol, hd0, if_false]
              rw [if_neg this]
            have : ¬ (d ≠ [] ∧ (!pa) = true) := fun h => hdd ⟨h.1, by simpa using h.2⟩
            rw [he]; dsimp only; rw [if_neg this]
            simp only [collect]
            rw [ih false hrest]
    · rw [if_neg hc]
      have hk : tag = [] ∨ tag.head? = some (ch '{') := by
        by_cases h1 : tag = []
        · exact Or.inl h1
        · exact Or.inr (Classical.byContradiction fun h2 => hc ⟨h1, h2⟩)
      have he : expandTok ns pa (ty, tag) = .ok (ty, tag) := by
        simp only [expandTok]; rw [if_pos hk]
      rw [he]
      simp only [collect]
      rw [ih (ty == lit "@") hrest]

/-- `xpath_tokenizer(pattern, namespaces)` yields `xpath_tokenizer_re.findall(pattern)` (the
mirrored regex, `tokenize`), each match expanded by `expandTok`, and raises at the first prefix
it cannot resolve, having yielded the matches before it. -/
def XpathTokenizerExact : Prop :=
  ∀ (pattern : S) (ns : List (S × S)), xpathTokenizer pattern ns = tokSpec ns (tokenize pattern)

theorem xpathTokenizer_proven : XpathTokenizerExact := by
  intro pattern ns
  unfold xpathTokenizer tokSpec
  have hd : (if ns = [] then none else nsLookup ns []) = nsLookup ns [] := by
    by_cases h : ns = [] <;> simp [h, nsLookup]
  exact nsToks_eq ns _ hd.symm _ false (tokenizeF_shape _ _)

/-! ## `iterfind` and the selector cache (ElementPath.py:355, 367-406) -/

/-- Type invariant of a namespaces dict: its keys are distinct. -/
def NodupKeys (ns : List (S × S)) : Prop := (ns.map Prod.fst).Nodup

/-- Every cache entry holds what compiling its path gives under any dict with its key. -/
def Coherent (c : XCache) : Prop :=
  ∀ k sels, (k, sels) ∈ c → ∀ ns, NodupKeys ns → cacheKey k.1 ns = k → compileSels k.1 ns = .ok (some sels)

/-- `if path[-1:] == "/": path = path + "*"`. -/
def normPath (path : S) : S := if path.getLast? = some (ch '/') then path ++ lit "*" else path

/-- `_cache` after the call: unchanged on a hit; on a miss emptied first when it holds more than
100 entries, then given the new entry only when compiling succeeds. -/
def newCache (c : XCache) (path : S) (ns : List (S × S)) : XCache :=
  match cacheGet c (cacheKey (normPath path) ns) with
  | some _ => c
  | none =>
    let c0 := if c.length > 100 then [] else c
    match compileSels (normPath path) ns with
    | .ok (some sels) => c0 ++ [(cacheKey (normPath path) ns, sels)]
    | _ => c0

theorem iterfindPath_eq (path : S) (ns : List (S × S)) :
    iterfindPath path ns = match compileSels (normPath path) ns with
      | .error e => .error e
      | .ok none => .ok .none
      | .ok (some sels) => selsOut sels := by
  have h : iterfindPath path ns =
      (if (normPath path).head? = some (ch '/') then
        .error (syntaxError (lit "cannot use absolute path on element"))
      else match (xpathTokenizer (normPath path) ns).next with
        | .error e => .error e
        | .ok none => .ok .none
        | .ok (some (t, s)) => match compileLoop (s.toks.length + 2) t s [] with
          | .error e => .error e
          | .ok sels => selsOut sels) := rfl
  rw [h]
  unfold compileSels
  by_cases hh : (normPath path).head? = some (ch '/')
  · simp only [hh, if_true]
  · simp only [hh, if_false]
    cases (xpathTokenizer (normPath path) ns).next with
    | error e => rfl
    | ok o =>
      cases o with
      | none => rfl
      | some ts =>
        obtain ⟨t, s⟩ := ts
        simp only
        cases compileLoop (s.toks.length + 2) t s [] <;> rfl

theorem nsLookup_cons (a : S × S) (t : List (S × S)) (k : S) :
    nsLookup (a :: t) k = if a.1 = k then some a.2 else nsLookup t k := by
  unfold nsLookup
  by_cases h : a.1 = k <;> simp [List.find?_cons, h]

theorem nsLookup_iff (l : List (S × S)) (h : NodupKeys l) (k v : S) :
    nsLookup l k = some v ↔ (k, v) ∈ l := by
  induction l with
  | nil => simp [nsLookup]
  | cons a t ih =>
    unfold NodupKeys at h
    rw [List.map_cons, List.nodup_cons] at h
    rw [nsLookup_cons, List.mem_cons]
    by_cases ha : a.1 = k
    · rw [if_pos ha]
      constructor
      · intro hv; left; cases hv; rw [← ha]
      · rintro (hv | hv)
        · rw [← hv]
        · exact absurd (List.mem_map.2 ⟨_, hv, ha.symm ▸ rfl⟩) (ha ▸ h.1)
    · rw [if_neg ha, ih h.2]
      constructor
      · exact Or.inr
      · rintro (hv | hv)
        · exact absurd (by rw [← hv]) ha
        · exact hv

theorem nsLookup_perm (l l' : List (S × S)) (h : NodupKeys l) (hp : l.Perm l') (k : S) :
    nsLookup l k = nsLookup l' k := by
  have h' : NodupKeys l' := (List.Perm.nodup_iff (hp.map Prod.fst)).1 h
  cases hl : nsLookup l k with
  | some v => exact ((nsLookup_iff l' h' k v).2 (hp.mem_iff.1 ((nsLookup_iff l h k v).1 hl))).symm
  | none =>
    cases hl' : nsLookup l' k with
    | none => rfl
    | some v =>
      have := (nsLookup_iff l h k v).2 (hp.mem_iff.2 ((nsLookup_iff l' h' k v).1 hl'))
      rw [hl] at this; cases this

theorem cacheKey_lookup (p : S) (ns ns' : List (S × S)) (h : NodupKeys ns) (h' : NodupKeys ns')
    (hk : cacheKey p ns' = cacheKey p ns) (k : S) : nsLookup ns' k = nsLookup ns k := by
  unfold cacheKey at hk
  simp only [Prod.mk.injEq, true_and] at hk
  by_cases h1 : ns = []
  · by_cases h2 : ns' = []
    · rw [h1, h2]
    · rw [if_pos h1, if_neg h2] at hk
      have hl : ns'.length = 0 := by
        have := congrArg List.length hk
        simp only [sortItems, List.length_mergeSort, List.length_nil] at this
        omega
      exact absurd (List.eq_nil_of_length_eq_zero hl) h2
  · by_cases h2 : ns' = []
    · rw [if_pos h2, if_neg h1] at hk
      have hl : ns.length = 0 := by
        have := congrArg List.length hk
        simp only [sortItems, List.length_mergeSort, List.length_nil] at this
        omega
      exact absurd (List.eq_nil_of_length_eq_zero hl) h1
    · rw [if_neg h1, if_neg h2] at hk
      have hp1 : (sortItems ns').Perm ns' := List.mergeSort_perm _ _
      have hp2 : (sortItems ns).Perm ns := List.mergeSort_perm _ _
      have hp : ns'.Perm ns := hp1.symm.trans (by rw [hk]; exact hp2)
      exact nsLookup_perm ns' ns h' hp k

theorem compileSels_congr (p : S) (ns ns' : List (S × S)) (hl : ∀ k, nsLookup ns' k = nsLookup ns k) :
    compileSels p ns' = compileSels p ns := by
  have he : expandTok ns' = expandTok ns := by
    funext a t
    unfold expandTok
    simp only [hl]
  have ht : xpathTokenizer p ns' = xpathTokenizer p ns := by
    rw [xpathTokenizer_proven, xpathTokenizer_proven]
    unfold tokSpec
    rw [he]
  unfold compileSels
  rw [ht]

theorem cacheGet_mem (c : XCache) (k : CKey) (v : List (Option Sel)) (h : cacheGet c k = some v) :
    (k, v) ∈ c := by
  unfold cacheGet at h
  cases hf : c.find? (·.1 == k) with
  | none => rw [hf] at h; cases h
  | some y =>
    rw [hf] at h
    simp only [Option.map_some, Option.some.injEq] at h
    have h1 := List.find?_some hf
    simp only [beq_iff_eq] at h1
    have hm := List.mem_of_find?_eq_some hf
    rw [← h1, ← h]
    exact hm

/-- `iterfind(elem, path, namespaces)` with a cache that holds compiled selectors: it returns
exactly what compiling `path` returns (the cache is transparent), runs the selectors over
`[elem]` with a fresh `_SelectorContext(elem)`, and leaves `_cache` as `newCache` says, again a
coherent cache. -/
def IterfindExact : Prop :=
  ∀ (c : XCache) (path : S) (ns : List (S × S)), Coherent c → NodupKeys ns →
    iterfindCached c path ns = (iterfindPath path ns, newCache c path ns) ∧
    Coherent (newCache c path ns) ∧
    ∀ (fuel : Nat) (K : EKind) (elem : XE),
      xIterfind fuel K c elem path ns =
        (match iterfindPath path ns with
         | .error e => .err e
         | .ok .none => .none
         | .ok (.gen sels) => .gen (xrunSels (nestedOf K (fun e p => epRun fuel K e p []))
             (selectorContext elem) sels ([elem], none)),
         newCache c path ns)

theorem iterfindCached_eq (c : XCache) (path : S) (ns : List (S × S)) (hc : Coherent c)
    (hn : NodupKeys ns) : iterfindCached c path ns = (iterfindPath path ns, newCache c path ns) := by
  have hnorm : (if path.getLast? = some (ch '/') then path ++ lit "*" else path) = normPath path := rfl
  unfold iterfindCached newCache
  rw [hnorm, iterfindPath_eq]
  dsimp only
  cases hg : cacheGet c (cacheKey (normPath path) ns) with
  | some sels =>
    have hm := cacheGet_mem c _ sels hg
    have : compileSels (normPath path) ns = .ok (some sels) := hc _ sels hm ns hn rfl
    rw [this]
  | none =>
    cases compileSels (normPath path) ns with
    | error e => rfl
    | ok o => cases o <;> rfl

theorem iterfind_proven : IterfindExact := by
  intro c path ns hc hn
  have h1 := iterfindCached_eq c path ns hc hn
  refine ⟨h1, ?_, ?_⟩
  · unfold newCache
    cases hg : cacheGet c (cacheKey (normPath path) ns) with
    | some _ => exact hc
    | none =>
      simp only [hg]
      have hc0 : Coherent (if c.length > 100 then [] else c) := by
        by_cases hl : c.length > 100
        · rw [if_pos hl]; intro k sels hm; cases hm
        · rw [if_neg hl]; exact hc
      cases hcs : compileSels (normPath path) ns with
      | error e => exact hc0
      | ok o =>
        cases o with
        | none => exact hc0
        | some sels =>
          intro k s hm ns' hn' hk
          rcases List.mem_append.1 hm with hm | hm
          · exact hc0 k s hm ns' hn' hk
          · simp only [List.mem_singleton, Prod.mk.injEq] at hm
            obtain ⟨rfl, rfl⟩ := hm
            have hk' : cacheKey (normPath path) ns' = cacheKey (normPath path) ns := hk
            show compileSels (normPath path) ns' = _
            rw [compileSels_congr _ ns ns' (cacheKey_lookup _ ns ns' hn hn' hk'), hcs]
  · intro fuel K elem
    unfold xIterfind
    rw [h1]
    cases iterfindPath path ns with
    | error e => rfl
    | ok o => cases o <;> rfl

/-! ## `find`, `findall`, `findtext` (ElementPath.py:411-430) -/

/-- The run of a compiled path on `elem`, consumed: what it yields and how it ends. -/
def runPath (fuel : Nat) (K : EKind) (elem : XE) (sels : List Sel) : XGen :=
  xrunSels (nestedOf K (fun e p => epRun fuel K e p [])) (selectorContext elem) sels ([elem], none)

/-- `findall` returns every element the run yields, or raises what the run raises (after
yielding some or none), or what compiling raises; for a path with no tokens, `list(None)` raises
`TypeError`. The cache ends as in `IterfindExact`. -/
def FindallExact : Prop :=
  ∀ (fuel : Nat) (K : EKind) (c : XCache) (elem : XE) (path : S) (ns : List (S × S)),
    Coherent c → NodupKeys ns →
    xFindall fuel K c elem path ns =
      (match iterfindPath path ns with
       | .error e => .error e
       | .ok .none => .error (.typeError "'NoneType' object is not iterable")
       | .ok (.gen sels) => match (runPath fuel K elem sels).2 with
         | some x => .error x
         | none => .ok (runPath fuel K elem sels).1,
       newCache c path ns)

theorem findall_proven : FindallExact := by
  intro fuel K c elem path ns hc hn
  have := (iterfind_proven c path ns hc hn).2.2 fuel K elem
  unfold xFindall
  rw [this]
  simp only
  cases iterfindPath path ns with
  | error e => rfl
  | ok o =>
    cases o with
    | none => rfl
    | gen sels =>
      simp only [epFindall, runPath]
      generalize xrunSels (nestedOf K fun e p => epRun fuel K e p []) (selectorContext elem) sels ([elem], none) = g
      obtain ⟨es, err⟩ := g
      cases err <;> rfl

/-- `find` returns the first element the run yields, even when the run would raise later;
`None` when it yields nothing and ends; the run's exception when it raises before yielding; and
`TypeError` for a path with no tokens (`next(None, None)`). -/
def FindExact : Prop :=
  ∀ (fuel : Nat) (K : EKind) (c : XCache) (elem : XE) (path : S) (ns : List (S × S)),
    Coherent c → NodupKeys ns →
    xFind fuel K c elem path ns =
      (match iterfindPath path ns with
       | .error e => .error e
       | .ok .none => .error (.typeError "'NoneType' object is not an iterator")
       | .ok (.gen sels) => match (runPath fuel K elem sels).1.head?, (runPath fuel K elem sels).2 with
         | some e, _ => .ok (some e)
         | none, some x => .error x
         | none, none => .ok none,
       newCache c path ns)

theorem find_proven : FindExact := by
  intro fuel K c elem path ns hc hn
  have := (iterfind_proven c path ns hc hn).2.2 fuel K elem
  unfold xFind
  rw [this]
  simp only
  cases iterfindPath path ns with
  | error e => rfl
  | ok o =>
    cases o with
    | none => rfl
    | gen sels =>
      simp only [epFind, runPath]
      generalize xrunSels (nestedOf K fun e p => epRun fuel K e p []) (selectorContext elem) sels ([elem], none) = g
      obtain ⟨es, err⟩ := g
      cases es <;> cases err <;> rfl

/-- `findtext` returns the first yielded element's text, `""` when its text is `None` (not
`default`), `default` when the run yields nothing and ends; exceptions as in `find`. -/
def FindtextExact : Prop :=
  ∀ (fuel : Nat) (K : EKind) (c : XCache) (elem : XE) (path : S) (dflt : Option S) (ns : List (S × S)),
    Coherent c → NodupKeys ns →
    xFindtext fuel K c elem path dflt ns =
      (match iterfindPath path ns with
       | .error e => .error e
       | .ok .none => .error (.typeError "'NoneType' object is not an iterator")
       | .ok (.gen sels) => match (runPath fuel K elem sels).1.head?, (runPath fuel K elem sels).2 with
         | some e, _ => .ok (some (e.text.getD []))
         | none, some x => .error x
         | none, none => .ok dflt,
       newCache c path ns)

theorem findtext_proven : FindtextExact := by
  intro fuel K c elem path dflt ns hc hn
  have := (iterfind_proven c path ns hc hn).2.2 fuel K elem
  unfold xFindtext
  rw [this]
  simp only
  cases iterfindPath path ns with
  | error e => rfl
  | ok o =>
    cases o with
    | none => rfl
    | gen sels =>
      simp only [epFindtext, runPath]
      generalize xrunSels (nestedOf K fun e p => epRun fuel K e p []) (selectorContext elem) sels ([elem], none) = g
      obtain ⟨es, err⟩ := g
      cases es with
      | nil => cases err <;> rfl
      | cons e es =>
        cases e with
        | mk i t x y a k => cases x <;> rfl

/-! ## Position predicates over trees holding comments (finding) -/

/-- A position predicate `*[1]` selects among siblings and never raises on a well-formed tree
(acyclic, ids naming one element), for C elements and for the Python twin's elements alike.
Refuted: `prepare_predicate` calls `parent.findall(elem.tag)` (ElementPath.py:336), and for a
Comment or ProcessingInstruction child that tag is the factory function, so `iterfind` raises
`TypeError` at `path[-1:]` (:369); C `checkpath` sends a non-str path to ElementPath too. -/
def PositionNoRaise : Prop :=
  ∀ (fuel : Nat) (K : EKind) (t : XE), (∀ e ∈ t.iter, NoSelf e) → Consistent t →
    isErr (xFindall fuel K [] t (lit "*[1]") []).1 = false

/-- `<r><a/><!-- note --><b/></r>` as `TreeBuilder(insert_comments=True)` builds it. -/
def commentTree : XE :=
  .mk 0 (.str (lit "r")) none none []
    [.mk 1 (.str (lit "a")) none none [] [], .mk 2 (.fn 0) (some (lit " note ")) none [] [],
     .mk 3 (.str (lit "b")) none none [] []]

theorem commentTree_noSelf : ∀ e ∈ commentTree.iter, NoSelf e := by
  show ∀ e ∈ commentTree.iter, ∀ d ∈ e.iter.tail, d.id ≠ e.id
  decide +kernel

theorem commentTree_consistent : Consistent commentTree := by
  show ∀ x ∈ commentTree.iter, ∀ y ∈ commentTree.iter, x.id = y.id → x = y
  decide +kernel

theorem commentTree_findall :
    (xFindall 5 .c [] commentTree (lit "*[1]") []).1 =
        .error (.typeError "'function' object is not subscriptable") ∧
      (xFindall 5 .py [] commentTree (lit "*[1]") []).1 =
        .error (.typeError "'function' object is not subscriptable") := by
  decide +kernel

theorem positionNoRaise_refuted : ¬PositionNoRaise := by
  intro h
  have := h 5 .c commentTree commentTree_noSelf commentTree_consistent
  rw [commentTree_findall.1] at this
  cases this


end PyLean.TextLibs.Etree
