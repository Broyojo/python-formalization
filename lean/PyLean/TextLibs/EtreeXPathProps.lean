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

end PyLean.TextLibs.Etree
