import PyLean.PyGrammar.AstLib.Loc
import PyLean.PyGrammar.AstLib.IterProps

/-!
# What `copy_location`, `fix_missing_locations` and `increment_lineno` do, for every heap

The double reads of the source (`getattr` with a default, then `hasattr`; `hasattr`, then
`node.lineno`) collapse because a getter has no side effects: the statements say what happens in
terms of one `getattr` per attribute.
-/

namespace PyLean.PyGrammar.AstLib

open PyLean PyLean.PyGrammar.Lexer.TokPy

/-! ## `copy_location` -/

/-- One name of `copy_location`'s loop: it needs `attr` in `old_node._attributes` and then in
`new_node._attributes` (each read can raise); a value that is not `None` is copied; a `None`
value (an attribute set to `None`, or a class default of `None`) is copied only for `end_lineno`
and `end_col_offset`; an absent attribute is never copied; a getter's other exception propagates,
and so does the setter's. -/
def copyLocStepSpec (h : Heap) (new old : Ref) (attr : String) : Except Exn Heap :=
  match h.attributesOf old with
  | .error e => .error e
  | .ok oa =>
    if !oa.contains attr then .ok h else
    match h.attributesOf new with
    | .error e => .error e
    | .ok na =>
      if !na.contains attr then .ok h else
      match h.getattr old attr with
      | .ok v =>
        if !h.isNone v || "end_".isPrefixOf attr then h.setattr new attr v else .ok h
      | .error e => if e.isa "AttributeError" then .ok h else .error e

theorem copyLocStep_spec (h : Heap) (new old : Ref) (attr : String) :
    copyLocStep h new old attr = copyLocStepSpec h new old attr := by
  unfold copyLocStep copyLocStepSpec
  cases ho : h.attributesOf old with
  | error e => rfl
  | ok oa =>
    simp only [bind, Except.bind]
    by_cases hc : oa.contains attr = true
    · simp only [hc, Bool.not_true, Bool.false_eq_true, ite_false]
      cases hn : h.attributesOf new with
      | error e => rfl
      | ok na =>
        simp only
        by_cases hc2 : na.contains attr = true
        · simp only [hc2, Bool.not_true, Bool.false_eq_true, ite_false, Heap.getattrD, Heap.hasattr]
          cases hg : h.getattr old attr with
          | ok v =>
            by_cases hv : h.isNone v = true
            · simp [noneOr, hv, pure, Except.pure]
              split <;> simp_all
            · simp only [Bool.not_eq_true] at hv
              simp [noneOr, hv, pure, Except.pure]
          | error e =>
            by_cases ha : e.isa "AttributeError" = true
            · simp [ha, noneOr, pure, Except.pure]
            · simp only [Bool.not_eq_true] at ha
              simp [ha]
        · simp at hc2
          simp [hc2, pure, Except.pure]
    · simp at hc
      simp [hc, pure, Except.pure]

/-- `copy_location(new_node, old_node)`, `Lib/ast.py:229-243`: the four names in the order
`lineno`, `col_offset`, `end_lineno`, `end_col_offset`, each by `copyLocStepSpec` on the heap the
previous one left (the first exception ends it), and then `new_node` itself. -/
def CopyLocationSpec : Prop :=
  ∀ (h : Heap) (new old : Ref),
    copyLocation h new old =
      (do
        let h ← copyLocStepSpec h new old "lineno"
        let h ← copyLocStepSpec h new old "col_offset"
        let h ← copyLocStepSpec h new old "end_lineno"
        let h ← copyLocStepSpec h new old "end_col_offset"
        return (h, new))

theorem copyLocationSpec_proven : CopyLocationSpec := by
  intro h new old
  simp only [copyLocation, locAttrs, copyLocLoop, copyLocStep_spec]
  cases copyLocStepSpec h new old "lineno" with
  | error e => rfl
  | ok h1 =>
    simp only [bind, Except.bind]
    cases copyLocStepSpec h1 new old "col_offset" with
    | error e => rfl
    | ok h2 =>
      simp only
      cases copyLocStepSpec h2 new old "end_lineno" with
      | error e => rfl
      | ok h3 =>
        simp only
        cases copyLocStepSpec h3 new old "end_col_offset" <;> rfl

/-! ## `fix_missing_locations` -/

/-- `lineno` and `col_offset` in `_fix`: not in `_attributes`, nothing; present, the node's value
is handed down; absent (`AttributeError`), the parent's is set and handed down. -/
def fixHasSpec (h : Heap) (n : Ref) (name : String) (cur : Ref) : Except Exn (Heap × Ref) :=
  match h.attributesOf n with
  | .error e => .error e
  | .ok as =>
    if !as.contains name then .ok (h, cur) else
    match h.getattr n name with
    | .ok v => .ok (h, v)
    | .error e =>
      if e.isa "AttributeError" then (h.setattr n name cur).map fun h => (h, cur) else .error e

/-- `end_lineno` and `end_col_offset` in `_fix`: as `fixHasSpec`, but a `None` value (set, or the
class default) is replaced too. -/
def fixNoneSpec (h : Heap) (n : Ref) (name : String) (cur : Ref) : Except Exn (Heap × Ref) :=
  match h.attributesOf n with
  | .error e => .error e
  | .ok as =>
    if !as.contains name then .ok (h, cur) else
    match h.getattr n name with
    | .ok v => if h.isNone v then (h.setattr n name cur).map fun h => (h, cur) else .ok (h, v)
    | .error e =>
      if e.isa "AttributeError" then (h.setattr n name cur).map fun h => (h, cur) else .error e

theorem fixHas_spec (h : Heap) (n : Ref) (name : String) (cur : Ref) :
    fixHas h n name cur = fixHasSpec h n name cur := by
  unfold fixHas fixHasSpec
  cases h.attributesOf n with
  | error e => rfl
  | ok as =>
    simp only [bind, Except.bind]
    by_cases hc : as.contains name = true
    · simp only [hc, Bool.not_true, Bool.false_eq_true, ite_false, Heap.hasattr]
      cases hg : h.getattr n name with
      | ok v => simp [pure, Except.pure]
      | error e =>
        by_cases ha : e.isa "AttributeError" = true
        · simp only [ha, ite_true, Bool.not_false]
          cases h.setattr n name cur <;> rfl
        · simp only [Bool.not_eq_true] at ha; simp [ha]
    · simp at hc; simp [hc, pure, Except.pure]

theorem fixNone_spec (h : Heap) (n : Ref) (name : String) (cur : Ref) :
    fixNone h n name cur = fixNoneSpec h n name cur := by
  unfold fixNone fixNoneSpec
  cases h.attributesOf n with
  | error e => rfl
  | ok as =>
    simp only [bind, Except.bind]
    by_cases hc : as.contains name = true
    · simp only [hc, Bool.not_true, Bool.false_eq_true, ite_false, Heap.getattrD]
      cases hg : h.getattr n name with
      | ok v =>
        by_cases hv : h.isNone v = true
        · simp only [noneOr, hv, ite_true]; cases h.setattr n name cur <;> rfl
        · simp only [Bool.not_eq_true] at hv; simp [noneOr, hv, hg, pure, Except.pure]
      | error e =>
        by_cases ha : e.isa "AttributeError" = true
        · simp only [ha, ite_true, noneOr]; cases h.setattr n name cur <;> rfl
        · simp only [Bool.not_eq_true] at ha; simp [ha]
    · simp at hc; simp [hc, pure, Except.pure]

/-- `fix_missing_locations(node)`, `Lib/ast.py:246-278`. `_fix` on a node runs, in order, the
`lineno`, `end_lineno`, `col_offset`, `end_col_offset` steps (`fixHasSpec`, `fixNoneSpec`), each
on the heap the last one left, and then `_fix`es each child that `iter_child_nodes` yields, one
`next()` at a time on the heap as the previous child's `_fix` left it, with the values this node
handed down (siblings do not see each other's). The top call starts from new `int`s `1, 0, 1, 0`
and returns `node` itself. -/
def FixMissingSpec : Prop :=
  (∀ (f : Nat) (h : Heap) (n : Ref) (L : Locs),
    fixNode (f + 1) h n L =
      (do
        let (h, lineno) ← fixHasSpec h n "lineno" L.lineno
        let (h, endLineno) ← fixNoneSpec h n "end_lineno" L.endLineno
        let (h, col) ← fixHasSpec h n "col_offset" L.col
        let (h, endCol) ← fixNoneSpec h n "end_col_offset" L.endCol
        fixKids f h (.fresh n) { lineno, col, endLineno, endCol })) ∧
  (∀ (f : Nat) (h : Heap) (g : ICGen) (L : Locs),
    fixKids (f + 1) h g L =
      match icNext h g with
      | .error e => .error e
      | .ok none => .ok h
      | .ok (some (c, g')) => do fixKids f (← fixNode f h c L) g' L) ∧
  (∀ (f : Nat) (h : Heap) (n : Ref),
    fixMissing f h n =
      let h1 := h.alloc (.int 1); let h2 := h1.1.alloc (.int 0)
      let h3 := h2.1.alloc (.int 1); let h4 := h3.1.alloc (.int 0)
      (fixNode f h4.1 n ⟨h1.2, h2.2, h3.2, h4.2⟩).map fun h => (h, n))

theorem fixMissingSpec_proven : FixMissingSpec := by
  refine ⟨?_, ?_, ?_⟩
  · intro f h n L
    simp only [fixNode, fixOwn, fixHas_spec, fixNone_spec]
    cases fixHasSpec h n "lineno" L.lineno with
    | error e => rfl
    | ok p1 =>
      simp only [bind, Except.bind]
      cases fixNoneSpec p1.1 n "end_lineno" L.endLineno with
      | error e => rfl
      | ok p2 =>
        simp only
        cases fixHasSpec p2.1 n "col_offset" L.col with
        | error e => rfl
        | ok p3 =>
          simp only
          cases fixNoneSpec p3.1 n "end_col_offset" L.endCol with
          | error e => rfl
          | ok p4 => rfl
  · intro f h g L
    simp only [fixKids]
    rfl
  · intro f h n
    simp only [fixMissing, bind, Except.bind, pure, Except.pure, Except.map]

/-! ## `increment_lineno` -/

/-- `child.<name> = getattr(child, name, 0) + n`: the value or a new `0`, `pyAdd`, `setattr`. -/
def bumpSpec (h : Heap) (c : Ref) (name : String) (n : Ref) : Except Exn Heap :=
  match h.getattr c name with
  | .ok v => do let (h, s) ← pyAdd h v n; h.setattr c name s
  | .error e =>
    if e.isa "AttributeError" then do
      let (h, z) := h.alloc (.int 0)
      let (h, s) ← pyAdd h z n
      h.setattr c name s
    else .error e

theorem bumpAttr_spec (h : Heap) (c : Ref) (name : String) (n : Ref) :
    bumpAttr h c name n = bumpSpec h c name n := by
  unfold bumpAttr bumpSpec Heap.getattrD
  cases h.getattr c name with
  | ok v => rfl
  | error e =>
    by_cases ha : e.isa "AttributeError" = true
    · simp [ha, bind, Except.bind, pure, Except.pure]
    · simp only [Bool.not_eq_true] at ha; simp [ha, bind, Except.bind]

/-- The body for one node, `Lib/ast.py:288-300`: a `TypeIgnore` gets only `lineno` bumped (its
field); any other object needs `_attributes` (read twice): `lineno` is bumped when listed (an absent
one counts as `0`), then `end_lineno`, when listed, is bumped unless it is `None` (absent counts as
`0`, so it is set to `n`). -/
def incrStepSpec (h : Heap) (c n : Ref) : Except Exn Heap :=
  if h.isa c "TypeIgnore" then bumpSpec h c "lineno" n else do
  let h ← if (← h.attributesOf c).contains "lineno" then bumpSpec h c "lineno" n else pure h
  if !(← h.attributesOf c).contains "end_lineno" then return h
  match h.getattr c "end_lineno" with
  | .ok v => if h.isNone v then return h else do let (h, s) ← pyAdd h v n; h.setattr c "end_lineno" s
  | .error e =>
    if e.isa "AttributeError" then do
      let (h, z) := h.alloc (.int 0)
      let (h, s) ← pyAdd h z n
      h.setattr c "end_lineno" s
    else .error e

theorem incrStep_spec (h : Heap) (c n : Ref) : incrStep h c n = incrStepSpec h c n := by
  unfold incrStep incrStepSpec
  by_cases ht : h.isa c "TypeIgnore" = true
  · simp [ht, bumpAttr_spec, pure, Except.pure, bind, Except.bind]
  · simp only [ht, Bool.false_eq_true, ite_false, bumpAttr_spec]
    cases ha : h.attributesOf c with
    | error e => rfl
    | ok as =>
      simp only [bind, Except.bind]
      split
      · cases hb : bumpSpec h c "lineno" n with
        | error e => rfl
        | ok h1 =>
          simp only
          cases h1.attributesOf c with
          | error e => rfl
          | ok as' =>
            simp only
            split
            · rfl
            · simp only [Heap.getattrD]
              cases hg : h1.getattr c "end_lineno" with
              | ok v => simp [pure, Except.pure]
              | error e =>
                by_cases hx : e.isa "AttributeError" = true
                · simp [hx, Heap.isNone, Heap.alloc, Heap.get]
                · simp only [Bool.not_eq_true] at hx; simp [hx]
      · simp only [pure, Except.pure]
        cases h.attributesOf c with
        | error e => rfl
        | ok as' =>
          simp only
          split
          · rfl
          · simp only [Heap.getattrD]
            cases hg : h.getattr c "end_lineno" with
            | ok v => simp [pure, Except.pure]
            | error e =>
              by_cases hx : e.isa "AttributeError" = true
              · simp [hx, Heap.isNone, Heap.alloc, Heap.get]
              · simp only [Bool.not_eq_true] at hx; simp [hx]

/-- `increment_lineno(node, n)`, `Lib/ast.py:281-301`: `walk(node)`'s `next()` (`WalkStep`) on the
heap the last body left, the body `incrStepSpec` for each node it yields, and then `node` itself. A
node reached twice (shared) is bumped twice. -/
def IncrementLinenoSpec : Prop :=
  (∀ (f : Nat) (h : Heap) (q : List Ref) (n : Ref),
    incrLoop (f + 1) h q n =
      match walkNext h q with
      | .error e => .error e
      | .ok none => .ok h
      | .ok (some (c, q')) => do incrLoop f (← incrStepSpec h c n) q' n) ∧
  (∀ (f : Nat) (h : Heap) (node n : Ref),
    incrementLineno f h node n = (incrLoop f h [node] n).map fun h => (h, node))

theorem incrementLinenoSpec_proven : IncrementLinenoSpec := by
  refine ⟨?_, ?_⟩
  · intro f h q n
    rw [incrLoop]
    cases walkNext h q with
    | error e => rfl
    | ok o =>
      cases o with
      | none => rfl
      | some p =>
        obtain ⟨c, q'⟩ := p
        simp only [incrStep_spec]
  · intro f h node n
    simp only [incrementLineno, bind, Except.bind, pure, Except.pure, Except.map]

end PyLean.PyGrammar.AstLib
