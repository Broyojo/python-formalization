import PyLean.PyGrammar.AstLib.Visit
import PyLean.PyGrammar.AstLib.IterProps

/-!
# What `NodeVisitor.visit`, `NodeVisitor.generic_visit` and `NodeTransformer.generic_visit` do

For every visitor, heap and node. `iter_fields` enters through its own statement
(`ifStepSpec`, `IterFieldsSpec`): each field is read when the loop reaches it, on the heap the
visits of the earlier fields left.
-/

namespace PyLean.PyGrammar.AstLib

open PyLean PyLean.PyGrammar.Lexer.TokPy

theorem ifNext_spec (h : Heap) (g : IFGen) :
    ifNext h g = match g with
      | .fresh n => (match h.fieldsOf n with
        | .error e => .error e
        | .ok fs => ifStepSpec h n fs)
      | .run n fs => ifStepSpec h n fs := by
  cases g with
  | fresh n => exact (iterFieldsSpec_proven h n []).1
  | run n fs => exact (iterFieldsSpec_proven h n fs).2

/-- `NodeVisitor.visit(self, node)`, `Lib/ast.py:538-542`: the method named `'visit_' +
type(node).__name__` is looked up on the visitor; when it is absent or its lookup raises an
`AttributeError` (a subclass too), `self.generic_visit` is called instead, and any other exception
of the lookup propagates; a found method is called with `node` and its result is returned: an
object, `None`, its exception, or what `generic_visit(node)` returns (or an object after it). -/
def VisitSpec : Prop :=
  ∀ (f : Nat) (V : Visitor) (h : Heap) (n : Ref),
    visit (f + 1) V h n =
      (match V.meths.lookup ("visit_" ++ h.tpName n) with
       | none => genericVisit f V h n
       | some (.raises e) => if e.isa "AttributeError" then genericVisit f V h n else .error e
       | some (.found b) =>
         match f, b with
         | 0, _ => .error fuelExn
         | _ + 1, .ret r => .ok (h, some r)
         | _ + 1, .retNone => .ok (h, none)
         | _ + 1, .raise e => .error e
         | g + 1, .generic => genericVisit g V h n
         | g + 1, .genericThen r => (genericVisit g V h n).map fun p => (p.1, some r))

theorem visitSpec_proven : VisitSpec := by
  intro f V h n
  simp only [visit, Visitor.lookup, className]
  cases V.meths.lookup ("visit_" ++ h.tpName n) with
  | none => rfl
  | some m =>
    cases m with
    | raises e => by_cases ha : e.isa "AttributeError" = true <;> simp [ha]
    | found b =>
      cases f with
      | zero => cases b <;> simp [callB]
      | succ g =>
        cases b <;> simp [callB, bind, Except.bind, pure, Except.pure, Except.map] <;>
          (cases genericVisit g V h n <;> rfl)

/-- `NodeVisitor.generic_visit(self, node)`, `Lib/ast.py:544-552`, which returns `None`. For each
field `iter_fields` yields (one `next()` at a time, on the heap as the visits so far left it): a
`list` value is walked by index, reading the list as it is at each step, and each node item is
visited; a node value is visited; anything else is skipped. The first exception (from `_fields`,
a getter, or a visit) propagates. -/
def NodeVisitorGenericSpec : Prop :=
  (∀ (f : Nat) (V : Visitor) (h : Heap) (n : Ref), V.transformer = false →
    genericVisit (f + 1) V h n = (nvFields f V h (.fresh n)).map fun h => (h, none)) ∧
  (∀ (f : Nat) (V : Visitor) (h : Heap) (g : IFGen),
    nvFields (f + 1) V h g =
      match ((match g with
        | .fresh n => (match h.fieldsOf n with
          | .error e => .error e
          | .ok fs => ifStepSpec h n fs)
        | .run n fs => ifStepSpec h n fs) : Except Exn (Option ((String × Ref) × IFGen))) with
      | .error e => .error e
      | .ok none => .ok h
      | .ok (some ((_, v), g')) =>
        if h.isList v then (nvList f V h v 0).bind fun h => nvFields f V h g'
        else if h.isAst v then (visit f V h v).bind fun p => nvFields f V p.1 g'
        else nvFields f V h g') ∧
  (∀ (f : Nat) (V : Visitor) (h : Heap) (l : Ref) (i : Nat),
    nvList (f + 1) V h l i =
      match (listItems h l)[i]? with
      | none => .ok h
      | some x =>
        if h.isAst x then (visit f V h x).bind fun p => nvList f V p.1 l (i + 1)
        else nvList f V h l (i + 1))

theorem nodeVisitorGenericSpec_proven : NodeVisitorGenericSpec := by
  refine ⟨?_, ?_, ?_⟩
  · intro f V h n ht
    simp only [genericVisit, ht, Bool.false_eq_true, ite_false, bind, Except.bind, pure,
      Except.pure, Except.map]
  · intro f V h g
    rw [nvFields, ifNext_spec]
    rfl
  · intro f V h l i
    rw [nvList]
    rfl

/-- `NodeTransformer.generic_visit(self, node)`, `Lib/ast.py:591-611`, which returns `node`. For each
field `iter_fields` yields: a `list` value is rebuilt by index over the live list (`ntList`) and
then assigned in place (`old_value[:] = new_values`, the same list object); a node value is
visited, and the field is deleted when the visit returns `None` (`delattr`) and set to the result
otherwise (`setattr`), each of which can raise; anything else is left. In the list, a non-node item
is kept, a node item is visited and dropped on `None`, kept as the result when that is a node, and
replaced by the items of the result otherwise (`list.extend`: a `str` gives its characters, a
`dict` its keys, a non-iterable a `TypeError`). -/
def NodeTransformerGenericSpec : Prop :=
  (∀ (f : Nat) (V : Visitor) (h : Heap) (n : Ref), V.transformer = true →
    genericVisit (f + 1) V h n = (ntFields f V h n (.fresh n)).map fun h => (h, some n)) ∧
  (∀ (f : Nat) (V : Visitor) (h : Heap) (n : Ref) (g : IFGen),
    ntFields (f + 1) V h n g =
      match ifNext h g with
      | .error e => .error e
      | .ok none => .ok h
      | .ok (some ((field, old), g')) =>
        if h.isList old then
          (ntList f V h old 0 []).bind fun p => ntFields f V (p.1.set old (.list p.2)) n g'
        else if h.isAst old then
          (visit f V h old).bind fun p =>
            (match p.2 with
             | some r => if p.1.isNone r then p.1.delattr n field else p.1.setattr n field r
             | none => p.1.delattr n field).bind fun h => ntFields f V h n g'
        else ntFields f V h n g') ∧
  (∀ (f : Nat) (V : Visitor) (h : Heap) (l : Ref) (i : Nat) (acc : List Ref),
    ntList (f + 1) V h l i acc =
      match (listItems h l)[i]? with
      | none => .ok (h, acc)
      | some x =>
        if !h.isAst x then ntList f V h l (i + 1) (acc ++ [x])
        else (visit f V h x).bind fun p =>
          match p.2 with
          | none => ntList f V p.1 l (i + 1) acc
          | some r =>
            if p.1.isNone r then ntList f V p.1 l (i + 1) acc
            else if p.1.isAst r then ntList f V p.1 l (i + 1) (acc ++ [r])
            else (iterItems p.1 r).bind fun q => ntList f V q.1 l (i + 1) (acc ++ q.2))

theorem nodeTransformerGenericSpec_proven : NodeTransformerGenericSpec := by
  refine ⟨?_, ?_, ?_⟩
  · intro f V h n ht
    simp only [genericVisit, ht, ite_true, bind, Except.bind, pure, Except.pure, Except.map]
  · intro f V h n g
    rw [ntFields]
    cases ifNext h g with
    | error e => rfl
    | ok o =>
      cases o with
      | none => rfl
      | some p =>
        obtain ⟨⟨field, old⟩, g'⟩ := p
        simp only [setItems]
        by_cases hl : h.isList old = true
        · simp only [hl, ite_true]; rfl
        · simp only [hl, Bool.false_eq_true, ite_false]
          by_cases ha : h.isAst old = true
          · simp only [ha, ite_true, bind, Except.bind]
            cases visit f V h old with
            | error e => rfl
            | ok p =>
              obtain ⟨h', r⟩ := p
              cases r with
              | none => simp [isNoneR]
              | some r => by_cases hn : h'.isNone r = true <;> simp [isNoneR, hn]
          · simp only [ha, Bool.false_eq_true, ite_false]
  · intro f V h l i acc
    rw [ntList]
    cases (listItems h l)[i]? with
    | none => rfl
    | some x =>
      by_cases ha : h.isAst x = true
      · simp only [ha, ite_true, Bool.not_true, Bool.false_eq_true, ite_false, bind, Except.bind]
        cases visit f V h x with
        | error e => rfl
        | ok p =>
          obtain ⟨h', r⟩ := p
          cases r with
          | none => rfl
          | some r =>
            by_cases hn : h'.isNone r = true
            · simp [hn]
            · by_cases hr : h'.isAst r = true
              · simp [hn, hr]
              · simp only [hn, hr, Bool.false_eq_true, ite_false, Bool.not_false, ite_true]
      · simp [ha]

end PyLean.PyGrammar.AstLib
