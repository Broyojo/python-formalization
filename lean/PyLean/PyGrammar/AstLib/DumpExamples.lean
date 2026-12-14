import PyLean.PyGrammar.AstLib.DumpProps

/-!
# `dump` on concrete trees, and the `_field_types` refutation (run on CPython 3.15.2 first)

`dump(Constant(1))` is `Constant(value=1)` (`kind` is `None` with a `None` class default),
positional `Constant(1)`; for `class MyNode(ast.AST): _fields = ('items', 'name')` with
`items=[]`, `name='x'`, `dump(n, show_empty=True)` is `MyNode(items=[], name='x')`, and the default
`dump(n)` raises `AttributeError("type object 'MyNode' has no attribute '_field_types'")`: the
`value == []` branch reads `cls._field_types`, which a user subclass of `AST` does not have
(python/cpython#135797).
-/

namespace PyLean.PyGrammar.AstLib

open PyLean PyLean.PyGrammar.Lexer.TokPy

attribute [local instance] exceptDecEq

def dxHeap : Heap :=
  { classes := [
      { name := "Constant", mro := ["Constant", "expr", "AST", "object"],
        fields := some ["value", "kind"], attributes := some ["lineno"],
        fieldTypes := some [("value", .other), ("kind", .other)], clsAttrs := [("kind", 2)],
        props := [] },
      { name := "MyNode", mro := ["MyNode", "AST", "object"], fields := some ["items", "name"],
        attributes := some [], fieldTypes := none, clsAttrs := [], props := [] }],
    cells := [
      .obj 0 [("value", 1), ("kind", 2)] (.ok []) (.ok true),   -- 0 Constant(1)
      .int 1, .none, .bool true, .bool false,                   -- 1..4
      .obj 1 [("items", 6), ("name", 7)] (.ok []) (.ok true),   -- 5 MyNode
      .list [], .str (cps "x")] }                               -- 6, 7

theorem dump_examples :
    dump noColors 20 dxHeap 0 3 4 4 2 4 = .ok (cps "Constant(value=1)") ∧
    dump noColors 20 dxHeap 0 4 4 4 2 4 = .ok (cps "Constant(1)") ∧
    dump noColors 20 dxHeap 5 3 4 4 2 3 = .ok (cps "MyNode(items=[], name='x')") ∧
    dump noColors 20 dxHeap 5 3 4 4 2 4 =
      .error (attrErr "type object 'MyNode' has no attribute '_field_types'") := by
  decide +kernel

/-- "`dump` with its default options never raises `AttributeError` for a node (an instance of an
`AST` subclass) whose fields all read as empty lists": every field of such a node is readable, and
the only other attribute `dump` needs is `_fields`. False: for a user subclass of `AST`, which has
no `_field_types` (python/cpython#135797), `value == []` leads to `cls._field_types.get(...)`
(`Lib/ast.py:173`), which raises. -/
def DumpNoAttributeError : Prop :=
  ∀ (cur : Theme) (f : Nat) (h : Heap) (node ann incl color indent se : Ref) (fs : List String)
    (e : Exn),
    h.isAst node = true → h.fieldsOf node = .ok fs →
    (∀ fld ∈ fs, ∃ l, h.getattr node fld = .ok l ∧ h.get l = .list []) →
    h.get ann = .bool true → h.get incl = .bool false → h.get color = .bool false →
    h.get indent = .none → h.get se = .bool false →
    dump cur f h node ann incl color indent se = .error e → e.isa "AttributeError" = false

def dxHeap2 : Heap :=
  { classes := [
      { name := "MyNode", mro := ["MyNode", "AST", "object"], fields := some ["items"],
        attributes := some [], fieldTypes := none, clsAttrs := [], props := [] }],
    cells := [.obj 0 [("items", 1)] (.ok []) (.ok true), .list [], .none, .bool true, .bool false] }

theorem dumpNoAttributeError_refuted : ¬ DumpNoAttributeError := by
  intro H
  have := H noColors 20 dxHeap2 0 3 4 4 2 4 ["items"]
    (attrErr "type object 'MyNode' has no attribute '_field_types'")
    (by decide) (by decide)
    (by intro fld hf; simp at hf; subst hf; exact ⟨1, by decide, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  exact absurd this (by decide)

end PyLean.PyGrammar.AstLib
