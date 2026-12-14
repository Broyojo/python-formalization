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
    dump .cold noColors 20 dxHeap 0 3 4 4 2 4 = .ok (cps "Constant(value=1)") ∧
    dump .cold noColors 20 dxHeap 0 4 4 4 2 4 = .ok (cps "Constant(1)") ∧
    dump .cold noColors 20 dxHeap 5 3 4 4 2 3 = .ok (cps "MyNode(items=[], name='x')") ∧
    dump .cold noColors 20 dxHeap 5 3 4 4 2 4 =
      .error (attrErr "type object 'MyNode' has no attribute '_field_types'") := by
  decide +kernel

/-- "`dump` with its default options never raises `AttributeError` for a node (an instance of an
`AST` subclass) whose fields all read as empty lists": every field of such a node is readable, and
the only other attribute `dump` needs is `_fields`. False: for a user subclass of `AST`, which has
no `_field_types` (python/cpython#135797), `value == []` leads to `cls._field_types.get(...)`
(`Lib/ast.py:173`), which raises. -/
def DumpNoAttributeError : Prop :=
  ∀ (st : BinOpState) (cur : Theme) (f : Nat) (h : Heap) (node ann incl color indent se : Ref)
    (fs : List String) (e : Exn),
    h.isAst node = true → h.fieldsOf node = .ok fs →
    (∀ fld ∈ fs, ∃ l, h.getattr node fld = .ok l ∧ h.get l = .list []) →
    h.get ann = .bool true → h.get incl = .bool false → h.get color = .bool false →
    h.get indent = .none → h.get se = .bool false →
    dump st cur f h node ann incl color indent se = .error e → e.isa "AttributeError" = false

def dxHeap2 : Heap :=
  { classes := [
      { name := "MyNode", mro := ["MyNode", "AST", "object"], fields := some ["items"],
        attributes := some [], fieldTypes := none, clsAttrs := [], props := [] }],
    cells := [.obj 0 [("items", 1)] (.ok []) (.ok true), .list [], .none, .bool true, .bool false] }

theorem dumpNoAttributeError_refuted : ¬ DumpNoAttributeError := by
  intro H
  have := H .cold noColors 20 dxHeap2 0 3 4 4 2 4 ["items"]
    (attrErr "type object 'MyNode' has no attribute '_field_types'")
    (by decide) (by decide)
    (by intro fld hf; simp at hf; subst hf; exact ⟨1, by decide, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  exact absurd this (by decide)

/-! ## `' ' * indent`, run on CPython 3.15.2 first

`dump(Expr(Constant(1)), indent=2**70)` raises `OverflowError("cannot fit 'int' into an
index-sized integer")` on the generic instruction, and `OverflowError("Python int too large to
convert to C ssize_t")` once `dump` has been called with an `int` indent and the instruction is
`BINARY_OP_EXTEND` (checked with `dis.get_instructions(dump, adaptive=True)`); with `indent=3` both
give `'Expr(\n   value=Constant(value=1))'`. Indent objects: `I.__index__` returns 3 (three spaces);
`J.__index__` returns `2**70` (`OverflowError("cannot fit 'J' into an index-sized integer")`, in
either state); `S.__index__` returns `'x'` (`TypeError('S.__index__() must return an int, not
str')`); `B.__index__` returns `True` (one space); `RM.__rmul__` returns `'--'` (the indent);
`RN.__rmul__` returns `NotImplemented` and `RN.__index__` 1 (one space); `M` has only `__mul__` and
`__index__` returning 2 (two spaces); `O` has neither (`TypeError("can't multiply sequence by
non-int of type 'O'")`). -/

def icls (name : String) (index : Option IdxDef) (rmul : Option RMulDef) : Cls :=
  { name, mro := [name, "object"], fields := none, attributes := none, fieldTypes := none,
    clsAttrs := [], props := [], index, rmul }

/-- Classes: 0 `Expr`, 1 `Constant`, 2 `I`, 3 `J`, 4 `S`, 5 `B`, 6 `RM`, 7 `RN`, 8 `M`, 9 `O`.
Cells: 0 `Expr(Constant(1))`, 1 the `Constant`, 2 `1`, 3 `None`, 4 `True`, 5 `False`, 6 `2**70`,
7..14 an `I`, `J`, `S`, `B`, `RM`, `RN`, `M`, `O`; 15 `3`, 16 `'x'`, 17 `2`. -/
def ixHeap : Heap :=
  { classes := [
      { name := "Expr", mro := ["Expr", "stmt", "AST", "object"], fields := some ["value"],
        attributes := some [], fieldTypes := some [("value", .other)], clsAttrs := [], props := [] },
      { name := "Constant", mro := ["Constant", "expr", "AST", "object"],
        fields := some ["value", "kind"], attributes := some [],
        fieldTypes := some [("value", .other), ("kind", .other)], clsAttrs := [("kind", 3)], props := [] },
      icls "I" (some ⟨[], .ret 15⟩) none, icls "J" (some ⟨[], .ret 6⟩) none,
      icls "S" (some ⟨[], .ret 16⟩) none, icls "B" (some ⟨[], .ret 4⟩) none,
      icls "RM" none (some ⟨[], .str (cps "--")⟩), icls "RN" (some ⟨[], .ret 2⟩) (some ⟨[], .notImpl⟩),
      icls "M" (some ⟨[], .ret 17⟩) (some ⟨[], .notImpl⟩), icls "O" none none],
    cells := [
      .obj 0 [("value", 1)] (.ok []) (.ok true), .obj 1 [("value", 2), ("kind", 3)] (.ok []) (.ok true),
      .int 1, .none, .bool true, .bool false, .int (2 ^ 70),
      .obj 2 [] (.ok []) (.ok true), .obj 3 [] (.ok []) (.ok true), .obj 4 [] (.ok []) (.ok true),
      .obj 5 [] (.ok []) (.ok true), .obj 6 [] (.ok []) (.ok true), .obj 7 [] (.ok []) (.ok true),
      .obj 8 [] (.ok []) (.ok true), .obj 9 [] (.ok []) (.ok true),
      .int 3, .str (cps "x"), .int 2] }

/-- `dump(Expr(Constant(1)), indent=i)` in the state `st`. -/
def ixDump (st : BinOpState) (i : Ref) : Except Exn (List Nat) := dump st noColors 20 ixHeap 0 4 5 5 i 5

theorem dump_indent_examples :
    ixDump .cold 6 = .error (excOf "OverflowError" "cannot fit 'int' into an index-sized integer") ∧
    ixDump .warm 6 = .error (excOf "OverflowError" "Python int too large to convert to C ssize_t") ∧
    ixDump .cold 15 = .ok (cps "Expr(\n   value=Constant(value=1))") ∧
    ixDump .warm 15 = .ok (cps "Expr(\n   value=Constant(value=1))") ∧
    ixDump .cold 7 = .ok (cps "Expr(\n   value=Constant(value=1))") ∧
    ixDump .warm 8 = .error (excOf "OverflowError" "cannot fit 'J' into an index-sized integer") ∧
    ixDump .cold 9 = .error (typeErr "S.__index__() must return an int, not str") ∧
    ixDump .cold 10 = .ok (cps "Expr(\n value=Constant(value=1))") ∧
    ixDump .cold 11 = .ok (cps "Expr(\n--value=Constant(value=1))") ∧
    ixDump .cold 12 = .ok (cps "Expr(\n value=Constant(value=1))") ∧
    ixDump .cold 13 = .ok (cps "Expr(\n  value=Constant(value=1))") ∧
    ixDump .warm 14 = .error (typeErr "can't multiply sequence by non-int of type 'O'") := by
  decide +kernel

end PyLean.PyGrammar.AstLib
