import PyLean.PyGrammar.AstLib.Visit

/-!
# `ExtSlice.__new__` (`Lib/ast.py:623-624`)

`ExtSlice(dims=(), **kwargs)` returns `Tuple(list(dims), Load(), **kwargs)`: a new `ast.Tuple`,
never an `ExtSlice` (so `__init__` is not called again), and emits no warning. `list(dims)`
iterates any iterable (`iterItems`: builtin containers, `str`, `bytes`, user iterables that may
raise part-way) into a new list; `Load()` is a new `Load` node (`PyType_GenericNew`, then
`ast_type_init` with no fields to set); `Tuple(...)` is `PyType_GenericNew` (an empty `__dict__`)
and then `ast_type_init` (`Python/Python-ast.c:5266-5475`) with two positional arguments and the
keyword arguments in order.

`T` and `L` are the class-table indices of `ast.Tuple` and `ast.Load` (the module globals the
body names). A node made here carries the model-limit marker as its `repr` (`ast_repr` is not
modelled) and is true (`AST` defines neither `__bool__` nor `__len__`).
-/

namespace PyLean.PyGrammar.AstLib

open PyLean PyLean.PyGrammar.Lexer.TokPy

/-- `Tuple._fields`, `Python/Python-ast.c:669-672`. -/
def tupleFields : List String := ["elts", "ctx"]

/-- `Tuple._attributes` (`expr_attributes`), `Python/Python-ast.c:550-555`. -/
def exprAttributes : List String := ["lineno", "col_offset", "end_lineno", "end_col_offset"]

/-- A node this model creates: `repr` not modelled, true. -/
def newNode (c : Nat) : Cell := .obj c [] (.err fuelExn) (.ok true)

/-- `repr(key)` of a keyword name (a `str`). -/
def kwRepr (k : String) : String := strOf (UnicodeObj.unicodeRepr (cps k))

/-- The `if (kw)` loop of `ast_type_init`, `Python/Python-ast.c:5331-5380`, on an `ast.Tuple`
whose two fields were both set positionally (`:5313-5330`, so `remaining_fields` is empty): a
field name raises `TypeError` (`PySet_Discard` finds it gone, `:5339-5352`), a name that is not in
`Tuple._attributes` raises `TypeError` (`:5353-5374`), anything else is `setattr`ed (`:5375`). -/
def tupleKw (h : Heap) (t : Ref) : List (String × Ref) → Except Exn Heap
  | [] => .ok h
  | (k, v) :: rest =>
    if tupleFields.contains k then
      .error (typeErr ("ast.Tuple got multiple values for argument " ++ kwRepr k))
    else if !exprAttributes.contains k then
      .error (typeErr ("ast.Tuple.__init__ got an unexpected keyword argument " ++ kwRepr k))
    else match h.setattr t k v with
      | .error e => .error e
      | .ok h => tupleKw h t rest

/-- `ExtSlice.__new__(cls, dims, **kwargs)`, `Lib/ast.py:623-624`, with `kwargs` in order. -/
def extSliceNew (T L : Nat) (h : Heap) (dims : Ref) (kw : List (String × Ref)) :
    Except Exn (Heap × Ref) := do
  -- `list(dims)`
  let (h, xs) ← iterItems h dims
  let (h, l) := h.alloc (.list xs)
  -- `Load()`
  let (h, ld) := h.alloc (newNode L)
  -- `Tuple(l, ld, **kwargs)`: `PyType_GenericNew`, then `ast_type_init`: the positional
  -- arguments in `_fields` order (`:5313-5330`), then the keywords
  let (h, t) := h.alloc (newNode T)
  let h ← h.setattr t "elts" l
  let h ← h.setattr t "ctx" ld
  let h ← tupleKw h t kw
  return (h, t)

end PyLean.PyGrammar.AstLib
