import PyLean.PyGrammar.AstLib.LiteralProps

/-!
# `_convert_literal` and `literal_eval` on concrete trees (run on CPython 3.15.2 first)

`-1` (a new `int`), `-1 + 2j` (a new `complex(-1.0, 2.0)`), `{1: 2j, 1: 1}` over one shared
`Constant(1)` (one key, the first key object, the last value), `set()` (a new empty set), a
`Name` with `lineno=3` (`ValueError('malformed node or string on line 3: <repr>')`), the same
`Name` with `lineno=0` (no line suffix), a `Tuple` whose `elts` iterator yields `Constant(1)` and
then raises `KeyError` (the item is converted first, then the error), and a `Call` whose `func.id`
is an object whose `__eq__` raises.
-/

namespace PyLean.PyGrammar.AstLib

open PyLean PyLean.Binary64 PyLean.PyGrammar.Lexer.TokPy

attribute [local instance] exceptDecEq

def lxCls (name : String) (base : List String) (fs : List String) : Cls :=
  { name, mro := name :: base ++ ["AST", "object"], fields := some fs, attributes := some ["lineno"],
    fieldTypes := none, clsAttrs := [], props := [] }

def lxKey : Exn := excOf "KeyError" "'k'"

def lxClasses : List Cls :=
  [lxCls "Constant" ["expr"] ["value", "kind"], lxCls "UnaryOp" ["expr"] ["op", "operand"],
   lxCls "USub" ["unaryop"] [], lxCls "BinOp" ["expr"] ["left", "op", "right"],
   lxCls "Add" ["operator"] [], lxCls "Name" ["expr"] ["id", "ctx"],
   lxCls "Call" ["expr"] ["func", "args", "keywords"], lxCls "Dict" ["expr"] ["keys", "values"],
   lxCls "Tuple" ["expr"] ["elts", "ctx"],
   { name := "It", mro := ["It", "object"], fields := none, attributes := none, fieldTypes := none,
     clsAttrs := [], props := [], iter := some ⟨[], ⟨[0], some lxKey⟩⟩ },
   { name := "Q", mro := ["Q", "object"], fields := none, attributes := none, fieldTypes := none,
     clsAttrs := [], props := [], eq := some ⟨[], .raise lxKey⟩, unhash := true }]

def nameRepr : List Nat := cps "Name(id=0)"

def lxHeap : Heap :=
  { classes := lxClasses,
    cells := [
      .obj 0 [("value", 10)] (.ok []) (.ok true),                    -- 0 Constant(1)
      .obj 1 [("op", 2), ("operand", 0)] (.ok []) (.ok true),        -- 1 -Constant(1)
      .obj 2 [] (.ok []) (.ok true),                                  -- 2 USub()
      .obj 3 [("left", 1), ("op", 4), ("right", 5)] (.ok []) (.ok true), -- 3 -1 + 2j
      .obj 4 [] (.ok []) (.ok true),                                  -- 4 Add()
      .obj 0 [("value", 11)] (.ok []) (.ok true),                    -- 5 Constant(2j)
      .obj 6 [("func", 7), ("args", 8), ("keywords", 9)] (.ok []) (.ok true), -- 6 set()
      .obj 5 [("id", 12)] (.ok []) (.ok true),                       -- 7 Name('set')
      .list [], .list [],                                             -- 8, 9
      .int 1,                                                         -- 10
      .complex (F64.ofBits 0) (F64.ofBits 0x4000000000000000),        -- 11 2j
      .str (cps "set"),                                               -- 12
      .obj 7 [("keys", 14), ("values", 15)] (.ok []) (.ok true),     -- 13 Dict
      .list [0, 0], .list [5, 0],                                     -- 14, 15
      .obj 5 [("id", 0), ("lineno", 17)] (.ok nameRepr) (.ok true),  -- 16 Name, lineno 3
      .int 3,                                                         -- 17
      .obj 5 [("id", 0), ("lineno", 19)] (.ok nameRepr) (.ok true),  -- 18 Name, lineno 0
      .int 0,                                                         -- 19
      .obj 8 [("elts", 21)] (.ok []) (.ok true),                     -- 20 Tuple over an It
      .obj 9 [] (.ok []) (.ok true),                                  -- 21 It
      .obj 6 [("func", 23), ("args", 8), ("keywords", 9)] (.ok []) (.ok true), -- 22 Call
      .obj 5 [("id", 24)] (.ok []) (.ok true),                       -- 23 Name(Q())
      .obj 10 [] (.ok []) (.ok true)]}                                -- 24 Q()

theorem convert_literal_examples :
    conv 40 lxHeap 1 = .ok ({ lxHeap with cells := lxHeap.cells ++ [.int (-1)] }, 25) ∧
    conv 40 lxHeap 3 = .ok ({ lxHeap with cells := lxHeap.cells ++ [.int (-1),
      .complex (F64.ofBits 0xBFF0000000000000) (F64.ofBits 0x4000000000000000)] }, 26) ∧
    conv 40 lxHeap 13 = .ok ({ lxHeap with cells := lxHeap.cells ++ [.dict [(10, 10)]] }, 25) ∧
    conv 40 lxHeap 6 = .ok ({ lxHeap with cells := lxHeap.cells ++ [.set []] }, 25) ∧
    conv 40 lxHeap 16 = .error (excOf "ValueError" "malformed node or string on line 3: Name(id=0)") ∧
    conv 40 lxHeap 18 = .error (excOf "ValueError" "malformed node or string: Name(id=0)") ∧
    conv 40 lxHeap 20 = .error lxKey ∧
    conv 40 lxHeap 22 = .error lxKey := by
  decide +kernel

end PyLean.PyGrammar.AstLib
