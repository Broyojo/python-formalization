import PyLean.CoreLibs.Operator.ProtoProps

/-!
Which operator each function of `operator` and `_operator` is (CPython 3.15.2).

`BinaryDispatch`, `InplaceFallback`, `UnaryOps` and the rich-compare statements of ProtoProps.lean hold for every slot and every
symbol, so they do not say which slot `operator.sub` uses. Here each function has its own mirrored body: in Lib/operator.py an
operator, followed through the compiler's and the interpreter's tables to a function of Objects/abstract.c, and in Modules/_operator.c a
call of that function. A table line says for one function what the outcome is, for operands of any two types in terms of their slots, and
for operands of any two Python classes in terms of the methods that the classes have.
-/

namespace PyLean.CoreLibs.Operator.Table

open PyLean PyLean.CoreLibs.Operator PyLean.NameCut

/-! ### What the functions read of the operands' types -/

/-- Fields of `PyNumberMethods` with a binary operator. -/
inductive Nb where
  | or | xor | and | lshift | rshift | subtract | matmul | floordiv | truediv | mod
  deriving Repr, DecidableEq

inductive Un where
  | negative | positive | absolute | invert
  deriving Repr, DecidableEq

/-- What one type offers. `nb s` is `tp_as_number->nb_s` and `inb s` is `tp_as_number->nb_inplace_s`. -/
structure Ty (α : Type) where
  name : String
  nb : Nb → Option (Slot α)
  inb : Nb → Option (α → α → Py (Ret α))
  un : Un → Option (α → Py α)
  rich : Option (RichOp → α → α → Py (Ret α))

/-- The two operands' types and how they are related. -/
structure Rel (α : Type) where
  /-- `Py_IS_TYPE(w, Py_TYPE(v))`. -/
  sameType : Bool
  /-- `PyType_IsSubtype(Py_TYPE(w), Py_TYPE(v))`. -/
  subtype : Bool
  /-- `v == w` on the pointers. -/
  identical : Bool
  ofBool : Bool → α

structure Operands (α : Type) where
  tv : Ty α
  tw : Ty α
  rel : Rel α

variable {α : Type}

/-! ### Objects/abstract.c -/

def nbArgs (D : Operands α) (s : Nb) : BinArgs α :=
  ⟨D.tv.nb s, D.tw.nb s, D.rel.sameType, D.rel.subtype, D.tv.name, D.tw.name⟩

/-- Objects/abstract.c:1129-1134, :1194-1197, `BINARY_FUNC` of :1123-1127. -/
def numberOr (D : Operands α) (v w : α) : Py α := binaryOp (nbArgs D .or) "|" v w
def numberXor (D : Operands α) (v w : α) : Py α := binaryOp (nbArgs D .xor) "^" v w
def numberAnd (D : Operands α) (v w : α) : Py α := binaryOp (nbArgs D .and) "&" v w
def numberLshift (D : Operands α) (v w : α) : Py α := binaryOp (nbArgs D .lshift) "<<" v w
def numberRshift (D : Operands α) (v w : α) : Py α := binaryOp (nbArgs D .rshift) ">>" v w
def numberSubtract (D : Operands α) (v w : α) : Py α := binaryOp (nbArgs D .subtract) "-" v w
def numberMatrixMultiply (D : Operands α) (v w : α) : Py α := binaryOp (nbArgs D .matmul) "@" v w
def numberFloorDivide (D : Operands α) (v w : α) : Py α := binaryOp (nbArgs D .floordiv) "//" v w
def numberTrueDivide (D : Operands α) (v w : α) : Py α := binaryOp (nbArgs D .truediv) "/" v w
def numberRemainder (D : Operands α) (v w : α) : Py α := binaryOp (nbArgs D .mod) "%" v w

/-- Objects/abstract.c:1295-1304, `INPLACE_BINOP` of :1289-1293. -/
def inPlaceOr (D : Operands α) (v w : α) : Py α := inplaceOp (D.tv.inb .or) (nbArgs D .or) "|=" v w
def inPlaceXor (D : Operands α) (v w : α) : Py α := inplaceOp (D.tv.inb .xor) (nbArgs D .xor) "^=" v w
def inPlaceAnd (D : Operands α) (v w : α) : Py α := inplaceOp (D.tv.inb .and) (nbArgs D .and) "&=" v w
def inPlaceLshift (D : Operands α) (v w : α) : Py α := inplaceOp (D.tv.inb .lshift) (nbArgs D .lshift) "<<=" v w
def inPlaceRshift (D : Operands α) (v w : α) : Py α := inplaceOp (D.tv.inb .rshift) (nbArgs D .rshift) ">>=" v w
def inPlaceSubtract (D : Operands α) (v w : α) : Py α := inplaceOp (D.tv.inb .subtract) (nbArgs D .subtract) "-=" v w
def inPlaceMatrixMultiply (D : Operands α) (v w : α) : Py α := inplaceOp (D.tv.inb .matmul) (nbArgs D .matmul) "@=" v w
def inPlaceFloorDivide (D : Operands α) (v w : α) : Py α := inplaceOp (D.tv.inb .floordiv) (nbArgs D .floordiv) "//=" v w
def inPlaceTrueDivide (D : Operands α) (v w : α) : Py α := inplaceOp (D.tv.inb .truediv) (nbArgs D .truediv) "/=" v w
def inPlaceRemainder (D : Operands α) (v w : α) : Py α := inplaceOp (D.tv.inb .mod) (nbArgs D .mod) "%=" v w

/-- Objects/abstract.c:1391-1394, `UNARY_FUNC` of :1374-1389. -/
def numberNegative (D : Operands α) (v : α) : Py α := unaryOp (D.tv.un .negative) .neg D.tv.name v
def numberPositive (D : Operands α) (v : α) : Py α := unaryOp (D.tv.un .positive) .pos D.tv.name v
def numberInvert (D : Operands α) (v : α) : Py α := unaryOp (D.tv.un .invert) .inv D.tv.name v
def numberAbsolute (D : Operands α) (v : α) : Py α := unaryOp (D.tv.un .absolute) .abs D.tv.name v

/-- `PyObject_RichCompare`, through `do_richcompare`, Objects/object.c:1049-1097. -/
def objectRichCompare (D : Operands α) (v w : α) (op : RichOp) : Py α :=
  richCompare ⟨D.tv.rich, D.tw.rich, D.rel.sameType, D.rel.subtype, D.rel.identical, D.rel.ofBool, D.tv.name, D.tw.name⟩ op v w

/-! ### From a Python operator to those functions -/

/-- `operator_ty` of the syntax tree, without `Add`, `Mult` and `Pow`. -/
inductive Operator where
  | Sub | MatMult | Div | Mod | LShift | RShift | BitOr | BitXor | BitAnd | FloorDiv
  deriving Repr, DecidableEq

/-- The argument of `BINARY_OP`. -/
inductive NbArg where
  | NB_AND | NB_FLOOR_DIVIDE | NB_LSHIFT | NB_MATRIX_MULTIPLY | NB_REMAINDER | NB_OR | NB_RSHIFT | NB_SUBTRACT | NB_TRUE_DIVIDE
  | NB_XOR | NB_INPLACE_AND | NB_INPLACE_FLOOR_DIVIDE | NB_INPLACE_LSHIFT | NB_INPLACE_MATRIX_MULTIPLY | NB_INPLACE_REMAINDER
  | NB_INPLACE_OR | NB_INPLACE_RSHIFT | NB_INPLACE_SUBTRACT | NB_INPLACE_TRUE_DIVIDE | NB_INPLACE_XOR
  deriving Repr, DecidableEq

open NbArg

/-- `addop_binary`, Python/codegen.c:3222-3273. -/
def addopBinary (binop : Operator) (inplace : Bool) : NbArg :=
  match binop with
  | .Sub => if inplace then NB_INPLACE_SUBTRACT else NB_SUBTRACT
  | .MatMult => if inplace then NB_INPLACE_MATRIX_MULTIPLY else NB_MATRIX_MULTIPLY
  | .Div => if inplace then NB_INPLACE_TRUE_DIVIDE else NB_TRUE_DIVIDE
  | .Mod => if inplace then NB_INPLACE_REMAINDER else NB_REMAINDER
  | .LShift => if inplace then NB_INPLACE_LSHIFT else NB_LSHIFT
  | .RShift => if inplace then NB_INPLACE_RSHIFT else NB_RSHIFT
  | .BitOr => if inplace then NB_INPLACE_OR else NB_OR
  | .BitXor => if inplace then NB_INPLACE_XOR else NB_XOR
  | .BitAnd => if inplace then NB_INPLACE_AND else NB_AND
  | .FloorDiv => if inplace then NB_INPLACE_FLOOR_DIVIDE else NB_FLOOR_DIVIDE

/-- `_PyEval_BinaryOps`, Python/ceval.c:339-367, that `_BINARY_OP` calls (Python/bytecodes.c:5924-5938). -/
def evalBinaryOps (D : Operands α) : NbArg → α → α → Py α
  | NB_AND => numberAnd D
  | NB_FLOOR_DIVIDE => numberFloorDivide D
  | NB_LSHIFT => numberLshift D
  | NB_MATRIX_MULTIPLY => numberMatrixMultiply D
  | NB_REMAINDER => numberRemainder D
  | NB_OR => numberOr D
  | NB_RSHIFT => numberRshift D
  | NB_SUBTRACT => numberSubtract D
  | NB_TRUE_DIVIDE => numberTrueDivide D
  | NB_XOR => numberXor D
  | NB_INPLACE_AND => inPlaceAnd D
  | NB_INPLACE_FLOOR_DIVIDE => inPlaceFloorDivide D
  | NB_INPLACE_LSHIFT => inPlaceLshift D
  | NB_INPLACE_MATRIX_MULTIPLY => inPlaceMatrixMultiply D
  | NB_INPLACE_REMAINDER => inPlaceRemainder D
  | NB_INPLACE_OR => inPlaceOr D
  | NB_INPLACE_RSHIFT => inPlaceRshift D
  | NB_INPLACE_SUBTRACT => inPlaceSubtract D
  | NB_INPLACE_TRUE_DIVIDE => inPlaceTrueDivide D
  | NB_INPLACE_XOR => inPlaceXor D

/-- The value of the expression `a op b`. -/
def binExpr (D : Operands α) (op : Operator) (a b : α) : Py α := evalBinaryOps D (addopBinary op false) a b

/-- What `a op= b` binds to `a`. -/
def augAssign (D : Operands α) (op : Operator) (a b : α) : Py α := evalBinaryOps D (addopBinary op true) a b

/-- `cmpop_ty` without `Is`, `IsNot`, `In` and `NotIn`. -/
inductive CmpOp where
  | Eq | NotEq | Lt | LtE | Gt | GtE
  deriving Repr, DecidableEq

/-- `codegen_addcompare`, Python/codegen.c:1908-1952. -/
def addcompare : CmpOp → RichOp
  | .Eq => .eq
  | .NotEq => .ne
  | .Lt => .lt
  | .LtE => .le
  | .Gt => .gt
  | .GtE => .ge

/-- `return a op b`: `_COMPARE_OP`, Python/bytecodes.c:3232-3249, without the conversion to `bool` that only a condition asks for. -/
def cmpExpr (D : Operands α) (op : CmpOp) (a b : α) : Py α := objectRichCompare D a b (addcompare op)

/-- `unaryop_ty` without `Not`. -/
inductive UnaryOp where
  | Invert | UAdd | USub
  deriving Repr, DecidableEq

/-- `UnaryOp_kind`, Python/codegen.c:5427-5439: `+` is `INTRINSIC_UNARY_POSITIVE` (Python/intrinsics.c:184-188), the others are
`UNARY_INVERT` and `UNARY_NEGATIVE` (Python/codegen.c:3206-3219, Python/bytecodes.c:604-614, :451-463). -/
def unExpr (D : Operands α) (op : UnaryOp) (a : α) : Py α :=
  match op with
  | .UAdd => numberPositive D a
  | .Invert => numberInvert D a
  | .USub => numberNegative D a

/-- `builtins.abs`, Python/bltinmodule.c:367-372. -/
def builtinAbs (D : Operands α) (a : α) : Py α := numberAbsolute D a

/-! ### The functions of Lib/operator.py -/

/-- Lib/operator.py:27-49. -/
def pyLt (D : Operands α) (a b : α) : Py α := cmpExpr D .Lt a b
def pyLe (D : Operands α) (a b : α) : Py α := cmpExpr D .LtE a b
def pyEq (D : Operands α) (a b : α) : Py α := cmpExpr D .Eq a b
def pyNe (D : Operands α) (a b : α) : Py α := cmpExpr D .NotEq a b
def pyGe (D : Operands α) (a b : α) : Py α := cmpExpr D .GtE a b
def pyGt (D : Operands α) (a b : α) : Py α := cmpExpr D .Gt a b

/-- Lib/operator.py:79-81, :99-101, :120-122, :128-130. -/
def pyAbs (D : Operands α) (a : α) : Py α := builtinAbs D a
def pyInv (D : Operands α) (a : α) : Py α := unExpr D .Invert a
def pyNeg (D : Operands α) (a : α) : Py α := unExpr D .USub a
def pyPos (D : Operands α) (a : α) : Py α := unExpr D .UAdd a

/-- Lib/operator.py:87-93, :104-110, :116-118, :124-126, :136-150. -/
def pyAnd (D : Operands α) (a b : α) : Py α := binExpr D .BitAnd a b
def pyFloordiv (D : Operands α) (a b : α) : Py α := binExpr D .FloorDiv a b
def pyLshift (D : Operands α) (a b : α) : Py α := binExpr D .LShift a b
def pyMod (D : Operands α) (a b : α) : Py α := binExpr D .Mod a b
def pyMatmul (D : Operands α) (a b : α) : Py α := binExpr D .MatMult a b
def pyOr (D : Operands α) (a b : α) : Py α := binExpr D .BitOr a b
def pyRshift (D : Operands α) (a b : α) : Py α := binExpr D .RShift a b
def pySub (D : Operands α) (a b : α) : Py α := binExpr D .Sub a b
def pyTruediv (D : Operands α) (a b : α) : Py α := binExpr D .Div a b
def pyXor (D : Operands α) (a b : α) : Py α := binExpr D .BitXor a b

/-- `a op= b; return a`: Lib/operator.py:352-355, :365-378, :385-393, :400-418. -/
def pyIand (D : Operands α) (a b : α) : Py α := do let a ← augAssign D .BitAnd a b; return a
def pyIfloordiv (D : Operands α) (a b : α) : Py α := do let a ← augAssign D .FloorDiv a b; return a
def pyIlshift (D : Operands α) (a b : α) : Py α := do let a ← augAssign D .LShift a b; return a
def pyImod (D : Operands α) (a b : α) : Py α := do let a ← augAssign D .Mod a b; return a
def pyImatmul (D : Operands α) (a b : α) : Py α := do let a ← augAssign D .MatMult a b; return a
def pyIor (D : Operands α) (a b : α) : Py α := do let a ← augAssign D .BitOr a b; return a
def pyIrshift (D : Operands α) (a b : α) : Py α := do let a ← augAssign D .RShift a b; return a
def pyIsub (D : Operands α) (a b : α) : Py α := do let a ← augAssign D .Sub a b; return a
def pyItruediv (D : Operands α) (a b : α) : Py α := do let a ← augAssign D .Div a b; return a
def pyIxor (D : Operands α) (a b : α) : Py α := do let a ← augAssign D .BitXor a b; return a

/-! ### The functions of Modules/_operator.c -/

/-- Modules/_operator.c:81-85, :107-111, :120-124, :133-137, :146-150. -/
def cSub (D : Operands α) (a b : α) : Py α := numberSubtract D a b
def cMatmul (D : Operands α) (a b : α) : Py α := numberMatrixMultiply D a b
def cFloordiv (D : Operands α) (a b : α) : Py α := numberFloorDivide D a b
def cTruediv (D : Operands α) (a b : α) : Py α := numberTrueDivide D a b
def cMod (D : Operands α) (a b : α) : Py α := numberRemainder D a b

/-- Modules/_operator.c:162-166, :175-179, :188-192, :201-205, :214-218. -/
def cNeg (D : Operands α) (a : α) : Py α := numberNegative D a
def cPos (D : Operands α) (a : α) : Py α := numberPositive D a
def cAbs (D : Operands α) (a : α) : Py α := numberAbsolute D a
def cInv (D : Operands α) (a : α) : Py α := numberInvert D a
def cInvert (D : Operands α) (a : α) : Py α := numberInvert D a

/-- Modules/_operator.c:227-231, :240-244, :266-270, :279-283, :292-296. -/
def cLshift (D : Operands α) (a b : α) : Py α := numberLshift D a b
def cRshift (D : Operands α) (a b : α) : Py α := numberRshift D a b
def cAnd (D : Operands α) (a b : α) : Py α := numberAnd D a b
def cXor (D : Operands α) (a b : α) : Py α := numberXor D a b
def cOr (D : Operands α) (a b : α) : Py α := numberOr D a b

/-- Modules/_operator.c:318-322, :344-348, :357-361, :370-374, :383-387, :396-400, :409-413, :422-426, :435-439, :448-452. -/
def cIsub (D : Operands α) (a b : α) : Py α := inPlaceSubtract D a b
def cImatmul (D : Operands α) (a b : α) : Py α := inPlaceMatrixMultiply D a b
def cIfloordiv (D : Operands α) (a b : α) : Py α := inPlaceFloorDivide D a b
def cItruediv (D : Operands α) (a b : α) : Py α := inPlaceTrueDivide D a b
def cImod (D : Operands α) (a b : α) : Py α := inPlaceRemainder D a b
def cIlshift (D : Operands α) (a b : α) : Py α := inPlaceLshift D a b
def cIrshift (D : Operands α) (a b : α) : Py α := inPlaceRshift D a b
def cIand (D : Operands α) (a b : α) : Py α := inPlaceAnd D a b
def cIxor (D : Operands α) (a b : α) : Py α := inPlaceXor D a b
def cIor (D : Operands α) (a b : α) : Py α := inPlaceOr D a b

/-- Modules/_operator.c:591-595, :604-608, :617-621, :630-634, :643-647, :656-660. -/
def cEq (D : Operands α) (a b : α) : Py α := objectRichCompare D a b .eq
def cNe (D : Operands α) (a b : α) : Py α := objectRichCompare D a b .ne
def cLt (D : Operands α) (a b : α) : Py α := objectRichCompare D a b .lt
def cLe (D : Operands α) (a b : α) : Py α := objectRichCompare D a b .le
def cGt (D : Operands α) (a b : α) : Py α := objectRichCompare D a b .gt
def cGe (D : Operands α) (a b : α) : Py α := objectRichCompare D a b .ge

/-! ### Operands that are instances of Python classes -/

/-- A function found on a class; `id` tells two functions apart. -/
structure Meth (α : Type) where
  id : Nat
  run : α → α → Py (Ret α)

/-- A class: what `_PyType_Lookup` finds for a name, on the class or on a base of it, `object` included. `meth` has the methods that take
one more operand and `meth1` those that take none. -/
structure Cls (α : Type) where
  name : String
  meth : String → Option (Meth α)
  meth1 : String → Option (α → Py α)

/-- The names of a slot, Objects/typeobject.c:11761-11764, :11769-11772, :11788-11797, :11822-11825, :11834-11837. -/
def slotNames : Nb → String × String
  | .subtract => ("__sub__", "__rsub__")
  | .mod => ("__mod__", "__rmod__")
  | .lshift => ("__lshift__", "__rlshift__")
  | .rshift => ("__rshift__", "__rrshift__")
  | .and => ("__and__", "__rand__")
  | .xor => ("__xor__", "__rxor__")
  | .or => ("__or__", "__ror__")
  | .floordiv => ("__floordiv__", "__rfloordiv__")
  | .truediv => ("__truediv__", "__rtruediv__")
  | .matmul => ("__matmul__", "__rmatmul__")

/-- Objects/typeobject.c:11804-11805, :11808-11809, :11812-11821, :11826-11829, :11838-11839. -/
def inplaceName : Nb → String
  | .subtract => "__isub__"
  | .mod => "__imod__"
  | .lshift => "__ilshift__"
  | .rshift => "__irshift__"
  | .and => "__iand__"
  | .xor => "__ixor__"
  | .or => "__ior__"
  | .floordiv => "__ifloordiv__"
  | .truediv => "__itruediv__"
  | .matmul => "__imatmul__"

/-- Objects/typeobject.c:11781-11784, :11787. -/
def unaryName : Un → String
  | .negative => "__neg__"
  | .positive => "__pos__"
  | .absolute => "__abs__"
  | .invert => "__invert__"

/-- `name_op`, Objects/typeobject.c:11162-11169. -/
def nameOp : RichOp → String
  | .lt => "__lt__"
  | .le => "__le__"
  | .eq => "__eq__"
  | .ne => "__ne__"
  | .gt => "__gt__"
  | .ge => "__ge__"

/-- `vectorcall_maybe`: `NotImplemented` with no such method. -/
def callMaybe (m : Option (Meth α)) (x y : α) : Py (Ret α) :=
  match m with
  | none => .ok .notImplemented
  | some f => f.run x y

/-- `method_is_overloaded`, Objects/typeobject.c:10642-10670; two functions are equal when they are one. -/
def isOverloaded (left right : Option (Meth α)) : Bool :=
  match right with
  | none => false
  | some b =>
    match left with
    | none => true
    | some a => a.id != b.id

/-- `slot_nb_subtract` and the others, `SLOT1BIN`, Objects/typeobject.c:10673-10717. -/
def heapPair (A B : Cls α) (R : Rel α) (s : Nb) : HeapPair α :=
  let d := (slotNames s).1
  let r := (slotNames s).2
  { selfHeap := (A.meth d).isSome || (A.meth r).isSome
    otherHeap := (B.meth d).isSome || (B.meth r).isSome
    sameType := R.sameType
    subtype := R.subtype
    overloaded := .ok (isOverloaded (A.meth r) (B.meth r))
    dunder := callMaybe (A.meth d)
    rdunder := callMaybe (B.meth r) }

/-- The type record that `type.__new__` makes of a class: a slot is set when the class has one of its names. `P` is what the binary slot
functions find for this pair of operands. -/
def heapTy (A : Cls α) (P : Nb → HeapPair α) : Ty α :=
  { name := A.name
    nb := fun s =>
      if (A.meth (slotNames s).1).isSome || (A.meth (slotNames s).2).isSome then some ⟨1, slotBinary (P s)⟩ else none
    inb := fun s => (A.meth (inplaceName s)).map (·.run)
    un := fun u => A.meth1 (unaryName u)
    rich := some fun op => callMaybe (A.meth (nameOp op)) }

/-- Two operands, instances of the classes `A` and `B`. -/
def classes (A B : Cls α) (R : Rel α) : Operands α :=
  ⟨heapTy A (heapPair A B R), heapTy B (heapPair A B R), R⟩

/-! ### What the table lines say -/

/-- The first of these calls that gives something else than `NotImplemented` decides, by its value or by its exception; `last` if there is none. -/
def firstAnswer : List (Py (Ret α)) → Py α → Py α
  | [], last => last
  | .error e :: _, _ => .error e
  | .ok (.val x) :: _, _ => .ok x
  | .ok .notImplemented :: rest, last => firstAnswer rest last

/-- The slots that are tried, in order: the left type's and then the right type's, which is left out if the types or the slots are the
same, and goes first if its type is a subclass. -/
def slotOrder (l r : Option (Slot α)) (R : Rel α) : List (Slot α) :=
  match l, r with
  | none, none => []
  | some f, none => [f]
  | none, some g => if R.sameType then [] else [g]
  | some f, some g =>
    if R.sameType || f.id == g.id then [f]
    else if R.subtype then [g, f] else [f, g]

/-- The methods that `a op b` calls for instances of Python classes: `a.d(b)`, then `b.r(a)`; `b.r` is left out for one class, and goes first
if the class of `b` is a subclass that has its own. -/
def methodOrder (A B : Cls α) (R : Rel α) (d r : String) (a b : α) : List (Py (Ret α)) :=
  let left := (A.meth d).toList.map (·.run a b)
  let right := if R.sameType then [] else (B.meth r).toList.map (·.run b a)
  if R.subtype && isOverloaded (A.meth r) (B.meth r) then right ++ left else left ++ right

abbrev Binary := (α : Type) → Operands α → α → α → Py α
abbrev Unary := (α : Type) → Operands α → α → Py α

/-- `f` is the binary operator `sym`, of the slot `s` and the methods `d` and `r`. -/
def IsBinary (f : Binary) (s : Nb) (sym d r : String) : Prop :=
  (∀ (α : Type) (D : Operands α) (a b : α),
    f α D a b = firstAnswer ((slotOrder (D.tv.nb s) (D.tw.nb s) D.rel).map (·.run a b))
      (.error (.typeError s!"unsupported operand type(s) for {sym}: '{cut100 D.tv.name}' and '{cut100 D.tw.name}'"))) ∧
  (∀ (α : Type) (A B : Cls α) (R : Rel α) (a b : α),
    f α (classes A B R) a b = firstAnswer (methodOrder A B R d r a b)
      (.error (.typeError s!"unsupported operand type(s) for {sym}: '{cut100 A.name}' and '{cut100 B.name}'")))

/-- `f` is the in-place operator `sym`: `nb_inplace_s` or the method `i` of the left operand first, then as `IsBinary`. -/
def IsInplace (f : Binary) (s : Nb) (sym i d r : String) : Prop :=
  (∀ (α : Type) (D : Operands α) (a b : α),
    f α D a b = firstAnswer ((D.tv.inb s).toList.map (· a b) ++ (slotOrder (D.tv.nb s) (D.tw.nb s) D.rel).map (·.run a b))
      (.error (.typeError s!"unsupported operand type(s) for {sym}: '{cut100 D.tv.name}' and '{cut100 D.tw.name}'"))) ∧
  (∀ (α : Type) (A B : Cls α) (R : Rel α) (a b : α),
    f α (classes A B R) a b = firstAnswer ((A.meth i).toList.map (·.run a b) ++ methodOrder A B R d r a b)
      (.error (.typeError s!"unsupported operand type(s) for {sym}: '{cut100 A.name}' and '{cut100 B.name}'")))

/-- `f` is the unary operation `what`, of the slot `s` and the method `d`: its outcome, or `TypeError` without one. -/
def IsUnary (f : Unary) (s : Un) (what d : String) : Prop :=
  (∀ (α : Type) (D : Operands α) (a : α),
    (∀ g, D.tv.un s = some g → f α D a = g a) ∧
    (D.tv.un s = none → f α D a = .error (.typeError s!"bad operand type for {what}: '{cut200 D.tv.name}'"))) ∧
  (∀ (α : Type) (A B : Cls α) (R : Rel α) (a : α),
    (∀ g, A.meth1 d = some g → f α (classes A B R) a = g a) ∧
    (A.meth1 d = none → f α (classes A B R) a = .error (.typeError s!"bad operand type for {what}: '{cut200 A.name}'")))

/-- What a comparison is when no method answers. -/
inductive NoAnswer where
  | identity | distinct | unordered
  deriving Repr, DecidableEq

def noAnswer (k : NoAnswer) (sym : String) (R : Rel α) (l r : String) : Py α :=
  match k with
  | .identity => .ok (R.ofBool R.identical)
  | .distinct => .ok (R.ofBool (!R.identical))
  | .unordered => .error (.typeError s!"'{sym}' not supported between instances of '{cut100 l}' and '{cut100 r}'")

/-- The left operand's answer and then the right's; the right's first if it is of another class that is a subclass. -/
def compareOrder (R : Rel α) (left right : List (Py (Ret α))) : List (Py (Ret α)) :=
  if !R.sameType && R.subtype then right ++ left else left ++ right

/-- `f` is the comparison `sym`: `op` or the method `d` of the left operand, `refl` or the method `r` of the right one with the operands
swapped, and `k` if neither answers. -/
def IsCompare (f : Binary) (op refl : RichOp) (sym d r : String) (k : NoAnswer) : Prop :=
  (∀ (α : Type) (D : Operands α) (a b : α),
    f α D a b = firstAnswer (compareOrder D.rel (D.tv.rich.toList.map (· op a b)) (D.tw.rich.toList.map (· refl b a)))
      (noAnswer k sym D.rel D.tv.name D.tw.name)) ∧
  (∀ (α : Type) (A B : Cls α) (R : Rel α) (a b : α),
    f α (classes A B R) a b = firstAnswer (compareOrder R ((A.meth d).toList.map (·.run a b)) ((B.meth r).toList.map (·.run b a)))
      (noAnswer k sym R A.name B.name))

/-! ### The tables -/

structure BinaryLine where
  name : String
  body : Binary
  slot : Nb
  sym : String
  dunder : String
  rdunder : String

/-- One line for each binary operator, the functions of Lib/operator.py first. The same line is in the module's documentation, "Mapping
Operators to Functions". -/
def binaryTable : List BinaryLine := [
  ⟨"and_", @pyAnd, .and, "&", "__and__", "__rand__"⟩,
  ⟨"floordiv", @pyFloordiv, .floordiv, "//", "__floordiv__", "__rfloordiv__"⟩,
  ⟨"lshift", @pyLshift, .lshift, "<<", "__lshift__", "__rlshift__"⟩,
  ⟨"mod", @pyMod, .mod, "%", "__mod__", "__rmod__"⟩,
  ⟨"matmul", @pyMatmul, .matmul, "@", "__matmul__", "__rmatmul__"⟩,
  ⟨"or_", @pyOr, .or, "|", "__or__", "__ror__"⟩,
  ⟨"rshift", @pyRshift, .rshift, ">>", "__rshift__", "__rrshift__"⟩,
  ⟨"sub", @pySub, .subtract, "-", "__sub__", "__rsub__"⟩,
  ⟨"truediv", @pyTruediv, .truediv, "/", "__truediv__", "__rtruediv__"⟩,
  ⟨"xor", @pyXor, .xor, "^", "__xor__", "__rxor__"⟩,
  ⟨"_operator_sub_impl", @cSub, .subtract, "-", "__sub__", "__rsub__"⟩,
  ⟨"_operator_matmul_impl", @cMatmul, .matmul, "@", "__matmul__", "__rmatmul__"⟩,
  ⟨"_operator_floordiv_impl", @cFloordiv, .floordiv, "//", "__floordiv__", "__rfloordiv__"⟩,
  ⟨"_operator_truediv_impl", @cTruediv, .truediv, "/", "__truediv__", "__rtruediv__"⟩,
  ⟨"_operator_mod_impl", @cMod, .mod, "%", "__mod__", "__rmod__"⟩,
  ⟨"_operator_lshift_impl", @cLshift, .lshift, "<<", "__lshift__", "__rlshift__"⟩,
  ⟨"_operator_rshift_impl", @cRshift, .rshift, ">>", "__rshift__", "__rrshift__"⟩,
  ⟨"_operator_and__impl", @cAnd, .and, "&", "__and__", "__rand__"⟩,
  ⟨"_operator_xor_impl", @cXor, .xor, "^", "__xor__", "__rxor__"⟩,
  ⟨"_operator_or__impl", @cOr, .or, "|", "__or__", "__ror__"⟩]

structure InplaceLine extends BinaryLine where
  idunder : String

def inplaceTable : List InplaceLine := [
  ⟨⟨"iand", @pyIand, .and, "&=", "__and__", "__rand__"⟩, "__iand__"⟩,
  ⟨⟨"ifloordiv", @pyIfloordiv, .floordiv, "//=", "__floordiv__", "__rfloordiv__"⟩, "__ifloordiv__"⟩,
  ⟨⟨"ilshift", @pyIlshift, .lshift, "<<=", "__lshift__", "__rlshift__"⟩, "__ilshift__"⟩,
  ⟨⟨"imod", @pyImod, .mod, "%=", "__mod__", "__rmod__"⟩, "__imod__"⟩,
  ⟨⟨"imatmul", @pyImatmul, .matmul, "@=", "__matmul__", "__rmatmul__"⟩, "__imatmul__"⟩,
  ⟨⟨"ior", @pyIor, .or, "|=", "__or__", "__ror__"⟩, "__ior__"⟩,
  ⟨⟨"irshift", @pyIrshift, .rshift, ">>=", "__rshift__", "__rrshift__"⟩, "__irshift__"⟩,
  ⟨⟨"isub", @pyIsub, .subtract, "-=", "__sub__", "__rsub__"⟩, "__isub__"⟩,
  ⟨⟨"itruediv", @pyItruediv, .truediv, "/=", "__truediv__", "__rtruediv__"⟩, "__itruediv__"⟩,
  ⟨⟨"ixor", @pyIxor, .xor, "^=", "__xor__", "__rxor__"⟩, "__ixor__"⟩,
  ⟨⟨"_operator_isub_impl", @cIsub, .subtract, "-=", "__sub__", "__rsub__"⟩, "__isub__"⟩,
  ⟨⟨"_operator_imatmul_impl", @cImatmul, .matmul, "@=", "__matmul__", "__rmatmul__"⟩, "__imatmul__"⟩,
  ⟨⟨"_operator_ifloordiv_impl", @cIfloordiv, .floordiv, "//=", "__floordiv__", "__rfloordiv__"⟩, "__ifloordiv__"⟩,
  ⟨⟨"_operator_itruediv_impl", @cItruediv, .truediv, "/=", "__truediv__", "__rtruediv__"⟩, "__itruediv__"⟩,
  ⟨⟨"_operator_imod_impl", @cImod, .mod, "%=", "__mod__", "__rmod__"⟩, "__imod__"⟩,
  ⟨⟨"_operator_ilshift_impl", @cIlshift, .lshift, "<<=", "__lshift__", "__rlshift__"⟩, "__ilshift__"⟩,
  ⟨⟨"_operator_irshift_impl", @cIrshift, .rshift, ">>=", "__rshift__", "__rrshift__"⟩, "__irshift__"⟩,
  ⟨⟨"_operator_iand_impl", @cIand, .and, "&=", "__and__", "__rand__"⟩, "__iand__"⟩,
  ⟨⟨"_operator_ixor_impl", @cIxor, .xor, "^=", "__xor__", "__rxor__"⟩, "__ixor__"⟩,
  ⟨⟨"_operator_ior_impl", @cIor, .or, "|=", "__or__", "__ror__"⟩, "__ior__"⟩]

structure UnaryLine where
  name : String
  body : Unary
  slot : Un
  what : String
  dunder : String

def unaryTable : List UnaryLine := [
  ⟨"abs", @pyAbs, .absolute, "abs()", "__abs__"⟩,
  ⟨"inv", @pyInv, .invert, "unary ~", "__invert__"⟩,
  ⟨"neg", @pyNeg, .negative, "unary -", "__neg__"⟩,
  ⟨"pos", @pyPos, .positive, "unary +", "__pos__"⟩,
  ⟨"_operator_neg", @cNeg, .negative, "unary -", "__neg__"⟩,
  ⟨"_operator_pos", @cPos, .positive, "unary +", "__pos__"⟩,
  ⟨"_operator_abs", @cAbs, .absolute, "abs()", "__abs__"⟩,
  ⟨"_operator_inv", @cInv, .invert, "unary ~", "__invert__"⟩,
  ⟨"_operator_invert", @cInvert, .invert, "unary ~", "__invert__"⟩]

structure CompareLine where
  name : String
  body : Binary
  op : RichOp
  refl : RichOp
  sym : String
  dunder : String
  rdunder : String
  noAnswer : NoAnswer

def compareTable : List CompareLine := [
  ⟨"lt", @pyLt, .lt, .gt, "<", "__lt__", "__gt__", .unordered⟩,
  ⟨"le", @pyLe, .le, .ge, "<=", "__le__", "__ge__", .unordered⟩,
  ⟨"eq", @pyEq, .eq, .eq, "==", "__eq__", "__eq__", .identity⟩,
  ⟨"ne", @pyNe, .ne, .ne, "!=", "__ne__", "__ne__", .distinct⟩,
  ⟨"ge", @pyGe, .ge, .le, ">=", "__ge__", "__le__", .unordered⟩,
  ⟨"gt", @pyGt, .gt, .lt, ">", "__gt__", "__lt__", .unordered⟩,
  ⟨"_operator_eq_impl", @cEq, .eq, .eq, "==", "__eq__", "__eq__", .identity⟩,
  ⟨"_operator_ne_impl", @cNe, .ne, .ne, "!=", "__ne__", "__ne__", .distinct⟩,
  ⟨"_operator_lt_impl", @cLt, .lt, .gt, "<", "__lt__", "__gt__", .unordered⟩,
  ⟨"_operator_le_impl", @cLe, .le, .ge, "<=", "__le__", "__ge__", .unordered⟩,
  ⟨"_operator_gt_impl", @cGt, .gt, .lt, ">", "__gt__", "__lt__", .unordered⟩,
  ⟨"_operator_ge_impl", @cGe, .ge, .le, ">=", "__ge__", "__le__", .unordered⟩]

/-- Every line of `binaryTable` is true of the function in it. -/
def BinaryTable : Prop := ∀ l ∈ binaryTable, IsBinary l.body l.slot l.sym l.dunder l.rdunder

/-- Every line of `inplaceTable` is true of the function in it. -/
def InplaceTable : Prop := ∀ l ∈ inplaceTable, IsInplace l.body l.slot l.sym l.idunder l.dunder l.rdunder

/-- Every line of `unaryTable` is true of the function in it. -/
def UnaryTable : Prop := ∀ l ∈ unaryTable, IsUnary l.body l.slot l.what l.dunder

/-- Every line of `compareTable` is true of the function in it. -/
def CompareTable : Prop := ∀ l ∈ compareTable, IsCompare l.body l.op l.refl l.sym l.dunder l.rdunder l.noAnswer

end PyLean.CoreLibs.Operator.Table
