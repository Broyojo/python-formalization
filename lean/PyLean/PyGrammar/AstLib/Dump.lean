import PyLean.PyGrammar.AstLib.Literal

/-!
# `dump` (`Lib/ast.py:117-226`)

`annotate_fields`, `include_attributes`, `color` and `show_empty` are any objects: their truth
values are taken where the source tests them. `color` picks the theme: `_colorize.get_theme`
(`Lib/_colorize.py:632-635`) returns the current theme `_theme` (a parameter, set by
`_colorize.set_theme`) when `color` is true, and `theme_no_color` (every colour `''`) otherwise,
since `force_no_color=not color` is then true. `indent` is `None`, a `str`, or anything else, which
`' ' * indent` turns into a `str` or an exception (`indentOf`: `__rmul__`, `__index__`, and two
`OverflowError` messages for an `int` outside `Py_ssize_t`, by the state of the instruction).
-/

namespace PyLean.PyGrammar.AstLib

open PyLean PyLean.PyGrammar.Lexer.TokPy

/-- The `ast` section of a theme, `Lib/_colorize.py:190-198`. -/
structure Theme where
  node : List Nat
  field : List Nat
  attr : List Nat
  string : List Nat
  number : List Nat
  keyword : List Nat
  reset : List Nat
  deriving Repr, DecidableEq

/-- `Ast.no_colors()`: every field `''`, `Lib/_colorize.py:152-156`. -/
def noColors : Theme := ⟨[], [], [], [], [], [], []⟩

/-- `keywords`: `annotate_fields` as passed, or `True` once set. -/
inductive KW where
  | ann (r : Ref)
  | yes
  deriving Repr, DecidableEq

def KW.truth (h : Heap) : KW → Except Exn Bool
  | .ann r => AstLib.truth h r
  | .yes => .ok true

/-- What `dump` fixes for `_format`: the theme, the converted indent (`none` for `None`),
`show_empty` and `include_attributes`. -/
structure DCfg where
  t : Theme
  indent : Option (List Nat)
  showEmpty : Ref
  inclAttrs : Ref
  deriving Repr, DecidableEq

/-- `s * n` for a `str` and an `int`. -/
def strMul (s : List Nat) (n : Nat) : List Nat := (List.replicate n s).flatten

/-- `cls._field_types.get(name, object)` classified: `getattr(field_type, '__origin__', ...) is
list` (`.list`), `field_type is expr_context` (`.ctx`). Absent `_field_types` raises. -/
def fieldType (h : Heap) (n : Ref) (name : String) : Except Exn FType :=
  match h.get n with
  | .obj c _ _ _ =>
    match (h.cls c).fieldTypes with
    | some ft => .ok ((ft.lookup name).getD .other)
    | none => .error (attrErr ("type object '" ++ (h.cls c).name ++ "' has no attribute '_field_types'"))
  | _ => .ok .other

/-- `value is None and getattr(cls, name, ...) is None`. -/
def noneDefault (h : Heap) (n v : Ref) (name : String) : Bool :=
  h.isNone v && match h.clsAttr n name with
    | some d => h.isNone d
    | none => false

/-- What the `if not show_empty:` block does, `Lib/ast.py:171-188`: `continue` with the new
`args_buffer`, or go on to format the value with `args` and `args_buffer`. -/
inductive EStep where
  | skip (buf : List (List Nat))
  | go (args buf : List (List Nat))

/-- The `if not show_empty:` block, `Lib/ast.py:171-188`. -/
def emptyStep (f : Nat) (h : Heap) (C : DCfg) (kw : KW) (n v : Ref) (name : String)
    (args buf : List (List Nat)) : Except Exn EStep := do
  if ← truth h C.showEmpty then return .go args buf
  if ← eqFresh h f v (.list []) then
    if (← fieldType h n name) == .list then
      if !(← kw.truth h) then return .skip (buf ++ [← reprOf h f v])
      return .skip buf
  else if h.isa v "Load" then
    if (← fieldType h n name) == .ctx then
      return .skip (if !(← kw.truth h) then
        buf ++ [C.t.node ++ cps (h.tpName v) ++ C.t.reset ++ cps "()"] else buf)
  if !(← kw.truth h) then return .go (args ++ buf) []
  return .go args buf

mutual
  /-- `_format(node, level)`, `Lib/ast.py:148-220`: the text and `simple`. -/
  def fmt : Nat → Heap → DCfg → KW → Ref → Nat → Except Exn (List Nat × Bool)
    | 0, _, _, _, _, _ => .error fuelExn
    | f + 1, h, C, A, n, level =>
      let level := if C.indent.isSome then level + 1 else level
      let pre := match C.indent with
        | some i => 10 :: strMul i level
        | none => []
      let sep := match C.indent with
        | some i => [44, 10] ++ strMul i level
        | none => cps ", "
      let t := C.t
      if h.isAst n then do
        let (args, allsimple) ← fmtFields f h C A n level (← h.fieldsOf n) A [] [] true
        -- `include_attributes and node._attributes`: `_attributes` is read only when the first is true
        let (args, allsimple) ←
          if ← truth h C.inclAttrs then do
            if !(← h.attributesOf n).isEmpty then
              fmtAttrs f h C A n level (← h.attributesOf n) args allsimple
            else pure (args, allsimple)
          else pure (args, allsimple)
        let clsName := t.node ++ cps (h.tpName n) ++ t.reset
        if allsimple && args.length ≤ 3 then
          return (clsName ++ [40] ++ joinSep (cps ", ") args ++ [41], args.isEmpty)
        return (clsName ++ [40] ++ pre ++ joinSep sep args ++ [41], false)
      else if h.isList n then
        match listItems h n with
        | [] => .ok (cps "[]", true)
        | xs => do
          let ys ← fmtList f h C A xs level
          return ([91] ++ pre ++ joinSep sep ys ++ [93], false)
      else match h.get n with
        | .bool _ | .none | .ellipsis => do return (t.keyword ++ (← reprOf h f n) ++ t.reset, true)
        | .int _ | .float _ | .complex _ _ => do return (t.number ++ (← reprOf h f n) ++ t.reset, true)
        | .str _ | .bytes _ => do return (t.string ++ (← reprOf h f n) ++ t.reset, true)
        | _ => do return (← reprOf h f n, true)

  /-- `sep.join(_format(x, level)[0] for x in node)`. -/
  def fmtList : Nat → Heap → DCfg → KW → List Ref → Nat → Except Exn (List (List Nat))
    | 0, _, _, _, _, _ => .error fuelExn
    | _ + 1, _, _, _, [], _ => .ok []
    | f + 1, h, C, A, x :: xs, level => do
      let (s, _) ← fmt f h C A x level
      return s :: (← fmtList f h C A xs level)

  /-- The loop over `node._fields`, `Lib/ast.py:162-194`, with `keywords`, `args`, `args_buffer`
  and `allsimple`. -/
  def fmtFields : Nat → Heap → DCfg → KW → Ref → Nat → List String → KW → List (List Nat) →
      List (List Nat) → Bool → Except Exn (List (List Nat) × Bool)
    | 0, _, _, _, _, _, _, _, _, _, _ => .error fuelExn
    | _ + 1, _, _, _, _, _, [], _, args, _, allsimple => .ok (args, allsimple)
    | f + 1, h, C, A, n, level, name :: rest, kw, args, buf, allsimple =>
      match h.getattr n name with
      | .error e =>
        if e.isa "AttributeError" then fmtFields f h C A n level rest .yes args buf allsimple
        else .error e
      | .ok v => do
        if noneDefault h n v name then return ← fmtFields f h C A n level rest .yes args buf allsimple
        match ← emptyStep f h C kw n v name args buf with
        | .skip buf => fmtFields f h C A n level rest kw args buf allsimple
        | .go args buf => do
          let (s, simple) ← fmt f h C A v level
          let allsimple := allsimple && simple
          let args := if ← kw.truth h then args ++ [C.t.field ++ cps name ++ C.t.reset ++ [61] ++ s]
            else args ++ [s]
          fmtFields f h C A n level rest kw args buf allsimple

  /-- The loop over `node._attributes`, `Lib/ast.py:196-205`. -/
  def fmtAttrs : Nat → Heap → DCfg → KW → Ref → Nat → List String → List (List Nat) → Bool →
      Except Exn (List (List Nat) × Bool)
    | 0, _, _, _, _, _, _, _, _ => .error fuelExn
    | _ + 1, _, _, _, _, _, [], args, allsimple => .ok (args, allsimple)
    | f + 1, h, C, A, n, level, name :: rest, args, allsimple =>
      match h.getattr n name with
      | .error e =>
        if e.isa "AttributeError" then fmtAttrs f h C A n level rest args allsimple else .error e
      | .ok v => do
        if noneDefault h n v name then return ← fmtAttrs f h C A n level rest args allsimple
        let (s, simple) ← fmt f h C A v level
        let args := args ++ [C.t.attr ++ cps name ++ C.t.reset ++ [61] ++ s]
        fmtAttrs f h C A n level rest args (allsimple && simple)
end

/-- The state of the `BINARY_OP` instruction of `' ' * indent` (`Lib/ast.py:225`), which the
specializing interpreter rewrites as it runs: `cold` is the generic instruction (`PyNumber_Multiply`);
`warm` is the instruction specialized for an exact `str` times an exact `int`
(`BINARY_OP_EXTEND` with `str_int_multiply`, `Python/specialize.c:2157-2161`, table entry `:2321`),
which `dump` reaches after a few calls with an `int` indent. An operand of another type makes the
specialized instruction fall back to the generic one, so the state only matters for an exact `int`. -/
inductive BinOpState where
  | cold
  | warm
  deriving Repr, DecidableEq

/-- `PyNumber_AsSsize_t(n, PyExc_OverflowError)`, `Objects/abstract.c:1468-1515`, for an `n` whose
type has `nb_index`: `_PyNumber_Index(n)` (`:1410-1449`): an `int` (or `bool`) is itself; an
instance of a user class calls its `__index__`, whose exception goes out, whose `int` result is
taken (a `bool` result too, after a `DeprecationWarning`, scope: warnings are not modelled), and
whose other result raises `TypeError("<%T of n>.__index__() must return an int, not <%T of it>")`;
then `PyLong_AsSsize_t`, whose overflow is replaced by `OverflowError("cannot fit '<type name of
n>' into an index-sized integer")`. `none` when `n`'s type has no `nb_index`. -/
def asSsize (h : Heap) (n : Ref) : Option (Except Exn Int) :=
  let fit (v : Int) : Except Exn Int :=
    if v < -2 ^ 63 || v ≥ 2 ^ 63 then
      .error (excOf "OverflowError" ("cannot fit '" ++ h.tpName n ++ "' into an index-sized integer"))
    else .ok v
  match h.get n with
  | .int k => some (fit k)
  | .bool b => some (fit (if b then 1 else 0))
  | .obj c _ _ _ =>
    match (h.cls c).index with
    | none => none
    | some d =>
      some (match d.call n with
        | .raise e => .error e
        | .ret r =>
          match h.get r with
          | .int k => fit k
          | .bool b => fit (if b then 1 else 0)
          | _ => .error (typeErr (((h.cls c).fq.getD (h.cls c).name) ++ ".__index__() must return an int, not " ++
              (match h.get r with
               | .obj c' _ _ _ => (h.cls c').fq.getD (h.cls c').name
               | _ => h.tpName r))))
  | _ => none

/-- `indent` after `if indent is not None and not isinstance(indent, str): indent = ' ' * indent`,
`Lib/ast.py:224-225` (scope: no subclasses of `str`; the `MemoryError` of a huge repeat is not
modelled).
* `warm` and an exact `int`: `str_int_multiply` (`Python/specialize.c:2146-2161`) calls
  `PyLong_AsSsize_t`, whose overflow is `OverflowError("Python int too large to convert to C
  ssize_t")`; then `unicode_repeat(' ', count)`.
* Otherwise `PyNumber_Multiply(' ', indent)` (`Objects/abstract.c:1176-1192`): `binary_op1`
  (`:940-990`) finds no `nb_multiply` on `str`, so only `indent`'s is tried: a builtin type's
  (`long_mul`, `float_mul`, `complex_mul`), when it has one, declines a `str` operand
  (`NotImplemented`, no effect); for a user class with one (`slot_nb_multiply`, `Objects/typeobject.c:10673-10714`, the right operand) it
  is `__rmul__(indent, ' ')` when the class has one: a `str` result is the indent, an exception goes
  out, `NotImplemented` declines. Then `str`'s `sq_repeat`: `sequence_repeat` (`:1157-1173`)
  raises `TypeError("can't multiply sequence by non-int of type '<type name>'")` when `indent`'s type
  has no `nb_index`, else `PyNumber_AsSsize_t(indent, OverflowError)` (`asSsize`), and
  `unicode_repeat(' ', count)` (`Objects/unicodeobject.c:12561-12567`) is `count` spaces (none for `count < 1`). -/
def indentOf (st : BinOpState) (h : Heap) (indent : Ref) : Except Exn (Option (List Nat)) :=
  let rep : Unit → Except Exn (Option (List Nat)) := fun _ =>
    match asSsize h indent with
    | none => .error (typeErr ("can't multiply sequence by non-int of type '" ++ h.tpName indent ++ "'"))
    | some (.error e) => .error e
    | some (.ok k) => .ok (some (strMul [32] k.toNat))
  match h.get indent with
  | .none => .ok none
  | .str s => .ok (some s)
  | .int k =>
    match st with
    | .warm =>
      if k < -2 ^ 63 || k ≥ 2 ^ 63 then
        .error (excOf "OverflowError" "Python int too large to convert to C ssize_t")
      else .ok (some (strMul [32] k.toNat))
    | .cold => rep ()
  | .obj c _ _ _ =>
    match (h.cls c).rmul with
    | some d =>
      match d.call indent with
      | .str s => .ok (some s)
      | .raise e => .error e
      | .notImpl => rep ()
    | none => rep ()
  | _ => rep ()

/-- `ast.dump(node, annotate_fields, include_attributes, color=, indent=, show_empty=)` with the
current theme `cur` and the state `st` of the instruction at `:225`, `Lib/ast.py:144-226`. -/
def dump (st : BinOpState) (cur : Theme) (f : Nat) (h : Heap) (node ann incl color indent showEmpty : Ref) :
    Except Exn (List Nat) := do
  -- `get_theme(force_color=color, force_no_color=not color)`: `not color`, then `force_color or ...`
  let _ ← truth h color
  let t := if ← truth h color then cur else noColors
  if !h.isAst node then
    throw (typeErr ("expected AST, got " ++ strOf (UnicodeObj.unicodeRepr (cps (h.tpName node)))))
  let ind ← indentOf st h indent
  let (s, _) ← fmt f h { t, indent := ind, showEmpty, inclAttrs := incl } (.ann ann) node 0
  return s

end PyLean.PyGrammar.AstLib
