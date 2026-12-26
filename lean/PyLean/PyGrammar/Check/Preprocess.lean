import PyLean.PyGrammar.Check.Validate
import PyLean.PyGrammar.Peg.Numbers
import PyLean.Binary64.Model

/-!
`Python/ast_preprocess.c` and `Python/future.c`. What 3.14 still folds at this stage is
small: `__debug__`, docstring removal at `optimize=2`, `str % tuple` into `JoinedStr`, and
the numeric literals of `match` patterns.

The C `astfold_*` switch cases are a table `visits`, one row per constructor, listing the
fields visited in C order, so that the walk itself is one function.
-/

namespace PyLean.PyGrammar.Check

open PyLean Peg
open PyLean.Binary64 (F64)

/-- `ControlFlowInFinallyContext`, `Python/ast_preprocess.c:11-15`. -/
structure CfCtx where
  inFinally : Bool := false
  inFuncdef : Bool := false
  inLoop : Bool := false
  deriving Repr, Inhabited, DecidableEq

/-- What `_PyErr_EmitSyntaxWarning` (`Python/errors.c:1980-1997`) is given: the message, `lineno`,
`col_offset + 1`, `end_lineno`, `end_col_offset + 1`. -/
abbrev Warn := String × Int × Int × Int × Int

/-- What `PyErr_WarnExplicitObject(PyExc_SyntaxWarning, msg, filename, lineno, module, NULL)`
does with a warning (`Python/errors.c:1984`): this is the warnings machinery (filters, registry,
`showwarning`), which the model takes as given. -/
inductive WarnRes where
  /-- Returns 0: shown, ignored or recorded. -/
  | ok
  /-- Raises `SyntaxWarning` (the `error` action of a filter). -/
  | syntaxWarning
  /-- Raises anything else, for instance from a `showwarning` replacement. -/
  | raises (e : PyExc)
  deriving Repr, Inhabited, DecidableEq

/-- The exception the preprocessor leaves set when it returns 0. -/
inductive PreErr where
  /-- `_PyErr_RaiseSyntaxError(msg, filename, lineno, col_offset, end_lineno, end_col_offset)`,
  `Python/errors.c:1987-1992`: the `SyntaxWarning` is replaced by a `SyntaxError` at the
  warning's location. -/
  | syntaxError (w : Warn)
  /-- Any other exception propagates as it is (`Python/errors.c:1994`), and the `RecursionError`
  of `ENTER_RECURSIVE` (`enterRecursive`). -/
  | other (e : PyExc)
  /-- 0 returned with no exception set, which `assert(ret || PyErr_Occurred())`
  (`Python/ast_preprocess.c:992`) rules out; the model never produces it (`CfWarnings`). -/
  | noException
  /-- The model ran out of fuel; never a Python outcome. -/
  | modelFuel
  deriving Repr, Inhabited, DecidableEq

/-- `_PyASTPreprocessState`, `Python/ast_preprocess.c:17-27`. `filename` and `module` are passed
to the warnings machinery only, so they live inside `warnHook`.

`cfArr` is `cf_finally.array`, as a function from the slot number (`_Py_CArray_EnsureCapacity`
only fails on memory, which is out of scope), and `cfUsed` is `cf_finally_used`.

`warnings` lists every warning handed to `PyErr_WarnExplicitObject`, newest first; `warnHook`
says what that call does with a warning, given those before it. `recHook` says what
`Py_EnterRecursiveCall` does when a walk function is entered inside the nodes `path`, innermost
first (`enterRecursive`).

`stop` is the 0 some function returned: `ENTER_RECURSIVE` (`:29-32`), `PUSH_CONTEXT`
(`:109-112`), `BEFORE_RETURN` and `BEFORE_LOOP_EXIT` (`:123-131`) and every `CALL`, `CALL_OPT` and
`CALL_SEQ` (`:408-424`) return it at once, all the way up to `_PyAST_Preprocess`, whose caller
throws the tree away (`compiler_setup`, `Python/compile.c:143-147`). `err` is the exception left
set with it. -/
structure PState where
  optimize : Int := 0
  futureAnnotations : Bool := false
  syntaxCheckOnly : Bool := false
  enableWarnings : Bool := false
  cfArr : Nat → CfCtx := fun _ => default
  cfUsed : Nat := 0
  warnings : List Warn := []
  warnHook : List Warn → Warn → WarnRes := fun _ _ => .ok
  recHook : List Ctor → Option PyExc := fun _ => none
  path : List Ctor := []
  err : Option PreErr := none
  stop : Bool := false
  /-- Set when fuel ran out; never a Python outcome. -/
  fuelOut : Bool := false
  deriving Inhabited

/-- The folder's monad. -/
abbrev FM (α : Type) := StateM PState α

/-- A step of a `astfold_*` case. -/
inductive Step where
  /-- `CALL`, `CALL_OPT` or `CALL_SEQ` on a field, by its ASDL type. -/
  | fld (i : Nat)
  /-- `CALL(astfold_body, ...)` -/
  | body (i : Nat)
  /-- `if (!(ff_features & CO_FUTURE_ANNOTATIONS)) CALL_OPT(...)` -/
  | ann (i : Nat)
  /-- `PUSH_CONTEXT(finally, funcdef, loop)` -/
  | push (fin func loop : Bool)
  /-- `POP_CONTEXT` -/
  | pop

/-- The visits of each `case`, `Python/ast_preprocess.c:521-969`. -/
def visits : Ctor → List Step
  -- astfold_expr
  | .BoolOp => [.fld 1]
  | .NamedExpr => [.fld 1]  -- the value only, `Python/ast_preprocess.c:632-634`
  | .BinOp => [.fld 0, .fld 2]
  | .UnaryOp => [.fld 1]
  | .Lambda => [.fld 0, .fld 1]
  | .IfExp => [.fld 0, .fld 1, .fld 2]
  | .Dict => [.fld 0, .fld 1]
  | .Set => [.fld 0]
  | .ListComp | .SetComp | .GeneratorExp => [.fld 0, .fld 1]
  | .DictComp => [.fld 0, .fld 1, .fld 2]
  | .Await | .Yield | .YieldFrom => [.fld 0]
  | .Compare => [.fld 0, .fld 2]
  | .Call => [.fld 0, .fld 1, .fld 2]
  | .FormattedValue => [.fld 0, .fld 2]
  | .Interpolation => [.fld 0, .fld 3]
  | .JoinedStr | .TemplateStr => [.fld 0]
  | .Attribute => [.fld 0]
  | .Subscript => [.fld 0, .fld 1]
  | .Starred => [.fld 0]
  | .Slice => [.fld 0, .fld 1, .fld 2]
  | .List | .Tuple => [.fld 0]
  -- astfold_keyword, comprehension, arguments, arg, withitem, handler, match_case
  | .keyword_ => [.fld 1]
  | .comprehension_ => [.fld 0, .fld 1, .fld 2]
  | .arguments_ => [.fld 0, .fld 1, .fld 2, .fld 3, .fld 4, .fld 5, .fld 6]
  | .arg_ => [.ann 1]
  | .withitem_ => [.fld 0, .fld 1]
  | .ExceptHandler => [.fld 0, .fld 2]
  | .match_case_ => [.fld 0, .fld 1, .fld 2]
  -- astfold_stmt
  | .FunctionDef | .AsyncFunctionDef =>
    [.fld 6, .fld 1, .push false true false, .body 2, .pop, .fld 3, .ann 4]
  | .ClassDef => [.fld 5, .fld 1, .fld 2, .body 3, .fld 4]
  | .Return => [.fld 0]
  | .Delete => [.fld 0]
  | .Assign => [.fld 0, .fld 1]
  | .AugAssign => [.fld 0, .fld 2]
  | .AnnAssign => [.fld 0, .ann 1, .fld 2]
  | .TypeAlias => [.fld 0, .fld 1, .fld 2]
  | .For | .AsyncFor => [.fld 0, .fld 1, .push false false true, .fld 2, .pop, .fld 3]
  | .While => [.fld 0, .push false false true, .fld 1, .pop, .fld 2]
  | .If => [.fld 0, .fld 1, .fld 2]
  | .With | .AsyncWith => [.fld 0, .fld 1]
  | .Raise => [.fld 0, .fld 1]
  | .Try | .TryStar => [.fld 0, .fld 1, .fld 2, .push true false false, .fld 3, .pop]
  | .Assert => [.fld 0, .fld 1]
  | .Expr => [.fld 0]
  | .Match => [.fld 0, .fld 1]
  -- astfold_pattern; `fold_const_match_patterns` is handled in `foldMatchValue`
  | .MatchSequence => [.fld 0]
  | .MatchMapping => [.fld 1]
  | .MatchClass => [.fld 0, .fld 1, .fld 3]
  | .MatchAs => [.fld 0]
  | .MatchOr => [.fld 0]
  -- astfold_type_param
  | .TypeVar => [.fld 1, .fld 2]
  | .ParamSpec | .TypeVarTuple => [.fld 1]
  | _ => []

/-- `_PyAST_GetDocString`, `Python/ast.c:1101-1115`. -/
def getDocString : List Ast → Option (List Nat)
  | .node .Expr [.node .Constant (.const (.str s) :: _) _] _ :: _ => some s
  | _ => none

/-- `get_cf_finally_top`, `Python/ast_preprocess.c:36-41`: slot `cf_finally_used` of the array. -/
def getCfFinallyTop (st : PState) : CfCtx := st.cfArr st.cfUsed

/-- `push_cf_context`, `Python/ast_preprocess.c:43-57`: `cf_finally_used` is incremented first,
then the slot `get_cf_finally_top` now names is written (slot 0 is never written).
`_Py_CArray_EnsureCapacity` (`:46-48`) fails only on memory, out of scope. -/
def pushCfContext (st : PState) (finally_ funcdef loop : Bool) : PState :=
  let used := st.cfUsed + 1
  let ctx : CfCtx := ⟨finally_, funcdef, loop⟩
  { st with cfUsed := used, cfArr := fun i => if i = used then ctx else st.cfArr i }

/-- `pop_cf_context`, `Python/ast_preprocess.c:59-64` (`assert(state->cf_finally_used > 0)`). -/
def popCfContext (st : PState) : PState := { st with cfUsed := st.cfUsed - 1 }

/-- The message of `control_flow_in_finally_warning`, `"'%s' in a 'finally' block"` (`:69`). -/
def cfMsg (kw : String) : String := s!"'{kw}' in a 'finally' block"

/-- The warning of `control_flow_in_finally_warning` for a statement at `l`: the arguments of
`_PyErr_EmitSyntaxWarning` (`:73-76`); `state->filename` and `state->module` go to the warnings
machinery, `warnHook`. -/
def cfWarnOf (kw : String) (l : Loc) : Warn :=
  (cfMsg kw, l.lineno, l.colOffset + 1, l.endLineno, l.endColOffset + 1)

/-- `control_flow_in_finally_warning`, `Python/ast_preprocess.c:66-79`, with
`_PyErr_EmitSyntaxWarning`, `Python/errors.c:1979-1997`: the warning is handed to the warnings
machinery (`:1984-1985`); if that raises `SyntaxWarning` it becomes a `SyntaxError` at the same
location (`:1987-1993`), any other exception is kept; either way `-1` (`:1994`), so the result is
0 (`false`, `:78`), else 1. `PyUnicode_FromFormat` (`:69-72`) fails only on memory, out of
scope. -/
def controlFlowInFinallyWarning (kw : String) (l : Loc) (st : PState) : PState × Bool :=
  let w := cfWarnOf kw l
  let st' := { st with warnings := w :: st.warnings }
  match st.warnHook st.warnings w with
  | .ok => (st', true)
  | .syntaxWarning => ({ st' with err := some (.syntaxError w) }, false)
  | .raises e => ({ st' with err := some (.other e) }, false)

/-- `before_return`, `Python/ast_preprocess.c:81-93`: 0 exactly when the warning call returned 0
(`:87-89`). -/
def beforeReturn (l : Loc) (st : PState) : PState × Bool :=
  if st.enableWarnings && decide (st.cfUsed > 0) then
    let ctx := getCfFinallyTop st
    if ctx.inFinally && !ctx.inFuncdef then
      let r := controlFlowInFinallyWarning "return" l st
      if !r.2 then (r.1, false) else (r.1, true)
    else (st, true)
  else (st, true)

/-- `before_loop_exit`, `Python/ast_preprocess.c:95-107`: 0 exactly when the warning call
returned 0 (`:101-103`). -/
def beforeLoopExit (l : Loc) (kw : String) (st : PState) : PState × Bool :=
  if st.enableWarnings && decide (st.cfUsed > 0) then
    let ctx := getCfFinallyTop st
    if ctx.inFinally && !ctx.inLoop then
      let r := controlFlowInFinallyWarning kw l st
      if !r.2 then (r.1, false) else (r.1, true)
    else (st, true)
  else (st, true)

/-- Does the walk function of this node kind start with `ENTER_RECURSIVE()`? `astfold_expr`
(`Python/ast_preprocess.c:521`), `astfold_stmt` (`:686`) and `astfold_pattern` (`:907`) do; the
walkers of the other node types (`astfold_arguments`, `astfold_keyword`, ...) do not. -/
def entersRec (c : Ctor) : Bool :=
  match c.asdlType? with
  | some .stmt_ | some .expr_ | some .pattern_ => true
  | _ => false

/-- `ENTER_RECURSIVE()`, `Python/ast_preprocess.c:29-32`: `Py_EnterRecursiveCall(" during
compilation")` (`Python/ceval.c:3547-3550`) compares the machine stack pointer with the thread's
soft limit (`Include/internal/pycore_ceval.h:211-222`, `:233-236`) and past it raises
`RecursionError("Stack overflow (used %d kB) during compilation")` (`Python/ceval.c:297-336`,
raised at `:329-332`); the walk function then returns 0. The stack a call finds depends on the C
frames below it, so the model takes the outcome as given: `recHook` applied to the node kinds the
walk is inside, this one first. `LEAVE_RECURSIVE()` (`:34`) does nothing in 3.15.2
(`Python/ceval.c:3552-3555`, `Include/internal/pycore_ceval.h:256-257`). A stack overflow past
the hard limit is `Py_FatalError` (`Python/ceval.c:306-318`), a crash, out of scope. -/
def enterRecursive (c : Ctor) (st : PState) : PState × Bool :=
  if entersRec c then
    match st.recHook (c :: st.path) with
    | none => (st, true)
    | some e => ({ st with err := some (.other e) }, false)
  else (st, true)

/-- `has_starred`, `Python/ast_preprocess.c:157-168`: the loop over the items, returning at the
first `Starred`. A tuple item is never `NULL` (`validate_exprs`). -/
def hasStarred : List Ast → Bool
  | [] => false
  | e :: es =>
    match e with
    | .node .Starred _ _ => true
    | _ => hasStarred es

/-- The scan loop of `parse_literal`, `Python/ast_preprocess.c:179-191`, from `*ppos`: how many
characters the literal takes (`pos - start`) and `has_percents`. It stops at a `%` not followed by
another `%`, a lone `%` at the end included (`pos+1 < size` fails), or at the end. -/
def literalScan : List Nat → Nat × Bool
  | [] => (0, false)
  | c :: r =>
    if c != 37 then
      let (n, h) := literalScan r
      (n + 1, h)
    else
      match r with
      | 37 :: r' =>
        let (n, _) := literalScan r'
        (n + 2, true)
      | _ => (0, false)

/-- `PyUnicode_Replace(str, "%%", "%", -1)` (`:199-200`): every `%%`, left to right and
non-overlapping, becomes `%`. -/
def replaceDblPercent : List Nat → List Nat
  | 37 :: 37 :: r => 37 :: replaceDblPercent r
  | c :: r => c :: replaceDblPercent r
  | [] => []

/-- `parse_literal`, `Python/ast_preprocess.c:170-211`, on the rest of the format: `none` is the
`NULL` of `pos == start` (`:192-194`, no exception set), else the substring `start..pos`
(`:195`) with `%%` replaced when one was seen (`:197-201`), the `Constant` of `:210`; and the
format from the new `*ppos` (`:191`). Allocation failures (`:202-209`) are out of scope. -/
def parseLiteral (fmt : List Nat) : Option (List Nat) × List Nat :=
  let (n, hasPercents) := literalScan fmt
  if n = 0 then (none, fmt)
  else
    let str := fmt.take n
    (some (if hasPercents then replaceDblPercent str else str), fmt.drop n)

/-- Is the next character a digit? -/
@[inline] def isD (c : Nat) : Bool := 48 ≤ c && c ≤ 57

/-- The digit loop of `simple_format_arg_parse`: at most `MAXDIGITS - 1` digits followed by
another character, or `none`. Returns the value, the next character and the rest. -/
def digitsLoop (ch : Nat) (rest : List Nat) (v digits : Nat) : Nat → Option (Nat × Nat × List Nat)
  | 0 => none
  | f + 1 =>
    if isD ch then
      match rest with
      | [] => none
      | c :: r =>
        if digits + 1 ≥ 3 then none
        else digitsLoop c r (v * 10 + (ch - 48)) (digits + 1) f
    else some (v, ch, rest)

/-- The flags loop of `simple_format_arg_parse`: returns `ljust` and the first other
character. -/
def flagsLoop : List Nat → Bool → Option (Bool × Nat × List Nat)
  | [], _ => none
  | c :: r, lj =>
    if c == 45 then flagsLoop r true
    else if c == 43 || c == 32 || c == 35 || c == 48 then flagsLoop r lj
    else some (lj, c, r)

/-- The width block of `simple_format_arg_parse`, `Python/ast_preprocess.c:242-252`: digits read
into `*width` (left at the caller's `-1` otherwise), then the character after them. -/
def widthPart (ch : Nat) (rest : List Nat) : Option (Int × Nat × List Nat) :=
  if isD ch then
    match digitsLoop ch rest 0 0 5 with
    | some (v, c, r) => some ((v : Int), c, r)
    | none => none
  else some (-1, ch, rest)

/-- The precision block, `Python/ast_preprocess.c:254-267`: after a `.` the next character
(`NEXTC`, which fails at the end), `*prec = 0`, then digits; without `.` the caller's `-1`. -/
def precPart (ch : Nat) (rest : List Nat) : Option (Int × Nat × List Nat) :=
  if ch == 46 then
    match rest with
    | [] => none
    | c :: r =>
      if isD c then
        match digitsLoop c r 0 0 5 with
        | some (v, c', r') => some ((v : Int), c', r')
        | none => none
      else some (0, c, r)
  else some (-1, ch, rest)

/-- `simple_format_arg_parse`, `Python/ast_preprocess.c:215-273`: the flags (`:230-241`), the
width, the precision, and `*spec` (`:268-270`). Returns `(spec, ljust, width, prec, rest)`, width
and prec `-1` when absent; `none` is the 0 of a `NEXTC` past the end or of a third digit. Of the
flags only `F_LJUST` is read later. -/
def simpleFormatArgParse (s : List Nat) : Option (Nat × Bool × Int × Int × List Nat) :=
  match flagsLoop s false with
  | none => none
  | some (lj, ch, rest) =>
    match widthPart ch rest with
    | none => none
    | some (width, ch, rest) =>
      match precPart ch rest with
      | none => none
      | some (prec, ch, rest) => some (ch, lj, width, prec, rest)

/-- A `Constant` the preprocessor synthesizes, at location `-1`. -/
def constAtM1 (s : List Nat) : Ast :=
  .node .Constant [.const (.str s), .null] (some ⟨-1, -1, -1, -1⟩)

/-- `parse_format`, `Python/ast_preprocess.c:275-316`: the spec text of `:284-292`, `format_spec` left
`NULL` when it is empty (`:293-307`), and the `FormattedValue` at the location of the item (`:308-311`). -/
def parseFormat (s : List Nat) (arg : Ast) : Option (Ast × List Nat) := do
  let (spec, lj, width, prec, rest) ← simpleFormatArgParse s
  if spec == 115 || spec == 114 || spec == 97 then
    let w := if !lj && width > 0 then ">" else ""
    let w := if width ≥ 0 then w ++ toString width else w
    let w := if prec ≥ 0 then w ++ "." ++ toString prec else w
    let fs : Ast := if w.isEmpty then .null else constAtM1 (w.toList.map Char.toNat)
    let l := match arg with
      | .node _ _ (some l) => l
      | _ => default
    some (.node .FormattedValue [arg, .int spec, fs] (some l), rest)
  else none

/-- `if (lit) asdl_seq_SET(seq, seq->size++, lit);` (`Python/ast_preprocess.c:331-333`). -/
def pushLit (lit : Option (List Nat)) (acc : List Ast) : List Ast :=
  match lit with
  | some l => constAtM1 l :: acc
  | none => acc

/-- The loop of `optimize_format`, `Python/ast_preprocess.c:319-368`: `none` leaves the
node as it is. -/
def formatLoop : Nat → List Nat → List Ast → List Ast → Option (List Ast)
  | 0, _, _, _ => none
  | f + 1, fmt, elts, acc =>
    let (lit, rest) := parseLiteral fmt
    let acc := pushLit lit acc
    match rest with
    | [] => if elts.isEmpty then some acc.reverse else none
    | _ :: after =>
      match elts with
      | [] => none
      | e :: es =>
        match parseFormat after e with
        | some (x, r) => formatLoop f r es (x :: acc)
        | none => none

/-- `fold_binop`, `Python/ast_preprocess.c:370-393`: in syntax-check mode nothing (`:373-375`);
otherwise, for a `Constant` left operand (`:379-381`), `Mod`, a `Tuple` right operand, a `str`
constant (the validator admits exact `str` only, so `PyUnicode_Check` is a match on `.str`) and
no starred item (`:384-390`), `optimize_format`; when that leaves the node, or anything else, the
node stays. The checks of `:379` and `:384-387` read fields only, so their order is not
observable; they are one pattern here. -/
def foldBinop (st : PState) (node : Ast) : Ast :=
  if st.syntaxCheckOnly then node else
  match node with
  | .node .BinOp [.node .Constant (.const (.str fmt) :: _) _, .node .Mod _ _,
      .node .Tuple (.seq elts :: _) _] l =>
    if hasStarred elts then node else
    match formatLoop (fmt.length + 2) fmt elts [] with
    | some seq => .node .JoinedStr [.seq seq] l
    | none => node
  | _ => node

/-- Sign bit of a binary64. -/
def signBit : Nat := 0x8000000000000000

/-- `PyNumber_Negative` on a constant, `none` on `TypeError`. -/
def negConst : PyConst → Option PyConst
  | .int v => some (.int (-v))
  | .float b => some (.float (b ^^^ signBit))
  | .complex r i => some (.complex (r ^^^ signBit) (i ^^^ signBit))
  | .true_ => some (.int (-1))
  | .false_ => some (.int 0)
  | _ => none

/-- `PyNumber_Positive` on a constant, `none` on `TypeError`. A bool becomes an int. -/
def posConst : PyConst → Option PyConst
  | .int v => some (.int v)
  | .float b => some (.float b)
  | .complex r i => some (.complex r i)
  | .true_ => some (.int 1)
  | .false_ => some (.int 0)
  | _ => none

/-- `PyNumber_Negative` (`neg`) or `PyNumber_Positive` of a constant: `TypeError` when it is not a
number. -/
def numUnary (neg : Bool) (v : PyConst) : Py PyConst :=
  match if neg then negConst v else posConst v with
  | some c => .ok c
  | none => .error (.typeError (if neg then "~bad operand type for unary -" else "~bad operand type for unary +"))

/-- An `int` or a `bool`, as an integer. -/
def intOf : PyConst → Option Int
  | .int v => some v
  | .true_ => some 1
  | .false_ => some 0
  | _ => none

/-- An `int`, `bool` or `float` as a double: `PyLong_AsDouble` rounds to nearest, ties to even, and
raises when that is past the largest double (`Objects/longobject.c:3592`). Anything else: the
`TypeError` that ends in `binary_op1` when both sides answer `NotImplemented`. -/
def realToDouble (c : PyConst) : Py F64 :=
  match intOf c, c with
  | some v, _ =>
    if (F64.ofInt v).isInf then .error (.overflowError "int too large to convert to float")
    else .ok (F64.ofInt v)
  | none, .float b => .ok (F64.ofBits b)
  | none, _ => .error (.typeError "~unsupported operand type(s)")

/-- `PyNumber_Add` (`add`) or `PyNumber_Subtract` of two constants. Two integers: `long_add`,
`long_sub`. A complex operand: `COMPLEX_BINOP` (`Objects/complexobject.c:696-732`) with
`_Py_c_sum`, `_Py_rc_sum`, `_Py_cr_sum` and the `diff` ones (`:31-78`), so a real operand touches the
real part only, and `real - complex` negates the imaginary part. Two reals of which one is a
`float`: `float_add`, `float_sub`. `str`, `bytes` and `tuple` concatenate. The sign and payload of a
NaN are not modelled (`F64.qnan`). `_PyAST_Validate` lets only a real and a complex reach this
(`ensure_literal_complex`, `Python/ast.c:445-483`); on what it refuses the model is not claimed (two
frozensets subtract in C). -/
def numBinary (add : Bool) (l r : PyConst) : Py PyConst :=
  let op : F64 → F64 → F64 := fun x y => if add then x.add y else x.sub y
  match l, r with
  | .complex a b, .complex c d =>
    .ok (.complex (op (.ofBits a) (.ofBits c)).bits (op (.ofBits b) (.ofBits d)).bits)
  | .complex a b, r =>
    match realToDouble r with
    | .ok y => .ok (.complex (op (.ofBits a) y).bits b)
    | .error e => .error e
  | l, .complex c d =>
    match realToDouble l with
    | .ok x => .ok (.complex (op x (.ofBits c)).bits (if add then d else d ^^^ signBit))
    | .error e => .error e
  | .str a, .str b => if add then .ok (.str (a ++ b)) else .error (.typeError "~unsupported operand type(s)")
  | .bytes a, .bytes b =>
    if add then .ok (.bytes (a ++ b)) else .error (.typeError "~unsupported operand type(s)")
  | .tuple a, .tuple b =>
    if add then .ok (.tuple (a ++ b)) else .error (.typeError "~unsupported operand type(s)")
  | l, r =>
    match intOf l, intOf r with
    | some a, some b => .ok (.int (if add then a + b else a - b))
    | _, _ =>
      match realToDouble l with
      | .error e => .error e
      | .ok x =>
        match realToDouble r with
        | .error e => .error e
        | .ok y => .ok (.float (op x y).bits)

/-- `make_const`, `Python/ast_preprocess.c:133-153`, on the node and what the computation of `val`
gave. `val == NULL` (`:138-144`): a `KeyboardInterrupt` stays set and 0 is returned (`.error`); any
other exception is cleared and 1 is returned with the node as it was. A value (`:149-152`): the node
becomes `Constant(val, kind=NULL)` and keeps its location. `_PyArena_AddPyObject` (`:145-148`) fails
only on memory, out of scope. `PyErr_ExceptionMatches` also takes subclasses of `KeyboardInterrupt`;
an exception is its class name here. -/
def makeConst (node : Ast) (val : Py PyConst) : Py Ast :=
  match val with
  | .error e => if e.className = "KeyboardInterrupt" then .error e else .ok node
  | .ok v =>
    match node with
    | .node _ _ l => .ok (.node .Constant [.const v, .null] l)
    | a => .ok a

/-- The node after a `make_const` that returned 1. -/
def made (node : Ast) (r : Py Ast) : Ast :=
  match r with
  | .ok a => a
  | .error _ => node

/-- `op == USub` is `-`, `op == UAdd` is `+` (`Python/ast_preprocess.c:870-874`). -/
def signOp : Ctor → Option Bool
  | .USub => some true
  | .UAdd => some false
  | _ => none

/-- `op == Add`, `op == Sub` (`Python/ast_preprocess.c:882`). -/
def sumOp : Ctor → Option Bool
  | .Add => some true
  | .Sub => some false
  | _ => none

/-- `fold_const_match_patterns`, `Python/ast_preprocess.c:861-899`; `.error` is the 0 of
`make_const` with its exception, passed on by the recursive `CALL` (`:885`). The fuel is above the
depth of the left operands. -/
def foldConst (st : PState) : Nat → Ast → Py Ast
  | 0, e => .ok e
  | f + 1, e =>
    -- :863-865
    if st.syntaxCheckOnly then .ok e else
    match e with
    -- :868-878
    | .node .UnaryOp [.node op _ _, .node .Constant (.const v :: _) _] _ =>
      match signOp op with
      | some neg => makeConst e (numUnary neg v)
      | none => .ok e
    -- :879-894
    | .node .BinOp [left, .node op ofs ol, .node .Constant (.const rv :: rk) rl] l =>
      match sumOp op with
      | some add =>
        match foldConst st f left with
        | .error x => .error x
        | .ok left' =>
          let e' := .node .BinOp [left', .node op ofs ol, .node .Constant (.const rv :: rk) rl] l
          match left' with
          | .node .Constant (.const lv :: _) _ => makeConst e' (numBinary add lv rv)
          | _ => .ok e'
      | none => .ok e
    -- :895-898
    | _ => .ok e

theorem numUnary_error (neg : Bool) (v : PyConst) (e : PyExc) (h : numUnary neg v = .error e) :
    e.className ≠ "KeyboardInterrupt" := by
  unfold numUnary at h
  split at h
  · cases h
  · cases h
    simp [PyExc.className]

theorem realToDouble_error (v : PyConst) (e : PyExc) (h : realToDouble v = .error e) :
    e.className ≠ "KeyboardInterrupt" := by
  unfold realToDouble at h
  split at h
  · split at h
    · cases h; simp [PyExc.className]
    · cases h
  · cases h
  · cases h; simp [PyExc.className]

theorem numBinary_error (add : Bool) (l r : PyConst) (e : PyExc) (h : numBinary add l r = .error e) :
    e.className ≠ "KeyboardInterrupt" := by
  unfold numBinary at h
  dsimp only at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; exact realToDouble_error _ _ (by assumption))
    | (cases h; simp [PyExc.className]; done)

theorem makeConst_ok (node : Ast) (val : Py PyConst)
    (h : ∀ e, val = .error e → e.className ≠ "KeyboardInterrupt") : ∃ a, makeConst node val = .ok a := by
  unfold makeConst
  split
  · exact ⟨node, by simp [h _ rfl]⟩
  · split <;> exact ⟨_, rfl⟩

/-- `fold_const_match_patterns` always returns 1: negation, sum and difference of constants raise
`TypeError` or `OverflowError` only, which `make_const` clears. -/
theorem foldConst_ok (st : PState) : ∀ (f : Nat) (e : Ast), ∃ a, foldConst st f e = .ok a
  | 0, e => ⟨e, rfl⟩
  | f + 1, e => by
    unfold foldConst
    split
    · exact ⟨_, rfl⟩
    · split
      · split
        · exact makeConst_ok _ _ (fun e h => numUnary_error _ _ e h)
        · exact ⟨_, rfl⟩
      · split
        · rename_i left _ _ _ _ _ _ _ _ _ _
          obtain ⟨a, ha⟩ := foldConst_ok st f left
          rw [ha]
          dsimp only
          split
          · exact makeConst_ok _ _ (fun e h => numBinary_error _ _ _ e h)
          · exact ⟨_, rfl⟩
        · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩

/-- The node after `fold_const_match_patterns`, which always returns 1 (`foldConst_ok`). -/
def foldMatchValue (st : PState) (f : Nat) (e : Ast) : Ast := made e (foldConst st f e)

/-- The shifting loop of `stmt_seq_remove_item`, `Python/ast_preprocess.c:433-436`: for `i` from
`idx` while `i < len - 1`, item `i` takes item `i + 1`. The fuel is the length. -/
def shiftDown : Nat → Nat → List Ast → List Ast
  | 0, _, s => s
  | f + 1, i, s => if i + 1 < s.length then shiftDown f (i + 1) (s.set i (s.getD (i + 1) .null)) else s

/-- `stmt_seq_remove_item`, `Python/ast_preprocess.c:427-439`: `none` is the 0 returned for an index
past the end (`:430-432`, no exception set); otherwise the loop, then `size--` (`:437`). -/
def stmtSeqRemoveItem (stmts : List Ast) (idx : Nat) : Option (List Ast) :=
  if idx ≥ stmts.length then none
  else some (shiftDown stmts.length idx stmts).dropLast

theorem eraseIdx_set_succ : ∀ (s : List Ast) (i : Nat), i + 1 < s.length →
    (s.set i (s.getD (i + 1) .null)).eraseIdx (i + 1) = s.eraseIdx i
  | [], _, h => by simp at h
  | [_], _, h => by simp at h
  | a :: b :: t, 0, _ => by simp
  | a :: b :: t, i + 1, h => by
    have h' : i + 1 < (b :: t).length := by simp at h ⊢; omega
    have ih := eraseIdx_set_succ (b :: t) i h'
    simp only [List.getD_cons_succ, List.set_cons_succ, List.eraseIdx_cons_succ] at ih ⊢
    rw [ih]

theorem dropLast_eq_eraseIdx : ∀ (s : List Ast), s ≠ [] → s.dropLast = s.eraseIdx (s.length - 1)
  | [], h => absurd rfl h
  | [_], _ => by simp
  | a :: b :: t, _ => by
    have ih := dropLast_eq_eraseIdx (b :: t) (by simp)
    simp only [List.dropLast_cons_cons, List.length_cons] at ih ⊢
    have e : t.length + 1 + 1 - 1 = (t.length + 1 - 1) + 1 := by omega
    rw [e, List.eraseIdx_cons_succ, ih]

theorem shiftDown_spec : ∀ (f i : Nat) (s : List Ast), i < s.length → s.length ≤ i + 1 + f →
    (shiftDown f i s).dropLast = s.eraseIdx i
  | 0, i, s, h1, h2 => by
    have e : i = s.length - 1 := by omega
    rw [shiftDown, e]
    exact dropLast_eq_eraseIdx s (by intro h; rw [h] at h1; simp at h1)
  | f + 1, i, s, h1, h2 => by
    rw [shiftDown]
    split
    · rename_i h3
      rw [shiftDown_spec f (i + 1) _ (by simp; omega) (by simp; omega)]
      exact eraseIdx_set_succ s i h3
    · have e : i = s.length - 1 := by omega
      rw [e]
      exact dropLast_eq_eraseIdx s (by intro h; rw [h] at h1; simp at h1)

/-- `stmt_seq_remove_item` removes item `idx` and keeps the others in order, or refuses an index
past the end. -/
theorem stmtSeqRemoveItem_spec (s : List Ast) (i : Nat) :
    stmtSeqRemoveItem s i = if i < s.length then some (s.eraseIdx i) else none := by
  unfold stmtSeqRemoveItem
  by_cases h : i < s.length
  · simp only [show ¬ (i ≥ s.length) by omega, ↓reduceIte,
      shiftDown_spec s.length i s h (by omega), h]
  · simp only [show i ≥ s.length by omega, h, ↓reduceIte]

/-- `remove_docstring`, `Python/ast_preprocess.c:441-464`, at index 0: a lone statement becomes
`pass` at its start, 4 columns wide (`:446-458`); otherwise `stmt_seq_remove_item(stmts, idx)`
(`:463`), which cannot fail there since the body has two statements or more. Every statement has a
location in C; for one without (`none`) the `pass` has none either. -/
def removeDocstring (stmts : List Ast) : List Ast :=
  match stmts with
  | [.node _ _ l] =>
    [.node .Pass [] (l.map fun l => ⟨l.lineno, l.colOffset, l.lineno, l.colOffset + 4⟩)]
  | _ => (stmtSeqRemoveItem stmts 0).getD []

/-- "Turn a constant folded string expression statement into a JoinedStr so that it is not
mistaken for a docstring", the end of `astfold_body`, `Python/ast_preprocess.c:478-492`: the value of
the first statement goes into a `JoinedStr` at the statement's location. -/
def hideDocstring : List Ast → List Ast
  | .node .Expr [v] l :: rest => .node .Expr [.node .JoinedStr [.seq [v]] l] l :: rest
  | xs => xs

/-- `BEFORE_RETURN` and `BEFORE_LOOP_EXIT` (`Python/ast_preprocess.c:123-131`), the checks the
`Return_kind`, `Break_kind` and `Continue_kind` cases of `astfold_stmt` make before anything else
(`:719-722`, `:818-823`): the result of `before_return` or `before_loop_exit`, whose 0 makes
`astfold_stmt` return 0 (`nodeEnter`). A statement the parser makes always has a location; one
without (hand-built, `none` here) is not checked. -/
def preVisit (c : Ctor) (l : Option Loc) : FM Bool := fun s =>
  match c, l with
  | .Return, some loc => let r := beforeReturn loc s; (r.2, r.1)
  | .Break, some loc => let r := beforeLoopExit loc "break" s; (r.2, r.1)
  | .Continue, some loc => let r := beforeLoopExit loc "continue" s; (r.2, r.1)
  | _, _ => (true, s)

/-- What a walk function does before its children: nothing once a 0 is on its way up (`stop`:
the caller's `CALL` has already returned); then `ENTER_RECURSIVE` (`enterRecursive`), whose 0 is
returned at once (`:30-31`); then, inside this node (`path`), `BEFORE_RETURN` or
`BEFORE_LOOP_EXIT` (`preVisit`), whose 0 is returned at once (`:124-125`, `:129-130`). `false`
is that 0, with `stop` set. -/
def nodeEnter (c : Ctor) (l : Option Loc) (s : PState) : PState × Bool :=
  if s.stop then (s, false) else
  let e := enterRecursive c s
  if !e.2 then ({ e.1 with stop := true }, false) else
  let p := preVisit c l { e.1 with path := c :: s.path }
  if !p.1 then ({ p.2 with stop := true }, false) else (p.2, true)

/-- The patterns' values: `CALL(fold_const_match_patterns, ...)` for `MatchValue`
(`Python/ast_preprocess.c:909-911`) and `CALL_SEQ(fold_const_match_patterns, ...)` for the keys of
`MatchMapping` (`:918`), a `NULL` key skipped. C folds the keys before it walks the sub-patterns
(`:919`), the model after. That order has no effect: the function reads the key and
`syntax_check_only` only, and always returns 1 (`foldConst_ok`). -/
def mappingKeys (st : PState) (f : Nat) (c : Ctor) (fs : List Ast) : List Ast :=
  match c, fs with
  | .MatchValue, [v] => [foldMatchValue st (f + 1) v]
  | .MatchMapping, [.seq keys, ps, rest] =>
    [.seq (keys.map (foldMatchValue st (f + 1))), ps, rest]
  | _, _ => fs

/-- What a node's own `case` does after its children: `fold_binop` (`Python/ast_preprocess.c:529`), and
the `Name_kind` case (`:622-631`): in syntax-check mode nothing; for `__debug__` in `Load` context
`make_const(node_, PyBool_FromLong(!state->optimize), ctx_)`. -/
def postFold (st : PState) (c : Ctor) (fs : List Ast) (l : Option Loc) : Ast :=
  match c with
  | .BinOp => foldBinop st (.node c fs l)
  | .Name =>
    if st.syntaxCheckOnly then .node c fs l else
    match fs with
    | [.ident id, .node .Load _ _] =>
      if id == "__debug__".toList.map Char.toNat then
        made (.node c fs l) (makeConst (.node c fs l) (.ok (if st.optimize == 0 then .true_ else .false_)))
      else .node c fs l
    | _ => .node c fs l
  | _ => .node c fs l

mutual
  /-- `astfold_expr`, `astfold_stmt` and the rest: `nodeEnter`, the node's `visits`, then its own
  rule. On a 0 the node is left as it is: C returns at once, and every caller throws the tree
  away. -/
  def fold : Nat → Ast → FM Ast
    | 0, e => fun s => (e, { s with fuelOut := true })
    | f + 1, e =>
      match e with
      | .node c fs l => fun s =>
        let p := nodeEnter c l s
        if !p.2 then (.node c fs l, { p.1 with path := s.path }) else
        let r := runSteps f (visits c) fs p.1
        (postFold r.2 c (mappingKeys r.2 f c r.1) l, { r.2 with path := s.path })
      | .seq xs => fun s =>
        let r := foldList f xs s
        (.seq r.1, r.2)
      | a => fun s => (a, s)

  /-- `CALL_SEQ`: elements in order, `NULL` skipped. -/
  def foldList : Nat → List Ast → FM (List Ast)
    | 0, xs => fun s => (xs, { s with fuelOut := true })
    | _ + 1, [] => fun s => ([], s)
    | f + 1, x :: xs => fun s =>
      let r1 := fold f x s
      let r2 := foldList f xs r1.2
      (r1.1 :: r2.1, r2.2)

  /-- `astfold_body`, `Python/ast_preprocess.c:466-494`. -/
  def foldBody : Nat → List Ast → FM (List Ast)
    | 0, xs => fun s => (xs, { s with fuelOut := true })
    | f + 1, stmts => fun st =>
      let doc := (getDocString stmts).isSome
      let strip := doc && decide (st.optimize ≥ 2)
      let doc' := if strip then false else doc
      let r := foldList f (if strip then removeDocstring stmts else stmts) st
      if !doc' && (getDocString r.1).isSome then (hideDocstring r.1, r.2) else r

  /-- Run a `visits` row over the fields. -/
  def runSteps : Nat → List Step → List Ast → FM (List Ast)
    | 0, _, fs => fun s => (fs, { s with fuelOut := true })
    | _ + 1, [], fs => fun s => (fs, s)
    | f + 1, s :: rest, fs => fun st =>
      match s with
      | .fld i =>
        let r := fold f (fs.getD i .null) st
        runSteps f rest (fs.set i r.1) r.2
      | .body i =>
        match fs.getD i .null with
        | .seq xs =>
          let r := foldBody f xs st
          runSteps f rest (fs.set i (.seq r.1)) r.2
        | x =>
          let r := fold f x st
          runSteps f rest (fs.set i r.1) r.2
      | .ann i =>
        if st.futureAnnotations then runSteps f rest fs st
        else
          let r := fold f (fs.getD i .null) st
          runSteps f rest (fs.set i r.1) r.2
      | .push a b c => runSteps f rest fs (pushCfContext st a b c)
      | .pop => runSteps f rest fs (popCfContext st)
end

/-- `astfold_mod`, `Python/ast_preprocess.c:497-516`. -/
def foldMod (fuel : Nat) (m : Ast) : FM Ast := fun st =>
  match m with
  | .node .Module (b :: rest) l =>
    let r := foldBody fuel (seqL b) st
    (.node .Module (.seq r.1 :: rest) l, r.2)
  | .node .Interactive [b] l =>
    let r := foldList fuel (seqL b) st
    (.node .Interactive [.seq r.1] l, r.2)
  | .node .Expression [b] l =>
    let r := fold fuel b st
    (.node .Expression [r.1] l, r.2)
  | m => (m, st)

/-- `FUTURE_*` names accepted by `future_check_features`, `Python/future.c`. -/
def knownFutures : List (List Nat) :=
  ["nested_scopes", "generators", "division", "absolute_import", "with_statement",
   "print_function", "unicode_literals", "barry_as_FLUFL", "generator_stop",
   "annotations"].map (·.toList.map Char.toNat)

/-- An exception with a source range and no text, as `PyErr_RangedSyntaxLocationObject`
leaves it for a file that does not exist. -/
structure FutureError where
  msg : String
  loc : Loc
  deriving Repr, Inhabited

/-- `%.Ns` of `PyUnicode_FromFormat`, `unicode_fromformat_write_utf8`,
`Objects/unicodeobject.c:2623-2661`: at most `n` bytes, and an incomplete UTF-8 sequence at the
cut is dropped (`pconsumed`), so the longest prefix of whole characters whose encoding fits in
`n` bytes. A feature name is an identifier, so its UTF-8 (`PyUnicode_AsUTF8`, `future.c:18`) is
valid and has no NUL. The same cut as `TypeObj.truncUtf8`. -/
def truncUtf8 : Nat → List Char → List Char
  | _, [] => []
  | n, c :: cs => if c.utf8Size ≤ n then c :: truncUtf8 (n - c.utf8Size) cs else []

/-- `future_check_features`, `Python/future.c:9-62`. Returns whether `annotations` was seen.
An unknown feature is named with `UNDEFINED_FUTURE_FEATURE`, `"future feature %.100s is not
defined"` (`:6`, raised at `:51-52`). -/
def futureCheckFeatures (names : List Ast) : Except FutureError Bool :=
  names.foldlM (init := false) fun acc a =>
    match a with
    | .node _ (.ident n :: _) l =>
      let loc := l.getD default
      if n == "annotations".toList.map Char.toNat then .ok true
      else if knownFutures.contains n then .ok acc
      else if n == "braces".toList.map Char.toNat then .error ⟨"not a chance", loc⟩
      else
        let bs := truncUtf8 100 (n.map Char.ofNat)
        .error ⟨"future feature " ++ String.ofList bs ++ " is not defined", loc⟩
    | _ => .ok acc

/-- The statement loop of `future_parse`. -/
def futureLoop : List Ast → Bool → Except FutureError Bool
  | [], acc => .ok acc
  | .node .ImportFrom [.ident mod, names, .int 0, _] _ :: rest, acc =>
    if mod == "__future__".toList.map Char.toNat then
      match futureCheckFeatures (seqL names) with
      | .ok a => futureLoop rest (acc || a)
      | .error e => .error e
    else .ok acc
  | _ :: _, acc => .ok acc

/-- `future_parse`, `Python/future.c:65-106`. -/
def futureParse (m : Ast) : Except FutureError Bool :=
  match m with
  | .node .Module (b :: _) _ | .node .Interactive (b :: _) _ =>
    let body := seqL b
    futureLoop (if (getDocString body).isSome then body.drop 1 else body) false
  | _ => .ok false

/-! ### The warning calls change only `warnings` and `err` -/

theorem cfw_shape (kw : String) (l : Loc) (st : PState) :
    ∃ w e, (controlFlowInFinallyWarning kw l st).1 = { st with warnings := w, err := e } := by
  unfold controlFlowInFinallyWarning
  dsimp only
  split
  · exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩

theorem beforeReturn_shape (l : Loc) (st : PState) :
    ∃ w e, (beforeReturn l st).1 = { st with warnings := w, err := e } := by
  unfold beforeReturn
  split
  · dsimp only
    split
    · split
      · exact cfw_shape _ _ _
      · exact cfw_shape _ _ _
    · exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩

theorem beforeLoopExit_shape (l : Loc) (kw : String) (st : PState) :
    ∃ w e, (beforeLoopExit l kw st).1 = { st with warnings := w, err := e } := by
  unfold beforeLoopExit
  split
  · dsimp only
    split
    · split
      · exact cfw_shape _ _ _
      · exact cfw_shape _ _ _
    · exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩

theorem preVisit_shape (c : Ctor) (l : Option Loc) (st : PState) :
    ∃ w e, (preVisit c l st).2 = { st with warnings := w, err := e } := by
  unfold preVisit
  split
  · exact beforeReturn_shape _ _
  · exact beforeLoopExit_shape _ _ _
  · exact beforeLoopExit_shape _ _ _
  · exact ⟨_, _, rfl⟩

theorem enterRecursive_shape (c : Ctor) (st : PState) :
    ∃ e, (enterRecursive c st).1 = { st with err := e } := by
  unfold enterRecursive
  split
  · split
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem nodeEnter_shape (c : Ctor) (l : Option Loc) (st : PState) :
    ∃ w e b p, (nodeEnter c l st).1 = { st with warnings := w, err := e, stop := b, path := p } := by
  unfold nodeEnter
  split
  · exact ⟨_, _, _, _, rfl⟩
  · obtain ⟨e1, h1⟩ := enterRecursive_shape c st
    dsimp only
    split
    · rw [h1]; exact ⟨_, _, _, _, rfl⟩
    · obtain ⟨w2, e2, h2⟩ := preVisit_shape c l { (enterRecursive c st).1 with path := c :: st.path }
      split
      · rw [h2, h1]; exact ⟨_, _, _, _, rfl⟩
      · rw [h2, h1]; exact ⟨_, _, _, _, rfl⟩

/-- A 0 from `nodeEnter` leaves `stop` set. -/
theorem nodeEnter_stop (c : Ctor) (l : Option Loc) (st : PState) (h : (nodeEnter c l st).2 = false) :
    (nodeEnter c l st).1.stop = true := by
  revert h
  unfold nodeEnter
  split
  · intro _; assumption
  · dsimp only
    split
    · intro _; rfl
    · split
      · intro _; rfl
      · intro h; cases h

/-- `stop` once set stays set through `nodeEnter`. -/
theorem nodeEnter_stop_mono (c : Ctor) (l : Option Loc) (st : PState) (h : st.stop = true) :
    (nodeEnter c l st) = (st, false) := by
  unfold nodeEnter
  simp [h]

/-- The state `_PyAST_Preprocess`, `Python/ast_preprocess.c:974-996`, starts from: zeroed (`memset`,
`:980`), then `filename`, `module`, `optimize`, `ff_features`, `syntax_check_only` and
`enable_warnings` set (`:981-986`; `filename` and `module` reach only the warnings machinery,
`hook`, and of `ff_features` only `CO_FUTURE_ANNOTATIONS` is read, `futureAnnotations`), the
context array initialised (`:987-989`, `cf_finally_used` 0; `_Py_CArray_Init` fails only on
memory). `rec` is what `Py_EnterRecursiveCall` does (`enterRecursive`). -/
def preprocessInit (optimize : Int) (futureAnnotations syntaxCheckOnly enableWarnings : Bool)
    (hook : List Warn → Warn → WarnRes) (rec : List Ctor → Option PyExc) : PState :=
  { optimize := optimize, futureAnnotations := futureAnnotations,
    syntaxCheckOnly := syntaxCheckOnly, enableWarnings := enableWarnings, warnHook := hook,
    recHook := rec }

/-- `_PyAST_Preprocess`, `Python/ast_preprocess.c:974-996`: the state of `preprocessInit`
(`:979-989`), `ret = astfold_mod(...)` (`:991`), the array freed (`:994`), `ret` returned
(`:995`). `ret` is 0 exactly when `stop` is set, and then the exception left set is the result
(`assert(ret || PyErr_Occurred())`, `:992`; `PreErr.noException` if none were); with 1 the
folded tree is. The second part lists every warning handed to the warnings machinery, oldest
first. Fuel is `8 * size + 64`; running out of it is `PreErr.modelFuel`, never a Python
outcome. -/
def pyASTPreprocess (m : Ast) (optimize : Int) (futureAnnotations syntaxCheckOnly enableWarnings : Bool)
    (hook : List Warn → Warn → WarnRes) (rec : List Ctor → Option PyExc) :
    Except PreErr Ast × List Warn :=
  let st := preprocessInit optimize futureAnnotations syntaxCheckOnly enableWarnings hook rec
  let r := foldMod (8 * astSize m + 64) m st
  ((if r.2.fuelOut then .error .modelFuel else
    if r.2.stop then .error (r.2.err.getD .noException)
    else .ok r.1), r.2.warnings.reverse)

/-- `_PyCompile_AstPreprocess`, `Python/compile.c:1544-1562`, when the tree is kept:
`optimize` as given (`-1` means `0` here), `no_const_folding` as stated, `enable_warnings` 0, so
no warning is made; the C stack limit is taken as not reached (`fun _ => none`), so the fold
cannot fail. -/
def astPreprocess (m : Ast) (optimize : Int) (syntaxOnly : Bool) :
    Except FutureError Ast := do
  let ann ← futureParse m
  match (pyASTPreprocess m (if optimize == -1 then 0 else optimize) ann syntaxOnly false
      (fun _ _ => .ok) (fun _ => none)).1 with
  | .ok r => return r
  | .error _ => return m

/-- The preprocessing of `compiler_setup`, `Python/compile.c:128-147`: `_PyFuture_FromAST`
(`:129`), then `_PyAST_Preprocess` with `syntax_check_only` 0 and `enable_warnings` 1 (`:143-144`).
`optimize` is `c_optimize`, `-1` already resolved (`:140`); `rec` is what
`Py_EnterRecursiveCall` does (`enterRecursive`). -/
def compilerPreprocess (m : Ast) (optimize : Int) (hook : List Warn → Warn → WarnRes)
    (rec : List Ctor → Option PyExc) :
    Except FutureError (Except PreErr Ast × List Warn) := do
  let ann ← futureParse m
  return pyASTPreprocess m optimize ann false true hook rec

end PyLean.PyGrammar.Check
