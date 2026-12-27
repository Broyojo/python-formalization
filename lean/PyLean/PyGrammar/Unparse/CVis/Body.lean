import PyLean.PyGrammar.Unparse.Vis.World
import PyLean.PyGrammar.Unparse.CUnparse

/-!
The functions of Python/ast_unparse.c, CPython 3.15.2, over any nodes and any writer: `aX` is the body of `append_ast_X`.

A node is a C struct with the fields of its kind (`Node`): a list is an `asdl_seq`, `none` a NULL pointer, an operator the number of
the C enum, and a kind or an operator that is not in the enum is there too. A write to a writer, `repr`, `PyUnicode_Replace` and the
calls that go down the tree are any functions of the state, which can fail with any exception. An error indicator that is set
without a failure is a part of that state.

What a function writes is given as the list of its actions: `run W w acts` does them one after the other on the writer `w` up to
the first that fails, whose exception goes out.
-/

namespace PyLean.PyGrammar.Unparse.CVis

open PyLean PyLean.JsonMod PyLean.JsonMod.Any
open PyLean.JsonMod.DecObj (JM Exn Out Then raise bind_run pure_run)

/-! ### Nodes -/

/-- `arg_ty`; `E` are the expressions and `S` the objects. -/
structure Arg (E S : Type) where
  arg : S
  annotation : Option E
/-- `arguments_ty`. -/
structure Args (E S : Type) where
  posonlyargs : List (Arg E S)
  args : List (Arg E S)
  vararg : Option (Arg E S)
  kwonlyargs : List (Arg E S)
  kwDefaults : List (Option E)
  kwarg : Option (Arg E S)
  defaults : List E
/-- `comprehension_ty`. -/
structure Comp (E : Type) where
  target : E
  iter : E
  ifs : List E
  isAsync : Bool
/-- `keyword_ty`. -/
structure Kw (E S : Type) where
  arg : Option S
  value : E

/-- `expr_ty` by its kind, without the contexts. -/
inductive Node (E S : Type) where
  | boolOp (op : Int) (values : List E)
  | namedExpr (target value : E)
  | binOp (left : E) (op : Int) (right : E)
  | unaryOp (op : Int) (operand : E)
  | lambda (args : Args E S) (body : E)
  | ifExp (test body orelse : E)
  | dict (keys : List (Option E)) (values : List E)
  | set (elts : List E)
  | listComp (elt : E) (generators : List (Comp E))
  | setComp (elt : E) (generators : List (Comp E))
  | dictComp (key : E) (value : Option E) (generators : List (Comp E))
  | generatorExp (elt : E) (generators : List (Comp E))
  | await (value : E)
  | yield (value : Option E)
  | yieldFrom (value : E)
  | compare (left : E) (ops : List Int) (comparators : List E)
  | call (func : E) (args : List E) (keywords : List (Kw E S))
  | formattedValue (value : E) (conversion : Int) (spec : Option E)
  | interpolation (value : E) (str : S) (conversion : Int) (spec : Option E)
  | joinedStr (values : List E)
  | templateStr (values : List E)
  | constant (value : S) (kind : Option S)
  | attribute (value : E) (attr : S)
  | subscript (value slice : E)
  | starred (value : E)
  | name (id : S)
  | list (elts : List E)
  | tuple (elts : List E)
  | slice (lower upper step : Option E)
  /-- A kind that is no expression. -/
  | other (kind : Int)

/-- What the functions call: `R` are the writers. -/
structure World (σ R E S : Type) where
  node : E → Node E S
  /-- `PyUnicodeWriter_WriteChar`, `_WriteUTF8` of a C string and `_WriteStr`. -/
  wchar : R → Nat → JM σ S Unit
  wutf8 : R → String → JM σ S Unit
  wstr : R → S → JM σ S Unit
  /-- `PyUnicodeWriter_Create`, `_Finish` and `_Discard`. -/
  create : JM σ S R
  finish : R → JM σ S S
  discard : R → σ → σ
  repr : S → JM σ S S
  /-- `PyUnicode_Replace(o, a, b, -1)`. -/
  replace : S → String → String → JM σ S S
  /-- `PyUnicode_Find(o, "{", 0, 1, 1)`: for an error it is -2 and the error indicator, in the state, is set. -/
  findBrace : S → σ → Int × σ
  /-- The type checks: an exact float that is infinite, an exact complex, an exact int, `Ellipsis`, and the items of an exact tuple. -/
  isInfFloat : S → Bool
  isComplex : S → Bool
  isLong : S → Bool
  isEllipsis : S → Bool
  items : S → Option (List S)
  /-- `append_ast_expr`, `append_fstring_element` and `append_ast_constant`, the calls that go down the tree. -/
  expr : R → E → Int → JM σ S Unit
  elem : R → E → Bool → JM σ S Unit
  const : R → S → JM σ S Unit

/-! ### Actions -/

/-- One call of a function that writes, or the `SystemError` with this text. -/
inductive Act (E S : Type) where
  | chr (c : Nat)
  | text (t : String)
  | str (o : S)
  | expr (e : E) (level : Int)
  | elem (e : E) (spec : Bool)
  | const (o : S)
  | sysErr (m : String)

section
variable {σ R E S α β : Type} (W : World σ R E S) (w : R)

def sysError {α : Type} (m : String) : JM σ S α := raise (.py (.named "SystemError" m))

def step : Act E S → JM σ S Unit
  | .chr c => W.wchar w c
  | .text t => W.wutf8 w t
  | .str o => W.wstr w o
  | .expr e l => W.expr w e l
  | .elem e b => W.elem w e b
  | .const o => W.const w o
  | .sysErr m => sysError m
/-- The actions one after the other, up to the first that fails. -/
def run : List (Act E S) → JM σ S Unit
  | [] => pure ()
  | a :: as => do
    step W w a
    run as

/-! ### Macros and loops -/

/-- `APPEND_STR_IF(cond, str)`. -/
def strIf (c : Bool) (t : String) : JM σ S Unit := if c then W.wutf8 w t else pure ()
/-- `for (i = from; i < from + n; i++) b = f(i, b)`. -/
def loopFrom (f : Nat → β → JM σ S β) : Nat → Nat → β → JM σ S β
  | _, 0, b => pure b
  | i, n + 1, b => do
    let b ← f i b
    loopFrom f (i + 1) n b
/-- `for (i = 0; i < n; i++)`. -/
def cfor (n : Nat) (f : Nat → JM σ S Unit) : JM σ S Unit := loopFrom (fun i _ => f i) 0 n ()
def cforB (n : Nat) (b : β) (f : Nat → β → JM σ S β) : JM σ S β := loopFrom f 0 n b
/-- `asdl_seq_GET(xs, i)`; a read past the end has no outcome here. -/
def get (xs : List α) (i : Nat) : JM σ S α := match xs[i]? with
  | some x => pure x
  | none => raise .fuel
/-- `if (-1 == body) { Discard(w); return NULL; }`. -/
def orDiscard (body : JM σ S Unit) : JM σ S Unit := fun s => match body s with
  | (.ok a, s) => (.ok a, s)
  | (.error e, s) => (.error e, W.discard w s)

/-! ### The bodies -/

/-- `append_repr`, :87-114. -/
def appendRepr (obj : S) : JM σ S Unit := do
  let r ← W.repr obj
  if W.isInfFloat obj || W.isComplex obj then
    let r ← W.replace r "inf" "1e309"
    W.wstr w r
  else W.wstr w r

/-- `append_ast_boolop`, :140-159. -/
def aBoolop (op : Int) (values : List E) (level : Int) : JM σ S Unit := do
  let text := if op == 1 then " and " else " or "
  let pr : Int := if op == 1 then prAnd else prOr
  strIf W w (decide (level > pr)) "("
  cfor values.length fun i => do
    strIf W w (decide (i > 0)) text
    W.expr w (← get values i) (pr + 1)
  strIf W w (decide (level > pr)) ")"

/-- The `switch` of `append_ast_binop`: the text, the precedence and `rassoc`. -/
def binSwitch (op : Int) : Option (String × Int × Bool) :=
  match op with
  | 1 => some (" + ", prArith, false)
  | 2 => some (" - ", prArith, false)
  | 3 => some (" * ", prTerm, false)
  | 4 => some (" @ ", prTerm, false)
  | 5 => some (" / ", prTerm, false)
  | 6 => some (" % ", prTerm, false)
  | 8 => some (" << ", prShift, false)
  | 9 => some (" >> ", prShift, false)
  | 10 => some (" | ", prBor, false)
  | 11 => some (" ^ ", prBxor, false)
  | 12 => some (" & ", prBand, false)
  | 13 => some (" // ", prTerm, false)
  | 7 => some (" ** ", prPower, true)
  | _ => none
/-- `append_ast_binop`, :162-194. -/
def aBinop (left : E) (op : Int) (right : E) (level : Int) : JM σ S Unit :=
  match binSwitch op with
  | none => sysError "unknown binary operator"
  | some (text, pr, rassoc) => do
    strIf W w (decide (level > pr)) "("
    W.expr w left (pr + (if rassoc then 1 else 0))
    W.wutf8 w text
    W.expr w right (pr + (if !rassoc then 1 else 0))
    strIf W w (decide (level > pr)) ")"

/-- `append_ast_unaryop`, :197-218. -/
def aUnaryop (op : Int) (operand : E) (level : Int) : JM σ S Unit :=
  let go (text : String) (pr : Int) : JM σ S Unit := do
    strIf W w (decide (level > pr)) "("
    W.wutf8 w text
    W.expr w operand pr
    strIf W w (decide (level > pr)) ")"
  match op with
  | 1 => go "~" prFactor
  | 2 => go "not " prNot
  | 3 => go "+" prFactor
  | 4 => go "-" prFactor
  | _ => sysError "unknown unary operator"

/-- `append_ast_arg`, :221-231. -/
def aArg (a : Arg E S) : JM σ S Unit := do
  W.wstr w a.arg
  match a.annotation with
  | some e => do
    W.wutf8 w ": "
    W.expr w e prTest
  | none => pure ()

/-- The body of the first loop of `append_ast_args` after the comma, :246-262: the argument, its default and `, /`. -/
def posArg (a : Args E S) (i : Nat) : JM σ S Unit :=
  let npos := a.posonlyargs.length
  if i < npos then do aArg W w (← get a.posonlyargs i) else do aArg W w (← get a.args (i - npos))
def posDefault (a : Args E S) (i : Nat) : JM σ S Unit :=
  let di : Int := (i : Int) - a.posonlyargs.length - a.args.length + a.defaults.length
  if di ≥ 0 then do
    W.wchar w 61
    W.expr w (← get a.defaults di.toNat) prTest
  else pure ()
def posPass (a : Args E S) (i : Nat) : JM σ S Unit := do
  posArg W w a i
  posDefault W w a i
  strIf W w (a.posonlyargs.length != 0 && i + 1 == a.posonlyargs.length) ", /"
/-- The body of the loop over the keyword-only arguments after the comma, :277-287. -/
def kwDefault (a : Args E S) (i : Nat) : JM σ S Unit :=
  let di : Int := (i : Int) - a.kwonlyargs.length + a.kwDefaults.length
  if di ≥ 0 then do
    match ← get a.kwDefaults di.toNat with
    | some d => do
      W.wchar w 61
      W.expr w d prTest
    | none => pure ()
  else pure ()
def kwPass (a : Args E S) (i : Nat) : JM σ S Unit := do
  aArg W w (← get a.kwonlyargs i)
  kwDefault W w a i
/-- The vararg or the bare `*`, :265-271. -/
def starPart (a : Args E S) (first : Bool) : JM σ S Bool :=
  if a.vararg.isSome || a.kwonlyargs.length != 0 then do
    strIf W w (!first) ", "
    W.wutf8 w "*"
    match a.vararg with
      | some v => aArg W w v
      | none => pure ()
    return false
  else pure first
/-- `append_ast_args`, :234-297; the variable `first` goes through the loops. -/
def aArgs (a : Args E S) : JM σ S Unit := do
  let first ← cforB (a.posonlyargs.length + a.args.length) true fun i first => do
    strIf W w (!first) ", "
    posPass W w a i
    return false
  let first ← starPart W w a first
  let first ← cforB a.kwonlyargs.length first fun i first => do
    strIf W w (!first) ", "
    kwPass W w a i
    return false
  match a.kwarg with
  | some k => do
    strIf W w (!first) ", "
    W.wutf8 w "**"
    aArg W w k
  | none => pure ()

/-- `append_ast_lambda`, :300-311. -/
def aLambda (args : Args E S) (body : E) (level : Int) : JM σ S Unit := do
  strIf W w (decide (level > prTest)) "("
  W.wutf8 w (if args.args.length + args.posonlyargs.length != 0 then "lambda " else "lambda")
  aArgs W w args
  W.wutf8 w ": "
  W.expr w body prTest
  strIf W w (decide (level > prTest)) ")"

/-- `append_ast_ifexp`, :314-324. -/
def aIfexp (test body orelse : E) (level : Int) : JM σ S Unit := do
  strIf W w (decide (level > prTest)) "("
  W.expr w body (prTest + 1)
  W.wutf8 w " if "
  W.expr w test (prTest + 1)
  W.wutf8 w " else "
  W.expr w orelse prTest
  strIf W w (decide (level > prTest)) ")"

/-- The body of the loop of `append_ast_dict` after the comma, :337-346. -/
def dictPass (keys : List (Option E)) (values : List E) (i : Nat) : JM σ S Unit := do
  match ← get keys i with
  | some k => do
    W.expr w k prTest
    W.wutf8 w ": "
    W.expr w (← get values i) prTest
  | none => do
    W.wutf8 w "**"
    W.expr w (← get values i) prExpr
/-- `append_ast_dict`, :327-350. -/
def aDict (keys : List (Option E)) (values : List E) : JM σ S Unit := do
  W.wchar w 123
  cfor values.length fun i => do
    strIf W w (decide (i > 0)) ", "
    dictPass W w keys values i
  W.wchar w 125

/-- The loop of `append_ast_set`, `append_ast_list` and `append_ast_tuple`. -/
def elts (xs : List E) : JM σ S Unit :=
  cfor xs.length fun i => do
    strIf W w (decide (i > 0)) ", "
    W.expr w (← get xs i) prTest
/-- `append_ast_set`, :353-365. -/
def aSet (xs : List E) : JM σ S Unit := do
  W.wchar w 123
  elts W w xs
  W.wchar w 125
/-- `append_ast_list`, :368-380. -/
def aList (xs : List E) : JM σ S Unit := do
  W.wchar w 91
  elts W w xs
  W.wchar w 93
/-- `append_ast_tuple`, :383-403. -/
def aTuple (xs : List E) (level : Int) : JM σ S Unit := do
  if xs.length == 0 then W.wutf8 w "()"
  else
    strIf W w (decide (level > prTuple)) "("
    elts W w xs
    strIf W w (xs.length == 1) ","
    strIf W w (decide (level > prTuple)) ")"

/-- `append_ast_comprehension`, :406-421. -/
def aComprehension (g : Comp E) : JM σ S Unit := do
  W.wutf8 w (if g.isAsync then " async for " else " for ")
  W.expr w g.target prTuple
  W.wutf8 w " in "
  W.expr w g.iter (prTest + 1)
  cfor g.ifs.length fun i => do
    W.wutf8 w " if "
    W.expr w (← get g.ifs i) (prTest + 1)
/-- `append_ast_comprehensions`, :424-434. -/
def aComprehensions (gs : List (Comp E)) : JM σ S Unit :=
  cfor gs.length fun i => do aComprehension W w (← get gs i)
/-- `append_ast_genexp`, :437-443, `append_ast_listcomp`, :446-452, and `append_ast_setcomp`, :455-461. -/
def aGenexp (elt : E) (gs : List (Comp E)) : JM σ S Unit := do
  W.wchar w 40
  W.expr w elt prTest
  aComprehensions W w gs
  W.wchar w 41
def aListcomp (elt : E) (gs : List (Comp E)) : JM σ S Unit := do
  W.wchar w 91
  W.expr w elt prTest
  aComprehensions W w gs
  W.wchar w 93
def aSetcomp (elt : E) (gs : List (Comp E)) : JM σ S Unit := do
  W.wchar w 123
  W.expr w elt prTest
  aComprehensions W w gs
  W.wchar w 125
/-- `append_ast_dictcomp`, :464-478. -/
def aDictcomp (key : E) (value : Option E) (gs : List (Comp E)) : JM σ S Unit := do
  W.wchar w 123
  match value with
  | some v => do
    W.expr w key prTest
    W.wutf8 w ": "
    W.expr w v prTest
  | none => do
    W.wutf8 w "**"
    W.expr w key prTest
  aComprehensions W w gs
  W.wchar w 125

/-- The `switch` of `append_ast_compare`. -/
def cmpSwitch (op : Int) : Option String :=
  match op with
  | 1 => some " == "
  | 2 => some " != "
  | 3 => some " < "
  | 4 => some " <= "
  | 5 => some " > "
  | 6 => some " >= "
  | 7 => some " is "
  | 8 => some " is not "
  | 9 => some " in "
  | 10 => some " not in "
  | _ => none
/-- `append_ast_compare`, :481-542. -/
def aCompare (left : E) (ops : List Int) (comparators : List E) (level : Int) : JM σ S Unit := do
  strIf W w (decide (level > prCmp)) "("
  W.expr w left (prCmp + 1)
  cfor comparators.length fun i => do
    match cmpSwitch (← get ops i) with
    | none => sysError "unexpected comparison kind"
    | some op => do
      W.wutf8 w op
      W.expr w (← get comparators i) (prCmp + 1)
  strIf W w (decide (level > prCmp)) ")"

/-- `append_ast_keyword`, :545-560. -/
def aKeyword (k : Kw E S) : JM σ S Unit := do
  match k.arg with
  | none => W.wutf8 w "**"
  | some a => do
    W.wstr w a
    W.wchar w 61
  W.expr w k.value prTest
/-- `append_ast_call`, :563-595. -/
def aCall (func : E) (args : List E) (kws : List (Kw E S)) : JM σ S Unit := do
  W.expr w func prAtom
  let general : JM σ S Unit := do
    W.wchar w 40
    let first ← cforB args.length true fun i first => do
      strIf W w (!first) ", "
      W.expr w (← get args i) prTest
      return false
    let _ ← cforB kws.length first fun i first => do
      strIf W w (!first) ", "
      aKeyword W w (← get kws i)
      return false
    W.wchar w 41
  if args.length == 1 && kws.length == 0 then
    match W.node (← get args 0) with
    | .generatorExp elt gs => aGenexp W w elt gs
    | _ => general
  else general

/-- `escape_braces`, :598-611. -/
def escapeBraces (orig : S) : JM σ S S := do
  let t ← W.replace orig "{" "{{"
  W.replace t "}" "}}"
/-- `append_fstring_unicode`, :614-624. -/
def fstringUnicode (o : S) : JM σ S Unit := do
  let e ← escapeBraces W o
  W.wstr w e

/-- `build_ftstring_body`, :650-669. -/
def buildBody (values : List E) (spec : Bool) : JM σ S S := do
  let b ← W.create
  cfor values.length fun i => do orDiscard W b do W.elem b (← get values i) spec
  W.finish b
/-- `append_templatestr`, :672-687. -/
def templateStr (values : List E) : JM σ S Unit := do
  let body ← buildBody W values false
  W.wutf8 w "t"
  appendRepr W w body
/-- `append_joinedstr`, :690-710. -/
def joinedStr (values : List E) (spec : Bool) : JM σ S Unit := do
  let body ← buildBody W values spec
  if !spec then
    W.wutf8 w "f"
    appendRepr W w body
  else W.wstr w body

/-- `PyUnicode_Find(str, "{", 0, 1, 1)`, which never fails as a step: an error is a result and an error indicator that is set. -/
def find (o : S) : JM σ S Int := fun s => (.ok (W.findBrace o s).1, (W.findBrace o s).2)
/-- `append_interpolation_str`, :713-728. The result of `PyUnicode_Find` is only compared with 0. -/
def interpStr (o : S) : JM σ S Unit := do
  let i ← find W o
  W.wutf8 w (if i == 0 then "{ " else "{")
  W.wstr w o
/-- `expr_as_unicode`, :1017-1029. -/
def exprAsUnicode (e : E) (level : Int) : JM σ S S := do
  let b ← W.create
  orDiscard W b (W.expr b e level)
  W.finish b
/-- `_PyAST_ExprAsUnicode`, :1032-1035. -/
def pyAstExprAsUnicode (e : E) : JM σ S S := exprAsUnicode W e prTest
/-- `append_interpolation_value`, :731-742. -/
def interpValue (e : E) : JM σ S Unit := do
  let t ← exprAsUnicode W e (prTest + 1)
  interpStr W w t
/-- `append_interpolation_conversion`, :745-769. -/
def interpConversion (c : Int) : JM σ S Unit :=
  if c < 0 then pure ()
  else match c with
    | 97 => W.wutf8 w "!a"
    | 114 => W.wutf8 w "!r"
    | 115 => W.wutf8 w "!s"
    | _ => sysError "unknown f-value conversion kind"
/-- `append_interpolation_format_spec`, :772-782. -/
def interpSpec (e : Option E) : JM σ S Unit :=
  match e with
  | some e => do
    W.wchar w 58
    W.elem w e true
  | none => pure ()
/-- `append_interpolation`, :785-800. -/
def interpolation (o : S) (conversion : Int) (spec : Option E) : JM σ S Unit := do
  interpStr W w o
  interpConversion W w conversion
  interpSpec W w spec
  W.wutf8 w "}"
/-- `append_formattedvalue`, :803-818. -/
def formattedValue (value : E) (conversion : Int) (spec : Option E) : JM σ S Unit := do
  interpValue W w value
  interpConversion W w conversion
  interpSpec W w spec
  W.wchar w 125

/-- `append_fstring_element`, :627-645. -/
def fstringElement (e : E) (spec : Bool) : JM σ S Unit :=
  match W.node e with
  | .constant v _ => fstringUnicode W w v
  | .joinedStr vs => joinedStr W w vs spec
  | .templateStr vs => templateStr W w vs
  | .formattedValue v c f => formattedValue W w v c f
  | .interpolation _ o c f => interpolation W w o c f
  | _ => sysError "unknown expression kind inside f-string or t-string"

/-- `append_ast_constant`, :821-839. -/
def aConstant (o : S) : JM σ S Unit := do
  match W.items o with
  | some xs => do
    W.wchar w 40
    cfor xs.length fun i => do
      strIf W w (decide (i > 0)) ", "
      W.const w (← get xs i)
    strIf W w (xs.length == 1) ","
    W.wchar w 41
  | none => appendRepr W w o

/-- `append_ast_attribute`, :842-859. -/
def aAttribute (value : E) (attr : S) : JM σ S Unit := do
  W.expr w value prAtom
  let period := match W.node value with
    | .constant v _ => if W.isLong v then " ." else "."
    | _ => "."
  W.wutf8 w period
  W.wstr w attr
/-- `append_ast_slice`, :862-879. -/
def aSlice (lower upper step : Option E) : JM σ S Unit := do
  match lower with
    | some e => W.expr w e prTest
    | none => pure ()
  W.wchar w 58
  match upper with
    | some e => W.expr w e prTest
    | none => pure ()
  match step with
    | some e => do
      W.wchar w 58
      W.expr w e prTest
    | none => pure ()
/-- `append_ast_subscript`, :882-888. -/
def aSubscript (value slice : E) : JM σ S Unit := do
  W.expr w value prAtom
  W.wchar w 91
  W.expr w slice prTuple
  W.wchar w 93
/-- `append_ast_starred`, :891-896. -/
def aStarred (value : E) : JM σ S Unit := do
  W.wchar w 42
  W.expr w value prExpr
/-- `append_ast_yield`, :899-908. -/
def aYield (value : Option E) : JM σ S Unit :=
  match value with
  | none => W.wutf8 w "(yield)"
  | some v => do
    W.wutf8 w "(yield "
    W.expr w v prTest
    W.wchar w 41
/-- `append_ast_yield_from`, :911-916. -/
def aYieldFrom (value : E) : JM σ S Unit := do
  W.wutf8 w "(yield from "
  W.expr w value prTest
  W.wchar w 41
/-- `append_ast_await`, :919-926. -/
def aAwait (value : E) (level : Int) : JM σ S Unit := do
  strIf W w (decide (level > prAwait)) "("
  W.wutf8 w "await "
  W.expr w value prAtom
  strIf W w (decide (level > prAwait)) ")"
/-- `append_named_expr`, :929-937. -/
def aNamedExpr (target value : E) (level : Int) : JM σ S Unit := do
  strIf W w (decide (level > prTuple)) "("
  W.expr w target prAtom
  W.wutf8 w " := "
  W.expr w value prAtom
  strIf W w (decide (level > prTuple)) ")"

/-- `append_ast_expr`, :940-1014. -/
def aExpr (e : E) (level : Int) : JM σ S Unit :=
  match W.node e with
  | .boolOp op vs => aBoolop W w op vs level
  | .binOp l op r => aBinop W w l op r level
  | .unaryOp op v => aUnaryop W w op v level
  | .lambda a b => aLambda W w a b level
  | .ifExp t b o => aIfexp W w t b o level
  | .dict ks vs => aDict W w ks vs
  | .set xs => aSet W w xs
  | .generatorExp x gs => aGenexp W w x gs
  | .listComp x gs => aListcomp W w x gs
  | .setComp x gs => aSetcomp W w x gs
  | .dictComp k v gs => aDictcomp W w k v gs
  | .yield v => aYield W w v
  | .yieldFrom v => aYieldFrom W w v
  | .await v => aAwait W w v level
  | .compare l ops cs => aCompare W w l ops cs level
  | .call f as ks => aCall W w f as ks
  | .constant v kind =>
    if W.isEllipsis v then W.wutf8 w "..."
    else do
      match kind with
        | some k => W.wstr w k
        | none => pure ()
      aConstant W w v
  | .joinedStr vs => joinedStr W w vs false
  | .templateStr vs => templateStr W w vs
  | .formattedValue v c f => formattedValue W w v c f
  | .interpolation _ o c f => interpolation W w o c f
  | .attribute v a => aAttribute W w v a
  | .subscript v s => aSubscript W w v s
  | .starred v => aStarred W w v
  | .slice a b c => aSlice W w a b c
  | .name id => W.wstr w id
  | .list xs => aList W w xs
  | .tuple xs => aTuple W w xs level
  | .namedExpr t v => aNamedExpr W w t v level
  | .other _ => sysError "unknown expression kind"

end
end PyLean.PyGrammar.Unparse.CVis
