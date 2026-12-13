import PyLean.AsyncioFut.TaskG7Diff

/-!
# `tasks.py` group 8 (CPython 3.15.2): `Task.__repr__`, `Task.get_stack`, `Task.print_stack`

`Task.__repr__` (`tasks.py:137-138`) is `base_tasks._task_repr` (`base_tasks.py:28-31`) under
`reprlib.recursive_repr()` (`Lib/reprlib.py:12-30`), over `_task_repr_info` (`base_tasks.py:9-25`),
`base_futures._future_repr_info` (`reprInfo`, `HModel.lean`) and `coroutines._format_coroutine`
(`coroutines.py:57-118`). `Task.get_stack` (`tasks.py:158-179`) is `base_tasks._task_get_stack`
(`base_tasks.py:34-66`); `Task.print_stack` (`tasks.py:181-190`) is `base_tasks._task_print_stack`
(`base_tasks.py:69-94`), with the built-in `print` (`builtin_print_impl`,
`Python/bltinmodule.c:2316-2398`; `PyFile_WriteObject`, `Objects/fileobject.c:107-134`).

**Operations.** Methods of the task (`cancelling`, `done`, `get_name`, `get_stack`), `repr()` and
truth go through `Ops` as everywhere in this world. The rest goes through a `G8` record, and every
theorem quantifies over it: `getattr(o, name)` on any object (so any attribute of a coroutine, code
object, frame or traceback may be missing, raise, run user code or change between two lookups),
`format(v, '')` of an object that is not exactly a `str` (an f-string field or `str.format`; an exact
`str` is used as is, `FORMAT_SIMPLE`, `Python/bytecodes.c`), `limit <= 0` and `limit - 1`,
`file.write(s)` (the lookup of `write` and its call), and three functions of other modules that
`base_tasks` calls: `linecache.checkcache`, `linecache.getline` (the world's file system: any result
or exception, a stated scope limit), `traceback.print_list` and `traceback.format_exception_only`.
The concrete record `g8c` gives the difftest's objects and a model of `print_list`
(`Lib/traceback.py:70-76, 557-573, 575-757, 792-833`) and of `format_exception_only`
(`:204-223, 1133-1166, 1333-1342, 1357-1399`) for the exceptions of this world.

**Scope.** As `TaskModel.lean`. In `_task_print_stack` the filenames hash and compare without
running code (`str`, `int`, `bool`, `None`, `float` and identity-hashed objects; a `list`, `set` or
`dict` filename raises `TypeError("unhashable type: ...")`); `exc.__class__` runs no code. Loops run
on fuel (`fuel8`); a frame chain with a cycle and no limit loops forever in CPython and exhausts the
fuel here.
-/

namespace PyLean.AsyncioFut.H

/-- The operations of group 8 other than `Ops` (see the module docstring). -/
structure G8 where
  /-- `getattr(o, name)` (`PyObject_GetAttr`). -/
  ga : V → String → M V
  /-- `format(v, '')` for a `v` that is not exactly a `str` (`PyObject_Format`). -/
  fmt : V → M String
  /-- `limit <= 0` and its truth (`PyObject_RichCompare(limit, 0, Py_LE)`). -/
  le0 : V → M Bool
  /-- `limit - 1` (`limit -= 1`, `PyNumber_InPlaceSubtract`). -/
  sub1 : V → M V
  /-- `linecache.checkcache(filename)` (`Lib/linecache.py`). -/
  checkcache : V → M Unit
  /-- `linecache.getline(filename, lineno, module_globals)` (`Lib/linecache.py`). -/
  getline : V → V → V → M String
  /-- `file.write(s)`: `PyObject_GetAttr(file, 'write')`, then the call with the `str` `s`. -/
  write : V → String → M Unit
  /-- `traceback.print_list(extracted_list, file=file)`. -/
  printList : List (V × V × V × String) → V → M Unit
  /-- `traceback.format_exception_only(exc.__class__, exc)`: the list of lines. -/
  fmtExcOnly : V → M (List String)

/-- The fuel of the loops of this group. -/
def fuel8 : Nat := 100000

section
variable (P : Ops) (G : G8)

/-- `hasattr(o, name)` (`builtin_hasattr_impl`, `Python/bltinmodule.c`, through
`PyObject_GetOptionalAttr`): `True` when the lookup succeeds, `False` when it raises
`AttributeError`, any other exception propagates. -/
def hasattr8 (o : V) (name : String) : M Bool := do
  match ← capture (G.ga o name) with
  | .ok _ => pure true
  | .error e => if ← isAttrErr e then pure false else raise e

/-- `hasattr(o, name) and o.name`, then the truth of that (an `if`/`elif` condition): the attribute
is looked up twice and its truth taken. -/
def hasTruthy (o : V) (name : String) : M Bool := do
  if ← hasattr8 G o name then P.truth (← G.ga o name) else pure false

/-- An f-string replacement field `{v}` with no format spec (`FORMAT_SIMPLE`): an exact `str` is
used as it is; anything else goes through `format(v, '')`. -/
def fmtS (v : V) : M String :=
  match v with
  | .str s => pure s
  | v => G.fmt v

/-- The nested `get_name(coro)` of `_format_coroutine` (`coroutines.py:60-72`): `__qualname__` when
`hasattr` and its value is true (looked up a third time to bind it), else `__name__` the same way,
else `'<' + type(coro).__name__ + ' without __name__>'`; then `f'{coro_name}()'`. -/
def fcGetName (coro : V) : M String := do
  let nm ← (do
    if ← hasTruthy P G coro "__qualname__" then G.ga coro "__qualname__"
    else if ← hasTruthy P G coro "__name__" then G.ga coro "__name__"
    else pure (.str s!"<{typeName (← getW) coro} without __name__>"))
  pure s!"{← fmtS G nm}()"

/-- The nested `is_running(coro)` (`coroutines.py:74-81`): `coro.cr_running`; on `AttributeError`,
`coro.gi_running`; on `AttributeError` again, `False`. Other exceptions propagate. -/
def fcIsRunning (coro : V) : M V := do
  match ← capture (G.ga coro "cr_running") with
  | .ok v => pure v
  | .error e =>
    if ← isAttrErr e then do
      match ← capture (G.ga coro "gi_running") with
      | .ok v => pure v
      | .error e2 => if ← isAttrErr e2 then pure (.bool false) else raise e2
    else raise e

/-- **`coroutines._format_coroutine(coro)`** (`coroutines.py:57-118`). -/
def formatCoro (coro : V) : M String := do
  assertT (isCoroutine coro)
  let code ← (do
    if ← hasTruthy P G coro "cr_code" then G.ga coro "cr_code"
    else if ← hasTruthy P G coro "gi_code" then G.ga coro "gi_code"
    else pure .none)
  let name ← fcGetName P G coro
  if !(← P.truth code) then do
    if ← P.truth (← fcIsRunning G coro) then pure s!"{name} running" else pure name
  else do
    let frame ← (do
      if ← hasTruthy P G coro "gi_frame" then G.ga coro "gi_frame"
      else if ← hasTruthy P G coro "cr_frame" then G.ga coro "cr_frame"
      else pure .none)
    let fv ← G.ga code "co_filename"
    let tf ← P.truth fv
    let filename := if tf then fv else .str "<empty co_filename>"
    if frame ≠ .none then do
      let ln ← G.ga frame "f_lineno"
      let a ← fmtS G filename
      let b ← fmtS G ln
      pure s!"{name} running at {a}:{b}"
    else do
      let ln ← G.ga code "co_firstlineno"
      let a ← fmtS G filename
      let b ← fmtS G ln
      pure s!"{name} done, defined at {a}:{b}"

/-- `list.insert(i, x)` (`ins1`, `Objects/listobject.c`) for `0 ≤ i`: before item `i`, at the end
when `i` is past it. -/
def pyInsert (l : List String) (i : Nat) (x : String) : List String := l.take i ++ x :: l.drop i

/-- `'name=%r' % v` (`PyUnicode_Format`, `Objects/unicode_format.c:1031-1114`): a tuple supplies its
items as the arguments, so its first item is `repr`'d and the items left over raise
`TypeError('not all arguments converted during string formatting (required 1, got <len>)')`
(`:1094-1101`); any other object (a mapping included) is the one argument. -/
def pctName (v : V) : M String := do
  match v with
  | .tup2 a _ => do
    let _ ← P.repr a
    raiseNew .typeE "not all arguments converted during string formatting (required 1, got 2)"
  | .tup4 a _ _ _ => do
    let _ ← P.repr a
    raiseNew .typeE "not all arguments converted during string formatting (required 1, got 4)"
  | v => do pure s!"name={← P.repr v}"

/-- **`base_tasks._task_repr_info(task)`** (`base_tasks.py:9-25`). -/
def taskReprInfo (i : Nat) : M (List String) := do
  let info ← reprInfo P i
  let info ← (do
    if ← P.truth (← P.meth (.afut i) .cancelling []) then do
      if ← P.truth (← P.meth (.afut i) .done []) then pure info else pure (info.set 0 "cancelling")
    else pure info)
  let info := pyInsert info 1 (← pctName P (← P.meth (.afut i) .getName []))
  let info ← (do
    if (← getTK i).waiter ≠ .none then do
      let r ← P.repr (← getTK i).waiter
      pure (pyInsert info 2 s!"wait_for={r}")
    else pure info)
  if ← P.truth (← getTK i).coro then do
    let c ← formatCoro P G (← getTK i).coro
    pure (pyInsert info 2 s!"coro=<{c}>")
  else pure info

/-- **`Task.__repr__`** (`tasks.py:137-138`) = `base_tasks._task_repr(task)` (`base_tasks.py:28-31`)
under `reprlib.recursive_repr()` (`Lib/reprlib.py:12-30`; key `id(self)`, one thread): a re-entrant
`repr` of the same task gives `'...'`; the key is removed in a `finally`. -/
def taskRepr (i : Nat) : M String := do
  let w ← getW
  if i ∈ w.trOn then pure "..."
  else do
    modW fun w => { w with trOn := i :: w.trOn }
    let r ← capture (do
      let info ← taskReprInfo P G i
      pure s!"<{typeName (← getW) (.afut i)} {" ".intercalate info}>")
    modW fun w => { w with trOn := w.trOn.erase i }
    rethrow r

/-- `[]`: a new `list` object, by its index. -/
def newLstN : M Nat := fun w =>
  ({ w with lists := upd w.lists w.nlists [], nlists := w.nlists + 1 }, .ok w.nlists)

/-- `frames.append(x)` on list object `l`. -/
def lstPush (l : Nat) (x : V) : M Unit :=
  modW fun w => { w with lists := upd w.lists l (w.lists l ++ [x]) }

/-- One `while` loop of `_task_get_stack` (`base_tasks.py:49-55` and `:59-65`): while the cursor
`c` is not `None`: when `limit` is not `None`, stop if `limit <= 0`, else `limit -= 1`; append
`item c` to the list; move the cursor to `next c`. -/
def gsWalk (item next : V → M V) (l : Nat) : Nat → V → V → M Unit
  | 0, _, _ => fuel
  | n + 1, c, limit => do
    if c = .none then pure ()
    else do
      let lim ← (do
        if limit ≠ .none then do
          if ← G.le0 limit then pure none else do pure (some (← G.sub1 limit))
        else pure (some limit))
      match lim with
      | none => pure ()
      | some limit => do
        lstPush l (← item c)
        gsWalk item next l n (← next c) limit

/-- **`base_tasks._task_get_stack(task, limit)`** (`base_tasks.py:34-66`): `frames = []`; the frame
is `task._coro.cr_frame`, `.gi_frame` or `.ag_frame`, the first the coroutine has (`task._coro`
read again for every use), else `None`; a frame walks `f_back` and the list is reversed; with no
frame, `task._exception` not `None` walks its `__traceback__` by `tb_next`, appending each
`tb_frame`. -/
def taskGetStack (i : Nat) (limit : V) : M V := do
  let l ← newLstN
  let f ← (do
    if ← hasattr8 G (← getTK i).coro "cr_frame" then G.ga (← getTK i).coro "cr_frame"
    else if ← hasattr8 G (← getTK i).coro "gi_frame" then G.ga (← getTK i).coro "gi_frame"
    else if ← hasattr8 G (← getTK i).coro "ag_frame" then G.ga (← getTK i).coro "ag_frame"
    else pure .none)
  if f ≠ .none then do
    gsWalk G pure (fun f => G.ga f "f_back") l fuel8 f limit
    modW fun w => { w with lists := upd w.lists l (w.lists l).reverse }
  else if (← getAF i).exc ≠ .none then do
    let tb ← G.ga (← getAF i).exc "__traceback__"
    gsWalk G (fun tb => G.ga tb "tb_frame") (fun tb => G.ga tb "tb_next") l fuel8 tb limit
  else pure ()
  pure (.lst l)

/-- The `print(s, file=file, end=e)` calls of this group (`builtin_print_impl`,
`Python/bltinmodule.c:2316-2398`): `file=None` means `sys.stdout` (read now), and when that is
`None` nothing is written; then `file.write(s)` and `file.write(e)` (`PyFile_WriteObject`,
`Objects/fileobject.c:107-134`: `write` looked up for each call; `str()` of a `str` runs no code). -/
def pyPrint (s : String) (file : V) (e : String) : M Unit := do
  let f ← if file = .none then do pure (← getW).sout else pure file
  if f = .none then pure ()
  else do
    G.write f s
    G.write f e

/-- Whether an object can be hashed without user code; the unhashable built-in containers of this
world (`list`, `set`, `dict`) raise `TypeError` (`PyObject_HashNotImplemented`). -/
def hashable8 : V → Bool
  | .lst _ | .set _ | .ehctx .. | .tdctx .. => false
  | _ => true

/-- `a == b` for the values of this world whose comparison runs no code: numbers (`int`/`bool`) by
value, `str`s by text, `float`s by IEEE equality, anything else by identity (`object.__eq__`). -/
def pyEqV (w : CW) (a b : V) : Bool :=
  match numV a, numV b with
  | some x, some y => x == y
  | _, _ =>
    match a, b with
    | .str x, .str y => x == y
    | .flt x, .flt y => x.eq y
    | _, _ => pyIs w a b

/-- `x in s` for a `set` with members `xs` (`set_contains_key`, `Objects/setobject.c`): hash (an
unhashable `x` raises `TypeError("unhashable type: '<type>'")`), then identity or `==`. -/
def setHas (xs : List V) (x : V) : M Bool := do
  let w ← getW
  if !hashable8 x then raiseNew .typeE s!"unhashable type: '{typeName w x}'"
  else pure (xs.any fun y => pyIs w y x || pyEqV w y x)

/-- The body of `_task_print_stack`'s `for` loop (`base_tasks.py:73-81`) for frame `f`, with
`extracted_list` and `checked` so far. -/
def psItem (acc : List (V × V × V × String) × List V) (f : V) :
    M (List (V × V × V × String) × List V) := do
  let lineno ← G.ga f "f_lineno"
  let co ← G.ga f "f_code"
  let filename ← G.ga co "co_filename"
  let name ← G.ga co "co_name"
  let checked ← (do
    if !(← setHas acc.2 filename) then do
      G.checkcache filename
      pure (acc.2 ++ [filename])
    else pure acc.2)
  let line ← G.getline filename lineno (← G.ga f "f_globals")
  pure (acc.1 ++ [(filename, lineno, name, line)], checked)

/-- `for f in lst:` over list object `l` (`list_iterator`: item `j` of the list as it is when the
iterator reaches it; it stops at the end of the list as it is then). -/
def psLoopL (l : Nat) : Nat → Nat → List (V × V × V × String) × List V →
    M (List (V × V × V × String) × List V)
  | 0, _, _ => fuel
  | n + 1, j, acc => do
    match ((← getW).lists l)[j]? with
    | none => pure acc
    | some f => do psLoopL l n (j + 1) (← psItem G acc f)

/-- `for f in x:` over any other iterable: `Ops.iterL`, then the body for each item. -/
def psLoopIt : List V → List (V × V × V × String) × List V → M (List (V × V × V × String) × List V)
  | [], acc => pure acc
  | f :: fs, acc => do psLoopIt fs (← psItem G acc f)

/-- **`base_tasks._task_print_stack(task, limit, file)`** (`base_tasks.py:69-94`). -/
def taskPrintStack (i : Nat) (limit file : V) : M V := do
  let s ← P.meth (.afut i) .getStack [limit]
  let acc ← (match s with
    | .lst l => psLoopL G l fuel8 0 ([], [])
    | s => do psLoopIt G (← P.iterL s) ([], []))
  let extracted := acc.1
  let exc := (← getAF i).exc
  if extracted.isEmpty then do
    let r ← P.repr (.afut i)
    pyPrint G s!"No stack for {r}" file "\n"
  else if exc ≠ .none then do
    let r ← P.repr (.afut i)
    pyPrint G s!"Traceback for {r} (most recent call last):" file "\n"
  else do
    let r ← P.repr (.afut i)
    pyPrint G s!"Stack for {r} (most recent call last):" file "\n"
  G.printList extracted file
  if exc ≠ .none then do
    let lines ← G.fmtExcOnly exc
    lines.forM fun line => pyPrint G line file ""
  pure .none

end

/-! ## The concrete operations (`g8c`) -/

/-- `getattr(o, name)` for the difftest's objects: a group-8 object answers from its table (the
`j`-th lookup of a name gets answer `j`, the last repeating; a logged object first logs the
lookup); an exception's `__traceback__` is `ExcR.tb`; any other lookup raises `AttributeError`
(scope: the coroutines the model runs, `V.frame`, are not given attributes here). -/
def ga8 (o : V) (name : String) : M V := do
  let w ← getW
  match o with
  | .o8 k _ =>
    let r := w.o8 k
    let j := (w.galog.filter (· == (k, name))).length
    if r.logged then modW fun w => { w with galog := w.galog ++ [(k, name)] }
    match r.attrs.lookup name with
    | some (a :: as) =>
      match ((a :: as)[j]?.getD ((a :: as).getLast (List.cons_ne_nil a as))) with
      | .val v => pure v
      | .err c => raiseNew0 c
    | _ => attrErr o name
  | .exc j => if name = "__traceback__" then pure (w.ex j).tb else attrErr o name
  | o => attrErr o name

/-- `format(v, '')` for the difftest's values: `str(v)` (`int` with the digit limit of `str()`;
the scripted objects' `__repr__` is `<cls>(<k>)`); other objects by `Ops.repr`. -/
def fmt8 (P : Ops) (v : V) : M String := do
  let w ← getW
  match v with
  | .str s => pure s
  | .int k =>
    if intReprRaises w.maxStrDigits k then raiseNew .valueE (intLimitMsg w.maxStrDigits)
    else pure (toString k)
  | .bool b => pure (if b then "True" else "False")
  | .none => pure "None"
  | .o8 k _ => pure s!"{(w.o8 k).cls}({k})"
  | v => P.repr v

/-- `limit <= 0` (`long_richcompare`, `float_richcompare`): `int`/`bool` by value, a `float` exactly
(a NaN compares false); any other type raises
`TypeError("'<=' not supported between instances of '<type>' and 'int'")`. -/
def le08 (v : V) : M Bool := do
  match numV v, v with
  | some k, _ => pure (k ≤ 0)
  | none, .flt x => pure (x.le (PyLean.Binary64.F64.zero false))
  | none, v => raiseNew .typeE s!"'<=' not supported between instances of '{typeName (← getW) v}' and 'int'"

/-- `limit - 1`: `int`/`bool` give an `int`, a `float` the rounded difference `x - 1.0`. -/
def sub18 (v : V) : M V := do
  match numV v, v with
  | some k, _ => pure (.int (k - 1))
  | none, .flt x => pure (.flt (x.sub PyLean.Binary64.F64.one))
  | none, _ => fuel

/-- `linecache.checkcache(filename)` of the world: logged, then raises when the world says so. -/
def cc8 (fn : V) : M Unit := do
  modW fun w => { w with lclog := w.lclog ++ [[fn]] }
  match (← getW).lcChk fn with
  | some c => raiseNew0 c
  | none => pure ()

/-- `linecache.getline(filename, lineno, module_globals)` of the world: logged, then the world's
line or exception. -/
def gl8 (fn ln g : V) : M String := do
  modW fun w => { w with lclog := w.lclog ++ [[fn, ln, g]] }
  match (← getW).lcGet fn ln g with
  | .ok s => pure s
  | .error c => raiseNew0 c

/-- `file.write(s)`: the difftest's `FileW(k)` records `s` unless it has failed: once it holds
`n` strings (`wfail k = some (n, c)`) every write raises `c()`. Any other object: the `write` lookup
(`AttributeError` for the built-in values; a found `write` is out of this record's scope). -/
def write8 (file : V) (s : String) : M Unit := do
  match file with
  | .fobj k =>
    let w ← getW
    match w.wfail k with
    | some (n, c) =>
      if (w.wlog.filter (·.1 == k)).length ≥ n then raiseNew0 c
      else modW fun w => { w with wlog := w.wlog ++ [(k, s)] }
    | none => modW fun w => { w with wlog := w.wlog ++ [(k, s)] }
  | o => do let _ ← ga8 o "write"; fuel

/-! ### `traceback.print_list` -/

/-- Python's whitespace (`Py_UNICODE_ISSPACE`). -/
def isWs (c : Char) : Bool := pyIsSpace c

/-- `str.strip()` (no argument): leading and trailing whitespace removed. -/
def pyStrip (s : List Char) : List Char :=
  ((s.dropWhile isWs).reverse.dropWhile isWs).reverse

/-- `str.isspace()`: non-empty and all whitespace. -/
def pyIsSpaceS (s : List Char) : Bool := !s.isEmpty && s.all isWs

/-- The line boundaries of `str.splitlines` (`Objects/unicodectype.c`, `_PyUnicode_IsLinebreak`). -/
def isLb (c : Char) : Bool :=
  let n := c.toNat
  n == 10 || n == 13 || n == 11 || n == 12 || n == 0x1C || n == 0x1D || n == 0x1E || n == 0x85 ||
  n == 0x2028 || n == 0x2029

/-- `s.splitlines(keepends=True)` (`Objects/stringlib/split.h`, `STRINGLIB(splitlines)`): pieces
ending after each boundary, `\r\n` counting as one. -/
def splitKeep : List Char → List Char → List (List Char)
  | [], cur => if cur.isEmpty then [] else [cur.reverse]
  | '\r' :: '\n' :: cs, cur => ('\n' :: '\r' :: cur).reverse :: splitKeep cs []
  | c :: cs, cur => if isLb c then (c :: cur).reverse :: splitKeep cs [] else splitKeep cs (c :: cur)

/-- `textwrap.indent(text, prefix)` (`Lib/textwrap.py:447-469`, no predicate): the prefix before
every piece of `text.splitlines(True)` that is not whitespace only. -/
def twIndent (text pfx : List Char) : List Char :=
  ((splitKeep text []).map fun l => (if !pyIsSpaceS l then pfx else []) ++ l).flatten

/-- `s.split('\n')`. -/
def splitNl : List Char → List Char → List (List Char)
  | [], cur => [cur.reverse]
  | '\n' :: cs, cur => cur.reverse :: splitNl cs []
  | c :: cs, cur => splitNl cs (c :: cur)

/-- Lexicographic `<` of code-point sequences (Python's `str` order). -/
def ltL : List Char → List Char → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a.toNat < b.toNat then true else if b.toNat < a.toNat then false else ltL as bs

/-- `min`/`max` of a non-empty list of strings by `ltL` (the first of equal ones). -/
def minL : List (List Char) → List Char
  | [] => []
  | x :: xs => xs.foldl (fun m y => if ltL y m then y else m) x
def maxL : List (List Char) → List Char
  | [] => []
  | x :: xs => xs.foldl (fun m y => if ltL m y then y else m) x

/-- The margin loop of `textwrap.dedent` (`Lib/textwrap.py:439-442`): `for margin, c in
enumerate(l1): if c != l2[margin] or c not in ' \t': break`; the final `margin` (0 for an empty
`l1`, the last index when the loop does not break). -/
def marginLoop (l1 l2 : List Char) : Nat → Nat
  | m => match h : l1[m]? with
    | none => if m = 0 then 0 else m - 1
    | some c =>
      have : m < l1.length := (List.getElem?_eq_some_iff.mp h).1
      if l2[m]? ≠ some c || !(c == ' ' || c == '\t') then m else marginLoop l1 l2 (m + 1)
termination_by m => l1.length - m

/-- **`textwrap.dedent(text)`** (`Lib/textwrap.py:416-444`). -/
def twDedent (text : List Char) : List Char :=
  let lines := splitNl text []
  let nb := lines.filter fun l => !l.isEmpty && !pyIsSpaceS l
  let margin := marginLoop (minL nb) (maxL nb) 0
  List.intercalate ['\n'] (lines.map fun l => if !pyIsSpaceS l then l.drop margin else [])

/-- `FrameSummary.line` for a summary built with `line=line` (`Lib/traceback.py:430-436`):
`line.partition("\n")[0].strip()`. -/
def fsLine (line : String) : List Char :=
  pyStrip (line.toList.takeWhile (· ≠ '\n'))

/-- **`StackSummary.format_frame_summary`** (`Lib/traceback.py:575-757`) for a summary built by
`from_list` from `(filename, lineno, name, line)` (no column, no locals; the no-colour theme,
whose strings are empty): `filename.startswith("<stdin-") and filename.endswith('>')` (`:584`;
for a non-`str` filename each method is looked up through `G.ga`, called through `Ops.callF` and
its result tested through `Ops.truth`), `'  File "{}", line {}, in {}\n'.format(...)`, then, when
`textwrap.dedent(line)` is true and has non-whitespace, `textwrap.indent(frame_summary.line, '    ')
+ "\n"`. -/
def fmtFrameSummary (P : Ops) (G : G8) (x : V × V × V × String) : M String := do
  let (filename, lineno, name, line) := x
  let fn ← (match filename with
    | .str s =>
      if s.startsWith "<stdin-" && s.endsWith ">" then pure (.str "<stdin>") else pure (.str s)
    | v => do
      let m ← G.ga v "startswith"
      let r ← P.callF m [.str "<stdin-"]
      if ← P.truth r then
        let m2 ← G.ga v "endswith"
        let r2 ← P.callF m2 [.str ">"]
        if ← P.truth r2 then pure (.str "<stdin>") else pure v
      else pure v)
  let a ← fmtS G fn
  let b ← fmtS G lineno
  let c ← fmtS G name
  let row := s!"  File \"{a}\", line {b}, in {c}\n"
  let d := twDedent line.toList
  if !d.isEmpty && !(pyStrip d).isEmpty then
    pure (row ++ String.ofList (twIndent (fsLine line) "    ".toList) ++ "\n")
  else pure row

/-- `_RECURSIVE_CUTOFF` (`Lib/traceback.py:478`). -/
def recCutoff : Nat := 3

/-- The summary line of `StackSummary.format` for a run of `count` (`:819-823, 829-833`). -/
def repeatLine (count : Nat) : String :=
  let c := count - recCutoff
  s!"  [Previous line repeated {c} more time{if c > 1 then "s" else ""}]\n"

/-- The loop of **`StackSummary.format`** (`Lib/traceback.py:792-833`): `last` holds `last_file`,
`last_line`, `last_name` (`None` at the start); a frame that differs from them (or any of them
`None`) closes the run (with its summary line when the run was longer than 3) and starts a new
one; the 4th and later frames of a run are not shown. -/
def ssFormatLoop (P : Ops) (G : G8) : List (V × V × V × String) → V × V × V → Nat → List String →
    M (List String)
  | [], _, count, result =>
    pure (if count > recCutoff then result ++ [repeatLine count] else result)
  | x :: xs, (lf, ll, ln), count, result => do
    let formatted ← fmtFrameSummary P G x
    let w ← getW
    let neq (a b : V) : Bool := !pyEqV w a b
    let (filename, lineno, name, _) := x
    let fresh := lf = .none || neq lf filename || ll = .none || neq ll lineno || ln = .none || neq ln name
    let (result, last, count) :=
      if fresh then
        ((if count > recCutoff then result ++ [repeatLine count] else result),
          (filename, lineno, name), 0)
      else (result, (lf, ll, ln), count)
    let count := count + 1
    if count > recCutoff then ssFormatLoop P G xs last count result
    else ssFormatLoop P G xs last count (result ++ [formatted])

/-- **`traceback.print_list(extracted_list, file=file)`** (`Lib/traceback.py:70-76`): `file=None`
means `sys.stderr` (read now); `StackSummary.from_list` (`:557-573`) builds the summaries (no code
for 4-tuples), `format()` makes every string first, then each is printed with `end=""`. -/
def printList8 (P : Ops) (G : G8) (xs : List (V × V × V × String)) (file : V) : M Unit := do
  let file ← if file = .none then do pure (← getW).serr else pure file
  let items ← ssFormatLoop P G xs (.none, .none, .none) 0 []
  items.forM fun item => pyPrint G item file ""

/-- **`traceback.format_exception_only(exc.__class__, exc)`** (`Lib/traceback.py:204-223`) for an
exception of this world with no `__cause__`/`__context__` (others are out of this record's scope):
`TracebackException(type(exc), exc, None, compact=True)` (`:1133-1166`) takes `str(exc)` and the
class's `__qualname__`/`__module__`; `exc_type_str` (`:1333-1342`) prefixes the module unless it is
`__main__` or `builtins`; `format_exception_only` (`:1357-1399`) yields
`_format_final_exc_line(stype, str)` (`:228-239`): `stype + "\n"` for an empty `str`, else
`stype + ": " + str + "\n"`; no `__notes__`. -/
def fmtExcOnly8 (v : V) : M (List String) := do
  let w ← getW
  match v with
  | .exc j =>
    let r := w.ex j
    if r.cause ≠ .none || r.ctx ≠ .none then fuel
    else
      let md := typeModule w v
      let stype := if md = "__main__" || md = "builtins" then r.cls.name else md ++ "." ++ r.cls.name
      let s := excStr w v
      pure [if s = "" then stype ++ "\n" else stype ++ ": " ++ s ++ "\n"]
  | _ => fuel

/-- The concrete group-8 operations. `printList` is `printList8` over the same record (fixed point
through `g8base`). -/
def g8base (P : Ops) : G8 :=
  { ga := ga8, fmt := fmt8 P, le0 := le08, sub1 := sub18, checkcache := cc8, getline := gl8,
    write := write8, printList := fun _ _ => pure (), fmtExcOnly := fmtExcOnly8 }

def g8c (P : Ops) : G8 :=
  { g8base P with printList := printList8 P (g8base P) }

end PyLean.AsyncioFut.H
