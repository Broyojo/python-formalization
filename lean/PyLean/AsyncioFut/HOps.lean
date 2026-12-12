import PyLean.AsyncioFut.HModel

/-!
# `ops0`: the dispatch of CPython's own classes

`ops0 n` resolves `o.m(...)` for `_PyFuture`s, `concurrent.futures.Future`s, the difftest's
event loops (a `BaseEventLoop` without debug, see `HModel.lean`) and sets, calls user callables
`CB(k)` and the closures of `_chain_future`, and renders `repr`, `sorted`, `o[k]`, 
`_format_callback_source` for the objects of this world. `n` bounds the nesting of calls (a
callback that completes a future that runs a callback ...); `PyExc`-style fuel exhaustion raises
`ECls.modelFuel`, never a Python outcome.
-/

namespace PyLean.AsyncioFut.H

/-- `repr(s)` for a `str`: `unicode_repr` (`Objects/unicodeobject.c:12707-12795` with
`Objects/stringlib/repr.h:8-95`), modelled in `UnicodeObj.Repr`: the text is quoted with `"` when
it contains `'` and no `"`, else with `'`; the chosen quote, `\\`, tab, newline, carriage return,
other C0 controls and DEL are escaped, and a non-printable non-ASCII character (Unicode database)
becomes `\xhh`, `\uhhhh` or `\Uhhhhhhhh`. A Lean `String` holds no lone surrogate (scope). -/
def reprStr (s : String) : String :=
  String.ofList ((PyLean.UnicodeObj.unicodeRepr (PyLean.UnicodeObj.lit s)).map Char.ofNat)

/-- The digit limit of `int.__repr__` (`Objects/longobject.c:2119-2135, 2137-2145, 2207-2217`,
`long_to_decimal_string_internal`): with `L = sys.get_int_max_str_digits()` and `size_a` the
number of 30-bit digits, the quick pre-check raises when `size_a >= 73`, `L > 0` and
`L / 90 <= (size_a - 11) / 10`; a number of more than 1000 30-bit digits then goes to
`_pylong.int_to_decimal_string` with no further check; otherwise the exact length is checked
(more than 640 characters, `L > 0` and more than `L` digits without the sign). -/
def intReprRaises (maxd : Nat) (k : Int) : Bool :=
  let n := k.natAbs
  let sizeA := if n = 0 then 0 else n.log2 / 30 + 1
  let digits := (toString n).length
  let strlen := digits + (if k < 0 then 1 else 0)
  (decide (sizeA ≥ 73) && decide (maxd > 0) && decide (maxd / 90 ≤ (sizeA - 11) / 10)) ||
  (decide (sizeA ≤ 1000) && decide (strlen > 640) && decide (maxd > 0) && decide (digits > maxd))

def intLimitPre (maxd : Nat) : String :=
  s!"Exceeds the limit ({maxd} digits) for integer string conversion; use "

/-- `_MAX_STR_DIGITS_ERROR_FMT_TO_STR` (`Objects/longobject.c:33`). -/
def intLimitMsg (maxd : Nat) : String :=
  intLimitPre maxd ++ "sys.set_int_max_str_digits()" ++ " to increase the limit"

/-- `repr()` of the objects whose `repr` runs no further `repr` and cannot fail: `None`, `bool`,
an `int` (when it is within the digit limit, see `repr0`), `str`, the difftest's `CB(k)` and
`HLoop` (their `__repr__`). Other objects are not rendered by this function (`~`). -/
def brepr1 : V → String
  | .none => "None"
  | .bool b => if b then "True" else "False"
  | .int i => toString i
  | .str s => reprStr s
  | .ucb k => s!"CB({k})"
  | .loop _ => "<HLoop>"
  | _ => "~"

/-- `repr()` of the objects other than asyncio futures, for an exception whose arguments are all
rendered by `brepr1` (`BaseException_repr`, see `repr0`). -/
def brepr (w : CW) : V → String
  | .exc i =>
    let r := w.ex i
    match r.args with
    | [a] => r.cls.name ++ "(" ++ brepr1 a ++ ")"
    | [] => r.cls.name ++ "()"
    | args => r.cls.name ++ "(" ++ ", ".intercalate (args.map brepr1) ++ ")"
  | v => brepr1 v

/-- `_format_callback_source(cb, ())` (`format_helpers.py:10-19, 22-27, 51-67`): a function's
`__qualname__` and source position, else `repr(cb)`; `()` for the (non-debug) arguments. For
`CB(k)`, `hasattr(func, '__qualname__')` (`:57`) runs the class's `__getattr__`, which applies
the hook `CW.cbMut` holds for `k` (if any) and raises `AttributeError`; `hasattr` swallows an
`AttributeError` (the hook's own or one from the hook's operation) and lets any other
exception propagate; then `hasattr(func, '__name__')` (`:59`, no hook) fails too and `repr(func)` (`:62`) is
`CB(k)`; `_get_function_source` finds no function. -/
def fmtCb0 (v : V) : M String :=
  match v with
  | .ucb k => do
    match (← getW).cbMut.lookup k with
    | none => pure ()
    | some (i, m) =>
      match ← capture (applyMut i m) with
      | .ok _ => pure ()
      | .error e => if ← isAttrErr e then pure () else raise e
    pure s!"CB({k})()"
  | .checkCancel .. => pure "_chain_future.<locals>._call_check_cancel() at futures.py:394"
  | .callSetState .. => pure "_chain_future.<locals>._call_set_state() at futures.py:401"
  | .setStateFn => pure "_chain_future.<locals>._set_state() at futures.py:388"
  | v => do pure (brepr (← getW) v ++ "()")

def truth0 (v : V) : M Bool := do
  let w ← getW
  match v with
  | .none => pure false
  | .bool b => pure b
  | .int i => pure (i ≠ 0)
  | .str s => pure (s ≠ "")
  | .set s | .fset s => pure !(w.sets s).isEmpty
  | _ => pure true

def getA0 (o : V) (a : Attr) : M V := do
  match o, a with
  | .afut i, .getLoop => pure (.bound (.afut i) .getLoop)
  | .afut i, .cancel => pure (.bound (.afut i) .cancel)
  | .afut i, .loop => pure (← getAF i).loop
  | .afut i, .blocking => pure (← getAF i).blocking
  | .afut i, .awaitedBy => pure (← getAF i).awaitedBy
  | .cfut j, .cancel => pure (.bound (.cfut j) .cancel)
  | .loop l, .callSoonThreadsafe => do
    if (← getLp l).noCst then attrErr (.loop l) "call_soon_threadsafe"
    else pure (.bound (.loop l) .callSoonThreadsafe)
  | .duck _, .blocking => pure (.bool false)
  | .duck k, .getLoop => pure (.bound (.duck k) .getLoop)
  | o, a => attrErr o a.pyName

def setA0 (o : V) (a : Attr) (v : V) : M Unit := do
  match o, a with
  | .afut i, .awaitedBy => modAF i fun y => { y with awaitedBy := v }
  | o, a => attrErr o a.pyName

def unpack0 (v : V) : M (V × V × V × V) :=
  match v with
  | .tup4 a b c d => pure (a, b, c, d)
  | _ => raiseNew .typeE "~cannot unpack"

def iterL0 (v : V) : M (List V) := do
  let w ← getW
  match v with
  | .set s | .fset s => pure (w.sets s)
  | .tup4 .. | .ehctx .. => pure (contElems w v)
  | _ => raiseNew .typeE "~object is not iterable"

def gel0 : M V := do
  let w ← getW
  if w.running ≠ .none then pure w.running
  else raiseNew .runtime "~There is no current event loop in thread"

/-- `call_soon`/`call_soon_threadsafe` (`base_events.py:822-839, 851-856, 875-887`; `_check_closed`,
`:553-555`). -/
def loopCallSoon (l : Nat) (ts : Bool) (fn : V) (args : List V) (ctx : V) : M V := do
  let x ← getLp l
  if x.closed then raiseNew .runtime "Event loop is closed"
  else do
    modLp l fun y => { y with ready := y.ready ++ [{ fn, args, ctx, ts }] }
    pure .none

/-- `loop.create_future()`: `_PyFuture(loop=loop)`, whose `__init__` binds `_callbacks` to a new
list (`futures.py:90`). -/
def createFuture0 (l : Nat) : M V := fun w =>
  ({ w with af := upd w.af w.naf { loop := .loop l, cbs := some w.ncbl }, naf := w.naf + 1,
            cbl := upd w.cbl w.ncbl [], ncbl := w.ncbl + 1 },
   .ok (.afut w.naf))

section
variable (P : Ops)

def meth0 (o : V) (m : Meth) (args : List V) : M V :=
  match o, m, args with
  | .afut i, .cancelled, [] => afCancelled i
  | .afut i, .done, [] => afDone i
  | .afut i, .cancel, [] => afCancel P i .none
  | .afut i, .cancel, [msg] => afCancel P i msg
  | .afut i, .result, [] => afResult P i
  | .afut i, .exception, [] => afException P i
  | .afut i, .setResult, [v] => afSetResult P i v
  | .afut i, .setException, [v] => afSetException P i v
  | .afut i, .addDoneCallback, [fn] => afAddDoneCallback P i fn
  | .afut i, .getLoop, [] => afGetLoop i
  | .afut i, .makeCancelledError, [] => afMakeCancelledError i
  | .afut i, .scheduleCallbacks, [] => afSchedule P i
  | .cfut j, .cancel, [] => cfCancel P j
  | .cfut j, .cancelled, [] => do
    let c ← getCF j
    pure (.bool (c.st = .cancelled ∨ c.st = .notified))
  | .cfut j, .done, [] => do
    let c ← getCF j
    pure (.bool (c.st = .cancelled ∨ c.st = .notified ∨ c.st = .finished))
  | .cfut j, .setRunningOrNotifyCancel, [] => cfSetRunning j
  | .cfut j, .setResult, [v] => cfSet P j true v
  | .cfut j, .setException, [v] => cfSet P j false v
  | .cfut j, .getSnapshot, [] => cfSnapshot j
  | .cfut j, .result, [] => cfResult j true
  | .cfut j, .exception, [] => cfResult j false
  | .cfut j, .addDoneCallback, [fn] => cfAddDoneCallback P j fn
  | .loop l, .callSoon, [cb, arg, ctx] => loopCallSoon l false cb [arg] ctx
  | .loop l, .callSoonThreadsafe, cb :: args => do
    if (← getLp l).noCst then attrErr (.loop l) "call_soon_threadsafe"
    else loopCallSoon l true cb args .none
  | .loop l, .isClosed, [] => do pure (.bool (← getLp l).closed)
  | .loop l, .createFuture, [] => createFuture0 l
  | .loop l, .callExceptionHandler, [c] => do
    modLp l fun y => { y with handled := y.handled ++ [c] }
    pure .none
  | .set s, .add, [x] => do
    let w ← getW
    if x ∈ w.sets s then pure .none
    else do
      modW fun w => { w with sets := upd w.sets s (w.sets s ++ [x]) }
      pure .none
  | .duck k, .getLoop, [] => pure (.loop k)
  | .duck _, .addDoneCallback, [_] => pure .none
  | .set s, .discard, [x] => do
    modW fun w => { w with sets := upd w.sets s ((w.sets s).erase x) }
    pure .none
  | o, m, _ => attrErr o m.pyName

def callF0 (f : V) (args : List V) : M V := do
  match f, args with
  | .ucb k, [x] => do
    modW fun w => { w with calls := w.calls ++ [(k, x)] }
    let w ← getW
    match w.raisers.lookup k with
    | some c => raiseNew0 c
    | none => pure .none
  | .checkCancel s sl, [d] => callCheckCancel P s sl d
  | .callSetState d dl, [s] => callSetState P d dl s
  | .setStateFn, [f, o] => setState P f o
  | .bound o m, args => P.meth o m args
  | f, _ => do
    let w ← getW
    raiseNew .typeE s!"'{typeName w f}' object is not callable"

/-- `repr` of each element in order (`tuple_repr`'s loop, `Objects/tupleobject.c:321-335`); the
first exception propagates. -/
def reprList : List V → M (List String)
  | [] => pure []
  | a :: as => do
    let r ← P.repr a
    let rs ← reprList as
    pure (r :: rs)

/-- `repr(o)`: a future's `__repr__`; an `int` beyond the digit limit raises `ValueError`
(`intReprRaises`); an exception object is `BaseException_repr` (`Objects/exceptions.c:185-202`):
`_PyType_Name` (the class `__name__`), then for exactly one argument `%s(%R)` of it, else `%s%R` of
the `args` tuple (`tuple_repr`, `Objects/tupleobject.c:286-353`: `()` when empty, else `(`, the
`repr`s joined by `, `, `)`), each `repr` in order through `Ops.repr` (it may raise, and recurse).
Scope: `tuple_repr`'s `Py_ReprEnter` cycle text `(...)` is not modelled; it needs an exception
whose `args` contain itself, which no operation of this world builds (the model exhausts its
fuel instead). -/
def repr0 (v : V) : M String := do
  match v with
  | .afut i => afRepr P i
  | .int k => do
    let w ← getW
    if intReprRaises w.maxStrDigits k then raiseNew .valueE (intLimitMsg w.maxStrDigits)
    else pure (toString k)
  | .exc j => do
    let r := (← getW).ex j
    let name := r.cls.name
    match r.args with
    | [a] => do pure (name ++ "(" ++ (← P.repr a) ++ ")")
    | [] => pure (name ++ "()")
    | args => do
      let rs ← reprList P args
      pure (name ++ "(" ++ ", ".intercalate rs ++ ")")
  | v => pure (brepr (← getW) v)

end

/-- `sorted(o)` for the built-in containers of this world: one element or fewer is returned as
is; `int`/`bool` elements or `str` elements are compared by value (a stable sort); any other mix
compares two objects without an order and raises `TypeError`. -/
def numKey : V → Option Int
  | .int k => some k
  | .bool b => some (if b then 1 else 0)
  | _ => none

def strKey : V → Option String
  | .str s => some s
  | _ => none

def sorted0 (v : V) : M (List V) := do
  let w ← getW
  match v with
  | .set _ | .fset _ | .tup4 .. | .ehctx .. =>
    let xs := contElems w v
    if xs.length ≤ 1 then pure xs
    else if xs.all (fun x => (numKey x).isSome) then
      pure (xs.mergeSort fun a b => decide ((numKey a).getD 0 ≤ (numKey b).getD 0))
    else if xs.all (fun x => (strKey x).isSome) then
      pure (xs.mergeSort fun a b => !decide ((strKey b).getD "" < (strKey a).getD ""))
    else raiseNew .typeE "~'<' not supported between instances of"
  | _ => raiseNew .typeE s!"'{typeName w v}' object is not iterable"

/-- `o[k]` for the dict an `ehctx` stands for and for a 4-tuple. -/
def getItem0 (o k : V) : M V := do
  let w ← getW
  match o, k with
  | .ehctx msg e f tb, .str key =>
    if key = "message" then pure (.str msg)
    else if key = "exception" then pure e
    else if key = "future" then pure f
    else match key, tb with
      | "source_traceback", some fr => pure (.stack fr)
      | _, _ => raise (← newExc { cls := .keyE, args := [k] })
  | .ehctx .., _ => raise (← newExc { cls := .keyE, args := [k] })
  | .tup4 a b c d, .int i =>
    let l := [a, b, c, d]
    let j := if i < 0 then i + 4 else i
    if h : 0 ≤ j ∧ j < 4 then pure (l[j.toNat]'(by simp [l]; omega))
    else raiseNew .indexE "tuple index out of range"
  | _, _ => raiseNew .typeE s!"'{typeName w o}' object is not subscriptable"

def opsFuel : Ops where
  meth _ _ _ := fuel
  getA := getA0
  setA := setA0
  truth := truth0
  callF _ _ := fuel
  unpack4 := unpack0
  iterL := iterL0
  repr _ := fuel
  sorted := sorted0
  getItem := getItem0
  fmtCb := fmtCb0
  getEventLoop := gel0

/-- The concrete dispatch with `n` levels of nested calls. -/
def ops0 : Nat → Ops
  | 0 => opsFuel
  | n + 1 =>
    { meth := meth0 (ops0 n)
      getA := getA0
      setA := setA0
      truth := truth0
      callF := callF0 (ops0 n)
      unpack4 := unpack0
      iterL := iterL0
      repr := repr0 (ops0 n)
      sorted := sorted0
      getItem := getItem0
      fmtCb := fmtCb0
      getEventLoop := gel0 }

end PyLean.AsyncioFut.H
