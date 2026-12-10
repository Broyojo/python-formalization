import PyLean.ImportSys.MetaDist
import PyLean.ImportSys.ResMplexReent

/-!
`importlib.metadata`'s helper modules (CPython 3.15.2): `_functools.pass_none`/`passthrough`
(`_functools.py:91-136`), `_itertools.unique_everseen`/`always_iterable` (`_itertools.py:5-74`),
`_context.ExceptionTrap` (`_context.py:8-118`), `_collections.FreezableDefaultDict`
(`_collections.py:6-25`), `_text.FoldedCase` (`_text.py:7-99`) and `_adapters.Message.__getitem__`
/`json` (`_adapters.py:90-136`). Generic over the objects involved: calls, `iter`/`next`, set
membership and comparisons go through the dispatcher and the externals and may raise.
-/

namespace PyLean.ImportSys.Meta

open PyLean.ImportSys.Rsrc PyLean.ImportSys.CachePath

variable {S O : Type}

/-! ### `_functools` -/

/-- The wrapper `pass_none(func)` returns (`_functools.py:101-104`): `func(param, *args,
**kwargs)` unless `param is None`, which gives `None` without calling. -/
def passNone (d : D S O) (func param : V O) (args : List (V O)) (kw : List (String × V O)) :
    R S O (V O) :=
  match param with
  | .none => pure .none
  | p => d.call func (p :: args) kw

/-- The wrapper `passthrough(func)` returns (`_functools.py:131-134`): `func(first, *args,
**kwargs)` for its effect, then `first`. -/
def passthrough (d : D S O) (func first : V O) (args : List (V O)) (kw : List (String × V O)) :
    R S O (V O) := do
  let _ ← d.call func (first :: args) kw
  pure first

/-! ### `_itertools` -/

/-- `filterfalse(seen.__contains__, it)`'s `next`: items until one not in `seen` (the membership
test's exception propagates, a `StopIteration` from it too, so the `for` loop above ends). -/
def ffNext (d : D S O) (M : MM S O) (seen : List (V O)) (it : V O) : Nat → R S O (Option (V O))
  | 0 => RE.raise fuelE
  | n + 1 => do
    match ← d.next it with
    | none => pure none
    | some x => if ← M.setHas seen x then ffNext d M seen it n else pure (some x)

/-- The generator `unique_everseen(iterable, key)` (`_itertools.py:5-20`): its frame state
(`ResMplexReent.GenSt`: ready = created or suspended at a `yield`, running, finished) and its
locals once started: the iterator its `for` reads (`iter(iterable)`, or the `filterfalse` over it,
whose `next` is `ffNext` on the same `seen`) and the members of `seen` (`none`: created, the body
not entered). The state lives in the interpreter state, at the place a lens names, so callbacks
(`key`, `__hash__`/`__eq__` of the items, the source's `__next__`) may call `next()` on it. -/
structure UeSt (O : Type) where
  gen : GenSt
  frame : Option (V O × List (V O))

/-- `unique_everseen(iterable, key)` called: a generator object, nothing run (no `iter`, no
`key`; `seen = set()` and the rest run at the first `next()`). -/
def ueCreate (L : Lens S (UeSt O)) : R S O Unit := wrL L { gen := .ready, frame := none }

/-- The generator's body from where it resumes (the `for` loop's next iteration) to its next
`yield` (`some (element, seen)`) or the loop's end (`none`). Without a key (`:11-14`): `for element
in filterfalse(seen.__contains__, iterable)`: `ffNext` (a `StopIteration` out of it is the loop's
end, `pyNext`), then `seen_add(element)` (`:13`), then `yield element`. With a key (`:15-20`): `for
element in iterable` (`pyNext`), `k = key(element)` (`:17`), `if k not in seen` (`:18`, the set's
`__contains__`: hash and `__eq__` of `k`), `seen_add(k)` (`:19`) and `yield element`; a seen `k`
goes back to the loop. Exceptions propagate (the frame boundary turns `StopIteration` into
`RuntimeError`, `ueNext`). Fuel bounds the skipped items. -/
def ueRun (d : D S O) (M : MM S O) (key : V O) (it : V O) : Nat → List (V O) → R S O (Option (V O × List (V O)))
  | 0, _ => RE.raise fuelE
  | n + 1, seen =>
    match key with
    | .none => do
      match ← pyNext (ffNext d M seen it (n + 1)) with
      | none => pure none
      | some x => do
        let seen1 ← M.setAdd seen x
        pure (some (x, seen1))
    | k => do
      match ← pyNext (d.next it) with
      | none => pure none
      | some x => do
        let kv ← d.call k [x] []
        if ← M.setHas seen kv then ueRun d M key it n seen
        else do
          let seen1 ← M.setAdd seen kv
          pure (some (x, seen1))

/-- An exception leaving a generator's frame (`gen_send_ex2`, `Objects/genobject.c`; PEP 479):
`StopIteration` becomes `RuntimeError('generator raised StopIteration')`. -/
def pep479 (e : PE O) : PE O :=
  if e.isA "StopIteration" then mkE "RuntimeError" "generator raised StopIteration" else e

/-- `next()` of the generator `unique_everseen(iterable, key)` returned, the generator's state at
`L` (`gen_iternext`/`gen_send_ex`, `Objects/genobject.c`): running is `ValueError('generator
already executing')`, nothing changed; finished is the end; otherwise the frame runs (running): at
the first `next()` the body is entered: `seen = set()`, `seen_add = seen.add` (no user code), the
`key is None` test, and `iter(iterable)` (the `filterfalse` constructor's `PyObject_GetIter`, or
the `for`'s `GET_ITER`), its exception propagating; at a later one it resumes after its `yield`.
Then `ueRun` to the next `yield`: the generator is suspended (ready) with its locals, and the
element returned; the loop's end finishes it (the end); an exception finishes it and propagates
(`pep479`). Each `next()` runs only up to the first new element: the source is not read further. -/
def ueNext (d : D S O) (M : MM S O) (L : Lens S (UeSt O)) (key iterable : V O) (fuel : Nat) :
    R S O (Option (V O)) := do
  let st ← rdL L
  match st.gen with
  | .running => RE.raise (mkE "ValueError" "generator already executing")
  | .done => pure none
  | .ready => do
    wrL L { st with gen := .running }
    let r ← tryRL (do
      let (it, seen) ← match st.frame with
        | none => do
          let it ← d.iter iterable
          pure (it, [])
        | some f => pure f
      let o ← ueRun d M key it fuel seen
      pure (it, o))
    match r with
    | .error e => do
      wrL L { gen := .done, frame := none }
      RE.raise (pep479 e)
    | .ok (_, none) => do
      wrL L { gen := .done, frame := none }
      pure none
    | .ok (it, some (x, seen1)) => do
      wrL L { gen := .ready, frame := some (it, seen1) }
      pure (some x)

/-- What `always_iterable` returns: `iter(())`, `iter((obj,))`, or `iter(obj)`. -/
inductive AIt (O : Type) where
  | empty
  | single (v : V O)
  | of (it : V O)

/-- `always_iterable(obj, base_type)`, `_itertools.py:24-74`: `None` is empty; an instance of
`base_type` (when it is not `None`; `isinstance` may raise) is one item; else `iter(obj)`, a
`TypeError` (or subclass) from it giving one item. -/
def alwaysIterable (d : D S O) (isinst : V O → V O → R S O Bool) (obj baseType : V O) : R S O (AIt O) :=
  match obj with
  | .none => pure .empty
  | _ => do
    let inst ← match baseType with
      | .none => pure false
      | bt => isinst obj bt
    if inst then pure (.single obj)
    else catchC "TypeError" (do let it ← d.iter obj; pure (.of it)) (fun _ => pure (.single obj))

/-! ### `_context.ExceptionTrap` -/

/-- `ExceptionTrap.__exit__(*exc_info)`, `_context.py:62-67`: `type = exc_info[0]` (`IndexError`
without arguments, `:63`); `matches = type and issubclass(type, self.exceptions)` (`:64`: the
truth of `type`; a false one makes `matches` the object `type` itself, a true one the `bool`
`issubclass` returns, its exception propagating); `if matches:` (`:65`) tests the truth of
`matches` again: for a false `type` that is a second `__bool__` call on the same object (it may
raise, or now be true and store `exc_info`); for a `bool` no user code. A true `matches` stores
`exc_info` (`:66`). Returns `matches` (`:67`) and the new `exc_info`. -/
def etExit (d : D S O) (issub : V O → V O → R S O Bool) (excs : V O) (excInfo : List (V O))
    (cur : List (V O)) : R S O (V O × List (V O)) := do
  match excInfo with
  | [] => RE.raise (mkE "IndexError" "tuple index out of range")
  | ty :: _ => do
    if !(← d.truth ty) then do
      if ← d.truth ty then pure (ty, excInfo) else pure (ty, cur)
    else do
      let b ← issub ty excs
      pure (.bool b, if b then excInfo else cur)

/-- `self.exc_info[i]`, `IndexError` past its end. -/
def etField (excInfo : List (V O)) (i : Nat) : R S O (V O) :=
  match excInfo[i]? with
  | some v => pure v
  | none => RE.raise (mkE "IndexError" "tuple index out of range")

/-- `ExceptionTrap.type`, `_context.py:50-52`: `self.exc_info[0]`. -/
def etType (excInfo : List (V O)) : R S O (V O) := etField excInfo 0
/-- `ExceptionTrap.value`, `_context.py:54-56`: `self.exc_info[1]`. -/
def etValue (excInfo : List (V O)) : R S O (V O) := etField excInfo 1
/-- `ExceptionTrap.tb`, `_context.py:58-60`: `self.exc_info[2]`. -/
def etTb (excInfo : List (V O)) : R S O (V O) := etField excInfo 2

/-- `ExceptionTrap.__bool__`, `_context.py:69-70`: `bool(self.type)`. -/
def etBool (d : D S O) (excInfo : List (V O)) : R S O Bool := do
  let t ← etField excInfo 0
  d.truth t

/-- The wrapper `raises(func, _test=t)` returns (`_context.py:91-95`), for `self.exceptions` a
class or tuple of classes named `excs` (scope: plain classes, no `__subclasscheck__`):
`with ExceptionTrap(self.exceptions) as trap: func(*args, **kwargs)`; an exception that is an
instance of one of them is trapped (the trap's type is its class: true), others propagate; then
`_test(trap)`: `bool` gives whether one was trapped, `operator.not_` (`passes`, `:99-118`) the
opposite. -/
def etRaises (d : D S O) (excs : List String) (negate : Bool) (func : V O) (args : List (V O))
    (kw : List (String × V O)) : R S O Bool := do
  let trapped ← RE.catchIf (fun e => excs.any e.isA) (do let _ ← d.call func args kw; pure false)
    (fun _ => pure true)
  pure (if negate then !trapped else trapped)

/-- `ExceptionTrap.raises(func, *, _test=bool)`'s wrapper, `_context.py:72-97`: `_test=bool`. -/
def etRaisesW (d : D S O) (excs : List String) (func : V O) (args : List (V O))
    (kw : List (String × V O)) : R S O Bool := etRaises d excs false func args kw

/-- `ExceptionTrap.passes(func)`, `_context.py:99-118`: `self.raises(func, _test=operator.not_)`. -/
def etPasses (d : D S O) (excs : List String) (func : V O) (args : List (V O))
    (kw : List (String × V O)) : R S O Bool := etRaises d excs true func args kw

/-! ### `functools.wraps(func)` on `raises`' `wrapper` (`_context.py:91-97`) -/

/-- The function object `wrapper` that `raises` (and `passes`) returns: the attributes
`update_wrapper` assigns (`func_module`, `func_name`, `func_qualname`, `func_doc`,
`func_annotate`, `func_typeparams`) and the items of its `__dict__`. -/
structure WrapFn (O : Type) where
  module : V O
  name : V O
  qualname : V O
  doc : V O
  annotate : V O
  typeParams : V O
  dict : List (V O × V O)

/-- The type checks of the function setters (no user code) and the `dict` operations on the
wrapper's `__dict__`. -/
structure FnX (S O : Type) where
  /-- `PyUnicode_Check(v)` (`str` or a subclass). -/
  isStr : V O → Bool
  /-- `PyTuple_Check(v)` (`tuple` or a subclass). -/
  isTuple : V O → Bool
  /-- `PyCallable_Check(v)`. -/
  callable : V O → Bool
  /-- `dct.update(x)` on a dict holding `items` (`dict_update_arg`: a dict merged, an object with
  `keys` read through `keys()`/`__getitem__`, else an iterable of pairs; hashing and comparing
  keys): the items after; may run user code and raise. -/
  update : List (V O × V O) → V O → R S O (List (V O × V O))
  /-- `dct[k] = v` on a dict holding `items` (the key's hash, then `__eq__` of colliding keys). -/
  setitem : List (V O × V O) → V O → V O → R S O (List (V O × V O))

/-- The function `wrapper` as `def wrapper(*args, **kwargs):` inside `raises` creates it
(`_context.py:91-95`): `__module__` is the module's `__name__`, `__name__` `'wrapper'`,
`__qualname__` `'ExceptionTrap.raises.<locals>.wrapper'`, no docstring, no annotations
(`__annotate__` `None`), no type parameters, an empty `__dict__`. -/
def wrapperInit : WrapFn O :=
  { module := .str (u "importlib.metadata._context"), name := .str (u "wrapper"),
    qualname := .str (u "ExceptionTrap.raises.<locals>.wrapper"), doc := .none, annotate := .none,
    typeParams := .tup [], dict := [] }

/-- `functools.WRAPPER_ASSIGNMENTS`, `Lib/functools.py:32-33`. -/
def wrapperAssignments : List String :=
  ["__module__", "__name__", "__qualname__", "__doc__", "__annotate__", "__type_params__"]

/-- `Py_IsNone(v)`. -/
def isNoneV : V O → Bool
  | .none => true
  | _ => false

/-- `setattr(wrapper, attr, value)` on a function (`Objects/funcobject.c`): `__module__`
(`func_set_module`, `:799-811`) and `__doc__` (`func_set_doc`, `:774-786`) take any object;
`__name__` (`func_set_name`, `:715-733`) and `__qualname__` (`func_set_qualname`, `:742-760`)
need a `str`, else `TypeError('__name__ must be set to a string object')`/`'__qualname__ ...'`;
`__annotate__` (`function___annotate___set_impl`, `:933-956`) takes `None` or a callable (which
also clears the cached `__annotations__`, never computed for this wrapper), else
`TypeError('__annotate__ must be callable or None')`; `__type_params__` (`:1034-1046`) needs a
`tuple`, else `TypeError('__type_params__ must be set to a tuple')`. -/
def fnSetattr (F : FnX S O) (w : WrapFn O) (attr : String) (v : V O) : R S O (WrapFn O) :=
  match attr with
  | "__module__" => pure { w with module := v }
  | "__name__" =>
    if F.isStr v then pure { w with name := v }
    else RE.raise (mkE "TypeError" "__name__ must be set to a string object")
  | "__qualname__" =>
    if F.isStr v then pure { w with qualname := v }
    else RE.raise (mkE "TypeError" "__qualname__ must be set to a string object")
  | "__doc__" => pure { w with doc := v }
  | "__annotate__" =>
    if isNoneV v || F.callable v then pure { w with annotate := v }
    else RE.raise (mkE "TypeError" "__annotate__ must be callable or None")
  | "__type_params__" =>
    if F.isTuple v then pure { w with typeParams := v }
    else RE.raise (mkE "TypeError" "__type_params__ must be set to a tuple")
  | _ => pure w

/-- `update_wrapper`'s first loop (`Lib/functools.py:50-56`): per name, `try: value =
getattr(wrapped, attr)` (an `AttributeError`, or subclass, skips the name; any other exception
propagates), `else: setattr(wrapper, attr, value)` (outside the `try`: its `TypeError`
propagates). -/
def wrapAssign (d : D S O) (F : FnX S O) (wrapped : V O) : List String → WrapFn O → R S O (WrapFn O)
  | [], w => pure w
  | a :: as, w => do
    match ← catchC "AttributeError" (do let v ← d.getattr wrapped a; pure (some v)) (fun _ => pure none) with
    | none => wrapAssign d F wrapped as w
    | some v => do
      let w1 ← fnSetattr F w a v
      wrapAssign d F wrapped as w1

/-- `update_wrapper(wrapper, wrapped)` with the defaults (`Lib/functools.py:35-63`): the
assignments; then for `__dict__` (`WRAPPER_UPDATES`, `:34`): `getattr(wrapper, '__dict__')` (the
function's own dict, no user code) `.update(getattr(wrapped, '__dict__', {}))` (the `getattr`'s
`AttributeError` gives a new empty dict, whose update changes nothing; other exceptions
propagate; the update may raise); then `wrapper.__wrapped__ = wrapped` (`:61`, a store into
`__dict__`, after the update so a copied `__wrapped__` is replaced); returns `wrapper`. -/
def updateWrapper (d : D S O) (F : FnX S O) (w : WrapFn O) (wrapped : V O) : R S O (WrapFn O) := do
  let w1 ← wrapAssign d F wrapped wrapperAssignments w
  let src ← catchC "AttributeError" (do let v ← d.getattr wrapped "__dict__"; pure (some v)) (fun _ => pure none)
  let items ← match src with
    | none => pure w1.dict
    | some v => F.update w1.dict v
  let items2 ← F.setitem items (.str (u "__wrapped__")) wrapped
  pure { w1 with dict := items2 }

/-- `ExceptionTrap.raises(func, _test=t)` at decoration time (`_context.py:72-97`):
`functools.wraps(func)` builds `partial(update_wrapper, wrapped=func, ...)` (no user code), `def
wrapper` makes the function, the decorator runs `update_wrapper(wrapper, wrapped=func)`, and the
result is that function; `negate` records `_test` (`bool`: false; `operator.not_`, from `passes`
(`:99-118`, `self.raises(func, _test=operator.not_)`, `raises` read off an exact `ExceptionTrap`
without user code): true). Calling it is `etRaises` with that flag. -/
def etDecorate (d : D S O) (F : FnX S O) (func : V O) (negate : Bool) : R S O (WrapFn O × Bool) := do
  let w ← updateWrapper d F wrapperInit func
  pure (w, negate)

/-- `ExceptionTrap.raises(func)`. -/
def etRaisesDec (d : D S O) (F : FnX S O) (func : V O) : R S O (WrapFn O × Bool) := etDecorate d F func false
/-- `ExceptionTrap.passes(func)`. -/
def etPassesDec (d : D S O) (F : FnX S O) (func : V O) : R S O (WrapFn O × Bool) := etDecorate d F func true

/-! ### `Distribution._load_json` (here: it runs `functools.wraps`) -/

/-- The function `wrapper` as `def wrapper(param, *args, **kwargs):` inside `pass_none` creates it
(`_functools.py:101-104`): `__module__` `'importlib.metadata._functools'`, `__name__`
`'wrapper'`, `__qualname__` `'pass_none.<locals>.wrapper'`, no docstring, no annotations, no type
parameters, an empty `__dict__`. -/
def passNoneWrapperInit : WrapFn O :=
  { module := .str (u "importlib.metadata._functools"), name := .str (u "wrapper"),
    qualname := .str (u "pass_none.<locals>.wrapper"), doc := .none, annotate := .none,
    typeParams := .tup [], dict := [] }

/-- `Distribution._load_json(filename)`, `__init__.py:732-739` (3.15.2): the deferred `import json`
(`:734`; `imp`: the module, from `sys.modules` once imported; its exception propagates); then the
expression `pass_none(json.loads)(self.read_text(filename), object_hook=hook)` (`:736-739`) in
Python's order: the callee first: `json.loads` read off the module (may raise), then
`pass_none(json.loads)` (`_functools.py:91-106`): `functools.wraps(func)` is
`partial(update_wrapper, wrapped=func, ...)` (no user code), `def wrapper` makes the function
(`passNoneWrapperInit`), and the decorator runs `update_wrapper(wrapper, wrapped=func)`
(`updateWrapper`: `getattr(func, attr)` for each of `WRAPPER_ASSIGNMENTS` and `setattr` on the
function, a non-`str` `__name__`/`__qualname__` being `TypeError`; the `__dict__` update; the
`__wrapped__` store), each step's exception propagating; then the arguments: `self.read_text(filename)`
(its exception propagates), the lambda `hook` (`lambda data: types.SimpleNamespace(**data)`, no user
code to make); then the wrapper: a `None` text gives `None` without calling `loads` (`param is not
None`: `''` is parsed); anything else is `loads(text, object_hook=hook)` (its value or exception as
they are). -/
def loadJson (d : D S O) (F : FnX S O) (imp : R S O (V O)) (hook : V O) (self fname : V O) : R S O (V O) := do
  let j ← imp
  let loads ← d.getattr j "loads"
  let _ ← updateWrapper d F passNoneWrapperInit loads
  let t ← callm d self "read_text" [fname]
  match t with
  | .none => pure .none
  | t => d.call loads [t] [("object_hook", hook)]

/-! ### `_collections.FreezableDefaultDict` -/

/-- A `FreezableDefaultDict`: its items, `default_factory`, and whether `freeze` set `_frozen`. -/
structure FDD (O : Type) where
  items : List (V O × V O)
  factory : V O
  frozen : Bool := false

/-- `FreezableDefaultDict.__missing__(key)`, `_collections.py:21-22`: after `freeze` (`:24-25`)
the `_frozen` lambda, `self.default_factory()` (a `None` factory: `TypeError`), nothing stored;
before it `defaultdict.__missing__`: a `None` factory raises `KeyError(key)`, else
`default_factory()` and `self[key] = value` (`dset`: hashing and storing, may raise). -/
def fddMissing (d : D S O) (dset : List (V O × V O) → V O → V O → R S O (List (V O × V O)))
    (dd : FDD O) (key : V O) : R S O (V O × FDD O) :=
  if dd.frozen then
    match dd.factory with
    | .none => RE.raise (mkE "TypeError" "'NoneType' object is not callable")
    | f => do let v ← d.call f [] []; pure (v, dd)
  else
    match dd.factory with
    | .none => RE.raise (mkEA "KeyError" [key])
    | f => do
      let v ← d.call f [] []
      let items ← dset dd.items key v
      pure (v, { dd with items := items })

/-- `FreezableDefaultDict.freeze()`. -/
def fddFreeze (dd : FDD O) : FDD O := { dd with frozen := true }

/-! ### `_text.FoldedCase` (a `str` subclass; `self` is its text) -/

/-- `other.lower()`. -/
def otherLower (d : D S O) (other : V O) : R S O (V O) := callm d other "lower" []

/-- `__lt__`/`__gt__`/`__eq__`/`__ne__` (`_text.py:67-77`): `self.lower() OP other.lower()`, its
result object (`self.lower()` is the cached `str.lower`, `:90-92`). -/
def fcCmp (d : D S O) (M : MM S O) (op : String) (self : UStr) (other : V O) : R S O (V O) := do
  let b ← otherLower d other
  match op with
  | "<" => M.lt (.str (lowerS self)) b
  | "==" => d.eq (.str (lowerS self)) b
  | o => M.cmp o (.str (lowerS self)) b

/-- `FoldedCase.__lt__`, `_text.py:67-68`. -/
def fcLt (d : D S O) (M : MM S O) (self : UStr) (other : V O) : R S O (V O) := fcCmp d M "<" self other
/-- `FoldedCase.__gt__`, `_text.py:70-71`. -/
def fcGt (d : D S O) (M : MM S O) (self : UStr) (other : V O) : R S O (V O) := fcCmp d M ">" self other
/-- `FoldedCase.__eq__`, `_text.py:73-74`. -/
def fcEq (d : D S O) (M : MM S O) (self : UStr) (other : V O) : R S O (V O) := fcCmp d M "==" self other
/-- `FoldedCase.__ne__`, `_text.py:76-77`. -/
def fcNe (d : D S O) (M : MM S O) (self : UStr) (other : V O) : R S O (V O) := fcCmp d M "!=" self other

/-- `FoldedCase.__hash__`, `:79-80`: `hash(self.lower())`. -/
def fcHash (M : MM S O) (self : UStr) : R S O Int := M.hash (.str (lowerS self))

/-- `isInfix`: `sub in s` for `str`s. -/
def strIn (sub s : UStr) : Bool := (List.range (s.length + 1)).any (fun i => sub.isPrefixOf (s.drop i))

/-- `str.__contains__(s, x)` (`PyUnicode_Contains`, `Objects/unicodeobject.c:11297-11309`): a `str`
or `str`-subclass `x` is a substring test on its code points; anything else is `TypeError("'in
<string>' requires string as left operand, not <tp_name>")`. -/
def strContainsV (M : MM S O) (s : UStr) (x : V O) : R S O Bool :=
  let bad (n : String) : R S O Bool :=
    RE.raise (mkE "TypeError" ("'in <string>' requires string as left operand, not " ++ n))
  match x with
  | .str t => pure (strIn t s)
  | .obj o => match M.strSub o with
    | some t => pure (strIn t s)
    | none => bad (M.tpName o)
  | v => bad v.tname

/-- `FoldedCase.__contains__(other)`, `:82-83`: `super().lower().__contains__(other.lower())`. -/
def fcContains (d : D S O) (M : MM S O) (self : UStr) (other : V O) : R S O Bool := do
  let b ← otherLower d other
  strContainsV M (lowerS self) b

/-- `FoldedCase.in_(other)`, `:85-87`: `self in FoldedCase(other)`: `str(other)`, then that
text's `__contains__(self)`, i.e. `self.lower()` in its lower case. -/
def fcIn (X : Ext S O) (self : UStr) (other : V O) : R S O Bool := do
  let t ← X.strOf other
  pure (strIn (lowerS self) (lowerS t))

/-- The first position of `t` in `s`. -/
def strFind (s t : UStr) : Option Nat := (List.range (s.length + 1)).find? (fun i => t.isPrefixOf (s.drop i))

/-- `str.index(sub)` (`unicode_index`, `Objects/unicodeobject.c:11758-11771`, its clinic wrapper
`Objects/clinic/unicodeobject.c.h:451-453`): a `str` or `str`-subclass `sub` gives the first
position, `ValueError('substring not found')` when absent; any other argument is
`_PyArg_BadArgument`'s `TypeError('index() argument 1 must be str, not <tp_name>')` (`None` for
`None`, `Python/getargs.c:663-670`). -/
def strIndexV (M : MM S O) (s : UStr) (x : V O) : R S O Nat :=
  let found (t : UStr) : R S O Nat := match strFind s t with
    | some i => pure i
    | none => RE.raise (mkE "ValueError" "substring not found")
  let bad (n : String) : R S O Nat := RE.raise (mkE "TypeError" ("index() argument 1 must be str, not " ++ n))
  match x with
  | .str t => found t
  | .obj o => match M.strSub o with
    | some t => found t
    | none => bad (M.tpName o)
  | .none => bad "None"
  | v => bad v.tname

/-- `FoldedCase.index(sub)`, `:94-95`: `self.lower().index(sub.lower())`. -/
def fcIndex (d : D S O) (M : MM S O) (self : UStr) (sub : V O) : R S O Nat := do
  let b ← otherLower d sub
  strIndexV M (lowerS self) b

/-! ### `_adapters.Message` -/

/-- `Message.__getitem__(item)`, `_adapters.py:90-103`: `email.message.Message.__getitem__`
(`get`, may raise), `KeyError(item)` when it is `None`. -/
def msgGetitem (get : V O → R S O (V O)) (item : V O) : R S O (V O) := do
  let res ← get item
  match res with
  | .none => RE.raise (mkEA "KeyError" [item])
  | r => pure r

/-- The keys of `multiple_use_keys` (`_adapters.py:57-73`), lower-cased (a `FoldedCase` set:
membership is by `lower()`). -/
def multipleUseLower : List UStr :=
  ["classifier", "obsoletes-dist", "platform", "project-url", "provides-dist", "provides-extra",
   "requires-dist", "requires-external", "supported-platform", "dynamic"].map u

/-- `re.split(r'\s+', v)`: the pieces between maximal whitespace runs (empty pieces at a leading
or trailing run kept). -/
def splitSpaceRe : UStr → List UStr
  | [] => [[]]
  | c :: cs =>
    if isSp c then [] :: splitSpaceRe (cs.dropWhile isSp)
    else match splitSpaceRe cs with
      | w :: ws => (c :: w) :: ws
      | [] => [[c]]
termination_by s => s.length
decreasing_by all_goals simp_wf; all_goals (have := (List.dropWhile_suffix (l := cs) isSp).length_le; omega)

/-- `dict` built from pairs: a later equal key replaces the value in place. -/
def dictPut (acc : List (UStr × V O)) (k : UStr) (v : V O) : List (UStr × V O) :=
  if acc.any (·.1 == k) then acc.map fun p => if p.1 == k then (k, v) else p else acc ++ [(k, v)]

/-- `Message.json`, `_adapters.py:122-136`: `dict(map(transform, map(FoldedCase, self)))`, per
header key (in `self`'s order, each a `str`), `transform`: a multiple-use key reads `get_all`,
another `self[key]` (`msgGetitem`); a key equal to `Keywords` (case-insensitively) is
`re.split(r'\s+', value)`: `re`'s view of the value (`reText`: a `str` or `str` subclass, else
`TypeError`/`ValueError`), split into a new `list`; the key lower-cased with `-` as `_`, stored
by `dict` (an equal key replaces the value in place). Every key read before the first exception
is lost with it (the `dict` is never returned). -/
def msgJson (M : MM S O) (getAll get : V O → R S O (V O)) : List UStr → List (UStr × V O) → R S O (List (UStr × V O))
  | [], acc => pure acc
  | k :: ks, acc => do
    let value ← if multipleUseLower.contains (lowerS k) then getAll (.str k) else msgGetitem get (.str k)
    let value ← if lowerS k = u "keywords" then do
        let t ← reText M value
        M.mkList ((splitSpaceRe t).map .str)
      else pure value
    msgJson M getAll get ks (dictPut acc (replaceCh 45 95 (lowerS k)) value)

end PyLean.ImportSys.Meta
