import PyLean.CoreLibs.InspectMod.ParamRows

/-! Lib/inspect.py, CPython 3.15.2: the functions that only ask an object, and look at its answers. `I` is what a body can ask; each question may raise, answer differently the next time, and give any object. -/

namespace PyLean.CoreLibs.InspectMod

open PyLean PyLean.CoreLibs.Cli

/-- A class that a body names. -/
inductive Cls where
  | module | type | method | function | asyncGen | generator | coroutine | traceback | frame | code | builtin | methodWrapper | member | getset | awaitable | singledispatchGet | classmethodDescr | wrapperDescr | str | tuple | dict | genericAlias | forwardRef
  deriving DecidableEq, Repr
/-- A flag of a code object or a class. -/
inductive Flag where
  | generator | coroutine | asyncGenerator | iterableCoroutine | isAbstract
  deriving DecidableEq, Repr

structure I (ω U : Type) where
  none : U
  /-- The objects `type`, `object`, `_void`, the empty tuple, and the coroutine mark. -/
  typeObj : U
  objectObj : U
  void : U
  empty : U
  mark : U
  /-- `isinstance(o, C)`; `type(o)`; `getattr(o, name)`; whether an exception is an AttributeError. -/
  isinst : U → Cls → M ω U Bool
  typeOf : U → U
  get : U → String → M ω U U
  isAttr : Exc U → Bool
  /-- `bool(o & FLAG)`, `bool(o)`, `callable(o)`, `repr(o)`, `o.name = v`. -/
  flag : U → Flag → M ω U Bool
  truth : U → M ω U Bool
  callable : U → Bool
  repr : U → M ω U PStr
  set : U → String → U → M ω U Unit
  /-- `functools._unwrap_partial` and `_unwrap_partialmethod`. -/
  unPartial : U → M ω U U
  unPartialmethod : U → M ω U U
  /-- `issubclass(t, abc.ABCMeta)`; the items of `o.__dict__.items()` and of an iterable; `getattr(o, n)` for a name that is an object. -/
  isABCMeta : U → M ω U Bool
  values : U → M ω U (List U)
  iter : U → M ω U (List U)
  getO : U → U → M ω U U
  /-- `sys._getframe(1)`, `sys.exception()`; `getouterframes(o, context)` and `getinnerframes(o, context)` for the callers. -/
  frame : M ω U U
  exception : M ω U U
  /-- `f(*args)` of the user. -/
  call : U → List U → M ω U U

section
variable {ω U : Type} [DecidableEq U] (W : I ω U)

def and_ (a b : M ω U Bool) : M ω U Bool := do if ← a then b else pure false
def or_ (a b : M ω U Bool) : M ω U Bool := do if ← a then pure true else b
def not_ (a : M ω U Bool) : M ω U Bool := do let x ← a; pure !x
/-- `getattr(o, name, d)` and `hasattr(o, name)`: only an AttributeError is caught. -/
def getD (o : U) (n : String) (d : U) : M ω U U := tryX (W.get o n) fun e => if W.isAttr e then some (pure d) else none
def hasA (o : U) (n : String) : M ω U Bool := tryX (do let _ ← W.get o n; pure true) fun e => if W.isAttr e then some (pure false) else none
def getOD (o n d : U) : M ω U U := tryX (W.getO o n) fun e => if W.isAttr e then some (pure d) else none

/-! ### Predicates, :180-483 -/

/-- The bodies `return isinstance(object, C)`: ismodule :182, isclass :186, ismethod :190, ismemberdescriptor :245, isgetsetdescriptor :262, isfunction :288, isasyncgen :348, isgenerator :367, iscoroutine :371,
istraceback :388, isframe :406, iscode :436, isbuiltin :446, ismethodwrapper :450. -/
def isA (c : Cls) (o : U) : M ω U Bool := W.isinst o c
/-- The bodies of `ismemberdescriptor` and `isgetsetdescriptor` for other implementations, :253 and :270. -/
def isNever (_ : U) : M ω U Bool := pure false
/-- `ispackage`, :194. -/
def isPackage (o : U) : M ω U Bool := and_ (isA W .module o) (hasA W o "__path__")
/-- `isclass(object) or ismethod(object) or isfunction(object)`, :210 and :231. -/
def isPlain (o : U) : M ω U Bool := or_ (isA W .type o) (or_ (isA W .method o) (isA W .function o))
/-- `ismethoddescriptor`, :210-217. -/
def isMethodDescr (o : U) : M ω U Bool := do
  if ← isPlain W o then pure false
  else and_ (hasA W (W.typeOf o) "__get__") (and_ (not_ (hasA W (W.typeOf o) "__set__")) (not_ (hasA W (W.typeOf o) "__delete__")))
/-- `isdatadescriptor`, :231-236. -/
def isDataDescr (o : U) : M ω U Bool := do
  if ← isPlain W o then pure false else or_ (hasA W (W.typeOf o) "__set__") (hasA W (W.typeOf o) "__delete__")
/-- `isroutine`, :454-459. -/
def isRoutine (o : U) : M ω U Bool :=
  or_ (isA W .builtin o) (or_ (isA W .function o) (or_ (isA W .method o) (or_ (isMethodDescr W o) (or_ (isA W .methodWrapper o) (W.isinst o .singledispatchGet)))))
/-- `isawaitable`, :375-378. -/
def isAwaitable (o : U) : M ω U Bool :=
  or_ (W.isinst o .coroutine) (or_ (and_ (W.isinst o .generator) (do let c ← W.get o "gi_code"; let f ← W.get c "co_flags"; W.flag f .iterableCoroutine)) (W.isinst o .awaitable))
/-- `_signature_is_builtin`, :2077-2084, where `isinstance` of a tuple asks one class after the other. -/
def sigIsBuiltin (o : U) : M ω U Bool :=
  or_ (isA W .builtin o) (or_ (isMethodDescr W o) (or_ (nonUser o) (pure (decide (o = W.typeObj) || decide (o = W.objectObj)))))
where nonUser (o : U) : M ω U Bool := or_ (W.isinst o .wrapperDescr) (or_ (W.isinst o .methodWrapper) (or_ (W.isinst o .classmethodDescr) (W.isinst o .builtin)))
/-- `x is None or isinstance(x, C)`. -/
def noneOr (o : U) (c : Cls) : M ω U Bool := if o = W.none then pure true else W.isinst o c
/-- `_signature_is_functionlike`, :2094-2107. -/
def sigIsFunctionlike (o : U) : M ω U Bool := do
  if ← (if W.callable o then isA W .type o else pure true) then pure false
  else
    let n ← getD W o "__name__" W.none
    let c ← getD W o "__code__" W.none
    let d ← getD W o "__defaults__" W.void
    let k ← getD W o "__kwdefaults__" W.void
    and_ (W.isinst c .code) (and_ (W.isinst n .str) (and_ (noneOr W d .tuple) (noneOr W k .dict)))

/-- `while ismethod(f): f = f.__func__`, :296-297 and :316-317. -/
def unMethod : Nat → U → M ω U U
  | 0, _ => err "modelFuel" []
  | n + 1, o => do if ← isA W .method o then unMethod n (← W.get o "__func__") else pure o
/-- `_has_code_flag`, :295-303. -/
def hasCodeFlag (n : Nat) (i : U × Flag) : M ω U Bool := do
  let f ← W.unPartialmethod i.1
  let f ← unMethod W n f
  let f ← W.unPartial f
  if ← not_ (or_ (isA W .function f) (sigIsFunctionlike W f)) then pure false
  else
    let c ← W.get f "__code__"
    let x ← W.get c "co_flags"
    W.flag x i.2
/-- `isgeneratorfunction` :310, `isasyncgenfunction` :344. -/
def isGenFunction (n : Nat) (o : U) : M ω U Bool := hasCodeFlag W n (o, .generator)
def isAsyncGenFunction (n : Nat) (o : U) : M ω U Bool := hasCodeFlag W n (o, .asyncGenerator)
/-- `_has_coroutine_mark`, :315-319; `iscoroutinefunction`, :336. -/
def hasMark (n : Nat) (o : U) : M ω U Bool := do
  let f ← unMethod W n o
  let f ← W.unPartial f
  let m ← getD W f "_is_coroutine_marker" W.none
  pure (decide (m = W.mark))
def isCoroFunction (n : Nat) (o : U) : M ω U Bool := or_ (hasCodeFlag W n (o, .coroutine)) (hasMark W n o)
/-- `markcoroutinefunction`, :325-328. -/
def markCoro (o : U) : M ω U U := do
  let f ← if ← hasA W o "__func__" then W.get o "__func__" else pure o
  W.set f "_is_coroutine_marker" W.mark
  pure f
/-- A loop of `isabstract`: is there an item for which `test` is true. -/
def anyM (test : U → M ω U Bool) : List U → M ω U Bool
  | [] => pure false
  | v :: l => do if ← test v then pure true else anyM test l
/-- `getattr(value, "__isabstractmethod__", False)` as a condition, where `False` is false. -/
def abstractM (v : U) : M ω U Bool := do
  let r ← tryX (do pure (some (← W.get v "__isabstractmethod__"))) fun e => if W.isAttr e then some (pure none) else none
  match r with | some x => W.truth x | none => pure false
/-- The names of one base, :479-482. -/
def ofBase (o b : U) : M ω U Bool := do
  let l ← getD W b "__abstractmethods__" W.empty
  let l ← W.iter l
  anyM (fun n => do abstractM W (← getOD W o n W.none)) l
/-- `isabstract`, :463-483. -/
def isAbstract (o : U) : M ω U Bool := do
  if ← not_ (W.isinst o .type) then pure false
  else
    let f ← W.get o "__flags__"
    if ← W.flag f .isAbstract then pure true
    else if ← not_ (W.isABCMeta (W.typeOf o)) then pure false
    else if ← hasA W o "__abstractmethods__" then pure false
    else rest o
where rest (o : U) : M ω U Bool := do
  let d ← W.get o "__dict__"
  let vs ← W.values d
  if ← anyM (abstractM W) vs then pure true
  else
    let b ← W.get o "__bases__"
    let bs ← W.iter b
    anyM (ofBase W o) bs

/-! ### One attribute, and small bodies -/

/-- The bodies `return o.name`: getmro :666, getlineno :1647, getgeneratorstate :1825, getcoroutinestate :1861, getasyncgenstate :1894. -/
def attr (n : String) (o : U) : M ω U U := W.get o n
/-- `getgeneratorlocals`, :1835-1842, and `getasyncgenlocals`, :1905-1912, with the class, the text and the attribute of the frame; `none` is a new empty dict. The frame is read again for its locals. -/
def genLocals (c : Cls) (what fr : String) (o : U) : M ω U (Option U) := do
  if ← not_ (isA W c o) then
    let r ← W.repr o
    err "TypeError" (r ++ cs what)
  else
    let f ← getD W o fr W.none
    if f = W.none then pure none
    else
      let f ← W.get o fr
      pure (some (← W.get f "f_locals"))
/-- `getcoroutinelocals`, :1870-1874. -/
def coroLocals (o : U) : M ω U (Option U) := do
  let f ← getD W o "cr_frame" W.none
  if f = W.none then pure none else pure (some (← W.get f "f_locals"))
/-- `_descriptor_get`, :2421-2426; the outcome of `__get__` is that of the call. -/
def descrGet (i : U × U) : M ω U U := do
  if ← isA W .type i.1 then pure i.1
  else match ← (tryX (do pure (some (← W.get (W.typeOf i.1) "__get__"))) fun e => if W.isAttr e then some (pure none) else none : M ω U (Option U)) with
    | none => pure i.1
    | some g => W.call g [i.1, i.2, W.typeOf i.2]
/-- `unwrap`, :687-699: the loop with the objects so far; `rec` is the limit of recursion, and the first object is for the text of the error. -/
def unwrapLoop (stop : Option U) (rec : Nat) (first : U) : Nat → U → List U → M ω U U
  | 0, _, _ => err "modelFuel" []
  | n + 1, o, memo => do
    if ← and_ (not_ (W.isinst o .type)) (hasA W o "__wrapped__") then
      if ← (match stop with | none => pure false | some s => do W.truth (← W.call s [o])) then pure o
      else
        let x ← W.get o "__wrapped__"
        if x ∈ memo ∨ memo.length ≥ rec then
          let r ← W.repr first
          err "ValueError" (cs "wrapper loop when unwrapping " ++ r)
        else unwrapLoop stop rec first n x (memo ++ [x])
    else pure o
def unwrap (rec : Nat) (i : U × Option U) : M ω U U := unwrapLoop W i.2 rec i.1 (rec + 1) i.1 [i.1]
/-- `trace`, :1698-1700, and `stack`, :1694: the object that `getinnerframes` or `getouterframes` gets, and its outcome. -/
def trace {A : Type} (inner : U → M ω U A) : M ω U A := do
  let e ← W.exception
  if e = W.none then inner W.none else inner (← W.get e "__traceback__")
def stack {A : Type} (outer : U → M ω U A) : M ω U A := do outer (← W.frame)
/-- `while frame:` with `next`, for `getouterframes`, :1667-1673, and `getinnerframes`, :1680-1686: one record for each. -/
def frames {A : Type} (record : U → M ω U A) (next : String) : Nat → U → M ω U (List A)
  | 0, _ => err "modelFuel" []
  | n + 1, o => do
    if ← W.truth o then
      let r ← record o
      let l ← frames record next n (← W.get o next)
      pure (r :: l)
    else pure []
end
end PyLean.CoreLibs.InspectMod
