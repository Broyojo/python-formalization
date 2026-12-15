import PyLean.CoreLibs.Warn.Fmt

/-!
`deprecated` (`__init__` :782-796, `__call__` :798-870) and `_deprecated` (:876-892),
Lib/_py_warnings.py (CPython 3.15.2). Both are pure Python (Python/_warnings.c has neither).

Scope and environment:
* Objects are `Fmt.O`. `isinstance(message, str)` is a callback for another object (it can read
  `__class__`, which can raise); `type(message).__name__` is a str.
* `deprecated.__call__`'s operations on `arg` are callbacks (`ArgE`): `isinstance(arg, type)`,
  `callable(arg)` (a type slot test, which cannot raise), the attribute reads and stores
  `arg.__new__`, `arg.__init_subclass__`, `arg.__deprecated__`, `"__init_subclass__" in
  arg.__dict__`, `isinstance(f, MethodType)` and `f.__func__`, `functools.wraps(f)(g)`,
  `inspect.iscoroutinefunction(arg)` and `repr(arg)`. Functions are named by id; `objNew` is
  `object.__new__`. The imports of `functools`, `types` and `inspect` succeed. Storing an
  attribute on a function the body just defined (`__new__.__deprecated__`, ...) cannot fail.
* The functions `__call__` installs or returns are modelled by their call: `_wm.warn(msg,
  category=category, stacklevel=stacklevel + 1)` (the `+ 1` evaluated at call time: an int adds,
  `None` and a str raise the `TypeError` CPython gives, another object is a callback), then the
  call they forward to (a callback).
* `_deprecated`'s `remove` is a tuple of ints (the docstring's "major/minor tuple", of any
  length) and `_version` a `sys.version_info`-shaped tuple; `message` is the default
  `_DEPRECATED_MSG` or another str whose `format(name=..., remove=...)` is a callback; `name` is a
  str.
-/

namespace PyLean.CoreLibs.Warn.Depr

open PyLean PyLean.CoreLibs.Warn PyLean.CoreLibs.Warn.Fmt

/-! ## `deprecated.__init__`, :782-796 -/

/-- What `__init__` reads of `message`: `isinstance(message, str)` and `type(message).__name__`. -/
structure MsgE where
  isStr : Nat → Py Bool
  tpName : Nat → String

def isStrO (M : MsgE) : O → Py Bool
  | .str _ => .ok true
  | .obj k => M.isStr k
  | _ => .ok false

def typeNameO (M : MsgE) : O → String
  | .obj k => M.tpName k
  | o => tpName o

/-- A `deprecated` instance: `message`, `category`, `stacklevel`. -/
structure Dep where
  message : O
  category : O
  stacklevel : O
  deriving DecidableEq, Repr

def deprInit (M : MsgE) (message : O) (category : O := .obj 0) (stacklevel : O := .int 1) : Py Dep := do
  if !(← isStrO M message) then
    throw (.typeError ("Expected an object of type str for 'message', not " ++ reprS (typeNameO M message)))
  return { message, category, stacklevel }

/-! ## `deprecated.__call__`, :798-870 -/

/-- `stacklevel + 1`: an int adds; `None` and a str raise; another object's `__add__` is a
callback. -/
def addOne (add : Nat → Py O) : O → Py O
  | .int i => .ok (.int (i + 1))
  | .none => .error (.typeError "unsupported operand type(s) for +: 'NoneType' and 'int'")
  | .str _ => .error (.typeError "can only concatenate str (not \"int\") to str")
  | .obj k => add k

/-- What the inner functions call: `_wm.warn(msg, category=..., stacklevel=...)`, and
`stacklevel.__add__(1)` for another object. -/
structure WarnE where
  warn : O → O → O → Py Unit
  add : Nat → Py O

/-- `_wm.warn(msg, category=category, stacklevel=stacklevel + 1)`. -/
def warnStep (W : WarnE) (d : Dep) : Py Unit := do
  let sl ← addOne W.add d.stacklevel
  W.warn d.message d.category sl

/-- What `__call__` reads and stores on `arg`. -/
structure ArgE where
  /-- `arg.__deprecated__ = msg` -/
  setDep : Py Unit
  /-- `isinstance(arg, type)` -/
  isType : Py Bool
  /-- `callable(arg)` -/
  callable : Bool
  /-- `arg.__new__` -/
  getNew : Py Nat
  /-- `functools.wraps(f)` applied to the new function -/
  wraps : Nat → Py Unit
  /-- `arg.__new__ = staticmethod(__new__)` -/
  setNew : Py Unit
  /-- `"__init_subclass__" in arg.__dict__` -/
  ownInitSub : Py Bool
  /-- `arg.__init_subclass__` -/
  getInitSub : Py Nat
  /-- `isinstance(f, MethodType)` -/
  isMethod : Nat → Py Bool
  /-- `f.__func__` -/
  func : Nat → Py Nat
  /-- `arg.__init_subclass__ = classmethod(__init_subclass__)` -/
  setInitSub : Py Unit
  /-- `functools.wraps(arg)` applied to the wrapper -/
  wrapsArg : Py Unit
  /-- `inspect.iscoroutinefunction(arg)` -/
  isCoroFn : Py Bool
  /-- `repr(arg)` -/
  repr : Py String

/-- The `__init_subclass__` installed on a class: forwarding to the class's own one (by id, after
`__func__`), or to `super(arg, cls).__init_subclass__`. -/
inductive ISub where
  | own (f : Nat)
  | inherited
  deriving DecidableEq, Repr

/-- What `__call__` returned. -/
inductive DOut where
  /-- `arg` itself, `category` being `None` (:802-804) -/
  | same
  /-- `arg` itself, a class whose `__new__` now wraps `orig` and whose `__init_subclass__` is the
  given wrapper (:805-845) -/
  | cls (orig : Nat) (isub : ISub)
  /-- the wrapper function, marked a coroutine function or not (:846-858) -/
  | wrapper (coro : Bool)
  deriving DecidableEq, Repr

def depCall (A : ArgE) (d : Dep) : Py DOut := do
  -- :802-804
  if d.category = .none then
    A.setDep
    return .same
  -- :805-845
  else if ← A.isType then
    let orig ← A.getNew
    A.wraps orig
    A.setNew
    let isub ← if ← A.ownInitSub then do
        let f ← A.getInitSub
        let f ← if ← A.isMethod f then A.func f else pure f
        A.wraps f
        pure (ISub.own f)
      else pure ISub.inherited
    A.setInitSub
    -- `arg.__deprecated__ = __new__.__deprecated__ = msg`, then `__init_subclass__.__deprecated__`
    A.setDep
    return .cls orig isub
  -- :846-858
  else if A.callable then
    A.wrapsArg
    let coro ← A.isCoroFn
    A.setDep
    return .wrapper coro
  -- :859-863
  else
    let r ← A.repr
    throw (.typeError ("@deprecated decorator with non-None category must be applied to a class or callable, not " ++ r))

/-- What a call of the installed `__new__` reads: `cls.__init__ is object.__init__`,
`cls.__name__`, and the call of `original_new` with all the arguments (`true`) or with `cls`
alone (`false`). -/
structure NewE where
  initIsObj : Py Bool
  name : Py String
  callOrig : Bool → Py O

/-- `__new__(cls, /, *args, **kwargs)`, :810-818, for a class `cls` (by id) and whether there are
any positional or keyword arguments. `objNew` is `object.__new__`. -/
def newCall (W : WarnE) (d : Dep) (arg orig objNew cls : Nat) (hasArgs : Bool) (N : NewE) : Py O := do
  if cls = arg then warnStep W d
  if orig ≠ objNew then N.callOrig true
  else if (← N.initIsObj) && hasArgs then
    throw (.typeError ((← N.name) ++ "() takes no arguments"))
  else N.callOrig false

/-- The installed `__init_subclass__` (:833-835 or :837-839) and the callable's wrapper
(:851-854): warn, then forward the call (`fwd`). -/
def fwdCall (W : WarnE) (d : Dep) (fwd : Py O) : Py O := do
  warnStep W d
  fwd

/-! ## `_deprecated`, :876-892 -/

/-- `sys.version_info`: its first two items, and its fourth. -/
structure Ver where
  major : Int
  minor : Int
  level : String
  deriving DecidableEq, Repr

/-- `a > b` for tuples of ints (`tuplerichcompare`, Objects/tupleobject.c): the first index where
the items differ decides, else the longer tuple is greater. -/
def tupGt : List Int → List Int → Bool
  | x :: xs, y :: ys => if x ≠ y then x > y else tupGt xs ys
  | _ :: _, [] => true
  | [], _ => false

/-- `t[i]` of a tuple. -/
def tupIdx (t : List Int) (i : Nat) : Py Int :=
  match t[i]? with
  | some x => .ok x
  | none => .error (.indexError "tuple index out of range")

/-- `message`: `_DEPRECATED_MSG`, or another str whose `.format(name=name, remove=...)` is a
callback. -/
inductive DMsg where
  | dflt
  | custom (format : String → String → Py String)

def deprecated_ (warn : String → String → Int → Py Unit) (name : String) (message : DMsg)
    (remove : List Int) (v : Ver) : Py Unit := do
  -- :886
  let r0 ← tupIdx remove 0
  let s0 ← intStr r0
  let r1 ← tupIdx remove 1
  let s1 ← intStr r1
  let rf := s0 ++ "." ++ s1
  -- :887
  if tupGt [v.major, v.minor] remove || ([v.major, v.minor] == remove && v.level != "alpha") then
    throw (.named "RuntimeError" (reprS name ++ " was slated for removal after Python " ++ rf ++ " alpha"))
  else
    -- :890-892
    let msg ← match message with
      | .dflt => pure (reprS name ++ " is deprecated and slated for removal in Python " ++ rf)
      | .custom f => f name rf
    warn msg "DeprecationWarning" 3

end PyLean.CoreLibs.Warn.Depr
