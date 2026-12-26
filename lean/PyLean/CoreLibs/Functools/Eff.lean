import PyLean.CoreLibs.Functools.Wrap

/-!
Objects as identities and Python code as a program over the state that user code can see: the models of the
bodies of Lib/functools.py whose attribute reads, calls, comparisons, `isinstance` tests and formats run user code.

* `Ref` is an object's identity, so `is` is `=`.
* `EM σ α` is a piece of Python code: it takes the state and gives a value or an exception, and the state it leaves
  behind, in both cases. So what a body did before it raised is not lost, and a callback can change anything.
* An `EWorld σ` says what every operation on an object does. Each is any function of the state: it can raise any
  exception and change the state, so a read done twice can give two different answers.

A body here is a do-block in the order in which CPython evaluates it.
-/

namespace PyLean.CoreLibs.Functools.Eff

open PyLean PyLean.CoreLibs.Functools

abbrev Ref := Nat

def EM (σ α : Type) := σ → Py α × σ

section
variable {σ α β : Type}

def EM.pure (a : α) : EM σ α := fun s => (.ok a, s)

def EM.bind (m : EM σ α) (f : α → EM σ β) : EM σ β := fun s =>
  match m s with
  | (.error e, s) => (.error e, s)
  | (.ok a, s) => f a s

instance : Monad (EM σ) where
  pure := EM.pure
  bind := EM.bind

/-- `raise e`. -/
def raise (e : PyExc) : EM σ α := fun s => (.error e, s)

/-- `try: m except <p>: h`. -/
def tryE (m : EM σ α) (p : PyExc → Bool) (h : EM σ α) : EM σ α := fun s =>
  match m s with
  | (.error e, s) => if p e then h s else (.error e, s)
  | r => r

/-- `for x in xs: body(x)`. -/
def forE (body : β → EM σ Unit) : List β → EM σ Unit
  | [] => pure ()
  | x :: xs => do body x; forE body xs

/-- `[f(x) for x in xs]`. -/
def mapE (f : α → EM σ β) : List α → EM σ (List β)
  | [] => pure []
  | x :: xs => do
    let y ← f x
    let ys ← mapE f xs
    pure (y :: ys)

theorem pure_run (a : α) (s : σ) : (Pure.pure a : EM σ α) s = (.ok a, s) := rfl
theorem bind_run (m : EM σ α) (f : α → EM σ β) (s : σ) : (m >>= f) s =
    match m s with
    | (.error e, s) => (.error e, s)
    | (.ok a, s) => f a s := rfl
theorem raise_run (e : PyExc) (s : σ) : (raise e : EM σ α) s = (.error e, s) := rfl
theorem ite_run (c : Prop) [Decidable c] (a b : EM σ α) (s : σ) : (if c then a else b) s = if c then a s else b s := by
  split <;> rfl
theorem tryE_run (m : EM σ α) (p : PyExc → Bool) (h : EM σ α) (s : σ) : tryE m p h s =
    match m s with
    | (.error e, s) => if p e then h s else (.error e, s)
    | r => r := rfl

/-- The outcome `r` of an operation, when it is an exception, is the outcome `R` of the whole body, and the state is
the one the operation left. -/
def Stops (r : Py α × σ) (R : Py β × σ) : Prop := ∀ e s, r = (.error e, s) → R = (.error e, s)

/-- The outcome `r` of something that ran in a generator expression, as its consumer sees it. -/
def genRun : Py α × σ → Py α × σ
  | (.error e, s) => (.error (genExc e), s)
  | r => r

/-- `m`, run in a generator expression. -/
def inGen (m : EM σ α) : EM σ α := fun s => genRun (m s)

theorem genRun_ok {r : Py α × σ} {a : α} {s : σ} (h : genRun r = (.ok a, s)) : r = (.ok a, s) := by
  rcases r with ⟨_ | _, _⟩
  · exact nomatch congrArg Prod.fst h
  · exact h

theorem inGen_ok {m : EM σ α} {s s' : σ} {a : α} (h : m s = (.ok a, s')) : inGen m s = (.ok a, s') := by
  simp only [inGen, h, genRun]

theorem inGen_err {m : EM σ α} {s s' : σ} {e : PyExc} (h : m s = (.error e, s')) : inGen m s = (.error (genExc e), s') := by
  simp only [inGen, h, genRun]

theorem inGen_bind (m : EM σ α) (f : α → EM σ β) (s : σ) :
    inGen (m >>= f) s = (inGen m >>= fun a => inGen (f a)) s := by
  simp only [inGen, bind_run]
  rcases m s with ⟨_ | _, _⟩ <;> rfl

/-- `r` is the outcome of the next operation of a body with the outcome `R`: an exception of it is `R`, and after a value,
`k` holds of the value and the state. -/
def Then (r : Py α × σ) (R : Py β × σ) (k : α → σ → Prop) : Prop := Stops r R ∧ ∀ a s, r = (.ok a, s) → k a s

theorem then_run {m : EM σ α} {f : α → EM σ β} {s : σ} {R : Py β × σ} {k : α → σ → Prop} (hR : R = (m >>= f) s)
    (h : ∀ a s', m s = (.ok a, s') → R = f a s' → k a s') : Then (m s) R k := by
  subst hR
  refine ⟨fun e s' he => ?_, fun a s' ha => h a s' ha ?_⟩
  · rw [bind_run, he]
  · rw [bind_run, ha]

end

/-- The classes these bodies test with `isinstance`. -/
inductive Kind where
  | int | bool | partialObj | partialmethodObj | staticMethod | methodObj | tuple | dict
  | cls | unionType | forwardRef | genericAlias
  deriving DecidableEq, Repr

/-- The objects these bodies make. -/
inductive Made where
  /-- `{}`. -/
  | dict
  /-- A new tuple of these objects, and a new dict of these keywords. -/
  | tuple (l : List Ref)
  | kwdict (kw : List (String × Ref))
  /-- `(s,)`, a tuple of one `str`. -/
  | strs (l : List String)
  /-- `lambda : {'maxsize': maxsize, 'typed': typed}`, Lib/functools.py:590 and :599. -/
  | params (maxsize typed : Ref)
  /-- The `wrapper` of `_warn_python_reduce_kwargs`, Lib/functools.py:1184. -/
  | reduceWrapper (pyReduce : Ref)
  /-- The function `name` that `singledispatch(func)` makes, all of one call sharing its variables. -/
  | sdFunction (name : String) (func : Ref)
  /-- `lambda f: register(cls, f)`, Lib/functools.py:952. -/
  | registerWith (cls : Ref)
  /-- An instance of the class `K` of `cmp_to_key(mycmp)`, without `obj`. -/
  | key (mycmp : Ref)
  /-- A class of this name, as `type.__new__` makes it, before `__init_subclass__`. -/
  | cls (name : String)
  deriving DecidableEq, Repr

/-- What operations on objects do. -/
structure EWorld (σ : Type) where
  getattr : Ref → String → EM σ Ref
  setattr : Ref → String → Ref → EM σ Unit
  call : Ref → List Ref → List (String × Ref) → EM σ Ref
  /-- `isinstance(o, C)`: it can read `o.__class__`. -/
  isinst : Ref → Kind → EM σ Bool
  /-- The truth test of `if` and `not`. -/
  truth : Ref → EM σ Bool
  /-- `a < b` and its siblings, with the object they give. -/
  cmp : CmpOp → Ref → Ref → EM σ Ref
  repr : Ref → EM σ String
  /-- `f"{o}"`. -/
  format : Ref → EM σ String
  /-- `d[k] = v`. -/
  setitem : Ref → Ref → Ref → EM σ Unit
  /-- `o[k]`. -/
  item : Ref → Ref → EM σ Ref
  /-- `a <op> b` for `+=`, `-` and `*`. -/
  binop : String → Ref → Ref → EM σ Ref
  /-- `o[i:]`. -/
  sliceFrom : Ref → Ref → EM σ Ref
  /-- `{**a, **b}`. -/
  mergeDicts : Ref → Ref → EM σ Ref
  /-- `len(o)`. -/
  len : Ref → EM σ Int
  /-- `iter(o)`, and `next` of an iterator, `none` at its end. -/
  iter : Ref → EM σ Ref
  next : Ref → EM σ (Option Ref)
  /-- `a, b = o` and `a, b, c, d = o`. -/
  unpack2 : Ref → EM σ (Ref × Ref)
  unpack4 : Ref → EM σ (Ref × Ref × Ref × Ref)
  /-- `issubclass(c, C)`. -/
  issub : Ref → Kind → EM σ Bool
  /-- `callable(o)`, which runs nothing. -/
  callable : Ref → σ → Bool
  /-- `type(o)`. -/
  typeOf : Ref → σ → Ref
  /-- A new object. -/
  new : Made → σ → Ref × σ
  /-- `isinstance(e, AttributeError)` and `isinstance(e, TypeError)`. -/
  isAttr : PyExc → Bool
  isType : PyExc → Bool
  none : Ref
  int : Int → Ref
  str : String → Ref
  bool : Bool → Ref
  /-- A module global, or a class of `builtins`. -/
  glob : String → Ref
  /-- `getattr(object, name, None)`. -/
  objectAttr : String → Ref
  /-- The items of a tuple of names, for `assigned` and `updated`. -/
  names : Ref → List String
  /-- The value of an `int`. -/
  intOf : Ref → Int
  attr_named : ∀ m, isAttr (.named "AttributeError" m) = true
  type_type : ∀ m, isType (.typeError m) = true
  assigned_names : names (glob "WRAPPER_ASSIGNMENTS") = wrapperAssignments
  updated_names : names (glob "WRAPPER_UPDATES") = wrapperUpdates
  int_of : ∀ i, intOf (int i) = i

variable {σ : Type}

def EWorld.make (W : EWorld σ) (m : Made) : EM σ Ref := fun s => (.ok (W.new m s).1, (W.new m s).2)
def EWorld.isCallable (W : EWorld σ) (o : Ref) : EM σ Bool := fun s => (.ok (W.callable o s), s)
def EWorld.type (W : EWorld σ) (o : Ref) : EM σ Ref := fun s => (.ok (W.typeOf o s), s)

/-- `getattr(o, name, dflt)`: only an `AttributeError` gives the default. -/
def getattrD (W : EWorld σ) (o : Ref) (name : String) (dflt : Ref) : EM σ Ref :=
  tryE (W.getattr o name) W.isAttr (pure dflt)

/-- `hasattr(o, name)`. -/
def hasattr (W : EWorld σ) (o : Ref) (name : String) : EM σ Bool :=
  tryE (do let _ ← W.getattr o name; pure true) W.isAttr (pure false)

/-- `getattr(o, a, d)` gives `v`. -/
def ReadsOr (W : EWorld σ) (o : Ref) (a : String) (d v : Ref) (s s' : σ) : Prop :=
  W.getattr o a s = (.ok v, s') ∨ (v = d ∧ ∃ e, W.getattr o a s = (.error e, s') ∧ W.isAttr e = true)

theorem tryD_ok (W : EWorld σ) (o : Ref) (a : String) (d v : Ref) (s s' : σ) (h : ReadsOr W o a d v s s') :
    getattrD W o a d s = (.ok v, s') := by
  rcases h with h | ⟨rfl, e, h, he⟩
  · simp only [getattrD, tryE_run, h]
  · simp only [getattrD, tryE_run, h, he, if_true, pure_run]

theorem tryD_err (W : EWorld σ) (o : Ref) (a : String) (d : Ref) (e : PyExc) (s s' : σ)
    (h : W.getattr o a s = (.error e, s')) (he : W.isAttr e = false) : getattrD W o a d s = (.error e, s') := by
  simp only [getattrD, tryE_run, h, he, Bool.false_eq_true, if_false]

theorem hasattr_true (W : EWorld σ) (o : Ref) (a : String) (v : Ref) (s s' : σ) (h : W.getattr o a s = (.ok v, s')) :
    hasattr W o a s = (.ok true, s') := by
  simp only [hasattr, tryE_run, bind_run, h, pure_run]

theorem hasattr_err (W : EWorld σ) (o : Ref) (a : String) (e : PyExc) (s s' : σ) (h : W.getattr o a s = (.error e, s')) :
    hasattr W o a s = if W.isAttr e then (.ok false, s') else (.error e, s') := by
  simp only [hasattr, tryE_run, bind_run, h, pure_run]

/-! ### Calls of functions of this file -/

/-- `'a'`, `'a' and 'b'`, `'a', 'b', and 'c'`: `format_missing`, Python/ceval.c. -/
def quoteNames : List String → String
  | [] => ""
  | [a] => s!"'{a}'"
  | [a, b] => s!"'{a}' and '{b}'"
  | l => ", ".intercalate (l.dropLast.map (fun a => s!"'{a}'")) ++ s!", and '{l.getLastD ""}'"

/-- Keyword arguments onto the parameters `params`, `slots` holding the values so far. -/
def bindKw (fname : String) (params : List String) :
    List (Option Ref) → List (String × Ref) → Py (List (Option Ref))
  | slots, [] => .ok slots
  | slots, (k, v) :: kw =>
    if k ∈ params then
      if (slots.getD (params.idxOf k) none).isSome then
        .error (.typeError s!"{fname}() got multiple values for argument '{k}'")
      else bindKw fname params (slots.set (params.idxOf k) (some v)) kw
    else .error (.typeError s!"~{fname}() got an unexpected keyword argument '{k}'")

/-- The arguments of a call of a Python function with the parameters `params`, the first `req` of them without a
default: `initialize_locals`, Python/ceval.c. Keywords come first, then too many positional arguments, then missing
ones. `none` is a parameter left at its default. The message for an unknown keyword may end in a suggestion (`~`). -/
def bindParams (fname : String) (params : List String) (req : Nat) (args : List Ref) (kw : List (String × Ref)) :
    Py (List (Option Ref)) := do
  let given := (args.take params.length).map some
  let slots ← bindKw fname params (given ++ List.replicate (params.length - given.length) none) kw
  if params.length < args.length then
    let takes := if req = params.length then toString req else s!"from {req} to {params.length}"
    .error (.typeError s!"{fname}() takes {takes} positional arguments but {args.length} were given")
  else
    let missing := ((params.zip slots).take req).filterMap (fun p => if p.2.isNone then some p.1 else none)
    if missing.isEmpty then .ok slots
    else .error (.typeError
      s!"{fname}() missing {missing.length} required positional argument{if missing.length = 1 then "" else "s"}: {quoteNames missing}")

/-- The item `l[i]` of a tuple, a negative index counting from the end; `none` is an `IndexError`. -/
def pyItem (l : List Ref) (i : Int) : Option Ref :=
  let j := if i < 0 then i + l.length else i
  if j < 0 then none else l[j.toNat]?

/-- Code that does not touch the state. -/
def lift {α : Type} (r : Py α) : EM σ α := fun s => (r, s)

theorem lift_run {α : Type} (r : Py α) (s : σ) : (lift r : EM σ α) s = (r, s) := rfl

/-! ### `update_wrapper` and `wraps`, Lib/functools.py:32-77 -/

/-- One pass of the first loop, Lib/functools.py:50-56. The `setattr` is in the `else`, outside the `try`. -/
def assignAttr (W : EWorld σ) (wrapper wrapped : Ref) (attr : String) : EM σ Unit := do
  let r ← tryE (do let v ← W.getattr wrapped attr; pure (some v)) W.isAttr (pure none)
  match r with
  | none => pure ()
  | some value => W.setattr wrapper attr value

/-- One pass of the second loop, Lib/functools.py:57-58:
`getattr(wrapper, attr).update(getattr(wrapped, attr, {}))`. -/
def updateAttr (W : EWorld σ) (wrapper wrapped : Ref) (attr : String) : EM σ Unit := do
  let target ← W.getattr wrapper attr
  let update ← W.getattr target "update"
  let empty ← W.make .dict
  let source ← getattrD W wrapped attr empty
  let _ ← W.call update [source] []
  pure ()

/-- `update_wrapper`, Lib/functools.py:35-63. -/
def updateWrapper (W : EWorld σ) (wrapper wrapped assigned updated : Ref) : EM σ Ref := do
  forE (assignAttr W wrapper wrapped) (W.names assigned)
  forE (updateAttr W wrapper wrapped) (W.names updated)
  W.setattr wrapper "__wrapped__" wrapped
  pure wrapper

/-- A call `update_wrapper(*args, **kw)`. -/
def updateWrapperCall (W : EWorld σ) (args : List Ref) (kw : List (String × Ref)) : EM σ Ref := do
  let a ← lift (bindParams "update_wrapper" ["wrapper", "wrapped", "assigned", "updated"] 2 args kw)
  updateWrapper W ((a.getD 0 none).getD W.none) ((a.getD 1 none).getD W.none)
    ((a.getD 2 none).getD (W.glob "WRAPPER_ASSIGNMENTS")) ((a.getD 3 none).getD (W.glob "WRAPPER_UPDATES"))

/-- An object as an argument that `partial` stores. -/
def asArg (W : EWorld σ) (o : Ref) : PArg Ref := if o = W.glob "Placeholder" then .ph else .val o

/-- `wraps(wrapped, assigned=WRAPPER_ASSIGNMENTS, updated=WRAPPER_UPDATES)`, Lib/functools.py:65-77, through the
model of `partial`. `none` is an argument left out. -/
def wraps (W : EWorld σ) (wrapped : Ref) (assigned updated : Option Ref) : Py (Fn Ref) :=
  let assigned := assigned.getD (W.glob "WRAPPER_ASSIGNMENTS")
  let updated := updated.getD (W.glob "WRAPPER_UPDATES")
  partialNewC none (.base updateWrapperId) []
    [("wrapped", asArg W wrapped), ("assigned", asArg W assigned), ("updated", asArg W updated)]

/-- Calling what `wraps` returned: `partial` calls `update_wrapper`. -/
def decorate (W : EWorld σ) (p : Fn Ref) (args : List Ref) (kw : List (String × Ref)) : EM σ Ref := do
  let c ← lift (callFn p args kw)
  if c.id = updateWrapperId then updateWrapperCall W c.args c.kw else raise .modelFuel

/-! ### `_warn_python_reduce_kwargs`, Lib/functools.py:1182-1196 -/

/-- `os.path.dirname(p)`, Lib/posixpath.py:177-184, on characters. -/
def dirname (p : List Char) : List Char :=
  let head := (p.reverse.dropWhile (· ≠ '/')).reverse
  if head.all (· = '/') then head else (head.reverse.dropWhile (· = '/')).reverse

/-- The body of the `wrapper`, Lib/functools.py:1184-1195. `file` is `__file__`; the two imports are taken to succeed. -/
def reduceWrapper (W : EWorld σ) (file : String) (pyReduce : Ref) (args : List Ref) (kwargs : List (String × Ref)) :
    EM σ Ref := do
  if "function" ∈ kwargs.map (·.1) ∨ "sequence" ∈ kwargs.map (·.1) then
    let prefixes ← W.make (.strs [String.ofList (dirname file.toList)])
    let _ ← W.call (W.glob "warnings.warn") [W.str reduceKwMessage, W.glob "DeprecationWarning"]
      [("skip_file_prefixes", prefixes)]
  W.call pyReduce args kwargs

/-- `_warn_python_reduce_kwargs(py_reduce)`: `@wraps(py_reduce)` on the new function. -/
def warnPythonReduce (W : EWorld σ) (pyReduce : Ref) : EM σ Ref := do
  let deco ← lift (wraps W pyReduce none none)
  let wrapper ← W.make (.reduceWrapper pyReduce)
  decorate W deco [wrapper] []

/-! ### `lru_cache`, Lib/functools.py:555-602 -/

/-- What `lru_cache(maxsize, typed)` returns: the cached function, or `decorating_function` with its two variables. -/
inductive LruOut where
  | cached (wrapper : Ref)
  | decorator (maxsize typed : Ref)
  deriving DecidableEq, Repr

/-- Lib/functools.py:589-591 and :598-600. -/
def lruWrap (W : EWorld σ) (user maxsize typed : Ref) : EM σ Ref := do
  let wrapper ← W.call (W.glob "_lru_cache_wrapper") [user, maxsize, typed, W.glob "_CacheInfo"] []
  let params ← W.make (.params maxsize typed)
  W.setattr wrapper "cache_parameters" params
  updateWrapper W wrapper user (W.glob "WRAPPER_ASSIGNMENTS") (W.glob "WRAPPER_UPDATES")

def lruFirstArgMsg : String := "Expected first argument to be an integer, a callable, or None"

/-- `lru_cache(maxsize=128, typed=False)`; `none` is an argument left out. -/
def lruCache (W : EWorld σ) (maxsize typed : Option Ref) : EM σ LruOut := do
  let maxsize := maxsize.getD (W.int 128)
  let typed := typed.getD (W.bool false)
  if ← W.isinst maxsize .int then
    let neg ← W.cmp .lt maxsize (W.int 0)
    if ← W.truth neg then return .decorator (W.int 0) typed
    else return .decorator maxsize typed
  else if ← (do if ← W.isCallable maxsize then W.isinst typed .bool else pure false) then
    let w ← lruWrap W maxsize (W.int 128) typed
    return .cached w
  else if maxsize ≠ W.none then raise (.typeError lruFirstArgMsg)
  else return .decorator maxsize typed

/-- What calling the object `m` gives, for the `lambda` of `cache_parameters`: the items of the dict. -/
def paramsCall : Made → Option (List (String × Ref))
  | .params m t => some [("maxsize", m), ("typed", t)]
  | _ => none

/-! ### `total_ordering`, Lib/functools.py:188-199 -/

/-- The module function in the slot `op` of `_convert[root]`, such as `_gt_from_lt`. -/
def genName (root op : OrdOp) : String :=
  "_" ++ ((op.name.drop 2).take 2).toString ++ "_from_" ++ ((root.name.drop 2).take 2).toString

/-- `{op for op in _convert if getattr(cls, op, None) is not getattr(object, op, None)}`, :191. -/
def rootsE (W : EWorld σ) (cls : Ref) : List OrdOp → EM σ (List OrdOp)
  | [] => pure []
  | o :: os => do
    let v ← getattrD W cls o.name W.none
    let rest ← rootsE W cls os
    pure (if v ≠ W.objectAttr o.name then o :: rest else rest)

/-- The loop at Lib/functools.py:195-198. The `__name__` of the module's function is written first. -/
def fillE (W : EWorld σ) (cls : Ref) (roots : List OrdOp) (root : OrdOp) : List OrdOp → EM σ Unit
  | [] => pure ()
  | o :: os =>
    if o ∉ roots then do
      W.setattr (W.glob (genName root o)) "__name__" (W.str o.name)
      W.setattr cls o.name (W.glob (genName root o))
      fillE W cls roots root os
    else fillE W cls roots root os

def noRootMsg : String := "must define at least one ordering operation: < > <= >="

/-- `total_ordering(cls)`. -/
def totalOrderingE (W : EWorld σ) (cls : Ref) : EM σ Ref := do
  let roots ← rootsE W cls ordOps
  match maxRoot roots with
  | none => raise (.valueError noRootMsg)
  | some root =>
    fillE W cls roots root ((convert root).map (·.1))
    pure cls

/-! ### `cmp_to_key`, Lib/functools.py:206-223 -/

/-- What the body of `class K` binds. -/
inductive KMember where
  | slots (names : List String)
  | init
  | compare (op : CmpOp)
  | noneValue
  deriving DecidableEq, Repr

/-- The namespace of `class K(object)`, Lib/functools.py:209-222, in order. -/
def kNamespace : List (String × KMember) :=
  [("__slots__", .slots ["obj"]), ("__init__", .init), ("__lt__", .compare .lt), ("__gt__", .compare .gt),
   ("__eq__", .compare .eq), ("__le__", .compare .le), ("__ge__", .compare .ge), ("__hash__", .noneValue)]

/-- `return mycmp(self.obj, other.obj) <op> 0`, Lib/functools.py:212-221. -/
def keyBody (W : EWorld σ) (mycmp : Ref) (op : CmpOp) (self other : Ref) : EM σ Ref := do
  let a ← W.getattr self "obj"
  let b ← W.getattr other "obj"
  let r ← W.call mycmp [a, b] []
  W.cmp op r (W.int 0)

def CmpOp.dunder : CmpOp → String
  | .lt => "__lt__" | .le => "__le__" | .eq => "__eq__" | .ne => "__ne__" | .gt => "__gt__" | .ge => "__ge__"

/-- `type(self).<dunder of op>(self, other)` for a key: the method of `K`, or, where `K` has none, the one of
`object`. That one is only needed for `__ne__`: `object_richcompare`, Objects/typeobject.c, negates the truth of
`__eq__`. -/
def keyCompare (W : EWorld σ) (mycmp : Ref) (op : CmpOp) (self other : Ref) : EM σ Ref :=
  match kNamespace.lookup (CmpOp.dunder op) with
  | some (.compare o) => keyBody W mycmp o self other
  | some _ => raise .modelFuel
  | none => do
    let r ← (match kNamespace.lookup "__eq__" with
      | some (.compare o) => keyBody W mycmp o self other
      | _ => raise .modelFuel)
    if r = W.glob "NotImplemented" then pure r
    else do
      let t ← W.truth r
      pure (W.bool (!t))

/-- `K(*args, **kw)`: a new instance, then `__init__`, Lib/functools.py:210-211. -/
def keyNewE (W : EWorld σ) (mycmp : Ref) (args : List Ref) (kw : List (String × Ref)) : EM σ Ref := do
  let self ← W.make (.key mycmp)
  let a ← lift (bindParams "cmp_to_key.<locals>.K.__init__" ["self", "obj"] 2 (self :: args) kw)
  W.setattr self "obj" ((a.getD 1 none).getD W.none)
  pure self

/-- `hash(k)` for an instance of a class `name` with this namespace over `object`: `__hash__ = None`, written or added by
`type_ready_set_hash` for a class that defines `__eq__` alone, is "unhashable"; otherwise it is `object`'s, by
identity. -/
def classHash (name : String) (ns : List (String × KMember)) (self : Ref) : Py Ref :=
  let unhashable : Py Ref := .error (.typeError s!"unhashable type: '{name}'")
  match ns.lookup "__hash__" with
  | some .noneValue => unhashable
  | some _ => .error .modelFuel
  | none => if (ns.lookup "__eq__").isSome then unhashable else .ok self

/-! ### `_PlaceholderType.__init_subclass__`, Lib/functools.py:281-282 -/

/-- `raise TypeError(f"type '{cls.__name__}' is not an acceptable base type")`; the arguments are taken and unused. -/
def initSubclass (W : EWorld σ) (cls : Ref) (_args : List Ref) (_kwargs : List (String × Ref)) : EM σ Unit := do
  let name ← W.getattr cls "__name__"
  let t ← W.format name
  raise (.typeError s!"type '{t}' is not an acceptable base type")

/-- `class name(_PlaceholderType, **kw)`, or `type(name, (_PlaceholderType,), {}, **kw)`: `type_new`,
Objects/typeobject.c, makes the class and then calls `super(cls, cls).__init_subclass__(**kw)`, whose result it drops. -/
def subclassPlaceholder (W : EWorld σ) (name : String) (kw : List (String × Ref)) : EM σ Ref := do
  let c ← W.make (.cls name)
  initSubclass W c [] kw
  pure c

/-! ### `cached_property.__get__`, Lib/functools.py:1153-1178 -/

def noNameMsg : String := "Cannot use cached_property instance without calling __set_name__ on it."

/-- `f"... {type(instance).__name__!r} ... {self.attrname!r} ..."`, both messages: the two texts, in order. -/
def cpNames (W : EWorld σ) (self inst : Ref) : EM σ (String × String) := do
  let n ← W.getattr (← W.type inst) "__name__"
  let t ← W.repr n
  let a ← W.getattr self "attrname"
  let u ← W.repr a
  pure (t, u)

/-- `cached_property.__get__(self, instance, owner)`. -/
def cachedGetE (W : EWorld σ) (self inst : Ref) : EM σ Ref := do
  if inst = W.none then pure self else
  let name ← W.getattr self "attrname"
  if name = W.none then raise (.typeError noNameMsg) else
  let cache ← tryE (W.getattr inst "__dict__") W.isAttr (do
    let (t, u) ← cpNames W self inst
    raise (.typeError s!"No '__dict__' attribute on {t} instance to cache {u} property."))
  let get ← W.getattr cache "get"
  let name ← W.getattr self "attrname"
  let val ← W.call get [name, W.glob "_NOT_FOUND"] []
  if val = W.glob "_NOT_FOUND" then
    let func ← W.getattr self "func"
    let val ← W.call func [inst] []
    tryE (do
        let name ← W.getattr self "attrname"
        W.setitem cache name val)
      W.isType (do
        let (t, u) ← cpNames W self inst
        raise (.typeError
          s!"The '__dict__' attribute on {t} instance does not support item assignment for caching {u} property."))
    pure val
  else pure val

/-! ### `singledispatch`, Lib/functools.py:896-1012, outside `dispatch` and `register` -/

/-- `singledispatch(func)`. The functions it makes share `registry`, `dispatch_cache`, `cache_token` and `funcname`; `func`
is under `object` in the registry from :1006 on (`Dispatcher`, Dispatch.lean). -/
def singledispatchE (W : EWorld σ) (func : Ref) : EM σ Ref := do
  let dispatch ← W.make (.sdFunction "dispatch" func)
  let register ← W.make (.sdFunction "register" func)
  let wrapper ← W.make (.sdFunction "wrapper" func)
  let _funcname ← getattrD W func "__name__" (W.str "singledispatch function")
  W.setattr wrapper "register" register
  W.setattr wrapper "dispatch" dispatch
  let proxy ← W.make (.sdFunction "registry" func)
  W.setattr wrapper "registry" proxy
  let clear ← W.make (.sdFunction "_clear_cache" func)
  W.setattr wrapper "_clear_cache" clear
  let _ ← updateWrapper W wrapper func (W.glob "WRAPPER_ASSIGNMENTS") (W.glob "WRAPPER_UPDATES")
  pure wrapper

/-- The body of `wrapper(*args, **kw)`, Lib/functools.py:999-1003, with the `funcname` and the `dispatch` it shares. -/
def sdWrapperCall (W : EWorld σ) (funcname : Ref) (dispatch : Ref → EM σ Ref) (args : List Ref)
    (kw : List (String × Ref)) : EM σ Ref :=
  match args with
  | [] => do
    let t ← W.format funcname
    raise (.typeError s!"{t} requires at least 1 positional argument")
  | a :: _ => do
    let cls ← W.getattr a "__class__"
    let impl ← dispatch cls
    W.call impl args kw

/-! ### `singledispatchmethod`, Lib/functools.py:1017-1120 -/

/-- `singledispatchmethod.__init__(self, func)`, Lib/functools.py:1023-1028. -/
def sdmInitE (W : EWorld σ) (self func : Ref) : EM σ Unit := do
  let ok ← (do if ← W.isCallable func then pure true else hasattr W func "__get__")
  if ok then
    let d ← singledispatchE W func
    W.setattr self "dispatcher" d
    W.setattr self "func" func
  else
    let r ← W.repr func
    raise (.typeError s!"{r} is not callable or a descriptor")

/-- `try: name = <q> except AttributeError: try: name = <n> except AttributeError: name = '?'`. -/
def nameE (W : EWorld σ) (q n : EM σ Ref) : EM σ Ref :=
  tryE q W.isAttr (tryE n W.isAttr (pure (W.str "?")))

/-- `singledispatchmethod.__repr__`, Lib/functools.py:1044-1052. `self.func` is read inside both `try` blocks. -/
def sdmReprE (W : EWorld σ) (self : Ref) : EM σ String := do
  let name ← nameE W (do W.getattr (← W.getattr self "func") "__qualname__")
    (do W.getattr (← W.getattr self "func") "__name__")
  let t ← W.format name
  pure s!"<single dispatch method descriptor {t}>"

/-- `_singledispatchmethod_get.__repr__`, Lib/functools.py:1077-1088. -/
def getReprE (W : EWorld σ) (self : Ref) : EM σ String := do
  let name ← nameE W (W.getattr self "__qualname__") (W.getattr self "__name__")
  let obj ← W.getattr self "_obj"
  if obj ≠ W.none then
    let t ← W.format name
    let o ← W.getattr self "_obj"
    let r ← W.repr o
    pure s!"<bound single dispatch method {t} of {r}>"
  else
    let t ← W.format name
    pure s!"<single dispatch method {t}>"

/-- The five names of Lib/functools.py:1117-1118. -/
def lazyNames : List String :=
  ["__name__", "__qualname__", "__isabstractmethod__", "__annotations__", "__type_params__"]

/-- `_singledispatchmethod_get.__getattr__`, Lib/functools.py:1114-1120. -/
def getGetattrE (W : EWorld σ) (self : Ref) (name : String) : EM σ Ref := do
  if name ∉ lazyNames then raise (.named "AttributeError" "") else
  let u ← W.getattr self "_unbound"
  let f ← W.getattr u "func"
  W.getattr f name

/-- `_singledispatchmethod_get.__call__`, Lib/functools.py:1090-1112. -/
def getCallE (W : EWorld σ) (self : Ref) (args : List Ref) (kwargs : List (String × Ref)) : EM σ Ref := do
  if args.isEmpty then
    let u ← W.getattr self "_unbound"
    let f ← W.getattr u "func"
    let n ← getattrD W f "__name__" (W.str "singledispatchmethod method")
    let t ← W.format n
    raise (.typeError s!"{t} requires at least 1 positional argument")
  else
  let dispatch ← W.getattr self "_dispatch"
  let i ← W.getattr self "_dispatch_arg_index"
  match pyItem args (W.intOf i) with
  | none => raise (.indexError "tuple index out of range")
  | some a =>
  let cls ← W.getattr a "__class__"
  let method ← W.call dispatch [cls] []
  if ← hasattr W method "__get__" then
    let skip ← (do
      if ← W.isinst method .staticMethod then
        let i ← W.getattr self "_dispatch_arg_index"
        pure (decide (W.intOf i = 1))
      else pure false)
    let get ← W.getattr method "__get__"
    let obj ← W.getattr self "_obj"
    let cls ← W.getattr self "_cls"
    let method ← W.call get [obj, cls] []
    let skip ← (do
      if ← W.isinst method .methodObj then
        let i ← W.getattr self "_dispatch_arg_index"
        pure (decide (W.intOf i = 1))
      else pure skip)
    if skip then W.call method (args.drop 1) kwargs
    else W.call method args kwargs
  else W.call method args kwargs

end PyLean.CoreLibs.Functools.Eff
