import PyLean.CoreLibs.Functools.Partial

/-!
Object-identity models of the small descriptor bodies of Lib/functools.py (3.15.2):
`_PlaceholderType.__repr__` and `__reduce__` (:289-293), `partialmethod._make_unbound_method` (:453-470),
`partialmethod.__get__` (:472-489), `partialmethod.__isabstractmethod__` (:491-493),
`singledispatchmethod.__isabstractmethod__` (:1040-1042), and the `__wrapped__` and `register` properties of
`_singledispatchmethod_get` (:1122-1128).

Every object is an identity `Ref`, so `is` is `=` on `Ref` and nothing else is. The objects these bodies own
live in an `OHeap`: the attributes of each `partialmethod`, the `_method` functions and bound methods the model
makes, and the `__dict__` of each `singledispatchmethod` and `_singledispatchmethod_get`. Everything else (an
attribute read, `setattr` or call on any other object, `bool()` of one, and the `partial` constructor) is a
callback of the `OWorld`, which can raise any exception and can change the whole heap, so a callback can
rebind `self.func` while it runs.
-/

namespace PyLean.CoreLibs.Functools.Descr

open PyLean PyLean.CoreLibs.Functools

/-! ### `_PlaceholderType.__repr__` and `__reduce__` -/

/-- Module globals by name, then the builtins: what `eval(src, vars(functools))` looks a name up in. -/
abbrev NS := List (String × Nat)

/-- Lib/functools.py:295, `Placeholder = _PlaceholderType()`, run on the namespace `ns` and the class state
`s` it finds. The pure-Python module keeps this binding; the C import at :437-440 replaces it in the C twin. -/
def moduleInit (ns : NS) (s : PhState) : NS × PhState :=
  (("Placeholder", (placeholderNewPy s).1) :: ns, (placeholderNewPy s).2)

/-- `_PlaceholderType.__repr__(self)`, Lib/functools.py:289-290: the same string for every instance. -/
def phRepr (_self : Nat) : String := placeholderRepr

/-- What `__reduce__` can return: a string means "the module global of this name"
(Lib/pickle.py:614-617); a tuple `(callable, args)` is rebuilt by calling. -/
inductive Reduced where
  | str (name : String)
  | callCls (args : List Nat)
  deriving Repr, DecidableEq

/-- `_PlaceholderType.__reduce__(self)`, Lib/functools.py:292-293. -/
def phReduce (_self : Nat) : Reduced := .str placeholderReduce

/-- `src.split('.')`, on characters. -/
def splitDots : List Char → List (List Char)
  | [] => [[]]
  | c :: cs =>
    if c = '.' then [] :: splitDots cs
    else match splitDots cs with
      | [] => [[c]]
      | w :: ws => (c :: w) :: ws

/-- A Python identifier, ASCII only: a non-ASCII identifier is out of scope here. -/
def isIdent : List Char → Bool
  | [] => false
  | c :: cs => (c.isAlpha || c == '_') && cs.all (fun d => d.isAlphanum || d == '_')

/-- A module global by name. -/
def nsLookup (ns : NS) (k : List Char) : Option Nat := (ns.find? (fun q => q.1.toList == k)).map (·.2)

/-- `eval(src, vars(functools))` for `src` a dotted name `a.b.c`: the first part is looked up in `ns`, each
later part is `getattr` on the object so far (`attr`, `none` for `AttributeError`). Any other text is a
`SyntaxError`. Keywords such as `None` are not names and are out of scope. -/
def evalDotted (ns : NS) (attr : Nat → List Char → Option Nat) (src : String) : Py Nat :=
  let parts := splitDots src.toList
  if !(parts.all isIdent) then .error (.named "SyntaxError" "~invalid syntax") else
  match parts with
  | [] => .error (.named "SyntaxError" "~invalid syntax")
  | first :: rest =>
    match nsLookup ns first with
    | none => .error (.named "NameError" ("name '" ++ String.ofList first ++ "' is not defined"))
    | some v => rest.foldlM (fun o a => match attr o a with
        | some w => .ok w
        | none => .error (.named "AttributeError" "~has no attribute")) v

/-- `_getattribute(module, dotted_path)`, Lib/pickle.py:331-334, on the module namespace. -/
def walkPath (ns : NS) (attr : Nat → List Char → Option Nat) : List (List Char) → Option Nat
  | [] => none
  | first :: rest => (nsLookup ns first).bind (fun v => rest.foldlM (fun o a => attr o a) v)

def notSameMsg (r modName name : String) : String :=
  "Can't pickle " ++ r ++ ": it's not the same object as " ++ modName ++ "." ++ name

/-- `pickle.loads(pickle.dumps(x))` for an instance `x` whose class lives in module `modName`, once
`repr(x)` gave `r`, from `x.__reduce__()`. A string goes to `save_global` (Lib/pickle.py:614-617, 1164-1183):
`whichmodule` (:336-370) takes `obj.__module__`, the class attribute, refuses `<locals>`, and requires the
object at the path to be `x` itself; `find_class` (:1709-1726) reads the same path when loading. Names with a
`.__` part, which `save_global` mangles first, and the copyreg extension registry are out of scope. A tuple
`(type(self), args)` is `save_reduce` and `load_reduce` (:1728-1733): the class is called again, which is
`_PlaceholderType.__new__`. -/
def pickleRoundTrip (ns : NS) (attr : Nat → List Char → Option Nat) (modName : String) (r : String)
    (s : PhState) (x : Nat) : Reduced → Py Nat
  | .str name =>
    let path := splitDots name.toList
    if path.contains "<locals>".toList then .error (.named "PicklingError" ("Can't pickle local object " ++ r))
    else
    match walkPath ns attr path with
    | none => .error (.named "PicklingError"
        ("Can't pickle " ++ r ++ ": it's not found as " ++ modName ++ "." ++ name))
    | some y =>
      if y ≠ x then .error (.named "PicklingError" (notSameMsg r modName name))
      else
        match walkPath ns attr path with
        | none => .error (.named "AttributeError" "~Can't resolve path")
        | some z => .ok z
  | .callCls args =>
    if args ≠ [] then .error (.typeError "~takes 1 positional argument") else .ok (placeholderNewPy s).1

/-! ### Objects -/

/-- An object identity. -/
abbrev Ref := Nat

/-- The instance attributes of a `partialmethod`, as `_partial_new` sets them at Lib/functools.py:350-356:
`func`, `args` (a `Placeholder` in it written `.ph`), `keywords`, `_phcount` and `_merger`, the order list of
`itemgetter(*order)` or `None`. -/
structure PmRec where
  func : Ref
  args : List (PArg Ref)
  keywords : List (String × Ref)
  phcount : Nat
  merger : Option (List Nat)
  deriving DecidableEq

/-- A `_method` function made by `_make_unbound_method`: its closure cell `self` and the two attributes set at
Lib/functools.py:468-469. `__partialmethod__` is the cell, the same identity. -/
structure UFn where
  pm : Ref
  abstract : Ref
  deriving DecidableEq

/-- The heap. `pms` gives the attributes of each `partialmethod` (`none`: deleted, so the first attribute a body reads raises `AttributeError` naming it; deleting
some of the five attributes but not others is out of scope, and so is any other value for `_merger`), `fns` each `_method` function, `bound` each method object the model makes as its
`(__self__, __func__)`, `sdms` and `getters` the `__dict__` of each `singledispatchmethod` and
`_singledispatchmethod_get`. `next` is the next fresh identity, and `ext` is whatever else user code keeps. -/
structure OHeap (σ : Type) where
  pms : Ref → Option PmRec
  fns : Ref → Option UFn
  bound : Ref → Option (Ref × Ref)
  sdms : Ref → Option (List (String × Ref))
  getters : Ref → Option (List (String × Ref))
  next : Nat
  ext : σ

/-- What runs outside these bodies. `getattr`, `setattr`, `call` and `nbBool` (`__bool__` or `__len__` of an
object other than the three constants) act on any object these bodies do not own; `mkPartial` is the module's
`partial(new_func, *args, **keywords)`, modelled in Partial.lean. Each can raise and can change the heap.
`attrSub` names the user classes that subclass `AttributeError`. `noneR`, `falseR` and `trueR` are the three
singletons and `registerFn` is the function `singledispatchmethod.register` in the class dict. -/
structure OWorld (σ : Type) where
  getattr : Ref → String → OHeap σ → Py Ref × OHeap σ
  setattr : Ref → String → Ref → OHeap σ → Py Unit × OHeap σ
  call : Ref → List Ref → List (String × Ref) → OHeap σ → Py Ref × OHeap σ
  mkPartial : Ref → List (PArg Ref) → List (String × Ref) → OHeap σ → Py Ref × OHeap σ
  nbBool : Ref → OHeap σ → Py Bool × OHeap σ
  attrSub : String → Bool
  noneR : Ref
  falseR : Ref
  trueR : Ref
  registerFn : Ref

/-- Type invariant of a world: `None`, `False` and `True` are three objects. -/
def OWorld.Wf {σ : Type} (W : OWorld σ) : Prop := W.noneR ≠ W.falseR ∧ W.noneR ≠ W.trueR ∧ W.falseR ≠ W.trueR

def upd {β : Type} (f : Ref → Option β) (k : Ref) (v : β) : Ref → Option β :=
  fun r => if r = k then some v else f r

def attrErr (msg : String) : PyExc := .named "AttributeError" msg

/-- `isinstance(e, AttributeError)`. -/
def isAttr {σ : Type} (W : OWorld σ) (e : PyExc) : Bool := e.className == "AttributeError" || W.attrSub e.className

variable {σ : Type}

/-- `getattr(o, name)`. A `singledispatchmethod` keeps `func` in its `__dict__`, and `register` is a function of
its class, so a read finds the `__dict__` first and otherwise makes a new bound method; neither name is a data
descriptor of the class. Every other read is the world's. -/
def getattrH (W : OWorld σ) (o : Ref) (name : String) (h : OHeap σ) : Py Ref × OHeap σ :=
  match h.sdms o with
  | some d =>
    if name = "func" ∨ name = "register" then
      match d.lookup name with
      | some v => (.ok v, h)
      | none =>
        if name = "register" then
          (.ok h.next, { h with next := h.next + 1, bound := upd h.bound h.next (o, W.registerFn) })
        else (.error (attrErr "'singledispatchmethod' object has no attribute 'func'"), h)
    else W.getattr o name h
  | none => W.getattr o name h

/-- `getattr(o, name, default)`, Python/bltinmodule.c builtin_getattr: only an `AttributeError` gives the
default, and any other exception propagates. -/
def getattrD (W : OWorld σ) (o : Ref) (name : String) (dflt : Ref) (h : OHeap σ) : Py Ref × OHeap σ :=
  match getattrH W o name h with
  | (.error e, h') => if isAttr W e then (.ok dflt, h') else (.error e, h')
  | r => r

/-- The attributes of the `partialmethod` `self`, read as `self.<name>`. -/
def pmNoAttr (name : String) : PyExc := attrErr ("'partialmethod' object has no attribute '" ++ name ++ "'")

def pmRead (h : OHeap σ) (self : Ref) (name : String) : Py PmRec :=
  match h.pms self with
  | some p => .ok p
  | none => .error (pmNoAttr name)

/-! ### `partialmethod` -/

/-- `partialmethod.__isabstractmethod__`, Lib/functools.py:491-493:
`getattr(self.func, "__isabstractmethod__", False)`. The object read is returned as it is. -/
def pmIsAbstract (W : OWorld σ) (self : Ref) (h : OHeap σ) : Py Ref × OHeap σ :=
  match pmRead h self "func" with
  | .error e => (.error e, h)
  | .ok p => getattrD W p.func "__isabstractmethod__" W.falseR h

/-- `partialmethod._make_unbound_method`, Lib/functools.py:453-470: `def _method` makes a new function first,
then :468 reads `self.__isabstractmethod__`, the property above (a data descriptor, so an instance attribute
cannot shadow it), and :468-469 set the two attributes, which cannot fail on a function. -/
def makeUnbound (W : OWorld σ) (self : Ref) (h : OHeap σ) : Py Ref × OHeap σ :=
  let f := h.next
  let h1 := { h with next := h.next + 1 }
  match pmIsAbstract W self h1 with
  | (.error e, h2) => (.error e, h2)
  | (.ok a, h2) => (.ok f, { h2 with fns := upd h2.fns f ⟨self, a⟩ })

def missingSelfMsg : String :=
  "partialmethod._make_unbound_method.<locals>._method() missing 1 required positional argument: 'cls_or_self'"

/-- A call of `_method(cls_or_self, /, *args, **keywords)`, Lib/functools.py:454-467, whose closure cell
`self` is `u.pm`. The cell is read at call time, so the attributes are the ones the heap holds now:
`_phcount`, then `_merger(self.args + args)` with its `IndexError`, `self.keywords`, `self.func`. -/
def methodCall (W : OWorld σ) (u : UFn) (args : List Ref) (kw : List (String × Ref)) (h : OHeap σ) :
    Py Ref × OHeap σ :=
  match args with
  | [] => (.error (.typeError missingSelfMsg), h)
  | first :: rest =>
    match pmRead h u.pm "_phcount" with
    | .error e => (.error e, h)
    | .ok p =>
      if p.phcount ≠ 0 then
        match p.merger with
        | none => (.error (.typeError "'NoneType' object is not callable"), h)
        | some order =>
          match itemget order (p.args ++ rest.map .val) with
          | .error _ => (.error (.typeError (missingMethodMsg p.phcount rest.length)), h)
          | .ok pto => W.call p.func (first :: valsOf pto ++ rest.drop p.phcount) (mergeKw p.keywords kw) h
      else W.call p.func (first :: valsOf p.args ++ rest) (mergeKw p.keywords kw) h

/-- `function.__get__(obj, cls)` on a `_method`, Objects/funcobject.c:1267-1273: the function itself when
`obj` is `None`, else a new bound method. -/
def funcGet (W : OWorld σ) (f obj : Ref) (h : OHeap σ) : Py Ref × OHeap σ :=
  if obj = W.noneR then (.ok f, h)
  else (.ok h.next, { h with next := h.next + 1, bound := upd h.bound h.next (obj, f) })

/-- Lib/functools.py:485-489: `if result is None: result = self._make_unbound_method().__get__(obj, cls)`. -/
def pmFinish (W : OWorld σ) (self obj : Ref) (result : Ref) (h : OHeap σ) : Py Ref × OHeap σ :=
  if result = W.noneR then
    match makeUnbound W self h with
    | (.error e, h') => (.error e, h')
    | (.ok f, h') => funcGet W f obj h'
  else (.ok result, h)

/-- `partialmethod.__get__(self, obj, cls=None)`, Lib/functools.py:472-489. `get` is whatever
`getattr(self.func, "__get__", None)` gives, so any descriptor, or none, is dispatched the same way; `self.func`
is read again after `get(obj, cls)` ran; `self.args` and `self.keywords` are passed to the module's `partial`;
the `try` at :481-484 covers both the read of `new_func.__self__` and the assignment. -/
def pmGet (W : OWorld σ) (self obj cls : Ref) (h : OHeap σ) : Py Ref × OHeap σ :=
  match pmRead h self "func" with
  | .error e => (.error e, h)
  | .ok p0 =>
    match getattrD W p0.func "__get__" W.noneR h with
    | (.error e, h1) => (.error e, h1)
    | (.ok get, h1) =>
      if get ≠ W.noneR then
        match W.call get [obj, cls] [] h1 with
        | (.error e, h2) => (.error e, h2)
        | (.ok nf, h2) =>
          match pmRead h2 self "func" with
          | .error e => (.error e, h2)
          | .ok p =>
            if nf ≠ p.func then
              match W.mkPartial nf p.args p.keywords h2 with
              | (.error e, h3) => (.error e, h3)
              | (.ok r, h3) =>
                match getattrH W nf "__self__" h3 with
                | (.error e, h4) => if isAttr W e then pmFinish W self obj r h4 else (.error e, h4)
                | (.ok v, h4) =>
                  match W.setattr r "__self__" v h4 with
                  | (.error e, h5) => if isAttr W e then pmFinish W self obj r h5 else (.error e, h5)
                  | (.ok _, h5) => pmFinish W self obj r h5
            else pmFinish W self obj W.noneR h2
      else pmFinish W self obj W.noneR h1

/-- Calling an object the model made, or any other through the world: a `_method`, a bound method over one
(which passes `__self__` first), or anything else. -/
def callObj (W : OWorld σ) (f : Ref) (args : List Ref) (kw : List (String × Ref)) (h : OHeap σ) :
    Py Ref × OHeap σ :=
  match h.fns f with
  | some u => methodCall W u args kw h
  | none =>
    match h.bound f with
    | some (s, g) =>
      match h.fns g with
      | some u => methodCall W u (s :: args) kw h
      | none => W.call f args kw h
    | none => W.call f args kw h

/-! ### `singledispatchmethod` -/

/-- `singledispatchmethod.__isabstractmethod__`, Lib/functools.py:1040-1042:
`getattr(self.func, '__isabstractmethod__', False)`. -/
def sdmIsAbstract (W : OWorld σ) (self : Ref) (h : OHeap σ) : Py Ref × OHeap σ :=
  match getattrH W self "func" h with
  | (.error e, h') => (.error e, h')
  | (.ok f, h') => getattrD W f "__isabstractmethod__" W.falseR h'

/-- `self._unbound` on a `_singledispatchmethod_get`: its `__dict__`, and otherwise `__getattr__('_unbound')`,
Lib/functools.py:1114-1119, which raises a bare `AttributeError` for a name outside its five. -/
def getterUnbound (h : OHeap σ) (self : Ref) : Py Ref :=
  match (h.getters self).bind (·.lookup "_unbound") with
  | some u => .ok u
  | none => .error (attrErr "")

/-- `_singledispatchmethod_get.__wrapped__`, Lib/functools.py:1122-1124: `self._unbound.func`. -/
def sdmWrapped (W : OWorld σ) (self : Ref) (h : OHeap σ) : Py Ref × OHeap σ :=
  match getterUnbound h self with
  | .error e => (.error e, h)
  | .ok u => getattrH W u "func" h

/-- `_singledispatchmethod_get.register`, Lib/functools.py:1126-1128: `self._unbound.register`. -/
def sdmGetRegister (W : OWorld σ) (self : Ref) (h : OHeap σ) : Py Ref × OHeap σ :=
  match getterUnbound h self with
  | .error e => (.error e, h)
  | .ok u => getattrH W u "register" h

/-- `g.<name>` for a property `name` of `_singledispatchmethod_get`, Objects/typeobject.c
slot_tp_getattr_hook: the property's getter runs, and an `AttributeError` from it calls
`__getattr__(name)`, which for `__wrapped__` or `register` raises a bare `AttributeError` (:1117-1119). -/
def getterProp (W : OWorld σ) (body : OWorld σ → Ref → OHeap σ → Py Ref × OHeap σ) (self : Ref)
    (h : OHeap σ) : Py Ref × OHeap σ :=
  match body W self h with
  | (.error e, h') => if isAttr W e then (.error (attrErr ""), h') else (.error e, h')
  | r => r

/-! ### The consumer of `__isabstractmethod__` -/

/-- `PyObject_IsTrue`, Objects/object.c:2139-2153: `True`, `False` and `None` without a call, else `__bool__` or `__len__`. -/
def isTrue (W : OWorld σ) (v : Ref) (h : OHeap σ) : Py Bool × OHeap σ :=
  if v = W.trueR then (.ok true, h)
  else if v = W.falseR then (.ok false, h)
  else if v = W.noneR then (.ok false, h)
  else W.nbBool v h

/-- `_PyObject_IsAbstract`, Objects/object.c:1252, which `abc` uses for each namespace value (Modules/_abc.c:405): an optional
attribute read (`AttributeError` is "absent"), then `PyObject_IsTrue`. `read` is the attribute read. -/
def isAbstractVia (W : OWorld σ) (read : OHeap σ → Py Ref × OHeap σ) (h : OHeap σ) : Py Bool × OHeap σ :=
  match read h with
  | (.error e, h') => if isAttr W e then (.ok false, h') else (.error e, h')
  | (.ok v, h') => isTrue W v h'

end PyLean.CoreLibs.Functools.Descr
