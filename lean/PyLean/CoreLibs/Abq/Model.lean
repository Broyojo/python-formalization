/-!
Modules/_abc.c of CPython 3.15.2, in a build with the GIL and with NDEBUG: the C part of abc.ABCMeta.

Objects are of a type O, told apart by `=`. A pointer that is NULL is `none`. A call outside of the file can answer anything of its type and change the whole state, also the fields of each _abc_data: it may run Python code. The fields of an _abc_data and the counter of the module are of this file, and are in the state.
-/

namespace PyLean.CoreLibs.Abq

inductive Cls | typeError | runtimeError | assertionError
  deriving DecidableEq, Repr
/-- An exception that a call left, or a new one of this file -/
inductive Exc (O : Type) | obj (o : O) | new (c : Cls) (text : String)
  deriving DecidableEq, Repr

/-- The three sets, which are NULL before the first use, and _abc_negative_cache_version -/
structure Data (O : Type) where
  registry : Option O
  cache : Option O
  negative : Option O
  version : Nat
  deriving DecidableEq, Repr
/-- Which of the sets a PyObject ** points to -/
inductive Field | registry | cache | negative
  deriving DecidableEq, Repr
def Data.get {O : Type} (d : Data O) : Field → Option O
  | .registry => d.registry | .cache => d.cache | .negative => d.negative
def Data.put {O : Type} (d : Data O) (f : Field) (x : Option O) : Data O :=
  match f with
  | .registry => { d with registry := x } | .cache => { d with cache := x } | .negative => { d with negative := x }

structure St (O S : Type) where
  exc : Option (Exc O)
  /-- state->abc_invalidation_counter -/
  counter : Nat
  /-- the objects of the type _abc_data, the newest first -/
  data : List (O × Data O)
  /-- state->_abc_data_type -/
  dataType : Option O
  rest : S
  deriving DecidableEq

/-- Calls that give an object, or NULL. getAttr o n: PyObject_GetAttr(); items: PyMapping_Items(); fast: PySequence_Fast(o, "items() returned non-iterable"); newSet, newFrozen: PySet_New() and PyFrozenSet_New(), of an object or of NULL; ref o cb: PyWeakref_NewRef(o, cb); callback wr: PyCFunction_NewEx(&_destroy_def, wr, NULL); iter: PyObject_GetIter(); next: PyIter_Next(); call o n a: PyObject_CallMethodOneArg(o, n, a); subclasses: PyObject_CallMethod(o, "__subclasses__", NULL); item l i: PyList_GetItemRef(); alloc: the type's tp_alloc(type, 0); pack: Py_BuildValue("NNNK", ...); typeSpec: PyType_FromModuleAndSpec(module, &_abc_data_type_spec, NULL); int: PyLong_FromUnsignedLongLong(); moduleDef: PyModuleDef_Init(&_abcmodule) -/
inductive Ptr (O : Type) | getAttr (o : O) (n : String) | items (o : O) | fast (o : O) | newSet (o : Option O) | newFrozen (o : Option O) | ref (o : O) (cb : Option O) | callback (wr : O) | iter (o : O) | next (o : O)
  | call (o : O) (n : String) (a : O) | subclasses (o : O) | item (l : O) (i : Nat) | alloc (type : O) | pack (a b c : Option O) (n : Nat) | typeSpec (module : O) | int (n : Nat) | moduleDef
  deriving DecidableEq, Repr
/-- Calls that give a number. contains, add, discard, clear: PySet_Contains() and so on; isAbstract: _PyObject_IsAbstract(); isSubclass a b: PyObject_IsSubclass(); isTrue: PyObject_IsTrue(); setAttr o n v: PyObject_SetAttr(); asLong: PyLong_AsLong() -/
inductive Num (O : Type) | contains (s x : O) | add (s x : O) | discard (s x : O) | clear (s : O) | isAbstract (o : O) | isSubclass (a b : O) | isTrue (o : O) | setAttr (o : O) (n : String) (v : O) | asLong (o : O)
  deriving DecidableEq, Repr
/-- -1, 0 or 1, with an object for 1. attr o n: PyObject_GetOptionalAttr(o, n), where n can be any object; pop o: PyDict_Pop(_PyType_GetDict(o), "__abc_tpflags__"); deref w: PyWeakref_GetRef(w) -/
inductive Get (O : Type) | attr (o : O) (n : O ⊕ String) | pop (o : O) | deref (w : O)
  deriving DecidableEq, Repr
inductive Got (O : Type) | bad | missing | found (o : O)
  deriving DecidableEq, Repr
/-- What cannot fail: _PyType_SetFlags(o, 0, on) and _PyType_SetFlagsRecursive(o, mask, on) -/
inductive Eff (O : Type) | flags (o : O) (on : Nat) | flagsBelow (o : O) (mask on : Nat)
  deriving DecidableEq, Repr

/-- COLLECTION_FLAGS: Py_TPFLAGS_SEQUENCE (bit 5) and Py_TPFLAGS_MAPPING (bit 6) -/
def collectionFlags : Nat := 2 ^ 5 ||| 2 ^ 6

structure World (O S : Type) where
  ptrs : Ptr O → St O S → Option O × St O S
  nums : Num O → St O S → Int × St O S
  looks : Get O → St O S → Got O × St O S
  eff : Eff O → St O S → St O S
  /-- _PyModule_GetState(module) -/
  moduleState : O → O
  /-- PyType_Check(), PyTuple_Check(), PyList_Check(), PyLong_CheckExact() -/
  isType : O → Bool
  isTuple : O → Bool
  isList : O → Bool
  isExactInt : O → Bool
  /-- Py_TYPE(o) -/
  typeOf : O → S → O
  /-- the length of a set, a list or a tuple, and an item of a list or a tuple, as they are now -/
  size : O → S → Nat
  at_ : O → Nat → S → O
  /-- the items of a frozenset that nobody else has, in the order of _PySet_NextEntry() -/
  entries : O → List O
  /-- _PyWeakref_GET_REF(w) -/
  alive : O → S → Option O
  /-- PyType_IsSubtype(a, b) -/
  isSubtype : O → O → S → Bool
  /-- PyType_GetFlags(o) & (Py_TPFLAGS_SEQUENCE | Py_TPFLAGS_MAPPING) -/
  collection : O → S → Nat
  /-- the exception is a TypeError -/
  isTypeError : O → Bool
  pyTrue : O
  pyFalse : O
  pyNone : O
  notImplemented : O

def World.ptr {O S : Type} (W : World O S) (p : Ptr O) (s : St O S) : Option O × St O S := W.ptrs p s
def World.num {O S : Type} (W : World O S) (n : Num O) (s : St O S) : Int × St O S := W.nums n s
def World.look {O S : Type} (W : World O S) (g : Get O) (s : St O S) : Got O × St O S := W.looks g s

variable {O S : Type} [DecidableEq O]

def St.fail (s : St O S) (c : Cls) (t : String) : St O S := { s with exc := some (.new c t) }
def St.dataOf (s : St O S) (i : O) : Data O := (s.data.lookup i).getD ⟨none, none, none, 0⟩
def St.setData (s : St O S) (i : O) (d : Data O) : St O S := { s with data := s.data.map fun p => if p.1 = i then (i, d) else p }

/-- _abc.c:28-33, 36-43, 46-53: an increment of a uint64_t -/
def moduleState_ (W : World O S) (module : O) : O := W.moduleState module
def counter_ (s : St O S) : Nat := s.counter
def increment_ (s : St O S) : St O S := { s with counter := (s.counter + 1) % 2 ^ 64 }
/-- _abc.c:73-80, 83-90 -/
def version_ (i : O) (s : St O S) : Nat := (s.dataOf i).version
def setVersion_ (i : O) (v : Nat) (s : St O S) : St O S := s.setData i { s.dataOf i with version := v }

/-- _abc.c:124-143; here _PyType_GetModuleState(type) is the state of this module or NULL -/
def new_ (W : World O S) (hasState : O → Bool) (type : O) (s : St O S) : Option O × St O S :=
  match W.ptr (.alloc type) s with
  | (none, s) => (none, s)
  | (some self, s) =>
    if !hasState type then (none, s)
    else (some self, { s with data := (self, ⟨none, none, none, counter_ s⟩) :: s.data.filter (·.1 ≠ self) })

/-- _abc.c:165-178 -/
def impl_ (W : World O S) (self : O) (s : St O S) : Option O × St O S :=
  match W.ptr (.getAttr self "_abc_impl") s with
  | (none, s) => (none, s)
  | (some impl, s) =>
    if some (W.typeOf impl s.rest) ≠ s.dataType then (none, s.fail .typeError "_abc_impl is set to a wrong type")
    else (some impl, s)

/-- PyErr_ExceptionMatches(PyExc_TypeError) -/
def typeErr (W : World O S) (s : St O S) : Bool :=
  match s.exc with
  | some (.obj e) => W.isTypeError e
  | some (.new c _) => c = .typeError
  | none => false

/-- _abc.c:181-201 -/
def inSet_ (W : World O S) (impl : O) (f : Field) (obj : O) (s : St O S) : Int × St O S :=
  match (s.dataOf impl).get f with
  | none => (0, s)
  | some set =>
    if W.size set s.rest = 0 then (0, s)
    else match W.ptr (.ref obj none) s with
      | (none, s) => if typeErr W s then (0, { s with exc := none }) else (-1, s)
      | (some r, s) => W.num (.contains set r) s

/-- _abc.c:204-216 -/
def destroy_ (W : World O S) (setref objref : O) (s : St O S) : Option O × St O S :=
  match W.alive setref s.rest with
  | none => (some W.pyNone, s)
  | some set =>
    match W.num (.discard set objref) s with
    | (r, s) =>
    if r < 0 then (none, s) else (some W.pyNone, s)

/-- _abc.c:223-257, from the set on -/
def addTo (W : World O S) (set obj : O) (s : St O S) : Int × St O S :=
  match W.ptr (.ref set none) s with
  | (none, s) => (-1, s)
  | (some wr, s) => match W.ptr (.callback wr) s with
    | (none, s) => (-1, s)
    | (some cb, s) => match W.ptr (.ref obj (some cb)) s with
      | (none, s) => (-1, s)
      | (some r, s) => W.num (.add set r) s
/-- _abc.c:223-257 -/
def add_ (W : World O S) (impl : O) (f : Field) (obj : O) (s : St O S) : Int × St O S :=
  match (s.dataOf impl).get f with
  | some set => addTo W set obj s
  | none => match W.ptr (.newSet none) s with
    | (set, s) =>
      -- `set = *pset = PySet_New(NULL)`: *pset is written before the check, with NULL too
      let s := s.setData impl ((s.dataOf impl).put f set)
      match set with
      | none => (-1, s)
      | some set => addTo W set obj s

/-- A set that is not NULL is cleared; true when this failed -/
def clearOr (W : World O S) (set : Option O) (s : St O S) : Bool × St O S :=
  match set with
  | none => (false, s)
  | some x => match W.num (.clear x) s with | (r, s) => (decide (r < 0), s)

/-- _abc.c:271-288 -/
def resetRegistry_ (W : World O S) (self : O) (s : St O S) : Option O × St O S :=
  match impl_ W self s with
  | (none, s) => (none, s)
  | (some impl, s) => match clearOr W (s.dataOf impl).registry s with
    | (true, s) => (none, s)
    | (false, s) => (some W.pyNone, s)
/-- _abc.c:302-325: both pointers are read first -/
def resetCaches_ (W : World O S) (self : O) (s : St O S) : Option O × St O S :=
  match impl_ W self s with
  | (none, s) => (none, s)
  | (some impl, s) =>
    let cache := (s.dataOf impl).cache
    let negative := (s.dataOf impl).negative
    match clearOr W cache s with
    | (true, s) => (none, s)
    | (false, s) => match clearOr W negative s with
      | (true, s) => (none, s)
      | (false, s) => (some W.pyNone, s)
/-- _abc.c:341-358. The arguments of a call have no order in C; gcc for x86-64 works from the last to the first, and the order here is a parameter: `back` is this. -/
def dump_ (W : World O S) (back : Bool) (self : O) (s : St O S) : Option O × St O S :=
  match impl_ W self s with
  | (none, s) => (none, s)
  | (some impl, s) =>
    let new (f : Field) (s : St O S) := W.ptr (.newSet ((s.dataOf impl).get f)) s
    if back then
      let v := version_ impl s
      let (n, s) := new .negative s
      let (c, s) := new .cache s
      let (r, s) := new .registry s
      W.ptr (.pack r c n v) s
    else
      let (r, s) := new .registry s
      let (c, s) := new .cache s
      let (n, s) := new .negative s
      W.ptr (.pack r c n (version_ impl s)) s

/-- is_abstract < 0 || (is_abstract && PySet_Add(abstracts, key) < 0) -/
def note (W : World O S) (abstracts key value : O) (s : St O S) : Bool × St O S :=
  match W.num (.isAbstract value) s with
  | (a, s) =>
  if a < 0 then (true, s)
  else if a ≠ 0 then match W.num (.add abstracts key) s with | (r, s) => (decide (r < 0), s)
  else (false, s)

/-- _abc.c:385-414: the loop over the items; true for the jump to error. The length is read each time; `fuel` is above it. -/
def direct (W : World O S) (abstracts items : O) : Nat → Nat → St O S → Option (Bool × St O S)
  | 0, _, _ => none
  | fuel + 1, pos, s =>
    if pos < W.size items s.rest then
      match W.ptr (.fast (W.at_ items pos s.rest)) s with
      | (none, s) => some (true, s)
      | (some it, s) =>
        if W.size it s.rest ≠ 2 then some (true, s.fail .typeError "items() returned item which size is not 2")
        else match note W abstracts (W.at_ it 0 s.rest) (W.at_ it 1 s.rest) s with
          | (true, s) => some (true, s)
          | (false, s) => direct W abstracts items fuel (pos + 1) s
    else some (false, s)

/-- _abc.c:442-468: the names of one base -/
def names (W : World O S) (self abstracts it : O) : Nat → St O S → Option (Bool × St O S)
  | 0, _ => none
  | fuel + 1, s =>
    match W.ptr (.next it) s with
    | (none, s) => some (s.exc.isSome, s)
    | (some key, s) => match W.look (.attr self (.inl key)) s with
      | (.bad, s) => some (true, s)
      | (.missing, s) => names W self abstracts it fuel s
      | (.found value, s) => match note W abstracts key value s with
        | (true, s) => some (true, s)
        | (false, s) => names W self abstracts it fuel s

/-- _abc.c:426-469: the loop over the bases, which are a tuple -/
def inherited (W : World O S) (self abstracts : O) (fuel : Nat) : List O → St O S → Option (Bool × St O S)
  | [], s => some (false, s)
  | item :: l, s =>
    match W.look (.attr item (.inr "__abstractmethods__")) s with
    | (.bad, s) => some (true, s)
    | (.missing, s) => inherited W self abstracts fuel l s
    | (.found b, s) => match W.ptr (.iter b) s with
      | (none, s) => some (true, s)
      | (some it, s) => match names W self abstracts it fuel s with
        | none => none
        | some (true, s) => some (true, s)
        | some (false, s) => inherited W self abstracts fuel l s

def tuple (W : World O S) (o : O) (s : S) : List O := (List.range (W.size o s)).map fun i => W.at_ o i s

/-- _abc.c:362-482. `fuel` is for the two loops whose end depends on other code: `none` is no end within it. -/
def abstracts_ (W : World O S) (fuel : Nat) (self : O) (s : St O S) : Option (Int × St O S) :=
  match W.ptr (.newFrozen none) s with
  | (none, s) => some (-1, s)
  | (some abstracts, s) => match W.ptr (.getAttr self "__dict__") s with
    | (none, s) => some (-1, s)
    | (some ns, s) => match W.ptr (.items ns) s with
      | (none, s) => some (-1, s)
      | (some items, s) => match direct W abstracts items fuel 0 s with
        | none => none
        | some (true, s) => some (-1, s)
        | some (false, s) => match W.ptr (.getAttr self "__bases__") s with
          | (none, s) => some (-1, s)
          | (some bases, s) =>
            if !W.isTuple bases then some (-1, s.fail .typeError "__bases__ is not tuple")
            else match inherited W self abstracts fuel (tuple W bases s.rest) s with
              | none => none
              | some (true, s) => some (-1, s)
              | some (false, s) =>
                match W.num (.setAttr self "__abstractmethods__" abstracts) s with
                | (r, s) =>
                some (if r < 0 then -1 else 0, s)

/-- Py_TPFLAGS_SEQUENCE and Py_TPFLAGS_MAPPING -/
def SEQUENCE : Nat := 32
def MAPPING : Nat := 64
/-- v & 2 ** k for a C long -/
def bit (v : Int) (k : Nat) : Nat := if v / (2 ^ k : Nat) % 2 = 1 then 2 ^ k else 0
/-- val & COLLECTION_FLAGS -/
def collect (v : Int) : Nat := bit v 5 + bit v 6

/-- _abc.c:520-542 -/
def tpflags (W : World O S) (self : O) (s : St O S) : Option O × St O S :=
  if W.isType self then
    match W.look (.pop self) s with
    | (.bad, s) => (none, s)
    | (.missing, s) => (some W.pyNone, s)
    | (.found flags, s) =>
      if !W.isExactInt flags then (some W.pyNone, s)
      else
        match W.num (.asLong flags) s with
        | (val, s) =>
        if val = -1 ∧ s.exc.isSome then (none, s)
        else if collect val = SEQUENCE + MAPPING then (none, s.fail .typeError "__abc_tpflags__ cannot be both Py_TPFLAGS_SEQUENCE and Py_TPFLAGS_MAPPING")
        else (some W.pyNone, W.eff (.flags self (collect val)) s)
  else (some W.pyNone, s)

/-- _abc.c:497-544 -/
def init_ (W : World O S) (fuel : Nat) (hasState : O → Bool) (self : O) (s : St O S) : Option (Option O × St O S) :=
  match abstracts_ W fuel self s with
  | none => none
  | some (r, s) =>
    if r < 0 then some (none, s)
    else match s.dataType with
      | none => none
      | some t => match new_ W hasState t s with
        | (none, s) => some (none, s)
        | (some data, s) =>
          match W.num (.setAttr self "_abc_impl" data) s with
          | (r, s) =>
          if r < 0 then some (none, s) else some (tpflags W self s)

/-- _abc.c:558-607 -/
def register_ (W : World O S) (self subclass : O) (s : St O S) : Option O × St O S :=
  if !W.isType subclass then (none, s.fail .typeError "Can only register classes")
  else
    match W.num (.isSubclass subclass self) s with
    | (result, s) =>
    if result > 0 then (some subclass, s)
    else if result < 0 then (none, s)
    else
      match W.num (.isSubclass self subclass) s with
      | (result, s) =>
      if result > 0 then (none, s.fail .runtimeError "Refusing to create an inheritance cycle")
      else if result < 0 then (none, s)
      else match impl_ W self s with
        | (none, s) => (none, s)
        | (some impl, s) =>
          let (r, s) := add_ W impl .registry subclass s
          if r < 0 then (none, s)
          else
            let s := increment_ s
            let s := if W.isType self then
              (if W.collection self s.rest ≠ 0 then W.eff (.flagsBelow subclass collectionFlags (W.collection self s.rest)) s else s) else s
            (some subclass, s)

/-- _abc.c:622-696 -/
def instancecheck_ (W : World O S) (self instance_ : O) (s : St O S) : Option O × St O S :=
  match impl_ W self s with
  | (none, s) => (none, s)
  | (some impl, s) =>
    let go (subclass : O) (s : St O S) : Option O × St O S :=
      let (incache, s) := inSet_ W impl .cache subclass s
      if incache < 0 then (none, s)
      else if incache > 0 then (some W.pyTrue, s)
      else
        let subtype := W.typeOf instance_ s.rest
        if subtype = subclass then
          let check (s : St O S) := W.ptr (.call self "__subclasscheck__" subclass) s
          if version_ impl s = counter_ s then
            let (incache, s) := inSet_ W impl .negative subclass s
            if incache < 0 then (none, s)
            else if incache > 0 then (some W.pyFalse, s)
            else check s
          else check s
        else match W.ptr (.call self "__subclasscheck__" subclass) s with
          | (none, s) => (none, s)
          | (some result, s) =>
            match W.num (.isTrue result) s with
            | (t, s) =>
            if t = -1 then (none, s)
            else if t = 0 then W.ptr (.call self "__subclasscheck__" subtype) s
            else (some result, s)
    match W.look (.attr instance_ (.inr "__class__")) s with
    | (.bad, s) => (none, s)
    | (.missing, s) => go (W.typeOf instance_ s.rest) s
    | (.found subclass, s) => go subclass s

/-- _abc.c:889-915: the loop over the copy of the registry -/
def registered (W : World O S) (impl subclass : O) : List O → St O S → (Int × Option O) × St O S
  | [], s => ((0, none), s)
  | key :: l, s =>
    match W.look (.deref key) s with
    | (.bad, s) => ((-1, none), s)
    | (.missing, s) => registered W impl subclass l s
    | (.found rkey, s) =>
      match W.num (.isSubclass subclass rkey) s with
      | (r, s) =>
      if r < 0 then ((-1, none), s)
      else if r > 0 then
        let (a, s) := add_ W impl .cache subclass s
        if a < 0 then ((-1, none), s) else ((1, some W.pyTrue), s)
      else registered W impl subclass l s
/-- _abc.c:857-919: the result, and *result, which was NULL -/
def checkRegistry_ (W : World O S) (impl subclass : O) (s : St O S) : (Int × Option O) × St O S :=
  let (ret, s) := inSet_ W impl .registry subclass s
  if ret < 0 then ((-1, none), s)
  else if ret > 0 then ((1, some W.pyTrue), s)
  else match (s.dataOf impl).registry with
    | none => ((0, none), s)
    | some shared => match W.ptr (.newFrozen (some shared)) s with
      | (none, s) => ((-1, none), s)
      | (some copy, s) => registered W impl subclass (W.entries copy) s

/-- What is added to a cache, and then the answer: NULL when this fails -/
def remember (W : World O S) (impl : O) (f : Field) (subclass answer : O) (s : St O S) : Option O × St O S :=
  let (r, s) := add_ W impl f subclass s
  if r < 0 then (none, s) else (some answer, s)

/-- _abc.c:824-847: the loop over the subclasses; the length is read each time -/
def below (W : World O S) (impl subclass subclasses : O) : Nat → Nat → St O S → Option (Option O × St O S)
  | 0, _, _ => none
  | fuel + 1, pos, s =>
    if pos < W.size subclasses s.rest then
      match W.ptr (.item subclasses pos) s with
      | (none, s) => some (none, s)
      | (some scls, s) =>
        match W.num (.isSubclass subclass scls) s with
        | (r, s) =>
        if r > 0 then some (remember W impl .cache subclass W.pyTrue s)
        else if r < 0 then some (none, s)
        else below W impl subclass subclasses fuel (pos + 1) s
    else some (remember W impl .negative subclass W.pyFalse s)

/-- _abc.c:770-853: from the hook on -/
def slow (W : World O S) (fuel : Nat) (impl self subclass : O) (s : St O S) : Option (Option O × St O S) :=
  match W.ptr (.call self "__subclasshook__" subclass) s with
  | (none, s) => some (none, s)
  | (some ok, s) =>
    if ok = W.pyTrue then some (remember W impl .cache subclass W.pyTrue s)
    else if ok = W.pyFalse then some (remember W impl .negative subclass W.pyFalse s)
    else if ok ≠ W.notImplemented then some (none, s.fail .assertionError "__subclasshook__ must return either False, True, or NotImplemented")
    else if W.isSubtype subclass self s.rest then some (remember W impl .cache subclass W.pyTrue s)
    else
      let ((r, result), s) := checkRegistry_ W impl subclass s
      if r ≠ 0 then some (result, s)
      else match W.ptr (.subclasses self) s with
        | (none, s) => some (none, s)
        | (some l, s) =>
          if !W.isList l then some (none, s.fail .typeError "__subclasses__() must return a list")
          else below W impl subclass l fuel 0 s

/-- _abc.c:717-853 -/
def subclasscheck_ (W : World O S) (fuel : Nat) (self subclass : O) (s : St O S) : Option (Option O × St O S) :=
  if !W.isType subclass then some (none, s.fail .typeError "issubclass() arg 1 must be a class")
  else match impl_ W self s with
    | (none, s) => some (none, s)
    | (some impl, s) =>
      let (incache, s) := inSet_ W impl .cache subclass s
      if incache < 0 then some (none, s)
      else if incache > 0 then some (some W.pyTrue, s)
      else
        let c := counter_ s
        if version_ impl s < c then
          match clearOr W (s.dataOf impl).negative s with
          | (true, s) => some (none, s)
          | (false, s) => slow W fuel impl self subclass (setVersion_ impl c s)
        else
          let (incache, s) := inSet_ W impl .negative subclass s
          if incache < 0 then some (none, s)
          else if incache > 0 then some (some W.pyFalse, s)
          else slow W fuel impl self subclass s

/-- _abc.c:932-937 -/
def token_ (W : World O S) (s : St O S) : Option O × St O S := W.ptr (.int (counter_ s)) s
/-- _abc.c:952-962 -/
def exec_ (W : World O S) (module : O) (s : St O S) : Int × St O S :=
  let (t, s) := W.ptr (.typeSpec module) { s with counter := 0 }
  (if t.isNone then -1 else 0, { s with dataType := t })
/-- _abc.c:1007-1010 -/
def pyInit_ (W : World O S) (s : St O S) : Option O × St O S := W.ptr .moduleDef s

end PyLean.CoreLibs.Abq
