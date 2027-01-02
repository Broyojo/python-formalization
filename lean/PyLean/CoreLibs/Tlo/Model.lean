/-!
_thread._local, which is threading.local, of Modules/_threadmodule.c of CPython 3.15.2, in a build with the GIL.

Each call out of these functions is a `Call` with its arguments, and the world says what it answers. It is given all of the state, for a call can run Python code. A pointer that can be NULL is an `Option`.
-/

namespace PyLean.CoreLibs.Tlo

/-- The calls that are made; O is an object -/
inductive Call (O : Type) where
  /-- type->tp_alloc(type, 0) -/
  | alloc (type : String)
  | newDict | newSet
  /-- PyWeakref_NewRef(o, callback) -/
  | weakref (o callback : Option O)
  /-- _PyTuple_FromPairSteal(a, b) -/
  | pair (a : O) (b : Option O)
  /-- PyCFunction_New() of clear_locals() with this self -/
  | clearLocals (self : O)
  | setItem (dict key : Option O) (value : O)
  | delItem (dict key : Option O)
  /-- PyDict_GetItemRef(): -1, 0 or 1, and the object -/
  | find (dict key : Option O)
  /-- PyDict_Pop(dict, key, NULL) -/
  | pop (dict : O) (key : O)
  | add (set : Option O) (x : O)
  | discard (set : Option O) (x : O)
  | isTrue (o : O)
  /-- PyObject_RichCompareBool(name, "__dict__", Py_EQ) -/
  | isDict (name : O)
  /-- Py_TYPE(self)->tp_init(self, args, kw) -/
  | init (self : O) (args kw : Option O)
  /-- _PyObject_GenericGetAttrWithDict(o, name, dict, 0) -/
  | get (o name dict : O)
  /-- _PyObject_GenericSetAttrWithDict(o, name, v, dict) -/
  | set (o name : O) (v : Option O) (dict : O)
  /-- PyErr_Format(PyExc_<cls>, format, Py_TYPE(self)->tp_name, name) -/
  | error (cls format : String) (self name : O)
  /-- PyErr_SetString(PyExc_<cls>, text) -/
  | raise (cls text : String)
  /-- PyErr_FormatUnraisable(format, self), which clears the exception -/
  | unraisable (format : String) (self : O)
  /-- _PyWeakref_GET_REF(), which is not a call when there is no object -/
  | deref (ref : O)
  | clearWeakrefs (o : O)
  | untrack (o : O)
  | decref (o : O)
  | free (o : O)
  | decrefType (o : O)
  deriving DecidableEq

/-- threading_local_key and threading_local_sentinel of the thread, the fields of the object, and the rest -/
structure Mem (O S : Type) where
  key : Option O
  sentinel : Option O
  weakrefs : Bool
  args : Option O
  kw : Option O
  dicts : Option O
  dogs : Option O
  rest : S
  deriving DecidableEq

structure World (O E S : Type) where
  /-- A call that gives an int -/
  int : Call O → Mem O S → Int × Mem O S
  /-- A call that gives an object or NULL -/
  obj : Call O → Mem O S → Option O × Mem O S
  /-- PyDict_GetItemRef() -/
  find : Call O → Mem O S → (Int × Option O) × Mem O S
  /-- A call that gives nothing -/
  act : Call O → Mem O S → Mem O S
  /-- PyErr_GetRaisedException() and PyErr_SetRaisedException() -/
  getExc : Mem O S → E × Mem O S
  setExc : E → Mem O S → Mem O S
  /-- The type has a tp_init of its own. -/
  hasInit : Bool
  /-- The type is _thread._local itself. -/
  exact : Bool

variable {O E S : Type} (W : World O E S)

/-- _threadmodule.c:1419-1426; `weakrefs` is the field of the dummy -/
def dummyDealloc (self : O) (m : Mem O S) : Mem O S :=
  let m := if m.weakrefs then W.act (.clearWeakrefs self) m else m
  let m := W.act (.free self) m
  W.act (.decrefType self) m

/-- _threadmodule.c:1469-1500 -/
def sentinelWr (self : O) (m : Mem O S) : Option O × Mem O S :=
  match W.obj (.weakref (some self) none) m with
  | (none, m) => (none, m)
  | (some selfWr, m) =>
    match W.obj (.pair selfWr m.key) m with
    | (none, m) => (none, m)
    | (some args, m) =>
      match W.obj (.clearLocals args) m with
      | (none, m) => (none, m)
      | (some cb, m) => W.obj (.weakref m.sentinel (some cb)) m

/-- _threadmodule.c:1607-1628 -/
def localdummies (m : Mem O S) : Int × Mem O S :=
  if m.key.isSome then (0, m)
  else
    let (key, m) := W.obj (.alloc "_thread._localdummy") m
    let m := { m with key := key }
    if key.isNone then (-1, m)
    else
      let (sentinel, m) := W.obj (.alloc "_thread._localdummy") m
      let m := { m with sentinel := sentinel }
      if sentinel.isNone then (-1, { m with key := none }) else (0, m)

/-- _threadmodule.c:1656-1665 and 1670-1679 -/
def undo (self : O) (m : Mem O S) : Mem O S :=
  let (exc, m) := W.getExc m
  let (r, m) := W.int (.delItem m.dicts m.key) m
  let m := if r < 0 then W.act (.unraisable "Exception ignored while deleting thread local of %R" self) m else m
  W.setExc exc m
/-- _threadmodule.c:1634-1690: *localsdict and *sentinel_wr, `none` for -1 -/
def localsdict (self : O) (m : Mem O S) : Option (O × O) × Mem O S :=
  let (r, m) := localdummies W m
  if r < 0 then (none, m)
  else match W.obj .newDict m with
    | (none, m) => (none, m)
    | (some ldict, m) =>
      let (r, m) := W.int (.setItem m.dicts m.key ldict) m
      if r < 0 then (none, m)
      else match sentinelWr W self m with
        | (none, m) => (none, undo W self m)
        | (some wr, m) =>
          let (r, m) := W.int (.add m.dogs wr) m
          if r < 0 then (none, undo W self m) else (some (ldict, wr), m)

/-- PyObject_IsTrue() of an argument that is not NULL, and else rc -/
def truth (o : Option O) (rc : Int) (m : Mem O S) : Int × Mem O S := match o with | some o => W.int (.isTrue o) m | none => (rc, m)
/-- _threadmodule.c:1505-1518 -/
def arguments (args kw : Option O) (m : Mem O S) : Int × Mem O S :=
  if !W.hasInit then
    let (rc, m) := truth W args 0 m
    if rc = 0 then truth W kw rc m else (rc, m)
  else (0, m)
/-- _threadmodule.c:1503-1564: `type` is its name -/
def localNew (type : String) (args kw : Option O) (m : Mem O S) : Option O × Mem O S :=
  let (rc, m) := arguments W args kw m
  if rc ≠ 0 then (none, if rc > 0 then W.act (.raise "TypeError" "Initialization arguments are not supported") m else m)
  else match W.obj .newDict m with
    | (none, m) => (none, m)
    | (some dicts, m) =>
      match W.obj .newSet m with
      | (none, m) => (none, m)
      | (some dogs, m) =>
        match W.obj (.alloc type) m with
        | (none, m) => (none, m)
        | (some self, m) =>
          let m := { m with dicts := some dicts, dogs := some dogs, args := args, kw := kw, weakrefs := false }
          match localsdict W self m with
          | (none, m) => (none, W.act (.decref self) m)
          | (some _, m) => (some self, m)

/-- Py_CLEAR() of a field -/
def drop (x : Option O) (m : Mem O S) : Mem O S := match x with | some x => W.act (.decref x) m | none => m
/-- _threadmodule.c:1579-1587 -/
def localClear (m : Mem O S) : Int × Mem O S :=
  let m := drop W m.args { m with args := none }
  let m := drop W m.kw { m with kw := none }
  let m := drop W m.dicts { m with dicts := none }
  let m := drop W m.dogs { m with dogs := none }
  (0, m)
/-- _threadmodule.c:1590-1603 -/
def localDealloc (self : O) (m : Mem O S) : Mem O S :=
  let m := if m.weakrefs then W.act (.clearWeakrefs self) m else m
  let m := W.act (.untrack self) m
  let (_, m) := localClear W m
  let m := W.act (.free self) m
  W.act (.decrefType self) m

/-- _threadmodule.c:1725-1741 -/
def uninit (self wr : O) (m : Mem O S) : Mem O S :=
  let (exc, m) := W.getExc m
  let (r, m) := W.int (.delItem m.dicts m.key) m
  let m := if r < 0 then W.act (.unraisable "Exception ignored while deleting thread local of %R" self) m else m
  let (r, m) := W.int (.discard m.dogs wr) m
  let m := if r < 0 then W.act (.unraisable "Exception ignored while discarding thread watchdog of %R" self) m else m
  W.setExc exc m
/-- _threadmodule.c:1696-1745 -/
def ldict (self : O) (m : Mem O S) : Option O × Mem O S :=
  let (r, m) := localdummies W m
  if r < 0 then (none, m)
  else
    let ((r, found), m) := W.find (.find m.dicts m.key) m
    if r < 0 then (none, m)
    else match found with
      | some d => (some d, m)
      | none =>
        match localsdict W self m with
        | (none, m) => (none, m)
        | (some (d, wr), m) =>
          if W.hasInit then
            let (r, m) := W.int (.init self m.args m.kw) m
            if r < 0 then (none, uninit W self wr m) else (some d, m)
          else (some d, m)

/-- _threadmodule.c:1748-1778 -/
def setattro (self name : O) (v : Option O) (m : Mem O S) : Int × Mem O S :=
  match ldict W self m with
  | (none, m) => (-1, m)
  | (some d, m) =>
    let (r, m) := W.int (.isDict name) m
    if r = -1 then (-1, m)
    else if r = 1 then (-1, W.act (.error "AttributeError" "'%.100s' object attribute %R is read-only" self name) m)
    else W.int (.set self name v d) m
/-- _threadmodule.c:1808-1847 -/
def getattro (self name : O) (m : Mem O S) : Option O × Mem O S :=
  match ldict W self m with
  | (none, m) => (none, m)
  | (some d, m) =>
    let (r, m) := W.int (.isDict name) m
    if r = 1 then (some d, m)
    else if r = -1 then (none, m)
    else if !W.exact then W.obj (.get self name d) m
    else
      let ((r, value), m) := W.find (.find (some d) (some name)) m
      if r ≠ 0 then (value, m) else W.obj (.get self name d) m

/-- _threadmodule.c:1852-1878, for the pair (localweakref, key); the result is None -/
def clearLocals (localweakref key dummyweakref : O) (m : Mem O S) : Mem O S :=
  match W.obj (.deref localweakref) m with
  | (none, m) => m
  | (some self, m) =>
    let m := match m.dicts with
      | some d =>
        let (r, m) := W.int (.pop d key) m
        if r < 0 then W.act (.unraisable "Exception ignored while clearing thread local %R" self) m else m
      | none => m
    let m := match m.dogs with
      | some s =>
        let (r, m) := W.int (.discard (some s) dummyweakref) m
        if r < 0 then W.act (.unraisable "Exception ignored while clearing thread local %R" self) m else m
      | none => m
    W.act (.decref self) m

end PyLean.CoreLibs.Tlo
