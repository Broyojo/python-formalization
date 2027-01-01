import PyLean.CoreLibs.Flp.Model

/-! Frozen and built-in modules: the tables and the functions of _imp that read them. Python/import.c, CPython 3.15.2, as it is written. Objects, exceptions too, are of a type O; `none` is NULL. -/

namespace PyLean.CoreLibs.Imf
open PyLean.CoreLibs.Flp (T cs)

/-- struct _frozen: name, code from its first byte on, size, is_package -/
structure Entry where
  name : T
  code : Option (List Nat)
  size : Int
  isPackage : Bool
  deriving DecidableEq
/-- struct frozen_info; the zero one is what memset() leaves -/
structure Info (O : Type) where
  nameobj : Option O := none
  data : Option (List Nat) := none
  size : Int := 0
  isPackage : Bool := false
  isAlias : Bool := false
  origname : Option T := none
/-- enum frozen_status -/
inductive Status | okay | badName | notFound | disabled | excluded | invalid
  deriving DecidableEq
/-- What is there when a function is called -/
structure St (O S : Type) where
  /-- the exception that is set -/
  exc : Option O
  /-- interp->imports.override_frozen_modules -/
  override : Int
  out : S
/-- A call that gives an object: PyUnicode_FromString(), PyList_New(0), PyLong_FromLong(), PyUnicode_FromFormat(format, o), PyMarshal_ReadObjectFromString(data, size), PyMemoryView_FromMemory(data, size, flags), PyTuple_Pack(3, a, b, c) -/
inductive Call (O : Type) where
  | str (t : T) | newList | long (n : Int) | format (t : T) (o : Option O) | read (data : Option (List Nat)) (size : Int) | view (data : Option (List Nat)) (size : Int) (flags : Int) | pack (a b c : O)
/-- PyList_Append(), PySequence_Contains() -/
inductive Num (O : Type) where
  | append (l o : O) | contains (l o : O)
/-- PyErr_SetImportError(msg, name, path), PyErr_Format(PyExc_TypeError, format, o), _PyArg_BadArgument(), PyBuffer_Release() -/
inductive Eff (O : Type) where
  | importError (msg name path : Option O) | typeError (t : T) (o : Option O) | badArgument (f arg expected : T) (o : O) | release

/-- What is outside, and the tables, each to its sentinel -/
structure World (O S : Type) where
  nothing : O
  true_ : O
  false_ : O
  call : Call O → St O S → Option O × St O S
  num : Num O → St O S → Int × St O S
  eff : Eff O → St O S → St O S
  /-- _PyUnicode_AsUTF8NoNUL() -/
  utf8 : O → St O S → Option T × St O S
  /-- PyObject_GetBuffer(o, &buf, PyBUF_SIMPLE): the bytes, NULL for a number that is not 0 -/
  getBuffer : O → St O S → Option (List Nat) × St O S
  /-- PyObject_CheckBuffer(), PyCode_Check(), _PyUnicode_EqualToASCIIString() -/
  isBuffer : O → Bool
  isCode : O → Bool
  equals : O → T → Bool
  /-- interp->config.use_frozen_modules -/
  config : Int
  /-- _PyImport_FrozenBootstrap, _PyImport_FrozenStdlib, _PyImport_FrozenTest, PyImport_FrozenModules, _PyImport_FrozenAliases -/
  boot : List Entry
  stdlib : List Entry
  tests : List Entry
  custom : Option (List Entry)
  aliases : List (T × Option T)
  /-- _PyRuntime.imports.inittab: the name, and whether initfunc is not NULL -/
  inittab : List (T × Bool)

section
variable {O S : Type} (W : World O S)
/-- resolve_module_alias() (:2981-2998): `alias` is what the pointer leads to, `none` for a pointer that is NULL. -/
def resolve_ (name : T) : List (T × Option T) → Option (Option T) → Bool × Option (Option T)
  | [], alias => (false, alias)
  | (n, orig) :: l, alias => if name = n then (true, if alias.isSome = true then some orig else none) else resolve_ name l alias
/-- use_frozen() (:3000-3014) -/
def useFrozen_ (s : St O S) : Bool :=
  if s.override > 0 then true else if s.override < 0 then false else decide (W.config ≠ 0)
/-- A loop of list_frozen_module_names() (:3016-3094): false is `goto error`. With `ask` the names that the list has are left out. -/
def add_ (ask : Bool) (names : O) : List Entry → St O S → Bool × St O S
  | [], s => (true, s)
  | p :: l, s => match W.call (.str p.name) s with
    | (none, s) => (false, s)
    | (some o, s) =>
      let (found, s) := if ask = true then W.num (.contains names o) s else (0, s)
      if found < 0 then (false, s) else if found ≠ 0 then add_ ask names l s else
      let (r, s) := W.num (.append names o) s
      if r ≠ 0 then (false, s) else add_ ask names l s
def andThen_ (f : St O S → Bool × St O S) : Bool × St O S → Bool × St O S
  | (false, s) => (false, s)
  | (true, s) => f s
def names_ (s : St O S) : Option O × St O S := match W.call .newList s with
  | (none, s) => (none, s)
  | (some names, s) =>
    let enabled := useFrozen_ W s
    let when (l : List Entry) := if enabled = true then l else []
    let r := andThen_ (add_ W true names (W.custom.getD [])) (andThen_ (add_ W false names (when W.tests)) (andThen_ (add_ W false names (when W.stdlib)) (add_ W false names W.boot s)))
    (if r.1 = true then some names else none, r.2)
/-- set_frozen_error() (:3107-3139) -/
def text_ : Status → Option T
  | .badName | .notFound => some (cs "No such frozen object named %R")
  | .disabled => some (cs "Frozen modules are disabled and the frozen object named %R is not essential")
  | .excluded => some (cs "Excluded frozen object named %R")
  | .invalid => some (cs "Frozen object named %R is invalid")
  | .okay => none
def setError_ (status : Status) (modname : Option O) (s : St O S) : St O S := match text_ status with
  | none => s
  | some err => match W.call (.format err modname) s with
    | (none, s) => W.eff (.importError none modname none) { s with exc := none }
    | (some msg, s) => W.eff (.importError (some msg) modname none) s
/-- look_up_frozen() (:3141-3187) -/
def named_ (name : T) (l : List Entry) : Option Entry := l.find? fun p => decide (name = p.name)
def lookUp_ (name : T) (s : St O S) : Option Entry := match named_ name W.boot with
  | some p => some p
  | none => match named_ name (W.custom.getD []) with
    | some p => some p
    | none => if useFrozen_ W s = true then match named_ name W.stdlib with
        | some p => some p
        | none => named_ name W.tests
      else none
/-- find_frozen() (:3198-3245): `info` is what the pointer leads to, `none` for NULL. -/
def found_ (o : O) (name : T) (p : Entry) : Info O :=
  let (size, package) := if p.size < 0 then (-p.size, true) else (p.size, p.isPackage)
  let (isAlias, orig) := resolve_ name W.aliases (some (some name))
  { nameobj := some o, data := p.code, size, isPackage := package, isAlias, origname := orig.getD none }
def status_ (p : Entry) : Status := match p.code with
  | none => .excluded
  | some code => if code.head? = some 0 ∨ p.size = 0 then .invalid else .okay
def find_ [DecidableEq O] (nameobj : Option O) (info : Option (Info O)) (s : St O S) : Status × Option (Info O) × St O S :=
  let info := info.map fun _ => ({} : Info O)
  match nameobj with
  | none => (.badName, info, s)
  | some o => if o = W.nothing then (.badName, info, s) else match W.utf8 o s with
    | (none, s) => (.badName, info, { s with exc := none })
    | (some name, s) => match lookUp_ W name s with
      | none => (.notFound, info, s)
      | some p => (status_ p, info.map fun _ => found_ W o name p, s)
/-- unmarshal_frozen_code() (:3247-3266) -/
def unmarshal_ (info : Info O) (s : St O S) : Option O × St O S := match W.call (.read info.data info.size) s with
  | (none, s) => (none, setError_ W .invalid info.nameobj { s with exc := none })
  | (some co, s) => if ¬W.isCode co = true then (none, W.eff (.typeError (cs "frozen object %R is not a code object") info.nameobj) s) else (some co, s)
/-- is_builtin() (:2477-2491) -/
def isBuiltin_ (name : O) : List (T × Bool) → Int
  | [] => 0
  | (n, init) :: l => if W.equals name n = true then (if ¬init = true then -1 else 1) else isBuiltin_ name l
/-- What find_frozen() left in `info`, which is not NULL in the functions below -/
def got_ (r : Status × Option (Info O) × St O S) : Info O := r.2.1.getD {}
/-- _imp_find_frozen_impl() (:5192-5232) -/
def packed_ (info : Info O) (data : Option O) : Option O × St O S → Option O × St O S
  | (none, s) => (none, s)
  | (some origname, s) => W.call (.pack (data.getD W.nothing) (if info.isPackage = true then W.true_ else W.false_) origname) s
def origname_ (info : Info O) (data : Option O) (s : St O S) : Option O × St O S := match info.origname with
  | none => packed_ W info data (some W.nothing, s)
  | some t => if t ≠ [] then packed_ W info data (W.call (.str t) s) else packed_ W info data (some W.nothing, s)
def findFrozen_ [DecidableEq O] (name : O) (withdata : Int) (s : St O S) : Option O × St O S :=
  let r := find_ W (some name) (some {}) s
  let (status, info, s) := (r.1, got_ r, r.2.2)
  if status = .notFound ∨ status = .disabled then (some W.nothing, s) else
  if status = .badName then (some W.nothing, s) else
  if status ≠ .okay then (none, setError_ W status (some name) s) else
  if withdata ≠ 0 then match W.call (.view info.data info.size 256) s with
    | (none, s) => (none, s)
    | (some data, s) => origname_ W info (some data) s
  else origname_ W info none s
/-- _imp_get_frozen_object_impl() (:5244-5285) -/
def decoded_ [DecidableEq O] (name dataobj : O) (info : Info O) (s : St O S) : Option O × St O S :=
  let info := if info.nameobj.isNone = true then { info with nameobj := some name } else info
  if info.size = 0 then (none, setError_ W .invalid (some name) s) else
  let (codeobj, s) := unmarshal_ W info s
  (codeobj, if dataobj ≠ W.nothing then W.eff .release s else s)
def getObject_ [DecidableEq O] (name dataobj : O) (s : St O S) : Option O × St O S :=
  if W.isBuffer dataobj = true then match W.getBuffer dataobj s with
    | (none, s) => (none, s)
    | (some b, s) => decoded_ W name dataobj { data := some b, size := b.length } s
  else if dataobj ≠ W.nothing then (none, W.eff (.badArgument (cs "get_frozen_object") (cs "argument 2") (cs "bytes") dataobj) s)
  else
    let r := find_ W (some name) (some {}) s
    if r.1 ≠ .okay then (none, setError_ W r.1 (some name) r.2.2) else decoded_ W name dataobj (got_ r) r.2.2
/-- _imp_is_frozen_package_impl() (:5296-5307), _imp_is_builtin_impl() (:5318-5323), _imp_is_frozen_impl() (:5334-5344), _imp__frozen_module_names_impl() (:5352-5357) -/
def isPackage_ [DecidableEq O] (name : O) (s : St O S) : Option O × St O S :=
  let r := find_ W (some name) (some {}) s
  if r.1 ≠ .okay ∧ r.1 ≠ .excluded then (none, setError_ W r.1 (some name) r.2.2) else (some (if (got_ r).isPackage = true then W.true_ else W.false_), r.2.2)
def isBuiltinObj_ (name : O) (s : St O S) : Option O × St O S := W.call (.long (isBuiltin_ W name W.inittab)) s
def isFrozen_ [DecidableEq O] (name : O) (s : St O S) : Option O × St O S :=
  let r := find_ W (some name) (some {}) s
  if r.1 ≠ .okay then (some W.false_, r.2.2) else (some W.true_, r.2.2)
def namesObj_ (s : St O S) : Option O × St O S := names_ W s
end
end PyLean.CoreLibs.Imf
