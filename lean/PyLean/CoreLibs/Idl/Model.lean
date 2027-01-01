import PyLean.CoreLibs.Irx.Model

/-! What is known of an extension module before it is loaded, its hooks, and the run of its init function. Python/importdl.c and Python/dynload_shlib.c:62-122, CPython 3.15.2, as they are written, when NDEBUG is set, for a system with dlopen(). Objects, definitions and exceptions too, are of a type O; functions in C, files, handles and contexts are addresses; `none` is NULL. A text in C is a list with one character, below 256, for each byte. -/

namespace PyLean.CoreLibs.Idl
open PyLean.CoreLibs.Flp (T cs)
open PyLean.CoreLibs.Irx (Info Cls)

structure St (O S : Type) where
  /-- the exception that is set -/
  exc : Option O
  out : S
/-- struct _Py_ext_module_loader_info while it is filled; hook_prefixes is NULL, or the one for ASCII (false) or for other names (true) -/
structure Part (O : Type) where
  filename : Option O := none
  filenameEncoded : Option O := none
  name : Option O := none
  nameEncoded : Option O := none
  path : Option O := none
  origin : Nat
  nonascii : Option Bool := none
  newcontext : Option Nat := none
  deriving DecidableEq, Repr
/-- struct _Py_ext_module_loader_result: def, module, kind (0 unknown, 1 single-phase, 2 multi-phase, 3 invalid), and what err points to, a kind and an exception -/
structure Res (O : Type) where
  definition : Option O := none
  module : Option O := none
  kind : Nat := 0
  err : Option (Nat × Option O) := none
  deriving DecidableEq, Repr

/-- A call that gives an object or NULL: PyUnicode_Substring(o, a, b); PyUnicode_AsEncodedString(o, codec, NULL); o.replace(bytes of a, bytes of b); PyUnicode_EncodeFSDefault(o); PyObject_GetAttrString(o, t); _PyModule_GetDefOrNull(o); PyUnicode_FromFormat(f, ...) with texts; PyUnicode_DecodeLocale(t, errors); PyUnicode_FromString(t); PyUnicode_DecodeFSDefault(t) -/
inductive Call (O : Type) where
  | substring (o : O) (a b : Int) | encode (o : O) (codec : T) | replace (o : O) (a b : Char) | encodeFs (o : O) | attr (o : O) (t : T) | defOf (o : O) | text (f : T) (args : List T) | decodeLocale (t errors : T) | str (t : T) | decodeFs (t : T)
/-- A call that gives a number: PyUnicode_GetLength(o); PyUnicode_FindChar(o, ch, a, b, direction); _Py_fstat(fileno(f), &status) -/
inductive Num (O : Type) where
  | length (o : O) | findChar (o : O) (ch : Char) (a b direction : Int) | fstat (f : Nat)
/-- PyErr_SetString(PyExc_TypeError, t); PyErr_Format(PyExc_SystemError, f, name); _PyErr_FormatFromCause(PyExc_SystemError, f, name); PyErr_SetImportError(msg, name, path), a path of NULL too; the end of a reference -/
inductive Eff (O : Type) where
  | typeError (t : T) | format (f name : T) | fromCause (f name : T) | importError (msg name : O) (path : Option O) | drop (o : O)

/-- What is outside. Each call gets the state that the one before it left, and leaves one. -/
structure World (O S : Type) where
  call : Call O → St O S → Option O × St O S
  num : Num O → St O S → Int × St O S
  eff : Eff O → St O S → St O S
  /-- PyUnicode_AsUTF8(o): an address -/
  utf8 : O → St O S → Option Nat × St O S
  /-- _PyImport_SwapPackageContext(c): the old context -/
  swap : Option Nat → St O S → Option Nat × St O S
  /-- p0(): the init function at an address -/
  init : Nat → St O S → Option O × St O S
  /-- _PyImport_GetDLOpenFlags() of the current interpreter; dlopen(path, flags); dlerror(); dlsym(handle, name) -/
  flags : S → Int
  dlopen : T → Int → St O S → Option Nat × St O S
  dlerror : St O S → Option T × St O S
  dlsym : Nat → T → St O S → Option Nat × St O S
  /-- PyUnicode_Check(o); the exception is a UnicodeEncodeError; the type of o is NULL; PyObject_TypeCheck(o, &PyModuleDef_Type); PyModule_Check(o) -/
  isStr : O → Bool
  isEncodeError : O → Bool
  typeNull : O → S → Bool
  isDef : O → S → Bool
  isModule : O → S → Bool
  /-- PyBytes_AS_STRING(o): its bytes before the first NUL -/
  bytes : O → T

section
variable {O S : Type} (W : World O S)
/-- get_encoded_name() (importdl.c:28-82): the result, and what it writes to *hook_prefixes, if it does -/
def encoded_ (name : O) (s : St O S) : (Option O × Option Bool) × St O S :=
  let rep (e : O) (b : Bool) (s : St O S) : (Option O × Option Bool) × St O S := let r := W.call (.replace e '-' '_') s; ((r.1, some b), r.2)
  let n := W.num (.length name) s
  if n.1 < 0 then ((none, none), n.2) else
  let d := W.num (.findChar name '.' 0 n.1 (-1)) n.2
  if d.1 < -1 then ((none, none), d.2) else
  match (if 0 ≤ d.1 then W.call (.substring name (d.1 + 1) n.1) d.2 else (some name, d.2)) with
  | (none, s) => ((none, none), s)
  | (some name, s) => match W.call (.encode name (cs "ascii")) s with
    | (some e, s) => rep e false s
    | (none, s) => if s.exc.any W.isEncodeError then (match W.call (.encode name (cs "punycode")) { s with exc := none } with
        | (none, s) => ((none, none), s)
        | (some e, s) => rep e true s) else ((none, none), s)
/-- Py_CLEAR() of a field: the reference goes after the field is NULL -/
def dropped (o : Option O) (s : St O S) : St O S := match o with | none => s | some o => W.eff (.drop o) s
/-- _Py_ext_module_loader_info_clear() (:84-93) -/
def clear_ (i : Part O) (s : St O S) : Part O × St O S :=
  ({ i with filename := none, filenameEncoded := none, name := none, nameEncoded := none }, dropped W i.nameEncoded (dropped W i.name (dropped W i.filenameEncoded (dropped W i.filename s))))
/-- _Py_ext_module_loader_info_init() (:95-151): the result, and what it writes to *p_info, if it does -/
def info_ (name : O) (filename : Option O) (origin : Nat) (s : St O S) : (Int × Option (Info O)) × St O S :=
  let fails (i : Part O) (s : St O S) : (Int × Option (Info O)) × St O S := ((-1, none), (clear_ W i s).2)
  if W.isStr name = false then fails { origin } (W.eff (.typeError (cs "module name must be a string")) s) else
  match encoded_ W name s with
  | ((none, p), s) => fails { origin, name := some name, nonascii := p } s
  | ((some e, p), s) => match W.utf8 name s with
    | (none, s) => fails { origin, name := some name, nameEncoded := some e, nonascii := p } s
    | (some c, s) => match filename with
      | none => ((0, some ⟨none, none, name, e, name, origin, p = some true, some c⟩), s)
      | some f => if W.isStr f = false then fails { origin, name := some name, nameEncoded := some e, nonascii := p, newcontext := some c } (W.eff (.typeError (cs "module filename must be a string")) s) else
        match W.call (.encodeFs f) s with
        | (none, s) => fails { origin, name := some name, nameEncoded := some e, nonascii := p, newcontext := some c, filename := some f } s
        | (some x, s) => ((0, some ⟨some f, some x, name, e, f, origin, p = some true, some c⟩), s)
/-- _Py_ext_module_loader_info_init_for_builtin() (:153-176) -/
def builtin_ (name : O) (s : St O S) : (Int × Option (Info O)) × St O S := match W.call (.encode name (cs "ascii")) s with
  | (none, s) => ((-1, none), s)
  | (some e, s) => ((0, some ⟨none, none, name, e, name, 2, false, none⟩), s)
/-- _Py_ext_module_loader_info_init_for_core() (:178-188) -/
def core_ (name : O) (s : St O S) : (Int × Option (Info O)) × St O S :=
  let r := builtin_ W name s
  if r.1.1 < 0 then ((-1, r.1.2), r.2) else ((0, r.1.2.map fun i => { i with origin := 1 }), r.2)
/-- _Py_ext_module_loader_info_init_from_spec() (:191-211) -/
def spec_ (spec : O) (s : St O S) : (Int × Option (Info O)) × St O S := match W.call (.attr spec (cs "name")) s with
  | (none, s) => ((-1, none), s)
  | (some name, s) => match W.call (.attr spec (cs "origin")) s with
    | (none, s) => ((-1, none), s)
    | (some file, s) => info_ W name (some file) 3 s
/-- _Py_ext_module_loader_result_clear() (:219-226) -/
def resClear_ (_r : Res O) : Res O := {}
/-- _Py_ext_module_loader_result_set_error() (:228-277) -/
def setError_ (r : Res O) (kind : Nat) (s : St O S) : Res O × St O S := ({ r with err := some (kind, s.exc), kind := if kind = 3 then 3 else r.kind }, { s with exc := none })
/-- The text of a kind (:311-339); none for a number that is no kind -/
def message (kind : Nat) : Option (Option T) := match kind with
  | 0 => some none
  | 1 => some (some (cs "initialization of %s failed without raising an exception"))
  | 2 => some (some (cs "initialization of %s raised unreported exception"))
  | 3 => some (some (cs "init function of %s returned uninitialized object"))
  | 4 => some (some (cs "initialization of %s did not return PyModuleDef"))
  | 5 => some (some (cs "initialization of %s did not return an extension module"))
  | 6 => some (some (cs "initialization of %s did not return a valid extension module"))
  | _ => none
/-- _Py_ext_module_loader_result_apply_error() (:279-352); `none` where it reads from NULL -/
def apply_ (r : Res O) (name : T) (s : St O S) : Option (Res O × St O S) := match r.err with
  | none => none
  | some (kind, e) => match message kind, e with
    | none, _ => some ({}, W.eff (.format (cs "loading %s failed due to init function") name) s)
    | some none, some e => some ({}, { s with exc := some e })
    | some (some m), some e => some ({}, W.eff (.fromCause m name) { s with exc := some e })
    | some (some m), none => some ({}, W.eff (.format m name) s)
    | some none, none => none
/-- _PyImport_FindSharedFuncptr() from dlopen() on (dynload_shlib.c:89-121) -/
def open_ (path name short : T) (s : St O S) : Option Nat × St O S := match W.dlopen path (W.flags s.out) s with
  | (some h, s) => W.dlsym h name s
  | (none, s) =>
    let e := W.dlerror s
    match W.call (.decodeLocale (e.1.getD (cs "unknown dlopen() error")) (cs "surrogateescape")) e.2 with
    | (none, s) => (none, s)
    | (some msg, s) => match W.call (.str short) s with
      | (none, s) => (none, s)
      | (some mod, s) => match W.call (.decodeFs path) s with
        | (none, s) => (none, s)
        | (some p, s) => (none, W.eff (.importError msg mod (some p)) s)
/-- _PyImport_FindSharedFuncptr() (dynload_shlib.c:62-122) -/
def shared_ (pre short path : T) (fp : Option Nat) (s : St O S) : Option Nat × St O S :=
  let path := if '/' ∈ path then path else cs "./" ++ path.take 255
  let name := pre.take 20 ++ cs "_" ++ short.take 200
  let f := match fp with | none => (0, s) | some f => W.num (.fstat f) s
  if fp ≠ none ∧ f.1 = -1 then (none, f.2) else open_ W path name short f.2
/-- findfuncptr() (importdl.c:360-373); `none` where it reads from NULL -/
def find_ (pre name : T) (i : Info O) (fp : Option Nat) (s : St O S) : Option (Option Nat × St O S) := i.filenameEncoded.map fun f => shared_ W pre name (W.bytes f) fp s
/-- hook_prefixes->export_prefix and ->init_prefix (:17-20) -/
def exportPrefix (i : Info O) : T := if i.nonascii then cs "PyModExportU" else cs "PyModExport"
def initPrefix (i : Info O) : T := if i.nonascii then cs "PyInitU" else cs "PyInit"
/-- _PyImport_GetModuleExportHooks() (:375-420): the result, *modinit and *modexport -/
def hooks_ (i : Info O) (fp : Option Nat) (s : St O S) : Option ((Int × Option Nat × Option Nat) × St O S) :=
  let name := W.bytes i.nameEncoded
  match find_ W (exportPrefix i) name i fp s with
  | none => none
  | some (some f, s) => some ((2, none, some f), s)
  | some (none, s) => if s.exc ≠ none then some ((-1, none, none), s) else
    match find_ W (initPrefix i) name i fp s with
    | none => none
    | some (some f, s) => some ((1, some f, none), s)
    | some (none, s) => if s.exc ≠ none then some ((-1, none, none), s) else
      match W.call (.text (cs "dynamic module does not define module export function (%s_%s or %s_%s)") [exportPrefix i, name, initPrefix i, name]) s with
      | (none, s) => some ((-1, none, none), s)
      | (some m, s) => some ((-1, none, none), W.eff (.importError m i.name i.filename) s)
/-- _PyImport_RunModInitFunc() (:423-528) -/
def run_ (p0 : Nat) (i : Info O) (s : St O S) : (Int × Res O) × St O S :=
  let fails (r : Res O) (kind : Nat) (s : St O S) : (Int × Res O) × St O S := let e := setError_ r kind s; ((-1, { e.1 with module := none, definition := none }), dropped W e.1.module e.2)
  let c := W.swap i.newcontext s
  let m := W.init p0 c.2
  let s := (W.swap c.1 m.2).2
  match m.1 with
  | none => if s.exc ≠ none then fails { kind := 1 } 0 s else fails { kind := 1 } 1 s
  | some m =>
    if s.exc ≠ none then fails { kind := 1 } 2 s else
    if W.typeNull m s.out then fails {} 3 s else
    if W.isDef m s.out then ((0, { kind := 2, definition := some m }), s) else
    if i.nonascii then fails { kind := 2 } 4 s else
    if W.isModule m s.out = false then fails { kind := 1, module := some m } 5 s else
    match W.call (.defOf m) s with
    | (none, s) => fails { kind := 1, module := some m } 6 { s with exc := none }
    | (some d, s) => ((0, { kind := 1, module := some m, definition := some d }), s)
end
end PyLean.CoreLibs.Idl
