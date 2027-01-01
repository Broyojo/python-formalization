import PyLean.CoreLibs.Imf.Model

/-! Running the code of a module from C, frozen modules, the file names of code objects, the loaders of importlib and the magic number. Python/import.c:2755-2971, 3268-3361 and 3488-3529, CPython 3.15.2, as it is written. Objects, exceptions too, are of a type O; `none` is NULL. -/

namespace PyLean.CoreLibs.Ime
open PyLean.CoreLibs.Flp (T cs)
open PyLean.CoreLibs.Imf (Status)

/-- A text of C: the bytes in front of the 0 at its end -/
abbrev Bytes := List Nat
/-- A text of C that stands in the source -/
def b8 (s : String) : Bytes := s.toList.map Char.toNat
/-- struct frozen_info: is_package, origname, and the other fields, which are only handed on -/
structure Info (I : Type) where
  isPackage : Bool
  origname : Option Bytes
  rest : I
  deriving DecidableEq

/-- The exception that is set, and all the rest: the modules, the dicts, the code objects -/
structure St (O S : Type) where
  exc : Option O
  out : S

/-- A call that gives an object, with its arguments. A T is the str that is kept for a name (_Py_ID). -/
inductive Call (O I : Type) where
  /-- PyUnicode_FromString(), PyUnicode_InternFromString(), PyUnicode_DecodeFSDefault(), PyList_New(0) -/
  | str (b : Bytes) | intern (b : Bytes) | decodeFs (b : Bytes) | newList
  /-- import_add_module(tstate, name), entry impmod-add; import_get_module(tstate, name), entry impmod-get -/
  | addModule (name : O) | lookup (name : O)
  /-- PyObject_GetAttrString(o, name) -/
  | getAttr (o : O) (name : Bytes)
  /-- PyObject_CallMethodOneArg(o, name, a); PyObject_CallMethodObjArgs(o, name, ..., NULL), with the arguments in front of the first NULL; PyObject_CallMethod(o, name, format, ...) -/
  | methodOne (o : O) (name : T) (a : O) | methodObjs (o : O) (name : T) (args : List O) | methodFormat (o : O) (name format : Bytes) (args : List O)
  /-- PyEval_EvalCode(code, globals, locals); unmarshal_frozen_code(interp, &info), entry impfrozen-find -/
  | eval (code globals locals : O) | unmarshal (info : Info I)
/-- A call that gives a number: PyDict_Contains(), PyDict_SetItem(), PyDict_SetItemString() -/
inductive Num (O : Type) where
  | contains (d : O) (k : T) | setItem (d : O) (k : T) (v : Option O) | setItemString (d : O) (k : Bytes) (v : O)
inductive Cls | importError
  deriving DecidableEq
/-- remove_module(tstate, name), entry impmod-remove; _PyErr_Format(tstate, class, format, o); set_frozen_error(status, name), entry impfrozen-find -/
inductive Eff (O : Type) where
  | remove (name : O) | format (c : Cls) (t : T) (o : O) | frozenError (status : Status) (name : O)

/-- What is outside. Each call gets the whole state, with the exception that is set, and leaves one. -/
structure World (O I S : Type) where
  nothing : O
  /-- IMPORTLIB(interp); whether _PyInterpreterState_GET() gives an interpreter and not NULL -/
  importlib : O
  interp : Bool
  call : Call O I → St O S → Option O × St O S
  num : Num O → St O S → Int × St O S
  eff : Eff O → St O S → St O S
  /-- find_frozen(name, &info), entry impfrozen-find -/
  find : O → St O S → Status × Info I × St O S
  /-- PyModule_GetDict(m), which is not NULL for a module; import_add_module() gives modules only -/
  dict : O → O
  /-- PyEval_GetBuiltins() -/
  builtins : St O S → Option O
  /-- ((PyCodeObject *)co)->co_filename -/
  filename : O → St O S → O

/-- What a function gives that can end the process with Py_FatalError() -/
inductive Res (O S : Type) | val (r : Option O) (s : St O S) | fatal (func text : T) (s : St O S)

/-- PyImport_GetMagicNumber() (:2760-2764) with PYC_MAGIC_NUMBER_TOKEN (Include/internal/pycore_magic_number.h:313-317) -/
def magicNumber_ : Int := Int.ofNat (3666 ||| '\r'.toNat <<< 16 ||| '\n'.toNat <<< 24)
/-- PyImport_GetMagicTag() (:2768-2772) with _PySys_ImplCacheTag (Python/sysmodule.c:3726-3735): the name, "-", and the two numbers of the version -/
def magicTag_ : Bytes := b8 ("cpython" ++ "-" ++ "3" ++ "15")

section
variable {O I S : Type} (W : World O I S)
/-- module_dict_for_exec() (:2856-2880) -/
def moduleDict_ (name : O) (s : St O S) : Option O × St O S := match W.call (.addModule name) s with
  | (none, s) => (none, s)
  | (some m, s) =>
    let d := W.dict m
    let (r, s) := W.num (.contains d (cs "__builtins__")) s
    let (r, s) := if r = 0 then W.num (.setItem d (cs "__builtins__") (W.builtins s)) s else (r, s)
    if r < 0 then (none, W.eff (.remove name) s) else (some d, s)
/-- exec_code_in_module() (:2882-2903) -/
def exec_ (name dict code : O) (s : St O S) : Option O × St O S := match W.call (.eval code dict dict) s with
  | (none, s) => (none, W.eff (.remove name) s)
  | (some _, s) => match W.call (.lookup name) s with
    | (none, s) => if s.exc.isNone = true then (none, W.eff (.format .importError (cs "Loaded module %R not found in sys.modules") name) s) else (none, s)
    | (some m, s) => (some m, s)
/-- PyImport_ExecCodeModuleObject() (:2905-2935) -/
def execObject_ (name co : O) (pathname cpathname : Option O) (s : St O S) : Option O × St O S := match moduleDict_ W name s with
  | (none, s) => (none, s)
  | (some d, s) =>
    let pathname := match pathname with | none => W.filename co s | some p => p
    match W.call (.getAttr W.importlib (b8 "_bootstrap_external")) s with
    | (none, s) => (none, s)
    | (some external, s) => match W.call (.methodObjs external (cs "_fix_up_module") ([d, name, pathname] ++ cpathname.toList)) s with
      | (none, s) => (none, s)
      | (some _, s) => exec_ W name d co s
/-- PyImport_ExecCodeModuleWithPathnames() (:2803-2854): the str of a path, `none` for the jump to `error`, `some none` for NULL -/
def path_ (p : Option Bytes) (s : St O S) : Option (Option O) × St O S := match p with
  | none => (some none, s)
  | some p => match W.call (.decodeFs p) s with
    | (none, s) => (none, s)
    | (some o, s) => (some (some o), s)
/-- pathobj from importlib (:2835-2843) -/
def source_ (cpath : O) (s : St O S) : Option O × St O S :=
  let (pathobj, s) := match W.call (.getAttr W.importlib (b8 "_bootstrap_external")) s with
    | (none, s) => (none, s)
    | (some external, s) => W.call (.methodOne external (cs "_get_sourcefile") cpath) s
  (pathobj, if pathobj.isNone = true then { s with exc := none } else s)
def execPaths_ (name : Bytes) (co : O) (pathname cpathname : Option Bytes) (s : St O S) : Res O S := match W.call (.str name) s with
  | (none, s) => .val none s
  | (some nameobj, s) => match path_ W cpathname s with
    | (none, s) => .val none s
    | (some cpathobj, s) =>
      let run (pathobj : Option O) (s : St O S) : Res O S := let (m, s) := execObject_ W nameobj co pathobj cpathobj s; .val m s
      match pathname, cpathobj with
      | some p, _ => match W.call (.decodeFs p) s with
        | (none, s) => .val none s
        | (some pathobj, s) => run (some pathobj) s
      | none, some c =>
        if W.interp = false then .fatal (cs "PyImport_ExecCodeModuleWithPathnames") (cs "no current interpreter") s else
        let (pathobj, s) := source_ W c s
        run pathobj s
      | none, none => run none s
/-- PyImport_ExecCodeModule() (:2789-2794), PyImport_ExecCodeModuleEx() (:2796-2801) -/
def execModule_ (name : Bytes) (co : O) (s : St O S) : Res O S := execPaths_ W name co none none s
def execEx_ (name : Bytes) (co : O) (pathname : Option Bytes) (s : St O S) : Res O S := execPaths_ W name co pathname none s

/-- PyImport_ImportFrozenModuleObject() (:3274-3348): __path__ of a package (:3296-3314); false is the jump to err_return -/
def package_ (name : O) (s : St O S) : Bool × St O S := match W.call (.addModule name) s with
  | (none, s) => (false, s)
  | (some m, s) => match W.call .newList s with
    | (none, s) => (false, s)
    | (some l, s) => let (err, s) := W.num (.setItemString (W.dict m) (b8 "__path__") l) s; (if err ≠ 0 then false else true, s)
/-- __origname__ (:3323-3340) -/
def origname_ (d : O) (origname : Option Bytes) (s : St O S) : Int × St O S :=
  let (o, s) := match origname with
    | some t => W.call (.str t) s
    | none => (some W.nothing, s)
  match o with
  | none => (-1, s)
  | some o => let (err, s) := W.num (.setItemString d (b8 "__origname__") o) s; if err ≠ 0 then (-1, s) else (1, s)
def frozen_ (name : O) (s : St O S) : Int × St O S :=
  let (status, info, s) := W.find name s
  if status = .notFound ∨ status = .disabled then (0, s) else
  if status = .badName then (0, s) else
  if status ≠ .okay then (-1, W.eff (.frozenError status name) s) else
  match W.call (.unmarshal info) s with
  | (none, s) => (-1, s)
  | (some co, s) =>
    let (good, s) := if info.isPackage = true then package_ W name s else (true, s)
    if good = false then (-1, s) else
    match moduleDict_ W name s with
    | (none, s) => (-1, s)
    | (some d, s) => match exec_ W name d co s with
      | (none, s) => (-1, s)
      | (some _, s) => origname_ W d info.origname s
/-- PyImport_ImportFrozenModule() (:3350-3361) -/
def frozenName_ (name : Bytes) (s : St O S) : Int × St O S := match W.call (.intern name) s with
  | (none, s) => (-1, s)
  | (some nameobj, s) => frozen_ W nameobj s

/-- _PyImport_GetImportlibLoader() (:3488-3493), _PyImport_GetImportlibExternalLoader() (:3495-3508) -/
def loader_ (name : Bytes) (s : St O S) : Option O × St O S := W.call (.getAttr W.importlib name) s
def externalLoader_ (name : Bytes) (s : St O S) : Option O × St O S := match W.call (.getAttr W.importlib (b8 "_bootstrap_external")) s with
  | (none, s) => (none, s)
  | (some bootstrap, s) => W.call (.getAttr bootstrap name) s
/-- _PyImport_BlessMyLoader() (:3510-3523), _PyImport_ImportlibModuleRepr() (:3525-3529) -/
def bless_ (globals : O) (s : St O S) : Option O × St O S := match W.call (.getAttr W.importlib (b8 "_bootstrap_external")) s with
  | (none, s) => (none, s)
  | (some external, s) => W.call (.methodFormat external (b8 "_bless_my_loader") (b8 "O") [globals]) s
def moduleRepr_ (m : O) (s : St O S) : Option O × St O S := W.call (.methodFormat W.importlib (b8 "_module_repr") (b8 "O") [m]) s
end

/-- Code objects: the items of co_consts, PyCode_Check(), and the text of a str. A constant that is a code object has fewer code objects one in another than the one that it is a constant of: it was there first, and a tuple does not change. -/
structure Codes (O : Type) where
  consts : O → List O
  isCode : O → Bool
  text : O → List Nat
  depth : O → Nat
  deeper : ∀ c k, k ∈ consts c → isCode k = true → depth k < depth c

/-- co_filename of each code object. As a structure it is computed once for each call, and not for each look. -/
structure Names (O : Type) where
  of : O → O

section
variable {O : Type} [DecidableEq O] (C : Codes O)
/-- update_code_filenames() (:2938-2957); the state is co_filename of each code object, and the first number a bound of the steps down. PyUnicode_Compare() is 0 for the same text. -/
def updateFrom_ (old new : O) : Nat → O → Names O → Names O
  | 0, _, names => names
  | n + 1, co, names =>
    if C.text (names.of co) ≠ C.text old then names else
    (C.consts co).foldl (fun names tmp => if C.isCode tmp = true then updateFrom_ old new n tmp names else names) ⟨fun x => if x = co then new else names.of x⟩
def update_ (co old new : O) (names : O → O) : O → O := (updateFrom_ C old new (C.depth co + 1) co ⟨names⟩).of
/-- update_compiled_module() (:2959-2971) -/
def updateCompiled_ (co new : O) (names : O → O) : O → O :=
  if C.text (names co) = C.text new then names else update_ C co (names co) new names
end
end PyLean.CoreLibs.Ime
