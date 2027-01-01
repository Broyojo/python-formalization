import PyLean.CoreLibs.Flp.Model

/-! The import of a module with a level and a fromlist, and the call of importlib with the times of -X importtime. Python/import.c:3912-3978 and 3995-4155, CPython 3.15.2, as it is written. Objects, exceptions too, are of a type O; `none` is NULL. -/

namespace PyLean.CoreLibs.Iml
open PyLean.CoreLibs.Flp (T cs)

/-- What is there when a function is called -/
structure St (O S : Type) where
  /-- the exception that is set -/
  exc : Option O
  /-- config->import_time -/
  importTime : Int
  /-- interp->imports: find_and_load.header, .import_level and .accumulated, import_func, has_lazy_submodules -/
  header : Int
  level : Int
  accumulated : Int
  importFunc : Option O
  hasLazy : Int
  /-- all the rest, the modules too -/
  out : S

/-- A call that gives an object, with its arguments -/
inductive Call (O : Type) where
  /-- PyObject_CallMethodObjArgs(o, name, ..., NULL), with the arguments in front of the first NULL -/
  | method (o name : O) (args : List O)
  /-- get_importtime_name(name), entry impmod-get -/
  | timeName (name : O)
  /-- _PyImport_GetAbsName(tstate, name, globals, level), entries importsys-*; import_get_module(tstate, name), which is the law `lookup` of Imd -/
  | absName (name : O) (globals : Option O) (level : Int) | lookup (name : O)
  /-- PyUnicode_Substring(o, start, stop) -/
  | substring (o : O) (start stop : Int)
/-- A call that gives a number: import_ensure_initialized(interp, mod, name), entry impmod-get; _PyImport_ClearLazySubmodule(tstate, name, bind); PyObject_IsTrue(); PyObject_HasAttrWithError() -/
inductive Num (O : Type) where
  | ensure (mod name : O) | clearLazy (name : O) (bind : Int) | isTrue (o : O) | hasAttr (o name : O)
inductive Cls | valueError | typeError | keyError
  deriving DecidableEq
/-- fputs(text, stderr); fprintf(stderr, format, a, b, width, pad, text); the two probes of DTrace; _PyErr_SetString(tstate, class, text); _PyErr_Format(tstate, class, format, o); remove_importlib_frames(tstate), entry impframes-trim -/
inductive Eff (O : Type) where
  | fputs (t : T) | fprintf (format : T) (a b width : Int) (pad text : T) | loadStart (name : O) | loadDone (name : O) (found : Bool)
  | error (c : Cls) (t : T) | format (c : Cls) (t : T) (o : O) | trim

/-- What is outside. Each call gets the whole state, with the exception that is set, and leaves one. -/
structure World (O S : Type) where
  nothing : O
  importlib : O
  /-- the str that is kept for a name, &_Py_ID(t) -/
  id : T → O
  call : Call O → St O S → Option O × St O S
  num : Num O → St O S → Int × St O S
  eff : Eff O → St O S → St O S
  /-- PyTime_PerfCounterRaw(&t): the number in t, in nanoseconds; what it gives is not looked at -/
  clock : St O S → Int × St O S
  /-- whether the two probes of DTrace are there and switched on -/
  startEnabled : St O S → Bool
  doneEnabled : St O S → Bool
  /-- the characters of a str, also of a subclass, as numbers; `none` for another object -/
  text : O → Option (List Nat)
  /-- whether PyUnicode_FindChar(name, '.', 0, len, 1) works; false stands for the answer -2 -/
  looks : O → St O S → Bool × St O S
  /-- PyBytes_AS_STRING(o), to the first null character -/
  bytes : O → T

/-- _PyTime_AsMicroseconds(t, _PyTime_ROUND_CEILING) (Python/pytime.c:730-781, 834-838) -/
def micros_ (t : Int) : Int := if 0 ≤ t then (let q := t.tdiv 1000; if t.tmod 1000 ≠ 0 then q + 1 else q) else t.tdiv 1000
/-- The place of the first '.', or `none` for -1 -/
def dot_ : List Nat → Option Nat
  | [] => none
  | c :: l => if c = 46 then some 0 else (dot_ l).map (· + 1)

section
variable {O S : Type} [DecidableEq O] (W : World O S)
/-- _IMPORT_TIME_HEADER() (:134-141) -/
def header_ (s : St O S) : St O S :=
  if s.header ≠ 0 then { W.eff (.fputs (cs "import time: self [us] | cumulative | imported package\n")) s with header := 0 } else s
/-- import_find_and_load_with_name() (:3912-3971) -/
def loadWith_ (absName findAndLoad : O) (notFound : Option O) (s : St O S) : Option O × St O S :=
  let importTime := s.importTime
  let copy := s.accumulated
  let (t1, s) := if importTime ≠ 0 then
      let s := header_ W s
      let (t1, s) := W.clock { s with level := s.level + 1 }
      (t1, { s with accumulated := 0 })
    else (0, s)
  let s := if W.startEnabled s = true then W.eff (.loadStart absName) s else s
  let (mod, s) := W.call (.method W.importlib findAndLoad ([absName] ++ s.importFunc.toList)) s
  let s := if W.doneEnabled s = true then W.eff (.loadDone absName (decide (mod ≠ none ∧ mod ≠ notFound))) s else s
  let s := if importTime ≠ 0 then
      let (t2, s) := W.clock s
      let cum := t2 - t1
      let (encoded, s) := W.call (.timeName absName) { s with level := s.level - 1 }
      let s := W.eff (.fprintf (cs "import time: %9ld | %10ld | %*s%s\n") (micros_ (cum - s.accumulated)) (micros_ cum) (s.level * 2) [] (match encoded with | some o => W.bytes o | none => cs "?")) s
      { s with accumulated := copy + cum }
    else s
  (mod, s)
/-- import_find_and_load() (:3973-3978) -/
def load_ (absName : O) (s : St O S) : Option O × St O S := loadWith_ W absName (W.id (cs "_find_and_load")) none s

/-- PyImport_ImportModuleLevelObject() (:3995-4155), from import_get_module() to the module (:4030-4073); NULL is the jump to `error`. -/
def module_ (absName : O) (s : St O S) : Option O × St O S :=
  let m := W.call (.lookup absName) s
  if m.1 = none ∧ m.2.exc ≠ none then (none, m.2) else
  match m.1 with
  | none => load_ W absName m.2
  | some mod =>
    if mod = W.nothing then load_ W absName m.2 else
    let i := W.num (.ensure mod absName) m.2
    if i.1 < 0 then (none, i.2) else
    let c := W.call (.lookup absName) i.2
    if c.1 ≠ some mod then (if c.2.exc ≠ none then (none, c.2) else load_ W absName c.2) else
    if i.1 = 0 ∧ c.2.hasLazy ≠ 0 then
      let l := W.num (.clearLazy absName 1) c.2
      if l.1 < 0 then (none, l.2) else (some mod, l.2)
    else (some mod, c.2)
/-- has_from (:4075-4080), `none` for the jump to `error` -/
def hasFrom_ (fromlist : Option O) (s : St O S) : Option Bool × St O S := match fromlist with
  | none => (some false, s)
  | some f => if f = W.nothing then (some false, s) else
    let t := W.num (.isTrue f) s
    if t.1 < 0 then (none, t.2) else (some (decide (t.1 ≠ 0)), t.2)
/-- final_mod without a fromlist (:4081-4132); `again` is the call of the function itself with the name alone. -/
def front_ (again : O → St O S → Option O × St O S) (name absName mod : O) (level : Int) (s : St O S) : Option O × St O S :=
  let text := (W.text name).getD []
  let len : Int := text.length
  if level = 0 ∨ len > 0 then
    let (works, s) := W.looks name s
    if works = false then (none, s) else
    match dot_ text with
    | none => (some mod, s)
    | some dot =>
      if level = 0 then match W.call (.substring name 0 dot) s with
        | (none, s) => (none, s)
        | (some front, s) => again front s
      else
        let cutOff := len - dot
        let absNameLen : Int := ((W.text absName).getD []).length
        match W.call (.substring absName 0 (absNameLen - cutOff)) s with
        | (none, s) => (none, s)
        | (some toReturn, s) => match W.call (.lookup toReturn) s with
          | (none, s) => (none, if s.exc.isNone = true then W.eff (.format .keyError (cs "%R not in sys.modules as expected") toReturn) s else s)
          | (some m, s) => (some m, s)
  else (some mod, s)
/-- final_mod with a fromlist (:4133-4146) -/
def from_ (mod fromlist : O) (s : St O S) : Option O × St O S :=
  let (hasPath, s) := W.num (.hasAttr mod (W.id (cs "__path__"))) s
  if hasPath < 0 then (none, s) else
  if hasPath ≠ 0 then W.call (.method W.importlib (W.id (cs "_handle_fromlist")) ([mod, fromlist] ++ s.importFunc.toList)) s else (some mod, s)
/-- The body to the label `error`; locals are not looked at. -/
def body_ (again : O → St O S → Option O × St O S) (name : Option O) (globals _locals fromlist : Option O) (level : Int) (s : St O S) : Option O × St O S := match name with
  | none => (none, W.eff (.error .valueError (cs "Empty module name")) s)
  | some name =>
    if W.text name = none then (none, W.eff (.error .typeError (cs "module name must be a string")) s) else
    if level < 0 then (none, W.eff (.error .valueError (cs "level must be >= 0")) s) else
    match W.call (.absName name globals level) s with
    | (none, s) => (none, s)
    | (some absName, s) => match module_ W absName s with
      | (none, s) => (none, s)
      | (some mod, s) => match hasFrom_ W fromlist s with
        | (none, s) => (none, s)
        | (some false, s) => front_ W again name absName mod level s
        | (some true, s) => from_ W mod (fromlist.getD W.nothing) s
/-- The label `error` (:4148-4154) -/
def final_ (r : Option O × St O S) : Option O × St O S := if r.1 = none then (none, W.eff .trim r.2) else r
/-- PyImport_ImportModuleLevelObject(). It calls itself once at most, for the characters in front of the first '.', which have none; the third one is never reached (theorem level_deep). -/
def level_ (name globals locals fromlist : Option O) (level : Int) (s : St O S) : Option O × St O S :=
  final_ W (body_ W (fun front s => final_ W (body_ W (fun _ s => (none, s)) (some front) none none none 0 s)) name globals locals fromlist level s)
end
end PyLean.CoreLibs.Iml
