import PyLean.CoreLibs.Ixc.Model

/-! Extension modules with single-phase initialisation: how one is made by its init function in the main interpreter, put into the cache, made once more from there, and taken out. Python/import.c:961-989, 1692-1739, 1834-2403, 2410-2473, CPython 3.15.2, as it is written, when NDEBUG is set and Py_GIL_DISABLED is not. Objects, exceptions too, are of a type O; definitions, functions in C, texts in memory, interpreters and thread states are addresses; `none` is NULL. -/

namespace PyLean.CoreLibs.Irx
open PyLean.CoreLibs.Flp (T cs)
open PyLean.CoreLibs.Ixc (Val Base)

/-- A thread state: its address and its interpreter -/
structure Thread where
  id : Nat
  interp : Nat
  deriving DecidableEq
structure St (O S : Type) where
  /-- the exception that is set, for each thread state -/
  exc : Nat → Option O
  /-- the current thread state -/
  thread : Thread
  /-- m_base of each definition -/
  base : Nat → Base O
  out : S
/-- struct _Py_ext_module_loader_info; origin is 1 for a core module, 2 for a built-in one and 3 for one from a file; nonascii is whether hook_prefixes is &nonascii_prefixes -/
structure Info (O : Type) where
  filename : Option O
  filenameEncoded : Option O
  name : O
  nameEncoded : O
  path : O
  origin : Nat
  nonascii : Bool
  newcontext : Option Nat
  deriving DecidableEq
/-- struct singlephase_global_update -/
structure Update (O : Type) where
  mInit : Option Nat
  mIndex : Int
  mDict : Option O
  origin : Nat
  requiresGil : Bool
  deriving DecidableEq
/-- An error of the init function, res.err: its kind and its exception -/
abbrev Err (O : Type) := Nat × Option O
/-- What _PyImport_RunModInitFunc() leaves: -1 with an error; 0 with a definition and no module, for multi-phase initialisation; 0 with a module and its definition, for single-phase initialisation -/
inductive Ran (O : Type) where
  | failed (e : Err O) | multi (d : Nat) | single (mod : O) (d : Nat)
  deriving DecidableEq

/-- A call that gives an object or NULL: import_add_module(tstate, name); PyModule_GetDict(mod); PyModule_FromDefAndSpec(def, spec); PyModule_FromSlotsAndSpec(slots, spec); _PyUnicode_Copy(o); PyUnicode_InternFromString(t) -/
inductive Call (O : Type) where
  | addModule (t : Thread) (name : O) | moduleDict (mod : O) | fromDef (d : Nat) (spec : O) | fromSlots (slots : Nat) (spec : O) | copy (o : O) | internText (t : List Nat)
/-- A call that gives a number: _modules_by_index_set(interp, index, mod); _modules_by_index_clear_one(interp, index); PyObject_SetItem(m, name, v); PyMapping_DelItem(m, name); PyDict_Update(a, b); PyModule_AddObjectRef(mod, t, v); _PyImport_CheckSubinterpIncompatibleExtensionAllowed(name) -/
inductive Num (O : Type) where
  | indexSet (interp : Nat) (index : Int) (mod : O) | indexClear (interp : Nat) (index : Int) | setItem (m name v : O) | delItem (m name : O) | dictUpdate (a b : O) | addObject (mod : O) (t : T) (v : O) | allowed (name : Option Nat)
inductive Cls | systemError | importError
  deriving DecidableEq
/-- PyErr_Format(class, text, o); PyErr_SetString(class, text); PyErr_BadInternalCall() of a line; PyErr_PrintEx(0); PyErr_FormatUnraisable(text); _Py_ext_module_loader_result_apply_error(res, name); PySys_FormatStderr(text, a, b); PyThreadState_Clear(t); PyThreadState_Swap(t), besides that t is the current one; PyThreadState_Delete(t); the reference to o that Py_XDECREF(tempobj) gives back; mod->md_token = slots; _extensions_cache_delete(path, name) -/
inductive Eff (O : Type) where
  | format (c : Cls) (t : T) (o : O) | error (c : Cls) (t : T) | badCall (line : Nat) | print | unraisable (t : T) | applyError (e : Err O) (name : Option Nat) | stderr (t : T) (a b : O)
  | threadClear (t : Thread) | threadSwap (t : Thread) | threadDelete (t : Thread) | drop (o : O) | setToken (mod : O) (slots : Nat) | cacheDelete (path name : O)

/-- What is outside. Each call gets the whole state, with the thread state that is current and the exceptions, and leaves one. -/
structure World (O S : Type) where
  /-- _PyInterpreterState_Main() -/
  main : Nat
  call : Call O → St O S → Option O × St O S
  num : Num O → St O S → Int × St O S
  eff : Eff O → St O S → St O S
  /-- _PyThreadState_NewBound(interp, whence) -/
  newThread : Nat → Nat → St O S → Option Nat × St O S
  /-- PyUnicode_AsUTF8(o) -/
  utf8 : O → St O S → Option Nat × St O S
  /-- _PyImport_RunModInitFunc(p0, info, &res); ex0(); _PyUnicode_InternImmortal(interp, &o) -/
  runInit : Nat → Info O → St O S → Ran O × St O S
  export' : Nat → St O S → Option Nat × St O S
  intern : Nat → O → St O S → O × St O S
  /-- _extensions_cache_get(path, name); _extensions_cache_set(path, name, def, m_init, m_index, m_dict, origin, requires_gil) -/
  cacheGet : O → O → St O S → Option (Val O) × St O S
  cacheSet : O → O → Nat → Option Nat → Int → Option O → Nat → Bool → St O S → Option (Val O) × St O S
  /-- get_cached_m_dict(cached, name, path) -/
  cachedDict : Val O → O → O → St O S → Option O
  /-- get_modules_dict(tstate, true) for an interpreter; config.verbose of one; whether _modules_by_index_check(interp, index) is NULL, so that the index can be used -/
  modules : Nat → S → O
  verbose : Nat → S → Int
  indexOk : Nat → Int → S → Bool
  /-- m_size of a definition -/
  size : Nat → S → Int
  /-- whether the class of an exception is MemoryError or a subclass; PyModule_Check(); md_token is not NULL; _PyModule_GetDefOrNull(); PyBytes_AS_STRING() -/
  isMemoryError : O → Bool
  isModule : O → Bool
  hasToken : O → S → Bool
  defOf : O → S → Option Nat
  bytes : O → Nat

section
variable {O S : Type} (W : World O S)
/-- PyErr_Occurred(); PyErr_Clear() -/
def St.cur (s : St O S) : Option O := s.exc s.thread.id
def St.clear (s : St O S) : St O S := { s with exc := fun n => if n = s.thread.id then none else s.exc n }
/-- PyThreadState_Swap(t) -/
def swap (t : Thread) (s : St O S) : St O S := { W.eff (.threadSwap t) s with thread := t }

/-- switch_to_main_interpreter() (:1692-1710) -/
def switchTo_ (t : Thread) (s : St O S) : Option Thread × St O S :=
  if t.interp = W.main then (some t, s) else match W.newThread W.main 5 s with
    | (none, s) => (none, s)
    | (some n, s) => (some ⟨n, W.main⟩, swap W ⟨n, W.main⟩ s)
/-- switch_back_from_main_interpreter() (:1712-1739) -/
def switchBack_ (t m : Thread) (tempobj : Option O) (s : St O S) : St O S :=
  let s := match s.cur with
    | none => s
    | some e => if W.isMemoryError e = true then s.clear else W.eff .print s
  let s := match tempobj with | some o => W.eff (.drop o) s | none => s
  W.eff (.threadDelete m) (swap W t (W.eff (.threadClear m) s))
/-- update_global_state_for_extension() (:1843-1908). `none` is for a singlephase of NULL that is read from. -/
def update_ (t : Thread) (path name : O) (d : Nat) (single : Option (Update O)) (s : St O S) : Option (Option (Val O) × St O S) :=
  let i : Option Nat × Option O := match single with
    | none => (none, none)
    | some u => if u.mInit ≠ none then (u.mInit, none) else match u.mDict with | none => (none, none) | some x => (none, some x)
  if t.interp = W.main ∨ W.size d s.out = -1 then match single with
    | none => none
    | some u => some (W.cacheSet path name d i.1 u.mIndex i.2 u.origin u.requiresGil s)
  else some (none, s)
/-- finish_singlephase_extension() (:1912-1932), with _get_cached_module_index() (:1148-1153) -/
def finish_ (t : Thread) (mod : O) (cached : Val O) (name : O) (modules : Option O) (s : St O S) : Int × St O S :=
  let a := W.num (.indexSet t.interp cached.mIndex mod) s
  if a.1 < 0 then (-1, a.2) else match modules with
    | none => (0, a.2)
    | some m => let b := W.num (.setItem m name mod) a.2; if b.1 < 0 then (-1, b.2) else (0, b.2)
/-- the end of reload_singlephase_extension() (:2036-2043) -/
def reloaded (t : Thread) (cached : Val O) (modules name mod : O) (s : St O S) : Option O × St O S :=
  let a := W.num (.indexSet t.interp cached.mIndex mod) s
  if a.1 < 0 then (none, (W.num (.delItem modules name) a.2).2) else (some mod, a.2)
/-- PyModule_AddObjectRef(mod, "__file__", filename), whose failure is cleared (:2024-2028, :2230-2232) -/
def setFile (mod filename : O) (s : St O S) : St O S :=
  let a := W.num (.addObject mod (cs "__file__") filename) s
  if a.1 < 0 then a.2.clear else a.2
/-- reload_singlephase_extension() (:1935-2044). `none` is for an init function that gives a definition now: res.module is NULL, and it is read from. -/
def reload_ (t : Thread) (cached : Val O) (info : Info O) (s : St O S) : Option (Option O × St O S) :=
  let n := W.utf8 info.name s
  let a := W.num (.allowed n.1) n.2
  if a.1 < 0 then some (none, a.2) else
  let s := a.2
  let modules := W.modules t.interp s.out
  if W.size cached.definition s.out = -1 then match W.cachedDict cached info.name info.path s with
    | none => some (none, s)
    | some copy => match W.call (.addModule t info.name) s with
      | (none, s) => some (none, s)
      | (some mod, s) => match W.call (.moduleDict mod) s with
        | (none, s) => some (none, s)
        | (some dict, s) =>
          let b := W.num (.dictUpdate dict copy) s
          if b.1 < 0 then some (none, b.2) else some (reloaded W t cached modules info.name mod b.2)
  else match (s.base cached.definition).mInit with
    | none => some (none, s)
    | some p0 => match W.runInit p0 info s with
      | (.failed e, s) => some (none, W.eff (.applyError e n.1) s)
      | (.multi _, _) => none
      | (.single mod _, s) =>
        let s := match info.filename with | some f => setFile W mod f s | none => s
        let b := W.num (.setItem modules info.name mod) s
        if b.1 = -1 then some (none, b.2) else some (reloaded W t cached modules info.name mod b.2)
/-- import_find_extension() (:2046-2082): the module, and what is stored in *p_cached, `none` for nothing. `none` is for that case of the one before. -/
def find_ (t : Thread) (info : Info O) (s : St O S) : Option ((Option O × Option (Val O)) × St O S) :=
  match W.cacheGet info.path info.name s with
  | (none, s) => some ((none, none), s)
  | (some cached, s) =>
    let n := W.utf8 info.name s
    let a := W.num (.allowed n.1) n.2
    if a.1 < 0 then some ((none, some cached), a.2) else match reload_ W t cached info a.2 with
      | none => none
      | some (none, s) => some ((none, some cached), s)
      | some (some mod, s) =>
        some ((some mod, some cached), if W.verbose t.interp s.out ≠ 0 then W.eff (.stderr (cs "import %U # previously loaded (%R)\n") info.name info.path) s else s)
/-- import_run_modexport() (:2084-2119) -/
def modexport_ (ex0 : Nat) (info : Info O) (spec : O) (s : St O S) : Option O × St O S := match W.export' ex0 s with
  | (none, s) => (none, if s.cur = none then W.eff (.format .systemError (cs "module export hook for module %R failed without setting an exception") info.name) s else s)
  | (some slots, s) =>
    let s := if s.cur ≠ none then W.eff (.format .systemError (cs "module export hook for module %R raised unreported exception") info.name) s else s
    match W.call (.fromSlots slots spec) s with
    | (none, s) => (none, s)
    | (some mod, s) => (some mod, if W.isModule mod = true ∧ W.hasToken mod s.out = false then W.eff (.setToken mod slots) s else s)
/-- The filename as `__file__` (:2211-2233); `none` for a copy that is NULL -/
def filed (switched : Bool) (filename : Option O) (mod : O) (s : St O S) : Option O × St O S := match filename with
  | none => (some mod, s)
  | some f =>
    let c := if switched = true then W.call (.copy f) s else (some f, s)
    match c.1 with
    | none => (none, c.2)
    | some f => let i := W.intern c.2.thread.interp f c.2; (some mod, setFile W mod i.1 i.2)
/-- import_run_extension() from "Update global import state." on (:2236-2351), for a module of single-phase initialisation: m is the thread state of the main interpreter -/
def added (t m : Thread) (p0 : Nat) (info : Info O) (mod : O) (d : Nat) (s : St O S) : Option (Option O × St O S) :=
  let index := (s.base d).mIndex
  let g : Update O × St O S := if W.size d s.out = -1 then (let x := W.call (.moduleDict mod) s; (⟨none, index, x.1, info.origin, false⟩, x.2)) else (⟨some p0, index, none, info.origin, false⟩, s)
  match update_ W m info.path info.name d (some g.1) g.2 with
  | none => none
  | some (cached, s) =>
    let a := W.num (.allowed (some (W.bytes info.nameEncoded))) (if m.id ≠ t.id then switchBack_ W t m (some mod) s else s)
    if a.1 < 0 then some (none, a.2) else match cached with
      | none => none
      | some v => if m.id ≠ t.id then reload_ W t v info a.2 else
        let b := finish_ W t mod v info.name (some (W.modules t.interp a.2.out)) a.2
        if b.1 < 0 then some (none, b.2) else some (some mod, b.2)
/-- import_run_extension() (:2121-2357); its last argument, the modules, is not used. `none` is for a value of the cache that is NULL and is read from, and for that case of reload_singlephase_extension(). -/
def run_ (t : Thread) (p0 : Nat) (info : Info O) (spec _modules : O) (s : St O S) : Option (Option O × St O S) :=
  let name := some (W.bytes info.nameEncoded)
  match switchTo_ W t s with
  | (none, s) => some (none, s)
  | (some m, s) =>
    let switched := decide (m.id ≠ t.id)
    match W.runInit p0 info s with
    | (.failed e, s) =>
      let s := W.eff (.applyError e name) s
      if switched = true then
        let s := switchBack_ W t m none (W.eff (.unraisable (cs "Exception while importing from subinterpreter")) s)
        some (none, W.eff (.error .importError (cs "failed to import from subinterpreter due to exception")) s)
      else some (none, s)
    | (.multi d, s) => some (W.call (.fromDef d spec) (if switched = true then switchBack_ W t m none s else s))
    | (.single mod d, s) => match filed W switched info.filename mod s with
      | (none, s) => some (none, s)
      | (some _, s) => added W t m p0 info mod d s
/-- the end of clear_singlephase_extension() (:2386-2402): the value goes out of the cache in the main interpreter -/
def gone (name path : O) (s : St O S) : Int × St O S := match switchTo_ W s.thread s with
  | (none, u) => (-1, u)
  | (some m, u) =>
    let u := W.eff (.cacheDelete path name) u
    (0, if m.id ≠ s.thread.id then switchBack_ W s.thread m none u else u)
/-- clear_singlephase_extension() (:2360-2403) -/
def clearSingle_ (interp : Nat) (name path : O) (s : St O S) : Int × St O S := match W.cacheGet path name s with
  | (none, s) => if s.cur ≠ none then (-1, s) else (0, s)
  | (some cached, s) =>
    let s := { s with base := fun n => if n = cached.definition then ⟨none, 0, none⟩ else s.base n }
    let a := if W.indexOk interp cached.mIndex s.out = true then W.num (.indexClear interp cached.mIndex) s else (0, s)
    if a.1 < 0 then (-1, a.2) else gone W name path a.2
/-- _PyImport_ClearExtension() (:975-989) -/
def clearExtension_ (name filename : O) (s : St O S) : Int × St O S :=
  let r := clearSingle_ W s.thread.interp name filename s
  if r.1 < 0 then (-1, r.2) else (0, r.2)
/-- _PyImport_FixupBuiltin() (:2410-2473) -/
def fixup_ (t : Thread) (mod : O) (name : List Nat) (modules : Option O) (s : St O S) : Option (Int × St O S) := match W.call (.internText name) s with
  | (none, s) => some (-1, s)
  | (some name, s) => match W.defOf mod s.out with
    | none => some (-1, W.eff (.badCall 2426) s)
    | some d =>
      let g := W.cacheGet name name s
      let c := match g.1 with
        | some v => some (some v, g.2)
        | none => update_ W t name name d (some ⟨none, (g.2.base d).mIndex, none, 1, false⟩) g.2
      match c with
      | none => none
      | some (none, s) => some (-1, s)
      | some (some v, s) => let r := finish_ W t mod v name modules s; if r.1 < 0 then some (-1, r.2) else some (0, r.2)
end
end PyLean.CoreLibs.Irx
