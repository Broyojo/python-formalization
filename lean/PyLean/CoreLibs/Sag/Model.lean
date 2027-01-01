import PyLean.CoreLibs.Flp.Model

/-! The options that C keeps before the interpreter starts, and sys.path and sys.argv set from C. Python/sysmodule.c:3057-3154 and 4456-4577, CPython 3.15.2, as it is written. Objects, exceptions too, are of a type O; `none` is NULL. -/

namespace PyLean.CoreLibs.Sag
open PyLean.CoreLibs.Flp (T cs)

/-- A text of wchar_t: the codes in front of the 0 at its end -/
abbrev Wide := List Nat
/-- The exception that is set, and all the rest -/
structure St (O S : Type) where
  exc : Option O
  out : S
/-- Where a text is appended: options, or &config->xoptions -/
inductive Target | options | xoptions
  deriving DecidableEq

/-- The lists that C keeps: the texts of the entries behind _preinit_warnoptions and behind _preinit_xoptions (:3062-3063) -/
structure Kept where
  warn : List Wide
  xopt : List Wide
  deriving DecidableEq

/-- What is outside. Each call gets the state that the one before it left. Q is a PyStatus that is an exception. -/
structure World (O Q S : Type) where
  /-- _PyRuntime_Initialize(), whose status is not looked at -/
  runtime : S → S
  /-- _PyMem_DefaultRawCalloc(1, sizeof(*node)) and _PyMem_DefaultRawWcsdup(value): whether there is memory -/
  calloc : S → Bool × S
  wcsdup : Wide → S → Bool × S
  /-- _PyMem_DefaultRawFree() for the text of an entry, and for the entry -/
  freeValue : Wide → S → S
  freeNode : S → S
  /-- PyWideStringList_Append(list, item): `none` is _PyStatus_OK() -/
  append : Target → Wide → S → Option Q × S
  /-- PyList_New(n), PyUnicode_FromWideChar() for these characters, PyList_SET_ITEM(list, i, item) -/
  newList : Int → St O S → Option O × St O S
  str : Wide → St O S → Option O × St O S
  setItem : O → Nat → O → St O S → St O S
  /-- sys_set_object(interp, key, v) with the str that is kept for the key, sys_set_object_str(interp, name, v); entry sysattr-set -/
  setObject : T → O → St O S → Int × St O S
  setObjectStr : T → O → St O S → Int × St O S
  /-- _PyPathConfig_ComputeSysPath0(argv, &path0), with path0 NULL before -/
  path0 : List Wide → St O S → Int × Option O × St O S
  /-- PySys_GetOptionalAttr(name, &value), entry sysattr-optional -/
  getAttr : T → St O S → Int × Option O × St O S
  /-- PyList_Insert(list, i, item) -/
  insert : O → Int → O → St O S → Int × St O S
  /-- Py_IsolatedFlag -/
  isolated : S → Int

/-- How a function without an answer ends: it returns, or Py_FatalError(text) ends the process, which also prints the name of the function. -/
inductive End (O S : Type) where
  | done (s : St O S)
  | fatal (func text : T) (s : St O S)

/-- wcschr(p, delim): what is there from the first delim on -/
def wcschr_ (delim : Nat) : Wide → Option Wide
  | [] => none
  | c :: p => if c = delim then some (c :: p) else wcschr_ delim p
/-- The first loop of makepathobject() (:4466-4469); each step takes at least one character, so the length and one more are steps enough. -/
def count_ (delim : Nat) : Nat → Wide → Int → Int
  | 0, _, n => n
  | k + 1, p, n => match wcschr_ delim p with
    | none => n
    | some p => count_ delim k (p.drop 1) (n + 1)
/-- DELIM (Include/osdefs.h), where it is no ';' -/
def DELIM : Nat := 58

section
variable {O Q S : Type} (W : World O Q S)
/-- _alloc_preinit_entry() (:3064-3082): the text of the new entry, whose next is NULL -/
def alloc_ (value : Wide) (s : S) : Option Wide × S :=
  let (node, s) := W.calloc (W.runtime s)
  if node = true then
    let (copy, s) := W.wcsdup value s
    if copy = false then (none, W.freeNode s) else (some value, s)
  else (none, s)
/-- The walk of _append_preinit_entry() to the last entry (:3094-3102) -/
def link_ : List Wide → Wide → List Wide
  | [], e => [e]
  | [last], e => [last, e]
  | a :: b :: l, e => a :: link_ (b :: l) e
/-- _append_preinit_entry() (:3084-3104): the number, the entries behind *optionlist, the state -/
def append_ (optionlist : List Wide) (value : Wide) (s : S) : Int × List Wide × S := match alloc_ W value s with
  | (none, s) => (-1, optionlist, s)
  | (some e, s) => (0, link_ optionlist e, s)
/-- The loop of _clear_preinit_entries() (:3112-3117) -/
def free_ : List Wide → S → S
  | [], s => s
  | v :: next, s => free_ next (W.freeNode (W.freeValue v s))
/-- _clear_preinit_entries() (:3106-3118) -/
def clear_ (optionlist : List Wide) (s : S) : List Wide × S := ([], free_ W optionlist s)
/-- The loops of the two functions below (:3128-3133, 3146-3151) -/
def copy_ (to : Target) : List Wide → S → Option Q × S
  | [], s => (none, s)
  | v :: next, s => match W.append to v s with
    | (some status, s) => (some status, s)
    | (none, s) => copy_ to next s
/-- _PySys_ReadPreinitWarnOptions() (:3121-3136) -/
def readWarn_ (kept : Kept) (s : S) : Option Q × Kept × S := match copy_ W .options kept.warn s with
  | (some status, s) => (some status, kept, s)
  | (none, s) => let (left, s) := clear_ W kept.warn s; (none, { kept with warn := left }, s)
/-- _PySys_ReadPreinitXOptions() (:3139-3154) -/
def readX_ (kept : Kept) (s : S) : Option Q × Kept × S := match copy_ W .xoptions kept.xopt s with
  | (some status, s) => (some status, kept, s)
  | (none, s) => let (left, s) := clear_ W kept.xopt s; (none, { kept with xopt := left }, s)

/-- The second loop of makepathobject() (:4473-4486); path gets shorter in each step but the last. -/
def parts_ (delim : Nat) (v : O) : Nat → Nat → Wide → St O S → Option O × St O S
  | 0, _, _, s => (some v, s)
  | k + 1, i, path, s =>
    let p := (wcschr_ delim path).getD []
    match W.str (path.take (path.length - p.length)) s with
    | (none, s) => (none, s)
    | (some w, s) =>
      let s := W.setItem v i w s
      if p = [] then (some v, s) else parts_ delim v k (i + 1) (p.drop 1) s
/-- makepathobject() (:4457-4488) -/
def makepath_ (path : Wide) (delim : Nat) (s : St O S) : Option O × St O S :=
  let n := count_ delim (path.length + 1) path 1
  match W.newList n s with
  | (none, s) => (none, s)
  | (some v, s) => parts_ W delim v (path.length + 1) 0 path s
/-- PySys_SetPath() (:4490-4502) -/
def setPath_ (path : Wide) (s : St O S) : End O S := match makepath_ W path DELIM s with
  | (none, s) => .fatal (cs "PySys_SetPath") (cs "can't create sys.path") s
  | (some v, s) => let (r, s) := W.setObject (cs "path") v s
    if r ≠ 0 then .fatal (cs "PySys_SetPath") (cs "can't assign sys.path") s else .done s
/-- The loop of make_sys_argv() (:4512-4519) with k items left -/
def argvLoop_ (list : O) (argv : Nat → Wide) : Nat → Nat → St O S → Option O × St O S
  | 0, _, s => (some list, s)
  | k + 1, i, s => match W.str (argv i) s with
    | (none, s) => (none, s)
    | (some v, s) => argvLoop_ list argv k (i + 1) (W.setItem list i v s)
/-- make_sys_argv() (:4504-4521) -/
def makeArgv_ (argc : Int) (argv : Nat → Wide) (s : St O S) : Option O × St O S := match W.newList argc s with
  | (none, s) => (none, s)
  | (some list, s) => argvLoop_ W list argv argc.toNat 0 s
/-- The first `if` of PySys_SetArgvEx() (:4529-4533) -/
def atLeastOne_ (argc : Int) (argv : Option (Nat → Wide)) : Int × (Nat → Wide) := match argv with
  | none => (1, fun _ => [])
  | some a => if argc < 1 then (1, fun _ => []) else (argc, a)
/-- PySys_SetArgvEx() (:4523-4568); argv is `none` for NULL. -/
def setArgvEx_ (argc : Int) (argv : Option (Nat → Wide)) (updatepath : Int) (s : St O S) : End O S :=
  let fatal (t : String) (s : St O S) : End O S := .fatal (cs "PySys_SetArgvEx") (cs t) s
  let (argc, argv) := atLeastOne_ argc argv
  match makeArgv_ W argc argv s with
  | (none, s) => fatal "no mem for sys.argv" s
  | (some av, s) => let (r, s) := W.setObjectStr (cs "argv") av s
    if r ≠ 0 then fatal "can't assign sys.argv" s else
    if updatepath ≠ 0 then
      let (r, path0, s) := W.path0 ((List.range argc.toNat).map argv) s
      if r ≠ 0 then match path0 with
        | none => fatal "can't compute path0 from argv" s
        | some path0 => let (r, sysPath, s) := W.getAttr (cs "path") s
          if r < 0 then fatal "can't get sys.path" s else match sysPath with
          | none => .done s
          | some sysPath => let (r, s) := W.insert sysPath 0 path0 s
            if r < 0 then fatal "can't prepend path0 to sys.path" s else .done s
      else .done s
    else .done s
/-- PySys_SetArgv() (:4570-4577) -/
def setArgv_ (argc : Int) (argv : Option (Nat → Wide)) (s : St O S) : End O S := setArgvEx_ W argc argv (if W.isolated s.out = 0 then 1 else 0) s
end
end PyLean.CoreLibs.Sag
