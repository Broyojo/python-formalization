import PyLean.CoreLibs.Flp.Model
import PyLean.UnicodeObj.CodecsPyModel

/-! What a module object keeps from its definition, Objects/moduleobject.c (:62-78, 274-321, 704-813, 839-873, 977-1111, 1548-1569), CPython 3.15.2, as it is written -/

namespace PyLean.CoreLibs.Mdf

open PyLean.CoreLibs.Flp (Exc T cs)
export PyLean.UnicodeObj.CodecsPy (cutUtf8)
def int (n : Int) : T := cs (toString n)

/-- An exception, or one with another as its `__cause__` and `__context__` -/
inductive Err (O : Type) | plain (e : Exc O) | caused (e cause : Exc O)
  deriving DecidableEq
/-- PyModuleObject: state holds the bytes at md_state, `none` for NULL; name is md_name. A function or a definition is an object. -/
structure Mod (O : Type) where
  dict : Option (List (O × O))
  state : Option (List Nat)
  size : Int
  clear : Option O
  exec : Option O
  tokenIsDef : Bool
  token : Option O
  name : Option T
  deriving DecidableEq
/-- PyMethodDef: ml_name, ml_flags and the entry itself -/
structure Meth (O : Type) where
  name : T
  flags : Nat
  entry : O
/-- What _PySlotIterator_Next() gives for the slots of a definition: Py_slot_invalid with an exception, a Py_mod_exec slot, another one -/
inductive Slot (O : Type) | invalid (e : Exc O) | exec (f : O) | other
structure St (O S : Type) where
  mods : O → Mod O
  out : S
abbrev Res (O S α : Type) := Except (Err O) α × St O S
/-- A call of the outside: each can raise and can change the state. -/
abbrev Op (O S α : Type) := St O S → Except (Exc O) α × St O S

structure World (O S : Type) where
  none : O
  isModule : O → Bool
  isStr : O → Bool
  text : O → T
  /-- the class as %T gives it -/
  typeName : O → T
  /-- m_methods and m_slots of a definition -/
  methods : O → Option O
  slots : O → Option (List (Slot O))
  repr : O → Op O S T
  /-- the call of a Py_mod_exec function or of m_clear with a module: the number that it returns, and the exception that is set then -/
  call : O → O → St O S → (Int × Option (Exc O)) × St O S
  /-- PyErr_FormatUnraisable() with an exception and a text -/
  unraisable : Exc O → T → St O S → St O S
  /-- PyModule_GetNameObject(), _PyModule_GetFilenameObject() -/
  nameObject : O → Op O S O
  filenameObject : O → Op O S O
  /-- PyCFunction_NewEx(entry, self, module), PyObject_SetAttrString() -/
  newFunction : Meth O → O → O → Op O S O
  setAttr : O → T → O → Op O S Unit
  /-- PyErr_WarnFormat(PyExc_RuntimeWarning, 1, text) -/
  warn : T → Op O S Unit
  /-- PyUnicode_AsUTF8AndSize(), of a str -/
  utf8 : O → Except (Exc O) (List Nat)

variable {O S : Type} [DecidableEq O]
def lift {α : Type} (r : Except (Exc O) α × St O S) : Res O S α := match r with | (.error e, s) => (.error (.plain e), s) | (.ok a, s) => (.ok a, s)
def raise {α : Type} (cls : String) (t : T) (s : St O S) : Res O S α := (.error (.plain (.msg cls t)), s)
def St.on (s : St O S) (m : O) (g : Mod O → Mod O) : St O S := { s with mods := fun x => if x = m then g (s.mods m) else s.mods x }

section
variable (W : World O S)
/-- _PyModule_IsExtension() (:62-78) -/
def isExtension_ (m : O) (s : St O S) : Bool :=
  if W.isModule m = false then false else
  if (s.mods m).exec ≠ none then true else
  if (s.mods m).tokenIsDef = true then (match (s.mods m).token with | none => false | some d => decide (W.methods d ≠ none)) else false
/-- PyErr_Format(PyExc_TypeError, "expected module, got %T", m) -/
def noModule_ (m : O) : Exc O := .msg "TypeError" (cs "expected module, got " ++ W.typeName m)
def badArgument_ : Exc O := .msg "TypeError" (cs "bad argument type for built-in operation")
/-- PyModule_GetStateSize() (:839-850): what stands in *size_p, and the exception of -1 -/
def getStateSize_ (m : O) (s : St O S) : Int × Option (Exc O) := if W.isModule m = false then (-1, some (noModule_ W m)) else ((s.mods m).size, none)
/-- PyModule_GetToken_DuringGC(), PyModule_GetToken() (:852-873): what stands in *token_p, the return value, the exception -/
def getTokenGC_ (m : O) (s : St O S) : Option O × Int × Option (Exc O) := if W.isModule m = false then (none, -1, none) else ((s.mods m).token, 0, none)
def getToken_ (m : O) (s : St O S) : Option O × Int × Option (Exc O) := if W.isModule m = false then (none, -1, some (noModule_ W m)) else ((s.mods m).token, 0, none)
/-- _PyModule_GetDefOrNull() (Include/internal/pycore_moduleobject.h:48-54) -/
def defOf_ (m : O) (s : St O S) : Option O := if (s.mods m).tokenIsDef = true then (s.mods m).token else none
/-- PyModule_GetDef() (:1012-1020), PyModule_GetState_DuringGC(), PyModule_GetState() (:1022-1039): NULL is `none`. -/
def getDef_ (m : O) (s : St O S) : Option O × Option (Exc O) := if W.isModule m = false then (none, some badArgument_) else (defOf_ m s, none)
def getStateGC_ (m : O) (s : St O S) : Option (List Nat) := if W.isModule m = false then none else (s.mods m).state
def getState_ (m : O) (s : St O S) : Option (List Nat) × Option (Exc O) := if W.isModule m = false then (none, some badArgument_) else ((s.mods m).state, none)

/-- run_exec_func() (:704-725) -/
def runExec_ (m f : O) (s : St O S) : Res O S Unit := match W.call f m s with
  | ((ret, exc), s) =>
    if ret ≠ 0 then match exc with
      | some e => (.error (.plain e), s)
      | none => match W.repr m s with
        | (.error e, s) => (.error (.plain e), s)
        | (.ok t, s) => raise "SystemError" (cs "execution of " ++ t ++ cs " failed without setting an exception") s
    else match exc with
      | none => (.ok (), s)
      | some e => match W.repr m s with
        | (.error e', s) => (.error (.caused e' e), s)
        | (.ok t, s) => (.error (.caused (.msg "SystemError" (cs "execution of module " ++ t ++ cs " raised unreported exception")) e), s)
/-- alloc_state() (:727-749) -/
def allocState_ (m : O) (s : St O S) : Res O S Unit :=
  if W.isModule m = false then (.error (.plain (noModule_ W m)), s) else
  if (s.mods m).size ≥ 0 then
    if (s.mods m).state = none then (.ok (), s.on m fun r => { r with state := some (List.replicate r.size.toNat 0) }) else (.ok (), s)
  else (.ok (), s)
/-- PyModule_ExecDef() (:770-799) -/
def execLoop_ (m : O) : List (Slot O) → St O S → Res O S Unit
  | [], s => (.ok (), s)
  | .invalid e :: _, s => (.error (.plain e), s)
  | .exec f :: l, s => match runExec_ W m f s with
    | (.error e, s) => (.error e, s)
    | (.ok (), s) => execLoop_ m l s
  | .other :: l, s => execLoop_ m l s
def execDef_ (m d : O) (s : St O S) : Res O S Unit := match allocState_ W m s with
  | (.error e, s) => (.error e, s)
  | (.ok (), s) => match W.slots d with
    | none => (.ok (), s)
    | some l => execLoop_ W m l s
/-- PyModule_Exec() (:751-768) -/
def exec_ (m : O) (s : St O S) : Res O S Unit := match allocState_ W m s with
  | (.error e, s) => (.error e, s)
  | (.ok (), s) => match (s.mods m).exec with
    | some f => runExec_ W m f s
    | none => match defOf_ m s with
      | some d => execDef_ W m d s
      | none => (.ok (), s)

/-- check_api_version() (:274-292): PYTHON_API_VERSION is 1013 and PYTHON_ABI_VERSION 3. The answer 0 is an exception. -/
def checkApi_ (name : T) (version : Int) (s : St O S) : Res O S Unit :=
  if version ≠ 1013 ∧ version ≠ 3 then
    lift (W.warn (cs "Python C API version mismatch for module " ++ cutUtf8 100 name ++ cs ": This Python has API version " ++ int 1013 ++ cs ", module " ++ cutUtf8 100 name ++ cs " has version " ++ int version ++ cs ".") s)
  else (.ok (), s)
/-- _add_methods_to_object() (:294-321); METH_CLASS is 0x10, METH_STATIC 0x20. -/
def addMethods_ (m name : O) : List (Meth O) → St O S → Res O S Unit
  | [], s => (.ok (), s)
  | d :: l, s =>
    if d.flags &&& 0x10 ≠ 0 ∨ d.flags &&& 0x20 ≠ 0 then raise "ValueError" (cs "module functions cannot set METH_CLASS or METH_STATIC") s else
    match W.newFunction d m name s with
    | (.error e, s) => (.error (.plain e), s)
    | (.ok f, s) => match W.setAttr m d.name f s with
      | (.error e, s) => (.error (.plain e), s)
      | (.ok (), s) => addMethods_ m name l s
/-- PyModule_AddFunctions() (:801-813) -/
def addFunctions_ (m : O) (l : List (Meth O)) (s : St O S) : Res O S Unit := match W.nameObject m s with
  | (.error e, s) => (.error (.plain e), s)
  | (.ok name, s) => addMethods_ W m name l s

/-- strcpy(): the bytes up to the first NUL, and the NUL -/
def strcpy_ : List Nat → List Nat
  | [] => [0]
  | 0 :: _ => [0]
  | b :: l => b :: strcpy_ l
/-- _PyModule_GetFilenameUTF8() (:977-1010): the size, and what was written to the buffer -/
def filename_ (m : O) (maxlen : Int) (s : St O S) : Res O S (Int × List Nat) := match W.filenameObject m s with
  | (.error e, s) => (.error (.plain e), s)
  | (.ok o, s) =>
    if o = W.none then (.ok (0, [0]), s) else match W.utf8 o with
    | .error e => (.error (.plain e), s)
    | .ok b => if (b.length : Int) > maxlen then raise "ValueError" (cs "__file__ too long") s else (.ok (b.length, strcpy_ b), s)

/-- PyUnicode_READ_CHAR(key, i): the NUL behind the end is there too. -/
def char_ (key : O) (i : Nat) : Char := (W.text key).getD i '\x00'
/-- One of the two loops of _PyModule_ClearDict(): the entries, the keys that got None, in their order, and what is written to stderr -/
def clearLoop_ (verbose : Int) (mark : String) (p : O → Bool) : List (O × O) → List (O × O) × List O × List T
  | [] => ([], [], [])
  | (k, v) :: l =>
    let r := clearLoop_ verbose mark p l
    if v ≠ W.none ∧ W.isStr k = true then
      if p k = true then ((k, W.none) :: r.1, k :: r.2.1, (if verbose > 1 then (match W.utf8 k with | .ok _ => [cs mark ++ W.text k ++ cs "\n"] | .error _ => []) else []) ++ r.2.2)
      else ((k, v) :: r.1, r.2)
    else ((k, v) :: r.1, r.2)
/-- _PyModule_ClearDict() (:1049-1111) -/
def clearDict_ (verbose : Int) (d : List (O × O)) : List (O × O) × List O × List T :=
  let a := clearLoop_ W verbose "#   clear[1] " (fun k => decide (char_ W k 0 = '_' ∧ char_ W k 1 ≠ '_')) d
  let b := clearLoop_ W verbose "#   clear[2] " (fun k => decide (char_ W k 0 ≠ '_' ∨ W.text k ≠ cs "__builtins__")) a.1
  (b.1, a.2.1 ++ b.2.1, a.2.2 ++ b.2.2)
/-- _PyModule_Clear() (:1041-1047) -/
def clear_ (verbose : Int) (m : O) (s : St O S) : (List O × List T) × St O S := match (s.mods m).dict with
  | none => (([], []), s)
  | some d => ((clearDict_ W verbose d).2, s.on m fun r => { r with dict := some (clearDict_ W verbose d).1 })
/-- module_clear() (:1548-1569) -/
def tpClear_ (m : O) (s : St O S) : Int × St O S :=
  let drop (s : St O S) : Int × St O S := (0, s.on m fun r => { r with dict := none })
  match (s.mods m).clear with
  | none => drop s
  | some f =>
    if (s.mods m).size ≤ 0 ∨ (s.mods m).state ≠ none then
      match W.call f m s with
      | ((res, exc), s) =>
        let s := match exc with
          | none => s
          | some e => W.unraisable e (cs "Exception ignored in m_clear of module" ++ (match (s.mods m).name with | none => [] | some n => ' ' :: n)) s
        if res ≠ 0 then (res, s) else drop s
    else drop s
end
end PyLean.CoreLibs.Mdf
