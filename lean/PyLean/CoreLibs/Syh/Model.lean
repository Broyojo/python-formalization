import PyLean.CoreLibs.Cwx.Model

/-! The hooks of the module sys and the handled exception: breakpointhook(), displayhook(), excepthook(), exception(), exc_info(), unraisablehook(), exit(). Python/sysmodule.c:585-922, CPython 3.15.2, as it is written -/

namespace PyLean.CoreLibs.Syh
open PyLean.CoreLibs.Flp (T cs)
open PyLean.CoreLibs.Cwx (Err)

/-- What is outside. Each call can run Python code, so it gives a state; in `.error` is the exception that it sets. -/
structure World (O S : Type) where
  /-- PyErr_ExceptionMatches(PyExc_ImportError), of AttributeError, of UnicodeEncodeError: subclasses too -/
  isImportError : Err → Bool
  isAttributeError : Err → Bool
  isEncodeError : Err → Bool
  nothing : O
  newline : O
  /-- the str 'builtins' -/
  builtins : O
  /-- Py_IgnoreEnvironmentFlag is set, as by -E and -I; getenv(name): the bytes, `none` when it is not set -/
  ignoreEnv : S → Bool
  environ : List Nat → S → Option (List Nat)
  /-- PyUnicode_FromStringAndSize() -/
  str : List Nat → S → Except Err O × S
  /-- PyImport_Import(), PyObject_GetAttrString(), PyObject_Vectorcall() with the positional and the keyword arguments -/
  import_ : O → S → Except Err O × S
  getattr : O → List Nat → S → Except Err O × S
  call : O → List O → List (O × O) → S → Except Err O × S
  /-- PyErr_WarnFormat(PyExc_RuntimeWarning, 0, text with %s for these bytes) -/
  warn : T → List Nat → T → S → Except Err Unit × S
  /-- PyImport_GetModule('builtins'), `none` when it is not there -/
  module : S → Except Err (Option O) × S
  /-- PyObject_SetAttr(module, '_', value) -/
  setUnderscore : O → O → S → Except Err Unit × S
  /-- PySys_GetAttr('stdout'), entry sysattr-get -/
  stdout : S → Except Err O × S
  /-- PyFile_WriteObject(object, file, flags): repr(), or str() with Py_PRINT_RAW (true), and file.write() of it -/
  write : O → O → Bool → S → Except Err Unit × S
  /-- file.encoding; PyUnicode_AsUTF8() of it; repr(); PyUnicode_AsEncodedString(str, encoding, errors) -/
  encoding : O → S → Except Err O × S
  utf8 : O → S → Except Err (List Nat) × S
  repr : O → S → Except Err O × S
  encode : O → List Nat → T → S → Except Err O × S
  /-- PyObject_GetOptionalAttr(file, 'buffer'); buffer.write(bytes); PyUnicode_FromEncodedObject(bytes, encoding, errors) -/
  buffer : O → S → Except Err (Option O) × S
  callWrite : O → O → S → Except Err O × S
  decode : O → List Nat → T → S → Except Err O × S
  /-- PyErr_Display(NULL, value, traceback) -/
  display : O → O → S → S
  /-- _PyErr_StackItemToExcInfoTuple() of an exception or NULL, entry errors-state-handled -/
  infoTuple : Option O → S → Except Err O × S
  /-- _PyErr_WriteUnraisableDefaultHook(), entry errors-unraisable-default -/
  unraisable : O → S → Except Err O × S
  /-- PyErr_SetObject(PyExc_SystemExit, value), entry errors-state-set-object: the exception that is set -/
  setExit : O → S → Err × S

/-- strrchr(s, '.') : what is in front of the last dot and behind it -/
def lastDot : List Nat → Option (List Nat × List Nat)
  | [] => none
  | c :: l => match lastDot l with
    | some (a, b) => some (c :: a, b)
    | none => if c = 46 then some ([], l) else none
def ascii (s : String) : List Nat := s.toList.map Char.toNat

section
variable {O S : Type} (W : World O S)
abbrev R (O S : Type) := Except Err O × S
/-- Py_GETENV() (Python/initconfig.c:712-722) -/
def getenv_ (name : List Nat) (s : S) : Option (List Nat) := if W.ignoreEnv s = true then none else W.environ name s
/-- The label warn of sys_breakpointhook() (:655-668) -/
def warn_ (envar : List Nat) (s : S) : R O S := match W.warn (cs "Ignoring unimportable $PYTHONBREAKPOINT: \"") envar (cs "\"") s with
  | (.error e, s) => (.error e, s)
  | (.ok _, s) => (.ok W.nothing, s)
/-- sys_breakpointhook() (:585-669) without the copy of the value of the variable, which can find no memory -/
def breakpoint_ (args : List O) (kwargs : List (O × O)) (s : S) : R O S :=
  let go (envar : List Nat) : R O S :=
    let found (modulepath : O) (attrname : List Nat) (s : S) : R O S := match W.import_ modulepath s with
      | (.error e, s) => if W.isImportError e = true then warn_ W envar s else (.error e, s)
      | (.ok module, s) => match W.getattr module attrname s with
        | (.error e, s) => if W.isAttributeError e = true then warn_ W envar s else (.error e, s)
        | (.ok hook, s) => W.call hook args kwargs s
    match lastDot envar with
    | none => found W.builtins envar s
    | some (a, b) => if a ≠ [] then match W.str a s with
        | (.error e, s) => (.error e, s)
        | (.ok modulepath, s) => found modulepath b s
      else warn_ W envar s
  match getenv_ W (ascii "PYTHONBREAKPOINT") s with
  | none => go (ascii "pdb.set_trace")
  | some e => if e.length = 0 then go (ascii "pdb.set_trace") else if e = [48] then (.ok W.nothing, s) else go e
/-- sys_displayhook_unencodable() (:679-740): 0 or -1; `none`: a str that is NULL is given up. -/
def unencodable_ (outf o : O) (s : S) : Option (Except Err Unit × S) := match W.encoding outf s with
  | (.error e, s) => some (.error e, s)
  | (.ok enc, s) => match W.utf8 enc s with
    | (.error e, s) => some (.error e, s)
    | (.ok enc, s) => match W.repr o s with
      | (.error e, s) => some (.error e, s)
      | (.ok repr, s) => match W.encode repr enc (cs "backslashreplace") s with
        | (.error e, s) => some (.error e, s)
        | (.ok encoded, s) => match W.buffer outf s with
          | (.error e, s) => some (.error e, s)
          | (.ok (some buffer), s) => match W.callWrite buffer encoded s with
            | (.error e, s) => some (.error e, s)
            | (.ok _, s) => some (.ok (), s)
          | (.ok none, s) => match W.decode encoded enc (cs "strict") s with
            | (.error _, _) => none
            | (.ok escaped, s) => some (W.write escaped outf true s)
/-- sys_displayhook() (:742-812) -/
def displayhook_ [DecidableEq O] (o : O) (s : S) : Option (R O S) := match W.module s with
  | (.error e, s) => some (.error e, s)
  | (.ok none, s) => some (.error ("RuntimeError", cs "lost builtins module"), s)
  | (.ok (some builtins), s) =>
    if o = W.nothing then some (.ok W.nothing, s) else
    match W.setUnderscore builtins W.nothing s with
    | (.error e, s) => some (.error e, s)
    | (.ok _, s) => match W.stdout s with
      | (.error e, s) => some (.error e, s)
      | (.ok outf, s) =>
        if outf = W.nothing then some (.error ("RuntimeError", cs "lost sys.stdout"), s) else
        let last (s : S) : R O S := match W.write W.newline outf true s with
          | (.error e, s) => (.error e, s)
          | (.ok _, s) => match W.setUnderscore builtins o s with
            | (.error e, s) => (.error e, s)
            | (.ok _, s) => (.ok W.nothing, s)
        match W.write o outf false s with
        | (.ok _, s) => some (last s)
        | (.error e, s) => if W.isEncodeError e = true then match unencodable_ W outf o s with
            | none => none
            | some (.error e, s) => some (.error e, s)
            | some (.ok _, s) => some (last s)
          else some (.error e, s)
/-- sys_excepthook_impl() (:814-833) -/
def excepthook_ (_exctype value traceback : O) (s : S) : R O S := (.ok W.nothing, W.display value traceback s)
/-- _PyErr_GetTopmostException() (Python/errors.c:116-127) on exc_info, the innermost item first; `none` in it is NULL. -/
def topmost_ : List (Option O) → Option O
  | [] => none
  | [e] => e
  | none :: l => topmost_ l
  | some e :: _ => some e
/-- sys_exception_impl() (:836-855), sys_exc_info_impl() (:858-873) -/
def exception_ (stack : List (Option O)) (s : S) : R O S := match topmost_ stack with
  | some e => (.ok e, s)
  | none => (.ok W.nothing, s)
def excInfo_ (stack : List (Option O)) (s : S) : R O S := W.infoTuple (topmost_ stack) s
/-- sys_unraisablehook() (:876-898) -/
def unraisablehook_ (unraisable : O) (s : S) : R O S := W.unraisable unraisable s
/-- sys_exit_impl() (:901-922) with the default of its argument -/
def exit_ (status : Option O) (s : S) : R O S := let r := W.setExit (status.getD W.nothing) s; (.error r.1, r.2)
end
end PyLean.CoreLibs.Syh
