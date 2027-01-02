/-! Printing an exception and leaving with SystemExit, Python/pythonrun.c:601-1233, CPython 3.15.2, as it is written when NDEBUG is set and Py_DEBUG is not. Objects are of a type O, told apart by `=`; exceptions, classes, files and tracebacks are objects too. A text is the list of its code points; `none` is NULL. -/

namespace PyLean.CoreLibs.Pex

abbrev Str := List Nat
def u (s : String) : Str := s.toList.map Char.toNat
/-- What is written: a new str with this text, or an object -/
inductive Val (O : Type) | text (t : Str) | obj (o : O)
  deriving DecidableEq
structure St (O S : Type) where
  /-- the exception that is set in this thread -/
  exc : Option O
  /-- ctx.seen of the _PyErr_Display() that runs: the objects whose addresses are in the set; NULL -/
  seen : Option (List O)
  /-- _PyRuntime.signals.unhandled_keyboard_interrupt -/
  interrupted : Bool
  out : S
  deriving DecidableEq
/-- A call that works, or fails with an exception. writeString t f: PyFile_WriteString(t, f); write v f: PyFile_WriteObject(v, f, Py_PRINT_RAW); print v: PyObject_Print(v, stderr, Py_PRINT_RAW) to the stderr of C; setSys k v: _PySys_SetAttr(); audit: _PySys_Audit(tstate, "sys.excepthook", "OOOO", hook, type, exc, tb); flush f: _PyFile_Flush(); traceback tb h f: _PyTraceBack_Print(tb, h, f); enter t: _Py_EnterRecursiveCall(t); newSet: PySet_New(NULL); idOf v: PyLong_FromVoidPtr(); add v and contains v: PySet_Add() and PySet_Contains() with the address of v give no -1 -/
inductive Try (O : Type) | writeString (t : Str) (f : O) | write (v : Val O) (f : O) | print (v : O) | setSys (k : Str) (v : O) | audit (hook typ exc tb : O) | flush (f : O) | traceback (tb : O) (header : Str) (f : O) | enter (t : Str) | newSet | idOf (v : O) | add (v : O) | contains (v : O)
  deriving DecidableEq
/-- A call that gives an object or NULL. attr: PyObject_GetAttr(); hook: PyObject_Vectorcall(h, [type, exc, tb], 3, NULL); one: PyObject_CallOneArg(f, v); import_: PyImport_ImportModuleAttrString(module, name); qualname: PyType_GetQualName(); str: PyObject_Str() -/
inductive Call (O : Type) | attr (o : O) (k : Str) | hook (h typ exc tb : O) | one (f v : O) | import_ (module name : Str) | qualname (t : O) | str (o : O)
  deriving DecidableEq
/-- The answer of PySys_GetOptionalAttr() and PyObject_GetOptionalAttr(): a number below 0, 0, or 1 with the object -/
inductive Got (O : Type) | bad | missing | found (o : O)
  deriving DecidableEq
/-- sys k: PySys_GetOptionalAttr(k); attr o k: PyObject_GetOptionalAttr(o, k) -/
inductive Get (O : Type) | sys (k : Str) | attr (o : O) (k : Str)
  deriving DecidableEq
/-- What cannot fail and leaves the exception of the thread as it is. flushStdout and flushStderr: fflush() of the streams of C; cstderr t: fprintf(stderr, t); sysStderr t: PySys_WriteStderr(t); dump v: PyObject_Dump(v); setTraceback v tb: PyException_SetTraceback(v, tb) with a traceback; unraisable e t: PyErr_FormatUnraisable(t) for the exception e; leave: _Py_LeaveRecursiveCall() -/
inductive Eff (O : Type) | flushStdout | flushStderr | cstderr (t : Str) | sysStderr (t : Str) | dump (v : Option O) | setTraceback (v tb : O) | unraisable (e : Option O) (t : Str) | leave
  deriving DecidableEq
inductive Cls | keyboardInterrupt | systemExit | runtimeError | memoryError
  deriving DecidableEq

structure World (O S : Type) where
  try_ : Try O → St O S → Bool × St O S
  call : Call O → St O S → Option O × St O S
  look : Get O → St O S → Got O × St O S
  eff : Eff O → S → S
  /-- PyUnicode_FromFormat("%S", v), a part of a longer text: the text of str(v) -/
  strOf : Val O → St O S → Option Str × St O S
  /-- None -/
  none_ : O
  /-- The value of an int, of a subclass and bool too: PyLong_Check() -/
  intOf : O → Option Int
  /-- The text of a str, of a subclass too: PyUnicode_Check() -/
  textOf : O → Option Str
  /-- PyExceptionInstance_Check(), PyTraceBack_Check() -/
  isExc : O → Bool
  isTb : O → Bool
  /-- PyErr_GivenExceptionMatches() for an exception of the builtins -/
  isA : Cls → O → Bool
  /-- Py_TYPE(), and its tp_name -/
  typeOf : O → S → O
  nameOf : O → S → Str
  callable : O → S → Bool
  /-- The fields of an exception: traceback, cause, context, suppress_context -/
  tb : O → S → Option O
  cause : O → S → Option O
  context : O → S → Option O
  suppress : O → S → Bool
  /-- _Py_GetConfig()->inspect -/
  inspect : S → Bool

section
variable {O S : Type} [DecidableEq O] (W : World O S)
def St.clear (s : St O S) : St O S := { s with exc := none }
def does (e : Eff O) (s : St O S) : St O S := { s with out := W.eff e s.out }
/-- After a call whose failure is not told: PyErr_Clear() -/
def quiet (c : Bool × St O S) : St O S := match c with | (true, s) => s | (false, s) => s.clear
/-- (int) of a long long -/
def toInt (i : Int) : Int := (i + 2 ^ 31) % 2 ^ 32 - 2 ^ 31
/-- parse_exit_code() (:601-622): the answer, and *exitcode_p when it is written -/
def parse_ (code : O) (s : St O S) : (Int × Option Int) × St O S := match W.intOf code with
  | some i => if i < -2 ^ 63 ∨ 2 ^ 63 ≤ i then ((1, some (-1)), s.clear) else if toInt i = -1 ∧ s.exc ≠ none then ((1, some (-1)), s.clear) else ((1, some (toInt i)), s)
  | none => if code = W.none_ then ((1, some 0), s) else ((0, none), s)
/-- _Py_HandleSystemExitAndKeyboardInterrupt() from sys.stderr on (:661-682): v is written -/
def show_ (v : O) (s : St O S) : (Int × Option Int) × St O S :=
  let toC (s : St O S) : St O S := does W .flushStderr (quiet (W.try_ (.print v) s))
  let s := match W.look (.sys (u "stderr")) s with
    | (.bad, s) => s.clear
    | (.missing, s) => toC s
    | (.found f, s) => if f = W.none_ then toC s else quiet (W.try_ (.write (.obj v) f) s)
  ((1, some 1), does W (.sysStderr (u "\n")) s)
/-- _Py_HandleSystemExitAndKeyboardInterrupt() (:625-683): the answer, and *exitcode_p when it is written -/
def handle_ (s : St O S) : (Int × Option Int) × St O S := match s.exc with
  | none => ((0, none), s)
  | some e =>
    if W.isA .keyboardInterrupt e then ((0, none), { s with interrupted := true }) else
    if W.inspect s.out then ((0, none), s) else
    if W.isA .systemExit e = false then ((0, none), s) else
    match W.call (.attr e (u "code")) (does W .flushStdout s).clear with
    | (none, s) => show_ W e s.clear
    | (some c, s) => let p := parse_ W c s; if p.1.1 ≠ 0 then p else show_ W c p.2
/-- How a function ends: it comes back, or Py_Exit() ends the process with this number; null: it would print the exception NULL -/
inductive End | returns | exits (code : Option Int) | null
  deriving DecidableEq
/-- handle_system_exit() (:687-693) -/
def exit_ (s : St O S) : End × St O S := let h := handle_ W s; if h.1.1 ≠ 0 then (.exits h.1.2, h.2) else (.returns, h.2)

/-! ### The printing in C, when the module traceback does not do it; f is ctx->file -/
/-- print_exception_invalid_type() (:796-812) -/
def invalid_ (f v : O) (s : St O S) : Int × St O S := match W.try_ (.writeString (u "TypeError: print_exception(): Exception expected for value, ") f) s with
  | (false, s) => (-1, s)
  | (true, s) => match W.try_ (.writeString (W.nameOf v s.out) f) s with
    | (false, s) => (-1, s)
    | (true, s) => match W.try_ (.writeString (u " found\n") f) s with
      | (false, s) => (-1, s)
      | (true, s) => (0, s)
/-- print_exception_traceback() (:815-827) -/
def traceback_ (f v : O) (s : St O S) : Int × St O S := match W.tb v s.out with
  | none => (0, s)
  | some t => if t = W.none_ then (0, s) else match W.try_ (.traceback t (u "Traceback (most recent call last):\n") f) s with
    | (false, s) => (-1, s)
    | (true, s) => (0, s)
/-- print_exception_file_and_line() (:830-877) -/
def fileLine_ (f v : O) (s : St O S) : Int × St O S := match W.look (.attr v (u "print_file_and_line")) s with
  | (.bad, s) => (0, s.clear)
  | (.missing, s) => (0, s)
  | (.found _, s) => match W.call (.attr v (u "filename")) s with
    | (none, s) => (-1, s)
    | (some n, s) => match W.strOf (if n = W.none_ then .text (u "<string>") else .obj n) s with
      | (none, s) => (-1, s)
      | (some t, s) => match W.try_ (.write (.text (u "  File \"" ++ t ++ u "\", line 0\n")) f) s with
        | (false, s) => (-1, s)
        | (true, s) => (0, s)
/-- The name of the module in front of the name of the class (:896-923) -/
def module_ (f typ : O) (s : St O S) : Int × St O S :=
  let unknown (s : St O S) : Int × St O S := match W.try_ (.writeString (u "<unknown>.") f) s.clear with | (false, s) => (-1, s) | (true, s) => (0, s)
  match W.call (.attr typ (u "__module__")) s with
  | (none, s) => unknown s
  | (some m, s) => match W.textOf m with
    | none => unknown s
    | some t => if t = u "builtins" ∨ t = u "__main__" then (0, s) else match W.try_ (.write (.obj m) f) s with
      | (false, s) => (-1, s)
      | (true, s) => match W.try_ (.writeString (u ".") f) s with | (false, s) => (-1, s) | (true, s) => (0, s)
/-- The name of the class (:925-938) -/
def qualname_ (f typ : O) (s : St O S) : Int × St O S := match W.call (.qualname typ) s with
  | (some q, s) => if W.textOf q = none then unknown s else (match W.try_ (.write (.obj q) f) s with | (false, s) => (-1, s) | (true, s) => (0, s))
  | (none, s) => unknown s
where unknown (s : St O S) : Int × St O S := match W.try_ (.writeString (u "<unknown>") f) s.clear with | (false, s) => (-1, s) | (true, s) => (0, s)
/-- ": " and the text of the exception (:940-964) -/
def says_ (f v : O) (s : St O S) : Int × St O S := if v = W.none_ then (0, s) else match W.call (.str v) s with
  | (none, s) => (match W.try_ (.writeString (u ": <exception str() failed>") f) s.clear with | (false, s) => (-1, s) | (true, s) => (0, s))
  | (some x, s) =>
    let text (s : St O S) : Int × St O S := match W.try_ (.write (.obj x) f) s with | (false, s) => (-1, s) | (true, s) => (0, s)
    if W.textOf x = some [] then text s else match W.try_ (.writeString (u ": ") f) s with
      | (false, s) => (-1, s)
      | (true, s) => text s
/-- print_exception_message() (:881-965) -/
def message_ (f typ v : O) (s : St O S) : Int × St O S := if W.isA .memoryError v then (-1, s) else
  let a := module_ W f typ s
  if a.1 < 0 then a else let b := qualname_ W f typ a.2
  if b.1 < 0 then b else says_ W f v b.2
/-- print_exception() (:968-1001) -/
def print_ (f v : O) (s : St O S) : Int × St O S := if W.isExc v = false then invalid_ W f v s else
  let a := traceback_ W f v (does W .flushStdout s)
  if a.1 < 0 then (-1, a.2) else let b := fileLine_ W f v a.2
  if b.1 < 0 then (-1, b.2) else let c := message_ W f (W.typeOf v a.2.out) v b.2
  if c.1 < 0 then (-1, c.2) else match W.try_ (.writeString (u "\n") f) c.2 with
    | (false, s) => (-1, s)
    | (true, s) => (0, s)
/-- The function print_exception_recursive() that the functions below call, for a file and a value -/
abbrev Rec (O S : Type) := O → O → St O S → Int × St O S
/-- print_chained() (:1015-1038); tag is not used -/
def chained_ (rec : Rec O S) (f v : O) (message _tag : Str) (s : St O S) : Int × St O S := match W.try_ (.enter (u " in print_chained")) s with
  | (false, s) => (-1, s)
  | (true, s) =>
    let r := rec f v s
    let s := does W .leave r.2
    if r.1 < 0 then (-1, s) else match W.try_ (.writeString (u "\n") f) s with
      | (false, s) => (-1, s)
      | (true, s) => match W.try_ (.writeString message f) s with
        | (false, s) => (-1, s)
        | (true, s) => match W.try_ (.writeString (u "\n") f) s with
          | (false, s) => (-1, s)
          | (true, s) => (0, s)
/-- print_exception_seen_lookup() (:1047-1068) -/
def seen_ (v : O) (s : St O S) : Bool × St O S := match W.try_ (.idOf v) s with
  | (false, s) => (true, s.clear)
  | (true, s) => match W.try_ (.contains v) s with
    | (false, s) => (true, s.clear)
    | (true, s) => (decide (v ∈ s.seen.getD []), s)
/-- print_exception_cause_and_context() (:1071-1108) -/
def causeContext_ (rec : Rec O S) (f v : O) (s : St O S) : Int × St O S := match W.try_ (.idOf v) s with
  | (false, s) => (0, s.clear)
  | (true, s) => match W.try_ (.add v) s with
    | (false, s) => (0, s.clear)
    | (true, s) =>
      let s := { s with seen := s.seen.map (v :: ·) }
      if W.isExc v = false then (0, s) else match W.cause v s.out with
      | some c => let k := seen_ W c s; if k.1 then (0, k.2) else chained_ W rec f c (u "The above exception was the direct cause of the following exception:\n") (u "cause") k.2
      | none => if W.suppress v s.out then (0, s) else match W.context v s.out with
        | some c => let k := seen_ W c s; if k.1 then (0, k.2) else chained_ W rec f c (u "During handling of the above exception, another exception occurred:\n") (u "context") k.2
        | none => (0, s)
/-- print_exception_recursive() (:1111-1132), one call of it -/
def recursive_ (rec : Rec O S) (f v : O) (s : St O S) : Int × St O S := match W.try_ (.enter (u " in print_exception_recursive")) s with
  | (false, s) => (-1, s)
  | (true, s) =>
    let a := if s.seen ≠ none then causeContext_ W rec f v s else (0, s)
    let b := if a.1 < 0 then a else print_ W f v a.2
    (if b.1 < 0 then -1 else 0, does W .leave b.2)
/-- print_exception_recursive() with the calls of itself; `deep` is what the call gives that is n + 1 calls inside the first. -/
def run_ (deep : Rec O S) : Nat → Rec O S
  | 0 => deep
  | n + 1 => recursive_ W (run_ deep n)

/-! ### The display -/
/-- _PyErr_Display() from `fallback` on (:1167-1197) -/
def fallback_ (rec : Rec O S) (f v : O) (s : St O S) : St O S :=
  let old := s.seen
  let s := match W.try_ .newSet s.clear with | (true, s) => { s with seen := some [] } | (false, s) => { s.clear with seen := none }
  let r := rec f v s
  let s := if r.1 < 0 then does W (.cstderr (u "lost sys.stderr\n")) (does W (.dump (some v)) r.2.clear) else r.2
  quiet (W.try_ (.flush f) { s with seen := old })
/-- _PyErr_Display() (:1135-1198); `unused` is not used -/
def display_ (rec : Rec O S) (f : O) (_unused : Option O) (v : O) (tb : Option O) (s : St O S) : St O S :=
  let s := match tb with
    | some t => if W.isExc v = true ∧ W.isTb t = true ∧ W.tb v s.out = none then does W (.setTraceback v t) s else s
    | none => s
  match W.call (.import_ (u "traceback") (u "_print_exception_bltin")) s with
  | (none, s) => fallback_ W rec f v s
  | (some p, s) => if W.callable p s.out = false then fallback_ W rec f v s else match W.call (.one p v) s with
    | (none, s) => fallback_ W rec f v s
    | (some _, s) => s
/-- PyErr_Display() (:1201-1223) -/
def pyDisplay_ (rec : Rec O S) (_unused : Option O) (v : O) (tb : Option O) (s : St O S) : St O S :=
  let lost (s : St O S) : St O S := does W (.cstderr (u "lost sys.stderr\n")) (does W (.dump (some v)) s)
  match W.look (.sys (u "stderr")) s with
  | (.bad, s) => does W (.dump s.exc) (lost s.clear)
  | (.missing, s) => lost s
  | (.found f, s) => if f = W.none_ then s else display_ W rec f none v tb s
/-- _PyErr_DisplayException() (:1225-1228) -/
def displayExc_ (rec : Rec O S) (f v : O) (s : St O S) : St O S := display_ W rec f none v none s
/-- PyErr_DisplayException() (:1230-1233) -/
def pyDisplayExc_ (rec : Rec O S) (v : O) (s : St O S) : St O S := pyDisplay_ W rec none v none s

/-! ### PyErr_Print() -/
/-- sys.last_exc and the older names (:712-727) -/
def last_ (typ e tb : O) (s : St O S) : St O S :=
  [(u "last_exc", e), (u "last_type", typ), (u "last_value", e), (u "last_traceback", tb)].foldl (fun s p => quiet (W.try_ (.setSys p.1 p.2) s)) s
/-- From `if (hook)` on (:739-761) -/
def hooked_ (rec : Rec O S) (hook : Option O) (typ e tb : O) (s : St O S) : End × St O S := match hook with
  | none => (.returns, pyDisplayExc_ W rec e (does W (.sysStderr (u "sys.excepthook is missing\n")) s))
  | some h => match W.call (.hook h typ e tb) s with
    | (some _, s) => (.returns, s)
    | (none, s) => match exit_ W s with
      | (.returns, s) => (match s.exc with
        | none => (.null, s)
        | some e2 => (.returns, pyDisplayExc_ W rec e (does W (.sysStderr (u "\nOriginal exception was:\n")) (pyDisplayExc_ W rec e2 (does W (.sysStderr (u "Error in sys.excepthook:\n")) (does W .flushStdout s.clear))))))
      | r => r
/-- _PyErr_PrintEx() (:697-768), for the thread that runs -/
def printEx_ (rec : Rec O S) (setLast : Int) (s : St O S) : End × St O S := match exit_ W s with
  | (.returns, s) => (match s.exc with
    | none => (.returns, s)
    | some e =>
      let typ := W.typeOf e s.out
      let tb := (W.tb e s.out).getD W.none_
      let s := if setLast ≠ 0 then last_ W typ e tb s.clear else s.clear
      let (hook, s) : Option O × St O S := match W.look (.sys (u "excepthook")) s with | (.bad, s) => (none, s.clear) | (.missing, s) => (none, s) | (.found h, s) => (some h, s)
      match W.try_ (.audit (hook.getD W.none_) typ e tb) s with
      | (true, s) => hooked_ W rec hook typ e tb s
      | (false, s) => if s.exc.any (W.isA .runtimeError) then (.returns, s.clear) else hooked_ W rec hook typ e tb (does W (.unraisable s.exc (u "Exception ignored in audit hook")) s.clear))
  | r => r
/-- PyErr_PrintEx() (:777-781) -/
def pyPrintEx_ (rec : Rec O S) (setLast : Int) (s : St O S) : End × St O S := printEx_ W rec setLast s
/-- _PyErr_Print() (:771-774) -/
def print1_ (rec : Rec O S) (s : St O S) : End × St O S := printEx_ W rec 1 s
/-- PyErr_Print() (:784-787) -/
def pyPrint_ (rec : Rec O S) (s : St O S) : End × St O S := pyPrintEx_ W rec 1 s
end
end PyLean.CoreLibs.Pex
