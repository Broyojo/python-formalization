import PyLean.TypeObj.ExcGroup
import PyLean.TypeObj.ExcOs
import PyLean.TypeObj.ExcUnicode
import PyLean.UnicodeObj.CodecUtf8

/-!
The C entry points of `Objects/exceptions.c` (CPython 3.15.2) that build their arguments from C
values before calling a class, and the start-up code that fills the interpreter state and the
`builtins` namespace:

* `_PyExc_CreateExceptionGroup`, `:1009-1023`: `PyUnicode_FromString(msg_str)`, then
  `BaseExceptionGroup(msg, excs)`;
* `PyUnicodeDecodeError_Create`, `:3930-3937`, and `_PyUnicodeTranslateError_Create`,
  `:4036-4043`: `PyObject_CallFunction(cls, "sy#nns", ...)` and `(cls, "Onns", ...)`, whose
  arguments `Py_BuildValue` builds one by one (`_Py_VaBuildStack`, `Python/modsupport.c:553-598`,
  and `do_mkstack`, `:224-254`); after the first failure `do_ignore` (`:124-146`) still builds
  every remaining value and discards it, the first exception is the result, and the class is not
  reached;
* `_PyExc_InitState`, `:4531-4587`: the `errnomap` dict that `OSError_new` consults;
* `create_exception_group_class`, `:1767-1783`, and `_PyBuiltins_AddExceptions`, `:4591-4626`.

C strings are byte lists: a `const char *` argument is the buffer it points into, and the string
it denotes is the part before the first NUL (`strlen`). `NULL` is `none`. The buffer behind
`y#` must hold at least `length` bytes when `length >= 0` (documented precondition of the format);
then `take` is exact.
-/

namespace PyLean.TypeObj

/-! ## C strings -/

/-- The string a `const char *` denotes: the bytes before the first NUL (`strlen`). -/
def cStrBytes (buf : List Nat) : List Nat := buf.takeWhile (· != 0)

/-- The strict UTF-8 loop of `unicode_decode_utf8`, `Objects/unicodeobject.c:5310-5399` with
`unicode_decode_utf8_impl`, `:5187-5306`, over the `utf8_decode` step
(`UnicodeObj.utf8Step`, `Objects/stringlib/codecs.h:22-252`): the characters until the first
malformed sequence, which is `(start, end, reason)` as `make_decode_exception` receives them.
`len` is the length of the whole input. It is `utf8StrictLoop` of `AbstractCApi.lean`, restated
here below the import of the call machinery; `ExcPropsCreate` proves the two equal. -/
def excUtf8Loop (len : Nat) : Nat → Nat → List Nat → List Char →
    Option (Except (Nat × Nat × String) (List Char))
  | 0, _, _, _ => none
  | _ + 1, _, [], out => some (.ok out)
  | fuel + 1, pos, rest@(_ :: _), out =>
    match UnicodeObj.utf8Step rest with
    | .char c n => excUtf8Loop len fuel (pos + n) (rest.drop n) (out ++ [Char.ofNat c])
    | .stop => some (.error (pos, len, "unexpected end of data"))
    | .err 1 => some (.error (pos, pos + 1, "invalid start byte"))
    | .err code => some (.error (pos, pos + code - 1, "invalid continuation byte"))

/-- `PyUnicode_DecodeUTF8Stateful(u, size, NULL, NULL)`, `Objects/unicodeobject.c:5444-5453`,
which is `unicode_decode_utf8` (`:5310-5399`) with `_Py_ERROR_STRICT`: strict UTF-8. A malformed
sequence reaches `unicode_decode_call_errorhandler_writer` (`:4432`, called at `:5280`), whose
`make_decode_exception` (`:4279-4302`) calls
`PyUnicodeDecodeError_Create("utf-8", u, size, start, end, reason)`, and the `strict` handler
raises that object. Scope: the built-in `strict` handler; a program that replaces it with
`codecs.register_error('strict', h)` is out of scope. -/
def excDecodeUtf8 (rt : Rt) (u : List Nat) : M Val :=
  match excUtf8Loop u.length (u.length + 1) 0 u [] with
  | none => raise .fuel
  | some (.ok cs) => pure (.str (String.ofList cs))
  | some (.error (s, e, r)) => do
    let x ← pyUnicodeDecodeErrorCreate rt "utf-8" u s e r
    let w ← getW
    raise (.exc (typeOf w x) "" (some x))

/-! ## `Py_BuildValue` formats -/

/-- `do_mkvalue` for `s` without `#`, `Python/modsupport.c:388-417`: `NULL` is `None`; otherwise
`strlen`, the `OverflowError` past `PY_SSIZE_T_MAX`, and `PyUnicode_FromStringAndSize(str, n)`
(`Objects/unicodeobject.c:2024-2040`, which decodes when `str` is not `NULL`). -/
def mkValueS (rt : Rt) : Option (List Nat) → M Val
  | none => pure .none
  | some buf =>
    let u := cStrBytes buf
    if (u.length : Int) > PyLean.ssizeMax then overflowErr "string too long for Python string"
    else excDecodeUtf8 rt u

/-- `do_mkvalue` for `y#`, `Python/modsupport.c:419-446`: `NULL` is `None`; a negative length
means `strlen` (with its `OverflowError`); then `PyBytes_FromStringAndSize(str, n)`, a new bytes
object of exactly those bytes, NULs included. -/
def mkValueYHash : Option (List Nat) → Int → M Val
  | none, _ => pure .none
  | some buf, n =>
    if n < 0 then
      let u := cStrBytes buf
      if (u.length : Int) > PyLean.ssizeMax then overflowErr "string too long for Python bytes"
      else alloc B.bytes (.bytes u)
    else alloc B.bytes (.bytes (buf.take n.toNat))

/-- `do_mkvalue` for `O`, `Python/modsupport.c:448-477`: the object itself (a new reference);
`NULL` with no exception pending is the `SystemError`. (`NULL` with an exception already pending
passes that exception on, `:464-474`; the callers of these creators have none pending.) -/
def mkValueO : Option Val → M Val
  | some v => pure v
  | none => systemErr "NULL object passed to Py_BuildValue"

/-! ## `do_mkstack` and `do_ignore` -/

/-- `do_ignore(p_format, p_va, endchar, n)`, `Python/modsupport.c:124-146`, over the remaining
format codes after the first failure `e`: for each code, the raised exception is taken out
(`PyErr_GetRaisedException`), the code's value is built (`do_mkvalue`), and `e` is put back
(`PyErr_SetRaisedException`), so a built value is dropped and a later Python exception is
discarded: `e` stays the result. `check_end` succeeds on the fixed formats of the callers. A
model-limit outcome of a later code (`fuel`, `gap`) is not a Python exception and passes on. -/
def doIgnore (e : PyErr) : List (M Val) → M (List Val)
  | [] => raise e
  | x :: xs => fun w =>
    match x w with
    | .ok _ w' => doIgnore e xs w'
    | .err (.exc _ _ _) w' => doIgnore e xs w'
    | .err l w' => .err l w'

/-- `do_mkstack(stack, p_format, p_va, '\0', n)`, `Python/modsupport.c:224-254`, as
`_Py_VaBuildStack` (`:553-598`) calls it: the values in order; at the first `NULL`, `do_ignore`
on the `n - i - 1` codes left, and the call fails with the first exception. Each code's value is an
action here because the C arguments are all passed up front (`va_list`). -/
def doMkstack : List (M Val) → M (List Val)
  | [] => pure []
  | x :: xs => fun w =>
    match x w with
    | .ok v w' => (do let vs ← doMkstack xs; pure (v :: vs)) w'
    | .err e w' => doIgnore e xs w'

/-! ## The creators -/

/-- `_PyExc_CreateExceptionGroup(msg_str, excs)`, `Objects/exceptions.c:1009-1023`:
`PyUnicode_FromString(msg_str)` (`Objects/unicodeobject.c:2042-2051`: `strlen`, the
`OverflowError` past `PY_SSIZE_T_MAX`, strict UTF-8), the pair `(msg, excs)`
(`_PyTuple_FromPairSteal`), and `PyObject_CallObject(PyExc_BaseExceptionGroup, args)`, which is
`PyObject_Call` with no keywords (`Objects/call.c:459-473`). -/
def createExceptionGroupC (rt : Rt) (msgStr : List Nat) (excs : Val) : M Val := do
  let u := cStrBytes msgStr
  if (u.length : Int) > PyLean.ssizeMax then overflowErr "input too long"
  let msg ← excDecodeUtf8 rt u
  rt.call (.obj B.BaseExceptionGroup) [msg, excs] []

/-- `PyUnicodeDecodeError_Create(encoding, object, length, start, end, reason)`,
`Objects/exceptions.c:3930-3937`: `PyObject_CallFunction(PyExc_UnicodeDecodeError, "sy#nns", ...)`
(`Objects/call.c:566-578`, `_PyObject_CallFunctionVa` `:516-563`). The five values are built in
order by `do_mkstack` (`_Py_VaBuildStack`, `Python/modsupport.c:553-598`); after a failure
`do_ignore` still builds the rest (`y#`, `n`, `n`, `s`), so a malformed `reason` is still decoded
after a malformed `encoding`, and its error discarded. The two `n` values are
`PyLong_FromSsize_t`, which only fails for lack of memory. Five arguments are not one tuple, so the
class is called with them as they are. -/
def pyUnicodeDecodeErrorCreateC (rt : Rt) (encoding object : Option (List Nat))
    (length start e : Int) (reason : Option (List Nat)) : M Val := do
  let args ← doMkstack [mkValueS rt encoding, mkValueYHash object length, pure (.int start),
    pure (.int e), mkValueS rt reason]
  rt.call (.obj B.UnicodeDecodeError) args []

/-- `_PyUnicodeTranslateError_Create(object, start, end, reason)`,
`Objects/exceptions.c:4036-4043`: `PyObject_CallFunction(PyExc_UnicodeTranslateError, "Onns",
...)`. `O` passes the object itself, so the exception's `object` is the caller's object. A `NULL`
object fails, and `do_ignore` still builds `n`, `n` and `s` (decoding `reason`) before the
`SystemError` is the result. -/
def pyUnicodeTranslateErrorCreateC (rt : Rt) (object : Option Val) (start e : Int)
    (reason : Option (List Nat)) : M Val := do
  let args ← doMkstack [mkValueO object, pure (.int start), pure (.int e), mkValueS rt reason]
  rt.call (.obj B.UnicodeTranslateError) args []

/-! ## `_PyExc_InitState` -/

/-- The `ADD_ERRNO` calls of `_PyExc_InitState`, `Objects/exceptions.c:4554-4582`, in order, with
the `<errno.h>` values of Linux x86-64: `EAGAIN` 11, `EALREADY` 114, `EINPROGRESS` 115,
`EWOULDBLOCK` 11 (the same code as `EAGAIN`), `EPIPE` 32, `ESHUTDOWN` 108 (defined on Linux),
`ECHILD` 10, `ECONNABORTED` 103, `ECONNREFUSED` 111, `ECONNRESET` 104, `EEXIST` 17, `ENOENT` 2,
`EISDIR` 21, `ENOTDIR` 20, `EINTR` 4, `EACCES` 13, `EPERM` 1, `ESRCH` 3, `ETIMEDOUT` 110.
`ENOTCAPABLE` (WASI) and `WSAETIMEDOUT` (Windows) are not defined there. -/
def addErrnoCalls : List (Int × Addr) :=
  [(11, B.BlockingIOError), (114, B.BlockingIOError), (115, B.BlockingIOError),
   (11, B.BlockingIOError), (32, B.BrokenPipeError), (108, B.BrokenPipeError),
   (10, B.ChildProcessError), (103, B.ConnectionAbortedError), (111, B.ConnectionRefusedError),
   (104, B.ConnectionResetError), (17, B.FileExistsError), (2, B.FileNotFoundError),
   (21, B.IsADirectoryError), (20, B.NotADirectoryError), (4, B.InterruptedError),
   (13, B.PermissionError), (1, B.PermissionError), (3, B.ProcessLookupError),
   (110, B.TimeoutError)]

/-- `PyDict_SetItem(errnomap, code, cls)` on exact int keys, which compare by value with no
user code: an existing key keeps its place and takes the new value; a new key is appended. -/
def errnoDictSet : List (Int × Addr) → Int → Addr → List (Int × Addr)
  | [], k, v => [(k, v)]
  | (k', v') :: rest, k, v =>
    if k' == k then (k', v) :: rest else (k', v') :: errnoDictSet rest k v

/-- `_PyExc_InitState`, `Objects/exceptions.c:4531-4587`: a new dict, then each `ADD_ERRNO` in
order. The only failures are `PyDict_New`/`PyLong_FromLong`/`PyDict_SetItem` running out of
memory, which the model does not have. The result is the `errnomap` of the interpreter. -/
def excInitStateErrnomap : List (Int × Addr) :=
  addErrnoCalls.foldl (fun d p => errnoDictSet d p.1 p.2) []

/-! ## `create_exception_group_class` and `_PyBuiltins_AddExceptions` -/

/-- `PyErr_NewException(name, base, dict)`, `Python/errors.c:1296-1347`, with `dict == NULL`, up
to the call of `type`: `strrchr(name, '.')` (none is the `SystemError`), `__module__` set to the
text before the dot in a new dict, a tuple `base` used as the bases, and `type(dot + 1, bases,
dict)` called. The result is the three arguments of that call. -/
def pyErrNewExceptionArgs (name : String) (bases : List Addr) :
    Except String (String × List Addr × NameDict) :=
  let cs := name.toList
  match (List.range cs.length).reverse.find? (fun i => cs.getD i ' ' == '.') with
  | none => .error "PyErr_NewException: name must be module.class"
  | some i =>
    .ok (String.ofList (cs.drop (i + 1)), bases, [("__module__", .str (String.ofList (cs.take i)))])

/-- `create_exception_group_class`, `Objects/exceptions.c:1767-1783`: the bases
`(PyExc_BaseExceptionGroup, PyExc_Exception)` (`_PyTuple_FromPair`) and
`PyErr_NewException("builtins.ExceptionGroup", bases, NULL)`. -/
def createExceptionGroupClassArgs : Except String (String × List Addr × NameDict) :=
  pyErrNewExceptionArgs "builtins.ExceptionGroup" [B.BaseExceptionGroup, B.Exception]

/-- `static_exceptions`, `Objects/exceptions.c:4399-4491`: the name and class of each static
exception type, in table order (`_IncompleteInputError` named explicitly). The addresses are the
rows of `BuiltinTable.lean`. -/
def staticExceptions : List (String × Addr) :=
  [("BaseException", 31), ("BaseExceptionGroup", 49), ("Exception", 32), ("GeneratorExit", 68),
   ("KeyboardInterrupt", 72), ("SystemExit", 82), ("ArithmeticError", 46),
   ("AssertionError", 54), ("AttributeError", 34), ("BufferError", 55), ("EOFError", 56),
   ("ImportError", 69), ("LookupError", 47), ("MemoryError", 53), ("NameError", 43),
   ("OSError", 57), ("ReferenceError", 78), ("RuntimeError", 40), ("StopAsyncIteration", 79),
   ("StopIteration", 39), ("SyntaxError", 80), ("SystemError", 41), ("TypeError", 33),
   ("ValueError", 35), ("Warning", 89), ("FloatingPointError", 67), ("OverflowError", 38),
   ("ZeroDivisionError", 42), ("BytesWarning", 90), ("DeprecationWarning", 51),
   ("EncodingWarning", 91), ("FutureWarning", 92), ("ImportWarning", 93),
   ("PendingDeprecationWarning", 94), ("ResourceWarning", 95), ("RuntimeWarning", 52),
   ("SyntaxWarning", 96), ("UnicodeWarning", 97), ("UserWarning", 98),
   ("BlockingIOError", 58), ("ChildProcessError", 59), ("ConnectionError", 60),
   ("FileExistsError", 65), ("FileNotFoundError", 66), ("InterruptedError", 70),
   ("IsADirectoryError", 71), ("NotADirectoryError", 74), ("PermissionError", 75),
   ("ProcessLookupError", 76), ("TimeoutError", 84), ("IndentationError", 81),
   ("_IncompleteInputError", 99), ("IndexError", 36), ("KeyError", 37),
   ("ImportCycleError", 108), ("ModuleNotFoundError", 73), ("NotImplementedError", 44),
   ("PythonFinalizationError", 77), ("RecursionError", 45), ("UnboundLocalError", 48),
   ("UnicodeError", 85), ("BrokenPipeError", 61), ("ConnectionAbortedError", 62),
   ("ConnectionRefusedError", 63), ("ConnectionResetError", 64), ("TabError", 83),
   ("UnicodeDecodeError", 86), ("UnicodeEncodeError", 87), ("UnicodeTranslateError", 88)]

/-- `_PyBuiltins_AddExceptions(bltinmod)`, `Objects/exceptions.c:4591-4626`, on the module dict
`d`, for a build without `MS_WINDOWS`: `PyDict_SetItemString` of every `static_exceptions` entry in
order, then `ExceptionGroup` bound to the class `create_exception_group_class` made (`eg`), then
`EnvironmentError` and `IOError` bound to `OSError` itself. The keys are exact str, so the stores
run no user code; their only failures are out of memory, which the model does not have. -/
def pyBuiltinsAddExceptions (eg : Val) (d : NameDict) : NameDict :=
  let d := staticExceptions.foldl (fun d p => NameDict.set d p.1 (.obj p.2)) d
  let d := NameDict.set d "ExceptionGroup" eg
  let d := NameDict.set d "EnvironmentError" (.obj B.OSError)
  NameDict.set d "IOError" (.obj B.OSError)

end PyLean.TypeObj
