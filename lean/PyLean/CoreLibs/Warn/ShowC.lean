import PyLean.CoreLibs.Warn.Fmt

/-!
C `show_warning`, Python/_warnings.c:669-736 (CPython 3.15.2): the printer C `warn_explicit` uses
when `call_show_warning` finds no `warnings._showwarnmsg` (:749-755), that is when the attribute
was deleted or `import warnings` fails with an `ImportError` (`sys.modules['warnings'] = None`).
It is the C twin of `_showwarnmsg_impl` writing `formatwarning(...)` (`Fmt.lean`).

With it, `PyFile_WriteObject` and `PyFile_WriteString` (Objects/fileobject.c:107-157) and the
part of `display_source_line` (Python/traceback.c:486-634) that writes.

Scope and environment (the objects and callbacks of `Fmt.lean`):
* `filename` is a str (`warn_explicit`'s clinic converter `unicode`, :1303, and the code object's
  file name for `warn`), `lineno` a C `int` (clinic `int`, :1304), so `":%d: "` (:676) is its
  decimal form. `text` and `category` are any objects (`text` is the message itself when it is
  not a `Warning` instance, :828-833); `str(o)` and `o.__name__` are `OEnv` callbacks.
* `sourceline` is `NULL` or the str `get_source_line` (:1213-1296) took from the loader's
  `get_source()` by `str.splitlines()`, as `warnings_warn_explicit_impl` passes it (:1337-1345).
* `sys.stderr` is read with `PySys_GetOptionalAttr` (Python/sysmodule.c:118-134): deleted is
  `none`; a lookup error in the sys dict itself (a key whose `__eq__` raises) is out of scope.
  `f.write` is found on another object (`O.obj`) and missing on `None`, a str or an int.
* `display_source_line`'s reading of the file (traceback.c:515-592: `io.open`, the `sys.path`
  search of `_Py_FindSourceFile`, the encoding cookie, `TextIOWrapper` and `lineno` calls of
  `PyFile_GetLine`, which drops the line's `'\n'`) is the callback `readLine filename lineno`:
  the line, or `none` for each early return (all of them write nothing).
* Every error is cleared at the end (:732-735), so nothing propagates; what is observable is the
  texts written to `sys.stderr` and the `lost sys.stderr` line `fprintf` gives the C `stderr`.
-/

namespace PyLean.CoreLibs.Warn.ShowC

open PyLean PyLean.CoreLibs.Warn PyLean.CoreLibs.Warn.Fmt

/-- What `show_warning` did: whether it printed `lost sys.stderr` to the C-level `stderr` (:684),
and the texts it wrote to `sys.stderr`, in order, each by one `write` call that returned. -/
structure COut where
  lost : Bool
  written : List String
  deriving DecidableEq, Repr

/-- `PyObject_GetAttr(f, "write")`, Objects/fileobject.c:115-117. -/
def writeAttr : O → Py Unit
  | .obj _ => .ok ()
  | o => .error (attrErr (tpName o) "write")

/-- `PyFile_WriteObject(v, f, Py_PRINT_RAW)`, Objects/fileobject.c:107-134: `f.write` looked up,
`str(v)` (:118-120), the call (:127); the text written. -/
def writeObj (E : Fmt.OEnv) (f v : O) : Py String := do
  writeAttr f
  let s ← strO E v
  writeO E f s
  return s

/-- `PyFile_WriteString(s, f)`, Objects/fileobject.c:137-157, with no exception pending (every
call below that is reached runs so): `PyUnicode_FromString(s)` written by `PyFile_WriteObject`. -/
def writeStr (E : Fmt.OEnv) (f : O) (s : String) : Py String := writeObj E f (.str s)

/-- Writes each followed by `if (... < 0) goto error;`: the texts written up to the first that
fails, and whether all were written. -/
def writes : List (Py String) → List String × Bool
  | [] => ([], true)
  | w :: ws => match w with
    | .ok s => ((s :: (writes ws).1), (writes ws).2)
    | .error _ => ([], false)

/-- The indentation characters both loops skip: `' '`, `'\t'` and `'\014'` (:716,
Python/traceback.c:598). -/
def cIndent (c : Char) : Bool := c == ' ' || c == '\t' || c == '\x0c'

/-- `display_source_line(f, filename, lineno, 2, NULL, NULL)`, Python/traceback.c:486-634 (through
`_Py_DisplaySourceLine`, :637-641), its return value ignored by `show_warning`. -/
def displaySourceLine (E : Fmt.OEnv) (readLine : String → Int → Option String) (f : O)
    (filename : String) (lineno : Int) : List String :=
  -- traceback.c:506-513, `<string>`-like names are not opened (an empty name reads its NUL)
  if filename.front = '<' ∧ filename.back = '>' then [] else
  -- traceback.c:515-592
  match readLine filename lineno with
  | none => []
  | some l =>
    -- traceback.c:593-609, the indentation removed
    let l := String.ofList (l.toList.dropWhile cIndent)
    -- traceback.c:615-627: `_Py_WriteIndent(2, f)` (:468-483) is one write of two spaces, then
    -- the line and `"\n"`, stopping at the first failure
    (writes [writeStr E f "  ", writeObj E f (.str l), writeStr E f "\n"]).1

/-- `show_warning(tstate, filename, lineno, text, category, sourceline)`, :669-736. -/
def showWarning (E : Fmt.OEnv) (stderr : Option O) (readLine : String → Int → Option String)
    (filename : String) (lineno : Int) (text category : O) (sourceline : Option String) : COut :=
  -- :676
  let linenoStr := ":" ++ toString lineno ++ ": "
  -- :678-681
  match nameO E category with
  | .error _ => ⟨false, []⟩
  | .ok name =>
  -- :683-686
  match stderr with
  | none => ⟨true, []⟩
  | some f =>
  -- :688-701, "filename:lineno: category: text\n"
  let (hdr, ok) := writes [writeObj E f (.str filename), writeStr E f linenoStr, writeObj E f name,
    writeStr E f ": ", writeObj E f text, writeStr E f "\n"]
  if !ok then ⟨false, hdr⟩ else
  match sourceline with
  | some sl =>
    -- :705-722: the indentation is skipped into `truncated`, which is never written
    let _truncated := String.ofList (sl.toList.dropWhile cIndent)
    -- :724, its result ignored; then :726, which writes nothing while that write's exception is
    -- pending (`PyErr_Occurred()`, Objects/fileobject.c:146-156)
    match writeObj E f (.str sl) with
    | .ok s => ⟨false, hdr ++ s :: (writes [writeStr E f "\n"]).1⟩
    | .error _ => ⟨false, hdr⟩
  -- :728-730
  | none => ⟨false, hdr ++ displaySourceLine E readLine f filename lineno⟩

end PyLean.CoreLibs.Warn.ShowC
