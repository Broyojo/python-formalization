import PyLean.CoreLibs.Warn.Option

/-!
`_warn_unawaited_coroutine(coro)`, Lib/_py_warnings.py:896-917 (CPython 3.15.2), with what it
calls in Lib/traceback.py: `format_list` (:78-91), `StackSummary.from_list` (:557-573),
`FrameSummary.__init__` / `line` / `_dedented_lines` (:342-428), `format_frame_summary`
(:575-...) and `StackSummary.format` (:792-838, the `[Previous line repeated N more times]`
compression), and `textwrap.dedent` / `textwrap.indent` (Lib/textwrap.py).

C `_PyErr_WarnUnawaitedCoroutine` (Python/_warnings.c:1595-1640) is its caller, not a twin: it
calls this function and only formats its own one-line warning when the call fails.

Scope and environment:
* `coro` is a coroutine object: `__qualname__` is a str and `cr_origin` is `None` or a tuple of
  `(filename: str, lineno: int, funcname: str)` (Objects/genobject.c `compute_cr_origin`).
* `import linecache, traceback`, `linecache.getline(filename, lineno)` (a str) and the final
  `_wm.warn(msg, category=RuntimeWarning, stacklevel=2, source=coro)` are callbacks that can
  raise; nothing here catches.
* A `FrameSummary` built by `from_list` has `line=` given (a str), no column, and no `_code`; its
  source row is printed when `textwrap.dedent(line).strip()` is non-empty, which is exactly when
  `line` has a character that is not `str.isspace` (`dedent` only removes whitespace), and is
  `textwrap.indent(line.partition('\n')[0].strip(), '    ') + '\n'`.
-/

namespace PyLean.CoreLibs.Warn.Unaw

open PyLean PyLean.CoreLibs.Warn

/-- A coroutine: `__qualname__` and `cr_origin`. -/
structure Coro where
  qualname : String
  origin : Option (List (String × Int × String))

structure UEnv where
  /-- `import linecache, traceback` -/
  imp : Py Unit
  /-- `linecache.getline(filename, lineno)` -/
  getline : String → Int → Py String
  /-- `_wm.warn(msg, category=..., stacklevel=..., source=...)`: message, category name,
  stacklevel, and whether `source` is the coroutine -/
  warn : String → String → Int → Bool → Py Unit

/-- `str.splitlines(keepends=True)` line boundaries other than `\r\n`. -/
def isLB (c : Char) : Bool :=
  c == '\n' || c == '\r' || c == '\x0b' || c == '\x0c' || c == '\x1c' || c == '\x1d' || c == '\x1e' ||
  c == '\x85' || c == ' ' || c == ' '

/-- `s.splitlines(True)` on a list of characters, `cur` being the line read so far. -/
def splitKeepAux : List Char → List Char → List (List Char)
  | [], cur => if cur.isEmpty then [] else [cur]
  | '\r' :: '\n' :: cs, cur => (cur ++ ['\r', '\n']) :: splitKeepAux cs []
  | c :: cs, cur => if isLB c then (cur ++ [c]) :: splitKeepAux cs [] else splitKeepAux cs (cur ++ [c])

def splitKeep (cs : List Char) : List (List Char) := splitKeepAux cs []

/-- `s.isspace()`: non-empty and all whitespace. -/
def isSpaceStr (cs : List Char) : Bool := !cs.isEmpty && cs.all pySpace

/-- `textwrap.indent(text, prefix)` with the default predicate. -/
def indent (text : List Char) (pfx : List Char) : List Char :=
  (splitKeep text).foldr (fun l acc => (if isSpaceStr l then l else pfx ++ l) ++ acc) []

/-- `'  File "{}", line {}, in {}\n'` and the source row of one frame (`format_frame_summary`). -/
def frameRows (fn : String) (ln : Int) (name : String) (line : String) : String :=
  let shown := if fn.startsWith "<stdin-" && fn.endsWith ">" then "<stdin>" else fn
  let r1 := "  File \"" ++ shown ++ "\", line " ++ toString ln ++ ", in " ++ name ++ "\n"
  if line.toList.all pySpace then r1
  else
    let first := pyStrip (line.toList.takeWhile (· != '\n'))
    r1 ++ String.ofList (indent first "    ".toList) ++ "\n"

def repeated (count : Nat) : String :=
  "  [Previous line repeated " ++ toString count ++ " more time" ++ (if count > 1 then "s" else "") ++ "]\n"

/-- `StackSummary.format`, :792-838, over `(filename, lineno, name, line)`: `last` is the previous
frame's key, `count` how many times it has been seen in a row. -/
def fmtLoop : List (String × Int × String × String) → Option (String × Int × String) → Nat → List String
  | [], _, count => if count > 3 then [repeated (count - 3)] else []
  | (fn, ln, nm, line) :: fs, last, count =>
    let row := frameRows fn ln nm line
    let (pre, count) := if last ≠ some (fn, ln, nm) then
        ((if count > 3 then [repeated (count - 3)] else []), 0) else ([], count)
    let count := count + 1
    pre ++ (if count > 3 then [] else [row]) ++ fmtLoop fs (some (fn, ln, nm)) count

/-- `s.rstrip("\n")` -/
def rstripNL (s : String) : String := String.ofList ((s.toList.reverse.dropWhile (· == '\n')).reverse)

/-- The `extract()` generator consumed by `list(...)`, :903-906: `getline` for each origin frame,
most recent last (`reversed`), the first raise propagating. -/
def extract (U : UEnv) : List (String × Int × String) → Py (List (String × Int × String × String))
  | [] => .ok []
  | (fn, ln, nm) :: fs => do
    let line ← U.getline fn ln
    let rest ← extract U fs
    return (fn, ln, nm, line) :: rest

def warnUnawaited (U : UEnv) (coro : Coro) : Py Unit := do
  -- :897-899
  let first := "coroutine '" ++ coro.qualname ++ "' was never awaited\n"
  let lines ← match coro.origin with
    | none => pure [first]
    | some origin => do
      -- :901-908
      U.imp
      let fr ← extract U origin.reverse
      pure ([first, "Coroutine created at (most recent call last)\n"] ++ fmtLoop fr none 0)
  -- :909
  let msg := rstripNL (String.join lines)
  -- :915-917
  U.warn msg "RuntimeWarning" 2 true

end PyLean.CoreLibs.Warn.Unaw
