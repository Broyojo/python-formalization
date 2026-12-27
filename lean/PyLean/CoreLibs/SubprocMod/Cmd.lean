/-!
The text part of `list2cmdline`, Lib/subprocess.py:697-764, CPython 3.15.2: what the body does with one argument that is a text already. `result` is the text that it has so far; the source keeps it as a list of pieces, which is empty when the text is: a piece that it adds is never
empty but for `'\\' * 0`, which comes together with `\"`. Characters are code points.
-/

namespace PyLean.CoreLibs.SubprocMod

abbrev Txt := List Nat

/-- Lib/subprocess.py:738-754, one character: `result` and `bs_buf`, the backslashes that wait -/
def cmdChar : Txt × Txt → Nat → Txt × Txt
  | (result, buf), c =>
    if c = 92 then (result, buf ++ [c])
    else if c = 34 then (result ++ List.replicate (buf.length * 2) 92 ++ [92, 34], [])
    else (result ++ buf ++ [c], [])
/-- `(" " in arg) or ("\t" in arg) or not arg`, line 734 -/
def needQuote (arg : Txt) : Bool := arg.contains 32 || arg.contains 9 || arg.isEmpty
/-- Lib/subprocess.py:727-762, one argument -/
def cmdArg (result arg : Txt) : Txt :=
  let result := if result = [] then result else result ++ [32]
  let result := if needQuote arg = true then result ++ [34] else result
  let p := arg.foldl cmdChar (result, [])
  let result := p.1 ++ p.2
  if needQuote arg = true then result ++ p.2 ++ [34] else result
/-- The whole line for a list of texts -/
def cmdLine (l : List Txt) : Txt := l.foldl cmdArg []
end PyLean.CoreLibs.SubprocMod
