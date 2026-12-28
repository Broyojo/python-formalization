import PyLean.Registry
import PyLean.TextLibs.Pdb.FindWrong

/-! The registry entries of Lib/pdb.py -/

namespace PyLean.TextLibs

open PyLean.Registry

def pdbEntries : List Entry := [
  { id := "pdb-lines", pyFile := "Lib/pdb.py", pyFns := ["find_first_executable_line", "lasti2lineno"]
    statement := "find_first_executable_line, for any code object: the line of the instruction after the first RESUME; co_firstlineno when that instruction has no line, when there is no RESUME, or when nothing comes after it. lasti2lineno, for any offset and entries: the line, which can be None, of the last entry that does not start behind the offset, and 0 when there is none."
    source := "Lib/pdb.py:119-134, 167-173", status := .proven
    prop := ``Pdb.LinesHere, thm := some ``Pdb.linesHere
    notes := "FirstLaw, LastiLaw (Pdb/Find.lean). Limits: the instructions with their names and lines are those of dis.get_instructions, the entries those of dis.findlinestarts, which are given and raise nothing. Wrong functions refuted in Lean: first_wrong1 to 4, lasti_wrong1 to 4 (Pdb/FindWrong.lean). Difftest: difftest/textlibs_pdb.py, code objects of random sources, also with a line table that has no lines." },
  { id := "pdb-find-function", pyFile := "Lib/pdb.py", pyFns := ["find_function"]
    statement := "For any name and file. The lines are those of tokenize.open; when that raises OSError, those of the text that the entries of linecache make when they are joined, where a line ends behind each LF and with the text, whether the entries end in one or not, and None when linecache has no entry; another exception of the opening goes on. The pattern matches a line exactly when it is 'async' and white space, or not; 'def', white space, the name; white space and one or more characters but no line end in brackets, or not; white space or not; and an open parenthesis, with anything after it. At each line from the first match on, the text from the last matching line through this one is compiled, with the name of the file and 'exec'. The first text for which compile raises no Exception decides: with a code object of the name among the constants, the first such, the answer is the name, the file and the line of the def moved by its first executable line; without one it is StopIteration; an exception that is no Exception goes on. When there is no such text: the exception that ended the reading, or None."
    source := "Lib/pdb.py:136-165", status := .proven
    prop := ``Pdb.FindHere, thm := some ``Pdb.findHere
    notes := "FindLaw, Scanned, Tried, IsLines, IsDef (Pdb/Find.lean); isDef_iff is the pattern, lines_only proves that a text has one list of lines, scanned_only (Pdb/FindWrong.lean) proves that one answer is left. Limits: the lines of the file, the entries of linecache, and what compile gives for a text, a file and a mode are given; linecache raises nothing; that the file is closed is not in the model. Wrong functions refuted in Lean: find_wrong1 to 12 (8: the entries of linecache taken for lines; 9: joined by line ends; 10, 11: compile with another file name or mode; 12: name and file change places), isDef_wrong1 (Pdb/FindWrong.lean). Difftest: difftest/textlibs_pdb.py, with the real tokenize.open on bytes, linecache with entries of any form, compile and dis; the pattern is also compared line by line with re." },
  { id := "pdb-find-generic", pyFile := "Lib/pdb.py", pyFns := ["find_function"]
    statement := "Refuted: for a def that its pattern matches and that compiles, find_function gives an answer or None. For 'def g[T](x):' and its body it raises StopIteration, so that 'break g' at the start of pdb ends in an uncaught exception: the code object of g is not among the constants of the module, but in those of '<generic parameters of g>'."
    source := "Lib/pdb.py:157-162", status := .refuted, bug := some "textlibs-pdb-break-generic-function"
    prop := ``Pdb.GenericHere, thm := some ``Pdb.genericHere_refuted
    notes := "compG is what compile gives in CPython for the two lines; the difftest has such functions. python/cpython#125885 asked for this and was closed; its repair works once the def has run. True instead: pdb-find-function, which has the StopIteration." },
  { id := "pdb-backend", pyFile := "Lib/pdb.py", pyFns := ["set_default_backend", "get_default_backend", "_rstr.__repr__"]
    statement := "set_default_backend, for any text: 'settrace' and 'monitoring' become the default, and the next get_default_backend gives it; another one is ValueError('Invalid backend: ...') and the default stays. get_default_backend gives the default and changes nothing. repr of a _rstr is the object itself. The last two bodies are constant: each gives one value back."
    source := "Lib/pdb.py:178-179, 364-374", status := .proven
    prop := ``Pdb.BackendHere, thm := some ``Pdb.backendHere
    notes := "BackendLaw (Pdb/Find.lean). Limit: the backend is a text; for another object the comparison and the format are its own (a tuple gives a TypeError of '%'). Wrong functions refuted in Lean: backend_wrong1 to 3 (Pdb/FindWrong.lean). Difftest: difftest/textlibs_pdb.py." }
]

end PyLean.TextLibs
