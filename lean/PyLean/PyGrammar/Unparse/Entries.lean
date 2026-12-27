import PyLean.Registry
import PyLean.PyGrammar.RowNames
import PyLean.PyGrammar.Unparse.AstPy
import PyLean.PyGrammar.Unparse.ReprRound
import PyLean.PyGrammar.Unparse.AnyWrong
import PyLean.PyGrammar.Unparse.Vis.Entries
import PyLean.PyGrammar.Unparse.CVis.Entries

/-! Registry entries for `Lib/ast.py`. The round trips need the parser, so they sit in
`Peg/Entries.lean`, which imports both. -/

namespace PyLean.PyGrammar.Unparse

open PyLean.Registry

namespace Any

def UnparseBody : Prop := UnparseIs unparseP
theorem unparseBody_proven : UnparseBody := unparse_is
def ConstantBody : Prop := ConstantIs constantP
theorem constantBody_proven : ConstantBody := constant_is
def InnerBody : Prop := InnerIs innerP
theorem innerBody_proven : InnerBody := inner_is
def JoinedBody : Prop := JoinedIs joinedP
theorem joinedBody_proven : JoinedBody := joined_is

end Any

def anyScope : String := "AnyObj.lean, AnyWrong.lean. Every object is a value of any type, and every operation on one is any function of the state: it can raise any exception, change anything, and answer differently the next time (JsonMod/AnyProg.lean). The statement leaves one function (the _unique theorem). Limits: the recursion limit, MemoryError and __context__. Difftest difftest/pygrammar_unparse_any.py: scripted objects that log and raise."

def anyEntries : List Entry := [
  { id := "pygrammar-unparse-any", pyFile := "Lib/ast.py", pyFns := ["unparse"]
    statement := "unparse(ast_obj), for any object: the global _Unparser is called without arguments, which makes a new unparser for each call, and the outcome is that of its visit(ast_obj), value or exception. A NameError, of the read of the global or of the call, is caught: then Unparser is imported from _ast_unparse and stored as the global _Unparser, and that is called. Any other exception goes out, and nothing else is done with ast_obj."
    source := "Lib/ast.py:653-660", status := .proven
    prop := ``Any.UnparseBody, thm := some ``Any.unparseBody_proven
    notes := anyScope ++ " Unparser.visit is an operation of the world here; its model on trees is Python.lean. Wrong functions refuted: always '', the class imported for each call, imported and not stored, the import after any exception, the NameError let out." },
  { id := "pygrammar-unparse-constant-any", pyFile := "Lib/_ast_unparse.py", pyFns := ["Unparser._write_constant"]
    statement := "_write_constant(value), for any value: self.write is called once with repr(value). If value is a float or a complex, subclasses included, .replace('inf', '1e309') and then .replace('nan', '(1e309-1e309)') run on that repr first. An exception of repr goes out and nothing is written."
    source := "Lib/_ast_unparse.py:693-703", status := .proven
    prop := ``Any.ConstantBody, thm := some ``Any.constantBody_proven
    notes := anyScope ++ " _INFSTR is the 1e309 of a build with binary64 floats. Wrong functions refuted: no replacement for a complex, nan kept, the replacements for every constant, the value and not its repr, written twice." },
  { id := "pygrammar-unparse-constant-text", pyFile := "Lib/_ast_unparse.py", pyFns := ["Unparser._write_constant"]
    statement := "The text _write_constant writes for each constant. A float: 1e309 for an infinity, -1e309 for the negative one, (1e309-1e309) for a NaN, and else its repr as it is. A complex: the imaginary part and j, without a real part if that is 0.0 (not -0.0), and else both parts in parentheses with a sign between them, each infinity and NaN written as for a float. None, a bool, Ellipsis, an int, a str and bytes: the repr. An int over the digit limit is its ValueError, and nothing is written."
    source := "Lib/_ast_unparse.py:693-703", status := .proven
    prop := ``Any.ConstantText, thm := some ``Any.constantText_proven
    notes := "AnyLaw.lean. Hypotheses: TextOps, str.replace is that of str; IsConst, isinstance and repr of the constant are those of its type (Repr.lean); self has an attribute write. That the replacements leave a finite float alone is proven from its digits. Tuples and frozensets do not get here from visit_Constant; pygrammar-unparse-constant-any has them. Difftest difftest/pygrammar_unparse_any.py (unpany.const)." },
  { id := "pygrammar-unparse-ftstring-inner-any", pyFile := "Lib/_ast_unparse.py", pyFns := ["Unparser._write_ftstring_inner"]
    statement := "_write_ftstring_inner(node, is_format_spec), for any node, by the first that holds. A JoinedStr: self._write_ftstring_inner(value, is_format_spec=is_format_spec) for each of its values in turn. A Constant whose value is a str: one self.write of the value with { and } doubled and then, if is_format_spec is true, a backslash, ', \" and a newline replaced in this order by their escapes. A FormattedValue: self.visit_FormattedValue(node). An Interpolation: self.visit_Interpolation(node). Anything else, a Constant with another value too: ValueError('Unexpected node inside JoinedStr, ' and repr(node)). An exception of any step goes out, and what was written stays."
    source := "Lib/_ast_unparse.py:635-654", status := .proven
    prop := ``Any.InnerBody, thm := some ``Any.innerBody_proven
    notes := anyScope ++ " An iterator of values that does not end is left open after n of them. Wrong functions refuted: is_format_spec not handed down, braces kept, no escapes in a format spec, no exception for another node, an Interpolation visited as a FormattedValue." },
  { id := "pygrammar-unparse-ftstring-inner-text", pyFile := "Lib/_ast_unparse.py", pyFns := ["Unparser._write_ftstring_inner"]
    statement := "For a Constant with the str v, _write_ftstring_inner writes once: v with each { and } doubled, and in a format spec also a backslash before each backslash, ' and \", and a backslash and n for each newline; every character is replaced on its own, so no replacement works on the result of another."
    source := "Lib/_ast_unparse.py:640-648", status := .proven
    prop := ``Any.InnerText, thm := some ``Any.innerText_proven
    notes := "AnyLaw.lean. Hypotheses: TextOps, str.replace is that of str; IsText, the node is a Constant with this str. Difftest difftest/pygrammar_unparse_any.py (unpany.text)." },
  { id := "pygrammar-unparse-c-joinedstr", pyFile := "Python/ast_unparse.c", pyFns := ["append_joinedstr"]
    statement := "append_joinedstr(writer, e, is_format_spec), for any body or exception of build_ftstring_body and any failure of repr and of a write: the body is built first, with the same is_format_spec, and its exception goes out with nothing written. In a format spec the body is written as it is. Else f is written, and then repr(body)."
    source := "Python/ast_unparse.c:690-710", status := .proven
    prop := ``Any.JoinedBody, thm := some ``Any.joinedBody_proven
    notes := "AnyObj.lean, AnyWrong.lean. The builder, PyObject_Repr and the writer are any functions of the state that can fail. Wrong functions refuted: f and quotes in a format spec too, never an f, f written before the body is built, the body without quotes." },
  { id := "pygrammar-unparse-c-joinedstr-text", pyFile := "Python/ast_unparse.c", pyFns := ["append_joinedstr"]
    statement := "On trees, for all values and both values of is_format_spec: the text of a JoinedStr is the text of its values as it is in a format spec, and else f and the repr of that text; the exception of a value goes out."
    source := "Python/ast_unparse.c:690-710", status := .proven
    prop := ``Any.JoinedText, thm := some ``Any.joinedText_proven
    notes := "AnyLaw.lean, over the C unparser of CUnparse.lean, with the text of the values given by its build_ftstring_body. Difftests: difftest/pygrammar_unparse_any.py (unparse.c: f-strings nested in values and format specs, and a wrong conversion, whose SystemError goes out) and pygrammar_diff.py --part unparse." }
]

def entries : List Entry := anyEntries ++ Vis.visEntries ++ CVis.cEntries ++ [
  { id := "pygrammar-unparse-str-repr"
    pyFile := "Parser/string_parser.c"
    pyFns := Rows.unparse_str_repr
    statement := "_PyPegen_parse_string inverts what Unparser._write_constant writes for a str " ++
      "whose repr is pure ASCII, through decode_unicode_with_escapes, with no warning."
    source := "the implementation against itself: Lib/_ast_unparse.py against Parser/string_parser.c"
    status := .proven
    prop := ``StrReprRoundTrip
    thm := some ``strReprRoundTrip_proven
    notes := "Narrowed: no printable non-ASCII, and only the str branch of _write_constant. " ++
      "Bytes prefixes, raw strings and escapes repr never writes are not reached." },
  { id := "pygrammar-ast-increment-lineno"
    pyFile := "Lib/ast.py"
    pyFns := []
    statement := "increment_lineno by -n undoes increment_lineno by n, for every tree."
    source := "Lib/ast.py increment_lineno docstring: 'move code'"
    status := .proven
    prop := ``IncrementLinenoReversible
    thm := some ``incrementLinenoReversible_proven },
  { id := "pygrammar-ast-splitlines"
    pyFile := "Lib/ast.py"
    pyFns := []
    statement := "Joining the lines of _splitlines_no_ff gives the source back."
    source := "invariant"
    status := .proven
    prop := ``SplitLinesLossless
    thm := some ``splitLinesLossless_proven },
  { id := "pygrammar-ast-pad-whitespace"
    pyFile := "Lib/ast.py"
    pyFns := ["_pad_whitespace"]
    statement := "_pad_whitespace(source), for every str: at every position the character of the " ++
      "source if it is '\\f' or '\\t', and else a space, and nothing after the end."
    source := "Lib/ast.py _pad_whitespace docstring"
    status := .proven
    prop := ``Any.PadExact
    thm := some ``Any.padExact_proven
    notes := "AnyLaw.lean; difftest/pygrammar_unparse_any.py. Its only caller, get_source_segment, passes a str. " ++
      "Wrong functions refuted: always a space, only the tabs kept, the source as it is, the padding reversed." },
  { id := "pygrammar-ast-docstring-twins"
    pyFile := "Lib/ast.py"
    pyFns := ["_PyAST_GetDocString"]
    statement := "get_docstring(clean=False), Unparser.get_raw_docstring and C " ++
      "_PyAST_GetDocString find the same docstring in every body."
    source := "Lib/_ast_unparse.py: 'Logic mirrored from _PyAST_GetDocString'"
    status := .proven
    prop := ``DocstringTwins
    thm := some ``docstringTwins_proven },
  { id := "pygrammar-ast-literal-eval"
    pyFile := "Lib/ast.py"
    pyFns := []
    statement := "literal_eval refuses every call with arguments."
    source := "Lib/ast.py literal_eval docstring"
    status := .proven
    prop := ``LiteralRefusesCalls
    thm := some ``literalRefusesCalls_proven }
]

end PyLean.PyGrammar.Unparse
