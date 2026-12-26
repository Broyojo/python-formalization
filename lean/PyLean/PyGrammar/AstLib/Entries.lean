import PyLean.Registry
import PyLean.PyGrammar.AstLib.IterProps
import PyLean.PyGrammar.AstLib.LocProps
import PyLean.PyGrammar.AstLib.VisitProps
import PyLean.PyGrammar.AstLib.MiscProps
import PyLean.PyGrammar.AstLib.CompareProps
import PyLean.PyGrammar.AstLib.ExtSliceProps
import PyLean.PyGrammar.AstLib.LiteralExamples
import PyLean.PyGrammar.AstLib.DumpExamples
import PyLean.PyGrammar.AstLib.AstMain

/-! Registry entries for the object-heap models of the `Lib/ast.py` tree helpers. -/

namespace PyLean.PyGrammar.AstLib

open PyLean.Registry

def entries : List Entry := [
  { id := "pygrammar-astlib-iter-fields"
    pyFile := "Lib/ast.py"
    pyFns := ["iter_fields"]
    statement := "iter_fields(node) reads node._fields, then yields (name, getattr(node, name)) " ++
      "one field per next(), on the heap as it is then, skipping AttributeError (subclasses too) " ++
      "and propagating any other exception."
    source := "Lib/ast.py:304-313"
    status := .proven
    prop := ``IterFieldsSpec
    thm := some ``iterFieldsSpec_proven },
  { id := "pygrammar-astlib-iter-child-nodes"
    pyFile := "Lib/ast.py"
    pyFns := ["iter_child_nodes", "iter_fields"]
    statement := "iter_child_nodes(node) yields each node-valued field and each node item of " ++
      "list-valued fields, lazily, in field order, over the live list."
    source := "Lib/ast.py:316-327"
    status := .proven
    prop := ``IterChildNodesSpec
    thm := some ``iterChildNodesSpec_proven },
  { id := "pygrammar-astlib-walk"
    pyFile := "Lib/ast.py"
    pyFns := ["walk", "iter_child_nodes"]
    statement := "walk(node) pops the deque front, extends it with all of iter_child_nodes(node) " ++
      "before yielding, and so yields the tree in breadth-first levels."
    source := "Lib/ast.py:422-433"
    status := .proven
    prop := ``WalkStep
    thm := some ``walkStep_proven },
  { id := "pygrammar-astlib-copy-location"
    pyFile := "Lib/ast.py"
    pyFns := ["copy_location"]
    statement := "copy_location copies lineno, col_offset, end_lineno, end_col_offset in that " ++
      "order when both _attributes lists name it and the value is not None (end_* also when " ++
      "None but present), and returns new_node itself."
    source := "Lib/ast.py:229-243"
    status := .proven
    prop := ``CopyLocationSpec
    thm := some ``copyLocationSpec_proven },
  { id := "pygrammar-astlib-fix-missing-locations"
    pyFile := "Lib/ast.py"
    pyFns := ["fix_missing_locations", "iter_child_nodes"]
    statement := "fix_missing_locations fills absent lineno/col_offset and absent-or-None " ++
      "end_lineno/end_col_offset from the parent's values, starting from 1, 0, 1, 0, depth first."
    source := "Lib/ast.py:246-278"
    status := .proven
    prop := ``FixMissingSpec
    thm := some ``fixMissingSpec_proven },
  { id := "pygrammar-astlib-increment-lineno"
    pyFile := "Lib/ast.py"
    pyFns := ["increment_lineno", "walk"]
    statement := "increment_lineno adds n (with Python +) to lineno of TypeIgnore and of nodes " ++
      "listing it, and to a non-None end_lineno, node by node in walk order, returning node."
    source := "Lib/ast.py:281-301"
    status := .proven
    prop := ``IncrementLinenoSpec
    thm := some ``incrementLinenoSpec_proven },
  { id := "pygrammar-astlib-visit"
    pyFile := "Lib/ast.py"
    pyFns := ["NodeVisitor.visit"]
    statement := "visit calls getattr(self, 'visit_' + class name, self.generic_visit) and " ++
      "returns what it returns; only AttributeError of the lookup falls back."
    source := "Lib/ast.py:538-542"
    status := .proven
    prop := ``VisitSpec
    thm := some ``visitSpec_proven },
  { id := "pygrammar-astlib-generic-visit"
    pyFile := "Lib/ast.py"
    pyFns := ["NodeVisitor.generic_visit", "iter_fields"]
    statement := "NodeVisitor.generic_visit visits each node field and each node item of list " ++
      "fields (the live list), field by field, and returns None; exceptions propagate."
    source := "Lib/ast.py:544-552"
    status := .proven
    prop := ``NodeVisitorGenericSpec
    thm := some ``nodeVisitorGenericSpec_proven },
  { id := "pygrammar-astlib-transformer-generic-visit"
    pyFile := "Lib/ast.py"
    pyFns := ["NodeTransformer.generic_visit", "iter_fields"]
    statement := "NodeTransformer.generic_visit rebuilds list fields (drop None, keep nodes, " ++
      "extend with other results) assigned in place, and replaces or deletes node fields."
    source := "Lib/ast.py:591-611"
    status := .proven
    prop := ``NodeTransformerGenericSpec
    thm := some ``nodeTransformerGenericSpec_proven },
  { id := "pygrammar-astlib-parse"
    pyFile := "Lib/ast.py"
    pyFns := ["parse"]
    statement := "parse computes the compile flags from optimize > 0 and type_comments, " ++
      "checks a tuple feature_version's major is 3, and passes the same objects to compile."
    source := "Lib/ast.py:26-48"
    status := .proven
    prop := ``ParseSpec
    thm := some ``parseSpec_proven },
  { id := "pygrammar-astlib-splitlines"
    pyFile := "Lib/ast.py"
    pyFns := ["_splitlines_no_ff"]
    statement := "_splitlines_no_ff returns the successive matches of (.*?(?:\\r\\n|\\n|\\r|$)), " ++
      "ending with the empty match, cut to maxlines."
    source := "Lib/ast.py:355-371"
    status := .proven
    prop := ``SplitlinesSpec
    thm := some ``splitlinesSpec_proven },
  { id := "pygrammar-astlib-source-segment"
    pyFile := "Lib/ast.py"
    pyFns := ["get_source_segment", "_splitlines_no_ff"]
    statement := "get_source_segment reads the locations (None on AttributeError or None ends), " ++
      "then slices the UTF-8 bytes of the lines, padding the first line when padded."
    source := "Lib/ast.py:385-419"
    status := .proven
    prop := ``GetSourceSegmentSpec
    thm := some ``getSourceSegmentSpec_proven },
  { id := "pygrammar-astlib-get-docstring"
    pyFile := "Lib/ast.py"
    pyFns := ["get_docstring"]
    statement := "get_docstring rejects other node types with TypeError, returns the str " ++
      "object of a leading Expr(Constant(str)) or None, cleaned by inspect.cleandoc when clean."
    source := "Lib/ast.py:330-351"
    status := .proven
    prop := ``GetDocstringSpec
    thm := some ``getDocstringSpec_proven },
  { id := "pygrammar-astlib-compare"
    pyFile := "Lib/ast.py"
    pyFns := ["compare"]
    statement := "compare checks exact types, then fields (sentinel reads, lists by len and " ++
      "zip, leaves by type and ==), and only then attributes when compare_attributes is true " ++
      "(!=, no type test); == and != run the rich-comparison protocol (user __eq__/__ne__, " ++
      "reflected operand first for a subclass, object.__ne__ negating __eq__, identity when both " ++
      "decline) and take a fallible bool() of the result; builtin leaves compare exactly (numbers " ++
      "across types, NaN unequal), lists and tuples item by item with the identity shortcut, and " ++
      "dicts and sets by hash-table lookup in the other operand (dict_equal, set_issubset): an " ++
      "entry is compared only on an equal stored hash, the stored key the left operand of a " ++
      "fallible ==, in the probe order of the table its insertion history builds."
    source := "Lib/ast.py:436-515"
    status := .proven
    prop := ``CompareSpec
    thm := some ``compareSpec_proven
    notes := "Tables reuse CoreLibs/EnumDC/DcHashTab.lean (setInsertNew, dictInsertCombined) with lookups copied into Except Exn (AstLib/HashTab.lean); hashes and set insertion order are heap data. compare_examples and compare_leaf_examples run calls checked on 3.15.2." },
  { id := "pygrammar-astlib-extslice-new"
    pyFile := "Lib/ast.py"
    pyFns := ["ExtSlice.__new__"]
    statement := "ExtSlice(dims, **kwargs) runs list(dims) (exceptions propagate), then returns " ++
      "three new objects: a list of the items, a new Load and a new ast.Tuple whose __dict__ is " ++
      "elts, ctx, then the keywords in order; a field-name keyword or a non-attribute keyword " ++
      "raises the TypeError of ast_type_init for the first one."
    source := "Lib/ast.py:623-624"
    status := .proven
    prop := ``ExtSliceSpec
    thm := some ``extSliceSpec_proven },
  { id := "pygrammar-astlib-literal-eval"
    pyFile := "Lib/ast.py"
    pyFns := ["literal_eval"]
    statement := "literal_eval(x): for a str, x.lstrip(' \\t') (the same object when nothing is " ++
      "stripped) goes to parse(..., mode='eval') with its default arguments, so compile gets " ++
      "PyCF_ONLY_AST and feature_version -1; what compile raises propagates, and the tree's .body " ++
      "is converted by _convert_literal; an Expression (or subclass) has its .body converted; " ++
      "anything else is converted itself."
    source := "Lib/ast.py:51-64"
    status := .proven
    prop := ``LiteralEvalSpec
    thm := some ``literalEvalSpec_proven
    notes := "compile is a parameter (the reviewed parse row's model); concrete runs in convert_literal_examples." },
  { id := "pygrammar-astlib-convert-literal"
    pyFile := "Lib/ast.py"
    pyFns := ["_convert_literal"]
    statement := "_convert_literal(node) returns node.value (the same object) for a Constant; for a " ++
      "Dict whose len(keys) == len(values) (len may raise) a new dict built key, value, key, value " ++
      "in order through the rich-comparison hash protocol; a new tuple, list or set of the elts " ++
      "converted one at a time from a fallible iterator, the iterator's exception raised after the " ++
      "items before it are converted; set() for Call(Name(id == 'set'), [], []) with == on " ++
      "user objects; +x/-x of an exact int, float or complex Constant value; left +/- right for " ++
      "an exact int/float left converted from a Constant or UnaryOp and an exact complex right; " ++
      "otherwise ValueError('malformed node or string[ on line N]: repr(node)') with N the truthy " ++
      "lineno; every read and test happens in source order and its exception propagates."
    source := "Lib/ast.py:67-114"
    status := .proven
    prop := ``ConvSpec
    thm := some ``convSpec_proven
    notes := "MalformedSpec (malformedSpec_proven) states the error message; convert_literal_examples runs eight trees checked on 3.15.2." },
  { id := "pygrammar-astlib-dump"
    pyFile := "Lib/ast.py"
    pyFns := ["dump"]
    statement := "dump(node, annotate_fields, include_attributes, color=, indent=, show_empty=) " ++
      "picks the theme from bool(color), raises TypeError('expected AST, got ...') for a non-node, " ++
      "turns indent into None, a str or ' ' * indent (PyNumber_Multiply: a user __rmul__ first, " ++
      "then str's sq_repeat via __index__ / PyNumber_AsSsize_t, TypeError without nb_index; an " ++
      "exact int outside Py_ssize_t raises OverflowError with the message of the instruction's " ++
      "state: generic 'cannot fit ...', specialized str*int 'Python int too large ...'), then formats fields in _fields order: AttributeError on read sets keywords " ++
      "and skips, None with a None class default sets keywords and skips, unless show_empty a value " ++
      "== [] with a list[...] _field_types entry or a Load with an expr_context entry is skipped " ++
      "(buffered while positional; reading cls._field_types may raise), else formatted as " ++
      "name=value or positional after flushing the buffer; attributes only when include_attributes " ++
      "and _attributes; one line when all simple and at most three, else indented; lists, keyword, " ++
      "number and string constants in their theme colours, other values by repr."
    source := "Lib/ast.py:117-226"
    status := .proven
    prop := ``DumpSpec
    thm := some ``dumpSpec_proven
    notes := "The _colorize theme and the BINARY_OP state (BinOpState) are parameters; dump_examples and dump_indent_examples run calls checked on 3.15.2. Scope: an __rmul__ returning a non-str is not modelled." },
  { id := "pygrammar-astlib-dump-field-types"
    pyFile := "Lib/ast.py"
    pyFns := ["dump"]
    statement := "dump with default options never raises AttributeError for an AST instance whose " ++
      "fields all read as empty lists."
    source := "invariant (dump accepts any AST instance)"
    status := .refuted
    prop := ``DumpNoAttributeError
    thm := some ``dumpNoAttributeError_refuted
    bug := some "pygrammar-ast-dump-field-types" },
  { id := "pygrammar-ast-main", pyFile := "Lib/ast.py", pyFns := ["main"]
    statement := "main(args), whole body, for every world and list of arguments: after parse_args, all of sys.stdin.buffer ('-', named <stdin>) or of the file, opened 'rb' and closed whatever happens, is read; a non-empty --feature-version must be two int() texts around its first dot, else the parser's error with its exact text, SystemExit(2); then parse(source, name, mode, type_comments=, feature_version=, optimize=), can_colorize(file=sys.stdout), dump(tree, include_attributes=, color=, indent=, show_empty=) and print of its result. An exception of any step is the outcome. The defaults are '-', exec, type comments on, no attributes, indent 3, no version, optimize -1, show_empty off."
    source := "Lib/ast.py:663-715; Lib/argparse.py:2148-2504, :2536-2958", status := .proven
    prop := ``AstMain.MainLaw, thm := some ``AstMain.mainLaw_proven
    notes := "parse, dump and can_colorize are calls that give or raise anything. argparse is the mirror of CoreLibs/Cli/Argparse.lean for this parser (abbreviations, -xyz chains, '=' arguments, --, negative numbers, mutual exclusion, conversions and their messages); int(), float(), \\d, difflib's suggestion and the layout of usage and help stay parameters. No other function satisfies the statement. Difftest difftest/climain_diff.py replays recorded runs in which any operation may raise. Limits: the imports do not fail, gettext gives the English messages, args is None or a list of exact str, __exit__ of the file is false." },
  { id := "pygrammar-ast-main-wrong", pyFile := "Lib/ast.py", pyFns := ["main"]
    statement := "Not main: --no-type-comments turned round, '-' as the name of stdin, indent 2, any mode accepted, a wrong version ignored, version 3 read as 3.0."
    source := "Lib/ast.py:663-715", status := .proven
    prop := ``AstMain.MainWrong, thm := some ``AstMain.mainWrong_proven
    notes := "Each is refuted on one command line." }
]

end PyLean.PyGrammar.AstLib
