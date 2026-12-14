import PyLean.Registry
import PyLean.PyGrammar.AstLib.IterProps
import PyLean.PyGrammar.AstLib.LocProps
import PyLean.PyGrammar.AstLib.VisitProps
import PyLean.PyGrammar.AstLib.MiscProps
import PyLean.PyGrammar.AstLib.CompareProps
import PyLean.PyGrammar.AstLib.ExtSliceProps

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
      "decline) and take a fallible bool() of the result."
    source := "Lib/ast.py:436-515"
    status := .proven
    prop := ``CompareSpec
    thm := some ``compareSpec_proven },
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
    thm := some ``extSliceSpec_proven }
]

end PyLean.PyGrammar.AstLib
