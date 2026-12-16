import PyLean.Registry
import PyLean.PyGrammar.RowNames
import PyLean.PyGrammar.Check.FoldProps
import PyLean.PyGrammar.Check.NullSites
import PyLean.PyGrammar.Check.TableCovers
import PyLean.PyGrammar.Check.Targets
import PyLean.PyGrammar.Check.Constant

/-! Registry entries for the `Check` part of `PyGrammar`. -/

namespace PyLean.PyGrammar.Check

open PyLean.Registry

def entries : List Entry := [
  { id := "pygrammar-check-validate-constant"
    pyFile := "Python/ast.c"
    pyFns := ["validate_constant"]
    statement := "validate_constant, for every object and every stack-check outcome, is the first failure " ++
      "of the pre-order walk: each exact tuple or frozenset is entered (the recursion check at its depth) " ++
      "before its items in iteration order; a leaf passes when it is None, Ellipsis, a bool, or of exact " ++
      "type int, float, complex, str or bytes, else TypeError('got an invalid type in Constant: ' + the " ++
      "part of tp_name after its last dot). Subclasses are rejected by their own name; _PyType_Name keeps " ++
      "a dotless name and drops up to the last dot. Every PyConst of the tree model passes."
    source := "Python/ast.c:157-207; Objects/typeobject.c:1543-1554; ast docs (Constant values)"
    status := .proven
    prop := ``ValidateConstantSpec
    thm := some ``validateConstantSpec_proven
    notes := "Run on 3.15.2 through compile(ast.Expression(ast.Constant(v))): None, ..., True, 1, 1.5, 1j, " ++
      "'s', b'b', nested tuples and frozensets pass; [] gives 'list', MyInt(1) 'MyInt', " ++
      "collections.OrderedDict() 'OrderedDict', a class named 'a.b' 'b', Outer.Inner() 'Inner', " ++
      "(object(), []) 'object', frozenset({object()}) 'object'. Wrong bodies rejected: PyLong_Check for " ++
      "CheckExact (MyInt accepted), the full tp_name or __qualname__, no recursion into frozenset, the " ++
      "last bad item. Difftest pygrammar --part const compiles hand-built Constants of nested objects. " ++
      "The stack check is an oracle; MemoryError of GetIter is not modelled." },
  { id := "pygrammar-check-expr-context-name"
    pyFile := "Python/ast.c"
    pyFns := ["expr_context_name"]
    statement := "expr_context_name gives the ast class names Load, Store and Del (pairwise different), " ++
      "as validate_expr shows them: a List whose own context differs from the required one gives " ++
      "'expression must have <ctx> context but has <own> instead', and any non-target node in a Store " ++
      "or Del context 'expression which can't be assigned to in <ctx> context', for every tree and fuel."
    source := "Python/ast.c:113-125, :243-255; Parser/Python.asdl"
    status := .proven
    prop := ``ExprContextNameSpec
    thm := some ``exprContextNameSpec_proven
    notes := "Run on 3.15.2: compile of ast.List(ctx=Store()) in a Load context gives 'expression must " ++
      "have Load context but has Store instead'; ast.Constant in Del gives 'expression which can't be " ++
      "assigned to in Del context'. Wrong bodies rejected: Store and Del swapped, lower-case names, " ++
      "'Delete' for Del, the required context printed twice. Difftest pygrammar --part check covers " ++
      "both messages on mutated trees." },
  { id := "pygrammar-check-try-twin"
    pyFile := "Python/ast.c"
    pyFns := Rows.check_try_twin
    statement := "validate accepts the same handlers for Try and TryStar: for every handler " ++
      "tree, the two copies of the case in validate_stmt agree."
    source := "the implementation against itself"
    status := .refuted
    prop := ``TryHandlersTwin
    thm := some ``tryHandlersTwin_refuted
    bug := some "pygrammar-check-trystar-handlers" },
  { id := "pygrammar-check-no-null-deref"
    pyFile := "Python/ast.c"
    pyFns := Rows.check_no_null_deref
    statement := "On no tree does _PyAST_Validate dereference NULL."
    source := "invariant: no crash"
    status := .refuted
    prop := ``ValidateNoNullDeref
    thm := some ``validateNoNullDeref_refuted
    bug := some "pygrammar-check-none-in-list-segfault" },
  { id := "pygrammar-check-null-sites"
    pyFile := "Python/ast.c"
    pyFns := Rows.check_null_sites
    statement := "_PyAST_Validate dereferences NULL on a tree only if a None sits at one of its " ++
      "unchecked fields: Try or TryStar handlers, the patterns of MatchSequence, MatchOr, " ++
      "MatchMapping or MatchClass, MatchMapping keys, MatchClass kwd_attrs, or a required field."
    source := "invariant: no crash, exact form of pygrammar-check-none-in-list-segfault"
    status := .proven
    prop := ``NullSites
    thm := some ``nullSites_proven
    notes := "One direction: a None there can crash; the refutation shows one does. Proved " ++
      "over all 24 validators, so it also says every other path is free of this crash." },
  { id := "pygrammar-check-rejects"
    pyFile := "Python/ast.c"
    pyFns := Rows.check_rejects
    statement := "_PyAST_Validate accepts a tree only if every position of it satisfies the table " ++
      "`spec`: node rules (BoolOp arity, equal lengths in Dict and Compare, nonempty bodies and " ++
      "generators, Try shape, literal pattern shapes, positions, context, names), a None only " ++
      "where a list allows one, and the same for each child, for every tree."
    source := "invariant: the checks of Python/ast.c, each stated as a condition"
    status := .proven
    prop := ``ValidateRejects
    thm := some ``validateRejects_proven
    notes := "One direction: accepted implies in the table. That the table holds no rule the " ++
      "validators lack follows from this; that it omits none is checked for children by " ++
      "pygrammar-check-table-covers, and for node rules only by reading the table. Which check " ++
      "fails first and its message are the difftest's. expr_context_name and validate_constant " ++
      "are not credited: the first is message text, the second is modelled as always passing." },
  { id := "pygrammar-check-table-covers"
    pyFile := "Python/ast.c"
    pyFns := Rows.check_table_covers
    statement := "Every present child that Parser/Python.asdl gives a node of the right arity is " ++
      "listed in its row of the validator table, except NamedExpr.target."
    source := "Parser/Python.asdl, through the generated Ctor.fields"
    status := .proven
    prop := ``TableCovers
    thm := some ``tableCovers_proven
    notes := "A fact about the table of pygrammar-check-rejects, so it credits no row. The one " ++
      "exception is the refutation pygrammar-check-names-always." },
  { id := "pygrammar-check-targets"
    pyFile := "Parser/action_helpers.c"
    pyFns := Rows.check_targets
    statement := "A target for which _PyPegen_get_invalid_target finds nothing, as STAR_TARGETS or " ++
      "DEL_TARGETS, becomes under _PyPegen_set_expr_context a tree whose every target position " ++
      "passes the context switch of validate_expr."
    source := "the three implementations agreeing: Parser/action_helpers.c and Python/ast.c"
    status := .proven
    prop := ``TargetValidates
    thm := some ``targetValidates_proven
    notes := "TShape is the type invariant of parser output. FOR_TARGETS is out: it looks through " ++
      "`in`, which the rewrite does not. Vacuous alone for a get_invalid_target that blames " ++
      "everything; pygrammar-check-target-legal and pygrammar-check-invalid-target-first close " ++
      "that, and pygrammar-check-set-context-exact says what the rewrite computes." },
  { id := "pygrammar-check-set-context-exact"
    pyFile := "Parser/action_helpers.c"
    pyFns := Rows.check_set_context_exact
    statement := "_PyPegen_set_expr_context returns its argument with ctx on every position of " ++
      "the target spine (Name, Attribute, Subscript, Starred and the elements of Tuple and List, " ++
      "recursively) and every id, attr, value, slice, element (in order) and location kept; any " ++
      "other expression comes back as it was."
    source := "Parser/action_helpers.c:318 'equivalent to expr but with ctx as context'"
    status := .proven
    prop := ``SetContextExact
    thm := some ``setContextExact_proven
    notes := "The fuel is above the nesting of the tree; the call site passes 100000, and " ++
      "MAXSTACK keeps parser trees far below it. Recontext determines its result, so a body " ++
      "that drops an element or changes an id, slice or location fails it." },
  { id := "pygrammar-check-invalid-target-first"
    pyFile := "Parser/action_helpers.c"
    pyFns := Rows.check_invalid_target_first
    statement := "_PyPegen_get_invalid_target returns the leftmost subexpression of the target " ++
      "that cannot be a target, or NULL when there is none: names, attributes and subscripts " ++
      "are good, tuples and lists are looked into, a star is bad under del and looked through " ++
      "otherwise, a comparison is bad except that for a for target one whose first operator " ++
      "is in is looked through on its left and any other is not blamed, and everything else is " ++
      "bad."
    source := "Parser/action_helpers.c:1214-1269 and its comments at 1232-1236 and 1250-1252"
    status := .proven
    prop := ``InvalidTargetFirst
    thm := some ``invalidTargetFirst_proven
    notes := "The fuel is above the nesting of the tree, as for pygrammar-check-target-legal." },
  { id := "pygrammar-check-target-legal"
    pyFile := "Parser/action_helpers.c"
    pyFns := Rows.check_target_legal
    statement := "_PyPegen_get_invalid_target returns NULL for a STAR_TARGETS target built only " ++
      "from names, attributes, subscripts, stars, tuples and lists."
    source := "Parser/action_helpers.c:1215-1269, the converse of pygrammar-check-targets"
    status := .proven
    prop := ``LegalTargetAccepted
    thm := some ``legalTargetAccepted_proven
    notes := "The fuel bound is the tree's height; the call sites pass 100000." },
  { id := "pygrammar-check-set-context-last"
    pyFile := "Parser/action_helpers.c"
    pyFns := Rows.check_set_context_last
    statement := "Setting a context and then another gives the same tree as setting the second."
    source := "Parser/action_helpers.c:318 'equivalent to expr but with ctx as context'"
    status := .proven
    prop := ``SetContextLast
    thm := some ``setContextLast_proven },
  { id := "pygrammar-check-set-context-restores"
    pyFile := "Parser/action_helpers.c"
    pyFns := Rows.check_set_context_restores
    statement := "Changing the context of a tree and changing it back gives the tree."
    source := "Parser/action_helpers.c:318 'equivalent to expr but with ctx as context'"
    status := .proven
    prop := ``SetContextRestores
    thm := some ``setContextRestores_proven },
  { id := "pygrammar-check-names-always"
    pyFile := "Python/ast.c"
    pyFns := Rows.check_names_always
    statement := "A name refused as a plain expression is refused as a NamedExpr target."
    source := "the assert in Python/codegen.c:3298 (codegen_nameop)"
    status := .refuted
    prop := ``NamesAlwaysChecked
    thm := some ``namesAlwaysChecked_refuted
    bug := some "pygrammar-check-namedexpr-target" },
  { id := "pygrammar-check-fold-reaches"
    pyFile := "Python/ast_preprocess.c"
    pyFns := Rows.check_fold_reaches
    statement := "After folding, no Name('__debug__', Load) is left in any expression or pattern " ++
      "field of the module, except annotations under the __future__ import."
    source := "Python/ast_preprocess.c astfold_pattern 'We still recurse into all " ++
      "subexpressions and subpatterns anyway'"
    status := .refuted
    prop := ``FoldReachesAll
    thm := some ``foldReachesAll_refuted
    bug := some "pygrammar-check-debug-in-pattern" },
  { id := "pygrammar-check-fold-reaches-narrow"
    pyFile := "Python/ast_preprocess.c"
    pyFns := Rows.check_fold_reaches_narrow
    statement := "With MatchValue values and MatchMapping keys set aside, folding reaches every " ++
      "node-typed field of Python.asdl: no Name('__debug__', Load) survives anywhere else."
    source := "the implementation against Parser/Python.asdl"
    status := .refuted
    prop := ``FoldReachesNames
    thm := some ``foldReachesNames_refuted
    bug := some "pygrammar-check-fold-namedexpr-target"
    notes := "The NamedExpr case of astfold_expr folds the value only (Python/ast_preprocess.c:632-634), " ++
      "and validate_expr accepts a Load target (Python/ast.c:392-399), so the hand-built " ++
      "NamedExpr(Name('__debug__', Load), ...) keeps its target. The grammar builds Store targets only. " ++
      "pygrammar-check-fold-reaches-walked is the statement with that field set aside." },
  { id := "pygrammar-check-fold-reaches-walked"
    pyFile := "Python/ast_preprocess.c"
    pyFns := Rows.check_fold_reaches_walked
    statement := "With folding on, and with MatchValue values, MatchMapping keys, NamedExpr targets and, " ++
      "under the __future__ import, annotations set aside, folding reaches every node-typed field of " ++
      "Python.asdl in a module body: no Name('__debug__', Load) is left anywhere else in the folded tree."
    source := "the implementation against Parser/Python.asdl"
    status := .proven
    prop := ``FoldReachesWalked
    thm := some ``foldReachesWalked_proven
    notes := "Depends on each row of visits: dropping a field from a row breaks coverOK. The proof is " ++
      "the one pygrammar-check-fold-reaches-narrow had, with the NamedExpr target set aside. As there, " ++
      "the statement is about the nodes of the folded tree and does not say the walk keeps every node." },
  { id := "pygrammar-check-fold-docstring"
    pyFile := "Python/ast_preprocess.c"
    pyFns := Rows.check_fold_docstring
    statement := "Below optimize 2 folding keeps a body's docstring as it is and never creates " ++
      "one; at optimize 2 a folded body has no docstring at all."
    source := "Python/ast_preprocess.c astfold_body 'so that it is not mistaken for a docstring'"
    status := .proven
    prop := ``FoldKeepsDocstring
    thm := some ``foldKeepsDocstring_proven },
  { id := "pygrammar-check-validate-name"
    pyFile := "Python/ast.c"
    pyFns := Rows.check_validate_name
    statement := "validate_name refuses exactly None, True and False."
    source := "invariant"
    status := .proven
    prop := ``ValidateNameExact
    thm := some ``validateNameExact_proven },
  { id := "pygrammar-check-positions"
    pyFile := "Python/ast.c"
    pyFns := []
    statement := "For non-negative starts, VALIDATE_POSITIONS accepts exactly ordered ranges."
    source := "invariant"
    status := .proven
    prop := ``ValidatePositionsOrdered
    thm := some ``validatePositionsOrdered_proven },
  { id := "pygrammar-check-nonempty"
    pyFile := "Python/ast.c"
    pyFns := Rows.check_nonempty
    statement := "_validate_nonempty_seq accepts exactly non-empty sequences."
    source := "invariant"
    status := .proven
    prop := ``NonemptySeqExact
    thm := some ``nonemptySeqExact_proven },
  { id := "pygrammar-check-docstring-body"
    pyFile := "Python/ast_preprocess.c"
    pyFns := Rows.check_docstring_body
    statement := "Removing a docstring leaves a non-empty body, for a located first statement."
    source := "Python/ast_preprocess.c remove_docstring comment"
    status := .proven
    prop := ``DocstringRemovalKeepsBody
    thm := some ``docstringRemovalKeepsBody_proven },
  { id := "pygrammar-check-fold-value"
    pyFile := "Python/ast_preprocess.c"
    pyFns := Rows.check_fold_value
    statement := "Constant folding of match literals gives the constant PyNumber_Negative, " ++
      "PyNumber_Add or PyNumber_Subtract gives, at the node's location."
    source := "invariant: constant folding preserves value"
    status := .proven
    prop := ``FoldPreservesValue
    thm := some ``foldPreservesValue_proven },
  { id := "pygrammar-check-format-args"
    pyFile := "Python/ast_preprocess.c"
    pyFns := Rows.check_format_args
    statement := "The '%' fold puts each tuple item in exactly one FormattedValue."
    source := "invariant"
    status := .proven
    prop := ``FormatUsesEveryArg
    thm := some ``formatUsesEveryArg_proven },
  { id := "pygrammar-check-syntax-only-identity"
    pyFile := "Python/ast_preprocess.c"
    pyFns := Rows.check_syntax_only_identity
    statement := "With syntax_check_only and optimize < 2, the fold leaves every tree unchanged."
    source := "Python/compile.c _PyCompile_AstPreprocess no_const_folding"
    status := .proven
    prop := ``SyntaxOnlyIdentity
    thm := some ``syntaxOnlyIdentity_proven }
]

end PyLean.PyGrammar.Check
