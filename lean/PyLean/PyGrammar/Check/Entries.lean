import PyLean.Registry
import PyLean.PyGrammar.RowNames
import PyLean.PyGrammar.Check.FoldProps
import PyLean.PyGrammar.Check.NullSites
import PyLean.PyGrammar.Check.TableCovers
import PyLean.PyGrammar.Check.Targets
import PyLean.PyGrammar.Check.Constant
import PyLean.PyGrammar.Check.CfWarn
import PyLean.PyGrammar.Check.FormatTwin
import PyLean.PyGrammar.Check.Fuel
import PyLean.PyGrammar.Check.Tree.Wrong
import PyLean.PyGrammar.Check.FoldWrong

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
  { id := "pygrammar-check-cf-warnings"
    pyFile := "Python/ast_preprocess.c"
    pyFns := Rows.check_cf_warnings
    statement := "For every tree, optimize level, future flag, syntax-check mode, warning switch, " ++
      "warnings machinery and C stack, _PyAST_Preprocess emits exactly the PEP 765 warnings of the " ++
      "walk spec wMod retImpl, in walk order, with message \"'<kw>' in a 'finally' block\" and the " ++
      "statement's lineno, col_offset+1, end_lineno, end_col_offset+1; it fails exactly at the first " ++
      "step that raises (a SyntaxWarning as a SyntaxError at the same place, any other warning " ++
      "exception as itself, the RecursionError of ENTER_RECURSIVE on a stmt/expr/pattern node as " ++
      "itself), with no later warning; otherwise it returns the tree of the quiet fold, with no " ++
      "__debug__ load left when folding is on."
    source := "PEP 765; Python/ast_preprocess.c:29-32, 36-107, 719-722, 818-823, 975-996 against the walk"
    status := .proven
    prop := ``CfWarningsImpl
    thm := some ``cfWarningsImpl_proven
    notes := "Unfolds get_cf_finally_top, push/pop_cf_context (the array, slot 0 unused), " ++
      "control_flow_in_finally_warning, before_return, before_loop_exit and _PyAST_Preprocess " ++
      "(the 0/1 of before_* now aborts the walk through nodeEnter/stop, and stop gives the error). " ++
      "Wrong functions that fail it: preVisit discarding the before_* result (the walk goes on after " ++
      "a raising filter: later warnings appear); _PyAST_Preprocess returning ok on 0; " ++
      "before_loop_exit testing in_funcdef; " ++
      "top read at slot used-1; pop without decrement; col_offset without +1; no ENTER_RECURSIVE " ++
      "check, or one on arguments/keyword nodes; a returned tree that skips folding. The stack " ++
      "check is an oracle on the node path, since 3.15.2 compares stack addresses. Difftest " ++
      "check.cfwarn compares warnings, the SyntaxError of filter 'error' (whole run or per line) " ++
      "and the RecursionError of deep BinOp chains in a 128 KiB thread with compile() on 3.15.2." },
  { id := "pygrammar-check-cf-warnings-pep"
    pyFile := "Python/ast_preprocess.c"
    pyFns := Rows.check_cf_warnings_pep
    statement := "_PyAST_Preprocess warns for a return exactly when the nearest enclosing context " ++
      "that is not a loop is a finally block (PEP 765's reading)."
    source := "PEP 765: return, break or continue that would exit a finally block"
    status := .refuted
    prop := ``CfWarningsPep
    thm := some ``cfWarningsPep_refuted'
    bug := some "pygrammar-check-pep765-return-in-loop"
    notes := "A return in a for loop inside a finally block gets no warning: the loop's context " ++
      "hides the finally one from before_return. The counterexample runs push/pop_cf_context, " ++
      "get_cf_finally_top and before_return but not control_flow_in_finally_warning (no warning " ++
      "is made). Duplicate of python/cpython#162575." },
  { id := "pygrammar-check-format-fold-twin"
    pyFile := "Python/ast_preprocess.c"
    pyFns := Rows.check_format_fold_twin
    statement := "When fold_binop turns 'fmt' % (items) into a JoinedStr, that f-string, with each " ++
      "item an int, bool, float, str or None evaluated without side effects, gives what " ++
      "PyUnicode_Format gives (same text or same exception), unless % runs out of writer memory; " ++
      "every format of literals (%% for %) and conversions [-+ #0]* width(1-2 digits) " ++
      "precision(. and 0-2 digits) s/r/a with as many unstarred items is folded outside syntax-check " ++
      "mode; a third width or precision digit or another conversion character, after any accepted " ++
      "prefix, keeps the BinOp whatever follows; a starred item anywhere keeps the BinOp; and " ++
      "fold_binop changes nothing but a str % tuple outside syntax-check mode."
    source := "twin: the fold (Python/ast_preprocess.c:157-393) against Objects/unicode_format.c " ++
      "and the f-string opcodes (Python/bytecodes.c:5873-5904)"
    status := .proven
    prop := ``FormatFoldTwin
    thm := some ``formatFoldTwin_proven
    notes := "Parts: parse_agree (simple_format_arg_parse reads as unicode_format_arg_parse), " ++
      "lit_run (parse_literal's text is what the run-time loop writes up to a lone %), parse_spec " ++
      "and output_pad/internal_pad (the spec parse_format writes pads and cuts as %). Wrong functions " ++
      "that fail it: a fold that never folds or always folds (Folds, Starred, Rejects); has_starred " ++
      "testing only the first item; parse_literal without the %% replacement or stopping at %% " ++
      "(Folds over dbl literals); simple_format_arg_parse refusing a flag, width or precision " ++
      "(Folds), or accepting a third digit or %d (Rejects); fold_binop folding in syntax-check mode, " ++
      "or for an operator other than Mod or a non-Tuple right operand (Folds/Only); width spec " ++
      "without '>' (left-aligns); '>' kept with '-'; precision dropped. " ++
      "Set aside, with records: evaluation order (pygrammar-check-format-fold-eval-order) and str " ++
      "subclasses with __format__ (pygrammar-check-format-fold-str-subclass)." },
  { id := "pygrammar-check-stmt-seq-remove"
    pyFile := "Python/ast_preprocess.c"
    pyFns := Rows.check_stmt_seq_remove
    statement := "stmt_seq_remove_item removes exactly the statement at idx, keeping the rest in " ++
      "order, and fails for an index past the end."
    source := "invariant of the shifting loop, Python/ast_preprocess.c:427-439"
    status := .proven
    prop := ``StmtSeqRemove
    thm := some ``stmtSeqRemove_proven
    notes := "Wrong functions that fail it: dropping the last statement; shifting from idx+1 " ++
      "(removes the next one); succeeding with the list unchanged past the end." },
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
  { id := "pygrammar-check-format-args"
    pyFile := "Python/ast_preprocess.c"
    pyFns := Rows.check_format_args
    statement := "The '%' fold puts each tuple item in exactly one FormattedValue."
    source := "invariant"
    status := .proven
    prop := ``FormatUsesEveryArg
    thm := some ``formatUsesEveryArg_proven },
  { id := "pygrammar-check-make-const"
    pyFile := "Python/ast_preprocess.c"
    pyFns := Rows.check_make_const
    statement := "make_const, for every node and every outcome of the computation of its value: a " ++
      "value makes the node Constant(value, kind=NULL) at the node's own location; a " ++
      "KeyboardInterrupt is raised; any other exception is cleared and the node is as " ++
      "before. For Name('__debug__', Load) outside syntax-check mode the value is True at " ++
      "optimize level 0 and False at every other."
    source := "Python/ast_preprocess.c:133-153, :621-631"
    status := .proven
    prop := ``MakeConstSpec
    thm := some ``makeConstSpec_proven
    notes := "The uses in fold_const_match_patterns are pygrammar-check-match-literal-fold. An " ++
      "exception is known by its class name, so a subclass of KeyboardInterrupt is out of " ++
      "scope; so is a failed _PyArena_AddPyObject (memory). Wrong functions refuted in " ++
      "Check/FoldWrong.lean (makeConst_wrong, expr_wrong): every exception let through, " ++
      "every one cleared, Constant(None) for a failed computation, the location lost, the " ++
      "node never replaced; True and False exchanged, always False." },
  { id := "pygrammar-check-match-literal-fold"
    pyFile := "Python/ast_preprocess.c"
    pyFns := Rows.check_match_literal_fold
    statement := "fold_const_match_patterns returns 1 for every expression and state, and its result " ++
      "is the only one the relation Lit allows: nothing changes in syntax-check mode; -c " ++
      "and +c with a Constant c become PyNumber_Negative / PyNumber_Positive of it; in a + " ++
      "c and a - c the left operand is folded first, in place, and if it is then a Constant " ++
      "the whole becomes PyNumber_Add / PyNumber_Subtract of the two, at the expression's " ++
      "location; an operation that raises stays, around the folded left operand; any other " ++
      "expression is left alone. The constants, for the operands the validator admits: " ++
      "exact int negation, sign bits flipped for float and complex, a + z = (a+re, im) and " ++
      "a - z = (a-re, -im) correctly rounded for any real part re, OverflowError for an int " ++
      "past the largest double."
    source := "Python/ast_preprocess.c:861-899; Objects/complexobject.c:31-78, 696-732; " ++
      "Python/ast.c:419-483"
    status := .proven
    prop := ``MatchLiteralFold
    thm := some ``matchLiteralFold_proven
    notes := "The sign and payload of a NaN are not modelled. Difftest check.preprocess builds " ++
      "value patterns by hand (any complex constant, huge ints, signed zeros, infinities) " ++
      "in nested patterns. Wrong functions refuted in Check/FoldWrong.lean (lit_wrong): " ++
      "identity, 1+(3+4j) kept, signed left operand not folded, ~1 folded, folding in " ++
      "syntax-check mode, the unfolded left operand put back when the sum raises, that " ++
      "exception let out." },
  { id := "pygrammar-check-remove-docstring"
    pyFile := "Python/ast_preprocess.c"
    pyFns := Rows.check_remove_docstring
    statement := "remove_docstring at index 0: a body of one statement at l becomes exactly [Pass] at " ++
      "(l.lineno, l.col_offset, l.lineno, l.col_offset + 4); from a longer body exactly the " ++
      "first statement goes."
    source := "Python/ast_preprocess.c:441-464"
    status := .proven
    prop := ``RemoveDocstringSpec
    thm := some ``removeDocstringSpec_proven
    notes := "astfold_body, the only caller, passes index 0. Wrong functions refuted in " ++
      "Check/FoldWrong.lean (removeDocstring_wrong): identity, one Pass whatever follows, " ++
      "the last statement removed, an empty body, the Pass as long as the docstring." },
  { id := "pygrammar-check-parse-format"
    pyFile := "Python/ast_preprocess.c"
    pyFns := Rows.check_parse_format
    statement := "parse_format of the text after a % and the item it takes: NULL when " ++
      "simple_format_arg_parse refuses the text or the conversion is not s, r or a; else " ++
      "FormattedValue(item, conversion character, format_spec) at the item's location and " ++
      "the rest of the text, with format_spec NULL when neither width nor precision is " ++
      "given, and otherwise a Constant of '>' (a width without the - flag), the width, '.' " ++
      "and the precision, each when given, with every position -1."
    source := "Python/ast_preprocess.c:275-316"
    status := .proven
    prop := ``ParseFormatSpec
    thm := some ``parseFormatSpec_proven
    notes := "How the text is read is pygrammar-check-format-fold-twin. The width 0 writes no '>' " ++
      "(:285), as the source has it. Wrong functions refuted in Check/FoldWrong.lean " ++
      "(parseFormat_wrong): never folding, another location, an empty Constant for an " ++
      "absent spec, the spec at the item's location, the wrong conversion, the item lost." },
  { id := "pygrammar-check-walkers-exact"
    pyFile := "Python/ast_preprocess.c"
    pyFns := Rows.check_walkers_exact
    statement := "Each walker, on every tree of its ASDL type and in any state with no exception set " ++
      "(any optimize level, mode, future flag, warning switch, warnings machinery and C " ++
      "stack): the relation Pre has exactly one result for the tree, the steps of that " ++
      "result (recursion checks and PEP 765 warnings) are handed over in order until one " ++
      "raises, the walker returns 0 exactly when one did, and otherwise the tree is the " ++
      "result. Pre has one clause per node kind that names the children walked and their " ++
      "order, the fields left alone, the context each body is in, and what is folded."
    source := "Python/ast_preprocess.c:466-494, 518-968, clause by clause in Check/WalkSpec.lean"
    status := .proven
    prop := ``WalkersExact
    thm := some ``walkersExact_proven
    notes := "Pre is written from the C cases, without the table visits and without fuel. " ++
      "Hypotheses: the tree has ASDL shape (okOne; the difftest checks it on every tree) " ++
      "and the state invariants (the array holds the contexts, no exception set). " ++
      "astfold_body is the body of functions and classes: the docstring dropped at level 2, " ++
      "the statements walked, a string that is first only then hidden in a JoinedStr. " ++
      "fold_binop is applied by name; its result is pygrammar-check-format-fold-twin. Wrong " ++
      "functions refuted in Check/FoldWrong.lean, at least three per walker: the identity, " ++
      "folding every name, a child skipped, dropped or walked out of order, a field walked " ++
      "that C leaves alone (NamedExpr target, annotations under the future import, a " ++
      "MatchValue value), finally or loop contexts opened too early or closed too late, " ++
      "docstrings kept, emptied or not hidden." },
  { id := "pygrammar-check-preprocess-exact"
    pyFile := "Python/ast_preprocess.c"
    pyFns := Rows.check_preprocess_exact
    statement := "_PyAST_Preprocess, for every module of ASDL shape, optimize level, future flag, " ++
      "mode, warning switch, warnings machinery and C stack: PreMod has exactly one result " ++
      "and one list of steps; the warnings are those of the steps up to the first that " ++
      "raises, that exception is the outcome, and with none the outcome is the result. " ++
      "Module is walked as a body (docstring dropped at level 2, a new leading string " ++
      "hidden), Interactive statement by statement without the docstring rules, Expression " ++
      "as its expression, FunctionType is unchanged, and type_ignores are kept."
    source := "Python/ast_preprocess.c:466-516, 974-996"
    status := .proven
    prop := ``ModuleExact
    thm := some ``moduleExact_proven
    notes := "No fuel hypothesis: the model's fuel is proved enough. Wrong functions refuted in " ++
      "Check/FoldWrong.lean (mod_wrong, body_wrong): the identity, Interactive walked as a " ++
      "body, type_ignores dropped, FunctionType walked, Expression not walked, Module " ++
      "without the docstring rules." },
  { id := "pygrammar-check-syntax-only-identity"
    pyFile := "Python/ast_preprocess.c"
    pyFns := Rows.check_syntax_only_identity
    statement := "With syntax_check_only and optimize < 2, the fold leaves every tree unchanged."
    source := "Python/compile.c _PyCompile_AstPreprocess no_const_folding"
    status := .proven
    prop := ``SyntaxOnlyIdentity
    thm := some ``syntaxOnlyIdentity_proven },
  { id := "pygrammar-tree-names"
    pyFile := "Python/ast.c"
    pyFns := ["validate_name", "validate_capture", "_validate_nonempty_seq", "validate_import_names"]
    statement := "validate_name raises ValueError \"identifier field can't represent 'X' constant\" for X = " ++
      "None, True, False and accepts every other name. validate_capture raises \"can't capture " ++
      "name '_' in patterns\" for '_' and is validate_name otherwise. _validate_nonempty_seq " ++
      "raises ValueError 'empty <what> on <owner>' for an empty list and accepts any other. " ++
      "validate_import_names raises that text, then checks name and asname of each alias in " ++
      "order, and accepts when all hold."
    source := "Python/ast.c:52-69, :541-549, :704-728"
    status := .proven
    prop := ``Tree.ValidateNamesSpec
    thm := some ``Tree.validateNamesSpec_proven
    notes := "Difftest pygrammar --part tree compiles trees with several faults and compares type and " ++
      "text. Wrong functions refuted in Check/Tree/Wrong.lean: always accept, always raise, " ++
      "and one text for all names, TypeError, '_' let through, constants let through as " ++
      "captures, the two words exchanged, asname unchecked, all names before any asname. The " ++
      "Py_FatalError for a name that is not an exact str is not modelled: obj2ast_identifier " ++
      "refuses one." },
  { id := "pygrammar-tree-expr"
    pyFile := "Python/ast.c"
    pyFns := ["validate_expr", "validate_exprs", "validate_comprehension", "validate_keywords", "validate_args", "validate_arguments"]
    statement := "For every tree, context and stack-check outcome, validate_expr, validate_exprs, " ++
      "validate_comprehension, validate_keywords, validate_args and validate_arguments: each " ++
      "is the outcome of the checks the table of Check/Tree/Spec.lean lists for its argument, " ++
      "in C's order: it accepts and all hold, or it raises the exception (type and exact text) " ++
      "of a check that fails while all before it hold. Included: position, then the stack " ++
      "check, then the name, then the context; TypeError for a Constant of another type; " ++
      "RecursionError."
    source := "Python/ast.c:72-110, :128-154, :210-412, :997-1014"
    status := .proven
    prop := ``Tree.ValidateExprSpec
    thm := some ``Tree.validateExprSpec_proven
    notes := "Trees are those obj2ast builds, one Lean type per ASDL type. Type invariant: no None in " ++
      "a list of patterns, mapping keys, keyword attributes or handlers; what happens there is " ++
      "on record in pygrammar-check-no-null-deref. The stack check is an oracle over the C " ++
      "functions in progress; through compile() obj2ast's own check fires first on deep nodes, " ++
      "so only nested constants show it. Difftest pygrammar --part tree compiles trees with " ++
      "several faults and compares type and text. Wrong functions refuted in " ++
      "Check/Tree/Wrong.lean: always accept, always raise, and no stack check or an early one, " ++
      "context before name, operands before comparators, any constant accepted, null_ok or ctx " ++
      "ignored, the last failure, the iterable before the target, a keyword's name or position " ++
      "checked, defaults counted first, None in kw_defaults refused." },
  { id := "pygrammar-tree-literals"
    pyFile := "Python/ast.c"
    pyFns := ["ensure_literal_number", "ensure_literal_signed", "ensure_literal_complex"]
    statement := "ensure_literal_number holds exactly for a constant of exact type int or float (if reals " ++
      "are allowed) or complex (if imaginary ones are); ensure_literal_signed exactly for one " ++
      "unary minus or plus on such a constant; ensure_literal_complex exactly for a sum or " ++
      "difference of a real constant, signed or not, and an unsigned complex constant."
    source := "Python/ast.c:419-483"
    status := .proven
    prop := ``Tree.EnsureLiteralSpec
    thm := some ``Tree.ensureLiteralSpec_proven
    notes := "Quantified over every expression and both flags. The C asserts on the kind of the " ++
      "argument are answers of no in the model. Wrong functions refuted in " ++
      "Check/Tree/Wrong.lean: constant ones, bool or a subclass of int as a number, float left " ++
      "out, flags ignored, unary plus refused, any unary operator, Sub refused, a signed left " ++
      "operand refused, a complex left operand accepted." },
  { id := "pygrammar-tree-pattern"
    pyFile := "Python/ast.c"
    pyFns := ["validate_pattern_match_value", "validate_pattern", "validate_patterns"]
    statement := "For every tree, star_ok and stack-check outcome, validate_pattern_match_value, " ++
      "validate_pattern and validate_patterns: each is the outcome of the checks the table of " ++
      "Check/Tree/Spec.lean lists for its argument, in C's order: it accepts and all hold, or " ++
      "it raises the exception (type and exact text) of a check that fails while all before it " ++
      "hold. Included: TypeError for a Constant of another type before the literal check, and " ++
      "RecursionError."
    source := "Python/ast.c:486-538, :552-701, :1017-1027"
    status := .proven
    prop := ``Tree.ValidatePatternSpec
    thm := some ``Tree.validatePatternSpec_proven
    notes := "Trees are those obj2ast builds, one Lean type per ASDL type. Type invariant: no None in " ++
      "a list of patterns, mapping keys, keyword attributes or handlers; what happens there is " ++
      "on record in pygrammar-check-no-null-deref. The stack check is an oracle over the C " ++
      "functions in progress; through compile() obj2ast's own check fires first on deep nodes, " ++
      "so only nested constants show it. Difftest pygrammar --part tree compiles trees with " ++
      "several faults and compares type and text. Wrong functions refuted in " ++
      "Check/Tree/Wrong.lean: always accept, always raise, and the constant's type unchecked, " ++
      "one text for all, f-strings refused, no stack check, star_ok ignored either way, " ++
      "mapping keys before rest, the missing name of MatchAs found after its pattern, the " ++
      "class root unchecked, the last failure." },
  { id := "pygrammar-tree-stmt"
    pyFile := "Python/ast.c"
    pyFns := ["validate_stmt", "validate_stmts", "validate_body", "validate_assignlist", "validate_typeparam", "validate_type_params"]
    statement := "For every tree and stack-check outcome, validate_stmt, validate_stmts, validate_body, " ++
      "validate_assignlist, validate_typeparam and validate_type_params: each is the outcome " ++
      "of the checks the table of Check/Tree/Spec.lean lists for its argument, in C's order: " ++
      "it accepts and all hold, or it raises the exception (type and exact text) of a check " ++
      "that fails while all before it hold. Included: body before name, a None type parameter " ++
      "skipped, RecursionError."
    source := "Python/ast.c:731-994, :1030-1068"
    status := .proven
    prop := ``Tree.ValidateStmtSpec
    thm := some ``Tree.validateStmtSpec_proven
    notes := "Trees are those obj2ast builds, one Lean type per ASDL type. Type invariant: no None in " ++
      "a list of patterns, mapping keys, keyword attributes or handlers; what happens there is " ++
      "on record in pygrammar-check-no-null-deref. The stack check is an oracle over the C " ++
      "functions in progress; through compile() obj2ast's own check fires first on deep nodes, " ++
      "so only nested constants show it. Difftest pygrammar --part tree compiles trees with " ++
      "several faults and compares type and text. Wrong functions refuted in " ++
      "Check/Tree/Wrong.lean: always accept, always raise, and empty targets or bodies " ++
      "accepted, the owner ignored, Load for targets, a None statement skipped, name before " ++
      "body, orelse before finalbody, annotation before value, TryStar as Try, a type " ++
      "parameter's name unchecked, default before bound, a None type parameter refused." },
  { id := "pygrammar-tree-validate"
    pyFile := "Python/ast.c"
    pyFns := ["_PyAST_Validate"]
    statement := "For every module and stack-check outcome, _PyAST_Validate is the outcome of the checks " ++
      "the table of Check/Tree/Spec.lean lists for its argument, in C's order: it accepts and " ++
      "all hold, or it raises the exception (type and exact text) of a check that fails while " ++
      "all before it hold."
    source := "Python/ast.c:1071-1098"
    status := .proven
    prop := ``Tree.ValidateModuleSpec
    thm := some ``Tree.validateModuleSpec_proven
    notes := "Trees are those obj2ast builds, one Lean type per ASDL type. Type invariant: no None in " ++
      "a list of patterns, mapping keys, keyword attributes or handlers; what happens there is " ++
      "on record in pygrammar-check-no-null-deref. The stack check is an oracle over the C " ++
      "functions in progress; through compile() obj2ast's own check fires first on deep nodes, " ++
      "so only nested constants show it. This model has no fuel; pygrammar-check-validate-fuel " ++
      "is about the older one. Difftest pygrammar --part tree compiles trees with several " ++
      "faults and compares type and text. Wrong functions refuted in Check/Tree/Wrong.lean: " ++
      "always accept, always raise, and Expression in Store, returns before argtypes, None in " ++
      "argtypes accepted, an empty module refused." },
  { id := "pygrammar-check-validate-fuel"
    pyFile := "Python/ast.c"
    pyFns := []
    statement := "The fuel of the validator over generic trees suffices: it never runs out, for any tree."
    source := "invariant"
    status := .proven
    prop := ``ValidateFuel
    thm := some ``validateFuel_proven
    notes := "About our model only, so it credits no row." },
  { id := "pygrammar-tree-docstring"
    pyFile := "Python/ast.c"
    pyFns := ["_PyAST_GetDocString"]
    statement := "_PyAST_GetDocString gives an object exactly when the first statement is an expression " ++
      "statement of a constant that is an exact str, and that object; NULL otherwise. " ++
      "ast.get_docstring(clean=False) and _ast_unparse.get_raw_docstring give it exactly when " ++
      "it is an instance of str. So C and Python differ exactly when it is an instance of a " ++
      "proper subclass of str; on a body that _PyAST_Validate accepts they agree."
    source := "Python/ast.c:1101-1115; Lib/ast.py:330-351; Lib/_ast_unparse.py:158-172"
    status := .proven
    prop := ``Tree.DocStringSpec
    thm := some ``Tree.docStringSpec_proven
    notes := "Three separate models. On 3.15.2 ast.get_docstring finds a docstring of a str subclass " ++
      "and compile() of the same tree raises TypeError from validate_constant, so the " ++
      "difference is not visible in compiled code. Wrong functions refuted in " ++
      "Check/Tree/Wrong.lean: always NULL, always an object, isinstance for the exact check, " ++
      "bytes accepted, the last statement read. Difftest: check.docstring cases of --part " ++
      "tree." }
]

end PyLean.PyGrammar.Check
