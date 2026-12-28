import PyLean.Registry
import PyLean.PyGrammar.Peg.Rules.WholeWrong

/-! Registry entries for the rules stated whole (`Whole.lean`, `WholeHelpers.lean`,
`WholeRules1.lean` to `WholeRules4.lean`), one for each rule. -/

namespace PyLean.PyGrammar.Peg

open PyLean.Registry

private def wholeNote : String :=
  "The statement lists each alternative of the rule's text (its items with lookaheads, options and " ++
  "cuts, the invalid_ guard, and its action as the node it builds or the exception it raises); " ++
  "sub-rules are callRule on their own rules, with entries of their own; Miss and AllMiss define a " ++
  "missing part. Wrong functions proven to fail, by the shape of the rule (WholeWrong.lean, 22): a " ++
  "required part made optional, one not required, the mark not put back, an alternative too many or " ++
  "left out, a neighbouring rule's keyword, a stored value not looked up, a left-recursive rule that " ++
  "stops at its first seed or keeps a round that does not end further on, a loop that stops after " ++
  "one round or passes over other tokens, a gather with another separator or without its first item. " ++
  "Limits: the C-stack half of _Pypegen_stack_overflow is not modelled; the alternatives are stated " ++
  "as calls of the sub-rules, not unfolded. Difftest mend_gram_diff.py: sentences for every " ++
  "alternative of the rule, whole and with a part missing, doubled, replaced or exchanged, compiled " ++
  "by CPython and by the model, trees with locations and errors with location and text compared."

private def wholeEntry (id : String) (rows : List String) (stmt src : String) (prop thm : Lean.Name) : Entry :=
  { id := id, pyFile := "Grammar/python.gram", pyFns := rows, statement := stmt, source := src,
    status := .proven, prop := prop, thm := some thm, notes := wholeNote }

def wholeEntries : List Entry := [
  wholeEntry "pygrammar-whole-eval" ["rule:eval"]
    ("The function of the rule eval[mod_ty]: a=expressions NEWLINE* ENDMARKER { " ++
      "_PyAST_Expression(a, p->arena) } -- whole, for every fuel and every entry state (no error " ++
      "set, level below MAXSTACK, the token under the mark readable). The alternatives are tried in" ++
      " this order, each from the start mark, an invalid_ one only in the second pass; the first " ++
      "whose parts are all there gives the value of its action, the mark after its last part. An " ++
      "alternative is left at its first missing part (a call that gives NULL, a lookahead that " ++
      "fails; an optional part is never missing), and when all are left the result is NULL with the" ++
      " mark where it was; an error ends the search at once, also with NULL. The helpers it calls " ++
      "are stated with it: _loop0_1 (zero or more rounds, in order, up to the first that lacks a " ++
      "part).")
    "Grammar/python.gram:91" ``WEval ``wEval_proven,
  wholeEntry "pygrammar-whole-func-type" ["rule:func_type"]
    ("The function of the rule func_type[mod_ty]: '(' a=[type_expressions] ')' '->' b=expression " ++
      "NEWLINE* ENDMARKER { _PyAST_FunctionType(a, b, p->arena) } -- whole, for every fuel and " ++
      "every entry state (no error set, level below MAXSTACK, the token under the mark readable). " ++
      "The alternatives are tried in this order, each from the start mark, an invalid_ one only in " ++
      "the second pass; the first whose parts are all there gives the value of its action, the mark" ++
      " after its last part. An alternative is left at its first missing part (a call that gives " ++
      "NULL, a lookahead that fails; an optional part is never missing), and when all are left the " ++
      "result is NULL with the mark where it was; an error ends the search at once, also with NULL." ++
      " The helpers it calls are stated with it: _loop0_1 (zero or more rounds, in order, up to the" ++
      " first that lacks a part).")
    "Grammar/python.gram:92" ``WFuncType ``wFuncType_proven,
  wholeEntry "pygrammar-whole-statement" ["rule:statement"]
    ("The function of the rule statement[asdl_stmt_seq*]: | a=compound_stmt { " ++
      "_PyPegen_register_stmts(p , (asdl_stmt_seq*)_PyPegen_singleton_seq(p, a) ) } | " ++
      "a[asdl_stmt_seq*]=simple_stmts { a } -- whole, for every fuel and every entry state (no " ++
      "error set, level below MAXSTACK, the token under the mark readable). The alternatives are " ++
      "tried in this order, each from the start mark, an invalid_ one only in the second pass; the " ++
      "first whose parts are all there gives the value of its action, the mark after its last part." ++
      " An alternative is left at its first missing part (a call that gives NULL, a lookahead that " ++
      "fails; an optional part is never missing), and when all are left the result is NULL with the" ++
      " mark where it was; an error ends the search at once, also with NULL.")
    "Grammar/python.gram:99-103" ``RStatement ``rStatement_proven,
  wholeEntry "pygrammar-whole-simple-stmt" ["rule:simple_stmt"]
    ("The function of the rule simple_stmt[stmt_ty] (memo): | assignment | &\"type\" type_alias | " ++
      "&('import' | 'from' | \"lazy\") import_stmt | e=star_expressions { _PyAST_Expr(e, EXTRA) } | " ++
      "&'return' return_stmt | &'raise' raise_stmt | &'pass' pass_stmt | &'del' del_stmt | &'yield'" ++
      " yield_stmt | &'assert' assert_stmt | &'break' break_stmt | &'continue' continue_stmt | " ++
      "&'global' global_stmt | &'nonlocal' nonlocal_stmt -- whole, for every fuel and every entry " ++
      "state (no error set, level below MAXSTACK, the token under the mark readable). (memo): a " ++
      "stored value at the mark is returned with its end and nothing is parsed; otherwise the " ++
      "result is stored. The alternatives are tried in this order, each from the start mark, an " ++
      "invalid_ one only in the second pass; the first whose parts are all there gives the value of" ++
      " its action with EXTRA from the start of the first token to the end of the last, the mark " ++
      "after its last part. An alternative is left at its first missing part (a call that gives " ++
      "NULL, a lookahead that fails; an optional part is never missing), and when all are left the " ++
      "result is NULL with the mark where it was; an error ends the search at once, also with NULL." ++
      " The helpers it calls are stated with it: _tmp_5 (its alternatives in order).")
    "Grammar/python.gram:121-135" ``WSimpleStmt ``wSimpleStmt_proven,
  wholeEntry "pygrammar-whole-compound-stmt" ["rule:compound_stmt"]
    ("The function of the rule compound_stmt[stmt_ty]: | &('def' | '@' | 'async') function_def | " ++
      "&'if' if_stmt | &('class' | '@') class_def | &('with' | 'async') with_stmt | &('for' | " ++
      "'async') for_stmt | &'try' try_stmt | &'while' while_stmt | match_stmt -- whole, for every " ++
      "fuel and every entry state (no error set, level below MAXSTACK, the token under the mark " ++
      "readable). The alternatives are tried in this order, each from the start mark, an invalid_ " ++
      "one only in the second pass; the first whose parts are all there gives the value of its " ++
      "action, the mark after its last part. An alternative is left at its first missing part (a " ++
      "call that gives NULL, a lookahead that fails; an optional part is never missing), and when " ++
      "all are left the result is NULL with the mark where it was; an error ends the search at " ++
      "once, also with NULL. The helpers it calls are stated with it: _tmp_6 (its alternatives in " ++
      "order), _tmp_7 (its alternatives in order), _tmp_8 (its alternatives in order), _tmp_9 (its " ++
      "alternatives in order).")
    "Grammar/python.gram:137-145" ``WCompoundStmt ``wCompoundStmt_proven,
  wholeEntry "pygrammar-whole-assignment" ["rule:assignment"]
    ("The function of the rule assignment[stmt_ty]: | a=NAME ':' b=expression c=['=' " ++
      "d=annotated_rhs { d }] { CHECK_VERSION( stmt_ty, 6, \"Variable annotation syntax is\", " ++
      "_PyAST_AnnAssign(CHECK(expr_ty, _PyPegen_set_expr_context(p, a, Store)), b, c, 1, EXTRA) ) }" ++
      " | a=('(' b=single_target ')' { b } | single_subscript_attribute_target) ':' b=expression " ++
      "c=['=' d=annotated_rhs { d }] { CHECK_VERSION(stmt_ty, 6, \"Variable annotations syntax is\", " ++
      "_PyAST_AnnAssign(a, b, c, 0, EXTRA)) } | a[asdl_expr_seq*]=(z=star_targets '=' { z })+ " ++
      "b=annotated_rhs !'=' tc=[TYPE_COMMENT] { _PyAST_Assign(a, b, NEW_TYPE_COMMENT(p, tc), EXTRA)" ++
      " } | a=single_target b=augassign ~ c=annotated_rhs { _PyAST_AugAssign(a, b->kind, c, EXTRA) " ++
      "} | invalid_assignment -- whole, for every fuel and every entry state (no error set, level " ++
      "below MAXSTACK, the token under the mark readable). The alternatives are tried in this " ++
      "order, each from the start mark, an invalid_ one only in the second pass; the first whose " ++
      "parts are all there gives the value of its action with EXTRA from the start of the first " ++
      "token to the end of the last, the mark after its last part. An alternative is left at its " ++
      "first missing part (a call that gives NULL, a lookahead that fails; an optional part is " ++
      "never missing), and when all are left the result is NULL with the mark where it was; an " ++
      "error, or a missing part after the cut ~, ends the search at once, also with NULL. The " ++
      "helpers it calls are stated with it: _tmp_10 (its alternatives in order), _tmp_11 (its " ++
      "alternatives in order), _loop1_12 (one or more rounds, NULL with the mark back when there is" ++
      " none), _tmp_159 (its alternatives in order).")
    "Grammar/python.gram:151-166" ``WAssignment ``wAssignment_proven,
  wholeEntry "pygrammar-whole-global-stmt" ["rule:global_stmt"]
    ("The function of the rule global_stmt[stmt_ty]: 'global' a[asdl_expr_seq*]=','.NAME+ { " ++
      "_PyAST_Global(CHECK(asdl_identifier_seq*, _PyPegen_map_names_to_ids(p, a)), EXTRA) } -- " ++
      "whole, for every fuel and every entry state (no error set, level below MAXSTACK, the token " ++
      "under the mark readable). The alternatives are tried in this order, each from the start " ++
      "mark, an invalid_ one only in the second pass; the first whose parts are all there gives the" ++
      " value of its action with EXTRA from the start of the first token to the end of the last, " ++
      "the mark after its last part. An alternative is left at its first missing part (a call that " ++
      "gives NULL, a lookahead that fails; an optional part is never missing), and when all are " ++
      "left the result is NULL with the mark where it was; an error ends the search at once, also " ++
      "with NULL. The helpers it calls are stated with it: _loop0_13 (zero or more rounds, in " ++
      "order, up to the first that lacks a part), _gather_14 (the first item, then its loop over " ++
      "separator and item; no first item is NULL with the mark back).")
    "Grammar/python.gram:203-204" ``WGlobalStmt ``wGlobalStmt_proven,
  wholeEntry "pygrammar-whole-nonlocal-stmt" ["rule:nonlocal_stmt"]
    ("The function of the rule nonlocal_stmt[stmt_ty]: 'nonlocal' a[asdl_expr_seq*]=','.NAME+ { " ++
      "_PyAST_Nonlocal(CHECK(asdl_identifier_seq*, _PyPegen_map_names_to_ids(p, a)), EXTRA) } -- " ++
      "whole, for every fuel and every entry state (no error set, level below MAXSTACK, the token " ++
      "under the mark readable). The alternatives are tried in this order, each from the start " ++
      "mark, an invalid_ one only in the second pass; the first whose parts are all there gives the" ++
      " value of its action with EXTRA from the start of the first token to the end of the last, " ++
      "the mark after its last part. An alternative is left at its first missing part (a call that " ++
      "gives NULL, a lookahead that fails; an optional part is never missing), and when all are " ++
      "left the result is NULL with the mark where it was; an error ends the search at once, also " ++
      "with NULL. The helpers it calls are stated with it: _loop0_13 (zero or more rounds, in " ++
      "order, up to the first that lacks a part), _gather_14 (the first item, then its loop over " ++
      "separator and item; no first item is NULL with the mark back).")
    "Grammar/python.gram:206-207" ``WNonlocalStmt ``wNonlocalStmt_proven,
  wholeEntry "pygrammar-whole-assert-stmt" ["rule:assert_stmt"]
    ("The function of the rule assert_stmt[stmt_ty]: | invalid_assert_stmt | 'assert' a=expression" ++
      " b=[',' z=expression { z }] { _PyAST_Assert(a, b, EXTRA) } -- whole, for every fuel and " ++
      "every entry state (no error set, level below MAXSTACK, the token under the mark readable). " ++
      "The alternatives are tried in this order, each from the start mark, an invalid_ one only in " ++
      "the second pass; the first whose parts are all there gives the value of its action with " ++
      "EXTRA from the start of the first token to the end of the last, the mark after its last " ++
      "part. An alternative is left at its first missing part (a call that gives NULL, a lookahead " ++
      "that fails; an optional part is never missing), and when all are left the result is NULL " ++
      "with the mark where it was; an error ends the search at once, also with NULL. The helpers it" ++
      " calls are stated with it: _tmp_16 (its alternatives in order).")
    "Grammar/python.gram:215-217" ``WAssertStmt ``wAssertStmt_proven,
  wholeEntry "pygrammar-whole-import-stmt" ["rule:import_stmt"]
    ("The function of the rule import_stmt[stmt_ty](memo): | invalid_import | import_name | " ++
      "import_from -- whole, for every fuel and every entry state (no error set, level below " ++
      "MAXSTACK, the token under the mark readable). (memo): a stored value at the mark is returned" ++
      " with its end and nothing is parsed; otherwise the result is stored. The alternatives are " ++
      "tried in this order, each from the start mark, an invalid_ one only in the second pass; the " ++
      "first whose parts are all there gives the value of its action, the mark after its last part." ++
      " An alternative is left at its first missing part (a call that gives NULL, a lookahead that " ++
      "fails; an optional part is never missing), and when all are left the result is NULL with the" ++
      " mark where it was; an error ends the search at once, also with NULL.")
    "Grammar/python.gram:219-222" ``RImportStmt ``rImportStmt_proven,
  wholeEntry "pygrammar-whole-import-from" ["rule:import_from"]
    ("The function of the rule import_from[stmt_ty]: | invalid_import_from | lazy=\"lazy\"? 'from' " ++
      "a=('.' | '...')* b=dotted_name 'import' c=import_from_targets { " ++
      "_PyPegen_checked_from_import(p, a, b, c, lazy, EXTRA) } | lazy=\"lazy\"? 'from' a=('.' | " ++
      "'...')+ 'import' b=import_from_targets { _PyAST_ImportFrom(NULL, b, " ++
      "_PyPegen_seq_count_dots(a), lazy ? 1 : 0, EXTRA) } -- whole, for every fuel and every entry " ++
      "state (no error set, level below MAXSTACK, the token under the mark readable). The " ++
      "alternatives are tried in this order, each from the start mark, an invalid_ one only in the " ++
      "second pass; the first whose parts are all there gives the value of its action with EXTRA " ++
      "from the start of the first token to the end of the last, the mark after its last part. An " ++
      "alternative is left at its first missing part (a call that gives NULL, a lookahead that " ++
      "fails; an optional part is never missing), and when all are left the result is NULL with the" ++
      " mark where it was; an error ends the search at once, also with NULL. The helpers it calls " ++
      "are stated with it: _loop0_17 (zero or more rounds, in order, up to the first that lacks a " ++
      "part), _loop1_18 (one or more rounds, NULL with the mark back when there is none), _tmp_160 " ++
      "(its alternatives in order).")
    "Grammar/python.gram:231-236" ``WImportFrom ``wImportFrom_proven,
  wholeEntry "pygrammar-whole-import-from-targets" ["rule:import_from_targets"]
    ("The function of the rule import_from_targets[asdl_alias_seq*]: | '(' a=import_from_as_names " ++
      "[','] ')' { a } | import_from_as_names !',' | '*' { " ++
      "(asdl_alias_seq*)_PyPegen_singleton_seq(p, CHECK(alias_ty, _PyPegen_alias_for_star(p, " ++
      "EXTRA))) } | invalid_import_from_targets -- whole, for every fuel and every entry state (no " ++
      "error set, level below MAXSTACK, the token under the mark readable). The alternatives are " ++
      "tried in this order, each from the start mark, an invalid_ one only in the second pass; the " ++
      "first whose parts are all there gives the value of its action with EXTRA from the start of " ++
      "the first token to the end of the last, the mark after its last part. An alternative is left" ++
      " at its first missing part (a call that gives NULL, a lookahead that fails; an optional part" ++
      " is never missing), and when all are left the result is NULL with the mark where it was; an " ++
      "error ends the search at once, also with NULL.")
    "Grammar/python.gram:237-241" ``RImportFromTargets ``rImportFromTargets_proven,
  wholeEntry "pygrammar-whole-import-from-as-names" ["rule:import_from_as_names"]
    ("The function of the rule import_from_as_names[asdl_alias_seq*]: | " ++
      "a[asdl_alias_seq*]=','.import_from_as_name+ { a } -- whole, for every fuel and every entry " ++
      "state (no error set, level below MAXSTACK, the token under the mark readable). The " ++
      "alternatives are tried in this order, each from the start mark, an invalid_ one only in the " ++
      "second pass; the first whose parts are all there gives the value of its action, the mark " ++
      "after its last part. An alternative is left at its first missing part (a call that gives " ++
      "NULL, a lookahead that fails; an optional part is never missing), and when all are left the " ++
      "result is NULL with the mark where it was; an error ends the search at once, also with NULL." ++
      " The helpers it calls are stated with it: _loop0_19 (zero or more rounds, in order, up to " ++
      "the first that lacks a part), _gather_20 (the first item, then its loop over separator and " ++
      "item; no first item is NULL with the mark back).")
    "Grammar/python.gram:242-243" ``WImportFromAsNames ``wImportFromAsNames_proven,
  wholeEntry "pygrammar-whole-dotted-as-names" ["rule:dotted_as_names"]
    ("The function of the rule dotted_as_names[asdl_alias_seq*]: | " ++
      "a[asdl_alias_seq*]=','.dotted_as_name+ { a } -- whole, for every fuel and every entry state " ++
      "(no error set, level below MAXSTACK, the token under the mark readable). The alternatives " ++
      "are tried in this order, each from the start mark, an invalid_ one only in the second pass; " ++
      "the first whose parts are all there gives the value of its action, the mark after its last " ++
      "part. An alternative is left at its first missing part (a call that gives NULL, a lookahead " ++
      "that fails; an optional part is never missing), and when all are left the result is NULL " ++
      "with the mark where it was; an error ends the search at once, also with NULL. The helpers it" ++
      " calls are stated with it: _loop0_22 (zero or more rounds, in order, up to the first that " ++
      "lacks a part), _gather_23 (the first item, then its loop over separator and item; no first " ++
      "item is NULL with the mark back).")
    "Grammar/python.gram:249-250" ``WDottedAsNames ``wDottedAsNames_proven,
  wholeEntry "pygrammar-whole-block" ["rule:block"]
    ("The function of the rule block[asdl_stmt_seq*] (memo): | NEWLINE INDENT a=statements DEDENT " ++
      "{ a } | simple_stmts | invalid_block -- whole, for every fuel and every entry state (no " ++
      "error set, level below MAXSTACK, the token under the mark readable). (memo): a stored value " ++
      "at the mark is returned with its end and nothing is parsed; otherwise the result is stored. " ++
      "The alternatives are tried in this order, each from the start mark, an invalid_ one only in " ++
      "the second pass; the first whose parts are all there gives the value of its action, the mark" ++
      " after its last part. An alternative is left at its first missing part (a call that gives " ++
      "NULL, a lookahead that fails; an optional part is never missing), and when all are left the " ++
      "result is NULL with the mark where it was; an error ends the search at once, also with NULL.")
    "Grammar/python.gram:266-269" ``RBlock ``rBlock_proven,
  wholeEntry "pygrammar-whole-class-def-raw" ["rule:class_def_raw"]
    ("The function of the rule class_def_raw[stmt_ty]: | invalid_class_def_raw | 'class' a=NAME " ++
      "t=[type_params] b=['(' z=[arguments] ')' { z }] ':' c=block { _PyAST_ClassDef(a->v.Name.id, " ++
      "(b) ? ((expr_ty) b)->v.Call.args : NULL, (b) ? ((expr_ty) b)->v.Call.keywords : NULL, c, " ++
      "NULL, t, EXTRA) } -- whole, for every fuel and every entry state (no error set, level below " ++
      "MAXSTACK, the token under the mark readable). The alternatives are tried in this order, each" ++
      " from the start mark, an invalid_ one only in the second pass; the first whose parts are all" ++
      " there gives the value of its action with EXTRA from the start of the first token to the end" ++
      " of the last, the mark after its last part. An alternative is left at its first missing part" ++
      " (a call that gives NULL, a lookahead that fails; an optional part is never missing), and " ++
      "when all are left the result is NULL with the mark where it was; an error ends the search at" ++
      " once, also with NULL. The helpers it calls are stated with it: _tmp_25 (its alternatives in" ++
      " order).")
    "Grammar/python.gram:280-286" ``WClassDefRaw ``wClassDefRaw_proven,
  wholeEntry "pygrammar-whole-function-def-raw" ["rule:function_def_raw"]
    ("The function of the rule function_def_raw[stmt_ty]: | invalid_def_raw | 'def' n=NAME " ++
      "t=[type_params] '(' params=[params] ')' a=['->' z=expression { z }] ':' " ++
      "tc=[func_type_comment] b=block { _PyAST_FunctionDef(n->v.Name.id, (params) ? params : " ++
      "CHECK(arguments_ty, _PyPegen_empty_arguments(p)), b, NULL, a, NEW_TYPE_COMMENT(p, tc), t, " ++
      "EXTRA) } | 'async' 'def' n=NAME t=[type_params] '(' params=[params] ')' a=['->' z=expression" ++
      " { z }] ':' tc=[func_type_comment] b=block { CHECK_VERSION( stmt_ty, 5, \"Async functions " ++
      "are\", _PyAST_AsyncFunctionDef(n->v.Name.id, (params) ? params : CHECK(arguments_ty, " ++
      "_PyPegen_empty_arguments(p)), b, NULL, a, NEW_TYPE_COMMENT(p, tc), t, EXTRA) ) } -- whole, " ++
      "for every fuel and every entry state (no error set, level below MAXSTACK, the token under " ++
      "the mark readable). The alternatives are tried in this order, each from the start mark, an " ++
      "invalid_ one only in the second pass; the first whose parts are all there gives the value of" ++
      " its action with EXTRA from the start of the first token to the end of the last, the mark " ++
      "after its last part. An alternative is left at its first missing part (a call that gives " ++
      "NULL, a lookahead that fails; an optional part is never missing), and when all are left the " ++
      "result is NULL with the mark where it was; an error ends the search at once, also with NULL." ++
      " The helpers it calls are stated with it: _tmp_26 (its alternatives in order).")
    "Grammar/python.gram:295-309" ``WFunctionDefRaw ``wFunctionDefRaw_proven,
  wholeEntry "pygrammar-whole-star-etc" ["rule:star_etc"]
    ("The function of the rule star_etc[StarEtc*]: | invalid_star_etc | '*' a=param_no_default " ++
      "b=param_maybe_default* c=[kwds] { _PyPegen_star_etc(p, a, b, c) } | '*' " ++
      "a=param_no_default_star_annotation b=param_maybe_default* c=[kwds] { _PyPegen_star_etc(p, a," ++
      " b, c) } | '*' ',' b=param_maybe_default+ c=[kwds] { _PyPegen_star_etc(p, NULL, b, c) } | " ++
      "a=kwds { _PyPegen_star_etc(p, NULL, NULL, a) } -- whole, for every fuel and every entry " ++
      "state (no error set, level below MAXSTACK, the token under the mark readable). The " ++
      "alternatives are tried in this order, each from the start mark, an invalid_ one only in the " ++
      "second pass; the first whose parts are all there gives the value of its action, the mark " ++
      "after its last part. An alternative is left at its first missing part (a call that gives " ++
      "NULL, a lookahead that fails; an optional part is never missing), and when all are left the " ++
      "result is NULL with the mark where it was; an error ends the search at once, also with NULL." ++
      " The helpers it calls are stated with it: _loop0_31 (zero or more rounds, in order, up to " ++
      "the first that lacks a part), _loop1_32 (one or more rounds, NULL with the mark back when " ++
      "there is none).")
    "Grammar/python.gram:338-346" ``WStarEtc ``wStarEtc_proven,
  wholeEntry "pygrammar-whole-annotation" ["rule:annotation"]
    ("The function of the rule annotation[expr_ty]: ':' a=expression { a } -- whole, for every " ++
      "fuel and every entry state (no error set, level below MAXSTACK, the token under the mark " ++
      "readable). The alternatives are tried in this order, each from the start mark, an invalid_ " ++
      "one only in the second pass; the first whose parts are all there gives the value of its " ++
      "action, the mark after its last part. An alternative is left at its first missing part (a " ++
      "call that gives NULL, a lookahead that fails; an optional part is never missing), and when " ++
      "all are left the result is NULL with the mark where it was; an error ends the search at " ++
      "once, also with NULL.")
    "Grammar/python.gram:379" ``RAnnotation ``rAnnotation_proven,
  wholeEntry "pygrammar-whole-star-annotation" ["rule:star_annotation"]
    ("The function of the rule star_annotation[expr_ty]: ':' a=star_expression { a } -- whole, for" ++
      " every fuel and every entry state (no error set, level below MAXSTACK, the token under the " ++
      "mark readable). The alternatives are tried in this order, each from the start mark, an " ++
      "invalid_ one only in the second pass; the first whose parts are all there gives the value of" ++
      " its action, the mark after its last part. An alternative is left at its first missing part " ++
      "(a call that gives NULL, a lookahead that fails; an optional part is never missing), and " ++
      "when all are left the result is NULL with the mark where it was; an error ends the search at" ++
      " once, also with NULL.")
    "Grammar/python.gram:380" ``RStarAnnotation ``rStarAnnotation_proven,
  wholeEntry "pygrammar-whole-if-stmt" ["rule:if_stmt"]
    ("The function of the rule if_stmt[stmt_ty]: | invalid_if_stmt | 'if' a=named_expression ':' " ++
      "b=block c=elif_stmt { _PyAST_If(a, b, CHECK(asdl_stmt_seq*, _PyPegen_singleton_seq(p, c)), " ++
      "EXTRA) } | 'if' a=named_expression ':' b=block c=[else_block] { _PyAST_If(a, b, c, EXTRA) } " ++
      "-- whole, for every fuel and every entry state (no error set, level below MAXSTACK, the " ++
      "token under the mark readable). The alternatives are tried in this order, each from the " ++
      "start mark, an invalid_ one only in the second pass; the first whose parts are all there " ++
      "gives the value of its action with EXTRA from the start of the first token to the end of the" ++
      " last, the mark after its last part. An alternative is left at its first missing part (a " ++
      "call that gives NULL, a lookahead that fails; an optional part is never missing), and when " ++
      "all are left the result is NULL with the mark where it was; an error ends the search at " ++
      "once, also with NULL.")
    "Grammar/python.gram:386-390" ``RIfStmt ``rIfStmt_proven,
  wholeEntry "pygrammar-whole-elif-stmt" ["rule:elif_stmt"]
    ("The function of the rule elif_stmt[stmt_ty]: | invalid_elif_stmt | 'elif' a=named_expression" ++
      " ':' b=block c=elif_stmt { _PyAST_If(a, b, CHECK(asdl_stmt_seq*, _PyPegen_singleton_seq(p, " ++
      "c)), EXTRA) } | 'elif' a=named_expression ':' b=block c=[else_block] { _PyAST_If(a, b, c, " ++
      "EXTRA) } -- whole, for every fuel and every entry state (no error set, level below MAXSTACK," ++
      " the token under the mark readable). The alternatives are tried in this order, each from the" ++
      " start mark, an invalid_ one only in the second pass; the first whose parts are all there " ++
      "gives the value of its action with EXTRA from the start of the first token to the end of the" ++
      " last, the mark after its last part. An alternative is left at its first missing part (a " ++
      "call that gives NULL, a lookahead that fails; an optional part is never missing), and when " ++
      "all are left the result is NULL with the mark where it was; an error ends the search at " ++
      "once, also with NULL.")
    "Grammar/python.gram:391-395" ``RElifStmt ``rElifStmt_proven,
  wholeEntry "pygrammar-whole-else-block" ["rule:else_block"]
    ("The function of the rule else_block[asdl_stmt_seq*]: | invalid_else_stmt | 'else' &&':' " ++
      "b=block { b } -- whole, for every fuel and every entry state (no error set, level below " ++
      "MAXSTACK, the token under the mark readable). The alternatives are tried in this order, each" ++
      " from the start mark, an invalid_ one only in the second pass; the first whose parts are all" ++
      " there gives the value of its action, the mark after its last part. An alternative is left " ++
      "at its first missing part (a call that gives NULL, a lookahead that fails; an optional part " ++
      "is never missing), and when all are left the result is NULL with the mark where it was; an " ++
      "error ends the search at once, also with NULL.")
    "Grammar/python.gram:396-398" ``RElseBlock ``rElseBlock_proven,
  wholeEntry "pygrammar-whole-while-stmt" ["rule:while_stmt"]
    ("The function of the rule while_stmt[stmt_ty]: | invalid_while_stmt | 'while' " ++
      "a=named_expression ':' b=block c=[else_block] { _PyAST_While(a, b, c, EXTRA) } -- whole, for" ++
      " every fuel and every entry state (no error set, level below MAXSTACK, the token under the " ++
      "mark readable). The alternatives are tried in this order, each from the start mark, an " ++
      "invalid_ one only in the second pass; the first whose parts are all there gives the value of" ++
      " its action with EXTRA from the start of the first token to the end of the last, the mark " ++
      "after its last part. An alternative is left at its first missing part (a call that gives " ++
      "NULL, a lookahead that fails; an optional part is never missing), and when all are left the " ++
      "result is NULL with the mark where it was; an error ends the search at once, also with NULL.")
    "Grammar/python.gram:403-405" ``RWhileStmt ``rWhileStmt_proven,
  wholeEntry "pygrammar-whole-for-stmt" ["rule:for_stmt"]
    ("The function of the rule for_stmt[stmt_ty]: | invalid_for_stmt | 'for' t=star_targets 'in' ~" ++
      " ex=star_expressions ':' tc=[TYPE_COMMENT] b=block el=[else_block] { _PyAST_For(t, ex, b, " ++
      "el, NEW_TYPE_COMMENT(p, tc), EXTRA) } | 'async' 'for' t=star_targets 'in' ~ " ++
      "ex=star_expressions ':' tc=[TYPE_COMMENT] b=block el=[else_block] { CHECK_VERSION(stmt_ty, " ++
      "5, \"Async for loops are\", _PyAST_AsyncFor(t, ex, b, el, NEW_TYPE_COMMENT(p, tc), EXTRA)) } |" ++
      " invalid_for_target -- whole, for every fuel and every entry state (no error set, level " ++
      "below MAXSTACK, the token under the mark readable). The alternatives are tried in this " ++
      "order, each from the start mark, an invalid_ one only in the second pass; the first whose " ++
      "parts are all there gives the value of its action with EXTRA from the start of the first " ++
      "token to the end of the last, the mark after its last part. An alternative is left at its " ++
      "first missing part (a call that gives NULL, a lookahead that fails; an optional part is " ++
      "never missing), and when all are left the result is NULL with the mark where it was; an " ++
      "error, or a missing part after the cut ~, ends the search at once, also with NULL.")
    "Grammar/python.gram:410-416" ``RForStmt ``rForStmt_proven,
  wholeEntry "pygrammar-whole-with-stmt" ["rule:with_stmt"]
    ("The function of the rule with_stmt[stmt_ty]: | invalid_with_stmt_indent | 'with' '(' " ++
      "a[asdl_withitem_seq*]=','.with_item+ ','? ')' ':' tc=[TYPE_COMMENT] b=block { _PyAST_With(a," ++
      " b, NEW_TYPE_COMMENT(p, tc), EXTRA) } | 'with' a[asdl_withitem_seq*]=','.with_item+ ':' " ++
      "tc=[TYPE_COMMENT] b=block { _PyAST_With(a, b, NEW_TYPE_COMMENT(p, tc), EXTRA) } | 'async' " ++
      "'with' '(' a[asdl_withitem_seq*]=','.with_item+ ','? ')' ':' b=block { " ++
      "CHECK_VERSION(stmt_ty, 5, \"Async with statements are\", _PyAST_AsyncWith(a, b, NULL, EXTRA)) " ++
      "} | 'async' 'with' a[asdl_withitem_seq*]=','.with_item+ ':' tc=[TYPE_COMMENT] b=block { " ++
      "CHECK_VERSION(stmt_ty, 5, \"Async with statements are\", _PyAST_AsyncWith(a, b, " ++
      "NEW_TYPE_COMMENT(p, tc), EXTRA)) } | invalid_with_stmt -- whole, for every fuel and every " ++
      "entry state (no error set, level below MAXSTACK, the token under the mark readable). The " ++
      "alternatives are tried in this order, each from the start mark, an invalid_ one only in the " ++
      "second pass; the first whose parts are all there gives the value of its action with EXTRA " ++
      "from the start of the first token to the end of the last, the mark after its last part. An " ++
      "alternative is left at its first missing part (a call that gives NULL, a lookahead that " ++
      "fails; an optional part is never missing), and when all are left the result is NULL with the" ++
      " mark where it was; an error ends the search at once, also with NULL. The helpers it calls " ++
      "are stated with it: _loop0_33 (zero or more rounds, in order, up to the first that lacks a " ++
      "part), _gather_34 (the first item, then its loop over separator and item; no first item is " ++
      "NULL with the mark back).")
    "Grammar/python.gram:421-431" ``WWithStmt ``wWithStmt_proven,
  wholeEntry "pygrammar-whole-with-item" ["rule:with_item"]
    ("The function of the rule with_item[withitem_ty]: | e=expression 'as' t=star_target &(',' | " ++
      "')' | ':') { _PyAST_withitem(e, t, p->arena) } | invalid_with_item | e=expression { " ++
      "_PyAST_withitem(e, NULL, p->arena) } -- whole, for every fuel and every entry state (no " ++
      "error set, level below MAXSTACK, the token under the mark readable). The alternatives are " ++
      "tried in this order, each from the start mark, an invalid_ one only in the second pass; the " ++
      "first whose parts are all there gives the value of its action, the mark after its last part." ++
      " An alternative is left at its first missing part (a call that gives NULL, a lookahead that " ++
      "fails; an optional part is never missing), and when all are left the result is NULL with the" ++
      " mark where it was; an error ends the search at once, also with NULL. The helpers it calls " ++
      "are stated with it: _tmp_35 (its alternatives in order).")
    "Grammar/python.gram:433-436" ``WWithItem ``wWithItem_proven,
  wholeEntry "pygrammar-whole-try-stmt" ["rule:try_stmt"]
    ("The function of the rule try_stmt[stmt_ty]: | invalid_try_stmt | 'try' &&':' b=block " ++
      "f=finally_block { _PyAST_Try(b, NULL, NULL, f, EXTRA) } | 'try' &&':' b=block " ++
      "ex[asdl_excepthandler_seq*]=except_block+ el=[else_block] f=[finally_block] { _PyAST_Try(b, " ++
      "ex, el, f, EXTRA) } | 'try' &&':' b=block ex[asdl_excepthandler_seq*]=except_star_block+ " ++
      "el=[else_block] f=[finally_block] { CHECK_VERSION(stmt_ty, 11, \"Exception groups are\", " ++
      "_PyAST_TryStar(b, ex, el, f, EXTRA)) } -- whole, for every fuel and every entry state (no " ++
      "error set, level below MAXSTACK, the token under the mark readable). The alternatives are " ++
      "tried in this order, each from the start mark, an invalid_ one only in the second pass; the " ++
      "first whose parts are all there gives the value of its action with EXTRA from the start of " ++
      "the first token to the end of the last, the mark after its last part. An alternative is left" ++
      " at its first missing part (a call that gives NULL, a lookahead that fails; an optional part" ++
      " is never missing), and when all are left the result is NULL with the mark where it was; an " ++
      "error ends the search at once, also with NULL. The helpers it calls are stated with it: " ++
      "_loop1_36 (one or more rounds, NULL with the mark back when there is none), _loop1_37 (one " ++
      "or more rounds, NULL with the mark back when there is none).")
    "Grammar/python.gram:441-447" ``WTryStmt ``wTryStmt_proven,
  wholeEntry "pygrammar-whole-except-block" ["rule:except_block"]
    ("The function of the rule except_block[excepthandler_ty]: | invalid_except_stmt_indent | " ++
      "'except' e=expression ':' b=block { _PyAST_ExceptHandler(e, NULL, b, EXTRA) } | 'except' " ++
      "e=expression 'as' t=NAME ':' b=block { _PyAST_ExceptHandler(e, ((expr_ty) t)->v.Name.id, b, " ++
      "EXTRA) } | 'except' e=expressions ':' b=block { CHECK_VERSION( excepthandler_ty, 14, \"except" ++
      " expressions without parentheses are\", _PyAST_ExceptHandler(e, NULL, b, EXTRA)) } | 'except'" ++
      " ':' b=block { _PyAST_ExceptHandler(NULL, NULL, b, EXTRA) } | invalid_except_stmt -- whole, " ++
      "for every fuel and every entry state (no error set, level below MAXSTACK, the token under " ++
      "the mark readable). The alternatives are tried in this order, each from the start mark, an " ++
      "invalid_ one only in the second pass; the first whose parts are all there gives the value of" ++
      " its action with EXTRA from the start of the first token to the end of the last, the mark " ++
      "after its last part. An alternative is left at its first missing part (a call that gives " ++
      "NULL, a lookahead that fails; an optional part is never missing), and when all are left the " ++
      "result is NULL with the mark where it was; an error ends the search at once, also with NULL.")
    "Grammar/python.gram:453-466" ``RExceptBlock ``rExceptBlock_proven,
  wholeEntry "pygrammar-whole-except-star-block" ["rule:except_star_block"]
    ("The function of the rule except_star_block[excepthandler_ty]: | " ++
      "invalid_except_star_stmt_indent | 'except' '*' e=expression ':' b=block { " ++
      "_PyAST_ExceptHandler(e, NULL, b, EXTRA) } | 'except' '*' e=expression 'as' t=NAME ':' " ++
      "b=block { _PyAST_ExceptHandler(e, ((expr_ty) t)->v.Name.id, b, EXTRA) } | 'except' '*' " ++
      "e=expressions ':' b=block { CHECK_VERSION( excepthandler_ty, 14, \"except expressions without" ++
      " parentheses are\", _PyAST_ExceptHandler(e, NULL, b, EXTRA)) } | invalid_except_star_stmt -- " ++
      "whole, for every fuel and every entry state (no error set, level below MAXSTACK, the token " ++
      "under the mark readable). The alternatives are tried in this order, each from the start " ++
      "mark, an invalid_ one only in the second pass; the first whose parts are all there gives the" ++
      " value of its action with EXTRA from the start of the first token to the end of the last, " ++
      "the mark after its last part. An alternative is left at its first missing part (a call that " ++
      "gives NULL, a lookahead that fails; an optional part is never missing), and when all are " ++
      "left the result is NULL with the mark where it was; an error ends the search at once, also " ++
      "with NULL.")
    "Grammar/python.gram:467-479" ``RExceptStarBlock ``rExceptStarBlock_proven,
  wholeEntry "pygrammar-whole-finally-block" ["rule:finally_block"]
    ("The function of the rule finally_block[asdl_stmt_seq*]: | invalid_finally_stmt | 'finally' " ++
      "&&':' a=block { a } -- whole, for every fuel and every entry state (no error set, level " ++
      "below MAXSTACK, the token under the mark readable). The alternatives are tried in this " ++
      "order, each from the start mark, an invalid_ one only in the second pass; the first whose " ++
      "parts are all there gives the value of its action, the mark after its last part. An " ++
      "alternative is left at its first missing part (a call that gives NULL, a lookahead that " ++
      "fails; an optional part is never missing), and when all are left the result is NULL with the" ++
      " mark where it was; an error ends the search at once, also with NULL.")
    "Grammar/python.gram:480-482" ``RFinallyBlock ``rFinallyBlock_proven,
  wholeEntry "pygrammar-whole-match-stmt" ["rule:match_stmt"]
    ("The function of the rule match_stmt[stmt_ty]: | \"match\" subject=subject_expr ':' NEWLINE " ++
      "INDENT cases[asdl_match_case_seq*]=case_block+ DEDENT { CHECK_VERSION(stmt_ty, 10, \"Pattern " ++
      "matching is\", _PyAST_Match(subject, cases, EXTRA)) } | invalid_match_stmt -- whole, for " ++
      "every fuel and every entry state (no error set, level below MAXSTACK, the token under the " ++
      "mark readable). The alternatives are tried in this order, each from the start mark, an " ++
      "invalid_ one only in the second pass; the first whose parts are all there gives the value of" ++
      " its action with EXTRA from the start of the first token to the end of the last, the mark " ++
      "after its last part. An alternative is left at its first missing part (a call that gives " ++
      "NULL, a lookahead that fails; an optional part is never missing), and when all are left the " ++
      "result is NULL with the mark where it was; an error ends the search at once, also with NULL." ++
      " The helpers it calls are stated with it: _loop1_38 (one or more rounds, NULL with the mark " ++
      "back when there is none).")
    "Grammar/python.gram:487-490" ``WMatchStmt ``wMatchStmt_proven,
  wholeEntry "pygrammar-whole-subject-expr" ["rule:subject_expr"]
    ("The function of the rule subject_expr[expr_ty]: | value=star_named_expression ',' " ++
      "values=star_named_expressions? { _PyAST_Tuple(CHECK(asdl_expr_seq*, " ++
      "_PyPegen_seq_insert_in_front(p, value, values)), Load, EXTRA) } | named_expression -- whole," ++
      " for every fuel and every entry state (no error set, level below MAXSTACK, the token under " ++
      "the mark readable). The alternatives are tried in this order, each from the start mark, an " ++
      "invalid_ one only in the second pass; the first whose parts are all there gives the value of" ++
      " its action with EXTRA from the start of the first token to the end of the last, the mark " ++
      "after its last part. An alternative is left at its first missing part (a call that gives " ++
      "NULL, a lookahead that fails; an optional part is never missing), and when all are left the " ++
      "result is NULL with the mark where it was; an error ends the search at once, also with NULL.")
    "Grammar/python.gram:492-495" ``RSubjectExpr ``rSubjectExpr_proven,
  wholeEntry "pygrammar-whole-case-block" ["rule:case_block"]
    ("The function of the rule case_block[match_case_ty]: | invalid_case_block | \"case\" " ++
      "pattern=patterns guard=guard? ':' body=block { _PyAST_match_case(pattern, guard, body, " ++
      "p->arena) } -- whole, for every fuel and every entry state (no error set, level below " ++
      "MAXSTACK, the token under the mark readable). The alternatives are tried in this order, each" ++
      " from the start mark, an invalid_ one only in the second pass; the first whose parts are all" ++
      " there gives the value of its action, the mark after its last part. An alternative is left " ++
      "at its first missing part (a call that gives NULL, a lookahead that fails; an optional part " ++
      "is never missing), and when all are left the result is NULL with the mark where it was; an " ++
      "error ends the search at once, also with NULL.")
    "Grammar/python.gram:497-500" ``RCaseBlock ``rCaseBlock_proven,
  wholeEntry "pygrammar-whole-patterns" ["rule:patterns"]
    ("The function of the rule patterns[pattern_ty]: | " ++
      "patterns[asdl_pattern_seq*]=open_sequence_pattern { _PyAST_MatchSequence(patterns, EXTRA) } " ++
      "| pattern -- whole, for every fuel and every entry state (no error set, level below " ++
      "MAXSTACK, the token under the mark readable). The alternatives are tried in this order, each" ++
      " from the start mark, an invalid_ one only in the second pass; the first whose parts are all" ++
      " there gives the value of its action with EXTRA from the start of the first token to the end" ++
      " of the last, the mark after its last part. An alternative is left at its first missing part" ++
      " (a call that gives NULL, a lookahead that fails; an optional part is never missing), and " ++
      "when all are left the result is NULL with the mark where it was; an error ends the search at" ++
      " once, also with NULL.")
    "Grammar/python.gram:504-507" ``RPatterns ``rPatterns_proven,
  wholeEntry "pygrammar-whole-or-pattern" ["rule:or_pattern"]
    ("The function of the rule or_pattern[pattern_ty]: | " ++
      "patterns[asdl_pattern_seq*]='|'.closed_pattern+ { asdl_seq_LEN(patterns) == 1 ? " ++
      "asdl_seq_GET(patterns, 0) : _PyAST_MatchOr(patterns, EXTRA) } -- whole, for every fuel and " ++
      "every entry state (no error set, level below MAXSTACK, the token under the mark readable). " ++
      "The alternatives are tried in this order, each from the start mark, an invalid_ one only in " ++
      "the second pass; the first whose parts are all there gives the value of its action with " ++
      "EXTRA from the start of the first token to the end of the last, the mark after its last " ++
      "part. An alternative is left at its first missing part (a call that gives NULL, a lookahead " ++
      "that fails; an optional part is never missing), and when all are left the result is NULL " ++
      "with the mark where it was; an error ends the search at once, also with NULL. The helpers it" ++
      " calls are stated with it: _loop0_39 (zero or more rounds, in order, up to the first that " ++
      "lacks a part), _gather_40 (the first item, then its loop over separator and item; no first " ++
      "item is NULL with the mark back).")
    "Grammar/python.gram:518-520" ``WOrPattern ``wOrPattern_proven,
  wholeEntry "pygrammar-whole-group-pattern" ["rule:group_pattern"]
    ("The function of the rule group_pattern[pattern_ty]: | '(' pattern=pattern ')' { pattern } --" ++
      " whole, for every fuel and every entry state (no error set, level below MAXSTACK, the token " ++
      "under the mark readable). The alternatives are tried in this order, each from the start " ++
      "mark, an invalid_ one only in the second pass; the first whose parts are all there gives the" ++
      " value of its action, the mark after its last part. An alternative is left at its first " ++
      "missing part (a call that gives NULL, a lookahead that fails; an optional part is never " ++
      "missing), and when all are left the result is NULL with the mark where it was; an error ends" ++
      " the search at once, also with NULL.")
    "Grammar/python.gram:593-594" ``RGroupPattern ``rGroupPattern_proven,
  wholeEntry "pygrammar-whole-sequence-pattern" ["rule:sequence_pattern"]
    ("The function of the rule sequence_pattern[pattern_ty]: | '[' " ++
      "patterns=maybe_sequence_pattern? ']' { _PyAST_MatchSequence(patterns, EXTRA) } | '(' " ++
      "patterns=open_sequence_pattern? ')' { _PyAST_MatchSequence(patterns, EXTRA) } -- whole, for " ++
      "every fuel and every entry state (no error set, level below MAXSTACK, the token under the " ++
      "mark readable). The alternatives are tried in this order, each from the start mark, an " ++
      "invalid_ one only in the second pass; the first whose parts are all there gives the value of" ++
      " its action with EXTRA from the start of the first token to the end of the last, the mark " ++
      "after its last part. An alternative is left at its first missing part (a call that gives " ++
      "NULL, a lookahead that fails; an optional part is never missing), and when all are left the " ++
      "result is NULL with the mark where it was; an error ends the search at once, also with NULL.")
    "Grammar/python.gram:596-598" ``RSequencePattern ``rSequencePattern_proven,
  wholeEntry "pygrammar-whole-expression" ["rule:expression"]
    ("The function of the rule expression[expr_ty] (memo): | invalid_if_expression | " ++
      "invalid_expression | invalid_legacy_expression | if_expression | disjunction | lambdef -- " ++
      "whole, for every fuel and every entry state (no error set, level below MAXSTACK, the token " ++
      "under the mark readable). (memo): a stored value at the mark is returned with its end and " ++
      "nothing is parsed; otherwise the result is stored. The alternatives are tried in this order," ++
      " each from the start mark, an invalid_ one only in the second pass; the first whose parts " ++
      "are all there gives the value of its action, the mark after its last part. An alternative is" ++
      " left at its first missing part (a call that gives NULL, a lookahead that fails; an optional" ++
      " part is never missing), and when all are left the result is NULL with the mark where it " ++
      "was; an error ends the search at once, also with NULL.")
    "Grammar/python.gram:716-722" ``RExpression ``rExpression_proven,
  wholeEntry "pygrammar-whole-if-expression" ["rule:if_expression"]
    ("The function of the rule if_expression[expr_ty]: | a=disjunction 'if' b=disjunction 'else' " ++
      "c=expression { _PyAST_IfExp(b, a, c, EXTRA) } -- whole, for every fuel and every entry state" ++
      " (no error set, level below MAXSTACK, the token under the mark readable). The alternatives " ++
      "are tried in this order, each from the start mark, an invalid_ one only in the second pass; " ++
      "the first whose parts are all there gives the value of its action with EXTRA from the start " ++
      "of the first token to the end of the last, the mark after its last part. An alternative is " ++
      "left at its first missing part (a call that gives NULL, a lookahead that fails; an optional " ++
      "part is never missing), and when all are left the result is NULL with the mark where it was;" ++
      " an error ends the search at once, also with NULL.")
    "Grammar/python.gram:724-725" ``RIfExpression ``rIfExpression_proven,
  wholeEntry "pygrammar-whole-yield-expr" ["rule:yield_expr"]
    ("The function of the rule yield_expr[expr_ty]: | 'yield' 'from' a=expression { " ++
      "_PyAST_YieldFrom(a, EXTRA) } | 'yield' a=[star_expressions] { _PyAST_Yield(a, EXTRA) } -- " ++
      "whole, for every fuel and every entry state (no error set, level below MAXSTACK, the token " ++
      "under the mark readable). The alternatives are tried in this order, each from the start " ++
      "mark, an invalid_ one only in the second pass; the first whose parts are all there gives the" ++
      " value of its action with EXTRA from the start of the first token to the end of the last, " ++
      "the mark after its last part. An alternative is left at its first missing part (a call that " ++
      "gives NULL, a lookahead that fails; an optional part is never missing), and when all are " ++
      "left the result is NULL with the mark where it was; an error ends the search at once, also " ++
      "with NULL.")
    "Grammar/python.gram:727-729" ``RYieldExpr ``rYieldExpr_proven,
  wholeEntry "pygrammar-whole-star-expressions" ["rule:star_expressions"]
    ("The function of the rule star_expressions[expr_ty]: | a=star_expression b=(',' " ++
      "c=star_expression { c })+ [','] { _PyAST_Tuple(CHECK(asdl_expr_seq*, " ++
      "_PyPegen_seq_insert_in_front(p, a, b)), Load, EXTRA) } | a=star_expression ',' { " ++
      "_PyAST_Tuple(CHECK(asdl_expr_seq*, _PyPegen_singleton_seq(p, a)), Load, EXTRA) } | " ++
      "star_expression -- whole, for every fuel and every entry state (no error set, level below " ++
      "MAXSTACK, the token under the mark readable). The alternatives are tried in this order, each" ++
      " from the start mark, an invalid_ one only in the second pass; the first whose parts are all" ++
      " there gives the value of its action with EXTRA from the start of the first token to the end" ++
      " of the last, the mark after its last part. An alternative is left at its first missing part" ++
      " (a call that gives NULL, a lookahead that fails; an optional part is never missing), and " ++
      "when all are left the result is NULL with the mark where it was; an error ends the search at" ++
      " once, also with NULL. The helpers it calls are stated with it: _loop1_56 (one or more " ++
      "rounds, NULL with the mark back when there is none), _tmp_162 (its alternatives in order).")
    "Grammar/python.gram:731-735" ``WStarExpressions ``wStarExpressions_proven,
  wholeEntry "pygrammar-whole-named-expression" ["rule:named_expression"]
    ("The function of the rule named_expression[expr_ty]: | assignment_expression | " ++
      "invalid_named_expression | expression !':=' -- whole, for every fuel and every entry state " ++
      "(no error set, level below MAXSTACK, the token under the mark readable). The alternatives " ++
      "are tried in this order, each from the start mark, an invalid_ one only in the second pass; " ++
      "the first whose parts are all there gives the value of its action, the mark after its last " ++
      "part. An alternative is left at its first missing part (a call that gives NULL, a lookahead " ++
      "that fails; an optional part is never missing), and when all are left the result is NULL " ++
      "with the mark where it was; an error ends the search at once, also with NULL.")
    "Grammar/python.gram:758-761" ``RNamedExpression ``rNamedExpression_proven,
  wholeEntry "pygrammar-whole-inversion" ["rule:inversion"]
    ("The function of the rule inversion[expr_ty] (memo): | 'not' a=inversion { " ++
      "_PyAST_UnaryOp(Not, a, EXTRA) } | comparison -- whole, for every fuel and every entry state " ++
      "(no error set, level below MAXSTACK, the token under the mark readable). (memo): a stored " ++
      "value at the mark is returned with its end and nothing is parsed; otherwise the result is " ++
      "stored. The alternatives are tried in this order, each from the start mark, an invalid_ one " ++
      "only in the second pass; the first whose parts are all there gives the value of its action " ++
      "with EXTRA from the start of the first token to the end of the last, the mark after its last" ++
      " part. An alternative is left at its first missing part (a call that gives NULL, a lookahead" ++
      " that fails; an optional part is never missing), and when all are left the result is NULL " ++
      "with the mark where it was; an error ends the search at once, also with NULL.")
    "Grammar/python.gram:777-779" ``RInversion ``rInversion_proven,
  wholeEntry "pygrammar-whole-comparison" ["rule:comparison"]
    ("The function of the rule comparison[expr_ty]: | a=bitwise_or b=compare_op_bitwise_or_pair+ {" ++
      " _PyAST_Compare( a, CHECK(asdl_int_seq*, _PyPegen_get_cmpops(p, b)), CHECK(asdl_expr_seq*, " ++
      "_PyPegen_get_exprs(p, b)), EXTRA) } | bitwise_or -- whole, for every fuel and every entry " ++
      "state (no error set, level below MAXSTACK, the token under the mark readable). The " ++
      "alternatives are tried in this order, each from the start mark, an invalid_ one only in the " ++
      "second pass; the first whose parts are all there gives the value of its action with EXTRA " ++
      "from the start of the first token to the end of the last, the mark after its last part. An " ++
      "alternative is left at its first missing part (a call that gives NULL, a lookahead that " ++
      "fails; an optional part is never missing), and when all are left the result is NULL with the" ++
      " mark where it was; an error ends the search at once, also with NULL. The helpers it calls " ++
      "are stated with it: _loop1_63 (one or more rounds, NULL with the mark back when there is " ++
      "none).")
    "Grammar/python.gram:784-791" ``WComparison ``wComparison_proven,
  wholeEntry "pygrammar-whole-bitwise-or" ["rule:bitwise_or"]
    ("The function of the rule bitwise_or[expr_ty]: | a=bitwise_or '|' b=bitwise_xor { " ++
      "_PyAST_BinOp(a, BitOr, b, EXTRA) } | bitwise_xor -- whole, for every fuel and every entry " ++
      "state (no error set, level below MAXSTACK, the token under the mark readable). Left " ++
      "recursion: a stored value at the mark is returned with its end, which is what the recursive " ++
      "call finds; otherwise the seed starts as NULL, and each round stores it, runs the " ++
      "alternatives from the start mark and keeps the new value only when it ends further on; the " ++
      "first round that does not returns the last seed with its end; an error returns NULL. In a " ++
      "round: The alternatives are tried in this order, each from the start mark, an invalid_ one " ++
      "only in the second pass; the first whose parts are all there gives the value of its action " ++
      "with EXTRA from the start of the first token to the end of the last, the mark after its last" ++
      " part. An alternative is left at its first missing part (a call that gives NULL, a lookahead" ++
      " that fails; an optional part is never missing), and when all are left the result is NULL " ++
      "with the mark where it was; an error ends the search at once, also with NULL.")
    "Grammar/python.gram:821-823" ``RBitwiseOr ``rBitwiseOr_proven,
  wholeEntry "pygrammar-whole-bitwise-xor" ["rule:bitwise_xor"]
    ("The function of the rule bitwise_xor[expr_ty]: | a=bitwise_xor '^' b=bitwise_and { " ++
      "_PyAST_BinOp(a, BitXor, b, EXTRA) } | bitwise_and -- whole, for every fuel and every entry " ++
      "state (no error set, level below MAXSTACK, the token under the mark readable). Left " ++
      "recursion: a stored value at the mark is returned with its end, which is what the recursive " ++
      "call finds; otherwise the seed starts as NULL, and each round stores it, runs the " ++
      "alternatives from the start mark and keeps the new value only when it ends further on; the " ++
      "first round that does not returns the last seed with its end; an error returns NULL. In a " ++
      "round: The alternatives are tried in this order, each from the start mark, an invalid_ one " ++
      "only in the second pass; the first whose parts are all there gives the value of its action " ++
      "with EXTRA from the start of the first token to the end of the last, the mark after its last" ++
      " part. An alternative is left at its first missing part (a call that gives NULL, a lookahead" ++
      " that fails; an optional part is never missing), and when all are left the result is NULL " ++
      "with the mark where it was; an error ends the search at once, also with NULL.")
    "Grammar/python.gram:825-827" ``RBitwiseXor ``rBitwiseXor_proven,
  wholeEntry "pygrammar-whole-bitwise-and" ["rule:bitwise_and"]
    ("The function of the rule bitwise_and[expr_ty]: | a=bitwise_and '&' b=shift_expr { " ++
      "_PyAST_BinOp(a, BitAnd, b, EXTRA) } | shift_expr -- whole, for every fuel and every entry " ++
      "state (no error set, level below MAXSTACK, the token under the mark readable). Left " ++
      "recursion: a stored value at the mark is returned with its end, which is what the recursive " ++
      "call finds; otherwise the seed starts as NULL, and each round stores it, runs the " ++
      "alternatives from the start mark and keeps the new value only when it ends further on; the " ++
      "first round that does not returns the last seed with its end; an error returns NULL. In a " ++
      "round: The alternatives are tried in this order, each from the start mark, an invalid_ one " ++
      "only in the second pass; the first whose parts are all there gives the value of its action " ++
      "with EXTRA from the start of the first token to the end of the last, the mark after its last" ++
      " part. An alternative is left at its first missing part (a call that gives NULL, a lookahead" ++
      " that fails; an optional part is never missing), and when all are left the result is NULL " ++
      "with the mark where it was; an error ends the search at once, also with NULL.")
    "Grammar/python.gram:829-831" ``RBitwiseAnd ``rBitwiseAnd_proven,
  wholeEntry "pygrammar-whole-shift-expr" ["rule:shift_expr"]
    ("The function of the rule shift_expr[expr_ty]: | a=shift_expr '<<' b=sum { _PyAST_BinOp(a, " ++
      "LShift, b, EXTRA) } | a=shift_expr '>>' b=sum { _PyAST_BinOp(a, RShift, b, EXTRA) } | " ++
      "invalid_arithmetic | sum -- whole, for every fuel and every entry state (no error set, level" ++
      " below MAXSTACK, the token under the mark readable). Left recursion: a stored value at the " ++
      "mark is returned with its end, which is what the recursive call finds; otherwise the seed " ++
      "starts as NULL, and each round stores it, runs the alternatives from the start mark and " ++
      "keeps the new value only when it ends further on; the first round that does not returns the " ++
      "last seed with its end; an error returns NULL. In a round: The alternatives are tried in " ++
      "this order, each from the start mark, an invalid_ one only in the second pass; the first " ++
      "whose parts are all there gives the value of its action with EXTRA from the start of the " ++
      "first token to the end of the last, the mark after its last part. An alternative is left at " ++
      "its first missing part (a call that gives NULL, a lookahead that fails; an optional part is " ++
      "never missing), and when all are left the result is NULL with the mark where it was; an " ++
      "error ends the search at once, also with NULL.")
    "Grammar/python.gram:833-837" ``RShiftExpr ``rShiftExpr_proven,
  wholeEntry "pygrammar-whole-sum" ["rule:sum"]
    ("The function of the rule sum[expr_ty]: | a=sum '+' b=term { _PyAST_BinOp(a, Add, b, EXTRA) }" ++
      " | a=sum '-' b=term { _PyAST_BinOp(a, Sub, b, EXTRA) } | term -- whole, for every fuel and " ++
      "every entry state (no error set, level below MAXSTACK, the token under the mark readable). " ++
      "Left recursion: a stored value at the mark is returned with its end, which is what the " ++
      "recursive call finds; otherwise the seed starts as NULL, and each round stores it, runs the " ++
      "alternatives from the start mark and keeps the new value only when it ends further on; the " ++
      "first round that does not returns the last seed with its end; an error returns NULL. In a " ++
      "round: The alternatives are tried in this order, each from the start mark, an invalid_ one " ++
      "only in the second pass; the first whose parts are all there gives the value of its action " ++
      "with EXTRA from the start of the first token to the end of the last, the mark after its last" ++
      " part. An alternative is left at its first missing part (a call that gives NULL, a lookahead" ++
      " that fails; an optional part is never missing), and when all are left the result is NULL " ++
      "with the mark where it was; an error ends the search at once, also with NULL.")
    "Grammar/python.gram:842-845" ``RSum ``rSum_proven,
  wholeEntry "pygrammar-whole-term" ["rule:term"]
    ("The function of the rule term[expr_ty]: | a=term '*' b=factor { _PyAST_BinOp(a, Mult, b, " ++
      "EXTRA) } | a=term '/' b=factor { _PyAST_BinOp(a, Div, b, EXTRA) } | a=term '//' b=factor { " ++
      "_PyAST_BinOp(a, FloorDiv, b, EXTRA) } | a=term '%' b=factor { _PyAST_BinOp(a, Mod, b, EXTRA)" ++
      " } | a=term '@' b=factor { CHECK_VERSION(expr_ty, 5, \"The '@' operator is\", _PyAST_BinOp(a, " ++
      "MatMult, b, EXTRA)) } | invalid_factor | factor -- whole, for every fuel and every entry " ++
      "state (no error set, level below MAXSTACK, the token under the mark readable). Left " ++
      "recursion: a stored value at the mark is returned with its end, which is what the recursive " ++
      "call finds; otherwise the seed starts as NULL, and each round stores it, runs the " ++
      "alternatives from the start mark and keeps the new value only when it ends further on; the " ++
      "first round that does not returns the last seed with its end; an error returns NULL. In a " ++
      "round: The alternatives are tried in this order, each from the start mark, an invalid_ one " ++
      "only in the second pass; the first whose parts are all there gives the value of its action " ++
      "with EXTRA from the start of the first token to the end of the last, the mark after its last" ++
      " part. An alternative is left at its first missing part (a call that gives NULL, a lookahead" ++
      " that fails; an optional part is never missing), and when all are left the result is NULL " ++
      "with the mark where it was; an error ends the search at once, also with NULL.")
    "Grammar/python.gram:847-854" ``RTerm ``rTerm_proven,
  wholeEntry "pygrammar-whole-factor" ["rule:factor"]
    ("The function of the rule factor[expr_ty] (memo): | '+' a=factor { _PyAST_UnaryOp(UAdd, a, " ++
      "EXTRA) } | '-' a=factor { _PyAST_UnaryOp(USub, a, EXTRA) } | '~' a=factor { " ++
      "_PyAST_UnaryOp(Invert, a, EXTRA) } | power -- whole, for every fuel and every entry state " ++
      "(no error set, level below MAXSTACK, the token under the mark readable). (memo): a stored " ++
      "value at the mark is returned with its end and nothing is parsed; otherwise the result is " ++
      "stored. The alternatives are tried in this order, each from the start mark, an invalid_ one " ++
      "only in the second pass; the first whose parts are all there gives the value of its action " ++
      "with EXTRA from the start of the first token to the end of the last, the mark after its last" ++
      " part. An alternative is left at its first missing part (a call that gives NULL, a lookahead" ++
      " that fails; an optional part is never missing), and when all are left the result is NULL " ++
      "with the mark where it was; an error ends the search at once, also with NULL.")
    "Grammar/python.gram:856-860" ``RFactor ``rFactor_proven,
  wholeEntry "pygrammar-whole-power" ["rule:power"]
    ("The function of the rule power[expr_ty]: | a=await_primary '**' b=factor { _PyAST_BinOp(a, " ++
      "Pow, b, EXTRA) } | await_primary -- whole, for every fuel and every entry state (no error " ++
      "set, level below MAXSTACK, the token under the mark readable). The alternatives are tried in" ++
      " this order, each from the start mark, an invalid_ one only in the second pass; the first " ++
      "whose parts are all there gives the value of its action with EXTRA from the start of the " ++
      "first token to the end of the last, the mark after its last part. An alternative is left at " ++
      "its first missing part (a call that gives NULL, a lookahead that fails; an optional part is " ++
      "never missing), and when all are left the result is NULL with the mark where it was; an " ++
      "error ends the search at once, also with NULL.")
    "Grammar/python.gram:862-864" ``RPower ``rPower_proven,
  wholeEntry "pygrammar-whole-await-primary" ["rule:await_primary"]
    ("The function of the rule await_primary[expr_ty] (memo): | 'await' a=primary { " ++
      "CHECK_VERSION(expr_ty, 5, \"Await expressions are\", _PyAST_Await(a, EXTRA)) } | primary -- " ++
      "whole, for every fuel and every entry state (no error set, level below MAXSTACK, the token " ++
      "under the mark readable). (memo): a stored value at the mark is returned with its end and " ++
      "nothing is parsed; otherwise the result is stored. The alternatives are tried in this order," ++
      " each from the start mark, an invalid_ one only in the second pass; the first whose parts " ++
      "are all there gives the value of its action with EXTRA from the start of the first token to " ++
      "the end of the last, the mark after its last part. An alternative is left at its first " ++
      "missing part (a call that gives NULL, a lookahead that fails; an optional part is never " ++
      "missing), and when all are left the result is NULL with the mark where it was; an error ends" ++
      " the search at once, also with NULL.")
    "Grammar/python.gram:871-873" ``RAwaitPrimary ``rAwaitPrimary_proven,
  wholeEntry "pygrammar-whole-primary" ["rule:primary"]
    ("The function of the rule primary[expr_ty]: | a=primary '.' b=NAME { _PyAST_Attribute(a, " ++
      "b->v.Name.id, Load, EXTRA) } | a=primary b=genexp { _PyAST_Call(a, CHECK(asdl_expr_seq*, " ++
      "(asdl_expr_seq*)_PyPegen_singleton_seq(p, b)), NULL, EXTRA) } | a=primary '(' b=[arguments] " ++
      "')' { _PyAST_Call(a, (b) ? ((expr_ty) b)->v.Call.args : NULL, (b) ? ((expr_ty) " ++
      "b)->v.Call.keywords : NULL, EXTRA) } | a=primary '[' b=slices ']' { _PyAST_Subscript(a, b, " ++
      "Load, EXTRA) } | atom -- whole, for every fuel and every entry state (no error set, level " ++
      "below MAXSTACK, the token under the mark readable). Left recursion: a stored value at the " ++
      "mark is returned with its end, which is what the recursive call finds; otherwise the seed " ++
      "starts as NULL, and each round stores it, runs the alternatives from the start mark and " ++
      "keeps the new value only when it ends further on; the first round that does not returns the " ++
      "last seed with its end; an error returns NULL. In a round: The alternatives are tried in " ++
      "this order, each from the start mark, an invalid_ one only in the second pass; the first " ++
      "whose parts are all there gives the value of its action with EXTRA from the start of the " ++
      "first token to the end of the last, the mark after its last part. An alternative is left at " ++
      "its first missing part (a call that gives NULL, a lookahead that fails; an optional part is " ++
      "never missing), and when all are left the result is NULL with the mark where it was; an " ++
      "error ends the search at once, also with NULL.")
    "Grammar/python.gram:875-884" ``RPrimary ``rPrimary_proven,
  wholeEntry "pygrammar-whole-slices" ["rule:slices"]
    ("The function of the rule slices[expr_ty]: | a=slice !',' { a } | " ++
      "a[asdl_expr_seq*]=','.(slice | starred_expression)+ [','] { _PyAST_Tuple(a, Load, EXTRA) } " ++
      "-- whole, for every fuel and every entry state (no error set, level below MAXSTACK, the " ++
      "token under the mark readable). The alternatives are tried in this order, each from the " ++
      "start mark, an invalid_ one only in the second pass; the first whose parts are all there " ++
      "gives the value of its action with EXTRA from the start of the first token to the end of the" ++
      " last, the mark after its last part. An alternative is left at its first missing part (a " ++
      "call that gives NULL, a lookahead that fails; an optional part is never missing), and when " ++
      "all are left the result is NULL with the mark where it was; an error ends the search at " ++
      "once, also with NULL. The helpers it calls are stated with it: _loop0_65 (zero or more " ++
      "rounds, in order, up to the first that lacks a part), _gather_66 (the first item, then its " ++
      "loop over separator and item; no first item is NULL with the mark back), _tmp_165 (its " ++
      "alternatives in order).")
    "Grammar/python.gram:886-888" ``WSlices ``wSlices_proven,
  wholeEntry "pygrammar-whole-slice" ["rule:slice"]
    ("The function of the rule slice[expr_ty]: | a=[expression] ':' b=[expression] c=[':' " ++
      "d=[expression] { d }] { _PyAST_Slice(a, b, c, EXTRA) } | a=named_expression { a } -- whole, " ++
      "for every fuel and every entry state (no error set, level below MAXSTACK, the token under " ++
      "the mark readable). The alternatives are tried in this order, each from the start mark, an " ++
      "invalid_ one only in the second pass; the first whose parts are all there gives the value of" ++
      " its action with EXTRA from the start of the first token to the end of the last, the mark " ++
      "after its last part. An alternative is left at its first missing part (a call that gives " ++
      "NULL, a lookahead that fails; an optional part is never missing), and when all are left the " ++
      "result is NULL with the mark where it was; an error ends the search at once, also with NULL." ++
      " The helpers it calls are stated with it: _tmp_67 (its alternatives in order).")
    "Grammar/python.gram:890-892" ``WSlice ``wSlice_proven,
  wholeEntry "pygrammar-whole-atom" ["rule:atom"]
    ("The function of the rule atom[expr_ty]: | NAME | 'True' { _PyAST_Constant(Py_True, NULL, " ++
      "EXTRA) } | 'False' { _PyAST_Constant(Py_False, NULL, EXTRA) } | 'None' { " ++
      "_PyAST_Constant(Py_None, NULL, EXTRA) } | &(STRING|FSTRING_START|TSTRING_START) strings | " ++
      "NUMBER | &'(' (genexp | tuple | group) | &'[' (listcomp | list) | &'{' (dictcomp | setcomp |" ++
      " dict | set) | '...' { _PyAST_Constant(Py_Ellipsis, NULL, EXTRA) } -- whole, for every fuel " ++
      "and every entry state (no error set, level below MAXSTACK, the token under the mark " ++
      "readable). The alternatives are tried in this order, each from the start mark, an invalid_ " ++
      "one only in the second pass; the first whose parts are all there gives the value of its " ++
      "action with EXTRA from the start of the first token to the end of the last, the mark after " ++
      "its last part. An alternative is left at its first missing part (a call that gives NULL, a " ++
      "lookahead that fails; an optional part is never missing), and when all are left the result " ++
      "is NULL with the mark where it was; an error ends the search at once, also with NULL. The " ++
      "helpers it calls are stated with it: _tmp_42 (its alternatives in order), _tmp_68 (its " ++
      "alternatives in order), _tmp_69 (its alternatives in order), _tmp_70 (its alternatives in " ++
      "order).")
    "Grammar/python.gram:894-904" ``WAtom ``wAtom_proven,
  wholeEntry "pygrammar-whole-lambdef" ["rule:lambdef"]
    ("The function of the rule lambdef[expr_ty]: | 'lambda' a=[lambda_params] ':' b=expression { " ++
      "_PyAST_Lambda((a) ? a : CHECK(arguments_ty, _PyPegen_empty_arguments(p)), b, EXTRA) } -- " ++
      "whole, for every fuel and every entry state (no error set, level below MAXSTACK, the token " ++
      "under the mark readable). The alternatives are tried in this order, each from the start " ++
      "mark, an invalid_ one only in the second pass; the first whose parts are all there gives the" ++
      " value of its action with EXTRA from the start of the first token to the end of the last, " ++
      "the mark after its last part. An alternative is left at its first missing part (a call that " ++
      "gives NULL, a lookahead that fails; an optional part is never missing), and when all are " ++
      "left the result is NULL with the mark where it was; an error ends the search at once, also " ++
      "with NULL.")
    "Grammar/python.gram:913-915" ``RLambdef ``rLambdef_proven,
  wholeEntry "pygrammar-whole-lambda-star-etc" ["rule:lambda_star_etc"]
    ("The function of the rule lambda_star_etc[StarEtc*]: | invalid_lambda_star_etc | '*' " ++
      "a=lambda_param_no_default b=lambda_param_maybe_default* c=[lambda_kwds] { " ++
      "_PyPegen_star_etc(p, a, b, c) } | '*' ',' b=lambda_param_maybe_default+ c=[lambda_kwds] { " ++
      "_PyPegen_star_etc(p, NULL, b, c) } | a=lambda_kwds { _PyPegen_star_etc(p, NULL, NULL, a) } " ++
      "-- whole, for every fuel and every entry state (no error set, level below MAXSTACK, the " ++
      "token under the mark readable). The alternatives are tried in this order, each from the " ++
      "start mark, an invalid_ one only in the second pass; the first whose parts are all there " ++
      "gives the value of its action, the mark after its last part. An alternative is left at its " ++
      "first missing part (a call that gives NULL, a lookahead that fails; an optional part is " ++
      "never missing), and when all are left the result is NULL with the mark where it was; an " ++
      "error ends the search at once, also with NULL. The helpers it calls are stated with it: " ++
      "_loop0_76 (zero or more rounds, in order, up to the first that lacks a part), _loop1_77 (one" ++
      " or more rounds, NULL with the mark back when there is none).")
    "Grammar/python.gram:943-949" ``WLambdaStarEtc ``wLambdaStarEtc_proven,
  wholeEntry "pygrammar-whole-set" ["rule:set"]
    ("The function of the rule set[expr_ty]: '{' a=star_named_expressions_sequence '}' { " ++
      "_PyAST_Set(a, EXTRA) } -- whole, for every fuel and every entry state (no error set, level " ++
      "below MAXSTACK, the token under the mark readable). The alternatives are tried in this " ++
      "order, each from the start mark, an invalid_ one only in the second pass; the first whose " ++
      "parts are all there gives the value of its action with EXTRA from the start of the first " ++
      "token to the end of the last, the mark after its last part. An alternative is left at its " ++
      "first missing part (a call that gives NULL, a lookahead that fails; an optional part is " ++
      "never missing), and when all are left the result is NULL with the mark where it was; an " ++
      "error ends the search at once, also with NULL.")
    "Grammar/python.gram:1023" ``RSet ``rSet_proven,
  wholeEntry "pygrammar-whole-star-targets" ["rule:star_targets"]
    ("The function of the rule star_targets[expr_ty]: | a=star_target !',' { a } | a=star_target " ++
      "b=(',' c=star_target { c })* [','] { _PyAST_Tuple(CHECK(asdl_expr_seq*, " ++
      "_PyPegen_seq_insert_in_front(p, a, b)), Store, EXTRA) } -- whole, for every fuel and every " ++
      "entry state (no error set, level below MAXSTACK, the token under the mark readable). The " ++
      "alternatives are tried in this order, each from the start mark, an invalid_ one only in the " ++
      "second pass; the first whose parts are all there gives the value of its action with EXTRA " ++
      "from the start of the first token to the end of the last, the mark after its last part. An " ++
      "alternative is left at its first missing part (a call that gives NULL, a lookahead that " ++
      "fails; an optional part is never missing), and when all are left the result is NULL with the" ++
      " mark where it was; an error ends the search at once, also with NULL. The helpers it calls " ++
      "are stated with it: _loop0_97 (zero or more rounds, in order, up to the first that lacks a " ++
      "part), _tmp_168 (its alternatives in order).")
    "Grammar/python.gram:1118-1121" ``WStarTargets ``wStarTargets_proven,
  wholeEntry "pygrammar-whole-star-target" ["rule:star_target"]
    ("The function of the rule star_target[expr_ty] (memo): | '*' a=(!'*' star_target) { " ++
      "_PyAST_Starred(CHECK(expr_ty, _PyPegen_set_expr_context(p, a, Store)), Store, EXTRA) } | " ++
      "target_with_star_atom -- whole, for every fuel and every entry state (no error set, level " ++
      "below MAXSTACK, the token under the mark readable). (memo): a stored value at the mark is " ++
      "returned with its end and nothing is parsed; otherwise the result is stored. The " ++
      "alternatives are tried in this order, each from the start mark, an invalid_ one only in the " ++
      "second pass; the first whose parts are all there gives the value of its action with EXTRA " ++
      "from the start of the first token to the end of the last, the mark after its last part. An " ++
      "alternative is left at its first missing part (a call that gives NULL, a lookahead that " ++
      "fails; an optional part is never missing), and when all are left the result is NULL with the" ++
      " mark where it was; an error ends the search at once, also with NULL. The helpers it calls " ++
      "are stated with it: _tmp_101 (its alternatives in order).")
    "Grammar/python.gram:1129-1132" ``WStarTarget ``wStarTarget_proven,
  wholeEntry "pygrammar-whole-target-with-star-atom" ["rule:target_with_star_atom"]
    ("The function of the rule target_with_star_atom[expr_ty] (memo): | a=t_primary '.' b=NAME " ++
      "!t_lookahead { _PyAST_Attribute(a, b->v.Name.id, Store, EXTRA) } | a=t_primary '[' b=slices " ++
      "']' !t_lookahead { _PyAST_Subscript(a, b, Store, EXTRA) } | star_atom -- whole, for every " ++
      "fuel and every entry state (no error set, level below MAXSTACK, the token under the mark " ++
      "readable). (memo): a stored value at the mark is returned with its end and nothing is " ++
      "parsed; otherwise the result is stored. The alternatives are tried in this order, each from " ++
      "the start mark, an invalid_ one only in the second pass; the first whose parts are all there" ++
      " gives the value of its action with EXTRA from the start of the first token to the end of " ++
      "the last, the mark after its last part. An alternative is left at its first missing part (a " ++
      "call that gives NULL, a lookahead that fails; an optional part is never missing), and when " ++
      "all are left the result is NULL with the mark where it was; an error ends the search at " ++
      "once, also with NULL.")
    "Grammar/python.gram:1134-1137" ``RTargetWithStarAtom ``rTargetWithStarAtom_proven,
  wholeEntry "pygrammar-whole-single-target" ["rule:single_target"]
    ("The function of the rule single_target[expr_ty]: | single_subscript_attribute_target | " ++
      "a=NAME { _PyPegen_set_expr_context(p, a, Store) } | '(' a=single_target ')' { a } -- whole, " ++
      "for every fuel and every entry state (no error set, level below MAXSTACK, the token under " ++
      "the mark readable). The alternatives are tried in this order, each from the start mark, an " ++
      "invalid_ one only in the second pass; the first whose parts are all there gives the value of" ++
      " its action, the mark after its last part. An alternative is left at its first missing part " ++
      "(a call that gives NULL, a lookahead that fails; an optional part is never missing), and " ++
      "when all are left the result is NULL with the mark where it was; an error ends the search at" ++
      " once, also with NULL.")
    "Grammar/python.gram:1145-1148" ``RSingleTarget ``rSingleTarget_proven,
  wholeEntry "pygrammar-whole-t-primary" ["rule:t_primary"]
    ("The function of the rule t_primary[expr_ty]: | a=t_primary '.' b=NAME &t_lookahead { " ++
      "_PyAST_Attribute(a, b->v.Name.id, Load, EXTRA) } | a=t_primary '[' b=slices ']' &t_lookahead" ++
      " { _PyAST_Subscript(a, b, Load, EXTRA) } | a=t_primary b=genexp &t_lookahead { " ++
      "_PyAST_Call(a, CHECK(asdl_expr_seq*, (asdl_expr_seq*)_PyPegen_singleton_seq(p, b)), NULL, " ++
      "EXTRA) } | a=t_primary '(' b=[arguments] ')' &t_lookahead { _PyAST_Call(a, (b) ? ((expr_ty) " ++
      "b)->v.Call.args : NULL, (b) ? ((expr_ty) b)->v.Call.keywords : NULL, EXTRA) } | a=atom " ++
      "&t_lookahead { a } -- whole, for every fuel and every entry state (no error set, level below" ++
      " MAXSTACK, the token under the mark readable). Left recursion: a stored value at the mark is" ++
      " returned with its end, which is what the recursive call finds; otherwise the seed starts as" ++
      " NULL, and each round stores it, runs the alternatives from the start mark and keeps the new" ++
      " value only when it ends further on; the first round that does not returns the last seed " ++
      "with its end; an error returns NULL. In a round: The alternatives are tried in this order, " ++
      "each from the start mark, an invalid_ one only in the second pass; the first whose parts are" ++
      " all there gives the value of its action with EXTRA from the start of the first token to the" ++
      " end of the last, the mark after its last part. An alternative is left at its first missing " ++
      "part (a call that gives NULL, a lookahead that fails; an optional part is never missing), " ++
      "and when all are left the result is NULL with the mark where it was; an error ends the " ++
      "search at once, also with NULL.")
    "Grammar/python.gram:1154-1164" ``RTPrimary ``rTPrimary_proven,
  wholeEntry "pygrammar-whole-del-targets" ["rule:del_targets"]
    ("The function of the rule del_targets[asdl_expr_seq*]: a[asdl_expr_seq*]=','.del_target+ " ++
      "[','] { a } -- whole, for every fuel and every entry state (no error set, level below " ++
      "MAXSTACK, the token under the mark readable). The alternatives are tried in this order, each" ++
      " from the start mark, an invalid_ one only in the second pass; the first whose parts are all" ++
      " there gives the value of its action, the mark after its last part. An alternative is left " ++
      "at its first missing part (a call that gives NULL, a lookahead that fails; an optional part " ++
      "is never missing), and when all are left the result is NULL with the mark where it was; an " ++
      "error ends the search at once, also with NULL. The helpers it calls are stated with it: " ++
      "_loop0_102 (zero or more rounds, in order, up to the first that lacks a part), _gather_103 " ++
      "(the first item, then its loop over separator and item; no first item is NULL with the mark " ++
      "back).")
    "Grammar/python.gram:1171" ``WDelTargets ``wDelTargets_proven,
  wholeEntry "pygrammar-whole-del-target" ["rule:del_target"]
    ("The function of the rule del_target[expr_ty] (memo): | a=t_primary '.' b=NAME !t_lookahead {" ++
      " _PyAST_Attribute(a, b->v.Name.id, Del, EXTRA) } | a=t_primary '[' b=slices ']' !t_lookahead" ++
      " { _PyAST_Subscript(a, b, Del, EXTRA) } | del_t_atom -- whole, for every fuel and every " ++
      "entry state (no error set, level below MAXSTACK, the token under the mark readable). (memo):" ++
      " a stored value at the mark is returned with its end and nothing is parsed; otherwise the " ++
      "result is stored. The alternatives are tried in this order, each from the start mark, an " ++
      "invalid_ one only in the second pass; the first whose parts are all there gives the value of" ++
      " its action with EXTRA from the start of the first token to the end of the last, the mark " ++
      "after its last part. An alternative is left at its first missing part (a call that gives " ++
      "NULL, a lookahead that fails; an optional part is never missing), and when all are left the " ++
      "result is NULL with the mark where it was; an error ends the search at once, also with NULL.")
    "Grammar/python.gram:1173-1176" ``RDelTarget ``rDelTarget_proven,
  wholeEntry "pygrammar-whole-invalid-assignment" ["rule:invalid_assignment"]
    ("The function of the rule invalid_assignment: | a=invalid_ann_assign_target ':' expression { " ++
      "RAISE_SYNTAX_ERROR_KNOWN_LOCATION( a, \"only single target (not %s) can be annotated\", " ++
      "_PyPegen_get_expr_name(a) )} | a=star_named_expression ',' star_named_expressions* ':' " ++
      "expression { RAISE_SYNTAX_ERROR_KNOWN_LOCATION(a, \"only single target (not tuple) can be " ++
      "annotated\") } | a=expression ':' expression { RAISE_SYNTAX_ERROR_KNOWN_LOCATION(a, \"illegal " ++
      "target for annotation\") } | (star_targets '=')* a=star_expressions '=' { " ++
      "RAISE_SYNTAX_ERROR_INVALID_TARGET(STAR_TARGETS, a) } | (star_targets '=')* a=yield_expr '=' " ++
      "{ RAISE_SYNTAX_ERROR_KNOWN_LOCATION(a, \"assignment to yield expression not possible\") } | " ++
      "a=star_expressions augassign annotated_rhs { RAISE_SYNTAX_ERROR_KNOWN_LOCATION( a, \"'%s' is " ++
      "an illegal expression for augmented assignment\", _PyPegen_get_expr_name(a) )} -- whole, for " ++
      "every fuel and every entry state (no error set, level below MAXSTACK, the token under the " ++
      "mark readable). The alternatives are tried in this order, each from the start mark, an " ++
      "invalid_ one only in the second pass; the first whose parts are all there gives the value of" ++
      " its action, the mark after its last part. An alternative is left at its first missing part " ++
      "(a call that gives NULL, a lookahead that fails; an optional part is never missing), and " ++
      "when all are left the result is NULL with the mark where it was; an error ends the search at" ++
      " once, also with NULL. The helpers it calls are stated with it: _loop0_121 (zero or more " ++
      "rounds, in order, up to the first that lacks a part), _loop0_122 (zero or more rounds, in " ++
      "order, up to the first that lacks a part), _tmp_159 (its alternatives in order).")
    "Grammar/python.gram:1297-1316" ``WInvalidAssignment ``wInvalidAssignment_proven,
  wholeEntry "pygrammar-whole-invalid-ann-assign-target" ["rule:invalid_ann_assign_target"]
    ("The function of the rule invalid_ann_assign_target[expr_ty]: | list | tuple | '(' " ++
      "a=invalid_ann_assign_target ')' { a } -- whole, for every fuel and every entry state (no " ++
      "error set, level below MAXSTACK, the token under the mark readable). The alternatives are " ++
      "tried in this order, each from the start mark, an invalid_ one only in the second pass; the " ++
      "first whose parts are all there gives the value of its action, the mark after its last part." ++
      " An alternative is left at its first missing part (a call that gives NULL, a lookahead that " ++
      "fails; an optional part is never missing), and when all are left the result is NULL with the" ++
      " mark where it was; an error ends the search at once, also with NULL.")
    "Grammar/python.gram:1317-1320" ``RInvalidAnnAssignTarget ``rInvalidAnnAssignTarget_proven,
  wholeEntry "pygrammar-whole-invalid-raise-stmt" ["rule:invalid_raise_stmt"]
    ("The function of the rule invalid_raise_stmt: | a='raise' b='from' { " ++
      "RAISE_SYNTAX_ERROR_KNOWN_RANGE(a, b, \"did you forget an expression between 'raise' and " ++
      "'from'?\") } | 'raise' expression a='from' { RAISE_SYNTAX_ERROR_KNOWN_LOCATION(a, \"did you " ++
      "forget an expression after 'from'?\") } -- whole, for every fuel and every entry state (no " ++
      "error set, level below MAXSTACK, the token under the mark readable). The alternatives are " ++
      "tried in this order, each from the start mark, an invalid_ one only in the second pass; the " ++
      "first whose parts are all there gives the value of its action, the mark after its last part." ++
      " An alternative is left at its first missing part (a call that gives NULL, a lookahead that " ++
      "fails; an optional part is never missing), and when all are left the result is NULL with the" ++
      " mark where it was; an error ends the search at once, also with NULL.")
    "Grammar/python.gram:1321-1325" ``RInvalidRaiseStmt ``rInvalidRaiseStmt_proven,
  wholeEntry "pygrammar-whole-invalid-assert-stmt" ["rule:invalid_assert_stmt"]
    ("The function of the rule invalid_assert_stmt: | 'assert' a=expression '=' b=expression { " ++
      "RAISE_SYNTAX_ERROR_KNOWN_RANGE( a, b, \"cannot assign to %s here. Maybe you meant '==' " ++
      "instead of '='?\", _PyPegen_get_expr_name(a)) } | 'assert' expression ',' a=expression '=' " ++
      "b=expression { RAISE_SYNTAX_ERROR_KNOWN_RANGE( a, b, \"cannot assign to %s here. Maybe you " ++
      "meant '==' instead of '='?\", _PyPegen_get_expr_name(a)) } | 'assert' a=expression ':=' " ++
      "b=expression { RAISE_SYNTAX_ERROR_KNOWN_RANGE( a, b, \"cannot use named expression without " ++
      "parentheses here\") } | 'assert' expression ',' a=expression ':=' b=expression { " ++
      "RAISE_SYNTAX_ERROR_KNOWN_RANGE( a, b, \"cannot use named expression without parentheses " ++
      "here\") } -- whole, for every fuel and every entry state (no error set, level below MAXSTACK," ++
      " the token under the mark readable). The alternatives are tried in this order, each from the" ++
      " start mark, an invalid_ one only in the second pass; the first whose parts are all there " ++
      "gives the value of its action, the mark after its last part. An alternative is left at its " ++
      "first missing part (a call that gives NULL, a lookahead that fails; an optional part is " ++
      "never missing), and when all are left the result is NULL with the mark where it was; an " ++
      "error ends the search at once, also with NULL.")
    "Grammar/python.gram:1329-1347" ``RInvalidAssertStmt ``rInvalidAssertStmt_proven,
  wholeEntry "pygrammar-whole-invalid-import" ["rule:invalid_import"]
    ("The function of the rule invalid_import: | a='import' ','.dotted_name+ 'from' dotted_name { " ++
      "RAISE_SYNTAX_ERROR_STARTING_FROM(a, \"Did you mean to use 'from ... import ...' instead?\") } " ++
      "| 'import' token=NEWLINE { RAISE_SYNTAX_ERROR_STARTING_FROM(token, \"Expected one or more " ++
      "names after 'import'\") } -- whole, for every fuel and every entry state (no error set, level" ++
      " below MAXSTACK, the token under the mark readable). The alternatives are tried in this " ++
      "order, each from the start mark, an invalid_ one only in the second pass; the first whose " ++
      "parts are all there gives the value of its action, the mark after its last part. An " ++
      "alternative is left at its first missing part (a call that gives NULL, a lookahead that " ++
      "fails; an optional part is never missing), and when all are left the result is NULL with the" ++
      " mark where it was; an error ends the search at once, also with NULL. The helpers it calls " ++
      "are stated with it: _loop0_137 (zero or more rounds, in order, up to the first that lacks a " ++
      "part), _gather_138 (the first item, then its loop over separator and item; no first item is " ++
      "NULL with the mark back).")
    "Grammar/python.gram:1433-1437" ``WInvalidImport ``wInvalidImport_proven
]

end PyLean.PyGrammar.Peg
