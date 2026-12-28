import PyLean.PyGrammar.Peg.Rules.WholeHelpers

/-! Rules of `Grammar/python.gram` stated whole (`Whole.lean`), part 1: each alternative in order, its
items, what its action builds or raises, and `NULL` with the mark back when each is missing a
part. -/

namespace PyLean.PyGrammar.Peg

open Lexer

/-- `eval` (2), `Grammar/python.gram:91-91`:
```
eval[mod_ty]: a=expressions NEWLINE* ENDMARKER { _PyAST_Expression(a, p->arena) }
```
Rules: 108 `expressions`, 278 `_loop0_1`. Tokens: 0 `ENDMARKER`. -/
abbrev SEval : List SAlt := [
  ⟨[.call (.rule 108), .call (.rule 278), .call (.tok 0)], false,
    oPure (fun env => mkAst .Expression [v env 0])⟩]
/-- `eval` is the rule of these alternatives. -/
def REval : Prop := PlainOf callRule 2 SEval
theorem rEval_proven : REval := by whole_plain
/-- `eval` with the helper rules it calls. -/
def WEval : Prop := REval ∧ HLoop01
theorem wEval_proven : WEval := ⟨rEval_proven, hLoop01_proven⟩

/-- `func_type` (3), `Grammar/python.gram:92-92`:
```
func_type[mod_ty]: '(' a=[type_expressions] ')' '->' b=expression NEWLINE* ENDMARKER { _PyAST_FunctionType(a, b, p->arena) }
```
Rules: 109 `expression`, 206 `type_expressions`, 278 `_loop0_1`. Tokens: 0 `ENDMARKER`, 7 `(`, 8
`)`, 51 `->`. -/
abbrev SFuncType : List SAlt := [
  ⟨[.call (.tok 7), .opt (.rule 206), .call (.tok 8), .call (.tok 51), .call (.rule 109), .call (.rule 278), .call (.tok 0)], false,
    oPure (fun env => mkAst .FunctionType [v env 1, v env 4])⟩]
/-- `func_type` is the rule of these alternatives. -/
def RFuncType : Prop := PlainOf callRule 3 SFuncType
theorem rFuncType_proven : RFuncType := by whole_plain
/-- `func_type` with the helper rules it calls. -/
def WFuncType : Prop := RFuncType ∧ HLoop01
theorem wFuncType_proven : WFuncType := ⟨rFuncType_proven, hLoop01_proven⟩

/-- `statement` (5), `Grammar/python.gram:99-103`:
```
statement[asdl_stmt_seq*]:
    | a=compound_stmt { _PyPegen_register_stmts(p ,
                           (asdl_stmt_seq*)_PyPegen_singleton_seq(p, a)
                        ) }
    | a[asdl_stmt_seq*]=simple_stmts { a }
```
Rules: 8 `simple_stmts`, 10 `compound_stmt`. -/
abbrev SStatement : List SAlt := [
  ⟨[.call (.rule 10)], false,
    oState (fun env s => registerStmts (.seq [v env 0]) s)⟩,
  ⟨[.call (.rule 8)], false,
    oVar 0⟩]
/-- `statement` is the rule of these alternatives. -/
def RStatement : Prop := PlainOf callRule 5 SStatement
theorem rStatement_proven : RStatement := by whole_plain

/-- `simple_stmt` (9), `Grammar/python.gram:121-135`:
```
simple_stmt[stmt_ty] (memo):
    | assignment
    | &"type" type_alias
    | &('import' | 'from' | "lazy") import_stmt
    | e=star_expressions { _PyAST_Expr(e, EXTRA) }
    | &'return' return_stmt
    | &'raise' raise_stmt
    | &'pass' pass_stmt
    | &'del' del_stmt
    | &'yield' yield_stmt
    | &'assert' assert_stmt
    | &'break' break_stmt
    | &'continue' continue_stmt
    | &'global' global_stmt
    | &'nonlocal' nonlocal_stmt
```
Rules: 11 `assignment`, 14 `return_stmt`, 15 `raise_stmt`, 16 `pass_stmt`, 17 `break_stmt`, 18
`continue_stmt`, 19 `global_stmt`, 20 `nonlocal_stmt`, 21 `del_stmt`, 22 `yield_stmt`, 23
`assert_stmt`, 24 `import_stmt`, 101 `type_alias`, 112 `star_expressions`, 282 `_tmp_5`. Tokens:
522 `return`, 527 `pass`, 528 `break`, 529 `continue`, 530 `global`, 531 `nonlocal`, 588 `yield`,
632 `raise`, 634 `del`, 638 `assert`. Soft keywords: [116, 121, 112, 101] `type`. -/
abbrev SSimpleStmt : List SAlt := [
  ⟨[.call (.rule 11)], false,
    oVar0⟩,
  ⟨[.look true (.softKw [116, 121, 112, 101]), .call (.rule 101)], false,
    oVar0⟩,
  ⟨[.look true (.rule 282), .call (.rule 24)], false,
    oVar0⟩,
  ⟨[.call (.rule 112)], false,
    oPureX (fun env l => mkAt .Expr [v env 0] l)⟩,
  ⟨[.look true (.tok 522), .call (.rule 14)], false,
    oVar0⟩,
  ⟨[.look true (.tok 632), .call (.rule 15)], false,
    oVar0⟩,
  ⟨[.look true (.tok 527), .call (.rule 16)], false,
    oVar0⟩,
  ⟨[.look true (.tok 634), .call (.rule 21)], false,
    oVar0⟩,
  ⟨[.look true (.tok 588), .call (.rule 22)], false,
    oVar0⟩,
  ⟨[.look true (.tok 638), .call (.rule 23)], false,
    oVar0⟩,
  ⟨[.look true (.tok 528), .call (.rule 17)], false,
    oVar0⟩,
  ⟨[.look true (.tok 529), .call (.rule 18)], false,
    oVar0⟩,
  ⟨[.look true (.tok 530), .call (.rule 19)], false,
    oVar0⟩,
  ⟨[.look true (.tok 531), .call (.rule 20)], false,
    oVar0⟩]
/-- `simple_stmt` is the rule of these alternatives. -/
def RSimpleStmt : Prop := MemoOf true callRule 9 SSimpleStmt
theorem rSimpleStmt_proven : RSimpleStmt := by whole_memo_extra
/-- `simple_stmt` with the helper rules it calls. -/
def WSimpleStmt : Prop := RSimpleStmt ∧ HTmp5
theorem wSimpleStmt_proven : WSimpleStmt := ⟨rSimpleStmt_proven, hTmp5_proven⟩

/-- `compound_stmt` (10), `Grammar/python.gram:137-145`:
```
compound_stmt[stmt_ty]:
    | &('def' | '@' | 'async') function_def
    | &'if' if_stmt
    | &('class' | '@') class_def
    | &('with' | 'async') with_stmt
    | &('for' | 'async') for_stmt
    | &'try' try_stmt
    | &'while' while_stmt
    | match_stmt
```
Rules: 35 `class_def`, 37 `function_def`, 54 `if_stmt`, 57 `while_stmt`, 58 `for_stmt`, 59
`with_stmt`, 61 `try_stmt`, 65 `match_stmt`, 283 `_tmp_6`, 284 `_tmp_7`, 285 `_tmp_8`, 286
`_tmp_9`. Tokens: 674 `try`, 700 `if`, 707 `while`. -/
abbrev SCompoundStmt : List SAlt := [
  ⟨[.look true (.rule 283), .call (.rule 37)], false,
    oVar0⟩,
  ⟨[.look true (.tok 700), .call (.rule 54)], false,
    oVar0⟩,
  ⟨[.look true (.rule 284), .call (.rule 35)], false,
    oVar0⟩,
  ⟨[.look true (.rule 285), .call (.rule 59)], false,
    oVar0⟩,
  ⟨[.look true (.rule 286), .call (.rule 58)], false,
    oVar0⟩,
  ⟨[.look true (.tok 674), .call (.rule 61)], false,
    oVar0⟩,
  ⟨[.look true (.tok 707), .call (.rule 57)], false,
    oVar0⟩,
  ⟨[.call (.rule 65)], false,
    oVar0⟩]
/-- `compound_stmt` is the rule of these alternatives. -/
def RCompoundStmt : Prop := PlainOf callRule 10 SCompoundStmt
theorem rCompoundStmt_proven : RCompoundStmt := by whole_plain
/-- `compound_stmt` with the helper rules it calls. -/
def WCompoundStmt : Prop := RCompoundStmt ∧ HTmp6 ∧ HTmp7 ∧ HTmp8 ∧ HTmp9
theorem wCompoundStmt_proven : WCompoundStmt := ⟨rCompoundStmt_proven, hTmp6_proven, hTmp7_proven, hTmp8_proven, hTmp9_proven⟩

/-- `assignment` (11), `Grammar/python.gram:151-166`:
```
assignment[stmt_ty]:
    | a=NAME ':' b=expression c=['=' d=annotated_rhs { d }] {
        CHECK_VERSION(
            stmt_ty,
            6,
            "Variable annotation syntax is",
            _PyAST_AnnAssign(CHECK(expr_ty, _PyPegen_set_expr_context(p, a, Store)), b, c, 1, EXTRA)
        ) }
    | a=('(' b=single_target ')' { b }
         | single_subscript_attribute_target) ':' b=expression c=['=' d=annotated_rhs { d }] {
        CHECK_VERSION(stmt_ty, 6, "Variable annotations syntax is", _PyAST_AnnAssign(a, b, c, 0, EXTRA)) }
    | a[asdl_expr_seq*]=(z=star_targets '=' { z })+ b=annotated_rhs !'=' tc=[TYPE_COMMENT] {
         _PyAST_Assign(a, b, NEW_TYPE_COMMENT(p, tc), EXTRA) }
    | a=single_target b=augassign ~ c=annotated_rhs {
         _PyAST_AugAssign(a, b->kind, c, EXTRA) }
    | invalid_assignment
```
Rules: 12 `annotated_rhs`, 13 `augassign`, 109 `expression`, 199 `single_target`, 216
`invalid_assignment`, 287 `_tmp_10`, 288 `_tmp_11`, 289 `_loop1_12`. Tokens: 11 `:`, 22 `=`, 57
`TYPE_COMMENT`. -/
abbrev SAssignment : List SAlt := [
  ⟨[.call .name, .call (.tok 11), .call (.rule 109), .opt (.rule 287)], false,
    oVer 6 "Variable annotation syntax is only supported in Python 3.6 and greater" (fun env l s => withStore (v env 0) (fun c => mkAt .AnnAssign [c, v env 2, v env 3, .int 1] l) s)⟩,
  ⟨[.call (.rule 288), .call (.tok 11), .call (.rule 109), .opt (.rule 287)], false,
    oVer 6 "Variable annotations syntax is only supported in Python 3.6 and greater" (fun env l s => (mkAt .AnnAssign [v env 0, v env 2, v env 3, .int 0] l, s))⟩,
  ⟨[.call (.rule 289), .call (.rule 12), .look false (.tok 22), .opt (.tok 57)], false,
    oPureX (fun env l => mkAt .Assign [v env 0, v env 1, typeCommentOf (v env 2)] l)⟩,
  ⟨[.call (.rule 199), .call (.rule 13), .cut, .call (.rule 12)], false,
    oPureX (fun env l => mkAt .AugAssign [v env 0, kindOf (v env 1), v env 3] l)⟩,
  ⟨[.call (.rule 216)], true,
    oVar0⟩]
/-- `assignment` is the rule of these alternatives. -/
def RAssignment : Prop := ExtraOf callRule 11 SAssignment
theorem rAssignment_proven : RAssignment := by whole_extra
/-- `assignment` with the helper rules it calls. -/
def WAssignment : Prop := RAssignment ∧ HTmp10 ∧ HTmp11 ∧ HLoop112 ∧ HTmp159
theorem wAssignment_proven : WAssignment := ⟨rAssignment_proven, hTmp10_proven, hTmp11_proven, hLoop112_proven, hTmp159_proven⟩

/-- `global_stmt` (19), `Grammar/python.gram:203-204`:
```
global_stmt[stmt_ty]: 'global' a[asdl_expr_seq*]=','.NAME+ {
    _PyAST_Global(CHECK(asdl_identifier_seq*, _PyPegen_map_names_to_ids(p, a)), EXTRA) }
```
Rules: 291 `_gather_14`. Tokens: 530 `global`. -/
abbrev SGlobalStmt : List SAlt := [
  ⟨[.call (.tok 530), .call (.rule 291)], false,
    oPureX (fun env l => mkAt .Global [.seq ((seqOf (v env 1)).map (fieldOf · "id"))] l)⟩]
/-- `global_stmt` is the rule of these alternatives. -/
def RGlobalStmt : Prop := ExtraOf callRule 19 SGlobalStmt
theorem rGlobalStmt_proven : RGlobalStmt := by whole_extra
/-- `global_stmt` with the helper rules it calls. -/
def WGlobalStmt : Prop := RGlobalStmt ∧ HLoop013 ∧ HGather14
theorem wGlobalStmt_proven : WGlobalStmt := ⟨rGlobalStmt_proven, hLoop013_proven, hGather14_proven⟩

/-- `nonlocal_stmt` (20), `Grammar/python.gram:206-207`:
```
nonlocal_stmt[stmt_ty]: 'nonlocal' a[asdl_expr_seq*]=','.NAME+ {
    _PyAST_Nonlocal(CHECK(asdl_identifier_seq*, _PyPegen_map_names_to_ids(p, a)), EXTRA) }
```
Rules: 291 `_gather_14`. Tokens: 531 `nonlocal`. -/
abbrev SNonlocalStmt : List SAlt := [
  ⟨[.call (.tok 531), .call (.rule 291)], false,
    oPureX (fun env l => mkAt .Nonlocal [.seq ((seqOf (v env 1)).map (fieldOf · "id"))] l)⟩]
/-- `nonlocal_stmt` is the rule of these alternatives. -/
def RNonlocalStmt : Prop := ExtraOf callRule 20 SNonlocalStmt
theorem rNonlocalStmt_proven : RNonlocalStmt := by whole_extra
/-- `nonlocal_stmt` with the helper rules it calls. -/
def WNonlocalStmt : Prop := RNonlocalStmt ∧ HLoop013 ∧ HGather14
theorem wNonlocalStmt_proven : WNonlocalStmt := ⟨rNonlocalStmt_proven, hLoop013_proven, hGather14_proven⟩

/-- `assert_stmt` (23), `Grammar/python.gram:215-217`:
```
assert_stmt[stmt_ty]:
    | invalid_assert_stmt
    | 'assert' a=expression b=[',' z=expression { z }] { _PyAST_Assert(a, b, EXTRA) }
```
Rules: 109 `expression`, 220 `invalid_assert_stmt`, 293 `_tmp_16`. Tokens: 638 `assert`. -/
abbrev SAssertStmt : List SAlt := [
  ⟨[.call (.rule 220)], true,
    oVar0⟩,
  ⟨[.call (.tok 638), .call (.rule 109), .opt (.rule 293)], false,
    oPureX (fun env l => mkAt .Assert [v env 1, v env 2] l)⟩]
/-- `assert_stmt` is the rule of these alternatives. -/
def RAssertStmt : Prop := ExtraOf callRule 23 SAssertStmt
theorem rAssertStmt_proven : RAssertStmt := by whole_extra
/-- `assert_stmt` with the helper rules it calls. -/
def WAssertStmt : Prop := RAssertStmt ∧ HTmp16
theorem wAssertStmt_proven : WAssertStmt := ⟨rAssertStmt_proven, hTmp16_proven⟩

/-- `import_stmt` (24), `Grammar/python.gram:219-222`:
```
import_stmt[stmt_ty](memo):
    | invalid_import
    | import_name
    | import_from
```
Rules: 25 `import_name`, 26 `import_from`, 237 `invalid_import`. -/
abbrev SImportStmt : List SAlt := [
  ⟨[.call (.rule 237)], true,
    oVar0⟩,
  ⟨[.call (.rule 25)], false,
    oVar0⟩,
  ⟨[.call (.rule 26)], false,
    oVar0⟩]
/-- `import_stmt` is the rule of these alternatives. -/
def RImportStmt : Prop := MemoOf false callRule 24 SImportStmt
theorem rImportStmt_proven : RImportStmt := by whole_memo

/-- `import_from` (26), `Grammar/python.gram:231-236`:
```
import_from[stmt_ty]:
    | invalid_import_from
    | lazy="lazy"? 'from' a=('.' | '...')* b=dotted_name 'import' c=import_from_targets {
        _PyPegen_checked_from_import(p, a, b, c, lazy, EXTRA) }
    | lazy="lazy"? 'from' a=('.' | '...')+ 'import' b=import_from_targets {
        _PyAST_ImportFrom(NULL, b, _PyPegen_seq_count_dots(a), lazy ? 1 : 0, EXTRA) }
```
Rules: 27 `import_from_targets`, 32 `dotted_name`, 240 `invalid_import_from`, 294 `_loop0_17`, 295
`_loop1_18`. Tokens: 650 `from`, 651 `import`. Soft keywords: [108, 97, 122, 121] `lazy`. -/
abbrev SImportFrom : List SAlt := [
  ⟨[.call (.rule 240)], true,
    oVar0⟩,
  ⟨[.opt (.softKw [108, 97, 122, 121]), .call (.tok 650), .call (.rule 294), .call (.rule 32), .call (.tok 651), .call (.rule 27)], false,
    oStateX (fun env l s => checkedFromImport (v env 2) (v env 3) (v env 5) (v env 0) l.lineno l.colOffset l.endLineno l.endColOffset s)⟩,
  ⟨[.opt (.softKw [108, 97, 122, 121]), .call (.tok 650), .call (.rule 295), .call (.tok 651), .call (.rule 27)], false,
    oPureX (fun env l => mkAt .ImportFrom [.null, v env 4, .int (countDots (v env 2)), if truth (v env 0) then .int 1 else .int 0] l)⟩]
/-- `import_from` is the rule of these alternatives. -/
def RImportFrom : Prop := ExtraOf callRule 26 SImportFrom
theorem rImportFrom_proven : RImportFrom := by whole_extra
/-- `import_from` with the helper rules it calls. -/
def WImportFrom : Prop := RImportFrom ∧ HLoop017 ∧ HLoop118 ∧ HTmp160
theorem wImportFrom_proven : WImportFrom := ⟨rImportFrom_proven, hLoop017_proven, hLoop118_proven, hTmp160_proven⟩

/-- `import_from_targets` (27), `Grammar/python.gram:237-241`:
```
import_from_targets[asdl_alias_seq*]:
    | '(' a=import_from_as_names [','] ')' { a }
    | import_from_as_names !','
    | '*' { (asdl_alias_seq*)_PyPegen_singleton_seq(p, CHECK(alias_ty, _PyPegen_alias_for_star(p, EXTRA))) }
    | invalid_import_from_targets
```
Rules: 28 `import_from_as_names`, 241 `invalid_import_from_targets`. Tokens: 7 `(`, 8 `)`, 12 `,`,
16 `*`. -/
abbrev SImportFromTargets : List SAlt := [
  ⟨[.call (.tok 7), .call (.rule 28), .opt (.tok 12), .call (.tok 8)], false,
    oVar 1⟩,
  ⟨[.call (.rule 28), .look false (.tok 12)], false,
    oVar0⟩,
  ⟨[.call (.tok 16)], false,
    oPureX (fun env l => .seq [mkAt .alias_ [.ident [42], .null] l])⟩,
  ⟨[.call (.rule 241)], true,
    oVar0⟩]
/-- `import_from_targets` is the rule of these alternatives. -/
def RImportFromTargets : Prop := ExtraOf callRule 27 SImportFromTargets
theorem rImportFromTargets_proven : RImportFromTargets := by whole_extra

/-- `import_from_as_names` (28), `Grammar/python.gram:242-243`:
```
import_from_as_names[asdl_alias_seq*]:
    | a[asdl_alias_seq*]=','.import_from_as_name+ { a }
```
Rules: 297 `_gather_20`. -/
abbrev SImportFromAsNames : List SAlt := [
  ⟨[.call (.rule 297)], false,
    oVar 0⟩]
/-- `import_from_as_names` is the rule of these alternatives. -/
def RImportFromAsNames : Prop := PlainOf callRule 28 SImportFromAsNames
theorem rImportFromAsNames_proven : RImportFromAsNames := by whole_plain
/-- `import_from_as_names` with the helper rules it calls. -/
def WImportFromAsNames : Prop := RImportFromAsNames ∧ HLoop019 ∧ HGather20
theorem wImportFromAsNames_proven : WImportFromAsNames := ⟨rImportFromAsNames_proven, hLoop019_proven, hGather20_proven⟩

/-- `dotted_as_names` (30), `Grammar/python.gram:249-250`:
```
dotted_as_names[asdl_alias_seq*]:
    | a[asdl_alias_seq*]=','.dotted_as_name+ { a }
```
Rules: 300 `_gather_23`. -/
abbrev SDottedAsNames : List SAlt := [
  ⟨[.call (.rule 300)], false,
    oVar 0⟩]
/-- `dotted_as_names` is the rule of these alternatives. -/
def RDottedAsNames : Prop := PlainOf callRule 30 SDottedAsNames
theorem rDottedAsNames_proven : RDottedAsNames := by whole_plain
/-- `dotted_as_names` with the helper rules it calls. -/
def WDottedAsNames : Prop := RDottedAsNames ∧ HLoop022 ∧ HGather23
theorem wDottedAsNames_proven : WDottedAsNames := ⟨rDottedAsNames_proven, hLoop022_proven, hGather23_proven⟩

/-- `block` (33), `Grammar/python.gram:266-269`:
```
block[asdl_stmt_seq*] (memo):
    | NEWLINE INDENT a=statements DEDENT { a }
    | simple_stmts
    | invalid_block
```
Rules: 4 `statements`, 8 `simple_stmts`, 221 `invalid_block`. Tokens: 4 `NEWLINE`, 5 `INDENT`, 6
`DEDENT`. -/
abbrev SBlock : List SAlt := [
  ⟨[.call (.tok 4), .call (.tok 5), .call (.rule 4), .call (.tok 6)], false,
    oVar 2⟩,
  ⟨[.call (.rule 8)], false,
    oVar0⟩,
  ⟨[.call (.rule 221)], true,
    oVar0⟩]
/-- `block` is the rule of these alternatives. -/
def RBlock : Prop := MemoOf false callRule 33 SBlock
theorem rBlock_proven : RBlock := by whole_memo

/-- `class_def_raw` (36), `Grammar/python.gram:280-286`:
```
class_def_raw[stmt_ty]:
    | invalid_class_def_raw
    | 'class' a=NAME t=[type_params] b=['(' z=[arguments] ')' { z }] ':' c=block {
        _PyAST_ClassDef(a->v.Name.id,
                     (b) ? ((expr_ty) b)->v.Call.args : NULL,
                     (b) ? ((expr_ty) b)->v.Call.keywords : NULL,
                     c, NULL, t, EXTRA) }
```
Rules: 33 `block`, 102 `type_params`, 262 `invalid_class_def_raw`, 302 `_tmp_25`. Tokens: 11 `:`,
719 `class`. -/
abbrev SClassDefRaw : List SAlt := [
  ⟨[.call (.rule 262)], true,
    oVar0⟩,
  ⟨[.call (.tok 719), .call .name, .opt (.rule 102), .opt (.rule 302), .call (.tok 11), .call (.rule 33)], false,
    oPureX (fun env l => mkAt .ClassDef [fieldOf (v env 1) "id", if truth (v env 3) then fieldOf (v env 3) "args" else .null, if truth (v env 3) then fieldOf (v env 3) "keywords" else .null, v env 5, .null, v env 2] l)⟩]
/-- `class_def_raw` is the rule of these alternatives. -/
def RClassDefRaw : Prop := ExtraOf callRule 36 SClassDefRaw
theorem rClassDefRaw_proven : RClassDefRaw := by whole_extra
/-- `class_def_raw` with the helper rules it calls. -/
def WClassDefRaw : Prop := RClassDefRaw ∧ HTmp25
theorem wClassDefRaw_proven : WClassDefRaw := ⟨rClassDefRaw_proven, hTmp25_proven⟩

/-- `function_def_raw` (38), `Grammar/python.gram:295-309`:
```
function_def_raw[stmt_ty]:
    | invalid_def_raw
    | 'def' n=NAME t=[type_params] '(' params=[params] ')' a=['->' z=expression { z }] ':' tc=[func_type_comment] b=block {
        _PyAST_FunctionDef(n->v.Name.id,
                        (params) ? params : CHECK(arguments_ty, _PyPegen_empty_arguments(p)),
                        b, NULL, a, NEW_TYPE_COMMENT(p, tc), t, EXTRA) }
    | 'async' 'def' n=NAME t=[type_params] '(' params=[params] ')' a=['->' z=expression { z }] ':' tc=[func_type_comment] b=block {
        CHECK_VERSION(
            stmt_ty,
            5,
            "Async functions are",
            _PyAST_AsyncFunctionDef(n->v.Name.id,
                            (params) ? params : CHECK(arguments_ty, _PyPegen_empty_arguments(p)),
                            b, NULL, a, NEW_TYPE_COMMENT(p, tc), t, EXTRA)
        ) }
```
Rules: 33 `block`, 39 `params`, 102 `type_params`, 207 `func_type_comment`, 261 `invalid_def_raw`,
303 `_tmp_26`. Tokens: 7 `(`, 8 `)`, 11 `:`, 716 `async`, 717 `def`. -/
abbrev SFunctionDefRaw : List SAlt := [
  ⟨[.call (.rule 261)], true,
    oVar0⟩,
  ⟨[.call (.tok 717), .call .name, .opt (.rule 102), .call (.tok 7), .opt (.rule 39), .call (.tok 8), .opt (.rule 303), .call (.tok 11), .opt (.rule 207), .call (.rule 33)], false,
    oPureX (fun env l => mkAt .FunctionDef [fieldOf (v env 1) "id", if truth (v env 4) then v env 4 else emptyArguments, v env 9, .null, v env 6, typeCommentOf (v env 8), v env 2] l)⟩,
  ⟨[.call (.tok 716), .call (.tok 717), .call .name, .opt (.rule 102), .call (.tok 7), .opt (.rule 39), .call (.tok 8), .opt (.rule 303), .call (.tok 11), .opt (.rule 207), .call (.rule 33)], false,
    oVer 5 "Async functions are only supported in Python 3.5 and greater" (fun env l s => (mkAt .AsyncFunctionDef [fieldOf (v env 2) "id", if truth (v env 5) then v env 5 else emptyArguments, v env 10, .null, v env 7, typeCommentOf (v env 9), v env 3] l, s))⟩]
/-- `function_def_raw` is the rule of these alternatives. -/
def RFunctionDefRaw : Prop := ExtraOf callRule 38 SFunctionDefRaw
theorem rFunctionDefRaw_proven : RFunctionDefRaw := by whole_extra
/-- `function_def_raw` with the helper rules it calls. -/
def WFunctionDefRaw : Prop := RFunctionDefRaw ∧ HTmp26
theorem wFunctionDefRaw_proven : WFunctionDefRaw := ⟨rFunctionDefRaw_proven, hTmp26_proven⟩

/-- `star_etc` (43), `Grammar/python.gram:338-346`:
```
star_etc[StarEtc*]:
    | invalid_star_etc
    | '*' a=param_no_default b=param_maybe_default* c=[kwds] {
        _PyPegen_star_etc(p, a, b, c) }
    | '*' a=param_no_default_star_annotation b=param_maybe_default* c=[kwds] {
        _PyPegen_star_etc(p, a, b, c) }
    | '*' ',' b=param_maybe_default+ c=[kwds] {
        _PyPegen_star_etc(p, NULL, b, c) }
    | a=kwds { _PyPegen_star_etc(p, NULL, NULL, a) }
```
Rules: 44 `kwds`, 45 `param_no_default`, 46 `param_no_default_star_annotation`, 225
`invalid_star_etc`, 308 `_loop0_31`, 309 `_loop1_32`. Tokens: 12 `,`, 16 `*`. -/
abbrev SStarEtc : List SAlt := [
  ⟨[.call (.rule 225)], true,
    oVar0⟩,
  ⟨[.call (.tok 16), .call (.rule 45), .call (.rule 308), .opt (.rule 44)], false,
    oPure (fun env => rec_ .PStarEtc [v env 1, v env 2, v env 3])⟩,
  ⟨[.call (.tok 16), .call (.rule 46), .call (.rule 308), .opt (.rule 44)], false,
    oPure (fun env => rec_ .PStarEtc [v env 1, v env 2, v env 3])⟩,
  ⟨[.call (.tok 16), .call (.tok 12), .call (.rule 309), .opt (.rule 44)], false,
    oPure (fun env => rec_ .PStarEtc [.null, v env 2, v env 3])⟩,
  ⟨[.call (.rule 44)], false,
    oPure (fun env => rec_ .PStarEtc [.null, .null, v env 0])⟩]
/-- `star_etc` is the rule of these alternatives. -/
def RStarEtc : Prop := PlainOf callRule 43 SStarEtc
theorem rStarEtc_proven : RStarEtc := by whole_plain
/-- `star_etc` with the helper rules it calls. -/
def WStarEtc : Prop := RStarEtc ∧ HLoop031 ∧ HLoop132
theorem wStarEtc_proven : WStarEtc := ⟨rStarEtc_proven, hLoop031_proven, hLoop132_proven⟩

/-- `annotation` (51), `Grammar/python.gram:379-379`:
```
annotation[expr_ty]: ':' a=expression { a }
```
Rules: 109 `expression`. Tokens: 11 `:`. -/
abbrev SAnnotation : List SAlt := [
  ⟨[.call (.tok 11), .call (.rule 109)], false,
    oVar 1⟩]
/-- `annotation` is the rule of these alternatives. -/
def RAnnotation : Prop := PlainOf callRule 51 SAnnotation
theorem rAnnotation_proven : RAnnotation := by whole_plain

end PyLean.PyGrammar.Peg
