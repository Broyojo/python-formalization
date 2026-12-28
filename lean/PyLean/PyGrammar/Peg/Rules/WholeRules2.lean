import PyLean.PyGrammar.Peg.Rules.WholeHelpers

/-! Rules of `Grammar/python.gram` stated whole (`Whole.lean`), part 2: each alternative in order, its
items, what its action builds or raises, and `NULL` with the mark back when each is missing a
part. -/

namespace PyLean.PyGrammar.Peg

open Lexer

/-- `star_annotation` (52), `Grammar/python.gram:380-380`:
```
star_annotation[expr_ty]: ':' a=star_expression { a }
```
Rules: 113 `star_expression`. Tokens: 11 `:`. -/
abbrev SStarAnnotation : List SAlt := [
  ⟨[.call (.tok 11), .call (.rule 113)], false,
    oVar 1⟩]
/-- `star_annotation` is the rule of these alternatives. -/
def RStarAnnotation : Prop := PlainOf callRule 52 SStarAnnotation
theorem rStarAnnotation_proven : RStarAnnotation := by whole_plain

/-- `if_stmt` (54), `Grammar/python.gram:386-390`:
```
if_stmt[stmt_ty]:
    | invalid_if_stmt
    | 'if' a=named_expression ':' b=block c=elif_stmt {
        _PyAST_If(a, b, CHECK(asdl_stmt_seq*, _PyPegen_singleton_seq(p, c)), EXTRA) }
    | 'if' a=named_expression ':' b=block c=[else_block] { _PyAST_If(a, b, c, EXTRA) }
```
Rules: 33 `block`, 55 `elif_stmt`, 56 `else_block`, 119 `named_expression`, 256 `invalid_if_stmt`.
Tokens: 11 `:`, 700 `if`. -/
abbrev SIfStmt : List SAlt := [
  ⟨[.call (.rule 256)], true,
    oVar0⟩,
  ⟨[.call (.tok 700), .call (.rule 119), .call (.tok 11), .call (.rule 33), .call (.rule 55)], false,
    oPureX (fun env l => mkAt .If [v env 1, v env 3, .seq [v env 4]] l)⟩,
  ⟨[.call (.tok 700), .call (.rule 119), .call (.tok 11), .call (.rule 33), .opt (.rule 56)], false,
    oPureX (fun env l => mkAt .If [v env 1, v env 3, v env 4] l)⟩]
/-- `if_stmt` is the rule of these alternatives. -/
def RIfStmt : Prop := ExtraOf callRule 54 SIfStmt
theorem rIfStmt_proven : RIfStmt := by whole_extra

/-- `elif_stmt` (55), `Grammar/python.gram:391-395`:
```
elif_stmt[stmt_ty]:
    | invalid_elif_stmt
    | 'elif' a=named_expression ':' b=block c=elif_stmt {
        _PyAST_If(a, b, CHECK(asdl_stmt_seq*, _PyPegen_singleton_seq(p, c)), EXTRA) }
    | 'elif' a=named_expression ':' b=block c=[else_block] { _PyAST_If(a, b, c, EXTRA) }
```
Rules: 33 `block`, 55 `elif_stmt`, 56 `else_block`, 119 `named_expression`, 257
`invalid_elif_stmt`. Tokens: 11 `:`, 705 `elif`. -/
abbrev SElifStmt : List SAlt := [
  ⟨[.call (.rule 257)], true,
    oVar0⟩,
  ⟨[.call (.tok 705), .call (.rule 119), .call (.tok 11), .call (.rule 33), .call (.rule 55)], false,
    oPureX (fun env l => mkAt .If [v env 1, v env 3, .seq [v env 4]] l)⟩,
  ⟨[.call (.tok 705), .call (.rule 119), .call (.tok 11), .call (.rule 33), .opt (.rule 56)], false,
    oPureX (fun env l => mkAt .If [v env 1, v env 3, v env 4] l)⟩]
/-- `elif_stmt` is the rule of these alternatives. -/
def RElifStmt : Prop := ExtraOf callRule 55 SElifStmt
theorem rElifStmt_proven : RElifStmt := by whole_extra

/-- `else_block` (56), `Grammar/python.gram:396-398`:
```
else_block[asdl_stmt_seq*]:
    | invalid_else_stmt
    | 'else' &&':' b=block { b }
```
Rules: 33 `block`, 258 `invalid_else_stmt`. Tokens: 11 `:`, 704 `else`. -/
abbrev SElseBlock : List SAlt := [
  ⟨[.call (.rule 258)], true,
    oVar0⟩,
  ⟨[.call (.tok 704), .call (.forcedTok 11 ":"), .call (.rule 33)], false,
    oVar 2⟩]
/-- `else_block` is the rule of these alternatives. -/
def RElseBlock : Prop := PlainOf callRule 56 SElseBlock
theorem rElseBlock_proven : RElseBlock := by whole_plain

/-- `while_stmt` (57), `Grammar/python.gram:403-405`:
```
while_stmt[stmt_ty]:
    | invalid_while_stmt
    | 'while' a=named_expression ':' b=block c=[else_block] { _PyAST_While(a, b, c, EXTRA) }
```
Rules: 33 `block`, 56 `else_block`, 119 `named_expression`, 259 `invalid_while_stmt`. Tokens: 11
`:`, 707 `while`. -/
abbrev SWhileStmt : List SAlt := [
  ⟨[.call (.rule 259)], true,
    oVar0⟩,
  ⟨[.call (.tok 707), .call (.rule 119), .call (.tok 11), .call (.rule 33), .opt (.rule 56)], false,
    oPureX (fun env l => mkAt .While [v env 1, v env 3, v env 4] l)⟩]
/-- `while_stmt` is the rule of these alternatives. -/
def RWhileStmt : Prop := ExtraOf callRule 57 SWhileStmt
theorem rWhileStmt_proven : RWhileStmt := by whole_extra

/-- `for_stmt` (58), `Grammar/python.gram:410-416`:
```
for_stmt[stmt_ty]:
    | invalid_for_stmt
    | 'for' t=star_targets 'in' ~ ex=star_expressions ':' tc=[TYPE_COMMENT] b=block el=[else_block] {
        _PyAST_For(t, ex, b, el, NEW_TYPE_COMMENT(p, tc), EXTRA) }
    | 'async' 'for' t=star_targets 'in' ~ ex=star_expressions ':' tc=[TYPE_COMMENT] b=block el=[else_block] {
        CHECK_VERSION(stmt_ty, 5, "Async for loops are", _PyAST_AsyncFor(t, ex, b, el, NEW_TYPE_COMMENT(p, tc), EXTRA)) }
    | invalid_for_target
```
Rules: 33 `block`, 56 `else_block`, 112 `star_expressions`, 193 `star_targets`, 235
`invalid_for_target`, 260 `invalid_for_stmt`. Tokens: 11 `:`, 57 `TYPE_COMMENT`, 712 `for`, 713
`in`, 716 `async`. -/
abbrev SForStmt : List SAlt := [
  ⟨[.call (.rule 260)], true,
    oVar0⟩,
  ⟨[.call (.tok 712), .call (.rule 193), .call (.tok 713), .cut, .call (.rule 112), .call (.tok 11), .opt (.tok 57), .call (.rule 33), .opt (.rule 56)], false,
    oPureX (fun env l => mkAt .For [v env 1, v env 4, v env 7, v env 8, typeCommentOf (v env 6)] l)⟩,
  ⟨[.call (.tok 716), .call (.tok 712), .call (.rule 193), .call (.tok 713), .cut, .call (.rule 112), .call (.tok 11), .opt (.tok 57), .call (.rule 33), .opt (.rule 56)], false,
    oVer 5 "Async for loops are only supported in Python 3.5 and greater" (fun env l s => (mkAt .AsyncFor [v env 2, v env 5, v env 8, v env 9, typeCommentOf (v env 7)] l, s))⟩,
  ⟨[.call (.rule 235)], true,
    oVar0⟩]
/-- `for_stmt` is the rule of these alternatives. -/
def RForStmt : Prop := ExtraOf callRule 58 SForStmt
theorem rForStmt_proven : RForStmt := by whole_extra

/-- `with_stmt` (59), `Grammar/python.gram:421-431`:
```
with_stmt[stmt_ty]:
    | invalid_with_stmt_indent
    | 'with' '(' a[asdl_withitem_seq*]=','.with_item+ ','? ')' ':' tc=[TYPE_COMMENT] b=block {
       _PyAST_With(a, b, NEW_TYPE_COMMENT(p, tc), EXTRA) }
    | 'with' a[asdl_withitem_seq*]=','.with_item+ ':' tc=[TYPE_COMMENT] b=block {
        _PyAST_With(a, b, NEW_TYPE_COMMENT(p, tc), EXTRA) }
    | 'async' 'with' '(' a[asdl_withitem_seq*]=','.with_item+ ','? ')' ':' b=block {
       CHECK_VERSION(stmt_ty, 5, "Async with statements are", _PyAST_AsyncWith(a, b, NULL, EXTRA)) }
    | 'async' 'with' a[asdl_withitem_seq*]=','.with_item+ ':' tc=[TYPE_COMMENT] b=block {
       CHECK_VERSION(stmt_ty, 5, "Async with statements are", _PyAST_AsyncWith(a, b, NEW_TYPE_COMMENT(p, tc), EXTRA)) }
    | invalid_with_stmt
```
Rules: 33 `block`, 242 `invalid_with_stmt`, 243 `invalid_with_stmt_indent`, 311 `_gather_34`.
Tokens: 7 `(`, 8 `)`, 11 `:`, 12 `,`, 57 `TYPE_COMMENT`, 665 `with`, 716 `async`. -/
abbrev SWithStmt : List SAlt := [
  ⟨[.call (.rule 243)], true,
    oVar0⟩,
  ⟨[.call (.tok 665), .call (.tok 7), .call (.rule 311), .opt (.tok 12), .call (.tok 8), .call (.tok 11), .opt (.tok 57), .call (.rule 33)], false,
    oPureX (fun env l => mkAt .With [v env 2, v env 7, typeCommentOf (v env 6)] l)⟩,
  ⟨[.call (.tok 665), .call (.rule 311), .call (.tok 11), .opt (.tok 57), .call (.rule 33)], false,
    oPureX (fun env l => mkAt .With [v env 1, v env 4, typeCommentOf (v env 3)] l)⟩,
  ⟨[.call (.tok 716), .call (.tok 665), .call (.tok 7), .call (.rule 311), .opt (.tok 12), .call (.tok 8), .call (.tok 11), .call (.rule 33)], false,
    oVer 5 "Async with statements are only supported in Python 3.5 and greater" (fun env l s => (mkAt .AsyncWith [v env 3, v env 7, .null] l, s))⟩,
  ⟨[.call (.tok 716), .call (.tok 665), .call (.rule 311), .call (.tok 11), .opt (.tok 57), .call (.rule 33)], false,
    oVer 5 "Async with statements are only supported in Python 3.5 and greater" (fun env l s => (mkAt .AsyncWith [v env 2, v env 5, typeCommentOf (v env 4)] l, s))⟩,
  ⟨[.call (.rule 242)], true,
    oVar0⟩]
/-- `with_stmt` is the rule of these alternatives. -/
def RWithStmt : Prop := ExtraOf callRule 59 SWithStmt
theorem rWithStmt_proven : RWithStmt := by whole_extra
/-- `with_stmt` with the helper rules it calls. -/
def WWithStmt : Prop := RWithStmt ∧ HLoop033 ∧ HGather34
theorem wWithStmt_proven : WWithStmt := ⟨rWithStmt_proven, hLoop033_proven, hGather34_proven⟩

/-- `with_item` (60), `Grammar/python.gram:433-436`:
```
with_item[withitem_ty]:
    | e=expression 'as' t=star_target &(',' | ')' | ':') { _PyAST_withitem(e, t, p->arena) }
    | invalid_with_item
    | e=expression { _PyAST_withitem(e, NULL, p->arena) }
```
Rules: 109 `expression`, 196 `star_target`, 233 `invalid_with_item`, 312 `_tmp_35`. Tokens: 698
`as`. -/
abbrev SWithItem : List SAlt := [
  ⟨[.call (.rule 109), .call (.tok 698), .call (.rule 196), .look true (.rule 312)], false,
    oPure (fun env => mkAst .withitem_ [v env 0, v env 2])⟩,
  ⟨[.call (.rule 233)], true,
    oVar0⟩,
  ⟨[.call (.rule 109)], false,
    oPure (fun env => mkAst .withitem_ [v env 0, .null])⟩]
/-- `with_item` is the rule of these alternatives. -/
def RWithItem : Prop := PlainOf callRule 60 SWithItem
theorem rWithItem_proven : RWithItem := by whole_plain
/-- `with_item` with the helper rules it calls. -/
def WWithItem : Prop := RWithItem ∧ HTmp35
theorem wWithItem_proven : WWithItem := ⟨rWithItem_proven, hTmp35_proven⟩

/-- `try_stmt` (61), `Grammar/python.gram:441-447`:
```
try_stmt[stmt_ty]:
    | invalid_try_stmt
    | 'try' &&':' b=block f=finally_block { _PyAST_Try(b, NULL, NULL, f, EXTRA) }
    | 'try' &&':' b=block ex[asdl_excepthandler_seq*]=except_block+ el=[else_block] f=[finally_block] { _PyAST_Try(b, ex, el, f, EXTRA) }
    | 'try' &&':' b=block ex[asdl_excepthandler_seq*]=except_star_block+ el=[else_block] f=[finally_block] {
        CHECK_VERSION(stmt_ty, 11, "Exception groups are",
                      _PyAST_TryStar(b, ex, el, f, EXTRA)) }
```
Rules: 33 `block`, 56 `else_block`, 64 `finally_block`, 244 `invalid_try_stmt`, 313 `_loop1_36`,
314 `_loop1_37`. Tokens: 11 `:`, 674 `try`. -/
abbrev STryStmt : List SAlt := [
  ⟨[.call (.rule 244)], true,
    oVar0⟩,
  ⟨[.call (.tok 674), .call (.forcedTok 11 ":"), .call (.rule 33), .call (.rule 64)], false,
    oPureX (fun env l => mkAt .Try [v env 2, .null, .null, v env 3] l)⟩,
  ⟨[.call (.tok 674), .call (.forcedTok 11 ":"), .call (.rule 33), .call (.rule 313), .opt (.rule 56), .opt (.rule 64)], false,
    oPureX (fun env l => mkAt .Try [v env 2, v env 3, v env 4, v env 5] l)⟩,
  ⟨[.call (.tok 674), .call (.forcedTok 11 ":"), .call (.rule 33), .call (.rule 314), .opt (.rule 56), .opt (.rule 64)], false,
    oVer 11 "Exception groups are only supported in Python 3.11 and greater" (fun env l s => (mkAt .TryStar [v env 2, v env 3, v env 4, v env 5] l, s))⟩]
/-- `try_stmt` is the rule of these alternatives. -/
def RTryStmt : Prop := ExtraOf callRule 61 STryStmt
theorem rTryStmt_proven : RTryStmt := by whole_extra
/-- `try_stmt` with the helper rules it calls. -/
def WTryStmt : Prop := RTryStmt ∧ HLoop136 ∧ HLoop137
theorem wTryStmt_proven : WTryStmt := ⟨rTryStmt_proven, hLoop136_proven, hLoop137_proven⟩

/-- `except_block` (62), `Grammar/python.gram:453-466`:
```
except_block[excepthandler_ty]:
    | invalid_except_stmt_indent
    | 'except' e=expression ':' b=block {
        _PyAST_ExceptHandler(e, NULL, b, EXTRA) }
    | 'except' e=expression 'as' t=NAME ':' b=block {
        _PyAST_ExceptHandler(e, ((expr_ty) t)->v.Name.id, b, EXTRA) }
    | 'except' e=expressions ':' b=block {
        CHECK_VERSION(
            excepthandler_ty,
            14,
            "except expressions without parentheses are",
            _PyAST_ExceptHandler(e, NULL, b, EXTRA)) }
    | 'except' ':' b=block { _PyAST_ExceptHandler(NULL, NULL, b, EXTRA) }
    | invalid_except_stmt
```
Rules: 33 `block`, 108 `expressions`, 109 `expression`, 245 `invalid_except_stmt`, 248
`invalid_except_stmt_indent`. Tokens: 11 `:`, 695 `except`, 698 `as`. -/
abbrev SExceptBlock : List SAlt := [
  ⟨[.call (.rule 248)], true,
    oVar0⟩,
  ⟨[.call (.tok 695), .call (.rule 109), .call (.tok 11), .call (.rule 33)], false,
    oPureX (fun env l => mkAt .ExceptHandler [v env 1, .null, v env 3] l)⟩,
  ⟨[.call (.tok 695), .call (.rule 109), .call (.tok 698), .call .name, .call (.tok 11), .call (.rule 33)], false,
    oPureX (fun env l => mkAt .ExceptHandler [v env 1, fieldOf (v env 3) "id", v env 5] l)⟩,
  ⟨[.call (.tok 695), .call (.rule 108), .call (.tok 11), .call (.rule 33)], false,
    oVer 14 "except expressions without parentheses are only supported in Python 3.14 and greater" (fun env l s => (mkAt .ExceptHandler [v env 1, .null, v env 3] l, s))⟩,
  ⟨[.call (.tok 695), .call (.tok 11), .call (.rule 33)], false,
    oPureX (fun env l => mkAt .ExceptHandler [.null, .null, v env 2] l)⟩,
  ⟨[.call (.rule 245)], true,
    oVar0⟩]
/-- `except_block` is the rule of these alternatives. -/
def RExceptBlock : Prop := ExtraOf callRule 62 SExceptBlock
theorem rExceptBlock_proven : RExceptBlock := by whole_extra

/-- `except_star_block` (63), `Grammar/python.gram:467-479`:
```
except_star_block[excepthandler_ty]:
    | invalid_except_star_stmt_indent
    | 'except' '*' e=expression ':' b=block {
        _PyAST_ExceptHandler(e, NULL, b, EXTRA) }
    | 'except' '*' e=expression 'as' t=NAME ':' b=block {
        _PyAST_ExceptHandler(e, ((expr_ty) t)->v.Name.id, b, EXTRA) }
    | 'except' '*' e=expressions ':' b=block {
        CHECK_VERSION(
            excepthandler_ty,
            14,
            "except expressions without parentheses are",
            _PyAST_ExceptHandler(e,  NULL, b, EXTRA)) }
    | invalid_except_star_stmt
```
Rules: 33 `block`, 108 `expressions`, 109 `expression`, 246 `invalid_except_star_stmt`, 249
`invalid_except_star_stmt_indent`. Tokens: 11 `:`, 16 `*`, 695 `except`, 698 `as`. -/
abbrev SExceptStarBlock : List SAlt := [
  ⟨[.call (.rule 249)], true,
    oVar0⟩,
  ⟨[.call (.tok 695), .call (.tok 16), .call (.rule 109), .call (.tok 11), .call (.rule 33)], false,
    oPureX (fun env l => mkAt .ExceptHandler [v env 2, .null, v env 4] l)⟩,
  ⟨[.call (.tok 695), .call (.tok 16), .call (.rule 109), .call (.tok 698), .call .name, .call (.tok 11), .call (.rule 33)], false,
    oPureX (fun env l => mkAt .ExceptHandler [v env 2, fieldOf (v env 4) "id", v env 6] l)⟩,
  ⟨[.call (.tok 695), .call (.tok 16), .call (.rule 108), .call (.tok 11), .call (.rule 33)], false,
    oVer 14 "except expressions without parentheses are only supported in Python 3.14 and greater" (fun env l s => (mkAt .ExceptHandler [v env 2, .null, v env 4] l, s))⟩,
  ⟨[.call (.rule 246)], true,
    oVar0⟩]
/-- `except_star_block` is the rule of these alternatives. -/
def RExceptStarBlock : Prop := ExtraOf callRule 63 SExceptStarBlock
theorem rExceptStarBlock_proven : RExceptStarBlock := by whole_extra

/-- `finally_block` (64), `Grammar/python.gram:480-482`:
```
finally_block[asdl_stmt_seq*]:
    | invalid_finally_stmt
    | 'finally' &&':' a=block { a }
```
Rules: 33 `block`, 247 `invalid_finally_stmt`. Tokens: 11 `:`, 691 `finally`. -/
abbrev SFinallyBlock : List SAlt := [
  ⟨[.call (.rule 247)], true,
    oVar0⟩,
  ⟨[.call (.tok 691), .call (.forcedTok 11 ":"), .call (.rule 33)], false,
    oVar 2⟩]
/-- `finally_block` is the rule of these alternatives. -/
def RFinallyBlock : Prop := PlainOf callRule 64 SFinallyBlock
theorem rFinallyBlock_proven : RFinallyBlock := by whole_plain

/-- `match_stmt` (65), `Grammar/python.gram:487-490`:
```
match_stmt[stmt_ty]:
    | "match" subject=subject_expr ':' NEWLINE INDENT cases[asdl_match_case_seq*]=case_block+ DEDENT {
        CHECK_VERSION(stmt_ty, 10, "Pattern matching is", _PyAST_Match(subject, cases, EXTRA)) }
    | invalid_match_stmt
```
Rules: 66 `subject_expr`, 250 `invalid_match_stmt`, 315 `_loop1_38`. Tokens: 4 `NEWLINE`, 5
`INDENT`, 6 `DEDENT`, 11 `:`. Soft keywords: [109, 97, 116, 99, 104] `match`. -/
abbrev SMatchStmt : List SAlt := [
  ⟨[.call (.softKw [109, 97, 116, 99, 104]), .call (.rule 66), .call (.tok 11), .call (.tok 4), .call (.tok 5), .call (.rule 315), .call (.tok 6)], false,
    oVer 10 "Pattern matching is only supported in Python 3.10 and greater" (fun env l s => (mkAt .Match [v env 1, v env 5] l, s))⟩,
  ⟨[.call (.rule 250)], true,
    oVar0⟩]
/-- `match_stmt` is the rule of these alternatives. -/
def RMatchStmt : Prop := ExtraOf callRule 65 SMatchStmt
theorem rMatchStmt_proven : RMatchStmt := by whole_extra
/-- `match_stmt` with the helper rules it calls. -/
def WMatchStmt : Prop := RMatchStmt ∧ HLoop138
theorem wMatchStmt_proven : WMatchStmt := ⟨rMatchStmt_proven, hLoop138_proven⟩

/-- `subject_expr` (66), `Grammar/python.gram:492-495`:
```
subject_expr[expr_ty]:
    | value=star_named_expression ',' values=star_named_expressions? {
        _PyAST_Tuple(CHECK(asdl_expr_seq*, _PyPegen_seq_insert_in_front(p, value, values)), Load, EXTRA) }
    | named_expression
```
Rules: 114 `star_named_expressions`, 116 `star_named_expression`, 119 `named_expression`. Tokens:
12 `,`. -/
abbrev SSubjectExpr : List SAlt := [
  ⟨[.call (.rule 116), .call (.tok 12), .opt (.rule 114)], false,
    oPureX (fun env l => mkAt .Tuple [.seq (v env 0 :: seqOf (v env 2)), opNode .Load] l)⟩,
  ⟨[.call (.rule 119)], false,
    oVar0⟩]
/-- `subject_expr` is the rule of these alternatives. -/
def RSubjectExpr : Prop := ExtraOf callRule 66 SSubjectExpr
theorem rSubjectExpr_proven : RSubjectExpr := by whole_extra

/-- `case_block` (67), `Grammar/python.gram:497-500`:
```
case_block[match_case_ty]:
    | invalid_case_block
    | "case" pattern=patterns guard=guard? ':' body=block {
        _PyAST_match_case(pattern, guard, body, p->arena) }
```
Rules: 33 `block`, 68 `guard`, 69 `patterns`, 251 `invalid_case_block`. Tokens: 11 `:`. Soft
keywords: [99, 97, 115, 101] `case`. -/
abbrev SCaseBlock : List SAlt := [
  ⟨[.call (.rule 251)], true,
    oVar0⟩,
  ⟨[.call (.softKw [99, 97, 115, 101]), .call (.rule 69), .opt (.rule 68), .call (.tok 11), .call (.rule 33)], false,
    oPure (fun env => mkAst .match_case_ [v env 1, v env 2, v env 4])⟩]
/-- `case_block` is the rule of these alternatives. -/
def RCaseBlock : Prop := PlainOf callRule 67 SCaseBlock
theorem rCaseBlock_proven : RCaseBlock := by whole_plain

/-- `patterns` (69), `Grammar/python.gram:504-507`:
```
patterns[pattern_ty]:
    | patterns[asdl_pattern_seq*]=open_sequence_pattern {
        _PyAST_MatchSequence(patterns, EXTRA) }
    | pattern
```
Rules: 70 `pattern`, 89 `open_sequence_pattern`. -/
abbrev SPatterns : List SAlt := [
  ⟨[.call (.rule 89)], false,
    oPureX (fun env l => mkAt .MatchSequence [v env 0] l)⟩,
  ⟨[.call (.rule 70)], false,
    oVar0⟩]
/-- `patterns` is the rule of these alternatives. -/
def RPatterns : Prop := ExtraOf callRule 69 SPatterns
theorem rPatterns_proven : RPatterns := by whole_extra

/-- `or_pattern` (72), `Grammar/python.gram:518-520`:
```
or_pattern[pattern_ty]:
    | patterns[asdl_pattern_seq*]='|'.closed_pattern+ {
        asdl_seq_LEN(patterns) == 1 ? asdl_seq_GET(patterns, 0) : _PyAST_MatchOr(patterns, EXTRA) }
```
Rules: 317 `_gather_40`. -/
abbrev SOrPattern : List SAlt := [
  ⟨[.call (.rule 317)], false,
    oPureX (fun env l => if (seqOf (v env 0)).length = 1 then (seqOf (v env 0)).getD 0 .null else mkAt .MatchOr [v env 0] l)⟩]
/-- `or_pattern` is the rule of these alternatives. -/
def ROrPattern : Prop := ExtraOf callRule 72 SOrPattern
theorem rOrPattern_proven : ROrPattern := by whole_extra
/-- `or_pattern` with the helper rules it calls. -/
def WOrPattern : Prop := ROrPattern ∧ HLoop039 ∧ HGather40
theorem wOrPattern_proven : WOrPattern := ⟨rOrPattern_proven, hLoop039_proven, hGather40_proven⟩

/-- `group_pattern` (87), `Grammar/python.gram:593-594`:
```
group_pattern[pattern_ty]:
    | '(' pattern=pattern ')' { pattern }
```
Rules: 70 `pattern`. Tokens: 7 `(`, 8 `)`. -/
abbrev SGroupPattern : List SAlt := [
  ⟨[.call (.tok 7), .call (.rule 70), .call (.tok 8)], false,
    oVar 1⟩]
/-- `group_pattern` is the rule of these alternatives. -/
def RGroupPattern : Prop := PlainOf callRule 87 SGroupPattern
theorem rGroupPattern_proven : RGroupPattern := by whole_plain

/-- `sequence_pattern` (88), `Grammar/python.gram:596-598`:
```
sequence_pattern[pattern_ty]:
    | '[' patterns=maybe_sequence_pattern? ']' { _PyAST_MatchSequence(patterns, EXTRA) }
    | '(' patterns=open_sequence_pattern? ')' { _PyAST_MatchSequence(patterns, EXTRA) }
```
Rules: 89 `open_sequence_pattern`, 90 `maybe_sequence_pattern`. Tokens: 7 `(`, 8 `)`, 9 `[`, 10
`]`. -/
abbrev SSequencePattern : List SAlt := [
  ⟨[.call (.tok 9), .opt (.rule 90), .call (.tok 10)], false,
    oPureX (fun env l => mkAt .MatchSequence [v env 1] l)⟩,
  ⟨[.call (.tok 7), .opt (.rule 89), .call (.tok 8)], false,
    oPureX (fun env l => mkAt .MatchSequence [v env 1] l)⟩]
/-- `sequence_pattern` is the rule of these alternatives. -/
def RSequencePattern : Prop := ExtraOf callRule 88 SSequencePattern
theorem rSequencePattern_proven : RSequencePattern := by whole_extra

end PyLean.PyGrammar.Peg
