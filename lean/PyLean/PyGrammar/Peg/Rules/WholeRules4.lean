import PyLean.PyGrammar.Peg.Rules.WholeHelpers

/-! Rules of `Grammar/python.gram` stated whole (`Whole.lean`), part 4: each alternative in order, its
items, what its action builds or raises, and `NULL` with the mark back when each is missing a
part. -/

namespace PyLean.PyGrammar.Peg

open Lexer

/-- `atom` (147), `Grammar/python.gram:894-904`:
```
atom[expr_ty]:
    | NAME
    | 'True' { _PyAST_Constant(Py_True, NULL, EXTRA) }
    | 'False' { _PyAST_Constant(Py_False, NULL, EXTRA) }
    | 'None' { _PyAST_Constant(Py_None, NULL, EXTRA) }
    | &(STRING|FSTRING_START|TSTRING_START) strings
    | NUMBER
    | &'(' (genexp | tuple | group)
    | &'[' (listcomp | list)
    | &'{' (dictcomp | setcomp | dict | set)
    | '...' { _PyAST_Constant(Py_Ellipsis, NULL, EXTRA) }
```
Rules: 173 `strings`, 319 `_tmp_42`, 345 `_tmp_68`, 346 `_tmp_69`, 347 `_tmp_70`. Tokens: 7 `(`, 9
`[`, 25 `{`, 52 `...`, 627 `True`, 628 `None`, 629 `False`. -/
abbrev SAtom : List SAlt := [
  ⟨[.call .name], false,
    oVar0⟩,
  ⟨[.call (.tok 627)], false,
    oPureX (fun env l => mkAt .Constant [.const .true_, .null] l)⟩,
  ⟨[.call (.tok 629)], false,
    oPureX (fun env l => mkAt .Constant [.const .false_, .null] l)⟩,
  ⟨[.call (.tok 628)], false,
    oPureX (fun env l => mkAt .Constant [.const .none, .null] l)⟩,
  ⟨[.look true (.rule 319), .call (.rule 173)], false,
    oVar0⟩,
  ⟨[.call .number], false,
    oVar0⟩,
  ⟨[.look true (.tok 7), .call (.rule 345)], false,
    oVar0⟩,
  ⟨[.look true (.tok 9), .call (.rule 346)], false,
    oVar0⟩,
  ⟨[.look true (.tok 25), .call (.rule 347)], false,
    oVar0⟩,
  ⟨[.call (.tok 52)], false,
    oPureX (fun env l => mkAt .Constant [.const .ellipsis, .null] l)⟩]
/-- `atom` is the rule of these alternatives. -/
def RAtom : Prop := ExtraOf callRule 147 SAtom
theorem rAtom_proven : RAtom := by whole_extra
/-- `atom` with the helper rules it calls. -/
def WAtom : Prop := RAtom ∧ HTmp42 ∧ HTmp68 ∧ HTmp69 ∧ HTmp70
theorem wAtom_proven : WAtom := ⟨rAtom_proven, hTmp42_proven, hTmp68_proven, hTmp69_proven, hTmp70_proven⟩

/-- `lambdef` (149), `Grammar/python.gram:913-915`:
```
lambdef[expr_ty]:
    | 'lambda' a=[lambda_params] ':' b=expression {
        _PyAST_Lambda((a) ? a : CHECK(arguments_ty, _PyPegen_empty_arguments(p)), b, EXTRA) }
```
Rules: 109 `expression`, 150 `lambda_params`. Tokens: 11 `:`, 622 `lambda`. -/
abbrev SLambdef : List SAlt := [
  ⟨[.call (.tok 622), .opt (.rule 150), .call (.tok 11), .call (.rule 109)], false,
    oPureX (fun env l => mkAt .Lambda [if truth (v env 1) then v env 1 else emptyArguments, v env 3] l)⟩]
/-- `lambdef` is the rule of these alternatives. -/
def RLambdef : Prop := ExtraOf callRule 149 SLambdef
theorem rLambdef_proven : RLambdef := by whole_extra

/-- `lambda_star_etc` (154), `Grammar/python.gram:943-949`:
```
lambda_star_etc[StarEtc*]:
    | invalid_lambda_star_etc
    | '*' a=lambda_param_no_default b=lambda_param_maybe_default* c=[lambda_kwds] {
        _PyPegen_star_etc(p, a, b, c) }
    | '*' ',' b=lambda_param_maybe_default+ c=[lambda_kwds] {
        _PyPegen_star_etc(p, NULL, b, c) }
    | a=lambda_kwds { _PyPegen_star_etc(p, NULL, NULL, a) }
```
Rules: 155 `lambda_kwds`, 156 `lambda_param_no_default`, 230 `invalid_lambda_star_etc`, 353
`_loop0_76`, 354 `_loop1_77`. Tokens: 12 `,`, 16 `*`. -/
abbrev SLambdaStarEtc : List SAlt := [
  ⟨[.call (.rule 230)], true,
    oVar0⟩,
  ⟨[.call (.tok 16), .call (.rule 156), .call (.rule 353), .opt (.rule 155)], false,
    oPure (fun env => rec_ .PStarEtc [v env 1, v env 2, v env 3])⟩,
  ⟨[.call (.tok 16), .call (.tok 12), .call (.rule 354), .opt (.rule 155)], false,
    oPure (fun env => rec_ .PStarEtc [.null, v env 2, v env 3])⟩,
  ⟨[.call (.rule 155)], false,
    oPure (fun env => rec_ .PStarEtc [.null, .null, v env 0])⟩]
/-- `lambda_star_etc` is the rule of these alternatives. -/
def RLambdaStarEtc : Prop := PlainOf callRule 154 SLambdaStarEtc
theorem rLambdaStarEtc_proven : RLambdaStarEtc := by whole_plain
/-- `lambda_star_etc` with the helper rules it calls. -/
def WLambdaStarEtc : Prop := RLambdaStarEtc ∧ HLoop076 ∧ HLoop177
theorem wLambdaStarEtc_proven : WLambdaStarEtc := ⟨rLambdaStarEtc_proven, hLoop076_proven, hLoop177_proven⟩

/-- `set` (176), `Grammar/python.gram:1023-1023`:
```
set[expr_ty]: '{' a=star_named_expressions_sequence '}' { _PyAST_Set(a, EXTRA) }
```
Rules: 115 `star_named_expressions_sequence`. Tokens: 25 `{`, 26 `}`. -/
abbrev SSet : List SAlt := [
  ⟨[.call (.tok 25), .call (.rule 115), .call (.tok 26)], false,
    oPureX (fun env l => mkAt .Set [v env 1] l)⟩]
/-- `set` is the rule of these alternatives. -/
def RSet : Prop := ExtraOf callRule 176 SSet
theorem rSet_proven : RSet := by whole_extra

/-- `star_targets` (193), `Grammar/python.gram:1118-1121`:
```
star_targets[expr_ty]:
    | a=star_target !',' { a }
    | a=star_target b=(',' c=star_target { c })* [','] {
        _PyAST_Tuple(CHECK(asdl_expr_seq*, _PyPegen_seq_insert_in_front(p, a, b)), Store, EXTRA) }
```
Rules: 196 `star_target`, 374 `_loop0_97`. Tokens: 12 `,`. -/
abbrev SStarTargets : List SAlt := [
  ⟨[.call (.rule 196), .look false (.tok 12)], false,
    oVar 0⟩,
  ⟨[.call (.rule 196), .call (.rule 374), .opt (.tok 12)], false,
    oPureX (fun env l => mkAt .Tuple [.seq (v env 0 :: seqOf (v env 1)), opNode .Store] l)⟩]
/-- `star_targets` is the rule of these alternatives. -/
def RStarTargets : Prop := ExtraOf callRule 193 SStarTargets
theorem rStarTargets_proven : RStarTargets := by whole_extra
/-- `star_targets` with the helper rules it calls. -/
def WStarTargets : Prop := RStarTargets ∧ HLoop097 ∧ HTmp168
theorem wStarTargets_proven : WStarTargets := ⟨rStarTargets_proven, hLoop097_proven, hTmp168_proven⟩

/-- `star_target` (196), `Grammar/python.gram:1129-1132`:
```
star_target[expr_ty] (memo):
    | '*' a=(!'*' star_target) {
        _PyAST_Starred(CHECK(expr_ty, _PyPegen_set_expr_context(p, a, Store)), Store, EXTRA) }
    | target_with_star_atom
```
Rules: 197 `target_with_star_atom`, 378 `_tmp_101`. Tokens: 16 `*`. -/
abbrev SStarTarget : List SAlt := [
  ⟨[.call (.tok 16), .call (.rule 378)], false,
    oStateX (fun env l s => withStore (v env 1) (fun c => mkAt .Starred [c, opNode .Store] l) s)⟩,
  ⟨[.call (.rule 197)], false,
    oVar0⟩]
/-- `star_target` is the rule of these alternatives. -/
def RStarTarget : Prop := MemoOf true callRule 196 SStarTarget
theorem rStarTarget_proven : RStarTarget := by whole_memo_extra
/-- `star_target` with the helper rules it calls. -/
def WStarTarget : Prop := RStarTarget ∧ HTmp101
theorem wStarTarget_proven : WStarTarget := ⟨rStarTarget_proven, hTmp101_proven⟩

/-- `target_with_star_atom` (197), `Grammar/python.gram:1134-1137`:
```
target_with_star_atom[expr_ty] (memo):
    | a=t_primary '.' b=NAME !t_lookahead { _PyAST_Attribute(a, b->v.Name.id, Store, EXTRA) }
    | a=t_primary '[' b=slices ']' !t_lookahead { _PyAST_Subscript(a, b, Store, EXTRA) }
    | star_atom
```
Rules: 145 `slices`, 198 `star_atom`, 201 `t_primary`, 202 `t_lookahead`. Tokens: 9 `[`, 10 `]`,
23 `.`. -/
abbrev STargetWithStarAtom : List SAlt := [
  ⟨[.call (.rule 201), .call (.tok 23), .call .name, .look false (.rule 202)], false,
    oPureX (fun env l => mkAt .Attribute [v env 0, fieldOf (v env 2) "id", opNode .Store] l)⟩,
  ⟨[.call (.rule 201), .call (.tok 9), .call (.rule 145), .call (.tok 10), .look false (.rule 202)], false,
    oPureX (fun env l => mkAt .Subscript [v env 0, v env 2, opNode .Store] l)⟩,
  ⟨[.call (.rule 198)], false,
    oVar0⟩]
/-- `target_with_star_atom` is the rule of these alternatives. -/
def RTargetWithStarAtom : Prop := MemoOf true callRule 197 STargetWithStarAtom
theorem rTargetWithStarAtom_proven : RTargetWithStarAtom := by whole_memo_extra

/-- `single_target` (199), `Grammar/python.gram:1145-1148`:
```
single_target[expr_ty]:
    | single_subscript_attribute_target
    | a=NAME { _PyPegen_set_expr_context(p, a, Store) }
    | '(' a=single_target ')' { a }
```
Rules: 199 `single_target`, 200 `single_subscript_attribute_target`. Tokens: 7 `(`, 8 `)`. -/
abbrev SSingleTarget : List SAlt := [
  ⟨[.call (.rule 200)], false,
    oVar0⟩,
  ⟨[.call .name], false,
    oPure (fun env => setExprContext (opNode .Store) 100000 (v env 0))⟩,
  ⟨[.call (.tok 7), .call (.rule 199), .call (.tok 8)], false,
    oVar 1⟩]
/-- `single_target` is the rule of these alternatives. -/
def RSingleTarget : Prop := PlainOf callRule 199 SSingleTarget
theorem rSingleTarget_proven : RSingleTarget := by whole_plain

/-- `t_primary` (201), `Grammar/python.gram:1154-1164`:
```
t_primary[expr_ty]:
    | a=t_primary '.' b=NAME &t_lookahead { _PyAST_Attribute(a, b->v.Name.id, Load, EXTRA) }
    | a=t_primary '[' b=slices ']' &t_lookahead { _PyAST_Subscript(a, b, Load, EXTRA) }
    | a=t_primary b=genexp &t_lookahead {
        _PyAST_Call(a, CHECK(asdl_expr_seq*, (asdl_expr_seq*)_PyPegen_singleton_seq(p, b)), NULL, EXTRA) }
    | a=t_primary '(' b=[arguments] ')' &t_lookahead {
        _PyAST_Call(a,
                 (b) ? ((expr_ty) b)->v.Call.args : NULL,
                 (b) ? ((expr_ty) b)->v.Call.keywords : NULL,
                 EXTRA) }
    | a=atom &t_lookahead { a }
```
Rules: 145 `slices`, 147 `atom`, 185 `genexp`, 187 `arguments`, 201 `t_primary`, 202
`t_lookahead`. Tokens: 7 `(`, 8 `)`, 9 `[`, 10 `]`, 23 `.`. -/
abbrev STPrimary : List SAlt := [
  ⟨[.call (.rule 201), .call (.tok 23), .call .name, .look true (.rule 202)], false,
    oPureX (fun env l => mkAt .Attribute [v env 0, fieldOf (v env 2) "id", opNode .Load] l)⟩,
  ⟨[.call (.rule 201), .call (.tok 9), .call (.rule 145), .call (.tok 10), .look true (.rule 202)], false,
    oPureX (fun env l => mkAt .Subscript [v env 0, v env 2, opNode .Load] l)⟩,
  ⟨[.call (.rule 201), .call (.rule 185), .look true (.rule 202)], false,
    oPureX (fun env l => mkAt .Call [v env 0, .seq [v env 1], .null] l)⟩,
  ⟨[.call (.rule 201), .call (.tok 7), .opt (.rule 187), .call (.tok 8), .look true (.rule 202)], false,
    oPureX (fun env l => mkAt .Call [v env 0, if truth (v env 2) then fieldOf (v env 2) "args" else .null, if truth (v env 2) then fieldOf (v env 2) "keywords" else .null] l)⟩,
  ⟨[.call (.rule 147), .look true (.rule 202)], false,
    oVar 0⟩]
/-- `t_primary` is the rule of these alternatives. -/
def RTPrimary : Prop := LeftOf callRule rawRule growRule 201 STPrimary
theorem rTPrimary_proven : RTPrimary := by whole_left

/-- `del_targets` (203), `Grammar/python.gram:1171-1171`:
```
del_targets[asdl_expr_seq*]: a[asdl_expr_seq*]=','.del_target+ [','] { a }
```
Rules: 380 `_gather_103`. Tokens: 12 `,`. -/
abbrev SDelTargets : List SAlt := [
  ⟨[.call (.rule 380), .opt (.tok 12)], false,
    oVar 0⟩]
/-- `del_targets` is the rule of these alternatives. -/
def RDelTargets : Prop := PlainOf callRule 203 SDelTargets
theorem rDelTargets_proven : RDelTargets := by whole_plain
/-- `del_targets` with the helper rules it calls. -/
def WDelTargets : Prop := RDelTargets ∧ HLoop0102 ∧ HGather103
theorem wDelTargets_proven : WDelTargets := ⟨rDelTargets_proven, hLoop0102_proven, hGather103_proven⟩

/-- `del_target` (204), `Grammar/python.gram:1173-1176`:
```
del_target[expr_ty] (memo):
    | a=t_primary '.' b=NAME !t_lookahead { _PyAST_Attribute(a, b->v.Name.id, Del, EXTRA) }
    | a=t_primary '[' b=slices ']' !t_lookahead { _PyAST_Subscript(a, b, Del, EXTRA) }
    | del_t_atom
```
Rules: 145 `slices`, 201 `t_primary`, 202 `t_lookahead`, 205 `del_t_atom`. Tokens: 9 `[`, 10 `]`,
23 `.`. -/
abbrev SDelTarget : List SAlt := [
  ⟨[.call (.rule 201), .call (.tok 23), .call .name, .look false (.rule 202)], false,
    oPureX (fun env l => mkAt .Attribute [v env 0, fieldOf (v env 2) "id", opNode .Del] l)⟩,
  ⟨[.call (.rule 201), .call (.tok 9), .call (.rule 145), .call (.tok 10), .look false (.rule 202)], false,
    oPureX (fun env l => mkAt .Subscript [v env 0, v env 2, opNode .Del] l)⟩,
  ⟨[.call (.rule 205)], false,
    oVar0⟩]
/-- `del_target` is the rule of these alternatives. -/
def RDelTarget : Prop := MemoOf true callRule 204 SDelTarget
theorem rDelTarget_proven : RDelTarget := by whole_memo_extra

/-- `invalid_assignment` (216), `Grammar/python.gram:1297-1316`:
```
invalid_assignment:
    | a=invalid_ann_assign_target ':' expression {
        RAISE_SYNTAX_ERROR_KNOWN_LOCATION(
            a,
            "only single target (not %s) can be annotated",
            _PyPegen_get_expr_name(a)
        )}
    | a=star_named_expression ',' star_named_expressions* ':' expression {
        RAISE_SYNTAX_ERROR_KNOWN_LOCATION(a, "only single target (not tuple) can be annotated") }
    | a=expression ':' expression {
        RAISE_SYNTAX_ERROR_KNOWN_LOCATION(a, "illegal target for annotation") }
    | (star_targets '=')* a=star_expressions '=' {
        RAISE_SYNTAX_ERROR_INVALID_TARGET(STAR_TARGETS, a) }
    | (star_targets '=')* a=yield_expr '=' { RAISE_SYNTAX_ERROR_KNOWN_LOCATION(a, "assignment to yield expression not possible") }
    | a=star_expressions augassign annotated_rhs {
        RAISE_SYNTAX_ERROR_KNOWN_LOCATION(
            a,
            "'%s' is an illegal expression for augmented assignment",
            _PyPegen_get_expr_name(a)
        )}
```
Rules: 12 `annotated_rhs`, 13 `augassign`, 109 `expression`, 111 `yield_expr`, 112
`star_expressions`, 116 `star_named_expression`, 217 `invalid_ann_assign_target`, 398
`_loop0_121`, 399 `_loop0_122`. Tokens: 11 `:`, 12 `,`, 22 `=`. -/
abbrev SInvalidAssignment : List SAlt := [
  ⟨[.call (.rule 217), .call (.tok 11), .call (.rule 109)], false,
    oKLName 0 "only single target (not " ") can be annotated"⟩,
  ⟨[.call (.rule 116), .call (.tok 12), .call (.rule 398), .call (.tok 11), .call (.rule 109)], false,
    oKL 0 "only single target (not tuple) can be annotated"⟩,
  ⟨[.call (.rule 109), .call (.tok 11), .call (.rule 109)], false,
    oKL 0 "illegal target for annotation"⟩,
  ⟨[.call (.rule 399), .call (.rule 112), .call (.tok 22)], false,
    oTarget 0 1⟩,
  ⟨[.call (.rule 399), .call (.rule 111), .call (.tok 22)], false,
    oKL 1 "assignment to yield expression not possible"⟩,
  ⟨[.call (.rule 112), .call (.rule 13), .call (.rule 12)], false,
    oKLName 0 "'" "' is an illegal expression for augmented assignment"⟩]
/-- `invalid_assignment` is the rule of these alternatives. -/
def RInvalidAssignment : Prop := PlainOf callRule 216 SInvalidAssignment
theorem rInvalidAssignment_proven : RInvalidAssignment := by whole_plain
/-- `invalid_assignment` with the helper rules it calls. -/
def WInvalidAssignment : Prop := RInvalidAssignment ∧ HLoop0121 ∧ HLoop0122 ∧ HTmp159
theorem wInvalidAssignment_proven : WInvalidAssignment := ⟨rInvalidAssignment_proven, hLoop0121_proven, hLoop0122_proven, hTmp159_proven⟩

/-- `invalid_ann_assign_target` (217), `Grammar/python.gram:1317-1320`:
```
invalid_ann_assign_target[expr_ty]:
    | list
    | tuple
    | '(' a=invalid_ann_assign_target ')' { a }
```
Rules: 174 `list`, 175 `tuple`, 217 `invalid_ann_assign_target`. Tokens: 7 `(`, 8 `)`. -/
abbrev SInvalidAnnAssignTarget : List SAlt := [
  ⟨[.call (.rule 174)], false,
    oVar0⟩,
  ⟨[.call (.rule 175)], false,
    oVar0⟩,
  ⟨[.call (.tok 7), .call (.rule 217), .call (.tok 8)], false,
    oVar 1⟩]
/-- `invalid_ann_assign_target` is the rule of these alternatives. -/
def RInvalidAnnAssignTarget : Prop := PlainOf callRule 217 SInvalidAnnAssignTarget
theorem rInvalidAnnAssignTarget_proven : RInvalidAnnAssignTarget := by whole_plain

/-- `invalid_raise_stmt` (218), `Grammar/python.gram:1321-1325`:
```
invalid_raise_stmt:
    | a='raise' b='from' {
        RAISE_SYNTAX_ERROR_KNOWN_RANGE(a, b, "did you forget an expression between 'raise' and 'from'?") }
    | 'raise' expression a='from' {
        RAISE_SYNTAX_ERROR_KNOWN_LOCATION(a, "did you forget an expression after 'from'?") }
```
Rules: 109 `expression`. Tokens: 632 `raise`, 650 `from`. -/
abbrev SInvalidRaiseStmt : List SAlt := [
  ⟨[.call (.tok 632), .call (.tok 650)], false,
    oKR 0 1 "did you forget an expression between 'raise' and 'from'?"⟩,
  ⟨[.call (.tok 632), .call (.rule 109), .call (.tok 650)], false,
    oKL 2 "did you forget an expression after 'from'?"⟩]
/-- `invalid_raise_stmt` is the rule of these alternatives. -/
def RInvalidRaiseStmt : Prop := PlainOf callRule 218 SInvalidRaiseStmt
theorem rInvalidRaiseStmt_proven : RInvalidRaiseStmt := by whole_plain

/-- `invalid_assert_stmt` (220), `Grammar/python.gram:1329-1347`:
```
invalid_assert_stmt:
    | 'assert' a=expression '=' b=expression {
        RAISE_SYNTAX_ERROR_KNOWN_RANGE(
            a, b,
            "cannot assign to %s here. Maybe you meant '==' instead of '='?",
            _PyPegen_get_expr_name(a)) }
    | 'assert' expression ',' a=expression '=' b=expression {
        RAISE_SYNTAX_ERROR_KNOWN_RANGE(
            a, b,
            "cannot assign to %s here. Maybe you meant '==' instead of '='?",
            _PyPegen_get_expr_name(a)) }
    | 'assert' a=expression ':=' b=expression {
        RAISE_SYNTAX_ERROR_KNOWN_RANGE(
            a, b,
            "cannot use named expression without parentheses here") }
    | 'assert' expression ',' a=expression ':=' b=expression {
        RAISE_SYNTAX_ERROR_KNOWN_RANGE(
            a, b,
            "cannot use named expression without parentheses here") }
```
Rules: 109 `expression`. Tokens: 12 `,`, 22 `=`, 53 `:=`, 638 `assert`. -/
abbrev SInvalidAssertStmt : List SAlt := [
  ⟨[.call (.tok 638), .call (.rule 109), .call (.tok 22), .call (.rule 109)], false,
    oKRName 1 3 1 "cannot assign to " " here. Maybe you meant '==' instead of '='?"⟩,
  ⟨[.call (.tok 638), .call (.rule 109), .call (.tok 12), .call (.rule 109), .call (.tok 22), .call (.rule 109)], false,
    oKRName 3 5 3 "cannot assign to " " here. Maybe you meant '==' instead of '='?"⟩,
  ⟨[.call (.tok 638), .call (.rule 109), .call (.tok 53), .call (.rule 109)], false,
    oKR 1 3 "cannot use named expression without parentheses here"⟩,
  ⟨[.call (.tok 638), .call (.rule 109), .call (.tok 12), .call (.rule 109), .call (.tok 53), .call (.rule 109)], false,
    oKR 3 5 "cannot use named expression without parentheses here"⟩]
/-- `invalid_assert_stmt` is the rule of these alternatives. -/
def RInvalidAssertStmt : Prop := PlainOf callRule 220 SInvalidAssertStmt
theorem rInvalidAssertStmt_proven : RInvalidAssertStmt := by whole_plain

/-- `invalid_import` (237), `Grammar/python.gram:1433-1437`:
```
invalid_import:
    | a='import' ','.dotted_name+ 'from' dotted_name {
        RAISE_SYNTAX_ERROR_STARTING_FROM(a, "Did you mean to use 'from ... import ...' instead?") }
    | 'import' token=NEWLINE {
        RAISE_SYNTAX_ERROR_STARTING_FROM(token, "Expected one or more names after 'import'") }
```
Rules: 32 `dotted_name`, 415 `_gather_138`. Tokens: 4 `NEWLINE`, 650 `from`, 651 `import`. -/
abbrev SInvalidImport : List SAlt := [
  ⟨[.call (.tok 651), .call (.rule 415), .call (.tok 650), .call (.rule 32)], false,
    oFrom 0 "Did you mean to use 'from ... import ...' instead?"⟩,
  ⟨[.call (.tok 651), .call (.tok 4)], false,
    oFrom 1 "Expected one or more names after 'import'"⟩]
/-- `invalid_import` is the rule of these alternatives. -/
def RInvalidImport : Prop := PlainOf callRule 237 SInvalidImport
theorem rInvalidImport_proven : RInvalidImport := by whole_plain
/-- `invalid_import` with the helper rules it calls. -/
def WInvalidImport : Prop := RInvalidImport ∧ HLoop0137 ∧ HGather138
theorem wInvalidImport_proven : WInvalidImport := ⟨rInvalidImport_proven, hLoop0137_proven, hGather138_proven⟩

end PyLean.PyGrammar.Peg
