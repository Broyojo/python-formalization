import PyLean.PyGrammar.Peg.Rules.WholeHelpers

/-! Rules of `Grammar/python.gram` stated whole (`Whole.lean`), part 3: each alternative in order, its
items, what its action builds or raises, and `NULL` with the mark back when each is missing a
part. -/

namespace PyLean.PyGrammar.Peg

open Lexer

/-- `expression` (109), `Grammar/python.gram:716-722`:
```
expression[expr_ty] (memo):
    | invalid_if_expression
    | invalid_expression
    | invalid_legacy_expression
    | if_expression
    | disjunction
    | lambdef
```
Rules: 110 `if_expression`, 120 `disjunction`, 149 `lambdef`, 211 `invalid_legacy_expression`, 213
`invalid_expression`, 214 `invalid_if_expression`. -/
abbrev SExpression : List SAlt := [
  ⟨[.call (.rule 214)], true,
    oVar0⟩,
  ⟨[.call (.rule 213)], true,
    oVar0⟩,
  ⟨[.call (.rule 211)], true,
    oVar0⟩,
  ⟨[.call (.rule 110)], false,
    oVar0⟩,
  ⟨[.call (.rule 120)], false,
    oVar0⟩,
  ⟨[.call (.rule 149)], false,
    oVar0⟩]
/-- `expression` is the rule of these alternatives. -/
def RExpression : Prop := MemoOf false callRule 109 SExpression
theorem rExpression_proven : RExpression := by whole_memo

/-- `if_expression` (110), `Grammar/python.gram:724-725`:
```
if_expression[expr_ty]:
    | a=disjunction 'if' b=disjunction 'else' c=expression { _PyAST_IfExp(b, a, c, EXTRA) }
```
Rules: 109 `expression`, 120 `disjunction`. Tokens: 700 `if`, 704 `else`. -/
abbrev SIfExpression : List SAlt := [
  ⟨[.call (.rule 120), .call (.tok 700), .call (.rule 120), .call (.tok 704), .call (.rule 109)], false,
    oPureX (fun env l => mkAt .IfExp [v env 2, v env 0, v env 4] l)⟩]
/-- `if_expression` is the rule of these alternatives. -/
def RIfExpression : Prop := ExtraOf callRule 110 SIfExpression
theorem rIfExpression_proven : RIfExpression := by whole_extra

/-- `yield_expr` (111), `Grammar/python.gram:727-729`:
```
yield_expr[expr_ty]:
    | 'yield' 'from' a=expression { _PyAST_YieldFrom(a, EXTRA) }
    | 'yield' a=[star_expressions] { _PyAST_Yield(a, EXTRA) }
```
Rules: 109 `expression`, 112 `star_expressions`. Tokens: 588 `yield`, 650 `from`. -/
abbrev SYieldExpr : List SAlt := [
  ⟨[.call (.tok 588), .call (.tok 650), .call (.rule 109)], false,
    oPureX (fun env l => mkAt .YieldFrom [v env 2] l)⟩,
  ⟨[.call (.tok 588), .opt (.rule 112)], false,
    oPureX (fun env l => mkAt .Yield [v env 1] l)⟩]
/-- `yield_expr` is the rule of these alternatives. -/
def RYieldExpr : Prop := ExtraOf callRule 111 SYieldExpr
theorem rYieldExpr_proven : RYieldExpr := by whole_extra

/-- `star_expressions` (112), `Grammar/python.gram:731-735`:
```
star_expressions[expr_ty]:
    | a=star_expression b=(',' c=star_expression { c })+ [','] {
        _PyAST_Tuple(CHECK(asdl_expr_seq*, _PyPegen_seq_insert_in_front(p, a, b)), Load, EXTRA) }
    | a=star_expression ',' { _PyAST_Tuple(CHECK(asdl_expr_seq*, _PyPegen_singleton_seq(p, a)), Load, EXTRA) }
    | star_expression
```
Rules: 113 `star_expression`, 333 `_loop1_56`. Tokens: 12 `,`. -/
abbrev SStarExpressions : List SAlt := [
  ⟨[.call (.rule 113), .call (.rule 333), .opt (.tok 12)], false,
    oPureX (fun env l => mkAt .Tuple [.seq (v env 0 :: seqOf (v env 1)), opNode .Load] l)⟩,
  ⟨[.call (.rule 113), .call (.tok 12)], false,
    oPureX (fun env l => mkAt .Tuple [.seq [v env 0], opNode .Load] l)⟩,
  ⟨[.call (.rule 113)], false,
    oVar0⟩]
/-- `star_expressions` is the rule of these alternatives. -/
def RStarExpressions : Prop := ExtraOf callRule 112 SStarExpressions
theorem rStarExpressions_proven : RStarExpressions := by whole_extra
/-- `star_expressions` with the helper rules it calls. -/
def WStarExpressions : Prop := RStarExpressions ∧ HLoop156 ∧ HTmp162
theorem wStarExpressions_proven : WStarExpressions := ⟨rStarExpressions_proven, hLoop156_proven, hTmp162_proven⟩

/-- `named_expression` (119), `Grammar/python.gram:758-761`:
```
named_expression[expr_ty]:
    | assignment_expression
    | invalid_named_expression
    | expression !':='
```
Rules: 109 `expression`, 118 `assignment_expression`, 215 `invalid_named_expression`. Tokens: 53
`:=`. -/
abbrev SNamedExpression : List SAlt := [
  ⟨[.call (.rule 118)], false,
    oVar0⟩,
  ⟨[.call (.rule 215)], true,
    oVar0⟩,
  ⟨[.call (.rule 109), .look false (.tok 53)], false,
    oVar0⟩]
/-- `named_expression` is the rule of these alternatives. -/
def RNamedExpression : Prop := PlainOf callRule 119 SNamedExpression
theorem rNamedExpression_proven : RNamedExpression := by whole_plain

/-- `inversion` (122), `Grammar/python.gram:777-779`:
```
inversion[expr_ty] (memo):
    | 'not' a=inversion { _PyAST_UnaryOp(Not, a, EXTRA) }
    | comparison
```
Rules: 122 `inversion`, 123 `comparison`. Tokens: 721 `not`. -/
abbrev SInversion : List SAlt := [
  ⟨[.call (.tok 721), .call (.rule 122)], false,
    oPureX (fun env l => mkAt .UnaryOp [opNode .Not, v env 1] l)⟩,
  ⟨[.call (.rule 123)], false,
    oVar0⟩]
/-- `inversion` is the rule of these alternatives. -/
def RInversion : Prop := MemoOf true callRule 122 SInversion
theorem rInversion_proven : RInversion := by whole_memo_extra

/-- `comparison` (123), `Grammar/python.gram:784-791`:
```
comparison[expr_ty]:
    | a=bitwise_or b=compare_op_bitwise_or_pair+ {
        _PyAST_Compare(
            a,
            CHECK(asdl_int_seq*, _PyPegen_get_cmpops(p, b)),
            CHECK(asdl_expr_seq*, _PyPegen_get_exprs(p, b)),
            EXTRA) }
    | bitwise_or
```
Rules: 135 `bitwise_or`, 340 `_loop1_63`. -/
abbrev SComparison : List SAlt := [
  ⟨[.call (.rule 135), .call (.rule 340)], false,
    oPureX (fun env l => mkAt .Compare [v env 0, .seq ((seqOf (v env 1)).map (recField · 0)), .seq ((seqOf (v env 1)).map (recField · 1))] l)⟩,
  ⟨[.call (.rule 135)], false,
    oVar0⟩]
/-- `comparison` is the rule of these alternatives. -/
def RComparison : Prop := ExtraOf callRule 123 SComparison
theorem rComparison_proven : RComparison := by whole_extra
/-- `comparison` with the helper rules it calls. -/
def WComparison : Prop := RComparison ∧ HLoop163
theorem wComparison_proven : WComparison := ⟨rComparison_proven, hLoop163_proven⟩

/-- `bitwise_or` (135), `Grammar/python.gram:821-823`:
```
bitwise_or[expr_ty]:
    | a=bitwise_or '|' b=bitwise_xor { _PyAST_BinOp(a, BitOr, b, EXTRA) }
    | bitwise_xor
```
Rules: 135 `bitwise_or`, 136 `bitwise_xor`. Tokens: 18 `|`. -/
abbrev SBitwiseOr : List SAlt := [
  ⟨[.call (.rule 135), .call (.tok 18), .call (.rule 136)], false,
    oPureX (fun env l => mkAt .BinOp [v env 0, opNode .BitOr, v env 2] l)⟩,
  ⟨[.call (.rule 136)], false,
    oVar0⟩]
/-- `bitwise_or` is the rule of these alternatives. -/
def RBitwiseOr : Prop := LeftOf callRule rawRule growRule 135 SBitwiseOr
theorem rBitwiseOr_proven : RBitwiseOr := by whole_left

/-- `bitwise_xor` (136), `Grammar/python.gram:825-827`:
```
bitwise_xor[expr_ty]:
    | a=bitwise_xor '^' b=bitwise_and { _PyAST_BinOp(a, BitXor, b, EXTRA) }
    | bitwise_and
```
Rules: 136 `bitwise_xor`, 137 `bitwise_and`. Tokens: 32 `^`. -/
abbrev SBitwiseXor : List SAlt := [
  ⟨[.call (.rule 136), .call (.tok 32), .call (.rule 137)], false,
    oPureX (fun env l => mkAt .BinOp [v env 0, opNode .BitXor, v env 2] l)⟩,
  ⟨[.call (.rule 137)], false,
    oVar0⟩]
/-- `bitwise_xor` is the rule of these alternatives. -/
def RBitwiseXor : Prop := LeftOf callRule rawRule growRule 136 SBitwiseXor
theorem rBitwiseXor_proven : RBitwiseXor := by whole_left

/-- `bitwise_and` (137), `Grammar/python.gram:829-831`:
```
bitwise_and[expr_ty]:
    | a=bitwise_and '&' b=shift_expr { _PyAST_BinOp(a, BitAnd, b, EXTRA) }
    | shift_expr
```
Rules: 137 `bitwise_and`, 138 `shift_expr`. Tokens: 19 `&`. -/
abbrev SBitwiseAnd : List SAlt := [
  ⟨[.call (.rule 137), .call (.tok 19), .call (.rule 138)], false,
    oPureX (fun env l => mkAt .BinOp [v env 0, opNode .BitAnd, v env 2] l)⟩,
  ⟨[.call (.rule 138)], false,
    oVar0⟩]
/-- `bitwise_and` is the rule of these alternatives. -/
def RBitwiseAnd : Prop := LeftOf callRule rawRule growRule 137 SBitwiseAnd
theorem rBitwiseAnd_proven : RBitwiseAnd := by whole_left

/-- `shift_expr` (138), `Grammar/python.gram:833-837`:
```
shift_expr[expr_ty]:
    | a=shift_expr '<<' b=sum { _PyAST_BinOp(a, LShift, b, EXTRA) }
    | a=shift_expr '>>' b=sum { _PyAST_BinOp(a, RShift, b, EXTRA) }
    | invalid_arithmetic
    | sum
```
Rules: 138 `shift_expr`, 139 `sum`, 274 `invalid_arithmetic`. Tokens: 33 `<<`, 34 `>>`. -/
abbrev SShiftExpr : List SAlt := [
  ⟨[.call (.rule 138), .call (.tok 33), .call (.rule 139)], false,
    oPureX (fun env l => mkAt .BinOp [v env 0, opNode .LShift, v env 2] l)⟩,
  ⟨[.call (.rule 138), .call (.tok 34), .call (.rule 139)], false,
    oPureX (fun env l => mkAt .BinOp [v env 0, opNode .RShift, v env 2] l)⟩,
  ⟨[.call (.rule 274)], true,
    oVar0⟩,
  ⟨[.call (.rule 139)], false,
    oVar0⟩]
/-- `shift_expr` is the rule of these alternatives. -/
def RShiftExpr : Prop := LeftOf callRule rawRule growRule 138 SShiftExpr
theorem rShiftExpr_proven : RShiftExpr := by whole_left

/-- `sum` (139), `Grammar/python.gram:842-845`:
```
sum[expr_ty]:
    | a=sum '+' b=term { _PyAST_BinOp(a, Add, b, EXTRA) }
    | a=sum '-' b=term { _PyAST_BinOp(a, Sub, b, EXTRA) }
    | term
```
Rules: 139 `sum`, 140 `term`. Tokens: 14 `+`, 15 `-`. -/
abbrev SSum : List SAlt := [
  ⟨[.call (.rule 139), .call (.tok 14), .call (.rule 140)], false,
    oPureX (fun env l => mkAt .BinOp [v env 0, opNode .Add, v env 2] l)⟩,
  ⟨[.call (.rule 139), .call (.tok 15), .call (.rule 140)], false,
    oPureX (fun env l => mkAt .BinOp [v env 0, opNode .Sub, v env 2] l)⟩,
  ⟨[.call (.rule 140)], false,
    oVar0⟩]
/-- `sum` is the rule of these alternatives. -/
def RSum : Prop := LeftOf callRule rawRule growRule 139 SSum
theorem rSum_proven : RSum := by whole_left

/-- `term` (140), `Grammar/python.gram:847-854`:
```
term[expr_ty]:
    | a=term '*' b=factor { _PyAST_BinOp(a, Mult, b, EXTRA) }
    | a=term '/' b=factor { _PyAST_BinOp(a, Div, b, EXTRA) }
    | a=term '//' b=factor { _PyAST_BinOp(a, FloorDiv, b, EXTRA) }
    | a=term '%' b=factor { _PyAST_BinOp(a, Mod, b, EXTRA) }
    | a=term '@' b=factor { CHECK_VERSION(expr_ty, 5, "The '@' operator is", _PyAST_BinOp(a, MatMult, b, EXTRA)) }
    | invalid_factor
    | factor
```
Rules: 140 `term`, 141 `factor`, 275 `invalid_factor`. Tokens: 16 `*`, 17 `/`, 24 `%`, 47 `//`, 49
`@`. -/
abbrev STerm : List SAlt := [
  ⟨[.call (.rule 140), .call (.tok 16), .call (.rule 141)], false,
    oPureX (fun env l => mkAt .BinOp [v env 0, opNode .Mult, v env 2] l)⟩,
  ⟨[.call (.rule 140), .call (.tok 17), .call (.rule 141)], false,
    oPureX (fun env l => mkAt .BinOp [v env 0, opNode .Div, v env 2] l)⟩,
  ⟨[.call (.rule 140), .call (.tok 47), .call (.rule 141)], false,
    oPureX (fun env l => mkAt .BinOp [v env 0, opNode .FloorDiv, v env 2] l)⟩,
  ⟨[.call (.rule 140), .call (.tok 24), .call (.rule 141)], false,
    oPureX (fun env l => mkAt .BinOp [v env 0, opNode .Mod, v env 2] l)⟩,
  ⟨[.call (.rule 140), .call (.tok 49), .call (.rule 141)], false,
    oVer 5 "The '@' operator is only supported in Python 3.5 and greater" (fun env l s => (mkAt .BinOp [v env 0, opNode .MatMult, v env 2] l, s))⟩,
  ⟨[.call (.rule 275)], true,
    oVar0⟩,
  ⟨[.call (.rule 141)], false,
    oVar0⟩]
/-- `term` is the rule of these alternatives. -/
def RTerm : Prop := LeftOf callRule rawRule growRule 140 STerm
theorem rTerm_proven : RTerm := by whole_left

/-- `factor` (141), `Grammar/python.gram:856-860`:
```
factor[expr_ty] (memo):
    | '+' a=factor { _PyAST_UnaryOp(UAdd, a, EXTRA) }
    | '-' a=factor { _PyAST_UnaryOp(USub, a, EXTRA) }
    | '~' a=factor { _PyAST_UnaryOp(Invert, a, EXTRA) }
    | power
```
Rules: 141 `factor`, 142 `power`. Tokens: 14 `+`, 15 `-`, 31 `~`. -/
abbrev SFactor : List SAlt := [
  ⟨[.call (.tok 14), .call (.rule 141)], false,
    oPureX (fun env l => mkAt .UnaryOp [opNode .UAdd, v env 1] l)⟩,
  ⟨[.call (.tok 15), .call (.rule 141)], false,
    oPureX (fun env l => mkAt .UnaryOp [opNode .USub, v env 1] l)⟩,
  ⟨[.call (.tok 31), .call (.rule 141)], false,
    oPureX (fun env l => mkAt .UnaryOp [opNode .Invert, v env 1] l)⟩,
  ⟨[.call (.rule 142)], false,
    oVar0⟩]
/-- `factor` is the rule of these alternatives. -/
def RFactor : Prop := MemoOf true callRule 141 SFactor
theorem rFactor_proven : RFactor := by whole_memo_extra

/-- `power` (142), `Grammar/python.gram:862-864`:
```
power[expr_ty]:
    | a=await_primary '**' b=factor { _PyAST_BinOp(a, Pow, b, EXTRA) }
    | await_primary
```
Rules: 141 `factor`, 143 `await_primary`. Tokens: 35 `**`. -/
abbrev SPower : List SAlt := [
  ⟨[.call (.rule 143), .call (.tok 35), .call (.rule 141)], false,
    oPureX (fun env l => mkAt .BinOp [v env 0, opNode .Pow, v env 2] l)⟩,
  ⟨[.call (.rule 143)], false,
    oVar0⟩]
/-- `power` is the rule of these alternatives. -/
def RPower : Prop := ExtraOf callRule 142 SPower
theorem rPower_proven : RPower := by whole_extra

/-- `await_primary` (143), `Grammar/python.gram:871-873`:
```
await_primary[expr_ty] (memo):
    | 'await' a=primary { CHECK_VERSION(expr_ty, 5, "Await expressions are", _PyAST_Await(a, EXTRA)) }
    | primary
```
Rules: 144 `primary`. Tokens: 598 `await`. -/
abbrev SAwaitPrimary : List SAlt := [
  ⟨[.call (.tok 598), .call (.rule 144)], false,
    oVer 5 "Await expressions are only supported in Python 3.5 and greater" (fun env l s => (mkAt .Await [v env 1] l, s))⟩,
  ⟨[.call (.rule 144)], false,
    oVar0⟩]
/-- `await_primary` is the rule of these alternatives. -/
def RAwaitPrimary : Prop := MemoOf true callRule 143 SAwaitPrimary
theorem rAwaitPrimary_proven : RAwaitPrimary := by whole_memo_extra

/-- `primary` (144), `Grammar/python.gram:875-884`:
```
primary[expr_ty]:
    | a=primary '.' b=NAME { _PyAST_Attribute(a, b->v.Name.id, Load, EXTRA) }
    | a=primary b=genexp { _PyAST_Call(a, CHECK(asdl_expr_seq*, (asdl_expr_seq*)_PyPegen_singleton_seq(p, b)), NULL, EXTRA) }
    | a=primary '(' b=[arguments] ')' {
        _PyAST_Call(a,
                 (b) ? ((expr_ty) b)->v.Call.args : NULL,
                 (b) ? ((expr_ty) b)->v.Call.keywords : NULL,
                 EXTRA) }
    | a=primary '[' b=slices ']' { _PyAST_Subscript(a, b, Load, EXTRA) }
    | atom
```
Rules: 144 `primary`, 145 `slices`, 147 `atom`, 185 `genexp`, 187 `arguments`. Tokens: 7 `(`, 8
`)`, 9 `[`, 10 `]`, 23 `.`. -/
abbrev SPrimary : List SAlt := [
  ⟨[.call (.rule 144), .call (.tok 23), .call .name], false,
    oPureX (fun env l => mkAt .Attribute [v env 0, fieldOf (v env 2) "id", opNode .Load] l)⟩,
  ⟨[.call (.rule 144), .call (.rule 185)], false,
    oPureX (fun env l => mkAt .Call [v env 0, .seq [v env 1], .null] l)⟩,
  ⟨[.call (.rule 144), .call (.tok 7), .opt (.rule 187), .call (.tok 8)], false,
    oPureX (fun env l => mkAt .Call [v env 0, if truth (v env 2) then fieldOf (v env 2) "args" else .null, if truth (v env 2) then fieldOf (v env 2) "keywords" else .null] l)⟩,
  ⟨[.call (.rule 144), .call (.tok 9), .call (.rule 145), .call (.tok 10)], false,
    oPureX (fun env l => mkAt .Subscript [v env 0, v env 2, opNode .Load] l)⟩,
  ⟨[.call (.rule 147)], false,
    oVar0⟩]
/-- `primary` is the rule of these alternatives. -/
def RPrimary : Prop := LeftOf callRule rawRule growRule 144 SPrimary
theorem rPrimary_proven : RPrimary := by whole_left

/-- `slices` (145), `Grammar/python.gram:886-888`:
```
slices[expr_ty]:
    | a=slice !',' { a }
    | a[asdl_expr_seq*]=','.(slice | starred_expression)+ [','] { _PyAST_Tuple(a, Load, EXTRA) }
```
Rules: 146 `slice`, 343 `_gather_66`. Tokens: 12 `,`. -/
abbrev SSlices : List SAlt := [
  ⟨[.call (.rule 146), .look false (.tok 12)], false,
    oVar 0⟩,
  ⟨[.call (.rule 343), .opt (.tok 12)], false,
    oPureX (fun env l => mkAt .Tuple [v env 0, opNode .Load] l)⟩]
/-- `slices` is the rule of these alternatives. -/
def RSlices : Prop := ExtraOf callRule 145 SSlices
theorem rSlices_proven : RSlices := by whole_extra
/-- `slices` with the helper rules it calls. -/
def WSlices : Prop := RSlices ∧ HLoop065 ∧ HGather66 ∧ HTmp165
theorem wSlices_proven : WSlices := ⟨rSlices_proven, hLoop065_proven, hGather66_proven, hTmp165_proven⟩

/-- `slice` (146), `Grammar/python.gram:890-892`:
```
slice[expr_ty]:
    | a=[expression] ':' b=[expression] c=[':' d=[expression] { d }] { _PyAST_Slice(a, b, c, EXTRA) }
    | a=named_expression { a }
```
Rules: 109 `expression`, 119 `named_expression`, 344 `_tmp_67`. Tokens: 11 `:`. -/
abbrev SSlice : List SAlt := [
  ⟨[.opt (.rule 109), .call (.tok 11), .opt (.rule 109), .opt (.rule 344)], false,
    oPureX (fun env l => mkAt .Slice [v env 0, v env 2, v env 3] l)⟩,
  ⟨[.call (.rule 119)], false,
    oVar 0⟩]
/-- `slice` is the rule of these alternatives. -/
def RSlice : Prop := ExtraOf callRule 146 SSlice
theorem rSlice_proven : RSlice := by whole_extra
/-- `slice` with the helper rules it calls. -/
def WSlice : Prop := RSlice ∧ HTmp67
theorem wSlice_proven : WSlice := ⟨rSlice_proven, hTmp67_proven⟩

end PyLean.PyGrammar.Peg
