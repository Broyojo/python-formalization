import PyLean.PyGrammar.Peg.Rules.Whole

/-! The helper rules (`_loop`, `_gather`, `_tmp`) of the rules in `WholeRules1.lean` to
`WholeRules4.lean`, whole: the loops round by round, the gathers with their separator, the groups
by their alternatives. -/

namespace PyLean.PyGrammar.Peg

open Lexer

/-- `_loop0_1`. Tokens: 4 `NEWLINE`. -/
def HLoop01 : Prop := LoopOf false callRule 278 [.call (.tok 4)] (fun env => v env 0)
theorem hLoop01_proven : HLoop01 := by whole_loop

/-- `_tmp_5`. Tokens: 650 `from`, 651 `import`. Soft keywords: [108, 97, 122, 121] `lazy`. -/
def HTmp5 : Prop := PlainOf callRule 282 [
  ⟨[.call (.tok 651)], false,
    oVar0⟩,
  ⟨[.call (.tok 650)], false,
    oVar0⟩,
  ⟨[.call (.softKw [108, 97, 122, 121])], false,
    oVar0⟩]
theorem hTmp5_proven : HTmp5 := by whole_plain

/-- `_tmp_6`. Tokens: 49 `@`, 716 `async`, 717 `def`. -/
def HTmp6 : Prop := PlainOf callRule 283 [
  ⟨[.call (.tok 717)], false,
    oVar0⟩,
  ⟨[.call (.tok 49)], false,
    oVar0⟩,
  ⟨[.call (.tok 716)], false,
    oVar0⟩]
theorem hTmp6_proven : HTmp6 := by whole_plain

/-- `_tmp_7`. Tokens: 49 `@`, 719 `class`. -/
def HTmp7 : Prop := PlainOf callRule 284 [
  ⟨[.call (.tok 719)], false,
    oVar0⟩,
  ⟨[.call (.tok 49)], false,
    oVar0⟩]
theorem hTmp7_proven : HTmp7 := by whole_plain

/-- `_tmp_8`. Tokens: 665 `with`, 716 `async`. -/
def HTmp8 : Prop := PlainOf callRule 285 [
  ⟨[.call (.tok 665)], false,
    oVar0⟩,
  ⟨[.call (.tok 716)], false,
    oVar0⟩]
theorem hTmp8_proven : HTmp8 := by whole_plain

/-- `_tmp_9`. Tokens: 712 `for`, 716 `async`. -/
def HTmp9 : Prop := PlainOf callRule 286 [
  ⟨[.call (.tok 712)], false,
    oVar0⟩,
  ⟨[.call (.tok 716)], false,
    oVar0⟩]
theorem hTmp9_proven : HTmp9 := by whole_plain

/-- `_tmp_10`. Rules: 12 `annotated_rhs`. Tokens: 22 `=`. -/
def HTmp10 : Prop := PlainOf callRule 287 [
  ⟨[.call (.tok 22), .call (.rule 12)], false,
    oVar 1⟩]
theorem hTmp10_proven : HTmp10 := by whole_plain

/-- `_tmp_11`. Rules: 199 `single_target`, 200 `single_subscript_attribute_target`. Tokens: 7 `(`, 8
`)`. -/
def HTmp11 : Prop := PlainOf callRule 288 [
  ⟨[.call (.tok 7), .call (.rule 199), .call (.tok 8)], false,
    oVar 1⟩,
  ⟨[.call (.rule 200)], false,
    oVar0⟩]
theorem hTmp11_proven : HTmp11 := by whole_plain

/-- `_loop1_12`. Rules: 436 `_tmp_159`. -/
def HLoop112 : Prop := LoopOf true callRule 289 [.call (.rule 436)] (fun env => v env 0)
theorem hLoop112_proven : HLoop112 := by whole_loop

/-- `_loop0_13`. Tokens: 12 `,`. -/
def HLoop013 : Prop := LoopOf false callRule 290 [.call (.tok 12), .call .name] (fun env => v env 1)
theorem hLoop013_proven : HLoop013 := by whole_loop

/-- `_gather_14`. Rules: 290 `_loop0_13`. -/
def HGather14 : Prop := GatherOf callRule 291 .name 290
theorem hGather14_proven : HGather14 := gatherOf rfl

/-- `_tmp_16`. Rules: 109 `expression`. Tokens: 12 `,`. -/
def HTmp16 : Prop := PlainOf callRule 293 [
  ⟨[.call (.tok 12), .call (.rule 109)], false,
    oVar 1⟩]
theorem hTmp16_proven : HTmp16 := by whole_plain

/-- `_loop0_17`. Rules: 437 `_tmp_160`. -/
def HLoop017 : Prop := LoopOf false callRule 294 [.call (.rule 437)] (fun env => v env 0)
theorem hLoop017_proven : HLoop017 := by whole_loop

/-- `_loop1_18`. Rules: 437 `_tmp_160`. -/
def HLoop118 : Prop := LoopOf true callRule 295 [.call (.rule 437)] (fun env => v env 0)
theorem hLoop118_proven : HLoop118 := by whole_loop

/-- `_loop0_19`. Rules: 29 `import_from_as_name`. Tokens: 12 `,`. -/
def HLoop019 : Prop := LoopOf false callRule 296 [.call (.tok 12), .call (.rule 29)] (fun env => v env 1)
theorem hLoop019_proven : HLoop019 := by whole_loop

/-- `_gather_20`. Rules: 29 `import_from_as_name`, 296 `_loop0_19`. -/
def HGather20 : Prop := GatherOf callRule 297 (.rule 29) 296
theorem hGather20_proven : HGather20 := gatherOf rfl

/-- `_loop0_22`. Rules: 31 `dotted_as_name`. Tokens: 12 `,`. -/
def HLoop022 : Prop := LoopOf false callRule 299 [.call (.tok 12), .call (.rule 31)] (fun env => v env 1)
theorem hLoop022_proven : HLoop022 := by whole_loop

/-- `_gather_23`. Rules: 31 `dotted_as_name`, 299 `_loop0_22`. -/
def HGather23 : Prop := GatherOf callRule 300 (.rule 31) 299
theorem hGather23_proven : HGather23 := gatherOf rfl

/-- `_tmp_25`. Rules: 187 `arguments`. Tokens: 7 `(`, 8 `)`. -/
def HTmp25 : Prop := PlainOf callRule 302 [
  ⟨[.call (.tok 7), .opt (.rule 187), .call (.tok 8)], false,
    oVar 1⟩]
theorem hTmp25_proven : HTmp25 := by whole_plain

/-- `_tmp_26`. Rules: 109 `expression`. Tokens: 51 `->`. -/
def HTmp26 : Prop := PlainOf callRule 303 [
  ⟨[.call (.tok 51), .call (.rule 109)], false,
    oVar 1⟩]
theorem hTmp26_proven : HTmp26 := by whole_plain

/-- `_loop0_31`. Rules: 48 `param_maybe_default`. -/
def HLoop031 : Prop := LoopOf false callRule 308 [.call (.rule 48)] (fun env => v env 0)
theorem hLoop031_proven : HLoop031 := by whole_loop

/-- `_loop1_32`. Rules: 48 `param_maybe_default`. -/
def HLoop132 : Prop := LoopOf true callRule 309 [.call (.rule 48)] (fun env => v env 0)
theorem hLoop132_proven : HLoop132 := by whole_loop

/-- `_loop0_33`. Rules: 60 `with_item`. Tokens: 12 `,`. -/
def HLoop033 : Prop := LoopOf false callRule 310 [.call (.tok 12), .call (.rule 60)] (fun env => v env 1)
theorem hLoop033_proven : HLoop033 := by whole_loop

/-- `_gather_34`. Rules: 60 `with_item`, 310 `_loop0_33`. -/
def HGather34 : Prop := GatherOf callRule 311 (.rule 60) 310
theorem hGather34_proven : HGather34 := gatherOf rfl

/-- `_tmp_35`. Tokens: 8 `)`, 11 `:`, 12 `,`. -/
def HTmp35 : Prop := PlainOf callRule 312 [
  ⟨[.call (.tok 12)], false,
    oVar0⟩,
  ⟨[.call (.tok 8)], false,
    oVar0⟩,
  ⟨[.call (.tok 11)], false,
    oVar0⟩]
theorem hTmp35_proven : HTmp35 := by whole_plain

/-- `_loop1_36`. Rules: 62 `except_block`. -/
def HLoop136 : Prop := LoopOf true callRule 313 [.call (.rule 62)] (fun env => v env 0)
theorem hLoop136_proven : HLoop136 := by whole_loop

/-- `_loop1_37`. Rules: 63 `except_star_block`. -/
def HLoop137 : Prop := LoopOf true callRule 314 [.call (.rule 63)] (fun env => v env 0)
theorem hLoop137_proven : HLoop137 := by whole_loop

/-- `_loop1_38`. Rules: 67 `case_block`. -/
def HLoop138 : Prop := LoopOf true callRule 315 [.call (.rule 67)] (fun env => v env 0)
theorem hLoop138_proven : HLoop138 := by whole_loop

/-- `_loop0_39`. Rules: 73 `closed_pattern`. Tokens: 18 `|`. -/
def HLoop039 : Prop := LoopOf false callRule 316 [.call (.tok 18), .call (.rule 73)] (fun env => v env 1)
theorem hLoop039_proven : HLoop039 := by whole_loop

/-- `_gather_40`. Rules: 73 `closed_pattern`, 316 `_loop0_39`. -/
def HGather40 : Prop := GatherOf callRule 317 (.rule 73) 316
theorem hGather40_proven : HGather40 := gatherOf rfl

/-- `_tmp_42`. Tokens: 59 `FSTRING_START`, 62 `TSTRING_START`. -/
def HTmp42 : Prop := PlainOf callRule 319 [
  ⟨[.call .string], false,
    oVar0⟩,
  ⟨[.call (.tok 59)], false,
    oVar0⟩,
  ⟨[.call (.tok 62)], false,
    oVar0⟩]
theorem hTmp42_proven : HTmp42 := by whole_plain

/-- `_loop1_56`. Rules: 439 `_tmp_162`. -/
def HLoop156 : Prop := LoopOf true callRule 333 [.call (.rule 439)] (fun env => v env 0)
theorem hLoop156_proven : HLoop156 := by whole_loop

/-- `_loop1_63`. Rules: 124 `compare_op_bitwise_or_pair`. -/
def HLoop163 : Prop := LoopOf true callRule 340 [.call (.rule 124)] (fun env => v env 0)
theorem hLoop163_proven : HLoop163 := by whole_loop

/-- `_loop0_65`. Rules: 442 `_tmp_165`. Tokens: 12 `,`. -/
def HLoop065 : Prop := LoopOf false callRule 342 [.call (.tok 12), .call (.rule 442)] (fun env => v env 1)
theorem hLoop065_proven : HLoop065 := by whole_loop

/-- `_gather_66`. Rules: 342 `_loop0_65`, 442 `_tmp_165`. -/
def HGather66 : Prop := GatherOf callRule 343 (.rule 442) 342
theorem hGather66_proven : HGather66 := gatherOf rfl

/-- `_tmp_67`. Rules: 109 `expression`. Tokens: 11 `:`. -/
def HTmp67 : Prop := PlainOf callRule 344 [
  ⟨[.call (.tok 11), .opt (.rule 109)], false,
    oVar 1⟩]
theorem hTmp67_proven : HTmp67 := by whole_plain

/-- `_tmp_68`. Rules: 148 `group`, 175 `tuple`, 185 `genexp`. -/
def HTmp68 : Prop := PlainOf callRule 345 [
  ⟨[.call (.rule 185)], false,
    oVar0⟩,
  ⟨[.call (.rule 175)], false,
    oVar0⟩,
  ⟨[.call (.rule 148)], false,
    oVar0⟩]
theorem hTmp68_proven : HTmp68 := by whole_plain

/-- `_tmp_69`. Rules: 174 `list`, 183 `listcomp`. -/
def HTmp69 : Prop := PlainOf callRule 346 [
  ⟨[.call (.rule 183)], false,
    oVar0⟩,
  ⟨[.call (.rule 174)], false,
    oVar0⟩]
theorem hTmp69_proven : HTmp69 := by whole_plain

/-- `_tmp_70`. Rules: 176 `set`, 177 `dict`, 184 `setcomp`, 186 `dictcomp`. -/
def HTmp70 : Prop := PlainOf callRule 347 [
  ⟨[.call (.rule 186)], false,
    oVar0⟩,
  ⟨[.call (.rule 184)], false,
    oVar0⟩,
  ⟨[.call (.rule 177)], false,
    oVar0⟩,
  ⟨[.call (.rule 176)], false,
    oVar0⟩]
theorem hTmp70_proven : HTmp70 := by whole_plain

/-- `_loop0_76`. Rules: 158 `lambda_param_maybe_default`. -/
def HLoop076 : Prop := LoopOf false callRule 353 [.call (.rule 158)] (fun env => v env 0)
theorem hLoop076_proven : HLoop076 := by whole_loop

/-- `_loop1_77`. Rules: 158 `lambda_param_maybe_default`. -/
def HLoop177 : Prop := LoopOf true callRule 354 [.call (.rule 158)] (fun env => v env 0)
theorem hLoop177_proven : HLoop177 := by whole_loop

/-- `_loop0_97`. Rules: 445 `_tmp_168`. -/
def HLoop097 : Prop := LoopOf false callRule 374 [.call (.rule 445)] (fun env => v env 0)
theorem hLoop097_proven : HLoop097 := by whole_loop

/-- `_tmp_101`. Rules: 196 `star_target`. Tokens: 16 `*`. -/
def HTmp101 : Prop := PlainOf callRule 378 [
  ⟨[.look false (.tok 16), .call (.rule 196)], false,
    oVar0⟩]
theorem hTmp101_proven : HTmp101 := by whole_plain

/-- `_loop0_102`. Rules: 204 `del_target`. Tokens: 12 `,`. -/
def HLoop0102 : Prop := LoopOf false callRule 379 [.call (.tok 12), .call (.rule 204)] (fun env => v env 1)
theorem hLoop0102_proven : HLoop0102 := by whole_loop

/-- `_gather_103`. Rules: 204 `del_target`, 379 `_loop0_102`. -/
def HGather103 : Prop := GatherOf callRule 380 (.rule 204) 379
theorem hGather103_proven : HGather103 := gatherOf rfl

/-- `_loop0_121`. Rules: 114 `star_named_expressions`. -/
def HLoop0121 : Prop := LoopOf false callRule 398 [.call (.rule 114)] (fun env => v env 0)
theorem hLoop0121_proven : HLoop0121 := by whole_loop

/-- `_loop0_122`. Rules: 436 `_tmp_159`. -/
def HLoop0122 : Prop := LoopOf false callRule 399 [.call (.rule 436)] (fun env => v env 0)
theorem hLoop0122_proven : HLoop0122 := by whole_loop

/-- `_loop0_137`. Rules: 32 `dotted_name`. Tokens: 12 `,`. -/
def HLoop0137 : Prop := LoopOf false callRule 414 [.call (.tok 12), .call (.rule 32)] (fun env => v env 1)
theorem hLoop0137_proven : HLoop0137 := by whole_loop

/-- `_gather_138`. Rules: 32 `dotted_name`, 414 `_loop0_137`. -/
def HGather138 : Prop := GatherOf callRule 415 (.rule 32) 414
theorem hGather138_proven : HGather138 := gatherOf rfl

/-- `_tmp_159`. Rules: 193 `star_targets`. Tokens: 22 `=`. -/
def HTmp159 : Prop := PlainOf callRule 436 [
  ⟨[.call (.rule 193), .call (.tok 22)], false,
    oVar 0⟩]
theorem hTmp159_proven : HTmp159 := by whole_plain

/-- `_tmp_160`. Tokens: 23 `.`, 52 `...`. -/
def HTmp160 : Prop := PlainOf callRule 437 [
  ⟨[.call (.tok 23)], false,
    oVar0⟩,
  ⟨[.call (.tok 52)], false,
    oVar0⟩]
theorem hTmp160_proven : HTmp160 := by whole_plain

/-- `_tmp_162`. Rules: 113 `star_expression`. Tokens: 12 `,`. -/
def HTmp162 : Prop := PlainOf callRule 439 [
  ⟨[.call (.tok 12), .call (.rule 113)], false,
    oVar 1⟩]
theorem hTmp162_proven : HTmp162 := by whole_plain

/-- `_tmp_165`. Rules: 146 `slice`, 190 `starred_expression`. -/
def HTmp165 : Prop := PlainOf callRule 442 [
  ⟨[.call (.rule 146)], false,
    oVar0⟩,
  ⟨[.call (.rule 190)], false,
    oVar0⟩]
theorem hTmp165_proven : HTmp165 := by whole_plain

/-- `_tmp_168`. Rules: 196 `star_target`. Tokens: 12 `,`. -/
def HTmp168 : Prop := PlainOf callRule 445 [
  ⟨[.call (.tok 12), .call (.rule 196)], false,
    oVar 1⟩]
theorem hTmp168_proven : HTmp168 := by whole_plain

end PyLean.PyGrammar.Peg
