import PyLean.CoreLibs.DisMod.Rows

/-! What the registry names for Lib/dis.py, second part: instructions, the formatter, and all that starts from an object; each with wrong functions. -/

namespace PyLean.CoreLibs.DisMod

open PyLean PyLean.CoreLibs.Cli PyLean.CoreLibs.InspectMod

/-- LOAD_CONST in the first line, FOR_ITER with a specialized form in the code that is shown, RETURN_VALUE. -/
def g1 : GC Nat := { code := [81, 0, 68, 1, 9, 9, 35, 0], starts := some [(0, some 1), (6, none)], off := 10, poss := [{ line := some 1 }, { line := some 2 }, { line := some 3 }, { line := some 4 }], orig := [81, 0, 68, 0, 0, 0, 35, 0], res := some { consts := some [1], labels := [(6, 1)] } }
/-- Wrong `_get_instructions_bytes`: the code that is shown is walked; the opcodes are those of the original; the position is that with the number of the instruction; the offset is not added to the lines; a line is not kept; the bytes of the caches come from the original; no labels; the resolver is not used. -/
theorem genWrong : let S := GenIs rp; let f := genInstrs rp
    ¬ OnlyP S (fun c => f { c with orig := [] }) ∧ ¬ OnlyP S (fun c => f { c with code := c.walk }) ∧ ¬ OnlyP S (fun c => let g := f c; (g.1.mapIdx fun i x => { x with positions := some (c.poss[i]?.getD {}) }, g.2)) ∧ ¬ OnlyP S (fun c => f { c with off := 0 }) ∧
    ¬ OnlyP S (fun c => let g := f c; (g.1.map fun x => { x with line := if x.startsLine then x.line else none }, g.2)) ∧ ¬ OnlyP S (fun c => let g := f c; (g.1.map fun x => { x with cache := x.cache.map fun l => l.map fun e => (e.1, e.2.1, (c.orig.drop (x.offset.toNat + 2)).take (2 * e.2.1)) }, g.2)) ∧
    ¬ OnlyP S (fun c => let g := f c; (g.1.map fun x => { x with label := none }, g.2)) ∧ ¬ OnlyP S (fun c => f { c with res := none }) :=
  ⟨notOnlyP (genE rp) { g1 with code := [81, 0, 68, 0, 9, 9, 35, 0], orig := [81, 0, 67, 0, 81, 0, 35, 0] } (by decide +kernel), notOnlyP (genE rp) { g1 with code := [81, 0, 70, 0, 9, 9, 35, 0] } (by decide +kernel), notOnlyP (genE rp) g1 (by decide +kernel), notOnlyP (genE rp) g1 (by decide +kernel), notOnlyP (genE rp) g1 (by decide +kernel), notOnlyP (genE rp) g1 (by decide +kernel), notOnlyP (genE rp) g1 (by decide +kernel), notOnlyP (genE rp) g1 (by decide +kernel)⟩
def GenRow : Prop := (∀ (U : Type) (rep : U → R PStr), OnlyP (GenIs rep) (genInstrs rep)) ∧ (type_of% genWrong)
theorem genRow_proven : GenRow := ⟨fun _ => genE, genWrong⟩

/-! ### The formatter -/

def i1 : Instr Nat := { opname := cs "LOAD_GLOBAL", opcode := 91, arg := some 1, argval := .none, argrepr := cs "a + NULL", offset := 4, start := 4, startsLine := true, line := some 7, label := some 2, positions := some { line := some 7, col := some 3 }, cache := some [(cs "counter", 1, [1, 2]), (cs "version", 2, [0, 1, 0, 0])] }
def f1 : Fmt := { lineW := 3, offW := 4, labW := 5, caches := true }
/-- Wrong `print_instruction_line`: no empty line before a new source line; one before the first too; the arrow is not shown; the text of the argument without parentheses; the spaces at the end stay; the label is left out; the lines are shown though positions are wanted; None is an empty column. -/
theorem lineWrong : let S := LineIs (U := Nat); let f := fun i : Fmt × Instr Nat × Bool => printLine i.1 i.2.1 i.2.2
    ¬ OnlyP S (fun i => (f i).filter (· ≠ [])) ∧ ¬ OnlyP S (fun i => f (i.1, { i.2.1 with offset := i.2.1.offset.natAbs + 1 }, i.2.2)) ∧ ¬ OnlyP S (fun i => f (i.1, i.2.1, false)) ∧ ¬ OnlyP S (fun i => (f i).map fun s => s.filter fun c => c ≠ 40 ∧ c ≠ 41) ∧ ¬ OnlyP S (fun i => (f i).map (· ++ [32])) ∧
    ¬ OnlyP S (fun i => f (i.1, { i.2.1 with label := none }, i.2.2)) ∧ ¬ OnlyP S (fun i => f ({ i.1 with positions := false }, i.2)) ∧ ¬ OnlyP S (fun i => f (i.1, { i.2.1 with startsLine := i.2.1.startsLine && i.2.1.line.isSome }, i.2.2)) :=
  ⟨notOnlyP lineE (f1, i1, true) (by decide +kernel), notOnlyP lineE (f1, { i1 with offset := 0 }, true) (by decide +kernel), notOnlyP lineE (f1, i1, true) (by decide +kernel), notOnlyP lineE (f1, i1, true) (by decide +kernel), notOnlyP lineE (f1, i1, true) (by decide +kernel),
    notOnlyP lineE (f1, i1, true) (by decide +kernel), notOnlyP lineE ({ f1 with lineW := 12, positions := true }, i1, true) (by decide +kernel), notOnlyP lineE ({ f1 with lineW := 4 }, { i1 with line := none, offset := 0 }, true) (by decide +kernel)⟩
/-- Wrong `print_instruction`: the caches are never shown; or always; one line for each entry; the name and number on every line of an entry. Wrong `str`: without the line feed at the end; with the caches; with the offset. Wrong `print_exception_table`: a heading without entries; lasti is not shown; the end and the target are swapped. -/
theorem instrWrong : (let S := InstrLinesIs (U := Nat); let f := fun i : Fmt × Instr Nat × Bool => printInstr i.1 i.2.1 i.2.2
      ¬ OnlyP S (fun i => printLine i.1 i.2.1 i.2.2) ∧ ¬ OnlyP S (fun i => f ({ i.1 with caches := true }, i.2)) ∧ ¬ OnlyP S (fun i => f (i.1, { i.2.1 with cache := i.2.1.cache.map fun l => l.map fun e => (e.1, 1, e.2.2) }, i.2.2)) ∧
      ¬ OnlyP S (fun i => f (i.1, { i.2.1 with cache := i.2.1.cache.map fun l => l.flatMap fun e => List.replicate e.2.1 (e.1, 1, e.2.2) }, i.2.2))) ∧
    (let S := fun (i : Instr Nat) (r : PStr) => ∃ l, InstrLinesIs ({}, i, false) l ∧ r = l.flatMap fun s => s ++ cs "\n";
      ¬ OnlyP S (fun i => (instrStr i).dropLast) ∧ ¬ OnlyP S (fun i => (printInstr { caches := true } i false).flatMap (· ++ [10])) ∧ ¬ OnlyP S (fun i => (printInstr { offW := 4 } i false).flatMap (· ++ [10]))) ∧
    (¬ OnlyP TableLines (fun es => if es = [] then [cs "ExceptionTable:"] else printTable es) ∧ ¬ OnlyP TableLines (fun es => printTable (es.map fun e => (e.1, { e.2 with lasti := false }))) ∧ ¬ OnlyP TableLines (fun es => printTable (es.map fun e => ((e.1.1, e.1.2.2, e.1.2.1), e.2)))) := by
  have hs : OnlyP (fun (i : Instr Nat) (r : PStr) => ∃ l, InstrLinesIs ({}, i, false) l ∧ r = l.flatMap fun s => s ++ cs "\n") instrStr := fun i r => by simp only [instrLinesE _ _, exists_eq_left]; exact Iff.rfl
  exact ⟨⟨notOnlyP instrLinesE (f1, i1, false) (by decide +kernel), notOnlyP instrLinesE ({ f1 with caches := false }, i1, false) (by decide +kernel), notOnlyP instrLinesE (f1, i1, false) (by decide +kernel), notOnlyP instrLinesE (f1, i1, false) (by decide +kernel)⟩,
    ⟨notOnlyP hs i1 (by decide +kernel), notOnlyP hs i1 (by decide +kernel), notOnlyP hs i1 (by decide +kernel)⟩,
    ⟨notOnlyP tableLinesE [] (by decide +kernel), notOnlyP tableLinesE [((1, 2, 3), ⟨0, 2, 4, 1, true⟩)] (by decide +kernel), notOnlyP tableLinesE [((1, 2, 3), ⟨0, 2, 4, 1, true⟩)] (by decide +kernel)⟩⟩
def FormatRow : Prop := (∀ U : Type, OnlyP (LineIs (U := U)) (fun i => printLine i.1 i.2.1 i.2.2) ∧ OnlyP (InstrLinesIs (U := U)) (fun i => printInstr i.1 i.2.1 i.2.2) ∧ OnlyP (fun (i : Instr U) (r : PStr) => ∃ l, InstrLinesIs ({}, i, false) l ∧ r = l.flatMap fun s => s ++ cs "\n") instrStr) ∧
  OnlyP TableLines printTable ∧ (type_of% lineWrong) ∧ (type_of% instrWrong)
theorem formatRow_proven : FormatRow := ⟨fun _ => ⟨lineE, instrLinesE, fun i r => by simp only [instrLinesE _ _, exists_eq_left]; exact Iff.rfl⟩, tableLinesE, lineWrong, instrWrong⟩
/-- Wrong `_get_lineno_width`: 3 without lines; the smallest line; None is not looked at; no smallest width. Wrong `_get_positions_width`: 5 without numbers; the separators are not counted; None has no width; the last position alone. -/
theorem widthWrong : (¬ OnlyP WidthIs (fun s => max 3 (linenoWidth s)) ∧ ¬ OnlyP WidthIs (fun s => linenoWidth (s.map (·.take 1))) ∧ ¬ OnlyP WidthIs (fun s => linenoWidth (s.map (·.filter (·.isSome)))) ∧ ¬ OnlyP WidthIs (fun s => match s with | some [some n] => (dec n).length | s => linenoWidth s)) ∧
    (¬ OnlyP PosWidthIs (fun l => max 5 (positionsWidth l)) ∧ ¬ OnlyP PosWidthIs (fun l => positionsWidth l - 3) ∧ ¬ OnlyP PosWidthIs (fun l => positionsWidth l - (l.filter fun p => p.col.isNone).length) ∧ ¬ OnlyP PosWidthIs (fun l => positionsWidth (l.drop (l.length - 1)))) :=
  ⟨⟨notOnlyP widthE none (by decide +kernel), notOnlyP widthE (some [some 5, some 12345]) (by decide +kernel), notOnlyP widthE (some [some 5, none]) (by decide +kernel), notOnlyP widthE (some [some 5]) (by decide +kernel)⟩,
    ⟨notOnlyP posWidthE [] (by decide +kernel), notOnlyP posWidthE [{ line := some 12345 }] (by decide +kernel), notOnlyP posWidthE [{ line := some 12345 }] (by decide +kernel), notOnlyP posWidthE [{ line := some 12345 }, {}] (by decide +kernel)⟩⟩
def WidthRow : Prop := OnlyP WidthIs linenoWidth ∧ OnlyP PosWidthIs positionsWidth ∧ (type_of% widthWrong)
theorem widthRow_proven : WidthRow := ⟨widthE, posWidthE, widthWrong⟩
def p1 : Fmt × Int × List ((Int × Int × Int) × Entry) × Gen (Instr Nat) := (f1, 6, [((1, 2, 3), ⟨0, 2, 4, 1, true⟩)], [{ i1 with opcode := 68 }, { i1 with offset := 8 }], none)
/-- Wrong `print_instructions`: only the offset itself is marked; the table goes first; it is left out; it is printed after an exception too. Wrong `_disassemble_bytes`: no error without a formatter, or without a resolver; `lasti` is not passed on; the table is not. -/
theorem printWrong : (let S := PrintIs (U := Nat); let f := fun i : Fmt × Int × List ((Int × Int × Int) × Entry) × Gen (Instr Nat) => printInstrs i.1 i.2.1 i.2.2.1 i.2.2.2
      ¬ OnlyP S (fun i => f (i.1, i.2.1, i.2.2.1, (i.2.2.2.1.map fun x => { x with opcode := 0 }, i.2.2.2.2))) ∧ ¬ OnlyP S (fun i => let t := f (i.1, i.2.1, [], i.2.2.2); (printTable i.2.2.1 ++ t.1, t.2)) ∧ ¬ OnlyP S (fun i => f (i.1, i.2.1, [], i.2.2.2)) ∧
      ¬ OnlyP S (fun i => let t := f i; (t.1 ++ (if t.2.isSome then printTable i.2.2.1 else []), t.2))) ∧
    (let S := DisBytesIs rp; let f := disBytes rp
      ¬ OnlyP S (fun i => if i.2.2.2.isNone then ([], none) else f i) ∧ ¬ OnlyP S (fun i => if i.1.res.isNone then ([], none) else f i) ∧ ¬ OnlyP S (fun i => f (i.1, -1, i.2.2)) ∧ ¬ OnlyP S (fun i => f (i.1, i.2.1, [], i.2.2.2))) :=
  ⟨⟨notOnlyP printE p1 (by decide +kernel), notOnlyP printE p1 (by decide +kernel), notOnlyP printE p1 (by decide +kernel), notOnlyP printE (p1.1, p1.2.1, p1.2.2.1, [], some ("E", "")) (by decide +kernel)⟩,
    ⟨notOnlyP (disBytesE rp) (g1, 0, p1.2.2.1, none) (by decide +kernel), notOnlyP (disBytesE rp) ({ g1 with res := none }, 0, p1.2.2.1, some f1) (by decide +kernel), notOnlyP (disBytesE rp) (g1, 0, p1.2.2.1, some f1) (by decide +kernel), notOnlyP (disBytesE rp) (g1, 0, p1.2.2.1, some f1) (by decide +kernel)⟩⟩
def PrintRow : Prop := (∀ U : Type, OnlyP (PrintIs (U := U)) (fun i => printInstrs i.1 i.2.1 i.2.2.1 i.2.2.2) ∧ OnlyP (CurrentIs (U := U)) (fun i => current i.1 i.2) ∧ ∀ rep : U → R PStr, OnlyP (DisBytesIs rep) (disBytes rep)) ∧ (type_of% printWrong)
theorem printRow_proven : PrintRow := ⟨fun _ => ⟨printE, currentE, disBytesE⟩, printWrong⟩

/-! ### A small outside -/

/-- `LOAD_CONST 1; JUMP_FORWARD 0; RETURN_VALUE` with a table; the second constant is another code object. -/
def c1 : Code Nat := { name := cs "f", filename := cs "x", argcount := 1, posonly := 2, kwonly := 3, nlocals := 4, stacksize := 5, flags := 3, consts := [6, 11], names := [cs "n"], varnames := [cs "v"], freevars := [cs "fr"], cellvars := [cs "ce"], locals := [cs "v"], code := [81, 1, 76, 0, 35, 0], adaptive := [81, 0, 254, 0, 35, 0], exctable := [128, 1, 2, 3]
                       lines := [(0, 2, some 3), (2, 6, some 5)], poss := [{ line := some 3, col := some 1 }], firstline := 3, exec := [(2, .ok (some (76, 0)))] }
def c2 : Code Nat := { c1 with name := cs "g", consts := [6], code := [81, 0], adaptive := [81, 0], exctable := [], exec := [] }
/-- 0 None, 1 and 11 code objects, 2 a method of the function 3, 4 a source that is an expression, 5 one that is none, 6 a plain object, 7 a class with 3 and 6, 8 bytes, 9 a generator; an attribute of 10 raises; 12 has the constant whose repr raises; 13 is a class with 14, which raises a TypeError. -/
def Qw : W Nat where
  rep := fun u => if u = 12 then .error ("ValueError", "bad") else .ok [97 + u]
  has := fun u n => if u = 10 then .error ("ValueError", "no") else .ok (match n with | "__func__" => u = 2 | "__code__" => u = 3 | "gi_code" => u = 9 | "co_code" => u = 1 ∨ u = 11 ∨ u = 12 | "__dict__" => u = 7 ∨ u = 13 | _ => false)
  get := fun u n => .ok (if n = "__func__" then 3 else 1)
  code := fun u => if u = 11 then c2 else if u = 12 then { c2 with consts := [12], code := [81, 0], adaptive := [81, 0] } else c1
  isStr := fun u => u = 4 ∨ u = 5
  isBytes := fun u => if u = 8 then some [76, 0, 35, 0] else none
  tyName := fun _ => cs "T"
  compile := fun u n m => if u = 4 then .ok (if m = "eval" then 11 else 1) else if m = "eval" then .error ("SyntaxError", "e") else if n = cs "<dis>" then .ok 11 else .ok 1
  dict := fun u => if u = 13 then .ok [(cs "z", 14)] else .ok [(cs "a", 3), (cs "b", 6)]
  haveCode := fun u => u = 3 ∨ u = 14
  isNone := fun u => u = 0
/-- Wrong `_try_compile`: statements first; no second try; every exception leads to it. Wrong `_get_code_object`: a method is not unwrapped; a generator is refused; the source gets another name; the plain object passes; an attribute that raises counts as missing. -/
theorem getCodeWrong : (¬ OnlyP (TryCompileIs Qw) (fun i => Qw.compile i.1 i.2 "exec") ∧ ¬ OnlyP (TryCompileIs Qw) (fun i => Qw.compile i.1 i.2 "eval") ∧
      ¬ OnlyP (TryCompileIs { Qw with compile := fun _ _ m => if m = "eval" then .error ("ValueError", "") else .ok 1 }) (fun _ => .ok 1)) ∧
    (¬ OnlyP (GetCodeIs Qw) (getCode { Qw with has := fun u n => if n = "__func__" then .ok false else Qw.has u n }) ∧ ¬ OnlyP (GetCodeIs Qw) (getCode { Qw with has := fun u n => if n = "gi_code" then .ok false else Qw.has u n }) ∧ ¬ OnlyP (GetCodeIs Qw) (getCode { Qw with compile := fun u _ => Qw.compile u (cs "<dis>") }) ∧
      ¬ OnlyP (GetCodeIs Qw) (fun x => match getCode Qw x with | .error ("TypeError", _) => .ok x | r => r) ∧ ¬ OnlyP (GetCodeIs Qw) (getCode { Qw with has := fun u n => match Qw.has u n with | .error _ => .ok false | r => r })) :=
  ⟨⟨notOnlyP (tryCompileE Qw) (4, []) (by decide +kernel), notOnlyP (tryCompileE Qw) (5, []) (by decide +kernel), notOnlyP (tryCompileE _) (5, []) (by decide +kernel)⟩,
    ⟨notOnlyP (getCodeE Qw) 2 (by decide +kernel), notOnlyP (getCodeE Qw) 9 (by decide +kernel), notOnlyP (getCodeE Qw) 5 (by decide +kernel), notOnlyP (getCodeE Qw) 6 (by decide +kernel), notOnlyP (getCodeE Qw) 10 (by decide +kernel)⟩⟩
def GetCodeRow : Prop := (∀ (U : Type) (Q : W U), OnlyP (TryCompileIs Q) (tryCompile Q) ∧ OnlyP (UnwrapIs Q) (unwrap Q) ∧ OnlyP (GetCodeIs Q) (getCode Q)) ∧ (type_of% getCodeWrong)
theorem getCodeRow_proven : GetCodeRow := ⟨fun _ Q => ⟨tryCompileE Q, unwrapE Q, getCodeE Q⟩, getCodeWrong⟩
/-- Wrong `_format_code_info`: the two counts are swapped; the constants are left out; the free and the cell variables are swapped; the numbers begin with 1; a repr that raises is passed over. Wrong `code_info` and `show_code`: a source is refused; the plain object has no error; two line feeds; nothing is printed. -/
theorem infoWrong : (let S := InfoIs Qw.rep; let f := codeInfo Qw.rep
      ¬ OnlyP S (fun c => f { c with posonly := c.kwonly, kwonly := c.posonly }) ∧ ¬ OnlyP S (fun c => f { c with consts := [] }) ∧ ¬ OnlyP S (fun c => f { c with freevars := c.cellvars, cellvars := c.freevars }) ∧ ¬ OnlyP S (fun c => do pure ((← f c).map fun x => if x = 48 then 49 else x)) ∧
      ¬ OnlyP S (codeInfo fun u => match Qw.rep u with | .error _ => .ok [] | r => r)) ∧
    (¬ OnlyP (CodeInfoIs Qw) (codeInfoOf { Qw with isStr := fun _ => false }) ∧ ¬ OnlyP (CodeInfoIs Qw) (fun x => match codeInfoOf Qw x with | .error _ => .ok [] | r => r) ∧ ¬ OnlyP (CodeInfoIs Qw) (fun x => codeInfo Qw.rep (Qw.code x))) ∧
    (¬ OnlyP (ShowIs Qw) (fun x => let t := showCode Qw x; (t.1.map (· ++ [10]), t.2)) ∧ ¬ OnlyP (ShowIs Qw) (fun x => ([], (showCode Qw x).2)) ∧ ¬ OnlyP (ShowIs Qw) (fun x => ((showCode Qw x).1, none))) :=
  ⟨⟨notOnlyP (infoE Qw.rep) c1 (by decide +kernel), notOnlyP (infoE Qw.rep) c1 (by decide +kernel), notOnlyP (infoE Qw.rep) c1 (by decide +kernel), notOnlyP (infoE Qw.rep) c1 (by decide +kernel), notOnlyP (infoE Qw.rep) (Qw.code 12) (by decide +kernel)⟩,
    ⟨notOnlyP (codeInfoE Qw) 4 (by decide +kernel), notOnlyP (codeInfoE Qw) 6 (by decide +kernel), notOnlyP (codeInfoE Qw) 6 (by decide +kernel)⟩, ⟨notOnlyP (showE Qw) 1 (by decide +kernel), notOnlyP (showE Qw) 1 (by decide +kernel), notOnlyP (showE Qw) 6 (by decide +kernel)⟩⟩
def InfoRow : Prop := (∀ (U : Type) (Q : W U), OnlyP (InfoIs Q.rep) (codeInfo Q.rep) ∧ OnlyP (CodeInfoIs Q) (codeInfoOf Q) ∧ OnlyP (ShowIs Q) (showCode Q)) ∧ (type_of% infoWrong)
theorem infoRow_proven : InfoRow := ⟨fun _ Q => ⟨infoE Q.rep, codeInfoE Q, showE Q⟩, infoWrong⟩
/-- Wrong `_get_code_array`: always `co_code`; the executor is not looked at; the offset in code units is asked for; its argument is left out; a ValueError passes. -/
theorem arrayWrong : let S := fun f : Code Nat × Bool → R (List Nat) => ∀ i : Code Nat × Bool, i.1.adaptive.length % 2 = 0 → ∀ r, CodeArrayIs i r ↔ r = f i
    ¬ S (fun i => .ok i.1.code) ∧ ¬ S (fun i => if i.2 then .ok i.1.adaptive else .ok i.1.code) ∧ ¬ S (fun i => codeArray ({ i.1 with exec := i.1.exec.map fun p => (2 * p.1, p.2) }, i.2)) ∧ ¬ S (fun i => codeArray ({ i.1 with exec := i.1.exec.map fun p => (p.1, .ok (some (76, 9))) }, i.2)) ∧
    ¬ S (fun i => if i.2 then (match i.1.exec with | [(_, .error e)] => .error e | _ => codeArray i) else codeArray i) := by
  have k : ∀ (f : Code Nat × Bool → R (List Nat)) (i : Code Nat × Bool), i.1.adaptive.length % 2 = 0 → f i ≠ codeArray i → ¬ ∀ i : Code Nat × Bool, i.1.adaptive.length % 2 = 0 → ∀ r, CodeArrayIs i r ↔ r = f i := fun f i hi hn h => hn ((codeArrayE i hi _).1 ((h i hi _).2 rfl))
  exact ⟨k _ (c1, true) (by decide) (by decide +kernel), k _ (c1, true) (by decide) (by decide +kernel), k _ (c1, true) (by decide) (by decide +kernel), k _ (c1, true) (by decide) (by decide +kernel), k _ ({ c1 with exec := [(2, .error ("ValueError", ""))] }, true) (by decide) (by decide +kernel)⟩
def ArrayRow : Prop := (∀ (U : Type) (i : Code U × Bool), i.1.adaptive.length % 2 = 0 → ∀ r, CodeArrayIs i r ↔ r = codeArray i) ∧ (type_of% arrayWrong)
theorem arrayRow_proven : ArrayRow := ⟨fun _ => codeArrayE, arrayWrong⟩
end PyLean.CoreLibs.DisMod
