import PyLean.CoreLibs.DisMod.Rows2

/-! What the registry names for Lib/dis.py, third part: `get_instructions`, `disassemble`, `dis`, `distb`, `Bytecode` and `main`, with wrong functions; the finding on specialized code with monitoring. -/

namespace PyLean.CoreLibs.DisMod

open PyLean PyLean.CoreLibs.Cli PyLean.CoreLibs.InspectMod

/-- The code object 1 has a loop, whose FOR_ITER is specialized, with a cache. -/
def Ql : W Nat := { Qw with code := fun u => if u = 1 then { c1 with code := [68, 0, 9, 9, 35, 0], adaptive := [254, 0, 9, 9, 35, 0] } else Qw.code u }
/-- Wrong `get_instructions`: `adaptive` is not passed on; `first_line` is the offset; it is not used; the labels are those of the handlers too. -/
theorem getInstrsWrong : let S := GetInstrsIs Ql; let f := getInstrs Ql
    ¬ OnlyP S (fun i => f (i.1, i.2.1, false)) ∧ ¬ OnlyP S (fun i => f (i.1, i.2.1.map (· + 3), i.2.2)) ∧ ¬ OnlyP S (fun i => f (i.1, none, i.2.2)) ∧ ¬ OnlyP S (fun i => do bcIter Ql (← bcInit Ql (i.1, i.2.1, none, { adaptive := i.2.2 }))) :=
  ⟨notOnlyP (getInstrsE Ql) (1, none, true) (by decide +kernel), notOnlyP (getInstrsE Ql) (1, some 9, false) (by decide +kernel), notOnlyP (getInstrsE Ql) (1, some 9, false) (by decide +kernel), notOnlyP (getInstrsE Ql) (1, none, false) (by decide +kernel)⟩
def GetInstrsRow : Prop := (∀ (U : Type) (Q : W U), OnlyP (GetInstrsIs Q) (getInstrs Q)) ∧ (type_of% getInstrsWrong)
theorem getInstrsRow_proven : GetInstrsRow := ⟨fun _ => getInstrsE, getInstrsWrong⟩
def oA : Opts := ⟨true, true, true, true⟩
/-- Wrong `disassemble`: one of the options is not passed on (four cases); `lasti` is not; no exception table. -/
theorem disassembleWrong : let S := DisassembleIs Ql; let f := disassemble Ql
    ¬ OnlyP S (fun i => f (i.1, i.2.1, { i.2.2 with caches := false })) ∧ ¬ OnlyP S (fun i => f (i.1, i.2.1, { i.2.2 with adaptive := false })) ∧ ¬ OnlyP S (fun i => f (i.1, i.2.1, { i.2.2 with offsets := false })) ∧ ¬ OnlyP S (fun i => f (i.1, i.2.1, { i.2.2 with positions := false })) ∧
    ¬ OnlyP S (fun i => f (i.1, -1, i.2.2)) ∧ ¬ OnlyP S (disassemble { Ql with code := fun u => { Ql.code u with exctable := [] } }) :=
  ⟨notOnlyP (disassembleE Ql) (1, 0, { oA with adaptive := false }) (by decide +kernel), notOnlyP (disassembleE Ql) (1, 0, oA) (by decide +kernel), notOnlyP (disassembleE Ql) (1, 0, oA) (by decide +kernel), notOnlyP (disassembleE Ql) (1, 0, oA) (by decide +kernel), notOnlyP (disassembleE Ql) (1, 0, oA) (by decide +kernel), notOnlyP (disassembleE Ql) (1, 0, oA) (by decide +kernel)⟩
/-- A source is the code object 1 as statements with the name `<dis>`, and is no expression. -/
def Qs : W Nat := { Qw with compile := fun _ n m => if m = "eval" then .error ("SyntaxError", "e") else if n = cs "<dis>" then .ok 1 else .ok 11 }
/-- Wrong `_disassemble_recursive`: the depth stays; -1 is no limit; the inner code goes first; no heading; `lasti` 0. Wrong `_disassemble_str`: the depth is not passed on; another name; only an expression. -/
theorem recWrong : (let S := RecIs Qw {} (disRec Qw {} 3); let f := disRec Qw {} 4
      ¬ OnlyP S (fun i => f i.1 (i.2.map (· + 1))) ∧ ¬ OnlyP S (fun i => f i.1 (if i.2 = some (-1) then none else i.2)) ∧ ¬ OnlyP S (fun i => Text.seq (constsGo Qw (fun y => disRec Qw {} 3 y (i.2.map (· - 1))) (Qw.code i.1).consts) (disassemble Qw (i.1, -1, {}))) ∧
      ¬ OnlyP S (fun i => let t := f i.1 i.2; (t.1.filter fun s => s.take 11 ≠ cs "Disassembly", t.2)) ∧ ¬ OnlyP S (fun i => Text.seq (disassemble Qw (i.1, 0, {})) (constsGo Qw (fun y => disRec Qw {} 3 y (i.2.map (· - 1))) (Qw.code i.1).consts))) ∧
    (let S := StrIs Qs {} 4; let f := disStr Qs {} 4
      ¬ OnlyP S (fun i => f (i.1, none)) ∧ ¬ OnlyP S (disStr { Qs with compile := fun u _ => Qs.compile u [] } {} 4) ∧ ¬ OnlyP S (disStr { Qs with compile := fun u n _ => Qs.compile u n "eval" } {} 4)) :=
  ⟨⟨notOnlyP (recE Qw {} 3) (1, some 0) (by decide +kernel), notOnlyP (recE Qw {} 3) (1, some (-1)) (by decide +kernel), notOnlyP (recE Qw {} 3) (1, none) (by decide +kernel), notOnlyP (recE Qw {} 3) (1, none) (by decide +kernel), notOnlyP (recE Qw {} 3) (1, none) (by decide +kernel)⟩,
    ⟨notOnlyP (strE Qs {} 4) (5, some 0) (by decide +kernel), notOnlyP (strE Qs {} 4) (5, none) (by decide +kernel), notOnlyP (strE Qs {} 4) (5, none) (by decide +kernel)⟩⟩
def S1 : Sys Nat := { lastExc := some (some ((1, 0), [(11, 0)])), lastTraceback := some (some ((1, 2), [])) }
/-- Wrong `distb`: `last_traceback` goes first; the first frame; a given traceback is followed too; no RuntimeError; an option is not passed on. -/
theorem distbWrong : let S := DistbIs Qw S1
    ¬ OnlyP S (distb Qw { S1 with lastExc := none }) ∧ ¬ OnlyP S (distb Qw { S1 with lastExc := some (some ((1, 0), [])) }) ∧ ¬ OnlyP S (fun i => distb Qw S1 (i.1.map fun t => (lastTb t, []), i.2)) ∧ ¬ OnlyP (DistbIs Qw {}) (fun _ => ([], none)) ∧
    ¬ OnlyP S (fun i => distb Qw S1 (i.1, { i.2 with offsets := false })) :=
  ⟨notOnlyP (distbE Qw S1) (none, {}) (by decide +kernel), notOnlyP (distbE Qw S1) (none, {}) (by decide +kernel), notOnlyP (distbE Qw S1) (some ((1, 0), [(11, 0)]), {}) (by decide +kernel), notOnlyP (distbE Qw {}) (none, {}) (by decide +kernel), notOnlyP (distbE Qw S1) (none, oA) (by decide +kernel)⟩
/-- Wrong `dis`: None is a plain object; the depth is not passed on; nor is an option (four cases); a TypeError of an attribute passes; it hides what was printed; the attributes that are no code are tried; bytes are refused; another object prints nothing; a method is not unwrapped. -/
theorem disWrong : let S := fun o => DisIs Ql S1 o 3 (dis Ql S1 o 3); let f := fun o (i : Nat × Option Int) => dis Ql S1 o 4 i.1 i.2
    ¬ OnlyP (S {}) (fun i => dis { Ql with isNone := fun _ => false } S1 {} 4 i.1 i.2) ∧ ¬ OnlyP (S {}) (fun i => f {} (i.1, none)) ∧ ¬ OnlyP (S { oA with adaptive := false }) (f { oA with adaptive := false, caches := false }) ∧ ¬ OnlyP (S oA) (f { oA with adaptive := false }) ∧ ¬ OnlyP (S oA) (f { oA with offsets := false }) ∧ ¬ OnlyP (S oA) (f { oA with positions := false }) ∧
    ¬ OnlyP (S {}) (fun i => if i.1 = 13 then ([cs "Disassembly of z:"], some (noDis Ql 14)) else f {} i) ∧ ¬ OnlyP (S {}) (fun i => dis { Ql with haveCode := fun _ => true } S1 {} 4 i.1 i.2) ∧ ¬ OnlyP (S {}) (fun i => dis { Ql with isBytes := fun _ => none } S1 {} 4 i.1 i.2) ∧
    ¬ OnlyP (S {}) (fun i => ((f {} i).1, none)) ∧ ¬ OnlyP (S {}) (fun i => dis { Ql with has := fun u n => if n = "__func__" then .ok false else Ql.has u n } S1 {} 4 i.1 i.2) :=
  ⟨notOnlyP (disE Ql S1 {} 3) (0, none) (by decide +kernel), notOnlyP (disE Ql S1 {} 3) (1, some 0) (by decide +kernel), notOnlyP (disE Ql S1 _ 3) (1, some 0) (by decide +kernel), notOnlyP (disE Ql S1 oA 3) (1, some 0) (by decide +kernel), notOnlyP (disE Ql S1 oA 3) (1, some 0) (by decide +kernel), notOnlyP (disE Ql S1 oA 3) (1, some 0) (by decide +kernel),
    notOnlyP (disE Ql S1 {} 3) (13, none) (by decide +kernel), notOnlyP (disE Ql S1 {} 3) (7, some 0) (by decide +kernel), notOnlyP (disE Ql S1 {} 3) (8, none) (by decide +kernel), notOnlyP (disE Ql S1 {} 3) (6, none) (by decide +kernel), notOnlyP (disE Ql S1 {} 3) (2, some 0) (by decide +kernel)⟩
def DisRow : Prop := (∀ (U : Type) (Q : W U), OnlyP (DisassembleIs Q) (disassemble Q) ∧ (∀ o n, OnlyP (RecIs Q o (disRec Q o n)) fun i => disRec Q o (n + 1) i.1 i.2) ∧ (∀ o n, OnlyP (StrIs Q o n) (disStr Q o n)) ∧ ∀ S : Sys U, OnlyP (DistbIs Q S) (distb Q S) ∧ ∀ o n, OnlyP (DisIs Q S o n (dis Q S o n)) fun i => dis Q S o (n + 1) i.1 i.2) ∧
  (type_of% disassembleWrong) ∧ (type_of% recWrong) ∧ (type_of% distbWrong) ∧ (type_of% disWrong)
theorem disRow_proven : DisRow := ⟨fun _ Q => ⟨disassembleE Q, recE Q, strE Q, fun S => ⟨distbE Q S, disE Q S⟩⟩, disassembleWrong, recWrong, distbWrong, disWrong⟩

/-! ### `Bytecode` and `main` -/

def b1 : BC Nat := { co := 1, firstLine := 9, lineOff := 6, starts := [(0, some 3), (4, some 5)], orig := 3, cur := some 0, entries := [⟨0, 2, 4, 1, true⟩], opts := oA }
/-- Wrong `Bytecode.__init__`: `first_line` is not used; the original object is the code; the current offset is lost; an option is; the table is not read. Wrong `__iter__`: no labels for the table; plain code; no offset. Wrong `__repr__`: the name of the code; without parentheses; always `Bytecode`. -/
theorem bcWrong : (let S := InitIs Ql; let f := bcInit Ql
      ¬ OnlyP S (fun i => f (i.1, none, i.2.2)) ∧ ¬ OnlyP S (fun i => do let b ← f i; pure { b with orig := b.co }) ∧ ¬ OnlyP S (fun i => f (i.1, i.2.1, none, i.2.2.2)) ∧ ¬ OnlyP S (fun i => f (i.1, i.2.1, i.2.2.1, { i.2.2.2 with positions := false })) ∧ ¬ OnlyP S (fun i => do let b ← f i; pure { b with entries := [] })) ∧
    (let S := IterIs Ql; let f := bcIter Ql
      ¬ OnlyP S (fun b => f { b with entries := [] }) ∧ ¬ OnlyP S (fun b => f { b with opts := {} }) ∧ ¬ OnlyP S (fun b => f { b with lineOff := 0 })) ∧
    (let S := ReprIs Ql; let f := bcRepr Ql
      ¬ OnlyP S (fun i => f (i.1, { i.2 with orig := i.2.co })) ∧ ¬ OnlyP S (fun i => do pure ((← f i).filter fun c => c ≠ 40)) ∧ ¬ OnlyP S (fun i => f (cs "Bytecode", i.2))) :=
  ⟨⟨notOnlyP (initE Ql) (3, some 9, some 0, oA) (by decide +kernel), notOnlyP (initE Ql) (3, some 9, some 0, oA) (by decide +kernel), notOnlyP (initE Ql) (3, some 9, some 0, oA) (by decide +kernel), notOnlyP (initE Ql) (3, some 9, some 0, oA) (by decide +kernel), notOnlyP (initE Ql) (3, some 9, some 0, oA) (by decide +kernel)⟩,
    ⟨notOnlyP (iterE Ql) b1 (by decide +kernel), notOnlyP (iterE Ql) b1 (by decide +kernel), notOnlyP (iterE Ql) b1 (by decide +kernel)⟩, ⟨notOnlyP (reprE Ql) (cs "B", b1) (by decide +kernel), notOnlyP (reprE Ql) (cs "B", b1) (by decide +kernel), notOnlyP (reprE Ql) (cs "B", b1) (by decide +kernel)⟩⟩
/-- Wrong `from_traceback`: the first frame; no current offset; the two options are swapped. Wrong `info`: of the original object; without the constants; the heading alone. Wrong `Bytecode.dis`: the current instruction is not marked; no table; plain code; no offset for the lines; no caches; an exception gives what was written. -/
theorem bcWrong2 : (let S := FromTbIs Ql; let f := bcFromTb Ql
      ¬ OnlyP S (fun i => f ((i.1.1, []), i.2)) ∧ ¬ OnlyP S (fun i => do pure { (← f i) with cur := none }) ∧ ¬ OnlyP S (fun i => f (i.1, i.2.2, i.2.1))) ∧
    (let S := fun (b : BC Nat) r => InfoIs Ql.rep (Ql.code b.co) r; let f := bcInfo Ql
      ¬ OnlyP S (fun b => f { b with co := b.orig }) ∧ ¬ OnlyP S (fun b => codeInfo Ql.rep { Ql.code b.co with consts := [] }) ∧ ¬ OnlyP S (fun b => do pure ((← f b).take 20))) ∧
    (let S := BcDisIs Ql; let f := bcDis Ql
      ¬ OnlyP S (fun b => f { b with cur := none }) ∧ ¬ OnlyP S (fun b => f { b with entries := [] }) ∧ ¬ OnlyP S (fun b => f { b with opts := { b.opts with adaptive := false } }) ∧ ¬ OnlyP S (fun b => f { b with lineOff := 0 }) ∧ ¬ OnlyP S (fun b => f { b with opts := { b.opts with caches := false } }) ∧
      ¬ OnlyP S (fun b => match f b with | .error _ => .ok [] | r => r)) :=
  ⟨⟨notOnlyP (fromTbE Ql) (((1, 0), [(12, 2)]), true, false) (by decide +kernel), notOnlyP (fromTbE Ql) (((1, 0), [(12, 2)]), true, false) (by decide +kernel), notOnlyP (fromTbE Ql) (((1, 0), [(12, 2)]), true, false) (by decide +kernel)⟩,
    ⟨notOnlyP (bcInfoE Ql) { b1 with orig := 11 } (by decide +kernel), notOnlyP (bcInfoE Ql) b1 (by decide +kernel), notOnlyP (bcInfoE Ql) b1 (by decide +kernel)⟩,
    ⟨notOnlyP (bcDisE Ql) b1 (by decide +kernel), notOnlyP (bcDisE Ql) b1 (by decide +kernel), notOnlyP (bcDisE Ql) b1 (by decide +kernel), notOnlyP (bcDisE Ql) { b1 with opts := {} } (by decide +kernel), notOnlyP (bcDisE Ql) { b1 with opts := { caches := true } } (by decide +kernel), notOnlyP (bcDisE Ql) { b1 with co := 12 } (by decide +kernel)⟩⟩
def BytecodeRow : Prop := (∀ (U : Type) (Q : W U), OnlyP (InitIs Q) (bcInit Q) ∧ OnlyP (IterIs Q) (bcIter Q) ∧ OnlyP (ReprIs Q) (bcRepr Q) ∧ OnlyP (FromTbIs Q) (bcFromTb Q) ∧ OnlyP (fun (b : BC U) r => InfoIs Q.rep (Q.code b.co) r) (bcInfo Q) ∧ OnlyP (BcDisIs Q) (bcDis Q)) ∧ (type_of% bcWrong) ∧ (type_of% bcWrong2)
theorem bytecodeRow_proven : BytecodeRow := ⟨fun _ Q => ⟨initE Q, iterE Q, reprE Q, fromTbE Q, bcInfoE Q, bcDisE Q⟩, bcWrong, bcWrong2⟩
def E0 : Argparse.Env Nat := ⟨fun _ => none, fun _ => none, fun _ => false, fun _ _ => none⟩
/-- The standard input is 4, the file `f` is 5, and no other can be opened; only 4 with the name `<stdin>` is the code with the loop. -/
def Qm : W Nat := { Ql with compile := fun u n m => if u = 4 ∧ n = cs "<stdin>" ∧ m = "exec" then .ok 1 else .ok 11 }
def rd (p : Option PStr) : R Nat := match p with | none => .ok 4 | some f => if f = cs "f" then .ok 5 else .error ("OSError", "nofile")
/-- Wrong `main`: `-S` is not passed on, nor `-C`, `-O`, `-P`; the file is not read; the source is compiled as an expression; the name is `<dis>`; a file that cannot be opened prints nothing; the arguments are not looked at. -/
theorem mainWrong : let S := MainIs Qm E0 {} rd 3; let f := main Qm E0 {} rd 3
    ¬ OnlyP S (fun a => f (a.filter (· ≠ cs "-S"))) ∧ ¬ OnlyP S (fun a => f (a.filter (· ≠ cs "-C"))) ∧ ¬ OnlyP S (fun a => f (a.filter (· ≠ cs "-O"))) ∧ ¬ OnlyP S (fun a => f (a.filter (· ≠ cs "-P"))) ∧ ¬ OnlyP S (main Qm E0 {} (fun _ => .ok 4) 3) ∧
    ¬ OnlyP S (main { Qm with compile := fun u n _ => Qm.compile u n "eval" } E0 {} rd 3) ∧ ¬ OnlyP S (main { Qm with compile := fun u _ => Qm.compile u (cs "<dis>") } E0 {} rd 3) ∧ ¬ OnlyP S (fun a => match f a with | .text t => .text (t.1, none) | r => r) ∧ ¬ OnlyP S (fun _ => f []) :=
  ⟨notOnlyP (mainE Qm E0 {} rd 3) [cs "-S"] (by decide +kernel), notOnlyP (mainE Qm E0 {} rd 3) [cs "-C"] (by decide +kernel), notOnlyP (mainE Qm E0 {} rd 3) [cs "-O"] (by decide +kernel), notOnlyP (mainE Qm E0 {} rd 3) [cs "-P"] (by decide +kernel), notOnlyP (mainE Qm E0 {} rd 3) [cs "x"] (by decide +kernel),
    notOnlyP (mainE Qm E0 {} rd 3) [] (by decide +kernel), notOnlyP (mainE Qm E0 {} rd 3) [] (by decide +kernel), notOnlyP (mainE Qm E0 {} rd 3) [cs "x"] (by decide +kernel), notOnlyP (mainE Qm E0 {} rd 3) [cs "-h"] (by decide +kernel)⟩
def MainRow : Prop := (∀ (V U : Type) (Q : W U) (E : Argparse.Env V) (S : Sys U) (read : Option PStr → R U) (n : Nat), OnlyP (MainIs Q E S read n) (main Q E S read n)) ∧ (type_of% mainWrong)
theorem mainRow_proven : MainRow := ⟨fun _ _ Q E S read n => mainE Q E S read n, mainWrong⟩

/-! ### Findings -/

/-- `get_instructions(x)` gives the instructions of `Bytecode(x)`, for every object. -/
def LabelsAgree : Prop := ∀ (U : Type) (Q : W U) (x : U) (b : BC U), bcInit Q (x, none, none, {}) = .ok b → bcIter Q b = getInstrs Q (x, none, false)
/-- It is false: the exception table gives labels to `Bytecode` alone. -/
theorem labelsAgree_refuted : ¬ LabelsAgree := fun h => absurd (h Nat Qw 1 { co := 1, firstLine := 3, lineOff := 0, starts := [(0, some 3), (2, some 5)], orig := 1, cur := none, entries := [⟨0, 2, 4, 1, true⟩], opts := {} } (by decide +kernel)) (by decide +kernel)
/-- The byte `a` in the code that is shown stands for the opcode `n`: `n` itself, a specialized form of it, or its instrumented form. -/
def FormOf (a n : Nat) : Prop := a = n ∨ dop a = n ∨ Tab.allNames.getD a "" = "INSTRUMENTED_" ++ Tab.allNames.getD n ""
instance (a n : Nat) : Decidable (FormOf a n) := inferInstanceAs (Decidable (_ ∨ _ ∨ _))
/-- If `get_instructions(x)` ends without an exception, and the adaptive code of `x` has a form of the same opcode, with the same argument, wherever the plain code has an instruction, then `get_instructions(x, adaptive=True)` ends without an exception. -/
def AdaptiveWorks : Prop := ∀ (U : Type) (Q : W U) (x : U) (g g' : Gen (Instr U)), getCode Q x = .ok x → (Q.code x).adaptive.length = (Q.code x).code.length → (Q.code x).exec = [] →
  (∀ u ∈ (unpack (Q.code x).code).1, FormOf ((Q.code x).adaptive.getD u.offset 0) u.op ∧ (Q.code x).adaptive.getD (u.offset + 1) 0 = (Q.code x).code.getD (u.offset + 1) 0) →
  getInstrs Q (x, none, false) = .ok g → g.2 = none → getInstrs Q (x, none, true) = .ok g' → g'.2 = none
/-- FOR_ITER, over a NOP, to END_FOR. -/
def Qi (a : Nat) : W Nat := { Qw with code := fun _ => { c1 with code := [68, 1, 0, 0, 28, 0, 9, 0], adaptive := [a, 1, 0, 0, 28, 0, 9, 0], exctable := [], exec := [] } }
def genOr (r : R (Gen (Instr Nat))) : Gen (Instr Nat) := match r with | .ok g => g | .error e => ([], some e)
/-- It is false: a loop whose FOR_ITER is instrumented is an AssertionError, since INSTRUMENTED_FOR_ITER has no cache in the tables, so that its target is no label. -/
theorem adaptiveWorks_refuted : ¬ AdaptiveWorks := fun h => absurd (h Nat (Qi 236) 1 (genOr (getInstrs (Qi 236) (1, none, false))) (genOr (getInstrs (Qi 236) (1, none, true))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
end PyLean.CoreLibs.DisMod
