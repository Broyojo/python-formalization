import PyLean.CoreLibs.Frm.Use

/-! Functions that the laws of Frm refuse, each with one change. By Use.lean the law of a function gives its answer in the world W0; here one call of each shows another one. -/

namespace PyLean.CoreLibs.Frm.Wrong
open PyLean.CoreLibs.Flp (Exc T cs num)

abbrev L := List (Nat × Nat)
abbrev R := St Nat L
def note (a b : Nat) (s : R) : R := { s with out := s.out ++ [(a, b)] }
/-- The objects are numbers. 100 to 106 are frames, 200 to 206 their frame objects, 300 to 306 their code: 300 of a function with a plain variable and a cell variable; 301 the same with two equal names, the code of a generator; 302 of a module; 303 of a module with a hidden variable; 304, 305 of functions with a free variable; 306 of a class body with a free one. 50 to 59 are cells. A name is a number from 10 to 19, and the last digit is its text. Calls: 1 a dict, 2 a frame object, 3 the opcode events, 4 audit, 5 repr(), 6 str(), 7 the clearing of a generator, 8 the builtins, 9 the decoder -/
def W0 : World Nat L where
  none := 0
  true := 1
  false := 2
  isStr o := decide (10 ≤ o ∧ o < 20)
  isCell o := decide (50 ≤ o ∧ o < 60)
  text o := [Char.ofNat (o % 10)]
  typeName _ := cs "t"
  names c := if c = 301 then [11, 11] else [11, 12]
  kinds c := if c = 302 ∨ c = 303 then [0x20, 0x30] else if c = 304 ∨ c = 305 then [0x20, 0x80] else if c = 306 then [0x80, 0x20] else [0x20, 0x40]
  optimized c := decide (c ≠ 302 ∧ c ≠ 303 ∧ c ≠ 306)
  nfree c := if 304 ≤ c then 1 else 0
  copyFree c := decide (c = 304 ∨ c = 305)
  firstTraceable _ := 2
  stacksize _ := 3
  framesize _ := 15
  filename c := c + 100
  cname c := c + 200
  line c a := if a < 0 then 70 else if c = 303 then -1 else if c = 305 then 0 else 70 + a
  address _ := cs "0x1"
  prevs f := if f = 102 then [104, 101] else if f = 103 then [105, 104, 106] else []
  newDict s := (.ok 60, note 1 0 s)
  makeObject f s := if f = 100 then (.ok 207, note 2 f s) else (.error (.out 8), note 2 f s)
  opcodeTrace o b s := if o = 203 then (.error (.out 9), note 3 o s) else (.ok (), note 3 (if b then o else 0) s)
  audit o s := if o = 201 then (.error (.out 7), note 4 o s) else (.ok (), note 4 o s)
  repr o s := if o = 402 ∨ o = 18 then (.error (.out 6), note 5 o s) else (.ok (cs "r"), note 5 o s)
  str o s := (.ok (cs "s"), note 6 o s)
  clearGen g s := (.error (.out 5), note 7 g s)
  builtinsOf g s := if g = 45 then (.error (.out 4), note 8 g s) else (.ok 42, note 8 g s)
  decode b s := match b with | [] => (.error (.out 3), note 9 0 s) | b :: _ => (.ok b, note 9 b s)
def s0 : R where
  ifr f := match f with
    | 100 => ⟨0, 300, some 41, some 42, none, [some 21, some 50], some 2, 3, some [], none, 80, 1⟩
    | 101 => ⟨1, 301, some 41, some 42, none, [some 21, some 22], none, 5, some [], some 201, 81, 1⟩
    | 102 => ⟨2, 302, some 41, some 42, some 43, [some 21, none], some 2, 4, some [], some 202, 0, 0⟩
    | 103 => ⟨2, 303, some 41, some 42, some 43, [some 21, some 22], some 1, 6, some [], none, 0, 0⟩
    | 104 => ⟨3, 304, none, none, none, [some 21, none], some 2, -1, some [51], none, 0, 0⟩
    | 105 => ⟨2, 305, none, none, none, [some 21, none], some 2, 1, some [51], none, 0, 0⟩
    | _ => ⟨2, 306, none, none, none, [some 50, some 21], some 2, 3, some [51], none, 0, 0⟩
  objs o := match o with
    | 200 => ⟨100, some 203, none, true, false, 0, none, none, none⟩
    | 201 => ⟨101, none, some 30, true, true, 33, none, none, none⟩
    | 202 => ⟨102, none, some 30, true, false, -1, some 61, some 62, some 63⟩
    | 203 => ⟨103, none, none, false, true, -1, none, none, none⟩
    | 204 => ⟨104, none, none, true, false, 0, none, none, none⟩
    | o => ⟨o - 100, none, none, true, false, 0, none, none, none⟩
  cells c := if c = 50 then some 25 else if c = 51 then some 26 else none
  out := []
/-- What is compared of a state: the frames, their objects, three cells and the calls of the outside -/
structure Seen where
  ifr : List (IFr Nat)
  objs : List (FObj Nat)
  cells : List (Option Nat)
  out : L
  deriving DecidableEq
def st (s : R) : Seen := ⟨[100, 101, 102, 103, 104, 105, 106].map s.ifr, [200, 201, 202, 203, 204, 205, 206].map s.objs, [50, 51, 52].map s.cells, s.out⟩
deriving instance DecidableEq for Except
def obs {α : Type} (y : α × R) : α × Seen := (y.1, st y.2)
theorem differ {α : Type} {a b : α × R} (h : a = b) (n : obs a ≠ obs b) : False := n (congrArg obs h)
theorem differs {α : Type} {a b : α} (h : a = b) (n : a ≠ b) : False := n h

/-! ### _PyFrame_HasHiddenLocals(): a hidden name without a value counts; a plain one counts; never -/
theorem hasHidden_wrong1 : ¬Law { fns with hasHidden := fun W f s => (W.kinds (s.ifr f).code).any (· &&& 0x10 != 0) } := fun q => differs (hasHidden_det q W0 102 s0) (by decide +kernel)
theorem hasHidden_wrong2 : ¬Law { fns with hasHidden := fun W f s => (List.range (W.names (s.ifr f).code).length).any fun i => (getval_ W (s.ifr f) i s).isSome } := fun q => differs (hasHidden_det q W0 102 s0) (by decide +kernel)
theorem hasHidden_wrong3 : ¬Law { fns with hasHidden := fun _ _ _ => false } := fun q => differs (hasHidden_det q W0 103 s0) (by decide +kernel)

/-! ### frame_locals_get_impl(): always a proxy; a proxy only for optimized code; the dict is made and not kept; a new dict each time -/
theorem localsGet_wrong1 : ¬Law { fns with localsGet := fun _ o s => (.ok (.proxy o), s) } := fun q => differ (localsGet_det q W0 202 s0) (by decide +kernel)
theorem localsGet_wrong2 : ¬Law { fns with localsGet := fun W o s => if W.optimized (s.of o).code = false then dictOf_ W (s.objs o).frame s else (.ok (.proxy o), s) } := fun q => differ (localsGet_det q W0 203 s0) (by decide +kernel)
theorem localsGet_wrong3 : ¬Law { fns with localsGet := fun W o s => ((localsGet_ W o s).1, s) } := fun q => differ (localsGet_det q W0 206 s0) (by decide +kernel)
theorem localsGet_wrong4 : ¬Law { fns with localsGet := fun W o s => localsGet_ W o (s.onFrame (s.objs o).frame fun r => { r with locals := none }) } := fun q => differ (localsGet_det q W0 202 s0) (by decide +kernel)

/-! ### PyFrame_GetLocals(): always a proxy; a proxy only for optimized code; the dict is made and not kept; a new dict each time -/
theorem cLocals_wrong1 : ¬Law { fns with cLocals := fun _ o s => (.ok (.proxy o), s) } := fun q => differ (cLocals_det q W0 202 s0) (by decide +kernel)
theorem cLocals_wrong2 : ¬Law { fns with cLocals := fun W o s => if W.optimized (s.of o).code = false then dictOf_ W (s.objs o).frame s else (.ok (.proxy o), s) } := fun q => differ (cLocals_det q W0 203 s0) (by decide +kernel)
theorem cLocals_wrong3 : ¬Law { fns with cLocals := fun W o s => ((localsGet_ W o s).1, s) } := fun q => differ (cLocals_det q W0 206 s0) (by decide +kernel)
theorem cLocals_wrong4 : ¬Law { fns with cLocals := fun W o s => localsGet_ W o (s.onFrame (s.objs o).frame fun r => { r with locals := none }) } := fun q => differ (cLocals_det q W0 202 s0) (by decide +kernel)

/-! ### _PyFrame_GetLocals(): the frame object is not made; an error of it is lost; the hidden names are not looked at -/
theorem getLocals_wrong1 : ¬Law { fns with getLocals := fun W f s => if W.optimized (s.ifr f).code = false ∧ hasHidden_ W f s = false then dictOf_ W f s else (.ok (.proxy f), s) } := fun q => differ (getLocals_det q W0 100 s0) (by decide +kernel)
theorem getLocals_wrong2 : ¬Law { fns with getLocals := fun W f s => match getLocals_ W f s with | (.error _, s) => (.ok (.obj W.none), s) | y => y } := fun q => differ (getLocals_det q W0 104 s0) (by decide +kernel)
theorem getLocals_wrong3 : ¬Law { fns with getLocals := fun W f s => if W.optimized (s.ifr f).code = false then dictOf_ W f s else getLocals_ W f s } := fun q => differ (getLocals_det q W0 103 s0) (by decide +kernel)

/-! ### PyFrame_GetLineNumber(): f_lineno is not looked at; the line is not kept; a negative one is kept; -1 is taken as a line -/
theorem lineNumber_wrong1 : ¬Law { fns with lineNumber := fun W o s => (line_ W o s, s) } := fun q => differ (q.lineNumber W0 201 s0) (by decide +kernel)
theorem lineNumber_wrong2 : ¬Law { fns with lineNumber := fun W o s => ((lineNumber_ W o s).1, s) } := fun q => differ (q.lineNumber W0 202 s0) (by decide +kernel)
theorem lineNumber_wrong3 : ¬Law { fns with lineNumber := fun W o s => if (s.objs o).lineno = -1 then (line_ W o s, s.onObj o fun r => { r with lineno := line_ W o s }) else lineNumber_ W o s } := fun q => differ (q.lineNumber W0 203 s0) (by decide +kernel)
theorem lineNumber_wrong4 : ¬Law { fns with lineNumber := fun W o s => if (s.objs o).lineno ≠ 0 then ((s.objs o).lineno, s) else lineNumber_ W o s } := fun q => differ (q.lineNumber W0 202 s0) (by decide +kernel)

/-! ### f_lineno: the negative number itself; None for 0; the line of the instruction instead of the one that was set -/
theorem linenoGet_wrong1 : ¬Law { fns with linenoGet := fun W o s => match lineNumber_ W o s with | (n, s) => (some n, s) } := fun q => differ (q.linenoGet W0 203 s0) (by decide +kernel)
theorem linenoGet_wrong2 : ¬Law { fns with linenoGet := fun W o s => match lineNumber_ W o s with | (n, s) => (if n ≤ 0 then none else some n, s) } := fun q => differ (q.linenoGet W0 205 s0) (by decide +kernel)
theorem linenoGet_wrong3 : ¬Law { fns with linenoGet := fun W o s => (some (line_ W o s), s) } := fun q => differ (q.linenoGet W0 201 s0) (by decide +kernel)

/-! ### f_lasti: code units for bytes; -2 for -1; 0 for a frame that has not begun -/
theorem lastiGet_wrong1 : ¬Law { fns with lastiGet := fun o s => (s.of o).lasti } := fun q => differs (lastiGet_det q 200 s0) (by decide +kernel)
theorem lastiGet_wrong2 : ¬Law { fns with lastiGet := fun o s => (s.of o).lasti * 2 } := fun q => differs (lastiGet_det q 204 s0) (by decide +kernel)
theorem lastiGet_wrong3 : ¬Law { fns with lastiGet := fun o s => max 0 ((s.of o).lasti * 2) } := fun q => differs (lastiGet_det q 204 s0) (by decide +kernel)

/-! ### PyFrame_GetLasti(): code units for bytes; -2 for -1; 0 for a frame that has not begun -/
theorem getLasti_wrong1 : ¬Law { fns with getLasti := fun o s => (s.of o).lasti } := fun q => differs (getLasti_det q 200 s0) (by decide +kernel)
theorem getLasti_wrong2 : ¬Law { fns with getLasti := fun o s => (s.of o).lasti * 2 } := fun q => differs (getLasti_det q 204 s0) (by decide +kernel)
theorem getLasti_wrong3 : ¬Law { fns with getLasti := fun o s => max 0 ((s.of o).lasti * 2) } := fun q => differs (getLasti_det q 204 s0) (by decide +kernel)

/-! ### f_globals: the other dict; an object for NULL; None always -/
theorem globalsGet_wrong1 : ¬Law { fns with globalsGet := fun W o s => (s.of o).builtins.getD W.none } := fun q => differs (q.globalsGet W0 200 s0) (by decide +kernel)
theorem globalsGet_wrong2 : ¬Law { fns with globalsGet := fun _ o s => (s.of o).globals.getD o } := fun q => differs (q.globalsGet W0 204 s0) (by decide +kernel)
theorem globalsGet_wrong3 : ¬Law { fns with globalsGet := fun W _ _ => W.none } := fun q => differs (q.globalsGet W0 200 s0) (by decide +kernel)

/-! ### PyFrame_GetGlobals(): the other dict; an object for NULL; None always -/
theorem cGlobals_wrong1 : ¬Law { fns with cGlobals := fun W o s => (s.of o).builtins.getD W.none } := fun q => differs (q.cGlobals W0 200 s0) (by decide +kernel)
theorem cGlobals_wrong2 : ¬Law { fns with cGlobals := fun _ o s => (s.of o).globals.getD o } := fun q => differs (q.cGlobals W0 204 s0) (by decide +kernel)
theorem cGlobals_wrong3 : ¬Law { fns with cGlobals := fun W _ _ => W.none } := fun q => differs (q.cGlobals W0 200 s0) (by decide +kernel)

/-! ### f_builtins: the other dict; an object for NULL; None always -/
theorem builtinsGet_wrong1 : ¬Law { fns with builtinsGet := fun W o s => (s.of o).globals.getD W.none } := fun q => differs (q.builtinsGet W0 200 s0) (by decide +kernel)
theorem builtinsGet_wrong2 : ¬Law { fns with builtinsGet := fun _ o s => (s.of o).builtins.getD o } := fun q => differs (q.builtinsGet W0 204 s0) (by decide +kernel)
theorem builtinsGet_wrong3 : ¬Law { fns with builtinsGet := fun W _ _ => W.none } := fun q => differs (q.builtinsGet W0 200 s0) (by decide +kernel)

/-! ### PyFrame_GetBuiltins(): the other dict; an object for NULL; None always -/
theorem cBuiltins_wrong1 : ¬Law { fns with cBuiltins := fun W o s => (s.of o).globals.getD W.none } := fun q => differs (q.cBuiltins W0 200 s0) (by decide +kernel)
theorem cBuiltins_wrong2 : ¬Law { fns with cBuiltins := fun _ o s => (s.of o).builtins.getD o } := fun q => differs (q.cBuiltins W0 204 s0) (by decide +kernel)
theorem cBuiltins_wrong3 : ¬Law { fns with cBuiltins := fun W _ _ => W.none } := fun q => differs (q.cBuiltins W0 200 s0) (by decide +kernel)

/-! ### PyFrame_GetCode(), f_code: another object; no audit event; its exception is lost; only the event -/
theorem getCode_wrong1 : ¬Law { fns with getCode := fun o _ => o } := fun q => differs (q.getCode 200 s0) (by decide +kernel)
theorem getCode_wrong2 : ¬Law { fns with getCode := fun o s => (s.objs o).frame } := fun q => differs (q.getCode 200 s0) (by decide +kernel)
theorem getCode_wrong3 : ¬Law { fns with getCode := fun o s => (s.of o).gen } := fun q => differs (q.getCode 200 s0) (by decide +kernel)
theorem codeGet_wrong1 : ¬Law { fns with codeGet := fun _ o s => (.ok (s.of o).code, s) } := fun q => differ (q.codeGet W0 200 s0) (by decide +kernel)
theorem codeGet_wrong2 : ¬Law { fns with codeGet := fun W o s => match W.audit o s with | (_, s) => (.ok (s.of o).code, s) } := fun q => differ (q.codeGet W0 201 s0) (by decide +kernel)
theorem codeGet_wrong3 : ¬Law { fns with codeGet := fun W o s => match codeGet_ W o s with | (.ok _, s) => (.ok W.none, s) | y => y } := fun q => differ (q.codeGet W0 200 s0) (by decide +kernel)

/-! ### f_generator: the generator of every frame; None always; the frame -/
theorem generatorGet_wrong1 : ¬Law { fns with generatorGet := fun _ o s => (s.of o).gen } := fun q => differs (generatorGet_det q W0 200 s0) (by decide +kernel)
theorem generatorGet_wrong2 : ¬Law { fns with generatorGet := fun W _ _ => W.none } := fun q => differs (generatorGet_det q W0 201 s0) (by decide +kernel)
theorem generatorGet_wrong3 : ¬Law { fns with generatorGet := fun W o s => if (s.of o).owner = 1 then o else W.none } := fun q => differs (generatorGet_det q W0 201 s0) (by decide +kernel)

/-! ### PyFrame_GetGenerator(): the generator of every frame; None always; the frame -/
theorem cGenerator_wrong1 : ¬Law { fns with cGenerator := fun _ o s => (s.of o).gen } := fun q => differs (cGenerator_det q W0 200 s0) (by decide +kernel)
theorem cGenerator_wrong2 : ¬Law { fns with cGenerator := fun W _ _ => W.none } := fun q => differs (cGenerator_det q W0 201 s0) (by decide +kernel)
theorem cGenerator_wrong3 : ¬Law { fns with cGenerator := fun W o s => if (s.of o).owner = 1 then o else W.none } := fun q => differs (cGenerator_det q W0 201 s0) (by decide +kernel)

/-! ### PyFrame_GetBack(): f_back only; the next frame, shown or not; f_back is not looked at; the error of a new object is lost; None for NULL in f_back -/
theorem getBack_wrong1 : ¬Law { fns with getBack := fun _ o s => (.ok (s.objs o).back, s) } := fun q => differ (getBack_det q W0 202 s0) (by decide +kernel)
theorem getBack_wrong2 : ¬Law { fns with getBack := fun W o s => match (s.objs o).back, W.prevs (s.objs o).frame with | none, f :: _ => (match frameObject_ W f s with | (.ok b, s) => (.ok (some b), s) | (.error e, s) => (.error e, s)) | _, _ => getBack_ W o s } := fun q => differ (getBack_det q W0 202 s0) (by decide +kernel)
theorem getBack_wrong3 : ¬Law { fns with getBack := fun W o s => getBack_ W o (s.onObj o fun r => { r with back := none }) } := fun q => differ (getBack_det q W0 200 s0) (by decide +kernel)
theorem getBack_wrong4 : ¬Law { fns with getBack := fun W o s => match getBack_ W o s with | (.error _, s) => (.ok none, s) | y => y } := fun q => differ (getBack_det q W0 203 s0) (by decide +kernel)
theorem backGet_wrong1 : ¬Law { fns with backGet := fun W o s => (.ok ((s.objs o).back.getD W.none), s) } := fun q => differ (backGet_det q W0 202 s0) (by decide +kernel)
theorem backGet_wrong2 : ¬Law { fns with backGet := fun W o s => match backGet_ W o s with | (.error _, s) => (.ok W.none, s) | y => y } := fun q => differ (backGet_det q W0 203 s0) (by decide +kernel)
theorem backGet_wrong3 : ¬Law { fns with backGet := fun W o s => match getBack_ W o s with | (.ok none, s) => (.ok o, s) | _ => backGet_ W o s } := fun q => differ (backGet_det q W0 201 s0) (by decide +kernel)

/-! ### _PyFrame_IsEntryFrame(): the frame itself; no previous one is enough; any of the frames behind -/
theorem isEntry_wrong1 : ¬Law { fns with isEntry := fun _ o s => decide ((s.of o).owner = 3) } := fun q => differs (isEntry_det q W0 202 s0) (by decide +kernel)
theorem isEntry_wrong2 : ¬Law { fns with isEntry := fun W o _ => (W.prevs o).isEmpty } := fun q => differs (isEntry_det q W0 203 s0) (by decide +kernel)
theorem isEntry_wrong3 : ¬Law { fns with isEntry := fun W o s => (W.prevs (s.objs o).frame).any fun f => (s.ifr f).owner = 3 } := fun q => differs (isEntry_det q W0 203 s0) (by decide +kernel)
theorem isEntry_wrong4 : ¬Law { fns with isEntry := fun W o s => match W.prevs (s.objs o).frame with | [] => true | f :: _ => decide ((s.ifr f).owner = 3) } := fun q => differs (isEntry_det q W0 201 s0) (by decide +kernel)

/-! ### f_trace: NULL told as the frame; f_trace_opcodes told; None always. The setter: None is kept as an object; the opcode events are not asked for; they are asked for without f_trace_opcodes, also for the same function, also for None; the failure is lost -/
theorem traceGet_wrong1 : ¬Law { fns with traceGet := fun _ o s => (s.objs o).trace.getD o } := fun q => differs (q.traceGet W0 200 s0) (by decide +kernel)
theorem traceGet_wrong2 : ¬Law { fns with traceGet := fun W o s => opcodesGet_ W o s } := fun q => differs (q.traceGet W0 201 s0) (by decide +kernel)
theorem traceGet_wrong3 : ¬Law { fns with traceGet := fun W _ _ => W.none } := fun q => differs (q.traceGet W0 201 s0) (by decide +kernel)
theorem traceSet_wrong1 : ¬Law { fns with traceSet := fun _ o v s => (.ok (), s.onObj o fun r => { r with trace := v }) } := fun q => differ (traceSet_det q W0 201 s0 (some 0)) (by decide +kernel)
theorem traceSet_wrong2 : ¬Law { fns with traceSet := fun W o v s => (.ok (), s.onObj o fun r => { r with trace := if v = some W.none then none else v }) } := fun q => differ (traceSet_det q W0 201 s0 (some 31)) (by decide +kernel)
theorem traceSet_wrong3 : ¬Law { fns with traceSet := fun W o v s => match traceSet_ W o v s, v with | (.ok (), s'), some t => if t ≠ W.none ∧ (s.objs o).trace ≠ v then W.opcodeTrace o true s' else (.ok (), s') | y, _ => y } := fun q => differ (traceSet_det q W0 200 s0 (some 31)) (by decide +kernel)
theorem traceSet_wrong4 : ¬Law { fns with traceSet := fun W o v s => if (s.objs o).opcodes = true then W.opcodeTrace o true (s.onObj o fun r => { r with trace := if v = some W.none then none else v }) else traceSet_ W o v s } := fun q => differ (traceSet_det q W0 201 s0 (some 30)) (by decide +kernel)
theorem traceSet_wrong5 : ¬Law { fns with traceSet := fun W o v s => match traceSet_ W o v s with | (.error _, s) => (.ok (), s) | y => y } := fun q => differ (traceSet_det q W0 203 s0 (some 31)) (by decide +kernel)
theorem traceSet_wrong6 : ¬Law { fns with traceSet := fun W o v s => if (s.objs o).opcodes = true then W.opcodeTrace o true (s.onObj o fun r => { r with trace := if v = some W.none then none else v }) else traceSet_ W o v s } := fun q => differ (traceSet_det q W0 201 s0 none) (by decide +kernel)

/-! ### f_trace_opcodes: exchanged; True always; whether f_trace is set. The setter: the truth of any object; another text; True asks for the events without f_trace; False does not take them away; the field is not set -/
theorem opcodesGet_wrong1 : ¬Law { fns with opcodesGet := fun W o s => if (s.objs o).opcodes = true then W.false else W.true } := fun q => differs (opcodesGet_det q W0 201 s0) (by decide +kernel)
theorem opcodesGet_wrong2 : ¬Law { fns with opcodesGet := fun W _ _ => W.true } := fun q => differs (opcodesGet_det q W0 200 s0) (by decide +kernel)
theorem opcodesGet_wrong3 : ¬Law { fns with opcodesGet := fun W o s => if (s.objs o).trace = none then W.false else W.true } := fun q => differs (opcodesGet_det q W0 202 s0) (by decide +kernel)
theorem opcodesSet_wrong1 : ¬Law { fns with opcodesSet := fun W o v s => if ¬(v = W.true ∨ v = W.false) then opcodesSet_ W o W.true s else opcodesSet_ W o v s } := fun q => differ (opcodesSet_det q W0 200 s0 31 (by decide)) (by decide +kernel)
theorem opcodesSet_wrong2 : ¬Law { fns with opcodesSet := fun W o v s => if ¬(v = W.true ∨ v = W.false) then fail "TypeError" "f_trace_opcodes must be bool" s else opcodesSet_ W o v s } := fun q => differ (opcodesSet_det q W0 200 s0 31 (by decide)) (by decide +kernel)
theorem opcodesSet_wrong3 : ¬Law { fns with opcodesSet := fun W o v s => if v = W.true then W.opcodeTrace o true (s.onObj o fun r => { r with opcodes := true }) else opcodesSet_ W o v s } := fun q => differ (opcodesSet_det q W0 200 s0 1 (by decide)) (by decide +kernel)
theorem opcodesSet_wrong4 : ¬Law { fns with opcodesSet := fun W o v s => if v = W.false then (.ok (), s.onObj o fun r => { r with opcodes := false }) else opcodesSet_ W o v s } := fun q => differ (opcodesSet_det q W0 201 s0 2 (by decide)) (by decide +kernel)
theorem opcodesSet_wrong5 : ¬Law { fns with opcodesSet := fun W o v s => match opcodesSet_ W o v s with | (r, s') => (r, s'.onObj o fun r => { r with opcodes := (s.objs o).opcodes }) } := fun q => differ (opcodesSet_det q W0 200 s0 1 (by decide)) (by decide +kernel)

/-! ### frame_is_suspended(): without a look at the owner; only for yield; also before the start; also behind the end -/
theorem isSuspended_wrong1 : ¬Law { fns with isSuspended := fun o s => decide ((s.of o).gstate ≥ 1 ∧ (s.of o).gstate ≤ 3) } := fun q => differs (isSuspended_det q 200 s0) (by decide +kernel)
theorem isSuspended_wrong2 : ¬Law { fns with isSuspended := fun o s => decide ((s.of o).owner = 1 ∧ (s.of o).gstate = 1) } := fun q => differs (isSuspended_det q 201 (s0.onFrame 101 fun r => { r with gstate := 2 })) (by decide +kernel)
theorem isSuspended_wrong3 : ¬Law { fns with isSuspended := fun o s => decide ((s.of o).owner = 1 ∧ (s.of o).gstate ≤ 3) } := fun q => differs (isSuspended_det q 201 (s0.onFrame 101 fun r => { r with gstate := 0 })) (by decide +kernel)
theorem isSuspended_wrong4 : ¬Law { fns with isSuspended := fun o s => decide ((s.of o).owner = 1 ∧ (s.of o).gstate ≠ 0 ∧ (s.of o).gstate ≠ 4) } := fun q => differs (isSuspended_det q 201 (s0.onFrame 101 fun r => { r with gstate := 5 })) (by decide +kernel)

/-! ### frame_tp_clear(): f_trace stays; the variables stay; stackpointer stays; f_locals stays; also what stands above stackpointer; f_lineno and f_back are changed -/
theorem tpClear_wrong1 : ¬Law { fns with tpClear := fun o s => (tpClear_ o s).onObj o fun r => { r with trace := (s.objs o).trace } } := fun q => differ (congrArg (Prod.mk ()) (tpClear_det q 202 s0)) (by decide +kernel)
theorem tpClear_wrong2 : ¬Law { fns with tpClear := fun o s => (tpClear_ o s).onFrame (s.objs o).frame fun r => { r with fast := (s.of o).fast } } := fun q => differ (congrArg (Prod.mk ()) (tpClear_det q 202 s0)) (by decide +kernel)
theorem tpClear_wrong3 : ¬Law { fns with tpClear := fun o s => (tpClear_ o s).onFrame (s.objs o).frame fun r => { r with sp := (s.of o).sp } } := fun q => differ (congrArg (Prod.mk ()) (tpClear_det q 202 s0)) (by decide +kernel)
theorem tpClear_wrong4 : ¬Law { fns with tpClear := fun o s => (tpClear_ o s).onFrame (s.objs o).frame fun r => { r with locals := (s.of o).locals } } := fun q => differ (congrArg (Prod.mk ()) (tpClear_det q 202 s0)) (by decide +kernel)
theorem tpClear_wrong5 : ¬Law { fns with tpClear := fun o s => (tpClear_ o s).onFrame (s.objs o).frame fun r => { r with fast := r.fast.map fun _ => none } } := fun q => differ (congrArg (Prod.mk ()) (tpClear_det q 203 s0)) (by decide +kernel)
theorem tpClear_wrong6 : ¬Law { fns with tpClear := fun o s => (tpClear_ o s).onObj o fun r => { r with lineno := 0, back := none } } := fun q => differ (congrArg (Prod.mk ()) (tpClear_det q 202 s0)) (by decide +kernel)

/-! ### frame.clear(): an executing frame is cleared; the text of the generator that is suspended; a suspended generator is closed; a frame that ended is refused; the exception of the callee is lost; nothing is done for a frame that owns itself -/
theorem clear_wrong1 : ¬Law { fns with clear := fun W o s => if (s.of o).owner = 0 then (.ok W.none, tpClear_ o s) else clear_ W o s } := fun q => differ (clear_det q W0 200 s0 (by decide)) (by decide +kernel)
theorem clear_wrong2 : ¬Law { fns with clear := fun W o s => match clear_ W o s with | (.error (.msg c _), s) => fail c "cannot clear a suspended frame" s | y => y } := fun q => differ (clear_det q W0 201 s0 (by decide)) (by decide +kernel)
theorem clear_wrong3 : ¬Law { fns with clear := fun W o s => if (s.of o).owner = 1 then (match W.clearGen (s.of o).gen s with | (.error e, s) => (.error e, s) | (.ok (), s) => (.ok W.none, s)) else clear_ W o s } := fun q => differ (clear_det q W0 201 s0 (by decide)) (by decide +kernel)
theorem clear_wrong4 : ¬Law { fns with clear := fun W o s => if (s.of o).owner = 1 ∧ (s.of o).gstate = 5 then fail "RuntimeError" "cannot clear an executing frame" s else clear_ W o s } := fun q => differ (clear_det q W0 201 (s0.onFrame 101 fun r => { r with gstate := 5 }) (by decide)) (by decide +kernel)
theorem clear_wrong5 : ¬Law { fns with clear := fun W o s => match clear_ W o s with | (.error (.out _), s) => (.ok W.none, s) | y => y } := fun q => differ (clear_det q W0 201 (s0.onFrame 101 fun r => { r with gstate := 0 }) (by decide)) (by decide +kernel)
theorem clear_wrong6 : ¬Law { fns with clear := fun W o s => if (s.of o).owner = 2 then (.ok W.none, s) else clear_ W o s } := fun q => differ (clear_det q W0 202 s0 (by decide)) (by decide +kernel)

/-! ### __sizeof__(): without the head; without the specials; bytes for words -/
theorem sizeof_wrong1 : ¬Law { fns with sizeof := fun W o s => 8 * (W.framesize (s.of o).code : Int) } := fun q => differs (q.sizeof W0 200 s0) (by decide +kernel)
theorem sizeof_wrong2 : ¬Law { fns with sizeof := fun W o s => 72 + 80 + 8 * (W.framesize (s.of o).code : Int) } := fun q => differs (q.sizeof W0 200 s0) (by decide +kernel)
theorem sizeof_wrong3 : ¬Law { fns with sizeof := fun W o s => 72 + (W.framesize (s.of o).code : Int) } := fun q => differs (q.sizeof W0 200 s0) (by decide +kernel)

/-! ### repr(): the first line of the code; the name first; str() of the file name; an exception of it is lost; None for -1 -/
theorem repr_wrong1 : ¬Law { fns with repr := fun W o s => repr_ { W with line := fun c _ => W.line c (-1) } o s } := fun q => differ (q.repr W0 200 s0) (by decide +kernel)
theorem repr_wrong2 : ¬Law { fns with repr := fun W o s => match W.str (W.cname (s.of o).code) s with | (.error e, s) => (.error e, s) | (.ok _, s) => repr_ W o s } := fun q => differ (q.repr W0 200 s0) (by decide +kernel)
theorem repr_wrong3 : ¬Law { fns with repr := fun W o s => repr_ { W with repr := W.str } o s } := fun q => differ (q.repr W0 200 s0) (by decide +kernel)
theorem repr_wrong4 : ¬Law { fns with repr := fun W o s => match repr_ W o s with | (.error _, s) => (.ok (cs "<frame>"), s) | y => y } := fun q => differ (q.repr W0 202 s0) (by decide +kernel)
theorem repr_wrong5 : ¬Law { fns with repr := fun W o s => repr_ W o (s.onObj o fun r => { r with lineno := 0 }) } := fun q => differ (q.repr W0 201 s0) (by decide +kernel)

/-! ### _PyFrame_New_NoTrack(): f_trace_lines is off; f_trace_opcodes is on; f_lineno -1; no room for the stack -/
theorem newNoTrack_wrong1 : ¬Law { fns with newNoTrack := fun W c d => ((newNoTrack_ W c d).1, { (newNoTrack_ W c d).2 with lines := false }) } := fun q => differs (q.newNoTrack W0 300 100) (by decide +kernel)
theorem newNoTrack_wrong2 : ¬Law { fns with newNoTrack := fun W c d => ((newNoTrack_ W c d).1, { (newNoTrack_ W c d).2 with opcodes := true }) } := fun q => differs (q.newNoTrack W0 300 100) (by decide +kernel)
theorem newNoTrack_wrong3 : ¬Law { fns with newNoTrack := fun W c d => ((newNoTrack_ W c d).1, { (newNoTrack_ W c d).2 with lineno := -1 }) } := fun q => differs (q.newNoTrack W0 300 100) (by decide +kernel)
theorem newNoTrack_wrong4 : ¬Law { fns with newNoTrack := fun W c d => ((W.names c).length, (newNoTrack_ W c d).2) } := fun q => differs (q.newNoTrack W0 300 100) (by decide +kernel)

/-! ### init_frame(): the locals are left out; globals and builtins exchanged; the frame begins behind the first instruction; stackpointer at the first variable -/
theorem initFrame_wrong1 : ¬Law { fns with initFrame := fun W c g b _ => initFrame_ W c g b none } := fun q => differs (q.initFrame W0 300 41 42 (some 43)) (by decide +kernel)
theorem initFrame_wrong2 : ¬Law { fns with initFrame := fun W c g b l => initFrame_ W c b g l } := fun q => differs (q.initFrame W0 300 41 42 (some 43)) (by decide +kernel)
theorem initFrame_wrong3 : ¬Law { fns with initFrame := fun W c g b l => { initFrame_ W c g b l with lasti := 1 } } := fun q => differs (q.initFrame W0 300 41 42 (some 43)) (by decide +kernel)
theorem initFrame_wrong4 : ¬Law { fns with initFrame := fun W c g b l => { initFrame_ W c g b l with sp := some 0 } } := fun q => differs (q.initFrame W0 300 41 42 (some 43)) (by decide +kernel)

/-! ### PyFrame_New(): the frame is not complete; a thread owns it; the exception of the builtins is lost; the locals are left out -/
theorem new_wrong1 : ¬Law { fns with new := fun W c g l d s => match new_ W c g l d s with | (.ok (f, r), s) => (.ok (f, { r with lasti := 0 }), s) | y => y } := fun q => differ (q.new W0 300 41 (some 43) 100 s0) (by decide +kernel)
theorem new_wrong2 : ¬Law { fns with new := fun W c g l d s => match new_ W c g l d s with | (.ok (f, r), s) => (.ok (f, { r with owner := 0 }), s) | y => y } := fun q => differ (q.new W0 300 41 (some 43) 100 s0) (by decide +kernel)
theorem new_wrong3 : ¬Law { fns with new := fun W c g l d s => match new_ W c g l d s with | (.error _, s) => (.ok ((newNoTrack_ W c d).2, initFrame_ W c g W.none l), s) | y => y } := fun q => differ (q.new W0 300 45 (some 43) 100 s0) (by decide +kernel)
theorem new_wrong4 : ¬Law { fns with new := fun W c g _ d s => new_ W c g none d s } := fun q => differ (q.new W0 300 41 (some 43) 100 s0) (by decide +kernel)

/-! ### frame_init_get_vars(): not done; done also behind the first instruction; the cells to the first places; the instruction pointer stays -/
theorem initVars_wrong1 : ¬Law { fns with initVars := fun _ _ s => s } := fun q => differ (congrArg (Prod.mk ()) (initVars_det q W0 104 s0)) (by decide +kernel)
theorem initVars_wrong2 : ¬Law { fns with initVars := fun W f s => initVars_ W f (s.onFrame f fun r => { r with lasti := -1 }) } := fun q => differ (congrArg (Prod.mk ()) (initVars_det q W0 105 s0)) (by decide +kernel)
theorem initVars_wrong3 : ¬Law { fns with initVars := fun W f s => initVars_ { W with nfree := fun c => (W.names c).length } f s } := fun q => differ (congrArg (Prod.mk ()) (initVars_det q W0 104 s0)) (by decide +kernel)
theorem initVars_wrong4 : ¬Law { fns with initVars := fun W f s => (initVars_ W f s).onFrame f fun r => { r with lasti := (s.ifr f).lasti } } := fun q => differ (congrArg (Prod.mk ()) (initVars_det q W0 104 s0)) (by decide +kernel)

/-! ### frame_get_var(): stackpointer is not looked at; the cell itself; a free variable of a class body; NULL for stackpointer hides all -/
theorem getVar_wrong1 : ¬Law { fns with getVar := fun W f i s => getVar_ W f i (s.onFrame f fun r => { r with sp := none }) } := fun q => differs (getVar_det q W0 103 s0 1) (by decide +kernel)
theorem getVar_wrong2 : ¬Law { fns with getVar := fun W f i s => (getVar_ W f i s).map fun _ => (s.ifr f).fast.getD i none } := fun q => differs (getVar_det q W0 100 s0 1) (by decide +kernel)
theorem getVar_wrong3 : ¬Law { fns with getVar := fun W f i s => getVar_ { W with optimized := fun _ => true } f i s } := fun q => differs (getVar_det q W0 106 s0 0) (by decide +kernel)
theorem getVar_wrong4 : ¬Law { fns with getVar := fun W f i s => if (s.ifr f).sp = none then some none else getVar_ W f i s } := fun q => differs (getVar_det q W0 101 s0 0) (by decide +kernel)

/-! ### PyFrame_GetVar(): no check of the type; None for a missing one; the free variables are not filled in; the last of two equal names; a KeyError; the exception of repr() is lost -/
theorem getVarNamed_wrong1 : ¬Law { fns with getVarNamed := fun W o n s => getVarNamed_ { W with isStr := fun _ => true } o n s } := fun q => differ (getVarNamed_det q W0 200 s0 7) (by decide +kernel)
theorem getVarNamed_wrong2 : ¬Law { fns with getVarNamed := fun W o n s => match getVarNamed_ W o n s with | (.error _, s) => (.ok W.none, s) | y => y } := fun q => differ (getVarNamed_det q W0 200 s0 19) (by decide +kernel)
theorem getVarNamed_wrong3 : ¬Law { fns with getVarNamed := fun W o n s => getVarNamed_ { W with copyFree := fun _ => false } o n s } := fun q => differ (getVarNamed_det q W0 204 s0 12) (by decide +kernel)
theorem getVarNamed_wrong4 : ¬Law { fns with getVarNamed := fun W o n s => if W.isStr n = false then getVarNamed_ W o n s else let s := initVars_ W (s.objs o).frame s; varLoop_ W (s.objs o).frame n s (W.names (s.of o).code).zipIdx.reverse } := fun q => differ (getVarNamed_det q W0 201 s0 11) (by decide +kernel)
theorem getVarNamed_wrong5 : ¬Law { fns with getVarNamed := fun W o n s => match getVarNamed_ W o n s with | (.error (.msg "NameError" t), s) => (.error (.msg "KeyError" t), s) | y => y } := fun q => differ (getVarNamed_det q W0 200 s0 19) (by decide +kernel)
theorem getVarNamed_wrong6 : ¬Law { fns with getVarNamed := fun W o n s => match getVarNamed_ W o n s with | (.error (.out _), s) => missing_ { W with repr := W.str } n s | y => y } := fun q => differ (getVarNamed_det q W0 200 s0 18) (by decide +kernel)

/-! ### PyFrame_GetVarString(): the exception of the decoder is lost; None for a missing one; always the first variable -/
theorem getVarString_wrong1 : ¬Law { fns with getVarString := fun W o b s => match W.decode b s with | (.error _, s) => (.ok W.none, s) | _ => getVarString_ W o b s } := fun q => differ (getVarString_det q W0 200 s0 []) (by decide +kernel)
theorem getVarString_wrong2 : ¬Law { fns with getVarString := fun W o b s => match getVarString_ W o b s with | (.error (.msg _ _), s) => (.ok W.none, s) | y => y } := fun q => differ (getVarString_det q W0 200 s0 [19]) (by decide +kernel)
theorem getVarString_wrong3 : ¬Law { fns with getVarString := fun W o _ s => getVarNamed_ W o ((W.names (s.of o).code).getD 0 W.none) s } := fun q => differ (getVarString_det q W0 200 s0 [12]) (by decide +kernel)

/-! ### PyFrame_FastToLocalsWithError(), PyFrame_FastToLocals(), PyFrame_LocalsToFast(): -1; 1; a dict is made, as before 3.13; the variables are taken away -/
theorem fastToLocalsWithError_wrong1 : ¬Law { fns with fastToLocalsWithError := fun _ s => (-1, s) } := fun q => differ (q.fastToLocalsWithError 200 s0) (by decide +kernel)
theorem fastToLocalsWithError_wrong2 : ¬Law { fns with fastToLocalsWithError := fun _ s => (1, s) } := fun q => differ (q.fastToLocalsWithError 200 s0) (by decide +kernel)
theorem fastToLocalsWithError_wrong3 : ¬Law { fns with fastToLocalsWithError := fun o s => (0, { s with ifr := fun f => { s.ifr f with locals := some o } }) } := fun q => differ (q.fastToLocalsWithError 200 s0) (by decide +kernel)
theorem fastToLocalsWithError_wrong4 : ¬Law { fns with fastToLocalsWithError := fun _ s => (0, { s with ifr := fun f => { s.ifr f with fast := [] } }) } := fun q => differ (q.fastToLocalsWithError 200 s0) (by decide +kernel)
theorem fastToLocals_wrong1 : ¬Law { fns with fastToLocals := fun _ s => ((), { s with cells := fun _ => none }) } := fun q => differ (q.fastToLocals 200 s0) (by decide +kernel)
theorem fastToLocals_wrong2 : ¬Law { fns with fastToLocals := fun o s => ((), { s with ifr := fun f => { s.ifr f with locals := some o } }) } := fun q => differ (q.fastToLocals 200 s0) (by decide +kernel)
theorem fastToLocals_wrong3 : ¬Law { fns with fastToLocals := fun _ s => ((), { s with ifr := fun f => { s.ifr f with fast := [] } }) } := fun q => differ (q.fastToLocals 200 s0) (by decide +kernel)
theorem localsToFast_wrong1 : ¬Law { fns with localsToFast := fun _ _ s => ((), { s with cells := fun _ => none }) } := fun q => differ (q.localsToFast 200 1 s0) (by decide +kernel)
theorem localsToFast_wrong2 : ¬Law { fns with localsToFast := fun o _ s => ((), { s with ifr := fun f => { s.ifr f with locals := some o } }) } := fun q => differ (q.localsToFast 200 1 s0) (by decide +kernel)
theorem localsToFast_wrong3 : ¬Law { fns with localsToFast := fun _ _ s => ((), { s with ifr := fun f => { s.ifr f with fast := [] } }) } := fun q => differ (q.localsToFast 200 1 s0) (by decide +kernel)

/-! ### explain_incompatible_stack(): one text for all; the kind of the lowest entry; the text of Except for Lasti -/
theorem explain_wrong1 : ¬Law { fns with explain := fun _ => some "incompatible stacks" } := fun q => differs (explain_det q (to := 2) (by decide) (by decide)) (by decide +kernel)
theorem explain_wrong2 : ¬Law { fns with explain := fun to => if to < 8 then explain_ to else explain_ (to / 8) } := fun q => differs (explain_det q (to := 8 * 3 + 1) (by decide) (by decide)) (by decide +kernel)
theorem explain_wrong3 : ¬Law { fns with explain := fun to => if to % 8 = 5 then explain_ 2 else explain_ to } := fun q => differs (explain_det q (to := 8 * 3 + 5) (by decide) (by decide)) (by decide +kernel)
theorem explain_wrong4 : ¬Law { fns with explain := fun to => if to < 0 then some "stack is too deep to analyze" else explain_ to } := fun q => differs (q.explain 0).2.1 (by decide +kernel)

/-! ### The ordinary use -/
/-- Behind clear() a frame that has ended shows none of its variables, and its f_locals is empty. -/
theorem cleared {O S : Type} [DecidableEq O] (W : World O S) (o : O) (s : St O S) (h : (s.of o).owner = 2) (i : Nat) : ∃ s', clear_ W o s = (.ok W.none, s') ∧ found W (s'.of o) i s' = none := by
  refine ⟨tpClear_ o s, (law.clear W o s).2.2 (by rw [h]; decide) (by rw [h]; decide), ?_⟩
  obtain ⟨l, e, _, _⟩ := law.tpClear o s
  have e : tpClear_ o s = _ := e
  rw [e]; unfold found; simp [St.of, St.onFrame, St.onObj]
end PyLean.CoreLibs.Frm.Wrong
