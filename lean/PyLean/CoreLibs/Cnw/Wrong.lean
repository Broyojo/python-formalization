import PyLean.CoreLibs.Cnw.Whole

/-! Functions that the laws of Cnw refuse, each with one change: one call in a small world shows another answer than the law leaves. -/

namespace PyLean.CoreLibs.Cnw.Wrong
open PyLean.CoreLibs.Flp (T cs)
open PyLean.CoreLibs.Cwx (Err)
open PyLean.CoreLibs.Cmk (Unit2 unitsOf Con Code St)

deriving instance DecidableEq for Except
set_option synthInstance.maxSize 2000
set_option synthInstance.maxHeartbeats 400000
/-- The rest of the state: a number, where 90 refuses memory and 80 is an audit hook that raises; what the audit hooks got; what _PyCode_New() got, with the names and the kinds. -/
abbrev X := Nat × List (Arg Nat) × Option (Con (Option Nat) × List (Option Nat) × List Nat)
/-- The tuples; each other object holds nothing. 12 is a name that is the same as 2; 98 is no str, and the constructor W0.new answers with the exception that is set then, as the real one does with a frozenset among the constants. -/
def T0 (o : Nat) : List Nat := if o = 14 then [1, 98, 3] else if o = 10 then [1, 2, 3] else if o = 11 then [5, 12] else if o = 12 then [4] else if o = 32 then [1, 2, 3] else if o = 64 then [5, 12] else if o = 128 then [4] else []
def W0 : World Nat X where
  isTuple o := o % 2 = 0 ∨ o = 11 ∨ o = 111
  isBytes o := 30 ≤ o
  caches n := if n = 128 then 1 else 0
  same a b := a % 10 = b % 10
  unlike a b := if a = 98 ∨ b = 98 then some ("TypeError", cs "x") else none
  newTuple _ x := (if x.1 = 90 then none else some 50, x)
  newBytes _ x := (some 60, x)
  cutTuple _ _ _ x := (.ok 51, x)
  cutBytes _ _ _ x := (.ok 61, x)
  validate _ c _ := if c.stacksize = 7 then .error ("ValueError", cs "x") else .ok ()
  new exc c s := if let some e := exc then some (.error e, s) else some (.ok 70, { s with out := (s.out.1, s.out.2.1, some (c, (c.lnames.map s.tup).getD [], (c.lkinds.map s.byt).getD [])) })
  audit _ l s := (if s.out.1 = 80 then .error ("E", []) else .ok (), { s with out := (s.out.1, l, s.out.2.2) })
  copy t s := (.ok (t + 100), { s with tup := Cln.put s.tup (t + 100) (s.tup t) })
  getCode _ s := (.ok 33, s)
  localNames _ k _ s := (.ok k, s)
def s0 (n : Nat) : St Nat X where
  tup o := (T0 o).map some
  byt o := if o = 30 then [128, 0, 9, 9, 84, 1] else if o = 31 then [67, 1, 84, 0] else []
  code _ := none
  version := 1
  out := (n, [], none)
theorem full (n : Nat) : ∀ o, W0.isTuple o = true → ∃ l : List Nat, (s0 n).tup o = l.map some := fun o _ => ⟨T0 o, rfl⟩
/-- def f(a1, a2, a3): with the cells 5 and 2 and the free name 4, as in a class body: not optimized -/
def a0 : Args Nat := ⟨2, 1, 1, 3, 4, 2, some 30, some 20, some 22, some 10, some 12, some 11, some 24, some 25, some 26, 9, some 40, some 41⟩
def co0 : Code Nat := ⟨20, 22, 41, 2, 2, 1, 1, 4, 9, 5, 19, 3, 2, 1, 1, 42, 43, 24, 25, 26, 40, true, 0, []⟩
def seen (r : Option (Except Err Nat × St Nat X)) : Option (Except Err Nat × X) := r.map fun r => (r.1, r.2.out)
/-- a2 is a cell and hidden, 5 is a cell of its own, and 4 is free. -/
theorem pos_use : seen (pos_ W0 [] a0 (s0 1)) = some (.ok 70, 1, [], some (⟨some 24, some 25, some 26, 2, some 30, 9, some 40, some 20, some 22, some 51, some 61, 2, 1, 1, 4, some 41⟩, [some 1, some 2, some 3, some 5, some 4], [32, 112, 32, 64, 128])) := by decide +kernel

/-! ### PyUnstable_Code_NewWithPosOnlyArgs(): a cell that is a variable has two places; no kind is hidden; a free name is a cell; co_nlocals is not compared; no memory without an error; the ValueError of LOAD_FAST_AND_CLEAR with another text; a tuple that is NULL passes as an empty one -/
theorem pos_wrong1 : ¬Law { fns with pos := fun W => pos_ { W with same := fun _ _ => false } } := fun q => absurd (congrArg seen (pos_det q W0 [] a0 (s0 1) (full 1))) (by decide +kernel)
theorem pos_wrong2 : ¬Law { fns with pos := fun W f a => pos_ { W with new := fun e c => W.new e { c with flags := a.flags }} f { a with flags := a.flags + (1 - a.flags % 2) } } := fun q => absurd (congrArg seen (pos_det q W0 [] a0 (s0 1) (full 1))) (by decide +kernel)
theorem pos_wrong3 : ¬Law { fns with pos := fun W => pos_ { W with new := fun e c s => W.new e c { s with byt := fun o => (s.byt o).map fun k => if k = 128 then 64 else k } } } := fun q => absurd (congrArg seen (pos_det q W0 [] a0 (s0 1) (full 1))) (by decide +kernel)
theorem pos_wrong4 : ¬Law { fns with pos := fun W f a s => pos_ W f { a with nlocals := (items s a.varnames).length } s } := fun q => absurd (congrArg seen (pos_det q W0 [] { a0 with nlocals := 2 } (s0 1) (full 1))) (by decide +kernel)
theorem pos_wrong5 : ¬Law { fns with pos := fun W f a s => (pos_ W f a s).map fun r => (match r.1 with | .error _ => .error ("", []) | r => r, r.2) } := fun q => absurd (congrArg seen (pos_det q W0 [] a0 (s0 90) (full 90))) (by decide +kernel)
theorem pos_wrong6 : ¬Law { fns with pos := fun W f a s => (pos_ W f a s).map fun r => (match r.1 with | .error ("ValueError", _) => .error ("ValueError", cs "code: LOAD_FAST_AND_CLEAR oparg 0 out of range") | r => r, r.2) } := fun q => absurd (congrArg seen (pos_det q W0 [] { a0 with code := some 31 } (s0 1) (full 1))) (by decide +kernel)
theorem pos_wrong7 : ¬Law { fns with pos := fun W f a => pos_ W f { a with cellvars := a.cellvars.orElse fun _ => a.varnames } } := fun q => absurd (congrArg seen (pos_det q W0 [] { a0 with cellvars := none } (s0 1) (full 1))) (by decide +kernel)

/-- A variable that is no str: the TypeError of its comparison with a cell stays, and comes out of this call. -/
theorem pos_use2 : (seen (pos_ W0 [] { a0 with varnames := some 14, flags := 1 } (s0 1))).map (·.1) = some (.error ("TypeError", cs "x")) := by decide +kernel
/-! No TypeError is set for a name that is no str; it is dropped before the code object is made -/
theorem pos_wrong8 : ¬Law { fns with pos := fun W => pos_ { W with unlike := fun _ _ => none } } := fun q => absurd (congrArg seen (pos_det q W0 [] { a0 with varnames := some 14, flags := 1 } (s0 1) (full 1))) (by decide +kernel)
theorem pos_wrong9 : ¬Law { fns with pos := fun W => pos_ { W with new := fun _ => W.new none } } := fun q => absurd (congrArg seen (pos_det q W0 [] { a0 with varnames := some 14, flags := 1 } (s0 1) (full 1))) (by decide +kernel)

/-! ### PyUnstable_Code_New(): posonlyargcount is taken over; each argument is one by position only; no keyword-only ones -/
theorem plain_wrong1 : ¬Law { fns with plain := fun W => pos_ W } := fun q => absurd (congrArg seen (plain_det q W0 rfl [] a0 (s0 1))) (by decide +kernel)
theorem plain_wrong2 : ¬Law { fns with plain := fun W f a => pos_ W f { a with posonly := a.argcount } } := fun q => absurd (congrArg seen (plain_det q W0 rfl [] a0 (s0 1))) (by decide +kernel)
theorem plain_wrong3 : ¬Law { fns with plain := fun W f a => pos_ W f { a with posonly := 0, kwonly := 0 } } := fun q => absurd (congrArg seen (plain_det q W0 rfl [] a0 (s0 1))) (by decide +kernel)

/-! ### code.__new__(): no audit event; the event without the flags; nlocals is not checked; another text; free names and cells exchanged; the names are not copied; cells that are left out are the free names -/
theorem init_wrong1 : ¬Law { fns with init := fun W => init_ { W with audit := fun _ _ s => (.ok (), s) } } := fun q => absurd (congrArg seen (init_det q W0 rfl [] a0 (s0 1) rfl rfl)) (by decide +kernel)
theorem init_wrong2 : ¬Law { fns with init := fun W => init_ { W with audit := fun e l => W.audit e (l.take 8) } } := fun q => absurd (congrArg seen (init_det q W0 rfl [] a0 (s0 1) rfl rfl)) (by decide +kernel)
theorem init_wrong3 : ¬Law { fns with init := fun W f a => init_ W f { a with nlocals := max 0 a.nlocals } } := fun q => absurd (congrArg seen (init_det q W0 rfl [] { a0 with nlocals := -1 } (s0 1) rfl rfl)) (by decide +kernel)
theorem init_wrong4 : ¬Law { fns with init := fun W f a s => (init_ W f a s).map fun r => (match r.1 with | .error ("ValueError", _) => .error ("ValueError", cs "code: co_argcount must not be negative") | r => r, r.2) } := fun q => absurd (congrArg seen (init_det q W0 rfl [] { a0 with argcount := -1 } (s0 1) rfl rfl)) (by decide +kernel)
theorem init_wrong5 : ¬Law { fns with init := fun W f a => init_ W f { a with freevars := a.cellvars, cellvars := a.freevars } } := fun q => absurd (congrArg seen (init_det q W0 rfl [] a0 (s0 1) rfl rfl)) (by decide +kernel)
theorem init_wrong6 : ¬Law { fns with init := fun W => init_ { W with copy := fun t s => (.ok t, s) } } := fun q => absurd (congrArg seen (init_det q W0 rfl [] a0 (s0 1) rfl rfl)) (by decide +kernel)
theorem init_wrong7 : ¬Law { fns with init := fun W f a => init_ W f { a with cellvars := a.cellvars.orElse fun _ => a.freevars } } := fun q => absurd (congrArg seen (init_det q W0 rfl [] { a0 with cellvars := none } (s0 1) rfl rfl)) (by decide +kernel)

/-! ### code.replace(): argcount that is left out is 0; the line is not checked; the text without `co_`; the cells of before are the free names; no audit event; qualname follows a new name; the old consts although new ones are given; the code is looked up although new code is given -/
def c0 : Changes Nat := { stacksize := some 3 }
theorem replace_wrong1 : ¬Law { fns with replace := fun W f self co c => replace_ W f self co { c with argcount := some (c.argcount.getD 0) } } := fun q => absurd (congrArg seen (replace_det q W0 rfl [] 7 co0 c0 (s0 1))) (by decide +kernel)
theorem replace_wrong2 : ¬Law { fns with replace := fun W f self co c => replace_ W f self co { c with firstlineno := c.firstlineno.map fun n => max 0 n } } := fun q => absurd (congrArg seen (replace_det q W0 rfl [] 7 co0 { firstlineno := some (-1) } (s0 1))) (by decide +kernel)
theorem replace_wrong3 : ¬Law { fns with replace := fun W f self co c s => (replace_ W f self co c s).map fun r => (match r.1 with | .error ("ValueError", t) => .error ("ValueError", t.drop 3) | r => r, r.2) } := fun q => absurd (congrArg seen (replace_det q W0 rfl [] 7 co0 { flags := some (-1) } (s0 1))) (by decide +kernel)
theorem replace_wrong4 : ¬Law { fns with replace := fun W => replace_ { W with localNames := fun o k => W.localNames o (if k = 64 then 128 else k) } } := fun q => absurd (congrArg seen (replace_det q W0 rfl [] 7 co0 c0 (s0 1))) (by decide +kernel)
theorem replace_wrong5 : ¬Law { fns with replace := fun W => replace_ { W with audit := fun _ _ s => (.ok (), s) } } := fun q => absurd (congrArg seen (replace_det q W0 rfl [] 7 co0 c0 (s0 80))) (by decide +kernel)
theorem replace_wrong6 : ¬Law { fns with replace := fun W f self co c => replace_ W f self co { c with qualname := some (c.qualname.getD (c.name.getD co.qualname)) } } := fun q => absurd (congrArg seen (replace_det q W0 rfl [] 7 co0 { name := some 28 } (s0 1))) (by decide +kernel)
theorem replace_wrong7 : ¬Law { fns with replace := fun W f self co c => replace_ W f self co { c with consts := none } } := fun q => absurd (congrArg seen (replace_det q W0 rfl [] 7 co0 { consts := some 10 } (s0 1))) (by decide +kernel)
theorem replace_wrong8 : ¬Law { fns with replace := fun W f self co c => replace_ W f self co { c with code := none } } := fun q => absurd (congrArg seen (replace_det q W0 rfl [] 7 co0 { code := some 34 } (s0 1))) (by decide +kernel)
end PyLean.CoreLibs.Cnw.Wrong
