import PyLean.CoreLibs.InspectMod.Whole

/-! What the registry names for Whole.lean, with wrong functions in a small outside. -/

namespace PyLean.CoreLibs.InspectMod

open PyLean PyLean.CoreLibs.Cli

/-- The outside of FromReg.lean, where the signature of a function writes down the options it is made with. -/
def Gf : Fam Sm Nat := fun o => { Qv with
  fromFunction := fun f => op 70 [f, o.globals, o.locals, o.evalStr, o.fmt, o.cls, o.skip.toNat] (500 + f)
  fromStr := fun f t => op 72 [f, t, o.cls] 703 }
def ask1 : AskI Nat := { obj := 13, follow := true, globals := 31, locals := 32, evalStr := 33, fmt := 34 }

/-- Wrong `from_callable`: one for each option that is lost or taken for another, the class `Signature` (3) for each class, `skip_bound_arg` off, and `follow_wrapped` lost. -/
theorem fromCallableOWrong : let S := FromCallableIs Gf 5
    ¬ Only S (fun i => fromCallableO Gf 5 (i.1, { i.2 with evalStr := 1 })) ∧ ¬ Only S (fun i => fromCallableO Gf 5 (i.1, { i.2 with globals := 0 })) ∧ ¬ Only S (fun i => fromCallableO Gf 5 (i.1, { i.2 with locals := i.2.globals, globals := i.2.locals })) ∧
    ¬ Only S (fun i => fromCallableO Gf 5 (i.1, { i.2 with fmt := 2 })) ∧ ¬ Only S (fun i => fromCallableO Gf 5 (3, i.2)) ∧ ¬ Only S (fun i => fromCallableO Gf 5 (i.1, { i.2 with follow := true })) ∧
    ¬ Only S (fun i => sfc Gf 5 ⟨false, i.2.globals, i.2.locals, i.2.evalStr, i.2.fmt, i.1⟩ i.2.follow i.2.obj) :=
  ⟨notOnly (fromCallableE Gf 5) (8, ask1) s0 (by decide +kernel), notOnly (fromCallableE Gf 5) (8, ask1) s0 (by decide +kernel), notOnly (fromCallableE Gf 5) (8, ask1) s0 (by decide +kernel), notOnly (fromCallableE Gf 5) (8, ask1) s0 (by decide +kernel),
    notOnly (fromCallableE Gf 5) (8, ask1) s0 (by decide +kernel), notOnly (fromCallableE Gf 5) (8, { ask1 with obj := 400, follow := false }) s0 (by decide +kernel), notOnly (fromCallableE Gf 5) (8, { ask1 with obj := 12 }) s0 (by decide +kernel)⟩
/-- The same for `signature`; the class is `Signature` (3) and no other. -/
theorem signatureOWrong : let S := fun i => FromCallableIs Gf 5 (3, i)
    ¬ Only S (fun i => signatureO Gf 3 5 { i with evalStr := 1 }) ∧ ¬ Only S (fun i => signatureO Gf 3 5 { i with globals := 0 }) ∧ ¬ Only S (fun i => signatureO Gf 3 5 { i with locals := i.globals, globals := i.locals }) ∧
    ¬ Only S (fun i => signatureO Gf 3 5 { i with fmt := 2 }) ∧ ¬ Only S (signatureO Gf 8 5) ∧ ¬ Only S (fun i => signatureO Gf 3 5 { i with follow := true }) :=
  ⟨notOnly (signatureE Gf 3 5) ask1 s0 (by decide +kernel), notOnly (signatureE Gf 3 5) ask1 s0 (by decide +kernel), notOnly (signatureE Gf 3 5) ask1 s0 (by decide +kernel), notOnly (signatureE Gf 3 5) ask1 s0 (by decide +kernel),
    notOnly (signatureE Gf 3 5) ask1 s0 (by decide +kernel), notOnly (signatureE Gf 3 5) { ask1 with obj := 400, follow := false } s0 (by decide +kernel)⟩
def OptionsRow : Prop := (∀ (ω U : Type) (_ : DecidableEq U) (G : Fam ω U) (n : Nat), Only (FromCallableIs G n) (fromCallableO G n) ∧ ∀ sig, Only (fun i => FromCallableIs G n (sig, i)) (signatureO G sig n)) ∧ (type_of% fromCallableOWrong) ∧ (type_of% signatureOWrong)
theorem optionsRow_proven : OptionsRow := ⟨fun _ _ _ G n => ⟨fromCallableE G n, fun sig => signatureE G sig n⟩, fromCallableOWrong, signatureOWrong⟩

/-! ### `getfullargspec` and `getcallargs` -/

/-- The signature with the number `1513`, that of a method without its object, has one parameter less. 70 is no `Exception`. -/
def F0 : Full0 Nat := { false_ := 1, value := 2, sig := 3, isException := fun e => e != .user 70, sigOf := fun g => if g = 1513 then ⟨sig1.params.tail, sig1.ret⟩ else sig1 }
/-- Wrong `getfullargspec`: wrappers are followed; the object of a method is taken away; the format is not passed on; every exception passes. -/
theorem fullSpecWrong : let S := FullSpecIs Gf F0 0 5
    ¬ Only S (fun i => fullArgSpec F0.isException do pure (F0.sigOf (← sfc Gf 5 ⟨false, 0, 0, 1, i.2, 3⟩ true i.1))) ∧ ¬ Only S (fun i => fullArgSpec F0.isException do pure (F0.sigOf (← sfc Gf 5 ⟨true, 0, 0, 1, i.2, 3⟩ false i.1))) ∧
    ¬ Only S (fun i => getfullargspecO Gf F0 0 5 (i.1, 2)) ∧ ¬ Only S (fun i => do pure (fullOf (F0.sigOf (← sfc Gf 5 ⟨false, 0, 0, 1, i.2, 3⟩ false i.1)))) :=
  ⟨notOnly (fullSpecE Gf F0 0 5) (400, 2) s0 (by decide +kernel), notOnly (fullSpecE Gf F0 0 5) (12, 2) s0 (by decide +kernel), notOnly (fullSpecE Gf F0 0 5) (13, 9) s0 (by decide +kernel), notOnly (fullSpecE Gf F0 0 5) (10, 2) s0 (by decide +kernel)⟩
/-- 12 is the method of the object 77, and 80 one of None; the function 13 has the name 90, 14 has none. -/
def Wc : I Sm Nat := { V with get := fun o n => look 11 [o, nameNum n] ([((13, "__name__"), 90), ((12, "__name__"), 90), ((12, "__self__"), 77), ((80, "__name__"), 90), ((80, "__self__"), 0)].lookup (o, n)), isinst := fun o c => op 10 [o, c.num] (c = .method ∧ (o = 12 ∨ o = 80)) }
def Gc : Fam Sm Nat := fun o => { Gf o with get := fun x n => if n = "__func__" then op 11 [x, 5] 13 else Qv.get x n, isinst := fun o c => op 10 [o, c.num] (if c = .method then o = 12 ∨ o = 80 else if c = .function then o = 13 ∨ o = 14 else o = c.num) }
instance : DecidableEq (Out (Exc Nat) Sm (Args Nat)) := inferInstanceAs (DecidableEq (Except (Exc Nat) (Args Nat) × Sm))
/-- Wrong `getcallargs`: the object of a method is forgotten; None counts as one; the name is read before the function is looked at; without a name the text is empty. -/
theorem getcallargsOWrong : let S := GetcallargsIs Gc F0 0 5 Wc (fun _ => cs "f")
    let own := fun (test : Nat → Bool) (i : CallI Nat) => (do
      let spec ← getfullargspecO Gc F0 0 5 (i.func, 2); let _ ← Wc.get i.func "__name__"
      let b ← isA Wc .method i.func
      let o ← (if b then Wc.get i.func "__self__" else pure 0)
      let pos ← (if b ∧ test o then (do let o ← Wc.get i.func "__self__"; pure (o :: i.pos)) else pure i.pos)
      ofE (callArgs (cs "f") spec.spec pos i.kw) : M Sm Nat (Args Nat))
    ¬ Only S (own fun _ => false) ∧ ¬ Only S (own fun _ => true) ∧ ¬ Only S (fun i => do let _ ← Wc.get i.func "__name__"; getcallargsO Gc F0 0 5 Wc (fun _ => cs "f") i) ∧ ¬ Only S (getcallargsO Gc F0 0 5 { Wc with get := fun o n => getD Wc o n 0 } (fun _ => cs "f")) :=
  ⟨notOnly (getcallargsE Gc F0 0 5 Wc _) ⟨12, [1], []⟩ s0 (by decide +kernel), notOnly (getcallargsE Gc F0 0 5 Wc _) ⟨80, [1], []⟩ s0 (by decide +kernel), notOnly (getcallargsE Gc F0 0 5 Wc _) ⟨13, [1], []⟩ s0 (by decide +kernel),
    notOnly (getcallargsE Gc F0 0 5 Wc _) ⟨14, [1], []⟩ s0 (by decide +kernel)⟩
def SpecRow : Prop := (∀ (ω U : Type) (_ : DecidableEq U) (G : Fam ω U) (F : Full0 U) (none_ : U) (n : Nat), Only (FullSpecIs G F none_ n) (getfullargspecO G F none_ n)) ∧ (∀ U : Type, IsFull (U := U) fullOf) ∧ (type_of% fullSpecWrong) ∧ (type_of% fullWrong)
theorem specRow_proven : SpecRow := ⟨fun _ _ _ G F none_ n => fullSpecE G F none_ n, fun _ => fullOf_is, fullSpecWrong, fullWrong⟩
/-- What `callArgs` gives is in `callArgsSpec`, for each FullArgSpec that a function can have. -/
def WholeCallRow : Prop := (∀ (ω U : Type) (_ : DecidableEq U) (G : Fam ω U) (F : Full0 U) (none_ : U) (n : Nat) (W : I ω U) (text : U → PStr), Only (GetcallargsIs G F none_ n W text) (getcallargsO G F none_ n W text)) ∧
  (∀ U : Type, IsCallArgs (U := U) callArgs) ∧ (type_of% getcallargsOWrong) ∧ (type_of% callArgsWrong)
theorem wholeCallRow_proven : WholeCallRow := ⟨fun _ _ _ G F none_ n W text => getcallargsE G F none_ n W text, fun _ n s pos kw h1 h2 => callArgs_eq n s pos kw h1 h2, getcallargsOWrong, callArgsWrong⟩

/-! ### `getargvalues` -/

/-- 18 is a frame with the code 19 and the locals 30; 300 one with the code 28, which is none. -/
def Wa : I Sm Nat := { V with get := fun o n => look 11 [o, nameNum n] ([((18, "f_code"), 19), ((18, "f_locals"), 30), ((18, "f_builtins"), 31), ((300, "f_code"), 28)].lookup (o, n)) }
def codeA : Nat → Code := fun c => if c = 19 then ⟨[cs "a", cs "b", cs "v"], 1, 1, true, false⟩ else ⟨[], 0, 0, false, false⟩
/-- Wrong `getargvalues`: the builtins for the locals; the locals are read first; what is no code object has no names; the names without `*args`; an object without `f_code` is a TypeError. -/
theorem getargvaluesWrong : let S := GetargvaluesIs Wa codeA
    ¬ Only S (getargvaluesO { Wa with get := fun o n => Wa.get o (if n = "f_locals" then "f_builtins" else n) } codeA) ∧ ¬ Only S (fun o => do let l ← Wa.get o "f_locals"; let r ← getargvaluesO Wa codeA o; pure (r.1, l)) ∧
    ¬ Only S (getargvaluesO { Wa with isinst := fun _ _ => pure true } codeA) ∧ ¬ Only S (fun o => do let r ← getargvaluesO Wa codeA o; pure ((r.1.1, none, r.1.2.2), r.2)) ∧
    ¬ Only S (fun o => tryX (getargvaluesO Wa codeA o) fun e => match e with | .py "AttributeError" _ => some (err "TypeError" []) | _ => none) :=
  ⟨notOnly (getargvaluesE Wa codeA) 18 s0 (by decide +kernel), notOnly (getargvaluesE Wa codeA) 18 s0 (by decide +kernel), notOnly (getargvaluesE Wa codeA) 300 s0 (by decide +kernel), notOnly (getargvaluesE Wa codeA) 18 s0 (by decide +kernel), notOnly (getargvaluesE Wa codeA) 5 s0 (by decide +kernel)⟩
def ArgValuesRow : Prop := (∀ (ω U : Type) (_ : DecidableEq U) (W : I ω U) (codeOf : U → Code), Only (GetargvaluesIs W codeOf) (getargvaluesO W codeOf)) ∧ (∀ U : Type, IsGetArgs (U := U) getArgs) ∧ (type_of% getargvaluesWrong)
theorem argValuesRow_proven : ArgValuesRow := ⟨fun _ _ _ W codeOf => getargvaluesE W codeOf, fun _ => getArgs_only, getargvaluesWrong⟩

/-! ### `_signature_from_function` -/

deriving instance DecidableEq for Sig
deriving instance DecidableEq for Made
/-- 13 is a function with the name `a` twice, which its code has not checked, and 44 is like it, without being one; 14 has a text; the defaults 401 are `[7]`. -/
def Wf : FQ1 Sm Nat := { V with
  get := fun o n => look 11 [o, nameNum n] ([((13, "__code__"), 19), ((13, "__defaults__"), 401), ((13, "__kwdefaults__"), 0), ((44, "__name__"), 28), ((44, "__code__"), 19), ((44, "__defaults__"), 0), ((44, "__kwdefaults__"), 0), ((14, "__text_signature__"), 28)].lookup (o, n))
  isinst := fun o c => op 10 [o, c.num] (if c = .function then o = 13 ∨ o = 14 else o = c.num)
  fromStr := fun c f t s => op 41 [c, f, t, s.toNat] 700
  codeOf := fun c => op 42 [c] (⟨[cs "a", cs "a"], 2, 0, false, false⟩, 1)
  anns := fun f g l e m => op 43 [f, g, l, e, m] [(cs "a", 9)]
  seq := fun d => op 44 [d] [7]
  dict := fun d => op 45 [d] [] }
def opt1 : Opts Nat := ⟨true, 31, 32, 33, 34, 8⟩
/-- `_signature_from_function` with another choice of when to check. -/
def withDuck (f : Bool → Bool) (i : Nat × Opts Nat) : M Sm Nat (Made Nat) := do
  let duck ← (do if ← isA Wf.toI .function i.1 then pure false else if ← sigIsFunctionlike Wf.toI i.1 then pure true else err "TypeError" ((← Wf.repr i.1) ++ cs " is not a Python function") : M Sm Nat Bool)
  let s ← getD Wf.toI i.1 "__text_signature__" 0
  if ← Wf.truth s then do let g ← Wf.fromStr i.2.cls i.1 s i.2.skip; pure (.given g)
  else
    let c ← Wf.codeOf (← Wf.get i.1 "__code__"); let anns ← Wf.anns i.1 i.2.globals i.2.locals i.2.evalStr i.2.fmt
    let d ← Wf.get i.1 "__defaults__"; let _ ← Wf.get i.1 "__kwdefaults__"
    let ds ← (do if ← Wf.truth d then Wf.seq d else pure [] : M Sm Nat (List Nat))
    let g ← ofE (fromFunction ⟨c.1, c.2, ds, [], anns⟩ (f duck)); pure (.new i.2.cls g)
instance : DecidableEq (Out (Exc Nat) Sm (Made Nat)) := inferInstanceAs (DecidableEq (Except (Exc Nat) (Made Nat) × Sm))
/-- Wrong `_signature_from_function`: the parameters are never checked; they always are; what is no function passes; the text is not looked at; `skip_bound_arg` is not passed on; `eval_str` is not; the class is lost; the defaults are left out. -/
theorem fromFunctionOWrong : let S := FromFunctionIs Wf
    ¬ Only S (withDuck fun _ => false) ∧ ¬ Only S (withDuck fun _ => true) ∧ ¬ Only S (fromFunctionO { Wf with isinst := fun o c => if c = .function then op 10 [o, 13] true else Wf.isinst o c }) ∧ ¬ Only S (fromFunctionO { Wf with truth := fun o => op 13 [o] (o = 401) }) ∧
    ¬ Only S (fun i => fromFunctionO Wf (i.1, { i.2 with skip := false })) ∧ ¬ Only S (fun i => fromFunctionO Wf (i.1, { i.2 with evalStr := 1 })) ∧ ¬ Only S (fun i => fromFunctionO Wf (i.1, { i.2 with cls := 3 })) ∧ ¬ Only S (fromFunctionO { Wf with seq := fun d => op 44 [d] [] }) :=
  ⟨notOnly (fromFunctionE Wf) (44, opt1) s0 (by decide +kernel), notOnly (fromFunctionE Wf) (13, opt1) s0 (by decide +kernel), notOnly (fromFunctionE Wf) (5, opt1) s0 (by decide +kernel), notOnly (fromFunctionE Wf) (14, opt1) s0 (by decide +kernel),
    notOnly (fromFunctionE Wf) (14, opt1) s0 (by decide +kernel), notOnly (fromFunctionE Wf) (13, opt1) s0 (by decide +kernel), notOnly (fromFunctionE Wf) (13, opt1) s0 (by decide +kernel), notOnly (fromFunctionE Wf) (13, opt1) s0 (by decide +kernel)⟩
def WholeFunctionRow : Prop := (∀ (ω U : Type) (_ : DecidableEq U) (W : FQ1 ω U), Only (FromFunctionIs W) (fromFunctionO W)) ∧ (∀ U : Type, IsFromFunction (U := U) fromFunction) ∧ (type_of% fromFunctionOWrong) ∧ (type_of% fromWrong)
theorem wholeFunctionRow_proven : WholeFunctionRow := ⟨fun _ _ _ W => fromFunctionE W, fun _ => fromFunction_is, fromFunctionOWrong, fromWrong⟩
end PyLean.CoreLibs.InspectMod
