import PyLean.CoreLibs.InspectMod.FromReg
import PyLean.CoreLibs.InspectMod.DeriveReg
import PyLean.CoreLibs.InspectMod.ObjReg

/-! Lib/inspect.py, CPython 3.15.2: whole bodies, from the object the caller gives: `getfullargspec`, :1265-1358, `getargvalues`, :1363-1371, `getcallargs`, :1458-1516, `_signature_from_function`, :2323-2417,
`Signature.from_callable`, :3054-3061, `signature`, :3340-3345. -/

namespace PyLean.CoreLibs.InspectMod

open PyLean PyLean.CoreLibs.Cli
set_option linter.unusedSimpArgs false

/-- The options of `_signature_from_callable` that it gives to the helpers, and the class of the signature. -/
structure Opts (U : Type) where
  skip : Bool
  globals : U
  locals : U
  evalStr : U
  fmt : U
  cls : U
/-- What a caller of `signature` gives. -/
structure AskI (U : Type) where
  obj : U
  follow : Bool
  globals : U
  locals : U
  evalStr : U
  fmt : U
/-- The outside of `_signature_from_callable` for each choice of the options: every helper may answer differently for each. -/
abbrev Fam (ω U : Type) := Opts U → Q ω U

section
variable {ω U β : Type} [DecidableEq U]
theorem then_ofE {A : Type} (r : Except (Exc U) A) (s : ω) (R : Out (Exc U) ω β) (k : A → ω → Prop) : Then ((ofE r : M ω U A) s) R k ↔ Then ((r, s) : Out (Exc U) ω A) R k := Iff.rfl
def Fam.at (G : Fam ω U) (o : Opts U) : Q ω U := { G o with skip := o.skip }

/-! ### `Signature.from_callable` and `signature` -/

/-- `_signature_from_callable(obj, follow_wrapper_chains=follow, **options)`: `n` bounds the calls of it in itself. -/
def sfc (G : Fam ω U) (n : Nat) (o : Opts U) (follow : Bool) (obj : U) : M ω U U := sigOf (G.at o) follow n obj
/-- What it does: see the statement on `_signature_from_callable`. -/
def Sfc (G : Fam ω U) (n : Nat) (o : Opts U) (follow : Bool) (obj : U) (s : ω) (R : Out (Exc U) ω β) (k : U → ω → Prop) : Prop := SigIs (G.at o) follow R n obj k s
/-- `from_callable`, :3054-3061: the first of the pair is the class. -/
def fromCallableO (G : Fam ω U) (n : Nat) (i : U × AskI U) : M ω U U := sfc G n ⟨true, i.2.globals, i.2.locals, i.2.evalStr, i.2.fmt, i.1⟩ i.2.follow i.2.obj
/-- `signature`, :3340-3345; `sig` is the class `Signature`. -/
def signatureO (G : Fam ω U) (sig : U) (n : Nat) (i : AskI U) : M ω U U := fromCallableO G n (sig, i)
/-- `_signature_from_callable` with `skip_bound_arg` on, the class, and each of the five options as the caller gave it. -/
def FromCallableIs (G : Fam ω U) (n : Nat) (i : U × AskI U) (s : ω) (R : Out (Exc U) ω β) (k : U → ω → Prop) : Prop :=
  Sfc G n { cls := i.1, skip := true, globals := i.2.globals, locals := i.2.locals, evalStr := i.2.evalStr, fmt := i.2.fmt } i.2.follow i.2.obj s R k
theorem fromCallableE (G : Fam ω U) (n : Nat) : Only (FromCallableIs G n) (fromCallableO G n) := only fun i s R k => (sig_iff _ _ R n i.2.obj k s).symm
theorem signatureE (G : Fam ω U) (sig : U) (n : Nat) : Only (fun i => FromCallableIs G n (sig, i)) (signatureO G sig n) := only fun i s R k => (sig_iff _ _ R n i.obj k s).symm

/-! ### `getfullargspec` -/

/-- `none`, `false_`, `value`, `sig`: None, False, `Format.VALUE` and the class `Signature`; `isException`: `isinstance(e, Exception)`; `sigOf`: what is stored in a Signature. -/
structure Full0 (U : Type) where
  false_ : U
  value : U
  sig : U
  isException : Exc U → Bool
  sigOf : U → Sig U
variable (G : Fam ω U) (F : Full0 U) (none_ : U) (n : Nat)
/-- `getfullargspec(func, annotation_format=fmt)`, :1300-1358. -/
def getfullargspecO (i : U × U) : M ω U (Full U) := fullArgSpec F.isException do
  let g ← sfc G n ⟨false, none_, none_, F.false_, i.2, F.sig⟩ false i.1
  pure (F.sigOf g)
/-- `_signature_from_callable` is asked without following wrappers and with the object of a bound method kept, for a `Signature`, with the given format and nothing else; `r` is its outcome. A signature gives the fields of `fullOf`; an `Exception` becomes the TypeError; any
other passes. -/
def FullSpecIs (i : U × U) (s : ω) (R : Out (Exc U) ω β) (k : Full U → ω → Prop) : Prop :=
  ∃ r : Out (Exc U) ω U, Sfc G n { skip := false, globals := none_, locals := none_, evalStr := F.false_, fmt := i.2, cls := F.sig } false i.1 s r (fun g s => r = (.ok g, s)) ∧
    Tries r (fun g s => k (fullOf (F.sigOf g)) s) fun e s => R = if F.isException e then (.error (.py "TypeError" (cs "unsupported callable")), s) else (.error e, s)
theorem fullSpec_iff (i : U × U) (s : ω) (R : Out (Exc U) ω β) (k : Full U → ω → Prop) : FullSpecIs G F none_ n i s R k ↔ Then (getfullargspecO G F none_ n i s) R k := by
  unfold FullSpecIs getfullargspecO fullArgSpec Sfc sfc
  have h : ∀ r : Out (Exc U) ω U, SigIs (G.at ⟨false, none_, none_, F.false_, i.2, F.sig⟩) false r n i.1 (fun g s => r = (.ok g, s)) s ↔ r = sigOf (G.at ⟨false, none_, none_, F.false_, i.2, F.sig⟩) false n i.1 s :=
    fun r => (sig_iff _ _ r n i.1 _ s).symm.trans (then_last ..)
  simp only [h]
  rw [then_bind, then_try]
  constructor
  · rintro ⟨r, rfl, h2⟩
    rw [tries_map]
    refine (tries_congr (fun g s => by rw [then_pure]) fun e s => ?_).2 h2
    cases F.isException e <;> simp [then_err]
  · intro h2
    rw [tries_map] at h2
    refine ⟨_, rfl, (tries_congr (fun g s => by rw [then_pure]) fun e s => ?_).1 h2⟩
    cases F.isException e <;> simp [then_err]
theorem fullSpecE : Only (FullSpecIs G F none_ n) (getfullargspecO G F none_ n) := only (fullSpec_iff G F none_ n)

/-! ### `getcallargs` -/

/-- What :1470-1475 take of the FullArgSpec. -/
def Full.spec (f : Full U) : Spec U := ⟨f.args, f.varargs, f.varkw, f.defaults, f.kwonly, f.kwdefaults⟩
structure CallI (U : Type) where
  func : U
  pos : List U
  kw : List (PStr × U)
variable (W : I ω U) (text : U → PStr)
/-- `getcallargs`, :1464-1516; `text` is the text of `func.__name__`. -/
def getcallargsO (i : CallI U) : M ω U (Args U) := do
  let spec ← getfullargspecO G F none_ n (i.func, F.value)
  let name ← W.get i.func "__name__"
  let bound ← isA W .method i.func
  let own ← (if bound then W.get i.func "__self__" else pure W.none)
  let pos ← (if bound ∧ own ≠ W.none then (do let o ← W.get i.func "__self__"; pure (o :: i.pos)) else pure i.pos)
  ofE (callArgs (text name) spec.spec pos i.kw)
/-- First the FullArgSpec of the function, with its TypeError; then `__name__`; then, for a method whose `__self__` is not None, this object is read again and goes in front of the positional arguments. What follows is `callArgs`. -/
def GetcallargsIs (i : CallI U) (s : ω) (R : Out (Exc U) ω β) (k : Args U → ω → Prop) : Prop :=
  FullSpecIs G F none_ n (i.func, F.value) s R fun spec s => Then (W.get i.func "__name__" s) R fun name s =>
    let fin (pos : List U) (s : ω) : Prop := Then ((callArgs (text name) ⟨spec.args, spec.varargs, spec.varkw, spec.defaults, spec.kwonly, spec.kwdefaults⟩ pos i.kw, s) : Out (Exc U) ω (Args U)) R k
    Inst W R i.func .method (fun b s => if b then Then (W.get i.func "__self__" s) R fun o s => if o = W.none then fin i.pos s else Then (W.get i.func "__self__" s) R fun o s => fin (o :: i.pos) s else fin i.pos s) s
theorem getcallargsE : Only (GetcallargsIs G F none_ n W text) (getcallargsO G F none_ n W text) := only fun i s R k => by
  unfold GetcallargsIs getcallargsO Inst isA Full.spec
  rw [fullSpec_iff, then_bind]; refine then_congr fun spec s => ?_
  rw [then_bind]; refine then_congr fun name s => ?_
  rw [then_bind]; refine then_congr fun b s => ?_
  cases b
  · simp only [Bool.false_eq_true, if_false, false_and, then_bind, then_pure, then_ofE]
  · simp only [if_true, true_and, then_bind, then_ite, then_pure, ne_eq, ite_not, then_ofE]

/-! ### `getargvalues` -/

/-- `getargvalues(frame)`, :1370-1371, with `getargs`, :1242-1259: `codeOf` is what is stored in a code object. -/
def getargvaluesO (codeOf : U → Code) (frame : U) : M ω U (Got × U) := do
  let c ← W.get frame "f_code"
  let g ← (do if ← isA W .code c then ofE (getArgs (codeOf c)) else err "TypeError" ((← W.repr c) ++ cs " is not a code object") : M ω U Got)
  let l ← W.get frame "f_locals"
  pure (g, l)
/-- `f_code` is read first, and must be a code object; its names, see the statement on `getargs`; then `f_locals`. -/
def GetargvaluesIs (codeOf : U → Code) (frame : U) (s : ω) (R : Out (Exc U) ω β) (k : Got × U → ω → Prop) : Prop :=
  Then (W.get frame "f_code" s) R fun c s => Inst W R c .code (fun b s => if b then Then ((getArgs (codeOf c), s) : Out (Exc U) ω Got) R fun g s => Then (W.get frame "f_locals" s) R fun l s => k (g, l) s
    else Then (W.repr c s) R fun r s => R = (.error (.py "TypeError" (r ++ cs " is not a code object")), s)) s
theorem getargvaluesE (codeOf : U → Code) : Only (GetargvaluesIs W codeOf) (getargvaluesO W codeOf) := only fun o s R k => by
  unfold GetargvaluesIs getargvaluesO Inst isA
  simp only [then_ofE, then_bind, then_ite, then_err, then_pure]

/-! ### `_signature_from_function` -/

/-- More questions. `_signature_fromstr(cls, func, s, skip)`; `co_argcount` and so on of `func.__code__`, with `co_posonlyargcount`; `get_annotations(func, globals=, locals=, eval_str=, format=)`, as a dict; the items of `func.__defaults__`; those of
`func.__kwdefaults__`, none for None. -/
structure FQ1 (ω U : Type) extends I ω U where
  fromStr : U → U → U → Bool → M ω U U
  codeOf : U → M ω U (Code × Nat)
  anns : U → U → U → U → U → M ω U (List (PStr × U))
  seq : U → M ω U (List U)
  dict : U → M ω U (List (PStr × U))
/-- The signature that `_signature_fromstr` gave, or a new object of a class. -/
inductive Made (U : Type) where
  | given (u : U) | new (cls : U) (s : Sig U)
variable (V1 : FQ1 ω U)
/-- `_signature_from_function(cls, func, skip, globals, locals, eval_str, annotation_format=fmt)`, :2328-2417. -/
def fromFunctionO (i : U × Opts U) : M ω U (Made U) := do
  let (func, o) := i
  let fn ← isA V1.toI .function func
  let duck ← (if fn then pure false else do
    if ← sigIsFunctionlike V1.toI func then pure true else err "TypeError" ((← V1.repr func) ++ cs " is not a Python function") : M ω U Bool)
  let s ← getD V1.toI func "__text_signature__" V1.none
  if ← V1.truth s then do let g ← V1.fromStr o.cls func s o.skip; pure (.given g)
  else
    let c ← V1.codeOf (← V1.get func "__code__")
    let anns ← V1.anns func o.globals o.locals o.evalStr o.fmt
    let d ← V1.get func "__defaults__"
    let kd ← V1.get func "__kwdefaults__"
    let ds ← (do if ← V1.truth d then V1.seq d else pure [] : M ω U (List U))
    let kds ← (if kd = V1.none then pure [] else V1.dict kd)
    let g ← ofE (fromFunction ⟨c.1, c.2, ds, kds, anns⟩ duck)
    pure (.new o.cls g)
/-- What is no function must be like one; then the parameters are checked at the end. A true `__text_signature__` is read by `_signature_fromstr`, with the class and `skip_bound_arg`, and nothing else is looked at. Else the code, the annotations with the four options,
`__defaults__` and `__kwdefaults__` are read, in this order; the parameters are those of `fromFunction`, in a new object of the class. -/
def FromFunctionIs (i : U × Opts U) (s : ω) (R : Out (Exc U) ω β) (k : Made U → ω → Prop) : Prop :=
  let rest (duck : Bool) (s : ω) : Prop := Get V1.toI R i.1 "__text_signature__" V1.none (fun t s => Then (V1.truth t s) R fun b s => if b then Then (V1.fromStr i.2.cls i.1 t i.2.skip s) R fun g s => k (.given g) s else
    Then (V1.get i.1 "__code__" s) R fun c s => Then (V1.codeOf c s) R fun c s => Then (V1.anns i.1 i.2.globals i.2.locals i.2.evalStr i.2.fmt s) R fun anns s => Then (V1.get i.1 "__defaults__" s) R fun d s => Then (V1.get i.1 "__kwdefaults__" s) R fun kd s =>
      Then (V1.truth d s) R fun b s => (fun k s => if b then Then (V1.seq d s) R k else k [] s : (List U → ω → Prop) → ω → Prop) (fun ds s => (fun k s => if kd = V1.none then k [] s else Then (V1.dict kd s) R k : (List (PStr × U) → ω → Prop) → ω → Prop) (fun kds s =>
        Then ((fromFunction { code := c.1, nposonly := c.2, defaults := ds, kwdefaults := kds, anns := anns } duck, s) : Out (Exc U) ω (Sig U)) R fun g s => k (.new i.2.cls g) s) s) s) s
  Inst V1.toI R i.1 .function (fun b s => if b then rest false s else Functionlike V1.toI R i.1 (fun b s => if b then rest true s else Then (V1.repr i.1 s) R fun r s => R = (.error (.py "TypeError" (r ++ cs " is not a Python function")), s)) s) s
theorem fromFunctionE : Only (FromFunctionIs V1) (fromFunctionO V1) := only fun i s R k => by
  obtain ⟨func, o⟩ := i
  unfold FromFunctionIs fromFunctionO Inst isA
  dsimp only
  rw [then_bind]; refine then_congr fun b s => ?_
  rw [then_bind, then_ite, then_pure]
  cases b
  · simp only [Bool.false_eq_true, if_false]
    rw [then_bind, functionlike_iff]
    refine Iff.of_eq (congrArg (fun k => Functionlike V1.toI R func k s) (k_eq fun b s => ?_))
    cases b
    · simp only [Bool.false_eq_true, if_false, then_bind, then_err]
    · simp only [if_true, then_pure, then_bind, then_ite, getD_iff, then_ofE]
  · simp only [if_true, then_bind, then_ite, then_pure, getD_iff, then_ofE]
end
end PyLean.CoreLibs.InspectMod
