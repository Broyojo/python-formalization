import PyLean.CoreLibs.InspectMod.Obj

/-! What the functions of Obj.lean do, for every outside: which questions they ask, in which order, and what they make of the answers. -/

namespace PyLean.CoreLibs.InspectMod

open PyLean PyLean.CoreLibs.Cli
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

section
variable {ω U β α : Type} [DecidableEq U] (W : I ω U)

/-- A question with a bool as its answer, and what must hold after it. -/
abbrev Ques (ω : Type) := (Bool → ω → Prop) → ω → Prop
/-- `a and b`, `a or b`, `not a`: `b` is asked only if `a` does not decide. -/
def Both (a b : Ques ω) : Ques ω := fun k => a fun x s => if x then b k s else k false s
def Either (a b : Ques ω) : Ques ω := fun k => a fun x s => if x then k true s else b k s
def Not_ (a : Ques ω) : Ques ω := fun k => a fun x s => k (!x) s
/-- `isinstance(o, C)`. -/
def Inst (R : Out (Exc U) ω β) (o : U) (c : Cls) : Ques ω := fun k s => Then (W.isinst o c s) R k
/-- `hasattr(o, name)` and `getattr(o, name, d)`: an AttributeError is an answer, any other exception passes. -/
def Has (R : Out (Exc U) ω β) (o : U) (n : String) : Ques ω := fun k s => Tries (W.get o n s) (fun _ s => k true s) fun e s => if W.isAttr e then k false s else R = (.error e, s)
def Get (R : Out (Exc U) ω β) (o : U) (n : String) (d : U) (k : U → ω → Prop) (s : ω) : Prop := Tries (W.get o n s) k fun e s => if W.isAttr e then k d s else R = (.error e, s)

theorem then_caught {A : Type} (m : M ω U α) (h : Exc U → Bool) (f : α → A) (d : A) (s : ω) (R : Out (Exc U) ω β) (k : A → ω → Prop) :
    Then ((tryX (m >>= fun a => pure (f a)) fun e => if h e then some (pure d) else none : M ω U A) s) R k ↔ Tries (m s) (fun a s => k (f a) s) fun e s => if h e then k d s else R = (.error e, s) := by
  rw [then_try, bind_run]
  rcases m s with ⟨e | a, w⟩
  · dsimp only
    rw [tries_error, tries_error]
    cases h e
    · simp only [Bool.false_eq_true, if_false]
    · simp only [if_true, then_pure]
  · dsimp only; rw [pure_run, tries_ok, tries_ok]
theorem then_caught' (m : M ω U α) (h : Exc U → Bool) (d : α) (s : ω) (R : Out (Exc U) ω β) (k : α → ω → Prop) :
    Then ((tryX m fun e => if h e then some (pure d) else none : M ω U α) s) R k ↔ Tries (m s) k fun e s => if h e then k d s else R = (.error e, s) := by
  have := then_caught m h id d s R k
  have e : (m >>= fun a => pure (id a)) = m := by funext s; rw [bind_run]; rcases m s with ⟨_ | _, _⟩ <;> rfl
  rw [e] at this; exact this
theorem has_iff (o : U) (n : String) (s : ω) (R : Out (Exc U) ω β) (k : Bool → ω → Prop) : Then (hasA W o n s) R k ↔ Has W R o n k s := then_caught (W.get o n) W.isAttr (fun _ => true) false s R k
theorem getD_iff (o : U) (n : String) (d : U) (s : ω) (R : Out (Exc U) ω β) (k : U → ω → Prop) : Then (getD W o n d s) R k ↔ Get W R o n d k s := then_caught' (W.get o n) W.isAttr d s R k
theorem and_iff' (a b : M ω U Bool) (s : ω) (R : Out (Exc U) ω β) (k : Bool → ω → Prop) : Then (and_ a b s) R k ↔ Then (a s) R fun x s => if x then Then (b s) R k else k false s := by
  unfold and_; simp only [then_bind, then_ite, then_pure]
theorem or_iff' (a b : M ω U Bool) (s : ω) (R : Out (Exc U) ω β) (k : Bool → ω → Prop) : Then (or_ a b s) R k ↔ Then (a s) R fun x s => if x then k true s else Then (b s) R k := by
  unfold or_; simp only [then_bind, then_ite, then_pure]
theorem not_iff' (a : M ω U Bool) (s : ω) (R : Out (Exc U) ω β) (k : Bool → ω → Prop) : Then (not_ a s) R k ↔ Then (a s) R fun x s => k (!x) s := by
  unfold not_; simp only [then_bind, then_pure]

/-! ### Predicates -/

/-- `isinstance(object, C)` as it is. -/
def IsAIs (c : Cls) (o : U) (s : ω) (R : Out (Exc U) ω β) (k : Bool → ω → Prop) : Prop := Inst W R o c k s
theorem isAE (c : Cls) : Only (IsAIs W c) (isA W c) := only fun _ _ _ _ => Iff.rfl
/-- A module that has `__path__`. -/
def PackageIs (o : U) (s : ω) (R : Out (Exc U) ω β) (k : Bool → ω → Prop) : Prop := Both (Inst W R o .module) (Has W R o "__path__") k s
theorem packageE : Only (PackageIs W) (isPackage W) := only fun o s R k => by unfold PackageIs isPackage Both Inst isA; simp only [and_iff', has_iff]
/-- A class, a method or a function. -/
def Plain (R : Out (Exc U) ω β) (o : U) : Ques ω := Either (Inst W R o .type) (Either (Inst W R o .method) (Inst W R o .function))
theorem plain_iff' (o : U) (s : ω) (R : Out (Exc U) ω β) (k : Bool → ω → Prop) : Then (isPlain W o s) R k ↔ Plain W R o k s := by
  unfold isPlain Plain Either Inst isA; simp only [or_iff']
/-- False for these; else whether the type has `__get__`, and neither `__set__` nor `__delete__`. -/
def MethodDescr (R : Out (Exc U) ω β) (o : U) : Ques ω :=
  Both (Not_ (Plain W R o)) (Both (Has W R (W.typeOf o) "__get__") (Both (Not_ (Has W R (W.typeOf o) "__set__")) (Not_ (Has W R (W.typeOf o) "__delete__"))))
theorem methodDescr_iff (o : U) (s : ω) (R : Out (Exc U) ω β) (k : Bool → ω → Prop) : Then (isMethodDescr W o s) R k ↔ MethodDescr W R o k s := by
  unfold isMethodDescr MethodDescr Both Not_
  simp only [then_bind, then_ite, then_pure, plain_iff', and_iff', not_iff', has_iff]
  have : ∀ {k k' : Bool → ω → Prop}, (∀ b s, k b s ↔ k' b s) → (Plain W R o k s ↔ Plain W R o k' s) := fun {k k'} h => by
    have : k = k' := by funext b s; exact propext (h b s)
    rw [this]
  exact this fun b s => by cases b <;> simp
def MethodDescrIs (o : U) (s : ω) (R : Out (Exc U) ω β) (k : Bool → ω → Prop) : Prop := MethodDescr W R o k s
theorem methodDescrE : Only (MethodDescrIs W) (isMethodDescr W) := only fun o s R k => (methodDescr_iff W o s R k).symm
/-- False for these; else whether the type has `__set__` or `__delete__`. -/
def DataDescrIs (o : U) (s : ω) (R : Out (Exc U) ω β) (k : Bool → ω → Prop) : Prop := Both (Not_ (Plain W R o)) (Either (Has W R (W.typeOf o) "__set__") (Has W R (W.typeOf o) "__delete__")) k s
theorem dataDescr_iff (o : U) (s : ω) (R : Out (Exc U) ω β) (k : Bool → ω → Prop) : DataDescrIs W o s R k ↔ Then (isDataDescr W o s) R k := by
  unfold isDataDescr DataDescrIs Both Not_ Either
  simp only [then_bind, then_ite, then_pure, plain_iff', or_iff', has_iff]
  have : ∀ {k k' : Bool → ω → Prop}, (∀ b s, k b s ↔ k' b s) → (Plain W R o k s ↔ Plain W R o k' s) := fun {k k'} h => by
    have : k = k' := by funext b s; exact propext (h b s)
    rw [this]
  exact this fun b s => by cases b <;> simp
theorem dataDescrE : Only (DataDescrIs W) (isDataDescr W) := only fun o s R k => dataDescr_iff W o s R k
/-- The six tests in their order; the first that is true ends it. -/
def RoutineIs (o : U) (s : ω) (R : Out (Exc U) ω β) (k : Bool → ω → Prop) : Prop :=
  Either (Inst W R o .builtin) (Either (Inst W R o .function) (Either (Inst W R o .method) (Either (MethodDescr W R o) (Either (Inst W R o .methodWrapper) (Inst W R o .singledispatchGet))))) k s
theorem routineE : Only (RoutineIs W) (isRoutine W) := only fun o s R k => by unfold isRoutine RoutineIs Either Inst isA; simp only [or_iff', methodDescr_iff]
/-- A coroutine; or a generator whose code has the flag of `types.coroutine`; or an Awaitable. A generator without the flag is asked the third question too. -/
def AwaitableIs (o : U) (s : ω) (R : Out (Exc U) ω β) (k : Bool → ω → Prop) : Prop :=
  Either (Inst W R o .coroutine) (Either (Both (Inst W R o .generator) fun k s => Then (W.get o "gi_code" s) R fun c s => Then (W.get c "co_flags" s) R fun f s => Then (W.flag f .iterableCoroutine s) R k) (Inst W R o .awaitable)) k s
theorem awaitableE : Only (AwaitableIs W) (isAwaitable W) := only fun o s R k => by unfold isAwaitable AwaitableIs Either Both Inst; simp only [or_iff', and_iff', then_bind]
/-- A builtin, a method descriptor, an object of one of the four classes, or `type` or `object` itself. -/
def SigBuiltinIs (o : U) (s : ω) (R : Out (Exc U) ω β) (k : Bool → ω → Prop) : Prop :=
  Either (Inst W R o .builtin) (Either (MethodDescr W R o) (Either (Either (Inst W R o .wrapperDescr) (Either (Inst W R o .methodWrapper) (Either (Inst W R o .classmethodDescr) (Inst W R o .builtin))))
    fun k => k (decide (o = W.typeObj ∨ o = W.objectObj)))) k s
theorem sigBuiltin_iff (o : U) (s : ω) (R : Out (Exc U) ω β) (k : Bool → ω → Prop) : SigBuiltinIs W o s R k ↔ Then (sigIsBuiltin W o s) R k := by
  unfold sigIsBuiltin sigIsBuiltin.nonUser SigBuiltinIs Either Inst isA; simp only [or_iff', methodDescr_iff, then_pure, Bool.decide_or]
theorem sigBuiltinE : Only (SigBuiltinIs W) (sigIsBuiltin W) := only fun o s R k => sigBuiltin_iff W o s R k
/-- `x is None or isinstance(x, C)`. -/
def NoneOr (R : Out (Exc U) ω β) (o : U) (c : Cls) : Ques ω := fun k s => if o = W.none then k true s else Inst W R o c k s
theorem noneOr_iff (o : U) (c : Cls) (s : ω) (R : Out (Exc U) ω β) (k : Bool → ω → Prop) : Then (noneOr W o c s) R k ↔ NoneOr W R o c k s := by
  unfold noneOr NoneOr Inst; simp only [then_ite, then_pure]
/-- False for what cannot be called and for classes, without a look at the attributes. Else the four attributes are read, all of them: `__code__` must be a code object, `__name__` a str, `__defaults__` None or a tuple, and
`__kwdefaults__` None or a dict; one of the last two that is missing is wrong. -/
def Functionlike (R : Out (Exc U) ω β) (o : U) : Ques ω := fun k s =>
  if W.callable o then Inst W R o .type (fun c s => if c then k false s else
    Get W R o "__name__" W.none (fun n s => Get W R o "__code__" W.none (fun c s => Get W R o "__defaults__" W.void (fun d s => Get W R o "__kwdefaults__" W.void (fun kd s =>
      Both (Inst W R c .code) (Both (Inst W R n .str) (Both (NoneOr W R d .tuple) (NoneOr W R kd .dict))) k s) s) s) s) s) s
  else k false s
theorem functionlike_iff (o : U) (s : ω) (R : Out (Exc U) ω β) (k : Bool → ω → Prop) : Then (sigIsFunctionlike W o s) R k ↔ Functionlike W R o k s := by
  unfold sigIsFunctionlike Functionlike Both isA Inst
  cases W.callable o <;> simp only [Bool.false_eq_true, if_false, if_true, then_bind, then_ite, then_pure, getD_iff, and_iff', noneOr_iff]
def FunctionlikeIs (o : U) (s : ω) (R : Out (Exc U) ω β) (k : Bool → ω → Prop) : Prop := Functionlike W R o k s
theorem functionlikeE : Only (FunctionlikeIs W) (sigIsFunctionlike W) := only fun o s R k => (functionlike_iff W o s R k).symm

/-- The function of a method, of a method, and so on. -/
def Func (R : Out (Exc U) ω β) (k : U → ω → Prop) : Nat → U → ω → Prop
  | 0, _, s => R = (.error (.py "modelFuel" []), s)
  | n + 1, o, s => Inst W R o .method (fun b s => if b then Then (W.get o "__func__" s) R (Func R k n) else k o s) s
theorem func_iff (R : Out (Exc U) ω β) (k : U → ω → Prop) : ∀ (n : Nat) (o : U) (s : ω), Then (unMethod W n o s) R k ↔ Func W R k n o s
  | 0, o, s => by unfold unMethod Func; rw [then_err]
  | n + 1, o, s => by unfold unMethod Func Inst isA; simp only [then_bind, then_ite, then_pure, func_iff R k n]
/-- The object inside a partialmethod, then the function of a method, then the object inside a partial; if that is a function or like one, the flag of its code; else False. -/
def CodeFlag (n : Nat) (R : Out (Exc U) ω β) (i : U × Flag) : Ques ω := fun k s =>
  Then (W.unPartialmethod i.1 s) R fun f s => Func W R (fun f s => Then (W.unPartial f s) R fun f s =>
    Either (Inst W R f .function) (Functionlike W R f) (fun b s => if b then Then (W.get f "__code__" s) R fun c s => Then (W.get c "co_flags" s) R fun x s => Then (W.flag x i.2 s) R k else k false s) s) n f s
theorem codeFlag_iff (n : Nat) (i : U × Flag) (s : ω) (R : Out (Exc U) ω β) (k : Bool → ω → Prop) : Then (hasCodeFlag W n i s) R k ↔ CodeFlag W n R i k s := by
  unfold hasCodeFlag CodeFlag Either Inst isA
  simp only [then_bind, then_ite, then_pure, func_iff, not_iff', or_iff', functionlike_iff]
  have e : ∀ (b : Bool) (P Q : Prop), (if (!b) = true then P else Q) ↔ if b = true then Q else P := fun b P Q => by cases b <;> simp
  simp only [e]
def CodeFlagIs (n : Nat) (i : U × Flag) (s : ω) (R : Out (Exc U) ω β) (k : Bool → ω → Prop) : Prop := CodeFlag W n R i k s
theorem codeFlagE (n : Nat) : Only (CodeFlagIs W n) (hasCodeFlag W n) := only fun i s R k => (codeFlag_iff W n i s R k).symm
theorem genFunctionE (n : Nat) : Only (fun o => CodeFlagIs W n (o, .generator)) (isGenFunction W n) := only fun o s R k => (codeFlag_iff W n (o, .generator) s R k).symm
theorem asyncGenFunctionE (n : Nat) : Only (fun o => CodeFlagIs W n (o, .asyncGenerator)) (isAsyncGenFunction W n) := only fun o s R k => (codeFlag_iff W n (o, .asyncGenerator) s R k).symm
/-- The function of a method, then the object inside a partial: whether its `_is_coroutine_marker` is the mark itself. -/
def Mark (n : Nat) (R : Out (Exc U) ω β) (o : U) : Ques ω := fun k s =>
  Func W R (fun f s => Then (W.unPartial f s) R fun f s => Get W R f "_is_coroutine_marker" W.none (fun m s => k (decide (m = W.mark)) s) s) n o s
theorem mark_iff (n : Nat) (o : U) (s : ω) (R : Out (Exc U) ω β) (k : Bool → ω → Prop) : Then (hasMark W n o s) R k ↔ Mark W n R o k s := by
  unfold hasMark Mark; simp only [then_bind, then_pure, func_iff, getD_iff]
def MarkIs (n : Nat) (o : U) (s : ω) (R : Out (Exc U) ω β) (k : Bool → ω → Prop) : Prop := Mark W n R o k s
theorem markE (n : Nat) : Only (MarkIs W n) (hasMark W n) := only fun o s R k => (mark_iff W n o s R k).symm
def CoroFunctionIs (n : Nat) (o : U) (s : ω) (R : Out (Exc U) ω β) (k : Bool → ω → Prop) : Prop := Either (CodeFlag W n R (o, .coroutine)) (Mark W n R o) k s
theorem coroFunctionE (n : Nat) : Only (CoroFunctionIs W n) (isCoroFunction W n) := only fun o s R k => by unfold CoroFunctionIs isCoroFunction Either; simp only [or_iff', codeFlag_iff, mark_iff]
/-- The mark is set on `func.__func__`, if there is one, which is read twice, and else on `func`; that object is given back. -/
def MarkCoroIs (o : U) (s : ω) (R : Out (Exc U) ω β) (k : U → ω → Prop) : Prop :=
  let put (f : U) (s : ω) : Prop := Then (W.set f "_is_coroutine_marker" W.mark s) R fun _ s => k f s
  Has W R o "__func__" (fun b s => if b then Then (W.get o "__func__" s) R put else put o s) s
theorem markCoroE : Only (MarkCoroIs W) (markCoro W) := only fun o s R k => by unfold MarkCoroIs markCoro; simp only [then_bind, then_ite, then_pure, has_iff]

/-- The first item that passes the test ends the loop. -/
def Any (test : U → Ques ω) : List U → Ques ω
  | [], k, s => k false s
  | v :: l, k, s => test v (fun b s => if b then k true s else Any test l k s) s
theorem any_iff (R : Out (Exc U) ω β) (test : U → M ω U Bool) (T : U → Ques ω) (h : ∀ v s k, Then (test v s) R k ↔ T v k s) (k : Bool → ω → Prop) : ∀ (l : List U) (s : ω), Then (anyM test l s) R k ↔ Any T l k s
  | [], s => by unfold anyM Any; rw [then_pure]
  | v :: l, s => by unfold anyM Any; simp only [then_bind, then_ite, then_pure, h, any_iff R test T h k l]
/-- The value has a true `__isabstractmethod__`. -/
def Abstract (R : Out (Exc U) ω β) (v : U) : Ques ω := fun k s => Tries (W.get v "__isabstractmethod__" s) (fun x s => Then (W.truth x s) R k) fun e s => if W.isAttr e then k false s else R = (.error e, s)
theorem abstract_iff (R : Out (Exc U) ω β) (v : U) (s : ω) (k : Bool → ω → Prop) : Then (abstractM W v s) R k ↔ Abstract W R v k s := by
  unfold abstractM Abstract
  rw [then_bind, then_caught (W.get v "__isabstractmethod__") W.isAttr some none]
  simp only [then_pure]
/-- The names in `base.__abstractmethods__`, if it has that: the object's own value for each. -/
def OfBase (R : Out (Exc U) ω β) (o b : U) : Ques ω := fun k => Get W R b "__abstractmethods__" W.empty fun l s => Then (W.iter l s) R
  (Any (fun n k s => Tries (W.getO o n s) (fun v s => Abstract W R v k s) fun e s => if W.isAttr e then Abstract W R W.none k s else R = (.error e, s)) · k)
theorem ofBase_iff (R : Out (Exc U) ω β) (o b : U) (s : ω) (k : Bool → ω → Prop) : Then (ofBase W o b s) R k ↔ OfBase W R o b k s := by
  unfold ofBase OfBase
  simp only [then_bind, getD_iff]
  have h := fun (v : U) (s : ω) (k : Bool → ω → Prop) => (then_bind (getOD W o v W.none) (abstractM W) s R k).trans (by simp only [abstract_iff]; exact then_caught' (W.getO o v) W.isAttr W.none s R _)
  simp only [any_iff R _ _ h]
/-- False for what is no class. True with the flag of an abstract class. False if the metaclass is no ABCMeta, or if `__abstractmethods__` is there. Else, for a class that is still being made: whether a value of its own dict, or its
value for a name in the `__abstractmethods__` of a base, is abstract. -/
def AbstractIs (o : U) (s : ω) (R : Out (Exc U) ω β) (k : Bool → ω → Prop) : Prop :=
  Inst W R o .type (fun c s => if c then Then (W.get o "__flags__" s) R fun f s => Then (W.flag f .isAbstract s) R fun a s => if a then k true s else
    Then (W.isABCMeta (W.typeOf o) s) R fun m s => if m then Has W R o "__abstractmethods__" (fun h s => if h then k false s else
      Then (W.get o "__dict__" s) R fun d s => Then (W.values d s) R fun vs s => Any (Abstract W R) vs (fun b s => if b then k true s else
        Then (W.get o "__bases__" s) R fun b s => Then (W.iter b s) R fun bs s => Any (OfBase W R o) bs k s) s) s
    else k false s else k false s) s
theorem abstractE : Only (AbstractIs W) (isAbstract W) := only fun o s R k => by
  unfold AbstractIs isAbstract isAbstract.rest Inst
  simp only [then_bind, then_ite, then_pure, not_iff', has_iff, any_iff R _ _ (fun v s k => abstract_iff W R v s k), any_iff R _ _ (fun v s k => ofBase_iff W R o v s k)]
  have e : ∀ (b : Bool) (P Q : Prop), (if (!b) = true then P else Q) ↔ if b = true then Q else P := fun b P Q => by cases b <;> simp
  simp only [e]

/-! ### Attributes and small bodies -/

def AttrIs (n : String) (o : U) (s : ω) (R : Out (Exc U) ω β) (k : U → ω → Prop) : Prop := Then (W.get o n s) R k
theorem attrE (n : String) : Only (AttrIs W n) (attr W n) := only fun _ _ _ _ => Iff.rfl
/-- What is no generator is a TypeError with its repr. Without a frame, or with None for it, a new empty dict; else the locals of the frame, for which the frame is read again. -/
def GenLocalsIs (c : Cls) (what fr : String) (o : U) (s : ω) (R : Out (Exc U) ω β) (k : Option U → ω → Prop) : Prop :=
  Inst W R o c (fun g s => if g then Get W R o fr W.none (fun f s => if f = W.none then k none s else Then (W.get o fr s) R fun f s => Then (W.get f "f_locals" s) R fun l s => k (some l) s) s
    else Then (W.repr o s) R fun r s => R = (.error (.py "TypeError" (r ++ cs what)), s)) s
theorem genLocalsE (c : Cls) (what fr : String) : Only (GenLocalsIs W c what fr) (genLocals W c what fr) := only fun o s R k => by
  unfold GenLocalsIs genLocals Inst isA
  simp only [then_bind, then_ite, then_pure, then_err, not_iff', getD_iff]
  have e : ∀ (b : Bool) (P Q : Prop), (if (!b) = true then P else Q) ↔ if b = true then Q else P := fun b P Q => by cases b <;> simp
  simp only [e]
/-- The same for a coroutine, where any object with `cr_frame` will do, and the frame is read once. -/
def CoroLocalsIs (o : U) (s : ω) (R : Out (Exc U) ω β) (k : Option U → ω → Prop) : Prop :=
  Get W R o "cr_frame" W.none (fun f s => if f = W.none then k none s else Then (W.get f "f_locals" s) R fun l s => k (some l) s) s
theorem coroLocalsE : Only (CoroLocalsIs W) (coroLocals W) := only fun o s R k => by unfold CoroLocalsIs coroLocals; simp only [then_bind, then_ite, then_pure, getD_iff]
/-- A class is itself. Without `__get__` in its type the descriptor is itself; else that is called with the descriptor, the object and the type of the object. -/
def DescrGetIs (i : U × U) (s : ω) (R : Out (Exc U) ω β) (k : U → ω → Prop) : Prop :=
  Inst W R i.1 .type (fun c s => if c then k i.1 s else
    Tries (W.get (W.typeOf i.1) "__get__" s) (fun g s => Then (W.call g [i.1, i.2, W.typeOf i.2] s) R k) fun e s => if W.isAttr e then k i.1 s else R = (.error e, s)) s
theorem descrGetE : Only (DescrGetIs W) (descrGet W) := only fun i s R k => by
  unfold DescrGetIs descrGet Inst isA
  simp only [then_bind, then_ite, then_pure]
  refine then_congr fun b s => ite_iff Iff.rfl ?_
  rw [then_caught (W.get (W.typeOf i.1) "__get__") W.isAttr some none]
  simp only [then_pure]

/-- `unwrap`: an object that is a class, or has no `__wrapped__`, or for which `stop` is true, is the result. Else its `__wrapped__` is next, unless that object has been met or there are as many as the limit of recursion. -/
def UnwrapIs (rec : Nat) (stop : Option U) (first : U) (R : Out (Exc U) ω β) (k : U → ω → Prop) : Nat → U → List U → ω → Prop
  | 0, _, _, s => R = (.error (.py "modelFuel" []), s)
  | n + 1, o, met, s => Both (Not_ (Inst W R o .type)) (Has W R o "__wrapped__") (fun b s => if b then
      let next (s : ω) : Prop := Then (W.get o "__wrapped__" s) R fun x s =>
        if x ∈ met ∨ met.length ≥ rec then Then (W.repr first s) R fun r s => R = (.error (.py "ValueError" (cs "wrapper loop when unwrapping " ++ r)), s) else UnwrapIs rec stop first R k n x (met ++ [x]) s
      match stop with
      | none => next s
      | some f => Then (W.call f [o] s) R fun r s => Then (W.truth r s) R fun t s => if t then k o s else next s
    else k o s) s
theorem unwrap_iff (rec : Nat) (stop : Option U) (first : U) (R : Out (Exc U) ω β) (k : U → ω → Prop) : ∀ (n : Nat) (o : U) (met : List U) (s : ω),
    UnwrapIs W rec stop first R k n o met s ↔ Then (unwrapLoop W stop rec first n o met s) R k
  | 0, _, _, s => by unfold UnwrapIs unwrapLoop; rw [then_err]
  | n + 1, o, met, s => by
    unfold UnwrapIs unwrapLoop Both Not_ Inst
    simp only [then_bind, then_ite, then_pure, and_iff', not_iff', has_iff, then_err, unwrap_iff rec stop first R k n]
    cases stop with
    | none => simp only [then_pure, Bool.false_eq_true, if_false]
    | some f => simp only [then_bind]
def UnwrapIs' (rec : Nat) (i : U × Option U) (s : ω) (R : Out (Exc U) ω β) (k : U → ω → Prop) : Prop := UnwrapIs W rec i.2 i.1 R k (rec + 1) i.1 [i.1] s
theorem unwrapE (rec : Nat) : Only (UnwrapIs' W rec) (unwrap W rec) := only fun i s R k => unwrap_iff W rec i.2 i.1 R k (rec + 1) i.1 [i.1] s

def TraceIs {A : Type} (inner : U → M ω U A) (_ : Unit) (s : ω) (R : Out (Exc U) ω β) (k : A → ω → Prop) : Prop :=
  Then (W.exception s) R fun e s => if e = W.none then Then (inner W.none s) R k else Then (W.get e "__traceback__" s) R fun t s => Then (inner t s) R k
theorem traceE {A : Type} (inner : U → M ω U A) : Only (TraceIs W inner) (fun _ => trace W inner) := only fun _ s R k => by unfold TraceIs trace; simp only [then_bind, then_ite]
def StackIs {A : Type} (outer : U → M ω U A) (_ : Unit) (s : ω) (R : Out (Exc U) ω β) (k : A → ω → Prop) : Prop := Then (W.frame s) R fun f s => Then (outer f s) R k
theorem stackE {A : Type} (outer : U → M ω U A) : Only (StackIs W outer) (fun _ => stack W outer) := only fun _ s R k => by unfold StackIs stack; simp only [then_bind]
/-- One record for each frame, from the first one on, each made before the next frame is read; a false object ends it. -/
def FramesIs {A : Type} (record : U → M ω U A) (next : String) (R : Out (Exc U) ω β) : Nat → U → (List A → ω → Prop) → ω → Prop
  | 0, _, _, s => R = (.error (.py "modelFuel" []), s)
  | n + 1, o, k, s => Then (W.truth o s) R fun t s => if t then Then (record o s) R fun r s => Then (W.get o next s) R fun o s => FramesIs record next R n o (fun l s => k (r :: l) s) s else k [] s
theorem frames_iff {A : Type} (record : U → M ω U A) (next : String) (R : Out (Exc U) ω β) : ∀ (n : Nat) (o : U) (k : List A → ω → Prop) (s : ω), FramesIs W record next R n o k s ↔ Then (frames W record next n o s) R k
  | 0, _, _, s => by unfold FramesIs frames; rw [then_err]
  | n + 1, o, k, s => by unfold FramesIs frames; simp only [then_bind, then_ite, then_pure, frames_iff record next R n]
def FramesIs' {A : Type} (record : U → M ω U A) (next : String) (n : Nat) (o : U) (s : ω) (R : Out (Exc U) ω β) (k : List A → ω → Prop) : Prop := FramesIs W record next R n o k s
theorem framesE {A : Type} (record : U → M ω U A) (next : String) (n : Nat) : Only (FramesIs' W record next n) (frames W record next n) := only fun o s R k => frames_iff W record next R n o k s
end
end PyLean.CoreLibs.InspectMod
