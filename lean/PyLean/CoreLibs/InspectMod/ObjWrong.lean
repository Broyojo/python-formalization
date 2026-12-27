import PyLean.CoreLibs.InspectMod.ObjRows

/-! Wrong functions for ObjRows.lean, in a small outside, and laws about objects whose answers do not change. -/

namespace PyLean.CoreLibs.InspectMod

open PyLean PyLean.CoreLibs.Cli

/-! ### A small outside -/

def Cls.num : Cls → Nat
  | .module => 10 | .type => 11 | .method => 12 | .function => 13 | .asyncGen => 14 | .generator => 15 | .coroutine => 16 | .traceback => 17 | .frame => 18 | .code => 19 | .builtin => 20 | .methodWrapper => 21
  | .member => 22 | .getset => 23 | .awaitable => 24 | .singledispatchGet => 25 | .classmethodDescr => 26 | .wrapperDescr => 27 | .str => 28 | .tuple => 29 | .dict => 30 | .genericAlias => 31 | .forwardRef => 32
/-- The attributes of the objects. 0 is None, 4 the empty tuple, 5 the mark; 10 to 32 are one object for each class; 40 to 42 are descriptors, 44 and 45 are like a function, 50 and 51 wrap each other, 52 and 53 wrap a function,
70 to 74 are classes. The type of `o` is `100 + o`. -/
def attrs : List ((Nat × String) × Nat) := [((12, "__func__"), 13), ((13, "__code__"), 19), ((19, "co_flags"), 60), ((15, "gi_code"), 19), ((10, "__path__"), 28), ((15, "gi_frame"), 18), ((14, "ag_frame"), 0), ((16, "cr_frame"), 18),
  ((18, "f_locals"), 30), ((140, "__get__"), 91), ((141, "__get__"), 91), ((141, "__set__"), 91), ((142, "__delete__"), 91), ((50, "__wrapped__"), 51), ((51, "__wrapped__"), 50), ((52, "__wrapped__"), 53), ((53, "__wrapped__"), 13),
  ((44, "__name__"), 28), ((44, "__code__"), 19), ((44, "__defaults__"), 0), ((44, "__kwdefaults__"), 30), ((45, "__name__"), 28), ((45, "__code__"), 19), ((45, "__kwdefaults__"), 0), ((13, "_is_coroutine_marker"), 5), ((44, "_is_coroutine_marker"), 28),
  ((70, "__flags__"), 61), ((71, "__flags__"), 62), ((72, "__flags__"), 62), ((73, "__flags__"), 62), ((74, "__flags__"), 62), ((72, "__abstractmethods__"), 87), ((72, "__dict__"), 80), ((73, "__dict__"), 80), ((74, "__dict__"), 82),
  ((71, "__dict__"), 80), ((74, "__bases__"), 83), ((73, "__bases__"), 82), ((81, "__isabstractmethod__"), 1), ((84, "__abstractmethods__"), 85), ((90, "__traceback__"), 17), ((17, "tb_next"), 34), ((34, "tb_next"), 0), ((13, "__mro__"), 29)]
def lists : List (Nat × List Nat) := [(80, [81]), (83, [84]), (85, [86])]
def nameNum (s : String) : Nat := (cs s).foldl (fun a c => (a * 31 + c) % 100003) 0
def isAttrErr : Exc Nat → Bool | .py "AttributeError" _ => true | _ => false
def look (c : Nat) (k : List Nat) (r : Option Nat) : M Sm Nat Nat := match r with
  | some x => op c k x
  | none => do let _ ← op c k 0; err "AttributeError" []
def V : I Sm Nat where
  none := 0
  typeObj := 1
  objectObj := 2
  void := 3
  empty := 4
  mark := 5
  isinst o c := op 10 [o, c.num] (if o ≥ 70 ∧ o < 75 then c = .type else o = c.num)
  typeOf o := 100 + o
  get o n := look 11 [o, nameNum n] (attrs.lookup (o, n))
  isAttr := isAttrErr
  flag o f := op 12 [o] (o = 60 ∧ f = .generator ∨ o = 61)
  truth o := op 13 [o] (o ≠ 0)
  callable o := o ≠ 10
  repr o := op 14 [o] [60, o]
  set o n v := op 15 [o, nameNum n, v] ()
  unPartial o := op 16 [o] (if o = 46 then 13 else o)
  unPartialmethod o := op 17 [o] (if o = 47 then 12 else o)
  isABCMeta t := op 18 [t] (t ≥ 172)
  values o := op 19 [o] ((lists.lookup o).getD [])
  iter o := op 20 [o] ((lists.lookup o).getD [])
  getO o n := look 21 [o, n] (if o = 74 then some 81 else none)
  frame := op 22 [] 18
  exception := op 23 [] 90
  call f a := op 24 (f :: a) (if f = 92 then 0 else 28)
def s0 : Sm := {}

/-- Wrong for a body `isinstance(object, C)`: the class of the object itself is compared, as `type(object) is C` would, for a class C2; it is negated; an exception is False. -/
theorem isAWrong (c : Cls) : (∀ c' : Cls, c ≠ c' → ¬ Only (IsAIs V c) (isA V c')) ∧ ¬ Only (IsAIs V c) (fun o => not_ (isA V c o)) ∧ ¬ Only (IsAIs V c) (fun o => tryX (isA V c o) fun _ => some (pure false)) :=
  ⟨fun c' h => notOnly (isAE V c) 0 s0 (by revert h; cases c <;> cases c' <;> decide +kernel), notOnly (isAE V c) 0 s0 (by cases c <;> decide +kernel), notOnly (isAE V c) 0 { fail := [10] } (by cases c <;> decide +kernel)⟩
/-- Wrong `ispackage`: every module; `__path__` alone; the attribute is read first. -/
theorem packageWrong : ¬ Only (PackageIs V) (isA V .module) ∧ ¬ Only (PackageIs V) (fun o => hasA V o "__path__") ∧ ¬ Only (PackageIs V) (fun o => and_ (hasA V o "__path__") (isA V .module o)) :=
  ⟨notOnly (packageE V) 10 s0 (by decide +kernel), notOnly (packageE V) 10 s0 (by decide +kernel), notOnly (packageE V) 10 s0 (by decide +kernel)⟩
/-- Wrong `ismethoddescriptor`: `__set__` or `__delete__` does not matter; a function passes; the object is asked and not its type. -/
theorem methodDescrWrong : ¬ Only (MethodDescrIs V) (fun o => and_ (not_ (isPlain V o)) (hasA V (V.typeOf o) "__get__")) ∧ ¬ Only (MethodDescrIs V) (fun o => and_ (hasA V (V.typeOf o) "__get__") (pure true)) ∧
    ¬ Only (MethodDescrIs V) (isMethodDescr { V with typeOf := id }) :=
  ⟨notOnly (methodDescrE V) 41 s0 (by decide +kernel), notOnly (methodDescrE V) 13 s0 (by decide +kernel), notOnly (methodDescrE V) 40 s0 (by decide +kernel)⟩
/-- Wrong `isdatadescriptor`: `__delete__` does not matter; `__get__` is needed; the object is asked and not its type. -/
theorem dataDescrWrong : ¬ Only (DataDescrIs V) (fun o => and_ (not_ (isPlain V o)) (hasA V (V.typeOf o) "__set__")) ∧ ¬ Only (DataDescrIs V) (fun o => and_ (hasA V (V.typeOf o) "__get__") (isDataDescr V o)) ∧
    ¬ Only (DataDescrIs V) (isDataDescr { V with typeOf := id }) :=
  ⟨notOnly (dataDescrE V) 42 s0 (by decide +kernel), notOnly (dataDescrE V) 42 s0 (by decide +kernel), notOnly (dataDescrE V) 41 s0 (by decide +kernel)⟩
/-- Wrong `isroutine`: no method descriptors; functions first; no method wrappers. -/
theorem routineWrong : ¬ Only (RoutineIs V) (fun o => or_ (isA V .builtin o) (or_ (isPlain V o) (isA V .methodWrapper o))) ∧ ¬ Only (RoutineIs V) (fun o => or_ (isA V .function o) (isRoutine V o)) ∧
    ¬ Only (RoutineIs V) (fun o => or_ (isA V .builtin o) (or_ (isA V .function o) (or_ (isA V .method o) (isMethodDescr V o)))) :=
  ⟨notOnly (routineE V) 40 s0 (by decide +kernel), notOnly (routineE V) 13 s0 (by decide +kernel), notOnly (routineE V) 21 s0 (by decide +kernel)⟩
/-- Wrong `isawaitable`: every generator; no generators; only the abstract class. -/
theorem awaitableWrong : ¬ Only (AwaitableIs V) (fun o => or_ (V.isinst o .coroutine) (or_ (V.isinst o .generator) (V.isinst o .awaitable))) ∧ ¬ Only (AwaitableIs V) (fun o => or_ (V.isinst o .coroutine) (V.isinst o .awaitable)) ∧
    ¬ Only (AwaitableIs V) (fun o => V.isinst o .awaitable) :=
  ⟨notOnly (awaitableE V) 15 s0 (by decide +kernel), notOnly (awaitableE V) 15 s0 (by decide +kernel), notOnly (awaitableE V) 16 s0 (by decide +kernel)⟩
/-- Wrong `_signature_is_builtin`: `type` is left out; wrapper descriptors only if they are method descriptors; builtins only. -/
theorem sigBuiltinWrong : ¬ Only (SigBuiltinIs V) (fun o => or_ (isA V .builtin o) (or_ (isMethodDescr V o) (sigIsBuiltin.nonUser V o))) ∧ ¬ Only (SigBuiltinIs V) (fun o => or_ (isA V .builtin o) (isMethodDescr V o)) ∧
    ¬ Only (SigBuiltinIs V) (isA V .builtin) :=
  ⟨notOnly (sigBuiltinE V) 1 s0 (by decide +kernel), notOnly (sigBuiltinE V) 27 s0 (by decide +kernel), notOnly (sigBuiltinE V) 40 s0 (by decide +kernel)⟩
/-- Wrong `_signature_is_functionlike`: a missing `__defaults__` is None; `__code__` alone is enough; classes are asked too. -/
theorem functionlikeWrong : ¬ Only (FunctionlikeIs V) (sigIsFunctionlike { V with void := 0 }) ∧ ¬ Only (FunctionlikeIs V) (fun o => do V.isinst (← getD V o "__code__" V.none) .code) ∧
    ¬ Only (FunctionlikeIs V) (fun o => do let _ ← getD V o "__name__" V.none; sigIsFunctionlike V o) :=
  ⟨notOnly (functionlikeE V) 45 s0 (by decide +kernel), notOnly (functionlikeE V) 45 s0 (by decide +kernel), notOnly (functionlikeE V) 11 s0 (by decide +kernel)⟩
/-- Wrong `_has_code_flag`: methods are not unwrapped; partial objects are not; partialmethod objects are not; only real functions. -/
theorem codeFlagWrong : ¬ Only (CodeFlagIs V 9) (fun i => do if ← isA V .function i.1 then hasCodeFlag V 9 i else pure false) ∧ ¬ Only (CodeFlagIs V 9) (hasCodeFlag { V with unPartial := fun o => op 16 [o] o } 9) ∧
    ¬ Only (CodeFlagIs V 9) (hasCodeFlag { V with unPartialmethod := fun o => op 17 [o] o } 9) ∧ ¬ Only (CodeFlagIs V 9) (hasCodeFlag { V with callable := fun _ => false } 9) :=
  ⟨notOnly (codeFlagE V 9) (12, .generator) s0 (by decide +kernel), notOnly (codeFlagE V 9) (46, .generator) s0 (by decide +kernel), notOnly (codeFlagE V 9) (47, .generator) s0 (by decide +kernel),
    notOnly (codeFlagE V 9) (44, .generator) s0 (by decide +kernel)⟩
/-- Wrong `isgeneratorfunction` and `isasyncgenfunction`: the flag of the other; always False; methods and partial objects are not unwrapped. -/
theorem flagFunctionWrong : ¬ Only (fun o => CodeFlagIs V 9 (o, .generator)) (isAsyncGenFunction V 9) ∧ ¬ Only (fun o => CodeFlagIs V 9 (o, .generator)) isNever ∧
    ¬ Only (fun o => CodeFlagIs V 9 (o, .generator)) (fun o => do if ← isA V .function o then isGenFunction V 9 o else pure false) ∧
    ¬ Only (fun o => CodeFlagIs V 9 (o, .asyncGenerator)) (isGenFunction V 9) ∧ ¬ Only (fun o => CodeFlagIs V 9 (o, .asyncGenerator)) isNever ∧
    ¬ Only (fun o => CodeFlagIs V 9 (o, .asyncGenerator)) (fun o => do if ← isA V .function o then isAsyncGenFunction V 9 o else pure false) :=
  ⟨notOnly (genFunctionE V 9) 13 s0 (by decide +kernel), notOnly (genFunctionE V 9) 13 s0 (by decide +kernel), notOnly (genFunctionE V 9) 12 s0 (by decide +kernel), notOnly (asyncGenFunctionE V 9) 13 s0 (by decide +kernel),
    notOnly (asyncGenFunctionE V 9) 13 s0 (by decide +kernel), notOnly (asyncGenFunctionE V 9) 12 s0 (by decide +kernel)⟩
/-- Wrong `_has_coroutine_mark`: any true mark will do; methods are not unwrapped; the mark is on the partial object. Wrong `iscoroutinefunction`: only the flag; only the mark; the mark first. -/
theorem markWrong : ¬ Only (MarkIs V 9) (fun o => do let f ← unMethod V 9 o; let f ← V.unPartial f; hasA V f "_is_coroutine_marker") ∧ ¬ Only (MarkIs V 9) (fun o => do let f ← V.unPartial o; let m ← getD V f "_is_coroutine_marker" 0; pure (m = 5)) ∧
    ¬ Only (MarkIs V 9) (fun o => do let f ← unMethod V 9 o; let m ← getD V f "_is_coroutine_marker" 0; pure (m = 5)) ∧
    ¬ Only (CoroFunctionIs V 9) (fun o => hasCodeFlag V 9 (o, .coroutine)) ∧ ¬ Only (CoroFunctionIs V 9) (hasMark V 9) ∧ ¬ Only (CoroFunctionIs V 9) (fun o => or_ (hasMark V 9 o) (hasCodeFlag V 9 (o, .coroutine))) :=
  ⟨notOnly (markE V 9) 44 s0 (by decide +kernel), notOnly (markE V 9) 12 s0 (by decide +kernel), notOnly (markE V 9) 46 s0 (by decide +kernel),
    notOnly (coroFunctionE V 9) 13 s0 (by decide +kernel), notOnly (coroFunctionE V 9) 13 s0 (by decide +kernel), notOnly (coroFunctionE V 9) 13 s0 (by decide +kernel)⟩
/-- Wrong `markcoroutinefunction`: the mark on the method; the method is given back; another mark. -/
theorem markCoroWrong : ¬ Only (MarkCoroIs V) (fun o => do V.set o "_is_coroutine_marker" 5; pure o) ∧ ¬ Only (MarkCoroIs V) (fun o => do let _ ← markCoro V o; pure o) ∧ ¬ Only (MarkCoroIs V) (markCoro { V with mark := 1 }) :=
  ⟨notOnly (markCoroE V) 12 s0 (by decide +kernel), notOnly (markCoroE V) 12 s0 (by decide +kernel), notOnly (markCoroE V) 12 s0 (by decide +kernel)⟩
/-- Wrong `isabstract`: only the flag; the bases are not looked at; `__abstractmethods__` is not looked at; the dict is looked at for every metaclass. -/
theorem abstractWrong : ¬ Only (AbstractIs V) (fun o => and_ (V.isinst o .type) (do V.flag (← V.get o "__flags__") .isAbstract)) ∧ ¬ Only (AbstractIs V) (isAbstract { V with iter := fun _ => pure [] }) ∧
    ¬ Only (AbstractIs V) (isAbstract { V with get := fun o n => if n = "__abstractmethods__" then err "AttributeError" [] else V.get o n }) ∧ ¬ Only (AbstractIs V) (isAbstract { V with isABCMeta := fun _ => pure true }) :=
  ⟨notOnly (abstractE V) 73 s0 (by decide +kernel), notOnly (abstractE V) 74 s0 (by decide +kernel), notOnly (abstractE V) 72 s0 (by decide +kernel), notOnly (abstractE V) 71 s0 (by decide +kernel)⟩
/-- Wrong for a body `return object.name`: another name; no exception for an object without it; the object itself. -/
theorem attrWrong : ¬ Only (AttrIs V "__mro__") (attr V "__bases__") ∧ ¬ Only (AttrIs V "__mro__") (fun o => getD V o "__mro__" 0) ∧ ¬ Only (AttrIs V "__mro__") pure ∧
    ¬ Only (AttrIs V "f_lineno") (attr V "tb_lineno") ∧ ¬ Only (AttrIs V "gi_state") (attr V "cr_state") ∧ ¬ Only (AttrIs V "cr_state") (attr V "gi_state") ∧ ¬ Only (AttrIs V "ag_state") (attr V "gi_state") :=
  ⟨notOnly (attrE V _) 13 s0 (by decide +kernel), notOnly (attrE V _) 0 s0 (by decide +kernel), notOnly (attrE V _) 13 s0 (by decide +kernel), notOnly (attrE V _) 0 s0 (by decide +kernel), notOnly (attrE V _) 0 s0 (by decide +kernel),
    notOnly (attrE V _) 0 s0 (by decide +kernel), notOnly (attrE V _) 0 s0 (by decide +kernel)⟩
def genW : String := " is not a Python generator"
def agenW : String := " is not a Python async generator"
/-- Wrong `getgeneratorlocals`: what is no generator has no locals; no frame is an exception; the frame itself. Wrong `getasyncgenlocals`: the text of the other; the class of the other; None is asked for its locals. Wrong
`getcoroutinelocals`: only for coroutines; the frame is read twice; the frame itself. -/
theorem localsWrong : ¬ Only (GenLocalsIs V .generator genW "gi_frame") (fun o => do if ← isA V .generator o then genLocals V .generator genW "gi_frame" o else pure none) ∧
    ¬ Only (GenLocalsIs V .generator genW "gi_frame") (fun o => do let _ ← V.get o "gi_frame"; genLocals V .generator genW "gi_frame" o) ∧ ¬ Only (GenLocalsIs V .generator genW "gi_frame") (fun o => do pure (some (← V.get o "gi_frame"))) ∧
    ¬ Only (GenLocalsIs V .asyncGen agenW "ag_frame") (genLocals V .asyncGen genW "ag_frame") ∧ ¬ Only (GenLocalsIs V .asyncGen agenW "ag_frame") (genLocals V .generator agenW "ag_frame") ∧
    ¬ Only (GenLocalsIs V .asyncGen agenW "ag_frame") (fun o => do pure (some (← V.get (← V.get o "ag_frame") "f_locals"))) ∧
    ¬ Only (CoroLocalsIs V) (fun o => do if ← isA V .coroutine o then coroLocals V o else err "TypeError" []) ∧ ¬ Only (CoroLocalsIs V) (genLocals V .coroutine "" "cr_frame") ∧ ¬ Only (CoroLocalsIs V) (fun o => do pure (some (← V.get o "cr_frame"))) :=
  ⟨notOnly (genLocalsE V _ _ _) 0 s0 (by decide +kernel), notOnly (genLocalsE V _ _ _) 0 s0 (by decide +kernel), notOnly (genLocalsE V _ _ _) 15 s0 (by decide +kernel), notOnly (genLocalsE V _ _ _) 0 s0 (by decide +kernel),
    notOnly (genLocalsE V _ _ _) 0 s0 (by decide +kernel), notOnly (genLocalsE V _ _ _) 14 s0 (by decide +kernel), notOnly (coroLocalsE V) 0 s0 (by decide +kernel), notOnly (coroLocalsE V) 16 s0 (by decide +kernel), notOnly (coroLocalsE V) 16 s0 (by decide +kernel)⟩
/-- Wrong `_descriptor_get`: a class is asked too; the type of the object is not passed; without `__get__` it is an exception. -/
theorem descrGetWrong : ¬ Only (DescrGetIs V) (fun i => do let g ← V.get (V.typeOf i.1) "__get__"; V.call g [i.1, i.2, V.typeOf i.2]) ∧
    ¬ Only (DescrGetIs V) (fun i => do if ← isA V .type i.1 then pure i.1 else let g ← V.get (V.typeOf i.1) "__get__"; V.call g [i.1, i.2]) ∧ ¬ Only (DescrGetIs V) (fun i => pure i.1) :=
  ⟨notOnly (descrGetE V) (11, 0) s0 (by decide +kernel), notOnly (descrGetE V) (40, 0) s0 (by decide +kernel), notOnly (descrGetE V) (40, 0) s0 (by decide +kernel)⟩
/-- Wrong `unwrap`: one step only; `stop` is not asked; a loop ends without an error; the error has the object where the loop was seen; `stop` is asked for the last object too. -/
theorem unwrapWrong : ¬ Only (UnwrapIs' V 9) (fun i => do if ← hasA V i.1 "__wrapped__" then V.get i.1 "__wrapped__" else pure i.1) ∧ ¬ Only (UnwrapIs' V 9) (fun i => unwrap V 9 (i.1, none)) ∧
    ¬ Only (UnwrapIs' V 9) (fun i => tryX (unwrap V 9 i) fun _ => some (pure i.1)) ∧ ¬ Only (UnwrapIs' V 9) (fun i => unwrapLoop V i.2 9 51 10 i.1 [i.1]) ∧
    ¬ Only (UnwrapIs' V 9) (fun i => do let r ← unwrap V 9 i; match i.2 with | some f => do let _ ← V.call f [r]; pure r | none => pure r) :=
  ⟨notOnly (unwrapE V 9) (52, none) s0 (by decide +kernel), notOnly (unwrapE V 9) (52, some 91) s0 (by decide +kernel), notOnly (unwrapE V 9) (50, none) s0 (by decide +kernel), notOnly (unwrapE V 9) (50, none) s0 (by decide +kernel),
    notOnly (unwrapE V 9) (13, some 92) s0 (by decide +kernel)⟩
def rec1 (o : Nat) : M Sm Nat Nat := op 30 [o] (o + 1000)
/-- Wrong `trace`: the exception itself; nothing without an exception; the frame of the caller. Wrong `stack`: the frame is given as it is; the traceback of the exception; no call. Wrong loops: the first record only; the next frame
is read before the record is made; None has a record too. -/
theorem framesWrong : ¬ Only (TraceIs V rec1) (fun _ => do rec1 (← V.exception)) ∧ ¬ Only (TraceIs { V with exception := pure 0 } rec1) (fun _ => pure 0) ∧ ¬ Only (TraceIs V rec1) (fun _ => stack V rec1) ∧
    ¬ Only (StackIs V rec1) (fun _ => V.frame) ∧ ¬ Only (StackIs V rec1) (fun _ => trace V rec1) ∧ ¬ Only (StackIs V rec1) (fun _ => rec1 18) ∧
    ¬ Only (FramesIs' V rec1 "tb_next" 9) (fun o => do pure [← rec1 o]) ∧ ¬ Only (FramesIs' V rec1 "tb_next" 9) (fun o => do let _ ← getD V o "tb_next" 0; frames V rec1 "tb_next" 9 o) ∧
    ¬ Only (FramesIs' V rec1 "tb_next" 9) (fun o => do let l ← frames V rec1 "tb_next" 9 o; pure (l ++ [0])) ∧ ¬ Only (FramesIs' V rec1 "tb_next" 9) (frames V rec1 "f_back" 9) :=
  ⟨notOnly (traceE V rec1) () s0 (by decide +kernel), notOnly (traceE _ rec1) () s0 (by decide +kernel), notOnly (traceE V rec1) () s0 (by decide +kernel), notOnly (stackE V rec1) () s0 (by decide +kernel),
    notOnly (stackE V rec1) () s0 (by decide +kernel), notOnly (stackE V rec1) () s0 (by decide +kernel), notOnly (framesE V rec1 _ 9) 17 s0 (by decide +kernel), notOnly (framesE V rec1 _ 9) 17 s0 (by decide +kernel),
    notOnly (framesE V rec1 _ 9) 17 s0 (by decide +kernel), notOnly (framesE V rec1 _ 9) 17 s0 (by decide +kernel)⟩

/-! ### Laws -/

/-- The answers of `o` do not change and nothing raises: `c` are its classes, `h` the special methods of its type. -/
structure Calm {ω U : Type} (W : I ω U) (o : U) (c : Cls → Bool) (h : String → Bool) : Prop where
  inst : ∀ x s, W.isinst o x s = (.ok (c x), s)
  has_ : ∀ n s, h n = true → ∃ v, W.get (W.typeOf o) n s = (.ok v, s)
  hasNot : ∀ n s, h n = false → ∃ e, W.get (W.typeOf o) n s = (.error e, s) ∧ W.isAttr e = true
section
variable {ω U : Type} [DecidableEq U] {W : I ω U} {o : U} {c : Cls → Bool} {h : String → Bool}
theorem calm_has (H : Calm W o c h) (n : String) (s : ω) : hasA W (W.typeOf o) n s = (.ok (h n), s) := by
  unfold hasA tryX
  rw [bind_run]
  cases hn : h n with
  | true => obtain ⟨v, e⟩ := H.has_ n s hn; rw [e]; rfl
  | false => obtain ⟨x, e, ha⟩ := H.hasNot n s hn; rw [e]; simp [ha, pure_run]
theorem calm_plain (H : Calm W o c h) (s : ω) : isPlain W o s = (.ok (c .type || (c .method || c .function)), s) := by
  unfold isPlain or_ isA
  simp only [bind_run, H.inst]
  cases c .type <;> simp [bind_run, H.inst, pure_run]
  cases c .method <;> simp [bind_run, H.inst, pure_run]
theorem calm_md (H : Calm W o c h) (s : ω) : isMethodDescr W o s = (.ok (!(c .type || (c .method || c .function)) && (h "__get__" && (!h "__set__" && !h "__delete__"))), s) := by
  unfold isMethodDescr
  rw [bind_run, calm_plain H]
  dsimp only
  cases (c .type || (c .method || c .function)) with
  | true => simp [pure_run]
  | false =>
    simp only [and_, not_, bind_run, calm_has H, pure_run, Bool.false_eq_true, if_false]
    cases h "__get__" <;> simp [bind_run, calm_has H, pure_run]
    cases h "__set__" <;> simp [bind_run, calm_has H, pure_run]
theorem calm_dd (H : Calm W o c h) (s : ω) : isDataDescr W o s = (.ok (!(c .type || (c .method || c .function)) && (h "__set__" || h "__delete__")), s) := by
  unfold isDataDescr
  rw [bind_run, calm_plain H]
  dsimp only
  cases (c .type || (c .method || c .function)) with
  | true => simp [pure_run]
  | false =>
    simp only [or_, bind_run, calm_has H, Bool.false_eq_true, if_false]
    cases h "__set__" <;> simp [calm_has H, pure_run]
/-- An object is not both a method descriptor and a data descriptor, and a class, method or function is neither. A method descriptor is a routine. -/
def DescrLaw : Prop := ∀ (ω U : Type) (_ : DecidableEq U) (W : I ω U) (o : U) (c : Cls → Bool) (h : String → Bool), Calm W o c h → ∀ s, ∃ m d r, isMethodDescr W o s = (.ok m, s) ∧ isDataDescr W o s = (.ok d, s) ∧
  isRoutine W o s = (.ok r, s) ∧ ¬ (m = true ∧ d = true) ∧ ((c .type || (c .method || c .function)) = true → m = false ∧ d = false) ∧ (m = true → r = true)
theorem calm_routine (H : Calm W o c h) (s : ω) : isRoutine W o s =
    (.ok (c .builtin || (c .function || (c .method || (!(c .type || (c .method || c .function)) && (h "__get__" && (!h "__set__" && !h "__delete__")) || (c .methodWrapper || c .singledispatchGet))))), s) := by
  unfold isRoutine or_ isA
  simp only [bind_run, H.inst]
  cases c .builtin <;> simp [bind_run, H.inst, pure_run]
  cases hf : c .function <;> simp [bind_run, H.inst, pure_run, hf]
  cases hm : c .method <;> simp [bind_run, H.inst, pure_run, calm_md H, hf, hm]
  split
  · rename_i hh; simp [pure_run, hh]
  · rename_i hh; simp only [bind_run, H.inst, hh, decide_false, Bool.false_or]
    cases c .methodWrapper <;> simp [H.inst, pure_run] <;> intros <;> simp_all
theorem descrLaw_proven : DescrLaw := fun _ _ _ _ _ _ _ H s => ⟨_, _, _, calm_md H s, calm_dd H s, calm_routine H s, by simp; intros; simp_all, by intro h; simp [h], by intro h; rw [h]; simp⟩
end
end PyLean.CoreLibs.InspectMod
