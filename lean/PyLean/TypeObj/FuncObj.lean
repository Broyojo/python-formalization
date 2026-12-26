import PyLean.TypeObj.MethObjWrong

/-!
`func_dealloc` and `cm_descr_get` (`Objects/funcobject.c`, 3.15.2) over arbitrary objects, with the world of `TypeObj/MethObj.lean`:
an object is an identity, and every step that can run Python code is an arbitrary function of the interpreter state.
-/

namespace PyLean.TypeObj.FuncObj

open PyLean PyLean.TypeObj PyLean.TypeObj.ObjProto PyLean.TypeObj.DescrObj PyLean.TypeObj.MethObj

/-- The objects a `PyFunctionObject` owns, Include/cpython/funcobject.h; `none` is `NULL`. -/
structure Fields (α : Type) where
  globals : Option (Ref α) := .none
  builtins : Option (Ref α) := .none
  module : Option (Ref α) := .none
  defaults : Option (Ref α) := .none
  kwdefaults : Option (Ref α) := .none
  doc : Option (Ref α) := .none
  dict : Option (Ref α) := .none
  closure : Option (Ref α) := .none
  annotations : Option (Ref α) := .none
  annotate : Option (Ref α) := .none
  typeparams : Option (Ref α) := .none
  name : Ref α
  qualname : Ref α
  code : Ref α
  deriving Repr, DecidableEq, Inhabited

/-- What `func_dealloc` meets. -/
structure FWorld (σ α : Type) where
  /-- `handle_func_event(PyFunction_EVENT_DESTROY, op, NULL)`: the callbacks of `PyFunction_AddWatcher`, with the exceptions they
  hand to `sys.unraisablehook` -/
  destroyEvent : σ → σ × List (Exn α)
  /-- `_PyObject_ResurrectEnd`: a watcher has kept a reference -/
  resurrected : σ → Bool
  /-- the fields, which a watcher can still change -/
  fields : σ → Fields α
  /-- the release of a reference, which for a last one can run anything -/
  drop : Ref α → σ → σ

variable {σ α : Type}

/-- `func_clear`, Objects/funcobject.c:1184-1215. The empty string that takes the place of the two names is immortal. -/
def funcClear (w : FWorld σ α) (f : Fields α) (s : σ) : σ :=
  let s := xdecref w.drop f.globals s
  let s := xdecref w.drop f.builtins s
  let s := xdecref w.drop f.module s
  let s := xdecref w.drop f.defaults s
  let s := xdecref w.drop f.kwdefaults s
  let s := xdecref w.drop f.doc s
  let s := xdecref w.drop f.dict s
  let s := xdecref w.drop f.closure s
  let s := xdecref w.drop f.annotations s
  let s := xdecref w.drop f.annotate s
  let s := xdecref w.drop f.typeparams s
  let s := w.drop f.name s
  w.drop f.qualname s

/-- `func_dealloc`, Objects/funcobject.c:1218-1234. -/
def funcDealloc (w : FWorld σ α) (weakrefs : List (WRef σ α)) (s : σ) : σ × List (Exn α) :=
  let (s, xs) := w.destroyEvent s
  if w.resurrected s then (s, xs)
  else
    let f := w.fields s
    let (s, ys) := ftClearWeakrefs weakrefs s
    let s := funcClear w f s
    let s := w.drop f.code s
    (s, xs ++ ys)

/-! ### `cm_descr_get` -/

/-- The arguments of `tp_descr_get` after the descriptor: `obj`, `type` or both. `wrap_descr_get` refuses both `NULL`
(`__get__(None, None) is invalid`, Objects/typeobject.c:10406-10410), and C code never passes that. -/
inductive GetArgs (α : Type) where
  | obj (o : Ref α)
  | type (t : Ref α)
  | both (o t : Ref α)
  deriving Repr, DecidableEq, Inhabited

def GetArgs.obj? : GetArgs α → Option (Ref α)
  | .obj o => some o
  | .type _ => .none
  | .both o _ => some o

def GetArgs.type? : GetArgs α → Option (Ref α)
  | .obj _ => .none
  | .type t => some t
  | .both _ t => some t

/-- `PyMethod_New`, Objects/classobject.c:65-84, a new method object or a `MemoryError`. -/
def pyMethodNew (w : MWorld σ α) (s : σ) (func self : Ref α) : Res σ α (Meth α) :=
  match w.oom s with
  | some x => (s, .error x)
  | .none => (s, .ok ⟨func, self⟩)

/-- `cm_descr_get`, Objects/funcobject.c:1535-1541; `callable` is `cm->cm_callable`, which `__init__` can change. -/
def cmDescrGet (w : MWorld σ α) (callable : σ → Ref α → Ref α) (s : σ) (self : Ref α) (a : GetArgs α) : Res σ α (Meth α) :=
  match a.type?, a.obj? with
  | some type, _ => pyMethodNew w s (callable s self) type
  | .none, some obj => pyMethodNew w s (callable s self) (w.typeOf s obj)
  | .none, .none => (s, .ok ⟨callable s self, .none⟩) -- no `GetArgs`

/-! ### The statements -/

abbrev FuncDeallocFn := ∀ {σ α : Type}, FWorld σ α → List (WRef σ α) → σ → σ × List (Exn α)

/-- The order in which a function lets go of its objects. -/
def released (f : Fields α) : List (Ref α) :=
  [f.globals, f.builtins, f.module, f.defaults, f.kwdefaults, f.doc, f.dict, f.closure, f.annotations, f.annotate, f.typeparams,
    some f.name, some f.qualname, some f.code].filterMap id

/-- The watchers first. If one kept the function, nothing else happens. Otherwise the callbacks of all weak references, in their order,
each with the reference already dead, and then the releases; the exceptions of the watchers and of the callbacks, in order, go to
`sys.unraisablehook`. -/
def FuncDeallocSpec (F : FuncDeallocFn) : Prop :=
  ∀ (σ α : Type) (w : FWorld σ α) (l : List (WRef σ α)) (s s1 : σ) (xs : List (Exn α)), w.destroyEvent s = (s1, xs) →
    (w.resurrected s1 = true → F w l s = (s1, xs)) ∧
    (w.resurrected s1 = false →
      let after := l.foldl callback (s1, [])
      F w l s = ((released (w.fields s1)).foldl (fun s o => w.drop o s) after.1, xs ++ after.2))

def FuncDeallocAny : Prop := FuncDeallocSpec @funcDealloc

theorem released_fold (w : FWorld σ α) (f : Fields α) (s : σ) :
    w.drop f.code (funcClear w f s) = (released f).foldl (fun s o => w.drop o s) s := by
  have h : ∀ (l : List (Option (Ref α))) (s : σ),
      (l.filterMap id).foldl (fun s o => w.drop o s) s = l.foldl (fun s o => xdecref w.drop o s) s := by
    intro l
    induction l with
    | nil => intro s; rfl
    | cons o l ih => intro s; cases o <;> simp [xdecref, ih]
  rw [released, h]
  rfl

theorem funcDeallocAny_proven : FuncDeallocAny := by
  intro σ α w l s s1 xs h
  refine ⟨fun hr => ?_, fun hr => ?_⟩
  · simp only [funcDealloc, h, hr, if_true]
  · simp only [funcDealloc, h, hr, ftClear_fold, released_fold, Bool.false_eq_true, if_false]

theorem funcDealloc_unique {F : FuncDeallocFn} (hF : FuncDeallocSpec F) (w : FWorld σ α) (l : List (WRef σ α)) (s : σ) :
    F w l s = funcDealloc w l s := by
  rcases h : w.destroyEvent s with ⟨s1, xs⟩
  have f := hF σ α w l s s1 xs h
  have g := funcDeallocAny_proven σ α w l s s1 xs h
  cases hr : w.resurrected s1 with
  | true => exact (f.1 hr).trans (g.1 hr).symm
  | false => exact (f.2 hr).trans (g.2 hr).symm

abbrev CmGetFn := ∀ {σ α : Type}, MWorld σ α → (σ → Ref α → Ref α) → σ → Ref α → GetArgs α → Res σ α (Meth α)

/-- A new method of the callable that `cm` holds now, bound to `type` when it is given, whatever the object is, and to `type(obj)`
(`Py_TYPE`, not `__class__`) when it is not; or the `MemoryError`. No Python code runs. -/
def CmGetSpec (F : CmGetFn) : Prop :=
  ∀ (σ α : Type) (w : MWorld σ α) (callable : σ → Ref α → Ref α) (s : σ) (cm : Ref α),
    (∀ x a, w.oom s = some x → F w callable s cm a = (s, .error x)) ∧
    (w.oom s = .none →
      (∀ t, F w callable s cm (.type t) = (s, .ok { func := callable s cm, self := t })) ∧
      (∀ o t, F w callable s cm (.both o t) = (s, .ok { func := callable s cm, self := t })) ∧
      (∀ o, F w callable s cm (.obj o) = (s, .ok { func := callable s cm, self := w.typeOf s o })))

def CmGetAny : Prop := CmGetSpec @cmDescrGet

theorem cmGetAny_proven : CmGetAny := by
  intro σ α w callable s cm
  refine ⟨fun x a h => ?_, fun h => ⟨fun t => ?_, fun o t => ?_, fun o => ?_⟩⟩
  · cases a <;> simp only [cmDescrGet, GetArgs.type?, GetArgs.obj?, pyMethodNew, h]
  all_goals simp only [cmDescrGet, GetArgs.type?, GetArgs.obj?, pyMethodNew, h]

theorem cmGet_unique {F : CmGetFn} (hF : CmGetSpec F) (w : MWorld σ α) (callable : σ → Ref α → Ref α) (s : σ) (cm : Ref α) (a : GetArgs α) :
    F w callable s cm a = cmDescrGet w callable s cm a := by
  have f := hF σ α w callable s cm
  have g := cmGetAny_proven σ α w callable s cm
  cases h : w.oom s with
  | some x => exact (f.1 x a h).trans (g.1 x a h).symm
  | none =>
    cases a with
    | type t => exact ((f.2 h).1 t).trans ((g.2 h).1 t).symm
    | both o t => exact ((f.2 h).2.1 o t).trans ((g.2 h).2.1 o t).symm
    | obj o => exact ((f.2 h).2.2 o).trans ((g.2 h).2.2 o).symm

/-! ### Wrong functions -/

namespace Wrong

/-- The objects are released before the callbacks run. -/
def releaseFirst : FuncDeallocFn := fun w l s =>
  let (s, xs) := w.destroyEvent s
  if w.resurrected s then (s, xs)
  else
    let f := w.fields s
    let s := w.drop f.code (funcClear w f s)
    let (s, ys) := clearWeakRefs l s
    (s, xs ++ ys)
/-- No callback runs. -/
def noCallbacks : FuncDeallocFn := fun w _ s => funcDealloc w [] s
/-- A function kept by a watcher is taken apart nonetheless. -/
def ignoresResurrection : FuncDeallocFn := fun w l s => funcDealloc { w with resurrected := fun _ => false } l s
/-- The callbacks still get the function. -/
def alive : FuncDeallocFn := fun {σ α} w l s =>
  funcDealloc w (l.map fun (r : WRef σ α) => match r with | .cb f => .cb fun _ s => f true s | r => r) s
/-- The watchers are told last. -/
def eventLast : FuncDeallocFn := fun w l s =>
  let (s, xs) := funcDealloc { w with destroyEvent := fun s => (s, []) } l s
  let (s, ys) := w.destroyEvent s
  (s, xs ++ ys)
/-- The code is released first. -/
def codeFirst : FuncDeallocFn := fun w l s =>
  funcDealloc { w with fields := fun s => let f := w.fields s; { f with globals := some f.code, code := f.globals.getD .none } } l s

/-- The log. A watcher logs 1 and keeps the function when `keep`; a release logs the number of the object. -/
def fw (keep : Bool) : FWorld (List Nat) Nat where
  destroyEvent s := (1 :: s, [])
  resurrected _ := keep
  fields _ := { globals := some (.obj 20), name := .obj 21, qualname := .obj 22, code := .obj 23 }
  drop o s := match o with | .obj n => n :: s | _ => s

def logs (n : Nat) : WRef (List Nat) Nat := .cb fun live s => ((if live then 100 + n else n) :: s, .none)

theorem not_releaseFirst : ¬ FuncDeallocSpec @releaseFirst := fun h => by
  have := funcDealloc_unique h (fw false) [logs 5] []; revert this; decide
theorem not_noCallbacks : ¬ FuncDeallocSpec @noCallbacks := fun h => by
  have := funcDealloc_unique h (fw false) [logs 5] []; revert this; decide
theorem not_ignoresResurrection : ¬ FuncDeallocSpec @ignoresResurrection := fun h => by
  have := funcDealloc_unique h (fw true) [logs 5] []; revert this; decide
theorem not_alive : ¬ FuncDeallocSpec @alive := fun h => by
  have := funcDealloc_unique h (fw false) [logs 5] []; revert this; decide
theorem not_eventLast : ¬ FuncDeallocSpec @eventLast := fun h => by
  have := funcDealloc_unique h (fw false) [logs 5] []; revert this; decide
theorem not_codeFirst : ¬ FuncDeallocSpec @codeFirst := fun h => by
  have := funcDealloc_unique h (fw false) [logs 5] []; revert this; decide

/-- `type` is ignored. -/
def ignoresType : CmGetFn := fun w c s cm a =>
  match a with | .both o _ => cmDescrGet w c s cm (.obj o) | a => cmDescrGet w c s cm a
/-- Bound to the object, as a function is. -/
def bindsObject : CmGetFn := fun w c s cm a =>
  match a with | .both o _ | .obj o => cmDescrGet w c s cm (.type o) | a => cmDescrGet w c s cm a
/-- Bound to `obj.__class__`. -/
def bindsClass : CmGetFn := fun w c s cm a =>
  match a with | .obj o => cmDescrGet w c s cm (.type (w.pyClass s o)) | a => cmDescrGet w c s cm a
/-- The method is of the `classmethod` itself. -/
def bindsSelf : CmGetFn := fun w _ s cm a => cmDescrGet w (fun _ cm => cm) s cm a

/-- What the result holds; the state is the same. -/
def got (r : Res (List Nat) Nat (Meth Nat)) : Option (Meth Nat) := match r.2 with | .ok m => some m | _ => .none

def held (_ : List Nat) (_ : Ref Nat) : Ref Nat := .obj 30

theorem not_ignoresType : ¬ CmGetSpec @ignoresType := fun h => by
  have := congrArg got (cmGet_unique h MethObj.Wrong.w0 held [] (.obj 50) (.both (.obj 1) (.obj 7))); revert this; decide +kernel
theorem not_bindsObject : ¬ CmGetSpec @bindsObject := fun h => by
  have := congrArg got (cmGet_unique h MethObj.Wrong.w0 held [] (.obj 50) (.obj (.obj 1))); revert this; decide +kernel
theorem not_bindsClass : ¬ CmGetSpec @bindsClass := fun h => by
  have := congrArg got (cmGet_unique h MethObj.Wrong.w0 held [] (.obj 50) (.obj (.obj 1))); revert this; decide +kernel
theorem not_bindsSelf : ¬ CmGetSpec @bindsSelf := fun h => by
  have := congrArg got (cmGet_unique h MethObj.Wrong.w0 held [] (.obj 50) (.type (.obj 7))); revert this; decide +kernel

end Wrong

end PyLean.TypeObj.FuncObj
