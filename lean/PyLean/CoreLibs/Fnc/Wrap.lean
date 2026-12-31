import PyLean.CoreLibs.Blt.World
import PyLean.CoreLibs.Mobj.ObjLaws

/-! classmethod and staticmethod, Objects/funcobject.c:1378-1472, 1535-1740 and 1799-2020, CPython 3.15.2: the functions as they are written, and their laws. Programs, steps and laws are written as in Blt/Base.lean. -/

namespace PyLean.CoreLibs.Fnc

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Mobj

variable {O E S α β : Type}

/-- What the two types ask the rest of the interpreter for -/
structure WrEnv (O E S : Type) where
  none : O
  ofBool : Bool → O
  isAttrErr : E → Bool
  isKeyErr : E → Bool
  /-- cm_callable or sm_callable now (NULL only in a new object), and a store of it -/
  func : O → S → Option O
  setFunc : O → O → S → S
  /-- &PyClassMethod_Type, &PyStaticMethod_Type -/
  classmethodT : O
  staticmethodT : O
  /-- PyType_GenericAlloc(): a new object of the type, whose function is NULL -/
  alloc : O → S → O × S
  /-- the size of a dict -/
  dictLen : O → S → Nat
  /-- PyObject_GetOptionalAttr(), PyObject_GetAttr(), PyObject_SetAttr(), PyObject_IsTrue(), `%R`, PyObject_Call() with the arguments and a dict or NULL -/
  optAttr : O → String → Op E S (Option O)
  getAttr : O → String → Op E S O
  setAttr : O → String → O → Op E S Unit
  isTrue : O → Op E S Bool
  repr : O → Op E S String
  call : O → List O → Option O → Op E S O
  /-- PyCallable_Check(), which the C code does not ask for -/
  callable : O → Bool
  /-- Py_TYPE(), and PyMethod_New() with a function and what it is bound to -/
  typeOf : O → S → O
  method : O → O → S → O × S
  /-- PyObject_GenericGetDict(), PyDict_GetItemRef(), PyDict_SetItem(), PyDict_DelItem() -/
  dict : O → Op E S O
  dictGet : O → String → Op E S (Option O)
  dictSet : O → String → O → Op E S Unit
  dictDel : O → String → Op E S Unit

/-- functools_copy_attr() (:1378-1387) -/
def copyAttr_ (N : WrEnv O E S) (wrapper wrapped : O) (name : String) : L E S Unit := do
  match ← op (N.optAttr wrapped name) with
  | none => return ()
  | some v => op (N.setAttr wrapper name v)
/-- functools_wraps() (:1391-1407) -/
def wraps_ (N : WrEnv O E S) (wrapper wrapped : O) : L E S Unit := do
  let _ ← copyAttr_ N wrapper wrapped "__module__"
  let _ ← copyAttr_ N wrapper wrapped "__name__"
  let _ ← copyAttr_ N wrapper wrapped "__qualname__"
  let _ ← copyAttr_ N wrapper wrapped "__doc__"
  return ()
/-- descriptor_get_wrapped_attribute() (:1412-1439) -/
def getWrapped_ (N : WrEnv O E S) (wrapped obj : O) (name : String) : L E S O := do
  let dict ← op (N.dict obj)
  match ← op (N.dictGet dict name) with
  | some r => return r
  | none => do
    let r ← op (N.getAttr wrapped name)
    let _ ← op (N.dictSet dict name r)
    return r
/-- descriptor_set_wrapped_attribute() (:1442-1472): no value is a deletion. -/
def setWrapped_ (N : WrEnv O E S) (obj : O) (name : String) (value : Option O) (typeName : String) : L E S Unit := do
  let dict ← op (N.dict obj)
  match value with
  | none => do
    match ← try_ (N.dictDel dict name) with
    | .ok _ => return ()
    | .error e => if N.isKeyErr e = true then fail "AttributeError" s!"'{cut200 typeName}' object has no attribute '{name}'" else throwX (.out e)
  | some v => op (N.dictSet dict name v)
/-- cm_set_callable() (:1544-1554) and sm_set_callable() (:1806-1816), which have one body -/
def setCallable_ (N : WrEnv O E S) [DecidableEq O] (c f : O) : L E S Unit := withS fun s =>
  if N.func c s = some f then return () else do
    let _ ← make fun s => ((), N.setFunc c f s)
    wraps_ N c f
/-- _PyArg_NoKeywords() (Python/getargs.c); kwds is NULL or a dict. -/
def noKeywords_ (N : WrEnv O E S) (name : String) (kwds : Option O) : L E S Unit := match kwds with
  | none => return ()
  | some k => withS fun s => if N.dictLen k s = 0 then return () else fail "TypeError" s!"{name}() takes no keyword arguments"
/-- cm_new() (:1557-1577) and sm_new() (:1819-1839) -/
def newOf_ (N : WrEnv O E S) [DecidableEq O] (name : String) (type : O) (args : List O) (kwds : Option O) : L E S O := do
  let _ ← noKeywords_ N name kwds
  let _ ← checkArgs name args.length 1 1
  match args with
  | f :: _ => do
    let c ← make (N.alloc type)
    let _ ← setCallable_ N c f
    return c
  | [] => fail "SystemError" "NOT REACHED"
def cmNew_ (N : WrEnv O E S) [DecidableEq O] (type : O) (args : List O) (kwds : Option O) : L E S O := newOf_ N "classmethod" type args kwds
def smNew_ (N : WrEnv O E S) [DecidableEq O] (type : O) (args : List O) (kwds : Option O) : L E S O := newOf_ N "staticmethod" type args kwds
/-- cm_init() (:1580-1592) and sm_init() (:1842-1854) -/
def initOf_ (N : WrEnv O E S) [DecidableEq O] (name : String) (c : O) (args : List O) (kwds : Option O) : L E S Unit := do
  let _ ← noKeywords_ N name kwds
  let _ ← checkArgs name args.length 1 1
  match args with
  | f :: _ => setCallable_ N c f
  | [] => fail "SystemError" "NOT REACHED"
def cmInit_ (N : WrEnv O E S) [DecidableEq O] (c : O) (args : List O) (kwds : Option O) : L E S Unit := initOf_ N "classmethod" c args kwds
def smInit_ (N : WrEnv O E S) [DecidableEq O] (c : O) (args : List O) (kwds : Option O) : L E S Unit := initOf_ N "staticmethod" c args kwds
/-- PyClassMethod_New() (:1727-1739) and PyStaticMethod_New() (:1993-2006) -/
def cmMake_ (N : WrEnv O E S) [DecidableEq O] (f : O) : L E S O := do
  let c ← make (N.alloc N.classmethodT)
  let _ ← setCallable_ N c f
  return c
def smMake_ (N : WrEnv O E S) [DecidableEq O] (f : O) : L E S O := do
  let c ← make (N.alloc N.staticmethodT)
  let _ ← setCallable_ N c f
  return c
/-- the function of an object that is made -/
def held (N : WrEnv O E S) (c : O) (k : O → L E S α) : L E S α := withS fun s => match N.func c s with | some f => k f | none => fail "SystemError" "NOT REACHED"
/-- _PyObject_IsAbstract() (Objects/object.c:1251-1266), cm_get___isabstractmethod__() (:1601-1612) and sm_get___isabstractmethod__() (:1870-1881) -/
def abstract_ (N : WrEnv O E S) (c : O) : L E S O := held N c fun f => do
  match ← op (N.optAttr f "__isabstractmethod__") with
  | none => return N.ofBool false
  | some v => do
    let b ← op (N.isTrue v)
    if b = true then return N.ofBool true else return N.ofBool false
/-- :1615-1638 and :1884-1907 -/
def getAnnotations_ (N : WrEnv O E S) (c : O) : L E S O := held N c fun f => getWrapped_ N f c "__annotations__"
def getAnnotate_ (N : WrEnv O E S) (c : O) : L E S O := held N c fun f => getWrapped_ N f c "__annotate__"
def cmSetAnnotations_ (N : WrEnv O E S) (c : O) (v : Option O) : L E S Unit := setWrapped_ N c "__annotations__" v "classmethod"
def cmSetAnnotate_ (N : WrEnv O E S) (c : O) (v : Option O) : L E S Unit := setWrapped_ N c "__annotate__" v "classmethod"
def smSetAnnotations_ (N : WrEnv O E S) (c : O) (v : Option O) : L E S Unit := setWrapped_ N c "__annotations__" v "staticmethod"
def smSetAnnotate_ (N : WrEnv O E S) (c : O) (v : Option O) : L E S Unit := setWrapped_ N c "__annotate__" v "staticmethod"
/-- cm_repr() (:1655-1659), sm_repr() (:1923-1927) -/
def cmRepr_ (N : WrEnv O E S) (c : O) : L E S String := held N c fun f => do let r ← op (N.repr f); return s!"<classmethod({r})>"
def smRepr_ (N : WrEnv O E S) (c : O) : L E S String := held N c fun f => do let r ← op (N.repr f); return s!"<staticmethod({r})>"
/-- sm_descr_get() (:1799-1803), sm_call() (:1857-1861), _PyClassMethod_GetFunc() and _PyStaticMethod_GetFunc() (:2009-2020) -/
def smGet_ (N : WrEnv O E S) (c : O) (_obj _type : Option O) : L E S O := held N c fun f => return f
def smCall_ (N : WrEnv O E S) (c : O) (args : List O) (kwds : Option O) : L E S O := held N c fun f => op (N.call f args kwds)
def cmFunc_ (N : WrEnv O E S) (c : O) : L E S O := held N c fun f => return f
def smFunc_ (N : WrEnv O E S) (c : O) : L E S O := held N c fun f => return f
/-- cm_descr_get() (:1534-1541); it is always called with an object or a type. -/
def cmGet_ (N : WrEnv O E S) (c : O) (obj type : Option O) : L E S O := withS fun s =>
  let t := match type with | some t => some t | none => obj.map (N.typeOf · s)
  match t with | some t => held N c fun f => make (N.method f t) | none => fail "SystemError" "NOT REACHED"

/-! ### The laws -/
/-- The attribute of x, when it has one, is set in w; then K. -/
def CopyAt (N : WrEnv O E S) (w x : O) (name : String) (s : S) (y : Res E S β) (K : S → Prop) : Prop :=
  Ask (N.optAttr x name s) y fun v s => Opt v (K s) fun u => Ask (N.setAttr w name u s) y fun _ s => K s
/-- Four attributes, in this order -/
def WrapsAt (N : WrEnv O E S) (w x : O) (s : S) (y : Res E S β) (K : S → Prop) : Prop :=
  CopyAt N w x "__module__" s y fun s => CopyAt N w x "__name__" s y fun s => CopyAt N w x "__qualname__" s y fun s => CopyAt N w x "__doc__" s y K
/-- The function that is there already changes nothing; another one is stored, and its attributes are copied. -/
def SetAt (N : WrEnv O E S) (c f : O) (s : S) (y : Res E S β) (K : S → Prop) : Prop :=
  (N.func c s = some f → K s) ∧ (N.func c s ≠ some f → WrapsAt N c f (N.setFunc c f s) y K)
/-- No keywords (an empty dict is none), and one argument f; then K. -/
def ArgAt (N : WrEnv O E S) (name : String) (args : List O) (kwds : Option O) (s : S) (y : Res E S β) (K : O → Prop) : Prop :=
  ((∃ k, kwds = some k ∧ N.dictLen k s ≠ 0) → y = (.error (.new "TypeError" s!"{name}() takes no keyword arguments"), s)) ∧
  ((∀ k, kwds = some k → N.dictLen k s = 0) → (args.length ≠ 1 → y = (.error (.new "TypeError" s!"{name} expected 1 argument, got {args.length}"), s)) ∧ ∀ f, args = [f] → K f)
/-- A new object of the type with the function f -/
def MadeAt (N : WrEnv O E S) (type f : O) (s : S) (y : Res E S O) : Prop := SetAt N (N.alloc type s).1 f (N.alloc type s).2 y fun s' => y = (.ok (N.alloc type s).1, s')
/-- What is stored in the dictionary of the object, else the attribute of f, which is stored there -/
def GotAt (N : WrEnv O E S) (f c : O) (name : String) (s : S) (y : Res E S O) : Prop :=
  Ask (N.dict c s) y fun d s => Ask (N.dictGet d name s) y fun v s => (∀ r, v = some r → y = (.ok r, s)) ∧ (v = none → Ask (N.getAttr f name s) y fun r s => Ask (N.dictSet d name r s) y fun _ s => y = (.ok r, s))
/-- Only the dictionary of the object changes; a KeyError of a deletion becomes an AttributeError with the name t of the type. -/
def PutAt (N : WrEnv O E S) (c : O) (name : String) (v : Option O) (t : String) (s : S) (y : Res E S Unit) : Prop :=
  Ask (N.dict c s) y fun d s => Opt v (Try (N.dictDel d name s) (fun e s => (N.isKeyErr e = true → y = (.error (.new "AttributeError" s!"'{t}' object has no attribute '{name}'"), s)) ∧ (¬N.isKeyErr e = true → y = (.error (.out e), s))) fun _ s => y = (.ok (), s))
    fun x => Out (N.dictSet d name x s) y id
def AbstractAt (N : WrEnv O E S) (f : O) (s : S) (y : Res E S O) : Prop :=
  Ask (N.optAttr f "__isabstractmethod__" s) y fun v s => Opt v (y = (.ok (N.ofBool false), s)) fun v => Out (N.isTrue v s) y N.ofBool

/-! ### Proofs of the parts -/
theorem bind_unit {m : L E S α} {s y} : Gives m s y ↔ Gives (m >>= pure) s y := by
  refine Iff.symm (gives_congr fun n s => ?_)
  show bindR (m.run n s) _ = m.run n s
  rcases m.run n s with _ | ⟨_ | _, _⟩ <;> rfl
theorem copy_iff {N : WrEnv O E S} {w x : O} {name} {k : Unit → L E S β} {K : S → Prop} {s y} (h : ∀ s, K s ↔ Gives (k ()) s y) : CopyAt N w x name s y K ↔ Gives (copyAttr_ N w x name >>= k) s y := by
  unfold CopyAt copyAttr_; rw [bind_bind]
  refine ask_iff fun v s => ?_
  cases v with
  | none => exact Iff.trans ⟨fun l => l.1 rfl, fun l => ⟨fun _ => l, nofun⟩⟩ ((h s).trans pure_bind_iff.symm)
  | some u => exact Iff.trans ⟨fun l => l.2 u rfl, fun l => ⟨nofun, fun _ e => by cases e; exact l⟩⟩ (ask_iff fun _ s => h s)
theorem wraps_iff {N : WrEnv O E S} {w x : O} {k : Unit → L E S β} {K : S → Prop} {s y} (h : ∀ s, K s ↔ Gives (k ()) s y) : WrapsAt N w x s y K ↔ Gives (wraps_ N w x >>= k) s y := by
  unfold WrapsAt wraps_; rw [bind_bind]
  refine copy_iff fun s => ?_
  rw [bind_bind]; refine copy_iff fun s => ?_
  rw [bind_bind]; refine copy_iff fun s => ?_
  rw [bind_bind]; exact copy_iff fun s => (h s).trans pure_bind_iff.symm
theorem set_iff [DecidableEq O] {N : WrEnv O E S} {c f : O} {k : Unit → L E S β} {K : S → Prop} {s y} (h : ∀ s, K s ↔ Gives (k ()) s y) : SetAt N c f s y K ↔ Gives (setCallable_ N c f >>= k) s y := by
  refine Iff.trans ?_ (show Gives ((if N.func c s = some f then return () else do
    let _ ← make fun s => ((), N.setFunc c f s)
    wraps_ N c f : L E S Unit) >>= k) s y ↔ _ from Iff.rfl)
  rw [ite_bind]
  refine if_iff ((h s).trans pure_bind_iff.symm) ?_
  rw [bind_bind]
  exact make_iff (f := fun s => ((), N.setFunc c f s)) (K := fun _ s => WrapsAt N c f s y K) fun _ s => wraps_iff h
theorem arg_iff {N : WrEnv O E S} {name} {args : List O} {kwds : Option O} {q : O → L E S β} {K : O → Prop} {s y} (h : ∀ f, K f ↔ Gives (q f) s y) :
    ArgAt N name args kwds s y K ↔ Gives (do let _ ← noKeywords_ N name kwds; let _ ← checkArgs name args.length 1 1; match args with | f :: _ => q f | [] => fail "SystemError" "NOT REACHED") s y := by
  have two : ((args.length ≠ 1 → y = (.error (.new "TypeError" s!"{name} expected 1 argument, got {args.length}"), s)) ∧ ∀ f, args = [f] → K f) ↔
      Gives (do let _ ← checkArgs name args.length 1 1; match args with | f :: _ => q f | [] => fail "SystemError" "NOT REACHED") s y := by
    rcases args with _ | ⟨f, _ | ⟨g, l⟩⟩
    · refine Iff.trans ⟨fun l => l.1 (by simp), fun l => ⟨fun _ => l, nofun⟩⟩ ?_
      rw [← text11]; exact check_bad (.inl (by simp))
    · refine Iff.trans ⟨fun l => l.2 f rfl, fun l => ⟨fun q => absurd rfl q, fun _ e => by cases e; exact l⟩⟩ ((h f).trans ?_)
      exact (check_ok (k := fun _ => q f) (n := 1) (min := 1) (max := 1) (by decide)).symm
    · refine Iff.trans ⟨fun l => l.1 (by simp), fun l => ⟨fun _ => l, nofun⟩⟩ ?_
      rw [← text11]; exact check_bad (.inr (by simp))
  unfold ArgAt noKeywords_
  cases kwds with
  | none => exact Iff.trans ⟨fun l => l.2 nofun, fun l => ⟨fun ⟨_, e, _⟩ => (by cases e), fun _ => l⟩⟩ (two.trans pure_bind_iff.symm)
  | some k =>
    refine Iff.trans ?_ (show Gives ((if N.dictLen k s = 0 then return () else fail "TypeError" s!"{name}() takes no keyword arguments" : L E S Unit) >>= _) s y ↔ _ from Iff.rfl)
    rw [ite_bind]
    refine Iff.trans ⟨fun l => ⟨fun e => l.2 fun _ q => (by cases q; exact e), fun e => l.1 ⟨k, rfl, e⟩⟩, fun l => ⟨fun ⟨_, q, e⟩ => (by cases q; exact l.2 e), fun e => l.1 (e k rfl)⟩⟩ (if_iff (two.trans pure_bind_iff.symm) fail_bind)
theorem made_iff [DecidableEq O] {N : WrEnv O E S} {type f : O} {s y} : MadeAt N type f s y ↔ Gives (do let c ← make (N.alloc type); let _ ← setCallable_ N c f; return c) s y :=
  make_iff (f := N.alloc type) (K := fun c s => SetAt N c f s y fun s => y = (.ok c, s)) fun c _ => set_iff (k := fun _ => pure c) fun _ => gives_pure
theorem got_iff {N : WrEnv O E S} {f c : O} {name s y} : GotAt N f c name s y ↔ Gives (getWrapped_ N f c name) s y := by
  unfold GotAt getWrapped_
  refine ask_iff fun d s => ask_iff fun v s => ?_
  cases v with
  | none => exact Iff.trans ⟨fun l => l.2 rfl, fun l => ⟨nofun, fun _ => l⟩⟩ (ask_iff fun _ _ => ask_iff fun _ _ => gives_pure)
  | some r => exact Iff.trans ⟨fun l => l.1 r rfl, fun l => ⟨fun _ e => by cases e; exact l, nofun⟩⟩ gives_pure
theorem put_iff {N : WrEnv O E S} {c : O} {name v t s y} : PutAt N c name v (cut200 t) s y ↔ Gives (setWrapped_ N c name v t) s y := by
  unfold PutAt setWrapped_
  refine ask_iff fun d s => ?_
  cases v with
  | none => exact Iff.trans ⟨fun l => l.1 rfl, fun l => ⟨fun _ => l, nofun⟩⟩ (try_iff (fun e s => if_iff gives_fail gives_throw) fun _ _ => gives_pure)
  | some r => exact Iff.trans ⟨fun l => l.2 r rfl, fun l => ⟨nofun, fun _ e => by cases e; exact l⟩⟩ out_one
theorem held_iff {N : WrEnv O E S} {c f : O} {k : O → L E S α} {s y} (h : N.func c s = some f) : Gives (held N c k) s y ↔ Gives (k f) s y := by unfold held; rw [withS_iff, h]
theorem abstract_iff {N : WrEnv O E S} {c f : O} {s y} (h : N.func c s = some f) : AbstractAt N f s y ↔ Gives (abstract_ N c) s y := by
  unfold abstract_; rw [held_iff h]
  refine ask_iff fun v s => ?_
  cases v with
  | none => exact Iff.trans ⟨fun l => l.1 rfl, fun l => ⟨fun _ => l, nofun⟩⟩ gives_pure
  | some v => exact Iff.trans ⟨fun l => l.2 v rfl, fun l => ⟨nofun, fun _ e => by cases e; exact l⟩⟩ (ask_iff fun b _ => by cases b <;> exact gives_pure)
theorem cutc : cut200 "classmethod" = "classmethod" := by decide +kernel
theorem cuts : cut200 "staticmethod" = "staticmethod" := by decide +kernel

/-! ### The law of the module: one conjunct for each function -/
structure WrFns where
  copyAttr : ∀ {O E S}, WrEnv O E S → O → O → String → L E S Unit
  wraps : ∀ {O E S}, WrEnv O E S → O → O → L E S Unit
  getWrapped : ∀ {O E S}, WrEnv O E S → O → O → String → L E S O
  setWrapped : ∀ {O E S}, WrEnv O E S → O → String → Option O → String → L E S Unit
  cmSet : ∀ {O E S}, WrEnv O E S → [DecidableEq O] → O → O → L E S Unit
  smSet : ∀ {O E S}, WrEnv O E S → [DecidableEq O] → O → O → L E S Unit
  cmNew : ∀ {O E S}, WrEnv O E S → [DecidableEq O] → O → List O → Option O → L E S O
  smNew : ∀ {O E S}, WrEnv O E S → [DecidableEq O] → O → List O → Option O → L E S O
  cmInit : ∀ {O E S}, WrEnv O E S → [DecidableEq O] → O → List O → Option O → L E S Unit
  smInit : ∀ {O E S}, WrEnv O E S → [DecidableEq O] → O → List O → Option O → L E S Unit
  cmMake : ∀ {O E S}, WrEnv O E S → [DecidableEq O] → O → L E S O
  smMake : ∀ {O E S}, WrEnv O E S → [DecidableEq O] → O → L E S O
  cmAbstract : ∀ {O E S}, WrEnv O E S → O → L E S O
  smAbstract : ∀ {O E S}, WrEnv O E S → O → L E S O
  cmAnnotations : ∀ {O E S}, WrEnv O E S → O → L E S O
  smAnnotations : ∀ {O E S}, WrEnv O E S → O → L E S O
  cmAnnotate : ∀ {O E S}, WrEnv O E S → O → L E S O
  smAnnotate : ∀ {O E S}, WrEnv O E S → O → L E S O
  cmSetAnnotations : ∀ {O E S}, WrEnv O E S → O → Option O → L E S Unit
  smSetAnnotations : ∀ {O E S}, WrEnv O E S → O → Option O → L E S Unit
  cmSetAnnotate : ∀ {O E S}, WrEnv O E S → O → Option O → L E S Unit
  smSetAnnotate : ∀ {O E S}, WrEnv O E S → O → Option O → L E S Unit
  cmRepr : ∀ {O E S}, WrEnv O E S → O → L E S String
  smRepr : ∀ {O E S}, WrEnv O E S → O → L E S String
  cmGet : ∀ {O E S}, WrEnv O E S → O → Option O → Option O → L E S O
  smGet : ∀ {O E S}, WrEnv O E S → O → Option O → Option O → L E S O
  smCall : ∀ {O E S}, WrEnv O E S → O → List O → Option O → L E S O
  cmFunc : ∀ {O E S}, WrEnv O E S → O → L E S O
  smFunc : ∀ {O E S}, WrEnv O E S → O → L E S O
def wrFns : WrFns := ⟨copyAttr_, wraps_, getWrapped_, setWrapped_, setCallable_, setCallable_, cmNew_, smNew_, cmInit_, smInit_, cmMake_, smMake_, abstract_, abstract_, getAnnotations_, getAnnotations_, getAnnotate_, getAnnotate_,
  cmSetAnnotations_, smSetAnnotations_, cmSetAnnotate_, smSetAnnotate_, cmRepr_, smRepr_, cmGet_, smGet_, smCall_, cmFunc_, smFunc_⟩
/-- c is a classmethod or a staticmethod, f its function where one is needed (h), else any object. -/
structure WrAt (F : WrFns) {O E S : Type} [DecidableEq O] (N : WrEnv O E S) (s : S) (c f type : O) (v kwds obj ty : Option O) (args : List O) (name t : String) : Prop where
  copyAttr : ∀ y, CopyAt N c f name s y (fun s => y = (.ok (), s)) ↔ Gives (F.copyAttr N c f name) s y
  wraps : ∀ y, WrapsAt N c f s y (fun s => y = (.ok (), s)) ↔ Gives (F.wraps N c f) s y
  getWrapped : ∀ y, GotAt N f c name s y ↔ Gives (F.getWrapped N f c name) s y
  setWrapped : ∀ y, PutAt N c name v (cut200 t) s y ↔ Gives (F.setWrapped N c name v t) s y
  cmSet : ∀ y, SetAt N c f s y (fun s => y = (.ok (), s)) ↔ Gives (F.cmSet N c f) s y
  smSet : ∀ y, SetAt N c f s y (fun s => y = (.ok (), s)) ↔ Gives (F.smSet N c f) s y
  cmNew : ∀ y, ArgAt N "classmethod" args kwds s y (fun f => MadeAt N type f s y) ↔ Gives (F.cmNew N type args kwds) s y
  smNew : ∀ y, ArgAt N "staticmethod" args kwds s y (fun f => MadeAt N type f s y) ↔ Gives (F.smNew N type args kwds) s y
  cmInit : ∀ y, ArgAt N "classmethod" args kwds s y (fun f => SetAt N c f s y fun s => y = (.ok (), s)) ↔ Gives (F.cmInit N c args kwds) s y
  smInit : ∀ y, ArgAt N "staticmethod" args kwds s y (fun f => SetAt N c f s y fun s => y = (.ok (), s)) ↔ Gives (F.smInit N c args kwds) s y
  cmMake : ∀ y, MadeAt N N.classmethodT f s y ↔ Gives (F.cmMake N f) s y
  smMake : ∀ y, MadeAt N N.staticmethodT f s y ↔ Gives (F.smMake N f) s y
  cmAbstract : N.func c s = some f → ∀ y, AbstractAt N f s y ↔ Gives (F.cmAbstract N c) s y
  smAbstract : N.func c s = some f → ∀ y, AbstractAt N f s y ↔ Gives (F.smAbstract N c) s y
  cmAnnotations : N.func c s = some f → ∀ y, GotAt N f c "__annotations__" s y ↔ Gives (F.cmAnnotations N c) s y
  smAnnotations : N.func c s = some f → ∀ y, GotAt N f c "__annotations__" s y ↔ Gives (F.smAnnotations N c) s y
  cmAnnotate : N.func c s = some f → ∀ y, GotAt N f c "__annotate__" s y ↔ Gives (F.cmAnnotate N c) s y
  smAnnotate : N.func c s = some f → ∀ y, GotAt N f c "__annotate__" s y ↔ Gives (F.smAnnotate N c) s y
  cmSetAnnotations : ∀ y, PutAt N c "__annotations__" v "classmethod" s y ↔ Gives (F.cmSetAnnotations N c v) s y
  smSetAnnotations : ∀ y, PutAt N c "__annotations__" v "staticmethod" s y ↔ Gives (F.smSetAnnotations N c v) s y
  cmSetAnnotate : ∀ y, PutAt N c "__annotate__" v "classmethod" s y ↔ Gives (F.cmSetAnnotate N c v) s y
  smSetAnnotate : ∀ y, PutAt N c "__annotate__" v "staticmethod" s y ↔ Gives (F.smSetAnnotate N c v) s y
  cmRepr : N.func c s = some f → ∀ y, Out (N.repr f s) y (fun r => s!"<classmethod({r})>") ↔ Gives (F.cmRepr N c) s y
  smRepr : N.func c s = some f → ∀ y, Out (N.repr f s) y (fun r => s!"<staticmethod({r})>") ↔ Gives (F.smRepr N c) s y
  /-- bound to the type, which is the type of the object when none is given -/
  cmGet : N.func c s = some f → ∀ y, ((∀ t, ty = some t → y = (.ok (N.method f t s).1, (N.method f t s).2)) ∧ ∀ x, ty = none → obj = some x → y = (.ok (N.method f (N.typeOf x s) s).1, (N.method f (N.typeOf x s) s).2)) ↔ (Gives (F.cmGet N c obj ty) s y ∨ ty = none ∧ obj = none)
  smGet : N.func c s = some f → ∀ y, y = (.ok f, s) ↔ Gives (F.smGet N c obj ty) s y
  smCall : N.func c s = some f → ∀ y, Out (N.call f args kwds s) y id ↔ Gives (F.smCall N c args kwds) s y
  cmFunc : N.func c s = some f → ∀ y, y = (.ok f, s) ↔ Gives (F.cmFunc N c) s y
  smFunc : N.func c s = some f → ∀ y, y = (.ok f, s) ↔ Gives (F.smFunc N c) s y
def WrLaw (F : WrFns) : Prop := ∀ (O E S : Type) [DecidableEq O] (N : WrEnv O E S) s c f type v kwds obj ty args name t, WrAt F N s c f type v kwds obj ty args name t
def WrLaws : Prop := WrLaw wrFns
theorem wrLaws : WrLaws := fun O E S _ N s c f type v kwds obj ty args name t =>
  { copyAttr := fun _ => (copy_iff fun _ => gives_pure).trans bind_unit.symm
    wraps := fun _ => (wraps_iff fun _ => gives_pure).trans bind_unit.symm
    getWrapped := fun _ => got_iff
    setWrapped := fun _ => put_iff
    cmSet := fun _ => (set_iff fun _ => gives_pure).trans bind_unit.symm
    smSet := fun _ => (set_iff fun _ => gives_pure).trans bind_unit.symm
    cmNew := fun _ => arg_iff fun _ => made_iff
    smNew := fun _ => arg_iff fun _ => made_iff
    cmInit := fun _ => arg_iff fun _ => (set_iff fun _ => gives_pure).trans bind_unit.symm
    smInit := fun _ => arg_iff fun _ => (set_iff fun _ => gives_pure).trans bind_unit.symm
    cmMake := fun _ => made_iff
    smMake := fun _ => made_iff
    cmAbstract := fun h _ => abstract_iff h
    smAbstract := fun h _ => abstract_iff h
    cmAnnotations := fun h _ => got_iff.trans (held_iff (k := fun f => getWrapped_ N f c "__annotations__") h).symm
    smAnnotations := fun h _ => got_iff.trans (held_iff (k := fun f => getWrapped_ N f c "__annotations__") h).symm
    cmAnnotate := fun h _ => got_iff.trans (held_iff (k := fun f => getWrapped_ N f c "__annotate__") h).symm
    smAnnotate := fun h _ => got_iff.trans (held_iff (k := fun f => getWrapped_ N f c "__annotate__") h).symm
    cmSetAnnotations := fun _ => by rw [← cutc]; exact put_iff
    smSetAnnotations := fun _ => by rw [← cuts]; exact put_iff
    cmSetAnnotate := fun _ => by rw [← cutc]; exact put_iff
    smSetAnnotate := fun _ => by rw [← cuts]; exact put_iff
    cmRepr := fun h _ => out_bind.trans (held_iff (k := fun f => do let r ← op (N.repr f); return s!"<classmethod({r})>") h).symm
    smRepr := fun h _ => out_bind.trans (held_iff (k := fun f => do let r ← op (N.repr f); return s!"<staticmethod({r})>") h).symm
    cmGet := fun h y => by
      show _ ↔ (Gives (cmGet_ N c obj ty) s y ∨ _)
      unfold cmGet_; rw [withS_iff]
      cases ty with
      | some t => exact Iff.trans ⟨fun l => .inl (l.1 t rfl), fun l => ⟨fun _ e => by cases e; exact l.resolve_right nofun, nofun⟩⟩ (or_congr_left (make_last.trans (show _ ↔ Gives (held N c fun f => make (N.method f t)) s y from (held_iff (k := fun f => make (N.method f t)) h).symm)))
      | none => cases obj with
        | some x => exact Iff.trans ⟨fun l => .inl (l.2 x rfl rfl), fun l => ⟨nofun, fun _ _ e => by cases e; exact l.resolve_right nofun⟩⟩ (or_congr_left (make_last.trans (show _ ↔ Gives (held N c fun f => make (N.method f (N.typeOf x s))) s y from (held_iff (k := fun f => make (N.method f (N.typeOf x s))) h).symm)))
        | none => exact ⟨fun _ => .inr ⟨rfl, rfl⟩, fun _ => ⟨nofun, nofun⟩⟩
    smGet := fun h _ => gives_pure.trans (held_iff h).symm
    smCall := fun h _ => out_one.trans (held_iff (k := fun f => op (N.call f args kwds)) h).symm
    cmFunc := fun h _ => gives_pure.trans (held_iff h).symm
    smFunc := fun h _ => gives_pure.trans (held_iff h).symm }

/-! ### The Python equivalents, Doc/howto/descriptor.rst:1332-1347 (StaticMethod) and :1472-1482 (ClassMethod), whose attribute f is kept as the function -/
/-- One turn of the first loop of functools.update_wrapper() (Lib/functools.py:52-58) -/
def pyCopy (N : WrEnv O E S) (w x : O) (name : String) : L E S Unit := do
  match ← try_ (N.getAttr x name) with
  | .error e => if N.isAttrErr e = true then return () else throwX (.out e)
  | .ok v => op (N.setAttr w name v)
/-- What update_wrapper() does behind the first four attributes (:59-66); update is `d.update(x)`, with {} for none. -/
def pyRest (N : WrEnv O E S) (update : O → Option O → Op E S Unit) (w x : O) : L E S Unit := do
  let _ ← pyCopy N w x "__annotate__"
  let _ ← pyCopy N w x "__type_params__"
  let d ← op (N.getAttr w "__dict__")
  let _ ← (do
    match ← try_ (N.getAttr x "__dict__") with
    | .error e => if N.isAttrErr e = true then op (update d none) else throwX (.out e)
    | .ok v => op (update d (some v)))
  op (N.setAttr w "__wrapped__" x)
/-- `__init__` of both classes -/
def pyInit (N : WrEnv O E S) (update : O → Option O → Op E S Unit) (c f : O) : L E S Unit := do
  let _ ← make fun s => ((), N.setFunc c f s)
  let _ ← pyCopy N c f "__module__"
  let _ ← pyCopy N c f "__name__"
  let _ ← pyCopy N c f "__qualname__"
  let _ ← pyCopy N c f "__doc__"
  pyRest N update c f
/-- types.MethodType(f, x), where x is not None (Objects/classobject.c:194-210) -/
def methodType (N : WrEnv O E S) (f x : O) : L E S O := if N.callable f = true then make (N.method f x) else fail "TypeError" "first argument must be callable"
/-- `__get__` of StaticMethod and of ClassMethod, where None is an argument left out; `__call__` and `__annotations__` of StaticMethod -/
def pyStaticGet (N : WrEnv O E S) (c : O) : L E S O := held N c fun f => return f
def pyClassGet (N : WrEnv O E S) [DecidableEq O] (c obj cls : O) : L E S O := withS fun s => held N c fun f => methodType N f (if cls = N.none then N.typeOf obj s else cls)
def pyCall (N : WrEnv O E S) (c : O) (args : List O) (kwds : Option O) : L E S O := held N c fun f => op (N.call f args kwds)
def pyAnnotations (N : WrEnv O E S) (c : O) : L E S O := held N c fun f => op (N.getAttr f "__annotations__")
/-- PyObject_GetOptionalAttr() is getattr() with an AttributeError made to nothing. -/
def Optional (N : WrEnv O E S) : Prop := ∀ x a s, N.optAttr x a s = match N.getAttr x a s with | (.ok v, s) => (.ok (some v), s) | (.error e, s) => if N.isAttrErr e = true then (.ok none, s) else (.error e, s)
/-- An argument that is None, as the slot gets it -/
def nul (N : WrEnv O E S) [DecidableEq O] (x : O) : Option O := if x = N.none then none else some x
structure WrTwinAt (F : WrFns) {O E S : Type} [DecidableEq O] (N : WrEnv O E S) (update : O → Option O → Op E S Unit) (s : S) (c f obj cls : O) (args : List O) (kwds : Option O) : Prop where
  /-- `__init__(f)` of C is the first part of the one of Python. -/
  smInit : N.func c s ≠ some f → ∀ y, Behind (Gives (F.smInit N c [f] none) s) y (fun _ s => Gives (pyRest N update c f) s y) ↔ Gives (pyInit N update c f) s y
  cmInit : N.func c s ≠ some f → ∀ y, Behind (Gives (F.cmInit N c [f] none) s) y (fun _ s => Gives (pyRest N update c f) s y) ↔ Gives (pyInit N update c f) s y
  /-- A second one with the same function does nothing in C. -/
  smAgain : N.func c s = some f → ∀ y, y = (.ok (), s) ↔ Gives (F.smInit N c [f] none) s y
  cmAgain : N.func c s = some f → ∀ y, y = (.ok (), s) ↔ Gives (F.cmInit N c [f] none) s y
  smGet : ∀ y, Gives (pyStaticGet N c) s y ↔ Gives (F.smGet N c (nul N obj) (nul N cls)) s y
  /-- `__get__(None, None)` is a TypeError before the slot of C. C also binds what cannot be called. -/
  cmGet : N.func c s = some f → N.callable f = true → obj ≠ N.none ∨ cls ≠ N.none → ∀ y, Gives (pyClassGet N c obj cls) s y ↔ Gives (F.cmGet N c (nul N obj) (nul N cls)) s y
  cmGetOdd : N.func c s = some f → N.callable f = false → ∀ y, y = (.error (.new "TypeError" "first argument must be callable"), s) ↔ Gives (pyClassGet N c obj cls) s y
  smCall : ∀ y, Gives (pyCall N c args kwds) s y ↔ Gives (F.smCall N c args kwds) s y
  /-- While nothing is stored, C asks the function as Python does, and stores the answer. -/
  smAnnotations : ∀ d, N.dict c s = (.ok d, s) → N.dictGet d "__annotations__" s = (.ok none, s) →
    ∀ y, Behind (Gives (pyAnnotations N c) s) y (fun r s => Ask (N.dictSet d "__annotations__" r s) y fun _ s => y = (.ok r, s)) ↔ Gives (F.smAnnotations N c) s y
def WrTwinLaw (F : WrFns) : Prop := ∀ (O E S : Type) [DecidableEq O] (N : WrEnv O E S) update s c f obj cls args kwds, Optional N → WrTwinAt F N update s c f obj cls args kwds
def WrTwinLaws : Prop := WrTwinLaw wrFns
theorem tail_iff {m : L E S α} {k k' : α → L E S β} {s y} (h : ∀ a s, Gives (k a) s y ↔ Gives (k' a) s y) : Gives (m >>= k) s y ↔ Gives (m >>= k') s y := by rw [gives_bind]; exact behind_iff (fun _ => Iff.rfl) h
theorem pyCopy_iff {N : WrEnv O E S} (ho : Optional N) {w x : O} {name} {k : Unit → L E S β} {s y} : Gives (copyAttr_ N w x name >>= k) s y ↔ Gives (pyCopy N w x name >>= k) s y := by
  unfold copyAttr_ pyCopy; rw [bind_bind, bind_bind]
  refine Iff.trans (gives_of_run (r := up (N.optAttr x name s)) fun _ => rfl) (Iff.trans ?_ (gives_of_run (r := (.ok (N.getAttr x name s).1, (N.getAttr x name s).2)) fun _ => rfl).symm)
  rw [ho]
  rcases N.getAttr x name s with ⟨e | v, s'⟩
  · show On (up (if N.isAttrErr e = true then _ else _)) y _ ↔ Gives ((if N.isAttrErr e = true then _ else _) >>= k) s' y
    by_cases h : N.isAttrErr e = true
    · rw [ite_eq_left h, ite_eq_left h]; exact Iff.rfl
    · rw [ite_eq_right h, ite_eq_right h]; exact (gives_of_run (m := (throwX (.out e) : L E S Unit)) (r := (.error (.out e), s')) fun _ => rfl).symm
  · exact Iff.rfl
theorem init_first [DecidableEq O] {N : WrEnv O E S} {c f : O} {k : Unit → L E S β} {s y} (h : N.func c s ≠ some f) : Gives (setCallable_ N c f >>= k) s y ↔ Gives (do let _ ← make fun s => ((), N.setFunc c f s); let _ ← wraps_ N c f; k ()) s y := by
  refine Iff.trans (show _ ↔ Gives ((if N.func c s = some f then return () else do
    let _ ← make fun s => ((), N.setFunc c f s)
    wraps_ N c f : L E S Unit) >>= k) s y from Iff.rfl) ?_
  rw [ite_eq_right h, bind_bind]
theorem ones_iff {name : String} {q : L E S β} {s y} : Gives (do let _ ← (pure () : L E S Unit); let _ ← checkArgs name 1 1 1; q) s y ↔ Gives q s y := pure_bind_iff.trans (check_ok (name := name) (k := fun _ => q) (n := 1) (min := 1) (max := 1) (by decide))
theorem twin_init [DecidableEq O] {N : WrEnv O E S} (ho : Optional N) {update} {c f : O} {s y} (h : N.func c s ≠ some f) {p : L E S Unit} (hp : ∀ y, Gives p s y ↔ Gives (setCallable_ N c f) s y) :
    Behind (Gives p s) y (fun _ s => Gives (pyRest N update c f) s y) ↔ Gives (pyInit N update c f) s y := by
  refine (behind_iff (k := fun _ => pyRest N update c f) hp fun _ _ => Iff.rfl).trans ((init_first h).trans ?_)
  unfold pyInit
  refine Iff.trans (gives_of_run (r := (.ok (), N.setFunc c f s)) fun _ => rfl) (Iff.trans ?_ (gives_of_run (r := (.ok (), N.setFunc c f s)) fun _ => rfl).symm)
  show Gives (wraps_ N c f >>= _) (N.setFunc c f s) y ↔ Gives _ (N.setFunc c f s) y
  unfold wraps_
  rw [bind_bind, pyCopy_iff ho]
  refine tail_iff fun _ s => ?_
  rw [bind_bind, pyCopy_iff ho]; refine tail_iff fun _ s => ?_
  rw [bind_bind, pyCopy_iff ho]; refine tail_iff fun _ s => ?_
  rw [bind_bind, pyCopy_iff ho]; exact tail_iff fun _ s => pure_bind_iff
theorem again_iff [DecidableEq O] {N : WrEnv O E S} {c f : O} {s y} (h : N.func c s = some f) : y = (.ok (), s) ↔ Gives (do let _ ← (pure () : L E S Unit); let _ ← checkArgs "x" 1 1 1; setCallable_ N c f) s y := by
  rw [ones_iff]; unfold setCallable_; rw [withS_iff, ite_eq_left h]; exact gives_pure
theorem wrTwinLaws : WrTwinLaws := fun O E S _ N update s c f obj cls args kwds ho =>
  { smInit := fun h _ => twin_init ho h fun _ => ones_iff (name := "staticmethod")
    cmInit := fun h _ => twin_init ho h fun _ => ones_iff (name := "classmethod")
    smAgain := fun h y => again_iff h
    cmAgain := fun h y => again_iff h
    smGet := fun _ => Iff.rfl
    cmGet := fun hf hk h y => by
      show _ ↔ Gives (cmGet_ N c (nul N obj) (nul N cls)) s y
      unfold pyClassGet cmGet_ nul; rw [withS_iff, withS_iff, held_iff hf]
      unfold methodType; rw [ite_eq_left hk]
      by_cases hc : cls = N.none
      · have hx := h.resolve_right fun q => q hc
        simp only [hc, hx, ite_true, ite_false, Option.map]; exact (held_iff (k := fun f => make (N.method f (N.typeOf obj s))) hf).symm
      · simp only [hc, ite_false]; exact (held_iff (k := fun f => make (N.method f cls)) hf).symm
    cmGetOdd := fun hf hk y => by
      unfold pyClassGet; rw [withS_iff, held_iff hf]; unfold methodType; rw [ite_eq_right (by simp [hk])]; exact gives_fail
    smCall := fun _ => Iff.rfl
    smAnnotations := fun d h1 h2 y => by
      show _ ↔ Gives (getAnnotations_ N c) s y
      cases hf : N.func c s with
      | none =>
        refine (behind_iff (k := fun r => do let _ ← op (N.dictSet d "__annotations__" r); return r) (fun _ => Iff.rfl) fun r s => ask_iff fun _ _ => gives_pure).trans ?_
        unfold pyAnnotations getAnnotations_ held
        refine Iff.trans (gives_of_run (r := (.error (.new "SystemError" "NOT REACHED"), s)) fun n => ?_) (gives_fail.trans ?_)
        · show (match N.func c s with | some f => _ | none => _ : L E S O).run n s = _
          rw [hf]; rfl
        · rw [withS_iff, hf]
      | some f =>
        refine (behind_iff (m := op (N.getAttr f "__annotations__")) (k := fun r => do let _ ← op (N.dictSet d "__annotations__" r); return r) (fun _ => (held_iff (k := fun f => op (N.getAttr f "__annotations__")) hf).symm.symm) fun r s => ask_iff fun _ _ => gives_pure).trans ?_
        unfold getAnnotations_; rw [held_iff hf]; unfold getWrapped_
        refine Iff.trans ?_ (gives_of_run (r := (.ok d, s)) fun _ => by show some (up (N.dict c s)) = _; rw [h1]; rfl).symm
        show _ ↔ Gives (do
          match ← op (N.dictGet d "__annotations__") with
          | some r => return r
          | none => do
            let r ← op (N.getAttr f "__annotations__")
            let _ ← op (N.dictSet d "__annotations__" r)
            return r) s y
        refine Iff.trans ?_ (gives_of_run (m := op (N.dictGet d "__annotations__")) (s := s) (r := (.ok none, s)) fun _ => by show some (up (N.dictGet d "__annotations__" s)) = _; rw [h2]; rfl).symm
        exact Iff.rfl }
end PyLean.CoreLibs.Fnc
