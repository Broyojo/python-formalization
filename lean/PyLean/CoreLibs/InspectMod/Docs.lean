import PyLean.CoreLibs.InspectMod.Text
import PyLean.CoreLibs.InspectMod.ObjWrong

/-! Lib/inspect.py, CPython 3.15.2: `_findclass`, `_finddoc`, `_getowndoc`, `getdoc`, :707-819, and `_getmembers`, :485-544. -/

namespace PyLean.CoreLibs.InspectMod

open PyLean PyLean.CoreLibs.Cli
set_option linter.unusedSimpArgs false

/-- More questions. A name of an attribute is a str object here for `getO`, and a str for `getN`. -/
structure D (ω U : Type) extends I ω U where
  /-- `sys.modules.get(o)`; `o.split('.')[:-1]`; `getattr(o, name)`. -/
  modGet : U → M ω U U
  qual : U → M ω U (List PStr)
  getN : U → PStr → M ω U U
  /-- `isinstance(o, property)`, `isinstance(o, functools.cached_property)`, `isinstance(o, types.DynamicClassAttribute)`; `a + '.' + b == c`, as a condition. -/
  isProp : U → M ω U Bool
  isCached : U → M ω U Bool
  isDyn : U → M ω U Bool
  qualEq : U → U → U → M ω U Bool
  /-- `o in d` and `d[o]`, for a name that is an object; for a name that is a str. -/
  inO : U → U → M ω U Bool
  itemO : U → U → M ω U U
  inN : U → PStr → M ω U Bool
  itemN : U → PStr → M ω U U
  /-- `object.__getattribute__(o, '__doc__')`; `a == b` for a str `a`, as a condition; whether an exception is a TypeError; the text of a str. -/
  ownDoc : U → M ω U U
  eqS : U → U → M ω U Bool
  isType : Exc U → Bool
  text : U → PStr
  /-- `dir(o)`; the items of `o.items()`. -/
  dir : U → M ω U (List PStr)
  items : U → M ω U (List (PStr × U))

section
variable {ω U β : Type} [DecidableEq U] (W : D ω U)

/-- `for name in names: cls = getattr(cls, name)`. -/
def walk : List PStr → U → M ω U U
  | [], c => pure c
  | n :: l, c => do walk l (← W.getN c n)
/-- `_findclass`, :707-715. -/
def findclass (f : U) : M ω U U := do
  let c ← W.modGet (← W.get f "__module__")
  if c = W.none then pure W.none
  else
    let l ← W.qual (← W.get f "__qualname__")
    let c ← walk W l c
    if ← not_ (isA W.toI .type c) then pure W.none else pure c
/-- `try: doc = read(base) except AttributeError: continue`, `if doc is not None: return doc`, for the classes of an mro. -/
def firstDoc (read : U → M ω U U) : List U → M ω U U
  | [] => pure W.none
  | b :: l => do
    match ← tryX (do pure (some (← read b))) fun e => if W.isAttr e then some (pure none) else none with
    | some d => if d = W.none then firstDoc read l else pure d
    | none => firstDoc read l
/-- Where the text is looked up: nowhere, at once, or in the classes of `cls`, under a name. -/
inductive Owner (U : Type) where
  | no | doc (d : U) | at_ (cls name : U)
  deriving DecidableEq
/-- `getattr(cls, name) is obj`. -/
def owned (o cls name : U) : M ω U (Owner U) := do if (← W.getO cls name) = o then pure (.at_ cls name) else pure .no
/-- A method, :727-735, and a builtin, :741-749: the object, if it is a class that has it, else its class. -/
def methodOwner (o : U) : M ω U (Owner U) := do
  let name ← W.get (← W.get o "__func__") "__name__"
  let self ← W.get o "__self__"
  if ← and_ (isA W.toI .type self) (do let f ← W.get (← getOD W.toI self name W.none) "__func__"; let g ← W.get o "__func__"; pure (decide (f = g))) then pure (.at_ self name)
  else pure (.at_ (← W.get self "__class__") name)
def builtinOwner (o : U) : M ω U (Owner U) := do
  let name ← W.get o "__name__"
  let self ← W.get o "__self__"
  if ← and_ (isA W.toI .type self) (do let a ← W.get self "__qualname__"; let c ← W.get o "__qualname__"; W.qualEq a name c) then pure (.at_ self name)
  else pure (.at_ (← W.get self "__class__") name)
/-- A function, :736-740, a property, :751-755, a cached property, :757-761: the class in its `__qualname__`, if that has the object under the name. -/
def funcOwner (o : U) (nameAttr : String) (f : M ω U U) : M ω U (Owner U) := do
  let name ← W.get o nameAttr
  let c ← findclass W (← f)
  if c = W.none then pure .no else owned W o c name
/-- A descriptor, :762-770. -/
def slotOwner (c name : U) : M ω U (Owner U) := do
  let sl ← getD W.toI c "__slots__" W.none
  if ← and_ (W.isinst sl .dict) (W.inO sl name) then pure (.doc (← W.itemO sl name)) else pure (.at_ c name)
def descrOwner (o : U) : M ω U (Owner U) := do
  let name ← W.get o "__name__"
  let c ← W.get o "__objclass__"
  if (← W.getO c name) = o then
    if ← isA W.toI .member o then slotOwner W c name else pure (.at_ c name)
  else pure .no
def ownerOf (o : U) : M ω U (Owner U) := do
  if ← isA W.toI .method o then methodOwner W o
  else if ← isA W.toI .function o then funcOwner W o "__name__" (pure o)
  else if ← isA W.toI .builtin o then builtinOwner W o
  else if ← W.isProp o then funcOwner W o "__name__" (W.get o "fget")
  else if ← W.isCached o then funcOwner W o "attrname" (W.get o "func")
  else if ← or_ (isMethodDescr W.toI o) (isDataDescr W.toI o) then descrOwner W o
  else pure .no
/-- `_finddoc`, :717-782. -/
def inMro (c : U) (read : U → M ω U U) (keep : U → Bool) : M ω U U := do
  let l ← W.iter (← W.get c "__mro__")
  firstDoc W read (l.filter keep)
def finddoc (i : U × Bool) : M ω U U := do
  if ← (if i.2 then isA W.toI .type i.1 else pure false) then inMro W i.1 (fun b => W.get b "__doc__") (· ≠ W.objectObj)
  else match ← ownerOf W i.1 with
    | .no => pure W.none
    | .doc d => pure d
    | .at_ c name => inMro W c (fun b => do W.get (← W.getO b name) "__doc__") fun _ => true
/-- `_getowndoc`, :784-797; the `try` is around all of it. -/
def getowndoc (o : U) : M ω U U :=
  tryX (do
    let d ← W.ownDoc o
    if d = W.none then pure W.none
    else if o ≠ W.typeObj then
      let t ← W.get (W.typeOf o) "__doc__"
      if ← and_ (W.isinst t .str) (W.eqS t d) then pure W.none else pure d
    else pure d) fun e => if W.isAttr e then some (pure W.none) else none
/-- `getdoc`, :799-819: first the own text, then that of `_finddoc`. `none` stands for the end with None after an exception. -/
def rawDoc (i : U × Bool × Bool) : M ω U (Option U) := do
  match ← (if i.2.1 then tryX (do pure (some (← W.get i.1 "__doc__"))) fun e => if W.isAttr e then some (pure none) else none else do pure (some (← getowndoc W i.1))) with
  | none => pure none
  | some d => if d = W.none then tryX (do pure (some (← finddoc W (i.1, i.2.2)))) fun e => if W.isAttr e || W.isType e then some (pure none) else none else pure (some d)
def getdoc (i : U × Bool × Bool) : M ω U (Option PStr) := do
  match ← rawDoc W i with
  | none => pure none
  | some d => if ← W.isinst d .str then pure (some (cleandoc (W.text d))) else pure none

/-! ### The outcomes -/

def WalkIs (R : Out (Exc U) ω β) (k : U → ω → Prop) : List PStr → U → ω → Prop
  | [], c, s => k c s
  | n :: l, c, s => Then (W.getN c n s) R (WalkIs R k l)
/-- The module in `sys.modules`; None if it is not there; then name after name of the qualified name without its last part; None if the end is no class. -/
def FindclassIs (f : U) (s : ω) (R : Out (Exc U) ω β) (k : U → ω → Prop) : Prop :=
  Then (W.get f "__module__" s) R fun m s => Then (W.modGet m s) R fun c s => if c = W.none then k W.none s else
    Then (W.get f "__qualname__" s) R fun q s => Then (W.qual q s) R fun l s => WalkIs W R (fun c s => Inst W.toI R c .type (fun b s => k (if b then c else W.none) s) s) l c s
/-- The first class whose text is not None; a class without it is passed over. -/
def FirstDoc (read : U → M ω U U) (R : Out (Exc U) ω β) (k : U → ω → Prop) : List U → ω → Prop
  | [], s => k W.none s
  | b :: l, s => Tries (read b s) (fun d s => if d = W.none then FirstDoc read R k l s else k d s) fun e s => if W.isAttr e then FirstDoc read R k l s else R = (.error e, s)
def Owned (R : Out (Exc U) ω β) (o c name : U) (k : Owner U → ω → Prop) (s : ω) : Prop := Then (W.getO c name s) R fun x s => k (if x = o then .at_ c name else .no) s
def FuncOwner (R : Out (Exc U) ω β) (o : U) (nameAttr : String) (f : M ω U U) (k : Owner U → ω → Prop) (s : ω) : Prop :=
  Then (W.get o nameAttr s) R fun name s => Then (f s) R fun f s => FindclassIs W f s R fun c s => if c = W.none then k .no s else Owned W R o c name k s
/-- `self` if `test` holds, and else `self.__class__`. -/
def SelfOwner (R : Out (Exc U) ω β) (self name : U) (test : Ques ω) (k : Owner U → ω → Prop) (s : ω) : Prop :=
  Both (Inst W.toI R self .type) test (fun b s => if b then k (.at_ self name) s else Then (W.get self "__class__" s) R fun c s => k (.at_ c name) s) s
def MethodOwner (R : Out (Exc U) ω β) (o : U) (k : Owner U → ω → Prop) (s : ω) : Prop :=
  Then (W.get o "__func__" s) R fun f s => Then (W.get f "__name__" s) R fun name s => Then (W.get o "__self__" s) R fun self s =>
    SelfOwner W R self name (fun k s => Tries (W.getO self name s) (fun a s => Then (W.get a "__func__" s) R fun f s => Then (W.get o "__func__" s) R fun g s => k (decide (f = g)) s)
      fun e s => if W.isAttr e then Then (W.get W.none "__func__" s) R fun f s => Then (W.get o "__func__" s) R fun g s => k (decide (f = g)) s else R = (.error e, s)) k s
def BuiltinOwner (R : Out (Exc U) ω β) (o : U) (k : Owner U → ω → Prop) (s : ω) : Prop :=
  Then (W.get o "__name__" s) R fun name s => Then (W.get o "__self__" s) R fun self s =>
    SelfOwner W R self name (fun k s => Then (W.get self "__qualname__" s) R fun a s => Then (W.get o "__qualname__" s) R fun c s => Then (W.qualEq a name c s) R k) k s
/-- The class must have the object under its name. A member descriptor has its text in `__slots__`, if that is a dict with the name. -/
def DescrOwner (R : Out (Exc U) ω β) (o : U) (k : Owner U → ω → Prop) (s : ω) : Prop :=
  Then (W.get o "__name__" s) R fun name s => Then (W.get o "__objclass__" s) R fun c s => Then (W.getO c name s) R fun x s => if x = o then
      Inst W.toI R o .member (fun b s => if b then Get W.toI R c "__slots__" W.none (fun sl s => Both (Inst W.toI R sl .dict) (fun k s => Then (W.inO sl name s) R k)
        (fun b s => if b then Then (W.itemO sl name s) R fun d s => k (.doc d) s else k (.at_ c name) s) s) s else k (.at_ c name) s) s
    else k .no s
/-- The first of six kinds. -/
def OwnerIs (R : Out (Exc U) ω β) (o : U) (k : Owner U → ω → Prop) (s : ω) : Prop :=
  Inst W.toI R o .method (fun b s => if b then MethodOwner W R o k s else
  Inst W.toI R o .function (fun b s => if b then FuncOwner W R o "__name__" (pure o) k s else
  Inst W.toI R o .builtin (fun b s => if b then BuiltinOwner W R o k s else
  Then (W.isProp o s) R fun b s => if b then FuncOwner W R o "__name__" (W.get o "fget") k s else
  Then (W.isCached o s) R fun b s => if b then FuncOwner W R o "attrname" (W.get o "func") k s else
  Either (MethodDescr W.toI R o) (fun k s => DataDescrIs W.toI o s R k) (fun b s => if b then DescrOwner W R o k s else k .no s) s) s) s) s
def InMro (R : Out (Exc U) ω β) (c : U) (read : U → M ω U U) (keep : U → Bool) (k : U → ω → Prop) (s : ω) : Prop :=
  Then (W.get c "__mro__" s) R fun m s => Then (W.iter m s) R fun l s => FirstDoc W read R k (l.filter keep) s
/-- For a class, unless that is not wanted: the first text in its mro without `object`. Else the first text of the object of that name in the mro of the owner. -/
def FinddocIs (i : U × Bool) (s : ω) (R : Out (Exc U) ω β) (k : U → ω → Prop) : Prop :=
  (fun k s => if i.2 then Inst W.toI R i.1 .type k s else k false s : Ques ω) (fun b s => if b then InMro W R i.1 (fun b => W.get b "__doc__") (· ≠ W.objectObj) k s else
    OwnerIs W R i.1 (fun w s => match w with
      | .no => k W.none s
      | .doc d => k d s
      | .at_ c name => InMro W R c (fun b => do W.get (← W.getO b name) "__doc__") (fun _ => true) k s) s) s
theorem walk_iff (R : Out (Exc U) ω β) (k : U → ω → Prop) : ∀ (l : List PStr) (c : U) (s : ω), WalkIs W R k l c s ↔ Then (walk W l c s) R k
  | [], c, s => by unfold WalkIs walk; rw [then_pure]
  | n :: l, c, s => by unfold WalkIs walk; rw [then_bind]; exact then_congr fun c s => walk_iff R k l c s
theorem findclass_iff (f : U) (s : ω) (R : Out (Exc U) ω β) (k : U → ω → Prop) : FindclassIs W f s R k ↔ Then (findclass W f s) R k := by
  unfold FindclassIs findclass Inst isA
  simp only [then_bind, then_ite, then_pure, walk_iff, not_iff']
  refine then_congr fun _ _ => then_congr fun c s => ite_congr' _ Iff.rfl (then_congr fun _ _ => then_congr fun _ _ => then_congr fun c s => then_congr fun b s => ?_)
  cases b <;> simp
where ite_congr' (p : Prop) [Decidable p] {a b c d : Prop} (h1 : a ↔ c) (h2 : b ↔ d) : (if p then a else b) ↔ if p then c else d := by split <;> assumption
theorem firstDoc_iff (read : U → M ω U U) (R : Out (Exc U) ω β) (k : U → ω → Prop) : ∀ (l : List U) (s : ω), FirstDoc W read R k l s ↔ Then (firstDoc W read l s) R k
  | [], s => by unfold FirstDoc firstDoc; rw [then_pure]
  | b :: l, s => by
    unfold FirstDoc firstDoc
    rw [then_bind, then_caught]
    refine tries_congr (fun d s => ?_) fun e s => ?_
    · dsimp only; rw [then_ite, firstDoc_iff read R k l s, then_pure]
    · dsimp only; rw [firstDoc_iff read R k l s]
theorem inMro_iff (R : Out (Exc U) ω β) (c : U) (read : U → M ω U U) (keep : U → Bool) (k : U → ω → Prop) (s : ω) : InMro W R c read keep k s ↔ Then (inMro W c read keep s) R k := by
  unfold InMro inMro; simp only [then_bind, firstDoc_iff]
theorem owned_iff (R : Out (Exc U) ω β) (o c name : U) (k : Owner U → ω → Prop) (s : ω) : Then (owned W o c name s) R k ↔ Owned W R o c name k s := by
  unfold owned Owned
  rw [then_bind]
  refine then_congr fun x s => ?_
  by_cases h : x = o <;> simp [h, then_pure]
theorem funcOwner_iff (R : Out (Exc U) ω β) (o : U) (n : String) (f : M ω U U) (k : Owner U → ω → Prop) (s : ω) : Then (funcOwner W o n f s) R k ↔ FuncOwner W R o n f k s := by
  unfold funcOwner FuncOwner; simp only [then_bind, then_ite, then_pure, findclass_iff, owned_iff]
theorem getOD_iff (o n d : U) (s : ω) (R : Out (Exc U) ω β) (k : U → ω → Prop) : Then (getOD W.toI o n d s) R k ↔ Tries (W.getO o n s) k fun e s => if W.isAttr e then k d s else R = (.error e, s) := then_caught' (W.getO o n) W.isAttr d s R k
theorem methodOwner_iff (R : Out (Exc U) ω β) (o : U) (k : Owner U → ω → Prop) (s : ω) : Then (methodOwner W o s) R k ↔ MethodOwner W R o k s := by
  unfold methodOwner MethodOwner SelfOwner Both Inst isA; simp only [then_bind, then_ite, then_pure, and_iff', getOD_iff]
theorem builtinOwner_iff (R : Out (Exc U) ω β) (o : U) (k : Owner U → ω → Prop) (s : ω) : Then (builtinOwner W o s) R k ↔ BuiltinOwner W R o k s := by
  unfold builtinOwner BuiltinOwner SelfOwner Both Inst isA; simp only [then_bind, then_ite, then_pure, and_iff']
theorem descrOwner_iff (R : Out (Exc U) ω β) (o : U) (k : Owner U → ω → Prop) (s : ω) : Then (descrOwner W o s) R k ↔ DescrOwner W R o k s := by
  unfold descrOwner slotOwner DescrOwner Both Inst isA; simp only [then_bind, then_ite, then_pure, and_iff', getD_iff]
theorem owner_iff (R : Out (Exc U) ω β) (o : U) (k : Owner U → ω → Prop) (s : ω) : Then (ownerOf W o s) R k ↔ OwnerIs W R o k s := by
  unfold ownerOf OwnerIs Either Inst isA
  have dd : ∀ s (k : Bool → ω → Prop), Then (isDataDescr W.toI o s) R k ↔ DataDescrIs W.toI o s R k := fun s k => (dataDescr_iff W.toI o s R k).symm
  simp only [then_bind, then_ite, then_pure, or_iff', methodDescr_iff, dd, methodOwner_iff, funcOwner_iff, builtinOwner_iff, descrOwner_iff]
theorem finddocE : Only (FinddocIs W) (finddoc W) := only fun i s R k => by
  unfold finddoc FinddocIs Inst isA
  simp only [then_bind, then_ite, then_pure, inMro_iff]
  have e : ∀ s, (Then (ownerOf W i.1 s) R fun w s => Then ((match w with | .no => pure W.none | .doc d => pure d | .at_ c name => inMro W c (fun b => do W.get (← W.getO b name) "__doc__") fun _ => true : M ω U U) s) R k) ↔
      OwnerIs W R i.1 (fun w s => match w with | .no => k W.none s | .doc d => k d s | .at_ c name => Then (inMro W c (fun b => do W.get (← W.getO b name) "__doc__") (fun _ => true) s) R k) s := fun s => by
    rw [← owner_iff]; refine then_congr fun w s => ?_; cases w <;> simp only [then_pure]
  simp only [e]
theorem findclassE : Only (FindclassIs W) (findclass W) := only fun f s R k => findclass_iff W f s R k
/-- The text that `object` finds, unless it is None or the text of the class of `o`, for `o` that is not `type`; None after an AttributeError of any of the questions. -/
def OwndocIs (o : U) (s : ω) (R : Out (Exc U) ω β) (k : U → ω → Prop) : Prop :=
  let bad : Exc U → ω → Prop := fun e s => if W.isAttr e then k W.none s else R = (.error e, s)
  Tries (W.ownDoc o s) (fun d s => if d = W.none ∨ o = W.typeObj then k d s else Tries (W.get (W.typeOf o) "__doc__" s) (fun t s => Tries (W.isinst t .str s) (fun b s => if b then Tries (W.eqS t d s) (fun b s => k (if b then W.none else d) s) bad else k d s) bad) bad) bad
theorem owndocE : Only (OwndocIs W) (getowndoc W) := only fun o s R k => by
  unfold OwndocIs getowndoc
  dsimp only
  rw [then_caught']
  have tb : ∀ {A B : Type} (m : M ω U A) (f : A → M ω U B) (s : ω) (p : B → ω → Prop) (q : Exc U → ω → Prop), Tries ((m >>= f) s) p q ↔ Tries (m s) (fun a s => Tries (f a s) p q) q := fun m f s p q => by
    rw [bind_run]; rcases m s with ⟨_ | _, _⟩ <;> simp only [tries_error, tries_ok]
  have tp : ∀ {A : Type} (a : A) (s : ω) (p : A → ω → Prop) (q : Exc U → ω → Prop), Tries ((pure a : M ω U A) s) p q ↔ p a s := fun a s p q => by rw [pure_run, tries_ok]
  rw [tb]
  refine tries_congr (fun d s => ?_) fun _ _ => Iff.rfl
  by_cases h : d = W.none
  · simp [h, tp]
  · by_cases h1 : o = W.typeObj
    · simp [h, h1, tp]
    · simp only [h, h1, if_false, or_self, ne_eq, not_false_eq_true, if_true]
      rw [tb]
      refine tries_congr (fun t s => ?_) fun _ _ => Iff.rfl
      unfold and_
      rw [tb, tb]
      refine tries_congr (fun b s => ?_) fun _ _ => Iff.rfl
      cases b
      · simp [tp]
      · simp only [if_true]; refine tries_congr (fun b s => ?_) fun _ _ => Iff.rfl; cases b <;> simp [tp]
/-- The text of the object, or its own text; if that is None the one of `_finddoc`. An AttributeError of the first, and an AttributeError or a TypeError of the second, make None. A text that is no str is None. -/
def GetdocIs (i : U × Bool × Bool) (s : ω) (R : Out (Exc U) ω β) (k : Option PStr → ω → Prop) : Prop :=
  let last : U → ω → Prop := fun d s => Inst W.toI R d .str (fun b s => k (if b then some (cleandoc (W.text d)) else none) s) s
  let second : U → ω → Prop := fun d s => if d = W.none then Tries (finddoc W (i.1, i.2.2) s) last fun e s => if W.isAttr e || W.isType e then k none s else R = (.error e, s) else last d s
  if i.2.1 then Tries (W.get i.1 "__doc__" s) second fun e s => if W.isAttr e then k none s else R = (.error e, s) else Then (getowndoc W i.1 s) R second
theorem getdocE : Only (GetdocIs W) (getdoc W) := only fun i s R k => by
  unfold GetdocIs getdoc rawDoc Inst
  dsimp only
  have l : ∀ d s, Then ((do if ← W.isinst d .str then pure (some (cleandoc (W.text d))) else pure none : M ω U (Option PStr)) s) R k ↔ Then (W.isinst d .str s) R fun b s => k (if b then some (cleandoc (W.text d)) else none) s := fun d s => by
    rw [then_bind]; refine then_congr fun b s => ?_; cases b <;> simp [then_pure]
  rcases i with ⟨o, a, b⟩
  have sec : ∀ d s, Then ((if d = W.none then tryX (do pure (some (← finddoc W (o, b)))) (fun e => if W.isAttr e || W.isType e then some (pure none) else none) else pure (some d) : M ω U (Option U)) s) R
      (fun x s => Then ((match x with | none => pure none | some d => do if ← W.isinst d .str then pure (some (cleandoc (W.text d))) else pure none : M ω U (Option PStr)) s) R k) ↔
      if d = W.none then Tries (finddoc W (o, b) s) (fun d s => Then (W.isinst d .str s) R fun b s => k (if b then some (cleandoc (W.text d)) else none) s) (fun e s => if W.isAttr e || W.isType e then k none s else R = (.error e, s))
      else Then (W.isinst d .str s) R fun b s => k (if b then some (cleandoc (W.text d)) else none) s := fun d s => by
    rw [then_ite, then_caught, then_pure]
    simp only [l, then_pure]
  rw [then_bind, then_bind]
  cases a
  · simp only [Bool.false_eq_true, if_false]
    rw [then_bind]
    refine then_congr fun d s => ?_
    rw [then_pure]; exact (sec d s).symm
  · simp only [if_true]
    rw [then_caught]
    refine tries_congr (fun d s => (sec d s).symm) fun e s => ?_
    simp only [then_pure]
end
end PyLean.CoreLibs.InspectMod
