import PyLean.CoreLibs.Mobj.ObjLaws

/-! property, Objects/descrobject.c:1532-1989, CPython 3.15.2: the functions as they are written, and their laws. Programs, steps and laws are written as in Blt/Base.lean. -/

namespace PyLean.CoreLibs.Dsc

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Mobj

variable {O E S α β : Type}

/-- propertyobject: `none` is NULL -/
structure Fields (O : Type) where
  fget : Option O
  fset : Option O
  fdel : Option O
  doc : Option O
  name : Option O
  getterDoc : Bool
  deriving DecidableEq

/-- What property asks the rest of the interpreter for -/
structure PrEnv (O E S : Type) where
  none : O
  ofBool : Bool → O
  isAttrErr : E → Bool
  /-- the fields of a property now, and a store of them -/
  fields : O → S → Fields O
  put : O → Fields O → S → S
  /-- Py_IS_TYPE(x, &PyProperty_Type), PyObject_TypeCheck(x, &PyProperty_Type), PyObject_Type() -/
  exact : O → Bool
  isProperty : O → S → Bool
  typeOf : O → S → O
  /-- PyType_GetQualName(Py_TYPE(x)): NULL only when there is no memory -/
  qualName : O → S → Option O
  /-- `%R`, PyObject_GetOptionalAttr(), PyObject_SetAttr(), PyObject_IsTrue(), a call -/
  repr : O → Op E S String
  optAttr : O → String → Op E S (Option O)
  setAttr : O → String → O → Op E S Unit
  isTrue : O → Op E S Bool
  call : O → List O → Op E S O

/-- property_name() (:1671-1682) -/
def prName_ (N : PrEnv O E S) (p : O) : L E S (Option O) := withS fun s => match (N.fields p s).name with
  | some n => return some n
  | none => match (N.fields p s).fget with
    | none => return none
    | some g => op (N.optAttr g "__name__")
/-- The exception for a function that is not there (:1693-1715, :1736-1766) -/
def prMissing_ (N : PrEnv O E S) (p obj : O) (what : String) : L E S α := do
  let propname ← prName_ N p
  withS fun s => match N.qualName obj s with
    | none => fail "AttributeError" s!"property has no {what}"
    | some q => match propname with
      | some n => do
        let a ← op (N.repr n)
        let b ← op (N.repr q)
        fail "AttributeError" s!"property {a} of {b} object has no {what}"
      | none => do
        let b ← op (N.repr q)
        fail "AttributeError" s!"property of {b} object has no {what}"
/-- property_descr_get() (:1685-1718) -/
def prGet_ (N : PrEnv O E S) [DecidableEq O] (p : O) (obj : Option O) : L E S O := match obj with
  | none => return p
  | some x => if x = N.none then return p else withS fun s => match (N.fields p s).fget with
    | none => prMissing_ N p x "getter"
    | some g => op (N.call g [x])
/-- property_descr_set() (:1721-1783): no value is a deletion. -/
def prSet_ (N : PrEnv O E S) (p obj : O) (value : Option O) : L E S Unit := withS fun s => match value with
  | none => match (N.fields p s).fdel with
    | none => prMissing_ N p obj "deleter"
    | some f => do let _ ← op (N.call f [obj]); return ()
  | some v => match (N.fields p s).fset with
    | none => prMissing_ N p obj "setter"
    | some f => do let _ ← op (N.call f [obj, v]); return ()
/-- property_copy() (:1786-1821) -/
def prCopy_ (N : PrEnv O E S) [DecidableEq O] (old : O) (get set del : Option O) : L E S O := withS fun s =>
  let F := N.fields old s
  let type := N.typeOf old s
  let get := if get = none ∨ get = some N.none then F.fget.getD N.none else get.getD N.none
  let set := if set = none ∨ set = some N.none then F.fset.getD N.none else set.getD N.none
  let del := if del = none ∨ del = some N.none then F.fdel.getD N.none else del.getD N.none
  let doc := if F.getterDoc = true ∧ get ≠ N.none then N.none else F.doc.getD N.none
  do
    let new ← op (N.call type [get, set, del, doc])
    make fun s => (new, if N.isProperty new s = true then N.put new { N.fields new s with name := (N.fields old s).name } s else s)
/-- property_getter(), property_setter(), property_deleter() (:1597-1620) -/
def prGetter_ (N : PrEnv O E S) [DecidableEq O] (p f : O) : L E S O := prCopy_ N p (some f) none none
def prSetter_ (N : PrEnv O E S) [DecidableEq O] (p f : O) : L E S O := prCopy_ N p none (some f) none
def prDeleter_ (N : PrEnv O E S) [DecidableEq O] (p f : O) : L E S O := prCopy_ N p none none (some f)
/-- property_set_name() (:1630-1645) -/
def prSetName_ (N : PrEnv O E S) (p : O) (args : List O) : L E S O := match args with
  | [_, name] => make fun s => (N.none, N.put p { N.fields p s with name := some name } s)
  | l => fail "TypeError" s!"__set_name__() takes 2 positional arguments but {l.length} were given"
/-- property_init_impl() (:1861-1936): an argument that is left out is NULL. -/
def prInit_ (N : PrEnv O E S) [DecidableEq O] (p : O) (fget fset fdel doc : Option O) : L E S Unit := do
  let fget := if fget = some N.none then none else fget
  let fset := if fset = some N.none then none else fset
  let fdel := if fdel = some N.none then none else fdel
  let _ ← make fun s => ((), N.put p ⟨fget, fset, fdel, none, none, false⟩ s)
  let propDoc : Option O ← (if doc ≠ none ∧ doc ≠ some N.none then return doc else match fget with
    | none => return none
    | some g => do
      let v ← op (N.optAttr g "__doc__")
      let v := if v = some N.none then none else v
      if v ≠ none then make fun s => (v, N.put p { N.fields p s with getterDoc := true } s) else return v)
  if N.exact p = true then make fun s => ((), N.put p { N.fields p s with doc := propDoc } s) else do
    match ← try_ (N.setAttr p "__doc__" (propDoc.getD N.none)) with
    | .ok _ => return ()
    | .error e => withS fun s => if ¬(N.fields p s).getterDoc = true ∧ N.isAttrErr e = true then return () else throwX (.out e)
/-- property_get__name__() (:1939-1951) and property_set__name__() (:1954-1959) -/
def prGetName_ (N : PrEnv O E S) (p : O) : L E S O := do
  match ← prName_ N p with
  | none => fail "AttributeError" "'property' object has no attribute '__name__'"
  | some n => return n
def prPutName_ (N : PrEnv O E S) (p : O) (value : Option O) : L E S Unit := make fun s => ((), N.put p { N.fields p s with name := value } s)
/-- _PyObject_IsAbstract() (Objects/object.c:1251-1266) -/
def isAbstract_ (N : PrEnv O E S) (x : Option O) : L E S Bool := match x with
  | none => return false
  | some x => do match ← op (N.optAttr x "__isabstractmethod__") with
    | none => return false
    | some v => op (N.isTrue v)
/-- property_get___isabstractmethod__() (:1962-1989) -/
def prAbstract_ (N : PrEnv O E S) (p : O) : L E S O := withS fun s => do
  let a ← isAbstract_ N (N.fields p s).fget
  if a = true then return N.ofBool true else withS fun s => do
    let a ← isAbstract_ N (N.fields p s).fset
    if a = true then return N.ofBool true else withS fun s => do
      let a ← isAbstract_ N (N.fields p s).fdel
      if a = true then return N.ofBool true else return N.ofBool false

/-! ### The laws -/
/-- What the C code keeps of an argument: NULL for None and for one that is left out -/
def Kept (N : PrEnv O E S) (x u : Option O) : Prop := ((x = none ∨ x = some N.none) ∧ u = none) ∨ ∃ v, x = some v ∧ v ≠ N.none ∧ u = some v
/-- The name of a property: the one that is stored, else `__name__` of the getter; nothing without a getter, or when the getter has none. -/
def PrNameAt (N : PrEnv O E S) (p : O) (s : S) (y : Res E S (Option O)) : Prop :=
  (∀ n, (N.fields p s).name = some n → y = (.ok (some n), s)) ∧
  ((N.fields p s).name = none → Opt (N.fields p s).fget (y = (.ok none, s)) fun g => Out (N.optAttr g "__name__" s) y id)
def MissingAt (N : PrEnv O E S) (p obj : O) (what : String) (s : S) (y : Res E S β) : Prop :=
  Behind (PrNameAt N p s) y fun n s => Opt (N.qualName obj s) (y = (.error (.new "AttributeError" s!"property has no {what}"), s)) fun q =>
    (∀ v, n = some v → Ask (N.repr v s) y fun a s => Ask (N.repr q s) y fun b s => y = (.error (.new "AttributeError" s!"property {a} of {b} object has no {what}"), s)) ∧
    (n = none → Ask (N.repr q s) y fun b s => y = (.error (.new "AttributeError" s!"property of {b} object has no {what}"), s))
def PrSetAt (N : PrEnv O E S) (p obj : O) (value : Option O) (s : S) (y : Res E S Unit) : Prop :=
  Opt value (Opt (N.fields p s).fdel (MissingAt N p obj "deleter" s y) fun f => Out (N.call f [obj] s) y fun _ => ())
    fun v => Opt (N.fields p s).fset (MissingAt N p obj "setter" s y) fun f => Out (N.call f [obj, v] s) y fun _ => ()
/-- new is the function that the copy gets: the given one, but the old one for None; None when there is none. -/
def Picked (N : PrEnv O E S) (arg old : Option O) (new : O) : Prop :=
  (∀ v, arg = some v → v ≠ N.none → new = v) ∧ (arg = none ∨ arg = some N.none → new = old.getD N.none)
/-- The class is called with the functions and a doc, which is None when the old one is of the getter and the copy has a getter; a property that comes out gets the name that the old one has behind the call. -/
def CopyAt (N : PrEnv O E S) (p : O) (g st d : Option O) (s : S) (y : Res E S O) : Prop :=
  ∀ g' st' d' doc, Picked N g (N.fields p s).fget g' → Picked N st (N.fields p s).fset st' → Picked N d (N.fields p s).fdel d' →
    ((N.fields p s).getterDoc = true ∧ g' ≠ N.none → doc = N.none) → (¬((N.fields p s).getterDoc = true ∧ g' ≠ N.none) → doc = (N.fields p s).doc.getD N.none) →
    Ask (N.call (N.typeOf p s) [g', st', d', doc] s) y fun new s =>
      (N.isProperty new s = true → y = (.ok new, N.put new { N.fields new s with name := (N.fields p s).name } s)) ∧ (¬N.isProperty new s = true → y = (.ok new, s))
/-- The end of the start: a property itself keeps the doc in its field, one of a subclass gets it as its attribute `__doc__`, None too; an AttributeError of that is forgotten, unless the doc is of the getter. -/
def DocAt (N : PrEnv O E S) (p : O) (doc : Option O) (s : S) (y : Res E S Unit) : Prop :=
  (N.exact p = true → y = (.ok (), N.put p { N.fields p s with doc := doc } s)) ∧
  (¬N.exact p = true → Try (N.setAttr p "__doc__" (doc.getD N.none) s)
    (fun e s => (¬(N.fields p s).getterDoc = true ∧ N.isAttrErr e = true → y = (.ok (), s)) ∧ (¬(¬(N.fields p s).getterDoc = true ∧ N.isAttrErr e = true) → y = (.error (.out e), s)))
    fun _ s => y = (.ok (), s))
def InitAt (N : PrEnv O E S) (p : O) (fget fset fdel doc : Option O) (s : S) (y : Res E S Unit) : Prop :=
  ∀ g st d, Kept N fget g → Kept N fset st → Kept N fdel d →
    let s := N.put p ⟨g, st, d, none, none, false⟩ s
    (∀ v, doc = some v → v ≠ N.none → DocAt N p (some v) s y) ∧
    (doc = none ∨ doc = some N.none → Opt g (DocAt N p none s y) fun g => Ask (N.optAttr g "__doc__" s) y fun v s =>
      (v = none ∨ v = some N.none → DocAt N p none s y) ∧ ∀ w, v = some w → w ≠ N.none → DocAt N p (some w) (N.put p { N.fields p s with getterDoc := true } s) y)
/-- Is a function abstract: no for a missing one and for one without the attribute, else the truth of this. -/
def AbsAt (N : PrEnv O E S) (x : Option O) (s : S) (y : Res E S Bool) : Prop :=
  Opt x (y = (.ok false, s)) fun x => Ask (N.optAttr x "__isabstractmethod__" s) y fun v s => Opt v (y = (.ok false, s)) fun v => Out (N.isTrue v s) y id
def AbstractAt (N : PrEnv O E S) (p : O) (s : S) (y : Res E S O) : Prop :=
  Behind (AbsAt N (N.fields p s).fget s) y fun a s => (a = true → y = (.ok (N.ofBool true), s)) ∧ (¬a = true →
    Behind (AbsAt N (N.fields p s).fset s) y fun a s => (a = true → y = (.ok (N.ofBool true), s)) ∧ (¬a = true →
      Behind (AbsAt N (N.fields p s).fdel s) y fun a s => (a = true → y = (.ok (N.ofBool true), s)) ∧ (¬a = true → y = (.ok (N.ofBool false), s))))

structure PrFns where
  name : ∀ {O E S : Type}, PrEnv O E S → O → L E S (Option O)
  get : ∀ {O E S : Type}, PrEnv O E S → [DecidableEq O] → O → Option O → L E S O
  set : ∀ {O E S : Type}, PrEnv O E S → O → O → Option O → L E S Unit
  copy : ∀ {O E S : Type}, PrEnv O E S → [DecidableEq O] → O → Option O → Option O → Option O → L E S O
  getter : ∀ {O E S : Type}, PrEnv O E S → [DecidableEq O] → O → O → L E S O
  setter : ∀ {O E S : Type}, PrEnv O E S → [DecidableEq O] → O → O → L E S O
  deleter : ∀ {O E S : Type}, PrEnv O E S → [DecidableEq O] → O → O → L E S O
  setName : ∀ {O E S : Type}, PrEnv O E S → O → List O → L E S O
  init : ∀ {O E S : Type}, PrEnv O E S → [DecidableEq O] → O → Option O → Option O → Option O → Option O → L E S Unit
  getName : ∀ {O E S : Type}, PrEnv O E S → O → L E S O
  putName : ∀ {O E S : Type}, PrEnv O E S → O → Option O → L E S Unit
  abstract : ∀ {O E S : Type}, PrEnv O E S → O → L E S O
def prFns : PrFns := ⟨prName_, prGet_, prSet_, prCopy_, prGetter_, prSetter_, prDeleter_, prSetName_, prInit_, prGetName_, prPutName_, prAbstract_⟩
structure PrAt (F : PrFns) {O E S : Type} [DecidableEq O] (N : PrEnv O E S) (s : S) (p x n : O) (a b c d : Option O) : Prop where
  name : ∀ y, PrNameAt N p s y ↔ Gives (F.name N p) s y
  get : ∀ y, ((a = none ∨ a = some N.none → y = (.ok p, s)) ∧ ∀ o, a = some o → o ≠ N.none → Opt (N.fields p s).fget (MissingAt N p o "getter" s y) fun f => Out (N.call f [o] s) y id) ↔ Gives (F.get N p a) s y
  set : ∀ y, PrSetAt N p x a s y ↔ Gives (F.set N p x a) s y
  copy : ∀ y, CopyAt N p a b c s y ↔ Gives (F.copy N p a b c) s y
  getter : ∀ y, CopyAt N p (some x) none none s y ↔ Gives (F.getter N p x) s y
  setter : ∀ y, CopyAt N p none (some x) none s y ↔ Gives (F.setter N p x) s y
  deleter : ∀ y, CopyAt N p none none (some x) s y ↔ Gives (F.deleter N p x) s y
  setName : ∀ y, y = (.ok N.none, N.put p { N.fields p s with name := some n } s) ↔ Gives (F.setName N p [x, n]) s y
  setNameN : ∀ l : List O, l.length ≠ 2 → ∀ y, y = (.error (.new "TypeError" s!"__set_name__() takes 2 positional arguments but {l.length} were given"), s) ↔ Gives (F.setName N p l) s y
  init : ∀ y, InitAt N p a b c d s y ↔ Gives (F.init N p a b c d) s y
  getName : ∀ y, Behind (PrNameAt N p s) y (fun v s => Opt v (y = (.error (.new "AttributeError" "'property' object has no attribute '__name__'"), s)) fun v => y = (.ok v, s)) ↔ Gives (F.getName N p) s y
  putName : ∀ y, y = (.ok (), N.put p { N.fields p s with name := a } s) ↔ Gives (F.putName N p a) s y
  abstract : ∀ y, AbstractAt N p s y ↔ Gives (F.abstract N p) s y
def PrLaw (F : PrFns) : Prop := ∀ (O E S : Type) [DecidableEq O] (N : PrEnv O E S) s p x n a b c d, PrAt F N s p x n a b c d
def PrLaws : Prop := PrLaw prFns

theorem prName_iff {N : PrEnv O E S} {p s y} : PrNameAt N p s y ↔ Gives (prName_ N p) s y := opt_out' (opt_iff gives_pure fun _ => out_one) fun _ => gives_pure
theorem missing_iff {N : PrEnv O E S} {p obj : O} {what : String} {s} {y : Res E S β} : MissingAt N p obj what s y ↔ Gives (prMissing_ N p obj what) s y :=
  behind_iff (fun _ => prName_iff) fun _ _ => opt_iff gives_fail fun _ => opt_out' (ask_iff fun _ _ => gives_fail) fun _ => ask_iff fun _ _ => ask_iff fun _ _ => gives_fail
theorem prGet_iff [DecidableEq O] {N : PrEnv O E S} {p : O} {a : Option O} {s y} : ((a = none ∨ a = some N.none → y = (.ok p, s)) ∧ ∀ o, a = some o → o ≠ N.none → Opt (N.fields p s).fget (MissingAt N p o "getter" s y) fun f => Out (N.call f [o] s) y id) ↔ Gives (prGet_ N p a) s y := by
  cases a with
  | none => exact Iff.trans ⟨fun h => h.1 (.inl rfl), fun h => ⟨fun _ => h, nofun⟩⟩ gives_pure
  | some x =>
    refine Iff.trans ⟨fun h => ⟨fun e => h.1 (.inr (congrArg some e)), fun e => h.2 x rfl e⟩, fun h => ⟨fun e => h.1 (by simpa using e), fun o e q => by cases e; exact h.2 q⟩⟩ (if_iff gives_pure ?_)
    exact opt_iff missing_iff fun _ => out_one
theorem prSet_iff {N : PrEnv O E S} {p x : O} {a : Option O} {s y} : PrSetAt N p x a s y ↔ Gives (prSet_ N p x a) s y :=
  opt_iff (opt_iff missing_iff fun _ => out_bind) fun _ => opt_iff missing_iff fun _ => out_bind
theorem picked_iff [DecidableEq O] {N : PrEnv O E S} {g o : Option O} {n : O} : Picked N g o n ↔ n = if g = none ∨ g = some N.none then o.getD N.none else g.getD N.none := by
  unfold Picked; cases g with
  | none => simp
  | some v => by_cases h : v = N.none <;> simp [h]
theorem kept_iff [DecidableEq O] {N : PrEnv O E S} {x u : Option O} : Kept N x u ↔ u = if x = some N.none then none else x := by
  unfold Kept; cases x with
  | none => simp
  | some v => by_cases h : v = N.none <;> simp [h]
theorem copy_iff [DecidableEq O] {N : PrEnv O E S} {p : O} {g st d : Option O} {s y} : CopyAt N p g st d s y ↔ Gives (prCopy_ N p g st d) s y := by
  have step : ∀ g' st' d' doc, (Ask (N.call (N.typeOf p s) [g', st', d', doc] s) y fun new s =>
      (N.isProperty new s = true → y = (.ok new, N.put new { N.fields new s with name := (N.fields p s).name } s)) ∧ (¬N.isProperty new s = true → y = (.ok new, s))) ↔
      Gives (op (N.call (N.typeOf p s) [g', st', d', doc]) >>= fun new => make fun s => (new, if N.isProperty new s = true then N.put new { N.fields new s with name := (N.fields p s).name } s else s)) s y := fun _ _ _ _ =>
    ask_iff fun new s => by
      refine Iff.trans ?_ (make_last (f := fun s => (new, if N.isProperty new s = true then N.put new { N.fields new s with name := (N.fields p s).name } s else s)))
      by_cases h : N.isProperty new s = true <;> simp [h]
  refine Iff.trans ?_ (step _ _ _ _)
  constructor
  · intro h; exact h _ _ _ _ (picked_iff.2 rfl) (picked_iff.2 rfl) (picked_iff.2 rfl) (fun q => ite_eq_left q) (fun q => ite_eq_right q)
  · intro h g' st' d' doc h1 h2 h3 h4 h5
    have h1 := picked_iff.1 h1; have h2 := picked_iff.1 h2; have h3 := picked_iff.1 h3; subst h1 h2 h3
    have : doc = if (N.fields p s).getterDoc = true ∧ (if g = none ∨ g = some N.none then (N.fields p s).fget.getD N.none else g.getD N.none) ≠ N.none then N.none else (N.fields p s).doc.getD N.none := by
      rcases Decidable.em ((N.fields p s).getterDoc = true ∧ (if g = none ∨ g = some N.none then (N.fields p s).fget.getD N.none else g.getD N.none) ≠ N.none) with q | q
      · rw [ite_eq_left q]; exact h4 q
      · rw [ite_eq_right q]; exact h5 q
    subst this; exact h
theorem doc_iff {N : PrEnv O E S} {p : O} {doc : Option O} {s y} : DocAt N p doc s y ↔ Gives (if N.exact p = true then make fun s => ((), N.put p { N.fields p s with doc := doc } s) else do
    match ← try_ (N.setAttr p "__doc__" (doc.getD N.none)) with
    | .ok _ => return ()
    | .error e => withS fun s => if ¬(N.fields p s).getterDoc = true ∧ N.isAttrErr e = true then return () else throwX (.out e)) s y :=
  if_iff (make_last (f := fun s => ((), N.put p { N.fields p s with doc := doc } s))) (try_iff (fun _ _ => if_iff gives_pure gives_throw) fun _ _ => gives_pure)
theorem init_iff' [DecidableEq O] {N : PrEnv O E S} {p : O} {a b c d : Option O} {s y} : InitAt N p a b c d s y ↔ Gives (prInit_ N p a b c d) s y := by
  unfold InitAt prInit_
  refine Iff.trans (b := _) ⟨fun h => h _ _ _ (kept_iff.2 rfl) (kept_iff.2 rfl) (kept_iff.2 rfl), fun h g st dl h1 h2 h3 => by
    have h1 := kept_iff.1 h1; have h2 := kept_iff.1 h2; have h3 := kept_iff.1 h3; subst h1 h2 h3; exact h⟩ ?_
  dsimp only
  generalize (if a = some N.none then none else a) = g
  generalize (if b = some N.none then none else b) = st
  generalize (if c = some N.none then none else c) = dl
  rw [← make_iff (f := fun s => ((), N.put p ⟨g, st, dl, none, none, false⟩ s)) (K := fun _ s => Gives _ s y) fun _ _ => Iff.rfl]
  dsimp only
  generalize N.put p ⟨g, st, dl, none, none, false⟩ s = s
  rw [ite_bind]
  by_cases h : d ≠ none ∧ d ≠ some N.none
  · rw [ite_eq_left h, pure_bind_iff, ← doc_iff]
    obtain ⟨v, rfl⟩ := Option.ne_none_iff_exists'.1 h.1
    exact ⟨fun l => l.1 v rfl fun e => h.2 (congrArg some e), fun l => ⟨fun _ e _ => by cases e; exact l, fun e => by rcases e with e | e; cases e; exact absurd e h.2⟩⟩
  · rw [ite_eq_right h]
    have h' : d = none ∨ d = some N.none := by
      by_cases e : d = none
      · exact .inl e
      · exact .inr (Decidable.not_not.1 fun q => h ⟨e, q⟩)
    refine Iff.trans ⟨fun l => l.2 h', fun l => ⟨fun v e q => by rcases h' with h' | h' <;> rw [e] at h'; cases h'; exact absurd (Option.some.inj h') q, fun _ => l⟩⟩ ?_
    cases g with
    | none => dsimp only; rw [pure_bind_iff, ← doc_iff]; exact ⟨fun l => l.1 rfl, fun l => ⟨fun _ => l, nofun⟩⟩
    | some g =>
      dsimp only; rw [bind_bind]
      refine Iff.trans ⟨fun l => l.2 g rfl, fun l => ⟨nofun, fun _ e => by cases e; exact l⟩⟩ (ask_iff fun v s => ?_)
      rw [ite_bind]
      cases v with
      | none => simp only [ne_eq, reduceCtorEq, if_false, not_true_eq_false]; rw [pure_bind_iff, ← doc_iff]; simp
      | some w =>
        by_cases e : w = N.none
        · subst e; simp only [ne_eq, if_true, not_true_eq_false, if_false]; rw [pure_bind_iff, ← doc_iff]; simp
        · simp only [ne_eq, Option.some.injEq, e, if_false, reduceCtorEq, not_false_eq_true, if_true]
          rw [← make_iff (f := fun s => (some w, N.put p { N.fields p s with getterDoc := true } s)) (K := fun v s => DocAt N p v s y) fun _ _ => doc_iff]
          constructor
          · intro l; exact l.2 w rfl e
          · intro l; exact ⟨fun q => by rcases q with q | q <;> simp_all, fun _ q _ => by cases q; exact l⟩
theorem abs_iff' {N : PrEnv O E S} {x : Option O} {s y} : AbsAt N x s y ↔ Gives (isAbstract_ N x) s y := opt_iff gives_pure fun _ => ask_iff fun _ _ => opt_iff gives_pure fun _ => out_one
theorem prLaws : PrLaws := fun O E S _ N s p x n a b c d =>
  { name := fun _ => prName_iff
    get := fun _ => prGet_iff
    set := fun _ => prSet_iff
    copy := fun _ => copy_iff
    getter := fun _ => copy_iff
    setter := fun _ => copy_iff
    deleter := fun _ => copy_iff
    setName := fun _ => make_last (f := fun s => (N.none, N.put p { N.fields p s with name := some n } s))
    setNameN := fun l h y => by
      show _ ↔ Gives (prSetName_ N p l) s y
      match l with
      | [] => exact gives_fail
      | [_] => exact gives_fail
      | [_, _] => exact absurd rfl h
      | _ :: _ :: _ :: _ => exact gives_fail
    init := fun _ => init_iff'
    getName := fun _ => behind_iff (fun _ => prName_iff) fun _ _ => opt_iff gives_fail fun _ => gives_pure
    putName := fun _ => make_last (f := fun s => ((), N.put p { N.fields p s with name := a } s))
    abstract := fun _ => behind_iff (fun _ => abs_iff') fun _ _ => if_iff gives_pure (behind_iff (fun _ => abs_iff') fun _ _ => if_iff gives_pure (behind_iff (fun _ => abs_iff') fun _ _ => if_iff gives_pure gives_pure)) }
end PyLean.CoreLibs.Dsc
