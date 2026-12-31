import PyLean.CoreLibs.Dsc.Prop

/-! property and its Python equivalent, the class Property of Doc/howto/descriptor.rst:997-1035, CPython 3.15.2 -/

namespace PyLean.CoreLibs.Dsc

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Mobj

variable {O E S α β : Type}

/-! ### The class Property, whose attributes fget, fset, fdel and `__doc__` are kept in the same fields: None is NULL there. -/
def held (N : PrEnv O E S) [DecidableEq O] (x : O) : Option O := if x = N.none then none else some x
def attr (N : PrEnv O E S) (u : Option O) : O := u.getD N.none
/-- `__init__`; getAttr is PyObject_GetAttr(). -/
def pyInit (N : PrEnv O E S) [DecidableEq O] (getAttr : O → String → Op E S O) (p fget fset fdel doc : O) : L E S Unit := do
  let _ ← make fun s => ((), N.put p { N.fields p s with fget := held N fget, fset := held N fset, fdel := held N fdel } s)
  let doc ← (if doc = N.none ∧ fget ≠ N.none then op (getAttr fget "__doc__") else return doc)
  make fun s => ((), N.put p { N.fields p s with doc := held N doc } s)
/-- `__get__` -/
def pyGet (N : PrEnv O E S) [DecidableEq O] (p obj : O) : L E S O :=
  if obj = N.none then return p else withS fun s => if attr N (N.fields p s).fget = N.none then fail "AttributeError" "" else op (N.call (attr N (N.fields p s).fget) [obj])
/-- `__set__` and `__delete__` -/
def pySet (N : PrEnv O E S) [DecidableEq O] (p obj value : O) : L E S Unit :=
  withS fun s => if attr N (N.fields p s).fset = N.none then fail "AttributeError" "" else do let _ ← op (N.call (attr N (N.fields p s).fset) [obj, value]); return ()
def pyDelete (N : PrEnv O E S) [DecidableEq O] (p obj : O) : L E S Unit :=
  withS fun s => if attr N (N.fields p s).fdel = N.none then fail "AttributeError" "" else do let _ ← op (N.call (attr N (N.fields p s).fdel) [obj]); return ()
/-- `getter`, `setter`, `deleter` -/
def pyGetter (N : PrEnv O E S) (p f : O) : L E S O := withS fun s => op (N.call (N.typeOf p s) [f, attr N (N.fields p s).fset, attr N (N.fields p s).fdel, attr N (N.fields p s).doc])
def pySetter (N : PrEnv O E S) (p f : O) : L E S O := withS fun s => op (N.call (N.typeOf p s) [attr N (N.fields p s).fget, f, attr N (N.fields p s).fdel, attr N (N.fields p s).doc])
def pyDeleter (N : PrEnv O E S) (p f : O) : L E S O := withS fun s => op (N.call (N.typeOf p s) [attr N (N.fields p s).fget, attr N (N.fields p s).fset, f, attr N (N.fields p s).doc])

/-- A store is read back, and a later one replaces it. -/
structure Stores (N : PrEnv O E S) : Prop where
  read : ∀ p f s, N.fields p (N.put p f s) = f
  over : ∀ p f g s, N.put p g (N.put p f s) = N.put p g s
/-- PyObject_GetOptionalAttr() is PyObject_GetAttr() with an AttributeError taken for a missing attribute. -/
def Optional (N : PrEnv O E S) (getAttr : O → String → Op E S O) : Prop := ∀ x a s, N.optAttr x a s = match getAttr x a s with
  | (.ok v, s) => (.ok (some v), s)
  | (.error e, s) => if N.isAttrErr e = true then (.ok none, s) else (.error e, s)
/-- No field holds None. __init__() sees to it. -/
def Proper (N : PrEnv O E S) (f : Fields O) : Prop := f.fget ≠ some N.none ∧ f.fset ≠ some N.none ∧ f.fdel ≠ some N.none
/-- What the C code does with a copy, and Property does not: a property gets the name of the old one. -/
def Named (N : PrEnv O E S) (p : O) (y : Res E S O) (new : O) (s : S) : Prop :=
  (N.isProperty new s = true → y = (.ok new, N.put new { N.fields new s with name := (N.fields p s).name } s)) ∧ (¬N.isProperty new s = true → y = (.ok new, s))
/-- A property on which __init__() has not run yet -/
def Fresh (f : Fields O) : Prop := f.doc = none ∧ f.name = none ∧ f.getterDoc = false
structure TwinAt {O E S : Type} [DecidableEq O] (F : PrFns) (N : PrEnv O E S) (getAttr : O → String → Op E S O) (s : S) (p x : O) (a b c d : O) : Prop where
  /-- With None both give the property itself; with a getter both call it, and agree in all. Without one Property raises an AttributeError without a text. -/
  getNone : ∀ y, Gives (F.get N p (some N.none)) s y ↔ Gives (pyGet N p N.none) s y
  get : (N.fields p s).fget ≠ none → ∀ y, Gives (F.get N p (some x)) s y ↔ Gives (pyGet N p x) s y
  getMissing : x ≠ N.none → (N.fields p s).fget = none → ∀ y, (MissingAt N p x "getter" s y ↔ Gives (F.get N p (some x)) s y) ∧ (y = (.error (.new "AttributeError" ""), s) ↔ Gives (pyGet N p x) s y)
  set : (N.fields p s).fset ≠ none → ∀ y, Gives (F.set N p x (some a)) s y ↔ Gives (pySet N p x a) s y
  setMissing : (N.fields p s).fset = none → ∀ y, (MissingAt N p x "setter" s y ↔ Gives (F.set N p x (some a)) s y) ∧ (y = (.error (.new "AttributeError" ""), s) ↔ Gives (pySet N p x a) s y)
  delete : (N.fields p s).fdel ≠ none → ∀ y, Gives (F.set N p x none) s y ↔ Gives (pyDelete N p x) s y
  deleteMissing : (N.fields p s).fdel = none → ∀ y, (MissingAt N p x "deleter" s y ↔ Gives (F.set N p x none) s y) ∧ (y = (.error (.new "AttributeError" ""), s) ↔ Gives (pyDelete N p x) s y)
  /-- For a property and no subclass the copies agree but for the name, unless the function is None or the note says that the doc is of the getter. Property hands on `__doc__`, C the field, and only without a subclass are they the same. -/
  getter : N.exact p = true → x ≠ N.none → (N.fields p s).getterDoc = false → ∀ y, Gives (F.getter N p x) s y ↔ Behind (Gives (pyGetter N p x) s) y (Named N p y)
  setter : N.exact p = true → x ≠ N.none → (N.fields p s).getterDoc = false → ∀ y, Gives (F.setter N p x) s y ↔ Behind (Gives (pySetter N p x) s) y (Named N p y)
  deleter : N.exact p = true → x ≠ N.none → (N.fields p s).getterDoc = false → ∀ y, Gives (F.deleter N p x) s y ↔ Behind (Gives (pyDeleter N p x) s) y (Named N p y)
  /-- For a property and no subclass the first __init__() leaves the same fields, and the note whether the doc is of the getter; a getter without `__doc__` is an AttributeError of Property only, and any other exception is one of both. -/
  init : N.exact p = true → Fresh (N.fields p s) → ∀ y z, Gives (pyInit N getAttr p a b c d) s y → Gives (F.init N p (some a) (some b) (some c) (some d)) s z →
    (∀ s', y = (.ok (), s') → ∃ t, z = (.ok (), N.put p { N.fields p s' with getterDoc := t } s')) ∧
    (∀ e s', y = (.error e, s') → ∃ e', e = .out e' ∧ (N.isAttrErr e' = true → z = (.ok (), N.put p { N.fields p s' with doc := none } s')) ∧ (N.isAttrErr e' = false → z = y))
def TwinLaw (F : PrFns) : Prop := ∀ (O E S : Type) [DecidableEq O] (N : PrEnv O E S) (getAttr : O → String → Op E S O) s p x a b c d, Stores N → Optional N getAttr → Proper N (N.fields p s) → TwinAt F N getAttr s p x a b c d
def TwinLaws : Prop := TwinLaw prFns

theorem held_eq [DecidableEq O] {N : PrEnv O E S} {x : O} : (if some x = some N.none then none else some x) = held N x := by unfold held; by_cases h : x = N.none <;> simp [h]
theorem run_make {f : S → α × S} {k : α → L E S β} {n s} : (make f >>= k).run n s = (k (f s).1).run n (f s).2 := rfl
theorem one_of_run {p : L E S α} {s z} (h : p.run 0 s = some z) {y} (g : Gives p s y) : y = z := gives_one g ⟨0, h⟩
theorem attr_some {N : PrEnv O E S} {u : Option O} (h : u ≠ none) (g : u ≠ some N.none) : ∃ f, u = some f ∧ attr N u = f ∧ f ≠ N.none := by
  cases u with | none => exact absurd rfl h | some f => exact ⟨f, rfl, rfl, fun e => g (congrArg some e)⟩
theorem twin_copy [DecidableEq O] {N : PrEnv O E S} {p : O} {g st d : Option O} {g' st' d' : O} {s y} (h1 : Picked N g (N.fields p s).fget g') (h2 : Picked N st (N.fields p s).fset st') (h3 : Picked N d (N.fields p s).fdel d')
    (h : (N.fields p s).getterDoc = false) : Gives (prCopy_ N p g st d) s y ↔ Behind (Gives (op (N.call (N.typeOf p s) [g', st', d', attr N (N.fields p s).doc])) s) y (Named N p y) := by
  rw [← copy_iff]
  refine Iff.trans (b := Ask (N.call (N.typeOf p s) [g', st', d', attr N (N.fields p s).doc] s) y (Named N p y)) ⟨fun l => l _ _ _ _ h1 h2 h3 (by simp [h]) fun _ => rfl, fun l g2 st2 d2 doc e1 e2 e3 _ e5 => ?_⟩ ?_
  · rw [picked_iff.1 e1, picked_iff.1 e2, picked_iff.1 e3, e5 (by simp [h]), ← picked_iff.1 h1, ← picked_iff.1 h2, ← picked_iff.1 h3]; exact l
  · constructor
    · intro l; refine ⟨up (N.call (N.typeOf p s) [g', st', d', attr N (N.fields p s).doc] s), ⟨0, rfl⟩, ?_⟩
      rcases hc : N.call (N.typeOf p s) [g', st', d', attr N (N.fields p s).doc] s with ⟨_ | _, _⟩ <;> rw [hc] at l <;> exact l
    · rintro ⟨r, ⟨_, hr⟩, l⟩; cases Option.some.inj hr
      rcases hc : N.call (N.typeOf p s) [g', st', d', attr N (N.fields p s).doc] s with ⟨_ | _, _⟩ <;> rw [hc] at l <;> exact l
theorem pick_new {N : PrEnv O E S} {x : O} {o : Option O} (h : x ≠ N.none) : Picked N (some x) o x := ⟨fun _ e _ => Option.some.inj e, fun q => by rcases q with q | q; cases q; exact absurd (Option.some.inj q) h⟩
theorem pick_old {N : PrEnv O E S} {o : Option O} : Picked N none o (attr N o) := ⟨nofun, fun _ => rfl⟩
theorem twin_init [DecidableEq O] {N : PrEnv O E S} {getAttr : O → String → Op E S O} {s : S} {p a b c d : O} (hs : Stores N) (ho : Optional N getAttr) (hx : N.exact p = true) (hf : Fresh (N.fields p s)) {y z}
    (hy : Gives (pyInit N getAttr p a b c d) s y) (hz : Gives (prInit_ N p (some a) (some b) (some c) (some d)) s z) :
    (∀ s', y = (.ok (), s') → ∃ t, z = (.ok (), N.put p { N.fields p s' with getterDoc := t } s')) ∧
    (∀ e s', y = (.error e, s') → ∃ e', e = .out e' ∧ (N.isAttrErr e' = true → z = (.ok (), N.put p { N.fields p s' with doc := none } s')) ∧ (N.isAttrErr e' = false → z = y)) := by
  have hz := init_iff'.2 hz _ _ _ (kept_iff.2 held_eq.symm) (kept_iff.2 held_eq.symm) (kept_iff.2 held_eq.symm)
  obtain ⟨n, hy⟩ := hy
  unfold pyInit at hy; rw [run_make] at hy; dsimp only at hy hz
  rw [hf.1, hf.2.1, hf.2.2] at hy
  generalize hs1 : N.put p ⟨held N a, held N b, held N c, none, none, false⟩ s = s1 at hy hz
  have f1 : N.fields p s1 = ⟨held N a, held N b, held N c, none, none, false⟩ := by rw [← hs1, hs.read]
  by_cases hd : d = N.none
  · have hz := hz.2 (.inr (congrArg some hd))
    by_cases ha : a = N.none
    · rw [ite_eq_right (by simp [ha])] at hy
      have hy : y = (.ok (), N.put p { N.fields p s1 with doc := held N d } s1) := (Option.some.inj hy).symm
      have hz := (hz.1 (by simp [held, ha])).1 hx
      refine ⟨fun s' e => ⟨false, ?_⟩, fun e s' q => by rw [hy] at q; cases q⟩
      rw [hy] at e; cases e; rw [hz, hs.read, hs.over, f1]; simp [held, hd]
    · rw [ite_eq_left ⟨hd, ha⟩] at hy
      have hz := hz.2 a (by simp [held, ha])
      dsimp only at hz; rw [ho] at hz
      rcases hg : getAttr a "__doc__" s1 with ⟨e | v, s2⟩ <;> rw [hg] at hz
      · have hy : y = (.error (.out e), s2) := by
          have q : bindR (some (up (getAttr a "__doc__" s1))) _ = some y := hy
          rw [hg] at q; exact (Option.some.inj q).symm
        refine ⟨fun s' q => (by rw [hy] at q; cases q), fun e' s' q => ?_⟩
        rw [hy] at q; cases q; refine ⟨e, rfl, fun h => ?_, fun h => ?_⟩
        · dsimp only at hz; rw [ite_eq_left h] at hz; exact (hz.1 (.inl rfl)).1 hx
        · dsimp only at hz; rw [ite_eq_right (by simp [h])] at hz; exact Eq.trans hz hy.symm
      · have hy : y = (.ok (), N.put p { N.fields p s2 with doc := held N v } s2) := by
          have q : bindR (some (up (getAttr a "__doc__" s1))) _ = some y := hy
          rw [hg] at q; exact (Option.some.inj q).symm
        refine ⟨fun s' q => ?_, fun e' s' q => by rw [hy] at q; cases q⟩
        rw [hy] at q; cases q
        by_cases hv : v = N.none
        · have hz := (hz.1 (.inr (congrArg some hv))).1 hx
          refine ⟨(N.fields p s2).getterDoc, ?_⟩; rw [hz, hs.read, hs.over]; simp [held, hv]
        · have hz := (hz.2 v rfl hv).1 hx
          refine ⟨true, ?_⟩; rw [hz, hs.read, hs.read, hs.over, hs.over]; simp [held, hv]
  · rw [ite_eq_right (by simp [hd])] at hy
    have hy : y = (.ok (), N.put p { N.fields p s1 with doc := held N d } s1) := (Option.some.inj hy).symm
    have hz := (hz.1 d rfl hd).1 hx
    refine ⟨fun s' e => ⟨false, ?_⟩, fun e s' q => by rw [hy] at q; cases q⟩
    rw [hy] at e; cases e; rw [hz, hs.read, hs.over, f1]; simp [held, hd]
theorem twinLaws : TwinLaws := fun O E S _ N getAttr s p x a b c d hs ho hp =>
  { getNone := fun y => by
      show Gives (if N.none = N.none then _ else _) s y ↔ Gives (if N.none = N.none then _ else _) s y
      rw [ite_eq_left rfl, ite_eq_left rfl]
    get := fun h y => by
      obtain ⟨f, hf, hf', hn⟩ := attr_some h hp.1
      show Gives (prGet_ N p (some x)) s y ↔ Gives (pyGet N p x) s y
      unfold prGet_ pyGet; dsimp only
      by_cases hx : x = N.none
      · rw [ite_eq_left hx, ite_eq_left hx]
      · rw [ite_eq_right hx, ite_eq_right hx, withS_iff, withS_iff, hf', hf, ite_eq_right hn]
    getMissing := fun hx h y => ⟨(prGet_iff (a := some x)).symm.trans ⟨fun l => (l.2 x rfl hx).1 h, fun l => ⟨fun q => by rcases q with q | q; cases q; exact absurd (Option.some.inj q) hx, fun o e _ => by cases e; exact ⟨fun _ => l, fun f q => by rw [h] at q; cases q⟩⟩⟩ |>.symm,
      by unfold pyGet; rw [ite_eq_right hx, withS_iff, h, ite_eq_left (by rfl)]; exact gives_fail⟩
    set := fun h y => by
      obtain ⟨f, hf, hf', hn⟩ := attr_some h hp.2.1
      show Gives (prSet_ N p x (some a)) s y ↔ Gives (pySet N p x a) s y
      unfold prSet_ pySet; rw [withS_iff, withS_iff, hf', hf, ite_eq_right hn]
    setMissing := fun h y => ⟨by show _ ↔ Gives (prSet_ N p x (some a)) s y; unfold prSet_; rw [withS_iff, h]; exact missing_iff, by unfold pySet; rw [withS_iff, h, ite_eq_left (by rfl)]; exact gives_fail⟩
    delete := fun h y => by
      obtain ⟨f, hf, hf', hn⟩ := attr_some h hp.2.2
      show Gives (prSet_ N p x none) s y ↔ Gives (pyDelete N p x) s y
      unfold prSet_ pyDelete; rw [withS_iff, withS_iff, hf', hf, ite_eq_right hn]
    deleteMissing := fun h y => ⟨by show _ ↔ Gives (prSet_ N p x none) s y; unfold prSet_; rw [withS_iff, h]; exact missing_iff, by unfold pyDelete; rw [withS_iff, h, ite_eq_left (by rfl)]; exact gives_fail⟩
    getter := fun _ hx h _ => twin_copy (pick_new hx) pick_old pick_old h
    setter := fun _ hx h _ => twin_copy pick_old (pick_new hx) pick_old h
    deleter := fun _ hx h _ => twin_copy pick_old pick_old (pick_new hx) h
    init := fun hx hf _ _ hy hz => twin_init hs ho hx hf hy hz }
end PyLean.CoreLibs.Dsc
