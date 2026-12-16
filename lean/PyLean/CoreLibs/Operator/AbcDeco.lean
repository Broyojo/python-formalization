import PyLean.CoreLibs.Operator.Abc

/-!
Properties of the `abc` decorators: `abstractmethod`, Lib/abc.py:7-25, and the `__init__` of the deprecated
`abstractclassmethod`, :43-45, and `abstractstaticmethod`, :63-65. Each is an attribute store, `type(o).__setattr__`,
which is a user callback that can raise, followed by `return funcobj` or by `super().__init__(callable)`.
-/

namespace PyLean.CoreLibs.Operator

open PyLean

theorem update_lookup (w : AttrWorld) (f : ObjRef)
    (g : String × Option (List (String × Bool)) → String × Option (List (String × Bool))) (x : ObjRef) :
    (w.update f g).objs.lookup x = if x = f then (w.objs.lookup x).map g else w.objs.lookup x := by
  obtain ⟨l⟩ := w
  simp only [AttrWorld.update]
  induction l with
  | nil => by_cases h : x = f <;> simp [h]
  | cons p l ih =>
    obtain ⟨k, q⟩ := p
    by_cases hk : k = f
    · subst hk
      by_cases hx : x = k
      · subst hx; simp [List.lookup]
      · have : (x == k) = false := by simp [hx]
        simp [List.lookup, hx, this] at ih ⊢; exact ih
    · by_cases hx : x = k
      · subst hx
        simp [List.lookup, hk]
      · have : (x == k) = false := by simp [hx]
        simp [List.lookup, hk, this] at ih ⊢; exact ih

/-- The generic store on an object with a dict: the name now holds the value, and no other object changes. -/
theorem genericSetAttr_dict (w : AttrWorld) (f : ObjRef) (n : String) (v : Bool) (d : List (String × Bool))
    (hd : (w.entry f).2 = some d) :
    (genericSetAttr f n v w).2 = .ok () ∧ (genericSetAttr f n v w).1.attr f n = some v ∧
      ∀ o m, o ≠ f → (genericSetAttr f n v w).1.attr o m = w.attr o m := by
  cases hl : w.objs.lookup f with
  | none => simp [AttrWorld.entry, hl] at hd
  | some q =>
    obtain ⟨tn, dd⟩ := q
    have he : w.entry f = (tn, dd) := by simp [AttrWorld.entry, hl]
    rw [he] at hd
    simp only at hd
    subst hd
    simp only [genericSetAttr]
    rw [he]
    refine ⟨rfl, ?_, ?_⟩
    · simp [AttrWorld.attr, AttrWorld.entry, update_lookup, hl, List.lookup]
    · intro o m ho
      simp [AttrWorld.attr, AttrWorld.entry, update_lookup, ho]

/-- The generic store on an object with no dict raises and changes nothing. -/
theorem genericSetAttr_nodict (w : AttrWorld) (f : ObjRef) (n : String) (v : Bool) (hd : (w.entry f).2 = none) :
    genericSetAttr f n v w = (w, .error (noDictErr (w.entry f).1 n)) := by
  unfold genericSetAttr
  rcases h : w.entry f with ⟨tn, dd⟩
  rw [h] at hd
  simp only at hd
  subst hd
  rfl

/-- `abstractmethod(funcobj)`, Lib/abc.py:7-25, over every `type(funcobj).__setattr__`: the store is asked for
`__isabstractmethod__ = True` on `funcobj` itself; its exception propagates, with whatever it changed; otherwise the
result is `funcobj`, the same object, in the world the store left. With the generic `object.__setattr__`, an object
with a `__dict__` then has `__isabstractmethod__` True there and nothing else changed, as the docstring's "A decorator
indicating abstract methods" needs for `ABCMeta` to see it; one without a `__dict__` (a builtin function, a
`__slots__` instance) is an `AttributeError`. -/
def AbstractmethodMarks : Prop :=
  (∀ {σ : Type} (setattr : SetAttrFn σ) (f : ObjRef) (s s' : σ) (e : PyExc),
    (setattr f "__isabstractmethod__" true s = (s', .error e) → abstractmethod setattr f s = (s', .error e)) ∧
    (setattr f "__isabstractmethod__" true s = (s', .ok ()) → abstractmethod setattr f s = (s', .ok f))) ∧
  (∀ (w : AttrWorld) (f : ObjRef),
    ((w.entry f).2.isSome →
      (abstractmethod genericSetAttr f w).2 = .ok f ∧
      (abstractmethod genericSetAttr f w).1.attr f "__isabstractmethod__" = some true ∧
      ∀ o m, o ≠ f → (abstractmethod genericSetAttr f w).1.attr o m = w.attr o m) ∧
    ((w.entry f).2 = none →
      abstractmethod genericSetAttr f w = (w, .error (noDictErr (w.entry f).1 "__isabstractmethod__"))))

theorem abstractmethodMarks_proven : AbstractmethodMarks := by
  refine ⟨?_, ?_⟩
  · intro σ setattr f s s' e
    exact ⟨fun h => by simp [abstractmethod, h], fun h => by simp [abstractmethod, h]⟩
  · intro w f
    refine ⟨fun hs => ?_, fun hn => ?_⟩
    · obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hs
      obtain ⟨h1, h2, h3⟩ := genericSetAttr_dict w f "__isabstractmethod__" true d hd
      have : genericSetAttr f "__isabstractmethod__" true w = ((genericSetAttr f "__isabstractmethod__" true w).1, .ok ()) := by
        rw [← h1]
      simp only [abstractmethod]
      rw [this]
      exact ⟨rfl, h2, h3⟩
    · simp only [abstractmethod]
      rw [genericSetAttr_nodict w f _ _ hn]

/-- `abstractclassmethod.__init__`, Lib/abc.py:43-45, and `abstractstaticmethod.__init__`, :63-65, over every
`type(callable).__setattr__` and every `super().__init__`: the store on `callable` comes first and its exception
propagates before `super().__init__` runs; otherwise `super().__init__(callable)` runs in the world the store left, and
its result, exception included, is the result. With the generic store, a callable with a `__dict__` already has
`__isabstractmethod__` True when `super().__init__` runs, and one without is an `AttributeError` with
`super().__init__` never called. Neither body warns in 3.15.2, though the classes are documented as deprecated. -/
def AbstractDescrInit : Prop :=
  (∀ {σ : Type} (setattr : SetAttrFn σ) (superInit : SuperInitFn σ) (self c : ObjRef) (s s' : σ) (e : PyExc),
    (setattr c "__isabstractmethod__" true s = (s', .error e) →
      abstractclassmethodInit setattr superInit self c s = (s', .error e) ∧
      abstractstaticmethodInit setattr superInit self c s = (s', .error e)) ∧
    (setattr c "__isabstractmethod__" true s = (s', .ok ()) →
      abstractclassmethodInit setattr superInit self c s = superInit self c s' ∧
      abstractstaticmethodInit setattr superInit self c s = superInit self c s')) ∧
  (∀ (superInit : SuperInitFn AttrWorld) (w : AttrWorld) (self c : ObjRef),
    ((w.entry c).2.isSome → ∃ w', w'.attr c "__isabstractmethod__" = some true ∧
      (∀ o m, o ≠ c → w'.attr o m = w.attr o m) ∧
      abstractclassmethodInit genericSetAttr superInit self c w = superInit self c w' ∧
      abstractstaticmethodInit genericSetAttr superInit self c w = superInit self c w') ∧
    ((w.entry c).2 = none →
      let r := (w, .error (noDictErr (w.entry c).1 "__isabstractmethod__"))
      abstractclassmethodInit genericSetAttr superInit self c w = r ∧
      abstractstaticmethodInit genericSetAttr superInit self c w = r))

theorem abstractDescrInit_proven : AbstractDescrInit := by
  refine ⟨?_, ?_⟩
  · intro σ setattr superInit self c s s' e
    exact ⟨fun h => by simp [abstractclassmethodInit, abstractstaticmethodInit, abstractDescrInit, h],
      fun h => by simp [abstractclassmethodInit, abstractstaticmethodInit, abstractDescrInit, h]⟩
  · intro superInit w self c
    refine ⟨fun hs => ?_, fun hn => ?_⟩
    · obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hs
      obtain ⟨h1, h2, h3⟩ := genericSetAttr_dict w c "__isabstractmethod__" true d hd
      have : genericSetAttr c "__isabstractmethod__" true w = ((genericSetAttr c "__isabstractmethod__" true w).1, .ok ()) := by
        rw [← h1]
      refine ⟨_, h2, h3, ?_, ?_⟩ <;>
        simp only [abstractclassmethodInit, abstractstaticmethodInit, abstractDescrInit] <;> rw [this]
    · simp only [abstractclassmethodInit, abstractstaticmethodInit, abstractDescrInit]
      rw [genericSetAttr_nodict w c _ _ hn]
      exact ⟨rfl, rfl⟩

/-! Witnesses: object 1 is a function (a dict), 2 a builtin, 3 a `__slots__` instance. -/

def wWorld : AttrWorld :=
  ⟨[(1, ("function", some [("__doc__", false)])), (2, ("builtin_function_or_method", none)), (3, ("S", none))]⟩

example : abstractmethod genericSetAttr 1 wWorld =
    (⟨[(1, ("function", some [("__isabstractmethod__", true), ("__doc__", false)])),
      (2, ("builtin_function_or_method", none)), (3, ("S", none))]⟩, .ok 1) := by decide +kernel

example : (abstractmethod genericSetAttr 2 wWorld).2 = .error (.named "AttributeError"
    "~'builtin_function_or_method' object has no attribute '__isabstractmethod__' and no __dict__ for setting new attributes") := by
  decide +kernel

/-- A `super().__init__` that checks the flag is already there: it is, so the store came first. -/
def superSeesFlag : SuperInitFn AttrWorld := fun _ c w =>
  if w.attr c "__isabstractmethod__" = some true then (w, .ok ()) else (w, .error (.valueError "not marked"))

example : (abstractclassmethodInit genericSetAttr superSeesFlag 9 1 wWorld).2 = .ok () := by decide +kernel

/-- A failing store: `super().__init__` (which would mark object 7) never runs. -/
def superMarks : SuperInitFn AttrWorld := fun _ _ w => (⟨(7, ("X", none)) :: w.objs⟩, .ok ())

example : abstractstaticmethodInit genericSetAttr superMarks 9 3 wWorld = (wWorld, .error (.named "AttributeError"
    "~'S' object has no attribute '__isabstractmethod__' and no __dict__ for setting new attributes")) := by
  decide +kernel

end PyLean.CoreLibs.Operator
