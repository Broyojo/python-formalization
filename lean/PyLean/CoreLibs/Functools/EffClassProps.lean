import PyLean.CoreLibs.Functools.EffWrapProps

/-!
`total_ordering`, `cmp_to_key`, `_PlaceholderType.__init_subclass__`, `cached_property.__get__`, `singledispatch` and
`singledispatchmethod` over any world (`Eff.lean`). `XIs f` says what `f` does on every path; the entry is `XIs` of the
mirror, and `EffWrong.lean` refutes it for wrong functions.
-/

namespace PyLean.CoreLibs.Functools.Eff

open PyLean PyLean.CoreLibs.Functools

section
variable {σ : Type}

/-! ### `total_ordering` -/

/-- `getattr(cls, op, None)` for each `op` in order gives the objects `vs`. -/
def ReadOps (W : EWorld σ) (cls : Ref) : List OrdOp → List Ref → σ → σ → Prop
  | [], [], s, s' => s = s'
  | o :: os, v :: vs, s, s' => ∃ m, ReadsOr W cls o.name W.none v s m ∧ ReadOps W cls os vs m s'
  | _, _, _, _ => False

/-- The operations whose attribute is not the one `object` has. -/
def ownOps (W : EWorld σ) (vs : List Ref) : List OrdOp :=
  ((ordOps.zip vs).filter (fun p => decide (p.2 ≠ W.objectAttr p.1.name))).map (·.1)

/-- `setattr` with each `(object, name, value)`, in order, up to the first that raises. -/
def setAll (W : EWorld σ) : List (Ref × String × Ref) → EM σ Unit := forE (fun p => W.setattr p.1 p.2.1 p.2.2)

/-- The four functions of `_convert` for a root, by name: `Lib/functools.py:173-186`. -/
def genTable : OrdOp → List (OrdOp × String)
  | .lt => [(.gt, "_gt_from_lt"), (.le, "_le_from_lt"), (.ge, "_ge_from_lt")]
  | .le => [(.ge, "_ge_from_le"), (.lt, "_lt_from_le"), (.gt, "_gt_from_le")]
  | .gt => [(.lt, "_lt_from_gt"), (.ge, "_ge_from_gt"), (.le, "_le_from_gt")]
  | .ge => [(.le, "_le_from_ge"), (.gt, "_gt_from_ge"), (.lt, "_lt_from_ge")]

/-- `total_ordering(cls)`, on every path and in every world. `getattr(cls, op, None)` is read for `__lt__`, `__le__`,
`__gt__`, `__ge__` in that order, and an exception other than `AttributeError` ends it there. The roots are the
operations whose object is not the one `object` has. With none, the `ValueError`. Otherwise the first of them in that
order is the root, and for each operation that is no root, in the order of `_convert[root]`, the function that computes it
from the root gets that `__name__` and is set on `cls`: these `setattr`s, in this order, and nothing else. A refused one
is the outcome, and the state keeps the ones before it; without one, `cls` itself is returned. -/
def TotalOrderingIs (to : {σ : Type} → EWorld σ → Ref → EM σ Ref) : Prop :=
  ∀ (σ : Type) (W : EWorld σ) (cls : Ref) (s : σ),
    (∀ (pre post : List OrdOp) (o : OrdOp) (vs : List Ref) (s1 s2 : σ) (e : PyExc), ordOps = pre ++ o :: post →
      ReadOps W cls pre vs s s1 → W.getattr cls o.name s1 = (.error e, s2) → W.isAttr e = false →
      to W cls s = (.error e, s2)) ∧
    (∀ (vs : List Ref) (s1 : σ), ReadOps W cls ordOps vs s s1 →
      (ownOps W vs = [] →
        to W cls s = (.error (.valueError "must define at least one ordering operation: < > <= >="), s1)) ∧
      (∀ (root : OrdOp) (others : List OrdOp), ownOps W vs = root :: others →
        let calls := ((genTable root).filter (fun p => decide (p.1 ∉ ownOps W vs))).flatMap (fun p =>
          [(W.glob p.2, "__name__", W.str p.1.name), (cls, p.1.name, W.glob p.2)])
        Stops (setAll W calls s1) (to W cls s) ∧
        (∀ s2, setAll W calls s1 = (.ok (), s2) → to W cls s = (.ok cls, s2))))

def TotalOrderingBody : Prop := TotalOrderingIs (fun {_} W cls => totalOrderingE W cls)

theorem rootsE_ok (W : EWorld σ) (cls : Ref) : ∀ (os : List OrdOp) (vs : List Ref) (s s' : σ),
    ReadOps W cls os vs s s' →
    rootsE W cls os s = (.ok (((os.zip vs).filter (fun p => decide (p.2 ≠ W.objectAttr p.1.name))).map (·.1)), s')
  | [], [], s, s', h => by cases h; rfl
  | [], _ :: _, _, _, h => h.elim
  | _ :: _, [], _, _, h => h.elim
  | o :: os, v :: vs, s, s', ⟨m, h1, h2⟩ => by
    simp only [rootsE, bind_run, tryD_ok W _ _ _ _ _ _ h1, rootsE_ok W cls os vs m s' h2, pure_run, List.zip_cons_cons,
      List.filter_cons]
    by_cases hv : v = W.objectAttr o.name <;> simp [hv]

theorem rootsE_err (W : EWorld σ) (cls : Ref) (o : OrdOp) (post : List OrdOp) (s1 s2 : σ) (e : PyExc)
    (h : W.getattr cls o.name s1 = (.error e, s2)) (he : W.isAttr e = false) :
    ∀ (pre : List OrdOp) (vs : List Ref) (s : σ), ReadOps W cls pre vs s s1 →
    rootsE W cls (pre ++ o :: post) s = (.error e, s2)
  | [], [], s, hs => by cases hs; simp only [List.nil_append, rootsE, bind_run, tryD_err W _ _ _ _ _ _ h he]
  | [], _ :: _, _, hs => hs.elim
  | _ :: _, [], _, hs => hs.elim
  | p :: pre, v :: vs, s, ⟨m, h1, h2⟩ => by
    simp only [List.cons_append, rootsE, bind_run, tryD_ok W _ _ _ _ _ _ h1, rootsE_err W cls o post s1 s2 e h he pre vs m h2]

theorem fillE_eq (W : EWorld σ) (cls : Ref) (roots : List OrdOp) (root : OrdOp) : ∀ (os : List OrdOp) (s : σ),
    fillE W cls roots root os s = setAll W ((os.filter (fun o => decide (o ∉ roots))).flatMap (fun o =>
      [(W.glob (genName root o), "__name__", W.str o.name), (cls, o.name, W.glob (genName root o))])) s
  | [], s => rfl
  | o :: os, s => by
    by_cases ho : o ∈ roots
    · simp only [fillE, ho, not_true_eq_false, if_false, List.filter_cons, decide_false, Bool.false_eq_true]
      exact fillE_eq W cls roots root os s
    · simp only [fillE, ho, not_false_eq_true, if_true, List.filter_cons, decide_true, List.flatMap_cons,
        List.cons_append, List.nil_append, setAll, forE, bind_run]
      rcases W.setattr (W.glob (genName root o)) "__name__" (W.str o.name) s with ⟨_ | _, s1⟩
      · rfl
      · simp only []
        rcases W.setattr cls o.name (W.glob (genName root o)) s1 with ⟨_ | _, s2⟩
        · rfl
        · exact fillE_eq W cls roots root os s2

theorem genTable_eq (root : OrdOp) : genTable root = (convert root).map (fun p => (p.1, genName root p.1)) := by
  cases root <;> decide +kernel

theorem readOps_length (W : EWorld σ) (cls : Ref) : ∀ (os : List OrdOp) (vs : List Ref) (s s' : σ),
    ReadOps W cls os vs s s' → vs.length = os.length
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => h.elim
  | _ :: _, [], _, _, h => h.elim
  | _ :: os, _ :: vs, _, s', ⟨m, _, h⟩ => by simp [readOps_length W cls os vs m s' h]

theorem ownOps_max (W : EWorld σ) (vs : List Ref) (h : vs.length = 4) : maxRoot (ownOps W vs) = (ownOps W vs).head? := by
  match vs, h with
  | [a, b, c, d], _ =>
    by_cases h1 : a = W.objectAttr "__lt__" <;> by_cases h2 : b = W.objectAttr "__le__" <;>
      by_cases h3 : c = W.objectAttr "__gt__" <;> by_cases h4 : d = W.objectAttr "__ge__" <;>
      simp [ownOps, ordOps, OrdOp.name, maxRoot, h1, h2, h3, h4]

theorem totalOrderingBody_proven : TotalOrderingBody := by
  intro σ W cls s
  refine ⟨fun pre post o vs s1 s2 e hp hr h he => ?_, fun vs s1 hr => ⟨fun h0 => ?_, fun root others h => ?_⟩⟩
  · simp only [totalOrderingE, bind_run, hp, rootsE_err W cls o post s1 s2 e h he pre vs s hr]
  · have h1 := rootsE_ok W cls ordOps vs s s1 hr
    rw [show List.map _ _ = ownOps W vs from rfl, h0] at h1
    simp only [totalOrderingE, bind_run, h1]
    rfl
  · have h1 := rootsE_ok W cls ordOps vs s s1 hr
    rw [show List.map _ _ = ownOps W vs from rfl] at h1
    have h2 := ownOps_max W vs (readOps_length W cls _ _ _ _ hr)
    rw [h] at h2
    rw [show (root :: others).head? = some root from rfl, ← h] at h2
    have h3 : ∀ s, fillE W cls (ownOps W vs) root ((convert root).map (·.1)) s = setAll W
        (((genTable root).filter (fun p => decide (p.1 ∉ ownOps W vs))).flatMap (fun p =>
          [(W.glob p.2, "__name__", W.str p.1.name), (cls, p.1.name, W.glob p.2)])) s := by
      intro s
      rw [fillE_eq, genTable_eq, List.filter_map, List.filter_map, List.flatMap_map, List.flatMap_map]
      rfl
    have h4 : totalOrderingE W cls s = match setAll W
        (((genTable root).filter (fun p => decide (p.1 ∉ ownOps W vs))).flatMap (fun p =>
          [(W.glob p.2, "__name__", W.str p.1.name), (cls, p.1.name, W.glob p.2)])) s1 with
        | (.error e, s) => (.error e, s)
        | (.ok _, s) => (.ok cls, s) := by
      simp only [totalOrderingE, bind_run, h1, h2, h3, pure_run]
      generalize setAll W _ s1 = q
      rcases q with ⟨_ | _, _⟩ <;> rfl
    exact ⟨fun e s2 hx => by show totalOrderingE W cls s = _; rw [h4, hx],
      fun s2 hx => by show totalOrderingE W cls s = _; rw [h4, hx]⟩

/-! ### `cmp_to_key`, the pure-Python class -/

/-- The class `K` of the pure-Python `cmp_to_key(mycmp)`; the C twin is `KeyCallC` and `keyobject_richcompare`.

* `K(obj)` and `K(obj=obj)` make a new instance and set its `obj`; no argument, a second positional one, or `obj`
  twice are `K.__init__`'s `TypeError`s. (An unknown keyword is not stated.)
* For `<`, `<=`, `==`, `>`, `>=`: `self.obj` is read, then `other.obj`, of any object, so one that is no key works and one
  without `obj` is its `AttributeError`; then `mycmp(a, b)`; the result is the object that `result <op> 0` gives, not a
  truth value. The first exception on the way is the outcome.
* `!=` is not defined in `K`: it is the negated truth of what `==` gives, or `NotImplemented` if that is what it gives.
* `hash(k)` is a `TypeError`. -/
def CmpToKeyIs (compare : {σ : Type} → EWorld σ → Ref → CmpOp → Ref → Ref → EM σ Ref)
    (mk : {σ : Type} → EWorld σ → Ref → List Ref → List (String × Ref) → EM σ Ref) (hash : Ref → Py Ref) : Prop :=
  ∀ (σ : Type) (W : EWorld σ) (mycmp x y : Ref) (s : σ),
    (∀ op : CmpOp, op ≠ .ne →
      let r := compare W mycmp op x y s
      Stops (W.getattr x "obj" s) r ∧
      (∀ a s1, W.getattr x "obj" s = (.ok a, s1) →
        Stops (W.getattr y "obj" s1) r ∧
        (∀ b s2, W.getattr y "obj" s1 = (.ok b, s2) →
          Stops (W.call mycmp [a, b] [] s2) r ∧
          (∀ c s3, W.call mycmp [a, b] [] s2 = (.ok c, s3) → r = W.cmp op c (W.int 0) s3)))) ∧
    (let eq := compare W mycmp .eq x y s
     let r := compare W mycmp .ne x y s
     Stops eq r ∧
     (∀ c s1, eq = (.ok c, s1) →
      (c = W.glob "NotImplemented" → r = (.ok c, s1)) ∧
      (c ≠ W.glob "NotImplemented" → Stops (W.truth c s1) r ∧
        (∀ t s2, W.truth c s1 = (.ok t, s2) → r = (.ok (W.bool (!t)), s2))))) ∧
    (let k := W.new (.key mycmp) s
     let fails (args : List Ref) (kw : List (String × Ref)) (m : String) :=
       mk W mycmp args kw s = (.error (.typeError ("cmp_to_key.<locals>.K.__init__() " ++ m)), k.2)
     (∀ kwargs ∈ [([x], []), ([], [("obj", x)])],
       Stops (W.setattr k.1 "obj" x k.2) (mk W mycmp kwargs.1 kwargs.2 s) ∧
       (∀ s1, W.setattr k.1 "obj" x k.2 = (.ok (), s1) → mk W mycmp kwargs.1 kwargs.2 s = (.ok k.1, s1))) ∧
     fails [] [] "missing 1 required positional argument: 'obj'" ∧
     fails [x, y] [] "takes 2 positional arguments but 3 were given" ∧
     fails [x] [("obj", y)] "got multiple values for argument 'obj'") ∧
    hash x = .error (.typeError "unhashable type: 'K'")

def CmpToKeyBody : Prop :=
  CmpToKeyIs (fun {_} W m op x y => keyCompare W m op x y) (fun {_} W m a k => keyNewE W m a k) (classHash "K" kNamespace)

theorem keyCompare_eq (W : EWorld σ) (m : Ref) (op : CmpOp) (h : op ≠ .ne) (x y : Ref) :
    keyCompare W m op x y = keyBody W m op x y := by
  cases op <;> first | rfl | exact absurd rfl h

theorem keyCompare_ne (W : EWorld σ) (m x y : Ref) : keyCompare W m .ne x y = (do
    let r ← keyBody W m .eq x y
    if r = W.glob "NotImplemented" then pure r
    else do
      let t ← W.truth r
      pure (W.bool (!t))) := rfl

theorem idxOf_obj : ["self", "obj"].idxOf "obj" = 1 := by decide

theorem cmpToKeyBody_proven : CmpToKeyBody := by
  intro σ W m x y s
  refine ⟨fun op hop => ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · simp only [keyCompare_eq W m op hop, keyBody, bind_run]
    refine ⟨fun e s1 h => by rw [h], fun a s1 h => ⟨fun e s2 h2 => ?_, fun b s2 h2 => ⟨fun e s3 h3 => ?_, fun c s3 h3 => ?_⟩⟩⟩
    · rw [h]; simp only []; rw [h2]
    · rw [h]; simp only []; rw [h2]; simp only []; rw [h3]
    · rw [h]; simp only []; rw [h2]; simp only []; rw [h3]
  · simp only [keyCompare_eq W m .eq (by decide), keyCompare_ne, bind_run]
    refine ⟨fun e s1 h => by rw [h], fun c s1 h => ⟨fun hc => ?_, fun hc => ⟨fun e s2 h2 => ?_, fun t s2 h2 => ?_⟩⟩⟩
    · rw [h]; simp only [ite_run, if_pos hc, pure_run]
    · rw [h]; simp only [ite_run, if_neg hc, bind_run]; rw [h2]
    · rw [h]; simp only [ite_run, if_neg hc, bind_run]; rw [h2]; rfl
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    all_goals
      have b : ∀ k : Ref, bindParams "cmp_to_key.<locals>.K.__init__" ["self", "obj"] 2 (k :: [x]) [] = .ok [some k, some x] ∧
          bindParams "cmp_to_key.<locals>.K.__init__" ["self", "obj"] 2 (k :: []) [("obj", x)] = .ok [some k, some x] :=
        fun k => ⟨rfl, by simp [bindParams, bindKw, bind, Except.bind, idxOf_obj]⟩
      constructor
      · intro e s1 h
        simp only [keyNewE, bind_run, EWorld.make, lift_run, (b _).1, (b _).2, List.getD_cons_succ, List.getD_cons_zero,
          Option.getD_some]
        rw [h]
      · intro s1 h
        simp only [keyNewE, bind_run, EWorld.make, lift_run, (b _).1, (b _).2, List.getD_cons_succ, List.getD_cons_zero,
          Option.getD_some]
        rw [h]; rfl
  · have e : ∀ k : Ref, bindParams "cmp_to_key.<locals>.K.__init__" ["self", "obj"] 2 (k :: []) [] =
        .error (.typeError ("cmp_to_key.<locals>.K.__init__() missing " ++ toString 1 ++ " required positional argument" ++
          "" ++ ": " ++ quoteNames ["obj"])) := fun _ => rfl
    show keyNewE W m [] [] s = _
    simp only [keyNewE, bind_run, EWorld.make, lift_run, e]
    exact congrArg (fun t => ((.error (.typeError t) : Py Ref), (W.new (.key m) s).2)) (by decide +kernel)
  · have e : ∀ k : Ref, bindParams "cmp_to_key.<locals>.K.__init__" ["self", "obj"] 2 (k :: [x, y]) [] =
        .error (.typeError ("cmp_to_key.<locals>.K.__init__" ++ ("() takes " ++ (Nat.repr 2 ++ (" positional arguments but " ++
          (Nat.repr 3 ++ " were given")))))) := by
      intro k
      simp [bindParams, bindKw, bind, Except.bind, toString, String.append_assoc]
      decide +kernel
    show keyNewE W m [x, y] [] s = _
    simp only [keyNewE, bind_run, EWorld.make, lift_run, e]
    exact congrArg (fun t => ((.error (.typeError t) : Py Ref), (W.new (.key m) s).2)) (by decide +kernel)
  · have e : ∀ k : Ref, bindParams "cmp_to_key.<locals>.K.__init__" ["self", "obj"] 2 (k :: [x]) [("obj", y)] =
        .error (.typeError ("cmp_to_key.<locals>.K.__init__" ++ ("() got multiple values for argument '" ++ ("obj" ++ "'")))) := by
      intro k
      simp [bindParams, bindKw, bind, Except.bind, idxOf_obj, toString, String.append_assoc]
    show keyNewE W m [x] [("obj", y)] s = _
    simp only [keyNewE, bind_run, EWorld.make, lift_run, e]
    exact congrArg (fun t => ((.error (.typeError t) : Py Ref), (W.new (.key m) s).2)) (by decide +kernel)
  · exact congrArg (fun t => (.error (.typeError t) : Py Ref)) (by decide +kernel)

/-! ### `_PlaceholderType.__init_subclass__` -/

/-- `_PlaceholderType` cannot be subclassed. `class name(_PlaceholderType, **kw)`, with any keywords, makes the class and
calls `__init_subclass__` on it, which reads its `__name__` and raises `TypeError` with that name in the text; an exception
of the read, of a metaclass's say, or of the format comes out instead. So no such statement gives a class, whatever the
world does. A direct call with any arguments does the same. -/
def InitSubclassIs (initS : {σ : Type} → EWorld σ → Ref → List Ref → List (String × Ref) → EM σ Unit)
    (stmt : {σ : Type} → EWorld σ → String → List (String × Ref) → EM σ Ref) : Prop :=
  ∀ (σ : Type) (W : EWorld σ) (cls : Ref) (args : List Ref) (kw : List (String × Ref)) (name : String) (s : σ),
    let r := initS W cls args kw s
    Stops (W.getattr cls "__name__" s) r ∧
    (∀ n s1, W.getattr cls "__name__" s = (.ok n, s1) →
      Stops (W.format n s1) r ∧
      (∀ t s2, W.format n s1 = (.ok t, s2) →
        r = (.error (.typeError ("type '" ++ t ++ "' is not an acceptable base type")), s2))) ∧
    (let c := W.new (.cls name) s
     ∃ e s1, stmt W name kw s = (.error e, s1) ∧ initS W c.1 [] kw c.2 = (.error e, s1))

def InitSubclassBody : Prop :=
  InitSubclassIs (fun {_} W c a k => initSubclass W c a k) (fun {_} W n k => subclassPlaceholder W n k)

theorem initSubclassBody_proven : InitSubclassBody := by
  intro σ W cls args kw name s
  refine ⟨fun e s1 h => ?_, fun n s1 h => ⟨fun e s2 h2 => ?_, fun t s2 h2 => ?_⟩, ?_⟩
  · simp only [initSubclass, bind_run]; rw [h]
  · simp only [initSubclass, bind_run]; rw [h]; simp only []; rw [h2]
  · simp only [initSubclass, bind_run]; rw [h]; simp only []; rw [h2]
    simp only [raise_run]
    refine congrArg (fun m => ((.error (.typeError m) : Py Unit), s2)) ?_
    simp [toString]
  · simp only [subclassPlaceholder, initSubclass, bind_run, EWorld.make]
    rcases W.getattr (W.new (.cls name) s).1 "__name__" (W.new (.cls name) s).2 with ⟨e | n, s1⟩
    · exact ⟨e, s1, rfl, rfl⟩
    · simp only []
      rcases W.format n s1 with ⟨e | t, s2⟩
      · exact ⟨e, s2, rfl, rfl⟩
      · exact ⟨_, s2, rfl, rfl⟩

/-! ### `cached_property.__get__` -/

/-- `cached_property.__get__(self, instance)`, on every path and in every world.

* On the class (`instance` is `None`) it is `self`, and nothing runs.
* `self.attrname` still `None` is a `TypeError` with its text, before anything of the instance is read.
* `instance.__dict__` is read once, into `cache`. An `AttributeError` is a `TypeError` naming the type and the attribute
  name; `func` has not run. Another exception comes out.
* `cache.get(self.attrname, _NOT_FOUND)` decides: another object than `_NOT_FOUND` is the result, and `func` does not run.
* Otherwise `func(instance)` runs, whose exception comes out with nothing stored; then `cache[self.attrname] = val` stores
  into that same `cache`, also when `func` gave the instance another `__dict__`, under the name read then, and `val` is the
  result. A `TypeError` of that store is a `TypeError` of its own text; another exception comes out.
* Both of these texts are made by reading `type(instance).__name__`, its `repr`, `self.attrname` once more and its `repr`, in
  this order; the first exception of the four, whatever its class, is the outcome in place of the `TypeError`. -/
def CachedGetIs (get : {σ : Type} → EWorld σ → Ref → Ref → EM σ Ref) : Prop :=
  ∀ (σ : Type) (W : EWorld σ) (self inst : Ref) (s : σ),
    let r := get W self inst s
    -- the `TypeError` made after `s`, `text` around the type name and the attribute name; an exception of one of the two
    -- reads or of the two `repr`s on the way comes out instead
    let fails (text : String → String → String) (s : σ) : Prop :=
      Then (W.getattr (W.typeOf inst s) "__name__" s) r fun n s =>
      Then (W.repr n s) r fun t s =>
      Then (W.getattr self "attrname" s) r fun a s =>
      Then (W.repr a s) r fun u s => r = (.error (.typeError (text t u)), s)
    (inst = W.none → r = (.ok self, s)) ∧
    (inst ≠ W.none →
      Stops (W.getattr self "attrname" s) r ∧
      (∀ s1, W.getattr self "attrname" s = (.ok W.none, s1) → r = (.error (.typeError
        "Cannot use cached_property instance without calling __set_name__ on it."), s1)) ∧
      (∀ a s1, W.getattr self "attrname" s = (.ok a, s1) → a ≠ W.none →
        (∀ e s2, W.getattr inst "__dict__" s1 = (.error e, s2) →
          (W.isAttr e = false → r = (.error e, s2)) ∧
          (W.isAttr e = true →
            fails (fun t u => "No '__dict__' attribute on " ++ t ++ " instance to cache " ++ u ++ " property.") s2)) ∧
        (∀ cache s2, W.getattr inst "__dict__" s1 = (.ok cache, s2) →
          Stops (W.getattr cache "get" s2) r ∧
          (∀ g s3, W.getattr cache "get" s2 = (.ok g, s3) →
            Stops (W.getattr self "attrname" s3) r ∧
            (∀ b s4, W.getattr self "attrname" s3 = (.ok b, s4) →
              Stops (W.call g [b, W.glob "_NOT_FOUND"] [] s4) r ∧
              (∀ v s5, W.call g [b, W.glob "_NOT_FOUND"] [] s4 = (.ok v, s5) → v ≠ W.glob "_NOT_FOUND" →
                r = (.ok v, s5)) ∧
              (∀ s5, W.call g [b, W.glob "_NOT_FOUND"] [] s4 = (.ok (W.glob "_NOT_FOUND"), s5) →
                Stops (W.getattr self "func" s5) r ∧
                (∀ f s6, W.getattr self "func" s5 = (.ok f, s6) →
                  Stops (W.call f [inst] [] s6) r ∧
                  (∀ val s7, W.call f [inst] [] s6 = (.ok val, s7) →
                    let stored := (do let c ← W.getattr self "attrname"; W.setitem cache c val : EM σ Unit) s7
                    (∀ s8, stored = (.ok (), s8) → r = (.ok val, s8)) ∧
                    (∀ e s8, stored = (.error e, s8) →
                      (W.isType e = false → r = (.error e, s8)) ∧
                      (W.isType e = true → fails (fun t u => "The '__dict__' attribute on " ++ t ++
                        " instance does not support item assignment for caching " ++ u ++ " property.") s8)))))))))) 

def CachedGetBody : Prop := CachedGetIs (fun {_} W self inst => cachedGetE W self inst)

/-- The two messages: the four operations of `cpNames`, then the `TypeError`. -/
theorem cpFails (W : EWorld σ) (self inst : Ref) (text : String → String → String) (s : σ) (r : Py Ref × σ)
    (hr : r = (do let p ← cpNames W self inst; raise (.typeError (text p.1 p.2)) : EM σ Ref) s) :
    Then (W.getattr (W.typeOf inst s) "__name__" s) r fun n s =>
    Then (W.repr n s) r fun t s =>
    Then (W.getattr self "attrname" s) r fun a s =>
    Then (W.repr a s) r fun u s => r = (.error (.typeError (text t u)), s) := by
  subst hr
  simp only [cpNames, bind_run, EWorld.type]
  refine ⟨fun e s1 h => by rw [h], fun n s1 h => ?_⟩
  rw [h]; simp only []
  refine ⟨fun e s1 h => by rw [h], fun n s1 h => ?_⟩
  rw [h]; simp only []
  refine ⟨fun e s1 h => by rw [h], fun n s1 h => ?_⟩
  rw [h]; simp only []
  refine ⟨fun e s1 h => by rw [h], fun n s1 h => ?_⟩
  rw [h]; rfl

theorem cachedGetBody_proven : CachedGetBody := by
  intro σ W self inst s
  refine ⟨fun h => ?_, fun hi => ⟨fun e s1 h => ?_, fun s1 h => ?_, fun a s1 h ha => ⟨fun e s2 h2 => ⟨fun he => ?_,
    fun he => cpFails W self inst _ s2 _ ?_⟩, fun cache s2 h2 => ⟨fun e s3 h3 => ?_, fun g s3 h3 => ⟨fun e s4 h4 => ?_,
    fun b s4 h4 => ⟨fun e s5 h5 => ?_, fun v s5 h5 hv => ?_, fun s5 h5 => ⟨fun e s6 h6 => ?_, fun f s6 h6 =>
    ⟨fun e s7 h7 => ?_, fun val s7 h7 => ⟨fun s8 h8 => ?_, fun e s8 h8 => ⟨fun he => ?_,
    fun he => cpFails W self inst _ s8 _ ?_⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  · simp only [cachedGetE, if_pos h, pure_run]
  all_goals simp only [cachedGetE, if_neg hi, bind_run, tryE_run, ite_run]
  · rw [h]
  · rw [h]; simp only [if_true, raise_run]; rfl
  · rw [h]; simp only [if_neg ha]; rw [h2]; simp only [he, Bool.false_eq_true, if_false]
  · rw [h]; simp only [if_neg ha]; rw [h2]
    simp only [he, if_true, bind_run]
    rcases cpNames W self inst s2 with ⟨_ | ⟨t, u⟩, s3⟩
    · rfl
    · exact congrArg (fun m => ((.error (.typeError m) : Py Ref), s3)) (by simp [toString, String.append_assoc])
  · rw [h]; simp only [if_neg ha]; rw [h2]; simp only []; rw [h3]
  · rw [h]; simp only [if_neg ha]; rw [h2]; simp only []; rw [h3]; simp only []; rw [h4]
  · rw [h]; simp only [if_neg ha]; rw [h2]; simp only []; rw [h3]; simp only []; rw [h4]; simp only []; rw [h5]
  · rw [h]; simp only [if_neg ha]; rw [h2]; simp only []; rw [h3]; simp only []; rw [h4]; simp only []; rw [h5]
    simp only [if_neg hv, pure_run]
  · rw [h]; simp only [if_neg ha]; rw [h2]; simp only []; rw [h3]; simp only []; rw [h4]; simp only []; rw [h5]
    simp only [if_true]; rw [h6]
  · rw [h]; simp only [if_neg ha]; rw [h2]; simp only []; rw [h3]; simp only []; rw [h4]; simp only []; rw [h5]
    simp only [if_true]; rw [h6]; simp only []; rw [h7]
  · rw [h]; simp only [if_neg ha]; rw [h2]; simp only []; rw [h3]; simp only []; rw [h4]; simp only []; rw [h5]
    simp only [if_true]; rw [h6]; simp only []; rw [h7]; simp only [bind_run] at h8 ⊢; rw [h8]; rfl
  · rw [h]; simp only [if_neg ha]; rw [h2]; simp only []; rw [h3]; simp only []; rw [h4]; simp only []; rw [h5]
    simp only [if_true]; rw [h6]; simp only []; rw [h7]; simp only [bind_run] at h8 ⊢; rw [h8]
    simp only [he, Bool.false_eq_true, if_false]
  · rw [h]; simp only [if_neg ha]; rw [h2]; simp only []; rw [h3]; simp only []; rw [h4]; simp only []; rw [h5]
    simp only [if_true]; rw [h6]; simp only []; rw [h7]; simp only [bind_run] at h8 ⊢; rw [h8]
    simp only [he, if_true]
    rcases cpNames W self inst s8 with ⟨_ | ⟨t, u⟩, s9⟩
    · rfl
    · exact congrArg (fun m => ((.error (.typeError m) : Py Ref), s9)) (by simp [toString, String.append_assoc])

end

end PyLean.CoreLibs.Functools.Eff
