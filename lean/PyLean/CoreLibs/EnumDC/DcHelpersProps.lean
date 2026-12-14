import PyLean.CoreLibs.EnumDC.DcHelpers
import PyLean.CoreLibs.EnumDC.EnumMemberProps

/-!
Whole-body theorems for the helpers of Lib/dataclasses.py modelled in `DcHelpers.lean`. Each states every outcome, for
every state and every callback behaviour, in terms of the callbacks' results; most add a corollary for callbacks that
do not change the state, giving the exact text.
-/

namespace PyLean.CoreLibs.EnumDC

open PyLean

variable {σ O : Type}

/-- The `AttributeError` of an unset slot. -/
def attrErr (tn : List Char) (a : String) : PyExc :=
  .named "AttributeError" (String.ofList ("'".toList ++ tn ++ s!"' object has no attribute '{a}'".toList))

theorem liftPy_slotGet_apply (tn : List Char) (a : String) (v : Option O) (s : σ) :
    (liftPy (slotGet tn a v) : PyS σ O) s = match v with
      | some x => .ok x s
      | none => .error (attrErr tn a) s := by
  cases v <;> rfl

theorem liftPy_slotGet_bind {α : Type} (tn : List Char) (a : String) (v : Option O) (k : O → PyS σ α) (s : σ) :
    (liftPy (slotGet tn a v) >>= k) s = match v with
      | some x => k x s
      | none => .error (attrErr tn a) s := by
  cases v <;> rfl

theorem fmtS_apply (E : DcEnv σ O) (o : O) (s : σ) :
    fmtS E o s = match E.asStr o with
      | some t => .ok t s
      | none => E.fmt o s := by
  unfold fmtS; cases E.asStr o <;> rfl

theorem slotRepr_apply (E : DcEnv σ O) (tn : List Char) {V : Type} (view : σ → V) (a : String) (sel : V → Option O)
    (s : σ) : slotRepr E tn view a sel s = match sel (view s) with
      | none => .error (attrErr tn a) s
      | some v => E.repr v s := by
  simp only [slotRepr, bind_apply, get_apply]
  cases sel (view s) <;> rfl

/-- The `{self.<slot>!r}` fields of an f-string, every outcome: none gives `[]`; otherwise the first slot is read from
the current state (unset: its `AttributeError`, the state unchanged), its `repr()` runs, and the rest follow from the
state that left; the first exception goes out with its state. -/
def SlotReprsSteps : Prop :=
  ∀ (E : DcEnv σ O) (tn : List Char) (V : Type) (view : σ → V) (a : String) (sel : V → Option O)
    (rest : List (String × (V → Option O))) (s : σ),
    slotReprs E tn view [] s = .ok [] s ∧
    slotReprs E tn view ((a, sel) :: rest) s =
      match sel (view s) with
      | none => .error (attrErr tn a) s
      | some v =>
        match E.repr v s with
        | .error e s1 => .error e s1
        | .ok r s1 =>
          match slotReprs E tn view rest s1 with
          | .ok rs s2 => .ok (r :: rs) s2
          | .error e s2 => .error e s2

theorem slotReprsSteps_proven : @SlotReprsSteps σ O := by
  intro E tn V view a sel rest s
  refine ⟨rfl, ?_⟩
  simp only [slotReprs, bind_apply, slotRepr_apply]
  cases sel (view s) with
  | none => rfl
  | some v =>
    simp only
    cases E.repr v s with
    | error e s1 => rfl
    | ok r s1 => simp only [pure_apply]; cases slotReprs E tn view rest s1 <;> rfl

/-- `slotReprs` with a `repr` that does not change the state, on slots that are all set: the texts in order. -/
theorem slotReprs_pure (E : DcEnv σ O) (tn : List Char) {V : Type} (view : σ → V) (rep : O → List Char)
    (hr : ∀ o s, E.repr o s = .ok (rep o) s) (s : σ) :
    ∀ (l : List (String × (V → Option O))) (vs : List O), l.map (fun p => p.2 (view s)) = vs.map some →
      slotReprs E tn view l s = .ok (vs.map rep) s
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | (a, sel) :: rest, v :: vs, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨h1, h2⟩ := h
    simp only [slotReprs, bind_apply, slotRepr_apply, h1, hr, pure_apply,
      slotReprs_pure E tn view rep hr s rest vs h2, List.map_cons]

/-! ### `_FIELD_BASE.__init__` -/

/-- `_FIELD_BASE.__init__(self, name)`: `self.name = name` puts the key `name` in the instance `__dict__` (a present key
keeps its place, a new one goes last), nothing else; a data descriptor named `name` on the type takes the store instead,
with whatever it does. -/
def FieldBaseInitExact : Prop :=
  (∀ (h : DictHome σ O) (v : O) (s : σ), h.desc "name".toList = none →
    fieldBaseInit h v s = .ok () (h.setDict s (dictPut (h.dict s) "name".toList v))) ∧
  (∀ (h : DictHome σ O) (set : O → PyS σ Unit) (v : O) (s : σ), h.desc "name".toList = some set →
    fieldBaseInit h v s = set v s) ∧
  (∀ (d : IDict O) (v : O), (dictPut d "name".toList v).lookup "name".toList = some v ∧
    (∀ k', k' ≠ "name".toList → (dictPut d "name".toList v).lookup k' = d.lookup k'))

theorem fieldBaseInitExact_proven : @FieldBaseInitExact σ O := by
  refine ⟨fun h v s hd => ?_, fun h set v s hd => ?_, fun d v => ⟨(dictPut_props d _ v).1, (dictPut_props d _ v).2.1⟩⟩
  · simp only [fieldBaseInit, storeAttr, hd]; rfl
  · simp only [fieldBaseInit, storeAttr, hd]

/-! ### `InitVar` -/

/-- `InitVar.__init__(self, type)`: the `type` slot holds `type` and nothing else changes; through a data descriptor named
`type` that a subclass defines, its `__set__` runs instead. -/
def InitVarInitExact : Prop :=
  (∀ (set : σ → Option O → σ) (t : O) (s : σ), initVarInit set none t s = .ok () (set s (some t))) ∧
  (∀ (set : σ → Option O → σ) (d : O → PyS σ Unit) (t : O) (s : σ), initVarInit set (some d) t s = d t s)

theorem initVarInitExact_proven : @InitVarInitExact σ O :=
  ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩

/-- `InitVar.__repr__`, every outcome: an unset `type` slot is the `AttributeError`; a class gives
`dataclasses.InitVar[<__name__>]` with no code run; any other object runs the `__class__` lookup of `isinstance` first,
then (the slot read again from the state that left) its `repr()`, giving `dataclasses.InitVar[<repr>]`; the first
exception goes out with its state. -/
def InitVarReprExact : Prop :=
  ∀ (E : DcEnv σ O) (tn : List Char) (slot : σ → Option O) (kind : O → IVType σ O) (s : σ),
    (slot s = none → initVarRepr E tn slot kind s = .error (attrErr tn "type") s) ∧
    (∀ t n, slot s = some t → kind t = .cls n →
      initVarRepr E tn slot kind s = .ok ("dataclasses.InitVar[".toList ++ n ++ "]".toList) s) ∧
    (∀ t check, slot s = some t → kind t = .notType check →
      initVarRepr E tn slot kind s =
        match check s with
        | .error e s1 => .error e s1
        | .ok () s1 =>
          match slot s1 with
          | none => .error (attrErr tn "type") s1
          | some t' =>
            match E.repr t' s1 with
            | .ok r s2 => .ok ("dataclasses.InitVar[".toList ++ r ++ "]".toList) s2
            | .error e s2 => .error e s2)

theorem initVarReprExact_proven : @InitVarReprExact σ O := by
  intro E tn slot kind s
  refine ⟨fun h => ?_, fun t n h hk => ?_, fun t check h hk => ?_⟩
  · simp only [initVarRepr, bind_apply, get_apply, liftPy_slotGet_apply, h]
  · simp only [initVarRepr, bind_apply, get_apply, liftPy_slotGet_apply, h, hk, pure_apply]
  · simp only [initVarRepr, bind_apply, get_apply, liftPy_slotGet_apply, h, hk]
    cases check s with
    | error e s1 => rfl
    | ok u s1 =>
      simp only [bind_apply, get_apply, liftPy_slotGet_apply]
      cases slot s1 with
      | none => rfl
      | some t' => simp only [bind_apply, pure_apply]; cases E.repr t' s1 <;> rfl

/-! ### `Field` -/

/-- `Field.__init__`, every outcome, for an object kept in the state by `view` and `set` with the laws of a stored
value (`view (set s f) = f`, and a second store replaces the first): with `metadata` `None`, every slot is stored, `name`,
`type` and `_field_type` as `None`, `metadata` as `_EMPTY_METADATA`, the rest as given; with a mapping, `metadata` is the
new `mappingproxy` over it; with anything else (a `list` and a `tuple` included) the `TypeError` naming its type, after
`name` .. `compare` were stored and before the other four. -/
def FieldInitExact : Prop :=
  ∀ (E : DcEnv σ O) (view : σ → FieldObj O) (set : σ → FieldObj O → σ) (emptyMeta : O)
    (d df i r h c m k doc : O) (s : σ),
    (∀ s f, view (set s f) = f) → (∀ s f g, set (set s f) g = set s g) →
    let first : FieldObj O := { view s with name := some E.noneO, type := some E.noneO, default := some d, defaultFactory := some df, init := some i, repr := some r, hash := some h, compare := some c }
    (E.isNone m = true → fieldInit E view set emptyMeta d df i r h c m k doc s =
      .ok () (set s { first with metadata := some emptyMeta, kwOnly := some k, doc := some doc, fieldType := some E.noneO })) ∧
    (E.isNone m = false → E.proxyable m = true → fieldInit E view set emptyMeta d df i r h c m k doc s =
      .ok () (set s { first with metadata := some (E.proxy m), kwOnly := some k, doc := some doc, fieldType := some E.noneO })) ∧
    (E.isNone m = false → E.proxyable m = false → fieldInit E view set emptyMeta d df i r h c m k doc s =
      .error (.typeError (String.ofList ("mappingproxy() argument must be a mapping, not ".toList ++ E.tpName m)))
        (set s first))

theorem fieldInitExact_proven : @FieldInitExact σ O := by
  intro E view set emptyMeta d df i r h c m k doc s hvs hss
  refine ⟨fun hn => ?_, fun hn hp => ?_, fun hn hp => ?_⟩
  · simp only [fieldInit, bind_apply, modify_apply, hn, ↓reduceIte, pure_apply, hvs, hss]
  · simp only [fieldInit, bind_apply, modify_apply, hn, Bool.false_eq_true, ↓reduceIte, mappingProxy, hp, liftPy,
      pure_apply, hvs, hss]
  · simp only [fieldInit, bind_apply, modify_apply, hn, Bool.false_eq_true, ↓reduceIte, mappingProxy, hp, liftPy,
      throw_apply, hvs, hss]

/-- The labels of the eleven `!r` fields of `Field.__repr__`. -/
def fieldLabels : List String :=
  ["name", "type", "default", "default_factory", "init", "repr", "hash", "compare", "metadata", "kw_only", "doc"]

/-- `Field.__repr__`, every outcome: `'...'` with nothing run when this object's `repr` is already running; otherwise its
id is added to `repr_running`, the eleven slots `name`, `type`, `default`, `default_factory`, `init`, `repr`, `hash`,
`compare`, `metadata`, `kw_only`, `doc` are read and `repr()`ed in that order (`SlotReprsSteps`), then `_field_type` is
read and formatted, giving `Field(name=..,type=..,..,doc=..,_field_type=..)`; the id is removed again whether the body
returned or raised. With `repr` callbacks that do not change the state and every slot set, the exact text, and the state
as it was. -/
def FieldReprExact : Prop :=
  ∀ (E : DcEnv σ O) (rr : Running σ) (idOf : O → Nat) (self : O) (tn : List Char) (view : σ → FieldObj O) (s : σ),
    let key := idOf self
    let fin := fun s1 => rr.set s1 ((rr.get s1).filter (· != key))
    (key ∈ rr.get s → fieldRepr E rr idOf self tn view s = .ok "...".toList s) ∧
    (key ∉ rr.get s → fieldRepr E rr idOf self tn view s =
      match slotReprs E tn view fieldSlots (rr.set s (key :: rr.get s)) with
      | .error e s1 => .error e (fin s1)
      | .ok rs s1 =>
        match (view s1).fieldType with
        | none => .error (attrErr tn "_field_type") (fin s1)
        | some ft =>
          match fmtS E ft s1 with
          | .error e s2 => .error e (fin s2)
          | .ok t s2 => .ok ("Field(".toList ++ ((labelEq fieldLabels rs).map (· ++ ",".toList)).flatten ++
              "_field_type=".toList ++ t ++ ")".toList) (fin s2)) ∧
    (∀ (rep : O → List Char) (n ty d df i r h c m k doc ft : O) (t : List Char),
      (∀ o s, E.repr o s = .ok (rep o) s) →
      (∀ s l, rr.get (rr.set s l) = l) → (∀ s a b, rr.set (rr.set s a) b = rr.set s b) → (∀ s, rr.set s (rr.get s) = s) →
      (∀ s l, view (rr.set s l) = view s) →
      view s = { name := some n, type := some ty, default := some d, defaultFactory := some df, init := some i, repr := some r, hash := some h, compare := some c, metadata := some m, kwOnly := some k, doc := some doc, fieldType := some ft } →
      E.asStr ft = some t → key ∉ rr.get s →
      fieldRepr E rr idOf self tn view s = .ok ("Field(name=".toList ++ rep n ++ ",type=".toList ++ rep ty ++
        ",default=".toList ++ rep d ++ ",default_factory=".toList ++ rep df ++ ",init=".toList ++ rep i ++
        ",repr=".toList ++ rep r ++ ",hash=".toList ++ rep h ++ ",compare=".toList ++ rep c ++
        ",metadata=".toList ++ rep m ++ ",kw_only=".toList ++ rep k ++ ",doc=".toList ++ rep doc ++
        ",_field_type=".toList ++ t ++ ")".toList) s) ∧
    ((∀ s l, rr.get (rr.set s l) = l) → (∀ s a b, rr.set (rr.set s a) b = rr.set s b) → (∀ s, rr.set s (rr.get s) = s) →
      (∀ s l, view (rr.set s l) = view s) → (view s).name = none → key ∉ rr.get s →
      fieldRepr E rr idOf self tn view s = .error (attrErr tn "name") s)

theorem filter_ne_cons_of_not_mem (k : Nat) (l : List Nat) (h : k ∉ l) :
    (k :: l).filter (· != k) = l := by
  simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rw [List.filter_eq_self]
  intro a ha
  have : a ≠ k := fun e => h (e ▸ ha)
  simpa using this

theorem fieldReprExact_proven : @FieldReprExact σ O := by
  intro E rr idOf self tn view s
  refine ⟨fun hk => ?_, fun hk => ?_, ?_, ?_⟩
  · simp only [fieldRepr, recursiveRepr, List.contains_iff_mem, hk, decide_true, ↓reduceIte]
  · simp only [fieldRepr, recursiveRepr, List.contains_iff_mem, hk, decide_false, Bool.false_eq_true, ↓reduceIte,
      fieldReprBody, bind_apply, get_apply, liftPy_slotGet_apply]
    cases slotReprs E tn view fieldSlots (rr.set s (idOf self :: rr.get s)) with
    | error e s1 => rfl
    | ok rs s1 =>
      simp only [bind_apply, get_apply, liftPy_slotGet_apply]
      cases (view s1).fieldType with
      | none => rfl
      | some ft =>
        simp only [bind_apply, pure_apply]
        cases fmtS E ft s1 with
        | error e s2 => rfl
        | ok t s2 => rfl
  · intro rep n ty d df i r h c m k doc ft t hr hgs hss hsg hv hview ha hk
    have hv' : view (rr.set s (idOf self :: rr.get s)) = view s := hv _ _
    have hsr := slotReprs_pure E tn view rep hr (rr.set s (idOf self :: rr.get s)) fieldSlots
      [n, ty, d, df, i, r, h, c, m, k, doc] (by rw [hv', hview]; rfl)
    simp only [fieldRepr, recursiveRepr, List.contains_iff_mem, hk, decide_false, Bool.false_eq_true, ↓reduceIte,
      fieldReprBody, bind_apply, get_apply, liftPy_slotGet_apply, hsr, hv', hview, fmtS_apply, ha, pure_apply, hgs,
      filter_ne_cons_of_not_mem _ _ hk, hss, hsg]
    simp [fieldSlots, labelEq]
  · intro hgs hss hsg hv hn hk
    have hv' : view (rr.set s (idOf self :: rr.get s)) = view s := hv _ _
    simp only [fieldRepr, recursiveRepr, List.contains_iff_mem, hk, decide_false, Bool.false_eq_true, ↓reduceIte,
      fieldReprBody, bind_apply, fieldSlots, slotReprs, slotRepr_apply, hv', hn, hgs,
      filter_ne_cons_of_not_mem _ _ hk, hss, hsg]

/-- `Field.__set_name__(owner, name)`, every outcome: an unset `default` is the `AttributeError`; then
`getattr(type(default), '__set_name__')`, whose `AttributeError` (or subclass) means no hook, any other exception going
out; a hook that is `None` or false does nothing (`None` with no code run); a true one is called with `default` read
again, `owner` and `name`, its result dropped, its exception going out. -/
def FieldSetNameExact : Prop :=
  ∀ (E : DcEnv σ O) (tn : List Char) (view : σ → FieldObj O) (owner name : O) (s : σ),
    fieldSetName E tn view owner name s =
      match (view s).default with
      | none => .error (attrErr tn "default") s
      | some d =>
        match E.getattr (E.typeOf d) "__set_name__".toList s with
        | .error e s1 => if E.catches e "AttributeError" then .ok () s1 else .error e s1
        | .ok f s1 =>
          if E.isNone f then .ok () s1 else
          match E.truth f s1 with
          | .error e s2 => .error e s2
          | .ok false s2 => .ok () s2
          | .ok true s2 =>
            match (view s2).default with
            | none => .error (attrErr tn "default") s2
            | some d' =>
              match E.call f [d', owner, name] s2 with
              | .ok _ s3 => .ok () s3
              | .error e s3 => .error e s3

theorem fieldSetNameExact_proven : @FieldSetNameExact σ O := by
  intro E tn view owner name s
  simp only [fieldSetName, bind_apply, get_apply, liftPy_slotGet_apply]
  cases (view s).default with
  | none => rfl
  | some d =>
    simp only [dcGetattrDflt, tryCatch_apply, bind_apply, Functor.map, EStateM.map]
    cases E.getattr (E.typeOf d) "__set_name__".toList s with
    | error e s1 =>
      simp only
      cases E.catches e "AttributeError" <;> rfl
    | ok f s1 =>
      simp only [truthOf]
      cases hn : E.isNone f with
      | true => simp only [↓reduceIte, bind_apply, pure_apply, Bool.false_eq_true]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, bind_apply]
        cases E.truth f s1 with
        | error e s2 => rfl
        | ok b s2 =>
          cases b with
          | false => rfl
          | true =>
            simp only [↓reduceIte, bind_apply, get_apply, liftPy_slotGet_apply]
            cases (view s2).default with
            | none => rfl
            | some d' => simp only [bind_apply, pure_apply]; cases E.call f [d', owner, name] s2 <;> rfl

/-! ### `_DataclassParams` -/

/-- `_DataclassParams.__init__`, for an object kept in the state with the laws of a stored value: the ten slots hold the
ten arguments, each its own (`init` in `init`, ..., `weakref_slot` in `weakref_slot`). -/
def ParamsInitExact : Prop :=
  ∀ (view : σ → ParamsObj O) (set : σ → ParamsObj O → σ) (a b c d e f g h i j : O) (s : σ),
    (∀ s p, view (set s p) = p) → (∀ s p q, set (set s p) q = set s q) →
    paramsInit view set a b c d e f g h i j s =
      .ok () (set s { init := some a, repr := some b, eq := some c, order := some d, unsafeHash := some e, frozen := some f, matchArgs := some g, kwOnly := some h, slots := some i, weakrefSlot := some j })

theorem paramsInitExact_proven : @ParamsInitExact σ O := by
  intro view set a b c d e f g h i j s hvs hss
  simp only [paramsInit, bind_apply, modify_apply, hvs, hss]

/-- The labels of `_DataclassParams.__repr__`. -/
def paramsLabels : List String :=
  ["init", "repr", "eq", "order", "unsafe_hash", "frozen", "match_args", "kw_only", "slots", "weakref_slot"]

/-- `_DataclassParams.__repr__`, every outcome: the ten slots read and `repr()`ed in order (`SlotReprsSteps`), giving
`_DataclassParams(init=..,repr=..,..,weakref_slot=..)`; with `repr` callbacks that do not change the state and every
slot set, the exact text; an unset `init` is the `AttributeError` with nothing run. -/
def ParamsReprExact : Prop :=
  ∀ (E : DcEnv σ O) (tn : List Char) (view : σ → ParamsObj O) (s : σ),
    (paramsRepr E tn view s =
      match slotReprs E tn view paramsSlots s with
      | .error e s1 => .error e s1
      | .ok rs s1 => .ok ("_DataclassParams(".toList ++ ",".toList.intercalate (labelEq paramsLabels rs) ++
          ")".toList) s1) ∧
    (∀ (rep : O → List Char) (a b c d e f g h i j : O), (∀ o s, E.repr o s = .ok (rep o) s) →
      view s = { init := some a, repr := some b, eq := some c, order := some d, unsafeHash := some e, frozen := some f, matchArgs := some g, kwOnly := some h, slots := some i, weakrefSlot := some j } →
      paramsRepr E tn view s = .ok ("_DataclassParams(init=".toList ++ rep a ++ ",repr=".toList ++ rep b ++
        ",eq=".toList ++ rep c ++ ",order=".toList ++ rep d ++ ",unsafe_hash=".toList ++ rep e ++
        ",frozen=".toList ++ rep f ++ ",match_args=".toList ++ rep g ++ ",kw_only=".toList ++ rep h ++
        ",slots=".toList ++ rep i ++ ",weakref_slot=".toList ++ rep j ++ ")".toList) s) ∧
    ((view s).init = none → paramsRepr E tn view s = .error (attrErr tn "init") s)

theorem paramsReprExact_proven : @ParamsReprExact σ O := by
  intro E tn view s
  refine ⟨?_, fun rep a b c d e f g h i j hr hview => ?_, fun hn => ?_⟩
  · simp only [paramsRepr, bind_apply]
    cases slotReprs E tn view paramsSlots s <;> rfl
  · have hsr := slotReprs_pure E tn view rep hr s paramsSlots [a, b, c, d, e, f, g, h, i, j]
      (by rw [hview]; rfl)
    simp only [paramsRepr, bind_apply, hsr, pure_apply]
    simp [paramsSlots, labelEq, List.intercalate]
  · simp only [paramsRepr, bind_apply, paramsSlots, slotReprs, slotRepr_apply, hn]

/-! ### `_tuple_str` -/

/-- `_tuple_str(obj_name, fields)`, every outcome: `'()'` for no fields with nothing run; otherwise, per field in order,
`obj_name` formatted, `f.name` read, then formatted (`FORMAT_SIMPLE`: an exact `str` is itself, anything else runs
`format(x, '')`), giving `'(' + ','.join(...) + ',)'`; the first exception goes out with its state. With exact `str`s
and lookups that run no code: `(obj.a,obj.b,)`, the trailing comma kept for one field. -/
def TupleStrExact : Prop :=
  ∀ (E : DcEnv σ O) (objName : O) (s : σ),
    dcTupleStr E objName [] s = .ok "()".toList s ∧
    (∀ f fs, dcTupleStr E objName (f :: fs) s =
      match dcTupleStrParts E objName (f :: fs) s with
      | .ok ps s1 => .ok ("(".toList ++ ",".toList.intercalate ps ++ ",)".toList) s1
      | .error e s1 => .error e s1) ∧
    (∀ f fs, dcTupleStrParts E objName (f :: fs) s =
      match fmtS E objName s with
      | .error e s1 => .error e s1
      | .ok a s1 =>
        match E.getattr f "name".toList s1 with
        | .error e s2 => .error e s2
        | .ok n s2 =>
          match fmtS E n s2 with
          | .error e s3 => .error e s3
          | .ok b s3 =>
            match dcTupleStrParts E objName fs s3 with
            | .ok ps s4 => .ok ((a ++ ".".toList ++ b) :: ps) s4
            | .error e s4 => .error e s4) ∧
    (∀ (a : List Char) (nm : O → O) (txt : O → List Char) (fs : List O), E.asStr objName = some a →
      (∀ f s, E.getattr f "name".toList s = .ok (nm f) s) → (∀ f, E.asStr (nm f) = some (txt f)) →
      fs ≠ [] →
      dcTupleStr E objName fs s =
        .ok ("(".toList ++ ",".toList.intercalate (fs.map (fun f => a ++ ".".toList ++ txt f)) ++ ",)".toList) s)

theorem tupleStrParts_pure (E : DcEnv σ O) (objName : O) (a : List Char) (nm : O → O) (txt : O → List Char)
    (ha : E.asStr objName = some a) (hg : ∀ f s, E.getattr f "name".toList s = .ok (nm f) s)
    (ht : ∀ f, E.asStr (nm f) = some (txt f)) (s : σ) :
    ∀ fs : List O, dcTupleStrParts E objName fs s = .ok (fs.map (fun f => a ++ ".".toList ++ txt f)) s
  | [] => rfl
  | f :: fs => by
    simp only [dcTupleStrParts, bind_apply, fmtS_apply, ha, hg, ht, pure_apply,
      tupleStrParts_pure E objName a nm txt ha hg ht s fs, List.map_cons]

theorem tupleStrExact_proven : @TupleStrExact σ O := by
  intro E objName s
  refine ⟨rfl, fun f fs => ?_, fun f fs => ?_, fun a nm txt fs ha hg ht hne => ?_⟩
  · simp only [dcTupleStr, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, bind_apply]
    cases dcTupleStrParts E objName (f :: fs) s <;> rfl
  · simp only [dcTupleStrParts, bind_apply]
    cases fmtS E objName s with
    | error e s1 => rfl
    | ok a s1 =>
      simp only
      cases E.getattr f "name".toList s1 with
      | error e s2 => rfl
      | ok n s2 =>
        simp only
        cases fmtS E n s2 with
        | error e s3 => rfl
        | ok b s3 => simp only [pure_apply]; cases dcTupleStrParts E objName fs s3 <;> rfl
  · cases fs with
    | nil => exact absurd rfl hne
    | cons f fs =>
      simp only [dcTupleStr, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, bind_apply,
        tupleStrParts_pure E objName a nm txt ha hg ht s, pure_apply]

/-! ### `_FuncBuilder` -/

/-- One call of `add_fn`, its arguments. -/
structure FnCall (O : Type) where
  name : List Char
  args : List (List Char)
  body : List (List Char)
  locals : Option (IDict O)
  returnType : O
  overwriteError : OverwriteErr
  unconditionalAdd : Bool
  decorator : Option (List Char)
  annotationFields : Option O

def FnCall.run (fb : FuncBuilder O) (c : FnCall O) : FuncBuilder O :=
  addFn fb c.name c.args c.body c.locals c.returnType c.overwriteError c.unconditionalAdd c.decorator c.annotationFields

/-- The text `add_fn` appends for a call. -/
def FnCall.text (c : FnCall O) : List Char :=
  (match c.decorator with
   | some d => if d.isEmpty then [] else " ".toList ++ d ++ "\n".toList
   | none => []) ++ " def ".toList ++ c.name ++ "(".toList ++ ",".toList.intercalate c.args ++ "):\n".toList ++
    "\n".toList.intercalate c.body

/-- `_FuncBuilder.add_fn`, its whole effect: `locals` merged into `self.locals` key by key when given; the name recorded
in `overwrite_errors` with the value given when that is true (`True` or a non-empty `str`), and in
`unconditional_adds` with `True` when asked; the name appended to `names`; `(annotation_fields, return_type)` recorded
when `annotation_fields` is not `None`; and the text `[' <decorator>\n'] + ' def <name>(<a>,<b>):\n' + '\n'.join(body)`
appended to `src`, the decorator line only for a non-empty `str`. The examples are the ones checked on 3.15.2. -/
def AddFnExact : Prop :=
  (∀ (fb : FuncBuilder O) (c : FnCall O),
    let r := c.run fb
    r.names = fb.names ++ [c.name] ∧
    r.src = fb.src ++ [c.text] ∧
    r.globals = fb.globals ∧
    r.locals = (match c.locals with
      | some l => l.foldl (fun m p => dictPut m p.1 p.2) fb.locals
      | none => fb.locals) ∧
    r.overwriteErrors = (if c.overwriteError.truth then dictPut fb.overwriteErrors c.name c.overwriteError
      else fb.overwriteErrors) ∧
    r.unconditionalAdds = (if c.unconditionalAdd then dictPut fb.unconditionalAdds c.name true
      else fb.unconditionalAdds) ∧
    r.methodAnnotations = (match c.annotationFields with
      | some a => dictPut fb.methodAnnotations c.name (a, c.returnType)
      | none => fb.methodAnnotations)) ∧
  (∀ (rt a : O) (l : IDict O),
    FnCall.text { name := "f".toList, args := ["a".toList, "b".toList], body := ["  x".toList, "  y".toList], locals := some l, returnType := rt, overwriteError := .str "E".toList, unconditionalAdd := true, decorator := some "@d".toList, annotationFields := some a } = " @d\n def f(a,b):\n  x\n  y".toList ∧
    FnCall.text { name := "h".toList, args := [], body := [], locals := none, returnType := rt, overwriteError := .bool true, unconditionalAdd := false, decorator := none, annotationFields := none } =
      " def h():\n".toList ∧
    FnCall.text { name := "h".toList, args := [], body := ["  pass".toList], locals := none, returnType := rt, overwriteError := .str [], unconditionalAdd := false, decorator := some [], annotationFields := none } =
      " def h():\n  pass".toList) ∧
  OverwriteErr.truth (.str []) = false ∧ OverwriteErr.truth (.bool false) = false

theorem addFnExact_proven : @AddFnExact O := by
  refine ⟨fun fb c => ?_, fun rt a l => ⟨by simp only [FnCall.text]; decide, by simp only [FnCall.text]; decide, by simp only [FnCall.text]; decide⟩, rfl, rfl⟩
  obtain ⟨name, args, body, locals, rt, oe, ua, dec, af⟩ := c
  simp only [FnCall.run, FnCall.text, addFn, decoratorText, dcDictUpdate]
  cases locals <;> cases h1 : oe.truth <;> cases ua <;> cases af <;> cases dec <;>
    simp [h1]

/-- `_FuncBuilder.__init__(globals)` and the calls of `add_fn` after it: a new builder has no names, no text, no locals
and no recorded flags, and holds `globals`; after any calls, `names` lists their names in call order, `src` their texts
in call order, `globals` is still the one given, and `locals` is every call's `locals` merged in call order. -/
def FuncBuilderInitExact : Prop :=
  ∀ (g : O) (calls : List (FnCall O)),
    funcBuilderInit g = { names := [], src := [], globals := g, locals := [], overwriteErrors := [], unconditionalAdds := [], methodAnnotations := [] } ∧
    let r := calls.foldl FnCall.run (funcBuilderInit g)
    r.names = calls.map (·.name) ∧ r.src = calls.map FnCall.text ∧ r.globals = g ∧
    r.locals = calls.foldl (fun m c => match c.locals with
      | some l => l.foldl (fun m p => dictPut m p.1 p.2) m
      | none => m) []

theorem funcBuilder_fold (calls : List (FnCall O)) (fb : FuncBuilder O) :
    let r := calls.foldl FnCall.run fb
    r.names = fb.names ++ calls.map (·.name) ∧ r.src = fb.src ++ calls.map FnCall.text ∧ r.globals = fb.globals ∧
    r.locals = calls.foldl (fun m c => match c.locals with
      | some l => l.foldl (fun m p => dictPut m p.1 p.2) m
      | none => m) fb.locals := by
  induction calls generalizing fb with
  | nil => simp
  | cons c rest ih =>
    obtain ⟨h1, h2, h3, h4, -⟩ := addFnExact_proven.1 fb c
    obtain ⟨i1, i2, i3, i4⟩ := ih (c.run fb)
    simp only [List.foldl_cons, List.map_cons]
    refine ⟨by rw [i1, h1]; simp, by rw [i2, h2]; simp, by rw [i3, h3], by rw [i4, h4]⟩

theorem funcBuilderInitExact_proven : @FuncBuilderInitExact O := by
  intro g calls
  refine ⟨rfl, ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := funcBuilder_fold calls (funcBuilderInit g)
  exact ⟨by rw [h1]; rfl, by rw [h2]; rfl, h3, h4⟩

/-! ### `_field_assign`, `_init_param` -/

/-- `_field_assign(frozen, name, value, self_name)`, every outcome: the truth of `frozen` (`None` false with no code
run); when true, `repr(name)` and the line `'  __dataclass_builtins_object__.__setattr__(<self_name>,<repr>,<value>)'`;
when false, `name` formatted (`FORMAT_SIMPLE`) and the line `'  <self_name>.<name>=<value>'`; the first exception goes
out with its state. -/
def FieldAssignExact : Prop :=
  ∀ (E : DcEnv σ O) (frozen name : O) (value selfName : List Char) (s : σ),
    let plain := fun s1 => match fmtS E name s1 with
      | .ok n s2 => EStateM.Result.ok ("  ".toList ++ selfName ++ ".".toList ++ n ++ "=".toList ++ value) s2
      | .error e s2 => .error e s2
    fieldAssign E frozen name value selfName s =
      if E.isNone frozen then plain s else
      match E.truth frozen s with
      | .error e s1 => .error e s1
      | .ok false s1 => plain s1
      | .ok true s1 =>
        match E.repr name s1 with
        | .ok r s2 => .ok ("  __dataclass_builtins_object__.__setattr__(".toList ++ selfName ++ ",".toList ++ r ++
            ",".toList ++ value ++ ")".toList) s2
        | .error e s2 => .error e s2

theorem fieldAssignExact_proven : @FieldAssignExact σ O := by
  intro E frozen name value selfName s
  simp only [fieldAssign, bind_apply, truthOf]
  cases hn : E.isNone frozen with
  | true =>
    simp only [↓reduceIte, pure_apply, bind_apply, Bool.false_eq_true]
    cases fmtS E name s <;> rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases E.truth frozen s with
    | error e s1 => rfl
    | ok b s1 =>
      cases b with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, bind_apply]; cases fmtS E name s1 <;> rfl
      | true => simp only [↓reduceIte, bind_apply]; cases E.repr name s1 <;> rfl

/-- `_init_param(f)`, every outcome, `missing` being `MISSING`: with `default` and `default_factory` both `MISSING`,
the formatted name alone; with a `default`, `<name>=__dataclass_dflt_<name>__`, the name read and formatted twice (the
suffix first); with only a `default_factory`, `<name>=__dataclass_HAS_DEFAULT_FACTORY__`; an unset slot is its
`AttributeError`, in the order the source reads them. The `UnboundLocalError` the source could reach if no branch
assigned `default` never happens, since the slot reads run no code. -/
def InitParamExact : Prop :=
  ∀ (E : DcEnv σ O) (missing : O) (tn : List Char) (view : σ → FieldObj O) (s : σ),
    let nameOnly := fun (s1 : σ) (sfx : List Char) => match (view s1).name with
      | none => EStateM.Result.error (attrErr tn "name") s1
      | some n => match fmtS E n s1 with
        | .ok t s2 => .ok (t ++ sfx) s2
        | .error e s2 => .error e s2
    initParam E missing tn view s =
      match (view s).default with
      | none => .error (attrErr tn "default") s
      | some d =>
        if E.same d missing then
          match (view s).defaultFactory with
          | none => .error (attrErr tn "default_factory") s
          | some df =>
            if E.same df missing then nameOnly s []
            else nameOnly s "=__dataclass_HAS_DEFAULT_FACTORY__".toList
        else
          match (view s).name with
          | none => .error (attrErr tn "name") s
          | some n =>
            match fmtS E n s with
            | .error e s1 => .error e s1
            | .ok t s1 => nameOnly s1 ("=__dataclass_dflt_".toList ++ t ++ "__".toList)

theorem initParamExact_proven : @InitParamExact σ O := by
  intro E missing tn view s
  simp only [initParam, bind_apply, get_apply, liftPy_slotGet_apply]
  rcases h0 : (view s).default with _ | d
  · rfl
  · simp only
    rcases hd : E.same d missing with _ | _
    · simp only [Bool.false_eq_true, ↓reduceIte, pure_apply, bind_apply, get_apply, liftPy_slotGet_apply, h0, hd,
        Bool.not_false]
      rcases hn : (view s).name with _ | n
      · rfl
      · simp only [bind_apply, pure_apply]
        rcases hf : fmtS E n s with ⟨t, s1⟩ | ⟨e, s1⟩
        · simp only [bind_apply, get_apply, liftPy_slotGet_apply]
          rcases hn1 : (view s1).name with _ | n'
          · rfl
          · simp only [bind_apply, pure_apply]; cases fmtS E n' s1 <;> rfl
        · rfl
    · simp only [↓reduceIte, bind_apply, get_apply, liftPy_slotGet_apply]
      rcases h1 : (view s).defaultFactory with _ | df
      · rfl
      · simp only [pure_apply]
        rcases hf : E.same df missing with _ | _
        · simp only [Bool.false_eq_true, ↓reduceIte, bind_apply, get_apply, liftPy_slotGet_apply, h0, hd, h1, hf,
            Bool.not_true, Bool.not_false, pure_apply]
          rcases hn : (view s).name with _ | n
          · rfl
          · simp only [bind_apply, pure_apply]; cases fmtS E n s <;> rfl
        · simp only [↓reduceIte, pure_apply, bind_apply, get_apply, liftPy_slotGet_apply]
          rcases hn : (view s).name with _ | n
          · rfl
          · simp only [bind_apply, pure_apply]; cases fmtS E n s <;> rfl

/-! ### The annotation tests -/

/-- `_is_classvar`, `_is_initvar` and `_is_kw_only`, every outcome. `_is_classvar`: `typing.ClassVar` read; `a_type` being
it is `True` with nothing more run; otherwise `typing.get_origin` read and called on `a_type`, then `typing.ClassVar`
read again, and the result is whether the call's result is that object. `_is_initvar`: `dataclasses.InitVar` read;
`a_type` being it is `True`; otherwise it is read again and the result is whether `type(a_type)` is it.
`_is_kw_only`: `dataclasses.KW_ONLY` read, and whether `a_type` is it. Each lookup's exception goes out with its
state. -/
def AnnotationTestsExact : Prop :=
  ∀ (E : DcEnv σ O) (a m : O) (s : σ),
    isClassvar E a m s =
      (match E.getattr m "ClassVar".toList s with
      | .error e s1 => .error e s1
      | .ok cv s1 =>
        if E.same a cv then .ok true s1 else
        match E.getattr m "get_origin".toList s1 with
        | .error e s2 => .error e s2
        | .ok g s2 =>
          match E.call g [a] s2 with
          | .error e s3 => .error e s3
          | .ok r s3 =>
            match E.getattr m "ClassVar".toList s3 with
            | .error e s4 => .error e s4
            | .ok cv' s4 => .ok (E.same r cv') s4) ∧
    isInitvar E a m s =
      (match E.getattr m "InitVar".toList s with
      | .error e s1 => .error e s1
      | .ok iv s1 =>
        if E.same a iv then .ok true s1 else
        match E.getattr m "InitVar".toList s1 with
        | .error e s2 => .error e s2
        | .ok iv' s2 => .ok (E.same (E.typeOf a) iv') s2) ∧
    isKwOnly E a m s =
      (match E.getattr m "KW_ONLY".toList s with
      | .error e s1 => .error e s1
      | .ok k s1 => .ok (E.same a k) s1)

theorem annotationTestsExact_proven : @AnnotationTestsExact σ O := by
  intro E a m s
  refine ⟨?_, ?_, ?_⟩
  · simp only [isClassvar, bind_apply]
    cases E.getattr m "ClassVar".toList s with
    | error e s1 => rfl
    | ok cv s1 =>
      simp only
      cases E.same a cv with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, bind_apply]
        cases E.getattr m "get_origin".toList s1 with
        | error e s2 => rfl
        | ok g s2 =>
          simp only
          cases E.call g [a] s2 with
          | error e s3 => rfl
          | ok r s3 => simp only [bind_apply, pure_apply]; cases E.getattr m "ClassVar".toList s3 <;> rfl
  · simp only [isInitvar, bind_apply]
    cases E.getattr m "InitVar".toList s with
    | error e s1 => rfl
    | ok iv s1 =>
      simp only
      cases E.same a iv with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, bind_apply, pure_apply]
        cases E.getattr m "InitVar".toList s1 <;> rfl
  · simp only [isKwOnly, bind_apply, pure_apply]
    cases E.getattr m "KW_ONLY".toList s <;> rfl

/-! ### `_hash_set_none`, `_hash_exception` -/

/-- `_hash_set_none(cls, fields, func_builder)`: exactly `setattr(cls, '__hash__', None)` through the class's
`__setattr__` (whose exception, such as the `TypeError` of an immutable type, goes out), whatever `fields` and
`func_builder` are. -/
def HashSetNoneExact : Prop :=
  ∀ (E : DcEnv σ O) (cls fs fb : O) (s : σ), hashSetNone E cls fs fb s = E.setattr cls "__hash__".toList E.noneO s

theorem hashSetNoneExact_proven : @HashSetNoneExact σ O := fun _ _ _ _ _ => rfl

/-- `_hash_exception(cls, fields, func_builder)`: never returns; `cls.__name__` read and formatted, then the `TypeError`
`Cannot overwrite attribute __hash__ in class <name>`, or the exception of either step. -/
def HashExceptionExact : Prop :=
  ∀ (E : DcEnv σ O) (cls fs fb : O) (s : σ),
    hashException E cls fs fb s =
      (match E.getattr cls "__name__".toList s with
      | .error e s1 => .error e s1
      | .ok n s1 =>
        match fmtS E n s1 with
        | .error e s2 => .error e s2
        | .ok t s2 => .error (.typeError (String.ofList ("Cannot overwrite attribute __hash__ in class ".toList ++ t)))
            s2) ∧
    ∃ e s', hashException E cls fs fb s = .error e s'

theorem hashExceptionExact_proven : @HashExceptionExact σ O := by
  intro E cls fs fb s
  have h : hashException E cls fs fb s =
      (match E.getattr cls "__name__".toList s with
      | .error e s1 => .error e s1
      | .ok n s1 =>
        match fmtS E n s1 with
        | .error e s2 => .error e s2
        | .ok t s2 => .error (.typeError (String.ofList ("Cannot overwrite attribute __hash__ in class ".toList ++ t)))
            s2) := by
    simp only [hashException, bind_apply]
    cases E.getattr cls "__name__".toList s with
    | error e s1 => rfl
    | ok n s1 => simp only [bind_apply]; cases fmtS E n s1 <;> rfl
  refine ⟨h, ?_⟩
  rw [h]
  cases E.getattr cls "__name__".toList s with
  | error e s1 => exact ⟨e, s1, rfl⟩
  | ok n s1 =>
    simp only
    cases fmtS E n s1 with
    | error e s2 => exact ⟨e, s2, rfl⟩
    | ok t s2 => exact ⟨_, s2, rfl⟩

/-! ### `fields`, `_is_dataclass_instance`, `is_dataclass` -/

/-- `.values()` iterated (`valuesSrc`), every outcome: an exact `dict` gives an iterator over that dict object, new at
this state, every later step reading the dict as the state of that step holds it; anything else has `values` looked up
(its `AttributeError` going out as it is), called, and the result iterated to its end. A step over the dict is
`dictNextS` (`DictStep`, `DictIter.lean`). -/
def ValuesSrcExact : Prop :=
  ∀ (E : DcEnv σ O) (d : O) (s : σ),
    valuesSrc E d s =
      (match E.dictTab s d with
      | some t => .ok (.dict (fun s' => E.dictTab s' d) (dictIterOf t)) s
      | none =>
        match E.getattr d "values".toList s with
        | .error e s2 => .error e s2
        | .ok m s2 =>
          match E.call m [] s2 with
          | .error e s3 => .error e s3
          | .ok r s3 =>
            match E.iterAll r s3 with
            | .error e s4 => .error e s4
            | .ok vs s4 => .ok (.list vs) s4) ∧
    (∀ (tab : σ → Option (DictSet.PyDict O O)) (it : DictSet.DictIter), (VSrc.dict tab it : VSrc σ O O).next s =
      match dictNextS tab it s with
      | .error e s1 => .error e s1
      | .ok none s1 => .ok none s1
      | .ok (some (kv, it')) s1 => .ok (some (kv.2, .dict tab it')) s1) ∧
    (VSrc.list [] : VSrc σ O O).next s = .ok none s ∧
    (∀ (v : O) vs, (VSrc.list (v :: vs) : VSrc σ O O).next s = .ok (some (v, .list vs)) s)

theorem vsrc_dict_next {K V : Type} (tab : σ → Option (DictSet.PyDict K V)) (it : DictSet.DictIter) (s : σ) :
    (VSrc.dict tab it : VSrc σ K V).next s =
      match dictNextS tab it s with
      | .error e s1 => .error e s1
      | .ok none s1 => .ok none s1
      | .ok (some (kv, it')) s1 => .ok (some (kv.2, .dict tab it')) s1 := by
  simp only [VSrc.next]
  cases dictNextS tab it s with
  | error e s1 => rfl
  | ok o s1 => cases o <;> rfl

theorem valuesSrcExact_proven : @ValuesSrcExact σ O := by
  intro E d s
  refine ⟨?_, fun tab it => ?_, rfl, fun _ _ => rfl⟩
  rotate_left
  · simp only [VSrc.next]
    cases dictNextS tab it s with
    | error e s1 => rfl
    | ok o s1 => cases o <;> rfl
  simp only [valuesSrc, bind_apply, get_apply]
  cases E.dictTab s d with
  | some t => rfl
  | none =>
    simp only [bind_apply]
    cases E.getattr d "values".toList s with
    | error e s2 => rfl
    | ok m s2 =>
      simp only
      cases E.call m [] s2 with
      | error e s3 => rfl
      | ok r s3 => simp only [bind_apply]; cases E.iterAll r s3 <;> rfl

/-- `fields(class_or_instance)`, every outcome: `__dataclass_fields__` looked up, its `AttributeError` (or subclass)
becoming `TypeError('must be called with a dataclass type or instance')`, any other exception going out; then
`fields.values()` iterated (`ValuesSrcExact`): per step `next()` of the iterator first (for a dict: the dict as the
state then holds it, so a `_field_type` lookup that added or removed a key makes the next step the `RuntimeError`, and
one that moved keys is seen), then that value's `_field_type` read, keeping those that are `_FIELD`; the end of the
iterator ends the tuple. `fuel` is never exhausted (`dictNextS_fuel`). With `_field_type` lookups that run no code, over
collected values: exactly the values whose `_field_type` is `_FIELD`, in order. -/
def FieldsExact : Prop :=
  ∀ (E : DcEnv σ O) (mk x : O) (s : σ),
    dcFields E mk x s =
      (match E.getattr x "__dataclass_fields__".toList s with
      | .error e s1 =>
        if E.catches e "AttributeError" then .error (.typeError "must be called with a dataclass type or instance") s1
        else .error e s1
      | .ok d s1 =>
        match valuesSrc E d s1 with
        | .error e s2 => .error e s2
        | .ok src s2 => keepFields E mk src.fuel src s2) ∧
    (∀ (fuel : Nat) (src : VSrc σ O O), keepFields E mk fuel src s =
      match src.next s with
      | .error e s1 => .error e s1
      | .ok none s1 => .ok [] s1
      | .ok (some (v, src')) s1 =>
        match fuel with
        | 0 => .error .modelFuel s1
        | n + 1 =>
          match E.getattr v "_field_type".toList s1 with
          | .error e s2 => .error e s2
          | .ok t s2 =>
            match keepFields E mk n src' s2 with
            | .ok l s3 => .ok (if E.same t mk then v :: l else l) s3
            | .error e s3 => .error e s3) ∧
    (∀ (ft : O → O) (vs : List O), (∀ v s, E.getattr v "_field_type".toList s = .ok (ft v) s) →
      keepFields E mk vs.length (.list vs) s = .ok (vs.filter (fun v => E.same (ft v) mk)) s)

theorem keepFields_pure (E : DcEnv σ O) (mk : O) (ft : O → O) (hf : ∀ v s, E.getattr v "_field_type".toList s = .ok (ft v) s)
    (s : σ) : ∀ vs : List O, keepFields E mk vs.length (.list vs) s = .ok (vs.filter (fun v => E.same (ft v) mk)) s
  | [] => by simp only [List.length_nil, keepFields, VSrc.next, bind_apply, pure_apply, List.filter_nil]
  | v :: vs => by
    simp only [keepFields, VSrc.next, List.length_cons, bind_apply, pure_apply, hf,
      keepFields_pure E mk ft hf s vs, List.filter_cons]

theorem fieldsExact_proven : @FieldsExact σ O := by
  intro E mk x s
  refine ⟨?_, fun fuel src => ?_, fun ft vs hf => keepFields_pure E mk ft hf s vs⟩
  · simp only [dcFields, bind_apply, tryCatch_apply]
    cases E.getattr x "__dataclass_fields__".toList s with
    | error e s1 =>
      simp only
      cases E.catches e "AttributeError" <;> rfl
    | ok d s1 =>
      simp only
      cases valuesSrc E d s1 <;> rfl
  · cases fuel with
    | zero =>
      simp only [keepFields, bind_apply]
      cases src.next s with
      | error e s1 => rfl
      | ok o s1 => cases o <;> rfl
    | succ n =>
      simp only [keepFields, bind_apply]
      cases src.next s with
      | error e s1 => rfl
      | ok o s1 =>
        cases o with
        | none => rfl
        | some p =>
          obtain ⟨v, src'⟩ := p
          simp only [bind_apply]
          cases E.getattr v "_field_type".toList s1 with
          | error e s2 => rfl
          | ok t s2 => simp only [pure_apply]; cases keepFields E mk n src' s2 <;> rfl

/-- `_is_dataclass_instance(obj)` and `is_dataclass(obj)`, every outcome. The first looks up `__dataclass_fields__` on
`type(obj)`: success is `True`, an `AttributeError` (or subclass) `False`, anything else goes out. The second tests
`isinstance(obj, type)` first (its exception going out) and does the same lookup on `obj` itself when it is a class,
on `type(obj)` otherwise. -/
def IsDataclassExact : Prop :=
  ∀ (E : DcEnv σ O) (obj : O) (s : σ),
    isDataclassInstance E obj s =
      (match E.getattr (E.typeOf obj) "__dataclass_fields__".toList s with
      | .ok _ s1 => .ok true s1
      | .error e s1 => if E.catches e "AttributeError" then .ok false s1 else .error e s1) ∧
    isDataclass E obj s =
      (match E.isType obj s with
      | .error e s1 => .error e s1
      | .ok t s1 =>
        match E.getattr (if t then obj else E.typeOf obj) "__dataclass_fields__".toList s1 with
        | .ok _ s2 => .ok true s2
        | .error e s2 => if E.catches e "AttributeError" then .ok false s2 else .error e s2)

theorem isDataclassExact_proven : @IsDataclassExact σ O := by
  intro E obj s
  refine ⟨rfl, ?_⟩
  simp only [isDataclass, bind_apply]
  cases E.isType obj s <;> rfl

/-! ### `_dataclass_getstate`, `_dataclass_setstate` -/

/-- `_dataclass_getstate(self)`, every outcome: `fields(self)` (`FieldsExact`), then per field in order `f.name` read
and `getattr(self, name)`, the values in a list; the first exception goes out with its state. With lookups that run no
code: the values of the fields in order. -/
def GetstateExact : Prop :=
  ∀ (E : DcEnv σ O) (mk self : O) (s : σ),
    dataclassGetstate E mk self s =
      (match dcFields E mk self s with
      | .error e s1 => .error e s1
      | .ok fs s1 => getstateItems E self fs s1) ∧
    getstateItems E self [] s = .ok [] s ∧
    (∀ f fs, getstateItems E self (f :: fs) s =
      match E.getattr f "name".toList s with
      | .error e s1 => .error e s1
      | .ok n s1 =>
        match E.getattrO self n s1 with
        | .error e s2 => .error e s2
        | .ok v s2 =>
          match getstateItems E self fs s2 with
          | .ok vs s3 => .ok (v :: vs) s3
          | .error e s3 => .error e s3) ∧
    (∀ (nm : O → O) (val : O → O) (fs : List O), (∀ f s, E.getattr f "name".toList s = .ok (nm f) s) →
      (∀ n s, E.getattrO self n s = .ok (val n) s) →
      getstateItems E self fs s = .ok (fs.map (fun f => val (nm f))) s)

theorem getstateItems_pure (E : DcEnv σ O) (self : O) (nm val : O → O)
    (hn : ∀ f s, E.getattr f "name".toList s = .ok (nm f) s) (hv : ∀ n s, E.getattrO self n s = .ok (val n) s)
    (s : σ) : ∀ fs : List O, getstateItems E self fs s = .ok (fs.map (fun f => val (nm f))) s
  | [] => rfl
  | f :: fs => by
    simp only [getstateItems, bind_apply, hn, hv, getstateItems_pure E self nm val hn hv s fs, pure_apply,
      List.map_cons]

theorem getstateExact_proven : @GetstateExact σ O := by
  intro E mk self s
  refine ⟨?_, rfl, fun f fs => ?_, fun nm val fs hn hv => getstateItems_pure E self nm val hn hv s fs⟩
  · simp only [dataclassGetstate, bind_apply]
    cases dcFields E mk self s <;> rfl
  · simp only [getstateItems, bind_apply]
    cases E.getattr f "name".toList s with
    | error e s1 => rfl
    | ok n s1 =>
      simp only
      cases E.getattrO self n s1 with
      | error e s2 => rfl
      | ok v s2 => simp only [pure_apply]; cases getstateItems E self fs s2 <;> rfl

/-- `_dataclass_setstate(self, state)`, every outcome: `fields(self)`, then `iter(state)`, then the loop of `zip`: when
the fields run out it stops without taking another item of the state; otherwise the next item (exhaustion stops the
loop), then `field.name`, then `object.__setattr__(self, name, value)`; the first exception goes out with its state. -/
def SetstateExact : Prop :=
  ∀ (E : DcEnv σ O) (mk self state it : O) (s : σ),
    dataclassSetstate E mk self state s =
      (match dcFields E mk self s with
      | .error e s1 => .error e s1
      | .ok fs s1 =>
        match E.iter state s1 with
        | .error e s2 => .error e s2
        | .ok it' s2 => setstateLoop E self it' fs s2) ∧
    setstateLoop E self it [] s = .ok () s ∧
    (∀ f fs, setstateLoop E self it (f :: fs) s =
      match E.next it s with
      | .error e s1 => .error e s1
      | .ok none s1 => .ok () s1
      | .ok (some v) s1 =>
        match E.getattr f "name".toList s1 with
        | .error e s2 => .error e s2
        | .ok n s2 =>
          match E.objSetattr self n v s2 with
          | .error e s3 => .error e s3
          | .ok () s3 => setstateLoop E self it fs s3)

theorem setstateExact_proven : @SetstateExact σ O := by
  intro E mk self state it s
  refine ⟨?_, rfl, fun f fs => ?_⟩
  · simp only [dataclassSetstate, bind_apply]
    cases dcFields E mk self s with
    | error e s1 => rfl
    | ok fs s1 => simp only; cases E.iter state s1 <;> rfl
  · simp only [setstateLoop, bind_apply]
    cases E.next it s with
    | error e s1 => rfl
    | ok o s1 =>
      cases o with
      | none => rfl
      | some v =>
        simp only [bind_apply]
        cases E.getattr f "name".toList s1 with
        | error e s2 => rfl
        | ok n s2 => simp only [bind_apply]; cases E.objSetattr self n v s2 <;> rfl

/-! ### `_get_slots` -/

/-- `getattr(cls, name, -1) != 0` as a result from state `s`. -/
def offsetOut (E : DcEnv σ O) (cls : O) (name : List Char) (s : σ) : EStateM.Result PyExc σ Bool :=
  match E.getattr cls name s with
  | .error e s1 => if E.catches e "AttributeError" then .ok true s1 else .error e s1
  | .ok o s1 =>
    match E.asInt o with
    | some n => .ok (n != 0) s1
    | none => E.neZero o s1

/-- `_get_slots(cls)`, run to its end, every outcome: `cls.__dict__`, its `get`, and the call `get('__slots__')`, in that
order. `None` (no `__slots__` in the class): `'__weakref__'` when `getattr(cls, '__weakrefoffset__', -1) != 0`, then
`'__dict__'` when the same holds of `__dictoffset__` (a missing attribute counting as `-1`). A `str` (by `isinstance`)
is the one slot. Anything else without `__next__` (an `AttributeError` from that lookup meaning none) is iterated
and its items yielded, the keys of a `dict` included; an iterator is the `TypeError` `Slots of '<__name__>' cannot be
determined`. The first exception goes out with its state. -/
def GetSlotsExact : Prop :=
  ∀ (E : DcEnv σ O) (cls : O) (s : σ),
    getSlots E cls s =
      match E.getattr cls "__dict__".toList s with
      | .error e s1 => .error e s1
      | .ok d s1 =>
        match E.getattr d "get".toList s1 with
        | .error e s2 => .error e s2
        | .ok g s2 =>
          match E.call g [E.ofStr "__slots__".toList] s2 with
          | .error e s3 => .error e s3
          | .ok sl s3 =>
            if E.isNone sl then
              match offsetOut E cls "__weakrefoffset__".toList s3 with
              | .error e s4 => .error e s4
              | .ok bw s4 =>
                match offsetOut E cls "__dictoffset__".toList s4 with
                | .error e s5 => .error e s5
                | .ok bd s5 => .ok ((if bw then [E.ofStr "__weakref__".toList] else []) ++
                    (if bd then [E.ofStr "__dict__".toList] else [])) s5
            else
              match E.isStrInst sl s3 with
              | .error e s4 => .error e s4
              | .ok true s4 => .ok [sl] s4
              | .ok false s4 =>
                match E.getattr sl "__next__".toList s4 with
                | .error e s5 =>
                  if E.catches e "AttributeError" then E.iterAll sl s5 else .error e s5
                | .ok _ s5 =>
                  match E.getattr cls "__name__".toList s5 with
                  | .error e s6 => .error e s6
                  | .ok n s6 =>
                    match fmtS E n s6 with
                    | .error e s7 => .error e s7
                    | .ok t s7 => .error (.typeError (String.ofList ("Slots of '".toList ++ t ++
                        "' cannot be determined".toList))) s7

theorem offset_apply (E : DcEnv σ O) (cls : O) (name : List Char) {α : Type} (k : Bool → PyS σ α) (s : σ) :
    (do let w ← dcGetattrDflt E cls name; let b ← offsetNonZero E w; k b) s =
      match offsetOut E cls name s with
      | .error e s1 => .error e s1
      | .ok b s1 => k b s1 := by
  simp only [dcGetattrDflt, offsetOut, bind_apply, tryCatch_apply, Functor.map, EStateM.map]
  cases E.getattr cls name s with
  | error e s1 =>
    simp only
    cases E.catches e "AttributeError" <;> rfl
  | ok o s1 =>
    simp only [offsetNonZero]
    cases E.asInt o with
    | some n => rfl
    | none => simp only; cases E.neZero o s1 <;> rfl

theorem getSlotsExact_proven : @GetSlotsExact σ O := by
  intro E cls s
  simp only [getSlots, bind_apply]
  cases E.getattr cls "__dict__".toList s with
  | error e s1 => rfl
  | ok d s1 =>
    simp only
    cases E.getattr d "get".toList s1 with
    | error e s2 => rfl
    | ok g s2 =>
      simp only
      cases E.call g [E.ofStr "__slots__".toList] s2 with
      | error e s3 => rfl
      | ok sl s3 =>
        simp only
        cases hn : E.isNone sl with
        | true =>
          simp only [↓reduceIte]
          rw [offset_apply]
          cases offsetOut E cls "__weakrefoffset__".toList s3 with
          | error e s4 => rfl
          | ok bw s4 =>
            simp only
            rw [offset_apply]
            cases offsetOut E cls "__dictoffset__".toList s4 <;> rfl
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, bind_apply]
          cases E.isStrInst sl s3 with
          | error e s4 => rfl
          | ok b s4 =>
            cases b with
            | true => rfl
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, hasattrS, bind_apply]
              cases E.getattr sl "__next__".toList s4 with
              | error e s5 =>
                simp only
                cases E.catches e "AttributeError" with
                | true => simp only [↓reduceIte, Bool.not_false]
                | false => rfl
              | ok o s5 =>
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind_apply]
                cases E.getattr cls "__name__".toList s5 with
                | error e s6 => rfl
                | ok n s6 => simp only [bind_apply]; cases fmtS E n s6 <;> rfl


/-! ### For every state and object type -/

/-- `FieldBaseInitExact` for every state and object type. -/
def FieldBaseInitExactAll : Prop := ∀ (σ O : Type), @FieldBaseInitExact σ O
theorem fieldBaseInitExactAll_proven : FieldBaseInitExactAll := fun σ O => @fieldBaseInitExact_proven σ O

/-- `InitVarInitExact` for every state and object type. -/
def InitVarInitExactAll : Prop := ∀ (σ O : Type), @InitVarInitExact σ O
theorem initVarInitExactAll_proven : InitVarInitExactAll := fun σ O => @initVarInitExact_proven σ O

/-- `InitVarReprExact` for every state and object type. -/
def InitVarReprExactAll : Prop := ∀ (σ O : Type), @InitVarReprExact σ O
theorem initVarReprExactAll_proven : InitVarReprExactAll := fun σ O => @initVarReprExact_proven σ O

/-- `FieldInitExact` for every state and object type. -/
def FieldInitExactAll : Prop := ∀ (σ O : Type), @FieldInitExact σ O
theorem fieldInitExactAll_proven : FieldInitExactAll := fun σ O => @fieldInitExact_proven σ O

/-- `FieldReprExact` for every state and object type. -/
def FieldReprExactAll : Prop := ∀ (σ O : Type), @FieldReprExact σ O
theorem fieldReprExactAll_proven : FieldReprExactAll := fun σ O => @fieldReprExact_proven σ O

/-- `FieldSetNameExact` for every state and object type. -/
def FieldSetNameExactAll : Prop := ∀ (σ O : Type), @FieldSetNameExact σ O
theorem fieldSetNameExactAll_proven : FieldSetNameExactAll := fun σ O => @fieldSetNameExact_proven σ O

/-- `ParamsInitExact` for every state and object type. -/
def ParamsInitExactAll : Prop := ∀ (σ O : Type), @ParamsInitExact σ O
theorem paramsInitExactAll_proven : ParamsInitExactAll := fun σ O => @paramsInitExact_proven σ O

/-- `ParamsReprExact` for every state and object type. -/
def ParamsReprExactAll : Prop := ∀ (σ O : Type), @ParamsReprExact σ O
theorem paramsReprExactAll_proven : ParamsReprExactAll := fun σ O => @paramsReprExact_proven σ O

/-- `TupleStrExact` for every state and object type. -/
def TupleStrExactAll : Prop := ∀ (σ O : Type), @TupleStrExact σ O
theorem tupleStrExactAll_proven : TupleStrExactAll := fun σ O => @tupleStrExact_proven σ O

/-- `FieldAssignExact` for every state and object type. -/
def FieldAssignExactAll : Prop := ∀ (σ O : Type), @FieldAssignExact σ O
theorem fieldAssignExactAll_proven : FieldAssignExactAll := fun σ O => @fieldAssignExact_proven σ O

/-- `InitParamExact` for every state and object type. -/
def InitParamExactAll : Prop := ∀ (σ O : Type), @InitParamExact σ O
theorem initParamExactAll_proven : InitParamExactAll := fun σ O => @initParamExact_proven σ O

/-- `AnnotationTestsExact` for every state and object type. -/
def AnnotationTestsExactAll : Prop := ∀ (σ O : Type), @AnnotationTestsExact σ O
theorem annotationTestsExactAll_proven : AnnotationTestsExactAll := fun σ O => @annotationTestsExact_proven σ O

/-- `HashSetNoneExact` for every state and object type. -/
def HashSetNoneExactAll : Prop := ∀ (σ O : Type), @HashSetNoneExact σ O
theorem hashSetNoneExactAll_proven : HashSetNoneExactAll := fun σ O => @hashSetNoneExact_proven σ O

/-- `HashExceptionExact` for every state and object type. -/
def HashExceptionExactAll : Prop := ∀ (σ O : Type), @HashExceptionExact σ O
theorem hashExceptionExactAll_proven : HashExceptionExactAll := fun σ O => @hashExceptionExact_proven σ O

/-- `FieldsExact` and `ValuesSrcExact` for every state and object type, with the dict iterator's step (`DictStep`). -/
def FieldsExactAll : Prop := (∀ (σ O : Type), @FieldsExact σ O ∧ @ValuesSrcExact σ O) ∧ DictStep
theorem fieldsExactAll_proven : FieldsExactAll :=
  ⟨fun σ O => ⟨@fieldsExact_proven σ O, @valuesSrcExact_proven σ O⟩, dictStep_proven⟩

/-- `IsDataclassExact` for every state and object type. -/
def IsDataclassExactAll : Prop := ∀ (σ O : Type), @IsDataclassExact σ O
theorem isDataclassExactAll_proven : IsDataclassExactAll := fun σ O => @isDataclassExact_proven σ O

/-- `GetstateExact` for every state and object type. -/
def GetstateExactAll : Prop := ∀ (σ O : Type), @GetstateExact σ O
theorem getstateExactAll_proven : GetstateExactAll := fun σ O => @getstateExact_proven σ O

/-- `SetstateExact` for every state and object type. -/
def SetstateExactAll : Prop := ∀ (σ O : Type), @SetstateExact σ O
theorem setstateExactAll_proven : SetstateExactAll := fun σ O => @setstateExact_proven σ O

/-- `GetSlotsExact` for every state and object type. -/
def GetSlotsExactAll : Prop := ∀ (σ O : Type), @GetSlotsExact σ O
theorem getSlotsExactAll_proven : GetSlotsExactAll := fun σ O => @getSlotsExact_proven σ O

/-- `AddFnExact` for every object type. -/
def AddFnExactAll : Prop := ∀ (O : Type), @AddFnExact O
theorem addFnExactAll_proven : AddFnExactAll := fun O => @addFnExact_proven O

/-- `FuncBuilderInitExact` for every object type. -/
def FuncBuilderInitExactAll : Prop := ∀ (O : Type), @FuncBuilderInitExact O
theorem funcBuilderInitExactAll_proven : FuncBuilderInitExactAll := fun O => @funcBuilderInitExact_proven O

end PyLean.CoreLibs.EnumDC
