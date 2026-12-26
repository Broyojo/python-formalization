import PyLean.CoreLibs.EnumDC.DcEffSpec

/-! `asdict`, `astuple`, `replace` and their inner functions, stated as in `DcEffSpec.lean`. -/

namespace PyLean.CoreLibs.EnumDC.Eff

open PyLean PyLean.CoreLibs.Functools.Eff

variable {σ α β : Type}

/-- The next steps are `for x in o`: `iter(o)`, then `PullThen`. -/
def LoopThen (W : DWorld σ) (o : Ref) (step : β → Ref → EM σ β) (r : Py α × σ) (k : β → σ → Prop) (fuel : Nat) (b : β) (s : σ) :
    Prop :=
  Then (W.iter o s) r fun it s => PullThen W it step r k fuel b s

/-- `o.items()` or `o.values()`: the read of the method and the call. -/
def CallThen (W : DWorld σ) (o : Ref) (a : String) (r : Py α × σ) (k : Ref → σ → Prop) (s : σ) : Prop :=
  Then (W.getattr o a s) r fun m s => Then (W.call m [] [] s) r k

/-- `fields(o)`: a missing `__dataclass_fields__` is the `TypeError`; the values of it whose `_field_type` is `_FIELD`, in order,
read in a generator (a `StopIteration` of a step is a `RuntimeError`). -/
def FieldsIs (f : {σ : Type} → DWorld σ → Nat → Ref → EM σ (List Ref)) : Prop :=
  ∀ (σ : Type) (W : DWorld σ) (fuel : Nat) (o : Ref) (s : σ),
    let r := f W fuel o s
    AttrThen W (W.getattr o "__dataclass_fields__") s r fun d s =>
      (d = none → r = (.error (.typeError "must be called with a dataclass type or instance"), s)) ∧
      (∀ d', d = some d' → CallThen W d' "values" r (fun vs s => Then (W.iter vs s) r fun it s =>
        r = inGen (pullE W it (fun acc f => do
          if (← W.getattr f "_field_type") = W.glob "_FIELD" then pure (acc ++ [f]) else pure acc) fuel []) s) s)

section
variable (W : DWorld σ) (rec : Ref → EM σ Ref) (fuel : Nat) (t obj factory : Ref) (r : Py Ref × σ)

/-- `cls(rec(v) for v in obj)`: `iter(obj)` first, then `cls` is called with a generator each `next` of which takes the next item
and gives `rec` of it. `cls` decides how much of it runs. -/
def ValuesGen (s : σ) : Prop :=
  Then (W.iter obj s) r fun it s => r = W.callGen t (inGen (do
    match ← W.next it with
    | none => pure none
    | some v => do pure (some (← rec v)))) s

/-- `cls(*[rec(v) for v in obj])`: all items first, then the call with them as positional arguments. -/
def ValuesStar (s : σ) : Prop :=
  LoopThen W obj (fun acc v => do pure (acc ++ [← rec v])) r (fun l s => r = W.call t l [] s) fuel [] s

/-- `cls((rec(k), rec(v)) for k, v in obj.items())`: each `next` unpacks an item, converts the key, then the value, and makes
a new pair. -/
def ItemsGen (s : σ) : Prop :=
  CallThen W obj "items" r (fun l s => Then (W.iter l s) r fun it s => r = W.callGen t (inGen (do
    match ← W.next it with
    | none => pure none
    | some item => do
      let pair : EM σ Ref := do
        let kv ← W.unpack2 item
        let k ← rec kv.1
        let v ← rec kv.2
        W.make (.tuple [k, v])
      pure (some (← pair)))) s) s

/-- A dict class with a `default_factory`: `result = cls(obj.default_factory)`, then for each item the value is converted, then the
key, and `result[key] = value`; the result is that object. -/
def Defaultdict (s : σ) : Prop :=
  Then (W.getattr obj "default_factory" s) r fun d s => Then (W.call t [d] [] s) r fun result s =>
    CallThen W obj "items" r (fun l s => LoopThen W l (fun _ item => do
      let kv ← W.unpack2 item
      let v ← rec kv.2
      let k ← rec kv.1
      W.setitem result k v) r (fun _ s => r = (.ok result, s)) fuel () s) s

/-- The branch of a dict class: `default_factory` is looked for on the class. -/
def DictClass (s : σ) : Prop :=
  AttrThen W (W.getattr t "default_factory") s r fun d s =>
    (d.isSome = true → Defaultdict W rec fuel t obj r s) ∧ (¬d.isSome = true → ItemsGen W rec t obj r s)

/-- One call of `_asdict_inner(obj, dict_factory)`, from the state `s`, with the outcome `r`; `t` is `type(obj)` and `rec` the inner
calls. The tests in order: an atomic type gives `obj` itself; a class with `__dataclass_fields__` (looked for before any
container test, so a dataclass that is also a container is an instance) gives a new dict, filled field by field with
`f.name` and `fieldValueE`, the converted `getattr(obj, f.name)` (`f.name` is read twice), when the factory is `dict` itself, and otherwise what the factory gives for
the list of the pairs; exactly `list`, `dict` and `tuple` are rebuilt, a dict key before its value and stored before the next
item; a tuple subclass with `_fields` is called with the items, another one with a generator; a dict or `frozendict` class
is `DictClass`; a list subclass is called with a generator; anything else is `copy.deepcopy(obj)`. -/
def AsdictStep (s : σ) : Prop :=
  let t := W.typeOf obj s
  (t ∈ atomicTypes.map W.glob → r = (.ok obj, s)) ∧
  (¬t ∈ atomicTypes.map W.glob → AttrThen W (W.getattr t "__dataclass_fields__") s r fun d s =>
    (d.isSome = true → Then (fieldsE W fuel obj s) r fun fl s =>
      (factory = W.glob "dict" → Then (W.make (.dict []) s) r fun new s =>
        FoldThen (fun _ f => do
          let k ← W.getattr f "name"
          let v ← fieldValueE W rec obj f
          W.setitem new k v) r (fun (_ : Unit) s => r = (.ok new, s)) fl () s) ∧
      (¬factory = W.glob "dict" →
        FoldThen (fun acc f => do
          let k ← W.getattr f "name"
          let v ← fieldValueE W rec obj f
          pure (acc ++ [← W.make (.tuple [k, v])])) r (fun l s =>
            Then (W.make (.list l) s) r fun l s => r = W.call factory [l] [] s) fl [] s)) ∧
    (¬d.isSome = true →
      (t = W.glob "list" →
        LoopThen W obj (fun acc v => do pure (acc ++ [← rec v])) r (fun l s => r = W.make (.list l) s) fuel [] s) ∧
      (¬t = W.glob "list" →
        (t = W.glob "dict" → CallThen W obj "items" r (fun l s => Then (W.iter l s) r fun it s =>
          Then (W.make (.dict []) s) r fun new s => PullThen W it (fun _ item => do
            let kv ← W.unpack2 item
            let k ← rec kv.1
            let v ← rec kv.2
            W.setitem new k v) r (fun (_ : Unit) s => r = (.ok new, s)) fuel () s) s) ∧
        (¬t = W.glob "dict" →
          (t = W.glob "tuple" →
            LoopThen W obj (fun acc v => do pure (acc ++ [← rec v])) r (fun l s => r = W.make (.tuple l) s) fuel [] s) ∧
          (¬t = W.glob "tuple" →
            (W.subtype t "tuple" s = true → AttrThen W (W.getattr obj "_fields") s r fun d s =>
              (d.isSome = true → ValuesStar W rec fuel t obj r s) ∧ (¬d.isSome = true → ValuesGen W rec t obj r s)) ∧
            (¬W.subtype t "tuple" s = true →
              ((W.subtype t "dict" s || W.subtype t "frozendict" s) = true → DictClass W rec fuel t obj r s) ∧
              (¬(W.subtype t "dict" s || W.subtype t "frozendict" s) = true →
                (W.subtype t "list" s = true → ValuesGen W rec t obj r s) ∧
                (¬W.subtype t "list" s = true → r = W.call (W.glob "copy.deepcopy") [obj] [] s))))))))

/-- One call of `_astuple_inner(obj, tuple_factory)`: as `AsdictStep`, but the values alone, always in a new list that the factory
gets; and `isinstance(obj, ...)`, which follows `obj.__class__`, in place of the tests of the type: `tuple` and then `_fields`;
`list`, then `tuple`; `dict`, then `frozendict`. Exact lists, tuples and dicts have no branch of their own. `type(obj)` is taken
again for the call. -/
def AstupleStep (s : σ) : Prop :=
  let t := W.typeOf obj s
  let dicts (s : σ) : Prop :=
    let rest (b : Bool) (s : σ) : Prop :=
      (b = true → DictClass W rec fuel (W.typeOf obj s) obj r s) ∧
      (¬b = true → r = W.call (W.glob "copy.deepcopy") [obj] [] s)
    Then (W.isinst obj "dict" s) r fun b s =>
      (b = true → rest true s) ∧ (¬b = true → Then (W.isinst obj "frozendict" s) r rest)
  let seqs (s : σ) : Prop :=
    Then (W.isinst obj "list" s) r fun b s =>
      (b = true → ValuesGen W rec (W.typeOf obj s) obj r s) ∧
      (¬b = true → Then (W.isinst obj "tuple" s) r fun b s =>
        (b = true → ValuesGen W rec (W.typeOf obj s) obj r s) ∧ (¬b = true → dicts s))
  (t ∈ atomicTypes.map W.glob → r = (.ok obj, s)) ∧
  (¬t ∈ atomicTypes.map W.glob → AttrThen W (W.getattr t "__dataclass_fields__") s r fun d s =>
    (d.isSome = true → Then (fieldsE W fuel obj s) r fun fl s =>
      FoldThen (fun acc f => do pure (acc ++ [← fieldValueE W rec obj f])) r (fun l s =>
        Then (W.make (.list l) s) r fun l s => r = W.call factory [l] [] s) fl [] s) ∧
    (¬d.isSome = true → Then (W.isinst obj "tuple" s) r fun b s =>
      (b = true → AttrThen W (W.getattr obj "_fields") s r fun d s =>
        (d.isSome = true → ValuesStar W rec fuel (W.typeOf obj s) obj r s) ∧ (¬d.isSome = true → seqs s)) ∧
      (¬b = true → seqs s)))

end

/-- `_asdict_inner` and `_astuple_inner`: a call at nesting depth `n + 1` is the step above, its inner calls being the same
function at depth `n` with the same factory. -/
def InnerAre (f g : {σ : Type} → DWorld σ → Nat → Ref → Nat → Ref → EM σ Ref) : Prop :=
  ∀ (σ : Type) (W : DWorld σ) (fuel : Nat) (factory : Ref) (n : Nat) (obj : Ref) (s : σ),
    f W fuel factory 0 obj s = (.error .modelFuel, s) ∧ g W fuel factory 0 obj s = (.error .modelFuel, s) ∧
    AsdictStep W (f W fuel factory n) fuel obj factory (f W fuel factory (n + 1) obj s) s ∧
    AstupleStep W (g W fuel factory n) fuel obj factory (g W fuel factory (n + 1) obj s) s

/-- `asdict(obj, *, dict_factory=dict)` and `astuple(obj, *, tuple_factory=tuple)`: `type(obj)` without `__dataclass_fields__` (a
dataclass itself too, whose type is its metaclass) is the `TypeError`; otherwise the result is that of the inner function for
the same object and the factory, or `dict` and `tuple` themselves without one. -/
def OuterAre (f g : {σ : Type} → DWorld σ → Nat → Nat → Ref → Option Ref → EM σ Ref) : Prop :=
  ∀ (σ : Type) (W : DWorld σ) (fuel depth : Nat) (obj : Ref) (factory : Option Ref) (s : σ),
    let guard (r : Py Ref × σ) (name : String) (k : EM σ Ref) : Prop :=
      AttrThen W (W.getattr (W.typeOf obj s) "__dataclass_fields__") s r fun d s =>
        (d.isSome = true → r = k s) ∧
        (¬d.isSome = true → r = (.error (.typeError (name ++ "() should be called on dataclass instances")), s))
    guard (f W fuel depth obj factory s) "asdict" (asdictInnerE W fuel (factory.getD (W.glob "dict")) depth obj) ∧
    guard (g W fuel depth obj factory s) "astuple" (astupleInnerE W fuel (factory.getD (W.glob "tuple")) depth obj)

/-- `rec(getattr(obj, f.name))`: the name read, the attribute of that name read, then the inner call. -/
def FieldValueIs (g : {σ : Type} → DWorld σ → (Ref → EM σ Ref) → Ref → Ref → EM σ Ref) : Prop :=
  ∀ (σ : Type) (W : DWorld σ) (rec : Ref → EM σ Ref) (obj f : Ref) (s : σ),
    let r := g W rec obj f s
    Then (W.getattr f "name" s) r fun n s => Then (W.getattrO obj n s) r fun v s => r = rec v s

def InnerBody : Prop := FieldValueIs (fun {_} W rec o f => fieldValueE W rec o f) ∧ FieldsIs (fun {_} W n o => fieldsE W n o) ∧
  InnerAre (fun {_} W n f d o => asdictInnerE W n f d o) (fun {_} W n f d o => astupleInnerE W n f d o)
def OuterBody : Prop := OuterAre (fun {_} W n d o f => asdictE W n d o f) (fun {_} W n d o f => astupleE W n d o f)

/-! ### `replace` -/

/-- One pass of the loop of `_replace`: a `ClassVar` is skipped; a field without `init` is an error when its name is in
`changes`, and skipped otherwise; a field whose name is in `changes` keeps that value; an `InitVar` without a default is an
error; and otherwise `changes[f.name] = getattr(self, f.name)`, the value read before the name is read again. -/
def ReplaceFieldIs (f : {σ : Type} → DWorld σ → Ref → Ref → Ref → EM σ Unit) : Prop :=
  ∀ (σ : Type) (W : DWorld σ) (self changes fd : Ref) (s : σ),
    let r := f W self changes fd s
    let given (k : Bool → σ → Prop) (s : σ) : Prop :=
      Then (W.getattr fd "name" s) r fun n s => Then (W.contains changes n s) r k
    let store (s : σ) : Prop :=
      Then (W.getattr fd "name" s) r fun n s => Then (W.getattrO self n s) r fun v s =>
        Then (W.getattr fd "name" s) r fun n s => r = W.setitem changes n v s
    Then (W.getattr fd "_field_type" s) r fun t s =>
      (t = W.glob "_FIELD_CLASSVAR" → r = (.ok (), s)) ∧
      (¬t = W.glob "_FIELD_CLASSVAR" → Then (W.getattr fd "init" s) r fun i s => Then (W.truth i s) r fun b s =>
        (b = true → given (fun c s =>
          (c = true → r = (.ok (), s)) ∧
          (¬c = true → Then (W.getattr fd "_field_type" s) r fun t s =>
            (t = W.glob "_FIELD_INITVAR" → Then (W.getattr fd "default" s) r fun d s =>
              (d = W.glob "MISSING" → Then (W.getattr fd "name" s) r fun x s => Then (W.repr x s) r fun n s =>
                r = (.error (.typeError ("InitVar " ++ n ++ " must be specified with replace()")), s)) ∧
              (¬d = W.glob "MISSING" → store s)) ∧
            (¬t = W.glob "_FIELD_INITVAR" → store s))) s) ∧
        (¬b = true → given (fun c s =>
          (c = true → Then (W.getattr fd "name" s) r fun x s => Then (W.format x s) r fun n s =>
            r = (.error (.typeError
              ("field " ++ n ++ " is declared with init=False, it cannot be specified with replace()")), s)) ∧
          (¬c = true → r = (.ok (), s))) s))

/-- `_replace(self, /, **changes)`: the pass above for each value of `self.__dataclass_fields__`, in its order; then
`self.__class__` is read and called with `changes`, the names given by the caller first and those added after them, and
what it returns or raises is the outcome (so an unknown name is the class's own `TypeError`). -/
def ReplaceInnerIs (f : {σ : Type} → DWorld σ → Nat → Ref → Ref → EM σ Ref) : Prop :=
  ∀ (σ : Type) (W : DWorld σ) (fuel : Nat) (self changes : Ref) (s : σ),
    let r := f W fuel self changes s
    Then (W.getattr self "__dataclass_fields__" s) r fun fl s => CallThen W fl "values" r (fun vs s =>
      LoopThen W vs (fun _ fd => replaceFieldE W self changes fd) r (fun (_ : Unit) s =>
        Then (W.getattr self "__class__" s) r fun c s => r = W.callMap c changes s) fuel () s) s

/-- `replace(obj, /, **changes)`: the same check as `asdict`, with its own text; then `_replace(obj, **changes)`, which gets a new
dict with the same items, and whose outcome is the outcome. -/
def ReplaceIs (f : {σ : Type} → DWorld σ → Nat → Ref → Ref → EM σ Ref) : Prop :=
  ∀ (σ : Type) (W : DWorld σ) (fuel : Nat) (obj changes : Ref) (s : σ),
    let r := f W fuel obj changes s
    AttrThen W (W.getattr (W.typeOf obj s) "__dataclass_fields__") s r fun d s =>
      (d.isSome = true → Then (W.make (.copy changes) s) r fun new s => r = replaceInnerE W fuel obj new s) ∧
      (¬d.isSome = true → r = (.error (.typeError "replace() should be called on dataclass instances"), s))

def ReplaceBody : Prop := ReplaceFieldIs (fun {_} W a c f => replaceFieldE W a c f) ∧
  ReplaceInnerIs (fun {_} W n a c => replaceInnerE W n a c) ∧ ReplaceIs (fun {_} W n a c => replaceE W n a c)

/-! ### Proofs -/

theorem type_run (W : DWorld σ) (o : Ref) (f : Ref → EM σ β) (s : σ) : (W.type o >>= f) s = f (W.typeOf o s) s := rfl
theorem sub_run (W : DWorld σ) (t : Ref) (c : String) (f : Bool → EM σ β) (s : σ) :
    (W.sub t c >>= f) s = f (W.subtype t c s) s := rfl

theorem replaceField_proven : ReplaceFieldIs (fun {_} W a c f => replaceFieldE W a c f) := by
  intro σ W self changes fd s
  dsimp only
  generalize hR : replaceFieldE W self changes fd s = R
  replace hR := hR.symm
  simp only [replaceFieldE, truthA, reprA, fmtA] at hR
  norm; op; both
  · exact hR
  · op; op; both
    · op; op; both
      · exact hR
      · op; both
        · op; both
          · simp only [decide_true, if_true] at hR; norm; run
          · simp only [decide_false, Bool.false_eq_true, if_false] at hR; norm; run
        · run
    · run

theorem replaceInner_proven : ReplaceInnerIs (fun {_} W n a c => replaceInnerE W n a c) := by
  intro σ W fuel self changes s
  dsimp only
  generalize hR : replaceInnerE W fuel self changes s = R
  replace hR := hR.symm
  simp only [replaceInnerE, callA] at hR
  norm
  unfold CallThen LoopThen
  op; op; op; op
  refine pull_then ?_ _ _ _ hR
  clear hR; intro _ s hR
  run

theorem replace_proven : ReplaceIs (fun {_} W n a c => replaceE W n a c) := by
  intro σ W fuel self changes s
  dsimp only
  generalize hR : replaceE W fuel self changes s = R
  replace hR := hR.symm
  simp only [replaceE, guardE, type_run] at hR
  refine attr_hasE hR ?_
  clear hR; intro v s hR
  norm; run

theorem replaceBody_proven : ReplaceBody := ⟨replaceField_proven, replaceInner_proven, replace_proven⟩

theorem outerBody_proven : OuterBody := by
  intro σ W fuel depth obj factory s
  constructor
  all_goals
    dsimp only
    simp only [asdictE, astupleE, guardE, type_run]
    refine attr_hasE rfl ?_
    intro v s hR
    rw [hR]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · simp only [h, if_true]
    · simp only [h, if_false, Bool.false_eq_true, raise_run]

theorem fields_proven : FieldsIs (fun {_} W n o => fieldsE W n o) := by
  intro σ W fuel o s
  dsimp only
  generalize hR : fieldsE W fuel o s = R
  replace hR := hR.symm
  simp only [fieldsE, callA] at hR
  refine ⟨fun v s1 h => ⟨fun h => (nomatch h), fun d h' => ?_⟩, fun e s1 h => ⟨fun he => ⟨fun _ => ?_, fun _ h => nomatch h⟩,
    fun he => ?_⟩⟩
  · cases h'
    simp only [bind_run (m := tryE _ _ _), tryE_run, h] at hR
    norm
    unfold CallThen
    op; op; op
    exact hR
  · simp only [bind_run (m := tryE _ _ _), tryE_run, h, he, if_true, raise_run] at hR; exact hR
  · simp only [bind_run (m := tryE _ _ _), tryE_run, h, he, Bool.false_eq_true, if_false] at hR; exact hR

theorem valuesGen_proven {W : DWorld σ} {rec : Ref → EM σ Ref} {t obj : Ref} {R : Py Ref × σ} {s : σ}
    (hR : R = valuesGenE W rec t obj s) : ValuesGen W rec t obj R s := by
  simp only [valuesGenE] at hR
  unfold ValuesGen
  op; exact hR

theorem valuesStar_proven {W : DWorld σ} {rec : Ref → EM σ Ref} {fuel : Nat} {t obj : Ref} {R : Py Ref × σ} {s : σ}
    (hR : R = valuesStarE W rec fuel t obj s) : ValuesStar W rec fuel t obj R s := by
  simp only [valuesStarE, listE] at hR
  unfold ValuesStar LoopThen
  norm; op
  exact pull_then (fun _ _ hR => hR) _ _ _ hR

theorem itemsGen_proven {W : DWorld σ} {rec : Ref → EM σ Ref} {t obj : Ref} {R : Py Ref × σ} {s : σ}
    (hR : R = itemsGenE W rec t obj s) : ItemsGen W rec t obj R s := by
  simp only [itemsGenE, callA] at hR
  unfold ItemsGen CallThen
  norm; op; op; op
  exact hR

theorem defaultdict_proven {W : DWorld σ} {rec : Ref → EM σ Ref} {fuel : Nat} {t obj : Ref} {R : Py Ref × σ} {s : σ}
    (hR : R = defaultdictE W rec fuel t obj s) : Defaultdict W rec fuel t obj R s := by
  simp only [defaultdictE, callA] at hR
  unfold Defaultdict CallThen LoopThen
  norm; op; op; op; op; op
  exact pull_then (fun _ _ hR => hR) _ _ _ hR

theorem dictClass_proven {W : DWorld σ} {rec : Ref → EM σ Ref} {fuel : Nat} {t obj : Ref} {R : Py Ref × σ} {s : σ}
    (hR : R = (hasE W t "default_factory" >>= fun b => if b = true then defaultdictE W rec fuel t obj else itemsGenE W rec t obj) s) :
    DictClass W rec fuel t obj R s := by
  refine attr_hasE hR ?_
  clear hR; intro v s hR
  norm
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> simp only [h, if_true, Bool.false_eq_true, if_false] at hR
  · exact defaultdict_proven hR
  · exact itemsGen_proven hR

set_option hygiene false in
/-- A `hasattr`, and the two answers of it. -/
macro "has" : tactic => `(tactic| ((refine attr_hasE hR ?_; clear hR; intro v s hR; norm); (refine ⟨fun hc => ?_, fun hc => ?_⟩ <;> simp only [hc, if_true, Bool.false_eq_true, if_false] at hR)))

theorem asdictStep_proven {W : DWorld σ} {rec : Ref → EM σ Ref} {fuel : Nat} {obj factory : Ref} {R : Py Ref × σ} {s0 : σ}
    (hR : R = asdictStep W rec fuel obj factory s0) : AsdictStep W rec fuel obj factory R s0 := by
  simp only [asdictStep, type_run, isAtomic, decide_eq_true_eq] at hR
  unfold AsdictStep
  norm; both
  · exact hR
  · has
    · simp only [asdictInstE] at hR
      norm
      by_cases hf : factory = W.glob "dict"
      · simp only [hf, if_true] at hR
        op
        refine ⟨fun _ => ?_, fun h => absurd hf h⟩
        op
        refine fold_then ?_ _ _ _ hR
        intro _ s hR; exact hR
      · simp only [hf, if_false] at hR
        op
        refine ⟨fun h => absurd h hf, fun _ => ?_⟩
        refine fold_then ?_ _ _ _ hR
        clear hR; intro l s hR
        op; exact hR
    · both
      · simp only [listE] at hR
        unfold LoopThen
        norm; op
        exact pull_then (fun _ _ hR => hR) _ _ _ hR
      · both
        · simp only [asdictDictE, callA] at hR
          unfold CallThen
          norm; op; op; op; op
          exact pull_then (fun _ _ hR => hR) _ _ _ hR
        · both
          · simp only [listE] at hR
            unfold LoopThen
            norm; op
            exact pull_then (fun _ _ hR => hR) _ _ _ hR
          · simp only [sub_run] at hR
            norm; both
            · has
              · exact valuesStar_proven hR
              · exact valuesGen_proven hR
            · simp only [bind_assoc', sub_run] at hR
              norm
              have hR : R = (if (W.subtype (W.typeOf obj s0) "dict" s || W.subtype (W.typeOf obj s0) "frozendict" s) = true then
                  hasE W (W.typeOf obj s0) "default_factory" >>= fun b => if b = true then
                    defaultdictE W rec fuel (W.typeOf obj s0) obj else itemsGenE W rec (W.typeOf obj s0) obj
                  else if W.subtype (W.typeOf obj s0) "list" s = true then valuesGenE W rec (W.typeOf obj s0) obj
                  else W.call (W.glob "copy.deepcopy") [obj] []) s := by
                rw [hR]
                simp only [sub_run, ite_run]
                cases W.subtype (W.typeOf obj s0) "dict" s <;> cases W.subtype (W.typeOf obj s0) "frozendict" s <;> rfl
              norm; both
              · exact dictClass_proven hR
              · both
                · exact valuesGen_proven hR
                · exact hR

theorem astupleStep_proven {W : DWorld σ} {rec : Ref → EM σ Ref} {fuel : Nat} {obj factory : Ref} {R : Py Ref × σ} {s0 : σ}
    (hR : R = astupleStep W rec fuel obj factory s0) : AstupleStep W rec fuel obj factory R s0 := by
  have dicts : ∀ (s : σ), R = ((W.isinst obj "dict" >>= fun b => if b = true then pure true else W.isinst obj "frozendict") >>=
      fun b => if b = true then do
        let t ← W.type obj
        if ← hasE W t "default_factory" then defaultdictE W rec fuel t obj else itemsGenE W rec t obj
      else W.call (W.glob "copy.deepcopy") [obj] []) s →
      Then (W.isinst obj "dict" s) R fun b s =>
        (b = true → (true = true → DictClass W rec fuel (W.typeOf obj s) obj R s) ∧
          (¬true = true → R = W.call (W.glob "copy.deepcopy") [obj] [] s)) ∧
        (¬b = true → Then (W.isinst obj "frozendict" s) R fun b s =>
          (b = true → DictClass W rec fuel (W.typeOf obj s) obj R s) ∧
          (¬b = true → R = W.call (W.glob "copy.deepcopy") [obj] [] s)) := by
    clear hR; intro s hR
    norm; op; both
    · exact ⟨fun _ => dictClass_proven hR, fun h => absurd rfl h⟩
    · op; both
      · exact dictClass_proven hR
      · exact hR
  have seqs : ∀ (s : σ), R = ((W.isinst obj "list" >>= fun b => if b = true then pure true else W.isinst obj "tuple") >>=
      fun b => if b = true then do
        let t ← W.type obj
        valuesGenE W rec t obj
      else do
      if ← (do if ← W.isinst obj "dict" then pure true else W.isinst obj "frozendict") then do
        let t ← W.type obj
        if ← hasE W t "default_factory" then defaultdictE W rec fuel t obj else itemsGenE W rec t obj
      else W.call (W.glob "copy.deepcopy") [obj] []) s →
      Then (W.isinst obj "list" s) R fun b s =>
        (b = true → ValuesGen W rec (W.typeOf obj s) obj R s) ∧
        (¬b = true → Then (W.isinst obj "tuple" s) R fun b s =>
          (b = true → ValuesGen W rec (W.typeOf obj s) obj R s) ∧ (¬b = true →
      Then (W.isinst obj "dict" s) R fun b s =>
        (b = true → (true = true → DictClass W rec fuel (W.typeOf obj s) obj R s) ∧
          (¬true = true → R = W.call (W.glob "copy.deepcopy") [obj] [] s)) ∧
        (¬b = true → Then (W.isinst obj "frozendict" s) R fun b s =>
          (b = true → DictClass W rec fuel (W.typeOf obj s) obj R s) ∧
          (¬b = true → R = W.call (W.glob "copy.deepcopy") [obj] [] s)))) := by
    clear hR; intro s hR
    norm; op; both
    · exact valuesGen_proven hR
    · op; both
      · exact valuesGen_proven hR
      · exact dicts _ (by simpa only [bind_assoc'] using hR)
  simp only [astupleStep, type_run, isAtomic, decide_eq_true_eq] at hR
  unfold AstupleStep
  dsimp only
  norm; both
  · exact hR
  · has
    · op
      refine fold_then ?_ _ _ _ hR
      clear hR; intro l s hR
      op; exact hR
    · op; both
      · has
        · exact valuesStar_proven hR
        · exact seqs _ (by simpa only [bind_assoc'] using hR)
      · exact seqs _ (by simpa only [bind_assoc'] using hR)

theorem fieldValue_proven : FieldValueIs (fun {_} W rec o f => fieldValueE W rec o f) := by
  intro σ W rec obj f s
  dsimp only
  generalize hR : fieldValueE W rec obj f s = R
  replace hR := hR.symm
  simp only [fieldValueE] at hR
  norm; run

theorem innerBody_proven : InnerBody :=
  ⟨fieldValue_proven, fields_proven, fun _ _ _ _ _ _ _ => ⟨rfl, rfl, asdictStep_proven rfl, astupleStep_proven rfl⟩⟩

/-! ### Uniqueness -/

theorem dictClass_det {W : DWorld σ} {rec : Ref → EM σ Ref} {fuel : Nat} {t obj : Ref} {R R' : Py Ref × σ} {s : σ}
    (h : DictClass W rec fuel t obj R s) (h' : DictClass W rec fuel t obj R' s) : R = R' := by
  refine attr_det h h' ?_
  clear h h'; intro v s h h'
  refine both_det h h' ?_ ?_ <;> clear h h' <;> intro h h'
  · unfold Defaultdict CallThen LoopThen at h h'
    det; det; det; det; det
    exact pull_det (fun _ _ h h' => h.trans h'.symm) _ _ _ h h'
  · unfold ItemsGen CallThen at h h'
    dets

theorem valuesGen_det {W : DWorld σ} {rec : Ref → EM σ Ref} {t obj : Ref} {R R' : Py Ref × σ} {s : σ}
    (h : ValuesGen W rec t obj R s) (h' : ValuesGen W rec t obj R' s) : R = R' := by
  unfold ValuesGen at h h'
  det; exact h.trans h'.symm

theorem valuesStar_det {W : DWorld σ} {rec : Ref → EM σ Ref} {fuel : Nat} {t obj : Ref} {R R' : Py Ref × σ} {s : σ}
    (h : ValuesStar W rec fuel t obj R s) (h' : ValuesStar W rec fuel t obj R' s) : R = R' := by
  unfold ValuesStar LoopThen at h h'
  det
  exact pull_det (fun _ _ h h' => h.trans h'.symm) _ _ _ h h'

set_option hygiene false in
/-- One test or operation of a comparison of two outcomes with these branches. -/
macro "cmp1" : tactic => `(tactic| first
  | exact h.trans h'.symm
  | exact dictClass_det h h'
  | exact valuesGen_det h h'
  | exact valuesStar_det h h'
  | exact pull_det (fun _ _ h h' => h.trans h'.symm) _ _ _ h h'
  | (refine attr_det h h' ?_; clear h h'; intro v s h h')
  | (refine fold_det ?_ _ _ _ h h'; clear h h'; intro v s h h')
  | det
  | (refine both_det h h' ?_ ?_ <;> clear h h' <;> intro h h'))

theorem asdictStep_det {W : DWorld σ} {rec : Ref → EM σ Ref} {fuel : Nat} {obj factory : Ref} {R R' : Py Ref × σ} {s : σ}
    (h : AsdictStep W rec fuel obj factory R s) (h' : AsdictStep W rec fuel obj factory R' s) : R = R' := by
  unfold AsdictStep CallThen LoopThen at h h'
  dsimp only at h h'
  repeat' cmp1

theorem astupleStep_det {W : DWorld σ} {rec : Ref → EM σ Ref} {fuel : Nat} {obj factory : Ref} {R R' : Py Ref × σ} {s : σ}
    (h : AstupleStep W rec fuel obj factory R s) (h' : AstupleStep W rec fuel obj factory R' s) : R = R' := by
  unfold AstupleStep at h h'
  dsimp only at h h'
  repeat' cmp1

theorem inner_unique {f g : {σ : Type} → DWorld σ → Nat → Ref → Nat → Ref → EM σ Ref} (hf : InnerAre f g) {σ : Type}
    (W : DWorld σ) (fuel : Nat) (factory : Ref) : ∀ n : Nat, f W fuel factory n = asdictInnerE W fuel factory n ∧
      g W fuel factory n = astupleInnerE W fuel factory n := by
  intro n
  induction n with
  | zero => exact ⟨funext fun o => funext fun s => (hf σ W fuel factory 0 o s).1,
      funext fun o => funext fun s => (hf σ W fuel factory 0 o s).2.1⟩
  | succ n ih =>
    refine ⟨funext fun o => funext fun s => ?_, funext fun o => funext fun s => ?_⟩
    · have h := (hf σ W fuel factory n o s).2.2.1
      dsimp only at h
      rw [ih.1] at h
      exact asdictStep_det h (asdictStep_proven rfl)
    · have h := (hf σ W fuel factory n o s).2.2.2
      dsimp only at h
      rw [ih.2] at h
      exact astupleStep_det h (astupleStep_proven rfl)

theorem outer_unique {f g : {σ : Type} → DWorld σ → Nat → Nat → Ref → Option Ref → EM σ Ref} (hf : OuterAre f g) {σ : Type}
    (W : DWorld σ) (fuel depth : Nat) (obj : Ref) (factory : Option Ref) (s : σ) :
    f W fuel depth obj factory s = asdictE W fuel depth obj factory s ∧
    g W fuel depth obj factory s = astupleE W fuel depth obj factory s := by
  obtain ⟨h1, h2⟩ := hf σ W fuel depth obj factory s
  obtain ⟨m1, m2⟩ := outerBody_proven σ W fuel depth obj factory s
  constructor
  · refine attr_det h1 m1 ?_
    intro v s h h'
    cmp1 <;> cmp1
  · refine attr_det h2 m2 ?_
    intro v s h h'
    cmp1 <;> cmp1

theorem replaceField_unique {f : {σ : Type} → DWorld σ → Ref → Ref → Ref → EM σ Unit} (hf : ReplaceFieldIs f) {σ : Type}
    (W : DWorld σ) (a c fd : Ref) (s : σ) : f W a c fd s = replaceFieldE W a c fd s := by
  have h := hf σ W a c fd s
  have h' := replaceField_proven σ W a c fd s
  dsimp only at h h'
  dets

theorem replaceInner_unique {f : {σ : Type} → DWorld σ → Nat → Ref → Ref → EM σ Ref} (hf : ReplaceInnerIs f) {σ : Type}
    (W : DWorld σ) (n : Nat) (a c : Ref) (s : σ) : f W n a c s = replaceInnerE W n a c s := by
  have h := hf σ W n a c s
  have h' := replaceInner_proven σ W n a c s
  dsimp only at h h'
  unfold CallThen LoopThen at h h'
  det; det; det; det
  refine pull_det ?_ _ _ _ h h'
  intro _ s h h'
  dets

theorem replace_unique {f : {σ : Type} → DWorld σ → Nat → Ref → Ref → EM σ Ref} (hf : ReplaceIs f) {σ : Type}
    (W : DWorld σ) (n : Nat) (a c : Ref) (s : σ) : f W n a c s = replaceE W n a c s := by
  refine attr_det (hf σ W n a c s) (replace_proven σ W n a c s) ?_
  intro v s h h'
  dsimp only at h h'
  dets

end PyLean.CoreLibs.EnumDC.Eff
