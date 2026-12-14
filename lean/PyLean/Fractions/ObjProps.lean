import PyLean.Fractions.Obj

/-!
Whole-body properties of the object-level functions of `Obj.lean`: `_from_coprime_ints`,
`__pos__`, `__neg__`, `__abs__`, `__repr__`, `__bool__`, `__reduce__`, `__copy__` and
`__deepcopy__`. Each states the result and the final state for every input and every
runtime `rt`, in terms of the heap, the slots and the callbacks the body makes.
-/

namespace PyLean.Fractions.Obj

open PyLean PyLean.Binary64

/-- The explicit effect of allocating a Fraction of class `c` with slots `n`, `d`: the
abstract-class refusal of `object_new`, or a new object at the end of the heap (its index
is the old heap length, so it is none of the existing objects), the old objects untouched. -/
def newObj (rt : Rt) (c : Nat) (n d : Val) (w : W) : EStateM.Result PyExc W Val :=
  if (rt.cls c).abstract = [] then
    .ok (.frac w.fracs.length) { w with fracs := w.fracs ++ [({ cls := c, num := n, den := d } : FObj)] }
  else .error (.typeError (abstractMsg (rt.cls c).name (rt.cls c).abstract)) w

/-- `str(i)` for an int below the digit limit: the sign and the decimal digits. -/
def decStr (i : Int) : List Char := (if i < 0 then ['-'] else []) ++ Nat.toDigits 10 i.natAbs

/-! ## `_from_coprime_ints` -/

/-- `_from_coprime_ints(cls, n, d)` (fractions.py:361-371) stores `n` and `d` as given, with
no normalization and no type check, in a new object of class `cls` (not `Fraction`), unless
`cls` is abstract, which `object.__new__` refuses with the sorted method names. -/
def FromCoprimeIntsBody : Prop :=
  (∀ (rt : Rt) (c : Nat) (n d : Val) (w : W), fromCoprimeInts rt c n d w = newObj rt c n d w) ∧
  abstractMsg "A".toList ["aa".toList, "zz".toList] =
    "Can't instantiate abstract class A without an implementation for abstract methods 'aa', 'zz'" ∧
  abstractMsg "B".toList ["zz".toList] =
    "Can't instantiate abstract class B without an implementation for abstract method 'zz'"

theorem fromCoprimeIntsBody_proven : FromCoprimeIntsBody := by
  refine ⟨fun rt c n d w => ?_, by decide +kernel, by decide +kernel⟩
  unfold fromCoprimeInts newObj
  by_cases h : (rt.cls c).abstract = [] <;>
    simp [h, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, set,
      MonadStateOf.set, EStateM.set, pure, EStateM.pure, throw, throwThe, MonadExceptOf.throw,
      EStateM.throw]

/-! ## `__pos__`, `__neg__`, `__abs__` -/

/-- `+a` (fractions.py:935-937) is a new object of class `Fraction` (also for a subclass
instance) with `a`'s slots as they are. `Fraction` is concrete. -/
def PosBody : Prop :=
  ∀ (rt : Rt) (i : Nat) (o : FObj) (w : W), w.fracs[i]? = some o → (rt.cls 0).abstract = [] →
    posF rt i w = .ok (.frac w.fracs.length)
      { w with fracs := w.fracs ++ [({ cls := 0, num := o.num, den := o.den } : FObj)] }

/-- `-a` (fractions.py:939-941): an int numerator is negated, anything else goes through its
own `__neg__`, which may raise; the denominator is read after that call returns, and the
result is a new `Fraction`. -/
def NegBody : Prop :=
  ∀ (rt : Rt) (i : Nat) (o : FObj) (w : W), w.fracs[i]? = some o → (rt.cls 0).abstract = [] →
    (∀ n : Int, o.num = .int n → negF rt i w = .ok (.frac w.fracs.length)
      { w with fracs := w.fracs ++ [({ cls := 0, num := .int (-n), den := o.den } : FObj)] }) ∧
    ((∀ n : Int, o.num ≠ .int n) →
      (∀ e w', rt.unary .neg o.num w = .error e w' → negF rt i w = .error e w') ∧
      (∀ v w' o', rt.unary .neg o.num w = .ok v w' → w'.fracs[i]? = some o' →
        negF rt i w = .ok (.frac w'.fracs.length)
          { w' with fracs := w'.fracs ++ [({ cls := 0, num := v, den := o'.den } : FObj)] }))

/-- `abs(a)` (fractions.py:943-945), like `-a` with `abs`. -/
def AbsBody : Prop :=
  ∀ (rt : Rt) (i : Nat) (o : FObj) (w : W), w.fracs[i]? = some o → (rt.cls 0).abstract = [] →
    (∀ n : Int, o.num = .int n → absF rt i w = .ok (.frac w.fracs.length)
      { w with fracs := w.fracs ++ [({ cls := 0, num := .int (n.natAbs : Int), den := o.den } : FObj)] }) ∧
    ((∀ n : Int, o.num ≠ .int n) →
      (∀ e w', rt.unary .abs o.num w = .error e w' → absF rt i w = .error e w') ∧
      (∀ v w' o', rt.unary .abs o.num w = .ok v w' → w'.fracs[i]? = some o' →
        absF rt i w = .ok (.frac w'.fracs.length)
          { w' with fracs := w'.fracs ++ [({ cls := 0, num := v, den := o'.den } : FObj)] }))

section
attribute [local simp] bind EStateM.bind get getThe MonadStateOf.get EStateM.get set
  MonadStateOf.set EStateM.set pure EStateM.pure throw throwThe MonadExceptOf.throw EStateM.throw
  getF fromCoprimeInts

theorem posBody_proven : PosBody := by
  intro rt i o w h h0
  simp [posF, h, h0]

theorem negBody_proven : NegBody := by
  intro rt i o w h h0
  refine ⟨fun n hn => ?_, fun hn => ⟨fun e w' he => ?_, fun v w' o' hv ho' => ?_⟩⟩
  · simp [negF, h, h0, hn, negV]
  · have : negV rt o.num = rt.unary .neg o.num := by
      cases hv : o.num <;> simp [negV] <;> exact absurd hv (hn _)
    simp [negF, h, this, he]
  · have : negV rt o.num = rt.unary .neg o.num := by
      cases hv : o.num <;> simp [negV] <;> exact absurd hv (hn _)
    simp [negF, h, this, hv, ho', h0]

theorem absBody_proven : AbsBody := by
  intro rt i o w h h0
  refine ⟨fun n hn => ?_, fun hn => ⟨fun e w' he => ?_, fun v w' o' hv ho' => ?_⟩⟩
  · simp [absF, h, h0, hn, absV]
  · have : absV rt o.num = rt.unary .abs o.num := by
      cases hv : o.num <;> simp [absV] <;> exact absurd hv (hn _)
    simp [absF, h, this, he]
  · have : absV rt o.num = rt.unary .abs o.num := by
      cases hv : o.num <;> simp [absV] <;> exact absurd hv (hn _)
    simp [absF, h, this, hv, ho', h0]

end

/-! ## `__repr__` -/

/-- `repr(self)` (fractions.py:449-452). With int slots: the class's own `__name__` (a
subclass shows its name) and the two ints in decimal, or the `ValueError` of the 4300-digit
limit, numerator first. With any slots: the tuple is built before formatting, so the
denominator formatted is the one read before the numerator's `__str__` ran, and an exception
from either `str()` propagates. -/
def ReprBody : Prop :=
  ∀ (rt : Rt) (i : Nat) (o : FObj) (w : W), w.fracs[i]? = some o →
    (∀ n d : Int, o.num = .int n → o.den = .int d →
      reprF rt i w =
        if numDigits n.natAbs > maxStrDigits ∨ numDigits d.natAbs > maxStrDigits then
          .error (.valueError limitToStrMsg) w
        else .ok ((rt.cls o.cls).name ++ ['('] ++ decStr n ++ [',', ' '] ++ decStr d ++ [')']) w) ∧
    (∀ e w1, strV rt o.num w = .error e w1 → reprF rt i w = .error e w1) ∧
    (∀ sn w1, strV rt o.num w = .ok sn w1 →
      (∀ e w2, strV rt o.den w1 = .error e w2 → reprF rt i w = .error e w2) ∧
      (∀ sd w2, strV rt o.den w1 = .ok sd w2 →
        reprF rt i w = .ok ((rt.cls o.cls).name ++ ['('] ++ sn ++ [',', ' '] ++ sd ++ [')']) w2)) ∧
    (∀ v, (∀ n, v ≠ .int n) → (∀ s, v ≠ .str s) → (∀ b, v ≠ .bool b) → strV rt v = rt.str v)

/-- `bool(self)` (fractions.py:1059-1063) is `bool(self._numerator)`: for an int, whether it
is non-zero; for anything else, the object's own truth value (which may raise), never the
result of `!= 0`. The state changes only through that call. -/
def BoolBody : Prop :=
  ∀ (rt : Rt) (i : Nat) (o : FObj) (w : W), w.fracs[i]? = some o →
    (∀ n : Int, o.num = .int n → boolF rt i w = .ok (.bool (n != 0)) w) ∧
    (∀ b : Bool, o.num = .bool b → boolF rt i w = .ok (.bool b) w) ∧
    ((∀ n, o.num ≠ .int n) → (∀ b, o.num ≠ .bool b) →
      (∀ b w', rt.truth o.num w = .ok b w' → boolF rt i w = .ok (.bool b) w') ∧
      (∀ e w', rt.truth o.num w = .error e w' → boolF rt i w = .error e w'))

/-- `self.__reduce__()` (fractions.py:1067-1068) is `(type(self), (n, d))` with the slots as
stored, and changes nothing. -/
def ReduceBody : Prop :=
  ∀ (i : Nat) (o : FObj) (w : W), w.fracs[i]? = some o →
    reduceF i w = .ok (.pair (.cls o.cls) (.pair o.num o.den)) w

/-- `copy.copy` (fractions.py:1070-1073): an exact `Fraction` returns itself, with no new
object; a subclass instance calls its class with its two slots. -/
def CopyBody : Prop :=
  ∀ (rt : Rt) (i : Nat) (o : FObj) (w : W), w.fracs[i]? = some o →
    (o.cls = 0 → copyF rt i w = .ok (.frac i) w) ∧
    (o.cls ≠ 0 → copyF rt i w = (rt.cls o.cls).call [o.num, o.den] w)

/-- `copy.deepcopy` (fractions.py:1075-1078): the same for every memo. -/
def DeepcopyBody : Prop :=
  ∀ (rt : Rt) (i : Nat) (o : FObj) (w : W) (memo : Val), w.fracs[i]? = some o →
    (o.cls = 0 → deepcopyF rt i memo w = .ok (.frac i) w) ∧
    (o.cls ≠ 0 → deepcopyF rt i memo w = (rt.cls o.cls).call [o.num, o.den] w)

section
attribute [local simp] bind EStateM.bind get getThe MonadStateOf.get EStateM.get set
  MonadStateOf.set EStateM.set pure EStateM.pure throw throwThe MonadExceptOf.throw EStateM.throw
  getF

theorem reprBody_proven : ReprBody := by
  intro rt i o w h
  refine ⟨fun n d hn hd => ?_, fun e w1 he => ?_, fun sn w1 hs => ⟨fun e w2 he => ?_, fun sd w2 hd => ?_⟩, ?_⟩
  · by_cases h1 : numDigits n.natAbs > maxStrDigits <;> by_cases h2 : numDigits d.natAbs > maxStrDigits <;>
      simp [reprF, h, hn, hd, strV, liftPy, strInt, decStr, h1, h2]
  · simp [reprF, h, he]
  · simp [reprF, h, hs, he]
  · simp [reprF, h, hs, hd]
  · intro v h1 h2 h3
    cases v <;> simp [strV] <;> first | exact absurd rfl (h1 _) | exact absurd rfl (h2 _) | exact absurd rfl (h3 _)

theorem boolBody_proven : BoolBody := by
  intro rt i o w h
  refine ⟨fun n hn => ?_, fun b hb => ?_, fun h1 h2 => ⟨fun b w' hb => ?_, fun e w' he => ?_⟩⟩
  · simp [boolF, h, hn, truthV]
  · simp [boolF, h, hb, truthV]
  · have : truthV rt o.num = rt.truth o.num := by
      cases hv : o.num <;> simp [truthV] <;> first | exact absurd hv (h1 _) | exact absurd hv (h2 _)
    simp [boolF, h, this, hb]
  · have : truthV rt o.num = rt.truth o.num := by
      cases hv : o.num <;> simp [truthV] <;> first | exact absurd hv (h1 _) | exact absurd hv (h2 _)
    simp [boolF, h, this, he]

theorem reduceBody_proven : ReduceBody := by
  intro i o w h
  simp [reduceF, h]

theorem copyBody_proven : CopyBody := by
  intro rt i o w h
  exact ⟨fun hc => by simp [copyF, h, hc], fun hc => by simp [copyF, h, hc]⟩

theorem deepcopyBody_proven : DeepcopyBody := by
  intro rt i o w memo h
  exact ⟨fun hc => by simp [deepcopyF, h, hc], fun hc => by simp [deepcopyF, h, hc]⟩

end

end PyLean.Fractions.Obj
