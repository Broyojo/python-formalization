import PyLean.TypeObj.PropsAbstractNum
import PyLean.TypeObj.PropsProto
import PyLean.TypeObj.PropsMisc
import PyLean.TypeObj.PropsType2

/-! `PyNumber_InPlaceMultiply` (Objects/abstract.c:1330-1356) and `super_descr_get`
(Objects/typeobject.c:12886-12916), CPython 3.15.2, every branch. -/

namespace PyLean.TypeObj.Mend

open PyLean PyLean.TypeObj

/-- `sequence_repeat` through `sq_inplace_repeat`. -/
def inplaceRepeatSpec (rt : Rt) (f : SlotFn) (seq n : Val) (w : World) : R Val :=
  if indexCheck w n then
    match numberAsSsize rt n (some B.OverflowError) w with
    | .ok count w1 => callSqInplaceRepeat f seq count w1
    | .err e w1 => .err e w1
  else .err (.exc B.TypeError
    ("can't multiply sequence by non-int of type '" ++ trunc 200 (typeName w n) ++ "'") none) w

/-- `v *= u`: `nb_inplace_multiply` of `v`; if that is missing or declines, the `nb_multiply` slots in
the order of `*`; if all decline: when the type of `v` has sequence slots, `v` is repeated `u` times
by its `sq_inplace_repeat`, else by its `sq_repeat`, else TypeError; when it has none, `u` is
repeated `v` times by the `sq_repeat` of `u`, never by its in-place slot; else the TypeError for `*=`. -/
def InPlaceMultiplyOf (imul : Rt → Val → Val → M Val) : Prop :=
  ∀ (rt : Rt) (v u : Val) (w : World),
    imul rt v u w =
      match inplaceFirst rt v u .nb_inplace_multiply w with
      | .ok .notImpl w1 =>
        match firstAnswer rt .nb_multiply v u (binopCandidates w1 v u .nb_multiply) w1 with
        | .ok .notImpl w2 =>
          let no : R Val := .err (.exc B.TypeError (binopMsg w2 v u "*=") none) w2
          if hasGroup w2 (typeOf w2 v) .sequence then
            match slotIn w2 v .sq_inplace_repeat, slotIn w2 v .sq_repeat with
            | some f, _ => inplaceRepeatSpec rt f v u w2
            | none, some f => seqRepeatSpec rt f v u w2
            | none, none => no
          else if hasGroup w2 (typeOf w2 u) .sequence then
            match slotIn w2 u .sq_repeat with
            | some f => seqRepeatSpec rt f u v w2
            | none => no
          else no
        | .ok x w2 => .ok x w2
        | .err e w2 => .err e w2
      | .ok x w1 => .ok x w1
      | .err e w1 => .err e w1

def InPlaceMultiply : Prop := InPlaceMultiplyOf pyNumberInPlaceMultiply

theorem sequenceRepeatInplace_spec (rt : Rt) (f : SlotFn) (seq n : Val) (w : World) :
    sequenceRepeatInplace rt f seq n w = inplaceRepeatSpec rt f seq n w := by
  unfold sequenceRepeatInplace inplaceRepeatSpec
  by_cases hi : indexCheck w n = true
  · simp only [M.bind_app, getW_app, hi, ite_true]
    cases numberAsSsize rt n (some B.OverflowError) w <;> rfl
  · simp [hi, typeErr, raiseC]

theorem inPlaceMultiply_proven : InPlaceMultiply := by
  intro rt v u w
  unfold pyNumberInPlaceMultiply
  simp only [M.bind_app, binaryIop1_spec]
  cases h : inplaceFirst rt v u .nb_inplace_multiply w with
  | err e w1 => simp
  | ok a w1 =>
    cases a <;> simp
    all_goals
      rw [← binaryOp1Candidates_proven]
      cases h2 : binaryOp1 rt v u .nb_multiply w1 with
      | err e w2 => simp
      | ok b w2 =>
        cases b <;> simp
        all_goals
          by_cases hg : hasGroup w2 (typeOf w2 v) .sequence = true
          · simp only [hg, ite_true]
            cases slotIn w2 v .sq_inplace_repeat <;> cases slotIn w2 v .sq_repeat <;>
              simp [binopTypeError, binopMsg, typeErr, raiseC, sequenceRepeat_spec, sequenceRepeatInplace_spec]
          · by_cases hu : hasGroup w2 (typeOf w2 u) .sequence = true
            · simp only [hg, hu, ite_true]
              cases slotIn w2 u .sq_repeat <;>
                simp [binopTypeError, binopMsg, typeErr, raiseC, sequenceRepeat_spec]
            · simp [hg, hu, binopTypeError, binopMsg, typeErr, raiseC]

/-- The world of imulWorld where class 0 has also the repeat of a list. -/
def repWorld : World :=
  { heap := #[.ty 0 { name := "X", asNumber := true, heap := true, mro := some [0] },
              .ty 0 { name := "list", asSequence := true, mro := some [1], slots := [(.sq_repeat, .c .list)] },
              .val { cls := 0 }, .val { cls := 1, body := .list [] }] }

theorem same {imul : Rt → Val → Val → M Val} (h : InPlaceMultiplyOf imul) (v u : Val) (w : World) :
    errMsg (imul stuckRt v u w) = errMsg (pyNumberInPlaceMultiply stuckRt v u w) := by
  rw [h stuckRt v u w, inPlaceMultiply_proven stuckRt v u w]

/-- The TypeError for `*=` for every pair (the review's): `x *= [1]` with an `x` without sequence slots
says that a sequence cannot be multiplied by an X. -/
theorem always_wrong : ¬ InPlaceMultiplyOf (fun _ v u => binopTypeError v u "*=") := fun h =>
  absurd (same h (.obj 2) (.obj 3) repWorld) (by decide +kernel)
/-- The text of `*`. -/
theorem star_wrong : ¬ InPlaceMultiplyOf (fun rt v u => pyNumberMultiply rt v u) := fun h =>
  absurd (same h (.obj 2) (.obj 2) repWorld) (by decide +kernel)
/-- The sequence repeat of `u` whatever `v` is, as `*` has it. -/
theorem right_wrong : ¬ InPlaceMultiplyOf (fun rt v u => fun w =>
    match slotIn w u .sq_repeat with
    | some f => sequenceRepeat rt f u v w
    | none => pyNumberInPlaceMultiply rt v u w) := fun h =>
  absurd (same h (.obj 2) (.obj 3) imulWorld) (by decide +kernel)

/-- `super.__get__(self, obj, type)`: the object itself for no object, for None, and when it is bound;
for an instance of a subclass of super, what the call of that class with `su->type` and `obj` gives;
for a plain unbound `super(type)`: a new super object with the type, `obj` and the class that
`supercheck` answers, or the exception of `supercheck`. -/
def SuperGetOf (get : Rt → Val → Option Val → M Val) : Prop :=
  ∀ (rt : Rt) (self : Val) (ty ot : Option Addr) (so : Option Val) (w : World),
    payloadOf w self = some (.super ty so ot) →
    get rt self none w = .ok self w ∧ get rt self (some .none) w = .ok self w ∧
    ∀ o, o ≠ .none →
      (so ≠ none → get rt self (some o) w = .ok self w) ∧
      (so = none → ∀ t, ty = some t →
        (typeOf w self ≠ B.super →
          get rt self (some o) w = rt.call (.obj (typeOf w self)) [.obj t, o] [] w) ∧
        (typeOf w self = B.super →
          (∀ c w1, supercheck rt t o w = .ok c w1 →
            get rt self (some o) w = alloc B.super (.super (some t) (some o) (some c)) w1) ∧
          (∀ e w1, supercheck rt t o w = .err e w1 → get rt self (some o) w = .err e w1)))

def SuperGet : Prop := SuperGetOf superDescrGet

theorem superGet_proven : SuperGet := by
  intro rt self ty ot so w h
  refine ⟨by simp [superDescrGet, h], by simp [superDescrGet, h], fun o ho => ⟨fun hs => ?_, fun hs t ht => ⟨fun hc => ?_, fun hc => ⟨fun c w1 hk => ?_, fun e w1 hk => ?_⟩⟩⟩⟩
  · obtain ⟨x, rfl⟩ := Option.ne_none_iff_exists'.1 hs
    cases o <;> simp [superDescrGet, h]
  · subst hs ht
    cases o <;> first | exact absurd rfl ho | simp [superDescrGet, h, hc]
  · subst hs ht
    cases o <;> first | exact absurd rfl ho | simp [superDescrGet, h, hc, hk]
  · subst hs ht
    cases o <;> first | exact absurd rfl ho | simp [superDescrGet, h, hc, hk]

/-- `superNullW` with an unbound `super(object)` at 25 and an instance of a subclass at 27 (its class at 26). -/
def superW : World :=
  { superNullW with
    heap := ((superNullW.heap.push (.val { cls := B.super, body := .super (some B.object) none none })).push
      (.ty 1 { name := "S", mro := some [26, B.super, B.object] })).push
      (.val { cls := 26, body := .super (some B.object) none none }) }

/-- A runtime whose every call gives 5 and that has no attributes. -/
def fiveRt : Rt := { rtOf (fun _ _ _ _ => pure (.int 5)) 0 with call := fun _ _ _ => pure (.int 5) }

def isInt5 : R Val → Bool
  | .ok (.int 5) _ => true
  | _ => false

/-- `self` for every unbound super with a type (the review's): wrong for an instance of a subclass, whose
class is called. -/
theorem always_self_wrong : ¬ SuperGetOf (fun _ self _ => pure self) := fun h => by
  have h1 := ((h fiveRt (.obj 27) (some B.object) none none superW rfl).2.2 (.int 1) (by simp)).2 rfl B.object rfl
  exact absurd (congrArg isInt5 (h1.1 (by decide))) (by decide +kernel)
/-- No test for None. -/
theorem noNone_wrong : ¬ SuperGetOf (fun rt self o => superDescrGet rt self (o.map fun x => match x with | .none => .int 1 | x => x)) :=
  fun h => by
  have h1 := (h fiveRt (.obj 27) (some B.object) none none superW rfl).2.1
  exact absurd (congrArg isInt5 h1) (by decide +kernel)

/-- A bound super bound again to the new object, by the call of its class. -/
theorem rebind_wrong : ¬ SuperGetOf (fun rt self o w => match payloadOf w self, o with
    | some (.super (some t) (some _) _), some x => rt.call (.obj (typeOf w self)) [.obj t, x] [] w
    | _, _ => superDescrGet rt self o w) := fun h => by
  have h1 := ((h fiveRt (.obj 28) (some B.object) (some B.object) (some (.int 2))
    { superW with heap := superW.heap.push (.val { cls := 26, body := .super (some B.object) (some (.int 2)) (some B.object) }) }
    rfl).2.2 (.int 1) (by simp)).1 (by simp)
  exact absurd (congrArg isInt5 h1) (by decide +kernel)

end PyLean.TypeObj.Mend
