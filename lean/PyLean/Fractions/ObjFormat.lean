import PyLean.Fractions.ObjMore
import PyLean.Fractions.FormatText

/-!
`Fraction.__format__(self, format_spec)` (fractions.py:599-614): which helper a spec goes to, and
the refusal.
-/

namespace PyLean.Fractions.Obj

open PyLean PyLean.Binary64

/-- A helper's answer as the method's, from state `w`. -/
def answer (r : Py (List Char)) (w : W) : EStateM.Result PyExc W (List Char) :=
  match r with
  | .ok s => .ok s w
  | .error e => .error e w

/-- `self.__format__(spec)` for a Fraction whose slots are the ints `n`, `d`.

A spec that spells valid groups of the general grammar gives `_format_general`'s answer; one
that spells valid groups of the float grammar gives `_format_float_style`'s, unless it has both
an alignment and the zeropad flag. Those, and every spec of neither grammar, are the
`ValueError` `Invalid format specifier <repr(spec)> for object of type <repr(name)>`, whose two
`repr`s are asked in this order. `warm` (`repeatMsg`) only reaches the helpers. -/
def FormatDispatch : Prop :=
  ∀ (rt : Rt) (i : Nat) (o : FObj) (w : W) (n d : Int) (warm : Bool), w.fracs[i]? = some o → o.num = .int n → o.den = .int d →
    (∀ m : GenSpec, m.Valid → formatF rt i m.text warm w = answer (formatGeneral ⟨n, d⟩ m warm) w) ∧
    (∀ m : FloatSpec, m.Valid → (m.align = none ∨ m.zeropad = false) →
      formatF rt i m.text warm w = answer (formatFloat ⟨n, d⟩ m warm) w) ∧
    (∀ spec, (∀ m : GenSpec, m.Valid → spec ≠ m.text) →
      (∀ m : FloatSpec, m.Valid → spec = m.text → m.align ≠ none ∧ m.zeropad = true) →
      (∀ e w1, rt.repr (.str spec) w = .error e w1 → formatF rt i spec warm w = .error e w1) ∧
      (∀ r w1 o1, rt.repr (.str spec) w = .ok r w1 → w1.fracs[i]? = some o1 →
        (∀ e w2, rt.repr (.str (rt.cls o1.cls).name) w1 = .error e w2 → formatF rt i spec warm w = .error e w2) ∧
        (∀ t w2, rt.repr (.str (rt.cls o1.cls).name) w1 = .ok t w2 → formatF rt i spec warm w =
          .error (.valueError (String.ofList ("Invalid format specifier ".toList ++ r ++
            " for object of type ".toList ++ t))) w2)))

attribute [local simp] bind EStateM.bind get getThe MonadStateOf.get EStateM.get
  pure EStateM.pure throw throwThe MonadExceptOf.throw EStateM.throw getF

theorem formatDispatch_proven : FormatDispatch := by
  intro rt i o w n d warm h hn hd
  refine ⟨fun m hm => ?_, fun m hm ha => ?_, fun spec h1 h2 => ?_⟩
  · have hg := (matchGeneral_iff m.text m).mpr ⟨hm, rfl⟩
    cases hr : formatGeneral ⟨n, d⟩ m warm <;> simp [formatF, hg, h, hn, hd, liftPy, hr, answer]
  · have hf := (matchFloat_iff m.text m).mpr ⟨hm, rfl⟩
    have hg : matchGeneral m.text = none := by
      cases hg : matchGeneral m.text with
      | none => rfl
      | some g => exact (specGrammar_proven.2.2 _ _ _ hg hf).elim
    have ha' : m.align = none ∨ m.zeropad = false := ha
    cases hr : formatFloat ⟨n, d⟩ m warm <;> simp [formatF, hg, hf, ha', h, hn, hd, liftPy, hr, answer]
  · have hg : matchGeneral spec = none := by
      cases hg : matchGeneral spec with
      | none => rfl
      | some g => have := (matchGeneral_iff _ _).mp hg; exact absurd this.2 (h1 g this.1)
    cases hf : matchFloat spec with
    | none =>
      exact ⟨fun e w1 k => by simp [formatF, hg, hf, k], fun r w1 o1 k ho =>
        ⟨fun e w2 k2 => by simp [formatF, hg, hf, k, ho, k2],
         fun t w2 k2 => by simp [formatF, hg, hf, k, ho, k2, invalidSpecMsg]⟩⟩
    | some m =>
      have hm := (matchFloat_iff _ _).mp hf
      obtain ⟨a1, a2⟩ := h2 m hm.1 hm.2
      exact ⟨fun e w1 k => by simp [formatF, hg, hf, a1, a2, k], fun r w1 o1 k ho =>
        ⟨fun e w2 k2 => by simp [formatF, hg, hf, a1, a2, k, ho, k2],
         fun t w2 k2 => by simp [formatF, hg, hf, a1, a2, k, ho, k2, invalidSpecMsg]⟩⟩

end PyLean.Fractions.Obj
