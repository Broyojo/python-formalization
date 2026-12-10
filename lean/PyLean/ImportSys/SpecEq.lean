import PyLean.ImportSys.Spec

/-!
`ModuleSpec.__eq__`, `Lib/importlib/_bootstrap.py:604-614` (CPython 3.15.2), for any object type,
any `==` (the whole rich-comparison protocol, reflected operand and exceptions included), any
`bool()` and any attribute lookup on `other`.

Scope: `self`'s own attributes are plain instance attributes (a subclass overriding them by
properties is out of scope); `self.cached` is a property whose outcome is given (its effect on
`self._cached` is `CachePath.specCachedGet`); `except AttributeError` catches exactly the
exceptions of class `AttributeError`.
-/

namespace PyLean.ImportSys.Spec

open PyLean.ImportSys

/-- The operations `ModuleSpec.__eq__` uses on Python objects. -/
structure EqOps (α : Type) where
  /-- `a == b`. -/
  eq : α → α → PyE α
  /-- `bool(x)`, as `and` tests it. -/
  truthy : α → PyE Bool
  /-- `x.k`. -/
  getattr : α → String → PyE α
  /-- `NotImplemented`, `True`/`False`. -/
  notImplemented : α
  ofBool : Bool → α

section
variable {α : Type} (E : EqOps α)

/-- `a == other.k`, with `a` (`self`'s side) read first. -/
def eqAttr (a other : α) (k : String) : PyE α := do
  let b ← E.getattr other k
  E.eq a b

/-- `x1 and x2 and ... and xn`: the first operand that is false, else the last one; an operand
after a false one is never evaluated (so its exception never shows). -/
def andChain : List (PyE α) → PyE α
  | [] => pure (E.ofBool true)
  | [x] => x
  | x :: xs => do
    let v ← x
    if ← E.truthy v then andChain xs else pure v

/-- `ModuleSpec.__eq__(self, other)`, `:604-614`: `smsl` is `self.submodule_search_locations`,
read before the `try` (`:605`); `cached` is the outcome of the `self.cached` property (`:610`);
`self.has_location` is `self._set_fileattr` (`:637-639`). An `AttributeError` anywhere in the
`try` gives `NotImplemented`; any other exception propagates. -/
def specEq (s : ModuleSpec α) (smsl : α) (cached : PyE α) (other : α) : PyE α :=
  match andChain E [eqAttr E s.name other "name", eqAttr E s.loader other "loader",
      eqAttr E s.origin other "origin", eqAttr E smsl other "submodule_search_locations",
      (do let c ← cached; eqAttr E c other "cached"),
      eqAttr E (E.ofBool s.setFileattr) other "has_location"] with
  | .error e => if e.cls = "AttributeError" then pure E.notImplemented else throw e
  | .ok v => pure v

end

/-- What `__eq__` makes of an exception: `NotImplemented` for an `AttributeError`, else it
propagates. -/
def eqCatch {α : Type} (E : EqOps α) (e : Exc) : PyE α :=
  if e.cls = "AttributeError" then pure E.notImplemented else throw e

/-- `self_side == other.k` came out true: `other.k` read, `==` gave `v`, `bool(v)` is `True`. -/
def AllTrue {α : Type} (E : EqOps α) (other : α) : List (α × String) → Prop
  | [] => True
  | (a, k) :: ps =>
    (∃ o v, E.getattr other k = .ok o ∧ E.eq a o = .ok v ∧ E.truthy v = .ok true) ∧ AllTrue E other ps

/-- What `r`, the result of `__eq__`, is when the comparison `a == other.k` is the one reached:
`other.k` raising, or `==` raising, ends it (`eqCatch`); a value `v` is the result when it is false
or this is the last operand of the `and` chain (whatever object `v` is); `bool(v)` raising on a
non-last operand ends it. -/
def StepRules {α : Type} (E : EqOps α) (r : PyE α) (other a : α) (k : String) (last : Bool) : Prop :=
  (∀ e, E.getattr other k = .error e → r = eqCatch E e) ∧
  (∀ o e, E.getattr other k = .ok o → E.eq a o = .error e → r = eqCatch E e) ∧
  (∀ o v, E.getattr other k = .ok o → E.eq a o = .ok v → (last = true ∨ E.truthy v = .ok false) →
    r = .ok v) ∧
  (last = false → ∀ o v e, E.getattr other k = .ok o → E.eq a o = .ok v → E.truthy v = .error e →
    r = eqCatch E e)

/-- `ModuleSpec.__eq__`, `Lib/importlib/_bootstrap.py:604-614`, for every object type and every
behaviour of `==`, `bool()`, `other`'s attributes and the `cached` property, at each of the six
comparisons once the earlier ones came out true:
* `self.name == other.name`, then `self.loader == other.loader`, `self.origin == other.origin`,
  `smsl == other.submodule_search_locations` (`smsl` read before the `try`, `:605`), then the
  `self.cached` property (`:610`; its exception ends `__eq__` there), `== other.cached`, then
  `self.has_location == other.has_location`;
* at the comparison reached, a missing/raising attribute of `other`, a raising `==`, or a raising
  `bool()` of a non-last result ends it: `NotImplemented` for an `AttributeError`, otherwise the
  exception propagates; a false result is returned as is (later attributes never read), and the
  last comparison's value is returned as is. -/
def SpecEqRules : Prop :=
  ∀ (α : Type) (E : EqOps α) (s : ModuleSpec α) (smsl : α) (cached : PyE α) (other : α),
    StepRules E (specEq E s smsl cached other) other s.name "name" false ∧
    (AllTrue E other [(s.name, "name")] →
      StepRules E (specEq E s smsl cached other) other s.loader "loader" false) ∧
    (AllTrue E other [(s.name, "name"), (s.loader, "loader")] →
      StepRules E (specEq E s smsl cached other) other s.origin "origin" false) ∧
    (AllTrue E other [(s.name, "name"), (s.loader, "loader"), (s.origin, "origin")] →
      StepRules E (specEq E s smsl cached other) other smsl "submodule_search_locations" false) ∧
    (AllTrue E other [(s.name, "name"), (s.loader, "loader"), (s.origin, "origin"),
        (smsl, "submodule_search_locations")] →
      (∀ e, cached = .error e → specEq E s smsl cached other = eqCatch E e) ∧
      ∀ c, cached = .ok c →
        StepRules E (specEq E s smsl cached other) other c "cached" false ∧
        (AllTrue E other [(c, "cached")] →
          StepRules E (specEq E s smsl cached other) other (E.ofBool s.setFileattr) "has_location"
            true))

theorem specEqRules_proven : SpecEqRules := by
  intro α E s smsl cached other
  refine ⟨?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  all_goals try simp only [AllTrue] at h
  · refine ⟨fun e he => ?_, fun o e ho he => ?_, fun o v ho hv ht => ?_, fun _ o v e ho hv ht => ?_⟩
    all_goals simp_all [specEq, andChain, eqAttr, bind, Except.bind, eqCatch, pure, Except.pure]
  · obtain ⟨⟨o1, v1, g1, e1, t1⟩, -⟩ := h
    refine ⟨fun e he => ?_, fun o e ho he => ?_, fun o v ho hv ht => ?_, fun _ o v e ho hv ht => ?_⟩
    all_goals simp_all [specEq, andChain, eqAttr, bind, Except.bind, eqCatch, pure, Except.pure]
  · obtain ⟨⟨o1, v1, g1, e1, t1⟩, ⟨o2, v2, g2, e2, t2⟩, -⟩ := h
    refine ⟨fun e he => ?_, fun o e ho he => ?_, fun o v ho hv ht => ?_, fun _ o v e ho hv ht => ?_⟩
    all_goals simp_all [specEq, andChain, eqAttr, bind, Except.bind, eqCatch, pure, Except.pure]
  · obtain ⟨⟨o1, v1, g1, e1, t1⟩, ⟨o2, v2, g2, e2, t2⟩, ⟨o3, v3, g3, e3, t3⟩, -⟩ := h
    refine ⟨fun e he => ?_, fun o e ho he => ?_, fun o v ho hv ht => ?_, fun _ o v e ho hv ht => ?_⟩
    all_goals simp_all [specEq, andChain, eqAttr, bind, Except.bind, eqCatch, pure, Except.pure]
  · obtain ⟨⟨o1, v1, g1, e1, t1⟩, ⟨o2, v2, g2, e2, t2⟩, ⟨o3, v3, g3, e3, t3⟩,
      ⟨o4, v4, g4, e4, t4⟩, -⟩ := h
    refine ⟨fun e hc => ?_, fun c hc => ⟨?_, fun h5 => ?_⟩⟩
    · simp_all [specEq, andChain, eqAttr, bind, Except.bind, eqCatch]
    · refine ⟨fun e he => ?_, fun o e ho he => ?_, fun o v ho hv ht => ?_,
        fun _ o v e ho hv ht => ?_⟩
      all_goals simp_all [specEq, andChain, eqAttr, bind, Except.bind, eqCatch, pure, Except.pure]
    · simp only [AllTrue] at h5
      obtain ⟨⟨o5, v5, g5, e5, t5⟩, -⟩ := h5
      refine ⟨fun e he => ?_, fun o e ho he => ?_, fun o v ho hv _ => ?_, fun hl => ?_⟩
      all_goals first
        | cases hl
        | simp_all [specEq, andChain, eqAttr, bind, Except.bind, eqCatch, pure, Except.pure]

end PyLean.ImportSys.Spec
