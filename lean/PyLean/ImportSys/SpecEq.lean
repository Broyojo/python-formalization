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

/-- `ModuleSpec.__eq__`, `Lib/importlib/_bootstrap.py:604-614`, for every object type and every
behaviour of `==`, `bool()`, `other`'s attributes and the `cached` property:
* the comparisons run in the order `name`, `loader`, `origin`, `submodule_search_locations`,
  `cached`, `has_location`, each reading `self`'s side, then `other`'s, then `==`;
* the result is the first comparison whose value is false (later attributes, `self.cached`
  included, are never read), else the last comparison's value, whatever objects `==` returns;
* an exception at any step (a missing attribute of `other`, `==`, `bool()` of a comparison
  result, the `cached` property) ends it: `NotImplemented` for an `AttributeError`, otherwise the
  exception propagates. -/
def SpecEqRules : Prop :=
  ∀ (α : Type) (E : EqOps α) (s : ModuleSpec α) (smsl : α) (cached : PyE α) (other : α),
    -- `other.name` raising
    (∀ e, E.getattr other "name" = .error e → specEq E s smsl cached other = eqCatch E e) ∧
    -- `self.name == other.name` raising
    (∀ b e, E.getattr other "name" = .ok b → E.eq s.name b = .error e →
      specEq E s smsl cached other = eqCatch E e) ∧
    -- a false first comparison is the result, nothing else read
    (∀ b v, E.getattr other "name" = .ok b → E.eq s.name b = .ok v → E.truthy v = .ok false →
      specEq E s smsl cached other = .ok v) ∧
    -- `bool()` of the first comparison raising
    (∀ b v e, E.getattr other "name" = .ok b → E.eq s.name b = .ok v → E.truthy v = .error e →
      specEq E s smsl cached other = eqCatch E e) ∧
    -- the first four comparisons true: `self.cached` runs next, and its exception counts
    (∀ (o : String → α) (v : String → α),
      (∀ k, k ∈ ["name", "loader", "origin", "submodule_search_locations"] →
        E.getattr other k = .ok (o k) ∧ E.truthy (v k) = .ok true) →
      E.eq s.name (o "name") = .ok (v "name") → E.eq s.loader (o "loader") = .ok (v "loader") →
      E.eq s.origin (o "origin") = .ok (v "origin") →
      E.eq smsl (o "submodule_search_locations") = .ok (v "submodule_search_locations") →
      (∀ e, cached = .error e → specEq E s smsl cached other = eqCatch E e) ∧
      -- all six comparisons: five true ones then the last one's value
      ∀ c oc vc oh vh, cached = .ok c → E.getattr other "cached" = .ok oc → E.eq c oc = .ok vc →
        E.getattr other "has_location" = .ok oh → E.eq (E.ofBool s.setFileattr) oh = .ok vh →
        (E.truthy vc = .ok true → specEq E s smsl cached other = .ok vh) ∧
        (E.truthy vc = .ok false → specEq E s smsl cached other = .ok vc))

theorem specEqRules_proven : SpecEqRules := by
  intro α E s smsl cached other
  refine ⟨fun e he => ?_, fun b e hb he => ?_, fun b v hb hv ht => ?_, fun b v e hb hv ht => ?_,
    fun o v hk h1 h2 h3 h4 => ⟨fun e hc => ?_, fun c oc vc oh vh hc ho hv hh hvh => ⟨fun ht => ?_,
      fun ht => ?_⟩⟩⟩
  · simp [specEq, andChain, eqAttr, he, bind, Except.bind, eqCatch]
  · simp [specEq, andChain, eqAttr, hb, he, bind, Except.bind, eqCatch]
  · simp [specEq, andChain, eqAttr, hb, hv, ht, bind, Except.bind, pure, Except.pure]
  · simp [specEq, andChain, eqAttr, hb, hv, ht, bind, Except.bind, eqCatch]
  all_goals
    obtain ⟨g1, t1⟩ := hk "name" (by simp)
    obtain ⟨g2, t2⟩ := hk "loader" (by simp)
    obtain ⟨g3, t3⟩ := hk "origin" (by simp)
    obtain ⟨g4, t4⟩ := hk "submodule_search_locations" (by simp)
  · simp [specEq, andChain, eqAttr, g1, g2, g3, g4, t1, t2, t3, t4, h1, h2, h3, h4, hc, bind,
      Except.bind, eqCatch]
  · simp [specEq, andChain, eqAttr, g1, g2, g3, g4, t1, t2, t3, t4, h1, h2, h3, h4, hc, ho, hv,
      ht, hh, hvh, bind, Except.bind, pure, Except.pure]
  · simp [specEq, andChain, eqAttr, g1, g2, g3, g4, t1, t2, t3, t4, h1, h2, h3, h4, hc, ho, hv,
      ht, bind, Except.bind, pure, Except.pure]

end PyLean.ImportSys.Spec
