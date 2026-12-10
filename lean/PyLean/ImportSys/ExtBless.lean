import PyLean.ImportSys.CachePath

/-!
`_bless_my_loader(module_globals)` (`Lib/importlib/_bootstrap_external.py:618-667`, CPython
3.15.2), the helper `_warnings.c` calls to find the loader of a module's globals
(`warnings.warn_explicit(..., module_globals=g)`).

Scope:
* `module_globals` is a `dict` (or a subclass that does not override `get`) or another object.
  Its `'__loader__'` and `'__spec__'` entries are absent, `None` or a user object (by identity,
  `Nat`); `missing` is the function's fresh `object()` sentinel, which no user object is.
* Everything user code can run is a fallible callback (`BEnv`): `bool(module_globals.get(
  '__name__') == '__main__')`, the attribute read `spec.loader`, `bool(x == y)` of a user object
  against `missing` or `None` (as `in` computes it after its identity check: the object's own
  `__eq__` runs, reflected or not), `bool(a != b)` of two user objects (no identity shortcut),
  and `_warnings.warn(msg, DeprecationWarning)` (raising under an `error` filter).
* `assert spec_loader is not None` (`:661`) always holds (a `None` spec loader is caught by the
  `in` test before it) and is not modelled.
-/

namespace PyLean.ImportSys.Ext

open PyLean.ImportSys PyLean.ImportSys.CachePath

/-- A value the function handles: `None`, the `missing` sentinel, or a user object. -/
inductive BObj where
  | none
  | missing
  | obj (id : Nat)
  deriving Repr, DecidableEq

/-- `None` or a user object, as a `BObj`. -/
def BObj.ofOpt : Option Nat → BObj
  | Option.none => BObj.none
  | Option.some i => BObj.obj i

/-- The entries of `module_globals` the function reads (`none`: absent; `some none`: `None`). -/
structure BGlobals where
  loader : Option (Option Nat)
  spec : Option (Option Nat)

/-- The callbacks into user code. -/
structure BEnv where
  /-- `bool(module_globals.get('__name__') == '__main__')`. -/
  nameIsMain : PyE Bool
  /-- `spec.loader` on the user object `spec`: `None`, a user object, or an exception. -/
  specLoader : Nat → PyE (Option Nat)
  /-- `bool(x == t)` for a user object `x` and `t` the `missing` sentinel or `None`, as
  `PyObject_RichCompareBool` computes it once the identity check failed. -/
  eqTo : Nat → BObj → PyE Bool
  /-- `bool(a != b)` for user objects `a`, `b`. -/
  ne : Nat → Nat → PyE Bool
  /-- `_warnings.warn(msg, DeprecationWarning)`. -/
  warn : String → PyE Unit

def blessMsg1 : String := "Module globals is missing a __spec__.loader"
def blessMsg2 : String := "Module globals; __loader__ != __spec__.loader"

/-- `getattr(spec, 'loader', missing)` (`:652`): `None` and the sentinel have no `loader`; an
`AttributeError` gives the default, any other exception propagates. -/
def getattrLoader (E : BEnv) : BObj → PyE BObj
  | .none => .ok .missing
  | .missing => .ok .missing
  | .obj i => match E.specLoader i with
    | .ok v => .ok (BObj.ofOpt v)
    | .error e => if e.cls = "AttributeError" then .ok .missing else .error e

/-- `spec_loader in (missing, None)` (`:654`): each item is tested with `is`, then `==`. -/
def inMissingNone (E : BEnv) : BObj → PyE Bool
  | .missing => .ok true
  | .none => .ok true
  | .obj i => do
    if ← E.eqTo i .missing then pure true
    else E.eqTo i .none

/-- `:662-667`, with the warnings issued so far `ws`: `loader is not None and loader !=
spec_loader` warns and returns `loader`, else `spec_loader`. -/
def blessTail (E : BEnv) (ws : List String) (loader : Option Nat) (sl : BObj) :
    List String × PyE BObj :=
  match loader, sl with
  | some a, .obj b =>
    match E.ne a b with
    | .error e => (ws, .error e)
    | .ok true =>
      match E.warn blessMsg2 with
      | .error e => (ws, .error e)
      | .ok () => (ws ++ [blessMsg2], .ok (.obj a))
    | .ok false => (ws, .ok sl)
  | _, _ => (ws, .ok sl)

/-- `:652-660` and the tail: the spec loader, the `in (missing, None)` test, its error or
fallback to `loader` (with a `DeprecationWarning`), then `blessTail`. -/
def blessSpecLoader (E : BEnv) (loader : Option Nat) (spec : BObj) : List String × PyE BObj :=
  match getattrLoader E spec with
  | .error e => ([], .error e)
  | .ok sl =>
    match inMissingNone E sl with
    | .error e => ([], .error e)
    | .ok false => blessTail E [] loader sl
    | .ok true =>
      match loader with
      | none => ([], .error (if sl = .missing then .attrError blessMsg1 else .valueError blessMsg1))
      | some a =>
        match E.warn blessMsg1 with
        | .error e => ([], .error e)
        | .ok () => blessTail E [blessMsg1] loader (.obj a)

/-- `module_globals.get('__spec__', missing)`. -/
def blessSpec (g : BGlobals) : BObj :=
  match g.spec with
  | none => .missing
  | some v => BObj.ofOpt v

/-- `_bless_my_loader(module_globals)`, `:618-667`: the warnings issued (in order; kept when a
later step raises) and the result. -/
def blessMyLoader (E : BEnv) (isDict : Bool) (g : BGlobals) : List String × PyE BObj :=
  if !isDict then ([], .ok .none)
  else
    let loader : Option Nat := g.loader.getD none
    let spec := blessSpec g
    let isMain : PyE Bool := if spec = .none then E.nameIsMain else .ok false
    match isMain with
    | .error e => ([], .error e)
    | .ok true => ([], .ok (BObj.ofOpt loader))
    | .ok false =>
      if loader = none ∧ spec = .missing then ([], .ok .none)
      else if loader = none ∧ spec = .none then ([], .error (.valueError blessMsg1))
      else blessSpecLoader E loader spec

/-! ### Properties -/

/-- `_bless_my_loader`, `:618-667`, for every `module_globals` and every behaviour of the user
code it runs. Branches, in source order, with `loader = module_globals.get('__loader__')` and
`spec = module_globals.get('__spec__', missing)`:
* not a `dict`: `None`, nothing called (clause 1);
* `spec is None` (`:640-641`): `__name__ == '__main__'` is evaluated, its exception propagating
  (clause 2); true returns `loader`, `None` included (clause 3); with any other `spec` it is not
  evaluated (clause 6's hypothesis);
* `loader is None` (`:643-650`): `spec` missing gives `None` (clause 4), `spec` `None` raises
  `ValueError` (clause 5);
* otherwise (clause 6) `blessSpecLoader`: `getattr(spec, 'loader', missing)` (`:652`) whose
  non-`AttributeError` exception propagates (clause 7, the read pinned in clause 13); the test
  `spec_loader in (missing, None)` (`:654`) whose exception propagates (clause 8, the test pinned
  in clause 14); a spec loader not in it goes to the tail as it is (clause 9); one in it raises,
  when `loader is None`, `AttributeError` for the sentinel and `ValueError` otherwise (`:655-657`,
  clause 10); else `DeprecationWarning('Module globals is missing a __spec__.loader')` is issued,
  its exception propagating (clause 11), and `loader` replaces the spec loader (clause 12);
* the tail (`:662-667`, clause 15): with `loader` an object and the spec loader an object,
  `loader != spec_loader` is evaluated (also when they are the same object), its exception
  propagating; true issues `DeprecationWarning('Module globals; __loader__ != __spec__.loader')`
  (its exception propagating) and returns `loader`; false returns the spec loader; with
  `loader` `None` the spec loader is returned. Warnings issued before an exception stay issued.
Invariant: the `missing` sentinel is never returned (clause 16). -/
def BlessRules : Prop :=
  ∀ (E : BEnv) (g : BGlobals),
    blessMyLoader E false g = ([], .ok .none) ∧
    (∀ e, g.spec = some none → E.nameIsMain = .error e → blessMyLoader E true g = ([], .error e)) ∧
    (g.spec = some none → E.nameIsMain = .ok true →
      blessMyLoader E true g = ([], .ok (BObj.ofOpt (g.loader.getD none)))) ∧
    (g.loader.getD none = none → g.spec = none → blessMyLoader E true g = ([], .ok .none)) ∧
    (g.loader.getD none = none → g.spec = some none → E.nameIsMain = .ok false →
      blessMyLoader E true g = ([], .error (.valueError blessMsg1))) ∧
    (∀ l sp, g.loader.getD none = l → blessSpec g = sp → (sp = .none → E.nameIsMain = .ok false) →
      ¬ (l = none ∧ sp = .missing) → ¬ (l = none ∧ sp = .none) →
      blessMyLoader E true g = blessSpecLoader E l sp) ∧
    (∀ (l : Option Nat) sp,
      (∀ e, getattrLoader E sp = .error e → blessSpecLoader E l sp = ([], .error e)) ∧
      (∀ sl e, getattrLoader E sp = .ok sl → inMissingNone E sl = .error e →
        blessSpecLoader E l sp = ([], .error e)) ∧
      (∀ sl, getattrLoader E sp = .ok sl → inMissingNone E sl = .ok false →
        blessSpecLoader E l sp = blessTail E [] l sl) ∧
      (∀ sl, getattrLoader E sp = .ok sl → inMissingNone E sl = .ok true → l = none →
        blessSpecLoader E l sp =
          ([], .error (if sl = .missing then .attrError blessMsg1 else .valueError blessMsg1))) ∧
      (∀ sl a e, getattrLoader E sp = .ok sl → inMissingNone E sl = .ok true → l = some a →
        E.warn blessMsg1 = .error e → blessSpecLoader E l sp = ([], .error e)) ∧
      (∀ sl a, getattrLoader E sp = .ok sl → inMissingNone E sl = .ok true → l = some a →
        E.warn blessMsg1 = .ok () → blessSpecLoader E l sp = blessTail E [blessMsg1] l (.obj a))) ∧
    (getattrLoader E .none = .ok .missing ∧ getattrLoader E .missing = .ok .missing ∧
      ∀ i, (∀ v, E.specLoader i = .ok v → getattrLoader E (.obj i) = .ok (BObj.ofOpt v)) ∧
        (∀ e, E.specLoader i = .error e → e.cls = "AttributeError" →
          getattrLoader E (.obj i) = .ok .missing) ∧
        (∀ e, E.specLoader i = .error e → e.cls ≠ "AttributeError" →
          getattrLoader E (.obj i) = .error e)) ∧
    (inMissingNone E .missing = .ok true ∧ inMissingNone E .none = .ok true ∧
      ∀ i, (∀ e, E.eqTo i .missing = .error e → inMissingNone E (.obj i) = .error e) ∧
        (E.eqTo i .missing = .ok true → inMissingNone E (.obj i) = .ok true) ∧
        (E.eqTo i .missing = .ok false → inMissingNone E (.obj i) = E.eqTo i .none)) ∧
    (∀ ws a b,
      (∀ e, E.ne a b = .error e → blessTail E ws (some a) (.obj b) = (ws, .error e)) ∧
      (∀ e, E.ne a b = .ok true → E.warn blessMsg2 = .error e →
        blessTail E ws (some a) (.obj b) = (ws, .error e)) ∧
      (E.ne a b = .ok true → E.warn blessMsg2 = .ok () →
        blessTail E ws (some a) (.obj b) = (ws ++ [blessMsg2], .ok (.obj a))) ∧
      (E.ne a b = .ok false → blessTail E ws (some a) (.obj b) = (ws, .ok (.obj b))) ∧
      ∀ sl, blessTail E ws none sl = (ws, .ok sl)) ∧
    ∀ d, (blessMyLoader E d g).2 ≠ .ok .missing

theorem blessTail_not_missing (E : BEnv) (ws : List String) (l : Option Nat) (sl : BObj)
    (h : sl ≠ .missing) : (blessTail E ws l sl).2 ≠ .ok .missing := by
  unfold blessTail
  split
  · split
    · simp
    · split <;> simp
    · simp
  · simpa using h

theorem blessRules_proven : BlessRules := by
  intro E g
  refine ⟨by simp [blessMyLoader], fun e hs hm => ?_, fun hs hm => ?_, fun hl hs => ?_,
    fun hl hs hm => ?_, fun l sp hl hsp hm h1 h2 => ?_, fun l sp => ⟨fun e h => ?_,
    fun sl e h hi => ?_, fun sl h hi => ?_, fun sl h hi hl => ?_, fun sl a e h hi hl hw => ?_,
    fun sl a h hi hl hw => ?_⟩, ⟨rfl, rfl, fun i => ⟨fun v h => ?_, fun e h he => ?_,
    fun e h he => ?_⟩⟩, ⟨rfl, rfl, fun i => ⟨fun e h => ?_, fun h => ?_, fun h => ?_⟩⟩,
    fun ws a b => ⟨fun e h => ?_, fun e h hw => ?_, fun h hw => ?_, fun h => ?_, fun sl => ?_⟩,
    fun d => ?_⟩
  · simp [blessMyLoader, blessSpec, hs, BObj.ofOpt, hm]
  · simp [blessMyLoader, blessSpec, hs, BObj.ofOpt, hm]
  · simp [blessMyLoader, blessSpec, hs, hl]
  · simp [blessMyLoader, blessSpec, hs, hl, BObj.ofOpt, hm]
  · subst hl hsp
    have hmm : (if blessSpec g = .none then E.nameIsMain else .ok false) = .ok false := by
      split
      · exact hm (by assumption)
      · rfl
    simp only [blessMyLoader, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hmm]
    rw [if_neg h1, if_neg h2]
  · simp [blessSpecLoader, h]
  · simp [blessSpecLoader, h, hi]
  · simp [blessSpecLoader, h, hi]
  · simp [blessSpecLoader, h, hi, hl]
  · simp [blessSpecLoader, h, hi, hl, hw]
  · simp [blessSpecLoader, h, hi, hl, hw]
  · simp [getattrLoader, h]
  · simp [getattrLoader, h, he]
  · simp [getattrLoader, h, he]
  · simp [inMissingNone, h, bind, Except.bind]
  · simp [inMissingNone, h, bind, Except.bind, pure, Except.pure]
  · simp [inMissingNone, h, bind, Except.bind]
  · simp [blessTail, h]
  · simp [blessTail, h, hw]
  · simp [blessTail, h, hw]
  · simp [blessTail, h]
  · rfl
  · -- the sentinel never escapes: it is in `(missing, None)`, and the tail returns the loader
    -- or the spec loader unchanged
    cases d
    · simp [blessMyLoader]
    · simp only [blessMyLoader, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      split
      · simp
      · simp only; cases (g.loader.getD none) <;> simp [BObj.ofOpt]
      · split
        · simp
        · split
          · simp
          · unfold blessSpecLoader
            split
            · simp
            · rename_i sl hsl
              split
              · simp
              · rename_i hin
                apply blessTail_not_missing
                rintro rfl; simp [inMissingNone] at hin
              · split
                · split <;> simp
                · split
                  · simp
                  · apply blessTail_not_missing; simp

end PyLean.ImportSys.Ext
