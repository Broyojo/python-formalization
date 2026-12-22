import PyLean.UnicodeObj.Basic

/-!
`_PyUnicode_GetNameCAPI` (Objects/unicodeobject.c:6502-6517, CPython 3.15.2) and its use by the
`\N{...}` arm of the unicode_escape decoder (:6686-6694).

The capsule `unicodedata._ucnhash_CAPI` is abstract: the value type `α` is any type, and
`PyCapsule_Import(PyUnicodeData_CAPSULE_NAME, 1)` (:6510-6511) is an abstract fallible action, one
outcome per call (it fails when `unicodedata` cannot be imported, e.g. `sys.modules['unicodedata']
= None`). `cache` is `interp->unicode.ucnhash_capi`, `none` for NULL. Scope: one thread (the
comment at :6513 says a racing store writes the same value); the capsule is compared by identity.
-/

namespace PyLean.UnicodeObj.NameCapi

open PyLean

/-- `_PyUnicode_GetNameCAPI()`: the result and the new value of the cache. -/
def getNameCAPI {α : Type} (cache : Option α) (imp : Py α) : Py α × Option α :=
  -- :6508-6509, the atomic load and the NULL test
  match cache with
  | some c => (.ok c, some c)
  | none =>
    -- :6510-6516: import, store whatever came back (NULL on failure), return it
    match imp with
    | .ok c => (.ok c, some c)
    | .error e => (.error e, none)

/-- The `case 'N':` prologue, :6687-6694: a failed lookup of the capsule is replaced by
`UnicodeError`, raised directly (`goto onError`, not through the error handler). -/
def nEscapeCapi {α : Type} (cache : Option α) (imp : Py α) : Py α × Option α :=
  match getNameCAPI cache imp with
  | (.ok c, c') => (.ok c, c')
  | (.error _, c') =>
    (.error (.named "UnicodeError" "\\N escapes not supported (can't load unicodedata module)"), c')

/-- A sequence of calls, each with the import outcome it would get if it imported. -/
def runCalls {α : Type} (cache : Option α) : List (Py α) → List (Py α)
  | [] => []
  | imp :: imps =>
    let (r, c') := getNameCAPI cache imp
    r :: runCalls c' imps

/-- `_PyUnicode_GetNameCAPI`, for every capsule type, cache state and sequence of import outcomes:
* with a cached capsule every call returns it and does not import (even if importing would fail);
* from an empty cache, each call returns its own import's error until one import succeeds; that
  call and every later one return the capsule it imported (a failure is not cached, so the import
  is retried; a success is);
* at a `\N` escape a failure becomes `UnicodeError("\N escapes not supported (can't load
  unicodedata module)")`, whatever the import raised, and a success is the capsule. -/
def NameCapiSpec : Prop :=
  ∀ (α : Type),
    (∀ (c : α) (imps : List (Py α)), runCalls (some c) imps = imps.map (fun _ => .ok c)) ∧
    (∀ (errs : List PyExc) (c : α) (rest : List (Py α)),
      runCalls none (errs.map .error ++ .ok c :: rest) =
        errs.map .error ++ .ok c :: rest.map (fun _ => .ok c)) ∧
    (∀ (errs : List PyExc), runCalls (α := α) none (errs.map .error) = errs.map .error) ∧
    (∀ (cache : Option α) (imp : Py α),
      (nEscapeCapi cache imp).2 = (getNameCAPI cache imp).2 ∧
      ((∃ e, (getNameCAPI cache imp).1 = .error e) →
        (nEscapeCapi cache imp).1 =
          .error (.named "UnicodeError" "\\N escapes not supported (can't load unicodedata module)")) ∧
      (∀ c, (getNameCAPI cache imp).1 = .ok c → (nEscapeCapi cache imp).1 = .ok c))

theorem runCalls_some {α : Type} (c : α) : ∀ imps : List (Py α),
    runCalls (some c) imps = imps.map (fun _ => .ok c) := by
  intro imps
  induction imps with
  | nil => rfl
  | cons imp imps ih => simp [runCalls, getNameCAPI, ih]

theorem runCalls_errs {α : Type} : ∀ (errs : List PyExc) (tail : List (Py α)),
    runCalls none (errs.map .error ++ tail) = errs.map .error ++ runCalls none tail := by
  intro errs
  induction errs with
  | nil => intro tail; rfl
  | cons e errs ih =>
    intro tail
    simp only [List.map_cons, List.cons_append, runCalls, getNameCAPI]
    rw [ih]

theorem nameCapiSpec_proven : NameCapiSpec := by
  intro α
  refine ⟨runCalls_some, fun errs c rest => ?_, fun errs => ?_, fun cache imp => ?_⟩
  · rw [runCalls_errs]
    simp [runCalls, getNameCAPI, runCalls_some]
  · have := runCalls_errs (α := α) errs []
    simpa [runCalls] using this
  · unfold nEscapeCapi
    cases h : getNameCAPI cache imp with
    | mk r c' =>
      cases r with
      | ok c => simp
      | error e => simp

end PyLean.UnicodeObj.NameCapi
