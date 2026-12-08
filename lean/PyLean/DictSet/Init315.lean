import PyLean.DictSet.Ctor315

/-!
`dict.__init__` (CPython 3.15.2, `dict_init`, `Objects/dictobject.c:5356-5360`) against
`dict.update` (`dict_update`, :4033-4039): both are `dict_update_common` (:4007-4028), with the
method name `"dict"` or `"update"` for `PyArg_UnpackTuple`'s message. `dict_init` is what
`D(...)` runs for a dict subclass `D` after `dict_new`, and what `d.__init__(...)` runs on any dict.
-/

namespace PyLean.DictSet

open PyLean

/-- `dict.__init__(d, *args, **kwds)` is `d.update(*args, **kwds)`, for every key protocol (which
may raise or change the dict), argument, keyword dict and dict: with at most one positional
argument they do the same thing, results, exceptions and resulting dict alike, so `__init__` on a
non-empty dict adds to it and clears nothing; with more, each raises `TypeError` naming itself
(`dict expected at most 1 argument, got N`, `update expected ...`) and changes nothing. Source: the
two share `dict_update_common` (:4007-4028); `dict` docs ("If keyword arguments are given, the
keyword arguments and their values are added to the dictionary created from the positional
argument"); checked on 3.15.2: `d = {1: 2}; d.__init__({3: 4}, x=5)` gives `{1: 2, 3: 4, 'x': 5}`. -/
def InitIsUpdate : Prop :=
  ∀ (K V : Type) [DecidableEq K] (P : Proto K (PyDict K V)) (args : List (UpdateArg K V))
    (kwds : Option (PyDict K V)) (d : PyDict K V),
    (args.length ≤ 1 → dictInit315 P args kwds d = dictUpdate P args kwds d) ∧
    (1 < args.length →
      dictInit315 P args kwds d =
        (.error (.typeError s!"dict expected at most 1 argument, got {args.length}"), d) ∧
      dictUpdate P args kwds d =
        (.error (.typeError s!"update expected at most 1 argument, got {args.length}"), d))

theorem initIsUpdate_proven : InitIsUpdate := by
  intro K V _ P args kwds d
  unfold dictInit315 dictUpdate
  rcases args with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · exact ⟨fun _ => rfl, fun h => absurd h (by simp)⟩
  · exact ⟨fun _ => rfl, fun h => absurd h (by simp)⟩
  · refine ⟨fun h => absurd h (by simp), fun _ => ⟨?_, ?_⟩⟩ <;>
      simp only [dictUpdateCommon, M.bind_run, M.throw_run, toString, String.append_assoc] <;> rfl

end PyLean.DictSet
