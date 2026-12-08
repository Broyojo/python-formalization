import PyLean.DictSet.Ctor315
import PyLean.DictSet.Copy315

/-!
`frozendict.__getnewargs__` (CPython 3.15.2, `frozendict_getnewargs`, `Objects/dictobject.c:8302-8311`):
`dict(self)` packed in a 1-tuple, which pickle and `copy` pass back to `frozendict.__new__`.
-/

namespace PyLean.DictSet

open PyLean

variable {K V : Type}

section
variable [DecidableEq K] (P : Proto K (PyDict K V))

/-- `frozendict_getnewargs` (:8302-8311): `PyObject_CallOneArg((PyObject*)&PyDict_Type, op)`, which
is `dict_vectorcall` with the one positional argument `op` and no keywords (`arg` is `op` as
`dict_update_arg` sees it: `.exact` for an exact frozendict, the `keys()` or pairs route for a
subclass), its failure the result; then `Py_BuildValue("(N)", arg)`, the 1-tuple, whose allocation
failure is not modelled. The tuple is its one item here. -/
def frozendictGetnewargs (alloc : Py Nat) (arg : UpdateArg K V) : Py (PyDict K V) :=
  match dictVectorcall315 P alloc [arg] [] with
  | .error e => .error e
  | .ok d => .ok d

end

/-- `fd.__getnewargs__()` for an exact frozendict `fd`, for an honest key protocol and a
well-formed `fd`: a failed allocation of the new dict is the result; otherwise the result is a new
plain dict (not frozen, the new object's address) holding exactly `fd`'s pairs in `fd`'s order, or
`MemoryError` when the table cannot grow. So `frozendict(*fd.__getnewargs__())` has `fd`'s items.
Source: the pickle protocol (`object.__getnewargs__`: "the arguments passed to `__new__` upon
unpickling"); the comment at :8305 ("convert 'op' frozendict to a dict"); checked on 3.15.2:
`frozendict({2: 3, 1: 4}).__getnewargs__()` is `({2: 3, 1: 4},)`. -/
def GetnewargsSpec : Prop :=
  ∀ (K V : Type) [DecidableEq K] (P : Proto K (PyDict K V)) (hf : K → Int) (eqv : K → K → Bool),
    Honest P hf eqv → ∀ (fd : PyDict K V), DictInv hf eqv P.isStr fd →
      (∀ e, frozendictGetnewargs P (.error e) (.exact fd) = .error e) ∧
      (∀ id, id ≠ fd.ident →
        frozendictGetnewargs P (.ok id) (.exact fd) = .error memoryError ∨
        ∃ d, frozendictGetnewargs P (.ok id) (.exact fd) = .ok d ∧ d.frozen = false ∧
          d.ident = id ∧ DictInv hf eqv P.isStr d ∧ dictAssoc d = dictAssoc fd)

theorem getnewargsSpec_proven : GetnewargsSpec := by
  intro K V _ P hf eqv H fd hfd
  refine ⟨fun e => rfl, fun id hid => ?_⟩
  let mp : PyDict K V := { ident := id, used := 0, body := .combined emptyKeys }
  have hmp : DictInv hf eqv P.isStr mp := dictInv_new hf eqv P.isStr id 1
  have hne : fd.ident ≠ mp.ident := Ne.symm hid
  have hrun : frozendictGetnewargs P (.ok id) (.exact fd) =
      match dictDictMerge P fd 1 mp with
      | (.ok (), d') => .ok d'
      | (.error e, _) => .error e := by
    have hv : dictVectorcall315 P (.ok id) [.exact fd] [] = runOn (dictDictMerge P fd 1 >>= fun _ =>
        kwLoop (dictSetItemChecked P true) []) mp := rfl
    simp only [frozendictGetnewargs, hv, runOn, M.bind_run, kwLoop]
    rcases dictDictMerge P fd 1 mp with ⟨r, s⟩
    cases r <;> rfl
  have hidf := dictDictMerge_idf (P := P) (fun a b s => by rw [H.eq_ok]) fd 1 mp
  obtain ⟨ko, hob, wo, _⟩ := hfd.wf
  have hall : assocUpdateFrom eqv [] (dictItems fd) = dictAssoc fd := by
    rw [assocUpdate_nil_items fd ko hob wo]
    simp [dictAssoc, hob]
  have hmp0 : dictAssoc mp = [] := by simp [mp, dictAssoc, Keys.items, liveEntries, emptyKeys]
  rcases dictDictMerge_spec H mp fd hmp hfd hne with ⟨t, h3, _⟩ | ⟨d', h3, h4, h5⟩
  · left
    rw [hrun, h3]
  · right
    rw [h3] at hidf
    refine ⟨d', by rw [hrun, h3], ?_, ?_, h4, ?_⟩
    · exact congrArg Prod.snd hidf
    · exact congrArg Prod.fst hidf
    · rw [h5, hmp0, hall]

end PyLean.DictSet
