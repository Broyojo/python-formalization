import PyLean.DictSet.DictProps2
import PyLean.DictSet.Body

/-!
`_PyDict_DelItemIf` and `delitemif_lock_held` (CPython 3.15.2, `Objects/dictobject.c:2981-3034`):
delete `key` if the predicate holds for its value. Python reaches it through
`_weakref._remove_dead_weakref(dct, key)` (`Modules/_weakref.c:58-63`), whose predicate is
`is_dead_weakref`, and `weakref.WeakValueDictionary` calls that when a value dies.
-/

namespace PyLean.DictSet

open PyLean

variable {K V : Type}

section
variable [DecidableEq K] (P : Proto K (PyDict K V))

/-- `delitemif_lock_held` (:2981-3016), with `_PyDict_DelItemIf` (:3023-3034), which only adds the
critical section. `true` is the return value 1 (deleted), `false` 0, an exception -1.
`PyObject_Hash(key)` (:2995-2997) fails as it is: there is no `dict_unhashable_type` here, and no
test for an empty dict. `_Py_dict_lookup` (:2998-3001) may run `__eq__`, which may raise or change
the dict; its failure is the result. No slot or no value (:3002-3004) is 0, not `KeyError`. The
predicate (:3006-3008) is C code: `pred` may fail (-1) or answer, and may in general act on the dict;
when it holds, `delitem_common` (:3010-3013) deletes slot `ix` from the dict as the predicate left
it, and the answer is 1 (:3013); otherwise 0 (:3014-3015). -/
def dictDelItemIf (pred : V → DM K V Bool) (key : K) : DM K V Bool := fun mp0 =>
  let mp := P.hashEff key mp0
  match P.hash key with
  | .error e => (.error e, mp)
  | .ok hash =>
    match dictLookup P key hash mp with
    | (.error e, s) => (.error e, s)
    | (.ok (ix, old), s) =>
      if ix == DKIX_EMPTY then (.ok false, s)
      else
        match old with
        | none => (.ok false, s)
        | some v =>
          match pred v s with
          | (.error e, s1) => (.error e, s1)
          | (.ok false, s1) => (.ok false, s1)
          | (.ok true, s1) =>
            match delitemCommon hash ix.toNat s1 with
            | (.error e, s2) => (.error e, s2)
            | (.ok _, s2) => (.ok true, s2)

end

/-- `delitemif_lock_held` branch by branch, for every key protocol (a `__hash__` and an `__eq__`
that raise or change the dict included) and every predicate; `d1` is the dict as `__hash__` left it.
A failing hash is the result exactly as raised, not reworded by `dict_unhashable_type` (so
`_weakref._remove_dead_weakref({}, [])` raises `TypeError("unhashable type: 'list'")`, where
`del d[[]]` says "cannot use 'list' as a dict key"). A failing lookup is the result in the state it
left. No slot, or a slot with no value, answers 0 with nothing deleted: no `KeyError`. With a value,
the predicate runs on the state the lookup left: its failure is the result, `false` answers 0, and
`true` hands slot `ix` to `delitem_common` on the state the predicate left, answering 1. -/
def DelItemIfBody : Prop :=
  ∀ (K V : Type) [DecidableEq K] (P : Proto K (PyDict K V)) (pred : V → DM K V Bool) (key : K)
    (d : PyDict K V),
    let d1 := P.hashEff key d
    (∀ e, P.hash key = .error e → dictDelItemIf P pred key d = (.error e, d1)) ∧
    (∀ h, P.hash key = .ok h →
      (∀ e s, dictLookup P key h d1 = (.error e, s) → dictDelItemIf P pred key d = (.error e, s)) ∧
      (∀ ix old s, dictLookup P key h d1 = (.ok (ix, old), s) → (ix = DKIX_EMPTY ∨ old = none) →
        dictDelItemIf P pred key d = (.ok false, s)) ∧
      (∀ ix v s, dictLookup P key h d1 = (.ok (ix, some v), s) → ix ≠ DKIX_EMPTY →
        (∀ e s1, pred v s = (.error e, s1) → dictDelItemIf P pred key d = (.error e, s1)) ∧
        (∀ s1, pred v s = (.ok false, s1) → dictDelItemIf P pred key d = (.ok false, s1)) ∧
        (∀ s1, pred v s = (.ok true, s1) →
          dictDelItemIf P pred key d =
            match delitemCommon h ix.toNat s1 with
            | (.error e, s2) => (.error e, s2)
            | (.ok _, s2) => (.ok true, s2))))

theorem delItemIfBody_proven : DelItemIfBody := by
  intro K V _ P pred key d
  refine ⟨fun e he => by simp [dictDelItemIf, he], fun h hh => ⟨fun e s hl => ?_,
    fun ix old s hl hc => ?_, fun ix v s hl hne => ⟨fun e s1 hp => ?_, fun s1 hp => ?_,
    fun s1 hp => ?_⟩⟩⟩
  · simp [dictDelItemIf, hh, hl]
  · rcases hc with rfl | rfl
    · simp [dictDelItemIf, hh, hl]
    · by_cases hix : ix = DKIX_EMPTY
      · simp [dictDelItemIf, hh, hl, hix]
      · have e1 : (ix == DKIX_EMPTY) = false := by simpa using hix
        simp [dictDelItemIf, hh, hl, e1]
  · have e1 : (ix == DKIX_EMPTY) = false := by simpa using hne
    simp [dictDelItemIf, hh, hl, e1, hp]
  · have e1 : (ix == DKIX_EMPTY) = false := by simpa using hne
    simp [dictDelItemIf, hh, hl, e1, hp]
  · have e1 : (ix == DKIX_EMPTY) = false := by simpa using hne
    simp only [dictDelItemIf, hh, hl, e1, hp, Bool.false_eq_true, if_false]

/-- What `delitemif_lock_held` does to a well-formed dict, for an honest key protocol and a
predicate `p` that only answers (as `is_dead_weakref` does: it reads the value and calls no Python
code): an absent key answers 0 and leaves the dict as it was; a present key whose value fails `p`
answers 0 and leaves it; one whose value passes is deleted, as `del d[key]` would, answering 1. So
`_weakref._remove_dead_weakref(d, key)` deletes `key` exactly when its value is a dead weak
reference, and is silent when `key` is missing. Checked on 3.15.2: with `d = {1: dead, 2: live,
3: 7}`, the call on 1 removes it, on 2 and on 9 changes nothing, on 3 raises `TypeError('not a
weakref')` with `d` unchanged; it works on a dict subclass and refuses a frozendict at the argument
check. -/
def DelItemIfRefines : Prop :=
  ∀ (K V : Type) [DecidableEq K] (P : Proto K (PyDict K V)) (hf : K → Int) (eqv : K → K → Bool),
    Honest P hf eqv → ∀ (d : PyDict K V), DictInv hf eqv P.isStr d →
    ∀ (pred : V → DM K V Bool) (p : V → Bool), (∀ v s, pred v s = (.ok (p v), s)) → ∀ key,
      (assocGet eqv (dictAssoc d) key = none → dictDelItemIf P pred key d = (.ok false, d)) ∧
      (∀ v, assocGet eqv (dictAssoc d) key = some v → p v = false →
        dictDelItemIf P pred key d = (.ok false, d)) ∧
      (∀ v, assocGet eqv (dictAssoc d) key = some v → p v = true →
        ∃ d', dictDelItemIf P pred key d = (.ok true, d') ∧ DictInv hf eqv P.isStr d' ∧
          dictAssoc d' = assocDel eqv (dictAssoc d) key)

theorem delItemIfRefines_proven : DelItemIfRefines := by
  intro K V _ P hf eqv H d hd pred p hp key
  obtain ⟨k, hb, w, hu⟩ := hd.wf
  have ha : dictAssoc d = k.items := by simp [dictAssoc, hb]
  obtain ⟨ix0, hl0, _, _⟩ := lookup_assoc H d hd key
  have hq := H.hash_quiet key d
  rcases dichotomy (eqv := eqv) k key with ⟨ix, e, h1, h2⟩ | hno
  · have hl := lookup_found H d k hb w key ix e h1 h2
    have hget : assocGet eqv (dictAssoc d) key = some e.value := by
      rw [hl] at hl0
      simp only [Prod.mk.injEq, Except.ok.injEq] at hl0
      exact hl0.1.2.symm
    have hne : ((ix : Int) == DKIX_EMPTY) = false := by simp [DKIX_EMPTY]
    have hhash : e.hash = hf key := (w.hashes ix e h1).trans (H.hash_cons _ _ h2)
    refine ⟨fun h => by rw [hget] at h; simp at h, fun v hv hpv => ?_, fun v hv hpv => ?_⟩
    · rw [hget] at hv
      cases hv
      simp only [dictDelItemIf, hq, H.hash_ok, hl, hne, Bool.false_eq_true, if_false, hp, hpv]
    · rw [hget] at hv
      cases hv
      obtain ⟨d', hd1, hd2, hd3⟩ := delitemCommon_spec H d k hb w hu key ix e h1 h2
      refine ⟨d', ?_, hd2, by rw [hd3, ha]⟩
      simp only [dictDelItemIf, hq, H.hash_ok, hl, hne, Bool.false_eq_true, if_false, hp, hpv,
        Int.toNat_natCast]
      rw [← hhash, hd1]
  · have hl := lookup_missing H d k hb w key hno
    have hget : assocGet eqv (dictAssoc d) key = none := by
      rw [hl] at hl0
      simp only [Prod.mk.injEq, Except.ok.injEq] at hl0
      exact hl0.1.2.symm
    refine ⟨fun _ => ?_, fun v hv _ => by rw [hget] at hv; simp at hv,
      fun v hv _ => by rw [hget] at hv; simp at hv⟩
    simp [dictDelItemIf, hq, H.hash_ok, hl]

end PyLean.DictSet
