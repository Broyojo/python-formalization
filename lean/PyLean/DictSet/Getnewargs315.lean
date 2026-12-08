import PyLean.DictSet.Ctor315
import PyLean.DictSet.Copy315

/-!
`frozendict.__getnewargs__` (CPython 3.15.2, `frozendict_getnewargs`, `Objects/dictobject.c:8302-8311`):
`dict(self)` packed in a 1-tuple, which pickle and `copy` pass back to `frozendict.__new__` (or the
subclass's `__new__`). `self` is any frozendict, an instance of a subclass included.
-/

namespace PyLean.DictSet

open PyLean

variable {K V : Type}

/-- `self` of `frozendict.__getnewargs__` as `dict(self)` (`dict_update_arg`, :3990-4005) sees it.
An exact frozendict passes `PyAnyDict_CheckExact` (:3993) and is merged from its table. An instance
of a subclass does not: its `keys` attribute is looked up (`hasKeys`, `PyObject_HasAttrWithError`,
Python code when the subclass overrides attribute access; :3996-3999); with one, `dict_merge` reads
its table when the subclass leaves `tp_iter == dict_iter` (`iterIsDict`, :4268), and otherwise
`keys()` and `self[key]` (:4282-4341); without one, `self` is iterated as pairs (`seq2`, :4004). -/
inductive FdSelf (K V : Type) where
  | exact (fd : PyDict K V)
  | sub (fd : PyDict K V) (hasKeys : DM K V Bool) (iterIsDict : Bool)
      (keys : DM K V (ReIter (PyDict K V) K)) (getitem : K → DM K V V)
      (seq2 : ReIter (PyDict K V) (Seq2Item K V))

/-- The argument `dict_update_arg` receives. -/
def FdSelf.arg : FdSelf K V → UpdateArg K V
  | .exact fd => .exact fd
  | .sub fd hasKeys iterIsDict keys getitem seq2 =>
    .other hasKeys (MergeObj.route ⟨true, iterIsDict, fd, keys, getitem⟩) seq2

section
variable [DecidableEq K] (P : Proto K (PyDict K V))

/-- `frozendict_getnewargs` (:8302-8311): `PyObject_CallOneArg((PyObject*)&PyDict_Type, op)`, which
is `dict_vectorcall` with the one positional argument `op` and no keywords, its failure the result
(:8306-8309); then `Py_BuildValue("(N)", arg)` (:8310), the 1-tuple holding the new dict, whose
allocation `pack` may fail (the `N` reference is then dropped). The tuple is the list of its items. -/
def frozendictGetnewargs (alloc : Py Nat) (pack : Py Unit) (op : FdSelf K V) :
    Py (List (PyDict K V)) :=
  match dictVectorcall315 P alloc [op.arg] [] with
  | .error e => .error e
  | .ok d =>
    match pack with
    | .error e => .error e
    | .ok () => .ok [d]

end

/-- The 1-tuple `Py_BuildValue("(N)", d)`, or its allocation failure. -/
def packOne (pack : Py Unit) (d : PyDict K V) : Py (List (PyDict K V)) :=
  match pack with
  | .error e => .error e
  | .ok () => .ok [d]

/-- `fd.__getnewargs__()` for an honest key protocol and a well-formed frozendict `fd`, exact or an
instance of a subclass, and every allocation of the new dict and of the tuple:
* a failed allocation of the new dict is the result, whatever `self` is;
* for an exact frozendict, and for a subclass that keeps `__iter__` and has `keys` (whatever its
  `keys()` and `__getitem__` do, which this route never calls), the result is `MemoryError` (the
  table cannot grow) or the 1-tuple of a new plain dict (not frozen, the new object's address)
  holding exactly `fd`'s pairs in `fd`'s order, the tuple's allocation failure being the result;
* for a subclass, a failing lookup of `keys` is the result;
* for a subclass that overrides `__iter__`, a raising `keys()` is the result, and a `keys()` that
  answers the list `ks` with `self[k]` answering `vs` gives, unless `MemoryError`, the 1-tuple of a
  new plain dict holding `ks` with `vs` stored in that order (a later equal key overwrites).
So `frozendict(*fd.__getnewargs__())` and pickling/`copy` rebuild `fd`'s items. Source: the pickle
protocol (`object.__getnewargs__`: "the arguments passed to `__new__` upon unpickling"); the
comment at :8305 ("convert 'op' frozendict to a dict"); checked on 3.15.2:
`frozendict({2: 3, 1: 4}).__getnewargs__()` is `({2: 3, 1: 4},)`, and for `class F(frozendict)`,
`F({2: 3, 1: 4}).__getnewargs__()` is `({2: 3, 1: 4},)` and `pickle`/`copy.copy`/`copy.deepcopy`
give back an `F` with the same items (protocols 2 to 5); a subclass overriding `keys()` and
`__getitem__` only gets its table, one overriding `__iter__` too gets `keys()`/`self[k]`, and a
raising `keys()` or `__getattribute__('keys')` propagates. -/
def GetnewargsSpec : Prop :=
  ∀ (K V : Type) [DecidableEq K] (P : Proto K (PyDict K V)) (hf : K → Int) (eqv : K → K → Bool),
    Honest P hf eqv → ∀ (fd : PyDict K V), DictInv hf eqv P.isStr fd →
      (∀ e pack (op : FdSelf K V), frozendictGetnewargs P (.error e) pack op = .error e) ∧
      (∀ id, id ≠ fd.ident → ∀ (op : FdSelf K V),
        (op = .exact fd ∨ ∃ hasKeys keys getitem seq2, (∀ s, hasKeys s = (.ok true, s)) ∧
          op = .sub fd hasKeys true keys getitem seq2) →
        (∀ pack, frozendictGetnewargs P (.ok id) pack op = .error memoryError) ∨
        ∃ d, (∀ pack, frozendictGetnewargs P (.ok id) pack op = packOne pack d) ∧ d.frozen = false ∧
          d.ident = id ∧ DictInv hf eqv P.isStr d ∧ dictAssoc d = dictAssoc fd) ∧
      (∀ id pack hasKeys itd keys getitem seq2 e s, hasKeys { ident := id } = (.error e, s) →
        frozendictGetnewargs P (.ok id) pack (.sub fd hasKeys itd keys getitem seq2) = .error e) ∧
      (∀ id pack hasKeys keys getitem seq2 e s, (∀ s, hasKeys s = (.ok true, s)) →
        keys { ident := id } = (.error e, s) →
        frozendictGetnewargs P (.ok id) pack (.sub fd hasKeys false keys getitem seq2) = .error e) ∧
      (∀ id hasKeys keys getitem seq2 (ks : List K) (vs : List V), (∀ s, hasKeys s = (.ok true, s)) →
        (∀ s, keys s = (.ok (ReIter.ofKeys ks), s)) → ks.length = vs.length →
        (∀ p ∈ ks.zip vs, ∀ s, getitem p.1 s = (.ok p.2, s)) →
        (∀ pack, frozendictGetnewargs P (.ok id) pack (.sub fd hasKeys false keys getitem seq2) =
          .error memoryError) ∨
        ∃ d, (∀ pack, frozendictGetnewargs P (.ok id) pack (.sub fd hasKeys false keys getitem seq2) =
          packOne pack d) ∧ d.frozen = false ∧ d.ident = id ∧ DictInv hf eqv P.isStr d ∧
          dictAssoc d = (ks.zip vs).foldl (fun l p => assocSet eqv l p.1 p.2) [])

section Proofs
variable [DecidableEq K] {P : Proto K (PyDict K V)} {hf : K → Int} {eqv : K → K → Bool}

/-- `frozendictGetnewargs` once the new dict exists: the update run on it, then the tuple. -/
theorem gna_run (id : Nat) (pack : Py Unit) (op : FdSelf K V) :
    frozendictGetnewargs P (.ok id) pack op =
      match dictUpdateArg P op.arg ({ ident := id } : PyDict K V) with
      | (.ok (), d) => packOne pack d
      | (.error e, _) => .error e := by
  have hv : dictVectorcall315 P (.ok id) [op.arg] [] = runOn (dictUpdateArg P op.arg >>= fun _ =>
      kwLoop (dictSetItemChecked P true) []) ({ ident := id } : PyDict K V) := rfl
  simp only [frozendictGetnewargs, hv, runOn, M.bind_run, kwLoop]
  rcases dictUpdateArg P op.arg ({ ident := id } : PyDict K V) with ⟨r, s⟩
  cases r <;> rfl

theorem dictSetItem_idf (H : Honest P hf eqv) (key : K) (value : V) (mp : PyDict K V) :
    idf (dictSetItem P key value mp).2 = idf mp := by
  simp only [dictSetItem, H.hash_ok, H.hash_quiet]
  split
  · rfl
  · exact insertDict_idf (fun a b s => by rw [H.eq_ok]) _ _ _ _

theorem mergeGeneric_idf (H : Honest P hf eqv) (getitem : K → DM K V V) :
    ∀ (ks : List K) (vs : List V) (d : PyDict K V), ks.length = vs.length →
      (∀ p ∈ ks.zip vs, ∀ s, getitem p.1 s = (.ok p.2, s)) →
      idf (mergeGenericLoop P getitem 1 (ReIter.ofKeys ks).steps d).2 = idf d := by
  intro ks
  induction ks with
  | nil => intro vs d _ _; rfl
  | cons key rest ih =>
    intro vs d hl hg
    cases vs with
    | nil => simp at hl
    | cons v vrest =>
      have hg0 : ∀ s, getitem key s = (.ok v, s) := hg (key, v) (by simp)
      have hunf : mergeGenericLoop P getitem 1 (ReIter.ofKeys (key :: rest)).steps d =
          (dictSetItem P key v >>= fun _ =>
            mergeGenericLoop P getitem 1 (ReIter.ofKeys rest).steps) d := by
        simp only [ReIter.ofKeys, List.map_cons, mergeGenericLoop, bne_self_eq_false,
          Bool.false_eq_true, if_false]
        simp [M.bind_run, M.pure_run, hg0]
      have hid := dictSetItem_idf H key v d
      rw [hunf, M.bind_run]
      rcases h : dictSetItem P key v d with ⟨r, d1⟩
      rw [h] at hid
      cases r with
      | error e => exact hid
      | ok u =>
        exact (ih vrest d1 (by simpa using hl) (fun p hp => hg p (by simp [hp]))).trans hid

theorem getnewargsSpec_proven : GetnewargsSpec := by
  intro K V _ P hf eqv H fd hfd
  have hmp : ∀ id, DictInv hf eqv P.isStr ({ ident := id } : PyDict K V) :=
    fun id => dictInv_new hf eqv P.isStr id 1
  have hmp0 : ∀ id, dictAssoc ({ ident := id } : PyDict K V) = [] := fun id => by
    simp [dictAssoc, Keys.items, liveEntries, emptyKeys]
  refine ⟨fun e pack op => rfl, fun id hid op hop => ?_, fun id pack hk itd keys gi seq2 e s h => ?_,
    fun id pack hk keys gi seq2 e s hk1 h => ?_, fun id hk keys gi seq2 ks vs hk1 hkeys hl hg => ?_⟩
  · -- the table route: `dict_dict_merge` from `fd`
    have hroute : dictUpdateArg P op.arg ({ ident := id } : PyDict K V) =
        dictDictMerge P fd 1 { ident := id } := by
      rcases hop with rfl | ⟨hk, keys, gi, seq2, hk1, rfl⟩
      · rfl
      · simp only [FdSelf.arg, dictUpdateArg, MergeObj.route, Bool.and_self, if_true, M.bind_run,
          hk1, dictMerge]
    have hne : fd.ident ≠ ({ ident := id } : PyDict K V).ident := Ne.symm hid
    have hidf := dictDictMerge_idf (P := P) (fun a b s => by rw [H.eq_ok]) fd 1 { ident := id }
    obtain ⟨ko, hob, wo, _⟩ := hfd.wf
    have hall : assocUpdateFrom eqv [] (dictItems fd) = dictAssoc fd := by
      rw [assocUpdate_nil_items fd ko hob wo]
      simp [dictAssoc, hob]
    rcases dictDictMerge_spec H { ident := id } fd (hmp id) hfd hne with ⟨t, h3, _⟩ | ⟨d', h3, h4, h5⟩
    · left
      intro pack
      rw [gna_run, hroute, h3]
    · right
      rw [h3] at hidf
      refine ⟨d', fun pack => by rw [gna_run, hroute, h3], ?_, ?_, h4, ?_⟩
      · exact congrArg Prod.snd hidf
      · exact congrArg Prod.fst hidf
      · rw [h5, hmp0, hall]
  · rw [gna_run]
    simp only [FdSelf.arg, dictUpdateArg, M.bind_run, h]
  · rw [gna_run]
    simp only [FdSelf.arg, dictUpdateArg, MergeObj.route, Bool.and_false, Bool.false_eq_true,
      if_false, M.bind_run, hk1, if_true, dictMerge, h]
  · have hroute : dictUpdateArg P (FdSelf.sub fd hk false keys gi seq2).arg
        ({ ident := id } : PyDict K V) =
        mergeGenericLoop P gi 1 (ReIter.ofKeys ks).steps { ident := id } := by
      simp only [FdSelf.arg, dictUpdateArg, MergeObj.route, Bool.and_false, Bool.false_eq_true,
        if_false, M.bind_run, hk1, if_true, dictMerge, hkeys, ReIter.ofKeys]
      rfl
    have hidf := mergeGeneric_idf H gi ks vs { ident := id } hl hg
    rcases mergeGeneric_spec H gi ks vs { ident := id } (hmp id) hl hg with ⟨s, h3, _⟩ |
      ⟨d', h3, h4, h5⟩
    · left
      intro pack
      rw [gna_run, hroute, h3]
    · right
      rw [h3] at hidf
      refine ⟨d', fun pack => by rw [gna_run, hroute, h3], ?_, ?_, h4, ?_⟩
      · exact congrArg Prod.snd hidf
      · exact congrArg Prod.fst hidf
      · rw [h5, hmp0]

end Proofs

end PyLean.DictSet
