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
  `keys()` and `__getitem__` do, which this route never calls), the result is `MemoryError` only
  when a table of at most `len(fd)` items would need `2 ** 64` slots (`TooBig`, `dictresize`'s
  refusal, or the presize of `dict_dict_merge` asking for that many), and otherwise the 1-tuple of a new plain dict (not frozen, the new object's address)
  holding exactly `fd`'s pairs in `fd`'s order, the tuple's allocation failure being the result;
* for a subclass, a failing lookup of `keys` is the result;
* for a subclass that overrides `__iter__`, a raising `keys()` is the result, and a `keys()` that
  answers the list `ks` with `self[k]` answering `vs` gives `MemoryError` only when a table of at
  most `len(ks)` items is `TooBig`, and otherwise the 1-tuple of a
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
        ((∃ n, n ≤ fd.used ∧ (TooBig n ∨ 64 ≤ estimateLog2Keysize n)) ∧
          ∀ pack, frozendictGetnewargs P (.ok id) pack op = .error memoryError) ∨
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
        ((∃ n, n ≤ ks.length ∧ TooBig n) ∧
          ∀ pack, frozendictGetnewargs P (.ok id) pack (.sub fd hasKeys false keys getitem seq2) =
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

/-- A well-formed dict's list has `used` pairs. -/
theorem dictInv_assoc_length {isStr : K → Bool} {d : PyDict K V} (hd : DictInv hf eqv isStr d) :
    (dictAssoc d).length = d.used := by
  obtain ⟨k, hb, _, hu⟩ := hd.wf
  simp [dictAssoc, hb, Keys.items, hu]

omit [DecidableEq K] in
theorem assocSet_length_le (l : List (K × V)) (key : K) (v : V) :
    (assocSet eqv l key v).length ≤ l.length + 1 := by
  unfold assocSet
  split <;> simp

/-- Where `mergeLoop` fails, the table it failed on holds at most the target's items plus one per
pair of the source. -/
theorem mergeLoop_err_used (H : Honest P hf eqv) :
    ∀ (es : List (K × V × Int)) (d : PyDict K V), DictInv hf eqv P.isStr d →
      (∀ e ∈ es, e.2.2 = hf e.1) → ∀ e s, mergeLoop P 1 es d = (.error e, s) →
      s.used ≤ d.used + es.length := by
  intro es
  induction es with
  | nil =>
    intro d _ _ e s h
    simp [mergeLoop] at h
  | cons x rest ih =>
    intro d hd hh e s h
    obtain ⟨key, v, hx⟩ := x
    have hh0 : hx = hf key := hh (key, v, hx) (by simp)
    subst hh0
    have hrest : ∀ e ∈ rest, e.2.2 = hf e.1 := fun e he => hh e (by simp [he])
    have hunf : mergeLoop P 1 ((key, v, hf key) :: rest) d =
        (insertDict P key (hf key) v >>= fun _ => mergeLoop P 1 rest) d := by
      simp only [mergeLoop, mergeStep]
      rfl
    rcases insertDict_inv H d hd key v with ⟨_, h1⟩ | ⟨d1, h1, h2, h3⟩
    · rw [hunf, M.bind_err h1] at h
      cases h
      simp
    · rw [hunf, M.bind_ok h1] at h
      have hi := ih d1 h2 hrest e s h
      have hl := dictInv_assoc_length h2
      rw [h3] at hl
      have hs := assocSet_length_le (eqv := eqv) (dictAssoc d) key v
      rw [dictInv_assoc_length hd, hl] at hs
      simp only [List.length_cons]
      omega

/-- `mergeLive` on a source no callback touches, failing: the same bound. -/
theorem mergeLive_err_used (H : Honest P hf eqv) (other : PyDict K V) (ok : Keys K V)
    (hob : other.body = .combined ok) (huo : other.used = (liveEntries ok).length)
    (hh : ∀ e ∈ dictItems other, e.2.2 = hf e.1) (d : PyDict K V) (hd : DictInv hf eqv P.isStr d)
    (e : PyExc) (s : PyDict K V)
    (h : mergeLive P 1 other.used (mergeFuel other) 0 { d with peer := some other.toPeer } =
      (.error e, s)) : s.used ≤ d.used + other.used := by
  rw [mergeLive_items (fun a b s => by rw [H.eq_ok]) 1 other ok hob] at h
  have hb := mergeLoop_err_used H (dictItems other) _ (dictInv_peer d hd _) hh e s h
  have hlen : (dictItems other).length = other.used := by
    rw [dictItems_spec other ok hob, huo]
    simp
  rw [hlen] at hb
  exact hb

/-- `mergeRest` failing: the table it failed on holds at most both dicts' items. -/
theorem mergeRest_err_used (H : Honest P hf eqv) (mp other : PyDict K V) (ok : Keys K V)
    (hob : other.body = .combined ok) (huo : other.used = (liveEntries ok).length)
    (hd : DictInv hf eqv P.isStr mp) (hh : ∀ e ∈ dictItems other, e.2.2 = hf e.1)
    (e : PyExc) (s : PyDict K V) (h : mergeRest P other 1 mp = (.error e, s)) :
    s.used ≤ mp.used + other.used := by
  obtain ⟨k, hb, w, hu⟩ := hd.wf
  simp only [mergeRest] at h
  by_cases hr : usableFraction (2 ^ mp.body.log2Size) < other.used
  · rw [if_pos hr] at h
    by_cases hlt : estimateLog2Keysize (mp.used + other.used) < 64
    · have hroom : mp.used ≤ usableFraction (2 ^ estimateLog2Keysize (mp.used + other.used)) := by
        have := estimateRoom_proven (mp.used + other.used)
        omega
      obtain ⟨k', h1, h2, h3, _⟩ :=
        dictResize_spec H mp k hb w hu _ hlt hroom other.body.isUnicode
      rw [h1] at h
      let d1 : PyDict K V := { mp with nextId := mp.nextId + 1, body := .combined k' }
      have hd1 : DictInv hf eqv P.isStr d1 := ⟨⟨k', rfl, h2, by simp [d1, hu, h3]⟩⟩
      exact mergeLive_err_used H other ok hob huo hh d1 hd1 e s h
    · have hz : dictResize (estimateLog2Keysize (mp.used + other.used)) other.body.isUnicode mp =
          (.error memoryError, mp) := by
        simp only [dictResize]
        rw [if_pos (by omega)]
      rw [hz] at h
      cases h
      omega
  · rw [if_neg hr] at h
    exact mergeLive_err_used H other ok hob huo hh mp hd e s h

/-- `dict_dict_merge` with `override == 1` failing: the table it failed on holds at most both
dicts' items. -/
theorem dictDictMerge_err_used (H : Honest P hf eqv) (mp other : PyDict K V)
    (hd : DictInv hf eqv P.isStr mp) (ho : DictInv hf eqv P.isStr other) (e : PyExc)
    (s : PyDict K V) (h : dictDictMerge P other 1 mp = (.error e, s)) :
    s.used ≤ mp.used + other.used := by
  obtain ⟨ok, hob, wo, huo⟩ := ho.wf
  obtain ⟨k, hb, _, _⟩ := hd.wf
  have hit := dictItems_spec other ok hob
  have hh : ∀ e ∈ dictItems other, e.2.2 = hf e.1 := by
    intro e he
    rw [hit] at he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
    obtain ⟨t, ht⟩ := (mem_live ok x).mp hx
    exact wo.hashes t x ht
  simp only [dictDictMerge] at h
  split at h
  · cases h
  · split at h
    · rw [hb, hob] at h
      simp only at h
      split at h
      · cases h
      · exact mergeRest_err_used H mp other ok hob huo hd hh e s h
    · exact mergeRest_err_used H mp other ok hob huo hd hh e s h

/-- The keys route of `dict_merge` failing: the table it failed on holds at most the target's
items plus one per key. -/
theorem mergeGeneric_err_used (H : Honest P hf eqv) (getitem : K → DM K V V) :
    ∀ (ks : List K) (vs : List V) (d : PyDict K V), DictInv hf eqv P.isStr d →
      ks.length = vs.length → (∀ p ∈ ks.zip vs, ∀ s, getitem p.1 s = (.ok p.2, s)) →
      ∀ e s, mergeGenericLoop P getitem 1 (ReIter.ofKeys ks).steps d = (.error e, s) →
      s.used ≤ d.used + ks.length := by
  intro ks
  induction ks with
  | nil =>
    intro vs d _ _ _ e s h
    simp [ReIter.ofKeys, mergeGenericLoop] at h
  | cons key rest ih =>
    intro vs d hd hl hg e s h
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
      rcases dictSetItem_spec H d hd key v with ⟨_, h1⟩ | ⟨d1, h1, h2, h3⟩
      · rw [hunf, M.bind_err h1] at h
        cases h
        simp
      · rw [hunf, M.bind_ok h1] at h
        have hi := ih vrest d1 h2 (by simpa using hl) (fun p hp => hg p (by simp [hp])) e s h
        have hl1 := dictInv_assoc_length h2
        rw [h3] at hl1
        have hs := assocSet_length_le (eqv := eqv) (dictAssoc d) key v
        rw [dictInv_assoc_length hd, hl1] at hs
        simp only [List.length_cons]
        omega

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
    rcases dictDictMerge_spec H { ident := id } fd (hmp id) hfd hne with ⟨t, h3, hc⟩ | ⟨d', h3, h4, h5⟩
    · left
      have hu0 : ({ ident := id } : PyDict K V).used = 0 := rfl
      have ht := dictDictMerge_err_used H { ident := id } fd (hmp id) hfd _ t h3
      rw [hu0, Nat.zero_add] at ht hc
      refine ⟨?_, fun pack => by rw [gna_run, hroute, h3]⟩
      rcases hc with hc | hc
      · exact ⟨t.used, ht, Or.inl hc⟩
      · exact ⟨fd.used, Nat.le_refl _, Or.inr hc⟩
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
    rcases mergeGeneric_spec H gi ks vs { ident := id } (hmp id) hl hg with ⟨s, h3, hc⟩ |
      ⟨d', h3, h4, h5⟩
    · left
      have ht := mergeGeneric_err_used H gi ks vs { ident := id } (hmp id) hl hg _ s h3
      have hu0 : ({ ident := id } : PyDict K V).used = 0 := rfl
      rw [hu0, Nat.zero_add] at ht
      exact ⟨⟨s.used, ht, hc⟩, fun pack => by rw [gna_run, hroute, h3]⟩
    · right
      rw [h3] at hidf
      refine ⟨d', fun pack => by rw [gna_run, hroute, h3], ?_, ?_, h4, ?_⟩
      · exact congrArg Prod.snd hidf
      · exact congrArg Prod.fst hidf
      · rw [h5, hmp0]

end Proofs

end PyLean.DictSet
