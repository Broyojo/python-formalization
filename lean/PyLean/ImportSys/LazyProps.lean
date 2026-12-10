import PyLean.ImportSys.Lazy

/-!
Properties of `_LazyModule` and `LazyLoader` (`ImportSys/Lazy.lean`).
-/

namespace PyLean.ImportSys.Lazy

open PyLean.ImportSys

variable {σ : Type}

/-! ### Dict lemmas -/

theorem lookup_cons (k a : String) (b : Nat) (rest : List (String × Nat)) :
    ((a, b) :: rest).lookup k = if k = a then some b else rest.lookup k := by
  by_cases h : k = a
  · subst h; simp [List.lookup]
  · have : (k == a) = false := by simpa using h
    simp [List.lookup, this, h]

theorem lookup_dictSet (k k' : String) (v : Nat) :
    ∀ d : List (String × Nat), (dictSet k v d).lookup k' = if k' = k then some v else d.lookup k'
  | [] => by simp [dictSet, lookup_cons]
  | (a, b) :: rest => by
    simp only [dictSet]
    by_cases h : a = k
    · subst h; simp only [if_true, lookup_cons]
      by_cases h' : k' = a <;> simp [h']
    · simp only [h, if_false, lookup_cons, lookup_dictSet k k' v rest]
      by_cases h1 : k' = a
      · subst h1; simp [h]
      · simp [h1]

theorem lookup_dictUpdate_none (k : String) :
    ∀ (u d : List (String × Nat)), u.lookup k = none → (dictUpdate d u).lookup k = d.lookup k
  | [], d, _ => rfl
  | (a, b) :: rest, d, h => by
    rw [lookup_cons] at h
    by_cases hk : k = a
    · simp [hk] at h
    · simp only [hk, if_false] at h
      show (dictUpdate (dictSet a b d) rest).lookup k = _
      rw [lookup_dictUpdate_none k rest _ h, lookup_dictSet]
      simp [hk]

theorem lookup_none_of_not_mem (k : String) :
    ∀ (u : List (String × Nat)), k ∉ u.map Prod.fst → u.lookup k = none
  | [], _ => rfl
  | (a, b) :: rest, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [lookup_cons, if_neg h.1]
    exact lookup_none_of_not_mem k rest h.2

theorem lookup_dictUpdate_some (k : String) (v : Nat) :
    ∀ (u d : List (String × Nat)), (u.map Prod.fst).Nodup → u.lookup k = some v →
      (dictUpdate d u).lookup k = some v
  | [], _, _, h => by simp [List.lookup] at h
  | (a, b) :: rest, d, hn, h => by
    simp only [List.map_cons, List.nodup_cons] at hn
    show (dictUpdate (dictSet a b d) rest).lookup k = _
    rw [lookup_cons] at h
    by_cases hk : k = a
    · subst hk
      simp only [if_true, Option.some.injEq] at h
      subst h
      rw [lookup_dictUpdate_none k rest _ (lookup_none_of_not_mem k rest hn.1), lookup_dictSet]
      simp
    · simp only [hk, if_false] at h
      exact lookup_dictUpdate_some k v rest _ hn.2 h

theorem lookup_filter_some (p : String × Nat → Bool) (k : String) (v : Nat) :
    ∀ (l : List (String × Nat)), l.lookup k = some v → p (k, v) = true →
      (l.filter p).lookup k = some v
  | [], h, _ => by simp [List.lookup] at h
  | (a, b) :: rest, h, hp => by
    rw [lookup_cons] at h
    by_cases hk : k = a
    · subst hk
      simp only [if_true, Option.some.injEq] at h
      subst h
      simp [List.filter, hp, lookup_cons]
    · simp only [hk, if_false] at h
      have ih := lookup_filter_some p k v rest h hp
      simp only [List.filter]
      cases p (a, b) <;> simp [lookup_cons, hk, ih]

theorem lookup_filter_none (p : String × Nat → Bool) (k : String) :
    ∀ (l : List (String × Nat)), (l.map Prod.fst).Nodup →
      (l.lookup k = none ∨ ∃ v, l.lookup k = some v ∧ p (k, v) = false) →
      (l.filter p).lookup k = none
  | [], _, _ => rfl
  | (a, b) :: rest, hn, h => by
    simp only [List.map_cons, List.nodup_cons] at hn
    rw [lookup_cons] at h
    by_cases hk : k = a
    · subst hk
      simp only [if_true] at h
      rcases h with h | ⟨v, hv, hp⟩
      · simp at h
      · simp only [Option.some.injEq] at hv; subst hv
        simp only [List.filter, hp]
        have hm : k ∉ (rest.filter p).map Prod.fst := fun hm =>
          hn.1 ((List.filter_sublist.map Prod.fst).subset hm)
        exact lookup_none_of_not_mem k _ hm
    · simp only [hk, if_false] at h
      have ih := lookup_filter_none p k rest hn.2 h
      simp only [List.filter]
      cases p (a, b) <;> simp [lookup_cons, hk, ih]

theorem attrsUpdated_nodup (now thenD : List (String × Nat)) (hn : (now.map Prod.fst).Nodup) :
    ((attrsUpdated now thenD).map Prod.fst).Nodup :=
  hn.sublist (List.filter_sublist.map Prod.fst)

/-! ### `_LazyModule.__getattribute__` -/

/-- The state the load hands to `getattr(self, attr)` (`:218-222`): `attrs_updated` (from the
dict and snapshot before `exec_module`) written into the dict `exec_module` left, and the class
put back to `loader_state['__class__']` when it is still `_LazyModule`. -/
def afterLoad (st st2 : LzS σ) : LzS σ :=
  let st3 := { st2 with dict := dictUpdate st2.dict (attrsUpdated st.dict st.snap) }
  if st3.cls = lazyCls then { st3 with cls := st3.saved } else st3

/-- `_LazyModule.__getattribute__(self, attr)`, `Lib/importlib/util.py:171-224`, for every
callback behaviour and depth budget. Branches of the body, each with its outcome and the state
it leaves:
* no depth left: `RecursionError` (clause 1);
* `object.__getattribute__(self, '__spec__')` finds no `__spec__` in the dict: `AttributeError`
  (clause 2); `__spec__.loader_state` raising propagates (clause 3); nothing changed;
* `type(self) is not _LazyModule` (`:178`, a direct call): `getattr(self, attr)` through the
  class, no load (clause 4);
* `is_loading` already true (`:185-186`, a re-entrant call from `exec_module`, or any call after
  a load that raised): `loader_state['__class__'].__getattribute__(self, attr)`, no load, nothing
  changed by the body (clause 5);
* otherwise `is_loading` becomes true first (`:187`), and then: `__spec__.name` raising
  (clause 6), `exec_module` raising (clause 7), `original_name in sys.modules` or
  `sys.modules[original_name]` raising (clauses 8-9), a different object there with `repr`
  raising or giving `r` (`ValueError("module object for " + r + " substituted in sys.modules
  during a lazy load")`, clauses 10-11) each leave `is_loading` true and neither restore the
  class nor write `attrs_updated` back (the state is the one `exec_module` left);
* a successful load (`original_name` absent, or `self` there; clause 12): `attrs_updated` is
  written into the dict `exec_module` left, the class put back when still `_LazyModule`
  (`afterLoad`), and the result is `getattr(self, attr)` from there; in that dict an attribute
  whose object was set or replaced before the load keeps that object (clause 13), and one
  unchanged since `exec_module` was set up (or deleted) has whatever `exec_module` left
  (clause 14). The module dict has distinct keys (type invariant). -/
def LazyGetattrRules : Prop :=
  ∀ (σ : Type) (O : LzOps σ) (d : Nat) (attr : String) (st : LzS σ),
    let r := lzGA O (d + 1) attr st
    lzGA O 0 attr st = (st, .error recErr) ∧
    (st.dict.lookup "__spec__" = none → r = (st, .error noSpecErr)) ∧
    ∀ sp, st.dict.lookup "__spec__" = some sp →
      (∀ e, O.lsRead sp st = .error e → r = (st, .error e)) ∧
      (O.lsRead sp st = .ok () →
        (st.cls ≠ lazyCls → r = O.clsGA st.cls attr st) ∧
        (st.cls = lazyCls → st.loading = true → r = O.clsGA st.saved attr st) ∧
        (st.cls = lazyCls → st.loading = false →
          let st1 := { st with loading := true }
          (∀ e, O.specName sp st1 = .error e → r = (st1, .error e)) ∧
          ∀ oname, O.specName sp st1 = .ok oname →
            (∀ st2 e, O.exec sp st1 = (st2, .error e) → r = (st2, .error e)) ∧
            ∀ st2, O.exec sp st1 = (st2, .ok ()) →
              (∀ e, O.smHas oname st2 = .error e → r = (st2, .error e)) ∧
              (O.smHas oname st2 = .ok true → ∀ e, O.smGet oname st2 = .error e →
                r = (st2, .error e)) ∧
              (O.smHas oname st2 = .ok true → ∀ m, O.smGet oname st2 = .ok m → m ≠ O.selfId →
                (∀ e, O.repr oname = .error e → r = (st2, .error e)) ∧
                (∀ s, O.repr oname = .ok s → r = (st2, .error (substErr s)))) ∧
              ((O.smHas oname st2 = .ok false ∨
                  (O.smHas oname st2 = .ok true ∧ O.smGet oname st2 = .ok O.selfId)) →
                r = selfGA O (lzGA O d) attr (afterLoad st st2) ∧
                ((st.dict.map Prod.fst).Nodup →
                  (∀ k v, st.dict.lookup k = some v → st.snap.lookup k ≠ some v →
                    (afterLoad st st2).dict.lookup k = some v) ∧
                  (∀ k, (st.dict.lookup k = none ∨ st.dict.lookup k = st.snap.lookup k) →
                    (afterLoad st st2).dict.lookup k = st2.dict.lookup k)))))

theorem afterLoad_dict (st st2 : LzS σ) :
    (afterLoad st st2).dict = dictUpdate st2.dict (attrsUpdated st.dict st.snap) := by
  unfold afterLoad; dsimp only; split <;> rfl

theorem lzGA_load (O : LzOps σ) (d : Nat) (attr : String) (st : LzS σ) (sp : Nat)
    (hsp : st.dict.lookup "__spec__" = some sp) (hls : O.lsRead sp st = .ok ())
    (hc : st.cls = lazyCls) (hl : st.loading = false) :
    lzGA O (d + 1) attr st = lzLoad O sp (selfGA O (lzGA O d) attr) st := by
  simp only [lzGA, hsp, hls]
  rw [if_neg (by simp [hc]), if_neg (by simp [hl])]

theorem lazyGetattrRules_proven : LazyGetattrRules := by
  intro σ O d attr st
  dsimp only
  refine ⟨rfl, fun h => by simp [lzGA, h], fun sp hsp => ⟨fun e he => ?_, fun hls => ?_⟩⟩
  · simp [lzGA, hsp, he]
  refine ⟨fun hc => ?_, fun hc hl => ?_, fun hc hl => ?_⟩
  · simp [lzGA, hsp, hls, hc, selfGA]
  · simp [lzGA, hsp, hls, hc, hl]
  rw [lzGA_load O d attr st sp hsp hls hc hl]
  refine ⟨fun e he => ?_, fun oname ho => ⟨fun st2 e hx => ?_, fun st2 hx => ?_⟩⟩
  · simp only [lzLoad, he]
  · simp only [lzLoad, ho, hx]
  refine ⟨fun e he => ?_, fun hh e he => ?_, fun hh m hm hne => ⟨fun e he => ?_, fun s hs => ?_⟩,
    fun hok => ⟨?_, fun hn => ⟨fun k v hk hs => ?_, fun k hk => ?_⟩⟩⟩
  · simp only [lzLoad, ho, hx, he]
  · simp only [lzLoad, ho, hx, hh, he]
  · simp only [lzLoad, ho, hx, hh, hm, he]; rw [if_pos hne]
  · simp only [lzLoad, ho, hx, hh, hm, hs]; rw [if_pos hne]
  · rcases hok with hf | ⟨ht, hg⟩
    · simp only [lzLoad, ho, hx, hf]; rfl
    · simp only [lzLoad, ho, hx, ht, hg]; rw [if_neg (fun h => h rfl)]; rfl
  · rw [afterLoad_dict]
    exact lookup_dictUpdate_some k v _ _ (attrsUpdated_nodup _ _ hn)
      (lookup_filter_some _ k v _ hk (by simpa using hs))
  · rw [afterLoad_dict]
    apply lookup_dictUpdate_none
    apply lookup_filter_none _ k _ hn
    rcases hk with hk | hk
    · exact Or.inl hk
    · cases hv : st.dict.lookup k with
      | none => exact Or.inl rfl
      | some v => exact Or.inr ⟨v, rfl, by rw [← hk, hv]; simp⟩

/-! ### `_LazyModule.__delattr__` -/

/-- `_LazyModule.__delattr__(self, attr)`, `Lib/importlib/util.py:226-231`, for every callback
behaviour and depth budget. Branches:
* no depth left: `RecursionError` (clause 1);
* `self.__getattribute__` (`:230`, the lookup, which loads a lazy module) raising propagates
  (clause 2); then the call `(attr)` of the method found, `type(self).__getattribute__`, raising
  propagates (clause 3: e.g. `AttributeError` for an attribute the loaded module lacks);
* `delattr(self, attr)` (`:231`): for a class other than `_LazyModule` it is that class's
  `__delattr__`, whose outcome is the result (clause 4); a class still `_LazyModule` runs
  `_LazyModule.__delattr__` again (clause 5);
* a first `del` on a lazy module whose load succeeds and restores the class: the load, the
  class's `__getattribute__(attr)`, then its `__delattr__(attr)` (clause 6). -/
def LazyDelattrRules : Prop :=
  ∀ (σ : Type) (O : LzOps σ) (d : Nat) (attr : String) (st : LzS σ),
    let r := lzDel O (d + 1) attr st
    lzDel O 0 attr st = (st, .error recErr) ∧
    (∀ st1 e, selfGA O (lzGA O d) "__getattribute__" st = (st1, .error e) → r = (st1, .error e)) ∧
    (∀ st1 m, selfGA O (lzGA O d) "__getattribute__" st = (st1, .ok m) →
      (∀ st2 e, selfGA O (lzGA O d) attr st1 = (st2, .error e) → r = (st2, .error e)) ∧
      (∀ st2 v, selfGA O (lzGA O d) attr st1 = (st2, .ok v) →
        (st2.cls ≠ lazyCls → r = O.clsDel st2.cls attr st2) ∧
        (st2.cls = lazyCls → r = lzDel O d attr st2))) ∧
    (st.cls = lazyCls → ∀ st1 m, lzGA O d "__getattribute__" st = (st1, .ok m) → st1.cls ≠ lazyCls →
      ∀ st2 v, O.clsGA st1.cls attr st1 = (st2, .ok v) → st2.cls ≠ lazyCls →
        r = O.clsDel st2.cls attr st2)

theorem lazyDelattrRules_proven : LazyDelattrRules := by
  intro σ O d attr st
  dsimp only
  refine ⟨rfl, fun st1 e h => by simp [lzDel, h], fun st1 m h => ⟨fun st2 e h2 => ?_,
    fun st2 v h2 => ⟨fun hc => ?_, fun hc => ?_⟩⟩, fun hc st1 m h1 hc1 st2 v h2 hc2 => ?_⟩
  · simp [lzDel, h, h2]
  · simp [lzDel, h, h2, hc]
  · simp [lzDel, h, h2, hc]
  · have e1 : selfGA O (lzGA O d) "__getattribute__" st = (st1, .ok m) := by simp [selfGA, hc, h1]
    have e2 : selfGA O (lzGA O d) attr st1 = (st2, .ok v) := by simp [selfGA, hc1, h2]
    simp [lzDel, e1, e2, hc2]

/-- The claim that `del` on a lazy module ends without `RecursionError` once the recursion budget
is large enough: for every state and callback behaviour some budget suffices. -/
def LazyDelattrNoRecursion : Prop :=
  ∀ (σ : Type) (O : LzOps σ) (attr : String) (st : LzS σ),
    ∃ D, ∀ d, D ≤ d → (lzDel O d attr st).2 ≠ .error recErr

/-- The counterexample: a module still `_LazyModule` with `is_loading` true (during
`exec_module`, or after a load that raised: clauses 7-11 of `LazyGetattrRules`), and an
attribute the original class finds. -/
def stuckOps : LzOps Unit where
  lsRead := fun _ _ => .ok ()
  clsGA := fun _ _ st => (st, .ok 0)
  specName := fun _ _ => .ok 0
  exec := fun _ st => (st, .ok ())
  smHas := fun _ _ => .ok false
  smGet := fun _ _ => .ok 0
  repr := fun _ => .ok ""
  selfId := 0
  clsDel := fun _ _ st => (st, .ok ())

def stuckSt : LzS Unit :=
  { cls := lazyCls, dict := [("__spec__", 1), ("x", 2)], snap := [], saved := 7,
    loading := true, ext := () }

theorem stuck_del (attr : String) : ∀ d, lzDel stuckOps d attr stuckSt = (stuckSt, .error recErr)
  | 0 => rfl
  | 1 => by simp [lzDel, selfGA, stuckSt, lazyCls, lzGA]
  | d + 2 => by
    have h1 : ∀ a, selfGA stuckOps (lzGA stuckOps (d + 1)) a stuckSt = (stuckSt, .ok 0) := by
      intro a; simp [selfGA, stuckSt, lazyCls, lzGA, stuckOps]
    have hc : stuckSt.cls = lazyCls := rfl
    rw [lzDel]
    simp only [h1, hc, if_true]
    exact stuck_del attr (d + 1)

theorem lazyDelattrNoRecursion_refuted : ¬ LazyDelattrNoRecursion := by
  intro h
  obtain ⟨D, hD⟩ := h Unit stuckOps "x" stuckSt
  exact hD D (Nat.le_refl D) (by rw [stuck_del])

/-! ### `LazyLoader` -/

/-- `LazyLoader.__check_eager_loader`, `factory`, `__init__`, `create_module` and `exec_module`
(`Lib/importlib/util.py:239-273`), for every callback behaviour. Branches:
* `__check_eager_loader` (`:240-241`): `hasattr`'s exception propagates, a loader without
  `exec_module` raises `TypeError('loader must define exec_module()')`, otherwise `None`
  (clauses 1-3);
* `factory(loader)` (`:246-247`): the check's outcome first (clause 4); the closure it returns
  calls `loader(*args, **kwargs)`, whose exception propagates, then `cls(...)` of that result,
  whose outcome (the instance, or the check's `TypeError` of `__init__`) is the closure's
  (clause 5);
* `__init__(loader)` (`:250-251`): the check's exception propagates with nothing stored
  (clause 6), else `self.loader = loader` (clause 7);
* `create_module(spec)` (`:254`): `self.loader`'s exception propagates (clause 8), otherwise the
  outcome of that loader's `create_module(spec)` with the same `spec` (clause 9);
* `exec_module(module)` (`:261-273`): each read or store raising stops it there with the stores
  before it kept (clauses 10-18), in the order `self.loader`, `module.__spec__`, `spec.loader =`,
  `self.loader`, `module.__loader__ =`, `module.__dict__.copy()`, `module.__class__`,
  `module.__spec__`, `spec.loader_state =`; the `loader_state` stored is the dict copy, the
  class and `is_loading` False (clause 18), and the last step sets the class to `_LazyModule`
  (clause 19). -/
def LazyLoaderRules : Prop :=
  ∀ (S β γ L A R : Type) (hasExec : PyE Bool) (callLoader : PyE β) (callCls : β → PyE γ)
    (set : S → S × PyE Unit) (s : S) (selfLoader : PyE L) (createOf : L → A → PyE R) (spec : A)
    (LO : LlOps S),
    (∀ e, hasExec = .error e → checkEager hasExec = .error e) ∧
    (hasExec = .ok false → checkEager hasExec = .error (.typeError "loader must define exec_module()")) ∧
    (hasExec = .ok true → checkEager hasExec = .ok ()) ∧
    (∀ e, checkEager hasExec = .error e → factory hasExec callLoader callCls = .error e) ∧
    (checkEager hasExec = .ok () →
      factory hasExec callLoader callCls = .ok (match callLoader with
        | .error e => .error e
        | .ok l => callCls l)) ∧
    (∀ e, checkEager hasExec = .error e → lazyInit hasExec set s = (s, .error e)) ∧
    (checkEager hasExec = .ok () → lazyInit hasExec set s = set s) ∧
    (∀ e, selfLoader = .error e → lazyCreate selfLoader createOf spec = .error e) ∧
    (∀ l, selfLoader = .ok l → lazyCreate selfLoader createOf spec = createOf l spec) ∧
    (∀ e, LO.selfLoader s = .error e → lazyExec LO s = (s, .error e)) ∧
    ∀ l1, LO.selfLoader s = .ok l1 →
    (∀ e, LO.modSpec s = .error e → lazyExec LO s = (s, .error e)) ∧
    ∀ sp1, LO.modSpec s = .ok sp1 →
    (∀ s1 e, LO.setSpecLoader sp1 l1 s = (s1, .error e) → lazyExec LO s = (s1, .error e)) ∧
    ∀ s1, LO.setSpecLoader sp1 l1 s = (s1, .ok ()) →
    (∀ e, LO.selfLoader s1 = .error e → lazyExec LO s = (s1, .error e)) ∧
    ∀ l2, LO.selfLoader s1 = .ok l2 →
    (∀ s2 e, LO.setModLoader l2 s1 = (s2, .error e) → lazyExec LO s = (s2, .error e)) ∧
    ∀ s2, LO.setModLoader l2 s1 = (s2, .ok ()) →
    (∀ e, LO.dictCopy s2 = .error e → lazyExec LO s = (s2, .error e)) ∧
    ∀ dc, LO.dictCopy s2 = .ok dc →
    (∀ e, LO.modClass s2 = .error e → lazyExec LO s = (s2, .error e)) ∧
    ∀ c, LO.modClass s2 = .ok c →
    (∀ e, LO.modSpec s2 = .error e → lazyExec LO s = (s2, .error e)) ∧
    ∀ sp2, LO.modSpec s2 = .ok sp2 →
    (∀ s3 e, LO.setLoaderState sp2 { dict := dc, cls := c, loading := false } s2 = (s3, .error e) →
      lazyExec LO s = (s3, .error e)) ∧
    ∀ s3, LO.setLoaderState sp2 { dict := dc, cls := c, loading := false } s2 = (s3, .ok ()) →
      lazyExec LO s = LO.setClass lazyCls s3

theorem lazyLoaderRules_proven : LazyLoaderRules := by
  intro S β γ L A R hasExec callLoader callCls set s selfLoader createOf spec LO
  refine ⟨fun e h => by simp [checkEager, h, bind, Except.bind],
    fun h => by simp only [checkEager, h, bind, Except.bind]; rfl,
    fun h => by simp only [checkEager, h, bind, Except.bind]; rfl,
    fun e h => by simp [factory, h, bind, Except.bind],
    fun h => ?_,
    fun e h => by simp [lazyInit, h],
    fun h => by simp [lazyInit, h],
    fun e h => by simp [lazyCreate, h, bind, Except.bind],
    fun l h => by simp [lazyCreate, h, bind, Except.bind],
    fun e h => by simp [lazyExec, h], fun l1 h1 => ?_⟩
  · simp only [factory, h, bind, Except.bind, pure, Except.pure]
    cases callLoader <;> rfl
  refine ⟨fun e h => by simp [lazyExec, h1, h], fun sp1 h2 => ?_⟩
  refine ⟨fun s1 e h => by simp [lazyExec, h1, h2, h], fun s1 h3 => ?_⟩
  refine ⟨fun e h => by simp [lazyExec, h1, h2, h3, h], fun l2 h4 => ?_⟩
  refine ⟨fun s2 e h => by simp [lazyExec, h1, h2, h3, h4, h], fun s2 h5 => ?_⟩
  refine ⟨fun e h => by simp [lazyExec, h1, h2, h3, h4, h5, h], fun dc h6 => ?_⟩
  refine ⟨fun e h => by simp [lazyExec, h1, h2, h3, h4, h5, h6, h], fun c h7 => ?_⟩
  refine ⟨fun e h => by simp [lazyExec, h1, h2, h3, h4, h5, h6, h7, h], fun sp2 h8 => ?_⟩
  refine ⟨fun s3 e h => by simp [lazyExec, h1, h2, h3, h4, h5, h6, h7, h8, h], fun s3 h9 => ?_⟩
  simp [lazyExec, h1, h2, h3, h4, h5, h6, h7, h8, h9]

end PyLean.ImportSys.Lazy
