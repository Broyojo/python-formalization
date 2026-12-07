import PyLean.ImportSys.Algebra

/-!
`_load_unlocked` (`Lib/importlib/_bootstrap.py:841-874`): what is left in `sys.modules` and on
the spec when the loader fails or succeeds.
-/

namespace PyLean.ImportSys

theorem lookup_cons_ne {k a : String} {v : Option Nat} {l : List (String × Option Nat)}
    (hk : a ≠ k) : ((a, v) :: l).lookup k = l.lookup k := by
  have hne : (k == a) = false := beq_eq_false_iff_ne.mpr (Ne.symm hk)
  rw [List.lookup, hne]

theorem lookup_cons_eq {k : String} {v : Option Nat} {l : List (String × Option Nat)} :
    ((k, v) :: l).lookup k = some v := by
  rw [List.lookup, beq_self_eq_true]

theorem lookup_delEntry (k : String) (l : List (String × Option Nat)) :
    (delEntry k l).lookup k = none := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rcases p with ⟨a, v⟩
    unfold delEntry at ih ⊢
    by_cases hk : a = k
    · subst hk
      have : (a != a) = false := by simp
      rw [List.filter, this]; exact ih
    · have : (a != k) = true := by simpa using hk
      rw [List.filter, this, lookup_cons_ne hk]; exact ih

theorem lookup_setEntry (k : String) (v : Option Nat) (l : List (String × Option Nat)) :
    (setEntry k v l).lookup k = some v := by
  induction l with
  | nil => exact lookup_cons_eq
  | cons p l ih =>
    rcases p with ⟨a, w⟩
    by_cases hk : a = k
    · subst hk; rw [setEntry, if_pos rfl]; exact lookup_cons_eq
    · rw [setEntry, if_neg hk, lookup_cons_ne hk]; exact ih

theorem setEntry_fresh (k : String) (v : Option Nat) : ∀ l : List (String × Option Nat),
    (∀ p ∈ l, p.1 ≠ k) → setEntry k v l = l ++ [(k, v)]
  | [] => fun _ => rfl
  | (a, w) :: l => fun hl => by
    have ha : a ≠ k := hl (a, w) (by simp)
    simp only [setEntry, ha, if_false, List.cons_append]
    rw [setEntry_fresh k v l (fun p hp => hl p (by simp [hp]))]

theorem delEntry_fresh (k : String) (l : List (String × Option Nat)) :
    ∀ p ∈ delEntry k l, p.1 ≠ k := by
  intro p hp
  simp only [delEntry, List.mem_filter] at hp
  simpa using hp.2

theorem last_setEntry_del (k : String) (v : Option Nat) (l : List (String × Option Nat)) :
    (setEntry k v (delEntry k l)).getLast?.map Prod.fst = some k := by
  rw [setEntry_fresh k v _ (delEntry_fresh k l)]
  simp

/-- What `_load_unlocked`'s body leaves: after an exception there is no `sys.modules` entry for
`spec.name`; after success `sys.modules[spec.name]` is the value returned, as the last entry. -/
def BodyPost (s : Nat) (r : Res (Option Nat)) : Prop :=
  (∀ e, r.val = .error e → r.heap.get? (r.heap.spec s).name = none) ∧
  (∀ v, r.val = .ok v → r.heap.get? (r.heap.spec s).name = some v ∧
    r.heap.modules.getLast?.map Prod.fst = some (r.heap.spec s).name)

theorem loadBody_post (env : Env) (s module : Nat) (h : Heap) : BodyPost s (loadBody env s module h) := by
  simp only [loadBody, specName, bind_assoc', getH_bind, pure_bind, modifyH_bind]
  rw [bind_apply]
  simp only [catchM]
  rcases loadExec env s module { h with modules := setEntry (h.spec s).name (some module) h.modules } with ⟨h4, w4, v4⟩
  cases v4 with
  | error e =>
    dsimp only
    simp only [getH_bind, modifyH_bind, raise_apply]
    refine ⟨fun _ _ => ?_, fun v hv => by simp at hv⟩
    simp [Heap.get?, Heap.spec, lookup_delEntry]
  | ok u =>
    dsimp only
    simp only [getH_bind, sysModulesItem, bind_assoc']
    cases hg : h4.get? (h4.spec s).name with
    | none =>
      simp only [getH_bind, hg, raise_bind, raise_apply]
      exact ⟨fun _ _ => hg, fun v hv => by simp at hv⟩
    | some v =>
      simp only [getH_bind, hg, pure_bind, modifyH_bind, pure_apply]
      refine ⟨fun e he => by simp at he, fun v' hv => ?_⟩
      simp only [Except.ok.injEq] at hv
      subst hv
      exact ⟨lookup_setEntry _ _ _, last_setEntry_del _ _ _⟩

/-- `spec._initializing = b` on heap `h`. -/
def setInit (s : Nat) (b : Bool) (h : Heap) : Heap :=
  { h with specs := h.specs.modify s fun o => { o with initializing := b } }

theorem setInit_spec (s : Nat) (b : Bool) (h : Heap) :
    (setInit s b h).spec s = if s < h.specs.length then { h.spec s with initializing := b }
      else h.spec s := by
  simp only [setInit, Heap.spec, List.getD_eq_getElem?_getD, List.getElem?_modify]
  by_cases hs : s < h.specs.length
  · simp [hs]
  · simp [hs]

theorem setInit_init_false (s : Nat) (h : Heap) : ((setInit s false h).spec s).initializing = false := by
  rw [setInit_spec]
  split
  · rfl
  · simp only [Heap.spec, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_none (by omega)]; rfl

theorem setInit_name (s : Nat) (b : Bool) (h : Heap) : ((setInit s b h).spec s).name = (h.spec s).name := by
  rw [setInit_spec]; split <;> rfl

theorem loadExec_user (env : Env) (s m : Nat) (h : Heap) (l : Nat) (hl : (h.spec s).loader = .user l)
    (hx : env.hasExec l = true) : loadExec env s m h = env.exec l m h := by
  simp [loadExec, getH_bind, hl, execModule, hx]

theorem loadExec_missing (env : Env) (s m : Nat) (h : Heap) (hl : (h.spec s).loader = .none)
    (hp : (h.spec s).isPkg = false) :
    loadExec env s m h = ⟨h, [], .error (.importError "missing loader" (some (h.spec s).name))⟩ := by
  simp [loadExec, getH_bind, hl, hp]

theorem loadBody_err (env : Env) (s m : Nat) (h h4 : Heap) (w4 : List Warn) (e : Exc)
    (he : loadExec env s m { h with modules := setEntry (h.spec s).name (some m) h.modules } =
      ⟨h4, w4, .error e⟩) : (loadBody env s m h).val = .error e := by
  simp only [loadBody, specName, bind_assoc', getH_bind, pure_bind, modifyH_bind]
  rw [bind_apply]
  simp only [catchM]
  rw [he]
  dsimp only
  simp only [getH_bind, modifyH_bind, raise_apply]

/-- `_load_unlocked(spec)`, `Lib/importlib/_bootstrap.py:841-874`, once `module_from_spec` has
made the module `m`: whatever the loader does (any fallible `exec_module` callback, which may
itself change `sys.modules` and the spec), afterwards `spec._initializing` is false; if it raised,
`sys.modules` has no entry for `spec.name` ("If loading fails, the loader must remove any modules
it has inserted into sys.modules", reference 5.4.1; here the import system does it); if it
succeeded, `sys.modules[spec.name]` is the module returned and is the last entry. `exec_module`
runs with `sys.modules[spec.name] = m` and `_initializing` already set, and its exception (or
`ImportError('missing loader')` for a spec with neither loader nor search locations) is the one
raised. -/
def LoadUnlockedCleanup : Prop :=
  ∀ (env : Env) (s : Nat) (h h1 : Heap) (w1 : List Warn) (m : Nat),
    moduleFromSpec env s h = ⟨h1, w1, .ok m⟩ →
    ((loadUnlocked env s h).heap.spec s).initializing = false ∧
    (∀ e, (loadUnlocked env s h).val = .error e →
      (loadUnlocked env s h).heap.get? ((loadUnlocked env s h).heap.spec s).name = none) ∧
    (∀ v, (loadUnlocked env s h).val = .ok v →
      (loadUnlocked env s h).heap.get? ((loadUnlocked env s h).heap.spec s).name = some v ∧
      (loadUnlocked env s h).heap.modules.getLast?.map Prod.fst =
        some ((loadUnlocked env s h).heap.spec s).name) ∧
    (∀ l, ((setInit s true h1).spec s).loader = .user l → env.hasExec l = true →
      ∀ h4 w4 e, env.exec l m { setInit s true h1 with
          modules := setEntry ((setInit s true h1).spec s).name (some m) (setInit s true h1).modules } =
        ⟨h4, w4, .error e⟩ → (loadUnlocked env s h).val = .error e) ∧
    (((setInit s true h1).spec s).loader = .none → ((setInit s true h1).spec s).isPkg = false →
      (loadUnlocked env s h).val =
        .error (.importError "missing loader" (some ((setInit s true h1).spec s).name)))

theorem loadUnlocked_eq (env : Env) (s : Nat) (h h1 : Heap) (w1 : List Warn) (m : Nat)
    (hm : moduleFromSpec env s h = ⟨h1, w1, .ok m⟩) :
    loadUnlocked env s h =
      ⟨setInit s false (loadBody env s m (setInit s true h1)).heap,
       w1 ++ ((loadBody env s m (setInit s true h1)).warns ++ []),
       (loadBody env s m (setInit s true h1)).val⟩ := by
  simp only [loadUnlocked]
  rw [bind_ok hm]
  simp only [updSpec, modifyH_bind, finallyM, modifyH_apply]
  rfl

theorem loadUnlockedCleanup_proven : LoadUnlockedCleanup := by
  intro env s h h1 w1 m hm
  rw [loadUnlocked_eq env s h h1 w1 m hm]
  have post := loadBody_post env s m (setInit s true h1)
  simp only [BodyPost] at post
  refine ⟨setInit_init_false _ _, fun e he => ?_, fun v hv => ?_, fun l hl hx h4 w4 e he => ?_,
    fun hl hp => ?_⟩
  · rw [setInit_name]; exact post.1 e he
  · rw [setInit_name]; exact post.2 v hv
  · exact loadBody_err env s m _ h4 w4 e
      ((loadExec_user env s m { setInit s true h1 with
          modules := setEntry ((setInit s true h1).spec s).name (some m) (setInit s true h1).modules }
        l hl hx).trans he)
  · exact loadBody_err env s m _ _ _ _ (loadExec_missing env s m { setInit s true h1 with
          modules := setEntry ((setInit s true h1).spec s).name (some m) (setInit s true h1).modules }
        hl hp)

end PyLean.ImportSys
