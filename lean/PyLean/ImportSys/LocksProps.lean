import PyLean.ImportSys.Locks

/-!
Properties of the module-lock model (`ImportSys/Locks.lean`).
-/

namespace PyLean.ImportSys.Locks

open PyLean.ImportSys

/-! ### `_WeakValueDictionary` -/

section WVDLemmas
variable {κ : Type} [DecidableEq κ]

theorem lookup_cons' (k a : κ) (v : Nat) (t : List (κ × Nat)) :
    ((a, v) :: t).lookup k = if k = a then some v else t.lookup k := by
  simp only [List.lookup]
  by_cases h : k = a
  · subst h; simp
  · have : (k == a) = false := by simpa using h
    simp [this, h]

theorem lookup_nil' (k : κ) : ([] : List (κ × Nat)).lookup k = none := rfl

theorem lookup_mem : ∀ (d : List (κ × Nat)) (k : κ) (r : Nat), d.lookup k = some r → (k, r) ∈ d
  | [], _, _, h => by simp [lookup_nil'] at h
  | (k', v) :: t, k, r, h => by
    rw [lookup_cons'] at h
    by_cases hk : k = k'
    · subst hk; simp at h; subst h; simp
    · rw [if_neg hk] at h
      exact List.mem_cons_of_mem _ (lookup_mem t k r h)

theorem lookup_eraseKey (k k' : κ) : ∀ d : List (κ × Nat),
    (eraseKey k d).lookup k' = if k' = k then none else d.lookup k'
  | [] => by simp [eraseKey, lookup_nil']
  | (a, v) :: t => by
    have ih := lookup_eraseKey k k' t
    simp only [eraseKey] at ih ⊢
    rw [List.filter_cons, lookup_cons']
    by_cases ha : a = k
    · subst ha
      simp only [decide_true, Bool.not_true, Bool.false_eq_true, ite_false]
      rw [ih]; by_cases hk : k' = a <;> simp [hk]
    · simp only [ha, decide_false, Bool.not_false, ite_true]
      rw [lookup_cons', ih]
      by_cases hk : k' = a
      · subst hk; simp [ha]
      · by_cases hk2 : k' = k <;> simp [hk, hk2]
        all_goals exact fun h => ha h.symm

theorem lookup_setKey (k k' : κ) (v : Nat) : ∀ d : List (κ × Nat),
    (setKey k v d).lookup k' = if k' = k then some v else d.lookup k'
  | [] => by simp only [setKey]; rw [lookup_cons']
  | (a, w) :: t => by
    simp only [setKey]
    by_cases ha : a = k
    · subst ha; simp only [ite_true]; rw [lookup_cons', lookup_cons']
      by_cases h : k' = a <;> simp [h]
    · simp only [ha, ite_false]
      rw [lookup_cons', lookup_cons', lookup_setKey k k' v t]
      by_cases h1 : k' = a
      · subst h1; simp [ha]
      · simp [h1]

theorem lookup_removeDead (al : Nat → Bool) (d : List (κ × Nat)) (k k' : κ) :
    (removeDead al d k).lookup k' = if k' = k then liveLookup al d k else d.lookup k' := by
  unfold removeDead liveLookup
  cases hl : d.lookup k with
  | none => by_cases h : k' = k <;> simp [h, hl]
  | some r =>
    by_cases hr : al r
    · by_cases h : k' = k
      · subst h; simp [hl, hr]
      · simp [h, hr]
    · simp only [hr, Bool.false_eq_true, ite_false]
      rw [lookup_eraseKey]

theorem liveLookup_of_lookup (al : Nat → Bool) (d d' : List (κ × Nat)) (k : κ)
    (h : d'.lookup k = liveLookup al d k) : liveLookup al d' k = liveLookup al d k := by
  unfold liveLookup at h ⊢
  rw [h]
  cases hl : d.lookup k with
  | none => rfl
  | some r => by_cases hr : al r <;> simp [hr]

theorem liveLookup_removeDead (al : Nat → Bool) (d : List (κ × Nat)) (k k' : κ) :
    liveLookup al (removeDead al d k) k' = liveLookup al d k' := by
  by_cases h : k' = k
  · subst h; exact liveLookup_of_lookup al d _ k' (by rw [lookup_removeDead]; simp)
  · unfold liveLookup; rw [lookup_removeDead]; simp [h]

theorem lookup_commitLoop (al : Nat → Bool) (k' : κ) : ∀ (ks : List κ) (d : List (κ × Nat)),
    (commitLoop al ks d).lookup k' = if k' ∈ ks then liveLookup al d k' else d.lookup k'
  | [], d => by simp [commitLoop]
  | k :: ks, d => by
    simp only [commitLoop]
    rw [lookup_commitLoop al k' ks, liveLookup_removeDead, lookup_removeDead]
    by_cases h1 : k' ∈ ks
    · simp [h1]
    · by_cases h2 : k' = k
      · subst h2; simp
      · simp [h1, h2]

theorem liveLookup_commitLoop (al : Nat → Bool) (ks : List κ) (d : List (κ × Nat)) (k : κ) :
    liveLookup al (commitLoop al ks d) k = liveLookup al d k := by
  by_cases h : k ∈ ks
  · exact liveLookup_of_lookup al d _ k (by rw [lookup_commitLoop]; simp [h])
  · unfold liveLookup; rw [lookup_commitLoop]; simp [h]

theorem liveLookup_commitIfPending (al : Nat → Bool) (w : WVD κ) (k : κ) :
    liveLookup al (commitIfPending al w).data k = liveLookup al w.data k := by
  unfold commitIfPending commitRemovals
  split
  · rfl
  · exact liveLookup_commitLoop al _ _ k

/-- The `KeyedRef.remove` callbacks for a dead `v`: while iterating they queue the keys, else they
remove them exactly as `_commit_removals` would. -/
theorem onDeath_eq (al : Nat → Bool) (v : Nat) (w : WVD κ) :
    onDeath al v w =
      if w.iterating then
        { w with pending := w.pending ++ (w.data.filter fun p => p.2 = v).map (·.1) }
      else { w with data := commitLoop al ((w.data.filter fun p => p.2 = v).map (·.1)) w.data } := by
  unfold onDeath
  generalize w.data.filter (fun p => p.2 = v) = ps
  induction ps generalizing w with
  | nil => cases w; simp [commitLoop]
  | cons p ps ih =>
    simp only [List.foldl_cons]
    rw [ih]
    cases hi : w.iterating
    · simp [hi, commitLoop]
    · simp [hi]

end WVDLemmas

/-- Every `KeyedRef` in `data` whose referent is dead has its key in `_pending_removals`. -/
def WvdInv {κ : Type} [DecidableEq κ] (al : Nat → Bool) (w : WVD κ) : Prop :=
  ∀ k r, w.data.lookup k = some r → al r = false → k ∈ w.pending

/-- No `KeyedRef` in `data` is dead. -/
def WvdClean {κ : Type} [DecidableEq κ] (al : Nat → Bool) (w : WVD κ) : Prop :=
  ∀ k r, w.data.lookup k = some r → al r = true

/-- `_WeakValueDictionary`, `Lib/importlib/_bootstrap.py:61-135`, for keys of any type with a
sound `==` and for every liveness of the values:
* `__init__` and `clear` leave an empty dictionary, not iterating;
* `_commit_removals` empties `_pending_removals` and removes exactly the pending keys whose weak
  reference is dead, every other entry untouched;
* `get(k, default)` returns the live referent of `k`'s weak reference, or `default` when there is
  none (also when pending removals were not committed yet);
* `setdefault(k, default)` returns a live referent unchanged without touching the dictionary;
  otherwise it commits pending removals and stores a weak reference to a weak-referenceable
  `default`, which `get(k)` then returns, every other key reading as before; a `default` without
  weak references (`None`) raises `TypeError` after the commit;
* with the `KeyedRef.remove` callback as the only other writer, every dead entry's key is pending
  (an invariant that `__init__`, `clear`, `_commit_removals`, `get`, `setdefault` given a live
  default, the death of any object, and changes of `_iterating` or `_pending_removals` all
  preserve), so after `get` or `_commit_removals` no dead entry is left. -/
def WeakValueDictRules : Prop :=
  ∀ (κ : Type) [DecidableEq κ] (al : Nat → Bool) (w : WVD κ),
    (wvdInit : WVD κ) = { data := [], pending := [], iterating := false } ∧
    wvdClear w = { data := [], pending := [], iterating := false } ∧
    ((commitRemovals al w).pending = [] ∧ ∀ k, (commitRemovals al w).data.lookup k =
      if k ∈ w.pending then liveLookup al w.data k else w.data.lookup k) ∧
    (∀ k, (wvdGet al w k).2 = liveLookup al w.data k) ∧
    (∀ k d o, liveLookup al w.data k = some o → wvdSetdefault al w k d = (w, .ok o)) ∧
    (∀ k d, liveLookup al w.data k = none →
      ∃ w', wvdSetdefault al w k (.obj d) = (w', .ok d) ∧ w'.pending = [] ∧ w'.iterating = w.iterating ∧
        (al d = true → liveLookup al w'.data k = some d) ∧
        ∀ k', k' ≠ k → liveLookup al w'.data k' = liveLookup al w.data k') ∧
    (∀ k tp, liveLookup al w.data k = none →
      wvdSetdefault al w k (.noWeak tp) = (commitIfPending al w,
        .error (.typeError s!"cannot create weak reference to '{tp}' object"))) ∧
    WvdInv al (wvdInit : WVD κ) ∧
    (WvdInv al w →
      WvdClean al (commitRemovals al w) ∧
      (∀ k, WvdClean al (wvdGet al w k).1 ∧ (wvdGet al w k).1.pending.length ≤ w.pending.length) ∧
      (∀ k d, (∀ i, d = .obj i → al i = true) → WvdInv al (wvdSetdefault al w k d).1) ∧
      WvdInv al (wvdClear w) ∧
      (∀ k, WvdInv al { w with pending := w.pending ++ [k] }) ∧
      (∀ b, WvdInv al { w with iterating := b }) ∧
      ∀ v, let al' := fun i => if i = v then false else al i
        WvdInv al' (onDeath al' v w))

section WVDProof
variable {κ : Type} [DecidableEq κ]

theorem clean_inv (al : Nat → Bool) (w : WVD κ) (h : WvdClean al w) : WvdInv al w := by
  intro k r hk hr; have := h k r hk; simp [hr] at this

theorem clean_commit (al : Nat → Bool) (w : WVD κ) (h : WvdInv al w) :
    WvdClean al (commitRemovals al w) := by
  intro k r hk
  simp only [commitRemovals] at hk
  rw [lookup_commitLoop] at hk
  by_cases hm : k ∈ w.pending.reverse
  · rw [if_pos hm] at hk
    unfold liveLookup at hk
    split at hk
    · split at hk
      · cases hk; assumption
      · cases hk
    · cases hk
  · rw [if_neg hm] at hk
    cases hr : al r
    · exact absurd (List.mem_reverse.mpr (h k r hk hr)) hm
    · rfl

theorem clean_commitIfPending (al : Nat → Bool) (w : WVD κ) (h : WvdInv al w) :
    WvdClean al (commitIfPending al w) := by
  unfold commitIfPending
  split
  · rename_i he
    intro k r hk
    cases hr : al r
    · have := h k r hk hr
      simp [List.isEmpty_iff] at he; simp [he] at this
    · rfl
  · exact clean_commit al w h

theorem commitIfPending_pending (al : Nat → Bool) (w : WVD κ) :
    (commitIfPending al w).pending = [] ∧ (commitIfPending al w).iterating = w.iterating := by
  unfold commitIfPending
  split
  · rename_i he; simp [List.isEmpty_iff] at he; exact ⟨he, rfl⟩
  · exact ⟨rfl, rfl⟩

theorem wvdGet_fst (al : Nat → Bool) (w : WVD κ) (k : κ) :
    (wvdGet al w k).1 = commitIfPending al w := by
  unfold wvdGet; dsimp only
  cases (commitIfPending al w).data.lookup k with
  | none => rfl
  | some r => by_cases hr : al r <;> simp [hr]

theorem wvdGet_snd (al : Nat → Bool) (w : WVD κ) (k : κ) :
    (wvdGet al w k).2 = liveLookup al w.data k := by
  rw [← liveLookup_commitIfPending al w k]
  unfold wvdGet liveLookup; dsimp only
  cases (commitIfPending al w).data.lookup k with
  | none => rfl
  | some r => by_cases hr : al r <;> simp [hr]

theorem weakValueDictRules_proven : WeakValueDictRules := by
  intro κ _ al w
  refine ⟨rfl, rfl, ⟨rfl, fun k => ?_⟩, fun k => wvdGet_snd al w k, fun k d o h => ?_,
    fun k d h => ?_, fun k tp h => ?_, ?_, fun hI => ?_⟩
  · simp only [commitRemovals]; rw [lookup_commitLoop]; simp [List.mem_reverse]
  · simp [wvdSetdefault, h]
  · have hp := commitIfPending_pending al w
    refine ⟨{ commitIfPending al w with data := setKey k d (commitIfPending al w).data },
      by simp [wvdSetdefault, h], hp.1, hp.2, fun hd => ?_, fun k' hk' => ?_⟩
    · unfold liveLookup; dsimp only; rw [lookup_setKey]; simp [hd]
    · rw [← liveLookup_commitIfPending al w k']
      unfold liveLookup; dsimp only; rw [lookup_setKey]; simp [hk']
  · simp [wvdSetdefault, h]
  · intro k r hk; simp [wvdInit, wvdClear, List.lookup] at hk
  · refine ⟨clean_commit al w hI, fun k => ⟨?_, ?_⟩, fun k d hd => ?_, ?_, fun k => ?_,
      fun b => hI, fun v => ?_⟩
    · rw [wvdGet_fst]; exact clean_commitIfPending al w hI
    · rw [wvdGet_fst]; have := (commitIfPending_pending al w).1; simp [this]
    · unfold wvdSetdefault
      cases hl : liveLookup al w.data k with
      | some o => exact hI
      | none =>
        cases d with
        | noWeak tp => exact clean_inv al _ (clean_commitIfPending al w hI)
        | obj i =>
          apply clean_inv
          intro k' r hk'
          simp only at hk'
          rw [lookup_setKey] at hk'
          by_cases hk : k' = k
          · rw [if_pos hk] at hk'; cases hk'; exact hd i rfl
          · rw [if_neg hk] at hk'; exact clean_commitIfPending al w hI k' r hk'
    · intro k r hk; simp [wvdClear, List.lookup] at hk
    · intro k' r hk hr; exact List.mem_append_left _ (hI k' r hk hr)
    · intro al'
      rw [onDeath_eq]
      intro k r hk hr
      have hmem : ∀ r', w.data.lookup k = some r' → r' = v →
          k ∈ (w.data.filter fun p => p.2 = v).map (·.1) := by
        intro r' h1 h2
        exact List.mem_map.mpr ⟨(k, r'), List.mem_filter.mpr ⟨lookup_mem _ _ _ h1, by simp [h2]⟩, rfl⟩
      cases hi : w.iterating
      · simp only [hi, Bool.false_eq_true, ite_false] at hk ⊢
        rw [lookup_commitLoop] at hk
        split at hk
        · unfold liveLookup at hk
          split at hk
          · split at hk
            · cases hk; rename_i ha; simp [hr] at ha
            · cases hk
          · cases hk
        · rename_i hn
          by_cases hv : r = v
          · exact absurd (hmem r hk hv) hn
          · have : al r = false := by simpa [al', hv] using hr
            exact hI k r hk this
      · simp only [hi, ite_true] at hk ⊢
        by_cases hv : r = v
        · exact List.mem_append_right _ (hmem r hk hv)
        · have : al r = false := by simpa [al', hv] using hr
          exact List.mem_append_left _ (hI k r hk this)

end WVDProof

/-! ### Lock-state lemmas -/

section LMLemmas
variable {α β : Type}

theorem getD_modify_eq (d : α) (f : α → α) (l : List α) (i : Nat) (h : i < l.length) :
    (l.modify i f).getD i d = f (l.getD i d) := by
  simp [List.getD_eq_getElem?_getD, h]
theorem getD_modify_ne (d : α) (f : α → α) (l : List α) (i j : Nat) (h : j ≠ i) :
    (l.modify i f).getD j d = l.getD j d := by
  simp [List.getD_eq_getElem?_getD, Ne.symm h]
theorem getD_append_lt (d : α) (l : List α) (x : α) (i : Nat) (h : i < l.length) :
    (l ++ [x]).getD i d = l.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]
theorem getD_append_len (d : α) (l : List α) (x : α) : (l ++ [x]).getD l.length d = x := by
  simp [List.getD_eq_getElem?_getD]
theorem modify_modify (l : List α) (i : Nat) (f g : α → α) :
    (l.modify i f).modify i g = l.modify i (g ∘ f) := by
  apply List.ext_getElem?; intro j
  simp only [List.getElem?_modify]
  cases l[j]? <;> by_cases h : i = j <;> simp [h]

theorem bindL_ok {x : LM α} {f : α → LM β} {s s1 : LS} {a : α} (h : x s = (s1, .ok a)) :
    (x >>= f) s = f a s1 := by
  show (match x s with | (s1, .ok a) => f a s1 | (s1, .err e) => (s1, .err e) | (s1, .blocked) => (s1, .blocked)) = _
  rw [h]
theorem bindL_err {x : LM α} {f : α → LM β} {s s1 : LS} {e : Exc} (h : x s = (s1, .err e)) :
    (x >>= f) s = (s1, .err e) := by
  show (match x s with | (s1, .ok a) => f a s1 | (s1, .err e) => (s1, .err e) | (s1, .blocked) => (s1, .blocked)) = _
  rw [h]
theorem bindL_blocked {x : LM α} {f : α → LM β} {s s1 : LS} (h : x s = (s1, .blocked)) :
    (x >>= f) s = (s1, .blocked) := by
  show (match x s with | (s1, .ok a) => f a s1 | (s1, .err e) => (s1, .err e) | (s1, .blocked) => (s1, .blocked)) = _
  rw [h]
@[simp] theorem pureL (a : α) (s : LS) : (pure a : LM α) s = (s, .ok a) := rfl
@[simp] theorem getS_apply (s : LS) : getS s = (s, .ok s) := rfl
@[simp] theorem modifyS_apply (f : LS → LS) (s : LS) : modifyS f s = (f s, .ok ()) := rfl
@[simp] theorem throwL_apply (e : Exc) (s : LS) : (throwL e : LM α) s = (s, .err e) := rfl
@[simp] theorem blockL_apply (s : LS) : (blockL : LM α) s = (s, .blocked) := rfl

theorem finallyL_ok {x : LM α} {fin : LM Unit} {s s1 s2 : LS} {a : α} (hx : x s = (s1, .ok a))
    (hf : fin s1 = (s2, .ok ())) : finallyL x fin s = (s2, .ok a) := by
  simp only [finallyL, hx, hf]
theorem finallyL_err {x : LM α} {fin : LM Unit} {s s1 s2 : LS} {e : Exc} (hx : x s = (s1, .err e))
    (hf : fin s1 = (s2, .ok ())) : finallyL x fin s = (s2, .err e) := by
  simp only [finallyL, hx, hf]
theorem finallyL_blocked {x : LM α} {fin : LM Unit} {s s1 : LS} (hx : x s = (s1, .blocked)) :
    finallyL x fin s = (s1, .blocked) := by
  simp only [finallyL, hx]

end LMLemmas

/-- `_blocking_on.get(t)` as `_has_deadlocked` reads it: the live list of thread `t`. -/
def blockingView (s : LS) (t : Nat) : Option Nat := liveLookup s.listAlive s.blocking.data t

/-- Type invariant: every `_blocking_on` value is a `_List` that exists. -/
def WF (s : LS) : Prop := ∀ k r, s.blocking.data.lookup k = some r → r < s.lists.length

theorem bindL_apply {α β : Type} (x : LM α) (f : α → LM β) (s : LS) :
    (x >>= f) s = (match x s with
      | (s1, .ok a) => f a s1 | (s1, .err e) => (s1, .err e) | (s1, .blocked) => (s1, .blocked)) := rfl

theorem lock_modify (s : LS) (L : Nat) (f : Lock → Lock) (h : L < s.locks.length) :
    ({ s with locks := s.locks.modify L f } : LS).lock L = f (s.lock L) := by
  simp only [LS.lock]; exact getD_modify_eq _ _ _ _ h

/-- `_ModuleLock.release`, `Lib/importlib/_bootstrap.py:372-383`, in every state of lock `L`: a
thread that does not own it gets `RuntimeError('cannot release un-acquired lock')` and nothing
changes; an owner with an empty count fails the `assert`; otherwise one level is released, and the
last level clears `owner` and wakes one waiter by releasing `wakeup`, whose own `RuntimeError`
propagates (with the lock already updated) when `wakeup` was free. `locked()` is `count != 0`. -/
def ModuleLockRelease : Prop :=
  ∀ (s : LS) (L : Nat), L < s.locks.length →
    let lk := s.lock L
    let upd (f : Lock → Lock) : LS := { s with locks := s.locks.modify L f }
    (lk.owner ≠ some s.me → release L s = (s, .err (runtimeError "cannot release un-acquired lock"))) ∧
    (lk.owner = some s.me → lk.count = 0 → release L s = (s, .err assertionError)) ∧
    (lk.owner = some s.me → ∀ n, lk.count = n + 1 →
      release L s =
        if n ≠ 0 then (upd fun l => { l with count := n }, .ok ())
        else if lk.waiters = 0 then (upd fun l => { l with count := 0, owner := none }, .ok ())
        else if lk.wakeup then
          (upd fun l => { l with count := 0, owner := none, waiters := l.waiters - 1, wakeup := false }, .ok ())
        else (upd fun l => { l with count := 0, owner := none, waiters := l.waiters - 1 },
          .err (runtimeError "release unlocked lock"))) ∧
    lockLocked s L = decide (lk.count ≠ 0)

theorem modify_congr {α : Type} (l : List α) (i : Nat) (f g : α → α) (hi : i < l.length)
    (h : f l[i] = g l[i]) : l.modify i f = l.modify i g := by
  apply List.ext_getElem?; intro j
  simp only [List.getElem?_modify]
  by_cases hj : i = j
  · subst hj; simp [List.getElem?_eq_getElem hi, h]
  · simp [hj]

theorem iteL {α : Type} (c : Prop) [Decidable c] (x y : LM α) (s : LS) :
    (if c then x else y) s = if c then x s else y s := by split <;> rfl

theorem moduleLockRelease_proven : ModuleLockRelease := by
  intro s L hL
  have e : s.lock L = s.locks[L] := by simp [LS.lock, List.getD_eq_getElem?_getD, hL]
  simp only [e]
  refine ⟨fun h => ?_, fun h hc => ?_, fun h n hc => ?_, ?_⟩
  · simp [release, bindL_apply, iteL, LS.lock, List.getD_eq_getElem?_getD, hL, h]
  · simp [release, bindL_apply, iteL, LS.lock, List.getD_eq_getElem?_getD, hL, h, hc]
  · by_cases hn : n = 0
    · subst hn
      by_cases hw : s.locks[L].waiters = 0
      · simp [release, bindL_apply, iteL, LS.lock, List.getD_eq_getElem?_getD, hL, h, hc, hw,
          updLock, modify_modify, Function.comp_def]
        exact modify_congr _ _ _ _ hL (by simp [hc])
      · by_cases hk : s.locks[L].wakeup = true
        · simp [release, bindL_apply, iteL, LS.lock, List.getD_eq_getElem?_getD, hL, h, hc, hw, hk,
            updLock, modify_modify, Function.comp_def, Nat.pos_of_ne_zero hw]
          exact modify_congr _ _ _ _ hL (by simp [hc])
        · simp [release, bindL_apply, iteL, LS.lock, List.getD_eq_getElem?_getD, hL, h, hc, hw, hk,
            updLock, modify_modify, Function.comp_def, Nat.pos_of_ne_zero hw]
          exact modify_congr _ _ _ _ hL (by simp [hc])
    · simp [release, bindL_apply, iteL, LS.lock, List.getD_eq_getElem?_getD, hL, h, hc, hn, updLock]
      exact modify_congr _ _ _ _ hL (by simp [hc])
  · simp only [lockLocked, LS.lock, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hL,
      Option.getD_some]
    generalize s.locks[L].count = c; cases c <;> rfl

theorem liveLookup_some {κ : Type} [DecidableEq κ] {al : Nat → Bool} {d : List (κ × Nat)} {k : κ}
    {r : Nat} (h : liveLookup al d k = some r) : d.lookup k = some r ∧ al r = true := by
  unfold liveLookup at h
  split at h
  · split at h
    · cases h; rename_i h1 h2; exact ⟨h1, h2⟩
    · cases h
  · cases h

theorem list_getD_lt (l : List LList) (i : Nat) (h : i < l.length) : l.getD i default = l[i] := by
  simp [List.getD_eq_getElem?_getD, h]

/-- `_BlockingOnManager(tid, L).__enter__()`: the thread's live list (old or fresh) now ends with
`L`, and `_blocking_on.get(tid)` is that list. -/
theorem bomEnter_spec (tid L : Nat) (s : LS) (hwf : WF s) :
    ∃ s1 lid fr, bomEnter tid L s = (s1, .ok (lid, fr)) ∧ s1.locks = s.locks ∧ s1.me = s.me ∧
      s1.idOf = s.idOf ∧ L ∈ (s1.list lid).items ∧ blockingView s1 tid = some lid := by
  unfold bomEnter
  dsimp only
  generalize hn : s.lists.length = n
  have hA : ∀ i, i < n → (({ s with lists := s.lists ++ [({} : LList)] } : LS).listAlive i) = s.listAlive i := by
    intro i hi; simp only [LS.listAlive, LS.list]; rw [getD_append_lt _ _ _ _ (hn ▸ hi)]
  cases hl : liveLookup ({ s with lists := s.lists ++ [({} : LList)] } : LS).listAlive s.blocking.data tid with
  | some l =>
    obtain ⟨hl1, hl2⟩ := liveLookup_some hl
    have hlt : l < n := hn ▸ hwf tid l hl1
    have hne : l ≠ n := Nat.ne_of_lt hlt
    simp only [wvdSetdefault, hl, hne, ite_false, decide_false]
    refine ⟨_, l, false, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · simp only [LS.list]
      rw [getD_modify_eq _ _ _ _ (by simp; omega), getD_modify_ne _ _ _ _ _ hne,
        getD_append_lt _ _ _ _ (hn ▸ hlt)]
      simp
    · simp only [blockingView]
      unfold liveLookup; rw [hl1]; dsimp only; rw [if_pos]
      simp only [LS.listAlive, LS.list]
      rw [getD_modify_eq _ _ _ _ (by simp; omega), getD_modify_ne _ _ _ _ _ hne,
        getD_append_lt _ _ _ _ (hn ▸ hlt)]
      simp only [LS.listAlive, LS.list] at hA hl2
      have := hA l hlt
      rw [getD_append_lt _ _ _ _ (hn ▸ hlt)] at hl2
      exact hl2
  | none =>
    simp only [wvdSetdefault, hl, ite_true, decide_true]
    refine ⟨_, n, true, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · simp only [LS.list]
      rw [getD_modify_eq _ _ _ _ (by simp; omega), ← hn, getD_append_len]
      simp
    · simp only [blockingView]
      unfold liveLookup; rw [lookup_setKey, if_pos rfl]; dsimp only
      rw [if_pos]
      simp only [LS.listAlive, LS.list]
      rw [getD_modify_eq _ _ _ _ (by simp; omega), ← hn, getD_append_len]

/-- `_ModuleLock.acquire`, `Lib/importlib/_bootstrap.py:304-370` (with `_BlockingOnManager`,
`:155-175`, and `has_deadlock`, `:288-302`), in one thread, for every state whose `_blocking_on`
values are existing `_List`s:
* a lock with an empty count, or owned by this thread, is taken: `acquire()` returns `True`,
  sets `owner` to this thread and counts one more level, and changes no other lock;
* for a lock another thread holds, this thread is first registered as waiting for it
  (`_blocking_on.get(me)` is a live list ending in the lock) and the deadlock search runs on that
  graph; if it answers `True`, `_DeadlockError('deadlock detected by ' + repr(lock))` is raised with
  every lock unchanged, and then this thread really is reachable from the lock's owner along the
  "waits for a lock owned by" edges (so the error is never spurious); if it answers `False`, the
  thread takes `wakeup` if free (counting itself a waiter) and blocks;
* `has_deadlock()` is `True` for a lock this thread owns; `_ModuleLock(name)` starts unowned with an
  empty count, no waiters and `wakeup` free; the repr is `_ModuleLock('name') at ID`. -/
def ModuleLockAcquire : Prop :=
  ∀ (s : LS) (L : Nat), L < s.locks.length → WF s →
    let lk := s.lock L
    ((lk.count = 0 ∨ lk.owner = some s.me) →
      ∃ s', acquire L s = (s', .ok true) ∧
        s'.locks = s.locks.modify L (fun l => { l with owner := some s.me, count := l.count + 1 }) ∧
        s'.me = s.me) ∧
    ((lk.count ≠ 0 ∧ lk.owner ≠ some s.me) →
      let sc := (bomEnter s.me L s).1
      (∃ lid, blockingView sc s.me = some lid ∧ L ∈ (sc.list lid).items) ∧
      (∀ sc', hasDeadlock L sc = (sc', .ok true) →
        Deadlock.Reach (graphOf sc') s.me lk.owner ∧
        ∃ s', acquire L s = (s', .err (deadlockError s L)) ∧ s'.locks = s.locks) ∧
      (∀ sc', hasDeadlock L sc = (sc', .ok false) →
        ∃ s', acquire L s = (s', .blocked) ∧
          s'.lock L = { lk with wakeup := true, waiters := if lk.wakeup then lk.waiters else lk.waiters + 1 })) ∧
    (lk.owner = some s.me → hasDeadlock L s = (s, .ok true)) ∧
    lockRepr s L = "_ModuleLock(" ++ reprStr lk.name ++ ") at " ++ s.idOf L ∧
    ∀ name, ∃ s', lockNew name s = (s', .ok s.locks.length) ∧
      s'.lock s.locks.length = { name, owner := none, count := 0, waiters := 0, wakeup := false, refs := 1 }

theorem hasDeadlock_locks {L : Nat} {s s' : LS} {r : Out Bool} (h : hasDeadlock L s = (s', r)) :
    s'.locks = s.locks ∧ s'.lists = s.lists ∧ s'.me = s.me ∧ s'.idOf = s.idOf := by
  unfold hasDeadlock at h
  dsimp only at h
  split at h
  · cases h; exact ⟨rfl, rfl, rfl, rfl⟩
  · split at h <;> (cases h; exact ⟨rfl, rfl, rfl, rfl⟩)

theorem hasDeadlock_sound {L : Nat} {s s' : LS} (h : hasDeadlock L s = (s', .ok true)) :
    Deadlock.Reach (graphOf s') s.me (s.lock L).owner := by
  unfold hasDeadlock at h
  dsimp only at h
  split at h
  · rename_i ho; rw [ho]; exact .here
  · split at h
    · rename_i b sn hd
      cases h
      obtain ⟨c, hc, hr⟩ := Deadlock.hasDeadlocked_sound _ _ _ _ _ _ hd
      simp at hc; subst hc; exact hr
    · cases h

/-- The body of `acquire` inside the `with` statements, `:310-362`. -/
def acqBody (L me : Nat) : LM Bool := do
  let lk := (← getS).lock L
  if lk.count = 0 ∨ lk.owner = some me then
    updLock L fun l => { l with owner := some me, count := l.count + 1 }
    pure true
  else
    if ← hasDeadlock L then
      throwL (deadlockError (← getS) L)
    let lk := (← getS).lock L
    if !lk.wakeup then updLock L fun l => { l with wakeup := true, waiters := l.waiters + 1 }
    blockL

theorem acquire_unfold (L : Nat) (s s1 : LS) (lid : Nat) (fr : Bool)
    (he : bomEnter s.me L s = (s1, .ok (lid, fr))) :
    acquire L s = finallyL (acqBody L s.me)
      (finallyL (bomExit lid L) (if fr then listDies lid else pure ())) s1 := by
  simp only [acquire, bindL_apply, getS_apply, withBlockingOn]
  rw [he]; rfl

theorem bomExit_ok (lid L : Nat) (s : LS) (h : L ∈ (s.list lid).items) :
    bomExit lid L s = ({ s with lists := s.lists.modify lid fun l => { l with items := l.items.erase L } }, .ok ()) := by
  simp only [bomExit, bindL_apply, getS_apply]
  rw [iteL, if_pos h]; rfl

theorem exitDrop_ok (lid L : Nat) (fr : Bool) (s : LS) (h : L ∈ (s.list lid).items) :
    ∃ s', (finallyL (bomExit lid L) (if fr then listDies lid else pure ())) s = (s', .ok ()) ∧
      s'.locks = s.locks ∧ s'.me = s.me := by
  rw [finallyL_ok (bomExit_ok lid L s h) (s2 := if fr then _ else _) (by cases fr <;> rfl)]
  exact ⟨_, rfl, by cases fr <;> rfl, by cases fr <;> rfl⟩

theorem moduleLockAcquire_proven : ModuleLockAcquire := by
  intro s L hL hwf
  obtain ⟨s1, lid, fr, he, hl1, hm1, hi1, hin, hv⟩ := bomEnter_spec s.me L s hwf
  have hlk1 : s1.lock L = s.lock L := by simp [LS.lock, hl1]
  refine ⟨fun hf => ?_, fun ho => ?_, fun ho => by simp [hasDeadlock, ho], rfl,
    fun name => ⟨_, rfl, ?_⟩⟩
  · -- the lock is free or ours
    rw [acquire_unfold L s s1 lid fr he]
    have hc : (s1.lock L).count = 0 ∨ (s1.lock L).owner = some s.me := hlk1 ▸ hf
    let s2 : LS := { s1 with locks := s1.locks.modify L fun l => { l with owner := some s.me, count := l.count + 1 } }
    have hb : acqBody L s.me s1 = (s2, .ok true) := by
      simp only [acqBody, bindL_apply, getS_apply]
      rw [iteL, if_pos hc]; rfl
    obtain ⟨s', hx, hxl, hxm⟩ := exitDrop_ok lid L fr s2 hin
    rw [finallyL_ok hb hx]
    exact ⟨_, rfl, by rw [hxl]; simp [s2, hl1], by rw [hxm]; exact hm1⟩
  · -- another thread holds it
    obtain ⟨hc0, hown⟩ := ho
    have hsc : (bomEnter s.me L s).1 = s1 := by rw [he]
    simp only [hsc]
    have hnc : ¬((s1.lock L).count = 0 ∨ (s1.lock L).owner = some s.me) := by
      rw [hlk1]; intro h; cases h with
      | inl h => exact hc0 h
      | inr h => exact hown h
    refine ⟨⟨lid, hv, hin⟩, fun sc' hd => ⟨?_, ?_⟩, fun sc' hd => ?_⟩
    · have := hasDeadlock_sound hd; rw [hlk1, hm1] at this; exact this
    · obtain ⟨hl2, hls2, hm2, hid2⟩ := hasDeadlock_locks hd
      rw [acquire_unfold L s s1 lid fr he]
      have hdl : deadlockError sc' L = deadlockError s L := by
        simp [deadlockError, lockRepr, LS.lock, hl2, hid2, hl1, hi1]
      have hb : acqBody L s.me s1 = (sc', .err (deadlockError s L)) := by
        simp only [acqBody, bindL_apply, getS_apply]
        rw [iteL, if_neg hnc]
        simp only [bindL_apply, hd, iteL, ite_true, getS_apply, throwL_apply, hdl]
      have hin' : L ∈ (sc'.list lid).items := by simp only [LS.list, hls2]; exact hin
      obtain ⟨s', hx, hxl, -⟩ := exitDrop_ok lid L fr _ hin'
      rw [finallyL_err hb hx]
      exact ⟨_, rfl, by rw [hxl, hl2, hl1]⟩
    · obtain ⟨hl2, hls2, hm2, hid2⟩ := hasDeadlock_locks hd
      rw [acquire_unfold L s s1 lid fr he]
      have hlk2 : sc'.lock L = s.lock L := by simp [LS.lock, hl2, hl1]
      cases hw : (s.lock L).wakeup
      · refine ⟨{ sc' with locks := sc'.locks.modify L fun l => { l with wakeup := true, waiters := l.waiters + 1 } }, ?_, ?_⟩
        · apply finallyL_blocked
          simp only [acqBody, bindL_apply, getS_apply]
          rw [iteL, if_neg hnc]
          simp [bindL_apply, hd, iteL, hlk2, hw, updLock]
        · simp only [LS.lock]
          rw [getD_modify_eq _ _ _ _ (by simp [hl2, hl1, hL])]
          simp only [LS.lock] at hlk2 hw; rw [hlk2]; simp [hw]
      · refine ⟨sc', ?_, ?_⟩
        · apply finallyL_blocked
          simp only [acqBody, bindL_apply, getS_apply]
          rw [iteL, if_neg hnc]
          simp [bindL_apply, hd, iteL, hlk2, hw]
        · rw [hlk2]; simp only [hw, ite_true]
          revert hw; cases s.lock L; intro hw; simp only at hw; simp [hw]
  · simp [lockNew, LS.lock, List.getD_eq_getElem?_getD]

/-! ### `_get_module_lock`, its weakref callback, `_lock_unlock_module`, `_ModuleLockManager` -/

theorem impAR (f : LS → LS) (hf : ∀ s, (f s).implock = s.implock) (s : LS) :
    finallyL (modifyS f) impRelease { s with implock := s.implock + 1 } =
      ({ f { s with implock := s.implock + 1 } with implock := s.implock }, .ok ()) := by
  have h1 := hf { s with implock := s.implock + 1 }
  simp only [finallyL, modifyS_apply, impRelease, bindL_apply, getS_apply, iteL, h1]
  simp

theorem getModuleLock_live (nm : String) (s : LS) (L : Nat)
    (h : liveLookup (fun i => (s.lock i).alive) s.modLocks nm = some L) :
    getModuleLock nm s = ({ s with locks := s.locks.modify L fun l => { l with refs := l.refs + 1 } },
      .ok L) := by
  simp only [getModuleLock, impAcquire, bindL_apply, modifyS_apply, finallyL, getS_apply]
  have h' : liveLookup (fun i => (({ s with implock := s.implock + 1 } : LS).lock i).alive)
      s.modLocks nm = some L := h
  simp only [h', updLock, bindL_apply, modifyS_apply, pureL, impRelease, getS_apply, iteL]
  simp

theorem getModuleLock_new (nm : String) (s : LS)
    (h : liveLookup (fun i => (s.lock i).alive) s.modLocks nm = none) :
    getModuleLock nm s =
      ({ s with locks := s.locks ++ [({ name := nm, refs := 1 } : Lock)]
                modLocks := setKey nm s.locks.length s.modLocks }, .ok s.locks.length) := by
  simp only [getModuleLock, impAcquire, bindL_apply, modifyS_apply, finallyL, getS_apply]
  have h' : liveLookup (fun i => (({ s with implock := s.implock + 1 } : LS).lock i).alive)
      s.modLocks nm = none := h
  simp only [h', lockNew, bindL_apply, modifyS_apply, pureL, impRelease, getS_apply, iteL]
  simp

theorem lockCb_spec (nm : String) (L : Nat) (s : LS) :
    lockCb nm L s =
      ({ s with modLocks := if s.modLocks.lookup nm = some L then eraseKey nm s.modLocks else s.modLocks },
        .ok ()) := by
  simp only [lockCb, impAcquire, bindL_apply, modifyS_apply]
  rw [impAR (fun s => if s.modLocks.lookup nm = some L then
      { s with modLocks := eraseKey nm s.modLocks } else s) (by intro s; split <;> rfl)]
  split <;> rfl

/-- What a reference drop changes: only `refs` and `alive` of lock `L`, and `_module_locks`. -/
theorem dropRef_spec (L : Nat) (s : LS) :
    ∃ s', dropRef L s = (s', .ok ()) ∧ s'.implock = s.implock ∧ s'.blocking = s.blocking ∧
      s'.lists = s.lists ∧ s'.me = s.me ∧ s'.locks.length = s.locks.length ∧
      ∀ i, (s'.lock i).owner = (s.lock i).owner ∧ (s'.lock i).count = (s.lock i).count ∧
        (s'.lock i).name = (s.lock i).name := by
  simp only [dropRef, updLock, bindL_apply, modifyS_apply, gcLock, getS_apply, iteL]
  split
  · simp only [bindL_apply, modifyS_apply, lockCb_spec]
    refine ⟨_, rfl, rfl, rfl, rfl, rfl, by simp, fun i => ?_⟩
    simp only [LS.lock, modify_modify, List.getD_eq_getElem?_getD, List.getElem?_modify]
    cases s.locks[i]? <;> by_cases hi : L = i <;> simp [hi]
  · refine ⟨_, rfl, rfl, rfl, rfl, rfl, by simp, fun i => ?_⟩
    simp only [LS.lock, List.getD_eq_getElem?_getD, List.getElem?_modify]
    cases s.locks[i]? <;> by_cases hi : L = i <;> simp [hi]

/-- `_get_module_lock(nm)`, `Lib/importlib/_bootstrap.py:429-463`, its weakref callback `cb`
(`:444-453`), `_lock_unlock_module` (`:466-480`) and `_ModuleLockManager` (`:413-424`), one thread,
any state whose `_blocking_on` values are existing lists:
* `_get_module_lock` returns the live lock `_module_locks[nm]()` (the caller now holds it too),
  changing nothing else; with none (missing or dead) it makes `_ModuleLock(nm)`, unowned and
  empty, and registers it under `nm`, the other names untouched; the import lock is left as found;
* the callback of a lock that died deletes `_module_locks[nm]` only if it is still that lock's
  weak reference (bpo-31070), and leaves the import lock as found;
* `_lock_unlock_module(nm)` on a module whose lock this thread holds returns `None` and leaves its
  owner and count; on a lock held by another thread whose deadlock search answers `True` it
  swallows the `_DeadlockError` and returns `None`, the lock unchanged;
* `with _ModuleLockManager(nm): pass`, re-entered by the thread holding the lock (a circular
  import), returns normally and leaves the owner and count as they were. -/
def ModuleLockRegistry : Prop :=
  ∀ (s : LS) (nm : String),
    (∀ L, liveLookup (fun i => (s.lock i).alive) s.modLocks nm = some L →
      ∃ s', getModuleLock nm s = (s', .ok L) ∧ s'.modLocks = s.modLocks ∧ s'.implock = s.implock ∧
        s'.locks = s.locks.modify L (fun l => { l with refs := l.refs + 1 })) ∧
    (liveLookup (fun i => (s.lock i).alive) s.modLocks nm = none →
      ∃ s', getModuleLock nm s = (s', .ok s.locks.length) ∧
        s'.modLocks = setKey nm s.locks.length s.modLocks ∧ s'.implock = s.implock ∧
        s'.locks = s.locks ++
          [({ name := nm, owner := none, count := 0, waiters := 0, wakeup := false, refs := 1 } : Lock)]) ∧
    (∀ L, ∃ s', lockCb nm L s = (s', .ok ()) ∧ s'.implock = s.implock ∧
      s'.modLocks = if s.modLocks.lookup nm = some L then eraseKey nm s.modLocks else s.modLocks) ∧
    (WF s → ∀ L, liveLookup (fun i => (s.lock i).alive) s.modLocks nm = some L →
      L < s.locks.length → (s.lock L).owner = some s.me → (s.lock L).count ≠ 0 →
      (∃ s', lockUnlockModule nm s = (s', .ok ()) ∧
        (s'.lock L).owner = (s.lock L).owner ∧ (s'.lock L).count = (s.lock L).count) ∧
      (∃ s', withModuleLock nm (pure ()) s = (s', .ok ()) ∧
        (s'.lock L).owner = (s.lock L).owner ∧ (s'.lock L).count = (s.lock L).count)) ∧
    (WF s → ∀ L, liveLookup (fun i => (s.lock i).alive) s.modLocks nm = some L →
      L < s.locks.length → (s.lock L).count ≠ 0 → (s.lock L).owner ≠ some s.me →
      let s1 : LS := { s with locks := s.locks.modify L (fun l => { l with refs := l.refs + 1 }) }
      ∀ sc', hasDeadlock L (bomEnter s.me L s1).1 = (sc', .ok true) →
        ∃ s', lockUnlockModule nm s = (s', .ok ()) ∧ (s'.lock L).owner = (s.lock L).owner ∧
          (s'.lock L).count = (s.lock L).count)

theorem moduleLockRegistry_proven : ModuleLockRegistry := by
  intro s nm
  refine ⟨fun L h => ⟨_, getModuleLock_live nm s L h, rfl, rfl, rfl⟩,
    fun h => ⟨_, getModuleLock_new nm s h, rfl, rfl, rfl⟩,
    fun L => by refine ⟨_, lockCb_spec nm L s, ?_, ?_⟩ <;> rfl, fun hwf L h hL ho hc => ?_, fun hwf L h hL hc ho => ?_⟩
  · -- this thread holds the lock: acquire, then release, then drop the reference
    have hg := getModuleLock_live nm s L h
    generalize hs1 : ({ s with locks := s.locks.modify L (fun l => { l with refs := l.refs + 1 }) } : LS) = s1 at hg
    have hL1 : L < s1.locks.length := by rw [← hs1]; simp [hL]
    have hwf1 : WF s1 := by rw [← hs1]; exact hwf
    have hme1 : s1.me = s.me := by rw [← hs1]
    have hlk1 : s1.lock L = { s.lock L with refs := (s.lock L).refs + 1 } := by
      rw [← hs1]; simp only [LS.lock]; rw [getD_modify_eq _ _ _ _ hL]
    obtain ⟨s2, ha, hl2, hm2⟩ := (moduleLockAcquire_proven s1 L hL1 hwf1).1
      (Or.inr (by rw [hlk1, hme1]; exact ho))
    have hL2 : L < s2.locks.length := by rw [hl2]; simp [hL1]
    have hlk2 : s2.lock L = { s1.lock L with owner := some s1.me, count := (s1.lock L).count + 1 } := by
      simp only [LS.lock]; rw [hl2, getD_modify_eq _ _ _ _ hL1]
    have hrel := (moduleLockRelease_proven s2 L hL2).2.2.1
      (by rw [hlk2, hm2]) (s.lock L).count (by rw [hlk2, hlk1])
    rw [if_pos hc] at hrel
    dsimp only at hrel
    generalize hs3 : ({ s2 with locks := s2.locks.modify L fun l => { l with count := (s.lock L).count } } : LS) = s3 at hrel
    have hlk3 : (s3.lock L).owner = (s.lock L).owner ∧ (s3.lock L).count = (s.lock L).count := by
      rw [← hs3]; simp only [LS.lock]; rw [getD_modify_eq _ _ _ _ hL2]
      simp only [LS.lock] at hlk2 hlk1 ho ⊢; refine ⟨?_, ?_⟩ <;> simp only [hlk2, hlk1, hme1, ho]
    obtain ⟨s4, hd, -, -, -, -, -, hf4⟩ := dropRef_spec L s3
    refine ⟨⟨s4, ?_, by rw [(hf4 L).1, hlk3.1], by rw [(hf4 L).2.1, hlk3.2]⟩,
      ⟨s4, ?_, by rw [(hf4 L).1, hlk3.1], by rw [(hf4 L).2.1, hlk3.2]⟩⟩
    · simp only [lockUnlockModule, bindL_apply, hg]
      apply finallyL_ok _ hd
      simp only [bindL_apply, tryL, ha, hrel]
    · simp only [withModuleLock, bindL_apply, hg]
      apply finallyL_ok _ hd
      simp only [bindL_apply, ha, mgrExit]
      exact finallyL_ok rfl hrel
  · -- another thread holds it and the search finds a cycle: the error is swallowed
    intro s1 sc' hdl
    have hg : getModuleLock nm s = (s1, .ok L) := getModuleLock_live nm s L h
    have hL1 : L < s1.locks.length := by simp [s1, hL]
    have hwf1 : WF s1 := hwf
    have hlk1 : s1.lock L = { s.lock L with refs := (s.lock L).refs + 1 } := by
      simp only [s1, LS.lock]; rw [getD_modify_eq _ _ _ _ hL]
    have hB := ((moduleLockAcquire_proven s1 L hL1 hwf1).2.1
      ⟨by rw [hlk1]; exact hc, by rw [hlk1]; exact ho⟩).2.1 sc' hdl
    obtain ⟨-, s2, ha, hl2⟩ := hB
    obtain ⟨s4, hd, -, -, -, -, -, hf4⟩ := dropRef_spec L s2
    refine ⟨s4, ?_, ?_, ?_⟩
    · simp only [lockUnlockModule, bindL_apply, hg]
      apply finallyL_ok _ hd
      simp only [bindL_apply, tryL, ha, deadlockError]
      rfl
    · rw [(hf4 L).1]; simp only [LS.lock] at hlk1 ⊢; rw [hl2, hlk1]
    · rw [(hf4 L).2.1]; simp only [LS.lock] at hlk1 ⊢; rw [hl2, hlk1]

/-! ### `_DummyModuleLock` and `_ImportLockContext` -/

/-- `k` acquires of a dummy lock. -/
def dummyAcqN : Nat → Dummy → Dummy
  | 0, d => d
  | k + 1, d => dummyAcqN k (dummyAcquire d).1

/-- `k` releases of a dummy lock, the first exception ending them. -/
def dummyRelN : Nat → Dummy → Except Exc Dummy
  | 0, d => .ok d
  | k + 1, d => (dummyRelease d).bind (dummyRelN k)

/-- `_DummyModuleLock`, `Lib/importlib/_bootstrap.py:392-410`, for every name and every count
(also a negative one set from outside): `__init__` starts at 0, `acquire` adds one and returns
`True`, `release` raises `RuntimeError('cannot release un-acquired lock')` at 0 and otherwise
subtracts one, so `k` acquires then `k` releases from a count of at least 0 come back to it and one
more release then fails at 0; the repr is `_DummyModuleLock('NAME') at ID`.
`_ImportLockContext`, `:1116-1128`: `__enter__` takes the import lock one level deeper and
`__exit__`, whatever exception it is given, releases one level, or raises
`RuntimeError('not holding the import lock')` when this thread holds none. -/
def DummyAndImportLock : Prop :=
  (∀ (nm : String) (k : Nat), dummyRelN k (dummyAcqN k (dummyNew nm)) = .ok (dummyNew nm) ∧
    dummyRelease (dummyNew nm) = .error (runtimeError "cannot release un-acquired lock")) ∧
  (∀ d, dummyAcquire d = ({ d with count := d.count + 1 }, true)) ∧
  (∀ d, d.count = 0 → dummyRelease d = .error (runtimeError "cannot release un-acquired lock")) ∧
  (∀ d, d.count ≠ 0 → dummyRelease d = .ok { d with count := d.count - 1 }) ∧
  (∀ (k : Nat) d, 0 ≤ d.count → dummyRelN k (dummyAcqN k d) = .ok d) ∧
  (∀ ident d, dummyRepr ident d = "_DummyModuleLock(" ++ reprStr d.name ++ ") at " ++ ident) ∧
  (∀ s, ilcEnter s = ({ s with implock := s.implock + 1 }, .ok ())) ∧
  (∀ s, s.implock = 0 → ilcExit s = (s, .err (runtimeError "not holding the import lock"))) ∧
  (∀ s n, s.implock = n + 1 → ilcExit s = ({ s with implock := n }, .ok ()))

theorem dummyRelN_acqN : ∀ (k : Nat) (d : Dummy), 0 ≤ d.count → dummyRelN k (dummyAcqN k d) = .ok d
  | 0, d, _ => rfl
  | k + 1, d, h => by
    have key : ∀ (j : Nat) (e : Dummy), dummyAcqN j e = { e with count := e.count + j } := by
      intro j; induction j with
      | zero => intro e; cases e; simp [dummyAcqN]
      | succ j ih =>
        intro e; cases e; simp only [dummyAcqN, dummyAcquire]; rw [ih]
        simp only [Dummy.mk.injEq, true_and]; push_cast; omega
    have key2 : ∀ (j : Nat) (e : Dummy), 0 ≤ e.count →
        dummyRelN j { e with count := e.count + j } = .ok e := by
      intro j; induction j with
      | zero => intro e _; cases e; simp [dummyRelN]
      | succ j ih =>
        intro e he
        have hne : e.count + ((j + 1 : Nat) : Int) ≠ 0 := by omega
        simp only [dummyRelN, dummyRelease, hne, ite_false, Except.bind]
        have : ({ e with count := e.count + ((j + 1 : Nat) : Int) - 1 } : Dummy) =
            { e with count := e.count + (j : Int) } := by
          cases e; simp only [Dummy.mk.injEq, true_and]; push_cast; omega
        rw [this]; exact ih e he
    rw [key]; exact key2 (k + 1) d h

theorem dummyAndImportLock_proven : DummyAndImportLock := by
  refine ⟨fun nm k => ⟨dummyRelN_acqN k _ (by simp [dummyNew]), by simp [dummyRelease, dummyNew]⟩,
    fun _ => rfl, fun d h => by simp [dummyRelease, h],
    fun d h => by simp [dummyRelease, h], dummyRelN_acqN, fun _ _ => rfl, fun _ => rfl,
    fun s h => ?_, fun s n h => ?_⟩
  · simp [ilcExit, impRelease, bindL_apply, iteL, h]
  · simp [ilcExit, impRelease, bindL_apply, iteL, h]

end PyLean.ImportSys.Locks
