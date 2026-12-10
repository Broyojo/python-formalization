import PyLean.ImportSys.LocksProps

/-!
Exact pins of the module-lock pieces that `LocksProps.lean` left loose: the `KeyedRef.remove`
callback of `_WeakValueDictionary.__init__`, `_BlockingOnManager.__enter__`/`__exit__`,
`_ModuleLock.has_deadlock` (termination at the model's recursion bound, soundness and chain
completeness), the `_blocking_on` cleanup of `_ModuleLock.acquire`, `_ModuleLock.locked`,
`_ModuleLockManager` and `_lock_unlock_module` (`Lib/importlib/_bootstrap.py`, CPython 3.15.2).
-/

namespace PyLean.ImportSys.Deadlock

/-- The threads that have an entry in `blocking_on`. -/
def Keys (g : Graph) : List (Option Nat) := g.map fun p => some p.1

/-- `seen_ids` as `_has_deadlocked` builds it from an empty set: distinct threads, each one with
an entry in `blocking_on` (`:215` adds `tid` only after `blocking_on.get(tid)` was non-empty). -/
def SeenOk (g : Graph) (seen : List (Option Nat)) : Prop :=
  seen.Nodup ∧ ∀ x ∈ seen, x ∈ Keys g

theorem seenOk_len {g : Graph} {seen : List (Option Nat)} (h : SeenOk g seen) :
    seen.length ≤ g.length := by
  have := List.Nodup.length_le_of_subset h.1 (fun x hx => h.2 x hx)
  simpa [Keys] using this

theorem lookup_keys : ∀ (g : Graph) (n : Nat) (v : List (Option Nat)),
    g.lookup n = some v → some n ∈ Keys g
  | [], _, _, h => by simp at h
  | (a, w) :: t, n, v, h => by
    by_cases hn : n = a
    · subst hn; simp [Keys]
    · have hb : (n == a) = false := by simpa using hn
      have h' : t.lookup n = some v := by simpa only [List.lookup, hb] using h
      have := lookup_keys t n v h'
      simp only [Keys, List.map_cons, List.mem_cons] at this ⊢
      exact Or.inr this

theorem get_keys {g : Graph} {x : Option Nat} {es : List (Option Nat)} (h : g.get x = some es) :
    x ∈ Keys g := by
  cases x with
  | none => simp [Graph.get] at h
  | some n => exact lookup_keys g n es h

theorem seenOk_snoc {g : Graph} {seen : List (Option Nat)} {x : Option Nat}
    {es : List (Option Nat)} (hs : SeenOk g seen) (hx : seen.contains x = false)
    (hg : g.get x = some es) : SeenOk g (seen ++ [x]) := by
  have hnm : x ∉ seen := by
    intro hm
    have h2 : seen.contains x = true := List.contains_iff_mem.mpr hm
    rw [hx] at h2; cases h2
  refine ⟨List.nodup_append.mpr ⟨hs.1, by simp, ?_⟩, ?_⟩
  · intro a ha b hb; simp at hb; subst hb; intro e; subst e; exact hnm ha
  · intro y hy; simp at hy; rcases hy with hy | hy
    · exact hs.2 y hy
    · subst hy; exact get_keys hg

theorem loop_total (g : Graph) (t f : Nat)
    (ih : ∀ seen cands, SeenOk g seen → g.length + 1 < f + seen.length →
      ∃ b s, hasDeadlocked g t f seen cands = some (b, s) ∧ SeenOk g s ∧ seen.length ≤ s.length) :
    ∀ (cands seen : List (Option Nat)), SeenOk g seen → g.length < f + seen.length →
      ∃ b s, loop g (hasDeadlocked g t f) seen cands = some (b, s) ∧ SeenOk g s ∧
        seen.length ≤ s.length := by
  intro cands
  induction cands with
  | nil => intro seen hs _; exact ⟨false, seen, rfl, hs, Nat.le_refl _⟩
  | cons tid rest ihc =>
    intro seen hs hf
    cases hg : g.get tid with
    | none => simp only [loop, hg]; exact ihc seen hs hf
    | some es =>
      cases es with
      | nil => simp only [loop, hg]; exact ihc seen hs hf
      | cons e es' =>
        simp only [loop, hg]
        cases hc : seen.contains tid
        · simp only [Bool.false_eq_true, if_false]
          have hs' := seenOk_snoc hs hc hg
          obtain ⟨b, s, hr, hsok, hlen⟩ := ih (seen ++ [tid]) (e :: es') hs' (by simp; omega)
          rw [hr]
          simp only [List.length_append, List.length_cons, List.length_nil] at hlen
          cases b
          · obtain ⟨b2, s2, hr2, hok2, hl2⟩ := ihc s hsok (by omega)
            exact ⟨b2, s2, hr2, hok2, by omega⟩
          · exact ⟨true, s, rfl, hsok, by omega⟩
        · simp only [if_true]; exact ⟨false, seen, rfl, hs, Nat.le_refl _⟩

/-- `_has_deadlocked` returns (never exhausts the recursion) once the depth left plus the threads
already seen exceeds the number of `blocking_on` entries + 1: each level adds a new thread with an
entry to `seen_ids`, and a thread seen twice ends the search with `return False`. -/
theorem hasDeadlocked_total (g : Graph) (t : Nat) : ∀ (f : Nat) (seen cands : List (Option Nat)),
    SeenOk g seen → g.length + 1 < f + seen.length →
    ∃ b s, hasDeadlocked g t f seen cands = some (b, s) ∧ SeenOk g s ∧ seen.length ≤ s.length := by
  intro f
  induction f with
  | zero => intro seen cands hs hf; have := seenOk_len hs; omega
  | succ f ih =>
    intro seen cands hs hf
    simp only [hasDeadlocked]
    split
    · exact ⟨true, seen, rfl, hs, Nat.le_refl _⟩
    · exact loop_total g t f ih cands seen hs (by omega)

/-- A chain visits distinct threads with entries, so it is no longer than `blocking_on`. -/
theorem chain_len (g : Graph) (t : Nat) : ∀ n seen x, ChainPath g t n seen x → SeenOk g seen →
    n + seen.length ≤ g.length := by
  intro n seen x hp
  induction hp with
  | here seen => intro hs; simpa using seenOk_len hs
  | step n seen x y hx hs _ ih =>
    intro hok
    have := ih (seenOk_snoc hok hs hx)
    simp at this; omega

end PyLean.ImportSys.Deadlock

namespace PyLean.ImportSys.Locks

open PyLean.ImportSys

/-! ### `KeyedRef.remove`, `:80-89` -/

/-- The weakref callback `KeyedRef.remove` that `_WeakValueDictionary.__init__` (`:64-94`)
defines, run for every entry whose referent `v` just died (for any key type and liveness; the
dictionary itself, a module global, is alive so `self_weakref()` is not `None`): while
`self._iterating` it appends the keys to `_pending_removals` and leaves `data` alone; otherwise it
leaves `_pending_removals` alone and `_remove_dead_weakref` deletes every key whose entry was `v`
(now dead), leaving each other key's entry as it was. `__init__` sets `_iterating = set()` (false),
which nothing in `_bootstrap.py` changes, so in CPython the second branch is the one that runs. -/
def KeyedRefRemove : Prop :=
  ∀ (κ : Type) [DecidableEq κ] (al : Nat → Bool) (w : WVD κ) (v : Nat), al v = false →
    let ks := (w.data.filter fun p => p.2 = v).map (·.1)
    (w.iterating = true → onDeath al v w = { w with pending := w.pending ++ ks }) ∧
    (w.iterating = false →
      (onDeath al v w).pending = w.pending ∧ (onDeath al v w).iterating = false ∧
      (∀ k, w.data.lookup k = some v → (onDeath al v w).data.lookup k = none) ∧
      (∀ k, k ∉ ks → (onDeath al v w).data.lookup k = w.data.lookup k)) ∧
    (wvdInit : WVD κ).iterating = false

theorem keyedRefRemove_proven : KeyedRefRemove := by
  intro κ _ al w v hv ks
  refine ⟨fun hi => ?_, fun hi => ?_, rfl⟩
  · rw [onDeath_eq]; simp [hi, ks]
  · rw [onDeath_eq]
    simp only [hi, Bool.false_eq_true, ite_false]
    refine ⟨by simp, by simp, fun k hk => ?_, fun k hk => ?_⟩
    · rw [lookup_commitLoop]
      have hm : k ∈ ks :=
        List.mem_map.mpr ⟨(k, v), List.mem_filter.mpr ⟨lookup_mem _ _ _ hk, by simp⟩, rfl⟩
      rw [if_pos hm]; unfold liveLookup; rw [hk]; simp [hv]
    · rw [lookup_commitLoop, if_neg hk]

/-! ### `_BlockingOnManager`, `:155-175` -/

theorem liveLookup_congr {κ : Type} [DecidableEq κ] (al al' : Nat → Bool) (d : List (κ × Nat))
    (k : κ) (h : ∀ r, d.lookup k = some r → al r = al' r) :
    liveLookup al d k = liveLookup al' d k := by
  unfold liveLookup
  cases hl : d.lookup k with
  | none => rfl
  | some r => simp only; rw [h r hl]

theorem listAlive_ext (s : LS) (i : Nat) (hi : i < s.lists.length) :
    ({ s with lists := s.lists ++ [({} : LList)] } : LS).listAlive i = s.listAlive i := by
  simp only [LS.listAlive, LS.list]; rw [getD_append_lt _ _ _ _ hi]

theorem listAlive_items (s : LS) (i : Nat) (g : List Nat → List Nat) :
    ({ s with lists := s.lists.modify i fun l => { l with items := g l.items } } : LS).listAlive =
      s.listAlive := by
  funext j
  simp only [LS.listAlive, LS.list, List.getD_eq_getElem?_getD, List.getElem?_modify]
  cases s.lists[j]? <;> by_cases h : i = j <;> simp [h]

/-- `__enter__` when this thread already has a live waiting list `l` (a re-entrant import):
`setdefault` returns `l`, the fresh `_List()` is freed unused, and the lock is appended to `l`. -/
theorem bomEnter_live (tid L : Nat) (s : LS) (hwf : WF s) (l : Nat)
    (hl : blockingView s tid = some l) :
    bomEnter tid L s = ({ s with lists := ((s.lists ++ [({} : LList)]).modify s.lists.length
        fun x => { x with alive := false }).modify l fun x => { x with items := x.items ++ [L] } },
      .ok (l, false)) := by
  obtain ⟨hl1, hl2⟩ := liveLookup_some hl
  have hlt : l < s.lists.length := hwf tid l hl1
  have hne : l ≠ s.lists.length := Nat.ne_of_lt hlt
  have hl' : liveLookup ({ s with lists := s.lists ++ [({} : LList)] } : LS).listAlive
      s.blocking.data tid = some l := by
    unfold liveLookup; rw [hl1]; dsimp only; rw [listAlive_ext s l hlt, hl2]; rfl
  unfold bomEnter; dsimp only
  simp only [wvdSetdefault, hl', hne, ite_false, decide_false]

/-- `__enter__` when this thread has no live waiting list: the fresh `_List()` (id `n`) is stored
under the thread and holds just the lock. -/
theorem bomEnter_fresh (tid L : Nat) (s : LS) (hwf : WF s)
    (hl : blockingView s tid = none) :
    ∃ s', bomEnter tid L s = (s', .ok (s.lists.length, true)) ∧
      s'.lists = (s.lists ++ [({} : LList)]).modify s.lists.length
        (fun x => { x with items := x.items ++ [L] }) ∧
      s'.blocking.data.lookup tid = some s.lists.length ∧ s'.locks = s.locks ∧ s'.me = s.me ∧
      s'.idOf = s.idOf := by
  have hl' : liveLookup ({ s with lists := s.lists ++ [({} : LList)] } : LS).listAlive
      s.blocking.data tid = none := by
    rw [liveLookup_congr _ s.listAlive]
    · exact hl
    · intro r hr; exact listAlive_ext s r (hwf tid r hr)
  unfold bomEnter; dsimp only
  simp only [wvdSetdefault, hl', ite_true, decide_true]
  refine ⟨_, rfl, rfl, ?_, rfl, rfl, rfl⟩
  simp only; rw [lookup_setKey, if_pos rfl]

theorem lookup_commitIfPending_sub {κ : Type} [DecidableEq κ] (al : Nat → Bool) (w : WVD κ)
    (k : κ) (r : Nat) (h : (commitIfPending al w).data.lookup k = some r) :
    w.data.lookup k = some r := by
  unfold commitIfPending commitRemovals at h
  split at h
  · exact h
  · simp only at h
    rw [lookup_commitLoop] at h
    split at h
    · unfold liveLookup at h
      cases hl : w.data.lookup k with
      | none => rw [hl] at h; cases h
      | some r' => rw [hl] at h; simp only at h; split at h <;> simp_all
    · exact h

theorem liveLookup_setKey_ne {κ : Type} [DecidableEq κ] (al : Nat → Bool) (d : List (κ × Nat))
    (k t : κ) (v : Nat) (h : t ≠ k) : liveLookup al (setKey k v d) t = liveLookup al d t := by
  unfold liveLookup; rw [lookup_setKey, if_neg h]

/-- `__enter__` when this thread has no live waiting list leaves every other thread's
`_blocking_on.get(t)` as it was: `setdefault` only commits pending removals of dead entries and
stores under `tid`. -/
theorem bomEnter_fresh_other (tid L : Nat) (s : LS) (hwf : WF s)
    (hl : blockingView s tid = none) (t : Nat) (ht : t ≠ tid) :
    blockingView (bomEnter tid L s).1 t = blockingView s t := by
  have hA : ∀ r, s.blocking.data.lookup t = some r →
      s.listAlive r = ({ s with lists := s.lists ++ [({} : LList)] } : LS).listAlive r :=
    fun r hr => (listAlive_ext s r (hwf t r hr)).symm
  have hl' : liveLookup ({ s with lists := s.lists ++ [({} : LList)] } : LS).listAlive
      s.blocking.data tid = none := by
    rw [liveLookup_congr _ s.listAlive]
    · exact hl
    · intro r hr; exact listAlive_ext s r (hwf tid r hr)
  unfold bomEnter; dsimp only
  simp only [wvdSetdefault, hl', ite_true]
  simp only [blockingView]
  rw [liveLookup_setKey_ne _ _ _ _ _ ht,
    liveLookup_congr _ ({ s with lists := s.lists ++ [({} : LList)] } : LS).listAlive,
    liveLookup_commitIfPending, liveLookup_congr _ s.listAlive]
  · intro r hr; exact (hA r hr).symm
  · intro r hr
    have hlt := hwf t r (lookup_commitIfPending_sub _ _ _ _ hr)
    simp only [LS.listAlive, LS.list]
    rw [getD_modify_ne _ _ _ _ _ (Nat.ne_of_lt hlt)]

/-- `_BlockingOnManager(tid, L)`, `Lib/importlib/_bootstrap.py:155-175`, for any state whose
`_blocking_on` values are existing lists:
* `__init__` + `__enter__` (`_blocking_on.setdefault(tid, _List())` then `append(lock)`): when the
  thread already has a live list `l` (a re-entrant import), `blocked_on` is `l` itself, which keeps
  its earlier locks and gains `L` at the end, `_blocking_on` unchanged and every other list as it
  was; otherwise a new list holding just `L` is stored under the thread and becomes its live entry,
  and every other thread's `_blocking_on.get(t)` is unchanged (only this thread's key is touched,
  as the `:164-168` comment says; committing pending removals drops only dead entries);
* `__exit__` (`self.blocked_on.remove(self.lock)`) removes the first occurrence of the lock, or
  raises `ValueError('list.remove(x): x not in list')` with nothing changed when it is absent. -/
def BlockingOnManagerRules : Prop :=
  ∀ (s : LS) (tid L : Nat), WF s →
    (∀ l, blockingView s tid = some l →
      ∃ s', bomEnter tid L s = (s', .ok (l, false)) ∧ (s'.list l).items = (s.list l).items ++ [L] ∧
        s'.blocking = s.blocking ∧ blockingView s' tid = some l ∧ s'.locks = s.locks ∧
        s'.me = s.me ∧ s'.lists.length = s.lists.length + 1 ∧
        ∀ i, i < s.lists.length → i ≠ l → s'.list i = s.list i) ∧
    (blockingView s tid = none →
      ∃ s', bomEnter tid L s = (s', .ok (s.lists.length, true)) ∧
        (s'.list s.lists.length).items = [L] ∧ blockingView s' tid = some s.lists.length ∧
        s'.locks = s.locks ∧ s'.me = s.me ∧ s'.lists.length = s.lists.length + 1 ∧
        (∀ i, i < s.lists.length → s'.list i = s.list i) ∧
        ∀ t, t ≠ tid → blockingView s' t = blockingView s t) ∧
    (∀ lid, L ∈ (s.list lid).items →
      bomExit lid L s = ({ s with lists := s.lists.modify lid fun l => { l with items := l.items.erase L } }, .ok ())) ∧
    (∀ lid, L ∉ (s.list lid).items →
      bomExit lid L s = (s, .err (.valueError "list.remove(x): x not in list")))

theorem blockingOnManagerRules_proven : BlockingOnManagerRules := by
  intro s tid L hwf
  refine ⟨fun l hl => ?_, fun hl => ?_, fun lid h => bomExit_ok lid L s h, fun lid h => ?_⟩
  · obtain ⟨hl1, hl2⟩ := liveLookup_some hl
    have hlt : l < s.lists.length := hwf tid l hl1
    have hne : l ≠ s.lists.length := Nat.ne_of_lt hlt
    rw [bomEnter_live tid L s hwf l hl]
    refine ⟨_, rfl, ?_, rfl, ?_, rfl, rfl, by simp, fun i hi hil => ?_⟩
    · simp only [LS.list]
      rw [getD_modify_eq _ _ _ _ (by simp; omega), getD_modify_ne _ _ _ _ _ hne,
        getD_append_lt _ _ _ _ hlt]
    · simp only [blockingView]
      unfold liveLookup; rw [hl1]; dsimp only; rw [if_pos]
      simp only [LS.listAlive, LS.list]
      rw [getD_modify_eq _ _ _ _ (by simp; omega), getD_modify_ne _ _ _ _ _ hne,
        getD_append_lt _ _ _ _ hlt]
      simpa [LS.listAlive, LS.list] using hl2
    · simp only [LS.list]
      rw [getD_modify_ne _ _ _ _ _ hil, getD_modify_ne _ _ _ _ _ (Nat.ne_of_lt hi),
        getD_append_lt _ _ _ _ hi]
  · obtain ⟨s', he, hls, hlk, hlo, hme, -⟩ := bomEnter_fresh tid L s hwf hl
    have hn : s.lists.length < (s.lists ++ [({} : LList)]).length := by simp
    refine ⟨s', he, ?_, ?_, hlo, hme, by simp [hls], fun i hi => ?_, fun t ht => ?_⟩
    · simp only [LS.list, hls]
      rw [getD_modify_eq _ _ _ _ hn, getD_append_len]; rfl
    · simp only [blockingView]
      unfold liveLookup; rw [hlk]; dsimp only; rw [if_pos]
      simp only [LS.listAlive, LS.list, hls]
      rw [getD_modify_eq _ _ _ _ hn, getD_append_len]
    · simp only [LS.list, hls]
      rw [getD_modify_ne _ _ _ _ _ (Nat.ne_of_lt hi), getD_append_lt _ _ _ _ hi]
    · have := bomEnter_fresh_other tid L s hwf hl t ht
      rw [he] at this; exact this
  · simp only [bomExit, bindL_apply, getS_apply]
    rw [iteL, if_neg h]; rfl

/-! ### `_ModuleLock.has_deadlock`, `:288-302` -/

/-- The state `has_deadlock` leaves (and searches): `_blocking_on.get(owner)` committed the
pending removals. -/
def commitS (s : LS) : LS := { s with blocking := commitIfPending s.listAlive s.blocking }

theorem graphOf_len (s : LS) : (graphOf s).length ≤ s.blocking.data.length :=
  List.length_filterMap_le _ _

theorem hasDeadlock_ne (L : Nat) (s : LS) (h : (s.lock L).owner ≠ some s.me) :
    hasDeadlock L s =
      match Deadlock.hasDeadlocked (graphOf (commitS s)) s.me ((commitS s).blocking.data.length + 2)
          [] [(s.lock L).owner] with
      | some (b, _) => (commitS s, .ok b)
      | none => (commitS s, .err .fuel) := by
  unfold hasDeadlock; dsimp only; rw [if_neg h]; rfl

/-- `_ModuleLock.has_deadlock()`, `Lib/importlib/_bootstrap.py:288-302`, in every state: for a lock
this thread owns it is `True` (`target_id in candidate_ids`, `:200`) with nothing changed;
otherwise it commits `_blocking_on`'s pending removals and always returns (the recursion never
needs more levels than `_blocking_on` has entries + 1, below the model's bound) the answer of
`_has_deadlocked(me, seen_ids=set(), candidate_ids=[owner])` on that graph, which is `True` only
when this thread is reachable from the owner along "waits for a lock owned by" edges, and is
`True` whenever it is reachable along a chain of threads each waiting for one lock (the general
completeness fails because of the bpo-38091 `return False`: entry `importsys-deadlock-complete`). -/
def HasDeadlockRules : Prop :=
  ∀ (s : LS) (L : Nat),
    ((s.lock L).owner = some s.me → hasDeadlock L s = (s, .ok true)) ∧
    ((s.lock L).owner ≠ some s.me →
      (∃ b seen, Deadlock.hasDeadlocked (graphOf (commitS s)) s.me
          ((commitS s).blocking.data.length + 2) [] [(s.lock L).owner] = some (b, seen) ∧
        hasDeadlock L s = (commitS s, .ok b)) ∧
      (hasDeadlock L s = (commitS s, .ok true) →
        Deadlock.Reach (graphOf (commitS s)) s.me (s.lock L).owner) ∧
      (∀ n, Deadlock.ChainPath (graphOf (commitS s)) s.me n [] (s.lock L).owner →
        hasDeadlock L s = (commitS s, .ok true)))

theorem hasDeadlock_some (L : Nat) (s : LS) (h : (s.lock L).owner ≠ some s.me) :
    ∃ b seen, Deadlock.hasDeadlocked (graphOf (commitS s)) s.me
        ((commitS s).blocking.data.length + 2) [] [(s.lock L).owner] = some (b, seen) := by
  obtain ⟨b, seen, hr, -, -⟩ := Deadlock.hasDeadlocked_total (graphOf (commitS s)) s.me
    ((commitS s).blocking.data.length + 2) [] [(s.lock L).owner]
    ⟨List.nodup_nil, by simp⟩ (by have := graphOf_len (commitS s); simp; omega)
  exact ⟨b, seen, hr⟩

theorem hasDeadlockRules_proven : HasDeadlockRules := by
  intro s L
  refine ⟨fun h => by simp [hasDeadlock, h], fun h => ?_⟩
  obtain ⟨b, seen, hr⟩ := hasDeadlock_some L s h
  have hd : hasDeadlock L s = (commitS s, .ok b) := by rw [hasDeadlock_ne L s h, hr]
  refine ⟨⟨b, seen, hr, hd⟩, fun ht => ?_, fun n hp => ?_⟩
  · rw [hd] at ht
    have hb : b = true := by cases ht; rfl
    subst hb
    obtain ⟨c, hc, hrc⟩ := Deadlock.hasDeadlocked_sound _ _ _ _ _ _ hr
    simp at hc; subst hc; exact hrc
  · have hlen := Deadlock.chain_len _ _ n [] _ hp ⟨List.nodup_nil, by simp⟩
    have := graphOf_len (commitS s)
    obtain ⟨s2, h2⟩ := Deadlock.hasDeadlocked_chain _ _ n [] _ hp
      ((commitS s).blocking.data.length + 2) (by simp at hlen; omega)
    rw [hr] at h2
    have hb : b = true := by cases h2; rfl
    rw [hd, hb]

/-! ### `_ModuleLock.acquire`: the `with _BlockingOnManager` exit -/

/-- Not a block: the statement ran to its end, returning or raising. -/
def Out.done {α : Type} : Out α → Prop
  | .blocked => False
  | _ => True

theorem finallyL_done {α : Type} {x : LM α} {fin : LM Unit} {s s1 s2 : LS} {r : Out α}
    (hx : x s = (s1, r)) (hr : r.done) (hf : fin s1 = (s2, .ok ())) :
    finallyL x fin s = (s2, r) := by
  cases r with
  | ok a => simp only [finallyL, hx, hf]
  | err e => simp only [finallyL, hx, hf]
  | blocked => exact absurd hr id

theorem finallyL_done_err {α : Type} {x : LM α} {fin : LM Unit} {s s1 s2 : LS} {r : Out α}
    {e : Exc} (hx : x s = (s1, r)) (hr : r.done) (hf : fin s1 = (s2, .err e)) :
    finallyL x fin s = (s2, .err e) := by
  cases r with
  | ok a => simp only [finallyL, hx, hf]
  | err e => simp only [finallyL, hx, hf]
  | blocked => exact absurd hr id

theorem withBlockingOn_unfold {α : Type} (tid L : Nat) (body : LM α) (s s1 : LS) (lid : Nat)
    (fr : Bool) (he : bomEnter tid L s = (s1, .ok (lid, fr))) :
    withBlockingOn tid L body s =
      finallyL body (finallyL (bomExit lid L) (if fr then listDies lid else pure ())) s1 := by
  simp only [withBlockingOn, bindL_apply]; rw [he]

/-- A `KeyedRef.remove` run leaves each key's entry as it was or deletes it. -/
theorem onDeath_lookup {κ : Type} [DecidableEq κ] (al : Nat → Bool) (v : Nat) (w : WVD κ) (k : κ) :
    (onDeath al v w).data.lookup k = none ∨ (onDeath al v w).data.lookup k = w.data.lookup k := by
  rw [onDeath_eq]
  cases w.iterating
  · simp only [Bool.false_eq_true, ite_false]
    rw [lookup_commitLoop]
    split
    · unfold liveLookup
      cases hl : w.data.lookup k with
      | none => left; rfl
      | some r => by_cases hr : al r <;> simp [hr]
    · right; rfl
  · right; rfl

/-- The `_blocking_on` entry of this thread after `acquire` returned or raised: a list it already
had is live again with the lock's occurrence removed (`list.remove`: the first one), and a list
made for this `acquire` is freed, so the thread has no live entry. -/
def Restored (s s' : LS) (L : Nat) : Prop :=
  (∀ l, blockingView s s.me = some l →
    blockingView s' s.me = some l ∧ (s'.list l).items = ((s.list l).items ++ [L]).erase L) ∧
  (blockingView s s.me = none → blockingView s' s.me = none)

end PyLean.ImportSys.Locks


