import PyLean.CoreLibs.Functools.EffRegisterProps

/-!
What `dispatch` of `singledispatch` does on every path and in every world, `_find_impl` reading the registry as it is at
each step, and that only the mirror does it.
-/

namespace PyLean.CoreLibs.Functools.Eff

open PyLean PyLean.CoreLibs.Functools

section
variable {σ : Type}

/-- The registry of the state. -/
def SWorld.reg (W : SWorld σ) (s : σ) : Registry Ref := (W.vars s).registry

/-- The iterator over the view of the registry, made when there were `n` keys, has given `i` of them, each time with `n`
keys in the registry, and `types` are the related ones among them, in order. -/
inductive Asked (W : SWorld σ) (cls : Ref) (bases : List Ref) (n : Nat) : Nat → List Ref → σ → σ → Prop
  | start {s} : Asked W cls bases n 0 [] s s
  | next {i types s s1 s2 typ b} : Asked W cls bases n i types s s1 → (W.reg s1).length = n →
      (W.reg s1)[i]?.map Prod.fst = some typ → relatedS W cls bases typ s1 = (.ok b, s2) →
      Asked W cls bases n (i + 1) (if b then types ++ [typ] else types) s s2

/-- `_find_impl(cls, registry)` when user code can change the registry on the way.

* `cls.__mro__` is read first. Then the keys are taken from the live registry, one by one, and `is_related` is asked for
  each before the next is taken. When the number of keys is no longer the one of the start, even after the last key, it is a
  `RuntimeError`; a key registered again changes nothing here.
* `composeRest`, the rest of `_compose_mro`, gives the MRO to search; from there on a new key raises nothing.
* The search (`FindLoopIs`) and the last `registry.get` see the registry of their moment: the result is the implementation the
  match has then, or `None`.
* The first exception of any step is the outcome. -/
def FindIs (find : {σ : Type} → SWorld σ → Nat → Ref → EM σ Ref)
    (loop : {σ : Type} → SWorld σ → Ref → List Ref → EM σ (Option Ref)) : Prop :=
  ∀ (σ : Type) (W : SWorld σ) (n : Nat) (cls : Ref) (s : σ),
    let r := find W n cls s
    Then (attrSeq W cls "__mro__" s) r fun bases s0 =>
      let size := (W.reg s0).length
      ∀ i types s1, Asked W cls bases size i types s0 s1 →
        ((W.reg s1).length ≠ size → r = (.error (.named "RuntimeError" "dictionary changed size during iteration"), s1)) ∧
        ((W.reg s1).length = size → ∀ typ, (W.reg s1)[i]?.map Prod.fst = some typ → Stops (relatedS W cls bases typ s1) r) ∧
        ((W.reg s1).length = size → i = size →
          Then (composeRest W n cls bases types s1) r fun mro s =>
          Then (loop W cls mro s) r fun m s =>
            (m = none → r = (.ok W.none, s)) ∧
            (∀ t, m = some t → r = (.ok (((W.reg s).lookup t).getD W.none), s)))

/-- The loop of `_find_impl`: the match is the first class of the MRO that has an implementation. Only when the next class
`t` of the MRO has one too, and neither is in `cls.__mro__`, read once for each, `issubclass(match, t)` is asked: false is
the `RuntimeError` with both formatted. No other class is looked at. -/
def FindLoopIs (loop : {σ : Type} → SWorld σ → Ref → List Ref → EM σ (Option Ref)) : Prop :=
  ∀ (σ : Type) (W : SWorld σ) (cls : Ref) (mro : List Ref) (s : σ),
    let r := loop W cls mro s
    let has (t : Ref) : Bool := ((W.reg s).lookup t).isSome
    ((∀ t ∈ mro, has t = false) → r = (.ok none, s)) ∧
    ∀ pre m post, mro = pre ++ m :: post → (∀ t ∈ pre, has t = false) → has m = true →
      (post = [] → r = (.ok (some m), s)) ∧
      ∀ t ts, post = t :: ts →
        (has t = false → r = (.ok (some m), s)) ∧
        (has t = true → Then (attrSeq W cls "__mro__" s) r fun l s =>
          (t ∈ l → r = (.ok (some m), s)) ∧
          (t ∉ l → Then (attrSeq W cls "__mro__" s) r fun l s =>
            (m ∈ l → r = (.ok (some m), s)) ∧
            (m ∉ l → Then (W.issubclass m t s) r fun sub s =>
              (sub = true → r = (.ok (some m), s)) ∧
              (sub = false → Then (W.format m s) r fun a s => Then (W.format t s) r fun b s =>
                r = (.error (.named "RuntimeError" ("Ambiguous dispatch: " ++ a ++ " or " ++ b)), s)))))

/-- `dispatch(cls)`, on every path and in every world, for any object `cls`.

* When there is a token and it is not `get_cache_token()` now, the cache is emptied and the token replaced.
* `dispatch_cache[cls]` makes a weak reference to `cls` and hashes it: an exception of that, a `TypeError` for an `int` or a
  `set`, is the outcome, unless it is a `KeyError`. A cached implementation is the result.
* Otherwise the implementation is the one registered for `cls` itself, or what `_find_impl` gives, whose exception is the
  outcome, with nothing stored.
* The implementation is stored in the cache as it is after that, and returned, whatever `_find_impl` ran: when user code in it
  registered something and so emptied the cache, the implementation found before is stored all the same. -/
def DispatchIs (disp find : {σ : Type} → SWorld σ → Nat → Ref → EM σ Ref) : Prop :=
  ∀ (σ : Type) (W : SWorld σ) (n : Nat) (cls : Ref) (s : σ),
    let r := disp W n cls s
    let rest (s : σ) : Prop :=
      let store (i : Ref) (s : σ) : Prop := Then (W.weakKey cls s) r fun _ s =>
        r = (.ok i, W.setVars { W.vars s with cache := regSet (W.vars s).cache cls i } s)
      let miss (s : σ) : Prop :=
        (∀ i, (W.reg s).lookup cls = some i → store i s) ∧
        ((W.reg s).lookup cls = none → Then (find W n cls s) r store)
      (∀ e s1, W.weakKey cls s = (.error e, s1) →
        (W.isKey e = false → r = (.error e, s1)) ∧ (W.isKey e = true → miss s1)) ∧
      (∀ s1, W.weakKey cls s = (.ok (), s1) →
        (∀ i, (W.vars s1).cache.lookup cls = some i → r = (.ok i, s1)) ∧ ((W.vars s1).cache.lookup cls = none → miss s1))
    (((W.vars s).token = none ∨ (W.vars s).token = some (W.abcToken s)) → rest s) ∧
    (∀ t, (W.vars s).token = some t → t ≠ W.abcToken s →
      rest (W.setVars { W.vars s with cache := [], token := some (W.abcToken s) } s))

def DispatchBody : Prop :=
  DispatchIs (fun {_} W n c => dispatchE W n c) (fun {_} W n c => findImplS W n c) ∧
  FindIs (fun {_} W n c => findImplS W n c) (fun {_} W c l => findLoopS W c none l) ∧
  FindLoopIs (fun {_} W c l => findLoopS W c none l)

theorem findLoopS_none (W : SWorld σ) (cls : Ref) (s : σ) : ∀ (pre post : List Ref),
    (∀ t ∈ pre, ((W.reg s).lookup t).isSome = false) → findLoopS W cls none (pre ++ post) s = findLoopS W cls none post s
  | [], _, _ => rfl
  | t :: pre, post, h => by
    have ht : (W.vars s).has t = false := h t (by simp)
    simp only [List.cons_append, findLoopS, bind_run, SWorld.get, ht, Bool.false_eq_true, ite_false]
    exact findLoopS_none W cls s pre post fun t ht => h t (List.mem_cons_of_mem _ ht)

theorem findLoop_is : FindLoopIs (fun {_} W c l => findLoopS W c none l) := by
  intro σ W cls mro s
  refine ⟨fun h => ?_, fun pre m post hm hp hh => ?_⟩
  · have := findLoopS_none W cls s mro [] h
    rw [List.append_nil] at this
    exact this
  have hm' : (W.vars s).has m = true := hh
  have h0 : findLoopS W cls none mro s = findLoopS W cls (some m) post s := by
    rw [hm, findLoopS_none W cls s pre _ hp]
    simp only [findLoopS, bind_run, SWorld.get, hm', ite_true]
  refine ⟨fun h => by subst h; exact h0, fun t ts h => ?_⟩
  subst h
  refine ⟨fun ht => ?_, fun ht => ?_⟩
  · have ht : (W.vars s).has t = false := ht
    refine h0.trans ?_
    simp only [findLoopS, bind_run, SWorld.get, ht, Bool.not_false, ite_true, pure_run, Bool.false_eq_true, ite_false]
  have ht : (W.vars s).has t = true := ht
  have h1 : findLoopS W cls none mro s = (attrSeq W cls "__mro__" >>= fun l => (do
      if ← (do
          if t ∈ l then pure false
          else if m ∈ (← attrSeq W cls "__mro__") then pure false
          else pure (!(← W.issubclass m t))) then
        let a ← W.format m
        let b ← W.format t
        raise (.named "RuntimeError" s!"Ambiguous dispatch: {a} or {b}")
      else pure (some m) : EM σ (Option Ref))) s := by
    refine h0.trans ?_
    simp only [findLoopS, bind_run, SWorld.get, ht, Bool.not_true, Bool.false_eq_true, ite_false]
    rcases attrSeq W cls "__mro__" s with ⟨_ | _, _⟩ <;> rfl
  refine then_run h1 fun l s1 _ hr => ⟨fun hl => ?_, fun hl => ?_⟩
  · refine hr.trans ?_
    simp only [bind_run, if_pos hl, pure_run, Bool.false_eq_true, ite_false]
  have h2 := hr.trans (c := (attrSeq W cls "__mro__" >>= fun l => (do
      if ← (do
          if m ∈ l then pure false
          else pure (!(← W.issubclass m t))) then
        let a ← W.format m
        let b ← W.format t
        raise (.named "RuntimeError" s!"Ambiguous dispatch: {a} or {b}")
      else pure (some m) : EM σ (Option Ref))) s1) (by
    simp only [bind_run, if_neg hl]
    rcases attrSeq W cls "__mro__" s1 with ⟨_ | _, _⟩ <;> rfl)
  refine then_run h2 fun l s2 _ hr => ⟨fun hl => ?_, fun hl => ?_⟩
  · refine hr.trans ?_
    simp only [bind_run, if_pos hl, pure_run, Bool.false_eq_true, ite_false]
  have h3 := hr.trans (c := (W.issubclass m t >>= fun sub => (do
      if !sub then
        let a ← W.format m
        let b ← W.format t
        raise (.named "RuntimeError" s!"Ambiguous dispatch: {a} or {b}")
      else pure (some m) : EM σ (Option Ref))) s2) (by
    simp only [bind_run, if_neg hl]
    rcases W.issubclass m t s2 with ⟨_ | _, _⟩ <;> rfl)
  refine then_run h3 fun sub s3 _ hr => ⟨fun h => by subst h; exact hr, fun h => ?_⟩
  subst h
  exact then_run hr fun a s4 _ hr => then_run hr fun b s5 _ hr => hr.trans
    (congrArg (fun m => ((.error (.named "RuntimeError" m) : Py (Option Ref)), s5)) (by simp [toString, String.append_assoc]))

/-- The comprehension over the live view from the key `i` on, once `types` are picked. -/
theorem relatedLive_run (W : SWorld σ) (cls : Ref) (bases : List Ref) (size : Nat) (s0 : σ)
    (i : Nat) (types : List Ref) (s1 : σ) (h : Asked W cls bases size i types s0 s1) : ∀ k, i ≤ size ∧
    relatedLive W cls bases size (i + k) 0 s0 =
      (do let r ← relatedLive W cls bases size k i; pure (types ++ r) : EM σ (List Ref)) s1 := by
  induction h with
  | start =>
    intro k
    refine ⟨Nat.zero_le _, ?_⟩
    rw [Nat.zero_add, bind_run]
    rcases relatedLive W cls bases size k 0 _ with ⟨_ | _, _⟩ <;> rfl
  | @next i types s s1 s2 typ b h1 h2 h3 h4 ih =>
    intro k
    have hi : i < size := by
      rw [← h2]
      apply Classical.byContradiction
      intro hc
      rw [List.getElem?_eq_none (by omega)] at h3
      cases h3
    refine ⟨hi, ?_⟩
    rw [show i + 1 + k = i + (k + 1) by omega, (ih (k + 1)).2]
    have h2' : (W.vars s1).registry.length = size := h2
    have h3' : Option.map Prod.fst ((W.vars s1).registry[i]?) = some typ := h3
    simp only [relatedLive, nextKey, bind_run, SWorld.get, h2', ne_eq, not_true_eq_false, ite_false, h3', pure_run, h4]
    rcases relatedLive W cls bases size k (i + 1) s2 with ⟨_ | r, s3⟩
    · rfl
    · cases b <;> simp [pure_run]

theorem find_is : FindIs (fun {_} W n c => findImplS W n c) (fun {_} W c l => findLoopS W c none l) := by
  intro σ W n cls s
  have h0 : findImplS W n cls s = (attrSeq W cls "__mro__" >>= fun bases => do
      let size := (← W.get).registry.length
      let types ← relatedLive W cls bases size (size + 1) 0
      let mro ← composeRest W n cls bases types
      let m ← findLoopS W cls none mro
      pure ((← W.get).implOf m W.none)) s := by
    simp only [findImplS, composeS, bind_run, SWorld.get]
    rcases attrSeq W cls "__mro__" s with ⟨_ | bases, s0⟩
    · rfl
    simp only []
    rcases relatedLive W cls bases _ _ 0 s0 with ⟨_ | types, s1⟩ <;> rfl
  refine then_run h0 fun bases s0 _ hr i types s1 h => ?_
  have hsz : (W.reg s0).length = (W.vars s0).registry.length := rfl
  obtain ⟨hi, _⟩ := relatedLive_run W cls bases _ s0 i types s1 h 0
  have h1 := (relatedLive_run W cls bases _ s0 i types s1 h ((W.reg s0).length - i + 1)).2
  rw [show i + ((W.reg s0).length - i + 1) = (W.reg s0).length + 1 by omega] at h1
  have hr : (fun {_} W n c => findImplS W n c : {σ : Type} → SWorld σ → Nat → Ref → EM σ Ref) W n cls s =
      (do
        let r ← relatedLive W cls bases (W.reg s0).length ((W.reg s0).length - i + 1) i
        let mro ← composeRest W n cls bases (types ++ r)
        let m ← findLoopS W cls none mro
        pure ((← W.get).implOf m W.none) : EM σ Ref) s1 := by
    refine hr.trans ?_
    simp only [bind_run, SWorld.get, ← hsz, h1]
    rcases relatedLive W cls bases _ _ i s1 with ⟨_ | r, s2⟩ <;> rfl
  generalize (W.reg s0).length = size at *
  refine ⟨fun hn => ?_, fun hn typ ht e s2 he => ?_, fun hn hs => ?_⟩
  · have hn' : ¬(W.vars s1).registry.length = size := hn
    refine hr.trans ?_
    simp only [relatedLive, nextKey, bind_run, SWorld.get, hn', ne_eq, not_false_eq_true, ite_true, raise_run]
    rfl
  · have hn' : (W.vars s1).registry.length = size := hn
    have ht' : Option.map Prod.fst ((W.vars s1).registry[i]?) = some typ := ht
    refine hr.trans ?_
    simp only [relatedLive, nextKey, bind_run, SWorld.get, hn', ne_eq, not_true_eq_false, ite_false, ht', pure_run, he]
  · have hn' : (W.vars s1).registry.length = size := hn
    have ht' : Option.map Prod.fst ((W.vars s1).registry[i]?) = none := by
      rw [List.getElem?_eq_none (by omega)]; rfl
    have hr := hr.trans (c := (composeRest W n cls bases types >>= fun mro => findLoopS W cls none mro >>= fun m => do
        pure ((← W.get).implOf m W.none)) s1) (by
      simp only [relatedLive, nextKey, bind_run, SWorld.get, hn', ne_eq, not_true_eq_false, ite_false, ht', pure_run,
        List.append_nil])
    exact then_run hr fun mro s2 _ hr => then_run hr fun m s3 _ hr => ⟨fun hm => by subst hm; exact hr,
      fun t hm => by subst hm; exact hr⟩

theorem dispatch_is : DispatchIs (fun {_} W n c => dispatchE W n c) (fun {_} W n c => findImplS W n c) := by
  intro σ W n cls s
  let main : EM σ Ref := tryE (do
      W.weakKey cls
      match (← W.get).cache.lookup cls with
      | some i => pure i
      | none => raise (.keyError "")) W.isKey (do
      let impl ← (do
        match (← W.get).registry.lookup cls with
        | some i => pure i
        | none => findImplS W n cls)
      W.weakKey cls
      W.put (fun v => { v with cache := regSet v.cache cls impl })
      pure impl)
  have key : ∀ (r : Py Ref × σ) (s : σ), r = main s →
      let store (i : Ref) (s : σ) : Prop := Then (W.weakKey cls s) r fun _ s =>
        r = (.ok i, W.setVars { W.vars s with cache := regSet (W.vars s).cache cls i } s)
      let miss (s : σ) : Prop :=
        (∀ i, (W.reg s).lookup cls = some i → store i s) ∧
        ((W.reg s).lookup cls = none → Then (findImplS W n cls s) r store)
      (∀ e s1, W.weakKey cls s = (.error e, s1) →
        (W.isKey e = false → r = (.error e, s1)) ∧ (W.isKey e = true → miss s1)) ∧
      (∀ s1, W.weakKey cls s = (.ok (), s1) →
        (∀ i, (W.vars s1).cache.lookup cls = some i → r = (.ok i, s1)) ∧ ((W.vars s1).cache.lookup cls = none → miss s1)) := by
    intro r s hr store miss
    have hmiss : ∀ s1, r = (do
        let impl ← (do
          match (← W.get).registry.lookup cls with
          | some i => pure i
          | none => findImplS W n cls)
        W.weakKey cls
        W.put (fun v => { v with cache := regSet v.cache cls impl })
        pure impl : EM σ Ref) s1 → miss s1 := by
      intro s1 hr
      refine ⟨fun i hi => ?_, fun hi => ?_⟩
      · have hi : (W.vars s1).registry.lookup cls = some i := hi
        have hr := hr.trans (c := (W.weakKey cls >>= fun _ => do
            W.put (fun v => { v with cache := regSet v.cache cls i })
            pure i) s1) (by simp only [bind_run, SWorld.get, hi, pure_run])
        exact then_run hr fun _ s2 _ hr => hr
      · have hi : (W.vars s1).registry.lookup cls = none := hi
        have hr := hr.trans (c := (findImplS W n cls >>= fun i => W.weakKey cls >>= fun _ => do
            W.put (fun v => { v with cache := regSet v.cache cls i })
            pure i) s1) (by simp only [bind_run, SWorld.get, hi])
        exact then_run hr fun i s2 _ hr => then_run hr fun _ s3 _ hr => hr
    refine ⟨fun e s1 h => ⟨fun he => ?_, fun he => hmiss s1 ?_⟩, fun s1 h => ⟨fun i hi => ?_, fun hi => hmiss s1 ?_⟩⟩
    all_goals refine hr.trans ?_
    · simp only [main, tryE_run, bind_run, h, he, Bool.false_eq_true, ite_false]
    · simp only [main, tryE_run, bind_run, h, he, ite_true]
    · simp only [main, tryE_run, bind_run, h, SWorld.get, hi, pure_run]
    · simp only [main, tryE_run, bind_run, h, SWorld.get, hi, raise_run, W.key_key, ite_true]
  refine ⟨fun h => key _ s ?_, fun t h ht => key _ _ ?_⟩
  · show dispatchE W n cls s = main s
    simp only [dispatchE, bind_run, SWorld.get]
    rcases h with h | h
    · simp only [h, pure_run]; rfl
    · simp only [h, bind_run, SWorld.now, ne_eq, not_true_eq_false, ite_false, pure_run]; rfl
  · show dispatchE W n cls s = main _
    simp only [dispatchE, bind_run, SWorld.get, SWorld.now, h, ne_eq, ht, not_false_eq_true, ite_true, SWorld.put, pure_run]
    rfl

theorem dispatchBody_proven : DispatchBody := ⟨dispatch_is, find_is, findLoop_is⟩

/-! ### Only the mirrors -/

theorem findLoop_unique {l : {σ : Type} → SWorld σ → Ref → List Ref → EM σ (Option Ref)} (hf : FindLoopIs l) (W : SWorld σ)
    (cls : Ref) (mro : List Ref) (s : σ) : l W cls mro s = findLoopS W cls none mro s := by
  obtain ⟨f1, f2⟩ := hf σ W cls mro s
  obtain ⟨m1, m2⟩ := findLoop_is σ W cls mro s
  have split : ∀ mro : List Ref, (∀ t ∈ mro, ((W.reg s).lookup t).isSome = false) ∨ ∃ pre m post, mro = pre ++ m :: post ∧
      (∀ t ∈ pre, ((W.reg s).lookup t).isSome = false) ∧ ((W.reg s).lookup m).isSome = true := by
    intro mro
    induction mro with
    | nil => exact .inl (by simp)
    | cons x xs ih =>
      rcases hx : ((W.reg s).lookup x).isSome
      · rcases ih with ih | ⟨pre, m, post, h1, h2, h3⟩
        · exact .inl fun t ht => (List.mem_cons.1 ht).elim (fun h => h ▸ hx) (ih t)
        · exact .inr ⟨x :: pre, m, post, by rw [h1]; rfl, fun t ht => (List.mem_cons.1 ht).elim (fun h => h ▸ hx) (h2 t), h3⟩
      · exact .inr ⟨[], x, xs, rfl, by simp, hx⟩
  rcases split mro with h | ⟨pre, m, post, h1, h2, h3⟩
  · exact (f1 h).trans (m1 h).symm
  obtain ⟨f3, f4⟩ := f2 pre m post h1 h2 h3
  obtain ⟨m3, m4⟩ := m2 pre m post h1 h2 h3
  rcases post with _ | ⟨t, ts⟩
  · exact (f3 rfl).trans (m3 rfl).symm
  obtain ⟨f5, f6⟩ := f4 t ts rfl
  obtain ⟨m5, m6⟩ := m4 t ts rfl
  rcases ht : ((W.reg s).lookup t).isSome
  · exact (f5 ht).trans (m5 ht).symm
  refine then_det (f6 ht) (m6 ht) ?_; intro l1 _ _ h h'
  by_cases hl : t ∈ l1
  · exact (h.1 hl).trans (h'.1 hl).symm
  refine then_det (h.2 hl) (h'.2 hl) ?_; intro l2 _ _ h h'
  by_cases hl : m ∈ l2
  · exact (h.1 hl).trans (h'.1 hl).symm
  refine then_det (h.2 hl) (h'.2 hl) ?_; intro sub _ _ h h'
  cases sub
  · refine then_det (h.2 rfl) (h'.2 rfl) ?_; intro _ _ _ h h'
    refine then_det h h' ?_; intro _ _ _ h h'
    exact h.trans h'.symm
  · exact (h.1 rfl).trans (h'.1 rfl).symm

/-- The questions to the keys end: with another number of keys, with an exception, or after the last key. -/
theorem asked_or (W : SWorld σ) (cls : Ref) (bases : List Ref) (size : Nat) (s0 : σ) : ∀ (k i : Nat) (types : List Ref) (s1 : σ),
    k + i = size → Asked W cls bases size i types s0 s1 → ∃ j types s2, Asked W cls bases size j types s0 s2 ∧
      ((W.reg s2).length ≠ size ∨ (W.reg s2).length = size ∧
        (j = size ∨ ∃ typ e s3, (W.reg s2)[j]?.map Prod.fst = some typ ∧ relatedS W cls bases typ s2 = (.error e, s3)))
  | 0, i, types, s1, hk, h => ⟨i, types, s1, h, by
      by_cases hn : (W.reg s1).length = size
      · exact .inr ⟨hn, .inl (by omega)⟩
      · exact .inl hn⟩
  | k + 1, i, types, s1, hk, h => by
    by_cases hn : (W.reg s1).length = size
    · have hi : i < (W.reg s1).length := by omega
      have ht : (W.reg s1)[i]?.map Prod.fst = some ((W.reg s1)[i]).1 := by rw [List.getElem?_eq_getElem hi]; rfl
      rcases hr : relatedS W cls bases ((W.reg s1)[i]).1 s1 with ⟨e | b, s2⟩
      · exact ⟨i, types, s1, h, .inr ⟨hn, .inr ⟨_, e, s2, ht, hr⟩⟩⟩
      · exact asked_or W cls bases size s0 k (i + 1) _ s2 (by omega) (.next h hn ht hr)
    · exact ⟨i, types, s1, h, .inl hn⟩

theorem find_unique {f : {σ : Type} → SWorld σ → Nat → Ref → EM σ Ref} {l : {σ : Type} → SWorld σ → Ref → List Ref → EM σ (Option Ref)}
    (hf : FindIs f l) (hl : FindLoopIs l) (W : SWorld σ) (n : Nat) (cls : Ref) (s : σ) : f W n cls s = findImplS W n cls s := by
  refine then_det (hf σ W n cls s) (find_is σ W n cls s) ?_; intro bases s0 _ h h'
  obtain ⟨j, types, s1, ha, hc⟩ := asked_or W cls bases _ s0 _ 0 [] s0 (Nat.add_zero _) .start
  obtain ⟨f1, f2, f3⟩ := h j types s1 ha
  obtain ⟨m1, m2, m3⟩ := h' j types s1 ha
  rcases hc with hn | ⟨hn, hj | ⟨typ, e, s2, ht, he⟩⟩
  · exact (f1 hn).trans (m1 hn).symm
  · refine then_det (f3 hn hj) (m3 hn hj) ?_; intro mro s2 _ h h'
    simp only [findLoop_unique hl] at h
    refine then_det h h' ?_; intro m s3 _ h h'
    rcases m with _ | t
    · exact (h.1 rfl).trans (h'.1 rfl).symm
    · exact (h.2 t rfl).trans (h'.2 t rfl).symm
  · exact (f2 hn typ ht e s2 he).trans (m2 hn typ ht e s2 he).symm

theorem dispatch_unique {d f : {σ : Type} → SWorld σ → Nat → Ref → EM σ Ref}
    {l : {σ : Type} → SWorld σ → Ref → List Ref → EM σ (Option Ref)} (hd : DispatchIs d f) (hf : FindIs f l) (hl : FindLoopIs l)
    (W : SWorld σ) (n : Nat) (cls : Ref) (s : σ) : d W n cls s = dispatchE W n cls s := by
  obtain ⟨f1, f2⟩ := hd σ W n cls s
  obtain ⟨m1, m2⟩ := dispatch_is σ W n cls s
  simp only [find_unique hf hl] at f1 f2
  have rest : ∀ {R R' : Py Ref × σ} {s : σ},
      ((∀ e s1, W.weakKey cls s = (.error e, s1) → (W.isKey e = false → R = (.error e, s1)) ∧ (W.isKey e = true →
          (∀ i, (W.reg s1).lookup cls = some i → Then (W.weakKey cls s1) R fun _ s =>
            R = (.ok i, W.setVars { W.vars s with cache := regSet (W.vars s).cache cls i } s)) ∧
          ((W.reg s1).lookup cls = none → Then (findImplS W n cls s1) R fun i s => Then (W.weakKey cls s) R fun _ s =>
            R = (.ok i, W.setVars { W.vars s with cache := regSet (W.vars s).cache cls i } s)))) ∧
        (∀ s1, W.weakKey cls s = (.ok (), s1) → (∀ i, (W.vars s1).cache.lookup cls = some i → R = (.ok i, s1)) ∧
          ((W.vars s1).cache.lookup cls = none →
          (∀ i, (W.reg s1).lookup cls = some i → Then (W.weakKey cls s1) R fun _ s =>
            R = (.ok i, W.setVars { W.vars s with cache := regSet (W.vars s).cache cls i } s)) ∧
          ((W.reg s1).lookup cls = none → Then (findImplS W n cls s1) R fun i s => Then (W.weakKey cls s) R fun _ s =>
            R = (.ok i, W.setVars { W.vars s with cache := regSet (W.vars s).cache cls i } s))))) →
      ((∀ e s1, W.weakKey cls s = (.error e, s1) → (W.isKey e = false → R' = (.error e, s1)) ∧ (W.isKey e = true →
          (∀ i, (W.reg s1).lookup cls = some i → Then (W.weakKey cls s1) R' fun _ s =>
            R' = (.ok i, W.setVars { W.vars s with cache := regSet (W.vars s).cache cls i } s)) ∧
          ((W.reg s1).lookup cls = none → Then (findImplS W n cls s1) R' fun i s => Then (W.weakKey cls s) R' fun _ s =>
            R' = (.ok i, W.setVars { W.vars s with cache := regSet (W.vars s).cache cls i } s)))) ∧
        (∀ s1, W.weakKey cls s = (.ok (), s1) → (∀ i, (W.vars s1).cache.lookup cls = some i → R' = (.ok i, s1)) ∧
          ((W.vars s1).cache.lookup cls = none →
          (∀ i, (W.reg s1).lookup cls = some i → Then (W.weakKey cls s1) R' fun _ s =>
            R' = (.ok i, W.setVars { W.vars s with cache := regSet (W.vars s).cache cls i } s)) ∧
          ((W.reg s1).lookup cls = none → Then (findImplS W n cls s1) R' fun i s => Then (W.weakKey cls s) R' fun _ s =>
            R' = (.ok i, W.setVars { W.vars s with cache := regSet (W.vars s).cache cls i } s))))) → R = R' := by
    intro R R' s h h'
    have miss : ∀ {s1 : σ},
        ((∀ i, (W.reg s1).lookup cls = some i → Then (W.weakKey cls s1) R fun _ s =>
            R = (.ok i, W.setVars { W.vars s with cache := regSet (W.vars s).cache cls i } s)) ∧
          ((W.reg s1).lookup cls = none → Then (findImplS W n cls s1) R fun i s => Then (W.weakKey cls s) R fun _ s =>
            R = (.ok i, W.setVars { W.vars s with cache := regSet (W.vars s).cache cls i } s))) →
        ((∀ i, (W.reg s1).lookup cls = some i → Then (W.weakKey cls s1) R' fun _ s =>
            R' = (.ok i, W.setVars { W.vars s with cache := regSet (W.vars s).cache cls i } s)) ∧
          ((W.reg s1).lookup cls = none → Then (findImplS W n cls s1) R' fun i s => Then (W.weakKey cls s) R' fun _ s =>
            R' = (.ok i, W.setVars { W.vars s with cache := regSet (W.vars s).cache cls i } s))) → R = R' := by
      intro s1 h h'
      rcases hi : (W.reg s1).lookup cls with _ | i
      · refine then_det (h.2 hi) (h'.2 hi) ?_; intro i _ _ h h'
        refine then_det h h' ?_; intro _ _ _ h h'
        exact h.trans h'.symm
      · refine then_det (h.1 i hi) (h'.1 i hi) ?_; intro _ _ _ h h'
        exact h.trans h'.symm
    rcases hw : W.weakKey cls s with ⟨e | u, s1⟩
    · rcases he : W.isKey e
      · exact ((h.1 e s1 hw).1 he).trans ((h'.1 e s1 hw).1 he).symm
      · exact miss ((h.1 e s1 hw).2 he) ((h'.1 e s1 hw).2 he)
    · rcases hc : (W.vars s1).cache.lookup cls with _ | i
      · exact miss ((h.2 s1 hw).2 hc) ((h'.2 s1 hw).2 hc)
      · exact ((h.2 s1 hw).1 i hc).trans ((h'.2 s1 hw).1 i hc).symm
  rcases ht : (W.vars s).token with _ | t
  · exact rest (f1 (.inl ht)) (m1 (.inl ht))
  · by_cases hk : t = W.abcToken s
    · subst hk
      exact rest (f1 (.inr ht)) (m1 (.inr ht))
    · exact rest (f2 t ht hk) (m2 t ht hk)

/-! ### Without such user code it is `_compose_mro` of the registry's keys -/

/-- `__mro__` and `__bases__` of classes are those of the type, `mro` and `bases`, and reading them runs nothing. -/
def Static (W : SWorld σ) (bases mro : Ref → List Ref) : Prop :=
  (∀ c s, attrSeq W c "__mro__" s = (.ok (mro c), s)) ∧ ∀ c s, attrSeq W c "__bases__" s = (.ok (bases c), s)

/-- The world of `_compose_mro` and `_c3_mro` (`EffC3.lean`) for the same tests. -/
def SWorld.classes (W : SWorld σ) (bases mro : Ref → List Ref) : CWorld σ where
  bases := bases
  mro := mro
  isSub := W.issubclass
  isAbc c := hasattr W.toEWorld c "__abstractmethods__"
  hasMro c := hasattr W.toEWorld c "__mro__"
  isAlias c := W.isinst c .genericAlias
  subclasses c := do W.seq (← W.call (← W.getattr c "__subclasses__") [] [])

/-- When `__mro__` and `__bases__` are the type's own and `is_related` registers nothing, `_compose_mro(cls, registry.keys())` as
`dispatch` runs it is `_compose_mro` of the list of the keys, the function `ComposeMroBody` and `C3MroBody` are about: the
other tests can still raise and change anything. -/
def ComposeOnKeys : Prop :=
  ∀ (σ : Type) (W : SWorld σ) (bases mro : Ref → List Ref), Static W bases mro →
    (∀ cls typ s, W.reg (relatedS W cls (mro cls) typ s).2 = W.reg s) → ∀ (n : Nat) (cls : Ref) (s : σ),
    composeS W n cls s = composeMroE (W.classes bases mro) n cls ((W.reg s).map Prod.fst) s

theorem bind_congr {α β : Type} (m : EM σ α) (f g : α → EM σ β) (h : ∀ a s, f a s = g a s) (s : σ) :
    (m >>= f) s = (m >>= g) s := by
  simp only [bind_run]
  rcases m s with ⟨_ | a, s1⟩
  · rfl
  · exact h a s1

theorem relatedS_static (W : SWorld σ) (bases mro : Ref → List Ref) (cls typ : Ref) :
    relatedS W cls (mro cls) typ = relatedE (W.classes bases mro) cls typ := rfl

theorem relatedLive_static (W : SWorld σ) (bases mro : Ref → List Ref) (cls : Ref) (keys : Registry Ref)
    (hk : ∀ typ s, W.reg (relatedS W cls (mro cls) typ s).2 = W.reg s) : ∀ (k i : Nat) (s : σ), k + i = keys.length → W.reg s = keys →
    relatedLive W cls (mro cls) keys.length (k + 1) i s = filterE (relatedE (W.classes bases mro) cls) ((keys.drop i).map Prod.fst) s
  | 0, i, s, hi, hs => by
    have hs' : (W.vars s).registry = keys := hs
    rw [List.drop_eq_nil_of_le (by omega)]
    simp only [relatedLive, nextKey, bind_run, SWorld.get, hs', ne_eq, not_true_eq_false, ite_false,
      List.getElem?_eq_none (show keys.length ≤ i by omega), Option.map_none, pure_run, List.map_nil, filterE]
  | k + 1, i, s, hi, hs => by
    have hs' : (W.vars s).registry = keys := hs
    have hlt : i < keys.length := by omega
    rw [List.drop_eq_getElem_cons hlt, relatedLive]
    simp only [nextKey, bind_run, SWorld.get, hs', ne_eq, not_true_eq_false, ite_false,
      List.getElem?_eq_getElem hlt, Option.map_some, pure_run, List.map_cons, filterE]
    have hq := hk keys[i].1 s
    rw [← relatedS_static W bases mro cls]
    rcases hr : relatedS W cls (mro cls) keys[i].1 s with ⟨_ | b, s1⟩
    · rfl
    · simp only []
      rw [hr] at hq
      rw [relatedLive_static W bases mro cls keys hk k (i + 1) s1 (by omega) (hq.trans hs)]

theorem strictBaseS_static (W : SWorld σ) (bases mro : Ref → List Ref) (hS : Static W bases mro) (typ : Ref) :
    ∀ (l : List Ref) (s : σ),
    strictBaseS W typ l s = (.ok (l.any (fun other => typ != other && (mro other).contains typ)), s)
  | [], s => rfl
  | o :: os, s => by
    simp only [strictBaseS, ite_run, bind_run, hS.1, strictBaseS_static W bases mro hS typ os, pure_run, List.any_cons]
    by_cases h1 : typ = o
    · simp [h1]
    · by_cases h2 : typ ∈ mro o <;> simp [h1, h2]

theorem filterE_pure {α : Type} (p : α → EM σ Bool) (q : α → Bool) (h : ∀ a s, p a s = (.ok (q a), s)) : ∀ (l : List α) (s : σ),
    filterE p l s = (.ok (l.filter q), s)
  | [], s => rfl
  | x :: xs, s => by
    simp only [filterE, bind_run, h, filterE_pure p q h xs, pure_run, List.filter_cons]

theorem foundS_static (W : SWorld σ) (bases mro : Ref → List Ref) (hS : Static W bases mro) (cls : Ref) (types : List Ref) :
    ∀ (subs : List Ref) (s : σ), foundS W cls (mro cls) types subs s =
      (do let l ← filterE (fun sub => if sub ∉ mro cls then W.issubclass cls sub else pure false) subs
          pure (l.map (fun sub => (mro sub).filter (fun s => types.contains s))) : EM σ _) s
  | [], s => rfl
  | sub :: subs, s => by
    simp only [foundS, filterE, bind_run]
    rcases (if sub ∉ mro cls then W.issubclass cls sub else pure false : EM σ Bool) s with ⟨_ | b, s1⟩
    · rfl
    cases b
    · simp only [Bool.false_eq_true, ite_false, foundS_static W bases mro hS cls types subs, bind_run]
      rcases filterE _ subs s1 with ⟨_ | _, _⟩ <;> rfl
    · simp only [ite_true, bind_run, hS.1, foundS_static W bases mro hS cls types subs]
      rcases filterE _ subs s1 with ⟨_ | _, _⟩ <;> rfl

theorem foundE_static (W : SWorld σ) (bases mro : Ref → List Ref) (hS : Static W bases mro) (cls t : Ref) (types : List Ref)
    (s : σ) : (do let subs ← W.seq (← W.call (← W.getattr t "__subclasses__") [] [])
                  foundS W cls (mro cls) types subs : EM σ _) s = foundE (W.classes bases mro) cls types t s := by
  show _ = ((do W.seq (← W.call (← W.getattr t "__subclasses__") [] []) : EM σ (List Ref)) >>= fun subs => do
    let subs ← filterE (fun sub => if sub ∉ mro cls then W.issubclass cls sub else pure false) subs
    pure (subs.map (fun sub => (mro sub).filter (fun s => types.contains s)))) s
  simp only [bind_run]
  rcases W.getattr t "__subclasses__" s with ⟨_ | f, s1⟩
  · rfl
  simp only []
  rcases W.call f [] [] s1 with ⟨_ | l, s2⟩
  · rfl
  simp only []
  rcases W.seq l s2 with ⟨_ | subs, s3⟩
  · rfl
  exact foundS_static W bases mro hS cls types subs s3

theorem growS_static (W : SWorld σ) (bases mro : Ref → List Ref) (hS : Static W bases mro) (cls : Ref) (types : List Ref) :
    ∀ (l acc : List Ref) (s : σ),
    growS W cls (mro cls) types acc l s = growE (W.classes bases mro) cls types acc l s
  | [], acc, s => rfl
  | t :: ts, acc, s => by
    have h : growS W cls (mro cls) types acc (t :: ts) s = ((do
        let subs ← W.seq (← W.call (← W.getattr t "__subclasses__") [] [])
        foundS W cls (mro cls) types subs : EM σ _) >>= fun found => growS W cls (mro cls) types (extendMro acc t found) ts) s := by
      simp only [growS, bind_run]
      rcases W.getattr t "__subclasses__" s with ⟨_ | f, s1⟩
      · rfl
      simp only []
      rcases W.call f [] [] s1 with ⟨_ | l, s2⟩
      · rfl
      simp only []
      rcases W.seq l s2 with ⟨_ | subs, s3⟩ <;> rfl
    rw [h, bind_run, foundE_static W bases mro hS]
    simp only [growE, bind_run]
    rcases foundE (W.classes bases mro) cls types t s with ⟨_ | found, s1⟩
    · rfl
    · exact growS_static W bases mro hS cls types ts _ s1

theorem boundaryS_static (W : SWorld σ) (bases mro : Ref → List Ref) (hS : Static W bases mro) (cls : Ref) :
    ∀ (l : List Ref) (i : Nat) (s : σ), i + l.length ≤ (bases cls).length →
    boundaryS W cls i l s =
      (do let b ← boundaryE (W.classes bases mro) (bases cls).length i l; pure (b : Int) : EM σ Int) s
  | [], i, s, _ => rfl
  | b :: bs, i, s, h => by
    simp only [List.length_cons] at h
    simp only [boundaryS, boundaryE, bind_run, SWorld.classes]
    rcases hasattr W.toEWorld b "__abstractmethods__" s with ⟨_ | c, s1⟩
    · rfl
    cases c
    · simp only [Bool.false_eq_true, ite_false]
      exact boundaryS_static W bases mro hS cls bs (i + 1) s1 (by omega)
    · simp only [ite_true, bind_run, hS.2, pure_run]
      rw [show (((bases cls).length : Int) - i) = (((bases cls).length - i : Nat) : Int) by omega]

theorem filterE_congr {α : Type} (p q : α → EM σ Bool) (h : ∀ a s, p a s = q a s) (l : List α) : filterE p l = filterE q l := by
  rw [show p = q from funext fun a => funext (h a)]

theorem c3MroS_static (W : SWorld σ) (bases mro : Ref → List Ref) (hS : Static W bases mro) : ∀ (n : Nat) (cls : Ref)
    (abcs : List Ref), c3MroS W n cls abcs = c3MroE (W.classes bases mro) n cls abcs
  | 0, _, _ => rfl
  | n + 1, cls, abcs => by
    funext s
    have hi : introducesS W cls = introducesE (W.classes bases mro) cls := by
      funext base s
      simp only [introducesS, introducesE, bind_run, SWorld.classes]
      rcases W.issubclass cls base s with ⟨_ | b, s1⟩
      · rfl
      cases b
      · rfl
      · simp only [ite_true, bind_run, hS.2]
    have ih : (fun l b => c3MroS W n b l) = (fun l b => c3MroE (W.classes bases mro) n b l) :=
      funext fun l => funext fun b => c3MroS_static W bases mro hS n b l
    have ih' : ∀ l, (fun b => c3MroS W n b l) = (fun b => c3MroE (W.classes bases mro) n b l) := fun l => congrFun ih l
    have hb : (W.classes bases mro).bases cls = bases cls := rfl
    simp only [c3MroS, c3MroE, bind_run, hS.2, hi, ih', hb,
      boundaryS_static W bases mro hS cls (bases cls).reverse 0 s (by simp)]
    rcases boundaryE (W.classes bases mro) (bases cls).length 0 (bases cls).reverse s with ⟨_ | k, s1⟩
    · rfl
    have hc : cut (bases cls) (k : Int) = k := by
      simp only [cut, show ¬((k : Int) < 0) by omega, ite_false, Int.toNat_natCast]
    simp only [pure_run, hc]

theorem composeOnKeys_proven : ComposeOnKeys := by
  intro σ W bases mro hS hk n cls s
  have hlen : (W.vars s).registry.length = (W.reg s).length := rfl
  simp only [composeS, composeMroE, bind_run, hS.1, SWorld.get, hlen]
  rw [relatedLive_static W bases mro cls (W.reg s) (hk cls) (W.reg s).length 0 s (by omega) rfl, List.drop_zero]
  rcases filterE (relatedE (W.classes bases mro) cls) _ s with ⟨_ | types, s1⟩
  · rfl
  simp only [composeRest, bind_run]
  rw [filterE_pure _ (fun t => !strictBase (W.classes bases mro) types t) (fun t s => by
    simp only [bind_run, strictBaseS_static W bases mro hS, pure_run]; rfl)]
  simp only [growS_static W bases mro hS, c3MroS_static W bases mro hS]

end

end PyLean.CoreLibs.Functools.Eff
