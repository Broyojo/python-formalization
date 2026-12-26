import PyLean.CoreLibs.Functools.EffPartial

/-! Proofs of the statements of `EffPartial.lean`. -/

namespace PyLean.CoreLibs.Functools.Eff

open PyLean PyLean.CoreLibs.Functools

section
variable {σ : Type}

theorem partialStore_is : PartialStoreIs (fun {_} W c f a k p m => storePartial W c f a k p m) := by
  intro σ W cls func args keywords ph mg s r
  have hR : r = storePartial W cls func args keywords ph mg s := rfl
  unfold storePartial at hR
  refine then_run hR ?_; intro self s1 _ hR
  refine then_run hR ?_; intro _ s2 _ hR
  refine then_run hR ?_; intro _ s3 _ hR
  refine then_run hR ?_; intro _ s4 _ hR
  refine then_run hR ?_; intro _ s5 _ hR
  refine then_run hR ?_; intro _ s6 _ hR
  exact hR

theorem bind_ok {α β : Type} {m : EM σ α} {f : α → EM σ β} {s s' : σ} {a : α} (h : m s = (.ok a, s')) :
    (m >>= f) s = f a s' := by rw [bind_run, h]

theorem bind_err {α β : Type} {m : EM σ α} {f : α → EM σ β} {s s' : σ} {e : PyExc} (h : m s = (.error e, s')) :
    (m >>= f) s = (.error e, s') := by rw [bind_run, h]

theorem bind_assoc_run {α β γ : Type} (m : EM σ α) (f : α → EM σ β) (g : β → EM σ γ) (s : σ) :
    ((m >>= f) >>= g) s = (m >>= fun a => f a >>= g) s := by
  simp only [bind_run]
  rcases m s with ⟨_ | _, _⟩ <;> rfl

theorem partialNew_is : PartialNewIs (fun {_} W c f a k => partialNewE W c f a k) := by
  intro σ W cls func args kw s0 P r tup kws rest
  -- the body once the base class is known
  let body (K : Kind) : EM σ Ref := do
    if args.getLast? = some (W.glob "Placeholder") then raise (.typeError trailingMsg) else
    if W.glob "Placeholder" ∈ kw.map (·.2) then raise (.typeError kwPhMsg) else
    if ← W.isinst func K then
      let ph ← W.getattr func "_phcount"
      let tot ← W.getattr func "args"
      let (tot, ph, merger) ← (do
        if args ≠ [] then
          let tot ← W.binop "+=" tot tup.1
          let tot ← (do if ← W.truth ph then mergeStored W func ph tot tup.1 args.length else pure tot)
          let (ph, merger) ← prepareE W tot
          pure (tot, ph, merger)
        else
          let merger ← W.getattr func "_merger"
          pure (tot, ph, merger))
      let stored ← W.getattr func "keywords"
      let keywords ← W.mergeDicts stored kws.1
      let func ← W.getattr func "func"
      storePartial W cls func tot keywords ph merger
    else
      let (ph, merger) ← prepareE W tup.1
      storePartial W cls func tup.1 kws.1 ph merger
  have hrest : ∀ (K : Kind) (s : σ), r = body K s → rest K s := by
    intro K s hR
    have memIff : W.glob "Placeholder" ∈ kw.map (·.2) ↔ ∃ k, (k, P) ∈ kw := by
      simp only [List.mem_map, Prod.exists, exists_eq_right]; rfl
    refine ⟨fun h => ?_, fun h h2 => ?_, fun h h2 => ?_⟩
    · rw [hR]; simp only [body, ite_run]; rw [if_pos h]; rfl
    · rw [hR]; simp only [body, ite_run]; rw [if_neg h, if_pos (memIff.2 h2)]; rfl
    · have h2' : ¬ W.glob "Placeholder" ∈ kw.map (·.2) := fun hc => by
        obtain ⟨k, hk⟩ := memIff.1 hc; exact h2 k hk
      simp only [body] at hR
      rw [if_neg h, if_neg h2'] at hR
      refine then_run hR ?_; intro nested s1 _ hR
      refine ⟨fun hn => ?_, fun hn => ?_⟩
      · subst hn
        simp only [Bool.false_eq_true, if_false] at hR
        refine then_run hR ?_; intro p s2 _ hR
        exact hR
      · subst hn
        simp only [if_true] at hR
        refine then_run hR ?_; intro ph s2 _ hR
        refine then_run hR ?_; intro stored s3 _ hR
        intro finish
        have hfin : ∀ tot ph merger s, r = (do
            let stored ← W.getattr func "keywords"
            let keywords ← W.mergeDicts stored kws.1
            let func ← W.getattr func "func"
            storePartial W cls func tot keywords ph merger : EM σ Ref) s → finish tot ph merger s := by
          intro tot ph merger s hR
          refine then_run hR ?_; intro d s2 _ hR
          refine then_run hR ?_; intro d s2 _ hR
          refine then_run hR ?_; intro d s2 _ hR
          exact hR
        refine ⟨fun ha => ?_, fun ha => ?_⟩
        · simp only [ha, ne_eq, not_true_eq_false, if_false] at hR
          rw [bind_assoc_run] at hR
          refine then_run hR ?_; intro merger s4 _ hR
          exact hfin _ _ _ _ hR
        · simp only [ha, ne_eq, not_false_eq_true, if_true] at hR
          rw [bind_assoc_run] at hR
          refine then_run hR ?_; intro tot s4 _ hR
          simp only [bind_assoc_run] at hR
          refine then_run hR ?_; intro hasPh s5 _ hR
          intro prepared
          have hprep : ∀ tot s, r = ((do
              let (ph, merger) ← prepareE W tot
              pure (tot, ph, merger) : EM σ (Ref × Ref × Ref)) >>= fun x => (do
            let stored ← W.getattr func "keywords"
            let keywords ← W.mergeDicts stored kws.1
            let func ← W.getattr func "func"
            storePartial W cls func x.1 keywords x.2.1 x.2.2 : EM σ Ref)) s → prepared tot s := by
            intro tot s hR
            rw [bind_assoc_run] at hR
            refine then_run hR ?_; intro p s2 _ hR
            exact hfin _ _ _ _ hR
          refine ⟨fun hp => ?_, fun hp => ?_⟩
          · subst hp
            simp only [Bool.false_eq_true, if_false] at hR
            exact hprep _ _ hR
          · subst hp
            simp only [if_true, mergeStored] at hR
            simp only [bind_assoc_run] at hR
            refine then_run hR ?_; intro c s6 _ hR
            simp only [bind_assoc_run] at hR
            refine then_run hR ?_; intro few s7 _ hR
            intro merged
            have hmerged : ∀ tot s, r = ((do
                let merger ← W.getattr func "_merger"
                let tot ← W.call merger [tot] []
                let gt ← W.cmp .gt (W.int args.length) ph
                if ← W.truth gt then
                  let rest ← W.sliceFrom tup.1 ph
                  W.binop "+=" tot rest
                else pure tot : EM σ Ref) >>= fun tot => ((do
              let (ph, merger) ← prepareE W tot
              pure (tot, ph, merger) : EM σ (Ref × Ref × Ref)) >>= fun x => (do
            let stored ← W.getattr func "keywords"
            let keywords ← W.mergeDicts stored kws.1
            let func ← W.getattr func "func"
            storePartial W cls func x.1 keywords x.2.1 x.2.2 : EM σ Ref))) s → merged tot s := by
              intro tot s hR
              simp only [bind_assoc_run] at hR
              refine then_run hR ?_; intro m s2 _ hR
              simp only [bind_assoc_run] at hR
              refine then_run hR ?_; intro tot s2 _ hR
              simp only [bind_assoc_run] at hR
              refine then_run hR ?_; intro c s2 _ hR
              simp only [bind_assoc_run] at hR
              refine then_run hR ?_; intro many s2 _ hR
              refine ⟨fun hm => ?_, fun hm => ?_⟩
              · subst hm
                simp only [Bool.false_eq_true, if_false] at hR
                exact hprep _ _ hR
              · subst hm
                simp only [if_true] at hR
                simp only [bind_assoc_run] at hR
                refine then_run hR ?_; intro beyond s2 _ hR
                refine then_run hR ?_; intro tot s2 _ hR
                exact hprep _ _ hR
            refine ⟨fun hf => ?_, fun hf => ?_⟩
            · subst hf
              simp only [Bool.false_eq_true, if_false] at hR
              exact hmerged _ _ hR
            · subst hf
              simp only [if_true] at hR
              intro one
              simp only [bind_assoc_run] at hR
              change r = _ at hR
              have hR : r = _ := hR
              rw [bind_run] at hR
              simp only [EWorld.make] at hR
              simp only [bind_assoc_run] at hR
              refine then_run hR ?_; intro d s8 _ hR
              simp only [bind_assoc_run] at hR
              refine then_run hR ?_; intro pad s9 _ hR
              refine then_run hR ?_; intro tot s10 _ hR
              exact hmerged _ _ hR
  have hR : r = ((do
    if ← W.issub cls .partialObj then
      if ← W.isCallable func then pure Kind.partialObj
      else raise (.typeError "the first argument must be callable")
    else if ← (do if ← W.isCallable func then pure true else hasattr W func "__get__") then pure Kind.partialmethodObj
    else
      let r ← W.repr func
      raise (.typeError s!"the first argument {r} must be a callable or a descriptor") : EM σ Kind) >>= body) kws.2 := rfl
  rw [bind_assoc_run] at hR
  refine then_run hR ?_; intro isP s _ hR
  refine ⟨fun h => ?_, fun h => ?_⟩
  · subst h
    simp only [if_true, bind_run, EWorld.isCallable] at hR
    refine ⟨fun hc => ?_, fun hc => ?_⟩
    · rw [hR]; simp only [hc, Bool.false_eq_true, if_false, raise_run]
    · exact hrest _ _ (by rw [hR]; simp only [hc, if_true, pure_run])
  · subst h
    simp only [Bool.false_eq_true, if_false, bind_run, EWorld.isCallable] at hR
    refine ⟨fun hc => ?_, fun hc => ⟨fun g s1 hg => ?_, fun e s1 hg => ⟨fun he => ?_, fun he => ?_⟩⟩⟩
    · exact hrest _ _ (by rw [hR]; simp only [hc, if_true, pure_run])
    · exact hrest _ _ (by
        rw [hR]; simp only [hc, Bool.false_eq_true, if_false, hasattr_true W _ _ _ _ _ hg, if_true, pure_run])
    · rw [hR]; simp only [hc, Bool.false_eq_true, if_false, hasattr_err W _ _ _ _ _ hg, he]
    · simp only [hc, Bool.false_eq_true, if_false, hasattr_err W _ _ _ _ _ hg, he, if_true, bind_run] at hR
      refine ⟨fun e s2 h2 => ?_, fun t s2 h2 => ?_⟩
      · rw [hR, h2]
      · rw [hR, h2]
        exact congrArg (fun m => ((.error (.typeError m) : Py Ref), s2)) (by simp [toString])

theorem partialNewBody_proven : PartialNewBody := ⟨partialNew_is, partialStore_is⟩

/-! ### `_partial_repr` -/

theorem item_ok {b : Bool} {f : Ref → EM σ String} {x : Ref} {t : String} {s s' : σ} (h : f x s = (.ok t, s')) :
    itemE b f x s = (.ok (some t), s') := by simp only [itemE, h]

theorem item_err {b : Bool} {f : Ref → EM σ String} {x : Ref} {e : PyExc} {s s' : σ} (hb : ¬(b = true ∧ e = .stopIteration))
    (h : f x s = (.error e, s')) : itemE b f x s = (.error e, s') := by simp only [itemE, h, if_neg hb]

theorem drain_ok (W : EWorld σ) (b : Bool) (f : Ref → EM σ String) (it : Ref) {ts : List String} {s s' : σ}
    (h : Drained W b f it ts s s') : ∀ n, ts.length + 1 ≤ n → drainE W b f it n s = (.ok ts, s') := by
  induction h with
  | done h1 =>
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
    simp only [drainE, bind_run]; rw [h1]; rfl
  | @cut x s s1 s' hb h1 h2 =>
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
    have h3 : itemE b f x s1 = (.ok none, s') := by simp only [itemE, h2, hb, true_and, if_true]
    simp only [drainE, bind_run]; rw [h1]; simp only [bind_run]; rw [h3]; rfl
  | more h1 h2 _ ih =>
    intro n hn
    simp only [List.length_cons] at hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [drainE, bind_run]; rw [h1]; simp only [bind_run]; rw [item_ok h2]; simp only [bind_run]; rw [ih m (by omega)]; rfl

theorem drain_err (W : EWorld σ) (b : Bool) (f : Ref → EM σ String) (it : Ref) {e : PyExc} {s s' : σ}
    (h : DrainFails W b f it e s s') : Gives (drainE W b f it) s (.error e, s') := by
  induction h with
  | next h1 =>
    refine ⟨1, fun n hn => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [drainE, bind_run]; rw [h1]
  | item hb h1 h2 =>
    refine ⟨1, fun n hn => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [drainE, bind_run]; rw [h1]; simp only [bind_run]; rw [item_err hb h2]
  | later h1 h2 _ ih =>
    obtain ⟨n0, ih⟩ := ih
    refine ⟨n0 + 1, fun n hn => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [drainE, bind_run]; rw [h1]; simp only [bind_run]; rw [item_ok h2]; simp only [bind_run]; rw [ih m (by omega)]

/-- One operation of a body with fuel, whose outcome is wanted for all large fuel from `N` on. -/
theorem gives_step {α β : Type} {F : Nat → EM σ β} {s0 : σ} {N : Nat} {m : EM σ α} {g : Nat → α → EM σ β} {s : σ}
    {k : α → σ → Prop} (hR : ∀ n, N ≤ n → F n s0 = (m >>= g n) s)
    (h : ∀ a s', (∀ n, N ≤ n → F n s0 = g n a s') → k a s') :
    (∀ e s', m s = (.error e, s') → Gives F s0 (.error e, s')) ∧ ∀ a s', m s = (.ok a, s') → k a s' := by
  refine ⟨fun e s' he => ⟨N, fun n hn => ?_⟩, fun a s' ha => h a s' fun n hn => ?_⟩
  · rw [hR n hn, bind_run, he]
  · rw [hR n hn, bind_run, ha]

theorem partialReprBody_proven : PartialReprBody := by
  refine ⟨?_, ?_⟩
  · intro σ W self s0 T G Next
    have hR : ∀ n, 0 ≤ n → partialReprE W self n s0 = (do
        let module ← W.getattr T "__module__"
        let qualname ← W.getattr T "__qualname__"
        let func ← W.getattr self "func"
        let r ← W.repr func
        let args ← W.getattr self "args"
        let it ← W.iter args
        let rs ← drainE W true W.repr it n
        let kws ← W.getattr self "keywords"
        let items ← W.getattr kws "items"
        let view ← W.call items [] []
        let it ← W.iter view
        let ks ← inGen (drainE W false (kwText W) it n)
        let m ← W.format module
        let q ← W.format qualname
        pure (m ++ "." ++ q ++ "(" ++ ", ".intercalate (r :: rs ++ ks) ++ ")") : EM σ String) s0 := fun _ _ => rfl
    refine gives_step hR ?_; intro m s1 hR
    refine gives_step hR ?_; intro q s2 hR
    refine gives_step hR ?_; intro f s3 hR
    refine gives_step hR ?_; intro fr s4 hR
    refine gives_step hR ?_; intro a s5 hR
    refine gives_step hR ?_; intro it s6 hR
    refine ⟨fun e s' h => ?_, fun rs s7 h => ?_⟩
    · obtain ⟨n0, h⟩ := drain_err W _ _ _ h
      exact ⟨n0, fun n hn => (hR n (Nat.zero_le _)).trans (bind_err (h n hn))⟩
    replace hR := fun n (hn : rs.length + 1 ≤ n) => (hR n (Nat.zero_le _)).trans (bind_ok (drain_ok W _ _ _ h n hn))
    refine gives_step hR ?_; intro k s8 hR
    refine gives_step hR ?_; intro i s9 hR
    refine gives_step hR ?_; intro v s10 hR
    refine gives_step hR ?_; intro it2 s11 hR
    refine ⟨fun e s' h => ?_, fun ks s12 h => ?_⟩
    · obtain ⟨n0, h⟩ := drain_err W _ _ _ h
      exact ⟨n0 + (rs.length + 1), fun n hn => (hR n (by omega)).trans (bind_err (inGen_err (h n (by omega))))⟩
    replace hR := fun n (hn : rs.length + 1 + (ks.length + 1) ≤ n) =>
      (hR n (by omega)).trans (bind_ok (inGen_ok (drain_ok W _ _ _ h n (by omega))))
    refine gives_step hR ?_; intro mt s13 hR
    refine gives_step hR ?_; intro qt s14 hR
    exact ⟨_, hR⟩
  · intro σ W item s r
    have hR : r = kwText W item s := rfl
    unfold kwText at hR
    refine then_run hR ?_; intro p s1 _ hR
    refine then_run hR ?_; intro t s2 _ hR
    refine then_run hR ?_; intro u s3 _ hR
    exact hR

/-! ### `partial.__setstate__` -/

theorem setstateBody_proven : SetstateBody := by
  intro σ W self state s r invalid
  have hR : r = setstateE W self state s := rfl
  unfold setstateE at hR
  refine then_run hR ?_; intro isT s1 _ hR
  refine ⟨fun h => ?_, fun h => ?_⟩
  · subst h; show r = _; rw [hR]; rfl
  subst h
  simp only [Bool.not_true, Bool.false_eq_true, if_false] at hR
  refine then_run hR ?_; intro n s2 _ hR
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [if_pos h] at hR
    refine then_run hR ?_; intro n s3 _ hR
    rw [hR]
    exact congrArg (fun m => ((.error (.typeError m) : Py Unit), s3)) (by simp [toString])
  rw [if_neg (not_not_intro h)] at hR
  refine then_run hR ?_; intro v s3 _ hR
  obtain ⟨func, args, kwds, ns⟩ := v
  intro func' args' kwds' ns'
  simp only [] at hR
  rw [bind_assoc_run, bind_run] at hR
  simp only [EWorld.isCallable] at hR
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · have hc : W.callable func s3 = false := hc
    show r = _
    rw [hR]; simp only [hc, Bool.not_false, if_true, bind_run, pure_run]; rfl
  have hc : W.callable func s3 = true := hc
  simp only [hc, Bool.not_true, Bool.false_eq_true, if_false] at hR
  rw [bind_assoc_run] at hR
  refine then_run hR ?_; intro ok s4 _ hR
  refine ⟨fun h => ?_, fun h => ?_⟩
  · subst h
    show r = _
    rw [hR]; simp only [Bool.not_false, if_true, bind_run, pure_run]; rfl
  subst h
  simp only [Bool.not_true, Bool.false_eq_true, if_false] at hR
  -- the part after the checks
  let tailE : EM σ Unit := do
    let trailing ← (do
      if ← W.truth args then
        let last ← W.item args (W.int (-1))
        pure (decide (last = W.glob "Placeholder"))
      else pure false)
    if trailing then raise (.typeError trailingMsg) else
    let (ph, merger) ← prepareE W args
    let args ← W.call (W.glob "tuple") [args] []
    let kwds ← (do
      if kwds = W.none then W.make .dict
      else if !(← W.isExactly kwds "dict") then W.call (W.glob "dict") [kwds] []
      else pure kwds)
    let ns ← (if ns = W.none then W.make .dict else pure ns)
    W.setattr self "__dict__" ns
    W.setattr self "func" func
    W.setattr self "args" args
    W.setattr self "keywords" kwds
    W.setattr self "_phcount" ph
    W.setattr self "_merger" merger
  intro valid
  have hvalid : ∀ s, r = tailE s → valid s := by
    intro s hR
    simp only [tailE] at hR
    rw [bind_assoc_run] at hR
    refine then_run hR ?_; intro some' s1 _ hR
    intro store
    have hstore : ∀ s, r = (do
        let (ph, merger) ← prepareE W args
        let args ← W.call (W.glob "tuple") [args] []
        let kwds ← (do
          if kwds = W.none then W.make .dict
          else if !(← W.isExactly kwds "dict") then W.call (W.glob "dict") [kwds] []
          else pure kwds)
        let ns ← (if ns = W.none then W.make .dict else pure ns)
        W.setattr self "__dict__" ns
        W.setattr self "func" func
        W.setattr self "args" args
        W.setattr self "keywords" kwds
        W.setattr self "_phcount" ph
        W.setattr self "_merger" merger : EM σ Unit) s → store s := by
      intro s hR
      refine then_run hR ?_; intro p s1 _ hR
      refine then_run hR ?_; intro args2 s2 _ hR
      intro set
      have hset : ∀ kwds s, r = (do
          let ns ← (if ns = W.none then W.make .dict else pure ns)
          W.setattr self "__dict__" ns
          W.setattr self "func" func
          W.setattr self "args" args2
          W.setattr self "keywords" kwds
          W.setattr self "_phcount" p.1
          W.setattr self "_merger" p.2 : EM σ Unit) s → set kwds s := by
        intro kwds s hR
        have hn : (if ns = W.none then W.make .dict else pure ns : EM σ Ref) s =
            (.ok (if ns = W.none then W.new .dict s else (ns, s)).1, (if ns = W.none then W.new .dict s else (ns, s)).2) := by
          simp only [ite_run]
          split <;> rfl
        rw [bind_run, hn] at hR
        show Then (W.setattr self "__dict__" (if ns = W.none then W.new .dict s else (ns, s)).1
          (if ns = W.none then W.new .dict s else (ns, s)).2) r _
        refine then_run hR ?_; intro _ s1 _ hR
        refine then_run hR ?_; intro _ s1 _ hR
        refine then_run hR ?_; intro _ s1 _ hR
        refine then_run hR ?_; intro _ s1 _ hR
        refine then_run hR ?_; intro _ s1 _ hR
        exact hR
      refine ⟨fun h => ?_, fun h h2 => ?_, fun h h2 => ?_⟩
      · have h : kwds = W.none := h
        rw [if_pos h] at hR
        exact hset _ _ hR
      · have h : ¬ kwds = W.none := h
        have h2 : W.typeOf kwds s2 = W.glob "dict" := h2
        rw [if_neg h, bind_assoc_run, bind_run] at hR
        simp only [EWorld.isExactly, h2, decide_true, Bool.not_true, Bool.false_eq_true, if_false] at hR
        exact hset _ _ hR
      · have h : ¬ kwds = W.none := h
        have h2 : ¬ W.typeOf kwds s2 = W.glob "dict" := h2
        rw [if_neg h, bind_assoc_run, bind_run] at hR
        simp only [EWorld.isExactly, h2, decide_false, Bool.not_false, if_true] at hR
        refine then_run hR ?_; intro k s3 _ hR
        exact hset _ _ hR
    refine ⟨fun h => ?_, fun h => ?_⟩
    · subst h
      exact hstore _ hR
    · subst h
      simp only [if_true] at hR
      rw [bind_assoc_run] at hR
      refine then_run hR ?_; intro last s2 _ hR
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rw [hR]; simp only [h, decide_true, bind_run, pure_run, if_true]; rfl
      · simp only [h, decide_false, bind_run, pure_run, Bool.false_eq_true, if_false] at hR
        exact hstore _ hR
  let nsE : EM σ Unit := do
    let bad ← (if ns ≠ W.none then (do pure (!(← W.isinst ns .dict))) else pure false)
    if bad then raise (.typeError invalidState) else tailE
  intro checkNs
  have hns : ∀ s, r = nsE s → checkNs s := by
    intro s hR
    simp only [nsE] at hR
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h : ns = W.none := h
      rw [if_neg (not_not_intro h)] at hR
      exact hvalid _ hR
    · have h : ns ≠ W.none := h
      rw [if_pos h, bind_assoc_run] at hR
      refine then_run hR ?_; intro ok s1 _ hR
      refine ⟨fun h => ?_, fun h => ?_⟩
      · subst h; show r = _; rw [hR]; rfl
      · subst h; exact hvalid _ hR
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h : kwds = W.none := h
    refine hns _ (hR.trans ?_)
    rw [if_neg (not_not_intro h)]
    rfl
  · have h : kwds ≠ W.none := h
    rw [if_pos h, bind_assoc_run, bind_assoc_run] at hR
    refine then_run hR ?_; intro ok s5 _ hR
    refine ⟨fun h => ?_, fun h => ?_⟩
    · subst h; show r = _; rw [hR]; rfl
    · subst h; exact hns _ hR

/-! ### `_unwrap_partialmethod` -/

theorem walk_gives {step : Ref → EM σ (Option Ref)} {f g : Ref} {s s' : σ} (h : Walk step f s g s') :
    Gives (fun n => whileE step n f) s (.ok g, s') := by
  induction h with
  | stop h1 =>
    refine ⟨1, fun n hn => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [whileE, bind_run]; rw [h1]; rfl
  | go h1 _ ih =>
    obtain ⟨n0, ih⟩ := ih
    refine ⟨n0 + 1, fun n hn => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [whileE, bind_run]; rw [h1]; exact ih m (by omega)

theorem walk_fails {step : Ref → EM σ (Option Ref)} {e : PyExc} {f : Ref} {s s' : σ} (h : WalkFails step e f s s') :
    Gives (fun n => whileE step n f) s (.error e, s') := by
  induction h with
  | here h1 =>
    refine ⟨1, fun n hn => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [whileE, bind_run]; rw [h1]
  | go h1 _ ih =>
    obtain ⟨n0, ih⟩ := ih
    refine ⟨n0 + 1, fun n hn => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [whileE, bind_run]; rw [h1]; exact ih m (by omega)

theorem round_gives (W : EWorld σ) {f g : Ref} {s s' : σ} (h : Round W f s g s') :
    Gives (fun n => unwrapRound W n f) s (.ok g, s') := by
  obtain ⟨f1, s1, f2, s2, h1, h2, h3⟩ := h
  obtain ⟨n1, h1⟩ := walk_gives h1
  obtain ⟨n2, h2⟩ := walk_gives h2
  obtain ⟨n3, h3⟩ := walk_gives h3
  refine ⟨n1 + n2 + n3, fun n hn => ?_⟩
  simp only [unwrapRound, bind_run, h1 n (by omega), h2 n (by omega), h3 n (by omega)]

theorem round_fails (W : EWorld σ) {e : PyExc} {f : Ref} {s s' : σ} (h : RoundFails W e f s s') :
    Gives (fun n => unwrapRound W n f) s (.error e, s') := by
  rcases h with h1 | ⟨f1, s1, h1, h2⟩ | ⟨f1, s1, f2, s2, h1, h2, h3⟩
  · obtain ⟨n1, h1⟩ := walk_fails h1
    exact ⟨n1, fun n hn => by simp only [unwrapRound, bind_run, h1 n hn]⟩
  · obtain ⟨n1, h1⟩ := walk_gives h1
    obtain ⟨n2, h2⟩ := walk_fails h2
    exact ⟨n1 + n2, fun n hn => by simp only [unwrapRound, bind_run, h1 n (by omega), h2 n (by omega)]⟩
  · obtain ⟨n1, h1⟩ := walk_gives h1
    obtain ⟨n2, h2⟩ := walk_gives h2
    obtain ⟨n3, h3⟩ := walk_fails h3
    exact ⟨n1 + n2 + n3, fun n hn => by
      simp only [unwrapRound, bind_run, h1 n (by omega), h2 n (by omega), h3 n (by omega)]⟩

theorem unwraps_gives (W : EWorld σ) {f : Ref} {s : σ} {out : Py Ref × σ} (h : Unwraps W f s out) :
    ∀ prev, f ≠ prev → Gives (fun n => unwrapLoop W n prev f) s out := by
  induction h with
  | same h1 =>
    intro prev hp
    obtain ⟨n1, h1⟩ := round_gives W h1
    refine ⟨n1 + 2, fun n hn => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + 1 := ⟨n - 2, by omega⟩
    simp only [unwrapLoop, if_neg hp, bind_run, h1 (m + 1) (by omega), if_true, pure_run]
  | fails h1 =>
    intro prev hp
    obtain ⟨n1, h1⟩ := round_fails W h1
    refine ⟨n1 + 1, fun n hn => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [unwrapLoop, if_neg hp, bind_run, h1 m (by omega)]
  | next h1 hne _ ih =>
    intro prev hp
    obtain ⟨n1, h1⟩ := round_gives W h1
    obtain ⟨n2, h2⟩ := ih _ hne
    refine ⟨n1 + n2 + 1, fun n hn => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [unwrapLoop, if_neg hp, bind_run, h1 m (by omega)]
    exact h2 m (by omega)

theorem while_stuck {step : Ref → EM σ (Option Ref)} {f : Ref} {s : σ} (h : step f s = (.ok (some f), s)) :
    ∀ n, whileE step n f s = (.error .modelFuel, s)
  | 0 => rfl
  | n + 1 => by simp only [whileE, bind_run]; rw [h]; exact while_stuck h n

theorem unwrapPmBody_proven : UnwrapPmBody := by
  intro σ W f s
  refine ⟨⟨1, fun n hn => ?_⟩, fun out hf h => unwraps_gives W h _ hf, ⟨fun m s1 h => ?_, fun e s1 h he => ?_⟩, fun K => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [unwrapPmE, unwrapLoop, if_true, pure_run]
  · have hR : stepMarked W f s = (do
        if ← W.isinst m .partialmethodObj then
          let g ← W.getattr f "__partialmethod__"
          pure (some g)
        else pure none : EM σ (Option Ref)) s1 := by
      unfold stepMarked
      rw [bind_run, tryD_ok W _ _ _ _ _ _ h]
    refine then_run hR ?_; intro b s2 _ hR
    refine ⟨fun hb => ?_, fun hb => ?_⟩
    · subst hb; exact hR
    · subst hb
      refine then_run hR ?_; intro g s3 _ hR
      exact hR
  · simp only [stepMarked, bind_run, tryD_err W _ _ _ _ _ _ h he]
  · have hR : stepFunc W K f s = stepFunc W K f s := rfl
    conv at hR => rhs; unfold stepFunc
    refine then_run hR ?_; intro b s2 _ hR
    refine ⟨fun hb => ?_, fun hb => ?_⟩
    · subst hb; exact hR
    · subst hb
      refine then_run hR ?_; intro g s3 _ hR
      exact hR
  · intro hf h1 h2 h3 h4 h5 n
    have a : stepMarked W f s = (.ok none, s) := by
      simp only [stepMarked, bind_run, tryD_ok W _ _ _ _ _ _ (Or.inr ⟨rfl, _, h1, W.attr_named _⟩), h2, Bool.false_eq_true,
        if_false, pure_run]
    have b : stepFunc W .partialmethodObj f s = (.ok none, s) := by
      simp only [stepFunc, bind_run, h3, Bool.false_eq_true, if_false, pure_run]
    have c : stepFunc W .partialObj f s = (.ok (some f), s) := by
      simp only [stepFunc, bind_run, h4, if_true, h5, pure_run]
    have hr : unwrapRound W n f s = (.error .modelFuel, s) → unwrapPmE W (n + 1) f s = (.error .modelFuel, s) := by
      intro h
      simp only [unwrapPmE, unwrapLoop, if_neg hf, bind_run, h]
    cases n with
    | zero => rfl
    | succ n =>
      show unwrapPmE W (n + 1) f s = _
      simp only [unwrapPmE, unwrapLoop, if_neg hf, bind_run, unwrapRound]
      cases n with
      | zero => rfl
      | succ m =>
        have w1 : whileE (stepMarked W) (m + 1) f s = (.ok f, s) := by simp only [whileE, bind_run, a, pure_run]
        have w2 : whileE (stepFunc W .partialmethodObj) (m + 1) f s = (.ok f, s) := by
          simp only [whileE, bind_run, b, pure_run]
        simp only [w1, w2, while_stuck c]

end

end PyLean.CoreLibs.Functools.Eff
