import PyLean.CoreLibs.Functools.EffC3Props
import PyLean.CoreLibs.Functools.EffDispatchProps

/-!
The statements of the `Eff` files leave no choice: a function that satisfies one has, on every input and in every world,
the outcome and the final state of the mirror. So no wrong function satisfies one; `EffWrong.lean` runs some.
-/

namespace PyLean.CoreLibs.Functools.Eff

open PyLean PyLean.CoreLibs.Functools

section
variable {σ : Type}

theorem then_det {α β : Type} {m : Py α × σ} {R R' : Py β × σ} {k k' : α → σ → Prop} (h : Then m R k) (h' : Then m R' k')
    (hk : ∀ a s, m = (.ok a, s) → k a s → k' a s → R = R') : R = R' := by
  rcases hm : m with ⟨e | a, s⟩
  · rw [h.1 e s hm, h'.1 e s hm]
  · exact hk a s hm (h.2 a s hm) (h'.2 a s hm)

theorem unit_then {β : Type} {m : Py Unit × σ} {R : Py β × σ} {k : σ → Prop}
    (h : Stops m R ∧ ∀ s, m = (.ok (), s) → k s) : Then m R fun _ s => k s := ⟨h.1, fun _ s hs => h.2 s hs⟩

/-- A `getattr` with a default: the value or the default, or an exception that is no `AttributeError`. -/
theorem readsOr_cases (W : EWorld σ) (o : Ref) (a : String) (d : Ref) (s : σ) :
    (∃ v s1, ReadsOr W o a d v s s1) ∨ ∃ e s1, W.getattr o a s = (.error e, s1) ∧ W.isAttr e = false := by
  rcases h : W.getattr o a s with ⟨e | v, s1⟩
  · by_cases he : W.isAttr e
    · exact .inl ⟨d, s1, .inr ⟨rfl, e, h, he⟩⟩
    · exact .inr ⟨e, s1, rfl, by simpa using he⟩
  · exact .inl ⟨v, s1, .inl h⟩

theorem steps_or {β : Type} (R : β → σ → σ → Prop) : ∀ (xs : List β) (s : σ), (∃ s', Steps R xs s s') ∨
    ∃ pre a post s1, xs = pre ++ a :: post ∧ Steps R pre s s1 ∧ ¬ ∃ s2, R a s1 s2
  | [], s => .inl ⟨s, rfl⟩
  | x :: xs, s => by
    by_cases h : ∃ m, R x s m
    · obtain ⟨m, h⟩ := h
      rcases steps_or R xs m with ⟨s', h'⟩ | ⟨pre, a, post, s1, h1, h2, h3⟩
      · exact .inl ⟨s', m, h, h'⟩
      · exact .inr ⟨x :: pre, a, post, s1, by rw [h1]; rfl, ⟨m, h, h2⟩, h3⟩
    · exact .inr ⟨[], x, xs, s, rfl, rfl, h⟩

theorem updateWrapper_unique {f : {σ : Type} → EWorld σ → Ref → Ref → Ref → Ref → EM σ Ref} (hf : UpdateWrapperIs f)
    (W : EWorld σ) (w g A U : Ref) (s : σ) : f W w g A U s = updateWrapper W w g A U s := by
  have hm := updateWrapperBody_proven
  rcases steps_or (Copied W w g) (W.names A) s with ⟨s1, h1⟩ | ⟨pre, a, post, s1, h1, h2, h3⟩
  · obtain ⟨f1, f2⟩ := (hf σ W w g A U s s1).2 h1
    obtain ⟨m1, m2⟩ := (hm σ W w g A U s s1).2 h1
    rcases steps_or (Updated W w g) (W.names U) s1 with ⟨s2, h4⟩ | ⟨pre, a, post, s2, h4, h5, h6⟩
    · refine then_det (unit_then (f2 s2 h4)) (unit_then (m2 s2 h4)) ?_
      intro u s3 _ h h'
      exact h.trans h'.symm
    · refine then_det (f1 pre post a s2 h4 h5) (m1 pre post a s2 h4 h5) ?_
      intro t s3 ht h h'
      refine then_det h h' ?_
      intro u s4 hu h h'
      rcases readsOr_cases W g a (W.new .dict s4).1 (W.new .dict s4).2 with ⟨v, s5, hv⟩ | ⟨e, s5, he, hn⟩
      · rcases hc : W.call u [v] [] s5 with ⟨e | r, s6⟩
        · exact (h.2 v s5 hv e s6 hc).trans (h'.2 v s5 hv e s6 hc).symm
        · exact absurd ⟨s6, t, s3, u, s4, v, s5, r, ht, hu, hv, hc⟩ h6
      · exact (h.1 e s5 he hn).trans (h'.1 e s5 he hn).symm
  · obtain ⟨f1, f2⟩ := (hf σ W w g A U s s1).1 pre post a h1 h2
    obtain ⟨m1, m2⟩ := (hm σ W w g A U s s1).1 pre post a h1 h2
    rcases hr : W.getattr g a s1 with ⟨e | v, s2⟩
    · by_cases he : W.isAttr e
      · exact absurd ⟨s2, .inr ⟨e, hr, he⟩⟩ h3
      · exact (f1 e s2 hr (by simpa using he)).trans (m1 e s2 hr (by simpa using he)).symm
    · rcases hs : W.setattr w a v s2 with ⟨e | u, s3⟩
      · exact (f2 v s2 hr e s3 hs).trans (m2 v s2 hr e s3 hs).symm
      · exact absurd ⟨s3, .inl ⟨v, s2, hr, hs⟩⟩ h3

theorem reduceWarn_unique {f : {σ : Type} → EWorld σ → Ref → EM σ Ref}
    {g : {σ : Type} → EWorld σ → String → Ref → List Ref → List (String × Ref) → EM σ Ref} (h : ReduceWarnIs f g)
    (W : EWorld σ) (hA : W.glob "WRAPPER_ASSIGNMENTS" ≠ W.glob "Placeholder")
    (hU : W.glob "WRAPPER_UPDATES" ≠ W.glob "Placeholder") (file : String) (r : Ref) (args : List Ref)
    (kw : List (String × Ref)) (s : σ) :
    f W r s = warnPythonReduce W r s ∧ g W file r args kw s = reduceWrapper W file r args kw s := by
  obtain ⟨f1, f2, f3, f4⟩ := h σ W file r args kw s hA hU
  obtain ⟨m1, m2, m3, m4⟩ := reduceWarnBody_proven σ W file r args kw s hA hU
  constructor
  · by_cases hr : r = W.glob "Placeholder"
    · exact (f1 hr).trans (m1 hr).symm
    · exact (f2 hr).trans (m2 hr).symm
  · by_cases hk : "function" ∈ kw.map (·.1) ∨ "sequence" ∈ kw.map (·.1)
    · refine then_det (f4 hk) (m4 hk) ?_
      intro x s1 _ h h'
      exact h.trans h'.symm
    · have hk : "function" ∉ kw.map (·.1) ∧ "sequence" ∉ kw.map (·.1) := not_or.1 hk
      exact (f3 hk).trans (m3 hk).symm

theorem lruCache_unique {f : {σ : Type} → EWorld σ → Option Ref → Option Ref → EM σ LruOut}
    {g : {σ : Type} → EWorld σ → Ref → Ref → Ref → EM σ Ref} (h : LruCacheIs f g) (W : EWorld σ) :
    (∀ user m t s, g W user m t s = lruWrap W user m t s) ∧ (∀ m t s, f W m t s = lruCache W m t s) := by
  have hg : ∀ user m t s, g W user m t s = lruWrap W user m t s := by
    intro user m t s
    refine then_det ((h σ W none none s).2.2.2 user m t) ((lruCacheBody_proven σ W none none s).2.2.2 user m t) ?_
    intro w s1 _ h h'
    refine then_det (unit_then ⟨h.1, h.2.2⟩) (unit_then ⟨h'.1, h'.2.2⟩) ?_
    intro u s2 _ h h'
    exact h.trans h'.symm
  refine ⟨hg, fun m? t? s => ?_⟩
  obtain ⟨f0, f1, f2, _⟩ := h σ W m? t? s
  obtain ⟨m0, m1, m2, _⟩ := lruCacheBody_proven σ W m? t? s
  rcases hi : W.isinst (m?.getD (W.int 128)) .int s with ⟨e | b, s1⟩
  · exact (f0 e s1 hi).trans (m0 e s1 hi).symm
  cases b
  · obtain ⟨f3, f4⟩ := f2 s1 hi
    obtain ⟨m3, m4⟩ := m2 s1 hi
    rcases hc : W.callable (m?.getD (W.int 128)) s1
    · exact (f3 hc).trans (m3 hc).symm
    · obtain ⟨f5, f6, f7⟩ := f4 hc
      obtain ⟨m5, m6, m7⟩ := m4 hc
      rcases ht : W.isinst (t?.getD (W.bool false)) .bool s1 with ⟨e | b, s2⟩
      · exact (f5 e s2 ht).trans (m5 e s2 ht).symm
      cases b
      · exact (f6 s2 ht).trans (m6 s2 ht).symm
      · have f8 := f7 s2 ht
        have m8 := m7 s2 ht
        simp only [hg] at f8
        refine then_det f8 m8 ?_
        intro w s3 _ h h'
        exact h.trans h'.symm
  · refine then_det (f1 s1 hi) (m1 s1 hi) ?_
    intro c s2 _ h h'
    refine then_det h h' ?_
    intro b s3 _ h h'
    exact h.trans h'.symm

theorem readOps_or (W : EWorld σ) (cls : Ref) : ∀ (os : List OrdOp) (s : σ), (∃ vs s', ReadOps W cls os vs s s') ∨
    ∃ pre o post vs s1 s2 e, os = pre ++ o :: post ∧ ReadOps W cls pre vs s s1 ∧
      W.getattr cls o.name s1 = (.error e, s2) ∧ W.isAttr e = false
  | [], s => .inl ⟨[], s, rfl⟩
  | o :: os, s => by
    rcases readsOr_cases W cls o.name W.none s with ⟨v, m, hv⟩ | ⟨e, s2, he, hn⟩
    · rcases readOps_or W cls os m with ⟨vs, s', h⟩ | ⟨pre, p, post, vs, s1, s2, e, h1, h2, h3⟩
      · exact .inl ⟨v :: vs, s', m, hv, h⟩
      · exact .inr ⟨o :: pre, p, post, v :: vs, s1, s2, e, by rw [h1]; rfl, ⟨m, hv, h2⟩, h3⟩
    · exact .inr ⟨[], o, os, [], s, s2, e, rfl, rfl, he, hn⟩

theorem totalOrdering_unique {f : {σ : Type} → EWorld σ → Ref → EM σ Ref} (hf : TotalOrderingIs f) (W : EWorld σ)
    (cls : Ref) (s : σ) : f W cls s = totalOrderingE W cls s := by
  obtain ⟨f1, f2⟩ := hf σ W cls s
  obtain ⟨m1, m2⟩ := totalOrderingBody_proven σ W cls s
  rcases readOps_or W cls ordOps s with ⟨vs, s1, h⟩ | ⟨pre, o, post, vs, s1, s2, e, h1, h2, h3, h4⟩
  · obtain ⟨f3, f4⟩ := f2 vs s1 h
    obtain ⟨m3, m4⟩ := m2 vs s1 h
    rcases ho : ownOps W vs with _ | ⟨root, others⟩
    · exact (f3 ho).trans (m3 ho).symm
    · refine then_det (unit_then (f4 root others ho)) (unit_then (m4 root others ho)) ?_
      intro u s2 _ h h'
      exact h.trans h'.symm
  · exact (f1 pre post o vs s1 s2 e h1 h2 h3 h4).trans (m1 pre post o vs s1 s2 e h1 h2 h3 h4).symm

theorem cmpToKey_unique {c : {σ : Type} → EWorld σ → Ref → CmpOp → Ref → Ref → EM σ Ref}
    {mk : {σ : Type} → EWorld σ → Ref → List Ref → List (String × Ref) → EM σ Ref} {hash : Ref → Py Ref}
    (h : CmpToKeyIs c mk hash) (W : EWorld σ) (m : Ref) (op : CmpOp) (x y : Ref) (s : σ) :
    c W m op x y s = keyCompare W m op x y s ∧ hash x = classHash "K" kNamespace x := by
  obtain ⟨f1, f2, _, f3⟩ := h σ W m x y s
  obtain ⟨m1, m2, _, m3⟩ := cmpToKeyBody_proven σ W m x y s
  refine ⟨?_, f3.trans m3.symm⟩
  have six : ∀ op : CmpOp, op ≠ .ne → c W m op x y s = keyCompare W m op x y s := by
    intro op hop
    refine then_det (f1 op hop) (m1 op hop) ?_
    intro a s1 _ h h'
    refine then_det h h' ?_
    intro b s2 _ h h'
    refine then_det h h' ?_
    intro r s3 _ h h'
    exact h.trans h'.symm
  by_cases hop : op = .ne
  · subst hop
    simp only [six .eq (by decide)] at f2
    refine then_det f2 m2 ?_
    intro r s1 _ h h'
    by_cases hr : r = W.glob "NotImplemented"
    · exact (h.1 hr).trans (h'.1 hr).symm
    · refine then_det (h.2 hr) (h'.2 hr) ?_
      intro t s2 _ h h'
      exact h.trans h'.symm
  · exact six op hop

theorem initSubclass_unique {f : {σ : Type} → EWorld σ → Ref → List Ref → List (String × Ref) → EM σ Unit}
    {g : {σ : Type} → EWorld σ → String → List (String × Ref) → EM σ Ref} (h : InitSubclassIs f g) (W : EWorld σ) :
    (∀ cls args kw s, f W cls args kw s = initSubclass W cls args kw s) ∧
    (∀ name kw s, g W name kw s = subclassPlaceholder W name kw s) := by
  have hf : ∀ cls args kw s, f W cls args kw s = initSubclass W cls args kw s := by
    intro cls args kw s
    refine then_det (R := f W cls args kw s) ⟨(h σ W cls args kw "" s).1, (h σ W cls args kw "" s).2.1⟩
      ⟨(initSubclassBody_proven σ W cls args kw "" s).1, (initSubclassBody_proven σ W cls args kw "" s).2.1⟩ ?_
    intro n s1 _ h h'
    refine then_det h h' ?_
    intro t s2 _ h h'
    exact h.trans h'.symm
  refine ⟨hf, fun name kw s => ?_⟩
  obtain ⟨e, s1, h1, h2⟩ := (h σ W 0 [] kw name s).2.2
  obtain ⟨e', s1', h1', h2'⟩ := (initSubclassBody_proven σ W 0 [] kw name s).2.2
  have := ((hf _ _ _ _).symm.trans h2).symm.trans h2'
  simp only [Prod.mk.injEq, Except.error.injEq] at this
  obtain ⟨rfl, rfl⟩ := this
  exact h1.trans h1'.symm

theorem singledispatch_unique {f : {σ : Type} → EWorld σ → Ref → EM σ Ref}
    {g : {σ : Type} → EWorld σ → Ref → (Ref → EM σ Ref) → List Ref → List (String × Ref) → EM σ Ref}
    (h : SingledispatchIs f g) (W : EWorld σ) :
    (∀ func s, f W func s = singledispatchE W func s) ∧
    (∀ n d args kw s, g W n d args kw s = sdWrapperCall W n d args kw s) := by
  refine ⟨fun func s => ?_, fun n d args kw s => ?_⟩
  · obtain ⟨⟨f1, f2⟩, _⟩ := h σ W func s
    obtain ⟨⟨m1, m2⟩, _⟩ := singledispatchBody_proven σ W func s
    rcases readsOr_cases W func "__name__" (W.str "singledispatch function")
      (W.new (.sdFunction "wrapper" func) (W.new (.sdFunction "register" func) (W.new (.sdFunction "dispatch" func) s).2).2).2
      with ⟨v, s1, hv⟩ | ⟨e, s1, he, hn⟩
    · exact (f2 v s1 hv).trans (m2 v s1 hv).symm
    · exact (f1 e s1 he hn).trans (m1 e s1 he hn).symm
  · obtain ⟨f1, f2, f3⟩ := (h σ W 0 s).2 n d kw
    obtain ⟨m1, m2, m3⟩ := (singledispatchBody_proven σ W 0 s).2 n d kw
    cases args with
    | nil =>
      refine then_det ⟨f1, f2⟩ ⟨m1, m2⟩ ?_
      intro t s1 _ h h'
      exact h.trans h'.symm
    | cons a args =>
      refine then_det (f3 a args) (m3 a args) ?_
      intro c s1 _ h h'
      refine then_det h h' ?_
      intro i s2 _ h h'
      exact h.trans h'.symm

theorem sdmInit_unique {f : {σ : Type} → EWorld σ → Ref → Ref → EM σ Unit} (hf : SdmInitIs f) (W : EWorld σ)
    (self func : Ref) (s : σ) : f W self func s = sdmInitE W self func s := by
  obtain ⟨f1, f2⟩ := hf σ W self func s
  obtain ⟨m1, m2⟩ := sdmInitBody_proven σ W self func s
  have rest : ∀ {R R' : Py Unit × σ} {s : σ},
      (Stops (singledispatchE W func s) R ∧ ∀ d s1, singledispatchE W func s = (.ok d, s1) →
        Stops (W.setattr self "dispatcher" d s1) R ∧ ∀ s2, W.setattr self "dispatcher" d s1 = (.ok (), s2) →
          Stops (W.setattr self "func" func s2) R ∧ ∀ s3, W.setattr self "func" func s2 = (.ok (), s3) → R = (.ok (), s3)) →
      (Stops (singledispatchE W func s) R' ∧ ∀ d s1, singledispatchE W func s = (.ok d, s1) →
        Stops (W.setattr self "dispatcher" d s1) R' ∧ ∀ s2, W.setattr self "dispatcher" d s1 = (.ok (), s2) →
          Stops (W.setattr self "func" func s2) R' ∧ ∀ s3, W.setattr self "func" func s2 = (.ok (), s3) →
            R' = (.ok (), s3)) → R = R' := by
    intro R R' s h h'
    refine then_det h h' ?_; intro d s1 _ h h'
    refine then_det (unit_then h) (unit_then h') ?_; intro d s1 _ h h'
    refine then_det (unit_then h) (unit_then h') ?_; intro d s1 _ h h'
    exact h.trans h'.symm
  rcases hc : W.callable func s
  · obtain ⟨f3, f4⟩ := f2 hc
    obtain ⟨m3, m4⟩ := m2 hc
    rcases hg : W.getattr func "__get__" s with ⟨e | g, s1⟩
    · by_cases he : W.isAttr e
      · refine then_det ((f4 e s1 hg).2 he) ((m4 e s1 hg).2 he) ?_
        intro t s2 _ h h'
        exact h.trans h'.symm
      · exact ((f4 e s1 hg).1 (by simpa using he)).trans ((m4 e s1 hg).1 (by simpa using he)).symm
    · exact rest (f3 g s1 hg) (m3 g s1 hg)
  · exact rest (f1 hc) (m1 hc)

theorem name_or (W : EWorld σ) (q n : EM σ Ref) (s : σ) :
    (∃ v s1, IsName W q n v s s1) ∨ ∃ e s1, NameFails W q n e s s1 := by
  rcases h : q s with ⟨e | v, s1⟩
  · by_cases he : W.isAttr e
    · rcases h2 : n s1 with ⟨e2 | v, s2⟩
      · by_cases he2 : W.isAttr e2
        · exact .inl ⟨_, s2, .inr ⟨e, s1, h, he, .inr ⟨rfl, e2, h2, he2⟩⟩⟩
        · exact .inr ⟨e2, s2, by simpa using he2, .inr ⟨e, s1, h, he, h2⟩⟩
      · exact .inl ⟨v, s2, .inr ⟨e, s1, h, he, .inl h2⟩⟩
    · exact .inr ⟨e, s1, by simpa using he, .inl h⟩
  · exact .inl ⟨v, s1, .inl h⟩

theorem sdmRepr_unique {f : {σ : Type} → EWorld σ → Ref → EM σ String} (hf : SdmReprIs f) (W : EWorld σ) (self : Ref)
    (s : σ) : f W self s = sdmReprE W self s := by
  rcases name_or W (do let f ← W.getattr self "func"; W.getattr f "__qualname__")
    (do let f ← W.getattr self "func"; W.getattr f "__name__") s with ⟨v, s1, h⟩ | ⟨e, s1, h⟩
  · refine then_det ((hf σ W self s s1).2 v h) ((sdmReprBody_proven σ W self s s1).2 v h) ?_
    intro t s2 _ h h'
    exact h.trans h'.symm
  · exact ((hf σ W self s s1).1 e h).trans ((sdmReprBody_proven σ W self s s1).1 e h).symm

theorem getRepr_unique {f : {σ : Type} → EWorld σ → Ref → EM σ String} (hf : GetReprIs f) (W : EWorld σ) (self : Ref)
    (s : σ) : f W self s = getReprE W self s := by
  rcases name_or W (W.getattr self "__qualname__") (W.getattr self "__name__") s with ⟨v, s1, h⟩ | ⟨e, s1, h⟩
  · refine then_det ((hf σ W self s s1).2 v h) ((getReprBody_proven σ W self s s1).2 v h) ?_
    intro o s2 _ h h'
    refine then_det h h' ?_
    intro t s3 _ h h'
    by_cases ho : o = W.none
    · exact (h.1 ho).trans (h'.1 ho).symm
    · refine then_det (h.2 ho) (h'.2 ho) ?_
      intro o' s4 _ h h'
      refine then_det h h' ?_
      intro x s5 _ h h'
      exact h.trans h'.symm
  · exact ((hf σ W self s s1).1 e h).trans ((getReprBody_proven σ W self s s1).1 e h).symm

theorem getGetattr_unique {f : {σ : Type} → EWorld σ → Ref → String → EM σ Ref} (hf : GetGetattrIs f) (W : EWorld σ)
    (self : Ref) (name : String) (s : σ) : f W self name s = getGetattrE W self name s := by
  by_cases hn : name ∈ ["__name__", "__qualname__", "__isabstractmethod__", "__annotations__", "__type_params__"]
  · refine then_det ((hf σ W self name s).2 hn) ((getGetattrBody_proven σ W self name s).2 hn) ?_
    intro u s1 _ h h'
    refine then_det h h' ?_
    intro g s2 _ h h'
    exact h.trans h'.symm
  · exact ((hf σ W self name s).1 hn).trans ((getGetattrBody_proven σ W self name s).1 hn).symm

theorem getCall_unique {f : {σ : Type} → EWorld σ → Ref → List Ref → List (String × Ref) → EM σ Ref} (hf : GetCallIs f)
    (W : EWorld σ) (self : Ref) (args : List Ref) (kw : List (String × Ref)) (s : σ) :
    f W self args kw s = getCallE W self args kw s := by
  have hm := getCallBody_proven σ W self kw s
  have hf := hf σ W self kw s
  cases args with
  | nil =>
    refine then_det hf.1 hm.1 ?_; intro u s1 _ h h'
    refine then_det h h' ?_; intro g s2 _ h h'
    rcases readsOr_cases W g "__name__" (W.str "singledispatchmethod method") s2 with ⟨v, s3, hv⟩ | ⟨e, s3, he, hn⟩
    · refine then_det (h.2 v s3 hv) (h'.2 v s3 hv) ?_
      intro t s4 _ h h'
      exact h.trans h'.symm
    · exact (h.1 e s3 he hn).trans (h'.1 e s3 he hn).symm
  | cons a args =>
    refine then_det (hf.2 a args) (hm.2 a args) ?_; intro d s1 _ h h'
    refine then_det h h' ?_; intro i s2 _ h h'
    rcases hi : pyItem (a :: args) (W.intOf i) with _ | x
    · exact (h.1 hi).trans (h'.1 hi).symm
    refine then_det (h.2 x hi) (h'.2 x hi) ?_; intro c s3 _ h h'
    refine then_det h h' ?_; intro m s4 _ h h'
    rcases hg : W.getattr m "__get__" s4 with ⟨e | g0, s5⟩
    · exact (h.1 e s5 hg).trans (h'.1 e s5 hg).symm
    refine then_det (h.2 g0 s5 hg) (h'.2 g0 s5 hg) ?_; intro b1 s6 _ h h'
    refine then_det h h' ?_; intro g s7 _ h h'
    refine then_det h h' ?_; intro o s8 _ h h'
    refine then_det h h' ?_; intro k s9 _ h h'
    refine then_det h h' ?_; intro b s10 _ h h'
    refine then_det h h' ?_; intro b2 s11 _ h h'
    exact h.trans h'.symm

theorem cachedGet_unique {f : {σ : Type} → EWorld σ → Ref → Ref → EM σ Ref} (hf : CachedGetIs f) (W : EWorld σ)
    (self inst : Ref) (s : σ) : f W self inst s = cachedGetE W self inst s := by
  obtain ⟨f1, f2⟩ := hf σ W self inst s
  obtain ⟨m1, m2⟩ := cachedGetBody_proven σ W self inst s
  have texts : ∀ {R R' : Py Ref × σ} {text : String → String → String} {s : σ},
      (Then (W.getattr (W.typeOf inst s) "__name__" s) R fun n s => Then (W.repr n s) R fun t s =>
        Then (W.getattr self "attrname" s) R fun a s => Then (W.repr a s) R fun u s => R = (.error (.typeError (text t u)), s)) →
      (Then (W.getattr (W.typeOf inst s) "__name__" s) R' fun n s => Then (W.repr n s) R' fun t s =>
        Then (W.getattr self "attrname" s) R' fun a s => Then (W.repr a s) R' fun u s => R' = (.error (.typeError (text t u)), s)) →
      R = R' := by
    intro R R' text s h h'
    refine then_det h h' ?_; intro _ _ _ h h'
    refine then_det h h' ?_; intro _ _ _ h h'
    refine then_det h h' ?_; intro _ _ _ h h'
    refine then_det h h' ?_; intro _ _ _ h h'
    exact h.trans h'.symm
  by_cases hi : inst = W.none
  · exact (f1 hi).trans (m1 hi).symm
  obtain ⟨f0, f1, f2⟩ := f2 hi
  obtain ⟨m0, m1, m2⟩ := m2 hi
  rcases h1 : W.getattr self "attrname" s with ⟨e | a, s1⟩
  · exact (f0 e s1 h1).trans (m0 e s1 h1).symm
  by_cases ha : a = W.none
  · subst ha
    exact (f1 s1 h1).trans (m1 s1 h1).symm
  obtain ⟨f3, f4⟩ := f2 a s1 h1 ha
  obtain ⟨m3, m4⟩ := m2 a s1 h1 ha
  rcases h2 : W.getattr inst "__dict__" s1 with ⟨e | cache, s2⟩
  · by_cases he : W.isAttr e
    · exact texts ((f3 e s2 h2).2 he) ((m3 e s2 h2).2 he)
    · exact ((f3 e s2 h2).1 (by simpa using he)).trans ((m3 e s2 h2).1 (by simpa using he)).symm
  refine then_det (f4 cache s2 h2) (m4 cache s2 h2) ?_; intro g s3 _ h h'
  refine then_det h h' ?_; intro b s4 _ h h'
  obtain ⟨f5, f6, f7⟩ := h
  obtain ⟨m5, m6, m7⟩ := h'
  rcases h5 : W.call g [b, W.glob "_NOT_FOUND"] [] s4 with ⟨e | v, s5⟩
  · exact (f5 e s5 h5).trans (m5 e s5 h5).symm
  by_cases hv : v = W.glob "_NOT_FOUND"
  · subst hv
    refine then_det (f7 s5 h5) (m7 s5 h5) ?_; intro fn s6 _ h h'
    refine then_det h h' ?_; intro val s7 _ h h'
    rcases h8 : (do let c ← W.getattr self "attrname"; W.setitem cache c val : EM σ Unit) s7 with ⟨e | u, s8⟩
    · by_cases he : W.isType e
      · exact texts ((h.2 e s8 h8).2 he) ((h'.2 e s8 h8).2 he)
      · exact ((h.2 e s8 h8).1 (by simpa using he)).trans ((h'.2 e s8 h8).1 (by simpa using he)).symm
    · exact (h.1 s8 h8).trans (h'.1 s8 h8).symm
  · exact (f6 v s5 h5 hv).trans (m6 v s5 h5 hv).symm

/-! Steps on the pair `h`, `h'` of the same statement for the two functions. -/

set_option hygiene false in
/-- The next operation. -/
local macro "nxt" : tactic => `(tactic| (refine then_det h h' ?_; intro _ _ _ h h'))

set_option hygiene false in
/-- Into the branch of the statement that applies. -/
local macro "sub1 " p:term : tactic => `(tactic| (replace h := h.1 $p; replace h' := h'.1 $p))

set_option hygiene false in
local macro "sub2 " p:term : tactic => `(tactic| (replace h := h.2 $p; replace h' := h'.2 $p))

set_option hygiene false in
local macro "done" : tactic => `(tactic| exact h.trans h'.symm)

set_option hygiene false in
local macro "prep_det" : tactic => `(tactic| (nxt; nxt; nxt; nxt; done))

set_option hygiene false in
local macro "merged_det" : tactic => `(tactic| (
  nxt; nxt; nxt
  refine then_det h h' ?_; intro many _ _ h h'
  cases many
  · sub1 rfl; prep_det
  · sub2 rfl; nxt; nxt; prep_det))

set_option hygiene false in
/-- The part of `PartialNewIs` after the check of `func`. -/
local macro "rest_det" : tactic => `(tactic| (
  by_cases ha : args.getLast? = some (W.glob "Placeholder")
  · exact (h.1 ha).trans (h'.1 ha).symm
  by_cases hk : ∃ k, (k, W.glob "Placeholder") ∈ kw
  · exact (h.2.1 ha hk).trans (h'.2.1 ha hk).symm
  replace h := h.2.2 ha (fun k hc => hk ⟨k, hc⟩)
  replace h' := h'.2.2 ha (fun k hc => hk ⟨k, hc⟩)
  refine then_det h h' ?_; intro nested _ _ h h'
  cases nested
  · sub1 rfl; nxt; done
  sub2 rfl; nxt; nxt
  by_cases hn : args = []
  · sub1 hn; prep_det
  sub2 hn; nxt
  refine then_det h h' ?_; intro hasPh _ _ h h'
  cases hasPh
  · sub1 rfl; prep_det
  sub2 rfl; nxt
  refine then_det h h' ?_; intro few _ _ h h'
  cases few
  · sub1 rfl; merged_det
  · sub2 rfl; nxt; nxt; nxt; merged_det))

set_option hygiene false in
local macro "set_det" : tactic => `(tactic| (nxt; nxt; nxt; nxt; nxt; done))

set_option hygiene false in
/-- The part of `SetstateIs` from `_partial_prepare_merger` on. -/
local macro "store_det" : tactic => `(tactic| (
  nxt
  refine then_det h h' ?_; intro _ s9 _ h h'
  by_cases hk : v.2.2.1 = W.none
  · sub1 hk; set_det
  by_cases hd : W.typeOf v.2.2.1 s9 = W.glob "dict"
  · replace h := h.2.1 hk hd; replace h' := h'.2.1 hk hd; set_det
  · replace h := h.2.2 hk hd; replace h' := h'.2.2 hk hd; nxt; set_det))

set_option hygiene false in
local macro "valid_det" : tactic => `(tactic| (
  refine then_det h h' ?_; intro some _ _ h h'
  cases some
  · sub1 rfl; store_det
  sub2 rfl
  refine then_det h h' ?_; intro last _ _ h h'
  by_cases hl : last = W.glob "Placeholder"
  · sub1 hl; done
  · sub2 hl; store_det))

set_option hygiene false in
/-- The part of `SetstateIs` from the test of the namespace on. -/
local macro "ns_det" : tactic => `(tactic| (
  by_cases hs : v.2.2.2 = W.none
  · sub1 hs; valid_det
  sub2 hs
  refine then_det h h' ?_; intro ok _ _ h h'
  cases ok
  · sub1 rfl; exact h.trans h'.symm
  · sub2 rfl; valid_det))

theorem partialNew_unique {f : {σ : Type} → EWorld σ → Ref → Ref → List Ref → List (String × Ref) → EM σ Ref}
    (hf : PartialNewIs f) (W : EWorld σ) (cls func : Ref) (args : List Ref) (kw : List (String × Ref)) (s : σ) :
    f W cls func args kw s = partialNewE W cls func args kw s := by
  have hm := partialNew_is σ W cls func args kw s
  have hf := hf σ W cls func args kw s
  refine then_det hf hm ?_; intro isP s1 _ h h'
  cases isP
  · replace h := h.2 rfl
    replace h' := h'.2 rfl
    rcases hc : W.callable func s1
    · replace h := h.2 hc
      replace h' := h'.2 hc
      rcases hg : W.getattr func "__get__" s1 with ⟨e | g, s2⟩
      · by_cases he : W.isAttr e
        · refine then_det ((h.2 e s2 hg).2 he) ((h'.2 e s2 hg).2 he) ?_
          intro t s3 _ h h'
          exact h.trans h'.symm
        · exact ((h.2 e s2 hg).1 (by simpa using he)).trans ((h'.2 e s2 hg).1 (by simpa using he)).symm
      · replace h := h.1 g s2 hg
        replace h' := h'.1 g s2 hg
        rest_det
    · replace h := h.1 hc
      replace h' := h'.1 hc
      rest_det
  · replace h := h.1 rfl
    replace h' := h'.1 rfl
    rcases hc : W.callable func s1
    · exact (h.1 hc).trans (h'.1 hc).symm
    · replace h := h.2 hc
      replace h' := h'.2 hc
      rest_det

theorem setstate_unique {f : {σ : Type} → EWorld σ → Ref → Ref → EM σ Unit} (hf : SetstateIs f) (W : EWorld σ)
    (self state : Ref) (s : σ) : f W self state s = setstateE W self state s := by
  have hm := setstateBody_proven σ W self state s
  have hf := hf σ W self state s
  refine then_det hf hm ?_; intro isT s1 _ h h'
  cases isT
  · exact (h.1 rfl).trans (h'.1 rfl).symm
  refine then_det (h.2 rfl) (h'.2 rfl) ?_; intro n s2 _ h h'
  by_cases hn : n = 4
  case neg =>
    refine then_det (h.1 hn) (h'.1 hn) ?_; intro n s3 _ h h'
    exact h.trans h'.symm
  refine then_det (h.2 hn) (h'.2 hn) ?_; intro v s3 _ h h'
  rcases hc : W.callable v.1 s3
  · exact (h.1 hc).trans (h'.1 hc).symm
  refine then_det (h.2 hc) (h'.2 hc) ?_; intro ok s4 _ h h'
  cases ok
  · exact (h.1 rfl).trans (h'.1 rfl).symm
  replace h := h.2 rfl
  replace h' := h'.2 rfl
  by_cases hk : v.2.2.1 = W.none
  · sub1 hk; ns_det
  · refine then_det (h.2 hk) (h'.2 hk) ?_; intro ok s5 _ h h'
    cases ok
    · exact (h.1 rfl).trans (h'.1 rfl).symm
    sub2 rfl; ns_det

theorem c3Merge_unique {m : List (List Cls) → Py (List Cls)} (hm : C3MergeIs m) (seqs : List (List Cls)) :
    m seqs = mergeAll seqs := by
  have aux : ∀ (n : Nat) (seqs : List (List Cls)), (seqs.map List.length).sum < n → m seqs = mergeAll seqs := by
    intro n
    induction n with
    | zero => intro seqs h; omega
    | succ n ih =>
      intro seqs h
      obtain ⟨f1, f2, f3⟩ := hm seqs
      obtain ⟨g1, g2, g3⟩ := c3MergeBody_proven seqs
      by_cases h0 : ∀ s ∈ seqs, s = []
      · rw [f1 h0, g1 h0]
      have h0 : ∃ s ∈ seqs, s ≠ [] := by
        apply Classical.byContradiction
        intro hx
        exact h0 fun s hs => Classical.byContradiction fun hn => hx ⟨s, hs, hn⟩
      rcases hc : candidateOf seqs with _ | c
      · have hh : ∀ h r, h :: r ∈ seqs → ∃ u ∈ seqs, h ∈ u.tail := fun h r hr =>
          (c3CandidateRule_proven seqs 0 0).2.1 hc _ hr h r rfl
        rw [f3 h0 hh, g3 h0 hh]
      · obtain ⟨pre, t, post, h1, h2, h3⟩ := (c3CandidateRule_proven seqs c 0).1 hc
        have h3' : ∀ h r, h :: r ∈ pre → ∃ u ∈ seqs, h ∈ u.tail := fun h r hr => h3 _ hr h r rfl
        rw [f2 pre c t post h1 h2 h3', g2 pre c t post h1 h2 h3', ih]
        have hle : ∀ l : List (List Cls), ((l.map (fun s => if s.head? = some c then s.tail else s)).map List.length).sum ≤
            (l.map List.length).sum := by
          intro l
          induction l with
          | nil => simp
          | cons x xs ih =>
            simp only [List.map_cons, List.sum_cons]
            have : (if x.head? = some c then x.tail else x).length ≤ x.length := by split <;> simp
            omega
        have a := hle pre
        have b := hle post
        rw [h1] at h ⊢
        simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, List.head?_cons, if_true, List.tail_cons,
          List.length_cons] at h ⊢
        omega
  exact aux _ seqs (Nat.lt_succ_self _)

/-- The outcome with enough fuel is one: the statements of `_partial_repr` and `_unwrap_partialmethod` give it. -/
theorem gives_unique {α : Type} {f g : Nat → EM σ α} {s : σ} {o o' : Py α × σ} (h : Gives f s o) (h' : Gives f s o') :
    o = o' := by
  obtain ⟨n, h⟩ := h
  obtain ⟨m, h'⟩ := h'
  rw [← h (n + m) (by omega), h' (n + m) (by omega)]

end

end PyLean.CoreLibs.Functools.Eff
