import PyLean.CoreLibs.Tva.Proofs

/-! What the laws mean for a program that makes type variables and reads them -/

namespace PyLean.CoreLibs.Tva

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt
open PyLean.CoreLibs.Gal (Made)
open PyLean.CoreLibs.Cvar (step)
open PyLean.CoreLibs.Wkr (opt_none opt_some)

variable {O E S : Type}

/-- The objects of the file keep what is written into them: T says that x is a TypeVar in this state, P that it is a ParamSpec or a TypeVarTuple, A that it is a ParamSpecArgs or ParamSpecKwargs, U that it is a tuple. -/
structure Heap (W : World O E S) (T P A U : O → S → Prop) : Prop where
  newTv : ∀ r s, T (W.newTv r s).1 (W.newTv r s).2 ∧ W.tv (W.newTv r s).1 (W.newTv r s).2 = r ∧ ∀ t, U t s → U t (W.newTv r s).2 ∧ W.items t (W.newTv r s).2 = W.items t s
  putTv : ∀ x v s, T x s → T x (W.putTv x v s) ∧ W.tv x (W.putTv x v s) = v
  typeTv : ∀ x s, T x s → W.typeOf x s = W.typevarType
  newPs : ∀ t r s, P (W.newPs t r s).1 (W.newPs t r s).2 ∧ W.ps (W.newPs t r s).1 (W.newPs t r s).2 = r ∧ W.typeOf (W.newPs t r s).1 (W.newPs t r s).2 = t
  putPs : ∀ x v s, P x s → P x (W.putPs x v s) ∧ W.ps x (W.putPs x v s) = v
  /-- A type variable takes `__module__`, which is no field of it. -/
  moduleT : ∀ x m s, T x s → ∃ s', W.setAttr x "__module__" m s = (.ok (), s') ∧ T x s' ∧ W.tv x s' = W.tv x s ∧ ∀ t, U t s → W.items t s' = W.items t s
  moduleP : ∀ x m s, P x s → ∃ s', W.setAttr x "__module__" m s = (.ok (), s') ∧ P x s' ∧ W.ps x s' = W.ps x s
  newTuple : ∀ l s, U (W.newTuple l s).1 (W.newTuple l s).2 ∧ W.items (W.newTuple l s).1 (W.newTuple l s).2 = l
  newConst : ∀ v s, W.value (W.newConst v s).1 (W.newConst v s).2 = v
  newAttr : ∀ t o s, A (W.newAttr t o s).1 (W.newAttr t o s).2 ∧ W.origin (W.newAttr t o s).1 (W.newAttr t o s).2 = o ∧ W.typeOf (W.newAttr t o s).1 (W.newAttr t o s).2 = t ∧
    ∀ x, A x s → x ≠ (W.newAttr t o s).1 ∧ W.origin x (W.newAttr t o s).2 = W.origin x s ∧ W.typeOf x (W.newAttr t o s).2 = W.typeOf x s
  /-- The three classes are three. -/
  three : W.typevarType ≠ W.paramspecType ∧ W.typevarType ≠ W.tvtType ∧ W.paramspecType ≠ W.tvtType

/-- A getter that computes: the first read calls the evaluator, and the second one gives the same object and changes nothing. -/
def Once (W : World O E S) (get : L E S O) (ev : O) (s : S) (good : S → Prop) : Prop := ∀ v s1, W.callNoArgs ev s = (.ok v, s1) → good s1 → ∃ s2, Gives get s (.ok v, s2) ∧ Gives get s2 (.ok v, s2)

structure Deep (F : Fns) : Prop where
  /-- T = TypeVar(name): no bound, no constraints, no default, no variance -/
  plain : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) {T P A U}, Heap W T P A U → ∀ name s, W.isStr name s = true → ∃ x s', Gives (F.typevarNew W name [] none none none none none) s (.ok x, s') ∧ T x s' ∧
    W.tv x s' = ⟨name, none, none, none, none, some W.noDefault, none, false, false, false⟩ ∧ Gives (F.typevarBound W x) s' (.ok W.none, s') ∧ Gives (F.typevarDefault W x) s' (.ok W.noDefault, s') ∧ Gives (F.typevarHasDefault W x) s' (.ok (W.ofBool false), s') ∧ Gives (F.typevarReduce W x) s' (.ok name, s') ∧
    Gives (F.typevarRepr W x) s' (.ok (W.str ("~" ++ W.text name s') s').1, (W.str ("~" ++ W.text name s') s').2)
  /-- T = TypeVar(name, *l) with two constraints or more: they are kept in their order, and there is no bound. -/
  constrained : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) {T P A U}, Heap W T P A U → ∀ name l s, W.isStr name s = true → 2 ≤ l.length → ∃ x t s', Gives (F.typevarNew W name l none none none none none) s (.ok x, s') ∧ Gives (F.typevarConstraints W x) s' (.ok t, s') ∧ W.items t s' = l ∧ Gives (F.typevarBound W x) s' (.ok W.none, s')
  /-- T = TypeVar(name, bound=b): the answer of the check is the bound, and evaluate_bound is a new constant evaluator, which gives it for each format but STRING. -/
  bounded : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) {T P A U}, Heap W T P A U → ∀ name b b' s s1, W.isStr name s = true → b ≠ W.none → Gives (F.typeCheck W b "Bound must be a type.") s (.ok b', s1) → ∃ x s', Gives (F.typevarNew W name [] (some b) none none none none) s (.ok x, s') ∧
    Gives (F.typevarBound W x) s' (.ok b', s') ∧ ∃ c s2, Gives (F.typevarEvBound W x) s' (.ok c, s2) ∧ ∀ a n, W.index a s2 = (.ok n, s2) → -2147483648 ≤ n → n ≤ 2147483647 → n ≠ 4 → Gives (F.constCall W c [a] []) s2 (.ok b', s2)
  /-- P = ParamSpec(name) and Ts = TypeVarTuple(name): `__bound__` is None. -/
  spec : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) {T P A U}, Heap W T P A U → ∀ name s, W.isStr name s = true → (∃ x s', Gives (F.paramspecNew W name none none none none none) s (.ok x, s') ∧ P x s' ∧ W.ps x s' = ⟨name, some W.none, some W.noDefault, none, false, false, false⟩ ∧ Gives (F.paramspecDefault W x) s' (.ok W.noDefault, s')) ∧
    (∃ x s', Gives (F.tvtNew W name none none none none none) s (.ok x, s') ∧ P x s' ∧ W.ps x s' = ⟨name, some W.none, some W.noDefault, none, false, false, false⟩ ∧ Gives (F.tvtDefault W x) s' (.ok W.noDefault, s'))
  /-- `[T: e]` and `[T = e]`: the expression is evaluated by the first read that succeeds, and never again. -/
  once : ∀ {O E S : Type} (W : World O E S) {T P A U}, Heap W T P A U → ∀ x e s, ((W.tv x s).bound = none → (W.tv x s).evBound = some e → Once W (F.typevarBound W x) e s (T x)) ∧ ((W.tv x s).cons = none → (W.tv x s).evCons = some e → Once W (F.typevarConstraints W x) e s (T x)) ∧
    ((W.tv x s).dflt = none → (W.tv x s).evDflt = some e → Once W (F.typevarDefault W x) e s (T x)) ∧ ((W.ps x s).dflt = none → (W.ps x s).evDflt = some e → Once W (F.paramspecDefault W x) e s (P x) ∧ Once W (F.tvtDefault W x) e s (P x))
  /-- What the compiler makes for `[T: b = d]`: nothing is evaluated, repr() is the name, and has_default() is True. -/
  compiled : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) {T P A U}, Heap W T P A U → ∀ name b d s, ∃ x s1 s2, Gives (F.makeTypevar W name (some b) none) s (.ok x, s1) ∧ Gives (F.setDefault W x d) s1 (.ok x, s2) ∧ W.tv x s2 = ⟨name, none, some b, none, none, none, some d, false, false, true⟩ ∧
    Gives (F.typevarRepr W x) s2 (.ok name, s2) ∧ Gives (F.typevarHasDefault W x) s2 (.ok (W.ofBool true), s2) ∧ Gives (F.typevarEvBound W x) s2 (.ok b, s2)
  /-- P.args twice: two objects, whose `__origin__` is P, and `==` of them is that of P with itself. -/
  args : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) {T P A U}, Heap W T P A U → ∀ p s, ∃ a s1 b s2, Gives (F.paramspecArgs W p) s (.ok a, s1) ∧ Gives (F.paramspecArgs W p) s1 (.ok b, s2) ∧ a ≠ b ∧ W.origin a s2 = p ∧ W.origin b s2 = p ∧
    ∀ r s3, W.richCompare p p .eq s2 = (.ok r, s3) → Gives (F.attrCompare W a b .eq) s2 (.ok r, s3)

section
variable [DecidableEq O] {W : World O E S} {T P A U : O → S → Prop} {s : S}
omit [DecidableEq O] in
theorem call_ok {K : O → Prop} (h : ∀ m, K m) : CallerAt W s K := caller_iff.2 (h _)
omit [DecidableEq O] in
theorem name_ok {β : Type} {n : String} {x : O} {y : Res E S β} {K : Prop} (h : W.isStr x s = true) (k : K) : NameAt W n x s y K := ⟨fun _ => k, fun q => by rw [h] at q; cases q⟩
omit [DecidableEq O] in
theorem flag0 {β : Type} {y : Res E S β} {K : Bool → S → Prop} (k : K false s) : FlagAt W none s y K := (opt_none rfl).2 k
omit [DecidableEq O] in
theorem var0 {β : Type} {y : Res E S β} {K : Prop} (k : K) : VarianceAt false false false s y K := ⟨fun q => (nomatch q.1), fun _ => ⟨fun q => (nomatch q.1), fun _ => k⟩⟩
omit [DecidableEq O] in
theorem mk {α : Type} {r : α × S} : Made r fun p s => ((.ok r.1, r.2) : Res E S α) = (.ok p, s) := by rintro _ _ rfl; rfl
omit [DecidableEq O] in
theorem mk2 {α : Type} {r : α × S} {P : α → S → Prop} (h : P r.1 r.2) : Made r P := by rintro _ _ rfl; exact h
omit [DecidableEq O] in
theorem lazy_some {β : Type} {v ev : Option O} {keep : Option O → S → S} {y : Res E S β} {N K} {a : O} (h : v = some a) (k : K a s) : LazyAt W v ev keep s y N K := (opt_some h).2 k
omit [DecidableEq O] in
theorem lazy_none {β : Type} {v ev : Option O} {keep : Option O → S → S} {y : Res E S β} {N K} (h : v = none) (g : ev = none) (k : N) : LazyAt W v ev keep s y N K := (opt_none h).2 ((opt_none g).2 k)
omit [DecidableEq O] in
theorem once_of {v ev : Option O} {e : O} {keep : Option O → S → S} {get : L E S O} {N : O → S → Res E S O → Prop} {good : S → Prop} {rd : S → Option O} (hv : v = none) (he : ev = some e)
    (h : ∀ y, LazyAt W v ev keep s y (N e s y) (fun r s => y = (.ok r, s)) → Gives get s y) (k : ∀ v s1, good s1 → rd (keep (some v) s1) = some v) (g : ∀ s v, rd s = some v → Gives get s (.ok v, s)) : Once W get e s good := by
  intro r s1 hc hg
  refine ⟨keep (some r) s1, h _ ((opt_none hv).2 ((opt_some he).2 ?_)), g _ _ (k _ _ hg)⟩
  rw [hc]; rfl
omit [DecidableEq O] in
/-- The object that a constructor makes, with `__module__` -/
theorem alloc_tv (H : Heap W T P A U) (r : Tv O) (m : O) (s : S) : ∃ x s', AllocAt W (W.newTv r s) (some m) (.ok x, s') ∧ T x s' ∧ W.tv x s' = r ∧ ∀ t, U t s → W.items t s' = W.items t s := by
  obtain ⟨a, b, c⟩ := H.newTv r s
  obtain ⟨s', h, d, e, f⟩ := H.moduleT _ m _ a
  exact ⟨_, s', mk2 ((opt_some rfl).2 (by rw [h]; rfl)), d, e.trans b, fun t u => (f t (c t u).1).trans (c t u).2⟩
omit [DecidableEq O] in
theorem alloc_ps (H : Heap W T P A U) (t : O) (r : Ps O) (m : O) (s : S) : ∃ x s', AllocAt W (W.newPs t r s) (some m) (.ok x, s') ∧ P x s' ∧ W.ps x s' = r := by
  obtain ⟨a, b, _⟩ := H.newPs t r s
  obtain ⟨s', h, d, e⟩ := H.moduleP _ m _ a
  exact ⟨_, s', mk2 ((opt_some rfl).2 (by rw [h]; rfl)), d, e.trans b⟩
omit [DecidableEq O] in
theorem w1' {f : S → L E S O} {y : Res E S O} (h : Gives (f s) s y) : Gives (withS f) s y := h
omit [DecidableEq O] in
theorem ask_mono {α β : Type} {r : Except E α × S} {y : Res E S β} {K K' : α → S → Prop} (h : ∀ a s, K a s → K' a s) (g : Ask r y K) : Ask r y K' := by
  rcases r with ⟨_ | a, s⟩
  · exact g
  · exact h _ _ g
omit [DecidableEq O] in
theorem check_mono {β : Type} {x : O} {m : String} {y : Res E S β} {K K' : O → S → Prop} (h : ∀ a s, K a s → K' a s) (g : CheckAt W x m s y K) : CheckAt W x m s y K' :=
  ⟨fun e => h _ _ (g.1 e), fun e t s q => ask_mono (fun _ _ => ask_mono fun _ _ => ask_mono h) (g.2 e t s q)⟩
theorem dflts {P : O → O → Prop} {b d : Option O} {b0 d0 : O} (h : P (b.getD b0) (d.getD d0)) : ∀ b' d', (b = none → b' = b0) → (∀ v, b = some v → b' = v) → (d = none → d' = d0) → (∀ v, d = some v → d' = v) → P b' d' := defaults.2 h
end

theorem deep : Deep fns where
  plain W T P A U H name s hs := by
    obtain ⟨x, s', h, t, e, _⟩ := alloc_tv H ⟨name, none, none, none, none, some W.noDefault, none, false, false, false⟩ (caller_ W s) s
    refine ⟨x, s', (law.typevarNew ..).1 (name_ok hs (flag0 (flag0 (flag0 (dflts (var0 ⟨fun _ => ⟨nofun, fun _ => caller_iff.2 h, fun q => absurd q (by decide : ¬2 ≤ 0)⟩, fun q => absurd rfl q⟩)))))), t, e, ?_, ?_, ?_, ?_, ?_⟩
    · exact (law.typevarBound ..).1 (lazy_none (by rw [e]) (by rw [e]) rfl)
    · exact (law.typevarDefault ..).1 (lazy_some (by rw [e]) rfl)
    · exact (law.typevarHasDefault ..).1 ⟨fun _ => rfl, fun q => absurd ⟨by rw [e], .inr (by rw [e])⟩ q⟩
    · exact (law.typevarReduce ..).1 (by rw [e])
    · refine (law.typevarRepr ..).1 ?_
      rw [e]; exact ⟨nofun, fun _ => ⟨nofun, nofun, fun _ _ => mk⟩⟩
  constrained W T P A U H name l s hs hl := by
    obtain ⟨u, i⟩ := H.newTuple l s
    obtain ⟨x, s', h, t, e, f⟩ := alloc_tv H ⟨name, none, none, some (W.newTuple l s).1, none, some W.noDefault, none, false, false, false⟩ (caller_ W (W.newTuple l s).2) (W.newTuple l s).2
    refine ⟨x, (W.newTuple l s).1, s', (law.typevarNew ..).1 (name_ok hs (flag0 (flag0 (flag0 (dflts (var0 ⟨fun _ => ⟨fun q => by omega, fun q => by rw [q] at hl; exact absurd hl (by decide : ¬2 ≤ 0), fun _ => ⟨fun q => absurd rfl q, fun _ => mk2 (caller_iff.2 h)⟩⟩, fun q => absurd rfl q⟩)))))), ?_, (f _ u).trans i, ?_⟩
    · exact (law.typevarConstraints ..).1 (lazy_some (by rw [e]) rfl)
    · exact (law.typevarBound ..).1 (lazy_none (by rw [e]) (by rw [e]) rfl)
  bounded W T P A U H name b b' s s1 hs hb hc := by
    obtain ⟨x, s', h, t, e, _⟩ := alloc_tv H ⟨name, some b', none, none, none, some W.noDefault, none, false, false, false⟩ (caller_ W s1) s1
    have hn : Gives (typevarNewImpl_ W name [] b W.noDefault false false false) s (.ok x, s') := by
      refine newtv_iff.1 (var0 ⟨fun q => absurd q hb, fun _ => ?_⟩)
      have g : Gives (typeCheck_ W b "Bound must be a type." >>= fun v => withS fun s => typevarAlloc_ W name (some v) none none none (some W.noDefault) false false false (some (caller_ W s))) s (.ok x, s') :=
        gives_bind.2 ⟨_, hc, (w1' (alloc_iff.1 h))⟩
      have g := (check_iff (K := fun v s => CallerAt W s fun m => AllocAt W (W.newTv ⟨name, some v, none, none, none, some W.noDefault, none, false, false, false⟩ s) (some m) (.ok x, s')) fun v s => PyLean.CoreLibs.Wkr.w1 (caller_iff.trans alloc_iff)).2 g
      refine check_mono (fun v s k => ⟨nofun, fun _ => k, fun q => absurd q (by decide : ¬2 ≤ 0)⟩) g
    refine ⟨x, s', (law.typevarNew ..).1 (name_ok hs (flag0 (flag0 (flag0 (dflts (newtv_iff.2 hn)))))), (law.typevarBound ..).1 (lazy_some (by rw [e]) rfl), (W.newConst b' s').1, (W.newConst b' s').2, ?_, ?_⟩
    · exact (law.typevarEvBound ..).1 ((opt_none (by rw [e])).2 ((opt_some (by rw [e])).2 mk))
    · intro a n ha h1 h2 h4
      refine (law.constCall ..).1 ⟨fun q => absurd rfl q, fun _ => ⟨fun q => absurd rfl q, fun x q => ?_⟩⟩
      cases q; rw [ha]
      exact ⟨fun q => by omega, fun q => by omega, fun q => by omega, fun _ => ⟨fun q => absurd q h4, fun _ => by rw [H.newConst]⟩⟩
  spec W T P A U H name s hs := by
    constructor
    · obtain ⟨x, s', h, t, e⟩ := alloc_ps H W.paramspecType ⟨name, some W.none, some W.noDefault, none, false, false, false⟩ (caller_ W s) s
      exact ⟨x, s', (law.paramspecNew ..).1 (name_ok hs (flag0 (flag0 (flag0 (dflts (var0 (caller_iff.2 h))))))), t, e, (law.paramspecDefault ..).1 (lazy_some (by rw [e]) rfl)⟩
    · obtain ⟨x, s', h, t, e⟩ := alloc_ps H W.tvtType ⟨name, some W.none, some W.noDefault, none, false, false, false⟩ (caller_ W s) s
      exact ⟨x, s', (law.tvtNew ..).1 (name_ok hs (flag0 (flag0 (flag0 (dflts (var0 (caller_iff.2 h))))))), t, e, (law.tvtDefault ..).1 (lazy_some (by rw [e]) rfl)⟩
  once W T P A U H x e s := by
    refine ⟨fun a b => ?_, fun a b => ?_, fun a b => ?_, fun a b => ⟨?_, ?_⟩⟩
    · exact once_of (rd := fun s => (W.tv x s).bound) (keep := fun v s => W.putTv x { W.tv x s with bound := v } s) (N := fun _ s y => y = (.ok W.none, s)) a b (fun y => (law.typevarBound W x s y).1) (fun v s1 g => by rw [(H.putTv x _ s1 g).2]) fun s v h => (law.typevarBound ..).1 (lazy_some h rfl)
    · exact once_of (rd := fun s => (W.tv x s).cons) (keep := fun v s => W.putTv x { W.tv x s with cons := v } s) (N := fun _ s y => Made (W.newTuple [] s) fun r s => y = (.ok r, s)) a b (fun y => (law.typevarConstraints W x s y).1) (fun v s1 g => by rw [(H.putTv x _ s1 g).2]) fun s v h => (law.typevarConstraints ..).1 (lazy_some h rfl)
    · exact once_of (rd := fun s => (W.tv x s).dflt) (keep := fun v s => W.putTv x { W.tv x s with dflt := v } s) (N := fun _ s y => y = (.ok W.noDefault, s)) a b (fun y => (law.typevarDefault W x s y).1) (fun v s1 g => by rw [(H.putTv x _ s1 g).2]) fun s v h => (law.typevarDefault ..).1 (lazy_some h rfl)
    · exact once_of (rd := fun s => (W.ps x s).dflt) (keep := fun v s => W.putPs x { W.ps x s with dflt := v } s) (N := fun _ s y => y = (.ok W.noDefault, s)) a b (fun y => (law.paramspecDefault W x s y).1) (fun v s1 g => by rw [(H.putPs x _ s1 g).2]) fun s v h => (law.paramspecDefault ..).1 (lazy_some h rfl)
    · exact once_of (rd := fun s => (W.ps x s).dflt) (keep := fun v s => W.putPs x { W.ps x s with dflt := v } s) (N := fun _ s y => y = (.ok W.noDefault, s)) a b (fun y => (law.tvtDefault W x s y).1) (fun v s1 g => by rw [(H.putPs x _ s1 g).2]) fun s v h => (law.tvtDefault ..).1 (lazy_some h rfl)
  compiled W T P A U H name b d s := by
    obtain ⟨t, e, _⟩ := H.newTv ⟨name, none, some b, none, none, none, none, false, false, true⟩ s
    obtain ⟨t2, e2⟩ := H.putTv _ { W.tv (W.newTv ⟨name, none, some b, none, none, none, none, false, false, true⟩ s).1 (W.newTv ⟨name, none, some b, none, none, none, none, false, false, true⟩ s).2 with evDflt := some d } _ t
    rw [e] at t2 e2
    refine ⟨_, _, _, (law.makeTypevar ..).1 mk, (law.setDefault ..).1 ⟨fun _ => by rw [e], fun q => absurd (H.typeTv _ _ t) q⟩, e2, ?_, ?_, ?_⟩
    · exact (law.typevarRepr ..).1 (by rw [e2]; exact ⟨fun _ => rfl, nofun⟩)
    · exact (law.typevarHasDefault ..).1 (by rw [e2]; exact ⟨fun q => (nomatch q.1), fun _ => rfl⟩)
    · exact (law.typevarEvBound ..).1 ((opt_some (by rw [e2])).2 rfl)
  args W T P A U H p s := by
    obtain ⟨a1, o1, t1, _⟩ := H.newAttr W.argsType p s
    obtain ⟨_, o2, t2, k⟩ := H.newAttr W.argsType p (W.newAttr W.argsType p s).2
    obtain ⟨n, ko, kt⟩ := k _ a1
    refine ⟨_, _, _, _, (law.paramspecArgs ..).1 mk, (law.paramspecArgs ..).1 mk, n, ko.trans o1, o2, fun r s3 h => ?_⟩
    refine (law.attrCompare ..).1 ⟨fun _ => ?_, fun q => absurd ⟨(kt.trans t1).trans t2.symm, .inl rfl⟩ q⟩
    rw [ko.trans o1, o2, h]; rfl
end PyLean.CoreLibs.Tva
