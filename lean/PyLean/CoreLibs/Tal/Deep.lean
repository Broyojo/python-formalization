import PyLean.CoreLibs.Tal.Proofs
import PyLean.CoreLibs.Tva.Deep

/-! What the laws mean for a program that makes type aliases and generic classes -/

namespace PyLean.CoreLibs.Tal

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt
open PyLean.CoreLibs.Gal (Made)
open PyLean.CoreLibs.Wkr (opt_none opt_some)
open PyLean.CoreLibs.Uni (bf bf')
open PyLean.CoreLibs.Tva (Al caller_ caller_iff mk mk2 name_ok w1')

variable {O E S : Type}

/-- An alias keeps what is written into it (A says that x is an alias in this state), and a new tuple its items. -/
structure Heap (W : World O E S) (A : O → S → Prop) : Prop where
  newAl : ∀ r s, A (W.newAl r s).1 (W.newAl r s).2 ∧ W.al (W.newAl r s).1 (W.newAl r s).2 = r
  putAl : ∀ x v s, A x s → A x (W.putAl x v s) ∧ W.al x (W.putAl x v s) = v
  newTuple : ∀ l s, W.items (W.newTuple l s).1 (W.newTuple l s).2 = l

structure Deep (F : Fns) : Prop where
  /-- A = TypeAliasType(name, v): `__value__` is v, `__type_params__` is empty, and A[a] is refused. -/
  plain : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) {A}, Heap W A → ∀ name v s, W.isStr name s = true → ∃ x s', Gives (F.new W name v none none) s (.ok x, s') ∧ A x s' ∧ W.al x s' = ⟨name, name, none, none, some v, some (caller_ W.toWorld s)⟩ ∧ Gives (F.value W x) s' (.ok v, s') ∧
    Gives (F.module W x) s' (.ok (caller_ W.toWorld s), s') ∧ Gives (F.repr W x) s' (.ok name, s') ∧ Gives (F.reduce W x) s' (.ok name, s') ∧ (∃ t s2, Gives (F.typeParams W x) s' (.ok t, s2) ∧ W.items t s2 = []) ∧ ∀ a, Gives (F.subscript W x a) s' (.error (.new "TypeError" "Only generic type aliases are subscriptable"), s')
  /-- A = TypeAliasType(name, v, type_params=p) with a tuple p that is not empty and passes the check: `__type_params__` is p itself, and A[a] is the generic alias of A and a. -/
  generic : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) {A}, Heap W A → ∀ name v p s s1, W.isStr name s = true → W.isTuple p s = true → Gives (F.checkParams W (some p)) s (.ok (some p), s1) → ∃ x s', Gives (F.new W name v (some p) none) s (.ok x, s') ∧ A x s' ∧ Gives (F.value W x) s' (.ok v, s') ∧
    Gives (F.typeParams W x) s' (.ok p, s') ∧ ∀ a r s2, W.genericAlias x a s' = (.ok r, s2) → Gives (F.subscript W x a) s' (.ok r, s2)
  /-- Two type parameters, the first with the default d and the second without one, are refused. -/
  order : ∀ {O E S : Type} [DecidableEq O] (W : World O E S), W.typevarType ≠ W.paramspecType → W.typevarType ≠ W.tvtType → ∀ p a b d r s s', W.items p s = [a, b] → W.typeOf a s = W.typevarType → W.typeOf b s = W.typevarType → (W.tv a s).dflt = some d → d ≠ W.noDefault → (W.tv b s).dflt = some W.noDefault → W.repr b s = (.ok r, s') →
    Gives (F.checkParams W (some p)) s (.error (.new "TypeError" ("non-default type parameter '" ++ r ++ "' follows default type parameter")), s')
  /-- `type A = e` and `type A[...] = e`: making it evaluates nothing; repr() is the qualified name of the function; the first `__value__` that succeeds is kept, and the next one gives the same object and calls nothing; after an exception the next one calls again. -/
  compiled : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) {A}, Heap W A → ∀ name p f s, ∃ x s', Gives (F.make W name p f) s (.ok x, s') ∧ A x s' ∧ (W.al x s').value = none ∧ (W.al x s').compute = some f ∧ Gives (F.repr W x) s' (.ok (W.codeName f s), s') ∧ Gives (F.evValue W x) s' (.ok f, s') ∧
    (∀ m, W.fnModule f s' = some m → Gives (F.module W x) s' (.ok m, s'))
  once : ∀ {O E S : Type} (W : World O E S) {A}, Heap W A → ∀ x f s, (W.al x s).value = none → (W.al x s).compute = some f → (∀ v s1, W.callNoArgs f s = (.ok v, s1) → A x s1 → ∃ s2, Gives (F.value W x) s (.ok v, s2) ∧ Gives (F.value W x) s2 (.ok v, s2)) ∧ ∀ e s1, W.callNoArgs f s = (.error e, s1) → Gives (F.value W x) s (.error (.out e), s1)
  /-- What is assigned to `__module__` is read again; after `del` it is None for an alias of the constructor. -/
  assigned : ∀ {O E S : Type} (W : World O E S) {A}, Heap W A → ∀ x s, A x s → (∀ m, ∃ s', Gives (F.setModule W x (some m)) s (.ok (), s') ∧ Gives (F.module W x) s' (.ok m, s')) ∧ ((W.al x s).compute = none → ∃ s', Gives (F.setModule W x none) s (.ok (), s') ∧ Gives (F.module W x) s' (.ok W.none, s'))
  /-- `class C[T]`: typing._GenericAlias is called with Generic and the tuple of the type parameters itself, when there is no TypeVarTuple among them. -/
  bases : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) p g m f r s s1 s2 s3, W.generic s = some g → (∀ x ∈ W.items p s, W.typeOf x s ≠ W.tvtType) → W.imp "typing" s = (.ok m, s1) → W.getAttrString m "_GenericAlias" s1 = (.ok f, s2) → W.call f [g, p] s2 = (.ok r, s3) → Gives (F.subscriptGeneric W p) s (.ok r, s3)

section
variable [DecidableEq O] {W : World O E S} {s : S}
omit [DecidableEq O] in
theorem opt_n {o : Option O} {A : Prop} {B : O → Prop} (h : o = none) (a : A) : Opt o A B := (opt_none h).2 a
omit [DecidableEq O] in
theorem opt_s {o : Option O} {A : Prop} {B : O → Prop} {b : O} (h : o = some b) (a : B b) : Opt o A B := (opt_some h).2 a
omit [DecidableEq O] in
theorem ask_ok {α β : Type} {r : Except E α × S} {a : α} {y : Res E S β} {K : α → S → Prop} (h : r = (.ok a, s)) (k : K a s) : Ask r y K := by subst h; exact k
omit [DecidableEq O] in
theorem has_value {F : Fns} (l : Law F) {x v : O} (h : (W.al x s).value = some v) : Gives (F.value W x) s (.ok v, s) :=
  (l.value W x s _ (.inl (by rw [h]; nofun))).1 ⟨fun w e => by rw [h] at e; cases e; rfl, fun f e => by rw [h] at e; cases e⟩
end

theorem deep : Deep fns where
  plain W A H name v s hs := by
    obtain ⟨a, e⟩ := H.newAl ⟨name, name, none, none, some v, some (caller_ W.toWorld s)⟩ s
    refine ⟨_, _, (law.new W name v none none s _).1 (name_ok hs ⟨fun ⟨_, q, _⟩ => (nomatch q), fun _ => (opt_none rfl).2 ⟨fun _ => caller_iff.2 mk, nofun⟩⟩), a, e, has_value law (by rw [e]), ?_, ?_, ?_, ?_, ?_⟩
    · exact (law.module ..).1 (opt_s (by rw [e]) rfl)
    · exact (law.repr ..).1 (by rw [e])
    · exact (law.reduce ..).1 (by rw [e])
    · exact ⟨_, _, (law.typeParams ..).1 (opt_n (by rw [e]) mk), H.newTuple _ _⟩
    · exact fun b => (law.subscript ..).1 ⟨fun _ => rfl, fun q => absurd (by rw [e]) q⟩
  generic W A H name v p s s1 hs ht hc := by
    obtain ⟨a, e⟩ := H.newAl ⟨name, name, some p, none, some v, some (caller_ W.toWorld s1)⟩ s1
    refine ⟨_, _, ?_, a, has_value law (by rw [e]), (law.typeParams ..).1 (opt_s (by rw [e]) rfl), fun b r s2 h => ?_⟩
    · refine (law.new W name v (some p) none s _).1 (name_ok hs ⟨fun ⟨q, h, n⟩ => (by cases h; rw [ht] at n; cases n), fun _ => ?_⟩)
      refine (checked_iff (k := fun c => withS fun s => make (W.newAl ⟨name, name, c, none, some v, some (caller_ W.toWorld s)⟩)) fun c s => ?_).2 (gives_bind.2 ⟨_, hc, w1' (PyLean.CoreLibs.Gal.ml.1 mk)⟩)
      exact Iff.trans ⟨fun q => q.1 (.inl rfl), fun q => ⟨fun _ => q, nofun⟩⟩ (PyLean.CoreLibs.Wkr.w1 (caller_iff.trans PyLean.CoreLibs.Gal.ml))
    · exact (law.subscript ..).1 ⟨fun q => (by rw [e] at q; cases q), fun _ => (by rw [h]; rfl)⟩
  order W h1 h2 p a b d r s s' hi ha hb hd hn hb' hr := by
    refine (law.checkParams ..).1 (opt_some rfl |>.2 ⟨fun q => (by rw [hi] at q; cases q), fun _ => ?_⟩)
    rw [hi]
    refine ⟨fun _ => (opt_some hd).2 ⟨fun _ => ⟨fun _ => (opt_some hb').2 ⟨fun q => absurd rfl q, fun _ => ⟨nofun, fun _ => (by rw [hr]; rfl)⟩⟩, fun q => absurd hb q⟩, fun q => absurd q hn⟩, fun q => absurd ha q⟩
  compiled W A H name p f s := by
    obtain ⟨a, e⟩ := H.newAl ⟨name, W.codeName f s, convert_ W (some p) s, some f, none, none⟩ s
    refine ⟨_, _, w1' (PyLean.CoreLibs.Gal.ml.1 mk), a, by rw [e], by rw [e], (law.repr ..).1 (by rw [e]), ?_, fun m h => ?_⟩
    · exact (law.evValue W _ _ _ (.inr (by rw [e]; nofun))).1 ⟨fun g q => (by rw [e] at q; cases q; rfl), fun g q => (by rw [e] at q; cases q)⟩
    · exact (law.module ..).1 (opt_n (by rw [e]) (opt_s (by rw [e]) (opt_s h rfl)))
  once W A H x f s hv hf := by
    have hx : (W.al x s).value ≠ none ∨ (W.al x s).compute ≠ none := .inr (by rw [hf]; nofun)
    refine ⟨fun v s1 h g => ⟨W.putAl x { W.al x s1 with value := some v } s1, (law.value W x s _ hx).1 ⟨fun w q => (by rw [hv] at q; cases q), fun g _ q => ?_⟩, has_value law (by rw [(H.putAl x _ s1 g).2])⟩, fun e s1 h => (law.value W x s _ hx).1 ⟨fun w q => (by rw [hv] at q; cases q), fun g _ q => ?_⟩⟩
    · rw [hf] at q; cases q; rw [h]; rfl
    · rw [hf] at q; cases q; rw [h]; rfl
  assigned W A H x s h := by
    refine ⟨fun m => ⟨_, (law.setModule ..).1 rfl, (law.module ..).1 (opt_s (by rw [(H.putAl x _ s h).2]) rfl)⟩, fun g => ⟨_, (law.setModule ..).1 rfl, (law.module ..).1 (opt_n (by rw [(H.putAl x _ s h).2]) (opt_n (by rw [(H.putAl x _ s h).2]; exact g) rfl))⟩⟩
  bases W p g m f r s s1 s2 s3 hg hp h1 h2 h3 := by
    refine (law.subscriptGeneric ..).1 (opt_s hg ⟨fun _ => ?_, fun ⟨x, a, b⟩ => absurd b (hp x a)⟩)
    exact ask_ok h1 (ask_ok h2 (ask_ok h3 rfl))
end PyLean.CoreLibs.Tal
