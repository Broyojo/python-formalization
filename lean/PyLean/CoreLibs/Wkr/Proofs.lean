import PyLean.CoreLibs.Wkr.Laws

/-! Each function of Objects/weakrefobject.c gives what its law says. -/

namespace PyLean.CoreLibs.Wkr

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt
open PyLean.CoreLibs.Cvar (step ptrText step_iff make_iff withS_bind bind_last bool_iff eq_iff' pair_iff opt_bind)

section
variable {O E S α β : Type} {W : World O E S} {s : S} {y : Res E S β}
/-- The rules for the head of a program -/
theorem bb {m : L E S α} {f : α → L E S β} {γ : Type} {k : β → L E S γ} {y : Res E S γ} {A : Prop} (h : A ↔ Gives (m >>= fun a => f a >>= k) s y) : A ↔ Gives ((m >>= f) >>= k) s y := h.trans bind_bind.symm
theorem sb {f : S → S} {k : Unit → L E S β} {A : Prop} (h : A ↔ Gives (k ()) (f s) y) : A ↔ Gives (step f >>= k) s y := h.trans step_iff.symm
theorem wb {f : S → L E S α} {k : α → L E S β} {A : Prop} (h : A ↔ Gives (f s >>= k) s y) : A ↔ Gives (withS f >>= k) s y := h.trans withS_bind.symm
theorem w1 {f : S → L E S β} {A : Prop} (h : A ↔ Gives (f s) s y) : A ↔ Gives (withS f) s y := h.trans (gives_congr fun _ _ => rfl)
theorem pb {a : α} {k : α → L E S β} {A : Prop} (h : A ↔ Gives (k a) s y) : A ↔ Gives (pure a >>= k) s y := h.trans pure_bind_iff.symm
theorem mb {f : S → α × S} {k : α → L E S β} {A : Prop} (h : A ↔ Gives (k (f s).1) (f s).2 y) : A ↔ Gives (make f >>= k) s y := h.trans make_iff.symm
theorem s1 {f : S → S} {y : Res E S Unit} : y = (.ok (), f s) ↔ Gives (step f) s y := ⟨fun h => ⟨0, by rw [h]; rfl⟩, fun ⟨_, h⟩ => (Option.some.inj h).symm⟩
theorem opt_none {o : Option α} {A : Prop} {B : α → Prop} (h : o = none) : Opt o A B ↔ A := by subst h; exact ⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, nofun⟩⟩
theorem opt_some {o : Option α} {a : α} {A : Prop} {B : α → Prop} (h : o = some a) : Opt o A B ↔ B a := by subst h; exact ⟨fun g => g.2 a rfl, fun g => ⟨nofun, fun _ e => by cases e; exact g⟩⟩
theorem back_eq : ∀ (l : List O) (s : S), l.foldl (fun s o => W.drop o s) s = giveBack W l s
  | [], _ => rfl
  | _ :: l, _ => back_eq l _
theorem drop_iff {f : Op E S β} {l : List O} : EndsWith W (f s) l y ↔ Gives (opDrop W f l) s y := by
  unfold opDrop; refine Iff.trans ?_ ask_last; rw [back_eq]
  rcases f s with ⟨e | a, s'⟩
  · exact ⟨fun g => g.2 e s' rfl, fun g => ⟨fun _ _ z => (by cases z), fun _ _ z => (by cases z; exact g)⟩⟩
  · exact ⟨fun g => g.1 a s' rfl, fun g => ⟨fun _ _ z => (by cases z; exact g), fun _ _ z => (by cases z)⟩⟩
theorem get_some {r o : O} : getRef W r s = some o ↔ Leads W r o s := by
  unfold getRef Leads
  cases (W.ref r s).obj with
  | none => exact ⟨nofun, fun g => nomatch g.1⟩
  | some x =>
    dsimp only; cases h : W.zero x s
    · rw [ite_eq_right (by decide)]; exact ⟨fun g => ⟨g, by cases g; exact h⟩, fun g => g.1⟩
    · rw [ite_eq_left rfl]; exact ⟨nofun, fun g => by have := g.2; cases g.1; rw [h] at this; cases this⟩
theorem get_none {r : O} : getRef W r s = none ↔ Dead W r s := by
  constructor
  · intro h o g; rw [get_some.2 g] at h; cases h
  · intro h; cases g : getRef W r s with | none => rfl | some o => exact (h o (get_some.1 g)).elim
theorem live_iff {r : O} {A : O → Prop} {B : Prop} : ((∀ o, Leads W r o s → A o) ∧ (Dead W r s → B)) ↔ Opt (getRef W r s) B A :=
  ⟨fun g => ⟨fun h => g.2 (get_none.1 h), fun o h => g.1 o (get_some.1 h)⟩, fun g => ⟨fun o h => g.2 o (get_some.2 h), fun h => g.1 (get_none.2 h)⟩⟩
theorem proxy_ty {t : Ty} : isProxyTy t = true ↔ t = .proxy ∨ t = .callable := by unfold isProxyTy; exact decide_eq_true_iff
theorem ref_ty {t : Ty} : isRefTy t = true ↔ t = .ref := by unfold isRefTy; exact decide_eq_true_iff
theorem proxy_iff {x : O} : (W.isWr x s = true ∧ isProxyTy (W.ty x s) = true) ↔ Proxy W x s := and_congr Iff.rfl proxy_ty
theorem unwrap_iff {x : O} {k : O → L E S β} {K : O → Prop} (h : ∀ o, K o ↔ Gives (k o) s y) : Unwrap W [] x s y K ↔ Gives (unwrap_ W x >>= k) s y := by
  unfold Unwrap unwrap_; refine wb ?_; rw [ite_bind]
  by_cases p : W.isWr x s = true ∧ isProxyTy (W.ty x s) = true
  · rw [ite_eq_left p]; have q := proxy_iff.1 p
    refine (⟨fun g => g.2 q, fun g => ⟨fun n => absurd q n, fun _ => g⟩⟩ : _ ↔ _).trans (live_iff.trans ?_)
    unfold check_; cases getRef W x s with
    | none => exact (opt_none rfl).trans fail_bind
    | some o => exact (opt_some rfl).trans (pb (h o))
  · rw [ite_eq_right p]; have q := fun z => p (proxy_iff.2 z)
    exact (⟨fun g => g.1 q, fun g => ⟨fun _ => g, fun z => absurd z q⟩⟩ : _ ↔ _).trans (pb (h x))
theorem next_iff {held : List O} {x : O} {k : O → L E S β} {K : O → Prop} (h : ∀ o, K o ↔ Gives (k o) s y) : Unwrap W held x s y K ↔ Gives (unwrapNext W held x >>= k) s y := by
  unfold Unwrap unwrapNext; refine wb ?_; rw [ite_bind]
  by_cases p : W.isWr x s = true ∧ isProxyTy (W.ty x s) = true
  · rw [ite_eq_left p]; have q := proxy_iff.1 p
    refine (⟨fun g => g.2 q, fun g => ⟨fun n => absurd q n, fun _ => g⟩⟩ : _ ↔ _).trans (live_iff.trans ?_)
    cases getRef W x s with
    | none => refine (opt_none rfl).trans (bb (sb ?_)); rw [back_eq]; exact fail_bind
    | some o => exact (opt_some rfl).trans (pb (h o))
  · rw [ite_eq_right p]; have q := fun z => p (proxy_iff.2 z)
    exact (⟨fun g => g.1 q, fun g => ⟨fun _ => g, fun z => absurd z q⟩⟩ : _ ↔ _).trans (pb (h x))
theorem refers_iff {x : O} {k : O → L E S β} {K : O → Prop} (h : ∀ o, K o ↔ Gives (k o) s y) : Refers W x s y K ↔ Gives (referent_ W x >>= k) s y := by
  unfold Refers referent_; refine live_iff.trans (wb ?_)
  unfold check_; cases getRef W x s with
  | none => exact (opt_none rfl).trans fail_bind
  | some o => exact (opt_some rfl).trans (pb (h o))
theorem bref_iff {r : O} : isBasicRef_ W r s = true ↔ BRef W r s := by unfold isBasicRef_ BRef; rw [Bool.and_eq_true, ref_ty, Option.isNone_iff_eq_none]
theorem bproxy_iff {r : O} : isBasicProxy_ W r s = true ↔ BProxy W r s := by unfold isBasicProxy_ BProxy; rw [Bool.and_eq_true, proxy_ty, Option.isNone_iff_eq_none]
theorem basic_iff {r : O} : isBasic_ W r s = true ↔ BRef W r s ∨ BProxy W r s := by unfold isBasic_; rw [Bool.or_eq_true, bref_iff, bproxy_iff]
theorem not_both {r : O} (a : BRef W r s) (b : BProxy W r s) : False := by have := a.2; rcases b.2 with h | h <;> rw [h] at this <;> cases this
/-- get_basic_refs() by its cases -/
theorem basics_ref {r : O} {t} (h : BRef W r s) : basics_ W (r :: t) s = (some r, match t with | [] => none | n :: _ => if isBasicProxy_ W n s = true then some n else none) := by
  unfold basics_ isBasicProxy_; dsimp only; rw [ite_eq_right (by rw [h.1]; exact Bool.false_ne_true), ite_eq_left (ref_ty.2 h.2)]
  cases t with | nil => rfl | cons n t => dsimp only; simp only [Bool.and_eq_true]
theorem basics_two {r p : O} {t} (h : BRef W r s) (g : BProxy W p s) : basics_ W (r :: p :: t) s = (some r, some p) := by rw [basics_ref h]; dsimp only; rw [ite_eq_left (bproxy_iff.2 g)]
theorem basics_one {r p : O} {t} (h : BRef W r s) (g : ¬BProxy W p s) : basics_ W (r :: p :: t) s = (some r, none) := by rw [basics_ref h]; dsimp only; rw [ite_eq_right (fun z => g (bproxy_iff.1 z))]
theorem basics_proxy {p : O} {t} (h : BProxy W p s) : basics_ W (p :: t) s = (none, some p) := by
  unfold basics_; dsimp only; rw [ite_eq_right (by rw [h.1]; exact Bool.false_ne_true), ite_eq_right (fun z => by have := ref_ty.1 z; rcases h.2 with x | x <;> rw [x] at this <;> cases this), ite_eq_left (proxy_ty.2 h.2)]
theorem basics_other {x : O} {t} (h : ¬BRef W x s) (g : ¬BProxy W x s) : basics_ W (x :: t) s = (none, none) := by
  unfold basics_; dsimp only
  by_cases c : (W.ref x s).cb = none
  · rw [ite_eq_right (by rw [c]; exact Bool.false_ne_true), ite_eq_right (fun z => h ⟨c, ref_ty.1 z⟩), ite_eq_right (fun z => g ⟨c, proxy_ty.1 z⟩)]
  · rw [ite_eq_left (by rw [Option.isSome_iff_ne_none]; exact c)]
theorem basics_ok (W : World O E S) (l : List O) (s : S) : (∀ r, (basics_ W l s).1 = some r ↔ FirstRef W l s r) ∧ ∀ p, (basics_ W l s).2 = some p ↔ FirstProxy W l s p := by
  cases l with
  | nil => exact ⟨fun r => ⟨nofun, fun ⟨_, _, e⟩ => nomatch e⟩, fun p => ⟨nofun, fun ⟨_, e⟩ => by rcases e with ⟨_, e⟩ | ⟨_, _, e, _⟩ <;> cases e⟩⟩
  | cons x t =>
    by_cases a : BRef W x s
    · rw [basics_ref a]
      refine ⟨fun r => ⟨fun e => by cases e; exact ⟨a, t, rfl⟩, fun ⟨_, _, e⟩ => by cases e; rfl⟩, fun p => ?_⟩
      cases t with
      | nil => exact ⟨nofun, fun ⟨b, e⟩ => by
          rcases e with ⟨_, e⟩ | ⟨_, _, e, _⟩ <;> cases e
          exact (not_both a b).elim⟩
      | cons n t =>
        dsimp only; by_cases b : BProxy W n s
        · rw [ite_eq_left (bproxy_iff.2 b)]
          refine ⟨fun e => by cases e; exact ⟨b, .inr ⟨x, t, rfl, a⟩⟩, fun ⟨c, e⟩ => ?_⟩
          rcases e with ⟨_, e⟩ | ⟨_, _, e, _⟩ <;> cases e
          · exact (not_both a c).elim
          · rfl
        · rw [ite_eq_right (fun z => b (bproxy_iff.1 z))]
          refine ⟨nofun, fun ⟨c, e⟩ => ?_⟩
          rcases e with ⟨_, e⟩ | ⟨_, _, e, _⟩ <;> cases e
          · exact (not_both a c).elim
          · exact (b c).elim
    · by_cases b : BProxy W x s
      · rw [basics_proxy b]
        refine ⟨fun r => ⟨nofun, fun ⟨c, _, e⟩ => by cases e; exact (a c).elim⟩, fun p => ⟨fun e => by cases e; exact ⟨b, .inl ⟨t, rfl⟩⟩, fun ⟨_, e⟩ => ?_⟩⟩
        rcases e with ⟨_, e⟩ | ⟨_, _, e, c⟩ <;> cases e
        · rfl
        · exact (a c).elim
      · rw [basics_other a b]
        refine ⟨fun r => ⟨nofun, fun ⟨c, _, e⟩ => by cases e; exact (a c).elim⟩, fun p => ⟨nofun, fun ⟨d, e⟩ => ?_⟩⟩
        rcases e with ⟨_, e⟩ | ⟨_, _, e, c⟩ <;> cases e
        · exact (b d).elim
        · exact (a c).elim
theorem reuse_ok (W : World O E S) (l : List O) (t : Ty) (cb : Option O) (s : S) (r : O) : reuse_ W l t cb s = some r ↔ Again W l t cb s r := by
  obtain ⟨b1, b2⟩ := basics_ok W l s
  have pick : ∀ c : Option O, (match c with | some c => if W.zero c s = false then some c else none | none => none) = some r ↔ c = some r ∧ W.zero r s = false := by
    intro c; cases c with
    | none => exact ⟨nofun, fun g => nomatch g.1⟩
    | some c =>
      dsimp only; by_cases z : W.zero c s = false
      · rw [ite_eq_left z]; exact ⟨fun e => ⟨e, by cases e; exact z⟩, fun e => e.1⟩
      · rw [ite_eq_right z]; exact ⟨nofun, fun ⟨e, g⟩ => by cases e; exact (z g).elim⟩
  unfold reuse_ Again
  cases cb with
  | some c => rw [ite_eq_left (show (some c).isSome = true from rfl)]; exact ⟨nofun, fun g => nomatch g.1⟩
  | none =>
    rw [ite_eq_right (show ¬(none : Option O).isSome = true from Bool.false_ne_true)]; refine (pick _).trans ?_
    by_cases a : t = .ref
    · have n : ¬(t = .proxy ∨ t = .callable) := by subst a; simp
      rw [ite_eq_right n, ite_eq_left a, b1]
      exact ⟨fun g => ⟨rfl, g.2, .inl ⟨a, g.1⟩⟩, fun ⟨_, g, h⟩ => ⟨by rcases h with h | h; exact h.2; exact (n h.1).elim, g⟩⟩
    · by_cases b : t = .proxy ∨ t = .callable
      · rw [ite_eq_left b, b2]
        exact ⟨fun g => ⟨rfl, g.2, .inr ⟨b, g.1⟩⟩, fun ⟨_, g, h⟩ => ⟨by rcases h with h | h; exact (a h.1).elim; exact h.2, g⟩⟩
      · rw [ite_eq_right b, ite_eq_right a]
        exact ⟨fun g => (nomatch g.1), fun ⟨_, _, h⟩ => by rcases h with h | h; exact (a h.1).elim; exact (b h.1).elim⟩
theorem after_ok [DecidableEq O] (new prev : O) : ∀ a b, prev ∉ a → insertAfter_ new prev (a ++ prev :: b) = a ++ prev :: new :: b
  | [], b, _ => by show (if prev = prev then _ else _) = _; rw [ite_eq_left rfl]; rfl
  | x :: a, b, h => by
    show (if x = prev then x :: new :: (a ++ prev :: b) else x :: insertAfter_ new prev (a ++ prev :: b)) = x :: (a ++ prev :: new :: b)
    rw [ite_eq_right (fun e => h (by rw [e]; exact List.mem_cons_self)), after_ok new prev a b fun m => h (List.mem_cons_of_mem _ m)]
theorem only {A : Prop} {l' v : List O} (h1 : A → l' = v) (h2 : l' = v → A) : A ↔ l' = v := ⟨h1, h2⟩
theorem put_ok [DecidableEq O] (W : World O E S) (new : O) (l : List O) (s : S) (l' : List O) : Put W new l s l' ↔ l' = insert_ W new l s := by
  have fr : ∀ {x t r}, FirstRef W (x :: t) s r → x = r ∧ BRef W r s := fun ⟨c, _, e⟩ => by cases e; exact ⟨rfl, c⟩
  unfold Put insert_; dsimp only
  by_cases n1 : BRef W new s
  · rw [ite_eq_left (bref_iff.2 n1)]
    exact ⟨fun g => g.1 n1, fun e => ⟨fun _ => e, fun h => (not_both n1 h).elim, fun h => (h n1).elim⟩⟩
  rw [ite_eq_right (fun z => n1 (bref_iff.1 z))]
  by_cases n2 : BProxy W new s
  · rw [ite_eq_left (bproxy_iff.2 n2)]
    refine Iff.trans (b := (∀ r t, l = r :: t → BRef W r s → l' = r :: new :: t) ∧ ((∀ r, ¬FirstRef W l s r) → l' = new :: l)) ⟨fun g => g.2.1 n2, fun g => ⟨fun h => (n1 h).elim, fun _ => g, fun _ h => (h n2).elim⟩⟩ ?_
    cases l with
    | nil => exact ⟨fun g => g.2 (fun r ⟨_, _, e⟩ => nomatch e), fun e => ⟨nofun, fun _ => e⟩⟩
    | cons x t =>
      by_cases a : BRef W x s
      · rw [basics_ref a]; show _ ↔ l' = insertAfter_ new x (x :: t)
        rw [show insertAfter_ new x (x :: t) = x :: new :: t from after_ok new x [] t (by simp)]
        exact ⟨fun g => g.1 x t rfl a, fun e => ⟨fun _ _ z _ => by cases z; exact e, fun z => (z x ⟨a, t, rfl⟩).elim⟩⟩
      · have : (basics_ W (x :: t) s).1 = none := by
          by_cases b : BProxy W x s
          · rw [basics_proxy b]
          · rw [basics_other a b]
        rw [this]
        exact ⟨fun g => g.2 fun r z => by obtain ⟨e, c⟩ := fr z; subst e; exact a c, fun e => ⟨fun _ _ z c => by cases z; exact (a c).elim, fun _ => e⟩⟩
  · rw [ite_eq_right (fun z => n2 (bproxy_iff.1 z))]
    refine Iff.trans ⟨fun g => g.2.2 n1 n2, fun g => ⟨fun h => (n1 h).elim, fun h => (n2 h).elim, fun _ _ => g⟩⟩ ?_
    cases l with
    | nil => exact ⟨fun g => g.2.2 (fun r ⟨_, _, e⟩ => nomatch e) (fun p ⟨_, e⟩ => by rcases e with ⟨_, e⟩ | ⟨_, _, e, _⟩ <;> cases e), fun e => ⟨nofun, nofun, fun _ _ => e⟩⟩
    | cons x t =>
      by_cases a : BRef W x s
      · have one : (∀ p, ¬FirstProxy W (x :: t) s p) → ((((∀ r p t', x :: t = r :: p :: t' → BRef W r s → BProxy W p s → l' = r :: p :: new :: t') ∧
            (∀ x' t', x :: t = x' :: t' → (BProxy W x' s ∨ (BRef W x' s ∧ ∀ p, ¬FirstProxy W (x :: t) s p)) → l' = x' :: new :: t') ∧ ((∀ r, ¬FirstRef W (x :: t) s r) → (∀ p, ¬FirstProxy W (x :: t) s p) → l' = new :: x :: t))) ↔ l' = insertAfter_ new x (x :: t)) := fun np => by
          rw [show insertAfter_ new x (x :: t) = x :: new :: t from after_ok new x [] t (by simp)]
          exact ⟨fun g => g.2.1 x t rfl (.inr ⟨a, np⟩), fun e => ⟨fun r p t' z c d => by cases z; exact (np p ⟨d, .inr ⟨x, t', rfl, a⟩⟩).elim, fun _ _ z _ => by cases z; exact e, fun z => (z x ⟨a, t, rfl⟩).elim⟩⟩
        have pr : ∀ {p}, FirstProxy W (x :: t) s p → ∃ t', t = p :: t' ∧ BProxy W p s := fun ⟨d, e⟩ => by
          rcases e with ⟨_, e⟩ | ⟨_, t', e, _⟩ <;> cases e
          · exact (not_both a d).elim
          · exact ⟨t', rfl, d⟩
        cases t with
        | nil => rw [basics_ref a]; exact one fun p z => by obtain ⟨_, e, _⟩ := pr z; cases e
        | cons n t =>
          by_cases b : BProxy W n s
          · have ne : x ≠ n := fun e => not_both a (by rw [e]; exact b)
            rw [basics_two a b]
            show _ ↔ l' = insertAfter_ new n (x :: n :: t)
            rw [show insertAfter_ new n (x :: n :: t) = x :: n :: new :: t from after_ok new n [x] t (by simpa using ne.symm)]
            refine ⟨fun g => g.1 x n t rfl a b, fun e => ⟨fun _ _ _ z _ _ => by cases z; exact e, fun x' t' z c => ?_, fun z => (z x ⟨a, _, rfl⟩).elim⟩⟩
            cases z; rcases c with c | c
            · exact (not_both a c).elim
            · exact (c.2 n ⟨b, .inr ⟨x, t, rfl, a⟩⟩).elim
          · rw [basics_one a b]
            exact one fun p z => by obtain ⟨_, e, d⟩ := pr z; cases e; exact b d
      · by_cases b : BProxy W x s
        · rw [basics_proxy b]; show _ ↔ l' = insertAfter_ new x (x :: t)
          rw [show insertAfter_ new x (x :: t) = x :: new :: t from after_ok new x [] t (by simp)]
          exact ⟨fun g => g.2.1 x t rfl (.inl b), fun e => ⟨fun _ _ _ z c _ => by cases z; exact (a c).elim, fun _ _ z _ => by cases z; exact e, fun _ z => (z x ⟨b, .inl ⟨t, rfl⟩⟩).elim⟩⟩
        · rw [basics_other a b]
          refine ⟨fun g => g.2.2 (fun r z => by obtain ⟨e, c⟩ := fr z; subst e; exact a c) (fun p ⟨d, e⟩ => ?_), fun e => ⟨fun _ _ _ z c _ => by cases z; exact (a c).elim, fun _ _ z c => ?_, fun _ _ => e⟩⟩
          · rcases e with ⟨_, e⟩ | ⟨_, _, e, c⟩ <;> cases e
            · exact b d
            · exact a c
          · cases z; rcases c with c | c
            · exact (b c).elim
            · exact (a c.1).elim
variable [DecidableEq O]
theorem out_iff {r : O} {k : Unit → L E S β} {K : S → Prop} (h : ∀ s, K s ↔ Gives (k ()) s y) :
    OutAt W r s K ↔ Gives ((withS fun s => match (W.ref r s).obj with | none => return () | some o => do step (W.putList o ((W.list o s).filter fun x => x ≠ r)); step fun s => W.putRef r { W.ref r s with obj := none } s) >>= k) s y := by
  unfold OutAt; refine wb ?_
  cases (W.ref r s).obj with
  | none => exact (opt_none rfl).trans (pb (h s))
  | some o => refine (opt_some rfl).trans (bb (sb (Iff.trans ?_ step_iff.symm))); refine eq_iff' ?_; exact h _
theorem outh_iff {r : O} {k : Option O → L E S β} {K : S → Prop} (h : ∀ s, K s ↔ Gives (k none) s y) : OutAt W r s K ↔ Gives (clearHeld_ W r false >>= k) s y := by
  unfold clearHeld_; refine bb (out_iff fun s => ?_); rw [ite_eq_right (by decide)]; exact pb (h s)
theorem take_iff {r : O} {k : Option O → L E S β} {K : Option O → S → Prop} (h : ∀ c s, K c s ↔ Gives (k c) s y) : TakeAt W r s K ↔ Gives (clearHeld_ W r true >>= k) s y := by
  unfold TakeAt clearHeld_; refine bb (out_iff fun s => ?_); rw [ite_eq_left rfl]; exact wb (bb (sb (pb (h _ _))))
theorem clear_iff {r : O} {k : Unit → L E S β} {K : S → Prop} (h : ∀ s, K s ↔ Gives (k ()) s y) : ClearAt W r s K ↔ Gives (clear_ W r >>= k) s y := by
  unfold ClearAt clear_; refine bb (take_iff fun c s => ?_)
  cases c with
  | none => exact (opt_none rfl).trans (pb (h s))
  | some c => exact (opt_some rfl).trans (sb (h _))
theorem create_iff (W : World O E S) (t : Ty) (o : O) (cb : Option O) (s : S) (y : Res E S O) : CreateAt W t o cb s y ↔ Gives (create_ W t o cb) s y := by
  unfold CreateAt create_; refine w1 ?_
  cases sup : W.supports o s with
  | false => rw [ite_eq_left rfl]; exact (⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, nofun⟩⟩ : _ ↔ _).trans gives_fail
  | true =>
    rw [ite_eq_right (by decide)]; dsimp only
    generalize hc : (if cb = some W.none then none else cb) = cb'
    have un : ∀ c, (cb = some W.none → c = none) → (cb ≠ some W.none → c = cb) → c = cb' := fun c a b => by
      rw [← hc]; by_cases e : cb = some W.none
      · rw [ite_eq_left e, a e]
      · rw [ite_eq_right e, b e]
    refine Iff.trans (b := (∀ r, Again W (W.list o s) t cb' s r → y = (.ok r, s)) ∧ ((∀ r, ¬Again W (W.list o s) t cb' s r) → ∀ r s1 l, W.newRef t ⟨some o, cb', -1⟩ s = (r, s1) → Put W r (W.list o s1) s1 l → y = (.ok r, W.putList o l s1)))
      ⟨fun g => g.2 rfl cb' (fun e => by rw [← hc, ite_eq_left e]) (fun e => by rw [← hc, ite_eq_right e]), fun g => ⟨nofun, fun _ c a b => by rw [un c a b]; exact g⟩⟩ ?_
    have al : (∀ r s1 l, W.newRef t ⟨some o, cb', -1⟩ s = (r, s1) → Put W r (W.list o s1) s1 l → y = (.ok r, W.putList o l s1)) ↔ Gives (allocIn W t o cb') s y := by
      unfold allocIn alloc_ init_; refine mb (sb (Iff.trans ?_ gives_pure))
      exact ⟨fun g => g _ _ _ rfl ((put_ok ..).2 rfl), fun g r s1 l e p => by rw [(put_ok ..).1 p]; have e1 := congrArg Prod.fst e; have e2 := congrArg Prod.snd e; dsimp only at e1 e2; subst e1 e2; exact g⟩
    by_cases ty : t = .ref ∨ t = .proxy ∨ t = .callable
    · rw [ite_eq_left ty]
      cases ru : reuse_ W (W.list o s) t cb' s with
      | some r =>
        have a := (reuse_ok ..).1 ru
        refine Iff.trans ⟨fun g => g.1 r a, fun e => ⟨fun r' a' => ?_, fun n => (n r a).elim⟩⟩ gives_pure
        have := (reuse_ok ..).2 a'; rw [ru] at this; cases this; exact e
      | none =>
        have n : ∀ r, ¬Again W (W.list o s) t cb' s r := fun r a => by have := (reuse_ok ..).2 a; rw [ru] at this; cases this
        exact Iff.trans ⟨fun g => g.2 n, fun g => ⟨fun r a => (n r a).elim, fun _ => g⟩⟩ al
    · rw [ite_eq_right ty]
      have n : ∀ r, ¬Again W (W.list o s) t cb' s r := fun r ⟨_, _, a⟩ => by
        rcases a with a | a
        · exact ty (.inl a.1)
        · exact ty (.inr a.1)
      exact Iff.trans ⟨fun g => g.2 n, fun g => ⟨fun r a => (n r a).elim, fun _ => g⟩⟩ al
omit [DecidableEq O] in
theorem parse_iff {name : String} {a : List O} {k : O × Option O → L E S β} {K : O → Option O → Prop} (h : ∀ o c, K o c ↔ Gives (k (o, c)) s y) : ParseAt name a s y K ↔ Gives (parse_ name a >>= k) s y := by
  unfold ParseAt parse_
  match a with
  | [] => exact Iff.trans ⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, nofun, nofun, nofun⟩⟩ fail_bind
  | [o] => exact Iff.trans ⟨fun g => g.2.1 o rfl, fun g => ⟨nofun, fun _ e => by cases e; exact g, nofun, fun l => absurd l (by simp)⟩⟩ (pb (h o none))
  | [o, c] => exact Iff.trans ⟨fun g => g.2.2.1 o c rfl, fun g => ⟨nofun, nofun, fun _ _ e => by cases e; exact g, fun l => absurd l (by simp)⟩⟩ (pb (h o (some c)))
  | a :: b :: c :: l => exact Iff.trans ⟨fun g => g.2.2.2 (by simp), fun g => ⟨nofun, nofun, nofun, fun _ => g⟩⟩ fail_bind
theorem not_basic {o : O} {r l} (e : W.list o s = r :: l) (b : ¬isBasic_ W r s = true) : ∀ r l, W.list o s = r :: l → ¬(BRef W r s ∨ BProxy W r s) := fun r' l' e' c => by rw [e] at e'; cases e'; exact b (basic_iff.2 c)
theorem all_iff {o : O} {y : Res E S Unit} : AllAt W o s y ↔ Gives (clearAll_ W o) s y := by
  unfold AllAt clearAll_; refine loop_iff fun _ s x => w1 ?_
  unfold AllTurn; cases W.list o s with
  | nil => exact Iff.trans ⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, nofun⟩⟩ gives_pure
  | cons r l =>
    refine Iff.trans ⟨fun g => g.2 r l rfl, fun g => ⟨nofun, fun _ _ e => by cases e; exact g⟩⟩ ?_
    unfold clearRef_; exact bb (outh_iff fun s => pb gives_pure)
theorem basic_loop {o : O} {y : Res E S Unit} : Runs (BasicTurn W o) () s y ↔ Gives (clearBasics W o) s y := by
  unfold clearBasics; refine loop_iff fun _ s x => ?_
  unfold BasicTurn; dsimp only
  have nx : ∀ s, (((∀ r l, W.list o s = r :: l → ¬(BRef W r s ∨ BProxy W r s)) → x = (.ok (.inr ()), s)) ∧ ∀ r l, W.list o s = r :: l → BRef W r s ∨ BProxy W r s → x = (.ok (.inl ()), s)) ↔
      Gives (withS fun s => match W.list o s with | [] => return .inr () | r :: _ => if isBasic_ W r s = true then return .inl () else return .inr () : L E S (Unit ⊕ Unit)) s x := fun s => by
    refine w1 ?_
    cases e : W.list o s with
    | nil => exact Iff.trans ⟨fun g => g.1 nofun, fun g => ⟨fun _ => g, nofun⟩⟩ gives_pure
    | cons r l =>
      dsimp only; by_cases b : isBasic_ W r s = true
      · rw [ite_eq_left b]; exact Iff.trans ⟨fun g => g.2 r l rfl (basic_iff.1 b), fun g => ⟨fun n => (n r l rfl (basic_iff.1 b)).elim, fun _ _ _ _ => g⟩⟩ gives_pure
      · rw [ite_eq_right b]; exact Iff.trans ⟨fun g => g.1 (e ▸ not_basic e b), fun g => ⟨fun _ => g, fun _ _ z c => ((e ▸ not_basic e b) _ _ z c).elim⟩⟩ gives_pure
  refine wb ?_
  cases e : W.list o s with
  | nil => exact Iff.trans ⟨fun g => g.1 nofun, fun g => ⟨fun _ => g, nofun⟩⟩ (pb (e ▸ nx s))
  | cons r l =>
    dsimp only; by_cases b : isBasic_ W r s = true
    · rw [ite_eq_left b]
      exact Iff.trans ⟨fun g => g.2 r l rfl (basic_iff.1 b), fun g => ⟨fun n => (n r l rfl (basic_iff.1 b)).elim, fun _ _ z _ => by cases z; exact g⟩⟩ (bb (take_iff fun c s => pb (nx s)))
    · rw [ite_eq_right b]
      exact Iff.trans ⟨fun g => g.1 (e ▸ not_basic e b), fun g => ⟨fun _ => g, fun _ _ z c => ((e ▸ not_basic e b) _ _ z c).elim⟩⟩ (pb (e ▸ nx s))
theorem collect_loop {o : O} {y : Res E S (List (O × Option O))} : Runs (CollectTurn W o) [] s y ↔ Gives (collect W o) s y := by
  unfold collect; refine loop_iff fun items s x => ?_
  unfold CollectTurn; dsimp only
  have nx : ∀ (items : List (O × Option O)) (cb : Option O) (s : S), Opt cb ((W.list o s = [] → x = (.ok (.inr items), s)) ∧ (W.list o s ≠ [] → x = (.ok (.inl items), s)))
      (fun c => (W.list o s = [] → x = (.ok (.inr items), W.drop c s)) ∧ (W.list o s ≠ [] → x = (.ok (.inl items), W.drop c s))) ↔
      Gives (withS fun s => do
        (match cb with | none => return () | some c => step (W.drop c) : L E S Unit)
        if decide (W.list o s = []) = true then return .inr items else return .inl items : L E S (List (O × Option O) ⊕ List (O × Option O))) s x := fun items cb s => by
    refine w1 ?_
    have fin : ∀ s', ((W.list o s = [] → x = (.ok (.inr items), s')) ∧ (W.list o s ≠ [] → x = (.ok (.inl items), s'))) ↔
        Gives (if decide (W.list o s = []) = true then return .inr items else return .inl items : L E S (List (O × Option O) ⊕ List (O × Option O))) s' x := fun s' => by
      by_cases e : W.list o s = []
      · rw [ite_eq_left (decide_eq_true e)]; exact Iff.trans ⟨fun g => g.1 e, fun g => ⟨fun _ => g, fun n => (n e).elim⟩⟩ gives_pure
      · rw [ite_eq_right (by simpa using e)]; exact Iff.trans ⟨fun g => g.2 e, fun g => ⟨fun n => (e n).elim, fun _ => g⟩⟩ gives_pure
    cases cb with
    | none => exact (opt_none rfl).trans (pb (fin s))
    | some c => exact (opt_some rfl).trans (sb (fin _))
  refine wb ?_
  cases e : W.list o s with
  | nil =>
    refine Iff.trans ⟨fun g => ?_, fun g => ⟨fun _ => ?_, nofun⟩⟩ (pb (nx items none s))
    · exact ⟨fun _ => ⟨fun _ => g.1 rfl, fun n => (n e).elim⟩, nofun⟩
    · exact (g.1 rfl).1 e
  | cons r l =>
    refine Iff.trans ⟨fun g => g.2 r l rfl, fun g => ⟨nofun, fun _ _ e => by cases e; exact g⟩⟩ (bb (take_iff fun c s => wb ?_))
    rw [ite_bind]; cases z : W.zero r s with
    | false => rw [ite_eq_left rfl]; exact Iff.trans ⟨fun g => ⟨fun _ => g.1 rfl, nofun⟩, fun g => ⟨fun _ => g.1 rfl, nofun⟩⟩ (pb (nx _ none s))
    | true => rw [ite_eq_right (by decide)]; exact Iff.trans ⟨fun g => g.2 rfl, fun g => ⟨nofun, fun _ => g⟩⟩ (pb (nx _ c s))
omit [DecidableEq O] in
theorem call_iff {r cb : O} {k : Unit → L E S β} {K : S → Prop} (h : ∀ s, K s ↔ Gives (k ()) s y) : CallAt W r cb s K ↔ Gives (callback_ W r cb >>= k) s y :=
  bb (try_iff (fun _ _ => sb (h _)) fun _ _ => sb (h _))
omit [DecidableEq O] in
theorem calls_iff {k : Unit → L E S β} {K : S → Prop} (h : ∀ s, K s ↔ Gives (k ()) s y) : ∀ (l : List (O × Option O)) (s : S), CallsAt W l s K ↔ Gives (callAll W l >>= k) s y
  | [], s => pb (h s)
  | (r, none) :: l, s => (opt_none rfl).trans (calls_iff h l s)
  | (r, some cb) :: l, s => (opt_some rfl).trans (bb (call_iff fun s => calls_iff h l s))
theorem clear_all_iff (W : World O E S) (o : Option O) (s : S) (y : Res E S Unit) : ((∀ q, o = some q → W.supports q s = false ∨ W.zero q s = false) → y = (.error (.new "SystemError" s!"{W.file}:{1044}: bad argument to internal function"), s)) ∧
    (∀ q, o = some q → W.supports q s = true → W.zero q s = true → (W.list q s = [] → y = (.ok (), s)) ∧ (W.list q s ≠ [] → Behind (Runs (BasicTurn W q) () s) y fun _ s =>
      ∀ n, (W.supports q s = true → n = (W.list q s).length) → (W.supports q s = false → n = 0) → (n = 0 → y = (.ok (), s)) ∧ (n ≠ 0 → ∀ exc s1, W.takeExc s = (exc, s1) → Try (W.newTuple (n * 2) s1)
        (fun e s => Behind (AllAt W q s) y fun _ s => y = (.ok (), W.putExc exc (W.unraisable e "Exception ignored while clearing object weakrefs" none s)))
        fun _ s => Behind (Runs (CollectTurn W q) [] s) y fun items s => CallsAt W items s fun s => y = (.ok (), W.putExc exc (giveBack W (items.flatMap fun p => p.1 :: p.2.toList).reverse s))))) ↔ Gives (clearWeakRefs_ W o) s y := by
  unfold clearWeakRefs_ badCall
  cases o with
  | none => exact Iff.trans ⟨fun g => g.1 nofun, fun g => ⟨fun _ => g, nofun⟩⟩ gives_fail
  | some q =>
    refine w1 ?_
    by_cases b : W.supports q s = false ∨ W.zero q s = false
    · rw [ite_eq_left b]
      refine Iff.trans ⟨fun g => g.1 fun _ e => by cases e; exact b, fun g => ⟨fun _ => g, fun _ e c d => ?_⟩⟩ gives_fail
      cases e; rw [c, d] at b; rcases b with b | b <;> cases b
    · rw [ite_eq_right b]
      have b1 : W.supports q s = true := by cases h : W.supports q s; exact (b (.inl h)).elim; rfl
      have b2 : W.zero q s = true := by cases h : W.zero q s; exact (b (.inr h)).elim; rfl
      refine Iff.trans ⟨fun g => g.2 q rfl b1 b2, fun g => ⟨fun n => (b (n q rfl)).elim, fun _ e _ _ => by cases e; exact g⟩⟩ ?_
      by_cases e : W.list q s = []
      · rw [ite_eq_left e]; exact Iff.trans ⟨fun g => g.1 e, fun g => ⟨fun _ => g, fun n => (n e).elim⟩⟩ gives_pure
      · rw [ite_eq_right e]; refine Iff.trans ⟨fun g => g.2 e, fun g => ⟨fun n => (e n).elim, fun _ => g⟩⟩ ?_
        refine behind_iff (fun _ => basic_loop) fun _ s => ?_
        unfold count_; refine wb ?_; rw [ite_bind]
        have rest : ∀ n, ((n = 0 → y = (.ok (), s)) ∧ (n ≠ 0 → ∀ exc s1, W.takeExc s = (exc, s1) → Try (W.newTuple (n * 2) s1)
            (fun e s => Behind (AllAt W q s) y fun _ s => y = (.ok (), W.putExc exc (W.unraisable e "Exception ignored while clearing object weakrefs" none s)))
            fun _ s => Behind (Runs (CollectTurn W q) [] s) y fun items s => CallsAt W items s fun s => y = (.ok (), W.putExc exc (giveBack W (items.flatMap fun p => p.1 :: p.2.toList).reverse s)))) ↔
            Gives (if n = 0 then return () else do
              let exc ← make W.takeExc
              match ← try_ (W.newTuple (n * 2)) with
              | .error e => do
                clearAll_ W q
                step (W.unraisable e "Exception ignored while clearing object weakrefs" none)
                step (W.putExc exc)
              | .ok _ => do
                let items ← collect W q
                callAll W items
                step (dropItems W items)
                step (W.putExc exc) : L E S Unit) s y := fun n => by
          refine if_iff gives_pure (mb ((pair_iff ?_)))
          refine try_iff (fun e s => ?_) fun _ s => ?_
          · exact behind_iff (fun _ => all_iff) fun _ s => sb s1
          · refine behind_iff (fun _ => collect_loop) fun items s => calls_iff (fun s => sb (Iff.trans ?_ s1)) items s
            unfold dropItems; rw [back_eq]
        cases su : W.supports q s with
        | false => rw [ite_eq_left rfl]; exact Iff.trans ⟨fun g => g 0 nofun fun _ => rfl, fun g n _ z => by rw [z rfl]; exact g⟩ (pb (rest 0))
        | true => rw [ite_eq_right (by decide)]; exact Iff.trans ⟨fun g => g _ (fun _ => rfl) nofun, fun g n z _ => by rw [z rfl]; exact g⟩ (pb (rest _))
end
section
variable {O E S : Type} (W : World O E S)
theorem hash_iff (r : O) (s : S) (y : Res E S Int) : HashAt W r s y ↔ Gives (hash_ W r) s y := by
  unfold HashAt hash_; refine w1 ?_
  by_cases h : (W.ref r s).hash = -1
  · rw [ite_eq_right (fun n => n h)]
    refine Iff.trans ⟨fun g => (g.2 h).symm, fun g => ⟨fun n => (n h).elim, fun _ => g.symm⟩⟩ (live_iff.trans ?_)
    cases getRef W r s with
    | none => exact (opt_none rfl).trans gives_fail
    | some o => exact (opt_some rfl).trans (try_iff (fun _ _ => sb (sb gives_throw)) fun _ _ => sb (sb gives_pure))
  · rw [ite_eq_left h]; exact Iff.trans ⟨fun g => g.1 h, fun g => ⟨fun _ => g, fun n => (h n).elim⟩⟩ gives_pure
theorem dead0_iff (r : O) (s : S) (y : Res E S Bool) : ((∀ o, Leads W r o s → y = (.ok false, s)) ∧ (Dead W r s → y = (.ok true, s))) ↔ Gives (isDead0_ W r) s y := by
  refine live_iff.trans ?_
  unfold isDead0_ getRef; refine w1 ?_
  cases (W.ref r s).obj with
  | none => exact (opt_none rfl).trans gives_pure
  | some o =>
    dsimp only; cases W.zero o s with
    | true => rw [ite_eq_left rfl]; exact (opt_none rfl).trans gives_pure
    | false => rw [ite_eq_right (by decide)]; exact (opt_some rfl).trans gives_pure
/-- A check of the kind of an object that comes before the rest -/
theorem kind_iff {b : Bool} {A B : Prop} {β : Type} {p q : L E S β} {s : S} {y : Res E S β} (h1 : A ↔ Gives p s y) (h2 : B ↔ Gives q s y) : ((b = false → A) ∧ (b = true → B)) ↔ Gives (if b = false then p else q) s y := by
  cases b
  · rw [ite_eq_left rfl]; exact Iff.trans ⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, nofun⟩⟩ h1
  · rw [ite_eq_right (by decide)]; exact Iff.trans ⟨fun g => g.2 rfl, fun g => ⟨nofun, fun _ => g⟩⟩ h2
end

theorem law : Law fns where
  count W o s y := by
    refine Iff.trans and_comm (Iff.trans ?_ (w1 Iff.rfl)); exact kind_iff gives_pure gives_pure
  init _ _ := ⟨rfl, rfl, rfl⟩
  clearHeld W r s y := ⟨(take_iff (k := pure) fun _ _ => gives_pure).trans bind_last, (outh_iff (k := pure) fun _ => gives_pure).trans bind_last⟩
  clear W r s y := (clear_iff (k := pure) fun _ => gives_pure).trans bind_last
  clearRef W r s y := outh_iff fun _ => gives_pure
  dealloc W r s y := clear_iff fun _ => s1
  gcClear W r s y := (clear_iff (k := pure) fun _ => gives_pure).trans bind_last
  vectorcall W r a k s y := by
    show _ ↔ Gives (vectorcall_ W r a k) s y
    unfold vectorcall_
    cases k with
    | cons p k => rw [ite_eq_left (by simp)]; exact Iff.trans ⟨fun g => g.1 nofun, fun g => ⟨fun _ => g, nofun, nofun⟩⟩ gives_fail
    | nil =>
      rw [ite_eq_right (by simp)]
      cases a with
      | cons p a => rw [ite_eq_left (by simp)]; exact Iff.trans ⟨fun g => g.2.1 rfl nofun, fun g => ⟨fun n => (n rfl).elim, fun _ _ => g, nofun⟩⟩ gives_fail
      | nil =>
        rw [ite_eq_right (by simp)]
        refine Iff.trans ⟨fun g => g.2.2 rfl rfl, fun g => ⟨fun n => (n rfl).elim, fun _ n => (n rfl).elim, fun _ _ => g⟩⟩ (live_iff.trans (w1 ?_))
        cases getRef W r s with
        | none => exact (opt_none rfl).trans gives_pure
        | some o => exact (opt_some rfl).trans gives_pure
  hashHeld := hash_iff
  hash := hash_iff
  repr W r s y := by
    show _ ↔ Gives (repr_ W r) s y
    unfold repr_; refine Iff.trans and_comm (live_iff.trans (w1 ?_))
    cases getRef W r s with
    | none => exact (opt_none rfl).trans gives_pure
    | some o =>
      refine (opt_some rfl).trans (try_iff (fun _ _ => sb gives_throw) fun n s => ?_)
      cases n with
      | none => exact (opt_none rfl).trans (w1 (sb gives_pure))
      | some n =>
        refine (opt_some rfl).trans (w1 (sb (sb (Iff.trans ?_ gives_pure))))
        cases W.isStr n s with
        | true => rw [ite_eq_right (by decide)]; exact ⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, nofun⟩⟩
        | false => rw [ite_eq_left rfl]; exact ⟨fun g => g.2 rfl, fun g => ⟨nofun, fun _ => g⟩⟩
  compare W v w c s y := by
    show _ ↔ Gives (compare_ W v w c) s y
    unfold compare_; refine w1 ?_
    by_cases h : (c = .eq ∨ c = .ne) ∧ W.isWr v s = true ∧ W.isWr w s = true
    · rw [ite_eq_right (by obtain ⟨a, b, d⟩ := h; rw [b, d]; rcases a with rfl | rfl <;> simp)]
      refine Iff.trans ⟨fun g => g.2 h, fun g => ⟨fun n => (n h).elim, fun _ => g⟩⟩ ?_
      have dead : ∀ s1, (Dead W v s ∨ Dead W w s) → ((∀ a b, Leads W v a s → Leads W w b s → EndsWith W (W.compare a b c s) [a, b] y) ∧
          (Dead W v s ∨ Dead W w s → ∀ s1, (∀ a, Leads W v a s → s1 = W.drop a s) → (∀ b, Leads W w b s → s1 = W.drop b s) → (Dead W v s → Dead W w s → s1 = s) → (c = .eq → y = (.ok (W.ofBool (decide (v = w))), s1)) ∧ (c = .ne → y = (.ok (W.ofBool (!decide (v = w))), s1)))) →
          (∀ a, Leads W v a s → s1 = W.drop a s) → (∀ b, Leads W w b s → s1 = W.drop b s) → (Dead W v s → Dead W w s → s1 = s) → y = (.ok (W.ofBool (if c = .ne then !decide (v = w) else decide (v = w))), s1) := fun s1 d g a b e => by
        obtain ⟨p, q⟩ := g.2 d s1 a b e
        rcases h.1 with rfl | rfl
        · exact p rfl
        · exact q rfl
      have fin : ∀ s2, y = (.ok (W.ofBool (if c = .ne then !decide (v = w) else decide (v = w))), s2) → (c = .eq → y = (.ok (W.ofBool (decide (v = w))), s2)) ∧ (c = .ne → y = (.ok (W.ofBool (!decide (v = w))), s2)) := fun s2 e =>
        ⟨fun z => by subst z; exact e, fun z => by subst z; exact e⟩
      cases ha : getRef W v s with
      | none =>
        have da := get_none.1 ha
        cases hb : getRef W w s with
        | none =>
          have db := get_none.1 hb
          refine Iff.trans ⟨fun g => dead s (.inl da) g (fun a l => (da a l).elim) (fun a l => (db a l).elim) fun _ _ => rfl, fun e => ⟨fun a _ l => (da a l).elim, fun _ s2 _ _ z => by rw [z da db]; exact fin s e⟩⟩ (sb gives_pure)
        | some b =>
          have lb := get_some.1 hb
          have u : ∀ x, Leads W w x s → x = b := fun x l => by have := get_some.2 l; rw [hb] at this; cases this; rfl
          refine Iff.trans ⟨fun g => dead (W.drop b s) (.inl da) g (fun a l => (da a l).elim) (fun x l => by rw [u x l]) fun _ n => (n b lb).elim, fun e => ⟨fun a _ l => (da a l).elim, fun _ s2 _ z _ => by rw [z b lb]; exact fin _ e⟩⟩ (sb gives_pure)
      | some a =>
        have la := get_some.1 ha
        have u : ∀ x, Leads W v x s → x = a := fun x l => by have := get_some.2 l; rw [ha] at this; cases this; rfl
        cases hb : getRef W w s with
        | none =>
          have db := get_none.1 hb
          refine Iff.trans ⟨fun g => dead (W.drop a s) (.inr db) g (fun x l => by rw [u x l]) (fun x l => (db x l).elim) fun n _ => (n a la).elim, fun e => ⟨fun _ x _ l => (db x l).elim, fun _ s2 z _ _ => by rw [z a la]; exact fin _ e⟩⟩ (sb gives_pure)
        | some b =>
          have lb := get_some.1 hb
          have u' : ∀ x, Leads W w x s → x = b := fun x l => by have := get_some.2 l; rw [hb] at this; cases this; rfl
          exact Iff.trans ⟨fun g => g.1 a b la lb, fun e => ⟨fun x x' l l' => by rw [u x l, u' x' l']; exact e, fun d => by rcases d with d | d; exact (d a la).elim; exact (d b lb).elim⟩⟩ drop_iff
    · have n : (c ≠ .eq ∧ c ≠ .ne) ∨ W.isWr v s = false ∨ W.isWr w s = false := by
        by_cases c1 : c = .eq ∨ c = .ne
        · cases h1 : W.isWr v s
          · exact .inr (.inl rfl)
          · cases h2 : W.isWr w s
            · exact .inr (.inr rfl)
            · exact (h ⟨c1, h1, h2⟩).elim
        · exact .inl ⟨fun e => c1 (.inl e), fun e => c1 (.inr e)⟩
      rw [ite_eq_left n]; exact Iff.trans ⟨fun g => g.1 h, fun g => ⟨fun _ => g, fun z => (h z).elim⟩⟩ gives_pure
  basics := basics_ok
  insertAfter := after_ok
  insertHead _ _ := rfl
  reuse := reuse_ok
  isBasicRef _ _ _ := bref_iff
  isBasicProxy _ _ _ := bproxy_iff
  isBasic _ _ _ := basic_iff
  insert := put_ok
  alloc _ _ _ _ _ _ := (mb (k := pure) gives_pure).trans bind_last
  create := create_iff
  parse name a s y := (parse_iff (k := pure) fun _ _ => gives_pure).trans bind_last
  new W t a k s y := parse_iff fun o c => create_iff W t o c s y
  refInit W r a k s y := by
    show _ ↔ Gives (refInit_ W r a k) s y
    unfold refInit_
    cases k with
    | cons p k => rw [ite_eq_left (by simp)]; exact Iff.trans ⟨fun g => g.1 nofun, fun g => ⟨fun _ => g, nofun⟩⟩ gives_fail
    | nil => rw [ite_eq_right (by simp)]; exact Iff.trans ⟨fun g => g.2 rfl, fun g => ⟨fun n => (n rfl).elim, fun _ => g⟩⟩ (parse_iff fun _ _ => gives_pure)
  check o s y := by
    cases o with
    | none => exact (opt_none rfl).trans gives_fail
    | some o => exact (opt_some rfl).trans gives_pure
  unwrap W x s y := (unwrap_iff (k := pure) fun _ => gives_pure).trans bind_last
  unary p m _ _ _ W x s y := by
    have : p.2 = unName p.1 := by revert p; decide
    rw [this]; exact unwrap_iff fun _ => drop_iff
  binary p m _ _ _ W x v s y := by
    have : p.2 = binName p.1 := by revert p; decide
    rw [this]; exact unwrap_iff fun _ => next_iff fun _ => drop_iff
  ternary p m _ _ _ W x v w s y := by
    have : p.2 = terName p.1 := by revert p; decide
    rw [this]; refine unwrap_iff fun x => next_iff fun v => ?_
    cases w with
    | none => exact (opt_none rfl).trans drop_iff
    | some w => exact (opt_some rfl).trans (next_iff fun _ => drop_iff)
  method p m _ _ _ W x s y := by
    have : p.2 = metName p.1 := by revert p; decide
    rw [this]; exact unwrap_iff fun _ => drop_iff
  proxyRepr W x s y := by
    show _ ↔ Gives (proxyRepr_ W x) s y
    unfold proxyRepr_; refine live_iff.trans (w1 ?_)
    cases getRef W x s with
    | none => exact (opt_none rfl).trans gives_pure
    | some o => exact (opt_some rfl).trans (sb gives_pure)
  setattr _ _ _ _ _ _ := refers_iff fun _ => drop_iff
  proxyCompare _ _ _ _ _ _ := unwrap_iff fun _ => next_iff fun _ => drop_iff
  bool _ _ _ _ := refers_iff fun _ => drop_iff
  proxyDealloc W r s y := clear_iff fun _ => s1
  contains _ _ _ _ _ := refers_iff fun _ => drop_iff
  length _ _ _ _ := refers_iff fun _ => drop_iff
  setitem _ _ _ v _ _ := refers_iff fun _ => by
    cases v with
    | none => exact (opt_none rfl).trans drop_iff
    | some v => exact (opt_some rfl).trans drop_iff
  iter _ _ _ _ := refers_iff fun _ => drop_iff
  iternext W x s y := refers_iff fun o => and_comm.trans (w1 (kind_iff (sb gives_fail) drop_iff))
  newRef W o cb s y := create_iff W .ref o cb s y
  newProxy W o cb s y := by
    refine Iff.trans ?_ (w1 Iff.rfl)
    cases W.callable o s with
    | true => rw [ite_eq_left rfl]; exact Iff.trans ⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, nofun⟩⟩ (create_iff ..)
    | false => rw [ite_eq_right (by decide)]; exact Iff.trans ⟨fun g => g.2 rfl, fun g => ⟨nofun, fun _ => g⟩⟩ (create_iff ..)
  isDead W r s y := by
    cases r with
    | none => exact (opt_none rfl).trans gives_fail
    | some r => exact (opt_some rfl).trans (w1 (kind_iff gives_fail (dead0_iff W r s y)))
  getRef W r s y := by
    cases r with
    | none => exact (opt_none rfl).trans gives_fail
    | some r =>
      refine (opt_some rfl).trans (w1 (kind_iff gives_fail (live_iff.trans ?_)))
      cases getRef W r s with
      | none => exact (opt_none rfl).trans gives_pure
      | some o => exact (opt_some rfl).trans gives_pure
  getObject W r s y := by
    cases r with
    | none => exact Iff.trans ⟨fun g => g.1 nofun, fun g => ⟨fun _ => g, nofun⟩⟩ gives_fail
    | some r =>
      refine Iff.trans ⟨fun g => ⟨fun h => g.1 fun _ e => by cases e; exact h, fun h => g.2 r rfl h⟩, fun g => ⟨fun h => g.1 (h r rfl), fun _ e h => by cases e; exact g.2 h⟩⟩ (w1 (kind_iff gives_fail (live_iff.trans ?_)))
      cases getRef W r s with
      | none => exact (opt_none rfl).trans gives_pure
      | some o => exact (opt_some rfl).trans (sb gives_pure)
  callback W r cb s y := (call_iff (k := pure) fun _ => gives_pure).trans bind_last
  clearWeakRefs := clear_all_iff
  clearNoCallbacks W o s y := by
    refine Iff.trans ?_ (w1 Iff.rfl); exact bool_iff all_iff gives_pure
  clearStatic _ _ _ _ := all_iff
  clearAll _ _ _ _ := all_iff
  isDead0 := dead0_iff
end PyLean.CoreLibs.Wkr
