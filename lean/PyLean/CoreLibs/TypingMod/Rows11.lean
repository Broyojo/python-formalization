import PyLean.CoreLibs.TypingMod.Rows10

/-! What the registry names for Lib/typing.py, eleventh part: `_eval_type` and `evaluate_forward_ref`. -/

namespace PyLean.CoreLibs.TypingMod

open PyLean.CoreLibs.Cli (PStr cs)

abbrev Parent := Option (Option PStr × Option Nat)
/-- What is evaluated next: a str as a ForwardRef with the module, the owner and the flags of the reference `t`, where a given owner comes first; each other value itself. -/
def nextOb (E : Env) (t : Ob) (c : Ctx) (v : Ob) : R Ob := match t, v with
  | .fwd _ m o i k, .str _ => makeFwd E v { module := m, owner := c.owner <|> o, isArg := i, isCls := k } none
  | _, v => pure v
def nextCtx (t : Ob) (c : Ctx) : Ctx := match t with
  | .fwd a _ o _ _ => { c with fmt := some (c.fmt.getD 1), owner := c.owner <|> o, guard := a :: c.guard, prefer := false }
  | _ => c
def parentOf : Ob → Parent
  | .fwd _ m o _ _ => some (m, o)
  | _ => none
def InGuard (t : Ob) (c : Ctx) : Prop := ∃ a m o i k, t = .fwd a m o i k ∧ a ∈ c.guard

section
variable (E : Env) (O : Outer)
mutual
/-- `_eval_type(t, ...)` ends with this: a ForwardRef by `evaluate_forward_ref`, with the globals of its module where these are preferred; an alias or a union (`evParts`) is itself if its arguments are equal to their values, else a new one of the values; each other object is itself. A str among the arguments of an alias of a class is a ForwardRef with the module and the owner of `parent`. The arguments themselves are evaluated without a parent. -/
inductive EvT : Ob → Ctx → Parent → R Ob → Prop
  | fwd {a m o i k c p r} : EvF (.fwd a m o i k) { c with g := fwdGlob O c m } r → EvT (.fwd a m o i k) c p r
  | other {t c p} : isFwd t = false → evParts E t p = none → EvT t c p (.ok t)
  | text {t c p e own new} : isFwd t = false → evParts E t p = some (.error e, own, new) → EvT t c p (.error e)
  | bad {t c p l own new e} : isFwd t = false → evParts E t p = some (.ok l, own, new) → EvL l c (.error e) → EvT t c p (.error e)
  | same {t c p l own new s} : isFwd t = false → evParts E t p = some (.ok l, own, new) → EvL l c (.ok s) → oeqs s own = true → EvT t c p (.ok t)
  | new {t c p l own new s r} : isFwd t = false → evParts E t p = some (.ok l, own, new) → EvL l c (.ok s) → oeqs s own = false → r = new s → EvT t c p r
inductive EvL : List Ob → Ctx → R (List Ob) → Prop
  | nil {c} : EvL [] c (.ok [])
  | err {a l c e} : EvT a c none (.error e) → EvL (a :: l) c (.error e)
  | later {a l c x e} : EvT a c none (.ok x) → EvL l c (.error e) → EvL (a :: l) c (.error e)
  | ok {a l c x y} : EvT a c none (.ok x) → EvL l c (.ok y) → EvL (a :: l) c (.ok (x :: y))
/-- `evaluate_forward_ref(t, ...)` ends with this: the text for the format STRING; the reference itself if its text is guarded; the exception of `evaluate`; a value that is a ForwardRef for the format FORWARDREF; else what `_eval_type` gives for the value, with the text guarded, the owner of the reference if none is given, and the reference as the parent. -/
inductive EvF : Ob → Ctx → R Ob → Prop
  | str {t c} : c.fmt = some 4 → EvF t c ((O.resolved t).map .str)
  | guard {t c} : c.fmt ≠ some 4 → InGuard t c → EvF t c (.ok t)
  | raise {t c e} : c.fmt ≠ some 4 → ¬ InGuard t c → O.eval t c.g c.l c.tps (c.fmt.getD 1) c.owner = .error e → EvF t c (.error e)
  | keep {t c v} : c.fmt ≠ some 4 → ¬ InGuard t c → O.eval t c.g c.l c.tps (c.fmt.getD 1) c.owner = .ok v → isFwd v = true → c.fmt = some 3 → EvF t c (.ok v)
  | text {t c v e} : c.fmt ≠ some 4 → ¬ InGuard t c → O.eval t c.g c.l c.tps (c.fmt.getD 1) c.owner = .ok v → ¬ (isFwd v = true ∧ c.fmt = some 3) → nextOb E t c v = .error e → EvF t c (.error e)
  | go {t c v w r} : c.fmt ≠ some 4 → ¬ InGuard t c → O.eval t c.g c.l c.tps (c.fmt.getD 1) c.owner = .ok v → ¬ (isFwd v = true ∧ c.fmt = some 3) → nextOb E t c v = .ok w → EvT w (nextCtx t c) (parentOf t) r → EvF t c r
end
abbrev NF {α : Type} (r : R α) : Prop := r ≠ .error fuelE
theorem fmt3 (c : Ctx) : c.fmt.getD 1 = 3 ↔ c.fmt = some 3 := by cases c.fmt <;> simp
theorem evalType_fwd (n : Nat) (a : PStr) (m : Option PStr) (o : Option Nat) (i k : Bool) (c : Ctx) (p : Parent) : evalType E O (n + 1) (.fwd a m o i k) c p = evalFwd E O n (.fwd a m o i k) { c with g := fwdGlob O c m } := by rw [evalType]
theorem evalType_other (n : Nat) (t : Ob) (c : Ctx) (p : Parent) (h : isFwd t = false) : evalType E O (n + 1) t c p = (match evParts E t p with
    | none => pure t
    | some (args, own, new) => do
      let ev ← (← args).mapM fun a => evalType E O n a c none
      if oeqs ev own then pure t else new ev) := by
  cases t <;> first | (cases h; done) | (rw [evalType]; all_goals first | rfl | (intros; contradiction))
theorem evalFwd_eq (n : Nat) (t : Ob) (c : Ctx) (h : isFwd t = true) (h4 : c.fmt ≠ some 4) (hg : ¬ InGuard t c) : evalFwd E O (n + 1) t c = (do
    let v ← O.eval t c.g c.l c.tps (c.fmt.getD 1) c.owner
    if isFwd v ∧ c.fmt.getD 1 = 3 then pure v
    else do let w ← nextOb E t c v; evalType E O n w (nextCtx t c) (parentOf t)) := by
  cases t with
  | fwd a m o i k =>
    rw [evalFwd, if_neg h4, if_neg fun h => hg ⟨a, m, o, i, k, rfl, h⟩]
    dsimp only
    cases O.eval (.fwd a m o i k) c.g c.l c.tps (c.fmt.getD 1) c.owner with
    | error e => rfl
    | ok v => rw [okB, okB]; cases v <;> rfl
  | _ => cases h
theorem evalFwd_str (n : Nat) (t : Ob) (c : Ctx) (h : isFwd t = true) (h4 : c.fmt = some 4) : evalFwd E O (n + 1) t c = (O.resolved t).map .str := by
  cases t with
  | fwd => rw [evalFwd, if_pos h4]; cases O.resolved _ <;> rfl
  | _ => cases h
theorem evalFwd_guard (n : Nat) (t : Ob) (c : Ctx) (h4 : c.fmt ≠ some 4) (hg : InGuard t c) : evalFwd E O (n + 1) t c = .ok t := by
  obtain ⟨a, m, o, i, k, rfl, h⟩ := hg; rw [evalFwd, if_neg h4, if_pos h]; rfl
theorem evL_sound (n : Nat) (h : ∀ t c p r, evalType E O n t c p = r → NF r → EvT E O t c p r) (c : Ctx) : ∀ (l : List Ob) (r : R (List Ob)), l.mapM (fun a => evalType E O n a c none) = r → NF r → EvL E O l c r
  | [], r, h1, _ => by have : r = .ok [] := h1.symm; subst this; exact .nil
  | a :: l, r, h1, h2 => by
    rw [List.mapM_cons] at h1
    cases hx : evalType E O n a c none with
    | error e => rw [hx] at h1; have : r = .error e := h1.symm; subst this; exact .err (h _ _ _ _ hx fun k => h2 (by cases k; rfl))
    | ok x =>
      rw [hx, okB] at h1; have hx' := h _ _ _ _ hx (by simp)
      cases hy : l.mapM (fun a => evalType E O n a c none) with
      | error e => rw [hy] at h1; have : r = .error e := h1.symm; subst this; exact .later hx' (evL_sound n h c l _ hy fun k => h2 (by cases k; rfl))
      | ok y => rw [hy] at h1; have : r = .ok (x :: y) := h1.symm; subst this; exact .ok hx' (evL_sound n h c l _ hy (by simp))
/-- What the model gives is what the relation says, if the number was enough. -/
theorem ev_sound : ∀ n, (∀ t c p r, evalType E O n t c p = r → NF r → EvT E O t c p r) ∧ ∀ t c r, isFwd t = true → evalFwd E O n t c = r → NF r → EvF E O t c r
  | 0 => ⟨fun t c p r h h2 => absurd (by rw [← h, evalType]) h2, fun t c r _ h h2 => absurd (by rw [← h, evalFwd]) h2⟩
  | n + 1 => by
    obtain ⟨iT, iF⟩ := ev_sound n
    constructor
    · intro t c p r h h2
      by_cases hf : isFwd t = true
      · cases t with
        | fwd a m o i k => rw [evalType_fwd] at h; exact .fwd (iF _ _ _ rfl h h2)
        | _ => cases hf
      · have hf := eq_false_of_ne_true hf
        rw [evalType_other E O n t c p hf] at h
        rcases hp : evParts E t p with _ | ⟨args, own, new⟩
        · rw [hp] at h; have : r = .ok t := h.symm; subst this; exact .other hf hp
        · rw [hp] at h; dsimp only at h
          cases args with
          | error e => have : r = .error e := h.symm; subst this; exact .text hf hp
          | ok l =>
            rw [okB] at h
            cases hs : l.mapM (fun a => evalType E O n a c none) with
            | error e => rw [hs] at h; have : r = .error e := h.symm; subst this; exact .bad hf hp (evL_sound E O n iT c l _ hs fun k => h2 (by cases k; rfl))
            | ok s =>
              rw [hs, okB] at h; have hs' := evL_sound E O n iT c l _ hs (by simp)
              by_cases e : oeqs s own = true
              · rw [if_pos e] at h; have : r = .ok t := h.symm; subst this; exact .same hf hp hs' e
              · rw [if_neg e] at h; exact .new hf hp hs' (eq_false_of_ne_true e) h.symm
    · intro t c r hf h h2
      by_cases h4 : c.fmt = some 4
      · rw [evalFwd_str E O n t c hf h4] at h; subst h; exact .str h4
      by_cases hg : InGuard t c
      · rw [evalFwd_guard E O n t c h4 hg] at h; subst h; exact .guard h4 hg
      rw [evalFwd_eq E O n t c hf h4 hg] at h
      cases hv : O.eval t c.g c.l c.tps (c.fmt.getD 1) c.owner with
      | error e => rw [hv] at h; have : r = .error e := h.symm; subst this; exact .raise h4 hg hv
      | ok v =>
        rw [hv, okB] at h
        by_cases hk : isFwd v = true ∧ c.fmt = some 3
        · rw [if_pos ⟨hk.1, (fmt3 c).2 hk.2⟩] at h; have : r = .ok v := h.symm; subst this; exact .keep h4 hg hv hk.1 hk.2
        · rw [if_neg fun k => hk ⟨k.1, (fmt3 c).1 k.2⟩] at h
          cases hw : nextOb E t c v with
          | error e => rw [hw] at h; have : r = .error e := h.symm; subst this; exact .text h4 hg hv hk hw
          | ok w => rw [hw, okB] at h; exact .go h4 hg hv hk hw (iT _ _ _ _ h h2)
theorem mapM_mono {α β : Type} (f g : α → R β) (h : ∀ a, NF (f a) → g a = f a) : ∀ l : List α, NF (l.mapM f) → l.mapM g = l.mapM f
  | [], _ => rfl
  | a :: l, h1 => by
    rw [List.mapM_cons] at h1 ⊢; rw [List.mapM_cons]
    cases hx : f a with
    | error e => rw [h a (by rw [hx]; intro k; apply h1; rw [hx]; cases k; rfl), hx]; rfl
    | ok x =>
      rw [h a (by rw [hx]; simp), hx, okB, okB]; rw [hx, okB] at h1
      rw [mapM_mono f g h l fun k => h1 (by rw [k]; rfl)]
/-- A larger number changes nothing once it is enough. -/
theorem ev_mono : ∀ n, (∀ t c p, NF (evalType E O n t c p) → evalType E O (n + 1) t c p = evalType E O n t c p) ∧ ∀ t c, isFwd t = true → NF (evalFwd E O n t c) → evalFwd E O (n + 1) t c = evalFwd E O n t c
  | 0 => ⟨fun t c p h => absurd (by rw [evalType]) h, fun t c _ h => absurd (by rw [evalFwd]) h⟩
  | n + 1 => by
    obtain ⟨iT, iF⟩ := ev_mono n
    constructor
    · intro t c p h
      by_cases hf : isFwd t = true
      · cases t with
        | fwd a m o i k => rw [evalType_fwd] at h ⊢; rw [evalType_fwd]; exact iF _ _ rfl h
        | _ => cases hf
      · have hf := eq_false_of_ne_true hf
        rw [evalType_other E O n t c p hf] at h ⊢; rw [evalType_other E O (n + 1) t c p hf]
        generalize evParts E t p = q at h ⊢; rcases q with _ | ⟨args, own, new⟩
        · rfl
        · dsimp only at h ⊢
          cases args with
          | error e => rfl
          | ok l =>
            rw [okB] at h; rw [okB, okB, mapM_mono _ _ (fun a ha => iT a c none ha) l fun k => h (by rw [k]; rfl)]
    · intro t c hf h
      by_cases h4 : c.fmt = some 4
      · rw [evalFwd_str E O _ t c hf h4, evalFwd_str E O _ t c hf h4]
      by_cases hg : InGuard t c
      · rw [evalFwd_guard E O _ t c h4 hg, evalFwd_guard E O _ t c h4 hg]
      rw [evalFwd_eq E O n t c hf h4 hg] at h ⊢; rw [evalFwd_eq E O (n + 1) t c hf h4 hg]
      cases hv : O.eval t c.g c.l c.tps (c.fmt.getD 1) c.owner with
      | error e => rfl
      | ok v =>
        rw [hv, okB] at h; rw [okB, okB]
        by_cases hk : isFwd v = true ∧ c.fmt.getD 1 = 3
        · rw [if_pos hk, if_pos hk]
        · rw [if_neg hk] at h ⊢; rw [if_neg hk]
          cases hw : nextOb E t c v with
          | error e => rfl
          | ok w => rw [hw, okB] at h; exact iT _ _ _ h
theorem evT_le {n m : Nat} (h : n ≤ m) (t : Ob) (c : Ctx) (p : Parent) (hf : NF (evalType E O n t c p)) : evalType E O m t c p = evalType E O n t c p := by
  induction h with
  | refl => rfl
  | step _ ih => rw [(ev_mono E O _).1 t c p (by rw [ih]; exact hf), ih]
theorem evF_le {n m : Nat} (h : n ≤ m) (t : Ob) (c : Ctx) (ht : isFwd t = true) (hf : NF (evalFwd E O n t c)) : evalFwd E O m t c = evalFwd E O n t c := by
  induction h with
  | refl => rfl
  | step _ ih => rw [(ev_mono E O _).2 t c ht (by rw [ih]; exact hf), ih]
theorem evL_le {n m : Nat} (h : n ≤ m) (l : List Ob) (c : Ctx) (hf : NF (l.mapM fun a => evalType E O n a c none)) : (l.mapM fun a => evalType E O m a c none) = l.mapM fun a => evalType E O n a c none :=
  mapM_mono _ _ (fun a ha => evT_le E O h a c none ha) l hf
mutual
/-- What the relation says the model gives, for some number. -/
theorem evT_complete : ∀ {t c p r}, EvT E O t c p r → NF r → ∃ n, evalType E O n t c p = r
  | _, _, _, _, .fwd h, hr => by obtain ⟨n, h⟩ := evF_complete h rfl hr; exact ⟨n + 1, by rw [evalType_fwd]; exact h⟩
  | t, c, p, _, .other hf hp, _ => ⟨1, by rw [evalType_other E O 0 t c p hf, hp]; rfl⟩
  | t, c, p, _, .text hf hp, _ => ⟨1, by rw [evalType_other E O 0 t c p hf, hp]; rfl⟩
  | t, c, p, _, .bad hf hp h, hr => by obtain ⟨n, h⟩ := evL_complete h fun k => hr (by cases k; rfl); exact ⟨n + 1, by rw [evalType_other E O n t c p hf, hp]; dsimp only; rw [okB, h]; rfl⟩
  | t, c, p, _, .same hf hp h e, _ => by obtain ⟨n, h⟩ := evL_complete h (by simp); exact ⟨n + 1, by rw [evalType_other E O n t c p hf, hp]; dsimp only; rw [okB, h, okB, if_pos e]; rfl⟩
  | t, c, p, _, .new hf hp h e hr, _ => by obtain ⟨n, h⟩ := evL_complete h (by simp); exact ⟨n + 1, by rw [evalType_other E O n t c p hf, hp]; dsimp only; rw [okB, h, okB, if_neg (by rw [e]; decide), hr]⟩
theorem evL_complete : ∀ {l c r}, EvL E O l c r → NF r → ∃ n, (l.mapM fun a => evalType E O n a c none) = r
  | _, _, _, .nil, _ => ⟨0, rfl⟩
  | _, _, _, .err h, hr => by obtain ⟨n, h⟩ := evT_complete h fun k => hr (by cases k; rfl); exact ⟨n, by rw [List.mapM_cons, h]; rfl⟩
  | a :: l, c, _, .later h h', hr => by
    obtain ⟨n, h⟩ := evT_complete h (by simp); obtain ⟨m, h'⟩ := evL_complete h' fun k => hr (by cases k; rfl)
    refine ⟨max n m, ?_⟩
    rw [List.mapM_cons, evT_le E O (Nat.le_max_left n m) a c none (by rw [h]; simp), h, okB, evL_le E O (Nat.le_max_right n m) l c (by rw [h']; intro k; cases k; exact hr rfl), h']; rfl
  | a :: l, c, _, .ok h h', _ => by
    obtain ⟨n, h⟩ := evT_complete h (by simp); obtain ⟨m, h'⟩ := evL_complete h' (by simp)
    refine ⟨max n m, ?_⟩
    rw [List.mapM_cons, evT_le E O (Nat.le_max_left n m) a c none (by rw [h]; simp), h, okB, evL_le E O (Nat.le_max_right n m) l c (by rw [h']; simp), h']; rfl
theorem evF_complete : ∀ {t c r}, EvF E O t c r → isFwd t = true → NF r → ∃ n, evalFwd E O n t c = r
  | t, c, _, .str h4, hf, _ => ⟨1, evalFwd_str E O 0 t c hf h4⟩
  | t, c, _, .guard h4 hg, _, _ => ⟨1, evalFwd_guard E O 0 t c h4 hg⟩
  | t, c, _, .raise h4 hg hv, hf, _ => ⟨1, by rw [evalFwd_eq E O 0 t c hf h4 hg, hv]; rfl⟩
  | t, c, _, .keep h4 hg hv h1 h3, hf, _ => ⟨1, by rw [evalFwd_eq E O 0 t c hf h4 hg, hv, okB, if_pos ⟨h1, (fmt3 c).2 h3⟩]; rfl⟩
  | t, c, _, .text h4 hg hv hk hw, hf, _ => ⟨1, by rw [evalFwd_eq E O 0 t c hf h4 hg, hv, okB, if_neg (by rw [fmt3]; exact hk), hw]; rfl⟩
  | t, c, _, .go h4 hg hv hk hw h, hf, hr => by obtain ⟨n, h⟩ := evT_complete h hr; exact ⟨n + 1, by rw [evalFwd_eq E O n t c hf h4 hg, hv, okB, if_neg (by rw [fmt3]; exact hk), hw, okB]; exact h⟩
end
end

/-! ### The rows -/

abbrev EvIn := Ob × Ctx × Parent
/-- The number bounds the calls, and a call that does not end within it has `fuelE`. -/
def EvalIs (E : Env) (O : Outer) (f : Nat → EvIn → R Ob) : Prop := ∀ i r, NF r → (EvT E O i.1 i.2.1 i.2.2 r ↔ ∃ n, f n i = r)
def FwdEvalIs (E : Env) (O : Outer) (f : Nat → Ob × Ctx → R Ob) : Prop := ∀ i r, isFwd i.1 = true → NF r → (EvF E O i.1 i.2 r ↔ ∃ n, f n i = r)
theorem evalE (E : Env) (O : Outer) : EvalIs E O (fun n i => evalType E O n i.1 i.2.1 i.2.2) := fun _ _ hr => ⟨fun h => evT_complete E O h hr, fun ⟨n, h⟩ => (ev_sound E O n).1 _ _ _ _ h hr⟩
theorem fwdEvalE (E : Env) (O : Outer) : FwdEvalIs E O (fun n i => evalFwd E O n i.1 i.2) := fun _ _ hf hr => ⟨fun h => evF_complete E O h hf hr, fun ⟨n, h⟩ => (ev_sound E O n).2 _ _ _ hf h hr⟩
theorem ev_uniq (E : Env) (O : Outer) {n m : Nat} {t : Ob} {c : Ctx} {p : Parent} (h : NF (evalType E O n t c p)) (h' : NF (evalType E O m t c p)) : evalType E O n t c p = evalType E O m t c p :=
  (evT_le E O (Nat.le_max_left n m) t c p h).symm.trans (evT_le E O (Nat.le_max_right n m) t c p h')
theorem evF_uniq (E : Env) (O : Outer) {n m : Nat} {t : Ob} {c : Ctx} (ht : isFwd t = true) (h : NF (evalFwd E O n t c)) (h' : NF (evalFwd E O m t c)) : evalFwd E O n t c = evalFwd E O m t c :=
  (evF_le E O (Nat.le_max_left n m) t c ht h).symm.trans (evF_le E O (Nat.le_max_right n m) t c ht h')
theorem notEval {E : Env} {O : Outer} {g : Nat → EvIn → R Ob} (n : Nat) (i : EvIn) (h : NF (evalType E O n i.1 i.2.1 i.2.2) ∧ NF (g n i) ∧ g n i ≠ evalType E O n i.1 i.2.1 i.2.2) : ¬ EvalIs E O g := fun k => by
  obtain ⟨m, hm⟩ := evT_complete E O ((k i _ h.2.1).2 ⟨n, rfl⟩) h.2.1
  exact h.2.2 (hm.symm.trans (ev_uniq E O (by rw [hm]; exact h.2.1) h.1))
theorem notFwdEval {E : Env} {O : Outer} {g : Nat → Ob × Ctx → R Ob} (n : Nat) (i : Ob × Ctx) (h : isFwd i.1 = true ∧ NF (evalFwd E O n i.1 i.2) ∧ NF (g n i) ∧ g n i ≠ evalFwd E O n i.1 i.2) : ¬ FwdEvalIs E O g := fun k => by
  obtain ⟨m, hm⟩ := evF_complete E O ((k i _ h.1 h.2.2.1).2 ⟨n, rfl⟩) h.1 h.2.2.1
  exact h.2.2.2 (hm.symm.trans (evF_uniq E O h.1 (by rw [hm]; exact h.2.2.1) h.2.1))
/-- Names are looked up in the locals, the type parameters, the globals or, without these, the module `m`; `m` has X = int and L = list[list['X']]; the owner 1 has a type parameter P. -/
def O0 : Outer where
  eval t g l tps f o := match t with
    | .fwd a m _ _ _ => match (l.getD []).lookup a <|> (tps.bind fun l => l.head?.bind fun p => if a = cs "P" then some p else none) <|> (g.getD (if m = some (cs "m") then [(cs "X", intT), (cs "L", .ga listT [.ga listT [.str (cs "X")] false] false)] else [])).lookup a with
      | some v => .ok v
      | none => if o = some 9 then .ok .none else if f = 3 then .ok t else .error ("NameError", a)
    | _ => .error ("absent", [])
  resolved t := match t with | .fwd a .. => .ok a | _ => .error ("absent", [])
  modDict m := if m = cs "m" then some [(cs "X", intT)] else none
  ownTps o := if o = some 1 then [(cs "P", .tv 1)] else []
def c0 : Ctx := ⟨none, none, none, [], none, none, false⟩
def fX (a : String) (m : Option PStr) : Ob := .fwd (cs a) m none true false
def mm : Option PStr := some (cs "m")
def gX (v : Ob) : Ctx := { c0 with g := some [(cs "X", v)] }
/-- Wrong `_eval_type`: the guard is empty; the globals of the module are never preferred; without the type parameters of the owner for these; the parent is lost; a str in `list['X']` stays; the locals are the globals; the owner is lost; the values are not put into an alias. Wrong `evaluate_forward_ref`: STRING is as VALUE; the guard has no effect; a str is the value; the value for FORWARDREF is evaluated again; type_params are lost; the owner of the reference comes first. -/
theorem evalWrong : (let S := EvalIs E0 O0; let f := fun (n : Nat) (i : EvIn) => evalType E0 O0 n i.1 i.2.1 i.2.2;
      ¬ S (fun n i => f n (i.1, { i.2.1 with guard := [] }, i.2.2)) ∧ ¬ S (fun n i => f n (i.1, { i.2.1 with prefer := false }, i.2.2)) ∧ ¬ S (fun n i => evalType E0 { O0 with ownTps := fun _ => [] } n i.1 i.2.1 i.2.2) ∧ ¬ S (fun n i => f n (i.1, i.2.1, none)) ∧
      ¬ S (fun n i => match i.1 with | .ga _ _ _ => .ok i.1 | _ => f n i) ∧ ¬ S (fun n i => f n (i.1, { i.2.1 with l := i.2.1.g }, i.2.2)) ∧ ¬ S (fun n i => f n (i.1, { i.2.1 with owner := none }, i.2.2)) ∧ ¬ S (fun n i => match i.1 with | .gen .. => .ok i.1 | _ => f n i)) ∧
    (let S := FwdEvalIs E0 O0; let f := fun (n : Nat) (i : Ob × Ctx) => evalFwd E0 O0 n i.1 i.2;
      ¬ S (fun n i => f n (i.1, { i.2 with fmt := if i.2.fmt = some 4 then none else i.2.fmt })) ∧ ¬ S (fun n i => f n (i.1, { i.2 with guard := [] })) ∧ ¬ S (fun n i => match O0.eval i.1 i.2.g i.2.l i.2.tps 1 none with | .ok (.str s) => .ok (.str s) | _ => f n i) ∧
      ¬ S (fun n i => f n (i.1, { i.2 with fmt := none })) ∧ ¬ S (fun n i => f n (i.1, { i.2 with tps := none })) ∧ ¬ S (fun n i => f n (i.1, { i.2 with owner := match i.1 with | .fwd _ _ o _ _ => o <|> i.2.owner | _ => none }))) :=
  ⟨⟨notEval 9 (fX "X" none, { gX intT with guard := [cs "X"] }, none) (by decide +kernel), notEval 9 (fX "X" mm, { gX strT with prefer := true }, none) (by decide +kernel), notEval 9 (fX "P" mm, { c0 with prefer := true, owner := some 1 }, none) (by decide +kernel), notEval 9 (.ga listT [.str (cs "X")] false, c0, some (mm, none)) (by decide +kernel),
      notEval 9 (.ga listT [.str (cs "X")] false, gX intT, none) (by decide +kernel), notEval 9 (fX "X" none, { gX intT with l := some [(cs "X", strT)] }, none) (by decide +kernel), notEval 9 (fX "Q" none, { c0 with owner := some 9 }, none) (by decide +kernel), notEval 9 (.gen .plain listT [fX "X" none] none true, gX intT, none) (by decide +kernel)⟩,
    ⟨notFwdEval 9 (fX "X" none, { gX intT with fmt := some 4 }) (by decide +kernel), notFwdEval 9 (fX "X" none, { gX intT with guard := [cs "X"] }) (by decide +kernel), notFwdEval 9 (fX "X" none, { c0 with g := some [(cs "X", .str (cs "Y")), (cs "Y", intT)] }) (by decide +kernel),
      notFwdEval 9 (fX "X" none, { c0 with fmt := some 3 }) (by decide +kernel), notFwdEval 9 (fX "P" none, { c0 with tps := some [.tv 1] }) (by decide +kernel), notFwdEval 9 (.fwd (cs "Q") none (some 9) true false, { c0 with owner := some 2 }) (by decide +kernel)⟩⟩
def EvalRow : Prop := (∀ (E : Env) (O : Outer), EvalIs E O (fun n i => evalType E O n i.1 i.2.1 i.2.2) ∧ FwdEvalIs E O (fun n i => evalFwd E O n i.1 i.2)) ∧ (type_of% evalWrong)
theorem evalRow_proven : EvalRow := ⟨fun E O => ⟨evalE E O, fwdEvalE E O⟩, evalWrong⟩
/-- If `list['X']` as the value of a ForwardRef can be evaluated, then `list[list['X']]` can: the inner str has the module and the owner of the reference too. -/
def NestedText : Prop := ∀ (E : Env) (O : Outer) (c : Ctx) (p : Parent) (x : PStr), (∃ n v, evalType E O n (.ga listT [.str x] false) c p = .ok v) → ∃ n v, evalType E O n (.ga listT [.ga listT [.str x] false] false) c p = .ok v
/-- `ForwardRef("L", module="m")` for a module m with X and with L = list[list['X']]. -/
theorem nestedText_refuted : ¬ NestedText := fun h => by
  obtain ⟨n, v, h⟩ := h E0 O0 c0 (some (mm, none)) (cs "X") ⟨9, .ga listT [intT] false, by decide +kernel⟩
  have h1 : evalType E0 O0 9 (.ga listT [.ga listT [.str (cs "X")] false] false) c0 (some (mm, none)) = .error ("NameError", cs "X") := by decide +kernel
  have := ev_uniq E0 O0 (n := n) (m := 9) (by rw [h]; simp) (by rw [h1]; decide)
  rw [h, h1] at this; cases this
end PyLean.CoreLibs.TypingMod
