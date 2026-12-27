import PyLean.CoreLibs.AnnotLib.Rows6

/-! What the registry names for Lib/annotationlib.py, seventh part: `get_annotations` with its namespaces, and the wrong functions for the parts five to seven. -/

namespace PyLean.CoreLibs.AnnotLib

open PyLean.CoreLibs.Cli (PStr cs)
open PyLean.CoreLibs.InspectMod (OnlyP notOnlyP)
open PyLean.CoreLibs.TypingMod (iteE viaE)

variable {τ : Type} (W : World τ)

/-! ### The object whose globals are used -/

/-- From the object `u`, with the objects `seen`, the search ends with the outcome `r`. `u.__wrapped__` is asked first; if it is there it is read once more and is the next object; if not, and `u` is a functools.partial, `u.func` is the next one; or else `u` is the end. A next object that was seen is not taken, and `u` is the end. An exception passes. -/
inductive Unwraps : List V → V → St × τ → R V × (St × τ) → Prop
  | err {seen u s e s1} (h : W.getattr u (cs "__wrapped__") s = (.error e, s1)) : Unwraps seen u s (.error e, s1)
  | err2 {seen u s x s1 e s2} (h : W.getattr u (cs "__wrapped__") s = (.ok (some x), s1)) (h2 : W.getattr u (cs "__wrapped__") s1 = (.error e, s2)) : Unwraps seen u s (.error e, s2)
  | gone {seen u s x s1 s2} (h : W.getattr u (cs "__wrapped__") s = (.ok (some x), s1)) (h2 : W.getattr u (cs "__wrapped__") s1 = (.ok none, s2)) : Unwraps seen u s (.error (W.noAttr u (cs "__wrapped__")), s2)
  | cycle {seen u s x s1 c s2} (h : W.getattr u (cs "__wrapped__") s = (.ok (some x), s1)) (h2 : W.getattr u (cs "__wrapped__") s1 = (.ok (some c), s2)) (hc : c ∈ seen) : Unwraps seen u s (.ok u, s2)
  | step {seen u s x s1 c s2 r} (h : W.getattr u (cs "__wrapped__") s = (.ok (some x), s1)) (h2 : W.getattr u (cs "__wrapped__") s1 = (.ok (some c), s2)) (hc : c ∉ seen) (t : Unwraps (c :: seen) c s2 r) : Unwraps seen u s r
  | stop {seen u s s1} (h : W.getattr u (cs "__wrapped__") s = (.ok none, s1)) (hp : W.isPartial u s1 = false) : Unwraps seen u s (.ok u, s1)
  | perr {seen u s s1 e s2} (h : W.getattr u (cs "__wrapped__") s = (.ok none, s1)) (hp : W.isPartial u s1 = true) (h2 : W.getattr u (cs "func") s1 = (.error e, s2)) : Unwraps seen u s (.error e, s2)
  | pgone {seen u s s1 s2} (h : W.getattr u (cs "__wrapped__") s = (.ok none, s1)) (hp : W.isPartial u s1 = true) (h2 : W.getattr u (cs "func") s1 = (.ok none, s2)) : Unwraps seen u s (.error (W.noAttr u (cs "func")), s2)
  | pcycle {seen u s s1 c s2} (h : W.getattr u (cs "__wrapped__") s = (.ok none, s1)) (hp : W.isPartial u s1 = true) (h2 : W.getattr u (cs "func") s1 = (.ok (some c), s2)) (hc : c ∈ seen) : Unwraps seen u s (.ok u, s2)
  | pstep {seen u s s1 c s2 r} (h : W.getattr u (cs "__wrapped__") s = (.ok none, s1)) (hp : W.isPartial u s1 = true) (h2 : W.getattr u (cs "func") s1 = (.ok (some c), s2)) (hc : c ∉ seen) (t : Unwraps (c :: seen) c s2 r) : Unwraps seen u s r
theorem partC (n : Nat) (seen : List V) (u : V) (s s1 : St × τ) (h : W.getattr u (cs "__wrapped__") s = (.ok none, s1)) (hp : W.isPartial u s1 = true) : unwrapLoop W (n + 1) seen u s = match W.getattr u (cs "func") s1 with
    | (.error e, s) => (.error e, s) | (.ok none, s) => (.error (W.noAttr u (cs "func")), s) | (.ok (some c), s) => if c ∈ seen then (.ok u, s) else unwrapLoop W n (c :: seen) c s := by
  conv => lhs; unfold unwrapLoop
  rw [h]; dsimp only; rw [if_pos hp, bind_eq]; rcases W.getattr u (cs "func") s1 with ⟨_ | _ | c, s2⟩
  · rfl
  · rfl
  · exact iteApp (c ∈ seen) (pure u) (unwrapLoop W n (c :: seen) c) s2
/-- With enough steps the loop gives the outcome of the search, and what it gives, if it is not that the steps are used up, is the outcome of the search. A search without end, through new objects for ever, has no outcome. -/
def UnwrapLaw : Prop := (∀ seen u s r, Unwraps W seen u s r → ∃ n, ∀ m, n ≤ m → unwrapLoop W m seen u s = r) ∧ ∀ n seen u s r, unwrapLoop W n seen u s = r → r.1 ≠ .error fuelErr → Unwraps W seen u s r
theorem unwrapLaw : UnwrapLaw W := by
  constructor
  · intro seen u s r h
    have one : ∀ {seen u s r}, (∀ n, unwrapLoop W (n + 1) seen u s = r) → ∃ n, ∀ m, n ≤ m → unwrapLoop W m seen u s = r := fun h => ⟨1, fun m hm => by obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm; exact h k⟩
    have more : ∀ {seen u s r} (n : Nat), (∀ m, n ≤ m → unwrapLoop W (m + 1) seen u s = r) → ∃ n, ∀ m, n ≤ m → unwrapLoop W m seen u s = r := fun n h => ⟨n + 1, fun m hm => by obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm; exact h (k + n) (by omega)⟩
    induction h with
    | err h => exact one fun n => by unfold unwrapLoop; rw [h]
    | err2 h h2 => exact one fun n => by unfold unwrapLoop; rw [h]; dsimp only; rw [h2]
    | gone h h2 => exact one fun n => by unfold unwrapLoop; rw [h]; dsimp only; rw [h2]
    | cycle h h2 hc => exact one fun n => by unfold unwrapLoop; rw [h]; dsimp only; rw [h2]; dsimp only; rw [if_pos hc]
    | step h h2 hc _ ih => obtain ⟨n, ih⟩ := ih; exact more n fun m hm => by unfold unwrapLoop; rw [h]; dsimp only; rw [h2]; dsimp only; rw [if_neg hc]; exact ih m hm
    | stop h hp => exact one fun n => by unfold unwrapLoop; rw [h]; dsimp only; rw [hp]; rfl
    | perr h hp h2 => exact one fun n => by rw [partC W n _ _ _ _ h hp, h2]
    | pgone h hp h2 => exact one fun n => by rw [partC W n _ _ _ _ h hp, h2]
    | pcycle h hp h2 hc => exact one fun n => by rw [partC W n _ _ _ _ h hp, h2]; dsimp only; rw [if_pos hc]
    | pstep h hp h2 hc _ ih => obtain ⟨n, ih⟩ := ih; exact more n fun m hm => by rw [partC W m _ _ _ _ h hp, h2]; dsimp only; rw [if_neg hc]; exact ih m hm
  · intro n; induction n with
    | zero => intro seen u s r h hr; subst h; exact absurd rfl hr
    | succ n ih =>
      intro seen u s r h hr
      rcases h1 : W.getattr u (cs "__wrapped__") s with ⟨e | _ | x, s1⟩
      · unfold unwrapLoop at h; rw [h1] at h; subst h; exact .err h1
      · cases hp : W.isPartial u s1 with
        | false => unfold unwrapLoop at h; rw [h1] at h; dsimp only at h; rw [hp] at h; subst h; exact .stop h1 hp
        | true =>
          rw [partC W n seen u s s1 h1 hp] at h; rcases h2 : W.getattr u (cs "func") s1 with ⟨e | _ | c, s2⟩ <;> rw [h2] at h <;> dsimp only at h
          · subst h; exact .perr h1 hp h2
          · subst h; exact .pgone h1 hp h2
          · split at h
            · rename_i hc; subst h; exact .pcycle h1 hp h2 hc
            · rename_i hc; exact .pstep h1 hp h2 hc (ih _ _ _ _ h hr)
      · unfold unwrapLoop at h; rw [h1] at h; dsimp only at h
        rcases h2 : W.getattr u (cs "__wrapped__") s1 with ⟨e | _ | c, s2⟩ <;> rw [h2] at h <;> dsimp only at h
        · subst h; exact .err2 h1 h2
        · subst h; exact .gone h1 h2
        · split at h
          · rename_i hc; subst h; exact .cycle h1 h2 hc
          · rename_i hc; exact .step h1 h2 hc (ih _ _ _ _ h hr)

/-! ### The namespaces -/

/-- An attribute that is not there, or is None, is None. -/
def orNone (a : Option V) : V := a.getD (.k .none)
/-- `__dict__` of the module `sys.modules[name]`: None if the name is false, there is no such module, or the module is false. -/
def ModuleGlobals (name : V) (s : St × τ) (g : R (Option V) × (St × τ)) : Prop := let there := fun m => W.truthy name s = true ∧ W.module name s = some m ∧ W.truthy m s = true
  (∀ m, there m → Then (W.getattr m (cs "__dict__") s) g fun d s' => g = (.ok (noneOr (orNone d)), s')) ∧ ((∀ m, ¬ there m) → g = (.ok none, s))
def moduleM (name : V) : M (St × τ) (Option V) := fun s => if W.truthy name s then match W.module name s with
        | some m => if W.truthy m s then (do let g ← getOr W m "__dict__"; pure (noneOr g) : M (St × τ) (Option V)) s else (.ok none, s)
        | none => (.ok none, s)
      else (.ok none, s)
theorem moduleC (name : V) (s) (g) : ModuleGlobals W name s g ↔ g = moduleM W name s := by
  unfold ModuleGlobals moduleM; dsimp only
  by_cases h : W.truthy name s = true
  · rw [if_pos h]; cases hm : W.module name s with
    | none => simp
    | some m =>
      by_cases h2 : W.truthy m s = true
      · dsimp only; rw [if_pos h2]
        have := thenC (W.getattr m (cs "__dict__")) (fun d => pure (noneOr (orNone d))) s g (fun d s' => g = (.ok (noneOr (orNone d)), s')) fun _ _ => Iff.rfl
        rw [getOr_eq, bindA]
        exact ⟨fun k => this.1 (k.1 m ⟨h, rfl, h2⟩), fun k => ⟨fun m' hm' => by cases hm'.2.1; exact this.2 k, fun h' => absurd ⟨h, rfl, h2⟩ (h' m)⟩⟩
      · dsimp only; rw [if_neg h2]; exact ⟨fun k => k.2 fun m' hm' => by cases hm'.2.1; exact h2 hm'.2.2, fun k => ⟨fun m' hm' => by cases hm'.2.1; exact absurd hm'.2.2 h2, fun _ => k⟩⟩
  · rw [if_neg h]; simp [h]
/-- The defaults for an object: the globals, the locals, and where the search for globals begins. A class: the `__dict__` of its module, a copy of its `vars`, and itself. A module: its `__dict__`, None, and no search. A callable: its `__globals__` or None, None, and itself. Anything else: nothing. -/
def FirstIs (i : V × (St × τ)) (r : R (Option V × Option V × Option V) × (St × τ)) : Prop := let (obj, s) := i
  (W.isType obj = true → Then (W.getattr obj (cs "__module__") s) r fun name s1 => ∀ g, ModuleGlobals W (orNone name) s1 g → Then g r fun g s2 => Then (W.vars obj s2) r fun l s3 => r = (.ok (g, some l, some obj), s3)) ∧ (¬ W.isType obj = true →
  (W.isModule obj = true → Then (W.getattr obj (cs "__dict__") s) r fun d s1 => (d = none → r = (.error (W.noAttr obj (cs "__dict__")), s1)) ∧ ∀ g, d = some g → r = (.ok (noneOr g, none, none), s1)) ∧ (¬ W.isModule obj = true →
  (W.callable obj = true → Then (W.getattr obj (cs "__globals__") s) r fun g s1 => r = (.ok (noneOr (orNone g), none, some obj), s1)) ∧ (¬ W.callable obj = true → r = (.ok (none, none, none), s))))
theorem firstE : OnlyP (FirstIs W) (fun i => firstSpaces W i.1 i.2) := by
  rintro ⟨obj, s⟩ r; unfold FirstIs firstSpaces; dsimp only; rw [iteApp, iteApp, iteApp]
  refine iteC ?_ (iteC ?_ (iteC ?_ Iff.rfl))
  · rw [getOr_eq, bindA]; refine thenC (W.getattr obj (cs "__module__")) _ s r _ fun name s1 => ?_
    simp only [moduleC, forall_eq]; exact thenC (moduleM W (orNone name)) _ s1 r _ fun g s2 => thenC (W.vars obj) _ s2 r _ fun _ _ => Iff.rfl
  · refine thenC (W.getattr obj (cs "__dict__")) _ s r _ fun d s1 => ?_
    cases d <;> simp <;> exact Iff.rfl
  · rw [getOr_eq, bindA]; exact thenC (W.getattr obj (cs "__globals__")) _ s r _ fun _ _ => Iff.rfl
/-- The namespaces for `eval`. If both are given, these, and nothing is asked. Or else the defaults of the object; with a search, the `__globals__` of its last object, which is read once more, are the globals, if they are there. A namespace that is given is taken before a default. -/
def SpacesIs (fuel : Nat) (i : V × Option V × Option V × (St × τ)) (r : R (Option V × Option V) × (St × τ)) : Prop := let (obj, globals, locals, s) := i
  (globals.isSome = true ∧ locals.isSome = true → r = (.ok (globals, locals), s)) ∧ (¬ (globals.isSome = true ∧ locals.isSome = true) → ∀ o, FirstIs W (obj, s) o → Then o r fun d s1 =>
    (d.2.2 = none → r = (.ok (globals.or d.1, locals.or d.2.1), s1)) ∧ ∀ u, d.2.2 = some u → Then (unwrapLoop W fuel [u] u s1) r fun u s2 => Then (W.getattr u (cs "__globals__") s2) r fun g s3 =>
      (g = none → r = (.ok (globals.or d.1, locals.or d.2.1), s3)) ∧ (g ≠ none → Then (W.getattr u (cs "__globals__") s3) r fun g s4 => (g = none → r = (.error (W.noAttr u (cs "__globals__")), s4)) ∧ ∀ x, g = some x → r = (.ok (globals.or (noneOr x), locals.or d.2.1), s4)))
theorem spacesE (fuel : Nat) : OnlyP (SpacesIs W fuel) (fun i => spaces W fuel i.1 i.2.1 i.2.2.1 i.2.2.2) := by
  rintro ⟨obj, globals, locals, s⟩ r; unfold SpacesIs spaces; dsimp only; rw [iteApp]
  refine iteC Iff.rfl ?_
  rw [viaE (firstE W) (obj, s) fun o => Then o r _]
  refine thenC (firstSpaces W obj) _ s r _ fun d s1 => ?_
  obtain ⟨g0, l0, u0⟩ := d; cases u0 with
  | none => simp; exact Iff.rfl
  | some u =>
    simp only [reduceCtorEq, false_implies, true_and, Option.some.injEq, forall_eq', bindA]
    refine thenC (unwrapLoop W fuel [u] u) _ s1 r _ fun u s2 => ?_
    unfold lastGlobals; rw [bindA]; refine thenC (W.getattr u (cs "__globals__")) _ s2 r _ fun g s3 => ?_
    cases g with
    | none => simp; exact Iff.rfl
    | some g =>
      simp only [reduceCtorEq, false_implies, true_and, ne_eq, not_false_eq_true, forall_const, bindA]
      refine thenC (W.getattr u (cs "__globals__")) _ s3 r _ fun g s4 => ?_
      cases g <;> simp <;> exact Iff.rfl
/-- A str, also of a subclass, is evaluated: its text by `_rewrite_star_unpack`, with these globals and locals. Every other value stays, and nothing is evaluated. -/
def OneIs (g l : Option V) (v : V) (s : St × τ) (r : R V × (St × τ)) : Prop := (∀ t, v = .k (.str t) → ∀ t', RewriteIs t t' → r = W.eval t' g l s) ∧ ((∀ t, v ≠ .k (.str t)) →
  (W.isStr v = true → Then (W.str v s) r fun t s' => ∀ t', RewriteIs t t' → r = W.eval t' g l s') ∧ (¬ W.isStr v = true → r = (.ok v, s)))
theorem oneC (g l : Option V) (v : V) (s) (r) : OneIs W g l v s r ↔ r = evalOne W g l v s := by
  have hw : ∀ t s, (∀ t', RewriteIs t t' → r = W.eval t' g l s) ↔ r = W.eval (rewriteStar t) g l s := fun t s => viaE rewriteE t fun t' => r = W.eval t' g l s
  unfold OneIs; simp only [hw]
  by_cases h : ∃ t, v = .k (.str t)
  · obtain ⟨t, rfl⟩ := h; simp; exact Iff.rfl
  · have hn : ∀ t, v ≠ .k (.str t) := fun t e => h ⟨t, e⟩
    have e : evalOne W g l v = if W.isStr v then W.str v >>= fun t => W.eval (rewriteStar t) g l else pure v := by
      unfold evalOne; cases v with
      | k c => cases c <;> first | rfl | exact absurd rfl (hn _)
      | _ => rfl
    rw [e, iteApp]; have := iteC (P := W.isStr v = true) (r := r) (b := (.ok v, s)) (thenC (W.str v) (fun t => W.eval (rewriteStar t) g l) s r _ fun _ _ => Iff.rfl) Iff.rfl
    exact ⟨fun k => this.1 (k.2 hn), fun k => ⟨fun t e => absurd e (hn t), fun _ => this.2 k⟩⟩
theorem oneF (g l : Option V) : (fun f : V → M (St × τ) V => ∀ v s, OneIs W g l v s (f v s)) = fun f => f = evalOne W g l := by
  funext f; exact propext ⟨fun h => funext fun v => funext fun s => (oneC W g l v s _).1 (h v s), fun h => by subst h; exact fun v s => (oneC W g l v s _).2 rfl⟩
/-- `obj`, `globals`, `locals`, the truth of `eval_str`, `format`, and the state. -/
abbrev GetIn (τ : Type) := V × Option V × Option V × Bool × V × (St × τ)
/-- `get_annotations(obj, globals=, locals=, eval_str=, format=)`. First the annotations are found. If there are none: `{}` for a class or a callable, and else a TypeError with the repr. An empty dict, and any dict without `eval_str`, is copied. With `eval_str`: the namespaces; the type parameters of the object, if there are some, go into the locals under those that are there; and a new dict has under each key the evaluated value. -/
def GetIs (fuel : Nat) (i : GetIn τ) (r : R V × (St × τ)) : Prop := let (obj, globals, locals, evalStr, format, s) := i
  ∀ o, FindIs W (obj, format, evalStr, s) o → Then o r fun a s1 => (∀ v, a = .inl v → r = (.ok v, s1)) ∧
    (a = .inr none → (W.isType obj = true ∨ W.callable obj = true → r = (.ok (.dict []), s1)) ∧ (¬ (W.isType obj = true ∨ W.callable obj = true) → Then (W.repr obj s1) r fun t s2 => r = (.error ("TypeError", t ++ cs " does not have annotations"), s2))) ∧
    ∀ ann, a = .inr (some ann) → ((W.asDict ann s1).getD [] = [] ∨ evalStr = false → r = (.ok (CopyOf W ann s1), s1)) ∧ (¬ ((W.asDict ann s1).getD [] = [] ∨ evalStr = false) →
      ∀ o, SpacesIs W fuel (obj, globals, locals, s1) o → Then o r fun sp s2 => Then (W.getattr obj (cs "__type_params__") s2) r fun tp s3 =>
        ∀ o : R (Option V) × (St × τ), ((∀ p, tp = some p → W.truthy p s3 = true → o = ((W.withParams p sp.2 s3).1.map some, (W.withParams p sp.2 s3).2)) ∧ ((∀ p, tp = some p → ¬ W.truthy p s3 = true) → o = (.ok sp.2, s3))) →
          Then o r fun loc s4 => ∀ f : V → M (St × τ) V, (∀ v s, OneIs W sp.1 loc v s (f v s)) → ValsIs f ((W.asDict ann s1).getD []) s4 r fun d s5 => r = (.ok (.dict d), s5))
def paramsM (tp : Option V) (loc : Option V) : M (St × τ) (Option V) := fun s => match tp with
        | some tp => if W.truthy tp s then (do let l ← W.withParams tp loc; pure (some l) : M (St × τ) (Option V)) s else (.ok loc, s)
        | none => (.ok loc, s)
theorem paramsC (tp loc : Option V) (s) (o : R (Option V) × (St × τ)) : ((∀ p, tp = some p → W.truthy p s = true → o = ((W.withParams p loc s).1.map some, (W.withParams p loc s).2)) ∧ ((∀ p, tp = some p → ¬ W.truthy p s = true) → o = (.ok loc, s))) ↔ o = paramsM W tp loc s := by
  unfold paramsM; cases tp with
  | none => simp
  | some p =>
    by_cases h : W.truthy p s = true
    · simp only [Option.some.injEq, forall_eq', h, forall_const, not_true_eq_false, false_implies, and_true, if_true]; rw [bind_eq]; rcases W.withParams p loc s with ⟨_ | _, _⟩ <;> exact Iff.rfl
    · simp [h]
theorem getE (fuel : Nat) : OnlyP (GetIs W fuel) (fun i => getAnnotations W fuel i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2.1 i.2.2.2.2.2) := by
  rintro ⟨obj, globals, locals, evalStr, format, s⟩ r; unfold GetIs getAnnotations; dsimp only
  rw [viaE (findE W) (obj, format, evalStr, s) fun o => Then o r _]
  refine thenC (findAnn W obj format evalStr) _ s r _ fun a s1 => ?_
  rcases a with v | _ | ann
  · simp; exact Iff.rfl
  · simp only [reduceCtorEq, false_implies, implies_true, true_and, and_true, forall_const, Sum.inr.injEq]
    rw [iteApp]; exact iteC Iff.rfl (thenC (W.repr obj) _ s1 r _ fun _ _ => Iff.rfl)
  · simp only [reduceCtorEq, false_implies, implies_true, true_and, Sum.inr.injEq, Option.some.injEq, forall_eq']
    let rest : M (St × τ) V := spaces W fuel obj globals locals >>= fun sp => W.getattr obj (cs "__type_params__") >>= fun tp => paramsM W tp sp.2 >>= fun loc => mapVals (evalOne W sp.1 loc) ((W.asDict ann s1).getD []) >>= fun r => pure (.dict r)
    have e : (if (W.asDict ann s1).getD [] = [] then (.ok (.dict []), s1) else if evalStr = false then (.ok (.dict ((W.asDict ann s1).getD [])), s1) else rest s1 : R V × (St × τ)) = if (W.asDict ann s1).getD [] = [] ∨ evalStr = false then (.ok (CopyOf W ann s1), s1) else rest s1 := by
      unfold CopyOf; by_cases h1 : (W.asDict ann s1).getD [] = []
      · rw [if_pos h1, if_pos (.inl h1), h1]
      · by_cases h2 : evalStr = false
        · rw [if_neg h1, if_pos h2, if_pos (.inr h2)]
        · rw [if_neg h1, if_neg h2, if_neg (by simp [h1, h2])]
    refine Iff.trans ?_ (Iff.of_eq (congrArg (r = ·) e.symm))
    refine iteC Iff.rfl ?_
    rw [viaE (spacesE W fuel) (obj, globals, locals, s1) fun o => Then o r _]
    refine thenC (spaces W fuel obj globals locals) _ s1 r _ fun sp s2 => thenC (W.getattr obj (cs "__type_params__")) _ s2 r _ fun tp s3 => ?_
    simp only [paramsC, forall_eq]
    refine thenC (paramsM W tp sp.2) _ s3 r _ fun loc s4 => ?_
    have := congrFun (oneF W sp.1 loc); simp only [this, forall_eq]
    exact valsC _ _ (fun r => pure (.dict r)) s4 r _ fun _ _ => Iff.rfl
end PyLean.CoreLibs.AnnotLib
