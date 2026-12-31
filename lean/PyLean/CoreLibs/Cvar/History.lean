import PyLean.CoreLibs.Cvar.Deep

/-!
The cache of a variable over a whole history: any list of calls of get(), set(), reset(), copy(), run() and of entering and leaving, those that are refused or raise included, with other pieces of a program between them.
-/

namespace PyLean.CoreLibs.Cvar

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt

variable {O E S α β : Type}

/-- s' is a state that a program reaches from s by calls of these functions, with any arguments and whatever their outcome y is. What is done between the calls sets no variable by another way (Mild). The function that run() calls does such a history itself, from the state behind the entering. Each entering and leaving begins with fewer than 2^64 - 1 switches of the thread. -/
inductive Hist (F : Fns) [DecidableEq O] (W : World O E S) (h : O → H32) (K : O → Prop) : S → S → Prop
  | start {s} : Hist F W h K s s
  | between {s s1 s2} : Hist F W h K s s1 → Mild W h K s1 s2 → Hist F W h K s s2
  | get {s s1 v args y} : Hist F W h K s s1 → Gives (F.pyGet W v args) s1 y → Hist F W h K s y.2
  | set {s s1 v x y} : Hist F W h K s s1 → Gives (F.varSet W v x) s1 y → Hist F W h K s y.2
  | reset {s s1 v t y} : Hist F W h K s s1 → Gives (F.pyReset W v t) s1 y → Hist F W h K s y.2
  | exitTok {s s1 t a b c y} : Hist F W h K s s1 → Gives (F.tokExit W t a b c) s1 y → Hist F W h K s y.2
  | newVar {s s1 n d y} : Hist F W h K s s1 → Gives (F.newVar W n d) s1 y → Hist F W h K s y.2
  | new {s s1 y} : Hist F W h K s s1 → Gives (F.new W) s1 y → Hist F W h K s y.2
  | copy {s s1 c y} : Hist F W h K s s1 → Gives (F.copy W c) s1 y → Hist F W h K s y.2
  | copyCurrent {s s1 y} : Hist F W h K s s1 → Gives (F.copyCurrent W) s1 y → Hist F W h K s y.2
  | enter {s s1 c y} : Hist F W h K s s1 → (W.ts s1).ver + 1 < 2 ^ 64 → Gives (F.enter W c) s1 y → Hist F W h K s y.2
  | exit {s s1 c y} : Hist F W h K s s1 → (W.ts s1).ver + 1 < 2 ^ 64 → Gives (F.exit W c) s1 y → Hist F W h K s y.2
  | run {s s1 c f rest kw y} : Hist F W h K s s1 → (W.ts s1).ver + 1 < 2 ^ 64 → (∀ s2, Gives (F.enter W c) s1 (.ok (), s2) → Hist F W h K s2 (W.call f rest kw s2).2) →
      (∀ s2, Gives (F.enter W c) s1 (.ok (), s2) → (W.ts (W.call f rest kw s2).2).ver + 1 < 2 ^ 64) → Gives (F.run W c (f :: rest) kw) s1 y → Hist F W h K s y.2

variable [DecidableEq O] {W : World O E S} {h : O → H32} {K : O → Prop} {s : S}
omit [DecidableEq O] in
theorem does_fail {c m : String} {s : S} {Q : Res E S α → Prop} (q : Q (.error (.new c m), s)) : Does (fail c m) s Q := ⟨_, ⟨0, rfl⟩, q⟩
omit [DecidableEq O] in
theorem does_op {f : Op E S α} {k : α → L E S β} {s} {Q : Res E S β → Prop} (g : ∀ a, (f s).1 = .ok a → Does (k a) (f s).2 Q) (e : ∀ x, (f s).1 = .error x → Q (.error (.out x), (f s).2)) : Does (op f >>= k) s Q := by
  refine does_bind (P := fun y => y = up (f s)) ⟨_, ⟨0, rfl⟩, rfl⟩ fun y z => ?_
  rcases q : f s with ⟨x | a, s1⟩ <;> rw [q] at z g e <;> subst z
  · exact e x rfl
  · exact g a rfl
omit [DecidableEq O] in
theorem does_raise {c : String} {o : O} {Q : Res E S α → Prop} (q : ∀ e, Q (.error e, (W.H.setObject c o s).2)) : Does (raiseObj W.H c o : L E S α) s Q := ⟨_, ⟨0, rfl⟩, q _⟩
omit [DecidableEq O] in
theorem does_uncheck {b : O → S → Bool} {o msg} {k : Unit → L E S β} {s} {Q : Res E S β → Prop} (h : b o s = false) (q : ∀ e, Q (.error e, s)) : Does (tcheck b o msg >>= k) s Q := by
  refine does_bind (P := fun y => ∃ e, y = (.error e, s)) ⟨(.error (.new "TypeError" msg), s), ⟨0, ?_⟩, _, rfl⟩ fun y ⟨e, z⟩ => by rw [z]; exact q e
  show (if b o s = true then _ else _ : L E S Unit).run 0 s = _; rw [ite_eq_right (by rw [h]; decide)]; rfl
omit [DecidableEq O] in
theorem does_w {f : S → L E S α} {Q : Res E S α → Prop} (g : Does (f s) s Q) : Does (withS f) s Q := g
/-- Inv holds behind the call, whatever its outcome is. -/
def Safe (W : World O E S) (h : O → H32) (K : O → Prop) (p : L E S α) (s : S) : Prop := Does p s fun y => Inv W h K y.2
theorem Safe.inv {p : L E S α} {y} (a : Safe W h K p s) (g : Gives p s y) : Inv W h K y.2 := by obtain ⟨z, g2, q⟩ := a; rw [gives_one g g2]; exact q
theorem Safe.of {p : L E S α} {y} (g : Gives p s y) (q : Inv W h K y.2) : Safe W h K p s := ⟨_, g, q⟩
/-- A refusal that shows an object by its repr() -/
theorem refuse {o : O} {c : String} {m : String → String} (a : Sane W h K) (i : Inv W h K s) : Safe W h K (op (W.repr o) >>= fun r => fail c (m r) : L E S α) s :=
  does_op (fun _ _ => does_fail (a.repr o s |>.inv i)) fun _ _ => a.repr o s |>.inv i
theorem get_safe (a : Sane W h K) (i : Inv W h K s) (v d) : Safe W h K (varGet_ W v d) s := by
  cases j : W.isVar v s with
  | true => obtain ⟨s', g, r, _⟩ := get_does a i d j; exact .of g r
  | false => unfold Safe varGet_; exact does_uncheck j fun _ => i
theorem pyGet_safe (a : Sane W h K) (i : Inv W h K s) (v args) : Safe W h K (pyGet_ W v args) s := by
  unfold Safe pyGet_ checkArgs
  by_cases n : args.length < 0 ∨ 1 < args.length
  · rw [ite_eq_left n]; exact does_bind (P := fun y => ∃ e, y = (.error e, s)) ⟨_, ⟨0, rfl⟩, _, rfl⟩ fun y ⟨e, z⟩ => by rw [z]; exact i
  · rw [ite_eq_right n]
    refine does_pureb (does_bind (get_safe a i v args.head?) fun y z => ?_)
    rcases y with ⟨e | r, s1⟩
    · exact z
    · cases r with
      | none => exact does_raise fun _ => (a.err _ _ _).inv z
      | some x => exact does_pure z
theorem set_safe (a : Sane W h K) (i : Inv W h K s) (v x) : Safe W h K (varSet_ W v x) s := by
  cases j : W.isVar v s with
  | true => obtain ⟨t, s', g, r, _⟩ := varSet_does a i (x := x) j; exact .of g r.1
  | false => unfold Safe varSet_; exact does_uncheck j fun _ => i
/-- The making of a context for a thread without one leaves the variables as they are. -/
theorem cur_var {s : S} {c s2 v} (a : Sane W h K) (z : (W.ts s).context = none) (g : Gives (current_ W) s (.ok c, s2)) (j : W.isVar v s = true) : W.var v s2 = W.var v s := by
    obtain ⟨⟨n0, n1, n2, n3⟩, nh, nv, nt, ns⟩ := a.newCtx ⟨none, none, false⟩ s
    have k := (a.putCtx (W.newCtx ⟨none, none, false⟩ s).1 { W.ctx (W.newCtx ⟨none, none, false⟩ s).1 (W.newCtx ⟨none, none, false⟩ s).2 with vars := some W.H.empty } (W.newCtx ⟨none, none, false⟩ s).2 n1).1
    obtain ⟨kh, kc, kv, kt, p⟩ := a.putTs { W.ts (W.putCtx (W.newCtx ⟨none, none, false⟩ s).1 { W.ctx (W.newCtx ⟨none, none, false⟩ s).1 (W.newCtx ⟨none, none, false⟩ s).2 with vars := some W.H.empty } (W.newCtx ⟨none, none, false⟩ s).2) with context := some (W.newCtx ⟨none, none, false⟩ s).1 }
      (W.putCtx (W.newCtx ⟨none, none, false⟩ s).1 { W.ctx (W.newCtx ⟨none, none, false⟩ s).1 (W.newCtx ⟨none, none, false⟩ s).2 with vars := some W.H.empty } (W.newCtx ⟨none, none, false⟩ s).2)
    have all := (nv.trans k.var).trans kv
    have : Gives (current_ W) s (.ok (W.newCtx ⟨none, none, false⟩ s).1, W.putTs { W.ts (W.putCtx (W.newCtx ⟨none, none, false⟩ s).1 { W.ctx (W.newCtx ⟨none, none, false⟩ s).1 (W.newCtx ⟨none, none, false⟩ s).2 with vars := some W.H.empty } (W.newCtx ⟨none, none, false⟩ s).2) with context := some (W.newCtx ⟨none, none, false⟩ s).1 }
      (W.putCtx (W.newCtx ⟨none, none, false⟩ s).1 { W.ctx (W.newCtx ⟨none, none, false⟩ s).1 (W.newCtx ⟨none, none, false⟩ s).2 with vars := some W.H.empty } (W.newCtx ⟨none, none, false⟩ s).2)) := by
      show Gives (match (W.ts s).context with | some c => _ | none => _ : L E S O) s _; rw [z]; exact ⟨0, rfl⟩
    cases gives_one g this
    exact (all v).2 j nofun
/-- The value is taken away, or there is none and it is LookupError. -/
theorem del_safe (a : Sane W h K) (i : Inv W h K s) {v} (j : W.isVar v s = true) : Safe W h K (delVar_ W v) s := by
  unfold Safe delVar_
  obtain ⟨i1, e1, n1, j1, c1, t1⟩ := forget_does a i j
  refine does_step ?_
  obtain ⟨c, s2, g2, i2, e2, n2, cu, f1, f2⟩ := current_does a i1
  refine does_ok g2 ?_
  obtain ⟨m, vm, wf⟩ := i2.maps c (i2.cur c cu)
  refine does_ok (a := m) (s1 := s2) ⟨0, by show (match (W.ctx c s2).vars with | some v => _ | none => _ : L E S O).run 0 s2 = _; rw [vm]; rfl⟩ ?_
  have j2 := (e2.var v j1).1
  obtain ⟨m', s3, g3, k3, w3, val, _⟩ := without_ok a wf (i2.keys v j2)
  refine does_ok g3 ?_
  obtain ⟨i3, e3, n3⟩ := keep i2 k3
  by_cases ne : m = m'
  · rw [ite_eq_left ne]; exact does_raise fun _ => (a.err _ _ _).inv i3
  rw [ite_eq_right ne]
  have mn : ∀ u, valueOf same u (items W.H m s2) = now W s3 u := fun u => by rw [n3]; unfold now mapOf; rw [cu]; show _ = Option.bind (W.ctx c s2).vars _; rw [vm]; rfl
  have j3 := (k3.var v).1.trans j2
  -- the cache may be there again when the making of a context ran something that read the variable; then it is not written, and it has to be empty for the invariant
  by_cases c3 : (W.var v s3).cached = none
  · obtain ⟨s4, g4, i4, _⟩ := store_at a i3 (c := c) (m := m') (v := v) (f := fun u => if u = v then none else now W s3 u)
      (by rw [k3.ts]; exact cu) w3 (fun u ku => by rw [val u ku, mn]) (fun u n => by rw [ite_eq_right n]) j3 .refl rfl ⟨rfl, rfl, rfl⟩ (fun y e => by rw [c3] at e; cases e) fun n => absurd c3 n
    exact ⟨_, g4, i4⟩
  · exfalso
    have c2 : (W.var v s2).cached ≠ none := by rw [← (k3.var v).2 j2 nofun]; exact c3
    cases z : (W.ts s).context with
    | some c0 => exact c2 (by rw [(f2 c0 (by rw [t1]; exact z)).2]; exact c1)
    | none => exact c2 (by rw [cur_var a (by rw [t1]; exact z) g2 j1]; exact c1)
theorem reset_safe (a : Sane W h K) (i : Inv W h K s) (v t) : Safe W h K (varReset_ W v t) s := by
  unfold Safe varReset_
  cases j : W.isVar v s with
  | false => exact does_uncheck j fun _ => i
  | true =>
  refine does_check j ?_
  cases jt : W.isTok t s with
  | false => exact does_uncheck jt fun _ => i
  | true =>
  refine does_check jt ?_
  show Does (if (W.tok t s).used = true then _ else _ : L E S Unit) s _
  by_cases u : (W.tok t s).used = true
  · rw [ite_eq_left u]; exact refuse a i
  rw [ite_eq_right u]
  by_cases o : v ≠ (W.tok t s).var
  · rw [ite_eq_left o]; exact refuse a i
  rw [ite_eq_right o]
  obtain ⟨c, s1, g, i1, e1, _⟩ := current_does a i
  refine does_ok g ?_
  show Does (if c ≠ (W.tok t s1).ctx then _ else _ : L E S Unit) s1 _
  by_cases w : c ≠ (W.tok t s1).ctx
  · rw [ite_eq_left w]; exact refuse a i1
  rw [ite_eq_right w]
  obtain ⟨k, p⟩ := a.putTok t { W.tok t s1 with used := true } s1 (e1.tok t jt).1
  refine does_step ?_
  obtain ⟨i2, _, _⟩ := keepx i1 k nofun
  have j2 := (k.var v).1.trans (e1.var v j).1
  show Does (match (W.tok t _).old with | none => _ | some x => _ : L E S Unit) _ _
  cases (W.tok t (W.putTok t { W.tok t s1 with used := true } s1)).old with
  | none => exact del_safe a i2 j2
  | some x => obtain ⟨s3, g3, r, _⟩ := setVar_does a i2 (x := x) j2; exact ⟨_, g3, r⟩
theorem pyReset_safe (a : Sane W h K) (i : Inv W h K s) (v t) : Safe W h K (pyReset_ W v t) s := by
  show Does (if ¬W.isTok t s = true then _ else _ : L E S O) s _
  by_cases n : ¬W.isTok t s = true
  · rw [ite_eq_left n]; exact refuse a i
  · rw [ite_eq_right n]; exact does_bind (reset_safe a i v t) fun y z => by rcases y with ⟨e | r, s1⟩; exact z; exact does_pure z
theorem tokExit_safe (a : Sane W h K) (i : Inv W h K s) (t x y z) : Safe W h K (tokExit_ W t x y z) s := by
  unfold Safe tokExit_
  refine does_w ?_
  exact does_bind (reset_safe a i _ t) fun y z => by rcases y with ⟨e | r, s1⟩; exact z; exact does_pure z
theorem newVar_safe (a : Sane W h K) (i : Inv W h K s) (n d) : Safe W h K (newVar_ W n d) s := by
  cases j : W.isStr n s with
  | false => unfold Safe newVar_; exact does_uncheck j fun _ => i
  | true => rcases newVar_does a i (d := d) j with ⟨e, s', _, g, r⟩ | ⟨v, s', hv, g, r, _⟩ <;> exact .of g r
theorem new_safe (a : Sane W h K) (i : Inv W h K s) : Safe W h K (newEmpty_ W) s := by
  obtain ⟨c, s', g, r, _⟩ := new_does a i (empty_wf a.frozen s); 
  obtain ⟨x, g1, g2⟩ := gives_bind.1 g
  cases gives_one g1 (⟨0, rfl⟩ : Gives (alloc_ W) s (.ok (W.newCtx ⟨none, none, false⟩ s).1, (W.newCtx ⟨none, none, false⟩ s).2))
  exact .of (gives_bind.2 ⟨_, g1, gives_bind.2 ⟨(.ok W.H.empty, _), ⟨0, rfl⟩, g2⟩⟩) r
theorem copy_safe (a : Sane W h K) (i : Inv W h K s) (c) : Safe W h K (copy_ W c) s := by
  unfold Safe copy_
  cases j : W.isCtx c s with
  | false => exact does_uncheck j fun _ => i
  | true => obtain ⟨c', s', g, r, _⟩ := copy_does a i j; exact does_check j ⟨_, g, r⟩
theorem copyCurrent_safe (a : Sane W h K) (i : Inv W h K s) : Safe W h K (copyCurrent_ W) s := by
  unfold Safe copyCurrent_
  obtain ⟨c, s1, g, i1, _, _, cu, _⟩ := current_does a i
  obtain ⟨c', s', g2, r, _⟩ := copy_does a i1 (i1.cur c cu); exact does_ok g ⟨_, g2, r⟩
theorem enter_safe (a : Sane W h K) (i : Inv W h K s) (c) (few : (W.ts s).ver + 1 < 2 ^ 64) : Safe W h K (enter_ W c) s := by
  cases j : W.isCtx c s with
  | false => unfold Safe enter_; exact does_uncheck j fun _ => i
  | true =>
    cases o : (W.ctx c s).entered with
    | false => obtain ⟨s', g, r, _⟩ := enter_does a i j o few; exact .of g r
    | true =>
      unfold Safe enter_
      refine does_check j ?_
      show Does (step _ >>= fun _ => (if (W.ctx c s).entered = true then _ else _ : L E S Unit)) s _
      refine does_step ?_
      rw [ite_eq_left o]
      obtain ⟨k, p⟩ := a.putCtx c { W.ctx c s with entered := true } s j
      refine refuse a (move i k.hamt (fun o => (k.ctx o).1) (fun v => (k.var v).1) (fun u ju => ?_) (fun u z => i.cur u (by rw [← k.ts]; exact z)) fun v jv => ?_).1
      · by_cases q : u = c
        · subst q; rw [p]; exact ⟨rfl, fun x z => i.prev u x j z⟩
        · rw [(k.ctx u).2 ju fun z => q (Option.some.inj z)]; exact ⟨rfl, fun x z => i.prev u x ju z⟩
      · rw [k.ts, valid_iff ((k.var v).2 jv nofun) k.ts, (k.var v).2 jv nofun]; exact ⟨fun a y => i.cache v y jv a, i.past v jv⟩
theorem exit_safe (a : Sane W h K) (i : Inv W h K s) (c) (few : (W.ts s).ver + 1 < 2 ^ 64) : Safe W h K (exit_ W c) s := by
  cases j : W.isCtx c s with
  | false => unfold Safe exit_; exact does_uncheck j fun _ => i
  | true =>
    by_cases o : (W.ctx c s).entered = true
    · by_cases top : (W.ts s).context = some c
      · obtain ⟨s', g, r, _⟩ := exit_does a i o top few; exact .of g r
      · unfold Safe exit_
        refine does_check j ?_
        show Does (if ¬(W.ctx c s).entered = true then _ else _ : L E S Unit) _ _
        rw [ite_eq_right (not_not_intro o), ite_eq_left top]; exact does_fail i
    · unfold Safe exit_
      refine does_check j ?_
      show Does (if ¬(W.ctx c s).entered = true then _ else _ : L E S Unit) _ _
      rw [ite_eq_left o]; exact refuse a i
/-- run(), when the function that is called leaves Inv behind it -/
theorem run_safe (a : Sane W h K) (i : Inv W h K s) {c f rest kw} (few : (W.ts s).ver + 1 < 2 ^ 64) (inner : ∀ s2, Gives (enter_ W c) s (.ok (), s2) → Inv W h K s2 → Inv W h K (W.call f rest kw s2).2)
    (few2 : ∀ s2, Gives (enter_ W c) s (.ok (), s2) → (W.ts (W.call f rest kw s2).2).ver + 1 < 2 ^ 64) : Safe W h K (run_ W c (f :: rest) kw) s := by
  obtain ⟨y, g, q⟩ := enter_safe a i c few
  refine does_bind (P := fun z => z = y) ⟨_, g, rfl⟩ fun z e => ?_
  subst e
  rcases z with ⟨e | u, s2⟩
  · exact q
  · have i2 := inner s2 g q
    refine does_ok (a := (W.call f rest kw s2).1) (s1 := (W.call f rest kw s2).2) ⟨0, rfl⟩ (does_bind (exit_safe a i2 c (few2 s2 g)) fun z e => ?_)
    rcases z with ⟨e' | u', s3⟩
    · exact e
    · cases (W.call f rest kw s2).1 with
      | ok x => exact does_pure e
      | error x => exact ⟨_, gives_throw.1 rfl, e⟩

/-- In each state of a history the cache of a variable that counts has the value of the mapping, and get() gives the value of the mapping, else the argument, else the default: the cache is never seen. -/
def Always (F : Fns) : Prop := ∀ {O E S : Type} [DecidableEq O] (W : World O E S) h K s s', Sane W h K → Inv W h K s → Hist F W h K s s' → Inv W h K s' ∧
  ∀ v, W.isVar v s' = true → (∀ y, Valid W v s' → (W.var v s').cached = some y → now W s' v = some y) ∧ ∀ d, ∃ s2, Gives (F.varGet W v d) s' (.ok (answer W s' v d), s2)
theorem hist_inv {s'} (a : Sane W h K) (x : Hist fns W h K s s') : Inv W h K s → Inv W h K s' := by
  induction x with
  | start => exact id
  | between _ m ih => exact fun i => m.inv (ih i)
  | get _ g ih => exact fun i => (pyGet_safe a (ih i) _ _).inv g
  | set _ g ih => exact fun i => (set_safe a (ih i) _ _).inv g
  | reset _ g ih => exact fun i => (pyReset_safe a (ih i) _ _).inv g
  | exitTok _ g ih => exact fun i => (tokExit_safe a (ih i) _ W.H.none W.H.none W.H.none).inv g
  | newVar _ g ih => exact fun i => (newVar_safe a (ih i) _ _).inv g
  | new _ g ih => exact fun i => (new_safe a (ih i)).inv g
  | copy _ g ih => exact fun i => (copy_safe a (ih i) _).inv g
  | copyCurrent _ g ih => exact fun i => (copyCurrent_safe a (ih i)).inv g
  | enter _ few g ih => exact fun i => (enter_safe a (ih i) _ few).inv g
  | exit _ few g ih => exact fun i => (exit_safe a (ih i) _ few).inv g
  | run _ few _ few2 g ih inner => exact fun i => (run_safe a (ih i) few inner few2).inv g
theorem always : Always fns := fun _ _ _ _ _ a i x => by
  have i' := hist_inv a x i
  refine ⟨i', fun v j => ⟨fun y va e => i'.cache v y j va e, fun d => ?_⟩⟩
  obtain ⟨s2, g, _⟩ := get_does a i' d j; exact ⟨s2, g⟩
end PyLean.CoreLibs.Cvar
