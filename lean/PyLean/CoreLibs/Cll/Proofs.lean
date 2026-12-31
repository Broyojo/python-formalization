import PyLean.CoreLibs.Cll.Laws

/-! Each function of Objects/call.c gives what its law says. -/

namespace PyLean.CoreLibs.Cll

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt
open PyLean.CoreLibs.Cvar (step)

variable {O E S α β : Type} {W : World O E S} {s : S}

/-- p, begun in s, ends with a result for which K holds. -/
def Ev (p : L E S α) (s : S) (K : Res E S α → Prop) : Prop := ∃ r, Gives p s r ∧ K r
theorem ev_gives {p : L E S α} {y : Res E S α} : Ev p s (y = ·) ↔ Gives p s y := ⟨fun ⟨_, h, e⟩ => e ▸ h, fun h => ⟨y, h, rfl⟩⟩
theorem ev_run {p : L E S α} {r : Res E S α} {K : Res E S α → Prop} (h : ∀ n, p.run n s = some r) : K r ↔ Ev p s K := ⟨fun k => ⟨r, ⟨0, h 0⟩, k⟩, fun ⟨_, ⟨n, g⟩, k⟩ => by rw [h n] at g; exact Option.some.inj g ▸ k⟩
theorem ev_pure {a : α} {K : Res E S α → Prop} : K (.ok a, s) ↔ Ev (pure a) s K := ev_run fun _ => rfl
theorem ev_fail {c m : String} {K : Res E S α → Prop} : Raises c m s K ↔ Ev (fail c m) s K := ev_run fun _ => rfl
theorem ev_throw {e : Exc E} {K : Res E S α → Prop} : K (.error e, s) ↔ Ev (throwX e) s K := ev_run fun _ => rfl
/-- What comes behind a part of the function -/
def Go (K : Res E S β → Prop) (k : α → L E S β) : Res E S α → Prop := fun r => match r with | (.error e, s) => K (.error e, s) | (.ok a, s) => Ev (k a) s K
theorem ev_bind {p : L E S α} {k : α → L E S β} {K : Res E S β → Prop} : Ev p s (Go K k) ↔ Ev (p >>= k) s K := by
  constructor
  · rintro ⟨⟨e | a, s1⟩, h, g⟩
    · exact ⟨_, gives_bind.2 ⟨_, h, rfl⟩, g⟩
    · obtain ⟨r, a, b⟩ := g; exact ⟨r, gives_bind.2 ⟨_, h, a⟩, b⟩
  · rintro ⟨r, h, g⟩
    obtain ⟨⟨e | a, s1⟩, h, b⟩ := gives_bind.1 h
    · exact ⟨_, h, by rw [show r = _ from b] at g; exact g⟩
    · exact ⟨_, h, r, b, g⟩
theorem ev_op {f : Op E S α} {k : α → L E S β} {K : Res E S β → Prop} {k' : α → S → Prop} (h : ∀ a s, k' a s ↔ Ev (k a) s K) : Asks (f s) K k' ↔ Ev (op f >>= k) s K := by
  refine Iff.trans ?_ (Iff.trans (ev_run (r := up (f s)) (K := Go K k) fun _ => rfl) ev_bind)
  rcases f s with ⟨_ | a, s⟩
  · exact Iff.rfl
  · exact h a s
theorem ev_assoc {γ : Type} {m : L E S α} {f : α → L E S β} {g : β → L E S γ} {K : Res E S γ → Prop} : Ev (m >>= fun a => f a >>= g) s K ↔ Ev (m >>= f) s (Go K g) :=
  Iff.trans (exists_congr fun _ => and_congr_left' bind_bind.symm) ev_bind.symm
theorem ev_op_go {γ : Type} {f : Op E S α} {k : α → L E S β} {g : β → L E S γ} {K : Res E S γ → Prop} {k' : α → S → Prop} (h : ∀ a s, k' a s ↔ Ev (k a) s (Go K g)) : Asks (f s) K k' ↔ Ev (op f >>= k) s (Go K g) :=
  Iff.trans (ev_op fun a s => Iff.trans (h a s) ev_bind) ev_assoc
theorem ev_go {a : α} {k : α → L E S β} {K : Res E S β → Prop} : Ev (k a) s K ↔ Ev (pure a) s (Go K k) := ev_run (r := (.ok a, s)) (K := Go K k) fun _ => rfl
theorem ev_op1 {f : Op E S α} {K : Res E S α → Prop} : Asks (f s) K (fun a s => K (.ok a, s)) ↔ Ev (op f) s K := by
  refine Iff.trans ?_ (ev_run (r := up (f s)) fun _ => rfl)
  rcases f s with ⟨_ | a, s⟩ <;> exact Iff.rfl
theorem ev_try {f : Op E S α} {k : Except E α → L E S β} {K : Res E S β → Prop} : Ev (k (f s).1) (f s).2 K ↔ Ev (try_ f >>= k) s K := Iff.trans (ev_run (r := (.ok (f s).1, (f s).2)) (K := Go K k) fun _ => rfl) ev_bind
theorem ev_make {f : S → α × S} {k : α → L E S β} {K : Res E S β → Prop} : Ev (k (f s).1) (f s).2 K ↔ Ev (make f >>= k) s K := Iff.trans (ev_run (r := (.ok (f s).1, (f s).2)) (K := Go K k) fun _ => rfl) ev_bind
theorem ev_step {f : S → S} {k : Unit → L E S β} {K : Res E S β → Prop} : Ev (k ()) (f s) K ↔ Ev (step f >>= k) s K := Iff.trans (ev_run (r := (.ok (), f s)) (K := Go K k) fun _ => rfl) ev_bind
theorem ev_withS {f : S → L E S α} {K : Res E S α → Prop} : Ev (f s) s K ↔ Ev (withS f) s K := Iff.rfl
theorem ev_map {g : α → β} {p : L E S α} {K : Res E S β → Prop} : Ev p s (fun r => K (r.1.map g, r.2)) ↔ Ev (g <$> p) s K := by
  refine Iff.trans (exists_congr fun r => and_congr_right fun _ => ?_) (ev_bind (k := fun a => pure (g a)))
  rcases r with ⟨_ | a, s⟩
  · exact Iff.rfl
  · show K (.ok (g a), s) ↔ Ev (pure (g a)) s K; exact ev_pure
theorem ev_attempt {p : L E S α} {k : Except (Exc E) α → L E S β} {K : Res E S β → Prop} : Ev p s (fun r => Ev (k r.1) r.2 K) ↔ Ev (attempt_ p >>= k) s K := by
  refine Iff.trans ?_ ev_bind
  constructor
  · rintro ⟨r, ⟨n, h⟩, g⟩; exact ⟨(.ok r.1, r.2), ⟨n, show (p.run n s).map _ = _ by rw [h]; rfl⟩, g⟩
  · rintro ⟨r, ⟨n, h⟩, g⟩
    have h : (p.run n s).map (fun r => ((.ok r.1 : Except (Exc E) _), r.2)) = some r := h
    cases e : p.run n s with
    | none => rw [e] at h; cases h
    | some q => rw [e] at h; cases h; exact ⟨q, ⟨n, e⟩, g⟩
/-- Two cases, by a condition that the law writes in another way -/
theorem ev_if {c d : Prop} [Decidable c] {A B : Prop} {p q : L E S α} {K : Res E S α → Prop} (e : d ↔ c) (h1 : A ↔ Ev p s K) (h2 : B ↔ Ev q s K) : ((d → A) ∧ (¬d → B)) ↔ Ev (if c then p else q) s K := by
  by_cases x : c
  · rw [if_pos x]; exact ⟨fun g => h1.1 (g.1 (e.2 x)), fun g => ⟨fun _ => h1.2 g, fun z => absurd (e.2 x) z⟩⟩
  · rw [if_neg x]; exact ⟨fun g => h2.1 (g.2 fun z => x (e.1 z)), fun g => ⟨fun z => absurd (e.1 z) x, fun _ => h2.2 g⟩⟩
theorem swap {A B : Prop} : (A ∧ B) ↔ (B ∧ A) := and_comm
theorem tf {b : Bool} {A : Prop} : (b = false → A) ↔ (¬b = true → A) := by cases b <;> simp
theorem ft {b : Bool} {A : Prop} : (b = true → A) ↔ (¬b = false → A) := by cases b <;> simp
theorem ev_bool {b : Bool} {A B : Prop} {p q : L E S α} {K : Res E S α → Prop} (h1 : A ↔ Ev p s K) (h2 : B ↔ Ev q s K) : ((b = false → A) ∧ (b = true → B)) ↔ Ev (if b = false then p else q) s K := by
  cases b
  · exact ⟨fun g => h1.1 (g.1 rfl), fun g => ⟨fun _ => h1.2 g, nofun⟩⟩
  · exact ⟨fun g => h2.1 (g.2 rfl), fun g => ⟨nofun, fun _ => h2.2 g⟩⟩
theorem ev_bool' {b : Bool} {A B : Prop} {p q : L E S α} {K : Res E S α → Prop} (h1 : A ↔ Ev p s K) (h2 : B ↔ Ev q s K) : ((b = true → A) ∧ (b = false → B)) ↔ Ev (if b = true then p else q) s K := by
  cases b
  · exact ⟨fun g => h2.1 (g.2 rfl), fun g => ⟨nofun, fun _ => h2.2 g⟩⟩
  · exact ⟨fun g => h1.1 (g.1 rfl), fun g => ⟨fun _ => h1.2 g, nofun⟩⟩
theorem made_iff {f : S → α × S} {k : α → L E S β} {K : Res E S β → Prop} {A : α → S → Prop} (h : ∀ a s, A a s ↔ Ev (k a) s K) : (∀ a s1, f s = (a, s1) → A a s1) ↔ Ev (make f >>= k) s K := by
  refine Iff.trans ⟨fun g => g _ _ rfl, fun g a s1 e => ?_⟩ (Iff.trans (h _ _) ev_make)
  rw [e] at g; exact g
theorem opt_two {o : Option α} {A : Prop} {B : α → Prop} : ((o = none → A) ∧ ∀ x, o = some x → B x) ↔ (match o with | none => A | some x => B x) := by
  cases o
  · exact ⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, nofun⟩⟩
  · exact ⟨fun g => g.2 _ rfl, fun g => ⟨nofun, fun _ e => by cases e; exact g⟩⟩

theorem ends_iff {x : Exc E} {e : E} {K : Res E S O → Prop} : K (.error (.out (W.withCause x e s).1), (W.withCause x e s).2) ↔ Ev (make (W.withCause x e) >>= fun e' => throwX (.out e')) s K :=
  Iff.trans ev_throw (ev_make (f := W.withCause x e) (k := fun e' => throwX (.out e')))
theorem check_iff {c : Option O} {wh : String} {r : Ret O E} {K : Res E S O → Prop} : CheckedAt W c wh r s K ↔ Ev (check_ W c wh r) s K := by
  cases r with
  | val x => exact ev_pure
  | null => cases c with
    | none => exact ev_run fun _ => rfl
    | some c => exact ev_op fun t s => ev_fail
  | both x e =>
    refine Iff.trans ?_ ev_attempt
    cases c with
    | none =>
      refine Iff.trans ?_ (ev_pure (a := wh))
      exact ends_iff
    | some c =>
      refine Iff.trans ?_ (ev_run (r := up (W.repr c s)) fun _ => rfl)
      show (match W.repr c s with | (.ok t, s) => _ | (.error x, s) => _) ↔ _
      rcases W.repr c s with ⟨x | t, s⟩
      · exact ends_iff
      · exact ends_iff
theorem notCallable_iff {c : O} {K : Res E S O → Prop} : NotCallableAt W c s K ↔ Ev (notCallable_ W c) s K := by
  refine Iff.trans swap (ev_bool' (Iff.trans ?_ ev_try) ev_fail)
  rcases W.moduleName c s with ⟨e | n, s1⟩
  · exact ev_fail
  · refine Iff.trans ?_ ev_try
    dsimp only
    rcases W.optAttr c n s1 with ⟨e | _ | a, s2⟩
    · exact ev_fail
    · exact ev_fail
    · exact ev_bool' ev_fail ev_fail
theorem slot_iff {c t : O} {kw : Option O} {K : Res E S O → Prop} : SlotAt W c t kw s K ↔ Ev (slotCall_ W c t kw >>= fun r => check_ W (some c) "" r) s K := by
  refine Iff.trans ?_ ev_bind
  refine ev_op_go fun _ s => Iff.trans ?_ ev_try
  refine Iff.trans ?_ ev_step
  rcases W.tp c t kw s with ⟨e | r, s1⟩
  · exact ev_throw (K := Go K fun r => check_ W (some c) "" r)
  · exact Iff.trans check_iff (ev_go (k := fun r => check_ W (some c) "" r))
theorem tp_iff {c : O} {args : Option Ptr} {n : Nat} {kw : Option O} {K : Res E S O → Prop} : TpAt W c args n kw s K ↔ Ev (makeTp_ W c args n kw) s K := by
  refine ev_bool notCallable_iff (made_iff fun t s1 => ?_)
  refine Iff.trans ?_ ev_bind
  cases kw with
  | none => exact Iff.trans slot_iff (ev_go (k := fun kw => slotCall_ W c t kw >>= fun r => check_ W (some c) "" r))
  | some k =>
    refine ev_bool' (b := W.isDict k s1) (Iff.trans slot_iff (ev_go (k := fun kw => slotCall_ W c t kw >>= fun r => check_ W (some c) "" r))) ?_
    refine Iff.trans (Iff.trans swap (and_congr_right fun _ => by rw [ne_eq, Classical.not_not])) (ev_if (c := (W.items k s1).length ≠ 0) (d := W.items k s1 ≠ []) (by rw [ne_eq, ne_eq, List.length_eq_zero_iff]) ?_ ?_)
    · refine Iff.trans (Iff.trans ?_ ev_op1) ev_map
      have key : ∀ r : Except E O × S, (Asks r K fun d s => SlotAt W c t (some d) s K) ↔ Asks r (fun r => Go K (fun kw => slotCall_ W c t kw >>= fun r => check_ W (some c) "" r) (r.1.map some, r.2)) fun a s => Go K (fun kw => slotCall_ W c t kw >>= fun r => check_ W (some c) "" r) (.ok (some a), s) := by
        rintro ⟨e | d, s2⟩
        · exact Iff.rfl
        · exact slot_iff
      exact key _
    · exact Iff.trans slot_iff (ev_go (k := fun kw => slotCall_ W c t kw >>= fun r => check_ W (some c) "" r))
theorem fn_iff {c : O} : function_ W c s = true ↔ W.hasFlag c s = true ∧ W.hasPtr c s = true := by
  unfold function_; cases W.hasFlag c s <;> simp
theorem ev_fn {c : O} {A B : Prop} {p q : L E S α} {K : Res E S α → Prop} (h1 : A ↔ Ev p s K) (h2 : B ↔ Ev q s K) :
    ((W.hasFlag c s = true ∧ W.hasPtr c s = true → A) ∧ (¬(W.hasFlag c s = true ∧ W.hasPtr c s = true) → B)) ↔ Ev (if function_ W c s = false then q else p) s K := by
  rw [← fn_iff, ← tf]; exact Iff.trans swap (ev_bool h2 h1)
theorem ev_fn' {c : O} {A B : Prop} {p q : L E S α} {K : Res E S α → Prop} (h1 : A ↔ Ev p s K) (h2 : B ↔ Ev q s K) :
    ((W.hasFlag c s = true ∧ W.hasPtr c s = true → A) ∧ (¬(W.hasFlag c s = true ∧ W.hasPtr c s = true) → B)) ↔ Ev (if function_ W c s = true then p else q) s K := by
  rw [← fn_iff, ← tf]; exact ev_bool' h1 h2
theorem vec_iff {c : O} {a : Option Ptr} {n : Nat} {kw : Option O} {K : Res E S O → Prop} : VecAt W c a n kw s K ↔ Ev (vectorT_ W c a n kw) s K := ev_fn (ev_op fun r s => check_iff) tp_iff
theorem unpack_iff [Inhabited O] {a : Option Ptr} {n : Nat} {d : O} {k : Ptr × O → L E S β} {K : Res E S β → Prop} {k' : Ptr → O → S → Prop} (h : ∀ p m s, k' p m s ↔ Ev (k (p, m)) s K) : UnpackAt W a n d s K k' ↔ Ev (unpackDict_ W a n d >>= k) s K := by
  refine Iff.trans ?_ ev_bind
  have m : (1152921504606846974 < n + (W.pairs d s).length) ↔ (2 ^ 63 - 1) / 8 - 1 - ((W.pairs d s).length : Int) < n := by omega
  refine Iff.trans (and_congr_right fun _ => by rw [← Nat.not_lt]) (ev_if m (ev_fail (K := Go K k)) (made_iff fun names s1 => made_iff fun a s2 => ?_))
  have z : (∀ p ∈ W.pairs d s, W.isStr p.1 s = true) ↔ (W.pairs d s).all (fun p => W.isStr p.1 s) = true := List.all_eq_true.symm
  rw [z, ← tf]
  exact Iff.trans swap (ev_bool (ev_fail (K := Go K k)) (Iff.trans (h _ _ _) (ev_pure (K := Go K k))))
theorem unpack_go [Inhabited O] {γ : Type} {a : Option Ptr} {n : Nat} {d : O} {k : Ptr × O → L E S β} {g : β → L E S γ} {K : Res E S γ → Prop} {k' : Ptr → O → S → Prop} (h : ∀ p m s, k' p m s ↔ Ev (k (p, m)) s (Go K g)) : UnpackAt W a n d s K k' ↔ Ev (unpackDict_ W a n d >>= k) s (Go K g) :=
  Iff.trans (unpack_iff fun p m s => Iff.trans (h p m s) ev_bind) ev_assoc
theorem empty_iff {l : List α} {A B : Prop} : ((l = [] → A) ∧ (l ≠ [] → B)) ↔ ((l.length = 0 → A) ∧ (¬l.length = 0 → B)) := by rw [List.length_eq_zero_iff]
theorem dict_iff [Inhabited O] {c : O} {a : Option Ptr} {n : Nat} {kw : Option O} {K : Res E S O → Prop} : DictAt W c a n kw s K ↔ Ev (vectorDictT_ W c a n kw) s K := by
  have go : ∀ (p : Option Ptr) (n : Nat) (m : Option O) (s : S), Asks (W.vec c p n m s) K (fun r s => CheckedAt W (some c) "" r s K) ↔ Ev (op (W.vec c p n m)) s (Go K fun r => check_ W (some c) "" r) := fun p n m s => Iff.trans (ev_op fun r s => check_iff) ev_bind.symm
  refine ev_fn (Iff.trans ?_ ev_bind) tp_iff
  cases kw with
  | none => exact go ..
  | some d => exact Iff.trans empty_iff (ev_if Iff.rfl (go ..) (unpack_go (k := fun x => op (W.vec c (some x.1) (nargs n + OFFSET) (some x.2))) fun p m s => go ..))
theorem ptr_iff [Inhabited O] {c t : O} {kw : Option O} {K : Res E S (Ret O E) → Prop} : PtrAt W c t kw s K ↔ Ev (vectorCallT_ W c t kw) s K := by
  have bare : Asks (W.vec c (some (W.itemsPtr t s)) (W.items t s).length none s) K (fun r s => K (.ok r, s)) ↔ Ev (withS fun s => op (W.vec c (some (W.itemsPtr t s)) (W.items t s).length none)) s K := ev_op1
  cases kw with
  | none => exact bare
  | some d => exact Iff.trans empty_iff (ev_if Iff.rfl bare (unpack_iff (k := fun x => op (W.vec c (some x.1) ((W.items t s).length + OFFSET) (some x.2)) >>= fun r => Ret.val <$> check_ W (some c) "" r) fun p m s => ev_op (k := fun r => Ret.val <$> check_ W (some c) "" r) (k' := fun r s => CheckedAt W (some c) "" r s (valK K)) fun r s => Iff.trans check_iff (ev_map (g := Ret.val) (K := K))))
theorem ev_failV {c m : String} {K : Res E S (Ret O E) → Prop} : Raises c m s (valK K) ↔ Ev (fail c m) s K := ev_run (K := K) (r := (.error (.new c m), s)) fun _ => rfl
theorem call_iff [Inhabited O] {c t : O} {kw : Option O} {K : Res E S (Ret O E) → Prop} : CallAt W c t kw s K ↔ Ev (callT_ W c t kw) s K := by
  refine ev_fn' ptr_iff (ev_bool ?_ ?_)
  · refine Iff.trans swap (ev_bool' (Iff.trans ?_ ev_try) ev_failV)
    rcases W.moduleName c s with ⟨e | n, s1⟩
    · exact ev_failV
    · refine Iff.trans ?_ ev_try
      dsimp only
      rcases W.optAttr c n s1 with ⟨e | _ | a, s2⟩
      · exact ev_failV
      · exact ev_failV
      · exact ev_bool' ev_failV ev_failV
  · refine Iff.trans slot_iff ?_
    refine Iff.trans ev_bind.symm (Iff.trans (exists_congr fun r => and_congr_right fun _ => ?_) ev_bind)
    rcases r with ⟨e | r, s⟩
    · exact Iff.rfl
    · exact ev_map
theorem null_iff {e : Option E} {K : Res E S O → Prop} : NullAt e s K ↔ Ev (nullError_ e) s K := by
  cases e with
  | none => exact Iff.trans ⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, nofun⟩⟩ ev_fail
  | some e => exact Iff.trans ⟨fun g => g.2 e rfl, fun g => ⟨nofun, fun _ h => by cases h; exact g⟩⟩ ev_throw
theorem array_iff {c : O} {l : List O} {K : Res E S O → Prop} : ArrayAt W c l s K ↔ Ev (make (W.newArr l) >>= fun a => vectorT_ W c (some ⟨a, 0⟩) l.length none) s K := made_iff fun a s => vec_iff
theorem format_iff {x : Option E} {c : Option O} {f : Option String} {va : List O} {K : Res E S O → Prop} : FormatAt W x c f va s K ↔ Ev (callVa_ W x c f va) s K := by
  cases c with
  | none => exact null_iff
  | some c =>
    refine ev_if Iff.rfl vec_iff (ev_op fun l s => ?_)
    have other : ∀ l : List O, (∀ x, l ≠ [x]) → (((∀ x, l = [x] → W.isTuple x s = true → VecAt W c (some (W.itemsPtr x s)) (W.items x s).length none s K) ∧ (¬(∃ x, l = [x] ∧ W.isTuple x s = true) → ArrayAt W c l s K)) ↔ ArrayAt W c l s K) :=
      fun l h => ⟨fun g => g.2 fun ⟨x, e, _⟩ => h x e, fun g => ⟨fun x e => absurd e (h x), fun _ => g⟩⟩
    match l with
    | [] => exact Iff.trans (other [] fun _ => nofun) array_iff
    | x :: y :: l => exact Iff.trans (other _ fun _ => nofun) array_iff
    | [x] =>
      refine Iff.trans ⟨fun g => ⟨g.1 x rfl, fun h => g.2 fun ⟨z, e, i⟩ => by cases e; rw [h] at i; cases i⟩, fun g => ⟨fun z e i => by cases e; exact g.1 i, fun h => g.2 (by cases i : W.isTuple x s; rfl; exact absurd ⟨x, rfl, i⟩ h)⟩⟩ (ev_bool' (b := W.isTuple x s) vec_iff array_iff)
theorem attr_iff {c : O} {f : Option String} {va : List O} {K : Res E S O → Prop} : AttrAt W c f va s K ↔ Ev (callmethod_ W c f va) s K := ev_bool ev_fail format_iff
theorem method_iff {N : Type} {get : O → N → Op E S O} {x : Option E} {o : Option O} {n : Option N} {f : Option String} {va : List O} {K : Res E S O → Prop} :
    MethodAt W get x o n f va s K ↔ Ev (match o, n with | some o, some n => do let c ← op (get o n); callmethod_ W c f va | _, _ => nullError_ x) s K := by
  cases o with
  | none => exact Iff.trans ⟨fun g => g.1 (.inl rfl), fun g => ⟨fun _ => g, nofun⟩⟩ null_iff
  | some o => cases n with
    | none => exact Iff.trans ⟨fun g => g.1 (.inr rfl), fun g => ⟨fun _ => g, fun _ _ _ => nofun⟩⟩ null_iff
    | some n => exact Iff.trans ⟨fun g => g.2 o n rfl rfl, fun g => ⟨fun h => (by rcases h with h | h <;> cases h), fun _ _ e e' => by cases e; cases e'; exact g⟩⟩ (ev_op fun c s => attr_iff)
theorem prepend_iff {c x : O} {a : Option Ptr} {n : Nat} {kw : Option O} {K : Res E S O → Prop} (h : 2 ^ 63 ≤ n → a ≠ none) : PrependAt W c x a n kw s K ↔ Ev (vectorPrepend_ W c x a n kw) s K := by
  by_cases f : 2 ^ 63 ≤ n
  · cases a with
    | none => exact absurd rfl (h f)
    | some p =>
      unfold vectorPrepend_; refine Iff.trans ?_ ev_withS; rw [if_pos (show OFFSET ≤ n from f)]
      refine Iff.trans ⟨fun g => g.1 p rfl f, fun g => ⟨fun _ e _ => by cases e; exact g, fun h => absurd h (Nat.not_lt.2 f)⟩⟩ (Iff.trans (Iff.trans vec_iff ?_) ev_step)
      refine Iff.trans (exists_congr fun r => and_congr_right fun _ => ?_) ev_attempt
      rcases r with ⟨e | r, s1⟩
      · exact Iff.trans ev_throw (ev_step (f := W.store (p.add (-1)) (W.load (p.add (-1)) s)) (k := fun _ => throwX e))
      · exact Iff.trans ev_pure (ev_step (f := W.store (p.add (-1)) (W.load (p.add (-1)) s)) (k := fun _ => pure r))
  · unfold vectorPrepend_; refine Iff.trans ?_ ev_withS; rw [if_neg (show ¬OFFSET ≤ n from f)]
    refine Iff.trans ⟨fun g => g.2 (Nat.not_le.1 f), fun g => ⟨fun _ _ h => absurd h f, fun _ => g⟩⟩ ?_
    exact ev_if Iff.rfl array_iff (made_iff fun a s => vec_iff)
theorem vacall_iff {e : Option E} {b c : Option O} {l : List O} {K : Res E S O → Prop} : ((c = none → NullAt e s K) ∧ ∀ x, c = some x → ArrayAt W x (b.toList ++ l) s K) ↔ Ev (vacall_ W e b c l) s K := by
  refine Iff.trans opt_two ?_
  cases c
  · exact null_iff
  · exact array_iff

theorem law : Law fns where
  nullError e s y := Iff.trans null_iff ev_gives
  check W c wh r s y := Iff.trans check_iff ev_gives
  slotResult t n a b := by cases a <;> cases b <;> simp [fns, slotResult_]
  notCallable W c s y := Iff.trans notCallable_iff ev_gives
  asDict W v n s y := Iff.trans (Iff.trans (by rfl) (ev_op1 (f := W.fromItems (W.items n s) v))) ev_gives
  makeTp W c a n k s y := Iff.trans tp_iff ev_gives
  function W c s := fn_iff
  callNoArgs W c s y := Iff.trans vec_iff ev_gives
  unpackDict W a n d s y := by
    refine Iff.trans (unpack_iff (k := pure) fun p m s => ev_pure) (Iff.trans ?_ ev_gives)
    refine Iff.trans ev_bind.symm (exists_congr fun r => and_congr_right fun _ => ?_)
    rcases r with ⟨e | r, s⟩
    · exact Iff.rfl
    · exact ev_pure.symm
  vectorDictT W c a n k s y := Iff.trans dict_iff ev_gives
  vectorDict W c a n k s y := Iff.trans dict_iff ev_gives
  vectorCallT W c t k s y := Iff.trans ptr_iff ev_gives
  vectorCall W c t k s y := by
    refine Iff.trans ?_ ev_gives
    unfold fns vectorCall_; dsimp only; refine Iff.trans ?_ ev_withS
    cases o : W.hasOffset c s
    · exact Iff.trans ⟨fun g => g.2 fun h => (nomatch h.1), fun g => ⟨fun h => (nomatch h.1), fun _ => g⟩⟩ ev_fail
    · cases p : W.hasPtr c s
      · exact Iff.trans ⟨fun g => g.2 fun h => (nomatch h.2), fun g => ⟨fun h => (nomatch h.2), fun _ => g⟩⟩ ev_fail
      · exact Iff.trans ⟨fun g => g.1 ⟨rfl, rfl⟩, fun g => ⟨fun _ => g, fun h => absurd ⟨rfl, rfl⟩ h⟩⟩ ptr_iff
  vectorcall W c a n k s y := Iff.trans vec_iff ev_gives
  callT W c t k s y := Iff.trans call_iff ev_gives
  call W c t k s y := Iff.trans call_iff ev_gives
  cfunctionCall W c t k s y := Iff.trans call_iff ev_gives
  callOneArg W c x s y := Iff.trans (made_iff fun a s => vec_iff) ev_gives
  functionVector W f a n k s y := Iff.trans (ev_bool' ev_op1 ev_op1) ev_gives
  callWithKw W c a k s y := by
    refine Iff.trans (ev_if ?_ ev_fail (ev_if ?_ ev_fail ?_)) ev_gives
    · cases a <;> simp
    · cases k <;> simp
    · refine Iff.trans opt_two ?_
      cases a
      · exact Iff.trans dict_iff ev_map
      · exact call_iff
  callObject W c a s y := by
    refine Iff.trans opt_two (Iff.trans ?_ ev_gives)
    cases a
    · exact Iff.trans vec_iff ev_map
    · exact ev_bool ev_fail call_iff
  callPrepend W c x t k s y := Iff.trans (made_iff fun a s => dict_iff) ev_gives
  callVa W e c f l s y _ := Iff.trans format_iff ev_gives
  callFunction W e c f l s y _ := Iff.trans format_iff ev_gives
  evalFunction W e c f l s y _ := Iff.trans format_iff ev_gives
  functionSizeT W e c f l s y _ := Iff.trans format_iff ev_gives
  callmethod W c f l s y := Iff.trans attr_iff ev_gives
  callMethod W e o n f l s y _ := by
    refine Iff.trans (method_iff (get := W.attrString)) (Iff.trans (iff_of_eq ?_) ev_gives)
    cases o <;> cases n <;> rfl
  evalMethod W e o n f l s y _ := by
    refine Iff.trans (method_iff (get := W.attrString)) (Iff.trans (iff_of_eq ?_) ev_gives)
    cases o <;> cases n <;> rfl
  methodSizeT W e o n f l s y _ := by
    refine Iff.trans (method_iff (get := W.attrString)) (Iff.trans (iff_of_eq ?_) ev_gives)
    cases o <;> cases n <;> rfl
  callMethodO W e o n f l s y _ := by
    refine Iff.trans (method_iff (get := W.attr)) (Iff.trans (iff_of_eq ?_) ev_gives)
    cases o <;> cases n <;> rfl
  callMethodId W e o n f l s y _ := by
    refine Iff.trans (method_iff (get := W.attrId)) (Iff.trans (iff_of_eq ?_) ev_gives)
    cases o <;> cases n <;> rfl
  callMethodFormat W c f l s y := Iff.trans attr_iff ev_gives
  vacall W e b c l s y _ := Iff.trans vacall_iff ev_gives
  vectorPrepend W c x a n k s y h := Iff.trans (prepend_iff h) ev_gives
  vectorMethod W n a k m s y h := by
    refine Iff.trans (ev_op (k := fun r => match r.1 with
      | none => vectorT_ W r.2 (some (a.add 1)) (k - 1) m
      | some o => if o = W.load a s then vectorT_ W r.2 (some a) (nargs k) m else vectorPrepend_ W r.2 o (some (a.add 1)) (k - 1) m) fun r s1 => ?_) ev_gives
    rcases r with ⟨_ | o, c⟩
    · exact Iff.trans ⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, nofun, nofun⟩⟩ vec_iff
    · by_cases e : o = W.load a s
      · subst e; dsimp only; rw [if_pos rfl]
        exact Iff.trans ⟨fun g => g.2.1 rfl, fun g => ⟨nofun, fun _ => g, fun _ e ne => absurd (Option.some.inj e).symm ne⟩⟩ vec_iff
      · dsimp only; rw [if_neg e]
        exact Iff.trans ⟨fun g => g.2.2 o rfl e, fun g => ⟨nofun, fun h => absurd (Option.some.inj h) e, fun _ h _ => by cases h; exact g⟩⟩ (prepend_iff fun _ => nofun)
  methodObjArgs W e o n l s y _ := by
    refine Iff.trans ?_ ev_gives
    cases o with
    | none => exact Iff.trans ⟨fun g => g.1 (.inl rfl), fun g => ⟨fun _ => g, nofun⟩⟩ null_iff
    | some o => cases n with
      | none => exact Iff.trans ⟨fun g => g.1 (.inr rfl), fun g => ⟨fun _ => g, fun _ _ _ => nofun⟩⟩ null_iff
      | some n => exact Iff.trans ⟨fun g => g.2 o n rfl rfl, fun g => ⟨fun h => (by rcases h with h | h <;> cases h), fun _ _ e e' => by cases e; cases e'; exact g⟩⟩ (ev_op fun r s => array_iff)
  functionObjArgs W e c l s y _ := Iff.trans (vacall_iff (b := none) (l := l)) ev_gives
end PyLean.CoreLibs.Cll
