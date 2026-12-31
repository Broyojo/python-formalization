import PyLean.CoreLibs.Exs.Laws

/-! Each of these functions of Python/errors.c gives what its law says. -/

namespace PyLean.CoreLibs.Exs

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt
open PyLean.CoreLibs.Gal (Made Rec md ml fix rec_iff Grow)
open PyLean.CoreLibs.Cvar (step bind_last)
open PyLean.CoreLibs.Wkr (bb sb wb w1 pb mb s1 opt_none opt_some)
open PyLean.CoreLibs.Uni (bf bf' ifc ifd)
open PyLean.CoreLibs.Tva (ok last)
open PyLean.CoreLibs.Osv (u8 eqn)

section
variable {O S α β : Type} {W : World O S} {s : St O S} {y : R O S β}
theorem call_iff {f : Fx O S α} {k : Option α → P O S β} {N : St O S → Prop} {K : α → St O S → Prop} (h1 : ∀ s, N s ↔ Gives (k none) s y) (h2 : ∀ a s, K a s ↔ Gives (k (some a)) s y) :
    Call (f s) N K ↔ Gives (call_ f >>= k) s y := by
  unfold call_; refine mb ?_
  rcases f s with ⟨e | a, s'⟩
  · exact h1 _
  · exact h2 _ _
theorem call_last {f : Fx O S α} {y : R O S (Option α)} : Call (f s) (fun s => y = (.ok none, s)) (fun a s => y = (.ok (some a), s)) ↔ Gives (call_ f) s y := last (call_iff (fun _ => ok) fun _ _ => ok)
theorem beh {m : P O S α} {k : α → P O S β} {A : R O S α → Prop} {K : α → St O S → Prop} (h1 : ∀ r, A r ↔ Gives m s r) (h2 : ∀ a s, K a s ↔ Gives (k a) s y) : Behind A y K ↔ Gives (m >>= k) s y := by
  rw [gives_bind]; refine exists_congr fun r => and_congr (h1 r) ?_
  rcases r with ⟨e | a, s⟩
  · exact Iff.rfl
  · exact h2 a s
theorem unit_last {m : P O S Unit} {y : R O S Unit} {A : Prop} (h : A ↔ Gives m s y) : A ↔ Gives (m >>= fun _ => pure ()) s y := h.trans (bind_last (m := m)).symm

variable {p : O × Option O → P O S Unit} {Q : O × Option O → St O S → R O S Unit → Prop}
theorem set_iff {e : Option O} {y : R O S Unit} : y = (.ok (), s.set e) ↔ Gives (setRaised_ W e) s y := s1 (f := fun s : St O S => s.set e)
theorem format_iff (h : ∀ a s y, Q a s y ↔ Gives (p a) s y) {exc : O} {f : List (Pc O)} {y : R O S Unit} : FormatAt W Q exc f s y ↔ Gives (formatB W p exc f) s y :=
  sb (call_iff (fun _ => ok) fun _ _ => h _ _ _)
theorem put_iff {v : O} {b : Option O} {y : R O S Unit} : PutAt W v b s y ↔ Gives (putB W v b) s y := opt_iff set_iff fun _ => call_iff (fun _ => ok) fun _ _ => set_iff
theorem note_iff {exc : O} {val : Option O} {y : R O S (Option O)} : NoteAt W exc val s y ↔ Gives (note_ W exc val) s y := by
  unfold NoteAt note_
  refine bb (call_iff (fun s => bb (sb (call_iff (fun s => w1' (sb call_last)) fun a s => w1' call_last))) fun a s => pb (w1' call_last))
where w1' {f : St O S → P O S (Option O)} {s : St O S} {y : R O S (Option O)} {A : Prop} (h : A ↔ Gives (f s) s y) : A ↔ Gives (withS f) s y := w1 h
variable [DecidableEq O]
theorem called {t : O} {v : Option O} {k : Option O → P O S β} {A : (Except O O × St O S) → Prop} (h : ∀ f : Fx O S O, A (f s) ↔ Gives (call_ f >>= k) s y) : (∀ r, Called W t v s r → A r) ↔
    Gives ((match v with
      | none => call_ (W.callNoArgs t)
      | some x => if x = W.none then call_ (W.callNoArgs t) else if W.isTuple x s = true then call_ (W.callTuple t x) else call_ (W.callOne t x) : P O S (Option O)) >>= k) s y := by
  cases v with
  | none => exact ⟨fun g => (h _).1 (g _ ⟨fun _ => rfl, nofun⟩), fun g r c => by rw [c.1 (.inl rfl)]; exact (h _).2 g⟩
  | some x =>
    dsimp only
    by_cases e : x = W.none
    · rw [if_pos e]; exact ⟨fun g => (h _).1 (g _ ⟨fun _ => rfl, fun _ a b => by cases a; exact absurd e b⟩), fun g r c => by rw [c.1 (.inr (by rw [e]))]; exact (h _).2 g⟩
    · rw [if_neg e]
      have n : ¬(some x = none ∨ some x = some W.none) := by simp [e]
      cases i : W.isTuple x s with
      | true => rw [if_pos rfl]; exact ⟨fun g => (h _).1 (g _ ⟨fun a => absurd a n, fun _ a _ => by cases a; exact ⟨fun _ => rfl, fun b => by rw [i] at b; cases b⟩⟩), fun g r c => by rw [(c.2 x rfl e).1 i]; exact (h _).2 g⟩
      | false => rw [if_neg (by decide)]; exact ⟨fun g => (h _).1 (g _ ⟨fun a => absurd a n, fun _ a _ => by cases a; exact ⟨fun b => (by rw [i] at b; cases b), fun _ => rfl⟩⟩), fun g r c => by rw [(c.2 x rfl e).2 i]; exact (h _).2 g⟩
theorem create_iff (h : ∀ a s y, Q a s y ↔ Gives (p a) s y) {t : O} {v : Option O} {y : R O S (Option O)} : CreateAt W Q t v s y ↔ Gives (createB W p t v) s y :=
  w1 (called fun f => call_iff (fun _ => ok) fun e s => w1 (bf_ ok (beh (fun _ => format_iff h) fun _ _ => ok)))
where bf_ {c : Bool} {s : St O S} {y : R O S (Option O)} {A B : Prop} {p q : P O S (Option O)} (h1 : A ↔ Gives p s y) (h2 : B ↔ Gives q s y) : ((c = true → A) ∧ (c = false → B)) ↔ Gives (if c = true then p else q) s y := bf h1 h2
theorem restore_iff (h : ∀ a s y, Q a s y ↔ Gives (p a) s y) {t v b : Option O} {y : R O S Unit} : RestoreAt W Q t v b s y ↔ Gives (restoreB W p t v b) s y := by
  unfold RestoreAt restoreB
  refine opt_iff set_iff fun t => w1 ?_
  have e2 {y} : Behind (CreateAt W Q t v s) y (fun r s => Opt r (y = (.ok (), s)) fun e => PutAt W e b s y) ↔ Gives (createB W p t v >>= fun r => match r with | none => pure () | some e => putB W e b) s y :=
    beh (fun _ => create_iff h) fun _ _ => opt_iff ok fun _ => put_iff
  cases v with
  | none => rw [if_neg (by simp)]; exact ⟨fun g => e2.1 (g.2 nofun), fun g => ⟨nofun, fun _ => e2.2 g⟩⟩
  | some x =>
    by_cases c : W.typeOf x s = t
    · rw [if_pos (by simp [c])]; exact ⟨fun g => put_iff.1 (g.1 x rfl c), fun g => ⟨fun _ a _ => by cases a; exact put_iff.2 g, fun n => absurd c (n x rfl)⟩⟩
    · rw [if_neg (by simp [c])]; exact ⟨fun g => e2.1 (g.2 fun _ a => by cases a; exact c), fun g => ⟨fun _ a z => by cases a; exact absurd z c, fun _ => e2.2 g⟩⟩

/-! ### The loop over the contexts -/
omit [DecidableEq O] in
theorem topmost_go : ∀ {t : Option O} {l : List (Option O)} {i : Nat} {e : Option O}, ((t :: l)[i]? = some e ∧ (∀ j < i, (t :: l)[j]? = some none) ∧ (e = none → i = l.length)) ↔ topmost_.go t l = (i, e)
  | some x, l, i, e => by
    rw [show topmost_.go (some x) l = (0, some x) by unfold topmost_.go; cases l <;> rfl]
    constructor
    · rintro ⟨a, b, _⟩
      cases i with
      | zero => cases a; rfl
      | succ i => cases b 0 (by omega)
    · intro h; cases h; exact ⟨rfl, nofun, nofun⟩
  | none, [], i, e => by
    constructor
    · rintro ⟨a, b, _⟩
      cases i with
      | zero => cases a; rfl
      | succ i => cases a
    · intro h; cases h; exact ⟨rfl, nofun, fun _ => rfl⟩
  | none, x :: l, i, e => by
    rw [show topmost_.go none (x :: l) = ((topmost_.go x l).1 + 1, (topmost_.go x l).2) from rfl]
    have ih := @topmost_go x l
    constructor
    · rintro ⟨a, b, c⟩
      cases i with
      | zero => cases a; cases c rfl
      | succ i =>
        have := ih.1 ⟨by simpa using a, fun j h => by have := b (j + 1) (by omega); simpa using this, fun h => by have := c h; simp at this; omega⟩
        rw [this]
    · intro h
      obtain ⟨a, b, c⟩ := ih.2 (Prod.eta (topmost_.go x l)).symm
      cases h
      refine ⟨by simpa using a, fun j h => ?_, fun h => by have := c h; simp; omega⟩
      cases j with
      | zero => rfl
      | succ j => have := b j (by omega); simpa using this
omit [DecidableEq O] in
theorem top_iff {i : Nat} {e : Option O} : TopAt s i e ↔ topmost_ W s = (i, e) := topmost_go
theorem tops {A : Nat → Option O → Prop} : (∀ i e, TopAt s i e → A i e) ↔ A (topmost_ W s).1 (topmost_ W s).2 :=
  ⟨fun h => h _ _ (top_iff.2 (Prod.eta _).symm), fun h i e t => by have := top_iff (W := W).1 t; rw [this] at h; exact h⟩

theorem up_none {ctx : O → Option O} {c : O} {n : Nat} (h : up ctx c n = none) : ∀ {m}, n ≤ m → up ctx c m = none
  | 0, l => by cases l; exact h
  | m + 1, l => by
    rcases Nat.lt_or_ge m n with g | g
    · rw [show m + 1 = n by omega]; exact h
    · show (up ctx c m).bind ctx = none; rw [up_none h g]; rfl
theorem up_add {ctx : O → Option O} {c : O} {i j : Nat} (h : up ctx c i = up ctx c j) : ∀ n, up ctx c (i + n) = up ctx c (j + n)
  | 0 => h
  | n + 1 => congrArg (·.bind ctx) (up_add h n)
/-- In a chain that comes back, the two walkers of the loop meet. -/
theorem meet {ctx : O → Option O} {c : O} {i j : Nat} (l : i < j) (h : up ctx c i = up ctx c j) : ∃ k, up ctx c (k + 1) = up ctx c (k / 2) := by
  have per : ∀ q n, up ctx c (i + n) = up ctx c (i + n + (j - i) * q) := by
    intro q; induction q with
    | zero => intro n; rfl
    | succ q ih =>
      intro n; rw [ih n, show i + n + (j - i) * q = i + (n + (j - i) * q) by omega, up_add h, Nat.mul_succ]
      congr 1; omega
  have hp : i + 1 ≤ (j - i) * (i + 1) := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨2 * ((j - i) * (i + 1) - 1), ?_⟩
  have := per (i + 1) ((j - i) * (i + 1) - 1 - i)
  rw [show 2 * ((j - i) * (i + 1) - 1) / 2 = i + ((j - i) * (i + 1) - 1 - i) by omega, this]
  congr 1; omega
/-- The walkers before turn k -/
def At (ctx : O → Option O) (v c : O) (k : Nat) (a : O × O × Bool) : Prop := up ctx c k = some a.1 ∧ up ctx c (k / 2) = some a.2.1 ∧ a.2.2 = decide (k % 2 = 1) ∧ ∀ m < k, up ctx c (m + 1) ≠ some v
def turn (v : O) (a : O × O × Bool) : P O S ((O × O × Bool) ⊕ Unit) := withS fun s => match s.ctx a.1 with
  | none => return .inr ()
  | some x => if x = v then do step (setCtx a.1 none); return .inr ()
    else if x = a.2.1 then return .inr ()
    else if a.2.2 = true then (match s.ctx a.2.1 with | none => crash | some y => return .inl (x, y, false)) else return .inl (x, a.2.1, true)
theorem loop_run {σ : Type} {f : σ → P O S (σ ⊕ α)} {a : σ} {n : Nat} {s : St O S} : (loop f a).run (n + 1) s = bindR ((f a).run n s) (fun r s => match r with | .inl b => (loop f b).run n s | .inr v => some (.ok v, s)) := by
  show loopR f (n + 1) a s = _; rw [loopR]; rfl
/-- What a turn gives: the end, or the walkers of the next turn -/
theorem turn_run {v c : O} {k : Nat} {a : O × O × Bool} (h : At s.ctx v c k a) : (∃ s', CutTo v c s s' ∧ ∀ n, (turn v a).run n s = some (.ok (.inr ()), s')) ∨
    (up s.ctx c (k + 1) ≠ none ∧ up s.ctx c (k + 1) ≠ some v ∧ up s.ctx c (k + 1) ≠ up s.ctx c (k / 2) ∧ ∃ b, At s.ctx v c (k + 1) b ∧ ∀ n, (turn v a).run n s = some (.ok (.inl b), s)) := by
  obtain ⟨o, q, t⟩ := a
  obtain ⟨h1, h2, h3, h4⟩ := h
  dsimp only at h1 h2 h3
  have hk : up s.ctx c (k + 1) = s.ctx o := by show (up s.ctx c k).bind s.ctx = _; rw [h1]; rfl
  have hq : up s.ctx c (k / 2 + 1) = s.ctx q := by show (up s.ctx c (k / 2)).bind s.ctx = _; rw [h2]; rfl
  cases hx : s.ctx o with
  | none =>
    refine .inl ⟨s, .inr ⟨fun m => ?_, ⟨k, k + 1, by omega, .inl (by rw [hk, hx])⟩, rfl⟩, fun n => ?_⟩
    · rcases Nat.lt_or_ge m k with g | g
      · exact h4 m g
      · rw [up_none (by rw [hk, hx]) (by omega : k + 1 ≤ m + 1)]; nofun
    · show (match s.ctx o with | none => _ | some _ => _ : P O S _).run n s = _; rw [hx]; rfl
  | some x =>
    by_cases e : x = v
    · refine .inl ⟨_, .inl ⟨k, o, h1, by rw [hx, e], h4, rfl⟩, fun n => ?_⟩
      show (match s.ctx o with | none => _ | some _ => _ : P O S _).run n s = _; rw [hx]; dsimp only; rw [if_pos e]; rfl
    · by_cases f : x = q
      · refine .inl ⟨s, .inr ⟨fun m => ?_, ⟨k / 2, k + 1, by omega, .inr (by rw [h2, hk, hx, f])⟩, rfl⟩, fun n => ?_⟩
        · -- everything behind k + 1 was seen before
          have per : up s.ctx c (k / 2) = up s.ctx c (k + 1) := by rw [h2, hk, hx, f]
          have all : ∀ m, ∃ m' ≤ k, up s.ctx c m = up s.ctx c m' := by
            intro m; induction m with
            | zero => exact ⟨0, by omega, rfl⟩
            | succ m ih =>
              obtain ⟨m', l, e'⟩ := ih
              have e'' : up s.ctx c (m + 1) = up s.ctx c (m' + 1) := congrArg (·.bind s.ctx) e'
              rcases Nat.lt_or_ge m' k with g | g
              · exact ⟨m' + 1, by omega, e''⟩
              · exact ⟨k / 2, by omega, by rw [e'', show m' = k by omega, ← per]⟩
          obtain ⟨m', l, e'⟩ := all m
          have e'' : up s.ctx c (m + 1) = up s.ctx c (m' + 1) := congrArg (·.bind s.ctx) e'
          rw [e'']
          rcases Nat.lt_or_ge m' k with g | g
          · exact h4 m' g
          · rw [show m' = k by omega, hk, hx]; simpa using e
        · show (match s.ctx o with | none => _ | some _ => _ : P O S _).run n s = _; rw [hx]; dsimp only; rw [if_neg e, if_pos f]; rfl
      · refine .inr ⟨by rw [hk, hx]; nofun, by rw [hk, hx]; simpa using e, by rw [hk, hx, h2]; simpa using f, ?_⟩
        have h4' : ∀ m < k + 1, up s.ctx c (m + 1) ≠ some v := fun m l => by
          rcases Nat.lt_or_ge m k with g | g
          · exact h4 m g
          · rw [show m = k by omega, hk, hx]; simpa using e
        rcases Nat.mod_two_eq_zero_or_one k with p | p
        · have t0 : t = false := by rw [h3]; simp [p]
          subst t0
          refine ⟨(x, q, true), ⟨by rw [hk, hx], by rw [show (k + 1) / 2 = k / 2 by omega]; exact h2, by simp; omega, h4'⟩, fun n => ?_⟩
          show (match s.ctx o with | none => _ | some _ => _ : P O S _).run n s = _; rw [hx]; dsimp only; rw [if_neg e, if_neg f]; rfl
        · have t1 : t = true := by rw [h3]; simp [p]
          subst t1
          cases hy : s.ctx q with
          | none =>
            have := up_none (ctx := s.ctx) (c := c) (by rw [hq, hy]) (by omega : k / 2 + 1 ≤ k + 1)
            rw [hk, hx] at this; cases this
          | some z =>
            refine ⟨(x, z, false), ⟨by rw [hk, hx], by rw [show (k + 1) / 2 = k / 2 + 1 by omega, hq, hy], by simp; omega, h4'⟩, fun n => ?_⟩
            show (match s.ctx o with | none => _ | some _ => _ : P O S _).run n s = _; rw [hx]; dsimp only; rw [if_neg e, if_neg f, if_pos rfl]; show (match s.ctx q with | none => _ | some _ => _ : P O S _).run n s = _; rw [hy]; rfl
theorem cut_one {v c : O} {s1 s2 : St O S} (h : CutTo v c s s1) (g : CutTo v c s s2) : s1 = s2 := by
  rcases h with ⟨n, o, a, b, d, rfl⟩ | ⟨a, _, rfl⟩ <;> rcases g with ⟨n', o', a', b', d', rfl⟩ | ⟨a', _, rfl⟩
  · have e : n = n' := by
      have z : up s.ctx c (n + 1) = some v := by show (up s.ctx c n).bind s.ctx = _; rw [a]; exact b
      have z' : up s.ctx c (n' + 1) = some v := by show (up s.ctx c n').bind s.ctx = _; rw [a']; exact b'
      rcases Nat.lt_trichotomy n n' with l | l | l
      · exact absurd z (d' n l)
      · exact l
      · exact absurd z' (d n' l)
    subst e; rw [a] at a'; cases a'; rfl
  · exact absurd (by show (up _ c n).bind _ = _; rw [a]; exact b) (a' n)
  · exact absurd (by show (up _ c n').bind _ = _; rw [a']; exact b') (a n')
  · rfl
theorem cut_fwd {v c : O} : ∀ {n k a y}, At s.ctx v c k a → (loop (turn v) a).run n s = some y → ∃ s', CutTo v c s s' ∧ y = (.ok (), s') := by
  intro n; induction n with
  | zero => intro k a y _ e; cases e
  | succ n ih =>
    intro k a y h e
    rw [loop_run] at e
    rcases turn_run h with ⟨s', a1, a2⟩ | ⟨_, _, _, b, a1, a2⟩
    · rw [a2] at e; exact ⟨s', a1, (Option.some.inj e).symm⟩
    · rw [a2] at e; exact ih a1 e
theorem cut_bwd {v c : O} (h : ∃ k, up s.ctx c (k + 1) = none ∨ up s.ctx c (k + 1) = some v ∨ up s.ctx c (k + 1) = up s.ctx c (k / 2)) : ∃ y, Gives (loop (turn v) (c, c, false)) s y := by
  obtain ⟨K, hK⟩ := h
  have : ∀ d k a, k + d = K → At s.ctx v c k a → ∃ y, Gives (loop (turn v) a) s y := by
    intro d; induction d with
    | zero =>
      intro k a e i
      rcases turn_run i with ⟨s', a1, a2⟩ | ⟨n1, n2, n3, _⟩
      · refine ⟨(.ok (), s'), 1, ?_⟩
        rw [loop_run, a2]; rfl
      · rw [show K = k by omega] at hK; rcases hK with g | g | g
        · exact absurd g n1
        · exact absurd g n2
        · exact absurd g n3
    | succ d ih =>
      intro k a e i
      rcases turn_run i with ⟨s', a1, a2⟩ | ⟨_, _, _, b, a1, a2⟩
      · refine ⟨(.ok (), s'), 1, ?_⟩
        rw [loop_run, a2]; rfl
      · obtain ⟨y, n, g⟩ := ih (k + 1) b (by omega) a1
        refine ⟨y, n + 1, ?_⟩
        rw [loop_run, a2]; exact g
  exact this K 0 _ (by omega) ⟨rfl, rfl, rfl, nofun⟩
theorem cut_gives {v c : O} {y : R O S Unit} : (∃ s', CutTo v c s s' ∧ y = (.ok (), s')) ↔ Gives (cut_ v c) s y := by
  have start : At s.ctx v c 0 (c, c, false) := ⟨rfl, rfl, rfl, nofun⟩
  constructor
  · rintro ⟨s', h, rfl⟩
    obtain ⟨y, n, g⟩ := cut_bwd (s := s) (v := v) (c := c) (by
      rcases h with ⟨n, o, a, b, _⟩ | ⟨_, ⟨i, j, l, e | e⟩, _⟩
      · exact ⟨n, .inr (.inl (by show (up s.ctx c n).bind s.ctx = _; rw [a]; exact b))⟩
      · exact ⟨j - 1, .inl (by rw [show j - 1 + 1 = j by omega]; exact e)⟩
      · obtain ⟨k, e⟩ := meet l e; exact ⟨k, .inr (.inr e)⟩)
    obtain ⟨s2, a, rfl⟩ := cut_fwd start g
    rw [cut_one h a]; exact ⟨n, g⟩
  · rintro ⟨n, g⟩; exact cut_fwd start g
theorem cut_iff {v c : O} {k : Unit → P O S β} {K : St O S → Prop} (h : ∀ s, K s ↔ Gives (k ()) s y) : (∃ s', CutTo v c s s' ∧ K s') ↔ Gives (cut_ v c >>= k) s y := by
  rw [gives_bind]; constructor
  · rintro ⟨s', a, b⟩; exact ⟨(.ok (), s'), (cut_gives).1 ⟨s', a, rfl⟩, (h s').1 b⟩
  · rintro ⟨r, a, b⟩; obtain ⟨s', c, rfl⟩ := (cut_gives).2 a; exact ⟨s', c, (h s').2 b⟩

/-! ### Setting an exception -/
theorem opt_e {o : Option α} {A : Prop} {B : α → Prop} {p : P O S β} {q : α → P O S β} (h1 : A ↔ Gives p s y) (h2 : ∀ a, B a ↔ Gives (q a) s y) : Opt o A B ↔ Gives (match o with | some a => q a | none => p) s y := PyLean.CoreLibs.Osv.opt_n h1 h2
theorem tb_iff {v : O} {A : Option O → Prop} : (∀ b, (W.isExc v s = true → b = W.tb v s) → (W.isExc v s = false → b = none) → A b) ↔ A (if W.isExc v s = true then W.tb v s else none) := by
  cases h : W.isExc v s with
  | true => exact ⟨fun g => g _ (fun _ => rfl) nofun, fun g b e _ => by rw [e rfl]; exact g⟩
  | false => exact ⟨fun g => g _ nofun (fun _ => rfl), fun g b _ e => by rw [e rfl]; exact g⟩
theorem finish_iff (h : ∀ a s y, Q a s y ↔ Gives (p a) s y) {v : O} {y : R O S Unit} : FinishAt W v s y ↔ Gives (finishB W p v) s y := by
  have put {s : St O S} : (∀ b, (W.isExc v s = true → b = W.tb v s) → (W.isExc v s = false → b = none) → PutAt W v b s y) ↔
      Gives (withS fun s => restoreB W p (some (W.typeOf v s)) (some v) (if W.isExc v s = true then W.tb v s else none)) s y :=
    tb_iff.trans (w1 (put_iff.trans (by unfold restoreB; exact w1 (by rw [if_pos (show Option.map (fun x => W.typeOf x s) (some v) = some (W.typeOf v s) from rfl)]))))
  unfold FinishAt finishB; dsimp only
  refine (tops (W := W)).trans (wb ?_)
  rcases (topmost_ W s).2 with _ | c
  · exact ⟨fun g => pb put |>.1 (g.1 (.inl rfl)), fun g => ⟨fun _ => (pb put).2 g, nofun⟩⟩
  · dsimp only
    by_cases e : c = W.none
    · rw [if_pos e]; exact ⟨fun g => pb put |>.1 (g.1 (.inr (.inl (by rw [e])))), fun g => ⟨fun _ => (pb put).2 g, fun _ a b => by cases a; exact absurd e b⟩⟩
    · rw [if_neg e]
      by_cases f : c = v
      · rw [if_pos f]; exact ⟨fun g => pb put |>.1 (g.1 (.inr (.inr (by rw [f])))), fun g => ⟨fun _ => (pb put).2 g, fun _ a _ b => by cases a; exact absurd f b⟩⟩
      · rw [if_neg f]
        have key := bb (k := fun _ => withS fun s => restoreB W p (some (W.typeOf v s)) (some v) (if W.isExc v s = true then W.tb v s else none)) (f := fun _ => step (setCtx v (some c))) (cut_iff (v := v) (c := c) (s := s) fun s => sb (put (s := setCtx v (some c) s)))
        exact ⟨fun g => key.1 (g.2 c rfl e f), fun g => ⟨fun q => by rcases q with q | q | q; cases q; exact absurd (Option.some.inj q) e; exact absurd (Option.some.inj q) f, fun _ a _ _ => by cases a; exact key.2 g⟩⟩
/-- The part of SetAt that makes the exception -/
def MakeAt (W : World O S) (Q : O × Option O → St O S → R O S Unit → Prop) (exc : O) (val : Option O) (y : R O S Unit) (s : St O S) : Prop :=
  Behind (CreateAt W Q exc val (s.set none)) y fun r s => Opt r
      (Behind (NoteAt W exc val (s.set none)) y fun n s' => Opt n (y = (.ok (), s'.set s.cur)) fun n => Opt s.cur (y = (.error (.new "CRASH" "NULL"), s')) fun e =>
        Call (W.addNote e n s') (fun s => y = (.ok (), s.set (some e))) fun _ s => y = (.ok (), s.set (some e)))
      fun v => FinishAt W v s y
theorem setB_iff (h : ∀ a s y, Q a s y ↔ Gives (p a) s y) {a : O × Option O} {y : R O S Unit} : SetAt W Q a s y ↔ Gives (setObjectB W p a) s y := by
  obtain ⟨exc, val⟩ := a
  unfold SetAt setObjectB
  refine w1 (bf' (format_iff h) ?_)
  have mk {s : St O S} : MakeAt W Q exc val y s ↔ Gives (setRaised_ W none >>= fun _ => createB W p exc val >>= fun r => match r with
        | some v => finishB W p v
        | none => getRaised_ W >>= fun e => note_ W exc val >>= fun n => match n with
          | none => setRaised_ W e
          | some n => match e with
            | none => crash
            | some x => call_ (W.addNote x n) >>= fun _ => setRaised_ W e) s y :=
    sb (beh (fun _ => create_iff h) fun r s => opt_e (mb (beh (fun _ => note_iff) fun n s' => opt_iff set_iff fun n => by
      cases hc : s.cur with
      | none => exact (opt_none rfl).trans gives_fail
      | some e => exact (opt_some rfl).trans (call_iff (fun _ => set_iff) fun _ _ => set_iff))) fun v => finish_iff h)
  cases val with
  | none => exact ⟨fun g => pb mk |>.1 (g.2 nofun), fun g => ⟨nofun, fun _ => (pb mk).2 g⟩⟩
  | some v =>
    dsimp only
    cases i : W.isExc v s with
    | false => rw [if_neg (by decide)]; exact ⟨fun g => pb mk |>.1 (g.2 fun _ a => by cases a; exact i), fun g => ⟨fun _ a b => (by cases a; rw [i] at b; cases b), fun _ => (pb mk).2 g⟩⟩
    | true =>
      rw [if_pos rfl]
      have key : (Call (W.isSubclass (W.typeOf v s) exc s) (fun s => y = (.ok (), s)) fun b s => (b = true → FinishAt W v s y) ∧ (b = false → MakeAt W Q exc (some v) y s)) ↔ _ :=
        call_iff (f := W.isSubclass (W.typeOf v s) exc) (K := fun b s => (b = true → FinishAt W v s y) ∧ (b = false → MakeAt W Q exc (some v) y s)) (k := fun sub => match sub, some v with
          | none, _ => pure ()
          | some true, some v => finishB W p v
          | _, _ => _) (fun _ => ok) fun b s => by
          cases b with
          | true => exact ⟨fun g => (finish_iff h).1 (g.1 rfl), fun g => ⟨fun _ => (finish_iff h).2 g, nofun⟩⟩
          | false => exact ⟨fun g => (mk (s := s)).1 (g.2 rfl), fun g => ⟨nofun, fun _ => (mk (s := s)).2 g⟩⟩
      exact ⟨fun g => key.1 (g.1 v rfl i), fun g => ⟨fun _ a _ => by cases a; exact key.2 g, fun n => by have := n v rfl; rw [i] at this; cases this⟩⟩
theorem set_law {exc : O} {val : Option O} {y : R O S Unit} : SetObj W exc val s y ↔ Gives (setObject_ W exc val) s y :=
  rec_iff (P := SetAt W) (B := setObjectB W) (g := setObject_grow W) fun _ _ h _ _ _ => setB_iff h
theorem so_iff (a : O × Option O) (s : St O S) (y : R O S Unit) : Rec (SetAt W) a s y ↔ Gives (so W a) s y := set_law (exc := a.1) (val := a.2)
theorem text_iff {exc : O} {f : Fx O S O} {y : R O S Unit} : TextAt W exc (f s) y ↔ Gives (call_ f >>= fun r => match r with | none => pure () | some v => setObject_ W exc (some v)) s y :=
  call_iff (fun _ => ok) fun _ _ => set_law
theorem setString_iff {exc : O} {t : List Nat} {y : R O S Unit} : TextAt W exc (W.fromString t s) y ↔ Gives (setString_ W exc t) s y := text_iff
theorem formatB_iff {exc : O} {f : List (Pc O)} {y : R O S Unit} : TextAt W exc (W.fmt f (s.set none)) y ↔ Gives (formatB W (so W) exc f) s y := sb text_iff

/-! ### The comparison -/
theorem any_iff {T : O → St O S → R O S Bool → Prop} {q : O → P O S Bool} (h : ∀ x s y, T x s y ↔ Gives (q x) s y) : ∀ {l : List O} {s : St O S} {y : R O S Bool}, AnyAt T l s y ↔ Gives (anyOf q l) s y
  | [], _, _ => ok
  | _ :: _, _, _ => beh (fun _ => h _ _ _) fun _ _ => bf ok (any_iff h)
theorem givenB_iff {T : Nat × Option O × Option O → St O S → R O S Bool → Prop} {q : Nat × Option O × Option O → P O S Bool} (h : ∀ a s y, T a s y ↔ Gives (q a) s y) {a : Nat × Option O × Option O} {y : R O S Bool} :
    GivenAt W T a s y ↔ Gives (givenB W q a) s y := by
  obtain ⟨d, e, x⟩ := a
  unfold GivenAt givenB
  cases e with
  | none => exact ⟨fun g => ok.1 (g.1 (.inl rfl)), fun g => ⟨fun _ => ok.2 g, nofun⟩⟩
  | some e => cases x with
    | none => exact ⟨fun g => ok.1 (g.1 (.inr rfl)), fun g => ⟨fun _ => ok.2 g, nofun⟩⟩
    | some x =>
      dsimp only
      have key : ((W.isTuple x s = true →
          (W.reached d s = true → Behind (TextAt W W.recursionError (W.fromString (u8 "maximum recursion depth exceeded while checking exception tuple") (s.set none))) y fun _ s' =>
            y = (.ok false, (W.unraisable "Exception ignored while checking exception tuple" s').set s.cur)) ∧
          (W.reached d s = false → AnyAt (fun i => T (d + 1, some e, some i)) (W.items x s) s y)) ∧
        (W.isTuple x s = false → ∀ c, (W.isExc e s = true → c = W.typeOf e s) → (W.isExc e s = false → c = e) →
          (W.isExcClass c s = true ∧ W.isExcClass x s = true → y = (.ok (W.subtype c x s), s)) ∧
          (¬(W.isExcClass c s = true ∧ W.isExcClass x s = true) → ∃ b, (b = true ↔ c = x) ∧ y = (.ok b, s)))) ↔ Gives (givenB W q (d, some e, some x)) s y := by
          refine w1 (bf (bf (mb (beh (fun _ => setString_iff) fun _ _ => sb (sb ok))) (any_iff (T := fun i => T (d + 1, some e, some i)) (q := fun i => q (d + 1, some e, some i)) fun _ _ _ => h _ _ _)) ?_)
          have t {c : O} : ((W.isExcClass c s = true ∧ W.isExcClass x s = true → y = (.ok (W.subtype c x s), s)) ∧
              (¬(W.isExcClass c s = true ∧ W.isExcClass x s = true) → ∃ b, (b = true ↔ c = x) ∧ y = (.ok b, s))) ↔
              Gives (if W.isExcClass c s = true ∧ W.isExcClass x s = true then pure (W.subtype c x s) else pure (decide (c = x))) s y :=
            if_iff ok (Iff.trans ⟨fun ⟨b, a, g⟩ => by rw [g, show b = decide (c = x) by rw [Bool.eq_iff_iff, a, decide_eq_true_iff]], fun g => ⟨_, decide_eq_true_iff, g⟩⟩ ok)
          refine Iff.trans ?_ (t (c := if W.isExc e s = true then W.typeOf e s else e))
          cases W.isExc e s with
          | true => exact ⟨fun g => g _ (fun _ => rfl) nofun, fun g c a _ => by rw [a rfl]; exact g⟩
          | false => exact ⟨fun g => g _ nofun (fun _ => rfl), fun g c _ a => by rw [a rfl]; exact g⟩
      exact ⟨fun g => key.1 (g.2 e x rfl rfl), fun g => ⟨fun a => (by rcases a with a | a <;> cases a), fun _ _ a b => by cases a; cases b; exact key.2 g⟩⟩
theorem given_law {d : Nat} {e x : Option O} {y : R O S Bool} : Given W d e x s y ↔ Gives (given_ W d e x) s y :=
  rec_iff (P := GivenAt W) (B := givenB W) (g := given_grow W) fun _ _ h _ _ _ => givenB_iff h
theorem matches_iff {d : Nat} {x : Option O} {y : R O S Bool} : ((s.cur = none → Given W d none x s y) ∧ (∀ e, s.cur = some e → Given W d (some (W.typeOf e s)) x s y)) ↔ Gives (matches_ W d x) s y := by
  refine w1 ?_; unfold occurred_
  cases s.cur with
  | none => exact ⟨fun g => given_law.1 (g.1 rfl), fun g => ⟨fun _ => given_law.2 g, nofun⟩⟩
  | some e => exact ⟨fun g => given_law.1 (g.2 e rfl), fun g => ⟨nofun, fun _ a => by cases a; exact given_law.2 g⟩⟩

/-! ### Fetching and normalizing -/
omit [DecidableEq O] in
theorem fetch_iff {k : Option O × Option O × Option O → P O S β} {K : Option O → Option O → Option O → St O S → Prop} (h : ∀ t v b s, K t v b s ↔ Gives (k (t, v, b)) s y) : FetchAt W s K ↔ Gives (fetch_ W >>= k) s y := by
  unfold fetch_; refine bb (mb ?_)
  unfold FetchAt
  cases s.cur with
  | none => exact (opt_none rfl).trans (pb (h _ _ _ _))
  | some e => exact (opt_some rfl).trans (wb (pb (h _ _ _ _)))
theorem or_eq {a b : Option O} : (if a = none then b else a) = a.or b := by cases a <;> simp
theorem norm_turn {d : Nat} {a : Nat × Option O × Option O × Option O} {y : R O S ((Nat × Option O × Option O × Option O) ⊕ (Option O × Option O × Option O))} : NormAt W d a s y ↔ Gives (normTurn W d a) s y := by
  obtain ⟨n, exc, val, b⟩ := a
  unfold NormAt normTurn; dsimp only
  have err {s : St O S} : (let next (s : St O S) := FetchAt W s fun t v b' s =>
      (n + 1 < 34 → y = (.ok (.inl (n + 1, t, v, if b' = none then b else b')), s)) ∧
      (34 ≤ n + 1 → Behind (Given W d t (some W.memoryError) s) y fun m s =>
        (m = true → y = (.error (.new "FATAL" "Cannot recover from MemoryErrors while normalizing exceptions."), s)) ∧ (m = false → y = (.error (.new "FATAL" "Cannot recover from the recursive normalization of an exception."), s)))
      (n + 1 = 32 → Behind (TextAt W W.recursionError (W.fromString (u8 "maximum recursion depth exceeded while normalizing an exception") s)) y fun _ s => next s) ∧ (n + 1 ≠ 32 → next s)) ↔
      Gives ((if n + 1 = 32 then setString_ W W.recursionError (u8 "maximum recursion depth exceeded while normalizing an exception") else pure () : P O S Unit) >>= fun _ => fetch_ W >>= fun r =>
        if n + 1 ≥ 34 then given_ W d r.1 (some W.memoryError) >>= fun m => if m = true then fatal "Cannot recover from MemoryErrors while normalizing exceptions." else fatal "Cannot recover from the recursive normalization of an exception."
        else pure (.inl (n + 1, r.1, r.2.1, r.2.2.or b))) s y := by
    dsimp only
    have nx {s : St O S} := fetch_iff (W := W) (s := s) (y := y) (K := fun t v b' s =>
      (n + 1 < 34 → y = (.ok (.inl (n + 1, t, v, if b' = none then b else b')), s)) ∧
      (34 ≤ n + 1 → Behind (Given W d t (some W.memoryError) s) y fun m s =>
        (m = true → y = (.error (.new "FATAL" "Cannot recover from MemoryErrors while normalizing exceptions."), s)) ∧ (m = false → y = (.error (.new "FATAL" "Cannot recover from the recursive normalization of an exception."), s))))
      (k := fun r => if n + 1 ≥ 34 then given_ W d r.1 (some W.memoryError) >>= fun m => if m = true then fatal "Cannot recover from MemoryErrors while normalizing exceptions." else fatal "Cannot recover from the recursive normalization of an exception."
        else pure (.inl (n + 1, r.1, r.2.1, r.2.2.or b))) fun t v b' s => by
        rw [or_eq]
        exact (and_congr_left' (imp_congr_left (by omega : n + 1 < 34 ↔ ¬ 34 ≤ n + 1))).trans (and_comm.trans (if_iff (beh (fun _ => given_law) fun _ _ => bf gives_fail gives_fail) ok))
    by_cases e : n + 1 = 32
    · rw [if_pos e]; exact (one _ e).trans (beh (fun _ => setString_iff) fun _ _ => nx)
    · rw [if_neg e]; exact ⟨fun g => pb nx |>.1 (g.2 e), fun g => ⟨fun z => absurd z e, fun _ => (pb nx).2 g⟩⟩
  have dn {t v : Option O} {s : St O S} : y = (.ok (.inr (t, v, b)), { s with headroom := s.headroom - 1 }) ↔ Gives (step (fun s => { s with headroom := s.headroom - 1 }) >>= fun _ => pure (.inr (t, v, b))) s y := sb ok
  cases exc with
  | none => exact (opt_none rfl).trans dn
  | some t =>
    refine (opt_some rfl).trans ?_
    have vv {A : O → Prop} : (∀ v, (val = none → v = W.none) → (∀ x, val = some x → v = x) → A v) ↔ A (val.getD W.none) := by
      cases val with
      | none => exact ⟨fun g => g _ (fun _ => rfl) nofun, fun g v a _ => by rw [a rfl]; exact g⟩
      | some x => exact ⟨fun g => g _ nofun (fun _ a => by cases a; rfl), fun g v _ a => by rw [a x rfl]; exact g⟩
    refine vv.trans ?_
    generalize val.getD W.none = v
    have nw {s : St O S} := beh (y := y) (s := s) (K := fun r s => Opt r _ fun e => _) (fun _ => create_iff (W := W) (so_iff (W := W)) (t := t) (v := some v)) fun r s => opt_iff err fun e => dn (t := some t) (v := some e)
    refine w1 (bf' dn ?_)
    refine bf' nw (call_iff (fun _ => err) fun c s => ?_)
    cases c with
    | true => exact ⟨fun g => dn.1 (g.1 rfl), fun g => ⟨fun _ => dn.2 g, nofun⟩⟩
    | false => exact ⟨fun g => nw.1 (g.2 rfl), fun g => ⟨nofun, fun _ => nw.2 g⟩⟩
where
  one {A B : Prop} (c : Prop) (h : c) : ((c → A) ∧ (¬c → B)) ↔ A := ⟨fun g => g.1 h, fun g => ⟨fun _ => g, fun n => absurd h n⟩⟩
theorem norm_iff {d : Nat} {exc val b : Option O} {y : R O S (Option O × Option O × Option O)} : NormAll W d exc val b s y ↔ Gives (normalize_ W d exc val b) s y :=
  sb (loop_iff (At := NormAt W d) fun _ _ _ => norm_turn)

/-! ### The rest -/
theorem type_iff {e : Option O} {t : O} : TypeIs W e s t ↔ excType_ W e s = t := by
  unfold TypeIs excType_
  cases e with
  | none => exact ⟨fun g => (g.1 (.inl rfl)).symm, fun g => ⟨fun _ => g.symm, nofun⟩⟩
  | some x =>
    dsimp only
    by_cases h : x = W.none
    · rw [if_pos h]; exact ⟨fun g => (g.1 (.inr (by rw [h]))).symm, fun g => ⟨fun _ => g.symm, fun _ a b => by cases a; exact absurd h b⟩⟩
    · rw [if_neg h]; exact ⟨fun g => (g.2 x rfl h).symm, fun g => ⟨fun a => by simp [h] at a, fun _ a _ => by cases a; exact g.symm⟩⟩
theorem tbis_iff {e : Option O} {t : O} : TbIs W e s t ↔ excTb_ W e s = t := by
  unfold TbIs excTb_
  cases e with
  | none => exact ⟨fun g => (g.1 (.inl rfl)).symm, fun g => ⟨fun _ => g.symm, nofun⟩⟩
  | some x =>
    dsimp only
    by_cases h : x = W.none
    · rw [if_pos h]; exact ⟨fun g => (g.1 (.inr (by rw [h]))).symm, fun g => ⟨fun _ => g.symm, fun _ a b => by cases a; exact absurd h b⟩⟩
    · rw [if_neg h]
      cases q : W.tb x s with
      | none => exact ⟨fun g => ((g.2 x rfl h).1 q).symm, fun g => ⟨fun a => by simp [h] at a, fun _ a _ => by cases a; exact ⟨fun _ => g.symm, fun _ b => by rw [q] at b; cases b⟩⟩⟩
      | some b => exact ⟨fun g => ((g.2 x rfl h).2 b q).symm, fun g => ⟨fun a => by simp [h] at a, fun _ a _ => by cases a; exact ⟨fun b => (by rw [q] at b; cases b), fun _ b => by rw [q] at b; cases b; exact g.symm⟩⟩⟩
theorem setHandled_iff {e : Option O} {y : R O S Unit} : ((e = some W.none → y = (.ok (), { s with top := none })) ∧ (e ≠ some W.none → y = (.ok (), { s with top := e }))) ↔ Gives (setHandled_ W e) s y := by
  refine Iff.trans ?_ (s1 (f := fun s : St O S => { s with top := if e = some W.none then none else e }))
  by_cases h : e = some W.none
  · rw [if_pos h]; exact ⟨fun g => g.1 h, fun g => ⟨fun _ => g, fun n => absurd h n⟩⟩
  · rw [if_neg h]; exact ⟨fun g => g.2 h, fun g => ⟨fun a => absurd a h, fun _ => g⟩⟩
theorem chain1_iff {e : Option O} {y : R O S Unit} : Chain1At e s y ↔ Gives (chain1_ W e) s y := by
  refine opt_iff ok fun e => w1 ?_
  unfold occurred_
  cases h : s.cur with
  | none => exact (opt_none rfl).trans (set_iff (W := W))
  | some e2 =>
    refine (opt_some rfl).trans ?_
    show _ ↔ Gives (getRaised_ W >>= _) s y
    refine mb ?_
    dsimp only; rw [h]
    exact sb (set_iff (W := W) (s := setCtx e2 (some e) { s with cur := none }))
omit [DecidableEq O] in
theorem last_unit {y : R O S Unit} (m : P O S Unit) : Gives m s y ↔ Gives (m >>= fun _ => pure none >>= fun (_ : Option O) => pure ()) s y := by
  refine (bind_last (m := m)).symm.trans (gives_congr fun n s => ?_)
  show bindR _ _ = bindR _ _; rcases m.run n s with _ | ⟨_ | _, _⟩ <;> rfl
theorem law : Law fns where
  setRaised W _ _ _ := set_iff (W := W)
  getRaised _ _ _ := make_last (f := fun s : St _ _ => (s.cur, { s with cur := none }))
  occurred W s := ⟨fun h => by show s.cur.map _ = _; rw [h]; rfl, fun e h => by show s.cur.map _ = _; rw [h]; rfl⟩
  topmost W _ _ _ := top_iff (W := W)
  note _ _ _ _ _ := note_iff
  create _ _ _ _ _ := create_iff so_iff
  restore _ _ _ _ _ _ := restore_iff so_iff
  setObject _ _ _ _ _ := set_law
  clear W _ _ := set_iff (W := W)
  fetch _ _ _ := last (fetch_iff fun _ _ _ _ => ok)
  setKeyError _ _ _ _ := sb (call_iff (fun _ => ok) fun _ _ => w1 set_law)
  setNone _ _ _ _ := set_law
  setString _ _ _ _ _ := text_iff
  setLocale _ _ _ _ _ := text_iff
  format _ _ _ _ _ := beh (fun _ => formatB_iff) fun _ _ => ok
  badArgument _ _ _ := beh (fun _ => setString_iff) fun _ _ => ok
  noMemory _ _ _ := md fun _ _ => sb ok
  badCallAt _ _ _ _ _ := bb (formatB_iff.trans (last_unit _))
  badCall _ _ _ := text_iff
  given _ _ _ _ _ _ := given_law
  matches' _ _ _ _ _ := matches_iff
  normalize _ _ _ _ _ _ _ := norm_iff
  excType _ _ _ _ := type_iff
  excTb _ _ _ _ := tbis_iff
  excInfo W s i e t b h1 h2 h3 := by
    have a := (top_iff (W := W)).1 h1
    show (excType_ W (topmost_ W s).2 s, (topmost_ W s).2, excTb_ W (topmost_ W s).2 s) = _
    rw [a, type_iff.1 h2, tbis_iff.1 h3]
  handled W s i e h := by
    have a := (top_iff (W := W)).1 h
    show (_ → handled_ W s = _) ∧ (_ → handled_ W s = _)
    unfold handled_; rw [a]
    cases e with
    | none => exact ⟨nofun, fun _ => rfl⟩
    | some x =>
      dsimp only
      by_cases q : x = W.none
      · rw [if_pos q]; exact ⟨fun _ => rfl, fun n => absurd (by rw [q]) n⟩
      · rw [if_neg q]; exact ⟨fun n => absurd (Option.some.inj n) q, fun _ => rfl⟩
  setHandled _ _ _ _ := setHandled_iff
  setExcInfo _ _ _ _ _ _ := setHandled_iff
  excTuple W e s y := by
    refine Iff.trans ?_ (w1 ml)
    constructor
    · intro g; exact g _ _ _ (type_iff.2 rfl) (fun h => by rw [h]; rfl) (fun x h => by rw [h]; rfl) (tbis_iff.2 rfl)
    · intro g t v b h1 h2 h3 h4
      have : v = e.getD W.none := by cases e with | none => exact h2 rfl | some x => exact h3 x rfl
      rw [← type_iff.1 h1, this, ← tbis_iff.1 h4]; exact g
  chain1 _ _ _ _ := chain1_iff
  chain {O S} _ W d t v b s y := by
    refine opt_iff ok fun t => w1 (bf' (bb (formatB_iff.trans (last_unit _))) ?_)
    unfold occurred_
    have last {v : Option O} {s : St O S} : (Opt s.cur (y = (.error (.new "CRASH" "NULL"), s.set none)) fun e2 => y = (.ok (), { s with ctx := fun x => if x = e2 then v else s.ctx x })) ↔ Gives (getRaised_ W >>= fun r => match r with
        | none => crash
        | some e2 => step (setCtx e2 v) >>= fun _ => setRaised_ W (some e2)) s y := by
      refine mb ?_
      cases h : s.cur with
      | none => exact (opt_none rfl).trans gives_fail
      | some e2 =>
        exact (opt_some rfl).trans (sb (set_iff (W := W) (s := setCtx e2 v { s with cur := none })))
    cases h : s.cur with
    | none => exact ⟨fun g => (restore_iff so_iff).1 (g.1 rfl), fun g => ⟨fun _ => (restore_iff so_iff).2 g, nofun⟩⟩
    | some e =>
      refine Iff.trans ⟨fun g => g.2 e rfl, fun g => ⟨nofun, fun _ _ => g⟩⟩ (beh (fun _ => norm_iff) fun a s => ?_)
      obtain ⟨t', v', b'⟩ := a
      cases b' with
      | none => exact (opt_none rfl).trans (by cases v' <;> exact pb last)
      | some b' => cases v' with
        | none => exact (opt_some rfl).trans ((opt_none rfl).trans fail_bind)
        | some v' => exact (opt_some rfl).trans ((opt_some rfl).trans (bb (call_iff (fun _ => pb last) fun _ _ => pb last)))
  chainItem W s y := by
    refine w1 (if_iff ok ?_)
    refine mb ?_
    cases h : s.cur with
    | none => exact (opt_none rfl).trans gives_fail
    | some e => exact (opt_some rfl).trans (w1 set_law)
  formatCause W exc f s y := by
    refine mb (bb (beh (fun _ => formatB_iff) fun _ s' => pb (mb ?_)))
    dsimp only
    cases h : s.cur with
    | none => exact ⟨fun g => gives_fail.1 (g.1 (.inl rfl)), fun g => ⟨fun _ => gives_fail.2 g, nofun⟩⟩
    | some e => cases h' : s'.cur with
      | none => exact ⟨fun g => gives_fail.1 (g.1 (.inr rfl)), fun g => ⟨fun _ => gives_fail.2 g, nofun⟩⟩
      | some e2 =>
        refine Iff.trans ⟨fun g => g.2 e e2 rfl rfl, fun g => ⟨fun a => by simp at a, fun _ _ a b => by cases a; cases b; exact g⟩⟩ (sb (sb (sb ok)) |> Iff.trans ?_)
        rw [← h']; exact Iff.rfl
  formatNote W f s y := by
    refine mb ?_
    cases h : s.cur with
    | none => exact (opt_none rfl).trans ok
    | some e => exact (opt_some rfl).trans (call_iff (fun _ => chain1_iff) fun _ _ => call_iff (fun _ => chain1_iff) fun _ _ => set_iff)
end
end PyLean.CoreLibs.Exs
