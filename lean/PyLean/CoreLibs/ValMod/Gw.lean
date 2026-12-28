import PyLean.CoreLibs.ValMod.Rich

/-!
A world of actual values over any state: `B` says what every step does but `iter` and `next`, which are here. An iterator is a number of a list of the items that are left, so that loops may stand in loops.

`Sim m m'` says that a body `m` in this world does what `m'` does, a function in which a loop is a recursion over the list; it only makes new iterators. `sim_overE` is the rule for loops. The result of a body follows from that of `m'`.
-/

namespace PyLean.CoreLibs.ValMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod (overE overP overEP)
open PyLean.TextLibs.Op (over)
open PyLean.CoreLibs.Cli (raise cs bind_run pure_run raise_run tryX)

structure G (σ : Type) where
  a : σ
  cells : List (List V)
variable {σ α β γ : Type}
def up (m : M σ V α) : M (G σ) V α := fun s => ((m s.a).1, ⟨(m s.a).2, s.cells⟩)
def iterG (v : V) : M (G σ) V V := match elems v with
  | some l => fun s => (.ok (cellV s.cells.length), { s with cells := s.cells ++ [l] })
  | none => unmodelled
def nextG (v : V) : M (G σ) V (Option V) := match cellOf v with
  | none => unmodelled
  | some i => fun s => match s.cells[i]? with
    | some (x :: r) => (.ok (some x), { s with cells := s.cells.set i r })
    | _ => (.ok none, s)
def gW (B : World σ V) : World (G σ) V where
  none := B.none
  bool := B.bool
  int := B.int
  str := B.str
  tup := B.tup
  lst := B.lst
  glob := B.glob
  clo := B.clo
  exc := B.exc
  isNone := B.isNone
  isNone_none := B.isNone_none
  same := B.same
  isExc := B.isExc
  attr n v := up (B.attr n v)
  setattr n o v := up (B.setattr n o v)
  call n a := if n = "iter(_)" then (match a with | [v] => iterG v | _ => unmodelled) else up (B.call n a)
  num n a := up (B.num n a)
  test n a := up (B.test n a)
  callKw f a k := up (B.callKw f a k)
  truth v := up (B.truth v)
  text v := up (B.text v)
  repr v := up (B.repr v)
  items v := up (B.items v)
  pair v := up (B.pair v)
  triple v := up (B.triple v)
  next := nextG
  out := B.out

def Sim (m : M (G σ) V α) (m' : M σ V α) : Prop := ∀ a c, ∃ c', m ⟨a, c⟩ = ((m' a).1, ⟨(m' a).2, c ++ c'⟩)
theorem Sim.up (m : M σ V α) : Sim (up m) m := fun a c => ⟨[], by simp [ValMod.up]⟩
theorem Sim.pure (x : α) : Sim (Pure.pure x : M (G σ) V α) (Pure.pure x) := fun a c => ⟨[], by simp [pure_run]⟩
theorem Sim.raise (e : V) : Sim (raise e : M (G σ) V α) (raise e) := fun a c => ⟨[], by simp [raise_run]⟩
theorem Sim.bind {m : M (G σ) V α} {m' : M σ V α} {f : α → M (G σ) V β} {f' : α → M σ V β} (h : Sim m m') (hf : ∀ x, Sim (f x) (f' x)) : Sim (m >>= f) (m' >>= f') := by
  intro a c
  obtain ⟨c1, h1⟩ := h a c
  rw [bind_run, bind_run, h1]
  rcases h2 : m' a with ⟨e | x, a2⟩
  · exact ⟨c1, rfl⟩
  · obtain ⟨c2, h3⟩ := hf x a2 (c ++ c1)
    exact ⟨c1 ++ c2, by dsimp only; rw [h3, List.append_assoc]⟩
theorem Sim.ite {p : Prop} [Decidable p] {m n : M (G σ) V α} {m' n' : M σ V α} (h : Sim m m') (h' : Sim n n') : Sim (if p then m else n) (if p then m' else n') := by split <;> assumption
theorem Sim.tryX {m : M (G σ) V α} {m' : M σ V α} {h : V → Option (M (G σ) V α)} {h' : V → Option (M σ V α)} (hm : Sim m m') (hh : ∀ e, match h e, h' e with | some k, some k' => Sim k k' | none, none => True | _, _ => False) :
    Sim (tryX m h) (tryX m' h') := by
  intro a c
  obtain ⟨c1, h1⟩ := hm a c
  unfold Cli.tryX
  rw [h1]
  rcases h2 : m' a with ⟨e | x, a2⟩
  · dsimp only
    have := hh e
    cases h3 : h e <;> cases h4 : h' e <;> rw [h3, h4] at this
    · exact ⟨c1, rfl⟩
    · exact this.elim
    · exact this.elim
    · obtain ⟨c2, h5⟩ := this a2 (c ++ c1)
      exact ⟨c1 ++ c2, by dsimp only; rw [h5, List.append_assoc]⟩
  · exact ⟨c1, rfl⟩
theorem Sim.eachX {f : β → γ → M (G σ) V β} {f' : β → γ → M σ V β} : ∀ (l : List γ) (b : β), (∀ b, ∀ x ∈ l, Sim (f b x) (f' b x)) → Sim (eachX f l b) (eachX f' l b)
  | [], b, _ => Sim.pure b
  | x :: r, b, h => Sim.bind (h b x (by simp)) fun b => Sim.eachX r b fun b x hx => h b x (by simp [hx])

/-- A loop over a list, which `body` may end -/
def listE (body : β → V → M σ V (β ⊕ γ)) (fin : β → γ) : List V → β → M σ V γ
  | [], b => Pure.pure (fin b)
  | x :: r, b => do match ← body b x with | .inl b => listE body fin r b | .inr c => Pure.pure c
theorem sim_overE (B : World σ V) (n : Nat) (o : V) (xs : List V) (ho : elems o = some xs) (hn : xs.length < n) (b : β) {body : β → V → M (G σ) V (β ⊕ γ)} {body' : β → V → M σ V (β ⊕ γ)} (fin : β → γ)
    (hb : ∀ b, ∀ x ∈ xs, Sim (body b x) (body' b x)) : Sim (overE (gW B) n o b body fin) (listE body' fin xs b) := by
  intro a c
  have hc : ∀ i, cellOf (cellV i) = some i := fun i => by simp [cellOf, cellV]
  have nx : ∀ (f : β → M (G σ) V (β ⊕ γ)), (∀ b s0 x s', nextG (cellV c.length) s0 = (.ok (some x), s') → f b s0 = body b x s') → (∀ b s0 s', nextG (cellV c.length) s0 = (.ok none, s') → f b s0 = (.ok (.inr (fin b)), s')) → ∀ (n : Nat) (xs : List V), (∀ b, ∀ x ∈ xs, Sim (body b x) (body' b x)) → xs.length < n →
      ∀ b a d, ∃ c', whileX (gW B) f n b ⟨a, c ++ xs :: d⟩ = ((listE body' fin xs b a).1, ⟨(listE body' fin xs b a).2, c ++ c'⟩) := by
    intro f hf1 hf2 n
    induction n with
    | zero => intro xs _ h; cases h
    | succ n ih =>
      intro xs hb hn b a d
      unfold whileX
      rw [bind_run]
      have e1 : nextG (cellV c.length) ⟨a, c ++ xs :: d⟩ = (match (generalizing := false) xs with | x :: r => (.ok (some x), ⟨a, c ++ r :: d⟩) | [] => (.ok none, ⟨a, c ++ xs :: d⟩)) := by
        unfold nextG; rw [hc]; dsimp only
        rw [show (c ++ xs :: d)[c.length]? = some xs by simp]
        cases xs with
        | nil => rfl
        | cons x r => dsimp only; rw [show (c ++ (x :: r) :: d).set c.length r = c ++ r :: d by simp]
      cases xs with
      | nil => rw [hf2 b _ _ e1]; exact ⟨[] :: d, rfl⟩
      | cons x r =>
        obtain ⟨c1, h1⟩ := hb b x (by simp) a (c ++ r :: d)
        rw [hf1 b _ x _ e1, h1]
        unfold listE
        rw [bind_run]
        rcases h2 : body' b x a with ⟨e | y, a2⟩
        · exact ⟨r :: d ++ c1, by simp⟩
        · dsimp only
          cases y with
          | inl b' =>
            obtain ⟨c2, h3⟩ := ih r (fun b x hx => hb b x (by simp [hx])) (by simp at hn; omega) b' a2 (d ++ c1)
            rw [show c ++ r :: d ++ c1 = c ++ r :: (d ++ c1) by simp]
            exact ⟨c2, h3⟩
          | inr y => exact ⟨r :: d ++ c1, by simp [pure_run]⟩
  unfold overE
  rw [bind_run]
  have : (gW B).call "iter(_)" [o] ⟨a, c⟩ = (.ok (cellV c.length), ⟨a, c ++ [xs]⟩) := by
    show iterG o _ = _
    unfold iterG; rw [ho]
  rw [this]
  dsimp only
  refine nx _ (fun b s0 x s' h => ?_) (fun b s0 s' h => ?_) n xs hb hn b a []
  · rw [bind_run, show (gW B).next (cellV c.length) s0 = _ from h]
  · rw [bind_run, show (gW B).next (cellV c.length) s0 = _ from h]; rfl
def listF (body : β → V → M σ V β) (xs : List V) (b : β) : M σ V β := listE (γ := β) (fun b x => do return .inl (← body b x)) id xs b
theorem listF_nil (body : β → V → M σ V β) (b : β) : listF body [] b = Pure.pure b := rfl
theorem listF_cons (body : β → V → M σ V β) (x : V) (r : List V) (b : β) (a : σ) : listF body (x :: r) b a = match body b x a with | (.error e, a) => (.error e, a) | (.ok b, a) => listF body r b a := by
  unfold listF
  rw [listE, bind_run, bind_run]
  rcases body b x a with ⟨_ | _, _⟩ <;> rfl
theorem listF_append (body : β → V → M σ V β) : ∀ (xs ys : List V) (b : β) (a : σ), listF body (xs ++ ys) b a = match listF body xs b a with | (.error e, a) => (.error e, a) | (.ok b, a) => listF body ys b a
  | [], ys, b, a => rfl
  | x :: xs, ys, b, a => by
    rw [List.cons_append, listF_cons, listF_cons]
    rcases body b x a with ⟨_ | b', a'⟩
    · rfl
    · exact listF_append body xs ys b' a'
theorem sim_over (B : World σ V) (n : Nat) (o : V) (xs : List V) (ho : elems o = some xs) (hn : xs.length < n) (b : β) {body : β → V → M (G σ) V β} {body' : β → V → M σ V β}
    (hb : ∀ b, ∀ x ∈ xs, Sim (body b x) (body' b x)) : Sim (over (gW B) n o b body) (listF body' xs b) := by
  have h := sim_overE B n o xs ho hn b (γ := β) (body := fun b x => do return .inl (← body b x)) (body' := fun b x => do return .inl (← body' b x)) id
    (fun b x hx => Sim.bind (hb b x hx) fun _ => Sim.pure _)
  exact h
theorem sim_overP (B : World σ V) (n : Nat) (o : V) (xs : List V) (ho : elems o = some xs) (hn : xs.length < n) (b : β) {body : β → V × V → M (G σ) V β} {body' : β → V × V → M σ V β}
    (hb : ∀ b p, Sim (body b p) (body' b p)) : Sim (overP (gW B) n o b body) (listF (fun b x => do body' b (← B.pair x)) xs b) :=
  sim_over B n o xs ho hn b fun _ _ _ => Sim.bind (Sim.up _) fun p => hb _ p
theorem Sim.do_ (B : World σ V) (n : String) (a : List V) (hn : n ≠ "iter(_)") : Sim (TextLibs.Sh.do_ (gW B) n a) (TextLibs.Sh.do_ B n a) := by
  refine Sim.bind ?_ fun _ => Sim.pure _
  show Sim (if n = "iter(_)" then _ else ValMod.up (B.call n a)) _
  rw [if_neg hn]; exact Sim.up _
/-- The same for one state: the function after a step may use what the step gives. -/
def SimAt (m : M (G σ) V α) (m' : M σ V α) (a : σ) : Prop := ∀ c, ∃ c', m ⟨a, c⟩ = ((m' a).1, ⟨(m' a).2, c ++ c'⟩)
theorem Sim.at {m : M (G σ) V α} {m' : M σ V α} (h : Sim m m') (a : σ) : SimAt m m' a := h a
theorem SimAt.bind {m : M (G σ) V α} {m' : M σ V α} {f : α → M (G σ) V β} {f' : α → M σ V β} {a : σ} (h : SimAt m m' a) (hf : ∀ x a2, m' a = (.ok x, a2) → SimAt (f x) (f' x) a2) : SimAt (m >>= f) (m' >>= f') a := by
  intro c
  obtain ⟨c1, h1⟩ := h c
  rw [bind_run, bind_run, h1]
  rcases h2 : m' a with ⟨e | x, a2⟩
  · exact ⟨c1, rfl⟩
  · obtain ⟨c2, h3⟩ := hf x a2 h2 (c ++ c1)
    exact ⟨c1 ++ c2, by dsimp only; rw [h3, List.append_assoc]⟩
/-- What a run in the world gives, and the state after it -/
def runG (m : M (G σ) V α) (a : σ) : Except V α × σ := let r := m ⟨a, []⟩; (r.1, r.2.a)
theorem runG_sim {m : M (G σ) V α} {m' : M σ V α} (h : Sim m m') (a : σ) : runG m a = m' a := by
  obtain ⟨c, h1⟩ := h a []; unfold runG; rw [h1]
theorem runG_at {m : M (G σ) V α} {m' : M σ V α} {a : σ} (h : SimAt m m' a) : runG m a = m' a := by
  obtain ⟨c, h1⟩ := h []; unfold runG; rw [h1]
/-- What the body of a loop does not say itself is a step of `B`. -/
macro "sim" : tactic => `(tactic| repeat' (first
  | exact Sim.up _ | exact Sim.pure _ | exact Sim.raise _ | (apply Sim.ite) | (refine Sim.bind ?_ ?_) | (intro x; dsimp only)  | intro _))
end PyLean.CoreLibs.ValMod
