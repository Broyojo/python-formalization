import PyLean.CoreLibs.Tbo.Laws

/-! Each of these functions of Python/traceback.c gives what its law says. -/

namespace PyLean.CoreLibs.Tbo

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt PyLean.CoreLibs.Exs
open PyLean.CoreLibs.Gal (Made md ml)
open PyLean.CoreLibs.Cvar (step)
open PyLean.CoreLibs.Wkr (bb sb wb w1 pb mb s1 opt_none opt_some)
open PyLean.CoreLibs.Uni (bf bf' ifc ifd)
open PyLean.CoreLibs.Tva (ok last)
open PyLean.CoreLibs.Osv (u8)

section
variable {O S α : Type} [DecidableEq O] {W : World O S} {s : St O S}
theorem ans_iff {f : Fx O S O} {y : R O S (Option O)} : Ans (f s) y ↔ Gives (call_ f) s y := call_last
theorem says_iff {c : O} {f : List (Pc O)} {r : α} {y : R O S α} : Says W c f r s y ↔ Gives (format_ W.toWorld c f >>= fun _ => pure r) s y := by
  refine bb ?_
  show _ ↔ Gives (formatB W.toWorld (so W.toWorld) c f >>= fun _ => pure none >>= fun _ => pure r) s y
  exact beh (fun _ => formatB_iff) fun _ _ => pb ok
theorem create_iff {n f : Option O} {i l : Int} {y : R O S (Option O)} : CreateAt W n f i l s y ↔ Gives (create_ W n f i l) s y := by
  have bad : Says W W.systemError [.s (u8 "Python/traceback.c"), .t ":", .d 86, .t ": bad argument to internal function"] none s y ↔ Gives (badCallAt_ W.toWorld (u8 "Python/traceback.c") 86 >>= fun _ => pure none) s y :=
    beh (fun _ => Exs.law.badCallAt _ _ _ _ _) fun _ _ => ok
  refine w1 ?_
  cases f with
  | none => exact Iff.trans ⟨fun g => g.1 (by rintro ⟨_, f, h, _⟩; cases h), fun g => ⟨fun _ => g, by rintro ⟨_, f, h, _⟩; cases h⟩⟩ bad
  | some f =>
    by_cases h : (∃ m, n = some m ∧ W.isTb m s = false) ∨ W.isFrame f s = false
    · have h' : ¬((∀ m, n = some m → W.isTb m s = true) ∧ ∃ g, some f = some g ∧ W.isFrame g s = true) := by
        rintro ⟨a, g, e, b⟩; cases e
        rcases h with ⟨m, e, c⟩ | c
        · rw [a m e] at c; cases c
        · rw [b] at c; cases c
      show _ ↔ Gives (if _ then _ else _) s y
      rw [if_pos h]
      exact Iff.trans ⟨fun g => g.1 h', fun g => ⟨fun _ => g, fun a => absurd a h'⟩⟩ bad
    · have h' : (∀ m, n = some m → W.isTb m s = true) ∧ ∃ g, some f = some g ∧ W.isFrame g s = true :=
        ⟨fun m e => by cases q : W.isTb m s; exact absurd (.inl ⟨m, e, q⟩) h; rfl, f, rfl, by cases q : W.isFrame f s; exact absurd (.inr q) h; rfl⟩
      show _ ↔ Gives (if _ then _ else _) s y
      rw [if_neg h]
      exact Iff.trans ⟨fun g => g.2 h' f rfl, fun g => ⟨fun a => absurd h' a, fun _ _ e => by cases e; exact g⟩⟩ ans_iff
/-- The loop of the setter stops at self, or at the end of the chain. -/
theorem meets_iff {t : O} {v : Option O} {k : Bool → P O S α} {A B : Prop} {y : R O S α} (h1 : A ↔ Gives (k true) s y) (h2 : B ↔ Gives (k false) s y) :
    (((∃ n, chain W v s n = some t) ∧ A) ∨ ((∀ n, chain W v s n ≠ some t) ∧ (∃ n, chain W v s n = none) ∧ B)) ↔ Gives (meets_ W t v >>= k) s y := by
  let F : Option O → P O S (Option O ⊕ Bool) := fun c => withS fun s => match c with
    | none => return .inr false
    | some c => if c = t then return .inr true else return .inl (W.next c s)
  have c1 {v : O} (n : Nat) : chain W (some v) s (n + 1) = chain W (W.next v s) s n := by
    show up _ v (n + 1) = _
    induction n with
    | zero => show (some v).bind (fun a => W.next a s) = _; show W.next v s = _; cases W.next v s <;> rfl
    | succ n ih => 
      show (up _ v (n + 1)).bind _ = _
      rw [ih]; cases W.next v s <;> rfl
  have run : ∀ n v z, (loop F v).run n s = some z → ((∃ n, chain W v s n = some t) ∧ z = (.ok true, s)) ∨ ((∀ n, chain W v s n ≠ some t) ∧ (∃ n, chain W v s n = none) ∧ z = (.ok false, s)) := by
    intro n; induction n with
    | zero => intro v z h; cases h
    | succ n ih =>
      intro v z h; rw [loop_run] at h
      cases v with
      | none => cases h; exact .inr ⟨fun n => nofun, ⟨0, rfl⟩, rfl⟩
      | some v =>
        by_cases e : v = t
        · have : (F (some v)).run n s = some (.ok (.inr true), s) := by show (if v = t then _ else _ : P O S (Option O ⊕ Bool)).run n s = _; rw [if_pos e]; rfl
          rw [this] at h; cases h; exact .inl ⟨⟨0, by rw [e]; rfl⟩, rfl⟩
        · have : (F (some v)).run n s = some (.ok (.inl (W.next v s)), s) := by show (if v = t then _ else _ : P O S (Option O ⊕ Bool)).run n s = _; rw [if_neg e]; rfl
          rw [this] at h
          rcases ih _ _ h with ⟨⟨m, a⟩, b⟩ | ⟨a, ⟨m, b⟩, c⟩
          · exact .inl ⟨⟨m + 1, (c1 m).trans a⟩, b⟩
          · refine .inr ⟨fun k => ?_, ⟨m + 1, (c1 m).trans b⟩, c⟩
            cases k with
            | zero => intro q; exact e (Option.some.inj q)
            | succ k => rw [c1]; exact a k
  have ends : ∀ m v, (chain W v s m = some t ∨ chain W v s m = none) → ∃ z, Gives (loop F v) s z := by
    intro m; induction m with
    | zero =>
      intro v h
      cases v with
      | none => exact ⟨_, 1, rfl⟩
      | some v =>
        rcases h with h | h
        · have e : v = t := Option.some.inj h
          refine ⟨(.ok true, s), 1, ?_⟩
          rw [loop_run]; show bindR ((if v = t then _ else _ : P O S (Option O ⊕ Bool)).run 0 s) _ = _; rw [if_pos e]; rfl
        · cases h
    | succ m ih =>
      intro v h
      cases v with
      | none => exact ⟨_, 1, rfl⟩
      | some v =>
        by_cases e : v = t
        · refine ⟨(.ok true, s), 1, ?_⟩
          rw [loop_run]; show bindR ((if v = t then _ else _ : P O S (Option O ⊕ Bool)).run 0 s) _ = _; rw [if_pos e]; rfl
        · rw [c1] at h
          obtain ⟨z, n, g⟩ := ih _ h
          refine ⟨z, n + 1, ?_⟩
          rw [loop_run]; show bindR ((if v = t then _ else _ : P O S (Option O ⊕ Bool)).run n s) _ = _; rw [if_neg e]; exact g
  show _ ↔ Gives (loop F v >>= k) s y
  rw [gives_bind]
  constructor
  · rintro (⟨⟨n, a⟩, b⟩ | ⟨a, ⟨n, b⟩, c⟩)
    · obtain ⟨z, m, g⟩ := ends n v (.inl a)
      rcases run _ _ _ g with ⟨_, rfl⟩ | ⟨q, _⟩
      · exact ⟨_, ⟨m, g⟩, h1.1 b⟩
      · exact absurd a (q n)
    · obtain ⟨z, m, g⟩ := ends n v (.inr b)
      rcases run _ _ _ g with ⟨⟨k, q⟩, _⟩ | ⟨_, _, rfl⟩
      · exact absurd q (a k)
      · exact ⟨_, ⟨m, g⟩, h2.1 c⟩
  · rintro ⟨z, ⟨m, g⟩, b⟩
    rcases run _ _ _ g with ⟨a, rfl⟩ | ⟨a, c, rfl⟩
    · exact .inl ⟨a, h1.2 b⟩
    · exact .inr ⟨a, c, h2.2 b⟩
theorem setNext_iff {t : O} {v : Option O} {y : R O S Int} : SetNextAt W t v s y ↔ Gives (setNext_ W t v) s y := by
  refine w1 ?_
  cases v with
  | none => exact (opt_none rfl).trans says_iff
  | some v => exact (opt_some rfl).trans (if_iff (meets_iff says_iff (sb ok)) (bf' says_iff (meets_iff says_iff (sb ok))))
theorem from_iff {n : Option O} {f : O} {y : R O S (Option O)} : CreateAt W n (some f) (2 * W.instr f s) (-1) s y ↔ Gives (fromFrame_ W n f) s y := by
  refine w1 ?_
  rw [Int.mul_comm]; exact create_iff
theorem here_iff {f : O} {y : R O S Int} : HereAt W f s y ↔ Gives (here_ W f) s y := by
  refine mb ?_
  show Opt s.cur _ _ ↔ _
  cases s.cur with
  | none => exact (opt_none rfl).trans gives_fail
  | some e =>
    refine (opt_some rfl).trans (w1 (beh (fun _ => from_iff) fun b s => ?_))
    cases b with
    | none => exact (opt_none rfl).trans (beh (fun _ => chain1_iff) fun _ _ => ok)
    | some b => exact (opt_some rfl).trans (call_iff (fun _ => sb ok) fun _ _ => sb ok)
theorem law : Law fns where
  create _ _ _ _ _ _ _ := create_iff
  new _ _ _ _ _ _ _ := w1 (if_iff create_iff (bf' (says_iff.trans last_none) create_iff))
  dir _ _ _ := ans_iff
  getNext W t s := ⟨fun h => by show (W.next t s).getD _ = _; rw [h]; rfl, fun n h => by show (W.next t s).getD _ = _; rw [h]; rfl⟩
  codeLine _ _ _ := rfl
  getLineno W t s y := by
    refine w1 (Iff.trans and_comm ?_)
    refine if_iff ?_ ans_iff
    refine Iff.trans ⟨fun g => g _ rfl, fun g n e => by rw [e]; exact g⟩ ?_
    refine Iff.trans (and_congr Iff.rfl ?_) (if_iff ok ans_iff)
    exact ⟨fun g h => g (Int.not_lt.1 h), fun g h => g (Int.not_lt.2 h)⟩
  setNext _ _ _ _ _ := setNext_iff
  fromFrame _ _ _ _ _ := from_iff
  here _ _ _ _ := here_iff
  add W func file line s y := by
    unfold AddAt fns add_ getRaised_
    refine mb ?_
    refine call_iff (fun _ => chain1_iff) fun g _ => ?_
    refine call_iff (fun _ => chain1_iff) fun c _ => ?_
    refine call_iff (fun _ => chain1_iff) fun f _ => ?_
    exact sb (sb (beh (fun _ => here_iff) fun _ _ => ok))
where
  last_none {O S : Type} [DecidableEq O] {W : World O S} {s : St O S} {c : O} {f : List (Pc O)} {y : R O S (Option O)} : Gives (format_ W.toWorld c f >>= fun _ => pure none) s y ↔ Gives (format_ W.toWorld c f) s y := by
    rw [← says_iff]; exact Exs.law.format W.toWorld c f s y
end
end PyLean.CoreLibs.Tbo
