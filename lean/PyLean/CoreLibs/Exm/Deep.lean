import PyLean.CoreLibs.Exm.Proofs

/-! What the laws of Exm mean for a program: who gets NULL from these functions finds an exception that is set. -/

namespace PyLean.CoreLibs.Exm

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt PyLean.CoreLibs.Exs
open PyLean.CoreLibs.Gal (Made)
open PyLean.CoreLibs.Osv (u8)

section
variable {O S α : Type}
/-- The function comes back; an exception is set when the answer says so (B), and the answer is as A says. -/
def Told (B A : α → Prop) (y : R O S α) : Prop := ∃ r s', y = (.ok r, s') ∧ A r ∧ (B r → ∃ e, s'.cur = some e)
end

structure Deep (F : Fns) : Prop where
  /-- NULL is the only answer of the functions that set an exception, and one is set. -/
  errnoObjs : ∀ {O S : Type} [DecidableEq O] (W : World O S) exc f1 f2 s y, Gives (F.errnoObjs W exc f1 f2) s y → Told (fun _ => True) (fun r => r = none) y
  importSubFrom : ∀ {O S : Type} [DecidableEq O] (W : World O S) cls msg name path from_ s y, Gives (F.importSubFrom W cls msg name path from_) s y → Told (fun _ => True) (fun r => r = none) y
  /-- 0 or -1, and an exception is set for both -/
  notFound : ∀ {O S : Type} [DecidableEq O] (W : World O S) name s y, Gives (F.notFound W name) s y → Told (fun _ => True) (fun r => r = 0 ∨ r = -1) y
  /-- A class, or NULL with an exception that is set -/
  newExc : ∀ {O S : Type} [DecidableEq O] (W : World O S) name base dict s y, Gives (F.newExc W name base dict) s y → Told (fun r => r = none) (fun _ => True) y
  newExcDoc : ∀ {O S : Type} [DecidableEq O] (W : World O S) name doc base dict s y, Gives (F.newExcDoc W name doc base dict) s y → Told (fun r => r = none) (fun _ => True) y

section
variable {O S α : Type} [DecidableEq O] {W : World O S} {s : St O S} {B A : α → Prop}
omit [DecidableEq O] in
theorem null_told {B A : Option O → Prop} (a : A none) {y : R O S (Option O)} (s : St O S) (e : O) (h : s.cur = some e) (g : Null y s) : Told B A y := ⟨none, s, g, a, fun _ => ⟨e, h⟩⟩
theorem setAs_told {cls e : O} {r : α} {y : R O S α} (a : A r) (h : SetAs W cls e r s y) : Told B A y := by
  obtain ⟨_, g, k⟩ := h; obtain ⟨s', e, rfl, c⟩ := obj_sets g; exact ⟨r, s', k, a, fun _ => ⟨e, c⟩⟩
theorem setText_told {cls : O} {t : String} {r : α} {y : R O S α} (a : A r) (h : SetText W cls t r s y) : Told B A y := by
  obtain ⟨_, g, k⟩ := h; obtain ⟨s', e, rfl, c⟩ := text_sets g; exact ⟨r, s', k, a, fun _ => ⟨e, c⟩⟩
theorem errno_told {exc : O} {f1 f2 : Option O} {y : R O S (Option O)} (h : ErrnoAt W exc f1 f2 s y) : Told (fun _ => True) (fun r => r = none) y := by
  have call {args : List O} {s : St O S} (h : Made (W.newTuple args s) fun a s => Call (W.callTuple exc a s) (Null y) fun v s => SetAs W (W.typeOf v s) v none s y) : Told (fun _ => True) (fun r => r = none) y :=
    call_fx (h _ _ rfl) (null_told (A := fun r => r = none) rfl) fun _ _ g => setAs_told rfl g
  unfold ErrnoAt at h; dsimp only at h
  have rest {s' : St O S} (m : Except O O × St O S) (g : Call m (Null y) fun m s' => Made (W.int (W.errno s) s') fun n s =>
      (f1 = none → Made (W.newTuple [n, m] s) fun a s => Call (W.callTuple exc a s) (Null y) fun v s => SetAs W (W.typeOf v s) v none s y) ∧
      (∀ f, f1 = some f → f2 = none → Made (W.newTuple [n, m, f] s) fun a s => Call (W.callTuple exc a s) (Null y) fun v s => SetAs W (W.typeOf v s) v none s y) ∧
      (∀ f g, f1 = some f → f2 = some g → Made (W.int 0 s) fun z s => Made (W.newTuple [n, m, f, z, g] s) fun a s => Call (W.callTuple exc a s) (Null y) fun v s => SetAs W (W.typeOf v s) v none s y)) : Told (fun _ => True) (fun r => r = none) y := by
    refine call_fx g (null_told (A := fun r => r = none) rfl) fun m s g => ?_
    have g := g _ _ rfl
    cases f1 with
    | none => exact call (g.1 rfl)
    | some f => cases f2 with
      | none => exact call (g.2.1 f rfl rfl)
      | some k => exact call (g.2.2 f k rfl rfl _ _ rfl)
  have two {A : (Except O O × St O S) → Prop} {s' : St O S} (g : ∀ m, (W.errno s ≠ 0 → m = W.strerror (W.errno s) s') → (W.errno s = 0 → m = W.fromString (u8 "Error") s') → A m) : ∃ m, A m := by
    by_cases q : W.errno s = 0
    · exact ⟨_, g _ (fun n => absurd q n) (fun _ => rfl)⟩
    · exact ⟨_, g _ (fun _ => rfl) (fun n => absurd n q)⟩
  by_cases i : W.errno s = 4
  · exact call_fx (h.1 i) (null_told (A := fun r => r = none) rfl) fun _ s' g => by obtain ⟨m, g⟩ := two g; exact rest (s' := s') m g
  · obtain ⟨m, g⟩ := two (h.2 i); exact rest (s' := s) m g
theorem import_told {cls : O} {msg name path from_ : Option O} {y : R O S α} {N : St O S → Prop} {K : O → St O S → Prop} (h : ImportAt W cls msg name path from_ s y N K)
    (h1 : ∀ s e, s.cur = some e → N s → Told B A y) (h2 : ∀ e s, K e s → Told B A y) : Told B A y := by
  have txt {r : Except O O × St O S} {c : O} (g : Behind (TextAt W.toWorld c r) y fun _ s => N s) : Told B A y := by
    obtain ⟨_, a, b⟩ := g; obtain ⟨s', e, rfl, c⟩ := text_sets a; exact h1 s' e c b
  refine call_fx h h1 fun b s g => ?_
  cases b with
  | false => exact txt (g.1 rfl)
  | true =>
    have g := g.2 rfl
    cases msg with
    | none => exact txt (g.1 rfl)
    | some m => exact call_fx (g.2 m rfl _ _ _ or_self or_self or_self _ _ rfl) h1 fun _ _ g => call_fx g h1 fun _ _ g => call_fx g h1 fun _ _ g => call_fx g h1 h2
/-- The last part of NewAt: the bases, the name and the call of type() -/
def MkAt (W : World O S) (c : List Nat) (base : Option O) (d : O) (s : St O S) (y : R O S (Option O)) : Prop := ∀ b, (base = none → b = W.exception) → (∀ x, base = some x → b = x) →
        (W.isTuple b s = true → Call (W.fromString c s) (Null y) fun n s => Call (W.newType n b d s) (Null y) fun c s => y = (.ok (some c), s)) ∧
        (W.isTuple b s = false → Made (W.newTuple [b] s) fun t s => Call (W.fromString c s) (Null y) fun n s => Call (W.newType n t d s) (Null y) fun c s => y = (.ok (some c), s))
theorem new_told {name : List Nat} {base dict : Option O} {y : R O S (Option O)} (h : NewAt W name base dict s y) : Told (fun r => r = none) (fun _ => True) y := by
  have nt := null_told (O := O) (S := S) (B := fun r => r = none) (A := fun _ => True) (y := y) trivial
  cases q : lastDot name with
  | none => exact setText_told trivial (h.1 (no_dot q))
  | some p =>
    obtain ⟨m, c⟩ := p
    obtain ⟨h1, h2⟩ := dot_iff.1 q
    have g := h.2 m c h1 h2
    have fin {t d : O} {s : St O S} (g : Call (W.fromString c s) (Null y) fun n s => Call (W.newType n t d s) (Null y) fun c s => y = (.ok (some c), s)) : Told (fun r => r = none) (fun _ => True) y :=
      call_fx g nt fun _ _ g => call_fx g nt fun c s g => ⟨_, s, g, trivial, nofun⟩
    have mk {d : O} {s : St O S} (g : MkAt W c base d s y) : Told (fun r => r = none) (fun _ => True) y := by
      have : ∃ b, (base = none → b = W.exception) ∧ (∀ x, base = some x → b = x) := by
        cases base with
        | none => exact ⟨_, fun _ => rfl, nofun⟩
        | some x => exact ⟨x, nofun, fun _ a => by cases a; rfl⟩
      obtain ⟨b, b1, b2⟩ := this
      have g := g b b1 b2
      cases i : W.isTuple b s with
      | true => exact fin (g.1 i)
      | false => exact fin (g.2 i _ _ rfl)
    have dk {d : O} {s : St O S} (g : Call (W.dictHas d "__module__" s) (Null y) fun has s => (has = true → MkAt W c base d s y) ∧ (has = false → Call (W.fromString m s) (Null y) fun m s => Call (W.dictSet d "__module__" m s) (Null y) fun _ s => MkAt W c base d s y)) : Told (fun r => r = none) (fun _ => True) y :=
      call_fx g nt fun has s g => by
        cases has with
        | true => exact mk (d := d) (s := s) (g.1 rfl)
        | false => exact call_fx (g.2 rfl) nt fun _ _ g => call_fx g nt fun _ s g => mk (d := d) (s := s) g
    cases dict with
    | none => exact dk (g.1 rfl _ _ rfl)
    | some d => exact dk (g.2 d rfl)
theorem deep : Deep fns where
  errnoObjs _ _ _ _ _ _ h := errno_told (errno_iff.2 h)
  importSubFrom _ _ _ _ _ _ _ _ h := import_told (subFrom_iff.2 h) (null_told (A := fun r => r = none) rfl) fun _ _ g => setAs_told rfl g
  notFound W name s y h := by
    have h := (law.notFound W name s y).2 h
    have m1 (s : St _ _) (e) (c : s.cur = some e) (g : y = (.ok (-1), s)) : Told (fun _ => True) (fun r => r = 0 ∨ r = -1) y := ⟨-1, s, g, .inr rfl, fun _ => ⟨e, c⟩⟩
    cases name with
    | none => exact setText_told (.inr rfl) (h.1 rfl)
    | some n => exact call_fx (h.2 n rfl) m1 fun _ _ g => import_told g m1 fun _ _ g => setAs_told (.inl rfl) g
  newExc _ _ _ _ _ _ h := new_told (new_iff.2 h)
  newExcDoc W name doc base dict s y h := by
    have h := (law.newExcDoc W name doc base dict s y).2 h
    have nt := null_told (O := _) (S := _) (B := fun r => r = none) (A := fun _ => True) (y := y) trivial
    have dk {d} {s : St _ _} (g : Opt doc (NewAt W name base (some d) s y) fun t => Call (W.fromString t s) (Null y) fun t s => Call (W.dictSet d "__doc__" t s) (Null y) fun _ s => NewAt W name base (some d) s y) : Told (fun r => r = none) (fun _ => True) y := by
      cases doc with
      | none => exact new_told (g.1 rfl)
      | some t => exact call_fx (g.2 t rfl) nt fun _ _ g => call_fx g nt fun _ _ g => new_told g
    cases dict with
    | none => exact dk (h.1 rfl _ _ rfl)
    | some d => exact dk (h.2 d rfl)
end
end PyLean.CoreLibs.Exm
