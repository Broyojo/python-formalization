import PyLean.CoreLibs.Exm.Laws

/-! Each of these functions of Python/errors.c gives what its law says. -/

namespace PyLean.CoreLibs.Exm

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt PyLean.CoreLibs.Exs
open PyLean.CoreLibs.Gal (Made md ml)
open PyLean.CoreLibs.Cvar (step)
open PyLean.CoreLibs.Wkr (bb sb wb w1 pb mb s1 opt_none opt_some)
open PyLean.CoreLibs.Uni (bf bf' ifc ifd)
open PyLean.CoreLibs.Tva (ok last)
open PyLean.CoreLibs.Osv (u8)

section
variable {O S α : Type} [DecidableEq O] {W : World O S} {s : St O S}
theorem setAs_iff {cls e : O} {r : α} {y : R O S α} : SetAs W cls e r s y ↔ Gives (set_ W cls e >>= fun _ => pure r) s y := beh (fun _ => set_law) fun _ _ => ok
theorem setText_iff {cls : O} {t : String} {r : α} {y : R O S α} : SetText W cls t r s y ↔ Gives (setString_ W.toWorld cls (u8 t) >>= fun _ => pure r) s y := beh (fun _ => setString_iff) fun _ _ => ok
theorem errno_iff {exc : O} {f1 f2 : Option O} {y : R O S (Option O)} : ErrnoAt W exc f1 f2 s y ↔ Gives (errnoObjs_ W exc f1 f2) s y := by
  refine w1 ?_
  have call {args : List O} {s : St O S} : (Made (W.newTuple args s) fun a s => Call (W.callTuple exc a s) (Null y) fun v s => SetAs W (W.typeOf v s) v none s y) ↔
      Gives (make (W.newTuple args) >>= fun a => call_ (W.callTuple exc a) >>= fun r => match r with | none => pure none | some v => withS fun s => set_ W (W.typeOf v s) v >>= fun _ => pure none) s y :=
    md fun _ _ => call_iff (fun _ => ok) fun _ _ => w1 setAs_iff
  have go {m : Fx O S O} {s' : St O S} : (Call (m s') (Null y) fun m s' => Made (W.int (W.errno s) s') fun n s =>
      (f1 = none → Made (W.newTuple [n, m] s) fun a s => Call (W.callTuple exc a s) (Null y) fun v s => SetAs W (W.typeOf v s) v none s y) ∧
      (∀ f, f1 = some f → f2 = none → Made (W.newTuple [n, m, f] s) fun a s => Call (W.callTuple exc a s) (Null y) fun v s => SetAs W (W.typeOf v s) v none s y) ∧
      (∀ f g, f1 = some f → f2 = some g → Made (W.int 0 s) fun z s => Made (W.newTuple [n, m, f, z, g] s) fun a s => Call (W.callTuple exc a s) (Null y) fun v s => SetAs W (W.typeOf v s) v none s y)) ↔
      Gives (call_ m >>= fun r => match r with
        | none => pure none
        | some m => make (W.int (W.errno s)) >>= fun n => (match f1, f2 with
          | some f, some g => make (W.int 0) >>= fun z => make (W.newTuple [n, m, f, z, g])
          | some f, none => make (W.newTuple [n, m, f])
          | none, _ => make (W.newTuple [n, m]) : P O S O) >>= fun args => call_ (W.callTuple exc args) >>= fun r => match r with
            | none => pure none
            | some v => withS fun s => set_ W (W.typeOf v s) v >>= fun _ => pure none) s' y := by
    refine call_iff (fun _ => ok) fun m s => md fun n s => ?_
    cases f1 with
    | none => exact ⟨fun g => (call (args := [n, m])).1 (g.1 rfl), fun g => ⟨fun _ => (call (args := [n, m])).2 g, nofun, nofun⟩⟩
    | some f => cases f2 with
      | none => exact ⟨fun g => (call (args := [n, m, f])).1 (g.2.1 f rfl rfl), fun g => ⟨nofun, fun _ a _ => by cases a; exact (call (args := [n, m, f])).2 g, nofun⟩⟩
      | some g =>
        have k := bb (y := y) (s := s) (md (f := W.int 0) (k := fun z => make (W.newTuple [n, m, f, z, g]) >>= fun a => call_ (W.callTuple exc a) >>= fun r => match r with | none => pure none | some v => withS fun s => set_ W (W.typeOf v s) v >>= fun _ => pure none) (s := s) fun z s => call (args := [n, m, f, z, g]) (s := s))
        exact ⟨fun h => k.1 (h.2.2 f g rfl rfl), fun h => ⟨nofun, nofun, fun _ _ a b => by cases a; cases b; exact k.2 h⟩⟩
  have pick {A : (Except O O × St O S) → Prop} {s' : St O S} : (∀ m, (W.errno s ≠ 0 → m = W.strerror (W.errno s) s') → (W.errno s = 0 → m = W.fromString (u8 "Error") s') → A m) ↔ A ((if W.errno s ≠ 0 then W.strerror (W.errno s) else W.fromString (u8 "Error")) s') := by
    by_cases h : W.errno s ≠ 0
    · rw [if_pos h]; exact ⟨fun g => g _ (fun _ => rfl) (fun z => absurd z h), fun g m a _ => by rw [a h]; exact g⟩
    · rw [if_neg h]; exact ⟨fun g => g _ (fun z => absurd z h) (fun _ => rfl), fun g m _ a => by rw [a (Decidable.not_not.1 h)]; exact g⟩
  have rest {s' : St O S} := (pick (s' := s') (A := fun m => Call m (Null y) fun m s' => Made (W.int (W.errno s) s') fun n s =>
      (f1 = none → Made (W.newTuple [n, m] s) fun a s => Call (W.callTuple exc a s) (Null y) fun v s => SetAs W (W.typeOf v s) v none s y) ∧
      (∀ f, f1 = some f → f2 = none → Made (W.newTuple [n, m, f] s) fun a s => Call (W.callTuple exc a s) (Null y) fun v s => SetAs W (W.typeOf v s) v none s y) ∧
      (∀ f g, f1 = some f → f2 = some g → Made (W.int 0 s) fun z s => Made (W.newTuple [n, m, f, z, g] s) fun a s => Call (W.callTuple exc a s) (Null y) fun v s => SetAs W (W.typeOf v s) v none s y))).trans go
  have e : (if W.errno s ≠ 0 then call_ (W.strerror (W.errno s)) else call_ (W.fromString (u8 "Error"))) = call_ (if W.errno s ≠ 0 then W.strerror (W.errno s) else W.fromString (u8 "Error")) := by split <;> rfl
  dsimp only
  rw [e]
  exact if_iff (call_iff (fun _ => ok) fun _ _ => rest) rest
theorem or_eq' {v : Option O} {a : O} (h : OrNone W v a) : a = v.getD W.none := by cases v with | none => exact h.1 rfl | some x => exact h.2 x rfl
theorem or_self {v : Option O} : OrNone W v (v.getD W.none) := by cases v with | none => exact ⟨fun _ => rfl, nofun⟩ | some x => exact ⟨nofun, fun _ h => by cases h; rfl⟩
theorem import_iff {cls : O} {msg name path from_ : Option O} {k : Option O → P O S α} {N : St O S → Prop} {K : O → St O S → Prop} {y : R O S α} (h1 : ∀ s, N s ↔ Gives (k none) s y) (h2 : ∀ e s, K e s ↔ Gives (k (some e)) s y) :
    ImportAt W cls msg name path from_ s y N K ↔ Gives (newImport_ W cls msg name path from_ >>= k) s y := by
  unfold ImportAt newImport_
  refine bb (call_iff (fun _ => pb (h1 _)) fun b s => ?_)
  have none_ {s : St O S} : N s ↔ Gives (pure none >>= k) s y := pb (h1 _)
  cases b with
  | false => exact ⟨fun g => (bb (beh (fun _ => setString_iff) fun _ _ => none_)).1 (g.1 rfl), fun g => ⟨fun _ => (bb (beh (fun _ => setString_iff) fun _ _ => none_)).2 g, nofun⟩⟩
  | true =>
    refine Iff.trans ⟨fun g => g.2 rfl, fun g => ⟨nofun, fun _ => g⟩⟩ ?_
    cases msg with
    | none => exact (opt_none rfl).trans (bb (beh (fun _ => setString_iff) fun _ _ => none_))
    | some m =>
      refine (opt_some rfl).trans ?_
      refine Iff.trans ⟨fun g => g _ _ _ or_self or_self or_self, fun g a b c ha hb hc => by rw [or_eq' ha, or_eq' hb, or_eq' hc]; exact g⟩ ?_
      exact bb (md fun d s => bb (call_iff (fun _ => none_) fun _ _ => bb (call_iff (fun _ => none_) fun _ _ => bb (call_iff (fun _ => none_) fun _ _ => call_iff h1 h2))))
theorem subFrom_iff {cls : O} {msg name path from_ : Option O} {y : R O S (Option O)} : SetImportAt W cls msg name path from_ s y ↔ Gives (importSubFrom_ W cls msg name path from_) s y :=
  import_iff (fun _ => ok) fun _ _ => w1 setAs_iff

theorem dot_iff : ∀ {l m c : List Nat}, lastDot l = some (m, c) ↔ l = m ++ 46 :: c ∧ 46 ∉ c
  | [], m, c => by simp [lastDot]
  | x :: l, m, c => by
    unfold lastDot
    cases h : lastDot l with
    | some p =>
      obtain ⟨a, b⟩ := p
      obtain ⟨h1, h2⟩ := dot_iff.1 h
      constructor
      · intro e; cases e; exact ⟨by rw [h1]; rfl, h2⟩
      · rintro ⟨e, n⟩
        cases m with
        | nil => cases e; exact absurd (by rw [h1]; simp) n
        | cons z m =>
          obtain ⟨e1, e2⟩ := List.cons.inj e
          have := (dot_iff (l := l) (m := m) (c := c)).2 ⟨e2, n⟩
          rw [h] at this; cases this; rw [e1]
    | none =>
      have no : 46 ∉ l := fun g => by
        have : ∀ {l : List Nat}, 46 ∈ l → lastDot l ≠ none := by
          intro l; induction l with
          | nil => intro g; cases g
          | cons y l ih =>
            intro g; unfold lastDot
            cases q : lastDot l with
            | some p => simp
            | none =>
              rcases List.mem_cons.1 g with e | e
              · simp [← e]
              · exact absurd q (ih e)
        exact this g h
      dsimp only
      constructor
      · intro e; split at e
        · next z => cases e; exact ⟨by rw [z]; rfl, no⟩
        · cases e
      · rintro ⟨e, n⟩
        cases m with
        | nil => cases e; rfl
        | cons z m => cases e; exact absurd (by simp) no
theorem no_dot {l : List Nat} (h : lastDot l = none) : 46 ∉ l := fun g => by
  obtain ⟨a, b, e, n⟩ : ∃ a b, l = a ++ 46 :: b ∧ 46 ∉ b := by
    clear h
    induction l with
    | nil => cases g
    | cons x l ih =>
      by_cases q : 46 ∈ l
      · obtain ⟨a, b, e, n⟩ := ih q; exact ⟨x :: a, b, by rw [e]; rfl, n⟩
      · rcases List.mem_cons.1 g with e | e
        · exact ⟨[], l, by rw [← e]; rfl, q⟩
        · exact absurd e q
  rw [dot_iff.2 ⟨e, n⟩] at h; cases h
theorem dict_iff {d : Option O} {k : O → P O S α} {K : O → St O S → Prop} {y : R O S α} (h : ∀ d s, K d s ↔ Gives (k d) s y) : DictAt W d s K ↔ Gives ((match d with | none => make W.newDict | some d => pure d : P O S O) >>= k) s y := by
  cases d with
  | none => exact (opt_none rfl).trans (md h)
  | some d => exact (opt_some rfl).trans (pb (h _ _))
theorem new_iff {name : List Nat} {base dict : Option O} {y : R O S (Option O)} : NewAt W name base dict s y ↔ Gives (newExc_ W name base dict) s y := by
  unfold NewAt newExc_
  cases h : lastDot name with
  | none =>
    have n := no_dot h
    exact ⟨fun g => setText_iff.1 (g.1 n), fun g => ⟨fun _ => setText_iff.2 g, fun m c e _ => absurd (by rw [e]; simp) n⟩⟩
  | some p =>
    obtain ⟨m, c⟩ := p
    obtain ⟨h1, h2⟩ := dot_iff.1 h
    refine Iff.trans ⟨fun g => g.2 m c h1 h2, fun g => ⟨fun n => absurd (by rw [h1]; simp) n, fun m' c' e n => by have := dot_iff.2 ⟨e, n⟩; rw [h] at this; cases this; exact g⟩⟩ ?_
    dsimp only
    refine dict_iff fun d s => ?_
    have mk {s : St O S} : (∀ b, (base = none → b = W.exception) → (∀ x, base = some x → b = x) →
        (W.isTuple b s = true → Call (W.fromString c s) (Null y) fun n s => Call (W.newType n b d s) (Null y) fun c s => y = (.ok (some c), s)) ∧
        (W.isTuple b s = false → Made (W.newTuple [b] s) fun t s => Call (W.fromString c s) (Null y) fun n s => Call (W.newType n t d s) (Null y) fun c s => y = (.ok (some c), s))) ↔
        Gives (withS fun s => (if W.isTuple (base.getD W.exception) s = true then pure (base.getD W.exception) else make (W.newTuple [base.getD W.exception]) : P O S O) >>= fun bases => call_ (W.fromString c) >>= fun r => match r with
          | none => pure none
          | some n => call_ (W.newType n bases d)) s y := by
      have b_ {A : O → Prop} : (∀ b, (base = none → b = W.exception) → (∀ x, base = some x → b = x) → A b) ↔ A (base.getD W.exception) := by
        cases base with
        | none => exact ⟨fun g => g _ (fun _ => rfl) nofun, fun g b a _ => by rw [a rfl]; exact g⟩
        | some x => exact ⟨fun g => g _ nofun (fun _ a => by cases a; rfl), fun g b _ a => by rw [a x rfl]; exact g⟩
      refine b_.trans (w1 ?_)
      have cl {t : O} {s : St O S} : (Call (W.fromString c s) (Null y) fun n s => Call (W.newType n t d s) (Null y) fun c s => y = (.ok (some c), s)) ↔ Gives (call_ (W.fromString c) >>= fun r => match r with
          | none => pure none
          | some n => call_ (W.newType n t d)) s y := call_iff (fun _ => ok) fun _ _ => call_last
      cases W.isTuple (base.getD W.exception) s with
      | true => exact ⟨fun g => (pb cl).1 (g.1 rfl), fun g => ⟨fun _ => (pb cl).2 g, nofun⟩⟩
      | false => 
        have k := md (f := W.newTuple [base.getD W.exception]) (s := s) (y := y) (K := fun t s => Call (W.fromString c s) (Null y) fun n s => Call (W.newType n t d s) (Null y) fun c s => y = (.ok (some c), s)) (k := fun t => call_ (W.fromString c) >>= fun r => match r with
          | none => pure none
          | some n => call_ (W.newType n t d)) fun t s => cl (t := t) (s := s)
        exact ⟨fun g => k.1 (g.2 rfl), fun g => ⟨nofun, fun _ => k.2 g⟩⟩
    refine bb (call_iff (fun _ => pb ok) fun has s => ?_)
    cases has with
    | true => exact ⟨fun g => (pb mk).1 (g.1 rfl), fun g => ⟨fun _ => (pb mk).2 g, nofun⟩⟩
    | false =>
      refine Iff.trans ⟨fun g => g.2 rfl, fun g => ⟨nofun, fun _ => g⟩⟩ (bb (call_iff (fun _ => pb ok) fun m s => bb (call_iff (fun _ => pb ok) fun _ _ => pb mk)))
theorem law : Law fns where
  errnoObjs _ _ _ _ _ _ := errno_iff
  errnoObj _ _ _ _ _ := errno_iff
  errno _ _ _ _ := errno_iff
  errnoName W exc f s y := by
    cases f with
    | none => exact (opt_none rfl).trans errno_iff
    | some b => exact (opt_some rfl).trans (w1 (call_iff (fun _ => ok) fun _ _ => sb errno_iff))
  newImport _ _ _ _ _ _ _ _ := last (import_iff (fun _ => ok) fun _ _ => ok)
  importSubFrom _ _ _ _ _ _ _ _ := subFrom_iff
  importSub _ _ _ _ _ _ _ := subFrom_iff
  importFrom _ _ _ _ _ _ _ := subFrom_iff
  import' _ _ _ _ _ _ := subFrom_iff
  notFound W name s y := by
    refine opt_iff setText_iff fun n => ?_
    exact call_iff (fun _ => ok) fun _ _ => import_iff (fun _ => ok) fun _ _ => setAs_iff
  newExc _ _ _ _ _ _ := new_iff
  newExcDoc W name doc base dict s y := by
    refine dict_iff (W := W) fun d s => ?_
    cases doc with
    | none => exact (opt_none rfl).trans new_iff
    | some t => exact (opt_some rfl).trans (call_iff (fun _ => ok) fun _ _ => call_iff (fun _ => ok) fun _ _ => new_iff)
end
end PyLean.CoreLibs.Exm
