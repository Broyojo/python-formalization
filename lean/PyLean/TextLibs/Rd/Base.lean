import PyLean.TextLibs.Rs.Main

/-! Lib/multiprocessing/resource_sharer.py and reduction.py: steps that the files before do not have, with a proof for each that its relation leaves one outcome -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Rd

open PyLean PyLean.CoreLibs.Cli Cn Ct Rs
open PyLean.TextLibs.Bd (T)
open PyLean.Binary64 (F64)

/-- `with f as g: ...` with something behind it: when the answer of __exit__() is true, the exception of the block is over, and the function goes on with c. -/
def withB {α : Type} (f : V) (c : α) (m : V → L α) : L α := do
  if plain f = true then lift (raise (noWithX f)) else do
    let g ← lift (call "with" [f])
    match ← tryL (m g) ["BaseException"] with
    | .inl e => do let x ← lift (call "with end" [f, excObj e]); if (← is x) = true then return c else lift (raise e)
    | .inr v => do let _ ← lift (call "with end" [f, .none]); return v
def WithB {α β : Type} (f : V) (c : α) (A : V → S → R α → Prop) (w : World) (s : S) (y : R β) (K : α → S → Prop) : Prop := (plain f = true → y = (.error (builtinX "TypeError" [] (cs "'" ++ (kindName f ++ cs "' object does not support the context manager protocol (missed __exit__ method)"))), s)) ∧
  (¬plain f = true → On (w.ask "with" [f] s) y fun g s => Caught (A g s) ["BaseException"] y (fun e s => On (w.ask "with end" [f, excObj e] s) y fun x s => Truth x w s y fun b s => (b = true → K c s) ∧ (¬b = true → y = (.error e, s))) fun v s => On (w.ask "with end" [f, .none] s) y fun _ s => K v s)
theorem withB_iff {α β : Type} {f : V} {c : α} {A : V → S → R α → Prop} {m : V → L α} {k : α → L β} {w s y K} (hA : ∀ g s r, A g s r ↔ Gives (m g) w s r) (h : ∀ v s, K v s ↔ Gives (k v) w s y) : WithB f c A w s y K ↔ Gives (withB f c m >>= k) w s y := by
  unfold WithB withB; rw [gives_ite]; refine gives_if raise_bind ?_
  rw [bind_bind]; refine step_iff (fun _ h => on_iff h) fun g s => ?_
  rw [bind_bind]; refine caught_iff (hA g _) (fun e s => ?_) fun v s => ?_
  · dsimp only; rw [bind_bind]; refine step_iff (fun _ h => on_iff h) fun _ _ => ?_
    rw [bind_bind]; refine step_iff (fun _ h => truth_iff h) fun _ _ => ?_
    rw [gives_ite]; exact gives_if ((h _ _).trans pure_bind') raise_bind
  · dsimp only; rw [bind_bind]; exact step_iff (fun _ h => on_iff h) fun _ _ => (h _ _).trans pure_bind'
theorem withB_last {α : Type} {f : V} {c : α} {A : V → S → R α → Prop} {m : V → L α} {w s y} (hA : ∀ g s r, A g s r ↔ Gives (m g) w s r) : WithB f c A w s y (fun v s => y = (.ok v, s)) ↔ Gives (withB f c m) w s y := gives_ret (withB_iff hA fun _ _ => gives_pure)

/-- The list number i of those that are made at one moment, with l in it -/
def NewAt {β : Type} (i : Nat) (l : V) (s : S) (_ : R β) (K : V → S → Prop) : Prop := K (newV s i l) s
theorem newAt_iff {β : Type} {i l} {w : World} {s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : NewAt i l s y K ↔ y = Then (newM i l w s) k := h _ _

/-! ### An array of C ints: four bytes for each, the lowest first -/
def cInt (a b c d : Nat) : Int := let n := a + 256 * b + 65536 * c + 16777216 * d; if n < 2147483648 then n else (n : Int) - 4294967296
def fdsIn : T → List Int | a :: b :: c :: d :: r => cInt a b c d :: fdsIn r | _ => []
/-- The bytes of a C int -/
def intB (i : Int) : T := let n := (if 0 ≤ i then i else i + 4294967296).toNat; [n % 256, n / 256 % 256, n / 65536 % 256, n / 16777216]
theorem cInt_low {n : Nat} (h : n < 4294967296) : n % 256 + 256 * (n / 256 % 256) + 65536 * (n / 65536 % 256) + 16777216 * (n / 16777216) = n := by omega
theorem cInt_intB {i : Int} (h : -2147483648 ≤ i ∧ i < 2147483648) {n : Nat} (e : n = (if 0 ≤ i then i else i + 4294967296).toNat) : cInt (n % 256) (n / 256 % 256) (n / 65536 % 256) (n / 16777216) = i := by
  have g : n < 4294967296 := by rw [e]; split <;> omega
  unfold cInt; dsimp only; rw [cInt_low g]; clear g
  by_cases p : 0 ≤ i
  · rw [if_pos p] at e; rw [if_pos (by omega)]; omega
  · rw [if_neg p] at e; rw [if_neg (by omega)]; omega
/-- The ints whose bytes are in the array are those that come out. -/
theorem fds_back {l : List Int} (h : ∀ i ∈ l, -2147483648 ≤ i ∧ i < 2147483648) : fdsIn (l.flatMap intB) = l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have h1 := h i (by simp)
    rw [List.flatMap_cons]; simp only [intB, List.cons_append, List.nil_append, fdsIn]
    rw [ih fun j m => h j (by simp [m]), cInt_intB h1 rfl]
theorem fds_length : ∀ {t : T}, (fdsIn t).length = t.length / 4
  | [] => rfl | [_] => by simp [fdsIn] | [_, _] => by simp [fdsIn] | [_, _, _] => by simp [fdsIn]
  | a :: b :: c :: d :: r => by simp only [fdsIn, List.length_cons, fds_length (t := r)]; omega

/-! ### `a.itemsize * size` for the item size 4, and bytes that the outside gives -/
/-- An object is asked; a list is left out. -/
def fourM (v : V) : M V := if isObj v = true then call "*" [.int 4, v] else match kdOf v with
  | .lst _ => raise badShape | .other => raise (noOpX "*" (.int 4) v) | _ => fun _ s => (Ct.timesV v (.int 4) 4, s)
def FourAt {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := (isObj v = true → On (w.ask "*" [.int 4, v] s) y K) ∧ (¬isObj v = true →
  ((∃ l, kdOf v = .lst l) → y = (.error badShape, s)) ∧ (kdOf v = .other → y = (.error (typeX (cs "unsupported operand type(s) for *: 'int' and '" ++ (kindName v ++ cs "'"))), s)) ∧
  ((¬∃ l, kdOf v = .lst l) → kdOf v ≠ .other → ∀ r, Ct.TimesV v (.int 4) 4 r → (∀ x, r = .ok x → K x s) ∧ ∀ e, r = .error e → y = (.error e, s)))
theorem four_iff {β : Type} {v w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : FourAt v w s y K ↔ y = Then (fourM v w s) k := by
  have tail : (∀ r, Ct.TimesV v (.int 4) 4 r → (∀ x, r = .ok x → K x s) ∧ ∀ e, r = .error e → y = (.error e, s)) ↔ y = Then ((fun _ s => (Ct.timesV v (.int 4) 4, s) : M V) w s) k := by
    rw [one_iff fun _ => Ct.timesV_iff]; dsimp only; cases Ct.timesV v (.int 4) 4 with
    | ok v => exact Iff.trans ⟨fun g => g.1 v rfl, fun g => ⟨fun _ e => (by cases e; exact g), fun _ e => by cases e⟩⟩ (h _ _)
    | error e => exact ⟨fun g => g.2 e rfl, fun g => ⟨fun _ q => (by cases q), fun _ q => by cases q; exact g⟩⟩
  unfold FourAt fourM; rw [ite_run, then_ite]; refine if_iff (on_iff h) ?_
  generalize (∀ r, Ct.TimesV v (.int 4) 4 r → (∀ x, r = .ok x → K x s) ∧ ∀ e, r = .error e → y = (.error e, s)) = P at tail ⊢
  have arm : ∀ {k' : Kd}, kdOf v = k' → (¬∃ l, k' = .lst l) → k' ≠ .other → (((∃ l, kdOf v = .lst l) → y = (.error badShape, s)) ∧ (kdOf v = .other → y = (.error (typeX (cs "unsupported operand type(s) for *: 'int' and '" ++ (kindName v ++ cs "'"))), s)) ∧ ((¬∃ l, kdOf v = .lst l) → kdOf v ≠ .other → P) ↔ P) := by
    rintro _ rfl n m; exact ⟨fun g => g.2.2 n m, fun g => ⟨fun h => absurd h n, fun h => absurd h m, fun _ _ => g⟩⟩
  cases e : kdOf v with
  | lst l => refine Iff.trans ⟨fun g => g.1 ⟨l, rfl⟩, fun g => ⟨fun _ => g, fun h => (by cases h), fun n => (n ⟨l, rfl⟩).elim⟩⟩ Iff.rfl
  | other => refine Iff.trans ⟨fun g => g.2.1 rfl, fun g => ⟨fun h => (by obtain ⟨_, h⟩ := h; cases h), fun _ => g, fun _ n => absurd rfl n⟩⟩ Iff.rfl
  | _ => have a := arm e (by rintro ⟨_, h⟩; cases h) (by intro h; cases h); rw [e] at a; exact a.trans tail
/-- The bytes in v, which the outside gave; for another kind there is NOT THE SHAPE. -/
def bytesM (v : V) : M T := match rawIn v with | some t => return t | none => raise badShape
def BytesAt {β : Type} (v : V) (s : S) (y : R β) (K : T → S → Prop) : Prop := (∀ t, rawIn v = some t → K t s) ∧ (rawIn v = none → y = (.error badShape, s))
theorem bytes_iff {β : Type} {v} {w : World} {s} {y : R β} {K} {k : T → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : BytesAt v s y K ↔ y = Then (bytesM v w s) k := by
  unfold BytesAt bytesM; cases rawIn v with
  | none => exact ⟨fun g => g.2 rfl, fun g => ⟨nofun, fun _ => g⟩⟩
  | some t => exact Iff.trans ⟨fun g => g.1 t rfl, fun g => ⟨fun _ e => (by cases e; exact g), nofun⟩⟩ (h _ _)
macro_rules | `(tactic| cz1) => `(tactic| first
  | with_reducible refine withB_iff (fun _ _ _ => ?_) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => four_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => bytes_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => newAt_iff h) fun _ _ => ?_
  | with_reducible refine withA_iff fun _ _ _ => ?_
  | with_reducible exact last_iff (elemM_iff fun _ _ => Iff.rfl)
  | with_reducible refine withB_last fun _ _ _ => ?_
  | fail "no step")
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Rd
