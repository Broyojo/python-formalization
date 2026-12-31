import PyLean.CoreLibs.Tbd.Proofs

/-! The laws of the numbers leave one text only; and what is not told of a stack of more than 100 frames -/

namespace PyLean.CoreLibs.Tbd

open PyLean.CoreLibs.Osv (u8)

theorem foldl_num {b : Nat} : ∀ (l : List Nat) (a : Nat), l.foldl (fun a c => a * b + val c) a = a * b ^ l.length + num b l
  | [], a => by simp [num]
  | c :: l, a => by
    show l.foldl _ (a * b + val c) = _ + l.foldl _ (0 * b + val c)
    rw [foldl_num l, foldl_num l (0 * b + val c), List.length_cons, Nat.pow_succ, Nat.zero_mul, Nat.zero_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm b, Nat.add_assoc]
theorem num_cons {b c : Nat} {l : List Nat} : num b (c :: l) = val c * b ^ l.length + num b l := by
  show l.foldl _ (0 * b + val c) = _; rw [foldl_num, Nat.zero_mul, Nat.zero_add]
theorem num_lt {b : Nat} : ∀ l : List Nat, (∀ c ∈ l, IsDigit b c) → num b l < b ^ l.length
  | [], _ => by simp [num]
  | c :: l, h => by
    have a := (h c (.head _)).2
    have i := num_lt l fun x m => h x (.tail _ m)
    rw [num_cons, List.length_cons, Nat.pow_succ]
    calc val c * b ^ l.length + num b l < val c * b ^ l.length + b ^ l.length := by omega
      _ = (val c + 1) * b ^ l.length := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ b * b ^ l.length := Nat.mul_le_mul_right _ a
      _ = b ^ l.length * b := Nat.mul_comm _ _
theorem val_one {b c d : Nat} (h : IsDigit b c) (g : IsDigit b d) (e : val c = val d) : c = d := by
  have h := h.1; have g := g.1; unfold val at e; split at e <;> split at e <;> omega
theorem num_one {b : Nat} : ∀ l m : List Nat, l.length = m.length → (∀ c ∈ l, IsDigit b c) → (∀ c ∈ m, IsDigit b c) → num b l = num b m → l = m
  | [], [], _, _, _, _ => rfl
  | c :: l, d :: m, h, h1, h2, e => by
    have h : l.length = m.length := Nat.succ.inj h
    rw [num_cons, num_cons, ← h] at e
    have a := num_lt l fun x m => h1 x (.tail _ m)
    have b' := num_lt m fun x n => h2 x (.tail _ n)
    rw [← h] at b'
    have p : 0 < b ^ l.length := by omega
    have x : val c = val d := by
      have := congrArg (· / b ^ l.length) e
      rwa [Nat.mul_comm, Nat.mul_add_div p, Nat.div_eq_of_lt a, Nat.mul_comm, Nat.mul_add_div p, Nat.div_eq_of_lt b'] at this
    rw [x] at e
    rw [val_one (h1 c (.head _)) (h2 d (.head _)) x, num_one l m h (fun x m => h1 x (.tail _ m)) (fun x n => h2 x (.tail _ n)) (Nat.add_left_cancel e)]
theorem writes_le {b v : Nat} {w : Int} {l m : List Nat} (h : Writes b v w l) (g : Writes b v w m) : l.length ≤ m.length := by
  obtain ⟨h0, h1, h2, _, h4⟩ := h
  obtain ⟨g0, g1, g2, g3, _⟩ := g
  refine Classical.byContradiction fun n => ?_
  have p : 0 < m.length := List.length_pos_iff.2 g0
  rcases h4 (by omega) with e | e
  · omega
  · cases l with
    | nil => exact h0 rfl
    | cons c l =>
      have d := h1 c (.head _)
      have nz : 1 ≤ val c := by
        have q : c ≠ 48 := fun q => e (by rw [q]; rfl)
        have := d.1; unfold val; split <;> omega
      have lt := num_lt m g1
      rw [g2, ← h2, num_cons] at lt
      have : b ^ m.length ≤ b ^ l.length := by
        refine Nat.pow_le_pow_right (by have := d.2; omega) ?_
        simp only [List.length_cons] at n; omega
      have : 1 * b ^ l.length ≤ val c * b ^ l.length := Nat.mul_le_mul_right _ nz
      omega
/-- A number, a base and a width leave one text. -/
theorem writes_one {b v : Nat} {w : Int} {l m : List Nat} (h : Writes b v w l) (g : Writes b v w m) : l = m :=
  num_one l m (Nat.le_antisymm (writes_le h g) (writes_le g h)) h.2.1 g.2.1 (h.2.2.1.trans g.2.2.1.symm)
theorem pointer_one {p : UInt64} {a b : List Nat} : PointerAt p a → PointerAt p b → a = b := by
  rintro ⟨d, h, rfl⟩ ⟨e, g, rfl⟩; rw [writes_one h g]
theorem symbol_one {p : UInt64} {i : Info} {a b : List Nat} : SymbolAt p i a → SymbolAt p i b → a = b := by
  rintro ⟨x, h, h1, h2⟩ ⟨y, g, g1, g2⟩
  cases pointer_one h g
  by_cases n : i.file = none ∨ i.file = some []
  · rw [h1 n, g1 n]
  · obtain ⟨f, hf⟩ : ∃ f, i.file = some f := by cases e : i.file; exact absurd (.inl e) n; exact ⟨_, rfl⟩
    have nf : f ≠ [] := fun e => n (.inr (by rw [hf, e]))
    obtain ⟨h3, h4⟩ := h2 f hf nf
    obtain ⟨g3, g4⟩ := g2 f hf nf
    by_cases z : i.sym = none ∧ i.bias = 0
    · rw [h3 z, g3 z]
    · let r : UInt64 := if i.sym = none then i.bias else i.addr
      have r1 : i.sym = none → r = i.bias := fun e => if_pos e
      have r2 : i.sym ≠ none → r = i.addr := fun e => if_neg e
      obtain ⟨d, a1, a2, a3⟩ := h4 z r r1 r2
      obtain ⟨e, b1, b2, b3⟩ := g4 z r r1 r2
      have : d = e := by
        by_cases l : r.toNat ≤ p.toNat
        · exact writes_one (a1 l) (b1 l)
        · exact writes_one (a2 (by omega)) (b2 (by omega))
      rw [a3, b3, this]
theorem symbols_one {info : UInt64 → Info} {l : List UInt64} {a b : List Nat} : SymbolsAt info l a → SymbolsAt info l b → a = b := by
  rintro ⟨x, h1, rfl, h2⟩ ⟨y, g1, rfl, g2⟩
  congr 1
  apply List.ext_getElem? ; intro k
  by_cases q : k < l.length
  · have hx : x[k]? = some x[k] := List.getElem?_eq_getElem (by omega)
    have hy : y[k]? = some y[k] := List.getElem?_eq_getElem (by omega)
    rw [hx, hy, symbol_one (h2 k _ _ (List.getElem?_eq_getElem q) hx) (g2 k _ _ (List.getElem?_eq_getElem q) hy)]
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
theorem name_one {M : Memory} {t : UInt64} {a b : List Nat} (h : NameAt M t a) (g : NameAt M t b) : a = b := by
  by_cases n : (M.thread t).name = none ∨ (M.thread t).name = some []
  · rw [h.1 n, g.1 n]
  · obtain ⟨f, hf⟩ : ∃ f, (M.thread t).name = some f := by cases e : (M.thread t).name; exact absurd (.inl e) n; exact ⟨_, rfl⟩
    have nf : f ≠ [] := fun e => n (.inr (by rw [hf, e]))
    rw [h.2 f hf nf, g.2 f hf nf]
theorem id_one {M : Memory} {t : UInt64} {c : Bool} {a b : List Nat} : IdAt M t c a → IdAt M t c b → a = b := by
  rintro ⟨d, n, h1, h2, h3, rfl⟩ ⟨e, m, g1, g2, g3, rfl⟩
  have : n = m := by
    by_cases q : IdFreed (M.thread t).id
    · rw [h2 q, g2 q]
    · exact name_one (h3 q) (g3 q)
  rw [writes_one h1 g1, this]

/-! ### More than 100 frames -/
/-- The n-th frame behind f -/
def back (M : Memory) (f : UInt64) : Nat → UInt64 | 0 => f | n + 1 => (M.frame (back M f n)).previous
/-- When a stack has more frames than are written, the text says so with the words that the source has for it. -/
def Told : Prop := ∀ M t, Sane M → ¬ThreadFreed M t → (∀ n ≤ 100, ¬PtrFreed (back M (M.thread t).frame n)) → u8 "plus " <:+: bytes (fns.traceback M t).2
/-- A function that has called itself without an end: `File "a", line 7 in f` -/
def endless : Memory where
  thread _ := ⟨5000, 1, 2000, 0, none⟩
  frame _ := ⟨false, some ⟨some ⟨[97], true⟩, some ⟨[102], true⟩, fun _ => 7⟩, 0, 2000⟩
  interp _ := ⟨1000, false⟩
  this := 1000
  main := 5000
theorem told_refuted : ¬Told := fun h => by
  have q := h endless 1000 (by intro _ c t e; cases e; rintro (e | e) <;> cases e <;> decide) (fun h => absurd (freed_iff.2 h) (by decide +kernel))
    (fun n _ => by
      have : back endless (endless.thread 1000).frame n = 2000 := by cases n <;> rfl
      rw [this]; exact fun h => absurd (ptr_iff.2 h) (by decide +kernel))
  have m : (112 : Nat) ∈ bytes (fns.traceback endless 1000).2 := q.subset (by decide +kernel)
  have c : (bytes (fns.traceback endless 1000).2).all (fun c => c != 112) = true := by decide +kernel
  have := List.all_eq_true.1 c 112 m
  exact absurd this (by decide)
end PyLean.CoreLibs.Tbd
