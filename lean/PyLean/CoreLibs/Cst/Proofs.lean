import PyLean.CoreLibs.Cst.Laws
import PyLean.CoreLibs.Ccd.Proofs

/-! Cst: the functions as they are written have the laws, and the laws leave one answer. -/

namespace PyLean.CoreLibs.Cst
open PyLean.CoreLibs.Flp (T cs)
open PyLean.CoreLibs.Cwx (Err)

/-! ### _PyCode_GetVarCounts() -/
theorem arg_bits (k : Nat) : (k &&& 0x0e ≠ 0) ↔ isArg k = true := by
  unfold isArg
  constructor
  · intro h
    apply Classical.byContradiction; intro g
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at g
    apply h; apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.zero_testBit]
    match i with
    | 0 => simp
    | 1 => rw [g.1.1]; rfl
    | 2 => rw [g.1.2]; rfl
    | 3 => rw [g.2]; rfl
    | n + 4 => rw [Nat.testBit_lt_two_pow (x := 0x0e) (by have : 2 ^ (n + 4) = 2 ^ n * 16 := by rw [Nat.pow_add]
                                                          have := Nat.one_le_two_pow (n := n); omega), Bool.and_false]
  · intro h g
    have b : ∀ i, (k.testBit i && (0x0e : Nat).testBit i) = false := fun i => by rw [← Nat.testBit_and, g, Nat.zero_testBit]
    have b1 := b 1; have b2 := b 2; have b3 := b 3
    rw [show (0x0e : Nat).testBit 1 = true from by decide, Bool.and_true] at b1
    rw [show (0x0e : Nat).testBit 2 = true from by decide, Bool.and_true] at b2
    rw [show (0x0e : Nat).testBit 3 = true from by decide, Bool.and_true] at b3
    rw [b1, b2, b3] at h; cases h
/-- One round of the loop, with the bits as Booleans -/
def round (k : Nat) (r : Locals × Int) : Locals × Int := kinds_ [k] r.1 r.2
theorem kinds_cons (k : Nat) (ks : List Nat) (l : Locals) (f : Int) : kinds_ (k :: ks) l f = kinds_ ks (round k (l, f)).1 (round k (l, f)).2 := by
  simp only [round, kinds_]
  repeat' split
  all_goals rfl
theorem round_eq (k : Nat) (l : Locals) (f : Int) : round k (l, f) =
    if k.testBit 7 then (l, f + 1) else
    let i (b : Bool) : Int := if b then 1 else 0
    let a := isArg k; let b1 := k.testBit 1; let b2 := k.testBit 2; let b3 := k.testBit 3; let b4 := k.testBit 4; let b6 := k.testBit 6
    (⟨l.total + 1, l.args + i a, l.posonly + i (!b3 && b1 && !b2), l.posorkw + i (!b3 && b1 && b2), l.kwonly + i (!b3 && !b1 && b2),
      if b3 && b1 then 1 else l.varargs, if b3 && !b1 then 1 else l.varkwargs, l.pure + i (!a && !b6), l.cells + i b6, l.cellArgs + i (a && b6), l.cellOthers + i (!a && b6),
      l.hidden + i (!a && b4), l.hiddenPure + i (!a && !b6 && b4), l.hiddenCells + i (!a && b6 && b4)⟩, f) := by
  have h7 : (k &&& 0x80 ≠ 0) = (k.testBit 7 = true) := propext (Flp.and_pow k 7)
  have h6 : (k &&& 0x40 ≠ 0) = (k.testBit 6 = true) := propext (Flp.and_pow k 6)
  have h4 : (k &&& 0x10 ≠ 0) = (k.testBit 4 = true) := propext (Flp.and_pow k 4)
  have h3 : (k &&& 0x08 ≠ 0) = (k.testBit 3 = true) := propext (Flp.and_pow k 3)
  have h2 : (k &&& 0x04 ≠ 0) = (k.testBit 2 = true) := propext (Flp.and_pow k 2)
  have h1 : (k &&& 0x02 ≠ 0) = (k.testBit 1 = true) := propext (Flp.and_pow k 1)
  have ha : (k &&& 0x0e ≠ 0) = (isArg k = true) := propext (arg_bits k)
  have hi : isArg k = (k.testBit 1 || k.testBit 2 || k.testBit 3) := rfl
  simp only [round, kinds_, h7, h6, h4, h3, h2, h1, ha, hi]
  cases k.testBit 7 <;> cases k.testBit 6 <;> cases k.testBit 4 <;> cases k.testBit 3 <;> cases k.testBit 2 <;> cases k.testBit 1 <;> simp
theorem num_cons (k : Nat) (ks : List Nat) (p : Nat → Bool) : num (k :: ks) p = (if (!k.testBit 7 && p k) = true then 1 else 0) + num ks p := by
  unfold num; rw [List.filter_cons]; split
  · rw [List.length_cons]; omega
  · omega
theorem field_ok (g : Locals → Int) (p : Nat → Bool) (h : ∀ k l f, g (round k (l, f)).1 = g l + if (!k.testBit 7 && p k) = true then 1 else 0) :
    ∀ ks l f, g (kinds_ ks l f).1 = g l + num ks p
  | [], l, f => by simp [kinds_, num]
  | k :: ks, l, f => by rw [kinds_cons, field_ok g p h ks, h, num_cons]; omega
theorem flag_ok (g : Locals → Int) (p : Nat → Bool) (h : ∀ k l f, g (round k (l, f)).1 = if (!k.testBit 7 && p k) = true then 1 else g l) :
    ∀ ks l f, g (kinds_ ks l f).1 = if (ks.any fun k => !k.testBit 7 && p k) = true then 1 else g l
  | [], l, f => by simp [kinds_]
  | k :: ks, l, f => by
    rw [kinds_cons, flag_ok g p h ks, h, List.any_cons]
    cases (!k.testBit 7 && p k) <;> cases (ks.any fun k => !k.testBit 7 && p k) <;> rfl
theorem free_ok : ∀ ks l f, (kinds_ ks l f).2 = f + ((ks.filter (·.testBit 7)).length : Nat)
  | [], l, f => by simp [kinds_]
  | k :: ks, l, f => by
    rw [kinds_cons, free_ok ks, round_eq, List.filter_cons]
    cases k.testBit 7
    · simp
    · simp; omega
theorem varCounts_ok (kinds : List Nat) (names : Nat) : Tally kinds names (varCounts_ kinds names) := by
  have z (g : Locals → Int) (p : Nat → Bool) (e : g {} = 0) (h : ∀ k l f, g (round k (l, f)).1 = g l + if (!k.testBit 7 && p k) = true then 1 else 0) : g (kinds_ kinds {} 0).1 = num kinds p := by
    rw [field_ok g p h, e]; omega
  constructor
  case free => show (kinds_ kinds {} 0).2 = _; rw [free_ok]; omega
  case varargs => exact flag_ok (·.varargs) _ (fun k l f => by rw [round_eq]; cases k.testBit 7 <;> simp) kinds {} 0
  case varkwargs => exact flag_ok (·.varkwargs) _ (fun k l f => by rw [round_eq]; cases k.testBit 7 <;> simp) kinds {} 0
  case unbound => rfl
  case total => show (_ + _ + _ : Int) = _; simp only [varCounts_]; omega
  case locals => exact z (·.total) _ rfl fun k l f => by rw [round_eq]; cases k.testBit 7 <;> simp
  case args => exact z (·.args) _ rfl fun k l f => by rw [round_eq]; cases k.testBit 7 <;> simp
  case posonly => exact z (·.posonly) _ rfl fun k l f => by rw [round_eq]; cases k.testBit 7 <;> simp
  case posorkw => exact z (·.posorkw) _ rfl fun k l f => by rw [round_eq]; cases k.testBit 7 <;> simp
  case kwonly => exact z (·.kwonly) _ rfl fun k l f => by rw [round_eq]; cases k.testBit 7 <;> simp
  case cells => exact z (·.cells) _ rfl fun k l f => by rw [round_eq]; cases k.testBit 7 <;> simp
  case cellArgs => exact z (·.cellArgs) _ rfl fun k l f => by rw [round_eq]; cases k.testBit 7 <;> simp
  case cellOthers => exact z (·.cellOthers) _ rfl fun k l f => by rw [round_eq]; cases k.testBit 7 <;> simp
  case pure => exact z (·.pure) _ rfl fun k l f => by rw [round_eq]; cases k.testBit 7 <;> simp
  case hidden => exact z (·.hidden) _ rfl fun k l f => by rw [round_eq]; cases k.testBit 7 <;> simp
  case hiddenPure => exact z (·.hiddenPure) _ rfl fun k l f => by rw [round_eq]; cases k.testBit 7 <;> simp
  case hiddenCells => exact z (·.hiddenCells) _ rfl fun k l f => by rw [round_eq]; cases k.testBit 7 <;> simp
theorem tally_one {kinds : List Nat} {names : Nat} {c d : Counts} (a : Tally kinds names c) (b : Tally kinds names d) : c = d := by
  obtain ⟨ct, ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14⟩, cf, cu⟩ := c
  obtain ⟨dt, ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14⟩, df, du⟩ := d
  have h1 := a.locals.trans b.locals.symm; have h2 := a.args.trans b.args.symm; have h3 := a.posonly.trans b.posonly.symm
  have h4 := a.posorkw.trans b.posorkw.symm; have h5 := a.kwonly.trans b.kwonly.symm; have h6 := a.varargs.trans b.varargs.symm
  have h7 := a.varkwargs.trans b.varkwargs.symm; have h8 := a.pure.trans b.pure.symm; have h9 := a.cells.trans b.cells.symm
  have h10 := a.cellArgs.trans b.cellArgs.symm; have h11 := a.cellOthers.trans b.cellOthers.symm; have h12 := a.hidden.trans b.hidden.symm
  have h13 := a.hiddenPure.trans b.hiddenPure.symm; have h14 := a.hiddenCells.trans b.hiddenCells.symm
  have hf := a.free.trans b.free.symm; have hu := a.unbound.trans b.unbound.symm
  have ta := a.total; have tb := b.total
  dsimp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 hf hu ta tb
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 hf hu
  rw [ta, tb]

/-! ### The loop over the instructions, as one over what they read -/
section
variable {N : Type} [DecidableEq N] (co : Code N) (gns bns : Option (N → Bool))
def run : List (Bool × N) → Sets N → Unbound → Int → Option (Unbound × Int) × Sets N
  | [], s, u, d => (some (u, d), s)
  | (true, n) :: l, s, u, d =>
    if s.attrs n then run l s u d else
    if co.room true s.attrs n = false then (none, { s with attrs := add s.attrs n }) else
    run l { s with attrs := add s.attrs n } { u with total := u.total + 1, attrs := u.attrs + 1 } (if s.globals n then d + 1 else d)
  | (false, n) :: l, s, u, d =>
    if s.globals n then run l s u d else
    if co.room false s.globals n = false then (none, { s with globals := add s.globals n }) else
    let u := { u with total := u.total + 1, globals := u.globals + 1 }
    let u := if within gns n then { u with known := u.known + 1 } else if within bns n then { u with builtin := u.builtin + 1 } else { u with neither := u.neither + 1 }
    run l { s with globals := add s.globals n } u (if s.attrs n then d + 1 else d)
theorem loop_run : ∀ n i, co.len ≤ i + n → Ccd.Starts co.caches co.base co.len i →
    ∃ at_ : List Nat, at_.Pairwise (· < ·) ∧ (∀ j, j ∈ at_ ↔ Ccd.Starts co.caches co.base co.len j ∧ i ≤ j ∧ j < co.len) ∧
      ∀ s u d, unboundLoop_ co gns bns n i s u d = run co gns bns (at_.filterMap (reading co)) s u d
  | 0, i, h, _ => ⟨[], .nil, fun j => ⟨fun a => (nomatch a), fun a => by omega⟩, fun _ _ _ => rfl⟩
  | n + 1, i, h, st => by
    by_cases c : i < co.len
    · obtain ⟨at_, o, m, e⟩ := loop_run n (i + co.caches (co.base i).1 + 1) (by omega) (.next st c)
      refine ⟨i :: at_, List.pairwise_cons.2 ⟨fun j hj => ?_, o⟩, fun j => ?_, fun s u d => ?_⟩
      · have := ((m j).1 hj).2.1; omega
      · rw [List.mem_cons, m]
        constructor
        · rintro (a | a)
          · subst a; exact ⟨st, Nat.le_refl _, c⟩
          · exact ⟨a.1, by omega, a.2.2⟩
        · intro a
          by_cases x : j = i
          · exact .inl x
          · exact .inr ⟨a.1, Ccd.gap (i + j) i j (Nat.le_refl _) st a.1 (by omega), a.2.2⟩
      · rw [unboundLoop_, if_pos c]; dsimp only
        rw [show i + (1 + co.caches (co.base i).1) = i + co.caches (co.base i).1 + 1 by omega, List.filterMap_cons]
        have sh : (co.base i).2 >>> 1 = (co.base i).2 / 2 := by rw [Nat.shiftRight_eq_div_pow]
        by_cases x : (co.base i).1 = 79
        · have r : reading co i = some (true, co.name ((co.base i).2 / 2)) := by rw [reading, if_pos x]
          rw [if_pos x, r]; dsimp only; rw [run, sh]
          simp only [e]
        · by_cases y : (co.base i).1 = 91
          · have r : reading co i = some (false, co.name ((co.base i).2 / 2)) := by rw [reading, if_neg x, if_pos y]
            rw [if_neg x, if_pos y, r]; dsimp only; rw [run, sh]
            simp only [e]; rfl
          · have r : reading co i = none := by rw [reading, if_neg x, if_neg y]
            rw [if_neg x, if_neg y, r]; exact e s u d
    · refine ⟨[], .nil, fun j => ⟨fun a => (nomatch a), fun a => by omega⟩, fun _ _ _ => ?_⟩
      rw [unboundLoop_, if_neg c]; rfl
theorem loop_reads : ∃ l, Reads co l ∧ ∀ s u d, unboundLoop_ co gns bns co.len 0 s u d = run co gns bns l s u d := by
  obtain ⟨at_, o, m, e⟩ := loop_run co gns bns co.len 0 (by omega) .first
  exact ⟨_, ⟨at_, o, fun i => (m i).trans ⟨fun a => ⟨a.1, a.2.2⟩, fun a => ⟨a.1, Nat.zero_le _, a.2⟩⟩, rfl⟩, e⟩
theorem sorted_one : ∀ a b : List Nat, a.Pairwise (· < ·) → b.Pairwise (· < ·) → (∀ i, i ∈ a ↔ i ∈ b) → a = b
  | [], [], _, _, _ => rfl
  | [], y :: b, _, _, h => nomatch (h y).2 (List.mem_cons_self ..)
  | x :: a, [], _, _, h => nomatch (h x).1 (List.mem_cons_self ..)
  | x :: a, y :: b, p, q, h => by
    have p := List.pairwise_cons.1 p; have q := List.pairwise_cons.1 q
    have e : x = y := by
      rcases List.mem_cons.1 ((h x).1 (List.mem_cons_self ..)) with e | e
      · exact e
      · rcases List.mem_cons.1 ((h y).2 (List.mem_cons_self ..)) with e' | e'
        · exact e'.symm
        · have := q.1 x e; have := p.1 y e'; omega
    subst e
    rw [sorted_one a b p.2 q.2 fun i => ?_]
    have hi := h i
    rw [List.mem_cons, List.mem_cons] at hi
    constructor
    · intro m
      rcases hi.1 (.inr m) with e | e
      · have := p.1 i m; omega
      · exact e
    · intro m
      rcases hi.2 (.inr m) with e | e
      · have := q.1 i m; omega
      · exact e
omit [DecidableEq N] in
theorem reads_one {l l' : List (Bool × N)} (a : Reads co l) (b : Reads co l') : l = l' := by
  obtain ⟨x, o, m, e⟩ := a; obtain ⟨y, o', m', e'⟩ := b
  rw [e, e', sorted_one x y o o' fun i => (m i).trans (m' i).symm]
end
section
variable {N : Type} [DecidableEq N] {co : Code N} {gns bns : Option (N → Bool)}
theorem after_nil (s : Sets N) : after s [] = s := by simp [after]
theorem after_attr (s : Sets N) (l : List (Bool × N)) (n : N) : after s (l ++ [(true, n)]) = { after s l with attrs := add (after s l).attrs n } := by
  simp only [after, add, Sets.mk.injEq]
  refine ⟨funext fun x => by simp, funext fun x => ?_⟩
  by_cases h : x = n
  · subst h; simp [add]
  · have b : (x == n) = false := by simp [h]
    simp [h, b, add]
theorem after_global (s : Sets N) (l : List (Bool × N)) (n : N) : after s (l ++ [(false, n)]) = { after s l with globals := add (after s l).globals n } := by
  simp only [after, add, Sets.mk.injEq]
  refine ⟨funext fun x => ?_, funext fun x => by simp⟩
  by_cases h : x = n
  · subst h; simp [add]
  · have b : (x == n) = false := by simp [h]
    simp [h, b, add]
theorem after_had (s : Sets N) (l : List (Bool × N)) (r : Bool × N) (h : had (after s l) r = true) : after s (l ++ [r]) = after s l := by
  obtain ⟨b, n⟩ := r
  cases b with
  | true =>
    have h : (after s l).attrs n = true := h
    have g : add (after s l).attrs n = (after s l).attrs := by
      funext x; unfold add
      by_cases e : x = n
      · subst e; rw [h]; rfl
      · simp [e]
    rw [after_attr, g]
  | false =>
    have h : (after s l).globals n = true := h
    have g : add (after s l).globals n = (after s l).globals := by
      funext x; unfold add
      by_cases e : x = n
      · subst e; rw [h]; rfl
      · simp [e]
    rw [after_global, g]
/-- One more member of the filter counts once when it is in the list. -/
theorem filter_add (p : N → Bool) (n : N) (h : p n = false) : ∀ l : List N, l.Nodup → (l.filter (add p n)).length = (l.filter p).length + if n ∈ l then 1 else 0
  | [], _ => rfl
  | x :: l, d => by
    have d := List.nodup_cons.1 d
    have ih := filter_add p n h l d.2
    rw [List.filter_cons, List.filter_cons]
    by_cases e : x = n
    · subst e
      have : add p x x = true := by simp [add]
      rw [if_pos this, h, if_neg (by decide), if_pos (List.mem_cons_self ..), List.length_cons, ih, if_neg d.1]
    · have t : add p n x = p x := by simp [add, e]
      have m : (n ∈ x :: l) = (n ∈ l) := by rw [List.mem_cons]; exact propext ⟨fun a => a.resolve_left fun a => e a.symm, .inr⟩
      rw [t]; simp only [m]
      cases p x <;> simp only [if_true, Bool.false_eq_true, if_false, List.length_cons] <;> omega
theorem nodup_snoc {l : List N} {n : N} (a : l.Nodup) (b : n ∉ l) : (l ++ [n]).Nodup := by
  rw [List.nodup_append]
  exact ⟨a, by simp, fun x hx y hy e => by rw [List.mem_singleton] at hy; subst hy; subst e; exact b hx⟩
theorem had_false_attr {s : Sets N} {l : List (Bool × N)} {n : N} (h : (after s l).attrs n = false) : s.attrs n = false ∧ (true, n) ∉ l := by
  simpa [after] using h
theorem had_false_global {s : Sets N} {l : List (Bool × N)} {n : N} (h : (after s l).globals n = false) : s.globals n = false ∧ (false, n) ∉ l := by
  simpa [after] using h
theorem found_had {s : Sets N} {l : List (Bool × N)} {u : Unbound} {d : Int} {r : Bool × N} (f : Found gns bns s l u d) (h : had (after s l) r = true) : Found gns bns s (l ++ [r]) u d := by
  obtain ⟨as, gs, a, b, ma, mg, eu, ed⟩ := f
  obtain ⟨b', n⟩ := r
  refine ⟨as, gs, a, b, fun x => ?_, fun x => ?_, eu, by rw [after_had s l _ h]; exact ed⟩
  · rw [ma, List.mem_append, List.mem_singleton]
    constructor
    · exact fun y => ⟨.inl y.1, y.2⟩
    · rintro ⟨y | y, z⟩
      · exact ⟨y, z⟩
      · cases y
        have h : (after s l).attrs n = true := h
        simp only [after, z, Bool.false_or, decide_eq_true_eq] at h; exact ⟨h, z⟩
  · rw [mg, List.mem_append, List.mem_singleton]
    constructor
    · exact fun y => ⟨.inl y.1, y.2⟩
    · rintro ⟨y | y, z⟩
      · exact ⟨y, z⟩
      · cases y
        have h : (after s l).globals n = true := h
        simp only [after, z, Bool.false_or, decide_eq_true_eq] at h; exact ⟨h, z⟩
theorem found_attr {s : Sets N} {l : List (Bool × N)} {u : Unbound} {d : Int} {n : N} (f : Found gns bns s l u d) (h : (after s l).attrs n = false) :
    Found gns bns s (l ++ [(true, n)]) { u with total := u.total + 1, attrs := u.attrs + 1 } (if (after s l).globals n then d + 1 else d) := by
  obtain ⟨as, gs, a, b, ma, mg, eu, ed⟩ := f
  have hf := had_false_attr h
  refine ⟨as ++ [n], gs, nodup_snoc a fun m => hf.2 ((ma n).1 m).1, b, fun x => ?_, fun x => ?_, ?_, ?_⟩
  · simp only [List.mem_append, List.mem_singleton, ma, Prod.mk.injEq, true_and]
    constructor
    · rintro (y | y)
      · exact ⟨.inl y.1, y.2⟩
      · subst y; exact ⟨.inr rfl, hf.1⟩
    · rintro ⟨y | y, z⟩
      · exact .inl ⟨y, z⟩
      · exact .inr y
  · simp [mg]
  · rw [eu]; simp only [Unbound.mk.injEq, List.length_append, List.length_singleton, Int.natCast_add, and_true, true_and]; constructor <;> omega
  · rw [after_attr, ed, List.filter_append, List.length_append]
    dsimp only
    cases g : (after s l).globals n <;> simp [g] <;> omega
theorem found_global {s : Sets N} {l : List (Bool × N)} {u : Unbound} {d : Int} {n : N} (f : Found gns bns s l u d) (h : (after s l).globals n = false) :
    Found gns bns s (l ++ [(false, n)])
      (let u := { u with total := u.total + 1, globals := u.globals + 1 }
       if within gns n then { u with known := u.known + 1 } else if within bns n then { u with builtin := u.builtin + 1 } else { u with neither := u.neither + 1 })
      (if (after s l).attrs n then d + 1 else d) := by
  obtain ⟨as, gs, a, b, ma, mg, eu, ed⟩ := f
  have hf := had_false_global h
  refine ⟨as, gs ++ [n], a, nodup_snoc b fun m => hf.2 ((mg n).1 m).1, fun x => ?_, fun x => ?_, ?_, ?_⟩
  · simp [ma]
  · simp only [List.mem_append, List.mem_singleton, mg, Prod.mk.injEq, true_and]
    constructor
    · rintro (y | y)
      · exact ⟨.inl y.1, y.2⟩
      · subst y; exact ⟨.inr rfl, hf.1⟩
    · rintro ⟨y | y, z⟩
      · exact .inl ⟨y, z⟩
      · exact .inr y
  · rw [eu]
    cases g : within gns n <;> cases g' : within bns n <;> simp [List.filter_append, g, g'] <;> omega
  · have x := filter_add (after s l).globals n h as a
    have t : (after s l).attrs n = (s.attrs n || decide (n ∈ as)) := by
      simp only [after, ma]; cases s.attrs n <;> simp
    have y : s.attrs n = true → n ∉ as := fun e m => by rw [((ma n).1 m).2] at e; cases e
    rw [after_global, ed, List.filter_append, List.length_append, t]
    dsimp only
    rw [x]
    cases g : s.attrs n
    · by_cases m : n ∈ as <;> simp [g, m] <;> omega
    · have := y g; simp [g, this]; omega
theorem fine_snoc {s : Sets N} {l : List (Bool × N)} {r : Bool × N} (f : Fine co s l) (h : had (after s l) r = false → fits co s l r = true) : Fine co s (l ++ [r]) := by
  intro p x q e
  rcases List.eq_nil_or_concat q with z | ⟨q', y, z⟩
  · subst z
    have := List.append_inj' e rfl
    obtain ⟨e1, e2⟩ := this; cases e2; subst e1; exact h
  · subst z
    rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at e
    exact f p x q' (List.append_inj' e rfl).1
theorem run_ok {s : Sets N} : ∀ (rest dn : List (Bool × N)) (u : Unbound) (d : Int), Fine co s dn → Found gns bns s dn u d →
    (∃ u' d', run co gns bns rest (after s dn) u d = (some (u', d'), after s (dn ++ rest)) ∧ Fine co s (dn ++ rest) ∧ Found gns bns s (dn ++ rest) u' d') ∨
    (∃ p r q, rest = p ++ r :: q ∧ run co gns bns rest (after s dn) u d = (none, after s (dn ++ p ++ [r])) ∧ Fine co s (dn ++ p) ∧ had (after s (dn ++ p)) r = false ∧ fits co s (dn ++ p) r = false)
  | [], dn, u, d, f, g => .inl ⟨u, d, by rw [List.append_nil]; rfl, by rwa [List.append_nil], by rwa [List.append_nil]⟩
  | r :: rest, dn, u, d, f, g => by
    have next : ∀ u' d' s', after s (dn ++ [r]) = s' → run co gns bns (r :: rest) (after s dn) u d = run co gns bns rest s' u' d' → Fine co s (dn ++ [r]) → Found gns bns s (dn ++ [r]) u' d' →
        (∃ u' d', run co gns bns (r :: rest) (after s dn) u d = (some (u', d'), after s (dn ++ r :: rest)) ∧ Fine co s (dn ++ r :: rest) ∧ Found gns bns s (dn ++ r :: rest) u' d') ∨
        (∃ p x q, r :: rest = p ++ x :: q ∧ run co gns bns (r :: rest) (after s dn) u d = (none, after s (dn ++ p ++ [x])) ∧ Fine co s (dn ++ p) ∧ had (after s (dn ++ p)) x = false ∧ fits co s (dn ++ p) x = false) := by
      intro u' d' s' es e f' g'
      subst es
      rw [e]
      have ap : ∀ t, dn ++ [r] ++ t = dn ++ r :: t := fun t => by rw [List.append_assoc]; rfl
      rcases run_ok rest (dn ++ [r]) u' d' f' g' with h | ⟨p, x, q, e1, h⟩
      · rw [ap] at h; exact .inl h
      · rw [ap] at h; exact .inr ⟨r :: p, x, q, by rw [e1]; rfl, h⟩
    have stop : run co gns bns (r :: rest) (after s dn) u d = (none, after s (dn ++ [r])) → had (after s dn) r = false → fits co s dn r = false →
        ∃ p x q, r :: rest = p ++ x :: q ∧ run co gns bns (r :: rest) (after s dn) u d = (none, after s (dn ++ p ++ [x])) ∧ Fine co s (dn ++ p) ∧ had (after s (dn ++ p)) x = false ∧ fits co s (dn ++ p) x = false := by
      intro a b c; exact ⟨[], r, rest, rfl, by rwa [List.append_nil], by rwa [List.append_nil], by rwa [List.append_nil], by rwa [List.append_nil]⟩
    cases h : had (after s dn) r with
    | true =>
      refine next u d _ (after_had s dn r h) ?_ (fine_snoc f fun x => by rw [h] at x; cases x) (found_had g h)
      obtain ⟨b, n⟩ := r
      cases b with
      | true => exact if_pos h
      | false => exact if_pos h
    | false =>
      obtain ⟨b, n⟩ := r
      cases b with
      | true =>
        have h' : (after s dn).attrs n = false := h
        have h'' : ¬(after s dn).attrs n = true := by rw [h']; decide
        cases m : co.room true (after s dn).attrs n with
        | false => refine .inr (stop ?_ h m); rw [run, if_neg h'', if_pos m, after_attr]
        | true => exact next _ _ _ (after_attr s dn n) (by rw [run, if_neg h'', if_neg (by rw [m]; decide)]) (fine_snoc f fun _ => m) (found_attr g h')
      | false =>
        have h' : (after s dn).globals n = false := h
        have h'' : ¬(after s dn).globals n = true := by rw [h']; decide
        cases m : co.room false (after s dn).globals n with
        | false => refine .inr (stop ?_ h m); rw [run, if_neg h'', if_pos m, after_global]
        | true => exact next _ _ _ (after_global s dn n) (by rw [run, if_neg h'', if_neg (by rw [m]; decide)]) (fine_snoc f fun _ => m) (found_global g h')
theorem found_nil (s : Sets N) : Found gns bns s [] {} 0 := ⟨[], [], .nil, .nil, by simp, by simp, rfl, rfl⟩
theorem fine_nil (s : Sets N) : Fine co s [] := fun p r q e => by cases p <;> cases e
theorem loop_ok (s : Sets N) : (∃ u d s', unboundLoop_ co gns bns co.len 0 s {} 0 = (some (u, d), s') ∧ Done co gns bns s u d s') ∨ ∃ s', unboundLoop_ co gns bns co.len 0 s {} 0 = (none, s') ∧ Stuck co s s' := by
  obtain ⟨l, r, e⟩ := loop_reads co gns bns
  have h := run_ok (co := co) (gns := gns) (bns := bns) (s := s) l [] {} 0 (fine_nil s) (found_nil s)
  rw [after_nil] at h
  rw [e]
  rcases h with ⟨u, d, a, b, c⟩ | ⟨p, x, q, e1, a, b, c, d⟩
  · exact .inl ⟨u, d, _, a, l, r, b, c, rfl⟩
  · exact .inr ⟨_, a, p, x, q, e1 ▸ r, b, c, d, rfl⟩
theorem unbound_ok (s : Sets N) (c : Option Unbound) (d : Option Int) : ∃ s', (Stuck co s s' ∧ unbound_ co gns bns s c d = (-1, c, d, s')) ∨
    ∃ u m, Done co gns bns s u m s' ∧ unbound_ co gns bns s c d = (0, c.map fun _ => u, d.map fun _ => m, s') := by
  unfold unbound_
  rcases loop_ok (co := co) (gns := gns) (bns := bns) s with ⟨u, m, s', e, h⟩ | ⟨s', e, h⟩
  · rw [e]; exact ⟨s', .inr ⟨u, m, h, rfl⟩⟩
  · rw [e]; exact ⟨s', .inl ⟨h, rfl⟩⟩

/-! ### One answer -/
theorem len_one {p : N → Bool} {a b : List N} (x : a.Nodup) (y : b.Nodup) (h : ∀ n, n ∈ a ↔ n ∈ b) : (a.filter p).length = (b.filter p).length ∧ a.length = b.length := by
  have q : a.Perm b := (List.perm_ext_iff_of_nodup x y).2 h
  exact ⟨(q.filter p).length_eq, q.length_eq⟩
theorem found_one {s : Sets N} {l : List (Bool × N)} {u u' : Unbound} {d d' : Int} (a : Found gns bns s l u d) (b : Found gns bns s l u' d') : u = u' ∧ d = d' := by
  obtain ⟨as, gs, x, y, ma, mg, eu, ed⟩ := a
  obtain ⟨as', gs', x', y', ma', mg', eu', ed'⟩ := b
  have ha (p) := len_one (p := p) x x' fun n => (ma n).trans (ma' n).symm
  have hg (p) := len_one (p := p) y y' fun n => (mg n).trans (mg' n).symm
  rw [eu, eu', ed, ed', (ha fun _ => true).2, (hg fun _ => true).2, (ha _).1, (hg s.attrs).1, (hg (within gns)).1, (hg fun n => !within gns n && within bns n).1, (hg fun n => !within gns n && !within bns n).1]
  exact ⟨rfl, rfl⟩
theorem done_one {s s1 s2 : Sets N} {u u' : Unbound} {d d' : Int} (a : Done co gns bns s u d s1) (b : Done co gns bns s u' d' s2) : u = u' ∧ d = d' ∧ s1 = s2 := by
  obtain ⟨l, r, _, f, e⟩ := a; obtain ⟨l', r', _, f', e'⟩ := b
  cases reads_one co r r'
  exact ⟨(found_one f f').1, (found_one f f').2, e.trans e'.symm⟩
theorem done_stuck {s s1 s2 : Sets N} {u : Unbound} {d : Int} (a : Done co gns bns s u d s1) (b : Stuck co s s2) : False := by
  obtain ⟨l, r, f, _⟩ := a; obtain ⟨p, x, q, r', _, h, m, _⟩ := b
  cases reads_one co r r'
  rw [f p x q rfl h] at m; cases m
theorem stuck_one {s s1 s2 : Sets N} (a : Stuck co s s1) (b : Stuck co s s2) : s1 = s2 := by
  obtain ⟨p, x, q, r, f, h, m, e⟩ := a; obtain ⟨p', x', q', r', f', h', m', e'⟩ := b
  have o := reads_one co r r'
  rcases List.append_eq_append_iff.1 o with ⟨t, e1, e2⟩ | ⟨t, e1, e2⟩
  · cases t with
    | nil => cases e2; rw [e, e', e1, List.append_nil]
    | cons y t => cases e2; rw [f' p x t e1 h] at m; cases m
  · cases t with
    | nil => cases e2; rw [e, e', e1, List.append_nil]
    | cons y t => cases e2; rw [f p' x' t e1 h'] at m'; cases m'
end

/-! ### _PyCode_SetUnboundVarCounts() and what uses it -/
section
variable {N O S : Type} [DecidableEq N] {W : World O S} {co : Code N}
theorem prep_ok (t : String) (a : Arg N O) (x : S) : (∃ e y, prep_ W (cs t) a x = (.error e, y) ∧ Refused W t a x e y) ∨ ∃ m y, prep_ W (cs t) a x = (.ok m, y) ∧ Taken W a x m y := by
  cases a with
  | null =>
    unfold prep_
    cases h : W.newSet x with
    | mk b y => cases b with
      | false => exact .inl ⟨_, y, rfl, .inr ⟨rfl, h, rfl⟩⟩
      | true => exact .inr ⟨_, y, rfl, .inr ⟨rfl, rfl, h⟩⟩
  | set m => exact .inr ⟨m, x, rfl, .inl ⟨rfl, rfl⟩⟩
  | other o => exact .inl ⟨_, _, rfl, .inl ⟨o, rfl, rfl⟩⟩
theorem setUnbound_ok (c : Counts) (gn an : Arg N O) (gns bns : Option (N → Bool)) (x : S) : Split W co c gn an gns bns x (setUnbound_ W co c gn an gns bns x) := by
  unfold setUnbound_
  rcases prep_ok (W := W) gtext gn x with ⟨e, y, p, h⟩ | ⟨g, y, p, h⟩
  · rw [show cs "expected a set for \"globalnames\", got %R" = cs gtext from rfl, p]; exact .inl ⟨e, y, h, rfl⟩
  · rw [show cs "expected a set for \"globalnames\", got %R" = cs gtext from rfl, p]
    refine .inr ⟨g, y, h, ?_⟩
    dsimp only
    rcases prep_ok (W := W) atext an y with ⟨e, z, p, h⟩ | ⟨a, z, p, h⟩
    · rw [show cs "expected a set for \"attrnames\", got %R" = cs atext from rfl, p]; exact .inl ⟨e, z, h, rfl⟩
    · rw [show cs "expected a set for \"attrnames\", got %R" = cs atext from rfl, p]
      refine .inr ⟨a, z, h, ?_⟩
      dsimp only
      obtain ⟨s', r | ⟨u, d, r, e⟩⟩ := unbound_ok (co := co) (gns := gns) (bns := bns) ⟨g, a⟩ (some {}) (some 0)
      · rw [r.2]; refine ⟨s', .inl ⟨r.1, ?_⟩⟩
        dsimp only; rw [if_pos (by decide)]; cases gn <;> cases an <;> rfl
      · rw [e]; refine ⟨s', .inr ⟨u, d, r, ?_⟩⟩
        dsimp only [Option.map, Option.getD]; rw [if_neg (by decide)]; cases gn <;> cases an <;> rfl
theorem refused_taken {t : String} {a : Arg N O} {x y z : S} {e : Err} {m : N → Bool} (h : Refused W t a x e y) (g : Taken W a x m z) : False := by
  rcases h with ⟨o, h, _⟩ | ⟨h, h', _⟩ <;> rcases g with ⟨g, _⟩ | ⟨g, _, g'⟩
  · rw [h] at g; cases g
  · rw [h] at g; cases g
  · rw [h] at g; cases g
  · rw [h'] at g'; cases g'
theorem refused_one {t : String} {a : Arg N O} {x y z : S} {e e' : Err} (h : Refused W t a x e y) (g : Refused W t a x e' z) : e = e' ∧ y = z := by
  rcases h with ⟨o, h, h'⟩ | ⟨h, h', k⟩ <;> rcases g with ⟨o', g, g'⟩ | ⟨g, g', k'⟩
  · rw [h] at g; cases g; have := h'.trans g'.symm; cases this; exact ⟨rfl, rfl⟩
  · rw [h] at g; cases g
  · rw [h] at g; cases g
  · rw [h'] at g'; cases g'; exact ⟨k.trans k'.symm, rfl⟩
theorem taken_one {a : Arg N O} {x y z : S} {m m' : N → Bool} (h : Taken W a x m y) (g : Taken W a x m' z) : m = m' ∧ y = z := by
  rcases h with ⟨h, h'⟩ | ⟨h, h', k⟩ <;> rcases g with ⟨g, g'⟩ | ⟨g, g', k'⟩
  · rw [h] at g; cases g; exact ⟨rfl, h'.trans g'.symm⟩
  · rw [h] at g; cases g
  · rw [h] at g; cases g
  · rw [k] at k'; cases k'; exact ⟨h'.trans g'.symm, rfl⟩
theorem split_one {c : Counts} {gn an : Arg N O} {gns bns : Option (N → Bool)} {x : S} {r r'} (a : Split W co c gn an gns bns x r) (b : Split W co c gn an gns bns x r') : r = r' := by
  rcases a with ⟨e, y, h, w⟩ | ⟨g, y, h, a⟩ <;> rcases b with ⟨e', y', h', w'⟩ | ⟨g', y', h', b⟩
  · obtain ⟨p, q⟩ := refused_one h h'; subst p; subst q; exact w.trans w'.symm
  · exact (refused_taken h h').elim
  · exact (refused_taken h' h).elim
  · obtain ⟨p, q⟩ := taken_one h h'; subst p; subst q
    rcases a with ⟨e, z, h, w⟩ | ⟨a, z, h, s1, a'⟩ <;> rcases b with ⟨e', z', h', w'⟩ | ⟨b, z', h', s2, b'⟩
    · obtain ⟨p, q⟩ := refused_one h h'; subst p; subst q; exact w.trans w'.symm
    · exact (refused_taken h h').elim
    · exact (refused_taken h' h).elim
    · obtain ⟨p, q⟩ := taken_one h h'; subst p; subst q
      rcases a' with ⟨k, w⟩ | ⟨u, d, k, w⟩ <;> rcases b' with ⟨k', w'⟩ | ⟨u', d', k', w'⟩
      · cases stuck_one k k'; exact w.trans w'.symm
      · exact (done_stuck k' k).elim
      · exact (done_stuck k k').elim
      · obtain ⟨p, q, t⟩ := done_one k k'; subst p; subst q; subst t; exact w.trans w'.symm
/-- Counts of what was found are not negative, and without builtinsns there are no names of it. -/
theorem split_sign {c : Counts} {gn an : Arg N O} {gns bns : Option (N → Bool)} {x : S} {r} (a : Split W co c gn an gns bns x r) (o : r.1 = .ok ()) :
    0 ≤ r.2.1.unbound.builtin ∧ (bns = none → r.2.1.unbound.builtin = 0) := by
  rcases a with ⟨e, y, _, w⟩ | ⟨g, y, _, ⟨e, z, _, w⟩ | ⟨a, z, _, s', ⟨_, w⟩ | ⟨u, d, k, w⟩⟩⟩
  · rw [w] at o; cases o
  · rw [w] at o; cases o
  · rw [w] at o; cases o
  · rw [w]; obtain ⟨l, _, _, ⟨as, gs, _, _, _, _, eu, _⟩, _⟩ := k
    dsimp only; rw [eu]
    exact ⟨Int.natCast_nonneg _, fun e => by subst e; simp [within]⟩
theorem stateless_ok (kinds : List Nat) (names : Nat) (extra : Bool) (gn : Arg N O) (gns bns : Option (N → Bool)) (x : S) : Alone W co kinds names extra gn gns bns x (stateless_ W co kinds names extra gn gns bns x) := by
  have h := setUnbound_ok (W := W) (co := co) (varCounts_ kinds names) gn .null gns bns x
  refine ⟨_, varCounts_ok kinds names, _, h, ?_⟩
  have sg := split_sign h
  unfold stateless_
  generalize setUnbound_ W co (varCounts_ kinds names) gn .null gns bns x = q at sg
  obtain ⟨r, c, g, a, y⟩ := q
  cases r with
  | error e => exact ⟨fun e' h => (by cases h; rfl), fun h => (by cases h)⟩
  | ok v =>
    refine ⟨fun e h => (by cases h), fun _ => ?_⟩
    have sg := sg rfl
    dsimp only at sg ⊢
    cases extra with
    | true => exact ⟨fun _ => rfl, fun h => (by cases h), fun h => (by cases h), fun h => (by cases h)⟩
    | false =>
      refine ⟨fun h => (by cases h), fun _ => ?_, fun _ => ?_, fun _ => ?_⟩
      · intro f
        cases bns <;> simp [internal_, external_, tell_, f]
      · intro f k
        have f : ¬c.free > 0 := by omega
        cases bns with
        | none =>
          have k : c.unbound.known > 0 := k.elim id fun k => by cases k.1
          simp [internal_, external_, tell_, f, k]
        | some b =>
          by_cases j : c.unbound.known > 0
          · simp [internal_, external_, tell_, f, j]
          · have k := (k.resolve_left j).2
            have b : 0 < c.unbound.builtin + 1 := by omega
            simp [internal_, external_, tell_, f, j, k, b]
      · intro f k
        have f : ¬c.free > 0 := by omega
        have k1 : ¬c.unbound.known > 0 := fun j => k (.inl j)
        cases bns with
        | none =>
          have z := sg.2 rfl
          simp [internal_, external_, tell_, f, k1, z]
        | some b =>
          have k2 : ¬c.unbound.neither > 0 := fun j => k (.inr ⟨rfl, j⟩)
          simp [internal_, external_, tell_, f, k1, k2]
theorem alone_one {kinds : List Nat} {names : Nat} {extra : Bool} {gn : Arg N O} {gns bns : Option (N → Bool)} {x : S} {r r'} (a : Alone W co kinds names extra gn gns bns x r) (b : Alone W co kinds names extra gn gns bns x r') : r = r' := by
  obtain ⟨c, t, q, s, e, o⟩ := a; obtain ⟨c', t', q', s', e', o'⟩ := b
  cases tally_one t t'; cases split_one s s'
  cases h : q.1 with
  | error v => exact (e v h).trans (e' v h).symm
  | ok v =>
    have o := o h; have o' := o' h
    cases extra with
    | true => exact (o.1 rfl).trans (o'.1 rfl).symm
    | false =>
      by_cases f : q.2.1.free > 0
      · exact (o.2.1 rfl f).trans (o'.2.1 rfl f).symm
      · have f : q.2.1.free ≤ 0 := by omega
        rcases Classical.em (q.2.1.unbound.known > 0 ∨ bns.isSome = true ∧ q.2.1.unbound.neither > 0) with k | k
        · exact (o.2.2.1 rfl f k).trans (o'.2.2.1 rfl f k).symm
        · exact (o.2.2.2 rfl f k).trans (o'.2.2.2 rfl f k).symm
end
theorem external_ok (c : Counts) (p : Option (Option T)) :
    (c.free ≤ 0 → ¬(c.unbound.known > 0 ∨ c.unbound.builtin > 0 ∧ c.unbound.neither > 0) → external_ c p = (1, p)) ∧
    (c.free > 0 → external_ c p = (0, p.map fun _ => some (cs "closures not supported"))) ∧
    (c.free ≤ 0 → (c.unbound.known > 0 ∨ c.unbound.builtin > 0 ∧ c.unbound.neither > 0) → external_ c p = (0, p.map fun _ => some (cs "globals not supported"))) := by
  unfold external_
  refine ⟨fun a b => ?_, fun a => by rw [if_pos a]; rfl, fun a b => ?_⟩
  · have a : ¬c.free > 0 := by omega
    have b1 : ¬c.unbound.known > 0 := fun j => b (.inl j)
    have b2 : ¬(c.unbound.builtin > 0 ∧ c.unbound.neither > 0) := fun j => b (.inr j)
    rw [if_neg a, if_neg b1, if_neg b2]; rfl
  · have a : ¬c.free > 0 := by omega
    rw [if_neg a]
    by_cases j : c.unbound.known > 0
    · rw [if_pos j]; rfl
    · rw [if_neg j, if_pos (b.resolve_left j)]; rfl
theorem law : Law fns where
  varCounts := varCounts_ok
  unbound _ _ _ s c d := unbound_ok s c d
  setUnbound _ _ c gn an gns bns x := setUnbound_ok c gn an gns bns x
  internal p := ⟨rfl, rfl⟩
  external := external_ok
  stateless _ _ kinds names extra gn gns bns x := stateless_ok kinds names extra gn gns bns x

section
variable {F : Fns} (q : Law F)
include q
theorem varCounts_det (kinds : List Nat) (names : Nat) : F.varCounts kinds names = varCounts_ kinds names := tally_one (q.varCounts kinds names) (law.varCounts kinds names)
theorem unbound_det {N : Type} [DecidableEq N] (co : Code N) (gns bns : Option (N → Bool)) (s : Sets N) (c : Option Unbound) (d : Option Int) : F.unbound co gns bns s c d = unbound_ co gns bns s c d := by
  obtain ⟨s1, ⟨a, e⟩ | ⟨u, m, a, e⟩⟩ := q.unbound co gns bns s c d <;> obtain ⟨s2, ⟨b, e'⟩ | ⟨u', m', b, e'⟩⟩ := law.unbound co gns bns s c d
  · cases stuck_one a b; exact e.trans e'.symm
  · exact (done_stuck b a).elim
  · exact (done_stuck a b).elim
  · obtain ⟨x, y, z⟩ := done_one a b; subst x; subst y; subst z; exact e.trans e'.symm
theorem setUnbound_det {N O S : Type} [DecidableEq N] (W : World O S) (co : Code N) (c : Counts) (gn an : Arg N O) (gns bns : Option (N → Bool)) (x : S) : F.setUnbound W co c gn an gns bns x = setUnbound_ W co c gn an gns bns x := split_one (q.setUnbound W co c gn an gns bns x) (law.setUnbound W co c gn an gns bns x)
theorem internal_det (extra : Bool) (p : Option (Option T)) : F.internal extra p = internal_ extra p := by
  cases extra
  · exact (q.internal p).1.trans (law.internal p).1.symm
  · exact (q.internal p).2.trans (law.internal p).2.symm
theorem external_det (c : Counts) (p : Option (Option T)) : F.external c p = external_ c p := by
  have a := q.external c p; have b := law.external c p
  by_cases f : c.free > 0
  · exact (a.2.1 f).trans (b.2.1 f).symm
  · have f : c.free ≤ 0 := by omega
    rcases Classical.em (c.unbound.known > 0 ∨ c.unbound.builtin > 0 ∧ c.unbound.neither > 0) with k | k
    · exact (a.2.2 f k).trans (b.2.2 f k).symm
    · exact (a.1 f k).trans (b.1 f k).symm
theorem stateless_det {N O S : Type} [DecidableEq N] (W : World O S) (co : Code N) (kinds : List Nat) (names : Nat) (extra : Bool) (gn : Arg N O) (gns bns : Option (N → Bool)) (x : S) : F.stateless W co kinds names extra gn gns bns x = stateless_ W co kinds names extra gn gns bns x := alone_one (q.stateless W co kinds names extra gn gns bns x) (law.stateless W co kinds names extra gn gns bns x)
end
end PyLean.CoreLibs.Cst
