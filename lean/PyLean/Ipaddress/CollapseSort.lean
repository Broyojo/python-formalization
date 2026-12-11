import PyLean.Ipaddress.CollapseProps

/-!
The comparisons `collapse_addresses` (Lib/ipaddress.py:301-352) and
`_collapse_addresses_internal` (:252-298) run, on objects without scope ids: `sortPy` and `dedupPy`
with a comparison that never raises are a pure insertion sort and a pure deduplication, and the
Python `<` of unscoped addresses, interfaces and networks of one version is a strict total order.
-/

namespace PyLean.Ipaddress

open PyLean

/-! ## Insertion sort with a comparison that never raises -/

/-- `insertPy` with a pure comparison. -/
def insB {α : Type} (f : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if f x y then x :: y :: ys else y :: insB f x ys

/-- `sortPy` with a pure comparison. -/
def isortB {α : Type} (f : α → α → Bool) (l : List α) : List α :=
  l.foldl (fun acc x => insB f x acc) []

theorem mem_insB {α : Type} (f : α → α → Bool) (x : α) :
    ∀ (l : List α) (z : α), z ∈ insB f x l ↔ z = x ∨ z ∈ l := by
  intro l
  induction l with
  | nil => intro z; simp [insB]
  | cons y ys ih =>
    intro z
    unfold insB
    split
    · simp
    · simp only [List.mem_cons, ih]
      constructor
      · rintro (h | h | h) <;> simp [h]
      · rintro (h | h | h) <;> simp [h]

theorem insertPy_eq {α : Type} (lt : α → α → Py Bool) (f : α → α → Bool) (P : α → Prop)
    (hlt : ∀ a b, P a → P b → lt a b = .ok (f a b)) (x : α) (hx : P x) :
    ∀ l : List α, (∀ y ∈ l, P y) → insertPy lt x l = .ok (insB f x l) := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons y ys ih =>
    intro hl
    have hy : P y := hl y (by simp)
    have hys : ∀ z ∈ ys, P z := fun z hz => hl z (by simp [hz])
    simp only [insertPy, insB]
    rw [hlt x y hx hy]
    cases f x y
    · simp [bind, Except.bind, pure, Except.pure, ih hys]
    · simp [bind, Except.bind, pure, Except.pure]

theorem foldl_insB_mem {α : Type} (f : α → α → Bool) :
    ∀ (l acc : List α) (z : α), z ∈ l.foldl (fun acc x => insB f x acc) acc ↔ z ∈ l ∨ z ∈ acc := by
  intro l
  induction l with
  | nil => intro acc z; simp
  | cons x xs ih =>
    intro acc z
    simp only [List.foldl_cons]
    rw [ih, mem_insB]
    simp only [List.mem_cons]
    constructor
    · rintro (h | h | h) <;> simp [h]
    · rintro ((h | h) | h) <;> simp [h]

theorem mem_isortB {α : Type} (f : α → α → Bool) (l : List α) (z : α) :
    z ∈ isortB f l ↔ z ∈ l := by
  unfold isortB; rw [foldl_insB_mem]; simp

theorem sortPy_eq {α : Type} (lt : α → α → Py Bool) (f : α → α → Bool) (P : α → Prop)
    (hlt : ∀ a b, P a → P b → lt a b = .ok (f a b)) (l : List α) (hl : ∀ y ∈ l, P y) :
    sortPy lt l = .ok (isortB f l) := by
  unfold sortPy isortB
  suffices h : ∀ (l acc : List α), (∀ y ∈ l, P y) → (∀ y ∈ acc, P y) →
      l.foldlM (fun acc x => insertPy lt x acc) acc = .ok (l.foldl (fun acc x => insB f x acc) acc) from
    h l [] hl (by simp)
  intro l
  induction l with
  | nil => intro acc _ _; rfl
  | cons x xs ih =>
    intro acc hl hacc
    have hx : P x := hl x (by simp)
    simp only [List.foldlM_cons, List.foldl_cons]
    rw [insertPy_eq lt f P hlt x hx acc hacc]
    simp only [bind, Except.bind]
    apply ih
    · exact fun z hz => hl z (by simp [hz])
    · intro z hz
      rcases (mem_insB f x acc z).mp hz with rfl | h
      · exact hx
      · exact hacc z h

/-- A strict total order on the elements satisfying `P`. -/
structure StrictTotal {α : Type} (f : α → α → Bool) (P : α → Prop) : Prop where
  trans : ∀ a b c, P a → P b → P c → f a b = true → f b c = true → f a c = true
  total : ∀ a b, P a → P b → a ≠ b → f a b = true ∨ f b a = true

theorem insB_pairwise {α : Type} (f : α → α → Bool) (P : α → Prop) (ho : StrictTotal f P)
    (x : α) (hx : P x) :
    ∀ l : List α, (∀ y ∈ l, P y) → x ∉ l → l.Pairwise (fun a b => f a b = true) →
      (insB f x l).Pairwise (fun a b => f a b = true) := by
  intro l
  induction l with
  | nil => intro _ _ _; simp [insB]
  | cons y ys ih =>
    intro hl hxl hp
    have hy : P y := hl y (by simp)
    have hys : ∀ z ∈ ys, P z := fun z hz => hl z (by simp [hz])
    rw [List.pairwise_cons] at hp
    have hxy : x ≠ y := fun e => hxl (by simp [e])
    have hxys : x ∉ ys := fun e => hxl (by simp [e])
    unfold insB
    split
    · rename_i hf
      refine List.Pairwise.cons ?_ (List.Pairwise.cons hp.1 hp.2)
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hf
      · exact ho.trans x y z hx hy (hys z hz) hf (hp.1 z hz)
    · rename_i hf
      have hyx : f y x = true := by
        rcases ho.total x y hx hy hxy with h | h
        · exact absurd h hf
        · exact h
      refine List.Pairwise.cons ?_ (ih hys hxys hp.2)
      intro z hz
      rcases (mem_insB f x ys z).mp hz with rfl | hz
      · exact hyx
      · exact hp.1 z hz

theorem isortB_pairwise {α : Type} (f : α → α → Bool) (P : α → Prop) (ho : StrictTotal f P)
    (l : List α) (hl : ∀ y ∈ l, P y) (hn : l.Nodup) :
    (isortB f l).Pairwise (fun a b => f a b = true) := by
  unfold isortB
  suffices h : ∀ (l acc : List α), (∀ y ∈ l, P y) → (∀ y ∈ acc, P y) → l.Nodup →
      (∀ x ∈ l, x ∉ acc) → acc.Pairwise (fun a b => f a b = true) →
      (l.foldl (fun acc x => insB f x acc) acc).Pairwise (fun a b => f a b = true) from
    h l [] hl (by simp) hn (by simp) (by simp)
  intro l
  induction l with
  | nil => intro acc _ _ _ _ hp; exact hp
  | cons x xs ih =>
    intro acc hl hacc hn hdis hp
    rw [List.nodup_cons] at hn
    have hx : P x := hl x (by simp)
    simp only [List.foldl_cons]
    apply ih
    · exact fun z hz => hl z (by simp [hz])
    · intro z hz
      rcases (mem_insB f x acc z).mp hz with rfl | h
      · exact hx
      · exact hacc z h
    · exact hn.2
    · intro z hz hz'
      rcases (mem_insB f x acc z).mp hz' with rfl | h
      · exact hn.1 hz
      · exact hdis z (by simp [hz]) h
    · exact insB_pairwise f P ho x hx acc hacc (hdis x (by simp)) hp

/-! ## `set()` with an `==` that never raises -/

theorem anyM_eq (x : Operand) (P : Operand → Prop)
    (heq : ∀ a b, P a → P b → pyEq a b = .ok (decide (a = b))) (hx : P x) :
    ∀ kept : List Operand, (∀ y ∈ kept, P y) →
      kept.anyM (fun y => pyEq y x) = .ok (decide (x ∈ kept)) := by
  intro kept
  induction kept with
  | nil => intro _; rfl
  | cons y ys ih =>
    intro hk
    rw [List.anyM_cons, heq y x (hk y (by simp)) hx]
    by_cases h : y = x
    · subst h; simp [bind, Except.bind, pure, Except.pure]
    · have h' : x ≠ y := fun e => h e.symm
      have := ih (fun z hz => hk z (by simp [hz]))
      simp [bind, Except.bind, h, this, h']

theorem dedupPy_eq (P : Operand → Prop) (heq : ∀ a b, P a → P b → pyEq a b = .ok (decide (a = b))) :
    ∀ (l kept : List Operand), (∀ y ∈ l, P y) → (∀ y ∈ kept, P y) → kept.Nodup →
      ∃ s, dedupPy kept l = .ok s ∧ s.Nodup ∧ (∀ y, y ∈ s ↔ y ∈ kept ∨ y ∈ l) := by
  intro l
  induction l with
  | nil => intro kept _ _ hn; exact ⟨kept, rfl, hn, by simp⟩
  | cons x xs ih =>
    intro kept hl hk hn
    have hx : P x := hl x (by simp)
    have hxs : ∀ z ∈ xs, P z := fun z hz => hl z (by simp [hz])
    simp only [dedupPy]
    rw [anyM_eq x P heq hx kept hk]
    by_cases hm : x ∈ kept
    · simp only [bind, Except.bind, decide_eq_true_eq, hm, ↓reduceIte]
      obtain ⟨s, hs, hsn, hsm⟩ := ih kept hxs hk hn
      refine ⟨s, hs, hsn, fun y => ?_⟩
      rw [hsm]; simp only [List.mem_cons]
      constructor
      · rintro (h | h) <;> simp [h]
      · rintro (h | rfl | h)
        · simp [h]
        · simp [hm]
        · simp [h]
    · simp only [bind, Except.bind, decide_eq_true_eq, hm, ↓reduceIte]
      have hk' : ∀ y ∈ kept ++ [x], P y := by
        intro y hy; rcases List.mem_append.mp hy with h | h
        · exact hk y h
        · simp at h; subst h; exact hx
      have hn' : (kept ++ [x]).Nodup := by
        rw [List.nodup_append]
        refine ⟨hn, by simp, ?_⟩
        intro a ha b hb; simp at hb; subst hb; intro e; subst e; exact hm ha
      obtain ⟨s, hs, hsn, hsm⟩ := ih (kept ++ [x]) hxs hk' hn'
      refine ⟨s, hs, hsn, fun y => ?_⟩
      rw [hsm]; simp [List.mem_append, or_assoc]

/-! ## The order of unscoped networks -/

/-- A network the collapse functions handle here: of width `bits`, valid, without a scope id. -/
def NGood (bits : Nat) (n : Net) : Prop := n.bits = bits ∧ n.Valid ∧ n.scope = none

theorem net_ext {a b : Net} (h1 : a.bits = b.bits) (h2 : a.addr = b.addr) (h3 : a.prefixlen = b.prefixlen)
    (h4 : a.scope = b.scope) : a = b := by
  cases a; cases b; simp_all

theorem netLt_good (bits : Nat) (a b : Net) (ha : NGood bits a) (hb : NGood bits b) :
    netLt a b = true ↔ a.addr < b.addr ∨ (a.addr = b.addr ∧ a.prefixlen < b.prefixlen) := by
  obtain ⟨a1, a2, a3, a4⟩ := a
  obtain ⟨b1, b2, b3, b4⟩ := b
  obtain ⟨ha1, ⟨hap, -, -⟩, ha3⟩ := ha
  obtain ⟨hb1, ⟨hbp, -, -⟩, hb3⟩ := hb
  simp only at ha1 ha3 hb1 hb3 hap hbp
  subst ha1 hb1 ha3 hb3
  rw [netLt_iff _ _ _ _ _ none none hap hbp]
  simp

theorem netLtPy_good (bits : Nat) (hb : IsVersion bits) (a b : Net) (ha : NGood bits a) (hb' : NGood bits b) :
    netLtPy a b = .ok (netLt a b) := by
  have hv : versionOf a.bits = versionOf b.bits := by rw [ha.1, hb'.1]
  simp [netLtPy, netLtOp, hv, bind, Except.bind, pure, Except.pure]

theorem netLt_strict (bits : Nat) : StrictTotal netLt (NGood bits) where
  trans a b c ha hb hc h1 h2 := by
    rw [netLt_good bits a b ha hb] at h1
    rw [netLt_good bits b c hb hc] at h2
    rw [netLt_good bits a c ha hc]
    omega
  total a b ha hb hne := by
    rw [netLt_good bits a b ha hb, netLt_good bits b a hb ha]
    by_cases h1 : a.addr = b.addr
    · by_cases h2 : a.prefixlen = b.prefixlen
      · exact absurd (net_ext (by rw [ha.1, hb.1]) h1 h2 (by rw [ha.2.2, hb.2.2])) hne
      · omega
    · omega

theorem netLt_irrefl (bits : Nat) (a : Net) (ha : NGood bits a) : netLt a a = false := by
  have := netLt_good bits a a ha ha
  cases h : netLt a a
  · rfl
  · rw [h] at this; have := this.mp rfl; omega

/-! ## The order of unscoped addresses and interfaces -/

/-- An address or an interface of width `bits` without a scope id, as the constructors build it. -/
def AGood (bits : Nat) (o : Operand) : Prop :=
  OpWf o ∧ isAL o = true ∧ o.bits = bits ∧ opScope o = none

/-- The place of an address or interface in Python's order: addresses first, by `_ip`; then the
interfaces by network address, prefix length, `_ip`. -/
def rk : Operand → Nat × Nat × Nat × Nat
  | .addr _ ip _ => (0, ip, 0, 0)
  | .iface b ip sc p => (1, (ifaceNet b ip sc p).addr, p, ip)
  | _ => (2, 0, 0, 0)

/-- Lexicographic `<` on the places. -/
def lex4 (a b : Nat × Nat × Nat × Nat) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ (a.2.1 < b.2.1 ∨ (a.2.1 = b.2.1 ∧ (a.2.2.1 < b.2.2.1 ∨
    (a.2.2.1 = b.2.2.1 ∧ a.2.2.2 < b.2.2.2)))))

instance (a b : Nat × Nat × Nat × Nat) : Decidable (lex4 a b) := by unfold lex4; infer_instance

/-- The order as a `Bool`. -/
def opLt (a b : Operand) : Bool := decide (lex4 (rk a) (rk b))

theorem AGood_cases (bits : Nat) (o : Operand) (h : AGood bits o) :
    (∃ ip, o = .addr bits ip none ∧ ip < 2 ^ bits) ∨
      (∃ ip p, o = .iface bits ip none p ∧ ip < 2 ^ bits ∧ p ≤ bits) := by
  obtain ⟨hw, hal, hb, hs⟩ := h
  cases o with
  | addr b ip sc =>
    simp only [Operand.bits, opScope] at hb hs; subst hb hs
    exact Or.inl ⟨ip, rfl, hw.2.1⟩
  | iface b ip sc p =>
    simp only [Operand.bits, opScope] at hb hs; subst hb hs
    exact Or.inr ⟨ip, p, rfl, hw.2.1, hw.2.2.1⟩
  | net n => simp [isAL] at hal
  | other t => simp [isAL] at hal

theorem rk_inj (bits : Nat) (a b : Operand) (ha : AGood bits a) (hb : AGood bits b)
    (h : rk a = rk b) : a = b := by
  rcases AGood_cases bits a ha with ⟨x, rfl, -⟩ | ⟨x, px, rfl, -, -⟩ <;>
    rcases AGood_cases bits b hb with ⟨y, rfl, -⟩ | ⟨y, py, rfl, -, -⟩ <;>
    simp_all [rk]

theorem opLt_strict (bits : Nat) : StrictTotal opLt (AGood bits) where
  trans a b c _ _ _ h1 h2 := by
    simp only [opLt, decide_eq_true_eq, lex4] at h1 h2 ⊢
    omega
  total a b ha hb hne := by
    simp only [opLt, decide_eq_true_eq, lex4]
    have : rk a ≠ rk b := fun e => hne (rk_inj bits a b ha hb e)
    generalize rk a = ra at this ⊢
    generalize rk b = rb at this ⊢
    obtain ⟨a1, a2, a3, a4⟩ := ra
    obtain ⟨b1, b2, b3, b4⟩ := rb
    simp only [ne_eq, Prod.mk.injEq] at this ⊢
    omega

theorem ifaceNet_none (bits ip p : Nat) :
    ifaceNet bits ip none p = ⟨bits, ip &&& ipIntFromPrefix bits p, p, none⟩ := by
  simp [ifaceNet]

theorem ifaceEqFull_addr (bits y : Nat) (s : Option String) (py x : Nat) (s' : Option String) :
    ifaceEqFull bits y s py (.addr bits x s') = .ok (some false) := by
  unfold ifaceEqFull addrEqOp
  by_cases hv : versionOf bits = 6 <;> by_cases h : y = x <;>
    simp [hv, h, bind, Except.bind, pure, Except.pure] <;>
    first | rfl | (cases (s == s') <;> rfl) | (cases (y == x) <;> rfl)

theorem ifaceLtFull_addr (bits y : Nat) (s : Option String) (py x : Nat) (s' : Option String) :
    ifaceLtFull bits y s py (.addr bits x s') = .ok (some false) := by
  simp [ifaceLtFull, addrLtOp, bind, Except.bind, pure, Except.pure]

theorem addrEqOp_same (bits x y : Nat) :
    addrEqOp bits x none (.addr bits y none) = .ok (some (decide (x = y))) := by
  unfold addrEqOp
  by_cases hv : versionOf bits = 6 <;> by_cases h : x = y <;> simp [hv, h]

theorem pyLt_good (bits : Nat) (hbv : IsVersion bits) (a b : Operand) (ha : AGood bits a)
    (hb : AGood bits b) : pyLt a b = .ok (opLt a b) := by
  rcases AGood_cases bits a ha with ⟨x, rfl, -⟩ | ⟨x, px, rfl, -, hpx⟩ <;>
    rcases AGood_cases bits b hb with ⟨y, rfl, -⟩ | ⟨y, py, rfl, -, hpy⟩
  · simp [pyLt, properSub, methLt, addrLtOp, opLt, rk, lex4, bind, Except.bind,
      pure, Except.pure]
    by_cases h : x = y <;> simp [addrLt, h]
  · simp [pyLt, properSub, gtFromLt, methLt, ifaceLtFull_addr, pyEq, methEq, ifaceEqFull_addr,
      opLt, rk, lex4, bind, Except.bind, pure, Except.pure]
  · simp [pyLt, properSub, methLt, ifaceLtFull_addr, opLt, rk, lex4, bind, Except.bind,
      pure, Except.pure]
  · have hc := netLt_iff bits (x &&& ipIntFromPrefix bits px) px (y &&& ipIntFromPrefix bits py) py
      none none hpx hpy
    have he := netEq_iff ⟨bits, x &&& ipIntFromPrefix bits px, px, none⟩
      ⟨bits, y &&& ipIntFromPrefix bits py, py, none⟩ rfl hpx hpy
    dsimp only at hc he
    simp only [implies_true, and_true] at hc he
    simp only [pyLt, properSub, methLt, ifaceLtFull, addrLtOp, ne_eq, not_true_eq_false,
      ↓reduceIte, bind, Except.bind, pure, Except.pure, ifaceNet_none, opLt, rk, lex4,
      Except.ok.injEq]
    simp only [Bool.false_eq_true, ↓reduceIte, Except.ok.injEq]
    rw [Bool.eq_iff_iff, Bool.or_eq_true, Bool.and_eq_true, hc, he, addrLt_iff, decide_eq_true_eq]
    generalize x &&& ipIntFromPrefix bits px = A
    generalize y &&& ipIntFromPrefix bits py = B
    simp only [true_and, Nat.lt_irrefl, false_or]
    omega

theorem pyEq_good (bits : Nat) (hbv : IsVersion bits) (a b : Operand) (ha : AGood bits a)
    (hb : AGood bits b) : pyEq a b = .ok (decide (a = b)) := by
  rcases AGood_cases bits a ha with ⟨x, rfl, -⟩ | ⟨x, px, rfl, -, hpx⟩ <;>
    rcases AGood_cases bits b hb with ⟨y, rfl, -⟩ | ⟨y, py, rfl, -, hpy⟩
  · simp only [pyEq, properSub, Bool.false_eq_true, ↓reduceIte, methEq, addrEqOp_same]
    simp
  · simp [pyEq, properSub, methEq, ifaceEqFull_addr]
  · simp [pyEq, properSub, methEq, ifaceEqFull_addr]
  · simp only [pyEq, properSub, methEq, Bool.false_eq_true, ↓reduceIte]
    rw [ifaceEqFull_iface]
    have he := netEq_iff ⟨bits, x &&& ipIntFromPrefix bits px, px, none⟩
      ⟨bits, y &&& ipIntFromPrefix bits py, py, none⟩ rfl hpx hpy
    dsimp only at he
    simp only [implies_true, and_true] at he
    simp only [ifaceNet_none, Except.ok.injEq]
    rw [Bool.eq_iff_iff, Bool.and_eq_true, he, addrEq_iff, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨h1, -⟩, -, h2⟩; subst h1 h2; rfl
    · intro h; cases h; exact ⟨⟨rfl, fun _ => rfl⟩, rfl, rfl⟩

end PyLean.Ipaddress
