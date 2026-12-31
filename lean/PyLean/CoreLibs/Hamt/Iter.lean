import PyLean.CoreLibs.Hamt.Without

/-! The walk through a tree (Python/hamt.c:2064-2206, CPython 3.15.2) and its law: each pair once, from the left to the right -/

namespace PyLean.CoreLibs.Hamt

variable {O : Type}

/-- PyHamtIteratorState: i_nodes and i_pos, arrays of 8, and i_level -/
structure ItState (O : Type) where
  nodes : Nat → Option (Node O)
  pos : Nat → Nat
  level : Int
def put (f : Nat → α) (i : Nat) (v : α) : Nat → α := fun j => if j = i then v else f j
/-- hamt_iterator_init() (:2070-2081) -/
def iterInit_ (root : Node O) : ItState O := { nodes := put (fun _ => none) 0 (some root), pos := fun _ => 0, level := 0 }
/-- I_ITEM with the pair, or I_END; `never` stands for a read outside of an array. -/
inductive Nx (O : Type) | item (p : O × O) | ended | never
  deriving DecidableEq
/-- A step down to a child: `iter->i_level = next_level`, with the place 0 there -/
def down (it : ItState O) (l : Nat) (p : Nat) (n : Node O) : ItState O := { nodes := put it.nodes (l + 1) (some n), pos := put (put it.pos l p) (l + 1) 0, level := (l + 1 : Nat) }
def upLevel (it : ItState O) : ItState O := { it with level := it.level - 1 }
/-- hamt_iterator_bitmap_next() (:2084-2118); rec is hamt_iterator_next(). i_pos counts keys and values. -/
def bitmapNext_ (rec : ItState O → Option (Nx O × ItState O)) (it : ItState O) (l : Nat) (slots : List (Slot O)) : Option (Nx O × ItState O) :=
  if it.pos l + 1 ≥ 2 * slots.length then rec (upLevel it)
  else match slots[it.pos l / 2]? with
    | none => some (.never, it)
    | some (.inr n) => if l + 1 < maxDepth then rec (down it l (it.pos l + 2) n) else some (.never, it)
    | some (.inl p) => some (.item p, { it with pos := put it.pos l (it.pos l + 2) })
/-- hamt_iterator_collision_next() (:2121-2142) -/
def collisionNext_ (rec : ItState O → Option (Nx O × ItState O)) (it : ItState O) (l : Nat) (ps : List (O × O)) : Option (Nx O × ItState O) :=
  if it.pos l + 1 ≥ 2 * ps.length then rec (upLevel it)
  else match ps[it.pos l / 2]? with
    | none => some (.never, it)
    | some p => some (.item p, { it with pos := put it.pos l (it.pos l + 2) })
/-- `for (i = pos; i < HAMT_ARRAY_NODE_SIZE; i++) if (a_array[i] != NULL)`: the first child from i on and its number -/
def firstKid : List (Option (Node O)) → Nat → Option (Nat × Node O)
  | [], _ => none
  | none :: l, i => firstKid l (i + 1)
  | some n :: _, i => some (i, n)
/-- hamt_iterator_array_next() (:2145-2183) -/
def arrayNext_ (rec : ItState O → Option (Nx O × ItState O)) (it : ItState O) (l : Nat) (ks : List (Option (Node O))) : Option (Nx O × ItState O) :=
  if it.pos l ≥ arraySize then rec (upLevel it)
  else match firstKid (ks.drop (it.pos l)) (it.pos l) with
    | none => rec (upLevel it)
    | some (i, n) => if l + 1 < maxDepth then rec (down it l (i + 1) n) else some (.never, it)
/-- hamt_iterator_next() (:2186-2206), with a bound for its calls -/
def iterNext : Nat → ItState O → Option (Nx O × ItState O)
  | 0, _ => none
  | n + 1, it => if it.level < 0 then some (.ended, it) else match it.nodes it.level.toNat with
    | none => some (.never, it)
    | some (.bitmap _ slots) => bitmapNext_ (iterNext n) it it.level.toNat slots
    | some (.array _ ks) => arrayNext_ (iterNext n) it it.level.toNat ks
    | some (.collision _ ps) => collisionNext_ (iterNext n) it it.level.toNat ps

/-! ### The law -/
/-- The pairs that a level has still to give -/
def restNode : Node O → Nat → List (O × O)
  | .bitmap _ slots, p => (slots.drop (p / 2)).flatMap slotP
  | .array _ ks, p => (ks.drop p).flatMap kidP
  | .collision _ ps, p => ps.drop (p / 2)
/-- The pairs that the walk has still to give when m levels are open -/
def rest (it : ItState O) : Nat → List (O × O)
  | 0 => []
  | m + 1 => (match it.nodes m with | some n => restNode n (it.pos m) | none => []) ++ rest it m
/-- The tree has no more levels than the number, and an array node 32 places. -/
def Deep : Nat → Node O → Prop
  | 0, _ => False
  | n + 1, .bitmap _ slots => ∀ c, .inr c ∈ slots → Deep n c
  | n + 1, .array _ ks => ks.length = 32 ∧ ∀ c, some c ∈ ks → Deep n c
  | _ + 1, .collision _ _ => True
theorem shape_deep {h : O → H32} {n} : ∀ {s h0} {t : Node O}, Shape h n s h0 t → Deep n t := by
  induction n with
  | zero => exact fun w => w
  | succ n ih =>
    intro s h0 t w
    cases t with
    | bitmap bm l => intro c hc; obtain ⟨i, _, g⟩ := all2_mem w.2.2 hc; obtain ⟨_, _, _, w', _⟩ := g; exact ih w'
    | array c l => exact ⟨by have := all2_length w.2.2.2; rw [List.length_range] at this; exact this.symm, fun c hc => by
        obtain ⟨i, _, g⟩ := all2_mem w.2.2.2 hc; obtain ⟨_, _, _, w', _⟩ := g; exact ih w'⟩
    | collision c l => trivial
mutual
/-- A bound for the turns that a tree takes -/
def Node.turns : Node O → Nat
  | .bitmap _ slots => slotTurns slots
  | .array _ l => kidTurns l
  | .collision _ _ => 0
def slotTurns : List ((O × O) ⊕ Node O) → Nat
  | [] => 0
  | .inl _ :: l => slotTurns l
  | .inr n :: l => n.turns + 2 + slotTurns l
def kidTurns : List (Option (Node O)) → Nat
  | [] => 0
  | none :: l => kidTurns l
  | some n :: l => n.turns + 2 + kidTurns l
end
def turnsNode : Node O → Nat → Nat
  | .bitmap _ slots, p => slotTurns (slots.drop (p / 2))
  | .array _ ks, p => kidTurns (ks.drop p)
  | .collision _ _, _ => 0
def turns (it : ItState O) : Nat → Nat
  | 0 => 0
  | m + 1 => (match it.nodes m with | some n => turnsNode n (it.pos m) | none => 0) + 1 + turns it m
/-- m levels are open, each with a node that is not too deep. -/
def Open (it : ItState O) (m : Nat) : Prop :=
  it.level = (m : Int) - 1 ∧ ∀ i, i < m → it.pos i % 2 = 0 ∧ (∃ n, it.nodes i = some n ∧ Deep (8 - i) n) ∨ ∃ c ks, it.nodes i = some (.array c ks) ∧ Deep (8 - i) (.array c ks)
theorem rest_same {it it' : ItState O} : ∀ {m}, (∀ i, i < m → it.nodes i = it'.nodes i ∧ it.pos i = it'.pos i) → rest it m = rest it' m ∧ turns it m = turns it' m
  | 0, _ => ⟨rfl, rfl⟩
  | m + 1, f => by
    obtain ⟨a, b⟩ := rest_same (m := m) fun i l => f i (Nat.lt_succ_of_lt l)
    obtain ⟨c, d⟩ := f m (Nat.lt_succ_self m)
    unfold rest turns; rw [a, b, c, d]; exact ⟨rfl, rfl⟩
theorem put_same {f : Nat → α} {i v} : put f i v i = v := ite_eq_left rfl
theorem put_other {f : Nat → α} {i j v} (h : j ≠ i) : put f i v j = f j := ite_eq_right h
theorem open_up {it : ItState O} {m} (o : Open it (m + 1)) : Open (upLevel it) m := ⟨by show it.level - 1 = _; rw [o.1]; omega, fun i l => o.2 i (Nat.lt_succ_of_lt l)⟩
theorem open_down {it : ItState O} {m p c} (o : Open it (m + 1)) (d : Deep (8 - (m + 1)) c)
    (e : p % 2 = 0 ∨ ∃ a ks, it.nodes m = some (.array a ks)) : Open (down it m p c) (m + 1 + 1) := by
  refine ⟨by show ((m + 1 : Nat) : Int) = _; omega, fun i l => ?_⟩
  show put (put it.pos m p) (m + 1) 0 i % 2 = 0 ∧ (∃ n, put it.nodes (m + 1) (some c) i = some n ∧ _) ∨ ∃ a ks, put it.nodes (m + 1) (some c) i = some (.array a ks) ∧ _
  by_cases e1 : i = m + 1
  · subst e1; rw [put_same, put_same]; exact .inl ⟨rfl, c, rfl, d⟩
  · rw [put_other e1, put_other e1]
    by_cases e2 : i = m
    · subst e2; rw [put_same]
      rcases o.2 i (Nat.lt_succ_self i) with ⟨_, x⟩ | x
      · rcases e with e | ⟨a, ks, e⟩
        · exact .inl ⟨e, x⟩
        · obtain ⟨n, y, z⟩ := x; rw [e] at y; cases y; exact .inr ⟨a, ks, e, z⟩
      · exact .inr x
    · rw [put_other e2]; exact o.2 i (by omega)
theorem firstKid_some {i n} : ∀ {l : List (Option (Node O))} {j}, firstKid l j = some (i, n) → ∃ X Y, l = X ++ some n :: Y ∧ i = j + X.length ∧ X.flatMap kidP = [] ∧ kidTurns l = n.turns + 2 + kidTurns Y
  | [], _, e => by cases e
  | none :: l, j, e => by
    obtain ⟨X, Y, a, b, c, d⟩ := firstKid_some (l := l) e
    exact ⟨none :: X, Y, by rw [a]; rfl, by rw [b, List.length_cons]; omega, by rw [List.flatMap_cons, c]; rfl, by rw [kidTurns, d]⟩
  | some m :: l, j, e => by cases e; exact ⟨[], l, rfl, rfl, rfl, by rw [kidTurns]⟩
theorem firstKid_none : ∀ {l : List (Option (Node O))} {j}, firstKid l j = none → l.flatMap kidP = []
  | [], _, _ => rfl
  | none :: l, _, e => by rw [List.flatMap_cons, firstKid_none (l := l) e]; rfl
/-- One step of the walk gives the next pair, or the end when there is none. -/
theorem next_ok : ∀ (w : Nat) (it : ItState O) (m : Nat), Open it m → turns it m < w → m ≤ 8 → ∃ r it' m', iterNext w it = some (r, it') ∧ Open it' m' ∧ m' ≤ 8 ∧
    match rest it m with
    | [] => r = .ended ∧ m' = 0
    | p :: l => r = .item p ∧ rest it' m' = l
  | 0, _, _, _, l, _ => absurd l (Nat.not_lt_zero _)
  | w + 1, it, 0, o, _, _ => ⟨.ended, it, 0, by unfold iterNext; rw [ite_eq_left (by rw [o.1]; decide)], o, Nat.zero_le _, rfl, rfl⟩
  | w + 1, it, m + 1, o, lt, m8 => by
    have lv : it.level.toNat = m := by rw [o.1]; omega
    have pop : turns it m < w → rest it (m + 1) = rest it m → ∃ r it' m', iterNext w (upLevel it) = some (r, it') ∧ Open it' m' ∧ m' ≤ 8 ∧
        match rest it (m + 1) with
        | [] => r = .ended ∧ m' = 0
        | p :: l => r = .item p ∧ rest it' m' = l := fun a b => by
      have s := rest_same (it := upLevel it) (it' := it) (m := m) fun i _ => ⟨rfl, rfl⟩
      have := next_ok w (upLevel it) m (open_up o) (by rw [s.2]; exact a) (by omega)
      rw [s.1] at this; rw [b]; exact this
    have push : ∀ p c X, Deep (8 - (m + 1)) c → (p % 2 = 0 ∨ ∃ a ks, it.nodes m = some (.array a ks)) → turns (down it m p c) (m + 1 + 1) < w → m + 1 < 8 → rest it (m + 1) = X → rest (down it m p c) (m + 1 + 1) = X →
        ∃ r it' m', iterNext w (down it m p c) = some (r, it') ∧ Open it' m' ∧ m' ≤ 8 ∧
        match rest it (m + 1) with
        | [] => r = .ended ∧ m' = 0
        | p :: l => r = .item p ∧ rest it' m' = l := fun p c X d e a l b b' => by
      have := next_ok w (down it m p c) (m + 1 + 1) (open_down o d e) a (by omega)
      rw [b'] at this; rw [b]; exact this
    have dn : ∀ p (c n : Node O), it.nodes m = some n → rest (down it m p c) (m + 1 + 1) = c.pairs ++ (restNode n p ++ rest it m) ∧ turns (down it m p c) (m + 1 + 1) = c.turns + 1 + (turnsNode n p + 1 + turns it m) := fun p c n e => by
      have s := rest_same (it := down it m p c) (it' := it) (m := m) fun i l => ⟨put_other (by omega), by show put (put _ _ _) _ _ _ = _; rw [put_other (by omega), put_other (by omega)]⟩
      have n1 : (down it m p c).nodes (m + 1) = some c := put_same
      have p1 : (down it m p c).pos (m + 1) = 0 := put_same
      have n0 : (down it m p c).nodes m = some n := by show put _ _ _ _ = _; rw [put_other (by omega)]; exact e
      have p0 : (down it m p c).pos m = p := by show put (put _ _ _) _ _ _ = _; rw [put_other (by omega), put_same]
      have r0 : restNode c 0 = c.pairs := by
        cases c with
        | bitmap _ _ => rw [pairs_bitmap]; rfl
        | array _ _ => rw [pairs_array]; rfl
        | collision _ _ => rw [pairs_collision]; rfl
      have t0 : turnsNode c 0 = c.turns := by cases c <;> rw [Node.turns] <;> rfl
      constructor
      · rw [rest, rest, n1, p1, n0, p0, s.1]; dsimp only; rw [r0]
      · rw [turns, turns, n1, p1, n0, p0, s.2]; dsimp only; rw [t0]
    have stay : ∀ p (n : Node O), it.nodes m = some n → (p % 2 = 0) → Open { it with pos := put it.pos m p } (m + 1) ∧ rest { it with pos := put it.pos m p } (m + 1) = restNode n p ++ rest it m := fun p n e e2 => by
      have s := rest_same (it := { it with pos := put it.pos m p }) (it' := it) (m := m) fun i l => ⟨rfl, put_other (by omega)⟩
      refine ⟨⟨o.1, fun i l => ?_⟩, ?_⟩
      · show put it.pos m p i % 2 = 0 ∧ _ ∨ _
        by_cases z : i = m
        · subst z; rw [put_same]
          rcases o.2 i l with ⟨_, x⟩ | x
          · exact .inl ⟨e2, x⟩
          · exact .inr x
        · rw [put_other z]; exact o.2 i l
      · rw [rest, s.1]; show (match it.nodes m with | some n => restNode n (put it.pos m p m) | none => []) ++ _ = _; rw [e, put_same]
    have even : ∀ n, it.nodes m = some n → (∀ a ks, n ≠ .array a ks) → it.pos m % 2 = 0 := fun n e f => by
      rcases o.2 m (Nat.lt_succ_self m) with x | ⟨a, ks, x, _⟩
      · exact x.1
      · rw [e] at x; exact absurd (Option.some.inj x) (f a ks)
    have deep : ∀ n, it.nodes m = some n → Deep (8 - (m + 1) + 1) n := fun n e => by
      rw [show 8 - (m + 1) + 1 = 8 - m by omega]
      rcases o.2 m (Nat.lt_succ_self m) with ⟨_, n', x, d⟩ | ⟨a, ks, x, d⟩ <;> rw [e] at x <;> cases x <;> exact d
    obtain ⟨n, en⟩ : ∃ n, it.nodes m = some n := by
      rcases o.2 m (Nat.lt_succ_self m) with ⟨_, n, x, _⟩ | ⟨a, ks, x, _⟩
      · exact ⟨n, x⟩
      · exact ⟨_, x⟩
    have rm : rest it (m + 1) = restNode n (it.pos m) ++ rest it m := by rw [rest, en]
    have tm : turns it (m + 1) = turnsNode n (it.pos m) + 1 + turns it m := by rw [turns, en]
    rw [tm] at lt
    unfold iterNext; rw [ite_eq_right (by rw [o.1]; omega), lv, en]
    have dp := deep n en
    cases n with
    | bitmap bm slots =>
      have ev := even _ en nofun
      dsimp only; unfold bitmapNext_
      by_cases c : it.pos m + 1 ≥ 2 * slots.length
      · rw [ite_eq_left c]
        exact pop (by omega) (by rw [rm]; show (slots.drop _).flatMap slotP ++ _ = _; rw [List.drop_eq_nil_of_le (by omega)]; rfl)
      · rw [ite_eq_right c]
        have lt' : it.pos m / 2 < slots.length := by omega
        have dr : slots.drop (it.pos m / 2) = slots[it.pos m / 2] :: slots.drop (it.pos m / 2 + 1) := List.drop_eq_getElem_cons lt'
        have half : (it.pos m + 2) / 2 = it.pos m / 2 + 1 := by omega
        rw [List.getElem?_eq_getElem lt']
        have mem : slots[it.pos m / 2] ∈ slots := List.getElem_mem lt'
        generalize slots[it.pos m / 2] = x at dr mem
        cases x with
        | inl p =>
          obtain ⟨s1, s2⟩ := stay (it.pos m + 2) _ en (by omega)
          refine ⟨.item p, _, m + 1, rfl, s1, m8, ?_⟩
          have : rest it (m + 1) = p :: (restNode (.bitmap bm slots) (it.pos m + 2) ++ rest it m) := by
            rw [rm]; show (slots.drop _).flatMap slotP ++ _ = _ :: ((slots.drop _).flatMap slotP ++ _); rw [dr, half]; rfl
          rw [this]; exact ⟨rfl, s2⟩
        | inr c' =>
          have d := dp c' mem
          have l8 : m + 1 < 8 := by
            by_cases z : m + 1 = 8
            · rw [z] at d; exact d.elim
            · omega
          dsimp only; rw [ite_eq_left (show m + 1 < maxDepth from l8)]
          obtain ⟨d1, d2⟩ := dn (it.pos m + 2) c' _ en
          have tt : turnsNode (.bitmap bm slots) (it.pos m) = c'.turns + 2 + turnsNode (.bitmap bm slots) (it.pos m + 2) := by
            show slotTurns _ = _ + slotTurns _; rw [dr, half, slotTurns]
          refine push _ c' _ d (.inl (by omega)) (by rw [d2]; omega) l8 rfl ?_
          rw [d1, rm]; show _ ++ ((slots.drop _).flatMap slotP ++ _) = (slots.drop _).flatMap slotP ++ _
          rw [dr, half, List.flatMap_cons, List.append_assoc]; rfl
    | collision ch ps =>
      have ev := even _ en nofun
      dsimp only; unfold collisionNext_
      by_cases c : it.pos m + 1 ≥ 2 * ps.length
      · rw [ite_eq_left c]
        exact pop (by omega) (by rw [rm]; show ps.drop _ ++ _ = _; rw [List.drop_eq_nil_of_le (by omega)]; rfl)
      · rw [ite_eq_right c]
        have lt' : it.pos m / 2 < ps.length := by omega
        have dr : ps.drop (it.pos m / 2) = ps[it.pos m / 2] :: ps.drop (it.pos m / 2 + 1) := List.drop_eq_getElem_cons lt'
        have half : (it.pos m + 2) / 2 = it.pos m / 2 + 1 := by omega
        rw [List.getElem?_eq_getElem lt']
        obtain ⟨s1, s2⟩ := stay (it.pos m + 2) _ en (by omega)
        refine ⟨.item ps[it.pos m / 2], _, m + 1, rfl, s1, m8, ?_⟩
        have : rest it (m + 1) = ps[it.pos m / 2] :: (restNode (.collision ch ps) (it.pos m + 2) ++ rest it m) := by
          rw [rm]; show ps.drop _ ++ _ = _ :: (ps.drop _ ++ _); rw [dr, half]; rfl
        rw [this]; exact ⟨rfl, s2⟩
    | array cn ks =>
      dsimp only; unfold arrayNext_
      by_cases c : it.pos m ≥ arraySize
      · rw [ite_eq_left c]
        have c : it.pos m ≥ 32 := c
        exact pop (by omega) (by rw [rm]; show (ks.drop _).flatMap kidP ++ _ = _; rw [List.drop_eq_nil_of_le (by rw [dp.1]; exact c)]; rfl)
      · rw [ite_eq_right c]
        cases fk : firstKid (ks.drop (it.pos m)) (it.pos m) with
        | none => exact pop (by omega) (by rw [rm]; show (ks.drop _).flatMap kidP ++ _ = _; rw [firstKid_none fk]; rfl)
        | some r =>
          obtain ⟨i, c'⟩ := r
          obtain ⟨X, Y, a, b, e, t⟩ := firstKid_some fk
          have d := dp.2 c' (List.mem_of_mem_drop (i := it.pos m) (by rw [a]; simp))
          have l8 : m + 1 < 8 := by
            by_cases z : m + 1 = 8
            · rw [z] at d; exact d.elim
            · omega
          have dy : ks.drop (i + 1) = Y := by
            have := congrArg (List.drop (X.length + 1)) a
            rw [List.drop_drop] at this
            rw [show i + 1 = it.pos m + (X.length + 1) by omega, this]; simp
          dsimp only; rw [ite_eq_left (show m + 1 < maxDepth from l8)]
          obtain ⟨d1, d2⟩ := dn (i + 1) c' _ en
          have tt : turnsNode (.array cn ks) (it.pos m) = c'.turns + 2 + turnsNode (.array cn ks) (i + 1) := by
            show kidTurns _ = _ + kidTurns _; rw [t, dy]
          refine push _ c' _ d (.inr ⟨cn, ks, en⟩) (by rw [d2]; omega) l8 rfl ?_
          rw [d1, rm]; show _ ++ ((ks.drop _).flatMap kidP ++ _) = (ks.drop _).flatMap kidP ++ _
          rw [a, dy, List.flatMap_append, e, List.flatMap_cons]; show _ = [] ++ (c'.pairs ++ _) ++ _; simp
theorem next_more {it : ItState O} {r} : ∀ {n m}, n ≤ m → iterNext n it = some r → iterNext m it = some r := by
  intro n; induction n generalizing it r with
  | zero => intro m _ e; cases e
  | succ n ih =>
    intro m l e
    cases m with
    | zero => omega
    | succ m =>
      have ih : ∀ {it : ItState O} {r}, iterNext n it = some r → iterNext m it = some r := fun e => ih (Nat.le_of_succ_le_succ l) e
      unfold iterNext at e ⊢
      split at e <;> rename_i c
      · rw [ite_eq_left c]; exact e
      · rw [ite_eq_right c]
        split at e <;> rename_i d <;> try rw [d]
        · exact e
        · (try dsimp only)
          unfold bitmapNext_ at e ⊢
          split at e <;> rename_i c1
          · rw [ite_eq_left c1]; exact ih e
          · rw [ite_eq_right c1]
            split at e <;> rename_i d1 <;> try rw [d1]
            · exact e
            · (try dsimp only)
              split at e <;> rename_i c2
              · rw [ite_eq_left c2]; exact ih e
              · rw [ite_eq_right c2]; exact e
            · exact e
        · (try dsimp only)
          unfold arrayNext_ at e ⊢
          split at e <;> rename_i c1
          · rw [ite_eq_left c1]; exact ih e
          · rw [ite_eq_right c1]
            split at e <;> rename_i d1 <;> try rw [d1]
            · exact ih e
            · (try dsimp only)
              split at e <;> rename_i c2
              · rw [ite_eq_left c2]; exact ih e
              · rw [ite_eq_right c2]; exact e
        · (try dsimp only)
          unfold collisionNext_ at e ⊢
          split at e <;> rename_i c1
          · rw [ite_eq_left c1]; exact ih e
          · rw [ite_eq_right c1]; exact e
end PyLean.CoreLibs.Hamt
