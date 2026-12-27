import PyLean.CoreLibs.DisMod.Ops

/-! Lib/dis.py, CPython 3.15.2: labels, the exception table, the starts of lines, the flags; functions of data alone. -/

namespace PyLean.CoreLibs.DisMod

open PyLean PyLean.CoreLibs.Cli PyLean.CoreLibs.InspectMod

/-! ### `findlabels`, :977-991 -/

/-- `if label not in labels: labels.append(label)`. -/
def addNew (seen : List Int) : List Int → List Int
  | [] => seen
  | a :: l => addNew (if a ∈ seen then seen else seen ++ [a]) l
def targets (us : List Unp) : List Int := us.filterMap fun u => u.arg.bind fun a => target u.op a u.offset
def labels (code : List Nat) : R (List Int) := let g := unpack code; match g.2 with | some e => .error e | none => .ok (addNew [] (targets g.1))
/-- The exception of `_unpack_opargs`; else each target of a jump once, in the order in which the first jump to it comes. -/
def LabelsIs (code : List Nat) (r : R (List Int)) : Prop :=
  ∃ us e, UnpackIs code (us, e) ∧ match e with
    | some e => r = .error e
    | none => ∃ L, r = .ok L ∧ L.Nodup ∧ (∀ x, x ∈ L ↔ ∃ u ∈ us, ∃ a, u.arg = some a ∧ target u.op a u.offset = some x) ∧ L.Pairwise fun a b => (targets us).idxOf a < (targets us).idxOf b

theorem addNew_mem : ∀ (l seen : List Int) (x : Int), x ∈ addNew seen l ↔ x ∈ seen ∨ x ∈ l
  | [], seen, x => by simp [addNew]
  | a :: l, seen, x => by
    unfold addNew; rw [addNew_mem l]
    split
    · rename_i h; constructor
      · rintro (h1 | h1) <;> simp [h1]
      · rintro (h1 | h1)
        · exact .inl h1
        · rcases List.mem_cons.1 h1 with rfl | h1
          · exact .inl h
          · exact .inr h1
    · simp; constructor
      · rintro ((h1 | h1) | h1) <;> simp [h1]
      · rintro (h1 | h1 | h1) <;> simp [h1]
theorem addNew_nodup : ∀ (l seen : List Int), seen.Nodup → (addNew seen l).Nodup
  | [], seen, h => h
  | a :: l, seen, h => by
    unfold addNew; apply addNew_nodup l
    split
    · exact h
    · rename_i h1; rw [List.nodup_append]; exact ⟨h, by simp, fun x hx y hy => by simp at hy; subst hy; rintro rfl; exact h1 hx⟩
theorem idxOf_front (p l : List Int) (x : Int) (h : x ∈ p) : (p ++ l).idxOf x = p.idxOf x := by rw [List.idxOf_append]; simp [h]
theorem addNew_order : ∀ (l p seen : List Int), (∀ x, x ∈ seen ↔ x ∈ p) → seen.Pairwise (fun a b => (p ++ l).idxOf a < (p ++ l).idxOf b) → (addNew seen l).Pairwise fun a b => (p ++ l).idxOf a < (p ++ l).idxOf b
  | [], p, seen, _, h => h
  | a :: l, p, seen, hm, h => by
    have e : p ++ a :: l = (p ++ [a]) ++ l := by simp
    unfold addNew; rw [e] at h ⊢
    split
    · rename_i h1
      exact addNew_order l (p ++ [a]) seen (fun x => by rw [hm x]; simp; intro hx; subst hx; exact (hm x).1 h1) h
    · rename_i h1
      refine addNew_order l (p ++ [a]) _ (fun x => by simp [hm x]) ?_
      rw [List.pairwise_append]
      refine ⟨h, by simp, fun x hx y hy => ?_⟩
      simp at hy; subst hy
      have hxp := (hm x).1 hx
      have hyp : y ∉ p := fun hy => h1 ((hm y).2 hy)
      rw [List.append_assoc, idxOf_front _ _ _ hxp, List.idxOf_append]
      simp [hyp]
      have := List.idxOf_lt_length_iff.2 hxp; omega
/-- Two lists in the strict order of a key with the same members are equal. -/
theorem sorted_unique (f : Int → Nat) : ∀ (A B : List Int), A.Pairwise (fun a b => f a < f b) → B.Pairwise (fun a b => f a < f b) → (∀ x, x ∈ A ↔ x ∈ B) → A = B
  | [], [], _, _, _ => rfl
  | [], b :: B, _, _, h => absurd ((h b).2 (by simp)) (by simp)
  | a :: A, [], _, _, h => absurd ((h a).1 (by simp)) (by simp)
  | a :: A, b :: B, ha, hb, h => by
    rw [List.pairwise_cons] at ha hb
    have e : a = b := by
      rcases List.mem_cons.1 ((h a).1 (by simp)) with h1 | h1
      · exact h1
      · rcases List.mem_cons.1 ((h b).2 (by simp)) with h2 | h2
        · exact h2.symm
        · have := hb.1 a h1; have := ha.1 b h2; omega
    subst e; congr 1
    refine sorted_unique f A B ha.2 hb.2 fun x => ⟨fun hx => ?_, fun hx => ?_⟩
    · rcases List.mem_cons.1 ((h x).1 (by simp [hx])) with rfl | h1
      · have := ha.1 x hx; omega
      · exact h1
    · rcases List.mem_cons.1 ((h x).2 (by simp [hx])) with rfl | h1
      · have := hb.1 x hx; omega
      · exact h1
theorem mem_targets (us : List Unp) (x : Int) : x ∈ targets us ↔ ∃ u ∈ us, ∃ a, u.arg = some a ∧ target u.op a u.offset = some x := by
  unfold targets; simp only [List.mem_filterMap, Option.bind_eq_some_iff]
theorem labelsE : OnlyP LabelsIs labels := by
  intro code r
  have hu := unpackE code
  unfold LabelsIs labels
  rcases hg : unpack code with ⟨us, e⟩
  rw [hg] at hu; dsimp only
  have ho := addNew_order (targets us) [] [] (by simp) (by simp)
  rw [List.nil_append] at ho
  constructor
  · rintro ⟨us', e', h1, h2⟩
    have := (hu _).1 h1; simp only [Prod.mk.injEq] at this; obtain ⟨rfl, rfl⟩ := this
    cases e' with
    | some e => exact h2
    | none =>
      obtain ⟨L, rfl, h3, h4, h5⟩ := h2
      dsimp only; congr 1
      refine sorted_unique (fun x => (targets us').idxOf x) _ _ h5 ho fun x => ?_
      rw [h4, addNew_mem, mem_targets]; simp
  · rintro rfl
    refine ⟨us, e, (hu _).2 rfl, ?_⟩
    cases e with
    | some e => rfl
    | none => exact ⟨_, rfl, addNew_nodup _ _ (by simp), fun x => by rw [addNew_mem, mem_targets]; simp, ho⟩

/-! ### The exception table -/

/-- `_parse_varint` after the first `val`, :736-743, where `b & 64` is the bit 6; None for the StopIteration of `next`. -/
def varintGo (val : Nat) : List Nat → Option (Nat × List Nat)
  | [] => none
  | b :: l => let v := val <<< 6 ||| (b &&& 63); if b.testBit 6 then varintGo v l else some (v, l)
def parseVarint (l : List Nat) : Option (Nat × List Nat) := varintGo 0 l
structure Entry where
  start : Nat
  stop : Nat
  target : Nat
  depth : Nat
  lasti : Bool
  deriving DecidableEq, Repr
/-- The four numbers of an entry, :750-754. -/
def quad (l : List Nat) : Option ((Nat × Nat × Nat × Nat) × List Nat) := do
  let (a, l) ← parseVarint l
  let (b, l) ← parseVarint l
  let (c, l) ← parseVarint l
  let (d, l) ← parseVarint l
  pure ((a, b, c, d), l)
def entryOf (q : Nat × Nat × Nat × Nat) : Entry := ⟨q.1 * 2, q.1 * 2 + q.2.1 * 2, q.2.2.1 * 2, q.2.2.2 >>> 1, decide (q.2.2.2 &&& 1 ≠ 0)⟩
def parseGo : Nat → List Nat → List Entry
  | 0, _ => []
  | n + 1, l => match quad l with | none => [] | some (q, l) => entryOf q :: parseGo n l
/-- `_parse_exception_table`, :745-759; each entry takes a byte at least. -/
def parseTable (l : List Nat) : List Entry := parseGo (l.length + 1) l

/-- The bytes up to the first one without the bit 64; their lower six bits are the digits, the highest first. Without such a byte the bytes run out. -/
def VarintIs (l : List Nat) (r : Option (Nat × List Nat)) : Prop :=
  (∃ p b t, l = p ++ b :: t ∧ (∀ x ∈ p, x / 64 % 2 = 1) ∧ b / 64 % 2 = 0 ∧ r = some ((p ++ [b]).foldl (fun v x => v * 64 + x % 64) 0, t)) ∨ ((∀ x ∈ l, x / 64 % 2 = 1) ∧ r = none)
theorem and64 (b : Nat) : b.testBit 6 = true ↔ b / 64 % 2 = 1 := by rw [Nat.testBit_eq_decide_div_mod_eq]; simp
theorem digit (v b : Nat) : v <<< 6 ||| (b &&& 63) = v * 64 + b % 64 := by
  have h1 : b &&& 63 = b % 64 := Nat.and_two_pow_sub_one_eq_mod b 6
  rw [h1, ← Nat.shiftLeft_add_eq_or_of_lt (show b % 64 < 2 ^ 6 by omega), Nat.shiftLeft_eq]
theorem varintGo_app : ∀ (p : List Nat) (v b : Nat) (t : List Nat), (∀ x ∈ p, x / 64 % 2 = 1) → b / 64 % 2 = 0 → varintGo v (p ++ b :: t) = some ((p ++ [b]).foldl (fun v x => v * 64 + x % 64) v, t)
  | [], v, b, t, _, h => by
    simp only [List.nil_append, varintGo, digit, List.foldl_cons, List.foldl_nil]
    rw [ite_eq_right (fun h1 => by have := (and64 b).1 h1; omega)]
  | a :: p, v, b, t, h1, h => by
    simp only [List.cons_append, varintGo, digit, List.foldl_cons]
    rw [ite_eq_left ((and64 a).2 (h1 a (by simp)))]; exact varintGo_app p _ b t (fun x hx => h1 x (by simp [hx])) h
theorem varintGo_none : ∀ (p : List Nat) (v : Nat), (∀ x ∈ p, x / 64 % 2 = 1) → varintGo v p = none
  | [], _, _ => rfl
  | a :: p, v, h => by
    simp only [varintGo]; rw [ite_eq_left ((and64 a).2 (h a (by simp)))]; exact varintGo_none p _ fun x hx => h x (by simp [hx])
theorem cons_all {a : Nat} {l : List Nat} (h : a / 64 % 2 = 1) (h1 : ∀ x ∈ l, x / 64 % 2 = 1) : ∀ x ∈ a :: l, x / 64 % 2 = 1 := fun x hx => (List.mem_cons.1 hx).elim (fun e => e ▸ h) (h1 x)
theorem bytes_cut : ∀ l : List Nat, (∃ p b t, l = p ++ b :: t ∧ (∀ x ∈ p, x / 64 % 2 = 1) ∧ b / 64 % 2 = 0) ∨ ∀ x ∈ l, x / 64 % 2 = 1
  | [] => .inr (by simp)
  | a :: l => by
    by_cases h : a / 64 % 2 = 1
    · rcases bytes_cut l with ⟨p, b, t, rfl, h1, h2⟩ | h1
      · exact .inl ⟨a :: p, b, t, rfl, cons_all h h1, h2⟩
      · exact .inr (cons_all h h1)
    · exact .inl ⟨[], a, l, rfl, by simp, by omega⟩
theorem varintE : OnlyP VarintIs parseVarint := by
  intro l r
  have key : ∀ r, VarintIs l r → r = parseVarint l := by
    rintro r (⟨p, b, t, rfl, h1, h2, rfl⟩ | ⟨h1, rfl⟩)
    · exact (varintGo_app p 0 b t h1 h2).symm
    · exact (varintGo_none l 0 h1).symm
  refine ⟨key r, ?_⟩
  rintro rfl
  rcases bytes_cut l with ⟨p, b, t, h0, h1, h2⟩ | h1
  · have h : VarintIs l _ := .inl ⟨p, b, t, h0, h1, h2, rfl⟩
    rw [← key _ h]; exact h
  · have h : VarintIs l _ := .inr ⟨h1, rfl⟩
    rw [← key _ h]; exact h

/-- `qs` are the numbers of the entries that can be read from `l` one after the other, and `t` is what is left. -/
def Reads : List Nat → List (Nat × Nat × Nat × Nat) → List Nat → Prop
  | l, [], t => l = t
  | l, (a, b, c, d) :: qs, t => ∃ l1 l2 l3 l4, VarintIs l (some (a, l1)) ∧ VarintIs l1 (some (b, l2)) ∧ VarintIs l2 (some (c, l3)) ∧ VarintIs l3 (some (d, l4)) ∧ Reads l4 qs t
/-- What is left has no four numbers more. An entry with the numbers `a`, `b`, `c`, `d` begins at the offset `2a`, ends at `2a + 2b`, has the target `2c`, the depth `d / 2`, and lasti if `d` is odd. -/
def TableIs (l : List Nat) (r : List Entry) : Prop := ∃ qs t, Reads l qs t ∧ (∀ q t', ¬ Reads t [q] t') ∧ r = qs.map fun q => ⟨2 * q.1, 2 * q.1 + 2 * q.2.1, 2 * q.2.2.1, q.2.2.2 / 2, decide (q.2.2.2 % 2 = 1)⟩
theorem varint_len (l : List Nat) (a : Nat) (l' : List Nat) (h : parseVarint l = some (a, l')) : l'.length < l.length := by
  rcases (varintE l _).2 h.symm with ⟨p, b, t, rfl, _, _, h3⟩ | ⟨_, h3⟩
  · simp at h3; rw [h3.2]; simp; omega
  · simp at h3
theorem quad_iff (l : List Nat) (a b c d : Nat) (t : List Nat) : quad l = some ((a, b, c, d), t) ↔ Reads l [(a, b, c, d)] t := by
  unfold Reads Reads quad
  simp only [varintE _ _, Option.bind_eq_bind, Option.pure_def]
  constructor
  · intro h
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨⟨a', l1⟩, h1, ⟨b', l2⟩, h2, ⟨c', l3⟩, h3, ⟨d', l4⟩, h4, h5⟩ := h
    simp only [Option.some.injEq, Prod.mk.injEq] at h5
    obtain ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩ := h5
    exact ⟨l1, l2, l3, l4, h1.symm, h2.symm, h3.symm, h4.symm, rfl⟩
  · rintro ⟨l1, l2, l3, l4, h1, h2, h3, h4, rfl⟩
    simp [← h1, ← h2, ← h3, ← h4]
theorem quad_len (l : List Nat) (q : Nat × Nat × Nat × Nat) (t : List Nat) (h : quad l = some (q, t)) : t.length < l.length := by
  obtain ⟨a, b, c, d⟩ := q
  obtain ⟨l1, l2, l3, l4, h1, h2, h3, h4, rfl⟩ := (quad_iff ..).1 h
  have := varint_len _ _ _ ((varintE _ _).1 h1).symm; have := varint_len _ _ _ ((varintE _ _).1 h2).symm
  have := varint_len _ _ _ ((varintE _ _).1 h3).symm; have := varint_len _ _ _ ((varintE _ _).1 h4).symm
  omega
theorem reads_cons (l : List Nat) (q : Nat × Nat × Nat × Nat) (qs : List (Nat × Nat × Nat × Nat)) (t : List Nat) : Reads l (q :: qs) t ↔ ∃ l', quad l = some (q, l') ∧ Reads l' qs t := by
  obtain ⟨a, b, c, d⟩ := q
  constructor
  · rintro ⟨l1, l2, l3, l4, h1, h2, h3, h4, h5⟩; exact ⟨l4, (quad_iff ..).2 ⟨l1, l2, l3, l4, h1, h2, h3, h4, rfl⟩, h5⟩
  · rintro ⟨l', h, h5⟩; obtain ⟨l1, l2, l3, l4, h1, h2, h3, h4, rfl⟩ := (quad_iff ..).1 h; exact ⟨l1, l2, l3, l4, h1, h2, h3, h4, h5⟩
theorem entry_eq (q : Nat × Nat × Nat × Nat) : entryOf q = ⟨2 * q.1, 2 * q.1 + 2 * q.2.1, 2 * q.2.2.1, q.2.2.2 / 2, decide (q.2.2.2 % 2 = 1)⟩ := by
  unfold entryOf
  have h : (q.2.2.2 &&& 1 ≠ 0) ↔ q.2.2.2 % 2 = 1 := by rw [Nat.and_one_is_mod]; omega
  simp only [Entry.mk.injEq, decide_eq_decide, h, and_true, Nat.shiftRight_eq_div_pow, Nat.pow_one]; omega
theorem parseGo_reads : ∀ (n : Nat) (l : List Nat) (qs : List (Nat × Nat × Nat × Nat)) (t : List Nat), l.length < n → Reads l qs t → quad t = none → parseGo n l = qs.map entryOf
  | 0, _, _, _, h, _, _ => by omega
  | n + 1, l, [], t, _, h, h1 => by
    have : l = t := h
    subst this; unfold parseGo; rw [h1]; rfl
  | n + 1, l, q :: qs, t, h0, h, h1 => by
    obtain ⟨l', h2, h3⟩ := (reads_cons ..).1 h
    unfold parseGo; rw [h2]; have := quad_len _ _ _ h2
    simp only [List.map_cons]; rw [parseGo_reads n l' qs t (by omega) h3 h1]
theorem reads_all : ∀ (n : Nat) (l : List Nat), l.length < n → ∃ qs t, Reads l qs t ∧ quad t = none
  | 0, _, h => by omega
  | n + 1, l, h => by
    cases hq : quad l with
    | none => exact ⟨[], l, rfl, hq⟩
    | some p => obtain ⟨q, l'⟩ := p
                have := quad_len _ _ _ hq
                obtain ⟨qs, t, h1, h2⟩ := reads_all n l' (by omega)
                exact ⟨q :: qs, t, (reads_cons ..).2 ⟨l', hq, h1⟩, h2⟩
theorem no_quad (t : List Nat) : quad t = none ↔ ∀ q t', ¬ Reads t [q] t' := by
  constructor
  · rintro h ⟨a, b, c, d⟩ t' h1; rw [(quad_iff ..).2 h1] at h; simp at h
  · intro h; cases hq : quad t with
    | none => rfl
    | some p => obtain ⟨⟨a, b, c, d⟩, t'⟩ := p; exact absurd ((quad_iff ..).1 hq) (h _ _)
theorem tableE : OnlyP TableIs parseTable := by
  intro l r
  have key : ∀ r, TableIs l r → r = parseTable l := by
    rintro r ⟨qs, t, h1, h2, rfl⟩
    unfold parseTable; rw [parseGo_reads _ l qs t (by omega) h1 ((no_quad t).2 h2)]
    exact List.map_congr_left fun q _ => (entry_eq q).symm
  refine ⟨key r, ?_⟩
  rintro rfl
  obtain ⟨qs, t, h1, h2⟩ := reads_all _ l (Nat.lt_succ_self _)
  have h : TableIs l _ := ⟨qs, t, h1, (no_quad t).1 h2, rfl⟩
  rw [← key _ h]; exact h

/-! The encoder, `assemble_emit_exception_table_item` and `assemble_emit_exception_table_entry`, Python/assemble.c:104-155. -/

/-- `value` with the bit `msb`, 0 or 128, on the first byte. -/
def encItem (v msb : Nat) : List Nat :=
  if v ≥ 2 ^ 24 then [v / 2 ^ 24 + 64 + msb, v / 2 ^ 18 % 64 + 64, v / 2 ^ 12 % 64 + 64, v / 2 ^ 6 % 64 + 64, v % 64]
  else if v ≥ 2 ^ 18 then [v / 2 ^ 18 + 64 + msb, v / 2 ^ 12 % 64 + 64, v / 2 ^ 6 % 64 + 64, v % 64]
  else if v ≥ 2 ^ 12 then [v / 2 ^ 12 + 64 + msb, v / 2 ^ 6 % 64 + 64, v % 64]
  else if v ≥ 2 ^ 6 then [v / 2 ^ 6 + 64 + msb, v % 64] else [v + msb]
/-- An entry of the assembler: start, size and target in code units. -/
def encEntry (e : Nat × Nat × Nat × Nat × Bool) : List Nat := encItem e.1 128 ++ encItem e.2.1 0 ++ encItem e.2.2.1 0 ++ encItem (e.2.2.2.1 * 2 + e.2.2.2.2.toNat) 0
theorem enc_parse (v msb : Nat) (t : List Nat) (hv : v < 2 ^ 30) (hm : msb = 0 ∨ msb = 128) : parseVarint (encItem v msb ++ t) = some (v, t) := by
  unfold encItem
  have go : ∀ (p : List Nat) (b : Nat), (∀ x ∈ p, x / 64 % 2 = 1) → b / 64 % 2 = 0 → (p ++ [b]).foldl (fun v x => v * 64 + x % 64) 0 = v → parseVarint ((p ++ [b]) ++ t) = some (v, t) := fun p b h1 h2 h3 => by
    rw [List.append_assoc]; exact (varintGo_app p 0 b t h1 h2).trans (by rw [h3])
  split
  · refine go [_, _, _, _] _ ?_ ?_ ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; rcases hm with rfl | rfl <;> omega
    · omega
    · simp only [List.cons_append, List.nil_append, List.foldl_cons, List.foldl_nil]; rcases hm with rfl | rfl <;> omega
  split
  · refine go [_, _, _] _ ?_ ?_ ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; rcases hm with rfl | rfl <;> omega
    · omega
    · simp only [List.cons_append, List.nil_append, List.foldl_cons, List.foldl_nil]; rcases hm with rfl | rfl <;> omega
  split
  · refine go [_, _] _ ?_ ?_ ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; rcases hm with rfl | rfl <;> omega
    · omega
    · simp only [List.cons_append, List.nil_append, List.foldl_cons, List.foldl_nil]; rcases hm with rfl | rfl <;> omega
  split
  · refine go [_] _ ?_ ?_ ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]; rcases hm with rfl | rfl <;> omega
    · omega
    · simp only [List.cons_append, List.nil_append, List.foldl_cons, List.foldl_nil]; rcases hm with rfl | rfl <;> omega
  · refine go [] _ (by simp) ?_ ?_
    · rcases hm with rfl | rfl <;> omega
    · simp only [List.nil_append, List.foldl_cons, List.foldl_nil]; rcases hm with rfl | rfl <;> omega
/-- `_parse_exception_table` gives back what the assembler wrote. -/
def TableLaw : Prop := ∀ es : List (Nat × Nat × Nat × Nat × Bool), (∀ e ∈ es, e.1 < 2 ^ 30 ∧ e.2.1 < 2 ^ 30 ∧ e.2.2.1 < 2 ^ 30 ∧ e.2.2.2.1 < 2 ^ 29) →
  parseTable (es.flatMap encEntry) = es.map fun e => ⟨2 * e.1, 2 * (e.1 + e.2.1), 2 * e.2.2.1, e.2.2.2.1, e.2.2.2.2⟩
theorem tableLaw_proven : TableLaw := by
  intro es h
  have hq : ∀ (e : Nat × Nat × Nat × Nat × Bool) (t : List Nat), (e.1 < 2 ^ 30 ∧ e.2.1 < 2 ^ 30 ∧ e.2.2.1 < 2 ^ 30 ∧ e.2.2.2.1 < 2 ^ 29) → quad (encEntry e ++ t) = some ((e.1, e.2.1, e.2.2.1, e.2.2.2.1 * 2 + e.2.2.2.2.toNat), t) := by
    intro e t ⟨h1, h2, h3, h4⟩
    have hb := Bool.toNat_le e.2.2.2.2
    unfold quad encEntry
    simp only [List.append_assoc]
    rw [enc_parse _ _ _ h1 (.inr rfl)]; simp only [Option.bind_eq_bind, Option.bind_some]
    rw [enc_parse _ _ _ h2 (.inl rfl)]; simp only [Option.bind_some]
    rw [enc_parse _ _ _ h3 (.inl rfl)]; simp only [Option.bind_some]
    rw [enc_parse _ _ _ (by omega) (.inl rfl)]; rfl
  have hr : Reads (es.flatMap encEntry) (es.map fun e => (e.1, e.2.1, e.2.2.1, e.2.2.2.1 * 2 + e.2.2.2.2.toNat)) [] := by
      induction es with
    | nil => rfl
    | cons e es ih => rw [List.flatMap_cons, List.map_cons, reads_cons]; exact ⟨_, hq e _ (h e (by simp)), ih fun x hx => h x (by simp [hx])⟩
  unfold parseTable
  rw [parseGo_reads _ _ _ [] (by omega) hr (by decide), List.map_map]
  refine List.map_congr_left fun e _ => ?_
  obtain ⟨a, b, c, d, f⟩ := e
  rw [Function.comp, entry_eq]
  simp only [Entry.mk.injEq]
  cases f <;> simp <;> omega

/-! ### `findlinestarts`, :993-1005 -/

/-- `last` is None before the first item, where `lastline` is False. -/
def startsFrom (last : Option (Option Int)) : List (Nat × Nat × Option Int) → List (Nat × Option Int)
  | [] => []
  | (a, _, n) :: l => if some n ≠ last then (a, n) :: startsFrom (some n) l else startsFrom last l
def lineStarts (l : List (Nat × Nat × Option Int)) : List (Nat × Option Int) := startsFrom none l
/-- An item of `co_lines()` counts if it is the first or its line is not that of the item before. -/
def StartsIs (l : List (Nat × Nat × Option Int)) (r : List (Nat × Option Int)) : Prop :=
  r = (l.mapIdx fun i x => (i, x)).filterMap fun p => if p.1 = 0 ∨ (l[p.1 - 1]?.map fun y => y.2.2) ≠ some p.2.2.2 then some (p.2.1, p.2.2.2) else none
theorem starts_go : ∀ (l p : List (Nat × Nat × Option Int)), startsFrom (p.getLast?.map fun y => y.2.2) l =
    (l.mapIdx fun i x => (p.length + i, x)).filterMap fun q => if q.1 = 0 ∨ ((p ++ l)[q.1 - 1]?.map fun y => y.2.2) ≠ some q.2.2.2 then some (q.2.1, q.2.2.2) else none
  | [], p => by simp [startsFrom]
  | (a, b, n) :: l, p => by
    have h := starts_go l (p ++ [(a, b, n)])
    simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.map_some, List.append_assoc, List.cons_append, List.nil_append, List.length_append, List.length_cons, List.length_nil] at h
    rw [List.mapIdx_cons, List.filterMap_cons]
    have hc : (p.length + 0 = 0 ∨ ((p ++ (a, b, n) :: l)[p.length + 0 - 1]?.map fun y => y.2.2) ≠ some n) ↔ some n ≠ (p.getLast?.map fun y => y.2.2) := by
      rcases List.eq_nil_or_concat p with rfl | ⟨q, x, rfl⟩
      · simp
      · simp [List.getElem?_append]; exact ⟨fun h e => h e.symm, fun h e => h e.symm⟩
    have e : (fun (i : Nat) (x : Nat × Nat × Option Int) => (p.length + (0 + 1) + i, x)) = fun i x => (p.length + (i + 1), x) := by funext i x; congr 1; omega
    rw [e] at h
    simp only [startsFrom, hc]
    by_cases h1 : some n ≠ (p.getLast?.map fun y => y.2.2)
    · rw [ite_eq_left h1, ite_eq_left h1, h]
    · rw [ite_eq_right h1, ite_eq_right h1]; dsimp only
      rw [← h]; have : (p.getLast?.map fun y => y.2.2) = some n := by simpa using Eq.symm (Classical.not_not.1 h1)
      rw [this]
theorem startsE : OnlyP StartsIs lineStarts := fun l r => by
  have := starts_go l []
  simp only [List.getLast?_nil, Option.map_none, List.length_nil, Nat.zero_add, List.nil_append] at this
  unfold StartsIs lineStarts; rw [this]

/-! ### `pretty_flags`, :171-183 -/

def flagNames : List (Nat × String) := [(1, "OPTIMIZED"), (2, "NEWLOCALS"), (4, "VARARGS"), (8, "VARKEYWORDS"), (16, "NESTED"), (32, "GENERATOR"), (64, "NOFREE"), (128, "COROUTINE"), (256, "ITERABLE_COROUTINE"), (512, "ASYNC_GENERATOR"), (0x4000000, "HAS_DOCSTRING"), (0x8000000, "METHOD")]
def hexNat (n : Nat) : PStr := cs "0x" ++ (Nat.toDigits 16 n).map Char.toNat
def hex (n : Int) : PStr := if n < 0 then cs "-" ++ hexNat n.natAbs else hexNat n.natAbs
def flagName (f : Nat) : PStr := match flagNames.lookup f with | some s => cs s | none => hexNat f
/-- `flags & (1 << i)`, of an int of any sign. -/
def bit (f : Int) (i : Nat) : Bool := decide (f / 2 ^ i % 2 = 1)
/-- The loop for `i` with `n` rounds left: the names, and whether it ended by the break; else what is left of the flags. -/
def flagsGo : Nat → Nat → Int → List PStr
  | 0, _, f => [hex f]
  | n + 1, i, f => if bit f i then (let f' := f - 2 ^ i; flagName (2 ^ i) :: if f' = 0 then [] else flagsGo n (i + 1) f') else flagsGo n (i + 1) f
def prettyFlags (f : Int) : PStr := join (cs ", ") (flagsGo 32 0 f)
/-- The name, or the hexadecimal number, of each of the bits 0 to 31 that is set, and then what is above them as one number, if it is not 0, or if no bit is set at all. -/
def FlagsIs (f : Int) (r : PStr) : Prop :=
  r = join (cs ", ") (((List.range 32).filter fun i => f / 2 ^ i % 2 = 1).map (fun i => flagName (2 ^ i)) ++ if f = 0 ∨ f / 2 ^ 32 ≠ 0 then [hex (f / 2 ^ 32 * 2 ^ 32)] else [])
theorem div_up (f : Int) (i j : Nat) (h : i ≤ j) : f / 2 ^ j = f / 2 ^ i / 2 ^ (j - i) := by
  rw [Int.ediv_ediv_of_nonneg (Int.le_of_lt (Int.pow_pos (by omega))), ← Int.pow_add]; congr 2; omega
theorem flags_go : ∀ (n i : Nat) (f : Int), f % 2 ^ i = 0 → flagsGo n i f =
    ((List.range' i n).filter fun j => f / 2 ^ j % 2 = 1).map (fun j => flagName (2 ^ j)) ++ if f = 0 ∨ f / 2 ^ (i + n) ≠ 0 then [hex (f / 2 ^ (i + n) * 2 ^ (i + n))] else []
  | 0, i, f, h => by
    have hp : (0 : Int) < 2 ^ i := Int.pow_pos (by omega)
    have e : f / 2 ^ i * 2 ^ i = f := by have := Int.mul_ediv_add_emod f (2 ^ i); rw [h] at this; rw [Int.mul_comm]; omega
    have hc : f = 0 ∨ f / 2 ^ (i + 0) ≠ 0 := by
      by_cases h1 : f = 0
      · exact .inl h1
      · right; intro h2; rw [Nat.add_zero] at h2; rw [h2] at e; simp at e; exact h1 e.symm
    rw [ite_eq_left hc]; simp [flagsGo, e]
  | n + 1, i, f, h => by
    have hp : (0 : Int) < 2 ^ i := Int.pow_pos (by omega)
    have hf : f = 2 ^ i * (f / 2 ^ i) := by have := Int.mul_ediv_add_emod f (2 ^ i); omega
    have h2 : (2 : Int) ^ (i + 1) = 2 ^ i * 2 := Int.pow_succ ..
    have hq : f / 2 ^ (i + 1) = f / 2 ^ i / 2 := by rw [div_up f i (i + 1) (by omega)]; congr 1; rw [Nat.add_sub_cancel_left]; rfl
    rw [List.range'_succ, List.filter_cons, show i + (n + 1) = i + 1 + n by omega]
    unfold flagsGo bit
    by_cases hb : f / 2 ^ i % 2 = 1
    · have hf0 : f ≠ 0 := by rintro rfl; simp at hb
      have hf' : f - 2 ^ i = 2 ^ (i + 1) * (f / 2 ^ (i + 1)) := by
        rw [hq, h2, Int.mul_assoc, show 2 * (f / 2 ^ i / 2) = f / 2 ^ i - 1 by omega, Int.mul_sub, ← hf]; omega
      have hd : ∀ j, i + 1 ≤ j → (f - 2 ^ i) / 2 ^ j = f / 2 ^ j := fun j hj => by
        rw [div_up _ (i + 1) j hj, div_up f (i + 1) j hj, hf', Int.mul_ediv_cancel_left _ (by rw [h2]; omega)]
      have hfil : ((List.range' (i + 1) n).filter fun j => (f - 2 ^ i) / 2 ^ j % 2 = 1) = (List.range' (i + 1) n).filter fun j => f / 2 ^ j % 2 = 1 :=
        List.filter_congr fun j hj => by rw [hd j (List.mem_range'_1.1 hj).1]
      have ih := flags_go n (i + 1) (f - 2 ^ i) (by rw [hf', Int.mul_emod_right])
      rw [hfil, hd _ (by omega)] at ih
      simp only [hb, decide_true, ite_true, List.map_cons, List.cons_append, hf0, false_or]
      congr 1
      by_cases h0 : f - 2 ^ i = 0
      · rw [ite_eq_left h0]
        have hz : ∀ j, i + 1 ≤ j → f / 2 ^ j = 0 := fun j hj => by rw [← hd j hj, h0]; simp
        rw [ite_eq_right (fun h => h (hz _ (by omega))), List.filter_eq_nil_iff.2 (fun j hj => by rw [hz j (List.mem_range'_1.1 hj).1]; simp)]; rfl
      · rw [ite_eq_right h0, ih]; simp only [h0, false_or]
    · have hm : f % 2 ^ (i + 1) = 0 := by
        have : f = 2 ^ (i + 1) * (f / 2 ^ i / 2) := by rw [h2, Int.mul_assoc, show 2 * (f / 2 ^ i / 2) = f / 2 ^ i by omega]; exact hf
        rw [this, Int.mul_emod_right]
      simp only [hb, decide_false, Bool.false_eq_true, ite_false]
      exact flags_go n (i + 1) f hm
theorem flagsE : OnlyP FlagsIs prettyFlags := fun f r => by
  have := flags_go 32 0 f (by simp [Int.emod_one])
  rw [Nat.zero_add, ← List.range_eq_range'] at this
  unfold FlagsIs prettyFlags; rw [this]
end PyLean.CoreLibs.DisMod
