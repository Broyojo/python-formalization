import PyLean.CoreLibs.Una.Laws

/-! The packed table: what the functions read, and the two searches. -/

namespace PyLean.CoreLibs.Una
open PyLean.CoreLibs PyLean.CoreLibs.Loop
variable (B : Bytes)

theorem byte_lt (i : Nat) : byte B i < 256 := Nat.mod_lt _ (by decide)
theorem high_bit : ∀ b, b < 256 → (b &&& 0x80 = 0 ↔ b < 128) := by decide +kernel
theorem low_bits (b : Nat) : b &&& 0x7f = b % 128 := Nat.and_two_pow_sub_one_eq_mod b 7
theorem bit_one (b : Nat) : b &&& 1 = b % 2 := Nat.and_two_pow_sub_one_eq_mod b 1
theorem half (b : Nat) : b >>> 1 = b / 2 := Nat.shiftRight_eq_div_pow b 1
theorem num_le {i n j : Nat} (h : Num B i n j) : i < j := by
  induction h with
  | last => omega
  | more _ _ ih => omega
theorem or_add (res b shift : Nat) (h : res < 2 ^ shift) : res ||| (b <<< shift) = res + b * 2 ^ shift := by
  rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt h, Nat.shiftLeft_eq, Nat.add_comm]
theorem varint_loop {i n j : Nat} (h : Num B i n j) : ∀ (f shift res : Nat), j ≤ i + f → res < 2 ^ shift → varintLoop B f i shift res = (j, res + n * 2 ^ shift) := by
  induction h with
  | @last i h =>
    intro f shift res hf hr
    cases f with
    | zero => omega
    | succ f =>
      unfold varintLoop; dsimp only
      rw [low_bits, or_add _ _ _ hr, if_pos ((high_bit _ (byte_lt B i)).2 h), Nat.mod_eq_of_lt h]
  | @more i n j h g ih =>
    intro f shift res hf hr
    have := num_le B g
    cases f with
    | zero => omega
    | succ f =>
      have lt := byte_lt B i
      unfold varintLoop; dsimp only
      rw [low_bits, or_add _ _ _ hr, if_neg (by rw [high_bit _ lt]; omega), show byte B i % 128 = byte B i - 128 by omega]
      have p : 2 ^ (shift + 7) = 128 * 2 ^ shift := by rw [Nat.pow_add, Nat.mul_comm]
      have q : (byte B i - 128) * 2 ^ shift ≤ 127 * 2 ^ shift := Nat.mul_le_mul_right _ (by omega)
      rw [ih f (shift + 7) _ (by omega) (by rw [p]; omega), p]
      congr 1
      rw [Nat.add_mul, Nat.add_assoc]; congr 2
      rw [← Nat.mul_assoc, Nat.mul_comm n 128]
theorem varint_law {i n j : Nat} (h : Number B i n j) : varint B i = (j, n) := by
  unfold varint; rw [varint_loop B h.1 5 0 0 h.2 (by decide)]; simp
theorem node_law {i n j : Nat} (h : Number B i n j) : decodeNode B i = (j, decide (n % 2 = 1)) := by
  unfold decodeNode; rw [varint_law B h]; dsimp only; rw [bit_one]
  congr 1; apply decide_eq_decide.2; omega
theorem final_law {i n j : Nat} (h : Number B i n j) : isFinal B i = decide (n % 2 = 1) := by
  unfold isFinal; rw [varint_law B h]; dsimp only; rw [bit_one]; apply decide_eq_decide.2; omega
theorem count_law {i n j : Nat} (h : Number B i n j) : descendants B i = n / 2 := by
  unfold descendants; rw [varint_law B h]; exact half n
theorem no_edge {prev i j : Nat} (h : Number B i 0 j) : decodeEdge B true prev i = none := by unfold decodeEdge; rw [varint_law B h]; rfl
theorem edge_law {isFirst : Bool} {prev i n j : Nat} {s : List Nat} {lo : Nat} (h : Number B i n j) (z : ¬ (n = 0 ∧ isFirst = true)) (l : Label B n j s lo) :
    decodeEdge B isFirst prev i = some ⟨decide (n % 2 = 1), s.length, lo, prev + n / 4⟩ := by
  unfold decodeEdge; rw [varint_law B h]; dsimp only; rw [if_neg z, half, half, bit_one, bit_one]
  have a : decide (n % 2 ≠ 0) = decide (n % 2 = 1) := decide_eq_decide.2 (by omega)
  have b : n / 2 / 2 = n / 4 := by omega
  have c := l.1
  by_cases q : n / 2 % 2 = 1
  · rw [if_pos q] at c; rw [if_pos (by omega), a, b, c.1, c.2]
  · rw [if_neg q] at c; rw [if_neg (by omega), a, b, c.1, c.2]

/-! One edge -/
theorem text_length (name : Nat → Nat) (n : Nat) : (text name n).length = n := by simp [text]
theorem text_cons (name : Nat → Nat) (n : Nat) : text name (n + 1) = up (name 0) :: text (fun i => name (i + 1)) n := by simp [text, List.range_succ_eq_map]
theorem text_split (name : Nat → Nat) (a b : Nat) : text name (a + b) = text name a ++ text (fun i => name (a + i)) b := by
  unfold text; rw [List.range_add, List.map_append, List.map_map]; rfl
theorem match_loop (name : Nat → Nat) (label pos : Nat) (s : List Nat) : ∀ i n, s.length ≤ n → (∀ j, j < s.length → byte B (label + (i + j)) = s.getD j 0) →
    matchLoop B label name pos s.length i = if s <+: text (fun j => name (pos + (i + j))) n then 1 else if 0 < i ∨ s.head? = some (up (name (pos + i))) then -1 else 0 := by
  induction s with
  | nil => intro i n _ _; simp [matchLoop]
  | cons a s ih =>
    intro i n hn hb
    have h0 : byte B (label + i) = a := by have := hb 0 (by simp); simpa using this
    cases n with
    | zero => simp at hn
    | succ n =>
      rw [List.length_cons, matchLoop, h0, text_cons]
      by_cases q : a = up (name (pos + i))
      · rw [if_neg (by simpa using q)]
        rw [ih (i + 1) n (by simpa using hn) (fun j hj => by have := hb (j + 1) (by simpa using hj); rw [show i + 1 + j = i + (j + 1) by omega]; simpa using this)]
        have e : (fun j => name (pos + (i + (j + 1)))) = fun j => name (pos + (i + 1 + j)) := by funext j; congr 2; omega
        rw [e]
        simp only [Nat.add_zero, List.cons_prefix_cons, ← q, true_and, List.head?_cons, or_true, if_true, Nat.succ_pos, true_or]
      · rw [if_pos q]
        simp only [Nat.add_zero, List.cons_prefix_cons, q, false_and, if_false, List.head?_cons, Option.some.injEq, or_false]
theorem match_law (name : Nat → Nat) (namelen : Nat) (s : List Nat) (label pos : Nat) (hp : pos < namelen) (hs : s ≠ []) (hb : ∀ i, i < s.length → byte B (label + i) = s.getD i 0) :
    matchEdge B name namelen s.length label pos = (if s.length > 1 ∧ namelen - pos < s.length then 0 else if s <+: text (fun i => name (pos + i)) (namelen - pos) then 1 else if s.head? = some (up (name pos)) then -1 else 0) := by
  unfold matchEdge
  have l : 0 < s.length := List.length_pos_iff.2 hs
  by_cases q : s.length > 1 ∧ namelen - pos < s.length
  · rw [if_pos q, if_pos (by omega)]
  · rw [if_neg q, if_neg (by omega)]
    have := match_loop B name label pos s 0 (namelen - pos) (by omega) (by simpa using hb)
    simpa using this

/-! Places in a list of names -/
theorem find_append (a b : List (List Nat)) (x : List Nat) : (a ++ b).findIdx? (· == x) = match a.findIdx? (· == x) with | some i => some i | none => (b.findIdx? (· == x)).map (· + a.length) := by
  rw [List.findIdx?_append]; cases a.findIdx? (· == x) <;> rfl
theorem find_sub (s y : List Nat) (sub : List (List Nat)) : (sub.map (s ++ ·)).findIdx? (· == s ++ y) = sub.findIdx? (· == y) := by
  rw [List.findIdx?_map]; congr 1; funext n; rw [Bool.eq_iff_iff]; simp [Function.comp]
theorem find_none (l : List (List Nat)) (x : List Nat) (h : x ∉ l) : l.findIdx? (· == x) = none := by
  rw [List.findIdx?_eq_none_iff]; intro n hn; simp; rintro rfl; exact h hn
/-- No name is empty after an edge. -/
theorem edge_names {m : Mode} {names : List (List Nat)} (h : Spells B m names) : ∀ isFirst prev e, m = .edges isFirst prev e → [] ∉ names := by
  induction h with
  | node => intro _ _ _ h; simp at h
  | none => simp
  | last _ _ l => intro _ _ _ _ m; rw [List.mem_map] at m; obtain ⟨n, _, e⟩ := m; exact l.2.2.1 (List.append_eq_nil_iff.1 e).1
  | more _ _ _ l _ _ _ _ ih =>
    intro _ _ _ _ m; rw [List.mem_append, List.mem_map] at m
    rcases m with ⟨n, _, e⟩ | m
    · exact l.2.2.1 (List.append_eq_nil_iff.1 e).1
    · exact ih _ _ _ rfl m
theorem spells_count {off : Nat} {names : List (List Nat)} (h : Spells B (.node off) names) : descendants B off = names.length := by
  cases h with
  | node a b c =>
    rw [count_law B a, b, List.length_append]
    split <;> rfl

/-! The search for a name -/
def At (r : Nat) (i : Option Nat) : Int := match i with | some i => ((r + i : Nat) : Int) | none => -1
variable (name : Nat → Nat) (namelen : Nat)
def rest (pos : Nat) : List Nat := text (fun i => name (pos + i)) (namelen - pos)
theorem rest_nil (pos : Nat) (h : ¬ pos < namelen) : rest name namelen pos = [] := by unfold rest; rw [show namelen - pos = 0 by omega]; rfl
theorem rest_head (pos : Nat) (h : pos < namelen) : (rest name namelen pos).head? = some (up (name pos)) := by
  unfold rest; obtain ⟨n, e⟩ : ∃ n, namelen - pos = n + 1 := ⟨namelen - pos - 1, by omega⟩
  rw [e, text_cons]; rfl
theorem rest_drop (pos : Nat) (s : List Nat) (h : s <+: rest name namelen pos) (hs : s.length ≤ namelen - pos) : rest name namelen pos = s ++ rest name namelen (pos + s.length) := by
  unfold rest at *
  rw [show namelen - pos = s.length + (namelen - (pos + s.length)) by omega, text_split] at h ⊢
  have := List.prefix_iff_eq_take.1 h
  rw [List.take_left' (text_length _ _)] at this
  rw [← this]; congr 2; funext i; congr 1; omega
/-- What a turn at an edge does -/
theorem edge_turn {isFirst : Bool} {prev e n j : Nat} {s : List Nat} {lo : Nat} (a : Number B e n j) (z : ¬ (n = 0 ∧ isFirst = true)) (l : Label B n j s lo) (fin : Bool) (pos result : Nat) (hp : pos < namelen) :
    (∃ x, rest name namelen pos = s ++ x ∧ x = rest name namelen (pos + s.length) ∧ lookTurn B name namelen ⟨.edges isFirst prev e, fin, pos, result⟩ = .inl ⟨.node (prev + n / 4), fin, pos + s.length, if fin then result + 1 else result⟩) ∨
    (¬ s <+: rest name namelen pos ∧ ((lookTurn B name namelen ⟨.edges isFirst prev e, fin, pos, result⟩ = .inr (-1) ∧ s.head? = (rest name namelen pos).head?) ∨
      lookTurn B name namelen ⟨.edges isFirst prev e, fin, pos, result⟩ = if n % 2 = 1 then .inr (-1) else .inl ⟨.edges false (prev + n / 4) (lo + s.length), fin, pos, result + descendants B (prev + n / 4)⟩)) := by
  have m := match_law B name namelen s lo pos hp l.2.2.1 l.2.1
  have t : lookTurn B name namelen ⟨.edges isFirst prev e, fin, pos, result⟩ = (let matched := matchEdge B name namelen s.length lo pos
      if matched = -1 then .inr (-1) else if matched ≠ 0 then .inl ⟨.node (prev + n / 4), fin, pos + s.length, if fin then result + 1 else result⟩
      else if n % 2 = 1 then .inr (-1) else .inl ⟨.edges false (prev + n / 4) (lo + s.length), fin, pos, result + descendants B (prev + n / 4)⟩) := by
    unfold lookTurn; dsimp only; rw [edge_law B a z l]; simp only [decide_eq_true_eq]
  rw [t]; dsimp only; rw [m]
  have le (p : s <+: rest name namelen pos) : s.length ≤ namelen - pos := by have := p.length_le; unfold rest at this; rwa [text_length] at this
  by_cases q : s.length > 1 ∧ namelen - pos < s.length
  · right; rw [if_pos q]; exact ⟨fun p => by have := le p; omega, .inr (by simp)⟩
  · rw [if_neg q]
    by_cases p : s <+: rest name namelen pos
    · left; refine ⟨_, rest_drop name namelen pos s p (le p), rfl, ?_⟩
      rw [if_pos (show s <+: text (fun i => name (pos + i)) (namelen - pos) from p)]; simp
    · right; refine ⟨p, ?_⟩
      rw [if_neg (show ¬ s <+: text (fun i => name (pos + i)) (namelen - pos) from p)]
      by_cases r : s.head? = some (up (name pos))
      · left; rw [if_pos r]; exact ⟨by simp, by rw [rest_head name namelen pos hp]; exact r⟩
      · right; rw [if_neg r]; simp
theorem look_law {m : Mode} {names : List (List Nat)} (h : Spells B m names) : ∀ (fin : Bool) (pos result : Nat), (∀ off, m = .node off → Runs (lookTurn B name namelen) ⟨m, fin, pos, result⟩ (At result (names.findIdx? (· == rest name namelen pos)))) ∧
    (∀ isFirst prev e, m = .edges isFirst prev e → pos < namelen → Runs (lookTurn B name namelen) ⟨m, fin, pos, result⟩ (At (result + fin.toNat) (names.findIdx? (· == rest name namelen pos)))) := by
  -- an edge: its label is the next part of the name, or nothing after it can be found in its names
  have skip (s : List Nat) (sub : List (List Nat)) (x : List Nat) (p : ¬ s <+: x) : (sub.map (s ++ ·)).findIdx? (· == x) = none := find_none _ _ fun m => by
    rw [List.mem_map] at m; obtain ⟨n, _, e⟩ := m; exact p ⟨n, e⟩
  have res (fin : Bool) (r : Nat) : (if fin then r + 1 else r) = r + fin.toNat := by cases fin <;> rfl
  induction h with
  | @node off num e names' a b c ih =>
    intro fin pos result
    refine ⟨fun _ _ => ?_, fun _ _ _ h => by simp at h⟩
    by_cases hp : pos < namelen
    · have t : lookTurn B name namelen ⟨.node off, fin, pos, result⟩ = .inl ⟨.edges true e e, decide (num % 2 = 1), pos, result⟩ := by unfold lookTurn; dsimp only; rw [if_pos hp, node_law B a]
      refine .again t ?_
      have := (ih (decide (num % 2 = 1)) pos result).2 _ _ _ rfl hp
      have ne : rest name namelen pos ≠ [] := fun z => by have := rest_head name namelen pos hp; rw [z] at this; simp at this
      have f : At (result + (decide (num % 2 = 1)).toNat) (names'.findIdx? (· == rest name namelen pos)) = At result (((if num % 2 = 1 then [[]] else []) ++ names').findIdx? (· == rest name namelen pos)) := by
        by_cases q : num % 2 = 1
        · rw [if_pos q, find_append, find_none [[]] _ (by simpa using ne)]
          simp only [q, decide_true, Bool.toNat_true, List.length_cons, List.length_nil]
          cases names'.findIdx? (· == rest name namelen pos) with
          | none => rfl
          | some i => simp [At]; omega
        · rw [if_neg q]; simp [q]
      rw [← f]; exact this
    · rw [rest_nil name namelen pos hp]
      have t : lookTurn B name namelen ⟨.node off, fin, pos, result⟩ = .inr (if num % 2 = 1 then (result : Int) else -1) := by
        unfold lookTurn; dsimp only; rw [if_neg hp, final_law B a]; by_cases q : num % 2 = 1 <;> simp [q]
      have f : At result (((if num % 2 = 1 then [[]] else []) ++ names').findIdx? (· == ([] : List Nat))) = (if num % 2 = 1 then (result : Int) else -1) := by
        by_cases q : num % 2 = 1
        · simp [q, At, List.findIdx?_cons]
        · rw [if_neg q, if_neg q, List.nil_append, find_none _ _ (edge_names B c _ _ _ rfl)]; rfl
      rw [f]; exact .stop t
  | none a => exact fun fin pos result => ⟨fun _ h => by simp at h, fun _ _ _ _ _ => .stop (by unfold lookTurn; dsimp only; rw [no_edge B a]; rfl)⟩
  | @last isFirst prev e num j lo s sub a q l c ih =>
    intro fin pos result
    refine ⟨fun _ h => by simp at h, fun _ _ _ _ hp => ?_⟩
    rcases edge_turn B name namelen a (by omega) l fin pos result hp (isFirst := isFirst) (prev := prev) with ⟨x, e1, e2, t⟩ | ⟨p, t⟩
    · refine .again t ?_
      rw [e1, find_sub, res, e2]; exact (ih fin (pos + s.length) _).1 _ rfl
    · rw [skip _ _ _ p]
      rcases t with ⟨t, _⟩ | t
      · exact .stop t
      · rw [if_pos q] at t; exact .stop t
  | @more isFirst prev e num j lo s sub names' a q z l c d dis ih1 ih2 =>
    intro fin pos result
    refine ⟨fun _ h => by simp at h, fun _ _ _ _ hp => ?_⟩
    rcases edge_turn B name namelen a z l fin pos result hp with ⟨x, e1, e2, t⟩ | ⟨p, t⟩
    · refine .again t ?_
      have no : s ++ x ∉ names' := fun m => dis _ m (by cases s with | nil => exact absurd rfl l.2.2.1 | cons y s => rfl)
      have := (ih1 fin (pos + s.length) (result + fin.toNat)).1 _ rfl
      rw [e1, find_append, find_sub, find_none _ _ no, res]
      rw [← e2] at this
      cases w : sub.findIdx? (· == x) <;> (rw [w] at this; exact this)
    · rw [find_append, skip _ _ _ p]
      dsimp only
      rcases t with ⟨t, hd⟩ | t
      · rw [find_none names' _ fun m => dis _ m hd.symm]; exact .stop t
      · rw [if_neg (by omega), spells_count B c] at t
        refine .again t ?_
        have := (ih2 fin pos (result + sub.length)).2 _ _ _ rfl hp
        cases w : names'.findIdx? (· == rest name namelen pos) with
        | none => rw [w] at this; exact this
        | some i =>
          rw [w] at this
          have k : result + sub.length + fin.toNat + i = result + fin.toNat + (i + (sub.map (s ++ ·)).length) := by rw [List.length_map]; omega
          simp only [At, Option.map_some] at this ⊢; rw [← k]; exact this
theorem turns_ends {σ ρ : Type} {step : σ → σ ⊕ ρ} {s : σ} {r : ρ} (h : Runs step s r) : Ends' (fun n => turns step n s) r := by
  have more : ∀ n s, turns step n s = some r → ∀ m, turns step (n + m) s = some r := by
    intro n
    induction n with
    | zero => intro s h; simp [turns] at h
    | succ n ih =>
      intro s h m
      rw [Nat.add_right_comm]; unfold turns at h ⊢
      cases e : step s with
      | inl t => rw [e] at h; exact ih _ h m
      | inr q => rw [e] at h; exact h
  obtain ⟨n, e⟩ := (turns_iff _ _ _).2 h
  exact ⟨n, more n s e⟩
theorem lookup_law {names : List (List Nat)} (h : Spells B (.node 0) names) : Ends' (fun n => lookupDawg B n name namelen) (match names.findIdx? (· == text name namelen) with | some p => (p : Int) | none => -1) := by
  have := ((look_law B name namelen h) false 0 0).1 _ rfl
  have r : rest name namelen 0 = text name namelen := by unfold rest; simp
  rw [r] at this
  have e : At 0 (names.findIdx? (· == text name namelen)) = (match names.findIdx? (· == text name namelen) with | some p => (p : Int) | none => -1) := by
    cases names.findIdx? (· == text name namelen) <;> simp [At]
  rw [e] at this; exact turns_ends this

/-! The name at a place -/
def Wrote (buflen : Nat) (w : List Nat) (s : Option (List Nat)) (r : Bool × List Nat) : Prop :=
  r.2.length ≤ buflen ∧ (match s with | some s => if w.length + s.length + 1 < buflen then r = (true, w ++ s ++ [0]) else r.1 = false | none => r.1 = false)
theorem inv_law (buflen : Nat) {m : Mode} {names : List (List Nat)} (h : Spells B m names) : ∀ (pos : Nat) (w : List Nat), w.length < buflen → ∃ r, Runs (invTurn B buflen) (m, pos, w) r ∧ Wrote buflen w names[pos]? r := by
  have edge {isFirst : Bool} {prev e num j lo : Nat} {s : List Nat} {sub : List (List Nat)} (a : Number B e num j) (z : ¬ (num = 0 ∧ isFirst = true)) (l : Label B num j s lo) (c : Spells B (.node (prev + num / 4)) sub) (pos : Nat) (w : List Nat) :
      invTurn B buflen (.edges isFirst prev e, pos, w) = (if pos < sub.length then (if w.length + s.length ≥ buflen then .inr (false, w) else .inl (.node (prev + num / 4), pos, w ++ s))
        else if num % 2 = 1 then .inr (false, w) else .inl (.edges false (prev + num / 4) (lo + s.length), pos - sub.length, w)) := by
    unfold invTurn; dsimp only; rw [edge_law B a z l]; dsimp only; rw [spells_count B c]
    have : ((List.range s.length).map fun i => byte B (lo + i)) = s := by
      apply List.ext_getElem (by simp)
      intro i h1 h2
      have := l.2.1 i h2
      simp only [List.getElem_map, List.getElem_range]; rw [this, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]; rfl
    rw [this]
    by_cases q : num % 2 = 1 <;> simp [q]
  have into {prev num : Nat} {s : List Nat} {sub : List (List Nat)} (ih : ∀ (pos : Nat) (w : List Nat), w.length < buflen → ∃ r, Runs (invTurn B buflen) (.node (prev + num / 4), pos, w) r ∧ Wrote buflen w sub[pos]? r)
      (pos : Nat) (w : List Nat) (hw : w.length < buflen) (hp : pos < sub.length) (isFirst : Bool) (e : Nat) (t : invTurn B buflen (.edges isFirst prev e, pos, w) = if w.length + s.length ≥ buflen then .inr (false, w) else .inl (.node (prev + num / 4), pos, w ++ s)) :
      ∃ r, Runs (invTurn B buflen) (.edges isFirst prev e, pos, w) r ∧ Wrote buflen w ((sub.map (s ++ ·))[pos]?) r := by
    rw [List.getElem?_map, List.getElem?_eq_getElem hp, Option.map_some]
    by_cases q : w.length + s.length ≥ buflen
    · rw [if_pos q] at t
      refine ⟨_, .stop t, by dsimp only; omega, ?_⟩
      dsimp only; rw [if_neg (by rw [List.length_append]; omega)]
    · rw [if_neg q] at t
      obtain ⟨r, a, b, c⟩ := ih pos (w ++ s) (by rw [List.length_append]; omega)
      refine ⟨r, .again t a, b, ?_⟩
      rw [List.getElem?_eq_getElem hp] at c
      dsimp only at c ⊢
      rw [List.length_append] at c
      rw [List.length_append, ← Nat.add_assoc]
      simpa only [List.append_assoc] using c
  induction h with
  | @node off num e names' a b c ih =>
    intro pos w hw
    have t : invTurn B buflen (.node off, pos, w) = if num % 2 = 1 then (if pos = 0 then (if w.length + 1 = buflen then .inr (false, w) else .inr (true, w ++ [0])) else .inl (.edges true e e, pos - 1, w)) else .inl (.edges true e e, pos, w) := by
      unfold invTurn; dsimp only; rw [node_law B a]; by_cases q : num % 2 = 1 <;> simp [q]
    by_cases q : num % 2 = 1
    · rw [if_pos q] at t ⊢
      cases pos with
      | zero =>
        rw [if_pos rfl] at t
        by_cases u : w.length + 1 = buflen
        · rw [if_pos u] at t; exact ⟨_, .stop t, by dsimp only; omega, by simp [u]⟩
        · rw [if_neg u] at t; exact ⟨_, .stop t, by simp; omega, by simp; omega⟩
      | succ pos =>
        rw [if_neg (by omega)] at t
        obtain ⟨r, x, y⟩ := ih pos w hw
        exact ⟨r, .again t x, by simpa using y⟩
    · rw [if_neg q] at t ⊢
      obtain ⟨r, x, y⟩ := ih pos w hw
      exact ⟨r, .again t x, by simpa using y⟩
  | none a =>
    intro pos w hw
    exact ⟨(false, w), .stop (by unfold invTurn; dsimp only; rw [no_edge B a]), by dsimp only; omega, by simp⟩
  | @last isFirst prev e num j lo s sub a q l c ih =>
    intro pos w hw
    have t := edge (isFirst := isFirst) a (by omega) l c pos w
    by_cases p : pos < sub.length
    · rw [if_pos p] at t; exact into ih pos w hw p _ _ t
    · rw [if_neg p, if_pos q] at t
      refine ⟨_, .stop t, by dsimp only; omega, ?_⟩
      rw [List.getElem?_eq_none (by simp; omega)]
  | @more isFirst prev e num j lo s sub names' a q z l c d dis ih1 ih2 =>
    intro pos w hw
    have t := edge a z l c pos w
    by_cases p : pos < sub.length
    · rw [if_pos p] at t
      rw [List.getElem?_append_left (by simpa using p)]; exact into ih1 pos w hw p _ _ t
    · rw [if_neg p, if_neg (by omega)] at t
      obtain ⟨r, x, y⟩ := ih2 (pos - sub.length) w hw
      refine ⟨r, .again t x, ?_⟩
      rw [List.getElem?_append_right (by simp; omega), List.length_map]; exact y
theorem inverse_law {names : List (List Nat)} (h : Spells B (.node 0) names) (buflen pos : Nat) (hb : 1 ≤ buflen) : ∃ r, Ends' (fun n => inverseDawg B n buflen pos) r ∧ r.2.length ≤ buflen ∧
    (match names[pos]? with | some s => if s.length + 1 < buflen then r = (true, s ++ [0]) else r.1 = false | none => r.1 = false) := by
  obtain ⟨r, a, b, c⟩ := inv_law B buflen h pos [] hb
  exact ⟨r, turns_ends a, b, by simpa using c⟩

/-- No name comes twice. -/
theorem names_nodup {m : Mode} {names : List (List Nat)} (h : Spells B m names) : names.Nodup := by
  have sub {s : List Nat} {l : List (List Nat)} (h : l.Nodup) : (l.map (s ++ ·)).Nodup := by
    rw [List.nodup_iff_pairwise_ne] at h ⊢
    exact List.pairwise_map.2 (h.imp fun n e => n (List.append_cancel_left e))
  induction h with
  | @node off num e rest a b c ih =>
    split
    · exact List.nodup_cons.2 ⟨edge_names B c _ _ _ rfl, ih⟩
    · exact ih
  | none => exact List.nodup_nil
  | last _ _ _ _ ih => exact sub ih
  | @more isFirst prev e num j lo s sb rest _ _ _ l _ _ dis ih1 ih2 =>
    refine List.nodup_append.2 ⟨sub ih1, ih2, fun x hx y hy e => ?_⟩
    subst e
    rw [List.mem_map] at hx; obtain ⟨n, _, rfl⟩ := hx
    exact dis _ hy (by cases s with | nil => exact absurd rfl l.2.2.1 | cons y s => rfl)

end PyLean.CoreLibs.Una
