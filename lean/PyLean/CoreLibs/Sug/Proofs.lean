import PyLean.CoreLibs.Sug.Laws

/-! The laws of Python/suggestions.c hold. The distance itself is that of Lib/traceback.py, whose proof is in lean/PyLean/TextLibs/Tb/Lev.lean. -/

namespace PyLean.CoreLibs.Sug
open PyLean.TextLibs
open PyLean.TextLibs.Tb (T Dist E trimPre trimPost)

theorem cost_eq (x y : Nat) : substitution_cost x y = Tb.subCost low x y := by
  unfold substitution_cost Tb.subCost low Tb.caseCost Tb.moveCost
  by_cases h : x = y
  · simp [h]
  · simp only [h, if_false, List.cons.injEq, and_true]
    by_cases h1 : x % 32 = y % 32
    · simp [h1]
    · have : ¬((if 65 ≤ x ∧ x ≤ 90 then x + 32 else x) = if 65 ≤ y ∧ y ≤ 90 then y + 32 else y) := by split <;> split <;> omega
      simp [h1, this]

theorem rowGo_eq (c : Nat) : ∀ (a row : T) (d r m : Nat), rowGo c a row d r m = Tb.rowGo low c a row d r m
  | [], _, _, _, _ => by unfold rowGo Tb.rowGo; rfl
  | _ :: _, [], _, _, _ => by unfold rowGo Tb.rowGo; rfl
  | x :: a, old :: row, d, r, m => by unfold rowGo Tb.rowGo; simp only [cost_eq, rowGo_eq c a row, Tb.moveCost]; rfl
/-- The number at which the least item begins does not count, when it is above the first item. -/
theorem rowGo_min (c x old : Nat) (a row : T) (d : Nat) (h : d + 2 < Tb.maxsize) : Tb.rowGo low c (x :: a) (old :: row) d d sizeMax = Tb.rowGo low c (x :: a) (old :: row) d d Tb.maxsize := by
  unfold Tb.rowGo
  have h1 := Tb.subCost_le low c x
  have h2 : min (min d old + Tb.moveCost) (d + Tb.subCost low c x) < Tb.maxsize := by unfold Tb.moveCost at *; omega
  have h3 : min (min d old + Tb.moveCost) (d + Tb.subCost low c x) < sizeMax := Nat.lt_trans h2 (by decide)
  simp only [h2, h3, if_true]
theorem rowGo_ne (c x old : Nat) (a row : T) (d r m : Nat) : (Tb.rowGo low c (x :: a) (old :: row) d r m).2.2 ≠ [] := by unfold Tb.rowGo; simp

theorem rows_eq (a : T) (ha : a ≠ []) (m : Nat) (hm : m < sizeMax) : ∀ (b : T) (i : Nat) (buf : List Nat) (res : Nat), buf ≠ [] → (i + b.length) * 2 + 2 < Tb.maxsize →
    ((rows a m b i buf res : Nat) : Int) = Tb.rows low a m b i buf res
  | [], _, _, _, _, _ => by unfold rows Tb.rows; rfl
  | c :: b, i, buf, res, hb, hi => by
    obtain ⟨x, a', rfl⟩ := List.exists_cons_of_ne_nil ha
    obtain ⟨old, row, rfl⟩ := List.exists_cons_of_ne_nil hb
    simp only [List.length_cons] at hi
    unfold rows Tb.rows
    have hw : wrap (m + 1) = m + 1 := Nat.mod_eq_of_lt (by unfold sizeMax at hm; omega)
    simp only [rowGo_eq, Tb.moveCost, hw]
    rw [rowGo_min c x old a' row (i * 2) (by omega)]
    have hn := rowGo_ne c x old a' row (i * 2) (i * 2) Tb.maxsize
    have key : ∀ r : Nat × Nat × List Nat, r.2.2 ≠ [] → ((if r.2.1 > m then m + 1 else rows (x :: a') m b (i + 1) r.2.2 r.1 : Nat) : Int) = if (r.2.1 : Int) > m then (m : Int) + 1 else Tb.rows low (x :: a') m b (i + 1) r.2.2 r.1 := by
      intro r hn
      by_cases h : r.2.1 > m
      · have h' : (r.2.1 : Int) > m := by omega
        rw [if_pos h, if_pos h']; omega
      · have h' : ¬(r.2.1 : Int) > m := by omega
        rw [if_neg h, if_neg h']
        exact rows_eq (x :: a') ha m hm b (i + 1) r.2.2 r.1 hn (by omega)
    exact key _ hn

theorem rows_or (a : T) (ha : a ≠ []) (m : Int) : ∀ (b pb : T) (res : Nat), Tb.moveCost * (pb.length + b.length) < Tb.maxsize → (b = [] → res = E low a.reverse pb) →
    let r := Tb.rows low a m b pb.length (Tb.prefs (fun p => E low p pb) [] a) res
    r = E low a.reverse (b.reverse ++ pb) ∨ r = m + 1
  | [], pb, res, _, h => by rw [h rfl]; exact .inl rfl
  | c :: b, pb, res, hl, _ => by
    simp only [List.length_cons] at hl
    have hd : pb.length * Tb.moveCost = E low [] pb := by rw [Tb.E_nil, Nat.mul_comm]
    have hs := Tb.rowGo_spec low c pb (by unfold Tb.moveCost at *; omega) a [] (pb.length * Tb.moveCost) Tb.maxsize (.inr ⟨rfl, hd⟩)
    dsimp only at hs ⊢
    rw [Tb.rows]
    rw [← hd] at hs
    generalize Tb.rowGo low c a (Tb.prefs (fun p => E low p pb) [] a) (pb.length * Tb.moveCost) (pb.length * Tb.moveCost) Tb.maxsize = r at hs
    obtain ⟨h1, h2, h3, h4, h5⟩ := hs
    have he : (c :: b).reverse ++ pb = b.reverse ++ (c :: pb) := by simp
    rw [he]
    split
    · exact .inr rfl
    · have := rows_or a ha m b (c :: pb) r.1 (by simp only [List.length_cons]; unfold Tb.moveCost at *; omega) fun hb => by rw [h1 ha, List.append_nil]
      rw [h2]; exact this

/-- The part after the two are put in order -/
theorem key (a b : T) (ha : a ≠ []) (hb : b ≠ []) (h1 : a.length ≤ 40) (h2 : b.length ≤ 40) (m : Nat) (hm : m < sizeMax) :
    let r := if (b.length - a.length) * 2 > m then wrap (m + 1) else rows a m b 0 ((List.range a.length).map fun i => 2 * (i + 1)) 0
    (E low a b ≤ m → r = E low a b) ∧ (m < E low a b → r = E low a b ∨ r = m + 1) := by
  have hw : wrap (m + 1) = m + 1 := Nat.mod_eq_of_lt (by unfold sizeMax at hm; omega)
  dsimp only
  split
  · rename_i h
    have := Tb.E_len low a b
    unfold Tb.moveCost at this
    rw [hw]
    exact ⟨fun h => by omega, fun _ => .inr rfl⟩
  · have e := rows_eq a ha m hm b 0 ((List.range a.length).map fun i => 2 * (i + 1)) 0 (by
      cases a with
      | nil => exact absurd rfl ha
      | cons x a => simp [List.range_succ_eq_map]) (by unfold Tb.maxsize; omega)
    have s1 := Tb.rows_spec low a ha m b [] 0 (by unfold Tb.moveCost Tb.maxsize; simp only [List.length_nil]; omega) fun h => absurd h hb
    have s2 := rows_or a ha m b [] 0 (by unfold Tb.moveCost Tb.maxsize; simp only [List.length_nil]; omega) fun h => absurd h hb
    rw [Tb.prefs_first] at s1 s2
    simp only [List.length_nil, Nat.zero_add, Tb.moveCost, List.append_nil, Tb.E_reverse] at s1 s2
    rw [← e] at s1 s2
    generalize rows a m b 0 _ 0 = r at *
    exact ⟨fun h => by have := s1.1 (by omega); omega, fun h => by rcases s2 with h | h <;> omega⟩

def mid (a b : T) : T × T := trimPost (trimPre a b).1 (trimPre a b).2
theorem trimPre_app : ∀ p x y : T, trimPre (p ++ x) (p ++ y) = trimPre x y
  | [], _, _ => rfl
  | c :: p, x, y => by rw [List.cons_append, List.cons_append, trimPre, if_pos rfl]; exact trimPre_app p x y
theorem trimPre_ne {x y : T} (h : x.head? ≠ y.head?) : trimPre x y = (x, y) := by
  cases x with
  | nil => rfl
  | cons c x => cases y with
    | nil => rfl
    | cons d y => rw [trimPre, if_neg (by simpa using h)]
theorem mid_of {p a b q : T} (ha : a ≠ []) (hb : b ≠ []) (h1 : a.head? ≠ b.head?) (h2 : a.getLast? ≠ b.getLast?) : mid (p ++ a ++ q) (p ++ b ++ q) = (a, b) := by
  unfold mid
  rw [List.append_assoc, List.append_assoc, trimPre_app, trimPre_ne (by rwa [Tb.head_append ha, Tb.head_append hb])]
  unfold trimPost; dsimp only
  rw [List.reverse_append, List.reverse_append, trimPre_app, trimPre_ne (by rwa [List.head?_reverse, List.head?_reverse])]
  simp
theorem far_iff (a b : T) : Far a b ↔ (mid a b).1 ≠ [] ∧ (mid a b).2 ≠ [] ∧ (40 < (mid a b).1.length ∨ 40 < (mid a b).2.length) := by
  constructor
  · rintro ⟨p, a', b', q, rfl, rfl, h1, h2, h3, h4, h5⟩; rw [mid_of h1 h2 h3 h4]; exact ⟨h1, h2, h5⟩
  · rintro ⟨ha, hb, hl⟩
    obtain ⟨p, h1, h2, h3⟩ := Tb.trimPre_split a b
    obtain ⟨q, h4, h5, h6⟩ := Tb.trimPost_split (trimPre a b).1 (trimPre a b).2
    refine ⟨p, (mid a b).1, (mid a b).2, q, ?_, ?_, ha, hb, ?_, ?_, hl⟩
    · rw [List.append_assoc]; unfold mid; rw [← h4]; exact h1
    · rw [List.append_assoc]; unfold mid; rw [← h5]; exact h2
    · unfold mid at *; generalize trimPost (trimPre a b).1 (trimPre a b).2 = r at *
      rcases h3 with h | h | h
      · rw [h] at h4; simp at h4; exact absurd h4.1 ha
      · rw [h] at h5; simp at h5; exact absurd h5.1 hb
      · rwa [h4, h5, Tb.head_append ha, Tb.head_append hb] at h
    · unfold mid at *; generalize trimPost (trimPre a b).1 (trimPre a b).2 = r at *
      rcases h6 with h | h | h
      · exact absurd h ha
      · exact absurd h hb
      · exact h
theorem mid_le (a b : T) : (mid a b).1.length ≤ a.length ∧ (mid a b).2.length ≤ b.length := by
  obtain ⟨p, h1, h2, _⟩ := Tb.trimPre_split a b
  obtain ⟨q, h4, h5, _⟩ := Tb.trimPost_split (trimPre a b).1 (trimPre a b).2
  have e1 := congrArg List.length h1; have e2 := congrArg List.length h2; have e3 := congrArg List.length h4; have e4 := congrArg List.length h5
  simp only [List.length_append] at *; unfold mid; omega
theorem far_self (a : T) : ¬Far a a := by
  rintro ⟨p, a', b', q, h1, h2, _, _, h3, _⟩
  have := h1.symm.trans h2
  rw [List.append_assoc, List.append_assoc] at this
  have := List.append_cancel_right (List.append_cancel_left this)
  exact h3 (by rw [this])
theorem E_self (a : T) : E low a a = 0 := by
  induction a with
  | nil => rw [Tb.E_nil]; rfl
  | cons x a ih => rw [Tb.E_same]; exact ih

/-- What follows the two loops that cut the ends off -/
def after (r : T × T) (m : Nat) : Int :=
  if r.1 = [] ∨ r.2 = [] then toS (wrap (wrap (r.1.length + r.2.length) * 2))
  else if r.1.length > 40 ∨ r.2.length > 40 then toS (wrap (m + 1))
  else
    let (a, b) := if r.2.length < r.1.length then (r.2, r.1) else (r.1, r.2)
    if (b.length - a.length) * 2 > m then toS (wrap (m + 1))
    else toS (rows a m b 0 ((List.range a.length).map fun i => 2 * (i + 1)) 0)
theorem after_eq (a b : T) (m : Nat) : levenshtein_distance false a b m = after (mid a b) m := rfl
theorem distance_law (same : Bool) (a b : T) (m : Nat) (hs : same = true → a = b) (ha : a.length < 1152921504606846976) (hb : b.length < 1152921504606846976) (hm : m < sizeMax) :
    DistSays a b m (levenshtein_distance same a b m) := by
  cases same with
  | true =>
    obtain rfl := hs rfl
    rw [show levenshtein_distance true a a m = toS 0 from rfl]
    refine ⟨0, 0, rfl, by have := Tb.E_dist low a a; rwa [E_self] at this, fun h => absurd h (far_self a), fun _ => ⟨fun _ => rfl, fun _ => .inl rfl⟩⟩
  | false =>
    have hw : wrap (m + 1) = m + 1 := Nat.mod_eq_of_lt (by unfold sizeMax at hm; omega)
    have hl := mid_le a b
    have he : E low (mid a b).1 (mid a b).2 = E low a b := by unfold mid; rw [Tb.trimPost_E, Tb.trimPre_E]
    have hf := far_iff a b
    rw [after_eq]
    generalize mid a b = r at *
    obtain ⟨a', b'⟩ := r
    unfold after
    dsimp only at *
    by_cases hn : a' = [] ∨ b' = []
    · have hx : E low a' b' = 2 * (a'.length + b'.length) := by
        rcases hn with rfl | rfl
        · rw [Tb.E_nil]; simp [Tb.moveCost]
        · rw [Tb.E_nil']; simp [Tb.moveCost]
      have hy : wrap (wrap (a'.length + b'.length) * 2) = E low a b := by rw [← he, hx]; unfold wrap; omega
      have nf : ¬Far a b := fun h => by have := hf.1 h; rcases hn with h | h; exact this.1 h; exact this.2.1 h
      rw [if_pos hn, hy]
      exact ⟨_, _, rfl, Tb.E_dist low a b, fun h => absurd h nf, fun _ => ⟨fun _ => rfl, fun _ => .inl rfl⟩⟩
    · rw [if_neg hn]
      rw [not_or] at hn
      by_cases h4 : a'.length > 40 ∨ b'.length > 40
      · rw [if_pos h4, hw]
        exact ⟨_, _, rfl, Tb.E_dist low a b, fun _ => rfl, fun h => absurd (hf.2 ⟨hn.1, hn.2, h4⟩) h⟩
      · rw [if_neg h4]
        rw [not_or] at h4
        have nf : ¬Far a b := fun h => by have := (hf.1 h).2.2; omega
        have hif : ∀ (c : Prop) [Decidable c] (x y : Nat), (if c then toS x else toS y) = toS (if c then x else y) := fun c _ x y => by split <;> rfl
        by_cases hlt : b'.length < a'.length
        · have := key b' a' hn.2 hn.1 (by omega) (by omega) m hm
          simp only [hlt, if_true, hif]
          rw [Tb.E_symm, he] at this
          exact ⟨_, _, rfl, Tb.E_dist low a b, fun h => absurd h nf, fun _ => this⟩
        · have := key a' b' hn.1 hn.2 (by omega) (by omega) m hm
          simp only [hlt, if_false, hif]
          rw [he] at this
          exact ⟨_, _, rfl, Tb.E_dist low a b, fun h => absurd h nf, fun _ => this⟩

variable {O S : Type} (W : World O S) (bytes : O → T)

/-- What the search knows of the names that it has seen -/
def Best (name : O) (pre : List O) : Option O → Int → Prop
  | none, sd => sd = 9223372036854775807 ∧ ∀ item ∈ pre, ∀ d, ¬Near bytes name item d
  | some o, sd => ∃ before after, ∃ d : Nat, sd = d ∧ d < 9223372036854775807 ∧ pre = before ++ o :: after ∧ Near bytes name o d ∧ (∀ item ∈ before, ∀ e, Near bytes name item e → d < e) ∧ (∀ item ∈ after, ∀ e, Near bytes name item e → d ≤ e)
theorem Best.closest {name : O} {pre : List O} {o : Option O} {sd : Int} (h : Best bytes name pre o sd) : Closest bytes name pre o := by
  cases o with
  | none => exact h.2
  | some o => obtain ⟨b, a, d, _, _, h1, h2, h3, h4⟩ := h; exact ⟨b, a, d, h1, h2, h3, h4⟩
/-- A name that is no better changes nothing. -/
theorem Best.skip {name item : O} {pre : List O} {o : Option O} {sd : Int} (h : Best bytes name pre o sd) (hi : ∀ e, Near bytes name item e → sd ≤ e ∧ sd ≠ 9223372036854775807) : Best bytes name (pre ++ [item]) o sd := by
  cases o with
  | none =>
    refine ⟨h.1, fun x hx d hd => ?_⟩
    rcases List.mem_append.1 hx with hx | hx
    · exact h.2 x hx d hd
    · rw [List.mem_singleton] at hx; subst hx; exact (hi d hd).2 h.1
  | some o =>
    obtain ⟨b, a, d, h0, h0', h1, h2, h3, h4⟩ := h
    refine ⟨b, a ++ [item], d, h0, h0', by rw [h1]; simp, h2, h3, fun x hx e he => ?_⟩
    rcases List.mem_append.1 hx with hx | hx
    · exact h4 x hx e he
    · rw [List.mem_singleton] at hx; subst hx; have := (hi e he).1; omega
theorem Best.take {name item : O} {pre : List O} {o : Option O} {sd : Int} {d : Nat} (h : Best bytes name pre o sd) (hn : Near bytes name item d) (hd : (d : Int) < sd) : Best bytes name (pre ++ [item]) (some item) d := by
  cases o with
  | none => exact ⟨pre, [], d, rfl, by have := h.1; omega, rfl, hn, fun x hx e he => absurd he (h.2 x hx e), fun x hx => by cases hx⟩
  | some o =>
    obtain ⟨b, a, d', h0, h0', h1, h2, h3, h4⟩ := h
    refine ⟨pre, [], d, rfl, by omega, rfl, hn, fun x hx e he => ?_, fun x hx => by cases hx⟩
    rw [h1] at hx
    rcases List.mem_append.1 hx with hx | hx
    · have := h3 x hx e he; omega
    · rcases List.mem_cons.1 hx with rfl | hx
      · have := h2.2.1.2.unique _ he.2.1.2; omega
      · have := h4 x hx e he; omega
theorem near_pos {name item : O} {d : Nat} (h : Near bytes name item d) : 0 < d := by
  rcases Nat.eq_zero_or_pos d with rfl | h'
  · exact absurd (by
      have := h.2.1.2.1
      generalize bytes name = a at this; generalize bytes item = b at this
      have z : ∀ {a b : T} {n : Nat}, Tb.Edit low a b n → n = 0 → a = b := by
        intro a b n e
        induction e with
        | nil => intro _; rfl
        | @sub x y a b n _ ih =>
          intro h0
          have : Tb.subCost low y x = 0 := by omega
          have hxy : y = x := by unfold Tb.subCost at this; split at this; · assumption
                                 split at this <;> simp [Tb.caseCost, Tb.moveCost] at this
          rw [hxy, ih (by omega)]
        | del x _ _ => intro h0; unfold Tb.moveCost at h0; omega
        | ins x _ _ => intro h0; unfold Tb.moveCost at h0; omega
      exact z this rfl) h.1
  · exact h'

theorem search_law (R : Real W bytes) (name : O) : ∀ (dir pre : List O) (o : Option O) (sd : Int) (s : S), Best bytes name pre o sd → 1 ≤ sd → sd ≤ 9223372036854775807 →
    (encode W name dir s).1 = (search W name (bytes name) dir o sd s).1.isSome ∧
    (if (encode W name dir s).1 then (search W name (bytes name) dir o sd s).2 = (encode W name dir s).2 else (search W name (bytes name) dir o sd s).2 = W.free (encode W name dir s).2) ∧
    ∀ r, (search W name (bytes name) dir o sd s).1 = some r → Closest bytes name (pre ++ dir) r
  | [], pre, o, sd, s, hb, _, _ => by
    unfold encode search
    refine ⟨rfl, rfl, fun r hr => ?_⟩
    rw [List.append_nil]; cases hr; exact hb.closest
  | item :: dir, pre, o, sd, s, hb, h1, h2 => by
    have happ : pre ++ item :: dir = (pre ++ [item]) ++ dir := by simp
    unfold encode search
    rw [happ]
    by_cases he : W.equal name item = true
    · simp only [he, if_true]
      exact search_law R name dir _ o sd s (hb.skip bytes fun e hn => absurd ((R.equal _ _).1 he) hn.1) h1 h2
    · simp only [he, Bool.false_eq_true, if_false]
      have hu := R.utf8 item s
      cases hx : W.utf8 item s with
      | mk x s' =>
        rw [hx] at hu
        cases x with
        | none => exact ⟨rfl, by simp, fun r hr => by cases hr⟩
        | some b =>
          obtain rfl := hu b rfl
          dsimp only
          have hne : bytes name ≠ bytes item := fun h => he ((R.equal _ _).2 h)
          have l1 := R.short name; have l2 := R.short item
          have h6 : ((bytes name).length + (bytes item).length + 3) * 2 / 6 = ((bytes name).length + (bytes item).length + 3) / 3 := by omega
          rw [h6]
          generalize hL : ((bytes name).length + (bytes item).length + 3) / 3 = L
          have hM : ∃ M : Nat, min (L : Int) (sd - 1) = M := ⟨(min (L : Int) (sd - 1)).toNat, by omega⟩
          obtain ⟨M, hM⟩ := hM
          have hU : toU (M : Int) = M := by unfold toU; omega
          rw [hM, hU]
          obtain ⟨v, d, hr, hd, hf, hnf⟩ := distance_law (W.samePtr name item) (bytes name) (bytes item) M (R.samePtr _ _) l1 l2 (by unfold sizeMax; omega)
          have hdl : d ≤ 2 * ((bytes name).length + (bytes item).length) := by
            have : Tb.Edit low (bytes name) (bytes item) (2 * ((bytes name).length + (bytes item).length)) := by
              generalize bytes name = a; generalize bytes item = b
              induction a with
              | nil => induction b with
                | nil => exact .nil
                | cons y b ih => exact .ins y ih
              | cons x a ih => have := Tb.Edit.del (lower := low) x ih; simp only [Tb.moveCost, List.length_cons] at *; rwa [show 2 * (a.length + 1 + b.length) = 2 * (a.length + b.length) + 2 by omega]
            exact hd.2 _ this
          rw [hr]
          have hskip : (Far (bytes name) (bytes item) ∨ M < d) → toS v > M ∧ ∀ e, Near bytes name item e → sd ≤ e ∧ sd ≠ 9223372036854775807 := by
            intro h
            constructor
            · by_cases f : Far (bytes name) (bytes item)
              · rw [hf f]; unfold toS; split <;> omega
              · have h := h.resolve_left f
                rcases (hnf f).2 h with h' | h' <;> · rw [h']; unfold toS; split <;> omega
            · intro e hn
              have h := h.resolve_left hn.2.1.1
              have := hn.2.1.2.unique _ hd
              have := hn.2.2
              omega
          by_cases h : Far (bytes name) (bytes item) ∨ M < d
          · obtain ⟨k1, k2⟩ := hskip h
            rw [if_pos k1]
            exact search_law R name dir _ o sd s' (hb.skip bytes k2) h1 h2
          · rw [not_or] at h
            have hv := (hnf h.1).1 (by omega)
            have hts : toS v = (d : Int) := by rw [hv]; unfold toS; split <;> omega
            rw [hts, if_neg (by omega), if_pos (by simp; right; omega)]
            have hn : Near bytes name item d := ⟨hne, ⟨h.1, hd⟩, by omega⟩
            exact search_law R name dir _ (some item) d s' (hb.take bytes hn (by omega)) (by have := near_pos bytes hn; omega) (by omega)

theorem calculate_law (R : Real W bytes) (dir : List O) (name : O) (s : S) : CalcSays W bytes dir name s (calculateSuggestions W dir name s) := by
  unfold CalcSays calculateSuggestions
  by_cases h : 750 ≤ dir.length
  · have h' : dir.length ≥ 750 := h
    simp only [h, if_true]
  · have h' : ¬dir.length ≥ 750 := h
    simp only [h, if_false]
    have hu := R.utf8 name s
    cases hx : W.utf8 name s with
    | mk x s1 =>
      rw [hx] at hu
      cases x with
      | none => rfl
      | some b =>
        obtain rfl := hu b rfl
        dsimp only
        cases hm : W.malloc 40 s1 with
        | mk ok s2 =>
          cases ok with
          | false => rfl
          | true =>
            dsimp only
            obtain ⟨k1, k2, k3⟩ := search_law W bytes R name dir [] none 9223372036854775807 s2 ⟨rfl, fun _ h => by cases h⟩ (by decide) (by decide)
            generalize search W name (bytes name) dir none 9223372036854775807 s2 = r at *
            generalize encode W name dir s2 = e at *
            obtain ⟨e1, e2⟩ := e; obtain ⟨r1, r2⟩ := r
            cases r1 with
            | none => dsimp only [Option.isSome] at k1; subst k1; simp at k2; subst k2; rfl
            | some r1 => dsimp only [Option.isSome] at k1; subst k1; simp at k2; subst k2; exact ⟨rfl, k3 r1 rfl⟩

theorem editCost_law (R : Real W bytes) (a b : O) (m : Int) (s : S) (h1 : -9223372036854775808 ≤ m) (h2 : m ≤ 9223372036854775807) : CostSays W bytes a b m s (editCost W a b m s) := by
  unfold CostSays editCost
  have hu := R.utf8 a s
  cases hx : W.utf8 a s with
  | mk x s1 =>
    rw [hx] at hu
    cases x with
    | none => rfl
    | some ba =>
      obtain rfl := hu ba rfl
      dsimp only
      have hu := R.utf8 b s1
      cases hx : W.utf8 b s1 with
      | mk x s2 =>
        rw [hx] at hu
        cases x with
        | none => rfl
        | some bb =>
          obtain rfl := hu bb rfl
          dsimp only
          cases hm : W.malloc 40 s2 with
          | mk ok s3 =>
            cases ok with
            | false => rfl
            | true =>
              have l1 := R.short a; have l2 := R.short b
              exact ⟨rfl, distance_law _ _ _ _ (R.samePtr a b) l1 l2 (by unfold toU sizeMax; split <;> omega)⟩

theorem law : Law (fns : Fns O S) where
  cost a b := by
    show (a = b → substitution_cost a b = 0) ∧ (a ≠ b → low a = low b → substitution_cost a b = 1) ∧ (low a ≠ low b → substitution_cost a b = 2)
    rw [cost_eq]; exact Tb.subSpec low a b
  distance := distance_law
  same _ _ _ := rfl
  calculate W bytes dir name s R := calculate_law W bytes R dir name s
  editCost W bytes a b m s R := editCost_law W bytes R a b m s

end PyLean.CoreLibs.Sug
