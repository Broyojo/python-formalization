import PyLean.PyIO.NlDecSpec

namespace PyLean.PyIO.NlC

open PyLean

/-! ## The loops -/

theorem drop_at {s : List Nat} {i x : Nat} (h : s[i]? = some x) : s.drop i = x :: s.drop (i + 1) := by
  obtain ⟨hl, hx⟩ := List.getElem?_eq_some_iff.1 h
  rw [List.drop_eq_getElem_cons hl, hx]

theorem head_drop (s : List Nat) (i : Nat) : (s.drop i).head? = s[i]? := by simp [List.head?_drop]

/-- Characters above `\r` add no newline. -/
theorem kinds_skip (s : List Nat) (k : Nat) : ∀ (d i : Nat), k = i + d → (∀ j, i ≤ j → j < k → ∃ x, s[j]? = some x ∧ 13 < x) →
    nlKinds (s.drop i) = nlKinds (s.drop k)
  | 0, i, h, _ => by rw [h]; rfl
  | d + 1, i, h, hj => by
    obtain ⟨x, hx, hx'⟩ := hj i (Nat.le_refl _) (by omega)
    rw [drop_at hx, nl_other x _ (by omega) (by omega)]
    exact kinds_skip s k d (i + 1) (by omega) fun j a b => hj j (by omega) b

theorem kinds_end {s : List Nat} {i : Nat} (h : s.length ≤ i) : nlKinds (s.drop i) = sawNone := by
  rw [List.drop_eq_nil_of_le h]; rfl

theorem all_union (k : NlKinds) : sawAll.union k = sawAll := by cases k; rfl

theorem union_sawNone (k : NlKinds) : k.union sawNone = k := union_none k

theorem kinds_lf (r : List Nat) : nlKinds (10 :: r) = (nlKinds r).union sawLf := rfl
theorem kinds_crlf (r : List Nat) : nlKinds (13 :: 10 :: r) = (nlKinds r).union sawCrlf := rfl

theorem union_step (a b k : NlKinds) : (a.union b).union k = a.union (k.union b) := by
  cases a; cases b; cases k; simp [NlKinds.union, Bool.or_assoc, Bool.or_comm, Bool.or_left_comm]

/-- The character that decides between `\r` and `\r\n` can be read, and at the end it is no `\n`. -/
theorem peek {s : List Nat} {k : Nat} (h : k ≤ s.length) :
    ∃ y, rd s k = some y ∧ (y = 10 ↔ s[k]? = some 10) := by
  by_cases hl : k < s.length
  · obtain ⟨y, hy⟩ := get_some hl
    exact ⟨y, by rw [rd_lt hl, hy], by rw [hy]; simp⟩
  · have : k = s.length := by omega
    subst this
    exact ⟨0, rd_len s, by simp⟩

theorem lfLoop_spec (s : List Nat) (seen : NlKinds) : ∀ (n i : Nat), i ≤ s.length → s.length - i < n →
    lfLoop s seen n i = some (if 10 ∈ s.drop i then seen.union sawLf else seen)
  | 0, i, _, h => by omega
  | n + 1, i, hi, h => by
    obtain ⟨k, h1, h2, h3, h4, h5⟩ := skipGt_spec s 10 (s.length + 1) i hi (by omega)
    have move : ∀ d i, k = i + d → (∀ j, i ≤ j → j < k → ∃ x, s[j]? = some x ∧ 10 < x) → (10 ∈ s.drop i ↔ 10 ∈ s.drop k) := by
      intro d
      induction d with
      | zero => intro i h _; rw [h]; rfl
      | succ d ih =>
        intro i h hj
        obtain ⟨x, hx, hx'⟩ := hj i (Nat.le_refl _) (by omega)
        rw [drop_at hx, List.mem_cons, ih (i + 1) (by omega) fun j a b => hj j (by omega) b]
        exact ⟨fun h => h.resolve_left (by omega), .inr⟩
    have hm := move (k - i) i (by omega) h5
    simp only [hm]
    unfold lfLoop
    simp only [h1]
    by_cases hk : k = s.length
    · subst hk
      simp [rd_len]
    · have hl : k < s.length := by omega
      obtain ⟨x, hx⟩ := get_some hl
      simp only [rd_lt hl, hx]
      by_cases hc : x = 10
      · subst hc; simp [drop_at hx]
      · have e : 10 ∈ s.drop k ↔ 10 ∈ s.drop (k + 1) := by
          rw [drop_at hx, List.mem_cons]; exact ⟨fun h => h.resolve_left (Ne.symm hc), .inr⟩
        simp only [hc, ite_false, e]
        by_cases hge : k + 1 ≥ s.length
        · rw [ite_eq_left hge, List.drop_eq_nil_of_le hge]; simp
        · rw [ite_eq_right hge]; exact lfLoop_spec s seen n (k + 1) (by omega) (by omega)

theorem scanLoop_spec (s : List Nat) : ∀ (n i : Nat) (seen : NlKinds), i ≤ s.length → s.length - i < n →
    scanLoop s n i seen = some (seen.union (nlKinds (s.drop i)))
  | 0, i, _, _, h => by omega
  | n + 1, i, seen, hi, h => by
    obtain ⟨k, h1, h2, h3, h4, h5⟩ := skipGt_spec s 13 (s.length + 1) i hi (by omega)
    rw [kinds_skip s k (k - i) i (by omega) h5]
    -- the tests at the end of a round
    have tail : ∀ (m : Nat) (seen' : NlKinds), k < m → seen.union (nlKinds (s.drop k)) = seen'.union (nlKinds (s.drop m)) →
        (if m ≥ s.length then some seen' else if seen' = sawAll then some seen' else scanLoop s n m seen') =
          some (seen.union (nlKinds (s.drop k))) := by
      intro m seen' hm he
      rw [he]
      by_cases hge : m ≥ s.length
      · rw [ite_eq_left hge, kinds_end hge, union_sawNone]
      · rw [ite_eq_right hge]
        by_cases ha : seen' = sawAll
        · rw [ite_eq_left ha, ha, all_union]
        · rw [ite_eq_right ha]; exact scanLoop_spec s n m seen' (by omega) (by omega)
    unfold scanLoop
    simp only [h1]
    by_cases hk : k = s.length
    · subst hk
      simp only [rd_len]
      exact tail _ _ (by omega) (by rw [kinds_end (Nat.le_refl _), kinds_end (by omega)])
    · have hl : k < s.length := by omega
      obtain ⟨x, hx⟩ := get_some hl
      simp only [rd_lt hl, hx]
      by_cases h10 : x = 10
      · subst h10
        simp only [ite_true]
        exact tail _ _ (by omega) (by rw [drop_at hx, kinds_lf, union_step])
      by_cases h13 : x = 13
      · subst h13
        obtain ⟨y, hy, hyi⟩ := peek (show k + 1 ≤ s.length by omega)
        simp only [hy, show ¬ (13 = 10) by omega, ite_false, ite_true]
        by_cases hy10 : y = 10
        · simp only [hy10, ite_true]
          exact tail _ _ (by omega) (by rw [drop_at hx, drop_at (hyi.1 hy10), kinds_crlf, union_step])
        · simp only [hy10, ite_false]
          refine tail _ _ (by omega) ?_
          rw [drop_at hx, nl_cr _ (by rw [head_drop]; exact mt hyi.2 hy10), union_step]; rfl
      · simp only [h10, h13, ite_false]
        exact tail _ _ (by omega) (by rw [drop_at hx, nl_other x _ h13 h10])

theorem transLoop_spec (s : List Nat) : ∀ (n i : Nat) (out : List Nat) (seen : NlKinds), i ≤ s.length → out.length ≤ i →
    s.length - i + 1 < n →
    transLoop s n i out seen = some (out ++ translateNl (s.drop i), seen.union (nlKinds (s.drop i)))
  | 0, i, _, _, _, _, h => by omega
  | n + 1, i, out, seen, hi, ho, h => by
    unfold transLoop
    by_cases hk : i = s.length
    · subst hk
      simp [rd_len, translateNl, nlKinds, union_sawNone, show nlKinds [] = sawNone from rfl]
    · have hl : i < s.length := by omega
      obtain ⟨x, hx⟩ := get_some hl
      have hp : ∀ c, push s.length out c = some (out ++ [c]) := fun c => by simp [push, show out.length < s.length by omega]
      simp only [rd_lt hl, hx, hp]
      have next : ∀ (m c : Nat) (seen' : NlKinds), i < m → m ≤ s.length →
          transLoop s n m (out ++ [c]) seen' = some (out ++ (c :: translateNl (s.drop m)), seen'.union (nlKinds (s.drop m))) := by
        intro m c seen' hm hm'
        rw [transLoop_spec s n m (out ++ [c]) seen' hm' (by simp only [List.length_append, List.length_singleton]; omega) (by omega)]
        simp
      by_cases h10 : x = 10
      · subst h10
        simp only [show ¬ (10 > 13) by omega, ite_false, ite_true]
        rw [next _ _ _ (by omega) (by omega), drop_at hx, kinds_lf, union_step, tl_other 10 _ (by omega)]
      by_cases h13 : x = 13
      · subst h13
        obtain ⟨y, hy, hyi⟩ := peek (show i + 1 ≤ s.length by omega)
        simp only [hy, show ¬ (13 > 13) by omega, show ¬ (13 = 10) by omega, ite_false, ite_true]
        by_cases hy10 : y = 10
        · have hy' := hyi.1 hy10
          simp only [hy10, ite_true]
          rw [next _ _ _ (by omega) (by have := get_lt hy'; omega), drop_at hx, drop_at hy', kinds_crlf, union_step]
          rfl
        · have hh : (s.drop (i + 1)).head? ≠ some 10 := by rw [head_drop]; exact mt hyi.2 hy10
          simp only [hy10, ite_false]
          rw [next _ _ _ (by omega) (by omega), drop_at hx, nl_cr _ hh, tl_cr _ hh, union_step]
          rfl
      · have hle : ¬ (i + 1 > s.length) := by omega
        simp only [h10, h13, hle, ite_false, ite_self]
        rw [next _ _ _ (by omega) (by omega), drop_at hx, nl_other x _ h13 h10, tl_other x _ h13]

/-! ## The bytes -/

theorem memHas_of_mem {s : List Nat} {b : Nat} (hb : b < 256) (h : b ∈ s) : memHas s b = true := by
  unfold memHas
  rw [List.contains_iff_mem, List.mem_flatMap]
  refine ⟨b, h, ?_⟩
  unfold bytesOf
  split
  · simp [Nat.mod_eq_of_lt hb]
  · split <;> simp [Nat.mod_eq_of_lt hb]

theorem mem_of_memHas {s : List Nat} {b : Nat} (h1 : kindOf s = 1) (h : memHas s b = true) : b ∈ s := by
  unfold memHas at h
  rw [List.contains_iff_mem, List.mem_flatMap, h1] at h
  obtain ⟨c, hc, hb⟩ := h
  have hall : ∀ x ∈ s, x < 256 := by
    unfold kindOf at h1
    split at h1
    · rename_i h; simpa using h
    · split at h1 <;> omega
  have := hall c hc
  simp only [bytesOf, ite_true, List.mem_singleton, Nat.mod_eq_of_lt this] at hb
  exact hb ▸ hc

theorem kinds_noCr : ∀ (v : List Nat), 13 ∉ v → nlKinds v = if 10 ∈ v then sawLf else sawNone
  | [], _ => rfl
  | x :: r, h => by
    simp only [List.mem_cons, not_or] at h
    have ih := kinds_noCr r h.2
    by_cases hx : x = 10
    · subst hx
      rw [kinds_lf, ih]
      simp only [List.mem_cons, true_or, ite_true]
      split <;> rfl
    · rw [nl_other x r (Ne.symm h.1) hx, ih]
      simp [Ne.symm hx]

theorem trans_noCr : ∀ (v : List Nat), 13 ∉ v → translateNl v = v
  | [], _ => rfl
  | x :: r, h => by
    simp only [List.mem_cons, not_or] at h
    rw [tl_other x r (Ne.symm h.1), trans_noCr r h.2]

/-! ## The blocks -/

section
variable {σ : Type}

theorem union_self_l (a b : NlKinds) : a.union (a.union b) = a.union b := by
  cases a; cases b; simp [NlKinds.union]

theorem recordBlock_spec (W : NW σ) (o : Out) (v : List Nat) (s : NSt σ) :
    recordBlock W o v s = some (
      if s.translate ∧ looksCr s.seennl v ∧ (W.alloc .buffer s = false ∨ W.alloc .translated s = false) then (.error memoryError, s)
      else (.ok (if s.translate ∧ looksCr s.seennl v then .made (translateNl v) else o),
        { s with seennl := s.seennl.union (nlKinds v) })) := by
  unfold recordBlock
  by_cases hv : v = []
  · subst hv
    simp [looksCr, show nlKinds [] = sawNone from rfl, union_sawNone]
  have hlen : ¬ v.length = 0 := fun h => hv (List.length_eq_zero_iff.1 h)
  have hemp : v.isEmpty = false := by simpa using hv
  simp only [hlen, ite_false]
  -- `only_lf` is the opposite of `looksCr`
  have key : (if s.seennl = sawLf ∨ s.seennl = sawNone then !memHas v 13 else false) = !looksCr s.seennl v := by
    unfold looksCr
    rw [hemp]
    rcases s.seennl with ⟨a, b, c⟩
    cases a <;> cases b <;> cases c <;> simp [sawLf, sawNone]
  simp only [key]
  by_cases hc : looksCr s.seennl v = true
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ite_false, true_and, and_true]
    cases ht : s.translate
    · simp only [Bool.not_false, ite_true, Bool.false_eq_true, false_and, ite_false]
      by_cases ha : s.seennl = sawAll
      · rw [ite_eq_left ha, ha, all_union, all_union]
      · rw [ite_eq_right ha, scanLoop_spec v _ 0 s.seennl (Nat.zero_le _) (by omega)]
        simp only [List.drop_zero, union_self_l]
    · simp only [Bool.not_true, Bool.false_eq_true, ite_false, true_and, ite_true]
      cases hb : W.alloc .buffer s
      · simp
      · rw [transLoop_spec v _ 0 [] s.seennl (Nat.zero_le _) (Nat.le_refl _) (by omega)]
        cases hr : W.alloc .translated s
        · simp
        · simp only [List.drop_zero, union_self_l, List.nil_append]
          simp
  · have hc' : looksCr s.seennl v = false := by simpa using hc
    have hno : 13 ∉ v := fun h => by
      have := memHas_of_mem (by omega) h
      simp [looksCr, hemp, this] at hc'
    have hseen : s.seennl = sawLf ∨ s.seennl = sawNone := by
      rw [looksCr, hemp] at hc'
      revert hc'
      rcases s.seennl with ⟨a, b, c⟩
      cases a <;> cases b <;> cases c <;> simp [sawLf, sawNone]
    simp only [hc', Bool.not_false, ite_true, Bool.false_eq_true, and_false, false_and, ite_false, kinds_noCr v hno]
    by_cases hz : s.seennl = sawNone ∧ memHas v 10 = true
    · rw [ite_eq_left hz]
      by_cases h1 : kindOf v = 1
      · rw [ite_eq_left h1, ite_eq_left (mem_of_memHas h1 hz.2), union_self_l]
      · rw [ite_eq_right h1, lfLoop_spec v s.seennl _ 0 (Nat.zero_le _) (by omega)]
        simp only [List.drop_zero]
        split
        · rw [union_self_l]
        · rw [hz.1]
    · rw [ite_eq_right hz]
      by_cases hm : 10 ∈ v
      · have hs : s.seennl = sawLf := hseen.resolve_right fun h => hz ⟨h, memHas_of_mem (by omega) hm⟩
        rw [ite_eq_left hm, hs]
      · rw [ite_eq_right hm]
        rcases hseen with h | h <;> rw [h] <;> rfl

theorem holds_iff (final : Int) (u : List Nat) :
    holds (final != 0) u = true ↔ final = 0 ∧ u.length > 0 ∧ rd u (u.length - 1) = some 13 := by
  unfold holds
  rcases u.eq_nil_or_concat with rfl | ⟨l, x, rfl⟩
  · simp
  · have : rd (l.concat x) ((l.concat x).length - 1) = some x := by simp [rd]
    rw [this]
    simp

theorem holdBlock_spec (W : NW σ) (final : Int) (o : Out) (u : List Nat) (s : NSt σ) :
    holdBlock W final o u s =
      if holds (final != 0) u = true then
        if W.alloc .held s = false then some (.error memoryError, s)
        else recordBlock W (.made u.dropLast) u.dropLast { s with pendingcr := true }
      else recordBlock W o u s := by
  have h := holds_iff final u
  unfold holdBlock
  by_cases hh : holds (final != 0) u = true
  · obtain ⟨h1, h2, h3⟩ := h.1 hh
    rw [ite_eq_left h1, ite_eq_left ⟨h2, h3⟩, ite_eq_left hh, List.dropLast_eq_take]
    cases W.alloc .held s <;> rfl
  · rw [ite_eq_right hh]
    split
    · split
      · rename_i a b; exact absurd (h.2 ⟨a, b⟩) hh
      · rfl
    · rfl

theorem cons_ne (x : Nat) (t : List Nat) : x :: t ≠ t := fun h => by
  have := congrArg List.length h
  simp at this

/-- The text of the result, whether or not the translation ran. -/
theorem out_text (W : NW σ) (tr : Bool) (k : NlKinds) (v : List Nat) (oo : Out) (h : oo.text W = v) :
    (if tr = true ∧ looksCr k v = true then Out.made (translateNl v) else oo).text W = if tr = true then translateNl v else v := by
  by_cases hl : tr = true ∧ looksCr k v = true
  · rw [ite_eq_left hl, ite_eq_left hl.1]; rfl
  · rw [ite_eq_right hl, h]
    split
    · rename_i htr
      refine (trans_noCr _ fun hmem => hl ⟨htr, ?_⟩).symm
      have := memHas_of_mem (by omega) hmem
      have he : v.isEmpty = false := by
        cases v with
        | nil => simp at hmem
        | cons => rfl
      simp [looksCr, he, this]
    · rfl

theorem afterCall_given (W : NW σ) (final : Int) (o : Ref) (t : List Nat) (s : NSt σ) (ht : W.text o = some t) :
    ∃ r, afterCall W final o s = some r ∧ Given W (final != 0) o t s r := by
  unfold afterCall
  rw [ht]
  simp only
  have hcond : (s.pendingcr = true ∧ (final ≠ 0 ∨ t.length > 0)) ↔ (s.pendingcr && ((final != 0) || !t.isEmpty)) = true := by
    simp [List.length_pos_iff]
  -- the rest, once the first allocation went well
  have rest : ∀ (u : List Nat) (oo : Out) (s1 : NSt σ), oo.text W = u → (oo = if u = t then .same o else .made u) →
      u = joined s.pendingcr (final != 0) t → s1 = { s with pendingcr := s.pendingcr && !((final != 0) || !t.isEmpty) } →
      ¬ (u ≠ t ∧ W.alloc .prefixed s = false) →
      ∃ r, holdBlock W final oo u s1 = some r ∧ Given W (final != 0) o t s r := by
    intro u oo s1 h1 h2 h3 h4 h5
    rw [holdBlock_spec]
    unfold Given
    simp only [← h3, ← h4, ite_eq_right h5]
    by_cases hh : holds (final != 0) u = true
    · simp only [hh, ite_true, true_and, Bool.true_or]
      cases ha : W.alloc .held s1
      · exact ⟨_, rfl, rfl⟩
      · simp only [Bool.true_eq_false, ite_false]
        rw [recordBlock_spec, show ({ s1 with pendingcr := true } : NSt σ) = { s with pendingcr := true } by rw [h4]]
        refine ⟨_, rfl, ?_⟩
        simp only
        split
        · rfl
        · exact ⟨rfl, _, rfl, out_text W _ _ _ _ rfl, by simp⟩
    · have hh' : holds (final != 0) u = false := by simpa using hh
      simp only [hh', Bool.false_eq_true, ite_false, false_and, Bool.false_or]
      rw [recordBlock_spec, h4]
      refine ⟨_, rfl, ?_⟩
      simp only
      split
      · rfl
      · refine ⟨rfl, _, rfl, out_text W _ _ _ _ h1, ?_⟩
        simp only [and_true]
        rw [← h2]
  by_cases hp : s.pendingcr = true ∧ (final ≠ 0 ∨ t.length > 0)
  · rw [ite_eq_left hp]
    have hb := hcond.1 hp
    have hj : joined s.pendingcr (final != 0) t = 13 :: t := by unfold joined; rw [ite_eq_left hb]
    cases ha : W.alloc .prefixed s
    · refine ⟨_, rfl, ?_⟩
      unfold Given
      simp only [hj, ne_eq, cons_ne, not_false_eq_true, ha, and_self, ite_true]
    · refine rest (13 :: t) (.made (13 :: t)) _ rfl (by rw [ite_eq_right (cons_ne _ _)]) hj.symm ?_ (by simp [ha])
      have : (s.pendingcr && !((final != 0) || !t.isEmpty)) = false := by
        rw [Bool.and_eq_true] at hb; rw [hb.2]; simp
      rw [this]
  · rw [ite_eq_right hp]
    have hb : (s.pendingcr && ((final != 0) || !t.isEmpty)) = false := by simpa using mt hcond.2 hp
    refine rest t (.same o) s (by simp [Out.text, ht]) (by simp) (by unfold joined; rw [hb]; rfl) ?_ (by simp)
    have : (s.pendingcr && !((final != 0) || !t.isEmpty)) = s.pendingcr := by
      revert hb
      cases s.pendingcr <;> cases ((final != 0) || !t.isEmpty) <;> simp
    rw [this]

theorem nlDecode_is : DecodeIs nlDecode := by
  intro σ W input final s
  -- after the call
  have go : ∀ (o : Ref) (s : NSt σ), ∃ r, afterCall W final o s = some r ∧
      (match W.text o with
        | none => r = (.error (notStrErr (W.typeName o)), s)
        | some t => Given W (final != 0) o t s r) := by
    intro o s
    cases ht : W.text o with
    | none => exact ⟨_, by unfold afterCall; rw [ht], rfl⟩
    | some t => exact afterCall_given W final o t s ht
  have e : nlDecode W input final s = if s.inited = false then some (.error uninitErr, s) else
      match s.decoder with
      | none => afterCall W final input s
      | some d =>
        match W.decode d input (final != 0) s with
        | (.error e, s) => some (.error e, s)
        | (.ok o, s) => afterCall W final o s := by
    unfold nlDecode; cases s.inited <;> rfl
  show ∃ r, nlDecode W input final s = some r ∧ _
  rw [e]
  cases hi : s.inited
  · exact ⟨(.error uninitErr, s), rfl, rfl⟩
  simp only [Bool.true_eq_false, ite_false]
  cases hd : s.decoder with
  | none => exact go input s
  | some d =>
    simp only
    rcases W.decode d input (final != 0) s with ⟨e | o, s'⟩
    · exact ⟨_, rfl, rfl⟩
    · exact go o s'

theorem given_det {W : NW σ} {final : Bool} {o : Ref} {t : List Nat} {s : NSt σ} {r r' : Py Out × NSt σ}
    (h : Given W final o t s r) (h' : Given W final o t s r') : r = r' := by
  unfold Given at h h'
  simp only at h h'
  generalize (if holds final (joined s.pendingcr final t) = true then (joined s.pendingcr final t).dropLast
    else joined s.pendingcr final t) = v at h h'
  split at h
  · rw [ite_eq_left (by assumption)] at h'; rw [h, h']
  · rw [ite_eq_right (by assumption)] at h'
    split at h
    · rw [ite_eq_left (by assumption)] at h'; rw [h, h']
    · rw [ite_eq_right (by assumption)] at h'
      split at h
      · rw [ite_eq_left (by assumption)] at h'; rw [h, h']
      · rw [ite_eq_right (by assumption)] at h'
        obtain ⟨a, x, b, _, c⟩ := h
        obtain ⟨a', x', b', _, c'⟩ := h'
        exact Prod.ext (by rw [b, b', c, c']) (by rw [a, a'])

end

/-- `DecodeIs` leaves nothing open. -/
theorem nlDecode_unique {f : ∀ {σ : Type}, NW σ → Ref → Int → NSt σ → Res σ} (hf : DecodeIs f) {σ : Type} (W : NW σ)
    (input : Ref) (final : Int) (s : NSt σ) : f W input final s = nlDecode W input final s := by
  obtain ⟨r, h1, h2⟩ := hf σ W input final s
  obtain ⟨r', h1', h2'⟩ := nlDecode_is σ W input final s
  have h1 : f W input final s = some r := h1
  have h1' : nlDecode W input final s = some r' := h1'
  rw [h1, h1']
  refine congrArg some ?_
  split at h2
  · rw [ite_eq_left (by assumption)] at h2'; rw [h2, h2']
  · rw [ite_eq_right (by assumption)] at h2'
    have go : ∀ (c : Py Ref × NSt σ), ∀ {r r' : Py Out × NSt σ},
        (match c with
          | (.error e, s) => r = (.error e, s)
          | (.ok o, s) =>
            match W.text o with
            | none => r = (.error (notStrErr (W.typeName o)), s)
            | some t => Given W (final != 0) o t s r) →
        (match c with
          | (.error e, s) => r' = (.error e, s)
          | (.ok o, s) =>
            match W.text o with
            | none => r' = (.error (notStrErr (W.typeName o)), s)
            | some t => Given W (final != 0) o t s r') → r = r' := by
      rintro ⟨e | o, s⟩ r r' h h'
      · exact h.trans h'.symm
      · revert h h'
        simp only
        cases W.text o with
        | none => exact fun h h' => h.trans h'.symm
        | some t => exact given_det
    exact go _ h2 h2'

theorem decodeTwins_proven : DecodeTwins := by
  intro σ W input t final s hi hd ht ha
  obtain ⟨r, h1, h2⟩ := nlDecode_is σ W input final s
  simp only [hi, hd, ht, Bool.true_eq_false, ite_false] at h2
  unfold Given at h2
  simp only [ha, Bool.true_eq_false, and_false, or_false, ite_false] at h2
  obtain ⟨a, o, b, c, _⟩ := h2
  have h1 : nlDecode W input final s = some r := h1
  refine ⟨o, r.2, ⟨none, s.translate, r.2.pendingcr, r.2.seennl⟩, by rw [h1, ← b], ?_, ?_⟩
  · rw [c, a]
    unfold NP.decode NDec.inputStep NDec.pendStep joined holds
    simp only
    by_cases h : (s.pendingcr && ((final != 0) || !t.isEmpty)) = true
    · have h' : (s.pendingcr && !((final != 0) || !t.isEmpty)) = false := by
        rw [Bool.and_eq_true] at h; rw [h.2]; simp
      simp only [h, h', ite_true]
      split <;> simp_all
    · have h' : (s.pendingcr && !((final != 0) || !t.isEmpty)) = s.pendingcr := by
        revert h
        cases s.pendingcr <;> cases ((final != 0) || !t.isEmpty) <;> simp
      simp only [h, h', Bool.false_eq_true, ite_false]
      split <;> simp_all
  · rw [a]

def DecodeHolds : Prop := DecodeIs nlDecode
theorem decodeHolds_proven : DecodeHolds := nlDecode_is

end PyLean.PyIO.NlC
