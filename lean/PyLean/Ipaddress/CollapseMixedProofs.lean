import PyLean.Ipaddress.CollapseMixed
import PyLean.Ipaddress.SortCross

/-! Proofs of the statements in `CollapseMixed`. -/

namespace PyLean.Ipaddress

open PyLean SubnetsAux

/-! ## `_collapse_addresses_internal` on two versions -/

theorem first_split {α : Type} (P : α → Prop) [DecidablePred P] :
    ∀ l : List α, (∃ z ∈ l, ¬ P z) → ∃ p x s, l = p ++ x :: s ∧ (∀ z ∈ p, P z) ∧ ¬ P x
  | [], h => by simp at h
  | y :: ys, h => by
    by_cases hy : P y
    · have h' : ∃ z ∈ ys, ¬ P z := by
        obtain ⟨z, hz, hnz⟩ := h
        rcases List.mem_cons.mp hz with rfl | hz
        · exact absurd hy hnz
        · exact ⟨z, hz, hnz⟩
      obtain ⟨p, x, s, e, hp, hx⟩ := first_split P ys h'
      refine ⟨y :: p, x, s, by rw [e]; rfl, ?_, hx⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hy
      · exact hp z hz
    · exact ⟨[], y, ys, rfl, by simp, hy⟩

theorem netLtPy_same {a b : Net} (h : versionOf a.bits = versionOf b.bits) :
    netLtPy a b = .ok (netLt a b) := by
  simp [netLtPy, h]

theorem netLtPy_cross {a b : Net} (ha : OpWf (.net a)) (hb : OpWf (.net b)) (h : a.bits ≠ b.bits) :
    netLtPy a b = .error (vmsg (.net a) (.net b)) := by
  have hv : versionOf a.bits ≠ versionOf b.bits := fun e => h (verInj ha.1 hb.1 e)
  rw [netLtPy, if_pos hv, versionMismatch_text _ _ ha hb]
  rfl

theorem collapseInternal_err {items : List Operand} {d : List (Net × Net)} {e : PyExc}
    (h1 : mergeLoop (2 * items.length + 1) items.reverse [] = .ok d)
    (h2 : (ListSort.listSortImplF netLtPy (d.map (·.2)) false).2 = some e) :
    collapseInternal (.iter items none) = ([], some e) := by
  simp only [collapseInternal, h1]
  rcases hr : ListSort.listSortImplF netLtPy (d.map (·.2)) false with ⟨vs, er⟩
  rw [hr] at h2
  simp only at h2
  subst h2
  rw [hr]

/-- The order key of a network with its version's offset: `o4` for IPv4, `o6` for IPv6. -/
def offKey (vals : List Net) (o4 o6 : Int) (x : {x // x ∈ vals}) : Int :=
  (if x.1.bits = 32 then o4 else o6) + netKey x.1

/-- The exception of `<` between two of `vals` of different versions. -/
def CrossErr (vals : List Net) (e : PyExc) : Prop :=
  ∃ a b, a ∈ vals ∧ b ∈ vals ∧ a.bits ≠ b.bits ∧ e = vmsg (.net a) (.net b)

theorem refines_off (vals : List Net) (hw : ∀ v ∈ vals, OpWf (.net v) ∧ v.scope = none) (o4 o6 : Int) :
    SortRefine.Refines netLtPy Subtype.val (ListSort.ltOf (offKey vals o4 o6)) (CrossErr vals) := by
  constructor
  · intro a b v h
    by_cases hab : a.1.bits = b.1.bits
    · rw [netLtPy_same (by rw [hab])] at h
      have hv := Except.ok.inj h
      have hbv : IsVersion a.1.bits := (hw _ a.2).1.1
      have ga : NGood a.1.bits a.1 := ⟨rfl, (hw _ a.2).1.2.1, (hw _ a.2).2⟩
      have gb : NGood a.1.bits b.1 := ⟨hab.symm, (hw _ b.2).1.2.1, (hw _ b.2).2⟩
      rw [← hv, netLt_key a.1.bits hbv a.1 b.1 ga gb]
      unfold ListSort.ltOf offKey
      rw [hab]
      apply decide_eq_decide.mpr
      omega
    · rw [netLtPy_cross (hw _ a.2).1 (hw _ b.2).1 hab] at h
      cases h
  · intro a b e h
    by_cases hab : a.1.bits = b.1.bits
    · rw [netLtPy_same (by rw [hab])] at h
      cases h
    · rw [netLtPy_cross (hw _ a.2).1 (hw _ b.2).1 hab] at h
      exact ⟨a.1, b.1, a.2, b.2, hab, (Except.error.inj h).symm⟩

theorem head_ver (vals : List Net) (hw : ∀ v ∈ vals, OpWf (.net v) ∧ v.scope = none) (o4 o6 : Int)
    (B : Nat) (hB : B = 32 → o4 = 0 ∧ o6 = keyBound) (hB' : B ≠ 32 → o4 = keyBound ∧ o6 = 0)
    (x : {x // x ∈ vals}) (hx : x.1.bits = B) :
    ∃ h t, ListSort.stableSort (offKey vals o4 o6) vals.attach = h :: t ∧ h.1.bits = B := by
  have hs := ListSort.stableSort_spec (offKey vals o4 o6) vals.attach
  have hmem : x ∈ ListSort.stableSort (offKey vals o4 o6) vals.attach :=
    hs.2.perm.mem_iff.mp (List.mem_attach _ x)
  obtain ⟨h, t, e, hle⟩ := head_min _ _ hs.1 x hmem
  refine ⟨h, t, e, ?_⟩
  have kx := netKey_lt x.1 (hw _ x.2).1.2.1 (by rcases (hw _ x.2).1.1 with e | e <;> omega)
  have kh := netKey_lt h.1 (hw _ h.2).1.2.1 (by rcases (hw _ h.2).1.1 with e | e <;> omega)
  have hvh : IsVersion h.1.bits := (hw _ h.2).1.1
  have hvx : IsVersion x.1.bits := (hw _ x.2).1.1
  unfold offKey at hle
  refine Classical.byContradiction (fun hne => ?_)
  by_cases h32 : B = 32
  · obtain ⟨r4, r6⟩ := hB h32
    have : h.1.bits ≠ 32 := by rw [← h32]; exact hne
    rw [if_neg this, if_pos (by rw [hx, h32]), r4, r6] at hle
    omega
  · obtain ⟨r4, r6⟩ := hB' h32
    have hx' : x.1.bits ≠ 32 := by rw [hx]; exact h32
    have hh : h.1.bits = 32 := by
      rcases hvh with e | e
      · exact e
      · rcases hvx with e' | e'
        · exact absurd e' hx'
        · exact absurd (by rw [e, ← e', hx]) hne
    rw [if_pos hh, if_neg hx', r4, r6] at hle
    omega

/-- `sorted()` of valid unscoped networks of two versions, through the model of `list.sort` at any
length: it raises, and its exception is the `TypeError` of `<` between two of them of different
versions. -/
theorem netSort_two (vals : List Net) (hw : ∀ v ∈ vals, OpWf (.net v) ∧ v.scope = none)
    (v4 v6 : Net) (h4 : v4 ∈ vals) (h6 : v6 ∈ vals) (hb4 : v4.bits = 32) (hb6 : v6.bits ≠ 32) :
    ∃ a b, a ∈ vals ∧ b ∈ vals ∧ a.bits ≠ b.bits ∧
      (ListSort.listSortImplF netLtPy vals false).2 = some (vmsg (.net a) (.net b)) := by
  have r1 := SortRefine.listSortImplF_ref (refines_off vals hw 0 keyBound) vals.attach
  rw [List.attach_map_subtype_val] at r1
  rcases r1 with ⟨n1, a1⟩ | ⟨e, he, a, b, ha, hb, hab, rfl⟩
  · exfalso
    have r2 := SortRefine.listSortImplF_ref (refines_off vals hw keyBound 0) vals.attach
    rw [List.attach_map_subtype_val] at r2
    rcases r2 with ⟨_, a2⟩ | ⟨e, he, _⟩
    · rw [a1, ListSort.sortCore_eq, ListSort.sortCore_eq] at a2
      obtain ⟨x, tx, ex, hx⟩ := head_ver vals hw 0 keyBound 32 (fun _ => ⟨rfl, rfl⟩)
        (fun h => absurd rfl h) ⟨v4, h4⟩ hb4
      obtain ⟨y, ty, ey, hy⟩ := head_ver vals hw keyBound 0 v6.bits (fun h => absurd h hb6)
        (fun _ => ⟨rfl, rfl⟩) ⟨v6, h6⟩ rfl
      rw [ex, ey] at a2
      simp only [List.map_cons, List.cons.injEq] at a2
      rw [← a2.1, hx] at hy
      exact hb6 hy.symm
    · rw [n1] at he; cases he
  · exact ⟨a, b, ha, hb, hab, he⟩

theorem stack_G (nets : List Net) (hw : ∀ n ∈ nets, OpWf (.net n) ∧ n.scope = none) :
    ∀ o ∈ (nets.map Operand.net).reverse, ∃ n, o = .net n ∧ (MG nets n ∧ n.scope = none) := by
  intro o ho
  rw [List.mem_reverse, List.mem_map] at ho
  obtain ⟨n, hn, rfl⟩ := ho
  exact ⟨n, rfl, ⟨(hw n hn).1, n, hn, rfl, fun _ h => h⟩, (hw n hn).2⟩

theorem mem_stack (nets : List Net) (n : Net) (hn : n ∈ nets) :
    Operand.net n ∈ (nets.map Operand.net).reverse := by
  rw [List.mem_reverse]; exact List.mem_map_of_mem hn

theorem clKey_scope (n : Net) (h : n.scope = none) : (clKey n).scope = none := by
  unfold clKey
  split
  · exact h
  · rfl

theorem collapseInternalExact_proven : CollapseInternalExact := by
  intro nets hw n1 hn1 n2 hn2 hne
  obtain ⟨d, hd, hinv, hpres⟩ := mergeLoop_any (fun n => MG nets n ∧ n.scope = none)
    (fun n h => h.1.1) (fun n h => ⟨MG_key nets n h.1, clKey_scope n h.2⟩)
    (2 * (nets.map Operand.net).length + 1) (nets.map Operand.net).reverse [] (stack_G nets hw)
    (by simp) (by simp)
  obtain ⟨e1, he1, hb1⟩ := hpres n1.bits (Or.inl ⟨n1, mem_stack nets n1 hn1, rfl⟩)
  obtain ⟨e2, he2, hb2⟩ := hpres n2.bits (Or.inl ⟨n2, mem_stack nets n2 hn2, rfl⟩)
  have hvG : ∀ v ∈ d.map (·.2), MG nets v ∧ v.scope = none := by
    intro v hv; obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv; exact (hinv e he).1
  have m1 : e1.2 ∈ d.map (·.2) := List.mem_map_of_mem he1
  have m2 : e2.2 ∈ d.map (·.2) := List.mem_map_of_mem he2
  have hw' : ∀ v ∈ d.map (·.2), OpWf (.net v) ∧ v.scope = none :=
    fun v hv => ⟨(hvG v hv).1.1, (hvG v hv).2⟩
  have hne' : e1.2.bits ≠ e2.2.bits := by rw [hb1, hb2]; exact hne
  have hsort : ∃ a b, a ∈ d.map (·.2) ∧ b ∈ d.map (·.2) ∧ a.bits ≠ b.bits ∧
      (ListSort.listSortImplF netLtPy (d.map (·.2)) false).2 = some (vmsg (.net a) (.net b)) := by
    by_cases h32 : e1.2.bits = 32
    · exact netSort_two _ hw' e1.2 e2.2 m1 m2 h32 (by rw [← h32]; exact hne'.symm)
    · have h2 : e2.2.bits = 32 := by
        rcases (hw' _ m2).1.1 with e | e
        · exact e
        · rcases (hw' _ m1).1.1 with e' | e'
          · exact absurd e' h32
          · exact absurd (by rw [e, e']) hne'
      exact netSort_two _ hw' e2.2 e1.2 m2 m1 h2 h32
  obtain ⟨a, b, ha, hb, hab, hs⟩ := hsort
  exact ⟨d, a, b, hd, hs, collapseInternal_err hd hs, ha, hb, hab, (hvG a ha).1.2, (hvG b hb).1.2⟩

theorem collapseInternalAllExact_proven : CollapseInternalAllExact :=
  ⟨fun _ _ => rfl, collapseInternalCover_proven, collapseInternalExact_proven⟩

/-! ## Two versions at every length, scope ids allowed (`SortCross`) -/

theorem netLtPy_cmp : SortCross.Cmp (fun n : Net => versionOf n.bits) netLtPy := by
  constructor
  · intro a b h
    exact ⟨_, netLtPy_same h⟩
  · intro a b h
    simp only [netLtPy, if_pos h]
    cases versionMismatch (.net a) (.net b) <;> exact ⟨_, rfl⟩

theorem stack_MG (nets : List Net) (hw : ∀ n ∈ nets, OpWf (.net n)) :
    ∀ o ∈ (nets.map Operand.net).reverse, ∃ n, o = .net n ∧ MG nets n := by
  intro o ho
  rw [List.mem_reverse, List.mem_map] at ho
  obtain ⟨n, hn, rfl⟩ := ho
  exact ⟨n, rfl, hw n hn, n, hn, rfl, fun _ h => h⟩

/-- `sorted()` of dict values that are valid networks raises the `TypeError` of a comparison of two
of them of different versions, whenever two differ in version. -/
theorem sort_vmsg (R : Nat → Nat → Prop) (vals : List Net) (hw : ∀ x ∈ vals, OpWf (.net x))
    (hX : SortCross.PW R (fun n : Net => versionOf n.bits) vals) (x y : Net) (hx : x ∈ vals) (hy : y ∈ vals)
    (hxy : x.bits ≠ y.bits) :
    ∃ a b, a ∈ vals ∧ b ∈ vals ∧ R (versionOf b.bits) (versionOf a.bits) ∧ a.bits ≠ b.bits ∧
      (ListSort.listSortImplF netLtPy vals false).2 = some (vmsg (.net a) (.net b)) := by
  obtain ⟨e, he, a, b, ha, hb, hr, hab⟩ := SortCross.sortF_cross R netLtPy_cmp vals hX x y hx hy
    (fun h => hxy (verInj (hw x hx).1 (hw y hy).1 h))
  have hv : versionOf a.bits ≠ versionOf b.bits := netLtPy_cmp.err_cross hab
  have hbits : a.bits ≠ b.bits := fun h => hv (by rw [h])
  rw [netLtPy_cross (hw a ha) (hw b hb) hbits] at hab
  cases hab
  exact ⟨a, b, ha, hb, hr, hbits, he⟩

theorem collapseInternalMixed_proven : CollapseInternalMixed := by
  intro nets hw n1 hn1 n2 hn2 hne
  obtain ⟨d, hd, hinv, hpres⟩ := mergeLoop_any (MG nets) (fun n h => h.1) (MG_key nets)
    (2 * (nets.map Operand.net).length + 1) (nets.map Operand.net).reverse [] (stack_MG nets hw)
    (by simp) (by simp)
  obtain ⟨e1, he1, hb1⟩ := hpres n1.bits (Or.inl ⟨n1, mem_stack nets n1 hn1, rfl⟩)
  obtain ⟨e2, he2, hb2⟩ := hpres n2.bits (Or.inl ⟨n2, mem_stack nets n2 hn2, rfl⟩)
  have hvM : ∀ v ∈ d.map (·.2), MG nets v := by
    intro v hv; obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv; exact (hinv e he).1
  obtain ⟨a, b, ha, hb, -, hab, hs⟩ := sort_vmsg (fun _ _ => True) (d.map (·.2)) (fun x hx => (hvM x hx).1)
    (List.Pairwise.imp (fun _ => trivial) (List.pairwise_of_forall (R := fun _ _ => True) (fun _ _ => trivial)))
    e1.2 e2.2 (List.mem_map_of_mem he1) (List.mem_map_of_mem he2) (by rw [hb1, hb2]; exact hne)
  exact ⟨a, b, collapseInternal_err hd hs, hab, (hvM a ha).2, (hvM b hb).2⟩

theorem collapseInternalBlocks_proven : CollapseInternalBlocks := by
  intro xs ys A B hw hxs hys hA hB hAB
  obtain ⟨x0, hx0⟩ := List.exists_mem_of_ne_nil xs hxs
  obtain ⟨y0, hy0⟩ := List.exists_mem_of_ne_nil ys hys
  have hAv : IsVersion A := by rw [← hA x0 hx0]; exact (hw x0 (List.mem_append_left _ hx0)).1
  have hBv : IsVersion B := by rw [← hB y0 hy0]; exact (hw y0 (List.mem_append_right _ hy0)).1
  obtain ⟨d, hd, hinv, hpres⟩ := mergeLoop_any (MG (xs ++ ys)) (fun n h => h.1) (MG_key (xs ++ ys))
    (2 * ((xs ++ ys).map Operand.net).length + 1)
    ((xs ++ ys).map Operand.net).reverse [] (stack_MG (xs ++ ys) hw) (by simp) (by simp; omega)
  have hstk : ((xs ++ ys).map Operand.net).reverse =
      (ys.map Operand.net).reverse ++ (xs.map Operand.net).reverse := by
    simp [List.map_append, List.reverse_append]
  obtain ⟨dB, dA, hdd, hdB, hdA⟩ := mergeLoop_blocks A B hAv hBv hAB _ (ys.map Operand.net).reverse
    (xs.map Operand.net).reverse [] [] d (by rw [← hstk]; exact hd)
    (by
      intro o ho
      rw [List.mem_reverse, List.mem_map] at ho
      obtain ⟨n, hn, rfl⟩ := ho
      exact ⟨n, rfl, (hw n (List.mem_append_right _ hn)).2.1, hB n hn⟩)
    (by
      intro o ho
      rw [List.mem_reverse, List.mem_map] at ho
      obtain ⟨n, hn, rfl⟩ := ho
      exact ⟨n, rfl, (hw n (List.mem_append_left _ hn)).2.1, hA n hn⟩)
    (by simp) (by simp) (fun _ => rfl)
  obtain ⟨eB, heB, hbB⟩ := hpres B (Or.inl ⟨y0, mem_stack _ y0 (List.mem_append_right _ hy0), hB y0 hy0⟩)
  obtain ⟨eA, heA, hbA⟩ := hpres A (Or.inl ⟨x0, mem_stack _ x0 (List.mem_append_left _ hx0), hA x0 hx0⟩)
  have hvM : ∀ v ∈ d.map (·.2), MG (xs ++ ys) v := by
    intro v hv; obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv; exact (hinv e he).1
  have hbits : ∀ v ∈ d.map (·.2), v.bits = A ∨ v.bits = B := by
    intro v hv
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv
    rw [hdd] at he
    rcases List.mem_append.mp he with h | h
    · exact Or.inr (hdB e h)
    · exact Or.inl (hdA e h)
  -- the values: those of `ys`'s version, then those of `xs`'s
  let R : Nat → Nat → Prop := fun p q => p = versionOf A → q = versionOf A
  have hX : SortCross.PW R (fun n : Net => versionOf n.bits) (d.map (·.2)) := by
    rw [hdd, List.map_append]
    refine List.pairwise_append.mpr ⟨?_, ?_, ?_⟩
    · refine List.pairwise_of_forall_mem_list (fun a ha b _ h => ?_)
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
      exact absurd (verInj (by rw [hdB e he]; exact hBv) hAv h) (by rw [hdB e he]; exact Ne.symm hAB)
    · refine List.pairwise_of_forall_mem_list (fun a _ b hb _ => ?_)
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hb
      show versionOf e.2.bits = versionOf A
      rw [hdA e he]
    · intro a ha b hb h
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
      exact absurd (verInj (by rw [hdB e he]; exact hBv) hAv h) (by rw [hdB e he]; exact Ne.symm hAB)
  have mA : eA.2 ∈ d.map (·.2) := List.mem_map_of_mem heA
  have mB : eB.2 ∈ d.map (·.2) := List.mem_map_of_mem heB
  obtain ⟨a, b, ha, hb, hr, hab, hs⟩ := sort_vmsg R (d.map (·.2)) (fun x hx => (hvM x hx).1) hX
    eA.2 eB.2 mA mB (by rw [hbA, hbB]; exact hAB)
  have hbB' : b.bits = B := by
    rcases hbits b hb with h | h
    · exfalso
      exact hab (by rw [h]; exact verInj (hvM a ha).1.1 hAv (hr (by show versionOf b.bits = versionOf A; rw [h])))
    · exact h
  have haA : a.bits = A := by
    rcases hbits a ha with h | h
    · exact h
    · exact absurd (by rw [h, hbB']) hab
  have pick : ∀ v : Net, MG (xs ++ ys) v → v.bits = A → ∃ m ∈ xs, NetSub v m := by
    intro v hv hvX
    obtain ⟨m, hm, hs⟩ := hv.2
    rcases List.mem_append.mp hm with hm | hm
    · exact ⟨m, hm, hs⟩
    · exact absurd (by rw [← hvX, hs.1, hB m hm]) hAB
  have pick' : ∀ v : Net, MG (xs ++ ys) v → v.bits = B → ∃ m ∈ ys, NetSub v m := by
    intro v hv hvY
    obtain ⟨m, hm, hs⟩ := hv.2
    rcases List.mem_append.mp hm with hm | hm
    · exact absurd (by rw [← hvY, hs.1, hA m hm]) (Ne.symm hAB)
    · exact ⟨m, hm, hs⟩
  exact ⟨a, b, collapseInternal_err hd hs, haA, hbB', pick a (hvM a ha) haA, pick' b (hvM b hb) hbB'⟩

theorem collapseInternalAll_proven : CollapseInternalAll :=
  ⟨fun _ _ => rfl, collapseInternalCover_proven, collapseInternalMixed_proven,
    collapseInternalBlocks_proven⟩

/-! ## The split loop of `collapse_addresses` -/

theorem filterMap_cons' {α β : Type} (f : α → Option β) (x : α) (xs : List α) :
    (x :: xs).filterMap f = (f x).toList ++ xs.filterMap f := by
  cases h : f x <;> simp [List.filterMap_cons, h]

theorem ipView_bits {o u : Operand} (h : ipView o = some u) : u.bits = o.bits := by
  cases o with
  | addr b ip sc => simp only [ipView, Option.some.injEq] at h; rw [← h]
  | iface b ip sc p => simp only [ipView, Option.some.injEq] at h; rw [← h]
  | net n =>
    simp only [ipView] at h
    split at h
    · simp only [Option.some.injEq] at h; rw [← h]; rfl
    · cases h
  | other ty => cases h

theorem ipView_ver {o u : Operand} (h : ipView o = some u) (hw : OpWf o) : IsVersion u.bits := by
  rw [ipView_bits h]
  cases o with
  | addr b ip sc => exact hw.1
  | iface b ip sc p => exact hw.1
  | net n => exact hw.1
  | other ty => cases h

theorem ipView_wf {o u : Operand} (h : ipView o = some u) (hw : OpWf o) : OpWf u := by
  cases o with
  | addr b ip sc => simp only [ipView, Option.some.injEq] at h; rw [← h]; exact hw
  | iface b ip sc p => simp only [ipView, Option.some.injEq] at h; rw [← h]; exact hw
  | net n =>
    simp only [ipView] at h
    split at h
    · simp only [Option.some.injEq] at h; rw [← h]; exact ⟨hw.1, hw.2.1.2.1, hw.2.2⟩
    · cases h
  | other ty => cases h

theorem ipView_AL {o u : Operand} (h : ipView o = some u) : isAL u = true := by
  cases o with
  | addr b ip sc => simp only [ipView, Option.some.injEq] at h; rw [← h]; rfl
  | iface b ip sc p => simp only [ipView, Option.some.injEq] at h; rw [← h]; rfl
  | net n =>
    simp only [ipView] at h
    split at h
    · simp only [Option.some.injEq] at h; rw [← h]; rfl
    · cases h
  | other ty => cases h

theorem ipView_scope {o u : Operand} (h : ipView o = some u) : opScope u = opScope o := by
  cases o with
  | addr b ip sc => simp only [ipView, Option.some.injEq] at h; rw [← h]
  | iface b ip sc p => simp only [ipView, Option.some.injEq] at h; rw [← h]
  | net n =>
    simp only [ipView] at h
    split at h
    · simp only [Option.some.injEq] at h; rw [← h]; rfl
    · cases h
  | other ty => cases h

theorem ipView_cov {o u : Operand} (h : ipView o = some u) : covOp o u.ip := by
  cases o with
  | addr b ip sc => simp only [ipView, Option.some.injEq] at h; rw [← h]; rfl
  | iface b ip sc p => simp only [ipView, Option.some.injEq] at h; rw [← h]; rfl
  | net n =>
    simp only [ipView] at h
    split at h
    · rename_i hf
      simp only [Option.some.injEq] at h; rw [← h]
      show n.addr ≤ n.addr ∧ n.addr < n.addr + 2 ^ (n.bits - n.prefixlen)
      rw [hf, Nat.sub_self]; omega
    · cases h
  | other ty => cases h

theorem netView_some {o : Operand} {n : Net} (h : netView o = some n) :
    o = .net n ∧ n.prefixlen ≠ n.bits := by
  cases o with
  | net m =>
    simp only [netView] at h
    split at h
    · cases h
    · rename_i hf; simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, hf⟩
  | _ => cases h

theorem splitStep_pass (ips : List Operand) (nets : List Net) (x : Operand) (hx : x.isOther = false)
    (hi : ∀ u, ipView x = some u → ∀ l, ips.getLast? = some l → versionOf l.bits = versionOf u.bits)
    (hn : ∀ n, netView x = some n → ∀ l, nets.getLast? = some l → versionOf l.bits = versionOf n.bits) :
    splitStep (ips, nets) x = .ok (ips ++ (ipView x).toList, nets ++ (netView x).toList) := by
  cases x with
  | other ty => simp at hx
  | addr b ip sc =>
    simp only [splitStep]
    cases h : ips.getLast? with
    | none => simp [ipView, netView, bind, Except.bind, pure, Except.pure]
    | some l =>
      have hv := hi _ rfl l h
      simp only [Operand.bits] at hv
      simp [hv, ipView, netView, bind, Except.bind, pure, Except.pure]
  | iface b ip sc p =>
    simp only [splitStep]
    cases h : ips.getLast? with
    | none => simp [ipView, netView, bind, Except.bind, pure, Except.pure]
    | some l =>
      have hv := hi _ rfl l h
      simp only [Operand.bits] at hv
      simp [hv, ipView, netView, bind, Except.bind, pure, Except.pure]
  | net n =>
    by_cases hfull : n.prefixlen = n.bits
    · have hiv : ipView (.net n) = some (.addr n.bits n.addr n.scope) := by simp [ipView, hfull]
      have hnv : netView (.net n) = none := by simp [netView, hfull]
      rw [hiv, hnv]
      simp only [splitStep, hfull, ↓reduceIte]
      cases h : ips.getLast? with
      | none => simp [bind, Except.bind, pure, Except.pure]
      | some l =>
        have hv := hi _ hiv l h
        simp only [Operand.bits] at hv
        simp [hv, bind, Except.bind, pure, Except.pure]
    · have hiv : ipView (.net n) = none := by simp [ipView, hfull]
      have hnv : netView (.net n) = some n := by simp [netView, hfull]
      rw [hiv, hnv]
      simp only [splitStep, hfull, ↓reduceIte]
      cases h : nets.getLast? with
      | none => simp
      | some l =>
        have hv := hn _ hnv l h
        simp [hv]

theorem splitStep_ipErr (ips : List Operand) (nets : List Net) (x u l : Operand)
    (hu : ipView x = some u) (hl : ips.getLast? = some l) (hv : versionOf l.bits ≠ versionOf u.bits)
    (hwx : OpWf x) (hwl : OpWf l) : splitStep (ips, nets) x = .error (vmsg x l) := by
  have hm := versionMismatch_text x l hwx hwl
  rw [ipView_bits hu] at hv
  cases x with
  | addr b ip sc =>
    simp only [Operand.bits] at hv
    simp only [splitStep, hl, Operand.bits, hv, ne_eq, not_false_eq_true, ↓reduceIte, hm, vmsg]
    rfl
  | iface b ip sc p =>
    simp only [Operand.bits] at hv
    simp only [splitStep, hl, Operand.bits, hv, ne_eq, not_false_eq_true, ↓reduceIte, hm, vmsg]
    rfl
  | net n =>
    simp only [Operand.bits] at hv
    by_cases hfull : n.prefixlen = n.bits
    · simp only [splitStep, hfull, ↓reduceIte, hl, Operand.bits, hv, ne_eq, not_false_eq_true, hm,
        vmsg]
      rfl
    · simp [ipView, hfull] at hu
  | other ty => cases hu

theorem splitStep_netErr (ips : List Operand) (nets : List Net) (x : Operand) (n l : Net)
    (hn : netView x = some n) (hl : nets.getLast? = some l) (hv : versionOf l.bits ≠ versionOf n.bits)
    (hwx : OpWf x) (hwl : OpWf (.net l)) : splitStep (ips, nets) x = .error (vmsg x (.net l)) := by
  obtain ⟨rfl, hpf⟩ := netView_some hn
  have hm := versionMismatch_text (.net n) (.net l) hwx hwl
  simp only [splitStep, hpf, ↓reduceIte, hl, hv, ne_eq, not_false_eq_true, hm, vmsg]

theorem fold_pass : ∀ (items ips : List Operand) (nets : List Net), (∀ o ∈ items, o.isOther = false) →
    (∀ u ∈ ips ++ items.filterMap ipView, ∀ v ∈ ips ++ items.filterMap ipView,
      versionOf u.bits = versionOf v.bits) →
    (∀ m ∈ nets ++ items.filterMap netView, ∀ n ∈ nets ++ items.filterMap netView,
      versionOf m.bits = versionOf n.bits) →
    items.foldlM splitStep (ips, nets) =
      .ok (ips ++ items.filterMap ipView, nets ++ items.filterMap netView)
  | [], ips, nets, _, _, _ => by simp [pure, Except.pure]
  | x :: xs, ips, nets, ho, hi, hn => by
    rw [filterMap_cons'] at hi hn
    have hstep := splitStep_pass ips nets x (ho x List.mem_cons_self)
      (fun u hu l hl => hi l (List.mem_append_left _ (List.mem_of_getLast? hl)) u
        (List.mem_append_right _ (List.mem_append_left _ (by rw [hu]; simp))))
      (fun n hn' l hl => hn l (List.mem_append_left _ (List.mem_of_getLast? hl)) n
        (List.mem_append_right _ (List.mem_append_left _ (by rw [hn']; simp))))
    rw [List.foldlM_cons, hstep]
    simp only [bind, Except.bind]
    rw [fold_pass xs _ _ (fun o h => ho o (List.mem_cons_of_mem _ h))
      (by simpa only [List.append_assoc] using hi) (by simpa only [List.append_assoc] using hn)]
    rw [filterMap_cons', filterMap_cons', List.append_assoc, List.append_assoc]

theorem fold_ok_items (items : List Operand) (h : SplitOk items) :
    items.foldlM splitStep ([], []) = .ok (items.filterMap ipView, items.filterMap netView) := by
  have := fold_pass items [] [] h.1 (by simpa using h.2.1) (by simpa using h.2.2)
  simpa using this

theorem fold_at (pre post : List Operand) (x : Operand) (e : PyExc) (hpre : SplitOk pre)
    (hx : splitStep (pre.filterMap ipView, pre.filterMap netView) x = .error e) :
    (pre ++ x :: post).foldlM splitStep ([], []) = .error e := by
  rw [List.foldlM_append, fold_ok_items pre hpre]
  simp only [bind, Except.bind, List.foldlM_cons, hx]

theorem collapse_fold_err {items : List Operand} {err : Option PyExc} {e : PyExc}
    (h : items.foldlM splitStep ([], []) = .error e) : collapseAddresses (.iter items err) = .error e := by
  simp only [collapseAddresses, h, bind, Except.bind]

theorem getLast?_of_ne {α : Type} (l : List α) (d : α) (h : l ≠ []) :
    l.getLast? = some (l.getLastD d) := by
  rw [List.getLastD_eq_getLast?]
  cases hl : l.getLast? with
  | none => simp at hl; exact absurd hl h
  | some v => rfl

theorem collapseSplitErrors_proven : CollapseSplitErrors := by
  intro pre post x err hwpre hwx hpre
  refine ⟨?_, ?_, ?_⟩
  · intro ho
    cases x with
    | other ty => exact collapse_fold_err (fold_at pre post _ _ hpre rfl)
    | addr _ _ _ => simp at ho
    | iface _ _ _ _ => simp at ho
    | net _ => simp at ho
  · intro u hu ⟨v, hv, hvu⟩
    have hne : pre.filterMap ipView ≠ [] := List.ne_nil_of_mem hv
    have hlm := getLastD_mem_of_ne (pre.filterMap ipView) x hne
    have hlv : versionOf ((pre.filterMap ipView).getLastD x).bits ≠ versionOf u.bits := by
      rw [hpre.2.1 _ hlm v hv]; exact hvu
    have hwl : OpWf ((pre.filterMap ipView).getLastD x) := by
      obtain ⟨o, ho, hov⟩ := List.mem_filterMap.mp hlm
      exact ipView_wf hov (hwpre o ho)
    exact collapse_fold_err (fold_at pre post x _ hpre
      (splitStep_ipErr _ _ x u _ hu (getLast?_of_ne _ x hne) hlv hwx hwl))
  · intro n hn ⟨m, hm, hmn⟩
    have hne : pre.filterMap netView ≠ [] := List.ne_nil_of_mem hm
    have hlm := getLastD_mem_of_ne (pre.filterMap netView) n hne
    have hlv : versionOf ((pre.filterMap netView).getLastD n).bits ≠ versionOf n.bits := by
      rw [hpre.2.2 _ hlm m hm]; exact hmn
    have hwl : OpWf (.net ((pre.filterMap netView).getLastD n)) := by
      obtain ⟨o, ho, hov⟩ := List.mem_filterMap.mp hlm
      have := (netView_some hov).1
      rw [this] at ho
      exact hwpre _ ho
    exact collapse_fold_err (fold_at pre post x _ hpre
      (splitStep_netErr _ _ x n _ hn (getLast?_of_ne _ n hne) hlv hwx hwl))

theorem collapseIterErrors_proven : CollapseIterErrors := by
  refine ⟨fun _ => rfl, ?_⟩
  intro items e _ h
  simp only [collapseAddresses, fold_ok_items items h, bind, Except.bind]
  rfl

/-! ## Addresses and networks of two versions -/

theorem collapseMixedExact_proven : CollapseMixedExact := by
  intro items hw hsplit hsc u hu m hm huv
  have hfold := fold_ok_items items hsplit
  obtain ⟨iu, hiu, hiuv⟩ := List.mem_filterMap.mp hu
  have hbv : IsVersion u.bits := ipView_ver hiuv (hw iu hiu)
  have hIP : ∀ o ∈ items.filterMap ipView, AGood u.bits o := by
    intro o ho
    obtain ⟨i, hi, hio⟩ := List.mem_filterMap.mp ho
    have how := ipView_wf hio (hw i hi)
    have hov : IsVersion o.bits := ipView_ver hio (hw i hi)
    refine ⟨how, ipView_AL hio, verInj hov hbv (hsplit.2.1 o ho u hu), ?_⟩
    rw [ipView_scope hio]; exact hsc i hi
  obtain ⟨s, hs, hsn, hsm⟩ := dedupPy_eq (AGood u.bits) (fun a b ha hb => pyEq_good u.bits hbv a b ha hb)
    (items.filterMap ipView) [] hIP (by simp) List.nodup_nil
  have hsg : ∀ o ∈ s, AGood u.bits o := fun o ho => by
    have := (hsm o).mp ho; simp at this; exact hIP o (List.mem_filterMap.mpr this)
  have hsort := sortPy_eq pyLt opLt (AGood u.bits) (fun a b ha hb => pyLt_good u.bits hbv a b ha hb) s hsg
  have hLg : ∀ o ∈ isortB opLt s, AGood u.bits o := fun o ho => hsg o ((mem_isortB _ _ _).mp ho)
  have hLp := isortB_pairwise opLt (AGood u.bits) (opLt_strict u.bits) s hsg hsn
  obtain ⟨addrs, haddrs, hag, hac⟩ := addrs_ok u.bits hbv _ hLg hLp
  have huL : u ∈ isortB opLt s := (mem_isortB _ _ _).mpr ((hsm u).mpr (Or.inr hu))
  have hLne : (isortB opLt s).isEmpty = false := by
    cases h : isortB opLt s with
    | nil => rw [h] at huL; exact absurd huL List.not_mem_nil
    | cons _ _ => rfl
  obtain ⟨n0, hn0, -⟩ := (hac u.ip).mpr ⟨u, huL, rfl⟩
  obtain ⟨im, him, himv⟩ := List.mem_filterMap.mp hm
  have hNw : ∀ n ∈ items.filterMap netView, OpWf (.net n) ∧ n.scope = none := by
    intro n hn
    obtain ⟨i, hi, hin⟩ := List.mem_filterMap.mp hn
    have := (netView_some hin).1
    have hsi := hsc i hi
    rw [this] at hi hsi
    exact ⟨hw _ hi, hsi⟩
  have hmw := (hNw m hm).1
  have hNb : ∀ n ∈ items.filterMap netView, n.bits = m.bits := fun n hn =>
    verInj (hNw n hn).1.1 hmw.1 (hsplit.2.2 n hn m hm)
  have hAB : u.bits ≠ m.bits := fun e => huv (by rw [e])
  have hA : addrsOf (items.filterMap ipView) = .ok addrs := by
    simp only [addrsOf, bind, Except.bind, hs, hsort]
    exact haddrs
  have hC : collapseAddresses (.iter items none) =
      .ok (collapseInternal (.iter ((addrs ++ items.filterMap netView).map .net) none)) := by
    simp only [collapseAddresses, hfold, bind, Except.bind, hs, hsort]
    simp only [pure, Except.pure] at haddrs ⊢
    simp only [hLne, Bool.false_eq_true, ↓reduceIte] at haddrs ⊢
    rw [haddrs]
  have hwAll : ∀ n ∈ addrs ++ items.filterMap netView, OpWf (.net n) ∧ n.scope = none := by
    intro n hn
    rcases List.mem_append.mp hn with hn | hn
    · obtain ⟨h1, h2, h3⟩ := hag n hn
      exact ⟨⟨by rw [h1]; exact hbv, h2, fun _ => h3⟩, h3⟩
    · exact hNw n hn
  obtain ⟨d, a, b, hd, hso, hci, ha, hb, hab, hsa, hsb⟩ :=
    collapseInternalExact_proven (addrs ++ items.filterMap netView) hwAll n0
      (List.mem_append_left _ hn0) m (List.mem_append_right _ hm)
      (by rw [(hag n0 hn0).1, ← hNb m hm]; exact hAB)
  refine ⟨addrs, hA, fun n hn => (hag n hn).1, fun z => (hac z).trans
    ⟨fun ⟨o, ho, h⟩ => ⟨o, by have := (hsm o).mp ((mem_isortB _ _ _).mp ho); simpa using this, h⟩,
      fun ⟨o, ho, h⟩ => ⟨o, (mem_isortB _ _ _).mpr ((hsm o).mpr (Or.inr ho)), h⟩⟩, hC, d, a, b, hd, hso, ?_, ha, hb, hab, hsa, hsb⟩
  rw [hC, hci]

theorem collapseAllExact_proven : CollapseAllExact :=
  ⟨collapseCover_proven, collapseSplitErrors_proven, collapseIterErrors_proven,
    collapseMixedExact_proven⟩

theorem collapseMixedDeferred_proven : CollapseMixedDeferred := by
  intro items hw hsplit hsc u hu m hm huv
  have hfold := fold_ok_items items hsplit
  obtain ⟨iu, hiu, hiuv⟩ := List.mem_filterMap.mp hu
  have huw : OpWf u := ipView_wf hiuv (hw iu hiu)
  have hbv : IsVersion u.bits := ipView_ver hiuv (hw iu hiu)
  have hIP : ∀ o ∈ items.filterMap ipView, AGood u.bits o := by
    intro o ho
    obtain ⟨i, hi, hio⟩ := List.mem_filterMap.mp ho
    have how := ipView_wf hio (hw i hi)
    have hov : IsVersion o.bits := ipView_ver hio (hw i hi)
    refine ⟨how, ipView_AL hio, verInj hov hbv (hsplit.2.1 o ho u hu), ?_⟩
    rw [ipView_scope hio]; exact hsc i hi (by rw [hio]; simp)
  obtain ⟨s, hs, hsn, hsm⟩ := dedupPy_eq (AGood u.bits) (fun a b ha hb => pyEq_good u.bits hbv a b ha hb)
    (items.filterMap ipView) [] hIP (by simp) List.nodup_nil
  have hsg : ∀ o ∈ s, AGood u.bits o := fun o ho => by
    have := (hsm o).mp ho; simp at this; exact hIP o (List.mem_filterMap.mpr this)
  have hsort := sortPy_eq pyLt opLt (AGood u.bits) (fun a b ha hb => pyLt_good u.bits hbv a b ha hb) s hsg
  have hLg : ∀ o ∈ isortB opLt s, AGood u.bits o := fun o ho => hsg o ((mem_isortB _ _ _).mp ho)
  have hLp := isortB_pairwise opLt (AGood u.bits) (opLt_strict u.bits) s hsg hsn
  obtain ⟨addrs, haddrs, hag, hac⟩ := addrs_ok u.bits hbv _ hLg hLp
  have huL : u ∈ isortB opLt s := (mem_isortB _ _ _).mpr ((hsm u).mpr (Or.inr hu))
  have hLne : (isortB opLt s).isEmpty = false := by
    cases h : isortB opLt s with
    | nil => rw [h] at huL; exact absurd huL List.not_mem_nil
    | cons _ _ => rfl
  obtain ⟨n0, hn0, -⟩ := (hac u.ip).mpr ⟨u, huL, rfl⟩
  have haddrne : addrs ≠ [] := List.ne_nil_of_mem hn0
  obtain ⟨im, him, himv⟩ := List.mem_filterMap.mp hm
  have hmw : OpWf (.net m) := by
    have := (netView_some himv).1; rw [this] at him; exact hw _ him
  have hNw : ∀ n ∈ items.filterMap netView, OpWf (.net n) := by
    intro n hn
    obtain ⟨i, hi, hin⟩ := List.mem_filterMap.mp hn
    have := (netView_some hin).1; rw [this] at hi; exact hw _ hi
  have hNb : ∀ n ∈ items.filterMap netView, n.bits = m.bits := fun n hn =>
    verInj (hNw n hn).1 hmw.1 (hsplit.2.2 n hn m hm)
  have hAB : u.bits ≠ m.bits := fun e => huv (by rw [e])
  obtain ⟨a, b, hci, ha, hb, ⟨ma, hma, hsa⟩, ⟨mb, hmb, hsb⟩⟩ :=
    collapseInternalBlocks_proven addrs (items.filterMap netView) u.bits m.bits
      (by
        intro n hn
        rcases List.mem_append.mp hn with hn | hn
        · obtain ⟨h1, h2, h3⟩ := hag n hn
          exact ⟨by rw [h1]; exact hbv, h2, fun _ => h3⟩
        · exact hNw n hn)
      haddrne (List.ne_nil_of_mem hm) (fun n hn => (hag n hn).1) hNb hAB
  refine ⟨a, b, ?_, ha, hb, ?_, ?_⟩
  · simp only [collapseAddresses, hfold, bind, Except.bind, hs, hsort]
    simp only [pure, Except.pure] at haddrs ⊢
    simp only [hLne, Bool.false_eq_true, ↓reduceIte] at haddrs ⊢
    rw [haddrs]
    simp only [hci]
  · have hself : ma.covers ma.addr := ⟨Nat.le_refl _, Nat.lt_add_of_pos_right (Nat.two_pow_pos _)⟩
    obtain ⟨o', ho', hoip⟩ := (hac ma.addr).mp ⟨ma, hma, hself⟩
    have ho's : o' ∈ items.filterMap ipView := by
      have := (hsm o').mp ((mem_isortB _ _ _).mp ho'); simpa using this
    obtain ⟨i, hi, hio⟩ := List.mem_filterMap.mp ho's
    refine ⟨ma.addr, hsa.2 _ hself, i, hi, by rw [hio]; simp, ?_⟩
    rw [← hoip]; exact ipView_cov hio
  · obtain ⟨i, hi, hin⟩ := List.mem_filterMap.mp hmb
    exact ⟨i, hi, mb, hin, hsb⟩

theorem collapseAll_proven : CollapseAll :=
  ⟨collapseCover_proven, collapseSplitErrors_proven, collapseIterErrors_proven,
    collapseMixedDeferred_proven⟩


end PyLean.Ipaddress
