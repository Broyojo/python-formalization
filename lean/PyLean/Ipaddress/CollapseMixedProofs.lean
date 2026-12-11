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

theorem collapseInternalExact_proven : CollapseInternalExact := by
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
  exact ⟨d, a, b, hd, hs, collapseInternal_err hd hs, ha, hb, hab, (hvM a ha).2, (hvM b hb).2⟩

theorem collapseInternalAllExact_proven : CollapseInternalAllExact :=
  ⟨fun _ _ => rfl, collapseInternalCover_proven, collapseInternalExact_proven⟩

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

theorem collapse_fold_err {ord : List Operand → List Operand} {items : List Operand} {err : Option PyExc}
    {e : PyExc} (h : items.foldlM splitStep ([], []) = .error e) :
    collapseAddresses ord (.iter items err) = .error e := by
  simp only [collapseAddresses, h, bind, Except.bind]

theorem getLast?_of_ne {α : Type} (l : List α) (d : α) (h : l ≠ []) :
    l.getLast? = some (l.getLastD d) := by
  rw [List.getLastD_eq_getLast?]
  cases hl : l.getLast? with
  | none => simp at hl; exact absurd hl h
  | some v => rfl

theorem collapseSplitErrors_proven : CollapseSplitErrors := by
  intro ord pre post x err hwpre hwx hpre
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
  intro ord
  refine ⟨fun _ => rfl, ?_⟩
  intro items e _ h
  simp only [collapseAddresses, fold_ok_items items h, bind, Except.bind]
  rfl

/-! ## Addresses and networks of two versions -/

/-! ## Scope ids on the address-like items -/

/-- An address or interface of width `bits`, any scope id, as the constructors build it. -/
def AAny (bits : Nat) (o : Operand) : Prop := OpWf o ∧ isAL o = true ∧ o.bits = bits

/-- `AAny`, and no scope id on an interface. -/
def AGoodA (bits : Nat) (o : Operand) : Prop :=
  AAny bits o ∧ ∀ b ip s p, o = .iface b ip s p → s = none

theorem AAny_cases (bits : Nat) (o : Operand) (h : AAny bits o) :
    (∃ ip s, o = .addr bits ip s ∧ ip < 2 ^ bits ∧ (bits = 32 → s = none)) ∨
      (∃ ip s p, o = .iface bits ip s p ∧ ip < 2 ^ bits ∧ p ≤ bits ∧ (bits = 32 → s = none)) := by
  obtain ⟨hw, hal, hb⟩ := h
  cases o with
  | addr b ip sc =>
    simp only [Operand.bits] at hb; subst hb; exact Or.inl ⟨ip, sc, rfl, hw.2.1, hw.2.2⟩
  | iface b ip sc p =>
    simp only [Operand.bits] at hb; subst hb
    exact Or.inr ⟨ip, sc, p, rfl, hw.2.1, hw.2.2.1, hw.2.2.2⟩
  | net n => simp [isAL] at hal
  | other t => simp [isAL] at hal

theorem AGoodA_cases (bits : Nat) (o : Operand) (h : AGoodA bits o) :
    (∃ ip s, o = .addr bits ip s ∧ ip < 2 ^ bits ∧ (bits = 32 → s = none)) ∨
      (∃ ip p, o = .iface bits ip none p ∧ AGood bits o) := by
  rcases AAny_cases bits o h.1 with ha | ⟨ip, s, p, rfl, -, -, -⟩
  · exact Or.inl ha
  · have := h.2 _ _ _ _ rfl; subst this
    exact Or.inr ⟨ip, p, rfl, h.1.1, h.1.2.1, h.1.2.2, rfl⟩

theorem addrEqOp_any (bits : Nat) (hbv : IsVersion bits) (x y : Nat) (sx sy : Option String)
    (hx : bits = 32 → sx = none) (hy : bits = 32 → sy = none) :
    addrEqOp bits x sx (.addr bits y sy) =
      .ok (some (decide (Operand.addr bits x sx = Operand.addr bits y sy))) := by
  rw [((addrCompareSpec_proven bits x sx hbv).1 bits y sy 0 rfl).1]
  rcases hbv with rfl | rfl
  · rw [hx rfl, hy rfl]; simp
  · simp

theorem pyEq_any (bits : Nat) (hbv : IsVersion bits) (a b : Operand) (ha : AAny bits a)
    (hb : AAny bits b) : pyEq a b = .ok (decide (a = b)) := by
  rcases AAny_cases bits a ha with ⟨x, sx, rfl, -, hsx⟩ | ⟨x, sx, px, rfl, -, hpx, hsx⟩ <;>
    rcases AAny_cases bits b hb with ⟨y, sy, rfl, -, hsy⟩ | ⟨y, sy, py, rfl, -, hpy, hsy⟩
  · simp only [pyEq, properSub, Bool.false_eq_true, ↓reduceIte, methEq]
    rw [addrEqOp_any bits hbv x y sx sy hsx hsy]
  · simp [pyEq, properSub, methEq, ifaceEqFull_addr]
  · simp [pyEq, properSub, methEq, ifaceEqFull_addr]
  · simp only [pyEq, properSub, methEq, Bool.false_eq_true, ↓reduceIte]
    rw [ifaceEqFull_iface]
    have he := netEq_iff (ifaceNet bits x sx px) (ifaceNet bits y sy py) rfl
      (by simp only [ifaceNet]; exact hpx) (by simp only [ifaceNet]; exact hpy)
    have key : (addrEq bits x sx y sy && netEq (ifaceNet bits x sx px) (ifaceNet bits y sy py)) =
        decide (Operand.iface bits x sx px = Operand.iface bits y sy py) := by
      rw [Bool.eq_iff_iff, Bool.and_eq_true, he, addrEq_iff, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨rfl, hs⟩, -, hp, -⟩
        have hp' : px = py := by simpa [ifaceNet] using hp
        subst hp'
        have : sx = sy := by
          rcases hbv with rfl | rfl
          · rw [hsx rfl, hsy rfl]
          · exact hs (by decide)
        subst this; rfl
      · intro h; cases h; exact ⟨⟨rfl, fun _ => rfl⟩, rfl, rfl, fun _ => rfl⟩
    rw [key]

theorem pyLt_goodA (bits : Nat) (hbv : IsVersion bits) (a b : Operand) (ha : AGoodA bits a)
    (hb : AGoodA bits b) : pyLt a b = .ok (opLt a b) := by
  rcases AGoodA_cases bits a ha with ⟨x, sx, rfl, -⟩ | ⟨x, px, rfl, hga⟩ <;>
    rcases AGoodA_cases bits b hb with ⟨y, sy, rfl, -⟩ | ⟨y, py, rfl, hgb⟩
  · simp [pyLt, properSub, methLt, addrLtOp, opLt, rk, lex4, bind, Except.bind,
      pure, Except.pure]
    by_cases h : x = y <;> simp [addrLt, h]
  · simp [pyLt, properSub, gtFromLt, methLt, ifaceLtFull_addr, pyEq, methEq, ifaceEqFull_addr,
      opLt, rk, lex4, bind, Except.bind, pure, Except.pure]
  · simp [pyLt, properSub, methLt, ifaceLtFull_addr, opLt, rk, lex4, bind, Except.bind,
      pure, Except.pure]
  · exact pyLt_good bits hbv _ _ hga hgb

/-- `pyLt` as a `Bool`, `False` where it raises. -/
def ltB (a b : Operand) : Bool :=
  match pyLt a b with
  | .ok r => r
  | .error _ => false

theorem pyLt_any (bits : Nat) (a b : Operand) (ha : AAny bits a) (hb : AAny bits b) :
    pyLt a b = .ok (ltB a b) := by
  unfold ltB
  cases h : pyLt a b with
  | ok r => rfl
  | error e =>
    exfalso
    rcases AAny_cases bits a ha with ⟨x, sx, rfl, -⟩ | ⟨x, sx, px, rfl, -⟩ <;>
      rcases AAny_cases bits b hb with ⟨y, sy, rfl, -⟩ | ⟨y, sy, py, rfl, -⟩ <;>
      simp [pyLt, properSub, gtFromLt, methLt, addrLtOp, ifaceLtFull, pyEq,
        methEq, ifaceEqFull_addr, bind, Except.bind, pure, Except.pure] at h

theorem insB_sorted {α : Type} (f : α → α → Bool)
    (htr : ∀ a b c, f a b = true → f b c = true → f a c = true)
    (has : ∀ a b, f a b = true → f b a = false) (x : α) :
    ∀ l : List α, l.Pairwise (fun a b => f b a = false) →
      (insB f x l).Pairwise (fun a b => f b a = false) := by
  intro l
  induction l with
  | nil => intro _; simp [insB]
  | cons y ys ih =>
    intro hp
    rw [List.pairwise_cons] at hp
    unfold insB
    split
    · rename_i hf
      refine List.Pairwise.cons ?_ (List.Pairwise.cons hp.1 hp.2)
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact has _ _ hf
      · cases h : f z x
        · rfl
        · have := htr z x y h hf
          rw [hp.1 z hz] at this
          exact absurd this (by simp)
    · rename_i hf
      refine List.Pairwise.cons ?_ (ih hp.2)
      intro z hz
      rcases (mem_insB f x ys z).mp hz with rfl | hz
      · simpa using hf
      · exact hp.1 z hz

/-- Insertion sort with a strict order (transitive and asymmetric, not necessarily total) leaves no
element before one it is `>`. -/
theorem isortB_sorted {α : Type} (f : α → α → Bool)
    (htr : ∀ a b c, f a b = true → f b c = true → f a c = true)
    (has : ∀ a b, f a b = true → f b a = false) (l : List α) :
    (isortB f l).Pairwise (fun a b => f b a = false) := by
  unfold isortB
  suffices h : ∀ (l acc : List α), acc.Pairwise (fun a b => f b a = false) →
      (l.foldl (fun acc x => insB f x acc) acc).Pairwise (fun a b => f b a = false) from
    h l [] (by simp)
  intro l
  induction l with
  | nil => intro acc hp; exact hp
  | cons x xs ih =>
    intro acc hp
    simp only [List.foldl_cons]
    exact ih _ (insB_sorted f htr has x acc hp)

theorem opLt_trans (a b c : Operand) (h1 : opLt a b = true) (h2 : opLt b c = true) :
    opLt a c = true := by
  simp only [opLt, decide_eq_true_eq, lex4] at h1 h2 ⊢
  omega

theorem opLt_asymm (a b : Operand) (h : opLt a b = true) : opLt b a = false := by
  simp only [opLt, decide_eq_true_eq, decide_eq_false_iff_not, lex4] at h ⊢
  omega

/-- `first > last` is false for the ends of a run of a list sorted by `opLt` without scoped
interfaces: the run's `_ip`s rise, and a scoped address compares on `_ip` alone. -/
theorem notSumGtA (bits : Nat) (a b : Operand) (ha : AGoodA bits a) (hb : AGoodA bits b)
    (h : a = b ∨ (opLt b a = false ∧ a.ip < b.ip)) : ¬ SumGt a b := by
  rcases AGoodA_cases bits a ha with ⟨x, sx, rfl, -⟩ | ⟨x, px, rfl, hga⟩ <;>
    rcases AGoodA_cases bits b hb with ⟨y, sy, rfl, -⟩ | ⟨y, py, rfl, hgb⟩
  · simp only [SumGt]
    rcases h with h | ⟨-, h⟩
    · cases h; simp
    · simp only [Operand.ip] at h; omega
  · simp [SumGt]
  · rcases h with h | ⟨h, -⟩
    · cases h
    · simp [opLt, rk, lex4] at h
  · apply notSumGt bits _ _ hga hgb
    rcases h with h | ⟨h1, h2⟩
    · exact Or.inl h
    · right
      have hne : Operand.iface bits x none px ≠ .iface bits y none py := by
        intro e; cases e; simp [Operand.ip] at h2
      rcases (opLt_strict bits).total _ _ hga hgb hne with h | h
      · exact h
      · rw [h1] at h; exact absurd h (by simp)

theorem extend_any (bits : Nat) :
    ∀ pairs : List (Operand × Operand),
      (∀ p ∈ pairs, summarizeGen p.1 p.2 =
          ([], some (.valueError "last IP address must be greater than first")) ∨
        ∃ ns, summarizeGen p.1 p.2 = (ns, none) ∧ (∀ n ∈ ns, NGood bits n) ∧
          ∀ a, (∃ n ∈ ns, n.covers a) ↔ p.1.ip ≤ a ∧ a ≤ p.2.ip) →
      extendRanges pairs none = .error (.valueError "last IP address must be greater than first") ∨
      ∃ out, extendRanges pairs none = .ok out ∧ (∀ n ∈ out, NGood bits n) ∧
        ∀ a, (∃ n ∈ out, n.covers a) ↔ ∃ p ∈ pairs, p.1.ip ≤ a ∧ a ≤ p.2.ip := by
  intro pairs
  induction pairs with
  | nil => intro _; exact Or.inr ⟨[], rfl, by simp, by simp⟩
  | cons p ps ih =>
    intro h
    obtain ⟨f, l⟩ := p
    rcases h (f, l) (by simp) with hv | ⟨ns, hns, hg, hc⟩
    · left
      simp only at hv
      simp only [extendRanges, hv]
    · simp only at hns hc
      rcases ih (fun q hq => h q (by simp [hq])) with he | ⟨out, ho, hgo, hco⟩
      · left
        simp [extendRanges, hns, he, bind, Except.bind]
      · right
        refine ⟨ns ++ out, ?_, ?_, fun a => ?_⟩
        · simp [extendRanges, hns, ho, bind, Except.bind, pure, Except.pure]
        · intro n hn; rcases List.mem_append.mp hn with h | h
          · exact hg n h
          · exact hgo n h
        · simp only [List.mem_append, List.mem_cons, exists_eq_or_imp]
          constructor
          · rintro ⟨n, hn | hn, hcn⟩
            · exact Or.inl ((hc a).mp ⟨n, hn, hcn⟩)
            · exact Or.inr ((hco a).mp ⟨n, hn, hcn⟩)
          · rintro (h | h)
            · obtain ⟨n, hn, hcn⟩ := (hc a).mpr h; exact ⟨n, Or.inl hn, hcn⟩
            · obtain ⟨n, hn, hcn⟩ := (hco a).mpr h; exact ⟨n, Or.inr hn, hcn⟩

/-- `summarize_address_range` of a run's ends (:229-249): `ValueError` when `first > last`,
otherwise the greedy cover of the run's `_ip`s. -/
theorem run_sum (bits : Nat) (y : Operand) (t : List Operand) (hc : Consec (y :: t))
    (hy : AAny bits y) (hl : AAny bits (lastOf y t)) :
    (SumGt y (lastOf y t) → summarizeGen y (lastOf y t) =
      ([], some (.valueError "last IP address must be greater than first"))) ∧
    (¬ SumGt y (lastOf y t) → ∃ ns, summarizeGen y (lastOf y t) = (ns, none) ∧
      (∀ n ∈ ns, NGood bits n) ∧ ∀ a, (∃ n ∈ ns, n.covers a) ↔ y.ip ≤ a ∧ a ≤ (lastOf y t).ip) := by
  obtain ⟨hlast, -⟩ := consec_range y t hc
  have hvy : versionOf y.bits = versionOf (lastOf y t).bits := by rw [hy.2.2, hl.2.2]
  have hS := summarizeGenSpec_proven y (lastOf y t) hy.1 hl.1
  have h1 : isAddrLike y = true := by rw [← isAL_eq]; exact hy.2.1
  have h2 : isAddrLike (lastOf y t) = true := by rw [← isAL_eq]; exact hl.2.1
  refine ⟨fun hg => hS.2.2.1 h1 h2 hvy hg, fun hng => ?_⟩
  obtain ⟨nets, hn, hval, hgr⟩ := hS.2.2.2.1 h1 h2 hvy hng (by omega)
  rw [hy.2.2] at hgr
  obtain ⟨hgb, hgc⟩ := greedy_cover bits _ nets _ hgr
  exact ⟨nets, hn, fun n hn' => ⟨(hgb n hn').1, hval n hn', (hgb n hn').2⟩, fun a => hgc a⟩

/-- The address part of `collapse_addresses` (:348-350) on address-like items of one version in
any order, any scope ids: `ValueError` from a run whose `first > last`, or networks covering exactly
their `_ip`s; the latter whenever no run has `first > last`. -/
theorem addrs_gen (bits : Nat) (L : List Operand) (hL : ∀ o ∈ L, AAny bits o) :
    ((if L.isEmpty then (pure [] : Py (List Net)) else
        extendRanges (findAddressRange (.iter L none)).1 (findAddressRange (.iter L none)).2) =
        .error (.valueError "last IP address must be greater than first") ∨
      ∃ addrs, (if L.isEmpty then (pure [] : Py (List Net)) else
        extendRanges (findAddressRange (.iter L none)).1 (findAddressRange (.iter L none)).2) =
        .ok addrs ∧ (∀ n ∈ addrs, NGood bits n) ∧
        ∀ a, (∃ n ∈ addrs, n.covers a) ↔ ∃ o ∈ L, o.ip = a) ∧
    ((∀ y t, List.Sublist (y :: t) L → Consec (y :: t) → ¬ SumGt y (lastOf y t)) →
      ∃ addrs, (if L.isEmpty then (pure [] : Py (List Net)) else
        extendRanges (findAddressRange (.iter L none)).1 (findAddressRange (.iter L none)).2) =
        .ok addrs ∧ (∀ n ∈ addrs, NGood bits n) ∧
        ∀ a, (∃ n ∈ addrs, n.covers a) ↔ ∃ o ∈ L, o.ip = a) := by
  cases L with
  | nil => exact ⟨Or.inr ⟨[], rfl, by simp, by simp⟩, fun _ => ⟨[], rfl, by simp, by simp⟩⟩
  | cons x rest =>
    have hgood := good_of_al (x :: rest) (fun o ho => (hL o ho).2.1)
    have hf := findRangeSpec_proven.2.2.1 x rest none hgood
    simp only [↓reduceIte] at hf
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hf]
    have hrun : ∀ p ∈ (runs (x :: rest)).map pairOf, ∃ y t, p = (y, lastOf y t) ∧
        List.Sublist (y :: t) (x :: rest) ∧ Consec (y :: t) ∧ AAny bits y ∧
        AAny bits (lastOf y t) := by
      intro p hp'
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp'
      obtain ⟨y, t, rfl, hc⟩ := runs_consec _ r hr
      have hsub : List.Sublist (y :: t) (x :: rest) := by
        have := List.sublist_flatten_of_mem hr; rwa [runs_flatten] at this
      have hyL : y ∈ x :: rest := hsub.subset (by simp)
      have hlL : lastOf y t ∈ x :: rest := by
        rcases lastOf_mem y t with ⟨-, h⟩ | h
        · rw [h]; exact hyL
        · exact hsub.subset (by simp [h])
      refine ⟨y, t, ?_, hsub, hc, hL y hyL, hL _ hlL⟩
      simp only [pairOf, List.headD_cons]
      rw [getLastD_lastOf]
    constructor
    · rcases extend_any bits ((runs (x :: rest)).map pairOf) (by
        intro p hp
        obtain ⟨y, t, rfl, -, hc, hy, hl⟩ := hrun p hp
        by_cases hg : SumGt y (lastOf y t)
        · exact Or.inl ((run_sum bits y t hc hy hl).1 hg)
        · exact Or.inr ((run_sum bits y t hc hy hl).2 hg)) with he | ⟨out, ho, hg, hc⟩
      · exact Or.inl he
      · exact Or.inr ⟨out, ho, hg, fun a => by rw [hc a]; exact runs_cov _ a⟩
    · intro hns
      obtain ⟨out, ho, hg, hc⟩ := extend_ok bits ((runs (x :: rest)).map pairOf) (by
        intro p hp
        obtain ⟨y, t, rfl, hsub, hc, hy, hl⟩ := hrun p hp
        exact (run_sum bits y t hc hy hl).2 (hns y t hsub hc))
      exact ⟨out, ho, hg, fun a => by rw [hc a]; exact runs_cov _ a⟩

/-- `MixedOut` from the networks the addresses give. -/
theorem mixedOut_of (ord : List Operand → List Operand) (items : List Operand) (hw : ∀ o ∈ items, OpWf o) (hsplit : SplitOk items)
    (u : Operand) (hu : u ∈ items.filterMap ipView) (hbv : IsVersion u.bits)
    (m : Net) (hm : m ∈ items.filterMap netView) (huv : versionOf u.bits ≠ versionOf m.bits)
    (addrs : List Net)
    (hC : collapseAddresses ord (.iter items none) =
      .ok (collapseInternal (.iter ((addrs ++ items.filterMap netView).map .net) none)))
    (hag : ∀ n ∈ addrs, NGood u.bits n)
    (hac : ∀ z, (∃ n ∈ addrs, n.covers z) ↔ ∃ o ∈ items.filterMap ipView, o.ip = z) :
    MixedOut ord items u addrs := by
  obtain ⟨n0, hn0, -⟩ := (hac u.ip).mpr ⟨u, hu, rfl⟩
  have hNw : ∀ n ∈ items.filterMap netView, OpWf (.net n) := by
    intro n hn
    obtain ⟨i, hi, hin⟩ := List.mem_filterMap.mp hn
    have := (netView_some hin).1
    rw [this] at hi
    exact hw _ hi
  have hmw := hNw m hm
  have hNb : ∀ n ∈ items.filterMap netView, n.bits = m.bits := fun n hn =>
    verInj (hNw n hn).1 hmw.1 (hsplit.2.2 n hn m hm)
  have hAB : u.bits ≠ m.bits := fun e => huv (by rw [e])
  have hwAll : ∀ n ∈ addrs ++ items.filterMap netView, OpWf (.net n) := by
    intro n hn
    rcases List.mem_append.mp hn with hn | hn
    · obtain ⟨h1, h2, h3⟩ := hag n hn
      exact ⟨by rw [h1]; exact hbv, h2, fun _ => h3⟩
    · exact hNw n hn
  obtain ⟨d, a, b, hd, hso, hci, ha, hb, hab, hsa, hsb⟩ :=
    collapseInternalExact_proven (addrs ++ items.filterMap netView) hwAll n0
      (List.mem_append_left _ hn0) m (List.mem_append_right _ hm)
      (by rw [(hag n0 hn0).1, ← hNb m hm]; exact hAB)
  refine ⟨fun n hn => (hag n hn).1, hac, hC, d, a, b, hd, hso, ?_, ha, hb, hab, hsa, hsb⟩
  rw [hC, hci]

theorem rkB_AAny (bits : Nat) (hbv : IsVersion bits) (o : Operand) (h : AAny bits o) : RkB o := by
  apply rkB_of bits hbv o
  rcases AAny_cases bits o h with ⟨ip, s, rfl, hip, -⟩ | ⟨ip, s, p, rfl, hip, hp, -⟩
  · exact Or.inl ⟨ip, s, rfl, hip⟩
  · exact Or.inr ⟨ip, s, p, rfl, hip, hp⟩

theorem collapseMixedExact_proven : CollapseMixedExact := by
  intro ord hord items hw hsplit u hu m hm huv
  have hfold := fold_ok_items items hsplit
  obtain ⟨iu, hiu, hiuv⟩ := List.mem_filterMap.mp hu
  have hbv : IsVersion u.bits := ipView_ver hiuv (hw iu hiu)
  have hIP : ∀ o ∈ items.filterMap ipView, AAny u.bits o := by
    intro o ho
    obtain ⟨i, hi, hio⟩ := List.mem_filterMap.mp ho
    exact ⟨ipView_wf hio (hw i hi), ipView_AL hio,
      verInj (ipView_ver hio (hw i hi)) hbv (hsplit.2.1 o ho u hu)⟩
  obtain ⟨s, hs, -, hsm⟩ := dedupPy_eq (AAny u.bits)
    (fun a b ha hb => pyEq_any u.bits hbv a b ha hb) (items.filterMap ipView) [] hIP (by simp)
    List.nodup_nil
  have hsg : ∀ o ∈ s, AAny u.bits o := fun o ho => by
    have := (hsm o).mp ho; simp at this; exact hIP o (List.mem_filterMap.mpr this)
  have hmemL : ∀ L : List Operand, L.Perm (ord s) → ∀ o, o ∈ L ↔ o ∈ items.filterMap ipView :=
    fun L hL o =>
      ⟨fun h => by have := (hsm o).mp ((hL.trans (hord s)).subset h); simpa using this,
       fun h => (hL.trans (hord s)).symm.subset ((hsm o).mpr (Or.inr h))⟩
  have hne : ∀ L : List Operand, L.Perm (ord s) → L.isEmpty = false := fun L hL => by
    cases h : L with
    | nil => have := (hmemL L hL u).mpr hu; rw [h] at this; exact absurd this List.not_mem_nil
    | cons _ _ => rfl
  have hcovL : ∀ L : List Operand, L.Perm (ord s) → ∀ z : Nat,
      (∃ o ∈ L, o.ip = z) ↔ ∃ o ∈ items.filterMap ipView, o.ip = z := fun L hL z =>
    ⟨fun ⟨o, ho, h⟩ => ⟨o, (hmemL L hL o).mp ho, h⟩, fun ⟨o, ho, h⟩ => ⟨o, (hmemL L hL o).mpr ho, h⟩⟩
  have hsgO : ∀ o ∈ ord s, AAny u.bits o := fun o ho => hsg o ((hord s).subset ho)
  refine ⟨fun hnsc => ?_, ?_⟩
  · -- no interface with a scope id: the order is `opLt`, and no run has `first > last`
    have hIPA : ∀ o ∈ items.filterMap ipView, AGoodA u.bits o := by
      intro o ho
      refine ⟨hIP o ho, fun b ip sc p e => ?_⟩
      obtain ⟨i, hi, hio⟩ := List.mem_filterMap.mp ho
      subst e
      cases i with
      | iface b' ip' s' p' =>
        simp only [ipView, Option.some.injEq] at hio
        cases hio
        cases sc with
        | none => rfl
        | some s0 => exact absurd rfl (hnsc _ hi b ip s0 p)
      | addr _ _ _ => simp [ipView] at hio
      | net n => simp only [ipView] at hio; split at hio <;> simp at hio
      | other _ => simp [ipView] at hio
    have hsgA : ∀ o ∈ s, AGoodA u.bits o := fun o ho => by
      have := (hsm o).mp ho; simp at this; exact hIPA o (List.mem_filterMap.mpr this)
    obtain ⟨L, hsort, hLperm, hLp⟩ := sortOp_weak (AGoodA u.bits)
      (fun a b ha hb => pyLt_goodA u.bits hbv a b ha hb) (fun a ha => rkB_AAny u.bits hbv a ha.1)
      (ord s) (fun o ho => hsgA o ((hord s).subset ho))
    have hLg : ∀ o ∈ L, AGoodA u.bits o := fun o ho => hsgA o ((hLperm.trans (hord s)).subset ho)
    obtain ⟨addrs, haddrs, hag, hac⟩ := (addrs_gen u.bits L
      (fun o ho => (hLg o ho).1)).2 (by
        intro y t hsub hc
        have hpw := hLp.sublist hsub
        have hyL : y ∈ L := hsub.subset (by simp)
        obtain ⟨hlast, -⟩ := consec_range y t hc
        rcases lastOf_mem y t with ⟨-, h⟩ | h
        · rw [h]; exact notSumGtA u.bits y y (hLg y hyL) (hLg y hyL) (Or.inl rfl)
        · have hlL : lastOf y t ∈ L := hsub.subset (by simp [h])
          have htl : 0 < t.length := List.length_pos_of_mem h
          exact notSumGtA u.bits y _ (hLg y hyL) (hLg _ hlL)
            (Or.inr ⟨List.rel_of_pairwise_cons hpw h, by omega⟩))
    have hA : addrsOf ord (items.filterMap ipView) = .ok addrs := by
      simp only [addrsOf, bind, Except.bind, hs, hsort]
      exact haddrs
    have hC : collapseAddresses ord (.iter items none) =
        .ok (collapseInternal (.iter ((addrs ++ items.filterMap netView).map .net) none)) := by
      simp only [collapseAddresses, hfold, bind, Except.bind, hs, hsort]
      simp only [pure, Except.pure] at haddrs ⊢
      simp only [hne L hLperm, Bool.false_eq_true, ↓reduceIte] at haddrs ⊢
      rw [haddrs]
    exact ⟨addrs, hA, mixedOut_of ord items hw hsplit u hu hbv m hm huv addrs hC hag
      (fun z => (hac z).trans (hcovL L hLperm z))⟩
  · -- any scope ids: a run may have `first > last`
    obtain ⟨L, hsort, hLperm⟩ := sortF_total pyLt (ord s)
      (fun a ha b hb => ⟨_, pyLt_any u.bits a b (hsgO a ha) (hsgO b hb)⟩)
    have hLg : ∀ o ∈ L, AAny u.bits o := fun o ho => hsgO o (hLperm.subset ho)
    rcases (addrs_gen u.bits L hLg).1 with he | ⟨addrs, haddrs, hag, hac⟩
    · left
      simp only [collapseAddresses, hfold, bind, Except.bind, hs, hsort]
      simp only [pure, Except.pure] at he ⊢
      simp only [hne L hLperm, Bool.false_eq_true, ↓reduceIte] at he ⊢
      rw [he]
    · right
      have hC : collapseAddresses ord (.iter items none) =
          .ok (collapseInternal (.iter ((addrs ++ items.filterMap netView).map .net) none)) := by
        simp only [collapseAddresses, hfold, bind, Except.bind, hs, hsort]
        simp only [pure, Except.pure] at haddrs ⊢
        simp only [hne L hLperm, Bool.false_eq_true, ↓reduceIte] at haddrs ⊢
        rw [haddrs]
      exact ⟨addrs, mixedOut_of ord items hw hsplit u hu hbv m hm huv addrs hC hag
        (fun z => (hac z).trans (hcovL L hLperm z))⟩

theorem collapseAllExact_proven : CollapseAllExact :=
  ⟨collapseCover_proven, collapseSplitErrors_proven, collapseIterErrors_proven,
    collapseMixedExact_proven⟩

theorem collapseMixedDeferred_proven : CollapseMixedDeferred := by
  intro ord hord items hw hsplit hsc u hu m hm huv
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
  have hsort := sortOp_good u.bits hbv s (ord s) hsg hsn (hord s)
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
