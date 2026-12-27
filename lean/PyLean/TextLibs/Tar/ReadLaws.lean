import PyLean.TextLibs.Tar.ReadSpec

/-!
Laws of the reading methods: `__iter__` gives each member once, in order, whatever is called between two steps; `getmember` gives the last member of the name.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace PyLean.TextLibs.Taf

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Ta
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B low self_ set_ lift)

section
variable {U F : Type}
/-- An archive that is being read and has the members `L`: it is open and no stream; the members so far are the first of `L`, all of them if it is loaded; firstmember is None or the first of `L`, which is then in the list. `I` is what else is known of the archive and its file. -/
structure Good (I : TF F × U → Prop) (L : List Mem) (s : TF F × U) : Prop where
  inv : I s
  closed : s.1.closed = false
  stream : s.1.stream = false
  pre : s.1.members <+: L
  full : s.1.loaded = true → s.1.members = L
  first : s.1.first = some none ∨ (s.1.first = some L.head? ∧ s.1.members ≠ [])
/-- `s'` is such an archive, not behind `s`. -/
structure Later (I : TF F × U → Prop) (L : List Mem) (s s' : TF F × U) : Prop where
  good : Good I L s'
  pre : s.1.members <+: s'.1.members
  first : s.1.first = some none → s'.1.first = some none
  loaded : s.1.loaded = true → s'.1.loaded = true
/-- `next` gives a member that is kept in firstmember; else the member of `L` behind those that the archive has, and puts it into the list; and None if there is none. -/
def Supplies (W : WalkW U F) (n : Nat) (I : TF F × U → Prop) (L : List Mem) : Prop := (∀ s, I s → I ({ s.1 with loaded := true }, s.2)) ∧ ∀ s, Good I L s → ∃ s', Later I L s s' ∧ s'.1.first = some none ∧
  match s.1.first with
  | some (some m) => next W n s = (.ok (some m), s')
  | _ => next W n s = (.ok L[s.1.members.length]?, s') ∧ s'.1.members = L.take (s.1.members.length + 1)
/-- The outcomes of a generator: before each step something else, `acts`, is done to the archive. After an exception there is nothing more. -/
def pulls (step : It → AM U F (Option (Option Mem) × It)) : List (TF F × U → TF F × U) → It → TF F × U → List (Py (Option (Option Mem)))
  | [], _, _ => []
  | a :: r, it, s => match step it (a s) with
    | (.ok (m, it), s) => .ok m :: pulls step r it s
    | (.error e, _) => [.error e]
end
/-- As many steps as there are acts give the members of `L` in order, and then the end. -/
def IterLaw (f : ∀ {U F : Type}, WalkW U F → Nat → It → AM U F (Option (Option Mem) × It)) : Prop :=
  ∀ (U F : Type) (W : WalkW U F) (n : Nat) (I : TF F × U → Prop) (L : List Mem), Supplies W n I L → ∀ (s : TF F × U), Good I L s → ∀ acts : List (TF F × U → TF F × U), (∀ a ∈ acts, ∀ s, Good I L s → Later I L s (a s)) →
    pulls (f W n) acts .start s = (List.range acts.length).map fun i => .ok (L[i]?.map some)

section
variable {U F : Type} {W : WalkW U F} {n : Nat} {I : TF F × U → Prop} {L : List Mem} {s s' t : TF F × U}
theorem Later.trans (a : Later I L s s') (b : Later I L s' t) : Later I L s t := ⟨b.good, a.pre.trans b.pre, fun h => b.first (a.first h), fun h => b.loaded (a.loaded h)⟩
theorem Later.refl (g : Good I L s) : Later I L s s := ⟨g, List.prefix_refl _, id, id⟩
theorem pre_get {a l : List Mem} (h : a <+: l) {i : Nat} (hi : i < a.length) : a[i]? = l[i]? := by
  obtain ⟨r, rfl⟩ := h; rw [List.getElem?_append_left hi]
theorem pre_full {a l : List Mem} (h : a <+: l) (hl : l.length ≤ a.length) : a = l := by
  obtain ⟨r, rfl⟩ := h; have : r = [] := by simp at hl; exact List.eq_nil_of_length_eq_zero (by omega)
  simp [this]
/-- Where a generator stands that has given the members before `i` -/
def At (L : List Mem) (i : Nat) (s : TF F × U) : It → Prop
  | .start => i = 0
  | .all j => j = i ∧ s.1.loaded = true
  | .walk j => j = i ∧ s.1.first = some none ∧ i ≤ s.1.members.length
  | .done => L.length ≤ i
theorem At.later {i : Nat} {it : It} (h : At L i s it) (l : Later I L s s') : At L i s' it := by
  cases it with
  | start => exact h
  | all j => exact ⟨h.1, l.loaded h.2⟩
  | walk j => exact ⟨h.1, l.first h.2.1, Nat.le_trans h.2.2 l.pre.length_le⟩
  | done => exact h
theorem all_step {i : Nat} (g : Good I L s) (hl : s.1.loaded = true) : ∃ it' s', stepAll i s = (.ok (L[i]?.map some, it'), s') ∧ Later I L s s' ∧ At L (i + 1) s' it' := by
  have e : stepAll (U := U) i s = match s.1.members[i]? with | some m => (.ok (some (some m), .all (i + 1)), s) | none => (.ok (none, .done), s) := by
    unfold stepAll; simp only [Bind.bind, self_]; cases s.1.members[i]? <;> rfl
  rw [e, g.full hl]
  cases h : L[i]? with
  | some m => exact ⟨_, _, rfl, Later.refl g, rfl, hl⟩
  | none => exact ⟨_, _, rfl, Later.refl g, by have := List.getElem?_eq_none_iff.1 h; show L.length ≤ i + 1; omega⟩
theorem good_loaded (H : Supplies W n I L) (g : Good I L s) (h : s.1.members = L) : Later I L s ({ s.1 with loaded := true }, s.2) :=
  ⟨⟨H.1 s g.inv, g.closed, g.stream, g.pre, fun _ => h, g.first⟩, List.prefix_refl _, id, fun _ => rfl⟩
theorem walk_eq (W : WalkW U F) (n i : Nat) (s : TF F × U) : stepWalk W n i s = match s.1.members[i]? with
    | some m => (.ok (some (some m), .walk (i + 1)), s)
    | none => if s.1.loaded = true then (.ok (none, .done), s) else match next W n s with
      | (.ok (some m), s) => (.ok (some (some m), .walk (i + 1)), s)
      | (.ok none, s) => (.ok (none, .done), ({ s.1 with loaded := true }, s.2))
      | (.error e, s) => (.error e, s) := by
  unfold stepWalk; simp only [Bind.bind, self_]; cases s.1.members[i]? with
  | some m => rfl
  | none =>
    dsimp only; cases s.1.loaded with
    | true => rfl
    | false =>
               refine (show _ = (match next W n s with
                 | (.ok a, s) => (match a with | none => (.ok (none, .done), ({ s.1 with loaded := true }, s.2)) | some t => (.ok (some (some t), .walk (i + 1)), s))
                 | (.error e, s) => (.error e, s) : Py (Option (Option Mem) × It) × (TF F × U)) from ?_).trans ?_
               · refine Eq.trans (b := (do match ← next W n with | none => (do set_ fun s => { s with loaded := true }; return (none, .done)) | some t => return (some (some t), .walk (i + 1)) : AM U F _) s) rfl ?_
                 simp only [Bind.bind]; rcases next W n s with ⟨e | _ | m, s'⟩ <;> rfl
               rcases next W n s with ⟨e | m, s'⟩
               · rfl
               · cases m <;> rfl
theorem walk_step {i : Nat} (H : Supplies W n I L) (g : Good I L s) (hf : s.1.first = some none) (hi : i ≤ s.1.members.length) : ∃ it' s', stepWalk W n i s = (.ok (L[i]?.map some, it'), s') ∧ Later I L s s' ∧ At L (i + 1) s' it' := by
  rw [walk_eq]
  by_cases c : i < s.1.members.length
  · have e := pre_get g.pre c
    have : s.1.members[i]? = some s.1.members[i] := List.getElem?_eq_getElem c
    rw [← e, this]; exact ⟨_, _, rfl, Later.refl g, rfl, hf, c⟩
  · have hi : s.1.members.length = i := by omega
    rw [List.getElem?_eq_none (by omega)]; dsimp only
    by_cases hl : s.1.loaded = true
    · rw [ite_eq_left hl]; have : L[i]? = none := List.getElem?_eq_none (by rw [← g.full hl]; omega)
      rw [this]; exact ⟨_, _, rfl, Later.refl g, by have := List.getElem?_eq_none_iff.1 this; show L.length ≤ i + 1; omega⟩
    · rw [ite_eq_right hl]; obtain ⟨s', l, f, h⟩ := H.2 s g
      rw [hf] at h; dsimp only at h; rw [hi] at h; rw [h.1]
      cases hL : L[i]? with
      | some m =>
        refine ⟨_, _, rfl, l, rfl, f, ?_⟩
        have := (List.getElem?_eq_some_iff.1 hL).1; rw [h.2, List.length_take]; omega
      | none =>
        have hn := List.getElem?_eq_none_iff.1 hL
        have hm : s'.1.members = L := by rw [h.2]; exact List.take_of_length_le (by omega)
        exact ⟨_, _, rfl, l.trans (good_loaded H l.good hm), by show L.length ≤ i + 1; omega⟩
theorem iter_step {i : Nat} {it : It} (H : Supplies W n I L) (g : Good I L s) (h : At L i s it) : ∃ it' s', iterStep W n it s = (.ok (L[i]?.map some, it'), s') ∧ Later I L s s' ∧ At L (i + 1) s' it' := by
  cases it with
  | done => exact ⟨.done, s, by rw [List.getElem?_eq_none h]; rfl, Later.refl g, by have : L.length ≤ i := h; show L.length ≤ i + 1; omega⟩
  | all j => obtain ⟨rfl, hl⟩ := h; exact all_step g hl
  | walk j => obtain ⟨rfl, hf, hi⟩ := h; exact walk_step H g hf hi
  | start =>
    cases (h : i = 0)
    have e : iterStep W n .start s = if s.1.loaded = true then stepAll 0 s else match s.1.first with
        | none => (.error (noAttr s.1.cls "firstmember"), s)
        | some (some _) => (match next W n s with | (.ok m, s) => (.ok (some m, .walk 1), s) | (.error e, s) => (.error e, s))
        | some none => stepWalk W n 0 s := by
      unfold iterStep; simp only [Bind.bind, self_]; cases s.1.loaded with
      | true => rfl
      | false =>
        refine Eq.trans (b := (match s.1.first with | none => (do raise (noAttr (← self_).cls "firstmember")) | some (some _) => (do return (some (← next W n), .walk 1)) | some none => stepWalk W n 0 : AM U F _) s) rfl ?_
        simp only [Bool.false_eq_true, ite_false]
        rcases s.1.first with _ | _ | m
        · rfl
        · rfl
        · simp only [Bind.bind]; rcases next W n s with ⟨e | m, s'⟩ <;> rfl
    rw [e]; by_cases hl : s.1.loaded = true
    · rw [ite_eq_left hl]; exact all_step g hl
    · rw [ite_eq_right hl]; rcases g.first with hf | ⟨hf, hm⟩
      · rw [hf]; exact walk_step H g hf (Nat.zero_le _)
      · cases L with
        | nil => exact absurd (List.prefix_nil.1 g.pre) hm
        | cons m r =>
          obtain ⟨s', l, f, h⟩ := H.2 s g
          rw [hf] at h ⊢; dsimp only [List.head?] at h ⊢; rw [h]
          refine ⟨_, _, rfl, l, rfl, f, ?_⟩
          have := l.pre.length_le; have := List.length_pos_iff.2 hm; omega
theorem pulls_from (H : Supplies W n I L) : ∀ (acts : List (TF F × U → TF F × U)) (i : Nat) (it : It) (s : TF F × U), (∀ a ∈ acts, ∀ s, Good I L s → Later I L s (a s)) → Good I L s → At L i s it →
    pulls (iterStep W n) acts it s = (List.range acts.length).map fun j => .ok (L[i + j]?.map some)
  | [], _, _, _, _, _, _ => rfl
  | a :: r, i, it, s, ha, g, h => by
    have l := ha a List.mem_cons_self s g
    obtain ⟨it', s', e, l', h'⟩ := iter_step H l.good (h.later l)
    unfold pulls; rw [e]; dsimp only
    rw [pulls_from H r (i + 1) it' s' (fun b hb => ha b (List.mem_cons_of_mem _ hb)) l'.good h', List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    refine congrArg _ (List.map_congr_left fun j _ => ?_)
    show _ = Except.ok (Option.map some L[i + (j + 1)]?); rw [Nat.add_right_comm, Nat.add_assoc]

/-! ### What the other methods do in between -/

theorem next_later (H : Supplies W n I L) (g : Good I L s) : Later I L s (next W n s).2 ∧ ((next W n s).1 = .ok none → (next W n s).2.1.members = L) := by
  obtain ⟨s', l, f, h⟩ := H.2 s g
  have other : next W n s = (.ok L[s.1.members.length]?, s') ∧ s'.1.members = L.take (s.1.members.length + 1) → Later I L s (next W n s).2 ∧ ((next W n s).1 = .ok none → (next W n s).2.1.members = L) := by
    rintro ⟨h, hm⟩; rw [h]; refine ⟨l, fun hn => ?_⟩
    have := List.getElem?_eq_none_iff.1 (Except.ok.inj hn); exact hm.trans (List.take_of_length_le (by omega))
  rcases hf : s.1.first with _ | _ | m <;> rw [hf] at h
  · exact other h
  · exact other h
  · dsimp only at h; rw [h]; exact ⟨l, fun hn => nomatch hn⟩
theorem loop_later (H : Supplies W n I L) : ∀ (k : Nat) (s : TF F × U), Good I L s → let r := loopM (fun _ => (do match ← next W n with | some _ => return .inl () | none => return .inr () : AM U F (Unit ⊕ Unit))) k () s
    Later I L s r.2 ∧ (r.1 = .ok () → r.2.1.members = L)
  | 0, s, g => ⟨Later.refl g, fun h => nomatch h⟩
  | k + 1, s, g => by
    obtain ⟨l, hn⟩ := next_later H g
    unfold loopM; simp only [Bind.bind]
    rcases hx : next W n s with ⟨e | m, s'⟩ <;> rw [hx] at l hn
    · exact ⟨l, fun h => nomatch h⟩
    · cases m with
      | none => exact ⟨l, fun _ => hn rfl⟩
      | some m => obtain ⟨l', h'⟩ := loop_later H k s' l.good; exact ⟨l.trans l', h'⟩
theorem bind_eq {S α β : Type} {m : M S α} {f : α → M S β} {s : S} : (m >>= f) s = match m s with | (.ok a, s) => f a s | (.error e, s) => (.error e, s) := by
  simp only [Bind.bind]; rcases m s with ⟨e | a, s'⟩ <;> rfl
theorem load_later (H : Supplies W n I L) (g : Good I L s) : Later I L s (load W n s).2 := by
  obtain ⟨l, h⟩ := loop_later H n s g
  unfold load; rw [bind_eq]; simp only [self_]; rw [ite_eq_left g.stream, bind_eq]; revert l h
  generalize loopM _ n () s = r; rcases r with ⟨e | a, s'⟩ <;> intro l h
  · exact l
  · exact l.trans (good_loaded H l.good (h rfl))
theorem ite_run {S α : Type} {c : Prop} [Decidable c] {f g : M S α} {s : S} : (if c then f else g) s = if c then f s else g s := by split <;> rfl
theorem members_eq (hc : s.1.closed = false) : getmembers W n s = if s.1.loaded = true then (.ok s.1.members, s) else match load W n s with | (.ok _, s) => (.ok s.1.members, s) | (.error e, s) => (.error e, s) := by
  have c : check none s = (.ok (), s) := by unfold check; rw [bind_eq]; simp only [self_, hc]; rfl
  unfold getmembers; rw [bind_eq, c]; dsimp only; rw [bind_eq]; simp only [self_]
  by_cases hl : s.1.loaded = true
  · rw [ite_eq_left hl, ite_eq_right (by rw [hl]; decide), bind_eq]; rfl
  · rw [ite_eq_right hl, ite_eq_left (by simpa using hl), bind_eq]; rcases load W n s with ⟨e | a, s'⟩ <;> rfl
theorem members_later (H : Supplies W n I L) (g : Good I L s) : Later I L s (getmembers W n s).2 := by
  have l := load_later H g
  rw [members_eq g.closed]; by_cases hl : s.1.loaded = true
  · rw [ite_eq_left hl]; exact Later.refl g
  · rw [ite_eq_right hl]; revert l; rcases load W n s with ⟨e | a, s'⟩ <;> exact id
theorem find_same {name : T} : ∀ (l : List Mem) (s : TF F × U), findGo W false name none l false s = (.ok (l.find? fun m => name = m.ti.name), s)
  | [], s => rfl
  | m :: r, s => by
    unfold findGo; rw [ite_eq_right Bool.false_ne_true, ite_run, ite_eq_right Bool.false_ne_true, bind_eq, List.find?_cons]
    show (if name = m.ti.name then return some m else findGo W false name none r false : AM U F (Option Mem)) s = _
    by_cases c : name = m.ti.name
    · rw [ite_eq_left c, decide_eq_true c]; rfl
    · rw [ite_eq_right c, decide_eq_false c]; exact find_same r s
theorem getOne_plain {name : T} : getOne W n name none false s = match getmembers W n s with | (.ok l, s) => (.ok (l.reverse.find? fun m => name = m.ti.name), s) | (.error e, s) => (.error e, s) := by
  unfold getOne; rw [bind_eq]; rcases getmembers W n s with ⟨e | l, s'⟩
  · rfl
  · dsimp only; rw [ite_run, ite_eq_right Bool.false_ne_true, bind_eq]; exact find_same _ _
theorem getmember_eq {name : T} : getmember W n name s = match getOne W n name none false s with
    | (.error e, s) => (.error e, s)
    | (.ok t, s) =>
      let fin := fun (r : Py (Option Mem) × (TF F × U)) => match r with
        | (.error e, s) => (.error e, s)
        | (.ok none, s) => (.error (keyE (cs "filename " ++ UnicodeObj.unicodeRepr name ++ cs " not found")), s)
        | (.ok (some m), s) => (.ok m, s)
      if t = none ∧ name.getLast? = some 47 then fin (getOne W n (rstrip [47] name) none false s) else fin (.ok t, s) := by
  unfold getmember; rw [bind_eq]; rcases getOne W n name none false s with ⟨e | t, s'⟩
  · rfl
  · dsimp only; rw [ite_run]; refine ite_congr rfl (fun _ => ?_) fun _ => ?_
    · rw [bind_eq]; rcases getOne W n (rstrip [47] name) none false s' with ⟨e | _ | t, s'⟩ <;> rfl
    · rw [bind_eq]; cases t <;> rfl
theorem one_later {name : T} (H : Supplies W n I L) (g : Good I L s) : Later I L s (getOne W n name none false s).2 := by
  have l := members_later H g
  rw [getOne_plain]; revert l; rcases getmembers W n s with ⟨e | a, s'⟩ <;> exact id
theorem names_later (H : Supplies W n I L) (g : Good I L s) : Later I L s (getnames W n s).2 := by
  have l := members_later H g
  unfold getnames; rw [bind_eq]; revert l; rcases getmembers W n s with ⟨e | a, s'⟩ <;> exact id
theorem getmember_later {name : T} (H : Supplies W n I L) (g : Good I L s) : Later I L s (getmember W n name s).2 := by
  have l := one_later (name := name) H g
  rw [getmember_eq]; revert l; rcases getOne W n name none false s with ⟨e | t, s'⟩
  · exact id
  · intro l; dsimp only
    by_cases c : t = none ∧ name.getLast? = some 47
    · rw [ite_eq_left c]; have l' := one_later (name := rstrip [47] name) H l.good
      revert l'; rcases getOne W n (rstrip [47] name) none false s' with ⟨e | _ | t, s''⟩ <;> exact l.trans
    · rw [ite_eq_right c]; cases t <;> exact l
end
/-- What `next`, `_load`, `getmembers`, `getnames`, `getmember` and a step of another generator do to such an archive may stand between two steps of the law, also when they raise. -/
def Between : Prop := ∀ (U F : Type) (W : WalkW U F) (n : Nat) (I : TF F × U → Prop) (L : List Mem), Supplies W n I L → ∀ s, Good I L s →
  Later I L s (next W n s).2 ∧ Later I L s (load W n s).2 ∧ Later I L s (getmembers W n s).2 ∧ Later I L s (getnames W n s).2 ∧ (∀ name, Later I L s (getmember W n name s).2) ∧ ∀ i it, At L i s it → Later I L s (iterStep W n it s).2
theorem between : Between := fun U F W n I L H s g => ⟨(next_later H g).1, load_later H g, members_later H g, names_later H g, fun _ => getmember_later H g, fun i it h => by
  obtain ⟨_, _, e, l, _⟩ := iter_step H g h; rw [e]; exact l⟩
theorem iter_law : IterLaw fun W n => iterStep W n := fun U F W n I L H s g acts ha => by
  rw [pulls_from H acts 0 .start s ha g rfl]; simp only [Nat.zero_add]

/-! ### The last member of a name -/

/-- In a loaded archive that is open: the member that is given has the name, and no later one has it. Without a member of the name, that is so for the name without the '/' at its end, if it has one; and if there is none either, it is a KeyError. The archive stays as it is. -/
def LastLaw (f : ∀ {U F : Type}, WalkW U F → Nat → T → AM U F Mem) : Prop := ∀ (U F : Type) (W : WalkW U F) (n : Nat) (name : T) (s : TF F × U), s.1.closed = false → s.1.loaded = true →
  (∀ a m b, s.1.members = a ++ m :: b → m.ti.name = name → (∀ x ∈ b, x.ti.name ≠ name) → f W n name s = (.ok m, s)) ∧
  ((∀ x ∈ s.1.members, x.ti.name ≠ name) →
    (name.getLast? = some 47 → ∀ a m b, s.1.members = a ++ m :: b → m.ti.name = bare name → (∀ x ∈ b, x.ti.name ≠ bare name) → f W n name s = (.ok m, s)) ∧
    ((name.getLast? = some 47 → ∀ x ∈ s.1.members, x.ti.name ≠ bare name) → ∃ e, f W n name s = (.error e, s) ∧ e.className = "KeyError"))
section
variable {U F : Type} {W : WalkW U F} {n : Nat} {s : TF F × U}
theorem one_loaded {name : T} (hc : s.1.closed = false) (hl : s.1.loaded = true) : getOne W n name none false s = (.ok (s.1.members.reverse.find? fun m => name = m.ti.name), s) := by
  rw [getOne_plain, members_eq hc, ite_eq_left hl]
theorem find_last {name : T} {a b l : List Mem} {m : Mem} (h : l = a ++ m :: b) (hm : m.ti.name = name) (hb : ∀ x ∈ b, x.ti.name ≠ name) : (l.reverse.find? fun m => name = m.ti.name) = some m := by
  rw [h, List.reverse_append, List.reverse_cons, List.append_assoc, List.find?_append, List.find?_eq_none.2 (fun x hx => by simpa using fun e => hb x (List.mem_reverse.1 hx) e.symm)]
  simp [hm]
theorem find_none {name : T} {l : List Mem} (h : ∀ x ∈ l, x.ti.name ≠ name) : (l.reverse.find? fun m => name = m.ti.name) = none := List.find?_eq_none.2 fun x hx => by simpa using fun e => h x (List.mem_reverse.1 hx) e.symm
end
theorem last_law : LastLaw fun W n => getmember W n := by
  intro U F W n name s hc hl
  refine ⟨fun a m b h hm hb => ?_, fun h0 => ⟨fun hs a m b h hm hb => ?_, fun h1 => ?_⟩⟩ <;> dsimp only
  · rw [getmember_eq, one_loaded hc hl, find_last h hm hb]; rfl
  · rw [getmember_eq, one_loaded hc hl, find_none h0]; dsimp only; rw [ite_eq_left ⟨rfl, hs⟩, one_loaded hc hl, rstrip_47, show (name.reverse.dropWhile (· = 47)).reverse = bare name from rfl, find_last h hm hb]
  · refine ⟨keyE (cs "filename " ++ UnicodeObj.unicodeRepr name ++ cs " not found"), ?_, rfl⟩
    rw [getmember_eq, one_loaded hc hl, find_none h0]; dsimp only
    by_cases hs : name.getLast? = some 47
    · rw [ite_eq_left ⟨rfl, hs⟩, one_loaded hc hl, rstrip_47, show (name.reverse.dropWhile (· = 47)).reverse = bare name from rfl, find_none (h1 hs)]
    · rw [ite_eq_right fun h => hs h.2]

/-! ### `next` in mode 'a' -/

/-- As `_check("ra")` says, `next` is for the modes r and a: `next` on a new archive of mode a does not raise an AttributeError. -/
def NextAppend : Prop := ∀ (U F : Type) (W : OpenW U F) (C : Cls) (n : Nat) (name : Option T) (f : Option F) (a : Args) (u : U), match init W C n name (cs "a") f a u with
  | (.ok t, u) => (match next W.toWalkW n (t, u) with | (.error e, _) => e.className ≠ "AttributeError" | _ => True)
  | _ => True
end PyLean.TextLibs.Taf
