import PyLean.TextLibs.Tar.OpenWrong
import PyLean.TextLibs.Tar.ReadLaws

/-! Wrong functions for the laws of the reading methods, and what is false for mode a. -/

set_option linter.unusedVariables false
set_option maxRecDepth 40000
namespace PyLean.TextLibs.Taf.Rw

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Ta PyLean.TextLibs.Taf
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B low self_ set_ lift)

/-- The archive is there, with two blocks of zeros. -/
theorem nextAppend_refuted : ¬NextAppend := fun H => by
  have h := H Wd Nat tw.toOpenW C0 3 (some (cs "n")) none {} (wd (z512 ++ z512))
  have c : (match init tw.toOpenW C0 3 (some (cs "n")) (cs "a") none {} (wd (z512 ++ z512)) with
    | (.ok t, u) => (match next tw.toWalkW 3 (t, u) with | (.error e, _) => decide (e.className = "AttributeError") | _ => false)
    | _ => false) = true := by decide +kernel
  revert h c; rcases init tw.toOpenW C0 3 (some (cs "n")) (cs "a") none {} (wd (z512 ++ z512)) with ⟨e | t, u⟩
  · intro _ c; exact nomatch c
  · dsimp only; rcases next tw.toWalkW 3 (t, u) with ⟨e | m, s⟩
    · intro h c; exact h (of_decide_eq_true c)
    · intro _ c; exact nomatch c

/-- A file whose place is never where the archive ends: `next` gives firstmember, and then None. -/
def uw : WalkW Unit Nat := { tell := fun _ u => (.ok 5, u), read := fun _ _ u => (.ok [], u), seek := fun _ _ u => (.ok (), u), write := fun _ _ u => (.ok (), u), close := fun _ u => (.ok (), u), err := fun _ u => (.ok (), u), txt := Pw.W2, intB := Pw.dig, isA := isa, normpath := fun p u => (.ok p, u), dirname := fun p u => (.ok p, u), zlib := fun u => (.ok (), u) }
def Lw : List Mem := [mk 0 "a", mk 1 "b"]
def Iw (s : Taf.TF Nat × Unit) : Prop := s.1.offset = 0 ∧ s.1.mode = cs "r" ∧ s.1.members = Lw
theorem uw_next {n : Nat} {s : Taf.TF Nat × Unit} (hc : s.1.closed = false) (i : Iw s) : next uw n s = match s.1.first with
    | none => (.error (noAttr s.1.cls "firstmember"), s)
    | some (some m) => (.ok (some m), ({ s.1 with first := some none }, s.2))
    | some none => (.ok none, s) := by
  have c : check (some (cs "ra")) s = (.ok (), s) := by unfold check; rw [bind_eq]; simp only [self_, hc, i.2.1]; rfl
  unfold next; rw [bind_eq, c]; dsimp only; rw [bind_eq]; simp only [self_]; rcases s.1.first with _ | _ | m
  · rfl
  · dsimp only; rw [bind_eq]; simp only [self_]; rw [bind_eq]; simp only [low, uw]; rw [ite_eq_left (by rw [i.1]; decide), ite_eq_left i.1]; rfl
  · rfl
theorem uw_supplies (n : Nat) : Supplies uw n Iw Lw := ⟨fun s h => h, fun s g => by
  have l : Later Iw Lw s ({ s.1 with first := some none }, s.2) := ⟨⟨g.inv, g.closed, g.stream, g.pre, g.full, .inl rfl⟩, List.prefix_refl _, fun _ => rfl, id⟩
  refine ⟨_, l, rfl, ?_⟩
  rw [uw_next g.closed g.inv]; rcases g.first with hf | ⟨hf, _⟩
  · have : s = ({ s.1 with first := some none }, s.2) := by rw [← hf]
    rw [hf]; dsimp only; rw [← this, g.inv.2.2]; exact ⟨rfl, rfl⟩
  · rw [hf]; rfl⟩
def sw (first : Option Mem) (loaded : Bool := false) : Taf.TF Nat × Unit := ({ ar "r" with members := Lw, first := some first, loaded := loaded }, ())
theorem sw_good (f : Bool) (l : Bool) : Good Iw Lw (sw (if f = true then some (mk 0 "a") else none) l) := ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, List.prefix_refl _, fun _ => rfl, by cases f; exact .inl rfl; exact .inr ⟨rfl, List.cons_ne_nil _ _⟩⟩
theorem sw_law {f : ∀ {U F : Type}, WalkW U F → Nat → It → AM U F (Option (Option Mem) × It)} (H : IterLaw f) (b l : Bool) (k : Nat) : pulls (f uw 1) (List.replicate k id) .start (sw (if b = true then some (mk 0 "a") else none) l) = (List.range k).map fun i => .ok (Lw[i]?.map some) := by
  have := H Unit Nat uw 1 Iw Lw (uw_supplies 1) _ (sw_good b l) (List.replicate k id) fun a ha s g => by rw [List.eq_of_mem_replicate ha]; exact Later.refl g
  rwa [List.length_replicate] at this
/-- `__iter__`: the first member twice; only what next gives; the list of members from its second item in a loaded archive; None at the end as one more member -/
theorem iterLaw_wrong : (¬IterLaw fun W n it => do let r ← iterStep W n it; return (r.1, if r.2 = .walk 1 then .walk 0 else r.2)) ∧ (¬IterLaw fun W n it => do match ← next W n with | some m => return (some (some m), it) | none => return (none, .done)) ∧
    (¬IterLaw fun W n it => do if (← self_).loaded = true ∧ it = .start then stepAll 1 else iterStep W n it) ∧ ¬IterLaw fun W n it => do let r ← iterStep W n it; return (if r.1 = none then some none else r.1, r.2) :=
  ⟨fun H => absurd (sw_law H true false 2) (by decide +kernel), fun H => absurd (sw_law H false false 1) (by decide +kernel), fun H => absurd (sw_law H false true 1) (by decide +kernel), fun H => absurd (sw_law H false false 3) (by decide +kernel)⟩
/-- `getmember`: the first of the name; the name without '/' at once; a member of a prefix of the name -/
theorem lastLaw_wrong : (¬LastLaw fun W n name => do match (← getmembers W n).find? (·.ti.name = name) with | some m => return m | none => getmember W n name) ∧ (¬LastLaw fun W n name => getmember W n (bare name)) ∧ ¬LastLaw fun W n name => (do let s ← self_; match s.members.getLast? with | some m => return m | none => getmember W n name) := by
  refine ⟨fun H => ?_, fun H => ?_, fun H => ?_⟩
  · have h := (H Unit Nat uw 1 (cs "a") ({ ar "r" with members := [mk 0 "a", mk 1 "a"], loaded := true }, ()) rfl rfl).1 [mk 0 "a"] (mk 1 "a") [] rfl rfl (by simp); exact absurd h (by decide +kernel)
  · have h := (H Unit Nat uw 1 (cs "a/") ({ ar "r" with members := [mk 0 "a/", mk 1 "a"], loaded := true }, ()) rfl rfl).1 [] (mk 0 "a/") [mk 1 "a"] rfl rfl (by decide); exact absurd h (by decide +kernel)
  · have h := (H Unit Nat uw 1 (cs "a") ({ ar "r" with members := [mk 0 "a", mk 1 "b"], loaded := true }, ()) rfl rfl).1 [] (mk 0 "a") [mk 1 "b"] rfl rfl (by decide); exact absurd h (by decide +kernel)
end PyLean.TextLibs.Taf.Rw
