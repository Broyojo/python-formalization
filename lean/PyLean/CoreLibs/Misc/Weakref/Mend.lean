import PyLean.CoreLibs.Misc.Weakref.PropsWvd

/-! `WeakValueDictionary.__delitem__`, Lib/weakref.py:122-123, CPython 3.15.2. -/

namespace PyLean.CoreLibs.Misc.Weakref.WVD.Mend

open PyLean PyLean.CoreLibs.Misc.Weakref PyLean.CoreLibs.Misc.Weakref.WVD

/-- `del d[k]`. When the lookup finds the entry at place `i`, live or dead, it succeeds and exactly this entry
goes; without one it is `KeyError(k)`; an exception of the lookup passes. For keys compared by identity
the outcome is told by the keys alone. -/
def DelOf (del : {K : Type} → [DecidableEq K] → KOps K → ReprK K → WVD K → K → Py (WVD K)) : Prop :=
  ∀ (K : Type) [DecidableEq K] (ops : KOps K) (r : ReprK K) (d : WVD K) (k : K),
    (∀ i x, pLookup ops d.data k = .ok (some (i, x)) → del ops r d k = .ok { d with data := delAt d.data i }) ∧
    (pLookup ops d.data k = .ok none → del ops r d k = .error (.keyError (r k))) ∧
    (∀ e, pLookup ops d.data k = .error e → del ops r d k = .error e) ∧
    (Plain ops →
      ((dGet (strip d.data) k).isSome = true → ∃ d', del ops r d k = .ok d' ∧ strip d'.data = dDel (strip d.data) k) ∧
      (dGet (strip d.data) k = none → del ops r d k = .error (.keyError (r k))))

def Del : Prop := DelOf fun ops r d k => delitem ops r d k

theorem del_proven : Del := by
  intro K _ ops r d k
  refine ⟨fun i x h => by simp [delitem, pDel, h], fun h => by simp [delitem, pDel, h],
    fun e h => by simp [delitem, pDel, h], fun hp => ?_⟩
  have hd := pDel_plain hp (.keyError (r k)) d.data k
  refine ⟨fun h => ?_, fun h => by simp [delitem, hd.1 h]⟩
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨d', h1, h2⟩ := hd.2 x hx
  exact ⟨{ d with data := d' }, by simp [delitem, h1], h2⟩

def nops : KOps Nat where
  hash _ := .ok 1
  eq a b := .ok (a == b)
  tn _ := "x"

theorem nops_plain : Plain nops := ⟨fun _ => ⟨1, rfl⟩, fun a b h => by simp [nops, h]⟩

/-- One entry, with the key 7. -/
def one : WVD Nat := { data := [(7, 1, ⟨0, false, 7⟩)], eager := false }

theorem one_present : (dGet (strip one.data) 7).isSome = true := by decide

/-- Always KeyError (the review's), the entry left, the dict emptied, silence for a missing key. -/
theorem always_wrong : ¬ DelOf (fun _ r _ k => .error (.keyError (r k))) := fun h => by
  obtain ⟨_, h1, _⟩ := ((h Nat nops (fun _ => "7") one 7).2.2.2 nops_plain).1 one_present
  cases h1
theorem leaves_wrong : ¬ DelOf (fun ops r d k => (delitem ops r d k).map fun _ => d) := fun h => by
  obtain ⟨d', h1, h2⟩ := ((h Nat nops (fun _ => "7") one 7).2.2.2 nops_plain).1 one_present
  cases h1
  exact absurd (congrArg List.length h2) (by decide)
def two : WVD Nat := { data := [(7, 1, ⟨0, false, 7⟩), (8, 1, ⟨1, false, 8⟩)], eager := false }
theorem clears_wrong : ¬ DelOf (fun ops r d k => (delitem ops r d k).map fun d => { d with data := [] }) := fun h => by
  obtain ⟨d', h1, h2⟩ := ((h Nat nops (fun _ => "7") two 7).2.2.2 nops_plain).1 (by decide)
  cases h1
  exact absurd (congrArg List.length h2) (by decide)
theorem silent_wrong : ¬ DelOf (fun ops r d k => match delitem ops r d k with | .error (.keyError _) => .ok d | x => x) := fun h => by
  have h1 := ((h Nat nops (fun _ => "9") one 9).2.2.2 nops_plain).2 (by decide)
  cases h1

end PyLean.CoreLibs.Misc.Weakref.WVD.Mend
