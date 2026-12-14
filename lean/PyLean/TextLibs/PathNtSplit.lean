import PyLean.TextLibs.PathNtModel

/-! `ntpath._get_bothseps`, `isabs`, `split`, `basename` and `dirname`, whole bodies. -/

namespace PyLean.TextLibs.Path

open PyLean

set_option linter.unusedSimpArgs false

/-! ### `_get_bothseps` -/

/-- `isinstance(path, bytes)`. -/
def PathArg.isBytes : PathArg → Bool
  | .val ⟨true, _⟩ => true
  | _ => false

/-- `_get_bothseps(path)` is `b'\\/'` exactly when `path` is a `bytes`, and `'\\/'` for any other
object: a `str`, an `os.PathLike` (its `__fspath__` is not called, whatever it would return) or
anything else. -/
def NtBothsepsSpec : Prop :=
  ∀ a : PathArg, bothseps a = ⟨a.isBytes, [92, 47]⟩

theorem ntBothsepsSpec_proven : NtBothsepsSpec := by
  intro a
  cases a with
  | val v =>
    obtain ⟨isb, s⟩ := v
    cases isb <;> simp [bothseps, PathArg.isBytes]
  | fsp c r bad => simp [bothseps, PathArg.isBytes]
  | other c => simp [bothseps, PathArg.isBytes]

theorem contains_seps (c : Nat) : [92, 47].contains c = isSepN c := by
  unfold isSepN
  by_cases h1 : c = 92 <;> by_cases h2 : c = 47 <;> simp_all

/-! ### `isabs` -/

/-- An absolute Windows path: a drive letter, a colon and a separator, or two separators (UNC and
device paths). Separators are `\\` and `/`. -/
def ntAbs : List Nat → Bool
  | x :: y :: t => (y == 58 && t.head?.map isSepN == some true) || (isSepN x && isSepN y)
  | _ => false

def NtAbsShape (s : List Nat) : Prop := ntAbs s = true

/-- `ntpath.isabs`: the error of `os.fspath`, or, for the `str` or `bytes` it returns, whether the
path has a drive and a root or starts with two separators. -/
def NtIsabsSpec : Prop :=
  ∀ a : PathArg,
    (∀ e, fspath a = .error e → isabsN a = .error e) ∧
    (∀ v, fspath a = .ok v → ∃ b, isabsN a = .ok b ∧ (b = true ↔ NtAbsShape v.s))

theorem isabs_shape (s : List Nat) :
    (((toBack (s.take 3)).drop 1).take 2 == [58, 92] || (toBack (s.take 3)).take 2 == [92, 92]) = true ↔
      NtAbsShape s := by
  match s with
  | [] => simp [toBack, NtAbsShape, ntAbs]
  | [a] => simp [toBack, NtAbsShape, ntAbs]
  | [a, b] =>
    simp only [NtAbsShape, ntAbs, toBack, isSepN]
    by_cases ha : a = 47 <;> by_cases ha2 : a = 92 <;> by_cases hb : b = 47 <;> by_cases hb2 : b = 92 <;>
      simp_all [isSepN]
  | a :: b :: c :: t =>
    simp only [NtAbsShape, ntAbs, toBack, isSepN]
    by_cases ha : a = 47 <;> by_cases ha2 : a = 92 <;> by_cases hb : b = 47 <;> by_cases hb2 : b = 92 <;>
      by_cases hb3 : b = 58 <;> by_cases hc : c = 47 <;> by_cases hc2 : c = 92 <;> simp_all [isSepN]

theorem ntIsabsSpec_proven : NtIsabsSpec := by
  intro a
  refine ⟨fun e h => ?_, fun v h => ?_⟩
  · simp [isabsN, h, bind, Except.bind]
  · refine ⟨_, ?_, isabs_shape v.s⟩
    simp only [isabsN, h, bind, Except.bind, pure, Except.pure]

/-! ### `split`, `basename`, `dirname` -/

theorem splitScan_spec (seps p : List Nat) : ∀ fuel i, i ≤ p.length → i ≤ fuel →
    splitScan seps p fuel i ≤ i ∧
    (∀ k (hk : k < p.length), splitScan seps p fuel i ≤ k → k < i → seps.contains p[k] = false) ∧
    (splitScan seps p fuel i = 0 ∨
      ∃ h : splitScan seps p fuel i - 1 < p.length, seps.contains p[splitScan seps p fuel i - 1] = true) := by
  intro fuel
  induction fuel with
  | zero =>
    intro i hi hf
    have : i = 0 := by omega
    subst this
    simp [splitScan]
  | succ fuel ih =>
    intro i hi hf
    by_cases h : (i != 0 && !seps.contains (p.getD (i - 1) 0)) = true
    · have hs : splitScan seps p (fuel + 1) i = splitScan seps p fuel (i - 1) := by
        simp only [splitScan, h, if_true]
      rw [hs]
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at h
      obtain ⟨h0, hc⟩ := h
      obtain ⟨a1, a2, a3⟩ := ih (i - 1) (by omega) (by omega)
      refine ⟨by omega, fun k hk h1 h2 => ?_, a3⟩
      by_cases hk2 : k < i - 1
      · exact a2 k hk h1 hk2
      · have : k = i - 1 := by omega
        subst this
        simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk] using hc
    · have hs : splitScan seps p (fuel + 1) i = i := by
        simp only [splitScan]
        rw [if_neg h]
      rw [hs]
      refine ⟨Nat.le_refl _, fun k hk h1 h2 => by omega, ?_⟩
      by_cases h0 : i = 0
      · exact .inl h0
      · refine .inr ⟨by omega, ?_⟩
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', not_and,
          Bool.not_eq_false] at h
        have := h h0
        simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i - 1 < p.length by omega)] using this

theorem rstrip_shape (q : Nat → Bool) (l : List Nat) :
    ∃ w, l = rstrip q l ++ w ∧ (∀ c ∈ w, q c = true) ∧
      (rstrip q l = [] ∨ ∃ c, (rstrip q l).getLast? = some c ∧ q c = false) := by
  refine ⟨(l.reverse.takeWhile q).reverse, ?_, ?_, ?_⟩
  · have := congrArg List.reverse (List.takeWhile_append_dropWhile (p := q) (l := l.reverse))
    simp only [List.reverse_append, List.reverse_reverse] at this
    rw [rstrip]
    exact this.symm
  · intro c hc
    rw [List.mem_reverse] at hc
    exact List.all_eq_true.1 List.all_takeWhile c hc
  · rw [rstrip]
    cases hd : l.reverse.dropWhile q with
    | nil => exact .inl rfl
    | cons x xs =>
      refine .inr ⟨x, by simp, ?_⟩
      have := List.head?_dropWhile_not q l.reverse
      rw [hd] at this
      simpa using this

/-- The tail of `split`: `T` is what follows the last separator of the part `t` after the drive and
root (all of `t` if it has none). -/
def NtTailShape (s T : List Nat) : Prop :=
  ∃ h, (splitrootN s).2.2 = h ++ T ∧ (∀ c ∈ T, isSepN c = false) ∧
    (h = [] ∨ ∃ c, h.getLast? = some c ∧ isSepN c = true)

/-- The head of `split`: `H` is the drive and root, then the part of `t` up to its last separator
with every trailing separator removed. -/
def NtHeadShape (s H : List Nat) : Prop :=
  ∃ h T h' w, (splitrootN s).2.2 = h ++ T ∧ (∀ c ∈ T, isSepN c = false) ∧
    (h = [] ∨ ∃ c, h.getLast? = some c ∧ isSepN c = true) ∧
    h = h' ++ w ∧ (∀ c ∈ w, isSepN c = true) ∧ (h' = [] ∨ ∃ c, h'.getLast? = some c ∧ isSepN c = false) ∧
    H = (splitrootN s).1 ++ (splitrootN s).2.1 ++ h'

theorem split_parts (s : List Nat) (i : Nat) (a1 : i ≤ (splitrootN s).2.2.length)
    (a2 : ∀ k (hk : k < (splitrootN s).2.2.length), i ≤ k → [92, 47].contains (splitrootN s).2.2[k] = false)
    (a3 : i = 0 ∨ ∃ h : i - 1 < (splitrootN s).2.2.length, [92, 47].contains (splitrootN s).2.2[i - 1] = true) :
    NtTailShape s ((splitrootN s).2.2.drop i) ∧
    NtHeadShape s ((splitrootN s).1 ++ (splitrootN s).2.1 ++ rstrip [92, 47].contains ((splitrootN s).2.2.take i)) := by
  unfold NtTailShape NtHeadShape
  generalize (splitrootN s).2.2 = p at *
  have hT : ∀ c ∈ p.drop i, isSepN c = false := by
    intro c hc
    obtain ⟨k, hk, h1⟩ := List.getElem_of_mem hc
    have hk' : k < p.length - i := by simpa using hk
    have h2 : p[i + k]'(by omega) = c := by simpa using h1
    have := a2 (i + k) (by omega) (by omega)
    rw [h2, contains_seps] at this
    exact this
  have hh : p.take i = [] ∨ ∃ c, (p.take i).getLast? = some c ∧ isSepN c = true := by
    by_cases hi : i = 0
    · left
      subst hi
      simp
    · rcases a3 with h0 | ⟨hl, hc⟩
      · exact absurd h0 hi
      right
      refine ⟨p[i - 1], ?_, by rw [← contains_seps]; exact hc⟩
      rw [List.getLast?_eq_getElem?]
      simp only [List.length_take]
      rw [List.getElem?_take]
      have e : min i p.length - 1 = i - 1 := by omega
      rw [e, if_pos (by omega), List.getElem?_eq_getElem]
  have hsplit : p = p.take i ++ p.drop i := (List.take_append_drop _ _).symm
  refine ⟨⟨p.take i, hsplit, hT, hh⟩, ?_⟩
  obtain ⟨w, hw1, hw2, hw3⟩ := rstrip_shape [92, 47].contains (p.take i)
  refine ⟨p.take i, p.drop i, _, w, hsplit, hT, hh, hw1, ?_, ?_, rfl⟩
  · intro c hc
    rw [← contains_seps]
    exact hw2 c hc
  · rcases hw3 with h | ⟨c, h1, h2⟩
    · exact .inl h
    · exact .inr ⟨c, h1, by rw [← contains_seps]; exact h2⟩

theorem split_shape (s : List Nat) :
    let p := (splitrootN s).2.2
    let i := splitScan [92, 47] p p.length p.length
    NtTailShape s (p.drop i) ∧
    NtHeadShape s ((splitrootN s).1 ++ (splitrootN s).2.1 ++ rstrip [92, 47].contains (p.take i)) := by
  intro p i
  obtain ⟨a1, a2, a3⟩ := splitScan_spec [92, 47] p p.length p.length (Nat.le_refl _) (Nat.le_refl _)
  exact split_parts s i a1 (fun k hk h1 => a2 k hk h1 hk) a3

/-- `ntpath.split`: the error of `os.fspath`, or, for the `str` or `bytes` it returns, a pair of
that kind: the head (drive, root, and the rest up to the last separator without trailing
separators) and the tail (everything after the last separator, past the drive and root). -/
def NtSplitSpec : Prop :=
  ∀ a : PathArg,
    (∀ e, fspath a = .error e → splitNt a = .error e) ∧
    (∀ v, fspath a = .ok v → ∃ H T, splitNt a = .ok (⟨v.isb, H⟩, ⟨v.isb, T⟩) ∧
      NtHeadShape v.s H ∧ NtTailShape v.s T)

theorem splitNt_ok (a : PathArg) (v : PV) (h : fspath a = .ok v) :
    splitNt a = .ok (⟨v.isb, (splitrootN v.s).1 ++ (splitrootN v.s).2.1 ++
        rstrip [92, 47].contains ((splitrootN v.s).2.2.take
          (splitScan [92, 47] (splitrootN v.s).2.2 (splitrootN v.s).2.2.length (splitrootN v.s).2.2.length))⟩,
      ⟨v.isb, (splitrootN v.s).2.2.drop
          (splitScan [92, 47] (splitrootN v.s).2.2 (splitrootN v.s).2.2.length (splitrootN v.s).2.2.length)⟩) := by
  obtain ⟨isb, s⟩ := v
  cases isb <;> simp [splitNt, h, bind, Except.bind, pure, Except.pure, bothseps]

theorem ntSplitSpec_proven : NtSplitSpec := by
  intro a
  refine ⟨fun e h => by simp [splitNt, h, bind, Except.bind], fun v h => ?_⟩
  obtain ⟨h1, h2⟩ := split_shape v.s
  exact ⟨_, _, splitNt_ok a v h, h2, h1⟩

/-- `ntpath.basename`: the error of `os.fspath`, or the tail of `split`, of the same kind. -/
def NtBasenameSpec : Prop :=
  ∀ a : PathArg,
    (∀ e, fspath a = .error e → basenameNt a = .error e) ∧
    (∀ v, fspath a = .ok v → ∃ T, basenameNt a = .ok ⟨v.isb, T⟩ ∧ NtTailShape v.s T)

theorem ntBasenameSpec_proven : NtBasenameSpec := by
  intro a
  refine ⟨fun e h => by simp [basenameNt, splitNt, h, bind, Except.bind], fun v h => ?_⟩
  obtain ⟨h1, _⟩ := split_shape v.s
  refine ⟨_, ?_, h1⟩
  simp [basenameNt, splitNt_ok a v h, bind, Except.bind, pure, Except.pure]

/-- `ntpath.dirname`: the error of `os.fspath`, or the head of `split`, of the same kind. -/
def NtDirnameSpec : Prop :=
  ∀ a : PathArg,
    (∀ e, fspath a = .error e → dirnameNt a = .error e) ∧
    (∀ v, fspath a = .ok v → ∃ H, dirnameNt a = .ok ⟨v.isb, H⟩ ∧ NtHeadShape v.s H)

theorem ntDirnameSpec_proven : NtDirnameSpec := by
  intro a
  refine ⟨fun e h => by simp [dirnameNt, splitNt, h, bind, Except.bind], fun v h => ?_⟩
  obtain ⟨_, h2⟩ := split_shape v.s
  refine ⟨_, ?_, h2⟩
  simp [dirnameNt, splitNt_ok a v h, bind, Except.bind, pure, Except.pure]

end PyLean.TextLibs.Path
