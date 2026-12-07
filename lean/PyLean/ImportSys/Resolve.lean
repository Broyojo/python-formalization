import PyLean.ImportSys.MLemmas

/-!
Relative name resolution: importlib's `_resolve_name` (`package.rsplit('.', level - 1)`) and
C's `resolve_name` loop (repeated `PyUnicode_FindChar` backwards) compute the same base package.
-/

namespace PyLean.ImportSys

theorem rfindChar_lt {c : Char} : ∀ {t : List Char} {d : Nat}, rfindChar c t = some d → d < t.length
  | [], _, h => by simp [rfindChar] at h
  | x :: xs, d, h => by
    simp only [rfindChar] at h
    cases hr : rfindChar c xs with
    | some i =>
      rw [hr] at h; simp at h; subst h
      have := rfindChar_lt hr; simp; omega
    | none =>
      rw [hr] at h; simp at h
      rcases h with ⟨_, rfl⟩; simp

def beyondTop : Exc := .importError "attempted relative import beyond top-level package"

/-- The C loop after `k` steps from `last_dot = e` against `rsplit('.', k)` of `pkg[:e]`: both
succeed (with the same base) or both fail. -/
theorem levelUp_spec (pkg : List Char) : ∀ (k e : Nat), e ≤ pkg.length →
    (∃ d, levelUp pkg e k = pure d ∧ (rsplitChar '.' (pkg.take e) k).length = k + 1 ∧
        (rsplitChar '.' (pkg.take e) k).headD [] = pkg.take d) ∨
    (levelUp pkg e k = raise beyondTop ∧ (rsplitChar '.' (pkg.take e) k).length < k + 1) := by
  intro k
  induction k with
  | zero => intro e _; left; exact ⟨e, rfl, by simp [rsplitChar], by simp [rsplitChar]⟩
  | succ k ih =>
    intro e he
    cases hr : rfindChar '.' (pkg.take e) with
    | none =>
      right
      refine ⟨by simp [levelUp, hr, beyondTop], by simp [rsplitChar, hr]⟩
    | some d =>
      have hd := rfindChar_lt hr
      simp only [List.length_take] at hd
      have hde : d ≤ pkg.length := by omega
      have htk : (pkg.take e).take d = pkg.take d := by
        rw [List.take_take]; congr 1; omega
      have hl : levelUp pkg e (k + 1) = levelUp pkg d k := by simp [levelUp, hr]
      have hs : rsplitChar '.' (pkg.take e) (k + 1) =
          rsplitChar '.' (pkg.take d) k ++ [(pkg.take e).drop (d + 1)] := by
        simp [rsplitChar, hr, htk]
      rcases ih d hde with ⟨d', h1, h2, h3⟩ | ⟨h1, h2⟩
      · left
        refine ⟨d', by rw [hl, h1], by rw [hs]; simp [h2], ?_⟩
        rw [hs]
        cases hx : rsplitChar '.' (pkg.take d) k with
        | nil => rw [hx] at h2; simp at h2
        | cons y ys => rw [hx] at h3; simpa using h3
      · right
        refine ⟨by rw [hl, h1], by rw [hs]; simp; omega⟩

/-- `_resolve_name(name, package, level)` (`Lib/importlib/_bootstrap.py:1131-1137`) and the part
of C's `resolve_name` after the package is known (`Python/import.c:3872-3898`) return the same
absolute name, or raise the same `ImportError` with the same message, for every `name`, every
non-empty `package` and every `level` with `1 <= level <= INT_MAX`. Preconditions: importlib calls
`_resolve_name` only after `_sanity_check` refused an empty package and a level below 1; C's
`level` is a C `int`. -/
def ResolveNameTwins : Prop :=
  ∀ (name package : String) (level : Int), 1 ≤ level → level ≤ intMax → package ≠ "" →
    resolveName name package level = resolveTail name package level

theorem resolveNameTwins_proven : ResolveNameTwins := by
  intro name package level h1 h2 hp
  have hlen : package.length ≠ 0 := fun h => hp (String.length_eq_zero_iff.mp h)
  have hov : ¬ (level - 1 > ssizeMax) := by simp [ssizeMax, intMax] at *; omega
  have hpl : package.length = package.toList.length := String.length_toList.symm
  funext h
  simp only [resolveName, resolveTail, hov, if_false, hlen, beq_iff_eq]
  have hk : ((level - 1).toNat : Int) = level - 1 := Int.toNat_of_nonneg (by omega)
  generalize hkk : (level - 1).toNat = k at *
  rcases levelUp_spec package.toList k package.length (by omega) with
    ⟨d, hl, hlen2, hhead⟩ | ⟨hl, hlen2⟩
  · rw [hpl] at hlen2 hhead; simp only [List.take_length] at hlen2 hhead
    have : ¬ ((rsplitChar '.' package.toList k).length : Int) < level := by
      rw [hlen2]; push_cast; omega
    rw [hl]
    simp only [this, if_false]
    simp [bind_apply, ← hhead, List.headD_eq_head?_getD]
  · rw [hpl] at hlen2; simp only [List.take_length] at hlen2
    have : ((rsplitChar '.' package.toList k).length : Int) < level := by omega
    rw [hl]
    simp only [this, if_true]
    simp [bind_apply, beyondTop]

end PyLean.ImportSys
