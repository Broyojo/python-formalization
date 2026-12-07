import PyLean.Binary64.OpenProps
import PyLean.Binary64.QuoremProof
import PyLean.Binary64.B2dProof
import PyLean.Binary64.D2bProof
import PyLean.Binary64.RatioEq

/-!
Proofs of three `OpenProps` statements about dtoa.c's Bigint helpers, `QuoremSpec`, `B2dSpec` and
`D2bSpec`, and of `RatioBoundNear`, the bound of `RatioBound` when `|k| <= 1000`. `RatioBound` itself
stays open (`RatioGap` says why). The work is in `QuoremProof`, `B2dProof`, `D2bProof` and `RatioEq`
in this directory, written while proving that marshal's `w_float_str` writes ASCII; this file
connects it to the `OpenProps` statements.
-/

namespace PyLean.Binary64

theorem limbs32_reverse_getD {x : List Nat} (h : Limbs32 x) (i : Nat) :
    x.reverse.getD i 0 < 2 ^ 32 := by
  rw [List.getD_eq_getElem?_getD]
  cases hv : x.reverse[i]? with
  | none => simp
  | some v =>
    obtain ⟨hi, hv'⟩ := List.getElem?_eq_some_iff.1 hv
    have hm : v ∈ x.reverse := hv' ▸ List.getElem_mem hi
    simp only [Option.getD_some]
    exact h v (List.mem_reverse.1 hm)

theorem limbs32_getLastD {x : List Nat} (h : Limbs32 x) : x.getLastD 0 < 2 ^ 32 := by
  rw [List.getLastD_eq_getLast?]
  cases hv : x.getLast? with
  | none => simp
  | some v =>
    obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.1 hv
    simp only [Option.getD_some]
    exact h v (by rw [hys]; simp)

theorem quoremSpec_proven : QuoremSpec := quoremSpecFixed_proven

theorem b2dSpec_proven : B2dSpec := fun a ha =>
  b2dSpecFixed_proven a (limbs32_getLastD ha) (limbs32_reverse_getD ha 1)
    (limbs32_reverse_getD ha 2)

/-- `RatioBound` for 32-bit limbs (a `ULong` in C), nonzero top limbs (C keeps a nonzero Bigint
trimmed), and a scale `k = ka - kb + 32 * (a->wds - b->wds)` (dtoa.c:1095) with `|k| <= 1000`.
The bound on `k` is not a documented precondition of `ratio`, so this does not settle the entry
`dtoa-ratio`: what is missing is that its one caller (dtoa.c:1978) keeps `|k| <= 1000`. -/
def RatioBoundNear : Prop :=
  ∀ a b : Bigint, Limbs32 a.x → Limbs32 b.x → a.top ≠ 0 → b.top ≠ 0 →
    ((b2d a).2 - ((b2d b).2 : Int) + 32 * ((a.wds : Int) - b.wds)).natAbs ≤ 1000 →
    Rat.abs ((ratio a b).toRat - (a.val : Rat) / b.val) ≤
      5 / 2 * pw (ratio a b).lsbExp

theorem ratioBoundNear_proven : RatioBoundNear := by
  intro a b ha hb hta htb hk
  have ea : (b2d a).2 = 32 - hi0bits a.top := (b2dSpec_proven a ha).2
  have eb : (b2d b).2 = 32 - hi0bits b.top := (b2dSpec_proven b hb).2
  rw [ea, eb] at hk
  exact ratio_bound_fixed a b ha hb (Nat.pos_of_ne_zero hta)
    (Nat.pos_of_ne_zero htb) _ rfl (by omega) (by omega)

end PyLean.Binary64
