import PyLean.CoreLibs.UuidMod.ObjLaws

/-! A str that `UUID` takes need not have 32 hexadecimal digits. -/

namespace PyLean.CoreLibs.UuidMod

open PyLean PyLean.CoreLibs.Cli

/-- What is left of a str without the prefix, the braces and the dashes consists of hexadecimal digits, if `UUID` takes it. -/
def HexDigitsOnly : Prop := ∀ (h : PStr) (u : UUID), init { hex := some h } = .ok u → ∀ c ∈ cleanHex h, (48 ≤ c ∧ c ≤ 57) ∨ (65 ≤ c ∧ c ≤ 70) ∨ (97 ≤ c ∧ c ≤ 102)
theorem hexDigitsOnly_refuted : ¬ HexDigitsOnly := by
  intro h
  have h1 : init { hex := some (cs "1_345678-1234-5678-1234-567812345678") } = .ok ⟨0x1345678123456781234567812345678, .unknown⟩ := by
    refine (hexTaken _ _ .unknown).2 ⟨by decide, by decide, by decide, false, cs "1_345678123456781234567812345678", ⟨[], [], [], [], by decide, by simp [LongObj.Spaces], by simp [LongObj.Spaces], .inl ⟨rfl, rfl⟩, .plain (by decide), ?_⟩, by decide +kernel⟩
    have d2 : LongObj.DigitPart 16 (cs "345678123456781234567812345678") := LongObj.digitPart_of_all _ (by decide) (by decide)
    exact .us (by decide) d2
  have := h _ _ h1 95 (by decide)
  omega
end PyLean.CoreLibs.UuidMod
