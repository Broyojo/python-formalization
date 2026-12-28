import PyLean.TextLibs.Dom.TreeEntry
import PyLean.TextLibs.Dom.Text

/-! What the methods of CharacterData do to the text -/

namespace PyLean.TextLibs.Dom

open PyLean PyLean.CoreLibs.Cli

/-- The three texts of the errors, in the order of the tests: a negative offset, one that is not before the end, a negative count -/
def Bad (off : Int) (len : Nat) (count : Int) (e : E) : Prop :=
  (off < 0 ∧ e = err "IndexSizeErr" "offset cannot be negative") ∨
  (0 ≤ off ∧ (len : Int) ≤ off ∧ e = err "IndexSizeErr" "offset cannot be beyond end of data") ∨
  (0 ≤ off ∧ off < len ∧ count < 0 ∧ e = err "IndexSizeErr" "count cannot be negative")

/-- The data of node n are a ++ m ++ b, where a has `off` characters and m has `count`, or all that there are up to the end if they are fewer. -/
def Cut (h : H) (n : Nat) (off count : Int) (a m b : T) : Prop :=
  (h.nd n).data = a ++ m ++ b ∧ (a.length : Int) = off ∧ ((m.length : Int) = count ∨ ((m.length : Int) < count ∧ b = []))

/-- `substringData` gives m, `deleteData` takes it out, `replaceData` puts arg in its place, `insertData` puts arg before it; nothing else of any node changes. -/
def DataLaw : Prop := ∀ (h : H) (n : Nat) (off count : Int) (arg : T),
  (∀ e, Bad off (h.nd n).data.length count e → substringData n off count h = (.error e, h) ∧ deleteData n off count h = (.error e, h) ∧ replaceData n off count arg h = (.error e, h)) ∧
  (∀ e, Bad off (h.nd n).data.length 0 e → insertData n off arg h = (.error e, h)) ∧
  (∀ a m b, Cut h n off count a m b → off < (h.nd n).data.length →
    substringData n off count h = (.ok m, h) ∧ deleteData n off count h = (.ok (), h.sData n (a ++ b)) ∧
    replaceData n off count arg h = (.ok (), h.sData n (if count = 0 then a ++ b else a ++ arg ++ b)) ∧
    insertData n off arg h = (.ok (), h.sData n (a ++ arg ++ m ++ b))) ∧
  (0 ≤ off → off < (h.nd n).data.length → 0 ≤ count → ∃ a m b, Cut h n off count a m b) ∧
  appendData n arg h = (.ok (), h.sData n ((h.nd n).data ++ arg))

theorem sData_same (h : H) (n : Nat) : h.sData n (h.nd n).data = h := by
  cases h; simp only [H.sData, H.upd, H.mk.injEq, and_true]; funext j; split <;> simp_all

theorem dataLaw_proven : DataLaw := by
  intro h n off count arg
  refine ⟨?_, ?_, ?_, ?_, rfl⟩
  · rintro e (⟨h1, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨h1, h2, h3, rfl⟩)
    · simp [substringData, deleteData, replaceData, offsetOk, h1, indexErr]
    · simp [substringData, deleteData, replaceData, offsetOk, h2, Int.not_lt.2 h1, indexErr]
    · simp [substringData, deleteData, replaceData, offsetOk, Int.not_le.2 h2, Int.not_lt.2 h1, h3, indexErr]
  · rintro e (⟨h1, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨h1, h2, h3, rfl⟩)
    · simp [insertData, offsetOk, h1, indexErr]
    · simp [insertData, offsetOk, h2, Int.not_lt.2 h1, indexErr]
    · omega
  · rintro a m b ⟨c1, c2, c3⟩ hl
    have hc : ¬ count < 0 := by omega
    have ho : offsetOk off (h.nd n).data = none := by
      unfold offsetOk; rw [if_neg (by omega), if_neg (by omega)]
    have ha : off.toNat = a.length := by omega
    have u : upto (h.nd n).data off = a := by unfold upto; rw [ha, c1, List.append_assoc]; simp
    have f0 : from_ (h.nd n).data off = m ++ b := by unfold from_; rw [ha, c1, List.append_assoc]; simp
    have f1 : from_ (h.nd n).data (off + count) = b := by
      unfold from_
      rcases c3 with c3 | ⟨c3, rfl⟩
      · have : (off + count).toNat = (a ++ m).length := by simp; omega
        rw [this, c1]; simp
      · apply List.drop_eq_nil_of_le; rw [c1]; simp; omega
    have s1 : upto (h.nd n).data (off + count) = a ++ m := by
      unfold upto
      rcases c3 with c3 | ⟨c3, rfl⟩
      · have : (off + count).toNat = (a ++ m).length := by simp; omega
        rw [this, c1]; exact List.take_left' rfl
      · rw [c1, List.append_nil]; apply List.take_of_length_le; simp; omega
    have z : count = 0 → m = [] := fun h0 => by
      rcases c3 with c3 | ⟨c3, _⟩
      · exact List.length_eq_zero_iff.1 (by omega)
      · omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold substringData; rw [ho]; simp only [if_neg hc, s1]; unfold from_; rw [ha]; simp
    · unfold deleteData; rw [ho]; simp only [if_neg hc, u, f1]
      by_cases h0 : count = 0
      · have : a ++ b = (h.nd n).data := by rw [c1, z h0]; simp
        rw [if_neg (by simp [h0]), this, sData_same]
      · rw [if_pos h0]
    · unfold replaceData; rw [ho]; simp only [if_neg hc, u, f1]
      by_cases h0 : count = 0
      · have : a ++ b = (h.nd n).data := by rw [c1, z h0]; simp
        rw [if_neg (by simp [h0]), if_pos h0, this, sData_same]
      · rw [if_pos h0, if_neg h0]
    · unfold insertData; rw [ho]; simp only [u, f0]
      by_cases h0 : arg = []
      · have : a ++ arg ++ m ++ b = (h.nd n).data := by rw [c1, h0]; simp
        rw [if_neg (by simp [h0]), this, sData_same]
      · rw [if_pos h0]; simp [List.append_assoc]
  · intro h1 h2 h3
    refine ⟨(h.nd n).data.take off.toNat, ((h.nd n).data.drop off.toNat).take count.toNat, ((h.nd n).data.drop off.toNat).drop count.toNat, ?_, ?_, ?_⟩
    · rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
    · simp; omega
    · simp only [List.length_take, List.length_drop]
      by_cases hh : count.toNat ≤ (h.nd n).data.length - off.toNat
      · left; omega
      · right; refine ⟨by omega, ?_⟩
        apply List.drop_eq_nil_of_le; simp; omega
end PyLean.TextLibs.Dom
