import PyLean.Pickle.CW.SaveWrong
import PyLean.Pickle.CW.Wrong

/-! Modules/_pickle.c, CPython 3.15.2: three short bodies of the C pickler with their laws and wrong functions. -/

namespace PyLean.Pickle.CW
open PyLean

/-- Each `Pickler.memo` is a proxy of this pickler, so what it clears is this pickler's memo. The body only makes it. -/
def GetMemoLaw (f : Nat → Proxy) : Prop := ∀ p, (f p).pickler = p ∧ ∀ h t, h p = some t → proxyClear h (f p) = upd h p (some (clearTable t))
theorem getMemo_law : GetMemoLaw getMemo := fun p => ⟨rfl, fun h t e => by simp only [proxyClear, getMemo, e]⟩
/-- Always the first pickler -/
def wGm1 : Nat → Proxy := fun _ => ⟨0⟩
/-- Another pickler -/
def wGm2 : Nat → Proxy := fun p => ⟨p + 1⟩
/-- The address in 8 bits -/
def wGm3 : Nat → Proxy := fun p => ⟨p % 256⟩
theorem wGm1_no : ¬GetMemoLaw wGm1 := fun h => absurd (h 1).1 (by decide)
theorem wGm2_no : ¬GetMemoLaw wGm2 := fun h => absurd (h 1).1 (by decide)
theorem wGm3_no : ¬GetMemoLaw wGm3 := fun h => absurd (h 256).1 (by decide)

/-- `batch_dict_exact`, :3628-3635: `batch_dict_exact_impl` between the two macros of a critical section, which do nothing in a build with the GIL -/
def dictExact {ω : Type} (impl : Nat → Step ω) (o : Nat) : Step ω := fun w s =>
  let ret := impl o w s
  ret
abbrev DictExact := ∀ {ω : Type}, (Nat → Step ω) → Nat → Step ω
/-- The other function is called once, with this dict, and its outcome is the outcome, also an exception. -/
def DictCallLaw (f : DictExact) : Prop := ∀ (ω : Type) (impl : Nat → Step ω) o w s, f impl o w s = impl o w s
theorem dictCall_law : DictCallLaw @dictExact := fun _ _ _ _ _ => rfl
/-- Called twice -/
def wDx1 : DictExact := fun impl o => seq [impl o, impl o]
/-- An exception is dropped. -/
def wDx2 : DictExact := fun impl o w s => (.ok (), (impl o w s).2)
/-- Another dict -/
def wDx3 : DictExact := fun impl _ => impl 0
theorem wDx1_no : ¬DictCallLaw @wDx1 := fun h => absurd (congrArg ob (h S lg 1 (w1 1 1 0) s0)) (by decide +kernel)
theorem wDx2_no : ¬DictCallLaw @wDx2 := fun h => absurd (congrArg ob (h S (fun _ => fail (.user 1)) 1 (w1 1 1 0) s0)) (by decide +kernel)
theorem wDx3_no : ¬DictCallLaw @wDx3 := fun h => absurd (congrArg ob (h S lg 1 (w1 1 1 0) s0)) (by decide +kernel)
end PyLean.Pickle.CW
