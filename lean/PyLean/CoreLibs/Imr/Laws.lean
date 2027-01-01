import PyLean.CoreLibs.Imr.Model

/-! What the function of Imr does (Python/import.c, CPython 3.15.2) -/

namespace PyLean.CoreLibs.Imr
open PyLean.CoreLibs.Flp (T cs)

/-- From a on, tb_next leads through these traceback objects, in this order, to the end. -/
def Chain {B : Type} (next : B → Option B) (a : Option B) : List B → Prop
  | [] => a = none
  | b :: l => a = some b ∧ Chain next (next b) l

section
variable {E B : Type} (W : World E B)
/-- The frame runs code of importlib. -/
def Lib (b : B) : Prop := W.filename b = cs "<frozen importlib._bootstrap>" ∨ W.filename b = cs "<frozen importlib._bootstrap_external>"
instance (b : B) : Decidable (Lib W b) := inferInstanceAs (Decidable (_ ∨ _))
/-- The first of these entries goes: it is one of importlib, and the exception is an ImportError, or it is _call_with_frames_removed(), or the next entry goes. -/
def Goes (importError : Bool) : List B → Prop
  | [] => False
  | b :: l => Lib W b ∧ (importError = true ∨ W.name b = cs "_call_with_frames_removed" ∨ Goes importError l)
instance decGoes (i : Bool) : (l : List B) → Decidable (Goes W i l)
  | [] => inferInstanceAs (Decidable False)
  | _ :: l => haveI := decGoes i l; inferInstanceAs (Decidable (_ ∧ (_ ∨ _ ∨ _)))
/-- The entries that stay -/
def stay (importError : Bool) : List B → List B
  | [] => []
  | b :: l => if Goes W importError (b :: l) then stay importError l else b :: stay importError l
end

structure Fns where
  trim : ∀ {E B : Type} [DecidableEq E] [DecidableEq B], World E B → Nat → St E B → St E B
def fns : Fns := ⟨fun W => trim_ W⟩

structure Law (F : Fns) : Prop where
  nothing : ∀ {E B : Type} [DecidableEq E] [DecidableEq B] (W : World E B) n s, s.exc = none ∨ W.verbose ≠ 0 → F.trim W n s = s
  trim : ∀ {E B : Type} [DecidableEq E] [DecidableEq B] (W : World E B) n s e l, s.exc = some e → W.verbose = 0 → Chain s.next (s.tb e) l → l.length ≤ n →
    let r := F.trim W n s; let kept := stay W (W.isImportError e) l
    r.exc = some e ∧ Chain r.next (r.tb e) kept ∧ (∀ x, x ≠ e → r.tb x = s.tb x) ∧ ∀ b, b ∉ kept → r.next b = s.next b
end PyLean.CoreLibs.Imr
