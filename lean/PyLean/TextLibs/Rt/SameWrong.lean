import PyLean.TextLibs.Rt.Same

/-! Wrong functions for the laws of Same.lean, each with actual files for which its result is another one -/

set_option linter.unusedVariables false
set_option maxRecDepth 100000
namespace PyLean.TextLibs.Rt.Fr

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb
open PyLean.TextLibs.Rt hiding unmodelled see

local macro "no" h:term : term => `(absurd $h (by decide +kernel))
def yes (r : Except PyExc V × Heap) : Option Bool := match r.1 with | .ok (.bool b) => some b | _ => none
def reg (t : Int) (d : T) : File := ⟨0o100644, t, d⟩
/-- The files `a` and `b` -/
def two (a b : File) : Disk := fun t => if t = [97] then some a else if t = [98] then some b else none
def empty : St := stOf [(0, "[]", .dct [])]
theorem bytes_at {g : Disk → Nat → Nat → V → V → Mt V} (h : BytesLaw g) (a b : File) (hn : a.data.length < 9) : yes (see (g (two a b) 0 9 (.str [97]) (.str [98]) empty)) = some (decide (a.data = b.data)) := by
  obtain ⟨x, e, _⟩ := (h (two a b) 0 9 empty [97] [98] (by decide)).1 a b rfl rfl hn
  rw [e]; rfl
theorem same_at {g : Disk → Nat → Nat → V → V → Option V → Mt V} (h : SameLaw g) (a b : File) (sh : Option V) (hn : a.data.length < 9) :
    yes (see (g (two a b) 0 9 (.str [97]) (.str [98]) sh empty)) = some (decide (a.regular ∧ b.regular ∧ (a.data = b.data ∨ shallowB sh = true ∧ Twin a b))) := by
  obtain ⟨x, e, _⟩ := (h (two a b) 0 9 empty [97] [98] sh [] (by decide) rfl).1 a b rfl rfl hn (.inl rfl)
  rw [e]; rfl
def onFiles (F : File → File → Bool) (disk : Disk) : V → V → Mt V := fun p q => match p, q with
  | .str p, .str q => match disk p, disk q with | some a, some b => pure (.bool (F a b)) | _, _ => raise noFile
  | _, _ => lost
/-- The first bytes only; the length only; one file the beginning of the other -/
theorem bytes_wrong : ¬BytesLaw (fun disk _ _ => onFiles (fun a b => a.data.take 1 == b.data.take 1) disk) ∧ ¬BytesLaw (fun disk _ _ => onFiles (fun a b => a.data.length == b.data.length) disk) ∧ ¬BytesLaw (fun disk _ _ => onFiles (fun a b => a.data.isPrefixOf b.data) disk) :=
  ⟨fun h => no bytes_at h (reg 0 [1, 2]) (reg 0 [1, 3]) (by decide), fun h => no bytes_at h (reg 0 [1, 2]) (reg 0 [1, 3]) (by decide), fun h => no bytes_at h (reg 0 [1]) (reg 0 [1, 3]) (by decide)⟩
/-- The bytes always decide; the signatures always decide; the time alone decides; files that are not regular are compared too; other times make the files different -/
theorem same_wrong : ¬SameLaw (fun disk _ _ p q _ => onFiles (fun a b => decide (a.regular ∧ b.regular ∧ a.data = b.data)) disk p q) ∧ ¬SameLaw (fun disk _ _ p q _ => onFiles (fun a b => decide (a.regular ∧ b.regular ∧ (a.data = b.data ∨ Twin a b))) disk p q) ∧
    ¬SameLaw (fun disk _ _ p q _ => onFiles (fun a b => decide (a.regular ∧ b.regular ∧ a.mtime = b.mtime)) disk p q) ∧ ¬SameLaw (fun disk _ _ p q sh => onFiles (fun a b => decide (a.data = b.data ∨ shallowB sh = true ∧ Twin a b)) disk p q) ∧
    ¬SameLaw (fun disk _ _ p q sh => onFiles (fun a b => decide (a.regular ∧ b.regular ∧ if shallowB sh = true then Twin a b else a.data = b.data)) disk p q) :=
  ⟨fun h => no same_at h (reg 5 [1]) (reg 5 [2]) none (by decide), fun h => no same_at h (reg 5 [1]) (reg 5 [2]) (some (.bool false)) (by decide), fun h => no same_at h (reg 5 [1]) (reg 6 [1]) none (by decide),
    fun h => no same_at h ⟨0o40755, 5, []⟩ ⟨0o40755, 5, []⟩ none (by decide), fun h => no same_at h (reg 5 [1]) (reg 6 [1]) none (by decide)⟩
end PyLean.TextLibs.Rt.Fr
