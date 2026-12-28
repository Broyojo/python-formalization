import PyLean.TextLibs.Rt.Record
import PyLean.TextLibs.Rt.LogWrong

/-! The law of `Formatter.format`, and wrong functions for it -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxRecDepth 100000
namespace PyLean.TextLibs.Rt

open PyLean PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (raise tryX cs bind_run pure_run raise_run)

theorem formatReal_proven : FormatReal := by
  intro m s j k d i e st h1 h2 h3 h4 hi he hs hj
  refine ⟨_, _, _, par_under _ _, par_under _ _, format_run m s j k d i e st h1 h2 h3 h4 hi he hs hj, ?_, ?_, ?_, fun q n hq => ?_⟩
  · unfold afterF; split <;> split <;> simp [Heap.set]
  · unfold afterF; split <;> split <;> simp_all [Heap.set]
  · unfold afterF; split <;> split <;> simp_all [Heap.set]
  · unfold afterF
    rcases hq with hq | ⟨hq1, hq2, hq3⟩
    · split <;> split <;> simp [Heap.set, hq]
    · split <;> split <;> simp [Heap.set, hq1, hq2, hq3]

/-! ### Wrong functions -/

local macro "no" h:term : term => `(absurd $h (by decide +kernel))
def plainM (b x : T) (u : Bool := false) : Methods := ⟨cs "m", u, fun _ => cs "now", fun m t => b ++ m ++ (match t with | some (.str t) => t | _ => []), fun _ => x⟩
def recd (i e st : V) : St := stOf [(0, "datefmt", .none), (1, "exc_info", i), (1, "exc_text", e), (1, "stack_info", st)]
theorem under_par {a b r : T} (h : Under a b r) : r = par a b := by
  have h' := par_under a b
  unfold Under at h h'; split at h
  · rename_i hb; rw [if_pos hb] at h'; rw [h, h']
  · rename_i hb; rw [if_neg hb] at h'
    rcases h with ⟨x, h⟩ | ⟨x, h⟩ <;> rcases h' with ⟨y, h'⟩ | ⟨y, h'⟩
    · rw [h, h']
    · exact absurd x y
    · exact absurd y x
    · rw [h, h']
theorem format_at {f : Methods → V × V → Mv V} (h : FormatLaw f) (m : Methods) (i e st : V) (hi : ∀ q, i ≠ .obj q) (he : e = .none ∨ ∃ t, e = .str t) (hs : st = .none ∨ ∃ t, st = .str t) :
    gave (see (f m (.obj 0, .obj 1) (recd i e st))) = 0 :: enc (.str (par (par (m.body m.msg (if m.uses = true then some (.str (m.time .none)) else none)) (if textOf e = [] ∧ truthV i = true then m.exc i else textOf e)) (textOf st))) := by
  obtain ⟨a, r, x, h1, h2, h3, _⟩ := h m (recd i e st) 0 1 .none i e st rfl rfl rfl rfl hi he hs (by decide)
  rw [h3, under_par h2, under_par h1]; rfl
def fmtOf (F : Methods → Option V → V → V → V → T) (m : Methods) (a : V × V) : Mv V := do
  return .str (F m (if m.uses = true then some (.str (m.time .none)) else none) (← attrV "exc_info" a.2) (← attrV "exc_text" a.2) (← attrV "stack_info" a.2))
/-- A line end always; none; the text of an earlier exception is not used; the stack before the exception; the time is never set -/
theorem format_wrong : ¬FormatLaw (fmtOf fun m t i e st => let x := if textOf e = [] ∧ truthV i = true then m.exc i else textOf e; if x = [] then m.body m.msg t else m.body m.msg t ++ 10 :: x) ∧ ¬FormatLaw (fmtOf fun m t i e st => m.body m.msg t ++ (if textOf e = [] ∧ truthV i = true then m.exc i else textOf e) ++ textOf st) ∧
    ¬FormatLaw (fmtOf fun m t i e st => par (par (m.body m.msg t) (if truthV i = true then m.exc i else [])) (textOf st)) ∧ ¬FormatLaw (fmtOf fun m t i e st => par (par (m.body m.msg t) (textOf st)) (if textOf e = [] ∧ truthV i = true then m.exc i else textOf e)) ∧
    ¬FormatLaw (fmtOf fun m t i e st => par (par (m.body m.msg none) (if textOf e = [] ∧ truthV i = true then m.exc i else textOf e)) (textOf st)) :=
  ⟨fun h => no format_at h ⟨cs "m", false, fun _ => [], fun m _ => m ++ [10], fun _ => cs "E"⟩ (.bool true) .none .none (by simp) (.inl rfl) (.inl rfl), fun h => no format_at h (plainM [] (cs "E")) (.bool true) .none .none (by simp) (.inl rfl) (.inl rfl),
    fun h => no format_at h (plainM [] (cs "E")) (.bool true) (.str (cs "old")) .none (by simp) (.inr ⟨_, rfl⟩) (.inl rfl), fun h => no format_at h (plainM [] (cs "E")) (.bool true) .none (.str (cs "S")) (by simp) (.inl rfl) (.inr ⟨_, rfl⟩),
    fun h => no format_at h (plainM [] [] true) .none .none .none (by simp) (.inl rfl) (.inl rfl)⟩
end PyLean.TextLibs.Rt
