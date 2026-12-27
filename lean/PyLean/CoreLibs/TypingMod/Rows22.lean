import PyLean.CoreLibs.TypingMod.Rows21
import PyLean.CoreLibs.TypingMod.Lazy

/-! What the registry names for Lib/typing.py, twenty-second part: `__getattr__` of the module. -/

namespace PyLean.CoreLibs.TypingMod

open PyLean.CoreLibs.Cli (PStr cs)
open PyLean.CoreLibs.InspectMod (OnlyP notOnlyP)

/-- The seven names. `Pattern` and `Match` are aliases of the class of `re` with this name, with one parameter; the two context managers of the class of `contextlib` with `Abstract` before the name, with two, the second of which is `bool | None` by default. Two names warn first, and the exception of the warning passes. Any other name is an AttributeError with it (`E.sRep`). -/
def LazyIs (rep : PStr → PStr) (warn : Dep → R Unit) (a : PStr) (r : R Lazy) : Prop :=
  (a = cs "ForwardRef" → r = .ok .forwardRef) ∧ (a = cs "Pattern" → r = .ok (.alias (cs "re") (cs "Pattern") 1 none false)) ∧ (a = cs "Match" → r = .ok (.alias (cs "re") (cs "Match") 1 none false)) ∧
  (a = cs "ContextManager" → r = .ok (.alias (cs "contextlib") (cs "AbstractContextManager") 2 (some (cs "ContextManager")) true)) ∧ (a = cs "AsyncContextManager" → r = .ok (.alias (cs "contextlib") (cs "AbstractAsyncContextManager") 2 (some (cs "AsyncContextManager")) true)) ∧
  (a = cs "_collect_parameters" → After (warn (.warn (cs "The private _collect_parameters function is deprecated and will be removed in a future version of Python. Any use of private functions is discouraged and may break in the future."))) r fun _ => r = .ok .collect) ∧
  (a = cs "ByteString" → After (warn (.deprecated (cs "typing.ByteString") (some (cs "{name!r} and 'collections.abc.ByteString' are deprecated and slated for removal in Python {remove}")) 3 17)) r fun _ => r = .ok .byteString) ∧
  (a ∉ ["ForwardRef", "Pattern", "Match", "ContextManager", "AsyncContextManager", "_collect_parameters", "ByteString"].map cs → r = .error ("AttributeError", cs "module 'typing' has no attribute " ++ rep a))
theorem lazyE (rep : PStr → PStr) (warn : Dep → R Unit) : OnlyP (LazyIs rep warn) (moduleGetattr rep warn) := by
  intro a r
  have hf : LazyIs rep warn a (moduleGetattr rep warn a) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun h => ?_⟩
    · rintro rfl; rfl
    · rintro rfl; rfl
    · rintro rfl; rfl
    · rintro rfl; rfl
    · rintro rfl; rfl
    · rintro rfl; exact (after_iff _ _ _).2 rfl
    · rintro rfl; exact (after_iff _ _ _).2 rfl
    · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
      unfold moduleGetattr; rw [if_neg h1, if_neg (by simp [h2, h3]), if_neg (by simp [h4, h5]), if_neg h6, if_neg h7]
  refine ⟨fun h => ?_, fun h => h ▸ hf⟩
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h; obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := hf
  by_cases h : a ∈ ["ForwardRef", "Pattern", "Match", "ContextManager", "AsyncContextManager", "_collect_parameters", "ByteString"].map cs
  · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h | h | h
    · rw [a1 h, b1 h]
    · rw [a2 h, b2 h]
    · rw [a3 h, b3 h]
    · rw [a4 h, b4 h]
    · rw [a5 h, b5 h]
    · rw [(after_iff _ _ _).1 (a6 h), (after_iff _ _ _).1 (b6 h)]
    · rw [(after_iff _ _ _).1 (a7 h), (after_iff _ _ _).1 (b7 h)]
  · rw [a8 h, b8 h]
/-- Wrong: no warning; the class of `contextlib` without `Abstract`; None for an unknown name; the alias of ByteString without a warning in its checks, or with the text of the module only. -/
def LazyRow : Prop := (∀ rep warn, OnlyP (LazyIs rep warn) (moduleGetattr rep warn)) ∧ (∀ warn m n s r, After (warn (.deprecated (m ++ cs "." ++ n) none 3 17)) r (fun _ => r = s) ↔ r = byteCheck warn m n s) ∧
  (let w : Dep → R Unit := fun _ => .error ("W", []); let S := LazyIs id w; let f := moduleGetattr id w; ¬ OnlyP S (moduleGetattr id fun _ => .ok ()) ∧
    ¬ OnlyP S (fun a => (f a).map fun x => match x with | .alias m _ n k d => .alias m a n k d | x => x) ∧ ¬ OnlyP S (fun a => match f a with | .error _ => .ok .collect | r => r)) ∧
  ¬ (∀ w m n s, byteCheck w m n s = s) ∧ ¬ (∀ w m n s, byteCheck w m n s = byteCheck w [] n s)
theorem lazyRow_proven : LazyRow := ⟨lazyE, fun _ _ _ _ _ => after_iff _ _ _, ⟨notOnlyP (lazyE _ _) (cs "ByteString") (by decide +kernel), notOnlyP (lazyE _ _) (cs "ContextManager") (by decide +kernel), notOnlyP (lazyE _ _) (cs "x") (by decide +kernel)⟩,
  fun h => absurd (h (fun _ => .error ("W", [])) [] [] (.ok true)) (by decide +kernel), fun h => absurd (h (fun d => .error ("W", match d with | .deprecated n _ _ _ => n | _ => [])) (cs "a") [] (.ok true)) (by decide +kernel)⟩
end PyLean.CoreLibs.TypingMod
