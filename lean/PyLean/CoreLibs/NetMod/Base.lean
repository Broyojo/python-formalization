import PyLean.CoreLibs.SubprocMod.Base

/-!
The words for Lib/http/cookiejar.py and Lib/urllib/{error,response,robotparser,request}.py, CPython 3.15.2, over the world of steps of TextLibs/Sh/Base.lean.

Everything but None, constants, tuples, local names, `is` and the control flow is a step, with the source text of the operation, `_` for each operand: a call, an operator (`_ + _` of two texts too), a comparison, a subscript, an attribute, the truth of an object, a new
list or dict, `yield _`, an import. So nothing is assumed of the types: a statement holds for every object that the steps can give. A call of another function of the same file is a step with its name, which can give anything; that function has a statement of its own. A
method is looked up after its arguments are known. A comparison or `in` of which only the truth is used is one step with a bool. A name of the module that is set again (`debug`, `logger`, `_opener`) is a step each time that it is read. A variable that is not set on
some path is None there. A function that a body makes, a `lambda` or an inner `def`, is a value: its source text with the values that it takes from the body. What `__exit__` of a `with` returns is taken to be false.

A statement and its function are written from the same source text by one program, statement by statement; the difftest runs the function against the real source, and the theorem says that no other function has these outcomes.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.NetMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Lg (while_is)
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.SubprocMod
open PyLean.CoreLibs.Cli (raise tryX finallyX Tries tries_congr tries_ok tries_error cs)

section
variable {U O α β γ : Type} (W : World U O)

/-- A part of a body whose ends go on in one place: `k` stands for that place. -/
def joined (m : M U O α) : M U O α := m
def Join (rest : α → U → Prop) (part : (α → U → Prop) → Prop) : Prop := part rest
theorem joined_is {m : M U O α} {s : U} {k : α → U → Prop} {h : O → U → Prop} : Tries (joined m s) k h ↔ Join k fun k => Tries (m s) k h := Iff.rfl
/-- `try: m except ...: g`, where `g` raises again what no clause takes -/
def catchX (m : M U O α) (g : O → M U O α) : M U O α := fun s => match m s with
  | (.ok a, s) => (.ok a, s)
  | (.error e, s) => g e s
def Handle (g : O → U → Prop) (part : (O → U → Prop) → Prop) : Prop := part g
theorem catchX_is {m : M U O α} {g : O → M U O α} {s : U} {k : α → U → Prop} {h : O → U → Prop} : Tries (catchX m g s) k h ↔ Handle (fun e s => Tries (g e s) k h) fun h => Tries (m s) k h := by
  unfold catchX Handle; rcases m s with ⟨e | a, s1⟩
  · dsimp only; rw [tries_error]
  · dsimp only; rw [tries_ok, tries_ok]
/-- `try: part finally: c`: after a value and after an exception of `part`, `c` runs; an exception of `c` is the outcome then. -/
def Cleanup (c : (U → Prop) → U → Prop) (part : (α → U → Prop) → (O → U → Prop) → Prop) (k : α → U → Prop) (h : O → U → Prop) : Prop := part (fun a s => c (k a) s) fun e s => c (h e) s
theorem finallyX_is {m : M U O α} {c : M U O Unit} {s : U} {k : α → U → Prop} {h : O → U → Prop} : Tries (finallyX m c s) k h ↔ Cleanup (fun k s => Tries (c s) (fun _ s => k s) h) (fun k h => Tries (m s) k h) k h := tries_finally
/-- The end of a part, by its kind: it went through, or a `return`, `break` or `continue` in it -/
def sumE (r : β ⊕ γ) (f : β → M U O α) (g : γ → M U O α) : M U O α := match r with | .inl b => f b | .inr c => g c
def SumE (r : β ⊕ γ) (f : β → U → Prop) (g : γ → U → Prop) (s : U) : Prop := match r with | .inl b => f b s | .inr c => g c s
theorem sumE_is {r : β ⊕ γ} {f : β → M U O α} {g : γ → M U O α} {s : U} {k : α → U → Prop} {h : O → U → Prop} : Tries (sumE r f g s) k h ↔ SumE r (fun b s => Tries (f b s) k h) (fun c s => Tries (g c s) k h) s := by
  cases r <;> exact Iff.rfl
/-- `a, b, ... = v` for `n` names: all items of `v`; another number of them is a ValueError with the two numbers. -/
def unp (n : Nat) (v : O) : M U O (List O) := do
  let l ← W.items v
  if l.length = n then return l
  else if l.length < n then raise (W.exc "ValueError" [W.s s!"not enough values to unpack (expected {n}, got {l.length})"])
  else raise (W.exc "ValueError" [W.s s!"too many values to unpack (expected {n}, got {l.length})"])
/-- `raise e` for an object: an exception itself, and a TypeError for what is none -/
def raising (e : O) : O := if W.isExc "BaseException" e = true then e else W.exc "TypeError" [W.s "exceptions must derive from BaseException"]
end
/-- Both sides are the same steps, with the loops. -/
macro "same_n " f:ident g:ident : tactic =>
  `(tactic| (intro a s R; rw [run_iff]; repeat (cases ‹_ × _›)
             unfold $f $g; simp only [tries_bind, tries_pure, tries_raise, tries_ite, do_, Go, joined_is, catchX_is, finallyX_is, sumE_is, overE_is, while_is, withE_is]))
end PyLean.CoreLibs.NetMod
