import PyLean.CoreLibs.EmailMod.Base
import PyLean.CoreLibs.EmailRest.RBase

/-!
The words for Lib/subprocess.py, Lib/selectors.py and Lib/socketserver.py, CPython 3.15.2, over the world of steps of TextLibs/Sh/Base.lean and EmailMod/Base.lean. What a body does not compute itself is a step: a call, an attribute, an operator, the truth or the text of an object that comes from outside. A step can give any object, raise any exception and change everything.

What is the same in all files: a name of the module that a program or the platform sets (`_active`, `_USE_POSIX_SPAWN`, `sys.flags.isolated`) is a step each time that it is read; a function, class or number of another module is `W.glob` with its name, and so is a float that is written in the source. `_mswindows` is False. `with m as f:` calls `__enter__`, and in each outcome of the block `__exit__` with
None or the exception (`_.__exit__(_)`; Python gives the class, the exception and its traceback, or three None); what `__exit__` returns is taken to be false, as it is for the managers that are used here. `C(a, k=v)` for an exception class has the dict of its keywords as the last argument. An empty list or dict that others get to see is the step `[]` or `{}`.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.SubprocMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Lg (orV onAll tries_onAll while_is)
open PyLean.TextLibs (Op.oneOf_is)
open PyLean.TextLibs.Op (over over_is Over)
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.Cli (raise tryX finallyX Tries tries_congr tries_ok tries_error cs)

section
variable {U O α β : Type} (W : World U O)

/-- `m`, and then `c None` after a value and `c e` after an exception, which goes on -/
def leaving (m : M U O α) (c : O → M U O Unit) : M U O α := fun s => match m s with
  | (.ok a, s) => (do c W.none; return a) s
  | (.error e, s) => (do c e; raise e) s
theorem leaving_is {h : O → U → Prop} {m : M U O α} {c : O → M U O Unit} {s : U} {k : α → U → Prop} : Tries (leaving W m c s) k h ↔ Tries (m s) (fun a s => Tries (c W.none s) (fun _ s => k a s) h) fun e s => Tries (c e s) (fun _ s => h e s) h := by
  unfold leaving; rcases m s with ⟨e | a, s1⟩
  · dsimp only; rw [tries_error]; push []
  · dsimp only; rw [tries_ok]; push []
/-- `with m as f:` -/
def withE (m : O) (body : O → M U O α) : M U O α := do
  let f ← W.call "_.__enter__()" [m]
  leaving W (body f) fun e => do_ W "_.__exit__(_)" [m, e]
/-- After the block `__exit__` is called, with None after a value and with the exception after one; an exception of `__exit__` is the outcome then. -/
def WithE (h : O → U → Prop) (m : O) (s : U) (k : α → U → Prop) (body : O → U → (α → U → Prop) → (O → U → Prop) → Prop) : Prop :=
  Go h (W.call "_.__enter__()" [m]) s fun f s => body f s (fun a s => Go h (W.call "_.__exit__(_)" [m, W.none]) s fun _ s => k a s) fun e s => Go h (W.call "_.__exit__(_)" [m, e]) s fun _ s => h e s
theorem withE_is {h : O → U → Prop} {m : O} {body : O → M U O α} {s : U} {k : α → U → Prop} : Tries (withE W m body s) k h ↔ WithE W h m s k fun f s k h => Tries (body f s) k h := by
  unfold withE WithE; push [leaving_is]
/-- `except c as e: g` and then `except: g'` -/
def onOr (c : String) (g g' : O → M U O α) (e : O) : Option (M U O α) := if W.isExc c e = true then some (g e) else some (g' e)
theorem tries_onOr {c : String} {g g' : O → M U O α} {m : M U O α} {s : U} {k : α → U → Prop} {h : O → U → Prop} :
    Tries (tryX m (onOr W c g g') s) k h ↔ Tries (m s) k fun e s => if W.isExc c e = true then Tries (g e s) k h else Tries (g' e s) k h := by
  unfold tryX onOr
  rcases m s with ⟨e | a, s1⟩
  · rw [tries_error]; dsimp only; by_cases x : W.isExc c e = true
    · rw [ite_eq_left x, ite_eq_left x]
    · rw [ite_eq_right x, ite_eq_right x]
  · dsimp only; rw [tries_ok, tries_ok]
/-- The dict of a `**kwargs`, or of the keywords of an exception, as one object -/
def dctS (kw : List (String × O)) : O := W.clo "dict" (kw.map fun p => W.tup [W.s p.1, p.2])
/-- `k in kwargs`, `kwargs.get(k)` and `kwargs[k] = v` -/
def kwHas (kw : List (String × O)) (k : String) : Bool := kw.any fun p => p.1 == k
def kwGet (kw : List (String × O)) (k : String) : O := ((kw.find? fun p => p.1 == k).map (·.2)).getD W.none
def kwSet (kw : List (String × O)) (k : String) (v : O) : List (String × O) := if kwHas kw k = true then kw.map fun p => if p.1 == k then (k, v) else p else kw ++ [(k, v)]
/-- `a, b, c, d, e, f = v`: a value of another length is a ValueError with the two numbers. -/
def six (v : O) : M U O (O × O × O × O × O × O) := do
  match ← W.items v with
  | [a, b, c, d, e, f] => return (a, b, c, d, e, f)
  | l => if l.length < 6 then fail W "ValueError" (cs s!"not enough values to unpack (expected 6, got {l.length})") else fail W "ValueError" (cs s!"too many values to unpack (expected 6, got {l.length})")
end
/-- Both sides are the same steps, with the loops. -/
macro "same_p " f:ident g:ident "[" l:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (intro a s R; rw [run_iff]; repeat (cases ‹_ × _›)
             unfold $f $g; push [ite_true, ite_false, eq_self, Bool.false_eq_true, Bool.true_eq_false, over_is, overE_is, each_is, eachE_is, while_is, tries_onAll, withE_is, tries_onOr, $l,*]))
/-- The same for a part of a body -/
macro "part_p " f:ident g:ident "[" l:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (unfold $f $g; push [ite_true, ite_false, eq_self, Bool.false_eq_true, Bool.true_eq_false, over_is, overE_is, each_is, eachE_is, while_is, tries_onAll, withE_is, tries_onOr, $l,*]))
end PyLean.CoreLibs.SubprocMod
