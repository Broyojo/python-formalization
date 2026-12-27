import PyLean.TextLibs.Op.Base

/-!
The words for Lib/logging/__init__.py, CPython 3.15.2, over the world of steps of Sh/Base.lean. An object that the module makes once and always uses (`_lock`, `root`, `_handlers`, `_levelToName`, `_defaultFormatter`, a class, a builtin) is `W.glob`
with its name; a name of the module that a program may set (`raiseExceptions`, `logThreads`, `_srcfile`, `lastResort`, `_loggerClass`, ...) is a step each time that it is read. `with lock:` is the step `_.__enter__()` and, in each
outcome of the block, `_.__exit__()`. The tuple of `*args` and the dict of `**kwargs` are one object each; a call that gives them on has `*_` and `**_` in its text. A float that is written in the source is `W.glob` with its text.
-/

namespace PyLean.TextLibs.Lg

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Op (fmt join oneOf over oneOf_is over_is OneOf Over)
open PyLean.CoreLibs.Cli (raise tryX Tries tries_congr cs)

section
variable {U O α β : Type} (W : World U O)

/-- A name of the module that is read now -/
def now (n : String) : M U O O := W.call n []
/-- `if name:` for such a name -/
def nowIs (n : String) : M U O Bool := do W.truth (← now W n)
/-- `a and b` where only the truth is used -/
def andM (a b : M U O Bool) : M U O Bool := do if (← a) = true then b else return false
/-- `a or b` where only the truth is used -/
def orM (a b : M U O Bool) : M U O Bool := do if (← a) = true then return true else b
/-- `a or b` for the value -/
def orV (a : O) (b : M U O O) : M U O O := do if (← W.truth a) = true then return a else b
/-- `except:` and `except BaseException:` take every exception. -/
def onAll (g : O → M U O α) (e : O) : Option (M U O α) := some (g e)
theorem tries_onAll {g : O → M U O α} {m : M U O α} {s : U} {k : α → U → Prop} {h : O → U → Prop} : Tries (tryX m (onAll g) s) k h ↔ Tries (m s) k fun e s => Tries (g e s) k h := by
  unfold tryX onAll
  rcases m s with ⟨e | a, s1⟩
  · rw [CoreLibs.Cli.tries_error]
  · dsimp only; rw [CoreLibs.Cli.tries_ok, CoreLibs.Cli.tries_ok]
/-- `with _lock:` -/
def locked (m : M U O α) : M U O α := withX W (W.glob "_lock") fun _ => m
/-- `self.level = _checkLevel(level)` -/
def putLevel (n : String) (self level : O) : M U O Unit := do W.setattr n self (← W.call "_checkLevel(_)" [level])
/-- `self.__class__.__name__` -/
def className (self : O) : M U O O := do W.attr "__name__" (← W.attr "__class__" self)
/-- `raise C(text % x)` -/
def failF (c t : String) (x : O) : M U O α := do raise (W.exc c [← fmt W t x])

theorem while_is {γ : Type} {body : β → M U O (β ⊕ γ)} {n : Nat} {b : β} {s : U} {k : γ → U → Prop} {h : O → U → Prop} : Tries (whileX W body n b s) k h ↔ While W h (fun b s k => Tries (body b s) k h) n b s k :=
  (while_iff (fun _ _ _ => Iff.rfl) n b s k).symm

/-- `x` is what the module's name is now. -/
abbrev Now (h : O → U → Prop) (n : String) (s : U) (k : O → U → Prop) : Prop := Go h (W.call n []) s k
/-- The truth of what the module's name is now -/
abbrev NowIs (h : O → U → Prop) (n : String) (s : U) (k : Bool → U → Prop) : Prop := Go h (W.call n []) s fun x s => Go h (W.truth x) s k
/-- The value itself if it is true, else what `b` gives -/
abbrev OrElse (h : O → U → Prop) (a : O) (s : U) (k : O → U → Prop) (b : U → (O → U → Prop) → Prop) : Prop := Go h (W.truth a) s fun t s => if t = true then k a s else b s k
/-- `_lock` is taken, and given back in each outcome of the block. -/
abbrev Locked (h : O → U → Prop) (s : U) (k : α → U → Prop) (body : U → (α → U → Prop) → (O → U → Prop) → Prop) : Prop := Within W h (W.glob "_lock") s k fun _ s k h => body s k h
/-- The attribute becomes what `_checkLevel` gives for the level. -/
abbrev PutLevel (h : O → U → Prop) (n : String) (self level : O) (s : U) (k : Unit → U → Prop) : Prop := Go h (W.call "_checkLevel(_)" [level]) s fun v s => Go h (W.setattr n self v) s k
abbrev ClassName (h : O → U → Prop) (self : O) (s : U) (k : O → U → Prop) : Prop := Go h (W.attr "__class__" self) s fun c s => Go h (W.attr "__name__" c) s k
end
/-- `then! m; p` with the truth of a name of the module -/
macro "now? " x:ident " := " n:term:max "; " p:term : term => `(NowIs $(Lean.mkIdent `W) $(Lean.mkIdent `h) $n $(Lean.mkIdent `s) fun $x $(Lean.mkIdent `s) => $p)
/-- `put n o v; p`: the attribute `n` of `o` is set. -/
macro "put " n:term:max o:term:max v:term:max "; " p:term : term => `(Go $(Lean.mkIdent `h) ($(Lean.mkIdent `W).setattr $n $o $v) $(Lean.mkIdent `s) fun _ $(Lean.mkIdent `s) => $p)
macro "same " f:ident g:ident "[" l:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (intro a s R; rw [run_iff]; repeat (cases ‹_ × _›)
             unfold $f $g; push [ite_true, ite_false, eq_self, Bool.false_eq_true, Bool.true_eq_false, oneOf_is, over_is, while_is, fmt, join, now, nowIs, andM, orM, orV, tries_onAll, locked, putLevel, className, failF, Now, NowIs, OrElse, Locked, PutLevel, ClassName, $l,*]))
end PyLean.TextLibs.Lg
