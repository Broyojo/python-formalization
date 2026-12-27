import PyLean.CoreLibs.Cli.Demo
import PyLean.TextLibs.Sh.Tape

/-! Wrong bodies: the body itself in a world that takes some of what it says for something else. `(move (skip "os.unlink(_)" tW))` is the body of `move` without that call. -/

namespace PyLean.TextLibs.Sh

open PyLean
open PyLean.CoreLibs.Cli (cs)

/-- The body without the step `n`: None, no, 0 or the first argument (`skip1`) in its place -/
def skip (n : String) (W : World St V) : World St V := { W with
  call := fun m a => if m = n then return W.none else W.call m a
  test := fun m a => if m = n then return false else W.test m a
  num := fun m a => if m = n then return 0 else W.num m a
  setattr := fun m o v => if m = n then return () else W.setattr m o v }
def skip1 (n : String) (W : World St V) : World St V := { W with
  call := fun m a => if m = n then return a.headD W.none else W.call m a
  attr := fun m o => if m = n then return o else W.attr m o }
/-- The step `n'` in place of `n`, with the same arguments -/
def swap (n n' : String) (W : World St V) : World St V := { W with
  call := fun m a => W.call (if m = n then n' else m) a
  num := fun m a => W.num (if m = n then n' else m) a
  test := fun m a => W.test (if m = n then n' else m) a
  attr := fun m o => W.attr (if m = n then n' else m) o
  setattr := fun m o v => W.setattr (if m = n then n' else m) o v
  glob := fun m => W.glob (if m = n then n' else m)
  clo := fun m => W.clo (if m = n then n' else m)
  exc := fun m => W.exc (if m = n then n' else m) }
/-- The arguments of the step `n` the other way round -/
def turn (n : String) (W : World St V) : World St V := { W with call := fun m a => W.call m (if m = n then a.reverse else a) }
/-- The opposite of what the step `n` says -/
def deny (n : String) (W : World St V) : World St V := { W with test := fun m a => if m = n then do return !(← W.test m a) else W.test m a }
/-- The opposite of every truth -/
def denyAll (W : World St V) : World St V := { W with truth := fun o => do return !(← W.truth o) }
/-- No `except` clause for the class, or one that takes every exception -/
def lose (c : String) (W : World St V) : World St V := { W with isExc := fun d e => d ≠ c && W.isExc d e }
def grab (c : String) (W : World St V) : World St V := { W with isExc := fun d e => d = c || W.isExc d e }
/-- Another text, or another int, in the source -/
def text' (t t' : String) (W : World St V) : World St V := { W with str := fun x => W.str (if x = cs t then cs t' else x) }
def int' (n n' : Int) (W : World St V) : World St V := { W with int := fun x => W.int (if x = n then n' else x) }
/-- None is not known as None. -/
def noNone (W : World St V) : World St V := { W with isNone := fun o => o == .at 13 [], none := .at 13 [], isNone_none := rfl }
/-- The statement with this proof does not hold for `g`. -/
abbrev Refuted {U O α A : Type} {Steps : A → U → Res U O α → Prop} {f : A → M U O α} (_ : Only Steps f) (g : A → M U O α) : Prop := ¬Only Steps g
scoped macro "bad" h:term "," a:term "," s:term : term => `(Only.wrong $h $a $s (by decide +kernel))
end PyLean.TextLibs.Sh
