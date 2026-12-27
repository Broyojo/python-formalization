import PyLean.TextLibs.Lg.Base

/-!
The words for Lib/xml/etree/ElementTree.py, CPython 3.15.2, over the world of steps of Sh/Base.lean. Everything that a body asks of an object is a step: `x.a`, `x.a = v`, a call, `x == y`, `x in y`, `x + y`, `x[i]`, the truth of `x`, `iter(x)` and each next item. A step can give anything, raise anything and change
everything. So the statements hold for every kind of element, tag, text, attribute dict and callback, those of the user included. A new list or dict that is kept in an attribute or given to others is a step too (`[]`, `{}`). `x is y` is `W.same`; a class or function of the module is `W.glob` with its name.

`fmt % x` is a step where `x` is not a tuple that is written there; `'%s %r' % (a, b)` is, as the compiler makes it, the text of `a` and then the repr of `b`, each taken before the next part is computed. `raise e from None` sets `__cause__` of the new exception by a step. A generator is its whole run: `yield` is a step,
in which whoever runs it can do anything, and throw an exception into it. The dict of `**extra` is one object.
-/

namespace PyLean.TextLibs.Et

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Lg (now nowIs onAll tries_onAll failF while_is className ClassName Now NowIs)
open PyLean.TextLibs.Op (fmt join oneOf over oneOf_is over_is OneOf Over RaiseF)
open PyLean.CoreLibs.Cli (raise tryX finallyX Tries tries_congr cs)

section
variable {U O α β : Type} (W : World U O)

/-- `type(x).__name__` -/
def typeName (x : O) : M U O O := do W.attr "__name__" (← W.call "type(_)" [x])
/-- `raise TypeError('expected an Element, not %s' % type(x).__name__)` -/
def notElem (x : O) : M U O α := do failF W "TypeError" "expected an Element, not %s" (← typeName W x)
/-- `yield x`, `yield from x` -/
def yield_ (x : O) : M U O Unit := do_ W "yield" [x]
def yieldFrom (x : O) : M U O Unit := do_ W "yield from _" [x]
/-- `a + b` -/
def add (a b : O) : M U O O := W.call "_ + _" [a, b]
/-- `l[x]` -/
def idx (l x : O) : M U O O := W.call "_[_]" [l, x]
/-- `x in l` -/
def isIn (x l : O) : M U O Bool := W.test "_ in _" [x, l]
/-- `x == t`, only its truth -/
def isText (x : O) (t : String) : M U O Bool := W.test "_ == _" [x, W.s t]
/-- `raise e from None` -/
def raiseNone (e : O) : M U O α := do W.setattr "__cause__" e W.none; raise e
/-- `write(x)` for the function `write` that the body got -/
def writeTo (write x : O) : M U O Unit := do_ W "_(_)" [write, x]

abbrev TypeName (h : O → U → Prop) (x : O) (s : U) (k : O → U → Prop) : Prop := Go h (W.call "type(_)" [x]) s fun c s => Go h (W.attr "__name__" c) s k
/-- TypeError: `expected an Element, not <name of the type>` -/
abbrev NotElem (h : O → U → Prop) (x : O) (s : U) : Prop := TypeName W h x s fun n s => RaiseF W h "TypeError" "expected an Element, not %s" n s
abbrev Yield (h : O → U → Prop) (x : O) (s : U) (k : U → Prop) : Prop := Do W h "yield" [x] s k
abbrev Add (h : O → U → Prop) (a b : O) (s : U) (k : O → U → Prop) : Prop := Go h (W.call "_ + _" [a, b]) s k
abbrev Idx (h : O → U → Prop) (l x : O) (s : U) (k : O → U → Prop) : Prop := Go h (W.call "_[_]" [l, x]) s k
abbrev IsIn (h : O → U → Prop) (x l : O) (s : U) (k : Bool → U → Prop) : Prop := Go h (W.test "_ in _" [x, l]) s k
abbrev IsText (h : O → U → Prop) (x : O) (t : String) (s : U) (k : Bool → U → Prop) : Prop := Go h (W.test "_ == _" [x, W.str (cs t)]) s k
/-- The exception gets None as its cause, which hides the one that was handled, and is raised. -/
abbrev RaiseNone (h : O → U → Prop) (e : O) (s : U) : Prop := Go h (W.setattr "__cause__" e W.none) s fun _ s => h e s
/-- `write` is called with `x`. -/
abbrev Put (h : O → U → Prop) (write x : O) (s : U) (k : U → Prop) : Prop := Do W h "_(_)" [write, x] s k
end
/-- `get_ x := n o; p`: `x` is the attribute `n` of `o`, asked for now. -/
macro "get_ " x:ident " := " n:str o:term:max "; " p:term : term => `(Go $(Lean.mkIdent `h) ($(Lean.mkIdent `W).attr $n $o) $(Lean.mkIdent `s) fun $x $(Lean.mkIdent `s) => $p)
/-- `if? x then p else q`: by the truth of `x` -/
macro "if? " x:term:max " then " p:term " else " q:term : term => `(Go $(Lean.mkIdent `h) ($(Lean.mkIdent `W).truth $x) $(Lean.mkIdent `s) fun b $(Lean.mkIdent `s) => if b = true then $p else $q)
/-- `ift m then p else q`: by the answer of the test `m` -/
macro "ift " m:term:max " then " p:term " else " q:term : term => `(Go $(Lean.mkIdent `h) $m $(Lean.mkIdent `s) fun b $(Lean.mkIdent `s) => if b = true then $p else $q)
/-- Pushes a statement through a body of this directory -/
macro "push_e " "[" l:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| push [ite_true, ite_false, eq_self, Bool.false_eq_true, Bool.true_eq_false, oneOf_is, over_is, while_is, fmt, join, now, nowIs, tries_onAll, failF, className, ClassName, Now, NowIs, RaiseF, ExcAny,
      typeName, notElem, yield_, yieldFrom, add, idx, isIn, isText, raiseNone, writeTo, TypeName, NotElem, Yield, Add, Idx, IsIn, IsText, RaiseNone, Put, $l,*])
macro "same_e " f:ident g:ident "[" l:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (intro a s R; rw [run_iff]; repeat (cases ‹_ × _›)
             unfold $f $g; push_e [$l,*]))
end PyLean.TextLibs.Et
