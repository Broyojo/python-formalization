import PyLean.JsonMod.AnyProg
import PyLean.PyGrammar.Unparse.Python
import PyLean.PyGrammar.Unparse.Vis.Attr

/-!
`class Unparser` of Lib/_ast_unparse.py, CPython 3.15.2, over arbitrary nodes: the state of an unparser and what its visitors use.

The unparser is an `Unparser`, as `ast.unparse` makes it: its attributes are the state `US`, and its helper methods are the ones
of the class. A node is any object: every attribute read, truth test, `isinstance`, iteration and dict operation on one is any
function of the whole state. It can raise any exception, change anything, the unparser too, and answer differently the next time.
So a node that misses a field or has an odd value in one is inside the model, and so is one whose field is a property.
`self.traverse(child)` is such an operation too: a visitor is described for whatever the visitors of its children do.

A statement about a body follows its outcome `R` from step to step with `Then` (JsonMod/AnyProg.lean), and the texts written on the
way are given exactly: `s.txt W "..."` is the state after that text has been added to the source, `s.line W semi t` the state after
a new line with the indentation and `t` (or `"; "` and `t`). `Exactly f S` says that the outcome of the body `f` is the one and
only outcome that `S` describes.

Limits: the recursion limit, `MemoryError` and `__context__`.
-/

namespace PyLean.PyGrammar.Unparse.Vis

open PyLean PyLean.JsonMod PyLean.JsonMod.Any
open PyLean.JsonMod.DecObj (JM Exn Out Then raise bind_run pure_run raise_run ite_run)

/-- The attributes of an `Unparser`. The list `self._source` is an object, which `buffered` and `visit` exchange for a new one while
a reference to the old one is held, so the lists are kept by number: `bufs` has all of them, and `cur` is `self._source`. -/
structure US (σ O : Type) where
  bufs : List (List O)
  cur : Nat
  /-- `self._precedences` and `self._type_ignores`, the last entry first. -/
  prec : List (O × Nat)
  ign : List (O × PStr)
  indent : Int
  star : Bool
  inter : Bool
  /-- Everything else in the interpreter. -/
  ext : σ
  deriving DecidableEq

section
variable {σ O α β γ : Type}

/-- A step of a method. -/
abbrev M (σ O α : Type) := JM (US σ O) O α

/-- What the operations on objects do. -/
structure World (σ O : Type) where
  none : O
  /-- An exact `str`, an `int` and a new list. -/
  str : PStr → O
  int : Int → O
  list : List O → O
  /-- `o is None` and `o is ...`. -/
  isNone : O → Bool
  isDots : O → Bool
  getattr : O → String → M σ O O
  hasattr : O → String → M σ O Bool
  /-- The truth test of `if`, `not`, `and` and `or`. -/
  truth : O → M σ O Bool
  /-- `isinstance(o, (C, ...))`. -/
  isinst : O → List String → M σ O Bool
  /-- `o.__class__.__name__`. -/
  clsName : O → M σ O String
  len : O → M σ O Nat
  /-- `o[i]` and `o[1:]`. -/
  item : O → Nat → M σ O O
  tail : O → M σ O O
  /-- `iter(o)`, and `next(o)` with `none` for a `StopIteration`. -/
  iter : O → M σ O O
  next : O → M σ O (Option O)
  /-- `a, b = o`. -/
  unpack2 : O → M σ O (O × O)
  /-- `zip(a, b, strict=...)`. -/
  zip : Bool → O → O → M σ O O
  /-- The arguments of `f(*o)`. -/
  star : O → M σ O (List O)
  /-- `a + b`. -/
  add : O → O → M σ O O
  /-- `t + o` and `t * o` for a `str` `t`. -/
  cat : PStr → O → M σ O PStr
  times : PStr → O → M σ O PStr
  /-- `o == t` and `o != i` as a condition. -/
  eqStr : O → PStr → M σ O Bool
  neInt : O → Int → M σ O Bool
  chr : O → M σ O PStr
  /-- `f"{o}"` and `repr(o)`. -/
  format : O → M σ O PStr
  repr : O → M σ O O
  replace : O → PStr → PStr → M σ O O
  /-- `o.startswith(t)`, before its truth test. -/
  startswith : O → PStr → M σ O O
  /-- The characters of `o`, where a `str` is asked for. -/
  strOf : O → M σ O PStr
  /-- `"".join(parts)`. -/
  join : List O → M σ O PStr
  /-- `d.get(k)` and the dict after `d[k] = v`; `hash` and `==` of the keys can raise. -/
  dget : {α : Type} → List (O × α) → O → M σ O (Option α)
  dset : {α : Type} → List (O × α) → O → α → M σ O (List (O × α))
  /-- `isinstance(e, StopIteration)`. -/
  isStop : Exn O → Bool
  /-- `self.traverse(node)`, `super().visit(node)` and `self._write_ftstring_inner(node, is_format_spec=...)`, the calls that go
  down the tree. -/
  traverse : O → M σ O Unit
  nvisit : O → M σ O Unit
  inner : O → Bool → M σ O Unit
  /-- No iteration here goes on after so many items; one that would is left open (`Exn.fuel` is no outcome of Python). -/
  fuel : Nat

/-! ### The state -/

namespace US
/-- `self._source`. -/
def source (s : US σ O) : List O := s.bufs.getD s.cur []
/-- The state after `self._source.extend(xs)`. -/
def put (s : US σ O) (xs : List O) : US σ O := { s with bufs := s.bufs.modify s.cur (· ++ xs) }
/-- The state after the text `t`. -/
def txt (s : US σ O) (W : World σ O) (t : String) : US σ O := s.put [W.str (cs t)]
/-- The state after `t`, in a new line with four spaces for each level, or after `"; "` in the interactive mode at the top level;
nothing goes before `t` if it is the first part of the source. -/
def lineP (s : US σ O) (W : World σ O) (semi : Bool) (t : PStr) : US σ O :=
  let sep (x : String) : List O := if s.source = [] then [] else [W.str (cs x)]
  if s.inter = true ∧ s.indent = 0 ∧ semi = true then s.put (sep "; " ++ [W.str t])
  else s.put (sep "\n" ++ [W.str (List.replicate (4 * s.indent.toNat) 32 ++ t)])
def line (s : US σ O) (W : World σ O) (semi : Bool) (t : String) : US σ O := s.lineP W semi (cs t)
/-- The state after `t` if `c` holds, and else the same. -/
def txtIf (s : US σ O) (W : World σ O) (c : Prop) [Decidable c] (t : String) : US σ O := if c then s.txt W t else s
/-- The state in a block: after `:` and the text `extra`, if there is one that is not empty, one level deeper. -/
def opened (s : US σ O) (W : World σ O) (extra : Option PStr) : US σ O :=
  let s := if extra.getD [] = [] then s.txt W ":" else (s.txt W ":").put [W.str (extra.getD [])]
  { s with indent := s.indent + 1 }
/-- One level back. -/
def back (s : US σ O) : US σ O := { s with indent := s.indent - 1 }
/-- `self._source = []`, for a new list. -/
def newBuf (s : US σ O) : US σ O := { s with bufs := s.bufs ++ [[]], cur := s.bufs.length }
/-- A new unparser. -/
def fresh (x : σ) : US σ O := ⟨[[]], 0, [], [], 0, false, false, x⟩
end US

def getS : M σ O (US σ O) := fun s => (.ok s, s)
def modS (f : US σ O → US σ O) : M σ O Unit := fun s => (.ok (), f s)

/-- The method is done: nothing is returned. -/
def Done (R : Out (US σ O) O Unit) (s : US σ O) : Prop := R = (.ok (), s)

/-- The outcome of the body `f` for the arguments `x` is the one that `S` describes, and there is no other. -/
def Exactly (f : {σ O : Type} → World σ O → O → M σ O Unit)
    (S : {σ O : Type} → World σ O → O → US σ O → Out (US σ O) O Unit → Prop) : Prop :=
  ∀ (σ O : Type) (W : World σ O) (node : O) (s : US σ O) (R : Out (US σ O) O Unit), S W node s R ↔ R = f W node s

/-- `Exactly` for a method that returns a value, of the type `A O`. -/
def ExactlyV (A : Type → Type) (f : {σ O : Type} → World σ O → O → M σ O (A O))
    (S : {σ O : Type} → World σ O → O → US σ O → Out (US σ O) O (A O) → Prop) : Prop :=
  ∀ (σ O : Type) (W : World σ O) (node : O) (s : US σ O) (R : Out (US σ O) O (A O)), S W node s R ↔ R = f W node s

@[vis] theorem then_getS (s : US σ O) (R : Out (US σ O) O β) (k : US σ O → US σ O → Prop) : Then (getS s) R k ↔ k s s :=
  then_ok s s R k
@[vis] theorem then_modS (f : US σ O → US σ O) (s : US σ O) (R : Out (US σ O) O β) (k : Unit → US σ O → Prop) :
    Then (modS f s) R k ↔ k () (f s) := then_ok () (f s) R k

attribute [vis] then_bind then_pure then_raise then_ite then_ok

theorem done_iff (m : M σ O Unit) (s : US σ O) (R : Out (US σ O) O Unit) : R = m s ↔ Then (m s) R fun _ s => Done R s :=
  (then_last _ _).symm

/-- The outcome is that of `r`. -/
theorem then_done (r R : Out (US σ O) O Unit) : Then r R (fun _ s => Done R s) ↔ R = r := then_last _ _

@[vis] theorem eq_bind (m : M σ O α) (f : α → M σ O β) (s : US σ O) (r : Out (US σ O) O β) :
    r = (m >>= f) s ↔ Then (m s) r fun a s => r = f a s := by
  rw [bind_run]
  rcases m s with ⟨e | a, s1⟩
  · simp only [then_error]
  · simp only [then_ok]
@[vis] theorem eq_ite (c : Prop) [Decidable c] (a b : M σ O α) (s : US σ O) (r : Out (US σ O) O α) :
    r = (if c then a else b) s ↔ if c then r = a s else r = b s := by split <;> rfl
@[vis] theorem eq_pure (a : α) (s : US σ O) (r : Out (US σ O) O α) : r = (pure a : M σ O α) s ↔ r = (.ok a, s) := Iff.rfl

/-- `try: m finally: self.x = ...`. -/
theorem finallyS_run (m : M σ O α) (f : US σ O → US σ O) (s : US σ O) : finallyX m (modS f) s = ((m s).1, f (m s).2) := rfl

/-! ### Output -/

variable (W : World σ O)

/-- `write(*text)`, :104-106. -/
def write (text : List O) : M σ O Unit := modS (·.put text)
/-- `self.write(t)` for a `str`. -/
def wrP (t : PStr) : M σ O Unit := write [W.str t]
def wr (t : String) : M σ O Unit := wrP W (cs t)

/-- `if c: self.write(t)`. -/
def wrIf (c : Bool) (t : String) : M σ O Unit := if c then wr W t else pure ()

/-- `if c: self.write(t) else: self.write(u)`. -/
def wrElse (c : Bool) (t u : String) : M σ O Unit := if c then wr W t else wr W u

/-- `if c: self.write(*text)`. -/
def writeIf (c : Bool) (text : List O) : M σ O Unit := if c then write text else pure ()

/-- `maybe_newline()`, :84-87. -/
def maybeNewline : M σ O Unit := do
  let s ← getS
  if !s.source.isEmpty then wr W "\n"

/-- `maybe_semicolon()`, :89-92. -/
def maybeSemicolon : M σ O Unit := do
  let s ← getS
  if !s.source.isEmpty then wr W "; "

/-- `fill(text, allow_semicolon=...)`, :94-102. -/
def fillP (text : PStr) (semi : Bool) : M σ O Unit := do
  let s ← getS
  if s.inter && (s.indent == 0 && semi) then
    maybeSemicolon W
    wrP W text
  else
    maybeNewline W
    let s ← getS
    wrP W (List.replicate (4 * s.indent.toNat) 32 ++ text)
def fill (text : String) (semi : Bool := true) : M σ O Unit := fillP W (cs text) semi

/-- `with self.buffered() as buffer: body`, :108-116: the list `buffer` as `body` leaves it. -/
def buffered (body : M σ O Unit) : M σ O (List O) := do
  let s ← getS
  modS (·.newBuf)
  body
  modS fun s' => { s' with cur := s.cur }
  let s' ← getS
  return s'.bufs.getD s.bufs.length []

/-- `with self.block(extra=extra): body`, :118-130. -/
def block (extra : Option PStr) (body : M σ O Unit) : M σ O Unit := do
  wr W ":"
  if extra.getD [] != [] then wrP W (extra.getD [])
  modS fun s => { s with indent := s.indent + 1 }
  body
  modS fun s => { s with indent := s.indent - 1 }

/-- `with self.delimit(start, end): body`, :132-139. -/
def delimit (start end_ : String) (body : M σ O Unit) : M σ O Unit := do
  wr W start
  body
  wr W end_

/-- `with self.delimit_if(start, end, condition): body`, :141-145. -/
def delimitIf (start end_ : String) (condition : Bool) (body : M σ O Unit) : M σ O Unit :=
  if condition then delimit W start end_ body else body

/-- `get_precedence(node)`, :151-152. -/
def getPrecedence (node : O) : M σ O Nat := do
  let s ← getS
  let p ← W.dget s.prec node
  return p.getD pTest

/-- `set_precedence(precedence, *nodes)`, :154-156. -/
def setPrecedence (precedence : Nat) : List O → M σ O Unit
  | [] => pure ()
  | node :: nodes => do
    let s ← getS
    let d ← W.dset s.prec node precedence
    modS fun s => { s with prec := d }
    setPrecedence precedence nodes

/-- `with self.require_parens(precedence, node): body`, :147-149. -/
def requireParens (precedence : Nat) (node : O) (body : M σ O Unit) : M σ O Unit := do
  let p ← getPrecedence W node
  delimitIf W "(" ")" (decide (p > precedence)) body

/-! ### Loops -/

/-- `for x in it: b = f(b, x)`, with the variables `b` of the loop. -/
def forIt (it : O) (f : β → O → M σ O β) (b : β) : M σ O β :=
  whileX (fun b => do
    let x ← W.next it
    match x with
    | none => return .inr b
    | some x => return .inl (← f b x)) W.fuel b

/-- `for x in xs: ...`. -/
def forIn_ (xs : O) (f : β → O → M σ O β) (b : β) : M σ O β := do
  let it ← W.iter xs
  forIt W it f b

/-- `interleave(inter, f, seq)`, :62-72. `f` can use variables `b` of its closure. -/
def interleave (inter : M σ O Unit) (f : β → O → M σ O β) (seq : O) (b : β) : M σ O Unit := do
  let it ← W.iter seq
  let r ← tryX (do
      let x ← W.next it
      match x with
      | none => return none
      | some x => return some (← f b x)) W.isStop fun _ => return none
  match r with
  | none => return ()
  | some b => do
    let _ ← forIt W it (fun b x => do inter; f b x) b
    return ()

/-- `items_view(traverser, items)`, :74-82. -/
def itemsView (traverser : O → M σ O Unit) (items : O) : M σ O Unit := do
  let n ← W.len items
  if n = 1 then
    let x ← W.item items 0
    traverser x
    wr W ","
  else interleave W (wr W ", ") (fun _ x => traverser x) items ()

/-! ### Rules -/

@[vis] theorem then_write (xs : List O) (s : US σ O) (R : Out (US σ O) O β) (k : Unit → US σ O → Prop) :
    Then (write xs s) R k ↔ k () (s.put xs) := by simp only [write, vis]
@[vis] theorem then_wrP (t : PStr) (s : US σ O) (R : Out (US σ O) O β) (k : Unit → US σ O → Prop) :
    Then (wrP W t s) R k ↔ k () (s.put [W.str t]) := by simp only [wrP, vis]
@[vis] theorem then_wr (t : String) (s : US σ O) (R : Out (US σ O) O β) (k : Unit → US σ O → Prop) :
    Then (wr W t s) R k ↔ k () (s.txt W t) := by simp only [wr, vis, US.txt]

@[vis] theorem then_wrIf (c : Bool) (t : String) (s : US σ O) (R : Out (US σ O) O β) (k : Unit → US σ O → Prop) :
    Then (wrIf W c t s) R k ↔ k () (s.txtIf W (c = true) t) := by cases c <;> simp [wrIf, vis, US.txtIf]

@[vis] theorem then_writeIf (c : Bool) (xs : List O) (s : US σ O) (R : Out (US σ O) O β) (k : Unit → US σ O → Prop) :
    Then (writeIf c xs s) R k ↔ k () (if c then s.put xs else s) := by cases c <;> simp [writeIf, vis]
@[vis] theorem then_wrElse (c : Bool) (t u : String) (s : US σ O) (R : Out (US σ O) O β) (k : Unit → US σ O → Prop) :
    Then (wrElse W c t u s) R k ↔ k () (s.txt W (if c then t else u)) := by cases c <;> simp [wrElse, vis]

@[vis] theorem then_block (extra : Option PStr) (body : M σ O Unit) (s : US σ O) (R : Out (US σ O) O β)
    (k : Unit → US σ O → Prop) :
    Then (block W extra body s) R k ↔ Then (body (s.opened W extra)) R fun _ s => k () s.back := by
  by_cases h : extra.getD [] = [] <;> simp [block, vis, h, US.opened, US.back]

theorem put_put (s : US σ O) (a b : List O) : (s.put a).put b = s.put (a ++ b) := by
  simp only [US.put]
  congr 1
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_modify]
  by_cases h : s.cur = i <;> simp [h, Function.comp_def]

@[vis] theorem then_fillP (t : PStr) (semi : Bool) (s : US σ O) (R : Out (US σ O) O β) (k : Unit → US σ O → Prop) :
    Then (fillP W t semi s) R k ↔ k () (s.lineP W semi t) := by
  have e (x : String) : (s.txt W x).indent = s.indent := rfl
  by_cases hs : s.source = [] <;> by_cases h : s.inter = true ∧ s.indent = 0 ∧ semi = true <;>
  · have h' := h
    simp only [← Bool.and_eq_true, ← beq_iff_eq (a := s.indent)] at h'
    simp only [fillP, maybeSemicolon, maybeNewline, vis, US.lineP, h, h', hs, List.isEmpty_iff, Bool.not_eq_true',
      ite_true, ite_false, Bool.false_eq_true, List.nil_append, ← Bool.not_eq_true, not_true_eq_false, not_false_eq_true, e]
    try simp [US.txt, put_put]
@[vis] theorem then_fill (t : String) (semi : Bool) (s : US σ O) (R : Out (US σ O) O β) (k : Unit → US σ O → Prop) :
    Then (fill W t semi s) R k ↔ k () (s.line W semi t) := by simp only [fill, vis, US.line]

@[vis] theorem then_buffered (body : M σ O Unit) (s : US σ O) (R : Out (US σ O) O β) (k : List O → US σ O → Prop) :
    Then (buffered body s) R k ↔
      Then (body s.newBuf) R fun _ s' => k (s'.bufs.getD s.bufs.length []) { s' with cur := s.cur } := by
  simp only [buffered, vis]

@[vis] theorem then_delimit (a b : String) (body : M σ O Unit) (s : US σ O) (R : Out (US σ O) O β) (k : Unit → US σ O → Prop) :
    Then (delimit W a b body s) R k ↔ Then (body (s.txt W a)) R fun _ s => k () (s.txt W b) := by simp only [delimit, vis]

@[vis] theorem then_delimitIf (a b : String) (c : Bool) (body : M σ O Unit) (s : US σ O) (R : Out (US σ O) O β)
    (k : Unit → US σ O → Prop) :
    Then (delimitIf W a b c body s) R k ↔
      Then (body (s.txtIf W (c = true) a)) R fun _ s => k () (s.txtIf W (c = true) b) := by
  cases c <;> simp only [delimitIf, vis, US.txtIf, ite_true, ite_false, Bool.false_eq_true]

/-- After `get_precedence(node)`. -/
def Prec (node : O) (s : US σ O) (R : Out (US σ O) O β) (k : Nat → US σ O → Prop) : Prop :=
  Then (W.dget s.prec node s) R fun p s => k (p.getD pTest) s

@[vis] theorem then_getPrecedence (node : O) (s : US σ O) (R : Out (US σ O) O β) (k : Nat → US σ O → Prop) :
    Then (getPrecedence W node s) R k ↔ Prec W node s R k := by simp only [getPrecedence, vis, Prec]

/-- After `set_precedence(p, *nodes)`: the dict entry of each node in turn is `p`. -/
def SetPrec (p : Nat) (R : Out (US σ O) O β) (k : US σ O → Prop) : List O → US σ O → Prop
  | [], s => k s
  | node :: nodes, s => Then (W.dset s.prec node p s) R fun d s => SetPrec p R k nodes { s with prec := d }

@[vis] theorem then_setPrecedence (p : Nat) : ∀ (nodes : List O) (s : US σ O) (R : Out (US σ O) O β) (k : Unit → US σ O → Prop),
    Then (setPrecedence W p nodes s) R k ↔ SetPrec W p R (k ()) nodes s
  | [], s, R, k => by simp only [setPrecedence, vis, SetPrec]
  | x :: xs, s, R, k => by simp only [setPrecedence, vis, SetPrec, then_setPrecedence p xs]

/-- `body` with `(` before and `)` after it if the precedence set for `node` is above `p`. -/
def Parens (p : Nat) (node : O) (s : US σ O) (R : Out (US σ O) O β) (body : US σ O → (US σ O → Prop) → Prop)
    (k : US σ O → Prop) : Prop :=
  Prec W node s R fun q s => body (s.txtIf W (q > p) "(") fun s => k (s.txtIf W (q > p) ")")

@[vis] theorem then_requireParens (p : Nat) (node : O) (body : M σ O Unit) (s : US σ O) (R : Out (US σ O) O β)
    (k : Unit → US σ O → Prop) :
    Then (requireParens W p node body s) R k ↔ Parens W p node s R (fun s k => Then (body s) R fun _ s => k s) (k ()) := by
  simp only [requireParens, vis, Parens, decide_eq_true_eq, US.txtIf]

/-- `for x in it`: each item goes through `step`, which hands the variables of the loop on. -/
def Each (it : O) (R : Out (US σ O) O γ) (step : β → O → US σ O → (β → US σ O → Prop) → Prop) (k : β → US σ O → Prop) (b : β)
    (s : US σ O) : Prop :=
  LoopThen (fun b s again (stop : β → US σ O → Prop) => Then (W.next it s) R fun x s =>
    match x with
    | none => stop b s
    | some x => step b x s again) R k W.fuel b s

@[vis] theorem then_forIt (it : O) (f : β → O → M σ O β) (b : β) (s : US σ O) (R : Out (US σ O) O γ) (k : β → US σ O → Prop) :
    Then (forIt W it f b s) R k ↔ Each W it R (fun b x s again => Then (f b x s) R again) k b s := by
  unfold forIt Each
  refine (loop_iff id (fun b s again => ?_) W.fuel b s).symm
  simp only [vis]
  refine then_congr fun x s => ?_
  cases x <;> simp only [vis, onward, id]

@[vis] theorem then_whileX (pass : β → M σ O (β ⊕ α)) (n : Nat) (b : β) (s : US σ O) (R : Out (US σ O) O γ)
    (k : α → US σ O → Prop) :
    Then (whileX pass n b s) R k ↔ LoopThen (fun b s again stop => Then (pass b s) R (onward again stop)) R k n b s :=
  (loop_iff id (fun _ _ _ => Iff.rfl) n b s).symm
attribute [vis] onward_inl onward_inr

/-- `for x in xs`. -/
def ForIn (xs : O) (s : US σ O) (R : Out (US σ O) O γ) (step : β → O → US σ O → (β → US σ O → Prop) → Prop) (b : β)
    (k : β → US σ O → Prop) : Prop :=
  Then (W.iter xs s) R fun it s => Each W it R step k b s

@[vis] theorem then_forIn (xs : O) (f : β → O → M σ O β) (b : β) (s : US σ O) (R : Out (US σ O) O γ) (k : β → US σ O → Prop) :
    Then (forIn_ W xs f b s) R k ↔ ForIn W xs s R (fun b x s again => Then (f b x s) R again) b k := by
  simp only [forIn_, vis, ForIn]

/-- `interleave` over `seq`: `item b x s r` says that the outcome of the item `x` is `r`. After the first item `sep` comes before
each. A `StopIteration` that comes out of the first item, and not of `next`, ends the loop as if the items were at an end, and
goes no further; one of a later item goes out. -/
def Sep (seq : O) (s : US σ O) (R : Out (US σ O) O γ) (sep : US σ O → (US σ O → Prop) → Prop)
    (item : β → O → US σ O → Out (US σ O) O β → Prop) (b : β) (k : US σ O → Prop) : Prop :=
  Then (W.iter seq s) R fun it s => Tries (W.next it s) W.isStop R (fun x s =>
    match x with
    | none => k s
    | some x => ∃ r, item b x s r ∧ Tries r W.isStop R
        (Each W it R (fun b x s again => sep s fun s => ∃ r, item b x s r ∧ Then r R again) fun _ s => k s)
        fun _ s => k s) fun _ s => k s

theorem tries_bind (m : M σ O α) (f : α → M σ O β) (p : Exn O → Bool) (s : US σ O) (R : Out (US σ O) O γ)
    (k : β → US σ O → Prop) (h : Exn O → US σ O → Prop) :
    Tries ((m >>= f) s) p R k h ↔ Tries (m s) p R (fun a s => Tries (f a s) p R k h) h := by
  rw [bind_run]
  rcases m s with ⟨e | a, s1⟩
  · simp only [tries_error]
  · simp only [tries_ok]

theorem then_interleave (inter : M σ O Unit) (f : β → O → M σ O β) (seq : O) (b : β) (s : US σ O) (R : Out (US σ O) O γ)
    (k : Unit → US σ O → Prop) :
    Then (interleave W inter f seq b s) R k ↔
      Sep W seq s R (fun s k => Then (inter s) R fun _ s => k s) (fun b x s r => r = f b x s) b (k ()) := by
  simp only [interleave, Sep, then_bind, then_try, tries_bind, exists_eq_left]
  refine then_congr fun it s => tries_congr (fun x s => ?_) fun e s => by simp only [vis]
  cases x with
  | none => simp only [pure_run, tries_ok, vis]
  | some x =>
    simp only [tries_bind, pure_run]
    refine tries_congr (fun b s => ?_) fun e s => by simp only [vis]
    simp only [tries_ok, vis]

/-- `interleave` with a text between the items. -/
abbrev SepTxt (t : String) (seq : O) (s : US σ O) (R : Out (US σ O) O γ) (item : β → O → US σ O → Out (US σ O) O β → Prop) (b : β)
    (k : US σ O → Prop) : Prop := Sep W seq s R (fun s k => k (s.txt W t)) item b k

@[vis] theorem then_interleave_wr (t : String) (f : β → O → M σ O β) (seq : O) (b : β) (s : US σ O) (R : Out (US σ O) O γ)
    (k : Unit → US σ O → Prop) :
    Then (interleave W (wr W t) f seq b s) R k ↔ SepTxt W t seq s R (fun b x s r => r = f b x s) b (k ()) := by
  rw [then_interleave]; simp only [vis]

/-- `items_view`: a single item has a comma after it, and else there is `", "` between the items. -/
def Items (items : O) (s : US σ O) (R : Out (US σ O) O γ) (item : O → US σ O → Out (US σ O) O Unit → Prop) (k : US σ O → Prop) :
    Prop :=
  Then (W.len items s) R fun n s =>
  if n = 1 then Then (W.item items 0 s) R fun x s => ∃ r, item x s r ∧ Then r R fun _ s => k (s.txt W ",")
  else SepTxt W ", " items s R (fun _ x => item x) () k

@[vis] theorem then_itemsView (f : O → M σ O Unit) (items : O) (s : US σ O) (R : Out (US σ O) O γ) (k : Unit → US σ O → Prop) :
    Then (itemsView W f items s) R k ↔ Items W items s R (fun x s r => r = f x s) (k ()) := by
  simp only [itemsView, vis, Items, exists_eq_left]

/-! ### Fields -/

/-- `node.name` as a condition. -/
def has (node : O) (name : String) : M σ O Bool := do W.truth (← W.getattr node name)
/-- `self.traverse(node.name)`. -/
def child (node : O) (name : String) : M σ O Unit := do W.traverse (← W.getattr node name)
/-- `self.set_precedence(p, node.name)`. -/
def setField (p : Nat) (node : O) (name : String) : M σ O Unit := do setPrecedence W p [← W.getattr node name]
/-- `self.write(node.name)`. -/
def writeField (node : O) (name : String) : M σ O Unit := do write [← W.getattr node name]
/-- `self.interleave(lambda: self.write(t), self.traverse, node.name)`. -/
def sepField (t : String) (node : O) (name : String) : M σ O Unit := do
  interleave W (wr W t) (fun _ x => W.traverse x) (← W.getattr node name) ()

/-- `node.name` as a condition. -/
def Has (node : O) (name : String) (s : US σ O) (R : Out (US σ O) O β) (k : Bool → US σ O → Prop) : Prop :=
  Then (W.getattr node name s) R fun v s => Then (W.truth v s) R k
/-- The child `node.name` is written, with the precedence it has. -/
def Child (node : O) (name : String) (s : US σ O) (R : Out (US σ O) O β) (k : US σ O → Prop) : Prop :=
  Then (W.getattr node name s) R fun v s => Then (W.traverse v s) R fun _ s => k s
/-- The precedence of the child `node.name` is set to `p`. -/
def SetField (p : Nat) (node : O) (name : String) (s : US σ O) (R : Out (US σ O) O β) (k : US σ O → Prop) : Prop :=
  Then (W.getattr node name s) R fun v s => Then (W.dset s.prec v p s) R fun d s => k { s with prec := d }
/-- The child `node.name` is written at the precedence `p`: it is read twice, and its dict entry is `p` when it is written. -/
def ChildAt (p : Nat) (node : O) (name : String) (s : US σ O) (R : Out (US σ O) O β) (k : US σ O → Prop) : Prop :=
  SetField W p node name s R fun s => Child W node name s R k
/-- The children in the list `node.name` are written with `t` between them. -/
def Children (t : String) (node : O) (name : String) (s : US σ O) (R : Out (US σ O) O β) (k : US σ O → Prop) : Prop :=
  Then (W.getattr node name s) R fun v s => SepTxt W t v s R (fun _ x s r => r = W.traverse x s) () k

@[vis] theorem then_has (node : O) (n : String) (s : US σ O) (R : Out (US σ O) O β) (k : Bool → US σ O → Prop) :
    Then (has W node n s) R k ↔ Has W node n s R k := by simp only [has, vis, Has]
@[vis] theorem then_child (node : O) (n : String) (s : US σ O) (R : Out (US σ O) O β) (k : Unit → US σ O → Prop) :
    Then (child W node n s) R k ↔ Child W node n s R (k ()) := by simp only [child, vis, Child]
@[vis] theorem then_setField (p : Nat) (node : O) (n : String) (s : US σ O) (R : Out (US σ O) O β) (k : Unit → US σ O → Prop) :
    Then (setField W p node n s) R k ↔ SetField W p node n s R (k ()) := by simp only [setField, vis, SetField, SetPrec]
@[vis] theorem then_writeField (node : O) (n : String) (s : US σ O) (R : Out (US σ O) O β) (k : Unit → US σ O → Prop) :
    Then (writeField W node n s) R k ↔ Then (W.getattr node n s) R fun v s => k () (s.put [v]) := by simp only [writeField, vis]
@[vis] theorem then_sepField (t : String) (node : O) (n : String) (s : US σ O) (R : Out (US σ O) O β) (k : Unit → US σ O → Prop) :
    Then (sepField W t node n s) R k ↔ Children W t node n s R (k ()) := by simp only [sepField, vis, Children]

end
end PyLean.PyGrammar.Unparse.Vis
