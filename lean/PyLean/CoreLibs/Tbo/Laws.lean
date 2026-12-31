import PyLean.CoreLibs.Tbo.Model

/-! What each of these functions of Python/traceback.c gives, for each state and each outside (CPython 3.15.2) -/

namespace PyLean.CoreLibs.Tbo

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt PyLean.CoreLibs.Exs
open PyLean.CoreLibs.Osv (u8)

structure Fns where
  create : ∀ {O S : Type} [DecidableEq O], World O S → Option O → Option O → Int → Int → P O S (Option O)
  new : ∀ {O S : Type} [DecidableEq O], World O S → O → Option O → Int → Int → P O S (Option O)
  dir : ∀ {O S : Type} [DecidableEq O], World O S → P O S (Option O)
  getNext : ∀ {O S : Type} [DecidableEq O], World O S → O → St O S → O
  codeLine : ∀ {O S : Type} [DecidableEq O], World O S → O → St O S → Int
  getLineno : ∀ {O S : Type} [DecidableEq O], World O S → O → P O S (Option O)
  setNext : ∀ {O S : Type} [DecidableEq O], World O S → O → Option O → P O S Int
  fromFrame : ∀ {O S : Type} [DecidableEq O], World O S → Option O → O → P O S (Option O)
  here : ∀ {O S : Type} [DecidableEq O], World O S → O → P O S Int
  add : ∀ {O S : Type} [DecidableEq O], World O S → List Nat → List Nat → Int → P O S Unit
def fns : Fns where
  create := create_
  new := new_
  dir := dir_
  getNext := getNext_
  codeLine := codeLine_
  getLineno := getLineno_
  setNext := setNext_
  fromFrame := fromFrame_
  here := here_
  add := add_

section
variable {O S : Type} [DecidableEq O] (W : World O S)
/-- A call whose answer is the answer, and NULL when it raises -/
def Ans (r : Except O O × St O S) (y : R O S (Option O)) : Prop := Call r (fun s => y = (.ok none, s)) fun a s => y = (.ok (some a), s)
/-- An exception of class c with the text of the pieces is set, and the answer is r. -/
def Says {α : Type} (c : O) (f : List (Pc O)) (r : α) (s : St O S) (y : R O S α) : Prop := Behind (TextAt W.toWorld c (W.fmt f (s.set none))) y fun _ s => y = (.ok r, s)
def CreateAt (next frame : Option O) (lasti lineno : Int) (s : St O S) (y : R O S (Option O)) : Prop :=
  let ok := (∀ n, next = some n → W.isTb n s = true) ∧ ∃ f, frame = some f ∧ W.isFrame f s = true
  (¬ok → Says W W.systemError [.s (u8 "Python/traceback.c"), .t ":", .d 86, .t ": bad argument to internal function"] none s y) ∧
  (ok → ∀ f, frame = some f → Ans (W.newTb next f lasti lineno s) y)
/-- v is an object whose type is not traceback: TypeError with the name of the type, not cut -/
def Wrong {α : Type} (text : String) (v : O) (r : α) (s : St O S) (y : R O S α) : Prop := Says W W.typeError [.t text, .t (W.tpName (W.typeOf v s) s), .t "'"] r s y
/-- The chain of tb_next from v; its n-th member (`up`) -/
def chain (v : Option O) (s : St O S) (n : Nat) : Option O := v.bind fun v => up (fun a => W.next a s) v n
def SetNextAt (self : O) (v : Option O) (s : St O S) (y : R O S Int) : Prop :=
  let go (v : Option O) := ((∃ n, chain W v s n = some self) ∧ Says W W.valueError [.t "traceback loop detected"] (-1) s y) ∨
    ((∀ n, chain W v s n ≠ some self) ∧ (∃ n, chain W v s n = none) ∧ y = (.ok 0, W.setNext self v s))
  Opt v (Says W W.typeError [.t "can't delete tb_next attribute"] (-1) s y) fun v => (v = W.none → go none) ∧
    (v ≠ W.none → (W.isTb v s = false → Wrong W "expected traceback object, got '" v (-1) s y) ∧ (W.isTb v s = true → go (some v)))
/-- The exception e gets a traceback with this frame in front of the one that it has, and is set again; when none can be made, that exception is set, with e as its context. -/
def HereAt (frame : O) (s : St O S) (y : R O S Int) : Prop := Opt s.cur (y = (.error (.new "CRASH" "NULL"), s.set none)) fun e =>
  Behind (CreateAt W (W.tb e (s.set none)) (some frame) (2 * W.instr frame (s.set none)) (-1) (s.set none)) y fun b s => Opt b
    (Behind (Chain1At (some e) s) y fun _ s => y = (.ok (-1), s)) fun b => Call (W.setTb e b s) (fun s => y = (.ok 0, s.set (some e))) fun _ s => y = (.ok 0, s.set (some e))
def AddAt (func file : List Nat) (line : Int) (s : St O S) (y : R O S Unit) : Prop :=
  let fail (s' : St O S) := Chain1At s.cur s' y
  Call (W.newDict (s.set none)) fail fun g s' => Call (W.newCode file func line s') fail fun c s' => Call (W.newFrame c g s') fail fun f s' =>
    Behind (HereAt W f ((W.setLine f line s').set s.cur)) y fun _ s => y = (.ok (), s)
end

/-- One field for each function -/
structure Law (F : Fns) : Prop where
  create : ∀ {O S : Type} [DecidableEq O] (W : World O S) n f i l s y, CreateAt W n f i l s y ↔ Gives (F.create W n f i l) s y
  new : ∀ {O S : Type} [DecidableEq O] (W : World O S) n f i l s y, ((n = W.none → CreateAt W none f i l s y) ∧ (n ≠ W.none →
      (W.isTb n s = false → Wrong W "expected traceback object or None, got '" n none s y) ∧ (W.isTb n s = true → CreateAt W (some n) f i l s y))) ↔ Gives (F.new W n f i l) s y
  dir : ∀ {O S : Type} [DecidableEq O] (W : World O S) s y, Ans (W.strList ["tb_frame", "tb_next", "tb_lasti", "tb_lineno"] s) y ↔ Gives (F.dir W) s y
  getNext : ∀ {O S : Type} [DecidableEq O] (W : World O S) t s, (W.next t s = none → F.getNext W t s = W.none) ∧ ∀ n, W.next t s = some n → F.getNext W t s = n
  codeLine : ∀ {O S : Type} [DecidableEq O] (W : World O S) t s, F.codeLine W t s = W.lineAt (W.frame t s) (W.lasti t s) s
  getLineno : ∀ {O S : Type} [DecidableEq O] (W : World O S) t s y, ((W.lineno t s ≠ -1 → Ans (W.int (W.lineno t s) s) y) ∧ (W.lineno t s = -1 → ∀ n, n = W.lineAt (W.frame t s) (W.lasti t s) s →
      (n < 0 → y = (.ok (some W.none), s)) ∧ (0 ≤ n → Ans (W.int n s) y))) ↔ Gives (F.getLineno W t) s y
  setNext : ∀ {O S : Type} [DecidableEq O] (W : World O S) t v s y, SetNextAt W t v s y ↔ Gives (F.setNext W t v) s y
  fromFrame : ∀ {O S : Type} [DecidableEq O] (W : World O S) n f s y, CreateAt W n (some f) (2 * W.instr f s) (-1) s y ↔ Gives (F.fromFrame W n f) s y
  here : ∀ {O S : Type} [DecidableEq O] (W : World O S) f s y, HereAt W f s y ↔ Gives (F.here W f) s y
  add : ∀ {O S : Type} [DecidableEq O] (W : World O S) func file line s y, AddAt W func file line s y ↔ Gives (F.add W func file line) s y
end PyLean.CoreLibs.Tbo
