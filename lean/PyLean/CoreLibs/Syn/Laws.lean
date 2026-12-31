import PyLean.CoreLibs.Syn.Model

/-! What each of these functions of Python/errors.c gives, for each state and each outside (CPython 3.15.2) -/

namespace PyLean.CoreLibs.Syn

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt PyLean.CoreLibs.Exs
open PyLean.CoreLibs.Gal (Made)
open PyLean.CoreLibs.Osv (u8)

structure Fns where
  text : ∀ {O S : Type} [DecidableEq O], World O S → List Nat → Int → List Nat → P O S (Option O)
  decoded : ∀ {O S : Type} [DecidableEq O], World O S → Option O → Int → Option (List Nat) → P O S (Option O)
  progObj : ∀ {O S : Type} [DecidableEq O], World O S → Option O → Int → P O S (Option O)
  prog : ∀ {O S : Type} [DecidableEq O], World O S → Option (List Nat) → Int → P O S (Option O)
  locEx : ∀ {O S : Type} [DecidableEq O], World O S → Option O → Int → Int → Int → Int → P O S Unit
  loc : ∀ {O S : Type} [DecidableEq O], World O S → Option O → Int → Int → P O S Unit
  locC : ∀ {O S : Type} [DecidableEq O], World O S → Option (List Nat) → Int → Int → P O S Unit
  locLine : ∀ {O S : Type} [DecidableEq O], World O S → Option (List Nat) → Int → P O S Unit
  raise' : ∀ {O S : Type} [DecidableEq O], World O S → O → Option O → Int → Int → Int → Int → P O S Unit
  emit : ∀ {O S : Type} [DecidableEq O], World O S → Nat → O → O → Int → Int → Int → Int → Option O → P O S Int
def fns : Fns where
  text := text_
  decoded := decoded_
  progObj := progObj_
  prog := prog_
  locEx := locEx_
  loc := loc_
  locC := locC_
  locLine := locLine_
  raise' := raise_
  emit := emit_

/-- The first line of the bytes, with \n for \n, \r and \r\n at its end, and what is behind it -/
def line : List Nat → List Nat × List Nat
  | [] => ([], [])
  | 13 :: 10 :: l => ([10], l)
  | c :: l => if c = 13 ∨ c = 10 then ([10], l) else let (a, r) := line l; (c :: a, r)
/-- Line k, counted from 0 -/
def lineAt : List Nat → Nat → Option (List Nat)
  | l, 0 => if l = [] then none else some (line l).1
  | l, k + 1 => lineAt (line l).2 k

section
variable {O S : Type} [DecidableEq O] (W : World O S)
abbrev Null (y : R O S (Option O)) (s : St O S) : Prop := y = (.ok none, s)
/-- The bytes a are the text of line lineno, at most 999 of them, without a byte order mark in line 1. -/
def IsLine (l : List Nat) (lineno : Int) (a : List Nat) : Prop := ∃ b, (lineno ≤ 0 → b = []) ∧ (0 < lineno → ∃ c, lineAt l (lineno.toNat - 1) = some c ∧ b = c.take 999) ∧
  ((lineno = 1 ∧ ∃ r, b = 239 :: 187 :: 191 :: r ∧ a = r) ∨ (¬(lineno = 1 ∧ ∃ r, b = 239 :: 187 :: 191 :: r) ∧ a = b))
/-- err_programtext(): NULL without such a line and for text that cannot be decoded, and no exception -/
def TextOf (l : List Nat) (lineno : Int) (enc : List Nat) (s : St O S) (y : R O S (Option O)) : Prop :=
  ((¬∃ a, IsLine l lineno a) → Null y s) ∧ ∀ a, IsLine l lineno a → Call (W.decode a enc s) (fun s => Null y (s.set none)) fun x s => y = (.ok (some x), s)
def DecodedAt (f : Option O) (lineno : Int) (enc : Option (List Nat)) (s : St O S) (y : R O S (Option O)) : Prop := Opt f (Null y s) fun f =>
  (lineno ≤ 0 → Null y s) ∧ (¬lineno ≤ 0 → Call (W.fopen f s) (fun s => Null y (s.set none)) fun l s => Opt enc
    (let go (e : List Nat) (s : St O S) := Made (W.seek f s) fun b s => (b = true → TextOf W l lineno e s y) ∧ (b = false → Null y s)
     Call (W.findEncoding f s) (fun s => go (u8 "utf-8") (s.set none)) fun e s => Opt e (go (u8 "utf-8") (s.set none)) fun e => go e s)
    fun e => TextOf W l lineno e s y)
section
variable {α : Type}
/-- A call whose exception is dropped -/
def Drop (r : Except O Unit × St O S) (K : St O S → Prop) : Prop := Call r (fun s => K (s.set none)) fun _ s => K s
/-- The attribute becomes the number n, or None for a negative one and when the int cannot be made. -/
def NumAt (e : O) (name : String) (n : Int) (K : St O S → Prop) (s : St O S) : Prop :=
  let none_ (s : St O S) := Drop (W.setAttr e name W.none s) K
  (n < 0 → none_ s) ∧ (¬n < 0 → Call (W.int n s) (fun s => none_ (s.set none)) fun x s => Drop (W.setAttr e name x s) K)
end
/-- What an exception gets that is no plain SyntaxError: msg, from its str(), and print_file_and_line, each when it has none. Then it is set again. -/
def AttrsAt (e : O) (y : R O S Unit) (s : St O S) : Prop :=
  let fin (s : St O S) := y = (.ok (), s.set (some e))
  let last (s : St O S) := Call (W.hasAttr e "print_file_and_line" s) (fun s => fin (s.set none)) fun b s => (b = true → fin s) ∧ (b = false → Drop (W.setAttr e "print_file_and_line" W.none s) fin)
  (W.typeOf e s = W.syntaxError → fin s) ∧ (W.typeOf e s ≠ W.syntaxError → Call (W.hasAttr e "msg" s) (fun s => last (s.set none)) fun b s =>
    (b = true → last s) ∧ (b = false → Call (W.str e s) (fun s => last (s.set none)) fun t s => Drop (W.setAttr e "msg" t s) last))
def LocAt (f : Option O) (lineno col endl endc : Int) (s : St O S) (y : R O S Unit) : Prop := Opt s.cur (y = (.error (.new "CRASH" "NULL"), s.set none)) fun e =>
  let rest := NumAt W e "offset" col (NumAt W e "end_lineno" endl (NumAt W e "end_offset" endc fun s => Opt f (AttrsAt W e y s) fun f =>
    Drop (W.setAttr e "filename" f s) fun s => Behind (DecodedAt W (some f) lineno none s) y fun t s => Opt t (AttrsAt W e y (s.set none)) fun t => Drop (W.setAttr e "text" t s) (AttrsAt W e y)))
  Call (W.int lineno (s.set none)) (fun s => rest (s.set none)) fun x s => Drop (W.setAttr e "lineno" x s) rest
/-- A file name in bytes: NULL when it cannot be decoded, whose exception is dropped -/
def NameOf (f : Option (List Nat)) (s : St O S) (K : Option O → St O S → Prop) : Prop := Opt f (K none s) fun b => Call (W.fsDecode b s) (fun s => K none (s.set none)) fun f => K (some f)
def RaiseAt (msg : O) (f : Option O) (lineno col endl endc : Int) (s : St O S) (y : R O S Unit) : Prop := Behind (DecodedAt W f lineno none s) y fun t s =>
  ∀ t', (t = none → t' = W.none) → (∀ x, t = some x → t' = x) → Call (W.build msg f lineno col t' endl endc s) (fun s => y = (.ok (), s)) fun a s => SetObj W.toWorld W.syntaxError (some a) s y
end

/-- One field for each function -/
structure Law (F : Fns) : Prop where
  text : ∀ {O S : Type} [DecidableEq O] (W : World O S) l n enc s y, TextOf W l n enc s y ↔ Gives (F.text W l n enc) s y
  decoded : ∀ {O S : Type} [DecidableEq O] (W : World O S) f n enc s y, DecodedAt W f n enc s y ↔ Gives (F.decoded W f n enc) s y
  progObj : ∀ {O S : Type} [DecidableEq O] (W : World O S) f n s y, DecodedAt W f n none s y ↔ Gives (F.progObj W f n) s y
  prog : ∀ {O S : Type} [DecidableEq O] (W : World O S) f n s y, NameOf W f s (fun f s => DecodedAt W f n none s y) ↔ Gives (F.prog W f n) s y
  locEx : ∀ {O S : Type} [DecidableEq O] (W : World O S) f n c el ec s y, LocAt W f n c el ec s y ↔ Gives (F.locEx W f n c el ec) s y
  loc : ∀ {O S : Type} [DecidableEq O] (W : World O S) f n c s y, LocAt W f n c n (-1) s y ↔ Gives (F.loc W f n c) s y
  locC : ∀ {O S : Type} [DecidableEq O] (W : World O S) f n c s y, NameOf W f s (fun f s => LocAt W f n c n (-1) s y) ↔ Gives (F.locC W f n c) s y
  locLine : ∀ {O S : Type} [DecidableEq O] (W : World O S) f n s y, NameOf W f s (fun f s => LocAt W f n (-1) n (-1) s y) ↔ Gives (F.locLine W f n) s y
  raise' : ∀ {O S : Type} [DecidableEq O] (W : World O S) msg f n c el ec s y, RaiseAt W msg f n c el ec s y ↔ Gives (F.raise' W msg f n c el ec) s y
  emit : ∀ {O S : Type} [DecidableEq O] (W : World O S) d msg f n c el ec m s y, Call (W.warn msg f n m s) (fun s => ∀ e, s.cur = some e →
      Behind (Given W.toWorld d (some (W.typeOf e s)) (some W.syntaxWarning) s) y fun b s =>
        (b = true → Behind (RaiseAt W msg (some f) n c el ec (s.set none)) y fun _ s => y = (.ok (-1), s)) ∧ (b = false → y = (.ok (-1), s))) (fun _ s => y = (.ok 0, s)) ↔ Gives (F.emit W d msg f n c el ec m) s y
end PyLean.CoreLibs.Syn
