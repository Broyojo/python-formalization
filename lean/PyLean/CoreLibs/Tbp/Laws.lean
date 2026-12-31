import PyLean.CoreLibs.Tbp.Model

/-! What each of these functions of Python/traceback.c gives, for each state and each outside (CPython 3.15.2) -/

namespace PyLean.CoreLibs.Tbp

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt
open PyLean.CoreLibs.Exs hiding World Fns fns Law law
open PyLean.CoreLibs.Tbo hiding World Fns fns Law law
open PyLean.CoreLibs.Gal (Made)
open PyLean.CoreLibs.Osv (u8)

structure Fns where
  findSource : ∀ {O S : Type} [DecidableEq O], World O S → O → O → P O S (Option O)
  writeIndent : ∀ {O S : Type} [DecidableEq O], World O S → Int → O → P O S Int
  display : ∀ {O S : Type} [DecidableEq O], World O S → O → Option O → Int → Int → Option Int → Bool → P O S (Shown O)
  ignore : ∀ {O S : Type} [DecidableEq O], World O S → Nat → P O S Int
  displayLine : ∀ {O S : Type} [DecidableEq O], World O S → Nat → O → Option O → Int → Option O → P O S Int
  repeated : ∀ {O S : Type} [DecidableEq O], World O S → O → Int → P O S Int
  printInternal : ∀ {O S : Type} [DecidableEq O], World O S → Nat → Option O → O → Int → P O S Int
  print : ∀ {O S : Type} [DecidableEq O], World O S → Nat → Option O → String → O → P O S Int
  printTb : ∀ {O S : Type} [DecidableEq O], World O S → Nat → Option O → O → P O S Int
def fns : Fns where
  findSource := findSource_
  writeIndent := writeIndent_
  display := display_
  ignore := ignore_
  displayLine := displayLine_
  repeated := repeated_
  printInternal := printInternal_
  print := print_
  printTb := printTb_

/-- b is the C string at the begin of l: all of l, or what stands before its first NUL. -/
def IsCstr (l b : List Nat) : Prop := 0 ∉ b ∧ (l = b ∨ ∃ r, l = b ++ 0 :: r)
/-- t is the last part of the path: all of it, or what stands behind its last '/'. -/
def IsTail (l t : List Nat) : Prop := 47 ∉ t ∧ (l = t ∨ ∃ a, l = a ++ 47 :: t)
/-- The path of a file t in the folder b: with a '/' between them, unless b is empty or ends with one -/
def IsIn (b t r : List Nat) : Prop := ((b = [] ∨ ∃ a, b = a ++ [47]) → r = b ++ t) ∧ (¬(b = [] ∨ ∃ a, b = a ++ [47]) → r = b ++ 47 :: t)
/-- i blanks stand at the begin of l, and no more: spaces, tabs, form feeds. -/
def Blanks (l : List Nat) (i : Nat) : Prop := ∃ a r, l = a ++ r ∧ a.length = i ∧ (∀ c ∈ a, c = 32 ∨ c = 9 ∨ c = 12) ∧ ∀ c r', r = c :: r' → ¬(c = 32 ∨ c = 9 ∨ c = 12)

section
variable {O S : Type} [DecidableEq O] (W : World O S)
abbrev Is {α : Type} (y : R O S α) (a : α) (s : St O S) : Prop := y = (.ok a, s)
/-- The items i, i + 1 and so on of sys.path, k of them: the first folder in which open() finds a file with this name. An item that is no str, cannot be encoded, has a NUL or is too long is passed over, and so is a file that cannot be opened. -/
def PathsAt (p g : O) (t : List Nat) (y : R O S (Option O)) : Nat → Nat → St O S → Prop
  | 0, _, s => Is y none s
  | k + 1, i, s => Call (W.listGet p i s) (fun s => Is y none (s.set none)) fun v s =>
    (W.isStr v s = false → PathsAt p g t y k (i + 1) s) ∧ (W.isStr v s = true → Call (W.fsEncode v s) (fun s => PathsAt p g t y k (i + 1) (s.set none)) fun b s =>
      ((4095 ≤ b.length + t.length ∨ 0 ∈ b) → PathsAt p g t y k (i + 1) s) ∧
      (¬(4095 ≤ b.length + t.length ∨ 0 ∈ b) → ∀ r, IsIn b t r → Call (W.callOpen g r s) (fun s => PathsAt p g t y k (i + 1) (s.set none)) fun x s => Is y (some x) s))
def FindAt (filename io : O) (s : St O S) (y : R O S (Option O)) : Prop := Call (W.fsEncode filename s) (fun s => Is y none (s.set none)) fun b s =>
  Call (W.sysPath s) (fun s => Is y none (s.set none)) fun p s => Opt p (Is y none s) fun p => (W.isList p s = false → Is y none s) ∧
    (W.isList p s = true → Call (W.getOpen io s) (Is y none) fun g s' => ∀ c t, IsCstr b c → IsTail c t → PathsAt W p g t y (W.listLen p s) 0 s')
/-- One text after the other is written, up to the first that fails. -/
def WritesAt (f : O) (y : R O S Int) : List String → St O S → Prop
  | [], s => Is y 0 s
  | x :: l, s => Call (W.writeStr f x s) (Is y (-1)) fun _ s => WritesAt f y l s
/-- The spaces of an indentation of n: tens first, then the rest -/
def tens (n : Int) : List String := List.replicate (n.toNat / 10) "          " ++ (if n.toNat % 10 = 0 then [] else [spaces (n.toNat % 10)])
section
variable (y : R O S (Shown O))
/-- The line x is written without its i blanks, behind an indentation of its own, and with a line end. -/
def PutAt (f x : O) (indent : Int) (trunc : Option Int) (want : Bool) (i : Nat) (s : St O S) : Prop :=
  let is (r : Int) (s : St O S) := ∀ tr l, (trunc = none → tr = none) → (trunc ≠ none → tr = some ((i : Int) - indent)) → (want = true → l = some x) → (want = false → l = none) → Is y (r, tr, l) s
  let fin (z : O) (s : St O S) := Behind (fun r => WritesAt W f r (tens indent) s) y fun r s => (r < 0 → is (-1) s) ∧ (¬r < 0 →
    Call (W.write f z s) (is (-1)) fun _ s => Call (W.writeStr f "\n" s) (is (-1)) fun _ s => is 0 s)
  (i = 0 → fin x s) ∧ (i ≠ 0 → Call (W.substr x i s) (fun s => fin x (s.set none)) fun z s => fin z s)
/-- n lines are read, and K gets the last one, or NULL when there are fewer, when a line cannot be read, and for n = 0. -/
def ReadAt (t : O) (K : Option O → St O S → Prop) : Nat → Option O → St O S → Prop
  | 0, l, s => K l s
  | k + 1, _, s => Call (W.getLine t s) (fun s => K none (s.set none)) fun x s => ReadAt t K k (some x) s
/-- The line l is shown when it is a str. -/
def LastAt (f : O) (indent : Int) (trunc : Option Int) (want : Bool) (l : Option O) (s : St O S) : Prop := Opt l (Is y (-1, trunc, none) s) fun x =>
  (W.isStr x s = false → Is y (-1, trunc, none) s) ∧ (W.isStr x s = true → ∀ i, Blanks (W.chars x s) i → PutAt W y f x indent trunc want i s)
/-- An exception of close() is dropped. -/
def CloseAt (b : O) (K : St O S → Prop) (s : St O S) : Prop := Call (W.close b s) (fun s => K (s.set none)) fun _ s => K s
def WrapAt (io f : O) (lineno indent : Int) (trunc : Option Int) (want : Bool) (b : O) (e : List Nat) (s : St O S) : Prop :=
  Call (W.textWrap io b e s) (fun s => CloseAt W b (Is y (0, trunc, none)) (s.set none)) fun t s =>
    ReadAt W t (fun l s => CloseAt W t (LastAt W y f indent trunc want l) s) lineno.toNat none s
/-- The encoding is the one that is found, or utf-8; the file is read from its begin. -/
def OpenedAt (io n f : O) (lineno indent : Int) (trunc : Option Int) (want : Bool) (b : O) (s : St O S) : Prop :=
  Call (W.fileno b s) (Is y (0, trunc, none)) fun fd s =>
    let from_ (e : List Nat) (s : St O S) := Made (W.seek fd s) fun ok s => (ok = true → WrapAt W y io f lineno indent trunc want b e s) ∧ (ok = false → Is y (0, trunc, none) s)
    Call (W.findEncoding fd n s) (fun s => from_ (u8 "utf-8") (s.set none)) fun e s => Opt e (from_ (u8 "utf-8") (s.set none)) fun e => from_ e s
def DisplayAt (f : O) (filename : Option O) (lineno indent : Int) (trunc : Option Int) (want : Bool) (s : St O S) : Prop :=
  let out (r : Int) (s : St O S) := Is y (r, trunc, none) s
  Opt filename (out 0 s) fun n => ((∃ c, W.chars n s = 60 :: c ∧ (60 :: c).getLast? = some 62) → out 0 s) ∧ (¬(∃ c, W.chars n s = 60 :: c ∧ (60 :: c).getLast? = some 62) →
    Call (W.importIo s) (out (-1)) fun io s =>
      Call (W.openIo io n s) (fun s => Behind (FindAt W n io (s.set none)) y fun b s => Opt b (out (-1) s) fun b => OpenedAt W y io n f lineno indent trunc want b s) fun b s => OpenedAt W y io n f lineno indent trunc want b s)
end
/-- The exception that is set is dropped, but a KeyboardInterrupt stays. -/
def IgnoreAt (d : Nat) (s : St O S) (y : R O S Int) : Prop := Opt s.cur (Is y 0 s) fun e =>
  Behind (Given W.toTb.toWorld d (some (W.typeOf e s)) (some W.keyboardInterrupt) s) y fun b s => (b = true → Is y (-1) s) ∧ (b = false → Is y 0 (s.set none))
def LineAt (d : Nat) (f : O) (filename : Option O) (lineno : Int) (name : Option O) (s : St O S) (y : R O S Int) : Prop :=
  ((filename = none ∨ name = none) → Is y (-1) s) ∧ ∀ n m, filename = some n → name = some m →
    Call (W.fmtU [.t "  File \"", .U n, .t "\", line ", .d lineno, .t ", in ", .U m, .t "\n"] s) (Is y (-1)) fun x s => Call (W.write f x s) (Is y (-1)) fun _ s =>
      Behind (fun r => DisplayAt W r f (some n) lineno 4 (some 4) true s) y fun r s => ((r.1 ≠ 0 ∨ r.2.2 = none) → IgnoreAt W d s y) ∧ (¬(r.1 ≠ 0 ∨ r.2.2 = none) → Is y 0 s)
/-- The note for a line that was there cnt times, of which three were printed -/
def RepeatAt (f : O) (cnt : Int) (s : St O S) (y : R O S Int) : Prop :=
  let say (t : String) := Call (W.fmtU [.t "  [Previous line repeated ", .d (cnt - 3), .t t] s) (Is y (-1)) fun x s => Call (W.write f x s) (Is y (-1)) fun _ s => Is y 0 s
  (4 < cnt → say " more times]\n") ∧ (cnt ≤ 4 → say " more time]\n")
/-- The file, the line and the name of a traceback; the line is that of the code, when tb_lineno is -1. -/
def IsPlace (t : O) (s : St O S) (p : O × Int × O) : Prop := p.1 = W.coFile (W.codeOf (W.frame t s) s) s ∧ p.2.2 = W.coName (W.codeOf (W.frame t s) s) s ∧
  (W.lineno t s ≠ -1 → p.2.1 = W.lineno t s) ∧ (W.lineno t s = -1 → p.2.1 = W.lineAt (W.frame t s) (W.lasti t s) s)
/-- One traceback after the other: a place that is the same as the one before, with the same objects for file and name, is printed up to three times; the note comes when the place changes, and at the end. -/
def TurnAt (d : Nat) (f : O) (a : Option O × Seen O) (s : St O S) (y : R O S ((Option O × Seen O) ⊕ Int)) : Prop :=
  let note (cnt : Int) (K : St O S → Prop) := (3 < cnt → Behind (RepeatAt W f cnt s) y fun r s => (r < 0 → Is y (.inr (-1)) s) ∧ (¬r < 0 → K s)) ∧ (cnt ≤ 3 → K s)
  Opt a.1 (note a.2.2 fun s => Is y (.inr 0) s) fun t => ∀ p, IsPlace W t s p →
    let go (cnt : Int) (s : St O S) :=
      let next (s : St O S) := Is y (.inl (W.next t s, some p, cnt + 1)) s
      (cnt < 3 → Behind (LineAt W d f (some p.1) p.2.1 (some p.2.2) s) y fun r s => (r < 0 → Is y (.inr (-1)) s) ∧ (¬r < 0 → Call (W.signals s) (Is y (.inr (-1))) fun _ s => next s)) ∧ (3 ≤ cnt → next s)
    (a.2.1 = some p ∧ p.2.1 ≠ -1 → go a.2.2 s) ∧ (¬(a.2.1 = some p ∧ p.2.1 ≠ -1) → note a.2.2 (go 0))
/-- The chain of tb_next from tb has n members; the last `limit` of them are printed. -/
def InternalAt (d : Nat) (tb : Option O) (f : O) (limit : Int) (s : St O S) (y : R O S Int) : Prop :=
  ∃ n : Nat, chain W.toTb tb s n = none ∧ (∀ k < n, chain W.toTb tb s k ≠ none) ∧ Runs (TurnAt W d f) (chain W.toTb tb s (n - limit).toNat, none, 0) s y
def PrintAt (d : Nat) (v : Option O) (header : String) (f : O) (s : St O S) (y : R O S Int) : Prop := Opt v (Is y 0 s) fun v =>
  (W.isTb v s = false → Says W.toTb W.systemError [.s (u8 "Python/traceback.c"), .t ":", .d 787, .t ": bad argument to internal function"] (-1) s y) ∧
  (W.isTb v s = true →
    let go (limit : Int) (s : St O S) := Call (W.writeStr f header s) (Is y (-1)) fun _ s => Behind (InternalAt W d (some v) f limit s) y fun r s => (r < 0 → Is y (-1) s) ∧ (¬r < 0 → Is y 0 s)
    Call (W.limit s) (Is y (-1)) fun l s => (l = none → go 1000 s) ∧ ∀ x, l = some x → (W.isInt x s = false → go 1000 s) ∧ (W.isInt x s = true →
      (W.value x s ≤ 0 → Is y 0 s) ∧ (0 < W.value x s → W.value x s < 2 ^ 63 → go (W.value x s) s) ∧ (2 ^ 63 ≤ W.value x s → go (2 ^ 63 - 1) s)))
end

/-- One field for each function -/
structure Law (F : Fns) : Prop where
  findSource : ∀ {O S : Type} [DecidableEq O] (W : World O S) n io s y, FindAt W n io s y ↔ Gives (F.findSource W n io) s y
  writeIndent : ∀ {O S : Type} [DecidableEq O] (W : World O S) n f s y, WritesAt W f y (tens n) s ↔ Gives (F.writeIndent W n f) s y
  display : ∀ {O S : Type} [DecidableEq O] (W : World O S) f n l i t w s y, DisplayAt W y f n l i t w s ↔ Gives (F.display W f n l i t w) s y
  ignore : ∀ {O S : Type} [DecidableEq O] (W : World O S) d s y, IgnoreAt W d s y ↔ Gives (F.ignore W d) s y
  displayLine : ∀ {O S : Type} [DecidableEq O] (W : World O S) d f n l m s y, LineAt W d f n l m s y ↔ Gives (F.displayLine W d f n l m) s y
  repeated : ∀ {O S : Type} [DecidableEq O] (W : World O S) f n s y, RepeatAt W f n s y ↔ Gives (F.repeated W f n) s y
  printInternal : ∀ {O S : Type} [DecidableEq O] (W : World O S) d t f l s y, InternalAt W d t f l s y ↔ Gives (F.printInternal W d t f l) s y
  print : ∀ {O S : Type} [DecidableEq O] (W : World O S) d v h f s y, PrintAt W d v h f s y ↔ Gives (F.print W d v h f) s y
  printTb : ∀ {O S : Type} [DecidableEq O] (W : World O S) d v f s y, PrintAt W d v "Traceback (most recent call last):\n" f s y ↔ Gives (F.printTb W d v f) s y
end PyLean.CoreLibs.Tbp
