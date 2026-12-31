import PyLean.CoreLibs.Exs.Proofs
import PyLean.CoreLibs.Osv.Real

/-! The world of the difftest: exceptions with their class, args, traceback and notes; built-in classes, and classes whose `__new__`, `__init__` and `__subclasscheck__` do what the case says -/

namespace PyLean.CoreLibs.Exs.Real

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt PyLean.CoreLibs.Exs
open PyLean.CoreLibs.Osv (codes u8)

/-- `c` a class, `e` an exception, `t` a tuple of the state, `o` an object with a `__repr__` of its own, `tb` a traceback: 99 is any one that a frame has made; `deep` a tuple that holds a tuple, and so on, a million times -/
inductive V | none | s (l : List Nat) | by_ (l : List Nat) | i (n : Int) | c (n : Nat) | e (n : Nat) | t (n : Nat) | o (n : Nat) | tb (n : Nat) | deep
  deriving DecidableEq, Inhabited
structure Ex where
  cls : Nat
  args : List V := []
  tb : Option V := .none
  notes : List (List Nat) := []
  /-- `__notes__` is no list. -/
  odd : Bool := false
  deriving Inhabited, DecidableEq
/-- What a method does: `raise` of a new exception of a built-in class; the exception e, as it is; an answer -/
inductive Act | exc (c : Nat) | set (e : Nat) | val (v : V)
  deriving Inhabited, DecidableEq
structure Cls where
  name : String
  base : Nat
  /-- `__new__`; an `__init__(self)`; the `__subclasscheck__` of the metaclass -/
  new : Option Act := .none
  one : Bool := false
  check : Option Act := .none
  deriving Inhabited
structure Out where
  excs : Array Ex := #[]
  seqs : Array (List V) := #[]
  log : Array String := #[]
  deriving DecidableEq
abbrev T := St V Out
abbrev M (α : Type) := Fx V Out α
def ret {α} (a : α) : M α := fun s => (.ok a, s)
def thn {α β} (p : M α) (k : α → M β) : M β := fun s => match p s with | (.ok a, s) => k a s | (.error e, s) => (.error e, s)
def say (t : String) : M Unit := fun s => (.ok (), { s with out := { s.out with log := s.out.log.push t } })
def newExc (x : Ex) (s : T) : V × T := (.e s.out.excs.size, { s with out := { s.out with excs := s.out.excs.push x } })
def newTuple (l : List V) (s : T) : V × T := (.t s.out.seqs.size, { s with out := { s.out with seqs := s.out.seqs.push l } })
/-- The exception that the thread handles -/
def busy (t : Option V) (l : List (Option V)) : Option V := match t, l with | .none, x :: l => busy x l | .some .none, _ => .none | t, _ => t
/-- An exception that C or Python code raises: a new object, with the handled exception as its context -/
def raiseX {α} (c : Nat) (args : List V) (tb : Option V) : M α := fun s =>
  let (e, s) := newExc ⟨c, args, tb, [], false⟩ s
  (.error e, { s with cur := .none, ctx := upd s.ctx e (busy s.top s.below) })
def setExc (n : Nat) (f : Ex → Ex) (s : T) : T := { s with out := { s.out with excs := s.out.excs.modify n f } }

def builtins : List (String × Nat) := [("TypeError", 8), ("SystemError", 8), ("KeyError", 6), ("RecursionError", 10), ("MemoryError", 8), ("ValueError", 8), ("LookupError", 8), ("UnicodeDecodeError", 5), ("Exception", 9), ("BaseException", 19), ("RuntimeError", 8),
  ("int", 19), ("C", 19), ("str", 19), ("NoneType", 19), ("tuple", 19), ("type", 19), ("traceback", 19), ("bytes", 19), ("object", 19), ("Meta", 16)]
section
variable (C : Array Cls) (R : Array Act)
def cls (n : Nat) : Cls := if n < 21 then { name := (builtins.getD n ("", 0)).1, base := (builtins.getD n ("", 0)).2 } else C.getD (n - 21) { name := "", base := 19 }
def under : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | k + 1, a, b => a = b || (a ≠ 19 && under k (cls C a).base b)
def sub (a b : Nat) : Bool := under C 40 a b
/-- The metaclass of a class: its own, or that of its base -/
def checkOf : Nat → Nat → Option Act
  | 0, _ => .none
  | k + 1, a => if a < 21 then .none else (cls C a).check.or (checkOf k (cls C a).base)
def exOf (n : Nat) (s : T) : Ex := s.out.excs.getD n ⟨19, [], .none, [], false⟩
def typeOf (v : V) (s : T) : V := .c (match v with
  | .none => 14 | .s _ => 13 | .by_ _ => 18 | .i _ => 11 | .c n => if (checkOf C 40 n).isSome then 20 else 16 | .e n => (exOf n s).cls | .t _ => 15 | .o _ => 12 | .tb _ => 17 | .deep => 15)
def nameOf (v : V) : String := match v with | .c n => (cls C n).name | _ => "?"
def isCls (v : V) : Bool := match v with | .c n => sub C n 9 | _ => false
def isInst (v : V) (s : T) : Bool := isCls C (typeOf C v s)
def isTup (v : V) : Bool := match v with | .t _ => true | .deep => true | _ => false
def itemsOf (v : V) (s : T) : List V := match v with | .t n => s.out.seqs.getD n [] | .deep => [.deep] | _ => []
/-- A call of a class or of a method that comes back with an answer while an exception is set: SystemError, with that one as its cause and its context (Objects/call.c:34-79) -/
def checked {α} (what : List Nat) (p : M α) : M α := thn p fun a s => match s.cur with
  | .none => (.ok a, s)
  | .some old => match (raiseX 1 [.s (what ++ codes " returned a result with an exception set")] .none : M α) { s with cur := .none } with
    | (.error e, s) => (.error e, { s with ctx := upd s.ctx e old, cause := upd s.cause e old, suppress := upd s.suppress e true })
    | r => r
/-- What a method of Python code does -/
def act (a : Act) (msg : String) : M V := match a with
  | .exc c => raiseX c [.s (codes msg)] (.some (.tb 99))
  | .set n => fun s => (.error (.e n), setExc n (fun x => { x with tb := .some (.tb 99) }) { s with cur := .none })
  | .val v => checked [126] (ret v)
def quote (l : List Nat) : List Nat := let l := l.flatMap fun c => if c = 0xdcff then codes "\\udcff" else [c]; if 39 ∈ l then [34] ++ l ++ [34] else [39] ++ l ++ [39]
def textual (r : V) (name : String := "__repr__") : M V := match r with | .s _ => ret r | r => fun s => raiseX 0 [.s (codes s!"m.C.{name}() must return a str, not {nameOf C (typeOf C r s)}")] .none s
def join : List (List Nat) → List Nat
  | [] => [] | [x] => x | x :: l => x ++ codes ", " ++ join l
def bytesRepr (l : List Nat) : List Nat := codes "b'" ++ l.flatMap (fun c => if c < 128 then [c] else codes (s!"\\x{String.ofList (Nat.toDigits 16 c)}")) ++ [39]
mutual
def reprV : Nat → V → M (List Nat)
  | 0, _ => ret (codes "DEEP")
  | k + 1, v => match v with
    | .none => ret (codes "None") | .s l => ret (quote l) | .by_ l => ret (bytesRepr l) | .i n => ret (codes (toString n)) | .tb _ => ret (codes "TB") | .deep => ret (codes "DEEP")
    | .c n => ret (codes ("<class '" ++ (if n < 21 ∧ n ≠ 12 ∧ n ≠ 20 then "" else "m.") ++ (cls C n).name ++ "'>"))
    | .o n => thn (thn (say s!"repr o{n}") fun _ => act (R.getD n (.val (.s []))) "repr") fun r => thn (textual C r) fun r => ret (match r with | .s l => l | _ => [])
    | .t n => fun s => thn (reprL k (s.out.seqs.getD n [])) (fun l => ret (codes "(" ++ join l ++ (if l.length = 1 then codes ",)" else codes ")"))) s
    | .e n => fun s => thn (reprL k (exOf n s).args) (fun l => ret (codes ((cls C (exOf n s).cls).name) ++ codes "(" ++ join l ++ codes ")")) s
def reprL : Nat → List V → M (List (List Nat))
  | 0, _ => ret []
  | _, [] => ret []
  | k + 1, x :: l => thn (reprV k x) fun a => thn (reprL k l) fun b => ret (a :: b)
end
def reprOf (v : Option V) : M V := match v with | .none => ret (.s (codes "<NULL>")) | .some v => thn (reprV C R 60 v) fun l => ret (.s l)
/-- str() of a str, or of an object without a `__str__` -/
def strV (v : V) : M (List Nat) := match v with
  | .s l => ret l
  | .o n => thn (thn (say s!"repr o{n}") fun _ => act (R.getD n (.val (.s []))) "repr") fun r => thn (textual C r "__str__") fun r => ret (match r with | .s l => l | _ => [])
  | v => reprV C R 60 v
def pieces : List (Pc V) → M (List Nat)
  | [] => ret []
  | p :: l => thn (match p with | .t s => ret (codes s) | .s b => ret b | .d n => ret (codes (toString n)) | .R v => reprV C R 60 v | .S v => strV C R v) fun a => thn (pieces l) fun b => ret (a ++ b)
/-- UTF-8 of ASCII text, with an error at a byte 255 -/
def decode (b : List Nat) : M V := if 255 ∈ b then let i := (b.takeWhile (· ≠ 255)).length; thn (checked (codes "<class 'UnicodeDecodeError'>") (ret V.none)) fun _ => raiseX 7 [.s (codes "utf-8"), .by_ b, .i i, .i (i + 1), .s (codes "invalid start byte")] .none else ret (.s b)
def shorts (v : V) : String := match v with | .s l => s!"s{l}" | .i n => toString n | .e _ => "e?" | .c n => (cls C n).name | .o n => s!"o{n}" | .none => "None" | .t _ => "tuple" | _ => "?"
/-- A call of a class. PyObject_Call() of a built-in one goes through its vectorcall, and does not look whether an exception is set (Objects/call.c:271-274). -/
def callC (t : V) (args : List V) (whole : Bool := false) : M V := match t with
  | .c n =>
    let k := cls C n
    let has := codes ("<class '" ++ (if n < 21 then "" else "m.") ++ k.name ++ "'>")
    (if whole = true ∧ n < 21 ∧ n ≠ 4 then id else checked has) (match k.new with
      | .some a => thn (say s!"new {k.name} {args.map (shorts C)}") fun _ => act a "new"
      | .none => if k.one = true ∧ args ≠ [] then thn (checked has (ret V.none)) fun _ => raiseX 0 [.s (codes s!"{k.name}.__init__() takes 1 positional argument but {args.length + 1} were given")] .none else fun s => let (e, s) := newExc ⟨n, args, .none, [], false⟩ s; (.ok e, s))
  | _ => raiseX 0 [] .none
def isSubclass (a b : V) : M Bool := match a, b with
  | .c a, .c b => match checkOf C 40 b with
    | .none => ret (sub C a b)
    | .some x => thn (thn (say s!"check {(cls C b).name} {(cls C a).name}") fun _ => act x "check") fun r => ret (match r with | .none => false | .i 0 => false | .s [] => false | _ => true)
  | _, _ => ret false
def world : World V Out where
  none := .none
  typeError := .c 0
  systemError := .c 1
  keyError := .c 2
  recursionError := .c 3
  memoryError := .c 4
  typeOf := typeOf C
  tpName v _ := nameOf C v
  isExcClass v _ := isCls C v
  isExc := isInst C
  isTuple v _ := isTup v
  items := itemsOf
  subtype a b _ := match a, b with | .c a, .c b => sub C a b | _, _ => false
  tb v s := match v with | .e n => (exOf n s).tb | _ => .none
  setTb v b := match v, b with
    | .e n, .none => fun s => (.ok (), setExc n (fun x => { x with tb := .none }) s)
    | .e n, .tb k => fun s => (.ok (), setExc n (fun x => { x with tb := .some (.tb k) }) s)
    | _, _ => raiseX 0 [.s (codes "__traceback__ must be a traceback or None")] .none
  callNoArgs t := callC C t []
  callTuple t a := fun s => callC C t (itemsOf a s) true s
  callOne t a := callC C t [a]
  isSubclass := isSubclass C
  repr := reprOf C R
  fmt f := thn (pieces C R f) fun l => ret (.s l)
  fromString := decode
  fromLocale b := ret (.s (b.map fun c => if c = 255 then 0xdcff else c))
  addNote v n := match v, n with
    | .e k, .s l => fun s => if (exOf k s).odd = true then raiseX 0 [.s (codes "Cannot add note: __notes__ is not a list")] .none s else (.ok (), setExc k (fun x => { x with notes := x.notes ++ [l] }) s)
    | _, _ => raiseX 0 [] .none
  newTuple := newTuple
  memErr s := newExc ⟨4, [], .none, [], false⟩ s
  reached d _ := decide (40 < d)
  unraisable m s := { s with cur := .none, out := { s.out with log := s.out.log.push (m ++ ": " ++ (match s.cur with | .some (.e n) => (cls C (exOf n s).cls).name | _ => "?")) } }
end
end PyLean.CoreLibs.Exs.Real
