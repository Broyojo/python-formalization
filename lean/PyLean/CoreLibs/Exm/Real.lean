import PyLean.CoreLibs.Exm.Deep
import PyLean.CoreLibs.Exs.Real

/-! The world of the difftest: that of Exs/Real.lean with ImportError, OSError and its subclasses, dicts, and type() -/

namespace PyLean.CoreLibs.Exm.Real

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt PyLean.CoreLibs.Exs PyLean.CoreLibs.Exs.Real PyLean.CoreLibs.Exm
open PyLean.CoreLibs.Osv (codes u8)

/-- The classes 21 to 28; those of the case begin with 29. -/
def more : Array Cls := #[{ name := "ImportError", base := 8 }, { name := "ModuleNotFoundError", base := 21 }, { name := "OSError", base := 8 }, { name := "FileNotFoundError", base := 23 }, { name := "PermissionError", base := 23 }, { name := "InterruptedError", base := 23 }, { name := "FileExistsError", base := 23 }, { name := "BlockingIOError", base := 23 }]
def byErrno : List (Int × Nat) := [(2, 24), (1, 25), (13, 25), (4, 26), (17, 27), (11, 28)]
section
variable (C : Array Cls) (R : Array Act) (no : Int) (texts : List (Int × List Nat)) (sig : Option Act)
/-- A dict is a list of keys and values in turn. -/
def dictGet (l : List V) (k : V) : Option V := match l with | a :: b :: l => if a = k then some b else dictGet l k | _ => none
def dictPut (l : List V) (k v : V) : List V := match l with | a :: b :: l => if a = k then a :: v :: l else a :: b :: dictPut l k v | _ => [k, v]
def pairs (d : V) (s : T) : List V := match d with | .t n => s.out.seqs.getD n [] | _ => []
def orNone (v : Option V) : V := v.getD .none
/-- OSError(errno, strerror, filename, None or 0, filename2): the class by errno, the args without the names; the names are kept behind the args. -/
def osError (n : Nat) (args : List V) : M V := fun s =>
  let n := if n = 23 then (match args with | .i k :: _ :: _ => ((byErrno.find? (·.1 = k)).map (·.2)).getD 23 | _ => 23) else n
  let (names, args) : List V × List V := match args with
    | a :: b :: f :: l => if f = .none ∨ (n = 28 ∧ (match f with | .i _ => true | _ => false) = true) then ([.none, .none], a :: b :: f :: l) else ([f, orNone (l[1]?)], [a, b])
    | l => ([.none, .none], l)
  let (e, s) := newExc ⟨n, args ++ names, .none, [], false⟩ s
  (.ok e, s)
def plain (n : Nat) : Bool := n < 21 || ((cls C n).new.isNone && !(cls C n).one)
def callT (t : V) (a : V) : M V := fun s => match t with
  | .c n => if sub C n 23 = true ∧ plain C n = true then osError n (itemsOf a s) s else if sub C n 21 = true ∧ plain C n = true then let (e, s) := newExc ⟨n, itemsOf a s ++ [.none, .none, .none], .none, [], false⟩ s; (.ok e, s) else (world C R).callTuple t a s
  | _ => raiseX 0 [.s (codes s!"'{(world C R).tpName ((world C R).typeOf t s) s}' object is not callable")] .none s
def callK (t m d : V) : M V := fun s => match t with
  | .c n =>
    let get (k : String) := orNone (dictGet (pairs d s) (.s (codes k)))
    if let .some a := (cls C n).new then (thn (say s!"new {(cls C n).name} {[m, get "name", get "path", get "name_from"].map (shorts C)}") fun _ => act a "new") s else
    if (cls C n).one = true then raiseX 0 [.s (codes s!"{(cls C n).name}.__init__() got an unexpected keyword argument 'name'")] .none s else
    let (e, s) := newExc ⟨n, [m, get "name", get "path", get "name_from"], .none, [], false⟩ s
    (.ok e, s)
  | _ => raiseX 0 [] .none s
def world : World V Out where
  toWorld := { Exs.Real.world C R with
    callTuple := callT C R
    isSubclass := fun a b => match a with | .c _ => (Exs.Real.world C R).isSubclass a b | _ => raiseX 0 [.s (codes "issubclass() arg 1 must be a class")] .none }
  importError := .c 21
  notFound := .c 22
  exception := .c 8
  errno _ := no
  setErrno _ s := s
  signals := match sig with | .none => ret () | .some a => thn (thn (say "signal") fun _ => act a "signal") fun _ => ret ()
  strerror i := ret (.s ((texts.find? (·.1 = i)).map (·.2) |>.getD []))
  int n s := (.i n, s)
  fsDecode b := ret (.s (b.map fun c => if c = 255 then 0xdcff else c))
  newDict s := Exs.Real.newTuple [] s
  dictSet d k v := fun s => match d with | .t n => (.ok (), { s with out := { s.out with seqs := s.out.seqs.modify n fun l => dictPut l (.s (codes k)) v } }) | _ => raiseX 0 [] .none s
  dictHas d k := fun s => (.ok (dictGet (pairs d s) (.s (codes k))).isSome, s)
  callKw := callK C
  newType n b d := fun s =>
    if (itemsOf b s).any (fun x => match x with | .c _ => false | _ => true) then
      raiseX 0 [.s (codes "metaclass conflict: the metaclass of a derived class must be a (non-strict) subclass of the metaclasses of all its bases")] .none s
    else let (t, s) := Exs.Real.newTuple [n, b, orNone (dictGet (pairs d s) (.s (codes "__module__"))), orNone (dictGet (pairs d s) (.s (codes "__doc__")))] s; (.ok t, s)
end
end PyLean.CoreLibs.Exm.Real
