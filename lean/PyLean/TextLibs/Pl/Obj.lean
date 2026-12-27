import PyLean.TextLibs.Pl.Pure
import PyLean.TextLibs.Pl.TextFinal

/-!
An outside for the bodies of Pl/Pure.lean in which nothing of Lib/pathlib/__init__.py is left open: a step that calls a function, a method or a property of the file runs the body of that function, in the outside one level
below (`step E W`: `W` is that level). What is not of the file is Python itself or `os.path`: texts are lists of character numbers, `posixpath` and `ntpath` are the models of PathModel.lean, the slots of a path are fields of a
record, which are missing until they are set, and an object is the number of its record. Four things of Python stay open, as functions in `Env`: `str.lower`, `hash` of a text, `repr` of a text, and whether `os.name` is 'nt'.

Lists are values, but for one that `copy()` has made, which is a cell: `with_name` changes it. The file never changes a list after it has stored it, so a field keeps the names themselves.
-/

namespace PyLean.TextLibs.Pl.Obj

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (raise tryX cs bind_run pure_run raise_run)
open PyLean.TextLibs.Path (joinP joinN PathArg)
open PyLean.TextLibs.Pl.Text (cut joinT dots splitroot sepOf Parts)

structure Env where
  nt : Bool
  low : T → T
  hash : T → Int
  rep : T → T

inductive Ob where
  | none | nimpl | out
  | bool (b : Bool) | int (n : Int) | str (t : T)
  | tup (l : List Ob) | lst (l : List Ob)
  | glob (n : String) | clo (n : String) (l : List Ob) | exc (c : String) (l : List Ob)
  /-- An object of PurePosixPath (`false`) or PureWindowsPath, the class itself, and its parser -/
  | path (w : Bool) (i : Nat) | cls (w : Bool) | parser (w : Bool)
  | parents (i : Nat) | cell (i : Nat) | iter (i : Nat)
  deriving Inhabited

/-- The slots of a path -/
structure Rec where
  w : Bool := false
  raw : Option (List T) := none
  drv : Option T := none
  root : Option T := none
  tail : Option (List T) := none
  str : Option T := none
  norm : Option T := none
  parts : Option (List T) := none
  hash : Option Int := none
/-- The attributes of a _PathParents object -/
structure Pars where
  path : Ob := .none
  drv : T := []
  root : T := []
  tail : List T := []
structure PS where
  heap : List Rec := []
  pars : List Pars := []
  cells : List (List T) := []
  /-- `chain([a], b)`: what is left of the first list, `b`, and the next index in it -/
  its : List (List Ob × Ob × Nat) := []

abbrev PM (α : Type) := M PS Ob α
/-- Not of the kind for which the step is made here -/
def wrong {α : Type} : PM α := raise .out
def getS : PM PS := fun s => (.ok s, s)
def putS (s : PS) : PM Unit := fun _ => (.ok (), s)

def strs : List Ob → List T := List.filterMap fun | .str t => some t | _ => none
def ofT (l : List T) : List Ob := l.map .str
def textOf : Ob → T | .str t => t | _ => []
def namesOf (s : PS) : Ob → List T | .lst l => strs l | .cell j => s.cells.getD j [] | _ => []
/-- `l[:i]`, `l[i:]` -/
def at_ (n : Nat) (i : Int) : Nat := (if i < 0 then n + i else i).toNat
def upTo {α : Type} (l : List α) (i : Int) : List α := l.take (at_ l.length i)
def from_ {α : Type} (l : List α) (i : Int) : List α := l.drop (at_ l.length i)
/-- Where the character is last -/
def lastAt (c : Nat) : T → Option Nat
  | [] => none
  | x :: r => match lastAt c r with
    | some i => some (i + 1)
    | none => if x = c then some 0 else none
/-- `s in t` for a text `s` -/
def within : T → T → Bool
  | a, [] => a.isEmpty
  | a, b :: r => a.isPrefixOf (b :: r) || within a r
/-- `parser.join(a, *l)` for texts -/
def joinPy (w : Bool) (a : T) (l : List T) : Py PyLean.TextLibs.Path.PV := (if w then joinN else joinP) (.val ⟨false, a⟩) (l.map fun t => .val ⟨false, t⟩)
def typeName : Ob → String
  | .none => "NoneType" | .nimpl => "NotImplementedType" | .bool _ => "bool" | .int _ => "int" | .str _ => "str" | .tup _ => "tuple" | .lst _ | .cell _ => "list"
  | .path false _ => "PurePosixPath" | .path true _ => "PureWindowsPath" | .cls _ => "type" | .parents _ => "_PathParents" | .iter _ => "chain" | _ => "object"
def excs : String → String → Bool := fun c d => c == d

/-- A slot, or AttributeError -/
def slot {α : Type} (n : String) (f : α → Ob) : Option α → PM Ob
  | some v => pure (f v)
  | none => raise (.exc "AttributeError" [.str (cs n)])
def rec_ (i : Nat) : PM Rec := do match (← getS).heap[i]? with | some r => pure r | none => wrong
def setRec (i : Nat) (f : Rec → Rec) : PM Unit := do let s ← getS; putS { s with heap := s.heap.modify i f }
def truthS : Ob → PM Bool
  | .none | .tup [] | .lst [] => pure false
  | .bool b => pure b
  | .int n => pure (n != 0)
  | .str t => pure !t.isEmpty
  | .cell j => do let s ← getS; pure !(s.cells.getD j []).isEmpty
  | _ => pure true

section
variable (E : Env) (W : World PS Ob)

/-- `p.n`: the properties run their bodies. -/
def attrPath (w : Bool) (i : Nat) (n : String) : PM Ob := match n with
  | "parser" => pure (.parser w)
  | "__class__" => pure (.cls w)
  | "_raw_paths" => do let r ← rec_ i; slot n (fun l => .lst (ofT l)) r.raw
  | "_drv" => do let r ← rec_ i; slot n .str r.drv
  | "_root" => do let r ← rec_ i; slot n .str r.root
  | "_tail_cached" => do let r ← rec_ i; slot n (fun l => .lst (ofT l)) r.tail
  | "_str" => do let r ← rec_ i; slot n .str r.str
  | "_str_normcase_cached" => do let r ← rec_ i; slot n .str r.norm
  | "_parts_normcase_cached" => do let r ← rec_ i; slot n (fun l => .lst (ofT l)) r.parts
  | "_hash" => do let r ← rec_ i; slot n .int r.hash
  | "drive" => parsed W "_drv" (.path w i)
  | "root" => parsed W "_root" (.path w i)
  | "_tail" => parsed W "_tail_cached" (.path w i)
  | "_raw_path" => rawPath W (.path w i)
  | "_str_normcase" => strNormcase W (.path w i)
  | "_parts_normcase" => partsNormcase W (.path w i)
  | "anchor" => anchor W (.path w i)
  | "parts" => parts W (.path w i)
  | "parent" => parent W (.path w i)
  | "parents" => parents W (.path w i)
  | "name" => name W (.path w i)
  | "stem" => stem W (.path w i)
  | "suffix" => suffix W (.path w i)
  | _ => wrong
def attrS (n : String) : Ob → PM Ob
  | .path w i => attrPath W w i n
  | .parser w => match n with
    | "sep" => pure (.str [sepOf w])
    | "altsep" => pure (if w then .str [47] else .none)
    | _ => wrong
  | .parents j => do match (← getS).pars[j]? with
    | some r => match n with
      | "_path" => pure r.path
      | "_drv" => pure (.str r.drv)
      | "_root" => pure (.str r.root)
      | "_tail" => pure (.lst (ofT r.tail))
      | _ => wrong
    | none => wrong
  | .cls w => match n with
    | "__name__" => pure (.str (cs (if w then "PureWindowsPath" else "PurePosixPath")))
    | _ => wrong
  | .glob c => match n with
    | "__name__" => pure (.str (cs c))
    | _ => wrong
  | _ => wrong
def setattrS (n : String) (o v : Ob) : PM Unit := match o with
  | .path _ i => do
    let s ← getS
    match n with
    | "_raw_paths" => setRec i fun r => { r with raw := some (namesOf s v) }
    | "_drv" => setRec i fun r => { r with drv := some (textOf v) }
    | "_root" => setRec i fun r => { r with root := some (textOf v) }
    | "_tail_cached" => setRec i fun r => { r with tail := some (namesOf s v) }
    | "_str" => setRec i fun r => { r with str := some (textOf v) }
    | "_str_normcase_cached" => setRec i fun r => { r with norm := some (textOf v) }
    | "_parts_normcase_cached" => setRec i fun r => { r with parts := some (namesOf s v) }
    | "_hash" => setRec i fun r => { r with hash := (match v with | .int n => some n | _ => none) }
    | _ => wrong
  | .parents j => do
    let s ← getS
    let set (f : Pars → Pars) : PM Unit := putS { s with pars := s.pars.modify j f }
    match n with
    | "_path" => set fun r => { r with path := v }
    | "_drv" => set fun r => { r with drv := textOf v }
    | "_root" => set fun r => { r with root := textOf v }
    | "_tail" => set fun r => { r with tail := namesOf s v }
    | _ => wrong
  | _ => wrong

/-- `a == b`: for a path the method, whose NotImplemented is the identity then -/
def eqS (a b : Ob) : PM Ob := match a, b with
  | .str a, .str b => pure (.bool (a == b))
  | .path w i, b => do
    match ← pureEq W (.path w i, b) with
    | .nimpl => pure (.bool false)
    | r => pure r
  | _, _ => wrong
/-- `x in parents`: the items by their index, up to IndexError, each compared with `x`, the same object without a call -/
def inParents (x : Ob) (j : Nat) : PM Bool := do
  let s ← getS
  whileX W (fun (k : Nat) => do
    match ← tryX (do let v ← parentsItem W (.parents j, .int k); pure (some v)) (on W "IndexError" fun _ => pure none) with
    | none => return .inr false
    | some v =>
      if W.same v x = true then return .inr true else
      if (← truthS (← eqS W v x)) = true then return .inr true else return .inl (k + 1)) (((s.pars[j]?.map (·.tail.length)).getD 0) + 1) 0
def testS (n : String) (a : List Ob) : PM Bool := match n with
  | "isinstance(_, PurePath)" => match a with | [.path _ _] => pure true | _ => pure false
  | "isinstance(_, str)" => match a with | [.str _] => pure true | _ => pure false
  | "isinstance(_, slice)" => pure false
  | "hasattr(_, 'with_segments')" => match a with | [.path _ _] => pure true | _ => pure false
  | "os.name == 'nt'" => pure E.nt
  | "_ != _" => match a with | [.str a, .str b] => pure (a != b) | _ => wrong
  | "_ >= _" => match a with | [.int a, .int b] => pure (decide (a ≥ b)) | _ => wrong
  | "_ < _" => match a with | [.int a, .int b] => pure (decide (a < b)) | _ => wrong
  | "_ in _" => match a with
    | [.str a, .str b] => pure (within a b)
    | [a, .parents j] => inParents W a j
    | _ => wrong
  | "_ == _" => match a with
    | [a, b] => do truthS (← eqS W a b)
    | _ => wrong
  | _ => wrong
def numS (n : String) (a : List Ob) : PM Int := match n with
  | "len(_)" => match a with
    | [.str t] => pure t.length
    | [.lst l] | [.tup l] => pure l.length
    | [.parents j] => parentsLen W (.parents j)
    | _ => wrong
  | "_.rfind(_)" => match a with
    | [.str t, .str [c]] => pure (match lastAt c t with | some i => (i : Int) | none => -1)
    | _ => wrong
  | _ => wrong
def newPath (w : Bool) : PM Ob := do let s ← getS; putS { s with heap := s.heap ++ [{ w }] }; pure (.path w s.heap.length)
/-- `cls(*args)`: `__new__`, then `__init__` -/
def make (c : Ob) (args : List Ob) : PM Ob := do
  let p ← pureNew W c
  pureInit W (p, args)
  pure p
def callS (n : String) (a : List Ob) : PM Ob := match n with
  -- the functions of the file
  | "str(_)" => match a with | [.str t] => pure (.str t) | [.path w i] => pureStr W (.path w i) | _ => wrong
  | "os.fspath(_)" => match a with | [.str t] => pure (.str t) | [.path w i] => pureStr W (.path w i) | [_] => raise (.exc "TypeError" []) | _ => wrong
  | "_.as_posix()" => match a with | [p] => asPosix W p | _ => wrong
  | "_.with_segments(*_)" => match a with | p :: l => withSegments W (p, l) | _ => wrong
  | "_.with_segments(_)" => match a with | [p, x] => withSegments W (p, [x]) | _ => wrong
  | "_.with_segments(_, _)" => match a with | [p, x, y] => withSegments W (p, [x, y]) | _ => wrong
  | "_._format_parsed_parts(_, _, _)" => match a with | [p, d, r, t] => formatParts W (p, d, r, t) | _ => wrong
  | "_._from_parsed_parts(_, _, _)" => match a with | [p, d, r, t] => fromParts W (p, d, r, t) | _ => wrong
  | "_._from_parsed_string(_)" => match a with | [p, t] => fromString W (p, t) | _ => wrong
  | "_._parse_path(_)" => match a with | [p, t] => parsePath W (p, t) | _ => wrong
  | "_.with_name(_)" => match a with | [p, t] => withName W (p, t) | _ => wrong
  | "_.is_absolute()" => match a with | [p] => isAbsolute W p | _ => wrong
  | "_ == _" => match a with | [a, b] => eqS W a b | _ => wrong
  | "_PathParents(_)" => do
    let s ← getS
    putS { s with pars := s.pars ++ [{}] }
    match a with
    | [p] => do parentsInit W (.parents s.pars.length, p); pure (.parents s.pars.length)
    | _ => wrong
  | "object.__new__(_)" => match a with
    | [.cls w] => newPath w
    | [.glob "PurePosixPath"] => newPath false
    | [.glob "PureWindowsPath"] => newPath true
    | _ => wrong
  -- os.path
  | "_.splitroot(_)" => match a with
    | [.parser w, .str t] => let r := splitroot w t; pure (.tup [.str r.1, .str r.2.1, .str r.2.2])
    | _ => wrong
  | "_.splitdrive(_)" => match a with
    | [.parser w, .str t] => let r := splitroot w t; pure (.tup [.str r.1, .str (r.2.1 ++ r.2.2)])
    | _ => wrong
  | "_.join(*_)" => match a with
    | .parser w :: .str a :: l => match joinPy w a (strs l) with | .ok v => pure (.str v.s) | .error _ => wrong
    | _ => wrong
  -- Python
  | "type(_)" => match a with | [.path w _] => pure (.cls w) | [x] => pure (.glob (typeName x)) | _ => wrong
  | "_.lower()" => match a with | [.str t] => pure (.str (E.low t)) | _ => wrong
  | "hash(_)" => match a with | [.str t] => pure (.int (E.hash t)) | _ => wrong
  | "_.split(_)" => match a with | [.str t, .str [c]] => pure (.lst (ofT (cut c t))) | _ => wrong
  | "_.join(_)" => match a with | [.str [c], .lst l] => pure (.str (joinT c (strs l))) | [.str [c], .cell j] => do let s ← getS; pure (.str (joinT c (s.cells.getD j []))) | _ => wrong
  | "_.startswith(_)" => match a with | [.str t, .str p] => pure (.bool (p.isPrefixOf t)) | _ => wrong
  | "_.endswith(_)" => match a with | [.str t, .str p] => pure (.bool (p.isSuffixOf t)) | _ => wrong
  | "_.lstrip(_)" => match a with | [.str t, .str [c]] => pure (.str (t.dropWhile (· == c))) | _ => wrong
  | "_.replace(_, _)" => match a with | [.str t, .str [a], .str [b]] => pure (.str (t.map fun c => if c == a then b else c)) | _ => wrong
  | "_ < _" => match a with | [.lst a, .lst b] => pure (.bool (decide (strs a < strs b))) | _ => wrong
  | "_ <= _" => match a with | [.lst a, .lst b] => pure (.bool (decide (strs a ≤ strs b))) | _ => wrong
  | "_ > _" => match a with | [.lst a, .lst b] => pure (.bool (decide (strs b < strs a))) | _ => wrong
  | "_ >= _" => match a with | [.lst a, .lst b] => pure (.bool (decide (strs b ≤ strs a))) | _ => wrong
  | "_ + _" => match a with | [.str a, .str b] => pure (.str (a ++ b)) | [.lst a, .lst b] => pure (.lst (a ++ b)) | [.lst a, .cell j] => do let s ← getS; pure (.lst (a ++ ofT (s.cells.getD j []))) | _ => wrong
  | "_ += _" => match a with | [.int a, .int b] => pure (.int (a + b)) | _ => wrong
  | "_ - _" => match a with | [.int a, .int b] => pure (.int (a - b)) | _ => wrong
  | "-_" => match a with | [.int a] => pure (.int (-a)) | _ => wrong
  | "_[_]" => match a with
    | [.str t, .int i] => match t[at_ t.length i]? with | some c => pure (.str [c]) | none => raise (.exc "IndexError" [])
    | [.lst l, .int i] | [.tup l, .int i] => match l[at_ l.length i]? with | some x => pure x | none => raise (.exc "IndexError" [])
    | [.cell j, .int i] => do let s ← getS; let l := s.cells.getD j []; match l[at_ l.length i]? with | some x => pure (.str x) | none => raise (.exc "IndexError" [])
    | _ => wrong
  | "_[:_]" => match a with | [.str t, .int i] => pure (.str (upTo t i)) | [.lst l, .int i] => pure (.lst (upTo l i)) | _ => wrong
  | "_[_:]" => match a with | [.str t, .int i] => pure (.str (from_ t i)) | [.lst l, .int i] => pure (.lst (from_ l i)) | _ => wrong
  | "_.copy()" => match a with | [.lst l] => do let s ← getS; putS { s with cells := s.cells ++ [strs l] }; pure (.cell s.cells.length) | _ => wrong
  | "_[_] = _" => match a with
    | [.cell j, .int i, .str t] => do let s ← getS; putS { s with cells := s.cells.modify j fun l => l.set (at_ l.length i) t }; pure .none
    | _ => wrong
  | "chain(_, _)" => match a with | [.lst l, b] => do let s ← getS; putS { s with its := s.its ++ [(l, b, 0)] }; pure (.iter s.its.length) | _ => wrong
  | _ => wrong
/-- `next(chain([a], b))` -/
def nextS : Ob → PM (Option Ob)
  | .iter j => do
    let s ← getS
    match s.its[j]? with
    | some (x :: l, b, k) => do putS { s with its := s.its.set j (l, b, k) }; pure (some x)
    | some ([], b, k) => do
      let r ← tryX (do let v ← parentsItem W (b, .int k); pure (some v)) (on W "IndexError" fun _ => pure none)
      let s ← getS
      putS { s with its := s.its.set j ([], b, k + 1) }
      pure r
    | none => wrong
  | _ => wrong
def itemsS : Ob → PM (List Ob)
  | .lst l | .tup l => pure l
  | .cell j => do let s ← getS; pure (ofT (s.cells.getD j []))
  | _ => wrong
def reprS : Ob → PM T
  | .str t => pure (E.rep t)
  | .path w i => do let r ← pureRepr W (.path w i); pure (textOf r)
  | _ => wrong
/-- The outside over the outside of the level below -/
def step : World PS Ob where
  none := .none
  bool := .bool
  int := .int
  str := .str
  tup := .tup
  lst := .lst
  glob n := if n = "posixpath" then .parser false else if n = "NotImplemented" then .nimpl else .glob n
  clo := .clo
  exc := .exc
  isNone | .none => true | _ => false
  isNone_none := rfl
  same
    | .path _ i, .path _ j => i == j
    | .parser a, .parser b => a == b
    | .glob a, .glob b => a == b
    | .none, .none => true
    | _, _ => false
  isExc c | .exc d _ => excs c d | _ => false
  attr := attrS W
  setattr := setattrS
  call := callS E W
  num := numS W
  test := testS E W
  callKw f a _ := make W f a
  truth := truthS
  text | .str t => pure t | _ => wrong
  repr := reprS E W
  items := itemsS
  pair | .tup [a, b] => pure (a, b) | _ => wrong
  triple | .tup [a, b, c] => pure (a, b, c) | _ => wrong
  next := nextS W
  out := .out
end
/-- The lowest level: every step ends the model. -/
def dead : World PS Ob where
  none := .none
  bool := .bool
  int := .int
  str := .str
  tup := .tup
  lst := .lst
  glob := .glob
  clo := .clo
  exc := .exc
  isNone | .none => true | _ => false
  isNone_none := rfl
  same _ _ := false
  isExc _ _ := false
  attr _ _ := wrong
  setattr _ _ _ := wrong
  call _ _ := wrong
  num _ _ := wrong
  test _ _ := wrong
  callKw _ _ _ := wrong
  truth _ := wrong
  text _ := wrong
  repr _ := wrong
  items _ := wrong
  pair _ := wrong
  triple _ := wrong
  next _ := wrong
  out := .out
/-- `n` levels: the bodies that a body calls run too, `n` deep. -/
def world (E : Env) : Nat → World PS Ob
  | 0 => step E dead
  | n + 1 => step E (world E n)
end PyLean.TextLibs.Pl.Obj
