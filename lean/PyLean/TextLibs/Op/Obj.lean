import PyLean.TextLibs.Op.CmdLaws
import PyLean.TextLibs.Op.Parser

/-!
An outside for the parsing methods of `OptionParser` in which the step of a method runs its mirrored body. `Env` says what the options are; the state has the two lists, the values and the iterators that are open. `error` ends the program, as the
method of the class does. `process` of an option is any function of the option, its string, the text or texts, and the values: it can fail, and it does not touch the lists.
-/

namespace PyLean.TextLibs.Op

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (raise tryX cs bind_run pure_run raise_run)

structure CS (S : Type) where
  rargs : List T
  largs : List T
  vals : S
  its : Nat → List T
  top : Nat
section
variable {S : Type}
abbrev CM (S α : Type) := M (CS S) Ob α
def get_ : CM S (CS S) := fun s => (.ok s, s)
def put_ (s : CS S) : CM S Unit := fun _ => (.ok (), s)
def lift_ {α : Type} : Except Ob α → CM S α | .ok a => pure a | .error e => raise e
/-- A step that this outside does not have -/
def odd_ {α : Type} : CM S α := raise (.exc "odd" [])
def ofVal : Val → Ob | .none => .none | .one t => .str t | .many l => .strs l
def toVal : Ob → Val | .str t => .one t | .strs l => .many l | _ => .none
def prim (E : Env S) : World (CS S) Ob where
  none := .none
  bool := .bool
  int := .int
  str := .str
  tup := .tup
  lst l := .strs (l.filterMap fun | .str t => some t | _ => none)
  glob n := .clo n []
  clo := .clo
  exc := .exc
  isNone o := match o with | .none => true | _ => false
  isNone_none := rfl
  same _ _ := false
  isExc c o := match o with | .exc d _ => d == c || (c == "BadOptionError" && d == "AmbiguousOptionError") | _ => false
  attr n o := match n, o with
    | "_long_opt", .self => pure .long
    | "_short_opt", .self => pure .short
    | "allow_interspersed_args", .self => pure (.bool E.inter)
    | "nargs", .opt i => pure (match E.nargs i with | some n => .int n | none => .none)
    | "type", .opt i => pure (match E.nargs i with | some _ => .str (cs "string") | none => .none)
    | _, _ => odd_
  setattr n o v := match n, o, v with
    | "rargs", .self, .rargs => pure ()
    | "largs", .self, .largs => pure ()
    | "values", .self, .vals => pure ()
    | _, _, _ => odd_
  call n a := match n, a with
    | "_.pop(_)", [.rargs, .int 0] => do
      let s ← get_
      match s.rargs with
      | [] => raise (.exc "IndexError" [.str (cs "pop from empty list")])
      | t :: r => put_ { s with rargs := r }; return .str t
    | "_.insert(_, _)", [.rargs, .int 0, .str t] => do let s ← get_; put_ { s with rargs := t :: s.rargs }; return .none
    | "del _[_]", [.rargs, .int 0] => do let s ← get_; put_ { s with rargs := s.rargs.tail }; return .none
    | "del _[_:_]", [.rargs, .int 0, .int n] => do let s ← get_; put_ { s with rargs := s.rargs.drop n.toNat }; return .none
    | "_[_:_]", [.rargs, .int 0, .int n] => do return .strs ((← get_).rargs.take n.toNat)
    | "_[_]", [.rargs, .int 0] => do match (← get_).rargs with | [] => raise (.exc "IndexError" [.str (cs "list index out of range")]) | t :: _ => return .str t
    | "_.append(_)", [.largs, .str t] => do let s ← get_; put_ { s with largs := s.largs ++ [t] }; return .none
    | "tuple(_)", [.strs l] => return .strs l
    | "_[_:_]", [.str t, .int 0, .int n] => return .str (t.take n.toNat)
    | "_[:_]", [.str t, .int n] => return .str (t.take n.toNat)
    | "_[_:]", [.str t, .int n] => return .str (t.drop n.toNat)
    | "_.split(_, _)", [.str t, .str [61], .int 1] => return .strs (match halves t with | some (a, b) => [a, b] | none => [t])
    | "_ + _", [.str a, .str b] => return .str (a ++ b)
    | "_[_]", [.long, .str t] => match look E.long t with | some i => return .opt i | none => raise (.exc "KeyError" [.str t])
    | "_.get(_)", [.short, .str t] => return match look E.short t with | some i => .opt i | none => .none
    | "_.keys()", [.long] => return .strs E.keys
    | "_.startswith(_)", [.str a, .str b] => return .bool (b.isPrefixOf a)
    | "_.sort()", [.strs l] => return .strs (sortT l)
    | "iter(_)", [.strs l] => do let s ← get_; put_ { s with its := fun k => if k = s.top then l else s.its k, top := s.top + 1 }; return .it s.top
    | "iter(_)", [.str t] => do let s ← get_; put_ { s with its := fun k => if k = s.top then t.map ([·]) else s.its k, top := s.top + 1 }; return .it s.top
    | "gettext(_)", [.str t] => return .str t
    | "ngettext(_, _, _)", [.str a, .str b, .int n] => return .str (if n = 1 then a else b)
    | "_ % _", [.str f, .clo _ [.str o, .int n]] => return .str (o ++ cs " option requires " ++ dig 30 n.toNat ++ f.drop (cs "%(option)s option requires %(number)d").length)
    | "_ % _", [.str f, .str o] => return .str (o ++ f.drop 2)
    | "_.error(_)", [.self, .str t] => raise (.exc "SystemExit" [.str t])
    | "_.process(_, _, _, _)", [.opt i, .str o, v, .vals, .self] => do
      let s ← get_
      let x ← lift_ (E.act i o (toVal v) s.vals)
      put_ { s with vals := x }; return .int 1
    | "str(_)", [.exc _ l] => return .clo "text of an exception" l
    | _, _ => odd_
  num n a := match n, a with
    | "len(_)", [.rargs] => do return (← get_).rargs.length
    | "len(_)", [.str t] => return t.length
    | _, _ => odd_
  test n a := match n, a with
    | "_ == _", [.str a, .str b] => return a == b
    | "_ == _", [.int a, .int b] => return a == b
    | "_ < _", [.int a, .int b] => return a < b
    | "_ in _", [.str [c], .str t] => return t.contains c
    | "_ in _", [.str t, .long] => return decide (t ∈ E.keys)
    | _, _ => odd_
  callKw _ _ _ := odd_
  truth o := match o with
    | .rargs => do return !(← get_).rargs.isEmpty
    | .bool b => return b
    | .none => return false
    | _ => return true
  text _ := odd_
  repr _ := odd_
  items _ := odd_
  pair o := match o with | .strs [a, b] => return (.str a, .str b) | _ => odd_
  triple _ := odd_
  next o := match o with
    | .it k => do
      let s ← get_
      match s.its k with
      | [] => return none
      | t :: r => put_ { s with its := fun j => if j = k then r else s.its j }; return some (.str t)
    | _ => odd_
  out := .exc "out" []
/-- With the functions of Option and the module -/
def lev1 (E : Env S) : World (CS S) Ob := { prim E with call := fun n a => match n, a with
  | "_match_abbrev(_, _)", [t, m] => matchAbbrev (prim E) (E.long.length + 1) (t, m)
  | "_.takes_value()", [o] => takesValue (prim E) o
  | n, a => (prim E).call n a }
/-- With `_match_long_opt` too -/
def lev2 (E : Env S) : World (CS S) Ob := { lev1 E with call := fun n a => match n, a with
  | "_._match_long_opt(_)", [p, t] => matchLong (lev1 E) (p, t)
  | n, a => (lev1 E).call n a }
/-- With `_process_long_opt` and `_process_short_opts` too. The number of steps for the characters of an argument is more than its length. -/
def lev3 (E : Env S) : World (CS S) Ob := { lev2 E with call := fun n a => match n, a with
  | "_._process_long_opt(_, _)", [p, r, v] => do processLong (lev2 E) (p, r, v); return .none
  | "_._process_short_opts(_, _)", [p, r, v] => do processShort (lev2 E) ((← get_).rargs.headD []).length.succ (p, r, v); return .none
  | n, a => (lev2 E).call n a }
/-- The outcome of a run without the iterators: what is left in the two lists, and the values -/
def seen {α : Type} : Except Ob α × CS S → Except Ob (List T × List T × S)
  | (.ok _, s) => .ok (s.rargs, s.largs, s.vals)
  | (.error e, _) => .error e
end
end PyLean.TextLibs.Op
