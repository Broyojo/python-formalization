import PyLean.TextLibs.Lg.CacheLaws
import PyLean.TextLibs.Lg.Logger
import PyLean.TextLibs.Lg.Hand
import PyLean.TextLibs.Lg.Fmt
import PyLean.TextLibs.Lg.Conf

/-!
An outside for the manager and the loggers in which the step of a method of Lib/logging/__init__.py runs its mirrored body. The state is that of Lg/Tree.lean: the dict of the manager, and for each logger its parent, level, `propagate`, `disabled`,
handlers and cache; and the iterators that are open. A new logger is as `Logger.__init__` leaves it with the level NOTSET, and a new placeholder has its one logger: these two are steps of this outside, and not the bodies. The lock can always be had.
A handler takes a record by a note in the state.
-/

namespace PyLean.TextLibs.Lg

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Op (over)
open PyLean.CoreLibs.Cli (raise tryX finallyX cs bind_run pure_run raise_run)

inductive Ob where
  | none
  | bool (b : Bool)
  | int (i : Int)
  | str (t : T)
  | tup (l : List Ob)
  | lst (l : List Ob)
  | log (r : Ref)
  | ph (t : T)
  | newph (t : T)
  | mgr
  | dict
  | map (t : T)
  | cache (r : Ref)
  | hs (r : Ref)
  | h (k : Nat)
  | rcd
  | it (k : Nat)
  | clo (n : String) (l : List Ob)
  | exc (n : String) (l : List Ob)
abbrev Its := (Nat → List Ob) × Nat
abbrev LM (α : Type) := M (C × Its) Ob α
def odd_ {α : Type} : LM α := raise (.exc "odd" [])
def sees {α : Type} (f : C → α) : LM α := fun s => (.ok (f s.1), s)
def sets (f : C → C) : LM Ob := fun s => (.ok .none, (f s.1, s.2))
def opens (f : C → List Ob) : LM Ob := fun s => (.ok (.it s.2.2), (s.1, (upd s.2.1 s.2.2 (f s.1), s.2.2 + 1)))
def ofPar : Option Ref → Ob | some r => .log r | none => .none
def entOb (u : T) : Ent → Ob | .log => .log (some u) | _ => .ph u
def mem (t : T) : Ent → Bool | .ph l => decide (t ∈ l) | _ => false
/-- The loggers of the placeholder that was made for the name, also when a logger is in the dict in its place -/
def held (c : C) (u : T) : List T := match c.D u with | .ph l => l | _ => c.gone u
def prim : World (C × Its) Ob where
  none := .none
  bool := .bool
  int := .int
  str := .str
  tup := .tup
  lst := .lst
  glob n := if n = "root" then .log none else .clo n []
  clo := .clo
  exc := .exc
  isNone o := match o with | .none => true | _ => false
  isNone_none := rfl
  same a b := match a, b with | .log a, .log b => a == b | _, _ => false
  isExc c o := match o with | .exc d _ => d == c | _ => false
  attr n o := match o with
    | .mgr => match n with
      | "loggerDict" => pure .dict
      | "loggerClass" => pure .none
      | "root" => pure (.log none)
      | "disable" => sees fun c => .int c.off
      | _ => odd_
    | .log r => match n with
      | "name" => pure (.str (nameOf r))
      | "parent" => sees fun c => ofPar (upOf c r)
      | "level" => sees fun c => .int (c.lev r)
      | "propagate" => sees fun c => .bool (c.prop r)
      | "disabled" => sees fun c => .bool (c.dis r)
      | "handlers" => pure (.hs r)
      | "_cache" => pure (.cache r)
      | "manager" => pure .mgr
      | _ => odd_
    | .ph t => match n with | "loggerMap" => pure (.map t) | _ => odd_
    | .h k => match n with | "level" => sees fun c => .int (c.hlev k) | _ => odd_
    | .rcd => match n with | "levelno" => sees fun c => .int c.rlev | _ => odd_
    | _ => odd_
  setattr n o v := match n, o, v with
    | "manager", .log _, .mgr => pure ()
    | "parent", .log (some t), .log r => do let _ ← sets fun c => { c with par := upd c.par t (some r) }
    | "level", .log r, .int l => do let _ ← sets fun c => { c with lev := upd c.lev r l }
    | "_disable", .mgr, .int l => do let _ ← sets fun c => { c with off := l }
    | _, _, _ => odd_
  call n a := match n, a with
    | "_.__enter__()", _ | "_.__exit__()", _ => pure .none
    | "_loggerClass", [] => pure (.clo "Logger" [])
    | "lastResort", [] => sees fun c => match c.last with | some k => .h k | none => .none
    | "raiseExceptions", [] => pure (.bool false)
    | "_(_)", [.clo _ _, .str t] => fun s => (.ok (.log (some t)), ({ fresh s.1 t with D := s.1.D, keys := s.1.keys, gone := s.1.gone }, s.2))
    | "PlaceHolder(_)", [.log (some t)] => pure (.newph t)
    | "_[_] = _", [.dict, .str t, .log _] => sets fun c => { c with D := upd c.D t .log, keys := if t ∈ c.keys then c.keys else c.keys ++ [t], gone := match c.D t with | .ph l => upd c.gone t l | _ => c.gone }
    | "_[_] = _", [.dict, .str u, .newph t] => sets fun c => { c with D := upd c.D u (.ph [t]), keys := c.keys ++ [u] }
    | "_[_] = _", [.map u, .log (some t), _] => sets fun c => { c with D := upd c.D u (match c.D u with | .ph l => .ph (l ++ [t]) | e => e) }
    | "_[_] = _", [.cache r, .int l, .bool b] => sets fun c => { c with cache := upd c.cache r (upd (c.cache r) l (some b)) }
    | "_[_]", [.dict, .str t] => sees fun c => entOb t (c.D t)
    | "_[_]", [.cache r, .int l] => fun s => match s.1.cache r l with | some b => (.ok (.bool b), s) | none => (.error (.exc "KeyError" [.int l]), s)
    | "_[:_]", [.str t, .int i] => pure (.str (t.take i.toNat))
    | "_.keys()", [.map u] => sees fun c => .lst ((held c u).map fun t => .log (some t))
    | "_.values()", [.dict] => sees fun c => .lst (c.keys.map fun t => entOb t (c.D t))
    | "_.clear()", [.cache r] => sets fun c => { c with cache := upd c.cache r fun _ => none }
    | "iter(_)", [.lst l] => opens fun _ => l
    | "iter(_)", [.hs r] => opens fun c => (c.hs r).map .h
    | "_ >= _", [.int a, .int b] => pure (.bool (decide (b ≤ a)))
    | "_.handle(_)", [.h k, .rcd] => sets fun c => { c with got := c.got ++ [k] }
    | _, _ => odd_
  num n a := match n, a with
    | "len(_)", [.str t] => pure t.length
    | "_.rfind(_)", [.str t, .str _] => pure (rf t t.length)
    | "_.rfind(_, _, _)", [.str t, .str _, .int _, .int j] => pure (rf t j.toNat)
    | _, _ => odd_
  test n a := match n, a with
    | "isinstance(_, str)", [.str _] => pure true
    | "isinstance(_, int)", [.int _] => pure true
    | "isinstance(_, PlaceHolder)", [o] => pure (match o with | .ph _ => true | _ => false)
    | "isinstance(_, Logger)", [o] => pure (match o with | .log _ => true | _ => false)
    | "_ in _", [.str t, .dict] => sees fun c => !(c.D t == .no)
    | "_ in _", [.log (some t), .map u] => sees fun c => mem t (c.D u)
    | "_ != _", [.str a, .str b] => pure (decide (a ≠ b))
    | "_ >= _", [.int a, .int b] => pure (decide (b ≤ a))
    | _, _ => odd_
  callKw _ _ _ := odd_
  truth o := match o with
    | .none => pure false
    | .bool b => pure b
    | .int i => pure (decide (i ≠ 0))
    | _ => pure true
  text _ := odd_
  repr _ := odd_
  items _ := odd_
  pair _ := odd_
  triple _ := odd_
  next o := match o with
    | .it k => fun s => match s.2.1 k with
      | [] => (.ok none, s)
      | x :: r => (.ok (some x), (s.1, (upd s.2.1 k r, s.2.2)))
    | _ => odd_
  out := .exc "out" []
/-- With `PlaceHolder.append` and `_checkLevel` -/
def lev1 : World (C × Its) Ob := { prim with call := fun n a => match n, a with
  | "_.append(_)", [.ph u, l] => do placeAppend prim (.ph u, l); return .none
  | "_checkLevel(_)", [l] => checkLevel prim l
  | n, a => prim.call n a }
/-- With the other methods of the manager, the setter of `disable`, and `getEffectiveLevel`; `n` is the number of passes of a loop -/
def lev2 (n : Nat) : World (C × Its) Ob := { lev1 with
  setattr := fun a o v => match a with | "disable" => managerSetDisable lev1 (o, v) | a => lev1.setattr a o v
  call := fun f a => match f, a with
  | "_._fixupParents(_)", [m, l] => do fixupParents lev1 n (m, l); return .none
  | "_._fixupChildren(_, _)", [m, p, l] => do fixupChildren lev1 n (m, p, l); return .none
  | "_._clear_cache()", [m] => do clearCache lev1 n m; return .none
  | "_.getEffectiveLevel()", [l] => effectiveLevel lev1 n l
  | f, a => lev1.call f a }
end PyLean.TextLibs.Lg
