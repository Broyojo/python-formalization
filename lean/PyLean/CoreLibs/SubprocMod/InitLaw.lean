import PyLean.CoreLibs.SubprocMod.Start
import PyLean.CoreLibs.SubprocMod.RunLaw
import PyLean.CoreLibs.SubprocMod.StartWrongDefs

/-! What `Popen.__init__` does with descriptors when it fails -/

set_option linter.unusedVariables false

namespace PyLean.CoreLibs.SubprocMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.Cli (cs)

/-- What is given for `stdin`, `stdout` or `stderr`; `same` is STDOUT, for `stderr` only. -/
inductive Std where
  | none
  | pipe
  | devnull
  | fd
  | same
  deriving DecidableEq
/-- Where it fails: the j-th `io.open` or TextIOWrapper, or `_execute_child`, before or after it has closed the child's ends -/
inductive Fail where
  | opens (j : Nat)
  | wraps (j : Nat)
  | child (closed : Bool)
  deriving DecidableEq
/-- `made`: the descriptors that it opened. `shut`: each `os.close` and each `close()` of a file on a descriptor, in order. `attrs`: attributes of the object, the newest first. `opens`, `wraps`: how many calls there were. -/
structure Fds where
  made : List Int
  shut : List Int
  attrs : List (String × Val)
  opens : Nat
  wraps : Nat
def Std.val (own : Int) : Std → Val
  | .none => .none
  | .pipe => .int (-1)
  | .devnull => .int (-3)
  | .fd => .int own
  | .same => .int (-2)
section
variable (i o e : Std) (f : Fail)
/-- What `_get_handles` gives: pipes 3, 4 and 5, 6 and 7, 8; `_devnull` 9; the descriptors that were given 50, 51, 52 -/
def handles : List Int × List Int × Bool :=
  let p := match i with | .pipe => (3, 4) | .devnull => (9, -1) | .fd => (50, -1) | _ => ((-1 : Int), (-1 : Int))
  let c := match o with | .pipe => (5, 6) | .devnull => (-1, 9) | .fd => (-1, 51) | _ => ((-1 : Int), (-1 : Int))
  let r := match e with | .pipe => (7, 8) | .devnull => (-1, 9) | .fd => (-1, 52) | .same => (-1, if c.2 = -1 then 1 else c.2) | _ => ((-1 : Int), (-1 : Int))
  let d := i == .devnull || o == .devnull || e == .devnull
  ([p.1, p.2, c.1, c.2, r.1, r.2], (if i = .pipe then [3, 4] else []) ++ (if o = .pipe then [5, 6] else []) ++ (if e = .pipe then [7, 8] else []) ++ (if d = true then [9] else []), d)
def closer (a : List Val) : List Int := a.filterMap fun x => match x with | .int i => some i | _ => none
/-- The ends that `_close_pipe_fds` closes -/
def childEnds : List Int := (if i = .pipe then [3] else []) ++ (if o = .pipe then [6] else []) ++ (if e = .pipe then [8] else []) ++ (if (handles i o e).2.2 = true then [9] else [])
def initOut : Out' Fds where
  attr n _ s := ((s.attrs.find? fun p => p.1 == n).map (·.2)).getD .none
  setattr n _ v s := { s with attrs := (n, v) :: s.attrs }
  call n a s := match n, a with
    | "_can_fork_exec", _ => (.ok (.bool true), s)
    | "threading.Lock()", _ => (.ok (.obj "lock"), s)
    | "_text_encoding()", _ => (.ok (.str (cs "utf-8")), s)
    | "_._get_handles(_, _, _)", _ => (.ok (.tup ((handles i o e).1.map .int)), { s with made := (handles i o e).2.1, attrs := if (handles i o e).2.2 = true then ("_devnull", .int 9) :: s.attrs else s.attrs })
    | "io.open(_, _, _)", x :: _ => if f = .opens s.opens then (.error (.exc "OSError" []), s) else (.ok (.clo "file" [x]), { s with opens := s.opens + 1 })
    | "io.TextIOWrapper(_, write_through=_, line_buffering=_, encoding=_, errors=_)", x :: _ => if f = .wraps s.wraps then (.error (.exc "LookupError" []), s) else (.ok x, { s with wraps := s.wraps + 1 })
    | "io.TextIOWrapper(_, encoding=_, errors=_)", x :: _ => if f = .wraps s.wraps then (.error (.exc "LookupError" []), s) else (.ok x, { s with wraps := s.wraps + 1 })
    | "_.close()", [.clo _ [.int x]] => (.ok .none, { s with shut := s.shut ++ [x] })
    | "os.close(_)", [.int x] => (.ok .none, { s with shut := s.shut ++ [x] })
    | "_._execute_child(_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _)", _ =>
      if f = .child true then (.error (.exc "FileNotFoundError" []), { s with shut := s.shut ++ childEnds i o e, attrs := ("_closed_child_pipe_fds", .bool true) :: s.attrs }) else if f = .child false then (.error (.exc "ValueError" []), s) else (.ok .none, s)
    | _, _ => (.ok .none, s)
  num _ _ _ := 0
  test n a s := match n, a with
    | "_ == _", [.int x, .int y] => x == y
    | "_ != _", [.int x, .int y] => x != y
    | "_ < _", [.int x, .int y] => decide (x < y)
    | "_ > _", [.int x, .int y] => decide (y < x)
    | "isinstance(_, int)", [.int _] => true
    | "hasattr(_, '_devnull')", _ => s.attrs.any fun p => p.1 == "_devnull"
    | _, _ => false
  same _ _ := false
  isExc c x := match x with | .exc d _ => c == d || (c == "OSError" && d == "FileNotFoundError") | _ => false
  view _ _ := none
/-- The arguments `Popen(args, stdin=i, stdout=o, stderr=e, text=t)`, and no descriptor yet -/
abbrev InitBody := World (Store Fds) Val → Nat → Val × Val × Option Val × Option Val × Option Val × Option Val × Option Val × Option Val × Option Val × Option Val × Option Val × Option Val × Option Val × Option Val × Option Val × Option Val × Option Val × Option Val × Option Val × Option Val × Option Val × Option Val × Option Val × Option Val × Option Val × Option Val × Option Val → LM Fds Unit
/-- This body, or another one in its place, when it fails at `f` -/
def initRunOf (init : InitBody) (t : Bool) : Except Val Unit × Store Fds := init (initOut i o e f).W 9 (.obj "self", .lst [.str (cs "true")], none, none, some (i.val 50), some (o.val 51), some (e.val 52), none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some (.bool t), none, none, none) ⟨⟨[], [], [], 0, 0⟩, []⟩
def initRun (t : Bool) : Except Val Unit × Store Fds := initRunOf i o e f (fun W n => popenInit W n) t
/-- The own ends of the pipes, in the order in which their files are made -/
def ownEnds : List Int := (if i = .pipe then [4] else []) ++ (if o = .pipe then [5] else []) ++ (if e = .pipe then [7] else [])
/-- How many files have been made when it fails at `f` -/
def Fail.files : Fail → Nat | .opens j => j | .wraps j => j + 1 | .child _ => 3
/-- Does `__init__` get as far as `f`? -/
def Fail.comes (t : Bool) : Fail → Bool | .opens j => decide (j < (ownEnds i o e).length) | .wraps j => t && decide (j < (ownEnds i o e).length) | .child _ => true
end
def raised : Except Val Unit → Bool | .error _ => true | _ => false
def Once (s : Fds) : Prop := (∀ x ∈ s.made, s.shut.count x = 1) ∧ ∀ x ∈ s.shut, x ∈ s.made
instance (s : Fds) : Decidable (Once s) := by unfold Once; infer_instance
def ends : List Std := [.none, .pipe, .devnull, .fd]
/-- Each place at which it can fail: there are at most three files. -/
def fails : List Fail := [.opens 0, .opens 1, .opens 2, .wraps 0, .wraps 1, .wraps 2, .child true, .child false]
/-- Wherever `__init__` fails after `_get_handles`, it raises, and of the descriptors that it opened exactly the own ends of the pipes for which no file has been made stay open; each other one has been closed once, and none that it did not open. So nothing stays open if `_execute_child` is what fails, or the TextIOWrapper for the last pipe. -/
def InitClosesOf (init : InitBody) : Prop := ∀ i ∈ ends, ∀ o ∈ ends, ∀ e ∈ .same :: ends, ∀ f ∈ fails, ∀ t : Bool, let r := initRunOf i o e f init t
  raised r.1 = f.comes i o e t ∧ (raised r.1 = true → (∀ x ∈ r.2.s.made, r.2.s.shut.count x = if x ∈ (ownEnds i o e).drop f.files then 0 else 1) ∧ ∀ x ∈ r.2.s.shut, x ∈ r.2.s.made)
def InitCloses : Prop := InitClosesOf fun W n => popenInit W n
/-- The same wherever it fails -/
def InitClosesAll : Prop := ∀ i ∈ ends, ∀ o ∈ ends, ∀ e ∈ .same :: ends, ∀ (t : Bool) (f : Fail), let r := initRun i o e f t; raised r.1 = true → Once r.2.s
set_option maxRecDepth 4000 in
theorem initCloses_proven : InitCloses := by unfold InitCloses InitClosesOf; decide +kernel
/-- With three pipes and an encoding that does not exist, 5 and 7 stay open. -/
theorem initClosesAll_refuted : ¬InitClosesAll := fun h =>
  absurd (h .pipe (by decide) .pipe (by decide) .pipe (by decide) true (.wraps 0) (by decide +kernel)) (by decide +kernel)
/-- An `__init__` that closes the child's ends a second time (`popenInit_w2` in StartWrongDefs.lean), and one that leaves the files open (`popenInit_w3`) -/
theorem initCloses_wrong1 : ¬InitClosesOf fun W n => popenInit_w2 W n := fun h =>
  absurd (h .pipe (by decide) .none (by decide) .none (by decide) (.child true) (by decide) false) (by decide +kernel)
theorem initCloses_wrong2 : ¬InitClosesOf fun W n => popenInit_w3 W n := fun h =>
  absurd (h .pipe (by decide) .none (by decide) .none (by decide) (.child true) (by decide) false) (by decide +kernel)
end PyLean.CoreLibs.SubprocMod
