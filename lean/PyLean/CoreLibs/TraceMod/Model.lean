import PyLean.CoreLibs.PstatsMod.Laws

/-! Lib/trace.py, CPython 3.15.2: the ignore list, merging of counts, the lines of code objects, and the runs. -/

namespace PyLean.CoreLibs.TraceMod
open PyLean.CoreLibs.PstatsMod

/-- `_Ignore`: a set, by the order in which it is walked; the directories; and what is known by now -/
structure Ignore where
  mods : List Txt
  dirs : List Txt
  known : Dict Txt Int
  deriving DecidableEq, Repr
def starts (p t : Txt) : Bool := p.isPrefixOf t
/-- `_Ignore.names`, :74-115 -/
def names (s : Ignore) (filename : Option Txt) (m : Txt) : Int × Ignore :=
  match s.known.get m with
  | some v => (v, s)
  | none =>
    let yes : Int × Ignore := (1, { s with known := s.known.set m 1 })
    if m ∈ s.mods then yes
    else if s.mods.any fun a => starts (a ++ tx ".") m then yes
    else match filename with
      | none => yes
      | some f => if s.dirs.any fun d => starts (d ++ tx "/") f then yes else (0, { s with known := s.known.set m 0 })
/-- `CoverageResults.is_ignored_filename`, :179-183 -/
def isIgnored (f : Txt) : Bool := starts (tx "<") f && (tx ">").isSuffixOf f

/-- `CoverageResults`: any keys -/
structure Results (A B C : Type) where
  counts : Dict A Int
  called : Dict B Int
  callers : Dict C Int
  deriving DecidableEq, Repr
/-- `CoverageResults.update`, :185-201 -/
def update {A B C : Type} [DecidableEq A] [DecidableEq B] [DecidableEq C] (s o : Results A B C) : Results A B C where
  counts := o.counts.foldl (fun d p => d.set p.1 ((d.get p.1).getD 0 + p.2)) s.counts
  called := o.called.foldl (fun d p => d.set p.1 1) s.called
  callers := o.callers.foldl (fun d p => d.set p.1 1) s.callers

/-- A constant: a code object with the lines that `dis.findlinestarts` gives (None is one) and its own constants, or something else -/
inductive Const where
  | other | code (lines : List (Option Int)) (consts : List Const)
abbrev Lines := Dict (Option Int) Int
/-- `_find_lines_from_code`, :331-339 -/
def linesOf (lines strs : List (Option Int)) : Lines := lines.foldl (fun d n => if n ∈ strs then d else d.set n 1) []
mutual
/-- `_find_lines`, :341-351 -/
def findLines (lines : List (Option Int)) (consts : List Const) (strs : List (Option Int)) : Lines := loop consts strs (linesOf lines strs)
def loop : List Const → List (Option Int) → Lines → Lines
  | [], _, d => d
  | .other :: l, strs, d => loop l strs d
  | .code ls cs :: l, strs, d => loop l strs ((findLines ls cs strs).foldl (fun d p => d.set p.1 p.2) d)
end

/-- `Trace.localtrace_count`, :590-596: the counts afterwards; the answer is always `self.localtrace`, given as its identity. -/
def localCount (loc : Nat) (counts : Dict (Txt × Int) Int) (why file : Txt) (line : Int) : Nat × Dict (Txt × Int) Int :=
  if why = tx "line" then (loc, counts.set (file, line) ((counts.get (file, line)).getD 0 + 1)) else (loc, counts)

/-- A dict that is given, or a new one for the globals or the locals -/
inductive Names where
  | given (n : Nat) | newGlobals | newLocals
  deriving DecidableEq, Repr
/-- `threading.settrace`, `sys.settrace` (the tracer or None), `exec` and the function: any functions -/
structure World (ω : Type) where
  thread : Bool → ω → Option Exc × ω
  sys : Bool → ω → Option Exc × ω
  exec : Txt → Names → Names → ω → R Unit × ω
  call : Nat → ω → R Nat × ω
  main : Nat
variable {ω : Type} (W : World ω)
/-- `Trace.runctx`, :446-457 -/
def runctx (nothing : Bool) (cmd : Txt) (g l : Option Nat) (w : ω) : R Unit × ω :=
  let g := match g with | none => .newGlobals | some n => .given n
  let l := match l with | none => .newLocals | some n => .given n
  if nothing then W.exec cmd g l w
  else match W.thread true w with
    | (some e, w) => (.error e, w)
    | (none, w) => match W.sys true w with
      | (some e, w) => (.error e, w)
      | (none, w) =>
        let r := W.exec cmd g l w
        match W.sys false r.2 with
        | (some e, w) => (.error e, w)
        | (none, w) => match W.thread false w with
          | (some e, w) => (.error e, w)
          | (none, w) => (r.1, w)
/-- `Trace.run`, :441-444 -/
def run (nothing : Bool) (cmd : Txt) (w : ω) : R Unit × ω := runctx W nothing cmd (some W.main) (some W.main) w
/-- `Trace.runfunc`, :459-468 -/
def runfunc (nothing : Bool) (f : Nat) (w : ω) : R Nat × ω :=
  if nothing then W.call f w
  else match W.sys true w with
    | (some e, w) => (.error e, w)
    | (none, w) =>
      let r := W.call f w
      match W.sys false r.2 with
      | (some e, w) => (.error e, w)
      | (none, w) => (r.1, w)
end PyLean.CoreLibs.TraceMod
