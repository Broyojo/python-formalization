import PyLean.TextLibs.PathNtExt
import PyLean.TextLibs.Sh.Base

/-!
Paths as texts: what `PurePosixPath` and `PureWindowsPath` compute, as functions over texts (lists of character numbers), for the laws. `false` is the POSIX flavour, `true` the Windows one. A path is given by the
text that `_raw_path` gives, the one text of `PurePath(text)`; `difftest/textlibs_pathlib.py` compares every function here with CPython.
-/

namespace PyLean.TextLibs.Pl.Text

open PyLean
open PyLean.TextLibs.Path (splitrootP splitrootN toBack isSepN)

abbrev T := List Nat
/-- The drive, the root and the names -/
abbrev Parts := T × T × List T

def sepOf (w : Bool) : Nat := if w then 92 else 47
/-- `s.split(sep)` -/
def cut (sep : Nat) : T → List T
  | [] => [[]]
  | c :: r => if c = sep then [] :: cut sep r else match cut sep r with
    | a :: l => (c :: a) :: l
    | [] => [[c]]
/-- `sep.join(l)` -/
def joinT (sep : Nat) : List T → T
  | [] => []
  | [a] => a
  | a :: b :: r => a ++ sep :: joinT sep (b :: r)
/-- `[x for x in rel.split(sep) if x and x != '.']`, Lib/pathlib/__init__.py:301 -/
def names (sep : Nat) (rel : T) : List T := (cut sep rel).filter fun x => !x.isEmpty && x != [46]
def splitroot (w : Bool) : T → T × T × T := if w then splitrootN else splitrootP
/-- Lib/pathlib/__init__.py:293-300 -/
def uncRoot (sep : Nat) (drv root : T) : T :=
  if root.isEmpty && drv.head? == some sep && drv.getLast? != some sep then
    let l := cut sep drv
    if l.length = 4 ∧ ([[], [63], [46], [63, 46]] : List T).contains (l.getD 2 []) = false then [sep] else if l.length = 6 then [sep] else root
  else root
/-- `_parse_path`, Lib/pathlib/__init__.py:285-301 -/
def parse (w : Bool) (s : T) : Parts :=
  if s = [] then ([], [], []) else
  let r := splitroot w (if w then toBack s else s)
  (r.1, uncRoot (sepOf w) r.1 r.2.1, names (sepOf w) r.2.2)
/-- `splitdrive(x)[0]` is not empty. -/
def hasDrive (w : Bool) (x : T) : Bool := !(splitroot w x).1.isEmpty
/-- `_format_parsed_parts`, Lib/pathlib/__init__.py:265-270 -/
def format (w : Bool) (p : Parts) : T :=
  if !p.1.isEmpty || !p.2.1.isEmpty then p.1 ++ p.2.1 ++ joinT (sepOf w) p.2.2
  else match p.2.2 with
    | [] => []
    | a :: r => if hasDrive w a then joinT (sepOf w) ([46] :: a :: r) else joinT (sepOf w) (a :: r)
/-- `str(p)`, Lib/pathlib/__init__.py:257-258 -/
def show_ (w : Bool) (p : Parts) : T := let t := format w p; if t.isEmpty then [46] else t
def partsOf (p : Parts) : List T := if !p.1.isEmpty || !p.2.1.isEmpty then (p.1 ++ p.2.1) :: p.2.2 else p.2.2
def parentOf (p : Parts) : Parts := (p.1, p.2.1, p.2.2.dropLast)
def nameOf (p : Parts) : T := p.2.2.getLast?.getD []
/-- The parents, the nearest first -/
def parentsOf (p : Parts) : List Parts := (List.range p.2.2.length).map fun i => (p.1, p.2.1, p.2.2.take (p.2.2.length - i - 1))
/-- Lib/pathlib/__init__.py:412 -/
def badName (w : Bool) (n : T) : Bool := n.isEmpty || n.contains (sepOf w) || (w && n.contains 47) || n == [46]
/-- `with_name`: none for ValueError -/
def withName (w : Bool) (p : Parts) (n : T) : Option Parts := if badName w n || p.2.2.isEmpty then none else some (p.1, p.2.1, p.2.2.dropLast ++ [n])
def dots (s : T) : T := s.dropWhile (· == 46)
/-- Where the last dot is -/
def lastDot : T → Option Nat
  | [] => none
  | c :: r => match lastDot r with
    | some i => some (i + 1)
    | none => if c = 46 then some 0 else none
def stemOf (n : T) : T := match lastDot n with
  | some i => if (dots (n.take i)).isEmpty then n else n.take i
  | none => n
def suffixOf (n : T) : T := match lastDot (dots n) with
  | some i => (dots n).drop i
  | none => []
/-- `with_suffix`, Lib/pathlib/__init__.py:431-443 -/
def withSuffix (w : Bool) (p : Parts) (s : T) : Option Parts :=
  if (stemOf (nameOf p)).isEmpty then none else if !s.isEmpty && s.head? != some 46 then none else withName w p (stemOf (nameOf p) ++ s)
/-- `posixpath.join(a, b)` for two texts -/
def joinTwo (a b : T) : T := if b.head? = some 47 then b else if a.isEmpty || a.getLast? = some 47 then a ++ b else a ++ 47 :: b
/-- What `==` compares and `_parts_normcase` is made of, on POSIX -/
def key (p : Parts) : List T := cut 47 (show_ false p)
/-- `relative_to` without `walk_up` for two POSIX paths: the names after those of the other one, if that is the path or one of its parents; else none for ValueError -/
def relativeTo (p q : Parts) : Option Parts :=
  if show_ false q = show_ false p ∨ (parentsOf p).any (fun x => show_ false x = show_ false q) = true then some ([], [], p.2.2.drop q.2.2.length) else none
end PyLean.TextLibs.Pl.Text
