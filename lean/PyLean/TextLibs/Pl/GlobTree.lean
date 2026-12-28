import PyLean.TextLibs.FnmatchSpec
import PyLean.UnicodeObj.Ctype
import PyLean.UnicodeObj.Repr
import PyLean.CoreLibs.Cli.Steps

/-! `Path.glob` (Lib/pathlib/__init__.py:1042-1070) with what it calls, `PurePath._parse_pattern` (:304-326) and the selectors of `_StringGlobber` (Lib/glob.py:381-553), on a tree of files. Posix. -/

namespace PyLean.TextLibs.PlGlob

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Fnmatch (Tok tokens)

abbrev T := List Nat

/-! ### The tree of files -/
/-- A file that is no directory; a directory: may it be listed (r), may names be looked up in it (x), its entries in the order of `os.scandir`, the directory above it; a symbolic link with what it leads to in the end, no link, or nothing if it is broken, goes in a circle, or goes through a directory that may not be entered -/
inductive Kind
  | file
  | dir (list enter : Bool) (kids : List (T × Nat)) (up : Nat)
  | link (to : Option Nat)
structure FS where
  node : Nat → Kind
  root : Nat
  cwd : Nat
def isDirK : Kind → Bool | .dir .. => true | _ => false
def follow (fs : FS) (n : Nat) : Option Nat := match fs.node n with | .link t => t | _ => some n
/-- One name looked up in d -/
def comp (fs : FS) (d : Nat) (c : T) : Option Nat := match fs.node d with
  | .dir _ true kids up => if c = [46] then some d else if c = [46, 46] then some up else kids.lookup c
  | _ => none
/-- `t.split('/')` -/
def segs : T → List T
  | [] => [[]]
  | c :: t => if c = 47 then [] :: segs t else match segs t with
    | s :: l => (c :: s) :: l
    | [] => [[c]]
/-- `t.split('/')` without the empty texts -/
def comps (t : T) : List T := (segs t).filter (· ≠ [])
def start (fs : FS) (p : T) : Nat := if p.head? = some 47 then fs.root else fs.cwd
/-- All names looked up one after the other, links followed -/
def through (fs : FS) (s : Nat) (l : List T) : Option Nat := l.foldlM (fun d c => (comp fs d c).bind (follow fs)) s
/-- The node that `lstat(p)` is about, if it succeeds: a link at the end is not followed, unless a slash is behind it, and then it has to lead to a directory. -/
def lstat (fs : FS) (p : T) : Option Nat :=
  if p = [] then none else
  let l := comps p
  if p.getLast? = some 47 then (through fs (start fs p) l).bind fun n => if isDirK (fs.node n) then some n else none
  else match l.getLast? with
    | none => none
    | some c => (through fs (start fs p) l.dropLast).bind fun d => comp fs d c
/-- `os.path.lexists(p)` -/
def lexists (fs : FS) (p : T) : Bool := (lstat fs p).isSome
/-- An entry of `os.scandir`: name, path, `is_dir()` and `is_dir(follow_symlinks=False)`. False stands for the OSError too that is_dir() raises for a link in a directory without x or in a circle: both callers go on in the same way. -/
structure Ent where
  name : T
  path : T
  dirF : Bool
  dirN : Bool
def joinPF (p n : T) : T := p ++ (if p ≠ [] ∧ p.getLast? ≠ some 47 then [47] else []) ++ n
def isDirF (fs : FS) (enter : Bool) (k : Nat) : Bool := match fs.node k with
  | .dir .. => true | .link (some t) => enter && isDirK (fs.node t) | _ => false
/-- The directory that p leads to -/
def dirOf (fs : FS) (p : T) : Option Nat := ((lstat fs p).bind (follow fs)).bind fun n => if isDirK (fs.node n) then some n else none
/-- `_StringGlobber.scandir(p)` (Lib/glob.py:543-549); none for an OSError -/
def scandir (fs : FS) (p : T) : Option (List Ent) := (dirOf fs p).bind fun n => match fs.node n with
  | .dir true enter kids _ => some (kids.map fun k => ⟨k.1, joinPF p k.1, isDirF fs enter k.2, isDirK (fs.node k.2)⟩)
  | _ => none

/-! ### What the regular expressions of glob.translate match -/
/-- `[^/]*`, `[^/]`, a character, a set, `[^/]+`, `(?:.+/)?` and `.*` -/
inductive Re | star | qm | lit (c : Nat) | set (st : T) | one | segs | any
  deriving DecidableEq, Repr
inductive Item | ch (c : Nat) | rng (a b : Nat)
  deriving DecidableEq, Repr
/-- Characters and ranges; a hyphen at one end is itself. -/
def items : T → List Item
  | a :: 45 :: b :: r => .rng a b :: items r
  | a :: r => .ch a :: items r
  | [] => []
def Item.real : Item → Bool | .rng a b => a ≤ b | .ch _ => true
/-- The set with its negation. fnmatch takes empty ranges out first, and looks for the ! afterwards; so [b-a!x] is negated, and the range that began with ! is read anew. -/
def setOf (st : T) : Bool × List Item :=
  let l : List Item := match st with | 33 :: r => .ch 33 :: items r | _ => items st
  match l.filter Item.real with
  | .ch 33 :: r => (true, r)
  | .rng 33 b :: r => (true, .ch 45 :: .ch b :: r)
  | l => (false, l)
def low (c : Nat) : Nat := UnicodeObj.toLowercase c
def same (cs : Bool) (a b : Nat) : Bool := if cs then a == b else low a == low b
def Item.has (cs : Bool) (c : Nat) : Item → Bool
  | .ch a => same cs a c
  | .rng a b => if cs then a ≤ c && c ≤ b else (a ≤ low c && low c ≤ b) || (a ≤ UnicodeObj.toUppercase (low c) && UnicodeObj.toUppercase (low c) ≤ b)
def setHas (cs : Bool) (st : T) (c : Nat) : Bool := let s := setOf st; s.1 != s.2.any (·.has cs c)
/-- Does the whole text match -/
def rmatch (cs : Bool) : List Re → T → Bool
  | [], t => t.isEmpty
  | .star :: r, t => (List.range (t.length + 1)).any fun i => !(t.take i).contains 47 && rmatch cs r (t.drop i)
  | .one :: r, t => (List.range (t.length + 1)).any fun i => i != 0 && !(t.take i).contains 47 && rmatch cs r (t.drop i)
  | .any :: r, t => (List.range (t.length + 1)).any fun i => rmatch cs r (t.drop i)
  | .segs :: r, t => rmatch cs r t || (List.range t.length).any fun i => i != 0 && t[i]? == some 47 && rmatch cs r (t.drop (i + 1))
  | .qm :: r, t => match t with | c :: u => c != 47 && rmatch cs r u | [] => false
  | .lit a :: r, t => match t with | c :: u => same cs a c && rmatch cs r u | [] => false
  | .set st :: r, t => match t with | c :: u => setHas cs st c && rmatch cs r u | [] => false
def reTok : Tok → Re | .star => .star | .qm => .qm | .set st => .set st | .lit c => .lit c
/-- `glob.translate(part, recursive=True, include_hidden=True, seps='/')` for the parts of one text (Lib/glob.py:309-331) -/
def translate : List T → List Re
  | [] => []
  | p :: r =>
    let sl := if r = [] then [] else [Re.lit 47]
    (if p = [42] then .one :: sl
     else if p = [42, 42] then (if r = [] then [.any] else if r.head? = some [42, 42] then [] else [.segs])
     else (tokens p).map reTok ++ sl) ++ translate r

/-! ### The selectors -/
/-- `_special_parts` -/
def special (p : T) : Bool := p == [] || p == [46] || p == [46, 46]
/-- `magic_check.search(part) is not None` -/
def magic (p : T) : Bool := p.any fun c => c == 42 || c == 63 || c == 91
/-- `case_sensitive`, `case_pedantic`, and whether `recursive` is not `_no_recurse_symlinks` -/
structure Opts where
  cs : Bool
  pedantic : Bool
  links : Bool
def slash (rest : List T) : T := if rest = [] then [] else [47]
/-- `while parts and magic_check.search(parts[-1]) is None: part += sep + parts.pop()` (:421-422) -/
def litLoop : T → List T → T × List T
  | part, [] => (part, [])
  | part, h :: t => if magic h then (part, h :: t) else litLoop (part ++ 47 :: h) t
/-- `while parts and parts[-1] == '**': parts.pop()` (:468-469) -/
def dropStars : List T → List T
  | [] => []
  | h :: t => if h = [42, 42] then dropStars t else h :: t
/-- `while parts and parts[-1] not in _special_parts: part += sep + parts.pop()` (:479-480), as the list of the parts taken -/
def takeParts : List T → List T × List T
  | [] => ([], [])
  | h :: t => if special h then ([], h :: t) else let x := takeParts t; (h :: x.1, x.2)
theorem litLoop_len : ∀ part rest, (litLoop part rest).2.length ≤ rest.length
  | _, [] => Nat.le_refl _
  | part, h :: t => by unfold litLoop; split; exact Nat.le_refl _; exact Nat.le_succ_of_le (litLoop_len _ t)
theorem dropStars_len : ∀ rest, (dropStars rest).length ≤ rest.length
  | [] => Nat.le_refl _
  | h :: t => by unfold dropStars; split; exact Nat.le_succ_of_le (dropStars_len t); exact Nat.le_refl _
theorem takeParts_len : ∀ rest, (takeParts rest).2.length ≤ rest.length
  | [] => Nat.le_refl _
  | h :: t => by unfold takeParts; split; exact Nat.le_refl _; exact Nat.le_succ_of_le (takeParts_len t)
/-- `for x in l: yield from f(x)`; none if the bound of the loop over the stack is too small -/
def each (f : α → Option (List T)) : List α → Option (List T)
  | [] => some []
  | a :: l => (f a).bind fun x => (each f l).map (x ++ ·)
section
variable (fs : FS)
/-- `select_recursive_step` (:495-522) on the entries: what it yields, and the paths that are pushed, the last one first -/
def stepF (links dirOnly : Bool) (ok : T → Bool) (next : T → Bool → Option (List T)) (pos : Nat) : List Ent → List T → Option (List T × List T)
  | [], stack => some ([], stack)
  | e :: es, stack =>
    let isDir := if links then e.dirF else e.dirN
    if isDir || !dirOnly then
      let p := if dirOnly then e.path ++ [47] else e.path
      let out := if ok (e.path.drop pos) then (if dirOnly then next p true else some [p]) else some []
      out.bind fun x => (stepF links dirOnly ok next pos es (if isDir then p :: stack else stack)).map fun y => (x ++ y.1, y.2)
    else stepF links dirOnly ok next pos es stack
/-- `while stack: yield from select_recursive_step(stack, match_pos)` (:492-493) -/
def stackF (links dirOnly : Bool) (ok : T → Bool) (next : T → Bool → Option (List T)) (pos : Nat) : Nat → List T → Option (List T)
  | _, [] => some []
  | 0, _ :: _ => none
  | n + 1, p :: st => match scandir fs p with
    | none => stackF links dirOnly ok next pos n st
    | some es => (stepF links dirOnly ok next pos es st).bind fun y => (stackF links dirOnly ok next pos n y.2).map (y.1 ++ ·)
/-- `selector(parts)` (:385-534) called with a path and `exists`; the first part is the one that is popped. n bounds each loop over a stack. -/
def select (o : Opts) (n : Nat) (parts : List T) (path : T) (known : Bool) : Option (List T) :=
  match parts with
  | [] => some (if known then [path] else if lexists fs path then [path] else [])
  | part :: rest =>
    if part = [42, 42] then
      let rest1 := dropStars rest
      let x := if o.links then takeParts rest1 else ([], rest1)
      have : x.2.length < rest.length + 1 := by
        have a := dropStars_len rest; have b := takeParts_len (dropStars rest)
        simp only [x, rest1]; split <;> simp <;> omega
      let ok := fun t => x.1 = [] || rmatch o.cs (translate ([42, 42] :: x.1)) t
      (if ok [] then select o n x.2 path known else some []).bind fun a =>
        (stackF fs o.links (x.2 ≠ []) ok (fun p k => select o n x.2 p k) path.length n [path]).map (a ++ ·)
    else if special part then select o n rest (path ++ (if rest ≠ [] then part ++ [47] else part)) known
    else if !o.pedantic && !magic part then
      let x := litLoop part rest
      have : x.2.length < rest.length + 1 := Nat.lt_succ_of_le (litLoop_len part rest)
      select o n x.2 (path ++ (if x.2 ≠ [] then x.1 ++ [47] else x.1)) false
    else match scandir fs path with
      | none => some []
      | some es => each (fun e => if part = [42] || rmatch o.cs (translate [part]) e.name then
          (if rest ≠ [] then (if e.dirF then select o n rest (e.path ++ [47]) true else some []) else some [e.path]) else some []) es
termination_by parts.length
end

/-! ### Path.glob -/
/-- `rel.split('/')`: comps with the empty texts left out, and `x != '.'` -/
def partsOf (pat : T) : List T := (comps pat).filter (· ≠ [46])
/-- The class of an exception, and its message -/
abbrev Exc := String × T
/-- `_parse_pattern(pattern)` of a text (Lib/pathlib/__init__.py:304-326) -/
def parsePattern (pat : T) : Except Exc (List T) :=
  if pat.head? = some 47 then .error ("NotImplementedError", cs "Non-relative patterns are unsupported")
  else
    let parts := partsOf pat
    if parts = [] then .error ("ValueError", cs "Unacceptable pattern: " ++ UnicodeObj.unicodeRepr pat)
    else if pat.getLast? = some 47 then .ok (parts ++ [[]])
    else .ok parts
/-- `_filter_trailing_slash` for one text; the anchor of a posix path is `root` -/
def cutSlash (anchor : Nat) (p : T) : T := if p.length > anchor ∧ p.getLast? = some 47 then p.dropLast else p
/-- `len(self.anchor)`: '//' is an anchor of its own -/
def anchorLen (root : T) : Nat := if root.head? = some 47 then (if (root.drop 1).head? = some 47 then 2 else 1) else 0
/-- `Path.glob(pattern, case_sensitive=, recurse_symlinks=)` of a path with the text `root`: the texts of the paths that it gives. n bounds the loops over the stacks. -/
def pathGlob (n : Nat) (fs : FS) (root pat : T) (case_ : Option Bool) (links : Bool) : Except Exc (Option (List T)) :=
  let o : Opts := match case_ with | none => ⟨true, false, links⟩ | some c => ⟨c, true, links⟩
  match parsePattern pat with
  | .error e => .error e
  | .ok parts =>
    let paths := select fs o n parts (joinPF root []) false
    let paths := paths.map fun l => if root = [46] then l.map (·.drop 2) else l
    let paths := if parts.getLast? = some [] then paths.map (·.map (·.dropLast)) else if parts.getLast? = some [42, 42] then paths.map (·.map (cutSlash (anchorLen root))) else paths
    .ok (paths.map (·.map fun p => if p = [] then [46] else p))
end PyLean.TextLibs.PlGlob
