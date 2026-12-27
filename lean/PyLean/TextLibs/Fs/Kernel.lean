/-!
A small POSIX file system: directories, regular files with contents, symbolic links and names, a current directory, descriptors whose numbers are used again after a close, and a second file system that can be mounted at one
name of the root. A path is resolved as Linux does it (fs/namei.c): from the root, the current directory or a descriptor, name by name, with `.`, `..` and at most 40 links. difftest/textlibs_fs.py runs random sequences of
calls on this model and on the kernel.

Not in the model: hard links, permissions, times, special files, a full disk, names that are too long, links whose text ends with a slash, and processes other than this one. The number of an inode is never used again.
-/

namespace PyLean.TextLibs.Fs

abbrev Name := List Nat
/-- Where something is: the names from the root, without links, `.` and `..` -/
abbrev Path := List Name
/-- The text of a path: absolute or not, its components, with a slash at its end or not -/
structure Txt where
  abs : Bool := false
  comps : List Name
  slash : Bool := false
  deriving DecidableEq, Inhabited, Repr
inductive Kind | file | link (t : Txt) | dir deriving DecidableEq, Inhabited, Repr
structure Node where
  ino : Nat
  kind : Kind
  deriving DecidableEq, Inhabited, Repr
/-- What a descriptor is open on: a file by its inode, with the position and whether it is for writing, or a directory -/
inductive Desc | file (ino pos : Nat) (w : Bool) | dir (p : Path) (ino : Nat) deriving DecidableEq, Inhabited, Repr
inductive Errno | EEXIST | ENOENT | ENOTDIR | EISDIR | ENOTEMPTY | ELOOP | EXDEV | EINVAL | EBUSY | EBADF deriving DecidableEq, Inhabited, Repr
structure FS where
  /-- The first entry for a path counts. -/
  nodes : List (Path × Node) := [([], ⟨0, .dir⟩)]
  /-- The contents of the files, by inode -/
  data : Nat → List Nat := fun _ => []
  fds : List (Option Desc) := []
  /-- The next new inode -/
  next : Nat := 1
  cwd : Path × Nat := ([], 0)
  /-- The name in the root at which another file system is mounted -/
  mount : Option Name := none

abbrev R := Except Errno
def dot : Name := [46]
def dotdot : Name := [46, 46]
def FS.get (s : FS) (p : Path) : Option Node := s.nodes.lookup p
def FS.isDir (s : FS) (p : Path) : Bool := match s.get p with | some ⟨_, .dir⟩ => true | _ => false
def FS.fd (s : FS) (n : Nat) : Option Desc := (s.fds[n]?).join
/-- The first number that is free -/
def freeIn : List (Option Desc) → Nat | none :: _ => 0 | some _ :: r => freeIn r + 1 | [] => 0
def FS.alloc (s : FS) (d : Desc) : Nat × FS := let n := freeIn s.fds; (n, { s with fds := if n < s.fds.length then s.fds.set n (some d) else s.fds ++ [some d] })
/-- 1 in the file system that is mounted, 0 outside of it -/
def FS.dev (s : FS) (p : Path) : Nat := if s.mount.isSome = true ∧ p.head? = s.mount then 1 else 0
def FS.isMount (s : FS) (p : Path) : Bool := p == [] || (match s.mount with | some m => p == [m] | none => false)

/-! ### Resolving a path -/

/-- From the directory `p` along the names. `deep` goes on after a link. The last name need not be there, and is followed only with `follow`. -/
def walkIn (s : FS) (follow : Bool) (deep : Path → List Name → R Path) : Path → List Name → R Path
  | p, [] => .ok p
  | p, c :: r =>
    if s.isDir p = false then .error .ENOTDIR else
    if c = dot then walkIn s follow deep p r else
    if c = dotdot then walkIn s follow deep p.dropLast r else
    match s.get (p ++ [c]) with
    | none => if r = [] then .ok (p ++ [c]) else .error .ENOENT
    | some ⟨_, .link t⟩ => if r = [] ∧ follow = false then .ok (p ++ [c]) else deep (if t.abs = true then [] else p) (t.comps ++ r)
    | some _ => walkIn s follow deep (p ++ [c]) r
def walk (s : FS) (follow : Bool) : Nat → Path → List Name → R Path
  | 0 => walkIn s follow fun _ _ => .error .ELOOP
  | n + 1 => walkIn s follow (walk s follow n)
/-- Where a call starts: `none` is AT_FDCWD. -/
def FS.start (s : FS) (at_ : Option Nat) (t : Txt) : R Path :=
  if t.abs = true then .ok [] else
  match at_ with
  | none => if s.get s.cwd.1 = some ⟨s.cwd.2, .dir⟩ then .ok s.cwd.1 else .error .ENOENT
  | some n => match s.fd n with
    | none => .error .EBADF
    | some (.file ..) => .error .ENOTDIR
    | some (.dir p i) => if s.get p = some ⟨i, .dir⟩ then .ok p else .error .ENOENT
/-- The place that the text names; with `follow` the last link is followed too. -/
def FS.locate (s : FS) (at_ : Option Nat) (t : Txt) (follow : Bool) : R Path :=
  if t.abs = false ∧ t.comps = [] then .error .ENOENT else do walk s follow 40 (← s.start at_ t) t.comps
/-- What the text names, for a call that wants it to be there. A slash at the end follows, and asks for a directory. -/
def FS.look (s : FS) (at_ : Option Nat) (t : Txt) (follow : Bool) : R (Path × Node) := do
  let p ← s.locate at_ t (follow || t.slash)
  match s.get p with
  | none => .error .ENOENT
  | some n => if t.slash = true ∧ n.kind ≠ .dir then .error .ENOTDIR else .ok (p, n)

/-! ### The calls -/

def FS.stat (s : FS) (at_ : Option Nat) (t : Txt) (follow : Bool) : R Node := do return (← s.look at_ t follow).2
def FS.fstat (s : FS) (n : Nat) : R Node :=
  match s.fd n with
  | none => .error .EBADF
  | some (.file i ..) => .ok ⟨i, .file⟩
  | some (.dir _ i) => .ok ⟨i, .dir⟩
def FS.readlink (s : FS) (t : Txt) : R Txt := do
  match (← s.look none t false).2.kind with
  | .link x => .ok x
  | _ => .error .EINVAL
/-- The names in a directory, with what they are -/
def FS.kids (s : FS) (p : Path) : List (Name × Node) := s.nodes.filterMap fun x => if x.1 ≠ [] ∧ x.1.dropLast = p then (x.1.getLast?).map fun n => (n, x.2) else none
def FS.scandir (s : FS) (t : Txt) : R (List (Name × Node)) := do
  let (p, n) ← s.look none t true
  if n.kind = .dir then .ok (s.kids p) else .error .ENOTDIR
def FS.scanfd (s : FS) (n : Nat) : R (List (Name × Node)) :=
  match s.fd n with
  | none => .error .EBADF
  | some (.file ..) => .error .ENOTDIR
  | some (.dir p i) => if s.get p = some ⟨i, .dir⟩ then .ok (s.kids p) else .ok []
def FS.add (s : FS) (p : Path) (k : Kind) : FS := { s with nodes := s.nodes ++ [(p, ⟨s.next, k⟩)], next := s.next + 1 }
def FS.erase (s : FS) (p : Path) : FS := { s with nodes := s.nodes.filter fun x => x.1 ≠ p }
/-- `.`, `..` or no name at the end of the text -/
def Txt.last (t : Txt) : Option Name := t.comps.getLast?
def Txt.special (t : Txt) : Bool := t.last == none || t.last == some dot || t.last == some dotdot
def FS.mkdir (s : FS) (t : Txt) : R FS := do
  let p ← s.locate none t false
  if t.special = true ∨ (s.get p).isSome = true then .error .EEXIST else .ok (s.add p .dir)
def FS.symlink (s : FS) (to t : Txt) : R FS := do
  if to.abs = false ∧ to.comps = [] then .error .ENOENT else
  let p ← s.locate none t false
  if t.special = true ∨ (s.get p).isSome = true then .error .EEXIST else
  if t.slash = true then .error .ENOENT else .ok (s.add p (.link to))
def FS.unlink (s : FS) (at_ : Option Nat) (t : Txt) : R FS := do
  let p ← s.locate at_ t false
  if t.special = true then .error .EISDIR else
  match s.get p with
  | none => .error .ENOENT
  | some ⟨_, .dir⟩ => .error .EISDIR
  | some _ => if t.slash = true then .error .ENOTDIR else .ok (s.erase p)
def FS.rmdirAt (s : FS) (at_ : Option Nat) (t : Txt) : R FS := do
  let p ← s.locate at_ t false
  if t.last = some dot then .error .EINVAL else
  if t.last = some dotdot then .error .ENOTEMPTY else
  if t.last = none then .error .EBUSY else
  match s.get p with
  | none => .error .ENOENT
  | some ⟨_, .dir⟩ => if s.isMount p = true then .error .EBUSY else if s.kids p ≠ [] then .error .ENOTEMPTY else .ok (s.erase p)
  | some _ => .error .ENOTDIR
/-- `.` and `..` at the end are refused before they are looked up, so also in a directory that is gone. -/
def FS.rmdir (s : FS) (at_ : Option Nat) (t : Txt) : R FS :=
  match s.rmdirAt at_ t with
  | .ok s => .ok s
  | .error e => .error (if e = .ENOENT ∧ t.abs = false ∧ t.comps = [dotdot] then .ENOTEMPTY else if e = .ENOENT ∧ t.abs = false ∧ t.comps = [dot] then .EINVAL else e)
/-- `q` after what is at `a` has gone to `b` -/
def reroot (a b q : Path) : Path := if a.isPrefixOf q = true then b ++ q.drop a.length else q
def FS.rename (s : FS) (t u : Txt) : R FS := do
  let a ← s.locate none t false
  let b ← s.locate none u false
  if s.dev a.dropLast ≠ s.dev b.dropLast then .error .EXDEV else
  if t.special = true ∨ u.special = true then .error .EBUSY else
  match s.get a with
  | none => .error .ENOENT
  | some n =>
    if a ≠ b ∧ a.isPrefixOf b = true then .error .EINVAL else
    if a ≠ b ∧ b.isPrefixOf a = true then .error .ENOTEMPTY else
    if n.kind ≠ .dir ∧ (t.slash = true ∨ u.slash = true) then .error .ENOTDIR else
    if a = b then .ok s else
    let go : R FS := .ok { s with
      nodes := (s.nodes.filter fun x => x.1 ≠ b).map fun x => (reroot a b x.1, x.2)
      fds := s.fds.map (Option.map fun | .dir p i => .dir (reroot a b p) i | d => d)
      cwd := (reroot a b s.cwd.1, s.cwd.2) }
    match s.get b with
    | none => if s.isMount a = true then .error .EBUSY else go
    | some m =>
      if n.kind = .dir ∧ m.kind ≠ .dir then .error .ENOTDIR else
      if n.kind ≠ .dir ∧ m.kind = .dir then .error .EISDIR else
      if s.isMount a = true ∨ s.isMount b = true then .error .EBUSY else
      if m.kind = .dir ∧ s.kids b ≠ [] then .error .ENOTEMPTY else go
/-- `os.open(t, O_RDONLY, dir_fd=at_)` -/
def FS.openR (s : FS) (at_ : Option Nat) (t : Txt) : R (Nat × FS) := do
  let (p, n) ← s.look at_ t true
  return s.alloc (match n.kind with | .dir => .dir p n.ino | _ => .file n.ino 0 false)
def FS.setData (s : FS) (i : Nat) (d : List Nat) : FS := { s with data := fun j => if j = i then d else s.data j }
/-- `os.open(t, O_WRONLY | O_CREAT | O_TRUNC)` -/
def FS.openW (s : FS) (t : Txt) : R (Nat × FS) := do
  let p ← s.locate none t (!(t.special || t.slash))
  if t.special = true ∨ t.slash = true then .error .EISDIR else
  match s.get p with
  | none => .ok (((s.add p .file).setData s.next []).alloc (.file s.next 0 true))
  | some ⟨i, .file⟩ => .ok ((s.setData i []).alloc (.file i 0 true))
  | some ⟨_, .dir⟩ => .error .EISDIR
  | some ⟨_, .link _⟩ => .error .ELOOP
def FS.close (s : FS) (n : Nat) : R FS := match s.fd n with | none => .error .EBADF | some _ => .ok { s with fds := s.fds.set n none }
/-- At most `n` bytes from the position -/
def FS.read (s : FS) (d n : Nat) : R (List Nat × FS) :=
  match s.fd d with
  | some (.file i pos false) => let b := ((s.data i).drop pos).take n; .ok (b, { s with fds := s.fds.set d (some (.file i (pos + b.length) false)) })
  | some (.dir ..) => .error .EISDIR
  | _ => .error .EBADF
/-- `old` with `b` at the position; what is between the end and the position is 0. -/
def splice (old : List Nat) (pos : Nat) (b : List Nat) : List Nat := if b = [] then old else old.take pos ++ List.replicate (pos - old.length) 0 ++ b ++ old.drop (pos + b.length)
def FS.write (s : FS) (d : Nat) (b : List Nat) : R (Nat × FS) :=
  match s.fd d with
  | some (.file i pos true) => .ok (b.length, { s.setData i (splice (s.data i) pos b) with fds := s.fds.set d (some (.file i (pos + b.length) true)) })
  | _ => .error .EBADF
/-- `os.sendfile(out, in, offset, count)`: the position of `in` stays. -/
def FS.sendfile (s : FS) (out in_ off count : Nat) : R (Nat × FS) :=
  match s.fd out, s.fd in_ with
  | some (.file _ _ true), some (.file i _ false) => s.write out (((s.data i).drop off).take (min count 2147479552))
  | some (.file _ _ true), some (.dir ..) => if count = 0 then .ok (0, s) else .error .EINVAL
  | _, _ => .error .EBADF
end PyLean.TextLibs.Fs
