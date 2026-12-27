import PyLean.TextLibs.Fs.Kernel
import PyLean.TextLibs.Sh.Copy
import PyLean.TextLibs.Sh.Tree

/-!
The steps of the bodies of Lib/shutil.py on the file system of Kernel.lean. A path is given by its components, so `os.path.join` adds one. `copy2` is one step here (`FS.cp`); a nested `copytree`, and the `rmtree` and the `copytree` of
`move`, run the bodies themselves.
-/

namespace PyLean.TextLibs.Fs

open PyLean PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (raise tryX finallyX)

inductive O where
  | none
  | bool (b : Bool)
  | int (i : Int)
  /-- A str or a bytes -/
  | str (t : List Nat)
  | path (t : Txt)
  | tup (l : List O)
  | lst (l : List O)
  | glob (s : String)
  | clo (s : String) (l : List O)
  | exc (c : String) (l : List O)
  | err (e : Errno)
  | stat (n : Node)
  /-- A DirEntry: the directory by its path or its descriptor, the name, and what `scandir` has seen -/
  | ent (d : Txt ⊕ Nat) (n : Name) (k : Node)
  /-- An open file object -/
  | file (n : Nat)
abbrev F := M FS O
/-- `os.path.join(t, n)` -/
def Txt.join (t : Txt) (n : Name) : Txt := if n = [] then { t with slash := true } else { t with comps := t.comps ++ [n], slash := false }
def asTxt : O → Txt
  | .path t => t
  | .str n => { comps := [n] }
  | .ent (.inl t) n _ => t.join n
  | .ent (.inr _) n _ => { comps := [n] }
  | _ => { comps := [] }
def asFd : O → Option Nat | .int n => some n.toNat | .file n => some n | _ => Option.none
def ofR {α : Type} (r : R α) (k : α → F O) : F O := match r with | .ok a => k a | .error e => raise (.err e)
/-- A call that changes the file system -/
def upd (f : FS → R FS) : F O := fun s => match f s with | .ok s' => (.ok .none, s') | .error e => (.error (.err e), s)
/-- A call that asks it -/
def ask {α : Type} (f : FS → R α) (g : α → O) : F O := fun s => match f s with | .ok a => (.ok (g a), s) | .error e => (.error (.err e), s)
def updG {α : Type} (f : FS → R (α × FS)) (g : α → O) : F O := fun s => match f s with | .ok (a, s') => (.ok (g a), s') | .error e => (.error (.err e), s)
def kindIs (s : FS) (at_ : Option Nat) (t : Txt) (follow : Bool) (p : Kind → Bool) : Bool := match s.stat at_ t follow with | .ok n => p n.kind | _ => false
def isDirK : Kind → Bool | .dir => true | _ => false
def isLinkK : Kind → Bool | .link _ => true | _ => false
/-- The entry's own place, for a call of its methods -/
def entAt : Txt ⊕ Nat → Name → Option Nat × Txt | .inl t, n => (Option.none, t.join n) | .inr d, n => (some d, { comps := [n] })
/-- `os.makedirs(t, exist_ok=ok)`: the directories above that are missing are made too, and stay if a later one fails. -/
def FS.makedirs (ok : Bool) : Nat → FS → Txt → R Unit × FS
  | 0, s, _ => (.error .ELOOP, s)
  | n + 1, s, t =>
    let head : Txt := { t with comps := t.comps.dropLast, slash := false }
    let above := head.comps ≠ [] ∧ kindIs s Option.none head true (fun _ => true) = false
    match (if above then FS.makedirs ok n s head else (.ok (), s)) with
    | (.error e, s) => if e = .EEXIST then make s above t else (.error e, s)
    | (.ok _, s) => make s above t
where make (s : FS) (above : Prop) [Decidable above] (t : Txt) : R Unit × FS :=
    if above ∧ t.last = some dot then (.ok (), s) else
    match s.mkdir t with
    | .ok s => (.ok (), s)
    | .error e => if ok = true ∧ kindIs s Option.none t true isDirK = true then (.ok (), s) else (.error e, s)
inductive CpErr | os (e : Errno) | same
/-- `copy2(t, u)`: a regular file, links followed; the target is made or gets new contents. -/
def FS.cp (s : FS) (t u : Txt) : Except CpErr FS :=
  let u := if kindIs s Option.none u true isDirK = true then u.join (if t.slash = true then [] else t.last.getD []) else u
  let same : Bool := match s.stat Option.none t true, s.stat Option.none u true with | .ok a, .ok b => a.ino == b.ino | _, _ => false
  if same = true then .error .same else
  match s.look Option.none t true with
  | .error e => .error (.os e)
  | .ok (_, n) =>
    if n.kind = .dir then .error (.os .EISDIR) else
    match s.locate Option.none u (!u.slash) with
    | .error e => .error (.os e)
    | .ok q =>
      if u.slash = true then .error (.os .ENOENT) else
      match s.get q with
      | Option.none => .ok ((s.add q .file).setData s.next (s.data n.ino))
      | some m => if m.kind = .dir then .error (.os .EISDIR) else .ok (s.setData m.ino (s.data n.ino))
def cpStep (t u : Txt) : F O := fun s => match s.cp t u with | .ok s' => (.ok .none, s') | .error (.os e) => (.error (.err e), s) | .error .same => (.error (.exc "SameFileError" []), s)
/-- `os.path.realpath`: as `walk`, but goes on where nothing is. A link that leads to itself is taken as it is, here after 40 links. -/
def realIn (s : FS) (deep : Option (Path → List Name → Path)) : Path → List Name → Path
  | p, [] => p
  | p, c :: r =>
    if c = dot then realIn s deep p r else
    if c = dotdot then realIn s deep p.dropLast r else
    match s.get (p ++ [c]), deep with
    | some ⟨_, .link t⟩, some f => f (if t.abs = true then [] else p) (t.comps ++ r)
    | _, _ => realIn s deep (p ++ [c]) r
def real (s : FS) : Nat → Path → List Name → Path
  | 0 => realIn s none
  | n + 1 => realIn s (some (real s n))
def FS.realpath (s : FS) (t : Txt) : R Path := do return real s 41 (← s.start Option.none t) t.comps
/-- `_destinsrc(t, u)` -/
def FS.inside (s : FS) (t u : Txt) : Bool := match s.realpath t, s.realpath u with | .ok a, .ok b => a.isPrefixOf b | _, _ => false
def above : String → String | "SameFileError" => "Error" | "Error" => "OSError" | _ => "Exception"
def isC (c d : String) : Bool := c == d || above d == c || above (above d) == c
def errName : Errno → String | .EEXIST => "FileExistsError" | .ENOENT => "FileNotFoundError" | .ENOTDIR => "NotADirectoryError" | .EISDIR => "IsADirectoryError" | _ => "OSError"
def truthy : O → Bool | .none => false | .bool b => b | .int i => i ≠ 0 | .str t => t ≠ [] | .lst l => !l.isEmpty | .tup l => !l.isEmpty | _ => true
def unl : O → List O | .lst l => l | .tup l => l | _ => []

/-- What a body calls that is not a call of the system: `cb` for the function `onexc`, `ct` for a nested `copytree`, `inner` for `_copytree`, `cpt` for the `copytree` of `move`, and `rm` for its `rmtree`. -/
structure Subs where
  cb : List O → F O := fun a => raise (a.getD 3 .none)
  ct : List O → F O := fun _ => pure .none
  inner : List O → F O := fun _ => pure .none
  cpt : List O → F O := fun _ => pure .none
  rm : List O → F O := fun _ => pure .none
/-- The calls of `rmtree` -/
def callRm (B : Subs) (n : String) (a : List O) : F O :=
  if n = "os.path.join(_, _)" then pure (.path ((asTxt (a.getD 0 .none)).join (match a.getD 1 .none with | .str n => n | _ => []))) else
  if n = "_.is_dir(follow_symlinks=_)" then pure (.bool (match a.getD 0 .none with | .ent _ _ k => isDirK k.kind | _ => false)) else
  if n = "os.unlink(_, dir_fd=_)" then upd fun s => s.unlink (asFd (a.getD 1 .none)) (asTxt (a.getD 0 .none)) else
  if n = "_(_, _, _, direntry=_, dir_fd=_)" then B.cb a else
  if n = "_(_, _, _)" then B.cb a else
  if n = "os.open(_, _, dir_fd=_)" then updG (fun s => s.openR (asFd (a.getD 2 .none)) (asTxt (a.getD 0 .none))) (fun n => .int n) else
  if n = "os.path.samestat(_, _)" then pure (.bool (match a.getD 0 .none, a.getD 1 .none with | .stat a, .stat b => a.ino == b.ino | _, _ => false)) else
  if n = "os.fstat(_)" then ask (fun s => s.fstat ((asFd (a.getD 0 .none)).getD 0)) .stat else
  if n = "os.scandir(_)" then (match a.getD 0 .none with
    | .int d => ask (fun s => s.scanfd d.toNat) fun l => .lst (l.map fun x => .ent (.inr d.toNat) x.1 x.2)
    | o => ask (fun s => s.scandir (asTxt o)) fun l => .lst (l.map fun x => .ent (.inl (asTxt o)) x.1 x.2)) else
  if n = "_.__enter__()" then pure (a.getD 0 .none) else
  if n = "list(_)" then pure (a.getD 0 .none) else
  if n = "_.__exit__()" then pure .none else
  if n = "os.lstat(_, dir_fd=_)" then ask (fun s => s.stat (asFd (a.getD 1 .none)) (asTxt (a.getD 0 .none)) false) .stat else
  if n = "_.stat(follow_symlinks=_)" then (match a.getD 0 .none with | .ent d n _ => ask (fun s => s.stat (entAt d n).1 (entAt d n).2 (truthy (a.getD 1 .none))) .stat | _ => pure .none) else
  if n = "os.close(_)" then upd fun s => s.close ((asFd (a.getD 0 .none)).getD 0) else
  if n = "os.rmdir(_, dir_fd=_)" then upd fun s => s.rmdir (asFd (a.getD 1 .none)) (asTxt (a.getD 0 .none)) else pure .none
/-- The calls of `copytree` -/
def callCp (B : Subs) (n : String) (a : List O) : F O :=
  if n = "_copytree(entries=_, src=_, dst=_, symlinks=_, ignore=_, copy_function=_, ignore_dangling_symlinks=_, dirs_exist_ok=_)" then B.inner a else
  if n = "copytree(_, _, _, _, _, _, _)" then B.ct a else
  if n = "os.makedirs(_, exist_ok=_)" then fun s => (match FS.makedirs (truthy (a.getD 1 .none)) ((asTxt (a.getD 0 .none)).comps.length + 1) s (asTxt (a.getD 0 .none)) with | (.ok _, s) => (.ok .none, s) | (.error e, s) => (.error (.err e), s)) else
  if n = "_.is_symlink()" then pure (.bool (match a.getD 0 .none with | .ent _ _ k => isLinkK k.kind | _ => false)) else
  if n = "_.is_dir()" then (match a.getD 0 .none with | .ent d n k => fun s => (.ok (.bool (isDirK k.kind || kindIs s (entAt d n).1 (entAt d n).2 true isDirK)), s) | _ => pure (.bool false)) else
  if n = "os.readlink(_)" then ask (fun s => s.readlink (asTxt (a.getD 0 .none))) .path else
  if n = "os.symlink(_, _)" then upd fun s => s.symlink (asTxt (a.getD 0 .none)) (asTxt (a.getD 1 .none)) else
  if n = "_(_, _)" then cpStep (asTxt (a.getD 1 .none)) (asTxt (a.getD 2 .none)) else
  if n = "os.path.exists(_)" then fun s => (.ok (.bool (kindIs s Option.none (asTxt (a.getD 0 .none)) true fun _ => true)), s) else
  if n = "copystat(_, _)" then ask (fun s => s.stat Option.none (asTxt (a.getD 1 .none)) true) (fun _ => .none) else
  if n = "copystat(_, _, follow_symlinks=_)" then ask (fun s => s.stat Option.none (asTxt (a.getD 1 .none)) false) (fun _ => .none) else
  if n = "_[_]" then pure (match a.getD 0 .none, a.getD 1 .none with | .tup l, .int i => l.getD i.toNat .none | _, _ => .none) else callRm B n a
/-- The calls of `move` and of the copies of one file -/
def call (B : Subs) (n : String) (a : List O) : F O :=
  if n = "os.path.isdir(_)" then fun s => (.ok (.bool (kindIs s Option.none (asTxt (a.getD 0 .none)) true isDirK)), s) else
  if n = "os.path.islink(_)" then fun s => (.ok (.bool (kindIs s Option.none (asTxt (a.getD 0 .none)) false isLinkK)), s) else
  if n = "_samefile(_, _)" then fun s => (.ok (.bool (match s.stat Option.none (asTxt (a.getD 0 .none)) true, s.stat Option.none (asTxt (a.getD 1 .none)) true with | .ok a, .ok b => a.ino == b.ino | _, _ => false)), s) else
  if n = "os.rename(_, _)" then upd fun s => s.rename (asTxt (a.getD 0 .none)) (asTxt (a.getD 1 .none)) else
  if n = "_basename(_)" then pure (.str ((asTxt (a.getD 0 .none)).last.getD [])) else
  if n = "_destinsrc(_, _)" then fun s => (.ok (.bool (s.inside (asTxt (a.getD 0 .none)) (asTxt (a.getD 1 .none)))), s) else
  if n = "_is_immutable(_)" then pure (.bool false) else
  if n = "os.access(_, _)" then pure (.bool true) else
  if n = "copytree(_, _, copy_function=_, symlinks=_)" then B.cpt a else
  if n = "rmtree(_)" then B.rm a else
  if n = "os.unlink(_)" then upd fun s => s.unlink Option.none (asTxt (a.getD 0 .none)) else
  if n = "_.fileno()" then pure (match a.getD 0 .none with | .file n => .int n | _ => .none) else
  if n = "_(_)" then (match a.getD 0 .none, a.getD 1 .none with
    | .clo "read" [.file d], .int n => fun s => updG (fun s => s.read d (if n < 0 then (match s.fd d with | some (.file i ..) => (s.data i).length | _ => 0) else n.toNat)) .str s
    | .clo "write" [.file d], .str b => updG (fun s => s.write d b) (fun n => .int n)
    | _, _ => pure .none) else callCp B n a
def num (n : String) (a : List O) : F Int :=
  if n = "os.sendfile(_, _, _, _)" then fun s => (match s.sendfile ((asFd (a.getD 0 .none)).getD 0) ((asFd (a.getD 1 .none)).getD 0) (match a.getD 2 .none with | .int i => i.toNat | _ => 0) (match a.getD 3 .none with | .int i => i.toNat | _ => 0) with
    | .ok (k, s') => (.ok (k : Int), s') | .error e => (.error (.err e), s)) else
  if n = "_determine_linux_fastcopy_blocksize(_)" then fun s => (.ok (match s.fd ((asFd (a.getD 0 .none)).getD 0) with | some (.file i ..) => max ((s.data i).length : Int) (2 ^ 23) | _ => 2 ^ 23), s) else pure 0
def fsW (B : Subs) : World FS O where
  none := .none
  bool := .bool
  int := .int
  str := .str
  tup := .tup
  lst := .lst
  glob := .glob
  clo := .clo
  exc := .exc
  isNone o := match o with | .none => true | _ => false
  isNone_none := rfl
  same a b := match a, b with | .glob a, .glob b => a == b | .int a, .int b => a == b | .bool a, .bool b => a == b | .none, .none => true | _, _ => false
  isExc c e := match e with | .err e => c == "OSError" || c == errName e | .exc d _ => isC c d | _ => false
  attr n o := match n, o with
    | "name", .ent _ n _ => pure (.str n)
    | "args", .exc _ l => pure (.tup l)
    | "read", o => pure (.clo "read" [o])
    | "write", o => pure (.clo "write" [o])
    | _, _ => pure .none
  setattr _ _ _ := pure ()
  call := call B
  num := num
  test _ _ := pure false
  callKw _ _ _ := pure .none
  truth o := pure (truthy o)
  text _ := pure []
  repr _ := pure []
  items o := pure (unl o)
  pair _ := pure (.none, .none)
  triple _ := pure (.none, .none, .none)
  next _ := pure Option.none
  out := .none

def opts (a : List O) (i : Nat) : Opts O := ⟨a.getD i .none, a.getD (i + 1) .none, a.getD (i + 2) .none, a.getD (i + 3) .none, a.getD (i + 4) .none⟩
/-- `_copytree` with the arguments of the call in `copytree`; it does not call itself but through `copytree`. -/
def innerOf (ct : List O → F O) (a : List O) : F O := copytree_ (fsW { ct }) (unl (a.getD 0 .none)) (a.getD 1 .none) (a.getD 2 .none) (opts a 3)
/-- The world of a `copytree` with at most `n` nested calls -/
def treeW : Nat → World FS O
  | 0 => fsW { inner := innerOf fun _ => pure .none }
  | n + 1 => let ct := fun a => copytree (treeW n) (a.getD 0 .none) (a.getD 1 .none) (opts a 2); fsW { ct, inner := innerOf ct }
/-- `rmtree(path, dir_fd=fd)` through `_rmtree_safe_fd`, with `cb` for `onexc` -/
def rmtreeF (cb : List O → F O) (path fd : O) : F Unit := fun s => rmtreeSafe (fsW { cb }) (3 * s.nodes.length + 9) path fd (.glob "onexc") s
/-- `shutil.copytree(src, dst, symlinks=True)` -/
def copytreeF (src dst : O) : F O := fun s => copytree (treeW s.nodes.length) src dst ⟨.bool true, .none, .glob "copy2", .bool false, .bool false⟩ s
def moveW : World FS O := fsW { cpt := fun a => copytreeF (a.getD 0 .none) (a.getD 1 .none), rm := fun a => do rmtreeF (fun a => raise (a.getD 3 .none)) (a.getD 0 .none) .none; pure .none }
def moveF (src dst : O) : F O := move moveW src dst Option.none
/-- Copies with raw file objects -/
def copyF (src dst : Nat) (length : Option O) : F Unit := fun s => copyfileobj (fsW {}) (s.fds.foldl (fun n d => match d with | some (.file i ..) => n + (s.data i).length | _ => n) 2) (.file src) (.file dst) length s
def sendF (src dst : Nat) : F Unit := fun s => sendfile (fsW {}) (s.fds.foldl (fun n d => match d with | some (.file i ..) => n + (s.data i).length | _ => n) 2) (.file src) (.file dst) s
end PyLean.TextLibs.Fs
