import PyLean.TextLibs.Tar.BackOpen
import PyLean.TextLibs.Tar.PullSpec

/-! add of a tree and extractall into an empty directory: a statement that is tested and not proved. -/

set_option linter.unusedVariables false
set_option maxRecDepth 40000
namespace PyLean.TextLibs.Taf

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Ta
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B low self_ set_ lift)

/-- A plain file (`some` with its bytes) or a directory, with mode and time -/
structure Nd where
  data : Option B
  mode : Int
  mtime : Int
  deriving DecidableEq
/-- Files by their full names, the places in those that are open, the archive with the place in it, and the time -/
structure Tw where
  nodes : List (T × Nd)
  pos : List (T × Nat) := []
  arc : B := []
  apos : Nat := 0
  now : Int := 0
  deriving DecidableEq
def tail1 (p : T) : T := (p.reverse.dropWhile (· ≠ 47)).reverse.dropLast
def join1 (p x : T) : T := if x.head? = some 47 then x else if p = [] ∨ p.getLast? = some 47 then p ++ x else p ++ 47 :: x
def noent (p : T) : PyExc := .named "FileNotFoundError" ("[Errno 2] No such file or directory: " ++ Zf.str (UnicodeObj.unicodeRepr p))
/-- The time of a directory changes when a name is made in it. -/
def touch (p : T) (s : Tw) : Tw := { s with nodes := s.nodes.map fun x => if x.1 = tail1 p then (x.1, { x.2 with mtime := s.now }) else x }
def onNode (p : T) (f : Nd → Nd) : M Tw Unit := fun s => match get s.nodes p with
  | none => (.error (noent p), s)
  | some _ => (.ok (), { s with nodes := s.nodes.map fun x => if x.1 = p then (x.1, f x.2) else x })
def node (p : T) : M Tw Nd := fun s => match get s.nodes p with | none => (.error (noent p), s) | some n => (.ok n, s)
def newNode (p : T) (n : Nd) : M Tw Unit := fun s => if (get s.nodes p).isSome = true then (.error (.named "FileExistsError" "File exists"), s) else if (get s.nodes (tail1 p)).isNone = true then (.error (noent p), s) else (.ok (), touch p { s with nodes := s.nodes ++ [(p, { n with mtime := s.now })] })
def statOf (p : T) : M Tw Stat := do
  let n ← node p
  return ⟨n.mode + (if n.data.isSome = true then 0o100000 else 0o040000), 1, 1, 1, 0, 0, ((n.data.getD []).length : Int), .int n.mtime, 0⟩
def stub {α : Type} (m : String) : M Tw α := raise (.named "NotImplementedError" m)
/-- Of this world only plain files and directories can be made. No `pwd`, no `grp`, and no geteuid, so that nobody's names are asked for and no owner is set. The mode of a new file is 0o600, and there is no umask and no check of permissions. -/
def treeW (txt : Txt) (isA : String → PyExc → Bool) : ExW Tw (Option T) Nat Unit where
  read f n s := match f with
    | none => let r := (s.arc.drop s.apos).take n.toNat; (.ok r, { s with apos := s.apos + r.length })
    | some p => let q := (get s.pos p).getD 0; let r := ((((get s.nodes p).bind (·.data)).getD []).drop q).take n.toNat; (.ok r, { s with pos := put s.pos p (q + r.length) })
  tell f s := match f with | none => (.ok s.apos, s) | some p => (.ok (((get s.pos p).getD 0 : Nat) : Int), s)
  seek f n s := match f with | none => (.ok (), { s with apos := n.toNat }) | some p => (.ok (), { s with pos := put s.pos p n.toNat })
  write f b s := match f with
    | none => (.ok (), { s with arc := s.arc.take s.apos ++ b ++ s.arc.drop (s.apos + b.length), apos := s.apos + b.length })
    | some p => let q := (get s.pos p).getD 0; onNode p (fun n => { n with data := n.data.map fun d => d.take q ++ b ++ d.drop (q + b.length), mtime := s.now }) { s with pos := put s.pos p (q + b.length) }
  close _ s := (.ok (), s)
  err _ s := (.ok (), s)
  txt := txt
  intB _ := .error (.valueError "")
  isA := isA
  normpath p s := (.ok p, s)
  dirname p s := (.ok (tail1 p), s)
  zlib s := (.ok (), s)
  paths := { sep := 47, realpath := fun _ => stub "realpath", isabs := fun _ => stub "isabs", normpath := fun _ => stub "normpath", join := fun p l => return l.foldl join1 p, dirname := fun p => return tail1 p, commonpath := fun _ _ => stub "commonpath", copy := fun _ t => return t }
  out := { encoding := stub "encoding", encode := fun _ _ _ => stub "encode", decode := fun _ _ => stub "decode", print := fun _ _ => stub "print" }
  newline := stub "print"
  localtime _ := stub "localtime"
  filemode _ := stub "filemode"
  abspath p := return p
  drive p := return p
  listdir p s := match get s.nodes p with
    | some ⟨none, _, _⟩ => (.ok (s.nodes.filterMap fun x => if x.1 ≠ p ∧ tail1 x.1 = p then some (x.1.drop (p.length + 1)) else none), s)
    | _ => (.error (noent p), s)
  openF p m := do
    if m = cs "wb" then do
      let s ← fun s => (.ok s, s)
      if (get s.nodes p).isNone = true then newNode p ⟨some [], 0o600, 0⟩ else onNode p fun n => { n with data := some [] }
    else do let _ ← node p
    fun s => (.ok (some p), { s with pos := put s.pos p 0 })
  nameOf _ := stub "name"
  fileno _ := stub "fileno"
  lstat p := statOf p
  stat p := statOf p
  fstat _ := stub "fstat"
  readlink _ := stub "readlink"
  hasPwd := false
  hasGrp := false
  hasDev := true
  pwuid _ := stub "pwuid"
  grgid _ := stub "grgid"
  major _ := stub "major"
  minor _ := stub "minor"
  call _ _ _ := low (stub "filter")
  osInfo _ := ([], none)
  reprE _ := []
  isStream _ := false
  buffered _ := stub "buffered"
  exists_ p s := (.ok (get s.nodes p).isSome, s)
  lexists p s := (.ok (get s.nodes p).isSome, s)
  isdirP p s := (.ok (match get s.nodes p with | some ⟨none, _, _⟩ => true | _ => false), s)
  realpath _ := stub "realpath"
  makedirs p := newNode p ⟨none, 0o777, 0⟩
  mkdir p m := newNode p ⟨none, m.getD 0o777, 0⟩
  unlink _ := stub "unlink"
  symlink _ _ := stub "symlink"
  link _ _ := stub "link"
  mkfifo _ := stub "mkfifo"
  mknod _ _ _ := stub "mknod"
  makedev _ _ := stub "makedev"
  truncate _ := stub "truncate"
  geteuid := stub "geteuid"
  grnam _ := stub "grnam"
  pwnam _ := stub "pwnam"
  lchown _ _ _ := stub "lchown"
  chown _ _ _ := stub "chown"
  chmod p m := onNode p fun n => { n with mode := m }
  utime p m := onNode p fun n => { n with mtime := match m with | .int k => k | _ => 0 }
  nt := false
  hasMkfifo := true
  hasMknod := true
  hasMakedev := true
  hasGeteuid := false
  hasLchown := true
  hasUtime := true
def treeArc (mode : String) (fmt : Int) (e er : T) : TF (Option T) := { cls := cs "TarFile", name := none, mode := cs mode, rawMode := cs "rb", fileobj := none, ext := true, stream := false, fmt := fmt, dereference := false, ignoreZeros := false, encoding := e, errors := er, pax := [], debug := 0, errorlevel := 1, copybufsize := none, closed := false, members := [], loaded := false, offset := 0, inodes := [], unames := [], gnames := [], first := some none, made := 0 }
/-- `add("src", "t")`, `close()`, and `extractall("dst", filter="fully_trusted")` of a new archive on the same bytes at the time `now` -/
def round (txt : Txt) (isA : String → PyExc → Bool) (fmt : Int) (e er : T) (now : Int) (n : Nat) : M Tw Unit := fun s =>
  let W := treeW txt isA
  match (do add W.toAddW none true n (cs "src") (some (cs "t")); close W.toFileW : AM Tw (Option T) Unit) (treeArc "w" fmt e er, s) with
  | (.error x, r) => (.error x, r.2)
  | (.ok _, r) => match extractall W n n (.none_ : XArg Unit) (cs "dst") none false (.text (cs "fully_trusted")) (treeArc "r" fmt e er, { r.2 with apos := 0, now := now }) with
    | (x, r) => (x, r.2)
/-- A tree: under "src", each name once, the directory of each other name is in it and is a directory; "dst" is an empty directory. -/
structure IsTree (l : List (T × Nd)) : Prop where
  once : (l.map (·.1)).Nodup
  root : ∃ n, get l (cs "src") = some n
  up : ∀ x ∈ l, x.1 = cs "src" ∨ (∃ n, get l (tail1 x.1) = some n ∧ n.data = none ∧ ∃ m : T, x.1 = tail1 x.1 ++ 47 :: m ∧ m ≠ [] ∧ 47 ∉ m ∧ m ≠ [46] ∧ m ≠ [46, 46])
  modes : ∀ x ∈ l, 0 ≤ x.2.mode ∧ x.2.mode < 4096
/-- After the round the tree is under "dst/t" too, with the same names, bytes, modes and times, and nothing else is there. Assumed: the codecs do what those of CPython do (`RealText`: among others, ASCII is encoded and decoded as itself), and what add makes of each file and directory comes back by itself with the same name, mode, size, time and type (see tar-header-back and tar-long-back). -/
def TreeBack : Prop := ∀ (txt : Txt) (isA : String → PyExc → Bool) (fmt : Int) (e er : T) (now : Int) (dn : Nd) (l : List (T × Nd)), Encodes txt → RealText txt e er → IsTree l → dn.data = none →
  (∀ x ∈ l, let t : TI Nat := { (tiInit (cs "t" ++ x.1.drop 3) : TI Nat) with mode := some (x.2.mode + if x.2.data.isSome = true then 0o100000 else 0o040000), uid := some 0, gid := some 0, size := ((x.2.data.getD []).length : Int), mtime := .int x.2.mtime, type := if x.2.data.isSome = true then [48] else [53] }
    ∃ b n, Alone txt e er fmt t (x.2.data.getD []) b n ∧ n.name = t.name ∧ n.mode = some x.2.mode ∧ n.size = t.size ∧ n.mtime = t.mtime ∧ n.type = t.type) →
  ∃ n0 : Nat, ∀ n ≥ n0, ∃ s, round txt isA fmt e er now n { nodes := l ++ [(cs "dst", dn)] } = (.ok (), s) ∧
    (∀ x ∈ l, get s.nodes x.1 = some x.2 ∧ get s.nodes (cs "dst/t" ++ x.1.drop 3) = some x.2) ∧ s.nodes.length = 2 * l.length + 1
end PyLean.TextLibs.Taf
namespace PyLean.TextLibs.Taf.Rw
open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Ta PyLean.TextLibs.Taf
/-- A tree with an empty directory, one that its owner cannot write, and files in both -/
def tr1 : List (Tb.T × Nd) := [(cs "src", ⟨none, 0o755, 5⟩), (cs "src/b", ⟨some [1, 2, 3], 0o644, 7⟩), (cs "src/d", ⟨none, 0o555, 6⟩), (cs "src/d/a", ⟨some [], 0o400, 8⟩), (cs "src/d/e", ⟨none, 0o700, 9⟩), (cs "src/a", ⟨some [9], 0o600, 1⟩)]
def treeOk (fmt : Int) (l : List (Tb.T × Nd)) : Bool := match round Pw.W2 isa fmt L1 strictT 77 14 { nodes := l ++ [(cs "dst", ⟨none, 0o755, 3⟩)] } with
  | (.ok _, s) => decide ((∀ x ∈ l, get s.nodes x.1 = some x.2 ∧ get s.nodes (cs "dst/t" ++ x.1.drop 3) = some x.2) ∧ s.nodes.length = 2 * l.length + 1)
  | (.error _, _) => false
theorem tree_case : treeOk 0 tr1 = true ∧ treeOk 1 [(cs "src", ⟨some [4, 5], 0o644, 0⟩)] = true := by decide +kernel
end PyLean.TextLibs.Taf.Rw
