import PyLean.TextLibs.Mb.Single
import PyLean.Binary64.Model

/-!
Model of the class `Maildir` of Lib/mailbox.py, CPython 3.15.2, lines 274-633.

A float is an exact binary64 number. Paths, keys, infos and flags are texts, and what the bodies do with them is computed. The file system, the clock, the name of the host and the methods of the message that `get_message` makes are steps.
-/

set_option linter.unusedVariables false
namespace PyLean.TextLibs.Mb.Md

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Ta
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B low self_ set_ lift)
open PyLean.TextLibs.Taf (catch_)
open PyLean.Binary64 (F64)

/-! ### Texts -/

/-- `posixpath.join(a, b)` -/
def pj (a b : T) : T := if b.head? = some 47 then b else if a = [] ∨ a.getLast? = some 47 then a ++ b else a ++ 47 :: b
/-- `posixpath.split(p)` -/
def psplit (p : T) : T × T :=
  let tail := (p.reverse.takeWhile (· ≠ 47)).reverse
  let head := p.take (p.length - tail.length)
  (if head.all (· = 47) = true then head else (head.reverse.dropWhile (· = 47)).reverse, tail)
/-- `t.split(c)` for a separator of one character -/
def parts (c : Nat) : T → List T
  | [] => [[]]
  | x :: r => if x = c then [] :: parts c r else match parts c r with | y :: l => (x :: y) :: l | [] => [[x]]
def first (c : Nat) (t : T) : T := (parts c t).headD []
def last (c : Nat) (t : T) : T := (parts c t).getLastD []
abbrev Dic := List (T × T)
def getD_ (d : Dic) (k : T) : Option T := (d.find? fun p => p.1 = k).map (·.2)
/-- `d[k] = v` -/
def put (d : Dic) (k v : T) : Dic := if d.any (fun p => p.1 = k) = true then d.map fun p => if p.1 = k then (k, v) else p else d ++ [(k, v)]
def missing (k : T) : PyExc := .named "KeyError" (Zf.str (UnicodeObj.unicodeRepr (cs "No message with key: " ++ k)))
def clashE (t : T) : PyExc := .named "ExternalClashError" (Zf.str t)

/-! ### Floats -/

def fl (n : Int) : F64 := F64.ofInt n
/-- `x % 1` -/
def mod1 (x : F64) : F64 := let m := F64.fmod x F64.one; if m.isZero = true then F64.zero false else if m.sign = true then F64.add m F64.one else m
/-- The default of `_skewfactor` -/
def tenth : F64 := F64.ofRat (1 / 10)

/-- What the bodies ask for beyond what the mailboxes in one file do -/
structure MdW (U F : Type) extends SfW U F where
  /-- `time.time()` -/
  now : M U F64
  mtime : T → M U F64
  atime : T → M U F64
  /-- `os.utime(path, (atime, mtime))` -/
  utime : T → F64 → F64 → M U Unit
  isdir : T → M U Bool
  listdir : T → M U (List T)
  /-- `os.mkdir(path, 0o700)` -/
  mkdir : T → M U Unit
  rmdir : T → M U Unit
  /-- `os.stat(path)`, whose value is not used -/
  look : T → M U Unit
  /-- `os.close(os.open(path, O_CREAT | O_WRONLY, 0o666))` -/
  osOpen : T → M U Int
  osClose : Int → M U Unit
  /-- `os.walk(path, topdown=False)` and `next` of it: `root, dirs, files` -/
  walk : T → M U Nat
  walkNext : Nat → M U (Option (T × List T × List T))
  /-- `factory(f)`, or `MaildirMessage(f)` for none: a message by its number, and its methods -/
  build : Option Nat → F → M U Nat
  setSub : Nat → T → M U Unit
  setInf : Nat → T → M U Unit
  setDat : Nat → F64 → M U Unit

/-- The attributes of a `Maildir`; `count` is the one of the class. `once` is `_onetime_keys`, none if there is no such attribute; in it none is an iterator that was not started. -/
structure Mdir where
  path : T
  factory : Option Nat
  tmp : T
  new : T
  cur : T
  toc : Dic
  mcur : F64
  mnew : F64
  read : F64
  skew : F64
  colon : Nat
  count : Int
  once : Option (Option (List T))
  deriving DecidableEq
abbrev DM (U α : Type) := M (Mdir × U) α

/-- What `add` and `[]=` get: a message, and of a `MaildirMessage` also `get_subdir()`, `get_info()` and `get_date()` -/
structure MIn where
  msg : In
  md : Option (T × T × F64)

section
variable {U F : Type} (W : MdW U F)
/-- `__init__`, :279-297; `count` is what the class has -/
def init (path : T) (factory : Option Nat) (create : Bool) (count : Int) : M U Mdir := do
  let (p, fac) ← boxInit W.box path factory
  let tmp := pj p (cs "tmp")
  let new := pj p (cs "new")
  let cur := pj p (cs "cur")
  if (← W.exists_ p) = false then
    if create = true then do W.mkdir p; W.mkdir tmp; W.mkdir new; W.mkdir cur
    else raise (noSuch p)
  return { path := p, factory := fac, tmp := tmp, new := new, cur := cur, toc := [], mcur := fl 0, mnew := fl 0, read := fl 0, skew := tenth, colon := 58, count := count, once := none }
/-- The name of the host in a file name, :550-554 -/
def hostName (h : T) : T := (h.flatMap fun c => if c = 47 then cs "\\057" else [c]).flatMap fun c => if c = 58 then cs "\\072" else [c]
def uniqOf (now : F64) (pid count : Int) (host : T) : T :=
  Zf.dec now.truncInt ++ cs ".M" ++ Zf.dec (F64.mul (mod1 now) (fl 1000000)).truncInt ++ cs "P" ++ Zf.dec pid ++ cs "Q" ++ Zf.dec count ++ cs "." ++ hostName host
/-- `_create_tmp`, :547-569 -/
def createTmp : DM U F := do
  let now ← low W.now
  let host ← low W.host
  let pid ← low W.pid
  let s ← self_
  let path := pj (pj s.path (cs "tmp")) (uniqOf now pid s.count host)
  let r ← catch_ (W.isA "FileNotFoundError") (do low (W.look path); return none) fun _ => do
    set_ fun s => { s with count := s.count + 1 }
    catch_ (W.isA "FileExistsError") (do let f ← low (createCarefully W.toLkW path); return some f) fun _ => return none
  match r with
  | some f => return f
  | none => raise (clashE (cs "Name clash prevented file creation: " ++ path))
/-- One directory of `_refresh`, :597-606 -/
def scan1 (sub dir : T) : List T → DM U Unit
  | [] => return ()
  | e :: l => do
    if e.head? = some 46 then scan1 sub dir l else do
    if (← low (W.isdir (pj dir e))) = true then scan1 sub dir l else do
    set_ fun s => { s with toc := put s.toc (first s.colon e) (pj sub e) }
    scan1 sub dir l
def scanDir (cur : Bool) : DM U Unit := do
  let s ← self_
  let dir := if cur = true then s.cur else s.new
  scan1 W (cs (if cur = true then "cur" else "new")) dir (← low (W.listdir dir))
/-- One directory of the check, :588-591; whether it is newer -/
def newer (cur : Bool) : DM U Bool := do
  let s ← self_
  let t ← low (W.mtime (if cur = true then s.cur else s.new))
  let r := F64.gt t (if cur = true then s.mcur else s.mnew)
  set_ fun s => if cur = true then { s with mcur := t } else { s with mnew := t }
  return r
def rescan : DM U Unit := do
  set_ fun s => { s with toc := [] }
  scanDir W true
  scanDir W false
  let t ← low W.now
  set_ fun s => { s with read := t }
/-- `_refresh`, :571-607 -/
def refresh : DM U Unit := do
  let t ← low W.now
  let s ← self_
  if F64.gt (F64.sub t s.read) (F64.add (fl 2) s.skew) = true then do
    let a ← newer W true
    let b ← newer W false
    if a = false ∧ b = false then return () else rescan W
  else rescan W
/-- `_lookup`, :609-620 -/
def lookup (key : T) : DM U T := do
  let s ← self_
  let r ← (match getD_ s.toc key with
    | none => return none
    | some p => catch_ (W.isA "KeyError") (do if (← low (W.exists_ (pj s.path p))) = true then return some p else return none) fun _ => return none)
  match r with
  | some p => return p
  | none => do
    refresh W
    match getD_ (← self_).toc key with
    | some p => return p
    | none => raise (missing key)
/-- `add`, :299-339 -/
def add (n : Nat) (m : MIn) : DM U T := do
  let f ← createTmp W
  catch_ (fun _ => true) (low (dumpTo W.toSfW f false n m.msg false)) fun e => do low (W.close f); low (W.remove (W.nameOf f)); raise e
  low (syncClose W.toLkW f)
  let s ← self_
  let (sub, suffix) := (match m.md with
    | some (d, i, _) => (d, if s.colon :: i = [s.colon] then [] else s.colon :: i)
    | none => (cs "new", []))
  let uniq := first s.colon (psplit (W.nameOf f)).2
  let dest := pj (pj s.path sub) (uniq ++ suffix)
  match m.md with
    | some (_, _, d) => do let a ← low (W.atime (W.nameOf f)); low (W.utime (W.nameOf f) a d)
    | none => pure ()
  catch_ (W.isA "OSError") (do
      if (← catch_ (fun e => W.isA "AttributeError" e || W.isA "PermissionError" e) (do low (W.link (W.nameOf f) dest); return true) fun _ => do low (W.rename (W.nameOf f) dest); return false) = true then low (W.remove (W.nameOf f)))
    fun e => do
      low (W.remove (W.nameOf f))
      if W.errno "EEXIST" e = true then raise (clashE (cs "Name clash with existing message: " ++ dest)) else raise e
  return uniq
/-- `remove`, :341-343; `discard`, :345-351 -/
def remove (key : T) : DM U Unit := do let p ← lookup W key; low (W.remove (pj (← self_).path p))
def discard (key : T) : DM U Unit := catch_ (fun e => W.isA "KeyError" e || W.isA "FileNotFoundError" e) (remove W key) fun _ => return ()
/-- `__setitem__`, :353-378 -/
def setitem (n : Nat) (key : T) (m : MIn) : DM U Unit := do
  let old ← lookup W key
  let temp ← add W n m
  let tsub ← lookup W temp
  let dom := if m.md.isSome = true then tsub else old
  let s ← self_
  let suffix := if s.colon ∈ dom then s.colon :: last s.colon dom else []
  discard W key
  let a := pj s.path tsub
  let b := pj (pj s.path (psplit dom).1) (key ++ suffix)
  match m.md with
    | some (_, _, d) => do let t ← low (W.atime a); low (W.utime a t d)
    | none => pure ()
  low (W.rename a b)
/-- `get_message`, :380-393 -/
def getMessage (key : T) : DM U Nat := do
  let p ← lookup W key
  let s ← self_
  let f ← low (W.openF (pj s.path p) (cs "rb"))
  let m ← finallyX (do
      let fac ← (match s.factory with | none => return none | some g => do if (← low (W.box.truth g)) = true then return some g else return none)
      low (W.build fac f)) (low (W.close f))
  let (sub, name) := psplit p
  low (W.setSub m sub)
  if s.colon ∈ name then low (W.setInf m (last s.colon name))
  let t ← low (W.mtime (pj s.path p))
  low (W.setDat m t)
  return m
/-- `get_bytes`, :395-398; `get_file`, :400-403 -/
def getBytes (key : T) : DM U B := do
  let p ← lookup W key
  let f ← low (W.openF (pj (← self_).path p) (cs "rb"))
  finallyX (do let b ← low (W.read f (-1)); return unl W.linesep b) (low (W.close f))
def getFile (key : T) : DM U (Px F) := do
  let p ← lookup W key
  let f ← low (W.openF (pj (← self_).path p) (cs "rb"))
  let t ← low (W.tell f)
  return ⟨cs "_ProxyFile", false, some f, some t, none, none⟩
/-- `get_info`, :405-410 -/
def getInfo (key : T) : DM U T := do
  let p ← lookup W key
  let c := (← self_).colon
  if c ∈ p then return last c p else return []
/-- An argument that has to be a str, or the text of the type of another one -/
abbrev Arg := T ⊕ T
/-- `set_info`, :412-425 -/
def setInfo (key : T) : Arg → DM U Unit
  | .inr ty => raise (.typeError (Zf.str (cs "info must be a string: " ++ ty)))
  | .inl i => do
    let old ← lookup W key
    let s ← self_
    let new := first s.colon old ++ if i ≠ [] then s.colon :: i else []
    if new = old then return () else do
    low (W.rename (pj s.path old) (pj s.path new))
    set_ fun s => { s with toc := put s.toc key new }
/-- `get_flags`, :427-432; `set_flags`, `add_flag`, `remove_flag`, :434-453 -/
def getFlags (key : T) : DM U T := do
  let i ← getInfo W key
  if (cs "2,").isPrefixOf i = true then return i.drop 2 else return []
def setFlags (key : T) : Arg → DM U Unit
  | .inr ty => raise (.typeError (Zf.str (cs "flags must be a string: " ++ ty)))
  | .inl f => setInfo W key (.inl (cs "2," ++ sortN (uniq f)))
def addFlag (key : T) : Arg → DM U Unit
  | .inr ty => raise (.typeError (Zf.str (cs "flag must be a string: " ++ ty)))
  | .inl f => do setFlags W key (.inl (uniq ((← getFlags W key) ++ f)))
def removeFlag (key : T) : Arg → DM U Unit
  | .inr ty => raise (.typeError (Zf.str (cs "flag must be a string: " ++ ty)))
  | .inl f => do if (← getFlags W key) ≠ [] then setFlags W key (.inl ((uniq (← getFlags W key)).filter (· ∉ f)))
/-- `iterkeys`, :455-463: all that the iterator gives -/
def there : List T → DM U (List T)
  | [] => return []
  | k :: l => do
    if (← catch_ (W.isA "KeyError") (do let _ ← lookup W k; return true) fun _ => return false) = true then return k :: (← there l) else there l
def iterkeys : DM U (List T) := do refresh W; there W ((← self_).toc.map (·.1))
def contains (key : T) : DM U Bool := do refresh W; return (getD_ (← self_).toc key).isSome
def len : DM U Nat := do refresh W; return (← self_).toc.length
/-- `flush`, `lock`, `unlock`, `close`, :475-491 -/
def noop : DM U Unit := return ()
/-- `list_folders`, :493-500 -/
def folders : List T → DM U (List T)
  | [] => return []
  | e :: l => do
    if e.length > 1 ∧ e.head? = some 46 then
      if (← low (W.isdir (pj (← self_).path e))) = true then return e.drop 1 :: (← folders l) else folders l
    else folders l
def listFolders : DM U (List T) := do folders W (← low (W.listdir (← self_).path))
/-- `get_folder`, :502-506; `add_folder`, :508-516 -/
def getFolder (name : T) : DM U Mdir := do let s ← self_; low (init W (pj s.path (46 :: name)) s.factory false s.count)
def addFolder (name : T) : DM U Mdir := do
  let s ← self_
  let path := pj s.path (46 :: name)
  let r ← low (init W path s.factory true s.count)
  if (← low (W.exists_ (pj path (cs "maildirfolder")))) = false then do let n ← low (W.osOpen (pj path (cs "maildirfolder"))); low (W.osClose n)
  return r
def notEmpty (t : T) : PyExc := .named "NotEmptyError" (Zf.str t)
/-- The two checks of `remove_folder`, :521-530 -/
def noMessage (name : T) : List T → DM U Unit
  | [] => return ()
  | e :: l => if e.length < 1 ∨ e.head? ≠ some 46 then raise (notEmpty (cs "Folder contains message(s): " ++ name)) else noMessage name l
def noDir (path name : T) : List T → DM U Unit
  | [] => return ()
  | e :: l => do
    if e ≠ cs "new" ∧ e ≠ cs "cur" ∧ e ≠ cs "tmp" then
      if (← low (W.isdir (pj path e))) = true then raise (notEmpty (cs "Folder contains subdirectory '" ++ name ++ cs "': " ++ e)) else noDir path name l
    else noDir path name l
def each (f : T → M U Unit) : List T → DM U Unit | [] => return () | e :: l => do low (f e); each f l
def walkAll (w : Nat) : Nat → DM U Unit
  | 0 => raise .modelFuel
  | n + 1 => do match ← low (W.walkNext w) with
    | none => return ()
    | some (root, dirs, files) => do
      each (fun e => W.remove (pj root e)) files
      each (fun e => W.rmdir (pj root e)) dirs
      walkAll w n
/-- `remove_folder`, :518-535 -/
def removeFolder (n : Nat) (name : T) : DM U Unit := do
  let path := pj (← self_).path (46 :: name)
  let a ← low (W.listdir (pj path (cs "new")))
  let b ← low (W.listdir (pj path (cs "cur")))
  noMessage name (a ++ b)
  noDir W path name (← low (W.listdir path))
  walkAll W (← low (W.walk path)) n
  low (W.rmdir path)
/-- `clean`, :537-543 -/
def cleanAll (now : F64) (dir : T) : List T → DM U Unit
  | [] => return ()
  | e :: l => do
    let a ← low (W.atime (pj dir e))
    if F64.gt (F64.sub now a) (fl 129600) = true then low (W.remove (pj dir e))
    cleanAll now dir l
def clean : DM U Unit := do
  let now ← low W.now
  let dir := pj (← self_).path (cs "tmp")
  cleanAll W now dir (← low (W.listdir dir))
/-- One `next(self._onetime_keys)`: the generator of `iterkeys`. After an exception it is at its end. -/
def step (l : List T) : DM U (Option T) := match l with
  | [] => do set_ (fun s => { s with once := some (some []) }); return none
  | k :: r => do
    set_ fun s => { s with once := some (some []) }
    if (← catch_ (W.isA "KeyError") (do let _ ← lookup W k; return true) fun _ => return false) = true then do set_ (fun s => { s with once := some (some r) }); return some k
    else step r
/-- `next`, :623-633, where `item` is `self[key]` -/
def next (item : T → DM U Nat) : Nat → DM U (Option Nat)
  | 0 => raise .modelFuel
  | n + 1 => do
    let s ← self_
    let l ← (match s.once with
      | some (some l) => return l
      | _ => do set_ (fun s => { s with once := some (some []) }); refresh W; return (← self_).toc.map (·.1))
    match ← step W l with
    | none => return none
    | some k => do match ← catch_ (W.isA "KeyError") (do let r ← item k; return some r) fun _ => return none with
      | some r => return some r
      | none => next item n
end
end PyLean.TextLibs.Mb.Md
