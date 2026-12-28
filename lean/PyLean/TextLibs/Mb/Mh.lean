import PyLean.TextLibs.Mb.Maildir
import PyLean.CoreLibs.HttpMod.Base

/-!
Model of the class `MH` of Lib/mailbox.py, CPython 3.15.2, lines 999-1319.

Keys are ints. Paths, the names of files, the text of `.mh_sequences` and the sequences are values, and what the bodies do with them is computed. The file system, an open file and the methods of the message that `get_message` makes are steps.
-/

set_option linter.unusedVariables false
namespace PyLean.TextLibs.Mb.Mh

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Ta hiding isWs
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B low self_ set_ lift)
open PyLean.TextLibs.Taf (catch_)
open PyLean.TextLibs.Mb.Md (pj parts)
open PyLean.CoreLibs.HttpMod (isWs intOfStr)

/-! ### Texts and numbers -/

/-- `t.split()` -/
def wds : T → List T
  | [] => []
  | c :: r => if isWs c = true then wds r else match r, wds r with
    | d :: _, w :: l => if isWs d = true then [c] :: w :: l else (c :: w) :: l
    | _, l => [c] :: l
/-- `t.isdigit()`, `int(t)` with none for a ValueError, `str(k)` -/
def isdig (t : T) : Bool := UnicodeObj.unicodeIsDigit t
def int_ (t : T) : Option Int := intOfStr t
def str (k : Int) : T := Zf.dec k
def rstrip (t : T) : T := (t.reverse.dropWhile isWs).reverse
/-- `sorted(l)`, `sorted(set(l))` -/
def sortI (l : List Int) : List Int := l.foldr insKey []
def sortS (l : List Int) : List Int := sortI l.eraseDups
def range (a b : Int) : List Int := (List.range (b - a).toNat).map fun i : Nat => a + (i : Int)
def badInt (t : T) : PyExc := .valueError (Zf.str (cs "invalid literal for int() with base 10: " ++ (UnicodeObj.unicodeRepr t).take 200))

/-- What the bodies ask for beyond what `Maildir` does -/
structure MhW (U F : Type) extends Md.MdW U F where
  /-- `os.open(path, O_CREAT | O_EXCL | O_WRONLY, 0o600)`, `os.open(path, O_WRONLY | O_TRUNC)` -/
  osNew : T → M U Int
  osTrunc : T → M U Int
  /-- `open(path, mode, encoding='ASCII')`, the next line of such a file, `write` of it -/
  openT : T → T → M U F
  nextLine : F → M U (Option T)
  writeT : F → T → M U Unit
  /-- `MHMessage(f)`, a message by its number, and `add_sequence` of it -/
  buildM : F → M U Nat
  addSeq : Nat → T → M U Unit

/-- The attributes of an `MH`; none if there is no `_file`, no `_next_key` -/
structure Mbx (F : Type) where
  path : T
  factory : Option Nat
  locked : Bool
  file : Option F
  nextKey : Option Int
  deriving DecidableEq
abbrev HM (U F α : Type) := M (Mbx F × U) α
/-- A dict from the names to the keys -/
abbrev Sq := List (T × List Int)
def putS (d : Sq) (k : T) (v : List Int) : Sq := if d.any (fun p => p.1 = k) = true then d.map fun p => if p.1 = k then (k, v) else p else d ++ [(k, v)]
/-- What `add` and `[]=` get: a message, and of an `MHMessage` also `get_sequences()` -/
structure HIn where
  msg : In
  seqs : Option (List T)
def missing (k : Int) : PyExc := Md.missing (str k)
def formatE (line : T) : PyExc := .named "FormatError" (Zf.str (cs "Invalid sequence specification: " ++ rstrip line))
def noFile : PyExc := .named "AttributeError" "'MH' object has no attribute '_file'"

/-! ### The lines of .mh_sequences -/

/-- One part of a line, :1238-1242; none for a ValueError -/
def spec (w : T) : Option (List Int) := if isdig w = true then (int_ w).map fun k => [k] else match parts 45 w with
  | [a, b] => do let a ← int_ a; let b ← int_ b; return range a (b + 1)
  | _ => none
def specs : List T → Option (List Int)
  | [] => some []
  | w :: l => do let a ← spec w; let b ← specs l; return a ++ b
/-- A line, :1235-1244: the name and its keys that are messages; none for a ValueError -/
def parse (all : List Int) (line : T) : Option (T × List Int) := match parts 58 line with
  | [name, contents] => do let l ← specs (wds contents); return (name, (sortS l).filter (· ∈ all))
  | _ => none
/-- :1243-1246 -/
def enter (d : Sq) (name : T) (l : List Int) : Sq := if l.length = 0 then (putS d name l).filter fun p => p.1 ≠ name else putS d name l

section
variable {U F : Type} (W : MhW U F)
/-- `__init__`, :1002-1012 -/
def init (path : T) (factory : Option Nat) (create : Bool) : M U (Mbx F) := do
  let (p, fac) ← boxInit W.box path factory
  if (← W.exists_ p) = false then
    if create = true then do W.mkdir p; let n ← W.osNew (pj p (cs ".mh_sequences")); W.osClose n
    else raise (noSuch p)
  return { path := p, factory := fac, locked := false, file := none, nextKey := none }
/-- `iterkeys`, :1143-1146 -/
def ints : List T → Py (List Int)
  | [] => .ok []
  | e :: l => if isdig e = true then (match int_ e with | some k => do let r ← ints l; return k :: r | none => .error (badInt e)) else ints l
def iterkeys : HM U F (List Int) := do let l ← low (W.listdir (← self_).path); let l ← lift (ints l); return sortI l
def contains (key : Int) : HM U F Bool := do low (W.exists_ (pj (← self_).path (str key)))
def len : HM U F Nat := do return (← iterkeys W).length
/-- `_open_mh_sequences_file`, :1156-1168 -/
def openSeq (text : Bool) : Nat → HM U F F
  | 0 => raise .modelFuel
  | n + 1 => do
    let path := pj (← self_).path (cs ".mh_sequences")
    let op := fun (m : T) => if text = true then W.openT path m else W.openF path (m ++ cs "b")
    match ← catch_ (W.isA "FileNotFoundError") (do let f ← low (op (cs "r+")); return some f) fun _ => return none with
    | some f => return f
    | none => match ← catch_ (W.isA "FileExistsError") (do let f ← low (op (cs "x+")); return some f) fun _ => return none with
      | some f => return f
      | none => openSeq text n
/-- `lock`, :1170-1175; `unlock`, :1177-1183; `close`, :1189-1192; `flush`, :1185-1187 -/
def lock (n : Nat) : HM U F Unit := do
  if (← self_).locked = false then
    let f ← openSeq W false n
    set_ fun s => { s with file := some f }
    low (lockFile W.toLkW f true)
    set_ fun s => { s with locked := true }
def unlock : HM U F Unit := do
  let s ← self_
  if s.locked = true then match s.file with
    | none => raise noFile
    | some f => do
      low (unlockFile W.toLkW f)
      low (syncClose W.toLkW f)
      set_ fun s => { s with file := none }
      set_ fun s => { s with locked := false }
def close : HM U F Unit := do if (← self_).locked = true then unlock W
def flush : HM U F Unit := return ()
/-- `get_sequences`, :1224-1250 -/
def seqLines (all : List Int) (f : F) : Nat → Sq → HM U F Sq
  | 0, _ => raise .modelFuel
  | n + 1, d => do match ← low (W.nextLine f) with
    | none => return d
    | some line => match parse all line with
      | some (name, l) => seqLines all f n (enter d name l)
      | none => raise (formatE line)
def getSequences (n : Nat) : HM U F Sq := do
  match ← catch_ (W.isA "FileNotFoundError") (do let f ← low (W.openT (pj (← self_).path (cs ".mh_sequences")) (cs "r")); return some f) fun _ => return none with
  | none => return []
  | some f => finallyX (do let all ← iterkeys W; seqLines W all f n []) (low (W.close f))
/-- `set_sequences`, :1252-1279 -/
def seqKeys (f : F) : List Int → Option Int → Bool → HM U F Unit
  | [], prev, comp => low (W.writeT f (if comp = true then str (prev.getD 0) ++ [10] else [10]))
  | key :: l, prev, comp => do
    if some (key - 1) = prev then do
      if comp = false then low (W.writeT f (cs "-"))
      seqKeys f l (some key) true
    else if comp = true then do low (W.writeT f (str (prev.getD 0) ++ cs " " ++ str key)); seqKeys f l (some key) false
    else do low (W.writeT f (cs " " ++ str key)); seqKeys f l (some key) false
def seqAll (f : F) : Sq → HM U F Unit
  | [] => return ()
  | (name, keys) :: r => do
    if keys.length = 0 then seqAll f r else do
    low (W.writeT f (name ++ [58]))
    seqKeys W f (sortS keys) none false
    seqAll f r
def setSequences (n : Nat) (d : Sq) : HM U F Unit := do
  let f ← openSeq W true n
  finallyX (do let k ← low (W.osTrunc (W.nameOf f)); low (W.osClose k); seqAll W f d) (low (syncClose W.toLkW f))
/-- `_dump_sequences`, :1307-1319 -/
def merged (pending : List T) (key : Int) (d : Sq) : Sq :=
  let d := d.map fun p => if p.1 ∈ pending then (p.1, p.2 ++ [key]) else if key ∈ p.2 then (p.1, p.2.erase key) else p
  pending.foldl (fun d s => if d.any (fun p => p.1 = s) = true then d else putS d s [key]) d
def dumpSequences (n : Nat) (pending : List T) (key : Int) : HM U F Unit := do setSequences W n (merged pending key (← getSequences W n))
/-- `open(path, mode)`, where ENOENT is a KeyError, :1051-1057 -/
def openKey (key : Int) (mode : T) : HM U F F := do
  let path := pj (← self_).path (str key)
  catch_ (W.isA "OSError") (low (W.openF path mode)) fun e => if W.errno "ENOENT" e = true then raise (missing key) else raise e
/-- `if self._locked: _lock_file(f)`, `try: ... finally: if self._locked: _unlock_file(f)` -/
def locked_ {α : Type} (f : F) (body : HM U F α) : HM U F α := do
  if (← self_).locked = true then low (lockFile W.toLkW f true)
  finallyX body (do if (← self_).locked = true then low (unlockFile W.toLkW f))
/-- `add`, :1014-1046. The Bool of the state is `closed`. -/
def addBody (n : Nat) (f : F) (path : T) (m : HIn) (key : Int) : M (Bool × (Mbx F × U)) Unit := do
  let lk := do let s : Mbx F ← low self_; return s.locked
  finallyX (do
    if (← lk) = true then low (low (lockFile W.toLkW f true))
    finallyX (do
        catch_ (fun _ => true) (low (low (dumpTo W.toSfW f false n m.msg false))) fun e => do
          if (← lk) = true then low (low (unlockFile W.toLkW f))
          low (low (syncClose W.toLkW f))
          set_ fun _ => true
          low (low (W.remove path))
          raise e
        match m.seqs with
        | some p => low (dumpSequences W n p key)
        | none => pure ())
      (do if (← lk) = true then low (low (unlockFile W.toLkW f))))
    (do if (← self_) = false then low (low (syncClose W.toLkW f)))
def fresh {S : Type} (m : M (Bool × S) Unit) (key : Int) : M S Int := fun s => let r := m (false, s); (match r.1 with | .ok _ => .ok key | .error e => .error e, r.2.2)
def addAs (n : Nat) (m : HIn) (key : Int) : HM U F Int := do
  let s ← self_
  let f ← low (createCarefully W.toLkW (pj s.path (str key)))
  fresh (addBody W n f (pj s.path (str key)) m key) key
def add (n : Nat) (m : HIn) : HM U F Int := do
  let keys ← iterkeys W
  addAs W n m (keys.max?.elim 1 (· + 1))
/-- `remove`, :1048-1060 -/
def remove (key : Int) : HM U F Unit := do
  let f ← openKey W key (cs "rb+")
  low (W.close f)
  low (W.remove (pj (← self_).path (str key)))
/-- `__setitem__`, :1062-1084 -/
def setitem (n : Nat) (key : Int) (m : HIn) : HM U F Unit := do
  let f ← openKey W key (cs "rb+")
  finallyX (locked_ W f (do
      let k ← low (W.osTrunc (pj (← self_).path (str key)))
      low (W.osClose k)
      low (dumpTo W.toSfW f false n m.msg false)
      match m.seqs with
      | some p => dumpSequences W n p key
      | none => pure ()))
    (low (syncClose W.toLkW f))
/-- `get_message`, :1086-1109; `get_bytes`, :1111-1130; `get_file`, :1132-1141 -/
def openRead (key : Int) : HM U F F := do openKey W key (if (← self_).locked = true then cs "rb+" else cs "rb")
def addSeqs (m : Nat) (key : Int) : Sq → HM U F Unit
  | [] => return ()
  | (name, l) :: r => do
    if key ∈ l then low (W.addSeq m name)
    addSeqs m key r
def getMessage (n : Nat) (key : Int) : HM U F Nat := do
  let f ← openRead W key
  let m ← finallyX (locked_ W f (low (W.buildM f))) (low (W.close f))
  addSeqs W m key (← getSequences W n)
  return m
def getBytes (key : Int) : HM U F B := do
  let f ← openRead W key
  finallyX (locked_ W f (do let b ← low (W.read f (-1)); return unl W.linesep b)) (low (W.close f))
def getFile (key : Int) : HM U F (Px F) := do
  let f ← openKey W key (cs "rb")
  let t ← low (W.tell f)
  return ⟨cs "_ProxyFile", false, some f, some t, none, none⟩
/-- `list_folders`, :1194-1200 -/
def folders : List T → HM U F (List T)
  | [] => return []
  | e :: l => do if (← low (W.isdir (pj (← self_).path e))) = true then return e :: (← folders l) else folders l
def listFolders : HM U F (List T) := do folders W (← low (W.listdir (← self_).path))
/-- `get_folder`, :1202-1205; `add_folder`, :1207-1210; `remove_folder`, :1212-1222 -/
def getFolder (name : T) : HM U F (Mbx F) := do let s ← self_; low (init W (pj s.path name) s.factory false)
def addFolder (name : T) : HM U F (Mbx F) := do let s ← self_; low (init W (pj s.path name) s.factory true)
def removeFolder (name : T) : HM U F Unit := do
  let s ← self_
  let path := pj s.path name
  let l ← low (W.listdir path)
  if l = [cs ".mh_sequences"] then low (W.remove (pj path (cs ".mh_sequences")))
  else if l = [] then pure ()
  else raise (.named "NotEmptyError" (Zf.str (cs "Folder not empty: " ++ s.path)))
  low (W.rmdir path)
/-- `pack`, :1281-1305: the changes, and the last number -/
def moves : List Int → Int → HM U F (List (Int × Int) × Int)
  | [], prev => return ([], prev)
  | key :: l, prev => do
    if key - 1 ≠ prev then do
      let s ← self_
      let a := pj s.path (str key)
      let b := pj s.path (str (prev + 1))
      if (← catch_ (fun e => W.isA "AttributeError" e || W.isA "PermissionError" e) (do low (W.link a b); return true) fun _ => do low (W.rename a b); return false) = true then low (W.unlink a)
      let (c, p) ← moves l (prev + 1)
      return ((key, prev + 1) :: c, p)
    else moves l (prev + 1)
/-- `if old in key_list: key_list[key_list.index(old)] = new` -/
def renum (l : List Int) (c : Int × Int) : List Int := match l with
  | [] => []
  | k :: r => if k = c.1 then c.2 :: r else k :: renum r c
def pack (n : Nat) : HM U F Unit := do
  let d ← getSequences W n
  let (changes, prev) ← moves W (← iterkeys W) 0
  set_ fun s => { s with nextKey := some (prev + 1) }
  if changes.length = 0 then return () else
    setSequences W n (d.map fun p => (p.1, changes.foldl renum p.2))
end
end PyLean.TextLibs.Mb.Mh
