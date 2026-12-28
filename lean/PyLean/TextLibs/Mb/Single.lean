import PyLean.TextLibs.Mb.Box
import PyLean.TextLibs.Mb.ToSpec
import PyLean.TextLibs.DifflibBytes

/-!
Bodies of the mailboxes in one file, Lib/mailbox.py:636-996 and 1322-1569, CPython 3.15.2: `_singlefileMailbox`, `_mboxMMDF`, `mbox`, `MMDF` and `Babyl`. What files, `os`, the clock and the generator of `email` do are steps.
-/

set_option linter.unusedVariables false
namespace PyLean.TextLibs.Mb

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Ta
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B low self_ set_ lift)
open PyLean.TextLibs.Taf (catch_)

/-- A key: an int; None; an object that is equal to no key of a mailbox, with its text; a tuple of so many items, not 1 (`%` takes it apart); an object that cannot be hashed, with that exception -/
inductive Key | n (i : Int) | none_ | o (t : T) | tup (len : Nat) | bad (e : PyExc) (t : T) deriving DecidableEq
/-- (start, stop) -/
abbrev Ent := Int × Int
abbrev Toc := List (Key × Ent)
section
variable {β : Type}
/-- `d.get(key)`, `d[key] = v`, `del d[key]` of a dict in the order of its items -/
def lookK (l : List (Key × β)) (k : Key) : Option β := (l.find? fun p => p.1 = k).map (·.2)
def putK (l : List (Key × β)) (k : Key) (v : β) : List (Key × β) := if (lookK l k).isSome = true then l.map fun p => if p.1 = k then (k, v) else p else l ++ [(k, v)]
def delK (l : List (Key × β)) (k : Key) : List (Key × β) := l.filter fun p => p.1 ≠ k
/-- `dict(enumerate(l))` -/
def enumK (l : List β) : List (Key × β) := l.zipIdx.map fun p => (.n p.2, p.1)
end
/-- `mbox`: `mboxMessage`, `mmdf`: `MMDFMessage` -/
inductive Fac | mbox | mmdf deriving DecidableEq
/-- A mailbox in one file. `labels` is `_labels` of a Babyl, `build` is `_message_factory` of a mbox or MMDF. -/
structure Sf (F : Type) where
  path : T
  factory : Option Nat
  file : F
  toc : Option Toc
  next : Int
  pending : Bool
  sync : Bool
  locked : Bool
  length : Option Int
  labels : List (Key × List Item) := []
  build : Option Fac := none
  deriving DecidableEq
/-- A message of `email`: its number, `get_unixfrom()`, `get_from()` of an `_mboxMMDFMessage`, `get_labels()` of a BabylMessage -/
structure EmM where
  id : Nat
  unix : Option T
  from_ : Option T
  labels : Option (List Item)
  deriving DecidableEq
/-- What `add` and `[]=` get: a message of `email`, a str, bytes, a StringIO, an object with `readline`, or an object of another type with that text -/
inductive In | email (m : EmM) | str (t : T) | bytes (b : B) | sio (n : Nat) | file (n : Nat) | other (ty : T) deriving DecidableEq
def In.src : In → Src2 | .email m => .email m.id | .str t => .str t | .bytes b => .bytes b | .sio n => .sio n | .file n => .file n | .other t => .other t
structure SfW (U F : Type) extends LkW U F where
  /-- What `Mailbox.__init__` and `_dump_message` ask for; of it `write`, `linesep` and `append` are not used -/
  box : BoxW U Nat Nat
  /-- `f.seek(offset)` for none, `f.seek(offset, whence)` -/
  seek : F → Int → Option Int → M U Unit
  tell : F → M U Int
  read : F → Int → M U B
  readline : F → M U B
  write : F → B → M U Unit
  truncate : F → Int → M U Unit
  /-- `st_mode`, `st_uid`, `st_gid` -/
  stat : T → M U (Int × Int × Int)
  chmod : T → Int → M U Unit
  chown : T → Int → Int → M U Unit
  /-- `time.gmtime()`, `time.asctime(t)` -/
  gmtime : M U Nat
  asctime : Nat → M U T
  /-- `m.as_string(unixfrom=from_)`, `m.get_visible()` -/
  asStr : Nat → Bool → M U T
  visible : Nat → M U Nat
  /-- `tell()` and `seek(offset)` of an object that `add` gets -/
  tellIn : Nat → M U Int
  seekIn : Nat → Int → M U Unit
  /-- `label.encode()` of a label that is no str -/
  encodeObj : T → Nat → M U B
  /-- The order in which `list(set)` gives these items -/
  order : List Item → List Item
  linesep : B

abbrev SM (U F α : Type) := M (Sf F × U) α
/-- The methods that a class derived from `_singlefileMailbox` gives -/
structure Hooks (U F : Type) where
  gen : SM U F Unit
  install : In → SM U F Ent
  pre : F → SM U F Unit
  preMsg : F → SM U F Unit
  postMsg : F → SM U F Unit

/-- `b.replace(old, new)` for an `old` that is not empty -/
def replB (old new : B) : Nat → B → B
  | 0, b => b
  | _, [] => []
  | n + 1, c :: r => if old.isPrefixOf (c :: r) = true then new ++ replB old new n ((c :: r).drop old.length) else c :: replB old new n r
/-- `b.replace(linesep, b'\n')` -/
def unl (ls b : B) : B := replB ls [10] b.length b
def noNone (t : String) : PyExc := .typeError ("'NoneType' object " ++ t)
/-- `'...%s' % key` -/
def keyText : Key → Py T
  | .n i => .ok (Zf.dec i) | .none_ => .ok (cs "None") | .o t => .ok t | .bad _ t => .ok t
  | .tup 0 => .error (.typeError "not enough arguments for format string (got 0)") | .tup n => .error (.typeError s!"not all arguments converted during string formatting (required 1, got {n})")
def keyError (k : Key) : Py PyExc := do return .named "KeyError" (Zf.str (UnicodeObj.unicodeRepr (cs "No message with key: " ++ (← keyText k))))
/-- Of a value that may be None: `a, b = x` -/
def pairOf : Option Ent → Py Ent | some e => .ok e | none => .error (.typeError "cannot unpack non-iterable NoneType object")
/-- Keys as `<` sorts them, where None cannot be compared with an int. The message is the one for keys that go up, with None among them. -/
def insKey (i : Int) : List Int → List Int | [] => [i] | j :: l => if i ≤ j then i :: j :: l else j :: insKey i l
def ints : List Key → List Int | [] => [] | .n i :: l => i :: ints l | _ :: l => ints l
def sortKeys (l : List Key) : Py (List Key) :=
  if l.length ≤ 1 then .ok l else if .none_ ∈ l then .error (.typeError (if l.head? = some .none_ then "'<' not supported between instances of 'int' and 'NoneType'" else "'<' not supported between instances of 'NoneType' and 'int'"))
  else .ok (((ints l).foldr insKey []).map .n)

section
variable {U F : Type} (W : SfW U F)

/-! ### `_singlefileMailbox`, :636-831 -/

/-- `self._toc`, where a value of None raises `e` in what is done with it -/
def tocOr (e : PyExc) : SM U F Toc := do match (← self_).toc with | some l => return l | none => raise e
/-- `_lookup(key)`, :802-810 -/
def lookup (gen : SM U F Unit) (key : Key) : SM U F (Option Ent) := do
  if (← self_).toc = none then gen
  if key = .none_ then return none else do
  let l ← tocOr (noNone "is not subscriptable")
  match key with
  | .bad e t => if W.isA "KeyError" e = true then raise (← lift (keyError key)) else raise e
  | _ => match lookK l key with
    | some x => return some x
    | none => raise (← lift (keyError key))
/-- `NoSuchMailboxError(path)` -/
def noSuch (p : T) : PyExc := .named "NoSuchMailboxError" (Zf.str p)
/-- `__init__`, :639-660 -/
def sfInit (path : T) (factory : Option Nat) (create : Bool) : M U (Sf F) := do
  let (p, fac) ← boxInit W.box path factory
  let f ← catch_ (W.isA "OSError") (W.openF p (cs "rb+")) fun e =>
    if W.errno "ENOENT" e = true then if create = true then W.openF p (cs "wb+") else raise (noSuch p)
    else if W.errno "EACCES" e = true ∨ W.errno "EROFS" e = true then W.openF p (cs "rb") else raise e
  return { path := p, factory := fac, file := f, toc := none, next := 0, pending := false, sync := false, locked := false, length := none }
/-- `_append_message`, :812-831 -/
def appendMsg (H : Hooks U F) (m : In) : SM U F Ent := do
  low (W.seek (← self_).file 0 (some 2))
  let before ← low (W.tell (← self_).file)
  let l ← tocOr (.typeError "object of type 'NoneType' has no len()")
  if l = [] ∧ (← self_).pending = false then H.pre (← self_).file
  let r ← catch_ (fun _ => true) (do
    H.preMsg (← self_).file
    let r ← H.install m
    H.postMsg (← self_).file
    return r) fun e => do low (W.truncate (← self_).file before); raise e
  low (W.flush (← self_).file)
  let p ← low (W.tell (← self_).file)
  set_ fun s => { s with length := some p }
  return r
/-- `add`, :662-670 -/
def sfAdd (H : Hooks U F) (m : In) : SM U F Int := do
  let _ ← lookup W H.gen .none_
  let e ← appendMsg W H m
  let l ← tocOr (noNone "does not support item assignment")
  set_ fun s => { s with toc := some (putK l (.n s.next) e), next := s.next + 1, sync := true }
  return (← self_).next - 1
/-- `remove`, :672-676 -/
def sfRemove (gen : SM U F Unit) (key : Key) : SM U F Unit := do
  let _ ← lookup W gen key
  let l ← tocOr (noNone "does not support item deletion")
  if (lookK l key).isNone = true then raise (.named "KeyError" "None") else set_ fun s => { s with toc := some (delK l key), pending := true }
/-- `__setitem__`, :678-682 -/
def sfSet (H : Hooks U F) (key : Key) (m : In) : SM U F Unit := do
  let _ ← lookup W H.gen key
  let e ← appendMsg W H m
  let l ← tocOr (noNone "does not support item assignment")
  set_ fun s => { s with toc := some (putK l key e), pending := true }
/-- `iterkeys`, :684-687: all that the iterator gives if nothing changes the mailbox between two steps -/
def sfKeys (gen : SM U F Unit) : SM U F (List Key) := do
  let _ ← lookup W gen .none_
  let l ← tocOr (.named "AttributeError" "'NoneType' object has no attribute 'keys'")
  return l.map (·.1)
/-- `__contains__`, :689-692; `__len__`, :694-697 -/
def sfHas (gen : SM U F Unit) (key : Key) : SM U F Bool := do
  let _ ← lookup W gen .none_
  let l ← tocOr (.typeError "argument of type 'NoneType' is not a container or iterable")
  match key with | .bad e _ => raise e | _ => return (lookK l key).isSome
def sfLen (gen : SM U F Unit) : SM U F Nat := do
  let _ ← lookup W gen .none_
  let l ← tocOr (.typeError "object of type 'NoneType' has no len()")
  return l.length
/-- `lock`, :699-703; `unlock`, :705-709 -/
def sfLock : SM U F Unit := do
  if (← self_).locked = false then do
    low (lockFile W.toLkW (← self_).file true)
    set_ fun s => { s with locked := true }
def sfUnlock : SM U F Unit := do
  if (← self_).locked = true then do
    low (unlockFile W.toLkW (← self_).file)
    set_ fun s => { s with locked := false }
/-- :744-749: from where the file is up to `stop`, at most 4096 bytes at a time -/
def copyMsg (f g : F) (stop : Int) : Nat → M U Unit
  | 0 => raise .modelFuel
  | n + 1 => do
    let p ← W.tell f
    let b ← W.read f (min 4096 (stop - p))
    if b = [] then return () else do W.write g b; copyMsg f g stop n
/-- :739-751 -/
def copyAll (H : Hooks U F) (n : Nat) (g : F) : List Key → Toc → SM U F Toc
  | [], new => return new
  | k :: l, new => do
    let old ← tocOr (noNone "is not subscriptable")
    let e ← (match lookK old k with | some e => pure e | none => do raise (.named "KeyError" (Zf.str (← lift (keyText k)))))
    low (W.seek (← self_).file e.1 none)
    H.preMsg g
    let a ← low (W.tell g)
    low (copyMsg W (← self_).file g e.2 n)
    let b ← low (W.tell g)
    H.postMsg g
    copyAll H n g l (putK new k (a, b))
/-- The new file, :737-752; its table, and `_file_length` is its length. -/
def fillNew (H : Hooks U F) (n : Nat) (g : F) : SM U F Toc := do
  H.pre g
  let l ← tocOr (.named "AttributeError" "'NoneType' object has no attribute 'keys'")
  let new ← copyAll W H n g (← lift (sortKeys (l.map (·.1)))) []
  let p ← low (W.tell g)
  set_ fun s => { s with length := some p }
  return new
/-- :761-771: the name and the mode and the owner -/
def swapIn (g : F) (path : T) : M U Unit := do
  let i ← W.stat path
  W.chmod (W.nameOf g) i.1
  catch_ (fun e => W.isA "AttributeError" e || W.isA "OSError" e) (W.chown (W.nameOf g) i.2.1 i.2.2) fun _ => return ()
  catch_ (W.isA "FileExistsError") (W.rename (W.nameOf g) path) fun _ => do W.remove path; W.rename (W.nameOf g) path
/-- `flush`, :711-777 -/
def sfFlush (H : Hooks U F) (n : Nat) : SM U F Unit := do
  if (← self_).pending = false then do
    if (← self_).sync = true then do low (syncFlush W.toLkW (← self_).file); set_ fun s => { s with sync := false }
  else do
  if (← self_).toc = none then raise (.assertionError "")
  low (W.seek (← self_).file 0 (some 2))
  let cur ← low (W.tell (← self_).file)
  if (← self_).length ≠ some cur then
    match (← self_).length with
    | none => raise (.typeError "format argument 1: %i requires a real number, not NoneType")
    | some l => raise (clash (cs "Size of mailbox file changed (expected " ++ Zf.dec l ++ cs ", found " ++ Zf.dec cur ++ cs ")"))
  let g ← low (createTemporary W.toLkW (← self_).path)
  let new ← catch_ (fun _ => true) (fillNew W H n g) fun e => do low (W.close g); low (W.remove (W.nameOf g)); raise e
  low (syncClose W.toLkW g)
  low (W.close (← self_).file)
  low (swapIn W g (← self_).path)
  let f ← low (W.openF (← self_).path (cs "rb+"))
  set_ fun s => { s with file := f, toc := some new, pending := false, sync := false }
  if (← self_).locked = true then low (lockFile W.toLkW f false)
/-- `_pre_mailbox_hook`, `_pre_message_hook`, `_post_message_hook` of the class itself, :779-789 -/
def noHook (f : F) : SM U F Unit := return ()
/-- `close`, :791-800 -/
def sfClose (H : Hooks U F) (n : Nat) : SM U F Unit :=
  finallyX (sfFlush W H n) (finallyX (do if (← self_).locked = true then sfUnlock W) (do low (W.close (← self_).file)))

/-! ### `_mboxMMDF`, :835-899 -/

/-- `b.decode('ascii')`, `t.encode('ascii')` -/
def deAscii (b : B) : Py T := match b.findIdx? (fun c => ¬c < 128) with
  | none => .ok b
  | some k => .error (.named "UnicodeDecodeError" s!"'ascii' codec can't decode byte 0x{PyLean.TextLibs.Difflib.hexN 2 (b.getD k 0)} in position {k}: ordinal not in range(128)")
def enAscii (t : T) : Py B := match t.findIdx? (fun c => ¬c < 128) with
  | none => .ok t
  | some k =>
    .error (PyLean.TextLibs.Difflib.encodeErr (t.getD k 0) k (k + ((t.drop k).takeWhile fun c => ¬c < 128).length))
/-- `start, stop = self._lookup(key); self._file.seek(start)`: the file and the stop -/
def goTo (gen : SM U F Unit) (key : Key) : SM U F (F × Int) := do
  let e ← lift (pairOf (← lookup W gen key))
  let f := (← self_).file
  low (W.seek f e.1 none)
  return (f, e.2)
/-- `self._file.read(stop - self._file.tell())` -/
def readTo (f : F) (stop : Int) : M U B := do let p ← W.tell f; W.read f (stop - p)
/-- `get_bytes`, :856-863; `get_string`, :851-854; `get_file`, :865-871 -/
def mbBytes (gen : SM U F Unit) (key : Key) (from_ : Bool) : SM U F B := do
  let (f, stop) ← goTo W gen key
  if from_ = false then do let _ ← low (W.readline f)
  return unl W.linesep (← low (readTo W f stop))
def mbString (gen : SM U F Unit) (key : Key) (from_ : Bool) : SM U F T := do
  let b ← mbBytes W gen key from_
  low (W.asStr (← low (W.box.parse b)) from_)
def mbFile (gen : SM U F Unit) (key : Key) (from_ : Bool) : SM U F (Px F) := do
  let (f, stop) ← goTo W gen key
  if from_ = false then do let _ ← low (W.readline f)
  let p ← low (W.tell f)
  return ⟨cs "_PartialFile", true, some f, some p, some p, some stop⟩
/-- `get_message`, :840-849. The class that `_message_factory` names is that of `Mb/Msg.lean` with the kind mbox. -/
def mbMessage {D C R : Type} (V : MsgW U D C R) (gen : SM U F Unit) (key : Key) : SM U F (Option Fac × Msg D R) := do
  let (f, stop) ← goTo W gen key
  let l ← low (W.readline f)
  let l ← lift (deAscii (replB W.linesep [] l.length l))
  let b ← low (readTo W f stop)
  let m ← low (make V .mbox (.bytes (unl W.linesep b)))
  let r ← low (Wv.within { m with base := { m.base with unixfrom := some l } } (setFrom V (l.drop 5) .none_))
  return ((← self_).build, r.2)
/-- The "From " line and what is left of the message, :875-892; none if there is no line -/
def fromLine : In → Py (Option B × In)
  | .bytes b => .ok (cut b)
  | .str t => do return cut (← toBytes t)
  | .email m => match m.from_ with
    | some a => do return (some (cs "From " ++ (← enAscii a)), .email m)
    | none => match m.unix with | none => .ok (none, .email m) | some l => do return (some (← enAscii l), .email m)
  | x => .ok (none, x)
where cut (b : B) : Option B × In := if (cs "From ").isPrefixOf b = true then
    match b.findIdx? (· = 10) with | some k => (some (b.take k), .bytes (b.drop (k + 1))) | none => (some b, .bytes [])
  else (none, .bytes b)
/-- `_dump_message(message, self._file, mangle)`: the mirrored body of the class Mailbox, which writes into `f` -/
def dumpTo (f : F) (append : Bool) (n : Nat) (m : In) (mangle : Bool) : M U Unit := dump { W.box with write := W.write f, linesep := W.linesep, append := append } n m.src mangle
/-- `_install_message`, :873-899. `append` is `_append_newline`, `mangle` is `_mangle_from_`. -/
def mbInstall (append mangle : Bool) (n : Nat) (m : In) : SM U F Ent := do
  let (l, m) ← lift (fromLine m)
  let l ← (match l with | some l => pure l | none => do
    let t ← low W.gmtime
    let a ← low (W.asctime t)
    return cs "From MAILER-DAEMON " ++ (← lift (Zf.encUtf8 a)))
  let f := (← self_).file
  let start ← low (W.tell f)
  low (W.write f (l ++ W.linesep))
  low (dumpTo W f append n m mangle)
  let stop ← low (W.tell f)
  return (start, stop)

/-! ### `mbox`, :902-951, and `MMDF`, :954-996 -/

/-- `__init__` of the two: `_message_factory` is set first -/
def facInit (c : Fac) (path : T) (factory : Option Nat) (create : Bool) : M U (Sf F) := do
  let s ← sfInit W path factory create
  return { s with build := some c }
def write1 (f : F) (b : B) : SM U F Unit := low (W.write f b)
def sep : B := [1, 1, 1, 1]
/-- The loop of `mbox._generate_toc`, :925-948; `e` is `last_was_empty`. -/
def mboxScan (f : F) : Nat → List Int → List Int → Bool → M U (List Int × List Int)
  | 0, _, _, _ => raise .modelFuel
  | n + 1, a, b, e => do
    let p ← W.tell f
    let l ← W.readline f
    let stop := if e = true then p - W.linesep.length else p
    if (cs "From ").isPrefixOf l = true then mboxScan f n (a ++ [p]) (if b.length < a.length then b ++ [stop] else b) false
    else if l = [] then return (a, b ++ [stop])
    else mboxScan f n a b (l = W.linesep)
def mboxToc (n : Nat) : SM U F Unit := do
  low (W.seek (← self_).file 0 none)
  let r ← low (mboxScan W (← self_).file n [] [] false)
  set_ fun s => { s with toc := some (enumK (r.1.zip r.2)), next := (r.1.zip r.2).length }
  let p ← low (W.tell (← self_).file)
  set_ fun s => { s with length := some p }
/-- The two loops of `MMDF._generate_toc`, :974-992; `inside` is the inner one, `q` is `next_pos`. -/
def mmdfScan (f : F) : Nat → Bool → Int → List Int → List Int → M U (List Int × List Int)
  | 0, _, _, _, _ => raise .modelFuel
  | n + 1, false, q, a, b => do
    let l ← W.readline f
    let p ← W.tell f
    if (sep ++ W.linesep).isPrefixOf l = true then mmdfScan f n true p (a ++ [p]) b
    else if l = [] then return (a, b) else mmdfScan f n false p a b
  | n + 1, true, q, a, b => do
    let l ← W.readline f
    let p ← W.tell f
    if l = sep ++ W.linesep then mmdfScan f n false p a (b ++ [q - W.linesep.length])
    else if l = [] then mmdfScan f n false p a (b ++ [q]) else mmdfScan f n true p a b
/-- :993-996 -/
def setToc (t : Toc) : SM U F Unit := do
  set_ fun s => { s with toc := some t, next := t.length }
  low (W.seek (← self_).file 0 (some 2))
  let p ← low (W.tell (← self_).file)
  set_ fun s => { s with length := some p }
def mmdfToc (n : Nat) : SM U F Unit := do
  low (W.seek (← self_).file 0 none)
  let r ← low (mmdfScan W (← self_).file n false 0 [] [])
  setToc W (enumK (r.1.zip r.2))
/-- mbox: :905-909, 916-918; MMDF: :962-968 -/
def mboxHooks (n : Nat) : Hooks U F := { gen := mboxToc W n, install := mbInstall W true true n, pre := noHook, preMsg := noHook, postMsg := fun f => write1 W f W.linesep }
def mmdfHooks (n : Nat) : Hooks U F := { gen := mmdfToc W n, install := mbInstall W false true n, pre := noHook, preMsg := fun f => write1 W f (sep ++ W.linesep), postMsg := fun f => write1 W f (W.linesep ++ sep ++ W.linesep) }

/-! ### `Babyl`, :1322-1569 -/

def special : List Item := [cs "unseen", cs "deleted", cs "filed", cs "answered", cs "forwarded", cs "edited", cs "resent"].map .s
/-- A label that is a bytes object, as `_generate_toc` makes them, as an item of a list: its number tells its bytes. -/
def bytesItem (b : B) : Item := .o (cs "<class 'bytes'>") (b.foldl (fun n c => n * 257 + c + 1) 0)
/-- `b.strip()`, `b.split(b',')` -/
def space (c : Nat) : Bool := c = 32 || (9 ≤ c && c ≤ 13)
def strip (b : B) : B := ((b.dropWhile space).reverse.dropWhile space).reverse
def commas : B → List B
  | [] => [[]]
  | c :: r => if c = 44 then [] :: commas r else match commas r with | x :: l => (c :: x) :: l | [] => [[c]]
def labelsOf (l : B) : List Item := (((commas (l.drop 1)).map strip).filter (· ≠ [])).map bytesItem
/-- `__init__`, :1328-1331 -/
def babInit (path : T) (factory : Option Nat) (create : Bool) : M U (Sf F) := do return { ← sfInit W path factory create with labels := [] }
/-- `isinstance(message, BabylMessage)` and its `get_labels()` -/
def In.labels? : In → Option (List Item) | .email m => m.labels | _ => none
def keepLabels (key : Key) (m : In) : SM U F Unit := match m.labels? with | some l => set_ fun s => { s with labels := putK s.labels key l } | none => return ()
/-- `add`, `remove`, `__setitem__`, :1333-1350 -/
def babAdd (H : Hooks U F) (m : In) : SM U F Int := do let k ← sfAdd W H m; keepLabels (.n k) m; return k
def babRemove (gen : SM U F Unit) (key : Key) : SM U F Unit := do
  sfRemove W gen key
  if (lookK (← self_).labels key).isSome = true then set_ fun s => { s with labels := delK s.labels key }
def babSet (H : Hooks U F) (key : Key) (m : In) : SM U F Unit := do sfSet W H key m; keepLabels key m
def eooh : B := cs "*** EOOH ***"
/-- Lines up to one that is `last`, or to the end; what they are with line ends of email -/
def linesTo (f : F) (last : B) : Nat → B → M U B
  | 0, _ => raise .modelFuel
  | n + 1, acc => do let l ← W.readline f; if l = last ∨ l = [] then return acc else linesTo f last n (acc ++ unl W.linesep l)
/-- The headers, the visible headers and the body, :1354-1373 and :1382-1399 -/
def babRead (gen : SM U F Unit) (n : Nat) (key : Key) : SM U F (B × B × B) := do
  let (f, stop) ← goTo W gen key
  let _ ← low (W.readline f)
  let a ← low (linesTo W f (eooh ++ W.linesep) n [])
  let v ← low (linesTo W f W.linesep n [])
  let p ← low (W.tell f)
  if stop - p < 0 then raise (.assertionError "")
  let b ← low (W.read f (stop - p))
  return (a, v, unl W.linesep b)
/-- `get_bytes`, :1380-1400; `get_file`, :1402-1404: the bytes of the new BytesIO -/
def babBytes (gen : SM U F Unit) (n : Nat) (key : Key) : SM U F B := do let r ← babRead W gen n key; return r.1 ++ r.2.2
def babFile (gen : SM U F Unit) (n : Nat) (key : Key) : SM U F B := do return nl W.linesep (← babBytes W gen n key)
/-- `get_message`, :1352-1378 -/
def babMessage {D C R : Type} (V : MsgW U D C R) (gen : SM U F Unit) (n : Nat) (key : Key) : SM U F (Msg D R) := do
  let (a, v, b) ← babRead W gen n key
  let m ← low (make V .babyl (.bytes (a ++ b)))
  let r ← low (Wv.within m (setVisible V (.bytes v)))
  match lookK (← self_).labels key with
  | none => return r.2
  | some l => do let r ← low (Wv.within r.2 (setLabels (.ok l))); return r.2
/-- `get_labels`, :1406-1413 -/
def babLabels (gen : SM U F Unit) : SM U F (List Item) := do
  let _ ← lookup W gen .none_
  return W.order (((← self_).labels.flatMap (·.2)).eraseDups.filter (· ∉ special))
/-- The loop of `_generate_toc`, :1421-1438; `q` is `next_pos`. -/
def babScan (f : F) : Nat → Int → List Int → List Int → List (List Item) → M U (List Int × List Int × List (List Item))
  | 0, _, _, _, _ => raise .modelFuel
  | n + 1, q, a, b, g => do
    let l ← W.readline f
    let p ← W.tell f
    let b' := if b.length < a.length then b ++ [q - W.linesep.length] else b
    if l = 31 :: 12 :: W.linesep then do let x ← W.readline f; babScan f n p (a ++ [p]) b' (g ++ [labelsOf x])
    else if l = [31] ∨ l = 31 :: W.linesep then babScan f n p a b' g
    else if l = [] then return (a, b ++ [q - W.linesep.length], g) else babScan f n p a b g
/-- `_generate_toc`, :1415-1443 -/
def babToc (n : Nat) : SM U F Unit := do
  low (W.seek (← self_).file 0 none)
  let r ← low (babScan W (← self_).file n 0 [] [] [])
  set_ fun s => { s with labels := enumK r.2.2 }
  setToc W (enumK (r.1.zip r.2.1))
/-- `label.encode()` -/
def encodeL : Item → M U B
  | .s t => lift (Zf.encUtf8 t)
  | .o ty i => W.encodeObj ty i
def encodeAll : List Item → M U (List B) | [] => return [] | x :: l => do let b ← encodeL W x; return b :: (← encodeAll l)
/-- `_pre_mailbox_hook`, :1445-1453 -/
def babPre (gen : SM U F Unit) (f : F) : SM U F Unit := do
  let l ← babLabels W gen
  let l ← low (encodeAll W l)
  low (W.write f (cs "BABYL OPTIONS:" ++ W.linesep ++ cs "Version: 5" ++ W.linesep ++ cs "Labels:" ++ List.intercalate [44] l ++ W.linesep ++ [31]))
def eachW {α : Type} (f : α → M U Unit) : List α → M U Unit | [] => return () | x :: l => do f x; eachW f l
/-- The line of the labels, :1466-1482 -/
def babLine (f : F) : Option (List Item) → M U Unit
  | none => W.write f (cs "1,," ++ W.linesep)
  | some l => do
    W.write f (cs "1")
    eachW (fun x => do let b ← encodeL W x; W.write f (cs ", " ++ b)) (l.filter (· ∈ special))
    W.write f (cs ",,")
    eachW (fun x => do let b ← encodeL W x; W.write f (32 :: b ++ [44])) (l.filter (· ∉ special))
    W.write f W.linesep
/-- The lines of `b` up to the first empty one, or to the end, each written by itself; and what is behind them, :1488-1492. After the end an empty line is written. -/
def headLines (f : F) : Nat → B → M U B
  | 0, _ => raise .modelFuel
  | n + 1, b => do
    let l := b.takeWhile (· ≠ 10) ++ (b.dropWhile (· ≠ 10)).take 1
    W.write f (nl W.linesep l)
    if l = [10] ∨ l = [] then return b.drop l.length else headLines f n (b.drop l.length)
/-- Blocks of 4096 bytes, :1511-1515 -/
def blocks (f : F) : Nat → B → M U Unit
  | 0, _ => raise .modelFuel
  | n + 1, b => if b = [] then return () else do W.write f (nl W.linesep (b.take 4096)); blocks f n (b.drop 4096)
def lf2 (ls l : B) : B := if ends [13, 10] l = true then l.take (l.length - 2) ++ ls else if ends [13] l = true then l.take (l.length - 1) ++ ls else if ends [10] l = true then l.take (l.length - 1) ++ ls else l
/-- The headers of the object `m`, :1538-1553, twice -/
def headIn (f : F) (m : Nat) (pos : Int) : Nat → Bool → M U Unit
  | 0, _ => raise .modelFuel
  | n + 1, first => do
    let l := lf (← W.box.readline m)
    W.write f (nl W.linesep l)
    if l = [10] ∨ l = [] then if first = true then do W.write f (eooh ++ W.linesep); W.seekIn m pos; headIn f m pos n false else return ()
    else headIn f m pos n first
def restIn (f : F) (m : Nat) : Nat → M U Unit
  | 0 => raise .modelFuel
  | n + 1 => do let l ← W.box.readline m; if l = [] then return () else do W.write f (lf2 W.linesep l); restIn f m n
/-- `message.find(b'\n\n')` -/
def blank2 : B → Option Nat | [] => none | c :: r => if c = 10 ∧ r.head? = some 10 then some 0 else (blank2 r).map (· + 1)
/-- bytes, :1523-1531 -/
def babText (f : F) (b : B) : M U Unit := match blank2 b with
  | some k => do
    W.write f (nl W.linesep (b.take (k + 2)))
    W.write f (eooh ++ W.linesep)
    W.write f (nl W.linesep (b.take (k + 2)))
    W.write f (nl W.linesep (b.drop (k + 2)))
  | none => do
    W.write f (eooh ++ W.linesep ++ W.linesep)
    W.write f (nl W.linesep b)
/-- `_install_message`, :1463-1569 -/
def babInstall (n : Nat) (m : In) : SM U F Ent := do
  let f := (← self_).file
  let start ← low (W.tell f)
  low (babLine W f m.labels?)
  low (match m with
    | .email x => do
      let b ← W.box.flatten x.id false
      let r ← headLines W f n b
      W.write f (eooh ++ W.linesep)
      let r ← (if x.labels.isSome = true then do
          let v ← W.box.flatten (← W.visible x.id) false
          let _ ← headLines W f n v
          return r
        else headLines W f n b)
      blocks W f n r
    | .str t => do babText W f (← lift (toBytes t))
    | .bytes b => babText W f b
    | .sio x => do W.box.warn (cs "Use of StringIO input is deprecated, use BytesIO instead"); babText W f (← lift (toBytes (← W.box.getvalue x)))
    | .file x => do
      let x ← (do if (← W.box.has x (cs "buffer")) = true then do W.box.warn (cs "Use of text mode files is deprecated, use a binary mode file instead"); W.box.ask x (cs "buffer") else return x)
      let pos ← W.tellIn x
      headIn W f x pos n true
      restIn W f x n
    | .other ty => raise (.typeError (Zf.str (cs "Invalid message type: " ++ ty))))
  let stop ← low (W.tell f)
  return (start, stop)
/-- :1455-1461 -/
def babHooks (n : Nat) : Hooks U F := { gen := babToc W n, install := babInstall W n, pre := babPre W (babToc W n), preMsg := fun f => write1 W f (12 :: W.linesep), postMsg := fun f => write1 W f (W.linesep ++ [31]) }
end
end PyLean.TextLibs.Mb
