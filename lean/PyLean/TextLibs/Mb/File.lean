import PyLean.TextLibs.Tar.Base

/-!
Bodies of Lib/mailbox.py:2006-2209, CPython 3.15.2: `_ProxyFile`, `_PartialFile` and the functions that lock, make and close files. What a file, `os`, `fcntl`, the clock and `socket` do are steps.
-/

set_option linter.unusedVariables false
namespace PyLean.TextLibs.Mb

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Ta
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B low self_ set_ lift)
open PyLean.TextLibs.Taf (catch_ noAttr)

/-! ### `_ProxyFile` and `_PartialFile` -/

/-- An object of one of the two classes (or of a class derived from one of them that changes no method): `file` is none after `del self._file`. -/
structure Px (F : Type) where
  cls : T
  part : Bool
  file : Option F
  pos : Option Int
  start : Option Int
  stop : Option Int
  deriving DecidableEq
inductive Rd | read | read1 | readline deriving DecidableEq
structure PxW (U F O : Type) where
  tell : F → M U Int
  /-- `f.seek(offset)` (none) and `f.seek(offset, whence)`; the offset may be None -/
  seek : F → Option Int → Option Int → M U Unit
  /-- The method, looked up as an attribute; and a call of it -/
  look : Rd → F → M U Unit
  read : Rd → F → Int → M U B
  /-- `hasattr(f, name)` for close and closed -/
  has : String → F → M U Bool
  close : F → M U Unit
  /-- `f.readable()`, `f.writable()`, `f.seekable()`, `f.flush()` and the attribute `f.closed`: any object -/
  ask : String → F → M U O
section
variable {U F O : Type} (W : PxW U F O)
abbrev PM (U F α : Type) := M (Px F × U) α

def kindN : Option Int → String | none => "NoneType" | some _ => "int"
/-- `a - b` of what may be None -/
def subI : Option Int → Option Int → Py Int
  | some a, some b => .ok (a - b)
  | a, b => .error (.typeError s!"unsupported operand type(s) for -: '{kindN a}' and '{kindN b}'")
/-- `self._file` -/
def fileOf : PM U F F := do
  let s ← self_
  match s.file with | some f => return f | none => raise (noAttr s.cls "_file")
/-- `_ProxyFile.__init__`, :2009-2015; `_PartialFile.__init__`, :2105-2109 -/
def proxyInit (cls : T) (f : F) (pos : Option Int) : M U (Px F) := do
  let p ← (match pos with | none => W.tell f | some p => pure p)
  return ⟨cls, false, some f, some p, none, none⟩
def partialInit (cls : T) (f : F) (start stop : Option Int) : M U (Px F) := do
  let p ← proxyInit W cls f start
  return { p with part := true, start := start, stop := stop }
/-- `_ProxyFile._read(self, size, read_method)`, :2065-2072 -/
def proxyRead (size : Option Int) (r : F → Int → M U B) : PM U F B := do
  let n := size.getD (-1)
  let f ← fileOf
  low (W.seek f (← self_).pos none)
  let b ← low (r f n)
  let p ← low (W.tell f)
  set_ fun s => { s with pos := some p }
  return b
/-- `_PartialFile._read`, :2125-2132 -/
def partialRead (size : Option Int) (r : F → Int → M U B) : PM U F B := do
  let s ← self_
  let left ← lift (subI s.stop s.pos)
  if left ≤ 0 then return [] else
  proxyRead W (match size with | none => some left | some n => if n < 0 ∨ n > left then some left else some n) r
/-- `read`, `read1`, `readline`, :2017-2027: the method of the file, then `self._read` -/
def readBy (k : Rd) (size : Option Int) : PM U F B := do
  let f ← fileOf
  low (W.look k f)
  if (← self_).part = true then partialRead W size (fun _ => W.read k f) else proxyRead W size fun _ => W.read k f
/-- One step of `__iter__`, :2040-2043: a line, or the end after an empty one -/
def iterLine : PM U F (Option B) := do
  let l ← readBy W .readline none
  return if l = [] then none else some l
/-- `readlines(sizehint)`, :2029-2038 -/
def readlines : Nat → Option Int → List B → PM U F (List B)
  | 0, _, _ => raise .modelFuel
  | n + 1, hint, acc => do
    match ← iterLine W with
    | none => return acc
    | some l => match hint with
      | none => readlines n none (acc ++ [l])
      | some h => if h - l.length ≤ 0 then return acc ++ [l] else readlines n (some (h - l.length)) (acc ++ [l])
/-- `tell`, :2045-2047 and :2111-2113 -/
def tell : PM U F (Option Int) := do
  let s ← self_
  if s.part = true then return some (← lift (subI s.pos s.start)) else return s.pos
/-- `_ProxyFile.seek`, :2049-2054 -/
def proxySeek (offset whence : Int) : PM U F Unit := do
  if whence = 1 then low (W.seek (← fileOf) (← self_).pos none)
  let f ← fileOf
  low (W.seek f (some offset) (some whence))
  let p ← low (W.tell f)
  set_ fun s => { s with pos := some p }
/-- `seek`, there and :2115-2123 -/
def seek (offset whence : Int) : PM U F Unit := do
  if (← self_).part = false then proxySeek W offset whence else
  if whence = 0 then do set_ (fun s => { s with pos := s.start }); proxySeek W offset 1
  else if whence = 2 then do set_ (fun s => { s with pos := s.stop }); proxySeek W offset 1
  else proxySeek W offset whence
def drop : PM U F Unit := set_ fun s => { s with file := none }
/-- `close`, :2056-2063 and :2134-2138 -/
def close : PM U F Unit := do
  let s ← self_
  match s.file with
  | none => return ()
  | some f => if s.part = true then drop else
    finallyX (do if (← low (W.has "close" f)) = true then low (W.close f)) drop
/-- `readable`, `writable`, `seekable`, `flush`, :2081-2091 -/
def passOn (name : String) : PM U F O := do low (W.ask name (← fileOf))
/-- `closed`, :2093-2099 -/
def closed : PM U F (Bool ⊕ O) := do
  match (← self_).file with
  | none => return .inl true
  | some f => if (← low (W.has "closed" f)) = false then return .inl false else return .inr (← low (W.ask "closed" f))
end

/-! ### The functions -/

structure LkW (U F : Type) where
  /-- Whether `fcntl` could be imported, and `os.fsync` is there -/
  fcntl : Bool
  hasFsync : Bool
  isA : String → PyExc → Bool
  /-- `e.errno == errno.<name>` -/
  errno : String → PyExc → Bool
  nameOf : F → T
  /-- `fcntl.lockf(f, LOCK_EX | LOCK_NB)` for true, `LOCK_UN` for false -/
  lockf : F → Bool → M U Unit
  openF : T → T → M U F
  /-- `int(time.time())` -/
  time : M U Int
  host : M U T
  pid : M U Int
  link : T → T → M U Unit
  rename : T → T → M U Unit
  unlink : T → M U Unit
  remove : T → M U Unit
  exists_ : T → M U Bool
  flush : F → M U Unit
  fileno : F → M U Int
  fsync : Int → M U Unit
  close : F → M U Unit
section
variable {U F : Type} (W : LkW U F)
def clash (m : T) : PyExc := .named "ExternalClashError" (Zf.str m)
def lockName (f : F) : T := W.nameOf f ++ cs ".lock"
/-- `_create_carefully`, :2190-2192 -/
def createCarefully (path : T) : M U F := W.openF path (cs "xb+")
/-- `_create_temporary`, :2194-2198 -/
def createTemporary (path : T) : M U F := do
  let t ← W.time
  let h ← W.host
  let p ← W.pid
  createCarefully W (path ++ [46] ++ Zf.dec t ++ [46] ++ h ++ [46] ++ Zf.dec p)
/-- `_sync_flush`, `_sync_close`, :2200-2209 -/
def syncFlush (f : F) : M U Unit := do
  W.flush f
  if W.hasFsync = true then W.fsync (← W.fileno f)
def syncClose (f : F) : M U Unit := do syncFlush W f; W.close f
/-- `_unlock_file`, :2183-2188 -/
def unlockFile (f : F) : M U Unit := do
  if W.fcntl = true then W.lockf f false
  if (← W.exists_ (lockName W f)) = true then W.remove (lockName W f)
/-- The first part of `_lock_file`, :2145-2153 -/
def lockF (f : F) : M U Unit :=
  if W.fcntl = true then catch_ (W.isA "OSError") (W.lockf f true) fun e =>
    if W.errno "EAGAIN" e = true ∨ W.errno "EACCES" e = true ∨ W.errno "EROFS" e = true then raise (clash (cs "lockf: lock unavailable: " ++ W.nameOf f)) else raise e
  else return ()
/-- :2155-2162; none for the `return` -/
def preLock (f : F) : M U (Option F) := catch_ (W.isA "OSError") (do let p ← createTemporary W (lockName W f); W.close p; return some p) fun e =>
  if W.errno "EACCES" e = true ∨ W.errno "EROFS" e = true then return none else raise e
/-- :2164-2169: whether `os.link` has done it. The state has `dotlock_done`. -/
def linkUp (f p : F) : M (Bool × U) Bool := catch_ (fun e => W.isA "AttributeError" e || W.isA "PermissionError" e)
  (do low (W.link (W.nameOf p) (lockName W f)); set_ fun _ => true; return true)
  fun _ => do low (W.rename (W.nameOf p) (lockName W f)); set_ fun _ => true; return false
/-- :2163-2175 -/
def dotLock (f p : F) : M (Bool × U) Unit := catch_ (W.isA "FileExistsError")
  (do if (← linkUp W f p) = true then low (W.unlink (W.nameOf p)))
  fun _ => do low (W.remove (W.nameOf p)); raise (clash (cs "dot lock unavailable: " ++ W.nameOf f))
/-- The `except:` of `_lock_file`, :2176-2181 -/
def giveUp (f : F) (e : PyExc) : M (Bool × U) Unit := do
  if W.fcntl = true then low (W.lockf f false)
  if (← self_) = true then low (W.remove (lockName W f))
  raise e
/-- `_lock_file(f, dotlock)`, :2141-2181 -/
def lockBody (f : F) (dot : Bool) : M (Bool × U) Unit := catch_ (fun _ => true) (do
    low (lockF W f)
    if dot = true then match ← low (preLock W f) with
      | none => return ()
      | some p => dotLock W f p) (giveUp W f)
def lockFile (f : F) (dot : Bool) : M U Unit := fun u => let r := lockBody W f dot (false, u); (r.1, r.2.2)
end
end PyLean.TextLibs.Mb
