import PyLean.TextLibs.Sh.Base

/-! Bodies of Lib/shutil.py:98-543, CPython 3.15.2: one file is copied. The numbers of `errno` are those of Linux. -/

namespace PyLean.TextLibs.Sh

open PyLean
open PyLean.CoreLibs.Cli (raise tryX finallyX cs)

section
variable {U O : Type} (W : World U O)

def gave (e : List O) : O := W.exc "_GiveupOnFastCopy" e
/-- The two file descriptors, :102-106, :143-147, :194-198 -/
def filenos (src dst : O) : M U O (O × O) := tryX (do return (← W.call "_.fileno()" [src], ← W.call "_.fileno()" [dst])) (on W "Exception" fun e => raise (gave W [e]))
/-- `err.filename = fsrc.name; err.filename2 = fdst.name` -/
def names (src dst e : O) : M U O Unit := do
  W.setattr "filename" e (← W.attr "name" src)
  W.setattr "filename2" e (← W.attr "name" dst)
/-- `x == n` or `x in {n, ...}` for ints -/
def isIn (x : O) (l : List Int) : Bool := l.any fun n => W.same x (W.int n)
/-- `_fastcopy_fcopyfile(fsrc, fdst, flags)`, :98-116 -/
def fcopyfile (src dst flags : O) : M U O Unit := do
  let (a, b) ← filenos W src dst
  tryX (do_ W "posix._fcopyfile(_, _, _)" [a, b, flags]) (on W "OSError" fun e => do
    names W src dst e
    if isIn W (← W.attr "errno" e) [22, 95] = true then raise (gave W [e]) else raise e)
/-- `_determine_linux_fastcopy_blocksize(infd)`, :118-135 -/
def blocksize (fd : O) : M U O Int := do
  let b ← tryX (do return max (← W.num "_.st_size" [← W.call "os.fstat(_)" [fd]]) (2 ^ 23)) (on W "OSError" fun _ => return 2 ^ 27)
  if (← W.num "sys.maxsize" []) < 2 ^ 32 then return min b (2 ^ 30) else return b
/-- What an error of the fast copy after `offset` bytes does: :156-166, :214-222 -/
def failed (b e : O) (offset : Int) : M U O Int := do
  if isIn W (← W.attr "errno" e) [28] = true then raise e else
  if offset = 0 then
    if (← W.num "os.lseek(_, _, _)" [b, W.int 0, W.int 1]) = 0 then raise (gave W [e]) else raise e
  else raise e
/-- `_fastcopy_copy_file_range(fsrc, fdst)`, :137-176 -/
def copyRange (n : Nat) (src dst : O) : M U O Unit := do
  let (a, b) ← filenos W src dst
  let size ← W.num "_determine_linux_fastcopy_blocksize(_)" [a]
  whileX W (fun offset => do
    let k ← tryX (W.num "os.copy_file_range(_, _, _, offset_dst=_)" [a, b, W.int size, W.int offset]) (on W "OSError" fun e => do
      names W src dst e
      failed W b e offset)
    if k = 0 then
      if offset = 0 then raise (gave W []) else return .inr ()
    else return .inl (offset + k)) n 0
/-- `_fastcopy_sendfile(fsrc, fdst)`, :178-227 -/
def sendPass (src dst a b : O) (size offset : Int) : M U O (Int ⊕ Unit) := do
  let k ← tryX (W.num "os.sendfile(_, _, _, _)" [b, a, W.int offset, W.int size]) (on W "OSError" fun e => do
    names W src dst e
    if isIn W (← W.attr "errno" e) [88] = true then
      do_ W "_USE_CP_SENDFILE = False" []
      raise (gave W [e])
    else failed W b e offset)
  if k = 0 then return .inr () else return .inl (offset + k)
def sendfile (n : Nat) (src dst : O) : M U O Unit := do
  let (a, b) ← filenos W src dst
  let size ← W.num "_determine_linux_fastcopy_blocksize(_)" [a]
  whileX W (sendPass W src dst a b size) n 0
/-- `COPY_BUFSIZE`, :54, but on Windows -/
def bufsize : O := W.int 262144
/-- `_copyfileobj_readinto(fsrc, fdst, length)`, :229-247 -/
def readintoCopy (n : Nat) (src dst : O) (length : Option O) : M U O Unit := do
  let length := length.getD (bufsize W)
  let r ← W.attr "readinto" src
  let w ← W.attr "write" dst
  withX W (← W.call "memoryview(_)" [← W.call "bytearray(_)" [length]]) fun mv =>
    whileX W (fun (_ : Unit) => do
      let k ← W.call "_(_)" [r, mv]
      if (← W.truth k) = false then return .inr () else
      if (← W.test "_ < _" [k, length]) = true then
        withX W (← W.call "_[:_]" [mv, k]) fun smv => do_ W "_(_)" [w, smv]
        return .inr ()
      else
        do_ W "_(_)" [w, mv]
        return .inl ()) n ()
/-- `copyfileobj(fsrc, fdst, length)`, :249-257 -/
def bufPass (r w length : O) (_ : Unit) : M U O (Unit ⊕ Unit) := do
  let buf ← W.call "_(_)" [r, length]
  if (← W.truth buf) = true then
    do_ W "_(_)" [w, buf]
    return .inl ()
  else return .inr ()
def copyfileobj (n : Nat) (src dst : O) (length : Option O) : M U O Unit := do
  let length := length.getD (W.int 0)
  let length := if (← W.truth length) = true then length else bufsize W
  let r ← W.attr "read" src
  let w ← W.attr "write" dst
  whileX W (bufPass W r w length) n ()

/-- `isinstance(a, os.DirEntry)` -/
def isEntry (a : O) : M U O Bool := W.test "isinstance(_, os.DirEntry)" [a]
/-- `_samefile(src, dst)`, :259-275 -/
def samefile (src dst : O) : M U O O := do
  let no := on W "OSError" fun _ => return W.bool false
  if (← (do if (← isEntry W src) = true then W.test "hasattr(os.path, 'samestat')" [] else return false)) = true then
    tryX (do W.call "os.path.samestat(_, _)" [← W.call "_.stat()" [src], ← W.call "os.stat(_)" [dst]]) no
  else if (← W.test "hasattr(os.path, 'samefile')" []) = true then tryX (W.call "os.path.samefile(_, _)" [src, dst]) no
  else
    let a ← W.call "os.path.normcase(_)" [← W.call "os.path.abspath(_)" [src]]
    return W.bool (← W.test "_ == _" [a, ← W.call "os.path.normcase(_)" [← W.call "os.path.abspath(_)" [dst]]])
/-- `_stat(fn)`, :277-278, and `_islink(fn)`, :280-281 -/
def stat_ (fn : O) : M U O O := do if (← isEntry W fn) = true then W.call "_.stat()" [fn] else W.call "os.stat(_)" [fn]
def islink_ (fn : O) : M U O O := do if (← isEntry W fn) = true then W.call "_.is_symlink()" [fn] else W.call "os.path.islink(_)" [fn]

/-- A pass of the loop over the source and the destination, :298-311: a named pipe is an error; on Windows the size of the source is kept. -/
def pipeCheck (first : Bool) (size fn : O) : M U O O := do
  match ← tryX (do return some (← W.call "_stat(_)" [fn])) (on W "OSError" fun _ => return none) with
  | none => return size
  | some st =>
    if (← W.test "stat.S_ISFIFO(_)" [← W.attr "st_mode" st]) = true then
      let fn ← (do if (← isEntry W fn) = true then W.attr "path" fn else return fn)
      fail W "SpecialFileError" (cs "`" ++ (← W.text fn) ++ cs "` is a named pipe")
    else if (← W.test "_WINDOWS" []) = true then (if first = true then W.attr "st_size" st else return size)
    else return size
/-- A fast copy: false if it gives up -/
def fast (n : String) (a : List O) : M U O Bool := tryX (do do_ W n a; return true) (on W "_GiveupOnFastCopy" fun _ => return false)
/-- The data, :320-346: the fast copies of this platform, and `copyfileobj` if none has done it -/
def copyData (size src dst : O) : M U O Unit := do
  let done ← (do
    if (← W.test "_HAS_FCOPYFILE" []) = true then
      tryX (do do_ W "_fastcopy_fcopyfile(_, _, _)" [src, dst, ← W.call "posix._COPYFILE_DATA" []]; return true) (on W "_GiveupOnFastCopy" fun _ => return false)
    else if (← (do if (← W.test "_USE_CP_SENDFILE" []) = true then return true else W.test "_USE_CP_COPY_FILE_RANGE" [])) = true then
      if (← (do if (← W.test "_USE_CP_COPY_FILE_RANGE" []) = true then fast W "_fastcopy_copy_file_range(_, _)" [src, dst] else return false)) = true then return true else
      if (← W.test "_USE_CP_SENDFILE" []) = true then fast W "_fastcopy_sendfile(_, _)" [src, dst] else return false
    else if (← (do if (← W.test "_WINDOWS" []) = true then (if W.same size (W.int 0) = true then return false else W.test "_ > _" [size, W.int 0]) else return false)) = true then
      do_ W "_copyfileobj_readinto(_, _, _)" [src, dst, ← W.call "min(_, _)" [size, bufsize W]]
      return true
    else return false)
  if done = true then return () else do_ W "copyfileobj(_, _)" [src, dst]
/-- `copyfile(src, dst, follow_symlinks=follow)`, :283-353 -/
def copyfile (src dst : O) (follow : Option O) : M U O O := do
  do_ W "sys.audit(_, _, _)" [W.str (cs "shutil.copyfile"), src, dst]
  if (← asks W "_samefile(_, _)" [src, dst]) = true then
    let a ← W.repr src
    fail W "SameFileError" (a ++ cs " and " ++ (← W.repr dst) ++ cs " are the same file")
  else
  let size ← pipeCheck W false (← pipeCheck W true (W.int 0) src) dst
  if (← (do if (← W.truth (follow.getD (W.bool true))) = true then return false else asks W "_islink(_)" [src])) = true then
    do_ W "os.symlink(_, _)" [← W.call "os.readlink(_)" [src], dst]
  else
    withX W (← W.call "open(_, _)" [src, W.str (cs "rb")]) fun fsrc =>
      tryX (do withX W (← W.call "open(_, _)" [dst, W.str (cs "wb")]) fun fdst => copyData W size fsrc fdst) (on W "IsADirectoryError" fun e => do
        if (← asks W "os.path.exists(_)" [dst]) = true then raise e else fail W "FileNotFoundError" (cs "Directory does not exist: " ++ (← W.text dst)))
  return dst

/-- `not follow_symlinks and _islink(src) and os.path.islink(dst)` -/
def bothLinks (follow src dst : O) : M U O Bool := do
  if (← W.truth follow) = true then return false else
  if (← asks W "_islink(_)" [src]) = true then asks W "os.path.islink(_)" [dst] else return false
/-- `copymode(src, dst, follow_symlinks=follow)`, :355-379 -/
def copymode (src dst : O) (follow : Option O) : M U O Unit := do
  do_ W "sys.audit(_, _, _)" [W.str (cs "shutil.copymode"), src, dst]
  let go (stat chmod : String) (more : List O) : M U O Unit := do
    let st ← W.call stat [src]
    do_ W chmod ([dst, ← W.call "stat.S_IMODE(_)" [← W.attr "st_mode" st]] ++ more)
  if (← bothLinks W (follow.getD (W.bool true)) src dst) = true then
    if (← W.test "hasattr(os, 'lchmod')" []) = true then go "os.lstat(_)" "os.lchmod(_, _)" [] else return ()
  else if (← (do if (← W.test "os.name == 'nt'" []) = true then asks W "os.path.islink(_)" [dst] else return false)) = true then go "_stat(_)" "os.chmod(_, _, follow_symlinks=_)" [W.bool true]
  else go "_stat(_)" "os.chmod(_, _)" []

/-- `_copyxattr(src, dst, follow_symlinks=follow)`, :382-404 -/
def copyxattr (src dst : O) (follow : Option O) : M U O Unit := do
  let follow := follow.getD (W.bool true)
  let one (_ : Unit) (name : O) : M U O Unit := tryX (do
      let v ← W.call "os.getxattr(_, _, follow_symlinks=_)" [src, name, follow]
      do_ W "os.setxattr(_, _, _, follow_symlinks=_)" [dst, name, v, follow]) (on W "OSError" fun e => do
    if isIn W (← W.attr "errno" e) [1, 95, 61, 22, 13] = true then return () else raise e)
  match ← tryX (do return some (← W.call "os.listxattr(_, follow_symlinks=_)" [src, follow])) (on W "OSError" fun e => do
    if isIn W (← W.attr "errno" e) [95, 61, 22] = true then return none else raise e) with
  | none => return ()
  | some l => do eachX one (← W.items l) ()
/-- `_copyxattr(*args, **kwargs)`, :406-407, where `os` has no `listxattr` -/
def noxattr (_ : List O) (_ : List (O × O)) : M U O Unit := return ()

/-- `_nop(*args, ns=None, follow_symlinks=None)`, :424-425 -/
def nop : O := W.glob "_nop"
/-- `lookup(name)`, :429-441 -/
def lookup (follow : Bool) (name : String) : M U O O := do
  let fn ← W.call ("getattr(os, '" ++ name ++ "', _nop)") []
  if follow = true then return fn else if (← W.test "_ in os.supports_follow_symlinks" [fn]) = true then return fn else return nop W
/-- A call of what `lookup` gave; `_nop` does nothing -/
def calls (n : String) (fn : O) (a : List O) : M U O O := if W.same fn (nop W) = true then return W.none else W.call n (fn :: a)
/-- `copystat(src, dst, follow_symlinks=follow)`, :409-473 -/
def copystat (src dst : O) (follow : Option O) : M U O Unit := do
  do_ W "sys.audit(_, _, _)" [W.str (cs "shutil.copystat"), src, dst]
  let f := follow.getD (W.bool true)
  let f ← (do if (← W.truth f) = true then return f else
                if (← asks W "_islink(_)" [src]) = true then return W.bool (!(← asks W "os.path.islink(_)" [dst])) else return W.bool true)
  let b ← W.truth f
  let st ← (do if (← isEntry W src) = true then W.call "_.stat(follow_symlinks=_)" [src, f] else calls W "_(_, follow_symlinks=_)" (← lookup W b "stat") [src, f])
  let mode ← W.call "stat.S_IMODE(_)" [← W.attr "st_mode" st]
  let u ← lookup W b "utime"
  let a ← W.attr "st_atime_ns" st
  let _ ← calls W "_(_, ns=_, follow_symlinks=_)" u [dst, W.tup [a, ← W.attr "st_mtime_ns" st], f]
  do_ W "_copyxattr(_, _, follow_symlinks=_)" [src, dst, f]
  tryX (do let _ ← calls W "_(_, _, follow_symlinks=_)" (← lookup W b "chmod") [dst, mode, f]) (on W "NotImplementedError" fun _ => return ())
  if (← W.test "hasattr(_, 'st_flags')" [st]) = true then
    tryX (do let c ← lookup W b "chflags"; let _ ← calls W "_(_, _, follow_symlinks=_)" c [dst, ← W.attr "st_flags" st, f]) (on W "OSError" fun e => do
      if isIn W (← W.attr "errno" e) [95] = true then return () else if isIn W (← W.attr "errno" e) [95] = true then return () else raise e)
  else return ()

/-- `if os.path.isdir(dst): dst = os.path.join(dst, os.path.basename(src))` -/
def inside (src dst : O) : M U O O := do if (← asks W "os.path.isdir(_)" [dst]) = true then W.call "os.path.join(_, _)" [dst, ← W.call "os.path.basename(_)" [src]] else return dst
/-- `copy(src, dst, follow_symlinks=follow)`, :475-491 -/
def copy (src dst : O) (follow : Option O) : M U O O := do
  let f := follow.getD (W.bool true)
  let dst ← inside W src dst
  do_ W "copyfile(_, _, follow_symlinks=_)" [src, dst, f]
  do_ W "copymode(_, _, follow_symlinks=_)" [src, dst, f]
  return dst
/-- `_winapi.CopyFile2`, :509-527: false if the old code has to do it -/
def copyFile2 (src dst f : O) : M U O Bool := do
  let a ← W.call "os.fsdecode(_)" [src]
  let b ← W.call "os.fsdecode(_)" [dst]
  let flags ← W.call "_winapi.COPY_FILE_ALLOW_DECRYPTED_DESTINATION" []
  let flags ← (do if (← W.truth f) = true then return flags else W.call "_ |= _" [flags, ← W.call "_winapi.COPY_FILE_COPY_SYMLINK" []])
  let is (n : String) (e : O) : M U O Bool := do let x ← W.attr "winerror" e; W.test "_ == _" [x, ← W.call n []]
  tryX (do do_ W "_winapi.CopyFile2(_, _, _)" [a, b, flags]; return true) (on W "OSError" fun e => do
    if (← (do if (← is "_winapi.ERROR_PRIVILEGE_NOT_HELD" e) = true then return !(← W.truth f) else return false)) = true then return false else
    if (← is "_winapi.ERROR_ACCESS_DENIED" e) = true then return false else raise e)
/-- `copy2(src, dst, follow_symlinks=follow)`, :493-531 -/
def copy2 (src dst : O) (follow : Option O) : M U O O := do
  let f := follow.getD (W.bool true)
  let dst ← inside W src dst
  if (← (do if (← W.test "hasattr(_winapi, 'CopyFile2')" []) = true then copyFile2 W src dst f else return false)) = true then return dst else
  do_ W "copyfile(_, _, follow_symlinks=_)" [src, dst, f]
  do_ W "copystat(_, _, follow_symlinks=_)" [src, dst, f]
  return dst

/-- The function that `ignore_patterns(*patterns)` gives, :538-542, called with `path` and `names` -/
def ignored (patterns : List O) (_path names : O) : M U O O := do
  let l ← eachX (fun l p => do return l ++ (← W.items (← W.call "fnmatch.filter(_, _)" [names, p]))) patterns []
  W.call "set(_)" [W.lst l]
/-- `ignore_patterns(*patterns)`, :533-543 -/
def ignorePatterns (patterns : List O) : M U O O := return W.clo "_ignore_patterns" [W.tup patterns]
end
end PyLean.TextLibs.Sh
