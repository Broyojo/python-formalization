import PyLean.TextLibs.Sh.Base

/-! Bodies of Lib/shutil.py:545-965, CPython 3.15.2: trees are copied, removed and moved. -/

namespace PyLean.TextLibs.Sh

open PyLean
open PyLean.CoreLibs.Cli (raise tryX finallyX cs)

section
variable {U O : Type} (W : World U O)

/-- The options of `copytree` that a call passes on unchanged -/
structure Opts (O : Type) where
  symlinks : O
  ignore : O
  copy : O
  dangling : O
  exist : O
/-- A nested `copytree`, all arguments by position -/
def nested (a b : O) (p : Opts O) : M U O Unit := do_ W "copytree(_, _, _, _, _, _, _)" [a, b, p.symlinks, p.ignore, p.copy, p.dangling, p.exist]
/-- The `try` of one entry, :562-594 -/
def copyEntry (entry srcname dstname srcobj : O) (p : Opts O) : M U O Unit := do
  let link ← W.truth (← W.call "_.is_symlink()" [entry])
  let link ← (do
    if link = false then return false else
    if (← W.test "os.name == 'nt'" []) = true then
      let st ← W.call "_.stat(follow_symlinks=_)" [entry, W.bool false]
      let t ← W.attr "st_reparse_tag" st
      return !(← W.test "_ == _" [t, ← W.call "stat.IO_REPARSE_TAG_MOUNT_POINT" []])
    else return true)
  if link = true then
    let to ← W.call "os.readlink(_)" [srcname]
    if (← W.truth p.symlinks) = true then
      do_ W "os.symlink(_, _)" [to, dstname]
      do_ W "copystat(_, _, follow_symlinks=_)" [srcobj, dstname, W.bool (!(← W.truth p.symlinks))]
    else
      if (← (do if (← asks W "os.path.exists(_)" [to]) = true then return false else W.truth p.dangling)) = true then return () else
      if (← asks W "_.is_dir()" [entry]) = true then nested W srcobj dstname p else do_ W "_(_, _)" [p.copy, srcobj, dstname]
  else if (← asks W "_.is_dir()" [entry]) = true then nested W srcobj dstname p
  else do_ W "_(_, _)" [p.copy, srcobj, dstname]
/-- A pass of the loop, :556-600, with the errors so far -/
def copyPass (src dst : O) (ignored : Option O) (useEntry : Bool) (p : Opts O) (errors : List O) (entry : O) : M U O (List O) := do
  if (← (do let n ← W.attr "name" entry; match ignored with | none => return false | some l => W.test "_ in _" [n, l])) = true then return errors else
  let srcname ← W.call "os.path.join(_, _)" [src, ← W.attr "name" entry]
  let dstname ← W.call "os.path.join(_, _)" [dst, ← W.attr "name" entry]
  tryX (do copyEntry W entry srcname dstname (if useEntry = true then entry else srcname) p; return errors) (on2 W
    "Error" (fun e => do return errors ++ (← W.items (← W.call "_[_]" [← W.attr "args" e, W.int 0])))
    "OSError" (fun e => do return errors ++ [W.tup [srcname, dstname, W.str (← W.text e)]]))
/-- `_copytree(entries, src, dst, symlinks, ignore, copy_function, ignore_dangling_symlinks, dirs_exist_ok)`, :545-609 -/
def copytree_ (entries : List O) (src dst : O) (p : Opts O) : M U O O := do
  let ignored ← (do
    if W.isNone p.ignore = true then return none else
    let s ← W.call "os.fspath(_)" [src]
    let l ← eachX (fun l e => do return l ++ [← W.attr "name" e]) entries []
    return some (← W.call "_(_, _)" [p.ignore, s, W.lst l]))
  do_ W "os.makedirs(_, exist_ok=_)" [dst, p.exist]
  let useEntry := W.same p.copy (W.glob "copy2") || W.same p.copy (W.glob "copy")
  let errors ← eachX (copyPass W src dst ignored useEntry p) entries []
  let errors ← tryX (do do_ W "copystat(_, _)" [src, dst]; return errors) (on W "OSError" fun e => do
    if W.isNone (← W.call "getattr(_, 'winerror', None)" [e]) = true then return errors ++ [W.tup [src, dst, W.str (← W.text e)]] else return errors)
  if errors = [] then return dst else raise (W.exc "Error" [W.lst errors])
/-- `copytree(src, dst, ...)`, :611-657 -/
def copytree (src dst : O) (p : Opts O) : M U O O := do
  do_ W "sys.audit(_, _, _)" [W.str (cs "shutil.copytree"), src, dst]
  let entries ← withX W (← W.call "os.scandir(_)" [src]) fun it => W.call "list(_)" [it]
  W.call "_copytree(entries=_, src=_, dst=_, symlinks=_, ignore=_, copy_function=_, ignore_dangling_symlinks=_, dirs_exist_ok=_)" [entries, src, dst, p.symlinks, p.ignore, p.copy, p.dangling, p.exist]

/-- `_rmtree_islink(st)` where stat results have file attributes, :660-663: the value of the `or` -/
def islinkNt (st : O) : M U O O := do
  let a ← W.call "stat.S_ISLNK(_)" [← W.attr "st_mode" st]
  if (← W.truth a) = true then return a else
  let b ← W.call "_ & _" [← W.attr "st_file_attributes" st, ← W.call "stat.FILE_ATTRIBUTE_REPARSE_POINT" []]
  if (← W.truth b) = false then return b else
  let t ← W.attr "st_reparse_tag" st
  return W.bool (← W.test "_ == _" [t, ← W.call "stat.IO_REPARSE_TAG_MOUNT_POINT" []])
/-- `_rmtree_islink(st)`, :665-666 -/
def islinkSt (st : O) : M U O O := do W.call "stat.S_ISLNK(_)" [← W.attr "st_mode" st]

/-- `onexc(func, path, err)` -/
def tell (onexc : O) (func : String) (path err : O) : M U O Unit := do_ W "_(_, _, _)" [onexc, W.glob func, path, err]
/-- The function `onerror` of `_rmtree_unsafe`, :685-687 -/
def walkError (onexc err : O) : M U O Unit := do
  if (← W.test "isinstance(_, FileNotFoundError)" [err]) = true then return () else tell W onexc "os.scandir" (← W.attr "filename" err) err
/-- Removes one path: a FileNotFoundError is dropped, any other OSError goes to `onexc`. -/
def remove (onexc : O) (func : String) (path : O) : M U O Unit :=
  tryX (do_ W (func ++ "(_)") [path]) (on2 W "FileNotFoundError" (fun _ => return ()) "OSError" fun e => tell W onexc func path e)
/-- `_rmtree_unsafe(path, dir_fd, onexc)`, :669-711 -/
def rmtreeUnsafe (n : Nat) (path fd onexc : O) : M U O Unit := do
  if W.isNone fd = false then fail W "NotImplementedError" (cs "dir_fd unavailable on this platform") else
  match ← tryX (do return some (← W.call "os.lstat(_)" [path])) (on W "OSError" fun e => do tell W onexc "os.lstat" path e; return none) with
  | none => return ()
  | some st =>
    if (← tryX (do if (← asks W "_rmtree_islink(_)" [st]) = true then fail W "OSError" (cs "Cannot call rmtree on a symbolic link") else return true)
        (on W "OSError" fun e => do tell W onexc "os.path.islink" path e; return false)) = false then return () else
    let it ← W.call "os.walk(_, topdown=_, onerror=_, followlinks=_)" [path, W.bool false, W.clo "onerror" [onexc], ← W.call "os._walk_symlinks_as_files" []]
    forX W (fun (_ : Unit) x => do
      let (dir, dirs, files) ← W.triple x
      eachX (fun (_ : Unit) name => do remove W onexc "os.rmdir" (← W.call "os.path.join(_, _)" [dir, name])) (← W.items dirs) ()
      eachX (fun (_ : Unit) name => do remove W onexc "os.unlink" (← W.call "os.path.join(_, _)" [dir, name])) (← W.items files) ()) it n ()
    remove W onexc "os.rmdir" path

/-- The first element of an item of the stack: what is done first with it -/
inductive Fn | lstat | close | rmdir deriving DecidableEq
structure Job (O : Type) where
  func : Fn
  fd : O
  path : O
  entry : Option O
  deriving DecidableEq
/-- What `_rmtree_safe_fd` and its step keep themselves: the stack, its top first, and the variable `func` that names the operation of an error -/
abbrev Keep (O : Type) := List (Job O) × String
def push (j : Job O) : M (U × Keep O) O Unit := do let c ← getC; setC (j :: c.1, c.2)
def now (func : String) : M (U × Keep O) O Unit := do let c ← getC; setC (c.1, func)
def fnName : Fn → String | .lstat => "os.lstat" | .close => "os.close" | .rmdir => "os.rmdir"
/-- `onexc(func, path, err, direntry=..., dir_fd=...)` -/
def tellFd (onexc func path err entry fd : O) : M U O Unit := do_ W "_(_, _, _, direntry=_, dir_fd=_)" [onexc, func, path, err, entry, fd]
/-- A pass of the loop over the entries of a directory, :780-796 -/
def unlinkPass (onexc topfd path : O) (_ : Unit) (entry : O) : M (U × Keep O) O Unit := do
  let V := W.with (Keep O)
  let full ← V.call "os.path.join(_, _)" [path, ← V.attr "name" entry]
  let next ← tryX (do
      if (← asks V "_.is_dir(follow_symlinks=_)" [entry, W.bool false]) = true then push { func := .lstat, fd := topfd, path := full, entry := some entry }; return true else return false)
    (on2 V "FileNotFoundError" (fun _ => return true) "OSError" fun _ => return false)
  if next = true then return () else
  tryX (do do_ V "os.unlink(_, dir_fd=_)" [← V.attr "name" entry, topfd]) (on2 V "FileNotFoundError" (fun _ => return ()) "OSError" fun e => tellFd V onexc (W.glob "os.unlink") full e entry topfd)
/-- The `try` of the step for a directory that has to be opened, :765-796, after its stat -/
def openRest (onexc name : O) (j : Job O) (st : O) : M (U × Keep O) O Unit := do
  let V := W.with (Keep O)
  now "os.open"
  let topfd ← V.call "os.open(_, _, dir_fd=_)" [name, V.glob "os.O_RDONLY | os.O_NONBLOCK", j.fd]
  now "os.path.islink"
  finallyX (do
      if (← asks V "os.path.samestat(_, _)" [st, ← V.call "os.fstat(_)" [topfd]]) = false then fail V "OSError" (cs "Cannot call rmtree on a symbolic link")
      else push { j with func := .rmdir }) (push { j with func := .close, fd := topfd })
  now "os.scandir"
  let entries ← withX V (← V.call "os.scandir(_)" [topfd]) fun it => V.call "list(_)" [it]
  eachX (unlinkPass W onexc topfd j.path) (← V.items entries) ()
def openDir (onexc name : O) (j : Job O) : M (U × Keep O) O Unit := do
  let V := W.with (Keep O)
  openRest W onexc name j (← (match j.entry with
    | none => V.call "os.lstat(_, dir_fd=_)" [name, j.fd]
    | some e => V.call "_.stat(follow_symlinks=_)" [e, W.bool false]))
/-- `_rmtree_safe_fd_step(stack, onexc)`, :733-803 -/
def step (onexc : O) : M (U × Keep O) O Unit := do
  let V := W.with (Keep O)
  match (← getC).1 with
  | [] => fail V "IndexError" (cs "pop from empty list")
  | j :: rest =>
    setC (rest, fnName j.func)
    let name ← (match j.entry with | none => return j.path | some e => V.attr "name" e)
    let parent := if j.func = .close then W.none else j.fd
    let report (e : O) : M (U × Keep O) O Unit := do
      V.setattr "filename" e j.path
      tellFd V onexc (W.glob (← getC).2) j.path e (j.entry.getD W.none) parent
    tryX (match j.func with
        | .close => do_ V "os.close(_)" [j.fd]
        | .rmdir => do_ V "os.rmdir(_, dir_fd=_)" [name, j.fd]
        | .lstat => openDir W onexc name j)
      (on2 V "FileNotFoundError" (fun e => do if j.entry.isNone = true ∨ (← getC).2 = "os.close" then report e else return ()) "OSError" report)
/-- The `finally` of `_rmtree_safe_fd`, :722-731: every descriptor that is still on the stack is closed. -/
def closeAll (onexc : O) (_ : Unit) (j : Job O) : M U O Unit :=
  if j.func = .close then tryX (do_ W "os.close(_)" [j.fd]) (on W "OSError" fun e => tell W onexc "os.close" j.path e) else return ()
/-- `_rmtree_safe_fd(path, dir_fd, onexc)`, :714-731 -/
def rmtreeSafe (n : Nat) (path fd onexc : O) : M U O Unit := do
  let path ← (do if (← W.test "isinstance(_, bytes)" [path]) = true then W.call "os.fsdecode(_)" [path] else return path)
  within ([{ func := .lstat, fd := fd, path := path, entry := none }], "")
    (whileX (W.with (Keep O)) (fun (_ : Unit) => do if (← getC).1.isEmpty = true then return .inr () else step W onexc; return .inl ()) n ())
    fun c => eachX (closeAll W onexc) c.1 ()

/-- The `onexc` that `rmtree` makes, :834-857: nothing; `raise`; a call of `onerror` with the class, the exception and its traceback; a call of the given function without the further arguments -/
def onexcRaise : M U O O := do
  let e ← W.call "sys.exception()" []
  if W.isNone e = true then fail W "RuntimeError" (cs "No active exception to reraise") else raise e
def onexcOld (onerror : O) (args : List O) : M U O O := do
  match args with
  | [func, path, exc] =>
    let info ← (do if W.isNone exc = true then return W.tup [W.none, W.none, W.none] else return W.tup [← W.call "type(_)" [exc], exc, ← W.attr "__traceback__" exc])
    W.call "_(_, _, _)" [onerror, func, path, info]
  | l => fail W "ValueError" (if l.length < 3 then cs "not enough values to unpack (expected 3, got " ++ cs (toString l.length) ++ cs ")" else cs "too many values to unpack (expected 3, got " ++ cs (toString l.length) ++ cs ")")
def onexcNew (onexc func path err : O) (_ : List (O × O)) : M U O O := W.call "_(_, _, _)" [onexc, func, path, err]
/-- `rmtree(path, ignore_errors, onerror, onexc=onexc, dir_fd=fd, _onexc_kwargs=kwargs)`, :811-859 -/
def rmtree (path ignore onerror onexc fd kwargs : O) : M U O Unit := do
  do_ W "sys.audit(_, _, _)" [W.str (cs "shutil.rmtree"), path, fd]
  let f ← (do
    if (← W.truth ignore) = true then return W.glob "onexc: pass" else
    if W.isNone onexc = true then if W.isNone onerror = true then return W.glob "onexc: raise" else return W.clo "onexc: onerror" [onerror]
    else if (← W.truth kwargs) = true then return onexc else return W.clo "onexc: onexc" [onexc])
  do_ W "_rmtree_impl(_, _, _)" [path, fd, f]

/-- `_basename(path)`, :865-881 -/
def basename (path : O) : M U O O := do
  let path ← W.call "os.fspath(_)" [path]
  let sep ← W.call "os.path.sep" []
  let alt ← W.call "os.path.altsep" []
  let sep ← W.call "_ + _" [sep, if (← W.truth alt) = true then alt else W.str []]
  W.call "os.path.basename(_)" [← W.call "_.rstrip(_)" [path, sep]]
/-- The copy and the removal after a failed `rename`, :931-950 -/
def byCopy (src dst real copy : O) : M U O Unit := do
  if (← asks W "os.path.islink(_)" [src]) = true then
    do_ W "os.symlink(_, _)" [← W.call "os.readlink(_)" [src], real]
    do_ W "os.unlink(_)" [src]
  else if (← asks W "os.path.isdir(_)" [src]) = true then
    if (← asks W "_destinsrc(_, _)" [src, dst]) = true then
      let a ← W.text src
      fail W "Error" (cs "Cannot move a directory '" ++ a ++ cs "' into itself '" ++ (← W.text dst) ++ cs "'.")
    else
    if (← (do
      if (← asks W "_is_immutable(_)" [src]) = true then return true else
      if (← asks W "os.access(_, _)" [src, W.glob "os.W_OK"]) = true then return false else
      if (← asks W "os.listdir(_)" [src]) = true then W.test "sys.platform == 'darwin'" [] else return false)) = true then
      let a ← W.text src
      fail W "PermissionError" (cs "Cannot move the non-empty directory '" ++ a ++ cs "': Lacking write permission to '" ++ (← W.text src) ++ cs "'.")
    else
    do_ W "copytree(_, _, copy_function=_, symlinks=_)" [src, real, copy, W.bool true]
    do_ W "rmtree(_)" [src]
  else
    do_ W "_(_, _)" [copy, src, real]
    do_ W "os.unlink(_)" [src]
/-- `move(src, dst, copy_function)`, :883-951 -/
def move (src dst : O) (copy : Option O) : M U O O := do
  do_ W "sys.audit(_, _, _)" [W.str (cs "shutil.move"), src, dst]
  let go (real : O) : M U O O := do
    tryX (do_ W "os.rename(_, _)" [src, real]) (on W "OSError" fun _ => byCopy W src dst real (copy.getD (W.glob "copy2")))
    return real
  if (← asks W "os.path.isdir(_)" [dst]) = false then go dst else
  if (← (do if (← asks W "_samefile(_, _)" [src, dst]) = true then return !(← asks W "os.path.islink(_)" [src]) else return false)) = true then
    do_ W "os.rename(_, _)" [src, dst]
    return W.none
  else
  let real ← W.call "os.path.join(_, _)" [dst, ← W.call "_basename(_)" [src]]
  if (← asks W "os.path.exists(_)" [real]) = true then fail W "Error" (cs "Destination path '" ++ (← W.text real) ++ cs "' already exists") else go real
/-- `_destinsrc(src, dst)`, :953-960 -/
def withSep (p : O) : M U O O := do if (← asks W "_.endswith(_)" [p, ← W.call "os.path.sep" []]) = true then return p else W.call "_ += _" [p, ← W.call "os.path.sep" []]
def destinsrc (src dst : O) : M U O O := do
  let src ← W.call "os.path.realpath(_)" [src]
  let dst ← W.call "os.path.realpath(_)" [dst]
  let src ← withSep W src
  let dst ← withSep W dst
  W.call "_.startswith(_)" [dst, src]
/-- `_is_immutable(src)`, :962-965 -/
def isImmutable (src : O) : M U O Bool := do
  let st ← W.call "_stat(_)" [src]
  let a ← W.call "stat.UF_IMMUTABLE" []
  let b ← W.call "stat.SF_IMMUTABLE" []
  if (← W.test "hasattr(_, 'st_flags')" [st]) = false then return false else
  let f ← W.attr "st_flags" st
  if W.same a f = true then return true else if (← W.test "_ == _" [a, f]) = true then return true else
  if W.same b f = true then return true else W.test "_ == _" [b, f]
end
end PyLean.TextLibs.Sh
