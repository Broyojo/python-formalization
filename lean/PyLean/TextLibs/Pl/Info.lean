import PyLean.TextLibs.Pl.PureSpec

/-! Lib/pathlib/__init__.py:618-817, `_Info` and `_copy_info`: the bodies and what they do. -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.TextLibs.Pl

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (raise tryX Tries cs tries_congr)

section
variable {U O : Type} (W : World U O)

/-- `_STAT_RESULT_ERROR` -/
abbrev noStat : O := W.glob "_STAT_RESULT_ERROR"
abbrev statErrors : List String := ["OSError", "ValueError"]

/-- Lib/pathlib/__init__.py:624-628 -/
def infoInit : O × O × Option O → M U O Unit := fun (self, path, entry) => do
  W.setattr "_path" self path
  W.setattr "_entry" self (entry.getD W.none)
  W.setattr "_stat_result" self W.none
  W.setattr "_lstat_result" self W.none
/-- Lib/pathlib/__init__.py:630-632 -/
def infoRepr : O → M U O O := fun _ => do
  if (← W.test "os.name == 'nt'" []) = true then return W.s "<WindowsPath.info>" else return W.s "<PosixPath.info>"
/-- Lib/pathlib/__init__.py:639-645, 647-653 -/
def keepStat (slot fn : String) (self : O) : M U O O := do
  let _ ← if (← W.truth (← W.attr slot self)) = false then
      tryX (do W.setattr slot self (← W.call fn [← W.attr "_path" self])) (onAny W statErrors fun e => do W.setattr slot self (noStat W); raise e)
    else pure ()
  W.attr slot self
/-- Lib/pathlib/__init__.py:634-653 -/
def infoStat : O × Option O → M U O O := fun (self, follow) => do
  if (← W.truth (← W.attr "_entry" self)) = true then W.call "_.stat(follow_symlinks=_)" [← W.attr "_entry" self, follow.getD (W.bool true)] else
  if (← W.truth (follow.getD (W.bool true))) = true then keepStat W "_stat_result" "os.stat(_)" self else keepStat W "_lstat_result" "os.lstat(_)" self
/-- `if self.<slot> is _STAT_RESULT_ERROR: return False`, then `st = self._stat(follow_symlinks=follow)`, where OSError and ValueError are False, then `use(st)` -/
def withStat (slot : String) (self follow : O) (use : O → M U O O) : M U O O := do
  if W.same (← W.attr slot self) (noStat W) = true then return W.bool false else
  match ← tryX (do return some (← W.call "_._stat(follow_symlinks=_)" [self, follow])) (onAny W statErrors fun _ => return none) with
  | some st => use st
  | none => return W.bool false
/-- Lib/pathlib/__init__.py:655-670 -/
def infoExists : O × Option O → M U O O := fun (self, follow) => do
  let link ← if (← W.truth (← W.attr "_entry" self)) = true then pure (!(← W.truth (follow.getD (W.bool true)))) else pure false
  if link = true then return W.bool true else
  let slot ← if (← W.truth (follow.getD (W.bool true))) = true then pure "_stat_result" else pure "_lstat_result"
  withStat W slot self (follow.getD (W.bool true)) fun _ => return W.bool true
/-- Lib/pathlib/__init__.py:672-689, 691-708 -/
def infoKind (own test : String) : O × Option O → M U O O := fun (self, follow) => do
  if (← W.truth (← W.attr "_entry" self)) = true then
    tryX (do W.call own [← W.attr "_entry" self, follow.getD (W.bool true)]) (on W "OSError" fun _ => return W.bool false)
  else
    let slot ← if (← W.truth (follow.getD (W.bool true))) = true then pure "_stat_result" else pure "_lstat_result"
    withStat W slot self (follow.getD (W.bool true)) fun st => do W.call test [← W.attr "st_mode" st]
/-- Lib/pathlib/__init__.py:710-723 -/
def infoSymlink : O → M U O O := fun self => do
  if (← W.truth (← W.attr "_entry" self)) = true then
    tryX (do W.call "_.is_symlink()" [← W.attr "_entry" self]) (on W "OSError" fun _ => return W.bool false)
  else withStat W "_lstat_result" self (W.bool false) fun st => do W.call "S_ISLNK(_)" [← W.attr "st_mode" st]
/-- Lib/pathlib/__init__.py:725-727 -/
def infoPermissions : O × Option O → M U O O := fun (self, follow) => do
  W.call "S_IMODE(_)" [← W.attr "st_mode" (← W.call "_._stat(follow_symlinks=_)" [self, follow.getD (W.bool true)])]
/-- Lib/pathlib/__init__.py:729-732 -/
def infoFileId : O × Option O → M U O O := fun (self, follow) => do
  let st ← W.call "_._stat(follow_symlinks=_)" [self, follow.getD (W.bool true)]
  let d ← W.attr "st_dev" st
  return W.tup [d, ← W.attr "st_ino" st]
/-- Lib/pathlib/__init__.py:734-736, 738-740, 743-745 -/
def infoField (field : String) : O × Option O → M U O O := fun (self, follow) => do W.attr field (← W.call "_._stat(follow_symlinks=_)" [self, follow.getD (W.bool true)])
/-- `e.errno in <numbers>` -/
def errnoIn (l : List Int) (e : O) : M U O Bool := do
  let n ← W.attr "errno" e
  return l.any fun i => W.same n (W.int i)
/-- EPERM, ENOTSUP, ENODATA, EINVAL, EACCES of Linux -/
abbrev xattrErrnos : List Int := [1, 95, 61, 22, 13]
/-- Lib/pathlib/__init__.py:748-758 -/
def infoXattrs : O × Option O → M U O O := fun (self, follow) => do
  let follow := follow.getD (W.bool true)
  tryX (do
    let l ← W.items (← W.call "os.listxattr(_, follow_symlinks=_)" [← W.attr "_path" self, follow])
    return W.lst (← eachX (fun r a => do return r ++ [W.tup [a, ← W.call "os.getxattr(_, _, follow_symlinks=_)" [← W.attr "_path" self, a, follow]]]) l []))
    (on W "OSError" fun e => do if (← errnoIn W xattrErrnos e) = false then raise e else return W.lst [])
/-- The value of `hasattr(...) and ... and (follow_symlinks or fn in os.supports_follow_symlinks)`: the first that is false ends it. -/
def can (fn : String) (follow : O) : List (String × List O) → M U O O
  | [] => do if (← W.truth follow) = true then return follow else return W.bool (← W.test "_ in os.supports_follow_symlinks" [W.glob fn])
  | t :: r => do if (← W.test t.1 t.2) = true then can fn follow r else return W.bool false
/-- Lib/pathlib/__init__.py:763-770 -/
def copyTimes (info target follow : O) : M U O Unit := do
  if (← W.truth (← can W "os.utime" follow [("hasattr(_, '_access_time_ns')", [info]), ("hasattr(_, '_mod_time_ns')", [info])])) = true then
    let a ← W.call "_._access_time_ns(follow_symlinks=_)" [info, follow]
    let m ← W.call "_._mod_time_ns(follow_symlinks=_)" [info, follow]
    do_ W "os.utime(_, ns=_, follow_symlinks=_)" [target, W.tup [a, m], follow]
  else return ()
/-- Lib/pathlib/__init__.py:774-785 -/
def copyXattrs (n : Nat) (info target follow : O) : M U O Unit := do
  if (← W.truth (← can W "os.setxattr" follow [("hasattr(_, '_xattrs')", [info]), ("hasattr(os, 'setxattr')", [])])) = true then
    let l ← W.call "_._xattrs(follow_symlinks=_)" [info, follow]
    forX W (fun (_ : Unit) x => do
      let x ← W.pair x
      tryX (do_ W "os.setxattr(_, _, _, follow_symlinks=_)" [target, x.1, x.2, follow]) (on W "OSError" fun e => do if (← errnoIn W xattrErrnos e) = false then raise e else return ())) l n ()
  else return ()
/-- Lib/pathlib/__init__.py:787-805 -/
def copyMode (info target follow : O) : M U O Unit := do
  if (← W.truth (← can W "os.chmod" follow [("hasattr(_, '_posix_permissions')", [info])])) = true then
    let m ← W.call "_._posix_permissions(follow_symlinks=_)" [info, follow]
    tryX (do_ W "os.chmod(_, _, follow_symlinks=_)" [target, m, follow]) (on W "NotImplementedError" fun _ => return ())
  else return ()
/-- Lib/pathlib/__init__.py:807-817 -/
def copyFlags (info target follow : O) : M U O Unit := do
  if (← W.truth (← can W "os.chflags" follow [("hasattr(_, '_bsd_flags')", [info]), ("hasattr(os, 'chflags')", [])])) = true then
    let f ← W.call "_._bsd_flags(follow_symlinks=_)" [info, follow]
    tryX (do_ W "os.chflags(_, _, follow_symlinks=_)" [target, f, follow]) (on W "OSError" fun e => do if (← errnoIn W [95] e) = false then raise e else return ())
  else return ()
/-- Lib/pathlib/__init__.py:761-817 -/
def copyInfo (n : Nat) : O × O × Option O → M U O Unit := fun (info, target, follow) => do
  copyTimes W info target (follow.getD (W.bool true))
  copyXattrs W n info target (follow.getD (W.bool true))
  copyMode W info target (follow.getD (W.bool true))
  copyFlags W info target (follow.getD (W.bool true))

/-! ### What they do -/

/-- The path and the entry (None if it is left out) are kept, and both stat results are None. -/
def InfoInitIs (a : O × O × Option O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  then! W.setattr "_path" a.1 a.2.1; then! W.setattr "_entry" a.1 (a.2.2.getD W.none); then! W.setattr "_stat_result" a.1 W.none; Go h (W.setattr "_lstat_result" a.1 W.none) s k
theorem infoInit_only : Only (fun a s R => InfoInitIs W a s (Ret R) (Err R)) (infoInit W) := by same_steps InfoInitIs infoInit []
/-- '<WindowsPath.info>' where `os.name` is 'nt', else '<PosixPath.info>'; the object is not looked at. -/
def InfoReprIs (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := after nt := W.test "os.name == 'nt'" []; gives (W.s (if nt = true then "<WindowsPath.info>" else "<PosixPath.info>"))
theorem infoRepr_only : Only (fun _ s R => InfoReprIs W s (Ret R) (Err R)) (infoRepr W) := by
  intro a s R; rw [run_iff]; unfold InfoReprIs infoRepr; push []; nx; split <;> rfl
/-- The kept result if it is true. Else the system is asked for the kept path and the result is kept; for an OSError or ValueError the mark `_STAT_RESULT_ERROR` is kept, and the exception goes on. -/
def KeepStatIs (slot fn : String) (self : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let failed (e : O) (s : U) : Prop := then! W.setattr slot self (noStat W); h e s
  after r := W.attr slot self; after b := W.truth r; if b = true then Go h (W.attr slot self) s k else
  Go (ExcAny W statErrors failed h) (W.attr "_path" self) s fun p s => Go (ExcAny W statErrors failed h) (W.call fn [p]) s fun r s => Go (ExcAny W statErrors failed h) (W.setattr slot self r) s fun _ s => Go h (W.attr slot self) s k
theorem keepStat_is {n f : String} {a : O} {s : U} {k : O → U → Prop} {h : O → U → Prop} : Tries (keepStat W n f a s) k h ↔ KeepStatIs W n f a s k h := by
  unfold keepStat KeepStatIs; push []; nx; nx; rename_i b _; cases b <;> simp only [ite_true, ite_false, Bool.false_eq_true, Bool.true_eq_false]
/-- With an entry the stat of the entry. Else the result of `os.stat`, or of `os.lstat` if links are not followed; each is asked for only until there is one. -/
def InfoStatIs (a : O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let f := a.2.getD (W.bool true)
  after e := W.attr "_entry" a.1; after b := W.truth e; if b = true then after e := W.attr "_entry" a.1; Go h (W.call "_.stat(follow_symlinks=_)" [e, f]) s k else
  after b := W.truth f; if b = true then KeepStatIs W "_stat_result" "os.stat(_)" a.1 s k h else KeepStatIs W "_lstat_result" "os.lstat(_)" a.1 s k h
theorem infoStat_only : Only (fun a s R => InfoStatIs W a s (Ret R) (Err R)) (infoStat W) := by same_steps InfoStatIs infoStat [keepStat_is]
/-- False if the slot has the mark of a failure; False if `_stat` raises OSError or ValueError; else `use` of the stat result -/
def WithStatIs (slot : String) (self f : O) (use : O → U → (O → U → Prop) → Prop) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after r := W.attr slot self; if W.same r (noStat W) = true then gives (W.bool false) else
  Go (ExcAny W statErrors (fun _ s => gives (W.bool false)) h) (W.call "_._stat(follow_symlinks=_)" [self, f]) s fun st s => use st s k
theorem withStat_is {n : String} {a f : O} {m : O → M U O O} {use : O → U → (O → U → Prop) → Prop} {s : U} {k : O → U → Prop} {h : O → U → Prop} (H : ∀ x s k, use x s k ↔ Tries (m x s) k h) :
    Tries (withStat W n a f m s) k h ↔ WithStatIs W n a f use s k h := by unfold withStat WithStatIs; push [H]
/-- With an entry True if links are not followed. Else whether the stat, or the lstat if links are not followed, can be had: a failure that is known already is not tried again. -/
def InfoExistsIs (a : O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let f := a.2.getD (W.bool true)
  let look (s : U) : Prop := after b := W.truth f; WithStatIs W (if b = true then "_stat_result" else "_lstat_result") a.1 f (fun _ s k => gives (W.bool true)) s k h
  after e := W.attr "_entry" a.1; after b := W.truth e; if b = true then after b := W.truth f; if b = false then gives (W.bool true) else look s else look s
theorem infoExists_only : Only (fun a s R => InfoExistsIs W a s (Ret R) (Err R)) (infoExists W) := by
  have H (h : O → U → Prop) (x : O) (s : U) (k : O → U → Prop) : k (W.bool true) s ↔ Tries ((pure (W.bool true) : M U O O) s) k h := tries_pure.symm
  same_steps InfoExistsIs infoExists []; nx; nx; rename_i b _; cases b
  · simp only [ite_false, Bool.false_eq_true, tries_pure]; nx; split <;> exact (withStat_is W (H _)).symm
  · simp only [ite_true, tries_bind, tries_pure]; nx; rename_i b _; cases b <;> simp only [Bool.not_false, Bool.not_true, ite_true, ite_false, Bool.false_eq_true, Bool.true_eq_false]
    nx; split <;> exact (withStat_is W (H _)).symm
/-- With an entry its own method, where an OSError is False. Else the test of the mode of the stat, or of the lstat if links are not followed; False if there is none. -/
def InfoKindIs (own test : String) (a : O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let f := a.2.getD (W.bool true)
  let no : O → U → Prop := Exc W "OSError" (fun _ s => gives (W.bool false)) h
  after e := W.attr "_entry" a.1; after b := W.truth e; if b = true then Go no (W.attr "_entry" a.1) s fun e s => Go no (W.call own [e, f]) s k else
  after b := W.truth f; WithStatIs W (if b = true then "_stat_result" else "_lstat_result") a.1 f (fun st s k => after m := W.attr "st_mode" st; Go h (W.call test [m]) s k) s k h
theorem infoKind_only (own test : String) : Only (fun a s R => InfoKindIs W own test a s (Ret R) (Err R)) (infoKind W own test) := by
  same_steps InfoKindIs infoKind []; nx; nx; split
  · rfl
  · nx; split <;> exact (withStat_is W fun _ _ _ => by push []).symm
/-- With an entry its `is_symlink()`, where an OSError is False. Else whether the mode of the lstat is that of a link; False if there is none. -/
def InfoSymlinkIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let no : O → U → Prop := Exc W "OSError" (fun _ s => gives (W.bool false)) h
  after e := W.attr "_entry" a; after b := W.truth e; if b = true then Go no (W.attr "_entry" a) s fun e s => Go no (W.call "_.is_symlink()" [e]) s k else
  WithStatIs W "_lstat_result" a (W.bool false) (fun st s k => after m := W.attr "st_mode" st; Go h (W.call "S_ISLNK(_)" [m]) s k) s k h
theorem infoSymlink_only : Only (fun a s R => InfoSymlinkIs W a s (Ret R) (Err R)) (infoSymlink W) := by
  same_steps InfoSymlinkIs infoSymlink []; nx; nx; split
  · rfl
  · exact (withStat_is W fun _ _ _ => by push []).symm
/-- `S_IMODE` of the mode of the stat result -/
def InfoPermissionsIs (a : O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := after st := W.call "_._stat(follow_symlinks=_)" [a.1, a.2.getD (W.bool true)]; after m := W.attr "st_mode" st; Go h (W.call "S_IMODE(_)" [m]) s k
theorem infoPermissions_only : Only (fun a s R => InfoPermissionsIs W a s (Ret R) (Err R)) (infoPermissions W) := by same_steps InfoPermissionsIs infoPermissions []
/-- The pair of the device and the inode of one stat result -/
def InfoFileIdIs (a : O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after st := W.call "_._stat(follow_symlinks=_)" [a.1, a.2.getD (W.bool true)]; after d := W.attr "st_dev" st; after i := W.attr "st_ino" st; gives (W.tup [d, i])
theorem infoFileId_only : Only (fun a s R => InfoFileIdIs W a s (Ret R) (Err R)) (infoFileId W) := by same_steps InfoFileIdIs infoFileId []
/-- This field of the stat result -/
def InfoFieldIs (field : String) (a : O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := after st := W.call "_._stat(follow_symlinks=_)" [a.1, a.2.getD (W.bool true)]; Go h (W.attr field st) s k
theorem infoField_only (field : String) : Only (fun a s R => InfoFieldIs W field a s (Ret R) (Err R)) (infoField W field) := by same_steps InfoFieldIs infoField []
/-- An OSError with one of these numbers goes to `g`, any other to `h`. -/
def ErrnoIs (l : List Int) (g h : O → U → Prop) : O → U → Prop := Exc W "OSError" (fun e s => after n := W.attr "errno" e; if (l.any fun i => W.same n (W.int i)) = true then g e s else h e s) h
theorem errno_is {α : Type} {m : M U O α} {l : List Int} {v : α} {s : U} {k : α → U → Prop} {h : O → U → Prop} :
    Tries (tryX m (on W "OSError" fun e => do if (← errnoIn W l e) = false then raise e else return v) s) k h ↔ Go (ErrnoIs W l (fun _ s => k v s) h) m s k := by
  unfold ErrnoIs errnoIn; push []; refine tries_congr (fun _ _ => Iff.rfl) fun _ _ => ?_
  split
  · nx; split
    · rename_i x; simp only [x, Bool.false_eq_true, ite_false]
    · rename_i x; rw [Bool.not_eq_false] at x; simp only [x, ite_true]
  · rfl
/-- The pair of each name that `os.listxattr` gives and its value. An OSError of any of the calls with EPERM, ENOTSUP, ENODATA, EINVAL or EACCES gives [], any other goes on. -/
def InfoXattrsIs (a : O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let f := a.2.getD (W.bool true)
  let h := ErrnoIs W xattrErrnos (fun _ s => gives (W.lst [])) h
  after p := W.attr "_path" a.1; after l := W.call "os.listxattr(_, follow_symlinks=_)" [p, f]; after l := W.items l;
  Each (fun r x s k => after p := W.attr "_path" a.1; after v := W.call "os.getxattr(_, _, follow_symlinks=_)" [p, x, f]; gives (r ++ [W.tup [x, v]])) l [] s fun r s => gives (W.lst r)
theorem infoXattrs_only : Only (fun a s R => InfoXattrsIs W a s (Ret R) (Err R)) (infoXattrs W) := by
  intro ⟨a, b⟩ s R; rw [run_iff]; unfold InfoXattrsIs infoXattrs; dsimp only; rw [errno_is]; push []; nx; nx; nx; each []
/-- Each of the tests in turn, and then whether links are followed or the system function can be told not to; the first that fails ends it. The value is that of `and` and `or`, so its truth is asked for once more. -/
def CanIs (fn : String) (f : O) : List (String × List O) → U → (O → U → Prop) → (O → U → Prop) → Prop
  | [], s, k, h => after b := W.truth f; if b = true then gives f else after b := W.test "_ in os.supports_follow_symlinks" [W.glob fn]; gives (W.bool b)
  | t :: r, s, k, h => after b := W.test t.1 t.2; if b = true then CanIs fn f r s k h else gives (W.bool false)
theorem can_is {fn : String} {f : O} {h : O → U → Prop} {k : O → U → Prop} : ∀ {l : List (String × List O)} {s : U}, Tries (can W fn f l s) k h ↔ CanIs W fn f l s k h
  | [], s => by unfold can CanIs; push []
  | t :: r, s => by unfold can CanIs; push [can_is]
/-- Four parts, each only if the source has the methods for it, the system has the function, and links are followed or the function can do without: both times in one call; each extended attribute, where an OSError with
EPERM, ENOTSUP, ENODATA, EINVAL or EACCES is passed over; then the permissions, where NotImplementedError is passed over; and the flags, where an OSError with ENOTSUP is. -/
def CopyInfoIs (n : Nat) (a : O × O × Option O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (info, target, f) := a
  let f := f.getD (W.bool true)
  let flags (s : U) : Prop := CanIs W "os.chflags" f [("hasattr(_, '_bsd_flags')", [info]), ("hasattr(os, 'chflags')", [])] s (fun b s => after b := W.truth b; if b = true then
      after x := W.call "_._bsd_flags(follow_symlinks=_)" [info, f]; Go (ErrnoIs W [95] (fun _ s => gives ()) h) (W.call "os.chflags(_, _, follow_symlinks=_)" [target, x, f]) s fun _ s => gives ()
    else gives ()) h
  let mode (s : U) : Prop := CanIs W "os.chmod" f [("hasattr(_, '_posix_permissions')", [info])] s (fun b s => after b := W.truth b; if b = true then
      after x := W.call "_._posix_permissions(follow_symlinks=_)" [info, f]; Go (Exc W "NotImplementedError" (fun _ s => flags s) h) (W.call "os.chmod(_, _, follow_symlinks=_)" [target, x, f]) s fun _ s => flags s
    else flags s) h
  let xattrs (s : U) : Prop := CanIs W "os.setxattr" f [("hasattr(_, '_xattrs')", [info]), ("hasattr(os, 'setxattr')", [])] s (fun b s => after b := W.truth b; if b = true then
      after l := W.call "_._xattrs(follow_symlinks=_)" [info, f];
      For W h (fun (_ : Unit) x s k => after x := W.pair x; Go (ErrnoIs W xattrErrnos (fun _ s => gives ()) h) (W.call "os.setxattr(_, _, _, follow_symlinks=_)" [target, x.1, x.2, f]) s fun _ s => gives ()) l n () s fun _ s => mode s
    else mode s) h
  CanIs W "os.utime" f [("hasattr(_, '_access_time_ns')", [info]), ("hasattr(_, '_mod_time_ns')", [info])] s (fun b s => after b := W.truth b; if b = true then
      after t := W.call "_._access_time_ns(follow_symlinks=_)" [info, f]; after m := W.call "_._mod_time_ns(follow_symlinks=_)" [info, f];
      then! W.call "os.utime(_, ns=_, follow_symlinks=_)" [target, W.tup [t, m], f]; xattrs s
    else xattrs s) h
theorem copyInfo_only (n : Nat) : Only (fun a s R => CopyInfoIs W n a s (Ret R) (Err R)) (copyInfo W n) := by
  have F (t f : O) (h : O → U → Prop) (l : O) (s : U) (k : Unit → U → Prop) := for_iff (W := W) (h := h)
    (step := fun (_ : Unit) x s k => after x := W.pair x; Go (ErrnoIs W xattrErrnos (fun _ s => gives ()) h) (W.call "os.setxattr(_, _, _, follow_symlinks=_)" [t, x.1, x.2, f]) s fun _ s => gives ())
    (body := fun _ x => do
      let x ← W.pair x
      tryX (do_ W "os.setxattr(_, _, _, follow_symlinks=_)" [t, x.1, x.2, f]) (on W "OSError" fun e => do if (← errnoIn W xattrErrnos e) = false then raise e else return ()))
    (fun _ _ _ _ => by rw [tries_bind]; simp only [errno_is]; push []) l n () s k
  intro ⟨a, b, c⟩ s R; rw [run_iff]; unfold CopyInfoIs copyInfo
  simp only [copyTimes, copyXattrs, copyMode, copyFlags, tries_bind, tries_ite, tries_pure, can_is, errno_is, ← F]; push []
end
end PyLean.TextLibs.Pl
