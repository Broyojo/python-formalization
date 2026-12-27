import PyLean.TextLibs.Sh.Tree

/-! What the functions of Lib/shutil.py:545-965 do: every step in its order, after a value (`k`) and after an exception (`h`). Each statement holds for only one function. -/

namespace PyLean.TextLibs.Sh

open PyLean
open PyLean.CoreLibs.Cli (raise tryX finallyX Tries tries_congr cs)

section
variable {U O α : Type} (W : World U O)

/-- One entry. A symlink (on Windows not a junction): with `symlinks` the same link is made at the target and the stat copied without following; else one whose target does not exist is left out if that is asked
for. Any other, and what is no link: a directory goes to a nested `copytree` with the same options, all else to the copy function. -/
def EntryStep (entry srcname dstname srcobj : O) (p : Opts O) (s : U) (k : U → Prop) (h : O → U → Prop) : Prop :=
  let plain (s : U) : Prop := Asks W h "_.is_dir()" [entry] s fun b s =>
    if b = true then Do W h "copytree(_, _, _, _, _, _, _)" [srcobj, dstname, p.symlinks, p.ignore, p.copy, p.dangling, p.exist] s k else Do W h "_(_, _)" [p.copy, srcobj, dstname] s k
  let link (s : U) : Prop := Go h (W.call "os.readlink(_)" [srcname]) s fun to s => Go h (W.truth p.symlinks) s fun b s =>
    if b = true then Do W h "os.symlink(_, _)" [to, dstname] s fun s => Go h (W.truth p.symlinks) s fun b s => Do W h "copystat(_, _, follow_symlinks=_)" [srcobj, dstname, W.bool (!b)] s k
    else Asks W h "os.path.exists(_)" [to] s fun b s => if b = true then plain s else Go h (W.truth p.dangling) s fun b s => if b = true then k s else plain s
  Asks W h "_.is_symlink()" [entry] s fun b s => if b = false then plain s else Go h (W.test "os.name == 'nt'" []) s fun b s => if b = true then
      Go h (W.call "_.stat(follow_symlinks=_)" [entry, W.bool false]) s fun st s => Go h (W.attr "st_reparse_tag" st) s fun t s => Go h (W.call "stat.IO_REPARSE_TAG_MOUNT_POINT" []) s fun m s =>
      Go h (W.test "_ == _" [t, m]) s fun b s => if b = true then plain s else link s
    else link s
theorem entry_is {entry a b c : O} {p : Opts O} {s : U} {k : Unit → U → Prop} {h : O → U → Prop} : Tries (copyEntry W entry a b c p s) k h ↔ EntryStep W entry a b c p s (k ()) h := by
  unfold copyEntry EntryStep nested; push [Bool.false_eq_true, ite_false, Bool.not_eq_true', Bool.not_eq_false']
  constructor <;> intro x <;> refine (tries_congr (fun b s => ?_) fun _ _ => Iff.rfl).1 x <;> nx
  all_goals split
  all_goals first | rfl | skip
  all_goals nx; split
  all_goals first | rfl | skip
  all_goals nx; nx; nx; nx
  all_goals rename_i b _; cases b <;> simp
/-- An entry whose name is in what `ignore` gave is left out. Of an Error the reasons in its first argument are added to the errors, of another OSError one with both names and its text; other exceptions end the copy. -/
def PassStep (src dst : O) (ignored : Option O) (useEntry : Bool) (p : Opts O) (h : O → U → Prop) (errors : List O) (entry : O) (s : U) (k : List O → U → Prop) : Prop :=
  let go (s : U) : Prop := Go h (W.attr "name" entry) s fun n s => Go h (W.call "os.path.join(_, _)" [src, n]) s fun a s => Go h (W.attr "name" entry) s fun n s => Go h (W.call "os.path.join(_, _)" [dst, n]) s fun b s =>
    EntryStep W entry a b (if useEntry = true then entry else a) p s (k errors) (Exc W "Error" (fun e s => Go h (W.attr "args" e) s fun l s => Go h (W.call "_[_]" [l, W.int 0]) s fun l s => Go h (W.items l) s fun l s => k (errors ++ l) s)
      (Exc W "OSError" (fun e s => Go h (W.text e) s fun t s => k (errors ++ [W.tup [a, b, W.str t]]) s) h))
  Go h (W.attr "name" entry) s fun n s => match ignored with | none => go s | some l => Go h (W.test "_ in _" [n, l]) s fun b s => if b = true then k errors s else go s
theorem pass_is {src dst : O} {i : Option O} {u : Bool} {p : Opts O} {h : O → U → Prop} (l : List O) (e : O) (s : U) (k : List O → U → Prop) : PassStep W src dst i u p h l e s k ↔ Tries (copyPass W src dst i u p l e s) k h := by
  unfold PassStep copyPass; cases i <;> push [entry_is, Bool.false_eq_true, ite_false]
/-- `ignore` gets the path of the source and all names. The target is made, then each entry copied, with the entry itself as the source if the copy function is `copy2` or `copy`; then the stat of the directory is
copied, and an OSError of that is one more error unless it is one of Windows. With errors, Error with the list of them; else the target. -/
def Copytree_Is (a : List O × O × O × Opts O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := let (entries, src, dst, p) := a
  let go (ignored : Option O) (s : U) : Prop := Do W h "os.makedirs(_, exist_ok=_)" [dst, p.exist] s fun s =>
    Each (PassStep W src dst ignored (W.same p.copy (W.glob "copy2") || W.same p.copy (W.glob "copy")) p h) entries [] s fun errors s =>
    let done (errors : List O) (s : U) : Prop := if errors = [] then k dst s else h (W.exc "Error" [W.lst errors]) s
    Go (Exc W "OSError" (fun e s => Go h (W.call "getattr(_, 'winerror', None)" [e]) s fun w s => if W.isNone w = true then Go h (W.text e) s fun t s => done (errors ++ [W.tup [src, dst, W.str t]]) s else done errors s) h)
      (W.call "copystat(_, _)" [src, dst]) s fun _ s => done errors s
  if W.isNone p.ignore = true then go none s else Go h (W.call "os.fspath(_)" [src]) s fun f s => Each (fun l e s k => Go h (W.attr "name" e) s fun n s => k (l ++ [n]) s) entries [] s fun l s =>
    Go h (W.call "_(_, _)" [p.ignore, f, W.lst l]) s fun i s => go (some i) s
theorem copytree__only : Only (fun a s R => Copytree_Is W a s (Ret R) (Err R)) fun a => copytree_ W a.1 a.2.1 a.2.2.1 a.2.2.2 := by
  intro ⟨l, a, b, p⟩ s R; rw [run_iff]; unfold Copytree_Is copytree_
  have H (i : Option O) (u : Bool) (l l' : List O) (s : U) (k : List O → U → Prop) : Tries (eachX (copyPass W a b i u p) l l' s) k (Err R) ↔ Each (PassStep W a b i u p (Err R)) l l' s k :=
    (each_iff (fun l e s k => pass_is W l e s k) _ _ _ _).symm
  have N (l l' : List O) (s : U) (k : List O → U → Prop) : Tries (eachX (fun l e => do return l ++ [← W.attr "name" e]) l l' s) k (Err R) ↔ Each (fun l e s k => Go (Err R) (W.attr "name" e) s fun n s => k (l ++ [n]) s) l l' s k :=
    (each_iff (fun l e s k => by push []) _ _ _ _).symm
  push [H, N]
/-- The entries are read, the directory closed, and all goes to `_copytree`. -/
def CopytreeIs (a : O × O × Opts O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := let (src, dst, p) := a
  Do W h "sys.audit(_, _, _)" [W.str (cs "shutil.copytree"), src, dst] s fun s => Go h (W.call "os.scandir(_)" [src]) s fun d s => Within W h d s (fun l s =>
    Go h (W.call "_copytree(entries=_, src=_, dst=_, symlinks=_, ignore=_, copy_function=_, ignore_dangling_symlinks=_, dirs_exist_ok=_)" [l, src, dst, p.symlinks, p.ignore, p.copy, p.dangling, p.exist]) s k)
    fun it s k h => Go h (W.call "list(_)" [it]) s k
theorem copytree_only : Only (fun a s R => CopytreeIs W a s (Ret R) (Err R)) fun a => copytree W a.1 a.2.1 a.2.2 := by
  intro ⟨a, b, p⟩ s R; rw [run_iff]; unfold CopytreeIs copytree; push []

/-- S_ISLNK of the mode if that is true, else the masked attributes if they are false, else whether the tag is that of a mount point -/
def IslinkNtIs (st : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  Go h (W.attr "st_mode" st) s fun m s => Go h (W.call "stat.S_ISLNK(_)" [m]) s fun a s => Go h (W.truth a) s fun b s => if b = true then k a s else
  Go h (W.attr "st_file_attributes" st) s fun x s => Go h (W.call "stat.FILE_ATTRIBUTE_REPARSE_POINT" []) s fun y s => Go h (W.call "_ & _" [x, y]) s fun a s => Go h (W.truth a) s fun b s => if b = false then k a s else
  Go h (W.attr "st_reparse_tag" st) s fun x s => Go h (W.call "stat.IO_REPARSE_TAG_MOUNT_POINT" []) s fun y s => Go h (W.test "_ == _" [x, y]) s fun b s => k (W.bool b) s
theorem islinkNt_only : Only (fun a s R => IslinkNtIs W a s (Ret R) (Err R)) (islinkNt W) := by intro a s R; rw [run_iff]; unfold IslinkNtIs islinkNt; push []
def IslinkStIs (st : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := Go h (W.attr "st_mode" st) s fun m s => Go h (W.call "stat.S_ISLNK(_)" [m]) s k
theorem islinkSt_only : Only (fun a s R => IslinkStIs W a s (Ret R) (Err R)) (islinkSt W) := by intro a s R; rw [run_iff]; unfold IslinkStIs islinkSt; push []

/-- An error of `os.walk` goes to `onexc` with its own file name, but for a FileNotFoundError. -/
def WalkErrorIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  Go h (W.test "isinstance(_, FileNotFoundError)" [a.2]) s fun b s => if b = true then k () s else Go h (W.attr "filename" a.2) s fun f s => Do W h "_(_, _, _)" [a.1, W.glob "os.scandir", f, a.2] s (k ())
theorem walkError_only : Only (fun a s R => WalkErrorIs W a s (Ret R) (Err R)) fun a => walkError W a.1 a.2 := by intro a s R; rw [run_iff]; unfold WalkErrorIs walkError tell; push []
/-- One path is removed; what is gone already is passed over; any other OSError goes to `onexc`, and if that returns, the work goes on. -/
def RemoveIs (onexc : O) (func : String) (path : O) (s : U) (k : U → Prop) (h : O → U → Prop) : Prop :=
  Go (Exc W "FileNotFoundError" (fun _ s => k s) (Exc W "OSError" (fun e s => Do W h "_(_, _, _)" [onexc, W.glob func, path, e] s k) h)) (W.call (func ++ "(_)") [path]) s fun _ s => k s
theorem remove_is {x : O} {f : String} {p : O} {s : U} {k : Unit → U → Prop} {h : O → U → Prop} : Tries (remove W x f p s) k h ↔ RemoveIs W x f p s (k ()) h := by unfold remove RemoveIs tell; push []
def NamesStep (onexc : O) (func : String) (dir : O) (h : O → U → Prop) (_ : Unit) (name : O) (s : U) (k : Unit → U → Prop) : Prop :=
  Go h (W.call "os.path.join(_, _)" [dir, name]) s fun p s => RemoveIs W onexc func p s (k ()) h
/-- NotImplementedError with a `dir_fd`. A path that cannot be examined, and a link, go to `onexc` and that is the end. Else `os.walk` gives the directories from the bottom up; in each first the directories are removed,
then the files; last the path itself. -/
def UnsafeIs (n : Nat) (a : O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := let (path, fd, onexc) := a
  if W.isNone fd = false then Fail W h "NotImplementedError" (cs "dir_fd unavailable on this platform") s else
  Go (Exc W "OSError" (fun e s => Do W h "_(_, _, _)" [onexc, W.glob "os.lstat", path, e] s (k ())) h) (W.call "os.lstat(_)" [path]) s fun st s =>
  let h' := Exc W "OSError" (fun e s => Do W h "_(_, _, _)" [onexc, W.glob "os.path.islink", path, e] s (k ())) h
  Asks W h' "_rmtree_islink(_)" [st] s fun b s => if b = true then Fail W h' "OSError" (cs "Cannot call rmtree on a symbolic link") s else
  Go h (W.call "os._walk_symlinks_as_files" []) s fun l s => Go h (W.call "os.walk(_, topdown=_, onerror=_, followlinks=_)" [path, W.bool false, W.clo "onerror" [onexc], l]) s fun it s =>
  For W h (fun (_ : Unit) x s k => Go h (W.triple x) s fun x s => Go h (W.items x.2.1) s fun dirs s => Each (NamesStep W onexc "os.rmdir" x.1 h) dirs () s fun _ s =>
    Go h (W.items x.2.2) s fun files s => Each (NamesStep W onexc "os.unlink" x.1 h) files () s k) it n () s fun _ s => RemoveIs W onexc "os.rmdir" path s (k ()) h
theorem unsafe_only (n : Nat) : Only (fun a s R => UnsafeIs W n a s (Ret R) (Err R)) fun a => rmtreeUnsafe W n a.1 a.2.1 a.2.2 := by
  intro ⟨p, fd, x⟩ s R; rw [run_iff]
  have H (f : String) (d : O) (l : List O) (s : U) (k : Unit → U → Prop) : Tries (eachX (fun (_ : Unit) name => do remove W x f (← W.call "os.path.join(_, _)" [d, name])) l () s) k (Err R) ↔ Each (NamesStep W x f d (Err R)) l () s k :=
    (each_iff (fun _ x s k => by unfold NamesStep; push [remove_is]) _ _ _ _).symm
  unfold UnsafeIs rmtreeUnsafe tell; push [Bool.true_eq_false, Bool.false_eq_true, ite_false, ite_true, remove_is]
  by_cases c : W.isNone fd = false
  · rw [ite_eq_left c, ite_eq_left c]
  · rw [ite_eq_right c, ite_eq_right c]; nx; nx; nx
    split
    · rfl
    · nx; nx
      refine for_iff (fun _ x s k => ?_) _ _ _ _ _
      push [H]

/-! ### With file descriptors -/

theorem tries_push {j : Job O} {s : U × Keep O} {k : Unit → U × Keep O → Prop} {h : O → U × Keep O → Prop} : Tries (push j s) k h ↔ k () (s.1, j :: s.2.1, s.2.2) := by unfold push; push [tries_getC, tries_setC]
theorem tries_now {f : String} {s : U × Keep O} {k : Unit → U × Keep O → Prop} {h : O → U × Keep O → Prop} : Tries (now f s) k h ↔ k () (s.1, s.2.1, f) := by unfold now; push [tries_getC, tries_setC]
/-- One entry of an open directory. A directory (links are not followed) goes on the stack, to be opened from this descriptor; what is gone already is passed over. All else is unlinked by its name and this descriptor;
an error of that goes to `onexc`, but for a FileNotFoundError. -/
def UnlinkStep (onexc topfd path : O) (h : O → U × Keep O → Prop) (_ : Unit) (entry : O) (s : U × Keep O) (k : Unit → U × Keep O → Prop) : Prop :=
  let V := W.with (Keep O)
  Go h (V.attr "name" entry) s fun n s => Go h (V.call "os.path.join(_, _)" [path, n]) s fun full s =>
  let unlink (s : U × Keep O) : Prop :=
    let h := Exc V "FileNotFoundError" (fun _ s => k () s) (Exc V "OSError" (fun e s => Do V h "_(_, _, _, direntry=_, dir_fd=_)" [onexc, V.glob "os.unlink", full, e, entry, topfd] s (k ())) h)
    Go h (V.attr "name" entry) s fun n s => Do V h "os.unlink(_, dir_fd=_)" [n, topfd] s (k ())
  Asks V (Exc V "FileNotFoundError" (fun _ s => k () s) (Exc V "OSError" (fun _ s => unlink s) h)) "_.is_dir(follow_symlinks=_)" [entry, V.bool false] s fun b s =>
    if b = true then k () (s.1, { func := .lstat, fd := topfd, path := full, entry := some entry } :: s.2.1, s.2.2) else unlink s
theorem unlink_is {x t p : O} {h : O → U × Keep O → Prop} (a : Unit) (e : O) (s : U × Keep O) (k : Unit → U × Keep O → Prop) : UnlinkStep W x t p h a e s k ↔ Tries (unlinkPass W x t p a e s) k h := by
  unfold UnlinkStep unlinkPass tellFd; pushV [tries_push, Bool.false_eq_true, ite_false, ite_true]
  exact Iff.rfl
/-- A directory: its stat (for the first path `lstat`, else what the entry knows), then it is opened. If what is open is not the same file, OSError; else its removal goes on the stack. In both cases the closing of the
descriptor goes on the stack, above that. Then its entries are read and gone through. The variable `func` has the name of what is done. -/
def OpenIs (onexc name : O) (j : Job O) (s : U × Keep O) (k : U × Keep O → Prop) (h : O → U × Keep O → Prop) : Prop :=
  let V := W.with (Keep O)
  Go h (match j.entry with | none => V.call "os.lstat(_, dir_fd=_)" [name, j.fd] | some e => V.call "_.stat(follow_symlinks=_)" [e, V.bool false]) s fun st s =>
  Go h (V.call "os.open(_, _, dir_fd=_)" [name, V.glob "os.O_RDONLY | os.O_NONBLOCK", j.fd]) (s.1, s.2.1, "os.open") fun topfd s =>
  let close (s : U × Keep O) : U × Keep O := (s.1, { j with func := .close, fd := topfd } :: s.2.1, s.2.2)
  let h' (e : O) (s : U × Keep O) : Prop := h e (close s)
  Go h' (V.call "os.fstat(_)" [topfd]) (s.1, s.2.1, "os.path.islink") fun st' s => Asks V h' "os.path.samestat(_, _)" [st, st'] s fun b s =>
  if b = false then Fail V h' "OSError" (cs "Cannot call rmtree on a symbolic link") s else
  let s := close (s.1, { j with func := .rmdir } :: s.2.1, s.2.2)
  Go h (V.call "os.scandir(_)" [topfd]) (s.1, s.2.1, "os.scandir") fun d s => Within V h d s (fun l s => Go h (V.items l) s fun l s => Each (UnlinkStep W onexc topfd j.path h) l () s fun _ s => k s)
    fun it s k h => Go h (V.call "list(_)" [it]) s k
theorem open_is {x n : O} {j : Job O} {s : U × Keep O} {k : Unit → U × Keep O → Prop} {h : O → U × Keep O → Prop} : Tries (openDir W x n j s) k h ↔ OpenIs W x n j s (k ()) h := by
  unfold OpenIs openDir openRest
  have H (t p : O) (l : List O) (s : U × Keep O) (k : Unit → U × Keep O → Prop) : Tries (eachX (unlinkPass W x t p) l () s) k h ↔ Each (UnlinkStep W x t p h) l () s k := (each_iff (fun a e s k => unlink_is W a e s k) _ _ _ _).symm
  cases j.entry <;> pushV [tries_push, tries_now, H]
/-- One item is taken off the stack. The descriptor is closed, the directory removed, or it is opened as above. An OSError gets the path as its file name and goes to `onexc` with the function that raised it, the entry
and the descriptor of the parent (None for a close); but a FileNotFoundError does so only for the first path or for a close. -/
def StepIs (onexc : O) (s : U × Keep O) (k : Unit → U × Keep O → Prop) (h : O → U × Keep O → Prop) : Prop :=
  let V := W.with (Keep O)
  match s.2.1 with
  | [] => Fail V h "IndexError" (cs "pop from empty list") s
  | j :: rest =>
    let go (name : O) (s : U × Keep O) : Prop :=
      let report (e : O) (s : U × Keep O) : Prop := Go h (V.setattr "filename" e j.path) s fun _ s =>
        Do V h "_(_, _, _, direntry=_, dir_fd=_)" [onexc, V.glob s.2.2, j.path, e, j.entry.getD V.none, if j.func = .close then V.none else j.fd] s (k ())
      let h := Exc V "FileNotFoundError" (fun e s => if j.entry.isNone = true ∨ s.2.2 = "os.close" then report e s else k () s) (Exc V "OSError" report h)
      match j.func with
      | .close => Do V h "os.close(_)" [j.fd] s (k ())
      | .rmdir => Do V h "os.rmdir(_, dir_fd=_)" [name, j.fd] s (k ())
      | .lstat => OpenIs W onexc name j s (k ()) h
    let s := (s.1, rest, fnName j.func)
    match j.entry with | none => go j.path s | some e => Go h (V.attr "name" e) s go
theorem step_is {x : O} {s : U × Keep O} {k : Unit → U × Keep O → Prop} {h : O → U × Keep O → Prop} : Tries (step W x s) k h ↔ StepIs W x s k h := by
  unfold StepIs step tellFd; pushV [tries_getC]
  rcases s.2.1 with _ | ⟨⟨f, fd, p, e⟩, rest⟩
  · pushV []
  · cases e <;> cases f <;> pushV [tries_getC, tries_setC, open_is] <;> rfl
theorem step_only : Only (fun a s R => StepIs W a s (Ret R) (Err R)) (step W) := by intro a s R; rw [run_iff]; exact (step_is W).symm
/-- A descriptor that is still on the stack is closed, an OSError of that goes to `onexc`; the other items are dropped. -/
def CloseStep (onexc : O) (h : O → U → Prop) (_ : Unit) (j : Job O) (s : U) (k : Unit → U → Prop) : Prop :=
  if j.func = .close then Go (Exc W "OSError" (fun e s => Do W h "_(_, _, _)" [onexc, W.glob "os.close", j.path, e] s (k ())) h) (W.call "os.close(_)" [j.fd]) s fun _ s => k () s else k () s
/-- A path of bytes is decoded. Then steps, from a stack with only this path, until the stack is empty. At the end, also after an exception, the descriptors that are left are closed, the last one first. -/
def SafeIs (n : Nat) (a : O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := let (path, fd, onexc) := a
  let go (path : O) (s : U) : Prop :=
    let rest (k : U → Prop) (s : U × Keep O) : Prop := Each (CloseStep W onexc h) s.2.1 () s.1 fun _ s => k s
    While (W.with (Keep O)) (fun e s => rest (h e) s) (fun (_ : Unit) s k => if s.2.1.isEmpty = true then k (.inr ()) s else StepIs W onexc s (fun _ s => k (.inl ()) s) fun e s => rest (h e) s) n ()
      (s, [{ func := .lstat, fd := fd, path := path, entry := none }], "") fun _ s => rest (k ()) s
  Go h (W.test "isinstance(_, bytes)" [path]) s fun b s => if b = true then Go h (W.call "os.fsdecode(_)" [path]) s go else go path s
theorem safe_only (n : Nat) : Only (fun a s R => SafeIs W n a s (Ret R) (Err R)) fun a => rmtreeSafe W n a.1 a.2.1 a.2.2 := by
  intro ⟨p, fd, x⟩ s R; rw [run_iff]
  have C (l : List (Job O)) (s : U) (h : O → U → Prop) (k : Unit → U → Prop) : Tries (eachX (closeAll W x) l () s) k h ↔ Each (CloseStep W x h) l () s k :=
    (each_iff (fun _ j s k => by unfold CloseStep closeAll tell; push []) _ _ _ _).symm
  unfold SafeIs rmtreeSafe
  have L (p : O) (s : U) := while_iff (W := W.with (Keep O)) (h := fun e s => Each (CloseStep W x (Err R)) s.2.1 () s.1 fun _ s => Err R e s)
    (body := fun (_ : Unit) => do if (← getC).1.isEmpty = true then return .inr () else step W x; return .inl ())
    (step := fun (_ : Unit) s k => if s.2.1.isEmpty = true then k (.inr ()) s else StepIs W x s (fun _ s => k (.inl ()) s) fun e s => Each (CloseStep W x (Err R)) s.2.1 () s.1 fun _ s => Err R e s)
    (fun _ s k => by push [tries_getC, step_is]) n () (s, [{ func := .lstat, fd := fd, path := p, entry := none }], "") fun a s => Each (CloseStep W x (Err R)) s.2.1 () s.1 fun _ s => Ret R a s
  push [tries_within, C, ← L]

/-! ### rmtree and move -/

/-- The exception that is being handled again; RuntimeError if there is none -/
def RaiseIs (_ : Unit) (s : U) (_ : O → U → Prop) (h : O → U → Prop) : Prop := Go h (W.call "sys.exception()" []) s fun e s => if W.isNone e = true then Fail W h "RuntimeError" (cs "No active exception to reraise") s else h e s
theorem raise_only : Only (fun a s R => RaiseIs W a s (Ret R) (Err R)) fun _ => onexcRaise W := by intro a s R; rw [run_iff]; unfold RaiseIs onexcRaise; push []
/-- `onerror(func, path, (type(exc), exc, exc.__traceback__))`, three times None for no exception; ValueError for another number of arguments -/
def OldIs (a : O × List O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  match a.2 with
  | [func, path, exc] => let go (i : List O) (s : U) : Prop := Go h (W.call "_(_, _, _)" [a.1, func, path, W.tup i]) s k
    if W.isNone exc = true then go [W.none, W.none, W.none] s else Go h (W.call "type(_)" [exc]) s fun t s => Go h (W.attr "__traceback__" exc) s fun b s => go [t, exc, b] s
  | l => Fail W h "ValueError" (if l.length < 3 then cs "not enough values to unpack (expected 3, got " ++ cs (toString l.length) ++ cs ")" else cs "too many values to unpack (expected 3, got " ++ cs (toString l.length) ++ cs ")") s
theorem old_only : Only (fun a s R => OldIs W a s (Ret R) (Err R)) fun a => onexcOld W a.1 a.2 := by
  intro ⟨x, l⟩ s R; rw [run_iff]
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩⟩ <;> unfold OldIs onexcOld <;> push []
/-- `onexc(func, path, err)`; the other arguments are dropped. -/
def NewIs (a : O × O × O × O × List (O × O)) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := Go h (W.call "_(_, _, _)" [a.1, a.2.1, a.2.2.1, a.2.2.2.1]) s k
theorem new_only : Only (fun a s R => NewIs W a s (Ret R) (Err R)) fun a => onexcNew W a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2 := by intro a s R; rw [run_iff]; unfold NewIs onexcNew; push []
/-- Which `onexc` the implementation gets: one that does nothing with `ignore_errors`; the given one, without its further arguments unless they are asked for; else one that calls `onerror`; else one that raises -/
def RmtreeIs (a : O × O × O × O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := let (path, ignore, onerror, onexc, fd, kwargs) := a
  let go (f : O) (s : U) : Prop := Do W h "_rmtree_impl(_, _, _)" [path, fd, f] s (k ())
  Do W h "sys.audit(_, _, _)" [W.str (cs "shutil.rmtree"), path, fd] s fun s => Go h (W.truth ignore) s fun b s => if b = true then go (W.glob "onexc: pass") s else
  if W.isNone onexc = true then if W.isNone onerror = true then go (W.glob "onexc: raise") s else go (W.clo "onexc: onerror" [onerror]) s
  else Go h (W.truth kwargs) s fun b s => if b = true then go onexc s else go (W.clo "onexc: onexc" [onexc]) s
theorem rmtree_only : Only (fun a s R => RmtreeIs W a s (Ret R) (Err R)) fun a => rmtree W a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2 := by intro ⟨a, b, c, d, e, f⟩ s R; rw [run_iff]; unfold RmtreeIs rmtree; push []
/-- `basename` of the path without the separators at its end; `altsep` is one too if there is one. -/
def BasenameIs (path : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  Go h (W.call "os.fspath(_)" [path]) s fun p s => Go h (W.call "os.path.sep" []) s fun x s => Go h (W.call "os.path.altsep" []) s fun y s => Go h (W.truth y) s fun b s =>
  Go h (W.call "_ + _" [x, if b = true then y else W.str []]) s fun z s => Go h (W.call "_.rstrip(_)" [p, z]) s fun p s => Go h (W.call "os.path.basename(_)" [p]) s k
theorem basename_only : Only (fun a s R => BasenameIs W a s (Ret R) (Err R)) (basename W) := by intro a s R; rw [run_iff]; unfold BasenameIs basename; push []
/-- What cannot be renamed: a link is made again and the old one unlinked. A directory is copied with its links, then removed; but Error if the target is in the source, and PermissionError if the source is immutable, or
on macOS not writable and not empty. All else is copied by the copy function and then unlinked. An exception of a copy goes on, so nothing is removed then. -/
def ByCopyIs (src dst real copy : O) (s : U) (k : U → Prop) (h : O → U → Prop) : Prop :=
  Asks W h "os.path.islink(_)" [src] s fun b s => if b = true then Go h (W.call "os.readlink(_)" [src]) s fun l s => Do W h "os.symlink(_, _)" [l, real] s fun s => Do W h "os.unlink(_)" [src] s k else
  Asks W h "os.path.isdir(_)" [src] s fun b s => if b = true then
    Asks W h "_destinsrc(_, _)" [src, dst] s fun b s => if b = true then Go h (W.text src) s fun a s => Go h (W.text dst) s fun b s => Fail W h "Error" (cs "Cannot move a directory '" ++ a ++ cs "' into itself '" ++ b ++ cs "'.") s else
    let locked (s : U) : Prop := Go h (W.text src) s fun a s => Go h (W.text src) s fun b s => Fail W h "PermissionError" (cs "Cannot move the non-empty directory '" ++ a ++ cs "': Lacking write permission to '" ++ b ++ cs "'.") s
    let go (s : U) : Prop := Do W h "copytree(_, _, copy_function=_, symlinks=_)" [src, real, copy, W.bool true] s fun s => Do W h "rmtree(_)" [src] s k
    Asks W h "_is_immutable(_)" [src] s fun b s => if b = true then locked s else Asks W h "os.access(_, _)" [src, W.glob "os.W_OK"] s fun b s => if b = true then go s else
    Asks W h "os.listdir(_)" [src] s fun b s => if b = true then Go h (W.test "sys.platform == 'darwin'" []) s fun b s => if b = true then locked s else go s else go s
  else Do W h "_(_, _)" [copy, src, real] s fun s => Do W h "os.unlink(_)" [src] s k
theorem byCopy_is {a b c d : O} {s : U} {k : Unit → U → Prop} {h : O → U → Prop} : Tries (byCopy W a b c d s) k h ↔ ByCopyIs W a b c d s (k ()) h := by
  unfold byCopy ByCopyIs; push [Bool.false_eq_true, ite_false, ite_true]
/-- Into a directory the target is the name of the source in it, and Error if that exists; but if the directory is the source itself and no link, only `rename`, and None. The source is renamed; if that raises OSError
it is copied as above. The real target is given back. -/
def MoveIs (a : O × O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := let (src, dst, copy) := a
  let go (real : O) (s : U) : Prop := Do W (Exc W "OSError" (fun _ s => ByCopyIs W src dst real (copy.getD (W.glob "copy2")) s (k real) h) h) "os.rename(_, _)" [src, real] s (k real)
  let inner (s : U) : Prop := Go h (W.call "_basename(_)" [src]) s fun n s => Go h (W.call "os.path.join(_, _)" [dst, n]) s fun real s => Asks W h "os.path.exists(_)" [real] s fun b s =>
    if b = true then Go h (W.text real) s fun t s => Fail W h "Error" (cs "Destination path '" ++ t ++ cs "' already exists") s else go real s
  Do W h "sys.audit(_, _, _)" [W.str (cs "shutil.move"), src, dst] s fun s => Asks W h "os.path.isdir(_)" [dst] s fun b s => if b = false then go dst s else
  Asks W h "_samefile(_, _)" [src, dst] s fun b s => if b = true then Asks W h "os.path.islink(_)" [src] s fun b s => if b = false then Do W h "os.rename(_, _)" [src, dst] s (k W.none) else inner s else inner s
theorem move_only : Only (fun a s R => MoveIs W a s (Ret R) (Err R)) fun a => move W a.1 a.2.1 a.2.2 := by
  intro ⟨a, b, c⟩ s R; rw [run_iff]; unfold MoveIs move; push [byCopy_is, Bool.false_eq_true, ite_false, Bool.not_eq_true']
/-- Both real paths get a separator at their end if they have none, then whether the target starts with the source. -/
def SepIs (p : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  Go h (W.call "os.path.sep" []) s fun x s => Asks W h "_.endswith(_)" [p, x] s fun b s => if b = true then k p s else Go h (W.call "os.path.sep" []) s fun x s => Go h (W.call "_ += _" [p, x]) s k
def DestinsrcIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  Go h (W.call "os.path.realpath(_)" [a.1]) s fun x s => Go h (W.call "os.path.realpath(_)" [a.2]) s fun y s => SepIs W x s (fun x s => SepIs W y s (fun y s => Go h (W.call "_.startswith(_)" [y, x]) s k) h) h
theorem destinsrc_only : Only (fun a s R => DestinsrcIs W a s (Ret R) (Err R)) fun a => destinsrc W a.1 a.2 := by
  intro a s R; rw [run_iff]; unfold DestinsrcIs destinsrc
  have H (p : O) (s : U) (k : O → U → Prop) : Tries (withSep W p s) k (Err R) ↔ SepIs W p s k (Err R) := by unfold withSep SepIs; push []
  push [H]
/-- Whether the stat has flags and they are one of the two; an equal object that is the same one is not compared. -/
def ImmutableIs (src : O) (s : U) (k : Bool → U → Prop) (h : O → U → Prop) : Prop :=
  Go h (W.call "_stat(_)" [src]) s fun st s => Go h (W.call "stat.UF_IMMUTABLE" []) s fun a s => Go h (W.call "stat.SF_IMMUTABLE" []) s fun b s => Go h (W.test "hasattr(_, 'st_flags')" [st]) s fun t s => if t = false then k false s else
  Go h (W.attr "st_flags" st) s fun f s => if W.same a f = true then k true s else Go h (W.test "_ == _" [a, f]) s fun t s => if t = true then k true s else if W.same b f = true then k true s else Go h (W.test "_ == _" [b, f]) s k
theorem immutable_only : Only (fun a s R => ImmutableIs W a s (Ret R) (Err R)) (isImmutable W) := by intro a s R; rw [run_iff]; unfold ImmutableIs isImmutable; push []
end
end PyLean.TextLibs.Sh
