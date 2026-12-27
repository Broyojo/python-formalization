import PyLean.TextLibs.Tf.FileSpec

/-! What SpooledTemporaryFile and TemporaryDirectory of Lib/tempfile.py do -/

namespace PyLean.TextLibs.Tf

open PyLean PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (raise tryX finallyX Tries tries_ok tries_error tries_congr cs)

section
variable {U O : Type} (W : World U O)
/-- For a mode with a b a BytesIO, else a TextIOWrapper of one with the encoding that `io.text_encoding` makes, errors and newline. Then the size, that it is not rolled over, and the arguments for the real file, with that encoding. -/
def SpoolInitIs (a : Args O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := let (p, self, size) := a
  let rest (enc : O) (s : U) : Prop := Go h (W.setattr "_max_size" self size) s fun _ s => Go h (W.setattr "_rolled" self (W.bool false)) s fun _ s =>
    Go h (W.setattr "_TemporaryFileArgs" self (W.clo "{'mode': _, 'buffering': _, 'suffix': _, 'prefix': _, 'encoding': _, 'newline': _, 'dir': _, 'errors': _}" [p.mode, p.buffering, p.suf, p.pre, enc, p.newline, p.dir, p.errors])) s fun _ s => k () s
  Go h (W.test "_ in _" [W.str (cs "b"), p.mode]) s fun b s => if b = true then Go h (W.call "_io.BytesIO()" []) s fun f s => Go h (W.setattr "_file" self f) s fun _ s => rest p.encoding s
  else Go h (W.call "_io.text_encoding(_)" [p.encoding]) s fun enc s => Go h (W.call "_io.BytesIO()" []) s fun b s => Go h (W.call "_io.TextIOWrapper(_, encoding=_, errors=_, newline=_)" [b, enc, p.errors, p.newline]) s fun f s =>
    Go h (W.setattr "_file" self f) s fun _ s => rest enc s
theorem spoolInit_only : Only (fun a s R => SpoolInitIs W a s (Ret R) (Err R)) fun a => spoolInit W a.1 a.2.1 a.2.2 := by intro ⟨a, b, c⟩ s R; rw [run_iff]; unfold SpoolInitIs spoolInit; pusht []
/-- `rollover`, if it is not rolled over, the size is not false, and the position is more than the size -/
def CheckIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := let (self, file) := a
  Go h (W.attr "_rolled" self) s fun r s => Go h (W.truth r) s fun r s => if r = true then k () s else Go h (W.attr "_max_size" self) s fun m s => Go h (W.truth m) s fun b s => if b = true then
    Go h (W.call "_.tell()" [file]) s fun t s => Go h (W.test "_ > _" [t, m]) s fun b s => if b = true then Do W h "_.rollover()" [self] s (k ()) else k () s else k () s
theorem check_only : Only (fun a s R => CheckIs W a s (Ret R) (Err R)) fun a => spoolCheck W a.1 a.2 := by intro ⟨a, b⟩ s R; rw [run_iff]; unfold CheckIs spoolCheck; pusht []
/-- Once: a file is made with the arguments that are kept, and takes the place of the old one; the arguments go. The new file gets all that the old one has, a text file through its buffer, from the detached buffer of the old one, and the position that
the old one had before that. It is rolled over only after that. -/
def RollIs (self : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  Go h (W.attr "_rolled" self) s fun r s => Go h (W.truth r) s fun r s => if r = true then k () s else Go h (W.attr "_file" self) s fun file s => Go h (W.attr "_TemporaryFileArgs" self) s fun a s => Go h (W.call "TemporaryFile(**_)" [a]) s fun new s =>
  Go h (W.setattr "_file" self new) s fun _ s => Do W h "del _._TemporaryFileArgs" [self] s fun s => Go h (W.call "_.tell()" [file]) s fun pos s =>
  let done (s : U) : Prop := Do W h "_.seek(_, _)" [new, pos, W.int 0] s fun s => Go h (W.setattr "_rolled" self (W.bool true)) s fun _ s => k () s
  Go h (W.test "hasattr(_, 'buffer')" [new]) s fun b s => if b = true then Go h (W.attr "buffer" new) s fun b s => Go h (W.call "_.detach()" [file]) s fun d s => Go h (W.call "_.getvalue()" [d]) s fun v s => Do W h "_.write(_)" [b, v] s done
  else Go h (W.call "_.getvalue()" [file]) s fun v s => Do W h "_.write(_)" [new, v] s done
theorem roll_only : Only (fun a s R => RollIs W a s (Ret R) (Err R)) (rollover W) := by intro a s R; rw [run_iff]; unfold RollIs rollover; pusht []
/-- ValueError for a closed file, else the object itself -/
def SpoolEnterIs (self : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := Go h (W.attr "_file" self) s fun f s => Go h (W.attr "closed" f) s fun c s => Go h (W.truth c) s fun c s => if c = true then Fail W h "ValueError" (cs "Cannot enter context with closed file") s else k self s
theorem spoolEnter_only : Only (fun a s R => SpoolEnterIs W a s (Ret R) (Err R)) (spoolEnter W) := by intro a s R; rw [run_iff]; unfold SpoolEnterIs spoolEnter; pusht []
/-- Nothing for a closed one; else a ResourceWarning with its repr, two levels up, then `close` -/
def SpoolDelIs (self : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := Go h (W.attr "closed" self) s fun c s => Go h (W.truth c) s fun c s => if c = true then k () s else Go h (W.repr self) s fun r s =>
  Do W h "_warnings.warn(_, _, stacklevel=_, source=_)" [W.str (cs "Unclosed file " ++ r), W.glob "ResourceWarning", W.int 2, self] s fun s => Do W h "_.close()" [self] s (k ())
theorem spoolDel_only : Only (fun a s R => SpoolDelIs W a s (Ret R) (Err R)) (spoolDel W) := by intro a s R; rw [run_iff]; unfold SpoolDelIs spoolDel; pusht []
/-- One call of the present file with the arguments as they are; its value -/
def PassIs (n : String) (a : O × List O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := Go h (W.attr "_file" a.1) s fun f s => Go h (W.call n (f :: a.2)) s k
theorem pass_only (n : String) : Only (fun a s R => PassIs W n a s (Ret R) (Err R)) fun a => passOn W n a.1 a.2 := by intro ⟨a, b⟩ s R; rw [run_iff]; unfold PassIs passOn; pusht []
/-- One call of the present file without arguments; None -/
def NoneIs (n : String) (a : O × List O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := Go h (W.attr "_file" a.1) s fun f s => Do W h n [f] s (k ())
theorem none_only (n : String) : Only (fun a s R => NoneIs W n a s (Ret R) (Err R)) fun a => passNone W n a.1 a.2 := by intro ⟨a, b⟩ s R; rw [run_iff]; unfold NoneIs passNone; pusht []
/-- The attribute of the present file -/
def AttrIs (n : String) (self : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := Go h (W.attr "_file" self) s fun f s => Go h (W.attr n f) s k
theorem attr_only (n : String) : Only (fun a s R => AttrIs W n a s (Ret R) (Err R)) (fileAttr W n) := by intro a s R; rw [run_iff]; unfold AttrIs fileAttr; pusht []
/-- `rollover`, then the number of the file that is there now -/
def FilenoIs (self : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := Do W h "_.rollover()" [self] s fun s => Go h (W.attr "_file" self) s fun f s => Go h (W.call "_.fileno()" [f]) s k
theorem fileno_only : Only (fun a s R => FilenoIs W a s (Ret R) (Err R)) (spoolFileno W) := by intro a s R; rw [run_iff]; unfold FilenoIs spoolFileno; pusht []
/-- The mode of the file; if there is an AttributeError, that of the arguments that are kept -/
def ModeIs (self : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  AttrIs W "mode" self s k (Exc W "AttributeError" (fun _ s => Go h (W.attr "_TemporaryFileArgs" self) s fun a s => Go h (W.call "_[_]" [a, W.str (cs "mode")]) s k) h)
theorem mode_only : Only (fun a s R => ModeIs W a s (Ret R) (Err R)) (spoolMode W) := by intro a s R; rw [run_iff]; unfold ModeIs AttrIs spoolMode fileAttr; pusht []
/-- The name of the file, or None if there is an AttributeError -/
def NameIs (self : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := AttrIs W "name" self s k (Exc W "AttributeError" (fun _ s => k W.none s) h)
theorem name_only : Only (fun a s R => NameIs W a s (Ret R) (Err R)) (spoolName W) := by intro a s R; rw [run_iff]; unfold NameIs AttrIs spoolName fileAttr; pusht []
/-- None: `truncate()` of the file. Else `rollover` first if the size is more than the largest one, then `truncate(size)` of the file that is there now. -/
def TruncateIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := let (self, size) := a
  let cut (s : U) : Prop := Go h (W.attr "_file" self) s fun f s => Go h (W.call "_.truncate(_)" [f, size]) s k
  if W.isNone size = true then Go h (W.attr "_file" self) s fun f s => Go h (W.call "_.truncate()" [f]) s k else
  Go h (W.attr "_max_size" self) s fun m s => Go h (W.test "_ > _" [size, m]) s fun b s => if b = true then Do W h "_.rollover()" [self] s cut else cut s
theorem truncate_only : Only (fun a s R => TruncateIs W a s (Ret R) (Err R)) fun a => spoolTruncate W a.1 a.2 := by intro ⟨a, b⟩ s R; rw [run_iff]; unfold TruncateIs spoolTruncate; pusht []
/-- `write` of the file, then `_check` with that file; the value of the first -/
def WriteIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := Go h (W.attr "_file" a.1) s fun f s => Go h (W.call "_.write(_)" [f, a.2]) s fun r s => Do W h "_._check(_)" [a.1, f] s (k r)
theorem write_only : Only (fun a s R => WriteIs W a s (Ret R) (Err R)) fun a => spoolWrite W a.1 a.2 := by intro ⟨a, b⟩ s R; rw [run_iff]; unfold WriteIs spoolWrite; pusht []
/-- `writelines` of the file for a largest size of 0 and for one that is rolled over. Else `write` for each line; as soon as it is rolled over, the rest of the iterator goes to `writelines` of the file that is there now. None if that does not happen. -/
def LinesIs (n : Nat) (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := let (self, lines) := a
  let all (x : O) (s : U) (k : O → U → Prop) : Prop := Go h (W.attr "_file" self) s fun f s => Go h (W.call "_.writelines(_)" [f, x]) s k
  let each (s : U) : Prop := Go h (W.call "iter(_)" [lines]) s fun it s => Go h (W.call "iter(_)" [it]) s fun it' s => While W h (fun (_ : Unit) s (k : Unit ⊕ O → U → Prop) => Go h (W.next it') s fun x s => match x with
    | none => k (.inr W.none) s
    | some x => Do W h "_.write(_)" [self, x] s fun s => Go h (W.attr "_rolled" self) s fun r s => Go h (W.truth r) s fun r s => if r = true then all it s fun v s => k (.inr v) s else k (.inl ()) s) n () s k
  Go h (W.attr "_max_size" self) s fun m s => Go h (W.test "_ == _" [m, W.int 0]) s fun b s => if b = true then all lines s k else Go h (W.attr "_rolled" self) s fun r s => Go h (W.truth r) s fun r s => if r = true then all lines s k else each s
theorem lines_only (n : Nat) : Only (fun a s R => LinesIs W n a s (Ret R) (Err R)) fun a => spoolWritelines W n a.1 a.2 := by
  intro ⟨a, b⟩ s R; rw [run_iff]; unfold LinesIs spoolWritelines; pusht []
  have L (it it' : O) (s : U) := while_iff (W := W) (h := Err R) (body := linePass W a it it') (step := fun (_ : Unit) s (k : Unit ⊕ O → U → Prop) => Tries (W.next it' s) (fun x s => match x with
    | none => k (.inr W.none) s
    | some x => Tries (W.call "_.write(_)" [a, x] s) (fun _ s => Tries (W.attr "_rolled" a s) (fun r s => Tries (W.truth r s) (fun r s => if r = true then
        Tries (W.attr "_file" a s) (fun f s => Tries (W.call "_.writelines(_)" [f, it] s) (fun v s => k (.inr v) s) (Err R)) (Err R) else k (.inl ()) s) (Err R)) (Err R)) (Err R)) (Err R))
    (fun b s k => by unfold linePass; pusht []; nx; rename_i x _; cases x <;> pusht []) n () s (Ret R)
  simp only [← L]

/-! ### TemporaryDirectory -/

/-- `mkdtemp` makes the directory, its path is the name. Then both flags, and a finalizer that calls `_cleanup` with the name, the message 'Implicitly cleaning up ' and the repr, and both flags. -/
def DirInitIs (a : O × O × O × O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := let (self, suf, pre, dir, ignore, delete) := a
  Go h (W.call "mkdtemp(_, _, _)" [suf, pre, dir]) s fun n s => Go h (W.setattr "name" self n) s fun _ s => Go h (W.setattr "_ignore_cleanup_errors" self ignore) s fun _ s => Go h (W.setattr "_delete" self delete) s fun _ s =>
  Go h (W.attr "_cleanup" self) s fun c s => Go h (W.attr "name" self) s fun n s => Go h (W.repr self) s fun m s => Go h (W.attr "_ignore_cleanup_errors" self) s fun i s => Go h (W.attr "_delete" self) s fun d s =>
  Go h (W.call "_weakref.finalize(_, _, _, warn_message=_, ignore_errors=_, delete=_)" [self, c, n, W.str (cs "Implicitly cleaning up " ++ m), i, d]) s fun f s => Go h (W.setattr "_finalizer" self f) s fun _ s => k () s
theorem dirInit_only : Only (fun a s R => DirInitIs W a s (Ret R) (Err R)) fun a => dirInit W a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2 := by intro ⟨a, b, c, d, e, f⟩ s R; rw [run_iff]; unfold DirInitIs dirInit; pusht []
/-- Nothing with `ignore_errors`, else `g` -/
def OrElse (h : O → U → Prop) (ignore : O) (s : U) (k g : U → Prop) : Prop := Go h (W.truth ignore) s fun b s => if b = true then k s else g s
/-- `_rmtree` of the class for the same base, one level down: it says whether the path is the name already -/
def Again (h : O → U → Prop) (c : Clean O) (base path fd full : O) (s : U) (k : U → Prop) : Prop :=
  Go h (W.test "_ == _" [path, c.name]) s fun b s => Do W h "_._rmtree(_, ignore_errors=_, repeated=_, dir_fd=_, fullname=_)" [c.cls, base, c.ignore, W.bool b, fd, full] s k
/-- The base is unlinked. If it is a directory, by an IsADirectoryError or by a PermissionError and `isdir` without `isjunction`, `_rmtree` is called for it; another PermissionError goes on, or is dropped with `ignore_errors`. -/
def UnlinkIs (h : O → U → Prop) (c : Clean O) (base path fd full : O) (s : U) (k : U → Prop) : Prop :=
  Go (Exc W "IsADirectoryError" (fun _ s => Again W h c base path fd full s k) (Exc W "PermissionError" (fun e s => Asks W h "_os.path.isdir(_)" [full] s fun d s => if d = true then Asks W h "_os.path.isjunction(_)" [full] s fun j s =>
    if j = true then OrElse W h c.ignore s k (h e) else Again W h c base path fd full s k else OrElse W h c.ignore s k (h e)) h)) (W.call "_os.unlink(_, dir_fd=_)" [base, fd]) s fun _ s => k s
theorem unlinkDir_is {c : Clean O} {base path fd full : O} {s : U} {k : Unit → U → Prop} {h : O → U → Prop} : Tries (unlinkDir W c base path fd full s) k h ↔ UnlinkIs W h c base path fd full s (k ()) := by
  unfold UnlinkIs unlinkDir OrElse orAgain Again rmAgain; pusht []
/-- For a PermissionError and an IsADirectoryError: in a repeated call for the path itself, the exception that is being handled goes on, or is dropped with `ignore_errors`. Else the modes of the directory of the path, unless the path is the name, and of the
path are reset, and it is unlinked as described; the path is taken relative to the descriptor, by the name of the entry if there is one, where that works. A FileNotFoundError of all this is dropped; another OSError goes on, or is dropped with
`ignore_errors`. A FileNotFoundError is dropped at once; all else goes on, or is dropped. -/
def OnexcIs (a : Clean O × O × O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := let (c, path, exc, entry, fd) := a
  Go h (W.call "sys.exception()" []) s fun cur s =>
  let again (s : U) : Prop := OrElse W h c.ignore s (k ()) fun s => if W.isNone cur = true then Fail W h "RuntimeError" (cs "No active exception to reraise") s else h cur s
  let fix (s : U) : Prop := Go h (W.num "len(_)" [c.name]) s fun n s => Go h (W.call "_[_:]" [path, W.int n]) s fun r s => Go h (W.call "_ + _" [c.full, r]) s fun full s =>
    let at_ (base fd : O) (s : U) : Prop := let h' : O → U → Prop := Exc W "FileNotFoundError" (fun _ s => k () s) (Exc W "OSError" (fun e s => OrElse W h c.ignore s (k ()) (h e)) h)
      let go (s : U) : Prop := Do W h' "_resetperms_at(_, _, _)" [base, fd, full] s fun s => UnlinkIs W h' c base path fd full s (k ())
      Go h' (W.test "_ != _" [path, c.name]) s fun b s => if b = true then Go h' (W.call "_os.path.dirname(_)" [full]) s fun d s => Do W h' "_resetperms_fd(_, _)" [fd, d] s go else go s
    if W.isNone fd = true then at_ path W.none s else Go h (W.test "_rmtree_use_dir_fd" []) s fun b s => if b = false then at_ path W.none s else if W.isNone entry = true then at_ path fd s else Go h (W.attr "name" entry) s fun n s => at_ n fd s
  Go h (W.test "isinstance(_, (PermissionError, IsADirectoryError))" [exc]) s fun b s => if b = true then Go h (W.truth c.repeated) s fun r s => if r = true then Go h (W.test "_ == _" [path, c.name]) s fun b s => if b = true then again s else fix s else fix s
  else Go h (W.test "isinstance(_, FileNotFoundError)" [exc]) s fun b s => if b = true then k () s else again s
theorem onexc_only : Only (fun a s R => OnexcIs W a s (Ret R) (Err R)) fun a => onexc W a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2 := by
  intro ⟨c, a, b, d, e⟩ s R; rw [run_iff]; unfold OnexcIs onexc OrElse orAgain; pusht [unlinkDir_is, Bool.not_eq_true']
/-- `shutil.rmtree` of the name, with the nested `onexc`, that knows the name, whether this is a repeated call, and the full name, that is the name if none is given -/
def RmtreeIs (a : O × O × O × O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := let (cls, name, ignore, repeated, fd, full) := a
  Do W h "_shutil.rmtree(_, onexc=_, dir_fd=_, _onexc_kwargs=_)" [name, W.clo "onexc" [cls, if W.isNone full = true then name else full, ignore, name, repeated], fd, W.bool true] s (k ())
theorem dirRmtree_only : Only (fun a s R => RmtreeIs W a s (Ret R) (Err R)) fun a => dirRmtree W a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2 := by intro ⟨a, b, c, d, e, f⟩ s R; rw [run_iff]; unfold RmtreeIs dirRmtree; pusht []
/-- With `delete` `_rmtree`, then a ResourceWarning with the message -/
def CleanIs (a : O × O × O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := let (cls, name, message, ignore, delete) := a
  Go h (W.truth delete) s fun b s => if b = true then Do W h "_._rmtree(_, ignore_errors=_)" [cls, name, ignore] s fun s => Do W h "_warnings.warn(_, _)" [message, W.glob "ResourceWarning"] s (k ()) else k () s
theorem clean_only : Only (fun a s R => CleanIs W a s (Ret R) (Err R)) fun a => dirCleanup_ W a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2 := by intro ⟨a, b, c, d, e⟩ s R; rw [run_iff]; unfold CleanIs dirCleanup_; pusht []
/-- `<`, the name of the class, a blank, the repr of the name, `>` -/
def DirReprIs (self : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := Go h (W.attr "__class__" self) s fun c s => Go h (W.attr "__name__" c) s fun c s => Go h (W.attr "name" self) s fun n s => Go h (W.text c) s fun c s => Go h (W.repr n) s fun n s =>
  k (W.str (cs "<" ++ c ++ cs " " ++ n ++ cs ">")) s
theorem dirRepr_only : Only (fun a s R => DirReprIs W a s (Ret R) (Err R)) (dirRepr W) := by intro a s R; rw [run_iff]; unfold DirReprIs dirRepr; pusht []
/-- The name -/
def DirEnterIs (self : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := Go h (W.attr "name" self) s k
theorem dirEnter_only : Only (fun a s R => DirEnterIs W a s (Ret R) (Err R)) (dirEnter W) := by intro a s R; rw [run_iff]; unfold DirEnterIs dirEnter; pusht []
/-- `cleanup` if `_delete` is true; None, so an exception goes on. The arguments are not looked at. -/
def DirExitIs (a : O × O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := Go h (W.attr "_delete" a.1) s fun d s => Go h (W.truth d) s fun b s => if b = true then Do W h "_.cleanup()" [a.1] s (k ()) else k () s
theorem dirExit_only : Only (fun a s R => DirExitIs W a s (Ret R) (Err R)) fun a => dirExit W a.1 a.2.1 a.2.2.1 a.2.2.2 := by intro ⟨a, b, c, d⟩ s R; rw [run_iff]; unfold DirExitIs dirExit; pusht []
/-- `_rmtree` of the name with the flag for errors, if the finalizer was still alive or the name exists; the finalizer is detached. -/
def DirCleanupIs (self : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let rm (s : U) : Prop := Go h (W.attr "name" self) s fun n s => Go h (W.attr "_ignore_cleanup_errors" self) s fun i s => Do W h "_._rmtree(_, ignore_errors=_)" [self, n, i] s (k ())
  Go h (W.attr "_finalizer" self) s fun f s => Asks W h "_.detach()" [f] s fun b s => if b = true then rm s else Go h (W.attr "name" self) s fun n s => Asks W h "_os.path.exists(_)" [n] s fun b s => if b = true then rm s else k () s
theorem dirCleanup_only : Only (fun a s R => DirCleanupIs W a s (Ret R) (Err R)) (dirCleanup W) := by intro a s R; rw [run_iff]; unfold DirCleanupIs dirCleanup; pusht []
end
end PyLean.TextLibs.Tf
