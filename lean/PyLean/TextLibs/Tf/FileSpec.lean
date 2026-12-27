import PyLean.TextLibs.Tf.NameSpec

/-! What the classes and functions of Lib/tempfile.py for temporary files do, but for SpooledTemporaryFile -/

namespace PyLean.TextLibs.Tf

open PyLean PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (raise tryX finallyX Tries tries_ok tries_error tries_congr cs)

section
variable {U O : Type} (W : World U O)
/-- The five arguments become the attributes file, name, delete, delete_on_close and warn_message, in this order. -/
def CloserInitIs (a : O × O × O × O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := let (self, file, name, delete, onClose, message) := a
  Go h (W.setattr "file" self file) s fun _ s => Go h (W.setattr "name" self name) s fun _ s => Go h (W.setattr "delete" self delete) s fun _ s => Go h (W.setattr "delete_on_close" self onClose) s fun _ s => Go h (W.setattr "warn_message" self message) s fun _ s => k () s
theorem closerInit_only : Only (fun a s R => CloserInitIs W a s (Ret R) (Err R)) fun a => closerInit W a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2 := by intro ⟨a, b, c, d, e, f⟩ s R; rw [run_iff]; unfold CloserInitIs closerInit; pusht []
/-- Nothing the second time. The file is closed unless it has been told to close, and then, also after an exception, it is unlinked if `delete` is true, but not on Windows with `delete_on_close`; that it is gone already is no error. -/
def CleanupIs (a : O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := let (self, windows, unlink) := a
  Go h (W.attr "cleanup_called" self) s fun c s => Go h (W.truth c) s fun c s => if c = true then k () s else Go h (W.setattr "cleanup_called" self (W.bool true)) s fun _ s =>
  let remove (k : U → Prop) (s : U) : Prop := let h' : O → U → Prop := Exc W "FileNotFoundError" (fun _ s => k s) h
    let go (s : U) : Prop := Go h' (W.attr "name" self) s fun n s => Do W h' "_(_)" [unlink, n] s k
    Go h (W.attr "delete" self) s fun d s => Go h (W.truth d) s fun d s => if d = true then Go h (W.truth windows) s fun w s => if w = true then Go h (W.attr "delete_on_close" self) s fun c s => Go h (W.truth c) s fun c s => if c = true then k s else go s else go s else k s
  let h' (e : O) (s : U) : Prop := remove (h e) s
  Go h' (W.attr "close_called" self) s fun c s => Go h' (W.truth c) s fun c s => if c = true then remove (k ()) s else Go h' (W.setattr "close_called" self (W.bool true)) s fun _ s => Go h' (W.attr "file" self) s fun f s => Do W h' "_.close()" [f] s (remove (k ()))
theorem cleanup_only : Only (fun a s R => CleanupIs W a s (Ret R) (Err R)) fun a => closerCleanup W a.1 a.2.1 a.2.2 := by intro ⟨a, b, c⟩ s R; rw [run_iff]; unfold CleanupIs closerCleanup closerUnlink; pusht []
/-- Nothing the second time. The file is closed, and then, also after an exception, `cleanup` is called if `delete` and `delete_on_close` are true. -/
def CloseIs (self : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  Go h (W.attr "close_called" self) s fun c s => Go h (W.truth c) s fun c s => if c = true then k () s else Go h (W.setattr "close_called" self (W.bool true)) s fun _ s =>
  let clean (k : U → Prop) (s : U) : Prop := Go h (W.attr "delete" self) s fun d s => Go h (W.truth d) s fun d s => if d = true then Go h (W.attr "delete_on_close" self) s fun c s => Go h (W.truth c) s fun c s => if c = true then Do W h "_.cleanup()" [self] s k else k s else k s
  let h' (e : O) (s : U) : Prop := clean (h e) s
  Go h' (W.attr "file" self) s fun f s => Do W h' "_.close()" [f] s (clean (k ()))
theorem close_only : Only (fun a s R => CloseIs W a s (Ret R) (Err R)) (closerClose W) := by intro a s R; rw [run_iff]; unfold CloseIs closerClose; pusht []
/-- `cleanup`, then a ResourceWarning with the message, unless `close` had been called before -/
def DelIs (self : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  Go h (W.attr "close_called" self) s fun c s => Do W h "_.cleanup()" [self] s fun s => Go h (W.truth c) s fun c s => if c = true then k () s else Go h (W.attr "warn_message" self) s fun m s => Do W h "_warnings.warn(_, _)" [m, W.glob "ResourceWarning"] s (k ())
theorem del_only : Only (fun a s R => DelIs W a s (Ret R) (Err R)) (closerDel W) := by intro a s R; rw [run_iff]; unfold DelIs closerDel; pusht []
/-- The attributes file and name, then `_closer`: a closer for the file with the name, both flags and the message 'Implicitly cleaning up ' and the repr of the wrapper -/
def WrapInitIs (a : O × O × O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := let (self, file, name, delete, onClose) := a
  Go h (W.setattr "file" self file) s fun _ s => Go h (W.setattr "name" self name) s fun _ s => Go h (W.repr self) s fun r s =>
  Go h (W.call "_TemporaryFileCloser(_, _, _, _, warn_message=_)" [file, name, delete, onClose, W.str (cs "Implicitly cleaning up " ++ r)]) s fun c s => Go h (W.setattr "_closer" self c) s fun _ s => k () s
theorem wrapInit_only : Only (fun a s R => WrapInitIs W a s (Ret R) (Err R)) fun a => wrapInit W a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2 := by intro ⟨a, b, c, d, e⟩ s R; rw [run_iff]; unfold WrapInitIs wrapInit; pusht []
/-- `<`, the name of the class, ` file=`, the repr of the file, `>` -/
def WrapReprIs (self : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  Go h (W.attr "__dict__" self) s fun d s => Go h (W.call "_[_]" [d, W.str (cs "file")]) s fun f s => Go h (W.call "type(_)" [self]) s fun t s => Go h (W.attr "__name__" t) s fun n s => Go h (W.text n) s fun n s => Go h (W.repr f) s fun r s =>
  k (W.str (cs "<" ++ n ++ cs " file=" ++ r ++ cs ">")) s
theorem wrapRepr_only : Only (fun a s R => WrapReprIs W a s (Ret R) (Err R)) (wrapRepr W) := by intro a s R; rw [run_iff]; unfold WrapReprIs wrapRepr fileOf; pusht []
/-- The attribute of the file. One that can be called is wrapped in a function that keeps the closer alive. All but an int is stored in the wrapper too. -/
def WrapGetIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := let (self, name) := a
  Go h (W.attr "__dict__" self) s fun d s => Go h (W.call "_[_]" [d, W.str (cs "file")]) s fun f s => Go h (W.call "getattr(_, _)" [f, name]) s fun a s => Go h (W.test "hasattr(_, '__call__')" [a]) s fun b s =>
  let store (a : O) (s : U) : Prop := Go h (W.test "isinstance(_, int)" [a]) s fun b s => if b = true then k a s else Do W h "setattr(_, _, _)" [self, name, a] s (k a)
  if b = true then Go h (W.call "_functools.wraps(_)" [a]) s fun w s => Go h (W.call "_(_)" [w, W.clo "func_wrapper" [a]]) s fun f s => Go h (W.attr "_closer" self) s fun c s => Go h (W.setattr "_closer" f c) s fun _ s => store f s else store a s
theorem wrapGet_only : Only (fun a s R => WrapGetIs W a s (Ret R) (Err R)) fun a => wrapGetattr W a.1 a.2 := by intro ⟨a, b⟩ s R; rw [run_iff]; unfold WrapGetIs wrapGetattr fileOf; pusht []
/-- The function with the same arguments -/
def FuncIs (a : O × List O × List (O × O)) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := Go h (W.callKw a.1 a.2.1 a.2.2) s k
theorem func_only : Only (fun a s R => FuncIs W a s (Ret R) (Err R)) fun a => funcWrapper W a.1 a.2.1 a.2.2 := by intro ⟨a, b, c⟩ s R; rw [run_iff]; unfold FuncIs funcWrapper; pusht []
/-- `__enter__` of the file, but the wrapper is given -/
def EnterIs (self : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := Go h (W.attr "file" self) s fun f s => Do W h "_.__enter__()" [f] s (k self)
theorem wrapEnter_only : Only (fun a s R => EnterIs W a s (Ret R) (Err R)) (wrapEnter W) := by intro a s R; rw [run_iff]; unfold EnterIs wrapEnter; pusht []
/-- `__exit__` of the file with the same arguments, then `cleanup` of the closer; an exception of the first ends it without the second. The value of the first is given. -/
def ExitIs (a : O × O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := let (self, exc, value, tb) := a
  Go h (W.attr "file" self) s fun f s => Go h (W.call "_.__exit__(_, _, _)" [f, exc, value, tb]) s fun r s => Go h (W.attr "_closer" self) s fun c s => Do W h "_.cleanup()" [c] s (k r)
theorem wrapExit_only : Only (fun a s R => ExitIs W a s (Ret R) (Err R)) fun a => wrapExit W a.1 a.2.1 a.2.2.1 a.2.2.2 := by intro ⟨a, b, c, d⟩ s R; rw [run_iff]; unfold ExitIs wrapExit; pusht []
/-- `close` of the closer -/
def WrapCloseIs (self : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := Go h (W.attr "_closer" self) s fun c s => Do W h "_.close()" [c] s (k ())
theorem wrapClose_only : Only (fun a s R => WrapCloseIs W a s (Ret R) (Err R)) (wrapClose W) := by intro a s R; rw [run_iff]; unfold WrapCloseIs wrapClose; pusht []
/-- What one `next` of the generator does: the first one asks the file for its iterator; each asks that for one line, and gives it, or is the end. -/
def IterIs (a : O × Option O) (s : U) (k : Option (O × O) → U → Prop) (h : O → U → Prop) : Prop := let (self, it) := a
  let go (it : O) (s : U) : Prop := Go h (W.next it) s fun x s => k (x.map fun x => (x, it)) s
  match it with | some it => go it s | none => Go h (W.attr "file" self) s fun f s => Go h (W.call "iter(_)" [f]) s go
theorem wrapIter_only : Only (fun a s R => IterIs W a s (Ret R) (Err R)) fun a => wrapIter W a.1 a.2 := by
  intro ⟨a, b⟩ s R; rw [run_iff]; unfold IterIs wrapIter; cases b <;> pusht [] <;> repeat nx
  all_goals rename_i x _; cases x <;> pusht [] <;> rfl

/-! ### Files -/

theorem with_call {C : Type} (n : String) (a : List O) : (W.with C).call n a = low (W.call n a) := rfl
theorem with_attr {C : Type} (n : String) (a : O) : (W.with C).attr n a = low (W.attr n a) := rfl
theorem with_setattr {C : Type} (n : String) (a b : O) : (W.with C).setattr n a b = low (W.setattr n a b) := rfl
theorem with_truth {C : Type} (a : O) : (W.with C).truth a = low (W.truth a) := rfl
theorem with_test {C : Type} (n : String) (a : List O) : (W.with C).test n a = low (W.test n a) := rfl
theorem with_pair {C : Type} (a : O) : (W.with C).pair a = low (W.pair a) := rfl
macro "pushL" "[" l:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| pusht [with_call, with_attr, with_setattr, with_truth, with_test, with_pair, tries_low, tries_getC, tries_setC, tries_within, $l,*])
/-- The encoding that is given if the mode has a b, else what `io.text_encoding` makes of it -/
def Encoding (h : O → U → Prop) (p : Args O) (s : U) (k : O → U → Prop) : Prop := Go h (W.test "_ in _" [W.str (cs "b"), p.mode]) s fun b s => if b = true then k p.encoding s else Go h (W.call "_io.text_encoding(_)" [p.encoding]) s k
theorem encoding_is {p : Args O} {s : U} {k : O → U → Prop} {h : O → U → Prop} : Tries (textEncoding W p s) k h ↔ Encoding W h p s k := by unfold Encoding textEncoding; pusht []
/-- `io.open` gets the directory, the options and an opener. It raises before the opener is called (then `c` is None at the end), or calls it once and goes on with what it gives. `k` and `h` get the variable that the opener has set, `c` to begin with. -/
def Opened (p : Args O) (dir enc c : O) (opener : U → (O → O → U → Prop) → (O → O → U → Prop) → Prop) (s : U) (k h : O → O → U → Prop) : Prop :=
  Go (h c) (W.test "_io.open(_, _, buffering=_, newline=_, encoding=_, errors=_, opener=_)" [dir, p.mode, p.buffering, p.newline, enc, p.errors]) s fun b s =>
  if b = true then opener s (fun c f s => Go (h c) (W.call "_io.open goes on" [f]) s (k c)) h else Go (h c) (W.call "_io.open goes on" [W.none]) s (k c)
/-- The name is set on the raw file under the file -/
def SetName (h : O → U → Prop) (file name : O) (s : U) (k : U → Prop) : Prop :=
  Go h (W.call "getattr(_, 'buffer', _)" [file, file]) s fun r s => Go h (W.call "getattr(_, 'raw', _)" [r, r]) s fun r s => Go h (W.setattr "name" r name) s fun _ s => k s
/-- Whether Windows deletes the file when it is closed -/
def NtDelete (h : O → U → Prop) (delete onClose : O) (s : U) (k : Bool → U → Prop) : Prop := Go h (W.test "_os.name == 'nt'" []) s fun b s => if b = true then Go h (W.truth delete) s fun b s => if b = true then Go h (W.truth onClose) s k else k false s else k false s
/-- What the opener of NamedTemporaryFile does -/
def ByName (dir pre suf flags t : O) (s : U) (k h : O → O → U → Prop) : Prop := Go (h W.none) (W.call "_mkstemp_inner(_, _, _, _, _)" [dir, pre, suf, flags, t]) s fun x s => Go (h W.none) (W.pair x) s fun x s => k x.2 x.1 s
/-- The opener makes a file as `mkstemp` does and keeps its name. The raw file gets the name, and the wrapper gets the file, the name and both flags. After any exception from there the file is closed; and if a name has been made, it is unlinked, unless
Windows does that. The exception goes on, but one of the closing or the unlinking is in place of it. -/
def NamedOpen (p : Args O) (delete onClose dir pre suf flags t enc : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let undo (name e : O) (s : U) : Prop := if W.isNone name = true then h e s else NtDelete W h delete onClose s fun nt s => if nt = true then h e s else Do W h "_os.unlink(_)" [name] s (h e)
  Opened W p dir enc W.none (ByName W dir pre suf flags t) s (fun name file s =>
    let h' (e : O) (s : U) : Prop := Do W (undo name) "_.close()" [file] s (undo name e)
    SetName W h' file name s fun s => Go h' (W.call "_TemporaryFileWrapper(_, _, _, _)" [file, name, delete, onClose]) s k) undo
/-- The parameters, the flags (on Windows with O_TEMPORARY if both flags are true) and the encoding; then the file is opened. -/
def NamedIs (a : Args O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := let (p, delete, onClose) := a
  Params W h p.pre p.suf p.dir s fun (pre, suf, dir, t) s => Go h (W.call "_bin_openflags" []) s fun flags s => NtDelete W h delete onClose s fun nt s =>
  let go (flags : O) (s : U) : Prop := Encoding W h p s fun enc s => NamedOpen W p delete onClose dir pre suf flags t enc s k h
  if nt = true then Go h (W.call "_os.O_TEMPORARY" []) s fun o s => Go h (W.call "_ |= _" [flags, o]) s go else go flags s
theorem ntDelete_is {d o : O} {s : U} {k : Bool → U → Prop} {h : O → U → Prop} : Tries (ntDelete W d o s) k h ↔ NtDelete W h d o s k := by unfold NtDelete ntDelete; pusht []
theorem ntDelete_low {C : Type} {d o : O} {s : U × C} {k : Bool → U × C → Prop} {h : O → U × C → Prop} : Tries (ntDelete (W.with C) d o s) k h ↔ NtDelete W (fun e u => h e (u, s.2)) d o s.1 fun b u => k b (u, s.2) := by unfold NtDelete ntDelete; pushL []
theorem setName_low {C : Type} {f n : O} {s : U × C} {k : Unit → U × C → Prop} {h : O → U × C → Prop} : Tries (setName (W.with C) f n s) k h ↔ SetName W (fun e u => h e (u, s.2)) f n s.1 fun u => k () (u, s.2) := by unfold SetName setName; pushL []
theorem ioOpen_is {p : Args O} {dir enc : O} {opener : M (U × O) O O} {op : U → (O → O → U → Prop) → (O → O → U → Prop) → Prop}
    (H : ∀ (s : U × O) (k : O → U × O → Prop) (h : O → U × O → Prop), s.2 = W.none → (op s.1 (fun c f u => k f (u, c)) (fun c e u => h e (u, c)) ↔ Tries (opener s) k h)) {s : U} {k : O → U × O → Prop} {h : O → U × O → Prop} :
    Tries (ioOpen W dir enc p opener (s, W.none)) k h ↔ Opened W p dir enc W.none op s (fun c a u => k a (u, c)) fun c e u => h e (u, c) := by
  unfold ioOpen Opened; pushL []; nx; split
  · exact (H (_, W.none) _ _ rfl).symm
  · rfl
theorem namedOpen_is {p : Args O} {d o dir pre suf flags t enc : O} {s : U} {k : O → U → Prop} {h : O → U → Prop} : Tries (namedOpen W p d o dir pre suf flags t enc s) k h ↔ NamedOpen W p d o dir pre suf flags t enc s k h := by
  unfold namedOpen NamedOpen
  rw [tries_within, tries_onAll, tries_bind, ioOpen_is W (op := ByName W dir pre suf flags t) (fun s k h e => by unfold ByName inner; pushL [e])]
  pushL [ntDelete_low, setName_low]
theorem named_only : Only (fun a s R => NamedIs W a s (Ret R) (Err R)) fun a => named W a.1 a.2.1 a.2.2 := by
  intro ⟨a, b, c⟩ s R; rw [run_iff]; unfold NamedIs named; rw [tries_bind]; simp only [tries_bind, params_is]
  unfold Params; nx; nx; split
  · pusht [ntDelete_is, encoding_is, namedOpen_is]
  · rfl
/-- A file with the name as `raw.name`: the variable that the opener has set -/
def FileWith (h : O → U → Prop) (p : Args O) (dir enc : O) (opener : U → (O → O → U → Prop) → (O → O → U → Prop) → Prop) (s : U) (k : O → U → Prop) : Prop :=
  Opened W p dir enc W.none opener s (fun fd file s => SetName W h file fd s (k file)) fun _ => h
/-- Opens the directory with the flags and O_TMPFILE, without O_CREAT and O_EXCL, and the mode 0o600 -/
def ByFlag (dir flags : O) (s : U) (k h : O → O → U → Prop) : Prop := let h := h W.none
  Go h (W.call "_os.O_TMPFILE" []) s fun a s => Go h (W.call "_ | _" [flags, a]) s fun a s => Go h (W.call "_os.O_CREAT" []) s fun b s => Go h (W.call "~_" [b]) s fun b s => Go h (W.call "_ & _" [a, b]) s fun a s =>
  Go h (W.call "_os.O_EXCL" []) s fun b s => Go h (W.call "~_" [b]) s fun b s => Go h (W.call "_ & _" [a, b]) s fun a s => Go h (W.call "_os.open(_, _, _)" [dir, a, W.int 384]) s fun fd s => k fd fd s
/-- Makes a file as `mkstemp` does and unlinks it; if that raises anything, the descriptor is closed. -/
def ByUnlink (dir pre suf flags t : O) (s : U) (k h : O → O → U → Prop) : Prop := Go (h W.none) (W.call "_mkstemp_inner(_, _, _, _, _)" [dir, pre, suf, flags, t]) s fun x s => Go (h W.none) (W.pair x) s fun x s =>
  Go (fun e s => Do W (h x.1) "_os.close(_)" [x.1] s (h x.1 e)) (W.call "_os.unlink(_)" [x.2]) s fun _ s => k x.1 x.1 s
/-- Where O_TMPFILE works, the directory itself is opened with that flag and without O_CREAT and O_EXCL. An IsADirectoryError of that or of what follows says that it does not work, for all later calls; after that and after another OSError the file is made
as by `mkstemp` and unlinked at once; if that fails, the descriptor is closed and the exception goes on. The raw file gets the descriptor as its name. -/
def TempIs (p : Args O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  Encoding W h p s fun enc s => Params W h p.pre p.suf p.dir s fun (pre, suf, dir, t) s => Go h (W.call "_bin_openflags" []) s fun flags s => Go h (W.call "_O_TMPFILE_WORKS" []) s fun w s => Go h (W.truth w) s fun w s =>
  let second (s : U) : Prop := FileWith W h p dir enc (ByUnlink W dir pre suf flags t) s k
  if w = true then FileWith W (Exc W "IsADirectoryError" (fun _ s => Do W h "_O_TMPFILE_WORKS = False" [] s second) (Exc W "OSError" (fun _ s => second s) h)) p dir enc (ByFlag W dir flags) s k else second s
theorem fileWith_is {p : Args O} {dir enc : O} {opener : M (U × O) O O} {op : U → (O → O → U → Prop) → (O → O → U → Prop) → Prop}
    (H : ∀ (s : U × O) (k : O → U × O → Prop) (h : O → U × O → Prop), s.2 = W.none → (op s.1 (fun c f u => k f (u, c)) (fun c e u => h e (u, c)) ↔ Tries (opener s) k h)) {s : U} {k : O → U → Prop} {h : O → U → Prop} :
    Tries (fileWith W p dir enc opener s) k h ↔ FileWith W h p dir enc op s k := by
  unfold fileWith FileWith; pusht [tries_within]; rw [ioOpen_is W H]; pushL [setName_low]
theorem temp_only : Only (fun a s R => TempIs W a s (Ret R) (Err R)) (temporaryFile W) := by
  intro a s R; rw [run_iff]; unfold TempIs temporaryFile; rw [tries_bind, encoding_is]; simp only [tries_bind, params_is]
  have A (dir enc flags : O) {s : U} {k h : O → U → Prop} := fileWith_is W (s := s) (k := k) (h := h) (p := a) (dir := dir) (enc := enc) (op := ByFlag W dir flags) (opener := openTmp W dir flags) (fun s k h e => by unfold ByFlag openTmp; pushL [e])
  have B (dir enc pre suf flags t : O) {s : U} {k h : O → U → Prop} := fileWith_is W (s := s) (k := k) (h := h) (p := a) (dir := dir) (enc := enc) (op := ByUnlink W dir pre suf flags t) (opener := openUnlinked W dir pre suf flags t) (fun s k h e => by unfold ByUnlink openUnlinked inner; pushL [e])
  unfold Encoding; nx; split <;> repeat nx
  all_goals
    split
    · pusht [A, B]
    · rfl
end
end PyLean.TextLibs.Tf
