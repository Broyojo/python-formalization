import PyLean.TextLibs.Tf.Body

/-! What the functions of Lib/tempfile.py for names, directories and modes do: `Only (XIs W) f` says that `f` has exactly these outcomes, and that no other function has. -/

namespace PyLean.TextLibs.Tf

open PyLean PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (raise tryX finallyX Tries tries_ok tries_error tries_congr cs)

section
variable {U O : Type} (W : World U O)
/-- True if `lstat` gives a value, False if it raises OSError; another exception goes on. -/
def ExistsIs (fn : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := Go (Exc W "OSError" (fun _ s => k (W.bool false) s) h) (W.call "_os.lstat(_)" [fn]) s fun _ s => k (W.bool true) s
theorem exists_only : Only (fun a s R => ExistsIs W a s (Ret R) (Err R)) (exists_ W) := by intro a s R; rw [run_iff]; unfold ExistsIs exists_; pusht []
/-- None is passed over; a path-like object is asked for its path. Bytes after something else, and something else after bytes, is a TypeError at once. -/
def InferStep (h : O → U → Prop) (ty : Option Bool) (arg : O) (s : U) (k : Option Bool → U → Prop) : Prop :=
  let go (x : O) (s : U) : Prop := Go h (W.test "isinstance(_, bytes)" [x]) s fun b s => if b = true then if ty = some false then Fail W h "TypeError" mixed s else k (some true) s else if ty = some true then Fail W h "TypeError" mixed s else k (some false) s
  if W.isNone arg = true then k ty s else Go h (W.test "isinstance(_, _os.PathLike)" [arg]) s fun b s => if b = true then Go h (W.call "_os.fspath(_)" [arg]) s go else go arg s
/-- The type `bytes` or `str` of the arguments that are not None. If all are None: `str`, unless `tempdir` is something that is no str. -/
def InferIs (args : List O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := Each (InferStep W h) args none s fun r s => match r with
  | some b => k (W.glob (if b = true then "bytes" else "str")) s
  | none => Go h (W.call "tempdir" []) s fun t s => if W.isNone t = true then k (W.glob "str") s else Go h (W.call "tempdir" []) s fun t s => Go h (W.test "isinstance(_, str)" [t]) s fun b s => k (W.glob (if b = true then "str" else "bytes")) s
theorem infer_only : Only (fun a s R => InferIs W a s (Ret R) (Err R)) (infer W) := by
  intro a s R; rw [run_iff]; unfold InferIs infer; pusht []
  refine each_step (fun b x s k => by unfold InferStep inferArg; pusht []) fun r s => ?_
  rcases r with _ | b
  · pusht []; nx; split
    · rfl
    · nx; nx; split <;> simp [*]
  · pusht []
/-- The type comes from `_infer_return_type`. For None the suffix is the empty value of the type, the prefix `template`, encoded for bytes, and the directory that of `gettempdir` or, for bytes, `gettempdirb`: in this order; what is given stays. -/
def SanitizeIs (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := let (pre, suf, dir) := a
  Go h (W.call "_infer_return_type(_, _, _)" [pre, suf, dir]) s fun t s =>
  let d (suf pre : O) (s : U) : Prop := if W.isNone dir = true then Go h (if W.same t (W.glob "str") = true then W.call "gettempdir()" [] else W.call "gettempdirb()" []) s fun d s => k (W.tup [pre, suf, d, t]) s else k (W.tup [pre, suf, dir, t]) s
  let p (suf : O) (s : U) : Prop := if W.isNone pre = true then Go h (W.call "template" []) s fun x s => if W.same t (W.glob "str") = true then d suf x s else Go h (W.call "_os.fsencode(_)" [x]) s (d suf) else d suf pre s
  if W.isNone suf = true then Go h (W.call "_()" [t]) s p else p suf s
theorem sanitize_only : Only (fun a s R => SanitizeIs W a s (Ret R) (Err R)) fun a => sanitize W a.1 a.2.1 a.2.2 := by
  intro ⟨a, b, c⟩ s R; rw [run_iff]; unfold SanitizeIs sanitize; pusht []; nx
  rename_i t _
  cases W.same t (W.glob "str") <;> pusht []
/-- A new generator if the process is not that for which the last one was made; then the generator that is kept -/
def RngIs (self : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  Go h (W.call "_os.getpid()" []) s fun pid s => Go h (W.call "getattr(_, '_rng_pid', None)" [self]) s fun old s => Go h (W.test "_ != _" [pid, old]) s fun b s =>
  if b = true then Go h (W.call "_Random()" []) s fun r s => Go h (W.setattr "_rng" self r) s fun _ s => Go h (W.setattr "_rng_pid" self pid) s fun _ s => Go h (W.attr "_rng" self) s k else Go h (W.attr "_rng" self) s k
theorem rng_only : Only (fun a s R => RngIs W a s (Ret R) (Err R)) (rng W) := by intro a s R; rw [run_iff]; unfold RngIs rng; pusht []
/-- The object itself, and nothing else -/
def SelfIs (self : O) (s : U) (k : O → U → Prop) (_ : O → U → Prop) : Prop := k self s
theorem seqIter_only : Only (fun a s R => SelfIs (O := O) (U := U) a s (Ret R) (Err R)) seqIter := by intro a s R; rw [run_iff]; unfold SelfIs seqIter; pusht []
/-- The texts of eight choices of the characters, one after the other -/
def NextIs (key : O → T) (self : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  Go h (W.attr "rng" self) s fun r s => Go h (W.attr "characters" self) s fun c s => Go h (W.call "_.choices(_, k=_)" [r, c, W.int 8]) s fun l s => Go h (W.items l) s fun l s => k (W.str (l.flatMap key)) s
theorem seqNext_only (key : O → T) : Only (fun a s R => NextIs W key a s (Ret R) (Err R)) (seqNext W key) := by intro a s R; rw [run_iff]; unfold NextIs seqNext; pusht []
/-- The variables TMPDIR, TEMP and TMP that are set and not empty; then on Windows four fixed directories after two that are looked up, elsewhere /tmp, /var/tmp and /usr/tmp; last the working directory, or `os.curdir` if that raises AttributeError or OSError. -/
def CandidatesIs (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  Each (fun l n s k => Go h (W.call "_os.getenv(_)" [W.str (cs n)]) s fun d s => Go h (W.truth d) s fun b s => if b = true then k (l ++ [d]) s else k l s) ["TMPDIR", "TEMP", "TMP"] [] s fun l s =>
  let last (l : List O) (s : U) : Prop := Go (ExcAny W ["AttributeError", "OSError"] (fun _ s => Go h (W.call "_os.curdir" []) s fun d s => k (W.lst (l ++ [d])) s) h) (W.call "_os.getcwd()" []) s fun d s => k (W.lst (l ++ [d])) s
  Go h (W.test "_os.name == 'nt'" []) s fun nt s => if nt = true then Go h (W.call "_os.path.expanduser(_)" [W.str (cs "~\\AppData\\Local\\Temp")]) s fun a s => Go h (W.call "_os.path.expandvars(_)" [W.str (cs "%SYSTEMROOT%\\Temp")]) s fun b s =>
    last (l ++ [a, b, W.str (cs "c:\\temp"), W.str (cs "c:\\tmp"), W.str (cs "\\temp"), W.str (cs "\\tmp")]) s else last (l ++ [W.str (cs "/tmp"), W.str (cs "/var/tmp"), W.str (cs "/usr/tmp")]) s
theorem candidates_only : Only (fun _ s R => CandidatesIs W s (Ret R) (Err R)) fun (_ : Unit) => candidates W := by
  intro a s R; rw [run_iff]; unfold CandidatesIs candidates; pusht []
  exact each_step (fun b x s k => by unfold envDir; pusht []) fun r s => Iff.rfl
/-- On Windows, whether the directory is one; elsewhere no -/
def NtDir (h : O → U → Prop) (dir : O) (s : U) (k : Bool → U → Prop) : Prop := Go h (W.test "_os.name == 'nt'" []) s fun b s => if b = true then Asks W h "_os.path.isdir(_)" [dir] s k else k false s
theorem ntDir_is {dir : O} {s : U} {k : Bool → U → Prop} {h : O → U → Prop} : Tries (ntDir W dir s) k h ↔ NtDir W h dir s k := by unfold NtDir ntDir; pusht []
/-- One name: a file with it is made in the directory, with the mode 0o600, written, closed and unlinked, both in any case; then the directory is the result. A name that is there, and on Windows a PermissionError in a directory, leads to the next name;
another PermissionError or OSError, also one of the writing, the closing or the unlinking, to the next directory. -/
def TryName (h : O → U → Prop) (namer dir : O) (s : U) (k : Unit ⊕ Option O → U → Prop) : Prop :=
  Go h (W.call "next(_)" [namer]) s fun n s => Go h (W.call "_os.path.join(_, _)" [dir, n]) s fun f s =>
  let h' : O → U → Prop := Exc W "FileExistsError" (fun _ s => k (.inl ()) s) (Exc W "PermissionError" (fun _ s => NtDir W h dir s fun b s => k (if b = true then .inl () else .inr none) s) (Exc W "OSError" (fun _ s => k (.inr none) s) h))
  Go h' (W.call "_bin_openflags" []) s fun g s => Go h' (W.call "_os.open(_, _, _)" [f, g, W.int 384]) s fun fd s =>
  let rm (k : U → Prop) (s : U) : Prop := Do W h' "_os.unlink(_)" [f] s k
  let close (e : U → Prop) (s : U) : Prop := Go (fun e s => rm (h' e) s) (W.call "_os.close(_)" [fd]) s fun _ s => rm e s
  Go (fun e s => close (h' e) s) (W.call "_os.write(_, _)" [fd, W.glob "b'blat'"]) s fun _ s => close (k (.inr (some dir))) s
theorem tryName_is {namer dir : O} {h : O → U → Prop} (u : Unit) (i : Nat) (s : U) (k : Unit ⊕ Option O → U → Prop) : TryName W h namer dir s k ↔ Tries (tryName W namer dir u i s) k h := by
  unfold TryName tryName; pusht [ntDir_is]; nx; nx
  have e : ∀ (b : Bool) (s : U), k (if b = true then .inl () else .inr none) s ↔ if b = true then k (.inl ()) s else k (.inr none) s := by intro b s; cases b <;> rfl
  simp only [e]
/-- Each directory, made absolute unless it is `os.curdir`, with up to `n` names (TMP_MAX, 20): the first in which a file can be made and removed. FileNotFoundError if there is none. The candidates are asked for only without a list. -/
def DefaultIs (n : Nat) (dirs : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  Go h (W.call "_RandomNameSequence()" []) s fun namer s =>
  let go (dirs : O) (s : U) : Prop := Go h (W.items dirs) s fun l s =>
    Seek (fun (_ : Unit) d s (k : Unit ⊕ O → U → Prop) => Go h (W.call "_os.curdir" []) s fun c s => Go h (W.test "_ != _" [d, c]) s fun b s =>
      let names (d : O) (s : U) : Prop := Seek (fun (_ : Unit) (_ : Nat) s k => TryName W h namer d s k) (List.range n) () s fun r s => match r with | some (some d) => k (.inr d) s | _ => k (.inl ()) s
      if b = true then Go h (W.call "_os.path.abspath(_)" [d]) s names else names d s) l () s fun r s => match r with
    | some d => k d s
    | none => Go h (W.text dirs) s fun t s => h (W.exc "FileNotFoundError" [W.glob "_errno.ENOENT", W.str (cs "No usable temporary directory found in " ++ t)]) s
  if W.isNone dirs = true then Go h (W.call "_candidate_tempdir_list()" []) s go else go dirs s
theorem default_only (n : Nat) : Only (fun a s R => DefaultIs W n a s (Ret R) (Err R)) (defaultDir W n) := by
  intro a s R; rw [run_iff]; unfold DefaultIs defaultDir; pusht []; nx
  split
  all_goals
    repeat nx
    refine seek_step (fun u d s k => ?_) fun r s => ?_
    · unfold tryDir; pusht []; nx; nx; split
      all_goals
        repeat nx
        exact seek_step (fun u i s k => tryName_is W u i s k) fun r s => by rcases r with _ | _ | d <;> pusht []
    · cases r <;> pusht []
/-- The global `g` if it is not None. Else, with the lock, it is made, unless another thread has done that in the meantime; the lock is released in any case; then the global. -/
def OnceIs (g make : String) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  Go h (W.call g []) s fun x s => if W.isNone x = true then Do W h "_once_lock.acquire()" [] s fun s =>
    let free (k : U → Prop) (s : U) : Prop := Do W h "_once_lock.release()" [] s k
    let h' (e : O) (s : U) : Prop := free (h e) s
    let done (s : U) : Prop := free (fun s => Go h (W.call g []) s k) s
    Go h' (W.call g []) s fun x s => if W.isNone x = true then Go h' (W.call make []) s fun v s => Do W h' (g ++ " = _") [v] s done else done s
  else Go h (W.call g []) s k
theorem once_only (g make : String) : Only (fun _ s R => OnceIs W g make s (Ret R) (Err R)) fun (_ : Unit) => once W g make := by intro a s R; rw [run_iff]; unfold OnceIs once; pusht []
theorem names_only : Only (fun _ s R => OnceIs W "_name_sequence" "_RandomNameSequence()" s (Ret R) (Err R)) fun (_ : Unit) => candidateNames W := once_only W _ _
theorem tempdir_only : Only (fun _ s R => OnceIs W "tempdir" "_get_default_tempdir()" s (Ret R) (Err R)) fun (_ : Unit) => gettempdir_ W := once_only W _ _
/-- The candidate names, for bytes each of them encoded -/
def NamesFor (h : O → U → Prop) (t : O) (s : U) (k : O → U → Prop) : Prop := Go h (W.call "_get_candidate_names()" []) s fun l s => if W.same t (W.glob "bytes") = true then Go h (W.call "map(_, _)" [W.glob "_os.fsencode", l]) s k else k l s
theorem namesFor_is {t : O} {s : U} {k : O → U → Prop} {h : O → U → Prop} : Tries (namesFor W t s) k h ↔ NamesFor W h t s k := by unfold NamesFor namesFor; pusht []
/-- The next name between prefix and suffix, in the directory -/
def NextFile (h : O → U → Prop) (names dir pre suf : O) (s : U) (k : O → U → Prop) : Prop :=
  Go h (W.call "next(_)" [names]) s fun n s => Go h (W.call "_ + _" [pre, n]) s fun a s => Go h (W.call "_ + _" [a, suf]) s fun b s => Go h (W.call "_os.path.join(_, _)" [dir, b]) s k
theorem nextFile_is {names dir pre suf : O} {s : U} {k : O → U → Prop} {h : O → U → Prop} : Tries (nextFile W names dir pre suf s) k h ↔ NextFile W h names dir pre suf s k := by unfold NextFile nextFile; pusht []
/-- What an exception of the making leads to, in the pass `i` of `n`: FileExistsError to the next pass, and so does PermissionError on Windows if the directory is one, but not in the last pass; every other exception goes on. -/
def Retry (n : Nat) (dir : O) (i : Nat) (next : U → Prop) (h : O → U → Prop) : O → U → Prop := Exc W "FileExistsError" (fun _ s => next s) (Exc W "PermissionError" (fun e s => NtDir W h dir s fun b s => if b = true ∧ i + 1 < n then next s else h e s) h)
theorem attempt_is {n : Nat} {dir : O} {i : Nat} {m : M U O O} {s : U} {k : Unit ⊕ O → U → Prop} {h : O → U → Prop} : Tries (attempt W n dir i m s) k h ↔ Go (Retry W n dir i (k (.inl ())) h) m s fun a s => k (.inr a) s := by
  unfold Retry attempt; pusht [ntDir_is]
  have e : ∀ (b : Bool) (e : O) (s : U), (if b = true ∧ i + 1 < n then k (.inl ()) s else h e s) ↔ if b = true then if i + 1 < n then k (.inl ()) s else h e s else h e s := by intro b e s; cases b <;> simp
  simp only [e]
/-- FileExistsError with EEXIST if no pass has a value -/
def OrNone (text : String) (k h : O → U → Prop) (r : Option O) (s : U) : Prop := match r with | some x => k x s | none => h (W.exc "FileExistsError" [W.glob "_errno.EEXIST", W.str (cs text)]) s
theorem orNone_is {t : String} {r : Option O} {s : U} {k h : O → U → Prop} : OrNone W t k h r s ↔ Tries (orNone W t r s) k h := by unfold OrNone orNone; cases r <;> pusht []
/-- In the directory, made absolute, a file with the next name is opened with the flags and the mode 0o600, after `sys.audit`: at most `n` times (TMP_MAX, 20), until one can be made. The descriptor and the path. -/
def StempIs (n : Nat) (a : O × O × O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := let (dir, pre, suf, flags, t) := a
  Go h (W.call "_os.path.abspath(_)" [dir]) s fun dir s => NamesFor W h t s fun names s => Seek (fun (_ : Unit) i s (k : Unit ⊕ O → U → Prop) => NextFile W h names dir pre suf s fun f s => Do W h "_sys.audit(_, _)" [W.str (cs "tempfile.mkstemp"), f] s fun s =>
    Go (Retry W n dir i (k (.inl ())) h) (W.call "_os.open(_, _, _)" [f, flags, W.int 384]) s fun fd s => k (.inr (W.tup [fd, f])) s) (List.range n) () s (OrNone W "No usable temporary file name found" k h)
theorem stemp_only (n : Nat) : Only (fun a s R => StempIs W n a s (Ret R) (Err R)) fun a => mkstempInner W n a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2 := by
  intro ⟨a, b, c, d, e⟩ s R; rw [run_iff]; unfold StempIs mkstempInner; pusht [namesFor_is]; nx
  unfold NamesFor; pusht []; nx; split
  all_goals
    try nx
    exact seek_step (fun u i s k => by unfold stempPass; pusht [nextFile_is, attempt_is]) fun r s => orNone_is W
/-- `f` of the global or function `g` -/
def CodedIs (f g : String) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := Go h (W.call g []) s fun x s => Go h (W.call f [x]) s k
theorem coded_only (f g : String) : Only (fun _ s R => CodedIs W f g s (Ret R) (Err R)) fun (_ : Unit) => coded W f g := by intro a s R; rw [run_iff]; unfold CodedIs coded; pusht []
theorem prefix_only : Only (fun _ s R => CodedIs W "_os.fsdecode(_)" "template" s (Ret R) (Err R)) fun (_ : Unit) => coded W "_os.fsdecode(_)" "template" := coded_only W _ _
theorem prefixb_only : Only (fun _ s R => CodedIs W "_os.fsencode(_)" "template" s (Ret R) (Err R)) fun (_ : Unit) => coded W "_os.fsencode(_)" "template" := coded_only W _ _
theorem dir_only : Only (fun _ s R => CodedIs W "_os.fsdecode(_)" "_gettempdir()" s (Ret R) (Err R)) fun (_ : Unit) => coded W "_os.fsdecode(_)" "_gettempdir()" := coded_only W _ _
theorem dirb_only : Only (fun _ s R => CodedIs W "_os.fsencode(_)" "_gettempdir()" s (Ret R) (Err R)) fun (_ : Unit) => coded W "_os.fsencode(_)" "_gettempdir()" := coded_only W _ _
/-- Prefix, suffix, directory and type from `_sanitize_params`; ValueError if that gives not four values -/
def Params (h : O → U → Prop) (pre suf dir : O) (s : U) (k : O × O × O × O → U → Prop) : Prop := Go h (W.call "_sanitize_params(_, _, _)" [pre, suf, dir]) s fun x s => Go h (W.items x) s fun l s => match l with
  | [a, b, c, d] => k (a, b, c, d) s
  | l => Fail W h "ValueError" (cs (if l.length < 4 then "not enough values to unpack (expected 4, got " else "too many values to unpack (expected 4, got ") ++ cs (toString l.length) ++ cs ")") s
theorem params_is {pre suf dir : O} {s : U} {k : O × O × O × O → U → Prop} {h : O → U → Prop} : (Tries (W.call "_sanitize_params(_, _, _)" [pre, suf, dir] s) (fun x s => Tries (four W x s) k h) h) ↔ Params W h pre suf dir s k := by
  unfold Params four; pusht []; nx; nx; split <;> pusht []
/-- The parameters, then `_mkstemp_inner` with the flags for text or for bytes, by the truth of `text` -/
def MkstempIs (a : O × O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := let (suf, pre, dir, text) := a
  Params W h pre suf dir s fun (pre, suf, dir, t) s => Go h (W.truth text) s fun b s => Go h (W.call (if b = true then "_text_openflags" else "_bin_openflags") []) s fun f s => Go h (W.call "_mkstemp_inner(_, _, _, _, _)" [dir, pre, suf, f, t]) s k
theorem mkstemp_only : Only (fun a s R => MkstempIs W a s (Ret R) (Err R)) fun a => mkstemp W a.1 a.2.1 a.2.2.1 a.2.2.2 := by
  intro ⟨a, b, c, d⟩ s R; rw [run_iff]; unfold MkstempIs mkstemp; rw [tries_bind]; simp only [tries_bind, params_is]
  unfold Params; nx; nx; split
  · pusht []; nx; rename_i b _; cases b <;> pusht []
  · rfl
/-- A directory with the mode 0o700 is made, with the names and the passes of `_mkstemp_inner`, but the directory of it is taken as it is given; the path is made absolute at the end, and an exception of that goes on. -/
def MkdtempIs (n : Nat) (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := let (suf, pre, dir) := a
  Params W h pre suf dir s fun (pre, suf, dir, t) s => NamesFor W h t s fun names s => Seek (fun (_ : Unit) i s (k : Unit ⊕ O → U → Prop) => NextFile W h names dir pre suf s fun f s => Do W h "_sys.audit(_, _)" [W.str (cs "tempfile.mkdtemp"), f] s fun s =>
    Go (Retry W n dir i (k (.inl ())) h) (W.call "_os.mkdir(_, _)" [f, W.int 448]) s fun _ s => Go h (W.call "_os.path.abspath(_)" [f]) s fun f s => k (.inr f) s) (List.range n) () s (OrNone W "No usable temporary directory name found" k h)
theorem mkdtemp_only (n : Nat) : Only (fun a s R => MkdtempIs W n a s (Ret R) (Err R)) fun a => mkdtemp W n a.1 a.2.1 a.2.2 := by
  intro ⟨a, b, c⟩ s R; rw [run_iff]; unfold MkdtempIs mkdtemp; rw [tries_bind]; simp only [tries_bind, params_is, namesFor_is]
  unfold Params; nx; nx; split
  · unfold NamesFor; nx; split
    all_goals
      try nx
      exact seek_step (fun u i s k => by unfold dtempPass; pusht [nextFile_is, attempt_is]) fun r s => orNone_is W
  · rfl
/-- The first of `n` names, as they are, for which `_exists` says no. No file is made. -/
def MktempIs (n : Nat) (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := let (suf, pre, dir) := a
  let go (dir : O) (s : U) : Prop := Go h (W.call "_get_candidate_names()" []) s fun names s => Seek (fun (_ : Unit) (_ : Nat) s (k : Unit ⊕ O → U → Prop) => NextFile W h names dir pre suf s fun f s => Asks W h "_exists(_)" [f] s fun b s =>
    if b = true then k (.inl ()) s else k (.inr f) s) (List.range n) () s (OrNone W "No usable temporary filename found" k h)
  if W.isNone dir = true then Go h (W.call "gettempdir()" []) s go else go dir s
theorem mktemp_only (n : Nat) : Only (fun a s R => MktempIs W n a s (Ret R) (Err R)) fun a => mktemp W n a.1 a.2.1 a.2.2 := by
  intro ⟨a, b, c⟩ s R; rw [run_iff]; unfold MktempIs mktemp; pusht []; split
  all_goals
    repeat nx
    exact seek_step (fun u i s k => by unfold tempPass; pusht [nextFile_is]) fun r s => orNone_is W

/-- The function is called with the path, the arguments and `follow_symlinks=False` if it supports that; else without the last, and only if the path is no link. -/
def FollowIs (a : O × O × List O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := let (f, path, args) := a
  Go h (W.test "_ in _os.supports_follow_symlinks" [f]) s fun b s => if b = true then Go h (W.callKw f (path :: args) [(W.str (cs "follow_symlinks"), W.bool false)]) s fun _ s => k () s
  else Asks W h "_os.path.islink(_)" [path] s fun b s => if b = true then k () s else Go h (W.callKw f (path :: args) []) s fun _ s => k () s
theorem follow_only : Only (fun a s R => FollowIs W a s (Ret R) (Err R)) fun a => dontFollow W a.1 a.2.1 a.2.2 := by intro ⟨a, b, c⟩ s R; rw [run_iff]; unfold FollowIs dontFollow; pusht []
/-- `chflags` with 0, if there is one, and not through a link -/
def FlagsIs (path : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  Go (Exc W "AttributeError" (fun _ s => k () s) h) (W.call "_os.chflags" []) s fun f s => Do W h "_dont_follow_symlinks(_, _, _)" [f, path, W.int 0] s (k ())
theorem flags_only : Only (fun a s R => FlagsIs W a s (Ret R) (Err R)) (resetflags W) := by intro a s R; rw [run_iff]; unfold FlagsIs resetflags; pusht []
/-- The flags, then the mode 0o700, not through a link -/
def PermsIs (path : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := Do W h "_resetflags(_)" [path] s fun s => Do W h "_dont_follow_symlinks(_, _, _)" [W.glob "_os.chmod", path, W.int 448] s (k ())
theorem perms_only : Only (fun a s R => PermsIs W a s (Ret R) (Err R)) (resetperms W) := by intro a s R; rw [run_iff]; unfold PermsIs resetperms; pusht []
/-- The same as `_resetperms` without a descriptor; else the flags of the path and the mode of the descriptor -/
def PermsFdIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := if W.isNone a.1 = true then Do W h "_resetperms(_)" [a.2] s (k ()) else Do W h "_resetflags(_)" [a.2] s fun s => Do W h "_os.chmod(_, _)" [a.1, W.int 448] s (k ())
theorem permsFd_only : Only (fun a s R => PermsFdIs W a s (Ret R) (Err R)) fun a => resetpermsFd W a.1 a.2 := by intro ⟨a, b⟩ s R; rw [run_iff]; unfold PermsFdIs resetpermsFd; pusht []
/-- The same as `_resetperms` without a descriptor. Else the flags of the path; then the mode of the name in the directory, not through a link where `chmod` can do that; else by a descriptor of the name, which is closed in any case; else, if it cannot be
opened with an OSError, or there are no flags for that, by the name, if its `lstat` says that it is no link. -/
def PermsAtIs (a : O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := let (name, fd, path) := a
  if W.isNone fd = true then Do W h "_resetperms(_)" [path] s (k ()) else Do W h "_resetflags(_)" [path] s fun s => Go h (W.test "_ in _os.supports_follow_symlinks" [W.glob "_os.chmod"]) s fun b s =>
  if b = true then Do W h "_os.chmod(_, _, dir_fd=_, follow_symlinks=_)" [name, W.int 448, fd, W.bool false] s (k ()) else
  let byName (s : U) : Prop := Go h (W.call "_os.lstat(_, dir_fd=_)" [name, fd]) s fun st s => Go h (W.attr "st_mode" st) s fun m s => Asks W h "_stat.S_ISLNK(_)" [m] s fun b s => if b = true then k () s else Do W h "_os.chmod(_, _, dir_fd=_)" [name, W.int 448, fd] s (k ())
  let h' : O → U → Prop := Exc W "OSError" (fun _ s => byName s) h
  Go h (W.call "_nofollow_mode" []) s fun m s => if W.isNone m = true then byName s else Go h' (W.call "_nofollow_mode" []) s fun m s => Go h' (W.call "_os.open(_, _, dir_fd=_)" [name, m, fd]) s fun f s =>
  Go (fun e s => Do W h "_os.close(_)" [f] s (h e)) (W.call "_os.chmod(_, _)" [f, W.int 448]) s fun _ s => Do W h "_os.close(_)" [f] s (k ())
theorem permsAt_only : Only (fun a s R => PermsAtIs W a s (Ret R) (Err R)) fun a => resetpermsAt W a.1 a.2.1 a.2.2 := by
  intro ⟨a, b, c⟩ s R; rw [run_iff]; unfold PermsAtIs resetpermsAt chmodOpen; pusht []
end
end PyLean.TextLibs.Tf
