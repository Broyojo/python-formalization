import PyLean.TextLibs.Mb.File
import PyLean.TextLibs.Tar.OpenSpec

/-!
The statements about `_ProxyFile`, `_PartialFile` and the functions for files: each step with what comes after it.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace PyLean.TextLibs.Mb

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Ta
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B low self_ set_ lift)
open PyLean.TextLibs.Taf (catch_ tries_catch noAttr)
open PyLean.TextLibs.Sh (Only Go Ret Err run_iff tries_bind tries_pure tries_raise tries_ite tries_finally)

section
variable {U F O : Type} {W : PxW U F O} {h : PyExc → Px F × U → Prop} {s : Px F × U}

/-- The file, or AttributeError after it was dropped -/
def FileIs (h : PyExc → Px F × U → Prop) (s : Px F × U) (k : F → Prop) : Prop := match s.1.file with | some f => k f | none => h (noAttr s.1.cls "_file") s
theorem fileOf_iff {k : F → Px F × U → Prop} : Tries (fileOf s) k h ↔ FileIs h s fun f => k f s := by
  unfold fileOf FileIs; rw [tries_bind, tries_self]; cases s.1.file with
  | none => exact tries_raise
  | some f => exact tries_pure
theorem fileIs_congr {k k' : F → Prop} (H : ∀ f, k f ↔ k' f) : FileIs h s k ↔ FileIs h s k' := by unfold FileIs; cases s.1.file <;> simp [H]
/-- The file goes to `_pos`, the method is called with the size, and `_pos` is where the file is then; the bytes are what the method gave. An exception leaves `_pos`. -/
def ReadIs (W : PxW U F O) (n : Int) (r : F → Int → M U B) (h : PyExc → Px F × U → Prop) (s : Px F × U) (k : B → Px F × U → Prop) : Prop :=
  FileIs h s fun f => Out h (W.seek f s.1.pos none) s fun _ s => Out h (r f n) s fun b s => Out h (W.tell f) s fun p s => k b ({ s.1 with pos := some p }, s.2)
theorem read_iff {size : Option Int} {r : F → Int → M U B} {k : B → Px F × U → Prop} : Tries (proxyRead W size r s) k h ↔ ReadIs W (size.getD (-1)) r h s k := by
  unfold proxyRead ReadIs; dsimp only; rw [tries_bind, fileOf_iff]; refine fileIs_congr fun f => ?_
  pushO []
/-- For a `_PartialFile`: with no more than 0 bytes from `_pos` to `_stop` nothing is asked of the file but the method, and the answer is empty. Else the size is at most what is left, also for None and for a negative size. -/
def ReadByIs (W : PxW U F O) (a : Rd × Option Int) (h : PyExc → Px F × U → Prop) (s : Px F × U) (k : B → Px F × U → Prop) : Prop :=
  FileIs h s fun f => Out h (W.look a.1 f) s fun _ s =>
    if s.1.part = false then ReadIs W (a.2.getD (-1)) (fun _ => W.read a.1 f) h s k else
    match s.1.stop, s.1.pos with
    | some e, some p => if e ≤ p then k [] s else ReadIs W (match a.2 with | none => e - p | some n => if n < 0 then e - p else min n (e - p)) (fun _ => W.read a.1 f) h s k
    | e, p => h (.typeError s!"unsupported operand type(s) for -: '{kindN e}' and '{kindN p}'") s
theorem readBy_iff {a : Rd × Option Int} {k : B → Px F × U → Prop} : Tries (readBy W a.1 a.2 s) k h ↔ ReadByIs W a h s k := by
  unfold readBy ReadByIs; rw [tries_bind, fileOf_iff]; refine fileIs_congr fun f => ?_
  rw [tries_bind, tries_low]; refine tries_congr (fun _ u => ?_) fun _ _ => Iff.rfl
  dsimp only; rw [tries_bind, tries_self, tries_ite]; refine Taf.ite_swap' (by simp) ?_ read_iff
  unfold partialRead; rw [tries_bind, tries_self, tries_bind, tries_lift]; dsimp only
  cases s.1.stop with
  | none => exact Iff.rfl
  | some e => cases s.1.pos with
    | none => exact Iff.rfl
    | some p =>
      show Tries ((if e - p ≤ 0 then _ else _ : PM U F B) _) k h ↔ _
      rw [tries_ite]; refine ite_iff' (by omega) tries_pure ?_
      have x : (match a.2 with | none => some (e - p) | some n => if n < 0 ∨ n > e - p then some (e - p) else some n).getD (-1) = match a.2 with | none => e - p | some n => if n < 0 then e - p else min n (e - p) := by
        cases a.2 with
        | none => rfl
        | some n => dsimp only; by_cases a : n < 0
                    · simp [a]
                    · by_cases b : n > e - p
                      · simp [a, b]; omega
                      · simp [a, b]; omega
      rw [read_iff]; exact iff_of_eq (congrArg (fun z => ReadIs W z (fun _ => W.read a.1 f) h (s.1, u) k) x)
/-- A line by `readline()`; an empty one is the end. -/
def LineIs (W : PxW U F O) (h : PyExc → Px F × U → Prop) (s : Px F × U) (k : Option B → Px F × U → Prop) : Prop := ReadByIs W (.readline, none) h s fun l s => k (if l = [] then none else some l) s
theorem line_iff {k : Option B → Px F × U → Prop} : Tries (iterLine W s) k h ↔ LineIs W h s k := by
  unfold iterLine LineIs; rw [tries_bind, ← readBy_iff]; exact tries_congr (fun _ _ => tries_pure) fun _ _ => Iff.rfl
/-- Lines until the end, or until their length is at least the hint, if one is given: at least one line for a hint of 0 or less -/
def LinesIs (W : PxW U F O) (hint : Option Int) (h : PyExc → Px F × U → Prop) : Nat → List B → Px F × U → (List B → Px F × U → Prop) → Prop
  | 0, _, s, _ => h .modelFuel s
  | n + 1, acc, s, k => LineIs W h s fun l s => match l with
    | none => k acc s
    | some l => if ∃ m, hint = some m ∧ m ≤ ((acc ++ [l]).map List.length).sum then k (acc ++ [l]) s else LinesIs W hint h n (acc ++ [l]) s k
theorem lines_iff {hint : Option Int} {k : List B → Px F × U → Prop} : ∀ (n : Nat) (acc : List B) (s : Px F × U), Tries (readlines W n (hint.map (· - (acc.map List.length).sum)) acc s) k h ↔ LinesIs W hint h n acc s k
  | 0, _, _ => tries_raise
  | n + 1, acc, s => by
    unfold readlines LinesIs; rw [tries_bind, ← line_iff]; refine tries_congr (fun l s => ?_) fun _ _ => Iff.rfl
    cases l with
    | none => exact tries_pure
    | some l =>
      have IH := lines_iff (hint := hint) (k := k) n (acc ++ [l]) s
      cases hint with
      | none => simp only [Option.map_none, reduceCtorEq, false_and, exists_false, ite_false]; exact IH
      | some m =>
        have e : m - ((acc ++ [l]).map List.length).sum = m - (acc.map List.length).sum - l.length := by simp; omega
        simp only [Option.map_some] at IH ⊢
        rw [e] at IH; rw [tries_ite]
        refine ite_iff' ?_ tries_pure IH
        simp only [Option.some.injEq, exists_eq_left']; rw [← e]; omega
/-- `_pos`; for a `_PartialFile` less `_start` -/
def TellIs (h : PyExc → Px F × U → Prop) (s : Px F × U) (k : Option Int → Px F × U → Prop) : Prop :=
  if s.1.part = false then k s.1.pos s else match s.1.pos, s.1.start with
    | some p, some a => k (some (p - a)) s
    | p, a => h (.typeError s!"unsupported operand type(s) for -: '{kindN p}' and '{kindN a}'") s
theorem tell_iff {k : Option Int → Px F × U → Prop} : Tries (tell (U := U) s) k h ↔ TellIs h s k := by
  unfold tell TellIs; rw [tries_bind, tries_self, tries_ite]; refine Taf.ite_swap' (by simp) ?_ tries_pure
  rw [tries_bind, tries_lift]; cases s.1.pos <;> cases s.1.start <;> first | exact Iff.rfl | exact tries_pure
/-- The file goes to `from_` first, if there is one, then by the offset; `_pos` is where it is then. -/
def GoIs (W : PxW U F O) (from_ : Option (Option Int)) (offset whence : Int) (h : PyExc → Px F × U → Prop) (s : Px F × U) (k : Unit → Px F × U → Prop) : Prop :=
  let rest := fun f s => Out h (W.seek f (some offset) (some whence)) s fun _ s => Out h (W.tell f) s fun p s => k () ({ s.1 with pos := some p }, s.2)
  FileIs h s fun f => match from_ with | none => rest f s | some q => Out h (W.seek f q none) s fun _ s => rest f s
/-- For a `_ProxyFile` whence 1 starts from `_pos`, and any other whence is the file's own. For a `_PartialFile` whence 0 and 2 put `_pos` at `_start` and `_stop`, where it stays after an exception, and go on from there. -/
def SeekIs (W : PxW U F O) (a : Int × Int) (h : PyExc → Px F × U → Prop) (s : Px F × U) (k : Unit → Px F × U → Prop) : Prop :=
  if s.1.part = true ∧ a.2 = 0 then GoIs W (some s.1.start) a.1 1 h ({ s.1 with pos := s.1.start }, s.2) k
  else if s.1.part = true ∧ a.2 = 2 then GoIs W (some s.1.stop) a.1 1 h ({ s.1 with pos := s.1.stop }, s.2) k
  else GoIs W (if a.2 = 1 then some s.1.pos else none) a.1 a.2 h s k
theorem go_iff {o w : Int} {s : Px F × U} {k : Unit → Px F × U → Prop} : Tries (proxySeek W o w s) k h ↔ GoIs W (if w = 1 then some s.1.pos else none) o w h s k := by
  unfold proxySeek GoIs; dsimp only
  by_cases c : w = 1
  · simp only [c, ite_true]; pushO [fileOf_iff]; unfold FileIs
    cases e : s.1.file <;> simp only [e]
  · simp only [c, ite_false]; pushO [fileOf_iff]
theorem seek_iff {a : Int × Int} {k : Unit → Px F × U → Prop} : Tries (seek W a.1 a.2 s) k h ↔ SeekIs W a h s k := by
  unfold seek SeekIs; rw [tries_bind, tries_self, tries_ite]
  by_cases p : s.1.part = false
  · rw [ite_eq_left p, ite_eq_right (by simp [p]), ite_eq_right (by simp [p])]; exact go_iff
  · have p' : s.1.part = true := by simpa using p
    rw [ite_eq_right p, tries_ite]; refine ite_iff' (by simp [p']) ?_ ?_
    · rw [tries_bind, tries_set]; exact go_iff
    · rw [tries_ite]; refine ite_iff' (by simp [p']) ?_ go_iff
      rw [tries_bind, tries_set]; exact go_iff
/-- Nothing without the file. A `_PartialFile` drops it and does not close it; a `_ProxyFile` closes it, if it has a method for that, and drops it also after an exception. -/
def CloseIs (W : PxW U F O) (h : PyExc → Px F × U → Prop) (s : Px F × U) (k : Unit → Px F × U → Prop) : Prop :=
  let gone := fun s : Px F × U => ({ s.1 with file := none }, s.2)
  match s.1.file with
  | none => k () s
  | some f => if s.1.part = true then k () (gone s) else
    Out (fun e s => h e (gone s)) (W.has "close" f) s fun b s => if b = true then Out (fun e s => h e (gone s)) (W.close f) s fun _ s => k () (gone s) else k () (gone s)
theorem close_iff {k : Unit → Px F × U → Prop} : Tries (close W s) k h ↔ CloseIs W h s k := by
  unfold close CloseIs; rw [tries_bind, tries_self]; cases s.1.file with
  | none => exact tries_pure
  | some f =>
    dsimp only; rw [tries_ite]; refine ite_iff tries_set ?_
    rw [tries_finally]; unfold drop; pushO []
/-- The answer of the file's method of the same name -/
def PassIs (W : PxW U F O) (n : String) (h : PyExc → Px F × U → Prop) (s : Px F × U) (k : O → Px F × U → Prop) : Prop := FileIs h s fun f => Out h (W.ask n f) s k
theorem pass_iff {n : String} {k : O → Px F × U → Prop} : Tries (passOn W n s) k h ↔ PassIs W n h s k := by
  unfold passOn PassIs; rw [tries_bind, fileOf_iff]; exact fileIs_congr fun f => tries_low
/-- True without the file, False for a file without the attribute, else the attribute -/
def ClosedIs (W : PxW U F O) (h : PyExc → Px F × U → Prop) (s : Px F × U) (k : Bool ⊕ O → Px F × U → Prop) : Prop := match s.1.file with
  | none => k (.inl true) s
  | some f => Out h (W.has "closed" f) s fun b s => if b = true then Out h (W.ask "closed" f) s fun x s => k (.inr x) s else k (.inl false) s
theorem closed_iff {k : Bool ⊕ O → Px F × U → Prop} : Tries (closed W s) k h ↔ ClosedIs W h s k := by
  unfold closed ClosedIs; rw [tries_bind, tries_self]; cases s.1.file with
  | none => exact tries_pure
  | some f =>
    dsimp only; rw [tries_bind, tries_low]; refine tries_congr (fun b u => ?_) fun _ _ => Iff.rfl
    cases b <;> pushO [Bool.false_eq_true, ite_true, ite_false, reduceCtorEq]
end

/-! ### Only the mirrored bodies fulfil them -/

/-- cls, f, pos: a new object with the file and the position, which `tell` of the file gives for None -/
def ProxyInitSpec (g : ∀ {U F O : Type}, PxW U F O → T × F × Option Int → M U (Px F)) : Prop := ∀ (U F O : Type) (W : PxW U F O), Only (fun a u R =>
  let k := fun p => Ret R (⟨a.1, false, some a.2.1, some p, none, none⟩ : Px F)
  match a.2.2 with | none => Go (Err R) (W.tell a.2.1) u k | some p => k p u) (g W)
theorem proxyInit_spec : ProxyInitSpec fun W a => proxyInit W a.1 a.2.1 a.2.2 := by
  intro U F O W ⟨c, f, pos⟩ u R; rw [run_iff]; unfold proxyInit; dsimp only; rw [tries_bind]; cases pos with
  | none => exact tries_congr (fun _ _ => tries_pure.symm) fun _ _ => Iff.rfl
  | some p => dsimp only; rw [tries_pure, tries_pure]
/-- cls, f, start, stop: the same with the position at start, and both limits as they are given -/
def PartialInitSpec (g : ∀ {U F O : Type}, PxW U F O → T × F × Option Int × Option Int → M U (Px F)) : Prop := ∀ (U F O : Type) (W : PxW U F O), Only (fun a u R =>
  let k := fun p => Ret R (⟨a.1, true, some a.2.1, some p, a.2.2.1, a.2.2.2⟩ : Px F)
  match a.2.2.1 with | none => Go (Err R) (W.tell a.2.1) u k | some p => k p u) (g W)
theorem partialInit_spec : PartialInitSpec fun W a => partialInit W a.1 a.2.1 a.2.2.1 a.2.2.2 := by
  intro U F O W ⟨c, f, start, stop⟩ u R; rw [run_iff]; unfold partialInit proxyInit; dsimp only; rw [tries_bind, tries_bind]; cases start with
  | none => exact tries_congr (fun _ _ => by rw [tries_pure, tries_pure]) fun _ _ => Iff.rfl
  | some p => dsimp only; rw [tries_pure, tries_pure, tries_pure]
def PxOnly {A α : Type} (Steps : ∀ {U F O : Type}, PxW U F O → A → (PyExc → Px F × U → Prop) → Px F × U → (α → Px F × U → Prop) → Prop) (g : ∀ {U F O : Type}, PxW U F O → A → PM U F α) : Prop :=
  ∀ (U F O : Type) (W : PxW U F O), Only (fun a s R => Steps W a (Err R) s (Ret R)) (g W)
macro "runp" t:term : tactic => `(tactic| (intro _ _ _ _ _ _ _; rw [run_iff]; exact ($t).symm))
def ReadSpec (g : ∀ {U F O : Type}, PxW U F O → Rd × Option Int → PM U F B) : Prop := PxOnly (fun W => ReadByIs W) g
theorem read_spec : ReadSpec fun W a => readBy W a.1 a.2 := by runp readBy_iff
def LineSpec (g : ∀ {U F O : Type}, PxW U F O → Unit → PM U F (Option B)) : Prop := PxOnly (fun W _ => LineIs W) g
theorem line_spec : LineSpec fun W _ => iterLine W := by runp line_iff
def LinesSpec (g : ∀ {U F O : Type}, PxW U F O → Nat × Option Int → PM U F (List B)) : Prop := PxOnly (fun W a h s k => LinesIs W a.2 h a.1 [] s k) g
theorem lines_spec : LinesSpec fun W a => readlines W a.1 a.2 [] := by
  intro U F O W ⟨n, hint⟩ s R; rw [run_iff]
  have := lines_iff (W := W) (h := Err R) (hint := hint) (k := Ret R) n [] s
  have e : hint.map (· - ((([] : List B).map List.length).sum : Int)) = hint := by cases hint <;> simp
  rw [e] at this; exact this.symm
def TellSpec (g : ∀ {U F O : Type}, PxW U F O → Unit → PM U F (Option Int)) : Prop := PxOnly (fun _ _ => TellIs) g
theorem tell_spec : TellSpec fun _ _ => tell := by runp tell_iff
def SeekSpec (g : ∀ {U F O : Type}, PxW U F O → Int × Int → PM U F Unit) : Prop := PxOnly (fun W => SeekIs W) g
theorem seek_spec : SeekSpec fun W a => seek W a.1 a.2 := by runp seek_iff
def CloseSpec (g : ∀ {U F O : Type}, PxW U F O → Unit → PM U F Unit) : Prop := PxOnly (fun W _ => CloseIs W) g
theorem close_spec : CloseSpec fun W _ => close W := by runp close_iff
/-- For each of the four names the method of that name is asked. -/
def PassSpec (g : ∀ {U F : Type} {O : Type}, PxW U F O → String → PM U F O) : Prop := ∀ (U F O : Type) (W : PxW U F O), ∀ n ∈ ["readable", "writable", "seekable", "flush"], ∀ s R, PassIs W n (Err R) s (Ret R) ↔ R = g W n s
theorem pass_spec : PassSpec passOn := by intro U F O W n _ s R; rw [run_iff]; exact pass_iff.symm
def ClosedSpec (g : ∀ {U F O : Type}, PxW U F O → PM U F (Bool ⊕ O)) : Prop := ∀ (U F O : Type) (W : PxW U F O) s R, ClosedIs W (Err R) s (Ret R) ↔ R = g W s
theorem closed_spec : ClosedSpec closed := by intro U F O W s R; rw [run_iff]; exact closed_iff.symm
/-- `__enter__` gives the object itself and does nothing; `__exit__` is `close()`, whatever its arguments are, and gives None, so that an exception goes on. -/
def enter {F : Type} (s : Px F) : Px F := s
def exit {U F O A : Type} (W : PxW U F O) (_ : A) : PM U F Unit := close W
def WithSpec (en : ∀ {F : Type}, Px F → Px F) (ex : ∀ {U F O A : Type}, PxW U F O → A → PM U F Unit) : Prop := (∀ (F : Type) (s : Px F), en s = s) ∧ ∀ (U F O A : Type) (W : PxW U F O) (a : A) s R, CloseIs W (Err R) s (Ret R) ↔ R = ex W a s
theorem with_spec : WithSpec enter exit := ⟨fun _ _ => rfl, fun U F O A W a s R => by rw [run_iff]; exact close_iff.symm⟩

/-! ### The functions -/
section
variable {U F : Type} {W : LkW U F} {h : PyExc → U → Prop} {u : U}
/-- `<path>.<int of the time>.<host>.<pid>`, asked for in this order, opened with xb+ -/
def TemporaryIs (W : LkW U F) (path : T) (h : PyExc → U → Prop) (u : U) (k : F → U → Prop) : Prop :=
  Go h W.time u fun t u => Go h W.host u fun n u => Go h W.pid u fun p u => Go h (W.openF (path ++ [46] ++ Zf.dec t ++ [46] ++ n ++ [46] ++ Zf.dec p) (cs "xb+")) u k
theorem temporary_iff {path : T} {k : F → U → Prop} : Tries (createTemporary W path u) k h ↔ TemporaryIs W path h u k := by unfold createTemporary TemporaryIs createCarefully; pushO []
/-- flush, and fsync of the number if `os` has it; with `close` then close. An exception ends it. -/
def SyncIs (W : LkW U F) (close : Bool) (f : F) (h : PyExc → U → Prop) (u : U) (k : Unit → U → Prop) : Prop :=
  let fin := fun u => if close = true then Go h (W.close f) u k else k () u
  Go h (W.flush f) u fun _ u => if W.hasFsync = true then Go h (W.fileno f) u fun n u => Go h (W.fsync n) u fun _ u => fin u else fin u
theorem flush_iff {f : F} {k : Unit → U → Prop} : Tries (syncFlush W f u) k h ↔ SyncIs W false f h u k := by unfold syncFlush SyncIs; pushO [Bool.false_eq_true, ite_false]
theorem sclose_iff {f : F} {k : Unit → U → Prop} : Tries (syncClose W f u) k h ↔ SyncIs W true f h u k := by unfold syncClose syncFlush SyncIs; pushO [ite_true]
/-- The lock of `fcntl`, if there is that, is given back; then <name>.lock is removed if it exists, whoever has made it. -/
def UnlockIs (W : LkW U F) (f : F) (h : PyExc → U → Prop) (u : U) (k : Unit → U → Prop) : Prop :=
  let rest := fun u => Go h (W.exists_ (W.nameOf f ++ cs ".lock")) u fun b u => if b = true then Go h (W.remove (W.nameOf f ++ cs ".lock")) u k else k () u
  if W.fcntl = true then Go h (W.lockf f false) u fun _ u => rest u else rest u
theorem unlock_iff {f : F} {k : Unit → U → Prop} : Tries (unlockFile W f u) k h ↔ UnlockIs W f h u k := by unfold unlockFile UnlockIs lockName; pushO []
/-- Every exception on the way, `bad` with whether the lock file was made: the lock of `fcntl` is given back, a lock file that was made is removed, and the exception goes on, unless one of these raises.
First the lock of `fcntl` without waiting; an OSError with EAGAIN, EACCES or EROFS is an ExternalClashError. Then, with `dotlock`, a file <name>.lock.<time>.<host>.<pid> is made and closed; an OSError with EACCES or EROFS ends it well. It is linked to <name>.lock and unlinked, or, after an AttributeError or PermissionError of the link, renamed to it. A FileExistsError of these three removes it and is an ExternalClashError. -/
def LockIs (W : LkW U F) (f : F) (dot : Bool) (h : PyExc → U → Prop) (u : U) (k : Unit → U → Prop) : Prop :=
  let lock := W.nameOf f ++ cs ".lock"
  let bad := fun (made : Bool) e u =>
    let rest := fun u => if made = true then Go h (W.remove lock) u fun _ u => h e u else h e u
    if W.fcntl = true then Go h (W.lockf f false) u fun _ u => rest u else rest u
  let soft := fun e u => if W.isA "OSError" e = true ∧ (W.errno "EACCES" e = true ∨ W.errno "EROFS" e = true) then k () u else bad false e u
  let dotted := fun u => TemporaryIs W lock soft u fun p u => Go soft (W.close p) u fun _ u =>
    let there := fun (made : Bool) e u => if W.isA "FileExistsError" e = true then Go (bad made) (W.remove (W.nameOf p)) u fun _ u => bad made (clash (cs "dot lock unavailable: " ++ W.nameOf f)) u else bad made e u
    Tries (W.link (W.nameOf p) lock u) (fun _ u => Go (there true) (W.unlink (W.nameOf p)) u k) fun e u =>
      if W.isA "AttributeError" e = true ∨ W.isA "PermissionError" e = true then Go (there false) (W.rename (W.nameOf p) lock) u k else there false e u
  let next := fun u => if dot = true then dotted u else k () u
  if W.fcntl = true then Tries (W.lockf f true u) (fun _ u => next u) fun e u =>
    if W.isA "OSError" e = true ∧ (W.errno "EAGAIN" e = true ∨ W.errno "EACCES" e = true ∨ W.errno "EROFS" e = true) then bad false (clash (cs "lockf: lock unavailable: " ++ W.nameOf f)) u else bad false e u
  else next u
theorem away {m : M (Bool × U) Unit} {b : Bool} {k : Unit → U → Prop} : Tries ((fun u => let r := m (b, u); (r.1, r.2.2) : M U Unit) u) k h ↔ Tries (m (b, u)) (fun a s => k a s.2) fun e s => h e s.2 := by
  show Tries ((m (b, u)).1, (m (b, u)).2.2) k h ↔ _
  rcases m (b, u) with ⟨_ | _, _, _⟩ <;> simp only [tries_ok, tries_error]
theorem giveUp_iff {f : F} {e : PyExc} {b : Bool} {k : Unit → Bool × U → Prop} : Tries (giveUp W f e (b, u)) k (fun e s => h e s.2) ↔
    (let rest := fun u => if b = true then Go h (W.remove (W.nameOf f ++ cs ".lock")) u fun _ u => h e u else h e u
     if W.fcntl = true then Go h (W.lockf f false) u fun _ u => rest u else rest u) := by
  unfold giveUp lockName; pushO []
theorem ite_two {a b : Prop} [Decidable a] [Decidable b] {p q : Prop} : (if a ∧ b then p else q) = if a then (if b then p else q) else q := by by_cases a <;> by_cases b <;> simp [*]
theorem lock_iff {f : F} {dot : Bool} {k : Unit → U → Prop} : Tries (lockFile W f dot u) k h ↔ LockIs W f dot h u k := by
  unfold lockFile; rw [away]; unfold lockBody; rw [tries_catch]; simp only [ite_true]
  have g : (fun (e : PyExc) (s : Bool × U) => Tries (giveUp W f e s) (fun a s => k a s.2) fun e s => h e s.2) = fun e s =>
      (let rest := fun u => if s.1 = true then Go h (W.remove (W.nameOf f ++ cs ".lock")) u fun _ u => h e u else h e u
       if W.fcntl = true then Go h (W.lockf f false) s.2 fun _ u => rest u else rest s.2) := by
    funext e s; exact propext giveUp_iff
  rw [g]; unfold LockIs; dsimp only
  unfold lockF preLock dotLock linkUp lockName
  cases dot <;> cases W.fcntl <;> pushO [tries_catch, temporary_iff, Bool.or_eq_true, Bool.false_eq_true, ite_true, ite_false, ite_two]
end
def FunOnly {α : Type} (Steps : ∀ {U F : Type}, LkW U F → F → (PyExc → U → Prop) → U → (α → U → Prop) → Prop) (g : ∀ {U F : Type}, LkW U F → F → M U α) : Prop := ∀ (U F : Type) (W : LkW U F), Only (fun a u R => Steps W a (Err R) u (Ret R)) (g W)
def CarefulSpec (g : ∀ {U F : Type}, LkW U F → T → M U F) : Prop := ∀ (U F : Type) (W : LkW U F) p, g W p = W.openF p (cs "xb+")
theorem careful_spec : CarefulSpec createCarefully := fun _ _ _ _ => rfl
def TemporarySpec (g : ∀ {U F : Type}, LkW U F → T → M U F) : Prop := ∀ (U F : Type) (W : LkW U F), Only (fun a u R => TemporaryIs W a (Err R) u (Ret R)) (g W)
theorem temporary_spec : TemporarySpec createTemporary := by intro _ _ _ _ _ _; rw [run_iff]; exact temporary_iff.symm
def FlushSpec (g : ∀ {U F : Type}, LkW U F → F → M U Unit) : Prop := FunOnly (fun W => SyncIs W false) g
theorem flush_spec : FlushSpec syncFlush := by intro _ _ _ _ _ _; rw [run_iff]; exact flush_iff.symm
def ScloseSpec (g : ∀ {U F : Type}, LkW U F → F → M U Unit) : Prop := FunOnly (fun W => SyncIs W true) g
theorem sclose_spec : ScloseSpec syncClose := by intro _ _ _ _ _ _; rw [run_iff]; exact sclose_iff.symm
def UnlockSpec (g : ∀ {U F : Type}, LkW U F → F → M U Unit) : Prop := FunOnly (fun W => UnlockIs W) g
theorem unlock_spec : UnlockSpec unlockFile := by intro _ _ _ _ _ _; rw [run_iff]; exact unlock_iff.symm
def LockSpec (g : ∀ {U F : Type}, LkW U F → F × Bool → M U Unit) : Prop := ∀ (U F : Type) (W : LkW U F), Only (fun a u R => LockIs W a.1 a.2 (Err R) u (Ret R)) (g W)
theorem lock_spec : LockSpec fun W a => lockFile W a.1 a.2 := by intro _ _ _ _ _ _; rw [run_iff]; exact lock_iff.symm
end PyLean.TextLibs.Mb
