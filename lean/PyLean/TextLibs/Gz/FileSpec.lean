import PyLean.TextLibs.Gz.ReadSpec
import PyLean.TextLibs.Gz.File

/-!
What `GzipFile`, `_WriteBufferStream`, `open` and `main` of Lib/gzip.py do, step by step.
-/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Gz

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb PyLean.TextLibs.Zf
open PyLean.TextLibs.Wv (B low self_ set_ lift within num unle le)
open PyLean.TextLibs.Zm (Val)

section
variable {U O α β : Type} (W : GW U O)
abbrev HR (U O α : Type) := Rs (Gz O × U) α
/-- A method of `self.fileobj`; for None an AttributeError -/
def OnFile (n : String) (f : Nat → M U α) (s : Gz O × U) (R : HR U O β) (k : α → Gz O × U → Prop) : Prop := match s.1.fileobj with
  | none => Err R (noneAttr n) s
  | some p => Wv.Sub (f p) s.1 s.2 R fun a u => k a (s.1, u)
/-- A method of `self._buffer`, which may call methods of the object; for None an AttributeError -/
def OnBuf (n : String) (f : Nat → H U O α) (s : Gz O × U) (R : HR U O β) (k : α → Gz O × U → Prop) : Prop := match s.1.buffer with
  | none => Err R (noneAttr n) s
  | some p => Then (f p s) R k
/-- An attribute that is only there after `__init__` has set it -/
def Has (n : String) (x : Option α) (s : Gz O × U) (R : HR U O β) (k : α → Prop) : Prop := match x with
  | none => Err R (noAt s.1.cls n) s
  | some a => k a
/-- `ValueError: I/O operation on closed file` when `fileobj` is None -/
def Open (s : Gz O × U) (R : HR U O β) (k : Prop) : Prop := if s.1.fileobj = none then Err R (.valueError "I/O operation on closed file") s else k
theorem onFile_iff (n : String) (f : Nat → M U α) (s : Gz O × U) (R : HR U O β) (k : α → Gz O × U → Prop) : Then (onFile n f s) R k ↔ OnFile n f s R k := by
  unfold onFile OnFile; ways []; rcases s.1.fileobj with _ | p <;> dsimp only <;> ways []
theorem onBuf_iff (n : String) (f : Nat → H U O α) (s : Gz O × U) (R : HR U O β) (k : α → Gz O × U → Prop) : Then (onBuf n f s) R k ↔ OnBuf n f s R k := by
  unfold onBuf OnBuf; ways []; rcases s.1.buffer with _ | p <;> dsimp only <;> ways []
theorem attr_iff (n : String) (f : Gz O → Option α) (s : Gz O × U) (R : HR U O β) (k : α → Gz O × U → Prop) : Then (attr n f s) R k ↔ Has n (f s.1) s R fun a => k a s := by
  unfold attr Has; ways []; rcases f s.1 with _ | p <;> dsimp only <;> ways []
theorem open_iff (s : Gz O × U) (R : HR U O β) (k : Unit → Gz O × U → Prop) : Then (notClosed s) R k ↔ Open s R (k () s) := by
  unfold notClosed Open closedErr; ways []
theorem onFile_congr {n : String} {f : Nat → M U α} {s : Gz O × U} {R : HR U O β} {k k' : α → Gz O × U → Prop} (h : ∀ a s, k a s ↔ k' a s) : OnFile n f s R k ↔ OnFile n f s R k' := by
  have : k = k' := by funext a v; exact propext (h a v)
  rw [this]
theorem onBuf_congr {n : String} {f : Nat → H U O α} {s : Gz O × U} {R : HR U O β} {k k' : α → Gz O × U → Prop} (h : ∀ a s, k a s ↔ k' a s) : OnBuf n f s R k ↔ OnBuf n f s R k' := by
  have : k = k' := by funext a v; exact propext (h a v)
  rw [this]
theorem has_congr {n : String} {x : Option α} {s : Gz O × U} {R : HR U O β} {k k' : α → Prop} (h : ∀ a, k a ↔ k' a) : Has n x s R k ↔ Has n x s R k' := by
  have : k = k' := by funext a; exact propext (h a)
  rw [this]
theorem open_congr {s : Gz O × U} {R : HR U O β} {k k' : Prop} (h : k ↔ k') : Open s R k ↔ Open s R k' := by rw [propext h]
macro "gof" : tactic => `(tactic| repeat' first
  | exact Iff.rfl
  | refine onFile_congr fun _ _ => ?_
  | refine onBuf_congr fun _ _ => ?_
  | refine has_congr fun _ => ?_
  | refine open_congr ?_
  | refine Wv.sub_congr fun _ _ => ?_
  | refine Wv.within_congr fun _ _ _ => ?_
  | refine then_congr fun _ _ => ?_
  | refine ite_iff ?_ ?_)

/-! ### Closing -/

/-- `fileobj` is None first; then `myfileobj` is None and, if there was one, that file is closed. -/
def ShutSteps : Gz O × U → HR U O Unit → Prop := fun s R => match s.1.my with
  | none => Ret R () ({ s.1 with fileobj := none }, s.2)
  | some f => let g := { s.1 with fileobj := none, my := none }
    Wv.Sub (W.close f) g s.2 R fun _ u => Ret R () (g, u)
theorem shut_only : Only (fun (_ : Unit) => ShutSteps W) fun _ => shut W := by
  intro _ s R
  rw [then_run]; simp only [shut, ShutSteps]; ways []
  rcases h : s.1.my with _ | f <;> dsimp only <;> ways []
/-- What `close` writes: the buffer is flushed, the end of the compressor, the crc and the size modulo 2^32, each in four bytes -/
def TailSteps : Nat → Gz O × U → HR U O Unit → Prop := fun f s R =>
  OnBuf "flush" W.bflush s R fun _ s => Has "compress" s.1.compress s R fun o => Wv.Sub (W.cflush o none) s.1 s.2 R fun z u => Wv.Sub (W.write f z) s.1 u R fun _ u =>
    Has "crc" s.1.crc (s.1, u) R fun c => if ¬(0 ≤ c ∧ c < 4294967296) then Err R u32Err (s.1, u) else Wv.Sub (W.write f (le 4 c.toNat)) s.1 u R fun _ u =>
    Has "size" s.1.size (s.1, u) R fun n => if ¬(0 ≤ andI n 4294967295 ∧ andI n 4294967295 < 4294967296) then Err R u32Err (s.1, u) else Wv.Sub (W.write f (le 4 (andI n 4294967295).toNat)) s.1 u R fun _ u => Ret R () (s.1, u)
theorem ite_not_iff {c P Q : Prop} [Decidable c] : (if c then P else Q) ↔ if ¬c then Q else P := by split <;> simp [*]
theorem tail_only : Only (TailSteps W) (tail W) := by
  intro f s R
  rw [then_run]; simp only [tail, TailSteps]; ways [onBuf_iff, attr_iff, u32_iff]
  refine onBuf_congr fun _ s => has_congr fun o => Wv.sub_congr fun z u => Wv.sub_congr fun _ u => has_congr fun c => ?_
  rw [ite_not_iff (c := 0 ≤ c ∧ _)]
  refine ite_iff Iff.rfl (Wv.sub_congr fun _ u => has_congr fun n => ?_)
  rw [ite_not_iff (c := 0 ≤ andI n _ ∧ _)]
/-- Nothing for an object that is closed, has no buffer or whose buffer is closed. Else, in write mode, the end is written to the file that the object had, in read mode the buffer is closed; and then, also after an exception, the object is closed; an exception of the last replaces the first. -/
def CloseSteps : Gz O × U → HR U O Unit → Prop := fun s R => match s.1.fileobj, s.1.buffer with
  | some f, some b => Then (W.bclosed b s) R fun c s =>
    if c = true then Ret R () s else
      let r := if s.1.mode = some wb then tail W f s else if s.1.mode = some rb then onBuf "close" W.bclose s else (.ok (), s)
      Then (shut W r.2) R fun _ s => R = (r.1, s)
  | _, _ => Ret R () s
theorem close_only : Only (fun (_ : Unit) => CloseSteps W) fun _ => gzClose W := by
  intro _ s R
  rw [then_run]; simp only [gzClose, CloseSteps]; ways []
  rcases s.1.fileobj with _ | f <;> dsimp only <;> ways []
  rcases s.1.buffer with _ | b <;> dsimp only <;> ways []
  refine then_congr fun c s => ite_iff Iff.rfl ?_
  rw [then_finally]
  have e : ((do let g ← self_; if g.mode = some wb then tail W f else if g.mode = some rb then onBuf "close" W.bclose else pure ()) : H U O Unit) s =
      if s.1.mode = some wb then tail W f s else if s.1.mode = some rb then onBuf "close" W.bclose s else (.ok (), s) := by
    rw [bind_run]; simp only [self_]; split
    · rfl
    · split <;> rfl
  rw [e]
  refine then_congr fun _ s' => ?_
  rw [then_last]
/-- An open file in write mode is a warning. Then, if it is still open, it is closed; an exception of that is only printed. -/
def DelSteps : Gz O × U → HR U O Unit → Prop := fun s R =>
  let go (s : Gz O × U) : Prop := if s.1.fileobj = none then Ret R () s else Tries (gzClose W s) (Ret R) fun e s => Wv.Sub (W.unraisable e) s.1 s.2 R fun _ u => Ret R () (s.1, u)
  if s.1.mode = some wb ∧ s.1.fileobj ≠ none then Wv.Sub W.warnOpen s.1 s.2 R fun _ u => go (s.1, u) else go s
theorem del_only : Only (fun (_ : Unit) => DelSteps W) fun _ => gzDel W := by
  intro _ s R
  rw [then_run]; simp only [gzDel, DelSteps]; ways [then_try]
  have key : ∀ s : Gz O × U, (if s.1.fileobj = none then R = (.ok (), s) else Tries (gzClose W s) (Ret R) fun e s => Wv.Sub (W.unraisable e) s.1 s.2 R fun _ u => R = (.ok (), s.1, u)) ↔
      if s.1.fileobj ≠ none then Tries (gzClose W s) (fun a s => R = (.ok a, s)) fun e s => Wv.Sub (W.unraisable e) s.1 s.2 R fun _ u => R = (.ok (), s.1, u) else R = (.ok (), s) := by
    intro s; by_cases h : s.1.fileobj = none <;> simp only [h, ne_eq, not_true, not_false_eq_true, if_true, if_false] <;> exact Iff.rfl
  exact ite_iff (Wv.sub_congr fun _ u => key (s.1, u)) (key s)

/-! ### The header and the start -/

/-- The name, the crc of nothing, and 0 for the size and the place -/
def InitWriteSpec (f : Name → H U O Unit) : Prop := ∀ n s, f n s = (.ok (), { s.1 with name := some n, crc := some (W.crc32 [] 0), size := some 0, offset := some 0 }, s.2)
theorem initWrite_proven : InitWriteSpec W (initWrite W) := fun _ _ => rfl
/-- The name in the header: the part behind the last slash, for a str only if each character is a byte in Latin-1; `.gz` at its end is taken away -/
def HeadNameSpec (f : Name → B) : Prop := (∀ b, W.basename b = b → (∀ c, b ≠ c ++ [46, 103, 122]) → f (.bytes b) = b) ∧ (∀ b c, W.basename b = c ++ [46, 103, 122] → f (.bytes b) = c) ∧
  (∀ t, (∃ c ∈ W.basename t, 256 ≤ c) → f (.str t) = []) ∧ (∀ t, (∀ c ∈ W.basename t, c < 256) → f (.str t) = f (.bytes t)) ∧ ∀ n, f (.obj n) = []
theorem cut_gz (c : B) : (if (c ++ [46, 103, 122]).drop ((c ++ [46, 103, 122]).length - 3) = [46, 103, 122] then (c ++ [46, 103, 122]).take ((c ++ [46, 103, 122]).length - 3) else c ++ [46, 103, 122]) = c := by
  have : (c ++ [46, 103, 122]).length - 3 = c.length := by simp
  rw [this]; simp
theorem headName_proven : HeadNameSpec W (headName W) := by
  refine ⟨fun b hb h => ?_, fun b c h => ?_, fun t ⟨c, hc, h⟩ => ?_, fun t h => ?_, fun _ => rfl⟩
  · simp only [headName, hb]
    rw [if_neg]
    intro hd
    exact h (b.take (b.length - 3)) (by conv => lhs; rw [← List.take_append_drop (b.length - 3) b, hd])
  · simp only [headName, h]; exact cut_gz c
  · simp only [headName]; rw [if_neg]; simp only [List.all_eq_true, decide_eq_true_eq]; intro h'; have := h' c hc; omega
  · simp only [headName]; rw [if_pos]; simpa [List.all_eq_true] using h
/-- Each part goes to the file on its own: 1F 8B; 08; the flag 8 if there is a name; the time that was given, or that of the clock, in four bytes; 2 for level 9, 4 for level 1, else 0; 255; the name with a byte 0. -/
def HeaderOutSteps : Int → Gz O × U → HR U O Unit → Prop := fun level s R =>
  OnFile "write" (fun p => W.write p [31, 139]) s R fun _ s => OnFile "write" (fun p => W.write p [8]) s R fun _ s =>
  Has "name" s.1.name s R fun n =>
  let name := headName W n
  OnFile "write" (fun p => W.write p [if name ≠ [] then 8 else 0]) s R fun _ s => Has "_write_mtime" s.1.wmtime s R fun t =>
  let go (t : Tm) (s : Gz O × U) : Prop :=
    if ¬(0 ≤ t.secs ∧ t.secs < 4294967296) then Err R u32Err s else OnFile "write" (fun p => W.write p (le 4 t.secs.toNat)) s R fun _ s =>
    OnFile "write" (fun p => W.write p [if level = 9 then 2 else if level = 1 then 4 else 0]) s R fun _ s => OnFile "write" (fun p => W.write p [255]) s R fun _ s =>
    if name ≠ [] then OnFile "write" (fun p => W.write p (name ++ [0])) s R fun _ s => Ret R () s else Ret R () s
  match t with | some t => go t s | none => Wv.Sub W.now s.1 s.2 R fun t u => go t (s.1, u)
theorem headerOut_only : Only (HeaderOutSteps W) (writeHeader W) := by
  intro level s R
  rw [then_run]; simp only [writeHeader, HeaderOutSteps]; ways [onFile_iff, attr_iff, u32_iff]
  refine onFile_congr fun _ s => onFile_congr fun _ s => has_congr fun n => onFile_congr fun _ s => has_congr fun t => ?_
  rcases t with _ | t <;> dsimp only <;> ways [onFile_iff, attr_iff, u32_iff]
  · refine Wv.sub_congr fun t u => ?_
    rw [ite_not_iff (c := 0 ≤ t.secs ∧ _)]
  · rw [ite_not_iff (c := 0 ≤ t.secs ∧ _)]
/-- The file: the one that is given, or a new one that `myfileobj` keeps -/
def FileThen (a : Args) (mode : Option T) (s : Gz O × U) (R : HR U O β) (k : Nat → Gz O × U → Prop) : Prop := match a.file with
  | some f => k f s
  | none => Wv.Sub (W.openF (a.filename.getD (.obj 0)) (orRb mode)) s.1 s.2 R fun f u => k f ({ s.1 with my := some f }, u)
/-- The name: `os.fspath` of the one that is given, else that of the file if it is a str or bytes, else the empty str -/
def NameThen (a : Args) (f : Nat) (s : Gz O × U) (R : HR U O β) (k : Name → Gz O × U → Prop) : Prop := match a.filename with
  | some n => Wv.Sub (W.fspath n) s.1 s.2 R fun n u => k n (s.1, u)
  | none => Wv.Sub (W.nameOf f) s.1 s.2 R fun n u => k (match n with | .obj _ => .str [] | n => n) (s.1, u)
/-- The mode: the one that is given, else that of the file -/
def ModeThen (mode : Option T) (f : Nat) (s : Gz O × U) (R : HR U O β) (k : T → Gz O × U → Prop) : Prop := match mode with
  | some m => k m s
  | none => Wv.Sub (W.modeOf f) s.1 s.2 R fun m u => Val m (s.1, u) R fun m => k m (s.1, u)
/-- What is in the `try`. For r the mode is rb, and the reader is made before the name is set; for w, a and x a mode that is only that of the file is a warning; the mode is wb, the numbers begin, the compressor of the level is made, the time and the size of the buffer are kept, and the writer is made.
`fileobj` is set after all that; in write mode the header is written then. -/
def TrySteps : Args × Option T → Gz O × U → HR U O Unit → Prop := fun a s R =>
  FileThen W a.1 a.2 s R fun f s => NameThen W a.1 f s R fun n s => ModeThen W a.2 f s R fun m s =>
    let done (s : Gz O × U) : Prop := let s := ({ s.1 with fileobj := some f }, s.2)
      if s.1.mode = some wb then Then (writeHeader W a.1.level s) R fun _ s => Ret R () s else Ret R () s
    if m.head? = some 114 then Then (W.newReader f ({ s.1 with mode := some rb }, s.2)) R fun b s => done ({ s.1 with buffer := some b, name := some n }, s.2)
    else if m.head? = some 119 ∨ m.head? = some 97 ∨ m.head? = some 120 then
      let go (s : Gz O × U) : Prop :=
        let g := { s.1 with mode := some wb, name := some n, crc := some (W.crc32 [] 0), size := some 0, offset := some 0 }
        Wv.Sub (W.cobj a.1.level) g s.2 R fun c u => Then (W.newWriter 524288 ({ g with compress := some c, wmtime := some a.1.mtime, bufsize := some 524288 }, u)) R fun b s => done ({ s.1 with buffer := some b }, s.2)
      if a.2 = none then Wv.Sub W.warnMode s.1 s.2 R fun _ u => go (s.1, u) else go s
    else Err R (badMode m) s
theorem file_iff (a : Args) (mode : Option T) (s : Gz O × U) (R : HR U O β) (k : Nat → Gz O × U → Prop) : Then (pickFile W a mode s) R k ↔ FileThen W a mode s R k := by
  unfold FileThen pickFile; rcases a.file with _ | f <;> dsimp only <;> ways []
theorem nameThen_iff (a : Args) (f : Nat) (s : Gz O × U) (R : HR U O β) (k : Name → Gz O × U → Prop) : Then (pickName W a f s) R k ↔ NameThen W a f s R k := by
  unfold NameThen pickName; rcases a.filename with _ | f <;> dsimp only <;> ways []
  refine Wv.sub_congr fun n u => ?_
  cases n <;> dsimp only <;> ways []
theorem mode_iff (mode : Option T) (f : Nat) (s : Gz O × U) (R : HR U O β) (k : T → Gz O × U → Prop) : Then (pickMode W mode f s) R k ↔ ModeThen W mode f s R k := by
  unfold ModeThen Val pickMode; rcases mode with _ | f <;> dsimp only <;> ways [Wv.lift_iff]
theorem fileThen_congr {a : Args} {mode : Option T} {s : Gz O × U} {R : HR U O β} {k k' : Nat → Gz O × U → Prop} (h : ∀ a s, k a s ↔ k' a s) : FileThen W a mode s R k ↔ FileThen W a mode s R k' := by
  have : k = k' := by funext a v; exact propext (h a v)
  rw [this]
theorem nameThen_congr {a : Args} {f : Nat} {s : Gz O × U} {R : HR U O β} {k k' : Name → Gz O × U → Prop} (h : ∀ a s, k a s ↔ k' a s) : NameThen W a f s R k ↔ NameThen W a f s R k' := by
  have : k = k' := by funext a v; exact propext (h a v)
  rw [this]
theorem modeThen_congr {mode : Option T} {f : Nat} {s : Gz O × U} {R : HR U O β} {k k' : T → Gz O × U → Prop} (h : ∀ a s, k a s ↔ k' a s) : ModeThen W mode f s R k ↔ ModeThen W mode f s R k' := by
  have : k = k' := by funext a v; exact propext (h a v)
  rw [this]
theorem try_only : Only (TrySteps W) fun a => initTry W a.1 a.2 := by
  intro a s R
  rw [then_run]; simp only [initTry, TrySteps]
  rw [then_bind, file_iff]; refine fileThen_congr W fun f s => ?_
  rw [then_bind, nameThen_iff]; refine nameThen_congr W fun n s => ?_
  rw [then_bind, mode_iff]; refine modeThen_congr W fun m s => ?_
  simp only [initWrite]
  ways []
  gof
/-- Three attributes are None first. A mode with t or U is refused there. The mode gets its b at the end. Any exception of the rest closes the file if it was opened here, and goes on. -/
def InitSteps : Args → Gz O × U → HR U O Unit → Prop := fun a s R =>
  let s := ({ s.1 with mode := none, fileobj := none, buffer := none }, s.2)
  let bad : T → Prop := fun m => 116 ∈ m ∨ 85 ∈ m
  if bad (a.mode.getD []) then Err R (badMode (a.mode.getD [])) s
  else
    let mode := match a.mode with | some (c :: m) => if 98 ∈ c :: m then some (c :: m) else some (c :: m ++ [98]) | m => m
    Tries (initTry W a mode s) (Ret R) fun e s => Then (shut W s) R fun _ s => Err R e s
theorem init_only : Only (InitSteps W) (gzInit W) := by
  intro a s R
  rw [then_run]; simp only [gzInit, InitSteps]; ways [then_try]
  rcases hm : a.mode with _ | _ | ⟨c, m⟩ <;> simp only [Option.getD_none, Option.getD_some, List.contains_eq_mem, List.not_mem_nil, ne_eq, not_true, false_and, or_false, if_false, reduceCtorEq, not_false_eq_true, true_and, decide_eq_true_eq, decide_eq_false_iff_not]
  · exact Iff.rfl
  · exact Iff.rfl
  · refine ite_iff Iff.rfl ?_
    by_cases h : 98 ∈ c :: m <;> simp only [h, if_true, if_false, not_true, not_false_eq_true] <;> exact Iff.rfl

/-! ### Writing -/

/-- Closed, then not opened for writing, are refused; then the bytes go to the buffer, whose answer is given. Data without bytes is refused by the buffer. -/
def WriteSteps : Py B → Gz O × U → HR U O Int → Prop := fun d s R => Open s R (if s.1.mode ≠ some wb then Err R (ebadf "write() on read-only GzipFile object") s else OnBuf "write" (fun b => W.bwrite b d) s R (Ret R))
theorem write_only : Only (WriteSteps W) (gzWrite W) := by
  intro d s R
  rw [then_run]; simp only [gzWrite, WriteSteps]; ways [open_iff, onBuf_iff]
  unfold Open
  by_cases h : s.1.fileobj = none <;> simp only [h, if_true, if_false]
  exact ite_iff Iff.rfl Iff.rfl
/-- Data that is no buffer is a TypeError. No bytes do nothing at all. Else what the compressor gives is written to the file; then the size, the crc and the place get the data, each after the one before. The number of the bytes is given. -/
def WriteRawSteps : Py B → Gz O × U → HR U O Int → Prop := fun d s R => Val d s R fun d =>
  if d = [] then Ret R 0 s
  else OnFile "write" pure s R fun p s => Has "compress" s.1.compress s R fun o => Wv.Sub (W.comp o d) s.1 s.2 R fun z u => Wv.Sub (W.write p z) s.1 u R fun _ u =>
    Has "size" s.1.size (s.1, u) R fun n => let g := { s.1 with size := some (n + d.length) }
    Has "crc" s.1.crc (g, u) R fun c => let g := { g with crc := some (W.crc32 d c) }
    Has "offset" s.1.offset (g, u) R fun o => Ret R d.length ({ g with offset := some (o + d.length) }, u)
theorem writeRaw_only : Only (WriteRawSteps W) (writeRaw W) := by
  intro d s R
  rw [then_run]; simp only [writeRaw, WriteRawSteps, Val]; ways [Wv.lift_iff]
  refine and_congr Iff.rfl (forall_congr' fun a => imp_congr Iff.rfl ?_)
  ways [onFile_iff, attr_iff]
  gof
/-- In write mode the buffer and what the compressor holds go to the file, which is flushed too; in read mode nothing is done. -/
def FlushSteps : Int → Gz O × U → HR U O Unit → Prop := fun m s R => Open s R (if s.1.mode = some wb then OnBuf "flush" W.bflush s R fun _ s =>
    OnFile "write" pure s R fun p s => Has "compress" s.1.compress s R fun o => Wv.Sub (W.cflush o (some m)) s.1 s.2 R fun z u => Wv.Sub (W.write p z) s.1 u R fun _ u => OnFile "flush" W.fflush (s.1, u) R (Ret R)
  else Ret R () s)
theorem flush_only : Only (FlushSteps W) (gzFlush W) := by
  intro m s R
  rw [then_run]; simp only [gzFlush, FlushSteps]; ways [open_iff, onBuf_iff]
  ways [onFile_iff, attr_iff]
  gof

/-! ### Reading -/

/-- An open object in read mode is asked for: closed is said before the mode. -/
def Readable (caller : String) (s : Gz O × U) (R : HR U O β) (k : Prop) : Prop := Open s R (if s.1.mode ≠ some rb then Err R (ebadf (caller ++ "() on write-only GzipFile object")) s else k)
def CheckReadSpec (f : String → H U O Unit) : Prop := ∀ caller s, f caller s = if s.1.mode = some rb then (.ok (), s) else (.error (.named "OSError" (s!"[Errno 9] {caller}() on write-only GzipFile object")), s)
theorem checkRead_proven : CheckReadSpec (U := U) (O := O) checkRead := by
  intro c s; simp only [checkRead, bind_run, self_]; by_cases h : s.1.mode = some rb <;> simp [h, pure_run, raise_run, ebadf, toString, String.append_assoc]
theorem check_iff (c : String) (s : Gz O × U) (R : HR U O β) (k : Unit → Gz O × U → Prop) : Then (checkRead c s) R k ↔ if s.1.mode ≠ some rb then Err R (ebadf (c ++ "() on write-only GzipFile object")) s else k () s := by
  unfold checkRead; ways []
/-- Each of them checks, and then gives what the method of the buffer with the same name gives for the same argument; `read1` asks for 131072 if the size is negative. -/
def ReadsSpec (read read1 peek : Int → H U O B) (into into1 : Nat → H U O Int) : Prop :=
  Only (fun n s R => Readable "read" s R (OnBuf "read" (fun b => W.bread b n) s R (Ret R))) read ∧
  Only (fun n s R => Readable "read1" s R (OnBuf "read1" (fun b => W.bread1 b (if n < 0 then 131072 else n)) s R (Ret R))) read1 ∧
  Only (fun n s R => Readable "peek" s R (OnBuf "peek" (fun b => W.bpeek b n) s R (Ret R))) peek ∧
  Only (fun n s R => Readable "readinto" s R (OnBuf "readinto" (fun b => W.binto b n) s R (Ret R))) into ∧
  Only (fun n s R => Readable "readinto1" s R (OnBuf "readinto1" (fun b => W.binto1 b n) s R (Ret R))) into1
theorem reads_proven : ReadsSpec W (gzRead W) (gzRead1 W) (gzPeek W) (gzInto W) (gzInto1 W) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro n s R <;> rw [then_run] <;> simp only [gzRead, gzRead1, gzPeek, gzInto, gzInto1, reads, Readable] <;> ways [open_iff, check_iff, onBuf_iff] <;> exact Iff.rfl
/-- `readline` checks only that the object is open: the buffer of a writer refuses it itself. -/
def LineSteps : Int → Gz O × U → HR U O B → Prop := fun n s R => Open s R (OnBuf "readline" (fun b => W.bline b n) s R (Ret R))
theorem line_only : Only (LineSteps W) (gzLine W) := by
  intro n s R; rw [then_run]; simp only [gzLine, LineSteps]; ways [open_iff, onBuf_iff]; exact Iff.rfl
/-- `rewind`: only the mode is checked here; the buffer goes to 0. -/
def RewSteps : Gz O × U → HR U O Unit → Prop := fun s R => if s.1.mode ≠ some rb then Err R (.named "OSError" "Can't rewind in write mode") s else OnBuf "seek" (fun b => W.bseek b 0 0) s R fun _ s => Ret R () s
theorem rew_only : Only (fun (_ : Unit) => RewSteps W) fun _ => gzRewind W := by
  intro _ s R; rw [then_run]; simp only [gzRewind, RewSteps]; ways [onBuf_iff]

/-! ### Places -/

/-- `k` times `size` bytes of 0 are written; the first exception ends it. -/
def ZerosOut (size : Nat) : Nat → Gz O × U → HR U O β → (Gz O × U → Prop) → Prop
  | 0, s, _, go => go s
  | k + 1, s, R, go => Then (gzWrite W (.ok (List.replicate size 0)) s) R fun _ s => ZerosOut size k s R go
theorem zerosOut_iff (size : Nat) : ∀ (k : Nat) (s : Gz O × U) (R : HR U O β) (go : Gz O × U → Prop), Then (writeZeros W size k s) R (fun _ s => go s) ↔ ZerosOut W size k s R go
  | 0, s, R, go => by simp only [writeZeros, ZerosOut]; ways []
  | k + 1, s, R, go => by
    simp only [writeZeros, ZerosOut]; ways []
    exact then_congr fun _ s => zerosOut_iff size k s R go
/-- For a writer: open; the buffer is flushed; a place from the begin or from here, not from the end; not before the place that it has. The bytes of 0 up to there are written, first in pieces of the size of the buffer, then the rest, also if that is nothing. The place that is given is that of the attribute, which does not count what is still in the buffer.
For a reader: open, and what the buffer says. For an object with no mode the attribute. -/
def SeekSteps : Int × Int → Gz O × U → HR U O Int → Prop := fun a s R =>
  if s.1.mode = some wb then Open s R (OnBuf "flush" W.bflush s R fun _ s =>
    let go (to : Int) : Prop := Has "offset" s.1.offset s R fun own =>
      if to < own then Err R (.named "OSError" "Negative seek in write mode") s
      else Has "_buffer_size" s.1.bufsize s R fun size => ZerosOut W size.toNat ((to - own) / size).toNat s R fun s =>
        Then (gzWrite W (.ok (List.replicate ((to - own) % size).toNat 0)) s) R fun _ s => Has "offset" s.1.offset s R fun o => Ret R o s
    if a.2 = 0 then go a.1 else if a.2 = 1 then Has "offset" s.1.offset s R fun own => go (own + a.1) else Err R (.valueError "Seek from end not supported") s)
  else if s.1.mode = some rb then Open s R (OnBuf "seek" (fun b => W.bseek b a.1 a.2) s R (Ret R))
  else Has "offset" s.1.offset s R fun o => Ret R o s
theorem seek_only : Only (SeekSteps W) fun a => gzSeek W a.1 a.2 := by
  intro a s R
  rw [then_run]; simp only [gzSeek, seekWrite, SeekSteps]; ways [open_iff, onBuf_iff, attr_iff, zerosOut_iff]
  gof
/-- `tell`: open; the buffer is flushed; then what `seek(0, 1)` gives. -/
def TellSteps : Gz O × U → HR U O Int → Prop := fun s R => Open s R (OnBuf "flush" W.bflush s R fun _ s => R = gzSeek W 0 1 s)
theorem tell_only : Only (fun (_ : Unit) => TellSteps W) fun _ => gzTell W := by
  intro _ s R
  rw [then_run]; simp only [gzTell, TellSteps]; ways [open_iff, onBuf_iff]
  exact open_congr (onBuf_congr fun _ s => then_run)

/-! ### What only asks -/

/-- `closed`, `readable`, `writable` and `seekable` give a bool, and nothing changes; `seekable` is a constant body: True, for a writer too. `mtime` is the time that the reader has last seen, asked from the buffer, and `fileno` that of the file; for None both are AttributeErrors. -/
def AskSpec (closed readable writable seekable : H U O Bool) (mtime : H U O (Option Int)) (fileno : H U O Int) : Prop :=
  (∀ s, closed s = (.ok (decide (s.1.fileobj = none)), s)) ∧ (∀ s, readable s = (.ok (decide (s.1.mode = some rb)), s)) ∧ (∀ s, writable s = (.ok (decide (s.1.mode = some wb)), s)) ∧ (∀ s, seekable s = (.ok true, s)) ∧
  Only (fun (_ : Unit) s R => OnBuf "raw" W.bmtime s R (Ret R)) (fun _ => mtime) ∧ Only (fun (_ : Unit) s R => OnFile "fileno" W.fileno s R (Ret R)) fun _ => fileno
theorem ask_proven : AskSpec W gzClosed gzReadable gzWritable gzSeekable (gzMtime W) (gzFileno W) := by
  refine ⟨fun s => ?_, fun s => rfl, fun s => rfl, fun s => rfl, fun _ s R => ?_, fun _ s R => ?_⟩
  · simp only [gzClosed, bind_run, self_, pure_run]; cases s.1.fileobj <;> rfl
  · rw [then_run]; simp only [gzMtime]; ways [onBuf_iff]; exact Iff.rfl
  · rw [then_run]; simp only [gzFileno]; ways [onFile_iff]; exact Iff.rfl
/-- The repr of the file without its first and last character, between `<gzip ` and the id in hex -/
def ReprSteps : Gz O × U → HR U O T → Prop := fun s R => Wv.Sub (W.reprOf s.1.fileobj) s.1 s.2 R fun t u => Ret R (cs "<gzip " ++ (t.drop 1).dropLast ++ cs " 0x" ++ hexN W.ident ++ cs ">") (s.1, u)
theorem repr_only : Only (fun (_ : Unit) => ReprSteps W) fun _ => gzRepr W := by
  intro _ s R
  rw [then_run]; simp only [gzRepr, ReprSteps]; ways []
  refine Wv.sub_congr fun t u => ?_
  have : ∀ a b : T, a ++ b ++ [32] ++ (cs "0x" ++ hexN W.ident) ++ [62] = a ++ b ++ cs " 0x" ++ hexN W.ident ++ cs ">" := by
    intro a b; rw [show cs " 0x" = [32] ++ cs "0x" from by decide, show cs ">" = [62] from by decide]; simp only [List.append_assoc]
  rw [this]

/-! ### `_WriteBufferStream` -/

/-- It keeps a weak reference to the object; `write` asks if the object is still there, and gives the data to its `_write_raw`, whose answer it gives; else a RuntimeError. `seekable` is False and `writable` True (constant bodies). -/
def WbsSpec (init : Nat → M (Wbs × U) Unit) (write : (Nat → M U Bool) → (Nat → Py B → M U Int) → Py B → M (Wbs × U) Int) (seekable writable : M (Wbs × U) Bool) : Prop :=
  (∀ g s, init g s = (.ok (), { ref := g }, s.2)) ∧ (∀ s, seekable s = (.ok false, s)) ∧ (∀ s, writable s = (.ok true, s)) ∧
  ∀ alive raw, Only (fun d s R => Wv.Sub (alive s.1.ref) s.1 s.2 R fun b u => if b = false then Err R (.named "RuntimeError" "lost gzip_file") (s.1, u) else Wv.Sub (raw s.1.ref d) s.1 u R fun n u => Ret R n (s.1, u)) (write alive raw)
theorem wbs_proven : WbsSpec (U := U) wbsInit wbsWrite wbsSeekable wbsWritable := by
  refine ⟨fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun alive raw d s R => ?_⟩
  rw [then_run]; simp only [wbsWrite]; ways []

/-! ### `open` and `main` -/

variable (X : TextW U O) (V : MW U)
/-- t and b together are refused; without t, an encoding, errors or newline that is not None, in this order. The mode goes to `GzipFile` without each t, with the level; a name as `filename`, a file as `fileobj` with no name; anything else is a TypeError. With t the object is wrapped, with `io.text_encoding` of the encoding, and errors and newline as they are. -/
def OpenSteps : Src × T × Int × Option T × Option T × Option T → U → Res U (Opened O) → Prop := fun a s R =>
  let (file, mode, level, encoding, errors, newline) := a
  let make (s : U) : Prop :=
    let done (g : Gz O) (s : U) : Prop := if 116 ∈ mode then Then (X.encoding encoding s) R fun e s => Then (X.wrap g e errors newline s) R fun n s => Ret R (.text n g) s else Ret R (.bin g) s
    let args (n : Option Name) (f : Option Nat) : Args := { filename := n, mode := some (mode.filter (· ≠ 116)), level := level, file := f, mtime := none }
    match file with
    | .name n => Wv.Within (gzInit W (args (some n) none)) {} s R fun _ g s => done g s
    | .file f => Wv.Within (gzInit W (args none (some f))) {} s R fun _ g s => done g s
    | .other => Err R (.typeError "filename must be a str or bytes object, or a file") s
  if 116 ∈ mode then if 98 ∈ mode then Err R (badMode mode) s else make s
  else if encoding ≠ none then Err R (.valueError "Argument 'encoding' not supported in binary mode") s
  else if errors ≠ none then Err R (.valueError "Argument 'errors' not supported in binary mode") s
  else if newline ≠ none then Err R (.valueError "Argument 'newline' not supported in binary mode") s else make s
theorem open_only : Only (OpenSteps W X) fun a => gzOpen W X a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2 := by
  rintro ⟨file, mode, level, encoding, errors, newline⟩ s R
  rw [then_run]; simp only [gzOpen, OpenSteps, List.contains_eq_mem, decide_eq_true_eq]
  by_cases h : 116 ∈ mode <;> simp only [h, if_true, if_false, decide_true, decide_false, Bool.false_eq_true] <;> rcases file with n | f | _ <;> ways [] <;> exact Iff.rfl
end
end PyLean.TextLibs.Gz
