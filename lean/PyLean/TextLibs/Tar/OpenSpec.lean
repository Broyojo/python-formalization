import PyLean.TextLibs.Tar.Open
import PyLean.TextLibs.Tar.WalkSpec

/-!
The statements about how an archive is opened: each step with what comes after it.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace PyLean.TextLibs.Taf

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Ta
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B low self_ set_ lift)
open PyLean.TextLibs.Sh (Only Go Ret Err run_iff tries_bind tries_pure tries_raise tries_ite tries_finally)

theorem tries_onNew {U F α β : Type} {t : TF F} {m : AM U F α} {g : α → TF F → β} {u : U} {k : β → U → Prop} {h : PyExc → U → Prop} : Tries (onNew t m g u) k h ↔ Tries (m (t, u)) (fun a s => k (g a s.1) s.2) fun e s => h e s.2 := by
  unfold onNew; rcases m (t, u) with ⟨e | a, s, u⟩
  · rw [tries_error, tries_error]
  · rw [tries_ok, tries_ok]
macro "pushC" "[" l:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| pushO [tries_catch, tries_onNew, $l,*])

section
variable {U F α : Type} {W : OpenW U F}
/-- Until a block of zeros: the file goes to the offset, the next member is read and put behind the others; at the block of zeros the file goes to the offset again. Every other HeaderError is a ReadError with its text. -/
def AppendIs (W : OpenW U F) (n : Nat) (h : PyExc → TF F × U → Prop) (s : TF F × U) (k : Unit → TF F × U → Prop) : Prop :=
  Loop h (fun (_ : Unit) s k => Out h (W.seek s.1.fileobj s.1.offset) s fun _ s =>
    ReadMemIs W.toFileW n (fun e s => if e.className ∈ headerErrs then (if e.className = "EOFHeaderError" then Out h (W.seek s.1.fileobj s.1.offset) s fun _ s => k (.inr ()) s else h (.named "ReadError" e.message) s) else h e s) s fun t s =>
      k (.inl ()) ({ s.1 with members := s.1.members ++ [⟨s.1.made, t⟩], made := s.1.made + 1 }, s.2)) n () s k
theorem append_iff {n : Nat} {h : PyExc → TF F × U → Prop} {s : TF F × U} {k : Unit → TF F × U → Prop} : Tries (loopM (appendPass W n) n () s) k h ↔ AppendIs W n h s k := by
  refine Iff.symm (loop_iff (fun _ s k => ?_) n () s k)
  unfold appendPass; pushC [readOne_iff, readErr, decide_eq_true_eq]
/-- For mode r the first member is read and kept. -/
def FirstIs (W : OpenW U F) (n : Nat) (h : PyExc → TF F × U → Prop) (s : TF F × U) (k : Unit → TF F × U → Prop) : Prop :=
  if s.1.mode = cs "r" then NextIs W.toWalkW n h ({ s.1 with first := some none }, s.2) fun m s => k () ({ s.1 with first := some m }, s.2) else k () s
/-- For a, w and x the archive counts as loaded, and pax_headers that are not empty are written as a global header, whose length is added to the offset. -/
def GlobalIs (W : OpenW U F) (h : PyExc → TF F × U → Prop) (s : TF F × U) (k : Unit → TF F × U → Prop) : Prop :=
  if s.1.mode ∈ ([cs "a", cs "w", cs "x"] : List T) then
    let s : TF F × U := ({ s.1 with loaded := true }, s.2)
    if s.1.pax = [] then k () s else Val h (createPaxGlobal W.txt s.1.pax) s fun b s => Out h (W.write s.1.fileobj b) s fun _ s => k () ({ s.1 with offset := s.1.offset + b.length }, s.2)
  else k () s
/-- The three in this order; for mode a the members are read up to the end in between. -/
def FillIs (W : OpenW U F) (n : Nat) (h : PyExc → TF F × U → Prop) (s : TF F × U) (k : Unit → TF F × U → Prop) : Prop :=
  FirstIs W n h s fun _ s => if s.1.mode = cs "a" then AppendIs W n h s fun _ s => GlobalIs W h s k else GlobalIs W h s k
theorem fill_iff {n : Nat} {h : PyExc → TF F × U → Prop} {s : TF F × U} {k : Unit → TF F × U → Prop} : Tries (initRead W n s) k h ↔ FillIs W n h s k := by
  unfold initRead initFirst initAppend initWrite FillIs FirstIs GlobalIs; pushC [next_iff, append_iff]
/-- The object is made with its attributes; the offset is where the file is; then the archive is read or begun. Any exception of that closes a file of its own, and goes on; an exception of `close` takes its place. After an exception of abspath or tell the file stays open. -/
def BuildIs (W : OpenW U F) (C : Cls) (n : Nat) (a : Args) (f : F) (name : Option T) (mode raw : T) (ext : Bool) (h : PyExc → U → Prop) (u : U) (k : TF F → U → Prop) : Prop :=
  let go := fun (name : Option T) u => Go h (W.tell f) u fun p u =>
    let t : TF F := { cls := C.cls, name, mode, rawMode := raw, fileobj := f, ext, stream := a.stream, fmt := a.fmt.getD C.fmt, dereference := a.dereference.getD C.dereference, ignoreZeros := a.ignoreZeros.getD C.ignoreZeros, encoding := a.encoding.getD C.encoding, errors := a.errors, pax := if a.fmt.getD C.fmt = 2 then a.pax.getD [] else [], debug := a.debug.getD C.debug, errorlevel := a.errorlevel.getD C.errorlevel, copybufsize := a.copybufsize, closed := false, members := [], loaded := false, offset := p, inodes := [], unames := [], gnames := [], first := none, made := 0 }
    FillIs W n (fun e s => OwnIs W.toFileW (fun e s => h e s.2) s fun _ s => h e s.2) (t, u) fun _ s => k s.1 s.2
  match name with
  | none => go none u
  | some [] => go none u
  | some x => Go h (W.abspath x) u fun x u => go (some x) u
theorem build_iff {C : Cls} {n : Nat} {a : Args} {f : F} {name : Option T} {mode raw : T} {ext : Bool} {h : PyExc → U → Prop} {u : U} {k : TF F → U → Prop} : Tries (build W C n a f name mode raw ext u) k h ↔ BuildIs W C n a f name mode raw ext h u k := by
  unfold build BuildIs absName fresh initGuard; dsimp only
  rcases name with _ | _ | ⟨c, r⟩ <;> pushC [fill_iff, own_iff] <;> simp only [reduceCtorEq, ite_false, ite_true, tries_bind, tries_pure]
/-- No file, or one that is false: the name is opened; for mode a it is made, and the mode is w, if it is not there. -/
def OpenOwnIs (W : OpenW U F) (C : Cls) (n : Nat) (a : Args) (name : Option T) (mode raw : T) (h : PyExc → U → Prop) (u : U) (k : TF F → U → Prop) : Prop :=
  let on := fun mode raw u => Go h (W.openF name raw) u fun f u => BuildIs W C n a f name mode raw false h u k
  if mode = cs "a" then Go h (W.exists_ name) u fun x u => if x = true then on mode raw u else on (cs "w") (cs "wb") u else on mode raw u
theorem openOwn_iff {C : Cls} {n : Nat} {a : Args} {name : Option T} {mode raw : T} {h : PyExc → U → Prop} {u : U} {k : TF F → U → Prop} : Tries (openOwn W C n a name mode raw u) k h ↔ OpenOwnIs W C n a name mode raw h u k := by
  unfold openOwn OpenOwnIs; pushC [build_iff]
/-- The mode must be one of the four, or nothing happens. A file that is given and is true is used, with its name if none is given, and its mode, if it has one, as `_mode`; it is never closed here. -/
def InitIs (W : OpenW U F) (C : Cls) (n : Nat) (name : Option T) (mode : T) (fileobj : Option F) (a : Args) (h : PyExc → U → Prop) (u : U) (k : TF F → U → Prop) : Prop :=
  let on := fun raw => match fileobj with
    | none => OpenOwnIs W C n a name mode raw h u k
    | some f => Go h (W.truth f) u fun x u => if x = true then
        let m := fun (name : Option T) u => Go h (W.modeOf f) u fun r u => BuildIs W C n a f name mode (r.getD raw) true h u k
        if name = none then Go h (W.nameOf f) u m else m name u
      else OpenOwnIs W C n a name mode raw h u k
  if mode = cs "r" then on (cs "rb") else if mode = cs "a" then on (cs "r+b") else if mode = cs "w" then on (cs "wb") else if mode = cs "x" then on (cs "xb") else h (.valueError "mode must be 'r', 'a', 'w' or 'x'") u
theorem init_iff {C : Cls} {n : Nat} {name : Option T} {mode : T} {fileobj : Option F} {a : Args} {h : PyExc → U → Prop} {u : U} {k : TF F → U → Prop} : Tries (init W C n name mode fileobj a u) k h ↔ InitIs W C n name mode fileobj a h u k := by
  have on : ∀ raw, Tries (initWith W C n a name mode raw fileobj u) k h ↔ match fileobj with
    | none => OpenOwnIs W C n a name mode raw h u k
    | some f => Go h (W.truth f) u fun x u => if x = true then
        let m := fun (name : Option T) u => Go h (W.modeOf f) u fun r u => BuildIs W C n a f name mode (r.getD raw) true h u k
        if name = none then Go h (W.nameOf f) u m else m name u
      else OpenOwnIs W C n a name mode raw h u k := fun raw => by
    unfold initWith
    cases fileobj <;> pushC [build_iff, openOwn_iff]
  unfold init InitIs modes badMode
  by_cases m1 : mode = cs "r"
  · rw [ite_eq_left m1, ite_eq_left m1]; exact on _
  rw [ite_eq_right m1, ite_eq_right m1]
  by_cases m1 : mode = cs "a"
  · rw [ite_eq_left m1, ite_eq_left m1]; exact on _
  rw [ite_eq_right m1, ite_eq_right m1]
  by_cases m1 : mode = cs "w"
  · rw [ite_eq_left m1, ite_eq_left m1]; exact on _
  rw [ite_eq_right m1, ite_eq_right m1]
  by_cases m1 : mode = cs "x"
  · rw [ite_eq_left m1, ite_eq_left m1]; exact on _
  · rw [ite_eq_right m1, ite_eq_right m1]; exact tries_raise
end

/-! ### The constructors -/

section
variable {U F : Type} {W : CompW U F} {C : Cls} {n : Nat} {h : PyExc → U → Prop} {u : U} {k : TF F → U → Prop}
/-- The class is called with the keywords: one that `__init__` does not know is a TypeError, before anything else happens. -/
def ConstructIs (W : CompW U F) (C : Cls) (n : Nat) (name : Option T) (mode : T) (fileobj : Option F) (a : Kw) (h : PyExc → U → Prop) (u : U) (k : TF F → U → Prop) : Prop :=
  match [("compresslevel", a.compresslevel.isSome), ("preset", a.preset.isSome), ("level", a.level.isSome), ("options", a.options.isSome), ("zstd_dict", a.dict.isSome)].find? (·.2) with
  | some w => h (.typeError ("TarFile.__init__() got an unexpected keyword argument '" ++ w.1 ++ "'")) u
  | none => InitIs W.toOpenW C n name mode fileobj a.toArgs h u k
theorem construct_iff {name : Option T} {mode : T} {fileobj : Option F} {a : Kw} : Tries (construct W C n name mode fileobj a u) k h ↔ ConstructIs W C n name mode fileobj a h u k := by
  have e : unknown a = ([("compresslevel", a.compresslevel.isSome), ("preset", a.preset.isSome), ("level", a.level.isSome), ("options", a.options.isSome), ("zstd_dict", a.dict.isSome)].find? (·.2)).map (·.1) := by
    unfold unknown; cases a.compresslevel.isSome <;> cases a.preset.isSome <;> cases a.level.isSome <;> cases a.options.isSome <;> cases a.dict.isSome <;> rfl
  unfold construct ConstructIs; rw [e]; generalize List.find? _ _ = o; cases o with
  | none => exact init_iff
  | some w => exact tries_raise
def TaropenIs (W : CompW U F) (C : Cls) (n : Nat) (name : Option T) (mode : T) (fileobj : Option F) (a : Kw) (h : PyExc → U → Prop) (u : U) (k : TF F → U → Prop) : Prop :=
  if mode ∈ ([cs "r", cs "a", cs "w", cs "x"] : List T) then ConstructIs W C n name mode fileobj a h u k else h (.valueError "mode must be 'r', 'a', 'w' or 'x'") u
theorem taropen_iff {name : Option T} {mode : T} {fileobj : Option F} {a : Kw} : Tries (taropen W C n name mode fileobj a u) k h ↔ TaropenIs W C n name mode fileobj a h u k := by
  unfold taropen TaropenIs badMode; pushC [construct_iff]
/-- What follows on the new file `f` of a compression: taropen on it, and the archive owns the file. An exception with `caught` closes the file first, and an exception of that takes its place; then, if it has `bad` and the mode is r, it is a ReadError with the text, else it goes on. Any other goes on and leaves the file open. -/
def InnerIs (W : CompW U F) (C : Cls) (n : Nat) (bad caught : PyExc → Bool) (text : String) (name : Option T) (mode : T) (f : F) (a : Kw) (h : PyExc → U → Prop) (u : U) (k : TF F → U → Prop) : Prop :=
  TaropenIs W C n name mode (some f) a (fun e u => if caught e = true then Go h (W.close f) u fun _ u => if bad e = true ∧ mode = cs "r" then h (.named "ReadError" text) u else h e u else h e u) u fun t u => k { t with ext := false } u
theorem inner_iff {bad other caught : PyExc → Bool} {text : String} {name : Option T} {mode : T} {f : F} {a : Kw} (hc : ∀ e, caught e = (bad e || other e)) : Tries (inner W C n bad other text name mode f a u) k h ↔ InnerIs W C n bad caught text name mode f a h u k := by
  unfold inner InnerIs readErr; simp only [hc]; pushC [taropen_iff]
/-- The mode must be r, w or x; then the module is imported, and an ImportError is a CompressionError; then `k`. -/
def ModuleIs (W : CompW U F) (m : String) (mode : T) (h : PyExc → U → Prop) (u : U) (k : U → Prop) : Prop :=
  if mode ∈ ([cs "r", cs "w", cs "x"] : List T) then Tries (W.imp m u) (fun _ u => k u) (fun e u => if W.isA "ImportError" e = true then h (.named "CompressionError" (m ++ " module is not available")) u else h e u)
  else h (.valueError "mode must be 'r', 'w' or 'x'") u
theorem module_iff {α : Type} {m : String} {mode : T} {body : M U α} {k : α → U → Prop} : Tries ((if isRWX mode = false then raise badMode3 else do
    impOr W m
    body) u) k h ↔ ModuleIs W m mode h u fun u => Tries (body u) k h := by
  unfold ModuleIs isRWX badMode3 impOr; pushC []; exact ite_swap' (by simp) Iff.rfl Iff.rfl
theorem module_congr {m : String} {mode : T} {k k' : U → Prop} (H : ∀ u, k u ↔ k' u) : ModuleIs W m mode h u k ↔ ModuleIs W m mode h u k' := by
  have : k = k' := by funext u; exact propext (H u)
  rw [this]
/-- gzip: GzipFile gets the name, the mode and a 'b', compresslevel (6), the file and mtime (None). An OSError of it is a ReadError 'not a gzip file' if a file was given and the mode is r. Then an OSError is bad. -/
def GzIs (W : CompW U F) (C : Cls) (n : Nat) (name : Option T) (mode : T) (fileobj : Option F) (a : Kw) (h : PyExc → U → Prop) (u : U) (k : TF F → U → Prop) : Prop :=
  ModuleIs W "gzip" mode h u fun u => Tries (W.gzip name (mode ++ cs "b") (a.compresslevel.getD 6) fileobj (a.mtime.getD .none) u)
    (fun f u => InnerIs W C n (W.isA "OSError") (fun _ => true) "not a gzip file" name mode f { a with compresslevel := none, mtime := none } h u k)
    fun e u => if W.isA "OSError" e = true then (if fileobj.isSome = true ∧ mode = cs "r" then h (.named "ReadError" "not a gzip file") u else h e u) else h e u
theorem gz_iff {name : Option T} {mode : T} {fileobj : Option F} {a : Kw} : Tries (gzopen W C n name mode fileobj a u) k h ↔ GzIs W C n name mode fileobj a h u k := by
  unfold gzopen GzIs; rw [module_iff]; refine module_congr fun u => ?_
  pushC [inner_iff (bad := W.isA "OSError") (other := fun _ => true) (caught := fun _ => true) (fun e => (Bool.or_true _).symm), readErr]
/-- `fileobj or name` -/
def SourceIs (W : CompW U F) (fileobj : Option F) (name : Option T) (h : PyExc → U → Prop) (u : U) (k : F ⊕ Option T → U → Prop) : Prop := match fileobj with
  | none => k (.inr name) u
  | some f => Go h (W.truth f) u fun x u => if x = true then k (.inl f) u else k (.inr name) u
theorem source_iff {fileobj : Option F} {name : Option T} {k : F ⊕ Option T → U → Prop} : Tries (orName W fileobj name u) k h ↔ SourceIs W fileobj name h u k := by
  unfold orName SourceIs; cases fileobj <;> pushC []
/-- bz2: BZ2File gets the file, if it is given and true, or the name, the mode, and compresslevel (9). An OSError or EOFError is bad. -/
def Bz2Is (W : CompW U F) (C : Cls) (n : Nat) (name : Option T) (mode : T) (fileobj : Option F) (a : Kw) (h : PyExc → U → Prop) (u : U) (k : TF F → U → Prop) : Prop :=
  ModuleIs W "bz2" mode h u fun u => SourceIs W fileobj name h u fun x u => Go h (W.bz2 x mode (a.compresslevel.getD 9)) u fun f u =>
    InnerIs W C n (fun e => W.isA "OSError" e || W.isA "EOFError" e) (fun _ => true) "not a bzip2 file" name mode f { a with compresslevel := none } h u k
theorem bz2_iff {name : Option T} {mode : T} {fileobj : Option F} {a : Kw} : Tries (bz2open W C n name mode fileobj a u) k h ↔ Bz2Is W C n name mode fileobj a h u k := by
  unfold bz2open Bz2Is; rw [module_iff]; refine module_congr fun u => ?_
  pushC [inner_iff (bad := fun e => W.isA "OSError" e || W.isA "EOFError" e) (other := fun _ => true) (caught := fun _ => true) (fun e => (Bool.or_true _).symm), source_iff]
/-- xz: LZMAFile gets the source, the mode, and preset (None). A LZMAError or EOFError is bad. -/
def XzIs (W : CompW U F) (C : Cls) (n : Nat) (name : Option T) (mode : T) (fileobj : Option F) (a : Kw) (h : PyExc → U → Prop) (u : U) (k : TF F → U → Prop) : Prop :=
  ModuleIs W "lzma" mode h u fun u => SourceIs W fileobj name h u fun x u => Go h (W.xz x mode (a.preset.getD none)) u fun f u =>
    InnerIs W C n (fun e => W.isA "lzma.LZMAError" e || W.isA "EOFError" e) (fun _ => true) "not an lzma file" name mode f { a with preset := none } h u k
theorem xz_iff {name : Option T} {mode : T} {fileobj : Option F} {a : Kw} : Tries (xzopen W C n name mode fileobj a u) k h ↔ XzIs W C n name mode fileobj a h u k := by
  unfold xzopen XzIs; rw [module_iff]; refine module_congr fun u => ?_
  pushC [inner_iff (bad := fun e => W.isA "lzma.LZMAError" e || W.isA "EOFError" e) (other := fun _ => true) (caught := fun _ => true) (fun e => (Bool.or_true _).symm), source_iff]
/-- zst: ZstdFile gets the source, the mode, level, options and zstd_dict (None each). A ZstdError or EOFError is bad. Only an Exception closes the file: a KeyboardInterrupt leaves it open, unlike in the other three. -/
def ZstIs (W : CompW U F) (C : Cls) (n : Nat) (name : Option T) (mode : T) (fileobj : Option F) (a : Kw) (h : PyExc → U → Prop) (u : U) (k : TF F → U → Prop) : Prop :=
  ModuleIs W "compression.zstd" mode h u fun u => SourceIs W fileobj name h u fun x u => Go h (W.zst x mode (a.level.getD none) (a.options.getD none) (a.dict.getD none)) u fun f u =>
    InnerIs W C n (fun e => W.isA "zstd.ZstdError" e || W.isA "EOFError" e) (fun e => W.isA "zstd.ZstdError" e || W.isA "EOFError" e || W.isA "Exception" e) "not a zstd file" name mode f { a with level := none, options := none, dict := none } h u k
theorem zst_iff {name : Option T} {mode : T} {fileobj : Option F} {a : Kw} : Tries (zstopen W C n name mode fileobj a u) k h ↔ ZstIs W C n name mode fileobj a h u k := by
  unfold zstopen ZstIs; rw [module_iff]; refine module_congr fun u => ?_
  pushC [inner_iff (bad := fun e => W.isA "zstd.ZstdError" e || W.isA "EOFError" e) (other := W.isA "Exception") (caught := fun e => W.isA "zstd.ZstdError" e || W.isA "EOFError" e || W.isA "Exception" e) (fun _ => rfl), source_iff]
/-- The constructor for a type -/
def MethodIs (W : CompW U F) (C : Cls) (n : Nat) (ty : T) (name : Option T) (mode : T) (fileobj : Option F) (a : Kw) (h : PyExc → U → Prop) (u : U) (k : TF F → U → Prop) : Prop :=
  if ty = cs "gz" then GzIs W C n name mode fileobj a h u k else if ty = cs "bz2" then Bz2Is W C n name mode fileobj a h u k else if ty = cs "xz" then XzIs W C n name mode fileobj a h u k else if ty = cs "zst" then ZstIs W C n name mode fileobj a h u k else TaropenIs W C n name mode fileobj a h u k
theorem method_iff {ty : T} {name : Option T} {mode : T} {fileobj : Option F} {a : Kw} : Tries (methodOf W C n ty name mode fileobj a u) k h ↔ MethodIs W C n ty name mode fileobj a h u k := by
  have p : methodOf W C n ty name mode fileobj a u = (if ty = cs "gz" then gzopen W C n name mode fileobj a else if ty = cs "bz2" then bz2open W C n name mode fileobj a else if ty = cs "xz" then xzopen W C n name mode fileobj a else if ty = cs "zst" then zstopen W C n name mode fileobj a else taropen W C n name mode fileobj a) u := by
    unfold methodOf; repeat' split
    all_goals rfl
  rw [p]; unfold MethodIs; pushC [gz_iff, bz2_iff, xz_iff, zst_iff, taropen_iff]
/-- Mode r: each constructor in turn. A file that is given is asked for its position before, and is put there again after a ReadError or CompressionError, whose class and text are kept; another exception goes on. After the last the ReadError has all of them. -/
def EachIs (W : CompW U F) (C : Cls) (n : Nat) (name : Option T) (fileobj : Option F) (a : Kw) (h : PyExc → U → Prop) (k : TF F → U → Prop) : List T → List T → U → Prop
  | [], msgs, u => h (.named "ReadError" (Zf.str (cs "file could not be opened successfully:\n" ++ List.intercalate [10] msgs))) u
  | ty :: r, msgs, u =>
    let one := fun (back : (Unit → U → Prop) → U → Prop) u => MethodIs W C n ty name (cs "r") fileobj a (fun e u => if e.className = "ReadError" ∨ e.className = "CompressionError" then
        back (fun _ u => EachIs W C n name fileobj a h k r (msgs ++ [cs "- method " ++ ty ++ cs ": " ++ cs e.className ++ cs "(" ++ UnicodeObj.unicodeRepr (cs e.message) ++ cs ")"]) u) u else h e u) u k
    match fileobj with
    | none => one (fun k u => k () u) u
    | some f => Go h (W.tell f) u fun p u => one (fun k u => Go h (W.seek f p) u k) u
theorem each_iff {name : Option T} {fileobj : Option F} {a : Kw} : ∀ (l msgs : List T) (u : U), Tries (tryAll W C n name fileobj a l msgs u) k h ↔ EachIs W C n name fileobj a h k l msgs u
  | [], msgs, u => tries_raise
  | ty :: r, msgs, u => by
    unfold tryAll EachIs; cases fileobj <;> pushC [method_iff, decide_eq_true_eq, excRepr, each_iff r, List.append_assoc]
/-- The keywords after the check of the modes for a stream -/
def StreamIs (W : CompW U F) (C : Cls) (n : Nat) (name : Option T) (filemode ty : T) (fileobj : Option F) (bufsize : Int) (a : Kw) (h : PyExc → U → Prop) (u : U) (k : TF F → U → Prop) : Prop :=
  if filemode ∉ ([cs "r", cs "w"] : List T) then h (.valueError "mode must be 'r' or 'w'") u
  else if a.compresslevel.isSome = true ∧ ty ∉ ([cs "gz", cs "bz2"] : List T) then h (.valueError "compresslevel is only valid for w|gz and w|bz2 modes") u
  else if a.preset.isSome = true ∧ ty ≠ cs "xz" then h (.valueError "preset is only valid for w|xz mode") u
  else Go h (W.stream name filemode ty fileobj bufsize (a.compresslevel.getD 6) (a.preset.getD none) (a.mtime.getD .none)) u fun f u =>
    ConstructIs W C n name filemode (some f) { a with compresslevel := none, preset := none, mtime := none } (fun e u => Go h (W.close f) u fun _ u => h e u) u fun t u => k { t with ext := false } u
theorem stream_iff {name : Option T} {filemode ty : T} {fileobj : Option F} {bufsize : Int} {a : Kw} : Tries (openStream W C n name filemode ty fileobj bufsize a u) k h ↔ StreamIs W C n name filemode ty fileobj bufsize a h u k := by
  unfold openStream StreamIs; pushC [construct_iff, ite_true]
/-- 'r' and 'r:*' try gz, bz2, xz, zst and tar. A mode with ':' is cut at the first into a mode, r if it is empty, and a type, tar if it is empty, which must be one of the five. Another with '|' is cut in the same way for a stream. Else a, w and x are for taropen. -/
def ByModeIs (W : CompW U F) (C : Cls) (n : Nat) (name : Option T) (mode : T) (fileobj : Option F) (bufsize : Int) (a : Kw) (h : PyExc → U → Prop) (u : U) (k : TF F → U → Prop) : Prop :=
  let front := fun (c : Nat) => let p := mode.takeWhile (· ≠ c); if p = [] then cs "r" else p
  let back := fun (c : Nat) => let p := (mode.dropWhile (· ≠ c)).drop 1; if p = [] then cs "tar" else p
  if mode = cs "r" ∨ mode = cs "r:*" then EachIs W C n name fileobj a h k [cs "gz", cs "bz2", cs "xz", cs "zst", cs "tar"] [] u
  else if 58 ∈ mode then
    if back 58 ∈ ([cs "tar", cs "gz", cs "bz2", cs "xz", cs "zst"] : List T) then MethodIs W C n (back 58) name (front 58) fileobj a h u k
    else h (.named "CompressionError" (Zf.str (cs "unknown compression type " ++ UnicodeObj.unicodeRepr (back 58)))) u
  else if 124 ∈ mode then StreamIs W C n name (front 124) (back 124) fileobj bufsize a h u k
  else if mode ∈ ([cs "a", cs "w", cs "x"] : List T) then TaropenIs W C n name mode fileobj a h u k
  else h (.valueError "undiscernible mode") u
theorem byMode_iff {name : Option T} {mode : T} {fileobj : Option F} {bufsize : Int} {a : Kw} : Tries (byMode W C n name mode fileobj bufsize a u) k h ↔ ByModeIs W C n name mode fileobj bufsize a h u k := by
  unfold byMode ByModeIs; pushC [each_iff, method_iff, stream_iff, taropen_iff]; exact Iff.rfl
/-- `open`: without a name, or with an empty one, and without a file that is true, it is a ValueError. -/
def OpenIs (W : CompW U F) (C : Cls) (n : Nat) (name : Option T) (mode : T) (fileobj : Option F) (bufsize : Int) (a : Kw) (h : PyExc → U → Prop) (u : U) (k : TF F → U → Prop) : Prop :=
  if name = none ∨ name = some [] then match fileobj with
    | none => h (.valueError "nothing to open") u
    | some f => Go h (W.truth f) u fun x u => if x = true then ByModeIs W C n name mode fileobj bufsize a h u k else h (.valueError "nothing to open") u
  else ByModeIs W C n name mode fileobj bufsize a h u k
theorem open_iff {name : Option T} {mode : T} {fileobj : Option F} {bufsize : Int} {a : Kw} : Tries (openTar W C n name mode fileobj bufsize a u) k h ↔ OpenIs W C n name mode fileobj bufsize a h u k := by
  unfold openTar OpenIs nothing; pushC [byMode_iff]; refine ite_iff ?_ ?_
  · cases fileobj with
    | none => pushC [ite_true]
    | some f => pushC []; refine tries_congr (fun x u => ?_) fun _ _ => Iff.rfl
                cases x <;> simp
  · simp
/-- is_tarfile: a file is asked for its position, opened with mode r and put back there; a name is opened with mode r. The archive is closed, which for a file that was given does nothing to it. The answer is True; any TarError on the way makes it False, and then a file is not put back here; another exception goes on. -/
def IsTarIs (W : CompW U F) (C : Cls) (n : Nat) (src : F ⊕ T) (h : PyExc → U → Prop) (u : U) (k : Bool → U → Prop) : Prop :=
  let h' := fun (e : PyExc) u => if e.className ∈ tarErrs then k false u else h e u
  let done := fun (t : TF F) u => CloseIs W.toFileW (fun e s => h' e s.2) (t, u) fun _ s => k true s.2
  match src with
  | .inl f => Go h' (W.tell f) u fun p u => OpenIs W C n none (cs "r") (some f) 10240 {} h' u fun t u => Go h' (W.seek f p) u fun _ u => done t u
  | .inr name => OpenIs W C n (some name) (cs "r") none 10240 {} h' u done
theorem isTar_iff {src : F ⊕ T} {k : Bool → U → Prop} : Tries (isTarfile W C n src u) k h ↔ IsTarIs W C n src h u k := by
  unfold isTarfile IsTarIs firstOpen; cases src <;> pushC [open_iff, close_iff, decide_eq_true_eq]
/-- __getattr__ of the module: version gives a DeprecationWarning and '0.9.0'; for any other name, an AttributeError and no warning -/
def ModuleAttrIs (W : CompW U F) (name : T) (h : PyExc → U → Prop) (u : U) (k : T → U → Prop) : Prop :=
  if name = cs "version" then Go h W.deprecated u fun _ u => k (cs "0.9.0") u else h (.named "AttributeError" (Zf.str (cs "module 'tarfile' has no attribute " ++ UnicodeObj.unicodeRepr name))) u
theorem moduleAttr_iff {name : T} {k : T → U → Prop} : Tries (moduleAttr W name u) k h ↔ ModuleAttrIs W name h u k := by
  unfold moduleAttr ModuleAttrIs; pushC []
end
end PyLean.TextLibs.Taf
