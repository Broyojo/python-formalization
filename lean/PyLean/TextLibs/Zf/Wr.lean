import PyLean.TextLibs.Zf.ExtSpec
import PyLean.TextLibs.Zf.ZipInfoSpec

/-!
Lib/zipfile/__init__.py:1325-1413, CPython 3.15.2: `_ZipWriteFile`, the object that `ZipFile.open(name, 'w')` gives. Its entry and the attributes of the `ZipFile` that it reads or sets are part of its state. The file, the compressor and `crc32` are outside.
-/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace PyLean.TextLibs.Zf

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb
open PyLean.TextLibs.Wv (B le unle low self_ set_ Sub)

/-- A ZipInfo is an object that others have too: `ref` is `_zinfo`, by its identity, and `info` is what its slots are now. `zf` is `_zipfile`, by its identity, and `fp`, `startDir`, `files`, `names` and `writing` are attributes that this ZipFile has now: `fp` (none: None), `start_dir`, `filelist`, `NameToInfo` in the order of its keys, `_writing`; the entries in the two are objects, by their identity. -/
structure Wr (O : Type) where
  ref : Nat := 0
  info : Info
  zf : Nat := 0
  zip64 : Bool := false
  comp : Option O := none
  fsize : Int := 0
  csize : Int := 0
  crc : Int := 0
  closed : Bool := false
  fp : Option Nat := some 0
  startDir : Int := 0
  files : List Nat := []
  names : List (T × Nat) := []
  writing : Bool := true
structure WrW (U O : Type) where
  write : Nat → B → M U Unit
  seek : Nat → Int → M U Unit
  tell : Nat → M U Int
  mods : Mods
  make : Make → M U O
  compress : O → B → M U B
  flush : O → M U B
  crc : B → Int → Int
section
variable {U O : Type}
abbrev Y (U O α : Type) := M (Wr O × U) α
/-- `d[k] = v` of a dict: the place of a key stays -/
def putName {V : Type} (d : List (T × V)) (k : T) (v : V) : List (T × V) := if d.any (·.1 == k) = true then d.map fun p => if p.1 = k then (k, v) else p else d ++ [(k, v)]
/-- What the new object finds in the ZipFile that it is given -/
structure Arch where
  fp : Option Nat
  startDir : Int
  files : List Nat
  names : List (T × Nat)
  writing : Bool
/-- `__init__(zf, zinfo, zip64)` (:1326-1334); `zf` and `zinfo` are given as identity and contents -/
def wrInit (W : WrW U O) (zf : Nat × Arch) (zinfo : Nat × Info) (zip64 : Bool) : Y U O Unit := do
  set_ fun y => { y with ref := zinfo.1, info := zinfo.2 }
  set_ fun y => { y with zip64 := zip64 }
  set_ fun y => { y with zf := zf.1, fp := zf.2.fp, startDir := zf.2.startDir, files := zf.2.files, names := zf.2.names, writing := zf.2.writing }
  let z ← self_
  let c ← low (getCompressor W.mods W.make z.info.ctype z.info.level)
  set_ fun y => { y with comp := c }
  set_ fun y => { y with fsize := 0, csize := 0, crc := 0 }
/-- `_fileobj` (:1336-1338) -/
def wrFile : Y U O (Option Nat) := do return (← self_).fp
/-- `name` (:1340-1342), `mode` (:1344-1346), `writable()` (:1348-1349) -/
def wrName : Y U O T := do return (← self_).info.name
def wrMode : Y U O T := return cs "wb"
def wrWritable : Y U O Bool := return true
/-- `self._fileobj.<name>(...)` -/
def onFp (name : String) (f : Nat → M U α) : Y U O α := do
  match ← wrFile with
  | none => raise (noAttr name)
  | some p => low (f p)
/-- `write(data)` (:1351-1368); `data` is the bytes of the argument, or what `memoryview` says of an argument that has none -/
def wrWrite (W : WrW U O) (data : Py B) : Y U O Int := do
  if (← self_).closed = true then raise closedFile
  let d ← Wv.lift data
  let n : Int := d.length
  set_ fun y => { y with fsize := y.fsize + n }
  set_ fun y => { y with crc := W.crc d y.crc }
  match (← self_).comp with
  | none => onFp "write" fun p => W.write p d
  | some o => do
    let e ← low (W.compress o d)
    set_ fun y => { y with csize := y.csize + e.length }
    onFp "write" fun p => W.write p e
  return n
/-- The compressor is flushed, and the sizes and the crc go into the entry (:1376-1384). -/
def wrFinish (W : WrW U O) : Y U O Unit := do
  match (← self_).comp with
  | some o => do
    let b ← low (W.flush o)
    set_ fun y => { y with csize := y.csize + b.length }
    onFp "write" fun p => W.write p b
    set_ fun y => { y with info := { y.info with csize := y.csize } }
  | none => set_ fun y => { y with info := { y.info with csize := y.fsize } }
  set_ fun y => { y with info := { y.info with crc := some y.crc } }
  set_ fun y => { y with info := { y.info with fsize := y.fsize } }
def tooLarge (w : String) : PyExc := .named "RuntimeError" (w ++ " size too large, try using force_zip64")
/-- :1386-1390 -/
def wrLimits : Y U O Unit := do
  let z ← self_
  if z.zip64 = false then do
    if z.fsize > ZIP64_LIMIT then raise (tooLarge "File")
    if z.csize > ZIP64_LIMIT then raise (tooLarge "Compressed")
/-- `struct.pack(fmt, _DD_SIGNATURE, CRC, compress_size, file_size)` -/
def descriptor (zip64 : Bool) (crc csize fsize : Int) : Py B := let f := if zip64 = true then F.q else F.l; pack [(.l, 0x08074b50), (.l, crc), (f, csize), (f, fsize)]
/-- A method of the entry, as a step of this object -/
def onEntry (m : M (Info × U) α) : Y U O α := fun s => let r := m (s.1.info, s.2); (r.1, { s.1 with info := r.2.1 }, r.2.2)
/-- `self._zipfile.start_dir = self._fileobj.tell()` -/
def setStart (W : WrW U O) : Y U O Unit := do
  let p ← onFp "tell" W.tell
  set_ fun y => { y with startDir := p }
/-- The descriptor behind the data, or the header again at its place (:1393-1407) -/
def wrHeader (W : WrW U O) : Y U O Unit := do
  let z ← self_
  if bit z.info.flags 3 = true then do
    match ← wrFile with
    | none => raise (noAttr "write")
    | some p => do
      let d ← Wv.lift (descriptor z.zip64 (z.info.crc.getD 0) z.info.csize z.info.fsize)
      low (W.write p d)
    setStart W
  else do
    setStart W
    match z.info.headerOffset with
    | none => raise (noSlot "header_offset")
    | some o => onFp "seek" fun p => W.seek p o
    let h ← onEntry (fileHeader (some z.zip64))
    onFp "write" fun p => W.write p h
    let y ← self_
    onFp "seek" fun p => W.seek p y.startDir
/-- `close()` (:1370-1413); `super().close()` calls `flush`, which does nothing, and sets `closed` -/
def wrClose (W : WrW U O) : Y U O Unit := do
  if (← self_).closed = true then return ()
  else finallyX (do
      set_ fun y => { y with closed := true }
      wrFinish W
      wrLimits
      wrHeader W
      set_ fun y => { y with files := y.files ++ [y.ref] }
      set_ fun y => { y with names := putName y.names y.info.name y.ref }) (set_ fun y => { y with writing := false })

/-! ### What they do -/

abbrev YR (U O α : Type) := Res (Wr O × U) α
/-- A step of the file of the archive; an AttributeError if the archive has none -/
def FileStep (name : String) (f : Nat → M U α) (z : Wr O) (u : U) (R : YR U O β) (k : α → U → Prop) : Prop := match z.fp with
  | none => Err R (noAttr name) (z, u)
  | some p => Sub (f p) z u R k
theorem onFp_iff (name : String) (f : Nat → M U α) (s : Wr O × U) (R : YR U O β) (k : α → Wr O × U → Prop) : Then (onFp name f s) R k ↔ FileStep name f s.1 s.2 R fun a u => k a (s.1, u) := by
  unfold onFp FileStep wrFile
  ways []
  cases s.1.fp <;> dsimp only <;> ways []
theorem fileStep_congr {name : String} {f : Nat → M U α} {z : Wr O} {u : U} {R : YR U O β} {k k' : α → U → Prop} (h : ∀ a u, k a u ↔ k' a u) : FileStep name f z u R k ↔ FileStep name f z u R k' := by
  unfold FileStep; cases z.fp; exact Iff.rfl; exact Wv.sub_congr h
/-- The entry, the archive and `zip64` are the arguments; the compressor is made for the method and the level of the entry given, and the counters are 0. `closed` is the only attribute of the old object that stays: it belongs to the base class. If no compressor can be made, the three arguments are set. -/
def WrInitSteps (W : WrW U O) : (Nat × Arch) × (Nat × Info) × Bool → Wr O × U → YR U O Unit → Prop := fun a s R =>
  let z : Wr O := { ref := a.2.1.1, info := a.2.1.2, zf := a.1.1, zip64 := a.2.2, comp := s.1.comp, fsize := s.1.fsize, csize := s.1.csize, crc := s.1.crc, closed := s.1.closed, fp := a.1.2.fp, startDir := a.1.2.startDir, files := a.1.2.files, names := a.1.2.names, writing := a.1.2.writing }
  Sub (getCompressor W.mods W.make a.2.1.2.ctype a.2.1.2.level) z s.2 R fun c u => Ret R () ({ z with comp := c, fsize := 0, csize := 0, crc := 0 }, u)
theorem wrInit_only (W : WrW U O) : Only (WrInitSteps W) fun a => wrInit W a.1 a.2.1 a.2.2 := by
  intro a s R
  rw [then_run]
  simp only [wrInit, WrInitSteps]
  ways []
/-- The file is the one the archive has now, the name that of the entry; the two others are constants. -/
def WrAsksSpec (file : Y U O (Option Nat)) (name mode : Y U O T) (writable : Y U O Bool) : Prop := ∀ s, file s = (.ok s.1.fp, s) ∧ name s = (.ok s.1.info.name, s) ∧ mode s = (.ok (cs "wb"), s) ∧ writable s = (.ok true, s)
theorem wrAsks_proven : WrAsksSpec (U := U) (O := O) wrFile wrName wrMode wrWritable := fun _ => ⟨rfl, rfl, rfl, rfl⟩
/-- A closed object refuses, before the argument is looked at; an argument without bytes changes nothing. Else the size and the crc go on over the bytes as they are given, and what the compressor gives for them, or they themselves, is written in one step. The answer is the number of bytes given. If the compressor or the file raises, the size and the crc have gone on. -/
def WrWriteSteps (W : WrW U O) : Py B → Wr O × U → YR U O Int → Prop := fun a s R =>
  if s.1.closed = true then Err R (.valueError "I/O operation on closed file.") s else (∀ e, a = .error e → Err R e s) ∧ ∀ d, a = .ok d →
    let z := { s.1 with fsize := s.1.fsize + d.length, crc := W.crc d s.1.crc }
    match z.comp with
    | none => FileStep "write" (fun p => W.write p d) z s.2 R fun _ u => Ret R d.length (z, u)
    | some o => Sub (W.compress o d) z s.2 R fun e u => let z := { z with csize := z.csize + e.length }; FileStep "write" (fun p => W.write p e) z u R fun _ u => Ret R d.length (z, u)
theorem wrWrite_only (W : WrW U O) : Only (WrWriteSteps W) (wrWrite W) := by
  intro a s R
  rw [then_run]
  simp only [wrWrite, WrWriteSteps, closedFile]
  ways [Wv.lift_iff, onFp_iff]
  refine ite_iff Iff.rfl (and_congr Iff.rfl (forall_congr' fun d => forall_congr' fun _ => ?_))
  cases s.1.comp <;> dsimp only <;> ways [onFp_iff]
/-- What `close` does before the caches, from an object that is closed already -/
def FinishSteps (W : WrW U O) (z : Wr O) (u : U) (R : YR U O Unit) (k : Wr O → U → Prop) : Prop :=
  let done := fun (z : Wr O) n u => k { z with info := { z.info with csize := n, crc := some z.crc, fsize := z.fsize } } u
  match z.comp with
  | none => done z z.fsize u
  | some o => Sub (W.flush o) z u R fun b u => let z := { z with csize := z.csize + b.length }; FileStep "write" (fun p => W.write p b) z u R fun _ u => done z z.csize u
def HeaderSteps (W : WrW U O) (z : Wr O) (u : U) (R : YR U O Unit) (k : Wr O → U → Prop) : Prop :=
  if bit z.info.flags 3 = true then match z.fp with
  | none => Err R (noAttr "write") (z, u)
  | some p =>
    (∀ e, descriptor z.zip64 (z.info.crc.getD 0) z.info.csize z.info.fsize = .error e → Err R e (z, u)) ∧ ∀ d, descriptor z.zip64 (z.info.crc.getD 0) z.info.csize z.info.fsize = .ok d →
      Sub (W.write p d) z u R fun _ u => Sub (W.tell p) z u R fun t u => k { z with startDir := t } u
  else FileStep "tell" W.tell z u R fun t u => let z := { z with startDir := t }
    match z.info.headerOffset with
    | none => Err R (noSlot "header_offset") (z, u)
    | some o => FileStep "seek" (fun p => W.seek p o) z u R fun _ u =>
      let r := fileHeader (some z.zip64) (z.info, u); let z := { z with info := r.2.1 }
      (∀ e, r.1 = .error e → Err R e (z, r.2.2)) ∧ ∀ h, r.1 = .ok h → FileStep "write" (fun p => W.write p h) z r.2.2 R fun _ u => FileStep "seek" (fun p => W.seek p t) z u R fun _ u => k z u
/-- A second `close` does nothing. The first: the object is closed; the compressor is flushed and its bytes are written; the entry gets the crc, the size of what came in, and the size of what went out, which without a compressor is the first; a size above 2^31-1 is a RuntimeError if the header has no 64-bit sizes, first the size in, then the size out. With bit 3 of the flags a descriptor with the sizes follows the data, and the directory begins behind it; else the directory begins here, and the header is written again at its place and the file goes back to the end. Then the entry is added to the list and is the one of its name. Whatever happens, the archive is no longer writing. -/
def WrCloseSteps (W : WrW U O) : Unit → Wr O × U → YR U O Unit → Prop := fun _ s R => if s.1.closed = true then Ret R () s else ∃ R1 : YR U O Unit, R = (R1.1, { R1.2.1 with writing := false }, R1.2.2) ∧
  FinishSteps W { s.1 with closed := true } s.2 R1 fun z u =>
    if z.zip64 = false ∧ z.fsize > 2147483647 then Err R1 (.named "RuntimeError" "File size too large, try using force_zip64") (z, u)
    else if z.zip64 = false ∧ z.csize > 2147483647 then Err R1 (.named "RuntimeError" "Compressed size too large, try using force_zip64") (z, u)
    else HeaderSteps W z u R1 fun z u => Ret R1 () ({ z with files := z.files ++ [z.ref], names := putName z.names z.info.name z.ref }, u)
theorem finish_iff (W : WrW U O) (z : Wr O) (u : U) (R : YR U O Unit) (k : Wr O → U → Prop) : FinishSteps W z u R k ↔ Then (wrFinish W (z, u)) R fun _ s => k s.1 s.2 := by
  simp only [wrFinish, FinishSteps]
  ways []
  cases h : z.comp <;> dsimp only <;> ways [onFp_iff, h]
theorem onEntry_iff (m : M (Info × U) α) (z : Wr O) (u : U) (R : YR U O β) (k : α → Wr O × U → Prop) : Then (onEntry m (z, u)) R k ↔ (∀ e, (m (z.info, u)).1 = .error e → Err R e ({ z with info := (m (z.info, u)).2.1 }, (m (z.info, u)).2.2)) ∧ ∀ a, (m (z.info, u)).1 = .ok a → k a ({ z with info := (m (z.info, u)).2.1 }, (m (z.info, u)).2.2) := by
  unfold onEntry
  rcases m (z.info, u) with ⟨e | a, i, v⟩
  · dsimp only; rw [then_error]; simp [Err]
  · dsimp only; rw [then_ok]; simp
theorem header_iff (W : WrW U O) (z : Wr O) (u : U) (R : YR U O Unit) (k : Wr O → U → Prop) : HeaderSteps W z u R k ↔ Then (wrHeader W (z, u)) R fun _ s => k s.1 s.2 := by
  simp only [wrHeader, HeaderSteps, setStart, wrFile]
  ways [onFp_iff, Wv.lift_iff]
  refine ite_iff ?_ (fileStep_congr fun t u => ?_)
  · cases h : z.fp <;> dsimp only <;> ways [onFp_iff, Wv.lift_iff, FileStep, h]
  cases z.info.headerOffset <;> dsimp only <;> ways [onFp_iff, onEntry_iff]
/-- What is in the `try` of `close` -/
def closeBody (W : WrW U O) : Y U O Unit := do
  set_ fun y => { y with closed := true }
  wrFinish W
  wrLimits
  wrHeader W
  set_ fun y => { y with files := y.files ++ [y.ref] }
  set_ fun y => { y with names := putName y.names y.info.name y.ref }
theorem closeBody_iff (W : WrW U O) (z : Wr O) (u : U) (R : YR U O Unit) : R = closeBody W (z, u) ↔ FinishSteps W { z with closed := true } u R fun z u =>
    if z.zip64 = false ∧ z.fsize > 2147483647 then Err R (.named "RuntimeError" "File size too large, try using force_zip64") (z, u)
    else if z.zip64 = false ∧ z.csize > 2147483647 then Err R (.named "RuntimeError" "Compressed size too large, try using force_zip64") (z, u)
    else HeaderSteps W z u R fun z u => Ret R () ({ z with files := z.files ++ [z.ref], names := putName z.names z.info.name z.ref }, u) := by
  rw [then_run]
  simp only [closeBody, finish_iff, header_iff, wrLimits, tooLarge, show ZIP64_LIMIT = 2147483647 from rfl]
  ways []
  refine then_congr fun _ s => ?_
  cases s.1.zip64 <;> simp [Err, Ret]
theorem wrClose_only (W : WrW U O) : Only (WrCloseSteps W) fun _ => wrClose W := by
  intro a s R
  obtain ⟨z, u⟩ := s
  simp only [WrCloseSteps, ← closeBody_iff]
  by_cases h : z.closed = true
  · simp only [wrClose, bind_run, self_, h, if_true, Ret]; rfl
  · have e : wrClose W (z, u) = ((closeBody W (z, u)).1, { (closeBody W (z, u)).2.1 with writing := false }, (closeBody W (z, u)).2.2) := by
      rw [wrClose, bind_run]; dsimp only [self_]
      rw [if_neg h]
      show finallyX (closeBody W) _ _ = _
      unfold finallyX
      rcases closeBody W (z, u) with ⟨r, z', u'⟩
      rfl
    rw [if_neg h, e]
    exact ⟨fun ⟨R1, h1, h2⟩ => by rw [h1, h2], fun h => ⟨_, h, rfl⟩⟩
end
end PyLean.TextLibs.Zf
