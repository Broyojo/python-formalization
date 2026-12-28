import PyLean.ImportSys.ZipMend

/-!
Wrong functions, written by hand, that the statements of `ZipMend.lean` exclude: for each `XSpec`
some that a person could write, among them those with which the older, narrower entries were
satisfied (an empty directory from `_read_directory`, a loader that always raises, a header read
that returns any bytes, `(0, 0)` always, `None` always, the identity for line endings, another
search order).
-/

namespace PyLean.ImportSys.Zip.Wrong

open PyLean.ImportSys PyLean.ImportSys.CachePath PyLean.ImportSys.Zip

/-- The value, if there is one: a decidable view of a result. -/
def okv : PyE α → Option α
  | .ok a => some a
  | .error _ => none

/-- The class of the exception, if there is one. -/
def cls : PyE α → Option String
  | .ok _ => none
  | .error e => some e.cls

def boom : Exc := { cls := "OSError", msg := "boom" }
def kbd : Exc := { cls := "KeyboardInterrupt", msg := "" }

/-! ### `_read_directory` -/

/-- The note's wrong function: every archive is empty. -/
def rbEmpty : ZFile → UStr → Nat → PyE Files := fun _ _ _ => .ok []
/-- The `OSError` of `fp.seek(0, 2)` is let through. -/
def rbRaw : ZFile → UStr → Nat → PyE Files := fun fp a fuel =>
  match fp.seekEnd with
  | .error e => .error e
  | .ok _ => readBody fp a fuel
/-- Without the two checks of the central directory's position (`:365-370`). -/
def rbUnchecked : ZFile → UStr → Nat → PyE Files := fun fp a fuel =>
  match fp.seekEnd with
  | .ok n =>
    match endRecord a n ((fp.read (n - 65633) 65633).toOption.getD []) with
    | .ok (hp, cds, cdp, num) => (cdLoop fp ⟨a, num, cdp, (hp - cds - cdp).toNat⟩ fuel
        (hp - cds).toNat 0 []).map (·.2)
    | .error e => .error e
  | .error e => .error (if Ext.isOSError e then canRead a else e)

def badEnd : ZFile := { ZFile.ofBytes [] with seekEnd := .error boom }

theorem rbEmpty_wrong : ¬ ReadBodySpec rbEmpty := fun h => by
  cases (h badEnd [] 0).1 boom rfl
theorem rbRaw_wrong : ¬ ReadBodySpec rbRaw := fun h => by
  exact absurd (congrArg cls ((h badEnd [] 0).1 boom rfl)) (by decide)

/-- An end record alone that claims a central directory of 5 bytes. -/
def eocd5 : Bytes := STRING_END_ARCHIVE ++ [0,0, 0,0, 0,0, 0,0, 5,0,0,0, 0,0,0,0, 0,0]

theorem rbUnchecked_wrong : ¬ ReadBodySpec rbUnchecked := fun h => by
  have := ((h (ZFile.ofBytes eocd5) [] 0).2.2.2.2 22 eocd5 0 5 0 0 rfl rfl rfl rfl).1 (by decide)
  exact absurd (congrArg cls this) (by decide)

/-- Always the 32-bit end record. -/
def erNo64 : UStr → Nat → Bytes → PyE (Int × Nat × Nat × Nat) := fun a n d =>
  match rfindSub STRING_END_ARCHIVE d with
  | some p => endRecord.eocdRecord a n d p
  | none => .error (zie s!"not a Zip file: {reprS a}" (some a))
/-- Size and position of the central directory exchanged. -/
def erSwap : UStr → Nat → Bytes → PyE (Int × Nat × Nat × Nat) := fun a n d =>
  (endRecord a n d).map fun (hp, s, p, k) => (hp, p, s, k)
/-- `data.find` for `data.rfind`. -/
def findSub (pat : Bytes) : Bytes → Option Nat
  | [] => none
  | x :: xs => if pat.isPrefixOf (x :: xs) then some 0 else (findSub pat xs).map (· + 1)

/-- A zip64 end record with size 1, position 2, count 3, its locator, and the 32-bit record. -/
def end64 : Bytes :=
  STRING_END_ZIP_64 ++ List.replicate 20 0 ++ [3,0,0,0,0,0,0,0] ++ List.replicate 8 0 ++
    [1,0,0,0,0,0,0,0] ++ [2,0,0,0,0,0,0,0] ++ List.replicate 20 0 ++ eocd5

theorem erNo64_wrong : ¬ EndRecordSpec erNo64 rfindSub := fun h => by
  have := ((h [] 98 end64).2.1 0 76 (by decide) (by decide) rfl).2 (by decide)
  exact absurd (congrArg okv this) (by decide)
theorem erSwap_wrong : ¬ EndRecordSpec erSwap rfindSub := fun h => by
  have := ((h [] 98 end64).2.1 0 76 (by decide) (by decide) rfl).2 (by decide)
  exact absurd (congrArg okv this) (by decide)
theorem erFind_wrong : ¬ EndRecordSpec endRecord findSub := fun h => by
  have := (h [] 0 [1, 1]).2.2.2.1 [1] 0 (by decide) (by decide)
  exact absurd (this.2 1 (by decide) (by decide)) (by decide)
theorem erNeverFinds_wrong : ¬ EndRecordSpec endRecord (fun _ _ => none) := fun h => by
  exact absurd ((h [] 0 [1]).2.2.2.2 [1] (by decide) rfl 0 (by decide)) (by decide)

/-- A `count` that does not match `num_entries` is let through. -/
def clNoCount : ZFile → CD → Nat → Nat → Nat → Files → PyE (Nat × Files) :=
  fun _ _ _ _ n f => .ok (n, f)
/-- The end of the data ends the loop. -/
def clEofOk : ZFile → CD → Nat → Nat → Nat → Files → PyE (Nat × Files) := fun fp c fuel p n f =>
  match fp.read p 46 with
  | .ok [] => .ok (n, f)
  | _ => cdLoop fp c fuel p n f
/-- Only the first record is read. -/
def clOne : ZFile → CD → Nat → Nat → Nat → Files → PyE (Nat × Files) := fun fp c fuel p n f =>
  match n with
  | 0 => cdLoop fp c fuel p n f
  | _ + 1 => .ok (n, f)

theorem clNoCount_wrong : ¬ CdLoopSpec clNoCount := fun h => by
  cases (h (ZFile.ofBytes [0,0,0,0]) ⟨[], 1, 0, 0⟩ 0 0 0 []).2.2.1 [0,0,0,0] rfl (by decide)
    (by decide) (by decide)
theorem clEofOk_wrong : ¬ CdLoopSpec clEofOk := fun h => by
  cases (h (ZFile.ofBytes []) ⟨[], 0, 0, 0⟩ 0 0 0 []).2.1 [] rfl (by decide)
theorem clOne_wrong : ¬ CdLoopSpec clOne := fun h => by
  cases (h (ZFile.ofBytes [0,0,0,0]) ⟨[], 0, 0, 0⟩ 0 0 1 []).2.2.1 [0,0,0,0] rfl (by decide)
    (by decide) (by decide)

/-- A record with time 3, date 4, sizes 1 (compressed) and 2, name `n`, offset 0. -/
def rec1 : Bytes := CENTRAL_SIG ++ List.replicate 8 0 ++ [3,0, 4,0, 0,0,0,0] ++ [1,0,0,0, 2,0,0,0, 1,0] ++ List.replicate 16 0
def recFile : ZFile := ZFile.ofBytes [110]

/-- `data_size` and `file_size` exchanged. -/
def ceSwap : ZFile → CD → Bytes → Nat → PyE (Nat × UStr × Toc) := fun fp c b p =>
  (cdEntry fp c b p).map fun (q, n, t) => (q, n, { t with dataSize := t.fileSize, fileSize := t.dataSize })
/-- `arc_offset` is not added (an archive after a program does not work). -/
def ceNoArc : ZFile → CD → Bytes → Nat → PyE (Nat × UStr × Toc) := fun fp c b p =>
  cdEntry fp { c with arc := 0 } b p
/-- Time and date exchanged. -/
def ceDates : ZFile → CD → Bytes → Nat → PyE (Nat × UStr × Toc) := fun fp c b p =>
  (cdEntry fp c b p).map fun (q, n, t) => (q, n, { t with time := t.date, date := t.time })

theorem ce_clause {f : ZFile → CD → Bytes → Nat → PyE (Nat × UStr × Toc)} (h : CdEntrySpec f) :
    okv (f recFile ⟨[97], 1, 0, 7⟩ rec1 0) =
      some (1, [110], ⟨[97, 47, 110], 0, 1, 2, 7, 3, 4, 0⟩) := by
  have := ((h recFile ⟨[97], 1, 0, 7⟩ rec1 0 (by decide)).2.2.2.2.2.1 [110] [] [110] rfl rfl rfl rfl
    rfl (by decide) (by decide) (by decide)).2 (by decide)
  rw [this]; decide
theorem ceSwap_wrong : ¬ CdEntrySpec ceSwap := fun h => absurd (ce_clause h) (by decide)
theorem ceNoArc_wrong : ¬ CdEntrySpec ceNoArc := fun h => absurd (ce_clause h) (by decide)
theorem ceDates_wrong : ¬ CdEntrySpec ceDates := fun h => absurd (ce_clause h) (by decide)

/-- The extra field is not looked at. -/
def zxSkip : UStr → Nat → Nat → Nat → Nat → Bytes → PyE (Nat × Nat × Nat) :=
  fun _ fs ds fo _ _ => .ok (fs, ds, fo)
/-- Only the first block is looked at. -/
def zxFirst : UStr → Nat → Nat → Nat → Nat → Bytes → PyE (Nat × Nat × Nat) :=
  fun a fs ds fo fuel ex => if Pyc.fromLE (ex.take 2) = 1 ∨ ex.length < 4 then zip64Extra a fs ds fo fuel ex
    else .ok (fs, ds, fo)
/-- The values in the order of the central-directory fields, compressed size first. -/
def t64Order : Nat → Nat → Nat → List Nat → PyE (Nat × Nat × Nat) := fun fs ds fo vs =>
  (take64 ds fs fo vs).map fun (d, f, o) => (f, d, o)
/-- A missing value leaves the field as it is. -/
def t64Lenient : Nat → Nat → Nat → List Nat → PyE (Nat × Nat × Nat) := fun fs ds fo vs =>
  match take64 fs ds fo vs with
  | .ok r => .ok r
  | .error _ => .ok (fs, ds, fo)

theorem zxSkip_wrong : ¬ Zip64ExtraSpec zxSkip := fun h => by
  cases (h [] 0 0 0 0 [1] (by decide)).1 (by decide)
theorem zxFirst_wrong : ¬ Zip64ExtraSpec zxFirst := fun h => by
  have := (h [] 0 0 0 0 [2, 0, 0, 0, 1] (by decide)).2.2.2.2.2 (by decide) (by decide)
  exact absurd (congrArg okv this) (by decide)
theorem t64Order_wrong : ¬ Take64Spec zip64Extra t64Order := fun h => by
  exact absurd (congrArg okv ((h [] MAX_UINT32 MAX_UINT32 0 0 [5, 6]).2.1 (by decide))) (by decide)
theorem t64Lenient_wrong : ¬ Take64Spec zip64Extra t64Lenient := fun h => by
  exact absurd (congrArg okv ((h [] MAX_UINT32 0 0 0 []).2.2 (by decide))) (by decide)

/-- Always UTF-8. -/
def dnUtf8 : UStr → Nat → Bytes → PyE UStr := fun a _ nm => decodeName a 0x800 nm
/-- latin-1 without the cp437 table. -/
def dnLatin : UStr → Nat → Bytes → PyE UStr := fun a fl nm =>
  if (fl / 0x800) % 2 = 1 then decodeName a fl nm else .ok nm
/-- Never UTF-8. -/
def dnCp : UStr → Nat → Bytes → PyE UStr := fun a _ nm => decodeName a 0 nm

theorem dnUtf8_wrong : ¬ DecodeNameSpec dnUtf8 := fun h => by
  exact absurd (congrArg okv ((h [] 0 [0x82]).2.2.2.1 (by decide) ⟨0x82, by simp, by decide⟩)) (by decide)
theorem dnLatin_wrong : ¬ DecodeNameSpec dnLatin := fun h => by
  exact absurd (congrArg okv ((h [] 0 [0x82]).2.2.2.1 (by decide) ⟨0x82, by simp, by decide⟩)) (by decide)
theorem dnCp_wrong : ¬ DecodeNameSpec dnCp := fun h => by
  exact absurd (congrArg okv ((h [] 0x800 [0xC3, 0xA9]).1 [0xE9] (by decide) (by decide))) (by decide)

/-- Overlong forms are accepted. -/
def u8Overlong : Bytes → Option UStr
  | [0xC0, 0x80] => some [0]
  | b => utf8Decode b
/-- Surrogates are accepted (`surrogatepass`). -/
def u8Surr : Bytes → Option UStr
  | [0xED, 0xA0, 0x80] => some [0xD800]
  | b => utf8Decode b
/-- Nothing beyond the BMP. -/
def u8Bmp (b : Bytes) : Option UStr := if b.any (0xF0 ≤ ·) then none else utf8Decode b

theorem u8Overlong_wrong : ¬ Utf8Spec u8Overlong := fun h =>
  absurd (h.2 [0xC0, 0x80] [0] rfl).2 (by decide)
theorem u8Surr_wrong : ¬ Utf8Spec u8Surr := fun h =>
  absurd ((h.2 [0xED, 0xA0, 0x80] [0xD800] rfl).1 0xD800 (by simp)) (by unfold Scalar; omega)
theorem u8Bmp_wrong : ¬ Utf8Spec u8Bmp := fun h =>
  absurd (h.1 [0x10000] (by unfold Scalar; simp)) (by decide)

/-- Only the immediate parent of each name. -/
def idOne (f : Files) : Files :=
  (f.map (·.1)).foldl (fun f n => match parentDir n with
    | some p => if (dget p f).isSome then f else dset p none f
    | none => f) f
/-- The parents without the final slash. -/
def idNoSlash (f : Files) : Files :=
  (implicitDirs f).map fun (k, v) => (if v.isNone then k.dropLast else k, v)

/-- `a/b/c`. -/
def abc : UStr := [97, 47, 98, 47, 99]
def abcF : Files := [(abc, some default)]

theorem anc1 : IsAnc [97, 47, 98, 47] abc := .parent (by decide)
theorem anc2 : IsAnc [97, 47] abc := .up anc1 (by decide)

theorem idNone_wrong : ¬ ImplicitDirsSpec id addParents := fun h =>
  absurd ((h.2.2.1 abcF [97, 47]).2 (Or.inr ⟨abc, by decide, anc2⟩)) (by decide)
theorem idOne_wrong : ¬ ImplicitDirsSpec idOne addParents := fun h =>
  absurd ((h.2.2.1 abcF [97, 47]).2 (Or.inr ⟨abc, by decide, anc2⟩)) (by decide)
theorem idNoSlash_wrong : ¬ ImplicitDirsSpec idNoSlash addParents := fun h =>
  absurd ((h.2.2.1 abcF [97, 47]).2 (Or.inr ⟨abc, by decide, anc2⟩)) (by decide)

/-! ### Methods -/

/-- An environment in which every callback succeeds; a file opens as the bytes `d`. -/
def env (d : Bytes) : ZImpEnv Unit UStr where
  openCode := fun _ => .ok (ZFile.ofBytes d)
  stat := fun _ => .error boom
  fuel := 3
  importZlib := fun s => ({ s with zlibFn := true }, .ok ())
  inflate := .ok
  importZstd := fun s => ({ s with zstdCls := true, zstdFs := true }, .ok ())
  frameSize := fun _ => .ok 1
  zstdFrame := fun b => .ok (b, true)
  checkHash := "default"
  sourceHash := .ok
  loads := fun _ => .ok (.code "")
  compile := fun _ _ _ => .ok 0
  mktime := fun (y, _, _, _, _, s) => .ok (y * 100 + s)
  specFromLoader := fun _ _ _ s => (s, .ok ())
  importReaders := .ok ()
  zipReader := fun _ n => .ok n

/-- An archive `a` whose directory is `f`, already cached. -/
def zA : Zimp := ⟨[97], []⟩
def st (f : Files) : ZState := { cache := [([97], f)] }
def toc (p : UStr) : Toc := ⟨p, 0, 1, 2, 0, 3, 4, 0⟩

/-- A module that is not there is not a package. -/
def ipFalse : ∀ {S R : Type}, ZImpEnv S R → Zimp → UStr → ZM Bool := fun E z n => do
  match ← getModuleInfo E z n with
  | some b => pure b
  | none => pure false
/-- Always `ImportError`. -/
def ipRaise : ∀ {S R : Type}, ZImpEnv S R → Zimp → UStr → ZM Bool := fun _ _ n =>
  zthrow (zie s!"can't find module {reprS n}" (name := some n))
/-- The answer for modules and packages exchanged. -/
def ipNot : ∀ {S R : Type}, ZImpEnv S R → Zimp → UStr → ZM Bool := fun E z n => do
  pure (!(← isPackage E z n))

theorem ipFalse_wrong : ¬ IsPackageSpec ipFalse := fun h => by
  have := (h (env []) zA (st []) [109]).1 (st []) rfl
  exact absurd (congrArg (cls ·.2) this) (by decide)
theorem ipRaise_wrong : ¬ IsPackageSpec ipRaise := fun h => by
  have := (h (env []) zA (st [(u "m.py", some default)]) [109]).2.1 _ false rfl
  exact absurd (congrArg (okv ·.2) this) (by decide)
theorem ipNot_wrong : ¬ IsPackageSpec ipNot := fun h => by
  have := (h (env []) zA (st [(u "m.py", some default)]) [109]).2.1 _ false rfl
  exact absurd (congrArg (okv ·.2) this) (by decide)

/-- `ZipReader(self, '')`. -/
def rrName : ∀ {S R : Type}, ZImpEnv S R → Zimp → UStr → PyE R := fun E z _ => getResourceReader E z []
/-- Without the `import`. -/
def rrNoImport : ∀ {S R : Type}, ZImpEnv S R → Zimp → UStr → PyE R := fun E z n => E.zipReader z n
/-- `except ImportError`: another exception. -/
def rrOther : ∀ {S R : Type}, ZImpEnv S R → Zimp → UStr → PyE R := fun E z n =>
  match E.importReaders with
  | .ok _ => E.zipReader z n
  | .error _ => .error (.typeError "")

theorem rrName_wrong : ¬ ResourceReaderSpec rrName := fun h => by
  exact absurd (congrArg okv ((h (env []) zA [109]).2 rfl)) (by decide)
theorem rrNoImport_wrong : ¬ ResourceReaderSpec rrNoImport := fun h => by
  cases (h { env [] with importReaders := .error boom } zA [109]).1 boom rfl
theorem rrOther_wrong : ¬ ResourceReaderSpec rrOther := fun h => by
  exact absurd (congrArg cls ((h { env [] with importReaders := .error boom } zA [109]).1 boom rfl))
    (by decide)

/-- Nothing is dropped. -/
def icNothing : Zimp → ZM Unit := fun _ => pure ()
/-- The whole cache is dropped. -/
def icAll : Zimp → ZM Unit := fun _ s => ({ s with cache := [] }, .ok ())
/-- `del` for `pop(…, None)`: `KeyError` for an archive that is not cached. -/
def icDel : Zimp → ZM Unit := fun z s =>
  if (s.cache.lookup z.archive).isNone then (s, .error (.keyError (reprS z.archive)))
  else invalidateCaches z s

theorem icNothing_wrong : ¬ InvalidateCachesSpec icNothing := fun h =>
  absurd (h (env []) zA (st [])).1.2.1 (by decide)
theorem icAll_wrong : ¬ InvalidateCachesSpec icAll := fun h =>
  absurd ((h (env []) zA { cache := [([98], [])] }).1.2.2.1 [98] (by decide)) (by decide)
theorem icDel_wrong : ¬ InvalidateCachesSpec icDel := fun h => by
  exact absurd (congrArg cls (h (env []) zA {}).1.1) (by decide)

/-! ### `_get_data` -/

/-- The note's wrong function: any bytes. -/
def rlAny : ∀ {S R : Type}, ZImpEnv S R → UStr → Toc → PyE Bytes := fun _ _ _ => .ok []
/-- The local extra field is not skipped. -/
def rlNoExtra : ∀ {S R : Type}, ZImpEnv S R → UStr → Toc → PyE Bytes := fun E a t =>
  match E.openCode a with
  | .error e => .error e
  | .ok fp => do
    let b ← fp.read t.fileOffset 30
    if b.length ≠ 30 then throw eofErr
    if b.take 4 ≠ LOCAL_SIG then throw (zie s!"bad local file header: {reprS a}" (some a))
    fp.read (t.fileOffset + 30 + Pyc.fromLE (slice b 26 28)) t.dataSize
/-- Short data is returned. -/
def rlShort : ∀ {S R : Type}, ZImpEnv S R → UStr → Toc → PyE Bytes := fun E a t =>
  match readLocal E a t with
  | .error e => if e.cls = "OSError" then .ok [] else .error e
  | .ok b => .ok b

/-- A local header with no name and one byte `120` of extra field, then the byte `121`. -/
def loc : Bytes := LOCAL_SIG ++ List.replicate 22 0 ++ [0, 0, 1, 0, 120, 121]

theorem rlAny_wrong : ¬ ReadLocalSpec rlAny := fun h => by
  cases (h (env []) [] (toc [])).2.2.2.1 (ZFile.ofBytes []) [] rfl rfl rfl (by decide)
theorem rlNoExtra_wrong : ¬ ReadLocalSpec rlNoExtra := fun h => by
  have := ((h (env loc) [] (toc [])).2.2.2.2.2 (ZFile.ofBytes loc) (loc.take 30) rfl rfl rfl (by decide)
    (by decide)).2.2.2 [121] rfl rfl rfl
  exact absurd (congrArg okv this) (by decide)
theorem rlShort_wrong : ¬ ReadLocalSpec rlShort := fun h => by
  have := ((h (env (loc.take 31)) [] (toc [])).2.2.2.2.2 (ZFile.ofBytes (loc.take 31)) (loc.take 30) rfl
    rfl rfl (by decide) (by decide)).2.2.1 [] rfl rfl (by decide)
  exact absurd (congrArg cls this) (by decide)

/-- The note's wrong function: zlib is never there. -/
def zlNever : ∀ {S R : Type}, ZImpEnv S R → ZM Unit := fun _ =>
  zthrow (zie "can't decompress data; zlib not available")
/-- Without the `finally`. -/
def zlFlag : ∀ {S R : Type}, ZImpEnv S R → ZM Unit := fun E s =>
  let r := getZlibDecompressFunc E s
  (if s.zlibFn then r.1 else { r.1 with importingZlib := true }, r.2)
/-- `except:` for `except Exception:`. -/
def zlBare : ∀ {S R : Type}, ZImpEnv S R → ZM Unit := fun E s =>
  match getZlibDecompressFunc E s with
  | (s', .error _) => (s', .error (zie "can't decompress data; zlib not available"))
  | r => r

theorem zlNever_wrong : ¬ DecompressorSpec zlNever @getZstdDecompressorClass := fun h => by
  exact absurd (congrArg (okv ·.2) ((h (env []) { zlibFn := true }).1 rfl)) (by decide)
theorem zlFlag_wrong : ¬ DecompressorSpec zlFlag @getZstdDecompressorClass := fun h => by
  exact absurd (congrArg (·.1.importingZlib) ((h (env []) {}).2.2.1 rfl rfl _ _ rfl)) (by decide)
theorem zlBare_wrong : ¬ DecompressorSpec zlBare @getZstdDecompressorClass := fun h => by
  exact absurd (congrArg (cls ·.2) ((h { env [] with importZlib := fun s => (s, .error kbd) } {}).2.2.1
    rfl rfl _ _ rfl)) (by decide)

/-- zstd is never there. -/
def zsNever : ∀ {S R : Type}, ZImpEnv S R → ZM Unit := fun _ =>
  zthrow (zie "can't decompress data; zstd not available")
/-- One of the two globals is enough. -/
def zsHalf : ∀ {S R : Type}, ZImpEnv S R → ZM Unit := fun E s =>
  if s.zstdCls || s.zstdFs then (s, .ok ()) else getZstdDecompressorClass E s
/-- A running import is started again. -/
def zsReenter : ∀ {S R : Type}, ZImpEnv S R → ZM Unit := fun E s =>
  getZstdDecompressorClass E { s with importingZstd := false }

theorem zsNever_wrong : ¬ DecompressorSpec @getZlibDecompressFunc zsNever := fun h => by
  exact absurd (congrArg (okv ·.2) ((h (env []) { zstdCls := true, zstdFs := true }).2.2.2.2.1 rfl rfl))
    (by decide)
theorem zsHalf_wrong : ¬ DecompressorSpec @getZlibDecompressFunc zsHalf := fun h => by
  exact absurd (congrArg (·.1.zstdFs) ((h (env []) { zstdCls := true }).2.2.2.2.2.2 (Or.inr rfl) rfl _ _
    rfl)) (by decide)
theorem zsReenter_wrong : ¬ DecompressorSpec @getZlibDecompressFunc zsReenter := fun h => by
  exact absurd (congrArg (cls ·.2) ((h (env []) { importingZstd := true }).2.2.2.2.2.1 (Or.inl rfl) rfl))
    (by decide)

/-- Always the error of the class loader. -/
def zdNever : ∀ {S R : Type}, ZImpEnv S R → Bytes → ZM Bytes := fun _ _ =>
  zthrow (zie "can't decompress data; zstd not available")
/-- Empty data gives `b''`. -/
def zdEmpty : ∀ {S R : Type}, ZImpEnv S R → Bytes → ZM Bytes := fun E d => do
  getZstdDecompressorClass E
  if d = [] then pure [] else zstdDecompress E d
/-- Only the first frame. -/
def zlOne : ∀ {S R : Type}, ZImpEnv S R → Nat → Bytes → List Bytes → PyE Bytes := fun E fuel d acc =>
  if acc = [] then zstdLoop E fuel d acc else .ok acc.flatten
/-- A frame without its end is accepted. -/
def zlNoEof : ∀ {S R : Type}, ZImpEnv S R → Nat → Bytes → List Bytes → PyE Bytes := fun E =>
  zstdLoop { E with zstdFrame := fun b => (E.zstdFrame b).map fun r => (r.1, true) }

theorem zdNever_wrong : ¬ ZstdSpec zdNever @zstdLoop := fun h => by
  exact absurd (congrArg (okv ·.2) ((h (env []) { zstdCls := true, zstdFs := true } [1]).2.2.1 _ rfl
    (by decide))) (by decide)
theorem zdEmpty_wrong : ¬ ZstdSpec zdEmpty @zstdLoop := fun h => by
  exact absurd (congrArg (cls ·.2) ((h (env []) { zstdCls := true, zstdFs := true } []).2.1 _ rfl rfl))
    (by decide)
theorem zlOne_wrong : ¬ ZstdSpec @zstdDecompress zlOne := fun h => by
  have := (h (env []) {} [1]).2.2.2.2.2.2.2.2 1 [[0]] 1 [1] (by decide) rfl rfl
  exact absurd (congrArg okv this) (by decide)
theorem zlNoEof_wrong : ¬ ZstdSpec @zstdDecompress zlNoEof := fun h => by
  have := (h { env [] with zstdFrame := fun b => .ok (b, false) } {} [1]).2.2.2.2.2.2.2.1 1 [] 1 [1]
    (by decide) rfl rfl
  exact absurd (congrArg cls this) (by decide)

/-! ### `.pyc` and source helpers -/

/-- The note's wrong function: no source is ever found. -/
def msZero : ∀ {S R : Type}, ZImpEnv S R → Zimp → UStr → ZM (Int × Nat) := fun _ _ p =>
  if endsCO p then pure (0, 0) else zthrow assertErr
/-- The compressed size (`toc_entry[2]`). -/
def msSize : ∀ {S R : Type}, ZImpEnv S R → Zimp → UStr → ZM (Int × Nat) := fun E z p s =>
  let r := getMtimeAndSize E z p s
  match r.2, (s.cache.lookup z.archive).bind (dget p.dropLast) with
  | .ok (m, _), some (some t) => (r.1, .ok (m, t.dataSize))
  | _, _ => r
/-- The entry is looked up under the path of the `.pyc` itself. -/
def msNoStrip : ∀ {S R : Type}, ZImpEnv S R → Zimp → UStr → ZM (Int × Nat) := fun E z p =>
  getMtimeAndSize E z (p ++ [99])

def mpyF : Files := [(u "m.py", some (toc []))]

theorem ms_clause {f : ∀ {S R : Type}, ZImpEnv S R → Zimp → UStr → ZM (Int × Nat)}
    (h : MtimeAndSizeSpec f) :
    okv (f (env []) zA (u "m.pyc") (st mpyF)).2 = some (198006, 2) := by
  have := (((h (env []) zA (u "m.pyc") (st mpyF)).2.2 (by decide) (st mpyF) mpyF rfl).2.2 (toc [])
    (by decide)).2.2 198006 rfl
  exact (congrArg (okv ·.2) this).trans (by rfl)
theorem msZero_wrong : ¬ MtimeAndSizeSpec msZero := fun h => absurd (ms_clause h) (by decide)
theorem msSize_wrong : ¬ MtimeAndSizeSpec msSize := fun h => absurd (ms_clause h) (by decide)
theorem msNoStrip_wrong : ¬ MtimeAndSizeSpec msNoStrip := fun h => absurd (ms_clause h) (by decide)

/-- Seconds not doubled. -/
def pdSec : ∀ {S R : Type}, ZImpEnv S R → Nat → Nat → PyE Int := fun E d t =>
  let (y, m, dd, h, mi, _) := dostimeTuple d t; E.mktime (y, m, dd, h, mi, (t % 32 : Nat))
/-- The year counted from 0. -/
def pdYear : ∀ {S R : Type}, ZImpEnv S R → Nat → Nat → PyE Int := fun E d t =>
  let (y, m, dd, h, mi, s) := dostimeTuple d t; E.mktime (y - 1980, m, dd, h, mi, s)
/-- The arguments exchanged. -/
def pdSwap : ∀ {S R : Type}, ZImpEnv S R → Nat → Nat → PyE Int := fun E d t => parseDostime E t d

theorem pdSec_wrong : ¬ ParseDostimeSpec pdSec := fun h =>
  absurd (congrArg okv (h (env []) 0 1).1) (by decide)
theorem pdYear_wrong : ¬ ParseDostimeSpec pdYear := fun h =>
  absurd (congrArg okv (h (env []) 0 0).1) (by decide)
theorem pdSwap_wrong : ¬ ParseDostimeSpec pdSwap := fun h =>
  absurd (congrArg okv (h (env []) 0 1).1) (by decide)

/-- The note's wrong function: never a source. -/
def psNone : ∀ {S R : Type}, ZImpEnv S R → Zimp → UStr → ZM (Option Bytes) := fun _ _ p =>
  if endsCO p then pure none else zthrow assertErr
/-- The `KeyError` of a missing source propagates. -/
def psKeyError : ∀ {S R : Type}, ZImpEnv S R → Zimp → UStr → ZM (Option Bytes) := fun E z p => do
  match ← getPycSource E z p with
  | some b => pure (some b)
  | none => zthrow (.keyError (reprS p.dropLast))
/-- A path without `c` or `o` gives `None`. -/
def psNoAssert : ∀ {S R : Type}, ZImpEnv S R → Zimp → UStr → ZM (Option Bytes) := fun E z p =>
  if endsCO p then getPycSource E z p else pure none

theorem psNone_wrong : ¬ PycSourceSpec psNone := fun h => by
  have := ((h (env (LOCAL_SIG ++ List.replicate 26 0 ++ [7])) zA (u "m.pyc") (st mpyF)).2.2 (by decide)
    (st mpyF) mpyF rfl).2 (some (toc [])) (by decide)
  exact absurd (congrArg (okv ·.2) this) (by decide)
theorem psKeyError_wrong : ¬ PycSourceSpec psKeyError := fun h => by
  have := ((h (env []) zA (u "m.pyc") (st [])).2.2 (by decide) (st []) [] rfl).1 (by decide)
  exact absurd (congrArg (okv ·.2) this) (by decide)
theorem psNoAssert_wrong : ¬ PycSourceSpec psNoAssert := fun h => by
  exact absurd (congrArg (cls ·.2) ((h (env []) zA (u "m") (st [])).1 (by decide))) (by decide)

/-- Only `\r\n`. -/
def leCrlf (b : Bytes) : Bytes := bytesReplace [13, 10] [10] (b.length + 1) b
/-- `\r` first: `\r\n` becomes two newlines. -/
def leCrFirst (b : Bytes) : Bytes := bytesReplace [13] [10] (b.length + 1) b

theorem leId_wrong : ¬ LineEndingSpec id @compileSource := fun h =>
  absurd (h.2.1 []) (by decide)
theorem leCrlf_wrong : ¬ LineEndingSpec leCrlf @compileSource := fun h =>
  absurd (h.2.2.1 [] (by decide)) (by decide)
theorem leCrFirst_wrong : ¬ LineEndingSpec leCrFirst @compileSource := fun h =>
  absurd (h.2.1 []) (by decide)
/-- `compile(source, ...)` without the normalization. -/
theorem csRaw_wrong : ¬ LineEndingSpec normalizeLineEndings (fun E p s m => E.compile s p m) := fun h => by
  have := h.2.2.2.2 { env [] with compile := fun b _ _ => .ok b.length } [] [13, 10] []
  exact absurd (congrArg okv this) (by decide)

/-! ### `_get_module_code`, `get_code`, `get_filename` -/

/-- The suffixes tried in the opposite order. -/
def mcOrder : ∀ {S R : Type}, ZImpEnv S R → Zimp → UStr → Bool →
    ZM (Option ZCode × Bool × UStr) := fun E z n c =>
  moduleCodeLoop E z n (getModulePath z n) c searchOrder.reverse none
/-- The prefix of the importer is left out. -/
def mcPrefix : ∀ {S R : Type}, ZImpEnv S R → Zimp → UStr → Bool →
    ZM (Option ZCode × Bool × UStr) := fun E z n c =>
  moduleCodeLoop E z n (rpartitionDot n).2.2 c searchOrder none
/-- `.pyc` files are not looked for. -/
def mcNoPyc : ∀ {S R : Type}, ZImpEnv S R → Zimp → UStr → Bool →
    ZM (Option ZCode × Bool × UStr) := fun E z n c =>
  moduleCodeLoop E z n (getModulePath z n) c (searchOrder.filter fun x => !x.2.1) none

/-- Both `m/__init__.py` and `m.py`. -/
def bothF : Files := [(u "m/__init__.py", some (toc [1])), (u "m.py", some (toc [2]))]

theorem mcOrder_wrong : ¬ GetCodeSpec mcOrder @getCode @getFilename := fun h => by
  have := congrFun (h (env []) zA [109] (st bothF) false).1 (st bothF)
  exact absurd (congrArg (fun r => (okv r.2).map (·.2.2)) this) (by decide)
theorem mcPrefix_wrong : ¬ GetCodeSpec mcPrefix @getCode @getFilename := fun h => by
  have := congrFun (h (env []) ⟨[97], u "s/"⟩ [109] (st bothF) false).1 (st bothF)
  exact absurd (congrArg (fun r => (okv r.2).map (·.2.2)) this) (by decide)
theorem mcNoPyc_wrong : ¬ GetCodeSpec mcNoPyc @getCode @getFilename := fun h => by
  have := congrFun (h (env []) zA [109] (st [(u "m.pyc", none)]) false).1 (st [(u "m.pyc", none)])
  exact absurd (congrArg (fun r => cls r.2) this) (by decide)

/-- `get_code` that never reads a source. -/
def gcNoSource : ∀ {S R : Type}, ZImpEnv S R → Zimp → UStr → ZM (Option ZCode) := fun E z n => do
  let (c, _, _) ← getModuleCode E z n false
  pure c
/-- `get_filename` is the module path, not the path of the entry found. -/
def gfPath : ∀ {S R : Type}, ZImpEnv S R → Zimp → UStr → ZM UStr := fun E z n => do
  let _ ← getModuleCode E z n false
  pure (z.archive ++ [SEP] ++ getModulePath z n)
/-- `get_filename` that compiles too: a source that cannot be read fails. -/
def gfCompile : ∀ {S R : Type}, ZImpEnv S R → Zimp → UStr → ZM UStr := fun E z n => do
  let (_, _, m) ← getModuleCode E z n true
  pure m

def goodE : ZImpEnv Unit UStr := env (LOCAL_SIG ++ List.replicate 26 0 ++ [7])

theorem gcNoSource_wrong : ¬ GetCodeSpec @getModuleCode gcNoSource @getFilename := fun h => by
  have := (h goodE zA [109] (st mpyF) true).2.1 (st mpyF) (some (.src 0)) false [] rfl
  exact absurd (congrArg (fun r => (okv r.2).map (·.isSome)) this) (by decide)
theorem gfPath_wrong : ¬ GetCodeSpec @getModuleCode @getCode gfPath := fun h => by
  have := (h goodE zA [109] (st mpyF) true).2.2.1 (st mpyF) none false [] rfl
  exact absurd (congrArg (fun r => okv r.2) this) (by decide)
theorem gfCompile_wrong : ¬ GetCodeSpec @getModuleCode @getCode gfCompile := fun h => by
  have := (h (env []) zA [109] (st mpyF) true).2.2.1 (st mpyF) none false [] rfl
  exact absurd (congrArg (fun r => okv r.2) this) (by decide)

/-! ### `__init__`'s loop -/

/-- The path is not backed up. -/
def buNever : ∀ {S R : Type}, ZImpEnv S R → Nat → UStr → List UStr → PyE (UStr × List UStr) :=
  fun E _ p pre => match E.stat p with
    | .ok _ => .ok (p, pre)
    | .error _ => .error (zie "not a Zip file" (some p))
/-- A directory is accepted. -/
def buDir : ∀ {S R : Type}, ZImpEnv S R → Nat → UStr → List UStr → PyE (UStr × List UStr) :=
  fun E => backUp { E with stat := fun p => (E.stat p).map fun s => { s with mode := 0o100000 } }
/-- Every exception of `os.stat` backs up. -/
def buBare : ∀ {S R : Type}, ZImpEnv S R → Nat → UStr → List UStr → PyE (UStr × List UStr) :=
  fun E => backUp { E with stat := fun p => match E.stat p with
    | .ok s => .ok s
    | .error _ => .error boom }

/-- `a` is a regular file, nothing else exists. -/
def fileA : ZImpEnv Unit UStr :=
  { env [] with stat := fun p => if p = [97] then .ok { mode := 0o100000, mtime := 0 } else .error boom }

theorem buNever_wrong : ¬ BackUpSpec buNever := fun h => by
  have := (h fileA 1 (u "a/b") []).2.1 boom rfl (Or.inl (by decide)) (by decide)
  exact absurd (congrArg cls this) (by decide)
theorem buDir_wrong : ¬ BackUpSpec buDir := fun h => by
  have := (h { env [] with stat := fun _ => .ok { mode := 0o040000, mtime := 0 } } 1 [97] []).2.2.2.1
    { mode := 0o040000, mtime := 0 } rfl (by decide)
  exact absurd (congrArg cls this) (by decide)
theorem buBare_wrong : ¬ BackUpSpec buBare := fun h => by
  have := (h { env [] with stat := fun _ => .error kbd } 1 [97] []).2.2.1 kbd rfl (by decide)
  exact absurd (congrArg cls this) (by decide)

end PyLean.ImportSys.Zip.Wrong
