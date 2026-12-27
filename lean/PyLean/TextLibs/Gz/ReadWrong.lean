import PyLean.TextLibs.Gz.ReadSpec

/-! Wrong functions for the reader of Lib/gzip.py, each refuted by one call. The small world has one file in memory, a decompressor for members that are stored as a length and that many bytes, the sum of the bytes for the crc, and a log of the calls. -/

set_option linter.deprecated false
namespace PyLean.TextLibs.Gz

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb PyLean.TextLibs.Zf
open PyLean.TextLibs.Wv (B low self_ set_ lift within le unle num)

deriving instance DecidableEq for Rd
/-- What is left of the file, the end and the rest of the decompressor, and the log -/
structure Tw where
  data : B := []
  eof : Bool := false
  rest : B := []
  log : List (String × T) := []
  deriving DecidableEq
/-- A call: it goes to the log, and raises if it is in the list. -/
def tick {α : Type} (fail : List String) (n : String) (a : T) (m : Tw → α × Tw) : M Tw α := fun s =>
  let s := { s with log := s.log ++ [(n, a)] }
  if fail.contains n = true then (.error (.named "OSError" n), s) else (.ok (m s).1, (m s).2)
def tread (n : Int) : M Tw B := tick [] "read" [n.toNat] fun s => (s.data.take n.toNat, { s with data := s.data.drop n.toNat })
def sumc (d : B) (x : Int) : Int := x + (d.sum : Nat)
def tw (fail : List String := []) : RW Tw Nat where
  fread f n := tick fail "fread" [f, n.toNat] fun s => (s.data.take n.toNat, { s with data := s.data.drop n.toNat })
  fseek f n := tick fail "fseek" [f, n.toNat] fun s => (n, s)
  newDec := tick fail "newdec" [] fun s => (4, { s with eof := false, rest := [] })
  deof o := tick fail "eof" [o] fun s => (s.eof, s)
  needs o := tick fail "needs" [o] fun s => (true, s)
  unused o := tick fail "unused" [o] fun s => (s.rest, s)
  decompress o d n := tick fail "decompress" (o :: n.toNat :: d) fun s => match d with | [] => ([], s) | k :: d => (d.take k, { s with eof := true, rest := d.drop k })
  crc32 := sumc
  repr d := d
  fuel := 9
def head0 : B := [31, 139, 8, 0, 5, 0, 0, 0, 0, 255]
/-- A member with the data 7, 9 -/
def mem1 : B := head0 ++ [2, 7, 9, 16, 0, 0, 0, 2, 0, 0, 0]
def r0 : Rd Nat := { fp := { file := 3 }, dec := some 4 }
local macro "bad" h:term "," a:term "," s:term : term => `(Only.wrong $h $a $s (by decide +kernel))
local macro "no" h:term : term => `(absurd $h (by decide +kernel))
def tput (d : B) : M Tw Unit := tick [] "write" d fun s => ((), s)

/-- `write32u`: the highest byte first; modulo 2^32; a number of two bytes. -/
theorem u32_wrong : ¬Only (U32Steps tput) (fun v => write32u (fun d => tput d.reverse) v) ∧ ¬Only (U32Steps tput) (fun v => write32u tput (v % 4294967296)) ∧ ¬Only (U32Steps tput) (fun v => tput (le 2 v.toNat)) :=
  ⟨bad u32_only tput, 1, {}, bad u32_only tput, -1, {}, bad u32_only tput, 1, {}⟩
/-- `_read_exact`: one read; what is missing is not an error; the whole is asked for again. -/
def slow (n : Int) : M Tw B := tread (min n 2)
theorem exact_wrong : ¬Only (ExactSteps slow) slow ∧ ¬Only (ExactSteps slow) (fun n => tryX (readExact slow n) fun _ => some (pure [])) ∧ ¬Only (ExactSteps slow) (fun n => do let d ← slow n; if (d.length : Int) < n then return d ++ (← slow n) else return d) :=
  ⟨bad exact_only slow, 3, { data := [1, 2, 3] }, bad exact_only slow, 3, { data := [1] }, bad exact_only slow, 3, { data := [1, 2, 3, 4] }⟩
/-- `_read_until_null`: the byte 0 is not in the crc; it goes on behind the byte 0; the crc is not given. -/
theorem null_wrong : ¬Only (NullSteps sumc tread (untilNull sumc tread 5)) (fun c => do let b ← tread 1; if b = [] ∨ b = [0] then return c else untilNull sumc tread 5 c) ∧
    ¬Only (NullSteps sumc tread (untilNull sumc tread 5)) (fun c => do let c ← untilNull sumc tread 6 c; untilNull sumc tread 6 c) ∧ ¬Only (NullSteps sumc tread (untilNull sumc tread 5)) (fun c => do let _ ← untilNull sumc tread 6 c; return none) :=
  ⟨bad null_only sumc tread 5, some 0, { data := [3, 0] }, bad null_only sumc tread 5, some 0, { data := [3, 0, 4, 0] }, bad null_only sumc tread 5, some 0, { data := [3, 0] }⟩
def hd (flag : Nat) (r : B) : Tw := { data := [31, 139, 8, flag, 5, 0, 0, 0, 0, 255] ++ r }
abbrev Heads (f : M Tw (Option Int)) : Prop := Only (fun (_ : Unit) => HeaderSteps sumc id 9 tread) fun _ => f
/-- `_read_gzip_header`: no member is the time 0; the crc of the header is not looked at; the length of the extra field is not in the crc; the time is one more; the name is not skipped. -/
theorem header_wrong : ¬Heads (do let t ← readHeader sumc id 9 tread; return some (t.getD 0)) ∧ ¬Heads (tryX (readHeader sumc id 9 tread) fun e => if e.className = "BadGzipFile" then some (pure (some 5)) else none) ∧
    ¬Heads (readHeader (fun d x => if d.length = 2 then x else sumc d x) id 9 tread) ∧ ¬Heads (do let t ← readHeader sumc id 9 tread; return t.map (· + 1)) ∧ ¬Heads (do let _ ← tread 2; let b ← readExact tread 8; return some (num b 2 4 : Nat)) :=
  ⟨bad header_only sumc id 9 tread, (), {}, bad header_only sumc id 9 tread, (), hd 2 [0, 0], bad header_only sumc id 9 tread, (), hd 6 [1, 0, 7, 0, 0], bad header_only sumc id 9 tread, (), hd 0 [], bad header_only sumc id 9 tread, (), hd 8 [1, 0]⟩

/-! ### `_PaddedFile` -/

theorem padInit_wrong : ¬PadInitSpec (U := Tw) (fun n d => do padInit n d; set_ fun p => { p with length := 0 }) ∧ ¬PadInitSpec (U := Tw) (fun n d => do padInit n d; set_ fun p => { p with at_ := none }) ∧ ¬PadInitSpec (U := Tw) (fun _ d => padInit 0 d) :=
  ⟨fun h => no h 1 [1] ({}, {}), fun h => no h 1 [1] ({}, {}), fun h => no h 1 [1] ({}, {})⟩
def pd : Pad × Tw := ({ buffer := some [1, 2, 3], length := 3, file := 3, at_ := some 1 }, { data := [4, 5, 6] })
/-- `read`: the place does not move; the buffer alone; the file alone; the file is asked for all that is wanted, not for what is missing. -/
theorem padRead_wrong : ¬Only (PadReadSteps (tw).fread) (fun n => do let p ← self_; let d ← padRead (tw).fread n; set_ fun q => { q with at_ := p.at_ }; return d) ∧
    ¬Only (PadReadSteps (tw).fread) (fun n => do let p ← self_; if p.at_ = none then padRead (tw).fread n else return ((p.buffer.getD []).drop 1).take n.toNat) ∧ ¬Only (PadReadSteps (tw).fread) (fun n => do low ((tw).fread (← self_).file n)) ∧
    ¬Only (PadReadSteps (tw).fread) (fun n => do let p ← self_; set_ fun p => { p with at_ := none }; return sliceFrom (p.buffer.getD []) 1 ++ (← low ((tw).fread p.file n))) :=
  ⟨bad padRead_only (tw).fread, 1, pd, bad padRead_only (tw).fread, 3, pd, bad padRead_only (tw).fread, 1, pd, bad padRead_only (tw).fread, 3, pd⟩
/-- `prepend`: the bytes are put into the buffer also with a place; the length stays; the place goes to the begin. -/
theorem prepend_wrong : ¬PrependSpec (U := Tw) (fun d => set_ fun p => { p with buffer := some d, length := d.length, at_ := some 0 }) ∧ ¬PrependSpec (U := Tw) (fun d => do let p ← self_; padPrepend d; set_ fun q => { q with length := p.length }) ∧
    ¬PrependSpec (U := Tw) (fun d => do padPrepend d; set_ fun q => { q with at_ := some 0 }) :=
  ⟨fun h => no h [3] ({ pd.1 with at_ := some 3 }, {}), fun h => no h [3] ({ pd.1 with at_ := none, length := 0 }, {}), fun h => no h [3] ({ pd.1 with at_ := some 3 }, {})⟩
/-- `seek`: the buffer stays; the file is not moved; its answer is not given. `seekable`: False. -/
theorem padSeek_wrong : ¬Only (PadSeekSteps (tw).fseek) (fun n => do let p ← self_; let k ← padSeek (tw).fseek n; set_ fun q => { q with buffer := p.buffer }; return k) ∧ ¬Only (PadSeekSteps (tw).fseek) (fun n => do set_ fun p => { p with at_ := none, buffer := none }; return n) ∧
    ¬Only (PadSeekSteps (tw).fseek) (fun n => do let _ ← padSeek (tw).fseek n; return 0) ∧ ¬PadSeekableSpec (U := Tw) (return false) ∧ ¬PadSeekableSpec (U := Tw) (do set_ fun p => { p with at_ := none }; return true) :=
  ⟨bad padSeek_only (tw).fseek, 2, pd, bad padSeek_only (tw).fseek, 2, pd, bad padSeek_only (tw).fseek, 2, pd, fun h => no h pd, fun h => no h pd⟩

/-! ### `_GzipReader` -/

abbrev Unit1 (P : Rd Nat × Tw → GR Tw Nat α → Prop) (f : G Tw Nat α) : Prop := Only (fun (_ : Unit) => P) fun _ => f
/-- `__init__`: the old time stays; the size is 0; no decompressor; the file is another. -/
theorem rdInit_wrong : ¬Only (RdInitSteps tw) (fun f => do let r ← self_; rdInit tw f; set_ fun q => { q with mtime := r.mtime }) ∧ ¬Only (RdInitSteps tw) (fun f => do rdInit tw f; set_ fun q => { q with size := 0 }) ∧
    ¬Only (RdInitSteps tw) (fun f => do rdInit tw f; set_ fun q => { q with dec := none }) ∧ ¬Only (RdInitSteps tw) (fun f => rdInit tw (f + 1)) :=
  ⟨bad rdInit_only tw, 3, ({ r0 with mtime := some 1 }, {}), bad rdInit_only tw, 3, (r0, {}), bad rdInit_only tw, 3, (r0, {}), bad rdInit_only tw, 3, (r0, {})⟩
/-- `_init_read`: the size stays; the crc stays; the place is 0 too. -/
theorem initRead_wrong : ¬InitReadSpec (tw) (set_ fun r => { r with crc := some 0 }) ∧ ¬InitReadSpec (tw) (set_ fun r => { r with ssize := some 0 }) ∧ ¬InitReadSpec (tw) (do initRead tw; set_ fun r => { r with pos := 0 }) :=
  ⟨fun h => no h (r0, {}), fun h => no h (r0, {}), fun h => no h ({ r0 with pos := 3 }, {})⟩
/-- `_read_gzip_header`: always True; the time is not kept; the time is None without a member. -/
theorem rdHeader_wrong : ¬Unit1 (RdHeaderSteps tw) (do let _ ← rdHeader tw; return true) ∧ ¬Unit1 (RdHeaderSteps tw) (do let r ← self_; let b ← rdHeader tw; set_ fun q => { q with mtime := r.mtime }; return b) ∧
    ¬Unit1 (RdHeaderSteps tw) (do set_ fun q => { q with mtime := none }; rdHeader tw) :=
  ⟨bad rdHeader_only tw, (), (r0, {}), bad rdHeader_only tw, (), (r0, { data := mem1 }), bad rdHeader_only tw, (), ({ r0 with mtime := some 1 }, {})⟩
def atEnd (d : B) : Rd Nat × Tw := ({ r0 with crc := some 16, ssize := some 2 }, { data := d })
/-- `_read_eof`: the crc is not looked at; the size is not; the bytes of 0 stay; the byte behind them is lost; the size is not taken modulo 2^32. -/
theorem readEof_wrong : ¬Unit1 (ReadEofSteps tw) (do let r ← self_; set_ (fun q => { q with crc := some 17 }); readEof tw; set_ fun q => { q with crc := r.crc }) ∧
    ¬Unit1 (ReadEofSteps tw) (tryX (readEof tw) fun e => if e = badGz "Incorrect length of data produced" then some (pure ()) else none) ∧ ¬Unit1 (ReadEofSteps tw) (do let _ ← onPad (readExact (padRead (tw).fread) 8)) ∧
    ¬Unit1 (ReadEofSteps tw) (do readEof tw; set_ fun r => { r with fp := { r.fp with buffer := some [], length := 0, at_ := none } }) ∧
    ¬Unit1 (ReadEofSteps tw) (do if (← self_).ssize.getD 0 > 4294967295 then raise (badGz "Incorrect length of data produced") else readEof tw) :=
  ⟨bad readEof_only tw, (), atEnd [17, 0, 0, 0, 2, 0, 0, 0], bad readEof_only tw, (), atEnd [16, 0, 0, 0, 3, 0, 0, 0], bad readEof_only tw, (), atEnd [16, 0, 0, 0, 2, 0, 0, 0, 0, 0, 31], bad readEof_only tw, (), atEnd [16, 0, 0, 0, 2, 0, 0, 0, 0, 0, 31],
    bad readEof_only tw, (), ({ (atEnd []).1 with ssize := some 4294967298 }, { data := [16, 0, 0, 0, 2, 0, 0, 0] })⟩
abbrev Reads (f : Int → G Tw Nat B) : Prop := Only (ReadSteps tw (readAll tw 9)) f
/-- `read`: only the first member; the place does not move; the crc is not kept; -1 is a single read; 0 reads a member; the end of the data in the middle is no error. -/
theorem read_wrong : ¬Reads (fun n => if n < 0 then readSome tw 9 else readSome tw n) ∧ ¬Reads (fun n => do let r ← self_; let d ← rdRead tw n; set_ fun q => { q with pos := r.pos }; return d) ∧
    ¬Reads (fun n => do let d ← rdRead tw n; set_ fun q => { q with crc := some 0 }; return d) ∧ ¬Reads (fun n => if n = 0 then rdRead tw 1 else rdRead tw n) ∧
    ¬Reads (fun n => tryX (rdRead tw n) fun e => if e = ended then some (pure []) else none) ∧ ¬Reads (fun n => rdRead tw (min n 1)) :=
  ⟨bad rdRead_only tw, -1, (r0, { data := mem1 ++ mem1 }), bad rdRead_only tw, 5, (r0, { data := mem1 }), bad rdRead_only tw, 5, (r0, { data := mem1 }), bad rdRead_only tw, 0, (r0, { data := mem1 }), bad rdRead_only tw, 5, (r0, { data := head0 }),
    bad rdRead_only tw, 5, (r0, { data := mem1 })⟩
/-- One pass: a new member keeps the old sums; what is left is not put back; the size is not known at the end. -/
theorem pass_wrong : ¬Only (PassSteps tw) (fun n => do let r ← self_; let x ← readPass tw n; set_ fun q => { q with crc := r.crc }; return x) ∧ ¬Only (PassSteps tw) (fun n => do let x ← readPass tw n; set_ fun q => { q with fp := { q.fp with buffer := some [] } }; return x) ∧
    ¬Only (PassSteps tw) (fun n => do let r ← self_; let x ← readPass tw n; set_ fun q => { q with size := r.size }; return x) :=
  ⟨bad pass_only tw, 5, (r0, { data := mem1 }), bad pass_only tw, 5, (r0, { data := mem1 }), bad pass_only tw, 5, ({ r0 with pos := 6 }, {})⟩
/-- `_rewind`: no new member; the place stays; the old decompressor; the size is forgotten. -/
theorem rewind_wrong : ¬Unit1 (RewindSteps tw) (do let r ← self_; rdRewind tw; set_ fun q => { q with fresh := r.fresh }) ∧ ¬Unit1 (RewindSteps tw) (do let r ← self_; rdRewind tw; set_ fun q => { q with pos := r.pos }) ∧
    ¬Unit1 (RewindSteps tw) (do let r ← self_; rdRewind tw; set_ fun q => { q with dec := r.dec }) ∧ ¬Unit1 (RewindSteps tw) (do rdRewind tw; set_ fun q => { q with size := -1 }) :=
  let s : Rd Nat × Tw := ({ r0 with fresh := false, pos := 2, dec := some 5, size := 6 }, {})
  ⟨bad rewind_only tw, (), s, bad rewind_only tw, (), s, bad rewind_only tw, (), s, bad rewind_only tw, (), s⟩

/-! ### `compress` and `decompress` -/

def zc (d : B) (l w : Int) : M Tw B := tick [] "compress" (l.toNat :: w.toNat :: d) fun s => ([31, 139, 8, 0, 0, 0, 0, 0, 2, 3] ++ d, s)
def clock : M Tw Tm := tick [] "now" [] fun s => (.int 77, s)
abbrev Comps (f : B × Int × Option Tm → M Tw B) : Prop := Only (CompressSteps zc clock) f
/-- `compress`: the level is always 6; None is the time 0; a time below 0 is modulo 2^32; the byte for the system stays; the clock is always asked. -/
theorem compress_wrong : ¬Comps (fun a => compress zc clock a.1 6 a.2.2) ∧ ¬Comps (fun a => compress zc clock a.1 a.2.1 (some (a.2.2.getD (.int 0)))) ∧
    ¬Comps (fun a => compress zc clock a.1 a.2.1 (a.2.2.map fun t => match t with | .int n => .int (n % 4294967296) | t => t)) ∧ ¬Comps (fun a => do let z ← compress zc clock a.1 a.2.1 a.2.2; return z.set 9 3) ∧
    ¬Comps (fun a => do let _ ← clock; compress zc clock a.1 a.2.1 a.2.2) :=
  ⟨bad compress_only zc clock, ([1], 9, some (.int 5)), {}, bad compress_only zc clock, ([1], 9, none), {}, bad compress_only zc clock, ([1], 9, some (.int (-1))), {}, bad compress_only zc clock, ([1], 9, some (.int 5)), {}, bad compress_only zc clock, ([1], 9, some (.int 5)), {}⟩
def infl : Inflate Tw := fun d => tick [] "inflate" d fun s => match d with | [] => (([], false, []), s) | k :: d => ((d.take k, true, d.drop k), s)
abbrev Decs (f : List B × B → M Tw B) : Prop := Only (MemberSteps sumc id infl (members sumc id infl 5)) f
/-- `decompress`: only the first member; a wrong crc passes; the bytes of 0 behind a member are not skipped; the data so far is lost; what is cut gives what there is. -/
theorem decompress_wrong : ¬Decs (fun a => do let (d, _, _) ← infl (a.2.drop 10); return a.1.flatten ++ d) ∧ ¬Decs (fun a => tryX (members sumc id infl 6 a.1 a.2) fun e => if e = badGz "CRC check failed" then some (pure []) else none) ∧
    ¬Decs (fun a => do if a.2.getLast? = some 0 ∧ a.2.length > 21 then raise (badGz "Not a gzipped file") else members sumc id infl 6 a.1 a.2) ∧ ¬Decs (fun a => members sumc id infl 6 [] a.2) ∧ ¬Decs (fun a => tryX (members sumc id infl 6 a.1 a.2) fun e => if e = ended then some (pure []) else none) :=
  ⟨bad member_only sumc id infl 5, ([], mem1 ++ mem1), {}, bad member_only sumc id infl 5, ([], mem1.set 13 9), {}, bad member_only sumc id infl 5, ([], mem1 ++ [0]), {}, bad member_only sumc id infl 5, ([[1]], []), {}, bad member_only sumc id infl 5, ([], head0), {}⟩
end PyLean.TextLibs.Gz
