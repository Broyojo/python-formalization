import PyLean.TextLibs.Gz.ReadWrong
import PyLean.TextLibs.Gz.MainSpec

/-! Wrong functions for `GzipFile`, `_WriteBufferStream`, `open` and `main` of Lib/gzip.py, each refuted by one call in the small world: every file and buffer writes its calls to the log. -/

set_option linter.deprecated false
namespace PyLean.TextLibs.Gz

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb PyLean.TextLibs.Zf
open PyLean.TextLibs.Wv (B low self_ set_ lift within le unle num)

deriving instance DecidableEq for Binary64.F64
deriving instance DecidableEq for Tm
deriving instance DecidableEq for Gz
deriving instance DecidableEq for Handle
deriving instance DecidableEq for Opened
deriving instance DecidableEq for Wbs
/-- A call that gives a value -/
def tk {α : Type} (fail : List String) (n : String) (a : T) (x : α) : M Tw α := tick fail n a fun s => (x, s)
def bt {α : Type} (fail : List String) (n : String) (a : T) (x : α) : H Tw Nat α := low (tk fail n a x)
def nt : Name → T | .str t => 115 :: t | .bytes b => 98 :: b | .obj n => [111, n]
def gw (fail : List String := []) (bclosed : Bool := false) (fname : Name := .str [110]) (fmode : T := cs "rb") : GW Tw Nat where
  write f d := tk fail "write" (f :: d) ()
  fflush f := tk fail "fflush" [f] ()
  close f := tk fail "close" [f] ()
  fileno f := tk fail "fileno" [f] 7
  nameOf f := tk fail "name" [f] fname
  modeOf f := tk fail "mode" [f] (.ok fmode)
  reprOf _ := tk fail "repr" [] [60, 102, 62]
  openF n m := tk fail "open" (nt n ++ m) 5
  fspath n := tk fail "fspath" (nt n) n
  basename t := ((t.reverse).takeWhile (· ≠ 47)).reverse
  newReader f := bt fail "reader" [f] 21
  newWriter n := bt fail "writer" [n.toNat] 22
  bflush b := bt fail "bflush" [b] ()
  bclose b := bt fail "bclose" [b] ()
  bclosed b := bt fail "bclosed" [b] bclosed
  bwrite b d := do let d ← lift d; bt fail "bwrite" (b :: d) d.length
  bread b n := low (tick fail "bread" [b, n.toNat] fun s => (s.data.take n.toNat, { s with data := s.data.drop n.toNat }))
  bread1 b n := bt fail "bread1" [b, n.toNat] [2]
  bpeek b n := bt fail "bpeek" [b, n.toNat] [3]
  binto b n := bt fail "binto" [b, n] 4
  binto1 b n := bt fail "binto1" [b, n] 5
  bseek b n w := bt fail "bseek" [b, n.toNat, w.toNat] n
  bline b n := bt fail "bline" [b, n.toNat] [6]
  bmtime b := bt fail "bmtime" [b] (some 8)
  ident := 255
  cobj n := tk fail "cobj" [n.toNat] 9
  comp o d := tk fail "comp" (o :: d) d
  cflush o m := tk fail "cflush" (o :: (m.map Int.toNat).toList) [11]
  crc32 := sumc
  now := tk fail "now" [] (.int 77)
  warnMode := tk fail "warnMode" [] ()
  warnOpen := tk fail "warnOpen" [] ()
  unraisable e := tk fail "unraisable" (cs e.className) ()
/-- An open writer and an open reader -/
def gwr : Gz Nat × Tw := ({ mode := some wb, fileobj := some 3, buffer := some 22, name := some (.str (cs "d/a.gz")), crc := some 16, size := some 4294967298, offset := some 2, compress := some 9, wmtime := some (some (.int 5)), bufsize := some 4 }, {})
def grd : Gz Nat × Tw := ({ mode := some rb, fileobj := some 3, buffer := some 21, name := some (.str []) }, {})
/-- The same with a file that it has opened -/
def own (s : Gz Nat × Tw) : Gz Nat × Tw := ({ s.1 with my := some 3 }, s.2)
def shutG (s : Gz Nat × Tw) : Gz Nat × Tw := ({ s.1 with fileobj := none }, s.2)
local macro "bad" h:term "," a:term "," s:term : term => `(Only.wrong $h $a $s (by decide +kernel))
local macro "no" h:term : term => `(absurd $h (by decide +kernel))
abbrev U1 (P : Gz Nat × Tw → HR Tw Nat α → Prop) (f : H Tw Nat α) : Prop := Only (fun (_ : Unit) => P) fun _ => f
/-- `g` runs with some attributes changed, which are put back after it. -/
def with_ (f : Gz Nat → Gz Nat) (back : Gz Nat → Gz Nat → Gz Nat) (m : H Tw Nat α) : H Tw Nat α := do let g ← self_; set_ f; let r ← m; set_ (back g); return r

/-- `_close`: the file is not closed; a file that was given is closed; `myfileobj` stays. -/
theorem shut_wrong : ¬U1 (ShutSteps gw) (set_ fun g => { g with fileobj := none, my := none }) ∧ ¬U1 (ShutSteps gw) (do match (← self_).fileobj with | some f => low ((gw).close f) | none => pure (); shut { gw with close := fun _ => pure () }) ∧
    ¬U1 (ShutSteps gw) (do let g ← self_; shut gw; set_ fun x => { x with my := g.my }) := ⟨bad shut_only gw, (), own gwr, bad shut_only gw, (), gwr, bad shut_only gw, (), own gwr⟩
/-- What is written at the end: the size as it is, not modulo 2^32; no crc; the size first; the buffer is not flushed. -/
theorem tail_wrong : ¬Only (TailSteps gw) (fun f => do onBuf "flush" (gw).bflush; let z ← low ((gw).cflush 9 none); low ((gw).write f z); write32u (fun d => low ((gw).write f d)) 16; write32u (fun d => low ((gw).write f d)) (← attr "size" (·.size))) ∧
    ¬Only (TailSteps gw) (fun f => with_ (fun g => { g with crc := some 0 }) (fun o g => { g with crc := o.crc }) (tail gw f)) ∧ ¬Only (TailSteps gw) (fun f => tail { gw with bflush := fun _ => pure () } f) ∧ ¬Only (TailSteps gw) (fun f => tail { gw with cflush := fun o _ => (gw).cflush o (some 4) } f) :=
  ⟨bad tail_only gw, 3, gwr, bad tail_only gw, 3, gwr, bad tail_only gw, 3, gwr, bad tail_only gw, 3, gwr⟩
/-- `close`: the object stays open after an exception; the reader's buffer is not closed; a closed buffer is not looked at; nothing is written; a second `close` writes again. -/
theorem close_wrong : ¬U1 (CloseSteps (gw ["bflush"])) (do tail (gw ["bflush"]) 3; shut (gw ["bflush"])) ∧ ¬U1 (CloseSteps gw) (gzClose { gw with bclose := fun _ => pure () }) ∧ ¬U1 (CloseSteps (gw [] true)) (gzClose { gw [] true with bclosed := fun b => bt [] "bclosed" [b] false }) ∧
    ¬U1 (CloseSteps gw) (do let _ ← (gw).bclosed 22; shut gw) ∧ ¬U1 (CloseSteps gw) (do if (← self_).fileobj = none then tail gw 3 else gzClose gw) :=
  ⟨bad close_only _, (), own gwr, bad close_only gw, (), grd, bad close_only _, (), gwr, bad close_only gw, (), gwr, bad close_only gw, (), shutG gwr⟩
/-- `__del__`: no warning; a warning for a reader; the exception goes on; it is lost. -/
theorem del_wrong : ¬U1 (DelSteps gw) (gzDel { gw with warnOpen := pure () }) ∧ ¬U1 (DelSteps gw) (do low (gw).warnOpen; gzDel { gw with warnOpen := pure () }) ∧ ¬U1 (DelSteps (gw ["bflush"])) (do low (gw).warnOpen; gzClose (gw ["bflush"])) ∧
    ¬U1 (DelSteps (gw ["bflush"])) (gzDel { gw ["bflush"] with unraisable := fun _ => pure () }) := ⟨bad del_only gw, (), gwr, bad del_only gw, (), grd, bad del_only _, (), gwr, bad del_only _, (), gwr⟩
/-- `_init_write`: the name is not kept; the place stays; the size stays. -/
theorem initWrite_wrong : ¬InitWriteSpec (gw) (fun _ => initWrite gw (.str [])) ∧ ¬InitWriteSpec (gw) (fun n => do let g ← self_; initWrite gw n; set_ fun x => { x with offset := g.offset }) ∧ ¬InitWriteSpec (gw) (fun n => do let g ← self_; initWrite gw n; set_ fun x => { x with size := g.size }) :=
  ⟨fun h => no h (.str [97]) gwr, fun h => no h (.str [97]) gwr, fun h => no h (.str [97]) gwr⟩
/-- `_write_gzip_header`: with the directory; `.gz` stays; the clock always; no flag for the name; the level is not said; no byte 0 behind the name; the name of a byte above 127 left out. -/
theorem header_out_wrong : ¬Only (HeaderOutSteps gw) (writeHeader { gw with basename := id }) ∧ ¬Only (HeaderOutSteps gw) (fun l => with_ (fun g => { g with name := some (.str (cs "a.gz.gz")) }) (fun o g => { g with name := o.name }) (writeHeader gw l)) ∧
    ¬Only (HeaderOutSteps gw) (fun l => with_ (fun g => { g with wmtime := some none }) (fun o g => { g with wmtime := o.wmtime }) (writeHeader gw l)) ∧ ¬Only (HeaderOutSteps gw) (fun _ => writeHeader gw 6) ∧
    ¬Only (HeaderOutSteps gw) (fun l => with_ (fun g => { g with name := some (.str []) }) (fun o g => { g with name := o.name }) (writeHeader gw l)) ∧ ¬Only (HeaderOutSteps gw) (writeHeader { gw with write := fun p d => (gw).write p (if d.length > 1 ∧ d.getLast? = some 0 then d.dropLast else d) }) :=
  ⟨bad headerOut_only gw, 9, gwr, bad headerOut_only gw, 9, gwr, bad headerOut_only gw, 9, gwr, bad headerOut_only gw, 9, gwr, bad headerOut_only gw, 9, gwr, bad headerOut_only gw, 9, gwr⟩
def ai (n : Option Name) (m : Option T) (f : Option Nat) : Args := { filename := n, mode := m, level := 9, file := f, mtime := some (.int 5) }
/-- `__init__`: the level is not used; the mode of the file is not asked for; the name of the file is not; a file that was opened stays open after an exception; a mode with U passes; the time is not kept; no warning. -/
theorem init_wrong : ¬Only (InitSteps gw) (fun a => gzInit gw { a with level := 6 }) ∧ ¬Only (InitSteps (gw [] false (.str [110]) wb)) (fun a => gzInit (gw [] false (.str [110]) wb) { a with mode := some (a.mode.getD rb) }) ∧
    ¬Only (InitSteps gw) (fun a => gzInit gw { a with filename := some (a.filename.getD (.str [])) }) ∧ ¬Only (InitSteps (gw ["cobj"])) (fun a => gzInit { gw ["cobj"] with close := fun _ => pure () } a) ∧
    ¬Only (InitSteps gw) (fun a => gzInit gw { a with mode := a.mode.map (·.filter (· ≠ 85)) }) ∧ ¬Only (InitSteps gw) (fun a => gzInit gw { a with mtime := none }) ∧ ¬Only (InitSteps (gw [] false (.str [110]) wb)) (gzInit { gw [] false (.str [110]) wb with warnMode := pure () }) ∧
    ¬Only (InitSteps gw) (fun a => do gzInit gw a; set_ fun g => { g with my := none }) :=
  ⟨bad init_only gw, ai (some (.str [97])) (some wb) none, ({}, {}), bad init_only _, ai none none (some 3), ({}, {}), bad init_only gw, ai none (some rb) (some 3), ({}, {}), bad init_only _, ai (some (.str [97])) (some wb) none, ({}, {}),
    bad init_only gw, ai (some (.str [97])) (some (cs "rU")) none, ({}, {}), bad init_only gw, ai (some (.str [97])) (some wb) none, ({}, {}), bad init_only _, ai none none (some 3), ({}, {}), bad init_only gw, ai (some (.str [97])) (some rb) none, ({}, {})⟩

/-! ### Writing and reading -/

/-- `write`: a closed object writes; a reader writes; the number is not given; a byte is lost. -/
theorem write_wrong : ¬Only (WriteSteps gw) (fun d => onBuf "write" fun b => (gw).bwrite b d) ∧ ¬Only (WriteSteps gw) (fun d => do notClosed; onBuf "write" fun b => (gw).bwrite b d) ∧ ¬Only (WriteSteps gw) (fun d => do let _ ← gzWrite gw d; return 0) ∧
    ¬Only (WriteSteps gw) (fun d => gzWrite gw (d.map (·.drop 1))) := ⟨bad write_only gw, .ok [1], shutG gwr, bad write_only gw, .ok [1], grd, bad write_only gw, .ok [1], gwr, bad write_only gw, .ok [1], gwr⟩
/-- `_write_raw`: the crc of what the compressor gave; the size stays; the place stays; the data goes to the file as it is; no bytes ask the compressor too. -/
theorem writeRaw_wrong : ¬Only (WriteRawSteps gw) (fun d => with_ id (fun o g => { g with crc := o.crc }) (writeRaw gw d)) ∧ ¬Only (WriteRawSteps gw) (fun d => with_ id (fun o g => { g with size := o.size }) (writeRaw gw d)) ∧
    ¬Only (WriteRawSteps gw) (fun d => with_ id (fun o g => { g with offset := o.offset }) (writeRaw gw d)) ∧ ¬Only (WriteRawSteps gw) (writeRaw { gw with comp := fun _ d => pure d }) ∧
    ¬Only (WriteRawSteps gw) (fun d => if d = .ok [] then (do let _ ← low ((gw).comp 9 []); return 0) else writeRaw gw d) := ⟨bad writeRaw_only gw, .ok [1], gwr, bad writeRaw_only gw, .ok [1], gwr, bad writeRaw_only gw, .ok [1], gwr, bad writeRaw_only gw, .ok [1], gwr, bad writeRaw_only gw, .ok [], gwr⟩
/-- A method on an object of the class c without the attribute crc, with the name of the class in full, and with the name GzipFile whatever the class is -/
def bare (c : String) : Gz Nat × Tw := ({ gwr.1 with crc := none, cls := c }, {})
def misnamed (name : Gz Nat → String) (m : H Tw Nat α) : H Tw Nat α := fun s => match m s with
  | (.error (.named "AttributeError" _), t) => (.error (.named "AttributeError" ("'" ++ name t.1 ++ "' object has no attribute 'crc'")), t)
  | r => r
def long101 : String := String.ofList (List.replicate 99 'a' ++ ['é'])
theorem class_wrong : ¬Only (WriteRawSteps gw) (fun d => misnamed (·.cls) (writeRaw gw d)) ∧ ¬Only (WriteRawSteps gw) (fun d => misnamed (fun _ => "GzipFile") (writeRaw gw d)) ∧
    ¬Only (TailSteps gw) (fun f => misnamed (·.cls) (tail gw f)) ∧ ¬Only (TailSteps gw) (fun f => misnamed (fun _ => "GzipFile") (tail gw f)) :=
  ⟨bad writeRaw_only gw, .ok [1], bare long101, bad writeRaw_only gw, .ok [1], bare "Sub", bad tail_only gw, 3, bare long101, bad tail_only gw, 3, bare "Sub"⟩
/-- `flush`: the mode of zlib is not passed on; the file is not flushed; the buffer is not; a reader's file is flushed. -/
theorem flush_wrong : ¬Only (FlushSteps gw) (fun _ => gzFlush gw 2) ∧ ¬Only (FlushSteps gw) (gzFlush { gw with fflush := fun _ => pure () }) ∧ ¬Only (FlushSteps gw) (gzFlush { gw with bflush := fun _ => pure () }) ∧
    ¬Only (FlushSteps gw) (fun m => do gzFlush gw m; if (← self_).mode = some rb then onFile "flush" (gw).fflush) := ⟨bad flush_only gw, 4, gwr, bad flush_only gw, 4, gwr, bad flush_only gw, 4, gwr, bad flush_only gw, 4, grd⟩
/-- `_check_read`: everything passes; a closed object is refused too; the name of the caller is not said. -/
theorem checkRead_wrong : ¬CheckReadSpec (U := Tw) (O := Nat) (fun _ => pure ()) ∧ ¬CheckReadSpec (U := Tw) (O := Nat) (fun c => do notClosed; checkRead c) ∧ ¬CheckReadSpec (U := Tw) (O := Nat) (fun _ => checkRead "read") :=
  ⟨fun h => no h "peek" gwr, fun h => no h "peek" (shutG grd), fun h => no h "peek" gwr⟩
/-- For each of `read`, `read1`, `peek`, `readinto`, `readinto1`: no check, the argument changed, or another method of the buffer. -/
theorem reads_wrong : (∀ f ∈ [(fun n => onBuf "read" fun b => (gw).bread b n : Int → H Tw Nat B), fun _ => gzRead gw (-1), gzRead1 gw], ¬ReadsSpec (gw) f (gzRead1 gw) (gzPeek gw) (gzInto gw) (gzInto1 gw)) ∧
    (∀ f ∈ [(fun n => onBuf "read1" fun b => (gw).bread1 b (if n < 0 then 131072 else n) : Int → H Tw Nat B), fun n => reads "read1" fun b => (gw).bread1 b n, gzRead gw], ¬ReadsSpec (gw) (gzRead gw) f (gzPeek gw) (gzInto gw) (gzInto1 gw)) ∧
    (∀ f ∈ [(fun n => onBuf "peek" fun b => (gw).bpeek b n : Int → H Tw Nat B), fun _ => gzPeek gw 1, gzRead gw], ¬ReadsSpec (gw) (gzRead gw) (gzRead1 gw) f (gzInto gw) (gzInto1 gw)) ∧
    (∀ f ∈ [(fun n => onBuf "readinto" fun b => (gw).binto b n : Nat → H Tw Nat Int), fun n => gzInto gw (n + 1), gzInto1 gw], ¬ReadsSpec (gw) (gzRead gw) (gzRead1 gw) (gzPeek gw) f (gzInto1 gw)) ∧
    ∀ f ∈ [(fun n => onBuf "readinto1" fun b => (gw).binto1 b n : Nat → H Tw Nat Int), fun n => gzInto1 gw (n + 1), gzInto gw], ¬ReadsSpec (gw) (gzRead gw) (gzRead1 gw) (gzPeek gw) (gzInto gw) f := by
  have P := reads_proven (gw)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro f hf h <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hf <;> rcases hf with rfl | rfl | rfl
  · exact (bad P.1, 1, shutG grd) h.1
  · exact (bad P.1, 1, grd) h.1
  · exact (bad P.1, 1, grd) h.1
  · exact (bad P.2.1, 1, shutG grd) h.2.1
  · exact (bad P.2.1, -1, grd) h.2.1
  · exact (bad P.2.1, 1, grd) h.2.1
  · exact (bad P.2.2.1, 5, shutG grd) h.2.2.1
  · exact (bad P.2.2.1, 5, grd) h.2.2.1
  · exact (bad P.2.2.1, 5, grd) h.2.2.1
  · exact (bad P.2.2.2.1, 5, shutG grd) h.2.2.2.1
  · exact (bad P.2.2.2.1, 5, grd) h.2.2.2.1
  · exact (bad P.2.2.2.1, 5, grd) h.2.2.2.1
  · exact (bad P.2.2.2.2, 5, shutG grd) h.2.2.2.2
  · exact (bad P.2.2.2.2, 5, grd) h.2.2.2.2
  · exact (bad P.2.2.2.2, 5, grd) h.2.2.2.2
/-- `readline`: a closed object reads; a writer is refused with the text of `read`; the size is not passed on. -/
theorem line_wrong : ¬Only (LineSteps gw) (fun n => onBuf "readline" fun b => (gw).bline b n) ∧ ¬Only (LineSteps gw) (fun n => do notClosed; checkRead "readline"; gzLine gw n) ∧ ¬Only (LineSteps gw) (fun _ => gzLine gw (-1)) :=
  ⟨bad line_only gw, 3, shutG grd, bad line_only gw, 3, gwr, bad line_only gw, 3, grd⟩
/-- `rewind`: a closed reader is refused here; a writer goes back; nothing is done. -/
theorem rew_wrong : ¬U1 (RewSteps gw) (do notClosed; gzRewind gw) ∧ ¬U1 (RewSteps gw) (do let _ ← onBuf "seek" fun b => (gw).bseek b 0 0) ∧ ¬U1 (RewSteps gw) (do if (← self_).mode ≠ some rb then gzRewind gw) :=
  ⟨bad rew_only gw, (), shutG grd, bad rew_only gw, (), gwr, bad rew_only gw, (), grd⟩
/-- `seek`: in a writer the place is counted from here also with whence 0; back is nothing; only whole pieces are written; from the end counts from here; the buffer is not flushed; in a reader whence is not passed on. -/
theorem seek_wrong : ¬Only (SeekSteps gw) (fun a => gzSeek gw a.1 1) ∧ ¬Only (SeekSteps gw) (fun a => gzSeek gw (max a.1 2) a.2) ∧ ¬Only (SeekSteps gw) (fun a => gzSeek gw (a.1 - (a.1 - 2) % 4) a.2) ∧ ¬Only (SeekSteps gw) (fun a => gzSeek gw a.1 (min a.2 1)) ∧
    ¬Only (SeekSteps gw) (fun a => gzSeek { gw with bflush := fun _ => pure () } a.1 a.2) ∧ ¬Only (SeekSteps gw) (fun a => gzSeek gw a.1 0) :=
  ⟨bad seek_only gw, (7, 0), gwr, bad seek_only gw, (0, 0), gwr, bad seek_only gw, (7, 0), gwr, bad seek_only gw, (7, 2), gwr, bad seek_only gw, (7, 0), gwr, bad seek_only gw, (7, 1), grd⟩
/-- `tell`: a closed object answers; the buffer is not flushed; the attribute is given for a reader too. -/
theorem tell_wrong : ¬U1 (TellSteps gw) (do onBuf "flush" (gw).bflush; gzSeek gw 0 1) ∧ ¬U1 (TellSteps gw) (do notClosed; gzSeek gw 0 1) ∧ ¬U1 (TellSteps gw) (do notClosed; onBuf "flush" (gw).bflush; attr "offset" (·.offset)) :=
  ⟨bad tell_only gw, (), shutG gwr, bad tell_only gw, (), gwr, bad tell_only gw, (), grd⟩
/-- `closed`: by the buffer, never, or always; `readable`, `writable`: by the file, or the other; `seekable`: only a reader; `mtime`: the time that is to be written, that of the file, None; `fileno`: a fixed number, None for a closed object, the number of the buffer. -/
theorem ask_wrong : (∀ f ∈ [(do return (← self_).buffer.isNone : H Tw Nat Bool), pure false, pure true], ¬AskSpec (gw) f gzReadable gzWritable gzSeekable (gzMtime gw) (gzFileno gw)) ∧
    (∀ f ∈ [(do return (← self_).fileobj.isSome : H Tw Nat Bool), gzWritable, pure true], ¬AskSpec (gw) gzClosed f gzWritable gzSeekable (gzMtime gw) (gzFileno gw)) ∧ (∀ f ∈ [(do return (← self_).fileobj.isSome : H Tw Nat Bool), gzReadable, pure true], ¬AskSpec (gw) gzClosed gzReadable f gzSeekable (gzMtime gw) (gzFileno gw)) ∧
    ¬AskSpec (gw) gzClosed gzReadable gzWritable gzReadable (gzMtime gw) (gzFileno gw) ∧
    (∀ f ∈ [(pure none : H Tw Nat (Option Int)), do let _ ← gzMtime gw; pure none, do notClosed; gzMtime gw], ¬AskSpec (gw) gzClosed gzReadable gzWritable gzSeekable f (gzFileno gw)) ∧
    ∀ f ∈ [(pure 7 : H Tw Nat Int), do notClosed; gzFileno gw, do let _ ← gzFileno gw; pure 3], ¬AskSpec (gw) gzClosed gzReadable gzWritable gzSeekable (gzMtime gw) f := by
  have P := ask_proven (gw)
  refine ⟨?_, ?_, ?_, fun h => no h.2.2.2.1 gwr, ?_, ?_⟩ <;> intro f hf h <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hf <;> rcases hf with rfl | rfl | rfl
  · exact no h.1 (shutG gwr)
  · exact no h.1 (shutG gwr)
  · exact no h.1 gwr
  · exact no h.2.1 gwr
  · exact no h.2.1 gwr
  · exact no h.2.1 gwr
  · exact no h.2.2.1 grd
  · exact no h.2.2.1 grd
  · exact no h.2.2.1 grd
  · exact (bad P.2.2.2.2.1, (), grd) h.2.2.2.2.1
  · exact (bad P.2.2.2.2.1, (), grd) h.2.2.2.2.1
  · exact (bad P.2.2.2.2.1, (), shutG grd) h.2.2.2.2.1
  · exact (bad P.2.2.2.2.2, (), gwr) h.2.2.2.2.2
  · exact (bad P.2.2.2.2.2, (), shutG gwr) h.2.2.2.2.2
  · exact (bad P.2.2.2.2.2, (), gwr) h.2.2.2.2.2
/-- `__repr__`: the whole repr of the file; no id; the id in decimal digits. -/
theorem repr_wrong : ¬U1 (ReprSteps gw) (do let s ← low ((gw).reprOf (← self_).fileobj); return cs "<gzip " ++ s ++ cs " 0xff>") ∧ ¬U1 (ReprSteps gw) (do let t ← gzRepr gw; return t.take 7 ++ [62]) ∧ ¬U1 (ReprSteps gw) (do let t ← gzRepr gw; return t.take 8 ++ cs "255>") :=
  ⟨bad repr_only gw, (), gwr, bad repr_only gw, (), gwr, bad repr_only gw, (), gwr⟩

/-! ### `_WriteBufferStream` -/

def al (b : Bool) (n : Nat) : M Tw Bool := tk [] "alive" [n] b
def raw (n : Nat) (d : Py B) : M Tw Int := do tk [] "raw" (n :: d.toOption.getD []) (d.toOption.getD []).length
/-- `__init__`: no reference, a fixed one; `write`: the object is not asked for; the data is lost; its number is not given; `seekable` True, `writable` False. -/
theorem wbs_wrong : (∀ f ∈ [(fun _ => pure () : Nat → M (Wbs × Tw) Unit), fun _ => wbsInit 0, fun n => wbsInit (n + 1)], ¬WbsSpec f wbsWrite wbsSeekable wbsWritable) ∧
    (∀ f ∈ [(fun _ r d => do low (r (← self_).ref d) : (Nat → M Tw Bool) → (Nat → Py B → M Tw Int) → Py B → M (Wbs × Tw) Int), fun a r _ => wbsWrite a r (.ok []), fun a r d => do let _ ← wbsWrite a r d; return 0], ¬WbsSpec wbsInit f wbsSeekable wbsWritable) ∧
    ¬WbsSpec (U := Tw) wbsInit wbsWrite wbsWritable wbsWritable ∧ ¬WbsSpec (U := Tw) wbsInit wbsWrite wbsSeekable wbsSeekable := by
  have P := (wbs_proven (U := Tw)).2.2.2 (al true) raw
  refine ⟨?_, ?_, fun h => no h.2.1 ({}, {}), fun h => no h.2.2.1 ({}, {})⟩ <;> intro f hf h <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hf <;> rcases hf with rfl | rfl | rfl
  · exact no h.1 3 ({}, {})
  · exact no h.1 3 ({}, {})
  · exact no h.1 3 ({}, {})
  · exact (bad P, .ok [1], ({}, {})) (h.2.2.2 _ _)
  · exact (bad P, .ok [1], ({}, {})) (h.2.2.2 _ _)
  · exact (bad P, .ok [1], ({}, {})) (h.2.2.2 _ _)

/-! ### `open` and `main` -/

def tx : TextW Tw Nat := { encoding := fun e => tk [] "encoding" (e.getD [0]) (e.getD [117]), wrap := fun _ e r n => tk [] "wrap" (e ++ r.getD [1] ++ n.getD [2]) 30 }
abbrev Op := Src × T × Int × Option T × Option T × Option T
/-- `open`: the level is not used; an encoding in binary mode passes; the encoding is not asked for; text without a wrapper; errors are not passed on; a file is taken for a name. -/
theorem open_wrong : ¬Only (OpenSteps gw tx) (fun (a : Op) => gzOpen gw tx a.1 a.2.1 6 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2) ∧ ¬Only (OpenSteps gw tx) (fun (a : Op) => gzOpen gw tx a.1 a.2.1 a.2.2.1 (if 116 ∈ a.2.1 then a.2.2.2.1 else none) a.2.2.2.2.1 a.2.2.2.2.2) ∧
    ¬Only (OpenSteps gw tx) (fun (a : Op) => gzOpen gw { tx with encoding := fun e => pure (e.getD [117]) } a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2) ∧ ¬Only (OpenSteps gw tx) (fun (a : Op) => gzOpen gw tx a.1 (a.2.1.filter (· ≠ 116)) a.2.2.1 none none none) ∧
    ¬Only (OpenSteps gw tx) (fun (a : Op) => gzOpen gw tx a.1 a.2.1 a.2.2.1 a.2.2.2.1 (if 116 ∈ a.2.1 then none else a.2.2.2.2.1) a.2.2.2.2.2) ∧ ¬Only (OpenSteps gw tx) (fun (a : Op) => gzOpen gw tx (match a.1 with | .file f => .name (.obj f) | x => x) a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2) :=
  let n : Src := .name (.str [97])
  ⟨bad open_only gw tx, (n, wb, 9, none, none, none), {}, bad open_only gw tx, (n, wb, 9, some [98], none, none), {}, bad open_only gw tx, (n, cs "rt", 9, none, none, none), {}, bad open_only gw tx, (n, cs "rt", 9, none, none, none), {},
    bad open_only gw tx, (n, cs "rt", 9, none, some [99], none), {}, bad open_only gw tx, (.file 3, rb, 9, none, none, none), {}⟩
def mw (g : Given) : MW Tw := { parse := fun d l => tk [] "parse" (d ++ l.flatMap fun o => o.names.flatten ++ o.help ++ o.default.flatten) g, read := fun f n => tick [] "fread" [f] fun s => (s.data.take n.toNat, { s with data := s.data.drop n.toNat }) }
def mg : MW Tw := mw { best := true, args := [[45]] }
abbrev Mains (V : MW Tw) (f : M Tw Unit) : Prop := Only (fun (_ : Unit) => MainSteps gw tx V 5) fun _ => f
/-- `main`: `--best` counts as 6; the level is used for files too; the standard output is closed; files stay open; only the first argument; the options without `-d`; a name without `.gz` is decompressed. -/
theorem main_wrong : ¬Mains mg (main gw tx { mg with parse := fun d l => do let g ← mg.parse d l; return { g with best := false } } 5) ∧ ¬Mains (mw { best := true, args := [[97]] }) (main { gw with cobj := fun _ => (gw).cobj 9 } tx (mw { best := true, args := [[97]] }) 5) ∧
    ¬Mains (mw { decompress := true, args := [[45]] }) (do main gw tx (mw { decompress := true, args := [[45]] }) 5; (gw).close 1) ∧ ¬Mains (mw { args := [[97]] }) (main { gw with close := fun _ => pure () } tx (mw { args := [[97]] }) 5) ∧
    ¬Mains (mw { args := [[45], [97]] }) (main gw tx { mw { args := [[45], [97]] } with parse := fun d l => do let g ← (mw { args := [[45], [97]] }).parse d l; return { g with args := g.args.take 1 } } 5) ∧ ¬Mains mg (main gw tx { mg with parse := fun d l => mg.parse d (l.filter fun o => o.names.length = 1) } 5) :=
  ⟨bad main_only gw tx _ 5, (), { data := [1] }, bad main_only gw tx _ 5, (), { data := [1] }, bad main_only gw tx _ 5, (), { data := [1] }, bad main_only gw tx _ 5, (), { data := [1] }, bad main_only gw tx _ 5, (), { data := [1] }, bad main_only gw tx _ 5, (), { data := [1] }⟩
end PyLean.TextLibs.Gz
