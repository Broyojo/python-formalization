import PyLean.TextLibs.Wv.Tape

/-! Functions that the statements about Lib/wave.py refute, over the file of Tape.lean. -/

namespace PyLean.TextLibs.Wv.Tp

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb

/-- `f` is refuted by what it does with `a` in the state `s`. -/
local macro "bad" h:term "," a:term "," s:term : term => `(Only.wrong $h $a $s (by decide +kernel))

def F : Fl St := file false
def os : Item := { e := some (.named "OSError" "x") }
def ve : Item := { e := some (.valueError "x") }
/-- Bytes 0 to 29, the file at 8 -/
def s0 : St := { data := List.range 30, pos := 8 }
/-- The same, and the third step from now is `i` -/
def sI (k : Nat) (i : Item) : St := { s0 with tape := List.replicate k {} ++ [i] }
def c0 : Chunk := { name := cs "data", size := 3, offset := some 8 }
def c1 : Chunk := { name := cs "data", size := 6, offset := none }

/-- Nothing is turned; everything backwards; a last word that is not whole is left as it is. -/
theorem swap_wrong : ¬SwapSpec (fun d _ => .ok d) ∧ ¬SwapSpec (fun d _ => .ok d.reverse) ∧ ¬SwapSpec (fun d w => if d.length % w = 0 then byteswap d w else .ok d) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := (h 2).1 (by decide) [[1, 2]] (by decide); revert this; decide
  · have := (h 2).1 (by decide) [[1, 2], [3, 4]] (by decide); revert this; decide
  · have := (h 2).2.1 [1, 2, 3] (by decide) (by decide); revert this; decide
/-- The size always lowest byte first; the 8 bytes of the header not taken off; OSError of `tell` goes out; a short name taken. -/
theorem chunkInit_wrong : ¬Only (ChunkInitSteps F.toIn) (fun a => chunkInit F.toIn a.align false a.inclheader) ∧ ¬Only (ChunkInitSteps F.toIn) (fun a => chunkInit F.toIn a.align a.bigendian false) ∧
    ¬Only (ChunkInitSteps F.toIn) (fun a => do let c ← chunkInit F.toIn a.align a.bigendian a.inclheader; let _ ← F.tell; return c) ∧
    ¬Only (ChunkInitSteps F.toIn) (fun a => do let c ← chunkInit F.toIn a.align a.bigendian a.inclheader; return { c with align := true }) :=
  ⟨bad chunkInit_only F.toIn, {}, s0, bad chunkInit_only F.toIn, { inclheader := true }, s0, bad chunkInit_only F.toIn, {}, { s0 with kind := 0 }, bad chunkInit_only F.toIn, { align := false }, s0⟩
theorem chunkName_wrong : ¬Only (NameSteps (U := St)) (fun _ => return []) := bad chunkName_only, (), (c0, s0)
/-- `whence` is not looked at; a place after the end is taken; the file goes from where it is; a closed chunk is taken. -/
theorem chunkSeek_wrong : ¬Only (SeekSteps F.toIn) (fun a => chunkSeek F.toIn a.1 0) ∧ ¬Only (SeekSteps F.toIn) (fun a => if a.1 > 3 then low (F.seek (some (8 + a.1)) 0) else chunkSeek F.toIn a.1 a.2) ∧
    ¬Only (SeekSteps F.toIn) (fun a => do chunkSeek F.toIn a.1 a.2; low (F.seek (some 0) 1)) ∧ ¬Only (SeekSteps F.toIn) (fun a => do set_ fun c => { c with closed := false }; chunkSeek F.toIn a.1 a.2) :=
  ⟨bad chunkSeek_only F.toIn, (-1, 2), (c0, s0), bad chunkSeek_only F.toIn, (4, 0), (c0, s0), bad chunkSeek_only F.toIn, (1, 0), (c0, s0), bad chunkSeek_only F.toIn, (1, 0), ({ c0 with closed := true }, s0)⟩
/-- A closed chunk is taken; the place in the file; 0. -/
theorem chunkTell_wrong : ¬Only (TellSteps (U := St)) (fun _ => do return (← self_).sizeRead) ∧ ¬Only (TellSteps (U := St)) (fun _ => low F.tell) ∧ ¬Only (TellSteps (U := St)) (fun _ => return 0) :=
  ⟨bad chunkTell_only, (), ({ c0 with closed := true }, s0), bad chunkTell_only, (), (c0, s0), bad chunkTell_only, (), ({ c0 with sizeRead := 1 }, s0)⟩
/-- Beyond the end of the chunk; no byte more after an odd size; that byte is in the outcome; what was asked for is counted and not what came. -/
theorem chunkRead_wrong : ¬Only (ReadSteps F.toIn) (fun n => low (F.read n)) ∧ ¬Only (ReadSteps F.toIn) (fun n => do set_ fun c => { c with align := false }; let d ← chunkRead F.toIn n; set_ fun c => { c with align := true }; return d) ∧
    ¬Only (ReadSteps F.toIn) (fun n => do let d ← chunkRead F.toIn n; return d ++ [11]) ∧ ¬Only (ReadSteps F.toIn) (fun n => do let d ← chunkRead F.toIn n; set_ fun c => { c with sizeRead := 3 }; return d) :=
  ⟨bad chunkRead_only F.toIn, 9, (c0, s0), bad chunkRead_only F.toIn, 3, (c0, s0), bad chunkRead_only F.toIn, 3, (c0, s0), bad chunkRead_only F.toIn, 2, (c0, sI 0 { cut := some 1 })⟩
/-- Without the padding; OSError goes out; the file is not moved. -/
theorem chunkSkip_wrong : ¬Only (SkipSteps F.toIn 9) (fun _ => do set_ fun c => { c with align := false }; chunkSkip F.toIn 9; set_ fun c => { c with align := true }) ∧
    ¬Only (SkipSteps F.toIn 9) (fun _ => do chunkSkip F.toIn 9; chunkSkip F.toIn 9) ∧ ¬Only (SkipSteps F.toIn 9) (fun _ => set_ fun c => { c with sizeRead := 4 }) ∧ ¬Only (SkipSteps F.toIn 9) (fun _ => skipLoop F.toIn 9) :=
  ⟨bad chunkSkip_only F.toIn 9, (), (c0, s0), bad chunkSkip_only F.toIn 9, (), (c0, s0), bad chunkSkip_only F.toIn 9, (), (c0, s0), bad chunkSkip_only F.toIn 9, (), (c0, s0)⟩
/-- Nothing is skipped; it stays open after an exception; a closed chunk is refused. -/
theorem chunkClose_wrong : ¬Only (CloseSteps F.toIn 9) (fun _ => set_ fun c => { c with closed := true }) ∧ ¬Only (CloseSteps F.toIn 9) (fun _ => do chunkSkip F.toIn 9; set_ fun c => { c with closed := true }) ∧
    ¬Only (CloseSteps F.toIn 9) (fun _ => do chunkSkip F.toIn 9; chunkClose F.toIn 9) :=
  ⟨bad chunkClose_only F.toIn 9, (), (c0, s0), bad chunkClose_only F.toIn 9, (), (c0, sI 0 ve), bad chunkClose_only F.toIn 9, (), ({ c0 with closed := true }, s0)⟩

/-! ### Reading -/

def fmtB : B := [1, 0, 2, 0, 64, 31, 0, 0, 0, 125, 0, 0, 4, 0, 16, 0]
def sF (b : B) : St := { data := b }
/-- `format` is not looked at; 0 channels are taken; the bits of a sample are the bytes; the rest of an extensible format is not read. -/
theorem readFmt_wrong : ¬Only (FmtSteps F.toIn) (fun _ => do let d ← F.read 14; let w ← F.read 2; readFmt.rest d w) ∧ ¬Only (FmtSteps F.toIn) (fun _ => tryX (readFmt F.toIn) fun _ => some (pure ⟨1, 0, 8000, 2⟩)) ∧
    ¬Only (FmtSteps F.toIn) (fun _ => do let f ← readFmt F.toIn; return { f with width := 16 }) ∧ ¬Only (FmtSteps F.toIn) (fun _ => do let f ← readFmt F.toIn; return { f with nch := f.rate, rate := f.nch }) :=
  ⟨bad readFmt_only F.toIn, (), sF (2 :: fmtB.drop 1), bad readFmt_only F.toIn, (), sF ([1, 0, 0, 0] ++ fmtB.drop 4), bad readFmt_only F.toIn, (), sF fmtB, bad readFmt_only F.toIn, (), sF fmtB⟩
/-- A file with 16-bit stereo and the audio 1 to 8, with a chunk of 1 byte and its padding before that -/
def wavF : B := cs "RIFF" ++ le 4 54 ++ cs "WAVE" ++ cs "fmt " ++ le 4 16 ++ fmtB ++ cs "junk" ++ le 4 1 ++ [7, 0] ++ cs "data" ++ le 4 8 ++ [1, 2, 3, 4, 5, 6, 7, 8]
def noFmt : B := cs "RIFF" ++ le 4 20 ++ cs "WAVE" ++ cs "data" ++ le 4 8 ++ [1, 2, 3, 4, 5, 6, 7, 8]
/-- The number of bytes in the place of the frames; another first chunk is taken; a file without a format is taken as something; the end of a file is an Error. -/
theorem readInit_wrong : ¬Only (InitSteps 20 F.toIn) (fun _ => do let r ← readInit 20 F.toIn; return { r with nframes := r.data.size }) ∧
    ¬Only (InitSteps 20 F.toIn) (fun _ => tryX (readInit 20 F.toIn) fun _ => some (raise eof)) ∧ ¬Only (InitSteps 20 F.toIn) (fun _ => tryX (readInit 20 F.toIn) fun _ => some (raise (werr "data chunk before fmt chunk"))) ∧
    ¬Only (InitSteps 20 F.toIn) (fun _ => do let r ← readInit 20 F.toIn; return { r with seekNeeded := true }) :=
  ⟨bad readInit_only 20 F.toIn, (), sF wavF, bad readInit_only 20 F.toIn, (), sF noFmt, bad readInit_only 20 F.toIn, (), sF [], bad readInit_only 20 F.toIn, (), sF wavF⟩
/-- The file is not opened; it does not belong to the object; it stays open after an exception. -/
theorem readNew_wrong : ¬Only (NewSteps 20 F) (fun _ => readNew 20 F false) ∧ ¬Only (NewSteps 20 F) (fun p => do let r ← readNew 20 F p; return { r with opened := false }) ∧
    ¬Only (NewSteps 20 F) (fun p => do (if p = true then F.openF "rb" else pure ()); let r ← readInit 20 F.toIn; return { r with opened := p }) :=
  ⟨bad readNew_only 20 F, true, sF wavF, bad readNew_only 20 F, true, sF wavF, bad readNew_only 20 F, true, sF []⟩
def r0 : Rd := { opened := true, riff := { name := cs "RIFF", size := 22, sizeRead := 0, offset := some 8 }, data := { name := cs "data", size := 8, sizeRead := 4, offset := some 2 }, fmt := ⟨1, 2, 8000, 2⟩, nframes := 2, soundpos := 1 }
/-- The file is not closed; any file is closed; it is closed before it is forgotten, so that it is closed again after an exception. -/
theorem readClose_wrong : ¬Only (RCloseSteps F) (fun _ => set_ fun r => { r with gone := true, opened := false }) ∧ ¬Only (RCloseSteps F) (fun _ => do set_ (fun r => { r with gone := true, opened := false }); low F.close) ∧
    ¬Only (RCloseSteps F) (fun _ => do low F.close; set_ fun r => { r with gone := true, opened := false }) :=
  ⟨bad readClose_only F, (), (r0, s0), bad readClose_only F, (), ({ r0 with opened := false }, s0), bad readClose_only F, (), (r0, sI 0 ve)⟩
/-- `_file` is not looked at; the frames that are left; the place before the next read; the bytes of a frame; the average. -/
theorem gives_wrong : ¬Only (Gives (U := St) fun r => if r.gone = true then none else some r.riff) (fun _ => do return some (← self_).riff) ∧ ¬Only (Gives (U := St) id) (fun _ => do return { ← self_ with gone := false }) ∧
    ¬Only (Gives (U := St) Rd.soundpos) (fun _ => return 0) ∧ ¬Only (Gives (U := St) fun r => (r.fmt.nch : Int)) (fun _ => return 1) ∧ ¬Only (Gives (U := St) Rd.nframes) (fun _ => do let r ← self_; return r.nframes - r.soundpos) ∧
    ¬Only (Gives (U := St) fun r => (r.fmt.width : Int)) (fun _ => do let r ← self_; return r.framesize) ∧ ¬Only (Gives (U := St) fun r => (r.fmt.rate : Int)) (fun _ => return 44100) ∧
    ¬Only (Gives (U := St) fun r => (r.fmt.format : Int)) (fun _ => return 3) ∧ ¬Only (Gives (U := St) fun _ => cs "NONE") (fun _ => return cs "None") ∧ ¬Only (Gives (U := St) fun _ => cs "not compressed") (fun _ => return cs "NONE") :=
  have h := givesOne St
  ⟨bad h.2.1, (), ({ r0 with gone := true }, s0), bad h.1, (), ({ r0 with gone := true }, s0), bad h.2.2.1, (), (r0, s0), bad h.2.2.2.1, (), (r0, s0), bad h.2.2.2.2.1, (), (r0, s0), bad h.2.2.2.2.2.1, (), (r0, s0),
    bad h.2.2.2.2.2.2.1, (), (r0, s0), bad h.2.2.2.2.2.2.2.1, (), (r0, s0), bad h.2.2.2.2.2.2.2.2.1, (), (r0, s0), bad h.2.2.2.2.2.2.2.2.2.1, (), (r0, s0)⟩
/-- Width and channels exchanged; the frames that are left; the two texts exchanged. -/
theorem getparams_wrong : let ok := Gives (U := St) fun r => (⟨r.fmt.nch, r.fmt.width, r.fmt.rate, r.nframes, cs "NONE", cs "not compressed"⟩ : Params)
    ¬Only ok (fun _ => do let p ← getparams; return { p with nch := p.width + 1 }) ∧ ¬Only ok (fun _ => do let p ← getparams; return { p with nframes := p.nframes - 1 }) ∧
    ¬Only ok (fun _ => do let p ← getparams; return { p with comptype := p.compname, compname := p.comptype }) :=
  have h := (givesOne St).2.2.2.2.2.2.2.2.2.2
  ⟨bad h, (), (r0, s0), bad h, (), (r0, s0), bad h, (), (r0, s0)⟩
/-- The position stays; the file is not told to seek; the file seeks at once. -/
theorem rewind_wrong : ¬Only (RewindSteps (U := St)) (fun _ => set_ fun r => { r with seekNeeded := true }) ∧ ¬Only (RewindSteps (U := St)) (fun _ => set_ fun r => { r with soundpos := 0 }) ∧
    ¬Only (RewindSteps (U := St)) (fun _ => do low (F.seek (some 0) 0); rewind) := ⟨bad rewind_only, (), (r0, s0), bad rewind_only, (), (r0, s0), bad rewind_only, (), (r0, s0)⟩
/-- The end is refused; everything is taken; a negative one counts from the end. -/
theorem setpos_wrong : ¬Only (SetposSteps (U := St)) (fun p => do let r ← self_; if p = r.nframes then raise (werr "position not in range") else setpos p) ∧
    ¬Only (SetposSteps (U := St)) (fun p => set_ fun r => { r with soundpos := p, seekNeeded := true }) ∧ ¬Only (SetposSteps (U := St)) (fun p => do let r ← self_; setpos (if p < 0 then p + r.nframes else p)) :=
  ⟨bad setpos_only, 2, (r0, s0), bad setpos_only, 3, (r0, s0), bad setpos_only, -1, (r0, s0)⟩
/-- Bytes in the place of frames; no seek after `setpos`; the position does not go on; no turning on a big-endian machine. -/
theorem readframes_wrong : ¬Only (FramesSteps false F.toIn) (fun n => do let r ← self_; if r.framesize = 4 then onData (chunkRead (Chunk.asIn F.toIn) n) else return []) ∧
    ¬Only (FramesSteps false F.toIn) (fun n => do set_ (fun r => { r with seekNeeded := false }); readframes false F.toIn n) ∧
    ¬Only (FramesSteps false F.toIn) (fun n => do let r ← self_; let d ← readframes false F.toIn n; set_ (fun x => { x with soundpos := r.soundpos }); return d) ∧ ¬Only (FramesSteps true F.toIn) (readframes false F.toIn) :=
  ⟨bad readframes_only false F.toIn, 1, (r0, s0), bad readframes_only false F.toIn, 1, ({ r0 with seekNeeded := true }, s0), bad readframes_only false F.toIn, 1, (r0, s0), bad readframes_only true F.toIn, 1, (r0, s0)⟩

/-! ### Writing -/

def w0 : Wr := { nch := 2, width := 2, rate := 8000, comptype := some (cs "NONE"), compname := some (cs "x") }
/-- The same after 4 bytes, with a header that says 8 -/
def w1 : Wr := { w0 with header := true, dataW := 4, dataL := 8, nframes := 2, written := 1, formPos := some 4, dataPos := some 20 }
/-- Everything is taken, or stored, or refused; or it is taken after the start. -/
theorem setnchannels_wrong : ¬Only (Setter (U := St) ChannelsRule) (fun n => unlessStarted fun _ => set_ fun w => { w with nch := n }) ∧ ¬Only (Setter (U := St) ChannelsRule) (fun n => if n < 1 then raise (werr "bad # of channels") else set_ fun w => { w with nch := n }) ∧
    ¬Only (Setter (U := St) ChannelsRule) (fun n => unlessStarted fun _ => if n > 2 then raise (werr "bad # of channels") else setnchannels n) :=
  ⟨bad setnchannels_only, 0, (w0, s0), bad setnchannels_only, 1, (w1, s0), bad setnchannels_only, 3, (w0, s0)⟩
theorem setsampwidth_wrong : ¬Only (Setter (U := St) WidthRule) (fun n => do let f := (← self_).format; set_ (fun w => { w with format := 1 }); setsampwidth n; set_ fun w => { w with format := f }) ∧
    ¬Only (Setter (U := St) WidthRule) (fun n => unlessStarted fun _ => set_ fun w => { w with width := n }) ∧ ¬Only (Setter (U := St) WidthRule) (fun n => do set_ (fun w => { w with dataW := 0 }); setsampwidth n) :=
  ⟨bad setsampwidth_only, 2, ({ w0 with format := 3 }, s0), bad setsampwidth_only, 5, (w0, s0), bad setsampwidth_only, 1, (w1, s0)⟩
theorem setframerate_wrong : ¬Only (Setter (U := St) RateRule) (fun n => unlessStarted fun _ => do let n ← lift n; set_ fun w => { w with rate := n }) ∧ ¬Only (Setter (U := St) RateRule) (fun n => do let n ← lift n; setframerate (.ok n)) ∧
    ¬Only (Setter (U := St) RateRule) (fun n => unlessStarted fun _ => tryX (setframerate n) fun _ => some (raise (werr "bad frame rate"))) :=
  ⟨bad setframerate_only, (.ok 0), (w0, s0), bad setframerate_only, (.error (.valueError "x")), (w1, s0), bad setframerate_only, (.error (.valueError "x")), (w0, s0)⟩
theorem setnframes_wrong : ¬Only (Setter (U := St) NframesRule) (fun n => set_ fun w => { w with nframes := n }) ∧ ¬Only (Setter (U := St) NframesRule) (fun n => unlessStarted fun _ => if n < 0 then raise (werr "bad") else setnframes n) ∧
    ¬Only (Setter (U := St) NframesRule) (fun n => unlessStarted fun _ => set_ fun w => { w with written := n }) :=
  ⟨bad setnframes_only, 1, (w1, s0), bad setnframes_only, -1, (w0, s0), bad setnframes_only, 1, (w0, s0)⟩
theorem setcomptype_wrong : ¬Only (Setter (U := St) ComptypeRule) (fun a => setcomptype (cs "NONE") a.2) ∧ ¬Only (Setter (U := St) ComptypeRule) (fun a => setcomptype a.1 (cs "not compressed")) ∧
    ¬Only (Setter (U := St) ComptypeRule) (fun a => do set_ (fun w => { w with dataW := 0 }); setcomptype a.1 a.2) :=
  ⟨bad setcomptype_only, (cs "x", cs "x"), (w0, s0), bad setcomptype_only, (cs "NONE", cs "y"), (w0, s0), bad setcomptype_only, (cs "NONE", cs "x"), (w1, s0)⟩
theorem setformat_wrong : ¬Only (Setter (U := St) FormatRule) (fun f => unlessStarted fun _ => set_ fun w => { w with format := f }) ∧ ¬Only (Setter (U := St) FormatRule) (fun f => unlessStarted fun _ => if f = 3 then set_ fun w => { w with format := f } else setformat f) ∧
    ¬Only (Setter (U := St) FormatRule) (fun f => do set_ (fun w => { w with dataW := 0 }); setformat f) :=
  ⟨bad setformat_only, 65534, (w0, s0), bad setformat_only, 3, (w0, s0), bad setformat_only, 1, (w1, s0)⟩
/-- All or nothing; the width before the format; the format of six items stays as it was. -/
theorem setparams_wrong : ¬Only (Setter (U := St) ParamsRule) (fun a => fun s => match setparams a s with | (.error e, _) => (.error e, s) | r => r) ∧
    ¬Only (Setter (U := St) ParamsRule) (fun a => match a with | .seven p f => do setnchannels p.nch; set_ (fun w => { w with width := 0 }); setparams (.seven p f) | a => setparams a) ∧
    ¬Only (Setter (U := St) ParamsRule) (fun a => do let f := (← self_).format; setparams a; set_ fun w => { w with format := f }) :=
  ⟨bad setparams_only, (.six ⟨3, 9, 1, 0, [], []⟩), (w0, s0), bad setparams_only, (.seven ⟨1, 4, 1, 0, cs "NONE", []⟩ 3), (w0, s0), bad setparams_only, (.six ⟨3, 1, 1, 0, cs "NONE", []⟩), ({ w0 with format := 3 }, s0)⟩
/-- 0 is given; another text; the attribute is changed. For all three attributes. -/
theorem getSet_wrong : ∀ p ∈ [(Wr.nch, "number of channels not set"), (Wr.width, "sample width not set"), (Wr.rate, "frame rate not set")],
    ¬Only (Needs (U := St) p.1 p.2) (fun _ => do return p.1 (← self_)) ∧ ¬Only (Needs (U := St) p.1 p.2) (fun _ => getSet p.1 "") ∧ ¬Only (Needs (U := St) p.1 p.2) (fun _ => raise (werr p.2)) := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> exact ⟨bad getSet_only _ _, (), ({}, s0), bad getSet_only _ _, (), ({}, s0), bad getSet_only _ _, (), (w0, s0)⟩
/-- A text also before `setcomptype`; AttributeError always; the other attribute. -/
theorem has_wrong : ¬Only (Has (U := St) Wr.comptype "_comptype") (fun _ => do return ((← self_).comptype).getD (cs "NONE")) ∧ ¬Only (Has (U := St) Wr.comptype "_comptype") (fun _ => raise (noAttr "_comptype")) ∧
    ¬Only (Has (U := St) Wr.comptype "_comptype") (fun _ => wGetcompname) ∧ ¬Only (Has (U := St) Wr.compname "_compname") (fun _ => do return ((← self_).compname).getD (cs "NONE")) ∧
    ¬Only (Has (U := St) Wr.compname "_compname") (fun _ => raise (noAttr "_compname")) ∧ ¬Only (Has (U := St) Wr.compname "_compname") (fun _ => wGetcomptype) :=
  ⟨bad wGetcomptype_only, (), ({}, s0), bad wGetcomptype_only, (), (w0, s0), bad wGetcomptype_only, (), (w0, s0), bad wGetcompname_only, (), ({}, s0), bad wGetcompname_only, (), (w0, s0), bad wGetcompname_only, (), (w0, s0)⟩
/-- Unset ones are given as 0; the frames that are written; the compression is asked for first. -/
theorem wGetparams_wrong : ¬Only (WParamsSteps (U := St)) (fun _ => do let w ← self_; return ⟨w.nch, w.width, w.rate, w.nframes, w.comptype.getD [], w.compname.getD []⟩) ∧
    ¬Only (WParamsSteps (U := St)) (fun _ => do let p ← wGetparams; return { p with nframes := (← self_).written }) ∧ ¬Only (WParamsSteps (U := St)) (fun _ => do let _ ← wGetcomptype; wGetparams) :=
  ⟨bad wGetparams_only, (), ({}, s0), bad wGetparams_only, (), (w1, s0), bad wGetparams_only, (), ({}, s0)⟩
/-- The number of `setnframes`; PCM; False. -/
theorem wGives_wrong : ¬Only (WGives (U := St) id) (fun _ => return {}) ∧ ¬Only (WGives (U := St) Wr.written) (fun _ => do return (← self_).nframes) ∧ ¬Only (WGives (U := St) Wr.format) (fun _ => return 1) ∧
    ¬Only (WGives (U := St) fun w => decide (w.format = 3)) (fun _ => return false) ∧ ¬Only (WGives (U := St) fun w => decide (w.format = 3)) (fun _ => return true) ∧ ¬Only (WGives (U := St) fun w => decide (w.format = 3)) (fun _ => do return decide ((← self_).format ≠ 1)) :=
  have h := wGivesOne St
  ⟨bad h.1, (), (w0, s0), bad h.2.1, (), (w1, s0), bad h.2.2.1, (), ({ w0 with format := 3 }, s0), bad h.2.2.2.2, (), ({ w0 with format := 3 }, s0), bad h.2.2.2.2, (), (w0, s0), bad h.2.2.2.2, (), ({ w0 with format := 2 }, s0)⟩
/-- Only the file; the compression too; the number of frames stays. -/
theorem writeInit_wrong : ¬Only (WInitSteps (U := St)) (fun _ => set_ fun w => { w with gone := false }) ∧ ¬Only (WInitSteps (U := St)) (fun _ => set_ fun w => { opened := w.opened }) ∧
    ¬Only (WInitSteps (U := St)) (fun _ => do let w ← self_; writeInit; set_ fun x => { x with nframes := w.nframes }) :=
  ⟨bad writeInit_only, (), (w1, s0), bad writeInit_only, (), (w1, s0), bad writeInit_only, (), (w1, s0)⟩
/-- Another mode; the file does not belong to the object; an open file is taken as its own. -/
theorem writeNew_wrong : ¬Only (WNewSteps F) (fun p => do (if p = true then F.openF "rb" else pure ()); return { opened := p }) ∧ ¬Only (WNewSteps F) (fun p => do let _ ← writeNew F p; return {}) ∧
    ¬Only (WNewSteps F) (fun p => do let _ ← writeNew F p; return { opened := true }) := ⟨bad writeNew_only F, true, s0, bad writeNew_only F, true, s0, bad writeNew_only F, false, s0⟩
/-- `f.mode` is not looked at; 'w' is not known; every other mode is for reading. -/
theorem waveOpen_wrong : ¬Only (OpenSteps 20 F) (fun a => waveOpen 20 F a.1 (some (a.2.getD (some (cs "rb"))))) ∧ ¬Only (OpenSteps 20 F) (fun a => waveOpen 20 F a.1 (if a.2 = some (some (cs "w")) then some none else a.2)) ∧
    ¬Only (OpenSteps 20 F) (fun a => waveOpen 20 F a.1 (if a.2 = some none then some (some (cs "r")) else a.2)) :=
  ⟨bad waveOpen_only 20 F, (false, none), { s0 with mode := some (cs "wb") }, bad waveOpen_only 20 F, (false, some (some (cs "w"))), s0, bad waveOpen_only 20 F, (false, some none), s0⟩
/-- Only RIFF; four bytes too many; the first place is not kept; no `fact` for floats. -/
theorem writeHeader_wrong : ¬Only (HeaderSteps F) (fun _ => do put F (cs "RIFF"); set_ fun w => { w with header := true }) ∧ ¬Only (HeaderSteps F) (fun n => writeHeader F (n + 4)) ∧
    ¬Only (HeaderSteps F) (fun n => do writeHeader F n; set_ fun w => { w with formPos := none }) ∧
    ¬Only (HeaderSteps F) (fun n => do let f := (← self_).format; set_ (fun w => { w with format := 1 }); writeHeader F n; set_ fun w => { w with format := f }) :=
  ⟨bad writeHeader_only F, 4, (w0, s0), bad writeHeader_only F, 4, (w0, s0), bad writeHeader_only F, 4, (w0, s0), bad writeHeader_only F, 4, ({ w0 with format := 3 }, s0)⟩
/-- A second header; no check; the channels checked last. -/
theorem ensureHeader_wrong : ¬Only (EnsureSteps F) (fun n => writeHeader F n) ∧ ¬Only (EnsureSteps F) (fun n => do if (← self_).header = false then writeHeader F n) ∧
    ¬Only (EnsureSteps F) (fun n => do if (← self_).rate = 0 then raise (werr "sampling rate not specified") else ensureHeader F n) :=
  ⟨bad ensureHeader_only F, 4, (w1, s0), bad ensureHeader_only F, 4, ({}, s0), bad ensureHeader_only F, 4, ({}, s0)⟩
/-- Only the size of the audio; the file is left where it is; the header is written again; the number of frames in `fact` stays. -/
theorem patchHeader_wrong : ¬Only (PatchSteps F) (fun _ => do let c ← low F.tell; low (F.seek (some 20) 0); putF F [.L 4]; low (F.seek (some c) 0); set_ fun w => { w with dataL := 4 }) ∧ ¬Only (PatchSteps F) (fun _ => do patchHeader F; low (F.seek (some 0) 2)) ∧
    ¬Only (PatchSteps F) (fun _ => set_ fun w => { w with dataL := w.dataW }) ∧ ¬Only (PatchSteps F) (fun _ => do let p := (← self_).factPos; set_ (fun w => { w with factPos := none }); patchHeader F; set_ fun w => { w with factPos := p }) :=
  ⟨bad patchHeader_only F, (), (w1, s0), bad patchHeader_only F, (), (w1, s0), bad patchHeader_only F, (), (w1, s0), bad patchHeader_only F, (), ({ w1 with factPos := some 12, format := 3 }, s0)⟩
/-- The header is corrected; the header is for no audio; the bytes that the file took are counted; the bytes are not turned on a big-endian machine. -/
theorem writeRaw_wrong : ¬Only (RawSteps false F) (fun d => writeframes false F d) ∧ ¬Only (RawSteps false F) (fun d => do ensureHeader F 0; writeRaw false F d) ∧
    ¬Only (RawSteps false F) (fun d => do let b ← low d.get; let n ← low (F.write b); set_ fun w => { w with dataW := w.dataW + n, written := w.written + n / 4 }) ∧ ¬Only (RawSteps true F) (writeRaw false F) :=
  ⟨bad writeRaw_only false F, (.bytes [1, 2, 3, 4, 5, 6, 7, 8]), (w1, s0), bad writeRaw_only false F, (.bytes [1, 2, 3, 4]), (w0, s0), bad writeRaw_only false F, (.bytes [1, 2, 3, 4]), (w1, sI 0 { cut := some 3 }), bad writeRaw_only true F, (.bytes [1, 2, 3, 4]), (w1, s0)⟩
theorem writeframes_wrong : ¬Only (FramesWSteps false F) (writeRaw false F) ∧ ¬Only (FramesWSteps false F) (fun d => do patchHeader F; writeRaw false F d) ∧ ¬Only (FramesWSteps false F) (fun d => do writeframes false F d; low F.flush) :=
  ⟨bad writeframes_only false F, (.bytes [1, 2, 3, 4, 5, 6, 7, 8]), (w1, s0), bad writeframes_only false F, (.bytes [1, 2, 3, 4, 5, 6, 7, 8]), (w1, s0), bad writeframes_only false F, (.bytes [1, 2, 3, 4]), (w1, s0)⟩
/-- `flush` left out; no padding; an open file is closed too; the file stays after an exception. -/
theorem writeClose_wrong : ¬Only (WCloseSteps F) (fun _ => do ensureHeader F 0; patchHeader F; set_ fun w => { w with gone := true }) ∧
    ¬Only (WCloseSteps F) (fun _ => do let d := (← self_).dataW; set_ (fun w => { w with dataW := d - d % 2 }); writeClose F; set_ fun w => { w with dataW := d }) ∧
    ¬Only (WCloseSteps F) (fun _ => do set_ (fun w => { w with opened := true }); writeClose F) ∧ ¬Only (WCloseSteps F) (fun _ => do closeBody F; writeClose F) :=
  ⟨bad writeClose_only F, (), (w1, s0), bad writeClose_only F, (), ({ w1 with dataW := 5 }, s0), bad writeClose_only F, (), (w1, s0), bad writeClose_only F, (), (w1, sI 0 ve)⟩
end PyLean.TextLibs.Wv.Tp
