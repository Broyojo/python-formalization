import PyLean.CoreLibs.Lct.Use

/-! Functions that the laws of Lct refuse, each with one change: one call on the table t0 shows another answer than the law leaves. -/

namespace PyLean.CoreLibs.Lct.Wrong

/-- A table of six entries: a place in full, no location, one line on, three lines back without columns, the short form, the same line without columns; the lines are 11, none, 12, 9, 9, 9 when the first is 10. -/
def a0 : List Nat × Ent := ([241, 2, 1, 5, 9], ⟨2, 1, some ⟨1, 4, 8⟩⟩)
def b0 : List Nat × Ent := ([248], ⟨1, 0, none⟩)
def c0 : List Nat × Ent := ([216, 3, 7], ⟨1, 1, some ⟨0, 3, 7⟩⟩)
def d0 : List Nat × Ent := ([234, 7], ⟨3, -3, some ⟨0, -1, -1⟩⟩)
def e0 : List Nat × Ent := ([144, 53], ⟨1, 0, some ⟨0, 19, 24⟩⟩)
def f0 : List Nat × Ent := ([232, 0], ⟨1, 0, some ⟨0, -1, -1⟩⟩)
def t0 : Table := [a0, b0, c0, d0, e0, f0]
/-- Behind and before the table each byte is 255. -/
def memOf (l : List Nat) : Mem := fun i => if 0 ≤ i then l.getD i.toNat 255 else 255
def m0 : Mem := memOf (bytes t0)
def n0 : Int := size t0
def k0 : Code := { mem := m0, length := 15, first := 10, nbytes := 18 }
theorem L0 : Laid m0 40 10 t0 := ⟨by unfold Good; decide +kernel, by unfold Holds; decide +kernel, by unfold I32; decide, by decide⟩
theorem K0 : Has k0 40 t0 := ⟨L0, by decide⟩
/-- 65 and 2 are the number 129, 67 and 1 the number 67. -/
def m1 : Mem := memOf [65, 2, 67, 1]
theorem holds1 : Holds m1 0 [65, 2] := by unfold Holds; decide
theorem holds2 : Holds m1 2 [67, 1] := by unfold Holds; decide
def r1 (lo : Int) : Range := ⟨lo, 4, 0, 0, 5, 5⟩
theorem holdsD : Holds m0 9 d0.1 := by unfold Holds; decide +kernel
/-- The range behind the entries d -/
def r0 (d : Table) : Range := at_ 10 n0 d

/-! ### scan_varint(): one byte; the highest group first; groups of seven bits -/
theorem scanVarint_wrong1 : ¬Law { fns with scanVarint := fun m f p => (m p % 64 : Nat) } := fun q => by refine absurd (q.scanVarint m1 40 0 [65, 2] 129 [] (by decide) holds1 (by decide)) ?_; decide +kernel
theorem scanVarint_wrong2 : ¬Law { fns with scanVarint := fun m f p => ((m p % 64) * 64 + m (p + 1) : Nat) } := fun q => by refine absurd (q.scanVarint m1 40 0 [65, 2] 129 [] (by decide) holds1 (by decide)) ?_; decide +kernel
theorem scanVarint_wrong3 : ¬Law { fns with scanVarint := fun m f p => (m p % 64 + 128 * m (p + 1) : Nat) } := fun q => by refine absurd (q.scanVarint m1 40 0 [65, 2] 129 [] (by decide) holds1 (by decide)) ?_; decide +kernel

/-! ### scan_signed_varint(): no sign; the sign is the complement; never negative -/
theorem scanSigned_wrong1 : ¬Law { fns with scanSigned := fun m f p => scanVarint_ m f p } := fun q => by refine absurd (q.scanSigned m1 40 2 [67, 1] 67 [] (by decide) holds2 (by decide)) ?_; decide +kernel
theorem scanSigned_wrong2 : ¬Law { fns with scanSigned := fun m f p => -scanSigned_ m f p - 1 } := fun q => by refine absurd (q.scanSigned m1 40 2 [67, 1] 67 [] (by decide) holds2 (by decide)) ?_; decide +kernel
theorem scanSigned_wrong3 : ¬Law { fns with scanSigned := fun m f p => scanSigned_ m f p |>.natAbs } := fun q => by refine absurd (q.scanSigned m1 40 2 [67, 1] 67 [] (by decide) holds2 (by decide)) ?_; decide +kernel

/-! ### get_line_delta(): no step without columns; the number has no sign; the number begins at the first byte -/
theorem lineDelta_wrong1 : ¬Law { fns with lineDelta := fun m f p => if m p >>> 3 &&& 15 = 13 then 0 else lineDelta_ m f p } := fun q => by refine absurd (q.lineDelta m0 40 9 d0.1 d0.2 (by decide) holdsD (by decide)) ?_; decide +kernel
theorem lineDelta_wrong2 : ¬Law { fns with lineDelta := fun m f p => scanVarint_ m f (p + 1) } := fun q => by refine absurd (q.lineDelta m0 40 9 d0.1 d0.2 (by decide) holdsD (by decide)) ?_; decide +kernel
theorem lineDelta_wrong3 : ¬Law { fns with lineDelta := fun m f p => scanSigned_ m f p } := fun q => by refine absurd (q.lineDelta m0 40 9 d0.1 d0.2 (by decide) holdsD (by decide)) ?_; decide +kernel

/-! ### remove_column_info(): the table as it is; no location becomes a line; the last entry left out; the steps are lost -/
theorem removeColumns_wrong1 : ¬Law { fns with removeColumns := fun m f n => (List.range n).map fun i : Nat => m i } := fun q => by refine absurd (q.removeColumns m0 40 10 t0 L0) ?_; decide +kernel
theorem removeColumns_wrong2 : ¬Law { fns with removeColumns := fun m f n => removeColumns_ (fun i => if m i = 248 then 232 else m i) f n } := fun q => by refine absurd (q.removeColumns m0 40 10 t0 L0) ?_; decide +kernel
theorem removeColumns_wrong3 : ¬Law { fns with removeColumns := fun m f n => removeColumns_ m f (n - 2) } := fun q => by refine absurd (q.removeColumns m0 40 10 t0 L0) ?_; decide +kernel
theorem removeColumns_wrong4 : ¬Law { fns with removeColumns := fun m f n => (removeColumns_ m f n).map fun b => if b < 128 then 0 else b } := fun q => by refine absurd (q.removeColumns m0 40 10 t0 L0) ?_; decide +kernel

/-! ### _PyLineTable_InitAddressRange(): ar_start is 0; ar_line is the first line; the lines are counted from 0 -/
theorem initRange_wrong1 : ¬Law { fns with initRange := fun n x => { initRange_ n x with start := 0 } } := fun q => by refine absurd (q.initRange 15 10) ?_; decide +kernel
theorem initRange_wrong2 : ¬Law { fns with initRange := fun n x => { initRange_ n x with line := x } } := fun q => by refine absurd (q.initRange 15 10) ?_; decide +kernel
theorem initRange_wrong3 : ¬Law { fns with initRange := fun n x => { initRange_ n x with comp := 0 } } := fun q => by refine absurd (q.initRange 15 10) ?_; decide +kernel

/-! ### is_no_line_marker(): one unit alone; also without columns; never -/
theorem noLine_wrong1 : ¬Law { fns with noLine := fun b => b == 248 } := fun q => by refine absurd (q.noLine 249) ?_; decide +kernel
theorem noLine_wrong2 : ¬Law { fns with noLine := fun b => b >>> 3 == 0x1f || b >>> 3 == 29 } := fun q => by refine absurd (q.noLine 232) ?_; decide +kernel
theorem noLine_wrong3 : ¬Law { fns with noLine := fun b => false } := fun q => by refine absurd (q.noLine 249) ?_; decide +kernel

/-! ### at_end(): only behind the end; one byte before; never -/
theorem atEnd_wrong1 : ¬Law { fns with atEnd := fun r => decide (r.lo > r.limit) } := fun q => by refine absurd (q.atEnd (r1 4)) ?_; decide +kernel
theorem atEnd_wrong2 : ¬Law { fns with atEnd := fun r => decide (r.lo + 1 ≥ r.limit) } := fun q => by refine absurd (q.atEnd (r1 3)) ?_; decide +kernel
theorem atEnd_wrong3 : ¬Law { fns with atEnd := fun r => false } := fun q => by refine absurd (q.atEnd (r1 4)) ?_; decide +kernel

/-! ### next_code_delta(): in units; one unit less; always one unit -/
theorem nextDelta_wrong1 : ¬Law { fns with nextDelta := fun m r => nextDelta_ m r / 2 } := fun q => by refine absurd (q.nextDelta m0 (r0 [a0, b0, c0]) d0.1 d0.2 (by decide) holdsD) ?_; decide +kernel
theorem nextDelta_wrong2 : ¬Law { fns with nextDelta := fun m r => nextDelta_ m r - 2 } := fun q => by refine absurd (q.nextDelta m0 (r0 [a0, b0, c0]) d0.1 d0.2 (by decide) holdsD) ?_; decide +kernel
theorem nextDelta_wrong3 : ¬Law { fns with nextDelta := fun m r => 2 } := fun q => by refine absurd (q.nextDelta m0 (r0 [a0, b0, c0]) d0.1 d0.2 (by decide) holdsD) ?_; decide +kernel

/-! ### previous_code_delta(): two in front of the first entry; the last byte for the first of the entry; in units -/
theorem prevDelta_wrong1 : ¬Law { fns with prevDelta := fun m f r => if r.start = 0 then 2 else prevDelta_ m f r } := fun q => by refine absurd ((q.prevDelta m0 40 (r0 [a0])).1 (by decide)) ?_; decide +kernel
theorem prevDelta_wrong2 : ¬Law { fns with prevDelta := fun m f r => if r.start = 0 then 1 else ((m (r.lo - 1) &&& 7) + 1 : Nat) * 2 } := fun q => by refine absurd ((q.prevDelta m0 40 (r0 [a0, b0, c0, d0])).2 d0.1 d0.2 (by decide) (by decide) holdsD (by decide)) ?_; decide +kernel
theorem prevDelta_wrong3 : ¬Law { fns with prevDelta := fun m f r => if r.start = 0 then 1 else prevDelta_ m f r / 2 } := fun q => by refine absurd ((q.prevDelta m0 40 (r0 [a0, b0, c0, d0])).2 d0.1 d0.2 (by decide) (by decide) holdsD (by decide)) ?_; decide +kernel

/-! ### read_byte(): it does not move; the next byte; the byte before -/
theorem readByte_wrong1 : ¬Law { fns with readByte := fun m r => (m r.lo, r) } := fun q => by refine absurd (q.readByte m1 (r1 1)) ?_; decide +kernel
theorem readByte_wrong2 : ¬Law { fns with readByte := fun m r => (m (r.lo + 1), { r with lo := r.lo + 1 }) } := fun q => by refine absurd (q.readByte m1 (r1 1)) ?_; decide +kernel
theorem readByte_wrong3 : ¬Law { fns with readByte := fun m r => (m (r.lo - 1), { r with lo := r.lo + 1 }) } := fun q => by refine absurd (q.readByte m1 (r1 1)) ?_; decide +kernel

/-! ### read_varint(): one byte; it does not move; the highest group first -/
theorem readVarint_wrong1 : ¬Law { fns with readVarint := fun m f r => (((readByte_ m r).1 % 64 : Nat), (readByte_ m r).2) } := fun q => by refine absurd (q.readVarint m1 40 (r1 0) [65, 2] 129 [] (by decide) holds1 (by decide)) ?_; decide +kernel
theorem readVarint_wrong2 : ¬Law { fns with readVarint := fun m f r => ((readVarint_ m f r).1, r) } := fun q => by refine absurd (q.readVarint m1 40 (r1 0) [65, 2] 129 [] (by decide) holds1 (by decide)) ?_; decide +kernel
theorem readVarint_wrong3 : ¬Law { fns with readVarint := fun m f r => (((m r.lo % 64) * 64 + m (r.lo + 1) : Nat), (readVarint_ m f r).2) } := fun q => by refine absurd (q.readVarint m1 40 (r1 0) [65, 2] 129 [] (by decide) holds1 (by decide)) ?_; decide +kernel

/-! ### read_signed_varint(): no sign; it does not move; never negative -/
theorem readSigned_wrong1 : ¬Law { fns with readSigned := fun m f r => readVarint_ m f r } := fun q => by refine absurd (q.readSigned m1 40 (r1 2) [67, 1] 67 [] (by decide) holds2 (by decide)) ?_; decide +kernel
theorem readSigned_wrong2 : ¬Law { fns with readSigned := fun m f r => ((readSigned_ m f r).1, r) } := fun q => by refine absurd (q.readSigned m1 40 (r1 2) [67, 1] 67 [] (by decide) holds2 (by decide)) ?_; decide +kernel
theorem readSigned_wrong3 : ¬Law { fns with readSigned := fun m f r => ((readSigned_ m f r).1.natAbs, (readSigned_ m f r).2) } := fun q => by refine absurd (q.readSigned m1 40 (r1 2) [67, 1] 67 [] (by decide) holds2 (by decide)) ?_; decide +kernel

/-! ### retreat(): the line of the entry that is left; the step is not taken back; ar_end stays; a line where there is no location -/
theorem retreat_wrong1 : ¬Law { fns with retreat := fun m f r => { retreat_ m f r with line := r.line } } := fun q => by refine absurd ((q.retreat m0 40 10 [a0, b0, c0] d0 [e0, f0] L0).1 (by decide)) ?_; decide +kernel
theorem retreat_wrong2 : ¬Law { fns with retreat := fun m f r => { retreat_ m f r with comp := r.comp } } := fun q => by refine absurd ((q.retreat m0 40 10 [a0, b0, c0] d0 [e0, f0] L0).1 (by decide)) ?_; decide +kernel
theorem retreat_wrong3 : ¬Law { fns with retreat := fun m f r => { retreat_ m f r with fin := r.fin } } := fun q => by refine absurd ((q.retreat m0 40 10 [a0, b0, c0] d0 [e0, f0] L0).1 (by decide)) ?_; decide +kernel
theorem retreat_wrong4 : ¬Law { fns with retreat := fun m f r => { retreat_ m f r with line := (retreat_ m f r).comp } } := fun q => by refine absurd ((q.retreat m0 40 10 [a0, b0] c0 [d0, e0, f0] L0).1 (by decide)) ?_; decide +kernel

/-! ### advance(): the step is lost; one byte on; ar_start stays; a line where there is no location -/
theorem advance_wrong1 : ¬Law { fns with advance := fun m f r => { advance_ m f r with comp := r.comp, line := r.comp } } := fun q => by refine absurd (q.advance m0 40 10 [a0, b0, c0] d0 [e0, f0] L0) ?_; decide +kernel
theorem advance_wrong2 : ¬Law { fns with advance := fun m f r => { advance_ m f r with lo := r.lo + 1 } } := fun q => by refine absurd (q.advance m0 40 10 [a0, b0, c0] d0 [e0, f0] L0) ?_; decide +kernel
theorem advance_wrong3 : ¬Law { fns with advance := fun m f r => { advance_ m f r with start := r.start } } := fun q => by refine absurd (q.advance m0 40 10 [a0, b0, c0] d0 [e0, f0] L0) ?_; decide +kernel
theorem advance_wrong4 : ¬Law { fns with advance := fun m f r => { advance_ m f r with line := (advance_ m f r).comp } } := fun q => by refine absurd (q.advance m0 40 10 [a0] b0 [c0, d0, e0, f0] L0) ?_; decide +kernel

/-! ### advance_with_locations(): the columns begin at 1; the end line is the line; columns 0 for none; the length for the end column in the short form -/
theorem advanceLoc_wrong1 : ¬Law { fns with advanceLoc := fun m f r => ((advanceLoc_ m f r).1, { (advanceLoc_ m f r).2 with column := (advanceLoc_ m f r).2.column + 1 }) } := fun q => by refine absurd (q.advanceLoc m0 40 10 [] a0 [b0, c0, d0, e0, f0] 0 0 L0) ?_; decide +kernel
theorem advanceLoc_wrong2 : ¬Law { fns with advanceLoc := fun m f r => ((advanceLoc_ m f r).1, { (advanceLoc_ m f r).2 with endline := (advanceLoc_ m f r).1.line }) } := fun q => by refine absurd (q.advanceLoc m0 40 10 [] a0 [b0, c0, d0, e0, f0] 0 0 L0) ?_; decide +kernel
theorem advanceLoc_wrong3 : ¬Law { fns with advanceLoc := fun m f r => ((advanceLoc_ m f r).1, { (advanceLoc_ m f r).2 with column := max 0 (advanceLoc_ m f r).2.column }) } := fun q => by refine absurd (q.advanceLoc m0 40 10 [a0, b0, c0] d0 [e0, f0] 0 0 L0) ?_; decide +kernel
theorem advanceLoc_wrong4 : ¬Law { fns with advanceLoc := fun m f r => if m r.lo >>> 3 &&& 15 < 10 then ((advanceLoc_ m f r).1, { (advanceLoc_ m f r).2 with endcolumn := (m (r.lo + 1) &&& 15 : Nat) }) else advanceLoc_ m f r } := fun q => by refine absurd (q.advanceLoc m0 40 10 [a0, b0, c0, d0] e0 [f0] 0 0 L0) ?_; decide +kernel

/-! ### _PyLineTable_PreviousAddressRange(): back before the first entry; never; true in front of the first -/
theorem previous_wrong1 : ¬Law { fns with previous := fun m f r => if r.start < 0 then (false, r) else (true, retreat_ m f r) } := fun q => by refine absurd ((q.previous m0 40 10 [a0] [b0, c0, d0, e0, f0] L0).1 (by decide)) ?_; decide +kernel
theorem previous_wrong2 : ¬Law { fns with previous := fun m f r => (false, r) } := fun q => by refine absurd ((q.previous m0 40 10 [a0, b0] [c0, d0, e0, f0] L0).2 [a0] b0 (by decide) rfl) ?_; decide +kernel
theorem previous_wrong3 : ¬Law { fns with previous := fun m f r => (true, (previous_ m f r).2) } := fun q => by refine absurd ((q.previous m0 40 10 [a0] [b0, c0, d0, e0, f0] L0).1 (by decide)) ?_; decide +kernel

/-! ### _PyLineTable_NextAddressRange(): true at the end; back to the start at the end; no location is passed over -/
theorem next_wrong1 : ¬Law { fns with next := fun m f r => (true, (next_ m f r).2) } := fun q => by refine absurd ((q.next m0 40 10 t0 [] L0).1 rfl) ?_; decide +kernel
theorem next_wrong2 : ¬Law { fns with next := fun m f r => if atEnd_ r = true then (false, initRange_ r.limit 10) else next_ m f r } := fun q => by refine absurd ((q.next m0 40 10 t0 [] L0).1 rfl) ?_; decide +kernel
theorem next_wrong3 : ¬Law { fns with next := fun m f r => if m r.lo = 248 then next_ m f (advance_ m f r) else next_ m f r } := fun q => by refine absurd ((q.next m0 40 10 [a0] [b0, c0, d0, e0, f0] L0).2 b0 [c0, d0, e0, f0] rfl) ?_; decide +kernel

/-! ### _PyCode_CheckLineNumber(): it looks forth alone; a byte at the border is that of the entry before; behind the end the last line; the range stays -/
theorem check_wrong1 : ¬Law { fns with check := fun m f a r => (match forth_ m f a f r with | (true, r) => (r.line, r) | (false, r) => (-1, r)) } := fun q => by refine absurd ((q.check m0 40 10 t0 t0 [] 6 L0 rfl).2.1 [a0, b0] c0 [d0, e0, f0] rfl (by decide) (by decide)) ?_; decide +kernel
theorem check_wrong2 : ¬Law { fns with check := fun m f a r => check_ m f (a - 1) r } := fun q => by refine absurd ((q.check m0 40 10 t0 [] t0 4 L0 rfl).2.1 [a0] b0 [c0, d0, e0, f0] rfl (by decide) (by decide)) ?_; decide +kernel
theorem check_wrong3 : ¬Law { fns with check := fun m f a r => (match check_ m f a r with | (x, r) => (if x = -1 then r.line else x, r)) } := fun q => by refine absurd ((q.check m0 40 10 t0 [] t0 18 L0 rfl).2.2 (by decide) (by decide)) ?_; decide +kernel
theorem check_wrong4 : ¬Law { fns with check := fun m f a r => ((check_ m f a r).1, r) } := fun q => by refine absurd ((q.check m0 40 10 t0 [] t0 4 L0 rfl).2.1 [a0] b0 [c0, d0, e0, f0] rfl (by decide) (by decide)) ?_; decide +kernel

/-! ### _PyCode_InitAddressRange(): 0 for the answer; the first line for the answer; the size of the code for that of the table -/
theorem codeRange_wrong1 : ¬Law { fns with codeRange := fun c => (0, (codeRange_ c).2) } := fun q => by refine absurd (q.codeRange k0) ?_; decide +kernel
theorem codeRange_wrong2 : ¬Law { fns with codeRange := fun c => (c.first, (codeRange_ c).2) } := fun q => by refine absurd (q.codeRange k0) ?_; decide +kernel
theorem codeRange_wrong3 : ¬Law { fns with codeRange := fun c => (-1, initRange_ c.nbytes c.first) } := fun q => by refine absurd (q.codeRange k0) ?_; decide +kernel

/-! ### PyCode_Addr2Line(): -1 for a negative address; the address in units; monitoring is not asked; monitoring gets the address in bytes -/
theorem addr2Line_wrong1 : ¬Law { fns with addr2Line := fun f c a => if a < 0 then -1 else addr2Line_ f c a } := fun q => by refine absurd ((q.addr2Line 40 k0 t0 (-1) K0).1 (by decide)) ?_; decide +kernel
theorem addr2Line_wrong2 : ¬Law { fns with addr2Line := fun f c a => addr2Line_ f c (2 * a) } := fun q => by refine absurd (((q.addr2Line 40 k0 t0 6 K0).2.2 (by decide) rfl).1 [a0, b0] c0 [d0, e0, f0] rfl (by decide) (by decide)) ?_; decide +kernel
theorem addr2Line_wrong3 : ¬Law { fns with addr2Line := fun f c a => addr2Line_ f { c with lines := none } a } := fun q => by refine absurd ((q.addr2Line 40 { k0 with lines := some fun x => x } t0 6 K0).2.1 (fun x => x) (by decide) rfl) ?_; decide +kernel
theorem addr2Line_wrong4 : ¬Law { fns with addr2Line := fun f c a => addr2Line_ f { c with lines := c.lines.map fun g x => g (2 * x) } a } := fun q => by refine absurd ((q.addr2Line 40 { k0 with lines := some fun x => x } t0 6 K0).2.1 (fun x => x) (by decide) rfl) ?_; decide +kernel

/-! ### _PyCode_SafeAddr2Line(): the size of the code is not looked at; the last byte is behind the end; -1 for a negative address -/
theorem safeAddr2Line_wrong1 : ¬Law { fns with safeAddr2Line := fun f c a => addr2Line_ f c a } := fun q => by refine absurd (((q.safeAddr2Line 40 { k0 with nbytes := 6 } t0 6 K0).2.2 (by decide) rfl).1 (by decide)) ?_; decide +kernel
theorem safeAddr2Line_wrong2 : ¬Law { fns with safeAddr2Line := fun f c a => if a ≥ c.nbytes - 1 then -1 else safeAddr2Line_ f c a } := fun q => by refine absurd (((q.safeAddr2Line 40 { k0 with nbytes := 7 } t0 6 K0).2.2 (by decide) rfl).2 (by decide) |>.1 [a0, b0] c0 [d0, e0, f0] rfl (by decide) (by decide)) ?_; decide +kernel
theorem safeAddr2Line_wrong3 : ¬Law { fns with safeAddr2Line := fun f c a => if a < 0 then -1 else safeAddr2Line_ f c a } := fun q => by refine absurd ((q.safeAddr2Line 40 k0 t0 (-1) K0).1 (by decide)) ?_; decide +kernel

/-! ### PyCode_Addr2Location(): no columns for a negative address; the end line is the line; the entry behind it -/
theorem addr2Location_wrong1 : ¬Law { fns with addr2Location := fun f c a => if a < 0 then (c.first, ⟨c.first, -1, -1⟩) else addr2Location_ f c a } := fun q => by refine absurd ((q.addr2Location 40 k0 t0 (-1) K0).1 (by decide)) ?_; decide +kernel
theorem addr2Location_wrong2 : ¬Law { fns with addr2Location := fun f c a => ((addr2Location_ f c a).1, { (addr2Location_ f c a).2 with endline := (addr2Location_ f c a).1 }) } := fun q => by refine absurd ((q.addr2Location 40 k0 t0 0 K0).2.1 [] a0 [b0, c0, d0, e0, f0] rfl (by decide) (by decide)) ?_; decide +kernel
theorem addr2Location_wrong3 : ¬Law { fns with addr2Location := fun f c a => if a < 0 then addr2Location_ f c a else let r := advanceLoc_ c.mem f (check_ c.mem f a (codeRange_ c).2).2; (r.1.line, r.2) } := fun q => by refine absurd ((q.addr2Location 40 k0 t0 0 K0).2.1 [] a0 [b0, c0, d0, e0, f0] rfl (by decide) (by decide)) ?_; decide +kernel

/-! ### _source_offset_converter(): -1 as a number; None for each negative number; None for 0 too -/
theorem offset_wrong1 : ¬Law { fns with offset := fun v => some v } := fun q => by refine absurd (q.offset (-1)) ?_; decide +kernel
theorem offset_wrong2 : ¬Law { fns with offset := fun v => if v < 0 then none else some v } := fun q => by refine absurd (q.offset (-2)) ?_; decide +kernel
theorem offset_wrong3 : ¬Law { fns with offset := fun v => if v = -1 ∨ v = 0 then none else some v } := fun q => by refine absurd (q.offset 0) ?_; decide +kernel

/-! ### new_linesiterator(): the first entry is read already; the lines are counted from 0; the size of the code for that of the table -/
theorem newLines_wrong1 : ¬Law { fns with newLines := fun c => (next_ c.mem 40 (newLines_ c)).2 } := fun q => by refine absurd (q.newLines k0) ?_; decide +kernel
theorem newLines_wrong2 : ¬Law { fns with newLines := fun c => newLines_ { c with first := 0 } } := fun q => by refine absurd (q.newLines k0) ?_; decide +kernel
theorem newLines_wrong3 : ¬Law { fns with newLines := fun c => { newLines_ c with limit := c.nbytes } } := fun q => by refine absurd (q.newLines k0) ?_; decide +kernel

/-! ### lineiter_next(): neighbours with the same line stay apart; -1 for no location; no location is passed over; one step too far -/
theorem lineNext_wrong1 : ¬Law { fns with lineNext := fun f c r => (match next_ c.mem f r with | (false, r) => (none, r) | (true, r) => (some (r.start, r.fin, offset_ r.line), r)) } := fun q => by refine absurd (q.lineNext 40 k0 t0 3 K0) ?_; decide +kernel
theorem lineNext_wrong2 : ¬Law { fns with lineNext := fun f c r => ((lineNext_ f c r).1.map fun x => (x.1, x.2.1, some (x.2.2.getD (-1))), (lineNext_ f c r).2) } := fun q => by refine absurd (q.lineNext 40 k0 t0 1 K0) ?_; decide +kernel
theorem lineNext_wrong3 : ¬Law { fns with lineNext := fun f c r => (match lineNext_ f c r with | (some (_, _, none), r) => lineNext_ f c r | y => y) } := fun q => by refine absurd (q.lineNext 40 k0 t0 1 K0) ?_; decide +kernel
theorem lineNext_wrong4 : ¬Law { fns with lineNext := fun f c r => (match next_ c.mem f r with | (false, r) => (none, r) | (true, _) => ((lineNext_ f c r).1, (next_ c.mem f (lineNext_ f c r).2).2)) } := fun q => by refine absurd (q.lineNext 40 k0 t0 1 K0) ?_; decide +kernel

/-! ### code_positionsiterator(): it begins behind the first unit; the lines are counted from 0; -1 in the columns -/
theorem newPositions_wrong1 : ¬Law { fns with newPositions := fun c => { newPositions_ c with offset := 2 } } := fun q => by refine absurd (q.newPositions k0) ?_; decide +kernel
theorem newPositions_wrong2 : ¬Law { fns with newPositions := fun c => newPositions_ { c with first := 0 } } := fun q => by refine absurd (q.newPositions k0) ?_; decide +kernel
theorem newPositions_wrong3 : ¬Law { fns with newPositions := fun c => { newPositions_ c with cols := ⟨-1, -1, -1⟩ } } := fun q => by refine absurd (q.newPositions k0) ?_; decide +kernel

/-! ### positionsiter_next(): one place for each entry; one place for each byte; -1 for None; the end line and the column in the wrong places -/
theorem posNext_wrong1 : ¬Law { fns with posNext := fun f c p => (let r := posNext_ f c p; (r.1, { r.2 with offset := r.2.range.fin })) } := fun q => by refine absurd (q.posNext 40 k0 t0 1 K0) ?_; decide +kernel
theorem posNext_wrong2 : ¬Law { fns with posNext := fun f c p => (let r := posNext_ f c p; (r.1, { r.2 with offset := r.2.offset - 1 })) } := fun q => by refine absurd (q.posNext 40 k0 t0 2 K0) ?_; decide +kernel
theorem posNext_wrong3 : ¬Law { fns with posNext := fun f c p => ((posNext_ f c p).1.map fun x => (some (x.1.getD (-1)), x.2), (posNext_ f c p).2) } := fun q => by refine absurd (q.posNext 40 k0 t0 2 K0) ?_; decide +kernel
theorem posNext_wrong4 : ¬Law { fns with posNext := fun f c p => ((posNext_ f c p).1.map fun x => (x.1, x.2.2.1, x.2.1, x.2.2.2), (posNext_ f c p).2) } := fun q => by refine absurd (q.posNext 40 k0 t0 0 K0) ?_; decide +kernel

/-! ### code_linesiterator(): the first entry is read already; without the first line; an empty table -/
theorem linesIterator_wrong1 : ¬Law { fns with linesIterator := fun c _ => (next_ c.mem 40 (newLines_ c)).2 } := fun q => by refine absurd (q.linesIterator k0 ()) ?_; decide +kernel
theorem linesIterator_wrong2 : ¬Law { fns with linesIterator := fun c _ => newLines_ { c with first := 0 } } := fun q => by refine absurd (q.linesIterator k0 ()) ?_; decide +kernel
theorem linesIterator_wrong3 : ¬Law { fns with linesIterator := fun c _ => newLines_ { c with length := 0 } } := fun q => by refine absurd (q.linesIterator k0 ()) ?_; decide +kernel

/-! ### code_branchesiterator(): another code object; it is called twice; the state that it leaves is lost -/
theorem branchesIterator_wrong1 : ¬Law { fns with branchesIterator := fun b c _ s => b { c with first := 1 } s } := fun q => by refine absurd (q.branchesIterator (O := Int) (S := Int) (fun c s => (c.first, s + 1)) k0 () 0) ?_; decide +kernel
theorem branchesIterator_wrong2 : ¬Law { fns with branchesIterator := fun b c _ s => b c (b c s).2 } := fun q => by refine absurd (q.branchesIterator (O := Int) (S := Int) (fun c s => (c.first, s + 1)) k0 () 0) ?_; decide +kernel
theorem branchesIterator_wrong3 : ¬Law { fns with branchesIterator := fun b c _ s => ((b c s).1, s) } := fun q => by refine absurd (q.branchesIterator (O := Int) (S := Int) (fun c s => (c.first, s + 1)) k0 () 0) ?_; decide +kernel

end PyLean.CoreLibs.Lct.Wrong
