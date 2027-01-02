import PyLean.TextLibs.Sgn.Model

/-! Lib/curses/ascii.py, CPython 3.15.2: the mirrors with their laws. The line numbers are those of this file. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- _ctoi(c) (:48-52) -/
def ascCode (c : V) : L V := optL (hmaText c) (fun t => (optL (if t.length = 1 then t.head? else none) (fun x => (return .int x)) (fail (typeX (cs "ord() expected a character, but string of length " ++ (Bd.num t.length ++ cs " found")))))) (return c)
def AscCode (c : V) (_ : World) (s : S) (y : R V) : Prop := (∀ t, (hmaText c) = some t → (∀ x, (if t.length = 1 then t.head? else none) = some x → y = (.ok (.int x), s)) ∧ ((if t.length = 1 then t.head? else none) = none → y = (.error (typeX (cs "ord() expected a character, but string of length " ++ (Bd.num t.length ++ cs " found"))), s))) ∧ ((hmaText c) = none → y = (.ok (c), s))
theorem ascCode_iff {c w s y} : AscCode c w s y ↔ Gives (ascCode c) w s y := by
  unfold AscCode ascCode; exact optL_iff (fun _ => optL_iff (fun _ => gives_pure) (gives_raise)) (gives_pure)
/-- `x == n` -/
def ascSame (x : V) (n : Int) : L V := do if isObj x = true then lift (eqM x (.int n)) >>= fun b => return b else return .bool (cprAlike x (.int n))
def AscSame (x : V) (n : Int) (w : World) (s : S) (y : R V) : Prop := (isObj x = true → Compared x (.int n) w s y fun b s => y = (.ok (b), s)) ∧ (¬(isObj x = true) → y = (.ok (.bool (cprAlike x (.int n))), s))
theorem ascSame_iff {x n w s y} : AscSame x n w s y ↔ Gives (ascSame x n) w s y := by
  unfold AscSame ascSame; exact gives_if (step_iff (fun _ h => compared_iff' h) fun _ _ => gives_pure) (gives_pure)
/-- `lo <= _ctoi(c) <= hi` -/
def ascRange (c : V) (lo hi : Int) : L V := do let x ← ascCode c; let a ← lift (loM (.int lo) x); let b ← lift (truthM a); if b = true then lift (loM x (.int hi)) >>= fun r => return r else return a
def AscRange (c : V) (lo hi : Int) (w : World) (s : S) (y : R V) : Prop := Behind (AscCode c w s) y fun x s => LoM (.int lo) x w s y fun a s => Truth a w s y fun b s => (b = true → LoM x (.int hi) w s y fun r s => y = (.ok (r), s)) ∧ (¬b = true → y = (.ok (a), s))
theorem ascRange_iff {c lo hi w s y} : AscRange c lo hi w s y ↔ Gives (ascRange c lo hi) w s y := by
  unfold AscRange ascRange; exact behind_iff (fun _ => ascCode_iff) fun _ _ => step_iff (fun _ h => loM_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => loM_iff h) fun _ _ => gives_pure) (gives_pure)
/-- One turn of `x in (...)`: an end, or the next one -/
def ascOne (x n : V) : L (Option V) := optL (numOf n) (fun i => (do let e ← ascSame x i; let b ← lift (truthM e); return (if b = true then some (V.bool true) else none))) (fail badShape)
def AscOne (x n : V) (w : World) (s : S) (y : R (Option V)) : Prop := (∀ i, (numOf n) = some i → Behind (AscSame x i w s) y fun e s => Truth e w s y fun b s => y = (.ok ((if b = true then some (V.bool true) else none)), s)) ∧ ((numOf n) = none → y = (.error badShape, s))
theorem ascOne_iff {x n w s y} : AscOne x n w s y ↔ Gives (ascOne x n) w s y := by
  unfold AscOne ascOne; exact optL_iff (fun _ => behind_iff (fun _ => ascSame_iff) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_pure) (gives_raise)
/-- `_ctoi(c) in l` -/
def ascAmong (c l : V) : L V := do let x ← ascCode c; let r ← forB l fun n => (ascOne x n >>= fun r => return r); return r.getD (.bool false)
def AscAmong (c l : V) (w : World) (s : S) (y : R V) : Prop := Behind (AscCode c w s) y fun x s => ForB l (fun n s z' => Behind (AscOne x n w s) z' fun r s => z' = (.ok (r), s)) w s y fun r s => y = (.ok (r.getD (.bool false)), s)
theorem ascAmong_iff {c l w s y} : AscAmong c l w s y ↔ Gives (ascAmong c l) w s y := by
  unfold AscAmong ascAmong; exact behind_iff (fun _ => ascCode_iff) fun _ _ => forB_iff (fun _ _ _ => behind_iff (fun _ => ascOne_iff) fun _ _ => gives_pure) fun _ _ => gives_pure
/-- isascii(c) (:56) -/
def ascAscii (c : V) : L V := ascRange c 0 127 >>= fun r => return r
def AscAscii (c : V) (w : World) (s : S) (y : R V) : Prop := Behind (AscRange c 0 127 w s) y fun r s => y = (.ok (r), s)
theorem ascAscii_iff {c w s y} : AscAscii c w s y ↔ Gives (ascAscii c) w s y := by
  unfold AscAscii ascAscii; exact behind_iff (fun _ => ascRange_iff) fun _ _ => gives_pure
/-- isdigit(c) (:59) -/
def ascDigit (c : V) : L V := ascRange c 48 57 >>= fun r => return r
def AscDigit (c : V) (w : World) (s : S) (y : R V) : Prop := Behind (AscRange c 48 57 w s) y fun r s => y = (.ok (r), s)
theorem ascDigit_iff {c w s y} : AscDigit c w s y ↔ Gives (ascDigit c) w s y := by
  unfold AscDigit ascDigit; exact behind_iff (fun _ => ascRange_iff) fun _ _ => gives_pure
/-- isgraph(c) (:60) -/
def ascGraph (c : V) : L V := ascRange c 33 126 >>= fun r => return r
def AscGraph (c : V) (w : World) (s : S) (y : R V) : Prop := Behind (AscRange c 33 126 w s) y fun r s => y = (.ok (r), s)
theorem ascGraph_iff {c w s y} : AscGraph c w s y ↔ Gives (ascGraph c) w s y := by
  unfold AscGraph ascGraph; exact behind_iff (fun _ => ascRange_iff) fun _ _ => gives_pure
/-- islower(c) (:61) -/
def ascLower (c : V) : L V := ascRange c 97 122 >>= fun r => return r
def AscLower (c : V) (w : World) (s : S) (y : R V) : Prop := Behind (AscRange c 97 122 w s) y fun r s => y = (.ok (r), s)
theorem ascLower_iff {c w s y} : AscLower c w s y ↔ Gives (ascLower c) w s y := by
  unfold AscLower ascLower; exact behind_iff (fun _ => ascRange_iff) fun _ _ => gives_pure
/-- isprint(c) (:62) -/
def ascPrint (c : V) : L V := ascRange c 32 126 >>= fun r => return r
def AscPrint (c : V) (w : World) (s : S) (y : R V) : Prop := Behind (AscRange c 32 126 w s) y fun r s => y = (.ok (r), s)
theorem ascPrint_iff {c w s y} : AscPrint c w s y ↔ Gives (ascPrint c) w s y := by
  unfold AscPrint ascPrint; exact behind_iff (fun _ => ascRange_iff) fun _ _ => gives_pure
/-- isupper(c) (:65) -/
def ascUpper (c : V) : L V := ascRange c 65 90 >>= fun r => return r
def AscUpper (c : V) (w : World) (s : S) (y : R V) : Prop := Behind (AscRange c 65 90 w s) y fun r s => y = (.ok (r), s)
theorem ascUpper_iff {c w s y} : AscUpper c w s y ↔ Gives (ascUpper c) w s y := by
  unfold AscUpper ascUpper; exact behind_iff (fun _ => ascRange_iff) fun _ _ => gives_pure
/-- isalpha(c) (:55) -/
def ascAlpha (c : V) : L V := do let a ← ascUpper c; let b ← lift (truthM a); if b = true then return a else ascLower c >>= fun r => return r
def AscAlpha (c : V) (w : World) (s : S) (y : R V) : Prop := Behind (AscUpper c w s) y fun a s => Truth a w s y fun b s => (b = true → y = (.ok (a), s)) ∧ (¬b = true → Behind (AscLower c w s) y fun r s => y = (.ok (r), s))
theorem ascAlpha_iff {c w s y} : AscAlpha c w s y ↔ Gives (ascAlpha c) w s y := by
  unfold AscAlpha ascAlpha; exact behind_iff (fun _ => ascUpper_iff) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (behind_iff (fun _ => ascLower_iff) fun _ _ => gives_pure)
/-- isalnum(c) (:54) -/
def ascAlnum (c : V) : L V := do let a ← ascAlpha c; let b ← lift (truthM a); if b = true then return a else ascDigit c >>= fun r => return r
def AscAlnum (c : V) (w : World) (s : S) (y : R V) : Prop := Behind (AscAlpha c w s) y fun a s => Truth a w s y fun b s => (b = true → y = (.ok (a), s)) ∧ (¬b = true → Behind (AscDigit c w s) y fun r s => y = (.ok (r), s))
theorem ascAlnum_iff {c w s y} : AscAlnum c w s y ↔ Gives (ascAlnum c) w s y := by
  unfold AscAlnum ascAlnum; exact behind_iff (fun _ => ascAlpha_iff) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (behind_iff (fun _ => ascDigit_iff) fun _ _ => gives_pure)
/-- isblank(c) (:57) -/
def ascBlank (c : V) : L V := ascAmong c (V.list [.int 9, .int 32]) >>= fun r => return r
def AscBlank (c : V) (w : World) (s : S) (y : R V) : Prop := Behind (AscAmong c (V.list [.int 9, .int 32]) w s) y fun r s => y = (.ok (r), s)
theorem ascBlank_iff {c w s y} : AscBlank c w s y ↔ Gives (ascBlank c) w s y := by
  unfold AscBlank ascBlank; exact behind_iff (fun _ => ascAmong_iff) fun _ _ => gives_pure
/-- isspace(c) (:64) -/
def ascSpace (c : V) : L V := ascAmong c (V.list [.int 9, .int 10, .int 11, .int 12, .int 13, .int 32]) >>= fun r => return r
def AscSpace (c : V) (w : World) (s : S) (y : R V) : Prop := Behind (AscAmong c (V.list [.int 9, .int 10, .int 11, .int 12, .int 13, .int 32]) w s) y fun r s => y = (.ok (r), s)
theorem ascSpace_iff {c w s y} : AscSpace c w s y ↔ Gives (ascSpace c) w s y := by
  unfold AscSpace ascSpace; exact behind_iff (fun _ => ascAmong_iff) fun _ _ => gives_pure
/-- `_ctoi(c) == 127` -/
def ascDel (c : V) : L V := do let x ← ascCode c; ascSame x 127 >>= fun r => return r
def AscDel (c : V) (w : World) (s : S) (y : R V) : Prop := Behind (AscCode c w s) y fun x s => Behind (AscSame x 127 w s) y fun r s => y = (.ok (r), s)
theorem ascDel_iff {c w s y} : AscDel c w s y ↔ Gives (ascDel c) w s y := by
  unfold AscDel ascDel; exact behind_iff (fun _ => ascCode_iff) fun _ _ => behind_iff (fun _ => ascSame_iff) fun _ _ => gives_pure
/-- iscntrl(c) (:58) -/
def ascCntrl (c : V) : L V := do let a ← ascRange c 0 31; let b ← lift (truthM a); if b = true then return a else ascDel c >>= fun r => return r
def AscCntrl (c : V) (w : World) (s : S) (y : R V) : Prop := Behind (AscRange c 0 31 w s) y fun a s => Truth a w s y fun b s => (b = true → y = (.ok (a), s)) ∧ (¬b = true → Behind (AscDel c w s) y fun r s => y = (.ok (r), s))
theorem ascCntrl_iff {c w s y} : AscCntrl c w s y ↔ Gives (ascCntrl c) w s y := by
  unfold AscCntrl ascCntrl; exact behind_iff (fun _ => ascRange_iff) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (behind_iff (fun _ => ascDel_iff) fun _ _ => gives_pure)
/-- `(65 <= _ctoi(c) <= 70) or (97 <= _ctoi(c) <= 102)` -/
def ascHex (c : V) : L V := do let a ← ascRange c 65 70; let b ← lift (truthM a); if b = true then return a else ascRange c 97 102 >>= fun r => return r
def AscHex (c : V) (w : World) (s : S) (y : R V) : Prop := Behind (AscRange c 65 70 w s) y fun a s => Truth a w s y fun b s => (b = true → y = (.ok (a), s)) ∧ (¬b = true → Behind (AscRange c 97 102 w s) y fun r s => y = (.ok (r), s))
theorem ascHex_iff {c w s y} : AscHex c w s y ↔ Gives (ascHex c) w s y := by
  unfold AscHex ascHex; exact behind_iff (fun _ => ascRange_iff) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (behind_iff (fun _ => ascRange_iff) fun _ _ => gives_pure)
/-- isxdigit(c) (:66-67) -/
def ascXdigit (c : V) : L V := do let a ← ascDigit c; let b ← lift (truthM a); if b = true then return a else ascHex c >>= fun r => return r
def AscXdigit (c : V) (w : World) (s : S) (y : R V) : Prop := Behind (AscDigit c w s) y fun a s => Truth a w s y fun b s => (b = true → y = (.ok (a), s)) ∧ (¬b = true → Behind (AscHex c w s) y fun r s => y = (.ok (r), s))
theorem ascXdigit_iff {c w s y} : AscXdigit c w s y ↔ Gives (ascXdigit c) w s y := by
  unfold AscXdigit ascXdigit; exact behind_iff (fun _ => ascDigit_iff) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (behind_iff (fun _ => ascHex_iff) fun _ _ => gives_pure)
/-- ispunct(c) (:63) -/
def ascPunct (c : V) : L V := do let a ← ascGraph c; let b ← lift (truthM a); if b = true then do let n ← ascAlnum c; let n ← lift (truthM n); return .bool (!n) else return a
def AscPunct (c : V) (w : World) (s : S) (y : R V) : Prop := Behind (AscGraph c w s) y fun a s => Truth a w s y fun b s => (b = true → Behind (AscAlnum c w s) y fun n s => Truth n w s y fun n s => y = (.ok (.bool (!n)), s)) ∧ (¬b = true → y = (.ok (a), s))
theorem ascPunct_iff {c w s y} : AscPunct c w s y ↔ Gives (ascPunct c) w s y := by
  unfold AscPunct ascPunct; exact behind_iff (fun _ => ascGraph_iff) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (behind_iff (fun _ => ascAlnum_iff) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_pure) (gives_pure)
/-- isctrl(c) (:68) -/
def ascCtrl (c : V) : L V := do let x ← ascCode c; let a ← lift (loM (.int 0) x); let b ← lift (truthM a); if b = true then lift (ltZ x (.int 32)) >>= fun r => return r else return a
def AscCtrl (c : V) (w : World) (s : S) (y : R V) : Prop := Behind (AscCode c w s) y fun x s => LoM (.int 0) x w s y fun a s => Truth a w s y fun b s => (b = true → LtZ x (.int 32) w s y fun r s => y = (.ok (r), s)) ∧ (¬b = true → y = (.ok (a), s))
theorem ascCtrl_iff {c w s y} : AscCtrl c w s y ↔ Gives (ascCtrl c) w s y := by
  unfold AscCtrl ascCtrl; exact behind_iff (fun _ => ascCode_iff) fun _ _ => step_iff (fun _ h => loM_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => ltZ_iff h) fun _ _ => gives_pure) (gives_pure)
/-- ismeta(c) (:69) -/
def ascMeta (c : V) : L V := do let x ← ascCode c; lift (gtZ x (.int 127)) >>= fun r => return r
def AscMeta (c : V) (w : World) (s : S) (y : R V) : Prop := Behind (AscCode c w s) y fun x s => GtZ x (.int 127) w s y fun r s => y = (.ok (r), s)
theorem ascMeta_iff {c w s y} : AscMeta c w s y ↔ Gives (ascMeta c) w s y := by
  unfold AscMeta ascMeta; exact behind_iff (fun _ => ascCode_iff) fun _ _ => step_iff (fun _ h => gtZ_iff h) fun _ _ => gives_pure
/-- chr(x) -/
def ascChr (x : V) : L V := optL (numOf x) (fun i => (do if 0 ≤ i ∧ i < 0x110000 then return .str [i.toNat] else fail (valueX (cs "chr() arg not in range(0x110000)")))) (fail badShape)
def AscChr (x : V) (_ : World) (s : S) (y : R V) : Prop := (∀ i, (numOf x) = some i → (0 ≤ i ∧ i < 0x110000 → y = (.ok (.str [i.toNat]), s)) ∧ (¬(0 ≤ i ∧ i < 0x110000) → y = (.error (valueX (cs "chr() arg not in range(0x110000)")), s))) ∧ ((numOf x) = none → y = (.error badShape, s))
theorem ascChr_iff {x w s y} : AscChr x w s y ↔ Gives (ascChr x) w s y := by
  unfold AscChr ascChr; exact optL_iff (fun _ => gives_if (gives_pure) (gives_raise)) (gives_raise)
/-- ascii(c), ctrl(c) and alt(c) (:71-87): `_ctoi(c) o n`, and the character of it for a text -/
def ascBits (o : String) (n : Int) (c : V) : L V := do let x ← ascCode c; let r ← lift (bitM o x (.int n)); if (hmaText c).isSome = true then ascChr r >>= fun r => return r else return r
def AscBits (o : String) (n : Int) (c : V) (w : World) (s : S) (y : R V) : Prop := Behind (AscCode c w s) y fun x s => BitM o x (.int n) w s y fun r s => ((hmaText c).isSome = true → Behind (AscChr r w s) y fun r s => y = (.ok (r), s)) ∧ (¬((hmaText c).isSome = true) → y = (.ok (r), s))
theorem ascBits_iff {o n c w s y} : AscBits o n c w s y ↔ Gives (ascBits o n c) w s y := by
  unfold AscBits ascBits; exact behind_iff (fun _ => ascCode_iff) fun _ _ => step_iff (fun _ h => bitM_iff h) fun _ _ => gives_if (behind_iff (fun _ => ascChr_iff) fun _ _ => gives_pure) (gives_pure)
/-- rep (:91-96), where x is bits -/
def ascRep (x : V) : L V := do let e ← ascSame x 127; let b ← lift (truthM e); if b = true then return st "^?" else do let m ← lift (bitM "&" x (.int 127)); let p ← ascPrint m; let b ← lift (truthM p); if b = true then do let m ← lift (bitM "&" x (.int 127)); ascChr m >>= fun r => return r else do let m ← lift (bitM "&" x (.int 127)); let m ← lift (bitM "|" m (.int 32)); optL (numOf m) (fun i => (do let r ← ascChr (V.int (i + 32)); return .str (cs "^" ++ (hmaText r).getD []))) (fail badShape)
def AscRep (x : V) (w : World) (s : S) (y : R V) : Prop := Behind (AscSame x 127 w s) y fun e s => Truth e w s y fun b s => (b = true → y = (.ok (st "^?"), s)) ∧ (¬b = true → BitM "&" x (.int 127) w s y fun m s => Behind (AscPrint m w s) y fun p s => Truth p w s y fun b s => (b = true → BitM "&" x (.int 127) w s y fun m s => Behind (AscChr m w s) y fun r s => y = (.ok (r), s)) ∧ (¬b = true → BitM "&" x (.int 127) w s y fun m s => BitM "|" m (.int 32) w s y fun m s => (∀ i, (numOf m) = some i → Behind (AscChr (V.int (i + 32)) w s) y fun r s => y = (.ok (.str (cs "^" ++ (hmaText r).getD [])), s)) ∧ ((numOf m) = none → y = (.error badShape, s))))
theorem ascRep_iff {x w s y} : AscRep x w s y ↔ Gives (ascRep x) w s y := by
  unfold AscRep ascRep; exact behind_iff (fun _ => ascSame_iff) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => bitM_iff h) fun _ _ => behind_iff (fun _ => ascPrint_iff) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => bitM_iff h) fun _ _ => behind_iff (fun _ => ascChr_iff) fun _ _ => gives_pure) (step_iff (fun _ h => bitM_iff h) fun _ _ => step_iff (fun _ h => bitM_iff h) fun _ _ => optL_iff (fun _ => behind_iff (fun _ => ascChr_iff) fun _ _ => gives_pure) (gives_raise)))
/-- unctrl(c) (:89-99) -/
def ascUnctrl (c : V) : L V := do let x ← ascCode c; let r ← ascRep x; let h ← lift (bitM "&" x (.int 128)); let b ← lift (truthM h); if b = true then return .str (cs "!" ++ (hmaText r).getD []) else return r
def AscUnctrl (c : V) (w : World) (s : S) (y : R V) : Prop := Behind (AscCode c w s) y fun x s => Behind (AscRep x w s) y fun r s => BitM "&" x (.int 128) w s y fun h s => Truth h w s y fun b s => (b = true → y = (.ok (.str (cs "!" ++ (hmaText r).getD [])), s)) ∧ (¬b = true → y = (.ok (r), s))
theorem ascUnctrl_iff {c w s y} : AscUnctrl c w s y ↔ Gives (ascUnctrl c) w s y := by
  unfold AscUnctrl ascUnctrl; exact behind_iff (fun _ => ascCode_iff) fun _ _ => behind_iff (fun _ => ascRep_iff) fun _ _ => step_iff (fun _ h => bitM_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (gives_pure)

/-- "If the character has its meta bit (0x80) set, the meta bit is stripped, the preceding rules applied, and '!' prepended to the result" (Doc/library/curses.ascii.rst:220-221), for a number i. -/
def UnctrlMeta : Prop := ∀ (i : Int) (t : T) (w : World) (s : S), andI i 128 ≠ 0 → Gives (ascUnctrl (.int (andI i 127))) w s (.ok (.str t), s) → Gives (ascUnctrl (.int i)) w s (.ok (.str (cs "!" ++ t)), s)
/-- 0xff is delete with the meta bit: its answer is '!^' and the character 0x9f, and not '!^?'. -/
theorem unctrlMeta_refuted : ¬UnctrlMeta := fun h =>
  absurd (congrArg (fun r : R V => match r.1 with | .ok (.str t) => t | _ => []) (gives_one (h 255 (cs "^?") (Sl.slW [] []) Sl.s0 (by decide +kernel) ⟨9, rfl⟩) ⟨9, (rfl : (ascUnctrl (.int 255)).run 9 (Sl.slW [] []) Sl.s0 = some (.ok (.str [33, 94, 0x9f]), Sl.s0))⟩)) (by decide)

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

