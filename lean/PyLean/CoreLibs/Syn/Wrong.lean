import PyLean.CoreLibs.Syn.Real
import PyLean.CoreLibs.Exs.Wrong

/-! Functions that a person could write in the place of these of Python/errors.c, and that the laws refuse. The world is that of the difftest. -/

namespace PyLean.CoreLibs.Syn

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt PyLean.CoreLibs.Exs PyLean.CoreLibs.Exs.Real PyLean.CoreLibs.Syn.Real
open PyLean.CoreLibs.Cvar (step)
open PyLean.CoreLibs.Osv (u8 codes)

/-- The file f has the lines `# coding: latin-1` and é. -/
def X (G : Cfg) : World V Out := Syn.Real.world Syn.Real.more #[] { G with files := [⟨[102], codes "# coding: latin-1\n" ++ [195, 169, 10], some (codes "iso-8859-1")⟩] }
/-- A SyntaxError is set in v0, and a ValueError in v1. -/
def v0 : T := { cur := some (.e 0), out := { excs := #[{ cls := 22 }, { cls := 5 }], seqs := #[[]] } }
def v1 : T := { v0 with cur := some (.e 1) }
def v0' : T := { v0 with cur := none }

theorem text_wrong1 : ¬Law { fns with text := fun W l n e => text_ W l (n + 1) e } := fun q => no (fun y => law.text (O := V) (S := Out) (X {}) [97, 13, 98] 2 (codes "utf-8") v0 y) (fun y => q.text (O := V) (S := Out) (X {}) [97, 13, 98] 2 (codes "utf-8") v0 y) (by decide +kernel)
theorem text_wrong2 : ¬Law { fns with text := fun W l _ e => text_ W l 1 e } := fun q => no (fun y => law.text (O := V) (S := Out) (X {}) [97, 13, 98] 2 (codes "utf-8") v0 y) (fun y => q.text (O := V) (S := Out) (X {}) [97, 13, 98] 2 (codes "utf-8") v0 y) (by decide +kernel)
theorem text_wrong3 : ¬Law { fns with text := fun W l n e => text_ W (l.drop 3) n e } := fun q => no (fun y => law.text (O := V) (S := Out) (X {}) [97, 98, 99, 100, 10] 1 (codes "utf-8") v0 y) (fun y => q.text (O := V) (S := Out) (X {}) [97, 98, 99, 100, 10] 1 (codes "utf-8") v0 y) (by decide +kernel)
theorem text_wrong4 : ¬Law { fns with text := fun W l n e => text_ W l n e >>= fun r => match r with | none => call_ (W.decode [] e) | r => return r } := fun q => no (fun y => law.text (O := V) (S := Out) (X {}) [97] 2 (codes "utf-8") v0 y) (fun y => q.text (O := V) (S := Out) (X {}) [97] 2 (codes "utf-8") v0 y) (by decide +kernel)
theorem text_wrong5 : ¬Law { fns with text := fun W l n _ => text_ W l n (codes "utf-8") } := fun q => no (fun y => law.text (O := V) (S := Out) (X {}) [195, 169] 1 (codes "iso-8859-1") v0 y) (fun y => q.text (O := V) (S := Out) (X {}) [195, 169] 1 (codes "iso-8859-1") v0 y) (by decide +kernel)
theorem text_wrong6 : ¬Law { fns with text := fun W l n e => call_ (W.decode (((lineAt l (n.toNat - 1)).getD [])) e) } := fun q => no (fun y => law.text (O := V) (S := Out) (X {}) [239, 187, 191, 97] 1 (codes "utf-8") v0 y) (fun y => q.text (O := V) (S := Out) (X {}) [239, 187, 191, 97] 1 (codes "utf-8") v0 y) (by decide +kernel)
theorem decoded_wrong1 : ¬Law { fns with decoded := fun W f n _ => decoded_ W f n (some (codes "utf-8")) } := fun q => no (fun y => law.decoded (O := V) (S := Out) (X {}) (some (.s [102])) 2 none v0 y) (fun y => q.decoded (O := V) (S := Out) (X {}) (some (.s [102])) 2 none v0 y) (by decide +kernel)
theorem decoded_wrong2 : ¬Law { fns with decoded := fun W f n _ => decoded_ W f n none } := fun q => no (fun y => law.decoded (O := V) (S := Out) (X {}) (some (.s [102])) 2 (some (codes "utf-8")) v0 y) (fun y => q.decoded (O := V) (S := Out) (X {}) (some (.s [102])) 2 (some (codes "utf-8")) v0 y) (by decide +kernel)
theorem decoded_wrong3 : ¬Law { fns with decoded := fun W f n e => decoded_ W f n e >>= fun r => if r = none then setRaised_ W.toWorld (some W.none) >>= fun _ => return r else return r } := fun q => no (fun y => law.decoded (O := V) (S := Out) (X {}) (some (.s [102])) 9 none v0 y) (fun y => q.decoded (O := V) (S := Out) (X {}) (some (.s [102])) 9 none v0 y) (by decide +kernel)
theorem decoded_wrong4 : ¬Law { fns with decoded := fun W f n e => decoded_ W f (if n ≤ 0 then 1 else n) e } := fun q => no (fun y => law.decoded (O := V) (S := Out) (X {}) (some (.s [102])) 0 none v0 y) (fun y => q.decoded (O := V) (S := Out) (X {}) (some (.s [102])) 0 none v0 y) (by decide +kernel)
theorem progObj_wrong1 : ¬Law { fns with progObj := fun W f n => decoded_ W f n (some (codes "utf-8")) } := fun q => no (fun y => law.progObj (O := V) (S := Out) (X {}) (some (.s [102])) 2 v0 y) (fun y => q.progObj (O := V) (S := Out) (X {}) (some (.s [102])) 2 v0 y) (by decide +kernel)
theorem progObj_wrong2 : ¬Law { fns with progObj := fun W f n => decoded_ W f (n - 1) none } := fun q => no (fun y => law.progObj (O := V) (S := Out) (X {}) (some (.s [102])) 2 v0 y) (fun y => q.progObj (O := V) (S := Out) (X {}) (some (.s [102])) 2 v0 y) (by decide +kernel)
theorem progObj_wrong3 : ¬Law { fns with progObj := fun W _ n => decoded_ W none n none } := fun q => no (fun y => law.progObj (O := V) (S := Out) (X {}) (some (.s [102])) 2 v0 y) (fun y => q.progObj (O := V) (S := Out) (X {}) (some (.s [102])) 2 v0 y) (by decide +kernel)
theorem prog_wrong1 : ¬Law { fns with prog := fun _ _ _ => return none } := fun q => no (fun y => law.prog (O := V) (S := Out) (X {}) (some [102]) 2 v0 y) (fun y => q.prog (O := V) (S := Out) (X {}) (some [102]) 2 v0 y) (by decide +kernel)
theorem prog_wrong2 : ¬Law { fns with prog := fun W f n => prog_ W f (n + 1) } := fun q => no (fun y => law.prog (O := V) (S := Out) (X {}) (some [102]) 2 v0 y) (fun y => q.prog (O := V) (S := Out) (X {}) (some [102]) 2 v0 y) (by decide +kernel)
theorem prog_wrong3 : ¬Law { fns with prog := fun W f n => match f with | none => progObj_ W (some W.none) n >>= fun _ => return (some W.none) | f => prog_ W f n } := fun q => no (fun y => law.prog (O := V) (S := Out) (X {}) none 2 v0 y) (fun y => q.prog (O := V) (S := Out) (X {}) none 2 v0 y) (by decide +kernel)
theorem locEx_wrong1 : ¬Law { fns with locEx := fun W f n c _ ec => locEx_ W f n c n ec } := fun q => no (fun y => law.locEx (O := V) (S := Out) (X {}) (some (.s [102])) 2 5 3 7 v0 y) (fun y => q.locEx (O := V) (S := Out) (X {}) (some (.s [102])) 2 5 3 7 v0 y) (by decide +kernel)
theorem locEx_wrong2 : ¬Law { fns with locEx := fun W f n c el _ => locEx_ W f n c el (-1) } := fun q => no (fun y => law.locEx (O := V) (S := Out) (X {}) (some (.s [102])) 2 5 3 7 v0 y) (fun y => q.locEx (O := V) (S := Out) (X {}) (some (.s [102])) 2 5 3 7 v0 y) (by decide +kernel)
theorem locEx_wrong3 : ¬Law { fns with locEx := fun W _ n c el ec => locEx_ W none n c el ec } := fun q => no (fun y => law.locEx (O := V) (S := Out) (X {}) (some (.s [102])) 2 5 3 7 v0 y) (fun y => q.locEx (O := V) (S := Out) (X {}) (some (.s [102])) 2 5 3 7 v0 y) (by decide +kernel)
theorem locEx_wrong4 : ¬Law { fns with locEx := fun W f n c el ec => locEx_ { W with typeOf := fun _ _ => W.syntaxError } f n c el ec } := fun q => no (fun y => law.locEx (O := V) (S := Out) (X {}) (some (.s [102])) 2 5 3 7 v1 y) (fun y => q.locEx (O := V) (S := Out) (X {}) (some (.s [102])) 2 5 3 7 v1 y) (by decide +kernel)
theorem locEx_wrong5 : ¬Law { fns with locEx := fun W f n c el ec => locEx_ W f n c el ec >>= fun _ => setRaised_ W.toWorld none } := fun q => no (fun y => law.locEx (O := V) (S := Out) (X {}) (some (.s [102])) 2 5 3 7 v0 y) (fun y => q.locEx (O := V) (S := Out) (X {}) (some (.s [102])) 2 5 3 7 v0 y) (by decide +kernel)
theorem locEx_wrong6 : ¬Law { fns with locEx := fun W f n c el ec => locEx_ W f n (if c < 0 then 0 else c) el ec } := fun q => no (fun y => law.locEx (O := V) (S := Out) (X {}) (some (.s [102])) 2 (-1) 3 7 v0 y) (fun y => q.locEx (O := V) (S := Out) (X {}) (some (.s [102])) 2 (-1) 3 7 v0 y) (by decide +kernel)
theorem loc_wrong1 : ¬Law { fns with loc := fun W f n _ => locEx_ W f n (-1) n (-1) } := fun q => no (fun y => law.loc (O := V) (S := Out) (X {}) (some (.s [102])) 2 5 v0 y) (fun y => q.loc (O := V) (S := Out) (X {}) (some (.s [102])) 2 5 v0 y) (by decide +kernel)
theorem loc_wrong2 : ¬Law { fns with loc := fun W f n c => locEx_ W f n c (-1) (-1) } := fun q => no (fun y => law.loc (O := V) (S := Out) (X {}) (some (.s [102])) 2 5 v0 y) (fun y => q.loc (O := V) (S := Out) (X {}) (some (.s [102])) 2 5 v0 y) (by decide +kernel)
theorem loc_wrong3 : ¬Law { fns with loc := fun W f n c => locEx_ W f n c n c } := fun q => no (fun y => law.loc (O := V) (S := Out) (X {}) (some (.s [102])) 2 5 v0 y) (fun y => q.loc (O := V) (S := Out) (X {}) (some (.s [102])) 2 5 v0 y) (by decide +kernel)
theorem locC_wrong1 : ¬Law { fns with locC := fun W _ n c => loc_ W none n c } := fun q => no (fun y => law.locC (O := V) (S := Out) (X {}) (some [102]) 2 5 v0 y) (fun y => q.locC (O := V) (S := Out) (X {}) (some [102]) 2 5 v0 y) (by decide +kernel)
theorem locC_wrong2 : ¬Law { fns with locC := fun W f n _ => locC_ W f n (-1) } := fun q => no (fun y => law.locC (O := V) (S := Out) (X {}) (some [102]) 2 5 v0 y) (fun y => q.locC (O := V) (S := Out) (X {}) (some [102]) 2 5 v0 y) (by decide +kernel)
theorem locC_wrong3 : ¬Law { fns with locC := fun W f n c => locC_ W f c n } := fun q => no (fun y => law.locC (O := V) (S := Out) (X {}) (some [102]) 2 5 v0 y) (fun y => q.locC (O := V) (S := Out) (X {}) (some [102]) 2 5 v0 y) (by decide +kernel)
theorem locLine_wrong1 : ¬Law { fns with locLine := fun W f n => locC_ W f n 0 } := fun q => no (fun y => law.locLine (O := V) (S := Out) (X {}) (some [102]) 2 v0 y) (fun y => q.locLine (O := V) (S := Out) (X {}) (some [102]) 2 v0 y) (by decide +kernel)
theorem locLine_wrong2 : ¬Law { fns with locLine := fun W _ n => locC_ W none n (-1) } := fun q => no (fun y => law.locLine (O := V) (S := Out) (X {}) (some [102]) 2 v0 y) (fun y => q.locLine (O := V) (S := Out) (X {}) (some [102]) 2 v0 y) (by decide +kernel)
theorem locLine_wrong3 : ¬Law { fns with locLine := fun W f _ => locC_ W f 1 (-1) } := fun q => no (fun y => law.locLine (O := V) (S := Out) (X {}) (some [102]) 2 v0 y) (fun y => q.locLine (O := V) (S := Out) (X {}) (some [102]) 2 v0 y) (by decide +kernel)
theorem raise'_wrong1 : ¬Law { fns with raise' := fun W m f n c el ec => raise_ { W with syntaxError := W.syntaxWarning } m f n c el ec } := fun q => no (fun y => law.raise' (O := V) (S := Out) (X {}) (.s [109]) (some (.s [102])) 2 5 3 7 v0' y) (fun y => q.raise' (O := V) (S := Out) (X {}) (.s [109]) (some (.s [102])) 2 5 3 7 v0' y) (by decide +kernel)
theorem raise'_wrong2 : ¬Law { fns with raise' := fun W m f n c el _ => raise_ W m f n c el (-1) } := fun q => no (fun y => law.raise' (O := V) (S := Out) (X {}) (.s [109]) (some (.s [102])) 2 5 3 7 v0' y) (fun y => q.raise' (O := V) (S := Out) (X {}) (.s [109]) (some (.s [102])) 2 5 3 7 v0' y) (by decide +kernel)
theorem raise'_wrong3 : ¬Law { fns with raise' := fun W m _ n c el ec => raise_ W m none n c el ec } := fun q => no (fun y => law.raise' (O := V) (S := Out) (X {}) (.s [109]) (some (.s [102])) 2 5 3 7 v0' y) (fun y => q.raise' (O := V) (S := Out) (X {}) (.s [109]) (some (.s [102])) 2 5 3 7 v0' y) (by decide +kernel)
theorem emit_wrong1 : ¬Law { fns with emit := fun W d m f n c el ec q => emit_ W d m f n c el ec q >>= fun _ => return 0 } := fun q => no (fun y => law.emit (O := V) (S := Out) (X { warn := some (.exc 23) }) 0 (.s [109]) (.s [102]) 2 5 3 7 none v0' y) (fun y => q.emit (O := V) (S := Out) (X { warn := some (.exc 23) }) 0 (.s [109]) (.s [102]) 2 5 3 7 none v0' y) (by decide +kernel)
theorem emit_wrong2 : ¬Law { fns with emit := fun W _ m f n _ _ _ q => call_ (W.warn m f n q) >>= fun r => return (if r.isSome then 0 else -1) } := fun q => no (fun y => law.emit (O := V) (S := Out) (X { warn := some (.exc 23) }) 0 (.s [109]) (.s [102]) 2 5 3 7 none v0' y) (fun y => q.emit (O := V) (S := Out) (X { warn := some (.exc 23) }) 0 (.s [109]) (.s [102]) 2 5 3 7 none v0' y) (by decide +kernel)
theorem emit_wrong3 : ¬Law { fns with emit := fun W d m f n c el ec q => emit_ W d m f n c el ec q >>= fun r => if r = 0 then return 0 else raise_ W m (some f) n c el ec >>= fun _ => return r } := fun q => no (fun y => law.emit (O := V) (S := Out) (X { warn := some (.exc 5) }) 0 (.s [109]) (.s [102]) 2 5 3 7 none v0' y) (fun y => q.emit (O := V) (S := Out) (X { warn := some (.exc 5) }) 0 (.s [109]) (.s [102]) 2 5 3 7 none v0' y) (by decide +kernel)
theorem emit_wrong4 : ¬Law { fns with emit := fun W _ m f n c el ec _ => raise_ W m (some f) n c el ec >>= fun _ => return (-1) } := fun q => no (fun y => law.emit (O := V) (S := Out) (X { warn := some (.exc 23) }) 0 (.s [109]) (.s [102]) 2 5 3 7 none v0' y) (fun y => q.emit (O := V) (S := Out) (X { warn := some (.exc 23) }) 0 (.s [109]) (.s [102]) 2 5 3 7 none v0' y) (by decide +kernel)

/-- A line that PyErr_ProgramTextObject() finds comes without an exception, when none was set before: the sentence of the documentation, for the files of the difftest. -/
def TextQuiet : Prop := ∀ (G : Cfg) (f : V) (n : Int) (s : T) (x : V) (s' : T), s.cur = none → Gives (fns.progObj (Syn.Real.world Syn.Real.more #[] G) (some f) n) s (.ok (some x), s') → s'.cur = none
/-- The cookie utf-8 in line 1, and a byte that is no UTF-8 in line 2 -/
def badFile : Cfg := { files := [⟨[102], codes "# coding: utf-8\n#" ++ [255, 10], some (codes "utf-8")⟩] }
def loud (p : P V Out (Option V)) : Bool := match p.run 40 v0' with
  | some (.ok (some _), s) => s.cur.isSome
  | _ => false
theorem textQuiet_refuted : ¬TextQuiet := fun h => by
  have d : loud (fns.progObj (Syn.Real.world Syn.Real.more #[] badFile) (some (.s [102])) 1) = true := by decide +kernel
  unfold loud at d
  split at d
  · next x s e => rw [h badFile (.s [102]) 1 v0' x s rfl ⟨40, e⟩] at d; cases d
  · cases d

end PyLean.CoreLibs.Syn
