import PyLean.TextLibs.Gz.FileSpec

/-! What `main` of Lib/gzip.py does, step by step. -/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Gz

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb PyLean.TextLibs.Zf
open PyLean.TextLibs.Wv (B low self_ set_ lift within num unle le)

section
variable {U O α β : Type} (W : GW U O) (X : TextW U O) (V : MW U)
/-- `GzipFile(...)` with these arguments, a new object -/
def New (a : Args) (s : U) (R : Res U β) (k : Gz O → U → Prop) : Prop := Wv.Within (gzInit W a) {} s R fun _ g s => k g s
/-- A file is read, or `GzipFile.read`; the object after it goes on. -/
def ReadFrom (h : Handle O) (s : U) (R : Res U β) (k : B → Handle O → U → Prop) : Prop := match h with
  | .raw f => Then (V.read f 131072 s) R fun d s => k d (.raw f) s
  | .gz g => Wv.Within (gzRead W 131072) g s R fun d g s => k d (.gz g) s
def WriteTo (h : Handle O) (d : B) (s : U) (R : Res U β) (k : Handle O → U → Prop) : Prop := match h with
  | .raw f => Then (W.write f d s) R fun _ s => k (.raw f) s
  | .gz g => Wv.Within (gzWrite W (.ok d)) g s R fun _ g s => k (.gz g) s
/-- `close` is left out for the standard file with the number. -/
def CloseIt (std : Nat) (h : Handle O) (s : U) (R : Res U β) (k : U → Prop) : Prop := match h with
  | .raw f => if f = std then k s else Then (W.close f s) R fun _ s => k s
  | .gz g => Wv.Within (gzClose W) g s R fun _ _ s => k s
theorem read_iff (h : Handle O) (s : U) (R : Res U β) (k : B × Handle O → U → Prop) : Then (hRead W V h 131072 s) R k ↔ ReadFrom W V h s R fun d h s => k (d, h) s := by
  cases h <;> simp only [hRead, ReadFrom] <;> ways []
theorem write_iff (h : Handle O) (d : B) (s : U) (R : Res U β) (k : Handle O → U → Prop) : Then (hWrite W h d s) R k ↔ WriteTo W h d s R k := by
  cases h <;> simp only [hWrite, WriteTo] <;> ways []
theorem close_iff (std : Nat) (h : Handle O) (s : U) (R : Res U β) (k : U → Prop) : (if isRaw std h = false then Then (hClose W h s) R (fun _ s => k s) else k s) ↔ CloseIt W std h s R k := by
  cases h with
  | raw f =>
    by_cases h : f = std
    · rw [if_neg (by simp [isRaw, h])]; simp only [CloseIt, h, if_true]
    · rw [if_pos (by simp [isRaw, h])]; simp only [CloseIt, h, if_false, hClose]
  | gz g => rw [if_pos (by rfl)]; simp only [CloseIt, hClose]; ways []
/-- Pieces of up to 131072 bytes go from one to the other until one is empty. `again` is the rest of the loop. -/
def CopySteps (again : Handle O → Handle O → M U (Handle O × Handle O)) : Handle O × Handle O → U → Res U (Handle O × Handle O) → Prop := fun a s R =>
  ReadFrom W V a.1 s R fun d f s => if d = [] then Ret R (f, a.2) s else WriteTo W a.2 d s R fun g s => Then (again f g s) R (Ret R)
theorem copy_only (k : Nat) : Only (CopySteps W V (copy W V k)) fun a => copy W V (k + 1) a.1 a.2 := by
  intro a s R
  rw [then_run]; simp only [copy, CopySteps]; ways [read_iff, write_iff]
  exact Iff.rfl
/-- To decompress: `-` is the standard input read by a GzipFile, and the standard output; else the name must end in `.gz`; it is opened by `open` of this module, and then the name without the end by the builtin, to write. To compress: `-` is the standard input, and a GzipFile of the level over the standard output, with an empty name; else the file is opened to read, and then the name with `.gz` by `open` of this module,
always with the level 6: the level is only used for `-`. -/
def EndsSteps (level : Int) (dec : Bool) : T → U → Res U (Handle O × Handle O) → Prop := fun arg s R =>
  if dec = true then
    if arg = [45] then New W { filename := some (.str []), mode := some rb, level := 6, file := some 0 } s R fun g s => Ret R (.gz g, .raw 1) s
    else if arg.drop (arg.length - 3) ≠ [46, 103, 122] then Err R (.named "SystemExit" (Zf.str (cs "filename doesn't end in .gz: " ++ UnicodeObj.unicodeRepr arg))) s
    else Then (opened W X arg rb 6 s) R fun f s => Then (W.openF (.str (arg.take (arg.length - 3))) wb s) R fun g s => Ret R (f, .raw g) s
  else if arg = [45] then New W { filename := some (.str []), mode := some wb, level := level, file := some 1 } s R fun g s => Ret R (.raw 0, .gz g) s
  else Then (W.openF (.str arg) rb s) R fun f s => Then (opened W X (arg ++ [46, 103, 122]) wb 6 s) R fun g s => Ret R (.raw f, g) s
theorem ends_only (level : Int) (dec : Bool) : Only (EndsSteps W X level dec) (ends W X level dec) := by
  intro arg s R
  rw [then_run]; simp only [ends, EndsSteps, New, show cs ".gz" = [46, 103, 122] from by decide]; ways []
/-- `open` of this module with a mode that has no t gives a GzipFile of the name, the mode and the level. -/
def OpenedSpec (f : T → T → Int → M U (Handle O)) : Prop := ∀ n mode level, 116 ∉ mode → ∀ s R, R = f n mode level s ↔ New W { filename := some (.str n), mode := some mode, level := level } s R fun g s => Ret R (.gz g) s
theorem opened_proven : OpenedSpec W (opened W X) := by
  intro n mode level h s R
  have hf : mode.filter (· ≠ 116) = mode := List.filter_eq_self.2 fun c hc => by simp only [ne_eq, decide_eq_true_eq]; rintro rfl; exact h hc
  rw [then_run]; simp only [opened, gzOpen, New, List.contains_eq_mem, h, decide_false, Bool.false_eq_true, if_false, ne_eq, not_true, hf]; ways []
/-- One argument: the two files, the copy, and then the output is closed before the input, each unless it is a standard file. After an exception nothing is closed. -/
def OneSteps (fuel : Nat) (level : Int) (dec : Bool) : T → U → Res U Unit → Prop := fun arg s R =>
  Then (ends W X level dec arg s) R fun a s => Then (copy W V fuel a.1 a.2 s) R fun a s => CloseIt W 1 a.2 s R fun s => CloseIt W 0 a.1 s R fun s => Ret R () s
theorem one_only (fuel : Nat) (level : Int) (dec : Bool) : Only (OneSteps W X V fuel level dec) (oneArg W X V fuel level dec) := by
  intro arg s R
  rw [then_run]; simp only [oneArg, OneSteps]; ways []
  refine then_congr fun a s => then_congr fun a s => ?_
  simp only [← close_iff]
def EachSteps (fuel : Nat) (level : Int) (dec : Bool) : List T → U → Res U Unit → Prop
  | [], s, R => Ret R () s
  | a :: r, s, R => Then (oneArg W X V fuel level dec a s) R fun _ s => EachSteps fuel level dec r s R
theorem each_only (fuel : Nat) (level : Int) (dec : Bool) : Only (EachSteps W X V fuel level dec) (each W X V fuel level dec)
  | [], s, R => Iff.rfl
  | a :: r, s, R => by
    rw [then_run]; simp only [each, EachSteps]; ways []
    exact then_congr fun _ s => (each_only fuel level dec r s R).trans then_run
/-- The parser gets the text and four options: `--fast`, `--best` and `-d`, of which one may be given, and the files, `-` if there is none. The level is 1 for `--fast`, 9 for `--best`, else 6. Each file is done in turn. -/
def MainSteps (fuel : Nat) : U → Res U Unit → Prop := fun s R =>
  Then (V.parse (cs "A simple command line interface for the `gzip` module: act like `gzip`, but do not delete the input file.") [
    { names := [cs "--fast"], action := cs "store_true", help := cs "compress faster", group := true }, { names := [cs "--best"], action := cs "store_true", help := cs "compress better", group := true },
    { names := [cs "-d", cs "--decompress"], action := cs "store_true", help := cs "act like `gunzip` instead of `gzip`", group := true }, { names := [cs "args"], nargs := cs "*", default := [cs "-"], metavar := cs "file" }] s) R fun a s =>
  EachSteps W X V fuel (match a.fast, a.best with | true, _ => 1 | false, true => 9 | false, false => 6) a.decompress a.args s R
theorem main_only (fuel : Nat) : Only (fun (_ : Unit) => MainSteps W X V fuel) fun _ => main W X V fuel := by
  intro _ s R
  rw [then_run]; simp only [main, MainSteps, about, opts]; ways []
  refine then_congr fun a s => ?_
  rw [each_only W X V]
  cases a.fast <;> cases a.best <;> exact then_run
end
end PyLean.TextLibs.Gz
