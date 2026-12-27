import PyLean.TextLibs.Tar.ReadWrong

/-! Wrong functions for how an archive is opened: none fulfils the statement. -/

set_option linter.unusedVariables false
set_option maxRecDepth 40000
namespace PyLean.TextLibs.Taf.Rw

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Ta PyLean.TextLibs.Taf
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B low self_ set_ lift)
open PyLean.TextLibs.Sh (Only Ret Err)

def C0 : Cls := { cls := cs "TarFile", fmt := 2, dereference := false, ignoreZeros := false, encoding := L1, debug := 0, errorlevel := 1 }
abbrev Mk := Maker Wd Nat
abbrev MW := M Wd (Taf.TF Nat)
def oa (n : String) (mode : String) (f : Option Nat := none) (k : Kw := {}) : Cls × Nat × OA Nat := (C0, 3, some (cs n), cs mode, f, k)
def initF (W : CompW Wd Nat) : Mk := fun a => construct W a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2
/-- With other arguments -/
def re (f : Mk) (g : OA Nat → OA Nat) : Mk := fun a => f (a.1, a.2.1, g a.2.2)
def aft (f : Mk) (g : Taf.TF Nat → Taf.TF Nat) : Mk := fun a => do let t ← f a; return g t
def wd (b : B := []) (pos : Nat := 0) : Wd := { data := b, pos := pos }
abbrev tb : CompW Wd Nat := tw [("write", E1)]
abbrev tr (e : PyExc) : CompW Wd Nat := tw [("read", e)]
/-- A maker that closes the file 3 after an exception -/
def shut (W : CompW Wd Nat) (f : Mk) : Mk := fun a => catch_ (fun _ => true) (f a) fun e => do W.close 3; raise e
/-- `__init__`: an archive that is not there refused in mode a; the name as it is given; the offset from 0; a file that was given closed after an exception; the file left open after an exception; pax_headers also for GNU; the global header not counted; a keyword that nobody knows dropped; a file that was given taken for its own; the first member not kept -/
theorem init_wrong : (¬InitSpec tw fun a => (if a.2.2.2.1 = cs "a" ∧ a.2.2.1 = some (cs "gone") then raise E1 else initF tw a : MW)) ∧ (¬InitSpec tw (aft (initF tw) fun t => { t with name := t.name.map (·.drop 3) })) ∧ (¬InitSpec tw (aft (initF tw) fun t => { t with offset := 0 })) ∧ (¬InitSpec (tr E1) (shut (tr E1) (initF (tr E1)))) ∧
    (¬InitSpec (tr E1) fun a u => let r := initF (tr E1) a u; (r.1, { r.2 with log := r.2.log.filter (·.head? ≠ some (cs "close")) })) ∧ (¬InitSpec tw fun a => aft (initF tw) (fun t => { t with pax := a.2.2.2.2.2.pax.getD [] }) a) ∧ (¬InitSpec tw (aft (initF tw) fun t => if t.pax = [] then t else { t with offset := 0 })) ∧
    (¬InitSpec tw (re (initF tw) fun a => (a.1, a.2.1, a.2.2.1, { a.2.2.2 with preset := none }))) ∧ (¬InitSpec tw (aft (initF tw) fun t => { t with ext := false })) ∧ ¬InitSpec tw (aft (initF tw) fun t => { t with first := none }) :=
  ⟨ko init_spec, oa "gone" "a", wd z512, ko init_spec, oa "n" "w", wd, ko init_spec, oa "n" "w" (some 3), wd [] 7, ko init_spec, oa "n" "r" (some 3), wd, ko init_spec, oa "n" "r", wd, ko init_spec, oa "n" "w" none { fmt := some 1, pax := some [(cs "a", cs "b")] }, wd, ko init_spec, oa "n" "w" none { pax := some [(cs "a", cs "b")] }, wd,
    ko init_spec, oa "n" "w" none { preset := some none }, wd, ko init_spec, oa "n" "w" (some 3), wd, ko init_spec, oa "n" "r", wd z512⟩
def taroF (W : CompW Wd Nat) : Mk := fun a => taropen W a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2
/-- `taropen`: x refused; the mode r always; the keywords dropped -/
theorem taropen_wrong : (¬TaropenSpec tw fun a => (if a.2.2.2.1 = cs "x" then raise badMode3 else taroF tw a : MW)) ∧ (¬TaropenSpec tw (re (taroF tw) fun a => (a.1, cs "r", a.2.2))) ∧ ¬TaropenSpec tw (re (taroF tw) fun a => (a.1, a.2.1, a.2.2.1, {})) :=
  ⟨ko taropen_spec, oa "n" "x", wd, ko taropen_spec, oa "n" "w", wd, ko taropen_spec, oa "n" "w" none { fmt := some 0 }, wd⟩
/-- The file of an archive that was opened for a compression left as not its own; the file not closed after an exception; the ReadError also for writing -/
def ext1 (f : Mk) : Mk := aft f fun t => { t with ext := true }
def open1 (f : Mk) : Mk := fun a u => let r := f a u; (r.1, { r.2 with log := r.2.log.filter (·.head? ≠ some (cs "close")) })
def read1 (f : Mk) : Mk := fun a => catch_ (fun e => e == E1) (f a) fun _ => raise (readErr "not a gzip file")
def gzF (W : CompW Wd Nat) : Mk := fun a => gzopen W a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2
def bz2F (W : CompW Wd Nat) : Mk := fun a => bz2open W a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2
def xzF (W : CompW Wd Nat) : Mk := fun a => xzopen W a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2
def zstF (W : CompW Wd Nat) : Mk := fun a => zstopen W a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2
def lev (n : Int) (a : OA Nat) : OA Nat := (a.1, a.2.1, a.2.2.1, { a.2.2.2 with compresslevel := some (a.2.2.2.compresslevel.getD n) })
abbrev pw : CompW Wd Nat := tw [("gzip", E1), ("bz2", E1), ("xz", E1), ("zst", E1)]
theorem gz_wrong : (¬GzSpec tw (ext1 (gzF tw))) ∧ (¬GzSpec (tr E1) (open1 (gzF (tr E1)))) ∧ (¬GzSpec pw (read1 (gzF pw))) ∧ (¬GzSpec tw (re (gzF tw) (lev 9))) ∧ ¬GzSpec tw fun a => (if a.2.2.2.1 = cs "a" then taroF tw a else gzF tw a : MW) :=
  ⟨ko gz_spec, oa "n" "w", wd, ko gz_spec, oa "n" "r", wd, ko gz_spec, oa "n" "r", wd, ko gz_spec, oa "n" "w", wd, ko gz_spec, oa "n" "a", wd z512⟩
theorem bz2_wrong : (¬Bz2Spec tw (ext1 (bz2F tw))) ∧ (¬Bz2Spec (tr E1) (open1 (bz2F (tr E1)))) ∧ (¬Bz2Spec pw (read1 (bz2F pw))) ∧ (¬Bz2Spec tw (re (bz2F tw) (lev 6))) ∧ ¬Bz2Spec tw (re (bz2F tw) fun a => (a.1, a.2.1, none, a.2.2.2)) :=
  ⟨ko bz2_spec, oa "n" "w", wd, ko bz2_spec, oa "n" "r", wd, ko bz2_spec, oa "n" "r" (some 3), wd, ko bz2_spec, oa "n" "w", wd, ko bz2_spec, oa "n" "w" (some 3), wd⟩
/-- An OSError is a ReadError for gzip and bzip2 only. -/
theorem xz_wrong : (¬XzSpec tw (ext1 (xzF tw))) ∧ (¬XzSpec (tr E1) (open1 (xzF (tr E1)))) ∧ (¬XzSpec (tr E1) (read1 (xzF (tr E1)))) ∧ ¬XzSpec tw (re (xzF tw) fun a => (a.1, a.2.1, a.2.2.1, { a.2.2.2 with preset := some (some 6) })) :=
  ⟨ko xz_spec, oa "n" "w", wd, ko xz_spec, oa "n" "r", wd, ko xz_spec, oa "n" "r", wd, ko xz_spec, oa "n" "w", wd⟩
/-- The last closes the file after a KeyboardInterrupt too, as the other three do. -/
theorem zst_wrong : (¬ZstSpec tw (ext1 (zstF tw))) ∧ (¬ZstSpec (tr E1) (open1 (zstF (tr E1)))) ∧ (¬ZstSpec tw (re (zstF tw) fun a => (a.1, a.2.1, a.2.2.1, { a.2.2.2 with level := some (some 3) }))) ∧ ¬ZstSpec (tr KI) fun a => catch_ (fun e => e == KI) (zstF (tr KI) a) fun e => (do (tr KI).close 5; raise e : MW) :=
  ⟨ko zst_spec, oa "n" "w", wd, ko zst_spec, oa "n" "r", wd, ko zst_spec, oa "n" "w", wd, ko zst_spec, oa "n" "r", wd⟩
def opF (W : CompW Wd Nat) (b : Int) : Mk := fun a => openTar W a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 b a.2.2.2.2.2
macro "kp" a:term "," s:term : term => `(fun H => Only.wrong (open_spec 512) $a $s (by decide +kernel) (H 512))
/-- `open`: only tar is tried for r; the file not put back between; 'r:' as 'r'; no type as gz; the last ':' for the cut; an unknown type as tar; 'a|' let through; the bufsize not given on; nothing to open with an empty name although there is a file -/
theorem open_wrong : (¬OpenSpec tw fun b a => (if a.2.2.2.1 = cs "r" then taroF tw a else opF tw b a : MW)) ∧ (¬OpenSpec tw fun b => (fun a u => let r := opF tw b a u; (r.1, { r.2 with log := r.2.log.filter (·.head? ≠ some (cs "seek")) }) : Mk)) ∧ (¬OpenSpec tw fun b => re (opF tw b) fun a => (a.1, if a.2.1 = cs "r:" then cs "r" else a.2.1, a.2.2)) ∧
    (¬OpenSpec tw fun b => re (opF tw b) fun a => (a.1, if a.2.1 = cs "w:" then cs "w:gz" else a.2.1, a.2.2)) ∧ (¬OpenSpec tw fun b => re (opF tw b) fun a => (a.1, if a.2.1 = cs "w:zip" then cs "w:" else a.2.1, a.2.2)) ∧ (¬OpenSpec tw fun b => re (opF tw b) fun a => (a.1, if a.2.1 = cs "a|" then cs "a" else a.2.1, a.2.2)) ∧
    (¬OpenSpec tw fun b => opF tw 10240) ∧ ¬OpenSpec tw fun b a => (if a.2.2.1 = some [] then raise (.valueError "nothing to open") else opF tw b a : MW) :=
  ⟨kp oa "n" "r" (some 3), wd, kp oa "n" "r" (some 3), wd, kp oa "n" "r:", wd, kp oa "n" "w:", wd, kp oa "n" "w:zip", wd, kp oa "n" "a|", wd z512, kp oa "n" "w|", wd, kp oa "" "w" (some 3), wd⟩
def isF (W : CompW Wd Nat) (a : Cls × Nat × (Nat ⊕ T)) : M Wd Bool := isTarfile W a.1 a.2.1 a.2.2
/-- `is_tarfile`: a file not put back; an OSError as False; a TarError let through; always False for a file; the archive of a name not closed -/
theorem isTar_wrong : (¬IsTarSpec tw fun a u => let r := isF tw a u; (r.1, { r.2 with pos := 9 })) ∧ (¬IsTarSpec (tw [("open", E1)]) fun a => catch_ (fun e => e == E1) (isF (tw [("open", E1)]) a) fun _ => return false) ∧ (¬IsTarSpec tw fun a => (do let t ← firstOpen tw a.1 a.2.1 a.2.2; onNew t (close tw.toFileW) fun _ _ => true : M Wd Bool)) ∧ (¬IsTarSpec tw fun a => match a.2.2 with | .inl _ => pure false | _ => isF tw a) ∧
    ¬IsTarSpec tw fun a => catch_ (fun e => e.className ∈ tarErrs) (do let _ ← firstOpen tw a.1 a.2.1 a.2.2; return true) fun _ => return false :=
  ⟨ko isTar_spec, (C0, 3, .inl 3), wd z512, ko isTar_spec, (C0, 3, .inr (cs "n")), wd, ko isTar_spec, (C0, 3, .inr (cs "n")), wd, ko isTar_spec, (C0, 3, .inl 3), wd z512, ko isTar_spec, (C0, 3, .inr (cs "n")), wd z512⟩
/-- `__getattr__`: no warning; every name; the warning also for other names -/
theorem moduleAttr_wrong : (¬ModuleAttrSpec tw fun n => (if n = cs "version" then return cs "0.9.0" else moduleAttr tw n : M Wd T)) ∧ (¬ModuleAttrSpec tw fun _ => moduleAttr tw (cs "version")) ∧ ¬ModuleAttrSpec tw fun n => (if n = cs "version" then moduleAttr tw n else (do tw.deprecated; moduleAttr tw n) : M Wd T) :=
  ⟨ko moduleAttr_spec, cs "version", wd, ko moduleAttr_spec, cs "x", wd, ko moduleAttr_spec, cs "x", wd⟩
end PyLean.TextLibs.Taf.Rw
