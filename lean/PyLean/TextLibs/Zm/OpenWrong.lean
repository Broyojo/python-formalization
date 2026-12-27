import PyLean.TextLibs.Zm.Toy

/-! Wrong functions for opening an archive, its small methods and reading; each is refuted by one call. -/

set_option linter.deprecated false
namespace PyLean.TextLibs.Zm

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb PyLean.TextLibs.Zf
open PyLean.TextLibs.Wv (B low self_ set_ lift within)
open PyLean.UnicodeObj (unicodeRepr)

local macro "bad" h:term "," a:term "," s:term : term => `(Only.wrong $h $a $s (by decide +kernel))
local macro "no" h:term : term => `(absurd $h (by decide +kernel))
abbrev IA := InitArgs T
def ia (mode : T) (o : Bool := true) : IA := { file := if o = true then .obj 5 else .name (cs "f"), mode }
def e0 (d : B := []) : Zip × Fl := ({}, fl d)
/-- `__init__`: a file that is given is closed at the end; the level is lost; the encoding is allowed for writing; the count of users starts at 0; a new archive has nothing to write at the end; `strict_timestamps` is always true; the name is not kept. -/
theorem init_wrong : ¬Only (InitSteps zw) (fun a => do zInit zw a; set_ fun z => { z with passed := false }) ∧
    ¬Only (InitSteps zw) (fun a => zInit zw { a with level := none }) ∧ ¬Only (InitSteps zw) (fun a => zInit zw { a with menc := none }) ∧
    ¬Only (InitSteps zw) (fun a => do zInit zw a; set_ fun z => { z with refCnt := 0 }) ∧ ¬Only (InitSteps zw) (fun a => do zInit zw a; set_ fun z => { z with didModify := false }) ∧
    ¬Only (InitSteps zw) (fun a => do zInit zw a; set_ fun z => { z with strict := true }) ∧ ¬Only (InitSteps zw) (fun a => do zInit zw a; set_ fun z => { z with filename := none }) :=
  ⟨bad init_only zw, ia (cs "r"), e0 one, bad init_only zw, { ia (cs "w") with level := some 3 }, e0, bad init_only zw, { ia (cs "w") with menc := some [97] }, e0, bad init_only zw, ia (cs "w"), e0, bad init_only zw, ia (cs "x"), e0,
    bad init_only zw, { ia (cs "w") with strict := false }, e0, bad init_only zw, ia (cs "w") false, e0⟩
/-- The first mode only; every exception; and `a` never makes a file. -/
theorem open_wrong : ¬OpenSpec (zw { fail := ["open"] }) (fun mode t => (zw { fail := ["open"] }).openF t ((modeDict.lookup mode).getD [])) ∧ ¬OpenSpec (zw { fail := ["open"] }) (fun mode t => openLoop (zw { fail := ["open"] }) t 1 ((modeDict.lookup mode).getD [])) ∧
    ¬OpenSpec (zw { fail := ["open"] }) (fun mode t => if mode = cs "a" then openLoop (zw { fail := ["open"] }) t 4 (cs "wb") else openLoop (zw { fail := ["open"] }) t 4 ((modeDict.lookup mode).getD [])) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  all_goals
    have h1 := (h (cs "a") (by decide) [102] (fl []) _).2 rfl
    have h2 := (open_proven (zw { fail := ["open"] }) (cs "a") (by decide) [102] (fl []) _).1 h1
    exact absurd h2 (by decide +kernel)
/-- `_RealGetContents`: the comment is lost; the directory is not where it begins; the last entry has no end; the names are not kept; the count of the end record is believed. -/
theorem contents_wrong : ¬Only (ContentsSteps zw) (fun _ => do let z ← self_; realGet zw; set_ fun y => { y with comment := z.comment }) ∧ ¬Only (ContentsSteps zw) (fun _ => do realGet zw; set_ fun z => { z with startDir := 0 }) ∧
    ¬Only (ContentsSteps zw) (fun _ => do realGet zw; setObj 0 fun i => { i with endOffset := none }) ∧ ¬Only (ContentsSteps zw) (fun _ => do realGet zw; set_ fun z => { z with names := [] }) ∧
    ¬Only (ContentsSteps zw) (fun _ => tryX (realGet zw) fun e => if e.className = "BadZipFile" then some (pure ()) else none) :=
  let s : Zip × Fl := ({ fp := some (.raw 5), comment := [7] }, fl one)
  ⟨bad contents_only zw, (), s, bad contents_only zw, (), s, bad contents_only zw, (), s, bad contents_only zw, (), s, bad contents_only zw, (), ({ fp := some (.raw 5) }, fl [1, 2])⟩
/-- `__repr__`: no mode; the name of the file also if a file was given; a closed archive like an open one. -/
theorem repr_wrong : ¬Only (ReprSteps zw) (fun c => do let _ ← zRepr zw c; return cs "<" ++ c ++ cs ">") ∧ ¬Only (ReprSteps zw) (fun c => do let z ← self_; set_ fun y => { y with passed := false }; let r ← zRepr zw c; set_ fun y => { y with passed := z.passed }; return r) ∧
    ¬Only (ReprSteps zw) (fun c => do let z ← self_; if z.fp = none then return cs "<" ++ c ++ cs ">" else zRepr zw c) :=
  ⟨bad repr_only zw, [90], ro, bad repr_only zw, [90], ro, bad repr_only zw, [90], e0⟩
/-- `namelist`: the names of the dict, each once; the original names; `infolist`: the last entry of each name; a copy that is empty; `comment`: empty; it is lost; `__enter__`: the archive is changed. -/
theorem asks_wrong : ¬AsksSpec (U := Fl) (do return (← self_).names.map (·.1)) infolist getComment zEnter ∧ ¬AsksSpec (U := Fl) (do let z ← self_; return z.files.map fun r => (z.obj r).orig) infolist getComment zEnter ∧ ¬AsksSpec (U := Fl) (pure []) infolist getComment zEnter ∧
    ¬AsksSpec (U := Fl) namelist (do return (← self_).names.map (·.2)) getComment zEnter ∧ ¬AsksSpec (U := Fl) namelist (do let z ← self_; set_ fun z => { z with files := [] }; return z.files) getComment zEnter ∧ ¬AsksSpec (U := Fl) namelist (pure []) getComment zEnter ∧
    ¬AsksSpec (U := Fl) namelist infolist (pure []) zEnter ∧ ¬AsksSpec (U := Fl) namelist infolist (do let z ← self_; set_ fun z => { z with comment := [] }; return z.comment) zEnter ∧ ¬AsksSpec (U := Fl) namelist infolist (do let z ← self_; return z.comment.take 1) zEnter ∧
    ¬AsksSpec (U := Fl) namelist infolist getComment (set_ fun z => { z with refCnt := z.refCnt + 1 }) :=
  let s : Zip × Fl := ({ objs := [{ name := [97], orig := [98] }, { name := [97] }], files := [0, 1], names := [([97], 1)], comment := [1, 2] }, fl [])
  ⟨fun h => no (h s).1, fun h => no (h s).1, fun h => no (h s).1, fun h => no (h s).2.1, fun h => no (h s).2.1, fun h => no (h s).2.1, fun h => no (h s).2.2.1, fun h => no (h s).2.2.1, fun h => no (h s).2.2.1, fun h => no (h s).2.2.2⟩
/-- `getinfo`: the first entry of the name; without the quotes; a missing name is the first entry. -/
theorem getinfo_wrong : ¬GetinfoSpec (U := Fl) (fun n => do let z ← self_; match z.files.find? (fun r => (z.obj r).name = n) with | some r => return r | none => getinfo n) ∧
    ¬GetinfoSpec (U := Fl) (fun n => tryX (getinfo n) fun _ => some (raise (.keyError (str n)))) ∧ ¬GetinfoSpec (U := Fl) (fun n => tryX (getinfo n) fun _ => some (pure 0)) :=
  let s : Zip × Fl := ({ objs := [{ name := [97] }, { name := [97] }], files := [0, 1], names := [([97], 1)] }, fl [])
  ⟨fun h => no (h [97] s).1 1 (by decide), fun h => no (h [98] s).2 (by decide), fun h => no (h [98] s).2 (by decide)⟩
/-- `setpassword`: nothing for a false one; empty bytes are kept; no check of the type. -/
theorem setpwd_wrong : ¬SetpwdSpec (U := Fl) (fun p => if p.truth = false then pure () else setpassword p) ∧ ¬SetpwdSpec (U := Fl) (fun p => match p with | .bytes b => set_ fun z => { z with pwd := some b } | p => setpassword p) ∧
    ¬SetpwdSpec (U := Fl) (fun p => tryX (setpassword p) fun _ => some (pure ())) :=
  let s : Zip × Fl := ({ pwd := some [1] }, fl [])
  ⟨fun h => no (h s).2.1 .none_ rfl, fun h => no (h s).2.1 (.bytes []) rfl, fun h => no (h s).2.2 [120]⟩
/-- `comment = ...`: nothing is to be written then; the type is not checked; no warning; it is not cut. -/
theorem setComment_wrong : ¬Only (SetCommentSteps zw) (fun c => do let z ← self_; setComment zw c; set_ fun y => { y with didModify := z.didModify }) ∧ ¬Only (SetCommentSteps zw) (fun c => match c with | .inl _ => pure () | c => setComment zw c) ∧
    ¬Only (SetCommentSteps zw) (fun c => match c with | .inr b => setComment zw (.inr (b.take 65535)) | c => setComment zw c) ∧ ¬Only (SetCommentSteps zw) (fun c => match c with | .inr b => do set_ fun z => { z with comment := b, didModify := true } | c => setComment zw c) :=
  ⟨bad setComment_only zw, .inr [1], ro, bad setComment_only zw, .inl [120], ro, bad setComment_only zw, .inr (List.replicate 65536 1), ro, bad setComment_only zw, .inr (List.replicate 65536 1), ro⟩
def say1 (t : T) : M Fl Unit := lt "out" t (yes ()) []
/-- `printdir`: the head only; the first member only; the original name; the size in the archive. -/
theorem dir_wrong : ¬Only (DirSteps say1) (fun _ => do let z ← self_; set_ fun y => { y with files := [] }; printdir say1; set_ fun y => { y with files := z.files }) ∧
    ¬Only (DirSteps say1) (fun _ => do let z ← self_; set_ fun y => { y with files := y.files.take 1 }; printdir say1; set_ fun y => { y with files := z.files }) ∧
    ¬Only (DirSteps say1) (fun _ => do let z ← self_; set_ fun y => { y with objs := y.objs.map fun i => { i with name := i.orig } }; printdir say1; set_ fun y => { y with objs := z.objs }) ∧
    ¬Only (DirSteps say1) (fun _ => do let z ← self_; set_ fun y => { y with objs := y.objs.map fun i => { i with fsize := i.csize } }; printdir say1; set_ fun y => { y with objs := z.objs }) :=
  let i : Info := { name := [97], orig := [98], date := [2020, 1, 2, 3, 4, 5], fsize := 7, csize := 3 }
  let s : Zip × Fl := ({ objs := [i, i], files := [0, 1] }, fl [])
  ⟨bad dir_only say1, (), s, bad dir_only say1, (), s, bad dir_only say1, (), s, bad dir_only say1, (), s⟩
/-- An archive whose member `a` has a crc that is wrong -/
def spoilt : Zip × Fl := let s := ro; ({ s.1 with objs := s.1.objs.map fun i => { i with crc := some 9 } }, s.2)
/-- `testzip`: None always; the last bad one; the name of the first member; a bad file raises. -/
theorem test_wrong : ¬Only (fun (_ : Unit) s R => TestSteps zw 9 s.1.files s R) (fun _ => pure none) ∧ ¬Only (fun (_ : Unit) s R => TestSteps zw 9 s.1.files s R) (fun _ => do let _ ← testzip zw 9; return (((← self_).objs.map (·.name)).head?)) ∧
    ¬Only (fun (_ : Unit) s R => TestSteps zw 9 s.1.files s R) (fun _ => do match ← testzip zw 9 with | some n => raise (badZip (str n)) | none => return none) :=
  ⟨bad test_only zw 9, (), spoilt, bad test_only zw 9, (), ro, bad test_only zw 9, (), spoilt⟩
/-- `read`: the reader stays open, so the archive has one user more; the bytes of the archive, not of the member; the password is not passed on. -/
theorem read_wrong : ¬Only (ReadSteps zw 9) (fun a => do let r ← zRead zw 9 a.1 a.2; set_ fun z => { z with refCnt := z.refCnt + 1 }; return r) ∧ ¬Only (ReadSteps zw 9) (fun a => do let r ← zRead zw 9 a.1 a.2; return r.take 1) ∧
    ¬Only (ReadSteps zw 9) (fun a => zRead zw 9 a.1 .none_) :=
  let s := ro
  ⟨bad zRead_only zw 9, (.name [97], .none_), s, bad zRead_only zw 9, (.name [97], .none_), s, bad zRead_only zw 9, (.info 0, .bytes [1]), ({ s.1 with objs := s.1.objs.map fun i => { i with flags := 1 } }, s.2)⟩
/-- `open` for reading: also while a writer is open; the archive has no user more; the place is that of the directory; after a failure the count stays; the password of the archive is not used. -/
theorem openR_wrong : ¬Only (OpenSteps zw) (fun a => do let z ← self_; set_ fun y => { y with writing := false }; let r ← openR zw a.1 a.2; set_ fun y => { y with writing := z.writing }; return r) ∧
    ¬Only (OpenSteps zw) (fun a => do let r ← openR zw a.1 a.2; set_ fun z => { z with refCnt := z.refCnt - 1 }; return r) ∧ ¬Only (OpenSteps zw) (fun a => do let r ← openR zw a.1 a.2; return { r with sh := { r.sh with pos := r.sh.pos + 1 } }) ∧
    ¬Only (OpenSteps zw) (fun a => tryX (openR zw a.1 a.2) fun e => some (do set_ fun z => { z with refCnt := z.refCnt + 1 }; raise e)) ∧
    ¬Only (OpenSteps zw) (fun a => do let z ← self_; set_ fun y => { y with pwd := none }; finallyX (openR zw a.1 a.2) (set_ fun y => { y with pwd := z.pwd })) :=
  let s := ro
  ⟨bad openR_only zw, (.name [97], .none_), ({ s.1 with writing := true }, s.2), bad openR_only zw, (.name [97], .none_), s, bad openR_only zw, (.name [97], .none_), s, bad openR_only zw, (.name [98], .none_), s,
    bad openR_only zw, (.info 0, .none_), ({ s.1 with pwd := some [1], objs := s.1.objs.map fun i => { i with flags := 1 } }, s.2)⟩
/-- `open` with any mode: any mode; a password for writing is not refused; `force_zip64` is not passed on; the method of the archive is not used; `pwd` is not passed on. -/
theorem any_wrong : ¬Only (AnySteps zw) (fun a => zOpen zw a.1 (if a.2.1 = cs "r" then cs "r" else cs "w") a.2.2.1 a.2.2.2) ∧ ¬Only (AnySteps zw) (fun a => zOpen zw a.1 a.2.1 (if a.2.1 = cs "w" then .none_ else a.2.2.1) a.2.2.2) ∧
    ¬Only (AnySteps zw) (fun a => zOpen zw a.1 a.2.1 a.2.2.1 false) ∧ ¬Only (AnySteps zw) (fun a => do let z ← self_; set_ fun y => { y with compression := 0 }; let r ← zOpen zw a.1 a.2.1 a.2.2.1 a.2.2.2; set_ fun y => { y with compression := z.compression }; return r) ∧
    ¬Only (AnySteps zw) (fun a => zOpen zw a.1 a.2.1 (if a.2.1 = cs "r" then .none_ else a.2.2.1) a.2.2.2) :=
  let s := ro
  ⟨bad any_only zw, (.name [97], cs "U", .none_, false), wo, bad any_only zw, (.name [97], cs "w", .bytes [1], false), wo, bad any_only zw, (.name [97], cs "w", .none_, true), wo,
    bad any_only zw, (.name [97], cs "w", .none_, false), ({ (wo).1 with compression := 8 }, (wo).2), bad any_only zw, (.info 0, cs "r", .bytes [1], false), ({ s.1 with objs := s.1.objs.map fun i => { i with flags := 1 } }, s.2)⟩
/-- `_fpclose`: a file that was given is closed; nobody closes the file; no assertion. -/
theorem fpClose_wrong : ¬Only (FpCloseSteps zw) (fun f => do let z ← self_; set_ fun y => { y with passed := false }; fpclose zw f; set_ fun y => { y with passed := z.passed }) ∧ ¬Only (FpCloseSteps zw) (fun _ => set_ fun z => { z with refCnt := z.refCnt - 1 }) ∧
    ¬Only (FpCloseSteps zw) (fun f => tryX (fpclose zw f) fun _ => some (pure ())) :=
  ⟨bad fpClose_only zw, .raw 5, ({ refCnt := 1, passed := true }, fl []), bad fpClose_only zw, .raw 5, ({ refCnt := 1 }, fl []), bad fpClose_only zw, .raw 5, e0⟩
end PyLean.TextLibs.Zm
