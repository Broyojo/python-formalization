import PyLean.TextLibs.Pm.ArchWrong

/-! Lib/platform.py: win32_is_iot, win32_edition, the six functions that read a field of uname(), the seven that read a part of _sys_version(), and __getattr__

uname, _sys_version and win32_edition are calls under their names here, which may give or raise anything. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Po
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sv

/-! ### win32_is_iot (:384-385) and win32_edition (:387-400) -/
def isIot : M V := do let e ← call "win32_edition"; Xs.inM e (Dt.tupleV [st "IoTUAP", st "NanoServer", st "WindowsCoreHeadless", st "IoTEdgeOS"])
def IsIotAt (w : World) (s : S) (y : R V) : Prop := On (w.ask "win32_edition" [] s) y fun e s => Xs.InAt e (Dt.tupleV [st "IoTUAP", st "NanoServer", st "WindowsCoreHeadless", st "IoTEdgeOS"]) w s y
theorem isIot_iff {w s y} : IsIotAt w s y ↔ y = isIot w s := by unfold isIot; rw [bind_run]; exact on_iff fun _ _ => Xs.in_iff
def cvkey : V := st "SOFTWARE\\Microsoft\\Windows NT\\CurrentVersion"
def edition : M V := importing "winreg" (return .none) <| tryX (do
  let f ← call "winreg.OpenKeyEx" [cls "winreg.HKEY_LOCAL_MACHINE", cvkey]
  withM (return .none) f fun k => do let v ← call "winreg.QueryValueEx" [k, st "EditionId"]; itemOf v (.int 0)) ["OSError"] fun _ => return .none
/-- None without winreg, for an OSError of a call or of __exit__, and for an error that __exit__ hides; else the first member of the answer. The key is closed in each case. -/
def EditionAt (w : World) (s : S) (y : R V) : Prop := Importing "winreg" w s y (fun s => y = (.ok .none, s)) fun s => Tried (fun x => On (w.ask "winreg.OpenKeyEx" [cls "winreg.HKEY_LOCAL_MACHINE", cvkey] s) x fun f s =>
  WithM (fun s x => x = (.ok .none, s)) f (fun k s x => On (w.ask "winreg.QueryValueEx" [k, st "EditionId"] s) x fun v s => ItemOfAt v (.int 0) w s x) w s x) ["OSError"] y (fun _ s => y = (.ok .none, s)) fun v s => y = (.ok v, s)
theorem edition_iff {w s y} : EditionAt w s y ↔ y = edition w s := importing_iff (fun _ => Iff.rfl) fun _ => by
  rw [try_run]
  exact tried_iff (fun _ => by rw [bind_run]; exact on_iff fun _ _ => withM_iff (fun _ _ => Iff.rfl) fun _ _ _ => by rw [bind_run]; exact on_iff fun _ _ => itemOf_iff) (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl

/-! ### system, node, release, version, machine, processor (:1014-1070) -/
def field (n : String) : M V := do let u ← call "uname"; call "getattr" [u, st n]
def FieldAt (n : String) (w : World) (s : S) (y : R V) : Prop := On (w.ask "uname" [] s) y fun u s => y = w.ask "getattr" [u, st n] s
theorem field_iff {n w s y} : FieldAt n w s y ↔ y = field n w s := by unfold field; rw [bind_run]; exact on_iff fun _ _ => Iff.rfl

/-! ### python_implementation to python_compiler (:1180-1254) -/
def partOf (i : Int) : M V := do let v ← call "_sys_version"; itemOf v (.int i)
def PartAt (i : Int) (w : World) (s : S) (y : R V) : Prop := On (w.ask "_sys_version" [] s) y fun v s => ItemOfAt v (.int i) w s y
theorem partOf_iff {i w s y} : PartAt i w s y ↔ y = partOf i w s := by unfold partOf; rw [bind_run]; exact on_iff fun _ _ => itemOf_iff
def versionTuple : M V := do let v ← partOf 1; let l ← dotParts v; return Dt.tupleV (l.map .str)
/-- The texts between the dots of the second part, all of them -/
def VersionTupleAt (w : World) (s : S) (y : R V) : Prop := Got (PartAt 1 w s) y fun v s => DotParts v w s y fun l s => y = (.ok (Dt.tupleV (l.map .str)), s)
theorem versionTuple_iff {w s y} : VersionTupleAt w s y ↔ y = versionTuple w s := by unfold versionTuple; rw [bind_run]; exact got_iff (fun _ => partOf_iff) fun _ _ => by rw [bind_run]; exact dotParts_iff fun _ _ => Iff.rfl
def buildOf : M V := do let v ← call "_sys_version"; sliceD v "[4:6]" "slice(4, 6, None)" fun l => (l.drop 4).take 2
def BuildAt (w : World) (s : S) (y : R V) : Prop := On (w.ask "_sys_version" [] s) y fun v s => SliceD v "[4:6]" "slice(4, 6, None)" (fun l => (l.drop 4).take 2) w s y
theorem buildOf_iff {w s y} : BuildAt w s y ↔ y = buildOf w s := by unfold buildOf; rw [bind_run]; exact on_iff fun _ _ => sliceD_iff

/-! ### __getattr__ (:1436-1442) -/
def moduleGet (name : V) : M V := do
  let b ← eqT name "__version__"
  ifV b (do let _ ← call "import" [st "warnings"]; let _ ← call "_deprecated" [st "__version__"] [(cs "remove", Dt.tupleV [.int 3, .int 20])]; return st "1.1.0") (do let t ← reprV name; raise (noMember "platform" t))
def ModuleGetAt (name : V) (w : World) (s : S) (y : R V) : Prop := Got (EqT name "__version__" w s) y fun b s => IfV b w s y
  (fun s => On (w.ask "import" [st "warnings"] s) y fun _ s => On (w.ask "_deprecated" [st "__version__"] s [(cs "remove", Dt.tupleV [.int 3, .int 20])]) y fun _ s => y = (.ok (st "1.1.0"), s))
  fun s => ReprV w y name s fun t s => y = (.error (noMember "platform" t), s)
theorem moduleGet_iff {n w s y} : ModuleGetAt n w s y ↔ y = moduleGet n w s := by
  unfold moduleGet; rw [bind_run]
  exact got_iff (fun _ => eqT_iff) fun _ _ => ifV_iff (fun _ => by simp only [bind_run]; exact on_iff fun _ _ => on_iff fun _ _ => Iff.rfl) fun _ => by rw [bind_run]; exact reprV_iff _ _ _ _ fun _ _ => Iff.rfl

/-! ### All in the order of the file -/
/-- win32_is_iot, win32_edition; system, node, release, version, machine, processor; python_implementation, python_version, python_version_tuple, python_branch, python_revision, python_build, python_compiler; __getattr__ -/
def NamesHere : Prop := L0 IsIotAt isIot ∧ L0 EditionAt edition ∧ L0 (FieldAt "system") (field "system") ∧ L0 (FieldAt "node") (field "node") ∧ L0 (FieldAt "release") (field "release") ∧ L0 (FieldAt "version") (field "version") ∧ L0 (FieldAt "machine") (field "machine") ∧ L0 (FieldAt "processor") (field "processor") ∧
  L0 (PartAt 0) (partOf 0) ∧ L0 (PartAt 1) (partOf 1) ∧ L0 VersionTupleAt versionTuple ∧ L0 (PartAt 2) (partOf 2) ∧ L0 (PartAt 3) (partOf 3) ∧ L0 BuildAt buildOf ∧ L0 (PartAt 6) (partOf 6) ∧ L1 ModuleGetAt moduleGet
theorem namesHere : NamesHere := ⟨fun _ _ => isIot_iff.2 rfl, fun _ _ => edition_iff.2 rfl, fun _ _ => field_iff.2 rfl, fun _ _ => field_iff.2 rfl, fun _ _ => field_iff.2 rfl, fun _ _ => field_iff.2 rfl, fun _ _ => field_iff.2 rfl, fun _ _ => field_iff.2 rfl,
  fun _ _ => partOf_iff.2 rfl, fun _ _ => partOf_iff.2 rfl, fun _ _ => versionTuple_iff.2 rfl, fun _ _ => partOf_iff.2 rfl, fun _ _ => partOf_iff.2 rfl, fun _ _ => buildOf_iff.2 rfl, fun _ _ => partOf_iff.2 rfl, fun _ _ _ => moduleGet_iff.2 rfl⟩

/-! ### Wrong functions -/
theorem iot_wrong {p : M V} (a : A) (h : look [] (p (tell [a]) e0) ≠ look [] (isIot (tell [a]) e0)) : ¬L0 IsIotAt p := no0 isIot_iff [] _ _ h
/-- A name that is left out; a name that is only part of one; a true edition is enough; an error is False. -/
theorem iot_wrong1 : ¬L0 IsIotAt (do let e ← call "win32_edition"; Xs.inM e (Dt.tupleV [st "IoTUAP", st "NanoServer", st "WindowsCoreHeadless"])) := iot_wrong (.ok (st "IoTEdgeOS")) (by decide +kernel)
theorem iot_wrong2 : ¬L0 IsIotAt (do let e ← call "win32_edition"; Xs.inM e (st "IoTUAP NanoServer WindowsCoreHeadless IoTEdgeOS")) := iot_wrong (.ok (st "IoT")) (by decide +kernel)
theorem iot_wrong3 : ¬L0 IsIotAt (do let e ← call "win32_edition"; ifV e (return .bool true) (return .bool false)) := iot_wrong (.ok (st "Core")) (by decide +kernel)
theorem iot_wrong4 : ¬L0 IsIotAt (tryX isIot ["Exception"] fun _ => return .bool false) := iot_wrong boom (by decide +kernel)
theorem edi_wrong {p : M V} (l) (h : look [] (p (tell l) e0) ≠ look [] (edition (tell l) e0)) : ¬L0 EditionAt p := no0 edition_iff [] _ _ h
/-- import, OpenKeyEx, __enter__, QueryValueEx, __exit__ -/
def keyA (a x : A) : List A := [okN, ob 1, ob 2, a, x]
def proA : A := .ok (Dt.tupleV [st "Pro", .int 1])
/-- The whole answer; the type of the value; the product's name; an OSError goes out; the key stays open; an error of the import goes out. -/
theorem edi_wrong1 : ¬L0 EditionAt (do let v ← edition; return Dt.tupleV [v, .int 1]) := edi_wrong (keyA proA okN) (by decide +kernel)
theorem edi_wrong2 : ¬L0 EditionAt (do let _ ← edition; return .int 1) := edi_wrong (keyA proA okN) (by decide +kernel)
theorem edi_wrong3 : ¬L0 EditionAt (relog "winreg.QueryValueEx" (fun c => { c with args := [.obj 2, st "ProductName"] }) edition) := edi_wrong (keyA proA okN) (by decide +kernel)
theorem edi_wrong4 : ¬L0 EditionAt (fun w s => match edition w s with | (r, t) => if t.log.length = 2 then (.error (builtinX "OSError" [] (cs "m")), t) else (r, t)) := edi_wrong [okN, osA] (by decide +kernel)
theorem edi_wrong5 : ¬L0 EditionAt (without "__exit__" edition) := edi_wrong (keyA proA okN) (by decide +kernel)
theorem edi_wrong6 : ¬L0 EditionAt (do let _ ← call "import" [st "winreg"]; return .none) := edi_wrong [impA] (by decide +kernel)
theorem fie_wrong {n : String} {p : M V} (l) (h : look [] (p (tell l) e0) ≠ look [] (field n (tell l) e0)) : ¬L0 (FieldAt n) p := no0 field_iff [] _ _ h
def unameA : List A := [ob 1, .ok (st "v")]
/-- For each of the six: another field, "unknown" for an empty one, and None for an error. -/
theorem fie_wrong1 : (¬L0 (FieldAt "system") (field "sysname")) ∧ (¬L0 (FieldAt "node") (field "nodename")) ∧ (¬L0 (FieldAt "release") (field "version")) ∧ (¬L0 (FieldAt "version") (field "release")) ∧ (¬L0 (FieldAt "machine") (field "processor")) ∧ ¬L0 (FieldAt "processor") (field "machine") :=
  ⟨fie_wrong unameA (by decide +kernel), fie_wrong unameA (by decide +kernel), fie_wrong unameA (by decide +kernel), fie_wrong unameA (by decide +kernel), fie_wrong unameA (by decide +kernel), fie_wrong unameA (by decide +kernel)⟩
def orUnknown (m : M V) : M V := do let v ← m; ifV v (return v) (return st "unknown")
def orNone (m : M V) : M V := tryX m ["Exception"] fun _ => return .none
theorem fie_wrong2 : (¬L0 (FieldAt "system") (orUnknown (field "system"))) ∧ (¬L0 (FieldAt "node") (orUnknown (field "node"))) ∧ (¬L0 (FieldAt "release") (orUnknown (field "release"))) ∧ (¬L0 (FieldAt "version") (orUnknown (field "version"))) ∧ (¬L0 (FieldAt "machine") (orUnknown (field "machine"))) ∧ ¬L0 (FieldAt "processor") (orUnknown (field "processor")) :=
  ⟨fie_wrong [ob 1, .ok (st "")] (by decide +kernel), fie_wrong [ob 1, .ok (st "")] (by decide +kernel), fie_wrong [ob 1, .ok (st "")] (by decide +kernel), fie_wrong [ob 1, .ok (st "")] (by decide +kernel), fie_wrong [ob 1, .ok (st "")] (by decide +kernel), fie_wrong [ob 1, .ok (st "")] (by decide +kernel)⟩
theorem fie_wrong3 : (¬L0 (FieldAt "system") (orNone (field "system"))) ∧ (¬L0 (FieldAt "node") (orNone (field "node"))) ∧ (¬L0 (FieldAt "release") (orNone (field "release"))) ∧ (¬L0 (FieldAt "version") (orNone (field "version"))) ∧ (¬L0 (FieldAt "machine") (orNone (field "machine"))) ∧ ¬L0 (FieldAt "processor") (orNone (field "processor")) :=
  ⟨fie_wrong [boom] (by decide +kernel), fie_wrong [boom] (by decide +kernel), fie_wrong [boom] (by decide +kernel), fie_wrong [boom] (by decide +kernel), fie_wrong [boom] (by decide +kernel), fie_wrong [boom] (by decide +kernel)⟩
theorem par_wrong {i : Int} {p : M V} (a : A) (h : look [] (p (tell [a]) e0) ≠ look [] (partOf i (tell [a]) e0)) : ¬L0 (PartAt i) p := no0 partOf_iff [] _ _ h
def sevenA : A := .ok (Dt.tupleV [st "CPython", st "3.15.2", st "b", st "r", st "main", st "Dec 1", st "GCC"])
/-- For implementation, version, branch, revision and compiler: the next part, None for an error, and '' for what has too few parts. -/
theorem par_wrong1 : (¬L0 (PartAt 0) (partOf 1)) ∧ (¬L0 (PartAt 1) (partOf 2)) ∧ (¬L0 (PartAt 2) (partOf 3)) ∧ (¬L0 (PartAt 3) (partOf 4)) ∧ ¬L0 (PartAt 6) (partOf 5) :=
  ⟨par_wrong sevenA (by decide +kernel), par_wrong sevenA (by decide +kernel), par_wrong sevenA (by decide +kernel), par_wrong sevenA (by decide +kernel), par_wrong sevenA (by decide +kernel)⟩
theorem par_wrong2 : (¬L0 (PartAt 0) (orNone (partOf 0))) ∧ (¬L0 (PartAt 1) (orNone (partOf 1))) ∧ (¬L0 (PartAt 2) (orNone (partOf 2))) ∧ (¬L0 (PartAt 3) (orNone (partOf 3))) ∧ ¬L0 (PartAt 6) (orNone (partOf 6)) :=
  ⟨par_wrong boom (by decide +kernel), par_wrong boom (by decide +kernel), par_wrong boom (by decide +kernel), par_wrong boom (by decide +kernel), par_wrong boom (by decide +kernel)⟩
def orBlank (m : M V) : M V := tryX m ["IndexError"] fun _ => return st ""
theorem par_wrong3 : (¬L0 (PartAt 0) (orBlank (partOf 0))) ∧ (¬L0 (PartAt 1) (orBlank (partOf 1))) ∧ (¬L0 (PartAt 2) (orBlank (partOf 2))) ∧ (¬L0 (PartAt 3) (orBlank (partOf 3))) ∧ ¬L0 (PartAt 6) (orBlank (partOf 6)) :=
  ⟨par_wrong (.ok (Dt.tupleV [])) (by decide +kernel), par_wrong (.ok (Dt.tupleV [])) (by decide +kernel), par_wrong (.ok (Dt.tupleV [])) (by decide +kernel), par_wrong (.ok (Dt.tupleV [])) (by decide +kernel), par_wrong (.ok (Dt.tupleV [])) (by decide +kernel)⟩
theorem tup_wrong {p : M V} (a : A) (h : look [] (p (tell [a]) e0) ≠ look [] (versionTuple (tell [a]) e0)) : ¬L0 VersionTupleAt p := no0 versionTuple_iff [] _ _ h
def fourA : A := .ok (Dt.tupleV [st "", st "3.15.2.1"])
/-- A list; three parts only; a tuple of the whole version. -/
theorem tup_wrong1 : ¬L0 VersionTupleAt (do let v ← partOf 1; let l ← dotParts v; return V.list (l.map .str)) := tup_wrong sevenA (by decide +kernel)
theorem tup_wrong2 : ¬L0 VersionTupleAt (do let v ← partOf 1; let l ← dotParts v; return Dt.tupleV ((l.map .str).take 3)) := tup_wrong fourA (by decide +kernel)
theorem tup_wrong3 : ¬L0 VersionTupleAt (do let v ← partOf 1; return Dt.tupleV [v]) := tup_wrong sevenA (by decide +kernel)
theorem bui_wrong {p : M V} (a : A) (h : look [] (p (tell [a]) e0) ≠ look [] (buildOf (tell [a]) e0)) : ¬L0 BuildAt p := no0 buildOf_iff [] _ _ h
/-- The compiler too; the number only; the parts one before; an error for a tuple that is too short. -/
theorem bui_wrong1 : ¬L0 BuildAt (do let v ← call "_sys_version"; sliceD v "[4:]" "slice(4, None, None)" fun l => l.drop 4) := bui_wrong sevenA (by decide +kernel)
theorem bui_wrong2 : ¬L0 BuildAt (partOf 4) := bui_wrong sevenA (by decide +kernel)
theorem bui_wrong3 : ¬L0 BuildAt (do let v ← call "_sys_version"; sliceD v "[3:5]" "slice(3, 5, None)" fun l => (l.drop 3).take 2) := bui_wrong sevenA (by decide +kernel)
theorem bui_wrong4 : ¬L0 BuildAt (do let v ← call "_sys_version"; let a ← itemOf v (.int 4); let b ← itemOf v (.int 5); return Dt.tupleV [a, b]) := bui_wrong fourA (by decide +kernel)
theorem get_wrong {p : V → M V} (n : String) (h : look [] (p (st n) (tell []) e0) ≠ look [] (moduleGet (st n) (tell []) e0)) : ¬L1 ModuleGetAt p := no1 moduleGet_iff (st n) [] _ _ h
/-- Another version; no warning; another release of the removal; None for another name; the name without quotes. -/
theorem get_wrong1 : ¬L1 ModuleGetAt (fun n => do let _ ← moduleGet n; return st "1.0.8") := get_wrong "__version__" (by decide +kernel)
theorem get_wrong2 : ¬L1 ModuleGetAt (fun n => without "_deprecated" (moduleGet n)) := get_wrong "__version__" (by decide +kernel)
theorem get_wrong3 : ¬L1 ModuleGetAt (fun n => relog "_deprecated" (fun c => { c with kw := [(cs "remove", Dt.tupleV [.int 3, .int 21])] }) (moduleGet n)) := get_wrong "__version__" (by decide +kernel)
theorem get_wrong4 : ¬L1 ModuleGetAt (fun n => orNone (moduleGet n)) := get_wrong "x" (by decide +kernel)
theorem get_wrong5 : ¬L1 ModuleGetAt (fun n => if n = st "x" then raise (noMember "platform" (cs "x")) else moduleGet n) := get_wrong "x" (by decide +kernel)
/-- A name in ten lists is told by dots, as reprlib does it. -/
theorem get_wrong6 : ¬L1 ModuleGetAt (fun n => if n = nest 10 then raise (noMember "platform" (cs "[[[[[[[...]]]]]]]")) else moduleGet n) := no1 moduleGet_iff (nest 10) [] (tell []) e0 (by decide +kernel)

end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm
