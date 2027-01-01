import PyLean.CoreLibs.Itl.Proofs

/-! Functions that the laws of Itl refuse, each with one change: one call in a small world has another answer, or leaves another state, than the law does; and the ordinary start and end. -/

namespace PyLean.CoreLibs.Itl.Wrong
open PyLean.CoreLibs.Flp (T cs)
open PyLean.CoreLibs.Irx (Thread)
set_option synthInstance.maxSize 1000

/-- A call: its number in the list below, the exception that is set (0 for none), the numbers and the texts of its arguments -/
structure Ev where
  call : Nat
  exc : Nat
  args : List Int
  texts : List T
  deriving DecidableEq
structure Opts where
  /-- the numbers of the calls that fail, with the exception 90 + number; in `quiet` without one -/
  fails : List Nat := []
  quiet : List Nat := []
  verbose : Nat → Int := fun _ => 0
  frozen : Int := 1
abbrev Log := List Ev
def o (x : Option Nat) : Int := (x.getD 999 : Nat)
def say' (p : Opts) (k : Nat) (a : List Int) (t : List T) (s : St Nat Log) : St Nat Log :=
  { s with out := s.out ++ [⟨k, s.exc.getD 0, a, t⟩], exc := if k ∈ p.fails then some (90 + k) else s.exc }
/-- The fields that are not NULL in the interpreter 0, as a dropped reference finds them -/
def left (s : St Nat Log) : List Int := [Field.modules, .modulesByIndex, .importlib, .importFunc, .lazyImportFunc, .lazyPending, .lazyModules, .lazyFilter].filterMap fun f => (s.imports 0 f).map Int.ofNat
def W0 (p : Opts := {}) : World Nat Log :=
  let bad (k : Nat) : Bool := decide (k ∈ p.fails) || decide (k ∈ p.quiet)
  let give (k : Nat) (a : List Int) (t : List T) (s : St Nat Log) (x : Nat) : Option Nat × St Nat Log := (if bad k then none else some x, say' p k a t s)
  let rc (k : Nat) (a : List Int) (t : List T) (s : St Nat Log) : Int × St Nat Log := (if bad k then -1 else 0, say' p k a t s)
  { call := fun c s => match c with
      | .text t => give 1 [] [t] s 21
      | .attrs k n => give 2 [n] [k] s 22
      | .namespace' n => give 3 [n] [] s 23
      | .createBuiltin t n sp f => give 4 [t.id, n, sp, o f] [] s 24
      | .addModule t => give 5 [] [t] s 25
      | .method m n l => give 6 (o m :: l.map Int.ofNat) [n] s 26
      | .sysAttr t => give 7 [] [t] s 27
      | .importAttr m t => give 8 [] [m, t] s 28
    num := fun c s => match c with
      | .initTable => let r := rc 9 [] [] s; (r.1, if bad 9 then r.2 else { r.2 with inittab := some 500 })
      | .importFrozen t => let r := rc 10 [] [t] s; (if bad 10 then -1 else p.frozen, r.2)
      | .exec m => rc 11 [m] [] s
      | .setModule t m => rc 12 [m] [t] s
      | .insert l i x => rc 13 [l, i, x] [] s
      | .clearAttr i t v => rc 14 [i, v] [t] s
    eff := fun c s => match c with
      | .stderr f t => say' p 15 [if f then 1 else 0] [t] s
      | .print t => { say' p 16 [o (t.map (·.id))] [] s with exc := none }
      | .unraisable t => { say' p 17 [] [t] s with exc := none }
      | .drop x => say' p 18 (x :: left s) [] s
      | .cacheClear => say' p 19 [o s.inittab] [] s
      | .finiTable => { say' p 20 [] [] s with inittab := none }
      | .free x => say' p 21 [o x, s.table] [] s
    verbose := fun i _ => p.verbose i
    static' := 1000 }
def loud : Opts := { verbose := fun i => if i = 0 then 1 else 0 }
def main : Thread := ⟨1, 0⟩
def sub : Thread := ⟨2, 1⟩
/-- The state of an interpreter at work: modules 1, modules_by_index 2, importlib 3, import_func 4, lazy_import_func 5, lazy_pending_submodules 6, lazy_modules 7, lazy_imports_filter 8 -/
def s0 (inittab : Option Nat := none) (e : Option Nat := none) : St Nat Log :=
  ⟨e, inittab, 700, some 700, fun i f => if i = 0 then (match f with | .modules => some 1 | .modulesByIndex => some 2 | .importlib => some 3 | .importFunc => some 4 | .lazyImportFunc => some 5 | .lazyPending => some 6 | .lazyModules => some 7 | .lazyFilter => some 8) else if f = .importlib then some 9 else none, []⟩
structure Seen where
  exc : Option Nat
  tables : Option Nat × Nat × Option Nat
  fields : List Int
  lib : Option Nat
  log : Log
  deriving DecidableEq
def sees (s : St Nat Log) : Seen := ⟨s.exc, (s.inittab, s.table, s.copy), left s, s.imports 1 .importlib, s.out⟩
def see {A : Type} (x : A × St Nat Log) := (x.1, sees x.2)
def calls (s : St Nat Log) : List Nat := s.out.map (·.call)
def texts (s : St Nat Log) : List T := s.out.flatMap (·.texts)

/-- The ordinary start and end. The table is made; importlib is imported, kept, gets _imp, and is installed; then the external importers and the hook for zip files, which is the first one of sys.path_hooks. At the end four attributes of sys are cleared, then the eight fields; then the cache and the table go. -/
theorem life_use :
    (let r := init_ (W0) (s0); (r.1, r.2.inittab, calls r.2)) = (.ok, some 500, [9]) ∧
    (let r := initCore_ (W0 loud) main 40 1 (s0); (r.1, r.2.exc, r.2.imports 0 .importlib, calls r.2)) = (.ok, none, some 25, [15, 10, 5, 15, 1, 2, 3, 4, 11, 12, 6]) ∧
    (let r := initExternal_ (W0 loud) main (s0); (r.1, r.2.exc, texts r.2)) = (.ok, none, [cs "_install_external_importers", cs "path_hooks", cs "# installing zipimport hook\n", cs "zipimport", cs "zipimporter", cs "# installed zipimport hook\n"]) ∧
    isInit_ 0 (s0) = 1 ∧
    texts (finiCore_ (W0) 0 (finiExternal_ (W0) 0 (s0))) = [cs "path_importer_cache", cs "path_hooks", cs "meta_path", cs "modules"] ∧
    (let r := finiCore_ (W0) 0 (s0); (left r, isInit_ 0 r)) = ([], 0) ∧
    (fini_ (W0) (s0 (some 500))).inittab = none ∧ (let r := fini2_ (W0) (s0); (r.table, r.copy)) = (1000, none) := by decide +kernel
/-- Without zipimport the start goes on, and the exception is gone. -/
theorem zip_use : (let r := initExternal_ (W0 { fails := [8] }) main (s0); (r.1, r.2.exc)) = (.ok, none) := by decide +kernel

/-! ### bootstrap_imp(): an initfunc is given; the module is not executed; a failure of this is not seen; the name of the module is another one -/
theorem boot_wrong1 : ¬Law { fns with boot := fun W => boot_ { W with call := fun c => match c with | .createBuiltin t n sp _ => W.call (.createBuiltin t n sp (some 1)) | c => W.call c } } := fun q => absurd (congrArg see (boot_det q (W0) main (s0))) (by decide +kernel)
theorem boot_wrong2 : ¬Law { fns with boot := fun W => boot_ { W with num := fun _ s => (0, s) } } := fun q => absurd (congrArg see (boot_det q (W0) main (s0))) (by decide +kernel)
theorem boot_wrong3 : ¬Law { fns with boot := fun W => boot_ { W with num := fun c s => (0, (W.num c s).2) } } := fun q => absurd (congrArg see (boot_det q (W0 { fails := [11] }) main (s0))) (by decide +kernel)
theorem boot_wrong4 : ¬Law { fns with boot := fun W => boot_ { W with call := fun c => match c with | .text _ => W.call (.text (cs "imp")) | c => W.call c } } := fun q => absurd (congrArg see (boot_det q (W0) main (s0))) (by decide +kernel)
/-! ### init_importlib(): 0 of the import is a success; importlib is kept at the end only; _imp is not put into sys.modules; the arguments of _install() the other way round; the messages are always written -/
theorem initLib_wrong1 : ¬Law { fns with initLib := fun W => initLib_ { W with num := fun c s => match c with | .importFrozen t => let r := W.num (.importFrozen t) s; (if r.1 = 0 then 1 else r.1, r.2) | c => W.num c s } } := fun q => absurd (congrArg see (initLib_det q (W0 { frozen := 0 }) main 40 (s0))) (by decide +kernel)
theorem initLib_wrong2 : ¬Law { fns with initLib := fun W t m s => let r := initLib_ W t m s; (r.1, if r.1 < 0 then put t.interp .importlib (s.imports t.interp .importlib) r.2 else r.2) } := fun q => absurd (congrArg see (initLib_det q (W0 { fails := [1] }) main 40 (s0))) (by decide +kernel)
theorem initLib_wrong3 : ¬Law { fns with initLib := fun W => initLib_ { W with num := fun c s => match c with | .setModule _ _ => (0, s) | c => W.num c s } } := fun q => absurd (congrArg see (initLib_det q (W0) main 40 (s0))) (by decide +kernel)
theorem initLib_wrong4 : ¬Law { fns with initLib := fun W => initLib_ { W with call := fun c => match c with | .method m n l => W.call (.method m n l.reverse) | c => W.call c } } := fun q => absurd (congrArg see (initLib_det q (W0) main 40 (s0))) (by decide +kernel)
theorem initLib_wrong5 : ¬Law { fns with initLib := fun W => initLib_ { W with verbose := fun _ _ => 1 } } := fun q => absurd (congrArg see (initLib_det q (W0) main 40 (s0))) (by decide +kernel)
/-! ### init_importlib_external(): importlib of the main interpreter; a failure is not seen; another method -/
theorem initLibExternal_wrong1 : ¬Law { fns with initLibExternal := fun W _ => initLibExternal_ W 0 } := fun q => absurd (congrArg see (initLibExternal_det q (W0) 1 (s0))) (by decide +kernel)
theorem initLibExternal_wrong2 : ¬Law { fns with initLibExternal := fun W i s => (0, (initLibExternal_ W i s).2) } := fun q => absurd (congrArg see (initLibExternal_det q (W0 { fails := [6] }) 0 (s0))) (by decide +kernel)
theorem initLibExternal_wrong3 : ¬Law { fns with initLibExternal := fun W => initLibExternal_ { W with call := fun c => match c with | .method m _ l => W.call (.method m (cs "_install") l) | c => W.call c } } := fun q => absurd (congrArg see (initLibExternal_det q (W0) 0 (s0))) (by decide +kernel)
/-! ### _PyImport_Init(): a table that is there is taken; a new one is made over it; the failure of memory has the name of the function, or another text -/
theorem init_wrong1 : ¬Law { fns with init := fun W s => if s.inittab ≠ none then (.ok, s) else init_ W s } := fun q => absurd (congrArg see (init_det q (W0) (s0 (some 500)))) (by decide +kernel)
theorem init_wrong2 : ¬Law { fns with init := fun W s => init_ W { s with inittab := none } } := fun q => absurd (congrArg see (init_det q (W0) (s0 (some 500)))) (by decide +kernel)
theorem init_wrong3 : ¬Law { fns with init := fun W s => match init_ W s with | (.error _ m, s) => (.error (some (cs "_PyImport_Init")) m, s) | r => r } := fun q => absurd (congrArg see (init_det q (W0 { quiet := [9] }) (s0))) (by decide +kernel)
theorem init_wrong4 : ¬Law { fns with init := fun W s => match init_ W s with | (.error none _, s) => (.error none (cs "out of memory"), s) | r => r } := fun q => absurd (congrArg see (init_det q (W0 { quiet := [9] }) (s0))) (by decide +kernel)
/-! ### _PyImport_Fini(): the table goes first; the cache stays; the table stays -/
theorem fini_wrong1 : ¬Law { fns with fini := fun W s => W.eff .cacheClear (W.eff .finiTable s) } := fun q => absurd (congrArg sees (fini_det q (W0) (s0 (some 500)))) (by decide +kernel)
theorem fini_wrong2 : ¬Law { fns with fini := fun W s => W.eff .finiTable s } := fun q => absurd (congrArg sees (fini_det q (W0) (s0 (some 500)))) (by decide +kernel)
theorem fini_wrong3 : ¬Law { fns with fini := fun W s => W.eff .cacheClear s } := fun q => absurd (congrArg sees (fini_det q (W0) (s0 (some 500)))) (by decide +kernel)
/-! ### _PyImport_Fini2(): PyImport_Inittab stays; the copy is not NULL afterwards; INITTAB is freed; the copy is freed while PyImport_Inittab is still this place -/
theorem fini2_wrong1 : ¬Law { fns with fini2 := fun W s => { fini2_ W s with table := s.table } } := fun q => absurd (congrArg sees (fini2_det q (W0) (s0))) (by decide +kernel)
theorem fini2_wrong2 : ¬Law { fns with fini2 := fun W s => { fini2_ W s with copy := s.copy } } := fun q => absurd (congrArg sees (fini2_det q (W0) (s0))) (by decide +kernel)
theorem fini2_wrong3 : ¬Law { fns with fini2 := fun W s => { W.eff (.free s.inittab) { s with table := W.static' } with copy := none } } := fun q => absurd (congrArg sees (fini2_det q (W0) (s0 (some 500)))) (by decide +kernel)
theorem fini2_wrong4 : ¬Law { fns with fini2 := fun W s => { W.eff (.free s.copy) s with table := W.static', copy := none } } := fun q => absurd (congrArg sees (fini2_det q (W0) (s0))) (by decide +kernel)
/-! ### _PyImport_InitCore(): importlib is not looked at; only 1 counts; the failure is not seen; the exception is printed -/
theorem initCore_wrong1 : ¬Law { fns with initCore := fun W t m _ => initCore_ W t m 1 } := fun q => absurd (congrArg see (initCore_det q (W0) main 40 0 (s0))) (by decide +kernel)
theorem initCore_wrong2 : ¬Law { fns with initCore := fun W t m n => initCore_ W t m (if n = 1 then 1 else 0) } := fun q => absurd (congrArg see (initCore_det q (W0) main 40 2 (s0))) (by decide +kernel)
theorem initCore_wrong3 : ¬Law { fns with initCore := fun W t m n s => (.ok, (initCore_ W t m n s).2) } := fun q => absurd (congrArg see (initCore_det q (W0 { fails := [5] }) main 40 1 (s0))) (by decide +kernel)
theorem initCore_wrong4 : ¬Law { fns with initCore := fun W t m n s => match initCore_ W t m n s with | (.ok, s) => (.ok, s) | (e, s) => (e, W.eff (.print (some t)) s) } := fun q => absurd (congrArg see (initCore_det q (W0 { fails := [5] }) main 40 1 (s0))) (by decide +kernel)
/-! ### _PyImport_IsInitialized(): always; importlib is looked at; the other way round -/
theorem isInit_wrong1 : ¬Law { fns with isInit := fun _ _ => 1 } := fun q => absurd (isInit_det q 1 (s0)) (by decide +kernel)
theorem isInit_wrong2 : ¬Law { fns with isInit := fun i s => if s.imports i .importlib = none then 0 else 1 } := fun q => absurd (isInit_det q 1 (s0)) (by decide +kernel)
theorem isInit_wrong3 : ¬Law { fns with isInit := fun i s => 1 - isInit_ i s } := fun q => absurd (isInit_det q 0 (s0)) (by decide +kernel)
/-! ### _PyImport_ClearCore(): a reference goes before the field is NULL; one field stays; another order -/
theorem clearCore_wrong1 : ¬Law { fns with clearCore := fun W i s => clearAll W i [.modulesByIndex, .importlib, .importFunc, .lazyImportFunc, .lazyPending, .lazyModules, .lazyFilter] (match s.imports i .modules with | none => s | some x => put i .modules none (W.eff (.drop x) s)) } := fun q => absurd (congrArg sees (clearCore_det q (W0) 0 (s0))) (by decide +kernel)
theorem clearCore_wrong2 : ¬Law { fns with clearCore := fun W i => clearAll W i [.modules, .modulesByIndex, .importlib, .importFunc, .lazyImportFunc, .lazyPending, .lazyModules] } := fun q => absurd (congrArg sees (clearCore_det q (W0) 0 (s0))) (by decide +kernel)
theorem clearCore_wrong3 : ¬Law { fns with clearCore := fun W i => clearAll W i [.modules, .modulesByIndex, .importlib, .importFunc, .lazyImportFunc, .lazyModules, .lazyPending, .lazyFilter] } := fun q => absurd (congrArg sees (clearCore_det q (W0) 0 (s0))) (by decide +kernel)
/-! ### _PyImport_FiniCore(): sys.modules first; a failure is not told; one text for both; the fields stay -/
theorem finiCore_wrong1 : ¬Law { fns with finiCore := fun W i s => let v := W.verbose i s.out; clearCore_ W i (clearSys W i v (cs "meta_path") (cs "Exception ignored while clearing sys.meta_path") (clearSys W i v (cs "modules") (cs "Exception ignored while clearing sys.modules") s)) } := fun q => absurd (congrArg sees (finiCore_det q (W0) 0 (s0))) (by decide +kernel)
theorem finiCore_wrong2 : ¬Law { fns with finiCore := fun W => finiCore_ { W with eff := fun c s => match c with | .unraisable _ => s | c => W.eff c s } } := fun q => absurd (congrArg sees (finiCore_det q (W0 { fails := [14] }) 0 (s0))) (by decide +kernel)
theorem finiCore_wrong3 : ¬Law { fns with finiCore := fun W => finiCore_ { W with eff := fun c => match c with | .unraisable _ => W.eff (.unraisable (cs "Exception ignored while clearing sys.meta_path")) | c => W.eff c } } := fun q => absurd (congrArg sees (finiCore_det q (W0 { fails := [14] }) 0 (s0))) (by decide +kernel)
theorem finiCore_wrong4 : ¬Law { fns with finiCore := fun W i s => { finiCore_ W i s with imports := s.imports } } := fun q => absurd (congrArg sees (finiCore_det q (W0) 0 (s0))) (by decide +kernel)
/-! ### init_zipimport(): the hook goes to the end; without zipimport it is a failure; the exception of this stays; a failure of the insertion is none; the message for an import that failed is that of a success -/
theorem initZip_wrong1 : ¬Law { fns with initZip := fun W => initZip_ { W with num := fun c => match c with | .insert l _ x => W.num (.insert l 2 x) | c => W.num c } } := fun q => absurd (congrArg see (initZip_det q (W0) main 0 (s0))) (by decide +kernel)
theorem initZip_wrong2 : ¬Law { fns with initZip := fun W t v s => if (W.call (.importAttr (cs "zipimport") (cs "zipimporter")) s).1 = none then (-1, (initZip_ W t v s).2) else initZip_ W t v s } := fun q => absurd (congrArg see (initZip_det q (W0 { fails := [8] }) main 0 (s0))) (by decide +kernel)
theorem initZip_wrong3 : ¬Law { fns with initZip := fun W t v s => let r := initZip_ W t v s; (r.1, { r.2 with exc := (W.call (.importAttr (cs "zipimport") (cs "zipimporter")) s).2.exc }) } := fun q => absurd (congrArg see (initZip_det q (W0 { fails := [8] }) main 0 (s0))) (by decide +kernel)
theorem initZip_wrong4 : ¬Law { fns with initZip := fun W t v s => (0, (initZip_ W t v s).2) } := fun q => absurd (congrArg see (initZip_det q (W0 { fails := [13] }) main 0 (s0))) (by decide +kernel)
theorem initZip_wrong5 : ¬Law { fns with initZip := fun W => initZip_ { W with eff := fun c => match c with | .stderr f t => W.eff (.stderr f (if t = cs "# can't import zipimport.zipimporter\n" then cs "# installed zipimport hook\n" else t)) | c => W.eff c } } := fun q => absurd (congrArg see (initZip_det q (W0 { fails := [8] }) main 1 (s0))) (by decide +kernel)
/-! ### _PyImport_InitExternal(): the exception is not printed; one text for both failures; the hook for zip files first -/
theorem initExternal_wrong1 : ¬Law { fns with initExternal := fun W => initExternal_ { W with eff := fun c s => match c with | .print _ => s | c => W.eff c s } } := fun q => absurd (congrArg see (initExternal_det q (W0 { fails := [6] }) main (s0))) (by decide +kernel)
theorem initExternal_wrong2 : ¬Law { fns with initExternal := fun W t s => match initExternal_ W t s with | (.error f _, s) => (.error f (cs "external importer setup failed"), s) | r => r } := fun q => absurd (congrArg see (initExternal_det q (W0 { fails := [7] }) main (s0))) (by decide +kernel)
theorem initExternal_wrong3 : ¬Law { fns with initExternal := fun W t s => let b := initZip_ W t (W.verbose t.interp s.out) s; let a := initLibExternal_ W t.interp b.2; if a.1 ≠ 0 ∨ b.1 ≠ 0 then initExternal_ W t s else (.ok, a.2) } := fun q => absurd (congrArg see (initExternal_det q (W0) main (s0))) (by decide +kernel)
/-! ### _PyImport_FiniExternal(): sys.path_hooks first; a failure ends it; the texts the other way round -/
theorem finiExternal_wrong1 : ¬Law { fns with finiExternal := fun W i s => let v := W.verbose i s.out; clearSys W i v (cs "path_importer_cache") (cs "Exception ignored while clearing sys.path_importer_cache") (clearSys W i v (cs "path_hooks") (cs "Exception ignored while clearing sys.path_hooks") s) } := fun q => absurd (congrArg sees (finiExternal_det q (W0) 0 (s0))) (by decide +kernel)
theorem finiExternal_wrong2 : ¬Law { fns with finiExternal := fun W i s => if (W.num (.clearAttr i (cs "path_importer_cache") (W.verbose i s.out)) s).1 < 0 then clearSys W i (W.verbose i s.out) (cs "path_importer_cache") (cs "Exception ignored while clearing sys.path_importer_cache") s else finiExternal_ W i s } := fun q => absurd (congrArg sees (finiExternal_det q (W0 { fails := [14] }) 0 (s0))) (by decide +kernel)
theorem finiExternal_wrong3 : ¬Law { fns with finiExternal := fun W i s => let v := W.verbose i s.out; clearSys W i v (cs "path_hooks") (cs "Exception ignored while clearing sys.path_importer_cache") (clearSys W i v (cs "path_importer_cache") (cs "Exception ignored while clearing sys.path_hooks") s) } := fun q => absurd (congrArg sees (finiExternal_det q (W0 { fails := [14] }) 0 (s0))) (by decide +kernel)
end PyLean.CoreLibs.Itl.Wrong
