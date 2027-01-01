import PyLean.CoreLibs.Imw.Proofs

/-! Functions that the laws of Imw refuse, each with one change: one call in a small world shows another answer than the law leaves. -/

namespace PyLean.CoreLibs.Imw.Wrong
open PyLean.CoreLibs.Flp (T cs)

deriving instance DecidableEq for St
abbrev O0 := List Int
abbrev S0 := List O0
def tx (t : T) : O0 := (t.length : Int) :: t.map fun c => (c.toNat : Int)
def op (o : Option O0) : O0 := o.getD [-1]
def code : Call O0 → O0
  | .newList => [10] | .newDict => [11] | .str t => 12 :: tx t | .long n => [13, n] | .bytes l => 14 :: l.map fun (n : Nat) => (n : Int)
  | .globals => [15] | .ensureBuiltins g => 16 :: g | .getItem o k => 17 :: o ++ tx k | .getAttr o k => 18 :: o ++ tx k | .getAttrO o k => 19 :: o ++ k
  | .importCall f n g l fl i => 20 :: f ++ n ++ g ++ l ++ fl ++ [i] | .call f a => 21 :: f ++ a | .method o k a => 22 :: o ++ tx k ++ a
  | .lookup n => 23 :: n | .getModule t => 24 :: tx t | .addModule n => 25 :: n | .importLevel n g l f i => 28 :: n ++ op g ++ op l ++ op f ++ [i]
  | .sysAttr t => 26 :: tx t | .listItem l i => 27 :: l ++ [(i : Int)]
def codeN : Num O0 → O0
  | .warn t i => 30 :: i :: tx t | .setItem d k v => 31 :: d ++ k ++ v | .append l o => 32 :: l ++ o | .listSize l => 33 :: l | .importFrozen n => 34 :: n
def codeO : Opt O0 → O0
  | .getRef d k => 40 :: d ++ k | .getRefString d k => 41 :: d ++ tx k
def codeE : Eff O0 → O0
  | .keyError o => 50 :: o | .keyErrorId t => 51 :: tx t | .lock => [52] | .unlock => [53]
/-- The state is what was called; the calls with the number `bad` fail with the exception [99, bad]; an ImportError is one of a hook when `imp`. NULL without an exception: 56 import_get_module(), 57 PyEval_GetGlobals(), 58 PyImport_GetModule(). 59: the cache has an importer. 60: there is no `__lazy_import__`. 61: no such frozen module. There are two hooks and two suffixes. -/
def W0 (bad : Int) (imp : Bool := true) : World O0 S0 where
  nothing := [0]
  true_ := [1]
  false_ := [2]
  call c s := let n := (code c).head?
    if n = some bad then (none, { s with exc := some [99, bad] }) else
    if (bad = 56 ∧ n = some 23) ∨ (bad = 57 ∧ n = some 15) ∨ (bad = 58 ∧ n = some 24) then (none, { s with out := s.out ++ [code c] }) else (some (code c), { s with out := s.out ++ [code c] })
  num c s := let n := (codeN c).head?
    if n = some bad then (-1, { s with exc := some [99, bad] }) else ((if n = some 33 then 2 else if n = some 34 ∧ bad ≠ 61 then 1 else 0), { s with out := s.out ++ [codeN c] })
  opt c s := if (codeO c).head? = some bad then (-1, none, { s with exc := some [99, bad] }) else match c with
    | .getRef _ _ => (if bad = 59 then 1 else 0, if bad = 59 then some [8] else none, { s with out := s.out ++ [codeO c] })
    | .getRefString _ t => if bad = 60 ∧ t = cs "__lazy_import__" then (0, none, s) else (1, some (codeO c), { s with out := s.out ++ [codeO c] })
  eff c s := { s with out := s.out ++ [codeE c] }
  isDict _ := true
  isList _ := true
  callable o := o.head? = some 7
  isImportError _ := imp
  error c t := (if c = .valueError then 98 else 97) :: tx t
  builtins := [6]
  main := true
  gilDisabled := false
  littleEndian := true
  suffixes := [cs ".so", cs ".abi3.so"]
  keyedHash k l := k * 31 + l.length * 65536 + 7
def s0 : St O0 S0 := ⟨none, some [7], 1, 258, some [70], some [71], 0, 1, true, false, []⟩
def G := W0 0
def nm : O0 := [9]
/-- PyImport_Import() with its parts told one by one -/
def imp_ {O S : Type} (W : World O S) (found : St O S → Option (O × O) × St O S) (func : O → St O S → Option O × St O S) (level : Int) (last : O → Option O × St O S → Option O × St O S) (name : O) (s : St O S) : Option O × St O S :=
  match W.call .newList s with
  | (none, s) => (none, s)
  | (some l, s) => match found s with
    | (none, s) => (none, s)
    | (some (g, b), s) => match func b s with
      | (none, s) => (none, s)
      | (some f, s) => last name (W.call (.importCall f name g g l level) s)
/-- get_path_importer() for a list and a dict: whether None is stored first, whether the importer is stored, whether the cache is asked -/
def path_ {O S : Type} (W : World O S) (first store ask : Bool) (cache hooks p : O) (s : St O S) : Option O × St O S :=
  let (n, s) := W.num (.listSize hooks) s
  let (r, importer, s) := if ask then W.opt (.getRef cache p) s else (0, none, s)
  if r ≠ 0 then (importer, s) else
  let s := if first then (W.num (.setItem cache p W.nothing) s).2 else s
  match hooks_ W hooks p 0 n.toNat s with
  | (.importer o, s) => if store then cached_ W cache p (.importer o, s) else (some o, s)
  | r => cached_ W cache p r
/-- Ordinary calls: a module, without globals too; the first hook takes the path; no hook does; a key that the cache has -/
theorem import_use : (import_ G nm s0).1 = some [23, 9] ∧ (import_ (W0 57) nm s0).1 = some [23, 9] := by decide +kernel
theorem path_use : (pathImporter_ G [5] [6] [9] s0).1 = some [21, 27, 6, 0, 9] ∧ pathImporter_ (W0 21) [5] [6] [9] s0 = (some [0], { s0 with out := [[33, 6], [40, 5, 9], [31, 5, 9, 0], [27, 6, 0], [27, 6, 1]] }) ∧ (pathImporter_ (W0 59) [5] [6] [9] s0).1 = some [8] := by decide +kernel

/-! ### PyImport_Import(): the answer of `__import__` is the result, the level -1, NULL without an exception, no globals are an error, a dict gets PyObject_GetAttr(), the exception is not a KeyError of its own -/
theorem import_wrong1 : ¬Law { fns with import' := fun W => imp_ W (found_ W) (function_ W) 0 fun _ r => r } := fun q => absurd (import_det q G nm s0) (by decide +kernel)
theorem import_wrong2 : ¬Law { fns with import' := fun W => imp_ W (found_ W) (function_ W) (-1) fun n r => called_ W n r } := fun q => absurd (import_det q G nm s0) (by decide +kernel)
theorem import_wrong3 : ¬Law { fns with import' := fun W => imp_ W (found_ W) (function_ W) 0 fun n r => if r.1.isSome then W.call (.lookup n) r.2 else r } := fun q => absurd (import_det q (W0 56) nm s0) (by decide +kernel)
theorem import_wrong4 : ¬Law { fns with import' := fun W => imp_ W (fun s => if (W.call .globals s).1 = none then (none, s) else found_ W s) (function_ W) 0 fun n r => called_ W n r } := fun q => absurd (import_det q (W0 57) nm s0) (by decide +kernel)
theorem import_wrong5 : ¬Law { fns with import' := fun W => imp_ W (found_ W) (fun b => W.call (.getAttr b (cs "__import__"))) 0 fun n r => called_ W n r } := fun q => absurd (import_det q G nm s0) (by decide +kernel)
theorem import_wrong6 : ¬Law { fns with import' := fun W => imp_ W (found_ W) (fun b => W.call (.getItem b (cs "__import__"))) 0 fun n r => called_ W n r } := fun q => absurd (import_det q { W0 17 with call := fun c s => if code c = [15] then (none, s) else (W0 17).call c s } nm s0) (by decide +kernel)

/-! ### PyImport_ImportModule(): the name is not looked at, a failure of the str is not looked at, PyImport_ImportModuleLevelObject() is called -/
theorem importModule_wrong1 : ¬Law { fns with importModule := fun W _ => importModule_ W (cs "sys") } := fun q => absurd (importModule_det q G (cs "a") s0) (by decide +kernel)
theorem importModule_wrong2 : ¬Law { fns with importModule := fun W n s => match W.call (.str n) s with | (none, s) => import_ W W.nothing s | (some o, s) => import_ W o s } := fun q => absurd (importModule_det q (W0 12) (cs "a") s0) (by decide +kernel)
theorem importModule_wrong3 : ¬Law { fns with importModule := fun W n => importLevel_ W n none none none 0 } := fun q => absurd (importModule_det q G (cs "a") s0) (by decide +kernel)

/-! ### PyImport_ImportModuleNoBlock(): no warning, a warning that is an error is not looked at, the stack level 2, another text -/
theorem noBlock_wrong1 : ¬Law { fns with noBlock := fun W => importModule_ W } := fun q => absurd (noBlock_det q G (cs "a") s0) (by decide +kernel)
theorem noBlock_wrong2 : ¬Law { fns with noBlock := fun W n s => importModule_ W n (W.num (.warn (cs "PyImport_ImportModuleNoBlock() is deprecated and scheduled for removal in Python 3.15. Use PyImport_ImportModule() instead.") 1) s).2 } := fun q => absurd (noBlock_det q (W0 30) (cs "a") s0) (by decide +kernel)
theorem noBlock_wrong3 : ¬Law { fns with noBlock := fun W n s => let r := W.num (.warn (cs "PyImport_ImportModuleNoBlock() is deprecated and scheduled for removal in Python 3.15. Use PyImport_ImportModule() instead.") 2) s; if r.1 ≠ 0 then (none, r.2) else importModule_ W n r.2 } := fun q => absurd (noBlock_det q G (cs "a") s0) (by decide +kernel)
theorem noBlock_wrong4 : ¬Law { fns with noBlock := fun W n s => let r := W.num (.warn (cs "PyImport_ImportModuleNoBlock() is deprecated") 1) s; if r.1 ≠ 0 then (none, r.2) else importModule_ W n r.2 } := fun q => absurd (noBlock_det q G (cs "a") s0) (by decide +kernel)

/-! ### PyImport_ImportModuleLevel(): the level is 0, the globals are the locals, no fromlist, None for a name that is no str -/
theorem importLevel_wrong1 : ¬Law { fns with importLevel := fun W n g l f _ => importLevel_ W n g l f 0 } := fun q => absurd (importLevel_det q G (cs "a") (some [1]) (some [2]) (some [3]) 1 s0) (by decide +kernel)
theorem importLevel_wrong2 : ¬Law { fns with importLevel := fun W n g _ f i => importLevel_ W n g g f i } := fun q => absurd (importLevel_det q G (cs "a") (some [1]) (some [2]) (some [3]) 1 s0) (by decide +kernel)
theorem importLevel_wrong3 : ¬Law { fns with importLevel := fun W n g l _ i => importLevel_ W n g l none i } := fun q => absurd (importLevel_det q G (cs "a") (some [1]) (some [2]) (some [3]) 1 s0) (by decide +kernel)
theorem importLevel_wrong4 : ¬Law { fns with importLevel := fun W n g l f i s => match W.call (.str n) s with | (none, s) => (some W.nothing, s) | (some o, s) => W.call (.importLevel o g l f i) s } := fun q => absurd (importLevel_det q (W0 12) (cs "a") none none none 0 s0) (by decide +kernel)

/-! ### PyImport_ImportModuleAttr(): the module, the name of the module is the attribute, None without the attribute -/
theorem attr_wrong1 : ¬Law { fns with attr := fun W m _ => import_ W m } := fun q => absurd (attr_det q G nm [10] s0) (by decide +kernel)
theorem attr_wrong2 : ¬Law { fns with attr := fun W m _ => attr_ W m m } := fun q => absurd (attr_det q G nm [10] s0) (by decide +kernel)
theorem attr_wrong3 : ¬Law { fns with attr := fun W m a s => let r := attr_ W m a s; (some (r.1.getD W.nothing), r.2) } := fun q => absurd (attr_det q (W0 19) nm [10] s0) (by decide +kernel)

/-! ### PyImport_ImportModuleAttrString(): the str of the attribute comes first, the attribute is the name of the module, None for a failure -/
theorem attrString_wrong1 : ¬Law { fns with attrString := fun W m a s => match W.call (.str a) s with | (none, s) => (none, s) | (some a, s) => match W.call (.str m) s with | (none, s) => (none, s) | (some m, s) => attr_ W m a s } := fun q => absurd (attrString_det q G (cs "a") (cs "b") s0) (by decide +kernel)
theorem attrString_wrong2 : ¬Law { fns with attrString := fun W m _ => attrString_ W m m } := fun q => absurd (attrString_det q G (cs "a") (cs "b") s0) (by decide +kernel)
theorem attrString_wrong3 : ¬Law { fns with attrString := fun W m a s => let r := attrString_ W m a s; (some (r.1.getD W.nothing), r.2) } := fun q => absurd (attrString_det q (W0 12) (cs "a") (cs "b") s0) (by decide +kernel)

/-! ### PyImport_ReloadModule(): always an import, never one, an exception of the look-up is not looked at, another method -/
theorem reload_wrong1 : ¬Law { fns with reload := fun W m s => reloaded_ W m (importModule_ W (cs "importlib") s) } := fun q => absurd (reload_det q G [7] s0) (by decide +kernel)
theorem reload_wrong2 : ¬Law { fns with reload := fun W m s => reloaded_ W m (W.call (.getModule (cs "importlib")) s) } := fun q => absurd (reload_det q (W0 58) [7] s0) (by decide +kernel)
theorem reload_wrong3 : ¬Law { fns with reload := fun W m s => match W.call (.getModule (cs "importlib")) s with | (none, s) => reloaded_ W m (importModule_ W (cs "importlib") s) | r => reloaded_ W m r } := fun q => absurd (reload_det q (W0 24) [7] s0) (by decide +kernel)
theorem reload_wrong4 : ¬Law { fns with reload := fun W m s => match reload_ W m s with | (none, s) => (none, s) | (some _, _) => W.call (.method m (cs "load") m) s } := fun q => absurd (reload_det q G [7] s0) (by decide +kernel)

/-! ### get_path_importer(): each exception of a hook is dropped, an ImportError ends it, None is not stored before, the importer is not stored, the cache is not asked, another text -/
theorem pathImporter_wrong1 : ¬Law { fns with pathImporter := fun W => pathImporter_ { W with isImportError := fun _ => true } } := fun q => absurd (pathImporter_det q (W0 21 false) [5] [6] [9] s0) (by decide +kernel)
theorem pathImporter_wrong2 : ¬Law { fns with pathImporter := fun W => pathImporter_ { W with isImportError := fun _ => false } } := fun q => absurd (pathImporter_det q (W0 21) [5] [6] [9] s0) (by decide +kernel)
theorem pathImporter_wrong3 : ¬Law { fns with pathImporter := fun W => path_ W false true true } := fun q => absurd (pathImporter_det q G [5] [6] [9] s0) (by decide +kernel)
theorem pathImporter_wrong4 : ¬Law { fns with pathImporter := fun W => path_ W true false true } := fun q => absurd (pathImporter_det q G [5] [6] [9] s0) (by decide +kernel)
theorem pathImporter_wrong5 : ¬Law { fns with pathImporter := fun W => path_ W true true false } := fun q => absurd (pathImporter_det q (W0 59) [5] [6] [9] s0) (by decide +kernel)
theorem pathImporter_wrong6 : ¬Law { fns with pathImporter := fun W c h p s => if W.isList h = false then (none, fail_ W .runtimeError "sys.path_hooks must be a list" s) else pathImporter_ W c h p s } := fun q => absurd (pathImporter_det q { G with isList := fun _ => false } [5] [6] [9] s0) (by decide +kernel)

/-! ### PyImport_GetImporter(): sys.path_hooks first, None without the attribute, another attribute -/
theorem importer_wrong1 : ¬Law { fns with importer := fun W p s => match W.call (.sysAttr (cs "path_hooks")) s with | (none, s) => (none, s) | (some h, s) => match W.call (.sysAttr (cs "path_importer_cache")) s with | (none, s) => (none, s) | (some c, s) => pathImporter_ W c h p s } := fun q => absurd (importer_det q G [9] s0) (by decide +kernel)
theorem importer_wrong2 : ¬Law { fns with importer := fun W p s => let r := importer_ W p s; (some (r.1.getD W.nothing), r.2) } := fun q => absurd (importer_det q (W0 26) [9] s0) (by decide +kernel)
theorem importer_wrong3 : ¬Law { fns with importer := fun W p s => match W.call (.sysAttr (cs "path_cache")) s with | (none, s) => (none, s) | (some c, s) => match W.call (.sysAttr (cs "path_hooks")) s with | (none, s) => (none, s) | (some h, s) => pathImporter_ W c h p s } := fun q => absurd (importer_det q G [9] s0) (by decide +kernel)

/-! ### PyImport_SetLazyImportsFilter(): None is stored, each object is taken, the old filter goes with an error, another text -/
theorem setFilter_wrong1 : ¬Law { fns with setFilter := fun _ f s => (0, { s with filter := f }) } := fun q => absurd (setFilter_det q G (some [0]) s0) (by decide +kernel)
theorem setFilter_wrong2 : ¬Law { fns with setFilter := fun _ f s => (0, { s with filter := f }) } := fun q => absurd (setFilter_det q G (some [1]) s0) (by decide +kernel)
theorem setFilter_wrong3 : ¬Law { fns with setFilter := fun W f s => let r := setFilter_ W f s; if r.1 < 0 then (-1, { r.2 with filter := none }) else r } := fun q => absurd (setFilter_det q G (some [1]) s0) (by decide +kernel)
theorem setFilter_wrong4 : ¬Law { fns with setFilter := fun W f s => let r := setFilter_ W f s; if r.1 < 0 then (-1, fail_ W .valueError "filter must be callable" s) else r } := fun q => absurd (setFilter_det q G (some [1]) s0) (by decide +kernel)

/-! ### PyImport_GetLazyImportsFilter(): None without a filter, always NULL, the filter is taken away -/
theorem getFilter_wrong1 : ¬Law { fns with getFilter := fun W s => (some (s.filter.getD W.nothing), s) } := fun q => absurd (getFilter_det q G { s0 with filter := none }) (by decide +kernel)
theorem getFilter_wrong2 : ¬Law { fns with getFilter := fun _ s => (none, s) } := fun q => absurd (getFilter_det q G s0) (by decide +kernel)
theorem getFilter_wrong3 : ¬Law { fns with getFilter := fun _ s => (s.filter, { s with filter := none }) } := fun q => absurd (getFilter_det q G s0) (by decide +kernel)

/-! ### PyImport_SetLazyImportsMode(): only 0 and 1, the answer is the old mode, nothing is stored -/
theorem setMode_wrong1 : ¬Law { fns with setMode := fun _ n s => (0, { s with mode := if n = 0 then 0 else 1 }) } := fun q => absurd (setMode_det q G 2 s0) (by decide +kernel)
theorem setMode_wrong2 : ¬Law { fns with setMode := fun _ n s => (s.mode, { s with mode := n }) } := fun q => absurd (setMode_det q G 2 s0) (by decide +kernel)
theorem setMode_wrong3 : ¬Law { fns with setMode := fun _ _ s => (0, s) } := fun q => absurd (setMode_det q G 2 s0) (by decide +kernel)

/-! ### PyImport_GetLazyImportsMode(): always 0, always 1, a bool -/
theorem getMode_wrong1 : ¬Law { fns with getMode := fun _ s => (0, s) } := fun q => absurd (getMode_det q G s0) (by decide +kernel)
theorem getMode_wrong2 : ¬Law { fns with getMode := fun _ s => (1, s) } := fun q => absurd (getMode_det q G { s0 with mode := 0 }) (by decide +kernel)
theorem getMode_wrong3 : ¬Law { fns with getMode := fun _ s => (if s.mode = 0 then 0 else 1, s) } := fun q => absurd (getMode_det q G { s0 with mode := 2 }) (by decide +kernel)

/-! ### The flags of dlopen(): RTLD_NOW always, a bool, set to 0; nothing is stored, they are added, the mode is set -/
theorem getDlopen_wrong1 : ¬Law { fns with getDlopen := fun _ s => (2, s) } := fun q => absurd (getDlopen_det q G s0) (by decide +kernel)
theorem getDlopen_wrong2 : ¬Law { fns with getDlopen := fun _ s => (if s.dlopen = 0 then 0 else 1, s) } := fun q => absurd (getDlopen_det q G s0) (by decide +kernel)
theorem getDlopen_wrong3 : ¬Law { fns with getDlopen := fun _ s => (s.dlopen, { s with dlopen := 0 }) } := fun q => absurd (getDlopen_det q G s0) (by decide +kernel)
theorem setDlopen_wrong1 : ¬Law { fns with setDlopen := fun _ _ s => s } := fun q => absurd (setDlopen_det q G 2 s0) (by decide +kernel)
theorem setDlopen_wrong2 : ¬Law { fns with setDlopen := fun _ n s => { s with dlopen := s.dlopen + n } } := fun q => absurd (setDlopen_det q G 2 s0) (by decide +kernel)
theorem setDlopen_wrong3 : ¬Law { fns with setDlopen := fun _ n s => { s with mode := n } } := fun q => absurd (setDlopen_det q G 2 s0) (by decide +kernel)

/-! ### _PyImport_InitDefaultImportFunc(): one function for both, a name that is not there is no error, the first is not stored when the second is not there -/
theorem initDefault_wrong1 : ¬Law { fns with initDefault := fun W s => let r := initDefault_ W s; (r.1, { r.2 with lazyImportFunc := r.2.importFunc }) } := fun q => absurd (initDefault_det q G s0) (by decide +kernel)
theorem initDefault_wrong2 : ¬Law { fns with initDefault := fun W s => (0, (initDefault_ W s).2) } := fun q => absurd (initDefault_det q (W0 41) s0) (by decide +kernel)
theorem initDefault_wrong3 : ¬Law { fns with initDefault := fun W s => let r := initDefault_ W s; if r.1 < 0 then (-1, { r.2 with importFunc := s.importFunc }) else r } := fun q => absurd (initDefault_det q (W0 60) s0) (by decide +kernel)

/-! ### _PyImport_IsDefaultImportFunc(): the other function, always 1, the other way round -/
theorem isDefault_wrong1 : ¬Law { fns with isDefault := fun _ f s => (if f = s.lazyImportFunc then 1 else 0, s) } := fun q => absurd (isDefault_det q G s0.importFunc s0) (by decide +kernel)
theorem isDefault_wrong2 : ¬Law { fns with isDefault := fun _ _ s => (1, s) } := fun q => absurd (isDefault_det q G (some [1]) s0) (by decide +kernel)
theorem isDefault_wrong3 : ¬Law { fns with isDefault := fun _ f s => (if f = s.importFunc then 0 else 1, s) } := fun q => absurd (isDefault_det q G s0.importFunc s0) (by decide +kernel)

/-! ### _PyImport_IsDefaultLazyImportFunc(): the other function, always 1, the other way round -/
theorem isDefaultLazy_wrong1 : ¬Law { fns with isDefaultLazy := fun _ f s => (if f = s.importFunc then 1 else 0, s) } := fun q => absurd (isDefaultLazy_det q G s0.lazyImportFunc s0) (by decide +kernel)
theorem isDefaultLazy_wrong2 : ¬Law { fns with isDefaultLazy := fun _ _ s => (1, s) } := fun q => absurd (isDefaultLazy_det q G (some [1]) s0) (by decide +kernel)
theorem isDefaultLazy_wrong3 : ¬Law { fns with isDefaultLazy := fun _ f s => (if f = s.lazyImportFunc then 0 else 1, s) } := fun q => absurd (isDefaultLazy_det q G s0.lazyImportFunc s0) (by decide +kernel)

/-! ### _imp.lock_held(): only the lock of this thread, None, the other way round -/
theorem lockHeld_wrong1 : ¬Law { fns with lockHeld := fun W s => (some (if s.mine then W.true_ else W.false_), s) } := fun q => absurd (lockHeld_det q G s0) (by decide +kernel)
theorem lockHeld_wrong2 : ¬Law { fns with lockHeld := fun W s => (some W.nothing, s) } := fun q => absurd (lockHeld_det q G s0) (by decide +kernel)
theorem lockHeld_wrong3 : ¬Law { fns with lockHeld := fun W s => (some (if s.locked then W.false_ else W.true_), s) } := fun q => absurd (lockHeld_det q G s0) (by decide +kernel)

/-! ### _imp.acquire_lock(): True, nothing is locked, the lock is given back -/
theorem acquireLock_wrong1 : ¬Law { fns with acquireLock := fun W s => (some W.true_, W.eff .lock s) } := fun q => absurd (acquireLock_det q G s0) (by decide +kernel)
theorem acquireLock_wrong2 : ¬Law { fns with acquireLock := fun W s => (some W.nothing, s) } := fun q => absurd (acquireLock_det q G s0) (by decide +kernel)
theorem acquireLock_wrong3 : ¬Law { fns with acquireLock := fun W s => (some W.nothing, W.eff .unlock s) } := fun q => absurd (acquireLock_det q G s0) (by decide +kernel)

/-! ### _imp.release_lock(): no check, the lock of another thread too, another text, True -/
theorem releaseLock_wrong1 : ¬Law { fns with releaseLock := fun W s => (some W.nothing, W.eff .unlock s) } := fun q => absurd (releaseLock_det q G s0) (by decide +kernel)
theorem releaseLock_wrong2 : ¬Law { fns with releaseLock := fun W s => if s.locked then (some W.nothing, W.eff .unlock s) else releaseLock_ W s } := fun q => absurd (releaseLock_det q G s0) (by decide +kernel)
theorem releaseLock_wrong3 : ¬Law { fns with releaseLock := fun W s => if s.mine then releaseLock_ W s else (none, fail_ W .runtimeError "cannot release un-acquired lock" s) } := fun q => absurd (releaseLock_det q G s0) (by decide +kernel)
theorem releaseLock_wrong4 : ¬Law { fns with releaseLock := fun W s => if s.mine then (some W.true_, W.eff .unlock s) else releaseLock_ W s } := fun q => absurd (releaseLock_det q G { s0 with mine := true }) (by decide +kernel)

/-! ### _imp.extension_suffixes(): the last is left out, the other way round, a failure is not looked at -/
theorem suffixes_wrong1 : ¬Law { fns with suffixes := fun W => suffixes_ { W with suffixes := W.suffixes.dropLast } } := fun q => absurd (suffixes_det q G s0) (by decide +kernel)
theorem suffixes_wrong2 : ¬Law { fns with suffixes := fun W => suffixes_ { W with suffixes := W.suffixes.reverse } } := fun q => absurd (suffixes_det q G s0) (by decide +kernel)
theorem suffixes_wrong3 : ¬Law { fns with suffixes := fun W s => let r := suffixes_ W s; (some (r.1.getD W.nothing), r.2) } := fun q => absurd (suffixes_det q (W0 32) s0) (by decide +kernel)

/-! ### _imp.init_frozen(): a module for each name, never one, a failure is None -/
theorem initFrozen_wrong1 : ¬Law { fns with initFrozen := fun W n s => let r := W.num (.importFrozen n) s; if r.1 < 0 then (none, r.2) else W.call (.addModule n) r.2 } := fun q => absurd (initFrozen_det q (W0 61) nm s0) (by decide +kernel)
theorem initFrozen_wrong2 : ¬Law { fns with initFrozen := fun W n s => let r := W.num (.importFrozen n) s; (some W.nothing, r.2) } := fun q => absurd (initFrozen_det q G nm s0) (by decide +kernel)
theorem initFrozen_wrong3 : ¬Law { fns with initFrozen := fun W n s => let r := initFrozen_ W n s; (some (r.1.getD W.nothing), r.2) } := fun q => absurd (initFrozen_det q (W0 34) nm s0) (by decide +kernel)

/-! ### _imp._override_frozen_modules_for_tests(): the old number comes out, only 0 and 1, the other field -/
theorem overrideFrozen_wrong1 : ¬Law { fns with overrideFrozen := fun W n s => W.call (.long s.overrideFrozen) { s with overrideFrozen := n } } := fun q => absurd (overrideFrozen_det q G (-1) s0) (by decide +kernel)
theorem overrideFrozen_wrong2 : ¬Law { fns with overrideFrozen := fun W n s => (some W.nothing, { s with overrideFrozen := if n = 0 then 0 else 1 }) } := fun q => absurd (overrideFrozen_det q G (-1) s0) (by decide +kernel)
theorem overrideFrozen_wrong3 : ¬Law { fns with overrideFrozen := fun W n s => (some W.nothing, { s with overrideMulti := n }) } := fun q => absurd (overrideFrozen_det q G (-1) s0) (by decide +kernel)

/-! ### _imp._override_multi_interp_extensions_check(): the new number comes out, the main interpreter too, None, another text -/
theorem overrideMulti_wrong1 : ¬Law { fns with overrideMulti := fun W n s => if W.main then overrideMulti_ W n s else W.call (.long n) { s with overrideMulti := n } } := fun q => absurd (overrideMulti_det q { G with main := false } (-1) s0) (by decide +kernel)
theorem overrideMulti_wrong2 : ¬Law { fns with overrideMulti := fun W n => overrideMulti_ { W with main := false } n } := fun q => absurd (overrideMulti_det q G (-1) s0) (by decide +kernel)
theorem overrideMulti_wrong3 : ¬Law { fns with overrideMulti := fun W n s => if W.main then overrideMulti_ W n s else (some W.nothing, { s with overrideMulti := n }) } := fun q => absurd (overrideMulti_det q { G with main := false } (-1) s0) (by decide +kernel)
theorem overrideMulti_wrong4 : ¬Law { fns with overrideMulti := fun W n s => if W.main then (none, fail_ W .runtimeError "cannot be used in the main interpreter" s) else overrideMulti_ W n s } := fun q => absurd (overrideMulti_det q G (-1) s0) (by decide +kernel)

/-! ### _imp.source_hash(): the highest byte first, the key without its sign, no key -/
theorem sourceHash_wrong1 : ¬Law { fns with sourceHash := fun W k l s => W.call (.bytes (low_ (W.keyedHash (k % 2 ^ 64).toNat l)).reverse) s } := fun q => absurd (sourceHash_det q G (-1) [1, 2] s0) (by decide +kernel)
theorem sourceHash_wrong2 : ¬Law { fns with sourceHash := fun W k => sourceHash_ W k.natAbs } := fun q => absurd (sourceHash_det q G (-1) [1, 2] s0) (by decide +kernel)
theorem sourceHash_wrong3 : ¬Law { fns with sourceHash := fun W _ => sourceHash_ W 0 } := fun q => absurd (sourceHash_det q G (-1) [1, 2] s0) (by decide +kernel)
end PyLean.CoreLibs.Imw.Wrong
