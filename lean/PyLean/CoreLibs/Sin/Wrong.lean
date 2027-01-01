import PyLean.CoreLibs.Sin.Whole

/-! Functions that the laws of Sin refuse, each with one change: one call in a small world shows another answer than the law leaves. -/

namespace PyLean.CoreLibs.Sin.Wrong
open PyLean.CoreLibs.Flp (T cs)

deriving instance DecidableEq for St
abbrev O0 := List Int
abbrev S0 := List O0
def tx (t : T) : O0 := (t.length : Int) :: t.map fun c => (c.toNat : Int)
def ty : Ty → Int | .hashInfo => 1 | .versionInfo => 2 | .flags => 3 | .asyncGenHooks => 4
/-- An object is the call that made it. -/
def code : Call O0 → O0
  | .str t => 10 :: tx t | .wide t => 11 :: tx t | .long n => [12, n] | .ssize n => [13, n]
  | .getKey d k => 14 :: d ++ tx k | .build f a b c => 15 :: tx f ++ tx a ++ tx b ++ tx c
  | .floatInfo => [16] | .intInfo => [17] | .threadInfo => [18] | .newDict => [19] | .newList n => [20, n] | .newTuple n => [21, n] | .newSeq t => [22, ty t]
  | .builtinNames => [23] | .asTuple l => 24 :: l | .callFunction f x a => 25 :: f ++ tx x ++ a | .namespace_ d => 26 :: d
  | .asList l => 27 :: l.flatMap tx | .xoptions l => 28 :: l.flatMap tx | .printer n => [29, n]
  | .modules => [30] | .lazyModules => [31] | .module n v => 32 :: v :: tx n | .moduleDict m => 33 :: m | .copy d => 34 :: d | .monitoring => [35]
def codeN : Num O0 → O0
  | .store d k v => 40 :: d ++ tx k ++ v | .init t b => [41, ty t, if b then 1 else 0] | .sort l => 42 :: l | .filenoStderr => [43]
  | .fixup m n d => 44 :: m ++ tx n ++ d | .setAttr k v => 45 :: tx k ++ v
/-- The state is what was called; the calls with the number `bad` fail. None is [0], True [1], False [2]. -/
def W0 (bad : Int) (nogil : Bool := false) (texts : Bool := true) : World O0 S0 where
  nothing := [0]
  true_ := [1]
  false_ := [2]
  id t := 3 :: tx t
  frozenset := [4]
  call c s := if (code c).head? = some bad then (none, { s with exc := some [99, bad] }) else (some (code c), { s with out := s.out ++ [code c] })
  num c s := if (codeN c).head? = some bad then (-1, { s with exc := some [99, bad] }) else (if codeN c = [43] then 2 else 0, { s with out := s.out ++ [codeN c] })
  setItem o i v s := { s with out := s.out ++ [50 :: (i : Int) :: o ++ v.getD [-1]] }
  fini t s := { s with out := s.out ++ [[51, ty t]] }
  version := cs "3.15.2"
  gitIdentifier := cs "v3.15.2"
  gitVersion := cs "abc"
  framework := []
  copyright := cs "C"
  platform := cs "linux"
  abiflags := if texts then some [] else none
  multiarch := if texts then some (cs "x86_64-linux-gnu") else none
  cacheTag := if texts then some (cs "cpython-315") else none
  bigEndian := false
  shortRepr := true
  gilDisabled := nogil
  debug := false
  wasi := false
  stdlibNames := [cs "abc", cs "ast"]
def s0 : St O0 S0 := ⟨none, none, none, []⟩
def G := W0 0
def hash (s : St O0 S0) : Option O0 × St O0 S0 := (some [5], s)
/-- python3 -i -X dev with PYTHONHASHSEED=42 -/
def c0 : Config := { parserDebug := 0, inspect := 1, interactive := 1, optimizationLevel := 0, writeBytecode := 1, userSiteDirectory := 1, siteImport := 1, useEnvironment := 1, verbose := 0, bytesWarning := 0, quiet := 0, useHashSeed := 1, hashSeed := 42, isolated := 0, devMode := 1, utf8Mode := 1, warnDefaultEncoding := 0, safePath := 0, intMaxStrDigits := 4300, enableGil := -1, threadInheritContext := 0, contextAwareWarnings := 0, lazyImports := -1, moduleSearchPathsSet := 0, moduleSearchPaths := [], executable := some (cs "/p"), baseExecutable := none, prefix_ := some (cs "/u"), basePrefix := none, execPrefix := none, baseExecPrefix := none, platlibdir := some (cs "lib"), pycachePrefix := none, argv := [cs "a"], origArgv := [cs "p", cs "a"], warnoptions := [], xoptions := [cs "dev"], stdlibDir := none }
/-- Ordinary calls -/
theorem version_use : (versionInfo_ G s0).2.out = [[22, 2], [12, 3], [50, 0, 22, 2, 12, 3], [12, 15], [50, 1, 22, 2, 12, 15], [12, 2], [50, 2, 22, 2, 12, 2], 10 :: tx (cs "final"), [50, 3, 22, 2] ++ 10 :: tx (cs "final"), [12, 0], [50, 4, 22, 2, 12, 0]] := by decide +kernel
theorem builtin_use : builtinNames_ G s0 = (some [24, 23], { s0 with out := [[23], [42, 23], [24, 23]] }) := by decide +kernel
theorem core_use : (initCore_ G hash c0 [6] s0).1 = .ok ∧ (updateConfig_ G c0 [6] s0).1 = 0 ∧ (create_ G hash c0 s0).1 = .ok := by decide +kernel

/-! ### make_version_info(): micro is 1, 'release', an exception is not looked at -/
theorem versionInfo_wrong1 : ¬Law { fns with versionInfo := fun W => versionInfo_ { W with call := fun c => match c with | .long 2 => W.call (.long 1) | c => W.call c } } := fun q => absurd (versionInfo_det q G s0) (by decide +kernel)
theorem versionInfo_wrong2 : ¬Law { fns with versionInfo := fun W => versionInfo_ { W with call := fun c => match c with | .str _ => W.call (.str (cs "release")) | c => W.call c } } := fun q => absurd (versionInfo_det q G s0) (by decide +kernel)
theorem versionInfo_wrong3 : ¬Law { fns with versionInfo := fun W s => match W.call (.newSeq .versionInfo) s with
    | (none, s) => (none, s)
    | (some v, s) => (some v, stored W v 0 [.long 3, .long 15, .long 2, .str (cs "final"), .long 0] s) } := fun q => absurd (versionInfo_det q (W0 10) s0) (by decide +kernel)
/-! ### set_flags_from_config(): a failure is not looked at, hash_randomization is 0 for each given seed, dont_write_bytecode is write_bytecode, sys.flags.gil is 1 in a build without the GIL too, dev_mode is a whole number -/
theorem setFlags_wrong1 : ¬Law { fns with setFlags := fun W c f s => (0, (setFlags_ W c f s).2) } := fun q => absurd (setFlags_det q (W0 12) c0 [7] s0) (by decide +kernel)
theorem setFlags_wrong2 : ¬Law { fns with setFlags := fun W c => setFlags_ W { c with hashSeed := 0 } } := fun q => absurd (setFlags_det q G c0 [7] s0) (by decide +kernel)
theorem setFlags_wrong3 : ¬Law { fns with setFlags := fun W c => setFlags_ W { c with writeBytecode := not_ c.writeBytecode } } := fun q => absurd (setFlags_det q G c0 [7] s0) (by decide +kernel)
theorem setFlags_wrong4 : ¬Law { fns with setFlags := fun W => setFlags_ { W with gilDisabled := false } } := fun q => absurd (setFlags_det q (W0 0 true) c0 [7] s0) (by decide +kernel)
theorem setFlags_wrong5 : ¬Law { fns with setFlags := fun W c o s => match W.call (.long 1) s with
    | (some one, _) => setFlags_ { W with true_ := one } c o s
    | _ => setFlags_ W c o s } := fun q => absurd (setFlags_det q G c0 [7] s0) (by decide +kernel)
/-! ### make_flags(): a failure is not looked at, another type, inspect is lost -/
theorem makeFlags_wrong1 : ¬Law { fns with makeFlags := fun W c s => match W.call (.newSeq .flags) s with
    | (none, s) => (none, s)
    | (some f, s) => (some f, (setFlags_ W c f s).2) } := fun q => absurd (makeFlags_det q (W0 12) c0 s0) (by decide +kernel)
theorem makeFlags_wrong2 : ¬Law { fns with makeFlags := fun W => makeFlags_ { W with call := fun c => match c with | .newSeq _ => W.call (.newSeq .versionInfo) | c => W.call c } } := fun q => absurd (makeFlags_det q G c0 s0) (by decide +kernel)
theorem makeFlags_wrong3 : ¬Law { fns with makeFlags := fun W c => makeFlags_ W { c with inspect := 0 } } := fun q => absurd (makeFlags_det q G c0 s0) (by decide +kernel)
/-! ### make_impl_info(): 'CPython', another hexversion, False for no cache tag, `_multiarch` is always left out, the version is lost -/
theorem implInfo_wrong1 : ¬Law { fns with implInfo := fun W => implInfo_ { W with call := fun c => match c with | .str t => W.call (.str (if t = cs "cpython" then cs "CPython" else t)) | c => W.call c } } := fun q => absurd (implInfo_det q G [8] s0) (by decide +kernel)
theorem implInfo_wrong2 : ¬Law { fns with implInfo := fun W => implInfo_ { W with call := fun c => match c with | .long _ => W.call (.long 0x030F01F0) | c => W.call c } } := fun q => absurd (implInfo_det q G [8] s0) (by decide +kernel)
theorem implInfo_wrong3 : ¬Law { fns with implInfo := fun W => implInfo_ { W with nothing := W.false_ } } := fun q => absurd (implInfo_det q (W0 0 false false) [8] s0) (by decide +kernel)
theorem implInfo_wrong4 : ¬Law { fns with implInfo := fun W => implInfo_ { W with multiarch := none } } := fun q => absurd (implInfo_det q G [8] s0) (by decide +kernel)
theorem implInfo_wrong5 : ¬Law { fns with implInfo := fun W _ => implInfo_ W W.nothing } := fun q => absurd (implInfo_det q G [8] s0) (by decide +kernel)
/-! ### make_abi_info(): 32 bits, free_threaded is the other way round, 'big', a failure of a store is not looked at -/
theorem abiInfo_wrong1 : ¬Law { fns with abiInfo := fun W => abiInfo_ { W with call := fun c => match c with | .long _ => W.call (.long 32) | c => W.call c } } := fun q => absurd (abiInfo_det q G s0) (by decide +kernel)
theorem abiInfo_wrong2 : ¬Law { fns with abiInfo := fun W => abiInfo_ { W with gilDisabled := !W.gilDisabled } } := fun q => absurd (abiInfo_det q G s0) (by decide +kernel)
theorem abiInfo_wrong3 : ¬Law { fns with abiInfo := fun W => abiInfo_ { W with bigEndian := !W.bigEndian } } := fun q => absurd (abiInfo_det q G s0) (by decide +kernel)
theorem abiInfo_wrong4 : ¬Law { fns with abiInfo := fun W => abiInfo_ { W with num := fun c s => (0, (W.num c s).2) } } := fun q => absurd (abiInfo_det q (W0 40) s0) (by decide +kernel)
/-! ### list_builtin_module_names(): not sorted, a list, a failure of the sort is not looked at -/
theorem builtinNames_wrong1 : ¬Law { fns with builtinNames := fun W s => match W.call .builtinNames s with
    | (none, s) => (none, s)
    | (some l, s) => W.call (.asTuple l) s } := fun q => absurd (builtinNames_det q G s0) (by decide +kernel)
theorem builtinNames_wrong2 : ¬Law { fns with builtinNames := fun W s => match W.call .builtinNames s with
    | (none, s) => (none, s)
    | (some l, s) => (some l, (W.num (.sort l) s).2) } := fun q => absurd (builtinNames_det q G s0) (by decide +kernel)
theorem builtinNames_wrong3 : ¬Law { fns with builtinNames := fun W => builtinNames_ { W with num := fun c s => (0, (W.num c s).2) } } := fun q => absurd (builtinNames_det q (W0 42) s0) (by decide +kernel)
/-! ### list_stdlib_module_names(): the tuple itself, the last name is lost, the names are the arguments of the call, a failure is not looked at -/
theorem stdlibNames_wrong1 : ¬Law { fns with stdlibNames := fun W => stdlibNames_ { W with call := fun c s => match c with | .callFunction _ _ a => (some a, s) | c => W.call c s } } := fun q => absurd (stdlibNames_det q G s0) (by decide +kernel)
theorem stdlibNames_wrong2 : ¬Law { fns with stdlibNames := fun W => stdlibNames_ { W with stdlibNames := W.stdlibNames.dropLast } } := fun q => absurd (stdlibNames_det q G s0) (by decide +kernel)
theorem stdlibNames_wrong3 : ¬Law { fns with stdlibNames := fun W => stdlibNames_ { W with call := fun c => match c with | .callFunction f _ a => W.call (.callFunction f (cs "O") a) | c => W.call c } } := fun q => absurd (stdlibNames_det q G s0) (by decide +kernel)
theorem stdlibNames_wrong4 : ¬Law { fns with stdlibNames := fun W => stdlibNames_ { W with call := fun c s => match c, W.call c s with | .str _, (none, s) => (some W.nothing, s) | _, r => r } } := fun q => absurd (stdlibNames_det q (W0 10) s0) (by decide +kernel)
/-! ### _PySys_SetPreliminaryStderr(): always file 1, another text, `__stderr__` is not set, a failure is not looked at -/
theorem stderr_wrong1 : ¬Law { fns with stderr := fun W => stderr_ { W with num := fun c s => match c with | .filenoStderr => (1, (W.num c s).2) | c => W.num c s } } := fun q => absurd (stderr_det q G [6] s0) (by decide +kernel)
theorem stderr_wrong2 : ¬Law { fns with stderr := fun W d s => match stderr_ W d s with | (.ok, s) => (.ok, s) | (.err f _, s) => (.err f (cs "can't initialize sys module"), s) } := fun q => absurd (stderr_det q (W0 29) [6] s0) (by decide +kernel)
theorem stderr_wrong3 : ¬Law { fns with stderr := fun W => stderr_ { W with num := fun c s => match c with | .store _ k _ => if k = cs "__stderr__" then (0, s) else W.num c s | c => W.num c s } } := fun q => absurd (stderr_det q G [6] s0) (by decide +kernel)
theorem stderr_wrong4 : ¬Law { fns with stderr := fun W d s => (.ok, (stderr_ W d s).2) } := fun q => absurd (stderr_det q (W0 40) [6] s0) (by decide +kernel)
/-! ### _PySys_InitCore(): maxunicode is 65535, abiflags is lost, one text for all, a failure is not looked at, `__excepthook__` is displayhook -/
theorem initCore_wrong1 : ¬Law { fns with initCore := fun W => initCore_ { W with call := fun c => match c with | .long 1114111 => W.call (.long 65535) | c => W.call c } } := fun q => absurd (initCore_det q G hash c0 [6] s0) (by decide +kernel)
theorem initCore_wrong2 : ¬Law { fns with initCore := fun W => initCore_ { W with abiflags := none } } := fun q => absurd (initCore_det q G hash c0 [6] s0) (by decide +kernel)
theorem initCore_wrong3 : ¬Law { fns with initCore := fun W h c d s => match initCore_ W h c d s with | (.ok, s) => (.ok, s) | (.err f _, s) => (.err f (cs "can't initialize sys module"), s) } := fun q => absurd (initCore_det q (W0 41) hash c0 [6] s0) (by decide +kernel)
theorem initCore_wrong4 : ¬Law { fns with initCore := fun W h c d s => (.ok, (initCore_ W h c d s).2) } := fun q => absurd (initCore_det q (W0 14) hash c0 [6] s0) (by decide +kernel)
theorem initCore_wrong5 : ¬Law { fns with initCore := fun W => initCore_ { W with call := fun c => match c with | .getKey d _ => W.call (.getKey d (cs "displayhook")) | c => W.call c } } := fun q => absurd (initCore_det q G hash c0 [6] s0) (by decide +kernel)
/-! ### _PySys_UpdateConfig(): sys.path is always set, orig_argv is argv, False for no pycache_prefix, a failure is not looked at, flags is not set -/
theorem updateConfig_wrong1 : ¬Law { fns with updateConfig := fun W c => updateConfig_ W { c with moduleSearchPathsSet := 1 } } := fun q => absurd (updateConfig_det q G c0 [6] s0) (by decide +kernel)
theorem updateConfig_wrong2 : ¬Law { fns with updateConfig := fun W c => updateConfig_ W { c with origArgv := c.argv } } := fun q => absurd (updateConfig_det q G c0 [6] s0) (by decide +kernel)
theorem updateConfig_wrong3 : ¬Law { fns with updateConfig := fun W => updateConfig_ { W with nothing := W.false_ } } := fun q => absurd (updateConfig_det q G c0 [6] s0) (by decide +kernel)
theorem updateConfig_wrong4 : ¬Law { fns with updateConfig := fun W c d s => (0, (updateConfig_ W c d s).2) } := fun q => absurd (updateConfig_det q (W0 45) c0 [6] s0) (by decide +kernel)
theorem updateConfig_wrong5 : ¬Law { fns with updateConfig := fun W => updateConfig_ { W with num := fun c s => match c with | .setAttr _ _ => (0, s) | c => W.num c s } } := fun q => absurd (updateConfig_det q G c0 [6] s0) (by decide +kernel)
/-! ### _PySys_Create(): one text for all, the module comes out of a failure too, the copy is not kept, a failure of stderr is not looked at -/
theorem create_wrong1 : ¬Law { fns with create := fun W h c s => match create_ W h c s with | (.ok, r) => (.ok, r) | (.err f _, r) => (.err f (cs "can't initialize sys module"), r) } := fun q => absurd (create_det q (W0 32) hash c0 s0) (by decide +kernel)
theorem create_wrong2 : ¬Law { fns with create := fun W h c s => match create_ W h c s with | (e, none, s) => (e, some W.nothing, s) | r => r } := fun q => absurd (create_det q (W0 29) hash c0 s0) (by decide +kernel)
theorem create_wrong3 : ¬Law { fns with create := fun W h c s => let r := create_ W h c s; (r.1, r.2.1, { r.2.2 with sysdictCopy := none }) } := fun q => absurd (create_det q G hash c0 s0) (by decide +kernel)
theorem create_wrong4 : ¬Law { fns with create := fun W h c s => match create_ W h c s with | (.err _ t, r) => (.err (cs "_PySys_Create") t, r) | r => r } := fun q => absurd (create_det q (W0 29) hash c0 s0) (by decide +kernel)
/-! ### _PySys_FiniTypes(): nothing, the flags stay, the other way round -/
theorem finiTypes_wrong1 : ¬Law { fns with finiTypes := fun _ s => s } := fun q => absurd (finiTypes_det q G s0) (by decide +kernel)
theorem finiTypes_wrong2 : ¬Law { fns with finiTypes := fun W => finiTypes_ { W with fini := fun t s => if t = .flags then s else W.fini t s } } := fun q => absurd (finiTypes_det q G s0) (by decide +kernel)
theorem finiTypes_wrong3 : ¬Law { fns with finiTypes := fun W s => [Ty.asyncGenHooks, .hashInfo, .flags, .versionInfo].foldl (fun s t => W.fini t s) s } := fun q => absurd (finiTypes_det q G s0) (by decide +kernel)
end PyLean.CoreLibs.Sin.Wrong
