import PyLean.CoreLibs.Sqa.Proofs

/-! Functions that the laws of Sqa refuse, each with one change: one call in a small world shows another answer than the law leaves. -/

namespace PyLean.CoreLibs.Sqa.Wrong
open PyLean.CoreLibs.Flp (T cs)

deriving instance DecidableEq for St
abbrev S0 := List (List Int)
def note (s : St Nat S0) (l : List Int) : St Nat S0 := { s with out := s.out ++ [l] }
def fail (s : St Nat S0) (e : Nat) : St Nat S0 := { s with exc := some e }
def len (t : T) : Int := t.length
/-- The state is what was called. 0 is None, 1 True, 2 False; 40 and more are exceptions. The objects 10, 11, 12 and 13 are the texts 'normal', 'all', 'ALL' and no str. bad: the calls that can fail do so; mode is the mode that C has stored. -/
def W0 (tier2 nogil pymalloc bad : Bool) (mode : Int) : World Nat Nat S0 where
  nothing := 0
  true_ := 1
  false_ := 2
  tier2 := tier2
  gilDisabled := nogil
  pymalloc := pymalloc
  allocatedBlocks s := (1000, s)
  internedImmortal s := (20, s)
  interned s := (30, s)
  gilEnabled s := (0, s)
  mallocStats f s := (if bad then 0 else 1, note s [1, if f = .stderr then 2 else 0])
  fputc c f s := note s [2, c.toNat, if f = .stderr then 2 else 0]
  typeStats f s := note s [3, if f = .stderr then 2 else 0]
  deprecation := 9
  warn c t n s := if bad then (-1, fail s 41) else (0, note s [4, c, len t, n])
  clearTypes s := note s [5]
  invalidateAll n s := note s [6, n]
  clearUnused s := if bad then (-1, fail s 42) else (0, note s [7])
  runFile f t c x s := (if bad then -1 else 0, note s [8, if f = .stdin then 0 else 2, len t, c, x.1, x.2])
  fopen p m s := if p = 13 then (none, fail s 43) else (some 3, note s [9, p, len m])
  dumpExecutors f s := if bad then (-1, fail s 44) else (0, note s [10, f])
  fclose f s := note s [11, f]
  setFilter f s := if f = 13 then (-1, fail s 45) else (0, note s [12, f])
  getFilter s := (if bad then none else some 14, s)
  setMode n s := if bad then (-1, fail s 46) else (0, note s [13, n])
  getMode s := (mode, s)
  text o := if o = 10 then some (cs "normal") else if o = 11 then some (cs "all") else if o = 12 then some (cs "ALL") else none
  error c t := (match c with | .typeError => 100 | .valueError => 200 | .runtimeError => 300) + t.length
  make x s := if bad ∧ x = .long 0 then (none, fail s 47) else match x with
    | .long n => (some (1000 + n.toNat), s)
    | .ssize n => (some n.toNat, s)
    | .str t => (some (500 + t.length), s)
  newHashInfo s := (some 8, s)
  setItem o i v s := note s [14, o, i, v]
  hashName := cs "siphash13"
  hashBits := 64
  seedBits := 128
def G (bad : Bool) (mode : Int := 0) := W0 false false true bad mode
def s0 : St Nat S0 := ⟨none, false, 0, false, false, []⟩
/-- Ordinary calls -/
theorem lazy_use : setLazy_ (G false) 11 s0 = (some 0, { s0 with out := [[13, 1]] }) ∧ (setLazy_ (G false) 10 s0).2.out = [[13, 0]] ∧ getLazy_ (G false 1) s0 = (some 503, s0) ∧ setLazy_ (G false) 12 s0 = (none, { s0 with exc := some 230 }) := by decide +kernel
theorem filter_use : setFilter_ (G false) 14 s0 = (some 0, { s0 with out := [[12, 14]] }) ∧ getFilter_ (G false) s0 = (some 14, s0) ∧ getFilter_ (G true) s0 = (some 0, s0) := by decide +kernel
theorem caches_use : clearCaches_ (G false) s0 = (some 0, { s0 with out := [[5]] }) := by decide +kernel
theorem hashInfo_use : hashInfo_ (G false) s0 = (some 8, { s0 with out := [[14, 8, 0, 1064], [14, 8, 1, 2305843009213693951], [14, 8, 2, 315159], [14, 8, 3, 1000], [14, 8, 4, 1001003], [14, 8, 5, 509], [14, 8, 6, 1064], [14, 8, 7, 1128], [14, 8, 8, 1000]] }) := by decide +kernel

/-! ### Numbers: the interned ones, always 0, the number is changed -/
theorem allocatedBlocks_wrong1 : ¬Law { fns with allocatedBlocks := fun W => W.interned } := fun q => absurd (allocatedBlocks_det q (G false) s0) (by decide +kernel)
theorem allocatedBlocks_wrong2 : ¬Law { fns with allocatedBlocks := fun _ s => (0, s) } := fun q => absurd (allocatedBlocks_det q (G false) s0) (by decide +kernel)
theorem allocatedBlocks_wrong3 : ¬Law { fns with allocatedBlocks := fun W s => ((W.allocatedBlocks s).1 - 1, (W.allocatedBlocks s).2) } := fun q => absurd (allocatedBlocks_det q (G false) s0) (by decide +kernel)
/-! ### getunicodeinternedsize(): the other way round, always all, only 1 is true -/
theorem internedSize_wrong1 : ¬Law { fns with internedSize := fun W n => internedSize_ W (if n = 0 then 1 else 0) } := fun q => absurd (internedSize_det q (G false) s0 0) (by decide +kernel)
theorem internedSize_wrong2 : ¬Law { fns with internedSize := fun W _ => W.interned } := fun q => absurd (internedSize_det q (G false) s0 1) (by decide +kernel)
theorem internedSize_wrong3 : ¬Law { fns with internedSize := fun W n s => if n = 1 then W.internedImmortal s else W.interned s } := fun q => absurd (internedSize_det q (G false) s0 2) (by decide +kernel)
/-! ### _debugmallocstats(): always a line end, never one, nothing of the types -/
theorem debugStats_wrong1 : ¬Law { fns with debugStats := fun W => debugStats_ { W with mallocStats := fun f s => (1, (W.mallocStats f s).2) } } := fun q => absurd (debugStats_det q (G true) s0) (by decide +kernel)
theorem debugStats_wrong2 : ¬Law { fns with debugStats := fun W => debugStats_ { W with fputc := fun _ _ s => s } } := fun q => absurd (debugStats_det q (G false) s0) (by decide +kernel)
theorem debugStats_wrong3 : ¬Law { fns with debugStats := fun W => debugStats_ { W with typeStats := fun _ s => s } } := fun q => absurd (debugStats_det q (G false) s0) (by decide +kernel)
/-! ### _clear_type_cache(): no warning, a warning that is an error is not looked at, another level, another text -/
theorem clearTypeCache_wrong1 : ¬Law { fns with clearTypeCache := fun W s => (some W.nothing, W.clearTypes s) } := fun q => absurd (clearTypeCache_det q (G false) s0) (by decide +kernel)
theorem clearTypeCache_wrong2 : ¬Law { fns with clearTypeCache := fun W => clearTypeCache_ { W with warn := fun c t n s => (0, (W.warn c t n s).2) } } := fun q => absurd (clearTypeCache_det q (G true) s0) (by decide +kernel)
theorem clearTypeCache_wrong3 : ¬Law { fns with clearTypeCache := fun W => clearTypeCache_ { W with warn := fun c t _ => W.warn c t 2 } } := fun q => absurd (clearTypeCache_det q (G false) s0) (by decide +kernel)
theorem clearTypeCache_wrong4 : ¬Law { fns with clearTypeCache := fun W => clearTypeCache_ { W with warn := fun c _ => W.warn c (cs "sys._clear_type_cache() is deprecated") } } := fun q => absurd (clearTypeCache_det q (G false) s0) (by decide +kernel)
/-! ### _clear_internal_caches(): the types stay, the executors stay, an error is not looked at -/
theorem clearCaches_wrong1 : ¬Law { fns with clearCaches := fun W => clearCaches_ { W with clearTypes := fun s => s } } := fun q => absurd (clearCaches_det q (G false) s0) (by decide +kernel)
theorem clearCaches_wrong2 : ¬Law { fns with clearCaches := fun W => clearCaches_ { W with tier2 := false } } := fun q => absurd (clearCaches_det q (W0 true false true false 0) s0) (by decide +kernel)
theorem clearCaches_wrong3 : ¬Law { fns with clearCaches := fun W => clearCaches_ { W with clearUnused := fun s => (0, (W.clearUnused s).2) } } := fun q => absurd (clearCaches_det q (W0 false true true true 0) s0) (by decide +kernel)
/-! ### is_finalizing(): the other way round, always False, None -/
theorem isFinalizing_wrong1 : ¬Law { fns with isFinalizing := fun W s => (some (bool_ W (if s.finalizing then 0 else 1)), s) } := fun q => absurd (isFinalizing_det q (G false) s0) (by decide +kernel)
theorem isFinalizing_wrong2 : ¬Law { fns with isFinalizing := fun W s => (some W.false_, s) } := fun q => absurd (isFinalizing_det q (G false) { s0 with finalizing := true }) (by decide +kernel)
theorem isFinalizing_wrong3 : ¬Law { fns with isFinalizing := fun W s => (some W.nothing, s) } := fun q => absurd (isFinalizing_det q (G false) s0) (by decide +kernel)
/-! ### _get_cpu_count_config(): at least 1, always -1, one too much -/
theorem cpuCount_wrong1 : ¬Law { fns with cpuCount := fun _ s => (max 1 s.cpuCount, s) } := fun q => absurd (q.cpuCount (G false) { s0 with cpuCount := -1 }) (by decide +kernel)
theorem cpuCount_wrong2 : ¬Law { fns with cpuCount := fun _ s => (-1, s) } := fun q => absurd (q.cpuCount (G false) { s0 with cpuCount := 4 }) (by decide +kernel)
theorem cpuCount_wrong3 : ¬Law { fns with cpuCount := fun _ s => (s.cpuCount + 1, s) } := fun q => absurd (q.cpuCount (G false) s0) (by decide +kernel)
/-! ### _baserepl(): NULL for an error, the file is closed, another name -/
theorem baserepl_wrong1 : ¬Law { fns with baserepl := fun W s => let r := W.runFile .stdin (cs "<stdin>") 0 (0, 15) s; (if r.1 < 0 then none else some W.nothing, r.2) } := fun q => absurd (q.baserepl (G true) s0) (by decide +kernel)
theorem baserepl_wrong2 : ¬Law { fns with baserepl := fun W => baserepl_ { W with runFile := fun f t _ => W.runFile f t 1 } } := fun q => absurd (q.baserepl (G false) s0) (by decide +kernel)
theorem baserepl_wrong3 : ¬Law { fns with baserepl := fun W => baserepl_ { W with runFile := fun f _ => W.runFile f (cs "<string>") } } := fun q => absurd (q.baserepl (G false) s0) (by decide +kernel)
/-! ### _is_gil_enabled(): False with the GIL, always True, the macro alone -/
theorem gilEnabled_wrong1 : ¬Law { fns with gilEnabled := fun W => W.gilEnabled } := fun q => absurd (gilEnabled_det q (G false) s0) (by decide +kernel)
theorem gilEnabled_wrong2 : ¬Law { fns with gilEnabled := fun _ s => (1, s) } := fun q => absurd (gilEnabled_det q (W0 false true true false 0) s0) (by decide +kernel)
theorem gilEnabled_wrong3 : ¬Law { fns with gilEnabled := fun W s => (if W.gilDisabled then 0 else 2, s) } := fun q => absurd (gilEnabled_det q (G false) s0) (by decide +kernel)
/-! ### _dump_tracelets(): an error leaves the file open, an error is not looked at, text mode -/
theorem dumpTracelets_wrong1 : ¬Law { fns with dumpTracelets := fun W p s => match W.fopen p (cs "wb") s with
    | (none, s) => (none, s)
    | (some f, s) => let (e, s) := W.dumpExecutors f s; if e ≠ 0 then (none, s) else (some W.nothing, W.fclose f s) } := fun q => absurd (dumpTracelets_det q (G true) s0 10) (by decide +kernel)
theorem dumpTracelets_wrong2 : ¬Law { fns with dumpTracelets := fun W => dumpTracelets_ { W with dumpExecutors := fun f s => (0, (W.dumpExecutors f s).2) } } := fun q => absurd (dumpTracelets_det q (G true) s0 10) (by decide +kernel)
theorem dumpTracelets_wrong3 : ¬Law { fns with dumpTracelets := fun W => dumpTracelets_ { W with fopen := fun p _ => W.fopen p (cs "w") } } := fun q => absurd (dumpTracelets_det q (G false) s0 10) (by decide +kernel)
/-! ### _jit: is_available() is is_enabled(), always 0, always 1; is_enabled() says what the build can do, or what runs; is_active() says what is enabled -/
theorem jitAvailable_wrong1 : ¬Law { fns with jitAvailable := fun _ => jitEnabled_ } := fun q => absurd (jitAvailable_det q (W0 true false true false 0) s0) (by decide +kernel)
theorem jitAvailable_wrong2 : ¬Law { fns with jitAvailable := fun _ s => (0, s) } := fun q => absurd (jitAvailable_det q (W0 true false true false 0) s0) (by decide +kernel)
theorem jitAvailable_wrong3 : ¬Law { fns with jitAvailable := fun _ s => (1, s) } := fun q => absurd (jitAvailable_det q (G false) s0) (by decide +kernel)
theorem jitEnabled_wrong1 : ¬Law { fns with jitEnabled := fun W => jitAvailable_ W } := fun q => absurd (jitEnabled_det q (W0 true false true false 0) s0) (by decide +kernel)
theorem jitEnabled_wrong2 : ¬Law { fns with jitEnabled := fun _ => jitActive_ } := fun q => absurd (jitEnabled_det q (G false) { s0 with jit := true }) (by decide +kernel)
theorem jitEnabled_wrong3 : ¬Law { fns with jitEnabled := fun _ s => (0, s) } := fun q => absurd (jitEnabled_det q (G false) { s0 with jit := true }) (by decide +kernel)
theorem jitActive_wrong1 : ¬Law { fns with jitActive := fun _ => jitEnabled_ } := fun q => absurd (jitActive_det q (G false) { s0 with jit := true }) (by decide +kernel)
theorem jitActive_wrong2 : ¬Law { fns with jitActive := fun W => jitAvailable_ W } := fun q => absurd (jitActive_det q (W0 true false true false 0) s0) (by decide +kernel)
theorem jitActive_wrong3 : ¬Law { fns with jitActive := fun _ s => (0, s) } := fun q => absurd (jitActive_det q (G false) { s0 with executor := true }) (by decide +kernel)
/-! ### set_lazy_imports_filter(): the filter is the answer, an error is not looked at, None is set always -/
theorem setFilter_wrong1 : ¬Law { fns with setFilter := fun W f s => let r := W.setFilter f s; if r.1 < 0 then (none, r.2) else (some f, r.2) } := fun q => absurd (setFilter_det q (G false) s0 14) (by decide +kernel)
theorem setFilter_wrong2 : ¬Law { fns with setFilter := fun W f s => (some W.nothing, (W.setFilter f s).2) } := fun q => absurd (setFilter_det q (G false) s0 13) (by decide +kernel)
theorem setFilter_wrong3 : ¬Law { fns with setFilter := fun W _ => setFilter_ W W.nothing } := fun q => absurd (setFilter_det q (G false) s0 14) (by decide +kernel)
/-! ### get_lazy_imports_filter(): NULL without a filter, always None, False without a filter -/
theorem getFilter_wrong1 : ¬Law { fns with getFilter := fun W => W.getFilter } := fun q => absurd (getFilter_det q (G true) s0) (by decide +kernel)
theorem getFilter_wrong2 : ¬Law { fns with getFilter := fun W s => (some W.nothing, s) } := fun q => absurd (getFilter_det q (G false) s0) (by decide +kernel)
theorem getFilter_wrong3 : ¬Law { fns with getFilter := fun W => getFilter_ { W with nothing := W.false_ } } := fun q => absurd (getFilter_det q (G true) s0) (by decide +kernel)
/-! ### set_lazy_imports(): the modes the other way round, another text, another class, each other str is 'normal', a failure of the setter is not looked at -/
theorem setLazy_wrong1 : ¬Law { fns with setLazy := fun W => setLazy_ { W with setMode := fun n => W.setMode (1 - n) } } := fun q => absurd (setLazy_det q (G false) s0 10) (by decide +kernel)
theorem setLazy_wrong2 : ¬Law { fns with setLazy := fun W => setLazy_ { W with error := fun c _ => W.error c (cs "mode must be a string") } } := fun q => absurd (setLazy_det q (G false) s0 13) (by decide +kernel)
theorem setLazy_wrong3 : ¬Law { fns with setLazy := fun W => setLazy_ { W with error := fun _ => W.error .typeError } } := fun q => absurd (setLazy_det q (G false) s0 12) (by decide +kernel)
theorem setLazy_wrong4 : ¬Law { fns with setLazy := fun W => setLazy_ { W with text := fun o => (W.text o).map fun t => if t = cs "all" then t else cs "normal" } } := fun q => absurd (setLazy_det q (G false) s0 12) (by decide +kernel)
theorem setLazy_wrong5 : ¬Law { fns with setLazy := fun W => setLazy_ { W with setMode := fun n s => (0, (W.setMode n s).2) } } := fun q => absurd (setLazy_det q (G true) s0 10) (by decide +kernel)
/-! ### get_lazy_imports(): always 'normal', another mode is 'all', another text -/
theorem getLazy_wrong1 : ¬Law { fns with getLazy := fun W => W.make (.str (cs "normal")) } := fun q => absurd (getLazy_det q (G false 1) s0) (by decide +kernel)
theorem getLazy_wrong2 : ¬Law { fns with getLazy := fun W => getLazy_ { W with getMode := fun s => (min 1 (W.getMode s).1, (W.getMode s).2) } } := fun q => absurd (getLazy_det q (G false 2) s0) (by decide +kernel)
theorem getLazy_wrong3 : ¬Law { fns with getLazy := fun W => getLazy_ { W with error := fun c _ => W.error c (cs "unknown mode") } } := fun q => absurd (getLazy_det q (G false 2) s0) (by decide +kernel)
/-! ### get_hash_info(): another modulus, two fields the other way round, a failure is not looked at, imag is 0 -/
theorem hashInfo_wrong1 : ¬Law { fns with hashInfo := fun W => hashInfo_ { W with make := fun x => W.make (if x = .ssize (2 ^ 61 - 1) then .ssize (2 ^ 31 - 1) else x) } } := fun q => absurd (hashInfo_det q (G false) s0) (by decide +kernel)
theorem hashInfo_wrong2 : ¬Law { fns with hashInfo := fun W => hashInfo_ { W with hashBits := W.seedBits, seedBits := W.hashBits } } := fun q => absurd (hashInfo_det q (G false) s0) (by decide +kernel)
theorem hashInfo_wrong3 : ¬Law { fns with hashInfo := fun W => hashInfo_ { W with make := fun x s => match W.make x s with | (none, s) => (some W.nothing, s) | r => r } } := fun q => absurd (hashInfo_det q (G true) s0) (by decide +kernel)
theorem hashInfo_wrong4 : ¬Law { fns with hashInfo := fun W => hashInfo_ { W with make := fun x => W.make (if x = .long 1000003 then .long 0 else x) } } := fun q => absurd (hashInfo_det q (G false) s0) (by decide +kernel)
end PyLean.CoreLibs.Sqa.Wrong
