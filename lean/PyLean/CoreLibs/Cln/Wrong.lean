import PyLean.CoreLibs.Cln.Proofs

/-! Functions that the laws of Cln refuse, each with one change: one call in a small world shows another answer than the law leaves. -/

namespace PyLean.CoreLibs.Cln.Wrong
open PyLean.CoreLibs.Flp (T cs)
open PyLean.CoreLibs.Cwx (Err)

deriving instance DecidableEq for Except
/-- Objects are numbers; the rest of the state is the number of the next new tuple, and a call is refused when it is 90. -/
abbrev S0 := St Nat Nat
def W0 : World Nat Nat where
  newCache n := (n != 90, n)
  newTuple _ n := if n = 91 then (none, n) else (some n, n + 1)
/-- a (an argument and a cell), b (local), c (cell), d (free) -/
def co0 (c : Option (Field → Option Nat)) : Co Nat := ⟨[1, 2, 3, 4], [102, 32, 64, 128], 4, 2, 2, 1, c⟩
def s0 : S0 := ⟨co0 none, fun _ => [], 50⟩
/-- co_cellvars was asked for before. -/
def s1 : S0 := ⟨co0 (some fun f => if f = .cellvars then some 40 else none), fun o => if o = 40 then [some 1, some 3] else [], 50⟩
/-- all three were -/
def s2 : S0 := ⟨co0 (some fun f => match f with | .code => none | .varnames => some 41 | .cellvars => some 40 | .freevars => some 42), fun _ => [], 50⟩
/-- no memory for the cache, no memory for the tuple -/
def s3 : S0 := { s0 with out := 90 }
def s4 : S0 := { s0 with out := 91 }
theorem ok0 (c : Option (Field → Option Nat)) : Counted (co0 c) := by unfold Counted Sized Of co0; dsimp only; decide
def seen {A : Type} (r : Except Err A × S0) := (r.1, [Field.code, .varnames, .cellvars, .freevars].map fun f => r.2.co.cached.map (· f), [40, 50, 51].map r.2.tuples, r.2.out)

/-! ### _Py_set_localsplus_info(): one place too far; the kind of before is kept too; the name alone -/
theorem setInfo_wrong1 : ¬Law { fns with setInfo := fun i n k ns ks => setInfo_ (i + 1) n k ns ks } := fun q => absurd (setInfo_det q 0 7 32 [none, none] [0, 0] (by decide) (by decide)) (by decide +kernel)
theorem setInfo_wrong2 : ¬Law { fns with setInfo := fun i n k ns ks => setInfo_ i n (k ||| ks.getD i 0) ns ks } := fun q => absurd (setInfo_det q 0 7 32 [none, none] [64, 0] (by decide) (by decide)) (by decide +kernel)
theorem setInfo_wrong3 : ¬Law { fns with setInfo := fun i n k ns ks => ((setInfo_ i n k ns ks).1, ks) } := fun q => absurd (setInfo_det q 0 7 32 [none, none] [0, 0] (by decide) (by decide)) (by decide +kernel)

/-! ### get_localsplus_counts(): a local cell is no cell; a cell is a free one too; a NULL pointer gets a number; the last place is left out -/
theorem counts_wrong1 : ¬Law { fns with counts := fun n ks a b c => counts_ n (ks.map fun k => if k.testBit 5 then k &&& 32 else k) a b c } := fun q => absurd (counts_det q 4 [102, 32, 64, 128] (some 0) (some 0) (some 0) (by decide)) (by decide +kernel)
theorem counts_wrong2 : ¬Law { fns with counts := fun n ks a b c => ((counts_ n ks a b c).1, (counts_ n ks a b c).2.1, c.map fun _ => (ks.filter fun k => k ≥ 64).length) } := fun q => absurd (counts_det q 4 [102, 32, 64, 128] (some 0) (some 0) (some 0) (by decide)) (by decide +kernel)
theorem counts_wrong3 : ¬Law { fns with counts := fun n ks a _ _ => counts_ n ks a (some 0) (some 0) } := fun q => absurd (counts_det q 4 [102, 32, 64, 128] (some 0) none none (by decide)) (by decide +kernel)
theorem counts_wrong4 : ¬Law { fns with counts := fun n ks a b c => counts_ (n - 1) ks a b c } := fun q => absurd (counts_det q 4 [102, 32, 64, 128] (some 0) (some 0) (some 0) (by decide)) (by decide +kernel)

/-! ### get_localsplus_names(): all names; each kind only once (a local cell is no cell); no memory without an error -/
theorem names_wrong1 : ¬Law { fns with names := fun W _ n s => names_ W 255 n s } := fun q => absurd (congrArg seen (names_det q W0 32 4 s0 (ok0 _).1 (by decide))) (by decide +kernel)
theorem names_wrong2 : ¬Law { fns with names := fun W k n s => names_ W k n { s with co := { s.co with kinds := s.co.kinds.map fun k => if k.testBit 5 then 32 else k } } } := fun q => absurd (congrArg seen (names_det q W0 64 2 s0 (ok0 _).1 (by decide))) (by decide +kernel)
theorem names_wrong3 : ¬Law { fns with names := fun W k n s => (match names_ W k n s with | (.error _, s) => (.error ("", []), s) | r => r) } := fun q => absurd (congrArg seen (names_det q W0 32 2 s4 (ok0 _).1 (by decide))) (by decide +kernel)

/-! ### init_co_cached(): what is cached is lost; no memory is no error; nothing is made -/
theorem initCached_wrong1 : ¬Law { fns with initCached := fun W s => initCached_ W { s with co := { s.co with cached := none } } } := fun q => absurd (congrArg seen (initCached_det q W0 s1)) (by decide +kernel)
theorem initCached_wrong2 : ¬Law { fns with initCached := fun W s => (.ok 0, (initCached_ W s).2) } := fun q => absurd (congrArg seen (initCached_det q W0 s3)) (by decide +kernel)
theorem initCached_wrong3 : ¬Law { fns with initCached := fun W s => ((initCached_ W s).1, s) } := fun q => absurd (congrArg seen (initCached_det q W0 s0)) (by decide +kernel)

/-! ### get_cached_locals(): what is cached is not looked at; the tuple is not kept; it is kept in another field -/
theorem cachedLocals_wrong1 : ¬Law { fns with cachedLocals := fun W f k n s => cachedLocals_ W f k n { s with co := { s.co with cached := some fun _ => none } } } := fun q => absurd (congrArg seen (cachedLocals_det q W0 .cellvars 64 s1 (Option.some_ne_none _) (ok0 _).1)) (by decide +kernel)
theorem cachedLocals_wrong2 : ¬Law { fns with cachedLocals := fun W f k n s => ((cachedLocals_ W f k n s).1, { (cachedLocals_ W f k n s).2 with co := s.co }) } := fun q => absurd (congrArg seen (cachedLocals_det q W0 .varnames 32 s1 (Option.some_ne_none _) (ok0 _).1)) (by decide +kernel)
theorem cachedLocals_wrong3 : ¬Law { fns with cachedLocals := fun W _ k n s => cachedLocals_ W .varnames k n s } := fun q => absurd (congrArg seen (cachedLocals_det q W0 .freevars 128 s1 (Option.some_ne_none _) (ok0 _).1)) (by decide +kernel)

/-! ### The nine getters. Each: the names of another kind; a new tuple in each call; no memory for the cache is passed over; no memory for the tuple is None -/
theorem varnames_wrong1 : ¬Law { fns with varnames := fun W s => (match initCached_ W s with | (.error e, s) => (.error e, s) | (.ok _, s) => cachedLocals_ W .varnames 0x40 s.co.ncellvars s) } := fun q => absurd (congrArg seen (varnames_det q W0 s0 (ok0 _))) (by decide +kernel)
theorem varnames_wrong2 : ¬Law { fns with varnames := fun W s => varnames_ W { s with co := { s.co with cached := none } } } := fun q => absurd (congrArg seen (varnames_det q W0 s2 (ok0 _))) (by decide +kernel)
theorem varnames_wrong3 : ¬Law { fns with varnames := fun W s => varnames_ { W with newCache := fun n => (true, n) } s } := fun q => absurd (congrArg seen (varnames_det q W0 s3 (ok0 _))) (by decide +kernel)
theorem varnames_wrong4 : ¬Law { fns with varnames := fun W s => (match varnames_ W s with | (.error _, s) => (.error ("", []), s) | r => r) } := fun q => absurd (congrArg seen (varnames_det q W0 s4 (ok0 _))) (by decide +kernel)
theorem varnamesC_wrong1 : ¬Law { fns with varnamesC := fun W s => (match initCached_ W s with | (.error e, s) => (.error e, s) | (.ok _, s) => cachedLocals_ W .varnames 0x40 s.co.ncellvars s) } := fun q => absurd (congrArg seen (varnamesC_det q W0 s0 (ok0 _))) (by decide +kernel)
theorem varnamesC_wrong2 : ¬Law { fns with varnamesC := fun W s => varnamesC_ W { s with co := { s.co with cached := none } } } := fun q => absurd (congrArg seen (varnamesC_det q W0 s2 (ok0 _))) (by decide +kernel)
theorem varnamesC_wrong3 : ¬Law { fns with varnamesC := fun W s => varnamesC_ { W with newCache := fun n => (true, n) } s } := fun q => absurd (congrArg seen (varnamesC_det q W0 s3 (ok0 _))) (by decide +kernel)
theorem varnamesC_wrong4 : ¬Law { fns with varnamesC := fun W s => (match varnamesC_ W s with | (.error _, s) => (.error ("", []), s) | r => r) } := fun q => absurd (congrArg seen (varnamesC_det q W0 s4 (ok0 _))) (by decide +kernel)
theorem varnamesG_wrong1 : ¬Law { fns with varnamesG := fun W s => (match initCached_ W s with | (.error e, s) => (.error e, s) | (.ok _, s) => cachedLocals_ W .varnames 0x40 s.co.ncellvars s) } := fun q => absurd (congrArg seen (varnamesG_det q W0 s0 (ok0 _))) (by decide +kernel)
theorem varnamesG_wrong2 : ¬Law { fns with varnamesG := fun W s => varnamesG_ W { s with co := { s.co with cached := none } } } := fun q => absurd (congrArg seen (varnamesG_det q W0 s2 (ok0 _))) (by decide +kernel)
theorem varnamesG_wrong3 : ¬Law { fns with varnamesG := fun W s => varnamesG_ { W with newCache := fun n => (true, n) } s } := fun q => absurd (congrArg seen (varnamesG_det q W0 s3 (ok0 _))) (by decide +kernel)
theorem varnamesG_wrong4 : ¬Law { fns with varnamesG := fun W s => (match varnamesG_ W s with | (.error _, s) => (.error ("", []), s) | r => r) } := fun q => absurd (congrArg seen (varnamesG_det q W0 s4 (ok0 _))) (by decide +kernel)
theorem cellvars_wrong1 : ¬Law { fns with cellvars := fun W s => (match initCached_ W s with | (.error e, s) => (.error e, s) | (.ok _, s) => cachedLocals_ W .cellvars 0x20 s.co.nlocals s) } := fun q => absurd (congrArg seen (cellvars_det q W0 s0 (ok0 _))) (by decide +kernel)
theorem cellvars_wrong2 : ¬Law { fns with cellvars := fun W s => cellvars_ W { s with co := { s.co with cached := none } } } := fun q => absurd (congrArg seen (cellvars_det q W0 s2 (ok0 _))) (by decide +kernel)
theorem cellvars_wrong3 : ¬Law { fns with cellvars := fun W s => cellvars_ { W with newCache := fun n => (true, n) } s } := fun q => absurd (congrArg seen (cellvars_det q W0 s3 (ok0 _))) (by decide +kernel)
theorem cellvars_wrong4 : ¬Law { fns with cellvars := fun W s => (match cellvars_ W s with | (.error _, s) => (.error ("", []), s) | r => r) } := fun q => absurd (congrArg seen (cellvars_det q W0 s4 (ok0 _))) (by decide +kernel)
theorem cellvarsC_wrong1 : ¬Law { fns with cellvarsC := fun W s => (match initCached_ W s with | (.error e, s) => (.error e, s) | (.ok _, s) => cachedLocals_ W .cellvars 0x20 s.co.nlocals s) } := fun q => absurd (congrArg seen (cellvarsC_det q W0 s0 (ok0 _))) (by decide +kernel)
theorem cellvarsC_wrong2 : ¬Law { fns with cellvarsC := fun W s => cellvarsC_ W { s with co := { s.co with cached := none } } } := fun q => absurd (congrArg seen (cellvarsC_det q W0 s2 (ok0 _))) (by decide +kernel)
theorem cellvarsC_wrong3 : ¬Law { fns with cellvarsC := fun W s => cellvarsC_ { W with newCache := fun n => (true, n) } s } := fun q => absurd (congrArg seen (cellvarsC_det q W0 s3 (ok0 _))) (by decide +kernel)
theorem cellvarsC_wrong4 : ¬Law { fns with cellvarsC := fun W s => (match cellvarsC_ W s with | (.error _, s) => (.error ("", []), s) | r => r) } := fun q => absurd (congrArg seen (cellvarsC_det q W0 s4 (ok0 _))) (by decide +kernel)
theorem cellvarsG_wrong1 : ¬Law { fns with cellvarsG := fun W s => (match initCached_ W s with | (.error e, s) => (.error e, s) | (.ok _, s) => cachedLocals_ W .cellvars 0x20 s.co.nlocals s) } := fun q => absurd (congrArg seen (cellvarsG_det q W0 s0 (ok0 _))) (by decide +kernel)
theorem cellvarsG_wrong2 : ¬Law { fns with cellvarsG := fun W s => cellvarsG_ W { s with co := { s.co with cached := none } } } := fun q => absurd (congrArg seen (cellvarsG_det q W0 s2 (ok0 _))) (by decide +kernel)
theorem cellvarsG_wrong3 : ¬Law { fns with cellvarsG := fun W s => cellvarsG_ { W with newCache := fun n => (true, n) } s } := fun q => absurd (congrArg seen (cellvarsG_det q W0 s3 (ok0 _))) (by decide +kernel)
theorem cellvarsG_wrong4 : ¬Law { fns with cellvarsG := fun W s => (match cellvarsG_ W s with | (.error _, s) => (.error ("", []), s) | r => r) } := fun q => absurd (congrArg seen (cellvarsG_det q W0 s4 (ok0 _))) (by decide +kernel)
theorem freevars_wrong1 : ¬Law { fns with freevars := fun W s => (match initCached_ W s with | (.error e, s) => (.error e, s) | (.ok _, s) => cachedLocals_ W .freevars 0x40 s.co.ncellvars s) } := fun q => absurd (congrArg seen (freevars_det q W0 s0 (ok0 _))) (by decide +kernel)
theorem freevars_wrong2 : ¬Law { fns with freevars := fun W s => freevars_ W { s with co := { s.co with cached := none } } } := fun q => absurd (congrArg seen (freevars_det q W0 s2 (ok0 _))) (by decide +kernel)
theorem freevars_wrong3 : ¬Law { fns with freevars := fun W s => freevars_ { W with newCache := fun n => (true, n) } s } := fun q => absurd (congrArg seen (freevars_det q W0 s3 (ok0 _))) (by decide +kernel)
theorem freevars_wrong4 : ¬Law { fns with freevars := fun W s => (match freevars_ W s with | (.error _, s) => (.error ("", []), s) | r => r) } := fun q => absurd (congrArg seen (freevars_det q W0 s4 (ok0 _))) (by decide +kernel)
theorem freevarsC_wrong1 : ¬Law { fns with freevarsC := fun W s => (match initCached_ W s with | (.error e, s) => (.error e, s) | (.ok _, s) => cachedLocals_ W .freevars 0x40 s.co.ncellvars s) } := fun q => absurd (congrArg seen (freevarsC_det q W0 s0 (ok0 _))) (by decide +kernel)
theorem freevarsC_wrong2 : ¬Law { fns with freevarsC := fun W s => freevarsC_ W { s with co := { s.co with cached := none } } } := fun q => absurd (congrArg seen (freevarsC_det q W0 s2 (ok0 _))) (by decide +kernel)
theorem freevarsC_wrong3 : ¬Law { fns with freevarsC := fun W s => freevarsC_ { W with newCache := fun n => (true, n) } s } := fun q => absurd (congrArg seen (freevarsC_det q W0 s3 (ok0 _))) (by decide +kernel)
theorem freevarsC_wrong4 : ¬Law { fns with freevarsC := fun W s => (match freevarsC_ W s with | (.error _, s) => (.error ("", []), s) | r => r) } := fun q => absurd (congrArg seen (freevarsC_det q W0 s4 (ok0 _))) (by decide +kernel)
theorem freevarsG_wrong1 : ¬Law { fns with freevarsG := fun W s => (match initCached_ W s with | (.error e, s) => (.error e, s) | (.ok _, s) => cachedLocals_ W .freevars 0x40 s.co.ncellvars s) } := fun q => absurd (congrArg seen (freevarsG_det q W0 s0 (ok0 _))) (by decide +kernel)
theorem freevarsG_wrong2 : ¬Law { fns with freevarsG := fun W s => freevarsG_ W { s with co := { s.co with cached := none } } } := fun q => absurd (congrArg seen (freevarsG_det q W0 s2 (ok0 _))) (by decide +kernel)
theorem freevarsG_wrong3 : ¬Law { fns with freevarsG := fun W s => freevarsG_ { W with newCache := fun n => (true, n) } s } := fun q => absurd (congrArg seen (freevarsG_det q W0 s3 (ok0 _))) (by decide +kernel)
theorem freevarsG_wrong4 : ¬Law { fns with freevarsG := fun W s => (match freevarsG_ W s with | (.error _, s) => (.error ("", []), s) | r => r) } := fun q => absurd (congrArg seen (freevarsG_det q W0 s4 (ok0 _))) (by decide +kernel)

/-! ### code._varname_from_oparg(): negative numbers count from the end; the next name; another text -/
theorem fromOparg_wrong1 : ¬Law { fns with fromOparg := fun co i => fromOparg_ co (if i < 0 then i + co.names.length else i) } := fun q => absurd (fromOparg_det q (co0 none) (-1)) (by decide +kernel)
theorem fromOparg_wrong2 : ¬Law { fns with fromOparg := fun co i => fromOparg_ co (i + 1) } := fun q => absurd (fromOparg_det q (co0 none) 0) (by decide +kernel)
theorem fromOparg_wrong3 : ¬Law { fns with fromOparg := fun co i => (match fromOparg_ co i with | .error _ => .error ("IndexError", cs "list index out of range") | r => r) } := fun q => absurd (fromOparg_det q (co0 none) 4) (by decide +kernel)
end PyLean.CoreLibs.Cln.Wrong
