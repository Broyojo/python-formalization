import PyLean.CoreLibs.Ccd.Proofs

/-! Functions that the laws of Ccd refuse, each with one change: one call in a small world shows another answer than the law leaves. -/

namespace PyLean.CoreLibs.Ccd.Wrong
open PyLean.CoreLibs.Flp (T cs)
open PyLean.CoreLibs.Cwx (Err)
open PyLean.CoreLibs.Cln (Field)

deriving instance DecidableEq for Except
abbrev S0 := St Nat Nat
def caches0 (op : Nat) : Nat := if op = 10 then 2 else 0
def code (l : List Unit2) (i : Int) : Unit2 := if i < 0 then (1, 1) else l.getD i.toNat (0, 0)
/-- Four units: an instruction with two cache entries and a return. As it stands now, the first one is specialized and its entries are in use. Objects are numbers, the rest of the state is the number of the next new one; 90 and 91 refuse the memory for the cache and for the bytes. -/
def W0 : World Nat Nat where
  caches := caches0
  raw _ i := [(200, 1), (7, 7), (8, 8), (33, 0)].getD i (0, 0)
  base _ := code [(10, 1), (9, 9), (9, 9), (33, 0)]
  newCache n := (n != 90, n)
  newBytes _ n := if n = 91 then (none, n) else (some n, n + 1)
def s1 : S0 := ⟨none, fun _ => [], 50⟩
def s2 : S0 := ⟨some fun f => if f = .code then some 40 else some 41, fun o => if o = 40 then [(10, 1), (0, 0), (0, 0), (33, 0)] else [], 50⟩
theorem starts0 {i : Nat} (h : Starts caches0 (W0.base 0) 4 i) : i = 0 ∨ i = 3 ∨ 4 ≤ i := by
  induction h with
  | first => exact .inl rfl
  | next _ l ih =>
    rcases ih with e | e | e
    · subst e; exact .inr (.inl (by decide +kernel))
    · subst e; exact .inr (.inr (by decide +kernel))
    · omega
theorem whole0 : AllWhole W0 4 := fun _ i h l => by
  rcases starts0 h with e | e | e
  · subst e; exact (by decide +kernel : 0 + W0.caches (W0.base 0 (0 : Nat)).1 < 4)
  · subst e; exact (by decide +kernel : 3 + W0.caches (W0.base 0 (3 : Nat)).1 < 4)
  · omega
def seen (r : Except Err Nat × S0) := (r.1, [Field.code, .varnames, .cellvars, .freevars].map fun f => r.2.cached.map (· f), [40, 50, 51].map r.2.bytes, r.2.out)

/-! ### deopt_code(): the cache entries stay; every unit is taken as an instruction; the code as it stands -/
theorem deopt_wrong1 : ¬Law { fns with deopt := fun c b n l => (deopt_ c b n n 0 l).zipIdx.map fun (u, i) => if u = (0, 0) then l.getD i u else u } := fun q => absurd (deopt_det q caches0 (W0.base 0) 4 [(200, 1), (7, 7), (8, 8), (33, 0)] rfl (whole0 0)) (by decide +kernel)
theorem deopt_wrong2 : ¬Law { fns with deopt := fun _ b n l => deopt_ (fun _ => 0) b n n 0 l } := fun q => absurd (deopt_det q caches0 (W0.base 0) 4 [(200, 1), (7, 7), (8, 8), (33, 0)] rfl (whole0 0)) (by decide +kernel)
theorem deopt_wrong3 : ¬Law { fns with deopt := fun _ _ _ l => l } := fun q => absurd (deopt_det q caches0 (W0.base 0) 4 [(200, 1), (7, 7), (8, 8), (33, 0)] rfl (whole0 0)) (by decide +kernel)

/-! ### _PyCode_GetCode(), PyCode_GetCode(), code_getcode(). Each: not kept; a new object in each call; the code as it stands now; no memory without an error -/
theorem getCode_wrong1 : ¬Law { fns with getCode := fun W n s => ((getCode_ W n s).1, { (getCode_ W n s).2 with cached := s.cached }) } := fun q => absurd (congrArg seen (getCode_det q W0 4 whole0 s1)) (by decide +kernel)
theorem getCode_wrong2 : ¬Law { fns with getCode := fun W n s => getCode_ W n { s with cached := none } } := fun q => absurd (congrArg seen (getCode_det q W0 4 whole0 s2)) (by decide +kernel)
theorem getCode_wrong3 : ¬Law { fns with getCode := fun W n s => getCode_ { W with caches := fun _ => 0, base := fun x i => W.raw x i.toNat } n s } := fun q => absurd (congrArg seen (getCode_det q W0 4 whole0 s1)) (by decide +kernel)
theorem getCode_wrong4 : ¬Law { fns with getCode := fun W n s => (match getCode_ W n s with | (.error _, s) => (.error ("", []), s) | r => r) } := fun q => absurd (congrArg seen (getCode_det q W0 4 whole0 { s1 with out := 91 })) (by decide +kernel)
theorem getCodeC_wrong1 : ¬Law { fns with getCodeC := fun W n s => ((getCodeC_ W n s).1, { (getCodeC_ W n s).2 with cached := s.cached }) } := fun q => absurd (congrArg seen (getCodeC_det q W0 4 whole0 s1)) (by decide +kernel)
theorem getCodeC_wrong2 : ¬Law { fns with getCodeC := fun W n s => getCodeC_ W n { s with cached := none } } := fun q => absurd (congrArg seen (getCodeC_det q W0 4 whole0 s2)) (by decide +kernel)
theorem getCodeC_wrong3 : ¬Law { fns with getCodeC := fun W n s => getCodeC_ { W with caches := fun _ => 0, base := fun x i => W.raw x i.toNat } n s } := fun q => absurd (congrArg seen (getCodeC_det q W0 4 whole0 s1)) (by decide +kernel)
theorem getCodeC_wrong4 : ¬Law { fns with getCodeC := fun W n s => (match getCodeC_ W n s with | (.error _, s) => (.error ("", []), s) | r => r) } := fun q => absurd (congrArg seen (getCodeC_det q W0 4 whole0 { s1 with out := 91 })) (by decide +kernel)
theorem getCodeG_wrong1 : ¬Law { fns with getCodeG := fun W n s => ((getCodeG_ W n s).1, { (getCodeG_ W n s).2 with cached := s.cached }) } := fun q => absurd (congrArg seen (getCodeG_det q W0 4 whole0 s1)) (by decide +kernel)
theorem getCodeG_wrong2 : ¬Law { fns with getCodeG := fun W n s => getCodeG_ W n { s with cached := none } } := fun q => absurd (congrArg seen (getCodeG_det q W0 4 whole0 s2)) (by decide +kernel)
theorem getCodeG_wrong3 : ¬Law { fns with getCodeG := fun W n s => getCodeG_ { W with caches := fun _ => 0, base := fun x i => W.raw x i.toNat } n s } := fun q => absurd (congrArg seen (getCodeG_det q W0 4 whole0 s1)) (by decide +kernel)
theorem getCodeG_wrong4 : ¬Law { fns with getCodeG := fun W n s => (match getCodeG_ W n s with | (.error _, s) => (.error ("", []), s) | r => r) } := fun q => absurd (congrArg seen (getCodeG_det q W0 4 whole0 { s1 with out := 91 })) (by decide +kernel)

/-! ### code_getcodeadaptive(): the plain code; kept as co_code; no memory without an error -/
theorem adaptive_wrong1 : ¬Law { fns with adaptive := fun W n s => adaptive_ { W with raw := fun x i => W.base x i } n s } := fun q => absurd (congrArg seen (adaptive_det q W0 4 s1)) (by decide +kernel)
theorem adaptive_wrong2 : ¬Law { fns with adaptive := fun W n s => (match s.cached.bind (· .code) with | some b => (.ok b, s) | none => adaptive_ W n s) } := fun q => absurd (congrArg seen (adaptive_det q W0 4 s2)) (by decide +kernel)
theorem adaptive_wrong3 : ¬Law { fns with adaptive := fun W n s => (match adaptive_ W n s with | (.error _, s) => (.error ("", []), s) | r => r) } := fun q => absurd (congrArg seen (adaptive_det q W0 4 { s1 with out := 91 })) (by decide +kernel)

/-! ### _PyCode_CheckPureFunction(): asynchronous generators pass; the text of coroutines for them; the message is not stored; one is stored for a plain function; coroutines before generators -/
theorem pure_wrong1 : ¬Law { fns with pure := fun f p => pure_ (f &&& 0x1ff) p } := fun q => absurd (pure_det q 0x200 none) (by decide +kernel)
theorem pure_wrong2 : ¬Law { fns with pure := fun f p => pure_ (if f.testBit 9 then f ||| 128 else f) p } := fun q => absurd (pure_det q 0x200 (some none)) (by decide +kernel)
theorem pure_wrong3 : ¬Law { fns with pure := fun f p => ((pure_ f p).1, p) } := fun q => absurd (pure_det q 0x20 (some none)) (by decide +kernel)
theorem pure_wrong4 : ¬Law { fns with pure := fun f p => (match pure_ f p with | (1, _) => (1, p.map fun _ => none) | r => r) } := fun q => absurd (pure_det q 3 (some (some (cs "x")))) (by decide +kernel)
theorem pure_wrong5 : ¬Law { fns with pure := fun f p => pure_ (if f.testBit 7 then 128 else f) p } := fun q => absurd (pure_det q 0xa0 (some none)) (by decide +kernel)

/-- A code object that runs for the first time: no table of monitoring, no executors. No instruction is specialized or instrumented, but a cache entry can have any number. -/
def R0 (l : List Unit2) : Reads := ⟨fun n => n, fun n => if n = 245 then 33 else 0, code l, none, none, none⟩
/-- `return x in y` after many calls: CONTAINS_OP (55) with its counter, whose lower byte is the number of INSTRUMENTED_LINE, and RETURN_VALUE -/
def hot : Reads := R0 [(55, 0), (253, 1), (33, 0)]
def caches1 (op : Nat) : Nat := if op = 55 then 1 else 0
theorem hot_none : onlyNone_ caches1 hot 3 3 [] = none := by decide +kernel
/-- The same function after fewer calls: 244 is no number for which a table is read. -/
theorem warm_zero : onlyNone_ caches1 (R0 [(55, 0), (244, 1), (33, 0)]) 3 3 [] = some 0 := by decide +kernel
/-- Without a generator flag, `def f(): pass` -/
theorem plain_one : onlyNone_ caches1 (R0 [(128, 0), (80, 7), (33, 0)]) 3 3 [] = some 1 := by decide +kernel

/-! ### _Py_GetBaseCodeUnit(), which the two functions call: the unit as it stands; 0 where it has no answer; the numbers of 237 and 253 not looked up; the argument of an executor not taken -/
theorem unit_wrong1 : ¬Law { fns with unit := fun R i => some (R.raw i) } := fun q => absurd (unit_det q (R0 [(245, 0)]) 0) (by decide +kernel)
theorem unit_wrong2 : ¬Law { fns with unit := fun R i => some ((unit_ R i).getD (0, 0)) } := fun q => absurd (unit_det q hot 1) (by decide +kernel)
theorem unit_wrong3 : ¬Law { fns with unit := fun R i => unit_ { R with lines := some fun _ => 0, per := some fun _ => 0 } i } := fun q => absurd (unit_det q { R0 [(253, 0)] with lines := some fun _ => 245 } 0) (by decide +kernel)
theorem unit_wrong4 : ¬Law { fns with unit := fun R i => (unit_ R i).map fun u => (u.1, (R.raw i).2) } := fun q => absurd (unit_det q { R0 [(254, 3)] with execs := some fun _ => some (81, 1) } 0) (by decide +kernel)

/-! ### _PyCode_ReturnsOnlyNone() and code_returns_only_none(). Each: a generator passes; any constant is None; each None of co_consts, not only the first; the last unit is not looked at; 0 where the unit in front of a return cannot be read -/
theorem onlyNone_wrong1 : ¬Law { fns with onlyNone := fun c R n _ cs => onlyNone_ c R n 0 cs } := fun q => absurd (onlyNone_det q caches0 (R0 [(80, 7), (33, 0)]) 2 32 []) (by decide +kernel)
theorem onlyNone_wrong2 : ¬Law { fns with onlyNone := fun c R n f cs => onlyNone_ c R n f (List.replicate cs.length true) } := fun q => absurd (onlyNone_det q caches0 (R0 [(81, 0), (33, 0)]) 2 0 [false, true]) (by decide +kernel)
theorem onlyNone_wrong3 : ¬Law { fns with onlyNone := fun c R n f cs => onlyNone_ c { R with raw := fun i => if (R.raw i).1 = 81 ∧ cs[(R.raw i).2]? = some true then (80, 7) else R.raw i } n f cs } := fun q => absurd (onlyNone_det q caches0 (R0 [(81, 1), (33, 0)]) 2 0 [true, true]) (by decide +kernel)
theorem onlyNone_wrong4 : ¬Law { fns with onlyNone := fun c R n f cs => onlyNone_ c R (n - 1) f cs } := fun q => absurd (onlyNone_det q caches0 (R0 [(80, 7), (33, 0), (82, 0), (33, 0)]) 4 0 []) (by decide +kernel)
theorem onlyNone_wrong5 : ¬Law { fns with onlyNone := fun c R n f cs => some ((onlyNone_ c R n f cs).getD 0) } := fun q => absurd (onlyNone_det q caches1 hot 3 3 []) (by decide +kernel)
theorem onlyNoneC_wrong1 : ¬Law { fns with onlyNoneC := fun c R n _ cs => onlyNone_ c R n 0 cs } := fun q => absurd (onlyNoneC_det q caches0 (R0 [(80, 7), (33, 0)]) 2 32 []) (by decide +kernel)
theorem onlyNoneC_wrong2 : ¬Law { fns with onlyNoneC := fun c R n f cs => onlyNone_ c R n f (List.replicate cs.length true) } := fun q => absurd (onlyNoneC_det q caches0 (R0 [(81, 0), (33, 0)]) 2 0 [false, true]) (by decide +kernel)
theorem onlyNoneC_wrong3 : ¬Law { fns with onlyNoneC := fun c R n f cs => onlyNone_ c { R with raw := fun i => if (R.raw i).1 = 81 ∧ cs[(R.raw i).2]? = some true then (80, 7) else R.raw i } n f cs } := fun q => absurd (onlyNoneC_det q caches0 (R0 [(81, 1), (33, 0)]) 2 0 [true, true]) (by decide +kernel)
theorem onlyNoneC_wrong4 : ¬Law { fns with onlyNoneC := fun c R n f cs => onlyNone_ c R (n - 1) f cs } := fun q => absurd (onlyNoneC_det q caches0 (R0 [(80, 7), (33, 0), (82, 0), (33, 0)]) 4 0 []) (by decide +kernel)
theorem onlyNoneC_wrong5 : ¬Law { fns with onlyNoneC := fun c R n f cs => some ((onlyNone_ c R n f cs).getD 0) } := fun q => absurd (onlyNoneC_det q caches1 hot 3 3 []) (by decide +kernel)
end PyLean.CoreLibs.Ccd.Wrong
