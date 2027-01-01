import PyLean.CoreLibs.Cmk.Proofs

/-! Functions that the laws of Cmk refuse, each with one change: one call in a small world shows another answer than the law leaves. -/

namespace PyLean.CoreLibs.Cmk.Wrong
open PyLean.CoreLibs.Flp (T cs)
open PyLean.CoreLibs.Cwx (Err)

deriving instance DecidableEq for Except
set_option synthInstance.maxSize 2000
set_option synthInstance.maxHeartbeats 400000
abbrev S0 := St Nat Nat
/-- Objects are numbers. 1 and 2 are two str 'a', 3 and 4 two str 'a b'; 1 and 3 stand for their texts. 10 is the tuple (2, 4), 11 a frozenset {2}, 12 the tuple (10, 11), 13 another object. 30 is code, 31 and 32 are kinds, 33 is a line table. The rest of the state is a number that notes what is called; 90 refuses memory. -/
def W0 : World Nat Nat where
  sort v := if v < 10 then .str else if v = 10 ∨ v = 12 then .tuple else if v = 11 then .frozen else .other
  text v := if v = 1 ∨ v = 2 then cs "a" else cs "a b"
  intern v n := (if v = 2 then 1 else if v = 4 then 3 else v, n)
  toTuple _ n := if n = 90 then (.error ("MemoryError", []), n) else (.ok (50, [2]), n)
  newSet _ _ n := (.ok 60, n)
  strings t s := if t = 99 then (.error ("SystemError", cs "x"), s) else (.ok (), { s with out := 10 * s.out + t % 10 })
  ranges n := n % 2 = 1
  special _ := true
  removeColumns _ s := (.ok 34, s)
  newCode _ n := if n = 90 then (none, n) else (some 70, n)
  quicken u _ on _ := if on then u.map fun (a, b) => (a, b + 1) else u
  notify e _ s := { s with out := s.out + match e with | .create => 1000 | .destroy => 2000 }
  emptyTuple n := (if n = 91 then none else some 20, n)
  fromString l n := (.ok (40 + l.length), n)
  decodeFS l n := if l = [0] then (.error ("UnicodeDecodeError", cs "x"), n) else (.ok (45 + l.length), n)
  newBytes l n := (if l.length = n then none else some (50 + l.length), n)
  noBytes := 21
def s0 (n : Nat) : S0 where
  tup o := if o = 10 then [some 2, some 4] else if o = 12 then [some 10, some 11, some 13] else if o = 22 then [some 1, some 2, some 3] else []
  byt o := if o = 30 then [128, 4, 128, 0, 33, 0] else if o = 31 then [32, 96, 128] else []
  code _ := none
  version := 7
  out := n
def con0 : Con Nat := ⟨2, 2, 1, 3, 30, 5, 33, 12, 23, 22, 31, 1, 0, 0, 0, 35⟩
abbrev Seen := List (List (Option Nat)) × List (List Nat) × Option (Code Nat) × Nat × Nat
def seenSt (s : S0) : Seen := ([10, 12, 20, 50].map s.tup, [30, 52, 58, 21].map s.byt, s.code 70, s.version, s.out)
def seenR (r : Res Nat Nat) : Option (Except Err Unit × Option Bool × Seen) := r.map fun r => (r.1, r.2.1, seenSt r.2.2)
def seenN {A : Type} (r : Option (Except Err A × S0)) : Option (Except Err A × Seen) := r.map fun r => (r.1, seenSt r.2)
/-- What is put in: 2 becomes 1 in the tuple inside, 4 stays since its text has a blank, and there is a new frozenset. -/
theorem consts_use : seenR (consts_ W0 3 12 (some false) (s0 1)) = some (.ok (), some true, [[some 1, some 4], [some 10, some 60, some 13], [], [some 1]], [[128, 4, 128, 0, 33, 0], [], [], []], none, 7, 1) := by decide +kernel

/-! ### intern_constants(): a tuple inside is passed over; a str with a blank is interned; a frozenset stays; *modified is not set; an error is passed over -/
theorem consts_wrong1 : ¬Law { fns with consts := fun W => consts_ { W with sort := fun v => if W.sort v = .tuple then .other else W.sort v } } := fun q => absurd (congrArg seenR (congrFun (congrFun (congrFun (consts_det q W0 3) 12) none) (s0 1))) (by decide +kernel)
theorem consts_wrong2 : ¬Law { fns with consts := fun W => consts_ { W with text := fun _ => cs "a" } } := fun q => absurd (congrArg seenR (congrFun (congrFun (congrFun (consts_det q W0 3) 12) none) (s0 1))) (by decide +kernel)
theorem consts_wrong3 : ¬Law { fns with consts := fun W => consts_ { W with sort := fun v => if W.sort v = .frozen then .other else W.sort v } } := fun q => absurd (congrArg seenR (congrFun (congrFun (congrFun (consts_det q W0 3) 12) none) (s0 1))) (by decide +kernel)
theorem consts_wrong4 : ¬Law { fns with consts := fun W n t m s => (consts_ W n t m s).map fun r => (r.1, m, r.2.2) } := fun q => absurd (congrArg seenR (congrFun (congrFun (congrFun (consts_det q W0 3) 12) (some false)) (s0 1))) (by decide +kernel)
theorem consts_wrong5 : ¬Law { fns with consts := fun W n t m s => (consts_ W n t m s).map fun r => (.ok (), r.2) } := fun q => absurd (congrArg seenR (congrFun (congrFun (congrFun (consts_det q W0 3) 12) none) (s0 90))) (by decide +kernel)

/-! ### intern_code_constants(): the constants are left out; the variables before the names; an error of the constants is passed over; the names are interned twice and the variables not -/
theorem internCode_wrong1 : ¬Law { fns with internCode := fun W _ con s => some (match W.strings con.names s with | (.ok _, s) => W.strings con.lnames s | r => r) } := fun q => absurd (congrArg seenN (internCode_det q W0 3 con0 (s0 1))) (by decide +kernel)
theorem internCode_wrong2 : ¬Law { fns with internCode := fun W n con s => internCode_ W n { con with names := con.lnames, lnames := con.names } s } := fun q => absurd (congrArg seenN (internCode_det q W0 3 con0 (s0 1))) (by decide +kernel)
theorem internCode_wrong3 : ¬Law { fns with internCode := fun W n con s => (internCode_ W n con s).map fun r => (.ok (), r.2) } := fun q => absurd (congrArg seenN (internCode_det q W0 3 { con0 with names := 99 } (s0 1))) (by decide +kernel)
theorem internCode_wrong4 : ¬Law { fns with internCode := fun W n con s => internCode_ W n { con with lnames := con.names } s } := fun q => absurd (congrArg seenN (internCode_det q W0 3 con0 (s0 1))) (by decide +kernel)

/-! ### init_code(): a stack of 0 stays; the frame without its own fields; the version number is not counted on; the names are not interned; the watchers hear of an end; the start of a generator expression is the first traceable instruction; a cell that is a variable is no cell; counters for no one -/
def init0 (F : Fns) : Con Nat × Seen := let r := F.init W0 70 con0 (s0 1); (r.1, seenSt r.2)
theorem init_det0 {F : Fns} (q : Law F) : init0 F = init0 fns := by unfold init0; rw [init_det q W0 70 con0 (s0 1) (by decide +kernel)]; rfl
theorem init_wrong1 : ¬Law { fns with init := fun W co con s => let r := init_ W co con s; (con, { r.2 with code := fun o => (r.2.code o).map fun c => { c with stacksize := con.stacksize } }) } := fun q => absurd (init_det0 q) (by decide +kernel)
theorem init_wrong2 : ¬Law { fns with init := fun W co con s => let r := init_ W co con s; (r.1, { r.2 with code := fun o => (r.2.code o).map fun c => { c with framesize := c.nlocalsplus + c.stacksize } }) } := fun q => absurd (init_det0 q) (by decide +kernel)
theorem init_wrong3 : ¬Law { fns with init := fun W co con s => let r := init_ W co con s; (r.1, { r.2 with version := s.version }) } := fun q => absurd (init_det0 q) (by decide +kernel)
theorem init_wrong4 : ¬Law { fns with init := fun W => init_ { W with intern := fun v x => (v, x) } } := fun q => absurd (init_det0 q) (by decide +kernel)
theorem init_wrong5 : ¬Law { fns with init := fun W => init_ { W with notify := fun _ => W.notify .destroy } } := fun q => absurd (init_det0 q) (by decide +kernel)
theorem init_wrong6 : ¬Law { fns with init := fun W co con s => let r := init_ W co con s; (r.1, { r.2 with code := fun o => (r.2.code o).map fun c => { c with firsttraceable := (unitsOf (s.byt con.code)).findIdx fun u => u.1 == 128 } }) } := fun q => absurd (init_det0 q) (by decide +kernel)
theorem init_wrong7 : ¬Law { fns with init := fun W co con s => let r := init_ W co con s; (r.1, { r.2 with code := fun o => (r.2.code o).map fun c => { c with ncellvars := howMany (s.byt con.lkinds) fun k => k.testBit 6 && !k.testBit 5 } }) } := fun q => absurd (init_det0 q) (by decide +kernel)
theorem init_wrong8 : ¬Law { fns with init := fun W => init_ { W with special := fun _ => false } } := fun q => absurd (init_det0 q) (by decide +kernel)

/-! ### _PyCode_New(): the columns always stay, or always go; no memory without an error; nothing is interned -/
theorem new_wrong1 : ¬Law { fns with new := fun W => new_ { W with ranges := fun _ => true } } := fun q => absurd (congrArg seenN (new_det q W0 rfl 3 { con0 with lnames := 22 } (s0 1))) (by decide +kernel)
theorem new_wrong2 : ¬Law { fns with new := fun W => new_ { W with ranges := fun _ => false } } := fun q => absurd (congrArg seenN (new_det q W0 rfl 3 { con0 with lnames := 23 } (s0 1))) (by decide +kernel)
theorem new_wrong3 : ¬Law { fns with new := fun W n con s => (new_ W n con s).map fun r => (match r.1 with | .error _ => .error ("", []) | r => r, r.2) } := fun q => absurd (congrArg seenN (new_det q W0 rfl 3 { con0 with names := 99 } (s0 1))) (by decide +kernel)
theorem new_wrong4 : ¬Law { fns with new := fun W => new_ { W with strings := fun _ s => (.ok (), s) } } := fun q => absurd (congrArg seenN (new_det q W0 rfl 3 con0 (s0 1))) (by decide +kernel)

/-! ### PyCode_NewEmpty(): another line; file name and name exchanged; RAISE_VARARGS with the argument 0; an error of the file name without its text; the stack is 0 -/
theorem empty_wrong1 : ¬Law { fns with empty := fun W n f g _ s => empty_ W n f g 1 s } := fun q => absurd (congrArg seenN (empty_det q W0 (fun _ => rfl) 3 [1] [1, 2] 5 (s0 1))) (by decide +kernel)
theorem empty_wrong2 : ¬Law { fns with empty := fun W n f g l s => empty_ W n g f l s } := fun q => absurd (congrArg seenN (empty_det q W0 (fun _ => rfl) 3 [1] [1, 2] 5 (s0 1))) (by decide +kernel)
theorem empty_wrong3 : ¬Law { fns with empty := fun W n f g l s => empty_ { W with quicken := fun u a b c => (W.quicken u a b c).map fun u => if u.1 = 103 then (103, 0) else u } n f g l s } := fun q => absurd (congrArg seenN (empty_det q W0 (fun _ => rfl) 3 [1] [1, 2] 5 (s0 1))) (by decide +kernel)
theorem empty_wrong4 : ¬Law { fns with empty := fun W n f g l s => (empty_ W n f g l s).map fun r => (match r.1 with | .error _ => .error ("", []) | r => r, r.2) } := fun q => absurd (congrArg seenN (empty_det q W0 (fun _ => rfl) 3 [0] [1, 2] 5 (s0 1))) (by decide +kernel)
end PyLean.CoreLibs.Cmk.Wrong
