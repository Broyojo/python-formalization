import PyLean.CoreLibs.Cin.Proofs

/-! Functions that the laws of Cin refuse, each with one change: one call in a small world shows another answer than the law leaves. -/

namespace PyLean.CoreLibs.Cin.Wrong
open PyLean.CoreLibs.Flp (T cs)
open PyLean.CoreLibs.Cwx (Err)

deriving instance DecidableEq for Except
/-- Objects are numbers: below 20 an exact str, below 40 one of a subclass, 50 another one. A copy is the next number from the state on, and the str for the text of n is n + 100 in the state 0 and n + 200 later. No memory in the states 90 (for the tuple) and 91 (for a copy). -/
def W0 : World Nat Nat where
  sort n := if n < 20 then .exact else if n < 40 then .sub else .other
  typeName _ := List.replicate 600 'é'
  newTuple _ x := if x = 90 then (none, x) else (some 7, x + 1)
  copy v x := if x = 92 then (none, x) else (some (v + x), x + 1)
  intern v x := (v + 100 * (x + 1), x + 1)
def c0 : Con := ⟨1, 0, 1, 2, 0x0c, .good (4, true), .good (), .good (), .good 4, .good [0x20, 0x60, 0x20, 0x20], .good (), .good (), .good (), .good (), .good ()⟩
def f0 : T := cs "Objects/codeobject.c"

/-! ### should_intern_string(): always; letters of other alphabets pass; the underscore does not; the empty string does not -/
theorem should_wrong1 : ¬Law { fns with should := fun _ => 1 } := fun q => absurd (should_det q (cs "a b")) (by decide +kernel)
theorem should_wrong2 : ¬Law { fns with should := fun t => should_ (t.filter fun c => c.toNat < 128) } := fun q => absurd (should_det q (cs "é")) (by decide +kernel)
theorem should_wrong3 : ¬Law { fns with should := fun t => if t.contains '_' then 0 else should_ t } := fun q => absurd (should_det q (cs "a_1")) (by decide +kernel)
theorem should_wrong4 : ¬Law { fns with should := fun t => if t = [] then 0 else should_ t } := fun q => absurd (should_det q []) (by decide +kernel)

/-! ### validate_and_copy_tuple(): a subclass is no str; one of a subclass stays itself; the name of the type uncut; another class; no memory passed over -/
theorem names_wrong1 : ¬Law { fns with names := fun W l x => names_ { W with sort := fun o => if W.sort o = .sub then .other else W.sort o } l x } := fun q => absurd (names_det q W0 [1, 21, 2] 0) (by decide +kernel)
theorem names_wrong2 : ¬Law { fns with names := fun W l x => names_ { W with sort := fun o => if W.sort o = .sub then .exact else W.sort o } l x } := fun q => absurd (names_det q W0 [1, 21, 2] 0) (by decide +kernel)
theorem names_wrong3 : ¬Law { fns with names := fun W l x => names_ { W with typeName := fun o => (W.typeName o).take 200 } l x } := fun q => absurd (names_det q W0 [1, 50] 0) (by decide +kernel)
theorem names_wrong4 : ¬Law { fns with names := fun W l x => (match names_ W l x with | (.error ("TypeError", t), x) => (.error ("SystemError", t), x) | r => r) } := fun q => absurd (names_det q W0 [50] 0) (by decide +kernel)
theorem names_wrong5 : ¬Law { fns with names := fun W l x => (match names_ W l x with | (.error ("MemoryError", _), x) => (.error ("", []), x) | r => r) } := fun q => absurd (names_det q W0 [21] 91) (by decide +kernel)

/-! ### intern_strings(): from the first one on; a subclass passes; NULL is passed over; nothing is interned before the check; another class -/
theorem strings_wrong1 : ¬Law { fns with strings := fun W t x => (match strings_ W t.reverse x with | (r, t, x) => (r, t.reverse, x)) } := fun q => absurd (strings_det q W0 [some 1, some 2] 0) (by decide +kernel)
theorem strings_wrong2 : ¬Law { fns with strings := fun W t x => strings_ { W with sort := fun o => if W.sort o = .sub then .exact else W.sort o } t x } := fun q => absurd (strings_det q W0 [some 21] 0) (by decide +kernel)
theorem strings_wrong3 : ¬Law { fns with strings := fun W t x => if t.any Option.isNone then (.ok (), t, x) else strings_ W t x } := fun q => absurd (strings_det q W0 [none] 0) (by decide +kernel)
theorem strings_wrong4 : ¬Law { fns with strings := fun W t x => (match strings_ W t x with | (.error e, _) => (.error e, t, x) | r => r) } := fun q => absurd (strings_det q W0 [some 50, some 1] 0) (by decide +kernel)
theorem strings_wrong5 : ¬Law { fns with strings := fun W t x => (match strings_ W t x with | (.error (_, m), r) => (.error ("TypeError", m), r) | r => r) } := fun q => absurd (strings_det q W0 [some 50] 0) (by decide +kernel)

/-! ### _PyCode_Validate(): **kwargs is not counted; the keyword-only ones are not; an odd size passes; more by position only than arguments; the lengths are not compared; ValueError for a wrong object; any number of bytes -/
theorem validate_wrong1 : ¬Law { fns with validate := fun f c => validate_ f { c with flags := if c.flags < 0 then c.flags else 4 } } := fun q => absurd (validate_det q f0 { c0 with argcount := 2 }) (by decide +kernel)
theorem validate_wrong2 : ¬Law { fns with validate := fun f c => validate_ f { c with kwonly := min c.kwonly 0 } } := fun q => absurd (validate_det q f0 { c0 with kwonly := 2 }) (by decide +kernel)
theorem validate_wrong3 : ¬Law { fns with validate := fun f c => validate_ f { c with code := match c.code with | .good (n, e) => .good (2 * (n / 2), e) | s => s } } := fun q => absurd (validate_det q f0 { c0 with code := .good (3, true) }) (by decide +kernel)
theorem validate_wrong4 : ¬Law { fns with validate := fun f c => validate_ f { c with posonly := min c.posonly c.argcount } } := fun q => absurd (validate_det q f0 { c0 with posonly := 2 }) (by decide +kernel)
theorem validate_wrong5 : ¬Law { fns with validate := fun f c => validate_ f { c with lnames := match c.lnames, c.lkinds with | .good _, .good k => .good k.length | s, _ => s } } := fun q => absurd (validate_det q f0 { c0 with lnames := .good 5 }) (by decide +kernel)
theorem validate_wrong6 : ¬Law { fns with validate := fun f c => (match validate_ f c with | .error ("SystemError", t) => .error ("ValueError", t) | r => r) } := fun q => absurd (validate_det q f0 { c0 with name := .wrong }) (by decide +kernel)
theorem validate_wrong7 : ¬Law { fns with validate := fun f c => validate_ f { c with code := match c.code with | .good (n, e) => .good (n % 2147483648, e) | s => s } } := fun q => absurd (validate_det q f0 { c0 with code := .good (2147483648, true) }) (by decide +kernel)
end PyLean.CoreLibs.Cin.Wrong
