import PyLean.CoreLibs.Cst.Proofs

/-! Functions that the laws of Cst refuse, each with one change: one call in a small world shows another answer than the law leaves. -/

namespace PyLean.CoreLibs.Cst.Wrong
open PyLean.CoreLibs.Flp (T cs)
open PyLean.CoreLibs.Cwx (Err)
open PyLean.CoreLibs.Ccd (Unit2)

deriving instance DecidableEq for Except
/-- Names are numbers, the name in place i is i. In this code 1 is read as a global name twice, 2 as an attribute, 1 as an attribute too, 3 as a global name. There is no memory for the name 9. -/
def co0 : Code Nat where
  caches _ := 0
  base := fun i => [(91, 2), (91, 3), (79, 4), (79, 2), (91, 6)].getD i.toNat (0, 0)
  len := 5
  name i := i
  room _ _ n := n != 9
def co9 : Code Nat := { co0 with base := fun i => [(91, 2), (91, 18), (91, 4)].getD i.toNat (0, 0), len := 3 }
def W0 : World Nat Nat where
  newSet n := (n != 90, n + 1)
  format c f o n := ((c, f ++ [Char.ofNat (48 + o)]), n + 1)
def none_ : Nat → Bool := fun _ => false
def only (k : Nat) : Nat → Bool := fun n => n == k
def e0 : Sets Nat := ⟨none_, none_⟩
def look (m : Nat → Bool) : List Bool := (List.range 10).map m
def seen (r : Int × Option Unbound × Option Int × Sets Nat) := (r.1, r.2.1, r.2.2.1, look r.2.2.2.globals, look r.2.2.2.attrs)
def arg : Arg Nat Nat → List Bool × Option Nat | .null => ([], none) | .set m => (look m, none) | .other o => ([], some o)
abbrev Seen1 := Except Err Unit × Counts
abbrev Seen2 := (List Bool × Option Nat) × (List Bool × Option Nat)
instance : DecidableEq Seen1 := instDecidableEqProd
instance : DecidableEq Seen2 := instDecidableEqProd
abbrev SeenS := Seen1 × Seen2 × Nat
instance : DecidableEq SeenS := instDecidableEqProd
def seenS (r : Except Err Unit × Counts × Arg Nat Nat × Arg Nat Nat × Nat) : SeenS := ((r.1, r.2.1), (arg r.2.2.1, arg r.2.2.2.1), r.2.2.2.2)
def seenV (r : Except Err Unit × Arg Nat Nat × Nat) := (r.1, arg r.2.1, r.2.2)
/-- An argument that is a cell, *args, a local, a hidden local, a cell, a free name -/
def ks : List Nat := [0x66, 0x2a, 0x20, 0x30, 0x40, 0x80]

/-! ### _PyCode_GetVarCounts(): a free name counts as a local; a cell that is an argument is no argument; *args counts as an argument by position; hidden ones are left out; the names are left out of the total; the names count as attributes -/
theorem varCounts_wrong1 : ¬Law { fns with varCounts := fun k n => varCounts_ (k.map (· % 128 ||| 0x20)) n } := fun q => absurd (varCounts_det q ks 2) (by decide +kernel)
theorem varCounts_wrong2 : ¬Law { fns with varCounts := fun k n => varCounts_ (k.map fun k => if k.testBit 6 then 0x40 else k) n } := fun q => absurd (varCounts_det q ks 2) (by decide +kernel)
theorem varCounts_wrong3 : ¬Law { fns with varCounts := fun k n => varCounts_ (k.map fun k => k &&& 0xf7) n } := fun q => absurd (varCounts_det q ks 2) (by decide +kernel)
theorem varCounts_wrong4 : ¬Law { fns with varCounts := fun k n => varCounts_ (k.filter fun k => !k.testBit 4) n } := fun q => absurd (varCounts_det q ks 2) (by decide +kernel)
theorem varCounts_wrong5 : ¬Law { fns with varCounts := fun k n => { varCounts_ k n with total := (varCounts_ k 0).total } } := fun q => absurd (varCounts_det q ks 2) (by decide +kernel)
theorem varCounts_wrong6 : ¬Law { fns with varCounts := fun k n => { varCounts_ k n with unbound := { total := n, attrs := n } } } := fun q => absurd (varCounts_det q ks 2) (by decide +kernel)

/-! ### identify_unbound_names(): one global name too many; a builtin before a global; the index is the argument itself; no memory passed over; counts written before the failure; attributes and globals changed; the sets stay as they were when memory fails; names of both not counted -/
theorem unbound_wrong1 : ¬Law { fns with unbound := fun co g b s c d => (match unbound_ co g b s c d with | (r, u, d, s) => (r, u.map fun u => { u with globals := u.globals + 1 }, d, s)) } := fun q => absurd (congrArg seen (unbound_det q co0 none none e0 (some {}) (some 0))) (by decide +kernel)
theorem unbound_wrong2 : ¬Law { fns with unbound := fun co g b s c d => unbound_ co (g.map fun g n => g n && !(b.map (· n)).getD false) b s c d } := fun q => absurd (congrArg seen (unbound_det q co0 (some (only 1)) (some (only 1)) e0 (some {}) (some 0))) (by decide +kernel)
theorem unbound_wrong3 : ¬Law { fns with unbound := fun co g b s c d => unbound_ { co with base := fun i => ((co.base i).1, 2 * (co.base i).2) } g b s c d } := fun q => absurd (congrArg seen (unbound_det q co0 none none e0 (some {}) (some 0))) (by decide +kernel)
theorem unbound_wrong4 : ¬Law { fns with unbound := fun co g b s c d => unbound_ { co with room := fun _ _ _ => true } g b s c d } := fun q => absurd (congrArg seen (unbound_det q co9 none none e0 (some {}) (some 0))) (by decide +kernel)
theorem unbound_wrong5 : ¬Law { fns with unbound := fun co g b s c d => (match unbound_ co g b s c d with | (-1, c, d, s) => (-1, c.map fun c => { c with total := 1 }, d, s) | r => r) } := fun q => absurd (congrArg seen (unbound_det q co9 none none e0 (some {}) (some 0))) (by decide +kernel)
theorem unbound_wrong6 : ¬Law { fns with unbound := fun co g b s c d => unbound_ { co with base := fun i => (if (co.base i).1 = 79 then 91 else if (co.base i).1 = 91 then 79 else (co.base i).1, (co.base i).2) } g b s c d } := fun q => absurd (congrArg seen (unbound_det q co0 none none e0 (some {}) (some 0))) (by decide +kernel)
theorem unbound_wrong8 : ¬Law { fns with unbound := fun co g b s c d => (match unbound_ co g b s c d with | (-1, c, d, _) => (-1, c, d, s) | r => r) } := fun q => absurd (congrArg seen (unbound_det q co9 none none e0 (some {}) (some 0))) (by decide +kernel)
theorem unbound_wrong7 : ¬Law { fns with unbound := fun co g b s c d => (match unbound_ co g b s c d with | (r, u, _, s) => (r, u, d, s)) } := fun q => absurd (congrArg seen (unbound_det q co0 none none e0 (some {}) (some 0))) (by decide +kernel)

/-! ### _PyCode_SetUnboundVarCounts(): a wrong object passes as NULL; another text; attrnames first; a set of the caller stays as it was; names of both are not added to the total; no memory for a set passed over; *counts is cleared by a failure -/
theorem setUnbound_wrong1 : ¬Law { fns with setUnbound := fun W co c g a gn bn x => setUnbound_ W co c (match g with | .other _ => .null | g => g) a gn bn x } := fun q => absurd (congrArg seenS (setUnbound_det q W0 co0 (varCounts_ ks 4) (.other 5) .null none none 0)) (by decide +kernel)
theorem setUnbound_wrong2 : ¬Law { fns with setUnbound := fun W co c g a gn bn x => setUnbound_ { W with format := fun c _ => W.format c (cs "expected a set, got %R") } co c g a gn bn x } := fun q => absurd (congrArg seenS (setUnbound_det q W0 co0 (varCounts_ ks 4) .null (.other 5) none none 0)) (by decide +kernel)
theorem setUnbound_wrong3 : ¬Law { fns with setUnbound := fun W co c g a gn bn x => (match a with | .other o => let r := W.format "TypeError" (cs "expected a set for \"attrnames\", got %R") o x; (.error r.1, c, g, a, r.2) | _ => setUnbound_ W co c g a gn bn x) } := fun q => absurd (congrArg seenS (setUnbound_det q W0 co0 (varCounts_ ks 4) (.other 4) (.other 5) none none 0)) (by decide +kernel)
theorem setUnbound_wrong4 : ¬Law { fns with setUnbound := fun W co c g a gn bn x => (match setUnbound_ W co c g a gn bn x with | (r, c, _, _, x) => (r, c, g, a, x)) } := fun q => absurd (congrArg seenS (setUnbound_det q W0 co0 (varCounts_ ks 4) (.set none_) .null none none 0)) (by decide +kernel)
theorem setUnbound_wrong5 : ¬Law { fns with setUnbound := fun W co c g a gn bn x => (match setUnbound_ W co c g a gn bn x with | (r, c', s) => (r, { c' with total := c.total }, s)) } := fun q => absurd (congrArg seenS (setUnbound_det q W0 co0 (varCounts_ ks 4) .null .null none none 0)) (by decide +kernel)
theorem setUnbound_wrong6 : ¬Law { fns with setUnbound := fun W co c g a gn bn x => setUnbound_ { W with newSet := fun x => (true, (W.newSet x).2) } co c g a gn bn x } := fun q => absurd (congrArg seenS (setUnbound_det q W0 co0 (varCounts_ ks 4) .null .null none none 90)) (by decide +kernel)
theorem setUnbound_wrong7 : ¬Law { fns with setUnbound := fun W co c g a gn bn x => (match setUnbound_ W co c g a gn bn x with | (.error e, _, s) => (.error e, {}, s) | r => r) } := fun q => absurd (congrArg seenS (setUnbound_det q W0 co9 (varCounts_ ks 4) .null .null none none 0)) (by decide +kernel)

/-! ### _PyCode_CheckNoInternalState(): co_extra passes; another text; the message is not stored; one is stored without co_extra -/
theorem internal_wrong1 : ¬Law { fns with internal := fun _ p => internal_ false p } := fun q => absurd (internal_det q true none) (by decide +kernel)
theorem internal_wrong2 : ¬Law { fns with internal := fun e p => tell_ (if e then some (cs "only basic functions are supported") else none) p } := fun q => absurd (internal_det q true (some none)) (by decide +kernel)
theorem internal_wrong3 : ¬Law { fns with internal := fun e p => ((internal_ e p).1, p) } := fun q => absurd (internal_det q true (some none)) (by decide +kernel)
theorem internal_wrong4 : ¬Law { fns with internal := fun e p => (match internal_ e p with | (1, p) => (1, p.map fun _ => none) | r => r) } := fun q => absurd (internal_det q false (some (some (cs "x")))) (by decide +kernel)

/-! ### _PyCode_CheckNoExternalState(): free names pass; unknown names are refused alone; globals before the closure; a known global passes; the message is not stored -/
theorem external_wrong1 : ¬Law { fns with external := fun c p => external_ { c with free := 0 } p } := fun q => absurd (external_det q { free := 1 } none) (by decide +kernel)
theorem external_wrong2 : ¬Law { fns with external := fun c p => external_ { c with unbound := { c.unbound with builtin := 1 } } p } := fun q => absurd (external_det q { unbound := { neither := 1 } } none) (by decide +kernel)
theorem external_wrong3 : ¬Law { fns with external := fun c p => external_ (if c.unbound.known > 0 then { c with free := 0 } else c) p } := fun q => absurd (external_det q { free := 1, unbound := { known := 1 } } (some none)) (by decide +kernel)
theorem external_wrong4 : ¬Law { fns with external := fun c p => external_ { c with unbound := { c.unbound with known := 0 } } p } := fun q => absurd (external_det q { unbound := { known := 1 } } none) (by decide +kernel)
theorem external_wrong5 : ¬Law { fns with external := fun c p => ((external_ c p).1, p) } := fun q => absurd (external_det q { free := 1 } (some none)) (by decide +kernel)

/-! ### _PyCode_VerifyStateless(): co_extra passes; builtinsns without builtins lets unknown names pass; free names pass; TypeError; the set of the caller stays as it was; unknown names are refused without builtinsns -/
theorem stateless_wrong1 : ¬Law { fns with stateless := fun W co k n _ g gn bn x => stateless_ W co k n false g gn bn x } := fun q => absurd (congrArg seenV (stateless_det q W0 co0 [0x20] 4 true .null none none 0)) (by decide +kernel)
theorem stateless_wrong2 : ¬Law { fns with stateless := fun W co k n e g gn bn x => stateless_ W co k n e g gn (bn.bind fun b => if (List.range 9).any fun i => b (co.name i) then some b else none) x } := fun q => absurd (congrArg seenV (stateless_det q W0 co0 [0x20] 4 false .null none (some none_) 0)) (by decide +kernel)
theorem stateless_wrong3 : ¬Law { fns with stateless := fun W co k n e g gn bn x => stateless_ W co (k.filter fun k => !k.testBit 7) n e g gn bn x } := fun q => absurd (congrArg seenV (stateless_det q W0 co0 ks 4 false .null none none 0)) (by decide +kernel)
theorem stateless_wrong4 : ¬Law { fns with stateless := fun W co k n e g gn bn x => (match stateless_ W co k n e g gn bn x with | (.error (_, t), s) => (.error ("TypeError", t), s) | r => r) } := fun q => absurd (congrArg seenV (stateless_det q W0 co0 ks 4 false .null none none 0)) (by decide +kernel)
theorem stateless_wrong5 : ¬Law { fns with stateless := fun W co k n e g gn bn x => (match stateless_ W co k n e g gn bn x with | (r, _, x) => (r, g, x)) } := fun q => absurd (congrArg seenV (stateless_det q W0 co0 [0x20] 4 false (.set none_) none none 0)) (by decide +kernel)
theorem stateless_wrong6 : ¬Law { fns with stateless := fun W co k n e g gn bn x => stateless_ W co k n e g gn (some (bn.getD fun _ => false)) x } := fun q => absurd (congrArg seenV (stateless_det q W0 co0 [0x20] 4 false .null none none 0)) (by decide +kernel)
end PyLean.CoreLibs.Cst.Wrong
