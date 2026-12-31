import PyLean.CoreLibs.Msp.Proofs
import PyLean.CoreLibs.Msp.Real

/-! Functions that the laws of Msp refuse, each with one change -/

namespace PyLean.CoreLibs.Msp.Wrong

open PyLean.CoreLibs.Gta PyLean.CoreLibs.Gta.Real

/-- 1 is the int -5, 2 the int 7, 3 a str, 4 an object, 5 a module, 6 a class m.X that is not ready, 7 one without a name, 8 a class that is ready; 9 is an int that is too large. -/
def tab : List Val := [.none, .int (-5), .int 7, .str none [97], .obj 0 {}, .obj 0 {}, .obj 0 {}, .obj 0 {}, .obj 0 {}, .int (2 ^ 63)]
def W0 : World Nat Out := Msp.Real.world { G := { names := [cs "X"] }, mods := [5], types := [(6, some [109, 46, 88], false), (7, none, false), (8, some [109, 46, 89], true)] }
/-- The writer has no memory in one step. -/
def W1 : World Nat Out := { W0 with write := fun t s => if t = cs ": " then (.error (.out 3), s) else (.ok (), s) }
def W2 : World Nat Out := { W0 with finish := fun s => (.error (.out 4), s) }
def s0 : R := { cur := none, mem := [], out := { tab := tab } }
def s1 : R := { s0 with cur := some (.out 1) }
def log (y : Bool × R) : List String := y.2.out.log
def cur (y : Bool × R) := y.2.cur
def mem (y : Bool × R) := y.2.mem

/-! ### The converters: None is an error, or stores 0; an exception that is set before is not seen; the name is not cut; the value is not stored, or a negative one passes -/
abbrev Conv := ∀ {O S : Type}, World O S → O → Bool → Nat → St O S → Bool × St O S
def noNone : Conv := fun W o _ p s => convert_ W o false p s
def zero : Conv := fun W o n p s => if n = true then (true, s.put p (.num "Py_ssize_t" 0)) else convert_ W o n p s
def blind : Conv := fun W o n p s => if n = true then (true, s) else if W.isIndex o s = true then match W.asIndexSize o s with | (.error e, s) => (false, { s with cur := some e }) | (.ok k, s) => (true, s.put p (.num "Py_ssize_t" k)) else convert_ W o n p s
def failed : Conv := fun W o n p s => (true, (convert_ W o n p s).2)
theorem convert_wrong1 : ¬Law { fns with convert := noNone } := fun q => absurd (congrArg Prod.fst ((q.convert W0 0 true 1 s0).none_ rfl)) (by decide +kernel)
theorem convert_wrong2 : ¬Law { fns with convert := zero } := fun q => absurd (congrArg mem ((q.convert W0 0 true 1 s0).none_ rfl)) (by decide +kernel)
theorem convert_wrong3 : ¬Law { fns with convert := blind } := fun q =>
  absurd (congrArg Prod.fst ((((q.convert { W0 with asIndexSize := fun _ s => (.ok (-1), s) } 1 false 1 s1).index rfl (by decide +kernel)).2 (-1) s1 rfl).1 (by decide))) (by decide +kernel)
theorem convert_wrong4 : ¬Law { fns with convert := failed } := fun q => absurd (congrArg Prod.fst ((q.convert W0 3 false 1 s0).other rfl (by decide +kernel))) (by decide +kernel)
theorem convert_wrong5 : ¬Law { fns with convert := failed } := fun q =>
  absurd (congrArg Prod.fst (((q.convert W0 9 false 1 s0).index rfl (by decide +kernel)).1 (.new "OverflowError" (cs "cannot fit 'int' into an index-sized integer")) s0 (by decide +kernel))) (by decide +kernel)
theorem nonNeg_wrong1 : ¬Law { fns with nonNeg := convert_ } := fun q => absurd (congrArg Prod.fst ((((q.nonNeg W0 1 false 1 s0).index rfl (by decide +kernel)).2 (-5) s0 (by decide +kernel)).2 (by decide) |>.2 (by decide))) (by decide +kernel)
theorem nonNeg_wrong2 : ¬Law { fns with nonNeg := fun W o n p s => let y := convertNonNeg_ W o n p s; if y.1 = false then (false, { y.2 with mem := s.mem }) else y } := fun q =>
  absurd (congrArg mem ((((q.nonNeg W0 1 false 1 s0).index rfl (by decide +kernel)).2 (-5) s0 (by decide +kernel)).2 (by decide) |>.2 (by decide))) (by decide +kernel)
theorem nonNeg_wrong3 : ¬Law { fns with nonNeg := fun W o _ p s => convertNonNeg_ W o false p s } := fun q => absurd (congrArg Prod.fst ((q.nonNeg W0 0 true 1 s0).none_ rfl)) (by decide +kernel)
theorem nonNeg_wrong4 : ¬Law { fns with nonNeg := fun W o n p s => if (convertNonNeg_ W o n p s).1 = false then (false, s.setString "ValueError" (b8 "argument cannot be negative")) else convertNonNeg_ W o n p s } := fun q =>
  absurd (congrArg cur ((q.nonNeg W0 3 false 1 s0).other rfl (by decide +kernel))) (by decide +kernel)

/-! ### What is put into a module: anything passes for a module; NULL without an exception stays without one; an exception that is set is replaced; the name is dropped; a failure is told as a success -/
theorem ref_wrong1 : ¬Law { fns with ref := fun W m n v s => addObjectRef_ { W with isModule := fun _ _ => true } m n v s } := fun q => absurd (congrArg Prod.fst ((q.ref W0 4 [97] (some 4) s0).noModule (by decide))) (by decide +kernel)
theorem ref_wrong2 : ¬Law { fns with ref := fun W m n v s => if v.isNone = true then (false, s) else addObjectRef_ W m n v s } := fun q => absurd (congrArg cur (((q.ref W0 5 [97] none s0).null (by decide) rfl).2 rfl)) (by decide +kernel)
theorem ref_wrong3 : ¬Law { fns with ref := fun W m n v s => addObjectRef_ W m n v { s with cur := none } } := fun q => absurd (congrArg cur (((q.ref W0 5 [97] none s1).null (by decide) rfl).1 (by decide))) (by decide +kernel)
theorem ref_wrong4 : ¬Law { fns with ref := fun W m _ v s => addObjectRef_ W m [] v s } := fun q => absurd (congrArg log (((q.ref W0 5 [97] (some 4) s0).set (by decide) 4 5 rfl rfl).2 () _ rfl)) (by decide +kernel)
theorem ref_wrong5 : ¬Law { fns with ref := fun W m n v s => (true, (addObjectRef_ W m n v s).2) } := fun q => absurd (congrArg Prod.fst (((q.ref W0 5 [255] (some 4) s0).set (by decide) 4 5 rfl rfl).1 (.undecodable [255]) s0 (by decide +kernel))) (by decide +kernel)
theorem ref_wrong6 : ¬Law { fns with ref := fun W m n v s => if (W.dictOf m s).isNone = true then (false, s) else addObjectRef_ W m n v s } := fun q =>
  absurd (congrArg cur ((q.ref { W0 with dictOf := fun _ _ => none } 5 [97] (some 4) s0).noDict (by decide) 4 rfl rfl)) (by decide +kernel)

theorem ref_eq {W : World Nat Out} {m : Nat} {n : B} {v : Option Nat} {s : R} {r : Bool × R} (h : RefAt W m n v s r) : r = addObjectRef_ W m n v s := by
  have k := ref_law W m n v s
  cases c : W.isModule m s with
  | false => rw [h.noModule c, k.noModule c]
  | true => cases v with
    | none => cases d : s.cur with
      | none => rw [(h.null c rfl).2 d, (k.null c rfl).2 d]
      | some e => rw [(h.null c rfl).1 (by rw [d]; simp), (k.null c rfl).1 (by rw [d]; simp)]
    | some v => cases d : W.dictOf m s with
      | none => rw [h.noDict c v rfl d, k.noDict c v rfl d]
      | some e => have a := h.set c v e rfl d; have b := k.set c v e rfl d; rw [Gkw.call_iff] at a b; revert a b; rcases W.setItem e n v s with ⟨x | x, s'⟩ <;> intro a b <;> exact a.trans b.symm
/-- The references: none is given back, only after a success or only after a failure, and two -/
theorem take_eq {m : Nat} {n : B} {v : Option Nat} {s : R} {y : Bool × R} (h : TakeAt W0 m n v s y) : y = add_ W0 m n v s := by
  obtain ⟨r, a, b, c⟩ := h; have a := ref_eq a; subst a
  cases v with | none => exact c rfl | some v => exact b v rfl
theorem keep_eq {m : Nat} {n : B} {v : Nat} {s : R} {y : Bool × R} (h : KeepAt W0 m n (some v) s y) : y = addObject_ W0 m n (some v) s := by
  obtain ⟨r, a, b, c⟩ := h; have a := ref_eq a; subst a
  cases d : (addObjectRef_ W0 m n (some v) s).1 with
  | false => rw [b d]; unfold addObject_; dsimp only; rw [if_neg (by rw [d]; simp)]
  | true => rw [c d v rfl]; unfold addObject_; dsimp only; rw [if_pos d, d]
theorem add_wrong1 : ¬Law { fns with add := addObjectRef_ } := fun q => absurd (congrArg log (take_eq (q.add W0 5 [97] (some 4) s0))) (by decide +kernel)
theorem add_wrong2 : ¬Law { fns with add := addObject_ } := fun q => absurd (congrArg log (take_eq (q.add W0 4 [97] (some 4) s0))) (by decide +kernel)
theorem add_wrong3 : ¬Law { fns with add := fun W m n v s => (true, (add_ W m n v s).2) } := fun q => absurd (congrArg Prod.fst (take_eq (q.add W0 5 [97] none s0))) (by decide +kernel)
theorem object_wrong1 : ¬Law { fns with object := addObjectRef_ } := fun q => absurd (congrArg log (keep_eq (q.object W0 5 [97] (some 4) s0))) (by decide +kernel)
theorem object_wrong2 : ¬Law { fns with object := add_ } := fun q => absurd (congrArg log (keep_eq (q.object W0 4 [97] (some 4) s0))) (by decide +kernel)
theorem object_wrong3 : ¬Law { fns with object := fun W m n v s => (true, (addObject_ W m n v s).2) } := fun q => absurd (congrArg Prod.fst (keep_eq (q.object W0 5 [255] (some 4) s0))) (by decide +kernel)
/-- the name dropped, another number, the reference kept, the failure told as NULL without an exception -/
theorem int_wrong1 : ¬Law { fns with int := fun W m _ n s => addInt_ W m [] n s } := fun q => absurd (congrArg log (take_eq ((q.int W0 5 [97] 3 s0).2 _ _ rfl))) (by decide +kernel)
theorem int_wrong2 : ¬Law { fns with int := fun W m n k s => addInt_ W m n k.natAbs s } := fun q => absurd (congrArg log (take_eq ((q.int W0 5 [97] (-3) s0).2 _ _ rfl))) (by decide +kernel)
theorem int_wrong3 : ¬Law { fns with int := fun W m n k s => addObjectRef_ W m n (new_ (W.fromLong k s)).1 (new_ (W.fromLong k s)).2 } := fun q => absurd (congrArg log (take_eq ((q.int W0 5 [97] 3 s0).2 _ _ rfl))) (by decide +kernel)
theorem string_wrong1 : ¬Law { fns with string := fun W m n _ s => addString_ W m n [] s } := fun q => absurd (congrArg log (take_eq ((q.string W0 5 [97] [98] s0).2 _ _ (by decide +kernel : W0.fromString [98] s0 = (.ok 10, (alloc (.str none [98]) s0).2))))) (by decide +kernel)
theorem string_wrong2 : ¬Law { fns with string := fun W m n b s => addString_ W m b n s } := fun q => absurd (congrArg log (take_eq ((q.string W0 5 [97] [98] s0).2 _ _ (by decide +kernel : W0.fromString [98] s0 = (.ok 10, (alloc (.str none [98]) s0).2))))) (by decide +kernel)
theorem string_wrong3 : ¬Law { fns with string := fun W m n b s => add_ W m n (new_ (W.fromString b s)).1 s } := fun q => absurd (congrArg cur (take_eq ((q.string W0 5 [97] [255] s0).1 (.undecodable [255]) s0 (by decide +kernel)))) (by decide +kernel)
/-- the whole tp_name, a class that is not made ready, a failure of that dropped, the text up to the first '.' -/
theorem last (h a : B) (c : 46 ∉ a) : LastName (h ++ 46 :: a) a := ⟨c, .inr ⟨h, rfl⟩⟩
theorem type_wrong1 : ¬Law { fns with type := fun W m c s => addObjectRef_ W m (W.nameOf c s) (some c) s } := fun q => absurd (congrArg log (ref_eq ((q.type W0 5 8 s0).ready (by decide) [89] (last [109] [89] (by decide))))) (by decide +kernel)
theorem type_wrong2 : ¬Law { fns with type := fun W m c s => addObjectRef_ W m (typeName (W.nameOf c s)) (some c) s } := fun q =>
  absurd (congrArg Prod.fst (((q.type W0 5 7 s0).new (by decide)).1 (.new "SystemError" (cs "Type does not define the tp_name field.")) s0 (by decide +kernel))) (by decide +kernel)
theorem type_wrong3 : ¬Law { fns with type := fun W m c s => addObjectRef_ W m ((W.nameOf c s).takeWhile (· ≠ 46)) (some c) s } := fun q => absurd (congrArg log (ref_eq ((q.type W0 5 8 s0).ready (by decide) [89] (last [109] [89] (by decide))))) (by decide +kernel)

/-! ### _abiinfo_raise(): the name dropped, ': ' dropped, another class, a failure of a step dropped -/
theorem raise_ex {F : Fns} (q : Law F) : F.raise W0 (some [97]) (cs "t") s0 = (false, s0.format "ImportError" (cs "a: t")) :=
  (((((q.raise W0 (some [97]) (cs "t") s0).2 () s0 rfl).2 _ rfl).2 (cs "a") (by decide +kernel)).2 () s0 rfl |>.2 () s0 rfl |>.2 () s0 rfl).2 () s0 rfl
theorem raise_wrong1 : ¬Law { fns with raise := fun W _ t s => raise_ W none t s } := fun q => absurd (congrArg cur (raise_ex q)) (by decide +kernel)
theorem raise_wrong2 : ¬Law { fns with raise := fun W n t s => raise_ W n t s |> fun y => (true, y.2) } := fun q => absurd (congrArg Prod.fst (raise_ex q)) (by decide +kernel)
theorem raise_wrong3 : ¬Law { fns with raise := fun W n _ s => raise_ W n [] s } := fun q => absurd (congrArg cur (raise_ex q)) (by decide +kernel)
theorem raise_wrong4 : ¬Law { fns with raise := fun W n t s => raise_ { W with write := fun _ s => (.ok (), s) } n t s } := fun q =>
  absurd (congrArg cur (((((q.raise W1 (some [97]) (cs "t") s0).2 () s0 rfl).2 _ rfl).2 (cs "a") (by decide +kernel)).2 () s0 (by decide +kernel) |>.1 (.out 3) s0 (by decide +kernel))) (by decide +kernel)
theorem raise_wrong5 : ¬Law { fns with raise := fun W n t s => raise_ { W with finish := fun s => (.ok (), s) } n t s } := fun q =>
  absurd (congrArg cur ((((q.raise W2 none (cs "t") s0).2 () s0 rfl).1 rfl).2 () s0 rfl |>.1 (.out 4) s0 (by decide +kernel))) (by decide +kernel)

/-! ### PyABIInfo_Check(): each check dropped, the order changed, the name dropped -/
theorem rz {n : Option B} {t : T} {y : Bool × R} (hn : n = none) (h : Raises W0 n t s0 y) : y = (false, s0.format "ImportError" ([] ++ t)) := ((h.2 () s0 rfl).1 hn).2 () s0 rfl |>.2 () s0 rfl
def I (flags abi : Nat) (major : Nat := 1) : Abi := ⟨major, 0, flags, 0, abi⟩
abbrev Check := ∀ {O S : Type}, World O S → Option Abi → Option B → St O S → Bool × St O S
/-- The check as it is, with other flags or another version -/
def on (f : Abi → Abi) : Check := fun W i n s => check_ W (i.map f) n s
theorem lt (i : Abi) (h : i.abi < 4294967296) : ∀ j, some i = some j → j.abi < 4294967296 := by rintro j ⟨⟩; exact h
macro "dec" : tactic => `(tactic| (simp only [BadInternal, Future, Old, Both, Other, NoGil, Stable, Internal, Gil, Free, xy, I]; decide))
theorem check_wrong1 : ¬Law { fns with check := fun W i n s => if i.isNone = true then (true, s) else check_ W i n s } := fun q => absurd (congrArg Prod.fst (rz rfl ((q.check W0 none none s0 (by simp)).null rfl))) (by decide +kernel)
theorem check_wrong2 : ¬Law { fns with check := on fun i => { i with major := 1 } } := fun q => absurd (congrArg Prod.fst ((q.check W0 (some (I 4 0 0)) none s0 (lt _ (by decide))).empty _ rfl rfl)) (by decide +kernel)
theorem check_wrong3 : ¬Law { fns with check := on fun i => { i with major := 1 } } := fun q => absurd (congrArg Prod.fst (rz rfl ((q.check W0 (some (I 0 0 2)) none s0 (lt _ (by decide))).high _ rfl (by decide)))) (by decide +kernel)
theorem check_wrong4 : ¬Law { fns with check := on fun i => { i with flags := i.flags &&& 7 } } := fun q => absurd (congrArg Prod.fst (rz rfl ((q.check W0 (some (I 8 0x030f0000)) none s0 (lt _ (by decide))).internal _ rfl rfl (by dec)))) (by decide +kernel)
theorem check_wrong5 : ¬Law { fns with check := on fun i => if 0x03100000 ≤ i.abi then { i with abi := 0 } else i } := fun q => absurd (congrArg Prod.fst (rz rfl ((q.check W0 (some (I 1 0x03100000)) none s0 (lt _ (by decide))).future _ rfl rfl (by dec)))) (by decide +kernel)
theorem check_wrong6 : ¬Law { fns with check := on fun i => if i.abi < 0x03020000 then { i with abi := 0 } else i } := fun q => absurd (congrArg Prod.fst (rz rfl ((q.check W0 (some (I 1 0x03010000)) none s0 (lt _ (by decide))).old _ rfl rfl (by dec)))) (by decide +kernel)
theorem check_wrong7 : ¬Law { fns with check := on fun i => { i with flags := i.flags &&& 7 } } := fun q => absurd (congrArg Prod.fst (rz rfl ((q.check W0 (some (I 9 0)) none s0 (lt _ (by decide))).both _ rfl rfl (by dec)))) (by decide +kernel)
theorem check_wrong8 : ¬Law { fns with check := on fun i => { i with flags := i.flags ||| 1 } } := fun q => absurd (congrArg Prod.fst (rz rfl ((q.check W0 (some (I 0 0x030e0000)) none s0 (lt _ (by decide))).other _ rfl rfl (by dec)))) (by decide +kernel)
theorem check_wrong9 : ¬Law { fns with check := on fun i => { i with flags := i.flags &&& 9 } } := fun q => absurd (congrArg Prod.fst (rz rfl ((q.check W0 (some (I 4 0)) none s0 (lt _ (by decide))).noGil _ rfl rfl (by dec)))) (by decide +kernel)
theorem check_wrong10 : ¬Law { fns with check := on fun i => if i.abi = 0x030f0000 then { i with abi := 0x03100000 } else i } := fun q =>
  absurd (congrArg Prod.fst ((q.check W0 (some (I 0 0x030f0000)) none s0 (lt _ (by decide))).good _ rfl rfl (by dec) (by dec) (by dec) (by dec) (by dec) (by dec))) (by decide +kernel)

/-! ### The version numbers: a part that is not cut to its bits, one that is dropped, two exchanged -/
theorem packFull_wrong1 : ¬Law { fns with packFull := fun x y z l r => (x * 16777216 + y % 256 * 65536 + z % 256 * 256 + l % 16 * 16 + r % 16).toNat } := fun q => absurd (q.packFull 256 0 0 0 0) (by decide)
theorem packFull_wrong2 : ¬Law { fns with packFull := fun x y z _ r => packFull_ x y z 0 r } := fun q => absurd (q.packFull 3 15 2 15 0) (by decide)
theorem packFull_wrong3 : ¬Law { fns with packFull := fun x y z l r => packFull_ x z y l r } := fun q => absurd (q.packFull 3 15 2 15 0) (by decide)
theorem packFull_wrong4 : ¬Law { fns with packFull := fun x y z l r => if r < 0 then 0 else packFull_ x y z l r } := fun q => absurd (q.packFull 0 0 0 0 (-1)) (by decide)
theorem pack_wrong1 : ¬Law { fns with pack := fun x y => packFull_ x y 0 15 0 } := fun q => absurd (q.pack 3 2) (by decide)
theorem pack_wrong2 : ¬Law { fns with pack := fun x y => packFull_ y x 0 0 0 } := fun q => absurd (q.pack 3 2) (by decide)
theorem pack_wrong3 : ¬Law { fns with pack := fun x _ => packFull_ x 0 0 0 0 } := fun q => absurd (q.pack 3 2) (by decide)
end PyLean.CoreLibs.Msp.Wrong
