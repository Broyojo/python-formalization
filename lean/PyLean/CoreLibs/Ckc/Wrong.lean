import PyLean.CoreLibs.Ckc.Proofs

/-! Functions that the laws of Ckc refuse, each with one change: one call in the world W0 shows another answer than the law leaves. -/

namespace PyLean.CoreLibs.Ckc.Wrong
open PyLean.CoreLibs.Flp (T cs)

/-- Objects are numbers; two are equal when they have the same rest by 10, and one of 90 and more raises in a comparison and has no hash. A frozenset is what its keys look like. The state is what was asked: 1 a comparison, 2 one of keys, 3 a hash, 4 a frozenset. The opcode 7 has two cache entries. -/
abbrev L := List (Nat × Nat × Nat)
def tag : Option Tag → Nat | none => 0 | some .none => 1 | some .false => 2 | some .true => 3
mutual
def flat : Key Nat (List Nat) → List Nat
  | .same o => [1, o]
  | .typed o t => [2, o, tag t]
  | .tuple l o => 3 :: o :: flats l
  | .fset f o => 4 :: o :: f
  | .slice a b c o => 5 :: o :: (flat a ++ flat b ++ flat c)
  | .id o => [6, o]
def flats : List (Key Nat (List Nat)) → List Nat
  | [] => [0]
  | k :: l => flat k ++ flats l
end
def W0 : World Nat (List Nat) Nat L where
  frozenset ks s := if (flats ks).contains 80 then (.error 2, s) else (.ok (flats ks), s ++ [(4, ks.length, 0)])
  eq a b s := if 90 ≤ a then (.error a, s ++ [(1, a, b)]) else (.ok (decide (a % 10 = b % 10)), s ++ [(1, a, b)])
  eqKey a b s := (.ok (decide (flat a = flat b)), s ++ [(2, 0, 0)])
  hash o s := if 90 ≤ o then (.error o, s ++ [(3, o, 0)]) else (.ok o, s ++ [(3, o, 0)])
  caches op := if op = 7 then 2 else 0
def c0 : Code Nat := { name := 1, consts := .tuple 2 [.one 3, .typed 4], names := 5, localsplusnames := 6, linetable := 7, exceptiontable := 8, argcount := 1, posonlyargcount := 0, kwonlyargcount := 0, flags := 3, firstlineno := 9, units := [(7, 0), (0, 1), (0, 2), (8, 5)] }
/-- One and the other as the key of a bool and of an int -/
def c1 : Code Nat := { c0 with consts := .tuple 12 [.one 3, .one 4] }
def seen (r : Except Nat (Key Nat (List Nat)) × L) : Except Nat (List Nat) × L := (match r.1 with | .ok k => .ok (flat k) | .error e => .error e, r.2)
deriving instance DecidableEq for Except

/-! ### _PyCode_ConstantKey(): -0.0 is as 0.0; each zero has the mark; a bool is itself, as an int; the parts of a complex are swapped; one mark for both parts; a tuple is itself; the items of a tuple are not looked into; an exception of the new frozenset is lost; the step of a slice is left out; any other object is itself -/
theorem constantKey_wrong1 : ¬Law { fns with constantKey := fun W c s => (match c with | .float o _ => (.ok (.typed o none), s) | c => constantKey_ W c s) } := fun q => absurd (congrArg seen (constantKey_det q W0 (.float 5 minus) [])) (by decide +kernel)
theorem constantKey_wrong2 : ¬Law { fns with constantKey := fun W c s => (match c with | .float o d => (.ok (.typed o (if d.val % 2 ^ 63 = 0 then some .none else none)), s) | c => constantKey_ W c s) } := fun q => absurd (congrArg seen (constantKey_det q W0 (.float 5 0) [])) (by decide +kernel)
theorem constantKey_wrong3 : ¬Law { fns with constantKey := fun W c s => (match c with | .typed o => (.ok (.same o), s) | c => constantKey_ W c s) } := fun q => absurd (congrArg seen (constantKey_det q W0 (.typed 5) [])) (by decide +kernel)
theorem constantKey_wrong4 : ¬Law { fns with constantKey := fun W c s => (match c with | .complex o a b => constantKey_ W (.complex o b a) s | c => constantKey_ W c s) } := fun q => absurd (congrArg seen (constantKey_det q W0 (.complex 5 minus 0) [])) (by decide +kernel)
theorem constantKey_wrong5 : ¬Law { fns with constantKey := fun W c s => (match c with | .complex o a b => (.ok (.typed o (if a = minus ∨ b = minus then some .none else none)), s) | c => constantKey_ W c s) } := fun q => absurd (congrArg seen (constantKey_det q W0 (.complex 5 minus minus) [])) (by decide +kernel)
theorem constantKey_wrong6 : ¬Law { fns with constantKey := fun W c s => (match c with | .tuple o _ => (.ok (.same o), s) | c => constantKey_ W c s) } := fun q => absurd (congrArg seen (constantKey_det q W0 (.tuple 5 [.typed 6]) [])) (by decide +kernel)
theorem constantKey_wrong7 : ¬Law { fns with constantKey := fun W c s => (match c with | .tuple o l => (.ok (.tuple (l.map fun x => .same x.obj) o), s) | c => constantKey_ W c s) } := fun q => absurd (congrArg seen (constantKey_det q W0 (.tuple 5 [.typed 6]) [])) (by decide +kernel)
theorem constantKey_wrong8 : ¬Law { fns with constantKey := fun W c s => (match c with | .fset o l => (match constantKey_ W (.fset o l) s with | (.error _, s) => (.ok (.same o), s) | y => y) | c => constantKey_ W c s) } := fun q => absurd (congrArg seen (constantKey_det q W0 (.fset 5 [.one 80]) [])) (by decide +kernel)
theorem constantKey_wrong9 : ¬Law { fns with constantKey := fun W c s => (match c with | .slice o a b _ => constantKey_ W (.slice o a b a) s | c => constantKey_ W c s) } := fun q => absurd (congrArg seen (constantKey_det q W0 (.slice 5 (.one 1) (.one 2) (.one 3)) [])) (by decide +kernel)
theorem constantKey_wrong10 : ¬Law { fns with constantKey := fun W c s => (match c with | .other o => (.ok (.same o), s) | c => constantKey_ W c s) } := fun q => absurd (congrArg seen (constantKey_det q W0 (.other 5) [])) (by decide +kernel)

/-! ### code_richcompare(): <= and >= are as ==; != is as ==; False for no code object; the first line does not count; the flags do not count; cache entries count; the exception tables do not count; an exception is no; constants are compared by themselves; the name comes last -/
theorem richcompare_wrong1 : ¬Law { fns with richcompare := fun W a b op s => richcompare_ W a b (if op = 1 ∨ op = 5 then 2 else op) s } := fun q => absurd (richcompare_det q W0 (some c0) (some c0) 1 []) (by decide +kernel)
theorem richcompare_wrong2 : ¬Law { fns with richcompare := fun W a b op s => richcompare_ W a b (if op = 3 then 2 else op) s } := fun q => absurd (richcompare_det q W0 (some c0) (some c0) 3 []) (by decide +kernel)
theorem richcompare_wrong3 : ¬Law { fns with richcompare := fun W a b op s => (match b with | none => (.ok (.bool false), s) | b => richcompare_ W a b op s) } := fun q => absurd (richcompare_det q W0 (some c0) none 2 []) (by decide +kernel)
theorem richcompare_wrong4 : ¬Law { fns with richcompare := fun W a b op s => richcompare_ W (a.map fun c => { c with firstlineno := 0 }) (b.map fun c => { c with firstlineno := 0 }) op s } := fun q => absurd (richcompare_det q W0 (some c0) (some { c0 with firstlineno := 8 }) 2 []) (by decide +kernel)
theorem richcompare_wrong5 : ¬Law { fns with richcompare := fun W a b op s => richcompare_ W (a.map fun c => { c with flags := 0 }) (b.map fun c => { c with flags := 0 }) op s } := fun q => absurd (richcompare_det q W0 (some c0) (some { c0 with flags := 0 }) 2 []) (by decide +kernel)
theorem richcompare_wrong6 : ¬Law { fns with richcompare := fun W a b op s => richcompare_ { W with caches := fun _ => 0 } a b op s } := fun q => absurd (richcompare_det q W0 (some c0) (some { c0 with units := [(7, 0), (0, 3), (0, 2), (8, 5)] }) 2 []) (by decide +kernel)
theorem richcompare_wrong7 : ¬Law { fns with richcompare := fun W a b op s => (match a, b with | some x, some y => richcompare_ W a (some { y with exceptiontable := x.exceptiontable }) op s | _, _ => richcompare_ W a b op s) } := fun q => absurd (richcompare_det q W0 (some c0) (some { c0 with exceptiontable := 9 }) 2 []) (by decide +kernel)
theorem richcompare_wrong8 : ¬Law { fns with richcompare := fun W a b op s => (match richcompare_ W a b op s with | (.error _, s) => (.ok (.bool (op == 3)), s) | y => y) } := fun q => absurd (richcompare_det q W0 (some { c0 with name := 91 }) (some c0) 2 []) (by decide +kernel)
theorem richcompare_wrong9 : ¬Law { fns with richcompare := fun W a b op s => (match a, b with | some x, some y => richcompare_ W (some { x with consts := .one x.name }) (some { y with consts := .one x.name }) op s | _, _ => richcompare_ W a b op s) } := fun q => absurd (richcompare_det q W0 (some c0) (some c1) 2 []) (by decide +kernel)
theorem richcompare_wrong10 : ¬Law { fns with richcompare := fun W a b op s => (match a, b with | some x, some y => if x.argcount ≠ y.argcount then (.ok (.bool (op == 3)), s) else richcompare_ W a b op s | _, _ => richcompare_ W a b op s) } := fun q => absurd (richcompare_det q W0 (some { c0 with name := 91 }) (some { c0 with argcount := 5 }) 2 []) (by decide +kernel)

/-! ### code_hash(): the first line does not count; cache entries count; the arguments of instructions do not count; an exception is lost; all are asked in spite of an exception; no names; another number at the start -/
theorem hash_wrong1 : ¬Law { fns with hash := fun W c s => hash_ W { c with firstlineno := 0 } s } := fun q => absurd (hash_det q W0 (c0) []) (by decide +kernel)
theorem hash_wrong2 : ¬Law { fns with hash := fun W c s => hash_ { W with caches := fun _ => 0 } c s } := fun q => absurd (hash_det q W0 (c0) []) (by decide +kernel)
theorem hash_wrong3 : ¬Law { fns with hash := fun W c s => hash_ W { c with units := c.units.map fun u => (u.1, 0) } s } := fun q => absurd (hash_det q W0 (c0) []) (by decide +kernel)
theorem hash_wrong4 : ¬Law { fns with hash := fun W c s => (match hash_ W c s with | (.error _, s) => (.ok 0, s) | y => y) } := fun q => absurd (hash_det q W0 ({ c0 with names := 91 }) []) (by decide +kernel)
theorem hash_wrong5 : ¬Law { fns with hash := fun W c s => (match hash_ W c s with | (.error e, s) => (.error e, (W.hash c.exceptiontable s).2) | y => y) } := fun q => absurd (hash_det q W0 ({ c0 with names := 91 }) []) (by decide +kernel)
theorem hash_wrong6 : ¬Law { fns with hash := fun W c s => hash_ W { c with names := c.name } s } := fun q => absurd (hash_det q W0 (c0) []) (by decide +kernel)
theorem hash_wrong7 : ¬Law { fns with hash := fun W c s => (match hash_ W c s with | (.ok h, s) => (.ok (h + 1), s) | y => y) } := fun q => absurd (hash_det q W0 (c0) []) (by decide +kernel)

/-! ### code_repr(): line 0 stays 0; -1 for each line below 1; no file is an empty name; the name in quotes -/
theorem repr_wrong1 : ¬Law { fns with repr := fun n f a l => if l = 0 then cs "<code object " ++ n ++ cs " at " ++ a ++ cs ", file \"a.py\", line 0>" else repr_ n f a l } := fun q => absurd (repr_det q (cs "f") (some (cs "a.py")) (cs "0x1") 0) (by decide +kernel)
theorem repr_wrong2 : ¬Law { fns with repr := fun n f a l => repr_ n f a (if l < 1 then 0 else l) } := fun q => absurd (repr_det q (cs "f") (some (cs "a.py")) (cs "0x1") (-5)) (by decide +kernel)
theorem repr_wrong3 : ¬Law { fns with repr := fun n f a l => repr_ n (some (f.getD [])) a l } := fun q => absurd (repr_det q (cs "f") none (cs "0x1") 3) (by decide +kernel)
theorem repr_wrong4 : ¬Law { fns with repr := fun n f a l => repr_ (cs "\"" ++ n ++ cs "\"") f a l } := fun q => absurd (repr_det q (cs "f") (some (cs "a.py")) (cs "0x1") 3) (by decide +kernel)

end PyLean.CoreLibs.Ckc.Wrong
