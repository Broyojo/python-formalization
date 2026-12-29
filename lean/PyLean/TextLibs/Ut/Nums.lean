import PyLean.TextLibs.Dt.CasesWrong
import PyLean.Binary64.Model

/-! Floats as values, the equality of the keys of a dict or a set and of what `in` looks for in it, and `t[i]` for a text: shared by the models of this directory and by those of Sl, Hs, Tm and Pyd. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut

open PyLean PyLean.CoreLibs.Cli PyLean.Binary64
open PyLean.TextLibs.Bd (T)

/-! ### Floats -/
/-- A float is a value of its own, by its 64 bits; no list, dict or bytes object looks so. Two nans with the same bits are one object. -/
def fltV (x : F64) : V := .dict (.cons (.meth (cs "float")) (.cons (.int x.bits) .nil))
def fltOf : V → Option F64 | .dict (.cons (.meth b) (.cons (.int n) .nil)) => if b = cs "float" then some (F64.ofBits n.toNat) else none | _ => none
theorem fltOf_fltV (x : F64) : fltOf (fltV x) = some x := by
  show (if cs "float" = cs "float" then some (F64.ofBits (x.bits : Int).toNat) else none) = some x
  rw [if_pos rfl]; congr 1; obtain ⟨b, h⟩ := x; simp only [F64.ofBits, Int.toNat_natCast]; congr 1; exact Nat.mod_eq_of_lt h
/-- The value of an int, a bool or a finite float -/
def numQ (v : V) : Option Rat := match fltOf v with | some x => if x.isFinite = true then some x.toRat else none | none => (numOf v).map fun i => (i : Rat)

/-! ### Keys -/
/-- Two keys that are the same: the same value (so an infinity is itself, and a nan the same object), numbers of one value (1, 1.0 and True, or 0.0 and -0.0), or tuples whose members are the same -/
def KeyEq : V → V → Prop
  | .cons a l, .cons b m => KeyEq a b ∧ KeyEq l m
  | a, b => a = b ∨ ∃ q, numQ a = some q ∧ numQ b = some q
def keyEq : V → V → Bool
  | .cons a l, .cons b m => keyEq a b && keyEq l m
  | a, b => decide (a = b) || ((numQ a).isSome && decide (numQ a = numQ b))
theorem keyEq_iff {a b : V} : KeyEq a b ↔ keyEq a b = true := by
  fun_induction keyEq a b with
  | case1 a l b m h1 h2 => rw [KeyEq, h1, h2, Bool.and_eq_true]
  | case2 a b h =>
    unfold KeyEq; split
    · exact absurd rfl (h _ _ _ _ rfl)
    · rw [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
      refine or_congr Iff.rfl ⟨fun ⟨q, h1, h2⟩ => ⟨by rw [h1]; rfl, h1.trans h2.symm⟩, fun ⟨h1, h2⟩ => ?_⟩
      obtain ⟨q, e⟩ := Option.isSome_iff_exists.1 h1; exact ⟨q, e, h2.symm.trans e⟩

/-! ### `int(x)` for a float -/
/-- n is q without its fraction. -/
def Trunc (q : Rat) (n : Int) : Prop := (0 ≤ q → (n : Rat) ≤ q ∧ q < (n : Rat) + 1) ∧ (q < 0 → q ≤ (n : Rat) ∧ (n : Rat) - 1 < q)
def truncQ (q : Rat) : Int := if 0 ≤ q then q.floor else -(-q).floor
theorem floor_one {q : Rat} {n : Int} (h : (n : Rat) ≤ q ∧ q < (n : Rat) + 1) : n = q.floor := by
  have a : n ≤ q.floor := Rat.le_floor_iff.2 h.1
  have b : (q.floor : Rat) < ((n + 1 : Int) : Rat) := by have := Rat.floor_le q; push_cast; grind
  have := Rat.intCast_lt_intCast.1 b; omega
theorem floor_has (q : Rat) : (q.floor : Rat) ≤ q ∧ q < (q.floor : Rat) + 1 := ⟨Rat.floor_le q, by have := @Rat.lt_floor q; grind⟩
theorem trunc_iff {q n} : Trunc q n ↔ n = truncQ q := by
  unfold Trunc truncQ; by_cases h : 0 ≤ q
  · rw [if_pos h]; exact ⟨fun l => floor_one (l.1 h), fun l => ⟨fun _ => l ▸ floor_has q, fun g => absurd h (by grind)⟩⟩
  · rw [if_neg h]; have g : q < 0 := by grind
    constructor
    · intro l; have := l.2 g; have e := floor_one (q := -q) (n := -n) ⟨by push_cast; grind, by push_cast; grind⟩; omega
    · rintro rfl; have := floor_has (-q); exact ⟨fun k => absurd k h, fun _ => ⟨by push_cast; grind, by push_cast; grind⟩⟩
def nanIntX : X := builtinX "ValueError" [] (cs "cannot convert float NaN to integer")
def infIntX : X := builtinX "OverflowError" ["ArithmeticError"] (cs "cannot convert float infinity to integer")
def fltInt (x : F64) : Except X Int := if x.isNaN = true then .error nanIntX else if x.isInf = true then .error infIntX else .ok (truncQ x.toRat)
/-- What `int(x)` gives or raises -/
def FltInt (x : F64) (r : Except X Int) : Prop := (x.isNaN = true → r = .error (builtinX "ValueError" [] (cs "cannot convert float NaN to integer"))) ∧ (¬x.isNaN = true →
  (x.isInf = true → r = .error (builtinX "OverflowError" ["ArithmeticError"] (cs "cannot convert float infinity to integer"))) ∧ (¬x.isInf = true → ∀ n, Trunc x.toRat n → r = .ok n))
theorem fltInt_iff {x r} : FltInt x r ↔ r = fltInt x := by
  unfold FltInt fltInt
  by_cases h : x.isNaN = true
  · rw [if_pos h]; exact ⟨fun l => l.1 h, fun l => ⟨fun _ => l, fun n => absurd h n⟩⟩
  rw [if_neg h]; by_cases g : x.isInf = true
  · rw [if_pos g]; exact ⟨fun l => (l.2 h).1 g, fun l => ⟨fun q => absurd q h, fun _ => ⟨fun _ => l, fun n => absurd g n⟩⟩⟩
  · rw [if_neg g]; exact ⟨fun l => (l.2 h).2 g _ (trunc_iff.2 rfl), fun l => ⟨fun q => absurd q h, fun _ => ⟨fun q => absurd q g, fun _ n e => by rw [trunc_iff.1 e]; exact l⟩⟩⟩

/-! ### `t[i]` for a text -/
/-- For n members the index i is the place j: from 0 on, or from the end when it is negative. -/
def Spot (n : Nat) (i : Int) (j : Nat) : Prop := (0 ≤ i ∧ i = j) ∨ (i < 0 ∧ i + n = j)
def spot {α : Type} (l : List α) (i : Int) : Option α := if i < 0 then (if i + l.length < 0 then none else l[(i + l.length).toNat]?) else l[i.toNat]?
theorem spot_iff {α : Type} {l : List α} {i : Int} {x : α} : (∃ j, Spot l.length i j ∧ l[j]? = some x) ↔ spot l i = some x := by
  unfold Spot spot
  constructor
  · rintro ⟨j, ⟨h, e⟩ | ⟨h, e⟩, q⟩
    · rw [if_neg (by omega), show i.toNat = j by omega]; exact q
    · rw [if_pos h, if_neg (by omega), show (i + l.length).toNat = j by omega]; exact q
  · intro q; split at q
    · split at q
      · cases q
      · exact ⟨_, .inr ⟨‹_›, by omega⟩, q⟩
    · exact ⟨_, .inl ⟨by omega, by omega⟩, q⟩
def cutB (n : Nat) (c : T) : T := (UnicodeObj.CodecsPy.cutUtf8 n (c.map Char.ofNat)).map Char.toNat
def textIdxX (c : T) : X := typeX (cs "string indices must be integers, not '" ++ (cutB 200 c ++ cs "'"))
/-- An index that no Py_ssize_t holds has another text. -/
def textEndX (i : Int) : X := builtinX "IndexError" ["LookupError"] (if -9223372036854775808 ≤ i ∧ i ≤ 9223372036854775807 then cs "string index out of range" else cs "cannot fit 'int' into an index-sized integer")
/-- `t[i]` (Objects/unicodeobject.c:13830-13871); c is the name of the type of i. -/
def textAt (t : T) (i : V) (c : T) : M V := match numOf i with
  | some n => (match spot t n with | some x => return .str [x] | none => raise (textEndX n))
  | none => raise (textIdxX c)
def TextAt {β : Type} (t : T) (i : V) (c : T) (s : S) (y : R β) (K : V → Prop) : Prop :=
  (∀ n, numOf i = some n → (∀ j x, Spot t.length n j → t[j]? = some x → K (.str [x])) ∧ ((¬∃ j x, Spot t.length n j ∧ t[j]? = some x) → y = (.error (textEndX n), s))) ∧
  (numOf i = none → y = (.error (builtinX "TypeError" [] (cs "string indices must be integers, not '" ++ (cutB 200 c ++ cs "'"))), s))
theorem textAt_iff {β : Type} {t i c w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v, K v ↔ y = k v s) : TextAt t i c s y K ↔ y = Then (textAt t i c w s) k := by
  unfold TextAt textAt; cases numOf i with
  | none => exact ⟨fun g => g.2 rfl, fun g => ⟨fun _ q => (by cases q), fun _ => g⟩⟩
  | some n =>
    refine Iff.trans ⟨fun g => g.1 n rfl, fun g => ⟨fun _ q => (by cases q; exact g), fun q => by cases q⟩⟩ ?_
    dsimp only
    cases e : spot t n with
    | some x => exact ⟨fun g => by obtain ⟨j, a, b⟩ := spot_iff.2 e; exact (h _).1 (g.1 j x a b), fun g => ⟨fun j x' a b => (by have := spot_iff.1 ⟨j, a, b⟩; rw [e] at this; cases this; exact (h _).2 g), fun n => absurd (let ⟨j, a, b⟩ := spot_iff.2 e; ⟨j, x, a, b⟩) n⟩⟩
    | none => exact ⟨fun g => g.2 fun ⟨j, x, a, b⟩ => (by have := spot_iff.1 ⟨j, a, b⟩; rw [e] at this; cases this), fun g => ⟨fun j x a b => (by have := spot_iff.1 ⟨j, a, b⟩; rw [e] at this; cases this), fun _ => g⟩⟩
end PyLean.TextLibs.Pdb.Out.Dt.Ut
