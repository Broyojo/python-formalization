import PyLean.TextLibs.Hs.Files
import PyLean.Binary64.DtoaUnique

/-! Lib/tracemalloc.py: numbers and the operators of its bodies, each with its law. A float is a value of its own, by its 64 bits. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Tm

open PyLean PyLean.CoreLibs.Cli PyLean.Binary64
open PyLean.TextLibs.Bd (T)

/-! ### Floats -/
def fltV (x : F64) : V := .dict (.cons (.meth (cs "float")) (.cons (.int x.bits) .nil))
inductive Num | int (i : Int) | flt (x : F64)
def numV (v : V) : Option Num := match v with
  | .dict (.cons (.meth b) (.cons (.int n) .nil)) => if b = cs "float" then some (.flt (F64.ofBits n.toNat)) else none
  | v => (numOf v).map .int
/-- The integer next to q, and of two the even one -/
def rhe (q : Rat) : Int := if q - q.floor < 1 / 2 then q.floor else if 1 / 2 < q - q.floor then q.floor + 1 else if q.floor % 2 = 0 then q.floor else q.floor + 1
theorem rhe_is (q : Rat) : IsRoundHalfEven q (rhe q) := by
  have a : (q.floor : Rat) ≤ q := Rat.floor_le q
  have b : q < (q.floor : Rat) + 1 := by have := @Rat.lt_floor q; grind
  unfold rhe IsRoundHalfEven
  have cast1 : ((q.floor + 1 : Int) : Rat) = (q.floor : Rat) + 1 := by push_cast; rfl
  have lo : ∀ r : Rat, 0 ≤ r → Rat.abs r = r := fun r h => Rat.abs_of_nonneg h
  have hi : ∀ r : Rat, r ≤ 0 → Rat.abs r = -r := fun r h => Rat.abs_of_nonpos h
  split
  · rw [lo _ (by grind)]; exact ⟨by grind, fun e => absurd e (Rat.ne_of_lt ‹_›)⟩
  · split
    · next h => rw [cast1, hi _ (by grind)]; exact ⟨by grind, fun e => absurd (show (1 : Rat) / 2 = q - q.floor by grind) (Rat.ne_of_lt h)⟩
    · split
      · next h => rw [lo _ (by grind)]; exact ⟨by grind, fun _ => h⟩
      · next h => rw [cast1, hi _ (by grind)]; exact ⟨by grind, fun _ => by omega⟩
theorem rhe_iff {q : Rat} {m : Int} : IsRoundHalfEven q m ↔ m = rhe q := ⟨fun h => DU.rhe_unique h (rhe_is q), fun h => h ▸ rhe_is q⟩
/-- `'%.1f'` (one) and `'%.0f'` of a number that is n tenths, or n -/
def digitsT (one : Bool) (n : Nat) : T := if one = true then Bd.num (n / 10 : Nat) ++ [46, 48 + n % 10] else Bd.num n
def signT (plus neg : Bool) : T := if neg = true then [45] else if plus = true then [43] else []
/-- `'%.1f' % x` and `'%.0f' % x`, with plus as `'%+.1f'` and `'%+.0f'` -/
def fltT (plus one : Bool) (x : F64) : T :=
  if x.isNaN = true then signT plus false ++ cs "nan" else if x.isInf = true then signT plus x.sign ++ cs "inf"
  else signT plus x.sign ++ digitsT one (rhe (x.abs.toRat * (if one = true then 10 else 1))).toNat
/-- The digits are those of the nearest number of tenths or of whole ones, the even one of two that are as near. -/
def FltT (plus one : Bool) (x : F64) (t : T) : Prop := (x.isNaN = true → t = signT plus false ++ cs "nan") ∧ (¬x.isNaN = true → (x.isInf = true → t = signT plus x.sign ++ cs "inf") ∧
  (¬x.isInf = true → ∀ n, IsRoundHalfEven (x.abs.toRat * (if one = true then 10 else 1)) n → t = signT plus x.sign ++ digitsT one n.toNat))
theorem fltT_iff {p o x t} : FltT p o x t ↔ t = fltT p o x := by
  unfold FltT fltT; rw [one_iff fun _ => rhe_iff]
  by_cases h : x.isNaN = true
  · rw [if_pos h]; exact ⟨fun l => l.1 h, fun l => ⟨fun _ => l, fun n => absurd h n⟩⟩
  rw [if_neg h]; by_cases g : x.isInf = true
  · rw [if_pos g]; exact ⟨fun l => (l.2 h).1 g, fun l => ⟨fun q => absurd q h, fun _ => ⟨fun _ => l, fun n => absurd g n⟩⟩⟩
  · rw [if_neg g]; exact ⟨fun l => (l.2 h).2 g, fun l => ⟨fun q => absurd q h, fun _ => ⟨fun q => absurd q g, fun _ => l⟩⟩⟩

/-! ### Operators -/
def binX (op : String) (a b : V) : X := typeX (cs "unsupported operand type(s) for " ++ (cs op ++ (cs ": '" ++ (typeName a ++ (cs "' and '" ++ (typeName b ++ cs "'"))))))
def zeroX : X := builtinX "ZeroDivisionError" ["ArithmeticError"] (cs "division by zero")
def bigX : X := builtinX "OverflowError" ["ArithmeticError"] (cs "integer division result too large for a float")
/-- The float next to i / j; a zero has the sign of j. -/
def quot (i j : Int) : F64 := if i = 0 then F64.zero (decide (j < 0)) else F64.ofRat ((i : Rat) / (j : Rat))
def quotM {α : Type} (i j : Int) (k : F64 → M α) : M α := if j = 0 then raise zeroX else if (quot i j).isInf = true then raise bigX else k (quot i j)
/-- An operator for two numbers; another pair of plain values is a TypeError, and else the operator is asked. -/
def binM (op : String) (f : Int → Int → M V) (a b : V) : M V := match (numOf a).bind fun i => (numOf b).map fun j => (i, j) with
  | some (i, j) => f i j
  | none => if plain a = true ∧ plain b = true then raise (binX op a b) else call op [a, b]
def Bin {β : Type} (op : String) (F : Int → Int → Prop) (a b : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := (∀ i j, numOf a = some i → numOf b = some j → F i j) ∧
  (¬(∃ i j, numOf a = some i ∧ numOf b = some j) → (plain a = true ∧ plain b = true → y = (.error (binX op a b), s)) ∧ (¬(plain a = true ∧ plain b = true) → On (w.ask op [a, b] s) y K))
theorem bin_iff {β : Type} {op : String} {F f a b w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) (g : ∀ i j, F i j ↔ y = Then (f i j w s) k) : Bin op F a b w s y K ↔ y = Then (binM op f a b w s) k := by
  unfold Bin binM
  have o : ((plain a = true ∧ plain b = true → y = (.error (binX op a b), s)) ∧ (¬(plain a = true ∧ plain b = true) → On (w.ask op [a, b] s) y K)) ↔ y = Then ((if plain a = true ∧ plain b = true then raise (binX op a b) else call op [a, b] : M V) w s) k := by
    rw [ite_run, then_ite]; exact if_iff Iff.rfl (on_iff h)
  cases p : numOf a with
  | none => exact ⟨fun l => o.1 (l.2 fun ⟨_, _, q, _⟩ => by cases q), fun l => ⟨fun _ _ q => (by cases q), fun _ => o.2 l⟩⟩
  | some i => cases q : numOf b with
    | none => exact ⟨fun l => o.1 (l.2 fun ⟨_, _, _, q⟩ => by cases q), fun l => ⟨fun _ _ _ q => (by cases q), fun _ => o.2 l⟩⟩
    | some j => exact ⟨fun l => (g i j).1 (l.1 i j rfl rfl), fun l => ⟨fun _ _ p q => (by cases p; cases q; exact (g i j).2 l), fun n => absurd ⟨i, j, rfl, rfl⟩ n⟩⟩
def subM (a b : V) : M V := binM "-" (fun i j => return .int (i - j)) a b
def Sub {β : Type} (a b : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := Bin "-" (fun i j => K (.int (i - j)) s) a b w s y K
theorem sub_iff {β : Type} {a b w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Sub a b w s y K ↔ y = Then (subM a b w s) k := bin_iff h fun _ _ => h _ _
def divM (a b : V) : M V := binM "/" (fun i j => quotM i j fun x => return fltV x) a b
def Div {β : Type} (a b : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := Bin "/" (fun i j => (j = 0 → y = (.error zeroX, s)) ∧ (¬j = 0 → ((quot i j).isInf = true → y = (.error bigX, s)) ∧ (¬(quot i j).isInf = true → K (fltV (quot i j)) s))) a b w s y K
theorem div_iff {β : Type} {a b w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Div a b w s y K ↔ y = Then (divM a b w s) k := bin_iff h fun _ _ => by
  unfold quotM; rw [ite_run, then_ite, ite_run, then_ite]; exact if_iff Iff.rfl (if_iff Iff.rfl (h _ _))
/-- An operator of one operand, op by its name in the log and in its TypeError -/
def unM (op msg : String) (f : Int → Int) (a : V) : M V := match numOf a with | some i => return .int (f i) | none => if plain a = true then raise (typeX (cs "bad operand type for " ++ (cs msg ++ (cs ": '" ++ (typeName a ++ cs "'"))))) else call op [a]
def Un {β : Type} (op msg : String) (f : Int → Int) (a : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := (∀ i, numOf a = some i → K (.int (f i)) s) ∧
  (numOf a = none → (plain a = true → y = (.error (typeX (cs "bad operand type for " ++ (cs msg ++ (cs ": '" ++ (typeName a ++ cs "'"))))), s)) ∧ (¬plain a = true → On (w.ask op [a] s) y K))
theorem un_iff {β : Type} {op msg f a w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Un op msg f a w s y K ↔ y = Then (unM op msg f a w s) k := by
  unfold Un unM; cases numOf a with
  | some i => exact ⟨fun l => (h _ _).1 (l.1 i rfl), fun l => ⟨fun _ q => (by cases q; exact (h _ _).2 l), fun q => by cases q⟩⟩
  | none =>
    refine Iff.trans ⟨fun l => l.2 rfl, fun l => ⟨fun _ q => (by cases q), fun _ => l⟩⟩ ?_
    dsimp only; rw [ite_run, then_ite]; exact if_iff Iff.rfl (on_iff h)
def negM (a : V) : M V := unM "neg" "unary -" (fun i => -i) a
def absM (a : V) : M V := unM "abs" "abs()" (fun i => (i.natAbs : Int)) a
abbrev Neg' {β : Type} (a : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := Un "neg" "unary -" (fun i => -i) a w s y K
abbrev Abs' {β : Type} (a : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := Un "abs" "abs()" (fun i => (i.natAbs : Int)) a w s y K
theorem neg_iff {β : Type} {a w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Neg' a w s y K ↔ y = Then (negM a w s) k := un_iff h
theorem abs_iff {β : Type} {a w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Abs' a w s y K ↔ y = Then (absM a w s) k := un_iff h
/-- `%i` (plus: `%+i`) for the argument n of a format -/
def pctX (k : Kinds) (n : Nat) (v : V) : X := typeX (cs "format argument " ++ (Bd.num n ++ (cs ": %i requires a real number, not " ++ k.fullOf v)))
def pctI (k : Kinds) (plus : Bool) (n : Nat) (v : V) : M T := match numOf v with | some i => do let t ← numT i; return (if plus = true ∧ 0 ≤ i then 43 :: t else t) | none => raise (pctX k n v)
def PctI {β : Type} (k : Kinds) (plus : Bool) (n : Nat) (v : V) (s : S) (y : R β) (K : T → S → Prop) : Prop := (∀ i, numOf v = some i → IsNumT i s y fun t => (plus = true ∧ 0 ≤ i → K (cs "+" ++ t) s) ∧ (¬(plus = true ∧ 0 ≤ i) → K t s)) ∧ (numOf v = none → y = (.error (pctX k n v), s))
theorem pctI_iff {β : Type} {c p n v w s} {y : R β} {K} {k : T → S → R β} (h : ∀ t s, K t s ↔ y = k t s) : PctI c p n v s y K ↔ y = Then (pctI c p n v w s) k := by
  unfold PctI pctI; cases numOf v with
  | none => exact ⟨fun l => l.2 rfl, fun l => ⟨fun _ q => (by cases q), fun _ => l⟩⟩
  | some i =>
    refine Iff.trans ⟨fun l => l.1 i rfl, fun l => ⟨fun _ q => (by cases q; exact l), fun q => by cases q⟩⟩ ?_
    dsimp only; rw [bind_run, then_then]; refine isNumT_iff fun t => ?_
    refine (if_iff (h _ _) (h _ _)).trans ?_
    show _ ↔ y = k (if _ then _ else _) s; split <;> exact Iff.rfl
/-- `a.n == b.n and …` for the names in their order: the first answer that is false, or the last one -/
def sameBy (o p : V) : List String → M V
  | [] => return .bool true
  | [n] => do eqM (← readP o n) (← readP p n)
  | n :: m :: l => do let r ← eqM (← readP o n) (← readP p n); if (← truthM r) = true then sameBy o p (m :: l) else return r
def SameBy (o p : V) (w : World) (y : R V) : List String → S → Prop
  | [], s => y = (.ok (.bool true), s)
  | [n], s => ReadP o n w s y fun a s => ReadP p n w s y fun b s => Compared a b w s y fun r s => y = (.ok r, s)
  | n :: m :: l, s => ReadP o n w s y fun a s => ReadP p n w s y fun b s => Compared a b w s y fun r s => Truth r w s y fun t s => (t = true → SameBy o p w y (m :: l) s) ∧ (¬t = true → y = (.ok r, s))
theorem compared_last {a b w s} {y : R V} : (Compared a b w s y fun v s => y = (.ok v, s)) ↔ y = eqM a b w s := (compared_iff (k := fun v s => (.ok v, s)) fun _ _ => Iff.rfl).trans (by rw [then_pure])
theorem sameBy_iff {o p w} {y : R V} : ∀ {l s}, SameBy o p w y l s ↔ y = sameBy o p l w s
  | [], _ => Iff.rfl
  | [_], _ => by unfold SameBy sameBy; simp only [bind_run]; exact readP_iff fun _ _ => readP_iff fun _ _ => compared_last
  | _ :: _ :: _, _ => by unfold SameBy sameBy; simp only [bind_run, ite_run]; exact readP_iff fun _ _ => readP_iff fun _ _ => compared_iff fun _ _ => truth_iff fun _ _ => if_iff sameBy_iff Iff.rfl
/-- `if not isinstance(other, c): return NotImplemented`, and then m -/
def ofClass (c : String) (other : V) (m : M V) : M V := do if (← isA "isinstance" [other, cls c]) = true then m else return cls "NotImplemented"
def OfClass (c : String) (other : V) (w : World) (s : S) (y : R V) (K : S → Prop) : Prop := IsA "isinstance" [other, .meth (cs c)] w s y fun b s => (b = true → K s) ∧ (¬b = true → y = (.ok (.meth (cs "NotImplemented")), s))
theorem ofClass_iff {c v w s} {y : R V} {K} {m : M V} (h : ∀ s, K s ↔ y = m w s) : OfClass c v w s y K ↔ y = ofClass c v m w s := by
  unfold OfClass ofClass; rw [bind_run]; exact isA_iff fun _ _ => by rw [ite_run]; exact if_iff (h _) Iff.rfl
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Tm
