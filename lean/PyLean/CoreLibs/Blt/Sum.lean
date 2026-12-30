import PyLean.CoreLibs.Blt.MinMax
import PyLean.Binary64.Float

/-! Python/bltinmodule.c, CPython 3.15.2: the compensated sum (:2825-2860) and sum (:2878-3111) -/

namespace PyLean.CoreLibs.Blt

open PyLean.Binary64 (F64 PyLong_AsDouble)

variable {O E S α β : Type}

structure CSum where
  hi : F64
  lo : F64
  deriving DecidableEq
/-- cs_from_double (:2832-2835): `(CompensatedSum) {x}` sets lo to 0.0. -/
def csFromDouble (x : F64) : CSum := ⟨x, F64.zero false⟩
/-- cs_add (:2838-2848) -/
def csAdd (total : CSum) (x : F64) : CSum :=
  let t := F64.add total.hi x
  if F64.ge (F64.abs total.hi) (F64.abs x) = true then ⟨t, F64.add total.lo (F64.add (F64.sub total.hi t) x)⟩
  else ⟨t, F64.add total.lo (F64.add (F64.sub x t) total.hi)⟩
/-- cs_to_double (:2851-2860) -/
def csToDouble (total : CSum) : F64 := if F64.ne total.lo (F64.zero false) = true ∧ total.lo.isFinite = true then F64.add total.hi total.lo else total.hi

def longMin : Int := -2 ^ 63
def longMax : Int := 2 ^ 63 - 1
/-- PyLong_CheckExact(item) || PyBool_Check(item), and the value -/
def exactInt : Kind → Option Int | .intExact i => some i | .bool b => some (if b then 1 else 0) | _ => none
/-- PyLong_Check(item), and the value -/
def anyInt : Kind → Option Int | .intSub i => some i | k => exactInt k
/-- PyFloat_Check(item), and the value -/
def anyFlt : Kind → Option F64 | .flt x => some x | .fltSub x => some x | _ => none

/-- The end of a fast loop: `.inl` is the answer of sum(), `.inr` the object with which the next loop goes on. -/
abbrev Left (O : Type) := O ⊕ O
/-- A turn of the loop over ints (:2927-2970); i_result is a C long. -/
def intTurn (W : World O E S) (it : O) (iResult : Int) : L E S (Int ⊕ Left O) := do
  match ← pyIterNext W it with
  | none => return .inr (.inl (W.ofInt iResult))
  | some item =>
    let slow : L E S (Int ⊕ Left O) := do let temp ← op (W.add (W.ofInt iResult) item); return .inr (.inr temp)
    match exactInt (W.kind item) with
    | some b => if (longMin ≤ b ∧ b ≤ longMax) ∧ (if 0 ≤ iResult then b ≤ longMax - iResult else longMin - iResult ≤ b) then return .inl (iResult + b) else slow
    | none => slow
/-- A turn of the loop over floats (:2976-3018) -/
def fltTurn (W : World O E S) (it : O) (c : CSum) : L E S (CSum ⊕ Left O) := do
  match ← pyIterNext W it with
  | none => return .inr (.inl (W.ofFlt (csToDouble c)))
  | some item => match W.kind item with
    | .flt x => return .inl (csAdd c x)
    | k => match anyInt k with
      | some i => do let v ← ofPy (PyLong_AsDouble i); return .inl (csAdd c v)
      | none => do let temp ← op (W.add (W.ofFlt (csToDouble c)) item); return .inr (.inr temp)
/-- A turn of the loop over complex numbers (:3021-3076) -/
def cplxTurn (W : World O E S) (it : O) (c : CSum × CSum) : L E S ((CSum × CSum) ⊕ Left O) := do
  match ← pyIterNext W it with
  | none => return .inr (.inl (W.ofCplx (csToDouble c.1) (csToDouble c.2)))
  | some item => match W.kind item with
    | .cplx re im => return .inl (csAdd c.1 re, csAdd c.2 im)
    | k => match anyInt k with
      | some i => do let v ← ofPy (PyLong_AsDouble i); return .inl (csAdd c.1 v, c.2)
      | none => match anyFlt k with
        | some x => return .inl (csAdd c.1 x, c.2)
        | none => do let temp ← op (W.add (W.ofCplx (csToDouble c.1) (csToDouble c.2)) item); return .inr (.inr temp)
/-- A turn of the loop over all other objects (:3079-3108) -/
def objTurn (W : World O E S) (it : O) (result : O) : L E S (O ⊕ O) := do
  match ← pyIterNext W it with
  | none => return .inr result
  | some item => do let temp ← op (W.add result item); return .inl temp
/-- The four loops, one behind the other: each looks at the type of result anew. -/
def sumObj (W : World O E S) (it result : O) : L E S O := loop (objTurn W it) result
def sumCplx (W : World O E S) (it result : O) : L E S O :=
  match W.kind result with
  | .cplx re im => do match ← loop (cplxTurn W it) (csFromDouble re, csFromDouble im) with | .inl v => return v | .inr result => sumObj W it result
  | _ => sumObj W it result
def sumFlt (W : World O E S) (it result : O) : L E S O :=
  match W.kind result with
  | .flt x => do match ← loop (fltTurn W it) (csFromDouble x) with | .inl v => return v | .inr result => sumCplx W it result
  | _ => sumCplx W it result
def sumInt (W : World O E S) (it result : O) : L E S O :=
  match W.kind result with
  | .intExact i => if longMin ≤ i ∧ i ≤ longMax then do match ← loop (intTurn W it) i with | .inl v => return v | .inr result => sumFlt W it result
      else sumFlt W it result
  | _ => sumFlt W it result
/-- builtin_sum_impl; start is NULL when it is left out. The iterator is made before start is looked at. -/
def builtinSum (W : World O E S) (iterable : O) (start : Option O) : L E S O := do
  let it ← op (W.iter iterable)
  match start with
  | none => sumInt W it (W.ofInt 0)
  | some r => match W.kind r with
    | .str => fail "TypeError" "sum() can't sum strings [use ''.join(seq) instead]"
    | .bytes => fail "TypeError" "sum() can't sum bytes [use b''.join(seq) instead]"
    | .bytearray => fail "TypeError" "sum() can't sum bytearray [use b''.join(seq) instead]"
    | _ => sumInt W it r

/-! ### The law: one machine in the place of the four loops -/
/-- How sum() keeps what it has so far: a C long, one or two compensated sums, or an object -/
inductive Acc (O : Type) | ints (i : Int) | flts (c : CSum) | cplx (re im : CSum) | objs (r : O)
/-- A C long holds it. -/
def Fits (i : Int) : Prop := -2 ^ 63 ≤ i ∧ i < 2 ^ 63
instance (i : Int) : Decidable (Fits i) := inferInstanceAs (Decidable (_ ∧ _))
/-- How a sum that is the object r goes on, when the first n of the three fast ways are over: they come in the order int, float, complex, and none comes back. -/
def accOf (W : World O E S) (n : Nat) (r : O) : Acc O :=
  match W.kind r with
  | .intExact i => if n = 0 ∧ Fits i then .ints i else .objs r
  | .flt x => if n ≤ 1 then .flts ⟨x, F64.zero false⟩ else .objs r
  | .cplx a b => if n ≤ 2 then .cplx ⟨a, F64.zero false⟩ ⟨b, F64.zero false⟩ else .objs r
  | _ => .objs r
/-- The object for what it has -/
def Acc.val (W : World O E S) : Acc O → O
  | .ints i => W.ofInt i
  | .flts c => W.ofFlt (csToDouble c)
  | .cplx a b => W.ofCplx (csToDouble a) (csToDouble b)
  | .objs r => r
/-- An int that is no double: the exception of PyLong_AsDouble(), else its value rounded -/
def AsDouble (i : Int) (s : S) (y : Res E S β) (K : F64 → Prop) : Prop :=
  ((F64.ofInt i).isInf = true → y = (.error (.new "OverflowError" "int too large to convert to float"), s)) ∧ ((F64.ofInt i).isInf = false → K (F64.ofInt i))
/-- One more item x: K gets the new sum. Where no fast way takes the item, it is `sum + x` of the outside. -/
def PutAt (W : World O E S) (x : O) (s : S) (y : Res E S β) (K : Acc O → S → Prop) : Acc O → Prop
  | .ints i =>
    let plus := Ask (W.add (W.ofInt i) x s) y fun r s => K (accOf W 1 r) s
    match W.kind x with
    | .intExact b => (Fits b ∧ Fits (i + b) → K (.ints (i + b)) s) ∧ (¬(Fits b ∧ Fits (i + b)) → plus)
    | .bool b => (Fits (i + b.toInt) → K (.ints (i + b.toInt)) s) ∧ (¬Fits (i + b.toInt) → plus)
    | _ => plus
  | .flts c => match W.kind x with
    | .flt v => K (.flts (csAdd c v)) s
    | .intExact i | .intSub i => AsDouble i s y fun v => K (.flts (csAdd c v)) s
    | .bool b => K (.flts (csAdd c (F64.ofInt b.toInt))) s
    | _ => Ask (W.add (W.ofFlt (csToDouble c)) x s) y fun r s => K (accOf W 2 r) s
  | .cplx a b => match W.kind x with
    | .cplx v w => K (.cplx (csAdd a v) (csAdd b w)) s
    | .intExact i | .intSub i => AsDouble i s y fun v => K (.cplx (csAdd a v) b) s
    | .bool t => K (.cplx (csAdd a (F64.ofInt t.toInt)) b) s
    | .flt v | .fltSub v => K (.cplx (csAdd a v) b) s
    | _ => Ask (W.add (W.ofCplx (csToDouble a) (csToDouble b)) x s) y fun r s => K (accOf W 3 r) s
  | .objs r => Ask (W.add r x s) y fun r s => K (.objs r) s
def SumTurn (W : World O E S) (it : O) (a : Acc O) (s : S) (r : Res E S (Acc O ⊕ O)) : Prop :=
  NextOf W it s r (fun s => r = (.ok (.inr (a.val W)), s)) fun x s => PutAt W x s r (fun a s => r = (.ok (.inl a), s)) a
/-- sum(x) and sum(x, start) -/
def SumAt (W : World O E S) (x : O) (start : Option O) (s : S) (y : Res E S O) : Prop :=
  Ask (W.iter x s) y fun it s => (start = none → Runs (SumTurn W it) (accOf W 0 (W.ofInt 0)) s y) ∧ ∀ r, start = some r →
    (W.kind r = .str → y = (.error (.new "TypeError" "sum() can't sum strings [use ''.join(seq) instead]"), s)) ∧
    (W.kind r = .bytes → y = (.error (.new "TypeError" "sum() can't sum bytes [use b''.join(seq) instead]"), s)) ∧
    (W.kind r = .bytearray → y = (.error (.new "TypeError" "sum() can't sum bytearray [use b''.join(seq) instead]"), s)) ∧
    (W.kind r ≠ .str → W.kind r ≠ .bytes → W.kind r ≠ .bytearray → Runs (SumTurn W it) (accOf W 0 r) s y)

/-- The machine as a program -/
def tailR (f : α → Acc O) (g : O → Acc O) : α ⊕ Left O → Acc O ⊕ O | .inl b => .inl (f b) | .inr (.inl v) => .inr v | .inr (.inr r) => .inl (g r)
def sumStep (W : World O E S) (it : O) : Acc O → L E S (Acc O ⊕ O)
  | .ints i => do let r ← intTurn W it i; return tailR .ints (accOf W 1) r
  | .flts c => do let r ← fltTurn W it c; return tailR .flts (accOf W 2) r
  | .cplx a b => do let r ← cplxTurn W it (a, b); return tailR (fun c => .cplx c.1 c.2) (accOf W 3) r
  | .objs r => objTurn W it r >>= fun r => pure (match r with | .inl b => .inl (.objs b) | .inr v => .inr v)
theorem chain {σ : Type} {turn : σ → L E S (σ ⊕ Left O)} {M : Acc O → L E S (Acc O ⊕ O)} {f : σ → Acc O} {g : O → Acc O}
    (h : ∀ a, M (f a) = turn a >>= fun r => pure (tailR f g r)) {a s y} :
    Gives (loop turn a >>= fun r => match r with | .inl v => pure v | .inr r => loop M (g r)) s y ↔ Gives (loop M (f a)) s y := by
  have L1 : ∀ {σ α : Type} {t : σ → L E S (σ ⊕ α)} {a s y}, Runs (fun a s x => Gives (t a) s x) a s y ↔ Gives (loop t a) s y := loop_iff fun _ _ _ => Iff.rfl
  constructor
  · intro q0; obtain ⟨r, q1, o⟩ := gives_bind.1 q0; have w := L1.2 q1; clear q0 q1; rw [← L1]
    induction w with
    | fails q => cases o; refine .fails ?_; rw [h]; exact gives_bind.2 ⟨_, q, rfl⟩
    | @ends a s v s' q =>
      cases v with
      | inl v => cases gives_pure.2 o; refine .ends ?_; rw [h]; exact gives_bind.2 ⟨_, q, gives_pure.1 rfl⟩
      | inr v => refine .goes ?_ (L1.2 o); rw [h]; exact gives_bind.2 ⟨_, q, gives_pure.1 rfl⟩
    | goes q _ ih => refine .goes ?_ (ih o); rw [h]; exact gives_bind.2 ⟨_, q, gives_pure.1 rfl⟩
  · intro q0; have w := L1.2 q0; clear q0; generalize hb : f a = b at w
    induction w generalizing a with
    | fails q =>
      subst hb; rw [h] at q; obtain ⟨⟨e | r, s1⟩, q, o⟩ := gives_bind.1 q
      · cases o; exact gives_bind.2 ⟨_, L1.1 (.fails q), rfl⟩
      · cases gives_pure.2 o
    | ends q =>
      subst hb; rw [h] at q; obtain ⟨⟨e | r, s1⟩, q, o⟩ := gives_bind.1 q
      · cases o
      · have o := gives_pure.2 o
        rcases r with r | r | r <;> cases o
        exact gives_bind.2 ⟨_, L1.1 (.ends q), gives_pure.1 rfl⟩
    | goes q w ih =>
      subst hb; rw [h] at q; obtain ⟨⟨e | r, s1⟩, q, o⟩ := gives_bind.1 q
      · cases o
      · have o := gives_pure.2 o
        rcases r with r | r | r <;> cases o
        · obtain ⟨z, q', o⟩ := gives_bind.1 (ih rfl); exact gives_bind.2 ⟨z, L1.1 (.goes q (L1.2 q')), o⟩
        · exact gives_bind.2 ⟨_, L1.1 (.ends q), L1.1 w⟩
theorem bind_congr {m : L E S α} {k k' : α → L E S β} (h : ∀ a s y, Gives (k a) s y ↔ Gives (k' a) s y) {s y} : Gives (m >>= k) s y ↔ Gives (m >>= k') s y := by
  rw [gives_bind, gives_bind]; exact behind_ex fun a s => h a s y
theorem obj_loop {W : World O E S} {it r s y} : Gives (sumObj W it r) s y ↔ Gives (loop (sumStep W it) (.objs r)) s y := by
  unfold sumObj; rw [← loop_iff (At := fun a s x => Gives (objTurn W it a) s x) fun _ _ _ => Iff.rfl]
  refine loop_map (f := Acc.objs) fun a s z => ?_; rw [← gives_map]; unfold sumStep; exact bind_congr fun r _ _ => by cases r <;> exact Iff.rfl
theorem fits_iff {i : Int} : (longMin ≤ i ∧ i ≤ longMax) ↔ Fits i := by unfold longMin longMax Fits; omega
theorem cplx_loop {W : World O E S} {it r s y} : Gives (sumCplx W it r) s y ↔ Gives (loop (sumStep W it) (accOf W 2 r)) s y := by
  unfold sumCplx accOf; split
  · rename_i h; simp only [h, Nat.le_refl, ite_true]; refine Iff.trans ?_ (chain (turn := cplxTurn W it) (M := sumStep W it) (a := (csFromDouble _, csFromDouble _)) (f := fun c => .cplx c.1 c.2) (g := accOf W 3) fun _ => rfl)
    refine bind_congr fun a s y => ?_
    rcases a with v | r; exact Iff.rfl
    dsimp only; rw [obj_loop]; have : accOf W 3 r = .objs r := by unfold accOf; split <;> simp
    rw [this]
  · rename_i h; rw [obj_loop]; split <;> first | simp; done | (rename_i q; exact absurd q (h _ _))
theorem flt_loop {W : World O E S} {it r s y} : Gives (sumFlt W it r) s y ↔ Gives (loop (sumStep W it) (accOf W 1 r)) s y := by
  unfold sumFlt; split
  · rename_i x h; have : accOf W 1 r = .flts (csFromDouble x) := by unfold accOf; simp only [h, Nat.le_refl, ite_true]; rfl
    rw [this, ← chain (turn := fltTurn W it) (f := .flts) (g := accOf W 2) fun _ => rfl]
    refine bind_congr fun a s y => ?_
    rcases a with v | r; exact Iff.rfl
    exact cplx_loop
  · rename_i h; rw [cplx_loop]; have : accOf W 2 r = accOf W 1 r := by unfold accOf; split <;> first | simp; done | (rename_i q; exact absurd q (h _))
    rw [this]
theorem int_loop {W : World O E S} {it r s y} : Gives (sumInt W it r) s y ↔ Gives (loop (sumStep W it) (accOf W 0 r)) s y := by
  have big : accOf W 0 r = accOf W 1 r ∨ ∃ i, W.kind r = .intExact i ∧ Fits i := by
    unfold accOf; split
    · rename_i i h; by_cases f : Fits i; exact .inr ⟨i, h, f⟩; exact .inl (by simp [f])
    all_goals exact .inl (by simp)
  unfold sumInt; split
  · rename_i i h; by_cases f : Fits i
    · rw [ite_eq_left (fits_iff.2 f)]; have : accOf W 0 r = .ints i := by unfold accOf; simp only [h, f, and_self, ite_true]
      rw [this, ← chain (turn := intTurn W it) (f := .ints) (g := accOf W 1) fun _ => rfl]
      refine bind_congr fun a s y => ?_
      rcases a with v | r; exact Iff.rfl
      exact flt_loop
    · rw [ite_eq_right (fun q => f (fits_iff.1 q)), flt_loop]
      rcases big with b | ⟨j, h', g⟩; rw [b]; rw [h] at h'; cases h'; exact absurd g f
  · rename_i h; rw [flt_loop]; rcases big with b | ⟨j, h', _⟩; rw [b]; exact absurd h' (h _)
theorem asDouble_iff {i : Int} {k : F64 → L E S β} {K : F64 → Prop} {s y} (h : ∀ v, K v ↔ Gives (k v) s y) : AsDouble i s y K ↔ Gives (ofPy (PyLong_AsDouble i) >>= k) s y := by
  unfold AsDouble PyLong_AsDouble; dsimp only
  cases hi : (F64.ofInt i).isInf
  · simp only [Bool.false_eq_true, ite_false]; unfold ofPy; dsimp only; rw [pure_bind_iff, ← h]; simp
  · simp only [ite_true]; unfold ofPy; dsimp only; rw [← fail_bind]; simp [PyExc.className, PyExc.message]
theorem bool_dbl {b : Bool} : PyLong_AsDouble (if b = true then 1 else 0) = .ok (F64.ofInt b.toInt) := by cases b <;> rfl
theorem turn_iff {W : World O E S} {it a s r} : SumTurn W it a s r ↔ Gives (sumStep W it a) s r := by
  unfold SumTurn
  cases a with
  | ints i =>
    unfold sumStep intTurn; rw [bind_bind]; refine next_iff (fun s => ?_) fun x s => ?_ <;> dsimp only
    · rw [pure_bind_iff]; exact gives_pure
    · have hp : (Ask (W.add (W.ofInt i) x s) r fun q s => r = (.ok (.inl (accOf W 1 q)), s)) ↔ Gives ((op (W.add (W.ofInt i) x) >>= fun temp => (pure (.inr (.inr temp)) : L E S (Int ⊕ Left O))) >>= fun r => pure (tailR .ints (accOf W 1) r)) s r := by
        rw [bind_bind]; refine ask_iff fun _ _ => ?_; rw [pure_bind_iff]; exact gives_pure
      have go : ∀ b, (r = (.ok (.inl (Acc.ints (i + b))), s)) ↔ Gives ((pure (.inl (i + b)) : L E S (Int ⊕ Left O)) >>= fun r => pure (tailR .ints (accOf W 1) r)) s r := fun b => by
        rw [pure_bind_iff]; exact gives_pure
      have fit : ∀ b : Int, ((longMin ≤ b ∧ b ≤ longMax) ∧ (if 0 ≤ i then b ≤ longMax - i else longMin - i ≤ b)) ↔ (Fits b ∧ Fits (i + b)) := fun b => by unfold longMin longMax Fits; split <;> omega
      unfold PutAt exactInt; cases W.kind x <;> dsimp only <;> try exact hp
      · rename_i b; simp only [fit]; rw [ite_bind]; exact if_iff (go b) hp
      · rename_i b; simp only [fit]; rw [ite_bind]
        have e : (if b = true then (1 : Int) else 0) = b.toInt := by cases b <;> rfl
        have f : Fits b.toInt := by cases b <;> decide
        rw [e]; simp only [f, true_and]; exact if_iff (go _) hp
  | flts c =>
    unfold sumStep fltTurn; rw [bind_bind]; refine next_iff (fun s => ?_) fun x s => ?_ <;> dsimp only
    · rw [pure_bind_iff]; exact gives_pure
    · have hp : (Ask (W.add (W.ofFlt (csToDouble c)) x s) r fun q s => r = (.ok (.inl (accOf W 2 q)), s)) ↔ Gives ((op (W.add (W.ofFlt (csToDouble c)) x) >>= fun temp => (pure (.inr (.inr temp)) : L E S (CSum ⊕ Left O))) >>= fun r => pure (tailR .flts (accOf W 2) r)) s r := by
        rw [bind_bind]; refine ask_iff fun _ _ => ?_; rw [pure_bind_iff]; exact gives_pure
      unfold PutAt anyInt exactInt; cases W.kind x <;> dsimp only <;> try exact hp
      · rw [bind_bind]; refine asDouble_iff fun v => ?_; rw [pure_bind_iff]; exact gives_pure
      · rename_i b; rw [bool_dbl, bind_bind]; unfold ofPy; dsimp only; rw [pure_bind_iff, pure_bind_iff]; exact gives_pure
      · rw [bind_bind]; refine asDouble_iff fun v => ?_; rw [pure_bind_iff]; exact gives_pure
      · rw [pure_bind_iff]; exact gives_pure
  | cplx a b =>
    unfold sumStep cplxTurn; rw [bind_bind]; refine next_iff (fun s => ?_) fun x s => ?_ <;> dsimp only
    · rw [pure_bind_iff]; exact gives_pure
    · have hp : (Ask (W.add (W.ofCplx (csToDouble a) (csToDouble b)) x s) r fun q s => r = (.ok (.inl (accOf W 3 q)), s)) ↔ Gives ((op (W.add (W.ofCplx (csToDouble a) (csToDouble b)) x) >>= fun temp => (pure (.inr (.inr temp)) : L E S ((CSum × CSum) ⊕ Left O))) >>= fun r => pure (tailR (fun c => .cplx c.1 c.2) (accOf W 3) r)) s r := by
        rw [bind_bind]; refine ask_iff fun _ _ => ?_; rw [pure_bind_iff]; exact gives_pure
      unfold PutAt anyInt anyFlt exactInt; cases W.kind x <;> dsimp only <;> try exact hp
      · rw [bind_bind]; refine asDouble_iff fun v => ?_; rw [pure_bind_iff]; exact gives_pure
      · rename_i b; rw [bool_dbl, bind_bind]; unfold ofPy; dsimp only; rw [pure_bind_iff, pure_bind_iff]; exact gives_pure
      · rw [bind_bind]; refine asDouble_iff fun v => ?_; rw [pure_bind_iff]; exact gives_pure
      · rw [pure_bind_iff]; exact gives_pure
      · rw [pure_bind_iff]; exact gives_pure
      · rw [pure_bind_iff]; exact gives_pure
  | objs v =>
    unfold sumStep objTurn; rw [bind_bind]; refine next_iff (fun s => ?_) fun x s => ?_ <;> dsimp only
    · rw [pure_bind_iff]; exact gives_pure
    · rw [bind_bind]; refine ask_iff fun _ _ => ?_; rw [pure_bind_iff]; exact gives_pure
theorem sum_iff {W : World O E S} {x start s y} : SumAt W x start s y ↔ Gives (builtinSum W x start) s y := by
  have R : ∀ {it a s}, Runs (SumTurn W it) a s y ↔ Gives (loop (sumStep W it) a) s y := loop_iff (At := SumTurn W _) fun _ _ _ => turn_iff
  unfold SumAt builtinSum; refine ask_iff fun it s => ?_
  cases start with
  | none => dsimp only; rw [int_loop, ← R]; simp
  | some r =>
    dsimp only; refine Iff.trans ⟨fun l => l.2 r rfl, fun l => ⟨nofun, fun _ e => by cases e; exact l⟩⟩ ?_
    split <;> rename_i h
    · rw [← gives_fail]; simp [h]
    · rw [← gives_fail]; simp [h]
    · rw [← gives_fail]; simp [h]
    · rw [int_loop, ← R]; rename_i h1 h2; exact ⟨fun l => l.2.2.2 h1 h2 h, fun l => ⟨fun q => absurd q h1, fun q => absurd q h2, fun q => absurd q h, fun _ _ _ => l⟩⟩
end PyLean.CoreLibs.Blt
