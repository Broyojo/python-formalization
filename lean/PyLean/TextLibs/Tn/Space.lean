import PyLean.TextLibs.Tn.Check

/-! Lib/tabnanny.py: Whitespace, format_witnesses, process_tokens and __getattr__ -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Tn

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Po
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sv
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Wb
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Sc (sysA SysA sysA_iff neV NeV neV_iff)

/-! ### Whitespace.__init__ (:156-177) -/
/-- The names b, n, nt and count of the loop -/
structure Scan where
  b : Nat
  n : Nat
  nt : Nat
  count : List Nat
/-- `if b >= len(count): count = count + [0] * (b - len(count) + 1)`, and `count[b] = count[b] + 1` -/
def bump (c : List Nat) (b : Nat) : List Nat := (c ++ List.replicate (b + 1 - c.length) 0).modify b (· + 1)
/-- r is as long as it must be for the place b, and has one more there; new places have 0. -/
def Bump (c : List Nat) (b : Nat) (r : List Nat) : Prop := r.length = max c.length (b + 1) ∧ ∀ i, r.getD i 0 = c.getD i 0 + if i = b then 1 else 0
theorem bump_iff {c b r} : Bump c b r ↔ r = bump c b := by
  have h : Bump c b (bump c b) := by
    unfold Bump bump
    refine ⟨by simp only [List.length_modify, List.length_append, List.length_replicate]; omega, fun i => ?_⟩
    have z : (c ++ List.replicate (b + 1 - c.length) 0).getD i 0 = c.getD i 0 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
      split
      · rfl
      · rename_i g; rw [List.getElem?_eq_none (Nat.le_of_not_lt g), List.getElem?_replicate]; split <;> rfl
    rw [List.getD_eq_getElem?_getD, List.getElem?_modify, ← z, List.getD_eq_getElem?_getD]
    by_cases e : i = b
    · subst e
      have l : i < (c ++ List.replicate (i + 1 - c.length) 0).length := by simp only [List.length_append, List.length_replicate]; omega
      rw [List.getElem?_eq_getElem l]; simp
    · rw [if_neg e]; simp [show ¬b = i from fun q => e q.symm]
  refine ⟨fun q => List.ext_getElem (q.1.trans h.1.symm) fun i a b' => ?_, fun q => q ▸ h⟩
  have := (q.2 i).trans (h.2 i).symm
  simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem a, List.getElem?_eq_getElem b', Option.getD_some] using this
/-- One turn for the character x: go on with a new state after a blank or a tab, or stop -/
def turnW (bl tb x : V) (a : Scan) (go : Scan → M Scan) : M Scan := do
  let e ← eqV x bl
  ifV e (go ⟨a.b + 1, a.n + 1, a.nt, a.count⟩) (do
    let e ← eqV x tb
    ifV e (go ⟨0, a.n + 1, a.nt + 1, bump a.count a.b⟩) (return a))
def TurnW (bl tb x : V) (a : Scan) (Go : Scan → S → Prop) (w : World) (s : S) (y : R Scan) : Prop := Got (EqV x bl w s) y fun e s => IfV e w s y (fun s => Go ⟨a.b + 1, a.n + 1, a.nt, a.count⟩ s) fun s =>
  Got (EqV x tb w s) y fun e s => IfV e w s y (fun s => ∀ c, Bump a.count a.b c → Go ⟨0, a.n + 1, a.nt + 1, c⟩ s) fun s => y = (.ok a, s)
theorem turnW_iff {bl tb x a w s y} {Go : Scan → S → Prop} {go : Scan → M Scan} (h : ∀ a s, Go a s ↔ y = go a w s) : TurnW bl tb x a Go w s y ↔ y = turnW bl tb x a go w s := by
  unfold TurnW turnW; simp only [bump_iff, forall_eq, bind_run]
  refine got_iff (fun _ => eqV_iff) fun _ _ => ifV_iff (fun _ => h _ _) fun _ => ?_
  rw [bind_run]; exact got_iff (fun _ => eqV_iff) fun _ _ => ifV_iff (fun _ => h _ _) fun _ => Iff.rfl
def scanL (bl tb : V) : List V → Scan → M Scan | [], a => return a | x :: l, a => turnW bl tb x a (scanL bl tb l)
def ScanL (bl tb : V) (w : World) (y : R Scan) : List V → Scan → S → Prop | [], a, s => y = (.ok a, s) | x :: l, a, s => TurnW bl tb x a (ScanL bl tb w y l) w s y
theorem scanL_iff {bl tb w y} : ∀ l a s, ScanL bl tb w y l a s ↔ y = scanL bl tb l a w s
  | [], _, _ => Iff.rfl
  | _ :: l, _, _ => turnW_iff (scanL_iff l)
/-- The same with an iterator that is asked for the next one -/
def scanN (bl tb it : V) : Nat → Scan → M Scan
  | 0, _ => raise fuelX
  | n + 1, a => fun w s => Else (w.ask "next" [it] s) ["StopIteration"] (fun _ s => (.ok a, s)) fun x s => turnW bl tb x a (scanN bl tb it n) w s
def ScanN (bl tb it : V) (w : World) (y : R Scan) : Nat → Scan → S → Prop
  | 0, _, s => y = (.error fuelX, s)
  | n + 1, a, s => Or (w.ask "next" [it] s) ["StopIteration"] y (fun _ s => y = (.ok a, s)) fun x s => TurnW bl tb x a (ScanN bl tb it w y n) w s y
theorem scanN_iff {bl tb it w y} : ∀ n a s, ScanN bl tb it w y n a s ↔ y = scanN bl tb it n a w s
  | 0, _, _ => Iff.rfl
  | n + 1, a, _ => or_iff (g := fun _ s => (.ok a, s)) (fun _ _ => Iff.rfl) fun _ _ => turnW_iff (scanN_iff n)
theorem turnW_le {bl tb x a} {g g' : Scan → M Scan} (h : ∀ a, Le (g a) (g' a)) : Le (turnW bl tb x a g) (turnW bl tb x a g') := le_bind (le_refl _) fun _ => le_ifV (h _) (le_bind (le_refl _) fun _ => le_ifV (h _) (le_refl _))
theorem scanN_le {bl tb it} : ∀ n a, Le (scanN bl tb it n a) (scanN bl tb it (n + 1) a)
  | 0, _ => le_none _
  | n + 1, _ => le_else (p := fun w s => w.ask "next" [it] s) (by decide) (le_refl _) (fun _ => le_refl _) fun _ => turnW_le (scanN_le n)
def scanV (n : Nat) (bl tb v : V) : M Scan := onSome (seqOf v) (fun l => scanL bl tb l ⟨0, 0, 0, []⟩) (if known v = true then raise (noIter v) else do let it ← call "iter" [v]; scanN bl tb it n ⟨0, 0, 0, []⟩)
def ScanV (n : Nat) (bl tb v : V) (w : World) (s : S) (y : R Scan) : Prop := OnSome (seqOf v) (fun l => ScanL bl tb w y l ⟨0, 0, 0, []⟩ s) ((known v = true → y = (.error (noIter v), s)) ∧ (¬known v = true → On (w.ask "iter" [v] s) y fun it s => ScanN bl tb it w y n ⟨0, 0, 0, []⟩ s))
theorem scanV_iff {n bl tb v w s y} : ScanV n bl tb v w s y ↔ y = scanV n bl tb v w s := onSome_iff (fun _ => scanL_iff _ _ _) (by rw [ite_run]; exact if_iff Iff.rfl (by rw [bind_run]; exact on_iff fun _ _ => scanN_iff _ _ _))
/-- The pair (count, trailing) as Python has it -/
def normV (c : List Nat) (b : Nat) : V := Dt.tupleV [Dt.tupleV (c.map fun (i : Nat) => .int (i : Int)), .int b]
/-- raw is the argument. Of the blanks and tabs at its start n is the number and nt that of the tabs; norm is the pair of a tuple, whose member i is the number of the tabs behind i blanks, and the number of the blanks at the end; is_simple says that no tab comes behind a blank. -/
def spaceInit (n : Nat) (ws : V) : M V := do
  let _ ← keep [("self.raw", ws)]
  let p ← glob "Whitespace.S"
  let q ← glob "Whitespace.T"
  let r ← ownA "self.raw" "Whitespace"
  let a ← scanV n p q r
  keep [("self.n", .int a.n), ("self.nt", .int a.nt), ("self.norm", normV a.count a.b), ("self.is_simple", .bool (decide (a.count.length ≤ 1)))]
def SpaceInitAt (n : Nat) (ws : V) (w : World) (s : S) (y : R V) : Prop := Got (fun z : R V => z = (.ok .none, told [("self.raw", ws)] s)) y fun _ s =>
  Glob s "Whitespace.S" y fun p =>
  Glob s "Whitespace.T" y fun q =>
  Own s "self.raw" "Whitespace" y fun r =>
  Got (ScanV n p q r w s) y fun a s =>
  y = (.ok .none, told [("self.n", .int a.n), ("self.nt", .int a.nt), ("self.norm", normV a.count a.b), ("self.is_simple", .bool (decide (a.count.length ≤ 1)))] s)
theorem spaceInit_iff {n : Nat} {ws : V} {w s y} : SpaceInitAt n ws w s y ↔ y = spaceInit n ws w s := by
  unfold SpaceInitAt spaceInit
  tn

theorem spaceInit_settled (ws : V) : Settled fun n => spaceInit n ws := settled fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_onSome (fun _ => le_refl _) (le_ite (le_refl _) (le_bind (le_refl _) fun _ => scanN_le _ _))) fun _ => le_refl _
/-! ### longest_run_of_spaces (:181-183), indent_level (:185-204) and equal (:208-209)
norm and nt are what __init__ makes: a pair of a tuple of numbers and a number, and a number. -/
def allInts : List V → Option (List Int) | [] => some [] | v :: l => match numOf v, allInts l with | some i, some r => some (i :: r) | _, _ => none
def normOf (v : V) : Option (List Int × Int) := match tupleOf v with | some [c, b] => (match (tupleOf c).bind allInts, numOf b with | some c, some b => some (c, b) | _, _ => none) | _ => none
def longest : M V := do
  let v ← ownA "self.norm" "Whitespace"
  onSome (normOf v) (fun p => return .int (max ((p.1.length : Int) - 1) p.2)) (raise badShape)
/-- One less than the length of count, or the number of blanks at the end, when this is more -/
def LongestAt (_ : World) (s : S) (y : R V) : Prop := Own s "self.norm" "Whitespace" y fun v => OnSome (normOf v) (fun p => ∀ m : Int, (p.1.length : Int) - 1 ≤ m → p.2 ≤ m → (m = p.1.length - 1 ∨ m = p.2) → y = (.ok (.int m), s)) (y = (.error badShape, s))
theorem longest_iff {w s y} : LongestAt w s y ↔ y = longest w s := by
  unfold LongestAt longest; rw [bind_run]
  exact own_iff fun _ => onSome_iff (fun p => ⟨fun q => q _ (by omega) (by omega) (by omega), fun q m a b c => by rw [show m = max ((p.1.length : Int) - 1) p.2 by omega]; exact q⟩) Iff.rfl
def zeroDiv : X := builtinX "ZeroDivisionError" ["ArithmeticError"] (cs "division by zero")
/-- The number that range() takes: that of an int, or of the __index__ of an object -/
def toIndex (v : V) : M Int := onSome (numOf v) (fun i => return i) (if known v = true then raise (noIndex v) else do let r ← call "index" [v]; onSome (numOf r) (fun i => return i) (raise badShape))
def ToIndex (v : V) (w : World) (s : S) (y : R Int) : Prop := OnSome (numOf v) (fun i => y = (.ok i, s)) ((known v = true → y = (.error (noIndex v), s)) ∧ (¬known v = true → On (w.ask "index" [v] s) y fun r s => OnSome (numOf r) (fun i => y = (.ok i, s)) (y = (.error badShape, s))))
theorem toIndex_iff {v w s y} : ToIndex v w s y ↔ y = toIndex v w s := by unfold ToIndex toIndex; tn
/-- r is the place i of c, which is counted from the end when i is negative; there is none beyond the ends. -/
def PlaceOf (c : List Int) (i : Int) (r : Option Int) : Prop := (0 ≤ i → r = c[i.toNat]?) ∧ (i < 0 → 0 ≤ i + c.length → r = c[(i + c.length).toNat]?) ∧ (i + c.length < 0 → r = none)
def placeOf (c : List Int) (i : Int) : Option Int := if 0 ≤ i then c[i.toNat]? else if 0 ≤ i + c.length then c[(i + c.length).toNat]? else none
theorem placeOf_iff {c i r} : PlaceOf c i r ↔ r = placeOf c i := by
  unfold PlaceOf placeOf; split
  · exact ⟨fun q => q.1 ‹_›, fun q => ⟨fun _ => q, fun _ => by omega, fun _ => by omega⟩⟩
  · split
    · exact ⟨fun q => q.2.1 (by omega) ‹_›, fun q => ⟨fun _ => by omega, fun _ _ => q, fun _ => by omega⟩⟩
    · exact ⟨fun q => q.2.2 (by omega), fun q => ⟨fun _ => by omega, fun _ _ => by omega, fun _ => q⟩⟩
/-- The IndexError for a place below -2 ** 63 (PyNumber_AsSsize_t) -/
def farPlace : X := builtinX "IndexError" ["LookupError"] (cs "cannot fit 'int' into an index-sized integer")
/-- il and the sum of `i//tabsize * count[i]` over the n numbers from i on, with `//` that rounds down; the first division by 0, place that is no index, or place that count does not have, ends it. The numbers are below the length of count. -/
def sumBy (c : List Int) (ts : Int) : Nat → Int → Int → M Int
  | 0, _, il => return il
  | n + 1, i, il => if ts = 0 then raise zeroDiv else if i < -2 ^ 63 then raise farPlace else onSome (placeOf c i) (fun x => sumBy c ts n (i + 1) (il + i.fdiv ts * x)) (raise (rangeX "tuple"))
def SumBy (c : List Int) (ts : Int) (y : R Int) : Nat → Int → Int → S → Prop
  | 0, _, il, s => y = (.ok il, s)
  | n + 1, i, il, s => (ts = 0 → y = (.error zeroDiv, s)) ∧ (¬ts = 0 → (i < -2 ^ 63 → y = (.error farPlace, s)) ∧ (¬i < -2 ^ 63 → ∀ r, PlaceOf c i r → OnSome r (fun x => ∀ q m : Int, i = ts * q + m → (0 < ts → 0 ≤ m ∧ m < ts) → (ts < 0 → ts < m ∧ m ≤ 0) → SumBy c ts y n (i + 1) (il + q * x) s) (y = (.error (rangeX "tuple"), s))))
theorem fdiv_of {i ts q m : Int} (z : ¬ts = 0) (e : i = ts * q + m) (h1 : 0 < ts → 0 ≤ m ∧ m < ts) (h2 : ts < 0 → ts < m ∧ m ≤ 0) : q = i.fdiv ts := by
  rcases Int.lt_or_gt_of_ne z with n | p
  · have := h2 n
    rw [← Int.neg_fdiv_neg, Int.fdiv_eq_ediv_of_nonneg _ (by omega)]
    exact ((Int.ediv_eq_iff_of_pos (by omega)).2 ⟨by rw [e, Int.mul_neg, Int.mul_comm]; omega, by rw [e, Int.mul_neg, Int.mul_comm]; omega⟩).symm
  · have := h1 p
    rw [Int.fdiv_eq_ediv_of_nonneg _ (by omega)]
    exact ((Int.ediv_eq_iff_of_pos p).2 ⟨by rw [e, Int.mul_comm]; omega, by rw [e, Int.mul_comm]; omega⟩).symm
theorem sumBy_iff {c ts w y} : ∀ n i il s, SumBy c ts y n i il s ↔ y = sumBy c ts n i il w s
  | 0, _, _, _ => Iff.rfl
  | n + 1, i, il, s => by
    unfold SumBy sumBy; rw [ite_run]
    refine if_iff2 (fun _ => Iff.rfl) fun z => ?_
    rw [ite_run]
    refine if_iff Iff.rfl ?_
    simp only [placeOf_iff, forall_eq]
    refine onSome_iff (fun x => ?_) Iff.rfl
    rw [← sumBy_iff n _ _ s]
    refine ⟨fun q => q (i.fdiv ts) (i.fmod ts) (Int.mul_fdiv_add_fmod i ts).symm (fun p => ⟨Int.fmod_nonneg_of_pos _ p, Int.fmod_lt_of_pos _ p⟩) (fun p => ?_), fun q a m e h1 h2 => by rw [fdiv_of z e h1 h2]; exact q⟩
    have := Int.neg_fmod_neg i ts
    have a := Int.fmod_nonneg_of_pos (-i) (show 0 < -ts by omega); have b := Int.fmod_lt_of_pos (-i) (show 0 < -ts by omega)
    omega
/-- The tab size: an int; what range() does not take is its TypeError. An object with an __index__ is not modelled. -/
def sizeOf (v : V) : M Int := onSome (numOf v) (fun i => return i) (if known v = true then raise (noIndex v) else raise badShape)
def SizeOf (v : V) (_ : World) (s : S) (y : R Int) : Prop := OnSome (numOf v) (fun i => y = (.ok i, s)) ((known v = true → y = (.error (noIndex v), s)) ∧ (¬known v = true → y = (.error badShape, s)))
theorem sizeOf_iff {v w s y} : SizeOf v w s y ↔ y = sizeOf v w s := onSome_iff (fun _ => Iff.rfl) (by rw [ite_run]; exact if_iff Iff.rfl Iff.rfl)
def level (tabsize : V) : M V := do
  let v ← ownA "self.norm" "Whitespace"
  onSome (normOf v) (fun p => do
    let ts ← sizeOf tabsize
    let il ← sumBy p.1 ts ((p.1.length : Int) - ts).toNat ts 0
    let t ← ownA "self.nt" "Whitespace"
    onSome (numOf t) (fun nt => return .int (p.2 + ts * (il + nt))) (raise badShape)) (raise badShape)
/-- `trailing + tabsize * (il + nt)`, where il is the sum of `i//tabsize * count[i]` for i from tabsize up to the length of count, which leaves out what is 0 for a tabsize above 0 -/
def LevelAt (tabsize : V) (w : World) (s : S) (y : R V) : Prop := Own s "self.norm" "Whitespace" y fun v => OnSome (normOf v) (fun p => Got (SizeOf tabsize w s) y fun ts s =>
  Got (fun z => SumBy p.1 ts z ((p.1.length : Int) - ts).toNat ts 0 s) y fun il s => Own s "self.nt" "Whitespace" y fun t => OnSome (numOf t) (fun nt => y = (.ok (.int (p.2 + ts * (il + nt))), s)) (y = (.error badShape, s))) (y = (.error badShape, s))
theorem level_iff {v w s y} : LevelAt v w s y ↔ y = level v w s := by
  unfold LevelAt level; rw [bind_run]
  refine own_iff fun _ => onSome_iff (fun p => ?_) Iff.rfl
  simp only [bind_run]
  exact got_iff (fun _ => sizeOf_iff) fun _ _ => got_iff (fun _ => sumBy_iff _ _ _ _) fun _ _ => own_iff fun _ => onSome_iff (fun _ => Iff.rfl) Iff.rfl
/-- `self.norm == other.norm`, as it is -/
def equal (other : V) : M V := do
  let a ← ownA "self.norm" "Whitespace"
  let b ← method ".norm" other []
  eqV a b
def EqualAt (other : V) (w : World) (s : S) (y : R V) : Prop := Own s "self.norm" "Whitespace" y fun a =>
  Got (Method ".norm" other [] [] w s) y fun b s =>
  EqV a b w s y
theorem equal_iff {other : V} {w s y} : EqualAt other w s y ↔ y = equal other w s := by
  unfold EqualAt equal
  tn

/-! ### not_equal_witness (:215-224), less (:239-250) and not_less_witness (:256-265) -/
/-- `max(self.longest_run_of_spaces(), other.longest_run_of_spaces()) + 1`: the second one only when it is more -/
def runs (other : V) : M V := do
  let a ← call "self.longest_run_of_spaces" []
  let b ← method "longest_run_of_spaces" other []
  let q ← cmpM .gt b a
  let m ← ifV q (return b) (return a)
  if (Dt.Ut.fltOf m).isSome = true then raise badShape else addM m (.int 1)
def Runs  (other : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "self.longest_run_of_spaces" [] s) y fun a s =>
  Got (Method "longest_run_of_spaces" other [] [] w s) y fun b s =>
  Got (CmpAt .gt b a w s) y fun q s =>
  Got (fun z => IfV q w s z (fun s => z = (.ok b, s)) fun s => z = (.ok a, s)) y fun m s =>
  ((Dt.Ut.fltOf m).isSome = true → y = (.error badShape, s)) ∧ (¬((Dt.Ut.fltOf m).isSome = true) → AddAt m (.int 1) w s y)
theorem runs_iff {other : V} {w s y} : Runs  other w s y ↔ y = runs other w s := by
  unfold Runs  runs
  tn

/-- `for ts in l: if self.indent_level(ts) REL other.indent_level(ts): a.append((ts, self.indent_level(ts), other.indent_level(ts)))`: the four calls each time -/
def gather (rel : V → V → M V) (other : V) : List Int → List V → M V
  | [], a => return V.list a
  | t :: l, a => do
    let x ← call "self.indent_level" [.int t]
    let y ← method "indent_level" other [.int t]
    let b ← rel x y
    ifV b (do
      let x ← call "self.indent_level" [.int t]
      let y ← method "indent_level" other [.int t]
      gather rel other l (a ++ [Dt.tupleV [.int t, x, y]])) (gather rel other l a)
def Gather (Rel : V → V → S → R V → Prop) (other : V) (w : World) (y : R V) : List Int → List V → S → Prop
  | [], a, s => y = (.ok (V.list a), s)
  | t :: l, a, s => On (w.ask "self.indent_level" [.int t] s) y fun i s => Got (Method "indent_level" other [.int t] [] w s) y fun j s => Got (Rel i j s) y fun b s => IfV b w s y
      (fun s => On (w.ask "self.indent_level" [.int t] s) y fun i s => Got (Method "indent_level" other [.int t] [] w s) y fun j s => Gather Rel other w y l (a ++ [Dt.tupleV [.int t, i, j]]) s) fun s => Gather Rel other w y l a s
theorem gather_iff {Rel : V → V → S → R V → Prop} {rel other w y} (h : ∀ a b s z, Rel a b s z ↔ z = rel a b w s) : ∀ l a s, Gather Rel other w y l a s ↔ y = gather rel other l a w s
  | [], _, _ => Iff.rfl
  | t :: l, a, s => by
    unfold Gather gather; simp only [bind_run]
    refine on_iff fun _ _ => got_iff (fun _ => method_iff) fun _ _ => got_iff (h _ _ _) fun _ _ => ifV_iff (fun _ => ?_) fun _ => gather_iff h l _ _
    simp only [bind_run]; exact on_iff fun _ _ => got_iff (fun _ => method_iff) fun _ _ => gather_iff h l _ _
/-- The numbers a, a + 1, ... up to b, with b itself -/
def upto (a b : Int) : List Int := (List.range (b + 1 - a).toNat).map fun (i : Nat) => a + (i : Int)
/-- For each tab size from 1 to one more than the longest run of blanks of the two: the size and the two levels, asked again, where the first level is `!=` the second; a new list. -/
def notEqualW (other : V) : M V := do let m ← runs other; let n ← addM m (.int 1); let n ← toIndex n; gather neV other (upto 1 (n - 1)) []
def NotEqualWAt (other : V) (w : World) (s : S) (y : R V) : Prop := Got (Runs other w s) y fun m s => Got (AddAt m (.int 1) w s) y fun n s => Got (ToIndex n w s) y fun n s =>
  Gather (fun a b s z => Sc.NeV a b w s z) other w y ((List.range (n - 1).toNat).map fun (i : Nat) => 1 + (i : Int)) [] s
theorem notEqualW_iff {o w s y} : NotEqualWAt o w s y ↔ y = notEqualW o w s := by
  unfold notEqualW; simp only [bind_run]
  refine got_iff (fun _ => runs_iff) fun _ _ => got_iff (fun _ => add_iff) fun _ _ => got_iff (fun _ => toIndex_iff) fun n _ => ?_
  refine (gather_iff (Rel := fun a b s z => Sc.NeV a b w s z) (fun _ _ _ _ => neV_iff) _ _ _).trans ?_
  unfold upto; rw [show n - 1 + 1 - 1 = n - 1 by omega]
/-- For each tab size from 1 to one more than the longest run of blanks of the two: the size and the two levels, asked again, where the first level is `>=` the second; a new list. -/
def notLessW (other : V) : M V := do let m ← runs other; let n ← addM m (.int 1); let n ← toIndex n; gather (cmpM .ge) other (upto 1 (n - 1)) []
def NotLessWAt (other : V) (w : World) (s : S) (y : R V) : Prop := Got (Runs other w s) y fun m s => Got (AddAt m (.int 1) w s) y fun n s => Got (ToIndex n w s) y fun n s =>
  Gather (fun a b s z => CmpAt .ge a b w s z) other w y ((List.range (n - 1).toNat).map fun (i : Nat) => 1 + (i : Int)) [] s
theorem notLessW_iff {o w s y} : NotLessWAt o w s y ↔ y = notLessW o w s := by
  unfold notLessW; simp only [bind_run]
  refine got_iff (fun _ => runs_iff) fun _ _ => got_iff (fun _ => add_iff) fun _ _ => got_iff (fun _ => toIndex_iff) fun n _ => ?_
  refine (gather_iff (Rel := fun a b s z => CmpAt .ge a b w s z) (fun _ _ _ _ => cmp_iff) _ _ _).trans ?_
  unfold upto; rw [show n - 1 + 1 - 1 = n - 1 by omega]
/-- `for ts in l: if self.indent_level(ts) >= other.indent_level(ts): return False` and `return True` -/
def allLess (other : V) : List Int → M V
  | [] => return .bool true
  | t :: l => do
    let x ← call "self.indent_level" [.int t]
    let y ← method "indent_level" other [.int t]
    let b ← cmpM .ge x y
    ifV b (return .bool false) (allLess other l)
def AllLess (other : V) (w : World) (y : R V) : List Int → S → Prop
  | [], s => y = (.ok (.bool true), s)
  | t :: l, s => On (w.ask "self.indent_level" [.int t] s) y fun i s => Got (Method "indent_level" other [.int t] [] w s) y fun j s => Got (CmpAt .ge i j w s) y fun b s => IfV b w s y (fun s => y = (.ok (.bool false), s)) fun s => AllLess other w y l s
theorem allLess_iff {o w y} : ∀ l s, AllLess o w y l s ↔ y = allLess o l w s
  | [], _ => Iff.rfl
  | t :: l, s => by unfold AllLess allLess; simp only [bind_run]; exact on_iff fun _ _ => got_iff (fun _ => method_iff) fun _ _ => got_iff (fun _ => cmp_iff) fun _ _ => ifV_iff (fun _ => Iff.rfl) fun _ => allLess_iff l _
def lessBy (other n : V) : M V := do let n ← addM n (.int 1); let n ← toIndex n; allLess other (upto 2 (n - 1))
def LessBy (other n : V) (w : World) (s : S) (y : R V) : Prop := Got (AddAt n (.int 1) w s) y fun n s => Got (ToIndex n w s) y fun n s => AllLess other w y ((List.range (n - 2).toNat).map fun (i : Nat) => 2 + (i : Int)) s
theorem lessBy_iff {o n w s y} : LessBy o n w s y ↔ y = lessBy o n w s := by
  unfold lessBy; simp only [bind_run]
  refine got_iff (fun _ => add_iff) fun _ _ => got_iff (fun _ => toIndex_iff) fun n _ => ?_
  rw [allLess_iff]; unfold upto; rw [show n - 1 + 1 - 2 = n - 2 by omega]
/-- False when self has as many blanks and tabs as the other or more. When no tab comes behind a blank in both: `self.nt <= other.nt`. Else the levels are compared for the tab sizes from 2 to one more than the longest run, up to the first that is not less. -/
def less (other : V) : M V := do
  let a ← ownA "self.n" "Whitespace"
  let b ← method ".n" other []
  let q ← cmpM .ge a b
  ifV q (return .bool false) (do let a ← ownA "self.is_simple" "Whitespace"; let e ← ifV a (method ".is_simple" other []) (return .bool false); ifV e (do let a ← ownA "self.nt" "Whitespace"; let b ← method ".nt" other []; cmpM .le a b) (do let m ← runs other; lessBy other m))
def LessAt (other : V) (w : World) (s : S) (y : R V) : Prop := Own s "self.n" "Whitespace" y fun a =>
  Got (Method ".n" other [] [] w s) y fun b s =>
  Got (CmpAt .ge a b w s) y fun q s =>
  IfV q w s y (fun s => y = (.ok (.bool false), s)) fun s => Own s "self.is_simple" "Whitespace" y fun a =>
  Got (fun z => IfV a w s z (fun s => Method ".is_simple" other [] [] w s z) fun s => z = (.ok (.bool false), s)) y fun e s =>
  IfV e w s y (fun s => Own s "self.nt" "Whitespace" y fun a =>
  Got (Method ".nt" other [] [] w s) y fun b s =>
  CmpAt .le a b w s y) fun s => Got (Runs other w s) y fun m s =>
  LessBy other m w s y
theorem less_iff {other : V} {w s y} : LessAt other w s y ↔ y = less other w s := by
  unfold LessAt less
  tn

/-! ### format_witnesses (:267-272) -/
/-- What the generator gives for one member: `str(tup[0])`; a StopIteration in it is a RuntimeError. -/
def first1 (x : V) : M T := if (rawOf x).isSome = true ∨ (pairsOf x).isSome = true then raise badShape else Im.inGen (do let v ← Sc.itemAt x (.int 0); if (Dt.Ut.fltOf v).isSome = true then raise badShape else strN v)
def First1 (x : V) (w : World) (s : S) (y : R T) : Prop := ((rawOf x).isSome = true ∨ (pairsOf x).isSome = true → y = (.error badShape, s)) ∧ (¬((rawOf x).isSome = true ∨ (pairsOf x).isSome = true) →
  Im.InGen (fun z => Got (Sc.ItemAt x (.int 0) w s) z fun v s => ((Dt.Ut.fltOf v).isSome = true → z = (.error badShape, s)) ∧ (¬(Dt.Ut.fltOf v).isSome = true → StrN v w s z fun t s => z = (.ok t, s))) y)
theorem strT_iff {v w s} {y : R T} : (StrN v w s y fun t s => y = (.ok t, s)) ↔ y = strN v w s := by
  refine (strN_iff (k := fun t s => (.ok t, s)) fun _ _ => Iff.rfl).trans (iff_of_eq (congrArg (y = ·) ?_)); rcases strN v w s with ⟨_ | _, _⟩ <;> rfl
theorem first1_iff {x w s y} : First1 x w s y ↔ y = first1 x w s := by
  unfold First1 first1 Im.InGen Im.inGen; rw [ite_run, try_run]
  refine if_iff Iff.rfl ?_
  exact tried_iff (fun _ => by rw [bind_run]; exact got_iff (fun _ => Sc.itemAt_iff) fun _ _ => by rw [ite_run]; exact if_iff Iff.rfl strT_iff) (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl
/-- An object is asked for its iterator first, then for its length, and then for its members. -/
def firsts (n : Nat) (v : V) : M (V × List T) := match seqOf v with
  | some l => do let k ← lenM v; let r ← overA (fun x a => do let t ← first1 x; return a ++ [t]) l []; return (k, r)
  | none => if known v = true then raise (noIter v) else do
    let it ← call "iter" [v]
    let k ← lenM v
    let r ← forNext it (fun x a => do let t ← first1 x; return a ++ [t]) n []
    return (k, r)
def OneMore (w : World) (x : V) (a : List T) (s : S) (z : R (List T)) : Prop := Got (First1 x w s) z fun t s => z = (.ok (a ++ [t]), s)
def Firsts (n : Nat) (v : V) (w : World) (s : S) (y : R (V × List T)) : Prop := OnSome (seqOf v)
  (fun l => Got (LenAt v w s) y fun k s => Got (OverA (OneMore w) · l [] s) y fun r s => y = (.ok (k, r), s))
  ((known v = true → y = (.error (noIter v), s)) ∧ (¬known v = true → On (w.ask "iter" [v] s) y fun it s => Got (LenAt v w s) y fun k s => Got (ForNext it (OneMore w) w n [] s) y fun r s => y = (.ok (k, r), s)))
theorem oneMore_iff {w x a s z} : OneMore w x a s z ↔ z = (do let t ← first1 x; return a ++ [t] : M (List T)) w s := by unfold OneMore; rw [bind_run]; exact got_iff (fun _ => first1_iff) fun _ _ => Iff.rfl
theorem firsts_iff {n v w s y} : Firsts n v w s y ↔ y = firsts n v w s := by
  refine (optR_iff (p := fun l => (do let k ← lenM v; let r ← overA (fun x a => do let t ← first1 x; return a ++ [t]) l []; return (k, r) : M (V × List T)) w s) (q := (if known v = true then raise (noIter v) else do let it ← call "iter" [v]; let k ← lenM v; let r ← forNext it (fun x a => do let t ← first1 x; return a ++ [t]) n []; return (k, r) : M (V × List T)) w s) (fun l => ?_) ?_).trans (iff_of_eq (congrArg (y = ·) ?_))
  · simp only [bind_run]; exact got_iff (fun _ => len_iff) fun _ _ => got_iff (fun _ => overA_iff (fun x a s z => oneMore_iff (w := w) (x := x) (a := a) (s := s) (z := z)) _ _ _) fun _ _ => Iff.rfl
  · rw [ite_run]; refine if_iff Iff.rfl ?_
    simp only [bind_run]; exact on_iff fun _ _ => got_iff (fun _ => len_iff) fun _ _ => got_iff (fun _ => forNext_iff (fun x a s z => oneMore_iff (w := w) (x := x) (a := a) (s := s) (z := z)) _ _ _ _) fun _ _ => Iff.rfl
  · unfold firsts; cases seqOf v <;> rfl
def joinC : List T → T | [] => [] | [a] => a | a :: l => a ++ (cs ", " ++ joinC l)
def witnesses (n : Nat) (v : V) : M V := do let r ← firsts n v; let b ← cmpM .gt r.1 (.int 1); ifV b (return .str (cs "at tab sizes " ++ joinC r.2)) (return .str (cs "at tab size " ++ joinC r.2))
/-- The first members of the tuples as texts with ', ' between two; the word is sizes when there is more than one. -/
def WitnessesAt (n : Nat) (v : V) (w : World) (s : S) (y : R V) : Prop := Got (Firsts n v w s) y fun r s => Got (CmpAt .gt r.1 (.int 1) w s) y fun b s => IfV b w s y (fun s => y = (.ok (.str (cs "at tab sizes " ++ joinC r.2)), s)) fun s => y = (.ok (.str (cs "at tab size " ++ joinC r.2)), s)
theorem witnesses_iff {n v w s y} : WitnessesAt n v w s y ↔ y = witnesses n v w s := by
  unfold witnesses; simp only [bind_run]; exact got_iff (fun _ => firsts_iff) fun _ _ => got_iff (fun _ => cmp_iff) fun _ _ => ifV_iff (fun _ => Iff.rfl) fun _ => Iff.rfl
theorem witnesses_settled (v : V) : Settled fun n => witnesses n v := settled fun n => by
  refine le_bind ?_ fun _ => le_refl _
  unfold firsts; cases seqOf v with
  | some _ => exact le_refl _
  | none => exact le_ite (le_refl _) (le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (forNext_le _ _) fun _ => le_refl _)
/-! ### process_tokens (:274-278) and _process_tokens (:280-332) -/
/-- An attribute that the TabError has -/
def ofTab (n : String) : M V := fun _ s => (.ok ((s.attrs (cs ("error." ++ n))).getD .none), s)
def OfTab (n : String) (_ : World) (s : S) (y : R V) : Prop := OnSome (s.attrs (cs ("error." ++ n))) (fun v => y = (.ok v, s)) (y = (.ok .none, s))
theorem ofTab_iff {n w s y} : OfTab n w s y ↔ y = ofTab n w s := by
  unfold OfTab ofTab; cases s.attrs (cs ("error." ++ n)) with
  | some v => exact ⟨fun q => q.1 v rfl, fun q => ⟨fun _ e => (by cases e; exact q), fun e => by cases e⟩⟩
  | none => exact ⟨fun q => q.2 rfl, fun q => ⟨fun _ e => (by cases e), fun _ => q⟩⟩
/-- None; a TabError of the tokenizer becomes a NannyNag with its lineno, msg and text. -/
def process (tokens : V) : M V := do
  tryX (do let _ ← call "_process_tokens" [tokens]; return .none) ["TabError"] (fun e => (do let a ← ofTab "lineno"; let b ← ofTab "msg"; let c ← ofTab "text"; nag a b c))
def ProcessAt (tokens : V) (w : World) (s : S) (y : R V) : Prop := Tried (fun x : R V => On (w.ask "_process_tokens" [tokens] s) x fun _ s =>
  x = (.ok .none, s)) ["TabError"] y (fun e s => Got (OfTab "lineno" w s) y fun a s =>
  Got (OfTab "msg" w s) y fun b s =>
  Got (OfTab "text" w s) y fun c s =>
  Nag a b c w s y) fun v s => y = (.ok v, s)
theorem process_iff {tokens : V} {w s y} : ProcessAt tokens w s y ↔ y = process tokens w s := by
  unfold ProcessAt process
  tn

/-- The stack of Whitespace and check_equal -/
abbrev Stack := List V × Bool
/-- `indents[-1]` -/
def lastOne (l : List V) : M V := do
  onSome l.getLast? (fun v => return v) (raise (rangeX "list"))
def LastOne  (l : List V) (w : World) (s : S) (y : R V) : Prop := OnSome l.getLast? (fun v => y = (.ok v, s)) (y = (.error (rangeX "list"), s))
theorem lastOne_iff {l : List V} {w s y} : LastOne  l w s y ↔ y = lastOne l w s := by
  unfold LastOne  lastOne
  tn

/-- `msg = what + format_witnesses(witness)` and `raise NannyNag(start[0], msg, line)` -/
def complain (what : String) (start w1 line : V) : M V := do
  let f ← call "format_witnesses" [w1]
  let m ← addM (st what) f
  let r ← Sc.itemAt start (.int 0)
  nag r m line
def Complain  (what : String) (start w1 line : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "format_witnesses" [w1] s) y fun f s =>
  Got (AddAt (st what) f w s) y fun m s =>
  Got (Sc.ItemAt start (.int 0) w s) y fun r s =>
  Nag r m line w s y
theorem complain_iff {what : String} {start w1 line : V} {w s y} : Complain  what start w1 line w s y ↔ y = complain what start w1 line w s := by
  unfold Complain  complain
  tn

/-- INDENT: the new indentation has to be more than the one on the top of the stack, and is put on it. -/
def indented (u : U) (a : Stack) : M (Stack) := do
  let g ← call "Whitespace" [u.n]
  let top ← lastOne a.1
  let b ← method "less" top [g]
  ifV b (return (a.1 ++ [g], false)) (do let top ← lastOne a.1; let x ← method "not_less_witness" top [g]; let _ ← complain "indent not greater e.g. " u.r x u.m; raise badShape)
def Indented  (u : U) (a : Stack) (w : World) (s : S) (y : R (Stack)) : Prop := On (w.ask "Whitespace" [u.n] s) y fun g s =>
  Got (LastOne a.1 w s) y fun top s =>
  Got (Method "less" top [g] [] w s) y fun b s =>
  IfV b w s y (fun s => y = (.ok (a.1 ++ [g], false), s)) fun s => Got (LastOne a.1 w s) y fun top s =>
  Got (Method "not_less_witness" top [g] [] w s) y fun x s =>
  Got (Complain "indent not greater e.g. " u.r x u.m w s) y fun _ s =>
  y = (.error badShape, s)
theorem indented_iff {u : U} {a : Stack} {w s y} : Indented  u a w s y ↔ y = indented u a w s := by
  unfold Indented  indented
  tn

/-- The first token of a statement: the line has to begin with the indentation on the top of the stack. -/
def firstReal (u : U) (a : Stack) : M (Stack) := do
  let g ← call "Whitespace" [u.m]
  let top ← lastOne a.1
  let b ← method "equal" top [g]
  ifV b (return (a.1, false)) (do let top ← lastOne a.1; let x ← method "not_equal_witness" top [g]; let _ ← complain "indent not equal e.g. " u.r x u.m; raise badShape)
def FirstReal  (u : U) (a : Stack) (w : World) (s : S) (y : R (Stack)) : Prop := On (w.ask "Whitespace" [u.m] s) y fun g s =>
  Got (LastOne a.1 w s) y fun top s =>
  Got (Method "equal" top [g] [] w s) y fun b s =>
  IfV b w s y (fun s => y = (.ok (a.1, false), s)) fun s => Got (LastOne a.1 w s) y fun top s =>
  Got (Method "not_equal_witness" top [g] [] w s) y fun x s =>
  Got (Complain "indent not equal e.g. " u.r x u.m w s) y fun _ s =>
  y = (.error badShape, s)
theorem firstReal_iff {u : U} {a : Stack} {w s y} : FirstReal  u a w s y ↔ y = firstReal u a w s := by
  unfold FirstReal  firstReal
  tn

/-- Any other token counts only behind a NEWLINE or a DEDENT, and when it is no comment and no blank line. -/
def otherToken (u : U) (a : Stack) : M (Stack) := do
  if a.2 = true then (do let c ← glob "tokenize.COMMENT"; let n ← glob "tokenize.NL"; let q ← Xs.inM u.s (Dt.tupleV [c, n]); ifV q (return a) (firstReal u a)) else return a
def OtherToken  (u : U) (a : Stack) (w : World) (s : S) (y : R (Stack)) : Prop := (a.2 = true → Glob s "tokenize.COMMENT" y fun c =>
  Glob s "tokenize.NL" y fun n =>
  Got (Xs.InAt u.s (Dt.tupleV [c, n]) w s) y fun q s =>
  IfV q w s y (fun s => y = (.ok a, s)) fun s => FirstReal u a w s y) ∧ (¬(a.2 = true) → y = (.ok a, s))
theorem otherToken_iff {u : U} {a : Stack} {w s y} : OtherToken  u a w s y ↔ y = otherToken u a w s := by
  unfold OtherToken  otherToken
  tn

/-- One token (type, token, start, end, line) -/
def tokenStep (x : V) (a : Stack) : M (Stack) := do
  let u ← fives x
  let c ← glob "tokenize.NEWLINE"
  let q ← eqV u.s c
  ifV q (return (a.1, true)) (do let c ← glob "tokenize.INDENT"; let q ← eqV u.s c; ifV q (indented u a) (do let c ← glob "tokenize.DEDENT"; let q ← eqV u.s c; ifV q (if a.1 = [] then raise (builtinX "IndexError" ["LookupError"] (cs "list assignment index out of range")) else return (a.1.dropLast, true)) (otherToken u a)))
def TokenStep  (x : V) (a : Stack) (w : World) (s : S) (y : R (Stack)) : Prop := Unpack5 x w s y fun u s =>
  Glob s "tokenize.NEWLINE" y fun c =>
  Got (EqV u.s c w s) y fun q s =>
  IfV q w s y (fun s => y = (.ok (a.1, true), s)) fun s => Glob s "tokenize.INDENT" y fun c =>
  Got (EqV u.s c w s) y fun q s =>
  IfV q w s y (fun s => Indented u a w s y) fun s => Glob s "tokenize.DEDENT" y fun c =>
  Got (EqV u.s c w s) y fun q s =>
  IfV q w s y (fun s => (a.1 = [] → y = (.error (builtinX "IndexError" ["LookupError"] (cs "list assignment index out of range")), s)) ∧ (¬(a.1 = []) → y = (.ok (a.1.dropLast, true), s))) fun s => OtherToken u a w s y
theorem tokenStep_iff {x : V} {a : Stack} {w s y} : TokenStep  x a w s y ↔ y = tokenStep x a w s := by
  unfold TokenStep  tokenStep
  tn

/-- The stack begins with the indentation of the empty text, and each token is looked at in its turn. -/
def processAll (n : Nat) (tokens : V) : M V := do
  let g ← call "Whitespace" [st ""]
  let _ ← forA tokens (fun x a => tokenStep x a) n (([g], false) : Stack)
  return .none
def ProcessAllAt (n : Nat) (tokens : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "Whitespace" [st ""] s) y fun g s =>
  Got (fun z => ForA tokens (fun x a s u'' => TokenStep x a w s u'') n (([g], false) : Stack) w s z) y fun _ s =>
  y = (.ok .none, s)
theorem processAll_iff {n : Nat} {tokens : V} {w s y} : ProcessAllAt n tokens w s y ↔ y = processAll n tokens w s := by
  unfold ProcessAllAt processAll
  tn

theorem processAll_settled (tokens : V) : Settled fun n => processAll n tokens := settled fun _ => le_bind (le_refl _) fun _ => le_bind (forA_le fun _ _ => le_refl _) fun _ => le_refl _
/-! ### __getattr__ (:335-341) -/
/-- '6' for __version__, after the warning of its removal in 3.20; any other name is an AttributeError. -/
def getattr (name : V) : M V := do
  let q ← eqT name "__version__"
  ifV q (do let _ ← call "import" [st "warnings"]; let _ ← call "_deprecated" [st "__version__"] [(cs "remove", Dt.tupleV [.int 3, .int 20])]; return st "6") (do let m ← glob "__name__"; let a ← reprV m; let b ← reprV name; raise (builtinX "AttributeError" [] (cs "module " ++ (a ++ (cs " has no attribute " ++ b)))))
def GetattrAt (name : V) (w : World) (s : S) (y : R V) : Prop := Got (EqT name "__version__" w s) y fun q s =>
  IfV q w s y (fun s => On (w.ask "import" [st "warnings"] s) y fun _ s =>
  On (w.ask "_deprecated" [st "__version__"] s [(cs "remove", Dt.tupleV [.int 3, .int 20])]) y fun _ s =>
  y = (.ok (st "6"), s)) fun s => Glob s "__name__" y fun m =>
  ReprV w y m s fun a s =>
  ReprV w y name s fun b s =>
  y = (.error (builtinX "AttributeError" [] (cs "module " ++ (a ++ (cs " has no attribute " ++ b)))), s)
theorem getattr_iff {name : V} {w s y} : GetattrAt name w s y ↔ y = getattr name w s := by
  unfold GetattrAt getattr
  tn

end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Tn
