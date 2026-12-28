import PyLean.TextLibs.Rt.Path2
import PyLean.TextLibs.Rt.Loop
import PyLean.TextLibs.Pl.Outer

/-! `Path.parents[i]`, `Path.absolute` and `Path.expanduser` of Lib/pathlib/__init__.py on actual values, on POSIX -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxRecDepth 100000
namespace PyLean.TextLibs.Rt

open PyLean PyLean.TextLibs.Sh PyLean.TextLibs.Op
open PyLean.CoreLibs.Cli (raise tryX cs bind_run pure_run raise_run)

/-- A path of the class of `self` with this drive, root and tail -/
def pathV (self : V) (drv root : T) (tail : List T) : V := .clo "path" [self, .str drv, .str root, .lst (tail.map .str)]

/-! ### `parents[i]` -/

/-- The numbers `a`, `a + c`, `a + 2c` and so on before `b` -/
def rangeL (a b c : Int) : List Int := (List.range (if 0 < c then (if a < b then (b - a - 1) / c + 1 else 0) else (if b < a then (a - b - 1) / (-c) + 1 else 0)).toNat).map fun k : Nat => a + k * c
/-- A bound of a slice for a length `n`, as `slice.indices` gives it: `lo` for the least and `hi` for the greatest value, `d` for None -/
def clip (n lo hi d : Int) : V → Int
  | .int i => let i := if i < 0 then i + n else i; if i < lo then lo else if hi < i then hi else i
  | _ => d
/-- `slice(a, b, c).indices(n)` for ints and None -/
def stepOf : V → Int | .int c => c | _ => 1
def indicesM (a b c : V) (n : Int) : Mv V :=
  if stepOf c = 0 then raise (bad "ValueError" (cs "slice step cannot be zero")) else
  if 0 < stepOf c then pure (.tup [.int (clip n 0 n 0 a), .int (clip n 0 n n b), .int (stepOf c)]) else pure (.tup [.int (clip n (-1) (n - 1) (n - 1) a), .int (clip n (-1) (n - 1) (-1) b), .int (stepOf c)])
def parT (n : String) (a : List V) : Option (Mv V) := match n, a with
  | "-_", [.int i] => some (pure (.int (-i)))
  | "_.indices(_)", [.clo "slice" [a, b, c], .int n] => some (indicesM a b c n)
  | "range(_, _, _)", [.int a, .int b, .int c] => some (pure (.lst ((rangeL a b c).map .int)))
  | "_._from_parsed_parts(_, _, _)", [p, d, r, t] => some (pure (.clo "path" [p, d, r, t]))
  | _, _ => none
def parQ (n : String) (a : List V) : Option Bool := match n, a with
  | "isinstance(_, slice)", [.clo "slice" _] => some true
  | "isinstance(_, slice)", [.int _] => some false
  | _, _ => none
rtable parT
rtable parQ
/-- `len(self)` is the mirrored `__len__`, and `self[i]` in the slice is this method again. -/
def parN (n : String) (a : List V) : Mv Int := match n, a with
  | "len(_)", [.obj k] => Pl.parentsLen W0 (.obj k)
  | n, a => numV n a
abbrev Pp1 : World St V := vX (also parT base) (alsoT parQ cmps) [] parN attrV
def parI (n : String) (a : List V) : Option (Mv V) := match n, a with
  | "_[_]", [.obj k, .int i] => some (Pl.parentsItem Pp1 (.obj k, .int i))
  | _, _ => none
rtable parI
abbrev Pp : World St V := vX (also parI (also parT base)) (alsoT parQ cmps) [] parN attrV
/-- `e` is the number from `lo` to `hi` that is the nearest to `i`, where a negative `i` is counted from the end `n`; for None it is `d`. -/
def Edge (n lo hi d : Int) (v : V) (e : Int) : Prop := (v = .none ∧ e = d) ∨ ∃ i j, v = .int i ∧ (0 ≤ i ∧ j = i ∨ i < 0 ∧ j = i + n) ∧ (j ≤ lo ∧ e = lo ∨ hi ≤ j ∧ e = hi ∨ lo ≤ j ∧ j ≤ hi ∧ e = j)
/-- `parents[idx]` for a path with these parts. Wherever the tail is cut into `x` and a `y` that is not empty, the path with the tail `x` is the parent number `len(y) - 1`, and also the one number `-(len(x) + 1)`. Any other int is an IndexError with this int. For a slice with the step `c` (1 for None) that begins at `e1` and ends before `e2`, both cut to what there is as the library reference says, it is the tuple of the parents number `e1`, `e1 + c`, `e1 + 2c` and so on; a step of 0 is a ValueError. Nothing changes. -/
def ParentsLaw (f : V × V → Mv V) : Prop := ∀ (s : St) (k : Nat) (p : V) (d r : T) (tail : List T), s.heap k "_path" = some p → s.heap k "_drv" = some (.str d) → s.heap k "_root" = some (.str r) → s.heap k "_tail" = some (.lst (tail.map .str)) →
  (∀ x y, tail = x ++ y → y ≠ [] → f (.obj k, .int (y.length - 1)) s = (.ok (pathV p d r x), s) ∧ f (.obj k, .int (-(x.length + 1))) s = (.ok (pathV p d r x), s)) ∧
  (∀ i : Int, tail.length ≤ i ∨ i < -tail.length → f (.obj k, .int i) s = (.error (.exc "IndexError" [.int i]), s)) ∧
  (∀ a b, f (.obj k, .clo "slice" [a, b, .int 0]) s = (.error (bad "ValueError" (cs "slice step cannot be zero")), s)) ∧
  ∀ a b sv (c e1 e2 : Int), c ≠ 0 → (sv = .int c ∨ sv = .none ∧ c = 1) → (0 < c → Edge tail.length 0 tail.length 0 a e1 ∧ Edge tail.length 0 tail.length tail.length b e2) → (c < 0 → Edge tail.length (-1) (tail.length - 1) (tail.length - 1) a e1 ∧ Edge tail.length (-1) (tail.length - 1) (-1) b e2) →
    ∃ l, f (.obj k, .clo "slice" [a, b, sv]) s = (.ok (.tup l), s) ∧ ∀ j : Nat, l[j]? = if (0 < c ∧ e1 + j * c < e2) ∨ (c < 0 ∧ e2 < e1 + j * c) then some (pathV p d r (tail.take (tail.length - 1 - (e1 + j * c)).toNat)) else none
def ParentsReal : Prop := ParentsLaw (Pl.parentsItem Pp)
theorem len_run {s : St} {k : Nat} {tail : List T} (h : s.heap k "_tail" = some (.lst (tail.map .str))) : parN "len(_)" [.obj k] s = (.ok (tail.length : Int), s) := by
  show Pl.parentsLen W0 (.obj k) s = _
  unfold Pl.parentsLen; run [h, List.length_map]
/-- An int, in either world -/
theorem parent_int {s : St} {k : Nat} {p : V} {d r : T} {tail : List T} (h1 : s.heap k "_path" = some p) (h2 : s.heap k "_drv" = some (.str d)) (h3 : s.heap k "_root" = some (.str r)) (h4 : s.heap k "_tail" = some (.lst (tail.map .str))) (i : Int) (W : World St V) (hW : W = Pp1 ∨ W = Pp) :
    Pl.parentsItem W (.obj k, .int i) s = if tail.length ≤ i ∨ i < -tail.length then (.error (.exc "IndexError" [.int i]), s) else (.ok (pathV p d r (tail.take (tail.length - 1 - if i < 0 then i + tail.length else i).toNat)), s) := by
  have hl := len_run h4
  have hb : ∀ j : Int, 0 ≤ j → j < tail.length → (List.map V.str tail).take (bound (List.map V.str tail).length (-j - 1)) = (tail.take (tail.length - 1 - j).toNat).map V.str := by
    intro j h1 h2; rw [List.map_take]; congr 1; unfold bound; rw [if_neg (by omega), List.length_map]; omega
  rcases hW with rfl | rfl <;> unfold Pl.parentsItem <;> run [hl, decide_eq_true_eq, ge_iff_le] <;>
  · by_cases c1 : (tail.length : Int) ≤ i
    · simp only [c1, decide_true, true_or, if_true]
    try run []
    · simp only [c1, decide_false, Bool.false_eq_true, if_false, false_or]
      by_cases c2 : i < -(tail.length : Int)
      · simp only [c2, decide_true, if_true]
      · simp only [c2, decide_false, Bool.false_eq_true, if_false]
        by_cases c3 : i < 0
        · simp only [c3, if_true]; run [hl, h1, h2, h3, h4]; rw [hb _ (by omega) (by omega)]; rfl
        · simp only [c3, if_false]; run [h1, h2, h3, h4]; rw [hb _ (by omega) (by omega)]; rfl
theorem edge_clip {n lo hi d : Int} {v : V} {e : Int} (h : lo ≤ hi) (h2 : Edge n lo hi d v e) : clip n lo hi d v = e := by
  rcases h2 with ⟨rfl, rfl⟩ | ⟨i, j, rfl, h3, h4⟩
  · rfl
  · unfold clip; dsimp only
    rcases h3 with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> repeat' split
    all_goals omega
/-- The number `j` of a range -/
theorem range_get (a b c : Int) (hc : c ≠ 0) (j : Nat) : (rangeL a b c)[j]? = if (0 < c ∧ a + j * c < b) ∨ (c < 0 ∧ b < a + j * c) then some (a + j * c) else none := by
  unfold rangeL
  rw [List.getElem?_map]
  have key : ∀ m c : Int, 0 < c → 0 < m → ((j : Int) < (m - 1) / c + 1 ↔ j * c < m) := by
    intro m c h1 h2
    have := Int.le_ediv_iff_mul_le (a := (j : Int)) (b := m - 1) h1
    constructor <;> intro h
    · have := this.1 (by omega); omega
    · have := this.2 (by omega); omega
  by_cases h : 0 < c
  · have hn : ¬c < 0 := by omega
    simp only [h, hn, if_true, true_and, false_and, or_false]
    by_cases h2 : a < b
    · have k := key (b - a) c h (by omega)
      have nn : 0 ≤ (b - a - 1) / c := Int.ediv_nonneg (by omega) (by omega)
      simp only [h2, if_true]
      by_cases h3 : a + j * c < b
      · rw [if_pos h3, List.getElem?_range (by have := k.2 (by omega); omega)]; rfl
      · rw [if_neg h3, List.getElem?_eq_none (by have := mt k.1 (by omega); rw [List.length_range]; omega)]; rfl
    · have : 0 ≤ (j : Int) * c := Int.mul_nonneg (by omega) (by omega)
      simp only [h2, if_false]; rw [if_neg (by omega)]; simp
  · have hn : c < 0 := by omega
    simp only [h, hn, if_false, true_and, false_and, false_or]
    by_cases h2 : b < a
    · have k := key (a - b) (-c) (by omega) (by omega)
      have nn : 0 ≤ (a - b - 1) / (-c) := Int.ediv_nonneg (by omega) (by omega)
      have e : (j : Int) * -c = -(j * c) := by rw [Int.mul_neg]
      simp only [h2, if_true]
      by_cases h3 : b < a + j * c
      · rw [if_pos h3, List.getElem?_range (by have := k.2 (by omega); omega)]; rfl
      · rw [if_neg h3, List.getElem?_eq_none (by have := mt k.1 (by omega); rw [List.length_range]; omega)]; rfl
    · have : 0 ≤ (j : Int) * -c := Int.mul_nonneg (by omega) (by omega)
      have e : (j : Int) * -c = -(j * c) := by rw [Int.mul_neg]
      simp only [h2, if_false]; rw [if_neg (by omega)]; simp
/-- Collecting with a pass that gives something for each item -/
theorem each_ok {β γ : Type} {body : List β → γ → Mv (List β)} {G : γ → β} {s : St} : ∀ (l : List γ) (b : List β), (∀ x ∈ l, ∀ b, body b x s = (.ok (b ++ [G x]), s)) → eachX body l b s = (.ok (b ++ l.map G), s)
  | [], b, _ => by simp [eachX]; rfl
  | x :: l, b, h => by rw [eachX, bind_run, h x (by simp)]; dsimp only; rw [each_ok l _ fun y m => h y (by simp [m])]; simp
theorem parentsReal_proven : ParentsReal := by
  intro s k p d r tail h1 h2 h3 h4
  have int := fun i => parent_int h1 h2 h3 h4 i Pp (.inr rfl)
  have hl := len_run h4
  refine ⟨fun x y e hy => ?_, fun i hi => by rw [int, if_pos hi], fun a b => ?_, ?_⟩
  · have n1 : tail.length = x.length + y.length := by rw [e, List.length_append]
    have n2 : 0 < y.length := List.length_pos_iff.2 hy
    have tk : tail.take x.length = x := by rw [e, List.take_left]
    constructor <;> rw [int, if_neg (by omega)]
    · rw [if_neg (by omega), show ((tail.length : Int) - 1 - (y.length - 1)).toNat = x.length by omega, tk]
    · rw [if_pos (by omega), show ((tail.length : Int) - 1 - (-(x.length + 1) + tail.length)).toNat = x.length by omega, tk]
  · unfold Pl.parentsItem; run [hl, indicesM, stepOf]
  · intro a b sv c e1 e2 hc hv up down
    have hi : indicesM a b sv tail.length s = (.ok (.tup [.int e1, .int e2, .int c]), s) := by
      have hs : stepOf sv = c := by rcases hv with rfl | ⟨rfl, rfl⟩ <;> rfl
      unfold indicesM; rw [hs, if_neg hc]
      by_cases h : 0 < c
      · obtain ⟨u1, u2⟩ := up h; rw [if_pos h, edge_clip (by omega) u1, edge_clip (by omega) u2]; rfl
      · obtain ⟨u1, u2⟩ := down (by omega); rw [if_neg h, edge_clip (by omega) u1, edge_clip (by omega) u2]; rfl
    have r1 : 0 < c → 0 ≤ e1 ∧ e2 ≤ tail.length := fun h => by
      obtain ⟨u1, u2⟩ := up h
      constructor
      · rcases u1 with ⟨_, rfl⟩ | ⟨i, j, _, _, h⟩ <;> omega
      · rcases u2 with ⟨_, rfl⟩ | ⟨i, j, _, _, h⟩ <;> omega
    have r2 : c < 0 → e1 ≤ tail.length - 1 ∧ -1 ≤ e2 := fun h => by
      obtain ⟨u1, u2⟩ := down h
      constructor
      · rcases u1 with ⟨_, rfl⟩ | ⟨i, j, _, _, h⟩ <;> omega
      · rcases u2 with ⟨_, rfl⟩ | ⟨i, j, _, _, h⟩ <;> omega
    let G : V → V := fun | .int i => pathV p d r (tail.take (tail.length - 1 - i).toNat) | _ => .none
    refine ⟨((rangeL e1 e2 c).map V.int).map G, ?_, fun j => ?_⟩
    · unfold Pl.parentsItem; run [hl, hi]
      rw [each_ok (G := G) _ _ (fun x hx b => by
        simp only [List.mem_map] at hx; obtain ⟨i, hx, rfl⟩ := hx
        obtain ⟨j, hj⟩ := List.getElem?_of_mem hx
        rw [range_get _ _ _ hc] at hj
        have hr : 0 ≤ i ∧ i < tail.length := by
          split at hj
          · rename_i h; simp at hj; subst hj
            rcases h with ⟨h, h2⟩ | ⟨h, h2⟩
            · have := r1 h; have := Int.mul_nonneg (a := (j : Int)) (b := c) (by omega) (by omega); omega
            · have := r2 h; have := Int.mul_nonneg (a := (j : Int)) (b := -c) (by omega) (by omega); rw [Int.mul_neg] at this; omega
          · cases hj
        have := parent_int h1 h2 h3 h4 i Pp1 (.inl rfl)
        rw [if_neg (by omega), if_neg (by omega)] at this
        run [this]; rfl)]
      rfl
    · rw [List.getElem?_map, List.getElem?_map, range_get _ _ _ hc]; split <;> rfl
end PyLean.TextLibs.Rt
