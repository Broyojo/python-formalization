import PyLean.TextLibs.Bd.StackLaw

/-! Wrong functions, which the laws for Lib/bdb.py exclude, and what is not true of the real one -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Bd

open PyLean PyLean.CoreLibs.Cli

/-! ### A state with breakpoints -/
theorem own_traced {w w' : W} {o} (O : Own w) (T : Traced w w' o) : Own w' := by obtain ⟨c, F, rfl, _⟩ := T; exact O.keep rfl rfl rfl rfl rfl rfl
theorem own_set {w : W} (O : Own w) (Ol : Older w) (f : T) (l : Int) (t : Bool) (c u : Option T) : Own (setBreak f l t c u w).2 ∧ Older (setBreak f l t c u w).2 := by
  obtain ⟨w1, N, h1, h2⟩ := setLaw_proven f l t c u w O Ol
  have ol1 : Older w1 := by obtain ⟨c, rfl, _⟩ := N; exact Ol
  by_cases h : 1 ≤ l ∧ (∃ x, (w.files (name w f))[l.toNat - 1]? = some x ∧ x ≠ [])
  · obtain ⟨w2, w3, S, T, e⟩ := h2 h
    rw [e]
    obtain ⟨d, b, e2, O2, _⟩ := S
    refine ⟨own_traced O2 T, ?_⟩
    obtain ⟨c, F, e3, _, H⟩ := T
    rw [e3]; intro x y hx
    have hx : (F x).back = some y := hx
    have hf : w2.fr = w1.fr := by rw [e2]
    by_cases hp : Up w2 w2.enter x ∧ Any w2 x
    · rw [(H x).1 hp] at hx; exact ol1 x y (by rw [← hf]; exact hx)
    · rw [(H x).2 hp] at hx; exact ol1 x y (by rw [← hf]; exact hx)
  · rw [h1 h]; exact ⟨N.own O, ol1⟩
def fA : T := cs "/a.py"
def fB : T := cs "/b.py"
def codeA : Code := ⟨fA, cs "f", 1, false, [1, 2, 3]⟩
/-- Two files; three frames, each called by the one before: 0 in b.py, 1 and 2 in a.py -/
def start : W := { files := fun f => if f = fA ∨ f = fB then [cs "x\n", cs " y \n", cs "z\n", cs "\n"] else [], fr := fun f => if f = 0 then { line := 1, code := ⟨fB, cs "m", 1, false, [1, 2]⟩ } else if f = 1 then { back := some 0, line := 2, code := codeA } else if f = 2 then { back := some 1, line := 2, code := codeA } else { line := 0, code := codeA }, bot := some 0, enter := some 2, on := some .dispatch }
theorem own_start : Own start := by
  have h0 : ∀ k, atKey start k = [] := fun _ => rfl
  refine ⟨⟨rfl, rfl, fun k i h => ?_, List.Pairwise.nil, fun _ => rfl⟩, List.Pairwise.nil, fun _ _ h => (by cases h), fun f l => ⟨fun h => (by cases h), fun h => absurd (h0 _) h⟩⟩
  match k with
  | 0 => cases h
  | k + 1 => cases h
theorem older_start : Older start := by
  intro f g h
  unfold start at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h; omega
    · split at h
      · cases h; omega
      · cases h
/-- a.py:1 twice (0 and 1), a.py:2 (2), b.py:1 (3), by numbers 1 to 4 -/
@[irreducible] def wA : W := (setBreak fB 1 false none none (setBreak fA 2 true none none (setBreak fA 1 false none none (setBreak fA 1 false none none start).2).2).2).2
theorem own_A : Own wA ∧ Older wA := by
  have a := own_set own_start older_start fA 1 false none none
  have b := own_set a.1 a.2 fA 1 false none none
  have c := own_set b.1 b.2 fA 2 true none none
  unfold wA; exact own_set c.1 c.2 fB 1 false none none
def isOk {α : Type} [DecidableEq α] (r : R α) (a : α) : Bool := match r.1 with | .ok b => decide (a = b) | .error _ => false
theorem isOk_ok {α : Type} [DecidableEq α] {r : R α} {a : α} {w} (h : r = (.ok a, w)) : isOk r a = true := by rw [h]; simp [isOk]
/-- What the lists say: the live breakpoints, those at each of the three places, the lines of both files -/
def view (w : W) : List Nat × List (Option Nat) × List (List Int) × List (Option (List Nat)) := (live w, w.bynum, [linesOf w fA, linesOf w fB], [dget (fA, 1) w.bplist, dget (fA, 2) w.bplist, dget (fB, 1) w.bplist])
def viewIs (r : R (Option T)) (x : List Nat × List (Option Nat) × List (List Int) × List (Option (List Nat))) : Bool := isOk r none && decide (view r.2 = x)
theorem list_of {w : W} (O : Own w) (k : Key) : dget k w.bplist = if (atKey w k) = [] then none else some (atKey w k) := O.cls.list k

def dictOf (bn : List (Option Nat)) (k : Key) : Option (List Nat) := let l := (bn.filterMap id).filter fun i => decide (keyOf wA i = k); if l = [] then none else some l
theorem view_of {w : W} (O : Own w) (hp : w.bp = wA.bp) {bn la lb} (hb : w.bynum = bn) (f1 : linesOf w fA = la) (f2 : linesOf w fB = lb) : view w = (bn.filterMap id, bn, [la, lb], [dictOf bn (fA, 1), dictOf bn (fA, 2), dictOf bn (fB, 1)]) := by
  have h : ∀ k, atKey w k = (bn.filterMap id).filter fun i => decide (keyOf wA i = k) := fun k => by unfold atKey live keyOf; rw [hb, hp]
  unfold view dictOf
  rw [f1, f2, list_of O, list_of O, list_of O, h, h, h]
  unfold live; rw [hb]
theorem viewIs_of {r : R (Option T)} {w : W} {x} (e : r = (.ok none, w)) (h : view w = x) : viewIs r x = true := by
  rw [e]; unfold viewIs isOk; simp [h]
theorem less_at {w w' : W} {f : T} {k : Int → Bool} (L : Less w w' f k) (g : T) : linesOf w' g = if g = f then (linesOf w f).filter k else linesOf w g := by
  unfold linesOf; rw [L g]
  by_cases h : g = f
  · rw [if_pos h, if_pos h]; dsimp only; unfold linesOf; split
    · next h => rw [h]; rfl
    · rfl
  · rw [if_neg h, if_neg h]
theorem nameA : name wA fA = fA := by decide +kernel

/-! ### clear_break, clear_bpbynumber, clear_all_file_breaks, clear_all_breaks -/
theorem clearT {p} (L : ClearLaw p) : viewIs (p fA 1 wA) ([2, 3], [none, none, none, some 2, some 3], [[2], [1]], [none, some [2], some [3]]) = true := by
  obtain ⟨w1, N, _, _, h⟩ := L fA 1 wA own_A.1
  obtain ⟨d, b, e, O, Le⟩ := h (by decide +kernel)
  obtain ⟨c, rfl, _⟩ := N
  rw [nameA] at e O Le
  refine viewIs_of e ((view_of O rfl (bn := kill (onAt wA (fA, 1)) wA.bynum) rfl (less_at Le fA) (less_at Le fB)).trans ?_)
  decide +kernel
theorem wrongClear {p : T → Int → W → R (Option T)} (h : viewIs (p fA 1 wA) ([2, 3], [none, none, none, some 2, some 3], [[2], [1]], [none, some [2], some [3]]) = false) : ¬ClearLaw p := fun L => by rw [clearT L] at h; cases h
/-- only the first breakpoint of the line goes -/
theorem clear_wrong1 : ¬ClearLaw fun f l w => match getBreaks f l w with | (.ok (i :: _), w) => bnd (deleteMe i w) fun _ w => bnd (prune (canonic f w).1 l w) fun _ w => (.ok none, w) | _ => clearBreak f l w := wrongClear (by decide +kernel)
/-- the line stays among the breaks -/
theorem clear_wrong2 : ¬ClearLaw fun f l w => match clearBreak f l w with | (r, x) => (r, { x with breaks := w.breaks }) := wrongClear (by decide +kernel)
/-- a line of any length is written into the text -/
theorem clear_wrong5 : ¬ClearLaw fun f l w => match clearBreak f l w with
    | (.error _, x) => (.ok (some (cs "There is no breakpoint at " ++ name w f ++ cs ":" ++ num l)), x) | r => r := fun L => by
  obtain ⟨w1, _, _, h, _⟩ := L fA (10 ^ 4300) wA own_A.1
  have h := h (by decide +kernel) (by decide +kernel)
  rw [if_pos (by decide +kernel)] at h
  try dsimp only at h
  split at h
  · cases h
  · next h1 => exact h1 _ _ h
/-- all lines of the file go -/
theorem clear_wrong3 : ¬ClearLaw fun f _ w => clearFile f w := wrongClear (by decide +kernel)
/-- the numbers move up -/
theorem clear_wrong4 : ¬ClearLaw fun f l w => match clearBreak f l w with | (r, x) => (r, { x with bynum := none :: (live x).map some }) := wrongClear (by decide +kernel)

theorem clearNumT {p} (L : ClearNumLaw p) : viewIs (p (.text (cs "2")) wA) ([0, 2, 3], [none, some 0, none, some 2, some 3], [[1, 2], [1]], [some [0], some [2], some [3]]) = true := by
  obtain ⟨r, R, h⟩ := L (.text (cs "2")) wA own_A.1
  have h2 : (Num.text (cs "2")).toInt = some 2 := by decide +kernel
  have hl : wA.bynum.length = 5 := by decide +kernel
  have hb : wA.bynum[2]? = some (some 1) := by decide +kernel
  have hr : r = .ok 1 := by
    generalize hq : Num.text (cs "2") = q at R h2
    cases R with
    | empty h => subst hq; exact absurd h (by decide)
    | nonum t h1 _ h3 => subst h1; rw [show (Num.text t).toInt = none from h3] at h2; cases h2
    | out n _ h1 h3 => rw [h2] at h1; cases h1; rw [hl] at h3; omega
    | gone n k _ h1 h3 h4 =>
      rw [h2] at h1; cases h1; rw [hl] at h3
      have : k = 2 := by omega
      subst this; rw [hb] at h4; cases h4
    | bp n k i _ h1 h3 h4 =>
      rw [h2] at h1; cases h1; rw [hl] at h3
      have : k = 2 := by omega
      subst this; rw [hb] at h4; cases h4; rfl
  subst hr
  obtain ⟨d, b, e, O, Le⟩ := h
  refine viewIs_of e ((view_of O rfl (bn := kill (fun j => j == 1) wA.bynum) rfl (less_at Le fA) (less_at Le fB)).trans ?_)
  decide +kernel
theorem wrongNum {p : Num → W → R (Option T)} (h : viewIs (p (.text (cs "2")) wA) ([0, 2, 3], [none, some 0, none, some 2, some 3], [[1, 2], [1]], [some [0], some [2], some [3]]) = false) : ¬ClearNumLaw p := fun L => by rw [clearNumT L] at h; cases h
/-- all breakpoints of the line go -/
theorem num_wrong1 : ¬ClearNumLaw fun a w => match getByNumber a w with | .ok i => clearBreak (w.bp i).file (w.bp i).line w | .error m => (.ok (some m), w) := wrongNum (by decide +kernel)
/-- numbers from 0 on -/
theorem num_wrong2 : ¬ClearNumLaw fun a w => clearByNumber (match a.toInt with | some n => .int (n + 1) | none => a) w := wrongNum (by decide +kernel)
/-- the line goes though another breakpoint is there -/
theorem num_wrong3 : ¬ClearNumLaw fun a w => match clearByNumber a w with | (r, x) => (r, { x with breaks := [(fA, [2]), (fB, [1])] }) := wrongNum (by decide +kernel)

theorem clearFileT {p} (L : ClearFileLaw p) : viewIs (p fA wA) ([3], [none, none, none, none, some 3], [[], [1]], [none, none, some [3]]) = true := by
  obtain ⟨w1, N, _, h⟩ := L fA wA own_A.1
  obtain ⟨d, b, e, O, Le⟩ := h (by decide +kernel)
  obtain ⟨c, rfl, _⟩ := N
  rw [nameA] at e O Le
  have l1 := Le fA; have l2 := Le fB
  refine viewIs_of e ((view_of O rfl (bn := kill (fun j => (wA.bp j).file == fA) wA.bynum) rfl (show (dget fA b).getD [] = [] by rw [l1]; rfl) (show (dget fB b).getD [] = linesOf wA fB by rw [l2, if_neg (by decide)]; rfl)).trans ?_)
  decide +kernel
theorem wrongFile {p : T → W → R (Option T)} (h : viewIs (p fA wA) ([3], [none, none, none, none, some 3], [[], [1]], [none, none, some [3]]) = false) : ¬ClearFileLaw p := fun L => by rw [clearFileT L] at h; cases h
theorem file_wrong1 : ¬ClearFileLaw fun _ w => clearAll w := wrongFile (by decide +kernel)
/-- the first line only -/
theorem file_wrong2 : ¬ClearFileLaw fun f w => clearBreak f ((linesOf w f).headD 0) w := wrongFile (by decide +kernel)
/-- the breakpoints stay in the lists of the class -/
theorem file_wrong3 : ¬ClearFileLaw fun f w => (.ok none, { w with breaks := ddel f w.breaks }) := wrongFile (by decide +kernel)
theorem clearAllT {p} (L : ClearAllLaw p) : viewIs (p wA) ([], [none, none, none, none, none], [[], []], [none, none, none]) = true := by
  rw [((L wA own_A.1).2 (by decide +kernel)).1]; decide +kernel
/-- the class starts anew, with number 1 -/
theorem all_wrong1 : ¬ClearAllLaw fun w => (.ok none, { clearBreakpoints w with breaks := [] }) := fun L => by have := clearAllT L; revert this; decide +kernel
theorem all_wrong2 : ¬ClearAllLaw fun w => (.ok none, { w with breaks := [] }) := fun L => by have := clearAllT L; revert this; decide +kernel
theorem all_wrong3 : ¬ClearAllLaw (clearFile fA) := fun L => by have := clearAllT L; revert this; decide +kernel

/-! ### set_break, the questions, a new Bdb -/
theorem name_congr {w w' : W} (h : w'.cache = w.cache) (g : w'.cwd = w.cwd) (f : T) : name w' f = name w f := by rw [name_eq, name_eq, h, g]
/-- The same breakpoints; no frame is traced yet -/
@[irreducible] def wS : W := { wA with fr := start.fr }
theorem own_S : Own wS ∧ Older wS := by unfold wS; exact ⟨own_A.1.keep rfl rfl rfl rfl rfl rfl, older_start⟩
theorem nameS : name wS fA = fA := by decide +kernel
def setT (r : R (Option T)) : Bool := isOk r none && decide (view r.2 = ([0, 1, 2, 3, 4], [none, some 0, some 1, some 2, some 3, some 4], [[1, 2, 3], [1]], [some [0, 1], some [2], some [3]])) && decide (r.2.bp 4 = { file := fA, line := 3, temp := true, cond := some (cs "c"), func := none, number := 5 }) &&
  (r.2.fr 1).trace && !(r.2.fr 3).trace && r.2.next == 6
theorem setT_ok {p} (L : SetLaw p) : setT (p fA 3 true (some (cs "c")) none wS) = true := by
  obtain ⟨w1, N, _, h⟩ := L fA 3 true (some (cs "c")) none wS own_S.1 own_S.2
  obtain ⟨w2, w3, S, T, e⟩ := h ⟨by decide, cs "z\n", by decide +kernel, by decide⟩
  rw [nameS] at S
  obtain ⟨d, b, e2, O, A, G⟩ := S
  obtain ⟨c, rfl, nm⟩ := N
  obtain ⟨c3, F, e3, nm3, H⟩ := T
  rw [e]
  have hen : w2.enter = some 2 := by rw [e2]; exact (show wS.enter = some 2 by decide +kernel)
  have hfr : w2.fr = wS.fr := by rw [e2]
  have b1 : (w2.fr 2).back = some 1 := by rw [hfr]; decide +kernel
  have u1 : Up w2 w2.enter 1 := by rw [hen]; exact .back _ _ (by rw [b1]; exact .here _)
  have l1 : linesOf w2 fA = [1, 2, 3] := by
    unfold linesOf; rw [e2]; dsimp only; rw [G fA, if_pos rfl]; exact (show (if (3 : Int) ∈ linesOf wS fA then linesOf wS fA else linesOf wS fA ++ [3]) = [1, 2, 3] by decide +kernel)
  have n1 : name w2 (w2.fr 1).code.file = fA := by
    rw [hfr, e2]
    refine (name_congr (w := { wS with cache := c }) ?_ ?_ _).trans ((nm _).trans ?_)
    · rfl
    · rfl
    · decide +kernel
  have an : Any w2 1 := ⟨1, by rw [n1, l1]; decide, by rw [hfr]; decide +kernel, by rw [hfr]; decide +kernel⟩
  have t1 : (F 1).trace = true := by rw [(H 1).1 ⟨u1, an⟩]
  have t3 : (F 3).trace = false := by
    have ol : Older w2 := by intro x y hx; rw [hfr] at hx; exact own_S.2 x y hx
    have up3 : ∀ {o g}, Up w2 o g → ∀ f, o = some f → g ≤ f := fun u f h => u.lt ol f h
    rw [(H 3).2 fun h => by have := up3 h.1 2 hen; omega, hfr]; decide +kernel
  have l2 : linesOf w2 fB = [1] := by
    unfold linesOf; rw [e2]; dsimp only; rw [G fB, if_neg (by decide)]; exact (show linesOf wS fB = [1] by decide +kernel)
  have by5 : w2.bynum = wS.bynum ++ [some wS.top] := by rw [e2]
  have a1 : atKey w2 (fA, 1) = [0, 1] := by rw [A, if_neg (by decide)]; exact (show atKey wS (fA, 1) = [0, 1] by decide +kernel)
  have a2 : atKey w2 (fA, 2) = [2] := by rw [A, if_neg (by decide)]; exact (show atKey wS (fA, 2) = [2] by decide +kernel)
  have a3 : atKey w2 (fB, 1) = [3] := by rw [A, if_neg (by decide)]; exact (show atKey wS (fB, 1) = [3] by decide +kernel)
  have v : view w2 = ([0, 1, 2, 3, 4], [none, some 0, some 1, some 2, some 3, some 4], [[1, 2, 3], [1]], [some [0, 1], some [2], some [3]]) := by
    unfold view; rw [l1, l2, list_of O, list_of O, list_of O, a1, a2, a3]; unfold live; rw [by5]; decide +kernel
  have v3 : view w3 = view w2 := by rw [e3]; rfl
  have b4 : w3.bp 4 = { file := fA, line := 3, temp := true, cond := some (cs "c"), func := none, number := 5 } := by
    rw [e3, e2]; exact (show updN wS.bp wS.top (fun _ => fresh wS fA 3 true (some (cs "c")) none) 4 = _ by decide +kernel)
  have nx : w3.next = 6 := by rw [e3, e2]; exact (show wS.next + 1 = 6 by decide +kernel)
  have tr : (w3.fr 1).trace = true ∧ (w3.fr 3).trace = false := by rw [e3]; exact ⟨t1, t3⟩
  unfold setT isOk
  simp [v3, v, b4, nx, tr.1, tr.2]
theorem wrongSet {p : T → Int → Bool → Option T → Option T → W → R (Option T)} (h : setT (p fA 3 true (some (cs "c")) none wS) = false) : ¬SetLaw p := fun L => by rw [setT_ok L] at h; cases h
/-- the frames that run already get no trace function -/
theorem set_wrong1 : ¬SetLaw fun f l t c u w => match setBreak f l t c u w with | (r, x) => (r, { x with fr := w.fr }) := wrongSet (by decide +kernel)
/-- the condition is lost -/
theorem set_wrong2 : ¬SetLaw fun f l t _ u w => setBreak f l t none u w := wrongSet (by decide +kernel)
/-- the first number that is free is taken -/
theorem set_wrong3 : ¬SetLaw fun f l t c u w => match setBreak f l t c u w with | (r, x) => (r, { x with next := w.next }) := wrongSet (by decide +kernel)
/-- 10^4300, which has 4301 digits -/
def huge : Int := 10 ^ 4300
theorem set_long {p} (L : SetLaw p) : ∃ w, p fA huge false none none start = (.error limitE, w) := by
  obtain ⟨w1, _, h, _⟩ := L fA huge false none none start own_start older_start
  refine ⟨w1, (h ?_).trans (by rw [if_pos (by decide +kernel)])⟩
  have : name start fA = fA := by decide +kernel
  rw [this]; rintro ⟨_, x, h, _⟩
  have := (List.getElem?_eq_some_iff.1 h).1
  revert this; decide +kernel
/-- a line of any length is written into the text -/
theorem set_wrong5 : ¬SetLaw fun f l t c u w => match setBreak f l t c u w with
    | (.error _, x) => (.ok (some (cs "Line " ++ name w f ++ cs ":" ++ num l ++ cs " does not exist")), x) | r => r := fun L => by
  obtain ⟨w, h⟩ := set_long L
  try dsimp only at h
  split at h
  · cases h
  · next h1 => exact h1 _ _ h
/-- the breaks do not learn of it -/
theorem set_wrong4 : ¬SetLaw fun f l t c u w => match setBreak f l t c u w with | (r, x) => (r, { x with breaks := w.breaks }) := wrongSet (by decide +kernel)
theorem getsT {g gs gf ga} (L : GetLaw g gs gf ga) : isOk (gs fA 1 wA) [0, 1] = true ∧ (g fA 3 wA).1 = false ∧ (gf fA wA).1 = [1, 2] := by
  obtain ⟨w1, N, _, h2, ⟨ls, h3, _, h4, _⟩, _⟩ := L fA 1 wA own_A.1
  obtain ⟨w3, _, ⟨b, h5, h6⟩, _⟩ := L fA 3 wA own_A.1
  refine ⟨isOk_ok (w := w1) (by rw [h2, show atKey wA (name wA fA, 1) = [0, 1] by decide +kernel]), ?_, by rw [h3]; dsimp only; rw [h4]; decide +kernel⟩
  rw [h5]; cases b with
  | false => rfl
  | true => exact absurd (by decide +kernel) (h6.1 rfl)
theorem get_wrong1 : ¬GetLaw (fun f _ w => getBreak f 1 w) getBreaks getFileBreaks getAllBreaks := fun L => by have := (getsT L).2.1; revert this; decide +kernel
theorem get_wrong2 : ¬GetLaw getBreak (fun f l w => match getBreaks f l w with | (.ok l, w) => (.ok (l.take 1), w) | r => r) getFileBreaks getAllBreaks := fun L => by have := (getsT L).1; revert this; decide +kernel
theorem get_wrong3 : ¬GetLaw getBreak getBreaks (fun f w => ((getFileBreaks f w).1.reverse, w)) getAllBreaks := fun L => by have := (getsT L).2.2; revert this; decide +kernel
theorem load_wrong1 : ¬LoadLaw id := fun L => by
  obtain ⟨b, e, O⟩ := L { wA with breaks := [] } ⟨own_A.1.cls.next, own_A.1.cls.zero, own_A.1.cls.num, own_A.1.cls.keys, own_A.1.cls.list⟩ rfl
  have : b = [] := (congrArg W.breaks e).symm
  subst this
  exact absurd ((O.mem fA 1).2 (by decide +kernel)) (by simp [dget])

/-! ### effective: the law leaves one function -/
theorem one_det {ev x b b1 b2 a1 a2} (h : One ev x b b1 a1) (g : One ev x b b2 a2) : b1 = b2 ∧ a1 = a2 := by
  have H : ∀ {c}, Holds ev b → b.cond = some c → c ≠ [] → ev c = .yes := fun h h1 h2 => by
    rcases h with h | h | ⟨c, h, _, h3⟩ <;> rw [h1] at h
    · cases h
    · cases h; exact absurd rfl h2
    · cases h; exact h3
  have X : ∀ {P : Prop}, (b.enabled = false ∨ ¬Here b x) → b.enabled = true → Here b x → P := fun h h1 h2 => by
    rcases h with h | h
    · rw [h1] at h; cases h
    · exact absurd h2 h
  cases h with
  | off h => cases g with | off _ => exact ⟨rfl, rfl⟩ | no _ h1 h2 => exact X h h1 h2 | ignored h1 h2 => exact X h h1 h2 | stop h1 h2 => exact X h h1 h2 | raises _ h1 h2 => exact X h h1 h2
  | no c h1 h2 h3 h4 h5 => cases g with
    | off h => exact X h h1 h2
    | no => exact ⟨rfl, rfl⟩
    | ignored _ _ q => rw [H q h3 h4] at h5; cases h5
    | stop _ _ q => rw [H q h3 h4] at h5; cases h5
    | raises c' _ _ q1 q2 q3 => rw [h3] at q1; cases q1; rw [h5] at q3; cases q3
  | ignored h1 h2 q i => cases g with
    | off h => exact X h h1 h2
    | no c _ _ h3 h4 h5 => rw [H q h3 h4] at h5; cases h5
    | ignored => exact ⟨rfl, rfl⟩
    | stop _ _ _ j => omega
    | raises c _ _ h3 h4 h5 => rw [H q h3 h4] at h5; cases h5
  | stop h1 h2 q i => cases g with
    | off h => exact X h h1 h2
    | no c _ _ h3 h4 h5 => rw [H q h3 h4] at h5; cases h5
    | ignored _ _ _ j => omega
    | stop => exact ⟨rfl, rfl⟩
    | raises c _ _ h3 h4 h5 => rw [H q h3 h4] at h5; cases h5
  | raises c h1 h2 h3 h4 h5 => cases g with
    | off h => exact X h h1 h2
    | no c' _ _ q1 q2 q3 => rw [h3] at q1; cases q1; rw [h5] at q3; cases q3
    | ignored _ _ q => rw [H q h3 h4] at h5; cases h5
    | stop _ _ q => rw [H q h3 h4] at h5; cases h5
    | raises => exact ⟨rfl, rfl⟩
theorem walk_det {ev x w l w1 a1} (h : Walk ev x w l w1 a1) : ∀ {w2 a2}, Walk ev x w l w2 a2 → w1 = w2 ∧ a1 = a2 := by
  induction h with
  | nil w => intro w2 a2 g; cases g; exact ⟨rfl, rfl⟩
  | stop w i r b a o =>
    intro w2 a2 g; cases g with
    | stop _ _ _ _ _ o2 => obtain ⟨rfl, h⟩ := one_det o o2; cases h; exact ⟨rfl, rfl⟩
    | next _ _ _ _ _ _ o2 => cases (one_det o o2).2
  | next w i r b w' a o _ ih =>
    intro w2 a2 g; cases g with
    | stop _ _ _ _ _ o2 => cases (one_det o o2).2
    | next _ _ _ _ _ _ o2 g => obtain ⟨rfl, _⟩ := one_det o o2; exact ih g
/-- A function with the law is `effective`. -/
theorem effective_only {p} (L : EffectiveLaw p) (ev f l x w) : p ev f l x w = effective ev f l x w := by
  cases h : dget (f, l) w.bplist with
  | none => rw [(L ev f l x w).1 h, (effectiveLaw_proven ev f l x w).1 h]
  | some bs =>
    obtain ⟨w1, a1, W1, e1⟩ := (L ev f l x w).2 bs h
    obtain ⟨w2, a2, W2, e2⟩ := (effectiveLaw_proven ev f l x w).2 bs h
    obtain ⟨rfl, rfl⟩ := walk_det W1 W2
    rw [e1, e2]
def evNo : T → Ans := fun c => if c = cs "1/0" then .raises else .no
/-- a.py:1 with a breakpoint that is ignored once, one whose condition raises, and a third one -/
def wE : W := { (setBreak fA 1 false none none (setBreak fA 1 true (some (cs "1/0")) none (setBreak fA 1 false none none start).2).2).2 with cwd := [] }.setBp 0 fun b => { b with ignore := 1 }
def x1 : Fr := { line := 1, code := codeA }
def effT (p : (T → Ans) → T → Int → Fr → W → R (Option (Nat × Bool))) : Bool := let r := p evNo fA 1 x1 wE
  isOk r (some (1, false)) && (r.2.bp 0).ignore == 0 && (r.2.bp 0).hits == 1 && (r.2.bp 1).hits == 1 && (r.2.bp 2).hits == 0
theorem wrongEff {p} (h : effT p = false) : ¬EffectiveLaw p := fun L => by
  unfold effT at h; rw [effective_only L] at h; revert h; decide +kernel
/-- each breakpoint of the line is counted, also behind the one that stops -/
theorem eff_wrong1 : ¬EffectiveLaw fun ev f l x w => match effective ev f l x w with | (r, y) => (r, y.setBp 2 fun b => { b with hits := b.hits + 1 }) := wrongEff (by decide +kernel)
/-- a condition that raises counts as false -/
theorem eff_wrong2 : ¬EffectiveLaw fun ev => effective fun c => if ev c = .raises then .no else ev c := wrongEff (by decide +kernel)
/-- a temporary breakpoint goes though its condition raised -/
theorem eff_wrong3 : ¬EffectiveLaw fun ev f l x w => match effective ev f l x w with | (.ok (some (i, _)), y) => (.ok (some (i, true)), y) | r => r := wrongEff (by decide +kernel)
/-- an ignored one is not counted as hit -/
theorem eff_wrong4 : ¬EffectiveLaw fun ev f l x w => match effective ev f l x w with | (r, y) => (r, y.setBp 0 fun b => { b with hits := 0 }) := wrongEff (by decide +kernel)
theorem check_wrong1 : ¬CheckLaw fun b x => (truthy b.func == false && b.line == x.line || b.func == some x.code.name, b) := fun L => by
  have := (L { file := fA, line := 1, func := some (cs "f"), number := 1 } x1).1 (.inr ⟨_, rfl, by decide, rfl, .inl rfl⟩)
  revert this; decide +kernel
/-- by function: at each line of it -/
theorem check_wrong2 : ¬CheckLaw fun b x => if b.func = some x.code.name then (true, seen b x) else checkfuncname b x := fun L => by
  have := (L { file := fA, line := 1, func := some (cs "f"), first := some 2, number := 1 } x1).2 (by rintro (⟨h | h, _⟩ | ⟨_, _, _, _, h | h | h⟩) <;> revert h <;> decide)
  revert this; decide +kernel
/-- by function: at the line of its def -/
theorem check_wrong3 : ¬CheckLaw fun b x => (b.line == x.line, b) := fun L => by
  have := (L { file := fA, line := 1, func := some (cs "g"), number := 1 } x1).2 (by rintro (⟨h | h, _⟩ | ⟨n, h, _, h2, _⟩); cases h; cases h; cases h; revert h2; decide)
  revert this; decide +kernel
end PyLean.TextLibs.Bd
