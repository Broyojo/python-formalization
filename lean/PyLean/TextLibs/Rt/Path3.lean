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

/-! ### `absolute` and `expanduser` -/

def plainPart (x : T) : Bool := decide (x ≠ [] ∧ x ≠ [46])
/-- `sep` and `altsep` of the module `posixpath` -/
def attrP (n : String) (v : V) : Mv V := match v with
  | .name "posixpath" => (match n with | "sep" => pure (.str [47]) | "altsep" => pure .none | n => attrV n v)
  | v => attrV n v
/-- `posixpath.expanduser(t)` for a text without `/`: `home u` is the home directory of the user `u`, and for `[]` that of `HOME` or of the running user; none if it is not known. -/
def userDir (home : T → Option T) (t : T) : T := match t with
  | 126 :: u => match home u with | some h => (let b := (h.reverse.dropWhile (· == 47)).reverse; if b = [] then [47] else b) | none => t
  | t => t
/-- A step of the module `posixpath` and of `os`; `_from_parsed_string(t)` gives the path that is read from the text. -/
def absT2 (w : T) (home : T → Option T) (n : String) (a : List V) : Option (Mv V) := match n, a with
  | "_.is_absolute()", [x] => some (Pl.isAbsolute (u1 id) x)
  | "os.getcwd()", [] => some (pure (.str w))
  | "os.path.splitroot(_)", [.str t] => some (pure (match purT.Os.splitroot t with | (r, t) => .tup [.str [], .str r, .str t]))
  | "_._from_parsed_string(_)", [x, .str t] => some (pure (match purT.Os.splitroot t with | (r, t) => pathV x [] r ((cut 47 t).filter plainPart)))
  | "_._from_parsed_parts(_, _, _)", [p, d, r, t] => some (pure (.clo "path" [p, d, r, t]))
  | "os.path.expanduser(_)", [.str t] => some (pure (.str (userDir home t)))
  | _, _ => none
rtable absT2
abbrev Wa0 (w : T) (home : T → Option T) : World St V := vX (also (absT2 w home) (also (purT id) base)) cmps [] numV attrP
def parseT (w : T) (home : T → Option T) (n : String) (a : List V) : Option (Mv V) := match n, a with
  | "_._parse_path(_)", [c, t] => some (Pl.parsePath (Wa0 w home) (c, t))
  | _, _ => none
rtable parseT
/-- In a directory `w`, with these home directories; `_parse_path` is its mirrored body. -/
abbrev Wa (w : T) (home : T → Option T) : World St V := vX (also (parseT w home) (also (absT2 w home) (also (purT id) base))) cmps [] numV attrP
@[rrun] theorem attrP_sep (s : St) : attrP "sep" (.name "posixpath") s = (.ok (.str [47]), s) := rfl
@[rrun] theorem attrP_alt (s : St) : attrP "altsep" (.name "posixpath") s = (.ok .none, s) := rfl
@[rrun] theorem attrP_obj (n : String) (k : Nat) (s : St) : attrP n (.obj k) s = match s.heap k n with | some v => (.ok v, s) | none => (.error (bad "AttributeError" (cs n)), s) := rfl

/-- Behind the slashes `R` the text goes on with these pieces, and `R` is all of the root: nothing, one slash (or three and more, of which the others are empty pieces), or exactly two. -/
def Rooted (R first : T) (l : List T) : Prop := (R = [] ∧ (first ≠ [] ∨ l = [])) ∨ (R = [47] ∧ (first ≠ [] ∨ l = [] ∨ ∃ x l', l = [] :: x :: l')) ∨ (R = [47, 47] ∧ (first ≠ [] ∨ l = []))
theorem root_run {R first : T} {l : List T} (h : 47 ∉ first) (hr : Rooted R first l) : purT.Os.splitroot (R ++ glued 47 first l) = (R, glued 47 first l) := by
  rcases hr with ⟨rfl, hr⟩ | ⟨rfl, hr⟩ | ⟨rfl, hr⟩
  · rcases first with _ | ⟨c, t⟩
    · rcases hr with hr | rfl
      · exact absurd rfl hr
      · rfl
    · simp at h; simp only [glued, List.cons_append, List.nil_append]; rw [purT.Os.splitroot.eq_def]; split
      all_goals first | (simp_all; done) | (rename_i h2 h3; exact absurd h3.symm (h2 _)) | (rename_i h2 h3; injection h3 with _ h3; exact absurd h3.symm (h2 _)) | (rename_i h2 h3 h4; simp at h4; subst h4; exact absurd rfl (h3 _))
  · rcases first with _ | ⟨c, t⟩
    · rcases hr with hr | rfl | ⟨x, l', rfl⟩
      · exact absurd rfl hr
      · rfl
      · simp [glued, purT.Os.splitroot]
    · simp at h; simp only [glued, List.cons_append, List.nil_append]; rw [purT.Os.splitroot.eq_def]; split
      all_goals first | (simp_all; done) | (rename_i h2 h3; exact absurd h3.symm (h2 _)) | (rename_i h2 h3; injection h3 with _ h3; exact absurd h3.symm (h2 _)) | (rename_i h2 h3 h4; simp at h4; subst h4; exact absurd rfl (h3 _)) | (rename_i h2; exact absurd rfl (h2 _))
  · rcases first with _ | ⟨c, t⟩
    · rcases hr with hr | rfl
      · exact absurd rfl hr
      · rfl
    · simp at h; simp only [glued, List.cons_append, List.nil_append]; rw [purT.Os.splitroot.eq_def]; split
      all_goals first | (simp_all; done) | (rename_i h2 h3; exact absurd h3.symm (h2 _)) | (rename_i h2 h3; injection h3 with _ h3; exact absurd h3.symm (h2 _)) | (rename_i h2 h3 h4; simp at h4; subst h4; exact absurd rfl (h3 _))
/-- The names of a path with a slash between two -/
def joined : List T → T | [] => [] | n :: l => glued 47 n l
/-- `path.absolute()` in the directory `w`, which os.getcwd gives as a root of one or two slashes and names with a slash between two. A path whose text begins with `/` is given back itself. For any other one it is a path with the root of `w` and the names of `w`, and behind them the parts of the path, as they are: a part `..` stays. Nothing changes. -/
def AbsoluteLaw (f : T → V → Mv V) : Prop := ∀ (s : St) (k : Nat) (raw : List T) (r : T) (tail : List T) (R : T) (names : List T), s.heap k "parser" = some (.name "posixpath") → s.heap k "_raw_paths" = some (.lst (raw.map .str)) →
  s.heap k "drive" = some (.str []) → s.heap k "root" = some (.str r) → s.heap k "_tail" = some (.lst (tail.map .str)) → (r ≠ [] ↔ ∃ x ∈ raw, x.head? = some 47) → (R = [47] ∨ R = [47, 47]) → (∀ x ∈ names, x ≠ [] ∧ x ≠ [46] ∧ 47 ∉ x) →
  f (R ++ joined names) (.obj k) s = (.ok (if r ≠ [] then .obj k else pathV (.obj k) [] R (names ++ tail)), s)
def AbsoluteReal : Prop := ∀ home, AbsoluteLaw fun w => Pl.absolute (Wa w home)
theorem plain_names {names : List T} (h : ∀ x ∈ names, x ≠ [] ∧ x ≠ [46] ∧ 47 ∉ x) : (cut 47 (joined names)).filter plainPart = names ∧ (names ≠ [] → cut 47 (joined names) = names) := by
  cases names with
  | nil => simp [joined, cut, plainPart]
  | cons n l =>
    have := cut_glued 47 l n (h n (by simp)).2.2 fun x hx => (h x (by simp [hx])).2.2
    refine ⟨?_, fun _ => this⟩
    rw [joined, this, List.filter_eq_self]; intro x hx; simp only [plainPart, decide_eq_true_eq]; exact ⟨(h x hx).1, (h x hx).2.1⟩
theorem absoluteReal_proven : AbsoluteReal := by
  intro home s k raw r tail R names h1 h2 h3 h4 h5 hr hR hn
  have ab := absolute_run id s k raw h1 h2
  have rt : purT.Os.splitroot (R ++ joined names) = (R, joined names) := by
    cases names with
    | nil => rcases hR with rfl | rfl <;> rfl
    | cons n l => exact root_run (hn n (by simp)).2.2 (by rcases hR with rfl | rfl; exact .inr (.inl ⟨rfl, .inl (hn n (by simp)).1⟩); exact .inr (.inr ⟨rfl, .inl (hn n (by simp)).1⟩))
  have ⟨p1, p2⟩ := plain_names hn
  unfold Pl.absolute
  by_cases c : r = []
  · have hx : ¬∃ x ∈ raw, x.head? = some 47 := fun h => hr.2 h c
    subst c
    run [ab, hx, decide_false, h4, h3, h5, List.isEmpty_nil, rt, ne_eq, not_true_eq_false, h1, if_false]
    cases tail with
    | nil => run [List.map_nil, List.isEmpty_nil, rt, p1, List.append_nil]
    | cons t tail =>
      run [List.map_cons, List.isEmpty_cons, rt]
      cases names with
      | nil => run [joined, List.isEmpty_nil, List.nil_append]; rfl
      | cons n l =>
        have e : (joined (n :: l)).isEmpty = false := by have := (hn n (by simp)).1; cases n <;> simp_all [joined, glued]
        run [e, p2 (by simp), h1, h5, List.map_cons]; simp [pathV]
  · have hx : ∃ x ∈ raw, x.head? = some 47 := hr.1 c
    run [ab, hx, decide_true, ne_eq, c, not_false_eq_true]

theorem segments_wa (w : T) (home : T → Option T) (s : St) (first : T) (l : List T) (h1 : 47 ∉ first) (h2 : ∀ x ∈ l, 47 ∉ x) :
    Pl.segments (Wa0 w home) (.str (glued 47 first l)) (.str [47]) s = (.ok (((first :: l).filter plainPart).map .str), s) := by
  unfold Pl.segments; run [cut_glued 47 l first h1 h2]
  rw [each_map (G := fun x => if x ≠ [] ∧ x ≠ [46] then [V.str x] else []) (fun b t s => by
    run []
    cases t with
    | nil => simp
    | cons c t => by_cases h : c :: t = [46] <;> simp [h])]
  congr 2; rw [List.nil_append]
  generalize first :: l = m
  induction m with
  | nil => rfl
  | cons x m ih => rw [List.flatMap_cons, ih, List.filter_cons]; by_cases h : x ≠ [] ∧ x ≠ [46] <;> simp [h, plainPart]
/-- `_parse_path` for a text with these pieces -/
theorem parse_run (w : T) (home : T → Option T) (s : St) (k : Nat) (hk : s.heap k "parser" = some (.name "posixpath")) {R first : T} {l : List T} (h1 : 47 ∉ first) (h2 : ∀ x ∈ l, 47 ∉ x) (hr : Rooted R first l) (hn : R ++ glued 47 first l ≠ []) :
    Pl.parsePath (Wa0 w home) (.obj k, .str (R ++ glued 47 first l)) s = (.ok (.tup [.str [], .str R, .lst (((first :: l).filter plainPart).map .str)]), s) := by
  have e : (R ++ glued 47 first l).isEmpty = false := by simpa using hn
  have sr := root_run h1 hr
  have seg := segments_wa w home s first l h1 h2
  have un : Pl.uncRoot (Wa0 w home) (.str []) (.str R) (.str [47]) s = (.ok (.str R), s) := by
    unfold Pl.uncRoot
    cases R with
    | nil => run [List.isEmpty_nil, show ([47] : T).isPrefixOf [] = false from rfl]
    | cons c R => run [List.isEmpty_cons]
  unfold Pl.parsePath
  run [e, hk, sr, un, seg]
theorem last_piece : ∀ (l : List T) (first y : T), (first :: l).getLast? = some y → ∃ q, glued 47 first l = q ++ y
  | [], first, y, h => ⟨[], by simp at h; simp [glued, h]⟩
  | x :: l, first, y, h => by
    obtain ⟨q, e⟩ := last_piece l x y (by simpa using h)
    exact ⟨first ++ 47 :: q, by simp only [glued, List.flatMap_cons, List.append_assoc, List.cons_append] at e ⊢; rw [e]⟩
theorem strip_slashes (x : T) (n : Nat) (h : x.getLast? ≠ some 47) : ((x ++ List.replicate n 47).reverse.dropWhile (· == 47)).reverse = x := by
  have : ∀ n, (List.replicate n 47 ++ x.reverse).dropWhile (· == 47) = x.reverse := by
    intro n; induction n with
    | zero =>
      rw [← List.head?_reverse] at h
      rcases hx : x.reverse with _ | ⟨c, t⟩
      · rfl
      · rw [hx] at h; simp at h; simp [h]
    | succ n ih => rw [List.replicate_succ, List.cons_append, List.dropWhile_cons, if_pos (by rfl), ih]
  rw [List.reverse_append, List.reverse_replicate, this, List.reverse_reverse]
/-- `path.expanduser()`, where `home u` is the home directory of the user `u`, and `home []` that of `HOME` or of the running user. A path that begins with `/` or whose first part does not begin with `~` is given back itself. For the first part `~u`: if the directory is not known, or its text begins with `~`, it is a RuntimeError. Else it is the path of the directory, with its root and its parts (without empty ones and `.`), and behind them the other parts of the path; a directory of slashes only, or an empty one, counts as `/`. Slashes at the end of the directory make no difference. Nothing changes. -/
def UserLaw (f : (T → Option T) → V → Mv V) : Prop := ∀ (home : T → Option T) (s : St) (k : Nat) (r : T) (tail : List T), s.heap k "parser" = some (.name "posixpath") → s.heap k "drive" = some (.str []) → s.heap k "root" = some (.str r) → s.heap k "_tail" = some (.lst (tail.map .str)) →
  (r ≠ [] ∨ (∀ x ∈ tail.head?, x.head? ≠ some 126) → f home (.obj k) s = (.ok (.obj k), s)) ∧
  ∀ u rest, r = [] → tail = (126 :: u) :: rest →
    (home u = none ∨ (∃ t, home u = some (126 :: t)) → f home (.obj k) s = (.error (bad "RuntimeError" (cs "Could not determine home directory.")), s)) ∧
    (∀ n, home u = some (List.replicate n 47) → f home (.obj k) s = (.ok (pathV (.obj k) [] [47] rest), s)) ∧
    ∀ R first l n, home u = some (R ++ glued 47 first l ++ List.replicate n 47) → 47 ∉ first → (∀ x ∈ l, 47 ∉ x) → Rooted R first l → (first :: l).getLast? ≠ some [] → (R ++ first).head? ≠ some 126 →
      f home (.obj k) s = (.ok (pathV (.obj k) [] R ((first :: l).filter plainPart ++ rest)), s)
def UserReal : Prop := ∀ w, UserLaw fun home => Pl.expanduser (Wa w home)
theorem user_run (w : T) (home : T → Option T) (s : St) (k : Nat) (u : T) (rest : List T) (h1 : s.heap k "drive" = some (.str [])) (h2 : s.heap k "root" = some (.str [])) (h3 : s.heap k "_tail" = some (.lst (((126 :: u) :: rest).map .str))) :
    Pl.hasHome (Wa w home) (.obj k) s = (.ok true, s) := by
  unfold Pl.hasHome; run [h1, h2, h3, List.isEmpty_nil, List.map_cons, List.isEmpty_cons]
  simp [bound, cs]
theorem userReal_proven : UserReal := by
  intro w home s k r tail h1 h2 h3 h4
  have big : ∀ (u : T) (rest : List T), ((List.map V.str ((126 :: u) :: rest)).drop (bound (List.map V.str ((126 :: u) :: rest)).length 1)) = rest.map .str := by
    intro u rest; rw [show bound (List.map V.str ((126 :: u) :: rest)).length 1 = 1 by unfold bound; simp]; rfl
  have one : ∀ (c : Nat) (t : T), (c :: t).take (bound (c :: t).length 1) = [c] := by intro c t; rw [show bound (c :: t).length 1 = 1 by unfold bound; simp]; rfl
  refine ⟨fun h => ?_, fun u rest hr ht => ?_⟩
  · have : Pl.hasHome (Wa w home) (.obj k) s = (.ok false, s) := by
      unfold Pl.hasHome
      cases r with
      | cons c r => run [h2, h3, List.isEmpty_nil, List.isEmpty_cons]
      | nil =>
        rcases h with h | h
        · exact absurd rfl h
        · cases tail with
          | nil => run [h2, h3, h4, List.isEmpty_nil, List.map_nil]
          | cons t tail =>
            have h := h t (by simp)
            run [h2, h3, h4, List.isEmpty_nil, List.map_cons, List.isEmpty_cons]
            cases t with
            | nil => rfl
            | cons c t => rw [one]; simp at h; simp [cs, h]
    unfold Pl.expanduser; run [this]
  · subst hr; subst ht
    have hh := user_run w home s k u rest h2 h3 h4
    have fin : ∀ (R first : T) (l : List T), userDir home (126 :: u) = R ++ glued 47 first l → 47 ∉ first → (∀ x ∈ l, 47 ∉ x) → Rooted R first l → (R ++ first).head? ≠ some 126 → R ++ glued 47 first l ≠ [] →
        Pl.expanduser (Wa w home) (.obj k) s = (.ok (pathV (.obj k) [] R ((first :: l).filter plainPart ++ rest)), s) := by
      intro R first l e p1 p2 p3 p4 p5
      have pr := parse_run w home s k h1 p1 p2 p3 p5
      have hd : (R ++ glued 47 first l).head? ≠ some 126 := by
        cases R with
        | cons a R => simpa using p4
        | nil => cases first with
          | cons a t' => simpa [glued] using p4
          | nil => cases l <;> simp [glued]
      have ne : (((R ++ glued 47 first l).take (bound (R ++ glued 47 first l).length 1)) == cs "~") = false := by
        revert hd; generalize R ++ glued 47 first l = x; intro hd
        cases x with
        | nil => rfl
        | cons c t => rw [one]; simp at hd; simp [cs, hd]
      unfold Pl.expanduser; run [hh, h4, List.map_cons, e, ne, pr]
      rw [← List.map_cons, big]; simp [pathV]
    have err : ∀ t, userDir home (126 :: u) = 126 :: t → Pl.expanduser (Wa w home) (.obj k) s = (.error (bad "RuntimeError" (cs "Could not determine home directory.")), s) := by
      intro t e
      unfold Pl.expanduser; run [hh, h4, List.map_cons, e, one, show ([126] == cs "~") = true from rfl]; rfl
    refine ⟨?_, fun n h => ?_, fun R first l n h p1 p2 p3 p4 p5 => ?_⟩
    · rintro (h | ⟨t, h⟩)
      · exact err u (by simp only [userDir, h])
      · have : ∃ t', userDir home (126 :: u) = 126 :: t' := by
          have hr : ((126 :: t).reverse.dropWhile (· == 47)).reverse = 126 :: ((t.reverse).dropWhile (· == 47)).reverse := by
            rw [List.reverse_cons, List.dropWhile_append]; split
            · rename_i hx; rw [List.isEmpty_iff.1 hx]; rfl
            · simp
          exact ⟨_, by simp only [userDir, h]; rw [hr]; rfl⟩
        obtain ⟨t', e⟩ := this; exact err t' e
    · have := fin [47] [] [] (by
        have := strip_slashes [] n (by simp)
        simp only [userDir, h]; rw [List.nil_append] at this; rw [this]; rfl) (by simp) (by simp) (.inr (.inl ⟨rfl, .inr (.inl rfl)⟩)) (by simp) (by simp)
      exact this
    · obtain ⟨y, hy⟩ : ∃ y, (first :: l).getLast? = some y := ⟨_, List.getLast?_cons⟩
      have hy0 : y ≠ [] := fun e => p4 (by rw [hy, e])
      have hy1 : 47 ∉ y := by have := List.mem_of_getLast? hy; rcases List.mem_cons.1 this with rfl | m; exact p1; exact p2 y m
      obtain ⟨q, hq⟩ := last_piece l first y hy
      have hl : (R ++ glued 47 first l).getLast? ≠ some 47 := by
        rw [hq, ← List.append_assoc, List.getLast?_append]
        rcases hz : y.getLast? with _ | z
        · simp at hz; exact absurd hz hy0
        · simp; rintro rfl; exact hy1 (List.mem_of_getLast? hz)
      have hne : R ++ glued 47 first l ≠ [] := by rw [hq]; simp [hy0]
      exact fin R first l (by simp only [userDir, h]; rw [strip_slashes _ n hl, if_neg hne]) p1 p2 p3 p5 hne
end PyLean.TextLibs.Rt
