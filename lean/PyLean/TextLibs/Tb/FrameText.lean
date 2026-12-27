import PyLean.TextLibs.Tb.Anchors
import PyLean.TextLibs.Tb.Syntax
import PyLean.TextLibs.Tb.Format
import PyLean.TextLibs.TextwrapFull

/-!
`StackSummary.format_frame_summary`, Lib/traceback.py:575-757: the lines for a frame, with carets under the instruction. Attributes are texts and ints, as `FrameSummary` stores them.
-/

namespace PyLean.TextLibs.Tb

open PyLean PyLean.CoreLibs.Cli PyLean.UnicodeObj

structure FrameV where
  filename : T
  name : T
  lineno : Int
  endLineno : Int
  colno : Option Int
  endColno : Option Int
  original : T
  /-- `_dedented_lines`, None without source -/
  dedented : Option T
  line : T
  /-- `sorted(locals.items())` with the texts of the values -/
  locals_ : List (T × T)
structure FTheme where
  filename : T
  lineNo : T
  reset : T
  frame : T
  highlight : T
  range : T
def dedent (t : T) : Py T := Textwrap.dedentM (.str t)
/-- What the carets of a line depend on: the lines, the width before the start and before the end of the instruction, and the anchors with widths for columns. -/
structure Geo where
  all : List T
  first : Int
  last : Int
  anchors : Option Anchors

/-- :692-710: the carets of the line `k`, which is `line`. -/
def caretRow (u : Uni) (g : Geo) (k : Int) (line : T) : List Nat :=
  let num : Int := if k = g.all.length - 1 then g.last else displayWidth u line none
  let spaces : Int := line.length - (line.dropWhile isSpace).length
  (List.range num.toNat).map fun (col : Nat) => if (col : Int) < spaces ∨ (k = 0 ∧ (col : Int) < g.first) then 32
    else match g.anchors with
      | some a => if (k > a.leftLine ∨ (k = a.leftLine ∧ (col : Int) ≥ a.leftCol)) ∧ (k < a.rightLine ∨ (k = a.rightLine ∧ (col : Int) < a.rightCol)) then 94 else 126
      | none => 94
def insertU (x : Int) : List Int → List Int
  | [] => [x]
  | y :: r => if x < y then x :: y :: r else if x = y then y :: r else y :: insertU x r
/-- `sorted(significant_lines)`, :650, 676-685 -/
def sigLines (n : Int) (a : Option Anchors) : List Int :=
  (([0, n - 1] ++ (match a with
    | some a => [a.leftLine - 1, a.leftLine, a.leftLine + 1, a.rightLine - 1, a.rightLine, a.rightLine + 1]
    | none => [])).filter fun k => k ≠ -1 ∧ k ≠ n).foldr insertU []
/-- `itertools.groupby` by the second part -/
def runs : List (T × T) → List (List (T × T))
  | [] => []
  | p :: r => match runs r with
    | (q :: g) :: gs => if p.2 = q.2 then (p :: q :: g) :: gs else [p] :: (q :: g) :: gs
    | gs => [p] :: gs
/-- :711-733: the line and the carets with colors -/
def colored (u : Uni) (th : FTheme) (line : T) (row : List Nat) : List T :=
  let parts := (runs (zipWidth u line (row.map fun c => [c]))).map fun g =>
    let key := (g.head?.map (·.2)).getD []
    let l := (g.map (·.1)).flatten
    let c := (g.map (·.2)).flatten
    if 94 ∈ key then (th.highlight ++ l ++ th.reset, th.highlight ++ c ++ th.reset) else if 126 ∈ key then (th.range ++ l ++ th.reset, th.range ++ c ++ th.reset) else (l, c)
  [(parts.map (·.1)).flatten, (parts.map (·.2)).flatten ++ [10]]
/-- `output_line(lineno)`, :687-735 -/
def outLine (u : Uni) (th : FTheme) (color shown : Bool) (row : Geo → Int → T → List Nat) (g : Geo) (k : Int) : Py (List T) := do
  let line ← getI g.all k
  if shown = false then return [line ++ [10]]
  else if color = true then return colored u th (line ++ [10]) (row g k line)
  else return [line ++ [10], row g k line ++ [10]]
/-- :738-748; `p` is the line before. -/
def outAll (one : Int → Py (List T)) : Option Int → List Int → Py (List T)
  | _, [] => return []
  | p, k :: r => do
    let gap ← match p with
      | none => pure []
      | some p => if k - p = 2 then one (k - 1) else if k - p > 2 then pure [cs "...<" ++ intT (k - p - 1) ++ cs " lines>...\n"] else pure []
    let l ← one k
    return gap ++ l ++ (← outAll one (some k) r)
/-- :612-751, the source with carets, for ways to choose the lines and to make a row of carets -/
def located (u : Uni) (parse : Parse) (th : FTheme) (color : Bool) (sig : Int → Option Anchors → List Int) (row : Geo → Int → T → List Nat) (f : FrameV) (ded : T) (colno endColno : Int) : Py T := do
  let orig := lines f.original
  let firstLine ← getI orig 0
  let lastLine ← getI orig (f.endLineno - f.lineno)
  let start ← byteOffset firstLine (some colno)
  let stop ← byteOffset lastLine (some endColno)
  let all := before (lines ded) (f.endLineno - f.lineno + 1)
  let head ← getI all 0
  let cut : Int := firstLine.length - head.length
  let start := max 0 ((start : Int) - cut)
  let stop := max 0 ((stop : Int) - cut)
  let dpStart := displayWidth u head (some start)
  let final ← getI all (-1)
  let dpStop := displayWidth u final (some stop)
  let seg := join all
  let seg := (before seg (seg.length - ((final.length : Int) - stop))).drop start.toNat
  let anchors := match extractAnchors parse seg with | .ok a => a | .error _ => none
  let shown ← shouldShow parse start stop all anchors
  let anchors ← match anchors with
    | none => pure none
    | some a => do
      let l := displayWidth u (← getI all a.leftLine) (some (a.leftCol + if a.leftLine = 0 then start else 0))
      let r := displayWidth u (← getI all a.rightLine) (some (a.rightCol + if a.rightLine = 0 then start else 0))
      pure (some { a with leftCol := l, rightCol := r })
  let out ← outAll (outLine u th color shown row ⟨all, dpStart, dpStop, anchors⟩) none (sig all.length anchors)
  let d ← dedent out.flatten
  return ((lines_ d).map (cs "    " ++ ·)).flatten
where lines_ (t : T) : List T := StrSearch.strSplitlines t true
/-- :603-751 -/
def source (u : Uni) (parse : Parse) (th : FTheme) (color : Bool) (sig : Int → Option Anchors → List Int) (row : Geo → Int → T → List Nat) (f : FrameV) : Py T := match f.dedented with
  | none => .ok []
  | some d => if d.all isSpace = true then .ok [] else match f.colno, f.endColno with
    | some a, some b => located u parse th color sig row f d a b
    | _, _ => (Textwrap.indentM f.line (cs "    ") none).map (· ++ [10])
/-- `format_frame_summary(frame_summary, colorize=...)`, :575-757 -/
def frameWith (u : Uni) (parse : Parse) (th : FTheme) (color : Bool) (sig : Int → Option Anchors → List Int) (row : Geo → Int → T → List Nat) (f : FrameV) : Py T := do
  let file := if (cs "<stdin-").isPrefixOf f.filename = true ∧ f.filename.getLast? = some 62 then cs "<stdin>" else f.filename
  let head := cs "  File " ++ th.filename ++ cs "\"" ++ file ++ cs "\"" ++ th.reset ++ cs ", line " ++ th.lineNo ++ intT f.lineno ++ th.reset ++ cs ", in " ++ th.frame ++ f.name ++ th.reset ++ [10]
  let s ← source u parse th color sig row f
  return head ++ s ++ (f.locals_.map fun p => cs "    " ++ p.1 ++ cs " = " ++ p.2 ++ [10]).flatten
def frameText (u : Uni) (parse : Parse) (th : FTheme) (color : Bool) (f : FrameV) : Py T := frameWith u parse th color sigLines (caretRow u) f

/-! ### The statement -/

/-- `(k, c)` stands before `(k', c')` in reading order, or is the same. -/
def Upto (k c k' c' : Int) : Prop := k < k' ∨ k = k' ∧ c ≤ c'
/-- A row of carets: as many as the line is wide, in the last line as the text before the end is; a space under the indent, and in the first line before the start; else `^`,
but with anchors only from the left one on, up to and without the right one, and `~` outside them. -/
def IsRow (u : Uni) (g : Geo) (k : Int) (line : T) (row : List Nat) : Prop :=
  row.length = (if k = g.all.length - 1 then g.last else displayWidth u line none).toNat ∧ ∀ (col c : Nat), row[col]? = some c →
    let blank := col < (line.takeWhile isSpace).length ∨ (k = 0 ∧ (col : Int) < g.first)
    let strong := ∀ a, g.anchors = some a → Upto a.leftLine a.leftCol k col ∧ ¬Upto a.rightLine a.rightCol k col
    (blank → c = 32) ∧ (¬blank → strong → c = 94) ∧ (¬blank → ¬strong → c = 126)
/-- The lines that are written: in their order, the first, the last, and those of the anchors with their neighbours; none outside the source by one. -/
def IsSig (n : Int) (a : Option Anchors) (l : List Int) : Prop :=
  l.Pairwise (· < ·) ∧ ∀ k, k ∈ l ↔ (k = 0 ∨ k = n - 1 ∨ ∃ x, a = some x ∧ ((x.leftLine - 1 ≤ k ∧ k ≤ x.leftLine + 1) ∨ (x.rightLine - 1 ≤ k ∧ k ≤ x.rightLine + 1))) ∧ k ≠ -1 ∧ k ≠ n
def FrameSpec (u : Uni) (parse : Parse) (th : FTheme) (color : Bool) (f : FrameV) (r : Py T) : Prop :=
  ∃ sig row, (∀ n a, IsSig n a (sig n a)) ∧ (∀ g k line, IsRow u g k line (row g k line)) ∧ r = frameWith u parse th color sig row f

theorem insertU_mem (x k : Int) : ∀ l, k ∈ insertU x l ↔ k = x ∨ k ∈ l
  | [] => by simp [insertU]
  | y :: r => by
    unfold insertU; split
    · simp
    · split
      · rename_i h; subst h; simp
      · simp only [List.mem_cons, insertU_mem x k r]; grind
theorem insertU_sorted (x : Int) : ∀ l : List Int, l.Pairwise (· < ·) → (insertU x l).Pairwise (· < ·)
  | [], _ => by simp [insertU]
  | y :: r, h => by
    have h1 := List.pairwise_cons.1 h
    unfold insertU; split
    · exact List.pairwise_cons.2 ⟨fun z hz => by rcases List.mem_cons.1 hz with rfl | hz; · assumption
                                                 · have := h1.1 z hz; omega, h⟩
    · split
      · exact h
      · refine List.pairwise_cons.2 ⟨fun z hz => ?_, insertU_sorted x r h1.2⟩
        rcases (insertU_mem x z r).1 hz with rfl | hz
        · omega
        · exact h1.1 z hz
theorem fold_mem (k : Int) : ∀ l : List Int, k ∈ l.foldr insertU [] ↔ k ∈ l
  | [] => by simp
  | x :: r => by simp only [List.foldr_cons, insertU_mem, fold_mem k r, List.mem_cons]
theorem fold_sorted : ∀ l : List Int, (l.foldr insertU []).Pairwise (· < ·)
  | [] => .nil
  | x :: r => insertU_sorted x _ (fold_sorted r)
theorem sig_ok (n : Int) (a : Option Anchors) : IsSig n a (sigLines n a) := by
  refine ⟨fold_sorted _, fun k => ?_⟩
  unfold sigLines
  rw [fold_mem]
  cases a with
  | none => simp
  | some a => simp; grind
theorem sorted_eq : ∀ {l l' : List Int}, l.Pairwise (· < ·) → l'.Pairwise (· < ·) → (∀ k, k ∈ l ↔ k ∈ l') → l = l'
  | [], [], _, _, _ => rfl
  | [], y :: _, _, _, h => absurd ((h y).2 (by simp)) (by simp)
  | x :: _, [], _, _, h => absurd ((h x).1 (by simp)) (by simp)
  | x :: r, y :: r', h1, h2, h => by
    have a1 := List.pairwise_cons.1 h1
    have a2 := List.pairwise_cons.1 h2
    have e : x = y := by
      rcases List.mem_cons.1 ((h x).1 (by simp)) with e | e
      · exact e
      · rcases List.mem_cons.1 ((h y).2 (by simp)) with e' | e'
        · exact e'.symm
        · have := a1.1 y e'; have := a2.1 x e; omega
    subst e
    refine congrArg _ (sorted_eq a1.2 a2.2 fun k => ⟨fun hk => ?_, fun hk => ?_⟩)
    · rcases List.mem_cons.1 ((h k).1 (by simp [hk])) with rfl | e
      · exact absurd (a1.1 k hk) (by omega)
      · exact e
    · rcases List.mem_cons.1 ((h k).2 (by simp [hk])) with rfl | e
      · exact absurd (a2.1 k hk) (by omega)
      · exact e
theorem trio {p q : Prop} {x y a b c : Nat} (h1 : (p → x = a) ∧ (¬p → q → x = b) ∧ (¬p → ¬q → x = c)) (h2 : (p → y = a) ∧ (¬p → q → y = b) ∧ (¬p → ¬q → y = c)) : x = y := by
  by_cases hp : p
  · exact (h1.1 hp).trans (h2.1 hp).symm
  · by_cases hq : q
    · exact (h1.2.1 hp hq).trans (h2.2.1 hp hq).symm
    · exact (h1.2.2 hp hq).trans (h2.2.2 hp hq).symm
theorem row_iff (u : Uni) (g : Geo) (k : Int) (line : T) (row : List Nat) : IsRow u g k line row ↔ row = caretRow u g k line := by
  have hs : ((line.length : Int) - (line.dropWhile isSpace).length) = (line.takeWhile isSpace).length := by
    have := congrArg List.length (List.takeWhile_append_dropWhile (p := isSpace) (l := line))
    simp only [List.length_append] at this; omega
  have hl : (caretRow u g k line).length = (if k = g.all.length - 1 then g.last else displayWidth u line none).toNat := by simp [caretRow]
  have hv : ∀ (col : Nat) c, (caretRow u g k line)[col]? = some c →
      let blank := col < (line.takeWhile isSpace).length ∨ (k = 0 ∧ (col : Int) < g.first)
      let strong := ∀ a, g.anchors = some a → Upto a.leftLine a.leftCol k col ∧ ¬Upto a.rightLine a.rightCol k col
      (blank → c = 32) ∧ (¬blank → strong → c = 94) ∧ (¬blank → ¬strong → c = 126) := by
    intro col c h
    unfold caretRow at h
    simp only [List.getElem?_map, Option.map_eq_some_iff, hs] at h
    obtain ⟨c', h1, h2⟩ := h
    have : c' = col := by rw [List.getElem?_range] at h1 <;> grind
    subst this
    unfold Upto
    cases ha : g.anchors with
    | none => simp only [ha] at h2; grind
    | some a => simp only [ha] at h2; grind
  constructor
  · rintro ⟨h1, h2⟩
    refine List.ext_getElem (h1.trans hl.symm) fun i a b => ?_
    have e1 := h2 i row[i] (List.getElem?_eq_getElem a)
    have e2 := hv i _ (List.getElem?_eq_getElem b)
    exact trio e1 e2
  · rintro rfl; exact ⟨hl, hv⟩
def FrameExact : Prop := ∀ u parse th color f r, FrameSpec u parse th color f r ↔ r = frameText u parse th color f
theorem frame_proven : FrameExact := by
  intro u parse th color f r
  constructor
  · rintro ⟨sig, row, h1, h2, rfl⟩
    have e1 : sig = sigLines := funext fun n => funext fun a => sorted_eq (h1 n a).1 (sig_ok n a).1 fun k => ((h1 n a).2 k).trans ((sig_ok n a).2 k).symm
    have e2 : row = caretRow u := funext fun g => funext fun k => funext fun l => (row_iff u g k l _).1 (h2 g k l)
    rw [e1, e2]; rfl
  · rintro rfl; exact ⟨sigLines, caretRow u, sig_ok, fun g k l => (row_iff u g k l _).2 rfl, rfl⟩

/-! ### Other functions -/

def pN : Parse := fun _ => .ok [.expr .other (sp 1 0 1 1)]
def uA : Uni := ⟨fun _ => false, fun _ => "Ll", fun c => if c = 28450 then "W" else "N", fun t => t.map ([·])⟩
def th0 : FTheme := ⟨[], [], [], [], [], []⟩
/-- `x + b`, of which the columns 0 to 5 are the instruction, with anchors at the sign -/
def fr (t : T) (a b : Nat) (n : Nat) : FrameV := ⟨cs "f", cs "g", 7, 7 + n, some a, some b, t, some t, t, []⟩
def pP : Parse := fun _ => .ok [.expr (.binop (sp 2 0 2 1) (sp 2 4 2 5)) (sp 2 0 2 5)]
/-- No carets; a caret for a character and not for a column; all lines; `^` everywhere; without the locals. -/
theorem frame_wrong : ¬(∀ u p th c f, FrameSpec u p th c f (frameText u (fun _ => .ok []) th c f)) ∧
    ¬(∀ u p th c f, FrameSpec u p th c f (frameText { u with width := fun _ => "N" } p th c f)) ∧
    ¬(∀ u p th c f, FrameSpec u p th c f (frameWith u p th c (fun n _ => (List.range n.toNat).map Int.ofNat) (caretRow u) f)) ∧
    ¬(∀ u p th c f, FrameSpec u p th c f (frameWith u p th c sigLines (fun g k l => (caretRow u g k l).map fun c => if c = 126 then 94 else c) f)) ∧
    ¬(∀ u p th c f, FrameSpec u p th c f (frameText u p th c { f with locals_ := [] })) := by
  have key : ∀ u p th c f r, r ≠ frameText u p th c f → ¬FrameSpec u p th c f r := fun u p th c f r hr h => hr ((frame_proven u p th c f r).1 h)
  exact ⟨fun h => key uA pP th0 false (fr (cs "x + b") 0 5 0) _ (by decide +kernel) (h _ _ _ _ _),
    fun h => key uA pN th0 false (fr (28450 :: cs " + b") 0 3 0) _ (by decide +kernel) (h _ _ _ _ _),
    fun h => key uA pN th0 false (fr (cs "a\nb\nc\nd") 0 1 3) _ (by decide +kernel) (h _ _ _ _ _),
    fun h => key uA pP th0 false (fr (cs "x + b") 0 5 0) _ (by decide +kernel) (h _ _ _ _ _),
    fun h => key uA pN th0 false { fr [] 0 0 0 with locals_ := [(cs "a", cs "1")] } _ (by decide +kernel) (h _ _ _ _ _)⟩
end PyLean.TextLibs.Tb
