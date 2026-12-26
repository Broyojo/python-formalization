import PyLean.TextLibs.DifflibSetup
import PyLean.TextLibs.DifflibPlain
import PyLean.TextLibs.DifflibHtml

/-!
The methods of `Differ`, `ndiff`, `restore` and `IS_LINE_JUNK` (`Lib/difflib.py:836-1065`, `:1324-1359`, `:2075-2105`) as
generators over lines that run code. A statement gives each `next()`; for each there is a theorem that no other function
satisfies it.

Limits: sequences are lists that nothing changes meanwhile; methods are not overridden, but `_fancy_replace` is a parameter of
`compare`, and its own body is in DifflibFancy.lean; `assert` runs (no `-O`); `__hash__` and `__eq__` of a line answer the same each
time and change nothing.
-/

namespace PyLean.TextLibs.Difflib

open PyLean
open PyLean.CoreLibs.Functools.Eff (EM raise lift bind_run pure_run raise_run ite_run)

/-- `n` calls of `next()` on a finished generator. -/
def over {σ β : Type} (n : Nat) (s : σ) : List (Py (Option β) × σ) := List.replicate n (.ok none, s)

section
variable {σ L β : Type}

theorem done_runs (s : σ) : ∀ n, (.done : Prog σ β).runs n s = over n s
  | 0 => rfl
  | n + 1 => by simp only [Prog.runs, Prog.next, done_runs s n]; rfl

theorem fail_runs (e : PyExc) (s : σ) (n : Nat) : (.fail e : Prog σ β).runs (n + 1) s = (.error e, s) :: over n s := by
  simp only [Prog.runs, Prog.next, done_runs]

theorem act_runs {γ : Type} (m : EM σ γ) (k : γ → Prog σ β) (s : σ) (n : Nat) : (Prog.act m k).runs (n + 1) s =
    match m s with
    | (.ok x, s') => (k x).runs (n + 1) s'
    | (.error e, s') => (.error e, s') :: over n s' := by
  simp only [Prog.runs, Prog.act, Prog.next]
  rcases h : m s with ⟨r, s'⟩
  cases r with
  | ok x => rfl
  | error e => simp only [Prog.next, done_runs]

/-! ### `_dump` -/

/-- `_dump`, `:877-880`. `str` is `str(x[i])`, which `'%s'` runs. -/
def dumpM (str : L → EM σ Str) (tag : Str) (x : List L) (lo hi : Nat) : Prog σ Str :=
  Prog.each (List.range' lo (hi - lo)) fun i => match x[i]? with
    | none => .fail (.indexError "list index out of range")
    | some l => .act (str l) fun t => .yield (tag ++ [32] ++ t) .done

/-- `f` is `_dump`: nothing for an empty range; else the line at `lo` first, with `IndexError` past the end and the exception of
its `str()` coming out, and then `_dump` from `lo + 1`. -/
def DumpIs (f : ∀ {σ L : Type}, (L → EM σ Str) → Str → List L → Nat → Nat → Prog σ Str) : Prop :=
  ∀ (σ L : Type) (str : L → EM σ Str) (tag : Str) (x : List L) (lo hi n : Nat) (s : σ),
    (hi ≤ lo → (f str tag x lo hi).runs n s = over n s) ∧
    (lo < hi → (f str tag x lo hi).runs (n + 1) s = match x[lo]? with
      | none => (.error (.indexError "list index out of range"), s) :: over n s
      | some l => match str l s with
        | (.ok t, s') => (.ok (some (tag ++ 32 :: t)), s') :: (f str tag x (lo + 1) hi).runs n s'
        | (.error e, s') => (.error e, s') :: over n s')

def DumpBody : Prop := DumpIs dumpM
theorem dumpBody_proven : DumpBody := by
  intro σ L str tag x lo hi n s
  constructor
  · intro h
    have : hi - lo = 0 := by omega
    simp only [dumpM, this]
    exact done_runs s n
  · intro h
    obtain ⟨d, hd⟩ : ∃ d, hi - lo = d + 1 := ⟨hi - lo - 1, by omega⟩
    have hd' : hi - (lo + 1) = d := by omega
    simp only [dumpM, hd, hd', List.range'_succ, each_cons]
    cases hx : x[lo]? with
    | none => exact fail_runs _ s n
    | some l =>
      dsimp only
      rw [Prog.act_append, act_runs]
      rcases str l s with ⟨r, s'⟩
      cases r with
      | error e => rfl
      | ok t => simp only [Prog.yield_append, Prog.done_append, Prog.runs, Prog.next, List.append_assoc, List.singleton_append]

theorem dump_unique {f : ∀ {σ L : Type}, (L → EM σ Str) → Str → List L → Nat → Nat → Prog σ Str} (h : DumpIs f)
    (str : L → EM σ Str) (tag : Str) (x : List L) (hi : Nat) : ∀ (n lo : Nat) (s : σ),
    (f str tag x lo hi).runs n s = (dumpM str tag x lo hi).runs n s := by
  intro n
  induction n with
  | zero => intro lo s; rfl
  | succ n ih =>
    intro lo s
    by_cases hl : lo < hi
    · rw [(h σ L str tag x lo hi n s).2 hl, (dumpBody_proven σ L str tag x lo hi n s).2 hl]
      cases x[lo]? with
      | none => rfl
      | some l =>
        dsimp only
        rcases str l s with ⟨r, s'⟩
        cases r with
        | error e => rfl
        | ok t => simp only [ih]
    · rw [(h σ L str tag x lo hi _ s).1 (by omega), (dumpBody_proven σ L str tag x lo hi _ s).1 (by omega)]

/-! ### `_plain_replace` and `_fancy_helper` -/

/-- `_plain_replace`, `:882-894`. -/
def plainM (str : L → EM σ Str) (a : List L) (alo ahi : Nat) (b : List L) (blo bhi : Nat) : Prog σ Str :=
  if alo < ahi ∧ blo < bhi then
    if bhi - blo < ahi - alo then dumpM str [43] b blo bhi ++ dumpM str [45] a alo ahi
    else dumpM str [45] a alo ahi ++ dumpM str [43] b blo bhi
  else .fail (.assertionError "")

/-- `_fancy_helper`, `:990-1000`. -/
def helperM (str : L → EM σ Str) (a : List L) (alo ahi : Nat) (b : List L) (blo bhi : Nat) : Prog σ Str :=
  if alo < ahi then if blo < bhi then plainM str a alo ahi b blo bhi else dumpM str [45] a alo ahi
  else if blo < bhi then dumpM str [43] b blo bhi
  else .done

/-- The type of `_plain_replace` and `_fancy_helper`. -/
abbrev Two : Type 1 := ∀ {σ L : Type}, (L → EM σ Str) → List L → Nat → Nat → List L → Nat → Nat → Prog σ Str

/-- What the calls of `next()` give that go through these lines, each as `tag`, a space and `str(line)`. -/
def linesRun (str : L → EM σ Str) : List (Nat × Option L) → Nat → σ → List (Py (Option Str) × σ)
  | _, 0, _ => []
  | [], n + 1, s => over (n + 1) s
  | (_, none) :: _, n + 1, s => (.error (.indexError "list index out of range"), s) :: over n s
  | (tag, some l) :: r, n + 1, s => match str l s with
    | (.ok t, s') => (.ok (some (tag :: 32 :: t)), s') :: linesRun str r n s'
    | (.error e, s') => (.error e, s') :: over n s'

/-- The lines `x[lo:hi]` with a tag; a place past the end is `none`. -/
def tagged (tag : Nat) (x : List L) (lo hi : Nat) : List (Nat × Option L) := (List.range' lo (hi - lo)).map fun i => (tag, x[i]?)

/-- `f` is `_plain_replace`: `AssertionError` at the first `next()` unless both ranges have lines; else the lines of the shorter
range first, those of `a` when both are as long. -/
def PlainIs (f : Two) : Prop :=
  ∀ (σ L : Type) (str : L → EM σ Str) (a b : List L) (alo ahi blo bhi n : Nat) (s : σ),
    (ahi ≤ alo ∨ bhi ≤ blo → (f str a alo ahi b blo bhi).runs (n + 1) s = (.error (.assertionError ""), s) :: over n s) ∧
    (alo < ahi → blo < bhi → ahi - alo ≤ bhi - blo →
      (f str a alo ahi b blo bhi).runs n s = linesRun str (tagged 45 a alo ahi ++ tagged 43 b blo bhi) n s) ∧
    (alo < ahi → blo < bhi → bhi - blo < ahi - alo →
      (f str a alo ahi b blo bhi).runs n s = linesRun str (tagged 43 b blo bhi ++ tagged 45 a alo ahi) n s)

/-- `f` is `_fancy_helper`: the lines of the shorter range first, those of `a` when both are as long or `b` has none. -/
def HelperIs (f : Two) : Prop :=
  ∀ (σ L : Type) (str : L → EM σ Str) (a b : List L) (alo ahi blo bhi n : Nat) (s : σ),
    (ahi ≤ alo → bhi ≤ blo → (f str a alo ahi b blo bhi).runs n s = over n s) ∧
    (ahi ≤ alo → blo < bhi → (f str a alo ahi b blo bhi).runs n s = linesRun str (tagged 43 b blo bhi) n s) ∧
    (alo < ahi → bhi ≤ blo → (f str a alo ahi b blo bhi).runs n s = linesRun str (tagged 45 a alo ahi) n s) ∧
    (alo < ahi → blo < bhi → ahi - alo ≤ bhi - blo →
      (f str a alo ahi b blo bhi).runs n s = linesRun str (tagged 45 a alo ahi ++ tagged 43 b blo bhi) n s) ∧
    (alo < ahi → blo < bhi → bhi - blo < ahi - alo →
      (f str a alo ahi b blo bhi).runs n s = linesRun str (tagged 43 b blo bhi ++ tagged 45 a alo ahi) n s)

/-- One line of a dump. -/
def lineM (str : L → EM σ Str) (x : Nat × Option L) : Prog σ Str := match x.2 with
  | none => .fail (.indexError "list index out of range")
  | some l => .act (str l) fun t => .yield (x.1 :: 32 :: t) .done

theorem lineM_runs (str : L → EM σ Str) : ∀ (l : List (Nat × Option L)) (n : Nat) (s : σ),
    (Prog.each l (lineM str)).runs n s = linesRun str l n s := by
  intro l
  induction l with
  | nil =>
    intro n s
    cases n with
    | zero => rfl
    | succ n => exact done_runs s _
  | cons x r ih =>
    intro n s
    obtain ⟨tag, x⟩ := x
    cases n with
    | zero => cases x <;> rfl
    | succ n =>
      rw [each_cons]
      cases x with
      | none => exact fail_runs _ s n
      | some l =>
        simp only [lineM, linesRun]
        rw [Prog.act_append, act_runs]
        rcases str l s with ⟨q, s'⟩
        cases q with
        | error e => rfl
        | ok t => simp only [Prog.yield_append, Prog.done_append, Prog.runs, Prog.next, ih]

theorem dumpM_eq (str : L → EM σ Str) (tag : Nat) (x : List L) (lo hi : Nat) :
    dumpM str [tag] x lo hi = Prog.each (tagged tag x lo hi) (lineM str) := by
  simp only [dumpM, tagged, each_map]
  congr 1
end

def PlainBody : Prop := PlainIs plainM
theorem plainBody_proven : PlainBody := by
  intro σ L str a b alo ahi blo bhi n s
  refine ⟨fun h => ?_, fun h h' h2 => ?_, fun h h' h2 => ?_⟩
  · simp only [plainM, ite_eq_right (show ¬(alo < ahi ∧ blo < bhi) by omega)]
    exact fail_runs _ s n
  · simp only [plainM, ite_eq_left (show alo < ahi ∧ blo < bhi from ⟨h, h'⟩), ite_eq_right (show ¬(bhi - blo < ahi - alo) by omega),
      dumpM_eq, ← Prog.each_append, lineM_runs]
  · simp only [plainM, ite_eq_left (show alo < ahi ∧ blo < bhi from ⟨h, h'⟩), ite_eq_left h2,
      dumpM_eq, ← Prog.each_append, lineM_runs]

def HelperBody : Prop := HelperIs helperM
theorem helperBody_proven : HelperBody := by
  intro σ L str a b alo ahi blo bhi n s
  refine ⟨fun h h' => ?_, fun h h' => ?_, fun h h' => ?_, fun h h' h2 => ?_, fun h h' h2 => ?_⟩
  · simp only [helperM, ite_eq_right (show ¬(alo < ahi) by omega), ite_eq_right (show ¬(blo < bhi) by omega)]
    exact done_runs s n
  · simp only [helperM, ite_eq_right (show ¬(alo < ahi) by omega), ite_eq_left h', dumpM_eq, lineM_runs]
  · simp only [helperM, ite_eq_left h, ite_eq_right (show ¬(blo < bhi) by omega), dumpM_eq, lineM_runs]
  · simp only [helperM, ite_eq_left h, ite_eq_left h']
    exact (plainBody_proven σ L str a b alo ahi blo bhi n s).2.1 h h' h2
  · simp only [helperM, ite_eq_left h, ite_eq_left h']
    exact (plainBody_proven σ L str a b alo ahi blo bhi n s).2.2 h h' h2

theorem plain_unique {f : Two} (h : PlainIs f) {σ L : Type} (str : L → EM σ Str) (a b : List L) (alo ahi blo bhi n : Nat) (s : σ) :
    (f str a alo ahi b blo bhi).runs n s = (plainM str a alo ahi b blo bhi).runs n s := by
  have h1 := h σ L str a b alo ahi blo bhi
  have h2 := plainBody_proven σ L str a b alo ahi blo bhi
  by_cases ha : alo < ahi
  · by_cases hb : blo < bhi
    · by_cases hc : bhi - blo < ahi - alo
      · rw [(h1 n s).2.2 ha hb hc, (h2 n s).2.2 ha hb hc]
      · rw [(h1 n s).2.1 ha hb (by omega), (h2 n s).2.1 ha hb (by omega)]
    · cases n with
      | zero => rfl
      | succ n => rw [(h1 n s).1 (by omega), (h2 n s).1 (by omega)]
  · cases n with
    | zero => rfl
    | succ n => rw [(h1 n s).1 (by omega), (h2 n s).1 (by omega)]

theorem helper_unique {f : Two} (h : HelperIs f) {σ L : Type} (str : L → EM σ Str) (a b : List L) (alo ahi blo bhi n : Nat) (s : σ) :
    (f str a alo ahi b blo bhi).runs n s = (helperM str a alo ahi b blo bhi).runs n s := by
  have h1 := h σ L str a b alo ahi blo bhi n s
  have h2 := helperBody_proven σ L str a b alo ahi blo bhi n s
  by_cases ha : alo < ahi
  · by_cases hb : blo < bhi
    · by_cases hc : bhi - blo < ahi - alo
      · rw [h1.2.2.2.2 ha hb hc, h2.2.2.2.2 ha hb hc]
      · rw [h1.2.2.2.1 ha hb (by omega), h2.2.2.2.1 ha hb (by omega)]
    · rw [h1.2.2.1 ha (by omega), h2.2.2.1 ha (by omega)]
  · by_cases hb : blo < bhi
    · rw [h1.2.1 (by omega) hb, h2.2.1 (by omega) hb]
    · rw [h1.1 (by omega) (by omega), h2.1 (by omega) (by omega)]

/-! ### `_qformat` -/

/-- `t` is `_keep_original_ws(s, tags).rstrip()`: as far as both go, a space of `tags` under white space of `s` is that white
space, and what is cut at the end is the longest run of white space. -/
def TagLine (s tags t : Str) : Prop :=
  ∃ w : Str, (t ++ w).length = min s.length tags.length ∧
    (∀ (i c u : Nat), s[i]? = some c → tags[i]? = some u →
      (t ++ w)[i]? = some (if u = 32 ∧ PyLean.UnicodeObj.isSpace c = true then c else u)) ∧
    (∀ c ∈ w, PyLean.UnicodeObj.isSpace c = true) ∧ ∀ c, t.getLast? = some c → PyLean.UnicodeObj.isSpace c = false

/-- `f` is the list of what `_qformat` yields: `'- '` and the line of `a`, its tags after `'? '` and with a line end unless there
is none left, and the same for `b` with `'+ '`. -/
def QformatIs (f : Str → Str → Str → Str → List Str) : Prop :=
  ∀ aline bline atags btags at' bt : Str, TagLine aline atags at' → TagLine bline btags bt →
    (at' = [] → bt = [] → f aline bline atags btags = [toStr "- " ++ aline, toStr "+ " ++ bline]) ∧
    (at' ≠ [] → bt = [] → f aline bline atags btags = [toStr "- " ++ aline, toStr "? " ++ at' ++ toStr "\n", toStr "+ " ++ bline]) ∧
    (at' = [] → bt ≠ [] → f aline bline atags btags = [toStr "- " ++ aline, toStr "+ " ++ bline, toStr "? " ++ bt ++ toStr "\n"]) ∧
    (at' ≠ [] → bt ≠ [] → f aline bline atags btags =
      [toStr "- " ++ aline, toStr "? " ++ at' ++ toStr "\n", toStr "+ " ++ bline, toStr "? " ++ bt ++ toStr "\n"])

theorem rstrip_split (l : Str) : ∃ w, rstripS l ++ w = l ∧ (∀ c ∈ w, PyLean.UnicodeObj.isSpace c = true) ∧
    ∀ c, (rstripS l).getLast? = some c → PyLean.UnicodeObj.isSpace c = false := by
  refine ⟨(l.reverse.takeWhile PyLean.UnicodeObj.isSpace).reverse, ?_, ?_, ?_⟩
  · rw [rstripS, ← List.reverse_append, List.takeWhile_append_dropWhile, List.reverse_reverse]
  · intro c hc
    exact List.all_eq_true.mp List.all_takeWhile c (List.mem_reverse.mp hc)
  · intro c hc
    rw [rstripS, List.getLast?_reverse] at hc
    have := List.head?_dropWhile_not PyLean.UnicodeObj.isSpace l.reverse
    rw [hc] at this
    simpa using this

theorem tagLine_keep (s tags : Str) : TagLine s tags (rstripS (keepWs s tags)) := by
  obtain ⟨w, h1, h2, h3⟩ := rstrip_split (keepWs s tags)
  refine ⟨w, ?_, ?_, h2, h3⟩
  · rw [h1]; simp [keepWs]
  · intro i c u hc hu
    rw [h1]
    have : (s.zip tags)[i]? = some (c, u) := by
      rw [List.getElem?_zip_eq_some]; exact ⟨hc, hu⟩
    simp only [keepWs, List.getElem?_map, this, Option.map_some, Bool.and_eq_true, beq_iff_eq]

theorem split_unique : ∀ (t t' w w' : Str), t ++ w = t' ++ w' → (∀ c ∈ w, PyLean.UnicodeObj.isSpace c = true) →
    (∀ c, t'.getLast? = some c → PyLean.UnicodeObj.isSpace c = false) → t'.length ≤ t.length := by
  intro t t' w w' h hw ht
  apply Classical.byContradiction
  intro hc
  obtain ⟨r, x, hx⟩ : ∃ r x, t' = r ++ [x] := by
    cases h' : t'.reverse with
    | nil => simp at h'; subst h'; simp at hc
    | cons x r => exact ⟨r.reverse, x, by rw [← List.reverse_reverse t', h']; simp⟩
  have h1 := ht x (by simp [hx])
  have h2 : (t ++ w)[r.length]? = some x := by rw [h, hx]; simp
  have hl : r.length + 1 = t'.length := by simp [hx]
  rw [List.getElem?_append_right (by omega)] at h2
  rw [hw x (List.mem_of_getElem? h2)] at h1
  cases h1

theorem tagLine_unique {s tags t t' : Str} (h : TagLine s tags t) (h' : TagLine s tags t') : t = t' := by
  obtain ⟨w, h1, h2, h3, h4⟩ := h
  obtain ⟨w', h1', h2', h3', h4'⟩ := h'
  have he : t ++ w = t' ++ w' := by
    apply List.ext_getElem?
    intro i
    by_cases hi : i < min s.length tags.length
    · have a1 : s[i]? = some (s[i]'(by omega)) := List.getElem?_eq_getElem _
      have a2 : tags[i]? = some (tags[i]'(by omega)) := List.getElem?_eq_getElem _
      rw [h2 i _ _ a1 a2, h2' i _ _ a1 a2]
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  have hl := Nat.le_antisymm (split_unique _ _ _ _ he.symm h3' h4) (split_unique _ _ _ _ he h3 h4')
  exact (List.append_inj he hl).1

def QformatBody : Prop := QformatIs qformat
theorem qformatBody_proven : QformatBody := by
  intro aline bline atags btags at' bt h h'
  have e1 := tagLine_unique h (tagLine_keep _ _)
  have e2 := tagLine_unique h' (tagLine_keep _ _)
  have n1 : toStr "- " = [45, 32] := by decide
  have n2 : toStr "+ " = [43, 32] := by decide
  have n3 : toStr "? " = [63, 32] := by decide
  have n4 : toStr "\n" = [10] := by decide
  refine ⟨fun g g' => ?_, fun g g' => ?_, fun g g' => ?_, fun g g' => ?_⟩ <;>
    simp [qformat, ← e1, ← e2, g, g', n1, n2, n3, n4]

theorem qformat_unique {f : Str → Str → Str → Str → List Str} (h : QformatIs f) (aline bline atags btags : Str) :
    f aline bline atags btags = qformat aline bline atags btags := by
  have h1 := h aline bline atags btags _ _ (tagLine_keep _ _) (tagLine_keep _ _)
  have h2 := qformatBody_proven aline bline atags btags _ _ (tagLine_keep _ _) (tagLine_keep _ _)
  by_cases ha : rstripS (keepWs aline atags) = [] <;> by_cases hb : rstripS (keepWs bline btags) = []
  · rw [h1.1 ha hb, h2.1 ha hb]
  · rw [h1.2.2.1 ha hb, h2.2.2.1 ha hb]
  · rw [h1.2.1 ha hb, h2.2.1 ha hb]
  · rw [h1.2.2.2 ha hb, h2.2.2.2 ha hb]

/-! ### `IS_LINE_JUNK` -/

/-- `IS_LINE_JUNK`, `:1046-1065`. `strip` is `line.strip()`, which gives a `str` or an object of another type; `pat(line)` gives
`None` or an object of any kind `R`. -/
def lineJunkM {σ L R : Type} (strip : L → EM σ ChArg) (line : L) (pat : Option (L → EM σ (Option R))) : EM σ Bool :=
  match pat with
  | none => do
    let t ← strip line
    lift (isCharJunkPy t (.str [35]))
  | some p => do
    let r ← p line
    pure r.isSome

/-- `f` is `IS_LINE_JUNK`: with no `pat` (or `None`) whether `line.strip()` is empty or `'#'`, and `TypeError` when that is no
`str`; with a `pat`, which alone is called, whether its answer is any object but `None`. Exceptions come out. -/
def LineJunkIs (f : ∀ {σ L R : Type}, (L → EM σ ChArg) → L → Option (L → EM σ (Option R)) → EM σ Bool) : Prop :=
  ∀ (σ L R : Type) (strip : L → EM σ ChArg) (line : L) (s : σ),
    (f strip line (none : Option (L → EM σ (Option R))) s = match strip line s with
      | (.error e, s') => (.error e, s')
      | (.ok (.str t), s') => (.ok (decide (t = [] ∨ t = toStr "#")), s')
      | (.ok (.other ty), s') =>
        (.error (.typeError s!"'in <string>' requires string as left operand, not {String.ofList (cutUtf8 100 ty.toList)}"), s')) ∧
    ∀ p : L → EM σ (Option R), f strip line (some p) s = match p line s with
      | (.error e, s') => (.error e, s')
      | (.ok none, s') => (.ok false, s')
      | (.ok (some _), s') => (.ok true, s')

def LineJunkBody : Prop := LineJunkIs lineJunkM
theorem lineJunkBody_proven : LineJunkBody := by
  intro σ L R strip line s
  constructor
  · simp only [lineJunkM, bind_run]
    rcases strip line s with ⟨r, s'⟩
    cases r with
    | error e => rfl
    | ok t =>
      cases t with
      | other ty => rfl
      | str t =>
        have hn : toStr "#" = [35] := by decide
        have : t <:+: [35] ↔ t = [] ∨ t = [35] := by
          constructor
          · rintro ⟨u, v, h⟩
            have hl := congrArg List.length h
            simp only [List.length_append, List.length_singleton] at hl
            match t, hl with
            | [], _ => exact .inl rfl
            | [x], hl =>
              have h1 : u = [] := List.eq_nil_of_length_eq_zero (by simp at hl; omega)
              have h2 : v = [] := List.eq_nil_of_length_eq_zero (by simp at hl; omega)
              subst h1 h2
              exact .inr (by simpa using h)
            | _ :: _ :: _, hl => simp at hl; omega
          · rintro (rfl | rfl)
            · exact List.nil_infix
            · exact List.infix_refl _
        simp only [lift, isCharJunkPy, hn, this]
  · intro p
    simp only [lineJunkM, bind_run]
    rcases p line s with ⟨r, s'⟩
    cases r with
    | error e => rfl
    | ok t => cases t <;> rfl

theorem lineJunk_unique {f : ∀ {σ L R : Type}, (L → EM σ ChArg) → L → Option (L → EM σ (Option R)) → EM σ Bool} (h : LineJunkIs f)
    {σ L R : Type} (strip : L → EM σ ChArg) (line : L) (pat : Option (L → EM σ (Option R))) (s : σ) :
    f strip line pat s = lineJunkM strip line pat s := by
  cases pat with
  | none => exact (h σ L R strip line s).1.trans (lineJunkBody_proven σ L R strip line s).1.symm
  | some p => exact ((h σ L R strip line s).2 p).trans ((lineJunkBody_proven σ L R strip line s).2 p).symm

end PyLean.TextLibs.Difflib
