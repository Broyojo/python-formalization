import PyLean.TextLibs.DifflibWrong4
import PyLean.TextLibs.DifflibFancyBody

/-!
Wrong functions that the statements about `Differ._fancy_replace`, and `compare` and `ndiff` with it, reject.
-/

namespace PyLean.TextLibs.Difflib.Wrong

open PyLean PyLean.Binary64 PyLean.TextLibs.Difflib
open PyLean.CoreLibs.Functools.Eff (EM)

/-- `ratio()` of two lines. -/
def rat2 (x y : Str) : F64 := match makeO charOps none x y true with
  | .ok s => match (ratioM charOps s).2 with
    | .ok r => r
    | .error _ => F64.one
  | .error _ => F64.one

/-- `_fancy_replace` with no `charjunk`, where `win` is the window, `pick` takes the synch pair from the ratios in it, `fmt` makes
the lines of the pair, and `next` says where the lines after it start. -/
def variant (win : Nat) (pick : List (Nat × F64) → Option Nat) (fmt : Str → Str → List Str) (text : Nat → Str) (a : List Nat)
    (alo ahi : Nat) (b : List Nat) (blo bhi : Nat) : List Nat → Nat → Nat → List Str
  | [], di, dj => (swapped a b di ahi dj bhi).filterMap fun x => x.2.map fun l => x.1 :: 32 :: text l
  | j :: r, di, dj =>
    let lo := max (alo + (j - blo) - win) di
    let hi := min (alo + (j - blo) + win + 1) ahi
    if hi ≤ lo then (swapped a b di ahi dj bhi).filterMap fun x => x.2.map fun l => x.1 :: 32 :: text l
    else match pick ((List.range' lo (hi - lo)).map fun i => (i, rat2 (text (a.getD i 0)) (text (b.getD j 0)))) with
      | none => variant win pick fmt text a alo ahi b blo bhi r di dj
      | some i => ((swapped a b di i dj j).filterMap fun x => x.2.map fun l => x.1 :: 32 :: text l) ++
          fmt (text (a.getD i 0)) (text (b.getD j 0)) ++ variant win pick fmt text a alo ahi b blo bhi r (i + 1) (j + 1)

/-- The right choices. -/
def pickR (l : List (Nat × F64)) : Option Nat := (l.foldl (fun (q : Option Nat × F64) p => if F64.gt p.2 q.2 then (some p.1, p.2) else q) (none, fancyCutoff)).1
def fmtR (x y : Str) : List Str := if x = y then [32 :: 32 :: x] else
  match makeO charOps none x y true with
  | .ok s => match (getOpcodesO charOps s).2 with
    | .ok ops => qformat x y (marksA ops) (marksB ops)
    | .error _ => []
  | .error _ => []

def asFancy (win : Nat) (pick : List (Nat × F64) → Option Nat) (fmt : Str → Str → List Str) : Fancy :=
  fun _ text a alo ahi b blo bhi => Prog.ofList (variant win pick fmt text a alo ahi b blo bhi (List.range' blo (bhi - blo)) alo blo)

/-- Lines: 0 to 3 are 'abcde', 'abcdx', 'xabcd' and 'q'; all others are 'q' too. -/
def tx : Nat → Str
  | 0 => [97, 98, 99, 100, 101]
  | 1 => [97, 98, 99, 100, 120]
  | 2 => [120, 97, 98, 99, 100]
  | _ => [113]

theorem tx_short (x : Nat) : (tx x).length < 2 ^ 52 := by
  rcases x with _ | _ | _ | x <;> simp [tx]

/-- A `charjunk` that keeps the characters it is asked about, and one that raises at a 'c'. -/
def cjLog : Nat → EM (List Nat) Bool := fun c s => (.ok false, s ++ [c])
def cjRaise : Nat → EM (List Nat) Bool := fun c s => (if c = 99 then .error (.valueError "c") else .ok false, s ++ [c])
/-- One for which 'a' to 'd' are junk. -/
def cjMost : Nat → EM (List Nat) Bool := fun c s => (.ok (decide (c < 101)), s)

def none1 : Option (Nat → EM Unit Bool) := none

/-- What the runs show, with the state after each. -/
def show5 (l : List (Py (Option Str) × List Nat)) : List ((Option Str × Nat) × List Nat) := (show4 l).zip (l.map (·.2))

/-- With the right choices the variant gives the lines of the mirror on the examples below, so that each wrong function differs from
it by its one change. -/
theorem variant_right :
    ∀ p ∈ ([([1, 0], [0]), ([0, 0], [0]), ([3, 3, 3, 0], [0]), (List.replicate 11 3 ++ [0], [0]), ([1], [0]), ([1, 2], [0, 2])] : List (List Nat × List Nat)),
      show4 ((asFancy 10 pickR fmtR none1 tx p.1 0 p.1.length p.2 0 p.2.length).runs 16 ()) =
        show4 ((fancyM none1 tx p.1 0 p.1.length p.2 0 p.2.length).runs 16 ()) := by decide +kernel

theorem wrongFancy :
    -- `_fancy_helper`, so no line is marked; the first pair above the cutoff; `>=` for `>`, so the last of the highest
    ¬FancyIs (fun _ text a alo ahi b blo bhi => helperM (fun x => pure (text x)) a alo ahi b blo bhi) ∧
    ¬FancyIs (asFancy 10 (fun l => (l.find? fun p => F64.gt p.2 fancyCutoff).map (·.1)) fmtR) ∧
    ¬FancyIs (asFancy 10 (fun l => (l.foldl (fun (q : Option Nat × F64) p => if F64.le q.2 p.2 then (some p.1, p.2) else q)
      (none, fancyCutoff)).1) fmtR) ∧
    -- a window of 1; no window; no '? ' lines; a pair of equal lines through `_qformat`
    ¬FancyIs (asFancy 1 pickR fmtR) ∧
    ¬FancyIs (asFancy 1000 pickR fmtR) ∧
    ¬FancyIs (asFancy 10 pickR fun x y => if x = y then [32 :: 32 :: x] else [45 :: 32 :: x, 43 :: 32 :: y]) ∧
    ¬FancyIs (asFancy 10 pickR fun x y => if x = y then [45 :: 32 :: x, 43 :: 32 :: y] else fmtR x y) ∧
    -- `charjunk` not called; its exceptions taken for a false answer; its answers ignored
    ¬FancyIs (fun _ => fancyM none) ∧
    ¬FancyIs (fun cj text a alo ahi b blo bhi => fancyM (cj.map fun f c s => match f c s with
      | (.error _, s) => (.ok false, s)
      | r => r) text a alo ahi b blo bhi) ∧
    ¬FancyIs (fun cj text a alo ahi b blo bhi => fancyM (cj.map fun f c s => ((f c s).1.map fun _ => false, (f c s).2)) text a alo ahi b blo bhi) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · differ show4, fancy_unique h none1 tx_short [1] [0] 0 1 0 1 4 ()
  · differ show4, fancy_unique h none1 tx_short [1, 0] [0] 0 2 0 1 4 ()
  · differ show4, fancy_unique h none1 tx_short [0, 0] [0] 0 2 0 1 4 ()
  · differ show4, fancy_unique h none1 tx_short [3, 3, 3, 0] [0] 0 4 0 1 6 ()
  · differ show4, fancy_unique h none1 tx_short (List.replicate 11 3 ++ [0]) [0] 0 12 0 1 14 ()
  · differ show4, fancy_unique h none1 tx_short [1] [0] 0 1 0 1 4 ()
  · differ show4, fancy_unique h none1 tx_short [0] [0] 0 1 0 1 4 ()
  · differ show5, fancy_unique h (some cjLog) tx_short [1] [0] 0 1 0 1 4 []
  · differ show5, fancy_unique h (some cjRaise) tx_short [1] [0] 0 1 0 1 4 []
  · differ show5, fancy_unique h (some cjMost) tx_short [2] [1] 0 1 0 1 5 []

/-- `_fancy_replace` that gives a plain replace. -/
def plainF : Fancy := fun _ text a alo ahi b blo bhi => helperM (fun x => pure (text x)) a alo ahi b blo bhi

theorem wrongCompareText :
    -- a replace that marks nothing; `charjunk` dropped; `linejunk` dropped
    ¬CompareTextIs (fun cj lj text a b => compareM (lineW plainF text cj) lj a b) ∧
    ¬CompareTextIs (fun _ lj text a b => compareF none lj text a b) ∧
    ¬CompareTextIs (fun cj _ text a b => compareF cj none text a b) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · differ show4, compareText_unique h none1 none tx_short [1] [0] 4 ()
  · differ show5, compareText_unique h (some cjLog) none tx_short [1] [0] 4 []
  · differ show5, compareText_unique h none (some cjLog) tx_short [1] [0] 4 []

theorem wrongNdiffText :
    -- a replace that marks nothing; `charjunk` left out taken for None; the two filters swapped
    ¬NdiffTextIs (fun text a b lj cj => ndiffM (lineW plainF text) a b lj cj) ∧
    ¬NdiffTextIs (fun text a b lj cj => ndiffF text a b lj (some (cj.getD none))) ∧
    ¬NdiffTextIs (fun text a b lj cj => ndiffF text a b cj lj) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · differ show4, ndiffText_unique h tx_short [1] [0] none (some none1) 4 ()
  · differ show4, ndiffText_unique (text := fun x => if x = 0 then [32, 97, 97, 32] else [32, 97, 32])
      h (by intro x; split <;> simp) [0] [1] none none 5 ()
  · differ show5, ndiffText_unique h tx_short [1] [0] (some (some cjLog)) (some none) 4 []

end PyLean.TextLibs.Difflib.Wrong
