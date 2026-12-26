import PyLean.TextLibs.DifflibDelta
import PyLean.TextLibs.DifflibCloseProps

/-!
`Differ._fancy_replace` (`Lib/difflib.py:896-988`): the mirror, and what each `next()` gives.

* A line is a `str` object: a number, which is its identity, with a text. The matcher asks `is` of whole lines, so two lines
  with one text need not be one object, and `charjunk` runs again for the second.
* `charjunk` is any function of a character and the state: it can raise, log its calls, and answer differently each time.
* The cruncher is the matcher of DifflibSetup.lean, with every cache; its methods are the mirrors stated in the other entries.

Limits: `a` and `b` are lists of `str` that nothing changes meanwhile; the methods are not overridden; `charjunk` does not touch
the cruncher, and its answer enters `if` by its truth, which does not raise. A line has fewer than `2**52` characters, which is
more than fit in memory, so that the ratios are rounded from exact lengths.
-/

namespace PyLean.TextLibs.Difflib

open PyLean PyLean.Binary64
open PyLean.CoreLibs.Functools.Eff (EM raise bind_run pure_run raise_run ite_run)

variable {σ γ : Type}

/-! ### The mirror -/

/-- A method of the cruncher that writes only its three caches. -/
def onM (f : SMO Nat → SMO Nat × Py γ) : EM (MSt σ Nat) γ := fun (m, w) =>
  match m.smo with
  | none => (.error .modelFuel, (m, w))
  | some t => ((f t).2, ({ m with
      matchingBlocks := some (f t).1.blocks, opcodes := some (f t).1.opcodes, fullbcount := some (f t).1.fullb }, w))

/-- Code of the generator that works on the cruncher `m`, which is a local variable. -/
def withM (m : MObj σ Nat) (e : EM (MSt σ Nat) γ) : EM σ (γ × MObj σ Nat) := fun w =>
  match e (m, w) with
  | (.ok x, (m, w)) => (.ok (x, m), w)
  | (.error e, (_, w)) => (.error e, w)

/-- A line as an argument of the cruncher. The object 0 is the `''` that a new matcher holds. -/
def lineV (text : Nat → Str) (x : Nat) : SeqV Nat := .seq (x + 1) (text x)

/-- `for i in arange`, `:941-950`: `best_i` at the end. -/
def scanM (text : Nat → Str) (a : List Nat) : List Nat → Option Nat → F64 → EM (MSt σ Nat) (Option Nat)
  | [], besti, _ => pure besti
  | i :: r, besti, best => match a[i]? with
    | none => raise (.indexError "list index out of range")
    | some x => do
      setSeq1M (lineV text x)
      let w ← onM realQuickM
      let skip ← if F64.le w best then pure true else do
        let q ← onM (quickM charOps)
        pure (F64.le q best)
      if skip then scanM text a r besti best else do
        let ratio ← onM (ratioM charOps)
        if F64.gt ratio best then scanM text a r (some i) ratio else scanM text a r besti best

/-- `atags` and `btags`, `:963-978`. -/
def tagStep (t : Str × Str) : Op → Str × Str
  | (.replace, i1, i2, j1, j2) => (t.1 ++ List.replicate (i2 - i1) 94, t.2 ++ List.replicate (j2 - j1) 94)
  | (.delete, i1, i2, _, _) => (t.1 ++ List.replicate (i2 - i1) 45, t.2)
  | (.insert, _, _, j1, j2) => (t.1, t.2 ++ List.replicate (j2 - j1) 43)
  | (.equal, i1, i2, j1, j2) => (t.1 ++ List.replicate (i2 - i1) 32, t.2 ++ List.replicate (j2 - j1) 32)

/-- What comes before the search of one `j`, `:932-950`: `none` for the `break`. -/
def seekM (text : Nat → Str) (a : List Nat) (alo ahi blo j dumpi y : Nat) : EM (MSt σ Nat) (Option (Option Nat)) := do
  setSeq2M charOps (lineV text y)
  let aequiv := alo + (j - blo)
  let lo := max (aequiv - 10) dumpi
  let hi := min (aequiv + 10 + 1) ahi
  if hi ≤ lo then pure none else do
    let besti ← scanM text a (List.range' lo (hi - lo)) none fancyCutoff
    pure (some besti)

/-- `cruncher.set_seqs(aelt, belt)` and `cruncher.get_opcodes()`, `:964-965`. -/
def markM (text : Nat → Str) (x y : Nat) : EM (MSt σ Nat) (List Op) := do
  setSeqsM charOps (lineV text x) (lineV text y)
  onM (getOpcodesO charOps)

/-- `for j in range(blo, bhi)` and what follows it, `:931-988`. -/
def loopF (text : Nat → Str) (a b : List Nat) (alo ahi blo bhi : Nat) : List Nat → MObj σ Nat → Nat → Nat → Prog σ Str
  | [], _, dumpi, dumpj => helperM (fun x => pure (text x)) a dumpi ahi b dumpj bhi
  | j :: r, m, dumpi, dumpj => match b[j]? with
    | none => .fail (.indexError "list index out of range")
    | some y => .act (withM m (seekM text a alo ahi blo j dumpi y)) fun
      | (none, _) => helperM (fun x => pure (text x)) a dumpi ahi b dumpj bhi
      | (some none, m) => loopF text a b alo ahi blo bhi r m dumpi dumpj
      | (some (some i), m) =>
        helperM (fun x => pure (text x)) a dumpi i b dumpj j ++
        match a[i]? with
        | none => .fail (.indexError "list index out of range")
        | some x =>
          if text x ≠ text y then .act (withM m (markM text x y)) fun (ops, m) =>
            let t := ops.foldl tagStep ([], [])
            Prog.ofList (qformat (text x) (text y) t.1 t.2) ++ loopF text a b alo ahi blo bhi r m (i + 1) (j + 1)
          else .yield (32 :: 32 :: text x) (loopF text a b alo ahi blo bhi r m (i + 1) (j + 1))

/-- `_fancy_replace(a, alo, ahi, b, blo, bhi)`, `:896-988`. -/
def fancyM (charjunk : Option (Nat → EM σ Bool)) (text : Nat → Str) (a : List Nat) (alo ahi : Nat) (b : List Nat)
    (blo bhi : Nat) : Prog σ Str :=
  .act (withM {} (initM charOps (some charjunk) none none none)) fun (_, m) =>
    loopF text a b alo ahi blo bhi (List.range' blo (bhi - blo)) m alo blo

/-! ### The statement -/

/-- The cruncher after `set_seq2` on a new line with this text: `b2j`, `bjunk` and `bpopular` as `__chain_b` leaves them
(`chained`, from `textlibs-difflib-chain-b-body`), empty caches and no `a` yet; or the exception of `charjunk`. -/
def filled (charjunk : Option (Nat → EM σ Bool)) (l : Str) (s : σ) : Py (SMO Nat) × σ :=
  let start : MObj σ Nat :=
    { isjunk := charjunk, a := .seq 0 [], b := .seq 1 l, matchingBlocks := some none, opcodes := some none, fullbcount := some none }
  match chained charOps l start s with
  | (.error e, (_, s)) => (.error e, s)
  | (.ok (), (m, s)) => match m.smo with
    | none => (.error .modelFuel, s)
    | some t => (.ok t, s)

/-- The cruncher after `set_seq2(y)` when it holds `held`: as it is for the same object, else `filled`. -/
def loaded (charjunk : Option (Nat → EM σ Bool)) (text : Nat → Str) (held : Option (Nat × SMO Nat)) (y : Nat) (s : σ) : Py (SMO Nat) × σ :=
  match held with
  | some (y', t) => if y' = y then (.ok t, s) else filled charjunk (text y) s
  | none => filled charjunk (text y) s

/-- `ratio()` of the line `l` against the line that `t` holds. -/
def Ratio (t : SMO Nat) (l : Str) (r : F64) : Prop := (ratioM charOps { t with a := l }).2 = .ok r

/-- The lines of `a[i:i']` and `b[j:j']` as `_fancy_helper` gives them (`textlibs-difflib-fancy-helper-body`): the shorter
range first, and `a` when they are as long. -/
def swapped (a b : List Nat) (i i' j j' : Nat) : List (Nat × Option Nat) :=
  if j < j' ∧ j' - j < i' - i then tagged 43 b j j' ++ tagged 45 a i i' else tagged 45 a i i' ++ tagged 43 b j j'

/-- The marks under a line: for each opcode, the mark of its tag as often as it has characters in that line. -/
def marks (mark : Tag → Option Nat) (len : Op → Nat) (ops : List Op) : Str :=
  ops.flatMap fun x => (mark x.1).elim [] (List.replicate (len x))

/-- The marks under the line of `a`: `^` replaced, `-` deleted, a space for equal. -/
def marksA : List Op → Str := marks
  (fun | .replace => some 94 | .delete => some 45 | .insert => none | .equal => some 32) fun x => x.2.2.1 - x.2.1

/-- The marks under the line of `b`: `^` replaced, `+` inserted, a space for equal. -/
def marksB : List Op → Str := marks
  (fun | .replace => some 94 | .delete => none | .insert => some 43 | .equal => some 32) fun x => x.2.2.2.2 - x.2.2.2.1

/-- What a synch pair gives: one line for equal texts, else the lines of `_qformat` (`textlibs-difflib-qformat-body`). -/
def pairLines (x y : Str) (ops : List Op) : List Str := if x = y then [toStr "  " ++ x] else qformat x y (marksA ops) (marksB ops)

/-- `g j di dj held` is what is left of `_fancy_replace` when the search is at `b[j]`, the lines before `a[di]` and `b[dj]` are out,
and `held` is the line that the cruncher holds as `b`, with what `filled` left for it.

* Past the last `j`, the lines that are left are swapped.
* `b[j]` goes into the cruncher first, unless it is the object held; an exception of `charjunk` comes out there.
* The window is `a[i]` for `i` up to 10 from the place `alo + (j - blo)` and not before `di`. An empty one ends the search.
* No `ratio()` in it above the cutoff: nothing is yielded, and the search goes on with the next `j`.
* Else the synch pair is `j` with the first `i` of the highest `ratio()`: the lines before both, then the pair, and the search
  goes on after both. -/
def SearchIs (charjunk : Option (Nat → EM σ Bool)) (text : Nat → Str) (a b : List Nat) (alo ahi blo bhi : Nat)
    (g : Nat → Nat → Nat → Option (Nat × SMO Nat) → Prog σ Str) : Prop :=
  ∀ (j di dj : Nat) (held : Option (Nat × SMO Nat)) (n : Nat) (s : σ),
    (∀ y t, held = some (y, t) → ∃ s0 s1, filled charjunk (text y) s0 = (.ok t, s1)) →
    let str : Nat → EM σ Str := fun x => pure (text x)
    let R := (g j di dj held).runs (n + 1) s
    let last := Prog.each (swapped a b di ahi dj bhi) (lineM str)
    let past := (.error (.indexError "list index out of range") : Py (Option Str))
    let lo := max (alo + (j - blo) - 10) di
    let hi := min (alo + (j - blo) + 11) ahi
    (bhi ≤ j → R = last.runs (n + 1) s) ∧
    (j < bhi → b[j]? = none → R = (past, s) :: over n s) ∧
    ∀ y, j < bhi → b[j]? = some y →
      match loaded charjunk text held y s with
      | (.error e, s') => R = (.error e, s') :: over n s'
      | (.ok t, s') =>
        (hi ≤ lo → R = last.runs (n + 1) s') ∧
        (lo < hi → a.length < hi → R = (past, s') :: over n s') ∧
        (lo < hi → hi ≤ a.length →
          (∀ i x r, lo ≤ i → i < hi → a[i]? = some x → Ratio t (text x) r → F64.lt fancyCutoff r = false) →
          R = (g (j + 1) di dj (some (y, t))).runs (n + 1) s') ∧
        ∀ i x r, lo ≤ i → i < hi → hi ≤ a.length → a[i]? = some x → Ratio t (text x) r → F64.lt fancyCutoff r = true →
          (∀ i' x' r', lo ≤ i' → i' < hi → a[i']? = some x' → Ratio t (text x') r' → F64.le r' r = true ∧ (i' < i → F64.lt r' r = true)) →
          ∃ ops, (getOpcodesO charOps { t with a := text x }).2 = .ok ops ∧
            R = (Prog.each (swapped a b di i dj j) (lineM str) ++ Prog.ofList (pairLines (text x) (text y) ops) ++
              g (j + 1) (i + 1) (j + 1) (some (y, t))).runs (n + 1) s'

/-- The type of `_fancy_replace`. -/
abbrev Fancy : Type 1 := ∀ {σ : Type}, Option (Nat → EM σ Bool) → (Nat → Str) → List Nat → Nat → Nat → List Nat → Nat → Nat → Prog σ Str

/-- `f` is `_fancy_replace`: the search from the first line of `b`, with no line out and none in the cruncher. -/
def FancyIs (f : Fancy) : Prop :=
  ∀ (σ : Type) (charjunk : Option (Nat → EM σ Bool)) (text : Nat → Str) (a b : List Nat) (alo ahi blo bhi : Nat),
    (∀ x, (text x).length < 2 ^ 52) →
    ∃ g, SearchIs charjunk text a b alo ahi blo bhi g ∧
      ∀ n s, (f charjunk text a alo ahi b blo bhi).runs n s = (g blo alo blo none).runs n s

/-! ### `compare` and `ndiff` with it -/

/-- What the matcher of `compare` asks of `str` lines: `is`, and `==` of the texts. The hash of a `str` does not raise and is one
for equal texts; its value has no part in what comes out. -/
def textOps (text : Nat → Str) : Ops Nat where
  hash _ := .ok 0
  eq x y := .ok (decide (text x = text y))
  same x y := x == y

/-- A `Differ` with this `charjunk` on `str` lines, with `f` for `_fancy_replace`. -/
def lineW (f : Fancy) (text : Nat → Str) (charjunk : Option (Nat → EM σ Bool)) : CmpW σ Nat where
  ops := textOps text
  str x := pure (text x)
  fancy := f charjunk text

/-- `Differ(linejunk, charjunk).compare(a, b)` on `str` lines. -/
def compareF (charjunk : Option (Nat → EM σ Bool)) (linejunk : Option (Nat → EM σ Bool)) (text : Nat → Str) (a b : List Nat) : Prog σ Str :=
  compareM (lineW fancyM text charjunk) linejunk a b

/-- `ndiff(a, b, linejunk, charjunk)` on `str` lines; `none` is an argument left out. -/
def ndiffF (text : Nat → Str) (a b : List Nat) (linejunk charjunk : Option (Option (Nat → EM σ Bool))) : Prog σ Str :=
  ndiffM (lineW fancyM text) a b linejunk charjunk

end PyLean.TextLibs.Difflib
