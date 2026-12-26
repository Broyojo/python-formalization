import PyLean.TextLibs.DifflibWrong
import PyLean.TextLibs.DifflibDelta

/-!
Wrong functions that the statements about the methods of `Differ`, `ndiff`, `restore` and `IS_LINE_JUNK` reject.
-/

namespace PyLean.TextLibs.Difflib.Wrong

open PyLean PyLean.TextLibs.Difflib
open PyLean.CoreLibs.Functools.Eff (EM raise)

/-- What a run yields, `none` at its end, and the kind of an exception: 1 `IndexError`, 2 `AssertionError`, 3 `ValueError`, 4
another. -/
def show4 {σ : Type} (l : List (Py (Option Str) × σ)) : List (Option Str × Nat) :=
  l.map fun r => match r.1 with
    | .ok x => (x, 0)
    | .error (.indexError _) => (none, 1)
    | .error (.assertionError _) => (none, 2)
    | .error (.valueError _) => (none, 3)
    | .error _ => (none, 4)

/-- Plain `str` lines. -/
def pStr : Str → EM Unit Str := pure

theorem wrongDump :
    -- it stops past the end; no space; it starts one line late; a '? ' line after each line; the whole list before the first yield
    ¬DumpIs (fun str tag x lo hi => dumpM str tag x lo (min hi x.length)) ∧
    ¬DumpIs (fun str tag x lo hi => Prog.iter (fun t => .yield (t.eraseIdx tag.length) .done) (dumpM str tag x lo hi)) ∧
    ¬DumpIs (fun str tag x lo hi => dumpM str tag x (lo + 1) hi) ∧
    ¬DumpIs (fun str tag x lo hi => Prog.iter (fun t => .yield t (.yield [63, 32] .done)) (dumpM str tag x lo hi)) ∧
    ¬DumpIs (fun str tag x lo hi => if hi ≤ x.length then dumpM str tag x lo hi else .fail (.indexError "list index out of range")) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · differ show4, dump_unique h pStr [45] [[97]] 2 2 0 ()
  · differ show4, dump_unique h pStr [45] [[97]] 1 1 0 ()
  · differ show4, dump_unique h pStr [45] [[97]] 1 1 0 ()
  · differ show4, dump_unique h pStr [45] [[97]] 1 2 0 ()
  · differ show4, dump_unique h pStr [45] [[97]] 2 1 0 ()

theorem wrongPlain :
    -- '-' lines first; '+' lines first; `<=` for `<`; no assert
    ¬PlainIs (fun str a alo ahi b blo bhi => if alo < ahi ∧ blo < bhi then dumpM str [45] a alo ahi ++ dumpM str [43] b blo bhi
      else plainM str a alo ahi b blo bhi) ∧
    ¬PlainIs (fun str a alo ahi b blo bhi => if alo < ahi ∧ blo < bhi then dumpM str [43] b blo bhi ++ dumpM str [45] a alo ahi
      else plainM str a alo ahi b blo bhi) ∧
    ¬PlainIs (fun str a alo ahi b blo bhi => if alo < ahi ∧ blo < bhi ∧ bhi - blo ≤ ahi - alo then
      dumpM str [43] b blo bhi ++ dumpM str [45] a alo ahi else plainM str a alo ahi b blo bhi) ∧
    ¬PlainIs helperM := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · differ show4, plain_unique h pStr [[97], [98]] [[99]] 0 2 0 1 1 ()
  · differ show4, plain_unique h pStr [[97]] [[99]] 0 1 0 1 1 ()
  · differ show4, plain_unique h pStr [[97]] [[99]] 0 1 0 1 1 ()
  · differ show4, plain_unique h pStr [[97]] [] 0 1 0 0 1 ()

theorem wrongHelper :
    -- `_plain_replace` for every range; nothing when `a` has no line; nothing when `b` has none; '+' lines before '-' lines
    ¬HelperIs plainM ∧
    ¬HelperIs (fun str a alo ahi b blo bhi => if alo < ahi then helperM str a alo ahi b blo bhi else .done) ∧
    ¬HelperIs (fun str a alo ahi b blo bhi => if blo < bhi then helperM str a alo ahi b blo bhi else .done) ∧
    ¬HelperIs (fun str a alo ahi b blo bhi => dumpM str [43] b blo bhi ++ dumpM str [45] a alo ahi) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · differ show4, helper_unique h pStr [[97]] [] 0 0 0 0 1 ()
  · differ show4, helper_unique h pStr [] [[97]] 0 0 0 1 1 ()
  · differ show4, helper_unique h pStr [[97]] [] 0 1 0 0 1 ()
  · differ show4, helper_unique h pStr [[97]] [[99]] 0 1 0 1 1 ()

theorem wrongQformat :
    -- no '? ' lines; the tags not stripped; no `_keep_original_ws`; the tags swapped; a '? ' line for blank tags
    ¬QformatIs (fun a b _ _ => [45 :: 32 :: a, 43 :: 32 :: b]) ∧
    ¬QformatIs (fun a b s t => qformat (a.map fun _ => 97) b (s.map fun c => if c = 32 then 46 else c) t) ∧
    ¬QformatIs (fun a b s t => qformat (a.map fun _ => 97) b s t) ∧
    ¬QformatIs (fun a b s t => qformat a b t s) ∧
    ¬QformatIs (fun a b s t => if s = [32] then [45 :: 32 :: a, [63, 32, 10]] ++ (qformat a b s t).drop 1 else qformat a b s t) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · differ id, qformat_unique h [97] [98] [94] [94]
  · differ id, qformat_unique h [97, 98] [98] [94, 32] [94]
  · differ id, qformat_unique h [9, 98] [98] [32, 94] [94]
  · differ id, qformat_unique h [97] [98] [94] [45]
  · differ id, qformat_unique h [97] [98] [32] [94]

/-- The answer, and whether it is an exception. -/
def ans (r : Py Bool × Nat) : Option Bool × Nat := (r.1.toOption, r.2)

theorem wrongLineJunk :
    -- `pat` ignored; `not` in place of `is not None`; `strip()` run with a `pat` too; empty lines alone; `False` when `strip()` is no `str`
    ¬LineJunkIs (fun {_ _ R} strip line _ => lineJunkM strip line (none : Option (_ → EM _ (Option R)))) ∧
    ¬LineJunkIs (fun strip line pat => match pat with
      | none => lineJunkM strip line pat
      | some p => do let r ← p line; pure r.isNone) ∧
    ¬LineJunkIs (fun strip line pat => do let _ ← strip line; lineJunkM strip line pat) ∧
    ¬LineJunkIs (fun strip line pat => match pat with
      | none => do
        let t ← strip line
        match t with
        | .str t => pure t.isEmpty
        | t => lineJunkM (fun _ => pure t) line pat
      | some _ => lineJunkM strip line pat) ∧
    ¬LineJunkIs (fun strip line pat => match pat with
      | none => do
        let t ← strip line
        match t with
        | .str _ => lineJunkM (fun _ => pure t) line pat
        | _ => pure false
      | some _ => lineJunkM strip line pat) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · differ ans, lineJunk_unique h (fun c n => (.ok c, n + 1)) (.str [97]) (some fun _ => pure (some 0)) 0
  · differ ans, lineJunk_unique h (fun c n => (.ok c, n + 1)) (.str [97]) (some fun _ => pure (some 0)) 0
  · differ ans, lineJunk_unique h (fun c n => (.ok c, n + 1)) (.str [97]) (some fun _ => pure (some 0)) 0
  · differ ans, lineJunk_unique h (fun c n => (.ok c, n + 1)) (.str [35]) (none : Option (ChArg → EM Nat (Option Nat))) 0
  · differ ans, lineJunk_unique h (fun c n => (.ok c, n + 1)) (.other "bytes") (none : Option (ChArg → EM Nat (Option Nat))) 0

/-- `str` lines; `_fancy_replace` yields one line that says whether there is a `charjunk` and whether it takes a tab. -/
def W4 (cj : Option (Nat → EM Unit Bool)) : CmpW Unit Str where
  ops := strOps
  str := pStr
  fancy _ _ _ _ _ _ := .yield (match cj with
    | none => [48]
    | some f => match (f 9 ()).1 with
      | .ok true => [49]
      | _ => [50]) .done

/-- A `linejunk` that raises. -/
def boom : Str → EM Unit Bool := fun _ => raise (.valueError "boom")

theorem wrongCompare :
    -- all of `a` and then all of `b`; no `linejunk`; a `replace` by `_fancy_helper`; lines of `b` left out; equal lines left out
    ¬CompareIs (fun W _ a b => dumpM W.str [45] a 0 a.length ++ dumpM W.str [43] b 0 b.length) ∧
    ¬CompareIs (fun W _ a b => compareM W none a b) ∧
    ¬CompareIs (fun W lj a b => compareM { W with fancy := helperM W.str } lj a b) ∧
    ¬CompareIs (fun W lj a b => .act (opsM W.ops lj a b) fun ops => Prog.each (ops.filter (·.1 ≠ .insert)) (pieceM W a b)) ∧
    ¬CompareIs (fun W lj a b => .act (opsM W.ops lj a b) fun ops => Prog.each (ops.filter (·.1 ≠ .equal)) (pieceM W a b)) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · differ show4, compare_unique h (W4 none) none [[97]] [[97]] 1 ()
  · differ show4, compare_unique h (W4 none) (some boom) [[97]] [[97]] 1 ()
  · differ show4, compare_unique h (W4 none) none [[97]] [[98]] 1 ()
  · differ show4, compare_unique h (W4 none) none [] [[98]] 1 ()
  · differ show4, compare_unique h (W4 none) none [[97]] [[97]] 1 ()

theorem wrongNdiff :
    -- `linejunk` ignored; `charjunk` ignored; `charjunk=None` as the default; a default that takes the space alone; all of `a`, all of `b`
    ¬NdiffIs (fun W a b _ cj => ndiffM W a b none cj) ∧
    ¬NdiffIs (fun W a b lj _ => ndiffM W a b lj none) ∧
    ¬NdiffIs (fun W a b lj cj => ndiffM W a b lj (some (cj.getD none))) ∧
    ¬NdiffIs (fun W a b lj cj => ndiffM W a b lj (some (cj.getD (some fun c => pure (c == 32))))) ∧
    ¬NdiffIs (fun W a b _ _ => dumpM (W none).str [45] a 0 a.length ++ dumpM (W none).str [43] b 0 b.length) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · differ show4, ndiff_unique h W4 [[97]] [[97]] (some (some boom)) none 1 ()
  · differ show4, ndiff_unique h W4 [[97]] [[98]] none (some none) 1 ()
  · differ show4, ndiff_unique h W4 [[97]] [[98]] none none 1 ()
  · differ show4, ndiff_unique h W4 [[97]] [[98]] none none 1 ()
  · differ show4, ndiff_unique h W4 [[97]] [[97]] none none 1 ()

/-- A delta of `str` lines, and `which`. -/
def R4 (i : Py Int) (l : List Str) : RestW Unit Str Str where
  int s := (i, s)
  repr := pure "R"
  delta := pure (Prog.ofList l)
  cut l := pure (some (l.take 2))
  tail l := pure (l.drop 2)

theorem wrongRestore :
    -- nothing for `which=2`; every line kept; the tags swapped; the lines of both sides dropped; `KeyError` of `int()` let through
    ¬RestoreIs (fun W => .act (tagM { W with repr := pure "" }) fun tag => .act W.delta fun d => if tag = [45, 32] then d.iter (restLine W tag) else .done) ∧
    ¬RestoreIs (fun W => .act (tagM W) fun _ => .act W.delta fun d => d.iter fun x => .act (W.tail x) fun o => .yield o .done) ∧
    ¬RestoreIs (fun W => .act (tagM W) fun tag => .act W.delta fun d => d.iter (restLine W (if tag = [45, 32] then [43, 32] else [45, 32]))) ∧
    ¬RestoreIs (fun W => .act (tagM W) fun tag => .act W.delta fun d => d.iter (restLine { W with cut := fun l => do
      let c ← W.cut l; pure (if c = some [32, 32] then none else c) } tag)) ∧
    ¬RestoreIs (fun W => .act W.int fun _ => restoreM W) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · differ show4, restore_unique h (R4 (.ok 2) [[43, 32, 97]]) 1 ()
  · differ show4, restore_unique h (R4 (.ok 1) [[63, 32, 97]]) 1 ()
  · differ show4, restore_unique h (R4 (.ok 1) [[45, 32, 97]]) 1 ()
  · differ show4, restore_unique h (R4 (.ok 1) [[32, 32, 97]]) 1 ()
  · differ show4, restore_unique h (R4 (.error (.keyError "k")) []) 1 ()

end PyLean.TextLibs.Difflib.Wrong
