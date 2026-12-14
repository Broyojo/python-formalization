import PyLean.TextLibs.GlobSel

/-!
Concrete runs of the `_StringGlobber` selectors on one small tree, each checked on 3.15.2's
`glob.py` with a fake `os` answering the same calls in the same order (`R/` holds a file `a`, a
directory `b` with a file `x`, a symlink `link` to `b`, and a broken symlink `broken`):

* `selector(['x', '*'])('R/')` (`Path('R').glob('*/x')`) gives `['R/b/x', 'R/link/x']`;
* `selector(['**'])('R/')` with `recursive=_no_recurse_symlinks` (`Path.glob('**')`) gives
  `['R/', 'R/a', 'R/b', 'R/link', 'R/broken', 'R/b/x']` (the link not followed);
* the same with `recursive=True` gives `['R/', 'R/a', 'R/b', 'R/link', 'R/broken', 'R/link/x',
  'R/b/x']` (the stack: the link, pushed last, is scanned first);
* `selector(['broken'])('R/')` gives `['R/broken']` (`lexists`), `selector(['missing'])` gives `[]`;
* `selector(['', '**'])('R/')` (`Path.glob('**/')`) gives `['R/', 'R/b/']`.
-/

namespace PyLean.TextLibs.Glob

open PyLean
open PyLean.TextLibs.Path (PV)
open PyLean.TextLibs.Fnmatch (S)

private def sR : List Nat := [82, 47]
private def nA : List Nat := [97]
private def nB : List Nat := [98]
private def nX : List Nat := [120]
private def nLink : List Nat := [108, 105, 110, 107]
private def nBroken : List Nat := [98, 114, 111, 107, 101, 110]

/-- The tree, as `opendir`/`readdir` and `lstat` answer for it. -/
private def wOs : SOs where
  lstat := fun b =>
    if b ∈ [sR, sR ++ nA, sR ++ nB, sR ++ nB ++ [47], sR ++ nB ++ [47] ++ nX, sR ++ nLink,
        sR ++ nLink ++ [47], sR ++ nLink ++ [47] ++ nX, sR ++ nBroken]
    then .ok 0 else .error 2
  scandir := fun b =>
    if b = sR then .ok ([⟨nA, .ok false, .ok false⟩, ⟨nB, .ok true, .ok true⟩,
      ⟨nLink, .ok true, .ok false⟩, ⟨nBroken, .ok false, .ok false⟩], none)
    else if b = sR ++ nB ∨ b = sR ++ nB ++ [47] ∨ b = sR ++ nLink ∨ b = sR ++ nLink ++ [47] then
      .ok ([⟨nX, .ok false, .ok false⟩], none)
    else .error 2
  fuel := 20

/-- No pattern here is compiled (`'*'` and `'**'` have no `match`). -/
private def wO : GOps PV SEnt Unit := strOps wOs (fun _ _ => .error (.valueError "unused")) (fun _ _ _ => .ok true)

private def wRun (F : GFields) (parts : List S) : Option (List PV × Bool) :=
  match selector F wO parts with
  | .error _ => none
  | .ok sel => match sel ⟨false, sR⟩ false with
    | .error _ => none
    | .ok r => some (r.ys, r.exc.isNone)

private def str (s : List Nat) : PV := ⟨false, s⟩

theorem wit_star_x :
    wRun (GFields.init [47] true false .noSym) [[42], nX] =
      some ([str (sR ++ nB ++ [47] ++ nX), str (sR ++ nLink ++ [47] ++ nX)], true) := by
  decide +kernel

theorem wit_rec_nosym :
    wRun (GFields.init [47] true false .noSym) [[42, 42]] =
      some ([str sR, str (sR ++ nA), str (sR ++ nB), str (sR ++ nLink), str (sR ++ nBroken),
        str (sR ++ nB ++ [47] ++ nX)], true) := by
  decide +kernel

theorem wit_rec_follow :
    wRun (GFields.init [47] true false .yes) [[42, 42]] =
      some ([str sR, str (sR ++ nA), str (sR ++ nB), str (sR ++ nLink), str (sR ++ nBroken),
        str (sR ++ nLink ++ [47] ++ nX), str (sR ++ nB ++ [47] ++ nX)], true) := by
  decide +kernel

theorem wit_literal :
    wRun (GFields.init [47] true false .noSym) [nBroken] = some ([str (sR ++ nBroken)], true) ∧
    wRun (GFields.init [47] true false .noSym) [[109, 105, 115, 115, 105, 110, 103]] = some ([], true) := by
  decide +kernel

theorem wit_rec_dirs :
    wRun (GFields.init [47] true false .noSym) [[42, 42], []] =
      some ([str sR, str (sR ++ nB ++ [47])], true) := by
  decide +kernel

end PyLean.TextLibs.Glob
