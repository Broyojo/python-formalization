import PyLean.TextLibs.Rt.Tarball

/-! Wrong functions for the law of Tarball.lean, each with actual values for which its result is another one -/

set_option linter.unusedVariables false
set_option maxRecDepth 100000
namespace PyLean.TextLibs.Rt

open PyLean PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (raise tryX cs)

local macro "no" h:term : term => `(absurd $h (by decide +kernel))
abbrev TarF := TarW → V → V → V → V → V → V → V → V → Mv V
def noLog : St := stOf [(7, "log", .lst [])]
/-- The call `f("d/b", "x", "gzip", dry_run, "o", "g", None, root)` in the directory `/w`, where `d` is there; the user o is 1 and the group g is 2 -/
def tarOf (f : TarF) (c : T) (dry : Bool) (root : Option T) := see (f ⟨fun c => c != cs "zst", fun t => t == cs "d", cs "/w", .int 1, .int 2⟩ (.str (cs "d/b")) (.str (cs "x")) (.str c) (.bool dry) (.str (cs "o")) (.str (cs "g")) .none ((root.map V.str).getD .none) noLog)
theorem tarball_at {f : TarF} (h : TarballLaw f) (dry : Bool) (root : Option T) :
    gave (tarOf f (cs "gzip") dry root) = 0 :: enc (.str (match root with | none => cs "d/b.tar.gz" | some _ => norm (cs "/w/d/b.tar.gz"))) ∧ gave (tarOf f (cs "zst") dry root) = 1 :: enc (bad "ValueError" (cs "bad value for 'compress', or compression format not supported : zst")) ∧
    (tarOf f (cs "gzip") dry root).2 7 "log" = some (.lst (if dry = true then [] else [.tup [.str (cs "open"), .str (cs "d/b.tar.gz"), .str (cs "w|gz")], .tup [.str (cs "add"), .str (match root with | none => cs "x" | some q => Mb.Md.pj q (cs "x")), .str (cs "x"), .int 2, .str (cs "g"), .str (cs "o"), .int 1], .tup [.str (cs "close")]])) := by
  have H := fun c => h ⟨fun c => c != cs "zst", fun t => t == cs "d", cs "/w", .int 1, .int 2⟩ noLog (cs "d/b") (cs "x") (cs "d") (some c) root (.bool dry) (.str (cs "o")) (.str (cs "g")) [] rfl (by simp) (.inr (.inr ⟨cs "b", [], 100, by decide, by decide, rfl, rfl⟩))
  dsimp only at H
  have a := (H (cs "gzip")).2 (cs "gz") (cs "d/b.tar.gz") (.inr ⟨cs "gzip", rfl, by simp [endings], by decide, by decide⟩)
  have b := (H (cs "zst")).1 (cs "zst") rfl (by rintro ⟨_, _, h⟩; exact absurd h (by decide))
  refine ⟨?_, ?_, ?_⟩
  · have e : (tarOf f (cs "gzip") dry root).1 = _ := a.1
    unfold gave; rw [e]; cases root <;> rfl
  · have e : tarOf f (cs "zst") dry root = _ := congrArg (fun r : Except V V × St => (r.1, r.2.heap)) b
    rw [e]; rfl
  · have e : (tarOf f (cs "gzip") dry root).2 = _ := a.2
    rw [e]; cases dry <;> cases root <;> rfl
/-- What a call wrote, as numbers -/
def wrote (r : Except V V × Heap) : List Nat := match r.2 7 "log" with | some v => enc v | none => []
theorem tarball_log {f : TarF} (h : TarballLaw f) (dry : Bool) (root : Option T) : wrote (tarOf f (cs "gzip") dry root) = enc (.lst (if dry = true then [] else [.tup [.str (cs "open"), .str (cs "d/b.tar.gz"), .str (cs "w|gz")], .tup [.str (cs "add"), .str (match root with | none => cs "x" | some q => Mb.Md.pj q (cs "x")), .str (cs "x"), .int 2, .str (cs "g"), .str (cs "o"), .int 1], .tup [.str (cs "close")]])) := by
  unfold wrote; rw [(tarball_at h dry root).2.2]
/-- A dry run that writes; the root forgotten; an unknown compression taken for none; owner and group changed; the name given back without the ending of the compression. -/
theorem tarball_wrong : ¬TarballLaw (fun w b d c _ o g p r => makeTarball (Wtar w) b d c (.bool false) o g p r) ∧ ¬TarballLaw (fun w b d c y o g p _ => makeTarball (Wtar w) b d c y o g p .none) ∧
    ¬TarballLaw (fun w b d c y o g p r => tryX (makeTarball (Wtar w) b d c y o g p r) fun _ => some (makeTarball (Wtar w) b d .none y o g p r)) ∧ ¬TarballLaw (fun w b d c y o g p r => makeTarball (Wtar w) b d c y g o p r) ∧
    ¬TarballLaw (fun w b d c y o g p r => do let v ← makeTarball (Wtar w) b d c y o g p r; match b, r with | .str t, .none => return .str (t ++ cs ".tar") | _, _ => return v) :=
  ⟨fun h => no (tarball_log h true none), fun h => no (tarball_at h true (some (cs "/r"))).1, fun h => no (tarball_at h false none).2.1, fun h => no (tarball_log h false none), fun h => no (tarball_at h false none).1⟩
end PyLean.TextLibs.Rt
