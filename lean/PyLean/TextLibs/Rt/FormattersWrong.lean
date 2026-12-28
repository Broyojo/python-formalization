import PyLean.TextLibs.Rt.Formatters
import PyLean.TextLibs.Rt.TimeWrong

/-! Wrong functions for the law of Formatters.lean -/

set_option linter.unusedVariables false
set_option maxRecDepth 100000
namespace PyLean.TextLibs.Rt

open PyLean PyLean.TextLibs.Sh
open PyLean.TextLibs.Zm (splitAt joinWith)
open PyLean.CoreLibs.Cli (raise tryX cs)

local macro "no" h:term : term => `(absurd $h (by decide +kernel))
/-- A configuration from a list; a class gives its arguments -/
def cpOf (l : List (T × List (T × T))) : CpW := ⟨fun s => (l.lookup s).isSome, fun s o => (l.lookup s).bind (·.lookup o), fun t => .ok (.lst [.str t]), fun t => .ok (.name "K"), fun c a d => .ok (.tup [c, .tup a, d.getD .none])⟩
def cpA : CpW := cpOf [(cs "formatters", [(cs "keys", cs " a")]), (cs "formatter_a", [(cs "format", cs "f"), (cs "class", []), (cs "defaults", cs "d")])]
def cpB : CpW := cpOf [(cs "formatters", [(cs "keys", cs "a")]), (cs "formatter_a", [])]
def itemOf (t : T) (r : Rv V) : List Nat := match r.1 with | .ok (.obj k) => (match r.2.heap k "[]" with | some (.dct d) => (match dictF t d with | some v => enc v | none => [0]) | _ => [1]) | _ => [2]
theorem cp_at {f : CpW → Nat → V → Mv V} (h : FormattersLaw f) :
    itemOf (cs "a") (f cpA 9 (.name "cp") (stOf [])) = enc (.tup [.name "logging.Formatter", .tup [.str (cs "f"), .none, .str (cs "%")], .lst [.str (cs "d")]]) ∧
    itemOf (cs "a") (f cpB 9 (.name "cp") (stOf [])) = enc (.tup [.name "logging.Formatter", .tup [.none, .none, .str (cs "%")], .none]) := by
  constructor
  · obtain ⟨k, d, a1, _, a2, a3⟩ := ((h cpA 9 (stOf []) (by intro k h; cases h; decide)).2.2.2 (cs " a") rfl rfl).1 (fun _ => .tup [.name "logging.Formatter", .tup [.str (cs "f"), .none, .str (cs "%")], .lst [.str (cs "d")]]) (by
      intro t ht
      have : t = cs "a" := by simpa [splitAt, cs, show Fr.strip [32, 97] = [97] by decide +kernel] using ht
      subst this
      exact .withDefaults (w := cpA) (d := cs "d") rfl (.std (by intro c h; cases h; rfl)) rfl rfl)
    unfold itemOf; rw [a1]; dsimp only; rw [a2]; dsimp only; rw [a3, if_pos (by decide +kernel)]
  · obtain ⟨k, d, a1, _, a2, a3⟩ := ((h cpB 9 (stOf []) (by intro k h; cases h; decide)).2.2.2 (cs "a") rfl rfl).1 (fun _ => .tup [.name "logging.Formatter", .tup [.none, .none, .str (cs "%")], .none]) (by
      intro t ht
      have : t = cs "a" := by simpa [splitAt, cs, show Fr.strip [97] = [97] by decide +kernel] using ht
      subst this
      exact .plain (w := cpB) rfl (.std (by intro c h; cases h)) rfl)
    unfold itemOf; rw [a1]; dsimp only; rw [a2]; dsimp only; rw [a3, if_pos (by decide +kernel)]
def Wcp2 (w : CpW) (t : Tbl) : World St V := vW (also t (also (cpT w) base)) cmps
/-- The names keep their white space; the defaults are given as the text; the date format is in the place of the format; the style is None if it is not there -/
theorem cp_wrong : ¬FormattersLaw (fun w n => Lf.createFormatters (Wcp2 w fun n a => match n, a with | "_strip_spaces(_)", [l] => some (pure l) | _, _ => none) n) ∧
    ¬FormattersLaw (fun w n => Lf.createFormatters (Wcp2 w fun n a => match n, a with | "eval(_, _)", [t, _] => some (pure t) | _, _ => none) n) ∧
    ¬FormattersLaw (fun w n => Lf.createFormatters (Wcp2 w fun n a => match n, a with | "_(_, _, _, defaults=_)", [c, x, y, z, d] => some (ofE (w.make c [y, x, z] (some d))) | _, _ => none) n) ∧
    ¬FormattersLaw (fun w n => Lf.createFormatters (Wcp2 w fun n a => match n, a with | "_.get(_, _, raw=_, fallback=_)", [_, .str s, .str o, _, .str _] => some (pure (optV' (w.opt s o))) | _, _ => none) n) :=
  ⟨fun h => no (cp_at h).1, fun h => no (cp_at h).1, fun h => no (cp_at h).1, fun h => no (cp_at h).2⟩
end PyLean.TextLibs.Rt
