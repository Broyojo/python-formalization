import PyLean.TextLibs.Rt.LogRec
import PyLean.TextLibs.Rt.TimeWrong

/-! Wrong functions for the law of LogRec.lean, each with actual values for which an attribute is another -/

set_option linter.unusedVariables false
set_option maxRecDepth 100000
namespace PyLean.TextLibs.Rt

open PyLean PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (raise tryX cs)

local macro "no" h:term : term => `(absurd $h (by decide +kernel))
def recWo (ct : Nat) (p : Option (Except V V)) : RecW := ⟨ct, 0, fun _ => .str (cs "INFO"), true, true, true, true, .int 5, .str (cs "main"), p, true, .int 9, none⟩
def recArgs (path args : V) : Lg.RecArgs V := ⟨.str (cs "n"), .int 20, path, .int 3, .str (cs "m"), args, .none, none, none⟩
def attrs1 (l : List String) (r : Except V Unit × St) : List Nat := l.flatMap fun a => match r.2.heap 0 a with | some v => enc v | none => [9]
def recD : List (V × V) := [(.str (cs "a"), .int 1)]
theorem rec_at {f : RecW → V × Lg.RecArgs V → Mv Unit} (h : RecordLaw f) :
    attrs1 ["args", "filename", "module", "msecs"] (f (recWo 1500000000 none) (.obj 0, recArgs (.str (cs "/a.b/c.d.py")) (.tup [.dct recD])) (stOf [])) = enc (.dct recD) ++ enc (.str (cs "c.d.py")) ++ enc (.str (cs "c.d")) ++ enc (flo 500 1) ∧
    attrs1 ["args", "module", "msecs"] (f (recWo 1677903920999999900 none) (.obj 0, recArgs (.str (cs "/a.b/.rc")) (.tup [.dct []])) (stOf [])) = enc (.tup [.dct []]) ++ enc (.str (cs ".rc")) ++ enc (flo 0 1) ∧
    attrs1 ["processName"] (f (recWo 1 (some (.error (.exc "ValueError" [])))) (.obj 0, recArgs .none (.tup [])) (stOf [])) = enc (.str (cs "MainProcess")) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, a1, _, a3, _, _, a5, _⟩ := h (recWo 1500000000 none) (stOf []) 0 (recArgs (.str (cs "/a.b/c.d.py")) (.tup [.dct recD])) (.inr ⟨_, rfl⟩) (.inr (.inr ⟨_, rfl⟩)) (by simp [recWo]) (by simp [recWo])
    obtain ⟨b1, m, b2, b3⟩ := a3 (cs "/a.b/") (cs "c.d.py") rfl (.inr rfl) (by decide)
    have : m = cs "c.d" := stem_one b2 (stem_is _)
    subst this
    unfold attrs1; simp only [List.flatMap_cons, List.flatMap_nil]; erw [a1 recD rfl (by simp [recD]), b1, b3, a5, show msOf 1500000000 = 500 by decide +kernel]; rfl
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, a1, a3, _, _, a5, _⟩ := h (recWo 1677903920999999900 none) (stOf []) 0 (recArgs (.str (cs "/a.b/.rc")) (.tup [.dct []])) (.inr ⟨_, rfl⟩) (.inr (.inr ⟨_, rfl⟩)) (by simp [recWo]) (by simp [recWo])
    obtain ⟨b1, m, b2, b3⟩ := a3 (cs "/a.b/") (cs ".rc") rfl (.inr rfl) (by decide)
    have : m = cs ".rc" := stem_one b2 (stem_is _)
    subst this
    unfold attrs1; simp only [List.flatMap_cons, List.flatMap_nil]; erw [a1 (by rintro ⟨d, e, n⟩; simp [recArgs] at e; first | exact n e | exact n e.symm), b3, a5, show msOf 1677903920999999900 = 0 by decide +kernel]; rfl
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, a, _⟩ := h (recWo 1 (some (.error (.exc "ValueError" [])))) (stOf []) 0 (recArgs .none (.tup [])) (.inr ⟨_, rfl⟩) (.inl rfl) (by rintro e ⟨⟩; rfl) (by simp [recWo])
    unfold attrs1; simp only [List.flatMap_cons, List.flatMap_nil]; erw [a]; rfl
/-- 999 kept when the seconds were rounded up; a tuple of an empty dict replaced too; the name up to the first dot; the whole path as the name; microseconds; the exception of the process module as None -/
theorem rec_wrong : ¬RecordLaw (fun w a => do Lg.recordInit (Wrec w) a; setV "msecs" a.1 (flo (w.ct / 1000000 % 1000 : Nat) 1)) ∧
    ¬RecordLaw (fun w a => do Lg.recordInit (Wrec w) a; match a.2.args with | .tup [v] => setV "args" a.1 v | _ => pure ()) ∧
    ¬RecordLaw (fun w a => do Lg.recordInit (Wrec w) a; match ← attrV "filename" a.1 with | .str t => setV "module" a.1 (.str (t.takeWhile (· != 46))) | _ => pure ()) ∧
    ¬RecordLaw (fun w a => do Lg.recordInit (Wrec w) a; setV "filename" a.1 a.2.pathname) ∧ ¬RecordLaw (fun w a => do Lg.recordInit (Wrec w) a; setV "msecs" a.1 (flo (w.ct / 1000 % 1000000 : Nat) 1)) ∧
    ¬RecordLaw (fun w a => do Lg.recordInit (Wrec w) a; match w.pname with | some (.error _) => setV "processName" a.1 .none | _ => pure ()) :=
  ⟨fun h => no (rec_at h).2.1, fun h => no (rec_at h).2.1, fun h => no (rec_at h).1, fun h => no (rec_at h).1, fun h => no (rec_at h).1, fun h => no (rec_at h).2.2⟩
end PyLean.TextLibs.Rt
