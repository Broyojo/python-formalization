import PyLean.TextLibs.Rt.Flush
import PyLean.TextLibs.Rt.TimeWrong

/-! Wrong functions for the law of Flush.lean -/

set_option linter.unusedVariables false
set_option maxRecDepth 100000
namespace PyLean.TextLibs.Rt

open PyLean PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (raise tryX cs)

local macro "no" h:term : term => `(absurd $h (by decide +kernel))
def azW : FlW := ⟨fun c => decide (97 ≤ c ∧ c ≤ 122), rfl, rfl, fun _ _ => none⟩
def flSt (xs : List T) (strip seen : Bool) (keep : List Bool) (pend : V) : St := stOf [(0, "_data", .obj 1), (1, "[]", .lst (xs.map .str)), (0, "_strip_text", .bool strip), (0, "_preserve_space", .lst (keep.map .bool)), (0, "_pending_start", pend), (0, "_root_seen", .bool seen), (7, "log", .lst [])]
def seenF (r : Except V Unit × St) : List Nat := (match r.2.heap 7 "log" with | some v => enc v | none => []) ++ (match r.2.heap 0 "_pending_start" with | some v => enc v | none => [])
theorem fl_at {f : FlW → V × Option V → Mv Unit} (h : FlushLaw f) :
    seenF (f azW (.obj 0, none) (flSt [cs " a", cs "<\n"] true true [false] .none)) = enc (.lst [.tup [.str (cs "write"), .str (cs "a&lt;")]]) ++ enc .none ∧
    seenF (f azW (.obj 0, none) (flSt [cs " a "] true true [false, true] .none)) = enc (.lst [.tup [.str (cs "write"), .str (cs " a ")]]) ++ enc .none ∧
    seenF (f azW (.obj 0, none) (flSt [cs "p:", cs "n"] false true [false] (.tup [.int 1]))) = enc (.lst [.tup [.str (cs "start"), .tup [.int 1], .str (cs "p:n")]]) ++ enc .none ∧
    seenF (f azW (.obj 0, none) (flSt [cs "a:b:c"] false false [false] (.tup [.int 1]))) = enc (.lst [.tup [.str (cs "start"), .tup [.int 1], .none], .tup [.str (cs "write"), .str (cs "a:b:c")]]) ++ enc .none ∧
    seenF (f azW (.obj 0, none) (flSt [cs "a"] false false [false] .none)) = enc (.lst []) ++ enc .none := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨_, a, _, _, b⟩ := h azW (flSt [cs " a", cs "<\n"] true true [false] .none) 0 1 [cs " a", cs "<\n"] true true [] false none [] (cs "a<") (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl (trim_is _)
    unfold seenF; rw [a, b]; rfl
  · obtain ⟨_, a, _, _, b⟩ := h azW (flSt [cs " a "] true true [false, true] .none) 0 1 [cs " a "] true true [false] true none [] (cs " a ") (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl
    unfold seenF; rw [a, b]; rfl
  · obtain ⟨_, a, _, b, _⟩ := h azW (flSt [cs "p:", cs "n"] false true [false] (.tup [.int 1])) 0 1 [cs "p:", cs "n"] false true [] false (some [.int 1]) [] (cs "p:n") (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl
    unfold seenF; rw [a, (b ((words_iff azW _).1 (by decide))).2]; rfl
  · obtain ⟨_, a, _, _, b⟩ := h azW (flSt [cs "a:b:c"] false false [false] (.tup [.int 1])) 0 1 [cs "a:b:c"] false false [] false (some [.int 1]) [] (cs "a:b:c") (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl
    unfold seenF; rw [a, (b fun x => absurd ((words_iff azW _).2 x) (by decide)).2]; rfl
  · obtain ⟨_, a, _, _, b⟩ := h azW (flSt [cs "a"] false false [false] .none) 0 1 [cs "a"] false false [] false none [] (cs "a") (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl
    unfold seenF; rw [a, b]; rfl
def Wf2 (w : FlW) (t : Tbl) : World St V := vW (also t (also (flT w) base)) cmps
/-- White space goes only on the right; the setting of the outermost element counts; a text with a second colon counts as a name; the escapes are left out; the text is written though the root has not been seen -/
theorem fl_wrong : ¬FlushLaw (fun w => Et.c14nFlush (Wf2 w fun n a => match n, a with | "_.strip(_)", [.str t, _] => some (pure (.str (t.reverse.dropWhile isWs).reverse)) | _, _ => none)) ∧
    ¬FlushLaw (fun w => Et.c14nFlush (Wf2 w fun n a => match n, a with | "_[-1]", [.lst (v :: _)] => some (pure v) | _, _ => none)) ∧
    ¬FlushLaw (fun w => Et.c14nFlush (Wf2 w fun n a => match n, a with | "_looks_like_prefix_name(_)", [.str t] => some (pure (.bool (t.contains 58))) | _, _ => none)) ∧
    ¬FlushLaw (fun w => Et.c14nFlush (Wf2 w fun n a => match n, a with | "_escape_cdata_c14n(_)", [v] => some (pure v) | _, _ => none)) ∧
    ¬FlushLaw (fun w a => do setV "_root_seen" a.1 (.bool true); Et.c14nFlush (Wfl w) a) :=
  ⟨fun h => no (fl_at h).1, fun h => no (fl_at h).2.1, fun h => no (fl_at h).2.2.2.1, fun h => no (fl_at h).1, fun h => no (fl_at h).2.2.2.2⟩
end PyLean.TextLibs.Rt
