import PyLean.TextLibs.Rt.Opt2

/-! Wrong functions for the laws of Opt2.lean, each with actual values for which its result is another one -/

set_option linter.unusedVariables false
set_option maxRecDepth 100000
namespace PyLean.TextLibs.Rt

open PyLean PyLean.TextLibs.Sh PyLean.TextLibs.Op
open PyLean.CoreLibs.Cli (raise tryX cs bind_run pure_run raise_run)

local macro "no" h:term : term => `(absurd $h (by decide +kernel))
/-- A parser with `-h, --help`, as every parser has it, and a group with the option `-f`, `--file` that takes a FILE; the formatter is that of every parser -/
def helpful (w top : Int) (first : V) : St := stOf [(1, "_short_opts", .lst [.str (cs "-h")]), (1, "_long_opts", .lst [.str (cs "--help")]), (1, "type", .none), (1, "metavar", .none), (1, "dest", .none),
  (2, "_short_opts", .lst [.str (cs "-f")]), (2, "_long_opts", .lst [.str (cs "--file")]), (2, "type", .str (cs "string")), (2, "metavar", .none), (2, "dest", .str (cs "file")),
  (0, "_short_opt_fmt", .str (cs "%s %s")), (0, "_long_opt_fmt", .str (cs "%s=%s")), (0, "short_first", first), (0, "option_strings", .obj 4), (4, "[]", .dct []), (0, "current_indent", .int 0), (0, "indent_increment", .int 2), (0, "level", .int 0),
  (0, "width", .int w), (0, "max_help_position", .int top), (3, "option_list", .lst [.obj 1]), (3, "option_groups", .lst [.obj 5]), (5, "option_list", .lst [.obj 2])]
theorem shows_h (w top : Int) : Shows 9 (helpful w top (.int 1)).heap 0 1 (cs "-h, --help") :=
  ⟨[cs "-h"], [cs "--help"], none, none, cs " ", cs "=", [], .int 1, by decide, by decide, by decide, by decide, by simp, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp, by decide⟩
theorem shows_f (w top : Int) : Shows 9 (helpful w top (.int 1)).heap 0 2 (cs "-f FILE, --file=FILE") :=
  ⟨[cs "-f"], [cs "--file"], some (cs "string"), none, cs " ", cs "=", cs "FILE", .int 1, by decide, by decide, by decide, by decide, by simp, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => .inr ⟨rfl, cs "file", by decide, rfl, by decide⟩, by decide⟩
theorem titles_h {f : Nat → G2} (h : TitlesLaw f) : gave (see (f 9 (.obj 0, .obj 1) (helpful 80 24 (.int 1)))) = 0 :: enc (.str (cs "-h, --help")) := by rw [h _ _ _ _ _ (shows_h 80 24)]; rfl
theorem titles_f {f : Nat → G2} (h : TitlesLaw f) : gave (see (f 9 (.obj 0, .obj 2) (helpful 80 24 (.int 1)))) = 0 :: enc (.str (cs "-f FILE, --file=FILE")) := by rw [h _ _ _ _ _ (shows_f 80 24)]; rfl
/-- The short ones first only for `short_first is True`; the dest is read though the option takes no value; the dest as it is; the format of the long ones for the short ones too; no space behind the comma. -/
theorem titles_wrong : ¬TitlesLaw (fun n (k, o) => do let v ← Ws.attr "short_first" k; Ws.setattr "short_first" k (.bool (sameV v (.bool true))); optionStrings Ws n (k, o)) ∧
    ¬TitlesLaw (fun n (k, o) => do let m ← Ws.attr "metavar" o; let _ ← (if (← Ws.truth m) = true then pure m else do Ws.call "_.upper()" [← Ws.attr "dest" o] : Mv V); optionStrings Ws n (k, o)) ∧
    ¬TitlesLaw (fun n (k, o) => do Ws.setattr "metavar" o (← Ws.attr "dest" o); optionStrings Ws n (k, o)) ∧
    ¬TitlesLaw (fun n (k, o) => do Ws.setattr "_short_opt_fmt" k (← Ws.attr "_long_opt_fmt" k); optionStrings Ws n (k, o)) ∧
    ¬TitlesLaw (fun n a => do match ← optionStrings Ws n a with | .str t => return .str (replaceT (cs ", ") (cs ",") 99 t) | v => return v) :=
  ⟨fun h => no titles_h h, fun h => no titles_h h, fun h => no titles_f h, fun h => no titles_f h, fun h => no titles_h h⟩

theorem store_at {f : Nat → V × V → Mv Unit} (h : StoreLaw f) (w top : Int) : left 0 "help_position" (see (f 9 (.obj 0, .obj 3) (helpful w top (.int 1)))) = some (enc (.int (min 26 top))) ∧ left 0 "help_width" (see (f 9 (.obj 0, .obj 3) (helpful w top (.int 1)))) = some (enc (.int (max (w - min 26 top) 11))) ∧
    ∃ D, (see (f 9 (.obj 0, .obj 3) (helpful w top (.int 1)))).2 4 "[]" = some (.dct D) ∧ dictGet 1 D = some (.str (cs "-h, --help")) ∧ dictGet 2 D = some (.str (cs "-f FILE, --file=FILE")) := by
  obtain ⟨H, D, e, q, h1, h2, h3, _, h5, h6, h7, h8, _⟩ := h (helpful w top (.int 1)) 0 3 4 9 0 2 0 w top [] [1] [(5, [2])] (fun o => if o = 1 then cs "-h, --help" else cs "-f FILE, --file=FILE") rfl rfl (by simp; rfl) (by decide) (by decide)
    (by intro o m; simp at m; rcases m with rfl | rfl; exact shows_h w top; exact shows_f w top) rfl rfl rfl rfl rfl rfl rfl
  have he : e = 24 := by
    obtain ⟨g1, g2, g3⟩ := h5
    have x := g2 24 (by simp [cs]); simp [cs] at g3; omega
  subst he
  have hq : q = min 26 top := by omega
  subst hq
  rw [h1]; refine ⟨by simp only [left, h6, Option.map_some], ?_, D, h2, h3 1 (by simp), h3 2 (by simp)⟩
  simp only [left, h8, Option.map_some]; congr 3; split <;> omega
/-- The indent is forgotten; `max_help_position` is not looked at; the width can be less than 11; only the greatest of the parser's own options counts. -/
theorem store_wrong : ¬StoreLaw (fun n (k, p) => do W0.setattr "indent_increment" k (.int 0); storeStrings (Wg n) n (k, p); W0.setattr "indent_increment" k (.int 2)) ∧
    ¬StoreLaw (fun n (k, p) => do let t ← W0.attr "max_help_position" k; W0.setattr "max_help_position" k (.int 999); storeStrings (Wg n) n (k, p); W0.setattr "max_help_position" k t) ∧
    ¬StoreLaw (fun n (k, p) => do storeStrings (Wg n) n (k, p); W0.setattr "help_width" k (← W0.call "_ - _" [← W0.attr "width" k, ← W0.attr "help_position" k])) ∧
    ¬StoreLaw (fun n (k, p) => do let g ← W0.attr "option_groups" p; W0.setattr "option_groups" p (.lst []); storeStrings (Wg n) n (k, p); W0.setattr "option_groups" p g) :=
  ⟨fun h => no (store_at h 80 40).1, fun h => no (store_at h 80 24).1, fun h => no (store_at h 30 24).2.1, fun h => no (store_at h 80 40).1⟩
end PyLean.TextLibs.Rt
