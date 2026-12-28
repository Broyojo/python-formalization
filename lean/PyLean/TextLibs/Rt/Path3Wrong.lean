import PyLean.TextLibs.Rt.Path3
import PyLean.TextLibs.Rt.Norm

/-! Wrong functions for the laws of Path3.lean, each with actual values for which its result is another one -/

set_option linter.unusedVariables false
set_option maxRecDepth 100000
namespace PyLean.TextLibs.Rt

open PyLean PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (raise tryX cs bind_run pure_run raise_run)

local macro "no" h:term : term => `(absurd $h (by decide +kernel))
/-- The parents of `/a/b/c` -/
def abc : St := stOf [(0, "_path", .obj 1), (0, "_drv", .str []), (0, "_root", .str [47]), (0, "_tail", .lst [.str [97], .str [98], .str [99]])]
def item (f : V × V → Mv V) (v : V) : List Nat := gave (see (f (.obj 0, v) abc))
def pathOf (l : List T) : V := pathV (.obj 1) [] [47] l
theorem parents_at {f : V × V → Mv V} (h : ParentsLaw f) : item f (.int 0) = 0 :: enc (pathOf [[97], [98]]) ∧ item f (.int 2) = 0 :: enc (pathOf []) ∧ item f (.int (-1)) = 0 :: enc (pathOf []) ∧ item f (.int 3) = 1 :: enc (.exc "IndexError" [.int 3]) := by
  have w := h abc 0 (.obj 1) [] [47] [[97], [98], [99]] rfl rfl rfl rfl
  unfold item
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := (w.1 [[97], [98]] [[99]] rfl (by simp)).1; rw [show f (.obj 0, .int 0) abc = _ from this]; rfl
  · have := (w.1 [] [[97], [98], [99]] rfl (by simp)).1; rw [show f (.obj 0, .int 2) abc = _ from this]; rfl
  · have := (w.1 [] [[97], [98], [99]] rfl (by simp)).2; rw [show f (.obj 0, .int (-1)) abc = _ from this]; rfl
  · rw [w.2.1 3 (by simp)]; rfl
theorem parents_slice {f : V × V → Mv V} (h : ParentsLaw f) : ∃ l, (f (.obj 0, .clo "slice" [.none, .none, .int (-1)]) abc).1 = .ok (.tup l) ∧ l[0]? = some (pathOf []) := by
  obtain ⟨l, e, g⟩ := (h abc 0 (.obj 1) [] [47] [[97], [98], [99]] rfl rfl rfl rfl).2.2.2 .none .none (.int (-1)) (-1) 2 (-1) (by decide) (.inl rfl) (fun h => absurd h (by decide)) (fun _ => ⟨.inl ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩⟩)
  exact ⟨l, by rw [e], by rw [g 0]; rfl⟩
/-- One part more is taken away; the tail counted from the front; a negative number is not turned round; no IndexError behind the last one; the slice turned round. -/
theorem parents_wrong : ¬ParentsLaw (fun a => do match ← Pl.parentsItem Pp a with | .clo c [p, d, r, .lst t] => return .clo c [p, d, r, .lst t.dropLast] | v => return v) ∧
    ¬ParentsLaw (fun a => match a.2 with | .int i => do let t ← W0.attr "_tail" a.1; let t ← W0.call "_[:_]" [t, .int i]; return .clo "path" [.obj 1, .str [], .str [47], t] | _ => Pl.parentsItem Pp a) ∧
    ¬ParentsLaw (fun a => match a.2 with | .int i => if i < 0 then raise (.exc "IndexError" [.int i]) else Pl.parentsItem Pp a | _ => Pl.parentsItem Pp a) ∧
    ¬ParentsLaw (fun a => match a.2 with | .int i => if 3 ≤ i then Pl.parentsItem Pp (a.1, .int 2) else Pl.parentsItem Pp a | _ => Pl.parentsItem Pp a) ∧
    ¬ParentsLaw (fun a => match a.2 with | .clo "slice" [a', b, .int c] => Pl.parentsItem Pp (a.1, .clo "slice" [a', b, .int (if c < 0 then -c else c)]) | _ => Pl.parentsItem Pp a) := by
  refine ⟨fun h => no (parents_at h).1, fun h => no (parents_at h).2.1, fun h => no (parents_at h).2.2.1, fun h => no (parents_at h).2.2.2, fun h => ?_⟩
  obtain ⟨l, e, g⟩ := parents_slice h
  have : (match (Pl.parentsItem Pp (.obj 0, .clo "slice" [.none, .none, .int 1]) abc).1 with | .ok (.tup (v :: _)) => enc v | _ => []) = enc (pathOf [[97], [98]]) := by decide +kernel
  rw [show Pl.parentsItem Pp (.obj 0, .clo "slice" [.none, .none, .int 1]) abc = (Pl.parentsItem Pp (.obj 0, .clo "slice" [.none, .none, .int 1]) abc) from rfl] at this
  have e : (Pl.parentsItem Pp (.obj 0, .clo "slice" [.none, .none, .int 1]) abc).1 = .ok (.tup l) := e
  rw [e] at this
  cases l with
  | nil => simp at g
  | cons v l => simp at g; subst g; exact absurd (show enc (pathOf []) = enc (pathOf [[97], [98]]) from this) (by decide +kernel)

/-- The path `../b` in the directory `//s/x` -/
def rel : St := stOf [(0, "parser", .name "posixpath"), (0, "_raw_paths", .lst [.str (cs "../b")]), (0, "drive", .str []), (0, "root", .str []), (0, "_tail", .lst [.str (cs ".."), .str (cs "b")])]
def nohome : T → Option T := fun _ => none
theorem absolute_at {f : T → V → Mv V} (h : AbsoluteLaw f) : gave (see (f (cs "//s/x") (.obj 0) rel)) = 0 :: enc (pathV (.obj 0) [] [47, 47] [cs "s", cs "x", cs "..", cs "b"]) := by
  have := h rel 0 [cs "../b"] [] [cs "..", cs "b"] [47, 47] [cs "s", cs "x"] rfl rfl rfl rfl rfl (by decide) (.inr rfl) (by decide)
  rw [show ([47, 47] ++ joined [cs "s", cs "x"]) = cs "//s/x" from rfl] at this; rw [this]; rfl
def absoluteOf (F : List V → Mv V) (w : T) (k : V) : Mv V := do match ← Pl.absolute (Wa w nohome) k with | .clo "path" l => F l | v => return v
/-- `..` is taken away with the name before it; one slash for two; the directory behind the path; the path without the directory. -/
theorem absolute_wrong : ¬AbsoluteLaw (absoluteOf fun | [p, d, r, .lst t] => return .clo "path" [p, d, r, .lst ((fromRight ((strs t).getD [])).2.map .str)] | _ => unmodelled) ∧
    ¬AbsoluteLaw (absoluteOf fun | [p, d, r, t] => return .clo "path" [p, d, .str [47], t] | _ => unmodelled) ∧ ¬AbsoluteLaw (absoluteOf fun | [p, d, r, .lst t] => return .clo "path" [p, d, r, .lst (t.drop 2 ++ t.take 2)] | _ => unmodelled) ∧
    ¬AbsoluteLaw (absoluteOf fun | [p, d, r, _] => do return .clo "path" [p, d, r, ← W0.attr "_tail" p] | _ => unmodelled) :=
  ⟨fun h => no absolute_at h, fun h => no absolute_at h, fun h => no absolute_at h, fun h => no absolute_at h⟩

/-- The path `~u/b` -/
def tilde : St := stOf [(0, "parser", .name "posixpath"), (0, "drive", .str []), (0, "root", .str []), (0, "_tail", .lst [.str (cs "~u"), .str (cs "b")])]
def homes (h : T) : T → Option T := fun u => if u = cs "u" then some h else none
theorem user_at {f : (T → Option T) → V → Mv V} (h : UserLaw f) : gave (see (f (homes (cs "/h/u/")) (.obj 0) tilde)) = 0 :: enc (pathV (.obj 0) [] [47] [cs "h", cs "u", cs "b"]) ∧ gave (see (f (homes (cs "/")) (.obj 0) tilde)) = 0 :: enc (pathV (.obj 0) [] [47] [cs "b"]) ∧
    gave (see (f nohome (.obj 0) tilde)) = 1 :: enc (bad "RuntimeError" (cs "Could not determine home directory.")) := by
  have w := fun home => (h home tilde 0 [] [cs "~u", cs "b"] rfl rfl rfl rfl).2 (cs "u") [cs "b"] rfl rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [(w (homes (cs "/h/u/"))).2.2 [47] (cs "h") [cs "u"] 1 rfl (by decide) (by decide) (.inr (.inl ⟨rfl, .inl (by decide)⟩)) (by decide) (by decide)]; decide
  · rw [(w (homes (cs "/"))).2.1 1 rfl]; rfl
  · rw [(w nohome).1 (.inl rfl)]; rfl
/-- The rest of the path is lost; the home of the running user for any name; the path itself if the directory is not known; `~u` stays before the rest. -/
theorem user_wrong : ¬UserLaw (fun home k => do match ← Pl.expanduser (Wa [] home) k with | .clo c [p, d, r, .lst t] => return .clo c [p, d, r, .lst t.dropLast] | v => return v) ∧ ¬UserLaw (fun home k => Pl.expanduser (Wa [] fun _ => home []) k) ∧
    ¬UserLaw (fun home k => tryX (Pl.expanduser (Wa [] home) k) fun _ => some (pure k)) ∧ ¬UserLaw (fun home k => do match ← Pl.expanduser (Wa [] home) k with | .clo c [p, d, r, .lst t] => return .clo c [p, d, r, .lst (t.dropLast ++ [.str (cs "~u"), .str (cs "b")])] | v => return v) :=
  ⟨fun h => no (user_at h).1, fun h => no (user_at h).1, fun h => no (user_at h).2.2, fun h => no (user_at h).1⟩
end PyLean.TextLibs.Rt
