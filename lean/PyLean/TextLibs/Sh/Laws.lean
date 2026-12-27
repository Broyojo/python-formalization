import PyLean.TextLibs.Sh.CopySpec
import PyLean.TextLibs.Sh.TreeSpec
import PyLean.TextLibs.Sh.ArchSpec

/-! What `which` finds. The laws of the copies, `rmtree` and `move` are in Fs/Laws.lean. -/

namespace PyLean.TextLibs.Sh

open PyLean
open PyLean.CoreLibs.Cli (raise tryX finallyX Tries tries_ok tries_error tries_congr cs)

section
variable {U O α β : Type}

theorem tries_of {m : M U O α} {s : U} {k : α → U → Prop} {h : O → U → Prop} (H : ∀ a s', m s = (.ok a, s') → k a s') (E : ∀ e s', m s = (.error e, s') → h e s') : Tries (m s) k h := by
  rcases x : m s with ⟨e | a, s'⟩
  · rw [tries_error]; exact E e s' x
  · rw [tries_ok]; exact H a s' x
/-- A step that gives a value -/
theorem tries_step {m : M U O α} {s s' : U} {a : α} {k : α → U → Prop} {h : O → U → Prop} (H : m s = (.ok a, s')) (K : k a s') : Tries (m s) k h := by rw [H, tries_ok]; exact K

/-! ### which -/

/-- A world that does not change, with directories, names and access as functions -/
structure Fixed (W : World U O) (mode : O) (norm : O → O) (join : O → O → O) (good : O → Bool) (s : U) : Prop where
  norms : ∀ d, W.call "os.path.normcase(_)" [d] s = (.ok (norm d), s)
  joins : ∀ d f, W.call "os.path.join(_, _)" [d, f] s = (.ok (join d f), s)
  goods : ∀ p, ∃ x, W.call "_access_check(_, _)" [p, mode] s = (.ok x, s) ∧ W.truth x s = (.ok (good p), s)
  same : ∀ a b, W.same (norm a) (norm b) = true → ∀ f, good (join a f) = good (join b f)
theorem seek_find (W : World U O) (mode : O) (norm : O → O) (join : O → O → O) (good : O → Bool) (s : U) (h : Fixed W mode norm join good s) (d : O) : ∀ files, (seekX (fun (_ : Unit) f => do
    let name ← W.call "os.path.join(_, _)" [d, f]
    if (← asks W "_access_check(_, _)" [name, mode]) = true then return .inr name else return .inl ()) files () : M U O (Option O)) s = (.ok ((files.map (join d)).find? good), s)
  | [] => rfl
  | f :: r => by
    obtain ⟨x, h1, h2⟩ := h.goods (join d f)
    have := seek_find W mode norm join good s h d r
    unfold seekX; simp only [asks, PyLean.CoreLibs.Cli.bind_run, h.joins, h1, h2, List.map_cons, List.find?_cons]
    cases good (join d f)
    · simp only [Bool.false_eq_true, ite_false, PyLean.CoreLibs.Cli.pure_run]; exact this
    · rfl
theorem search_run (W : World U O) (mode : O) (norm : O → O) (join : O → O → O) (good : O → Bool) (s : U) (h : Fixed W mode norm join good s) (files seen : List O) (d : O) :
    search W mode files seen d s = (.ok (if seen.any (W.same (norm d)) = true then .inl seen else match (files.map (join d)).find? good with | some p => .inr p | none => .inl (norm d :: seen)), s) := by
  unfold search; simp only [PyLean.CoreLibs.Cli.bind_run, h.norms]
  by_cases c : seen.any (W.same (norm d)) = true
  · rw [ite_eq_left c, ite_eq_left c]; rfl
  · rw [ite_eq_right c, ite_eq_right c, PyLean.CoreLibs.Cli.bind_run, seek_find W mode norm join good s h d files]
    cases (files.map (join d)).find? good <;> rfl
/-- The loop finds the first path in the order of the directories, and in each of the names, that passes the check. That a directory is not searched again does not matter. -/
theorem search_first (W : World U O) (mode : O) (norm : O → O) (join : O → O → O) (good : O → Bool) (s : U) (h : Fixed W mode norm join good s) (files : List O) : ∀ (dirs seen : List O),
    (∀ n ∈ seen, ∃ d, n = norm d ∧ (files.map (join d)).find? good = none) → seekX (search W mode files) dirs seen s = (.ok ((dirs.flatMap fun d => files.map (join d)).find? good), s)
  | [], _, _ => rfl
  | d :: r, seen, hs => by
    unfold seekX; simp only [PyLean.CoreLibs.Cli.bind_run, search_run W mode norm join good s h files seen d, List.flatMap_cons, List.find?_append]
    by_cases c : seen.any (W.same (norm d)) = true
    · obtain ⟨n, hn, e⟩ := List.any_eq_true.1 c
      obtain ⟨d', rfl, e'⟩ := hs n hn
      have : (files.map (join d)).find? good = none := by
        rw [List.find?_eq_none] at e' ⊢; intro x hx; obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hx
        rw [h.same d d' e f]; exact e' _ (List.mem_map_of_mem hf)
      rw [ite_eq_left c, this, Option.none_or]
      exact search_first W mode norm join good s h files r seen hs
    · rw [ite_eq_right c]
      rcases x : (files.map (join d)).find? good with _ | p
      · rw [Option.none_or]
        refine search_first W mode norm join good s h files r _ fun n hn => ?_
        rcases List.mem_cons.1 hn with rfl | hn
        · exact ⟨d, rfl, x⟩
        · exact hs n hn
      · rfl
/-- `which` gives the first path that passes, or None: for the directories and names that it takes from its arguments. -/
theorem which_first (W : World U O) (cmd mode path dir name pr : O) (bytes : Bool) (dirs files : List O) (norm : O → O) (join : O → O → O) (good : O → Bool) (s : U) (h : Fixed W mode norm join good s)
    (h1 : W.test "isinstance(_, bytes)" [cmd] s = (.ok bytes, s)) (h2 : W.call "os.path.split(_)" [cmd] s = (.ok pr, s)) (h3 : W.pair pr s = (.ok (dir, name), s)) (h4 : dirsOf W bytes dir name mode path s = (.ok (some dirs), s))
    (h5 : filesOf W bytes name mode s = (.ok files, s)) : which W cmd mode path s = (.ok (((dirs.flatMap fun d => files.map (join d)).find? good).getD W.none), s) := by
  unfold which
  simp only [PyLean.CoreLibs.Cli.bind_run, h1, h2, h3, h4, h5, search_first W mode norm join good s h files dirs [] (fun _ h => nomatch h)]; rfl
end
end PyLean.TextLibs.Sh
