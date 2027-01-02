import PyLean.CoreLibs.Pcf.Proofs

/-! Wrong functions that the laws of Python/pathconfig.c refute, and that the laws leave one answer. -/

namespace PyLean.CoreLibs.Pcf
set_option maxRecDepth 20000
variable {P E O S : Type}

theorem strip_det : ∀ (k k' : Nat) (a b : T), List.replicate k delim ++ a = List.replicate k' delim ++ b → a.head? ≠ some delim → b.head? ≠ some delim → a = b
  | 0, 0, _, _, h, _, _ => h
  | 0, k' + 1, a, b, h, h1, _ => by rw [List.replicate_succ] at h; exact absurd (by rw [show a = _ from h]; rfl) h1
  | k + 1, 0, a, b, h, _, h2 => by rw [List.replicate_succ] at h; exact absurd (by rw [show b = _ from h.symm]; rfl) h2
  | k + 1, k' + 1, a, b, h, h1, h2 => by rw [List.replicate_succ, List.replicate_succ] at h; exact strip_det k k' a b (List.tail_eq_of_cons_eq h) h1 h2
theorem joined_det {l : List T} {t t' : T} (h : Joined l t) (h' : Joined l t') : t = t' := by
  obtain ⟨k, e, n⟩ := h; obtain ⟨k', e', n'⟩ := h'
  have q := congrArg List.reverse (e.symm.trans e')
  rw [List.reverse_append, List.reverse_append, List.reverse_replicate, List.reverse_replicate] at q
  have := strip_det k k' _ _ q (by rwa [List.head?_reverse]) (by rwa [List.head?_reverse])
  exact List.reverse_inj.1 this
theorem update_det {W : World P E O S} {c : Config} {g : Paths P} {s : S} {r r' : Status E × Paths P × S} (h : UpdateSays W c g s r) (h' : UpdateSays W c g s r') : r = r' := by
  unfold UpdateSays at h h'
  generalize stores W _ s = q at h h'
  obtain ⟨l, _ | _, s1⟩ := q
  · exact h.trans h'.symm
  · dsimp only at h h'
    generalize W.malloc _ _ = q at h h'
    obtain ⟨_ | p, s2⟩ := q
    · exact h.trans h'.symm
    · obtain ⟨t, j, e⟩ := h; obtain ⟨t', j', e'⟩ := h'
      rw [e, e', joined_det j j']
theorem sys_det {W : World P E O S} {argv : List T} {s : S} {r r' : Int × Option O × S} (h : SysSays W argv s r) (h' : SysSays W argv s r') : r = r' := by
  cases argv with
  | nil => exact Eq.trans h (Eq.symm h')
  | cons a l =>
    unfold SysSays at h h'
    dsimp only at h h'
    split at h
    · rename_i c; rw [if_pos c] at h'
      generalize W.getcwd 4096 s = q at h h'
      obtain ⟨_ | d, s1⟩ := q <;> exact Eq.trans h (Eq.symm h')
    · rename_i c; rw [if_neg c] at h'
      split at h
      · rename_i c; rw [if_pos c] at h'; exact h.trans h'.symm
      · rename_i c; rw [if_neg c] at h'
        obtain ⟨t, ht, d, hd, e⟩ := h
        obtain ⟨t', ht', d', hd', e'⟩ := h'
        have : t = t' := by
          split at ht
          · rename_i c; rw [if_pos c] at ht'; rw [ht, ht']
          · rename_i c; rw [if_neg c] at ht'; rw [(target_iff _ _ _).1 ht, (target_iff _ _ _).1 ht']
        subst this
        have : d = d' := by rw [(dir_iff _ _).1 hd, (dir_iff _ _).1 hd']
        subst this
        rw [e, e']

/-! A small world: the state is the log, pointers are numbers, objects are texts. -/
abbrev Log := List (Nat × T)
def n0 (p : Option Nat) : Nat := match p with | none => 0 | some p => p + 1
def W0 : World Nat Nat T Log where
  free p s := (1, [n0 p]) :: s
  dup t s := (some (20 + s.length), (2, t) :: s)
  malloc n s := (some (40 + s.length), (3, [n]) :: s)
  setString t s := (none, (4, t) :: s)
  getcwd n s := (some [47, 99, 119, 100], (5, [n]) :: s)
  readlink p n s := ((-1, []), (6, n :: p) :: s)
  realpath p n s := (none, (7, n :: p) :: s)
  fromWide t s := (some t, (8, t) :: s)
/-- No memory for any text -/
def wNone : World Nat Nat T Log := { W0 with dup := fun t s => (none, (2, t) :: s), malloc := fun n s => (none, (3, [n]) :: s), setString := fun t s => (some 7, (4, t) :: s), fromWide := fun t s => (none, (8, t) :: s), getcwd := fun n s => (none, (5, [n]) :: s) }
/-- Each name is a link to this text. -/
def wLink (t : T) : World Nat Nat T Log := { W0 with readlink := fun p n s => (if p.length < 4096 ∧ t.length < 4096 then ((t.length : Int), t) else (-1, []), (6, n :: p) :: s) }
def wReal (t : T) : World Nat Nat T Log := { W0 with realpath := fun p n s => (some t, (7, n :: p) :: s) }
theorem real0 : Real W0 := fun p s h => by have : (0 : Int) < -1 := h; omega
theorem realN : Real wNone := fun p s h => by have : (0 : Int) < -1 := h; omega
theorem realR (t : T) : Real (wReal t) := fun p s h => by have : (0 : Int) < -1 := h; omega
theorem realL (t : T) : Real (wLink t) := fun p s h => by
  by_cases c : p.length < 4096 ∧ t.length < 4096
  · refine ⟨c.1, ?_⟩; show (if _ then _ else _ : Int × T).2.length ≤ 4096; rw [if_pos c]; exact Nat.le_of_lt c.2
  · have h : 0 < (if p.length < 4096 ∧ t.length < 4096 then ((t.length : Int), t) else (-1, [])).1 := h
    rw [if_neg c] at h; have : (0 : Int) < -1 := h; omega
/-- All strings are set; the home is /h. -/
def g0 : Paths Nat := ⟨some (1, [1]), some (2, [2]), some (3, [3]), some (4, [4]), some (5, [5]), some (6, [6]), some (7, [7]), some (8, [47, 104]), 1⟩
def gz : Paths Nat := Paths.zero
def c0 : Config := ⟨none, some [12], none, some [14], none, none, 0, [[97, 58], [98], [58]]⟩
def cz : Config := ⟨none, none, none, none, none, none, 0, []⟩
abbrev F0 : Fns Nat Nat T Log := fns

instance (W : World Nat Nat T Log) (g c s r) : Decidable (ReadSays W g c s r) := by unfold ReadSays; split <;> infer_instance
instance (W : World Nat Nat T Log) (t g s r) : Decidable (SetSays W t g s r) := by unfold SetSays; infer_instance
theorem one_det {W : World Nat Nat T Log} {f : String} {v : Option T} {old : Option (Nat × T)} {set : Option (Nat × T) → Paths Nat} {s : Log} {r r' : End × Paths Nat × Log} (h : OneSays W f v old set s r) (h' : OneSays W f v old set s r') : r = r' := by
  unfold OneSays at h h'
  split at h
  · rename_i c; rw [if_pos c] at h'; exact h.trans h'.symm
  · rename_i c; rw [if_neg c] at h'; revert h h'; rcases W.dup (v.getD []) (W.free (ptr old) s) with ⟨_ | p, s⟩ <;> intro h h' <;> first | exact h.trans h'.symm | exact h'.trans h.symm
theorem update_wrong {F : Fns Nat Nat T Log} (q : Law F) (W : World Nat Nat T Log) (c : Config) (g : Paths Nat) : F.update W c g [] = updateGlobal W c g [] := update_det (q.update W c g []) (update_law W c g [])
theorem sys_wrong {F : Fns Nat Nat T Log} (q : Law F) (W : World Nat Nat T Log) (h : Real W) (argv : List T) : F.sys W argv [] = computeSysPath0 W argv [] := sys_det (q.sys W argv [] h) (sys_law W h argv [])
theorem home_wrong {F : Fns Nat Nat T Log} (q : Law F) (W : World Nat Nat T Log) (v : Option T) (g : Paths Nat) : F.setHome W v g [] = setPythonHome W v g [] := one_det (q.setHome W v g []) (one_law W _ v _ _ [])
theorem name_wrong {F : Fns Nat Nat T Log} (q : Law F) (W : World Nat Nat T Log) (v : Option T) (g : Paths Nat) : F.setName W v g [] = setProgramName W v g [] := one_det (q.setName W v g []) (one_law W _ v _ _ [])

theorem searchPath_wrong1 : ¬ Law { F0 with searchPath := fun g => ptr g.calculated_module_search_path } := fun q => absurd (q.searchPath g0) (by decide +kernel)
theorem searchPath_wrong2 : ¬ Law { F0 with searchPath := fun _ => none } := fun q => absurd (q.searchPath g0) (by decide +kernel)
theorem searchPath_wrong3 : ¬ Law { F0 with searchPath := fun g => match g.module_search_path with | some (p, _ :: _) => some p | _ => none } := fun q => absurd (q.searchPath { gz with module_search_path := some (3, []) }) (by decide +kernel)
theorem getPrefix_wrong1 : ¬ Law { F0 with getPrefix := fun g => ptr g.exec_prefix } := fun q => absurd (q.getPrefix g0) (by decide +kernel)
theorem getPrefix_wrong2 : ¬ Law { F0 with getPrefix := fun _ => none } := fun q => absurd (q.getPrefix g0) (by decide +kernel)
theorem getPrefix_wrong3 : ¬ Law { F0 with getPrefix := fun g => match g.prefix_ with | some (p, _ :: _) => some p | _ => none } := fun q => absurd (q.getPrefix { gz with prefix_ := some (3, []) }) (by decide +kernel)
theorem getExec_wrong1 : ¬ Law { F0 with getExec := fun g => ptr g.prefix_ } := fun q => absurd (q.getExec g0) (by decide +kernel)
theorem getExec_wrong2 : ¬ Law { F0 with getExec := fun _ => none } := fun q => absurd (q.getExec g0) (by decide +kernel)
theorem getExec_wrong3 : ¬ Law { F0 with getExec := fun g => match g.exec_prefix with | some (p, _ :: _) => some p | _ => none } := fun q => absurd (q.getExec { gz with exec_prefix := some (3, []) }) (by decide +kernel)
theorem getFull_wrong1 : ¬ Law { F0 with getFull := fun g => ptr g.program_name } := fun q => absurd (q.getFull g0) (by decide +kernel)
theorem getFull_wrong2 : ¬ Law { F0 with getFull := fun _ => none } := fun q => absurd (q.getFull g0) (by decide +kernel)
theorem getFull_wrong3 : ¬ Law { F0 with getFull := fun g => match g.program_full_path with | some (p, _ :: _) => some p | _ => none } := fun q => absurd (q.getFull { gz with program_full_path := some (3, []) }) (by decide +kernel)
theorem getHome_wrong1 : ¬ Law { F0 with getHome := fun g => ptr g.stdlib_dir } := fun q => absurd (q.getHome g0) (by decide +kernel)
theorem getHome_wrong2 : ¬ Law { F0 with getHome := fun _ => none } := fun q => absurd (q.getHome g0) (by decide +kernel)
theorem getHome_wrong3 : ¬ Law { F0 with getHome := fun g => match g.home with | some (p, _ :: _) => some p | _ => none } := fun q => absurd (q.getHome { gz with home := some (3, []) }) (by decide +kernel)
theorem getName_wrong1 : ¬ Law { F0 with getName := fun g => ptr g.program_full_path } := fun q => absurd (q.getName g0) (by decide +kernel)
theorem getName_wrong2 : ¬ Law { F0 with getName := fun _ => none } := fun q => absurd (q.getName g0) (by decide +kernel)
theorem getName_wrong3 : ¬ Law { F0 with getName := fun g => match g.program_name with | some (p, _ :: _) => some p | _ => none } := fun q => absurd (q.getName { gz with program_name := some (3, []) }) (by decide +kernel)
theorem clear_wrong1 : ¬ Law { F0 with clear := fun W g s => (Paths.zero, W.free (ptr g.home) (W.free (ptr g.program_name) s)) } := fun q => absurd (q.clear W0 g0 []) (by decide +kernel)
theorem clear_wrong2 : ¬ Law { F0 with clear := fun W g s => ({ (clear W g s).1 with is_python_build := g.is_python_build }, (clear W g s).2) } := fun q => absurd (q.clear W0 g0 []) (by decide +kernel)
theorem clear_wrong3 : ¬ Law { F0 with clear := fun W g s => (g, (clear W g s).2) } := fun q => absurd (q.clear W0 g0 []) (by decide +kernel)
theorem clear_wrong4 : ¬ Law { F0 with clear := fun W g s => clear W { g with calculated_module_search_path := none } s } := fun q => absurd (q.clear W0 g0 []) (by decide +kernel)
theorem read_wrong1 : ¬ Law { F0 with read := fun W g c s => readGlobal W g { c with exec_prefix := none } s } := fun q => absurd (q.read W0 g0 c0 []) (by decide +kernel)
theorem read_wrong2 : ¬ Law { F0 with read := fun W g c s => readGlobal W { g with program_full_path := g.program_name } c s } := fun q => absurd (q.read W0 g0 c0 []) (by decide +kernel)
theorem read_wrong3 : ¬ Law { F0 with read := fun W g c s => match readGlobal W g c s with | (r, c', s) => (r, { c' with is_python_build := c.is_python_build }, s) } := fun q => absurd (q.read W0 g0 c0 []) (by decide +kernel)
theorem read_wrong4 : ¬ Law { F0 with read := fun W g c s => match readGlobal W g c s with | (_, c, s) => (.ok, c, s) } := fun q => absurd (q.read wNone g0 c0 []) (by decide +kernel)
theorem read_wrong5 : ¬ Law { F0 with read := fun W g c s => readGlobal { W with setString := fun t s => (none, (W.setString t s).2) } g c s } := fun q => absurd (q.read wNone g0 c0 []) (by decide +kernel)
theorem read_wrong6 : ¬ Law { F0 with read := fun W g c s => match readGlobal W g c s with | (r, c', s) => (r, { c' with is_python_build := g.is_python_build }, s) } := fun q => absurd (q.read W0 g0 { c0 with is_python_build := 2 } []) (by decide +kernel)
theorem update_wrong1 : ¬ Law { F0 with update := fun W c g s => updateGlobal W { c with program_name := none } g s } := fun q => absurd (update_wrong q W0 c0 g0) (by decide +kernel)
theorem update_wrong2 : ¬ Law { F0 with update := fun W c g s => updateGlobal { W with free := fun _ s => s } c g s } := fun q => absurd (update_wrong q W0 c0 g0) (by decide +kernel)
theorem update_wrong3 : ¬ Law { F0 with update := fun W c g s => match updateGlobal W c g s with | (r, g', s) => (r, { g' with calculated_module_search_path := g'.calculated_module_search_path.map fun x => (x.1, joined c.module_search_paths []) }, s) } := fun q => absurd (update_wrong q W0 c0 g0) (by decide +kernel)
theorem update_wrong4 : ¬ Law { F0 with update := fun W c g s => match updateGlobal W c g s with | (r, g', s) => (r, { g' with module_search_path := g.module_search_path }, s) } := fun q => absurd (update_wrong q W0 c0 g0) (by decide +kernel)
theorem update_wrong5 : ¬ Law { F0 with update := fun W c g s => updateGlobal { W with malloc := fun n => W.malloc (n / 4) } c g s } := fun q => absurd (update_wrong q W0 c0 g0) (by decide +kernel)
theorem update_wrong6 : ¬ Law { F0 with update := fun W c g s => match updateGlobal W c g s with | (_, g, s) => (.ok, g, s) } := fun q => absurd (update_wrong q wNone c0 g0) (by decide +kernel)
theorem update_wrong7 : ¬ Law { F0 with update := fun W c g s => match updateGlobal W c g s with | (r, _, s) => (r, g, s) } := fun q => absurd (update_wrong q wNone c0 g0) (by decide +kernel)
theorem update_wrong8 : ¬ Law { F0 with update := fun W c g s => match updateGlobal W c g s with | (r, g', s) => (r, { g' with is_python_build := c.is_python_build }, s) } := fun q => absurd (update_wrong q W0 c0 g0) (by decide +kernel)
theorem oom_wrong1 : ¬ Law { F0 with oom := fun _ => .returns } := fun q => absurd (q.oom "f") (by decide +kernel)
theorem oom_wrong2 : ¬ Law { F0 with oom := fun f => .fatal f "memory allocation failed" } := fun q => absurd (q.oom "f") (by decide +kernel)
theorem oom_wrong3 : ¬ Law { F0 with oom := fun _ => .fatal "path_out_of_memory" "out of memory" } := fun q => absurd (q.oom "f") (by decide +kernel)
theorem setPath_wrong1 : ¬ Law { F0 with setPath := fun W t g s => setPath W t { g with home := none } s } := fun q => absurd (q.setPath W0 [47, 120] g0 []) (by decide +kernel)
theorem setPath_wrong2 : ¬ Law { F0 with setPath := fun W t g s => match setPath W t g s with | (e, g', s) => (e, { g' with calculated_module_search_path := g.calculated_module_search_path }, s) } := fun q => absurd (q.setPath W0 [47, 120] g0 []) (by decide +kernel)
theorem setPath_wrong3 : ¬ Law { F0 with setPath := fun W t g s => match setPath W t g s with | (_, g, s) => (.returns, g, s) } := fun q => absurd (q.setPath wNone [47, 120] g0 []) (by decide +kernel)
theorem setPath_wrong4 : ¬ Law { F0 with setPath := fun W t g s => match setPath W t g s with | (e, g, s) => (e, { g with module_search_path := none }, s) } := fun q => absurd (q.setPath W0 [47, 120] g0 []) (by decide +kernel)
theorem setPath_wrong5 : ¬ Law { F0 with setPath := fun W t g s => setPath W t { g with stdlib_dir := none } s } := fun q => absurd (q.setPath W0 [47, 120] g0 []) (by decide +kernel)
theorem setNull_wrong1 : ¬ Law { F0 with setPath := fun W t g s => setPath W (some (t.getD [])) g s } := fun q => absurd (q.setNull W0 g0 []) (by decide +kernel)
theorem setNull_wrong2 : ¬ Law { F0 with setPath := fun W t g s => match t with | none => (.returns, { g with module_search_path := none }, s) | t => setPath W t g s } := fun q => absurd (q.setNull W0 g0 []) (by decide +kernel)
theorem setNull_wrong3 : ¬ Law { F0 with setPath := fun W t g s => match t with | none => (.returns, g, s) | t => setPath W t g s } := fun q => absurd (q.setNull W0 g0 []) (by decide +kernel)
theorem setHome_wrong1 : ¬ Law { F0 with setHome := fun W v g s => match v with | none => (.returns, g, s) | v => setPythonHome W v g s } := fun q => absurd (home_wrong q W0 none g0) (by decide +kernel)
theorem setHome_wrong2 : ¬ Law { F0 with setHome := fun W v g s => match v with | some [] => (.returns, { g with home := some (9, []) }, s) | v => setPythonHome W v g s } := fun q => absurd (home_wrong q W0 (some []) g0) (by decide +kernel)
theorem setHome_wrong3 : ¬ Law { F0 with setHome := fun W v g s => match setPythonHome W v g s with | (_, g, s) => (.returns, g, s) } := fun q => absurd (home_wrong q wNone (some [47]) g0) (by decide +kernel)
theorem setHome_wrong4 : ¬ Law { F0 with setHome := fun W v g s => setPythonHome W v { g with home := none } s } := fun q => absurd (home_wrong q W0 (some [47]) g0) (by decide +kernel)
theorem setName_wrong1 : ¬ Law { F0 with setName := fun W v g s => match v with | none => (.returns, g, s) | v => setProgramName W v g s } := fun q => absurd (name_wrong q W0 none g0) (by decide +kernel)
theorem setName_wrong2 : ¬ Law { F0 with setName := fun W v g s => match v with | some [] => (.returns, { g with program_name := some (9, []) }, s) | v => setProgramName W v g s } := fun q => absurd (name_wrong q W0 (some []) g0) (by decide +kernel)
theorem setName_wrong3 : ¬ Law { F0 with setName := fun W v g s => match setProgramName W v g s with | (_, g, s) => (.returns, g, s) } := fun q => absurd (name_wrong q wNone (some [47]) g0) (by decide +kernel)
theorem setName_wrong4 : ¬ Law { F0 with setName := fun W v g s => setProgramName W v { g with program_name := none } s } := fun q => absurd (name_wrong q W0 (some [47]) g0) (by decide +kernel)
theorem getPath_wrong1 : ¬ Law { F0 with getPath := fun g => ptr g.module_search_path } := fun q => absurd (q.getPath { gz with calculated_module_search_path := some (1, []) }) (by decide +kernel)
theorem getPath_wrong2 : ¬ Law { F0 with getPath := fun g => ptr g.calculated_module_search_path } := fun q => absurd (q.getPath g0) (by decide +kernel)
theorem getPath_wrong3 : ¬ Law { F0 with getPath := fun g => match g.calculated_module_search_path with | some (p, _) => some p | none => ptr g.module_search_path } := fun q => absurd (q.getPath g0) (by decide +kernel)
theorem stdlib_wrong1 : ¬ Law { F0 with stdlib := fun g => ptr g.stdlib_dir } := fun q => absurd (q.stdlib { gz with stdlib_dir := some (1, []) }) (by decide +kernel)
theorem stdlib_wrong2 : ¬ Law { F0 with stdlib := fun _ => none } := fun q => absurd (q.stdlib g0) (by decide +kernel)
theorem stdlib_wrong3 : ¬ Law { F0 with stdlib := fun g => ptr g.prefix_ } := fun q => absurd (q.stdlib g0) (by decide +kernel)
theorem sys_wrong1 : ¬ Law { F0 with sys := fun W a s => if a = [] then (1, some [], s) else computeSysPath0 W a s } := fun q => absurd (sys_wrong q W0 real0 []) (by decide +kernel)
theorem sys_wrong2 : ¬ Law { F0 with sys := fun W a s => computeSysPath0 W (a.map fun x => if x = [45, 109] then [45, 99] else x) s } := fun q => absurd (sys_wrong q W0 real0 [[45, 109]]) (by decide +kernel)
theorem sys_wrong3 : ¬ Law { F0 with sys := fun W a s => if a = [[45, 99]] then (0, none, s) else computeSysPath0 W a s } := fun q => absurd (sys_wrong q W0 real0 [[45, 99]]) (by decide +kernel)
theorem sys_wrong4 : ¬ Law { F0 with sys := fun W a s => match computeSysPath0 W a s with | (r, o, s) => (r, o.map fun t => t ++ [47], s) } := fun q => absurd (sys_wrong q W0 real0 [[47, 97, 47, 98]]) (by decide +kernel)
theorem sys_wrong5 : ¬ Law { F0 with sys := fun W a s => if a = [[47, 97]] then finish W [] 0 s else computeSysPath0 W a s } := fun q => absurd (sys_wrong q W0 real0 [[47, 97]]) (by decide +kernel)
theorem sys_wrong6 : ¬ Law { F0 with sys := fun W a s => computeSysPath0 { W with readlink := fun p n s => ((0, []), (W.readlink p n s).2) } a s } := fun q => absurd (sys_wrong q (wLink [47, 122, 47, 121]) (realL _) [[47, 97, 47, 98]]) (by decide +kernel)
theorem sys_wrong7 : ¬ Law { F0 with sys := fun W a s => computeSysPath0 { W with readlink := fun p n s => ((W.readlink p n s).1.1, if (W.readlink p n s).1.2.head? = some 47 then (W.readlink p n s).1.2 else 47 :: (W.readlink p n s).1.2) |> fun x => (x, (W.readlink p n s).2) } a s } := fun q => absurd (sys_wrong q (wLink [122, 47, 121]) (realL _) [[47, 97, 47, 98]]) (by decide +kernel)
theorem sys_wrong8 : ¬ Law { F0 with sys := fun W a s => computeSysPath0 { W with realpath := fun p n s => (none, (W.realpath p n s).2) } a s } := fun q => absurd (sys_wrong q (wReal [47, 114, 47, 120]) (realR _) [[47, 97, 47, 98]]) (by decide +kernel)
theorem sys_wrong9 : ¬ Law { F0 with sys := fun W a s => match computeSysPath0 W a s with | (r, o, s) => (if r = -1 then 0 else r, o, s) } := fun q => absurd (sys_wrong q wNone realN [[47, 97, 47, 98]]) (by decide +kernel)
theorem sys_wrong10 : ¬ Law { F0 with sys := fun W a s => match computeSysPath0 W a s with | (r, o, s) => (if r = 0 then -1 else r, o, s) } := fun q => absurd (sys_wrong q wNone realN [[45, 109]]) (by decide +kernel)

end PyLean.CoreLibs.Pcf
