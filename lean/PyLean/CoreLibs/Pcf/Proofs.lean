import PyLean.CoreLibs.Pcf.Laws

/-! The laws of Python/pathconfig.c hold. -/

namespace PyLean.CoreLibs.Pcf
variable {P E O S : Type} (W : World P E O S)

/-! _PyPathConfig_ReadGlobal() -/
/-- One field -/
def copy1 (src : Option (P × T)) (dst : Option T) (s : S) : Option E × S :=
  match src, dst with | some (_, t), none => W.setString t s | _, _ => (none, s)
theorem copies_cons (src : Option (P × T)) (dst : Option T) (l) (k : Nat) (s : S) :
    copies W ((src, dst) :: l) k s = match copy1 W src dst s with | (some e, s) => (k, some e, s) | (none, s) => copies W l (k + 1) s := by
  cases src with
  | none => rfl
  | some a => cases dst <;> rfl
theorem read1_eq (src : Option (P × T)) (dst : Option T) (set : Option T → Config) (c c' : Config) (s : S) (next : Config → S → Status E × Config × S)
    (h1 : ∀ p t, src = some (p, t) → dst = none → set (some t) = c') (h2 : src = none ∨ dst ≠ none → c = c') :
    read1 W src dst set c s next = match copy1 W src dst s with | (some e, s) => (.exc e, c, s) | (none, s) => next c' s := by
  unfold read1 copy1
  cases src with
  | none => rw [← h2 (.inl rfl)]
  | some a => cases dst with
    | some b => rw [← h2 (.inr (by simp))]
    | none =>
      obtain ⟨p, t⟩ := a
      dsimp only; rw [h1 p t rfl rfl]; rfl
theorem read_law (g : Paths P) (c : Config) (s : S) : ReadSays W g c s (readGlobal W g c s) := by
  have f : ∀ (x : Option T) (y : Option (P × T)), (y = none ∨ x ≠ none) → pick x y = x := by
    intro x y h; cases x with
    | some t => rfl
    | none =>
      rcases h with h | h
      · rw [h]; rfl
      · exact absurd rfl h
  have f' : ∀ (x : Option T) (y : Option (P × T)) p t, y = some (p, t) → x = none → pick x y = some t := by rintro x y p t rfl rfl; rfl
  unfold ReadSays readGlobal
  rw [copies_cons, read1_eq W _ _ _ c (fill g c 1) s _
    (fun p t h1 h2 => by have e := f' c.prefix_ g.prefix_ p t h1 h2; unfold fill; simp [e])
    (fun h => by have e := f c.prefix_ g.prefix_ h; show fill g c 0 = fill g c 1; unfold fill; simp [e])]
  rcases copy1 W g.prefix_ c.prefix_ s with ⟨_ | e, s⟩
  rotate_left
  · rfl
  dsimp only
  rw [copies_cons, read1_eq W _ _ _ _ (fill g c 2) s _
    (fun p t h1 h2 => by have e := f' c.exec_prefix g.exec_prefix p t h1 h2; unfold fill; simp [e])
    (fun h => by have e := f c.exec_prefix g.exec_prefix h; show fill g c 1 = fill g c 2; unfold fill; simp [e])]
  rw [show (fill g c 1).exec_prefix = c.exec_prefix from rfl]
  rcases copy1 W g.exec_prefix c.exec_prefix s with ⟨_ | e, s⟩
  rotate_left
  · rfl
  dsimp only
  rw [copies_cons, read1_eq W _ _ _ _ (fill g c 3) s _
    (fun p t h1 h2 => by have e := f' c.stdlib_dir g.stdlib_dir p t h1 h2; unfold fill; simp [e])
    (fun h => by have e := f c.stdlib_dir g.stdlib_dir h; show fill g c 2 = fill g c 3; unfold fill; simp [e])]
  rw [show (fill g c 2).stdlib_dir = c.stdlib_dir from rfl]
  rcases copy1 W g.stdlib_dir c.stdlib_dir s with ⟨_ | e, s⟩
  rotate_left
  · rfl
  dsimp only
  rw [copies_cons, read1_eq W _ _ _ _ (fill g c 4) s _
    (fun p t h1 h2 => by have e := f' c.program_name g.program_name p t h1 h2; unfold fill; simp [e])
    (fun h => by have e := f c.program_name g.program_name h; show fill g c 3 = fill g c 4; unfold fill; simp [e])]
  rw [show (fill g c 3).program_name = c.program_name from rfl]
  rcases copy1 W g.program_name c.program_name s with ⟨_ | e, s⟩
  rotate_left
  · rfl
  dsimp only
  rw [copies_cons, read1_eq W _ _ _ _ (fill g c 5) s _
    (fun p t h1 h2 => by have e := f' c.home g.home p t h1 h2; unfold fill; simp [e])
    (fun h => by have e := f c.home g.home h; show fill g c 4 = fill g c 5; unfold fill; simp [e])]
  rw [show (fill g c 4).home = c.home from rfl]
  rcases copy1 W g.home c.home s with ⟨_ | e, s⟩
  rotate_left
  · rfl
  dsimp only
  rw [copies_cons, read1_eq W _ _ _ _ (fill g c 6) s _
    (fun p t h1 h2 => by have e := f' c.executable g.program_full_path p t h1 h2; unfold fill; simp [e])
    (fun h => by have e := f c.executable g.program_full_path h; show fill g c 5 = fill g c 6; unfold fill; simp [e])]
  rw [show (fill g c 5).executable = c.executable from rfl]
  rcases copy1 W g.program_full_path c.executable s with ⟨_ | e, s⟩
  rotate_left
  · rfl
  dsimp only [copies]
  rw [show (fill g c 6).is_python_build = c.is_python_build from rfl]
  by_cases h1 : 0 ≤ g.is_python_build <;> by_cases h2 : c.is_python_build ≤ 0 <;> simp [h1, h2, fill]

/-! _PyPathConfig_UpdateGlobal() -/
/-- One field: the new value and whether there was memory -/
def store1 (src : Option T) (old : Option (P × T)) (s : S) : Option (P × T) × Bool × S :=
  match src with
  | none => (old, true, s)
  | some t => match W.dup t (W.free (ptr old) s) with | (none, s) => (none, false, s) | (some p, s) => (some (p, t), true, s)
theorem stores_cons (src : Option T) (old : Option (P × T)) (l) (s : S) :
    stores W ((src, old) :: l) s = match store1 W src old s with | (x, false, s) => ([x], false, s) | (x, true, s) => (x :: (stores W l s).1, (stores W l s).2) := by
  cases src with
  | none => rfl
  | some t =>
    have e : stores W ((some t, old) :: l) s = (match W.dup t (W.free (ptr old) s) with | (none, s) => ([none], false, s) | (some p, s) => (some (p, t) :: (stores W l s).1, (stores W l s).2)) := rfl
    rw [e]; unfold store1; dsimp only; rcases W.dup t (W.free (ptr old) s) with ⟨_ | p, s⟩ <;> rfl
theorem update1_eq (src : Option T) (old : Option (P × T)) (set : Option (P × T) → Paths P) (g : Paths P) (s : S) (next : Paths P → S → Status E × Paths P × S) (h : set old = g) :
    update1 W src old set g s next = match store1 W src old s with | (x, false, s) => (.noMemory "_PyPathConfig_UpdateGlobal", set x, s) | (x, true, s) => next (set x) s := by
  unfold update1 store1
  cases src with
  | none => dsimp only; rw [h]
  | some t => dsimp only; rcases W.dup t (W.free (ptr old) s) with ⟨_ | p, s⟩ <;> rfl

theorem strip_eq : ∀ t : T, ∃ k, t = List.replicate k delim ++ strip t ∧ (strip t).head? ≠ some delim
  | [] => ⟨0, rfl, by simp [strip]⟩
  | c :: t => by
    unfold strip; split
    · rename_i h; obtain ⟨k, h1, h2⟩ := strip_eq t
      exact ⟨k + 1, by rw [List.replicate_succ, List.cons_append, ← h1, h], h2⟩
    · rename_i h; exact ⟨0, rfl, by simpa using h⟩
theorem joined_eq : ∀ (l : List T) (p : T), joined l p = p ++ l.flatMap fun x => x ++ [delim]
  | [], p => by simp [joined]
  | x :: l, p => by rw [joined, joined_eq l]; simp
theorem joined_law (l : List T) : Joined l (strip (joined l []).reverse).reverse := by
  obtain ⟨k, h1, h2⟩ := strip_eq (joined l []).reverse
  refine ⟨k, ?_, by rwa [List.getLast?_reverse]⟩
  have := congrArg List.reverse h1
  rw [List.reverse_reverse, joined_eq, List.nil_append, List.reverse_append, List.reverse_replicate] at this
  rw [joined_eq, List.nil_append]; exact this
theorem cch_eq (l : List T) : ∀ n, l.foldl (fun cch item => cch + (1 + item.length)) n = (l.map fun p => p.length + 1).sum + n := by
  induction l with
  | nil => intro n; simp
  | cons x l ih => intro n; rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]; omega

theorem update_law (c : Config) (g : Paths P) (s : S) : UpdateSays W c g s (updateGlobal W c g s) := by
  unfold UpdateSays updateGlobal
  rw [stores_cons, update1_eq W _ _ _ _ _ _ rfl]
  rcases store1 W c.prefix_ g.prefix_ s with ⟨x1, _ | _, s⟩
  · rfl
  dsimp only
  rw [stores_cons, update1_eq W _ _ _ _ _ _ rfl]
  rcases store1 W c.exec_prefix g.exec_prefix s with ⟨x2, _ | _, s⟩
  · rfl
  dsimp only
  rw [stores_cons, update1_eq W _ _ _ _ _ _ rfl]
  rcases store1 W c.stdlib_dir g.stdlib_dir s with ⟨x3, _ | _, s⟩
  · rfl
  dsimp only
  rw [stores_cons, update1_eq W _ _ _ _ _ _ rfl]
  rcases store1 W c.program_name g.program_name s with ⟨x4, _ | _, s⟩
  · rfl
  dsimp only
  rw [stores_cons, update1_eq W _ _ _ _ _ _ rfl]
  rcases store1 W c.home g.home s with ⟨x5, _ | _, s⟩
  · rfl
  dsimp only
  rw [stores_cons, update1_eq W _ _ _ _ _ _ rfl]
  rcases store1 W c.executable g.program_full_path s with ⟨x6, _ | _, s⟩
  · rfl
  dsimp only [stores, frees, List.foldl]
  rw [cch_eq]
  by_cases hb : 0 < c.is_python_build
  · have hb' : c.is_python_build > 0 := hb
    simp only [hb, hb', if_true]
    rcases W.malloc _ _ with ⟨_ | p, s⟩
    · rfl
    · exact ⟨_, joined_law _, rfl⟩
  · have hb' : ¬c.is_python_build > 0 := hb
    simp only [hb, hb', if_false]
    rcases W.malloc _ _ with ⟨_ | p, s⟩
    · rfl
    · exact ⟨_, joined_law _, rfl⟩

/-! sys.path[0] -/
theorem rchr_none : ∀ {t : T}, rchr t = none → sep ∉ t
  | [], _ => by simp
  | c :: t, h => by
    unfold rchr at h
    cases e : rchr t with
    | some n => rw [e] at h; cases h
    | none => rw [e] at h; dsimp only at h; split at h
              · cases h
              · rename_i hc; rw [List.mem_cons, not_or]; exact ⟨fun h => hc h.symm, rchr_none e⟩
theorem rchr_some : ∀ {t : T} {n : Nat}, rchr t = some n → t = t.take n ++ sep :: t.drop (n + 1) ∧ sep ∉ t.drop (n + 1)
  | [], _, h => by cases h
  | c :: t, n, h => by
    unfold rchr at h
    cases e : rchr t with
    | some m => rw [e] at h; cases h; have k := rchr_some e; exact ⟨by rw [List.take_succ_cons, List.drop_succ_cons, List.cons_append, ← k.1], k.2⟩
    | none => rw [e] at h; dsimp only at h; split at h
              · rename_i hc; cases h; subst hc; exact ⟨rfl, rchr_none e⟩
              · cases h
theorem rchr_app {a b : T} (h : sep ∉ b) : rchr (a ++ sep :: b) = some a.length := by
  have hb : rchr b = none := by
    cases e : rchr b with
    | none => rfl
    | some n => exact absurd (by rw [(rchr_some e).1]; simp) h
  induction a with
  | nil => show rchr (sep :: b) = _; unfold rchr; rw [hb]; rfl
  | cons c a ih => show rchr (c :: (a ++ sep :: b)) = _; unfold rchr; rw [ih]; rfl
theorem rchr_not {t : T} (h : sep ∉ t) : rchr t = none := by
  cases e : rchr t with
  | none => rfl
  | some n => exact absurd (by rw [(rchr_some e).1]; simp) h

/-- The directory and the target, computed -/
def dirOf (t : T) : T := match rchr t with | none => [] | some 0 => [sep] | some (n + 1) => t.take (n + 1)
theorem dir_iff (t d : T) : Dir t d ↔ d = dirOf t := by
  unfold Dir dirOf
  constructor
  · rintro (⟨h, rfl⟩ | ⟨a, b, rfl, h, rfl⟩)
    · rw [rchr_not h]
    · rw [rchr_app h]; cases a with
      | nil => rfl
      | cons c a => rw [if_neg (by simp)]; show c :: a = (c :: a ++ sep :: b).take (c :: a).length; rw [List.take_left]
  · rintro rfl
    cases e : rchr t with
    | none => exact .inl ⟨rchr_none e, rfl⟩
    | some n =>
      have k := rchr_some e
      refine .inr ⟨t.take n, t.drop (n + 1), k.1, k.2, ?_⟩
      cases n with
      | zero => rfl
      | succ n =>
        have : t ≠ [] := fun h => by rw [h] at e; cases e
        cases t with
        | nil => exact absurd rfl this
        | cons c t => simp
def targetOf (name link : T) : T :=
  if link.head? = some sep then link else if sep ∉ link then name else match rchr name with | none => link | some n => name.take n ++ sep :: link
theorem target_iff (name link t : T) : Target name link t ↔ t = targetOf name link := by
  unfold Target targetOf
  split
  · exact Iff.rfl
  · split
    · exact Iff.rfl
    · constructor
      · rintro (⟨h, rfl⟩ | ⟨a, b, rfl, h, rfl⟩)
        · rw [rchr_not h]
        · rw [rchr_app h]; dsimp only; rw [List.take_left]
      · rintro rfl
        cases e : rchr name with
        | none => exact .inl ⟨rchr_none e, rfl⟩
        | some n => exact .inr ⟨_, _, (rchr_some e).1, (rchr_some e).2, rfl⟩

theorem follow_law {arg link : T} {nr : Int} (R : 0 < nr → arg.length < 4096 ∧ link.length ≤ 4096) :
    if nr ≤ 0 then followLink arg nr link = arg else Target arg (link.take nr.toNat) (followLink arg nr link) := by
  unfold followLink maxPath
  by_cases hn : nr ≤ 0
  · rw [if_pos hn, if_neg (by omega)]
  · have hp : nr > 0 := by omega
    obtain ⟨r1, r2⟩ := R hp
    have r3 : (link.take nr.toNat).length ≤ 4096 := by rw [List.length_take]; omega
    rw [if_neg hn, if_pos hp, target_iff]
    unfold targetOf
    generalize link.take nr.toNat = link at *
    dsimp only
    split
    · rfl
    · split
      · rfl
      · cases e : rchr arg with
        | none => rfl
        | some n =>
          have k := (rchr_some e).1
          have hl : n < arg.length := by
            have := congrArg List.length k; simp at this; omega
          dsimp only
          rw [List.take_of_length_le (by omega : arg.length ≤ 4096), e]
          dsimp only
          rw [List.take_of_length_le r3]
          have : arg.take (n + 1) = arg.take n ++ [sep] := by
            have g : arg[n]? = some sep := by
              rw [k, List.getElem?_append_right (by simp; omega)]
              simp [Nat.min_eq_left (Nat.le_of_lt hl)]
            rw [List.take_add_one, g]; rfl
          rw [this, List.append_assoc]; rfl
theorem finish_dir (q : T) (s : S) : (match rchr q with | none => finish W q 0 s | some p => finish W q (if p + 1 > 1 then p + 1 - 1 else p + 1) s) = made W (dirOf q) s := by
  unfold dirOf
  cases e : rchr q with
  | none => rfl
  | some n => cases n with
    | zero =>
      have k := (rchr_some e).1
      have : q.take (0 + 1) = [sep] := by rw [k]; rfl
      dsimp only
      rw [if_neg (by decide)]; unfold finish; rw [this]; rfl
    | succ n => dsimp only; rw [if_pos (by omega)]; rfl
theorem sys_law (hW : Real W) (argv : List T) (s : S) : SysSays W argv s (computeSysPath0 W argv s) := by
  cases argv with
  | nil => rfl
  | cons arg rest =>
    unfold SysSays computeSysPath0 maxPath
    have last : ∀ (r : Option T × S) (t0 : T), (match r with
        | (r, s) =>
          let path0 := match r with | some fullpath => fullpath | none => t0
          match rchr path0 with
          | none => finish W path0 0 s
          | some p =>
            let n := p + 1
            finish W path0 (if n > 1 then n - 1 else n) s) = made W (dirOf (r.1.getD t0)) r.2 := by
      rintro ⟨_ | q, s2⟩ t0 <;> exact finish_dir W _ _
    dsimp only
    by_cases h1 : arg = [45, 109]
    · rw [if_pos h1, if_pos h1]
      rcases W.getcwd 4096 s with ⟨_ | d, s⟩
      · rfl
      · dsimp only; unfold finish; rw [List.take_length]; rfl
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : arg = [45, 99]
      · rw [if_pos h2, if_neg (fun h => h h2)]; rfl
      · rw [if_neg h2, if_pos h2]
        have F := follow_law (arg := arg) (nr := (W.readlink arg 4097 s).1.1) (link := (W.readlink arg 4097 s).1.2) (hW arg s)
        exact ⟨_, F, _, (dir_iff _ _).2 rfl, last _ _⟩

theorem end_eq (a b c d : Option P) (x y z w : T) (g : Paths P) (s : S) :
    (if (pair a x).isNone || (pair b y).isNone || (pair c z).isNone || (pair d w).isNone then (pathOutOfMemory "Py_SetPath", g, s) else (End.returns, g, s)) =
      ((if a = none ∨ b = none ∨ c = none ∨ d = none then End.fatal "Py_SetPath" "out of memory" else .returns), g, s) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl
theorem one_law (f : String) (v : Option T) (old : Option (P × T)) (set : Option (P × T) → Paths P) (s : S) : OneSays W f v old set s (set1 W f v old set s) := by
  unfold OneSays set1
  rcases v with _ | _ | ⟨c, t⟩
  · rfl
  · rfl
  · dsimp only; rw [if_neg (by simp)]
    dsimp only [Option.getD]
    rcases W.dup (c :: t) (W.free (ptr old) s) with ⟨_ | p, s⟩ <;> rfl
theorem setPath_law (t : T) (g : Paths P) (s : S) : SetSays W t g s (setPath W (some t) g s) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, home, a9⟩ := g
  unfold SetSays setPath frees
  generalize W.dup = dup; generalize W.free = fr
  dsimp only [List.foldl]
  rcases home with _ | ⟨p, h⟩ <;> dsimp only [Option.map, Option.getD] <;> rw [end_eq] <;> exact ⟨rfl, rfl⟩

theorem law : Law (fns : Fns P E O S) where
  searchPath _ := rfl
  clear _ _ _ := rfl
  read := read_law
  update := update_law
  oom _ := rfl
  setPath := setPath_law
  setNull _ _ _ := rfl
  setHome W v g s := one_law W _ v _ _ s
  setName W v g s := one_law W _ v _ _ s
  getPath g := by show getPath g = _; unfold getPath; cases h : g.module_search_path <;> simp [ptr]
  stdlib g := by
    show getStdlibDir g = _; unfold getStdlibDir
    rcases h : g.stdlib_dir with _ | ⟨p, _ | ⟨c, t⟩⟩ <;> simp [ptr]
  getPrefix _ := rfl
  getExec _ := rfl
  getFull _ := rfl
  getHome _ := rfl
  getName _ := rfl
  sys W argv s h := sys_law W h argv s

end PyLean.CoreLibs.Pcf
