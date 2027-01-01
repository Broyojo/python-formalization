import PyLean.CoreLibs.Sin.Laws

/-! Sin: the functions as they are written have the laws, and the laws leave one answer. -/

namespace PyLean.CoreLibs.Sin
open PyLean.CoreLibs.Flp (T cs)

section
variable {O S R : Type} (W : World O S)
/-- The steps as a function -/
def run_ (d : O) : List (Step O S) → St O S → Out × St O S
  | [], s => (.all, s)
  | .put k f :: l, s => match f s with
    | (none, s) => (.failed, s)
    | (some v, s) => if (W.num (.store d k v) s).1 < 0 then (.failed, (W.num (.store d k v) s).2) else run_ d l (W.num (.store d k v) s).2
  | .type ty b :: l, s => if (W.num (.init ty b) s).1 < 0 then (.noType, (W.num (.init ty b) s).2) else run_ d l (W.num (.init ty b) s).2
theorem run_is (d : O) : ∀ (l : List (Step O S)) (s : St O S), Runs W d l s (run_ W d l s).1 (run_ W d l s).2
  | [], _ => .over
  | .put k f :: l, s => by
    unfold run_
    rcases e : f s with ⟨_ | v, t⟩
    · exact .lost e
    · dsimp only
      split <;> rename_i h
      · exact .refused e rfl h
      · exact .put e rfl (Int.not_lt.1 h) (run_is d l _)
  | .type ty b :: l, s => by
    unfold run_
    split <;> rename_i h
    · exact .noType rfl h
    · exact .type rfl (Int.not_lt.1 h) (run_is d l _)
theorem runs_one {d : O} {l : List (Step O S)} {s t : St O S} {o : Out} (h : Runs W d l s o t) : run_ W d l s = (o, t) := by
  induction h with
  | over => rfl
  | lost e => simp only [run_, e]
  | refused e h n => simp only [run_, e, h, if_pos n]
  | put e h n _ ih => simp only [run_, e, h, if_neg (Int.not_lt.2 n), ih]
  | noType h n => simp only [run_, h, if_pos n]
  | type h n _ ih => simp only [run_, h, if_neg (Int.not_lt.2 n), ih]
def fill_ (o : O) : Nat → List (St O S → Option O × St O S) → St O S → Bool × St O S
  | _, [], s => (true, s)
  | i, f :: l, s => match f s with
    | (none, s) => (false, s)
    | (some v, s) => fill_ o (i + 1) l (W.setItem o i (some v) s)
theorem fill_is (o : O) : ∀ (l : List (St O S → Option O × St O S)) (i : Nat) (s : St O S), Fills W o i l s (fill_ W o i l s).1 (fill_ W o i l s).2
  | [], _, _ => .over
  | f :: l, i, s => by
    unfold fill_
    rcases e : f s with ⟨_ | v, t⟩
    · exact .fails e
    · exact .next e (fill_is o l _ _)
theorem fills_one {o : O} {i : Nat} {l : List (St O S → Option O × St O S)} {s t : St O S} {b : Bool} (h : Fills W o i l s b t) : fill_ W o i l s = (b, t) := by
  induction h with
  | over => rfl
  | fails e => simp only [fill_, e]
  | next e _ ih => simp only [fill_, e, ih]

variable {W}
theorem set_run {d : O} {k : T} {f : St O S → Option O × St O S} {l : List (Step O S)} {s : St O S} {error next : St O S → R} (fin : Out × St O S → R)
    (he : ∀ t, error t = fin (.failed, t)) (hn : ∀ t, next t = fin (run_ W d l t)) : set_ W d k (f s) error next = fin (run_ W d (.put k f :: l) s) := by
  unfold set_ run_
  rcases f s with ⟨_ | v, t⟩
  · exact he t
  · dsimp only
    split
    · exact he _
    · exact hn _
theorem init_run {d : O} {ty : Ty} {b : Bool} {l : List (Step O S)} {s : St O S} {error next : St O S → R} (fin : Out × St O S → R)
    (he : ∀ t, error t = fin (.noType, t)) (hn : ∀ t, next t = fin (run_ W d l t)) : init_ W ty b s error next = fin (run_ W d (.type ty b :: l) s) := by
  unfold init_ run_
  dsimp only
  split
  · exact he _
  · exact hn _
theorem given_run {d : O} {k : T} {v : Option T} {make : T → Call O} {l : List (Step O S)} {s : St O S} {error next : St O S → R} (fin : Out × St O S → R)
    (he : ∀ t, error t = fin (.failed, t)) (hn : ∀ t, next t = fin (run_ W d l t)) : setGiven_ W d k v make s error next = fin (run_ W d (given W k v make ++ l) s) := by
  cases v with
  | none => exact hn s
  | some t => exact set_run (f := W.call (make t)) fin he hn
theorem flag_run {o : O} {i : Nat} {f : St O S → Option O × St O S} {l : List (St O S → Option O × St O S)} {s : St O S} {next : Nat → St O S → Int × St O S}
    (hn : ∀ t, next (i + 1) t = ((if (fill_ W o (i + 1) l t).1 = true then 0 else -1), (fill_ W o (i + 1) l t).2)) :
    flagObj_ W o i (f s) next = ((if (fill_ W o i (f :: l) s).1 = true then 0 else -1), (fill_ W o i (f :: l) s).2) := by
  unfold flagObj_ fill_
  rcases f s with ⟨_ | v, t⟩
  · rfl
  · exact hn _
variable (W)
theorem orNone_eq (t : Option T) (make : T → Call O) (s : St O S) : orNone_ W t make s = orNone W t make s := by cases t <;> rfl
/-- The value of sys.flags.gil -/
def gil_ (c : Config) : St O S → Option O × St O S := if W.gilDisabled = true then (if c.enableGil = -1 then is W.nothing else W.call (.long c.enableGil)) else W.call (.long 1)
def flagList_ (c : Config) : List (St O S → Option O × St O S) :=
  [W.call (.long c.parserDebug), W.call (.long c.inspect), W.call (.long c.interactive), W.call (.long c.optimizationLevel), W.call (.long (not_ c.writeBytecode)), W.call (.long (not_ c.userSiteDirectory)), W.call (.long (not_ c.siteImport)), W.call (.long (not_ c.useEnvironment)),
    W.call (.long c.verbose), W.call (.long c.bytesWarning), W.call (.long c.quiet), W.call (.long (if c.useHashSeed = 0 ∨ c.hashSeed ≠ 0 then 1 else 0)), W.call (.long c.isolated), is (bool_ W c.devMode), W.call (.long c.utf8Mode), W.call (.long c.warnDefaultEncoding), is (bool_ W c.safePath), W.call (.long c.intMaxStrDigits),
    gil_ W c, W.call (.long c.threadInheritContext), W.call (.long c.contextAwareWarnings), W.call (.long c.lazyImports)]
theorem no_is (n : Int) : no n (not_ n) := ⟨fun h => if_neg h, fun h => if_pos h⟩
theorem no_eq {n m : Int} (h : no n m) : m = not_ n := by
  by_cases z : n = 0
  · rw [h.2 z]; exact (if_pos z).symm
  · rw [h.1 z]; exact (if_neg z).symm
theorem bool_is (n : Int) : bool W n (bool_ W n) := ⟨fun h => if_pos h, fun h => if_neg fun n => n h⟩
theorem bool_eq {n : Int} {o : O} (h : bool W n o) : o = bool_ W n := by
  by_cases z : n = 0
  · rw [h.2 z]; exact (if_neg fun n => n z).symm
  · rw [h.1 z]; exact (if_pos z).symm
theorem flags_are (c : Config) : Flags W c (flagList_ W c) := by
  refine ⟨not_ c.writeBytecode, not_ c.userSiteDirectory, not_ c.siteImport, not_ c.useEnvironment, if c.useHashSeed = 0 ∨ c.hashSeed ≠ 0 then 1 else 0, bool_ W c.devMode, bool_ W c.safePath, gil_ W c, no_is _, no_is _, no_is _, no_is _, ?_, ?_, bool_is W _, bool_is W _, ?_, ?_, rfl⟩
  · split <;> simp
  · by_cases a : c.useHashSeed = 0 <;> by_cases b : c.hashSeed = 0 <;> simp [a, b]
  · intro h; simp [gil_, h]
  · intro h; exact ⟨fun k => by simp [gil_, h, k], fun k => by simp [gil_, h, k]⟩
theorem flags_one {c : Config} {l : List (St O S → Option O × St O S)} (h : Flags W c l) : l = flagList_ W c := by
  obtain ⟨a, b, d, e, hash, f, g, gil, ha, hb, hd, he, h1, h2, hf, hg, g1, g2, rfl⟩ := h
  have x : hash = if c.useHashSeed = 0 ∨ c.hashSeed ≠ 0 then 1 else 0 := by
    by_cases p : c.useHashSeed = 0 ∨ c.hashSeed ≠ 0
    · rw [if_pos p]
      rcases h1 with z | z
      · exact absurd (h2.1 z) (by rintro ⟨u, v⟩; exact p.elim u fun w => w v)
      · exact z
    · rw [if_neg p]
      exact h2.2 ⟨fun u => p (.inl u), Decidable.byContradiction fun u => p (.inr u)⟩
  have y : gil = gil_ W c := by
    cases p : W.gilDisabled with
    | false => rw [g1 p]; simp [gil_, p]
    | true => by_cases k : c.enableGil = -1
              · rw [(g2 p).1 k]; simp [gil_, p, k]
              · rw [(g2 p).2 k]; simp [gil_, p, k]
  rw [no_eq ha, no_eq hb, no_eq hd, no_eq he, bool_eq W hf, bool_eq W hg, x, y]; rfl
theorem setFlags_is (c : Config) (o : O) (s : St O S) : setFlags_ W c o s = ((if (fill_ W o 0 (flagList_ W c) s).1 = true then 0 else -1), (fill_ W o 0 (flagList_ W c) s).2) := by
  unfold setFlags_ flagList_
  iterate 18 refine flag_run fun s => ?_
  have e : ∀ next : Nat → St O S → Int × St O S, (if W.gilDisabled = true then (if c.enableGil = -1 then flagObj_ W o 18 (some W.nothing, s) next else flag_ W o 18 c.enableGil s next) else flagObj_ W o 18 (W.call (.long 1) s) next) = flagObj_ W o 18 (gil_ W c s) next := fun next => by
    unfold gil_
    split
    · split <;> rfl
    · rfl
  refine (e _).trans ?_
  iterate 4 refine flag_run fun s => ?_
  rfl
/-- make_impl_info() and make_abi_info() behind PyDict_New() -/
def spaceEnd_ (d : O) : Out × St O S → Option O × St O S
  | (.all, s) => W.call (.namespace_ d) s
  | (_, s) => (none, s)
/-- The whole of them -/
def space_ (steps : List (Step O S)) : Option O × St O S → Option O × St O S
  | (none, s) => (none, s)
  | (some d, s) => spaceEnd_ W d (run_ W d steps s)
theorem space_is {steps : List (Step O S)} {s : St O S} {r : Option O × St O S} (h : r = space_ W steps (W.call .newDict s)) : Space W steps s r := by
  unfold Space
  revert h
  rcases W.call .newDict s with ⟨_ | d, t⟩ <;> intro h
  · exact ⟨fun _ => h, fun _ q => by cases q⟩
  · refine ⟨fun q => by (cases q), fun _ q o u k => ?_⟩
    cases q
    dsimp only at k
    rw [space_, runs_one W k] at h
    refine ⟨fun z => by rw [h, z]; rfl, fun z => ?_⟩
    cases o
    · exact absurd rfl z
    · exact h
    · exact h
theorem space_one {steps : List (Step O S)} {s : St O S} {a b : Option O × St O S} (h : Space W steps s a) (k : Space W steps s b) : a = b := by
  cases n : (W.call .newDict s).1 with
  | none => exact (h.1 n).trans (k.1 n).symm
  | some d =>
    have h := h.2 d n _ _ (run_is W d _ _)
    have k := k.2 d n _ _ (run_is W d _ _)
    by_cases o : (run_ W d steps (W.call .newDict s).2).1 = .all
    · exact (h.1 o).trans (k.1 o).symm
    · exact (h.2 o).trans (k.2 o).symm
theorem implInfo_is (v : O) (s : St O S) : Space W (implSteps W v) s (implInfo_ W v s) := by
  refine space_is W ?_
  unfold implInfo_ implSteps
  rcases W.call .newDict s with ⟨_ | d, t⟩
  · rfl
  simp only [List.cons_append, List.nil_append, orNone_eq]
  iterate 4 refine set_run (spaceEnd_ W d) (fun _ => rfl) fun s => ?_
  refine given_run (spaceEnd_ W d) (fun _ => rfl) fun s => ?_
  refine set_run (spaceEnd_ W d) (fun _ => rfl) fun s => ?_
  rfl
theorem abiInfo_is (s : St O S) : Space W (abiSteps W) s (abiInfo_ W s) := by
  refine space_is W ?_
  unfold abiInfo_ abiSteps
  rcases W.call .newDict s with ⟨_ | d, t⟩
  · rfl
  iterate 4 refine set_run (spaceEnd_ W d) (fun _ => rfl) fun s => ?_
  rfl
theorem names_is (names : O) : ∀ (l : List T) (i : Nat) (s : St O S), namesLoop_ W names i l s = fill_ W names i (l.map fun t => W.call (.str t)) s
  | [], _, _ => rfl
  | t :: l, i, s => by
    rw [namesLoop_, List.map_cons, fill_]
    rcases W.call (.str t) s with ⟨_ | v, u⟩
    · rfl
    · exact names_is names l _ _
/-- _PySys_InitCore() behind sys.path_hooks, and from sys.version_info on -/
def coreEnd_ : Out × St O S → Status × St O S
  | (.all, s) => if s.exc.isSome = true then (coreError .failed, s) else (.ok, s)
  | (o, s) => (coreError o, s)
def coreMid_ (c : Config) (d : O) : Option O × St O S → Status × St O S
  | (none, s) => (coreError .failed, s)
  | (some v, s) => coreEnd_ (run_ W d (coreAfter W v (implInfo_ W v) (makeFlags_ W c) (abiInfo_ W)) s)
def coreRest_ (c : Config) (d : O) : Out × St O S → Status × St O S
  | (.all, s) => coreMid_ W c d (versionInfo_ W s)
  | (o, s) => (coreError o, s)
theorem initCore_is (h : St O S → Option O × St O S) (c : Config) (d : O) (s : St O S) : initCore_ W h c d s = coreRest_ W c d (run_ W d (coreBefore W d h (builtinNames_ W) (stdlibNames_ W)) s) := by
  unfold initCore_ coreBefore
  simp only [List.cons_append, List.nil_append]
  iterate 14 refine set_run (coreRest_ W c d) (fun _ => rfl) fun s => ?_
  refine init_run (coreRest_ W c d) (fun _ => rfl) fun s => ?_
  iterate 5 refine set_run (coreRest_ W c d) (fun _ => rfl) fun s => ?_
  refine given_run (coreRest_ W c d) (fun _ => rfl) fun s => ?_
  refine init_run (coreRest_ W c d) (fun _ => rfl) fun s => ?_
  refine Eq.trans ?_ (show coreMid_ W c d (versionInfo_ W s) = coreRest_ W c d (run_ W d [] s) from rfl)
  rcases versionInfo_ W s with ⟨_ | v, t⟩
  · exact rfl
  unfold coreMid_ coreAfter
  dsimp only
  iterate 2 refine set_run coreEnd_ (fun _ => rfl) fun s => ?_
  refine init_run coreEnd_ (fun _ => rfl) fun s => ?_
  refine set_run coreEnd_ (fun _ => rfl) fun s => ?_
  refine set_run (f := is _) coreEnd_ (fun _ => rfl) fun s => ?_
  iterate 2 refine set_run coreEnd_ (fun _ => rfl) fun s => ?_
  refine init_run coreEnd_ (fun _ => rfl) fun s => ?_
  iterate 3 refine set_run coreEnd_ (fun _ => rfl) fun s => ?_
  rfl
/-- _PySys_UpdateConfig() from sys.flags on -/
def configRest_ (c : Config) (d : O) : Out × St O S → Int × St O S
  | (.all, s) => match W.call (.newSeq .flags) s with
    | (none, s) => (-1, s)
    | (some f, s) => if (setFlags_ W c f s).1 < 0 then (-1, (setFlags_ W c f s).2) else
      if (W.num (.setAttr (cs "flags") f) (setFlags_ W c f s).2).1 < 0 then (-1, (W.num (.setAttr (cs "flags") f) (setFlags_ W c f s).2).2) else
      set_ W d (cs "dont_write_bytecode") (some (bool_ W (not_ c.writeBytecode)), (W.num (.setAttr (cs "flags") f) (setFlags_ W c f s).2).2) (fun s => (-1, s)) fun s => if s.exc.isSome = true then (-1, s) else (0, s)
  | (_, s) => (-1, s)
theorem updateConfig_is (c : Config) (d : O) (s : St O S) : updateConfig_ W c d s = configRest_ W c d (run_ W d (configSteps W c) s) := by
  unfold updateConfig_ configSteps
  simp only [orNone_eq, List.append_assoc]
  by_cases h : c.moduleSearchPathsSet = 0
  · simp only [h, ne_eq, not_true_eq_false, ite_false, ite_true, List.nil_append]
    iterate 7 refine given_run (configRest_ W c d) (fun _ => rfl) fun s => ?_
    iterate 6 refine set_run (configRest_ W c d) (fun _ => rfl) fun s => ?_
    exact rfl
  · simp only [h, ne_eq, not_false_eq_true, ite_true, ite_false, List.cons_append, List.nil_append]
    refine set_run (configRest_ W c d) (fun _ => rfl) fun s => ?_
    iterate 7 refine given_run (configRest_ W c d) (fun _ => rfl) fun s => ?_
    iterate 6 refine set_run (configRest_ W c d) (fun _ => rfl) fun s => ?_
    exact rfl
end
end PyLean.CoreLibs.Sin
