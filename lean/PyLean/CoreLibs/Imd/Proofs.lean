import PyLean.CoreLibs.Imd.Laws

/-! Imd: the laws of the functions as they are written, and that they leave one answer -/

namespace PyLean.CoreLibs.Imd
open PyLean.CoreLibs.Flp (T cs)

section
variable {O S : Type} (W : World O S)
theorem exc_if {R : Type} (e : Option O) (a b : R) : (e ≠ none → (if e.isSome = true then a else b) = a) ∧ (e = none → (if e.isSome = true then a else b) = b) := by
  cases e with
  | none => exact ⟨fun h => absurd rfl h, fun _ => rfl⟩
  | some _ => exact ⟨fun _ => rfl, fun h => by cases h⟩
/-- get_importtime_name() behind the encoding -/
def named_ (exc : Option O) (c : Option O × St O S) : Option O × St O S := (c.1, { (if c.1.isNone = true then { c.2 with exc := none } else c.2) with exc := exc })
theorem named_is (exc : Option O) : ∀ c : Option O × St O S, named_ exc c = (c.1, { c.2 with exc := exc })
  | (none, _) => rfl
  | (some _, _) => rfl
theorem timeName_is (name : O) (s : St O S) : timeName_ W name s = ((W.call (.encode name (cs "utf-8") (cs "backslashreplace")) { s with exc := none }).1, { (W.call (.encode name (cs "utf-8") (cs "backslashreplace")) { s with exc := none }).2 with exc := s.exc }) := by
  exact named_is s.exc _
/-- The line behind the header -/
def line_ (rc : Int) (e : Option O × St O S) : Int × St O S :=
  (rc, W.eff (.fprintf (cs "import time: cached    | cached     | %*s\n") (e.2.importLevel * 2) (match e.1 with | some o => W.bytes o | none => cs "?")) e.2)
theorem done_is (rc : Int) (name : O) (s : St O S) : Shown W (timeName_ W) rc name s (done_ W rc name s) := by
  refine ⟨fun h => if_neg h, fun h u a b => ?_⟩
  have e : done_ W rc name s = line_ W rc (timeName_ W name u) := by
    unfold done_
    rw [if_pos h]
    by_cases k : s.header = 0
    · rw [a k]; simp only [k, ne_eq, not_true_eq_false, ite_false]; rfl
    · rw [b k]; simp only [k, ne_eq, not_false_eq_true, ite_true]; rfl
  rw [e]
  unfold line_
  dsimp only
  exact ⟨fun z => by rw [z], fun o z => by rw [z]⟩
theorem ensureRc_is (mod : O) (s : St O S) (rc : Int) (t : St O S) : let a := W.opt (.getAttr mod (cs "__spec__")) s
    (a.1 ≤ 0 → rc = a.1 ∧ t = a.2.2) → (0 < a.1 → (rc, t) = W.num (.isInitializing a.2.1) a.2.2) → ensureRc_ W mod s = (rc, t) := by
  unfold ensureRc_
  rcases W.opt (.getAttr mod (cs "__spec__")) s with ⟨r, o, u⟩
  intro a x y
  rcases Int.lt_or_le 0 r with p | p
  · exact (if_pos p).trans (y p).symm
  · obtain ⟨e, f⟩ := x p
    exact (if_neg (Int.not_lt.2 p)).trans (by rw [e, f])
theorem waited_is (rc : Int) (name : O) : ∀ w : Option O × St O S, (w.1 = none → waited_ W rc name w = (-1, w.2)) ∧ (w.1 ≠ none → Shown W (timeName_ W) rc name w.2 (waited_ W rc name w))
  | (none, _) => ⟨fun _ => rfl, fun h => absurd rfl h⟩
  | (some _, s) => ⟨fun h => by (cases h), fun _ => done_is W rc name s⟩
theorem ensure_is (mod name : O) (s : St O S) (rc : Int) (t : St O S) (h : ensureRc_ W mod s = (rc, t)) :
    (rc < 0 → ensure_ W mod name s = (rc, t)) ∧ (rc = 0 → ensure_ W mod name s = done_ W 0 name t) ∧ (0 < rc → ensure_ W mod name s = waited_ W rc name (W.call (.method t.importlib (cs "_lock_unlock_module") name) t)) := by
  unfold ensure_
  rw [h]
  dsimp only
  refine ⟨fun p => ?_, fun p => ?_, fun p => ?_⟩
  · rw [if_neg (by omega), if_pos p]
  · rw [if_pos p, p]
  · rw [if_neg (by omega), if_neg (by omega)]
theorem added_is (d name : O) : ∀ n : Option O × St O S, (n.1 = none → added_ W d name n = (none, n.2)) ∧
    ∀ m, n.1 = some m → let c := W.num (.setItem d name m) n.2; (c.1 ≠ 0 → added_ W d name n = (none, c.2)) ∧ (c.1 = 0 → added_ W d name n = (some m, c.2))
  | (none, _) => ⟨fun _ => rfl, fun _ h => by cases h⟩
  | (some _, _) => ⟨fun h => by (cases h), fun _ h => by cases h; exact ⟨fun p => if_pos p, fun p => if_neg fun n => n p⟩⟩
/-- PyImport_AddModuleObject() behind PyWeakref_NewRef() -/
def referred_ (mod : O) : Option O × St O S → Res O S (Option O)
  | (none, s) => .val none (W.eff (.drop mod) s)
  | (some ref, s) => if (W.target ref (W.eff (.drop mod) s)).isNone = true ∧ ¬(W.eff (.drop mod) s).exc.isSome = true then raised W "sys.modules does not hold a strong reference to the module" (W.eff (.drop mod) s) else .val (W.target ref (W.eff (.drop mod) s)) (W.eff (.drop mod) s)
theorem borrowed_eq (mod : O) (s : St O S) : borrowed_ W mod s = referred_ W mod (W.call (.weakref mod) s) := by
  unfold borrowed_
  rcases W.call (.weakref mod) s with ⟨_ | r, t⟩ <;> rfl
theorem referred_is (mod : O) : ∀ w : Option O × St O S, let u := W.eff (.drop mod) w.2
    (w.1 = none → referred_ W mod w = .val none u) ∧
      ∀ ref, w.1 = some ref → (∀ m, W.target ref u = some m → referred_ W mod w = .val (some m) u) ∧
        (W.target ref u = none → (u.exc ≠ none → referred_ W mod w = .val none u) ∧ (u.exc = none → referred_ W mod w = raised W "sys.modules does not hold a strong reference to the module" u))
  | (none, _) => ⟨fun _ => rfl, fun _ h => by cases h⟩
  | (some ref, s) => by
    refine ⟨fun h => by (cases h), fun _ h => ?_⟩
    cases h
    unfold referred_
    dsimp only
    generalize W.eff (.drop mod) s = u
    refine ⟨fun m h => (by rw [h]; exact if_neg fun x => by cases x.1), fun h => ?_⟩
    rw [h]
    refine ⟨fun e => if_neg fun x => ?_, fun e => if_pos ⟨rfl, by rw [e]; exact fun h => by cases h⟩⟩
    cases k : u.exc with
    | none => exact e k
    | some _ => exact x.2 (by rw [k]; rfl)
theorem chain_is (e : Option O) (u : St O S) : (e = none → chain_ W e u = u) ∧ ∀ old, e = some old → (u.exc = none → chain_ W e u = { u with exc := some old }) ∧
    ∀ new, u.exc = some new → chain_ W e u = { W.eff (.setContext new old) { u with exc := none } with exc := some new } := by
  refine ⟨fun h => by rw [h]; rfl, fun old h => ?_⟩
  rw [h]
  unfold chain_
  exact ⟨fun k => by dsimp only; rw [k], fun new k => by dsimp only; rw [k]⟩
theorem removed_is (d name : O) (s u : St O S) : let c := W.num (.delItem d name) s
    (W.dictExact d = true → u = (W.num (.dictPop d name) s).2) →
    (W.dictExact d = false → (∀ e, c.1 < 0 → c.2.exc = some e → W.isKeyError e = true → u = { c.2 with exc := none }) ∧ ((∀ e, c.1 < 0 → c.2.exc = some e → W.isKeyError e = false) → u = c.2)) → removed_ W d name s = u := by
  intro c x y
  unfold removed_
  cases h : W.dictExact d with
  | true => rw [if_pos rfl]; exact (x h).symm
  | false =>
    obtain ⟨y, z⟩ := y h
    rw [if_neg (by decide)]
    dsimp only
    change (if c.1 < 0 then if c.2.exc.any W.isKeyError = true then { c.2 with exc := none } else c.2 else c.2) = u
    by_cases p : c.1 < 0
    · rw [if_pos p]
      cases e : c.2.exc with
      | none => rw [if_neg (by rw [Option.any_none]; decide)]; exact (z fun _ _ h => by rw [e] at h; cases h).symm
      | some e' =>
        cases k : W.isKeyError e' with
        | true => rw [if_pos (by rw [Option.any_some]; exact k)]; exact (y e' p e k).symm
        | false => rw [if_neg (by rw [Option.any_some, k]; decide)]; exact (z fun e'' _ h => by rw [e] at h; cases h; exact k).symm
    · rw [if_neg p]; exact (z fun _ h => absurd h p).symm
theorem addHeld_is (d name : O) (s : St O S) : let g := W.opt (.getItem d name) s
    (g.1 < 0 → addHeld_ W d name s = (none, g.2.2)) ∧
    (0 ≤ g.1 → (∀ m, g.2.1 = some m → W.isModule m = true → addHeld_ W d name s = (some m, g.2.2)) ∧
      ((∀ m, g.2.1 = some m → W.isModule m = false) → addHeld_ W d name s = added_ W d name (W.call (.newModule name) g.2.2))) := by
  unfold addHeld_
  rcases W.opt (.getItem d name) s with ⟨r, m, t⟩
  refine ⟨fun p => if_pos p, fun p => ⟨fun m' h k => ?_, fun h => ?_⟩⟩
  · dsimp only at h ⊢
    rw [if_neg (Int.not_lt.2 p), h, if_pos (by rw [Option.any_some]; exact k)]
  · dsimp only at h ⊢
    rw [if_neg (Int.not_lt.2 p), if_neg]
    cases m with
    | none => rw [Option.any_none]; decide
    | some m => rw [Option.any_some, h m rfl]; decide
theorem lookup_is (name : O) (s : St O S) : (s.modules = none → lookup_ W name s = raised W "unable to get sys.modules" s) ∧
    ∀ d, s.modules = some d → lookup_ W name s = .val (W.opt (.getItem d name) s).2.1 (W.opt (.getItem d name) s).2.2 := by
  unfold lookup_ getDict_
  exact ⟨fun h => by cases s; dsimp only at h; subst h; rfl, fun d h => by rw [h]⟩
theorem addModule_is (name : O) (s : St O S) : (s.modules = none → addModule_ W name s = raised W "unable to get sys.modules" s) ∧
    ∀ d, s.modules = some d → addModule_ W name s = .val (addHeld_ W d name s).1 (addHeld_ W d name s).2 := by
  unfold addModule_ getDict_
  exact ⟨fun h => by cases s; dsimp only at h; subst h; rfl, fun d h => by rw [h]⟩
theorem addObject_is (name : O) (s : St O S) (c : Option O) (t : St O S) (h : addModule_ W name s = .val c t) :
    (c = none → addObject_ W name s = .val none t) ∧ ∀ mod, c = some mod → addObject_ W name s = referred_ W mod (W.call (.weakref mod) t) := by
  unfold addObject_
  rw [h]
  exact ⟨fun h => by rw [h], fun m h => by rw [h]; exact borrowed_eq W m t⟩
theorem remove_is (name : O) (s : St O S) : (s.modules = none → remove_ W name s = .fatal (cs "get_modules_dict") (cs "interpreter has no modules dictionary") { s with exc := none }) ∧
    ∀ d, s.modules = some d → remove_ W name s = .val () (chain_ W s.exc (removed_ W d name { s with exc := none })) := by
  unfold remove_ getDict_
  exact ⟨fun h => by dsimp only; rw [h]; rfl, fun d h => by dsimp only; rw [h]⟩
theorem getModule_is [DecidableEq O] (name : O) (s : St O S) (c : Option O) (t : St O S) (h : lookup_ W name s = .val c t) : let r := getModule_ W name s
    (c = none ∨ c = some W.nothing → r = .val c t) ∧
    ∀ mod, c = some mod → mod ≠ W.nothing → let e := ensure_ W mod name t
      (e.1 < 0 → r = .val none (W.eff .trim e.2)) ∧
      (0 ≤ e.1 → ∀ again u, lookup_ W name e.2 = .val again u →
        (again = some mod → r = .val (some mod) u) ∧
        (again ≠ some mod → (u.exc ≠ none → r = .val none (W.eff .trim u)) ∧ (u.exc = none → r = .val none u))) := by
  unfold getModule_
  rw [h]
  refine ⟨fun k => ?_, fun mod k n => ?_⟩
  · rcases k with k | k
    · rw [k]
    · rw [k]; exact if_pos rfl
  · rw [k]
    dsimp only
    rw [if_neg n]
    refine ⟨fun p => if_pos p, fun p again u l => ?_⟩
    rw [if_neg (Int.not_lt.2 p), l]
    exact ⟨fun k => by dsimp only; rw [k]; exact if_neg fun n => n rfl, fun k => by dsimp only; rw [if_pos k]; exact exc_if _ _ _⟩
end

theorem law : Law fns where
  acquire _ _ := rfl
  release _ _ := rfl
  reinit _ _ := rfl
  initModules W s := by
    dsimp only [fns]
    unfold initModules_
    rcases W.call .newDict s with ⟨_ | d, t⟩ <;> rfl
  getModules _ _ := rfl
  modulesRef W s := by
    dsimp only [fns]
    unfold modulesRef_ acquire_ release_
    dsimp only
    generalize W.eff .lock s = t
    exact ⟨fun h => by rw [h]; rfl, fun m h => by rw [h]; rfl⟩
  clearModules _ _ _ := rfl
  getDict W fatal s := by
    dsimp only [fns]
    unfold getDict_
    refine ⟨fun m h => by rw [h], fun h => ?_⟩
    cases s; dsimp only at h; subst h
    exact ⟨fun k => if_pos k, fun k => by subst k; rfl⟩
  moduleDict _ _ := rfl
  setModule W name m s := by
    dsimp only [fns]
    unfold setModule_ getDict_
    exact ⟨fun h => by rw [h]; rfl, fun d h => by rw [h]⟩
  setModuleString W name m s := by
    dsimp only [fns]
    unfold setModuleString_ getDict_
    exact ⟨fun h => by rw [h]; rfl, fun d h => by rw [h]⟩
  lookup W name s := lookup_is W name s
  initLazy _ _ := rfl
  clearLazy _ _ := rfl
  timeName W name s := timeName_is W name s
  ensure W mod name s := fun rc t x y => by
    have e := ensure_is W mod name s rc t (ensureRc_is W mod s rc t x y)
    refine ⟨e.1, fun h => ?_, fun h => ?_⟩
    · have k := done_is W 0 name t
      rw [← e.2.1 h] at k
      exact k
    · have k := waited_is W rc name (W.call (.method t.importlib (cs "_lock_unlock_module") name) t)
      rw [← e.2.2 h] at k
      exact k
  getModule W name s c t h := getModule_is W name s c t h
  addHeld W d name s := by
    have h := addHeld_is W d name s
    refine ⟨h.1, fun p => ⟨(h.2 p).1, fun k => ?_⟩⟩
    have a := added_is W d name (W.call (.newModule name) (W.opt (.getItem d name) s).2.2)
    rw [← (h.2 p).2 k] at a
    exact a
  addModule W name s := addModule_is W name s
  addRef W name s := by
    dsimp only [fns]
    unfold addRef_
    rcases W.call (.str name) s with ⟨_ | o, t⟩
    · exact ⟨fun _ => rfl, fun _ h => by cases h⟩
    · exact ⟨fun h => by (cases h), fun _ h => by cases h; rfl⟩
  addObject W name s c t h := by
    have k := addObject_is W name s c t h
    refine ⟨k.1, fun mod e => ?_⟩
    have a := referred_is W mod (W.call (.weakref mod) t)
    rw [← k.2 mod e] at a
    exact a
  addString W name s := by
    dsimp only [fns]
    unfold addString_
    rcases W.call (.str name) s with ⟨_ | o, t⟩
    · exact ⟨fun _ => rfl, fun _ h => by cases h⟩
    · exact ⟨fun h => by (cases h), fun _ h => by cases h; rfl⟩
  remove W name s := by
    have k := remove_is W name s
    refine ⟨k.1, fun d h u x y => ?_⟩
    have a := chain_is W s.exc u
    have e := k.2 d h
    rw [removed_is W d name { s with exc := none } u x y] at e
    dsimp only [fns]
    rw [e]
    exact ⟨fun z => by rw [a.1 z], fun old z => ⟨fun n => by rw [(a.2 old z).1 n], fun new n => by rw [(a.2 old z).2 new n]⟩⟩

/-! What has the laws gives the answers of the functions as they are written. -/
section
variable {F : Fns} (q : Law F) {O S : Type} (W : World O S)
include q
theorem modulesRef_det (s : St O S) : F.modulesRef W s = modulesRef_ W s := by
  cases h : (W.eff .lock s).modules with
  | none => exact ((q.modulesRef W s).1 h).trans ((law.modulesRef W s).1 h).symm
  | some m => exact ((q.modulesRef W s).2 m h).trans ((law.modulesRef W s).2 m h).symm
theorem initModules_det (s : St O S) : F.initModules W s = initModules_ W s := (q.initModules W s).trans (law.initModules W s).symm
theorem getDict_det (fatal : Bool) (s : St O S) : F.getDict W fatal s = getDict_ W fatal s := by
  cases h : s.modules with
  | some m => exact ((q.getDict W fatal s).1 m h).trans ((law.getDict W fatal s).1 m h).symm
  | none =>
    cases fatal with
    | true => exact (((q.getDict W true s).2 h).1 rfl).trans (((law.getDict W true s).2 h).1 rfl).symm
    | false => exact (((q.getDict W false s).2 h).2 rfl).trans (((law.getDict W false s).2 h).2 rfl).symm
theorem moduleDict_det (s : St O S) : F.moduleDict W s = moduleDict_ W s := (q.moduleDict W s).trans (getDict_det q W true s)
theorem setModule_det (name m : O) (s : St O S) : F.setModule W name m s = setModule_ W name m s := by
  cases h : s.modules with
  | none => exact ((q.setModule W name m s).1 h).trans ((law.setModule W name m s).1 h).symm
  | some d => exact ((q.setModule W name m s).2 d h).trans ((law.setModule W name m s).2 d h).symm
theorem setModuleString_det (name : T) (m : O) (s : St O S) : F.setModuleString W name m s = setModuleString_ W name m s := by
  cases h : s.modules with
  | none => exact ((q.setModuleString W name m s).1 h).trans ((law.setModuleString W name m s).1 h).symm
  | some d => exact ((q.setModuleString W name m s).2 d h).trans ((law.setModuleString W name m s).2 d h).symm
theorem lookup_det (name : O) (s : St O S) : F.lookup W name s = lookup_ W name s := by
  cases h : s.modules with
  | none => exact ((q.lookup W name s).1 h).trans ((lookup_is W name s).1 h).symm
  | some d => exact ((q.lookup W name s).2 d h).trans ((lookup_is W name s).2 d h).symm
theorem timeName_det (name : O) (s : St O S) : F.timeName W name s = timeName_ W name s := (q.timeName W name s).trans (timeName_is W name s).symm
theorem shown_one {f : O → St O S → Option O × St O S} {rc : Int} {name : O} {s : St O S} {r r' : Int × St O S} (a : Shown W f rc name s r) (b : Shown W f rc name s r') : r = r' := by
  by_cases h : s.importTime = 2
  · obtain ⟨u, x, y⟩ : ∃ u, (s.header = 0 → u = s) ∧ (s.header ≠ 0 → u = { W.eff (.fputs (cs "import time: self [us] | cumulative | imported package\n")) s with header := 0 }) := by
      by_cases k : s.header = 0
      · exact ⟨s, fun _ => rfl, fun n => absurd k n⟩
      · exact ⟨_, fun n => absurd n k, fun _ => rfl⟩
    have a := a.2 h u x y
    have b := b.2 h u x y
    cases e : (f name u).1 with
    | none => exact (a.1 e).trans (b.1 e).symm
    | some o => exact (a.2 o e).trans (b.2 o e).symm
  · exact (a.1 h).trans (b.1 h).symm
theorem ensure_det (mod name : O) (s : St O S) : F.ensure W mod name s = ensure_ W mod name s := by
  have t : F.timeName W = timeName_ W := funext fun n => funext (timeName_det q W n)
  obtain ⟨rc, t', x, y⟩ : ∃ rc t, ((W.opt (.getAttr mod (cs "__spec__")) s).1 ≤ 0 → rc = (W.opt (.getAttr mod (cs "__spec__")) s).1 ∧ t = (W.opt (.getAttr mod (cs "__spec__")) s).2.2) ∧
      (0 < (W.opt (.getAttr mod (cs "__spec__")) s).1 → (rc, t) = W.num (.isInitializing (W.opt (.getAttr mod (cs "__spec__")) s).2.1) (W.opt (.getAttr mod (cs "__spec__")) s).2.2) := by
    rcases Int.lt_or_le 0 (W.opt (.getAttr mod (cs "__spec__")) s).1 with p | p
    · exact ⟨_, _, fun h => absurd p (Int.not_lt.2 h), fun _ => rfl⟩
    · exact ⟨_, _, fun _ => ⟨rfl, rfl⟩, fun h => absurd h (Int.not_lt.2 p)⟩
  have h := q.ensure W mod name s rc t' x y
  have k := law.ensure W mod name s rc t' x y
  rw [t] at h
  rcases Int.lt_trichotomy rc 0 with p | p | p
  · exact (h.1 p).trans (k.1 p).symm
  · exact shown_one q W (h.2.1 p) (k.2.1 p)
  · cases c : (W.call (.method t'.importlib (cs "_lock_unlock_module") name) t').1 with
    | none => exact ((h.2.2 p).1 c).trans ((k.2.2 p).1 c).symm
    | some v => exact shown_one q W ((h.2.2 p).2 (by rw [c]; exact fun n => by cases n)) ((k.2.2 p).2 (by rw [c]; exact fun n => by cases n))
omit q in
theorem lookup_val (name : O) (s : St O S) : ∃ c t, lookup_ W name s = .val c t := by
  cases h : s.modules with
  | none => exact ⟨_, _, (lookup_is W name s).1 h⟩
  | some d => exact ⟨_, _, (lookup_is W name s).2 d h⟩
theorem getModule_det [DecidableEq O] (name : O) (s : St O S) : F.getModule W name s = getModule_ W name s := by
  obtain ⟨c, t, e⟩ := lookup_val W name s
  have h := q.getModule W name s c t ((lookup_det q W name s).trans e)
  have k := getModule_is W name s c t e
  by_cases n : c = none ∨ c = some W.nothing
  · exact (h.1 n).trans (k.1 n).symm
  · cases m : c with
    | none => exact absurd (.inl m) n
    | some mod =>
      have n' : mod ≠ W.nothing := fun x => n (.inr (by rw [m, x]))
      have h := h.2 mod m n'
      have k := k.2 mod m n'
      rw [ensure_det q W] at h
      rcases Int.lt_or_le (ensure_ W mod name t).1 0 with p | p
      · exact (h.1 p).trans (k.1 p).symm
      · obtain ⟨a, u, e⟩ := lookup_val W name (ensure_ W mod name t).2
        have h := h.2 p a u ((lookup_det q W _ _).trans e)
        have k := k.2 p a u e
        by_cases x : a = some mod
        · exact (h.1 x).trans (k.1 x).symm
        · by_cases y : u.exc = none
          · exact ((h.2 x).2 y).trans ((k.2 x).2 y).symm
          · exact ((h.2 x).1 y).trans ((k.2 x).1 y).symm
theorem addHeld_det (d name : O) (s : St O S) : F.addHeld W d name s = addHeld_ W d name s := by
  have h := q.addHeld W d name s
  have k := law.addHeld W d name s
  rcases Int.lt_or_le (W.opt (.getItem d name) s).1 0 with p | p
  · exact (h.1 p).trans (k.1 p).symm
  · have h := h.2 p
    have k := k.2 p
    by_cases x : ∃ m, (W.opt (.getItem d name) s).2.1 = some m ∧ W.isModule m = true
    · obtain ⟨m, a, b⟩ := x
      exact (h.1 m a b).trans (k.1 m a b).symm
    · have x : ∀ m, (W.opt (.getItem d name) s).2.1 = some m → W.isModule m = false := fun m a => by
        cases b : W.isModule m with
        | false => rfl
        | true => exact absurd ⟨m, a, b⟩ x
      have h := h.2 x
      have k := k.2 x
      cases c : (W.call (.newModule name) (W.opt (.getItem d name) s).2.2).1 with
      | none => exact (h.1 c).trans (k.1 c).symm
      | some m =>
        have h := h.2 m c
        have k := k.2 m c
        by_cases y : (W.num (.setItem d name m) (W.call (.newModule name) (W.opt (.getItem d name) s).2.2).2).1 = 0
        · exact (h.2 y).trans (k.2 y).symm
        · exact (h.1 y).trans (k.1 y).symm
theorem addModule_det (name : O) (s : St O S) : F.addModule W name s = addModule_ W name s := by
  cases h : s.modules with
  | none => exact ((q.addModule W name s).1 h).trans ((addModule_is W name s).1 h).symm
  | some d => exact ((q.addModule W name s).2 d h).trans (by rw [addHeld_det q W]; exact ((addModule_is W name s).2 d h).symm)
theorem addRef_det (name : T) (s : St O S) : F.addRef W name s = addRef_ W name s := by
  cases h : (W.call (.str name) s).1 with
  | none => exact ((q.addRef W name s).1 h).trans ((law.addRef W name s).1 h).symm
  | some o => exact ((q.addRef W name s).2 o h).trans ((addModule_det q W _ _).trans ((law.addRef W name s).2 o h).symm)
theorem addObject_det (name : O) (s : St O S) : F.addObject W name s = addObject_ W name s := by
  obtain ⟨c, t, e⟩ : ∃ c t, addModule_ W name s = .val c t := by
    cases h : s.modules with
    | none => exact ⟨_, _, (addModule_is W name s).1 h⟩
    | some d => exact ⟨_, _, (addModule_is W name s).2 d h⟩
  have h := q.addObject W name s c t ((addModule_det q W name s).trans e)
  have k := law.addObject W name s c t e
  cases m : c with
  | none => exact (h.1 m).trans (k.1 m).symm
  | some mod =>
    have h := h.2 mod m
    have k := k.2 mod m
    cases r : (W.call (.weakref mod) t).1 with
    | none => exact (h.1 r).trans (k.1 r).symm
    | some ref =>
      have h := h.2 ref r
      have k := k.2 ref r
      generalize W.eff (.drop mod) (W.call (.weakref mod) t).2 = u at h k
      cases x : W.target ref u with
      | some m => exact (h.1 m x).trans (k.1 m x).symm
      | none =>
        by_cases y : u.exc = none
        · exact ((h.2 x).2 y).trans ((k.2 x).2 y).symm
        · exact ((h.2 x).1 y).trans ((k.2 x).1 y).symm
theorem addString_det (name : T) (s : St O S) : F.addString W name s = addString_ W name s := by
  cases h : (W.call (.str name) s).1 with
  | none => exact ((q.addString W name s).1 h).trans ((law.addString W name s).1 h).symm
  | some o => exact ((q.addString W name s).2 o h).trans ((addObject_det q W _ _).trans ((law.addString W name s).2 o h).symm)
theorem remove_det (name : O) (s : St O S) : F.remove W name s = remove_ W name s := by
  cases h : s.modules with
  | none => exact ((q.remove W name s).1 h).trans ((remove_is W name s).1 h).symm
  | some d =>
    obtain ⟨u, x, y⟩ : ∃ u, (W.dictExact d = true → u = (W.num (.dictPop d name) { s with exc := none }).2) ∧
        (W.dictExact d = false → (∀ e, (W.num (.delItem d name) { s with exc := none }).1 < 0 → (W.num (.delItem d name) { s with exc := none }).2.exc = some e → W.isKeyError e = true → u = { (W.num (.delItem d name) { s with exc := none }).2 with exc := none }) ∧
          ((∀ e, (W.num (.delItem d name) { s with exc := none }).1 < 0 → (W.num (.delItem d name) { s with exc := none }).2.exc = some e → W.isKeyError e = false) → u = (W.num (.delItem d name) { s with exc := none }).2)) := by
      generalize W.num (.delItem d name) { s with exc := none } = c
      cases W.dictExact d with
      | true => exact ⟨_, fun _ => rfl, fun h => by cases h⟩
      | false =>
        by_cases z : ∃ e, c.1 < 0 ∧ c.2.exc = some e ∧ W.isKeyError e = true
        · obtain ⟨e, a, b, k⟩ := z
          exact ⟨_, fun h => by (cases h), fun _ => ⟨fun _ _ _ _ => rfl, fun h => by rw [h e a b] at k; cases k⟩⟩
        · exact ⟨_, fun h => by (cases h), fun _ => ⟨fun e a b k => absurd ⟨e, a, b, k⟩ z, fun _ => rfl⟩⟩
    have h' := (q.remove W name s).2 d h u x y
    have k := (law.remove W name s).2 d h u x y
    cases e : s.exc with
    | none => exact (h'.1 e).trans (k.1 e).symm
    | some old =>
      cases n : u.exc with
      | none => exact ((h'.2 old e).1 n).trans ((k.2 old e).1 n).symm
      | some new => exact ((h'.2 old e).2 new n).trans ((k.2 old e).2 new n).symm
end
end PyLean.CoreLibs.Imd
