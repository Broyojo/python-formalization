import PyLean.CoreLibs.Sin.Proofs

/-! Sin: the laws of the functions as they are written, and that they leave one answer -/

namespace PyLean.CoreLibs.Sin
open PyLean.CoreLibs.Flp (T cs)

section
variable {O S : Type} (W : World O S)
theorem exc_if {R : Type} (e : Option O) (a b : R) : (e = none → (if e.isSome = true then a else b) = b) ∧ (e ≠ none → (if e.isSome = true then a else b) = a) := by
  cases e with
  | none => exact ⟨fun _ => rfl, fun h => absurd rfl h⟩
  | some _ => exact ⟨fun h => by (cases h), fun _ => rfl⟩
theorem makeFlags_is (c : Config) (s : St O S) : let n := W.call (.newSeq .flags) s
    (n.1 = none → makeFlags_ W c s = (none, n.2)) ∧
    ∀ f, n.1 = some f → ((setFlags_ W c f n.2).1 < 0 → makeFlags_ W c s = (none, (setFlags_ W c f n.2).2)) ∧ (0 ≤ (setFlags_ W c f n.2).1 → makeFlags_ W c s = (some f, (setFlags_ W c f n.2).2)) := by
  unfold makeFlags_
  rcases W.call (.newSeq .flags) s with ⟨_ | f, t⟩
  · exact ⟨fun _ => rfl, fun _ h => by cases h⟩
  · exact ⟨fun h => by (cases h), fun _ h => by cases h; exact ⟨fun p => if_pos p, fun p => if_neg (Int.not_lt.2 p)⟩⟩
theorem write_is (n : Int) : (some (bool_ W (not_ n)) : Option O) = some (if n = 0 then W.true_ else W.false_) := by
  unfold bool_ not_
  by_cases h : n = 0 <;> simp [h]
/-- The steps of _PySys_Create() one by one -/
theorem put_one {R : Type} {d : O} {k : T} {f : St O S → Option O × St O S} {s t : St O S} {o : Out} {error next : St O S → R} (h : Runs W d [.put k f] s o t) : (o ≠ .all → set_ W d k (f s) error next = error t) ∧ (o = .all → set_ W d k (f s) error next = next t) := by
  have e := set_run (W := W) (d := d) (k := k) (f := f) (l := []) (s := s) (error := error) (next := next) (fun r => match r with | (.all, s) => next s | (_, s) => error s) (fun _ => rfl) (fun _ => rfl)
  rw [runs_one W h] at e
  cases o
  · exact ⟨fun z => absurd rfl z, fun _ => e⟩
  · exact ⟨fun _ => e, fun z => by cases z⟩
  · exact ⟨fun _ => e, fun z => by cases z⟩
theorem put_two {R : Type} {d : O} {k k' : T} {f f' : St O S → Option O × St O S} {s t : St O S} {o : Out} {error next : St O S → R} (h : Runs W d [.put k f, .put k' f'] s o t) : (o ≠ .all → (set_ W d k (f s) error fun s => set_ W d k' (f' s) error next) = error t) ∧ (o = .all → (set_ W d k (f s) error fun s => set_ W d k' (f' s) error next) = next t) := by
  let fin : Out × St O S → R := fun r => match r with | (.all, s) => next s | (_, s) => error s
  have e := set_run (W := W) (d := d) (k := k) (f := f) (l := [.put k' f']) (s := s) (error := error) (next := fun s => set_ W d k' (f' s) error next) fin (fun _ => rfl) fun _ => set_run (l := []) fin (fun _ => rfl) fun _ => rfl
  rw [runs_one W h] at e
  cases o
  · exact ⟨fun z => absurd rfl z, fun _ => e⟩
  · exact ⟨fun _ => e, fun z => by cases z⟩
  · exact ⟨fun _ => e, fun z => by cases z⟩
/-- The parts of _PySys_Create(): from sys.lazy_modules on, and from sys.monitoring on -/
def createFails_ (s : St O S) : Status × Option O × St O S := (.err (cs "_PySys_Create") (cs "can't initialize sys module"), none, s)
def createLast_ (sys d : O) (s : St O S) : Status × Option O × St O S := match W.call (.module (cs "sys._jit") 1013) s with
  | (none, s) => createFails_ s
  | (some jit, s) => if (W.num (.store d (cs "_jit") jit) s).1 ≠ 0 then createFails_ (W.num (.store d (cs "_jit") jit) s).2 else (.ok, some sys, (W.num (.store d (cs "_jit") jit) s).2)
def createRest_ (h : St O S → Option O × St O S) (c : Config) (modules sys d : O) (s : St O S) : Status × Option O × St O S := match stderr_ W d s with
  | (.err f t, s) => (.err f t, none, s)
  | (.ok, s) => match initCore_ W h c d s with
  | (.err f t, s) => (.err f t, none, s)
  | (.ok, s) => if (W.num (.fixup sys (cs "sys") modules) s).1 < 0 then createFails_ (W.num (.fixup sys (cs "sys") modules) s).2 else
    set_ W d (cs "monitoring") (W.call .monitoring (W.num (.fixup sys (cs "sys") modules) s).2) createFails_ (createLast_ W sys d)
theorem createRest_is (h : St O S → Option O × St O S) (c : Config) (modules sys d : O) (t : St O S) : let r := createRest_ W h c modules sys d t
    let fails (u : St O S) : Prop := r = (.err (cs "_PySys_Create") (cs "can't initialize sys module"), none, u)
    let e := stderr_ W d t
    (e.1 ≠ .ok → r = (e.1, none, e.2)) ∧
    (e.1 = .ok → let i := initCore_ W h c d e.2
      (i.1 ≠ .ok → r = (i.1, none, i.2)) ∧
      (i.1 = .ok → let x := W.num (.fixup sys (cs "sys") modules) i.2
        (x.1 < 0 → fails x.2) ∧
        (0 ≤ x.1 → ∀ o t, Runs W d [.put (cs "monitoring") (W.call .monitoring)] x.2 o t →
          (o ≠ .all → fails t) ∧
          (o = .all → let j := W.call (.module (cs "sys._jit") 1013) t
            (j.1 = none → fails j.2) ∧
            ∀ jit, j.1 = some jit → let z := W.num (.store d (cs "_jit") jit) j.2
              (z.1 ≠ 0 → fails z.2) ∧ (z.1 = 0 → r = (.ok, some sys, z.2)))))) := by
  unfold createRest_
  rcases stderr_ W d t with ⟨_ | ⟨a, b⟩, s5⟩
  · refine ⟨fun z => absurd rfl z, fun _ => ?_⟩
    dsimp only
    rcases initCore_ W h c d s5 with ⟨_ | ⟨a, b⟩, s6⟩
    · refine ⟨fun z => absurd rfl z, fun _ => ?_⟩
      refine ⟨fun p => if_pos p, fun p o u r => ?_⟩
      dsimp only at r ⊢
      rw [if_neg (Int.not_lt.2 p)]
      have put := put_one W (error := createFails_) (next := createLast_ W sys d) r
      refine ⟨fun z => put.1 z, fun z => ?_⟩
      rw [put.2 z]
      unfold createLast_
      rcases W.call (.module (cs "sys._jit") 1013) u with ⟨_ | jit, s7⟩
      · exact ⟨fun _ => rfl, fun _ h => by cases h⟩
      · exact ⟨fun h => by (cases h), fun _ h => by cases h; exact ⟨fun p => if_pos p, fun p => if_neg fun n => n p⟩⟩
    · exact ⟨fun _ => rfl, fun h => by cases h⟩
  · exact ⟨fun _ => rfl, fun h => by cases h⟩
/-- _PySys_Create() behind PyDict_Copy() -/
def copied_ (h : St O S → Option O × St O S) (c : Config) (modules sys d : O) (x : Option O × St O S) : Status × Option O × St O S :=
  if x.1.isNone = true then createFails_ { x.2 with sysdictCopy := x.1 } else
    set_ W d (cs "modules") (some modules, { x.2 with sysdictCopy := x.1 }) createFails_ fun s => set_ W d (cs "lazy_modules") (W.call .lazyModules s) createFails_ (createRest_ W h c modules sys d)
theorem copied_is (h : St O S → Option O × St O S) (c : Config) (modules sys d : O) : ∀ (x : Option O × St O S),
    (x.1 = none → copied_ W h c modules sys d x = createFails_ { x.2 with sysdictCopy := x.1 }) ∧
    (x.1 ≠ none → ∀ o t, Runs W d [.put (cs "modules") (is modules), .put (cs "lazy_modules") (W.call .lazyModules)] { x.2 with sysdictCopy := x.1 } o t →
      (o ≠ .all → copied_ W h c modules sys d x = createFails_ t) ∧ (o = .all → copied_ W h c modules sys d x = createRest_ W h c modules sys d t))
  | (none, _) => ⟨fun _ => rfl, fun h => absurd rfl h⟩
  | (some _, _) => ⟨fun h => by (cases h), fun _ _ _ r => put_two W (error := createFails_) (next := createRest_ W h c modules sys d) r⟩
/-- _PySys_SetPreliminaryStderr() behind PyFile_NewStdPrinter() -/
def stderrFails_ (s : St O S) : Status × St O S := (.err (cs "_PySys_SetPreliminaryStderr") (cs "can't set preliminary stderr"), s)
def stderrRest_ (d : O) : Option O × St O S → Status × St O S
  | (none, s) => stderrFails_ s
  | (some v, s) => set_ W d (cs "stderr") (some v, s) stderrFails_ fun s => set_ W d (cs "__stderr__") (some v, s) stderrFails_ fun s => (.ok, s)
theorem stderrRest_is (d : O) : ∀ (p : Option O × St O S), (p.1 = none → stderrRest_ W d p = stderrFails_ p.2) ∧
    ∀ v, p.1 = some v → ∀ o t, Runs W d [.put (cs "stderr") (is v), .put (cs "__stderr__") (is v)] p.2 o t → (o = .all → stderrRest_ W d p = (.ok, t)) ∧ (o ≠ .all → stderrRest_ W d p = stderrFails_ t)
  | (none, _) => ⟨fun _ => rfl, fun _ h => by cases h⟩
  | (some _, _) => ⟨fun h => by (cases h), fun _ h _ _ r => by cases h; exact (put_two W (error := stderrFails_) (next := fun s => (.ok, s)) r).symm⟩
end

theorem law : Law fns where
  versionInfo W s := by
    dsimp only [fns]
    unfold versionInfo_
    rcases W.call (.newSeq .versionInfo) s with ⟨_ | v, t⟩
    · exact ⟨fun _ => rfl, fun _ h => by cases h⟩
    · exact ⟨fun h => by (cases h), fun _ h => by cases h; exact exc_if _ _ _⟩
  setFlags W c flags s l ok t hl hf := by
    rw [flags_one W hl] at hf
    have e := fills_one W hf
    have k := setFlags_is W c flags s
    rw [e] at k
    exact ⟨fun h => by rw [h] at k; exact k, fun h => by rw [h] at k; exact k⟩
  makeFlags W c s := makeFlags_is W c s
  implInfo W v s := implInfo_is W v s
  abiInfo W s := abiInfo_is W s
  builtinNames W s := by
    dsimp only [fns]
    unfold builtinNames_
    rcases W.call .builtinNames s with ⟨_ | l, t⟩
    · exact ⟨fun _ => rfl, fun _ h => by cases h⟩
    · exact ⟨fun h => by (cases h), fun _ h => by cases h; exact ⟨fun p => if_pos p, fun p => if_neg fun n => n p⟩⟩
  stdlibNames W s := by
    dsimp only [fns]
    unfold stdlibNames_
    rcases W.call (.newTuple W.stdlibNames.length) s with ⟨_ | v, t⟩
    · exact ⟨fun _ => rfl, fun _ h => by cases h⟩
    · refine ⟨fun h => by (cases h), fun _ h ok u f => ?_⟩
      cases h
      have e := fills_one W f
      dsimp only at e ⊢
      rw [names_is, e]
      exact ⟨fun z => by rw [z], fun z => by rw [z]⟩
  stderr W d s := stderrRest_is W d _
  initCore W h c d s o t r := by
    have e := runs_one W r
    dsimp only [fns] at e ⊢
    rw [initCore_is, e]
    refine ⟨fun z => by cases o <;> first | exact absurd rfl z | rfl, fun z => ?_⟩
    rw [z]
    unfold coreRest_
    dsimp only
    unfold coreMid_
    rcases versionInfo_ W t with ⟨_ | v, w⟩
    · exact ⟨fun _ => rfl, fun _ h => by cases h⟩
    refine ⟨fun h => by (cases h), fun _ h o u r => ?_⟩
    cases h
    have e := runs_one W r
    dsimp only at e ⊢
    rw [e]
    refine ⟨fun z => by cases o <;> first | exact absurd rfl z | rfl, fun z => ?_⟩
    rw [z]
    exact (exc_if _ _ _).symm
  updateConfig W c d s o t r := by
    have e := runs_one W r
    dsimp only [fns]
    rw [updateConfig_is, e]
    refine ⟨fun z => by cases o <;> first | exact absurd rfl z | rfl, fun z => ?_⟩
    rw [z]
    unfold configRest_
    dsimp only
    rcases W.call (.newSeq .flags) t with ⟨_ | f, w⟩
    · exact ⟨fun _ => rfl, fun _ h => by cases h⟩
    refine ⟨fun h => by (cases h), fun _ h => ?_⟩
    cases h
    refine ⟨fun p => if_pos p, fun p => ?_⟩
    dsimp only
    rw [if_neg (Int.not_lt.2 p)]
    refine ⟨fun p => if_pos p, fun p o u r => ?_⟩
    rw [if_neg (Int.not_lt.2 p), write_is]
    have k := put_one W (error := fun s => ((-1 : Int), s)) (next := fun s => if s.exc.isSome = true then (-1, s) else (0, s)) r
    refine ⟨fun z => (k.2 z.1).trans ((exc_if _ _ _).1 z.2), fun z => ?_⟩
    by_cases a : o = .all
    · exact (k.2 a).trans ((exc_if _ _ _).2 fun b => z ⟨a, b⟩)
    · exact k.1 a
  create W h c s := by
    dsimp only [fns]
    unfold create_
    rcases W.call .modules s with ⟨_ | modules, s1⟩
    · exact ⟨fun _ => rfl, fun _ h => by cases h⟩
    refine ⟨fun h => by (cases h), fun _ h => ?_⟩
    cases h
    dsimp only
    rcases W.call (.module (cs "sys") 1013) s1 with ⟨_ | sys, s2⟩
    · exact ⟨fun _ => rfl, fun _ h => by cases h⟩
    refine ⟨fun h => by (cases h), fun _ h => ?_⟩
    cases h
    dsimp only
    rcases W.call (.moduleDict sys) s2 with ⟨_ | d, s3⟩
    · exact ⟨fun _ => rfl, fun _ h => by cases h⟩
    refine ⟨fun h => by (cases h), fun _ h => ?_⟩
    cases h
    dsimp only
    have k := copied_is W h c modules sys d (W.call (.copy d) { s3 with sysdict := some d })
    refine ⟨fun z => k.1 z, fun z o t r => ⟨fun a => (k.2 z o t r).1 a, fun a => ?_⟩⟩
    have e := (k.2 z o t r).2 a
    have k := createRest_is W h c modules sys d t
    dsimp only at k
    rw [← e] at k
    exact k
  finiTypes _ _ := rfl

/-! What has the laws gives the answers of the functions as they are written. -/
section
variable {F : Fns} (q : Law F) {O S : Type} (W : World O S)
include q
theorem versionInfo_det (s : St O S) : F.versionInfo W s = versionInfo_ W s := by
  have h := q.versionInfo W s
  have k := law.versionInfo W s
  cases n : (W.call (.newSeq .versionInfo) s).1 with
  | none => exact (h.1 n).trans (k.1 n).symm
  | some v =>
    by_cases e : (stored W v 0 [.long 3, .long 15, .long 2, .str (cs "final"), .long 0] (W.call (.newSeq .versionInfo) s).2).exc = none
    · exact ((h.2 v n).1 e).trans ((k.2 v n).1 e).symm
    · exact ((h.2 v n).2 e).trans ((k.2 v n).2 e).symm
theorem setFlags_det (c : Config) (o : O) (s : St O S) : F.setFlags W c o s = setFlags_ W c o s := by
  have h := q.setFlags W c o s _ _ _ (flags_are W c) (fill_is W o _ 0 s)
  have k := law.setFlags W c o s _ _ _ (flags_are W c) (fill_is W o _ 0 s)
  cases b : (fill_ W o 0 (flagList_ W c) s).1 with
  | true => exact (h.1 b).trans (k.1 b).symm
  | false => exact (h.2 b).trans (k.2 b).symm
theorem makeFlags_det (c : Config) (s : St O S) : F.makeFlags W c s = makeFlags_ W c s := by
  have h := q.makeFlags W c s
  have k := makeFlags_is W c s
  cases n : (W.call (.newSeq .flags) s).1 with
  | none => exact (h.1 n).trans (k.1 n).symm
  | some f =>
    replace h := h.2 f n
    replace k := k.2 f n
    dsimp only at h
    rw [setFlags_det q W c f] at h
    rcases Int.lt_or_le (setFlags_ W c f (W.call (.newSeq .flags) s).2).1 0 with p | p
    · exact (h.1 p).trans (k.1 p).symm
    · exact (h.2 p).trans (k.2 p).symm
theorem implInfo_det (v : O) (s : St O S) : F.implInfo W v s = implInfo_ W v s := space_one W (q.implInfo W v s) (implInfo_is W v s)
theorem abiInfo_det (s : St O S) : F.abiInfo W s = abiInfo_ W s := space_one W (q.abiInfo W s) (abiInfo_is W s)
theorem builtinNames_det (s : St O S) : F.builtinNames W s = builtinNames_ W s := by
  have h := q.builtinNames W s
  have k := law.builtinNames W s
  cases n : (W.call .builtinNames s).1 with
  | none => exact (h.1 n).trans (k.1 n).symm
  | some l =>
    by_cases p : (W.num (.sort l) (W.call .builtinNames s).2).1 = 0
    · exact ((h.2 l n).2 p).trans ((k.2 l n).2 p).symm
    · exact ((h.2 l n).1 p).trans ((k.2 l n).1 p).symm
theorem stdlibNames_det (s : St O S) : F.stdlibNames W s = stdlibNames_ W s := by
  have h := q.stdlibNames W s
  have k := law.stdlibNames W s
  cases n : (W.call (.newTuple W.stdlibNames.length) s).1 with
  | none => exact (h.1 n).trans (k.1 n).symm
  | some v =>
    have h := h.2 v n _ _ (fill_is W v _ 0 _)
    have k := k.2 v n _ _ (fill_is W v _ 0 _)
    cases b : (fill_ W v 0 (W.stdlibNames.map fun t => W.call (.str t)) (W.call (.newTuple W.stdlibNames.length) s).2).1 with
    | false => exact (h.1 b).trans (k.1 b).symm
    | true => exact (h.2 b).trans (k.2 b).symm
theorem stderr_det (d : O) (s : St O S) : F.stderr W d s = stderr_ W d s := by
  have h := q.stderr W d s
  have k := law.stderr W d s
  cases n : (W.call (.printer (W.num .filenoStderr s).1) (W.num .filenoStderr s).2).1 with
  | none => exact (h.1 n).trans (k.1 n).symm
  | some v =>
    have h := h.2 v n _ _ (run_is W d _ _)
    have k := k.2 v n _ _ (run_is W d _ _)
    by_cases o : (run_ W d [.put (cs "stderr") (is v), .put (cs "__stderr__") (is v)] (W.call (.printer (W.num .filenoStderr s).1) (W.num .filenoStderr s).2).2).1 = .all
    · exact (h.1 o).trans (k.1 o).symm
    · exact (h.2 o).trans (k.2 o).symm
theorem initCore_det (g : St O S → Option O × St O S) (c : Config) (d : O) (s : St O S) : F.initCore W g c d s = initCore_ W g c d s := by
  have e1 : F.builtinNames W = builtinNames_ W := funext (builtinNames_det q W)
  have e2 : F.stdlibNames W = stdlibNames_ W := funext (stdlibNames_det q W)
  have h := q.initCore W g c d s _ _ (run_is W d _ s)
  have k := law.initCore W g c d s _ _ (run_is W d _ s)
  rw [e1, e2] at h
  by_cases o : (run_ W d (coreBefore W d g (builtinNames_ W) (stdlibNames_ W)) s).1 = .all
  · replace h := h.2 o
    replace k := k.2 o
    dsimp only at h
    rw [versionInfo_det q W] at h
    cases n : (versionInfo_ W (run_ W d (coreBefore W d g (builtinNames_ W) (stdlibNames_ W)) s).2).1 with
    | none => exact (h.1 n).trans (k.1 n).symm
    | some v =>
      have h := h.2 v n _ _ (run_is W d _ _)
      have k := k.2 v n _ _ (run_is W d _ _)
      rw [show F.implInfo W v = implInfo_ W v from funext (implInfo_det q W v), show F.makeFlags W c = makeFlags_ W c from funext (makeFlags_det q W c), show F.abiInfo W = abiInfo_ W from funext (abiInfo_det q W)] at h
      by_cases o : (run_ W d (coreAfter W v (implInfo_ W v) (makeFlags_ W c) (abiInfo_ W)) (versionInfo_ W (run_ W d (coreBefore W d g (builtinNames_ W) (stdlibNames_ W)) s).2).2).1 = .all
      · by_cases e : (run_ W d (coreAfter W v (implInfo_ W v) (makeFlags_ W c) (abiInfo_ W)) (versionInfo_ W (run_ W d (coreBefore W d g (builtinNames_ W) (stdlibNames_ W)) s).2).2).2.exc = none
        · exact ((h.2 o).2 e).trans ((k.2 o).2 e).symm
        · exact ((h.2 o).1 e).trans ((k.2 o).1 e).symm
      · exact (h.1 o).trans (k.1 o).symm
  · exact (h.1 o).trans (k.1 o).symm
theorem updateConfig_det (c : Config) (d : O) (s : St O S) : F.updateConfig W c d s = updateConfig_ W c d s := by
  have h := q.updateConfig W c d s _ _ (run_is W d _ s)
  have k := law.updateConfig W c d s _ _ (run_is W d _ s)
  by_cases o : (run_ W d (configSteps W c) s).1 = .all
  · replace h := h.2 o
    replace k := k.2 o
    cases n : (W.call (.newSeq .flags) (run_ W d (configSteps W c) s).2).1 with
    | none => exact (h.1 n).trans (k.1 n).symm
    | some f =>
      replace h := h.2 f n
      replace k := k.2 f n
      dsimp only at h
      rw [setFlags_det q W c f] at h
      generalize W.call (.newSeq .flags) (run_ W d (configSteps W c) s).2 = x at h k
      rcases Int.lt_or_le (setFlags_ W c f x.2).1 0 with p | p
      · exact (h.1 p).trans (k.1 p).symm
      · replace h := h.2 p
        replace k := k.2 p
        rcases Int.lt_or_le (W.num (.setAttr (cs "flags") f) (setFlags_ W c f x.2).2).1 0 with p | p
        · exact (h.1 p).trans (k.1 p).symm
        · have h := h.2 p _ _ (run_is W d _ _)
          have k := k.2 p _ _ (run_is W d _ _)
          by_cases z : (run_ W d [.put (cs "dont_write_bytecode") (is (if c.writeBytecode = 0 then W.true_ else W.false_))] (W.num (.setAttr (cs "flags") f) (setFlags_ W c f x.2).2).2).1 = .all ∧ (run_ W d [.put (cs "dont_write_bytecode") (is (if c.writeBytecode = 0 then W.true_ else W.false_))] (W.num (.setAttr (cs "flags") f) (setFlags_ W c f x.2).2).2).2.exc = none
          · exact (h.1 z).trans (k.1 z).symm
          · exact (h.2 z).trans (k.2 z).symm
  · exact (h.1 o).trans (k.1 o).symm
theorem create_det (g : St O S → Option O × St O S) (c : Config) (s : St O S) : F.create W g c s = create_ W g c s := by
  have h := q.create W g c s
  have k := law.create W g c s
  have e1 : ∀ d s, F.stderr W d s = stderr_ W d s := stderr_det q W
  have e2 : ∀ d s, F.initCore W g c d s = initCore_ W g c d s := initCore_det q W g c
  simp only [e1, e2] at h
  cases n1 : (W.call .modules s).1 with
  | none => exact (h.1 n1).trans (k.1 n1).symm
  | some modules =>
    replace h := h.2 _ n1
    replace k := k.2 _ n1
    generalize (W.call .modules s).2 = s1 at h k
    cases n2 : (W.call (.module (cs "sys") 1013) s1).1 with
    | none => exact (h.1 n2).trans (k.1 n2).symm
    | some sys =>
      replace h := h.2 _ n2
      replace k := k.2 _ n2
      generalize (W.call (.module (cs "sys") 1013) s1).2 = s2 at h k
      cases n3 : (W.call (.moduleDict sys) s2).1 with
      | none => exact (h.1 n3).trans (k.1 n3).symm
      | some d =>
        replace h := h.2 _ n3
        replace k := k.2 _ n3
        generalize W.call (.copy d) { (W.call (.moduleDict sys) s2).2 with sysdict := some d } = x at h k
        by_cases n4 : x.1 = none
        · exact (h.1 n4).trans (k.1 n4).symm
        · have h := h.2 n4 _ _ (run_is W d _ _)
          have k := k.2 n4 _ _ (run_is W d _ _)
          generalize run_ W d [.put (cs "modules") (is modules), .put (cs "lazy_modules") (W.call .lazyModules)] { x.2 with sysdictCopy := x.1 } = y at h k
          by_cases o : y.1 = .all
          · replace h := h.2 o
            replace k := k.2 o
            dsimp only [fns] at h k
            generalize stderr_ W d y.2 = e at h k
            by_cases n5 : e.1 = .ok
            · replace h := h.2 n5
              replace k := k.2 n5
              generalize initCore_ W g c d e.2 = i at h k
              by_cases n6 : i.1 = .ok
              · replace h := h.2 n6
                replace k := k.2 n6
                generalize W.num (.fixup sys (cs "sys") modules) i.2 = x at h k
                rcases Int.lt_or_le x.1 0 with p | p
                · exact (h.1 p).trans (k.1 p).symm
                · have h := h.2 p _ _ (run_is W d _ _)
                  have k := k.2 p _ _ (run_is W d _ _)
                  generalize run_ W d [.put (cs "monitoring") (W.call .monitoring)] x.2 = y at h k
                  by_cases o : y.1 = .all
                  · replace h := h.2 o
                    replace k := k.2 o
                    cases n7 : (W.call (.module (cs "sys._jit") 1013) y.2).1 with
                    | none => exact (h.1 n7).trans (k.1 n7).symm
                    | some jit =>
                      replace h := h.2 _ n7
                      replace k := k.2 _ n7
                      by_cases z : (W.num (.store d (cs "_jit") jit) (W.call (.module (cs "sys._jit") 1013) y.2).2).1 = 0
                      · exact (h.2 z).trans (k.2 z).symm
                      · exact (h.1 z).trans (k.1 z).symm
                  · exact (h.1 o).trans (k.1 o).symm
              · exact (h.1 n6).trans (k.1 n6).symm
            · exact (h.1 n5).trans (k.1 n5).symm
          · exact (h.1 o).trans (k.1 o).symm
theorem finiTypes_det (s : St O S) : F.finiTypes W s = finiTypes_ W s := (q.finiTypes W s).trans (law.finiTypes W s).symm
end
end PyLean.CoreLibs.Sin
