import PyLean.ImportSys.ExtSffl

/-!
Properties of `spec_from_file_location` and `FileFinder._get_spec` (`ImportSys/ExtSffl.lean`).
-/

namespace PyLean.ImportSys.Ext

open PyLean.ImportSys PyLean.ImportSys.CachePath

/-- What `submodule_search_locations` ends as (`:608-613`): an empty list gets the location's
directory when the location is not empty; anything else stays. -/
def sfflFinal (location : UStr) (v : Option (List UStr)) : Option (List UStr) :=
  if v = some [] ∧ location ≠ [] then some [(pathSplit location).1] else v

theorem sfflFind_prefix (location : UStr) (cls : Nat) (sfx : List UStr)
    (rest : List (Nat × List UStr)) (hm : sfx.any (fun s => s.isSuffixOf location) = true) :
    ∀ pre : List (Nat × List UStr), (∀ p ∈ pre, p.2.any (fun s => s.isSuffixOf location) = false) →
      sfflFind location (pre ++ (cls, sfx) :: rest) = some cls
  | [], _ => by simp [sfflFind, hm]
  | p :: pre, h => by
    have hp := h p (by simp)
    have ih := sfflFind_prefix location cls sfx rest hm pre (fun q hq => h q (by simp [hq]))
    simp only [List.cons_append, sfflFind]
    rw [if_neg (by simp [hp]), ih]

theorem sfflFind_none (location : UStr) : ∀ ls : List (Nat × List UStr),
    (∀ p ∈ ls, p.2.any (fun s => s.isSuffixOf location) = false) → sfflFind location ls = none
  | [], _ => rfl
  | p :: ls, h => by
    have hp := h p (by simp)
    simp only [sfflFind]
    rw [if_neg (by simp [hp])]
    exact sfflFind_none location ls (fun q hq => h q (by simp [hq]))

/-- `spec_from_file_location` (`:546-615`) and `FileFinder._get_spec` (`:1351-1354`), for every
behaviour of the callbacks. Branches of the body, in source order, each with its clause:
* no location (`:559-569`): no loader gives `'<unknown>'` (clause 1); with a loader,
  `hasattr(loader, 'get_filename')`'s exception propagates (clause 2), false gives `'<unknown>'`
  (clause 3), true gives `loader.get_filename(name)`, called with the `name` argument (clause 4), whose `ImportError` (a subclass
  included) gives `'<unknown>'` (clause 5) and other exceptions propagate (clause 6);
* a location (`:570-575`): `_os.fspath`'s exception propagates (a `bytes` path too, through
  `_path_abspath`) (clause 7); `_path_abspath`'s result is the location (clause 8), its `OSError`
  keeps the path as given (clause 9), another exception propagates (clause 10);
* the location step's exception ends the call, else the rest runs on its result (clause 11);
* a given loader is kept: with `submodule_search_locations` given, the spec is
  `ModuleSpec(name, loader, origin=location)` with those locations, an empty list getting the
  location's directory unless the location is empty (clause 12);
* no loader (`:585-592`): no class whose suffixes end the location gives `None` (clause 13);
  the first class that matches (after ones that do not) is called as `loader_class(name, location)`
  with the absolute location, its
  exception propagating (clause 14) and its result becoming the spec's loader, as if given
  (clause 15);
* `_POPULATE` (`:595-605`): `hasattr(loader, 'is_package')`'s exception propagates (clause 16);
  false leaves `None` (clause 17); `loader.is_package(name)` (called with `name`): its `ImportError` leaves `None`
  (clause 18), another exception propagates (clause 19); `bool()` of its result raising
  propagates (clause 20); true gives `[]` then the directory rule, false `None` (clause 21);
* `_get_spec`: `loader_class(fullname, path)` (called with `fullname`, then `path`), whose
  exception propagates (clause 22); else the spec of `spec_from_file_location(fullname, path,
  loader=loader, submodule_search_locations=smsl)`, unfolded: named `fullname`, with that loader,
  origin `_path_abspath(path)` (the path as given when that raises `OSError`; another exception
  propagating), and the locations `smsl` after the directory rule (clause 23).
Every callback is a function of all the arguments the source passes it and `E` is arbitrary, so a
call with a different name or location (`loader_class(location, location)`, `get_filename(None)`,
`is_package('')`) changes the outcome for some `E` and fails clauses 4, 14-15, 18-21 or 22-23.
The `sfflFinal` rule itself: an empty list and a nonempty location give `[dirname]`, an empty
location keeps `[]`, other values stay (clause 24). -/
def SfflRules : Prop :=
  ∀ (E : SfflEnv) (name : String),
    sfflLoc E name none none = .ok (u "<unknown>") ∧
    (∀ l e, E.hasGetFilename l = .error e → sfflLoc E name none (some l) = .error e) ∧
    (∀ l, E.hasGetFilename l = .ok false → sfflLoc E name none (some l) = .ok (u "<unknown>")) ∧
    (∀ l s, E.hasGetFilename l = .ok true → E.getFilename l name = .ok s →
      sfflLoc E name none (some l) = .ok s) ∧
    (∀ l e, E.hasGetFilename l = .ok true → E.getFilename l name = .error e → isImpErr e = true →
      sfflLoc E name none (some l) = .ok (u "<unknown>")) ∧
    (∀ l e, E.hasGetFilename l = .ok true → E.getFilename l name = .error e → isImpErr e = false →
      sfflLoc E name none (some l) = .error e) ∧
    (∀ p loader e, fspathStr p = .error e → sfflLoc E name (some p) loader = .error e) ∧
    (∀ p loader s a, fspathStr p = .ok s → pathAbspathFs E.fs s = .ok a →
      sfflLoc E name (some p) loader = .ok a) ∧
    (∀ p loader s e, fspathStr p = .ok s → pathAbspathFs E.fs s = .error e → isOSError e = true →
      sfflLoc E name (some p) loader = .ok s) ∧
    (∀ p loader s e, fspathStr p = .ok s → pathAbspathFs E.fs s = .error e → isOSError e = false →
      sfflLoc E name (some p) loader = .error e) ∧
    (∀ loc loader smsl,
      (∀ e, sfflLoc E name loc loader = .error e → sffl E name loc loader smsl = .error e) ∧
      (∀ location, sfflLoc E name loc loader = .ok location →
        sffl E name loc loader smsl = sfflRest E name location loader smsl)) ∧
    (∀ location l v, sfflRest E name location (some l) (.given v) =
      .ok (some { name, loader := some l, origin := location, smsl := sfflFinal location v })) ∧
    (∀ location smsl, (∀ p ∈ E.loaders, p.2.any (fun s => s.isSuffixOf location) = false) →
      sfflRest E name location none smsl = .ok none) ∧
    (∀ location smsl pre cls sfx rest e, E.loaders = pre ++ (cls, sfx) :: rest →
      (∀ p ∈ pre, p.2.any (fun s => s.isSuffixOf location) = false) →
      sfx.any (fun s => s.isSuffixOf location) = true → E.mkLoader cls name location = .error e →
      sfflRest E name location none smsl = .error e) ∧
    (∀ location smsl pre cls sfx rest l, E.loaders = pre ++ (cls, sfx) :: rest →
      (∀ p ∈ pre, p.2.any (fun s => s.isSuffixOf location) = false) →
      sfx.any (fun s => s.isSuffixOf location) = true → E.mkLoader cls name location = .ok l →
      sfflRest E name location none smsl = sfflRest E name location (some l) smsl) ∧
    (∀ location l e, E.hasIsPackage l = .error e →
      sfflRest E name location (some l) .populate = .error e) ∧
    (∀ location l, E.hasIsPackage l = .ok false →
      sfflRest E name location (some l) .populate =
        .ok (some { name, loader := some l, origin := location, smsl := none })) ∧
    (∀ location l e, E.hasIsPackage l = .ok true → E.isPackage l name = .error e → isImpErr e = true →
      sfflRest E name location (some l) .populate =
        .ok (some { name, loader := some l, origin := location, smsl := none })) ∧
    (∀ location l e, E.hasIsPackage l = .ok true → E.isPackage l name = .error e → isImpErr e = false →
      sfflRest E name location (some l) .populate = .error e) ∧
    (∀ location l e, E.hasIsPackage l = .ok true → E.isPackage l name = .ok (.error e) →
      sfflRest E name location (some l) .populate = .error e) ∧
    (∀ location l b, E.hasIsPackage l = .ok true → E.isPackage l name = .ok (.ok b) →
      sfflRest E name location (some l) .populate =
        .ok (some { name, loader := some l, origin := location,
                    smsl := if b then sfflFinal location (some []) else none })) ∧
    (∀ cls fullname path smsl e, E.mkLoader cls fullname path = .error e →
      ffGetSpecImpl E cls fullname path smsl = .error e) ∧
    (∀ cls fullname path smsl l, E.mkLoader cls fullname path = .ok l →
      ffGetSpecImpl E cls fullname path smsl =
        (match pathAbspathFs E.fs path with
          | .ok a => (.ok a : PyE UStr)
          | .error e => if isOSError e then .ok path else .error e).bind fun location =>
          .ok (some { name := fullname, loader := some l, origin := location,
                      smsl := sfflFinal location smsl })) ∧
    (∀ location, location ≠ [] → sfflFinal location (some []) = some [(pathSplit location).1]) ∧
    sfflFinal [] (some []) = some [] ∧
    (∀ location v, v ≠ some [] → sfflFinal location v = v)

theorem sfflRules_proven : SfflRules := by
  intro E name
  refine ⟨rfl, fun l e h => ?_, fun l h => ?_, fun l s h hg => ?_, fun l e h hg hi => ?_,
    fun l e h hg hi => ?_, fun p loader e h => ?_, fun p loader s a h ha => ?_,
    fun p loader s e h ha ho => ?_, fun p loader s e h ha ho => ?_,
    fun loc loader smsl => ⟨fun e h => ?_, fun location h => ?_⟩, fun location l v => ?_,
    fun location smsl h => ?_, fun location smsl pre cls sfx rest e hl hpre hm hk => ?_,
    fun location smsl pre cls sfx rest l hl hpre hm hk => ?_, fun location l e h => ?_,
    fun location l h => ?_, fun location l e h hp hi => ?_, fun location l e h hp hi => ?_,
    fun location l e h hp => ?_, fun location l b h hp => ?_, fun cls fullname path smsl e h => ?_,
    fun cls fullname path smsl l h => ?_, fun location h => ?_, ?_, fun location v h => ?_⟩
  · simp [sfflLoc, h, bind, Except.bind]
  · simp [sfflLoc, h, bind, Except.bind, pure, Except.pure]
  · simp [sfflLoc, h, hg, bind, Except.bind, pure, Except.pure]
  · simp [sfflLoc, h, hg, hi, bind, Except.bind, pure, Except.pure]
  · simp [sfflLoc, h, hg, hi, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
  · simp [sfflLoc, h, bind, Except.bind]
  · simp [sfflLoc, h, ha, bind, Except.bind, pure, Except.pure]
  · simp [sfflLoc, h, ha, ho, bind, Except.bind, pure, Except.pure]
  · simp [sfflLoc, h, ha, ho, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
  · simp [sffl, h, bind, Except.bind]
  · simp [sffl, h, bind, Except.bind]
  · unfold sfflFinal
    by_cases hv : v = some [] ∧ location ≠ []
    · simp [sfflRest, hv, bind, Except.bind, pure, Except.pure]
    · simp [sfflRest, hv, bind, Except.bind, pure, Except.pure]
  · simp [sfflRest, sfflFind_none location E.loaders h, bind, Except.bind, pure, Except.pure]
  · have hf := sfflFind_prefix location cls sfx rest hm pre hpre
    rw [← hl] at hf
    simp [sfflRest, hf, hk, bind, Except.bind]
  · have hf := sfflFind_prefix location cls sfx rest hm pre hpre
    rw [← hl] at hf
    simp [sfflRest, hf, hk, bind, Except.bind, pure, Except.pure]
  · simp [sfflRest, h, bind, Except.bind, pure, Except.pure]
  · simp [sfflRest, h, bind, Except.bind, pure, Except.pure]
  · simp [sfflRest, h, hp, hi, bind, Except.bind, pure, Except.pure]
  · simp [sfflRest, h, hp, hi, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw]
  · simp [sfflRest, h, hp, bind, Except.bind, pure, Except.pure]
  · unfold sfflFinal
    cases b <;> by_cases hl : location = [] <;>
      simp [sfflRest, h, hp, hl, bind, Except.bind, pure, Except.pure]
  · simp [ffGetSpecImpl, h, bind, Except.bind]
  · have hloc : sfflLoc E fullname (some (.str path)) (some l) =
        (match pathAbspathFs E.fs path with
          | .ok a => (.ok a : PyE UStr)
          | .error e => if isOSError e then .ok path else .error e) := by
      cases ha : pathAbspathFs E.fs path with
      | ok a => simp [sfflLoc, fspathStr, ha, bind, Except.bind, pure, Except.pure]
      | error e =>
        cases ho : isOSError e <;>
          simp [sfflLoc, fspathStr, ha, ho, bind, Except.bind, pure, Except.pure, throw, throwThe,
            MonadExceptOf.throw]
    rw [← hloc]
    cases hloc' : sfflLoc E fullname (some (.str path)) (some l) with
    | error e => simp [ffGetSpecImpl, sffl, h, hloc', bind, Except.bind]
    | ok location =>
      simp only [ffGetSpecImpl, sffl, h, hloc', bind, Except.bind, Except.bind]
      unfold sfflFinal
      by_cases hv : smsl = some [] ∧ location ≠ []
      · simp [sfflRest, hv, bind, Except.bind, pure, Except.pure]
      · simp [sfflRest, hv, bind, Except.bind, pure, Except.pure]
  · simp [sfflFinal, h]
  · simp [sfflFinal]
  · simp [sfflFinal, h]

end PyLean.ImportSys.Ext
