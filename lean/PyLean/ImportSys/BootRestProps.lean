import PyLean.ImportSys.BootRest
import PyLean.ImportSys.LocksExit

/-!
Properties of the models in `ImportSys/BootRest.lean`.
-/

namespace PyLean.ImportSys.Spec

open PyLean.ImportSys

/-! ### `_wrap` -/

/-- `_wrap(new, old)`, `Lib/importlib/_bootstrap.py:40-45`, for any `old` object (attribute
reads may raise) and any `new` (its stores, its `__dict__` and the `update` call may raise and
change the state; an exception keeps what was already stored):
* per key: a read of `old.k` raising anything but `AttributeError` propagates before any store;
  an `AttributeError` skips the key; otherwise `new.k = old.k` is stored, and a store that raises
  (any class) stops the loop with its exception;
* the keys are exactly `__module__`, `__name__`, `__qualname__`, `__doc__`, in that order: when
  `old` has all four and every store succeeds, `new.__dict__.update(old.__dict__)` follows on the
  state after the fourth store, and its outcome (`None` on success) is the result;
* once the loop is done, `new.__dict__`, its `update` and `old.__dict__` raising propagate with
  the four stores kept (a class `new`, whose `__dict__` is a `mappingproxy` without `update`,
  gets its names set and then `AttributeError`). -/
def WrapRules : Prop :=
  ∀ (S α : Type) (O : Ops α) (W : WrapOps S α) (old : α),
    (∀ k ks e s, O.getattr old k = .error e → e.cls ≠ "AttributeError" →
      wrapLoop O W old (k :: ks) s = (s, .error e)) ∧
    (∀ k ks e s, O.getattr old k = .error e → e.cls = "AttributeError" →
      wrapLoop O W old (k :: ks) s = wrapLoop O W old ks s) ∧
    (∀ k ks v s, O.getattr old k = .ok v →
      (∀ s1 e, W.setattr k v s = (s1, .error e) → wrapLoop O W old (k :: ks) s = (s1, .error e)) ∧
      (∀ s1, W.setattr k v s = (s1, .ok ()) → wrapLoop O W old (k :: ks) s = wrapLoop O W old ks s1)) ∧
    (∀ s, wrapLoop O W old [] s = (s, .ok ())) ∧
    (∀ s v1 v2 v3 v4 s1 s2 s3 s4 d u od,
      O.getattr old "__module__" = .ok v1 → W.setattr "__module__" v1 s = (s1, .ok ()) →
      O.getattr old "__name__" = .ok v2 → W.setattr "__name__" v2 s1 = (s2, .ok ()) →
      O.getattr old "__qualname__" = .ok v3 → W.setattr "__qualname__" v3 s2 = (s3, .ok ()) →
      O.getattr old "__doc__" = .ok v4 → W.setattr "__doc__" v4 s3 = (s4, .ok ()) →
      W.newDict s4 = .ok d → O.getattr d "update" = .ok u → O.getattr old "__dict__" = .ok od →
      wrapG O W old s = ((W.call u od s4).1,
        (match (W.call u od s4).2 with | .ok () => .ok O.none | .error e => .error e : PyE α))) ∧
    (∀ s s1 e, wrapLoop O W old wrapKeys s = (s1, .error e) → wrapG O W old s = (s1, .error e)) ∧
    (∀ s s1, wrapLoop O W old wrapKeys s = (s1, .ok ()) →
      (∀ e, W.newDict s1 = .error e → wrapG O W old s = (s1, .error e)) ∧
      (∀ d e, W.newDict s1 = .ok d → O.getattr d "update" = .error e →
        wrapG O W old s = (s1, .error e)) ∧
      (∀ d u e, W.newDict s1 = .ok d → O.getattr d "update" = .ok u →
        O.getattr old "__dict__" = .error e → wrapG O W old s = (s1, .error e)))

theorem wrapRules_proven : WrapRules := by
  intro S α O W old
  refine ⟨fun k ks e s h hc => ?_, fun k ks e s h hc => ?_, fun k ks v s h => ⟨fun s1 e hs => ?_,
    fun s1 hs => ?_⟩, fun s => rfl, fun s v1 v2 v3 v4 s1 s2 s3 s4 d u od h1 g1 h2 g2 h3 g3 h4 g4
    hd hu ho => ?_, fun s s1 e hl => ?_, fun s s1 hl => ⟨fun e hd => ?_, fun d e hd hu => ?_,
    fun d u e hd hu ho => ?_⟩⟩
  · simp [wrapLoop, hasattrO, h, hc, throw, throwThe, MonadExceptOf.throw]
  · simp [wrapLoop, hasattrO, h, hc, pure, Except.pure]
  · simp [wrapLoop, hasattrO, h, hs, pure, Except.pure]
  · simp [wrapLoop, hasattrO, h, hs, pure, Except.pure]
  · simp only [wrapG, wrapKeys, wrapLoop, hasattrO, h1, h2, h3, h4, g1, g2, g3, g4, pure,
      Except.pure]
    simp only [hd, hu, ho]
    rcases W.call u od s4 with ⟨s5, r⟩
    cases r <;> rfl
  · simp [wrapG, hl]
  · simp [wrapG, hl, hd]
  · simp [wrapG, hl, hd, hu]
  · simp [wrapG, hl, hd, hu, ho]

/-! ### `BuiltinImporter.exec_module`, `FrozenImporter.exec_module` -/

/-- `BuiltinImporter.exec_module(module)` (`:918-921`) through `_call_with_frames_removed`
(`:483-491`), for any `_imp.exec_builtin`: it is called once with `module` itself; whatever it
returns, the result is `None`, with its state; its exception propagates unchanged. -/
def BuiltinExecRules : Prop :=
  ∀ (S α : Type) (O : Ops α) (exb : α → SE S α) (module : α) (s : S),
    (∀ s1 v, exb module s = (s1, .ok v) → builtinExecModule O exb module s = (s1, .ok O.none)) ∧
    (∀ s1 e, exb module s = (s1, .error e) → builtinExecModule O exb module s = (s1, .error e))

theorem builtinExecRules_proven : BuiltinExecRules := by
  intro S α O exb module s
  exact ⟨fun s1 v h => by simp [builtinExecModule, callWFR, h],
    fun s1 e h => by simp [builtinExecModule, callWFR, h]⟩

/-- `FrozenImporter.exec_module(module)` (`:1090-1095`) through `_call_with_frames_removed`, for
any module and spec objects, any `_imp.get_frozen_object` and any `exec`:
* `module.__spec__` or `spec.name` raising (any class) propagates with nothing called;
* `_imp.get_frozen_object` is called with `spec.name` itself, and its exception propagates
  before `module.__dict__` is read;
* then `module.__dict__` raising propagates; else `exec(code, module.__dict__)` runs on the code
  object it returned, its exception propagates, and otherwise the result is `None`. -/
def FrozenExecRules : Prop :=
  ∀ (S α : Type) (O : Ops α) (getFrozen : α → SE S α) (execCode : α → α → SE S Unit)
    (module : α) (s : S),
    let r := frozenExecModule O getFrozen execCode module s
    (∀ e, O.getattr module "__spec__" = .error e → r = (s, .error e)) ∧
    ∀ spec, O.getattr module "__spec__" = .ok spec →
      (∀ e, O.getattr spec "name" = .error e → r = (s, .error e)) ∧
      ∀ name, O.getattr spec "name" = .ok name →
        (∀ s1 e, getFrozen name s = (s1, .error e) → r = (s1, .error e)) ∧
        ∀ s1 code, getFrozen name s = (s1, .ok code) →
          (∀ e, O.getattr module "__dict__" = .error e → r = (s1, .error e)) ∧
          ∀ d, O.getattr module "__dict__" = .ok d →
            (∀ s2 e, execCode code d s1 = (s2, .error e) → r = (s2, .error e)) ∧
            (∀ s2, execCode code d s1 = (s2, .ok ()) → r = (s2, .ok O.none))

theorem frozenExecRules_proven : FrozenExecRules := by
  intro S α O getFrozen execCode module s
  dsimp only
  refine ⟨fun e h => by simp [frozenExecModule, h], fun spec hs => ⟨fun e h => by
    simp [frozenExecModule, hs, h], fun name hn => ⟨fun s1 e h => by
    simp [frozenExecModule, callWFR, hs, hn, h], fun s1 code hc => ⟨fun e h => by
    simp [frozenExecModule, callWFR, hs, hn, hc, h], fun d hd => ⟨fun s2 e h => by
    simp [frozenExecModule, callWFR, hs, hn, hc, hd, h], fun s2 h => by
    simp [frozenExecModule, callWFR, hs, hn, hc, hd, h]⟩⟩⟩⟩⟩

/-! ### `FrozenImporter.find_spec` -/

/-- `FrozenImporter.find_spec(fullname)` (`:1047-1075`) through `_call_with_frames_removed`, for
any class `cls`, any frozen-module table (`_imp.find_frozen`, abstract), any
`cls._resolve_filename`:
* a non-`str` `fullname`: `TypeError('find_frozen() argument 1 must be str, not T')`, nothing
  called;
* the table's exception propagates; a name it does not have gives `None`; reading `cls._ORIGIN`
  raising propagates;
* for an entry `(ispkg, origname)` and a `cls._ORIGIN` that is a true non-`None` object (as
  `FrozenImporter`'s `'frozen'`): the result is a `ModuleSpec(fullname, cls, origin=cls._ORIGIN)`
  whose `loader_state` is `namespace(filename=f, origname=origname)` for `(f, pkgdir)` what
  `cls._resolve_filename(origname, fullname, ispkg)` returned (its exception propagating), whose
  `submodule_search_locations` is `None` for a module and, for a package, `[pkgdir]` when
  `pkgdir` is true and `[]` otherwise, with `has_location` false and `cached` `None`; `bool()` of
  `pkgdir` raising propagates, and a true `pkgdir` for a module is the `AttributeError` of
  `None.insert`. -/
def FrozenFindSpecRules : Prop :=
  ∀ (S α : Type) (O : Ops α) (bootExt : Bool) (sffl : α → α → Option Bool → PyE α)
    (isPkgCall : α → α → PyR α α) (F : FrozenFindOps S α) (cls fullname : α) (s : S),
    let r := frozenFindSpec O bootExt sffl isPkgCall F cls fullname s
    (O.asStr fullname = none → r = (s, .error (.exc (.typeError
      s!"find_frozen() argument 1 must be str, not {clinicTp O fullname}")))) ∧
    ∀ fs, O.asStr fullname = some fs →
      (∀ s1 e, F.findFrozen fs s = (s1, .error e) → r = (s1, .error (.exc e))) ∧
      (∀ s1, F.findFrozen fs s = (s1, .ok none) → r = (s1, .ok none)) ∧
      ∀ s1 ispkg orig, F.findFrozen fs s = (s1, .ok (some (ispkg, orig))) →
        (∀ e, O.getattr cls "_ORIGIN" = .error e → r = (s1, .error (.exc e))) ∧
        ∀ o, O.getattr cls "_ORIGIN" = .ok o → O.isNone o = false → O.truthy o = .ok true →
          O.isNone (O.ofBool ispkg) = false → O.truthy (O.ofBool ispkg) = .ok ispkg →
          let orn := match orig with | some t => O.ofStr t | none => O.none
          (∀ s2 e, F.resolve orn fullname ispkg s1 = (s2, .error e) → r = (s2, .error (.exc e))) ∧
          ∀ s2 fn pd, F.resolve orn fullname ispkg s1 = (s2, .ok (fn, pd)) →
            let base : ModuleSpec α :=
              ⟨"ModuleSpec", fullname, cls, o, F.mkState fn orn, .none, false, O.none, []⟩
            (∀ e, O.truthy pd = .error e → r = (s2, .error (.exc e))) ∧
            (O.truthy pd = .ok false →
              r = (s2, .ok (some (.spec { base with smsl := if ispkg then .list [] else .none })))) ∧
            (O.truthy pd = .ok true →
              r = (s2, if ispkg then .ok (some (.spec { base with smsl := .list [pd] }))
                else .error (.exc (attrErr "NoneType" "insert"))))

theorem frozenFindSpecRules_proven : FrozenFindSpecRules := by
  intro S α O bootExt sffl isPkgCall F cls fullname s
  dsimp only
  refine ⟨fun h => by simp [frozenFindSpec, h], fun fs hfs => ⟨fun s1 e h => by
    simp [frozenFindSpec, callWFR, hfs, h], fun s1 h => by
    simp [frozenFindSpec, callWFR, hfs, h], fun s1 ispkg orig h => ⟨fun e ho => by
    simp [frozenFindSpec, callWFR, hfs, h, ho], fun o ho hon hot hpn hpt => ?_⟩⟩⟩
  have hsfl : specFromLoader O bootExt sffl isPkgCall fullname cls o (O.ofBool ispkg) =
      .ok (.spec ⟨"ModuleSpec", fullname, cls, o, O.none, if ispkg then .list [] else .none,
        false, O.none, []⟩) := by
    cases ispkg <;>
      simp [specFromLoader, sflOrigin, specInit, liftR, hon, hot, hpn, hpt, bind, Except.bind,
        pure, Except.pure]
  refine ⟨fun s2 e hr => ?_, fun s2 fn pd hr => ⟨fun e hp => ?_, fun hp => ?_, fun hp => ?_⟩⟩
  all_goals (cases orig <;> cases ispkg <;>
    simp_all [frozenFindSpec, callWFR])

/-! ### `_spec_from_module` -/

/-- `_spec_from_module(module, loader=None, origin=None)`, `Lib/importlib/_bootstrap.py:675-710`
(the 3.15.2 body: no `__cached__` read; `cached` is always `None`), for any module object
(attribute reads may raise), any loader, origin, `list()` and `==`:
* `module.__spec__` not `None` is returned as is; its read raising anything but
  `AttributeError` propagates;
* otherwise (missing or `None`) `module.__name__` raising propagates, `AttributeError` included;
* a full read: a loader argument (not `None`) and no origin argument, a module with `__name__`
  `n`, `__file__` `loc` (not `None`) and an iterable `__path__`: the spec is
  `ModuleSpec(n, loader, origin=o)` with `o = loader._ORIGIN` when that is true, else `loc`;
  `submodule_search_locations` is `list(module.__path__)`, `cached` is `None`, and
  `_set_fileattr` (what `has_location` returns) is the object `o == loc` returned, not
  converted to bool;
* without a loader argument `module.__loader__` is used, `None` when missing (`AttributeError`),
  and another exception of it propagates;
* an origin argument (not `None`) is kept as given, even when false, and `_ORIGIN` is not read;
* without a loader argument or an origin, `module.__loader__._ORIGIN` is the origin (so
  `_spec_from_module(sys)` gets `'built-in'`); `getattr(loader, '_ORIGIN', None)` raising
  anything but `AttributeError`, or `bool()` of the origin raising, propagates;
* `module.__file__` missing: `_set_fileattr` is `False`, the origin stays; another exception of
  it propagates;
* `module.__path__`, or `list()` of it, raising `AttributeError` gives no search locations;
  another exception propagates;
* `origin == location` raising propagates. -/
def SpecFromModuleRules : Prop :=
  ∀ (α : Type) (O : Ops α) (listOf : α → PyE (List α)) (eq : α → α → PyE α)
    (module loader origin : α),
    let r := specFromModule O listOf eq module loader origin
    let NoSpec := O.getattr module "__spec__" = .ok O.none ∨
      ∃ e, O.getattr module "__spec__" = .error e ∧ e.cls = "AttributeError"
    O.isNone O.none = true → O.truthy O.none = .ok false →
    (∀ sp, O.getattr module "__spec__" = .ok sp → O.isNone sp = false → r = .ok (.existing sp)) ∧
    (∀ e, O.getattr module "__spec__" = .error e → e.cls ≠ "AttributeError" → r = .error e) ∧
    (NoSpec → ∀ e, O.getattr module "__name__" = .error e → r = .error e) ∧
    (NoSpec → ∀ n, O.getattr module "__name__" = .ok n →
      -- the full read
      (∀ o b loc p xs fa, O.isNone loader = false → O.isNone origin = true →
        getattrD O loader "_ORIGIN" = .ok o → O.truthy o = .ok b →
        O.getattr module "__file__" = .ok loc → O.isNone loc = false →
        O.getattr module "__path__" = .ok p → listOf p = .ok xs →
        eq (if b then o else loc) loc = .ok fa →
        r = .ok (.built ⟨"ModuleSpec", n, loader, if b then o else loc, O.none, .list xs,
          false, O.none, []⟩ fa)) ∧
      -- no loader argument: module.__loader__; an origin argument is kept; no __file__ and
      -- no __path__
      (∀ l eF eP, O.isNone loader = true → O.getattr module "__loader__" = .ok l →
        O.isNone origin = false → O.getattr module "__file__" = .error eF →
        eF.cls = "AttributeError" → O.getattr module "__path__" = .error eP →
        eP.cls = "AttributeError" → r = .ok (.built ⟨"ModuleSpec", n, l, origin, O.none, .none,
          false, O.none, []⟩ (O.ofBool false))) ∧
      -- no loader at all: no _ORIGIN read, the origin is __file__; list() raising AttributeError
      (∀ eL loc p eP fa, O.isNone loader = true → O.getattr module "__loader__" = .error eL →
        eL.cls = "AttributeError" → origin = O.none →
        O.getattr module "__file__" = .ok loc → O.isNone loc = false →
        O.getattr module "__path__" = .ok p → listOf p = .error eP → eP.cls = "AttributeError" →
        eq loc loc = .ok fa → r = .ok (.built ⟨"ModuleSpec", n, loader, loc, O.none, .none,
          false, O.none, []⟩ fa)) ∧
      (∀ e, O.isNone loader = true → O.getattr module "__loader__" = .error e →
        e.cls ≠ "AttributeError" → r = .error e) ∧
      -- no loader argument, module.__loader__ present, no origin: the origin is that loader's
      -- `_ORIGIN` (`_spec_from_module(sys)` gets 'built-in'), true or not when there is no
      -- __file__
      (∀ l o b eF eP, O.isNone loader = true → O.getattr module "__loader__" = .ok l →
        O.isNone l = false → O.isNone origin = true →
        getattrD O l "_ORIGIN" = .ok o → O.truthy o = .ok b →
        O.getattr module "__file__" = .error eF → eF.cls = "AttributeError" →
        O.getattr module "__path__" = .error eP → eP.cls = "AttributeError" →
        r = .ok (.built ⟨"ModuleSpec", n, l, o, O.none, .none, false, O.none, []⟩
          (O.ofBool false))) ∧
      -- `getattr(loader, '_ORIGIN', None)` raising (not AttributeError), or `bool()` of the
      -- origin raising, propagates
      (∀ e, O.isNone loader = false → O.isNone origin = true →
        ((∃ loc, O.getattr module "__file__" = .ok loc) ∨
          ∃ eF, O.getattr module "__file__" = .error eF ∧ eF.cls = "AttributeError") →
        (getattrD O loader "_ORIGIN" = .error e ∨
          ∃ o, getattrD O loader "_ORIGIN" = .ok o ∧ O.truthy o = .error e) →
        r = .error e) ∧
      -- __file__, __path__, list() and == raising otherwise propagate
      (∀ e, O.isNone loader = false → O.getattr module "__file__" = .error e →
        e.cls ≠ "AttributeError" → r = .error e) ∧
      (∀ eF, O.isNone loader = false → O.isNone origin = false →
        O.getattr module "__file__" = .error eF → eF.cls = "AttributeError" →
        (∀ e, O.getattr module "__path__" = .error e → e.cls ≠ "AttributeError" → r = .error e) ∧
        (∀ p e, O.getattr module "__path__" = .ok p → listOf p = .error e →
          e.cls ≠ "AttributeError" → r = .error e)) ∧
      (∀ loc p xs e, O.isNone loader = false → O.isNone origin = false →
        O.getattr module "__file__" = .ok loc → O.isNone loc = false →
        O.getattr module "__path__" = .ok p → listOf p = .ok xs → eq origin loc = .error e →
        r = .error e))

theorem specFromModuleRules_proven : SpecFromModuleRules := by
  intro α O listOf eq module loader origin
  dsimp only
  intro hnn hnt
  have nospec : ∀ (P : PyE (SfmOut α) → Prop),
      (O.getattr module "__spec__" = .ok O.none ∨
        ∃ e, O.getattr module "__spec__" = .error e ∧ e.cls = "AttributeError") →
      P (sfmBuild O listOf eq module loader origin) →
      P (specFromModule O listOf eq module loader origin) := by
    intro P h hp
    rcases h with h | ⟨e, h, hc⟩
    · simp only [specFromModule, getattrOpt, h, pure, Except.pure, hnn, if_true]; exact hp
    · simp only [specFromModule, getattrOpt, h, hc, pure, Except.pure, if_true]; exact hp
  refine ⟨fun sp h hn => ?_, fun e h hc => ?_, fun hns e he => ?_, fun hns n hn => ?_⟩
  · simp [specFromModule, getattrOpt, h, hn, pure, Except.pure]
  · simp [specFromModule, getattrOpt, h, hc, throw, throwThe, MonadExceptOf.throw]
  · exact nospec (· = .error e) hns (by simp [sfmBuild, he, bind, Except.bind])
  · refine ⟨fun o b loc p xs fa hl ho hgo hb hf hfn hp hx he => ?_,
      fun l eF eP hl hgl ho hf hcf hp hcp => ?_,
      fun eL loc p eP fa hl hgl hcl ho hf hfn hp hx hcx he => ?_,
      fun e hl hgl hc => ?_,
      fun l o b eF eP hl hgl hln ho hgo hb hf hcf hp hcp => ?_,
      fun e hl ho hf hor => ?_, fun e hl hf hc => ?_,
      fun eF hl ho hf hcf => ⟨fun e hp hc => ?_, fun p e hp hx hc => ?_⟩,
      fun loc p xs e hl ho hf hfn hp hx he => ?_⟩
    · refine nospec (· = _) hns ?_
      cases b <;> simp only [Bool.false_eq_true, ite_true, ite_false] at he ⊢ <;>
        simp [sfmBuild, getattrOpt, specInit, hn, hl, ho, hgo, hb, hf, hfn, hp, hx, he, hnt,
          bind, Except.bind, pure, Except.pure]
    all_goals refine nospec (· = _) hns ?_
    all_goals first
      | (cases b <;> simp [sfmBuild, getattrOpt, specInit, hn, hl, hgl, hln, ho, hgo, hb, hf,
          hcf, hp, hcp, hnn, hnt, bind, Except.bind, pure, Except.pure]; done)
      | (rcases hf with ⟨loc, hf⟩ | ⟨eF, hf, hcf⟩ <;> rcases hor with hor | ⟨o, hor, hb⟩ <;>
          simp [sfmBuild, getattrOpt, hn, hl, ho, hf, hor, hnn, bind, Except.bind, pure,
            Except.pure, throw, throwThe, MonadExceptOf.throw, *]; done)
      | simp [sfmBuild, getattrOpt, getattrD, specInit, hn, hnn, hnt, *, bind, Except.bind,
          pure, Except.pure, throw, throwThe, MonadExceptOf.throw]

/-! ### `_handle_fromlist` -/

section
variable {S α ι : Type} (O : Ops α) (F : FlOps S α ι)

theorem hflLoop_succ (rc : Bool) (star : SE S Unit) (n : Nat) (it : ι) (s : S) :
    hflLoop O F rc star (n + 1) it s =
      match F.next it s with
      | (s1, .error e) => (s1, .error e)
      | (s1, .ok none) => (s1, .ok ())
      | (s1, .ok (some x)) =>
        match hflItem O F rc star x s1 with
        | (s2, .error e) => (s2, .error e)
        | (s2, .ok ()) => hflLoop O F rc star n it s2 := by
  simp only [hflLoop, SE.bind_apply]
  rcases F.next it s with ⟨s1, r⟩
  rcases r with e | _ | x
  · rfl
  · rfl
  · simp only [SE.bind_apply]
    rcases hflItem O F rc star x s1 with ⟨s2, r2⟩
    rcases r2 with e | ⟨⟩ <;> rfl

end

/-- `_handle_fromlist(module, fromlist, import_, *, recursive)`,
`Lib/importlib/_bootstrap.py:1392-1426`, through `_call_with_frames_removed`, for any module
(whose attributes may change as imports bind submodules), any iterable from-list and `__all__`
(iteration may raise, and may be changed by an import), any `import_` callback (fallible,
re-entrant) and any `sys.modules`; each loop step with fuel to spare:
* `iter(fromlist)` raising propagates; the loop ends when the iterator is exhausted and the
  result is `module` itself; `next()` raising propagates with the earlier imports' effects kept;
* a non-`str` item raises `TypeError(f"Item in ``from list'' must be str, not {T}")`, or with
  `recursive` `f"Item in {module.__name__ + '.__all__'} must be str, not {T}"`, where the read of
  `__name__` and the `+` propagate their exceptions;
* `'*'`, not recursive: `hasattr(module, '__all__')` raising (not `AttributeError`) propagates;
  without `__all__` the item is passed over; with it, `module.__all__` is read again, iterated
  (`iter()` raising, e.g. `TypeError` for `__all__ = None`, propagates) and each of its items
  handled with `recursive=True`, before the next item. Recursive, `'*'` is passed over;
* another `str` `x`: if `hasattr(module, x)` it is passed over (no import); its exception (not
  `AttributeError`) propagates; otherwise `import_(f'{module.__name__}.{x}')` is called with that
  exact name (`format()` of `__name__` may raise); its success continues the loop on its state;
  its exception propagates, except a `ModuleNotFoundError` whose `name` is that submodule while
  `sys.modules.get(name)`, read after the import, is absent or not `None`, which is passed
  over; that read's own exception propagates. -/
def HandleFromlistRules : Prop :=
  ∀ (S α ι : Type) (O : Ops α) (F : FlOps S α ι) (fuel : Nat) (module fromlist : α) (rc : Bool)
    (s : S),
    -- the outer call
    (∀ s1 e, F.iter fromlist s = (s1, .error e) →
      handleFromlistG O F fuel module fromlist rc s = (s1, .error e)) ∧
    (∀ s1 it, F.iter fromlist s = (s1, .ok it) →
      handleFromlistG O F fuel module fromlist rc s =
        match hflLoop O F rc (hflStar O F fuel) fuel it s1 with
        | (s2, .ok ()) => (s2, .ok module)
        | (s2, .error e) => (s2, .error e)) ∧
    -- one loop step
    (∀ (star : SE S Unit) n it,
      (∀ s1 e, F.next it s = (s1, .error e) → hflLoop O F rc star (n + 1) it s = (s1, .error e)) ∧
      (∀ s1, F.next it s = (s1, .ok none) → hflLoop O F rc star (n + 1) it s = (s1, .ok ())) ∧
      (∀ s1 x, F.next it s = (s1, .ok (some x)) →
        (∀ s2 e, hflItem O F rc star x s1 = (s2, .error e) →
          hflLoop O F rc star (n + 1) it s = (s2, .error e)) ∧
        (∀ s2, hflItem O F rc star x s1 = (s2, .ok ()) →
          hflLoop O F rc star (n + 1) it s = hflLoop O F rc star n it s2))) ∧
    -- one item
    (∀ (star : SE S Unit) x, O.asStr x = none →
      (rc = false → hflItem O F rc star x s =
        (s, .error (.typeError s!"Item in ``from list'' must be str, not {F.typeName x}"))) ∧
      (rc = true → ∀ e, F.getM s "__name__" = .error e → hflItem O F rc star x s = (s, .error e)) ∧
      (rc = true → ∀ n, F.getM s "__name__" = .ok n →
        (∀ e, F.plus n ".__all__" = .error e → hflItem O F rc star x s = (s, .error e)) ∧
        (∀ w, F.plus n ".__all__" = .ok w → hflItem O F rc star x s =
          (s, .error (.typeError s!"Item in {w} must be str, not {F.typeName x}"))))) ∧
    (∀ (star : SE S Unit) x, O.asStr x = some "*" →
      (rc = true → hflItem O F rc star x s = (s, .ok ())) ∧
      (rc = false → ∀ e, F.getM s "__all__" = .error e → e.cls ≠ "AttributeError" →
        hflItem O F rc star x s = (s, .error e)) ∧
      (rc = false → ∀ e, F.getM s "__all__" = .error e → e.cls = "AttributeError" →
        hflItem O F rc star x s = (s, .ok ())) ∧
      (rc = false → ∀ v, F.getM s "__all__" = .ok v → hflItem O F rc star x s = star s)) ∧
    (∀ s1 e, (∃ v, F.getM s "__all__" = .ok v ∧ F.iter v s = (s1, .error e)) →
      hflStar O F fuel s = (s1, .error e)) ∧
    (∀ v s1 it, F.getM s "__all__" = .ok v → F.iter v s = (s1, .ok it) →
      hflStar O F fuel s = hflLoop O F true (pure ()) fuel it s1) ∧
    (∀ (star : SE S Unit) x t, O.asStr x = some t → t ≠ "*" →
      (∀ v, F.getM s t = .ok v → hflItem O F rc star x s = (s, .ok ())) ∧
      (∀ e, F.getM s t = .error e → e.cls ≠ "AttributeError" →
        hflItem O F rc star x s = (s, .error e)) ∧
      (∀ e, F.getM s t = .error e → e.cls = "AttributeError" →
        (∀ e', F.getM s "__name__" = .error e' → hflItem O F rc star x s = (s, .error e')) ∧
        ∀ n, F.getM s "__name__" = .ok n →
          (∀ e', O.fmt n = .error e' → hflItem O F rc star x s = (s, .error e')) ∧
          ∀ nf, O.fmt n = .ok nf →
            let fn := nf ++ "." ++ t
            (∀ s1 v, F.imp fn s = (s1, .ok v) → hflItem O F rc star x s = (s1, .ok ())) ∧
            (∀ s1 e1, F.imp fn s = (s1, .error e1) →
              ¬ (e1.cls = "ModuleNotFoundError" ∧ e1.name = some fn) →
              hflItem O F rc star x s = (s1, .error e1)) ∧
            (∀ s1 e1, F.imp fn s = (s1, .error e1) →
              e1.cls = "ModuleNotFoundError" → e1.name = some fn →
              (∀ e2, F.smGet s1 fn = .error e2 → hflItem O F rc star x s = (s1, .error e2)) ∧
              (F.smGet s1 fn = .ok none → hflItem O F rc star x s = (s1, .ok ())) ∧
              (∀ v, F.smGet s1 fn = .ok (some v) →
                hflItem O F rc star x s = (s1, if O.isNone v then .error e1 else .ok ())))))

theorem handleFromlistRules_proven : HandleFromlistRules := by
  intro S α ι O F fuel module fromlist rc s
  refine ⟨fun s1 e h => ?_, fun s1 it h => ?_, fun star n it => ⟨fun s1 e h => ?_,
    fun s1 h => ?_, fun s1 x h => ⟨fun s2 e h2 => ?_, fun s2 h2 => ?_⟩⟩, ?_, ?_, ?_, ?_, ?_⟩
  · simp [handleFromlistG, h]
  · simp only [handleFromlistG, SE.bind_apply, h]
    rcases hflLoop O F rc (hflStar O F fuel) fuel it s1 with ⟨s2, r⟩
    rcases r with e | ⟨⟩ <;> rfl
  · rw [hflLoop_succ, h]
  · rw [hflLoop_succ, h]
  · rw [hflLoop_succ, h]; simp only [h2]
  · rw [hflLoop_succ, h]; simp only [h2]
  · intro star x hx
    refine ⟨fun hrc => ?_, fun hrc e he => ?_, fun hrc n hn => ⟨fun e he => ?_, fun w hw => ?_⟩⟩ <;>
      subst hrc <;> simp [hflItem, getMS, hx, *]
  · intro star x hx
    refine ⟨fun hrc => ?_, fun hrc e he hc => ?_, fun hrc e he hc => ?_, fun hrc v hv => ?_⟩ <;>
      subst hrc <;> simp [hflItem, hasattrMS, hx, *]
  · rintro s1 e ⟨v, hv, hi⟩
    simp [hflStar, getMS, hv, hi]
  · intro v s1 it hv hi
    simp [hflStar, getMS, hv, hi]
  · intro star x t hx ht
    refine ⟨fun v hv => ?_, fun e he hc => ?_, fun e he hc => ⟨fun e' hn => ?_, fun n hn =>
      ⟨fun e' hf => ?_, fun nf hf => ⟨fun s1 v hi => ?_, fun s1 e1 hi hne => ?_,
      fun s1 e1 hi hc1 hn1 => ⟨fun e2 hsm => ?_, fun hsm => ?_, fun v hsm => ?_⟩⟩⟩⟩⟩
    all_goals simp [hflItem, hasattrMS, getMS, hflImport, hflHandler, callWFR, hx, ht, *]
    cases hv : O.isNone v <;> simp [hv]

end PyLean.ImportSys.Spec
