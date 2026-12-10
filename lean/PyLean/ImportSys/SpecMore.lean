import PyLean.ImportSys.Spec

/-!
`spec_from_loader` and smaller helpers of `Lib/importlib/_bootstrap.py` (CPython 3.15.2), over
any object type with fallible operations (`Spec.Ops`).
-/

namespace PyLean.ImportSys.Spec

open PyLean.ImportSys

/-- `spec_from_loader(name, loader, *, origin=None, is_package=None)`,
`Lib/importlib/_bootstrap.py:646-672`, for any objects, any `spec_from_file_location` (`sffl`),
any `loader.is_package(name)` (`isPkgCall`) and any `_bootstrap_external` state (`bootExt`).
With `o` the origin after `:648-649` (an exception of the `_ORIGIN` lookup other than
`AttributeError` propagates):
* `bool(o)` raising propagates; a false `o` asks `hasattr(loader, 'get_filename')` (its
  exception propagating); when that holds, `NotImplementedError()` without `_bootstrap_external`,
  else `spec_from_file_location(name, loader=loader)` for `is_package is None` and otherwise
  `spec_from_file_location(name, loader=loader, submodule_search_locations=[] or None)` by
  `bool(is_package)` (its exception propagating), whatever that returns or raises;
* otherwise (a true `o`, or no `get_filename`) the result is `ModuleSpec(name, loader, origin=o,
  is_package=p)` (with `bool(p)`'s exception propagating), where `p` is `is_package` when that is
  not `None`; else `False` without a `loader.is_package` attribute; else what
  `loader.is_package(name)` returns, `None` when it raises `ImportError` (or a built-in subclass),
  and any other exception propagates. -/
def SpecFromLoaderRules : Prop :=
  ∀ (α : Type) (O : Ops α) (bootExt : Bool) (sffl : α → α → Option Bool → PyE α)
    (isPkgCall : α → α → PyR α α) (name loader origin isPackage : α),
    let r := specFromLoader O bootExt sffl isPkgCall name loader origin isPackage
    (∀ e, sflOrigin O loader origin = .error e → r = .error (.exc e)) ∧
    ∀ o, sflOrigin O loader origin = .ok o →
      (∀ e, O.truthy o = .error e → r = .error (.exc e)) ∧
      (O.truthy o = .ok false → ∀ e, hasattrO O loader "get_filename" = .error e →
        r = .error (.exc e)) ∧
      (O.truthy o = .ok false → hasattrO O loader "get_filename" = .ok true →
        (bootExt = false → r = .error (.exc { cls := "NotImplementedError", msg := "" })) ∧
        (bootExt = true → O.isNone isPackage = true →
          r = (fun v => SpecOut.file v) <$> liftR (sffl name loader none)) ∧
        (bootExt = true → O.isNone isPackage = false →
          r = (do let b ← liftR (O.truthy isPackage)
                  (fun v => SpecOut.file v) <$> liftR (sffl name loader (some b))))) ∧
      ((O.truthy o = .ok true ∨
          (O.truthy o = .ok false ∧ hasattrO O loader "get_filename" = .ok false)) →
        let mk (p : α) : PyR α (SpecOut α) :=
          (fun s => SpecOut.spec s) <$> liftR (specInit O "ModuleSpec" name loader o O.none p)
        (O.isNone isPackage = false → r = mk isPackage) ∧
        (O.isNone isPackage = true →
          (∀ e, hasattrO O loader "is_package" = .error e → r = .error (.exc e)) ∧
          (hasattrO O loader "is_package" = .ok false → r = mk (O.ofBool false)) ∧
          (hasattrO O loader "is_package" = .ok true →
            (∀ v, isPkgCall loader name = .ok v → r = mk v) ∧
            (∀ x, isPkgCall loader name = .error x → isImportErrorCls x.cls = true →
              r = mk O.none) ∧
            (∀ x, isPkgCall loader name = .error x → isImportErrorCls x.cls = false →
              r = .error x))))

theorem specFromLoaderRules_proven : SpecFromLoaderRules := by
  intro α O bootExt sffl isPkgCall name loader origin isPackage
  refine ⟨fun e he => ?_, fun o ho => ⟨fun e he' => ?_, fun hf e hg => ?_,
    fun hf hg => ⟨fun hb => ?_, fun hb hn => ?_, fun hb hn => ?_⟩, fun hc => ?_⟩⟩
  · simp [specFromLoader, he, liftR, bind, Except.bind]
  · simp [specFromLoader, ho, he', liftR, bind, Except.bind]
  · simp [specFromLoader, ho, hf, hg, liftR, bind, Except.bind]
  · simp [specFromLoader, ho, hf, hg, hb, liftR, bind, Except.bind, pure, Except.pure]; rfl
  · simp [specFromLoader, ho, hf, hg, hb, hn, liftR, bind, Except.bind, pure, Except.pure]
    cases sffl name loader none <;> rfl
  · simp only [specFromLoader, ho, hf, hg, hb, hn, liftR, bind, Except.bind, pure, Except.pure]
    cases O.truthy isPackage <;> simp <;> cases sffl name loader _ <;> rfl
  · dsimp only
    rcases hc with hc | ⟨hc, hg⟩ <;>
    refine ⟨fun hn => ?_, fun hn => ⟨fun e h => ?_, fun h => ?_,
      fun h => ⟨fun v hv => ?_, fun x hx hi => ?_, fun x hx hi => ?_⟩⟩⟩ <;>
    simp [specFromLoader, liftR, bind, Except.bind, pure, Except.pure, Functor.map, throw, throwThe, MonadExceptOf.throw,
      Except.map, *]

end PyLean.ImportSys.Spec
