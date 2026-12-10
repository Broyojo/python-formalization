import PyLean.ImportSys.ExtRest

/-!
`importlib.machinery.all_suffixes` (`Lib/importlib/machinery.py:22-24`) (CPython 3.15.2).
-/

namespace PyLean.ImportSys.UtilMisc

open PyLean.ImportSys PyLean.ImportSys.CachePath

abbrev PyE := Except Exc

/-- `all_suffixes()`: `SOURCE_SUFFIXES + BYTECODE_SUFFIXES + EXTENSION_SUFFIXES`, the current
values of the three `importlib.machinery` globals. -/
def allSuffixes (src bc ext : List UStr) : List UStr := src ++ bc ++ ext

/-- `all_suffixes()` against `_get_supported_file_loaders()` (`_bootstrap_external.py:1563-1578`,
the path hook's loaders) when the three globals hold what `_bootstrap_external` set up
(`EXTENSION_SUFFIXES = _imp.extension_suffixes()`). Off iOS/tvOS/watchOS with
`_imp.create_dynamic`, the loaders' suffixes are a permutation of `all_suffixes()` (extension
suffixes first there, last here); without `create_dynamic` they are `all_suffixes()` minus the
extension suffixes; on iOS/tvOS/watchOS the loaders also list the `.fwork` forms, which
`all_suffixes()` does not. -/
def AllSuffixesRules : Prop :=
  ∀ (plat : String) (src bc ext : List UStr),
    (∀ L, Ext.getSupportedFileLoaders true plat (fun _ => .ok ext) src bc = .ok L →
      Ext.isAppleMobile plat = false → (L.flatMap (·.2)).Perm (allSuffixes src bc ext)) ∧
    (Ext.isAppleMobile plat = false →
      ∃ L, Ext.getSupportedFileLoaders true plat (fun _ => .ok ext) src bc = .ok L) ∧
    (Ext.getSupportedFileLoaders false plat (fun _ => .ok ext) src bc =
      .ok [(.source, src), (.sourceless, bc)] ∧ allSuffixes src bc ext = src ++ bc ++ ext) ∧
    (Ext.isAppleMobile plat = true →
      (Ext.getSupportedFileLoaders true plat (fun _ => .ok ext) src bc).map
        (fun L => L.flatMap (·.2)) = .ok (ext.map Ext.replSo ++ ext ++ src ++ bc))

theorem allSuffixesRules_proven : AllSuffixesRules := by
  intro plat src bc ext
  refine ⟨fun L hL ha => ?_, fun ha => ?_, ⟨rfl, rfl⟩, fun ha => ?_⟩
  · simp [Ext.getSupportedFileLoaders, ha, bind, Except.bind, pure, Except.pure] at hL
    subst hL
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, allSuffixes]
    exact List.perm_append_comm.trans (by simp)
  · exact ⟨_, by simp [Ext.getSupportedFileLoaders, ha, bind, Except.bind, pure, Except.pure]; rfl⟩
  · simp [Ext.getSupportedFileLoaders, ha, bind, Except.bind, pure, Except.pure, Except.map,
      List.append_assoc]

end PyLean.ImportSys.UtilMisc
