import PyLean.UnicodeObj.MethPartition
import PyLean.UnicodeObj.MethTailProps
import PyLean.UnicodeObj.SearchApiProps

/-!
`%T` in the `str` entries whose `TypeError` comes from `_PyUnicode_EnsureUnicode`
(Include/internal/pycore_unicodeobject.h:96-105, "must be str, not %T"), and wrong namings they
reject.

`%T` prints `PyType_GetFullyQualifiedName` (Objects/unicodeobject.c:3049-3073,
Objects/typeobject.c:1693-1724): `__qualname__`, after `__module__` and a dot unless the module is
`builtins` or `__main__`, uncut (`Arg.fqName`, `TpN.full`). The wrong namings:
* `Arg.tpName`: `tp_name` (`__name__`), what these entries said before 2026-12-22 (review
  b746cf18);
* `nmAlwaysMod`: `__module__` + "." + `__qualname__` even for `__main__` and `builtins`;
* `nmModName`: `__module__` (dropped for `builtins`/`__main__`) + "." + `__name__`, not
  `__qualname__`.

Witnesses, run on CPython 3.15.2 (difftest slices `meth` and `scc`, the `ME_MODN` classes):
`wMod`, `__name__ = 'MeMod'` in module `pf_mod.sub`: `'ab'.partition(o)` raises
"must be str, not pf_mod.sub.MeMod" (`tp_name` would say `MeMod`); `wIn`, `MeIn` with qualname
`Outer.MeIn` in `__main__`: "must be str, not Outer.MeIn" (`nmAlwaysMod` says
`__main__.Outer.MeIn`, `nmModName` says `MeIn`).
-/

namespace PyLean.UnicodeObj.TpWrong

open PyLean PyLean.UnicodeObj PyLean.UnicodeObj.SrchApi

/-- A class `MeMod` defined in module `pf_mod.sub`. -/
def wMod : Arg := .other { name := "MeMod", module := "pf_mod.sub" }

/-- A class `MeIn` nested in `Outer`, in `__main__`. -/
def wIn : Arg := .other { name := "MeIn", qualname := "Outer.MeIn" }

/-- Wrong: the module always printed. -/
def nmAlwaysMod : Arg → String
  | .index tp _ | .other tp => tp.module ++ "." ++ tp.qualname
  | a => a.fqName

/-- Wrong: `__name__` where `%T` prints `__qualname__`. -/
def nmModName : Arg → String
  | .index tp _ | .other tp =>
    if tp.module = "builtins" ∨ tp.module = "__main__" then tp.name else tp.module ++ "." ++ tp.name
  | a => a.fqName

theorem fq_wMod : wMod.fqName = "pf_mod.sub.MeMod" := by decide +kernel
theorem fq_wIn : wIn.fqName = "Outer.MeIn" := by decide +kernel

theorem validNil : Str.Valid [] := fun _ h => by cases h

/-! ## `unicodeobj-meth-partition-doc` -/

theorem partition_rejects_of (N : Arg → String) (w : Arg) (hw : ∀ t, w ≠ .str t)
    (hN : (s!"must be str, not {N w}" : String) ≠ s!"must be str, not {w.fqName}") :
    ¬PartitionDocBy N := by
  intro h
  have hw' : ∀ t, w = .str t → Str.Valid t := fun t e => absurd e (hw t)
  have h1 := (h [] w validNil hw').1
  have h2 := (partitionDoc_proven [] w validNil hw').1
  have h3 := h1.symm.trans h2
  cases w with
  | str t => exact absurd rfl (hw t)
  | _ =>
    simp only [partitionDoc, partitionDocBy, Except.error.injEq, PyExc.typeError.injEq] at h3
    exact hN h3

/-- What `unicodeobj-meth-partition-doc` said before 2026-12-22 (review b746cf18): the type by
`tp_name`. False on 3.15.2: `'ab'.partition(o)` for `wMod` names `pf_mod.sub.MeMod`. -/
theorem partitionDoc_firstReading_false : ¬PartitionDocBy Arg.tpName :=
  partition_rejects_of _ wMod (fun _ e => by cases e) (by decide +kernel)

theorem partition_rejects :
    ¬PartitionDocBy Arg.tpName ∧ ¬PartitionDocBy nmAlwaysMod ∧ ¬PartitionDocBy nmModName :=
  ⟨partitionDoc_firstReading_false,
   partition_rejects_of _ wIn (fun _ e => by cases e) (by decide +kernel),
   partition_rejects_of _ wIn (fun _ e => by cases e) (by decide +kernel)⟩

/-! ## `unicodeobj-meth-tailmatch-api` -/

theorem tailmatch_rejects_of (N : Arg → String) (w : Arg) (hw : ∀ t, w ≠ .str t)
    (hN : (s!"must be str, not {N w}" : String) ≠ s!"must be str, not {w.fqName}") :
    ¬TailmatchApiBy N := by
  intro h
  have h1 := (h w (.str []) 0 0 0).1 hw
  have h2 := (tailmatchApi_proven w (.str []) 0 0 0).1 hw
  have h3 := h1.symm.trans h2
  simp only [Except.error.injEq, PyExc.typeError.injEq] at h3
  exact hN h3

/-- What `unicodeobj-meth-tailmatch-api` said before 2026-12-22: `tp_name`. False on 3.15.2:
`PyUnicode_Tailmatch(o, '', 0, 0, 0)` for `wMod` names `pf_mod.sub.MeMod`. -/
theorem tailmatchApi_firstReading_false : ¬TailmatchApiBy Arg.tpName :=
  tailmatch_rejects_of _ wMod (fun _ e => by cases e) (by decide +kernel)

theorem tailmatch_rejects :
    ¬TailmatchApiBy Arg.tpName ∧ ¬TailmatchApiBy nmAlwaysMod ∧ ¬TailmatchApiBy nmModName :=
  ⟨tailmatchApi_firstReading_false,
   tailmatch_rejects_of _ wIn (fun _ e => by cases e) (by decide +kernel),
   tailmatch_rejects_of _ wIn (fun _ e => by cases e) (by decide +kernel)⟩

/-! ## `PyUnicode_Find` and `PyUnicode_Count` -/

theorem find_rejects_of (N : Arg → String) (w : Arg) (hw : ∀ t, w ≠ .str t)
    (hN : (s!"must be str, not {N w}" : String) ≠ s!"must be str, not {w.fqName}") :
    ¬PyUnicodeFindExactBy N := by
  intro h
  have h1 := (h w (.str []) 0 0 1 true).1 hw
  have h2 := (pyUnicodeFindExact_proven w (.str []) 0 0 1 true).1 hw
  have h3 := h1.symm.trans h2
  simp only [mustBeStr, mustBeStrBy, Except.error.injEq, PyExc.typeError.injEq] at h3
  exact hN h3

theorem count_rejects_of (N : Arg → String) (w : Arg) (hw : ∀ t, w ≠ .str t)
    (hN : (s!"must be str, not {N w}" : String) ≠ s!"must be str, not {w.fqName}") :
    ¬PyUnicodeCountExactBy N := by
  intro h
  have h1 := (h w (.str []) 0 0 true).1 hw
  have h2 := (pyUnicodeCountExact_proven w (.str []) 0 0 true).1 hw
  have h3 := h1.symm.trans h2
  simp only [mustBeStr, mustBeStrBy, Except.error.injEq, PyExc.typeError.injEq] at h3
  exact hN h3

/-- What the `PyUnicode_Find` entry said before 2026-12-22: `tp_name`. False on 3.15.2:
`_testlimitedcapi.unicode_find(o, '', 0, 0, 1)` for `wMod` names `pf_mod.sub.MeMod`. -/
theorem findExact_firstReading_false : ¬PyUnicodeFindExactBy Arg.tpName :=
  find_rejects_of _ wMod (fun _ e => by cases e) (by decide +kernel)

/-- What the `PyUnicode_Count` entry said before 2026-12-22: `tp_name`. -/
theorem countExact_firstReading_false : ¬PyUnicodeCountExactBy Arg.tpName :=
  count_rejects_of _ wMod (fun _ e => by cases e) (by decide +kernel)

theorem find_rejects :
    ¬PyUnicodeFindExactBy Arg.tpName ∧ ¬PyUnicodeFindExactBy nmAlwaysMod ∧
      ¬PyUnicodeFindExactBy nmModName :=
  ⟨findExact_firstReading_false,
   find_rejects_of _ wIn (fun _ e => by cases e) (by decide +kernel),
   find_rejects_of _ wIn (fun _ e => by cases e) (by decide +kernel)⟩

theorem count_rejects :
    ¬PyUnicodeCountExactBy Arg.tpName ∧ ¬PyUnicodeCountExactBy nmAlwaysMod ∧
      ¬PyUnicodeCountExactBy nmModName :=
  ⟨countExact_firstReading_false,
   count_rejects_of _ wIn (fun _ e => by cases e) (by decide +kernel),
   count_rejects_of _ wIn (fun _ e => by cases e) (by decide +kernel)⟩

end PyLean.UnicodeObj.TpWrong
