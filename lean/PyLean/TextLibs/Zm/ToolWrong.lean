import PyLean.TextLibs.Zm.Toy

/-! Wrong functions for `PyZipFile` and `main`; each is refuted by one call. -/

set_option linter.deprecated false
namespace PyLean.TextLibs.Zm

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb PyLean.TextLibs.Zf
open PyLean.TextLibs.Wv (B low self_ set_ lift within)
open PyLean.UnicodeObj (unicodeRepr)

local macro "bad" h:term "," a:term "," s:term : term => `(Only.wrong $h $a $s (by decide +kernel))
/-- `PyZipFile.__init__`: `optimize` is not kept; the method is lost; `allowZip64` is. -/
theorem pyInit_wrong : ¬Only (PyInitSteps zw) (fun a => zInit zw { file := a.1, mode := a.2.1, compression := a.2.2.1, allow64 := a.2.2.2.1 }) ∧ ¬Only (PyInitSteps zw) (fun a => pyInit zw a.1 a.2.1 0 a.2.2.2.1 a.2.2.2.2) ∧ ¬Only (PyInitSteps zw) (fun a => pyInit zw a.1 a.2.1 a.2.2.1 true a.2.2.2.2) :=
  let a : FileArg T × T × Int × Bool × Int := (.obj 5, cs "w", 8, false, 2)
  let s : Zip × Fl := ({}, fl [])
  ⟨bad pyInit_only zw, a, s, bad pyInit_only zw, a, s, bad pyInit_only zw, a, s⟩
def broken : Disk := { fail := ["toCode"] }
/-- `_get_code`: an error in the source raises; the name with `.py`; `basename` is not used; the source instead of the code; the error is not printed. -/
theorem code_wrong : ¬Only (CodeSteps (tv broken)) (fun a => do let r ← getCode (tv broken) a.1 a.2; let _ ← low ((tv broken).toCode [] []); return r) ∧ ¬Only (CodeSteps tv) (fun a => do let r ← getCode tv a.1 a.2; return (r.1.dropLast, r.2)) ∧ ¬Only (CodeSteps tv) (fun a => getCode tv a.1 []) ∧
    ¬Only (CodeSteps tv) (fun a => do let r ← getCode tv a.1 a.2; return (r.1, [1, 2])) ∧ ¬Only (CodeSteps (tv broken)) (fun a => getCode { tv broken with say := fun _ => lf "none" (yes ()) [] } a.1 a.2) :=
  ⟨bad code_only (tv broken), (cs "d/m", []), wo, bad code_only tv, (cs "d/m", []), wo, bad code_only tv, (cs "d/m", cs "p"), wo, bad code_only tv, (cs "d/m", []), wo, bad code_only (tv broken), (cs "d/m", []), wo⟩
/-- A directory `d` with `b.py` and `a.py`, and with `__init__.py` or not -/
def dk (pkg : Bool) : Disk := { dirs := [cs "d"], files := if pkg = true then [cs "d/__init__.py"] else [], names := [cs "b.py", cs "a.py"] ++ if pkg = true then [cs "__init__.py"] else [] }
def none1 : T → M Fl Bool := fun p => lt "filter" p (yes false) []
/-- `writepy`: the filter is not asked; the files in the order of `listdir`; a file without `.py` is passed over; `basename` is lost; a package like any directory. -/
theorem writepy_wrong : ¬Only (WritepySteps zw tv (some none1) (writepy zw tv (some none1) 0)) (fun a => writepy zw tv none 1 a.1 a.2) ∧
    ¬Only (WritepySteps (zw (dk false)) (tv (dk false)) none (writepy (zw (dk false)) (tv (dk false)) none 0)) (fun a => do let _ ← writepy (zw (dk false)) (tv { dk false with names := [cs "b.py"] }) none 1 a.1 a.2; writepy (zw (dk false)) (tv { dk false with names := [cs "a.py"] }) none 1 a.1 a.2) ∧
    ¬Only (WritepySteps zw tv none (writepy zw tv none 0)) (fun a => tryX (writepy zw tv none 1 a.1 a.2) fun _ => some (pure ())) ∧ ¬Only (WritepySteps zw tv none (writepy zw tv none 0)) (fun a => writepy zw tv none 1 a.1 []) ∧
    ¬Only (WritepySteps (zw (dk true)) (tv (dk true)) none (writepy (zw (dk true)) (tv (dk true)) none 0)) (fun a => writepy (zw (dk true)) (tv { dk true with files := [] }) none 1 a.1 a.2) :=
  ⟨bad writepy_only zw tv (some none1) 0, (cs "m.py", []), wo, bad writepy_only (zw (dk false)) (tv (dk false)) none 0, (cs "d", []), wo, bad writepy_only zw tv none 0, (cs "m.txt", []), wo, bad writepy_only zw tv none 0, (cs "m.py", cs "p"), wo,
    bad writepy_only (zw (dk true)) (tv (dk true)) none 0, (cs "d", []), wo⟩
/-- Sorting: nothing is moved; doubles are lost; the greatest first. -/
theorem sortT_wrong : ¬SortedSpec id ∧ ¬SortedSpec (fun l => sortT l.eraseDups) ∧ ¬SortedSpec (fun l => (sortT l).reverse) :=
  ⟨fun h => absurd (h [[98], [97]]).2 (by decide), fun h => absurd (h [[97], [97]]).1.length_eq (by decide), fun h => absurd (h [[98], [97]]).2 (by decide)⟩
def kf : Disk := { files := [cs "f"], dirs := [cs "d"] }
/-- `addToZip`: a file is stored; a directory has no entry of its own; something that is not there is an error. -/
theorem addToZip_wrong : ¬Only (AddToZipSteps (zw kf) (tv kf) 9 (addToZip (zw kf) (tv kf) 9 0)) (fun a => do if (← low ((tv kf).isfile a.1)) = true then zWrite (zw kf) 9 a.1 (some a.2) (some 0) none else addToZip (zw kf) (tv kf) 9 1 a.1 a.2) ∧
    ¬Only (AddToZipSteps (zw kf) (tv kf) 9 (addToZip (zw kf) (tv kf) 9 0)) (fun a => addToZip (zw kf) (tv kf) 9 1 a.1 (if a.1 = cs "d" then [] else a.2)) ∧ ¬Only (AddToZipSteps (zw kf) (tv kf) 9 (addToZip (zw kf) (tv kf) 9 0)) (fun a => zWrite (zw kf) 9 a.1 (some a.2) (some 8) none) :=
  ⟨bad addToZip_only (zw kf) (tv kf) 9 0, (cs "f", cs "f"), wo, bad addToZip_only (zw kf) (tv kf) 9 0, (cs "d", cs "d"), wo, bad addToZip_only (zw kf) (tv kf) 9 0, (cs "x", cs "x"), wo⟩
/-- What is given for the options -/
def tp (a : Args) : TW Fl T T Nat := { tv { files := [cs "f"] } with parse := fun d l => lt "parse" (d ++ (l.map fun x => x.names.flatten ++ x.help).flatten) (yes a) [] }
def zk : ZW Fl Nat T Nat := zw { files := [cs "f"] }
/-- `main`: nothing is printed at the end; the encoding is lost; `-c` with an encoding is done; an archive is made without the files; `-l` is done as `-t`; another list of options. -/
theorem main_wrong : ¬Only (fun (_ : Unit) => MainSteps zk (tp { test := some (cs "z") }) 9 2) (fun _ => main zk { tp { test := some (cs "z") } with say := fun _ => lf "none" (yes ()) [] } 9 2) ∧
    ¬Only (fun (_ : Unit) => MainSteps zk (tp { list := some (cs "z"), encoding := some (cs "e") }) 9 2) (fun _ => main zk (tp { list := some (cs "z") }) 9 2) ∧
    ¬Only (fun (_ : Unit) => MainSteps zk (tp { create := some [cs "z"], encoding := some (cs "e") }) 9 2) (fun _ => main zk (tp { create := some [cs "z"] }) 9 2) ∧
    ¬Only (fun (_ : Unit) => MainSteps zk (tp { create := some [cs "z", cs "f"] }) 9 2) (fun _ => main zk (tp { create := some [cs "z"] }) 9 2) ∧
    ¬Only (fun (_ : Unit) => MainSteps zk (tp { list := some (cs "z") }) 9 2) (fun _ => main zk (tp { test := some (cs "z") }) 9 2) ∧
    ¬Only (fun (_ : Unit) => MainSteps zk (tp { test := some (cs "z") }) 9 2) (fun _ => main zk { tp { test := some (cs "z") } with parse := fun d l => (tp { test := some (cs "z") }).parse d (l.take 4) } 9 2) :=
  let u : Fl := fl one
  -- the directory has a name that is not UTF-8, so the encoding is asked
  ⟨bad main_only zk (tp { test := some (cs "z") }) 9 2, (), u, bad main_only zk (tp { list := some (cs "z"), encoding := some (cs "e") }) 9 2, (), u, bad main_only zk (tp { create := some [cs "z"], encoding := some (cs "e") }) 9 2, (), u,
    bad main_only zk (tp { create := some [cs "z", cs "f"] }) 9 2, (), fl [], bad main_only zk (tp { list := some (cs "z") }) 9 2, (), u, bad main_only zk (tp { test := some (cs "z") }) 9 2, (), u⟩
end PyLean.TextLibs.Zm
