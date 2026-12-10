import PyLean.ImportSys.RunpyGmd

/-!
`pkgutil.resolve_name`, `Lib/pkgutil.py:407-492`: every branch, and the refutation of the
documented "invalid format" rule for a name ending in a newline.
-/

namespace PyLean.ImportSys.Run

/-- `resolve_name(name, strict=strict)`, `Lib/pkgutil.py:407-492`, for every callback, every
`\w`/`\d` class and every state, given what `pattern.match(name)` returns (`rxMatch`; the scanner
is checked against `re` by the difftest). Branches:
1. no match (`:462-463`): `ValueError(f'invalid format: {name!r}')`, nothing run;
2. a colon (`:465-468`): `importlib.import_module(gd['pkg'])`; its exception propagates; then the
   attributes of `obj.split('.')` (none for `obj` `None`) are read in order from the module, the
   first failing `getattr` propagating (`:489-492`);
3. no colon (`:469-488`): `name.split('.')`, the first part imported (its exception propagates),
   then `modname.p` for each following part while the import succeeds; an `ImportError` stops
   the loop with that part not consumed; any other exception propagates; the remaining parts are
   attributes as in 2. -/
def ResolveNameRules : Prop :=
  ∀ (U : Type) (O : Ops U) (R : RxClass) (strict : Bool) (name : String) (s : St U),
    (rxMatch R strict name.toList = none → resolveName O R strict name s = (s, .error (invalidFormat name))) ∧
    (∀ pkg obj s1 r, rxMatch R strict name.toList = some (pkg, some obj) →
      O.importModule (String.ofList pkg) s = (s1, r) →
      resolveName O R strict name s = (match r with
        | .error e => (s1, .error e)
        | .ok m => getattrChain O m (match obj with
            | some o => (splitC '.' o).map String.ofList
            | none => []) s1)) ∧
    (∀ pkg mn parts s1 r, rxMatch R strict name.toList = some (pkg, none) →
      (splitC '.' name.toList).map String.ofList = mn :: parts →
      O.importModule mn s = (s1, r) →
      resolveName O R strict name s = (match r with
        | .error e => (s1, .error e)
        | .ok m =>
          match rnLoop O mn m parts s1 with
          | (s2, .ok (m2, rest)) => getattrChain O m2 rest s2
          | (s2, .error e) => (s2, .error e))) ∧
    (∀ (r : Obj) s, getattrChain O r [] s = (s, .ok r)) ∧
    (∀ (r : Obj) p ps s s1 res, O.getAttr r p s = (s1, res) →
      getattrChain O r (p :: ps) s = (match res with
        | .error e => (s1, .error e)
        | .ok v => getattrChain O v ps s1)) ∧
    (∀ mn (m : Obj) s, rnLoop O mn m [] s = (s, .ok (m, []))) ∧
    (∀ mn (m : Obj) p ps s s1 res, O.importModule (mn ++ "." ++ p) s = (s1, res) →
      rnLoop O mn m (p :: ps) s = (match res with
        | .ok m2 => rnLoop O (mn ++ "." ++ p) m2 ps s1
        | .error e => if e.isA "ImportError" then (s1, .ok (m, p :: ps)) else (s1, .error e)))

theorem resolveNameRules_proven : ResolveNameRules := by
  intro U O R strict name s
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; simp [resolveName, h]
  · intro pkg obj s1 r hm hi
    rw [resolveName, hm]; simp only [bind_run, hi]
    cases r <;> rfl
  · intro pkg mn parts s1 r hm hs hi
    rw [resolveName, hm]; simp only [hs, bind_run, hi]
    cases r with
    | error e => rfl
    | ok m =>
      simp only
      rcases hl : rnLoop O mn m parts s1 with ⟨s2, _ | ⟨m2, rest⟩⟩ <;> rfl
  · intro r s; rfl
  · intro r p ps s s1 res h
    simp only [getattrChain, bind_run, h]; cases res <;> rfl
  · intro mn m s; rfl
  · intro mn m p ps s s1 res h
    simp only [rnLoop, bind_run, tryE_run, h]
    cases res with
    | ok m2 => rfl
    | error e => by_cases hI : e.isA "ImportError" <;> simp [hI]

/-- Claim: a name ending in `\n` is not in a recognised format, so `resolve_name` raises
`ValueError` whatever `strict` is (the docs: "ValueError - if name isn't in a recognised format";
the formats are `W(.W)*` and `W(.W)*:(W(.W)*)?`, `W` an identifier). False: both patterns end
in `$`, which also matches before a final newline, so `resolve_name('os:path\n', strict=True)`
returns `os.path`, and `resolve_name('os\n')` raises `ModuleNotFoundError: No module named
'os\n'` (`bugs/importsys-resolve-name-trailing-newline.yaml`). -/
def ResolveNameRejectsNewline : Prop :=
  ∀ (U : Type) (O : Ops U) (strict : Bool) (name : String) (s : St U),
    name.toList.getLast? = some '\n' → resolveName O sreR strict name s = (s, .error (invalidFormat name))

theorem resolveNameRejectsNewline_refuted : ¬ ResolveNameRejectsNewline := by
  intro h
  have hm : rxMatch sreR true "os:path\n".toList = some ("os".toList, some (some "path".toList)) := by
    decide +kernel
  have hs : splitC '.' ['p', 'a', 't', 'h'] = [['p', 'a', 't', 'h']] := by decide
  have := h Unit nullOps true "os:path\n" { u := () } (by decide)
  rw [resolveName, hm] at this
  simp only [bind_run, nullOps, pure_run] at this
  simp [hs, getattrChain] at this

end PyLean.ImportSys.Run
