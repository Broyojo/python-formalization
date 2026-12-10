import PyLean.ImportSys.ExtGetCode

/-!
`ExtensionFileLoader.create_module` (`Lib/importlib/_bootstrap_external.py:1027-1033`),
`ExtensionFileLoader.exec_module` (`:1035-1039`) and `NamespaceLoader.get_code` (`:1160-1161`),
CPython 3.15.2.

Scope: `_imp.create_dynamic`, `_imp.exec_dynamic` and `compile` are fallible callbacks (the C
loading of an extension is out of scope); `spec.name`, `self.name` and `self.path` are fallible
attribute reads. `_verbose_message` does nothing with `-v` off, but its arguments are evaluated
before it is called, so the reads happen on every call.
-/

namespace PyLean.ImportSys.Ext

open PyLean.ImportSys PyLean.ImportSys.CachePath

/-- `ExtensionFileLoader.create_module(spec)`, `:1027-1033`: `_imp.create_dynamic(spec)`, then the
`_verbose_message` arguments `spec.name` and `self.path`, then the module. -/
def extCreateModule {S M A B : Type} (createDynamic : S → PyE M) (specName : PyE A)
    (selfPath : PyE B) (spec : S) : PyE M := do
  let m ← createDynamic spec
  let _ ← specName
  let _ ← selfPath
  pure m

/-- `ExtensionFileLoader.exec_module(module)`, `:1035-1039`: `_imp.exec_dynamic(module)` (its
result discarded), then `self.name` and `self.path`; returns `None`. -/
def extExecModule {Mo R A B : Type} (execDynamic : Mo → PyE R) (selfName : PyE A)
    (selfPath : PyE B) (module : Mo) : PyE Unit := do
  let _ ← execDynamic module
  let _ ← selfName
  let _ ← selfPath
  pure ()

/-- `NamespaceLoader.get_code(fullname)`, `:1160-1161`: `compile('', '<string>', 'exec',
dont_inherit=True, module=fullname)` (`optimize` left at its default `-1`). -/
def nsGetCode {N R : Type} (compile : CompileCall String String N → PyE R) (fullname : N) :
    PyE R :=
  compile { source := "", filename := "<string>", mode := "exec", dontInherit := true,
            optimize := -1, module := fullname }

/-- `ExtensionFileLoader.create_module` and `exec_module`, for every callback behaviour. Branches
(each line of the body is a step that can raise):
* `create_module`: `_imp.create_dynamic(spec)`'s exception propagates (clause 1); then `spec.name`
  raising propagates and the created module is lost (clause 2); then `self.path` raising
  propagates (clause 3); otherwise the module `create_dynamic` returned (clause 4);
* `exec_module`: `_imp.exec_dynamic(module)`'s exception propagates (clause 5); `self.name`
  (clause 6) and `self.path` (clause 7) raising propagate; otherwise `None`, whatever
  `exec_dynamic` returned (clause 8). -/
def ExtModuleRules : Prop :=
  ∀ {S M A B Mo R : Type} (cd : S → PyE M) (ed : Mo → PyE R) (sn : PyE A) (sp : PyE B)
    (selfName : PyE A) (spec : S) (module : Mo),
    (∀ e, cd spec = .error e → extCreateModule cd sn sp spec = .error e) ∧
    (∀ m e, cd spec = .ok m → sn = .error e → extCreateModule cd sn sp spec = .error e) ∧
    (∀ m a e, cd spec = .ok m → sn = .ok a → sp = .error e →
      extCreateModule cd sn sp spec = .error e) ∧
    (∀ m a b, cd spec = .ok m → sn = .ok a → sp = .ok b → extCreateModule cd sn sp spec = .ok m) ∧
    (∀ e, ed module = .error e → extExecModule ed selfName sp module = .error e) ∧
    (∀ r e, ed module = .ok r → selfName = .error e →
      extExecModule ed selfName sp module = .error e) ∧
    (∀ r a e, ed module = .ok r → selfName = .ok a → sp = .error e →
      extExecModule ed selfName sp module = .error e) ∧
    (∀ r a b, ed module = .ok r → selfName = .ok a → sp = .ok b →
      extExecModule ed selfName sp module = .ok ())

theorem extModuleRules_proven : ExtModuleRules := by
  intro S M A B Mo R cd ed sn sp selfName spec module
  refine ⟨fun e h => ?_, fun m e h h1 => ?_, fun m a e h h1 h2 => ?_, fun m a b h h1 h2 => ?_,
    fun e h => ?_, fun r e h h1 => ?_, fun r a e h h1 h2 => ?_, fun r a b h h1 h2 => ?_⟩ <;>
    simp [extCreateModule, extExecModule, bind, Except.bind, pure, Except.pure, *]

/-- `NamespaceLoader.get_code(fullname)`, `:1160-1161`, for every `compile`: its result and
exception are `compile`'s for `('', '<string>', 'exec', dont_inherit=True, module=fullname)`
(clause 1), and two names reach `compile` as two different calls (clause 2: `module=` is
passed). -/
def NsGetCodeRules : Prop :=
  ∀ {N R : Type} (compile : CompileCall String String N → PyE R) (fullname : N),
    nsGetCode compile fullname =
      compile { source := "", filename := "<string>", mode := "exec", dontInherit := true,
                optimize := -1, module := fullname } ∧
    (∀ fullname', (nsGetCode (fun c => (.ok c : PyE (CompileCall String String N))) fullname =
        nsGetCode (fun c => .ok c) fullname') → fullname = fullname')

theorem nsGetCodeRules_proven : NsGetCodeRules := by
  intro N R compile fullname
  refine ⟨rfl, fun fullname' h => ?_⟩
  simpa [nsGetCode] using h

end PyLean.ImportSys.Ext
