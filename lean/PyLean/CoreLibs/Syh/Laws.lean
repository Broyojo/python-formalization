import PyLean.CoreLibs.Syh.Model

/-! What the functions of Syh do (Python/sysmodule.c, CPython 3.15.2) -/

namespace PyLean.CoreLibs.Syh
open PyLean.CoreLibs.Flp (T cs)
open PyLean.CoreLibs.Cwx (Err)

section
variable {O S : Type} (W : World O S)
/-- The call c raises and r is this exception with the state of then; or it gives a value, and then next holds. -/
def Then {A R' : Type} (c : Except Err A × S) (r : R') (raised : Err → S → R') (next : A → S → Prop) : Prop :=
  (∀ e s, c = (.error e, s) → r = raised e s) ∧ ∀ a s, c = (.ok a, s) → next a s
def err {A : Type} (e : Err) (s : S) : Except Err A × S := (.error e, s)
def someErr {A : Type} (e : Err) (s : S) : Option (Except Err A × S) := some (.error e, s)
/-- r is what comes of the warning that the value envar of the variable names nothing. -/
def Ignored (envar : List Nat) (s : S) (r : R O S) : Prop :=
  Then (W.warn (cs "Ignoring unimportable $PYTHONBREAKPOINT: \"") envar (cs "\"") s) r err fun _ s => r = (.ok W.nothing, s)
/-- The module is imported, its attribute is looked up and called with the arguments; an ImportError and an AttributeError of these two steps give the warning. -/
def Calls (envar : List Nat) (module : O) (attr : List Nat) (args : List O) (kwargs : List (O × O)) (s : S) (r : R O S) : Prop :=
  (∀ e t, W.import_ module s = (.error e, t) → (W.isImportError e = true → Ignored W envar t r) ∧ (W.isImportError e = false → r = (.error e, t))) ∧
  ∀ m t, W.import_ module s = (.ok m, t) →
    (∀ e u, W.getattr m attr t = (.error e, u) → (W.isAttributeError e = true → Ignored W envar u r) ∧ (W.isAttributeError e = false → r = (.error e, u))) ∧
    ∀ hook u, W.getattr m attr t = (.ok hook, u) → r = W.call hook args kwargs u
/-- What is done for this value of the variable: 46 is the dot. -/
def Hooked (envar : List Nat) (args : List O) (kwargs : List (O × O)) (s : S) (r : R O S) : Prop :=
  (46 ∉ envar → Calls W envar W.builtins envar args kwargs s r) ∧
  ∀ a b, envar = a ++ 46 :: b → 46 ∉ b → (a = [] → Ignored W envar s r) ∧ (a ≠ [] → Then (W.str a s) r err fun module s => Calls W envar module b args kwargs s r)
/-- The end of displayhook(): the line end is written, and builtins._ becomes the object. -/
def Last (builtins outf o : O) (s : S) (r : Option (R O S)) : Prop :=
  Then (W.write W.newline outf true s) r someErr fun _ s => Then (W.setUnderscore builtins o s) r someErr fun _ s => r = some (.ok W.nothing, s)
/-- e is the handled exception of the innermost item that has one, or there is none. -/
def Handled (stack : List (Option O)) (e : Option O) : Prop :=
  (∀ v, e = some v → ∃ pre post, stack = pre ++ some v :: post ∧ ∀ x ∈ pre, x = none) ∧ (e = none → ∀ x ∈ stack, x = none)
end

structure Fns where
  breakpoint : ∀ {O S : Type}, World O S → List O → List (O × O) → S → R O S
  unencodable : ∀ {O S : Type}, World O S → O → O → S → Option (Except Err Unit × S)
  displayhook : ∀ {O S : Type} [DecidableEq O], World O S → O → S → Option (R O S)
  excepthook : ∀ {O S : Type}, World O S → O → O → O → S → R O S
  exception : ∀ {O S : Type}, World O S → List (Option O) → S → R O S
  excInfo : ∀ {O S : Type}, World O S → List (Option O) → S → R O S
  unraisablehook : ∀ {O S : Type}, World O S → O → S → R O S
  exit : ∀ {O S : Type}, World O S → Option O → S → R O S
def fns : Fns := ⟨fun W => breakpoint_ W, fun W => unencodable_ W, fun W => displayhook_ W, fun W => excepthook_ W, fun W => exception_ W, fun W => excInfo_ W, fun W => unraisablehook_ W, fun W => exit_ W⟩

structure Law (F : Fns) : Prop where
  breakpoint : ∀ {O S : Type} (W : World O S) args kwargs s, let r := F.breakpoint W args kwargs s
    let value := W.environ (ascii "PYTHONBREAKPOINT") s
    (W.ignoreEnv s = true ∨ value = none ∨ value = some [] → Hooked W (ascii "pdb.set_trace") args kwargs s r) ∧
    (W.ignoreEnv s = false → (value = some [48] → r = (.ok W.nothing, s)) ∧
      ∀ envar, value = some envar → envar ≠ [] → envar ≠ [48] → Hooked W envar args kwargs s r)
  unencodable : ∀ {O S : Type} (W : World O S) outf o s, let r := F.unencodable W outf o s
    Then (W.encoding outf s) r someErr fun enc s => Then (W.utf8 enc s) r someErr fun enc s => Then (W.repr o s) r someErr fun repr s =>
    Then (W.encode repr enc (cs "backslashreplace") s) r someErr fun encoded s => Then (W.buffer outf s) r someErr fun buffer s =>
      (∀ b, buffer = some b → Then (W.callWrite b encoded s) r someErr fun _ s => r = some (.ok (), s)) ∧
      (buffer = none → (∀ e t, W.decode encoded enc (cs "strict") s = (.error e, t) → r = none) ∧ ∀ text t, W.decode encoded enc (cs "strict") s = (.ok text, t) → r = some (W.write text outf true t))
  displayhook : ∀ {O S : Type} [DecidableEq O] (W : World O S) o s, let r := F.displayhook W o s
    Then (W.module s) r someErr fun module s =>
      (module = none → r = some (.error ("RuntimeError", cs "lost builtins module"), s)) ∧
      ∀ builtins, module = some builtins → (o = W.nothing → r = some (.ok W.nothing, s)) ∧
        (o ≠ W.nothing → Then (W.setUnderscore builtins W.nothing s) r someErr fun _ s => Then (W.stdout s) r someErr fun outf s =>
          (outf = W.nothing → r = some (.error ("RuntimeError", cs "lost sys.stdout"), s)) ∧
          (outf ≠ W.nothing → (∀ t, W.write o outf false s = (.ok (), t) → Last W builtins outf o t r) ∧
            ∀ e t, W.write o outf false s = (.error e, t) → (W.isEncodeError e = false → r = some (.error e, t)) ∧
              (W.isEncodeError e = true → (F.unencodable W outf o t = none → r = none) ∧ (∀ e u, F.unencodable W outf o t = some (.error e, u) → r = some (.error e, u)) ∧
                ∀ u, F.unencodable W outf o t = some (.ok (), u) → Last W builtins outf o u r)))
  excepthook : ∀ {O S : Type} (W : World O S) exctype value traceback s, F.excepthook W exctype value traceback s = (.ok W.nothing, W.display value traceback s)
  exception : ∀ {O S : Type} (W : World O S) stack s e, Handled stack e → (∀ v, e = some v → F.exception W stack s = (.ok v, s)) ∧ (e = none → F.exception W stack s = (.ok W.nothing, s))
  excInfo : ∀ {O S : Type} (W : World O S) stack s e, Handled stack e → F.excInfo W stack s = W.infoTuple e s
  unraisablehook : ∀ {O S : Type} (W : World O S) unraisable s, F.unraisablehook W unraisable s = W.unraisable unraisable s
  exit : ∀ {O S : Type} (W : World O S) s, (∀ status, F.exit W (some status) s = (.error (W.setExit status s).1, (W.setExit status s).2)) ∧ F.exit W none s = (.error (W.setExit W.nothing s).1, (W.setExit W.nothing s).2)
end PyLean.CoreLibs.Syh
