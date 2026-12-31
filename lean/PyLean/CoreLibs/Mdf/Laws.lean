import PyLean.CoreLibs.Mdf.Model

/-! What the functions of Mdf give (Objects/moduleobject.c, CPython 3.15.2) -/

namespace PyLean.CoreLibs.Mdf
open PyLean.CoreLibs.Flp (Exc T cs)

variable {O S : Type} [DecidableEq O]
section
variable (W : World O S)
def after {α β : Type} (r : Except (Exc O) α × St O S) (k : α → St O S → Res O S β) : Res O S β := match r with
  | (.error e, s) => (.error (.plain e), s)
  | (.ok a, s) => k a s
def expected (m : O) : Exc O := .msg "TypeError" (cs "expected module, got " ++ W.typeName m)
def badArg : Exc O := .msg "TypeError" (cs "bad argument type for built-in operation")
/-- y is the outcome of the call of an execution function that has left the number ret and the exception exc. -/
def Ran (m : O) (ret : Int) (exc : Option (Exc O)) (s : St O S) (y : Res O S Unit) : Prop :=
  (ret = 0 → exc = none → y = (.ok (), s)) ∧
  (∀ e, ret ≠ 0 → exc = some e → y = (.error (.plain e), s)) ∧
  (ret ≠ 0 → exc = none → y = after (W.repr m s) fun t s => (.error (.plain (.msg "SystemError" (cs "execution of " ++ t ++ cs " failed without setting an exception"))), s)) ∧
  ∀ e, ret = 0 → exc = some e → (∀ e' s', W.repr m s = (.error e', s') → y = (.error (.caused e' e), s')) ∧
    ∀ t s', W.repr m s = (.ok t, s') → y = (.error (.caused (.msg "SystemError" (cs "execution of module " ++ t ++ cs " raised unreported exception")) e), s')
/-- The state behind the allocation: zeros, when a state is wanted and there is none -/
def allocated (m : O) (s : St O S) : St O S := if (s.mods m).state = none ∧ 0 ≤ (s.mods m).size then s.on m fun r => { r with state := some (List.replicate (s.mods m).size.toNat 0) } else s
/-- The functions of the Py_mod_exec slots run in order, each by run, up to the first that fails or to an invalid slot. -/
def Running (run : O → St O S → Res O S Unit) : List (Slot O) → St O S → Res O S Unit → Prop
  | [], s, y => y = (.ok (), s)
  | .invalid e :: _, s, y => y = (.error (.plain e), s)
  | .exec f :: l, s, y => (∀ e s', run f s = (.error e, s') → y = (.error e, s')) ∧ ∀ s', run f s = (.ok (), s') → Running run l s' y
  | .other :: l, s, y => Running run l s y
/-- The functions of the table are made and set in order, up to the first failure. -/
def Adding (m name : O) : List (Meth O) → St O S → Res O S Unit → Prop
  | [], s, y => y = (.ok (), s)
  | d :: l, s, y =>
    (d.flags.testBit 4 = true ∨ d.flags.testBit 5 = true → y = (.error (.plain (.msg "ValueError" (cs "module functions cannot set METH_CLASS or METH_STATIC"))), s)) ∧
    (d.flags.testBit 4 = false → d.flags.testBit 5 = false → (∀ e s', W.newFunction d m name s = (.error e, s') → y = (.error (.plain e), s')) ∧
      ∀ f s1, W.newFunction d m name s = (.ok f, s1) → (∀ e s', W.setAttr m d.name f s1 = (.error e, s') → y = (.error (.plain e), s')) ∧ ∀ s', W.setAttr m d.name f s1 = (.ok (), s') → Adding m name l s' y)
/-- The first round takes the names with one underscore, `_` itself too; the second one the rest without `__builtins__`. -/
def Under (k : O) : Prop := ∃ l, W.text k = '_' :: l ∧ l.head? ≠ some '_'
instance (k : O) : Decidable (Under W k) := match h : W.text k with
  | [] => isFalse fun ⟨_, a, _⟩ => by rw [h] at a; cases a
  | c :: l => if x : c = '_' ∧ l.head? ≠ some '_' then isTrue ⟨l, by rw [h, x.1], x.2⟩ else isFalse fun ⟨_, a, b⟩ => x (by rw [h] at a; cases a; exact ⟨rfl, b⟩)
def Taken (p : O × O) : Prop := W.isStr p.1 = true ∧ p.2 ≠ W.none ∧ W.text p.1 ≠ cs "__builtins__"
instance (p : O × O) : Decidable (Taken W p) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))
/-- What is written to stderr for a key, for verbose above 1 and a key that can be encoded -/
def said (verbose : Int) (mark : String) (k : O) : List T := if 1 < verbose ∧ (W.utf8 k).toOption.isSome = true then [cs mark ++ W.text k ++ cs "\n"] else []
def cleared (verbose : Int) (d : List (O × O)) : List (O × O) × List O × List T :=
  let a := (d.filter fun p => decide (Taken W p ∧ Under W p.1)).map (·.1)
  let b := (d.filter fun p => decide (Taken W p ∧ ¬Under W p.1)).map (·.1)
  (d.map fun p => if Taken W p then (p.1, W.none) else p, a ++ b, a.flatMap (said W verbose "#   clear[1] ") ++ b.flatMap (said W verbose "#   clear[2] "))
/-- m_clear is called: there is one, and no state is missing that the definition asks for. -/
def Asked (r : Mod O) (f : O) : Prop := r.clear = some f ∧ ¬(0 < r.size ∧ r.state = none)
end

structure Fns where
  isExtension : ∀ {O S : Type} [DecidableEq O], World O S → O → St O S → Bool
  getStateSize : ∀ {O S : Type} [DecidableEq O], World O S → O → St O S → Int × Option (Exc O)
  getTokenGC : ∀ {O S : Type} [DecidableEq O], World O S → O → St O S → Option O × Int × Option (Exc O)
  getToken : ∀ {O S : Type} [DecidableEq O], World O S → O → St O S → Option O × Int × Option (Exc O)
  getDef : ∀ {O S : Type} [DecidableEq O], World O S → O → St O S → Option O × Option (Exc O)
  getStateGC : ∀ {O S : Type} [DecidableEq O], World O S → O → St O S → Option (List Nat)
  getState : ∀ {O S : Type} [DecidableEq O], World O S → O → St O S → Option (List Nat) × Option (Exc O)
  runExec : ∀ {O S : Type} [DecidableEq O], World O S → O → O → St O S → Res O S Unit
  allocState : ∀ {O S : Type} [DecidableEq O], World O S → O → St O S → Res O S Unit
  execDef : ∀ {O S : Type} [DecidableEq O], World O S → O → O → St O S → Res O S Unit
  exec : ∀ {O S : Type} [DecidableEq O], World O S → O → St O S → Res O S Unit
  checkApi : ∀ {O S : Type} [DecidableEq O], World O S → T → Int → St O S → Res O S Unit
  addMethods : ∀ {O S : Type} [DecidableEq O], World O S → O → O → List (Meth O) → St O S → Res O S Unit
  addFunctions : ∀ {O S : Type} [DecidableEq O], World O S → O → List (Meth O) → St O S → Res O S Unit
  filename : ∀ {O S : Type} [DecidableEq O], World O S → O → Int → St O S → Res O S (Int × List Nat)
  clearDict : ∀ {O S : Type} [DecidableEq O], World O S → Int → List (O × O) → List (O × O) × List O × List T
  clear : ∀ {O S : Type} [DecidableEq O], World O S → Int → O → St O S → (List O × List T) × St O S
  tpClear : ∀ {O S : Type} [DecidableEq O], World O S → O → St O S → Int × St O S
def fns : Fns where
  isExtension W := isExtension_ W
  getStateSize W := getStateSize_ W
  getTokenGC W := getTokenGC_ W
  getToken W := getToken_ W
  getDef W := getDef_ W
  getStateGC W := getStateGC_ W
  getState W := getState_ W
  runExec W := runExec_ W
  allocState W := allocState_ W
  execDef W := execDef_ W
  exec W := exec_ W
  checkApi W := checkApi_ W
  addMethods W := addMethods_ W
  addFunctions W := addFunctions_ W
  filename W := filename_ W
  clearDict W := clearDict_ W
  clear W := clear_ W
  tpClear W := tpClear_ W

structure Law (F : Fns) : Prop where
  isExtension : ∀ {O S : Type} [DecidableEq O] (W : World O S) m s, F.isExtension W m s = true ↔ W.isModule m = true ∧ ((s.mods m).exec ≠ none ∨ ∃ d, (s.mods m).tokenIsDef = true ∧ (s.mods m).token = some d ∧ W.methods d ≠ none)
  getStateSize : ∀ {O S : Type} [DecidableEq O] (W : World O S) m s, F.getStateSize W m s = if W.isModule m = true then ((s.mods m).size, none) else (-1, some (expected W m))
  getTokenGC : ∀ {O S : Type} [DecidableEq O] (W : World O S) m s, F.getTokenGC W m s = if W.isModule m = true then ((s.mods m).token, 0, none) else (none, -1, none)
  getToken : ∀ {O S : Type} [DecidableEq O] (W : World O S) m s, F.getToken W m s = if W.isModule m = true then ((s.mods m).token, 0, none) else (none, -1, some (expected W m))
  getDef : ∀ {O S : Type} [DecidableEq O] (W : World O S) m s, F.getDef W m s = if W.isModule m = true then (if (s.mods m).tokenIsDef = true then (s.mods m).token else none, none) else (none, some badArg)
  getStateGC : ∀ {O S : Type} [DecidableEq O] (W : World O S) m s, F.getStateGC W m s = if W.isModule m = true then (s.mods m).state else none
  getState : ∀ {O S : Type} [DecidableEq O] (W : World O S) m s, F.getState W m s = if W.isModule m = true then ((s.mods m).state, none) else (none, some badArg)
  runExec : ∀ {O S : Type} [DecidableEq O] (W : World O S) m f s ret exc s', W.call f m s = ((ret, exc), s') → Ran W m ret exc s' (F.runExec W m f s)
  allocState : ∀ {O S : Type} [DecidableEq O] (W : World O S) m s, F.allocState W m s = if W.isModule m = true then (.ok (), allocated m s) else (.error (.plain (expected W m)), s)
  execDef : ∀ {O S : Type} [DecidableEq O] (W : World O S) m d s, (W.isModule m = false → F.execDef W m d s = (.error (.plain (expected W m)), s)) ∧
    (W.isModule m = true → (W.slots d = none → F.execDef W m d s = (.ok (), allocated m s)) ∧ ∀ l, W.slots d = some l → Running (F.runExec W m) l (allocated m s) (F.execDef W m d s))
  exec : ∀ {O S : Type} [DecidableEq O] (W : World O S) m s, (W.isModule m = false → F.exec W m s = (.error (.plain (expected W m)), s)) ∧
    (W.isModule m = true → (∀ f, (s.mods m).exec = some f → F.exec W m s = F.runExec W m f (allocated m s)) ∧
      ((s.mods m).exec = none → (∀ d, (s.mods m).tokenIsDef = true → (s.mods m).token = some d → F.exec W m s = F.execDef W m d s) ∧
        ((s.mods m).tokenIsDef = false ∨ (s.mods m).token = none → F.exec W m s = (.ok (), allocated m s))))
  checkApi : ∀ {O S : Type} [DecidableEq O] (W : World O S) name v s, (v = 1013 ∨ v = 3 → F.checkApi W name v s = (.ok (), s)) ∧
    (v ≠ 1013 → v ≠ 3 → F.checkApi W name v s = after (W.warn (cs "Python C API version mismatch for module " ++ cutUtf8 100 name ++ cs ": This Python has API version 1013, module " ++ cutUtf8 100 name ++ cs " has version " ++ int v ++ cs ".") s) fun _ s => (.ok (), s))
  addMethods : ∀ {O S : Type} [DecidableEq O] (W : World O S) m name l s, Adding W m name l s (F.addMethods W m name l s)
  addFunctions : ∀ {O S : Type} [DecidableEq O] (W : World O S) m l s, F.addFunctions W m l s = after (W.nameObject m s) fun name s => F.addMethods W m name l s
  filename : ∀ {O S : Type} [DecidableEq O] (W : World O S) m maxlen s, F.filename W m maxlen s = after (W.filenameObject m s) fun o s => if o = W.none then (.ok (0, [0]), s) else match W.utf8 o with
    | .error e => (.error (.plain e), s)
    | .ok b => if b.length ≤ maxlen then (.ok ((b.length : Int), b.takeWhile (· ≠ 0) ++ [0]), s) else (.error (.plain (.msg "ValueError" (cs "__file__ too long"))), s)
  clearDict : ∀ {O S : Type} [DecidableEq O] (W : World O S) v d, F.clearDict W v d = cleared W v d
  clear : ∀ {O S : Type} [DecidableEq O] (W : World O S) v m s, ((s.mods m).dict = none → F.clear W v m s = (([], []), s)) ∧
    ∀ d, (s.mods m).dict = some d → F.clear W v m s = ((F.clearDict W v d).2, s.on m fun r => { r with dict := some (F.clearDict W v d).1 })
  tpClear : ∀ {O S : Type} [DecidableEq O] (W : World O S) m s, ((∀ f, ¬Asked (s.mods m) f) → F.tpClear W m s = (0, s.on m fun r => { r with dict := none })) ∧
    ∀ f, Asked (s.mods m) f → ∀ res exc s1, W.call f m s = ((res, exc), s1) →
      let s2 := match exc with | none => s1 | some e => W.unraisable e (cs "Exception ignored in m_clear of module" ++ ((s1.mods m).name.map fun n => cs " " ++ n).getD []) s1
      (res ≠ 0 → F.tpClear W m s = (res, s2)) ∧ (res = 0 → F.tpClear W m s = (0, s2.on m fun r => { r with dict := none }))
end PyLean.CoreLibs.Mdf
