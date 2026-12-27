import PyLean.CoreLibs.InspectMod.Files
import PyLean.CoreLibs.Cli.Argparse

/-! Lib/inspect.py, CPython 3.15.2: `getmodule`, :929-974, `_get_details_for_cli`, :3370-3426, `_render_details_for_cli`, :3428-3456, `_main`, :3459-3507. -/

namespace PyLean.CoreLibs.InspectMod.Cmd

open PyLean PyLean.CoreLibs.Cli
set_option linter.unusedSimpArgs false

/-- A value in the dict of details: an object, a str, a number. -/
inductive DV (U : Type) where
  | obj (u : U) | str (s : PStr) | int (n : Int)
  deriving DecidableEq, Repr
abbrev Details (U : Type) := List (PStr × DV U)

/-- More questions, to `sys.modules`, the two dicts `modulesbyfile` and `_filesbymodname`, `os.path`, and a module. -/
structure G (ω U : Type) extends F ω U where
  /-- `f in modulesbyfile`, `modulesbyfile[f]`, `modulesbyfile[f] = n`; `f == _filesbymodname.get(n, None)`, `_filesbymodname[n] = f`. -/
  inFile : PStr → M ω U Bool
  byFile : PStr → M ω U U
  setFile : PStr → U → M ω U Unit
  sameFile : U → U → M ω U Bool
  setName : U → U → M ω U Unit
  /-- `sys.modules.copy().items()`, `sys.modules['__main__']`, `sys.modules['builtins']`; `os.path.realpath(f)`; whether an exception is a TypeError or a FileNotFoundError, or an `Exception`. -/
  modules : M ω U (List (U × U))
  mainMod : M ω U U
  builtins : M ω U U
  realpath : PStr → M ω U PStr
  isTF : Exc U → Bool
  isException : Exc U → Bool
  /-- `n in sys.builtin_module_names`, `str(o)`. -/
  isBuiltin : U → M ω U Bool
  str : U → M ω U PStr

section
variable {ω U β : Type} [DecidableEq U] (W : G ω U)

/-! ### `getmodule` -/

/-- `sys.modules.get(modulesbyfile[f])`. -/
def modOfFile (f : PStr) : M ω U U := do W.modGet (← W.byFile f)
/-- The loop over the modules, :948-958. The value of the chained assignment, `module.__name__`, comes first, then the entry for `f`, then `os.path.realpath(f)` and its entry. -/
def learn : List (U × U) → M ω U Unit
  | [] => pure ()
  | (n, m) :: l => do
    if ← and_ (isA W.toI .module m) (hasA W.toI m "__file__") then
      let f ← W.get m "__file__"
      if ← W.sameFile f n then learn l
      else do
        W.setName n f
        let p ← getabsfile W.toF (m, none)
        let own ← W.get m "__name__"
        W.setFile p own
        W.setFile (← W.realpath p) own
        learn l
    else learn l
/-- `hasattr(m, o.__name__) and getattr(m, o.__name__) is o`, :965-968 and :971-974. -/
def holds (m o : U) : M ω U Bool := do
  let n ← W.get o "__name__"
  let there ← tryX (do let _ ← W.getO m n; pure true) fun e => if W.isAttr e then some (pure false) else none
  if there then do let x ← W.getO m (← W.get o "__name__"); pure (decide (x = o)) else pure false
/-- :962-974. -/
def lastly (o : U) : M ω U U := do
  let main ← W.mainMod
  if ← not_ (hasA W.toI o "__name__") then pure W.none
  else if ← holds W main o then pure main
  else
    let b ← W.builtins
    if ← holds W b o then pure b else pure W.none
/-- :940-974, after the two tests of the object. -/
def byFileName (i : U × Option PStr) : M ω U U := do
  let r ← tryX (do let f ← getabsfile W.toF i; pure (some f)) fun e => if W.isTF e then some (pure none) else none
  match r with
  | none => pure W.none
  | some f =>
    if ← W.inFile f then modOfFile W f
    else
      learn W (← W.modules)
      if ← W.inFile f then modOfFile W f else lastly W i.1
/-- `getmodule(object, _filename)`, :931-974. -/
def getmodule (i : U × Option PStr) : M ω U U := do
  if ← isA W.toI .module i.1 then pure i.1
  else if ← hasA W.toI i.1 "__module__" then do W.modGet (← W.get i.1 "__module__")
  else match i.2 with
    | none => byFileName W i
    | some f => do if ← W.inFile f then modOfFile W f else byFileName W i

/-- The loop over the modules: one after the other; what has no `__file__` or is known under its name with this file is passed over; for the others the name gets the file, and the absolute file and its real path get `__name__`. -/
def Learn (R : Out (Exc U) ω β) (k : ω → Prop) : List (U × U) → ω → Prop
  | [], s => k s
  | (n, m) :: l, s => Both (Inst W.toI R m .module) (Has W.toI R m "__file__") (fun b s => if b then Then (W.get m "__file__" s) R fun f s => Then (W.sameFile f n s) R fun b s => if b then Learn R k l s else
      Then (W.setName n f s) R fun _ s => AbsfileIs W.toF (m, none) s R fun p s => Then (W.get m "__name__" s) R fun own s => Then (W.setFile p own s) R fun _ s => Then (W.realpath p s) R fun q s => Then (W.setFile q own s) R fun _ s => Learn R k l s
    else Learn R k l s) s
/-- Whether the module `m` has the object `o` under its name. The name is read twice. -/
def Holds (R : Out (Exc U) ω β) (m o : U) : Ques ω := fun k s => Then (W.get o "__name__" s) R fun n s =>
  Tries (W.getO m n s) (fun _ s => Then (W.get o "__name__" s) R fun n s => Then (W.getO m n s) R fun x s => k (decide (x = o)) s) fun e s => if W.isAttr e then k false s else R = (.error e, s)
def FileKnown (R : Out (Exc U) ω β) (k : U → ω → Prop) (f : PStr) (no : ω → Prop) (s : ω) : Prop := Then (W.inFile f s) R fun b s => if b then Then (W.byFile f s) R fun n s => Then (W.modGet n s) R k else no s
/-- Without a hit by file: `__main__` if it has the object under its `__name__`, then `builtins`, else None. -/
def Lastly (R : Out (Exc U) ω β) (o : U) (k : U → ω → Prop) (s : ω) : Prop := Then (W.mainMod s) R fun main s => Has W.toI R o "__name__" (fun b s => if b then Holds W R main o (fun b s => if b then k main s else
  Then (W.builtins s) R fun bi s => Holds W R bi o (fun b s => if b then k bi s else k W.none s) s) s else k W.none s) s
/-- The absolute file name; a TypeError or FileNotFoundError there is None. The module that is known for it; else all modules are looked at, and then the module that is known for it now; else `Lastly`. -/
def ByName (R : Out (Exc U) ω β) (i : U × Option PStr) (k : U → ω → Prop) (s : ω) : Prop :=
  ∃ r : Out (Exc U) ω PStr, AbsfileIs W.toF i s r (fun f s => r = (.ok f, s)) ∧ Tries r (fun f s => FileKnown W R k f (fun s => Then (W.modules s) R fun l s => Learn W R (FileKnown W R k f (Lastly W R i.1 k)) l s) s)
    fun e s => if W.isTF e then k W.none s else R = (.error e, s)
/-- A module is its own; what has `__module__` has the module of that name; then the given file name, if it is known; then `ByName`. -/
def GetmoduleIs (i : U × Option PStr) (s : ω) (R : Out (Exc U) ω β) (k : U → ω → Prop) : Prop :=
  Inst W.toI R i.1 .module (fun b s => if b then k i.1 s else Has W.toI R i.1 "__module__" (fun b s => if b then Then (W.get i.1 "__module__" s) R fun n s => Then (W.modGet n s) R k else
    match i.2 with
    | none => ByName W R i k s
    | some f => FileKnown W R k f (ByName W R i k) s) s) s

theorem learn_iff (R : Out (Exc U) ω β) (k : ω → Prop) : ∀ (l : List (U × U)) (s : ω), Learn W R k l s ↔ Then (learn W l s) R fun _ s => k s
  | [], s => by unfold Learn learn; rw [then_pure]
  | (n, m) :: l, s => by
    unfold Learn learn Both Inst isA
    simp only [then_bind, and_iff', has_iff, then_ite, learn_iff R k l, absfile_iff]
theorem holds_iff (R : Out (Exc U) ω β) (m o : U) (k : Bool → ω → Prop) (s : ω) : Holds W R m o k s ↔ Then (holds W m o s) R k := by
  unfold Holds holds
  rw [then_bind]; refine then_congr fun n s => ?_
  rw [then_bind, then_caught]
  refine tries_congr (fun _ s => ?_) fun e s => ?_
  · simp only [if_true, then_bind, then_pure]
  · simp only [Bool.false_eq_true, if_false, then_pure]
theorem fileKnown_iff (R : Out (Exc U) ω β) (k : U → ω → Prop) (f : PStr) (no : M ω U U) (s : ω) : FileKnown W R k f (fun s => Then (no s) R k) s ↔ Then ((do if ← W.inFile f then modOfFile W f else no : M ω U U) s) R k := by
  unfold FileKnown modOfFile; simp only [then_bind, then_ite]
theorem lastly_iff (R : Out (Exc U) ω β) (o : U) (k : U → ω → Prop) (s : ω) : Lastly W R o k s ↔ Then (lastly W o s) R k := by
  unfold Lastly lastly
  simp only [then_bind, then_ite, then_pure, holds_iff, not_iff', has_iff]
  refine then_congr fun _ _ => ?_
  unfold Has
  exact tries_congr (fun _ _ => by simp) fun _ _ => by simp
theorem absfile_ex (i : U × Option PStr) (s : ω) (r : Out (Exc U) ω PStr) : AbsfileIs W.toF i s r (fun f s => r = (.ok f, s)) ↔ r = getabsfile W.toF i s := (absfile_iff W.toF i s r _).trans (then_last ..)
theorem byFileName_iff (R : Out (Exc U) ω β) (i : U × Option PStr) (k : U → ω → Prop) (s : ω) : ByName W R i k s ↔ Then (byFileName W i s) R k := by
  unfold ByName byFileName
  simp only [absfile_ex, exists_eq_left]
  rw [then_bind, then_caught]
  refine tries_congr (fun f s => ?_) fun e s => ?_
  · dsimp only
    have h1 : FileKnown W R k f (Lastly W R i.1 k) = fun s => Then ((do if ← W.inFile f then modOfFile W f else lastly W i.1 : M ω U U) s) R k := by
      funext s; rw [show Lastly W R i.1 k = fun s => Then (lastly W i.1 s) R k from funext fun s => propext (lastly_iff W R i.1 k s)]; exact propext (fileKnown_iff W R k f _ s)
    have h2 : (fun s => Then (W.modules s) R fun l s => Learn W R (FileKnown W R k f (Lastly W R i.1 k)) l s) = fun s => Then ((do learn W (← W.modules); if ← W.inFile f then modOfFile W f else lastly W i.1 : M ω U U) s) R k := by
      funext s; rw [h1, then_bind]; refine propext (then_congr fun l s => ?_); rw [learn_iff, then_bind]
    rw [h2]; exact fileKnown_iff W R k f _ s
  · simp only [then_pure]
theorem getmodule_iff (i : U × Option PStr) (s : ω) (R : Out (Exc U) ω β) (k : U → ω → Prop) : GetmoduleIs W i s R k ↔ Then (getmodule W i s) R k := by
  unfold GetmoduleIs getmodule Inst isA
  rw [then_bind]; refine then_congr fun b s => ?_
  rw [then_ite, then_pure]; refine iteC Iff.rfl ?_
  rw [then_bind, has_iff]
  refine Iff.of_eq (congrArg (fun k => Has W.toI R i.1 "__module__" k s) (k_eq' fun b s => ?_))
  rw [then_ite, then_bind]; refine iteC Iff.rfl ?_
  obtain ⟨o, _ | f⟩ := i
  · exact byFileName_iff W R _ k s
  · dsimp only
    rw [show ByName W R (o, some f) k = fun s => Then (byFileName W (o, some f) s) R k from funext fun s => propext (byFileName_iff W R _ k s)]
    exact fileKnown_iff W R k f _ s
where k_eq' {X : Type} {a b : X → ω → Prop} (h : ∀ x s, a x s ↔ b x s) : a = b := funext fun x => funext fun s => propext (h x s)
theorem getmoduleE : Only (GetmoduleIs W) (getmodule W) := only (getmodule_iff W)
end
end PyLean.CoreLibs.InspectMod.Cmd
