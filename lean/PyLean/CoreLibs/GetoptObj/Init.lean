import PyLean.CoreLibs.CBisect.Spec

/-! `GetoptError.__init__`, Lib/getopt.py:39-42, for any message and option and any class derived from it: `__setattr__` may be overridden. -/

namespace PyLean.CoreLibs.GetoptObj

open PyLean PyLean.CoreLibs.CBisect
open PyLean.CoreLibs.Functools.Eff (EM Then raise bind_run pure_run raise_run)

/-- `V` are the objects. `setattr` is `self.name = value`, `baseInit` is `Exception.__init__(self, *args)`. -/
structure IWorld (σ V : Type) where
  empty : V
  setattr : String → V → EM σ Unit
  baseInit : List V → EM σ Unit

/-- `__init__(self, msg, opt='')`; `opt` is `none` if it is not given. -/
def init {σ V : Type} (W : IWorld σ V) (msg : V) (opt : Option V) : EM σ Unit := do
  W.setattr "msg" msg
  W.setattr "opt" (opt.getD W.empty)
  W.baseInit [msg, opt.getD W.empty]

abbrev InitFn := {σ V : Type} → IWorld σ V → V → Option V → EM σ Unit

/-- `f` sets `msg`, then `opt`, the empty string if it is not given, then gives both to `Exception.__init__`, which makes them `args`; the first
exception ends it, and the steps after that are not taken. -/
def IsInit (f : InitFn) : Prop := ∀ (σ V : Type) (W : IWorld σ V) (msg : V) (opt : Option V) (s : σ) (r : Py Unit × σ),
  (Then (W.setattr "msg" msg s) r fun _ s =>
    (∀ o, opt = some o → Then (W.setattr "opt" o s) r fun _ s => Then (W.baseInit [msg, o] s) r fun _ s => r = (.ok (), s)) ∧
    (opt = none → Then (W.setattr "opt" W.empty s) r fun _ s => Then (W.baseInit [msg, W.empty] s) r fun _ s => r = (.ok (), s))) ↔
  r = f W msg opt s

namespace Wrong
def swapped : InitFn := fun W msg opt => do W.setattr "opt" (opt.getD W.empty); W.setattr "msg" msg; W.baseInit [msg, opt.getD W.empty]
def onlyMsg : InitFn := fun W msg opt => do W.setattr "msg" msg; W.setattr "opt" (opt.getD W.empty); W.baseInit [msg]
def noBase : InitFn := fun W msg opt => do W.setattr "msg" msg; W.setattr "opt" (opt.getD W.empty)
def msgAsOpt : InitFn := fun W msg opt => init W msg (some (opt.getD msg))

/-- Attributes and `args` as a list of what was set. -/
def world : IWorld (List (String × List Nat)) Nat where
  empty := 0
  setattr n v s := (.ok (), (n, [v]) :: s)
  baseInit l s := (.ok (), ("args", l) :: s)
end Wrong

open Wrong in
def InitRow : Prop := IsInit init ∧ ¬ IsInit swapped ∧ ¬ IsInit onlyMsg ∧ ¬ IsInit noBase ∧ ¬ IsInit msgAsOpt

theorem init_is : IsInit init := by
  intro σ V W msg opt s r
  have last : ∀ o s, (Then (W.setattr "opt" o s) r fun _ s => Then (W.baseInit [msg, o] s) r fun _ s => r = (.ok (), s)) ↔
      r = (W.setattr "opt" o >>= fun _ => W.baseInit [msg, o]) s := by
    intro o s
    refine then_iff fun _ s => ?_
    refine (then_iff (f := fun _ => pure ()) fun _ _ => Iff.rfl).trans (Iff.of_eq (congrArg (r = ·) ?_))
    rw [bind_run]; rcases W.baseInit [msg, o] s with ⟨_ | _, _⟩ <;> rfl
  refine then_iff fun _ s => ?_
  cases opt with
  | none => simpa using last W.empty s
  | some o => simpa using last o s

theorem init_unique {f : InitFn} (h : IsInit f) {σ V : Type} (W : IWorld σ V) (msg : V) (opt : Option V) (s : σ) : f W msg opt s = init W msg opt s :=
  (init_is σ V W msg opt s _).1 ((h σ V W msg opt s _).2 rfl)

theorem initRow_proven : InitRow :=
  have no {f : InitFn} (h : (f Wrong.world 1 none []).2 ≠ (init Wrong.world 1 none []).2) : ¬ IsInit f :=
    fun h' => h (congrArg Prod.snd (init_unique h' _ _ _ _))
  ⟨init_is, no (by decide), no (by decide), no (by decide), no (by decide)⟩

end PyLean.CoreLibs.GetoptObj
