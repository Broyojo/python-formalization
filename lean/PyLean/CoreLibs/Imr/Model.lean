import PyLean.CoreLibs.Flp.Model

/-! The frames of importlib are taken out of a traceback. Python/import.c:3690-3757, CPython 3.15.2, as it is written. An exception is an E, an entry of a traceback (a traceback object) is a B; `none` is NULL. -/

namespace PyLean.CoreLibs.Imr
open PyLean.CoreLibs.Flp (T cs)

/-- What the function reads and changes: the exception that is set, `__traceback__` of each exception, where None is NULL, and tb_next of each traceback object -/
structure St (E B : Type) where
  exc : Option E
  tb : E → Option B
  next : B → Option B
/-- What it only reads -/
structure World (E B : Type) where
  /-- config->verbose -/
  verbose : Int
  /-- PyType_IsSubtype(Py_TYPE(exc), PyExc_ImportError) -/
  isImportError : E → Bool
  /-- co_filename and co_name of the code of the frame tb_frame -/
  filename : B → T
  name : B → T

/-- A PyObject ** of the function: &base_tb, or &tb_next of a traceback object -/
inductive Link (B : Type) | base | of (b : B)

section
variable {E B : Type} [DecidableEq B] (W : World E B)
/-- *link = v, for base_tb and the tb_next of all -/
def set_ (link : Link B) (v : Option B) (base : Option B) (next : B → Option B) : Option B × (B → Option B) := match link with
  | .base => (v, next)
  | .of b => (base, fun x => if x = b then v else next x)
/-- now_in_importlib (:3729-3730) -/
def inImportlib_ (b : B) : Bool := decide (W.filename b = cs "<frozen importlib._bootstrap>") || decide (W.filename b = cs "<frozen importlib._bootstrap_external>")
/-- The loop (:3721-3749). C has no bound for the steps; the first number is one. outer_link is NULL before the first entry of importlib, where it is not used; here it is &base_tb then. -/
def loop_ (alwaysTrim : Bool) : Nat → Option B → Link B → Link B → Bool → Option B → (B → Option B) → Option B × (B → Option B)
  | n + 1, some tb, prev, outer, inImportlib, base, next =>
    let after := next tb
    let now := inImportlib_ W tb
    let outer := if now = true ∧ inImportlib = false then prev else outer
    if now = true ∧ (alwaysTrim = true ∨ W.name tb = cs "_call_with_frames_removed") then
      let (base, next) := set_ outer after base next
      loop_ alwaysTrim n after outer outer now base next
    else loop_ alwaysTrim n after (.of tb) outer now base next
  | _, _, _, _, _, base, next => (base, next)
/-- remove_importlib_frames() (:3692-3757) -/
def trim_ [DecidableEq E] (steps : Nat) (s : St E B) : St E B := match s.exc with
  | none => s
  | some exc =>
    if W.verbose ≠ 0 then s else
    let r := loop_ W (W.isImportError exc) steps (s.tb exc) .base .base false (s.tb exc) s.next
    { s with tb := fun e => if e = exc then r.1 else s.tb e, next := r.2 }
end
end PyLean.CoreLibs.Imr
