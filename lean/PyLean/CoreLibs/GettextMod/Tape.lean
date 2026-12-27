import PyLean.CoreLibs.GettextMod.Base

/-! A scripted world: an operation on a scripted object writes a line to the log and takes its outcome from a tape. -/

namespace PyLean.CoreLibs.GettextMod.Tape

open PyLean
open PyLean.CoreLibs.Functools.Eff (EM raise)

inductive Val where
  | none | int (n : Int) | str (s : String) | obj (k : Nat)
  deriving DecidableEq, Repr

structure St where
  /-- A value, or the number of an exception. -/
  tape : List (Except Nat Val)
  log : List String := []
  domain : Val := .str "messages"
  frames : List Bool := [false, false]

def exc : Nat → PyExc
  | 0 => .typeError "S" | 1 => .keyError "'S'" | 2 => .named "OSError" "S" | 3 => .valueError "S" | _ => .named "KeyboardInterrupt" "S"
def Val.show : Val → String
  | .none => "None" | .int n => toString n | .str s => "'" ++ s ++ "'" | .obj k => "S" ++ toString k
def shows (l : List Val) : String := ", ".intercalate (l.map Val.show)

def op (line : String) : EM St Val := fun s =>
  let s := { s with log := line :: s.log }
  match s.tape with
  | [] => (.ok .none, s)
  | .ok v :: t => (.ok v, { s with tape := t })
  | .error k :: t => (.error (exc k), { s with tape := t })
/-- An object with methods. -/
def asObj : Val → Val | .obj k => .obj k | _ => .obj 50
def truth : Val → EM St Bool
  | .none => pure false | .int n => pure (n ≠ 0) | .str s => pure (s ≠ "")
  | .obj k => do match ← op s!"bool S{k}" with | .int n => pure (n % 2 = 1) | _ => pure true
def typeName : Val → String | .none => "NoneType" | .int _ => "int" | .str _ => "str" | .obj _ => "S"
def key : Key Val → String | .one a => a.show | .pair a b => s!"({shows [a, b]})"

def world : World St Val where
  none := .none
  int n := .int n
  attr o n := do
    let v ← op s!"{o.show}.{n}"
    pure (if n = "_catalog" ∨ n = "CONTEXT" then asObj v else if n = "_fallback" then (match v with | .none => .none | .int 0 => .int 0 | v => asObj v) else v)
  setattr o n v := do let _ ← op s!"{o.show}.{n} = {v.show}"; pure ()
  call o n a := match o with
    | .obj _ => op s!"{o.show}.{n}({shows a})"
    | v => raise (.named "AttributeError" s!"'{typeName v}' object has no attribute '{n}'")
  truth := truth
  eqOne
    | .int n => pure (n = 1)
    | .obj k => do let v ← op s!"S{k} == 1"; truth v
    | _ => pure false
  round
    | .int _ => pure ()
    | .obj k => do let _ ← op s!"round S{k}"; pure ()
    | _ => raise (.typeError "round")
  index
    | .int n => pure (.int n)
    | .obj k => do match ← op s!"index S{k}" with | .int n => pure (.int n) | _ => raise (.typeError "index")
    | _ => raise (.typeError "index")
  className
    | .obj k => do let _ ← op s!"class S{k}"; pure "S"
    | v => pure (typeName v)
  warn m l := do let _ ← op s!"warn {m} {l}"; pure ()
  frames := St.frames
  format f a b := op s!"{f.show} % ({shows [a, b]})"
  get d k := do match ← op s!"{d.show}.get({key k})" with | .none => pure none | v => pure (some v)
  item d k := op s!"{d.show}[{key k}]"
  setBuiltin n v := do let _ ← op s!"builtins {n} = {v.show}"; pure ()
  setOf o := do match ← op s!"set({o.show})" with
    | .int n => pure ((["gettext", "ngettext", "npgettext", "pgettext", "other"].zipIdx.filter fun (_, i) => n / (2 ^ i : Nat) % 2 = 1).map (·.1))
    | _ => pure []
  order l := l
  order_perm _ := .refl _
  domain := St.domain
  setDomain d s := { s with domain := d }
  dirGet d e := op s!"dirs.get({shows [d, e]})"
  dirSet d v := do let _ ← op s!"dirs[{d.show}] = {v.show}"; pure ()
  defaultDir _ := .str "DEF"
  translation d l f := do let v ← op s!"translation({shows [d, l]}, {f})"; pure (asObj v)
  isA e c := e.className = c

def view (r : Py Val × St) : (Val ⊕ String) × List String × Val :=
  ((match r.1 with | .ok a => .inl a | .error e => .inr (e.className ++ e.message)), r.2.log, r.2.domain)

end PyLean.CoreLibs.GettextMod.Tape
