import PyLean.CoreLibs.AnnotLib.Fun

/-! A world for the difftest and for the wrong functions: what Python code does is a script of steps, each with the call that it expects; everything else is a table. -/

namespace PyLean.CoreLibs.AnnotLib

open PyLean.CoreLibs.Cli (PStr cs)

/-- One call: its kind, its arguments, the names that it looks up in the globals of the new function, and its outcome; `none` is an attribute or item that is not there. -/
structure Step where
  kind : String
  args : List V
  looks : List PStr := []
  ret : R V
  deriving DecidableEq
structure Tables where
  bases : List (String × List String) := []
  types : List Nat := []
  modules : List Nat := []
  callables : List Nat := []
  strs : List Nat := []
  falses : List Nat := []
  partials : List Nat := []
  named : List (Nat × Named) := []
  fns : List (Nat × Fn) := []
  typeNames : List (V × PStr) := []
  texts : List (V × R PStr) := []
  reprs : List (V × R PStr) := []
  unparse : List (A × R PStr) := []
  parse : List (PStr × R A) := []
  attrs : List ((V × PStr) × R (Option V)) := []
  cells : List (Option V) := []
  builtins : List (V × Names) := []
  globals : List Names := []
  sysModules : List (V × V) := []
  vars : List (V × R V) := []
  names : List (V × PStr) := []
abbrev TS := St × List Step
def absent {α : Type} (what : String) : M TS α := throw ("absent", cs what)
def looksUp (d : Nat) : List PStr → M TS Unit
  | [] => pure ()
  | n :: l => do let _ ← (heap (lookup d n) : M TS V); looksUp d l
/-- The next step of the script, which has to be this call. The function that `types.FunctionType` makes for the dict `d` is the object 1000 + d. -/
def next (kind : String) (args : List V) (d : Option Nat) : M TS V := fun s => match s.2 with
  | [] => absent ("end: " ++ kind) s
  | p :: l => if p.kind = kind ∧ p.args = args then (do (match d with | some d => looksUp d p.looks | none => pure ()); lift p.ret : M TS V) (s.1, l) else absent ("other step: " ++ kind) s
def tab {κ β : Type} [DecidableEq κ] (what : String) (l : List (κ × R β)) (k : κ) : M TS β := match l.find? (·.1 = k) with
  | some p => lift p.2
  | none => absent what
def isIn (l : List Nat) : V → Bool | .obj n => n ∈ l | _ => false
def dsetV (d : List (V × V)) (k v : V) : List (V × V) := if d.any (·.1 = k) then d.map fun p => if p.1 = k then (k, v) else p else d ++ [(k, v)]
/-- `x.items()` of a stringifier, and `for k, v in` it: `x.items` and its call are stringifiers, the loop has one item, `*x.items()`, and to unpack that gives one value. -/
def starItems (i : Nat) : M St (List (V × V)) := do
  let at_ := fun (v : V) => match v with | .st j => j | _ => 0
  let a ← getAttr i (cs "items"); let c ← call ⟨fun _ => .ok .nul, fun _ _ => .ok [], fun _ _ => .ok []⟩ (at_ a) [] []; let l ← iter (at_ c)
  let _ ← iter (at_ (l.headD (.k .none)))
  throw ("ValueError", cs "not enough values to unpack (expected 2, got 1)")
def Tables.world (T : Tables) : World (List Step) where
  isa c b := ((T.bases.find? (·.1 = c)).map fun p => decide (b ∈ p.2)).getD (decide (c = b) || decide (b = "Exception"))
  isType := isIn T.types
  isModule := isIn T.modules
  callable v := isIn T.callables v || isIn T.types v
  isStr := isIn T.strs
  truthy v _ := match v with
    | .k .none | .k (.bool false) | .k (.str []) | .dict [] | .tup [] | .list [] => false
    | .k (.int i) => decide (i ≠ 0)
    | v => !isIn T.falses v
  asDict v _ := match v with | .dict l => some l | _ => none
  named v := match v with | .obj n => T.named.lookup n | _ => none
  fn v := match v with | .obj n => T.fns.lookup n | _ => none
  noAttr v n := ("AttributeError", ((T.typeNames.find? (·.1 = v)).map (·.2)).getD [] ++ cs " has no attribute '" ++ n ++ cs "'")
  str v := match v with | .k (.str s) => pure s | v => tab "text" T.texts v
  repr v := fun s => match v with
    | .st n => if (s.1.fr n).isRef then tab "repr" T.reprs v s else (match (s.1.fr n).node with | .name m => (.ok m, s) | .ast a => tab "unparse" T.unparse a s | .none => absent "node" s)
    | v => tab "repr" T.reprs v s
  unparse a := tab "unparse" T.unparse a
  parse e := ((T.parse.find? (·.1 = e)).map (·.2)).getD (.error ("absent", e))
  getattr v n := tab "attr" T.attrs (v, n)
  baseAnn v := next "base" [v] none
  call f args := next "call" (f :: args) (match f with | .obj n => if 1000 ≤ n then some (n - 1000) else none | _ => none)
  items v := match v with
    | .dict l => pure l
    | .st i => fun s => if (s.1.fr i).isRef then throw ("AttributeError", ((T.typeNames.find? (·.1 = v)).map (·.2)).getD [] ++ cs " has no attribute 'items'") s else heap (starItems i) s
    | v => throw ("AttributeError", ((T.typeNames.find? (·.1 = v)).map (·.2)).getD [] ++ cs " has no attribute 'items'")
  mkFunc c d cl a k := do
    let _ ← next "mk" [c, .k (.int d), (match cl with | none => .k .none | some l => .tup (l.map fun c => match c with | .old n => .k (.int n) | .new v => v)), a, k] none
    pure (.obj (1000 + d))
  cell n _ := (T.cells[n]?).join
  builtins v _ := ((T.builtins.find? (·.1 = v)).map (·.2)).getD []
  globalsOf n _ := T.globals.getD n []
  evaluate j f := next "evaluate" [.st j, .k (.int f)] none
  module v _ := (T.sysModules.find? (·.1 = v)).map (·.2)
  vars v := tab "vars" T.vars v
  isPartial v _ := isIn T.partials v
  withParams p l := match p, l with
    | .tup ps, l => match l.getD (.dict []) with
      | .dict l => pure (.dict (l.foldl (fun d p => dsetV d p.1 p.2) (ps.foldl (fun d p => dsetV d (.k (.str (((T.names.find? (·.1 = p)).map (·.2)).getD []))) p) [])))
      | _ => absent "locals"
    | _, _ => absent "params"
  eval t g l := next "eval" [.k (.str t), g.getD (.k .none), l.getD (.k .none)] none
end PyLean.CoreLibs.AnnotLib
