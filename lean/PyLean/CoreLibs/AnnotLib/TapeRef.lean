import PyLean.CoreLibs.AnnotLib.Ref
import PyLean.CoreLibs.AnnotLib.Tape

/-! The outside of ForwardRef on a script and tables. -/

namespace PyLean.CoreLibs.AnnotLib

open PyLean.CoreLibs.Cli (PStr cs)

structure RefTables where
  dattrs : List ((V × PStr) × R (Option Nat)) := []
  tparams : List (V × R (Option (List V))) := []
  pnames : List (V × R PStr) := []
  varsOf : List (V × R Names) := []
  idents : List PStr := []
  builtin : Names := []
  lazies : List Nat := []
  /-- Objects whose `==` is a step. -/
  eqs : List Nat := []
  /-- Objects whose `__bool__` is a step. -/
  bools : List Nat := []
  formats : List (V × PStr) := []
  parseEval : List (PStr × R A) := []
def natV : Option Nat → V | some n => .k (.int n) | none => .k .none
def namesV (l : Names) : V := .dict (l.map fun p => (.k (.str p.1), p.2))
def vNames : V → Names | .dict l => l.filterMap fun p => (match p.1 with | .k (.str s) => some (s, p.2) | _ => none) | _ => []
def vInt : V → Int | .k (.int i) => i | _ => 0
def cellV : Cell → V | .none => .k .none | .cell n => .k (.int n) | .dict l => .tup (l.map fun p => .tup [.k (.str p.1), .k (.int p.2)])
def pairsV (l : Names) : V := .tup (l.map fun p => .tup [.k (.str p.1), p.2])
def Tables.refWorld (T : Tables) (Q : RefTables) : RefWorld (List Step) := { T.world with
  dictAttr := fun v n => tab "dict" Q.dattrs (v, n)
  newGlobals := pure T.globals.length
  typeParams := tab "params" Q.tparams
  paramName := tab "pname" Q.pnames
  varsOf := tab "varsOf" Q.varsOf
  ident := fun t => t ∈ Q.idents
  builtin := fun _ => Q.builtin
  isLazy := isIn Q.lazies
  resolve := fun v => next "resolve" [v] none
  compile := fun t => do let v ← next "compile" [.k (.str t)] none; pure (vInt v).toNat
  evalDict := fun c g l s => let r := next "evald" [natV (some c), natV (some g), boolV l.given, namesV l.items] none s; let q := next "after" [] none r.2; ((r.1, match q.1 with | .ok v => vNames v | _ => []), q.2)
  evalFake := fun c g d => next "evalf" [natV (some c), natV (some g), natV (some d)] (some d)
  formatText := fun v => ((Q.formats.find? (·.1 = v)).map (·.2)).getD []
  parseEval := fun t => ((Q.parseEval.find? (·.1 = t)).map (·.2)).getD (.error ("absent", t))
  eq := fun a b => if isIn Q.eqs a then next "eq" [a, b] none else if isIn Q.eqs b then next "eq" [b, a] none else pure (boolV (decide (a = b)))
  boolOf := fun v => if isIn Q.bools v then do let r ← next "bool" [v] none; pure (decide (r = boolV true)) else fun s => (.ok (T.world.truthy v s), s)
  same := fun a b => decide (a = b)
  hash := fun k => do let v ← next "hash" [.k (.str k.text), k.module, natV k.globals, k.isClass, cellV k.cell, ownV k.owner, (match k.extra with | none => .k .none | some l => pairsV l)] none; pure (vInt v)
  union := fun a b => next "union" [a, b] none
  warnParams := fun t => do let _ ← next "warn" [.k (.str t)] none; pure ()
  deprecated := fun a b p => do let _ ← next "deprecated" [.k (.str a), .k (.str b), .tup [natV (some p.1), natV (some p.2)]] none; pure ()
  evalFwd := fun i a b c d => next "evalfwd" [.st i, a, b, c, d] none }
end PyLean.CoreLibs.AnnotLib
