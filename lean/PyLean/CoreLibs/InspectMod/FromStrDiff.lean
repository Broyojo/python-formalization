import PyLean.CoreLibs.InspectMod.ObjDiff
import PyLean.CoreLibs.InspectMod.FromStr2

/-! Difftest of FromStr.lean and FromStr2.lean, difftest/corelibs_inspect_fromstr_diff.py. The case has the answers of the outside: the tokens, the tree, the value of each name, sum and literal. 10 is the object, 11 its `__objclass__`; other numbers are values. -/

namespace PyLean.CoreLibs.InspectMod.StrDiff

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli PyLean.CoreLibs.InspectMod

abbrev D := Except String
def excOf (j : Json) : D (Exc Nat) := do match (← j.getArr?).toList with | [a, b] => return .py (← a.getStr?) (← dec b) | _ => .error "exc"
/-- A number, or an exception as a pair. -/
def ansOf (j : Json) : D (Except (Exc Nat) Nat) := match j with | .arr _ => return .error (← excOf j) | j => return .ok (← j.getNat?)
partial def exprOf (j : Json) : D (Expr Nat) := do
  let l := (← j.getArr?).toList
  match (← (l.headD .null).getStr?), l.tail with
  | "c", [v] => return .const (← v.getNat?)
  | "n", [s, b] => return .name (← dec s) (← b.getBool?)
  | "a", [e, s] => return .attr (← exprOf e) (← dec s)
  | "b", [a, o, b] => return .bin (← exprOf a) (match ← o.getStr? with | "Add" => .add | "Sub" => .sub | "BitOr" => .or_ | _ => .other) (← exprOf b)
  | "k", k :: cs => return .node (← k.getNat?) (← cs.foldrM (fun c r => do return .cons (← exprOf c) r) .nil)
  | _, _ => .error "expr"
def keyOf : Expr Nat → String
  | .const v => s!"c{v}" | .name _ _ => "n" | .attr _ _ => "a" | .bin .. => "b" | .node k cs => s!"({k}{keyOf cs})" | .nil => "" | .cons a b => " " ++ keyOf a ++ keyOf b
def opKey : BinOp → String | .add => "Add" | .sub => "Sub" | .or_ => "BitOr" | .other => "?"
def argOf (j : Json) : D PArg := do match (← j.getArr?).toList with | [a, b] => return (← dec a, ← b.getBool?) | _ => .error "arg"
def optJ {α : Type} (f : Json → D α) (j : Json) : D (Option α) := if j.isNull then return none else return some (← f j)
def argsOf (j : Json) : D (FnArgs Nat) := do
  let g {α : Type} (k : String) (f : Json → D α) : D α := do f (← field j k)
  return { posonly := ← g "posonly" (decL argOf), args := ← g "args" (decL argOf), defaults := ← g "defaults" (decL exprOf), vararg := ← g "vararg" (optJ argOf), kwonly := ← g "kwonly" (decL argOf), kwDefaults := ← g "kwdefaults" (decL (optJ exprOf)), kwarg := ← g "kwarg" (optJ argOf) }
def tableOf (j : Json) : D (List (String × Except (Exc Nat) Nat)) := decL (fun j => do match (← j.getArr?).toList with | [a, b] => return (← a.getStr?, ← ansOf b) | _ => .error "table") j
def tokOf (j : Json) : D (TTy × PStr) := do match (← j.getArr?).toList with | [a, b] => return (match ← a.getStr? with | "e" => .encoding | "o" => .op | _ => .other, ← dec b) | _ => .error "tok"
def spaces (c : Nat) : Bool := 9 ≤ c ∧ c ≤ 13 ∨ 28 ≤ c ∧ c ≤ 32
def isSub (l : List String) : Exc Nat → Bool | .py c _ => c ∈ l | _ => false
def encStrip (r : PStr × Option Nat) : Json := .arr #[enc r.1, match r.2 with | some n => (n : Nat) | none => .null]
def handler (fn : String) (j : Json) : Option (D Json) :=
  if fn ≠ "fromstr" then none else some do
  let sig ← dec (← field j "sig")
  let ls ← decL dec (← field j "lines")
  let toks ← decL tokOf (← field j "toks"); let e ← optJ excOf (← field j "tokexc")
  let tok : List PStr → Toks Nat := fun l => if l = ls then (toks, e) else ([], some (.py "otherLines" []))
  if (← getStr j "what") = "strip" then return Json.mkObj [("ok", Json.mkObj [("r", encR encStrip (stripSyntax spaces tok sig)), ("log", .arr #[])])] else
  let prog ← dec (← field j "program")
  let tree : Except (Exc Nat) (FnArgs Nat) ← (match ← field j "tree" with | .arr a => do return .error (← excOf (.arr a)) | t => do return .ok (← argsOf t))
  let ev ← tableOf (← field j "eval"); let ops ← tableOf (← field j "ops"); let lits ← tableOf (← field j "lits"); let simple ← decL (·.getNat?) (← field j "simple")
  let attrs ← tableOf (← field j "attrs"); let falsy ← decL (·.getNat?) (← field j "falsy")
  let ans (t : List (String × Except (Exc Nat) Nat)) (k : String) : OM Nat := match t.lookup k with | some r => ofE r | none => err "noAnswer" (cs k)
  let W : SQ Tape.St Nat := { DT [] [] [] [] with
    none := 0
    isinst := fun o c => pure (c = .module ∧ (o = 20 ∨ o = 21))
    get := fun o n => do
      if o = 10 ∨ o = 11 then note s!"get {o} {n}"
      if n = "__dict__" then pure o else match attrs.lookup s!"{o} {n}" with | some r => ofE r | none => attrErr
    isAttr := isSub ["AttributeError"]
    truth := fun o => pure (o ∉ falsy)
    repr := fun o => do note s!"repr {o}"; pure (cs s!"<{o}>")
    tok := tok, space := spaces
    parse := fun p => if p = prog then tree else .error (.py "otherProgram" p)
    isSyntaxError := isSub ["SyntaxError", "IndentationError", "TabError"], isNameError := isSub ["NameError", "UnboundLocalError"], isValueError := isSub ["ValueError", "UnicodeError"]
    evalMod := fun m s => ans ev s!"{m.getD 0} {String.ofList (s.map Char.ofNat)}"
    evalSys := fun s => ans ev s!"sys {String.ofList (s.map Char.ofNat)}"
    simple := fun v => pure (v ∈ simple)
    binop := fun o a b => ans ops s!"{opKey o} {a} {b}"
    lit := fun e => ans lits (keyOf e)
    sysModule := fun n => ans attrs s!"module {n}" }
  return Json.mkObj [("ok", run { log := [], fails := [] } (fromstr W ⟨← getNat j "cls", 10, sig, ← getBool j "skip"⟩) fun r => .arr #[(r.1 : Nat), .arr (r.2.params.map fun p => encSlots p.slots).toArray])]
end PyLean.CoreLibs.InspectMod.StrDiff
