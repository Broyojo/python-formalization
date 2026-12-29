import PyLean.TextLibs.Pdb.OutDiff
import PyLean.TextLibs.Dt.Help
import PyLean.TextLibs.Dt.Example

/-! `dt.` difftest cases, see difftest/textlibs_doctest.py; the calls of the outside are answered from a list as in Pdb/OutDiff.lean. -/

namespace PyLean.TextLibs.Pdb.Out.Dt

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T ri ro rl rn rb jo jl ji jn)
def flagsOf (l : List (T × V)) : Flags := l.map fun x => (x.1, match x.2 with | .int i => i.toNat | _ => 0)
def featuresOf (l : List V) : Features := l.filterMap fun v => match v.members with | some [.str n, f, .int i] => some (n, f, i.toNat) | _ => none
def textO : V → Option T | .str t => some t | _ => none
def rop (j : Json) (s : String) (args : List V) : Except String (M V) := match s, args with
  | "register", [.str n, f] => let r := registerFlag n (flagsOf ((namesOf f).getD [])); return return V.list [.int r.1, dictV (r.2.map fun x => (x.1, .int x.2))]
  | "future", [f, g] => return return .int (futureFlags (featuresOf (f.members.getD [])) ((namesOf g).getD []))
  | "indent", [.str t] => do match ← left j with | [o0] => return return .str (indentT t (match dflt o0 (.int 4) with | .int i => i | _ => 0)) | _ => throw s
  | "comment", [.str t] => return return .str (commentLine t)
  | "details", [.str t] => return return .str (stripDetails t)
  | "ellipsis", [.str a, .str b] => return return .bool (ellipsisMatch a b)
  | "resultsNew", [a, b, c] => do match ← left j with | [o0] => return resultsNewA a b c o0 | _ => throw s
  | "resultsRepr", _ => return resultsRepr
  | "nItems", [a] => return return .str (match a with | .dict l => nItems (l.members.getD []) | a => nItems (a.members.getD []))
  | "normalize", [a] => do match ← left j with | [o0] => return normalizeModuleA a o0 | _ => throw s
  | "load", [a, b, c, d] => return loadTestfile a b c d
  | "traceback", [a] => return exceptionTraceback a
  | "spoofValue", _ => return spoofValue
  | "spoofTruncate", _ => do match ← left j with | [o0] => return spoofTruncateA o0 | _ => throw s
  | "redirectInit", [a] => return redirectInit a
  | "redirectTrace", _ => do match ← left j with | [o0, o1] => return redirectTraceA o0 o1 | _ => throw s
  | "redirectContinue", _ => return redirectContinue
  | "redirectDispatch", a => return redirectDispatch a
  | "relative", [a, .str t] => return relativePath a t
  | "exampleInit", [.str a, b] => do match ← left j with
    | [o0, o1, o2, o3] => return exampleInitA a (textO b) (o0.map textO) o1 o2 o3
    | _ => throw s
  | "exampleEq", [.meth a, .bool b] => return exampleEq a b
  | "exampleHash", [.meth a] => return exampleHash a
  | "docTestInit", [a, b, c, d, e, f] => return docTestInit a b c d e f
  | "docTestRepr", [.meth a] => return docTestRepr a
  | "docTestEq", [.meth a, .bool b] => return docTestEq a b
  | "docTestHash", [.meth a] => return docTestHash a
  | "docTestLt", [.bool b] => return docTestLt (cs "DocTest") b
  | s, _ => throw s
def run (_ : String) (j : Json) : Except String Json := do
  let attrs ← rl rat (← field j "attrs")
  let script ← rl rans (← field j "script")
  let op ← rop j (← (← field j "op").getStr?) (← rl rv (← field j "args"))
  let (r, s) := op (world script.toArray []) { attrs := fun n => attrs.lookup n }
  let names ← rl rt (← field j "names")
  return Json.mkObj [("ok", jl [match r with | .ok v => jl [toJson "ok", jv v] | .error e => jx e, jl (s.log.map jcall), jl (names.map fun n => jo (fun v => jl [jv v]) (s.attrs n))])]
end PyLean.TextLibs.Pdb.Out.Dt
