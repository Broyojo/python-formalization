import PyLean.TextLibs.Pdb.OutDiff
import PyLean.TextLibs.Dt.Help
import PyLean.TextLibs.Dt.Finder
import PyLean.TextLibs.Dt.Checker
import PyLean.TextLibs.Dt.Runner
import PyLean.TextLibs.Dt.Debug
import PyLean.TextLibs.Dt.Tests
import PyLean.TextLibs.Dt.Cases
import PyLean.TextLibs.Dt.Script

/-! `dt.` difftest cases, see difftest/textlibs_doctest.py; the calls of the outside are answered from a list as in Pdb/OutDiff.lean. -/

namespace PyLean.TextLibs.Pdb.Out.Dt

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T ri ro rl rn rb jo jl ji jn)
def flagsOf (l : List (T × V)) : Flags := l.map fun x => (x.1, match x.2 with | .int i => i.toNat | _ => 0)
def featuresOf (l : List V) : Features := l.filterMap fun v => match v.members with | some [.str n, f, .int i] => some (n, f, i.toNat) | _ => none
def dictO (o : List (Nat × Bool)) : V := .dict (V.list (o.map fun x => V.list [.int x.1, .bool x.2]))
def flagsV (f : V) : Flags := flagsOf ((namesOf f).getD [])
def textsV (l : V) : List T := (l.members.getD []).filterMap fun | .str t => some t | _ => none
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
  | "checkPromptBlank", [l, .int i, n, .int k] => return checkPromptBlank (textsV l) i.toNat n k
  | "checkPrefix", [l, .str p, n, .int k] => return checkPrefix (textsV l) p n k
  | "minIndent", [.str t] => return return .int (minIndent t)
  | "findOptions", [f, .str t, n, .int k] => return do return dictO (← findOptions (flagsV f) t n k)
  | "parseExample", [f, .str i, .str a, .str b, n, .int k] => return do
    let p ← parseExample (flagsV f) i a b n k
    return V.list [.str p.source, dictO p.options, .str p.want, match p.excMsg with | some t => .str t | none => .none]
  | "parse", [f, .str t] => do match ← left j with | [o0] => return do return V.list ((← parseA (flagsV f) t o0).map Item.v) | _ => throw s
  | "getExamples", [f, .str t] => do match ← left j with | [o0] => return do return V.list ((← getExamplesA (flagsV f) t o0).map Item.v) | _ => throw s
  | "getDoctest", [f, .str t, a, b, c, d] => return getDoctest (flagsV f) t a b c d
  | "finderInit", _ => do match ← left j with | [a, b, c, d] => return finderInitA a b c d | _ => throw s
  | "find", [o] => do match ← left j with | [a, b, c, d] => return finderFindA o a b c d | _ => throw s
  | "fromModule", [a, b] => return fromModule a b
  | "isRoutine", [a] => return isRoutine a
  | "finderStep", [o, n, m, l, g] => return finderStep o n m l g
  | "getTest", [o, n, m, g, l] => return getTest o n m g l
  | "findLineno", [o, l] => return findLineno o (if l = .none then none else some (textsV l))
  | "toAscii", [a] => return toAscii a
  | "checkOutput", [a, b, .int o] => return checkOutput a b o
  | "fancyDiff", [a, b, .int o] => return fancyDiff a b o
  | "outputDifference", [e, .str g, .int o] => return outputDifference e g o
  | "runnerInit", _ => do match ← left j with | [a, b, c] => return runnerInitA a b c | _ => throw s
  | "reportSkip", [a, b, c] => return reportSkip a b c
  | "reportStart", [a, b, c] => return reportStart a b c
  | "reportSuccess", [a, b, c, d] => return reportSuccess a b c d
  | "reportFailure", [a, b, c, d] => return reportFailure a b c d
  | "reportUnexpected", [a, b, c, d] => return reportUnexpected a b c d
  | "failureHeader", [a, b] => return failureHeader a b
  | "runInner", [a, b, c] => return runInner a b c
  | "recordOutcome", [a, .int f, .int t, .int k] => return recordOutcome a f t k
  | "patchedGetlines", [.str a] => do match ← left j with | [b] => return patchedGetlinesA a b | _ => throw s
  | "runTest", [a] => do match ← left j with | [b, c, d] => return runTestA a b c d | _ => throw s
  | "outWriter", [a, b, c] => return outWriter a b c
  | "summarize", _ => do match ← left j with | [a] => return summarizeA a | _ => throw s
  | "merge", [a] => return merge a
  | "failureInit", [a, b, c] => return failureInit a b c
  | "unexpectedInit", [a, b, c] => return unexpectedInit a b c
  | "failureStr", _ => return testStr "DocTestFailure"
  | "unexpectedStr", _ => return testStr "UnexpectedException"
  | "debugRun", [a] => do match ← left j with | [b, c, d] => return debugRunA a b c d | _ => throw s
  | "debugUnexpected", [a, b, c, d] => return debugUnexpected a b c d
  | "debugFailure", [a, b, c, d] => return debugFailure a b c d
  | "testmod", _ => do match ← left j with | [a, b, c, d, e, f, g, h, i] => return testmodA ⟨a, b, c, d, e, f, g, h, i⟩ | _ => throw s
  | "testfile", [f] => do match ← left j with | [a, b, c, d, e, g, h, i, k, l, m] => return testfileA f ⟨a, b, c, d, e, g, h, i, k, l, m⟩ | _ => throw s
  | "runExamples", [f, g] => do match ← left j with | [a, b, c, d] => return runExamplesA f g a b c d | _ => throw s
  | "setReportflags", [f] => return setReportflags f
  | "caseRunnerInit", [a, b, c, k] => return caseRunnerInit (a.members.getD []) b c ((namesOf k).getD [])
  | "subTest", _ => return subTest
  | "addSkip", [a, b, c] => return addSkip a b c
  | "addSuccess", [a, b, c, d] => return addSuccess a b c d
  | "addUnexpected", [a, b, c, d] => return addUnexpected a b c d
  | "addFailure", [a, b, c, d] => return addFailure a b c d
  | "addTraceback", [a, b, c] => return addTraceback a b c
  | "caseInit", [t] => do match ← left j with | [a, b, c, d] => return caseInitA t a b c d | _ => throw s
  | "caseSetUp", _ => return caseSetUp
  | "caseTearDown", _ => return caseTearDown
  | "caseRun", _ => do match ← left j with | [a] => return caseRunA a | _ => throw s
  | "runCase", _ => return runCase
  | "failureText", [e] => return failureText e
  | "caseDebug", _ => return caseDebug
  | "caseId", _ => return caseId
  | "caseEq", [.meth a, .bool b] => return caseEq a b
  | "caseHash", [.meth a] => return caseHash a
  | "caseRepr", _ => return caseRepr
  | "caseShort", _ => return caseShort
  | "skipInit", [m] => return skipInit m
  | "skipSetUp", _ => return skipSetUp
  | "testSkip", _ => return nothing0
  | "skipShort", _ => return skipShort
  | "removeTest", [i] => return nothing1 i
  | "docTestSuite", [k] => do match ← left j with | [a, b, c, d] => return docTestSuiteA a b c d ((namesOf k).getD []) | _ => throw s
  | "fileId", _ => return fileId
  | "fileRepr", _ => return fileRepr
  | "fileFailure", [e] => return fileFailure e
  | "docFileTest", [f, k] => do match ← left j with | [a, b, c, d, e] => return docFileTestA f ⟨a, b, c, d, e⟩ ((namesOf k).getD []) | _ => throw s
  | "docFileSuite", [l, k] => return docFileSuite (l.members.getD []) ((namesOf k).getD [])
  | "script", [f, t] => return scriptFrom (flagsV f) t
  | "testSource", [m, n] => return testSource m n
  | "debugSrc", [t] => do match ← left j with | [a, b] => return debugSrcA t a b | _ => throw s
  | "debugScript", [t] => do match ← left j with | [a, b] => return debugScriptA t a b | _ => throw s
  | "debugOne", [m, n] => do match ← left j with | [a] => return debugOneA m n a | _ => throw s
  | "tcInit", [v] => return tcInit v
  | "tcSquare", _ => return tcSquare
  | "tcGet", _ => return tcGet
  | "testMain", [f] => return testMain (flagsV f)
  | s, _ => throw s
def run (_ : String) (j : Json) : Except String Json := do
  let attrs ← rl rat (← field j "attrs")
  let script ← rl rans (← field j "script")
  let op ← rop j (← (← field j "op").getStr?) (← rl rv (← field j "args"))
  let (r, s) := op (world script.toArray []) { attrs := fun n => attrs.lookup n }
  let names ← rl rt (← field j "names")
  return Json.mkObj [("ok", jl [match r with | .ok v => jl [toJson "ok", jv v] | .error e => jx e, jl (s.log.map jcall), jl (names.map fun n => jo (fun v => jl [jv v]) (s.attrs n))])]
end PyLean.TextLibs.Pdb.Out.Dt
