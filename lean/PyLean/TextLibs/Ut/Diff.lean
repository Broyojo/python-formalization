import PyLean.TextLibs.Dt.Diff
import PyLean.TextLibs.Ut.Run
import PyLean.TextLibs.Ut.Warns
import PyLean.TextLibs.Ut.Asserts2
import PyLean.TextLibs.Ut.Diffs
import PyLean.TextLibs.Ut.UtilLists
import PyLean.TextLibs.Ut.Log
import PyLean.TextLibs.Ut.ResultTb
import PyLean.TextLibs.Ut.Signals
import PyLean.TextLibs.Ut.LoaderName
import PyLean.TextLibs.Ut.LoaderDiscover
import PyLean.TextLibs.Ut.RunnerRun
import PyLean.TextLibs.Ut.MainRun
import PyLean.TextLibs.Ut.Async
import PyLean.TextLibs.Ut.Mock
import PyLean.TextLibs.Ut.Kall
import PyLean.TextLibs.Ut.Setup
import PyLean.TextLibs.Ut.Checks
import PyLean.TextLibs.Ut.Calls
import PyLean.TextLibs.Ut.Awaits
import PyLean.TextLibs.Ut.DictPatch
import PyLean.TextLibs.Ut.Magic
import PyLean.TextLibs.Ut.Threading
import PyLean.TextLibs.Ut.NcAttr
import PyLean.TextLibs.Ut.PatchEnter
import PyLean.TextLibs.Ut.Auto
import PyLean.TextLibs.Ut.AutoMagic
import PyLean.TextLibs.Ut.Open

/-! `ut.` difftest cases, see difftest/textlibs_unittest.py; the calls of the outside are answered from a list as in Pdb/OutDiff.lean. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T ri ro rl rn rb jo jl ji jn)
def names' (k : V) : Names := (namesOf k).getD []
def mem' (a : V) : List V := a.members.getD []
def ropParts (j : Json) (s : String) (args : List V) : Except String (M V) := match s, args with
  | "outcomeInit", _ => do match ← left j with | [a] => return outcomeInitA "self" a | _ => throw s
  | "testPart", [a] => do match ← left j with | [b] => return testPartA "self" a (b.map V.tru) (call "body") | _ => throw s
  | "addSkip", [a, b, c] => return addSkipU a b c
  | "addError", [a, b, c] => return addErrorU a b c
  | "id", [a] => return idU a
  | "enterContext", [a, b] => return enterContext a b
  | "addModuleCleanup", [f, a, k] => return addModuleCleanup f (mem' a) (names' k)
  | "enterModuleContext", [a] => return enterModuleContext a
  | "doModuleCleanups", _ => return total (doModuleCleanups 300)
  | "skip", [a] => return skipU a
  | "decorate", [a, b] => return decorate a b
  | "skipWrapper", [r, a, k] => return skipWrapper r (mem' a) (names' k)
  | "skipIf", [a, b] => return skipIf a b
  | "skipUnless", [a, b] => return skipUnless a b
  | "expectedFailure", [a] => return expectedFailureU a
  | s, _ => throw s
def ropCase (j : Json) (s : String) (args : List V) : Except String (M V) := match s, args with
  | "chainIter", l => return return V.list (chainIter (l.map mem'))
  | "initSubclass", [a, k] => return initSubclass (mem' a) (names' k)
  | "caseInit", [.meth c] => do match ← left j with | [n] => return caseInitUA c n | _ => throw s
  | "addTypeFunc", [.meth c, a, b] => return addTypeFunc c a b
  | "addCleanup", [.meth c, f, a, k] => return addCleanup c f (mem' a) (names' k)
  | "addClassCleanup", [.meth c, f, a, k] => return addClassCleanup c f (mem' a) (names' k)
  | "enterContextU", [a] => return enterContextU a
  | "enterClassContext", [a] => return enterClassContext a
  | "nothing", _ => return nothing0
  | "count", _ => return countTestCases
  | "defaultResult", _ => return defaultTestResult
  | "short", [.meth c] => return shortDescription c
  | "id", [.meth c] => return caseIdU c
  | "str", [.meth c] => return caseStr c
  | "repr", [.meth c] => return caseReprU c
  | "eq", [.meth c, .bool b] => return caseEqU c b
  | "hash", [.meth c] => return caseHashU c
  | "expectedFailureR", [a, b] => return addExpectedFailure a b
  | "unexpectedSuccess", [a] => return addUnexpectedSuccess a
  | "duration", [a, b] => return addDuration a b
  | "callSetUp", _ => return callSetUp
  | "callTearDown", _ => return callTearDown
  | "callCleanup", [f, a, k] => return callCleanup f (mem' a) (names' k)
  | "callTestMethod", [a] => return callTestMethod a
  | "call", [a, k] => return callRun (mem' a) (names' k)
  | "skipTest", [a] => return skipTest a
  | "fail", [.meth c] => do match ← left j with | [m] => return failUA c m | _ => throw s
  | "ftInit", [f] => do match ← left j with | [a, b, d] => return ftInitA f a b d | _ => throw s
  | "ftSetUp", [.meth c] => return ftHook "_setUpFunc" c
  | "ftTearDown", [.meth c] => return ftHook "_tearDownFunc" c
  | "ftRun", [.meth c] => return ftRun c
  | "ftId", [.meth c] => return ftId c
  | "ftEq", [.meth c, .meth d, a] => return ftEq c d a
  | "ftHash", [.meth c] => return ftHash c
  | "ftStr", [.meth c] => return ftStr c
  | "ftRepr", [.meth c] => return ftRepr c
  | "ftShort", [.meth c] => return ftShort c
  | "subInit", [a, b, d] => return subInit a b d
  | "subRun", _ => return subRun
  | "subDescription", [.meth c] => return subDescription c
  | "subId", [.meth c] => return subId c
  | "subShort", [.meth c] => return subShort c
  | "subStr", [.meth c] => return subStr c
  | "subTest", [.meth c, k] => do match ← left j with | [m] => return subTestUA c m (names' k) (call "body") | _ => throw s
  | "run", [.meth c] => do match ← left j with | [r] => return runUA c r | _ => throw s
  | "doCleanups", [.meth c] => return total (loopM (cleanStep c) 300 none)
  | "doClassCleanups", [.meth c] => return total (loopM (classStep c) 300 false)
  | "debug", [.meth c] => return total (loopM (debugStep c) 300 false)
  | s, _ => throw s
def ropRaise (j : Json) (s : String) (args : List V) : Except String (M V) := match s, args with
  | "isSubtype", [b, v] => return isSubtype b v
  | "ctxInit", [a] => return ctxInit a
  | "raiseFailure", [.meth c, a] => return raiseFailure c a
  | "raisesInit", [a, b] => do match ← left j with | [r] => return raisesInitA a b r | _ => throw s
  | "handle", [.meth c, .str n, a, k] => return handle c n (mem' a) (names' k)
  | "enterSelf", _ => return enterSelf
  | "raisesExit", [.meth c, a, b, d] => return raisesExit c a b d
  | "warnsEnter", [.meth c] => return warnsEnter c
  | "warnsExit", [.meth c, a, b, d] => return warnsExit c a b d
  | "notWarnsExit", [.meth c, a, b, d] => return notWarnsExit c a b d
  | "assertRaises", [e, a, k] => return assertRaisesU e (mem' a) (names' k)
  | "assertWarns", [e, a, k] => return assertWarnsU e (mem' a) (names' k)
  | "assertNotWarns", [e, a, k] => return assertNotWarnsU e (mem' a) (names' k)
  | "assertRaisesRegex", [e, r, a, k] => return assertRaisesRegexU e r (mem' a) (names' k)
  | "assertWarnsRegex", [e, r, a, k] => return assertWarnsRegexU e r (mem' a) (names' k)
  | "assertLogs", _ => do match ← left j with | [a, b, d] => return assertLogsU a b d | _ => throw s
  | "assertNoLogs", _ => do match ← left j with | [a, b] => return assertNoLogsU a b | _ => throw s
  | s, _ => throw s
/-- The assert methods with more arguments that may be left out, and those with a diff -/
def ropDiffs (j : Json) (s : String) (args : List V) : Except String (M V) := do
  let l ← left j
  match s, args, l with
  | "assertAlmostEqual", [.meth c, a, b], [p, m, d] => return almostEqual c a b (dflt p .none) (dflt d .none) (dflt m .none)
  | "assertNotAlmostEqual", [.meth c, a, b], [p, m, d] => return notAlmostEqual c a b (dflt p .none) (dflt d .none) (dflt m .none)
  | "assertSequenceEqual", [.meth c, a, b], [m, t] => return sequenceEqual c a b (dflt t .none) (dflt m .none)
  | "truncateMessage", [.meth c, .str a, .str b], [] => return truncateMessage c a b
  | "assertListEqual", [a, b], [m] => return listEqual a b (dflt m .none)
  | "assertTupleEqual", [a, b], [m] => return tupleEqual a b (dflt m .none)
  | "assertSetEqual", [a, b], [m] => return setEqual a b (dflt m .none)
  | "assertDictEqual", [a, b], [m] => return dictEqual a b (dflt m .none)
  | "assertCountEqual", [a, b], [m] => return countEqual a b (dflt m .none)
  | "assertMultiLineEqual", [.meth c, .str a, .str b], [m] => return multiLineEqual c a b (dflt m .none)
  | s, _, _ => throw s
/-- The assert methods; msg is given or left out. -/
def ropAssert (j : Json) (s : String) (args : List V) : Except String (M V) := do
  let msg ← (do match ← left j with | [m] => return dflt m .none | [] => return .none | _ => throw s : Except String V)
  match s, args with
  | "assertFalse", [.meth c, a] => return assertFalseU c a msg
  | "assertTrue", [.meth c, a] => return assertTrueU c a msg
  | "formatMessage", [.meth c, a, b] => return formatMessage c a b
  | "assertIn", [a, b] => return assertInU a b msg
  | "assertNotIn", [a, b] => return assertNotInU a b msg
  | "assertIs", [.bool x, a, b] => return assertIsU x a b msg
  | "assertIsNot", [.bool x, a] => return assertIsNotU x a msg
  | "assertIsNone", [a] => return assertIsNoneU a msg
  | "assertIsNotNone", [a] => return assertIsNotNoneU a msg
  | "assertLess", [a, b] => return assertLessU a b msg
  | "assertLessEqual", [a, b] => return assertLessEqualU a b msg
  | "assertGreater", [a, b] => return assertGreaterU a b msg
  | "assertGreaterEqual", [a, b] => return assertGreaterEqualU a b msg
  | "getEqualityFunc", [.meth c, a, b] => return getEqualityFunc c a b
  | "baseAssertEqual", [.meth c, a, b] => return baseAssertEqual c a b msg
  | "assertEqual", [a, b] => return assertEqualU a b msg
  | "assertNotEqual", [.meth c, a, b] => return assertNotEqualU c a b msg
  | "assertIsInstance", [a, b] => return assertIsInstanceU a b msg
  | "assertNotIsInstance", [a, b] => return assertNotIsInstanceU a b msg
  | "assertIsSubclass", [a, b] => return assertIsSubclassU a b msg
  | "assertNotIsSubclass", [a, b] => return assertNotIsSubclassU a b msg
  | "assertHasAttr", [a, b] => return assertHasAttrU a b msg
  | "assertNotHasAttr", [a, b] => return assertNotHasAttrU a b msg
  | "assertRegex", [.meth c, a, b] => return assertRegexU c a b msg
  | "assertNotRegex", [.meth c, a, b] => return assertNotRegexU c a b msg
  | "tailTypeCheck", [a, b, m] => return tailTypeCheck a b m
  | "assertStartsWith", [a, b] => return assertStartsWithU a b msg
  | "assertNotStartsWith", [a, b] => return assertNotStartsWithU a b msg
  | "assertEndsWith", [a, b] => return assertEndsWithU a b msg
  | "assertNotEndsWith", [a, b] => return assertNotEndsWithU a b msg
  | s, _ => throw s
/-- Lib/unittest/util.py -/
def ropUtil (j : Json) (s : String) (args : List V) : Except String (M V) := match s, args with
  | "shorten", [.str t, .int p, .int q] => return shortenU t p q
  | "commonPrefix", [l] => return commonPrefixU ((mem' l).filterMap fun | .str t => some t | _ => none)
  | "commonShorten", l => return commonShorten l
  | "safeRepr", [a] => do match ← left j with | [o] => return safeReprA a o | _ => throw s
  | "strclass", [a] => return strclassU a
  | "dedupe", [a] => return dedupeU a
  | "sorted", [a, b] => return total (loopM (sortedStep a b) 500 sortedFrom)
  | "unorder", [.str a, .str b] => return total (loopM (unorderStep (toS a) (toS b)) 500 [])
  | "threeWay", [a, b] => return threeWay a b
  | "countAll", [a, b] => return countAll a b
  | "countHash", [a, b] => return countHash a b
  | s, _ => throw s
/-- The smaller files of Lib/unittest, see difftest/textlibs_unittest_rest.py -/
def ropRest (j : Json) (s : String) (args : List V) : Except String (M V) := match s, args with
  | "handlerInit", _ => return handlerInit
  | "flush", _ => return nothing0
  | "emit", [.str c, r] => return emit c r
  | "logsInit", [a, b, d, e] => do match ← left j with | [f] => return logsInitA a b d e f | _ => throw s
  | "logsEnter", [.str c] => return logsEnter c
  | "logsExit", [.str c, e, _, _] => return logsExit c e
  | "failfast", [m] => return failfastU m
  | "failfastInner", [m, a, k] => return innerRun m (mem' a) (names' k)
  | "resultInit", _ => do match ← left j with | [a, b, d] => return resultInit (a, b, d) | _ => throw s
  | "resultConst", _ => return nothing0
  | "startTest", [.str c, a] => return startTest c a
  | "setupStdout", [.str c] => return setupStdout c
  | "stopTest", [_, a] => return stopTest a
  | "restoreStdout", [.str c] => return restoreStdout c
  | "addError", [.str c, a, b] => return addErrorR c a b
  | "addFailure", [.str c, a, b] => return addFailureR c a b
  | "addSubTest", [.str c, a, b, d] => return addSubTestR c a b d
  | "addSkip", [.str c, a, b] => return addSkipR c a b
  | "addExpectedFailure", [.str c, a, b] => return addExpectedR c a b
  | "addUnexpectedSuccess", [.str c, a] => return addUnexpectedR c a
  | "addDuration", [_, a, b] => return addDurationR a b
  | "stop", _ => return stopU
  | "wasSuccessful", [.str c] => return wasSuccessful c
  | "resultRepr", [.str c] => return resultRepr c
  | "excInfo", [.str c, a, b] => return excInfoToString c a b
  | "cleanTracebacks", [_, a, b, d, e] => return total (loopM (tbStep e) 999 (tbFrom a b d))
  | "isRelevant", [_, a] => return isRelevant a
  | "removeFrames", [_, a] => return total (loopM cutStep 999 (.none, a))
  | "interruptInit", [a] => return interruptInit a
  | "ignoring", [a, b] => return ignoringRun a b
  | "interruptCall", [.str c, a, b] => return interruptCall c a b
  | "registerResult", [a] => return registerResult a
  | "removeResult", [a] => return removeResult a
  | "installHandler", _ => return installHandler
  | "removeHandler", _ => do match ← left j with | [f] => return removeHandlerA f | _ => throw s
  | "withoutHandler", [m, a, k] => return withoutRun m (mem' a) (names' k)
  | s, _ => throw s
def textOf : V → T | .str t => t | _ => []
def ropSuite (j : Json) (s : String) (args : List V) : Except String (M V) := match s, args with
  | "callIfExists", [p, .str a] => return callIfExists p a
  | "isNotSuite", [t] => return isNotSuite t
  | "baseInit", _ => do match ← left j with | [t] => return baseInit t | _ => throw s
  | "baseRepr", [.str c] => return baseRepr c
  | "baseEq", [.str c, o] => return baseEq c o
  | "baseIter", [.str c] => return baseIter c
  | "countTests", [.str c] => return countTests c
  | "addTest", [.str c, t] => return addTestS c t
  | "addTests", [_, t] => return total (loopM (addTestsStep t) 999 .start)
  | "baseRun", [_, r] => return baseRun r
  | "removeTest", [.str c, .int i] => return removeTest c i
  | "baseCall", [_, a, k] => return baseCall (mem' a) (names' k)
  | "baseDebug", _ => return baseDebug
  | "suiteRun", [r] => do match ← left j with | [d] => return suiteRun r d | _ => throw s
  | "suiteDebug", _ => return suiteDebug
  | "classSetUp", [_, t, r] => return handleClassSetUp t r
  | "previousModule", [_, r] => return previousModule r
  | "moduleFixture", [_, t, r] => return handleModuleFixture t r
  | "createLevel", [r, e, m, p] => do match ← left j with | [i] => return createLevel r e m p i | _ => throw s
  | "addLevel", [r, .cons m (.cons (.str t) .nil), n] => do match ← left j with | [i] => return addLevel r ⟨(mem' m).map textOf, t⟩ n i | _ => throw s
  | "moduleTearDown", [_, r] => return handleModuleTearDown r
  | "tearDownPrevious", [_, t, r] => return tearDownPrevious t r
  | "holderInit", [d] => return holderInit d
  | "holderId", [.str c] => return holderId c
  | "holderNone", _ => return nothing0
  | "holderZero", _ => return (return .int 0)
  | "holderRepr", [.str c] => return holderRepr c
  | "holderStr", _ => return holderStr
  | "holderCall", [_, r] => return holderCall r
  | s, _ => throw s
def ropLoader (j : Json) (s : String) (args : List V) : Except String (M V) := match s, args with
  | "failedInit", [m, e] => return failedInit m e
  | "failedAttr", [n] => return failedAttr n
  | "testFailure", _ => return testFailure
  | "mkImport", [n, c, e] => return paired (mkImport n c e)
  | "mkLoad", [n, x, c, e] => return paired (mkLoad n x c e)
  | "mkTest", [m, e, c, t] => return paired (mkTest m e c t)
  | "mkSkipped", [m, e, c] => return mkSkipped m e c
  | "splitExt", [p] => return splitExt p
  | "directoryOf", [n] => return directoryOf n
  | "nameOfPath", [p] => return nameOfPath p
  | "moduleFrom", [n] => return moduleFrom n
  | "matchPath", [a, b, c] => return matchPath a b c
  | "findPath", [.str c, f, p] => do match ← left j with | [n] => return findPath c f p n | _ => throw s
  | "findTests", [.str c, f, p] => do match ← left j with | [n] => return findTests c f p n | _ => throw s
  | "discover", [a] => do match ← left j with | [p, t] => return discover a p t | _ => throw s
  | "validName", [.str t] => return (return .bool (validName t))
  | "loaderInit", _ => return loaderInit
  | "fromTestCase", [c] => return fromTestCase c
  | "fromModule", [.str c, m] => do match ← left j with | [p] => return fromModule c m p | _ => throw s
  | "testNames", [c] => return testNames c
  | "fromName", [.str c, n] => do match ← left j with | [m] => return fromName c n m | _ => throw s
  | "fromNames", [n] => do match ← left j with | [m] => return total (loopM (fromNames n m) 999 (.start, [])) | _ => throw s
  | s, _ => throw s
def ropRunner (j : Json) (s : String) (args : List V) : Except String (M V) := match s, args with
  | "writelnInit", [a] => return writelnInit a
  | "writelnAttr", [a] => return writelnAttr a
  | "writeln", _ => do match ← left j with | [a] => return writelnA a | _ => throw s
  | "textInit", [a, b, d] => do match ← left j with | [e] => return textInitA ((a, b, d), e) | _ => throw s
  | "getDescription", [.str c, a] => return getDescription c a
  | "startTestT", [.str c, a] => return startTestT c a
  | "writeStatus", [.str c, a, b] => return writeStatus c a b
  | "addSubTestT", [.str c, a, b, d] => return addSubTestT c a b d
  | "addSuccessT", [.str c, a] => return addSuccessT c a
  | "addErrorT", [.str c, a, b] => return addErrorT c a b
  | "addFailureT", [.str c, a, b] => return addFailureT c a b
  | "addSkipT", [.str c, a, b] => return addSkipT c a b
  | "addExpectedT", [.str c, a, b] => return addExpectedT c a b
  | "addUnexpectedT", [.str c, a] => return addUnexpectedT c a
  | "printErrorsT", [.str c] => return total (loopM (printErrorsT c) 999 (.start, .none))
  | "printErrorList", [.str c, a, b] => return total (loopM (printErrorList c a b) 999 (.start, .none))
  | "runnerInit", _ => do match ← left j with | [a1, a2, a3, a4, a5, a6, a7, a8, a9] => return textRunner ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ | _ => throw s
  | "makeResult", [.str c] => return makeResult c
  | "printDurations", [.str c, a] => return printDurations c a
  | "durKey", [a] => return durKey a
  | "run", [.str c, a] => return runT c a
  | s, _ => throw s
/-- A set of texts in the order that the test gives it -/
def setOf (l : List T) : V := V.list (cls "set" :: (sortNames l).map .str)
def ropMain (j : Json) (s : String) (args : List V) : Except String (M V) := match s, args with
  | "convertName", [a] => return convertName a
  | "convertNames", [a] => return total (loopM (namesStep a) 999 (.start, []))
  | "selectPattern", [a] => return selectPattern a
  | "parentParser", [_] => return parentParser
  | "mainParser", [_, a] => return mainParser a
  | "discoveryParser", [_, a] => return discoveryParser a
  | "initParsers", [_] => return initParsers
  | "printHelp", [.str c, a, k] => return printHelp c (a.members.getD [], names' k)
  | "parseArgs", [.str c, a] => return parseArgsU c a
  | "doDiscovery", [_, a] => do match ← left j with | [b] => return doDiscovery (a, b) | _ => throw s
  | "createTests", [.str c] => do match ← left j with | [a, b] => return createTests (c, a, b) | _ => throw s
  | "runTests", [.str c] => return runTests c
  | "prog", _ => do match ← left j with | [a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3, b4] => return prog ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3, b4⟩ | _ => throw s
  | "packageDir", [a] => return (return setOf (packageDir ((a.members.getD []).filterMap fun v => match v with | .str t => some t | _ => none)))
  | "packageAttr", [a] => return packageAttr a
  | s, _ => throw s
def ropAsync (j : Json) (s : String) (args : List V) : Except String (M V) := match s, args with
  | "asyncInit", _ => do match ← left j with | [a] => return asyncInit a | _ => throw s
  | "asyncSetUp", _ => return asyncHook
  | "asyncTearDown", _ => return asyncHook
  | "addAsyncCleanup", [_, f, a, k] => return addAsyncCleanup f (a.members.getD []) (names' k)
  | "enterAsync", [_, a] => return enterAsync a
  | "callSetUp", [.str c] => return asyncCallSetUp c
  | "callTearDown", [.str c] => return asyncCallTearDown c
  | "callCleanup", [_, f, a, k] => return asyncCallCleanup f (a.members.getD []) (names' k)
  | "callTest", [_, a] => return asyncCallTest a
  | "callAsync", [.str c, f, a, k] => return callAsync (c, f, a.members.getD [], names' k)
  | "callMaybe", [.str c, f, a, k] => return callMaybe (c, f, a.members.getD [], names' k)
  | "setupRunner", [.str c] => return setupRunner c
  | "tearRunner", [.str c] => return tearRunner c
  | "asyncRun", _ => do match ← left j with | [a] => return asyncRun a | _ => throw s
  | "asyncDebug", _ => return asyncDebug
  | "del", [.str c] => return asyncDel c
  | s, _ => throw s
/-- NonCallableMock, see Ut/Nc.lean and Ut/NcAttr.lean -/
def ncArgs (j : Json) (k : V) : Except String NcArgs := do
  match ← left j with | [a, b, c, d, e, f, g, h, i, l, m] => return ⟨a, b, c, d, e, f, g, h, i, l, m, names' k⟩ | _ => throw "NcArgs"
def patchOpts (j : Json) (k : V) : Except String PatchOpts := do
  match ← left j with | [a, b, c, d, e, f, g] => return ⟨a, b, c, d, e, f, g, names' k⟩ | _ => throw "PatchOpts"
def texts' (l : V) : List T := (l.members.getD []).filterMap fun | .str t => some t | _ => none
def ropOpen (j : Json) (s : String) (args : List V) : Except String (M V) := match s, args with
  | "toStream", [d] => return toStream d
  | "mockOpen", [] => do match ← left j with | [a, b] => return mockOpen a b | _ => throw s
  | "readlinesSide", [h, t, a, k] => return readSide "readlines" h t (a.members.getD []) (names' k)
  | "readSide", [h, t, a, k] => return readSide "read" h t (a.members.getD []) (names' k)
  | "nextSide", [h, t] => return nextSide h t
  | "exitSide", [h, a, b, c] => return exitSide h a b c
  | "resetData", [h, t, d, a, k] => return resetData h t d (a.members.getD []) (names' k)
  | "iterSteps", [.int n, h, t] => return genRun (iterStep h t) n.toNat .start []
  | "lineSteps", [.int n, h, t, a, k] => return genRun (lineStep h t (a.members.getD []) (names' k)) n.toNat .start []
  | "seal", [o] => return sealU o
  | s, _ => throw s
def ropAuto (j : Json) (s : String) (args : List V) : Except String (M V) := match s, args with
  | "theMagics", [a, b, o] => return theMagics (texts' a) (texts' b) o
  | "stateInit", [o, sp] => do match ← left j with | [a, b, c, d, e] => return stateInit o ⟨sp, a, b, c, d, e⟩ | _ => throw s
  | "getterRun", [g] => return getterRun g
  | "mustSkip", [a, .str b, c] => return mustSkip a b c
  | "createAuto", [sp, k] => do match ← left j with | [a, b, c, d, e] => return createAuto ⟨sp, a, b, c, d, e, names' k⟩ | _ => throw s
  | s, args => ropOpen j s args
/-- The kinds of the objects: [number, name of the type, what is in it or null] -/
def kindsOf (j : Json) : Except String Kinds := do
  let l ← rl (fun j => do return (← Dom.rn (← Dom.ix j 0), ← rt (← Dom.ix j 1), ← ro (fun j => do rv (← Dom.ix j 0)) (← Dom.ix j 2), ← rt (← Dom.ix j 3), ← ro (fun j => do rt (← Dom.ix j 0)) (← Dom.ix j 4), ← ro rx (← Dom.ix j 5))) (← field j "kinds")
  let at_ := fun n => l.find? fun x => x.1 == n
  let named := fun (o : Nat → Option T) (module : T) (v : V) => match v with
    | .obj n => (o n).getD (cs "?")
    | .meth m => if m = cs "DEFAULT" then module ++ cs "_SentinelObject" else cs "type"
    | _ => cs "?"
  return { name := named (fun n => (at_ n).map fun x => x.2.1) [], base := fun n => (at_ n).bind fun x => x.2.2.1, full := named (fun n => (at_ n).map fun x => x.2.2.2.1) (cs "unittest.mock."), buf := fun n => (at_ n).bind fun x => x.2.2.2.2.1, noHash := fun n => (at_ n).bind fun x => x.2.2.2.2.2 }
/-- The lengths of the log at which `__exit__` raised the exception of the body once more, or a RuntimeError from it -/
def backOf (j : Json) : Except String (S → Bool) := do let l ← rl Dom.rn (← field j "back"); return fun s => l.contains s.log.length
def ropPatch (j : Json) (s : String) (args : List V) : Except String (M V) := match s, args with
  | "paInit", [o, g, a, n, sp, c, ss, au, nc, k] => do match ← left j with | [u] => return paInit o ⟨g, a, n, sp, c, ss, au, nc, k⟩ u | _ => throw s
  | "paCopy", [o] => return paCopy o
  | "paCall", [o, f] => return pdCall o f
  | "paClass", [o, c, p] => return paClass (← kindsOf j) o c p
  | "paDecorate", [o, f] => return paDecorate "_patch.decorate_callable.<locals>.patched" o f
  | "paDecorateA", [o, f] => return paDecorate "_patch.decorate_async_callable.<locals>.patched" o f
  | "paInner", [p, f, a, k] => return paInner (← backOf j) p f (a.members.getD []) (names' k)
  | "paInnerA", [p, f, a, k] => return paInnerA (← backOf j) p f (a.members.getD []) (names' k)
  | "getOriginal", [o, b] => return getOriginal (← kindsOf j) o b
  | "peEnter", [o] => return peEnter o
  | "peExit", [o, a] => return peExit (← kindsOf j) o (a.members.getD [])
  | "paStart", [o] => return paStart o
  | "paStop", [o] => return paStop o
  | "getTarget", [t] => return getTarget t
  | "patchObject", [t, a, k] => return patchObject t a (← patchOpts j k)
  | "patchU", [t, k] => return patchU t (← patchOpts j k)
  | "patchMultiple", [t, k] => return patchMultiple t (← patchOpts j k)
  | s, args => ropAuto j s args
def ropNc (j : Json) (s : String) (args : List V) : Except String (M V) := match s, args with
  | "ncNew", [c, k] => return ncNew c (← ncArgs j k)
  | "ncInit", [o, k] => return ncInit o (← ncArgs j k)
  | "specIn", [o, a, b] => do match ← left j with | [i, e] => return addSpecIn o a b i e | _ => throw s
  | "extendSpec", [o, a] => return extendSpec o a
  | "resetMock", [o] => do match ← left j with | [a, b, c] => return total fun w s => loopM (resetStep o a b c) 1000 (.start, .none) w s | _ => throw s
  | "configure", [o, k] => return configure o (names' k)
  | "getAttr", [o, .str n] => return getAttrU o n
  | "mockName", [o] => do let k ← kindsOf j; return total fun w s => loopM (climbStep k o) 1000 none w s
  | "mockRepr", [o] => return mockRepr o
  | "mockDir", [o, f] => return mockDir o f
  | "setAttr", [o, .str n, v] => return setAttrU o n v
  | "magicRun", [o, v, a, k] => return magicRun o v (a.members.getD []) (names' k)
  | "delAttr", [o, .str n] => return delAttrU o n
  | "childMock", [o, k] => return childMock o (names' k)
  | s, args => ropPatch j s args
def ropMock (j : Json) (s : String) (args : List V) : Except String (M V) := match s, args with
  | "sentObjInit", [a] => return sentObjInit a
  | "sentRepr", [.str c] | "sentReduce", [.str c] => return sentObjText c
  | "sentInit", _ => return sentInit
  | "sentGet", [a] => return sentGet a
  | "sentModule", _ => return sentModule
  | "isAsyncObj", [a] => return isAsyncObj a
  | "isAsyncFunc", [a] => return isAsyncFunc a
  | "isInstMock", [a] => return isInstMock a
  | "isExc", [a] => return isExc a
  | "extractMock", [a] => return extractMock a
  | "callable", [a] => return callableU a
  | "isList", [a] => return isListU a
  | "instCallable", [a] => return instCallable a
  | "isMagic", [a] => return isMagic a
  | "getSig", [a, b, c] => return getSig (a, b, c)
  | "copyDetails", [a, b] => return copyDetails a b
  | "checkSig", [a, b, c] => do match ← left j with | [d] => return checkSig (a, b, c, d) | _ => throw s
  | "setSig", [a, b] => do match ← left j with | [d] => return setSig (a, b, d) | _ => throw s
  | "mockSig", [o, a, k] => return mockSig o a k
  | "failText", [o, a, k] => do match ← left j with | [n] => return failText o a k n | _ => throw s
  | "sigNamed", [o, n] => return sigNamed o n
  | "matcher", [o, k] => return matcher o k
  | "notCalled", [o] => return notCalled o
  | "calledOne", [o] => return calledOne o
  | "calledOnce", [o] => return calledOnce o
  | "onceWith", [o, a, k] => return onceWith o (a.members.getD []) (names' k)
  | "calledWith", [o, a, k] => return calledWith o (a.members.getD []) (names' k)
  | "anyCalled", [o, a, k] => return anyCalled o (a.members.getD []) (names' k)
  | "hasCalls", [o, l] => do match ← left j with | [g] => return hasCalls o l g | _ => throw s
  | "anyHas", [l, i] => return anyHas i (l.members.getD [])
  | "amInit", [o, a, k, g] => return amInit o (a.members.getD []) (names' k) g
  | "execCoro", [o, a, k] => return execCoro o (a.members.getD []) (names' k)
  | "awaitedOne", [o] => return awaitedOne o
  | "awaitedOnce", [o] => return awaitedOnce o
  | "notAwaited", [o] => return notAwaited o
  | "awaitedOnceWith", [o, a, k] => return awaitedOnceWith o (a.members.getD []) (names' k)
  | "awaitedWith", [o, a, k] => return awaitedWith o (a.members.getD []) (names' k)
  | "anyAwaited", [o, a, k] => return anyAwaited o (a.members.getD []) (names' k)
  | "hasAwaits", [o, l] => do match ← left j with | [g] => return hasAwaits o l g | _ => throw s
  | "resetAwaits", [o, a, k] => return resetAwaits o (a.members.getD []) (names' k)
  | "pdInit", [o, d, k] => do match ← left j with | [a, b] => return pdInit o ⟨d, a, b, names' k⟩ | _ => throw s
  | "pdCall", [o, f] => return pdCall o f
  | "pdDecorate", [o, f] => return pdDecorate "_patch_dict.decorate_callable.<locals>._inner" o f
  | "pdDecorateA", [o, f] => return pdDecorate "_patch_dict.decorate_async_callable.<locals>._inner" o f
  | "pdInner", [o, f, a, k] => return pdInner o f (a.members.getD []) (names' k)
  | "pdInnerA", [o, f, a, k] => return pdInnerA o f (a.members.getD []) (names' k)
  | "pdClass", [o, c, p] => return pdClass (← kindsOf j) o c p
  | "pdEnter", [o] => return pdEnter o
  | "pdPatch", [o] => return pdPatch o
  | "pdUnpatch", [o] => return pdUnpatch o
  | "pdExit", [o, a] => return pdExit o (a.members.getD [])
  | "pdStart", [o, a] => return pdStart o a
  | "pdStop", [o, a] => return pdStop o a
  | "clearDict", [d] => return clearDict d
  | "stopAll", [a] => return total fun w s => loopM (stopStep a) 1000 none w s
  | "getMethod", [n, f] => return getMethod n f
  | "theMethod", [f, o, a, k] => return theMethod f o (a.members.getD []) (names' k)
  | "getSide", [.str n, o] => return getSide (String.ofList (n.map Char.ofNat)) (if n = cs "_get_async_iter" then "__aiter__" else "__" ++ String.ofList ((n.drop 5).map Char.ofNat) ++ "__") o
  | "eqInner", [o, a] => return eqInner o a
  | "neInner", [o, a] => return neInner o a
  | "iterInner", [o] => return iterInner o
  | "aiterInner", [o] => return aiterInner o
  | "setMagics", [m, f, n] => return setMagics m f n
  | "mxInit", [o, a, k] => return mxInit o (a.members.getD []) (names' k)
  | "mxSpec", [o, a] => do match ← left j with | [b] => return mxSpec o a b | _ => throw s
  | "mxReset", [o, a, k] => do match ← left j with | [r] => return mxReset o (a.members.getD []) r (names' k) | _ => throw s
  | "pxInit", [o, a, b] => return pxInit o a b
  | "pxMake", [o] => return pxMake o
  | "pxGet", [o, a] => do match ← left j with | [t] => return pxGet o a t | _ => throw s
  | "prChild", [o, k] => return prChild o (names' k)
  | "prGet", [o, a] => do match ← left j with | [t] => return prGet o a t | _ => throw s
  | "prSet", [o, a, b] => return prSet o a b
  | "aiInit", [o, i] => return aiInit o i
  | "aiNext", [o] => return aiNext o
  | "thChild", [o, k] => return thChild o (names' k)
  | "thInit", [o, a, k] => do match ← left j with | [t] => return thInit o (a.members.getD []) t (names' k) | _ => throw s
  | "thReset", [o, a, k] => return thReset o (a.members.getD []) (names' k)
  | "getEvent", [o, a, k] => return getEvent o a k
  | "thCall", [o, a, k] => return thCall o (a.members.getD []) (names' k)
  | "thInc", [o, a, k] => return thInc o (a.members.getD []) (names' k)
  | "waitCalled", [o] => do match ← left j with | [t] => return waitCalled o t | _ => throw s
  | "waitAny", [o, a, k] => return waitAny o (a.members.getD []) (names' k)
  | "passBody", [o, a, k] => return passBody (o, a.members.getD [], names' k)
  | "miInit", [a] => return miInit a
  | "miNext", [.str c] => return miNext c
  | "callMock", [o, a, k] => return callMock o (a.members.getD []) (names' k)
  | "mockCall", [o, a, k] => return mockCall o (a.members.getD []) (names' k)
  | "execCall", [o, a, k] => return execCall o (a.members.getD []) (names' k)
  | "incCall", [o, a, k] => return total fun w s => loopM (incStep o (a.members.getD []) (names' k)) 1000 none w s
  | "mixInit", [o, k] => do match ← left j with | [a, b, c, d, e, f, g, h, m, n] => return mixInit o ⟨a, b, c, d, e, f, g, h, m, n, names' k⟩ | _ => throw s
  | "tryIter", [a] => return tryIter a
  | "setParent", [p, v, n, m] => return total fun w s => loopM (parentStep p v n m) 1000 none w s
  | "getReturn", [o] => return getReturn o
  | "setReturn", [o, v] => return setReturn o v
  | "getEffect", [o] => return getEffect o
  | "setEffect", [o, v] => return setEffect o v
  | "mockClass", [o] => return mockClass o
  | "attachMock", [o, m, a] => return attachMock o m a
  | "addSpec", [o, a] => do match ← left j with | [b] => return addSpec o a b | _ => throw s
  | "typos", [k] => return typos (names' k) ["autospect", "auto_spec", "set_spec"]
  | "formatSig", [a, b, k] => return formatSig a b k
  | "setupFunc", [a, b, c] => return setupFunc a b c
  | "passOn", [.str n, m, a, k] => return passOn (String.ofList (n.map Char.ofNat)) m (a.members.getD []) (names' k)
  | "resetFunc", [f, m] => return resetFunc f m
  | "setupAsync", [m] => return setupAsync m
  | "asyncWrapper", [m, .str n, a, k] => return asyncWrapper m n (a.members.getD []) (names' k)
  | "setAsyncSig", [a, b] => do match ← left j with | [i, c] => return setAsyncSig (a, b, i, c) | _ => throw s
  | "delegating", [n] => return delegating n
  | "propGet", [.str n, .str t, o] => do match ← left j with | [a, b] => return propGet n t o (a.bind textO) (b.bind textO) | _ => throw s
  | "propSet", [.str n, .str t, o, v] => do match ← left j with | [a, b] => return propSet n t o v (a.bind textO) (b.bind textO) | _ => throw s
  | "kallNew", _ => do match ← left j with | [v, n, p, t, k] => return kallNew ⟨cls "_Call", v, n, p, t, k⟩ | _ => throw s
  | "kallInit", _ => do match ← left j with | [v, n, p, t, k] => return kallInit ⟨v, n, p, t, k⟩ | _ => throw s
  | "kallEq", [l, o, q] => return kallEq (l.members.getD [], o, q)
  | "kallCall", [a, k] => return kallCall (a.members.getD []) (names' k)
  | "kallAttr", [a] => return kallAttr a
  | "kallGet", [.str a] => return kallGet a
  | "kallArgs", [l] => return kallArgs (l.members.getD [])
  | "argsOf", _ => return argsOf
  | "kwargsOf", _ => return kwargsOf
  | "kallText", [l] => return kallText (l.members.getD [])
  | "callList", [a] => return total fun w s => loopM listStep 1000 (a, []) w s
  | "listHas", [l, v] => return listHas (l.members.getD [], v)
  | "listText", [l] => return listText (l.members.getD [])
  | "callsRepr", [a] => return callsRepr a
  | "any", [.str n, a] => return (if n = cs "__eq__" then anyEq a else if n = cs "__ne__" then anyNe a else anyText)
  | "checksigA", [d, g, a, k] => return checksigSelf d g (a.members.getD []) (names' k)
  | "checksigB", [g, a, k] => return checksig g (a.members.getD []) (names' k)
  | s, args => ropNc j s args
def run (_ : String) (j : Json) : Except String Json := do
  let attrs ← rl rat (← field j "attrs")
  let script ← rl rans (← field j "script")
  let name ← (← field j "op").getStr?
  let args ← rl rv (← field j "args")
  let op ← (if name.startsWith "k." then ropMock j (name.drop 2).toString args else if name.startsWith "y." then ropAsync j (name.drop 2).toString args else if name.startsWith "m." then ropMain j (name.drop 2).toString args else if name.startsWith "n." then ropRunner j (name.drop 2).toString args else if name.startsWith "l." then ropLoader j (name.drop 2).toString args else if name.startsWith "s." then ropSuite j (name.drop 2).toString args else if name.startsWith "w." then ropRest j (name.drop 2).toString args else if name.startsWith "u." then ropUtil j (name.drop 2).toString args else if name.startsWith "c." then ropCase j (name.drop 2).toString args else if name.startsWith "d." then ropDiffs j (name.drop 2).toString args else if name.startsWith "a." then ropAssert j (name.drop 2).toString args else if name.startsWith "r." then ropRaise j (name.drop 2).toString args else ropParts j name args)
  let (r, s) := op (world script.toArray []) { attrs := fun n => attrs.lookup n }
  let names ← rl rt (← field j "names")
  return Json.mkObj [("ok", jl [match r with | .ok v => jl [toJson "ok", jv v] | .error e => jx e, jl (s.log.map jcall), jl (names.map fun n => jo (fun v => jl [jv v]) (s.attrs n))])]
end PyLean.TextLibs.Pdb.Out.Dt.Ut
