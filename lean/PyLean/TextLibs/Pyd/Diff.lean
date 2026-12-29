import PyLean.TextLibs.Dt.Diff
import PyLean.TextLibs.Pyd.Find
import PyLean.TextLibs.Pyd.TextClass
import PyLean.TextLibs.Pyd.Cli

/-! `pyd.` difftest cases, see difftest/textlibs_pydoc.py; the calls of the outside are answered from a list as in Pdb/OutDiff.lean. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T ri ro rl rn rb jo jl ji jn)
def rop (j : Json) (s : String) (args : List V) : Except String (M V) := match s, args with
  | "pathDirs", _ => return pathDirs
  | "docOf", [o] => return docOf o
  | "getDoc", [o] => return getDoc o
  | "splitDoc", [t] => return splitDoc t
  | "argSpec", [o] => return argSpec o
  | "className", [o, m] => return className o m
  | "parentName", [o, m] => return parentName o m
  | "replace", t :: l => return replaceM t l
  | "cram", [t, n] => return cram t n
  | "stripId", [t] => return stripId t
  | "isData", [o] => return isData o
  | "isBound", [o] => return isBound o
  | "allMethods", [o] => return allMethods o
  | "splitList", [l, p] => return splitList l p
  | "visible", [n] => do match ← left j with | [a, b] => return visibleNameA n a b | _ => throw s
  | "classify", [o] => return classify o
  | "sortAttrs", [a, o] => return sortAttrs a o
  | "isPackage", [p] => return isPackage p
  | "sourceSynopsis", [f] => return sourceSynopsis f
  | "synopsis", [f] => do match ← left j with | [c] => return synopsisA f c | _ => throw s
  | "importErr", [f, i] => return importErr f i
  | "importErrStr", _ => return importErrStr
  | "importFile", [p] => return importFile p
  | "safeImport", [.str p] => do match ← left j with | [f, c] => return safeImportA p f c | _ => throw s
  | "describe", [o] => return describe o
  | "locate", [p] => do match ← left j with | [f] => return locateA p f | _ => throw s
  | "resolve", [t] => do match ← left j with | [f] => return resolveA t f | _ => throw s
  | "htmlReprInit", _ => return htmlReprInit
  | "escape", [t] => return escape t
  | "htmlRepr", [x] => return htmlRepr x
  | "repr1", [x, l] => return repr1 x l
  | "reprString", [x] => return reprString x
  | "reprInstance", [x] => return reprInstance x
  | "page", [t, c] => return page t c
  | "heading", [t] => do match ← left j with | [e] => return headingA t e | _ => throw s
  | "section", [t, c, q] => do match ← left j with | [a, b, d, e] => return sectionA t c q ⟨a, b, d, e⟩ | _ => throw s
  | "bigSection", t :: l => return bigSection t l
  | "preformat", [t] => return preformat t
  | "multicolumn", [l, f] => return multicolumn l f
  | "grey", [t] => return grey t
  | "nameLink", .str n :: l => return nameLink n l
  | "classLink", [o, m] => return classLink o m
  | "parentLink", [o, m] => return parentLink o m
  | "moduleLink", [o] => return moduleLink o
  | "modPkgLink", [i] => return modPkgLink i
  | "fileLink", [u, p] => return fileLink u p
  | "markup", [t] => do match ← left j with | [a, b, c, d] => return markupA t a b c d | _ => throw s
  | "formatTree", [t, m] => do match ← left j with | [p] => return formatTreeA t m p | _ => throw s
  | "formatValue", [o] => return formatValue o
  | "docData", o :: l => do match ← left j with | [n, m, c] => return docDataA o n m c l | _ => throw s
  | "docOther", o :: l => do match ← left j with | [n, m] => return docOtherA o n m l | _ => throw s
  | "docRoutine", [o] => do match ← left j with | [a, b, c, d, e, f, g] => return docRoutineA o ⟨a, b, c, d, e, f, g⟩ | _ => throw s
  | "docModule", o :: l => do match ← left j with | [n, m] => return docModuleA o n m l | _ => throw s
  | "moduleItem", [t] => return moduleItem t
  | "docClass", o :: l => do match ← left j with | [a, b, c, d] => return docClassA o ⟨a, b, c, d⟩ l | _ => throw s
  | "index", [d] => do match ← left j with | [a] => return indexA d a | _ => throw s
  | "textReprInit", _ => return textReprInit
  | "textRepr1", [x, l] => return textRepr1 x l
  | "textReprString", [x] => return textReprString x
  | "textReprInstance", [x] => return textReprInstance x
  | "bold", [t] => return bold t
  | "plainBold", [t] => return plainBold t
  | "indent", [t] => do match ← left j with | [p] => return indentA t p | _ => throw s
  | "textSection", [t, c] => return textSection t c
  | "textTree", [t, m] => do match ← left j with | [a, b] => return textTreeA t m a b | _ => throw s
  | "textValue", [o] => return textValue o
  | "textData", o :: l => do match ← left j with | [n, m, c] => return textDataA o n m c l | _ => throw s
  | "textOther", o :: l => do match ← left j with | [a, b, c, d, e] => return textOtherA o ⟨a, b, c, d, e⟩ l | _ => throw s
  | "textRoutine", [o] => do match ← left j with | [a, b, c, d] => return textRoutineA o ⟨a, b, c, d⟩ | _ => throw s
  | "textModule", o :: l => do match ← left j with | [n, m] => return textModuleA o n m l | _ => throw s
  | "textClass", o :: l => do match ← left j with | [n, m] => return textClassA o n m l | _ => throw s
  | "document", o :: l => do match ← left j with | [n] => return documentA o n l | _ => throw s
  | "fail", o :: l => do match ← left j with | [n] => return failA o n l | _ => throw s
  | "getDocLoc", [o] => do match ← left j with | [b] => return getDocLocA o b | _ => throw s
  | "getVersion", [o] => return getVersion o
  | "introDoc", [] => return introDoc
  | "helperInit", [] => do match ← left j with | [a, b] => return helperInitA a b | _ => throw s
  | "helperInput", [] => return helperInput
  | "helperOutput", [] => return helperOutput
  | "helperRepr", [] => return helperRepr
  | "helperCall", [] => do match ← left j with | [a] => return helperCallA a | _ => throw s
  | "interact", [] => return interact 60
  | "getLine", [t] => return getLine t
  | "helperIntro", [] => return helperIntro
  | "helperHelp", [t] => do match ← left j with | [a] => return helperHelpA t a | _ => throw s
  | "helperList", [t] => do match ← left j with | [a, b] => return helperListA t (a.bind numOf) (b.bind numOf) | _ => throw s
  | "listKeywords", [] => return listKeywords
  | "listSymbols", [] => return listSymbols
  | "listTopics", [] => return listTopics
  | "showTopic", [t] => do match ← left j with | [a] => return showTopicA t a | _ => throw s
  | "getTopic", [t] => do match ← left j with | [a] => return getTopicA t a | _ => throw s
  | "showSymbol", [t] => return showSymbol t
  | "listModules", [] => do match ← left j with | [a] => return listModulesA a | _ => throw s
  | "scanRun", [c] => do match ← left j with | [a, b, d] => return scanRunA c a b d | _ => throw s
  | "apropos", [k] => return apropos k
  | "doGet", [] => return doGet
  | "logMessage", l => return logMessage l
  | "serverInit", [a, b, c] => return serverInit a b c
  | "serveUntil", [] => return serveUntil 60
  | "activate", [] => return activate
  | "threadRun", [] => return threadRun
  | "ready", [v] => return ready v
  | "stop", [] => return stop
  | "startServer", [a, b, c] => return startServer a b c 60
  | "browse", [] => do match ← left j with | [a, b, c] => return browseA a b c 60 | _ => throw s
  | "isPath", [x] => return isPath x
  | "revisedPath", [l, a] => return revisedPath l a
  | "adjustPath", [] => return adjustPath
  | "cli", [] => return cli
  | "urlHandler", [u] => do match ← left j with | [a] => return urlHandlerA u a | _ => throw s
  | "pager", [t] => do match ← left j with | [x] => return pagerA t x | _ => throw s
  | "renderDoc", [t] => do match ← left j with | [a, b, c] => return renderDocA t a b c | _ => throw s
  | "doc", [t] => do match ← left j with | [a, b, c, d] => return docA t a b c d | _ => throw s
  | "writeDoc", [t] => do match ← left j with | [a] => return writeDocA t a | _ => throw s
  | "writeDocs", [t] => do match ← left j with | [a, b] => return writeDocsA t a b | _ => throw s
  | "isStdlib", [o] => do match ← left j with | [b] => return isStdlibA o b | _ => throw s
  | s, _ => throw s
def run (_ : String) (j : Json) : Except String Json := do
  let attrs ← rl rat (← field j "attrs")
  let script ← rl rans (← field j "script")
  let op ← rop j (← (← field j "op").getStr?) (← rl rv (← field j "args"))
  let (r, s) := op (world script.toArray []) { attrs := fun n => attrs.lookup n }
  let names ← rl rt (← field j "names")
  return Json.mkObj [("ok", jl [match r with | .ok v => jl [toJson "ok", jv v] | .error e => jx e, jl (s.log.map jcall), jl (names.map fun n => jo (fun v => jl [jv v]) (s.attrs n))])]
end PyLean.TextLibs.Pdb.Out.Dt.Pd
