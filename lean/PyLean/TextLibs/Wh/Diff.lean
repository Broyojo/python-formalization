import PyLean.TextLibs.Wh.Start3
import PyLean.TextLibs.Mq.Feed
import PyLean.TextLibs.Cp.Diff
import PyLean.TextLibs.Sk.Diff

/-! Handler for the cases of difftest/textlibs_wsgiref.py -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T ri ro rl rn rb jo jl ji jn)

/-- multiprocessing/queues.py; `x i` is the i-th argument that may be left out. -/
def kopMq (j : Json) (s : String) (args : List V) : Except String (M V) := do
  let o ← left j
  let x := fun i => sixth o i
  match s, args with
  | "queueInit", [a, c] => return Mf.Mu.Mq.queueInit ⟨a, x 0, c⟩
  | "queueGetstate", [a] => return Mf.Mu.Mq.queueGetstate a
  | "queueSetstate", [a, b] => return Mf.Mu.Mq.queueSetstate (a, b)
  | "queueAfterFork", [a] => return Mf.Mu.Mq.afterFork a
  | "queueReset", [a] => return Mf.Mu.Mq.queueReset (a, x 0)
  | "queuePut", [a, b] => return Mf.Mu.Mq.queuePut ⟨a, b, x 0, x 1⟩
  | "queueGet", [a] => return Mf.Mu.Mq.queueGet ⟨a, x 0, x 1⟩
  | "queueQsize", [a] => return Mf.Mu.Mq.qsizeM a
  | "queueEmpty", [a] => return Mf.Mu.Mq.emptyM a
  | "queueFull", [a] => return Mf.Mu.Mq.fullM a
  | "queueGetNowait", [a] => return Mf.Mu.Mq.getNowait a
  | "queuePutNowait", [a, b] => return Mf.Mu.Mq.putNowait (a, b)
  | "queueClose", [a] => return Mf.Mu.Mq.closeQ a
  | "queueJoinThread", [a] => return Mf.Mu.Mq.joinThread a
  | "queueCancel", [a] => return Mf.Mu.Mq.cancelJoin a
  | "queueTerminate", [a] => return Mf.Mu.Mq.terminateBroken a
  | "queueStart", [a] => return Mf.Mu.Mq.startThread a
  | "queueFinJoin", [a] => return Mf.Mu.Mq.finalizeJoin a
  | "queueFinClose", [a, b] => return Mf.Mu.Mq.finalizeClose (a, b)
  | "queueFeederError", [h, a, b] => return Mf.Mu.Mq.feederError (asX h, a, b)
  | "queueFeed", [a, b, c, d, e, f, g, h, i] => return total fun w s => Mf.Mu.Mq.feedM 1000 ⟨a, b, c, d, e, f, g, h, i, 32⟩ w s
  | "joinableInit", [a, c] => return Mf.Mu.Mq.joinInit ⟨a, x 0, c⟩
  | "joinableGetstate", [a] => return Mf.Mu.Mq.joinGetstate a
  | "joinableSetstate", [a, b] => return Mf.Mu.Mq.joinSetstate (a, b)
  | "joinablePut", [a, b] => return Mf.Mu.Mq.joinPut ⟨a, b, x 0, x 1⟩
  | "joinableDone", [a] => return Mf.Mu.Mq.taskDone a
  | "joinableJoin", [a] => return Mf.Mu.Mq.joinQ a
  | "simpleInit", [a, c] => return Mf.Mu.Mq.simpleInit (a, c)
  | "simpleClose", [a] => return Mf.Mu.Mq.simpleClose a
  | "simpleGetstate", [a] => return Mf.Mu.Mq.simpleGetstate a
  | "simpleSetstate", [a, b] => return Mf.Mu.Mq.simpleSetstate (a, b)
  | "simpleGet", [a] => return Mf.Mu.Mq.simpleGet a
  | "simplePut", [a, b] => return Mf.Mu.Mq.simplePut (a, b)
  | s, _ => Mf.Mu.Mq.Cp.kopCp j s args
/-- multiprocessing/util.py; `x i` is the i-th argument that may be left out. -/
def kopMp (j : Json) (s : String) (args : List V) : Except String (M V) := do
  let o ← left j
  let x := fun i => sixth o i
  match s, args with
  | "logMp", .int lv :: m :: l => return Mf.Mu.logM lv (m, l)
  | "getLogger", [] => return Mf.Mu.getLogger ()
  | "logToStderr", [] => return Mf.Mu.logToStderr (x 0)
  | "supportsAbstract", [] => return Mf.Mu.supportsAbstract ()
  | "isAbstract", [a] => return Mf.Mu.isAbstract a
  | "removeTemp", [f, d] => return Mf.Mu.removeTemp (f, d)
  | "baseDir", [t, .int r, .int m] => return Mf.Mu.baseDir ⟨t, r, m⟩
  | "getTempDir", [] => return Mf.Mu.getTempDir ()
  | "hasTemp", [] => return Mf.Mu.hasTemp ()
  | "runAfter", [] => return Mf.Mu.runAfter ()
  | "registerAfter", [a, f] => return Mf.Mu.registerAfter (a, f)
  | "finInit", [a, b, c] => return Mf.Mu.finInit (a, b, ⟨c, x 0, x 1, x 2⟩)
  | "finCall", [a] => return Mf.Mu.finCall ⟨a, x 0, x 1, x 2, x 3⟩
  | "cancelM", [a] => return Mf.Mu.cancelM a
  | "stillActive", [a] => return Mf.Mu.stillActive a
  | "finRepr", [a] => return Mf.Mu.finRepr a
  | "runFinalizers", [] => return Mf.Mu.runFinalizers (x 0)
  | "isExiting", [] => return Mf.Mu.isExiting ()
  | "exitFunction", [] => return Mf.Mu.exitFunction ⟨x 0, x 1, x 2, x 3, x 4⟩
  | "lockInit", [a] => return Mf.Mu.lockInit a
  | "lockReinit", [a] => return Mf.Mu.lockReinit a
  | "lockEnter", [a] => return Mf.Mu.lockEnter a
  | "lockExit", a :: l => return Mf.Mu.lockExit (a, l)
  | "localInit", [a] => return Mf.Mu.localInit a
  | "localClear", [a] => return Mf.Mu.localClear a
  | "localReduce", [a] => return Mf.Mu.localReduce a
  | "closeAll", [a, .int m] => return Mf.Mu.closeAll (a, m)
  | "closeStdin", [] => return Mf.Mu.closeStdin ()
  | "flushStd", [] => return Mf.Mu.flushStd ()
  | "spawnv", [a, b, c] => return Mf.Mu.spawnv (a, b, c)
  | "closeFds", l => return Mf.Mu.closeFds l
  | "cleanTests", [] => return Mf.Mu.cleanTests ()
  | s, _ => kopMq j s args
/-- modulefinder.py; `x i` is the i-th argument that may be left out. -/
def kopFind (j : Json) (s : String) (args : List V) : Except String (M V) := do
  let o ← left j
  let x := fun i => sixth o i
  match s, args with
  | "addPackagePath", [n, p] => return Mf.addPackagePath (n, p)
  | "replacePackage", [n, p] => return Mf.replacePackage (n, p)
  | "moduleInit", [s, n] => return Mf.moduleInit (s, n, x 0, x 1)
  | "moduleRepr", [s] => return Mf.moduleRepr s
  | "finderInit", [s] => return Mf.finderInit (s, ⟨x 0, x 1, x 2, x 3⟩)
  | "msg", s :: l :: t :: r => return Mf.msg (s, l, t, r)
  | "msgin", s :: r => return Mf.msgin (s, r)
  | "msgout", s :: r => return Mf.msgout (s, r)
  | "runScript", [s, p] => return Mf.runScript (s, p)
  | "loadFile", [s, p] => return Mf.loadFile (s, p)
  | "importHook", [s, n] => return Mf.importHook ((s, n), ⟨x 0, x 1, x 2⟩)
  | "findHead", [s, p, n] => return Mf.findHead (s, p, n)
  | "loadTail", [s, q, t] => return Mf.loadTail (s, q, t)
  | "addBad", [s, n, c] => return Mf.addBad (s, n, c)
  | "addModule", [s, n] => return Mf.addModule (s, n)
  | "findModule", [s, n, p] => return Mf.findModule (s, n, p, x 0)
  | "anyMissing", [s] => return Mf.anyMissing s
  | "importModule", [s, n, f, p] => return Mf.importModule (s, n, f, p)
  | "loadPackage", [s, n, p] => return Mf.loadPackage (s, n, p)
  | "findModule_", [n] => return Mf.findModule_ (n, x 0)
  | "scanOpcodes", [_, c] => return Mf.scanOpcodes c
  | "scanCode", [s, c, m] => return Mf.scanCode (s, c, m)
  | "loadModule", [s, n, f, p, i] => return Mf.loadModule (s, ⟨n, f, p, i⟩)
  | "safeHook", [s, n, c, l] => return Mf.safeHook (s, ⟨n, c, l, x 0⟩)
  | "determineParent", [s, c] => return Mf.determineParent (s, c, x 0)
  | "ensureFromlist", [s, m, l] => return Mf.ensureFromlist (s, m, l, x 0)
  | "findAll", [s, m] => return Mf.findAll (s, m)
  | "report", [s] => return Mf.report s
  | "anyMaybe", [s] => return Mf.anyMaybe s
  | "replacePaths", [s, c] => return Mf.replacePaths (← kindsOf j, s, c)
  | "testM", _ => return Mf.testM ()
  | s, _ => kopMp j s args
/-- site.py, the second half -/
def kopStart (j : Json) (s : String) (args : List V) : Except String (M V) := do
  let o ← left j
  let k ← kindsOf j
  match s, args with
  | "absPaths", [] => return absPaths k
  | "removeDups", [] => return removeDups k
  | "initInfo", [] => return initInfo k
  | "readStart", [d, n, x] => return readStart (d, n, x)
  | "addDir", [s, d, p] => return addDir (s, d, p)
  | "recordDir", [s, d] => return recordDir (s, d, sixth o 0)
  | "readPth", [s, d, n] => return readPth (s, d, n)
  | "readStartFile", [s, d, n] => return readStartFile (s, d, n)
  | "extendPath", [s] => return extendPath s
  | "execImports", [s] => return execImports s
  | "startPoints", [s] => return startPoints s
  | "registerReadline", [] => return registerReadline ()
  | "writeHistory", [m, h] => return writeHistory (m, h)
  | "venvState", [s] => return venvState s
  | "mainM", [] => return mainM ()
  | "scriptMain", [] => return scriptMain k
  | s, _ => kopFind j s args
/-- site.py; `x i` is the i-th argument that may be left out. -/
def kopSite (j : Json) (s : String) (args : List V) : Except String (M V) := do
  let o ← left j
  let x := fun i => sixth o i
  match s, args with
  | "traceM", [m] => return traceM (m, x 0)
  | "printError", [m] => return printError (m, x 0)
  | "warnM", [a, k] => return warnM (a.members.getD [], if k = .bool true then [(cs "stacklevel", .int 2)] else [])
  | "warnFuture", [m, .cons (.int a) (.cons (.int b) .nil)] => return warnFuture (m, a, b)
  | "makepath", [l] => return makepath (l.members.getD [])
  | "stateInit", [o] => return stateInit (o, x 0)
  | "stateAdd", [o, v] => return stateAdd (o, v)
  | "stateUser", [o] => return stateUser o
  | "stateSites", [o] => return stateSites (o, x 0)
  | "processM", [o] => return processM o
  | "addpackage", [d, n, k] => return addpackage (d, n, k)
  | "addsitedir", [d] => return addsitedir (d, x 0)
  | "addUser", [k] => return addUser k
  | "addSites", [k] => return addSites (k, x 0)
  | "venvM", [k] => return venvM k
  | "enableUser", [] => return enableUser ()
  | "implM", [] => return implM ()
  | "findBase", [] => return findBase ()
  | "getPath", [b] => return getPath b
  | "userBase", [] => return userBase ()
  | "userSite", [] => return userSite ()
  | "getSites", [] => return getSites (← kindsOf j, x 0)
  | "setQuit", [] => return setQuit ()
  | "setCopyright", [] => return setCopyright ()
  | "setHelper", [] => return setHelper ()
  | "historyFile", [] => return historyFile ()
  | "enableRl", [] => return enableRl ()
  | "customM", [.bool u] => return custom (if u = true then "usercustomize" else "sitecustomize") ()
  | s, _ => kopStart j s args
/-- validate.py -/
def kopValid (j : Json) (s : String) (args : List V) : Except String (M V) := do
  let has := fun (b : Bool) => if b = true then [(cs "k", V.none)] else []
  let l := fun (v : V) => v.members.getD []
  match s, args with
  | "assertM", [c, a] => return assertM (c, l a)
  | "stringType", [v, t] => return stringType (v, t)
  | "validatorM", [a] => return validatorM a
  | "lintApp", [f, a, .bool k] => return lintApp ⟨f, l a, has k⟩
  | "startWrapper", [f, r, a, .bool k] => return startWrapper ⟨f, r, l a, has k⟩
  | "wrap_input", [o, v] => return wrap1 "input" (o, v)
  | "wrap_errors", [o, v] => return wrap1 "errors" (o, v)
  | "wrap_writer", [o, v] => return wrap1 "writer" (o, v)
  | "wrap_iterator", [o, v] => return wrap1 "iterator" (o, v)
  | "read1", [o, a] => return read1 (o, l a)
  | "line1", [o, a] => return line1 (o, l a)
  | "linesW", [o, a] => return linesW (o, l a)
  | "lineNext", [o, .int n] => return lineNext n.toNat o
  | "closeIn", [o] => return noClose "input.close() must not be called" o
  | "errWrite", [o, v] => return errWrite (o, v)
  | "errFlush", [o] => return errFlush o
  | "writeLines", [o, v] => return total (writeLines (o, v) 400)
  | "closeErr", [o] => return noClose "errors.close() must not be called" o
  | "writeCall", [o, v] => return writeCall (o, v)
  | "partIter", [o] => return partIter o
  | "iterInit", [o, i, c] => return iterInit (o, i, c)
  | "iterSelf", [o] => return Fi.itself o
  | "iterNext", [o] => return iterNext o
  | "iterClose", [o] => return iterClose o
  | "iterDel", [o] => return iterDel o
  | "checkInput", [v] => return checkInput v
  | "checkErrors", [v] => return checkErrors v
  | "checkStatus", [v] => return checkStatus v
  | "checkHeaders", [v] => return checkHeaders (← kindsOf j, v)
  | "checkType", [v, h] => return checkType (← kindsOf j, v, h)
  | "checkExc", [v] => return checkExc (← kindsOf j, v)
  | "checkIter", [v] => return checkIter v
  | "checkEnviron", [v] => return checkEnviron (← kindsOf j, v)
  | s, _ => kopSite j s args
/-- headers.py, util.py, types.py and simple_server.py -/
def kopHead (j : Json) (s : String) (args : List V) : Except String (M V) := do
  let l ← left j
  let x := fun i => sixth l i
  match s, args with
  | "formatM", [p] => return formatM (← kindsOf j, { param := p, value := x 0, quote := x 1 })
  | "headInit", [o] => return headInit (o, x 0)
  | "convertH", [o, v, n] => return convertH (o, v, n)
  | "hLen", [o] => return hLen o
  | "hItem", [o, n] => return hItem (o, n)
  | "hHas", [o, n] => return hHas (o, n)
  | "getAll", [o, n] => return getAll (o, n)
  | "hGet", [o, n] => return hGet (o, n, x 0)
  | "keysM", [o] => return column (·.1) o
  | "valuesM", [o] => return column (·.2) o
  | "itemsM", [o] => return itemsM o
  | "hRepr", [o] => return hRepr o
  | "hStr", [o] => return hStr (← kindsOf j, o)
  | "hBytes", [o] => return hBytes o
  | "hSet", [o, n, v] => return hSet (o, n, v)
  | "hDel", [o, n] => return hDel (o, n)
  | "hDefault", [o, n, v] => return hDefault (o, n, v)
  | "hAdd", o :: n :: v :: r => return hAdd (← kindsOf j, { self := o, name := n, value := v, params := r.filterMap fun p => match p with | .cons (.str k) (.cons v .nil) => some (k, v) | _ => none })
  | "wrapInit", [o, f] => return wrapInit (o, f, x 0)
  | "wrapIter", [o] => return Fi.itself o
  | "wrapNext", [o] => return wrapNext o
  | "guessM", [e] => return guessM e
  | "appUri", [e] => return appUri e
  | "reqUri", [e] => return reqUri (e, x 0)
  | "shiftM", [e] => return shiftM (← kindsOf j, e)
  | "setupTest", [e] => return setupTest e
  | "hopM", [v] => return hopM (← kindsOf j, v)
  | "stub", l => return stub l
  | "dateM", [v] => return dateM v
  | "readEnv", [] => return readEnv ()
  | "shutLog", [o] => return shutLog o
  | "bindM", [o] => return bindM o
  | "baseEnv", [o] => return baseEnv o
  | "getApp", [o] => return getApp o
  | "setApp", [o, v] => return setApp (o, v)
  | "getEnviron", [o] => return getEnviron o
  | "sysStderr", [o] => return sysStderr o
  | "handleOne", [o] => return handleOne o
  | "demoApp", [e, f] => return demoApp (e, f)
  | "makeServer", [h, p, a] => return makeServer ⟨h, p, a, x 0, x 1⟩
  | "moduleGet", [n] => return moduleGet n
  | s, _ => kopValid j s args
def kop (j : Json) (s : String) (args : List V) : Except String (M V) := do
  let l ← left j
  let x := fun i => sixth l i
  match s, args with
  | "absent", l => return absent l
  | "noSending", [o] => return noSending o
  | "simpleInit", [o, a, b, c, d] => return simpleInit ⟨o, a, b, c, d, x 0, x 1⟩
  | "getStdin", [o] => return getStdin o
  | "getStderr", [o] => return getStderr o
  | "cgiVars", [o] => return cgiVars o
  | "flushM", [o] => return flushM o
  | "cgiInit", [o] => return cgiInit o
  | "schemeM", [o] => return schemeM o
  | "lengthM", [o] => return lengthM o
  | "cleanM", [o] => return cleanM o
  | "finishContent", [o] => return finishContent o
  | "isFileM", [o] => return isFileM o
  | "modernM", [o] => return modernM o
  | "sendHeaders", [o] => return sendHeaders o
  | "runM", [o, a] => return runM (o, a)
  | "setupM", [o] => return setupM o
  | "writeM", [o, d] => return writeM (o, d)
  | "closeM", [o] => return closeM o
  | "logM", [o, e] => return logM (o, e)
  | "handleM", [o] => return handleM o
  | "errorOut", [o, e, f] => return errorOut (o, e, f)
  | "convertM", [o, v, .str t] => return convertM (o, v, t)
  | "validM", [o, .str t] => return validM (o, t)
  | "startM", [o, u, h, a] => return startM ⟨o, u, h, x 0, asX a⟩
  | "preambleM", [o] => return preambleM (o, ← kindsOf j)
  | "needsM", [.str t] => return needsM t
  | "iisInit", [o] => return iisInit o
  | "finishResponse", [o] => return total (finishResponse o 400)
  | "simpleWrite", [o, d] => match bytesIn d with | some t => return total (simpleWrite (o, t) 400) | none => throw "simpleWrite"
  | s, _ => kopHead j s args
def run (_ : String) (j : Json) : Except String Json := do
  let attrs ← rl rat (← field j "attrs")
  let script ← rl rans (← field j "script")
  let op ← kop j (← (← field j "op").getStr?) (← rl rv (← field j "args"))
  let (r, s) := op (world script.toArray []) { attrs := fun n => attrs.lookup n }
  let names ← rl rt (← field j "names")
  return Json.mkObj [("ok", jl [match r with | .ok v => jl [toJson "ok", jv v] | .error e => jx e, jl (s.log.map jcall), jl (names.map fun n => jo (fun v => jl [jv v]) (s.attrs n))])]
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh
