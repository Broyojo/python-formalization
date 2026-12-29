import PyLean.TextLibs.Bd.Diff
import PyLean.TextLibs.Pdb.Client

/-! `pdb.out` difftest cases, see difftest/textlibs_pdbout.py: the calls of the outside are answered from a list, one after the other. -/

namespace PyLean.TextLibs.Pdb.Out

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T ri ro rl rn rb jo jl ji jn)
def rt (j : Json) : Except String T := match j with | .str _ => Dom.rt j | j => do rl rn (← field j "u")
def jt (t : T) : Json := if t.any (fun c => (0xd800 ≤ c && c < 0xe000) || [11, 12, 28, 29, 30, 0x85, 0x2028, 0x2029].contains c) then Json.mkObj [("u", jl (t.map jn))] else Dom.jt t
partial def rv (j : Json) : Except String V := match j with
  | .null => pure .none
  | .bool b => pure (.bool b)
  | .str _ => .str <$> rt j
  | .arr a => do return V.list (← a.toList.mapM rv)
  | j => match j.getObjVal? "i" with
    | .ok i => .int <$> ri i
    | _ => match j.getObjVal? "o" with
      | .ok i => .obj <$> rn i
      | _ => match j.getObjVal? "m" with
        | .ok i => .meth <$> rt i
        | _ => match j.getObjVal? "d" with
          | .ok i => .dict <$> rv i
          | _ => .str <$> rt j
partial def jv : V → Json
  | .none => .null
  | .bool b => .bool b
  | .int i => Json.mkObj [("i", ji i)]
  | .str t => jt t
  | .obj n => Json.mkObj [("o", jn n)]
  | .meth n => Json.mkObj [("m", jt n)]
  | .dict l => Json.mkObj [("d", jv l)]
  | .nil => jl []
  | .cons h t => match (V.cons h t).members with | some l => jl (l.map jv) | none => jl [jv h, jv t]
def rat (j : Json) : Except String (T × V) := do return (← rt (← Dom.ix j 0), ← rv (← Dom.ix j 1))
def rx (j : Json) : Except String X := do return ⟨← rl rt (← Dom.ix j 0), ← rt (← Dom.ix j 1)⟩
/-- An answer: the value or the exception, and the attributes that the call changes -/
structure Ans where
  r : Except X V := .ok .none
  sets : List (T × V) := []
def rans (j : Json) : Except String Ans := do
  let v ← Dom.ix j 1; let sets ← rl rat (← Dom.ix j 2)
  if (← (← Dom.ix j 0).getStr?) = "ok" then return ⟨.ok (← rv v), sets⟩ else return ⟨.error (← rx v), sets⟩
def jx (e : X) : Json := jl [toJson "exc", jo jt e.mro.head?, jt e.text]
def world (script : Array Ans) (files : List (Nat × List T × Option X)) : World where
  run := fun _ s => let a := script.getD s.log.length {}; (a.r, (s.put a.sets).attrs)
  lines := fun f _ => match f with | .obj n => (files.lookup n).getD ([], none) | _ => ([], none)
def rinit (j : Json) : Except String Given := do
  let l ← rl rat j
  let g (n : String) : Option V := l.lookup (cs n)
  return ⟨g "completekey", g "stdin", g "stdout", g "skip", g "nosigint", g "readrc", g "mode", g "backend", g "colorize"⟩
/-- The arguments with a default, none for one that is left out -/
def left (j : Json) : Except String (List (Option V)) := do rl (ro fun j => do rv (← Dom.ix j 0)) (← field j "left")
def toS (t : T) : String := String.ofList (t.map Char.ofNat)
def total (p : World → S → Option (R V)) : M V := fun w s => (p w s).getD (.error fuelX, s)
def optArgs (j : Json) : Except String Names := do rl rat (← field j "with")
def ropClient (j : Json) (s : String) (args : List V) : Except String (M V) := match s, args with
  | "clientInit", [a, b, c] => return clientInit a b c
  | "clientValid", _ => do return clientValid (← optArgs j)
  | "clientSend", _ => do return clientSend (← optArgs j)
  | "clientReadline", _ => return total (clientReadline 300)
  | "readInput", [a, b] => return readInput a b
  | "readCommand", [.str a] => return total (readCommand 300 a)
  | "promptForReply", [a] => return total (promptForReply 300 a)
  | "clientCompletion", [a] => return readlineCompletion a (call "body")
  | "onSigint", [a, b] => return onSigint a b
  | "sigintHandler", _ => return sigintHandler (call "body")
  | "sigintRaises", _ => return sigintRaises (call "body")
  | "clientLoop", _ => return total (clientLoop 500)
  | "sendInterrupt", _ => return sendInterrupt
  | "processPayload", [a] => return processPayload a
  | "clientComplete", [a, .int i] => return clientComplete a i
  | "connect", [a, b, c, .str d, .int e, f, g] => return connect a b c d e f g
  | "attach", [a] => do match ← left j with | [o0] => return attachA a (o0.map fun v => (textsOf v).getD []) | _ => throw s
  | s, _ => throw s
def ropServer (j : Json) (s : String) (args : List V) : Except String (M V) := match s, args with
  | "serverInit", [a0] => do match ← left j with | [o0, o1, o2] => return serverInitA a0 o0 o1 o2 (← optArgs j) | _ => throw s
  | "protocol", [.int a, .int b] => return return .int (protocolVersion a.toNat b.toNat)
  | "ensureValid", _ => do return ensureValid (← optArgs j)
  | "send", _ => do return sendP (← optArgs j)
  | "serverMessage", [a0] => do match ← left j with | [o0] => return (serverMessageA a0 (o0.map fun | .str t => t | _ => [])) | _ => throw s
  | "serverError", [a] => return serverError a
  | "getInput", [a, b] => return getInput a b
  | "readReply", _ => return total (readReply 200)
  | "completeAny", [a, b, c, d] => return completeAny a b c d
  | "serverLoop", [] => do match ← left j with | [o0] => return total (fun w s => serverLoopA 300 o0 w s) | _ => throw s
  | "detach", _ => return detachP
  | "serverPostloop", _ => return serverPostloop
  | "serverStdin", _ => return serverStdin (call "body")
  | "clearing", [.str n, a] => return clearing (toS n) a
  | "serverHelp", [a] => return serverHelp a
  | "interactHook", [a] => return interactHook a
  | "runInRepl", [.str a] => return runInRepl a
  | "serverInteract", [a] => return serverInteract a
  | "newServer", _ => return newServer
  | "confirm", [a, b] => return confirmP a b
  | "serverRun", [a] => return serverRun a
  | "serverExc", _ => return serverExc
  | "serverDefault", [.str a] => return serverDefault a
  | "startListener", [a] => return startListener a
  | "listener", [a, b] => return total (listener 200 a b)
  | "stopThread", [a, b] => return stopThread a b
  | s, a => ropClient j s a
def ropMore (j : Json) (s : String) (args : List V) : Except String (M V) := match s, args with
  | "help", [.str a] => return doHelp a
  | "helpExec", _ => return helpExec
  | "helpPdb", _ => return helpPdb
  | "rlcompleter", _ => return rlcompleterP
  | "completenames", [a, b, c, d] => return completenamesP a b c d
  | "location", [a, .str b, c, d] => return completeLocation a b c d
  | "bpnumber", [.str a] => return completeBpnumber a
  | "expression", [.str a] => return completeExpression a
  | "indentation", _ => return completeIndentation
  | "multilineNames", [.str a, b, c, d] => return completeMultiline a b c d
  | "completedefault", [.str a] => return total (completeDefault 200 a)
  | "enableCompleter", [a] => return enableCompleter a (call "body")
  | "scriptInit", [a] => return scriptInit a
  | "scriptCheck", [.str a] => return scriptCheck a
  | "safeRealpath", [a] => return safeRealpath a
  | "targetRepr", [.str c] => return targetOf (toS c)
  | "scriptFilename", _ => return scriptFilename
  | "scriptCode", _ => return scriptCode
  | "scriptNamespace", _ => return scriptNamespace
  | "moduleFilename", [.str c] => return codeFile (toS c)
  | "moduleCode", [.str c] => return codeOf (toS c)
  | "moduleNamespace", [.str c] => return codeNamespace (toS c)
  | "moduleInit", [a] => return moduleInit a
  | "zipInit", [a] => return zipInit a
  | "runTarget", [a] => return runTarget a
  | "modRun", [a0] => do match ← left j with | [o0, o1] => return modRunA a0 o0 o1 | _ => throw s
  | "modRuneval", [a0] => do match ← left j with | [o0, o1] => return modRunevalA a0 o0 o1 | _ => throw s
  | "modRunctx", [a, b, c] => return modRunctx a b c
  | "modRuncall", l => do return modRuncall l (← rl rat (← field j "with"))
  | "modSetTrace", [] => do match ← left j with | [o0, o1] => return modSetTraceA o0 o1 | _ => throw s
  | "modSetTraceAsync", [] => do match ← left j with | [o0, o1] => return modSetTraceAsyncA o0 o1 | _ => throw s
  | "modPostMortem", [] => do match ← left j with | [o0] => return modPostMortemA o0 | _ => throw s
  | "postMortem", [a, b] => return postMortem a b
  | "modPm", _ => return modPm
  | "modTest", _ => return modTest
  | "modHelp", _ => return modHelp
  | "permission", _ => return permissionExit
  | "parseArgs", _ => return parseArgs
  | "main", _ => return total (pdbMain 200)
  | s, a => ropServer j s a
def ropOut (j : Json) (args : List V) : Except String (M V) := do
  let s ← (← field j "op").getStr?
  match s, args with
  | "replace", d => do
    let l ← rl rat (← field j "with")
    return replaceAttribute l (call "body" d)
  | "maybe", _ => return maybePyrepl (call "body")
  | "cmdloop", _ => return cmdloopP 60
  | "available", _ => return pyreplAvailable
  | "replInit", [a, b, c, d] => return replInit a b c d
  | "moreLines", [.str t] => return moreLines t
  | "readline", _ => return replReadline
  | "complete", [t, .int i] => return replComplete t i
  | "genColors", [.str t] => return do
    let (l, v) ← genColors t
    return V.list (l.map (fun x => V.list [.int x.1, .int x.2.1, .str x.2.2]) ++ v.members.getD [])
  | "consoleInit", [] => do match ← left j with | [o0, o1] => return consoleInitA o0 o1 | _ => throw s
  | "write", [d] => return consoleWrite d
  | "consoleMore", [.str t] => return consoleMore t
  | "localsGet", _ => return localsGet
  | "localsSet", [v] => return localsSet v
  | "colorize", [v] => return colorizeCode v
  | "init", _ => return pdbInitA (← rinit (← field j "with"))
  | "autoIndent", _ => return autoIndent
  | "multiline", _ => return multilineInput (call "body")
  | "closure", [.str a, b, c] => return execInClosure a b c
  | "execAwait", [.str a, b, c] => return execAwait a b c
  | "readCode", [.str a] => return total (readCode 200 a)
  | "default", [.str a] => return pdbDefault a
  | "newDebugger", _ => return newDebugger
  | "debug", [.str a] => return doDebug a
  | "interact", [a] => return doInteract a
  | "async", [] => do match ← left j with | [o0, o1] => return total (fun w s => setTraceAsyncA 200 o0 o1 w s) | _ => throw s
  | s, a => ropMore j s a
def jcall (c : Call) : Json := jl [jt c.fn, jl (c.args.map jv), jl (c.kw.map fun x => jl [jt x.1, jv x.2])]
def run (j : Json) : Except String Json := do
  let attrs ← rl rat (← field j "attrs")
  let script ← rl rans (← field j "script")
  let files ← rl (fun j => do return (← rn (← Dom.ix j 0), ← rl rt (← Dom.ix j 1), ← ro rx (← Dom.ix j 2))) (← field j "files")
  let op ← ropOut j (← rl rv (← field j "args"))
  let s0 : S := { attrs := fun n => attrs.lookup n }
  let (r, s) := op (world script.toArray files) s0
  let names ← rl rt (← field j "names")
  return jl [match r with | .ok v => jl [toJson "ok", jv v] | .error e => jx e, jl (s.log.map jcall), jl (names.map fun n => jo (fun v => jl [jv v]) (s.attrs n))]
end PyLean.TextLibs.Pdb.Out
