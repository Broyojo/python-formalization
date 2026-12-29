import PyLean.TextLibs.Pyd.Diff
import PyLean.TextLibs.Os.Start
import PyLean.TextLibs.Os.Fwalk

/-! `os.` difftest cases, see difftest/textlibs_os.py; as Pyd/Diff.lean -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Os

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T ri ro rl rn rb jo jl ji jn)
def rop (j : Json) (s : String) (args : List V) : Except String (M V) := match s, args with
  | "makedirs", [a] => do match ← left j with | [m, e, q] => return makedirsA 99 a m e q | _ => throw s
  | "removedirs", [a] => return removedirs 99 a
  | "renames", [a, b] => return renames 99 a b
  | "walk", [t] => do match ← left j with | [d, o, fl] => return walkA 400 t d o fl | _ => throw s
  | "fwalk", _ => do match ← left j with | [t, d, o, fl, fd] => return fwalkA 400 t d o fl fd | _ => throw s
  | "fwalkStep", [k, .bool b, t, o, fl] => return fwalkStep 400 k b t o fl
  | "execl", f :: l => return execl f l
  | "execle", f :: l => return execle f l
  | "execlp", f :: l => return execlp f l
  | "execlpe", f :: l => return execlpe f l
  | "execvp", [f, a] => return execvp f a
  | "execvpe", [f, a, e] => return execvpe f a e
  | "spawnv", [m, f, a] => return spawnv m f a
  | "spawnve", [m, f, a, e] => return spawnve m f a e
  | "spawnvp", [m, f, a] => return spawnvp m f a
  | "spawnvpe", [m, f, a, e] => return spawnvpe m f a e
  | "spawnl", m :: f :: l => return spawnl m f l
  | "spawnle", m :: f :: l => return spawnle m f l
  | "spawnlp", m :: f :: l => return spawnlp m f l
  | "spawnlpe", m :: f :: l => return spawnlpe m f l
  | "_execvpe", [f, a] => do match ← left j with | [e] => return execvpeBaseA f a e | _ => throw s
  | "get_exec_path", [] => do match ← left j with | [e] => return getExecPathA e | _ => throw s
  | "_spawnvef", [m, f, a, e, g] => return spawnvef 99 m f a e g
  | "envInit", [d, a, b, c, e] => return envInit d a b c e
  | "envGet", [k] => return envGet k
  | "envSet", [k, v] => return envSet k v
  | "envDel", [k] => return envDel k
  | "envIter", _ => return envIter
  | "envLen", _ => return envLen
  | "envRepr", _ => return envRepr
  | "envCopy", _ => return envCopy
  | "envSetdefault", [k, v] => return envSetdefault k v
  | "envIor", [o] => return envIor o
  | "envOr", [o] => return envOr o
  | "envRor", [o] => return envRor o
  | "envClear", _ => return envClear
  | "getenv", [k] => do match ← left j with | [d] => return getenvA k d | _ => throw s
  | "getenvb", [k] => do match ← left j with | [d] => return getenvbA k d | _ => throw s
  | "popen", [c] => do match ← left j with | [m, b] => return popenA c m b | _ => throw s
  | "wrapInit", [a, b] => return wrapInit a b
  | "wrapClose", _ => return wrapClose
  | "wrapEnter", _ => return wrapEnter
  | "wrapExit", _ => return wrapExit
  | "wrapGetattr", [n] => return wrapGetattr n
  | "wrapIter", _ => return wrapIter
  | "fdopen", [f, a, k] => do match ← left j, a.members, namesOf k with | [m, b, e], some a, some k => return fdopenA f m b e a k | _, _, _ => throw s
  | "pathLikeFspath", _ => return pathLikeFspath
  | "subclassHook", [.obj b, c] => return subclassHook b c
  | "processCpuCount", _ => return processCpuCount
  | "fspath", [x] => return fspathP x
  | "checkBytes", [x] => return checkBytes x
  | "fscodec", [b, x] => return useCodec fscodec b.truth x
  | "createMapping", [.int i, x] => return useMapping createMapping i.toNat x
  | "reloadEnviron", _ => return reloadEnviron
  | "exists", [n] => return existsP n
  | "exportsList", [m] => return exportsList m
  | "add", [a, f] => return addP a f
  | _, _ => throw s
/-- An exception with the names of its class and all bases -/
def jxs (e : X) : Json := jl [toJson "exc", jl (e.mro.map jt), jt e.text]
def run (_ : String) (j : Json) : Except String Json := do
  let attrs ← rl rat (← field j "attrs")
  let script ← rl rans (← field j "script")
  let op ← rop j (← (← field j "op").getStr?) (← rl rv (← field j "args"))
  let (r, s) := op (world script.toArray []) { attrs := fun n => attrs.lookup n }
  let names ← rl rt (← field j "names")
  return Json.mkObj [("ok", jl [match r with | .ok v => jl [toJson "ok", jv v] | .error e => jxs e, jl (s.log.map jcall), jl (names.map fun n => jo (fun v => jl [jv v]) (s.attrs n))])]
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
