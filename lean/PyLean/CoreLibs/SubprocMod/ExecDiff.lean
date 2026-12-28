import PyLean.DiffCore
import PyLean.CoreLibs.SubprocMod.Exec

/-! `subproc.exec` cases of difftest/corelibs_subprocess_exec.py: `executeChild` in a scripted outside that logs its calls. -/

namespace PyLean.CoreLibs.SubprocMod.Exec
open Lean PyLean.Diff

abbrev J (α : Type) := Except String α
def nats (j : Json) : J (List Nat) := do (← j.getArr?).toList.mapM (·.getNat?)
def ints (j : Json) : J (List Int) := do (← j.getArr?).toList.mapM (·.getInt?)
def getAns (j : Json) : J PathAns := do
  match (← j.getArrVal? 0).getStr? with
  | .ok "t" => return .text (← nats (← j.getArrVal? 1))
  | .ok "y" => return .bytes (← nats (← j.getArrVal? 1))
  | .ok "bad" => return .bad (← nats (← j.getArrVal? 1))
  | _ => return .raises (← (← j.getArrVal? 1).getNat?)
def getObj (j : Json) : J Obj := do
  match (← (← j.getArrVal? 0).getStr?) with
  | "n" => return .none
  | "b" => return .bool (← (← j.getArrVal? 1).getBool?)
  | "i" => return .int (← (← j.getArrVal? 1).getInt?)
  | "t" => return .text (← nats (← j.getArrVal? 1))
  | "y" => return .bytes (← nats (← j.getArrVal? 1))
  | "p" => return .path (← (← j.getArrVal? 1).getNat?) (← nats (← j.getArrVal? 2)) (← getAns (← j.getArrVal? 3))
  | _ =>
    let lt : LtAns := match j.getArrVal? 4 with | .ok (.bool b) => .answer b | .ok (.num n) => .raises n.mantissa.toNat | _ => .none
    return .other (← (← j.getArrVal? 1).getNat?) (← nats (← j.getArrVal? 2)) (← (← j.getArrVal? 3).getBool?) lt
def putObj : Obj → Json
  | .none => .arr #["n"] | .bool b => .arr #["b", b] | .int i => .arr #["i", toJson i] | .text t => .arr #["t", toJson t] | .bytes b => .arr #["y", toJson b]
  | .path i .. => .arr #["#", i] | .other i .. => .arr #["#", i]
def putExc : Exc → Json
  | .py c l => .arr #["py", toJson c, .arr (l.map putObj).toArray]
  | .ext i _ => .arr #["ext", i]
  | .fuel => "fuel"
def getArgs (j : Json) : J Args := do
  match (← (← j.getArrVal? 0).getStr?) with
  | "obj" => return .obj (← getObj (← j.getArrVal? 1))
  | _ => return .seq (← (← (← j.getArrVal? 1).getArr?).toList.mapM getObj) ((← j.getArrVal? 2).getNat?.toOption)
def getEnds (j : Json) : J Ends := do
  match ← ints j with
  | [a, b, c, d, e, f] => return ⟨a, b, c, d, e, f⟩
  | _ => throw "ends"
def putEnds (e : Ends) : Json := toJson [e.p2cread, e.p2cwrite, e.c2pread, e.c2pwrite, e.errread, e.errwrite]
def getEnv (j : Json) : J (Option Env) := match j with
  | .null => return none
  | j => do return some (← (← j.getArr?).toList.mapM fun p => do return (← getObj (← p.getArrVal? 0), ← getObj (← p.getArrVal? 1)))
def putEnv : Option Env → Json
  | none => .null | some l => .arr (l.map fun p => .arr #[putObj p.1, putObj p.2]).toArray

/-- What is still to be answered, and the calls so far. An answer that is `["ext", n, child]` is an exception. -/
structure Tape where
  j : Json
  dups : List Json
  reads : List Json
  log : List Json := []
def Tape.add (t : Tape) (l : List Json) : Tape := { t with log := .arr l.toArray :: t.log }
def ans {α : Type} (j : Json) (f : Json → J α) (d : α) : R α :=
  match j.getArrVal? 0 with
  | .ok (.str "ext") => .error (.ext ((j.getArrVal? 1 >>= (·.getNat?)).toOption.getD 0) ((j.getArrVal? 2 >>= (·.getBool?)).toOption.getD false))
  | _ => .ok ((f j).toOption.getD d)
def Tape.get (t : Tape) (k : String) : Json := (t.j.getObjVal? k).toOption.getD .null

def classes : List (String × Builtin) := [("OSError", .cls true), ("IOError", .cls true), ("FileNotFoundError", .cls true), ("PermissionError", .cls true), ("BlockingIOError", .cls true),
  ("ValueError", .cls false), ("MemoryError", .cls false), ("RuntimeError", .cls false), ("int", .cls false), ("UnicodeDecodeError", .cls false), ("print", .object), ("True", .object), ("len", .object)]
def outside (j : Json) : J (Sys Tape) := do
  let ep := match j.getObjVal? "path" with | .ok (.arr a) => (nats (.arr a)).toOption | _ => none
  return {
    posixSpawn := ← getBool j "spawnok", closeFrom := ← getBool j "closefrom", android := ← getBool j "android", environPath := ep
    builtin := fun n => ((classes.find? fun p => tx p.1 = n).map (·.2)).getD .missing
    strerror := fun n => if n < -(2 ^ 31) ∨ 2 ^ 31 ≤ n then .error (.py (tx "OverflowError") [.text (tx "too large")]) else .ok (tx s!"E{n}")
    audit := fun x l d e t => (ans (t.get "audit") (fun _ => .ok ()) (), t.add ["audit", putObj x, .arr (l.map putObj).toArray, putObj d, putEnv e])
    spawn := fun p t =>
      let t' := t.add ["spawn", .arr (p.args.map putObj).toArray, putObj p.executable, putEnv p.env, putObj p.restore, putObj p.closeFds, putEnds p.ends]
      (((t.get "spawnpid").getInt?.toOption, ans (t.get "spawn") (fun _ => .ok ()) ()), t')
    pipe := fun t => (ans (t.get "pipe") (fun j => do match ← ints j with | [a, b] => return (a, b) | _ => throw "") (0, 0), t.add ["pipe"])
    dup := fun x t => (ans (t.dups.headD .null) (·.getInt?) 9, { t.add ["dup", toJson x] with dups := t.dups.tail })
    close := fun x t =>
      let bad := ((t.get "closebad").getArr?.toOption.getD #[]).toList.find? fun p => (p.getArrVal? 0).toOption == some (toJson x)
      (match bad with | some p => .error (.ext ((p.getArrVal? 1 >>= (·.getNat?)).toOption.getD 0) false) | none => .ok (), t.add ["close", toJson x])
    fork := fun f t => (ans (t.get "fork") (·.getInt?) 0, t.add ["fork", .arr (f.args.map putObj).toArray, toJson f.exes, putObj f.closeFds, toJson f.keep, putObj f.cwd, toJson f.env, putEnds f.ends,
      toJson f.errRead, toJson f.errWrite, putObj f.restore, putObj f.session, putObj f.group, putObj f.gid, putObj f.gids, putObj f.uid, putObj f.umask, putObj f.preexec])
    closeEnds := fun e t => (ans (t.get "ends") (fun _ => .ok ()) (), t.add ["ends", putEnds e])
    read := fun x n t => (ans (t.reads.headD (.arr #[])) (fun j => do
        match j.getObjVal? "rep" with | .ok k => return List.replicate (← k.getNat?) 65 | .error _ => nats j) [], { t.add ["read", toJson x, n] with reads := t.reads.tail })
    waitpid := fun x t => (ans (t.get "wait") (fun j => do match ← ints j with | [a, b] => return (a, b) | _ => throw "") (0, 0), t.add ["wait", toJson x])
    exitcode := (· + 1000) }

def run (j : Json) : J Json := do
  let o k := do getObj (← field j k)
  let c : In := { args := ← getArgs (← field j "args"), executable := ← o "executable", preexec := ← o "preexec", closeFds := ← o "close_fds", pass := ← ints (← field j "pass")
                  cwd := ← o "cwd", env := ← getEnv (← field j "env"), shell := ← o "shell", ends := ← getEnds (← field j "endfds"), restore := ← o "restore", gid := ← o "gid", gids := ← o "gids"
                  uid := ← o "uid", umask := ← o "umask", session := ← o "session", group := ← o "group" }
  let S ← outside j
  let list (k : String) := do return (← (← field j k).getArr?).toList
  let r := executeChild S c ⟨none, false, none, { j := j, dups := ← list "dups", reads := ← list "reads" }⟩
  return Json.mkObj [("ok", .arr #[(match r.1 with | .ok _ => .null | .error e => putExc e), toJson r.2.pid, r.2.created, toJson r.2.returncode, .arr r.2.out.log.reverse.toArray])]
end PyLean.CoreLibs.SubprocMod.Exec
