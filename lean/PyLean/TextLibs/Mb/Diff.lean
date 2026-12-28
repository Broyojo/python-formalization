import PyLean.TextLibs.Mb.File
import PyLean.TextLibs.Tar.PutDiff

/-! `mb.*` difftest cases for the files, see difftest/textlibs_mbfile.py. -/

set_option linter.deprecated false
namespace PyLean.TextLibs.Mb

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli PyLean.TextLibs.Tb PyLean.TextLibs.Zf PyLean.TextLibs.Ta
open PyLean.TextLibs.Wv (B outE nul mp inJ ot oi low lift set_ self_)
open PyLean.TextLibs.Gz (nat t1 i1 b1)
open PyLean.TextLibs.Taf (oI)

def rdN : Rd → String | .read => "read" | .read1 => "read1" | .readline => "readline"
def pxD : PxW DS Nat Json where
  tell f := ask "tell" [[f]] [] inJ
  seek f o w := ask "seek" [[f]] (oI o ++ oI w) jU
  look k f := ask "look" [[f], cs (rdN k)] [] jU
  read k f n := ask (rdN k) [[f]] [n] jT
  has n f := ask "has" [[f], cs n] [] jB
  close f := ask "close" [[f]] [] jU
  ask n f := ask "ask" [[f], cs n] [] id
def jON (j : Json) : Option Int := match j with | .null => none | j => some (inJ j)
def pxJ (s : Px Nat) : Json := toJson [toJson s.cls, toJson s.part, (match s.file with | some n => toJson n | none => .null), oi s.pos, oi s.start, oi s.stop]
def pxOp (j : Json) : PM DS Nat Json := do
  let l := jList j; let g (k : Nat) := l.getD k .null
  let by_ := fun b : B => toJson b
  match (g 0).getStr?.toOption.getD "" with
  | "read" => mp by_ (readBy pxD .read (jON (g 1)))
  | "read1" => mp by_ (readBy pxD .read1 (jON (g 1)))
  | "readline" => mp by_ (readBy pxD .readline (jON (g 1)))
  | "next" => mp ot (iterLine pxD)
  | "readlines" => mp (fun l => toJson l) (readlines pxD 500 (jON (g 1)) [])
  | "tell" => mp oi (tell : PM DS Nat _)
  | "seek" => nul (seek pxD (inJ (g 1)) (inJ (g 2)))
  | "close" => nul (close pxD)
  | "exit" => nul (close pxD)
  | "enter" => return .bool true
  | "closed" => mp (fun x => match x with | .inl b => toJson b | .inr j => j) (closed pxD)
  | n => passOn pxD n
def pxRun (ops : List Json) : Px Nat → Ta.M DS (List Json) := fun s => match ops with
  | [] => return []
  | o :: r => fun u =>
    let (x, s, u) := pxOp o (s, u)
    let e := toJson [match x with | .ok j => Json.mkObj [("ok", j)] | .error e => toJson [e.className, e.message], pxJ s]
    match pxRun r s u with | (.ok l, u) => (.ok (e :: l), u) | (.error x, u) => (.error x, u)
def lkD (p : Json) : LkW DS Nat where
  fcntl := Taf.plat p 0
  hasFsync := Taf.plat p 1
  isA c e := if c = "OSError" then ["OSError", "FileNotFoundError", "FileExistsError", "PermissionError", "BlockingIOError"].contains e.className else e.className == c
  errno n e := e.message.startsWith ("[" ++ n ++ "]")
  nameOf f := if f = 1 then cs "/m/box" else cs "tmp" ++ [48 + f]
  lockf f b := ask "lockf" [[f]] [if b then 1 else 0] jU
  openF p m := ask "open" [p, m] [] nat
  time := ask "time" [] [] inJ
  host := ask "host" [] [] jT
  pid := ask "pid" [] [] inJ
  link a b := ask "link" [a, b] [] jU
  rename a b := ask "rename" [a, b] [] jU
  unlink a := ask "unlink" [a] [] jU
  remove a := ask "remove" [a] [] jU
  exists_ a := ask "exists" [a] [] jB
  flush f := ask "flush" [[f]] [] jU
  fileno f := ask "fileno" [[f]] [] inJ
  fsync n := ask "fsync" [] [n] jU
  close f := ask "close" [[f]] [] jU
def run (fn : String) (j : Json) : Except String Json := do
  let g (k : String) := fld j k
  let st : DS := { tape := jList (g "tape") }
  let W := lkD (g "plat")
  let u : Ta.M DS Unit → Ta.M DS Json := fun m => do m; return .null
  let m : Ta.M DS Json ← match fn with
    | "mb.px" => pure (do
        let l := jList (g "new"); let a (k : Nat) := l.getD k .null
        let s ← if jB (a 0) = true then partialInit pxD (jT (a 1)) (nat (a 2)) (jON (a 3)) (jON (a 4)) else proxyInit pxD (jT (a 1)) (nat (a 2)) (jON (a 3))
        let r ← pxRun (jList (g "ops")) s
        return toJson (pxJ s :: r))
    | "mb.lock" => pure (u (lockFile W 1 (jB (g "dot"))))
    | "mb.unlock" => pure (u (unlockFile W 1))
    | "mb.temporary" => pure (do return toJson (← createTemporary W (jT (g "path"))))
    | "mb.carefully" => pure (do return toJson (← createCarefully W (jT (g "path"))))
    | "mb.flush" => pure (u (syncFlush W 1))
    | "mb.sclose" => pure (u (syncClose W 1))
    | _ => throw s!"unknown {fn}"
  let r := m st
  return Json.mkObj [("ok", toJson [outE id r.1, toJson (r.2.log.map fun x => toJson [toJson x.1, toJson x.2.1, toJson x.2.2])])]
end PyLean.TextLibs.Mb
