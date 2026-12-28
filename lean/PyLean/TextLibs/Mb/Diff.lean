import PyLean.TextLibs.Mb.Msg
import PyLean.UnicodeObj.TextCase
import PyLean.StrSearch.Model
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
namespace PyLean.TextLibs.Mb
open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli PyLean.TextLibs.Tb PyLean.TextLibs.Zf PyLean.TextLibs.Ta
open PyLean.TextLibs.Wv (B outE nul mp inJ ot oi low lift set_ self_)
open PyLean.TextLibs.Gz (nat t1 i1 b1)
abbrev MsgD := Msg Int Int
abbrev BaseD := Base Int
def hvJ : HV → Json | .s t => toJson t | .h n t => toJson [toJson n, toJson t, .null]
def jHV (j : Json) : HV := match jList j with | [a, b, .null] => .h (jT a) (jT b) | _ => .s (jT j)
def baseJ (b : BaseD) : Json := toJson [toJson (b.headers.map fun p => toJson [toJson p.1, hvJ p.2]), ot b.unixfrom, toJson b.rest]
def jBase (j : Json) : BaseD := let l := jList j; ⟨(jList (l.getD 0 .null)).map fun p => (jT ((jList p).getD 0 .null), jHV ((jList p).getD 1 .null)), jOpt jT (l.getD 1 .null), inJ (l.getD 2 .null)⟩
def itemJ : Item → Json | .s t => toJson t | .o ty n => toJson [toJson ty, toJson n]
def jItemM (j : Json) : Item := match jList j with | [.arr a, n] => .o (jT (.arr a)) (nat n) | _ => .s (jT j)
def kindN2 : Kind → String | .plain => "plain" | .maildir => "maildir" | .mbox => "mbox" | .mh => "mh" | .babyl => "babyl"
def jKindM (j : Json) : Kind := match j.getStr?.toOption.getD "" with | "maildir" => .maildir | "mbox" => .mbox | "mh" => .mh | "babyl" => .babyl | _ => .plain
def msgJ (m : MsgD) : Json := toJson ([toJson (kindN2 m.kind), baseJ m.base] ++ match m.kind with
  | .plain => [] | .maildir => [toJson m.subdir, toJson m.info, oi m.date] | .mbox => [toJson m.from_] | .mh => [toJson (m.seqs.map itemJ)] | .babyl => [toJson (m.labels.map itemJ), baseJ m.visible])
def jMsg (j : Json) : MsgD :=
  let l := jList j; let g (k : Nat) := l.getD k .null; let k := jKindM (g 0)
  let m : MsgD := { kind := k, base := jBase (g 1), subdir := [], info := [], date := none, from_ := [], seqs := [], labels := [], visible := ⟨[], none, 0⟩ }
  match k with
  | .plain => m | .maildir => { m with subdir := jT (g 2), info := jT (g 3), date := some (inJ (g 4)) } | .mbox => { m with from_ := jT (g 2) }
  | .mh => { m with seqs := (jList (g 2)).map jItemM } | .babyl => { m with labels := (jList (g 2)).map jItemM, visible := jBase (g 3) }
def okName (t : T) : Bool := t ≠ [] && t.all fun c => 33 ≤ c && c ≤ 126 && c ≠ 58
def msgD : MsgW DS Int Int Int where
  fresh := ⟨[], none, 0⟩
  lower t := (UnicodeObj.unicodeLower t).toOption.getD t
  words t := (PyLean.StrSearch.strSplit t none (-1)).toOption.getD []
  valid t := if okName t = true then .ok () else .error (.valueError (Zf.str (cs "Header field name contains invalid characters: " ++ UnicodeObj.unicodeRepr t)))
  parse how n := ask "parse" [cs how] [n] jBase
  now := ask "now" [] [] inJ
  float d := ask "float" [] [d] inJ
  dateText d := cs (toString d)
  gmtime d := ask "gmtime" [] (Taf.oI d) inJ
  asctime c := ask "asctime" [] [c] jT
  strptime t := ask "strptime" [t] [] inJ
  timegm c := ask "timegm" [] [c] inJ
  isA c e := e.className == c || (c == "ValueError" && e.className == "UnicodeError")
def jSrc (j : Json) : Src Int Int := let l := jList j; let a := l.getD 1 .null; match (l.getD 0 .null).getStr?.toOption.getD "" with
  | "email" => .email (jBase a) | "msg" => .msg (jMsg a) | "read" => .read (a.getStr?.toOption.getD "") (nat (l.getD 2 .null)) | "none" => .none_ | _ => .other (jT a)
def msgOp (j : Json) : MM DS Int Int Json := do
  let l := jList j; let g (k : Nat) := l.getD k .null
  let W := msgD
  let s ← self_
  let items := fun (j : Json) => if j == .null then (.error (.typeError "'NoneType' object is not iterable") : Py (List Item)) else .ok ((jList j).map jItemM)
  match (g 0).getStr?.toOption.getD "" with
  | "become" => nul (become (jBase (g 1)))
  | "tell" => nul (explain W (jMsg (g 1)) none)
  | "tellother" => nul (explain W s (some (jT (g 1))))
  | "set_subdir" => nul (setSubdir (jT (g 1)))
  | "get_flags" => if s.kind = .mbox then mp (fun t => toJson t) (lift (mbFlags W s)) else return toJson (mdFlags s)
  | "set_flags" => nul (if s.kind = .mbox then mbSet W (jT (g 1)) else mdSet (jT (g 1)))
  | "add_flag" => nul (if s.kind = .mbox then mbAdd W (jT (g 1)) else mdAdd (jT (g 1)))
  | "remove_flag" => nul (if s.kind = .mbox then mbRemove W (jT (g 1)) else mdRemove (jT (g 1)))
  | "set_date" => nul (setDate W (inJ (g 1)))
  | "set_info" => nul (setInfo (match jList (g 1) with | [.arr a] => .inr (jT (.arr a)) | _ => .inl (jT (g 1))))
  | "set_from" => nul (setFrom W (jT (g 1)) (match g 2 with | .null => .none_ | .bool _ => .now | n => .at_ (inJ n)))
  | "add_sequence" => nul (addSeq (jItemM (g 1)))
  | "remove_sequence" => nul (removeSeq (jItemM (g 1)))
  | "set_sequences" => nul (setSeqs (items (g 1)))
  | "add_label" => nul (addLabel (jItemM (g 1)))
  | "remove_label" => nul (removeLabel (jItemM (g 1)))
  | "set_labels" => nul (setLabels (items (g 1)))
  | "set_visible" => nul (do let v ← low (make W .plain (jSrc (g 1))); set_ fun s => { s with visible := v.base })
  | "update_visible" => nul (updateVisible W)
  | "get_subdir" => return toJson s.subdir
  | "get_info" => return toJson s.info
  | "get_date" => return oi s.date
  | "get_from" => return toJson s.from_
  | "get_sequences" => return toJson (s.seqs.map itemJ)
  | "get_labels" => return toJson (s.labels.map itemJ)
  | "get_visible" => return baseJ s.visible
  | _ => raise .modelFuel
def msgRun (ops : List Json) : MsgD → Ta.M DS (List Json) := fun s => match ops with
  | [] => return []
  | o :: r => fun u =>
    let (x, s, u) := msgOp o (s, u)
    let e := toJson [match x with | .ok j => Json.mkObj [("ok", j)] | .error e => toJson [e.className, e.message], msgJ s]
    match msgRun r s u with | (.ok l, u) => (.ok (e :: l), u) | (.error x, u) => (.error x, u)
def runMsg (j : Json) : Except String Json := do
  let g (k : String) := fld j k
  let m : Ta.M DS Json := do
    let s ← make msgD (jKindM (g "kind")) (jSrc (g "src"))
    let r ← msgRun (jList (g "ops")) s
    return toJson (msgJ s :: r)
  let r := m { tape := jList (g "tape") }
  return Json.mkObj [("ok", toJson [outE id r.1, toJson (r.2.log.map fun x => toJson [toJson x.1, toJson x.2.1, toJson x.2.2])])]
end PyLean.TextLibs.Mb
