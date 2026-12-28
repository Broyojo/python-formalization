import PyLean.TextLibs.Mb.Diff
import PyLean.TextLibs.Mb.Single

/-! `mb.sf` difftest cases for the mailboxes in one file, see difftest/textlibs_mbsf.py. -/

set_option linter.deprecated false
namespace PyLean.TextLibs.Mb

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli PyLean.TextLibs.Tb PyLean.TextLibs.Zf PyLean.TextLibs.Ta
open PyLean.TextLibs.Wv (B outE nul mp inJ ot oi low lift set_ self_)
open PyLean.TextLibs.Gz (nat)

/-- A file: its number and its name -/
abbrev Fi := Nat × T
def itemLe : Item → Item → Bool
  | .s a, .s b => decide (a ≤ b)
  | .s _, .o _ _ => true
  | .o _ _, .s _ => false
  | .o a i, .o b j => if a = b then decide (i ≤ j) else decide (a ≤ b)
def sfD (p : Json) (ls : B) : SfW DS Fi where
  fcntl := Taf.plat p 0
  hasFsync := Taf.plat p 1
  isA := (lkD p).isA
  errno := (lkD p).errno
  nameOf f := f.2
  lockf f b := ask "lockf" [[f.1]] [if b then 1 else 0] jU
  openF p m := do return (← ask "open" [p, m] [] nat, p)
  time := ask "time" [] [] inJ
  host := ask "host" [] [] jT
  pid := ask "pid" [] [] inJ
  link a b := ask "link" [a, b] [] jU
  rename a b := ask "rename" [a, b] [] jU
  unlink a := ask "unlink" [a] [] jU
  remove a := ask "remove" [a] [] jU
  exists_ a := ask "exists" [a] [] jB
  flush f := ask "flush" [[f.1]] [] jU
  fileno f := ask "fileno" [[f.1]] [] inJ
  fsync n := ask "fsync" [] [n] jU
  close f := ask "close" [[f.1]] [] jU
  box := boxD ls false
  seek f o w := ask "seek" [[f.1]] (Taf.oI (some o) ++ Taf.oI w) jU
  tell f := ask "tell" [[f.1]] [] inJ
  read f n := ask "read" [[f.1]] [n] jT
  readline f := ask "readline" [[f.1]] [] jT
  write f b := ask "write" [[f.1], b] [] jU
  truncate f n := ask "truncate" [[f.1]] [n] jU
  stat p := ask "stat" [p] [] fun j => let l := jList j; (inJ (l.getD 0 .null), inJ (l.getD 1 .null), inJ (l.getD 2 .null))
  chmod p m := ask "chmod" [p] [m] jU
  chown p u g := ask "chown" [p] [u, g] jU
  gmtime := ask "gmtime" [] [0] nat
  asctime t := ask "asctime" [] [t] jT
  asStr n b := ask "asstr" [] [n, if b then 1 else 0] jT
  visible n := ask "visible" [] [n] nat
  tellIn n := ask "tellin" [] [n] inJ
  seekIn n p := ask "seekin" [] [n, p] jU
  encodeObj ty i := if ty = cs "<class 'bytes'>" then raise (.named "AttributeError" "'bytes' object has no attribute 'encode'") else ask "encode" [] [i] jT
  order l := l.mergeSort itemLe
  linesep := ls
def keyJ : Key → Json | .n i => toJson [.str "n", toJson i] | .none_ => toJson [Json.str "none"] | .o t => toJson [.str "o", toJson t] | .tup e => toJson [.str "tup", toJson e] | .bad _ t => toJson [.str "bad", toJson t]
def jKey (j : Json) : Key := let l := jList j; let a := l.getD 1 .null; match (l.getD 0 .null).getStr?.toOption.getD "" with
  | "n" => .n (inJ a) | "none" => .none_ | "o" => .o (jT a) | "tup" => .tup (nat a) | _ => .bad (if jB (l.getD 2 .null) then .named "KeyError" "'k'" else .valueError "k") (jT a)
def sfJ (s : Sf Fi) : Json := toJson [toJson s.path, (match s.factory with | none => .null | some n => toJson n), toJson s.file.1, (match s.toc with | none => .null | some l => toJson (l.map fun p => toJson [keyJ p.1, toJson p.2.1, toJson p.2.2])),
  toJson s.next, toJson s.pending, toJson s.sync, toJson s.locked, oi s.length, toJson (s.labels.map fun p => toJson [keyJ p.1, toJson (p.2.map itemJ)]), (match s.build with | none => .null | some .mbox => .str "mbox" | some .mmdf => .str "mmdf")]
def jIn (j : Json) : In := let l := jList j; let g (k : Nat) := l.getD k .null; match (g 0).getStr?.toOption.getD "" with
  | "email" => .email ⟨nat (g 1), jOpt jT (g 2), jOpt jT (g 3), jOpt (fun j => (jList j).map jItemM) (g 4)⟩
  | "str" => .str (jT (g 1)) | "bytes" => .bytes (jT (g 1)) | "sio" => .sio (nat (g 1)) | "file" => .file (nat (g 1)) | _ => .other (jT (g 1))
/-- A class whose hooks are steps -/
def scHooks : Hooks DS Fi where
  gen := do
    match ← low (ask "gen" [] [] (jOpt fun j => (jList j).map fun j => let l := jList j; (jKey (l.getD 0 .null), inJ (l.getD 1 .null), inJ (l.getD 2 .null)))) with
    | none => return ()
    | some t => set_ fun s => { s with toc := some t, next := t.length }
  install m := low (ask "install" [] [match m with | .email m => m.id | .sio n => n | .file n => n | _ => 0] fun j => let l := jList j; (inJ (l.getD 0 .null), inJ (l.getD 1 .null)))
  pre f := low (ask "pre" [[f.1]] [] jU)
  preMsg f := low (ask "premsg" [[f.1]] [] jU)
  postMsg f := low (ask "postmsg" [[f.1]] [] jU)
def sfOp (W : SfW DS Fi) (c : String) (j : Json) : SM DS Fi Json := do
  let l := jList j; let g (k : Nat) := l.getD k .null
  let n := 2000
  let H := match c with | "mbox" => mboxHooks W n | "mmdf" => mmdfHooks W n | "babyl" => babHooks W n | _ => scHooks
  let bab := c == "babyl"
  let by_ := fun b : B => toJson b
  let k := jKey (g 1)
  match (g 0).getStr?.toOption.getD "" with
  | "add" => mp toJson (if bab then babAdd W H (jIn (g 1)) else sfAdd W H (jIn (g 1)))
  | "remove" => nul (if bab then babRemove W H.gen k else sfRemove W H.gen k)
  | "set" => nul (if bab then babSet W H k (jIn (g 2)) else sfSet W H k (jIn (g 2)))
  | "keys" => mp (fun l => toJson (l.map keyJ)) (sfKeys W H.gen)
  | "has" => mp toJson (sfHas W H.gen k)
  | "len" => mp toJson (sfLen W H.gen)
  | "lock" => nul (sfLock W)
  | "unlock" => nul (sfUnlock W)
  | "flush" => nul (sfFlush W H n)
  | "close" => nul (sfClose W H n)
  | "hook" => nul (noHook (← self_).file)
  | "message" => if bab then mp msgJ (babMessage W msgD H.gen n k) else mp (fun r => toJson [(match r.1 with | some .mbox => .str "mbox" | some .mmdf => .str "mmdf" | none => .null), msgJ r.2]) (mbMessage W msgD H.gen k)
  | "string" => mp (fun t => toJson t) (mbString W H.gen k (jB (g 2)))
  | "bytes" => mp by_ (if bab then babBytes W H.gen n k else mbBytes W H.gen k (jB (g 2)))
  | "file" => if bab then mp by_ (babFile W H.gen n k) else mp (fun p => pxJ ⟨p.cls, p.part, p.file.map (·.1), p.pos, p.start, p.stop⟩) (mbFile W H.gen k (jB (g 2)))
  | "labels" => mp (fun l => toJson (l.map itemJ)) (babLabels W H.gen)
  | _ => raise .modelFuel
def sfRun (W : SfW DS Fi) (c : String) (ops : List Json) : Sf Fi → Ta.M DS (List Json) := fun s => match ops with
  | [] => return []
  | o :: r => fun u =>
    let (x, s, u) := sfOp W c o (s, u)
    let e := toJson [match x with | .ok j => Json.mkObj [("ok", j)] | .error e => toJson [e.className, e.message], sfJ s]
    match sfRun W c r s u with | (.ok l, u) => (.ok (e :: l), u) | (.error x, u) => (.error x, u)
def runSf (j : Json) : Except String Json := do
  let g (k : String) := fld j k
  let W := sfD (g "plat") (jT (g "linesep"))
  let c := (g "cls").getStr?.toOption.getD ""
  let l := jList (g "new"); let a (k : Nat) := l.getD k .null
  let i := match c with | "mbox" => facInit W .mbox | "mmdf" => facInit W .mmdf | "babyl" => babInit W | _ => sfInit W
  let m : Ta.M DS Json := do
    let s ← i (jT (a 0)) (jONat (a 1)) (jB (a 2))
    return toJson (sfJ s :: (← sfRun W c (jList (g "ops")) s))
  let r := m { tape := jList (g "tape") }
  return Json.mkObj [("ok", toJson [outE id r.1, toJson (r.2.log.map fun x => toJson [toJson x.1, toJson x.2.1, toJson x.2.2])])]
end PyLean.TextLibs.Mb
