import PyLean.TextLibs.Zf.Diff
import PyLean.TextLibs.Zm.Tool
import PyLean.TextLibs.PathNtModel

/-! `zm.*` difftest cases, see difftest/textlibs_zipmain.py. The archive is the file 1, bytes and a place, that is written and read; other files are steps of the tape. After each call the object is compared with all its attributes, and all entries that somebody can reach, by identity. -/

set_option linter.deprecated false
namespace PyLean.TextLibs.Zm

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli PyLean.TextLibs.Tb PyLean.TextLibs.Zf
open PyLean.TextLibs.Wv (B outE nul mp inJ ot oi low within lift)

def pvT (x : Py Path.PV) : T := match x with | .ok v => v.s | .error _ => []
def pv2 (x : Py (Path.PV × Path.PV)) : T × T := match x with | .ok (a, b) => (a.s, b.s) | .error _ => ([], [])
def pa (t : T) : Path.PathArg := .val ⟨false, t⟩
def warnT (t : T) : M DS Unit := ask "warn" [t] [] jU
def printD (t : T) (l : List Int) : M DS Unit := ask "print" [t] l jU
def f1 : Fp DS := fileF false
def nat (j : Json) : Nat := (inJ j).toNat
def padTo (n : Nat) (d : B) : B := d ++ List.replicate (n - d.length) 0
def zwD (o : Os) : ZW DS T T Int where
  write n d := do
    let k ← ask "write" [[n], d] [] inJ
    if n = 1 then fun s => (.ok k, { s with data := (padTo s.pos s.data).take s.pos ++ d ++ s.data.drop (s.pos + d.length), pos := s.pos + d.length }) else return k
  read n k := if n = 1 then f1.read k else ask "read2" [[n]] [k] jT
  seek n p w := if n = 1 then f1.seek p w else ask "seek2" [[n]] (p :: w.toList) jU
  tell n := if n = 1 then f1.tell else ask "tell2" [[n]] [] inJ
  flush n := ask "flush" [[n]] [] jU
  truncate n := do
    let _ ← ask "truncate" [[n]] [] jU
    if n = 1 then fun s => (.ok (), { s with data := s.data.take s.pos })
  close n := ask "fclose" [[n]] [] jU
  canSeek n := ask "canseek" [[n]] [] jB
  look n := ask "look" [[n]] [] nat
  nameOf n := ask "name" [[n]] [] (jOpt jT)
  reprF f := ask "repr" [[match f with | .raw n => n | .tl _ => 0]] [] jT
  openF f m := ask "open" [f, m] [] nat
  fspath p := ask "fspath" [p] [] jT
  openP p := ask "open" [p, cs "rb"] [] nat
  paths := {
    getcwd := ask "getcwd" [] [] jT
    splitroot := fun t => if o.win = true then Path.splitrootN t else Path.splitrootP t
    join := fun a b => pvT (if o.win = true then Path.joinN (pa a) [pa b] else Path.joinP (pa a) [pa b])
    normpath := fun t => if o.win = true then Path.normpathN t else Path.normpathPy t
    dirname := fun t => pvT (if o.win = true then Path.dirnameNt (pa t) else Path.dirnameP (pa t))
    exists_ := fun t => ask "exists" [t] [] jB
    isdir := fun t => ask "isdir" [t] [] jB
    makedirs := fun t => ask "makedirs" [t] [] jU
    mkdir := fun t => ask "mkdir" [t] [] jU
    isExists := fun e => e.className == "FileExistsError" }
  bufsize := 262144
  enter := ask "enter" [] [] jU
  exit := ask "exit" [] [] jU
  isOS e := isOs e || e.className == "FileExistsError"
  isAttr e := e.className == "AttributeError"
  isBad e := e.className == "BadZipFile"
  isType e := e.className == "TypeError"
  os_os _ := by simp [isOs, PyExc.className]
  bad_os _ := by simp [isOs, PyExc.className]
  bad_bad _ := rfl
  mods := {}
  make := makeD
  compress o d := ask "compress" [o, d] [] jT
  cflush o := ask "flush" [o] [] jT
  crc := crc32
  tail := extD.tail
  decompress := extD.decompress
  deof := extD.deof
  dflush := extD.dflush
  needs := extD.needs
  warn := warnT
  print := printD
  decode e b := if e = cs "latin-1" ∨ b = [] then return b else raise (.named "LookupError" ("unknown encoding: " ++ str e))
  os := o
  filemode n := cs (Zf.str (cs "m") ++ toString n)
  date := dateD
  from_ := fromD
def sayD (l : List T) : M DS Unit := ask "say" l [] jU
def declT (d : Decl) : T := joinWith 124 [joinWith 44 d.names, d.nargs.getD [45], joinWith 44 d.metavar, d.help, if d.group = true then [49] else [48]]
def twD (o : Os) : TW DS T T Int where
  split t := pv2 (if o.win = true then Path.splitNt (pa t) else Path.splitP (pa t))
  splitext t := pv2 (if o.win = true then Path.splitextN (pa t) else Path.splitextP (pa t))
  basename t := pvT (if o.win = true then Path.basenameNt (pa t) else Path.basenameP (pa t))
  isfile t := ask "isfile" [t] [] jB
  listdir t := ask "listdir" [t] [] fun j => (jList j).map jT
  getData t := ask "getdata" [t] [] jT
  toCode b n := ask "tocode" [b, n] [] jT
  stats t := ask "stats" [t] [] fun j => (inJ ((jList j).getD 0 .null), inJ ((jList j).getD 1 .null))
  pyc c m n := ask "pyc" [c] [m, n] jT
  isException _ := true
  errText e f := ask "errtext" [cs e.className, f] [] jT
  say := sayD
  sayErr l := ask "sayerr" l [] jU
  ofT t := t
  parse d l := ask "parse" (d :: l.map declT) [] fun j =>
    let g (k : String) := fld j k
    { list := jOpt jT (g "list"), test := jOpt jT (g "test"), encoding := jOpt jT (g "metadata_encoding"), create := jOpt (fun l => (jList l).map jT) (g "create"), extract := jOpt (fun l => (jT ((jList l).getD 0 .null), jT ((jList l).getD 1 .null))) (g "extract") }

/-- The object, and what its user holds: readers, writers and entries -/
structure Held where
  z : Zip := {}
  rd : List (Reader T) := []
  wr : List (Wr T) := []
  mine : List Nat := []
def onZ {α : Type} (m : Z DS α) : M (Held × DS) α := fun s => let r := m (s.1.z, s.2); (r.1, { s.1 with z := r.2.1 }, r.2.2)
/-- All entries that can be reached, each once -/
def Held.all (h : Held) : List Nat := (h.z.files ++ h.z.names.map (·.2) ++ h.mine ++ h.wr.map (·.ref)).foldl (fun l r => if l.contains r then l else l ++ [r]) []
def fpJ : Option FpO → Json | none => .null | some (.raw n) => toJson n | some (.tl t) => toJson [toJson t.fp, toJson t.offset]
def readJ (f : Reader T) : Json := toJson [extJ { f.ext with file := none }, on f.sh.file, toJson f.sh.pos, on f.sh.seekable]
def writeJ (al : List Nat) (z : Zip) (w0 : Wr T) : Json := let w := load w0 z; toJson [toJson (al.idxOf w.ref), toJson w.zip64, ot w.comp, toJson w.fsize, toJson w.csize, toJson w.crc, toJson w.closed]
def heldJ (h : Held) : Json :=
  let z := h.z; let al := h.all; let ix (r : Nat) := al.idxOf r
  toJson [fpJ z.fp, toJson z.passed, ot z.filename, toJson z.refCnt, toJson z.seekable, toJson z.writing, toJson z.allow64, toJson z.didModify, toJson z.debug, toJson (z.names.map fun p => toJson [toJson p.1, toJson (ix p.2)]), toJson (z.files.map ix), toJson z.compression, oi z.level, toJson z.mode, ot z.pwd,
    toJson z.comment, toJson z.strict, ot z.menc, toJson z.startDir, oi z.optimize, toJson (z.winTable.map fun p => [p.1, p.2]), toJson (al.map fun r => infoJ (z.obj r)), toJson (h.mine.map ix), toJson (h.rd.map readJ), toJson (h.wr.map (writeJ al z))]
def jPwd (j : Json) : Pwd := match j with | .null => .none_ | .bool b => .other b (if b = true then cs "str" else cs "int") | j => .bytes (jT j)
def keepRd (i : Nat) (enc : B → Json) (m : Nat → X (Shared × (Zip × DS)) T B) : M (Held × DS) Json := fun s => match s.1.rd[i]? with
  | none => (.ok .null, s)
  | some f => let r := m f.n (f.ext, f.sh, s.1.z, s.2); (r.1.map enc, { s.1 with z := r.2.2.2.1, rd := s.1.rd.set i { f with ext := r.2.1, sh := r.2.2.1 } }, r.2.2.2.2)
def keepWr (i : Nat) (m : M (Wr T × (Zip × DS)) Json) : M (Held × DS) Json := fun s => match s.1.wr[i]? with
  | none => (.ok .null, s)
  | some w => let r := m (w, s.1.z, s.2); (r.1, { s.1 with z := r.2.2.1, wr := s.1.wr.set i r.2.1 }, r.2.2.2)
def op (o : Os) (j : Json) : M (Held × DS) Json :=
  let W := zwD o; let V := twD o
  let l := jList j; let g (k : Nat) := l.getD k .null
  let t1 (t : T) : Json := toJson t
  let nm (h : Held) (j : Json) : Nm := match j.getNat?.toOption with | some i => .info (h.mine.getD i 0) | none => .name (jT j)
  let filt (j : Json) : Option (T → M DS Bool) := if jB j = true then some (fun p => ask "filter" [p] [] jB) else none
  let file (j : Json) : FileArg T := match j with | .null => .obj 1 | j => if (jT j).head? = some 80 then .like (jT j) else .name (jT j)
  do
  let h ← Wv.self_
  match (g 0).getStr?.toOption.getD "" with
  | "init" => onZ (nul (zInit W { file := file (g 1), mode := jT (g 2), compression := inJ (g 3), allow64 := jB (g 4), level := jOI (g 5), strict := jB (g 6), menc := jOpt jT (g 7) }))
  | "pyinit" => onZ (nul (pyInit W (file (g 1)) (jT (g 2)) (inJ (g 3)) (jB (g 4)) (inJ (g 5))))
  | "debug" => onZ (nul (Wv.set_ fun z => { z with debug := inJ (g 1) }))
  | "ignore" => onZ (nul (Wv.set_ fun z => { z with skipBad := jB (g 1) }))
  | "startdir" => onZ (nul (Wv.set_ fun z => { z with startDir := inJ (g 1) }))
  | "contents" => onZ (nul (realGet W))
  | "enter" => onZ (nul zEnter)
  | "exit" => onZ (nul (zExit W))
  | "del" => onZ (nul (zDel W))
  | "close" => onZ (nul (zClose W))
  | "repr" => onZ (mp t1 (zRepr W (cs "zipfile.ZipFile")))
  | "namelist" => onZ (mp (fun l => toJson l) namelist)
  | "infolist" => onZ (mp (fun l => toJson (l.map h.all.idxOf)) infolist)
  | "printdir" => onZ (nul (printdir fun t => if jB (g 1) = true then ask "out" [t] [] jU else sayD [t]))
  | "testzip" => onZ (mp ot (testzip W 2000))
  | "getinfo" => onZ (mp (fun r => toJson (h.all.idxOf r)) (getinfo (jT (g 1))))
  | "setpassword" => onZ (nul (setpassword (jPwd (g 1))))
  | "comment" => onZ (mp t1 getComment)
  | "setcomment" => onZ (nul (setComment W (match g 1 with | .str s => .inl (cs s) | j => .inr (jT j))))
  | "read" => onZ (mp t1 (zRead W 2000 (nm h (g 1)) (jPwd (g 2))))
  | "open" => do
    let r ← onZ (zOpen W (nm h (g 1)) (jT (g 2)) (jPwd (g 3)) (jB (g 4)))
    match r with
    | .rd f => Wv.set_ fun h => { h with rd := h.rd ++ [f] }
    | .wr w => Wv.set_ fun h => { h with wr := h.wr ++ [w] }
    return .null
  | "hread" => keepRd (nat (g 1)) t1 fun n => extRead (extOf W n) 2000 (jOI (g 2))
  | "hclose" => keepRd (nat (g 1)) (fun _ => .null) fun n => do extClose (extOf W n); return []
  | "wwrite" => keepWr (nat (g 1)) (mp (fun n => toJson n) (onArch (wrWrite (wrOf W) (.ok (jT (g 2))))))
  | "wclose" => keepWr (nat (g 1)) (nul (onArch (wrClose (wrOf W))))
  | "entry" => do
    let r ← onZ (newObj (jInfo (g 1)))
    Wv.set_ fun h => { h with mine := h.mine ++ [r] }
    return .null
  | "writecheck" => onZ (nul (writecheck W (h.mine.getD (nat (g 1)) 0)))
  | "writestr" => onZ (nul (writestr W (match nm h (g 1) with | .name t => .inl t | .info r => .inr r) (if jB (g 2) = true then .inl (jT (g 3)) else .inr (jT (g 3))) (jOI (g 4)) (jOI (g 5))))
  | "mkdir" => onZ (nul (zMkdir W (match g 1 with | .null => .other | j => match nm h j with | .name t => .name t | .info r => .info r) (inJ (g 2))))
  | "write" => onZ (nul (zWrite W 2000 (jT (g 1)) (jOpt jT (g 2)) (jOI (g 3)) (jOI (g 4))))
  | "winname" => onZ (mp t1 (winName (jT (g 1)) (nat (g 2))))
  | "extract" => onZ (mp ot (extract W 2000 (nm h (g 1)) (jOpt jT (g 2)) (jPwd (g 3))))
  | "extractall" => onZ (nul (extractall W 2000 (jOpt jT (g 1)) (jOpt (fun l => (jList l).map (nm h)) (g 2)) (jPwd (g 3))))
  | "endrecord" => onZ (nul (writeEnd W))
  | "fpclose" => onZ (nul (do match h.z.fp with | some f => fpclose W f | none => return ()))
  | "getcode" => onZ (mp (fun p => toJson [p.1, p.2]) (getCode V (jT (g 1)) (jT (g 2))))
  | "writepy" => onZ (nul (writepy W V (filt (g 3)) 40 (jT (g 1)) (jT (g 2))))
  | "main" => low (nul (main W V 2000 40))
  | _ => raise .modelFuel
def run (fn : String) (j : Json) : Except String Json := do
  let o : Os := if jB (fld j "win") = true then windows else posix
  let s : DS := { tape := jList (fld j "tape"), data := jT (fld j "data"), pos := nat (fld j "pos") }
  match fn with
  | "zm.seq" =>
    let r := seqC heldJ (op o) (jList (fld j "args")) ({}, s)
    return Json.mkObj [("ok", toJson [toJson r.1, toJson (r.2.log.map fun x => toJson [toJson x.1, toJson x.2.1, toJson x.2.2]), toJson r.2.data, toJson r.2.pos])]
  | f => throw s!"unknown fn {f}"
end PyLean.TextLibs.Zm
