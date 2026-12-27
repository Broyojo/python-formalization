import PyLean.TextLibs.Wv.Diff
import PyLean.TextLibs.Zf.Info
import PyLean.TextLibs.Zf.Rec
import PyLean.TextLibs.Zf.Comp
import PyLean.TextLibs.Zf.Wr

/-! `zf.*` difftest cases, see difftest/textlibs_zipfile.py. Each step outside is written to a log with its arguments and takes its outcome from a tape: a value, or an exception. The file is bytes and a place; a step of it can raise, or read less. -/

set_option linter.deprecated false
namespace PyLean.TextLibs.Zf

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli PyLean.TextLibs.Tb
open PyLean.TextLibs.Html (decRaise)
open PyLean.TextLibs.Wv (B outE nul mp inJ ot oi)

structure DS where
  tape : List Json := []
  log : List (String × List T × List Int) := []
  data : B := []
  pos : Nat := 0
def next (name : String) (a : List T) (i : List Int) : M DS Json := fun s =>
  let s' : DS := { s with tape := s.tape.tail, log := s.log ++ [(name, a, i)] }
  let j := s.tape.head?.getD (Json.mkObj [])
  match j.getObjVal? "raise" with
  | .ok e => (.error ((decRaise e).toOption.getD .modelFuel), s')
  | _ => (.ok j, s')
def ask {α : Type} (name : String) (a : List T) (i : List Int) (f : Json → α) : M DS α := do return f (fld (← next name a i) "v")
def jB (j : Json) : Bool := j.getBool?.toOption.getD false
def jU (_ : Json) : Unit := ()
def jIs (j : Json) : List Int := (jList j).map inJ
def jOI (j : Json) : Option Int := jOpt inJ j
def isOs (e : PyExc) : Bool := ["OSError", "FileNotFoundError", "PermissionError"].contains e.className
/-- `mem`, with the tape and the log -/
def fileF (disk : Bool) : Fp DS where
  read n := do
    let j ← next "read" [] [n]
    fun s => match (mem disk).read n ⟨s.data, s.pos⟩ with
      | (r, m) => match (fld j "cut").getNat?.toOption with
        | none => (r, { s with pos := m.pos })
        | some k => (r.map (·.take k), { s with pos := s.pos + min k (m.pos - s.pos) })
  seek p w := do
    let _ ← next "seek" [] (p :: w.toList)
    fun s => match (mem disk).seek p w ⟨s.data, s.pos⟩ with | (r, m) => (r, { s with pos := m.pos })
  tell := do
    let _ ← next "tell" [] []
    fun s => (.ok s.pos, s)
  isOS := isOs
  os_os _ := by simp [isOs, PyExc.className]
  bad_os _ := by simp [isOs, PyExc.className]

def jInfo (j : Json) : Info :=
  let l := jList j; let g (i : Nat) := l.getD i .null; let i (k : Nat) := inJ (g k)
  { orig := jT (g 0), name := jT (g 1), date := jIs (g 2), ctype := i 3, level := jOI (g 4), comment := jT (g 5), extra := jT (g 6), csys := i 7, cver := i 8, ever := i 9, reserved := i 10, flags := i 11, volume := i 12, iattr := i 13, eattr := i 14,
    headerOffset := jOI (g 15), crc := jOI (g 16), csize := i 17, fsize := i 18, rawTime := jOI (g 19), endOffset := jOI (g 20) }
def infoJ (z : Info) : Json := toJson [toJson z.orig, toJson z.name, toJson z.date, toJson z.ctype, oi z.level, toJson z.comment, toJson z.extra, toJson z.csys, toJson z.cver, toJson z.ever, toJson z.reserved, toJson z.flags, toJson z.volume, toJson z.iattr, toJson z.eattr,
  oi z.headerOffset, oi z.crc, toJson z.csize, toJson z.fsize, oi z.rawTime, oi z.endOffset]
def exJ (e : Extra) : Json := toJson [toJson e.val, oi e.id]
def endJ (e : End) : Json := toJson [toJson e.sig, toJson e.disk, toJson e.start, toJson e.here, toJson e.total, toJson e.size, toJson e.offset, toJson e.clen, toJson e.comment, toJson e.loc]
def makeJ : Make → String × List Int × List Bool
  | .compressobj l w => ("compressobj", [l, 8, w], []) | .decompressobj w => ("decompressobj", [w], []) | .bz2Comp l => ("bz2comp", l.toList, []) | .bz2Decomp => ("bz2decomp", [], []) | .lzmaComp => ("lzmacomp", [], []) | .lzmaDecomp => ("lzmadecomp", [], [])
  | .zstdComp l => ("zstdcomp", l.toList, []) | .zstdDecomp => ("zstddecomp", [], [])
def makeD (m : Make) : M DS T := ask (makeJ m).1 [] (makeJ m).2.1 jT
def lzW : Lzma DS T T where
  encProps := ask "enc" [] [] jT
  decProps p := ask "dec" [p] [] jT
  comp f := ask "comp" [f] [] jT
  decomp f := ask "decomp" [f] [] jT
  compress o d := ask "compress" [o, d] [] jT
  flush o := ask "flush" [o] [] jT
  decompress o d n := ask "decompress" [o, d] [n] jT
  eof o := ask "eof" [o] [] jB
  needsInput o := ask "needs" [o] [] jB
def fromD : FromW DS T Int where
  isPathLike p := p.head? = some 80
  fspath p := ask "fspath" [p] [] jT
  stat p := ask "stat" [p] [] fun j => ((((jIs j).getD 0 0).toNat, (jIs j).getD 1 0, (jIs j).getD 2 0) : Nat × Int × Int)
  localtime t := ask "localtime" [] [t] jIs
  text p := p
  dropDrive t := ask "splitdrive" [t] [] jT
  normpath t := ask "normpath" [t] [] jT
def dateD : DateW DS Int where
  epoch := ask "epoch" [] [] (jOpt jT)
  int t := ask "int" [t] [] inJ
  gmtime n := ask "gmtime" [] [n] jIs
  now := ask "now" [] [] inJ
  localtime n := ask "localtime" [] [n] jIs
/-- `binascii.crc32(d, x)` -/
def crc32 (d : B) (x : Int) : Int := ((d.foldl (fun r b => crcByte crcTable b r) (x.toNat ^^^ 0xffffffff)) ^^^ 0xffffffff : Nat)
def shD : ShW DS := { fileF false with enter := ask "enter" [] [] jU, exit := ask "exit" [] [] jU, writing := ask "writing" [] [] jB, onClose := ask "close" [] [] jU }
def extD : ExtW DS T where
  read := (fileF false).read
  seek := (fileF false).seek
  tell := (fileF false).tell
  seekable := ask "seekable" [] [] jB
  close := ask "close" [] [] jU
  isAttr e := e.className == "AttributeError"
  isType e := e.className == "TypeError"
  crc := crc32
  mods := {}
  make := makeD
  tail o := ask "tail" [o] [] jT
  decompress o d n := ask "decompress" [o, d] n.toList jT
  deof o := ask "eof" [o] [] jB
  dflush o := ask "flush" [o] [] jT
  needs o := ask "needs" [o] [] jB
def wrD : WrW DS T where
  write p d := ask "write" [[p], d] [] jU
  seek p o := (fileF false).seek o none
  tell p := (fileF false).tell
  mods := {}
  make := makeD
  compress o d := ask "compress" [o, d] [] jT
  flush o := ask "flush" [o] [] jT
  crc := crc32
def on (n : Option Nat) : Json := match n with | some n => toJson n | none => .null
def extJ (z : Ext T) : Json := toJson [on z.file, toJson z.closed, ot z.pwd, toJson z.closeFile, toJson z.ctype, toJson z.cleft, toJson z.left, ot z.dec, toJson z.eof, toJson z.buf, toJson z.off, ot z.newlines, toJson z.mode, toJson z.name, oi z.ecrc, oi z.rcrc, toJson z.seekable,
  match z.place with | some (a, b, c) => toJson [a, b, c] | none => .null, match z.crc0 with | some (a, b) => toJson [toJson a, oi b] | none => .null, match z.decr with | some (_, k) => toJson [k.k0, k.k1, k.k2] | none => .null]
def wrObjJ (z : Wr T) : Json := toJson [toJson z.ref, infoJ z.info, toJson z.zf, toJson z.zip64, ot z.comp, toJson z.fsize, toJson z.csize, toJson z.crc, toJson z.closed, (match z.fp with | some n => toJson n | none => .null), toJson z.startDir, toJson z.files, toJson (z.names.map fun p => toJson [toJson p.1, toJson p.2]), toJson z.writing]
def jb (b : Bool) : Json := toJson b
def extOp (j : Json) : M (Ext T × DS) Json :=
  let l := jList j; let g (k : Nat) := l.getD k .null
  let by_ := fun b : B => toJson b
  match (g 0).getStr?.toOption.getD "" with
  | "init" => nul (extInit extD 1 (jT (g 1)) (jInfo (g 2)) (jOpt jT (g 3)) (jB (g 4)))
  | "read" => mp by_ (extRead extD 2000 (jOI (g 1)))
  | "read1" => mp by_ (extRead1 extD 2000 (jOI (g 1)))
  | "peek" => mp by_ (extPeek extD 2000 (inJ (g 1)))
  | "readline" => mp by_ (extReadline (fun n => Wv.low (ask "line" [] [n] jT)) (inJ (g 1)))
  | "seek" => mp (fun n => toJson n) (extSeek extD 2000 (inJ (g 1)) (inJ (g 2)))
  | "tell" => mp (fun n => toJson n) extTell
  | "close" => nul (extClose extD)
  | "readable" => mp jb readable
  | "seekable" => mp jb isSeekable
  | "repr" => do let z ← Wv.self_; return toJson (extRepr (cs "zipfile.ZipExtFile") z)
  | "step" => mp by_ (readStep extD (inJ (g 1)))
  | "read2" => mp by_ (read2 extD (inJ (g 1)))
  | "crc" => nul (updateCrc extD (jT (g 1)))
  | _ => raise .modelFuel
def wrOp (a : Nat × Arch) (i : Nat × Info) (j : Json) : M (Wr T × DS) Json :=
  let l := jList j; let g (k : Nat) := l.getD k .null
  match (g 0).getStr?.toOption.getD "" with
  | "init" => nul (wrInit wrD a i (jB (g 1)))
  | "write" => mp (fun n => toJson n) (wrWrite wrD (match g 1 with | .null => .error (.typeError "memoryview: a bytes-like object is required, not 'str'") | b => .ok (jT b)))
  | "set" => nul (Wv.set_ fun z => { z with fsize := inJ (g 1), csize := inJ (g 2) })
  | "close" => nul (wrClose wrD)
  | "file" => mp (fun (p : Option Nat) => match p with | some n => toJson n | none => .null) wrFile
  | "name" => mp (fun t => toJson t) wrName
  | "mode" => mp (fun t => toJson t) wrMode
  | "writable" => mp jb wrWritable
  | _ => raise .modelFuel
def shOp (j : Json) : M (Shared × DS) Json :=
  let l := jList j; let g (k : Nat) := inJ (l.getD k .null)
  match (l.getD 0 .null).getStr?.toOption.getD "" with
  | "init" => nul (shInit (fun f => ask "look" [[f]] [] fun j => (inJ j).toNat) 1 (g 1) 2 3 4)
  | "read" => mp (fun b => toJson b) (shRead shD (g 1))
  | "seek" => mp (fun n => toJson n) (shSeek shD (g 1) (g 2))
  | "tell" => mp (fun n => toJson n) shTell
  | "close" => nul (shClose shD)
  | _ => raise .modelFuel
def tlOp (j : Json) : M (Tl × DS) Json :=
  let l := jList j
  match (l.getD 0 .null).getStr?.toOption.getD "" with
  | "init" => nul (tlInit (inJ (l.getD 1 .null)).toNat)
  | "write" => mp (fun n => toJson n) (tlWrite (fun f d => ask "write" [[f], d] [] inJ) (jT (l.getD 1 .null)))
  | "tell" => mp (fun n => toJson n) tlTell
  | "flush" => nul (tlFlush fun f => ask "flush" [[f]] [] jU)
  | "close" => nul (tlClose fun f => ask "close" [[f]] [] jU)
  | _ => raise .modelFuel
/-- Calls one after the other over an object: each outcome, and the object after it -/
def seqC {C : Type} (enc : C → Json) (f : Json → M (C × DS) Json) : List Json → C × DS → List Json × DS
  | [], s => ([], s.2)
  | j :: r, s =>
    let x := f j s
    let y := seqC enc f r x.2
    (toJson [outE id x.1, enc x.2.1] :: y.1, y.2)
def run (fn : String) (j : Json) : Except String Json := do
  let a := jList (fld j "args")
  let g (i : Nat) := a.getD i .null
  let o : Os := ⟨inJ (fld j "sep") |>.toNat, (fld j "alt").getNat?.toOption, jB (fld j "win")⟩
  let s : DS := { tape := jList (fld j "tape"), data := jT (fld j "data"), pos := (fld j "pos").getNat?.toOption.getD 0 }
  let ok (x : Json) : Except String Json := return Json.mkObj [("ok", x)]
  let logJ (s : DS) : Json := toJson [toJson (s.log.map fun x => toJson [toJson x.1, toJson x.2.1, toJson x.2.2]), toJson s.pos]
  let plain (m : M DS Json) := let r := m s; ok (toJson [outE id r.1, logJ r.2])
  let onInfo (z : Info) (m : M (Info × DS) Json) := let r := m (z, s); ok (toJson [outE id r.1, infoJ r.2.1, logJ r.2.2])
  let oneC {C : Type} (enc : C → Json) (c : C) (f : Json → M (C × DS) Json) := let r := seqC enc f a (c, s); ok (toJson [toJson r.1, logJ r.2])
  match (fn.drop 3).toString with
  | "sanitize" => ok (toJson (sanitize o (jT (g 0))))
  | "readone" => let r := readOne (jT (g 0)); ok (toJson [exJ r.1, toJson r.2])
  | "split" => ok (toJson ((split (jT (g 0))).map exJ))
  | "strip" => ok (toJson (strip (jT (g 0)) (jIs (g 1))))
  | "init" => onInfo (jInfo (g 0)) (nul (initInfo o (jT (g 1)) (jIs (g 2))))
  | "level" => onInfo (jInfo (g 0)) (do let l ← getLevel; setLevel (jOI (g 1)); return oi l)
  | "isdir" => ok (toJson (isDir o (jInfo (g 0))))
  | "repr" => ok (toJson (reprInfo o (jT (g 1)) (fun n => cs (str (cs "m") ++ toString n)) (jInfo (g 0))))
  | "header" => onInfo (jInfo (g 0)) (mp (fun b => toJson b) (fileHeader ((g 1).getBool?.toOption)))
  | "encname" => return match encodeName (jInfo (g 0)) with | .ok (b, f) => Json.mkObj [("ok", toJson [toJson b, toJson f])] | .error e => Json.mkObj [("exc", toJson e.className), ("msg", toJson e.message)]
  | "decode" => onInfo (jInfo (g 0)) (nul (decodeExtra o (fun t => ask "warn" [t] [] jU) (inJ (g 1))))
  | "fromfile" => plain (mp infoJ (fromFile o fromD (jT (g 0)) (jOpt jT (g 1)) (jB (g 2))))
  | "forarchive" => onInfo (jInfo (g 0)) (nul (forArchive dateD (inJ (g 1)) (jOI (g 2))))
  | "endrec" => plain (mp (fun e => match e with | some e => endJ e | none => .null) (endRecData (fileF (jB (g 0)))))
  | "end64" => plain (mp endJ (endRec64 (fileF (jB (g 0))) (inJ (g 1)) (endOf (jT (g 2)) (jT (g 3)) (inJ (g 1)))))
  | "prepended" => plain (mp (fun p => toJson [p.1, p.2]) (handlePrepended (fun t l => ask "print" [t] l jU) (endOf (jT (g 0)) [] (inJ (g 1))) (inJ (g 2))))
  | "checkzip" => plain (mp (fun b => toJson b) (checkZip (fun t l => ask "print" [t] l jU) (fileF (jB (g 0)))))
  | "iszipfile" => plain (mp (fun b => toJson b) (isZipfile (fun t l => ask "print" [t] l jU) { fileF (jB (g 0)) with
      hasRead := return jB (g 1), openRb := ask "open" [] [] jU, close := ask "close" [] [] jU, isBad := fun e => e.className == "BadZipFile", bad_bad := fun _ => rfl }))
  | "decrypt" =>
    let ((t, k), _) := newDecrypter (if jB (g 0) = true then some crcTable else none) (jT (g 1))
    let r := (jList (g 2)).foldl (fun (p : List Json × Keys) d => let (x, k) := decrypt t p.2 (jT d); (p.1 ++ [toJson x], k)) ([], k)
    ok (toJson r.1)
  | "gencrc" => ok (toJson (genCrc (inJ (g 0)).toNat))
  | "check" | "compressor" | "decompressor" =>
    let m : Mods := ⟨jB (g 1), jB (g 2), jB (g 3), jB (g 4)⟩
    let c := inJ (g 0)
    let r : M DS Json := match (fn.drop 3).toString with
      | "check" => nul (Wv.lift (checkCompression m c))
      | "compressor" => mp ot (getCompressor m makeD c (jOI (g 5)))
      | _ => mp ot (getDecompressor compressorNames m makeD c)
    plain r
  | "lzcomp" => oneC ot none fun j => match (j.getArrVal? 0).toOption.bind (·.getStr?.toOption) with
      | some "compress" => mp (fun b => toJson b) (lzCompress lzW (jT ((jList j).getD 1 .null)))
      | some "init" => nul lzInit
      | _ => mp (fun b => toJson b) (lzFlush lzW)
  | "lzdec" => oneC (fun d : Dec T => toJson [ot d.obj, ot d.rest, toJson d.eof]) ⟨none, some [], false⟩ fun j => match (j.getArrVal? 0).toOption.bind (·.getStr?.toOption) with
      | some "decompress" => mp (fun b => toJson b) (decDecompress lzW (jT ((jList j).getD 1 .null)) (inJ ((jList j).getD 2 .null)))
      | some "init" => nul decInit
      | _ => mp (fun b => toJson b) (decNeeds lzW)
  | "shared" => oneC (fun (z : Shared) => toJson [on z.file, toJson z.pos, toJson z.close, toJson z.lock, toJson z.writing, on z.seekable]) ⟨none, 0, 0, 0, 0, none⟩ shOp
  | "tellable" => oneC (fun (z : Tl) => toJson [toJson z.fp, toJson z.offset]) ⟨0, 0⟩ tlOp
  | "ext" => oneC extJ {} extOp
  | "wr" => 
    let nm := (jList (fld j "names")).map fun p => (jT ((jList p).getD 0 .null), (inJ ((jList p).getD 1 .null)).toNat)
    oneC wrObjJ { info := {}, fp := none, startDir := 0, writing := false } (wrOp (8, ⟨(fld j "fp").getNat?.toOption, 7, (jList (fld j "files")).map fun n => (inJ n).toNat, nm, true⟩) (9, jInfo (fld j "info")))
  | f => throw s!"unknown fn zf.{f}"
end PyLean.TextLibs.Zf
