import PyLean.TextLibs.Gz.Diff
import PyLean.TextLibs.DifflibBytes
import PyLean.TextLibs.Ta.Stream
import PyLean.TextLibs.Ta.State

/-! `tar.*` difftest cases, see difftest/textlibs_tar.py. Each step outside is written to a log with its arguments and takes its outcome from a tape. After each call come its outcome and all attributes of the objects. -/

set_option linter.deprecated false
namespace PyLean.TextLibs.Ta

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli PyLean.TextLibs.Tb PyLean.TextLibs.Zf
open PyLean.TextLibs.Wv (B outE nul mp inJ ot oi low lift set_)
open PyLean.TextLibs.Gz (nat t1 i1 b1)

/-- `ascii`, `strict`, with the exact texts -/
def asciiD : Codec where
  enc s := match s.findIdx? (128 ≤ ·) with
    | none => .ok s
    | some k => .error (PyLean.TextLibs.Difflib.encodeErr (s.getD k 0) k (k + ((s.drop k).takeWhile (128 ≤ ·)).length))
  dec b := match b.findIdx? (128 ≤ ·) with
    | none => .ok b
    | some k => .error (.named "UnicodeDecodeError" s!"'ascii' codec can't decode byte 0x{PyLean.TextLibs.Difflib.hexN 2 (b.getD k 0)} in position {k}: ordinal not in range(128)")
def codecOf (j : Json) : Codec := match nat j with
  | 0 => { enc := fun s => UnicodeObj.utf8Encode s .surrogateescape, dec := fun b => UnicodeObj.utf8Decode b .surrogateescape }
  | 1 => { enc := fun s => UnicodeObj.utf8Encode s .strict, dec := fun b => UnicodeObj.utf8Decode b .strict }
  | _ => asciiD
def jNum (j : Json) : Num := match j with | .null => .none | j => match j.getObjVal? "f" with | .ok n => .float (Binary64.F64.ofBits (nat n)) | _ => .int (inJ j)
def osD (binary : Bool) : OsW DS Nat where
  openF n f m := ask "os.open" [[n]] [f, m] inJ
  close f := ask "os.close" [] [f] jU
  read f n := ask "os.read" [] [f, n] jT
  write f b := ask "os.write" [b] [f] inJ
  rdonly := 0
  wronly := 1
  creat := 64
  trunc := 512
  binary := if binary = true then some 32768 else none
def fwD : FW DS Nat where
  read f n := ask "fread" [[f]] [n] jT
  close f := ask "fclose" [[f]] [] jU
def swD : SW DS Nat where
  seekable f := ask "seekable" [[f]] [] jB
  seek f n := ask "fseek" [[f]] [n] jU
  read f n := ask "fread" [[f]] [n] jT
def isErr (c : T) (e : PyExc) : Bool :=
  let n := e.className
  if c = cs "zlib.error" then n == "error" else if c = cs "lzma.LZMAError" then n == "LZMAError" else if c = cs "zstd.ZstdError" then n == "ZstdError" else if c = cs "OSError" then n == "OSError" else n == "ImportError"
def stD : StW DS Nat T Nat := { fwD with
  openF := fun n m => ask "open" [on' n, m] [] nat
  write := fun f b => ask "write" [[f], b] [] jU
  fspath := fun n => ask "fspath" [[n]] [] jT
  imp := fun m => ask "import" [m] [] jU
  make := fun c a => ask "make" [c] (a.flatMap fun n => match n with | some n => [1, n] | none => [0]) jT
  decompress := fun d c n => ask "decompress" [d, c] [n] jT
  tail := fun d => ask "tail" [d] [] jT
  needs := fun d => ask "needs" [d] [] jB
  compress := fun d b => ask "compress" [d, b] [] jT
  flush := fun d => ask "flush" [d] [] jT
  crc32 := crc32
  isA := isErr
  time := ask "time" [] [] jNum
  fuel := 500 }
where on' (o : Option Nat) : T := match o with | some n => [n] | none => []
def cwD : CopyW DS where
  read n := ask "fread" [[1]] [n] jT
  write b := ask "write" [[2], b] [] jU
  copyAll n := ask "copyall" [[1], [2]] [n] jU
def owD : OutW DS T where
  encoding := ask "encoding" [] [] (jOpt jT)
  encode t e h := ask "encode" [t, e, cs h] [] jT
  decode b e := ask "decode" [b, e] [] jT
  print t e := ask "print" [t, cs e] [] jU

/-- An attribute that is not set, which is not None -/
def unset : Json := "unset"
def os' {α : Type} [ToJson α] (o : Option α) : Json := match o with | some v => toJson v | none => unset
structure Held where
  ll : Llf := none
  px : Prox Nat := ⟨0, [], none⟩
  ff : Fif Nat T := ⟨0, 0, 0, 0, [], true, 0, []⟩
  st : Stm Nat T Nat := {}
def pxJ (p : Prox Nat) : Json := toJson [toJson p.fileobj, toJson p.buf, os' p.over]
def blkI (b : Blk) : List Int := [if b.data = true then 1 else 0, b.start, b.stop] ++ (match b.at_ with | some n => [1, n] | none => [0])
def ffJ (f : Fif Nat T) : Json := toJson [toJson f.fileobj, toJson f.offset, toJson f.size, toJson f.position, toJson f.name, toJson f.closed, toJson f.index, toJson (f.map.map blkI)]
def ob' (o : Option Bool) : Json := match o with | some b => toJson b | none => .null
def stJ (s : Stm Nat T Nat) : Json := toJson [os' s.ext, os' s.name, os' s.mode, os' s.comptype, match s.fileobj with | none => unset | some (.file f) => toJson f | some (.proxy p) => pxJ p, os' s.bufsize, os' s.buf, os' s.pos, os' s.closed, toJson s.zlib, os' s.crc, os' s.exc, os' s.cmp]
def heldJ (h : Held) : Json := toJson [os' h.ll, pxJ h.px, ffJ h.ff, stJ h.st]
section
variable {α : Type}
def onL (m : M (Llf × DS) α) : M (Held × DS) α := fun s => let r := m (s.1.ll, s.2); (r.1, { s.1 with ll := r.2.1 }, r.2.2)
def onP (m : M (Prox Nat × DS) α) : M (Held × DS) α := fun s => let r := m (s.1.px, s.2); (r.1, { s.1 with px := r.2.1 }, r.2.2)
def onF (m : FM DS Nat T α) : M (Held × DS) α := fun s => let r := m (s.1.ff, s.2); (r.1, { s.1 with ff := r.2.1 }, r.2.2)
def onS (m : SM DS Nat T Nat α) : M (Held × DS) α := fun s => let r := m (s.1.st, s.2); (r.1, { s.1 with st := r.2.1 }, r.2.2)
end
def jMap (j : Json) : Option (List (Int × Int)) := jOpt (fun j => (jList j).map fun p => ((jIs p).getD 0 0, (jIs p).getD 1 0)) j
def errJ (e : FErr T) : Json := toJson [toJson e.cls, toJson e.tarinfo, ot e.path, toJson e.msg]
def op (j : Json) : M (Held × DS) Json := do
  let l := jList j; let g (k : Nat) := l.getD k .null; let i (k : Nat) := inJ (g k)
  match (g 0).getStr?.toOption.getD "" with
  | "stn" => lift ((stn (codecOf (g 1)) (jOpt jT (g 2)) (nat (g 3))).map t1)
  | "nts" => lift ((nts (codecOf (g 1)) (jT (g 2))).map t1)
  | "nti" => lift ((nti (jT (g 1))).map i1)
  | "itn" => lift ((itnObj (jNum (g 1)) (nat (g 2)) (i 3)).map fun x => toJson [toJson x.1, toJson x.2])
  | "chksums" => lift ((calcChksums (jT (g 1))).map fun x => toJson [x.1, x.2])
  | "copy" => low (nul (copyfileobj cwD (fun m => if nat (g 3) = 0 then .named "OSError" m else .named "ReadError" m) (jOI (g 1)) (jOI (g 2))))
  | "saferead" => low (mp t1 (safeRead cwD.read (i 1)))
  | "print" => low (nul (safePrint owD (jT (g 1))))
  | "err" => let n := jT (g 2); let p := jT (g 3); return errJ (match nat (g 1) with | 0 => absPathErr n n | 1 => outsideErr n n p | 2 => specialErr n n | 3 => absLinkErr n n | 4 => linkOutErr n n p | _ => fallbackErr n n p)
  | "llinit" => onL (nul (llInit (osD (jB (g 3))) (nat (g 1)) (jT (g 2))))
  | "llclose" => onL (nul (llClose (osD true)))
  | "llread" => onL (mp t1 (llRead (osD true) (i 1)))
  | "llwrite" => onL (nul (llWrite (osD true) (jT (g 1))))
  | "pxinit" => do let p ← low (pxInit fwD (nat (g 1))); onP (set_ fun _ => p); return .null
  | "pxread" => onP (mp t1 (pxCall fwD (i 1)))
  | "pxtype" => onP (mp t1 pxType)
  | "pxclose" => onP (nul (pxClose fwD))
  | "ffinit" => onF (nul (set_ fun _ => fifInit (nat (g 1)) (i 2) (i 3) (jT (g 4)) (jMap (g 5))))
  | "ffread" => onF (mp t1 (fifRead swD (jOI (g 1))))
  | "ffinto" => onF (mp (fun x => toJson [toJson x.1, toJson x.2]) (fifInto swD (jT (g 1))))
  | "ffseek" => onF (mp i1 (fifSeek (i 1) (i 2)))
  | "fftell" => onF (mp i1 fifTell)
  | "ffseekable" => onF (mp b1 (fifSeekable swD))
  | "ffclose" => onF (nul fifClose)
  | "ffflush" => onF (nul fifFlush)
  | "ffmode" => onF (mp t1 fifMode)
  | "ffreadable" => onF (mp b1 fifReadable)
  | "ffwritable" => onF (mp b1 fifWritable)
  | "ex" => low (nul (exInit (fun f => ask "buffered" [f.name] ([(f.fileobj : Int), f.offset, f.size, f.position, if f.closed = true then 1 else 0, f.index] ++ f.map.flatMap blkI) jU) (nat (g 1)) (i 2) (i 3) (jT (g 4)) (jMap (g 5))))
  | "init" => onS (nul (stInit stD { name := (jOI (g 1)).map Int.toNat, mode := jT (g 2), comptype := jT (g 3), fileobj := (jOI (g 4)).map Int.toNat, bufsize := i 5, level := jOI (g 6), preset := jOI (g 7), mtime := jNum (g 8) }))
  | "write" => onS (nul (stWrite stD (jT (g 1))))
  | "rawwrite" => onS (nul (writeRaw stD (jT (g 1))))
  | "close" => onS (nul (stClose stD))
  | "del" => onS (nul (stDel stD))
  | "read" => onS (mp t1 (stRead stD (jOI (g 1))))
  | "readin" => onS (mp t1 (readIn stD (i 1)))
  | "rawread" => onS (mp t1 (readRaw stD (i 1)))
  | "readgz" => onS (nul (initReadGz stD))
  | "writegz" => onS (nul (initWriteGz stD (jOI (g 1)) (jNum (g 2))))
  | "tell" => onS (mp i1 stTell)
  | "seek" => onS (mp i1 (stSeek stD (i 1)))
  | _ => raise .modelFuel
def run (fn : String) (j : Json) : Except String Json := do
  let s : DS := { tape := jList (fld j "tape") }
  match fn with
  | "tar.seq" =>
    let r := seqC heldJ op (jList (fld j "args")) ({}, s)
    return Json.mkObj [("ok", toJson [toJson r.1, toJson (r.2.log.map fun x => toJson [toJson x.1, toJson x.2.1, toJson x.2.2])])]
  | f => throw s!"unknown fn {f}"
end PyLean.TextLibs.Ta
