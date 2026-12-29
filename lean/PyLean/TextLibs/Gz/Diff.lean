import PyLean.TextLibs.Zf.Diff
import PyLean.TextLibs.Gz.File
import PyLean.TextLibs.Zm.Put
import PyLean.TextLibs.ReApi

/-! `gz.*` difftest cases, see difftest/textlibs_gzip.py. Each step outside is written to a log with its arguments and takes its outcome from a tape. A step of a buffer has with its outcome the pieces that it gives to `_write_raw` of the object. After each call the objects are compared with all their attributes. -/

set_option linter.deprecated false
namespace PyLean.TextLibs.Gz

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli PyLean.TextLibs.Tb PyLean.TextLibs.Zf
open PyLean.TextLibs.Wv (B outE nul mp inJ ot oi low within lift)

def nat (j : Json) : Nat := (inJ j).toNat
def jName (j : Json) : Name := match j.getObjVal? "s", j.getObjVal? "b" with | .ok t, _ => .str (jT t) | _, .ok b => .bytes (jT b) | _, _ => .obj (nat j)
def nameJ : Name → Json | .str t => Json.mkObj [("s", toJson t)] | .bytes t => Json.mkObj [("b", toJson t)] | .obj n => toJson n
def jTm (j : Json) : Tm := match j.getObjVal? "f" with | .ok n => .float (Binary64.F64.ofBits (nat n)) | _ => .int (inJ j)
def tmJ : Tm → Json | .int n => toJson n | .float x => Json.mkObj [("f", toJson x.bits)]
def nameT : Name → T | .str t => 115 :: t | .bytes t => 98 :: t | .obj n => [111, n]
def on (o : Option Nat) : Json := match o with | some n => toJson n | none => .null
def onT (o : Option Nat) : T := match o with | some n => [n] | none => []
def rwD : RW DS T where
  fread f n := ask "fread" [[f]] [n] jT
  fseek f n := ask "fseek" [[f]] [n] inJ
  newDec := ask "newdec" [] [] jT
  deof o := ask "eof" [o] [] jB
  needs o := ask "needs" [o] [] jB
  unused o := ask "unused" [o] [] jT
  decompress o d n := ask "decompress" [o, d] [n] jT
  crc32 := crc32
  repr := PyLean.TextLibs.Re.bytesRepr
  fuel := 500
def gw0 : GW DS T where
  write f d := ask "write" [[f], d] [] jU
  fflush f := ask "fflush" [[f]] [] jU
  close f := ask "fclose" [[f]] [] jU
  fileno f := ask "fileno" [[f]] [] inJ
  nameOf f := ask "name" [[f]] [] jName
  modeOf f := ask "mode" [[f]] [] fun j => match j with | .str _ => .error (.named "AttributeError" "'int' object has no attribute 'startswith'") | j => .ok (jT j)
  reprOf f := match f with | none => return cs "None" | some f => ask "repr" [[f]] [] jT
  openF n m := ask "open" [nameT n, m] [] nat
  fspath n := match n with | .obj k => ask "fspath" [[k]] [] jName | n => return n
  basename t := ((t.reverse).takeWhile (· ≠ 47)).reverse
  newReader _ := return 0
  newWriter _ := return 0
  bflush _ := return ()
  bclose _ := return ()
  bclosed _ := return false
  bwrite _ _ := return 0
  bread _ _ := return []
  bread1 _ _ := return []
  bpeek _ _ := return []
  binto _ _ := return 0
  binto1 _ _ := return 0
  bseek _ _ _ := return 0
  bline _ _ := return []
  bmtime _ := return none
  ident := 48879
  cobj n := ask "compressobj" [] [n] jT
  comp o d := ask "compress" [o, d] [] jT
  cflush o m := ask "cflush" [o] m.toList jT
  crc32 := crc32
  now := ask "now" [] [] jTm
  warnMode := ask "warn" [cs "mode"] [] jU
  warnOpen := ask "warn" [cs "unclosed"] [] jU
  unraisable e := ask "unraisable" [cs e.className, cs e.message] [] jU
/-- A step of a buffer: the pieces of `raw` go to `_write_raw`, then its outcome -/
def buf {α : Type} (n : String) (a : List T) (i : List Int) (f : Json → α) : H DS T α := do
  let j ← low (next n a i)
  for p in jList (fld j "raw") do
    let _ ← writeRaw gw0 (.ok (jT p))
  return f (fld j "v")
def gwD : GW DS T := { gw0 with
  newReader := fun f => do
    let ((), _) ← low (within ({} : Rd T) (rdInit rwD f))
    buf "newreader" [[f]] [] nat
  newWriter := fun n => buf "newwriter" [] [n] nat
  bflush := fun b => buf "bflush" [[b]] [] jU
  bclose := fun b => buf "bclose" [[b]] [] jU
  bclosed := fun b => buf "bclosed" [[b]] [] jB
  bwrite := fun b d => match d with | .ok d => buf "bwrite" [[b], d] [] inJ | .error e => raise e
  bread := fun b n => buf "bread" [[b]] [n] jT
  bread1 := fun b n => buf "bread1" [[b]] [n] jT
  bpeek := fun b n => buf "bpeek" [[b]] [n] jT
  binto := fun b n => buf "binto" [[b]] [n] inJ
  binto1 := fun b n => buf "binto1" [[b]] [n] inJ
  bseek := fun b n w => buf "bseek" [[b]] [n, w] inJ
  bline := fun b n => buf "bline" [[b]] [n] jT
  bmtime := fun b => buf "bmtime" [[b]] [] jOI }
def twD : TextW DS T where
  encoding e := ask "encoding" (e.toList) [] jT
  wrap _ e r n := ask "wrap" [e, (r.map (1 :: ·)).getD [], (n.map (1 :: ·)).getD []] [] nat
open PyLean.TextLibs.Zm (joinWith) in
def optT (o : Opt) : T := joinWith 124 [joinWith 44 o.names, o.action, o.nargs, joinWith 44 o.default, o.metavar, o.help, if o.group = true then [49] else [48]]
def mwD : MW DS where
  parse d l := ask "parse" (d :: l.map optT) [] fun j => { fast := jB (fld j "fast"), best := jB (fld j "best"), decompress := jB (fld j "decompress"), args := (jList (fld j "args")).map jT }
  read f n := ask "fread" [[f]] [n] jT

structure Held where
  rd : Rd T := {}
  gz : Gz T := {}
  wbs : Wbs := {}
def padJ (p : Pad) : Json := toJson [ot p.buffer, toJson p.length, toJson p.file, oi p.at_]
def rdJ (r : Rd T) : Json := toJson [padJ r.fp, toJson r.eof, toJson r.pos, toJson r.size, ot r.dec, toJson r.fresh, oi r.mtime, oi r.crc, oi r.ssize]
def gzJ (g : Gz T) : Json := toJson [ot g.mode, on g.fileobj, on g.buffer, on g.my, (g.name.map nameJ).getD .null, oi g.crc, oi g.size, oi g.offset, ot g.compress,
  match g.wmtime with | none => .null | some none => .str "none" | some (some t) => tmJ t, oi g.bufsize]
def heldJ (h : Held) : Json := toJson [rdJ h.rd, gzJ h.gz, toJson h.wbs.ref]
def onR {α : Type} (m : M (Rd T × DS) α) : M (Held × DS) α := fun s => let r := m (s.1.rd, s.2); (r.1, { s.1 with rd := r.2.1 }, r.2.2)
def onG {α : Type} (m : M (Gz T × DS) α) : M (Held × DS) α := fun s => let r := m (s.1.gz, s.2); (r.1, { s.1 with gz := r.2.1 }, r.2.2)
def onW {α : Type} (m : M (Wbs × DS) α) : M (Held × DS) α := fun s => let r := m (s.1.wbs, s.2); (r.1, { s.1 with wbs := r.2.1 }, r.2.2)
def t1 (t : List Nat) : Json := toJson t
def i1 (n : Int) : Json := toJson n
def b1 (b : Bool) : Json := toJson b
def jArgs (l : List Json) : Args := let g (k : Nat) := l.getD k .null
  { filename := jOpt jName (g 1), mode := jOpt jT (g 2), level := inJ (g 3), file := (jOI (g 4)).map Int.toNat, mtime := jOpt jTm (g 5) }
def op (j : Json) : M (Held × DS) Json := do
  let l := jList j; let g (k : Nat) := l.getD k .null; let i (k : Nat) := inJ (g k)
  let W := gwD
  match (g 0).getStr?.toOption.getD "" with
  | "write32u" => low (nul (write32u (fun d => ask "write" [[3], d] [] jU) (i 1)))
  | "exact" => low (mp t1 (readExact (rwD.fread 3) (i 1)))
  | "null" => low (mp oi (untilNull crc32 (rwD.fread 3) 500 (jOI (g 1))))
  | "header" => low (mp oi (readHeader crc32 rwD.repr 500 (rwD.fread 3)))
  | "padinit" => onR (nul (onPad (padInit (nat (g 1)) (jT (g 2)))))
  | "padread" => onR (mp t1 (onPad (padRead rwD.fread (i 1))))
  | "prepend" => onR (nul (onPad (padPrepend (jT (g 1)))))
  | "padseek" => onR (mp i1 (onPad (padSeek rwD.fseek (i 1))))
  | "padseekable" => onR (mp b1 (onPad padSeekable))
  | "rdinit" => onR (nul (rdInit rwD (nat (g 1))))
  | "initread" => onR (nul (initRead rwD))
  | "rdheader" => onR (mp b1 (rdHeader rwD))
  | "readeof" => onR (nul (readEof rwD))
  | "rdread" => onR (mp t1 (rdRead rwD (i 1)))
  | "rdrewind" => onR (nul (rdRewind rwD))
  | "compress" => low (mp t1 (compress (fun d n w => ask "zcompress" [d] [n, w] jT) gw0.now (jT (g 1)) (i 2) (jOpt jTm (g 3))))
  | "decompress" => low (mp t1 (decompress crc32 rwD.repr (fun d => do
      let j ← next "inflate" [d] []
      return (jT (fld j "v"), jB (fld j "eof"), jT (fld j "rest"))) 500 (jT (g 1))))
  | "init" => onG (nul (gzInit W (jArgs l)))
  | "mtime" => onG (mp oi (gzMtime W))
  | "repr" => onG (mp t1 (gzRepr W))
  | "initwrite" => onG (nul (initWrite W (jName (g 1))))
  | "tell" => onG (mp i1 (gzTell W))
  | "gzheader" => onG (nul (writeHeader W (i 1)))
  | "write" => onG (mp i1 (gzWrite W (match g 1 with | .null => .error (.typeError "a bytes-like object is required, not 'str'") | d => .ok (jT d))))
  | "writeraw" => onG (mp i1 (writeRaw W (match g 1 with | .null => .error (.typeError "memoryview: a bytes-like object is required, not 'str'") | d => .ok (jT d))))
  | "checkread" => onG (nul (checkRead (str (jT (g 1)))))
  | "read" => onG (mp t1 (gzRead W (i 1)))
  | "read1" => onG (mp t1 (gzRead1 W (i 1)))
  | "readinto" => onG (mp i1 (gzInto W (nat (g 1))))
  | "readinto1" => onG (mp i1 (gzInto1 W (nat (g 1))))
  | "peek" => onG (mp t1 (gzPeek W (i 1)))
  | "closed" => onG (mp b1 gzClosed)
  | "close" => onG (nul (gzClose W))
  | "shut" => onG (nul (shut W))
  | "flush" => onG (nul (gzFlush W (i 1)))
  | "fileno" => onG (mp i1 (gzFileno W))
  | "rewind" => onG (nul (gzRewind W))
  | "readable" => onG (mp b1 gzReadable)
  | "writable" => onG (mp b1 gzWritable)
  | "seekable" => onG (mp b1 gzSeekable)
  | "seek" => onG (mp i1 (gzSeek W (i 1) (i 2)))
  | "readline" => onG (mp t1 (gzLine W (i 1)))
  | "del" => onG (nul (gzDel W))
  | "cls" => onG (nul (Wv.set_ fun z => { z with cls := String.ofList ((jT (g 1)).map Char.ofNat) }))
  | "bufsize" => onG (nul (Wv.set_ fun g => { g with bufsize := some (i 1) }))
  | "wbsinit" => onW (nul (wbsInit (nat (g 1))))
  | "wbswrite" => onW (mp i1 (wbsWrite (fun n => ask "alive" [[n]] [] jB) (fun n d => match d with | .ok d => ask "raw" [[n], d] [] inJ | .error e => raise e) (.ok (jT (g 1)))))
  | "wbsseekable" => onW (mp b1 wbsSeekable)
  | "wbswritable" => onW (mp b1 wbsWritable)
  | "open" => do
    let r ← low (gzOpen W twD (match g 1 with | .null => .other | j => match j.getInt? with | .ok n => .file n.toNat | _ => .name (jName j)) (jT (g 2)) (i 3) (jOpt jT (g 4)) (jOpt jT (g 5)) (jOpt jT (g 6)))
    match r with
    | .bin g => return toJson [Json.null, gzJ g]
    | .text n g => return toJson [toJson n, gzJ g]
  | "openpath" => do
    let r ← low (gzOpen W twD (.name (.obj (nat (g 1)))) (jT (g 2)) 6 none none none)
    match r with
    | .bin g => return toJson [Json.null, gzJ g]
    | .text n g => return toJson [toJson n, gzJ g]
  | "main" => low (nul (main W twD mwD 500))
  | _ => raise .modelFuel
def run (fn : String) (j : Json) : Except String Json := do
  let s : DS := { tape := jList (fld j "tape") }
  match fn with
  | "gz.seq" =>
    let r := seqC heldJ op (jList (fld j "args")) ({}, s)
    return Json.mkObj [("ok", toJson [toJson r.1, toJson (r.2.log.map fun x => toJson [toJson x.1, toJson x.2.1, toJson x.2.2])])]
  | f => throw s!"unknown fn {f}"
end PyLean.TextLibs.Gz
