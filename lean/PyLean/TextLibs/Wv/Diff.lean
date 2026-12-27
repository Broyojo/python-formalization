import PyLean.TextLibs.Tb.Diff
import PyLean.TextLibs.Wv.Tape

/-! `wv.*` difftest cases, see difftest/textlibs_wave.py: calls of methods one after the other over the file of Tape.lean. The answer has the outcome of each, the attributes after it, and the log and the file at the end. -/

namespace PyLean.TextLibs.Wv

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli PyLean.TextLibs.Tb Tp
open PyLean.TextLibs.Html (decRaise)

def jItemW (j : Json) : Tp.Item where
  e := match j.getObjVal? "raise" with | .ok e => some ((decRaise e).toOption.getD .modelFuel) | _ => none
  cut := (fld j "cut").getNat?.toOption
  more := jT (fld j "more")
  b := (fld j "b").getBool?.toOption.getD true
def jSt (j : Json) : Tp.St where
  data := jT (fld j "data")
  pos := (fld j "pos").getNat?.toOption.getD 0
  kind := (fld j "kind").getNat?.toOption.getD 1
  mode := jOpt jT (fld j "fmode")
  tape := (jList (fld j "tape")).map jItemW
def outE {α : Type} (enc : α → Json) : Except PyExc α → Json
  | .ok a => Json.mkObj [("ok", enc a)]
  | .error e => toJson [e.className, e.message]
def stJ (s : Tp.St) : Json := toJson [toJson s.data, toJson s.pos, toJson (s.log.map fun p => toJson [toJson p.1, toJson p.2.1, toJson p.2.2])]
def oi : Option Int → Json | some i => toJson i | none => .null
def ot : Option T → Json | some i => toJson i | none => .null
def chJ (c : Chunk) : Json := toJson [toJson c.closed, toJson c.align, toJson c.name, toJson c.size, toJson c.sizeRead, oi c.offset]
def rdJ (r : Rd) : Json := toJson [toJson r.gone, toJson r.opened, chJ r.riff, chJ r.data, toJson [r.fmt.format, r.fmt.nch, r.fmt.rate, r.fmt.width], toJson r.nframes, toJson r.soundpos, toJson r.seekNeeded]
def wrJ (w : Wr) : Json := toJson [toJson w.gone, toJson w.opened, toJson [w.nch, w.format, w.width, w.rate, w.nframes, w.written, w.dataW, w.dataL], oi w.factPos, toJson w.header, ot w.comptype, ot w.compname, oi w.formPos, oi w.dataPos]
def paJ (p : Params) : Json := toJson [toJson [p.nch, p.width, p.rate, p.nframes], toJson p.comptype, toJson p.compname]
/-- Runs the calls; each gives an outcome, and `enc` shows the object after it. -/
def calls {C : Type} (enc : C → Json) (f : Json → M (C × Tp.St) Json) : List Json → C × Tp.St → List Json × Tp.St
  | [], s => ([], s.2)
  | j :: r, s =>
    let x := f j s
    let y := calls enc f r x.2
    (toJson [outE id x.1, enc x.2.1] :: y.1, y.2)
def nul {U : Type} (m : M U Unit) : M U Json := do m; return .null
def mp {U α : Type} (f : α → Json) (m : M U α) : M U Json := do return f (← m)
def inJ (j : Json) : Int := j.getInt?.toOption.getD 0
def jParams (l : List Json) : Params := ⟨inJ (l.getD 0 .null), inJ (l.getD 1 .null), inJ (l.getD 2 .null), inJ (l.getD 3 .null), jT (l.getD 4 .null), jT (l.getD 5 .null)⟩
def chunkOp (n : Nat) (j : Json) : M (Chunk × Tp.St) Json :=
  let l := jList j; let i (k : Nat) := inJ (l.getD k .null)
  match (l.getD 0 .null).getStr?.toOption.getD "" with
  | "getname" => mp (fun b => toJson b) chunkName
  | "seek" => nul (chunkSeek (file false).toIn (i 1) (i 2))
  | "tell" => mp (fun b => toJson b) chunkTell
  | "read" => mp (fun b => toJson b) (chunkRead (file false).toIn (i 1))
  | "skip" => nul (chunkSkip (file false).toIn n)
  | _ => nul (chunkClose (file false).toIn n)
def readOp (own big : Bool) (j : Json) : M (Rd × Tp.St) Json :=
  let l := jList j; let i (k : Nat) := inJ (l.getD k .null)
  let nu (m : M (Rd × Tp.St) Int) := mp (fun b => toJson b) m
  match (l.getD 0 .null).getStr?.toOption.getD "" with
  | "close" => nul (readClose (file own)) | "del" => nul (readDel (file own)) | "exit" => nul (readExit (file own)) | "enter" => mp rdJ readEnter
  | "getfp" => mp (fun o => match o with | some c => chJ c | none => .null) getfp
  | "rewind" => nul rewind | "tell" => nu readTell | "nch" => nu getnchannels | "nframes" => nu getnframes | "width" => nu getsampwidth | "rate" => nu getframerate
  | "format" => nu getformat | "comptype" => mp (fun b => toJson b) getcomptype | "compname" => mp (fun b => toJson b) getcompname
  | "params" => mp paJ getparams | "setpos" => nul (setpos (i 1)) | _ => mp (fun b => toJson b) (readframes big (file own).toIn (i 1))
def writeOp (own big : Bool) (j : Json) : M (Wr × Tp.St) Json :=
  let l := jList j; let i (k : Nat) := inJ (l.getD k .null); let t (k : Nat) := jT (l.getD k .null)
  let nu (m : M (Wr × Tp.St) Int) := mp (fun b => toJson b) m
  let data : Data Tp.St := if (l.getD 1 .null).getBool?.toOption.getD true = true then .bytes (t 2) else .other (do let _ ← Tp.op "cast" [] []; return t 2)
  match (l.getD 0 .null).getStr?.toOption.getD "" with
  | "close" => nul (writeClose (file own)) | "del" => nul (writeDel (file own)) | "exit" => nul (writeExit (file own)) | "enter" => mp wrJ writeEnter
  | "initfp" => nul writeInit
  | "setnch" => nul (setnchannels (i 1)) | "setwidth" => nul (setsampwidth (i 1)) | "setnframes" => nul (setnframes (i 1)) | "setformat" => nul (setformat (i 1))
  | "setrate" => nul (setframerate (match (l.getD 1 .null).getObjVal? "raise" with | .ok e => .error ((decRaise e).toOption.getD .modelFuel) | _ => .ok (i 1)))
  | "setcomptype" => nul (setcomptype (t 1) (t 2))
  | "setparams" => nul (setparams (if l.length = 7 then .six (jParams (l.drop 1)) else if l.length = 8 then .seven (jParams (l.drop 1)) (i 7) else .other (l.length - 1)))
  | "nch" => nu wGetnchannels | "width" => nu wGetsampwidth | "rate" => nu wGetframerate | "nframes" => nu wGetnframes | "format" => nu wGetformat | "tell" => nu writeTell
  | "comptype" => mp (fun b => toJson b) wGetcomptype | "compname" => mp (fun b => toJson b) wGetcompname | "params" => mp paJ wGetparams
  | "needs" => mp (fun b => toJson b) needsFact
  | "header" => nul (writeHeader (file own) (i 1)) | "ensure" => nul (ensureHeader (file own) (i 1)) | "patch" => nul (patchHeader (file own))
  | "raw" => nul (writeRaw big (file own) data) | _ => nul (writeframes big (file own) data)

def run (fn : String) (j : Json) : Except String Json := do
  let s := jSt j
  let n := s.data.length + s.tape.length + 40
  let ops := jList (fld j "ops")
  let b (k : String) := (fld j k).getBool?.toOption.getD false
  let ok (l : List Json) (s : Tp.St) : Json := Json.mkObj [("ok", toJson [toJson l, stJ s])]
  let big := b "big"
  let rd (x : Except PyExc Rd × Tp.St) : Json := match x with
    | (.error e, s) => ok [outE id (.error e)] s
    | (.ok r, s) => let y := calls rdJ (readOp (b "path") big) ops (r, s); ok (rdJ r :: y.1) y.2
  let wr (x : Except PyExc Wr × Tp.St) : Json := match x with
    | (.error e, s) => ok [outE id (.error e)] s
    | (.ok r, s) => let y := calls wrJ (writeOp (b "path") big) ops (r, s); ok (wrJ r :: y.1) y.2
  match (fn.drop 3).toString with
  | "swap" => return match byteswap s.data (inJ (fld j "width")).toNat with | .ok a => Json.mkObj [("ok", toJson a)] | .error e => Json.mkObj [("exc", toJson e.className), ("msg", toJson e.message)]
  | "chunk" => match chunkInit (file false).toIn (b "align") (b "bigendian") (b "incl") s with
    | (.error e, s) => return ok [outE id (.error e)] s
    | (.ok c, s) => let y := calls chJ (chunkOp n) ops (c, s); return ok (chJ c :: y.1) y.2
  | "read" => return rd (readNew n (file (b "path")) (b "path") s)
  | "write" => return wr (writeNew (file (b "path")) (b "path") s)
  | "open" =>
    let m : Option (Option T) := match fld j "mode" with | .null => none | .bool _ => some none | x => some (some (jT x))
    match waveOpen n (file (b "path")) (b "path") m s with
    | (.error e, s) => return ok [outE id (.error e)] s
    | (.ok (.inl r), s) => return ok [toJson "r", rdJ r] s
    | (.ok (.inr w), s) => return ok [toJson "w", wrJ w] s
  | f => throw s!"unknown fn wv.{f}"
end PyLean.TextLibs.Wv
