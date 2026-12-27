import PyLean.TextLibs.Ta.FileWrong

/-! Wrong functions for `_Stream` of Lib/tarfile.py: none fulfils the statement. -/

set_option linter.deprecated false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Ta

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B low self_ set_ lift)
open PyLean.TextLibs.Gz (slice sliceFrom)
open PyLean.TextLibs.Sh (Only Ret Err)
local macro "ko" h:term "," a:term "," s:term : term => `(Only.wrong $h $a $s (by decide +kernel))

/-- The blocks that the file still gives, the answers of `needs_input` and the steps so far -/
structure Tapes where
  blocks : List B := []
  needs : List Bool := []
  log : List T := []
  deriving DecidableEq
def did {α : Type} (fails : List String) (name : String) (args : T) (a : α) : M Tapes α := fun s => if name ∈ fails then (.error (.named "OSError" name), { s with log := s.log ++ [cs name ++ args] }) else (.ok a, { s with log := s.log ++ [cs name ++ args] })
/-- Each step is noted. A block of the file is the next one of the tape. The decompressor gives its input with 1 added, and has nothing left but one byte 5; the compressor gives its input with 2 added. An exception is an OSError. -/
def stw (fails : List String) : StW Tapes Nat Nat Nat where
  read f n := do
    did fails "read" ([f] ++ nn n) ()
    fun s => (.ok (s.blocks.head?.getD []), { s with blocks := s.blocks.tail })
  close f := did fails "close" [f] ()
  openF n m := did fails "open" (n.getD 0 :: m) 3
  write f b := did fails "write" (f :: b) ()
  fspath n := did fails "fspath" [n] (cs "d/a.gz")
  imp m := fun s => if "import" ∈ fails then (.error (.named "ImportError" ""), s) else (.ok (), { s with log := s.log ++ [m] })
  make c a := did fails "make" (c ++ a.flatMap fun n => match n with | some n => nn n | none => [9]) 8
  decompress d c n := did fails "decompress" ([d] ++ c ++ [99] ++ nn n) (c.map (· + 1))
  tail d := did fails "tail" [d] [5]
  needs d := do
    did fails "needs" [d] ()
    fun s => (.ok (s.needs.head?.getD true), { s with needs := s.needs.tail })
  compress d b := did fails "compress" (d :: b) (b.map (· + 2))
  flush d := did fails "flush" [d] [6]
  crc32 b c := c * 3 + b.sum
  isA c e := match e with | .named n _ => cs n == c | _ => false
  time := did fails "time" [] (.int 77)
  fuel := 30
def ob (ct mode : String) (b : B := []) : Stm Nat Nat Nat := { ext := some false, name := some (cs "a.gz"), mode := some (cs mode), comptype := some (cs ct), fileobj := some (.file 4), bufsize := some 3, buf := some b, pos := some 10, closed := some false, zlib := true, crc := some 1, exc := some (cs "OSError"), cmp := some 8 }
def ar (ct mode : String) (f : Option Nat := none) : StArgs Nat Nat := ⟨some 2, cs mode, cs ct, f, 3, some 9, none, .none⟩
def gzh : List B := [[31, 139, 8], [28, 0, 0], [0, 0, 0], [0, 2, 0], [1, 1, 65], [0, 66, 0], [7]]
/-- `__init__`: a file of the caller to be closed too; an opened file left open after an error; `closed` still False after an error; the preset lost; the type of a proxy not looked at; an import that fails as the ImportError -/
theorem stInit_wrong : (¬Only (fun a s R => InitIs (stw []) (Err R) a s (Ret R)) fun a => do stInit (stw []) a; set_ fun x => { x with ext := some false }) ∧ (¬Only (fun a s R => InitIs (stw ["make"]) (Err R) a s (Ret R)) fun a => stInit { stw ["make"] with close := fun _ => pure () } a) ∧
    (¬Only (fun a s R => InitIs (stw ["make"]) (Err R) a s (Ret R)) fun a => tryX (stInit (stw ["make"]) a) fun e => some (do set_ fun x => { x with closed := some false }; raise e)) ∧ (¬Only (fun a s R => InitIs (stw []) (Err R) a s (Ret R)) fun a => stInit (stw []) { a with preset := some 6 }) ∧
    (¬Only (fun a s R => InitIs (stw []) (Err R) a s (Ret R)) fun a => stInit (stw []) { a with comptype := if a.comptype = cs "*" then cs "tar" else a.comptype }) ∧ (¬Only (fun a s R => InitIs (stw ["import"]) (Err R) a s (Ret R)) fun a => stInit { stw ["import"] with isA := fun _ _ => false } a) :=
  ⟨ko (stream_spec (stw [])).1, ar "tar" "r" (some 4), ({}, {}), ko (stream_spec (stw ["make"])).1, ar "bz2" "r", ({}, {}), ko (stream_spec (stw ["make"])).1, ar "bz2" "r", ({}, {}), ko (stream_spec (stw [])).1, ar "xz" "w", ({}, {}), ko (stream_spec (stw [])).1, ar "*" "r" (some 4), ({}, { blocks := [[93, 0, 0, 128]] }), ko (stream_spec (stw ["import"])).1, ar "zst" "r", ({}, {})⟩
/-- `_init_read_gz`: a header that is not looked at; one byte too many skipped; an inflater that wants the header of zlib; every error as the ReadError -/
theorem initRead_wrong : (¬Only (fun (_ : Unit) s R => InitReadIs (stw []) (Err R) s (Ret R)) fun _ => do let d ← low ((stw []).make (cs "zlib.decompressobj") [some (-15)]); set_ fun x => { x with cmp := some d }; let _ ← readRaw (stw []) 10) ∧
    (¬Only (fun (_ : Unit) s R => InitReadIs (stw []) (Err R) s (Ret R)) fun _ => do initReadGz (stw []); let _ ← readRaw (stw []) 1) ∧ (¬Only (fun (_ : Unit) s R => InitReadIs (stw []) (Err R) s (Ret R)) fun _ => initReadGz { stw [] with make := fun c _ => (stw []).make c [some 15] }) ∧
    (¬Only (fun (_ : Unit) s R => InitReadIs (stw []) (Err R) s (Ret R)) fun _ => tryX (initReadGz (stw [])) fun e => some (raise (readErr "not a gzip file"))) :=
  ⟨ko (stream_spec (stw [])).2.1, (), (ob "gz" "r", { blocks := gzh }), ko (stream_spec (stw [])).2.1, (), (ob "gz" "r", { blocks := gzh }), ko (stream_spec (stw [])).2.1, (), (ob "gz" "r", { blocks := gzh }), ko (stream_spec (stw [])).2.1, (), (ob "gz" "r", { blocks := [[31, 139, 7]] })⟩
/-- `_init_write_gz`: the clock asked although there is a time; a time out of range as an error; the name with its ".gz"; the name with its directory; the level lost -/
theorem initWrite_wrong : (¬Only (fun a s R => InitWriteIs (stw []) (Err R) a s (Ret R)) fun a => initWriteGz (stw []) a.1 .none) ∧ (¬Only (fun a s R => InitWriteIs (stw []) (Err R) a s (Ret R)) fun a => do let _ ← lift (do Zf.pack [(.l, ← a.2.toInt)]); initWriteGz (stw []) a.1 a.2) ∧
    (¬Only (fun a s R => InitWriteIs (stw []) (Err R) a s (Ret R)) fun a => do let n ← aName; set_ (fun x => { x with name := some (n ++ cs ".gz") }); initWriteGz (stw []) a.1 a.2) ∧
    (¬Only (fun a s R => InitWriteIs (stw []) (Err R) a s (Ret R)) fun a => do let n ← aName; initWriteGz (stw []) a.1 a.2; set_ fun x => { x with name := some n }) ∧ (¬Only (fun a s R => InitWriteIs (stw []) (Err R) a s (Ret R)) fun a => initWriteGz (stw []) none a.2) :=
  ⟨ko (stream_spec (stw [])).2.2.1, (some 9, .int 5), (ob "gz" "w", {}), ko (stream_spec (stw [])).2.2.1, (some 9, .int (-5)), (ob "gz" "w", {}), ko (stream_spec (stw [])).2.2.1, (some 9, .int 5), (ob "gz" "w", {}), ko (stream_spec (stw [])).2.2.1, (some 9, .int 5), (ob "gz" "w", {}), ko (stream_spec (stw [])).2.2.1, (some 9, .int 5), (ob "gz" "w", {})⟩
/-- `write`: the checksum of the compressed bytes; the position by the compressed bytes too; the bytes as they are for every type; no position for no bytes -/
theorem stWrite_wrong : (¬Only (fun a s R => WriteIs (stw []) (Err R) a s (Ret R)) fun b => stWrite { stw [] with crc32 := fun b c => (stw []).crc32 (b.map (· + 2)) c } b) ∧ (¬Only (fun a s R => WriteIs (stw []) (Err R) a s (Ret R)) fun b => do let p ← aPos; stWrite (stw []) b; set_ fun x => { x with pos := some p }) ∧
    (¬Only (fun a s R => WriteIs (stw []) (Err R) a s (Ret R)) fun b => do let p ← aPos; set_ (fun x => { x with pos := some (p + b.length) }); writeRaw (stw []) b) ∧ (¬Only (fun a s R => WriteIs (stw []) (Err R) a s (Ret R)) fun b => if b = [] then pure () else stWrite (stw []) b) :=
  ⟨ko (stream_spec (stw [])).2.2.2.1, [1, 2], (ob "gz" "w", {}), ko (stream_spec (stw [])).2.2.2.1, [1, 2], (ob "gz" "w", {}), ko (stream_spec (stw [])).2.2.2.1, [1, 2], (ob "xz" "w", {}), ko (stream_spec (stw [])).2.2.2.1, [], (ob "xz" "w", {})⟩
/-- `__write`: also a block that is just full; only one block; all that waits at once; the bytes in front of those that wait -/
theorem writeRaw_wrong : (¬Only (fun a s R => WriteRawIs (stw []) (Err R) a s (Ret R)) fun b => do let n ← aSize; writeRaw (stw []) b; if (← aBuf).length = n then (do fwrite (stw []) (← aBuf); set_ fun x => { x with buf := some [] })) ∧
    (¬Only (fun a s R => WriteRawIs (stw []) (Err R) a s (Ret R)) fun b => do let w ← aBuf; if (3 : Int) < (w ++ b).length then (do fwrite (stw []) ((w ++ b).take 3); set_ fun x => { x with buf := some ((w ++ b).drop 3) }) else set_ fun x => { x with buf := some (w ++ b) }) ∧
    (¬Only (fun a s R => WriteRawIs (stw []) (Err R) a s (Ret R)) fun b => do let w ← aBuf; if (3 : Int) < (w ++ b).length then (do fwrite (stw []) (w ++ b); set_ fun x => { x with buf := some [] }) else set_ fun x => { x with buf := some (w ++ b) }) ∧
    (¬Only (fun a s R => WriteRawIs (stw []) (Err R) a s (Ret R)) fun b => do let w ← aBuf; set_ (fun x => { x with buf := some b }); writeRaw (stw []) w) :=
  ⟨ko (stream_spec (stw [])).2.2.2.2.1, [1, 2], (ob "tar" "w" [0], {}), ko (stream_spec (stw [])).2.2.2.2.1, [1, 2, 3, 4, 5, 6], (ob "tar" "w" [0], {}), ko (stream_spec (stw [])).2.2.2.2.1, [1, 2, 3, 4], (ob "tar" "w" [0], {}), ko (stream_spec (stw [])).2.2.2.2.1, [1, 2], (ob "tar" "w" [0], {})⟩
/-- `close`: once more for a closed one; the file left open after an error; no checksum at the end; the compressor not emptied; the file of the caller closed -/
theorem stClose_wrong : (¬Only (fun (_ : Unit) s R => CloseIs (stw []) (Err R) s (Ret R)) fun _ => do set_ (fun x => { x with closed := some false }); stClose (stw [])) ∧
    (¬Only (fun (_ : Unit) s R => CloseIs (stw ["write"]) (Err R) s (Ret R)) fun _ => do set_ (fun x => { x with closed := some true }); takeRest (stw ["write"]); writeRest (stw ["write"]); fclose (stw ["write"])) ∧
    (¬Only (fun (_ : Unit) s R => CloseIs (stw []) (Err R) s (Ret R)) fun _ => do set_ (fun x => { x with closed := some true }); takeRest (stw []); fwrite (stw []) (← aBuf); set_ (fun x => { x with buf := some [] }); fclose (stw [])) ∧
    (¬Only (fun (_ : Unit) s R => CloseIs (stw []) (Err R) s (Ret R)) fun _ => do set_ (fun x => { x with closed := some true }); writeRest (stw []); fclose (stw [])) ∧ (¬Only (fun (_ : Unit) s R => CloseIs (stw []) (Err R) s (Ret R)) fun _ => do let e ← aExt; set_ (fun x => { x with ext := some false }); stClose (stw []); set_ fun x => { x with ext := some e }) :=
  ⟨ko (stream_spec (stw [])).2.2.2.2.2.1, (), ({ ob "tar" "r" with closed := some true }, {}), ko (stream_spec (stw ["write"])).2.2.2.2.2.1, (), (ob "tar" "w" [1], {}), ko (stream_spec (stw [])).2.2.2.2.2.1, (), (ob "gz" "w" [1], {}), ko (stream_spec (stw [])).2.2.2.2.2.1, (), (ob "xz" "w" [1], {}), ko (stream_spec (stw [])).2.2.2.2.2.1, (), ({ ob "tar" "r" with ext := some true }, {})⟩
/-- `__del__`: also without `closed`; nothing; also for a closed one -/
theorem stDel_wrong : (¬Only (fun (_ : Unit) s R => DelIs (stw []) (Err R) s (Ret R)) fun _ => stClose (stw [])) ∧ (¬Only (fun (_ : Unit) s R => DelIs (stw []) (Err R) s (Ret R)) fun _ => pure ()) ∧ (¬Only (fun (_ : Unit) s R => DelIs (stw []) (Err R) s (Ret R)) fun _ => do set_ (fun x => { x with closed := some false }); stClose (stw [])) :=
  ⟨ko (stream_spec (stw [])).2.2.2.2.2.2.1, (), ({}, {}), ko (stream_spec (stw [])).2.2.2.2.2.2.1, (), (ob "tar" "r", {}), ko (stream_spec (stw [])).2.2.2.2.2.2.1, (), ({ ob "tar" "r" with closed := some true }, {})⟩
/-- `tell`: the number of the bytes that wait added; taken away; 0 -/
theorem stTell_wrong : (¬Only (fun (_ : Unit) (s : Stm Nat Nat Nat × Tapes) R => Has (Err R) "pos" s.1.pos s fun p => Ret R p s) fun _ => do return (← aPos) + (← aBuf).length) ∧ (¬Only (fun (_ : Unit) (s : Stm Nat Nat Nat × Tapes) R => Has (Err R) "pos" s.1.pos s fun p => Ret R p s) fun _ => do return (← aPos) - (← aBuf).length) ∧
    (¬Only (fun (_ : Unit) (s : Stm Nat Nat Nat × Tapes) R => Has (Err R) "pos" s.1.pos s fun p => Ret R p s) fun _ => pure 0) :=
  ⟨ko (stream_spec (stw [])).2.2.2.2.2.2.2.1, (), (ob "tar" "r" [1], {}), ko (stream_spec (stw [])).2.2.2.2.2.2.2.1, (), (ob "tar" "r" [1], {}), ko (stream_spec (stw [])).2.2.2.2.2.2.2.1, (), (ob "tar" "r" [1], {})⟩
/-- `seek`: one read of the whole distance; back as if it were no move; the place asked for as the result; nothing read for a rest of 0 -/
theorem stSeek_wrong : (¬Only (fun a s R => SeekIs' (stw []) (Err R) a s (Ret R)) fun q => do let p ← aPos; if p ≤ q then (do let _ ← stRead (stw []) (some (q - p)); aPos) else stSeek (stw []) q) ∧ (¬Only (fun a s R => SeekIs' (stw []) (Err R) a s (Ret R)) fun q => do let p ← aPos; if q < p then return p else stSeek (stw []) q) ∧
    (¬Only (fun a s R => SeekIs' (stw []) (Err R) a s (Ret R)) fun q => do let _ ← stSeek (stw []) q; return q) ∧ (¬Only (fun a s R => SeekIs' (stw []) (Err R) a s (Ret R)) fun q => do let p ← aPos; if p = q then return p else stSeek (stw []) q) :=
  ⟨ko (stream_spec (stw [])).2.2.2.2.2.2.2.2.1, 17, (ob "xz" "r", { blocks := [[1, 2, 3], [4, 5, 6], [7]] }), ko (stream_spec (stw [])).2.2.2.2.2.2.2.2.1, 5, (ob "tar" "r", {}), ko (stream_spec (stw [])).2.2.2.2.2.2.2.2.1, 17, (ob "tar" "r", { blocks := [[1]] }), ko (stream_spec (stw [])).2.2.2.2.2.2.2.2.1, 10, ({ ob "tar" "r" with fileobj := none, buf := none }, {})⟩
/-- `read`: the position by the size; None as all; the position left -/
theorem stRead_wrong : (¬Only (fun a s R => ReadIs' (stw []) (Err R) a s (Ret R)) fun n => do let p ← aPos; let b ← stRead (stw []) n; set_ (fun x => { x with pos := some (p + n.getD 0) }); return b) ∧ (¬Only (fun a s R => ReadIs' (stw []) (Err R) a s (Ret R)) fun n => stRead (stw []) (some (n.getD 5))) ∧
    (¬Only (fun a s R => ReadIs' (stw []) (Err R) a s (Ret R)) fun n => match n with | none => stRead (stw []) none | some n => readIn (stw []) n) :=
  ⟨ko (stream_spec (stw [])).2.2.2.2.2.2.2.2.2.1, some 5, (ob "tar" "r", { blocks := [[1]] }), ko (stream_spec (stw [])).2.2.2.2.2.2.2.2.2.1, none, (ob "tar" "r", {}), ko (stream_spec (stw [])).2.2.2.2.2.2.2.2.2.1, some 5, (ob "tar" "r", { blocks := [[1]] })⟩
/-- `_read`: what the inflater has not used lost; the errors of the module as they are; a block read although no input is needed; the whole size asked for at each pass; one pass -/
theorem readIn_wrong : (¬Only (fun a s R => ReadInIs (stw []) (Err R) a s (Ret R)) fun n => readIn { stw [] with tail := fun d => do let _ ← (stw []).tail d; return [] } n) ∧ (¬Only (fun a s R => ReadInIs (stw ["decompress"]) (Err R) a s (Ret R)) fun n => readIn { stw ["decompress"] with isA := fun _ _ => false } n) ∧
    (¬Only (fun a s R => ReadInIs (stw []) (Err R) a s (Ret R)) fun n => readIn { stw [] with needs := fun d => do let _ ← (stw []).needs d; return true } n) ∧ (¬Only (fun a s R => ReadInIs (stw []) (Err R) a s (Ret R)) fun n => readIn { stw [] with decompress := fun d c _ => (stw []).decompress d c n } n) ∧
    (¬Only (fun a s R => ReadInIs (stw []) (Err R) a s (Ret R)) fun n => do match ← stPass (stw []) n [] with | .inl t => return t | .inr t => return t) :=
  ⟨ko (stream_spec (stw [])).2.2.2.2.2.2.2.2.2.2.1, 5, (ob "gz" "r", { blocks := [[1, 2, 3], [4, 5, 6]] }), ko (stream_spec (stw ["decompress"])).2.2.2.2.2.2.2.2.2.2.1, 5, (ob "gz" "r", { blocks := [[1, 2, 3], [4, 5, 6]] }), ko (stream_spec (stw [])).2.2.2.2.2.2.2.2.2.2.1, 5, (ob "xz" "r", { blocks := [[1, 2, 3], [4, 5, 6]], needs := [true, false] }),
    ko (stream_spec (stw [])).2.2.2.2.2.2.2.2.2.2.1, 5, (ob "xz" "r", { blocks := [[1, 2, 3], [4, 5, 6]] }), ko (stream_spec (stw [])).2.2.2.2.2.2.2.2.2.2.1, 5, (ob "xz" "r", { blocks := [[1, 2, 3], [4, 5, 6]] })⟩
/-- `__read`: one block; what is over lost; the size asked for instead of a block; one more read when there is enough -/
theorem readRaw_wrong : (¬Only (fun a s R => ReadRawIs (stw []) (Err R) a s (Ret R)) fun n => do let w ← aBuf; let t := w ++ (← fread (stw []) 3); set_ (fun x => { x with buf := some (sliceFrom t n) }); return slice t 0 n) ∧ (¬Only (fun a s R => ReadRawIs (stw []) (Err R) a s (Ret R)) fun n => do let b ← readRaw (stw []) n; set_ (fun x => { x with buf := some [] }); return b) ∧
    (¬Only (fun a s R => ReadRawIs (stw []) (Err R) a s (Ret R)) fun n => do set_ (fun x => { x with bufsize := some n }); let b ← readRaw (stw []) n; set_ (fun x => { x with bufsize := some 3 }); return b) ∧ (¬Only (fun a s R => ReadRawIs (stw []) (Err R) a s (Ret R)) fun n => do let b ← readRaw (stw []) n; let _ ← fread (stw []) 3; return b) :=
  ⟨ko (stream_spec (stw [])).2.2.2.2.2.2.2.2.2.2.2, 5, (ob "tar" "r" [9], { blocks := [[1, 2, 3], [4, 5, 6]] }), ko (stream_spec (stw [])).2.2.2.2.2.2.2.2.2.2.2, 5, (ob "tar" "r" [9], { blocks := [[1, 2, 3], [4, 5, 6]] }), ko (stream_spec (stw [])).2.2.2.2.2.2.2.2.2.2.2, 5, (ob "tar" "r" [9], { blocks := [[1, 2, 3], [4, 5, 6]] }), ko (stream_spec (stw [])).2.2.2.2.2.2.2.2.2.2.2, 1, (ob "tar" "r" [9], { blocks := [[1, 2, 3], [4, 5, 6]] })⟩
end PyLean.TextLibs.Ta
