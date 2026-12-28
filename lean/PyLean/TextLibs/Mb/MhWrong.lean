import PyLean.TextLibs.Mb.MhSpec
import PyLean.TextLibs.Mb.MaildirWrong

/-! Wrong functions for `MH`: none fulfils the statement. -/

set_option linter.unusedVariables false
set_option maxRecDepth 40000
namespace PyLean.TextLibs.Mb.Mh

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Ta hiding isWs
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B low self_ set_ lift)
open PyLean.TextLibs.Taf (catch_)
open PyLean.TextLibs.Taf.Rw (Wd note nn E1 KI)
open PyLean.TextLibs.Sh (Only Ret Err)
open PyLean.TextLibs.Mb.Md (pj parts FN)

def names0 (p : T) : List T := if p = cs "p/e" then [] else if p = cs "p/f" then [cs ".mh_sequences"] else if p = cs "p/g" then [cs "1"] else [cs "7", cs "10", cs ".mh_sequences", cs "2", cs "d", cs "3"]
/-- The steps are noted, and those of the list raise; a text file has these lines; `d` is a directory. -/
def hw (bad : List (String × PyExc) := []) (ex : Bool := true) (lines : List T := [cs "un: 2-9 1\n", cs "x:3 7\n"]) (ls : B := [10]) (names : T → List T := names0) : MhW Wd Nat :=
  { Md.mw bad ex 5 1000 ls names with
    osNew := fun p => note bad "osnew" [p] 3, osTrunc := fun p => note bad "ostrunc" [p] 4
    openT := fun p m => note (bad.filter fun x => x.1 ≠ "opent" ∨ m = cs "r+" ∨ m = cs "r") "opent" [p, m] 6
    nextLine := fun f u => match note bad "line" [[f]] () u with
      | (.error e, u) => (.error e, u)
      | (.ok _, u) => (.ok lines[u.pos]?, { u with pos := u.pos + 1 })
    writeT := fun f t => note bad "writet" [[f], t] ()
    buildM := fun f => note bad "build" [[f]] 7, addSeq := fun m t => note bad "addseq" [[m], t] () }
def w0 : Wd := { data := [97, 13, 10, 98, 10] }
def h0 : Mbx Nat := ⟨cs "p", none, false, none, none⟩
def s0 : Mbx Nat × Wd := (h0, w0)
def sf : Mbx Nat × Wd := ({ h0 with factory := some 3 }, w0)
def sl : Mbx Nat × Wd := ({ h0 with locked := true, file := some 8 }, w0)
def sn : Mbx Nat × Wd := ({ h0 with locked := true }, w0)
/-- What a file that is not there gives -/
def NE : PyExc := .named "OSError" "ENOENT"
def FE : PyExc := .named "FileExistsError" "x"
/-- A message of bytes, and an MHMessage -/
def mp : HIn := ⟨.bytes [97, 10], none⟩
def mm : HIn := ⟨.bytes [97, 10], some [cs "un", cs "new"]⟩
/-- .mh_sequences is not there for `r+` and is there for `x+`. -/
def hwx : MhW Wd Nat := { hw with openF := fun p m => note [("open", if m = cs "r+b" then FN else FE)] "open" [p, m] 5 }
/-- `add` that unlocks its file only once after an exception -/
def addOnce {U F : Type} (W : MhW U F) (n : Nat) (m : HIn) : HM U F Int := do
  let key := (← iterkeys W).max?.elim 1 (· + 1)
  let p := pj (← self_).path (str key)
  let f ← low (createCarefully W.toLkW p)
  if (← self_).locked = true then low (lockFile W.toLkW f true)
  catch_ (fun _ => true) (low (dumpTo W.toSfW f false n m.msg false)) fun e => do
    if (← self_).locked = true then low (unlockFile W.toLkW f)
    low (syncClose W.toLkW f)
    low (W.remove p)
    raise e
  match m.seqs with
  | some p => dumpSequences W n p key
  | none => pure ()
  if (← self_).locked = true then low (unlockFile W.toLkW f)
  low (syncClose W.toLkW f)
  return key
/-- `init`: the directory is made without create; no .mh_sequences; the factory is lost; locked at once -/
theorem init_wrong : (¬MhSpec { init := fun W a => Mh.init W a.1 a.2.1 true }) ∧
    (¬MhSpec { init := fun W a => Mh.init { W with osNew := fun _ => return 3, osClose := fun _ => return () } a.1 a.2.1 a.2.2 }) ∧
    (¬MhSpec { init := fun W a => Mh.init W a.1 none a.2.2 }) ∧
    (¬MhSpec { init := fun W a => do let r ← Mh.init W a.1 a.2.1 a.2.2; return { r with locked := true } }) :=
  ⟨fun H => (ko (mh_spec.init _ _ (hw (ex := false))), (cs "p", none, false), w0) (H.init _ _ (hw (ex := false))),
   fun H => (ko (mh_spec.init _ _ (hw (ex := false))), (cs "p", none, true), w0) (H.init _ _ (hw (ex := false))),
   fun H => (ko (mh_spec.init _ _ (hw)), (cs "p", some 3, true), w0) (H.init _ _ (hw)),
   fun H => (ko (mh_spec.init _ _ (hw)), (cs "p", none, true), w0) (H.init _ _ (hw))⟩
/-- `add`: the key is the number of messages and 1; the sequences are not written; the file is not locked; the file stays after an exception of the writing; after an exception the file is not unlocked again; a file that is there is opened -/
theorem add_wrong : (¬MhSpec { add := fun W a => do addAs W a.1 a.2 ((← Mh.len W) + 1) }) ∧
    (¬MhSpec { add := fun W a => Mh.add W a.1 { a.2 with seqs := none } }) ∧
    (¬MhSpec { add := fun W a => do let l := (← self_).locked; set_ (fun s => { s with locked := false }); let r ← Mh.add W a.1 a.2; set_ (fun s => { s with locked := l }); return r }) ∧
    (¬MhSpec { add := fun W a => Mh.add { W with remove := fun p => if p = cs "p/11" then return () else W.remove p } a.1 a.2 }) ∧
    (¬MhSpec { add := fun W a => addOnce W a.1 a.2 }) ∧
    (¬MhSpec { add := fun W a => Mh.add { W with openF := fun p m => W.openF p (cs "rb+") } a.1 a.2 }) :=
  ⟨fun H => (ko (mh_spec.add _ _ (hw)), (9, mp), s0) (H.add _ _ (hw)),
   fun H => (ko (mh_spec.add _ _ (hw)), (9, mm), s0) (H.add _ _ (hw)),
   fun H => (ko (mh_spec.add _ _ (hw)), (9, mp), sl) (H.add _ _ (hw)),
   fun H => (ko (mh_spec.add _ _ (hw [("write", E1)])), (9, mp), s0) (H.add _ _ (hw [("write", E1)])),
   fun H => (ko (mh_spec.add _ _ (hw [("write", E1)])), (9, mp), sl) (H.add _ _ (hw [("write", E1)])),
   fun H => (ko (mh_spec.add _ _ (hw)), (9, mp), s0) (H.add _ _ (hw))⟩
/-- `remove`: a missing key is no error; the file stays open; every exception of open is a KeyError; the key is taken out of the sequences -/
theorem remove_wrong : (¬MhSpec { remove := fun W k => catch_ (W.isA "KeyError") (Mh.remove W k) fun _ => return () }) ∧
    (¬MhSpec { remove := fun W k => Mh.remove { W with close := fun _ => return () } k }) ∧
    (¬MhSpec { remove := fun W k => Mh.remove { W with errno := fun _ _ => true } k }) ∧
    (¬MhSpec { remove := fun W k => do Mh.remove W k; dumpSequences W 9 [] k }) :=
  ⟨fun H => (ko (mh_spec.remove _ _ (hw [("open", NE)])), 2, s0) (H.remove _ _ (hw [("open", NE)])),
   fun H => (ko (mh_spec.remove _ _ (hw)), 2, s0) (H.remove _ _ (hw)),
   fun H => (ko (mh_spec.remove _ _ (hw [("open", E1)])), 2, s0) (H.remove _ _ (hw [("open", E1)])),
   fun H => (ko (mh_spec.remove _ _ (hw)), 2, s0) (H.remove _ _ (hw))⟩
/-- `set`: the file is not emptied; a missing key is made; the sequences are not written; the file is not locked -/
theorem set_wrong : (¬MhSpec { set := fun W a => setitem { W with osTrunc := fun _ => return 4 } a.1 a.2.1 a.2.2 }) ∧
    (¬MhSpec { set := fun W a => setitem { W with openF := fun p m => W.openF p (cs "wb+") } a.1 a.2.1 a.2.2 }) ∧
    (¬MhSpec { set := fun W a => setitem W a.1 a.2.1 { a.2.2 with seqs := none } }) ∧
    (¬MhSpec { set := fun W a => do let l := (← self_).locked; set_ (fun s => { s with locked := false }); setitem W a.1 a.2.1 a.2.2; set_ (fun s => { s with locked := l }) }) :=
  ⟨fun H => (ko (mh_spec.set _ _ (hw)), (9, 2, mp), s0) (H.set _ _ (hw)),
   fun H => (ko (mh_spec.set _ _ (hw)), (9, 2, mp), s0) (H.set _ _ (hw)),
   fun H => (ko (mh_spec.set _ _ (hw)), (9, 2, mm), s0) (H.set _ _ (hw)),
   fun H => (ko (mh_spec.set _ _ (hw)), (9, 2, mp), sl) (H.set _ _ (hw))⟩
/-- `message`: no sequences; all sequences; always `rb`; the file stays open -/
theorem message_wrong : (¬MhSpec { message := fun W a => getMessage { W with addSeq := fun _ _ => return () } a.1 a.2 }) ∧
    (¬MhSpec { message := fun W a => do let m ← getMessage { W with addSeq := fun _ _ => return () } a.1 a.2; addSeqs W m 0 ((← getSequences W a.1).map fun p => (p.1, [0])); return m }) ∧
    (¬MhSpec { message := fun W a => getMessage { W with openF := fun p m => W.openF p (cs "rb") } a.1 a.2 }) ∧
    (¬MhSpec { message := fun W a => getMessage { W with close := fun _ => return () } a.1 a.2 }) :=
  ⟨fun H => (ko (mh_spec.message _ _ (hw)), (9, 2), s0) (H.message _ _ (hw)),
   fun H => (ko (mh_spec.message _ _ (hw)), (9, 2), s0) (H.message _ _ (hw)),
   fun H => (ko (mh_spec.message _ _ (hw)), (9, 2), sl) (H.message _ _ (hw)),
   fun H => (ko (mh_spec.message _ _ (hw)), (9, 2), s0) (H.message _ _ (hw))⟩
/-- `bytes`: the line ends as they are; always `rb`; not unlocked; ENOENT is no KeyError -/
theorem bytes_wrong : (¬MhSpec { bytes := fun W k => getBytes { W with linesep := [10] } k }) ∧
    (¬MhSpec { bytes := fun W k => getBytes { W with openF := fun p m => W.openF p (cs "rb") } k }) ∧
    (¬MhSpec { bytes := fun W k => getBytes { W with lockf := fun f b => if b = true then W.lockf f b else return () } k }) ∧
    (¬MhSpec { bytes := fun W k => getBytes { W with errno := fun _ _ => false } k }) :=
  ⟨fun H => (ko (mh_spec.bytes _ _ (hw (ls := [13, 10]))), 2, s0) (H.bytes _ _ (hw (ls := [13, 10]))),
   fun H => (ko (mh_spec.bytes _ _ (hw)), 2, sl) (H.bytes _ _ (hw)),
   fun H => (ko (mh_spec.bytes _ _ (hw)), 2, sl) (H.bytes _ _ (hw)),
   fun H => (ko (mh_spec.bytes _ _ (hw [("open", NE)])), 2, s0) (H.bytes _ _ (hw [("open", NE)]))⟩
/-- `file`: the file is closed; the mode for a locked mailbox; the place is always 0 -/
theorem file_wrong : (¬MhSpec { file := fun W k => do let r ← getFile W k; (match r.file with | some f => low (W.close f) | none => pure ()); return r }) ∧
    (¬MhSpec { file := fun W k => do let l := (← self_).locked; getFile { W with openF := fun p m => W.openF p (if l = true then cs "rb+" else m) } k }) ∧
    (¬MhSpec { file := fun W k => getFile { W with tell := fun _ => return 0 } k }) :=
  ⟨fun H => (ko (mh_spec.file _ _ (hw)), 2, s0) (H.file _ _ (hw)),
   fun H => (ko (mh_spec.file _ _ (hw)), 2, sl) (H.file _ _ (hw)),
   fun H => (ko (mh_spec.file _ _ (hw)), 2, (h0, { w0 with pos := 4 })) (H.file _ _ (hw))⟩
/-- `keys`: not sorted; sorted as texts; other names are an error; each number once; a digit that is no decimal is passed by -/
theorem keys_wrong : (¬MhSpec { keys := fun W _ => do lift (ints (← low (W.listdir (← self_).path))) }) ∧
    (¬MhSpec { keys := fun W _ => do return ((← iterkeys W).filter (· ≥ 10)) ++ ((← iterkeys W).filter (· < 10)) }) ∧
    (¬MhSpec { keys := fun W _ => do let l ← low (W.listdir (← self_).path); if l.any (fun e => !isdig e) = true then raise E1 else iterkeys W }) ∧
    (¬MhSpec { keys := fun W _ => do return (← iterkeys W).eraseDups }) ∧
    (¬MhSpec { keys := fun W _ => iterkeys { W with listdir := fun p => do return (← W.listdir p).filter fun e => (int_ e).isSome } }) :=
  ⟨fun H => (ko (mh_spec.keys _ _ (hw)), (), s0) (H.keys _ _ (hw)),
   fun H => (ko (mh_spec.keys _ _ (hw)), (), s0) (H.keys _ _ (hw)),
   fun H => (ko (mh_spec.keys _ _ (hw)), (), s0) (H.keys _ _ (hw)),
   fun H => (ko (mh_spec.keys _ _ (hw (names := fun _ => [cs "1", cs "01"]))), (), s0) (H.keys _ _ (hw (names := fun _ => [cs "1", cs "01"]))),
   fun H => (ko (mh_spec.keys _ _ (hw (names := fun _ => [[178]]))), (), s0) (H.keys _ _ (hw (names := fun _ => [[178]])))⟩
/-- `has`: in the list of keys; always; another path -/
theorem has_wrong : (¬MhSpec { has := fun W k => do return k ∈ (← iterkeys W) }) ∧
    (¬MhSpec { has := fun W _ => return true }) ∧
    (¬MhSpec { has := fun W k => low (W.exists_ (str k)) }) :=
  ⟨fun H => (ko (mh_spec.has _ _ (hw)), 4, s0) (H.has _ _ (hw)),
   fun H => (ko (mh_spec.has _ _ (hw)), 2, s0) (H.has _ _ (hw)),
   fun H => (ko (mh_spec.has _ _ (hw)), 2, s0) (H.has _ _ (hw))⟩
/-- `len`: the number of files; the greatest key; each number once -/
theorem len_wrong : (¬MhSpec { len := fun W _ => do return (← low (W.listdir (← self_).path)).length }) ∧
    (¬MhSpec { len := fun W _ => do return ((← iterkeys W).max?.getD 0).toNat }) ∧
    (¬MhSpec { len := fun W _ => do return (← iterkeys W).eraseDups.length }) :=
  ⟨fun H => (ko (mh_spec.len _ _ (hw)), (), s0) (H.len _ _ (hw)),
   fun H => (ko (mh_spec.len _ _ (hw)), (), s0) (H.len _ _ (hw)),
   fun H => (ko (mh_spec.len _ _ (hw (names := fun _ => [cs "1", cs "01"]))), (), s0) (H.len _ _ (hw (names := fun _ => [cs "1", cs "01"])))⟩
/-- `openSeq`: never made; always as text; always binary; made anew; only one try -/
theorem openSeq_wrong : (¬MhSpec { openSeq := fun W a => do let p := pj (← self_).path (cs ".mh_sequences"); if a.2 = true then low (W.openT p (cs "r+")) else low (W.openF p (cs "r+b")) }) ∧
    (¬MhSpec { openSeq := fun W a => Mh.openSeq W true a.1 }) ∧
    (¬MhSpec { openSeq := fun W a => Mh.openSeq W false a.1 }) ∧
    (¬MhSpec { openSeq := fun W a => do let p := pj (← self_).path (cs ".mh_sequences"); if a.2 = true then low (W.openT p (cs "w+")) else low (W.openF p (cs "w+b")) }) ∧
    (¬MhSpec { openSeq := fun W a => Mh.openSeq { W with isA := fun n e => n ≠ "FileExistsError" && W.isA n e } a.2 a.1 }) :=
  ⟨fun H => (ko (mh_spec.openSeq _ _ (hw [("open", FN)])), (9, false), s0) (H.openSeq _ _ (hw [("open", FN)])),
   fun H => (ko (mh_spec.openSeq _ _ (hw)), (9, false), s0) (H.openSeq _ _ (hw)),
   fun H => (ko (mh_spec.openSeq _ _ (hw)), (9, true), s0) (H.openSeq _ _ (hw)),
   fun H => (ko (mh_spec.openSeq _ _ (hw)), (9, false), s0) (H.openSeq _ _ (hw)),
   fun H => (ko (mh_spec.openSeq _ _ hwx), (2, false), s0) (H.openSeq _ _ hwx)⟩
/-- `lock`: locked twice; the mailbox does not note it; only the file is opened; no file after an exception -/
theorem lock_wrong : (¬MhSpec { lock := fun W n => do set_ (fun s => { s with locked := false }); Mh.lock W n }) ∧
    (¬MhSpec { lock := fun W n => do Mh.lock W n; set_ fun s => { s with locked := false } }) ∧
    (¬MhSpec { lock := fun W n => do if (← self_).locked = false then let f ← Mh.openSeq W false n; set_ fun s => { s with file := some f, locked := true } }) ∧
    (¬MhSpec { lock := fun W n => catch_ (fun _ => true) (Mh.lock W n) fun e => do set_ (fun s => { s with file := none }); raise e }) :=
  ⟨fun H => (ko (mh_spec.lock _ _ (hw)), 9, sl) (H.lock _ _ (hw)),
   fun H => (ko (mh_spec.lock _ _ (hw)), 9, s0) (H.lock _ _ (hw)),
   fun H => (ko (mh_spec.lock _ _ (hw)), 9, s0) (H.lock _ _ (hw)),
   fun H => (ko (mh_spec.lock _ _ (hw [("lockf", KI)])), 9, s0) (H.lock _ _ (hw [("lockf", KI)]))⟩
/-- `unlock`: also if it is not locked; the file is not closed; it stays locked; no error without a file -/
theorem unlock_wrong : (¬MhSpec { unlock := fun W _ => do set_ (fun s => { s with locked := true }); Mh.unlock W }) ∧
    (¬MhSpec { unlock := fun W _ => Mh.unlock { W with close := fun _ => return () } }) ∧
    (¬MhSpec { unlock := fun W _ => do let l := (← self_).locked; Mh.unlock W; set_ fun s => { s with locked := l } }) ∧
    (¬MhSpec { unlock := fun W _ => catch_ (W.isA "AttributeError") (Mh.unlock W) fun _ => return () }) :=
  ⟨fun H => (ko (mh_spec.unlock _ _ (hw)), (), s0) (H.unlock _ _ (hw)),
   fun H => (ko (mh_spec.unlock _ _ (hw)), (), sl) (H.unlock _ _ (hw)),
   fun H => (ko (mh_spec.unlock _ _ (hw)), (), sl) (H.unlock _ _ (hw)),
   fun H => (ko (mh_spec.unlock _ _ (hw)), (), sn) (H.unlock _ _ (hw))⟩
/-- `close`: also if it is not locked; the file is not closed; it stays locked; no error without a file -/
theorem close_wrong : (¬MhSpec { close := fun W _ => do set_ (fun s => { s with locked := true }); Mh.unlock W }) ∧
    (¬MhSpec { close := fun W _ => Mh.unlock { W with close := fun _ => return () } }) ∧
    (¬MhSpec { close := fun W _ => do let l := (← self_).locked; Mh.unlock W; set_ fun s => { s with locked := l } }) ∧
    (¬MhSpec { close := fun W _ => catch_ (W.isA "AttributeError") (Mh.unlock W) fun _ => return () }) :=
  ⟨fun H => (ko (mh_spec.close _ _ (hw)), (), s0) (H.close _ _ (hw)),
   fun H => (ko (mh_spec.close _ _ (hw)), (), sl) (H.close _ _ (hw)),
   fun H => (ko (mh_spec.close _ _ (hw)), (), sl) (H.close _ _ (hw)),
   fun H => (ko (mh_spec.close _ _ (hw)), (), sn) (H.close _ _ (hw))⟩
/-- `folders`: files too; only with a dot; the paths -/
theorem folders_wrong : (¬MhSpec { folders := fun W _ => listFolders { W with isdir := fun p => do let _ ← W.isdir p; return true } }) ∧
    (¬MhSpec { folders := fun W _ => do return (← listFolders W).filter fun e => e.head? = some 46 }) ∧
    (¬MhSpec { folders := fun W _ => do let p := (← self_).path; return (← listFolders W).map (pj p) }) :=
  ⟨fun H => (ko (mh_spec.folders _ _ (hw)), (), s0) (H.folders _ _ (hw)),
   fun H => (ko (mh_spec.folders _ _ (hw)), (), s0) (H.folders _ _ (hw)),
   fun H => (ko (mh_spec.folders _ _ (hw)), (), s0) (H.folders _ _ (hw))⟩
/-- `folder`: it is made; without the factory; with a dot -/
theorem folder_wrong : (¬MhSpec { folder := fun W n => do let s ← self_; low (Mh.init W (pj s.path n) s.factory true) }) ∧
    (¬MhSpec { folder := fun W n => do let s ← self_; low (Mh.init W (pj s.path n) none false) }) ∧
    (¬MhSpec { folder := fun W n => do let s ← self_; low (Mh.init W (pj s.path (46 :: n)) s.factory false) }) :=
  ⟨fun H => (ko (mh_spec.folder _ _ (hw (ex := false))), (cs "f"), s0) (H.folder _ _ (hw (ex := false))),
   fun H => (ko (mh_spec.folder _ _ (hw)), (cs "f"), sf) (H.folder _ _ (hw)),
   fun H => (ko (mh_spec.folder _ _ (hw)), (cs "f"), s0) (H.folder _ _ (hw))⟩
/-- `addFolder`: it is not made; without the factory; with a dot -/
theorem addFolder_wrong : (¬MhSpec { addFolder := fun W n => getFolder W n }) ∧
    (¬MhSpec { addFolder := fun W n => do let s ← self_; low (Mh.init W (pj s.path n) none true) }) ∧
    (¬MhSpec { addFolder := fun W n => do let s ← self_; low (Mh.init W (pj s.path (46 :: n)) s.factory true) }) :=
  ⟨fun H => (ko (mh_spec.addFolder _ _ (hw (ex := false))), (cs "f"), s0) (H.addFolder _ _ (hw (ex := false))),
   fun H => (ko (mh_spec.addFolder _ _ (hw)), (cs "f"), sf) (H.addFolder _ _ (hw)),
   fun H => (ko (mh_spec.addFolder _ _ (hw)), (cs "f"), s0) (H.addFolder _ _ (hw))⟩
/-- `rmFolder`: also with messages; .mh_sequences stays; .mh_sequences has to be there; the path of the folder in the error -/
theorem rmFolder_wrong : (¬MhSpec { rmFolder := fun W n => removeFolder { W with listdir := fun p => do return (← W.listdir p).take 0 } n }) ∧
    (¬MhSpec { rmFolder := fun W n => removeFolder { W with remove := fun _ => return () } n }) ∧
    (¬MhSpec { rmFolder := fun W n => do low (W.remove (pj (pj (← self_).path n) (cs ".mh_sequences"))); low (W.rmdir (pj (← self_).path n)) }) ∧
    (¬MhSpec { rmFolder := fun W n => do let p := pj (← self_).path n; catch_ (W.isA "NotEmptyError") (removeFolder W n) fun _ => raise (.named "NotEmptyError" (Zf.str (cs "Folder not empty: " ++ p))) }) :=
  ⟨fun H => (ko (mh_spec.rmFolder _ _ (hw)), (cs "g"), s0) (H.rmFolder _ _ (hw)),
   fun H => (ko (mh_spec.rmFolder _ _ (hw)), (cs "f"), s0) (H.rmFolder _ _ (hw)),
   fun H => (ko (mh_spec.rmFolder _ _ (hw)), (cs "e"), s0) (H.rmFolder _ _ (hw)),
   fun H => (ko (mh_spec.rmFolder _ _ (hw)), (cs "g"), s0) (H.rmFolder _ _ (hw))⟩
/-- `getSeq`: also numbers without a message; a bad line is passed by; without the last number of a row; no file is an error; the file stays open -/
theorem getSeq_wrong : (¬MhSpec { getSeq := fun W n => getSequences { W with listdir := fun p => do let _ ← W.listdir p; return [cs "1", cs "2", cs "3", cs "4", cs "5", cs "6", cs "7", cs "8", cs "9"] } n }) ∧
    (¬MhSpec { getSeq := fun W n => getSequences { W with nextLine := fun f => do match ← W.nextLine f with | some l => return some (if (parse [] l).isSome = true then l else cs "a:") | none => return none } n }) ∧
    (¬MhSpec { getSeq := fun W n => do return (← getSequences W n).map fun p => (p.1, p.2.filter (· ≠ 7)) }) ∧
    (¬MhSpec { getSeq := fun W n => getSequences { W with isA := fun n e => n ≠ "FileNotFoundError" && W.isA n e } n }) ∧
    (¬MhSpec { getSeq := fun W n => getSequences { W with close := fun _ => return () } n }) :=
  ⟨fun H => (ko (mh_spec.getSeq _ _ (hw)), 9, s0) (H.getSeq _ _ (hw)),
   fun H => (ko (mh_spec.getSeq _ _ (hw (lines := [cs "un 2\n", cs "x:3\n"]))), 9, s0) (H.getSeq _ _ (hw (lines := [cs "un 2\n", cs "x:3\n"]))),
   fun H => (ko (mh_spec.getSeq _ _ (hw (lines := [cs "x:2-7"]))), 9, s0) (H.getSeq _ _ (hw (lines := [cs "x:2-7"]))),
   fun H => (ko (mh_spec.getSeq _ _ (hw [("opent", FN)])), 9, s0) (H.getSeq _ _ (hw [("opent", FN)])),
   fun H => (ko (mh_spec.getSeq _ _ (hw)), 9, s0) (H.getSeq _ _ (hw))⟩
/-- `setSeq`: each number alone; also sequences without a key; not emptied; not sorted; the file stays open after an exception -/
theorem setSeq_wrong : (¬MhSpec { setSeq := fun W a => do let f ← Mh.openSeq W true a.1; finallyX (do let k ← low (W.osTrunc (W.nameOf f)); low (W.osClose k); a.2.forM fun p => if p.2 = [] then pure () else do low (W.writeT f (p.1 ++ [58])); (sortS p.2).forM (fun k => low (W.writeT f (cs " " ++ str k))); low (W.writeT f [10])) (low (syncClose W.toLkW f)) }) ∧
    (¬MhSpec { setSeq := fun W a => Mh.setSequences W a.1 (a.2.map fun p => (p.1, if p.2 = [] then [0] else p.2)) }) ∧
    (¬MhSpec { setSeq := fun W a => Mh.setSequences { W with osTrunc := fun _ => return 4 } a.1 a.2 }) ∧
    (¬MhSpec { setSeq := fun W a => do let f ← Mh.openSeq W true a.1; finallyX (do let k ← low (W.osTrunc (W.nameOf f)); low (W.osClose k); a.2.forM fun p => if p.2 = [] then pure () else do low (W.writeT f (p.1 ++ [58])); seqKeys W f p.2 none false) (low (syncClose W.toLkW f)) }) ∧
    (¬MhSpec { setSeq := fun W a => do let f ← Mh.openSeq W true a.1; let k ← low (W.osTrunc (W.nameOf f)); low (W.osClose k); seqAll W f a.2; low (syncClose W.toLkW f) }) :=
  ⟨fun H => (ko (mh_spec.setSeq _ _ (hw)), (9, [(cs "a", [5, 3, 4, 4, 9]), (cs "b", []), (cs "c", [1, 2])]), s0) (H.setSeq _ _ (hw)),
   fun H => (ko (mh_spec.setSeq _ _ (hw)), (9, [(cs "a", [5, 3, 4, 4, 9]), (cs "b", []), (cs "c", [1, 2])]), s0) (H.setSeq _ _ (hw)),
   fun H => (ko (mh_spec.setSeq _ _ (hw)), (9, [(cs "a", [5, 3, 4, 4, 9]), (cs "b", []), (cs "c", [1, 2])]), s0) (H.setSeq _ _ (hw)),
   fun H => (ko (mh_spec.setSeq _ _ (hw)), (9, [(cs "a", [5, 3, 4, 4, 9]), (cs "b", []), (cs "c", [1, 2])]), s0) (H.setSeq _ _ (hw)),
   fun H => (ko (mh_spec.setSeq _ _ (hw [("writet", E1)])), (9, [(cs "a", [5, 3, 4, 4, 9]), (cs "b", []), (cs "c", [1, 2])]), s0) (H.setSeq _ _ (hw [("writet", E1)]))⟩
/-- `pack`: the sequences keep the old numbers; the old files stay; the next key is not noted; the sequences are written also without a change; the numbers begin with 0 -/
theorem pack_wrong : (¬MhSpec { pack := fun W n => do let d ← getSequences W n; let (c, p) ← moves W (← iterkeys W) 0; set_ (fun s => { s with nextKey := some (p + 1) }); if c ≠ [] then setSequences W n d }) ∧
    (¬MhSpec { pack := fun W n => Mh.pack { W with unlink := fun _ => return () } n }) ∧
    (¬MhSpec { pack := fun W n => do let k := (← self_).nextKey; Mh.pack W n; set_ fun s => { s with nextKey := k } }) ∧
    (¬MhSpec { pack := fun W n => do Mh.pack W n; setSequences W n (← getSequences W n) }) ∧
    (¬MhSpec { pack := fun W n => do let d ← getSequences W n; let (c, p) ← moves W (← iterkeys W) (-1); set_ (fun s => { s with nextKey := some (p + 1) }); if c ≠ [] then setSequences W n (d.map fun p => (p.1, c.foldl renum p.2)) }) :=
  ⟨fun H => (ko (mh_spec.pack _ _ (hw)), 9, s0) (H.pack _ _ (hw)),
   fun H => (ko (mh_spec.pack _ _ (hw)), 9, s0) (H.pack _ _ (hw)),
   fun H => (ko (mh_spec.pack _ _ (hw)), 9, s0) (H.pack _ _ (hw)),
   fun H => (ko (mh_spec.pack _ _ (hw (names := fun _ => [cs "1"]))), 9, s0) (H.pack _ _ (hw (names := fun _ => [cs "1"]))),
   fun H => (ko (mh_spec.pack _ _ (hw)), 9, s0) (H.pack _ _ (hw))⟩
/-- `dumpSeq`: not taken away from the others; new sequences are lost; only the sequences of the message -/
theorem dumpSeq_wrong : (¬MhSpec { dumpSeq := fun W a => do let d ← getSequences W a.1; setSequences W a.1 ((merged a.2.1 a.2.2 d).map fun p => if p.1 ∈ a.2.1 then p else (p.1, p.2 ++ [a.2.2])) }) ∧
    (¬MhSpec { dumpSeq := fun W a => do let d ← getSequences W a.1; setSequences W a.1 ((merged a.2.1 a.2.2 d).filter fun p => p.1 ∈ d.map (·.1)) }) ∧
    (¬MhSpec { dumpSeq := fun W a => do let _ ← getSequences W a.1; setSequences W a.1 (a.2.1.map fun s => (s, [a.2.2])) }) :=
  ⟨fun H => (ko (mh_spec.dumpSeq _ _ (hw)), (9, [cs "un"], 7), s0) (H.dumpSeq _ _ (hw)),
   fun H => (ko (mh_spec.dumpSeq _ _ (hw)), (9, [cs "new"], 10), s0) (H.dumpSeq _ _ (hw)),
   fun H => (ko (mh_spec.dumpSeq _ _ (hw)), (9, [cs "un"], 10), s0) (H.dumpSeq _ _ (hw))⟩
/-- `flush` closes the mailbox. -/
theorem flush_wrong : ¬MhSpec { flush := set_ fun s => { s with locked := false, file := none } } :=
  fun H => absurd (congrArg (fun r => r.2.1.locked) (H.flush _ _ sl)) (by decide)
end PyLean.TextLibs.Mb.Mh
