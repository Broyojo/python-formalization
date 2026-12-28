import PyLean.TextLibs.Mb.MaildirSpec
import PyLean.TextLibs.Mb.SingleWrong

/-! Wrong functions for `Maildir`: none fulfils the statement. -/

set_option linter.unusedVariables false
set_option maxRecDepth 40000
namespace PyLean.TextLibs.Mb.Md

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Ta
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B low self_ set_ lift)
open PyLean.TextLibs.Taf (catch_)
open PyLean.TextLibs.Taf.Rw (Wd note nn E1 KI)
open PyLean.TextLibs.Sh (Only Ret Err)
open PyLean.Binary64 (F64)

/-- `p` ends with `t`. -/
def tails (t : String) (p : T) : Bool := (cs t).isSuffixOf p
/-- The names in the directories -/
def nn0 (p : T) : List T := if tails "cur" p = true then [cs "a:2,S", cs ".x", cs "d"] else if tails "new" p = true then [cs "n"] else if tails "tmp" p = true then [cs "t1", cs "t2"] else [cs ".f", cs "f", cs ".g", cs "."]
/-- With the file that `add` makes in `mw`, whose name is `f5`; and a folder without messages, with a directory `d` in it if its name is `d` -/
def nt (p : T) : List T := if tails "new" p = true then [cs "f5:2,T"] else nn0 p
def nf (p : T) : List T := if tails "cur" p = true ∨ tails "new" p = true then [cs ".x"] else if tails ".d" p = true then [cs "new", cs "cur", cs "tmp", cs "d"] else [cs "new", cs "cur", cs "tmp"]
/-- The steps are noted, and those of the list raise. `d` and `.f` are directories; the file t1 was read at 0 and the others at 100000. -/
def mw (bad : List (String × PyExc) := []) (ex : Bool := true) (mt : Int := 5) (now : Int := 1000) (ls : B := [10]) (names : T → List T := nn0) : MdW Wd Nat :=
  { SF.fw bad ls with
    now := note bad "now" [] (fl now), exists_ := fun p => note bad "exists" [p] ex, mtime := fun p => note bad "mtime" [p] (fl mt)
    atime := fun p => note bad "atime" [p] (fl (if tails "1" p = true then 0 else 100000)), utime := fun p a m => note bad "utime" [p, [a.bits], [m.bits]] ()
    isdir := fun p => note bad "isdir" [p] (tails "d" p || tails ".f" p), listdir := fun p => note bad "listdir" [p] (names p), mkdir := fun p => note bad "mkdir" [p] (), rmdir := fun p => note bad "rmdir" [p] ()
    look := fun p => note bad "look" [p] (), osOpen := fun p => note bad "osopen" [p] 3, osClose := fun n => note bad "osclose" [nn n] (), walk := fun p => note bad "walk" [p] 1
    walkNext := fun n u => match note bad "walknext" [[n]] () u with
      | (.error e, u) => (.error e, u)
      | (.ok _, u) => (.ok (if u.pos = 0 then some (cs "r", [cs "d1"], [cs "f1"]) else none), { u with pos := u.pos + 1 })
    build := fun g f => note bad "build" [g.toList, [f]] 7, setSub := fun m t => note bad "setsub" [[m], t] (), setInf := fun m t => note bad "setinf" [[m], t] (), setDat := fun m d => note bad "setdat" [[m], [d.bits]] ()
    openF := fun p m => note bad "open" [p, m] 5
    host := note bad "host" [] (cs "h/:") }
def FN : PyExc := .named "FileNotFoundError" "x"
/-- The name in tmp is free. -/
def mwn : MdW Wd Nat := mw [("look", FN)]
def w0 : Wd := { data := [97, 13, 10, 98, 10] }
/-- Three keys; the table was read at 0, and nothing is newer than 5. -/
def m2 : Mdir := ⟨cs "p", none, cs "p/tmp", cs "p/new", cs "p/cur", [(cs "a", cs "cur/a:2,S"), (cs "b", cs "new/b")], fl 5, fl 5, fl 0, tenth, 58, 1, none⟩
def s2 : Mdir × Wd := (m2, w0)
def sf : Mdir × Wd := ({ m2 with factory := some 3 }, w0)
def s2p : Mdir × Wd := (m2, { w0 with pos := 4 })
/-- With an info that has a separator, and one that is no list of flags -/
def s3 : Mdir × Wd := ({ m2 with toc := [(cs "a", cs "cur/a:1,x:y"), (cs "b", cs "cur/b:1,x")] }, w0)
def ka : T := cs "a"
def kb : T := cs "b"
/-- A message of bytes, and a MaildirMessage -/
def mp : MIn := ⟨.bytes [97, 10], none⟩
def mm : MIn := ⟨.bytes [97, 10], some (cs "cur", cs "2,S", fl 9)⟩
/-- `init`: the directories are made without create; tmp is not made; the path is not made absolute; a skew of 0 -/
theorem init_wrong : (¬MdSpec { init := fun W a => Md.init W a.1 a.2.1 true a.2.2.2 }) ∧
    (¬MdSpec { init := fun W a => Md.init { W with mkdir := fun p => if tails "tmp" p = true then return () else W.mkdir p } a.1 a.2.1 a.2.2.1 a.2.2.2 }) ∧
    (¬MdSpec { init := fun W a => Md.init { W with box := { W.box with abspath := fun p => return p } } a.1 a.2.1 a.2.2.1 a.2.2.2 }) ∧
    (¬MdSpec { init := fun W a => do return { ← Md.init W a.1 a.2.1 a.2.2.1 a.2.2.2 with skew := fl 0 } }) :=
  ⟨fun H => (ko (md_spec.init _ _ (mw (ex := false))), (cs "p", none, false, 1), w0) (H.init _ _ (mw (ex := false))),
   fun H => (ko (md_spec.init _ _ (mw (ex := false))), (cs "p", none, true, 1), w0) (H.init _ _ (mw (ex := false))),
   fun H => (ko (md_spec.init _ _ (mw)), (cs "p", none, true, 1), w0) (H.init _ _ (mw)),
   fun H => (ko (md_spec.init _ _ (mw)), (cs "p", none, true, 1), w0) (H.init _ _ (mw))⟩
/-- `create`: the counter stays; the name of the host as it is; every exception of the opening is taken for a clash; every exception of stat is taken for a missing file; no look before -/
theorem create_wrong : (¬MdSpec { create := fun W _ => do let c := (← self_).count; let r ← createTmp W; set_ fun s => { s with count := c }; return r }) ∧
    (¬MdSpec { create := fun W _ => createTmp { W with host := do let h ← W.host; return h.map fun c => if c = 47 then 95 else c } }) ∧
    (¬MdSpec { create := fun W _ => createTmp { W with isA := fun n e => n = "FileExistsError" || W.isA n e, look := fun p => do W.look p } }) ∧
    (¬MdSpec { create := fun W _ => createTmp { W with isA := fun n e => n = "FileNotFoundError" || W.isA n e } }) ∧
    (¬MdSpec { create := fun W _ => createTmp { W with look := fun _ => raise FN } }) :=
  ⟨fun H => (ko (md_spec.create _ _ mwn), (), s2) (H.create _ _ mwn),
   fun H => (ko (md_spec.create _ _ mwn), (), s2) (H.create _ _ mwn),
   fun H => (ko (md_spec.create _ _ (mw [("look", FN), ("open", E1)])), (), s2) (H.create _ _ (mw [("look", FN), ("open", E1)])),
   fun H => (ko (md_spec.create _ _ (mw [("look", E1)])), (), s2) (H.create _ _ (mw [("look", E1)])),
   fun H => (ko (md_spec.create _ _ (mw)), (), s2) (H.create _ _ (mw))⟩
/-- `refresh`: the table is always made anew; never read again within 2 seconds; the time of new is not asked for if cur is newer; directories are messages too; names with a dot are messages too; the time of the reading is not noted -/
theorem refresh_wrong : (¬MdSpec { refresh := fun W _ => rescan W }) ∧
    (¬MdSpec { refresh := fun W _ => do let t ← low W.now; if F64.gt (F64.sub t (← self_).read) (fl 2) = true then rescan W }) ∧
    (¬MdSpec { refresh := fun W _ => do if (← newer W true) = false then let _ ← newer W false; rescan W }) ∧
    (¬MdSpec { refresh := fun W _ => Md.refresh { W with isdir := fun p => do let _ ← W.isdir p; return false } }) ∧
    (¬MdSpec { refresh := fun W _ => Md.refresh { W with listdir := fun p => do return (← W.listdir p).map fun t => t.filter (· ≠ 46) } }) ∧
    (¬MdSpec { refresh := fun W _ => do let t := (← self_).read; Md.refresh W; set_ fun s => { s with read := t } }) :=
  ⟨fun H => (ko (md_spec.refresh _ _ (mw)), (), s2) (H.refresh _ _ (mw)),
   fun H => (ko (md_spec.refresh _ _ (mw)), (), s2) (H.refresh _ _ (mw)),
   fun H => (ko (md_spec.refresh _ _ (mw (mt := 9))), (), s2) (H.refresh _ _ (mw (mt := 9))),
   fun H => (ko (md_spec.refresh _ _ (mw (mt := 9))), (), s2) (H.refresh _ _ (mw (mt := 9))),
   fun H => (ko (md_spec.refresh _ _ (mw (mt := 9))), (), s2) (H.refresh _ _ (mw (mt := 9))),
   fun H => (ko (md_spec.refresh _ _ (mw (mt := 9))), (), s2) (H.refresh _ _ (mw (mt := 9)))⟩
/-- `lookup`: the path is not checked; no refresh; a missing key gives an empty path; only the name -/
theorem lookup_wrong : (¬MdSpec { lookup := fun W k => do match getD_ (← self_).toc k with | some p => return p | none => Md.lookup W k }) ∧
    (¬MdSpec { lookup := fun W k => do match getD_ (← self_).toc k with | some p => return p | none => raise (missing k) }) ∧
    (¬MdSpec { lookup := fun W k => catch_ (W.isA "KeyError") (Md.lookup W k) fun _ => return [] }) ∧
    (¬MdSpec { lookup := fun W k => do return (psplit (← Md.lookup W k)).2 }) :=
  ⟨fun H => (ko (md_spec.lookup _ _ (mw (ex := false))), ka, s2) (H.lookup _ _ (mw (ex := false))),
   fun H => (ko (md_spec.lookup _ _ (mw (mt := 9))), (cs "n"), s2) (H.lookup _ _ (mw (mt := 9))),
   fun H => (ko (md_spec.lookup _ _ (mw)), (cs "zz"), s2) (H.lookup _ _ (mw)),
   fun H => (ko (md_spec.lookup _ _ (mw)), ka, s2) (H.lookup _ _ (mw))⟩
/-- `add`: the info is lost; always into new; the date is not set; the file in tmp stays; a clash is no error; renamed, never linked -/
theorem add_wrong : (¬MdSpec { add := fun W a => Md.add W a.1 { a.2 with md := a.2.md.map fun d => (d.1, [], d.2.2) } }) ∧
    (¬MdSpec { add := fun W a => Md.add W a.1 { a.2 with md := a.2.md.map fun d => (cs "new", d.2) } }) ∧
    (¬MdSpec { add := fun W a => Md.add { W with utime := fun _ _ _ => return () } a.1 a.2 }) ∧
    (¬MdSpec { add := fun W a => Md.add { W with remove := fun _ => return () } a.1 a.2 }) ∧
    (¬MdSpec { add := fun W a => Md.add { W with errno := fun _ _ => false } a.1 a.2 }) ∧
    (¬MdSpec { add := fun W a => Md.add { W with link := W.rename } a.1 a.2 }) :=
  ⟨fun H => (ko (md_spec.add _ _ mwn), (9, mm), s2) (H.add _ _ mwn),
   fun H => (ko (md_spec.add _ _ mwn), (9, mm), s2) (H.add _ _ mwn),
   fun H => (ko (md_spec.add _ _ mwn), (9, mm), s2) (H.add _ _ mwn),
   fun H => (ko (md_spec.add _ _ mwn), (9, mp), s2) (H.add _ _ mwn),
   fun H => (ko (md_spec.add _ _ (mw [("look", FN), ("link", .named "OSError" "EEXIST")])), (9, mp), s2) (H.add _ _ (mw [("look", FN), ("link", .named "OSError" "EEXIST")])),
   fun H => (ko (md_spec.add _ _ mwn), (9, mp), s2) (H.add _ _ mwn)⟩
/-- `remove`: a missing key is no error; the key is taken out of the table too; the path is not that of the mailbox -/
theorem remove_wrong : (¬MdSpec { remove := fun W k => catch_ (W.isA "KeyError") (Md.remove W k) fun _ => return () }) ∧
    (¬MdSpec { remove := fun W k => do Md.remove W k; set_ fun s => { s with toc := s.toc.filter fun p => p.1 ≠ k } }) ∧
    (¬MdSpec { remove := fun W k => do let p ← Md.lookup W k; low (W.remove p) }) :=
  ⟨fun H => (ko (md_spec.remove _ _ (mw)), (cs "zz"), s2) (H.remove _ _ (mw)),
   fun H => (ko (md_spec.remove _ _ (mw)), ka, s2) (H.remove _ _ (mw)),
   fun H => (ko (md_spec.remove _ _ (mw)), ka, s2) (H.remove _ _ (mw))⟩
/-- `discard`: a missing key is an error; a file that is gone is an error; nothing is an error -/
theorem discard_wrong : (¬MdSpec { discard := Md.remove }) ∧
    (¬MdSpec { discard := fun W k => catch_ (W.isA "KeyError") (Md.remove W k) fun _ => return () }) ∧
    (¬MdSpec { discard := fun W k => catch_ (fun _ => true) (Md.remove W k) fun _ => return () }) :=
  ⟨fun H => (ko (md_spec.discard _ _ (mw)), (cs "zz"), s2) (H.discard _ _ (mw)),
   fun H => (ko (md_spec.discard _ _ (mw [("remove", FN)])), ka, s2) (H.discard _ _ (mw [("remove", FN)])),
   fun H => (ko (md_spec.discard _ _ (mw [("remove", E1)])), ka, s2) (H.discard _ _ (mw [("remove", E1)]))⟩
/-- `set`: the old info is lost; the old message stays; a missing key is added; the place of the old one for every message -/
theorem set_wrong : (¬MdSpec { set := fun W a => do let _ ← Md.lookup W a.2.1; let t ← Md.add W a.1 a.2.2; let p ← Md.lookup W t; Md.discard W a.2.1; low (W.rename (pj (← self_).path p) (pj (pj (← self_).path (psplit p).1) a.2.1)) }) ∧
    (¬MdSpec { set := fun W a => setitem { W with remove := fun p => if p = cs "p/cur/a:2,S" then return () else W.remove p } a.1 a.2.1 a.2.2 }) ∧
    (¬MdSpec { set := fun W a => catch_ (W.isA "KeyError") (setitem W a.1 a.2.1 a.2.2) fun _ => do let _ ← Md.add W a.1 a.2.2 }) ∧
    (¬MdSpec { set := fun W a => setitem W a.1 a.2.1 { a.2.2 with md := none } }) :=
  ⟨fun H => (ko (md_spec.set _ _ (mw [("look", FN)] (mt := 9) (names := nt))), (9, ka, mp), s2) (H.set _ _ (mw [("look", FN)] (mt := 9) (names := nt))),
   fun H => (ko (md_spec.set _ _ (mw [("look", FN)] (mt := 9) (names := nt))), (9, ka, mp), s2) (H.set _ _ (mw [("look", FN)] (mt := 9) (names := nt))),
   fun H => (ko (md_spec.set _ _ (mw)), (9, cs "zz", mp), s2) (H.set _ _ (mw)),
   fun H => (ko (md_spec.set _ _ (mw [("look", FN)] (mt := 9) (names := nt))), (9, ka, mm), s2) (H.set _ _ (mw [("look", FN)] (mt := 9) (names := nt)))⟩
/-- `message`: the file stays open; the factory is not asked; no info; the date is the time of now -/
theorem message_wrong : (¬MdSpec { message := fun W k => getMessage { W with close := fun _ => return () } k }) ∧
    (¬MdSpec { message := fun W k => do let g := (← self_).factory; set_ fun s => { s with factory := none }; let r ← getMessage W k; set_ (fun s => { s with factory := g }); return r }) ∧
    (¬MdSpec { message := fun W k => getMessage { W with setInf := fun _ _ => return () } k }) ∧
    (¬MdSpec { message := fun W k => getMessage { W with mtime := fun _ => W.now } k }) :=
  ⟨fun H => (ko (md_spec.message _ _ (mw)), ka, s2) (H.message _ _ (mw)),
   fun H => (ko (md_spec.message _ _ (mw)), ka, sf) (H.message _ _ (mw)),
   fun H => (ko (md_spec.message _ _ (mw)), ka, s2) (H.message _ _ (mw)),
   fun H => (ko (md_spec.message _ _ (mw)), ka, s2) (H.message _ _ (mw))⟩
/-- `bytes`: the line ends as they are; the file stays open; only the first line -/
theorem bytes_wrong : (¬MdSpec { bytes := fun W k => getBytes { W with linesep := [10] } k }) ∧
    (¬MdSpec { bytes := fun W k => getBytes { W with close := fun _ => return () } k }) ∧
    (¬MdSpec { bytes := fun W k => getBytes { W with read := fun f _ => W.readline f } k }) :=
  ⟨fun H => (ko (md_spec.bytes _ _ (mw (ls := [13, 10]))), ka, s2) (H.bytes _ _ (mw (ls := [13, 10]))),
   fun H => (ko (md_spec.bytes _ _ (mw)), ka, s2) (H.bytes _ _ (mw)),
   fun H => (ko (md_spec.bytes _ _ (mw)), ka, s2) (H.bytes _ _ (mw))⟩
/-- `file`: the file is closed; another mode; the place is always 0 -/
theorem file_wrong : (¬MdSpec { file := fun W k => do let r ← getFile W k; (match r.file with | some f => low (W.close f) | none => pure ()); return r }) ∧
    (¬MdSpec { file := fun W k => getFile { W with openF := fun p _ => W.openF p (cs "rb+") } k }) ∧
    (¬MdSpec { file := fun W k => getFile { W with tell := fun _ => return 0 } k }) :=
  ⟨fun H => (ko (md_spec.file _ _ (mw)), ka, s2) (H.file _ _ (mw)),
   fun H => (ko (md_spec.file _ _ (mw)), ka, s2) (H.file _ _ (mw)),
   fun H => (ko (md_spec.file _ _ (mw)), ka, s2p) (H.file _ _ (mw))⟩
/-- `info`: with the separator; what is behind the first separator; a missing key has no info -/
theorem info_wrong : (¬MdSpec { info := fun W k => do let r ← getInfo W k; return if r = [] then [] else 58 :: r }) ∧
    (¬MdSpec { info := fun W k => do return ((← Md.lookup W k).dropWhile (· ≠ 58)).drop 1 }) ∧
    (¬MdSpec { info := fun W k => catch_ (W.isA "KeyError") (getInfo W k) fun _ => return [] }) :=
  ⟨fun H => (ko (md_spec.info _ _ (mw)), ka, s2) (H.info _ _ (mw)),
   fun H => (ko (md_spec.info _ _ (mw)), ka, s3) (H.info _ _ (mw)),
   fun H => (ko (md_spec.info _ _ (mw)), (cs "zz"), s2) (H.info _ _ (mw))⟩
/-- `setInfo`: the table keeps the old path; a separator also before an empty info; renamed also if nothing changes; anything is taken for a text -/
theorem setInfo_wrong : (¬MdSpec { setInfo := fun W a => do let t := (← self_).toc; Md.setInfo W a.1 a.2; set_ fun s => { s with toc := t } }) ∧
    (¬MdSpec { setInfo := fun W a => Md.setInfo W a.1 (match a.2 with | .inl [] => .inl [32] | x => x) }) ∧
    (¬MdSpec { setInfo := fun W a => do Md.setInfo W a.1 a.2; let p ← Md.lookup W a.1; low (W.rename p p) }) ∧
    (¬MdSpec { setInfo := fun W a => Md.setInfo W a.1 (match a.2 with | .inr t => .inl t | x => x) }) :=
  ⟨fun H => (ko (md_spec.setInfo _ _ (mw)), (ka, .inl (cs "1,x")), s2) (H.setInfo _ _ (mw)),
   fun H => (ko (md_spec.setInfo _ _ (mw)), (ka, .inl []), s2) (H.setInfo _ _ (mw)),
   fun H => (ko (md_spec.setInfo _ _ (mw)), (ka, .inl (cs "2,S")), s2) (H.setInfo _ _ (mw)),
   fun H => (ko (md_spec.setInfo _ _ (mw)), (ka, .inr (cs "x")), s2) (H.setInfo _ _ (mw))⟩
/-- `flags`: the whole info; what is behind the second character; the info that does not begin with 2, as it is -/
theorem flags_wrong : (¬MdSpec { flags := getInfo }) ∧
    (¬MdSpec { flags := fun W k => do return (← getInfo W k).drop 2 }) ∧
    (¬MdSpec { flags := fun W k => do let i ← getInfo W k; return if (cs "2,").isPrefixOf i = true then i.drop 2 else i }) :=
  ⟨fun H => (ko (md_spec.flags _ _ (mw)), ka, s2) (H.flags _ _ (mw)),
   fun H => (ko (md_spec.flags _ _ (mw)), kb, s3) (H.flags _ _ (mw)),
   fun H => (ko (md_spec.flags _ _ (mw)), kb, s3) (H.flags _ _ (mw))⟩
/-- `setFlags`: not sorted; each as often as it is there; without 2,; no info if there are none -/
theorem setFlags_wrong : (¬MdSpec { setFlags := fun W a => match a.2 with | .inl f => Md.setInfo W a.1 (.inl (cs "2," ++ uniq f)) | _ => Md.setFlags W a.1 a.2 }) ∧
    (¬MdSpec { setFlags := fun W a => match a.2 with | .inl f => Md.setInfo W a.1 (.inl (cs "2," ++ sortN f)) | _ => Md.setFlags W a.1 a.2 }) ∧
    (¬MdSpec { setFlags := fun W a => Md.setInfo W a.1 (match a.2 with | .inl f => .inl (sortN (uniq f)) | x => x) }) ∧
    (¬MdSpec { setFlags := fun W a => match a.2 with | .inl [] => Md.setInfo W a.1 (.inl []) | _ => Md.setFlags W a.1 a.2 }) :=
  ⟨fun H => (ko (md_spec.setFlags _ _ (mw)), (ka, .inl (cs "SFS")), s2) (H.setFlags _ _ (mw)),
   fun H => (ko (md_spec.setFlags _ _ (mw)), (ka, .inl (cs "SFS")), s2) (H.setFlags _ _ (mw)),
   fun H => (ko (md_spec.setFlags _ _ (mw)), (ka, .inl (cs "SFS")), s2) (H.setFlags _ _ (mw)),
   fun H => (ko (md_spec.setFlags _ _ (mw)), (ka, .inl []), s2) (H.setFlags _ _ (mw))⟩
/-- `addFlag`: the others are unset; behind the others; anything is taken for a text -/
theorem addFlag_wrong : (¬MdSpec { addFlag := fun W a => Md.setFlags W a.1 a.2 }) ∧
    (¬MdSpec { addFlag := fun W a => match a.2 with | .inl f => do Md.setInfo W a.1 (.inl (cs "2," ++ (← getFlags W a.1) ++ f)) | _ => Md.addFlag W a.1 a.2 }) ∧
    (¬MdSpec { addFlag := fun W a => Md.addFlag W a.1 (match a.2 with | .inr t => .inl t | x => x) }) :=
  ⟨fun H => (ko (md_spec.addFlag _ _ (mw)), (ka, .inl (cs "F")), s2) (H.addFlag _ _ (mw)),
   fun H => (ko (md_spec.addFlag _ _ (mw)), (ka, .inl (cs "F")), s2) (H.addFlag _ _ (mw)),
   fun H => (ko (md_spec.addFlag _ _ (mw)), (ka, .inr (cs "x")), s2) (H.addFlag _ _ (mw))⟩
/-- `rmFlag`: all are unset; set also if there are none; those of the text are kept -/
theorem rmFlag_wrong : (¬MdSpec { rmFlag := fun W a => Md.setFlags W a.1 (.inl []) }) ∧
    (¬MdSpec { rmFlag := fun W a => do let _ ← getFlags W a.1; match a.2 with | .inl f => Md.setFlags W a.1 (.inl ((uniq (← getFlags W a.1)).filter (· ∉ f))) | _ => pure () }) ∧
    (¬MdSpec { rmFlag := fun W a => match a.2 with | .inl f => do if (← getFlags W a.1) ≠ [] then Md.setFlags W a.1 (.inl ((← getFlags W a.1).filter (· ∈ f))) | _ => removeFlag W a.1 a.2 }) :=
  ⟨fun H => (ko (md_spec.rmFlag _ _ (mw)), (ka, .inl (cs "F")), s2) (H.rmFlag _ _ (mw)),
   fun H => (ko (md_spec.rmFlag _ _ (mw)), (kb, .inl (cs "F")), s2) (H.rmFlag _ _ (mw)),
   fun H => (ko (md_spec.rmFlag _ _ (mw)), (ka, .inl (cs "F")), s2) (H.rmFlag _ _ (mw))⟩
/-- `keys`: no refresh; not looked up; the names of the files -/
theorem keys_wrong : (¬MdSpec { keys := fun W _ => do there W ((← self_).toc.map (·.1)) }) ∧
    (¬MdSpec { keys := fun W _ => do Md.refresh W; return (← self_).toc.map (·.1) }) ∧
    (¬MdSpec { keys := fun W _ => do let _ ← iterkeys W; return (← self_).toc.map (·.2) }) :=
  ⟨fun H => (ko (md_spec.keys _ _ (mw)), (), s2) (H.keys _ _ (mw)),
   fun H => (ko (md_spec.keys _ _ (mw)), (), s2) (H.keys _ _ (mw)),
   fun H => (ko (md_spec.keys _ _ (mw)), (), s2) (H.keys _ _ (mw))⟩
/-- `has`: no refresh; looked up; a path counts as a key -/
theorem has_wrong : (¬MdSpec { has := fun W k => do return (getD_ (← self_).toc k).isSome }) ∧
    (¬MdSpec { has := fun W k => catch_ (W.isA "KeyError") (do let _ ← Md.lookup W k; return true) fun _ => return false }) ∧
    (¬MdSpec { has := fun W k => do Md.refresh W; return (← self_).toc.any fun p => p.1 = k || p.2 = k }) :=
  ⟨fun H => (ko (md_spec.has _ _ (mw)), ka, s2) (H.has _ _ (mw)),
   fun H => (ko (md_spec.has _ _ (mw)), ka, s2) (H.has _ _ (mw)),
   fun H => (ko (md_spec.has _ _ (mw)), (cs "new/b"), s2) (H.has _ _ (mw))⟩
/-- `len`: no refresh; those of cur only; those that a look-up finds -/
theorem len_wrong : (¬MdSpec { len := fun W _ => do return (← self_).toc.length }) ∧
    (¬MdSpec { len := fun W _ => do Md.refresh W; return ((← self_).toc.filter fun p => (cs "cur").isPrefixOf p.2).length }) ∧
    (¬MdSpec { len := fun W _ => do return (← iterkeys W).length }) :=
  ⟨fun H => (ko (md_spec.len _ _ (mw)), (), s2) (H.len _ _ (mw)),
   fun H => (ko (md_spec.len _ _ (mw)), (), s2) (H.len _ _ (mw)),
   fun H => (ko (md_spec.len _ _ (mw)), (), s2) (H.len _ _ (mw))⟩
/-- `folders`: with the dot; files too; the dot alone too; every directory -/
theorem folders_wrong : (¬MdSpec { folders := fun W _ => do return (← listFolders W).map (46 :: ·) }) ∧
    (¬MdSpec { folders := fun W _ => listFolders { W with isdir := fun p => do let _ ← W.isdir p; return true } }) ∧
    (¬MdSpec { folders := fun W _ => do let l ← low (W.listdir (← self_).path); return (l.filter fun e => e.head? = some 46).map (·.drop 1) }) ∧
    (¬MdSpec { folders := fun W _ => listFolders { W with listdir := fun p => do return (← W.listdir p).map fun e => 46 :: e } }) :=
  ⟨fun H => (ko (md_spec.folders _ _ (mw)), (), s2) (H.folders _ _ (mw)),
   fun H => (ko (md_spec.folders _ _ (mw)), (), s2) (H.folders _ _ (mw)),
   fun H => (ko (md_spec.folders _ _ (mw)), (), s2) (H.folders _ _ (mw)),
   fun H => (ko (md_spec.folders _ _ (mw)), (), s2) (H.folders _ _ (mw))⟩
/-- `folder`: it is made; without the factory; without the dot -/
theorem folder_wrong : (¬MdSpec { folder := fun W n => do let s ← self_; low (Md.init W (pj s.path (46 :: n)) s.factory true s.count) }) ∧
    (¬MdSpec { folder := fun W n => do let s ← self_; low (Md.init W (pj s.path (46 :: n)) none false s.count) }) ∧
    (¬MdSpec { folder := fun W n => do let s ← self_; low (Md.init W (pj s.path n) s.factory false s.count) }) :=
  ⟨fun H => (ko (md_spec.folder _ _ (mw (ex := false))), (cs "f"), s2) (H.folder _ _ (mw (ex := false))),
   fun H => (ko (md_spec.folder _ _ (mw)), (cs "f"), sf) (H.folder _ _ (mw)),
   fun H => (ko (md_spec.folder _ _ (mw)), (cs "f"), s2) (H.folder _ _ (mw))⟩
/-- `addFolder`: no file maildirfolder; the file is made anew; the file stays open -/
theorem addFolder_wrong : (¬MdSpec { addFolder := fun W n => do let s ← self_; low (Md.init W (pj s.path (46 :: n)) s.factory true s.count) }) ∧
    (¬MdSpec { addFolder := fun W n => Md.addFolder { W with exists_ := fun p => do let _ ← W.exists_ p; return false } n }) ∧
    (¬MdSpec { addFolder := fun W n => Md.addFolder { W with osClose := fun _ => return () } n }) :=
  ⟨fun H => (ko (md_spec.addFolder _ _ (mw)), (cs "f"), s2) (H.addFolder _ _ (mw)),
   fun H => (ko (md_spec.addFolder _ _ (mw)), (cs "f"), s2) (H.addFolder _ _ (mw)),
   fun H => (ko (md_spec.addFolder _ _ (mw (ex := false))), (cs "f"), s2) (H.addFolder _ _ (mw (ex := false)))⟩
/-- `rmFolder`: also with messages; also with another directory; the directories stay; the directories before the files -/
theorem rmFolder_wrong : (¬MdSpec { rmFolder := fun W a => removeFolder { W with listdir := fun p => do return (← W.listdir p).filter fun e => e.head? = some 46 } a.1 a.2 }) ∧
    (¬MdSpec { rmFolder := fun W a => removeFolder { W with isdir := fun _ => return false } a.1 a.2 }) ∧
    (¬MdSpec { rmFolder := fun W a => removeFolder { W with rmdir := fun _ => return () } a.1 a.2 }) ∧
    (¬MdSpec { rmFolder := fun W a => removeFolder { W with walkNext := fun n => do return (← W.walkNext n).map fun r => (r.1, r.2.2, r.2.1) } a.1 a.2 }) :=
  ⟨fun H => (ko (md_spec.rmFolder _ _ (mw)), (9, cs "f"), s2) (H.rmFolder _ _ (mw)),
   fun H => (ko (md_spec.rmFolder _ _ (mw (names := nf))), (9, cs "d"), s2) (H.rmFolder _ _ (mw (names := nf))),
   fun H => (ko (md_spec.rmFolder _ _ (mw (names := nf))), (9, cs "f"), s2) (H.rmFolder _ _ (mw (names := nf))),
   fun H => (ko (md_spec.rmFolder _ _ (mw (names := nf))), (9, cs "f"), s2) (H.rmFolder _ _ (mw (names := nf)))⟩
/-- `clean`: all files; the old ones stay; also those of just 36 hours; those of new -/
theorem clean_wrong : (¬MdSpec { clean := fun W _ => Md.clean { W with atime := fun p => do let _ ← W.atime p; return fl 0 } }) ∧
    (¬MdSpec { clean := fun W _ => Md.clean { W with remove := fun _ => return () } }) ∧
    (¬MdSpec { clean := fun W _ => Md.clean { W with now := do return F64.add (← W.now) (fl 1) } }) ∧
    (¬MdSpec { clean := fun W _ => do let now ← low W.now; let dir := pj (← self_).path (cs "new"); cleanAll W now dir (← low (W.listdir dir)) }) :=
  ⟨fun H => (ko (md_spec.clean _ _ (mw (now := 200000))), (), s2) (H.clean _ _ (mw (now := 200000))),
   fun H => (ko (md_spec.clean _ _ (mw (now := 200000))), (), s2) (H.clean _ _ (mw (now := 200000))),
   fun H => (ko (md_spec.clean _ _ (mw (now := 129600))), (), s2) (H.clean _ _ (mw (now := 129600))),
   fun H => (ko (md_spec.clean _ _ (mw (now := 200000))), (), s2) (H.clean _ _ (mw (now := 200000)))⟩
def item0 : T → DM Wd Nat := fun k => low (note [] "item" [k] 4)
def itemK : T → DM Wd Nat := fun k => if k = cs "a" then raise (.named "KeyError" "a") else low (note [] "item" [k] 4)
/-- `next`: a KeyError of `self[key]` goes on; the iterator is made anew each time; the first key stays -/
theorem next_wrong : (¬MdSpec { next := fun W i n => do match (← self_).once with | some (some (k :: r)) => do set_ (fun s => { s with once := some (some r) }); return some (← i k) | _ => Md.next W i n }) ∧
    (¬MdSpec { next := fun W i n => do set_ (fun s => { s with once := none }); Md.next W i n }) ∧
    ¬MdSpec { next := fun W i n => do let o := (← self_).once; let r ← Md.next W i n; set_ (fun s => { s with once := o }); return r } :=
  ⟨fun H => (ko (md_spec.next _ _ (mw) itemK), 5, (({ m2 with once := some (some [cs "a", cs "b"]) }, w0) : Mdir × Wd)) (H.next _ _ (mw) itemK),
   fun H => (ko (md_spec.next _ _ (mw) item0), 5, (({ m2 with once := some (some [cs "b"]) }, w0) : Mdir × Wd)) (H.next _ _ (mw) item0),
   fun H => (ko (md_spec.next _ _ (mw) item0), 5, (({ m2 with once := some (some [cs "b"]) }, w0) : Mdir × Wd)) (H.next _ _ (mw) item0)⟩
/-- flush, lock, unlock and close empty the table. -/
theorem noop_wrong : (¬MdSpec { flush := set_ fun s => { s with toc := [] } }) ∧ (¬MdSpec { lock := set_ fun s => { s with toc := [] } }) ∧ (¬MdSpec { unlock := set_ fun s => { s with toc := [] } }) ∧ ¬MdSpec { close := set_ fun s => { s with toc := [] } } := by
  refine ⟨fun H => absurd (congrArg (fun r => r.2.1.toc) (H.flush _ s2)) (by decide), fun H => absurd (congrArg (fun r => r.2.1.toc) (H.lock _ s2)) (by decide), fun H => absurd (congrArg (fun r => r.2.1.toc) (H.unlock _ s2)) (by decide), fun H => absurd (congrArg (fun r => r.2.1.toc) (H.close _ s2)) (by decide)⟩
end PyLean.TextLibs.Mb.Md
