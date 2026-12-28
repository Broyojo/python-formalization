import PyLean.TextLibs.Mb.BabylSpec
import PyLean.TextLibs.Mb.SingleWrong
import PyLean.TextLibs.Mb.MsgWrong

/-! Wrong functions for `Babyl`: none fulfils the statement. -/

set_option linter.unusedVariables false
set_option maxRecDepth 40000
namespace PyLean.TextLibs.Mb.BB

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Ta
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B low self_ set_ lift)
open PyLean.TextLibs.Taf (catch_)
open PyLean.TextLibs.Taf.Rw (Wd note nn E1 KI)
open PyLean.TextLibs.Sh (Only Ret Err)
open PyLean.TextLibs.Mb.SF (fw hk m3)

/-- A Babyl file with one message with the labels unseen and foo -/
def db : B := [31, 12, 10] ++ cs "1, unseen,, foo,\nA: b\nC: d\n*** EOOH ***\nA: b\n\nbody\n" ++ [31]
def st (l : List (Key × List Item)) : Sf Nat × Wd := ({ m3 with toc := some [(.n 0, (3, 57))], labels := l }, { data := db })
def s0 (d : B := db) : Sf Nat × Wd := ({ m3 with toc := none }, { data := d })
def sL : Sf Nat × Wd := st [(.n 0, [item "foo", item "unseen"]), (.n 7, [item "x", item "foo"])]
/-- A BabylMessage with labels -/
def bm : In := .email ⟨2, none, none, some [item "foo", item "unseen", item "x"]⟩
/-- `__init__`: a file is made also without `create`; the factory is lost; a label is there -/
theorem babInit_wrong : (¬BabSpec { init := fun W a => babInit W a.1 a.2.1 true }) ∧
    (¬BabSpec { init := fun W a => babInit W a.1 none a.2.2 }) ∧
    ¬BabSpec { init := fun W a => (do return { ← babInit W a.1 a.2.1 a.2.2 with labels := [(.n 0, [])] }) } :=
  ⟨fun H => (ko (bab_spec.init _ _ (fw [("open", .named "OSError" "ENOENT")])), (cs "x", none, false), {}) (H.init _ _ (fw [("open", .named "OSError" "ENOENT")])),
   fun H => (ko (bab_spec.init _ _ (fw [])), (cs "x", some 3, true), {}) (H.init _ _ (fw [])),
   fun H => (ko (bab_spec.init _ _ (fw [])), (cs "x", none, true), {}) (H.init _ _ (fw []))⟩
/-- `add`: the labels are not kept; they are kept under the next key; None is given -/
theorem babAdd_wrong : (¬BabSpec { add := fun W a => sfAdd W a.1 a.2 }) ∧
    (¬BabSpec { add := fun W a => (do let k ← sfAdd W a.1 a.2; keepLabels (.n (k + 1)) a.2; return k) }) ∧
    ¬BabSpec { add := fun W a => (do let _ ← babAdd W a.1 a.2; return 0) } :=
  ⟨fun H => (ko (bab_spec.add _ _ (fw [])), (hk, bm), st []) (H.add _ _ (fw [])),
   fun H => (ko (bab_spec.add _ _ (fw [])), (hk, bm), st []) (H.add _ _ (fw [])),
   fun H => (ko (bab_spec.add _ _ (fw [])), (hk, bm), st []) (H.add _ _ (fw []))⟩
/-- `remove`: the labels stay; all labels go; the labels go also if there is no message; a missing key is nothing -/
theorem babRemove_wrong : (¬BabSpec { remove := fun W a => sfRemove W a.1 a.2 }) ∧
    (¬BabSpec { remove := fun W a => (do babRemove W a.1 a.2; set_ fun s => { s with labels := [] }) }) ∧
    (¬BabSpec { remove := fun W a => (do set_ (fun s => { s with labels := delK s.labels a.2 }); sfRemove W a.1 a.2) }) ∧
    ¬BabSpec { remove := fun W a => catch_ (W.isA "KeyError") (babRemove W a.1 a.2) fun _ => return () } :=
  ⟨fun H => (ko (bab_spec.remove _ _ (fw [])), ((hk).gen, .n 0), sL) (H.remove _ _ (fw [])),
   fun H => (ko (bab_spec.remove _ _ (fw [])), ((hk).gen, .n 0), sL) (H.remove _ _ (fw [])),
   fun H => (ko (bab_spec.remove _ _ (fw [])), ((hk).gen, .n 7), sL) (H.remove _ _ (fw [])),
   fun H => (ko (bab_spec.remove _ _ (fw [])), ((hk).gen, .n 7), sL) (H.remove _ _ (fw []))⟩
/-- `[]=`: the labels are not kept; the old labels go for a message that has none; the old labels stay with the new ones -/
theorem babSet_wrong : (¬BabSpec { set := fun W a => sfSet W a.1 a.2.1 a.2.2 }) ∧
    (¬BabSpec { set := fun W a => (do babSet W a.1 a.2.1 a.2.2; if a.2.2.labels? = none then set_ fun s => { s with labels := delK s.labels a.2.1 }) }) ∧
    ¬BabSpec { set := fun W a => (do let o := (lookK (← self_).labels a.2.1).getD []; babSet W a.1 a.2.1 a.2.2; set_ fun s => { s with labels := s.labels.map fun p => if p.1 = a.2.1 then (p.1, o ++ p.2) else p }) } :=
  ⟨fun H => (ko (bab_spec.set _ _ (fw [])), (hk, .n 0, bm), sL) (H.set _ _ (fw [])),
   fun H => (ko (bab_spec.set _ _ (fw [])), (hk, .n 0, .bytes []), sL) (H.set _ _ (fw [])),
   fun H => (ko (bab_spec.set _ _ (fw [])), (hk, .n 0, bm), sL) (H.set _ _ (fw []))⟩
/-- `get_message`: without the labels; the visible headers are those of the message; the visible headers before the body; the seven labels only; headers of a message behind its stop -/
theorem babMessage_wrong : (¬BabSpec { message := fun W V a => (do let l := (← self_).labels; set_ (fun s => { s with labels := [] }); let r ← babMessage W V a.1 a.2.1 a.2.2; set_ (fun s => { s with labels := l }); return r) }) ∧
    (¬BabSpec { message := fun W V a => (do let r ← babMessage W V a.1 a.2.1 a.2.2; return { r with visible := V.fresh }) }) ∧
    (¬BabSpec { message := fun W V a => (do let (h, v, b) ← babRead W a.1 a.2.1 a.2.2; let m ← low (make V .babyl (.bytes (v ++ b))); let r ← low (Wv.within m (setVisible V (.bytes v))); return { r.2 with labels := (lookK (← self_).labels a.2.2).getD [] }) }) ∧
    (¬BabSpec { message := fun W V a => (do let r ← babMessage W V a.1 a.2.1 a.2.2; return { r with labels := r.labels.filter (· ∈ special) }) }) ∧
    ¬BabSpec { message := fun W V a => catch_ (fun e => e.className == "AssertionError") (babMessage W V a.1 a.2.1 a.2.2) fun _ => return blank V .babyl } :=
  ⟨fun H => (ko (bab_spec.message _ _ _ _ _ (fw []) (Mb.W.mw)), ((hk).gen, 30, .n 0), sL) (H.message _ _ _ _ _ (fw []) (Mb.W.mw)),
   fun H => (ko (bab_spec.message _ _ _ _ _ (fw []) (Mb.W.mw)), ((hk).gen, 30, .n 0), sL) (H.message _ _ _ _ _ (fw []) (Mb.W.mw)),
   fun H => (ko (bab_spec.message _ _ _ _ _ (fw []) (Mb.W.mw)), ((hk).gen, 30, .n 0), sL) (H.message _ _ _ _ _ (fw []) (Mb.W.mw)),
   fun H => (ko (bab_spec.message _ _ _ _ _ (fw []) (Mb.W.mw)), ((hk).gen, 30, .n 0), sL) (H.message _ _ _ _ _ (fw []) (Mb.W.mw)),
   fun H => (ko (bab_spec.message _ _ _ _ _ (fw []) (Mb.W.mw)), ((hk).gen, 30, .n 0), ({ m3 with toc := some [(.n 0, (3, 20))] }, { data := db })) (H.message _ _ _ _ _ (fw []) (Mb.W.mw))⟩
/-- `get_bytes`: the visible headers; both; the body without headers; nothing for a message behind its stop -/
theorem babBytes_wrong : (¬BabSpec { bytes := fun W a => (do let r ← babRead W a.1 a.2.1 a.2.2; return r.2.1 ++ r.2.2) }) ∧
    (¬BabSpec { bytes := fun W a => (do let r ← babRead W a.1 a.2.1 a.2.2; return r.1 ++ r.2.1 ++ r.2.2) }) ∧
    (¬BabSpec { bytes := fun W a => (do return (← babRead W a.1 a.2.1 a.2.2).2.2) }) ∧
    ¬BabSpec { bytes := fun W a => catch_ (fun e => e.className == "AssertionError") (babBytes W a.1 a.2.1 a.2.2) fun _ => return [] } :=
  ⟨fun H => (ko (bab_spec.bytes _ _ (fw [])), ((hk).gen, 30, .n 0), sL) (H.bytes _ _ (fw [])),
   fun H => (ko (bab_spec.bytes _ _ (fw [])), ((hk).gen, 30, .n 0), sL) (H.bytes _ _ (fw [])),
   fun H => (ko (bab_spec.bytes _ _ (fw [])), ((hk).gen, 30, .n 0), sL) (H.bytes _ _ (fw [])),
   fun H => (ko (bab_spec.bytes _ _ (fw [])), ((hk).gen, 30, .n 0), ({ m3 with toc := some [(.n 0, (3, 20))] }, { data := db })) (H.bytes _ _ (fw []))⟩
/-- `get_file`: with \n as in `get_bytes`; the body only; the first line only -/
theorem babFile_wrong : (¬BabSpec { file := fun W a => babBytes W a.1 a.2.1 a.2.2 }) ∧
    (¬BabSpec { file := fun W a => (do return nl W.linesep (← babRead W a.1 a.2.1 a.2.2).2.2) }) ∧
    ¬BabSpec { file := fun W a => (do return Mb.W.lineOf (← babFile W a.1 a.2.1 a.2.2)) } :=
  ⟨fun H => (ko (bab_spec.file _ _ (fw [] [13, 10])), ((hk).gen, 30, .n 0), ({ m3 with toc := some [(.n 0, (0, 41))] }, { data := cs "1,,\r\nA: b\r\n*** EOOH ***\r\nA: b\r\n\r\nxyz\r\n" })) (H.file _ _ (fw [] [13, 10])),
   fun H => (ko (bab_spec.file _ _ (fw [])), ((hk).gen, 30, .n 0), sL) (H.file _ _ (fw [])),
   fun H => (ko (bab_spec.file _ _ (fw [])), ((hk).gen, 30, .n 0), sL) (H.file _ _ (fw []))⟩
/-- `get_labels`: with the seven; a label for each message that has it; the table not made; only those of the first message -/
theorem babLabels_wrong : (¬BabSpec { labels := fun W g => (do let _ ← Mb.lookup W g .none_; return W.order ((← self_).labels.flatMap (·.2)).eraseDups) }) ∧
    (¬BabSpec { labels := fun W g => (do let _ ← Mb.lookup W g .none_; return W.order (((← self_).labels.flatMap (·.2)).filter (· ∉ special))) }) ∧
    (¬BabSpec { labels := fun W _ => babLabels W (return ()) }) ∧
    ¬BabSpec { labels := fun W g => (do let _ ← Mb.lookup W g .none_; return W.order ((((← self_).labels.take 1).flatMap (·.2)).eraseDups.filter (· ∉ special))) } :=
  ⟨fun H => (ko (bab_spec.labels _ _ (fw [])), (hk).gen, sL) (H.labels _ _ (fw [])),
   fun H => (ko (bab_spec.labels _ _ (fw [])), (hk).gen, sL) (H.labels _ _ (fw [])),
   fun H => (ko (bab_spec.labels _ _ (fw [])), (hk).gen, s0) (H.labels _ _ (fw [])),
   fun H => (ko (bab_spec.labels _ _ (fw [])), (hk).gen, sL) (H.labels _ _ (fw []))⟩
/-- `_generate_toc`: `_labels` stays; labels are str; the line end before ^_ belongs to the message; `_next_key` stays; a message begins with its ^_^L -/
theorem babToc_wrong : (¬BabSpec { toc := fun W n => (do let l := (← self_).labels; babToc W n; set_ fun s => { s with labels := l }) }) ∧
    (¬BabSpec { toc := fun W n => (do babToc W n; set_ fun s => { s with labels := [(.n 0, [item "unseen", item "foo"])] }) }) ∧
    (¬BabSpec { toc := fun W n => (do babToc W n; set_ fun s => { s with toc := s.toc.map fun t => t.map fun p => (p.1, p.2.1, p.2.2 + 1) }) }) ∧
    (¬BabSpec { toc := fun W n => (do let k := (← self_).next; babToc W n; set_ fun s => { s with next := k }) }) ∧
    ¬BabSpec { toc := fun W n => (do babToc W n; set_ fun s => { s with toc := s.toc.map fun t => t.map fun p => (p.1, p.2.1 - 3, p.2.2) }) } :=
  ⟨fun H => (ko (bab_spec.toc _ _ (fw [])), 30, s0) (H.toc _ _ (fw [])),
   fun H => (ko (bab_spec.toc _ _ (fw [])), 30, s0) (H.toc _ _ (fw [])),
   fun H => (ko (bab_spec.toc _ _ (fw [])), 30, s0) (H.toc _ _ (fw [])),
   fun H => (ko (bab_spec.toc _ _ (fw [])), 30, s0) (H.toc _ _ (fw [])),
   fun H => (ko (bab_spec.toc _ _ (fw [])), 30, s0) (H.toc _ _ (fw []))⟩
/-- `_pre_mailbox_hook`: with no labels; without ^_; labels as they are, without `encode`; into the file of the mailbox -/
theorem babPre_wrong : (¬BabSpec { pre := fun W a => (do let l := (← self_).labels; set_ (fun s => { s with labels := [] }); babPre W a.1 a.2; set_ fun s => { s with labels := l }) }) ∧
    (¬BabSpec { pre := fun W a => babPre { W with write := fun f b => W.write f b.dropLast } a.1 a.2 }) ∧
    (¬BabSpec { pre := fun W a => babPre { W with encodeObj := fun _ _ => return [] } a.1 a.2 }) ∧
    ¬BabSpec { pre := fun W a => (do babPre W a.1 (← self_).file) } :=
  ⟨fun H => (ko (bab_spec.pre _ _ (fw [])), ((hk).gen, 2), sL) (H.pre _ _ (fw [])),
   fun H => (ko (bab_spec.pre _ _ (fw [])), ((hk).gen, 2), sL) (H.pre _ _ (fw [])),
   fun H => (ko (bab_spec.pre _ _ (fw [])), ((hk).gen, 2), st [(.n 0, [bytesItem (cs "foo")])]) (H.pre _ _ (fw [])),
   fun H => (ko (bab_spec.pre _ _ (fw [])), ((hk).gen, 2), sL) (H.pre _ _ (fw []))⟩
/-- `_pre_message_hook`: nothing; \n in the place of the line end; into the file of the mailbox and not into the one that is given -/
theorem babPreMsg_wrong : (¬BabSpec { preMsg := fun _ _ => return () }) ∧
    (¬BabSpec { preMsg := fun W f => low (W.write f [12, 10]) }) ∧
    ¬BabSpec { preMsg := fun W _ => (do low (W.write (← self_).file (12 :: W.linesep))) } :=
  ⟨fun H => (ko (bab_spec.preMsg _ _ (fw [])), 2, sL) (H.preMsg _ _ (fw [])),
   fun H => (ko (bab_spec.preMsg _ _ (fw [] [13, 10])), 2, sL) (H.preMsg _ _ (fw [] [13, 10])),
   fun H => (ko (bab_spec.preMsg _ _ (fw [])), 2, sL) (H.preMsg _ _ (fw []))⟩
/-- `_post_message_hook`: nothing; \n in the place of the line end; into the file of the mailbox and not into the one that is given -/
theorem babPostMsg_wrong : (¬BabSpec { postMsg := fun _ _ => return () }) ∧
    (¬BabSpec { postMsg := fun W f => low (W.write f [10, 31]) }) ∧
    ¬BabSpec { postMsg := fun W _ => (do low (W.write (← self_).file (W.linesep ++ [31]))) } :=
  ⟨fun H => (ko (bab_spec.postMsg _ _ (fw [])), 2, sL) (H.postMsg _ _ (fw [])),
   fun H => (ko (bab_spec.postMsg _ _ (fw [] [13, 10])), 2, sL) (H.postMsg _ _ (fw [] [13, 10])),
   fun H => (ko (bab_spec.postMsg _ _ (fw [])), 2, sL) (H.postMsg _ _ (fw []))⟩
/-- `_install_message`: the labels are not written; the headers of a BabylMessage in the place of its visible ones; the message is mangled; a file is written as if it were empty; text without an empty line is only headers; a str that is no ASCII is taken; a file is read from where it is the second time; the start is behind the labels -/
theorem babInstall_wrong : (¬BabSpec { install := fun W a => babInstall W a.1 (match a.2 with | .email m => .email { m with labels := m.labels.map fun _ => [] } | x => x) }) ∧
    (¬BabSpec { install := fun W a => babInstall { W with visible := fun n => return n } a.1 a.2 }) ∧
    (¬BabSpec { install := fun W a => babInstall { W with box := { W.box with flatten := fun n _ => W.box.flatten n true } } a.1 a.2 }) ∧
    (¬BabSpec { install := fun W a => (do let f := (← self_).file; let p ← low (W.tell f); low (babLine W f a.2.labels?); low (babText W f (match a.2 with | .bytes b => b | _ => [])); let q ← low (W.tell f); return (p, q)) }) ∧
    (¬BabSpec { install := fun W a => babInstall W a.1 (match a.2 with | .bytes b => .bytes (b ++ [10, 10]) | x => x) }) ∧
    (¬BabSpec { install := fun W a => babInstall W a.1 (match a.2 with | .str t => .bytes t | x => x) }) ∧
    (¬BabSpec { install := fun W a => babInstall { W with seekIn := fun _ _ => return () } a.1 a.2 }) ∧
    ¬BabSpec { install := fun W a => (do let r ← babInstall W a.1 a.2; return (r.1 + 4, r.2)) } :=
  ⟨fun H => (ko (bab_spec.install _ _ (fw [])), (30, bm), s0 []) (H.install _ _ (fw [])),
   fun H => (ko (bab_spec.install _ _ (fw [])), (30, bm), s0 []) (H.install _ _ (fw [])),
   fun H => (ko (bab_spec.install _ _ (fw [])), (30, bm), s0 []) (H.install _ _ (fw [])),
   fun H => (ko (bab_spec.install _ _ (fw [] [10] [[97, 13], [10], [], [97, 13], [10], [98, 13, 10]])), (30, .file 3), s0 []) (H.install _ _ (fw [] [10] [[97, 13], [10], [], [97, 13], [10], [98, 13, 10]])),
   fun H => (ko (bab_spec.install _ _ (fw [])), (30, .bytes [97]), s0 []) (H.install _ _ (fw [])),
   fun H => (ko (bab_spec.install _ _ (fw [])), (30, .str [200]), s0 []) (H.install _ _ (fw [])),
   fun H => (ko (bab_spec.install _ _ (fw [] [10] [[97, 13], [10], [97, 13], [10]])), (30, .file 3), s0 []) (H.install _ _ (fw [] [10] [[97, 13], [10], [97, 13], [10]])),
   fun H => (ko (bab_spec.install _ _ (fw [])), (30, .bytes [97]), s0 []) (H.install _ _ (fw []))⟩
end PyLean.TextLibs.Mb.BB
