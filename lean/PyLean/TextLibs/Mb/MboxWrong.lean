import PyLean.TextLibs.Mb.MboxSpec
import PyLean.TextLibs.Mb.SingleWrong
import PyLean.TextLibs.Mb.MsgWrong

/-! Wrong functions for `_mboxMMDF`, `mbox` and `MMDF`: none fulfils the statement. -/

set_option linter.unusedVariables false
set_option maxRecDepth 40000
namespace PyLean.TextLibs.Mb.MB

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Ta
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B low self_ set_ lift)
open PyLean.TextLibs.Taf (catch_)
open PyLean.TextLibs.Taf.Rw (Wd note nn E1 KI)
open PyLean.TextLibs.Sh (Only Ret Err)
open PyLean.TextLibs.Mb.SF (fw hk m3)

/-- A mbox with one message and the start of a second one -/
def dm : Wd := { data := cs "From me x\nA: b\n\nbody\n\nFrom z\n" }
def sm : Sf Nat × Wd := ({ m3 with toc := some [(.n 0, (0, 22))], build := some .mbox }, dm)
/-- The same with CR LF -/
def sr : Sf Nat × Wd := ({ m3 with toc := some [(.n 0, (0, 14))] }, { data := cs "From me\r\nx\r\n\r\n" })
def s0 (d : B) : Sf Nat × Wd := ({ m3 with toc := none }, { data := d })
/-- `get_bytes`: the "From " line is always given; never; line ends as they are in the file; up to the end of the file -/
theorem mbBytes_wrong : (¬MmSpec { bytes := fun W a => mbBytes W a.1 a.2.1 true }) ∧
    (¬MmSpec { bytes := fun W a => mbBytes W a.1 a.2.1 false }) ∧
    (¬MmSpec { bytes := fun W a => mbBytes { W with linesep := [10] } a.1 a.2.1 a.2.2 }) ∧
    ¬MmSpec { bytes := fun W a => mbBytes { W with read := fun f _ => W.read f (-1) } a.1 a.2.1 a.2.2 } :=
  ⟨fun H => (ko (mm_spec.bytes _ _ (fw [])), ((hk).gen, .n 0, false), sm) (H.bytes _ _ (fw [])),
   fun H => (ko (mm_spec.bytes _ _ (fw [])), ((hk).gen, .n 0, true), sm) (H.bytes _ _ (fw [])),
   fun H => (ko (mm_spec.bytes _ _ (fw [] [13, 10])), ((hk).gen, .n 0, false), sr) (H.bytes _ _ (fw [] [13, 10])),
   fun H => (ko (mm_spec.bytes _ _ (fw [])), ((hk).gen, .n 0, false), sm) (H.bytes _ _ (fw []))⟩
/-- `get_string`: `unixfrom` is not passed on; the line is not in the bytes; the bytes are not parsed -/
theorem mbString_wrong : (¬MmSpec { string := fun W a => mbString { W with asStr := fun n _ => W.asStr n false } a.1 a.2.1 a.2.2 }) ∧
    (¬MmSpec { string := fun W a => (do let b ← mbBytes W a.1 a.2.1 false; low (W.asStr (← low (W.box.parse b)) a.2.2)) }) ∧
    ¬MmSpec { string := fun W a => mbBytes W a.1 a.2.1 a.2.2 } :=
  ⟨fun H => (ko (mm_spec.string _ _ (fw [])), ((hk).gen, .n 0, true), sm) (H.string _ _ (fw [])),
   fun H => (ko (mm_spec.string _ _ (fw [])), ((hk).gen, .n 0, true), sm) (H.string _ _ (fw [])),
   fun H => (ko (mm_spec.string _ _ (fw [])), ((hk).gen, .n 0, false), sm) (H.string _ _ (fw []))⟩
/-- `get_file`: from the start of the message; without the stop; an object of the other class; the first line is always read -/
theorem mbFile_wrong : (¬MmSpec { file := fun W a => mbFile W a.1 a.2.1 true }) ∧
    (¬MmSpec { file := fun W a => (do return { ← mbFile W a.1 a.2.1 a.2.2 with stop := none }) }) ∧
    (¬MmSpec { file := fun W a => (do return { ← mbFile W a.1 a.2.1 a.2.2 with part := false }) }) ∧
    ¬MmSpec { file := fun W a => mbFile W a.1 a.2.1 false } :=
  ⟨fun H => (ko (mm_spec.file _ _ (fw [])), ((hk).gen, .n 0, false), sm) (H.file _ _ (fw [])),
   fun H => (ko (mm_spec.file _ _ (fw [])), ((hk).gen, .n 0, false), sm) (H.file _ _ (fw [])),
   fun H => (ko (mm_spec.file _ _ (fw [])), ((hk).gen, .n 0, false), sm) (H.file _ _ (fw [])),
   fun H => (ko (mm_spec.file _ _ (fw [])), ((hk).gen, .n 0, true), sm) (H.file _ _ (fw []))⟩
/-- `get_message`: the message has no unixfrom; its "From " has the word "From " too; a line that is no ASCII is taken; line ends as they are; the other class; the message is not found through `_lookup` -/
theorem mbMessage_wrong : (¬MmSpec { message := fun W V a => (do let r ← mbMessage W V a.1 a.2; return (r.1, { r.2 with base := { r.2.base with unixfrom := none } })) }) ∧
    (¬MmSpec { message := fun W V a => (do let r ← mbMessage W V a.1 a.2; return (r.1, { r.2 with from_ := cs "From " ++ r.2.from_ })) }) ∧
    (¬MmSpec { message := fun W V a => mbMessage { W with readline := fun f => do return (← W.readline f).filter (· < 128) } V a.1 a.2 }) ∧
    (¬MmSpec { message := fun W V a => mbMessage { W with linesep := [10] } V a.1 a.2 }) ∧
    (¬MmSpec { message := fun W V a => (do let r ← mbMessage W V a.1 a.2; return (some .mmdf, r.2)) }) ∧
    ¬MmSpec { message := fun W V a => mbMessage W V (return ()) a.2 } :=
  ⟨fun H => (ko (mm_spec.message _ _ _ _ _ (fw []) (Mb.W.mw)), ((hk).gen, .n 0), sm) (H.message _ _ _ _ _ (fw []) (Mb.W.mw)),
   fun H => (ko (mm_spec.message _ _ _ _ _ (fw []) (Mb.W.mw)), ((hk).gen, .n 0), sm) (H.message _ _ _ _ _ (fw []) (Mb.W.mw)),
   fun H => (ko (mm_spec.message _ _ _ _ _ (fw []) (Mb.W.mw)), ((hk).gen, .n 0), ({ m3 with toc := some [(.n 0, (0, 3))] }, { data := [70, 200, 10] })) (H.message _ _ _ _ _ (fw []) (Mb.W.mw)),
   fun H => (ko (mm_spec.message _ _ _ _ _ (fw [] [13, 10]) (Mb.W.mw)), ((hk).gen, .n 0), sr) (H.message _ _ _ _ _ (fw [] [13, 10]) (Mb.W.mw)),
   fun H => (ko (mm_spec.message _ _ _ _ _ (fw []) (Mb.W.mw)), ((hk).gen, .n 0), sm) (H.message _ _ _ _ _ (fw []) (Mb.W.mw)),
   fun H => (ko (mm_spec.message _ _ _ _ _ (fw []) (Mb.W.mw)), ((hk).gen, .n 0), ({ m3 with toc := none }, dm)) (H.message _ _ _ _ _ (fw []) (Mb.W.mw))⟩
/-- `_install_message`: never mangled; the "From " line of bytes is part of the message; that of an `_mboxMMDFMessage` is its unixfrom; a message without one gets no line; the start is behind the line; no line end behind the message; a str that is no ASCII is taken; an unixfrom is not looked at -/
theorem mbInstall_wrong : (¬MmSpec { install := fun W a => mbInstall W a.1 false a.2.2.1 a.2.2.2 }) ∧
    (¬MmSpec { install := fun W a => mbInstall W a.1 a.2.1 a.2.2.1 (match a.2.2.2 with | .bytes b => .bytes (10 :: b) | x => x) }) ∧
    (¬MmSpec { install := fun W a => mbInstall W a.1 a.2.1 a.2.2.1 (match a.2.2.2 with | .email m => .email { m with from_ := none } | x => x) }) ∧
    (¬MmSpec { install := fun W a => (do let f := (← self_).file; let p ← low (W.tell f); low (dumpTo W f a.1 a.2.2.1 a.2.2.2 a.2.1); let q ← low (W.tell f); return (p, q)) }) ∧
    (¬MmSpec { install := fun W a => (do let r ← mbInstall W a.1 a.2.1 a.2.2.1 a.2.2.2; return (r.1 + 7, r.2)) }) ∧
    (¬MmSpec { install := fun W a => mbInstall W false a.2.1 a.2.2.1 a.2.2.2 }) ∧
    (¬MmSpec { install := fun W a => mbInstall W a.1 a.2.1 a.2.2.1 (match a.2.2.2 with | .str t => .bytes t | x => x) }) ∧
    ¬MmSpec { install := fun W a => mbInstall W a.1 a.2.1 a.2.2.1 (match a.2.2.2 with | .email m => .email { m with unix := none } | x => x) } :=
  ⟨fun H => (ko (mm_spec.install _ _ (fw [])), (true, true, 9, .bytes (cs "a\nFrom b\n")), s0 []) (H.install _ _ (fw [])),
   fun H => (ko (mm_spec.install _ _ (fw [])), (true, true, 9, .bytes (cs "From a\nb")), s0 []) (H.install _ _ (fw [])),
   fun H => (ko (mm_spec.install _ _ (fw [])), (true, true, 9, .email ⟨1, some (cs "From u"), some (cs "me"), none⟩), s0 []) (H.install _ _ (fw [])),
   fun H => (ko (mm_spec.install _ _ (fw [])), (true, true, 9, .bytes (cs "a")), s0 []) (H.install _ _ (fw [])),
   fun H => (ko (mm_spec.install _ _ (fw [])), (true, true, 9, .email ⟨1, some (cs "From u"), none, none⟩), s0 []) (H.install _ _ (fw [])),
   fun H => (ko (mm_spec.install _ _ (fw [])), (true, true, 9, .bytes (cs "a")), s0 []) (H.install _ _ (fw [])),
   fun H => (ko (mm_spec.install _ _ (fw [])), (true, true, 9, .str [200]), s0 []) (H.install _ _ (fw [])),
   fun H => (ko (mm_spec.install _ _ (fw [])), (true, true, 9, .email ⟨1, some (cs "From u"), none, none⟩), s0 []) (H.install _ _ (fw []))⟩
/-- `mbox.__init__`: the other class of messages; a file is made also without `create`; the factory is lost -/
theorem mboxInit_wrong : (¬MmSpec { mboxInit := fun W a => facInit W .mmdf a.1 a.2.1 a.2.2 }) ∧
    (¬MmSpec { mboxInit := fun W a => facInit W .mbox a.1 a.2.1 true }) ∧
    ¬MmSpec { mboxInit := fun W a => facInit W .mbox a.1 none a.2.2 } :=
  ⟨fun H => (ko (mm_spec.mboxInit _ _ (fw [])), (cs "x", none, true), dm) (H.mboxInit _ _ (fw [])),
   fun H => (ko (mm_spec.mboxInit _ _ (fw [("open", .named "OSError" "ENOENT")])), (cs "x", none, false), dm) (H.mboxInit _ _ (fw [("open", .named "OSError" "ENOENT")])),
   fun H => (ko (mm_spec.mboxInit _ _ (fw [])), (cs "x", some 3, true), dm) (H.mboxInit _ _ (fw []))⟩
/-- `MMDF.__init__`: the other class of messages; a file is made also without `create`; the factory is lost -/
theorem mmdfInit_wrong : (¬MmSpec { mmdfInit := fun W a => facInit W .mbox a.1 a.2.1 a.2.2 }) ∧
    (¬MmSpec { mmdfInit := fun W a => facInit W .mmdf a.1 a.2.1 true }) ∧
    ¬MmSpec { mmdfInit := fun W a => facInit W .mmdf a.1 none a.2.2 } :=
  ⟨fun H => (ko (mm_spec.mmdfInit _ _ (fw [])), (cs "x", none, true), dm) (H.mmdfInit _ _ (fw [])),
   fun H => (ko (mm_spec.mmdfInit _ _ (fw [("open", .named "OSError" "ENOENT")])), (cs "x", none, false), dm) (H.mmdfInit _ _ (fw [("open", .named "OSError" "ENOENT")])),
   fun H => (ko (mm_spec.mmdfInit _ _ (fw [])), (cs "x", some 3, true), dm) (H.mmdfInit _ _ (fw []))⟩
/-- `mbox._generate_toc`: an empty line before "From " belongs to the message; "From" without the blank starts a message too; `_next_key` stays; from where the file is; the empty line at the end belongs to the message -/
theorem mboxToc_wrong : (¬MmSpec { mboxToc := fun W n => mboxToc { W with linesep := [0] } n }) ∧
    (¬MmSpec { mboxToc := fun W n => mboxToc { W with readline := fun f => do let l ← W.readline f; return if (cs "From").isPrefixOf l = true then cs "From " else l } n }) ∧
    (¬MmSpec { mboxToc := fun W n => (do let k := (← self_).next; mboxToc W n; set_ fun s => { s with next := k }) }) ∧
    (¬MmSpec { mboxToc := fun W n => mboxToc { W with seek := fun _ _ _ => return () } n }) ∧
    ¬MmSpec { mboxToc := fun W n => (do mboxToc W n; let l := (← self_).length; set_ fun s => { s with toc := s.toc.map fun t => t.map fun p => if some (p.2.2 + 1) = l then (p.1, p.2.1, p.2.2 + 1) else p }) } :=
  ⟨fun H => (ko (mm_spec.mboxToc _ _ (fw [])), 30, s0 (cs "From a\n\nFrom b\n")) (H.mboxToc _ _ (fw [])),
   fun H => (ko (mm_spec.mboxToc _ _ (fw [])), 30, s0 (cs "From a\nFrom:\n")) (H.mboxToc _ _ (fw [])),
   fun H => (ko (mm_spec.mboxToc _ _ (fw [])), 30, s0 (cs "From a\n")) (H.mboxToc _ _ (fw [])),
   fun H => (ko (mm_spec.mboxToc _ _ (fw [])), 30, ({ m3 with toc := none }, { data := cs "From a\n", pos := 3 })) (H.mboxToc _ _ (fw [])),
   fun H => (ko (mm_spec.mboxToc _ _ (fw [])), 30, s0 (cs "From a\n\n")) (H.mboxToc _ _ (fw []))⟩
/-- `MMDF._generate_toc`: the message has the line end before the last line too; its start is before the first line; a line that only begins with ^A^A^A^A stops a message; `_file_length` is not set -/
theorem mmdfToc_wrong : (¬MmSpec { mmdfToc := fun W n => (do mmdfToc W n; set_ fun s => { s with toc := s.toc.map fun t => t.map fun p => (p.1, p.2.1, p.2.2 + 1) }) }) ∧
    (¬MmSpec { mmdfToc := fun W n => (do mmdfToc W n; set_ fun s => { s with toc := s.toc.map fun t => t.map fun p => (p.1, p.2.1 - 5, p.2.2) }) }) ∧
    (¬MmSpec { mmdfToc := fun W n => mmdfToc { W with readline := fun f => do let l ← W.readline f; return if sep.isPrefixOf l = true then sep ++ W.linesep else l } n }) ∧
    ¬MmSpec { mmdfToc := fun W n => (do let l := (← self_).length; mmdfToc W n; set_ fun s => { s with length := l }) } :=
  ⟨fun H => (ko (mm_spec.mmdfToc _ _ (fw [])), 30, s0 ([1, 1, 1, 1, 10] ++ cs "a\n\n" ++ [1, 1, 1, 1, 10])) (H.mmdfToc _ _ (fw [])),
   fun H => (ko (mm_spec.mmdfToc _ _ (fw [])), 30, s0 ([1, 1, 1, 1, 10] ++ cs "a\n\n" ++ [1, 1, 1, 1, 10])) (H.mmdfToc _ _ (fw [])),
   fun H => (ko (mm_spec.mmdfToc _ _ (fw [])), 30, s0 ([1, 1, 1, 1, 10] ++ cs "a\n\n" ++ [1, 1, 1, 1, 98, 10])) (H.mmdfToc _ _ (fw [])),
   fun H => (ko (mm_spec.mmdfToc _ _ (fw [])), 30, s0 [1, 1, 1, 1, 10]) (H.mmdfToc _ _ (fw []))⟩
/-- `mbox._post_message_hook`: nothing; \n in the place of the line end; into the file of the mailbox and not into the one that is given -/
theorem mboxPost_wrong : (¬MmSpec { mboxPost := fun _ _ => return () }) ∧
    (¬MmSpec { mboxPost := fun W f => low (W.write f ([10])) }) ∧
    ¬MmSpec { mboxPost := fun W _ => (do low (W.write (← self_).file (W.linesep))) } :=
  ⟨fun H => (ko (mm_spec.mboxPost _ _ (fw [])), 2, sm) (H.mboxPost _ _ (fw [])),
   fun H => (ko (mm_spec.mboxPost _ _ (fw [] [13, 10])), 2, sm) (H.mboxPost _ _ (fw [] [13, 10])),
   fun H => (ko (mm_spec.mboxPost _ _ (fw [])), 2, sm) (H.mboxPost _ _ (fw []))⟩
/-- `MMDF._pre_message_hook`: nothing; \n in the place of the line end; into the file of the mailbox and not into the one that is given -/
theorem mmdfPre_wrong : (¬MmSpec { mmdfPre := fun _ _ => return () }) ∧
    (¬MmSpec { mmdfPre := fun W f => low (W.write f (sep ++ [10])) }) ∧
    ¬MmSpec { mmdfPre := fun W _ => (do low (W.write (← self_).file (sep ++ W.linesep))) } :=
  ⟨fun H => (ko (mm_spec.mmdfPre _ _ (fw [])), 2, sm) (H.mmdfPre _ _ (fw [])),
   fun H => (ko (mm_spec.mmdfPre _ _ (fw [] [13, 10])), 2, sm) (H.mmdfPre _ _ (fw [] [13, 10])),
   fun H => (ko (mm_spec.mmdfPre _ _ (fw [])), 2, sm) (H.mmdfPre _ _ (fw []))⟩
/-- `MMDF._post_message_hook`: nothing; \n in the place of the line end; into the file of the mailbox and not into the one that is given -/
theorem mmdfPost_wrong : (¬MmSpec { mmdfPost := fun _ _ => return () }) ∧
    (¬MmSpec { mmdfPost := fun W f => low (W.write f ([10] ++ sep ++ [10])) }) ∧
    ¬MmSpec { mmdfPost := fun W _ => (do low (W.write (← self_).file (W.linesep ++ sep ++ W.linesep))) } :=
  ⟨fun H => (ko (mm_spec.mmdfPost _ _ (fw [])), 2, sm) (H.mmdfPost _ _ (fw [])),
   fun H => (ko (mm_spec.mmdfPost _ _ (fw [] [13, 10])), 2, sm) (H.mmdfPost _ _ (fw [] [13, 10])),
   fun H => (ko (mm_spec.mmdfPost _ _ (fw [])), 2, sm) (H.mmdfPost _ _ (fw []))⟩
end PyLean.TextLibs.Mb.MB
