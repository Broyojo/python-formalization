import PyLean.TextLibs.Pyk.WrongPyk

/-! The small files of Lib/_pyrepl: wrong functions that the laws of Pyk/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

theorem pkAbsEmpty_wrong3 : ¬Law (PkAbsEmpty) (fun a => (do let _ ← rd a "results"; return .bool true)) := refutedBy pkAbsEmpty_iff (.obj 5) pkW
/-- The whole table is not kept. -/
theorem pkInit_wrong1 : ¬Law (PkInitL) (fun a => ns "ck" (pkInit a.1 a.2)) := refutedBy pkInit_iff (.obj 5, ⟨V.list [V.list [st "x", .int 1], V.list [st "y", .int 2]], none, none, none⟩) pkW
theorem pkInit_wrong2 : ¬Law (PkInitL) (fun a => ns "stack" (pkInit a.1 a.2)) := refutedBy pkInit_iff (.obj 5, ⟨V.list [V.list [st "x", .int 1], V.list [st "y", .int 2]], none, none, none⟩) pkW
theorem pkInit_wrong3 : ¬Law (PkInitL) (fun a => setTo "results" (Ut.listV []) (pkInit a.1 a.2)) := refutedBy pkInit_iff (.obj 5, ⟨V.list [V.list [st "x", .int 1], V.list [st "y", .int 2]], none, none, none⟩) pkW
/-- The default of verbose is None. -/
theorem pkInit_wrong4 : ¬Law (PkInitL) (fun a => setTo "verbose" .none (pkInit a.1 a.2)) := refutedBy pkInit_iff (.obj 5, ⟨V.list [V.list [st "x", .int 1], V.list [st "y", .int 2]], none, none, none⟩) pkW
theorem pkInit_wrong5 : ¬Law (PkInitL) (fun a => setTo "character_cls" (st "x") (pkInit a.1 a.2)) := refutedBy pkInit_iff (.obj 5, ⟨V.list [V.list [st "x", .int 1], V.list [st "y", .int 2]], none, none, none⟩) pkW
/-- The default of compile_keymap() is used for the empty key. -/
theorem pkInit_wrong6 : ¬Law (PkInitL) (fun a => argF "compile_keymap" (fun l => l.take 1) (pkInit a.1 a.2)) := refutedBy pkInit_iff (.obj 5, ⟨V.list [V.list [st "x", .int 1], V.list [st "y", .int 2]], none, none, none⟩) pkW
/-- Only the first pair is taken. -/
theorem pkInit_wrong7 : ¬Law (PkInitL) (fun a => argF "compile_keymap" (fun _ => [dictOf [(V.list [st "a"], .int 1)], V.list []]) (pkInit a.1 a.2)) := refutedBy pkInit_iff (.obj 5, ⟨V.list [V.list [st "x", .int 1], V.list [st "y", .int 2]], none, none, none⟩) pkW
/-- The first of two pairs with the same keys counts. -/
theorem pkInit_wrong8 : ¬Law (PkInitL) (fun a => argF "compile_keymap" (fun _ => [dictOf [(V.list [st "a"], .int 1)], V.list []]) (pkInit a.1 a.2)) := refutedBy pkInit_iff (.obj 5, ⟨V.list [V.list [st "x", .int 1], V.list [st "y", .int 2]], none, none, none⟩) (pkW [("parse_keys", [.ok (Ut.listV [st "a"])])])
theorem pkInit_wrong9 : ¬Law (PkInitL) (fun a => sk "print" (pkInit a.1 a.2)) := refutedBy pkInit_iff (.obj 5, ⟨V.list [], some (.bool true), none, none⟩) (pkW [] [("verbose", yes)])
/-- The keys before are lost. -/
theorem pkPush_wrong1 : ¬Law (PkPushL) (fun a => argM "append" (fun _ => [V.list [st "I", Ut.listV [st "a"]]]) (pkPush a.1 a.2)) := refutedBy pkPush_iff ((.obj 5), (.obj 6)) pkW
/-- A key that does not fit counts as a character. -/
theorem pkPush_wrong2 : ¬Law (PkPushL) (fun a => argM "append" (fun _ => [V.list [st "S", Ut.listV [st "e", st "a"]]]) (pkPush a.1 a.2)) := refutedBy pkPush_iff ((.obj 5), (.obj 6)) pkW
/-- The keys stay after a failure. -/
theorem pkPush_wrong3 : ¬Law (PkPushL) (fun a => ns "stack" (pkPush a.1 a.2)) := refutedBy pkPush_iff ((.obj 5), (.obj 6)) pkW
/-- The search does not begin anew. -/
theorem pkPush_wrong4 : ¬Law (PkPushL) (fun a => ns "k" (pkPush a.1 a.2)) := refutedBy pkPush_iff ((.obj 5), (.obj 6)) pkW
theorem pkPush_wrong5 : ¬Law (PkPushL) (fun a => setTo "k" (.obj 20) (pkPush a.1 a.2)) := refutedBy pkPush_iff ((.obj 5), (.obj 6)) pkW
/-- A single letter is no failure. -/
theorem pkPush_wrong6 : ¬Law (PkPushL) (fun a => argM "append" (fun _ => [V.list [st "I", Ut.listV [st "a"]]]) (pkPush a.1 a.2)) := refutedBy pkPush_iff ((.obj 5), (.obj 6)) pkFirst
theorem pkPush_wrong7 : ¬Law (PkPushL) (fun a => (do let _ ← pkPush a.1 a.2; return .bool false)) := refutedBy pkPush_iff ((.obj 5), (.obj 6)) pkW
/-- The next table is not taken. -/
theorem pkPush_wrong8 : ¬Law (PkPushL) (fun a => ns "k" (pkPush a.1 a.2)) := refutedBy pkPush_iff ((.obj 5), (.obj 6)) pkTab
/-- The key is not kept. -/
theorem pkPush_wrong9 : ¬Law (PkPushL) (fun a => sk "list.append" (pkPush a.1 a.2)) := refutedBy pkPush_iff ((.obj 5), (.obj 6)) pkTab
theorem pkPush_wrong10 : ¬Law (PkPushL) (fun a => argM "append" (fun _ => [V.list [st "left", Ut.listV [st "a"]]]) (pkPush a.1 a.2)) := refutedBy pkPush_iff ((.obj 5), (.obj 6)) pkHit
theorem pkPush_wrong11 : ¬Law (PkPushL) (fun a => ns "stack" (pkPush a.1 a.2)) := refutedBy pkPush_iff ((.obj 5), (.obj 6)) pkHit
theorem pkPush_wrong12 : ¬Law (PkPushL) (fun a => sk "print" (pkPush a.1 a.2)) := refutedBy pkPush_iff ((.obj 5), (.obj 6)) (pkW [] [("verbose", yes)])
/-- An empty queue is asked too. -/
theorem pkGet_wrong1 : ¬Law (PkGet) (fun a => (do let r ← rd a "results"; me r "popleft")) := refutedBy pkGet_iff (.obj 5) (pkW [] [("results", .ok (Ut.listV []))])
theorem pkGet_wrong2 : ¬Law (PkGet) (fun a => (do let _ ← pkGet a; return .none)) := refutedBy pkGet_iff (.obj 5) pkW
theorem pkGet_wrong3 : ¬Law (PkGet) (fun a => (return .none)) := refutedBy pkGet_iff (.obj 5) pkW
/-- The last event is given. -/
theorem pkGet_wrong4 : ¬Law (PkGet) (fun a => (do let b ← flagL a "results"; if b = true then do { let r ← rd a "results"; me r "pop" } else return .none)) := refutedBy pkGet_iff (.obj 5) pkW
theorem pkEmpty_wrong1 : ¬Law (PkEmpty) (fun a => (return .bool true)) := refutedBy pkEmpty_iff (.obj 5) pkW
theorem pkEmpty_wrong2 : ¬Law (PkEmpty) (fun a => (do let b ← flagL a "results"; return .bool b)) := refutedBy pkEmpty_iff (.obj 5) pkW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
