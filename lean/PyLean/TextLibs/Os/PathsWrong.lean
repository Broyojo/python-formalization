import PyLean.TextLibs.Os.PathsUse
import PyLean.TextLibs.Os.PopenWrong

/-! Wrong functions that the laws of Os/Paths.lean refute -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Os

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

theorem fspathP_wrong {p} (x w) (d : look [] (p x w pS) ≠ look [] (fspathP x w pS)) : ¬FspathLaw p := fun L => off [] (fspath_iff.1 (L x w pS)) d
/-- The method is taken from the object. -/
theorem fspathP_wrong1 : ¬FspathLaw (fun x => altered (renamed "getattr" fun c => { c with args := x :: c.args.drop 1 }) (fspathP x)) := fspathP_wrong (.obj 5) (tell [no, o 6, o 7, tx "p"]) (by decide +kernel)
/-- Any answer is good. -/
theorem fspathP_wrong2 : ¬FspathLaw (fun x => ifPath x (return x) (do let c ← call "type" [x]; callM (← call "getattr" [c, st "__fspath__"]) x)) := fspathP_wrong (.obj 5) (tell [no, o 6, o 7, .ok (.int 3), tx "C"]) (by decide +kernel)
/-- An AttributeError from inside of the method says that there is no method. -/
theorem fspathP_wrong3 : ¬FspathLaw (fun x w => fspathP x { w with run := fun c s => if c.fn = cs "hasattr" then (.ok (.bool false), s.attrs) else w.run c s }) := fspathP_wrong (.obj 5) (tell [no, o 6, o 7, AE, yes, tx "C"]) (by decide +kernel)
/-- What is no path is written as a text. -/
theorem fspathP_wrong4 : ¬FspathLaw (fun x => if known x = true then do return .str (← shown x) else fspathP x) := fspathP_wrong (.int 5) (tell []) (by decide +kernel)
theorem checkBytes_wrong {p} (x w) (d : look [] (p x w pS) ≠ look [] (checkBytes x w pS)) : ¬CheckBytesLaw p := fun L => off [] (checkBytes_iff.1 (L x w pS)) d
/-- A text is good too. -/
theorem checkBytes_wrong1 : ¬CheckBytesLaw (fun x => if isStr x = true then return x else checkBytes x) := checkBytes_wrong (st "a") (tell []) (by decide +kernel)
/-- The error speaks of str. -/
theorem checkBytes_wrong2 : ¬CheckBytesLaw (fun x => ifBytes x (return x) (notA "str" x)) := checkBytes_wrong (.int 1) (tell []) (by decide +kernel)
/-- It gives nothing back. -/
theorem checkBytes_wrong3 : ¬CheckBytesLaw (fun x => do let _ ← checkBytes x; return .none) := checkBytes_wrong (.obj 5) (tell [yes]) (by decide +kernel)
theorem fscodec_wrong {p} (b x w) (d : look [] (useCodec p b x w pS) ≠ look [] (useCodec fscodec b x w pS)) : ¬FscodecLaw p := fun L => off [] (useCodec_only L b x w pS) d
/-- The error handler is strict. -/
theorem fscodec_wrong1 : ¬FscodecLaw (do let enc ← call "sys.getfilesystemencoding"; let _ ← call "sys.getfilesystemencodeerrors"; return (fsencodeWith enc (st "strict"), fsdecodeWith enc (st "strict"))) := fscodec_wrong true (st "a") (tell [tx "utf-8", tx "surrogateescape", tx "a", o 1]) (by decide +kernel)
/-- fspath is not asked. -/
theorem fscodec_wrong2 : ¬FscodecLaw (do let enc ← call "sys.getfilesystemencoding"; let err ← call "sys.getfilesystemencodeerrors"; return ((fun x => if isStr x = true then call "encode" [x, enc, err] else return x), fsdecodeWith enc err)) := fscodec_wrong true (st "a") (tell [tx "utf-8", tx "surrogateescape", tx "a", o 1]) (by decide +kernel)
/-- The functions are the wrong way round. -/
theorem fscodec_wrong3 : ¬FscodecLaw (do let q ← fscodec; return (q.2, q.1)) := fscodec_wrong true (st "a") (tell [tx "utf-8", tx "surrogateescape", tx "a", o 1]) (by decide +kernel)
/-- The encoding is asked at each use. -/
theorem fscodec_wrong4 : ¬FscodecLaw (return ((fun x => do let q ← fscodec; q.1 x), fun x => do let q ← fscodec; let _ ← call "sys.getfilesystemencoding"; q.2 x)) := fscodec_wrong false (.obj 5) (tell [tx "utf-8", tx "surrogateescape", o 5, yes, tx "a"]) (by decide +kernel)
def nS (name : String) : S := have_ [("os.name", st name), ("os.environ", .obj 6)]
theorem createMapping_wrong {p} (n i x w) (d : look [] (useMapping p i x w (nS n)) ≠ look [] (useMapping createMapping i x w (nS n))) : ¬CreateMappingLaw p := fun L => off [] (useMapping_only L i x w (nS n)) d
/-- The table is a copy, so that os.environb and os.environ part. -/
theorem createMapping_wrong1 : ¬CreateMappingLaw (do let m ← createMapping; return { m with data := .dict .nil }) := createMapping_wrong "posix" 0 .none (tell [tx "utf-8"]) (by decide +kernel)
/-- Lone surrogates are an error. -/
theorem createMapping_wrong2 : ¬CreateMappingLaw (do let m ← createMapping; return { m with encodekey := fun v => altered (renamed "encode" fun c => { c with args := c.args.take 2 }) (m.encodekey v) }) := createMapping_wrong "posix" 1 (st "a") (tell [tx "utf-8", o 1]) (by decide +kernel)
/-- A value that is no text is written as one. -/
theorem createMapping_wrong3 : ¬CreateMappingLaw (do let m ← createMapping; return { m with encodevalue := fun v => do m.encodevalue (.str (← shown v)) }) := createMapping_wrong "posix" 3 (.int 1) (tell [tx "utf-8", o 1]) (by decide +kernel)
/-- On Windows small letters stay in the names. -/
theorem createMapping_wrong4 : ¬CreateMappingLaw (do let m ← createMapping; return { m with encodekey := m.encodevalue }) := createMapping_wrong "nt" 1 (st "a") (tell [.ok .nil, tx "A"]) (by decide +kernel)
theorem reloadEnviron_wrong {p} (n w) (d : look [] (p w (nS n)) ≠ look [] (reloadEnviron w (nS n))) : ¬ReloadLaw p := fun L => off [] (reload_iff.1 (L w (nS n))) d
/-- What is gone in the process stays in the table. -/
theorem reloadEnviron_wrong1 : ¬ReloadLaw (do let d ← call "_create_environ"; let t ← call "getattr" [← nameM "environ", st "_data"]; let _ ← call "update" [t, d]; return .none) := reloadEnviron_wrong "posix" (tell [o 1, o 2]) (by decide +kernel)
/-- The object gets a new table, and os.environb keeps the old one. -/
theorem reloadEnviron_wrong2 : ¬ReloadLaw (do let d ← call "_create_environ"; let _ ← call "setattr" [← nameM "environ", st "_data", d]; return .none) := reloadEnviron_wrong "posix" (tell [o 1, o 2]) (by decide +kernel)
/-- On Windows the names stay as they are. -/
theorem reloadEnviron_wrong3 : ¬ReloadLaw (fun w s => reloadEnviron w { s with attrs := fun n => if n = cs "os.name" then some (st "posix") else s.attrs n }) := reloadEnviron_wrong "nt" (tell [o 1, o 3, vl [V.list [st "a", st "b"]], tx "A", o 2]) (by decide +kernel)
/-- The table is emptied before the new names are asked, so that it is empty after an error. -/
theorem reloadEnviron_wrong4 : ¬ReloadLaw (do let t ← call "getattr" [← nameM "environ", st "_data"]; let _ ← call "clear" [t]; let d ← call "_create_environ"; let _ ← call "update" [t, d]; return .none) := reloadEnviron_wrong "posix" (tell [osE]) (by decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
