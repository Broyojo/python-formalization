import PyLean.TextLibs.Wh.WrongHead
import PyLean.TextLibs.Wh.Util

/-! Lib/wsgiref/util.py, types.py and two functions of handlers.py: the laws of Wh/Util.lean as statements about a function, and wrong functions that they refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### util.py -/
def WrapInitL (p : V × V × Option V → M V) : Prop := Obeys WrapInitAt p
/-- 4096 as the default -/
theorem wrapInit_wrong1 : ¬WrapInitL (fun a => wrapInit (a.1, a.2.1, some (dflt a.2.2 (.int 4096)))) := wr wrapInit_iff (me1, .obj 5, none) (slW []) (by decide +kernel)
/-- blksize is dropped. -/
theorem wrapInit_wrong2 : ¬WrapInitL (fun a => wrapInit (a.1, a.2.1, none)) := wr wrapInit_iff (me1, .obj 5, some (.int 7)) (slW []) (by decide +kernel)
/-- close is never kept. -/
theorem wrapInit_wrong3 : ¬WrapInitL (fun a => noSet "close" (wrapInit a)) := wr wrapInit_iff (me1, .obj 5, none) (slW [("close", o 9)]) (by decide +kernel)
/-- A file without a close is an AttributeError. -/
theorem wrapInit_wrong4 : ¬WrapInitL (fun a => do let _ ← setV a.1 "filelike" a.2.1; let _ ← setV a.1 "blksize" (dflt a.2.2 (.int 8192)); let _ ← setV a.1 "close" (← readP a.2.1 "close"); return .none) := wr wrapInit_iff (me1, .int 5, none) (slW []) (by decide +kernel)
def WrapIterL (p : V → M V) : Prop := Obeys Fi.ItselfAt p
/-- A new iterator over it -/
theorem wrapIter_wrong1 : ¬WrapIterL (fun o => call "iter" [o]) := wr Fi.itself_iff me1 (slW []) (by decide +kernel)
theorem wrapIter_wrong2 : ¬WrapIterL (fun _ => return .none) := wr Fi.itself_iff me1 (slW []) (by decide +kernel)
/-- The file is given. -/
theorem wrapIter_wrong3 : ¬WrapIterL (fun o => readP o "filelike") := wr Fi.itself_iff me1 (slW []) (by decide +kernel)
def WrapNextL (p : V → M V) : Prop := Obeys WrapNextAt p
def rdW (v : A) : World := slW [("filelike", o 5), ("blksize", int 7)] [("read", [v])]
/-- An empty block is given. -/
theorem wrapNext_wrong1 : ¬WrapNextL (fun o => meth o "read" []) := wr wrapNext_iff me1 (rdW (txt "")) (by decide +kernel)
theorem wrapNext_wrong2 : ¬WrapNextL (fun o => tryX (wrapNext o) ["StopIteration"] fun _ => return .none) := wr wrapNext_iff me1 (rdW (txt "")) (by decide +kernel)
/-- The size is not given to read(). -/
theorem wrapNext_wrong3 : ¬WrapNextL (fun o => do let d ← meth (← readP o "filelike") "read"; if (← truthM d) = true then return d else raise noMoreX) := wr wrapNext_iff me1 (rdW (txt "a")) (by decide +kernel)
/-- Only None ends it. -/
theorem wrapNext_wrong4 : ¬WrapNextL (fun o => do let r ← readP (← readP o "filelike") "read"; let d ← callV r [← readP o "blksize"]; if d = .none then raise noMoreX else return d) := wr wrapNext_iff me1 (rdW (txt "")) (by decide +kernel)
def GuessL (p : V → M V) : Prop := Obeys GuessAt p
def getW (l : List A) (r : List (String × List A) := []) : World := slW [] (("get", l) :: r)
/-- Each true value is https. -/
theorem guess_wrong1 : ¬GuessL (fun e => do if (← truthM (← meth e "get" [st "HTTPS"])) = true then return st "https" else return st "http") := wr guess_iff me1 (getW [txt "off"]) (by decide +kernel)
/-- '1' is not known. -/
theorem guess_wrong2 : ¬GuessL (fun e => do let v ← meth e "get" [st "HTTPS"]; if (← isAmong v [cs "yes", cs "on"]) = true then return st "https" else return st "http") := wr guess_iff me1 (getW [txt "1"]) (by decide +kernel)
/-- The case does not count. -/
theorem guess_wrong3 : ¬GuessL (fun e => do let v ← meth e "get" [st "HTTPS"]; if (← isAmong (← lowerM v) [cs "yes", cs "on", cs "1"]) = true then return st "https" else return st "http") := wr guess_iff me1 (getW [txt "ON"]) (by decide +kernel)
/-- A missing HTTPS is a KeyError. -/
theorem guess_wrong4 : ¬GuessL (fun e => do let v ← itemGet e (st "HTTPS"); if (← isAmong v [cs "yes", cs "on", cs "1"]) = true then return st "https" else return st "http") := wr guess_iff me1 (getW [ok]) (by decide +kernel)
def AppUriL (p : V → M V) : Prop := Obeys AppUriAt p
/-- An environ with these answers of [] in turn and of get() -/
def envW (items gets : List A) (q : A := txt "/q") : World := slW [] [("[]", items), ("get", gets), ("quote", [q])]
/-- The port of http is written too. -/
theorem appUri_wrong1 : ¬AppUriL (fun e => altered (renamed "quote" id) (onAnswer (fun v => if v = st "http://s/q" then st "http://s:80/q" else v) (appUri e))) := wr appUri_iff me1 (envW [txt "http", txt "s", txt "http", txt "80"] [ok, ok]) (by decide +kernel)
/-- SERVER_NAME comes before HTTP_HOST. -/
theorem appUri_wrong2 : ¬AppUriL (fun e => faked (fun c => decide (c.args.drop 1 = [st "HTTP_HOST"])) (.ok .none) (appUri e)) := wr appUri_iff me1 (envW [txt "http", txt "h", txt "http", txt "80"] [txt "h", ok]) (by decide +kernel)
/-- An empty SCRIPT_NAME stays empty. -/
theorem appUri_wrong3 : ¬AppUriL (fun e => reArg "quote" (fun l => if l = [st "/"] then [st ""] else l) (appUri e)) := wr appUri_iff me1 (envW [txt "http", txt "s", txt "http", txt "80"] [ok, ok]) (by decide +kernel)
/-- UTF-8 in the path -/
theorem appUri_wrong4 : ¬AppUriL (fun e => altered (renamed "quote" fun c => { c with kw := [] }) (appUri e)) := wr appUri_iff me1 (envW [txt "http", txt "s", txt "http", txt "80"] [ok, ok]) (by decide +kernel)
/-- 80 is the port of https too. -/
theorem appUri_wrong5 : ¬AppUriL (fun e => onAnswer (fun _ => st "https://s:443/q") (appUri e)) := wr appUri_iff me1 (envW [txt "https", txt "s", txt "https", txt "443"] [ok, ok]) (by decide +kernel)
/-- A SERVER_PORT that is a number is written. -/
theorem appUri_wrong6 : ¬AppUriL (fun e => passes "TypeError" (appUri e)) := wr appUri_iff me1 (envW [txt "http", txt "s", txt "http", int 8080, int 8080] [ok, ok]) (by decide +kernel)
def ReqUriL (p : V × Option V → M V) : Prop := Obeys ReqUriAt p
def rqW (gets : List A) (q : A := txt "/p") : World := slW [] [("application_uri", [txt "http://h/"]), ("get", gets), ("quote", [q]), ("[]", [txt "a=b"])]
/-- The first '/' of the path stays without a SCRIPT_NAME. -/
theorem reqUri_wrong1 : ¬ReqUriL (fun a => onAnswer (fun _ => st "http://h//p") (reqUri a)) := wr reqUri_iff (me1, none) (rqW [txt "/p", ok, ok]) (by decide +kernel)
/-- The query is left out by default. -/
theorem reqUri_wrong2 : ¬ReqUriL (fun a => reqUri (a.1, some (dflt a.2 (.bool false)))) := wr reqUri_iff (me1, none) (rqW [txt "/p", ok, txt "a=b"]) (by decide +kernel)
/-- include_query is dropped. -/
theorem reqUri_wrong3 : ¬ReqUriL (fun a => reqUri (a.1, none)) := wr reqUri_iff (me1, some (.int 0)) (rqW [txt "/p", ok, txt "a=b"]) (by decide +kernel)
/-- '/' only is safe. -/
theorem reqUri_wrong4 : ¬ReqUriL (fun a => altered (renamed "quote" fun c => { c with kw := [(cs "safe", st "/"), (cs "encoding", st "latin1")] }) (reqUri a)) := wr reqUri_iff (me1, none) (rqW [txt "/p", ok, ok]) (by decide +kernel)
/-- '?' stays with an empty query. -/
theorem reqUri_wrong5 : ¬ReqUriL (fun a => onAnswer (fun v => match v with | .str t => .str (t ++ cs "?") | v => v) (reqUri a)) := wr reqUri_iff (me1, none) (rqW [txt "/p", ok, txt ""]) (by decide +kernel)
def ShiftL (p : Kinds × V → M V) : Prop := Obeys ShiftAt p
def pathW (p s : String) (n : A) : World := slW [] [("get", [txt p, txt s]), ("posixpath.normpath", [n])]
/-- '' for an empty path -/
theorem shift_wrong1 : ¬ShiftL (fun e => onAnswer (fun v => if v = .none then st "" else v) (shiftM e)) := wr shift_iff (k0, me1) (pathW "" "" ok) (by decide +kernel)
/-- PATH_INFO is not set. -/
theorem shift_wrong2 : ¬ShiftL (fun e => without "[]=" (shiftM e)) := wr shift_iff (k0, me1) (pathW "/a/b" "/s" (txt "/s/a")) (by decide +kernel)
/-- An empty piece in the middle counts. -/
theorem shift_wrong3 : ¬ShiftL (fun e => onAnswer (fun _ => st "") (shiftM e)) := wr shift_iff (k0, me1) (pathW "//a/b" "" (txt "/a")) (by decide +kernel)
/-- '.' is given for a path that ends with it. -/
theorem shift_wrong4 : ¬ShiftL (fun e => onAnswer (fun v => if v = .none then st "." else v) (shiftM e)) := wr shift_iff (k0, me1) (pathW "/." "" (txt "/")) (by decide +kernel)
/-- A path without a '/' is taken whole. -/
theorem shift_wrong5 : ¬ShiftL (fun e => tryX (shiftM e) ["IndexError"] fun _ => return st "a") := wr shift_iff (k0, me1) (pathW "a" "" ok) (by decide +kernel)
/-- SCRIPT_NAME gets no '/' at its end for the path '/'. -/
theorem shift_wrong6 : ¬ShiftL (fun e => altered (fun c => if c.args = [me1, st "SCRIPT_NAME", st "/s/"] then { c with args := [me1, st "SCRIPT_NAME", st "/s"] } else c) (shiftM e)) := wr shift_iff (k0, me1) (pathW "/" "/s" (txt "/s")) (by decide +kernel)
/-- The name is not made normal. -/
theorem shift_wrong7 : ¬ShiftL (fun e => without "posixpath.normpath" (shiftM e)) := wr shift_iff (k0, me1) (pathW "/a" "/s" (txt "/s/a")) (by decide +kernel)
/-- A PATH_INFO of a subclass of str is refused, or left alone. -/
def kP : Kinds := { name := fun _ => cs "C", base := fun n => if n = 9 then some (st "/a/b") else none }
def pathO : World := slW [] [("get", [o 9, txt "/s"]), ("posixpath.normpath", [txt "/s/a"])]
theorem shift_wrong8 : ¬ShiftL (fun a => shiftM ({ a.1 with base := fun _ => none }, a.2)) := wr shift_iff (kP, me1) pathO (by decide +kernel)
theorem shift_wrong9 : ¬ShiftL (fun a => onAnswer (fun v => if a.1.base 9 = some (st "/a/b") then .none else v) (shiftM a)) := wr shift_iff (kP, me1) pathO (by decide +kernel)
def SetupTestL (p : V → M V) : Prop := Obeys SetupTestAt p
def suW (inn : List A) (scheme : List A) : World := slW [] [("in", inn), ("[]", txt "n" :: scheme)]
/-- The environ is given. -/
theorem setupTest_wrong1 : ¬SetupTestL (fun e => onAnswer (fun _ => e) (setupTest e)) := wr setupTest_iff me1 (suW [no, no] [txt "http"]) (by decide +kernel)
/-- localhost is the name of the host. -/
theorem setupTest_wrong2 : ¬SetupTestL (fun e => altered (fun c => { c with args := c.args.map fun v => if v = st "127.0.0.1" then st "localhost" else v }) (setupTest e)) := wr setupTest_iff me1 (suW [no, no] [txt "http"]) (by decide +kernel)
/-- PATH_INFO is set though there is a SCRIPT_NAME. -/
theorem setupTest_wrong3 : ¬SetupTestL (fun e => faked (isFn "in") (.ok (.bool false)) (setupTest e)) := wr setupTest_iff me1 (suW [yes] [txt "http"]) (by decide +kernel)
/-- The port of https is 80 too. -/
theorem setupTest_wrong4 : ¬SetupTestL (fun e => altered (fun c => { c with args := c.args.map fun v => if v = st "443" then st "80" else v }) (setupTest e)) := wr setupTest_iff me1 (suW [no, no] [txt "https", txt "https"]) (by decide +kernel)
/-- A port for each other scheme -/
theorem setupTest_wrong5 : ¬SetupTestL (fun e => do let _ ← setupTest e; meth e "setdefault" [st "SERVER_PORT", st "80"]) := wr setupTest_iff me1 (suW [no, no] [txt "ftp", txt "ftp"]) (by decide +kernel)
/-- The values that are there are replaced. -/
theorem setupTest_wrong6 : ¬SetupTestL (fun e => altered (fun c => if c.fn = cs "getattr" then { c with args := [e, st "__setitem__"] } else c) (setupTest e)) := wr setupTest_iff me1 (suW [no, no] [txt "http"]) (by decide +kernel)
def HopL (p : Kinds × V → M V) : Prop := Obeys HopAt p
/-- The case counts. -/
theorem hop_wrong1 : ¬HopL (fun a => return .bool (hopNames.any fun t => a.2 == .str t)) := wr hop_iff (k0, st "Connection") (slW []) (by decide +kernel)
/-- "te" is left out. -/
theorem hop_wrong2 : ¬HopL (fun a => if a.2 = st "TE" then return .bool false else hopM a) := wr hop_iff (k0, st "TE") (slW []) (by decide +kernel)
/-- A part of a name is enough. -/
theorem hop_wrong3 : ¬HopL (fun a => if a.2 = st "upgrade-x" then return .bool true else hopM a) := wr hop_iff (k0, st "upgrade-x") (slW []) (by decide +kernel)
/-- An answer of lower() that cannot be hashed is no such header. -/
theorem hop_wrong4 : ¬HopL (fun a => tryX (hopM a) ["TypeError"] fun _ => return .bool false) := wr hop_iff (k0, me1) (slW [] [("lower", [.ok (listV [])])]) (by decide +kernel)
/-- A set that lower() gives raises as a list does. -/
theorem hop_wrong5 : ¬HopL (fun a => do let v ← lowerM a.2; match noSetX a.1 v with | some e => raise e | none => hopM a) := wr hop_iff ({ k0 with base := fun n => if n = 4 then some (rawV "set" []) else none, noHash := fun n => if n = 4 then some (typeX (cs "unhashable type: 'set'")) else none }, me1) (slW [] [("lower", [o 4])]) (by decide +kernel)

/-! ### types.py: each of the ten has its own statement. -/
def StubL {α : Type} (p : α → M V) : Prop := Obeys StubAt p
theorem stub_not {α : Type} (a : α) {m : M V} (h : look [] (m (slW []) s0) ≠ look [] ((.ok .none, s0) : R V)) : ¬StubL (fun _ : α => m) := fun L => h (congrArg (look []) (L a (slW []) s0))
/-- NotImplementedError is raised. -/
theorem stub_wrong1 {α : Type} (a : α) : ¬StubL (fun _ : α => raise (builtinX "NotImplementedError" ["RuntimeError"])) := stub_not a (by decide +kernel)
/-- `...` is given, which is what stands in the body. -/
theorem stub_wrong2 {α : Type} (a : α) : ¬StubL (fun _ : α => return cls "Ellipsis") := stub_not a (by decide +kernel)
/-- Empty bytes are given, as the annotation of read() says. -/
theorem stub_wrong3 {α : Type} (a : α) : ¬StubL (fun _ : α => return bytesV []) := stub_not a (by decide +kernel)
/-- self is asked. -/
theorem stub_wrong4 {α : Type} (a : α) : ¬StubL (fun _ : α => do let _ ← readP me1 "read"; return .none) := stub_not a (by decide +kernel)

/-! ### handlers.py -/
def DateL (p : V → M V) : Prop := Obeys DateAt p
def tmW (l : List Int) : World := slW [] [("time.gmtime", [tuple (l.map V.int)])]
/-- The day has no 0 in front. -/
theorem date_wrong1 : ¬DateL (fun v => onAnswer (fun _ => st "Thu, 1 Jan 1970 00:00:00 GMT") (dateM v)) := wr date_iff (.int 0) (tmW [1970, 1, 1, 0, 0, 0, 3, 1, 0]) (by decide +kernel)
/-- The week begins with Sunday. -/
theorem date_wrong2 : ¬DateL (fun v => onAnswer (fun _ => st "Wed, 01 Jan 1970 00:00:00 GMT") (dateM v)) := wr date_iff (.int 0) (tmW [1970, 1, 1, 0, 0, 0, 3, 1, 0]) (by decide +kernel)
/-- January is the month 0. -/
theorem date_wrong3 : ¬DateL (fun v => onAnswer (fun _ => st "Thu, 01 Feb 1970 00:00:00 GMT") (dateM v)) := wr date_iff (.int 0) (tmW [1970, 1, 1, 0, 0, 0, 3, 1, 0]) (by decide +kernel)
/-- The local time -/
theorem date_wrong4 : ¬DateL (fun v => altered (renamed "time.gmtime" fun c => { c with fn := cs "time.localtime" }) (dateM v)) := wr date_iff (.int 0) (tmW [1970, 1, 1, 0, 0, 0, 3, 1, 0]) (by decide +kernel)
/-- A year with less than four digits gets a 0 in front. -/
theorem date_wrong5 : ¬DateL (fun v => onAnswer (fun _ => st "Thu, 01 Jan 0999 00:00:00 GMT") (dateM v)) := wr date_iff (.int 0) (tmW [999, 1, 1, 0, 0, 0, 3, 1, 0]) (by decide +kernel)
def ReadEnvL (p : Unit → M V) : Prop := Obeys ReadEnvAt p
def oeW (l : List (V × V)) (need : List A) (soft : A := ok) (p : A := txt "linux") : World := slW [("platform", p)] [("sys.getfilesystemencoding", [txt "utf-8"]), ("os.environ.items", [.ok (listV (l.map fun x => V.list [x.1, x.2]))]), ("_needs_transcode", need), ("os.environ.get", [soft])]
/-- No value is decoded anew. -/
theorem readEnv_wrong1 : ¬ReadEnvL (fun a => faked (isFn "_needs_transcode") (.ok (.bool false)) (readEnv a)) := wr readEnv_iff () (oeW [(st "PATH_INFO", st "é")] [yes]) (by decide +kernel)
/-- os.environ itself is given. -/
theorem readEnv_wrong2 : ¬ReadEnvL (fun a => onAnswer (fun _ => cls "os.environ") (readEnv a)) := wr readEnv_iff () (oeW [] []) (by decide +kernel)
/-- On Windows the values are taken as on Linux. -/
theorem readEnv_wrong3 : ¬ReadEnvL (fun a => faked (isAttr "platform") (txt "linux") (readEnv a)) := wr readEnv_iff () (oeW [(st "PATH_INFO", st "é")] [yes] (txt "Apache/2") (txt "win32")) (by decide +kernel)
/-- A character that has no bytes ends the reading, and what was read is given. -/
theorem readEnv_wrong4 : ¬ReadEnvL (fun a => tryX (readEnv a) ["UnicodeEncodeError"] fun _ => newM 0 (.dict .nil)) := wr readEnv_iff () (oeW [(st "PATH_INFO", .str [0xd800])] [yes]) (by decide +kernel)
/-- The case of SERVER_SOFTWARE counts. -/
theorem readEnv_wrong5 : ¬ReadEnvL (fun a => faked (isFn "os.environ.get") (txt "x") (readEnv a)) := wr readEnv_iff () (oeW [(st "PATH_INFO", .str [0xd800])] [yes] (txt "Microsoft-IIS/10") (txt "win32")) (by decide +kernel)
/-- Each value is decoded anew. -/
theorem readEnv_wrong6 : ¬ReadEnvL (fun a => faked (isFn "_needs_transcode") (.ok (.bool true)) (readEnv a)) := wr readEnv_iff () (oeW [(st "HOME", st "é")] [no]) (by decide +kernel)
/-- Another platform counts as Windows: each whose name has 'win' in it, or begins with it, as `'win' in sys.platform` says. -/
theorem readEnv_wrong7 : ¬ReadEnvL (fun a => faked (isAttr "platform") (txt "win32") (readEnv a)) := wr readEnv_iff () (oeW [(st "PATH_INFO", st "é")] [yes] (txt "Apache/2") (txt "cygwin")) (by decide +kernel)
theorem readEnv_wrong8 : ¬ReadEnvL (fun a => faked (isAttr "platform") (txt "win32") (readEnv a)) := wr readEnv_iff () (oeW [(st "PATH_INFO", st "é")] [yes] (txt "Apache/2") (txt "darwin")) (by decide +kernel)
def ceE (enc : String) (l : List (V × V)) (p : A := txt "linux") : World := slW [("platform", p)] [("sys.getfilesystemencoding", [txt enc]), ("os.environ.items", [.ok (listV (l.map fun x => V.list [x.1, x.2]))]), ("_needs_transcode", [yes]), ("os.environ.get", [txt "x"]), ("str.encode", [o 7]), ("decode", [txt "d"])]
/-- `v.encode('utf-8', esc)` for `v.encode(enc, esc)`, where the locale says ascii or iso8859-1 -/
theorem readEnv_wrong9 : ¬ReadEnvL (fun a => faked (isFn "sys.getfilesystemencoding") (txt "utf-8") (readEnv a)) := wr readEnv_iff () (ceE "ascii" [(st "PATH_INFO", st "é")]) (by decide +kernel)
theorem readEnv_wrong10 : ¬ReadEnvL (fun a => faked (isFn "sys.getfilesystemencoding") (txt "utf-8") (readEnv a)) := wr readEnv_iff () (ceE "iso8859-1" [(st "PATH_INFO", st "é")]) (by decide +kernel)
/-- `v.encode(enc)` without surrogateescape: an escaped byte is an error. -/
theorem readEnv_wrong11 : ¬ReadEnvL (fun a => onAnswer (fun v => if v = .none then v else .dict .nil) (readEnv a)) := wr readEnv_iff () (ceE "ascii" [(st "PATH_INFO", .str [0xdce9])]) (by decide +kernel)
/-- On Windows the error handler is surrogateescape and not replace: a character that ascii does not have is an error there. -/
theorem readEnv_wrong12 : ¬ReadEnvL (fun a => faked (isAttr "platform") (txt "linux") (readEnv a)) := wr readEnv_iff () (ceE "ascii" [(st "PATH_INFO", st "é")] (txt "win32")) (by decide +kernel)
/-- Another codec, koi8-r, gets no error handler. -/
theorem readEnv_wrong13 : ¬ReadEnvL (fun a => altered (renamed "str.encode" fun c => { c with args := c.args.take 2 }) (readEnv a)) := wr readEnv_iff () (ceE "koi8-r" [(st "PATH_INFO", st "é")]) (by decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh
