import PyLean.TextLibs.Sk.WrongBase

/-! Lib/socket.py: the laws of Sk/Base.lean, Sk/IO.lean and Sk/Files.lean as statements about a function, and wrong functions that they refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)


/-! ### __repr__ -/
def SockReprL (p : Plat × Kinds × V → M V) : Prop := Obeys SockReprAt p
/-- No [closed] -/
theorem sockRepr_wrong1 : ¬SockReprL (fun a => onAnswer (fun v => match v with | .str t => .str (Bd.strip t) | v => v) (faked (isAttr "_closed") no (sockRepr a))) := wr sockRepr_iff (P0, k0, me1) (slW [("fileno", o 9), ("_closed", yes), ("__module__", txt "m"), ("__qualname__", txt "Q"), ("family", .ok (cls "AF_INET")), ("type", int 1), ("proto", int 0), ("getsockname", .ok (V.list [st "getsockname"])), ("getpeername", .ok (V.list [st "getpeername"]))] [("", [int 3]), ("getsockname", [.ok .none]), ("getpeername", [.ok .none]), ("str", [txt "A"])]) (by decide +kernel)
/-- A descriptor that is no number is written as it is. -/
theorem sockRepr_wrong2 : ¬SockReprL (fun a => tryX (sockRepr a) ["TypeError"] fun _ => return .str (cs "<m.Q fd=None>")) := wr sockRepr_iff (P0, k0, me1) (slW [("fileno", o 9), ("_closed", no), ("__module__", txt "m"), ("__qualname__", txt "Q"), ("family", .ok (cls "AF_INET")), ("type", int 1), ("proto", int 0), ("getsockname", .ok (V.list [st "getsockname"])), ("getpeername", .ok (V.list [st "getpeername"]))] [("", [.ok .none]), ("getsockname", [.ok .none]), ("getpeername", [.ok .none]), ("str", [txt "A"])]) (by decide +kernel)
/-- An OSError of getpeername() goes on. -/
theorem sockRepr_wrong3 : ¬SockReprL (fun a => do let r ← sockRepr a; let _ ← meth a.2.2 "getpeername"; return r) := wr sockRepr_iff (P0, k0, me1) (slW [("fileno", o 9), ("_closed", no), ("__module__", txt "m"), ("__qualname__", txt "Q"), ("family", .ok (cls "AF_INET")), ("type", int 1), ("proto", int 0), ("getsockname", .ok (V.list [st "getsockname"])), ("getpeername", .ok (V.list [st "getpeername"]))] [("", [int 3]), ("getsockname", [.ok .none]), ("getpeername", [ose]), ("str", [txt "A"])]) (by decide +kernel)
/-- Only one of the two addresses -/
theorem sockRepr_wrong4 : ¬SockReprL (fun a => faked (fun c => decide (target c = cs "getpeername")) (.ok .none) (sockRepr a)) := wr sockRepr_iff (P0, k0, me1) (slW [("fileno", o 9), ("_closed", no), ("__module__", txt "m"), ("__qualname__", txt "Q"), ("family", .ok (cls "AF_INET")), ("type", int 1), ("proto", int 0), ("getsockname", .ok (V.list [st "getsockname"])), ("getpeername", .ok (V.list [st "getpeername"]))] [("", [int 3]), ("getsockname", [.ok .none]), ("getpeername", [o 4]), ("str", [txt "A"])]) (by decide +kernel)
/-- An empty address is written too. -/
theorem sockRepr_wrong5 : ¬SockReprL (fun a => faked (isFn "bool") yes (sockRepr a)) := wr sockRepr_iff (P0, k0, me1) (slW [("fileno", o 9), ("_closed", no), ("__module__", txt "m"), ("__qualname__", txt "Q"), ("family", .ok (cls "AF_INET")), ("type", int 1), ("proto", int 0), ("getsockname", .ok (V.list [st "getsockname"])), ("getpeername", .ok (V.list [st "getpeername"]))] [("", [int 3]), ("getsockname", [o 4]), ("getpeername", [.ok .none]), ("bool", [no]), ("str", [txt "A"])]) (by decide +kernel)
/-- The name of the class without its module -/
theorem sockRepr_wrong6 : ¬SockReprL (fun a => faked (isAttr "__module__") (txt "") (sockRepr a)) := wr sockRepr_iff (P0, k0, me1) (slW [("fileno", o 9), ("_closed", no), ("__module__", txt "m"), ("__qualname__", txt "Q"), ("family", .ok (cls "AF_INET")), ("type", int 1), ("proto", int 0), ("getsockname", .ok (V.list [st "getsockname"])), ("getpeername", .ok (V.list [st "getpeername"]))] [("", [int 3]), ("getsockname", [.ok .none]), ("getpeername", [.ok .none]), ("str", [txt "A"])]) (by decide +kernel)
/-- A file number that is an object with a number of its own is refused by %i. -/
theorem sockRepr_wrong7 : ¬SockReprL (fun a => faked (isFn "int") (oops "TypeError") (sockRepr a)) := wr sockRepr_iff (P0, k0, me1) (slW [("fileno", o 9), ("_closed", yes), ("__module__", txt "m"), ("__qualname__", txt "Q"), ("family", .ok (cls "AF_INET")), ("type", int 1), ("proto", int 0)] [("", [o 8]), ("int", [int 5]), ("str", [txt "A"])]) (by decide +kernel)
/-- Its number is asked by another call. -/
theorem sockRepr_wrong8 : ¬SockReprL (fun a => altered (renamed "int" fun c => { c with fn := cs "index" }) (sockRepr a)) := wr sockRepr_iff (P0, k0, me1) (slW [("fileno", o 9), ("_closed", yes), ("__module__", txt "m"), ("__qualname__", txt "Q"), ("family", .ok (cls "AF_INET")), ("type", int 1), ("proto", int 0)] [("", [o 8]), ("int", [int 5]), ("str", [txt "A"])]) (by decide +kernel)
/-- Each exception of int() is the TypeError of %i. -/
theorem sockRepr_wrong9 : ¬SockReprL (fun a => tryX (sockRepr a) ["ValueError"] fun _ => raise (noIntX a.2.1 4 (.obj 9))) := wr sockRepr_iff (P0, k0, me1) (slW [("fileno", o 9), ("_closed", yes), ("__module__", txt "m"), ("__qualname__", txt "Q"), ("family", .ok (cls "AF_INET")), ("type", int 1), ("proto", int 0)] [("", [o 9]), ("int", [oops "ValueError"]), ("str", [txt "A"])]) (by decide +kernel)
/-- Object 4 is of a subclass of int and is 3, 9 one of a subclass of str, 6 one of bytes. -/
def kI : Kinds := { name := fun _ => cs "C", base := (fun n => if n = 4 then some (.int 3) else if n = 9 then some (st "5") else none), buf := (fun n => if n = 6 then some (cs "5") else none), full := fun _ => cs "m.C" }
/-- A text that a call gives is read as a number, as int() does. -/
def readsText (m : M V) : M V := fun w s => m { w with run := fun c s => match w.run c s with | (.ok (.str _), g) => if c.fn = cs "()" then (.ok (.int 5), g) else w.run c s | r => r } s
/-- `%i` is int(): the __int__ of a subclass of int is asked, a text is read, bytes and a text of a subclass are asked, or the TypeError is held back. -/
theorem sockRepr_wrong10 : ¬SockReprL (fun a => sockRepr (a.1, { a.2.1 with base := fun _ => none }, a.2.2)) := wr sockRepr_iff (P0, kI, me1) (slW [("fileno", o 9), ("_closed", yes), ("__module__", txt "m"), ("__qualname__", txt "Q"), ("family", .ok (cls "AF_INET")), ("type", int 1), ("proto", int 0)] [("", [o 4]), ("int", [int 5]), ("str", [txt "A"])]) (by decide +kernel)
theorem sockRepr_wrong11 : ¬SockReprL (fun a => readsText (sockRepr a)) := wr sockRepr_iff (P0, kI, me1) (slW [("fileno", o 9), ("_closed", yes), ("__module__", txt "m"), ("__qualname__", txt "Q"), ("family", .ok (cls "AF_INET")), ("type", int 1), ("proto", int 0)] [("", [txt "5"]), ("int", [int 5]), ("str", [txt "A"])]) (by decide +kernel)
theorem sockRepr_wrong12 : ¬SockReprL (fun a => sockRepr (a.1, { a.2.1 with buf := fun _ => none }, a.2.2)) := wr sockRepr_iff (P0, kI, me1) (slW [("fileno", o 9), ("_closed", yes), ("__module__", txt "m"), ("__qualname__", txt "Q"), ("family", .ok (cls "AF_INET")), ("type", int 1), ("proto", int 0)] [("", [o 6]), ("int", [int 5]), ("str", [txt "A"])]) (by decide +kernel)
theorem sockRepr_wrong13 : ¬SockReprL (fun a => passes "TypeError" (sockRepr a)) := wr sockRepr_iff (P0, kI, me1) (slW [("fileno", o 9), ("_closed", yes), ("__module__", txt "m"), ("__qualname__", txt "Q"), ("family", .ok (cls "AF_INET")), ("type", int 1), ("proto", int 0)] [("", [o 9]), ("int", [int 5]), ("str", [txt "A"])]) (by decide +kernel)
/-- None as self has no __class__. -/
theorem sockRepr_wrong14 : ¬SockReprL (fun a => if a.2.2 = .none then readP a.2.2 "__class__" else sockRepr a) := wr sockRepr_iff (P0, kI, .none) (slW []) (by decide +kernel)

/-! ### makefile -/
def MakefileL (p : Plat × Kinds × V × MakeArgs → M V) : Prop := Obeys MakefileAt p
/-- 'rb' as the default of mode -/
theorem makefile_wrong1 : ¬MakefileL (fun a => makefileM (a.1, a.2.1, a.2.2.1, { a.2.2.2 with mode := some (dflt a.2.2.2.mode (st "rb")) })) := wr makefile_iff (P0, k0, me1, {}) (slW [("_io_refs", int 0), ("DEFAULT_BUFFER_SIZE", int 8192)] [("SocketIO", [o 4]), ("io.BufferedRWPair", [o 5]), ("io.BufferedReader", [o 6]), ("io.BufferedWriter", [o 7]), ("io.text_encoding", [txt "locale"]), ("io.TextIOWrapper", [o 8])]) (by decide +kernel)
/-- 0 as the default of buffering -/
theorem makefile_wrong2 : ¬MakefileL (fun a => makefileM (a.1, a.2.1, a.2.2.1, { a.2.2.2 with buffering := some (dflt a.2.2.2.buffering (.int 0)) })) := wr makefile_iff (P0, k0, me1, {}) (slW [("_io_refs", int 0), ("DEFAULT_BUFFER_SIZE", int 8192)] [("SocketIO", [o 4]), ("io.BufferedRWPair", [o 5]), ("io.BufferedReader", [o 6]), ("io.BufferedWriter", [o 7]), ("io.text_encoding", [txt "locale"]), ("io.TextIOWrapper", [o 8])]) (by decide +kernel)
/-- The open file is not counted. -/
theorem makefile_wrong3 : ¬MakefileL (fun a => noSet "_io_refs" (makefileM a)) := wr makefile_iff (P0, k0, me1, {}) (slW [("_io_refs", int 0), ("DEFAULT_BUFFER_SIZE", int 8192)] [("SocketIO", [o 4]), ("io.BufferedRWPair", [o 5]), ("io.BufferedReader", [o 6]), ("io.BufferedWriter", [o 7]), ("io.text_encoding", [txt "locale"]), ("io.TextIOWrapper", [o 8])]) (by decide +kernel)
/-- A text without a buffer passes. -/
theorem makefile_wrong4 : ¬MakefileL (fun a => passes "ValueError" (makefileM a)) := wr makefile_iff (P0, k0, me1, { buffering := some (.int 0) }) (slW [("_io_refs", int 0), ("DEFAULT_BUFFER_SIZE", int 8192)] [("SocketIO", [o 4]), ("io.BufferedRWPair", [o 5]), ("io.BufferedReader", [o 6]), ("io.BufferedWriter", [o 7]), ("io.text_encoding", [txt "locale"]), ("io.TextIOWrapper", [o 8])]) (by decide +kernel)
/-- mode of the text file is not set. -/
theorem makefile_wrong5 : ¬MakefileL (fun a => noSet "mode" (makefileM a)) := wr makefile_iff (P0, k0, me1, {}) (slW [("_io_refs", int 0), ("DEFAULT_BUFFER_SIZE", int 8192)] [("SocketIO", [o 4]), ("io.BufferedRWPair", [o 5]), ("io.BufferedReader", [o 6]), ("io.BufferedWriter", [o 7]), ("io.text_encoding", [txt "locale"]), ("io.TextIOWrapper", [o 8])]) (by decide +kernel)
/-- Each mode passes. -/
theorem makefile_wrong6 : ¬MakefileL (fun a => passes "ValueError" (makefileM a)) := wr makefile_iff (P0, k0, me1, { mode := some (st "x") }) (slW [("_io_refs", int 0), ("DEFAULT_BUFFER_SIZE", int 8192)] [("SocketIO", [o 4]), ("io.BufferedRWPair", [o 5]), ("io.BufferedReader", [o 6]), ("io.BufferedWriter", [o 7]), ("io.text_encoding", [txt "locale"]), ("io.TextIOWrapper", [o 8])]) (by decide +kernel)
/-- newline is dropped. -/
theorem makefile_wrong7 : ¬MakefileL (fun a => makefileM (a.1, a.2.1, a.2.2.1, { a.2.2.2 with newline := none })) := wr makefile_iff (P0, k0, me1, { newline := some (st "") }) (slW [("_io_refs", int 0), ("DEFAULT_BUFFER_SIZE", int 8192)] [("SocketIO", [o 4]), ("io.BufferedRWPair", [o 5]), ("io.BufferedReader", [o 6]), ("io.BufferedWriter", [o 7]), ("io.text_encoding", [txt "locale"]), ("io.TextIOWrapper", [o 8])]) (by decide +kernel)
/-- errors is dropped. -/
theorem makefile_wrong8 : ¬MakefileL (fun a => makefileM (a.1, a.2.1, a.2.2.1, { a.2.2.2 with errors := none })) := wr makefile_iff (P0, k0, me1, { errors := some (st "ignore") }) (slW [("_io_refs", int 0), ("DEFAULT_BUFFER_SIZE", int 8192)] [("SocketIO", [o 4]), ("io.BufferedRWPair", [o 5]), ("io.BufferedReader", [o 6]), ("io.BufferedWriter", [o 7]), ("io.text_encoding", [txt "locale"]), ("io.TextIOWrapper", [o 8])]) (by decide +kernel)
/-- encoding is dropped. -/
theorem makefile_wrong9 : ¬MakefileL (fun a => makefileM (a.1, a.2.1, a.2.2.1, { a.2.2.2 with encoding := none })) := wr makefile_iff (P0, k0, me1, { encoding := some (st "ascii") }) (slW [("_io_refs", int 0), ("DEFAULT_BUFFER_SIZE", int 8192)] [("SocketIO", [o 4]), ("io.BufferedRWPair", [o 5]), ("io.BufferedReader", [o 6]), ("io.BufferedWriter", [o 7]), ("io.text_encoding", [txt "locale"]), ("io.TextIOWrapper", [o 8])]) (by decide +kernel)
/-- 'b' alone is no reading. -/
theorem makefile_wrong10 : ¬MakefileL (fun a => reArg "SocketIO" (fun l => if a.2.2.2.mode = some (st "b") then l.set 1 (st "") else l) (makefileM a)) := wr makefile_iff (P0, k0, me1, { mode := some (st "b") }) (slW [("_io_refs", int 0), ("DEFAULT_BUFFER_SIZE", int 8192)] [("SocketIO", [o 4]), ("io.BufferedRWPair", [o 5]), ("io.BufferedReader", [o 6]), ("io.BufferedWriter", [o 7]), ("io.text_encoding", [txt "locale"]), ("io.TextIOWrapper", [o 8])]) (by decide +kernel)
/-- A size of 1 is taken for the default. -/
theorem makefile_wrong11 : ¬MakefileL (fun a => if a.2.2.2.buffering = some (.int 1) then makefileM (a.1, a.2.1, a.2.2.1, { a.2.2.2 with buffering := none }) else makefileM a) := wr makefile_iff (P0, k0, me1, { buffering := some (.int 1) }) (slW [("_io_refs", int 0), ("DEFAULT_BUFFER_SIZE", int 8192)] [("SocketIO", [o 4]), ("io.BufferedRWPair", [o 5]), ("io.BufferedReader", [o 6]), ("io.BufferedWriter", [o 7]), ("io.text_encoding", [txt "locale"]), ("io.TextIOWrapper", [o 8])]) (by decide +kernel)
/-- 'rw' is only read. -/
theorem makefile_wrong12 : ¬MakefileL (fun a => if a.2.2.2.mode = some (st "rw") then makefileM (a.1, a.2.1, a.2.2.1, { a.2.2.2 with mode := some (st "r") }) else makefileM a) := wr makefile_iff (P0, k0, me1, { mode := some (st "rw") }) (slW [("_io_refs", int 0), ("DEFAULT_BUFFER_SIZE", int 8192)] [("SocketIO", [o 4]), ("io.BufferedRWPair", [o 5]), ("io.BufferedReader", [o 6]), ("io.BufferedWriter", [o 7]), ("io.text_encoding", [txt "locale"]), ("io.TextIOWrapper", [o 8])]) (by decide +kernel)
/-- A tuple with a list in it, as a member of the mode, is only a mode that is not allowed. -/
theorem makefile_wrong13 : ¬MakefileL (fun a => tryX (makefileM a) ["TypeError"] fun _ => raise (valueX (cs "invalid mode (('r', []),) (only r, w, b allowed)"))) := wr makefile_iff (P0, k0, me1, { mode := some (V.list [V.list [st "r", listV []]]) }) (slW [("_io_refs", int 0), ("DEFAULT_BUFFER_SIZE", int 8192)] [("SocketIO", [o 4]), ("io.BufferedRWPair", [o 5]), ("io.BufferedReader", [o 6]), ("io.BufferedWriter", [o 7]), ("io.text_encoding", [txt "locale"]), ("io.TextIOWrapper", [o 8])]) (by decide +kernel)
/-- One text for each _io_refs that is no number -/
theorem makefile_wrong14 : ¬MakefileL (fun a => retold (fun _ => cs "unsupported operand type(s) for +=: 'tuple' and 'int'") (makefileM a)) := wr makefile_iff (P0, k0, me1, {}) (slW [("_io_refs", tuple [.int 1]), ("DEFAULT_BUFFER_SIZE", int 8192)] [("SocketIO", [o 4]), ("io.BufferedRWPair", [o 5]), ("io.BufferedReader", [o 6]), ("io.BufferedWriter", [o 7]), ("io.text_encoding", [txt "locale"]), ("io.TextIOWrapper", [o 8])]) (by decide +kernel)
/-- An object is asked for its `+`. -/
theorem makefile_wrong15 : ¬MakefileL (fun a => altered (renamed "+=" fun c => { c with fn := cs "+" }) (makefileM a)) := wr makefile_iff (P0, k0, me1, {}) (slW [("_io_refs", o 9), ("DEFAULT_BUFFER_SIZE", int 8192)] [("SocketIO", [o 4]), ("io.BufferedRWPair", [o 5]), ("io.BufferedReader", [o 6]), ("io.BufferedWriter", [o 7]), ("io.text_encoding", [txt "locale"]), ("io.TextIOWrapper", [o 8])]) (by decide +kernel)

/-! ### _check_sendfile_params -/
def CheckL (p : Plat × Kinds × V × V × V × V → M V) : Prop := Obeys CheckAt p
/-- A count of 0 passes. -/
theorem check_wrong1 : ¬CheckL (fun a => if a.2.2.2.2.2 = .int 0 then return .none else checkM a) := wr check_iff (P0, k0, me1, .obj 3, .int 0, .int 0) (slW [("mode", txt "rb"), ("type", int 1)]) (by decide +kernel)
/-- A wrong type is a ValueError. -/
theorem check_wrong2 : ¬CheckL (fun a => tryX (checkM a) ["TypeError"] fun e => raise (valueX e.text)) := wr check_iff (P0, k0, me1, .obj 3, .int 0, st "a") (slW [("mode", txt "rb"), ("type", int 1)] [("repr", [txt "q"])]) (by decide +kernel)
/-- A file without a mode is refused. -/
theorem check_wrong3 : ¬CheckL (fun a => do if (← hasC a.2.1 "b" (← getOr a.2.2.2.1 "mode" (st "r"))) = true then return .none else raise (valueX (cs "file should be opened in binary mode"))) := wr check_iff (P0, k0, me1, .obj 3, .int 0, .none) (slW [("mode", oops "AttributeError"), ("type", int 1)]) (by decide +kernel)
/-- The type of the socket is not looked at. -/
theorem check_wrong4 : ¬CheckL (fun a => if a.2.2.2.2.2 = .none then do let _ ← getOr a.2.2.2.1 "mode" (st "b"); let _ ← readP a.2.2.1 "type"; return .none else checkM a) := wr check_iff (P0, k0, me1, .obj 3, .int 0, .none) (slW [("mode", txt "rb"), ("type", int 2)]) (by decide +kernel)
/-- `type == SOCK_STREAM`: a type with SOCK_NONBLOCK is refused. -/
theorem check_wrong5 : ¬CheckL (fun a => do let _ ← getOr a.2.2.2.1 "mode" (st "b"); if (← eqP a.1 (← readP a.2.2.1 "type") (cls "SOCK_STREAM")) = true then return .none else raise (valueX (cs "only SOCK_STREAM type sockets are supported"))) := wr check_iff (P0, k0, me1, .obj 3, .int 0, .none) (slW [("mode", txt "rb"), ("type", int 2049)]) (by decide +kernel)
/-- A text file passes. -/
theorem check_wrong6 : ¬CheckL (fun a => passes "ValueError" (checkM a)) := wr check_iff (P0, k0, me1, .obj 3, .int 0, .none) (slW [("mode", txt "r"), ("type", int 1)]) (by decide +kernel)

/-! ### SocketIO.__init__ -/
def IoInitL (p : Kinds × V × V × V → M V) : Prop := Obeys IoInitAt p
/-- Each mode passes. -/
theorem ioInit_wrong1 : ¬IoInitL (fun a => passes "ValueError" (ioInit a)) := wr ioInit_iff (k0, me1, .obj 2, st "x") (slW []) (by decide +kernel)
/-- The mode stays without a 'b'. -/
theorem ioInit_wrong2 : ¬IoInitL (fun a => setAs "_mode" a.2.2.2 (ioInit a)) := wr ioInit_iff (k0, me1, .obj 2, st "r") (slW []) (by decide +kernel)
/-- _timeout_occurred is not set. -/
theorem ioInit_wrong3 : ¬IoInitL (fun a => noSet "_timeout_occurred" (ioInit a)) := wr ioInit_iff (k0, me1, .obj 2, st "r") (slW []) (by decide +kernel)
/-- RawIOBase.__init__ is not called. -/
theorem ioInit_wrong4 : ¬IoInitL (fun a => skip "io.RawIOBase.__init__" (ioInit a)) := wr ioInit_iff (k0, me1, .obj 2, st "r") (slW []) (by decide +kernel)
/-- _writing is always False. -/
theorem ioInit_wrong5 : ¬IoInitL (fun a => setAs "_writing" (.bool false) (ioInit a)) := wr ioInit_iff (k0, me1, .obj 2, st "rw") (slW []) (by decide +kernel)
/-- 'wr' is taken for 'rw'. -/
theorem ioInit_wrong6 : ¬IoInitL (fun a => ioInit (a.1, a.2.1, a.2.2.1, if a.2.2.2 = st "wr" then st "rw" else a.2.2.2)) := wr ioInit_iff (k0, me1, .obj 2, st "wr") (slW []) (by decide +kernel)

/-! ### SocketIO.readinto -/
def ReadintoL (p : Plat × V × V → M V) : Prop := Obeys ReadintoAt p
/-- The timeout is not kept. -/
theorem readinto_wrong1 : ¬ReadintoL (fun a => noSet "_timeout_occurred" (readintoM a)) := wr readinto_iff (P0, me1, .obj 7) (slW [("_timeout_occurred", no)] [("recv_into", [oops "TimeoutError" ["OSError"]]), ("errno", [int 0])]) (by decide +kernel)
/-- After a timeout it is read again. -/
theorem readinto_wrong2 : ¬ReadintoL (fun a => faked (isAttr "_timeout_occurred") no (readintoM a)) := wr readinto_iff (P0, me1, .obj 7) (slW [("_timeout_occurred", yes)] [("recv_into", [int 3]), ("errno", [int 0])]) (by decide +kernel)
/-- Each OSError gives None. -/
theorem readinto_wrong3 : ¬ReadintoL (fun a => passes "OSError" (readintoM a)) := wr readinto_iff (P0, me1, .obj 7) (slW [("_timeout_occurred", no)] [("recv_into", [ose]), ("errno", [int 5])]) (by decide +kernel)
/-- The exception of a socket that does not block goes on. -/
theorem readinto_wrong4 : ¬ReadintoL (fun a => do let _ ← meth a.2.1 "_checkClosed"; let _ ← meth a.2.1 "_checkReadable"; let _ ← readP a.2.1 "_timeout_occurred"; meth (← readP a.2.1 "_sock") "recv_into" [a.2.2]) := wr readinto_iff (P0, me1, .obj 7) (slW [("_timeout_occurred", no)] [("recv_into", [oops "BlockingIOError" ["OSError"]]), ("errno", [int 11])]) (by decide +kernel)
/-- EWOULDBLOCK is not known. -/
theorem readinto_wrong5 : ¬ReadintoL (fun a => readintoM (fun n => if n = cs "EWOULDBLOCK" then some 11 else a.1 n, a.2)) := wr readinto_iff (P0, me1, .obj 7) (slW [("_timeout_occurred", no)] [("recv_into", [oops "BlockingIOError" ["OSError"]]), ("errno", [int 35])]) (by decide +kernel)
/-- _checkReadable() is not called. -/
theorem readinto_wrong6 : ¬ReadintoL (fun a => skip "_checkReadable" (readintoM a)) := wr readinto_iff (P0, me1, .obj 7) (slW [("_timeout_occurred", no)] [("recv_into", [int 3]), ("errno", [int 0])]) (by decide +kernel)
/-- A timeout with the errno EAGAIN gives None. -/
theorem readinto_wrong7 : ¬ReadintoL (fun a => tryX (readintoM a) ["OSError"] (againX a.1)) := wr readinto_iff (P0, me1, .obj 7) (slW [("_timeout_occurred", no)] [("recv_into", [oops "TimeoutError" ["OSError"]]), ("errno", [int 11])]) (by decide +kernel)

/-! ### SocketIO.write -/
def WriteL (p : Plat × V × V → M V) : Prop := Obeys WriteAt p
/-- Each OSError gives None. -/
theorem write_wrong1 : ¬WriteL (fun a => passes "OSError" (writeM a)) := wr write_iff (P0, me1, .obj 7) (slW [] [("send", [ose]), ("errno", [int 32])]) (by decide +kernel)
/-- The exception of a socket that does not block goes on. -/
theorem write_wrong2 : ¬WriteL (fun a => do let _ ← meth a.2.1 "_checkClosed"; let _ ← meth a.2.1 "_checkWritable"; meth (← readP a.2.1 "_sock") "send" [a.2.2]) := wr write_iff (P0, me1, .obj 7) (slW [] [("send", [oops "BlockingIOError" ["OSError"]]), ("errno", [int 11])]) (by decide +kernel)
/-- sendall -/
theorem write_wrong3 : ¬WriteL (fun a => reArg "getattr" (fun l => match l with | [o, n] => if n = st "send" then [o, st "sendall"] else l | l => l) (writeM a)) := wr write_iff (P0, me1, .obj 7) (slW [] [("send", [int 3]), ("errno", [int 0])]) (by decide +kernel)
/-- The number of the bytes is not given. -/
theorem write_wrong4 : ¬WriteL (fun a => give0 (writeM a)) := wr write_iff (P0, me1, .obj 7) (slW [] [("send", [int 3]), ("errno", [int 0])]) (by decide +kernel)
/-- _checkClosed() is not called. -/
theorem write_wrong5 : ¬WriteL (fun a => skip "_checkClosed" (writeM a)) := wr write_iff (P0, me1, .obj 7) (slW [] [("send", [int 3]), ("errno", [int 0])]) (by decide +kernel)

/-! ### SocketIO.readable -/
def ReadableL (p : V → M V) : Prop := Obeys (FieldAt "_reading") p
/-- A closed file answers too. -/
theorem readable_wrong1 : ¬ReadableL (fun o => do let _ ← readP o "closed"; readP o "_reading") := wr readable_iff me1 (slW [("closed", yes)]) (by decide +kernel)
/-- Another text -/
theorem readable_wrong2 : ¬ReadableL (fun o => tryX (readable o) ["ValueError"] fun _ => raise (valueX (cs "I/O operation on closed file."))) := wr readable_iff me1 (slW [("closed", yes)]) (by decide +kernel)
/-- Another answer -/
theorem readable_wrong3 : ¬ReadableL (fun o => writable o) := wr readable_iff me1 (slW [("closed", no), ("_reading", yes), ("_writing", no)] [("super().seekable", [no])]) (by decide +kernel)

/-! ### SocketIO.writable -/
def WritableL (p : V → M V) : Prop := Obeys (FieldAt "_writing") p
/-- A closed file answers too. -/
theorem writable_wrong1 : ¬WritableL (fun o => do let _ ← readP o "closed"; readP o "_writing") := wr writable_iff me1 (slW [("closed", yes)]) (by decide +kernel)
/-- Another text -/
theorem writable_wrong2 : ¬WritableL (fun o => tryX (writable o) ["ValueError"] fun _ => raise (valueX (cs "I/O operation on closed file."))) := wr writable_iff me1 (slW [("closed", yes)]) (by decide +kernel)
/-- Another answer -/
theorem writable_wrong3 : ¬WritableL (fun o => readable o) := wr writable_iff me1 (slW [("closed", no), ("_reading", yes), ("_writing", no)] [("super().seekable", [no])]) (by decide +kernel)

/-! ### SocketIO.seekable -/
def SeekableL (p : V → M V) : Prop := Obeys SeekableAt p
/-- A closed file answers too. -/
theorem seekable_wrong1 : ¬SeekableL (fun o => do let _ ← readP o "closed"; call "super().seekable" []) := wr seekable_iff me1 (slW [("closed", yes)]) (by decide +kernel)
/-- Another text -/
theorem seekable_wrong2 : ¬SeekableL (fun o => tryX (seekable o) ["ValueError"] fun _ => raise (valueX (cs "I/O operation on closed file."))) := wr seekable_iff me1 (slW [("closed", yes)]) (by decide +kernel)
/-- Another answer -/
theorem seekable_wrong3 : ¬SeekableL (fun o => do let _ ← readP o "closed"; return .bool true) := wr seekable_iff me1 (slW [("closed", no), ("_reading", yes), ("_writing", no)] [("super().seekable", [no])]) (by decide +kernel)

/-! ### SocketIO.fileno, name, mode, close -/
def FilenoL (p : V → M V) : Prop := Obeys FilenoAt p
theorem fileno_wrong1 : ¬FilenoL (fun o => skip "_checkClosed" (filenoM o)) := wr fileno_iff me1 (slW []) (by decide +kernel)
/-- The method of the file itself -/
theorem fileno_wrong2 : ¬FilenoL (fun o => do let _ ← meth o "_checkClosed"; meth o "fileno") := wr fileno_iff me1 (slW []) (by decide +kernel)
theorem fileno_wrong3 : ¬FilenoL (fun o => give0 (filenoM o)) := wr fileno_iff me1 (slW [] [("fileno", [int 3])]) (by decide +kernel)

/-! ### SocketIO.name -/
def NameL (p : V → M V) : Prop := Obeys NameAt p
theorem name_wrong1 : ¬NameL (fun o => meth o "fileno") := wr name_iff me1 (slW [("closed", yes)]) (by decide +kernel)
/-- None for a closed file -/
theorem name_wrong2 : ¬NameL (fun o => do if (← truthM (← readP o "closed")) = true then return .none else meth o "fileno") := wr name_iff me1 (slW [("closed", yes)]) (by decide +kernel)
/-- The other way round -/
theorem name_wrong3 : ¬NameL (fun o => do if (← truthM (← readP o "closed")) = true then meth o "fileno" else return .int (-1)) := wr name_iff me1 (slW [("closed", no)]) (by decide +kernel)

/-! ### SocketIO.mode -/
def ModeL (p : V → M V) : Prop := Obeys ModeAt p
theorem mode_wrong1 : ¬ModeL (fun o => readP o "mode") := wr mode_iff me1 (slW []) (by decide +kernel)
theorem mode_wrong2 : ¬ModeL (fun _ => return st "rwb") := wr mode_iff me1 (slW [("_mode", txt "rb")]) (by decide +kernel)
/-- A closed file is refused. -/
theorem mode_wrong3 : ¬ModeL (fun o => whenOpen (readP o "_mode") o) := wr mode_iff me1 (slW [("closed", yes)]) (by decide +kernel)

/-! ### SocketIO.close -/
def IoCloseL (p : V → M V) : Prop := Obeys IoCloseAt p
/-- A second close() counts down again. -/
theorem ioClose_wrong1 : ¬IoCloseL (fun o => faked (isAttr "closed") no (ioClose o)) := wr ioClose_iff me1 (slW [("closed", yes)]) (by decide +kernel)
/-- The socket is not told. -/
theorem ioClose_wrong2 : ¬IoCloseL (fun o => skip "_decref_socketios" (ioClose o)) := wr ioClose_iff me1 (slW [("closed", no)]) (by decide +kernel)
/-- The socket is closed. -/
theorem ioClose_wrong3 : ¬IoCloseL (fun o => reArg "getattr" (fun l => match l with | [o, n] => if n = st "_decref_socketios" then [o, st "close"] else l | l => l) (ioClose o)) := wr ioClose_iff me1 (slW [("closed", no)]) (by decide +kernel)
/-- _sock stays. -/
theorem ioClose_wrong4 : ¬IoCloseL (fun o => noSet "_sock" (ioClose o)) := wr ioClose_iff me1 (slW [("closed", no)]) (by decide +kernel)
/-- RawIOBase.close() is not called. -/
theorem ioClose_wrong5 : ¬IoCloseL (fun o => skip "io.RawIOBase.close" (ioClose o)) := wr ioClose_iff me1 (slW [("closed", no)]) (by decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk
