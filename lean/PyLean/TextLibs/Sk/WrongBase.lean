import PyLean.TextLibs.Sk.Files
import PyLean.TextLibs.Fi.WrongRead

/-! Lib/socket.py: the laws of Sk/Base.lean, Sk/IO.lean and Sk/Files.lean as statements about a function, and wrong functions that they refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- p is not f, because the two give or call another thing in the world w. -/
theorem wr {α : Type} {At : α → World → S → R V → Prop} {f p : α → M V} (h : ∀ {a w s y}, At a w s y ↔ y = f a w s) (a : α) (w : World) (d : look [] (p a w s0) ≠ look [] (f a w s0)) : ¬Obeys At p := not_obeys (f := f) (fun _ _ _ _ => h) [] a w s0 d
/-- Numbers of a platform. AF_INET6 is 30, and EWOULDBLOCK is another number than EAGAIN. -/
def P0 : Plat := fun n => if n = cs "AF_INET" then some 2 else if n = cs "AF_INET6" then some 30 else if n = cs "SOCK_STREAM" then some 1 else if n = cs "SOCK_DGRAM" then some 2 else if n = cs "EAGAIN" then some 11 else if n = cs "EWOULDBLOCK" then some 35 else none
def int (i : Int) : A := .ok (.int i)
def txt (t : String) : A := .ok (st t)
/-- An exception of the class c also gives None. -/
def give0 (m : M V) : M V := onAnswer (fun _ => .none) m
def tuple (l : List V) : A := .ok (V.list l)

/-! ### _intenum_converter -/
def ConverterL (p : V × V → M V) : Prop := Obeys ConverterAt p
/-- A ValueError goes on. -/
theorem converter_wrong1 : ¬ConverterL (fun a => callV a.2 [a.1]) := wr converter_iff (.int 99, .obj 2) (slW [] [("", [oops "ValueError"])]) (by decide +kernel)
/-- Any other exception is dropped too. -/
theorem converter_wrong2 : ¬ConverterL (fun a => tryX (callV a.2 [a.1]) ["Exception"] fun _ => return a.1) := wr converter_iff (.int 99, .obj 2) (slW [] [("", [oops "TypeError" ["Exception"]])]) (by decide +kernel)
/-- None for an unknown value -/
theorem converter_wrong3 : ¬ConverterL (fun a => tryX (callV a.2 [a.1]) ["ValueError"] fun _ => return .none) := wr converter_iff (.int 99, .obj 2) (slW [] [("", [oops "ValueError"])]) (by decide +kernel)

/-! ### socket.__init__ -/
def InitL (p : Plat × V × SockArgs → M V) : Prop := Obeys InitAt p
/-- SOCK_DGRAM as the default of type -/
theorem init_wrong1 : ¬InitL (fun a => initM (a.1, a.2.1, { a.2.2 with type := some (dflt a.2.2.type (cls "SOCK_DGRAM")) })) := wr init_iff (P0, me1, {}) (slW []) (by decide +kernel)
/-- -1 is replaced also when fileno is given. -/
theorem init_wrong2 : ¬InitL (fun a => do let c := a.2.2; startOf a.2.1 (← minus a.1 (dflt c.family (.int (-1))) (cls "AF_INET")) (← minus a.1 (dflt c.type (.int (-1))) (cls "SOCK_STREAM")) (← minus a.1 (dflt c.proto (.int (-1))) (.int 0)) (dflt c.fileno .none)) := wr init_iff (P0, me1, { fileno := some (.int 0) }) (slW []) (by decide +kernel)
/-- _closed is not set. -/
theorem init_wrong3 : ¬InitL (fun a => noSet "_closed" (initM a)) := wr init_iff (P0, me1, {}) (slW []) (by decide +kernel)
/-- _io_refs begins with 1. -/
theorem init_wrong4 : ¬InitL (fun a => setAs "_io_refs" (.int 1) (initM a)) := wr init_iff (P0, me1, {}) (slW []) (by decide +kernel)
/-- fileno is dropped. -/
theorem init_wrong5 : ¬InitL (fun a => initM (a.1, a.2.1, { a.2.2 with fileno := none })) := wr init_iff (P0, me1, { fileno := some (.int 5) }) (slW []) (by decide +kernel)
/-- Each family below 0 is replaced. -/
theorem init_wrong6 : ¬InitL (fun a => do let f := dflt a.2.2.family (.int (-1)); let f ← (do if (← neg a.1 f) = true then return cls "AF_INET" else return f : M V); initM (a.1, a.2.1, { a.2.2 with family := some f })) := wr init_iff (P0, me1, { family := some (.int (-2)) }) (slW []) (by decide +kernel)

/-! ### __enter__, a constant body: self itself, and nothing is looked at -/
def EnterL (p : V → M V) : Prop := Fi.ItselfL p
theorem enter_wrong1 : ¬EnterL (fun _ => return .none) := wr Fi.itself_iff me1 (slW []) (by decide +kernel)
theorem enter_wrong2 : ¬EnterL (fun o => do let _ ← readP o "_closed"; return o) := wr Fi.itself_iff me1 (slW []) (by decide +kernel)
/-- A closed socket is refused. -/
theorem enter_wrong3 : ¬EnterL (fun o => do if (← truthM (← readP o "_closed")) = true then raise openX else return o) := wr Fi.itself_iff me1 (slW [("_closed", yes)]) (by decide +kernel)

/-! ### __exit__ -/
def ExitL (p : V × List V → M V) : Prop := Obeys ExitAt p
/-- close() also for a closed one -/
theorem exit_wrong1 : ¬ExitL (fun a => do let _ ← readP a.1 "_closed"; let _ ← meth a.1 "close"; return .none) := wr exit_iff (me1, []) (slW [("_closed", yes)]) (by decide +kernel)
/-- The answer of close() -/
theorem exit_wrong2 : ¬ExitL (fun a => do if (← truthM (← readP a.1 "_closed")) = true then return .none else meth a.1 "close") := wr exit_iff (me1, []) (slW [("_closed", no)] [("close", [yes])]) (by decide +kernel)
/-- The exception is held back. -/
theorem exit_wrong3 : ¬ExitL (fun a => onAnswer (fun _ => .bool true) (exitM a)) := wr exit_iff (me1, [.obj 2, .obj 3, .obj 4]) (slW [("_closed", no)]) (by decide +kernel)
/-- close() is told the arguments. -/
theorem exit_wrong4 : ¬ExitL (fun a => giving "close" (fun _ => a.2) (exitM a)) := wr exit_iff (me1, [.none]) (slW [("_closed", no)]) (by decide +kernel)

/-! ### __getstate__ -/
def PickleL (p : V → M V) : Prop := Obeys PickleAt p
/-- None is given. -/
theorem pickle_wrong1 : ¬PickleL (fun _ => return .none) := wr pickle_iff me1 (slW [("__name__", txt "C")] [("repr", [txt "'C'"])]) (by decide +kernel)
/-- The name without quotes -/
theorem pickle_wrong2 : ¬PickleL (fun o => do let t ← strM (← readP (← readP o "__class__") "__name__"); raise (typeX (cs "cannot pickle " ++ (t ++ cs " object")))) := wr pickle_iff me1 (slW [("__name__", txt "C")] [("repr", [txt "'C'"])]) (by decide +kernel)
/-- The name of the class socket for each subclass -/
theorem pickle_wrong3 : ¬PickleL (fun _ => raise (typeX (cs "cannot pickle 'socket' object"))) := wr pickle_iff me1 (slW [("__name__", txt "C")] [("repr", [txt "'C'"])]) (by decide +kernel)
/-- None as self has no __class__. -/
theorem pickle_wrong4 : ¬PickleL (fun o => do let t ← reprM (← readP (← readP o "__class__") "__name__"); raise (typeX (cs "cannot pickle " ++ (t ++ cs " object")))) := wr pickle_iff .none (slW []) (by decide +kernel)

/-! ### dup -/
def DupL (p : V → M V) : Prop := Obeys DupAt p
/-- The timeout is not handed on. -/
theorem dup_wrong1 : ¬DupL (fun o => skip "settimeout" (dupM o)) := wr dup_iff me1 (slW [] [("__class__", [o 5])]) (by decide +kernel)
/-- fileno by its place -/
theorem dup_wrong2 : ¬DupL (fun o => altered (fun c => if c.kw = [] then c else { c with kw := [], args := c.args ++ c.kw.map (·.2) }) (dupM o)) := wr dup_iff me1 (slW [("__class__", o 4)] [("", [o 5])]) (by decide +kernel)
/-- The descriptor is not copied. -/
theorem dup_wrong3 : ¬DupL (fun o => skip "dup" (dupM o)) := wr dup_iff me1 (slW [] [("__class__", [o 5])]) (by decide +kernel)
/-- socket in the place of the class of self -/
theorem dup_wrong4 : ¬DupL (fun o => altered (fun c => if c.fn = cs "()" ∧ c.args.head? = some (.obj 4) then { c with args := cls "socket" :: c.args.drop 1 } else c) (dupM o)) := wr dup_iff me1 (slW [("__class__", o 4)] [("", [o 5])]) (by decide +kernel)

/-! ### accept -/
def AcceptL (p : V → M V) : Prop := Obeys AcceptAt p
/-- The new socket is not set to block. -/
theorem accept_wrong1 : ¬AcceptL (fun o => skip "setblocking" (acceptM o)) := wr accept_iff me1 (slW [] [("_accept", [tuple [.int 3, .obj 8]]), ("socket", [o 5]), ("getdefaulttimeout", [.ok .none]), ("gettimeout", [int 5])]) (by decide +kernel)
/-- setblocking(False) -/
theorem accept_wrong2 : ¬AcceptL (fun o => giving "setblocking" (fun _ => [.bool false]) (acceptM o)) := wr accept_iff me1 (slW [] [("_accept", [tuple [.int 3, .obj 8]]), ("socket", [o 5]), ("getdefaulttimeout", [.ok .none]), ("gettimeout", [int 5])]) (by decide +kernel)
/-- The default timeout is not asked. -/
theorem accept_wrong3 : ¬AcceptL (fun o => faked (isFn "getdefaulttimeout") (.ok .none) (acceptM o)) := wr accept_iff me1 (slW [] [("_accept", [tuple [.int 3, .obj 8]]), ("socket", [o 5]), ("getdefaulttimeout", [int 1]), ("gettimeout", [int 5])]) (by decide +kernel)
/-- setblocking(True) also for a socket without a timeout -/
theorem accept_wrong4 : ¬AcceptL (fun o => faked (fun c => decide (c.fn = cs "bool")) yes (faked (fun c => decide (target c = cs "gettimeout")) (.ok (.int 1)) (acceptM o))) := wr accept_iff me1 (slW [] [("_accept", [tuple [.int 3, .obj 8]]), ("socket", [o 5]), ("getdefaulttimeout", [.ok .none]), ("gettimeout", [.ok .none])]) (by decide +kernel)
/-- No address -/
theorem accept_wrong5 : ¬AcceptL (fun o => onAnswer (fun v => match v with | .cons n _ => n | v => v) (acceptM o)) := wr accept_iff me1 (slW [] [("_accept", [tuple [.int 3, .obj 8]]), ("socket", [o 5]), ("getdefaulttimeout", [.ok .none]), ("gettimeout", [.ok .none])]) (by decide +kernel)

/-! ### _sendfile_use_sendfile, with os.sendfile -/
def UseSendfileL (p : V × FileArgs → M V) : Prop := Obeys UseSendfileAt p
/-- None as the default of offset -/
theorem useSendfile_wrong1 : ¬UseSendfileL (fun a => useSendfile (a.1, { a.2 with offset := some (dflt a.2.offset .none) })) := wr useSendfile_iff (me1, { file := .obj 3 }) (slW []) (by decide +kernel)
/-- 0 as the default of count -/
theorem useSendfile_wrong2 : ¬UseSendfileL (fun a => useSendfile (a.1, { a.2 with count := some (dflt a.2.count (.int 0)) })) := wr useSendfile_iff (me1, { file := .obj 3 }) (slW []) (by decide +kernel)
/-- The descriptor is not bound. -/
theorem useSendfile_wrong3 : ¬UseSendfileL (fun a => reArg "partial" (fun l => l.take 1) (useSendfile a)) := wr useSendfile_iff (me1, { file := .obj 3 }) (slW []) (by decide +kernel)
/-- OSError as the class to give up with -/
theorem useSendfile_wrong4 : ¬UseSendfileL (fun a => giving "_sendfile_zerocopy" (fun l => l.set 1 (cls "OSError")) (useSendfile a)) := wr useSendfile_iff (me1, { file := .obj 3 }) (slW []) (by decide +kernel)
/-- count is dropped. -/
theorem useSendfile_wrong5 : ¬UseSendfileL (fun a => useSendfile (a.1, { a.2 with count := none })) := wr useSendfile_iff (me1, { file := .obj 3, count := some (.int 7) }) (slW []) (by decide +kernel)

/-! ### _sendfile_use_sendfile, without os.sendfile: a constant body -/
def NoSendfileL (p : V × FileArgs → M V) : Prop := Obeys NoSendfileAt p
theorem noSendfile_wrong1 : ¬NoSendfileL (fun _ => return .none) := wr noSendfile_iff (me1, { file := .obj 3 }) (slW []) (by decide +kernel)
theorem noSendfile_wrong2 : ¬NoSendfileL (fun _ => raise (builtinX "_GiveupOnSendfile" [] (cs "os.sendfile() not available"))) := wr noSendfile_iff (me1, { file := .obj 3 }) (slW []) (by decide +kernel)
theorem noSendfile_wrong3 : ¬NoSendfileL (fun _ => raise (builtinX "OSError" [] (cs "os.sendfile() not available on this platform"))) := wr noSendfile_iff (me1, { file := .obj 3 }) (slW []) (by decide +kernel)
theorem noSendfile_wrong4 : ¬NoSendfileL (fun a => do let _ ← meth a.1 "fileno"; noSendfile a) := wr noSendfile_iff (me1, { file := .obj 3 }) (slW []) (by decide +kernel)

/-! ### sendfile -/
def SendfileL (p : V × FileArgs → M V) : Prop := Obeys SendfileAt p
/-- No second way -/
theorem sendfile_wrong1 : ¬SendfileL (fun a => meth a.1 "_sendfile_use_sendfile" [a.2.file, dflt a.2.offset (.int 0), dflt a.2.count .none]) := wr sendfile_iff (me1, { file := .obj 3 }) (slW [] [("_sendfile_use_sendfile", [oops "_GiveupOnSendfile"]), ("_sendfile_use_send", [int 9])]) (by decide +kernel)
/-- The second way also after an OSError -/
theorem sendfile_wrong2 : ¬SendfileL (fun a => do let l := [a.2.file, dflt a.2.offset (.int 0), dflt a.2.count .none]; tryX (meth a.1 "_sendfile_use_sendfile" l) ["_GiveupOnSendfile", "OSError"] fun _ => meth a.1 "_sendfile_use_send" l) := wr sendfile_iff (me1, { file := .obj 3 }) (slW [] [("_sendfile_use_sendfile", [ose]), ("_sendfile_use_send", [int 9])]) (by decide +kernel)
/-- count is dropped on the second way. -/
theorem sendfile_wrong3 : ¬SendfileL (fun a => giving "_sendfile_use_send" (fun l => l.take 2) (sendfileM a)) := wr sendfile_iff (me1, { file := .obj 3 }) (slW [] [("_sendfile_use_sendfile", [oops "_GiveupOnSendfile"]), ("_sendfile_use_send", [int 9])]) (by decide +kernel)
/-- None as the default of offset -/
theorem sendfile_wrong4 : ¬SendfileL (fun a => sendfileM (a.1, { a.2 with offset := some (dflt a.2.offset .none) })) := wr sendfile_iff (me1, { file := .obj 3 }) (slW [] [("_sendfile_use_sendfile", [int 4]), ("_sendfile_use_send", [int 9])]) (by decide +kernel)

/-! ### _decref_socketios -/
def DecrefL (p : Plat × V → M V) : Prop := Obeys DecrefAt p
/-- 0 is counted down too. -/
theorem decref_wrong1 : ¬DecrefL (fun a => do let _ ← readP a.2 "_io_refs"; let _ ← setV a.2 "_io_refs" (← lessOne (← readP a.2 "_io_refs")); ifClosed a.2) := wr decref_iff (P0, me1) (slW [("_io_refs", int 0), ("_closed", no)]) (by decide +kernel)
/-- The count stays. -/
theorem decref_wrong2 : ¬DecrefL (fun a => noSet "_io_refs" (decref a)) := wr decref_iff (P0, me1) (slW [("_io_refs", int 2), ("_closed", no)]) (by decide +kernel)
/-- close() is not called. -/
theorem decref_wrong3 : ¬DecrefL (fun a => skip "close" (decref a)) := wr decref_iff (P0, me1) (slW [("_io_refs", int 1), ("_closed", yes)]) (by decide +kernel)
/-- close() also when the socket is not closed -/
theorem decref_wrong4 : ¬DecrefL (fun a => faked (isAttr "_closed") yes (decref a)) := wr decref_iff (P0, me1) (slW [("_io_refs", int 1), ("_closed", no)]) (by decide +kernel)
/-- An object is asked for its `-`: `self._io_refs = self._io_refs - 1`. -/
theorem decref_wrong5 : ¬DecrefL (fun a => altered (renamed "-=" fun c => { c with fn := cs "-" }) (decref a)) := wr decref_iff (P0, me1) (slW [("_io_refs", o 9), ("_closed", no)] [(">", [yes])]) (by decide +kernel)

/-! ### _real_close -/
def RealCloseL (p : V × Option V → M V) : Prop := Obeys RealCloseAt p
/-- self.close() -/
theorem realClose_wrong1 : ¬RealCloseL (fun a => do let _ ← meth a.1 "close" []; return .none) := wr realClose_iff (me1, none) (slW []) (by decide +kernel)
/-- Another default -/
theorem realClose_wrong2 : ¬RealCloseL (fun a => realClose (a.1, some (dflt a.2 (cls "socket")))) := wr realClose_iff (me1, none) (slW []) (by decide +kernel)
/-- The answer of the call -/
theorem realClose_wrong3 : ¬RealCloseL (fun a => meth (dflt a.2 (cls "_socket.socket")) "close" [a.1]) := wr realClose_iff (me1, none) (slW [] [("close", [int 1])]) (by decide +kernel)
/-- _ss is not used. -/
theorem realClose_wrong4 : ¬RealCloseL (fun a => realClose (a.1, none)) := wr realClose_iff (me1, some (.obj 5)) (slW []) (by decide +kernel)

/-! ### close -/
def CloseL (p : Plat × V → M V) : Prop := Obeys CloseAt p
/-- `_io_refs < 0` -/
theorem close_wrong1 : ¬CloseL (fun a => do let _ ← setV a.2 "_closed" (.bool true); if (← neg a.1 (← readP a.2 "_io_refs")) = true then do let _ ← meth a.2 "_real_close"; return .none else return .none) := wr close_iff (P0, me1) (slW [("_io_refs", int 0)]) (by decide +kernel)
/-- _closed is not set. -/
theorem close_wrong2 : ¬CloseL (fun a => noSet "_closed" (closeM a)) := wr close_iff (P0, me1) (slW [("_io_refs", int 0)]) (by decide +kernel)
/-- The descriptor is closed while files are open. -/
theorem close_wrong3 : ¬CloseL (fun a => do let _ ← setV a.2 "_closed" (.bool true); let _ ← readP a.2 "_io_refs"; let _ ← meth a.2 "_real_close"; return .none) := wr close_iff (P0, me1) (slW [("_io_refs", int 1)]) (by decide +kernel)
/-- The answer of _real_close() -/
theorem close_wrong4 : ¬CloseL (fun a => do let _ ← setV a.2 "_closed" (.bool true); if (← noneLeft a.1 (← readP a.2 "_io_refs")) = true then meth a.2 "_real_close" else return .none) := wr close_iff (P0, me1) (slW [("_io_refs", int 0)] [("_real_close", [int 1])]) (by decide +kernel)

/-! ### detach -/
def DetachL (p : V → M V) : Prop := Obeys DetachAt p
/-- _closed is not set. -/
theorem detach_wrong1 : ¬DetachL (fun o => noSet "_closed" (detachM o)) := wr detach_iff me1 (slW []) (by decide +kernel)
/-- No descriptor is given. -/
theorem detach_wrong2 : ¬DetachL (fun o => give0 (detachM o)) := wr detach_iff me1 (slW [] [("super().detach", [int 4])]) (by decide +kernel)
/-- _closed is set behind the call, so not when it raises. -/
theorem detach_wrong3 : ¬DetachL (fun o => do let v ← call "super().detach" []; let _ ← setV o "_closed" (.bool true); return v) := wr detach_iff me1 (slW [] [("super().detach", [ose])]) (by decide +kernel)

def FamilyL (p : V → M V) : Prop := Obeys (EnumAt "family" "AddressFamily") p
/-- The bare int -/
theorem family_wrong1 : ¬FamilyL (fun _ => call "super().family" []) := wr enum_iff me1 (slW [] [("super().family", [int 2]), ("_intenum_converter", [o 5])]) (by decide +kernel)
/-- The other enum -/
theorem family_wrong2 : ¬FamilyL (enumOf "family" "SocketKind") := wr enum_iff me1 (slW []) (by decide +kernel)
/-- The other number -/
theorem family_wrong3 : ¬FamilyL (enumOf "type" "AddressFamily") := wr enum_iff me1 (slW []) (by decide +kernel)

def TypeL (p : V → M V) : Prop := Obeys (EnumAt "type" "SocketKind") p
/-- The bare int -/
theorem type_wrong1 : ¬TypeL (fun _ => call "super().type" []) := wr enum_iff me1 (slW [] [("super().type", [int 2]), ("_intenum_converter", [o 5])]) (by decide +kernel)
/-- The other enum -/
theorem type_wrong2 : ¬TypeL (enumOf "type" "AddressFamily") := wr enum_iff me1 (slW []) (by decide +kernel)
/-- The other number -/
theorem type_wrong3 : ¬TypeL (enumOf "family" "SocketKind") := wr enum_iff me1 (slW []) (by decide +kernel)

/-! ### get_inheritable, set_inheritable -/
def GetInhL (p : V → M V) : Prop := Obeys GetInhAt p
theorem getInh_wrong1 : ¬GetInhL (fun o => give0 (getInh o)) := wr getInh_iff me1 (slW [] [("os.get_inheritable", [yes])]) (by decide +kernel)
theorem getInh_wrong2 : ¬GetInhL (fun o => call "os.get_inheritable" [o]) := wr getInh_iff me1 (slW []) (by decide +kernel)
theorem getInh_wrong3 : ¬GetInhL (fun _ => return .bool false) := wr getInh_iff me1 (slW [] [("os.get_inheritable", [yes])]) (by decide +kernel)

/-! ### set_inheritable -/
def SetInhL (p : V × V → M V) : Prop := Obeys SetInhAt p
theorem setInh_wrong1 : ¬SetInhL (fun a => setInh (a.1, .bool true)) := wr setInh_iff (me1, .bool false) (slW []) (by decide +kernel)
theorem setInh_wrong2 : ¬SetInhL (fun a => do call "os.set_inheritable" [← meth a.1 "fileno", a.2]) := wr setInh_iff (me1, .bool false) (slW [] [("os.set_inheritable", [int 1])]) (by decide +kernel)
theorem setInh_wrong3 : ¬SetInhL (fun a => do let n ← meth a.1 "fileno"; let _ ← call "os.set_inheritable" [a.2, n]; return .none) := wr setInh_iff (me1, .bool false) (slW []) (by decide +kernel)

/-! ### fromfd, send_fds, fromshare -/
def FromfdL (p : (V × V × V) × Option V → M V) : Prop := Obeys FromfdAt p
/-- The descriptor is not copied. -/
theorem fromfd_wrong1 : ¬FromfdL (fun a => call "socket" [a.1.2.1, a.1.2.2, dflt a.2 (.int 0), a.1.1]) := wr fromfd_iff ((.int 3, .int 2, .int 1), none) (slW [] [("dup", [int 9])]) (by decide +kernel)
/-- -1 as the default of proto -/
theorem fromfd_wrong2 : ¬FromfdL (fun a => fromfdM (a.1, some (dflt a.2 (.int (-1))))) := wr fromfd_iff ((.int 3, .int 2, .int 1), none) (slW []) (by decide +kernel)
/-- proto is dropped. -/
theorem fromfd_wrong3 : ¬FromfdL (fun a => fromfdM (a.1, none)) := wr fromfd_iff ((.int 3, .int 2, .int 1), some (.int 6)) (slW []) (by decide +kernel)
/-- The old descriptor goes to the socket. -/
theorem fromfd_wrong4 : ¬FromfdL (fun a => reArg "socket" (fun l => l.take 3 ++ [a.1.1]) (fromfdM a)) := wr fromfd_iff ((.int 3, .int 2, .int 1), none) (slW [] [("dup", [int 9])]) (by decide +kernel)

/-! ### send_fds -/
def SendFdsL (p : (V × V × V) × Option V × Option V → M V) : Prop := Obeys SendFdsAt p
/-- flags and address are handed on, which the documentation promises (gh-127840). -/
theorem sendFds_wrong1 : ¬SendFdsL (fun a => giving "sendmsg" (fun l => l ++ [dflt a.2.1 (.int 0), dflt a.2.2 .none]) (sendFds a)) := wr sendFds_iff ((.obj 1, .obj 2, .obj 3), some (.int 4), some (.obj 5)) (slW [] [("import", [o 6])]) (by decide +kernel)
/-- An array of bytes -/
theorem sendFds_wrong2 : ¬SendFdsL (fun a => giving "array" (fun l => l.set 0 (st "b")) (sendFds a)) := wr sendFds_iff ((.obj 1, .obj 2, .obj 3), some (.int 4), some (.obj 5)) (slW [] [("import", [o 6])]) (by decide +kernel)
/-- The descriptors without an array -/
theorem sendFds_wrong3 : ¬SendFdsL (fun a => do let _ ← call "import" [st "array"]; let f ← readP a.1.1 "sendmsg"; let l ← newM 0 (V.list [V.list [cls "SOL_SOCKET", cls "SCM_RIGHTS", a.1.2.2]]); callV f [a.1.2.1, l]) := wr sendFds_iff ((.obj 1, .obj 2, .obj 3), some (.int 4), some (.obj 5)) (slW [] [("import", [o 6])]) (by decide +kernel)
/-- The number of bytes is not given. -/
theorem sendFds_wrong4 : ¬SendFdsL (fun a => give0 (sendFds a)) := wr sendFds_iff ((.obj 1, .obj 2, .obj 3), some (.int 4), some (.obj 5)) (slW [] [("import", [o 6]), ("sendmsg", [int 7])]) (by decide +kernel)

/-! ### fromshare -/
def FromshareL (p : V → M V) : Prop := Obeys FromshareAt p
theorem fromshare_wrong1 : ¬FromshareL (fun i => call "socket" [.int (-1), .int (-1), .int (-1), i]) := wr fromshare_iff (.obj 2) (slW []) (by decide +kernel)
theorem fromshare_wrong2 : ¬FromshareL (fun i => call "socket" [.int 0, .int 0, .int 0] (kws [("fileno", i)])) := wr fromshare_iff (.obj 2) (slW []) (by decide +kernel)
theorem fromshare_wrong3 : ¬FromshareL (fun i => call "socket" [i]) := wr fromshare_iff (.obj 2) (slW []) (by decide +kernel)

/-! ### getaddrinfo -/
def InfoL (p : InfoArgs → M V) : Prop := Obeys InfoAt p
/-- The numbers as they are -/
theorem info_wrong1 : ¬InfoL (fun a => call "_socket.getaddrinfo" [a.host, a.port, dflt a.family (.int 0), dflt a.type (.int 0), dflt a.proto (.int 0), dflt a.flags (.int 0)]) := wr info_iff { host := st "h", port := .int 1 } (slW [] [("_socket.getaddrinfo", [.ok (listV [V.list [.int 2, .int 1, .int 6, st "n", .obj 8]])]), ("_intenum_converter", [o 5, o 6])]) (by decide +kernel)
/-- SOCK_STREAM as the default of type -/
theorem info_wrong2 : ¬InfoL (fun a => infoM { a with type := some (dflt a.type (cls "SOCK_STREAM")) }) := wr info_iff { host := st "h", port := .int 1 } (slW [] [("_socket.getaddrinfo", [.ok (listV [V.list [.int 2, .int 1, .int 6, st "n", .obj 8]])]), ("_intenum_converter", [o 5, o 6])]) (by decide +kernel)
/-- The kind of the socket as an address family -/
theorem info_wrong3 : ¬InfoL (fun a => reArg "_intenum_converter" (fun l => l.set 1 (cls "AddressFamily")) (infoM a)) := wr info_iff { host := st "h", port := .int 1 } (slW [] [("_socket.getaddrinfo", [.ok (listV [V.list [.int 2, .int 1, .int 6, st "n", .obj 8]])]), ("_intenum_converter", [o 5, o 6])]) (by decide +kernel)
/-- flags is dropped. -/
theorem info_wrong4 : ¬InfoL (fun a => infoM { a with flags := none }) := wr info_iff { host := st "h", port := .int 1, flags := some (.int 4) } (slW [] [("_socket.getaddrinfo", [.ok (listV [V.list [.int 2, .int 1, .int 6, st "n", .obj 8]])]), ("_intenum_converter", [o 5, o 6])]) (by decide +kernel)
/-- An entry with four members passes. -/
theorem info_wrong5 : ¬InfoL (fun a => tryX (infoM a) ["ValueError"] fun _ => return .none) := wr info_iff { host := st "h", port := .int 1 } (slW [] [("_socket.getaddrinfo", [.ok (listV [V.list [.int 2, .int 1, .int 6, st "n"]])]), ("_intenum_converter", [o 5, o 6])]) (by decide +kernel)
/-- The answer has no canonical name. -/
theorem info_wrong6 : ¬InfoL (fun a => onAnswer (fun v => match v with | .dict (.cons a (.cons b (.cons (.cons (.cons f (.cons t (.cons p (.cons _ r)))) l) .nil))) => .dict (.cons a (.cons b (.cons (.cons (.cons f (.cons t (.cons p (.cons (st "") r)))) l) .nil))) | v => v) (infoM a)) := wr info_iff { host := st "h", port := .int 1 } (slW [] [("_socket.getaddrinfo", [.ok (listV [V.list [.int 2, .int 1, .int 6, st "n", .obj 8]])]), ("_intenum_converter", [o 5, o 6])]) (by decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk
