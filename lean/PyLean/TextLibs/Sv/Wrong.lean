import PyLean.TextLibs.Ft.DataWrong
import PyLean.TextLibs.Sv.Shelf

/-! The laws of Sv/Shelf.lean (Lib/shelve.py) for any function, and wrong functions that they refute -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sv

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Po

/-! ### The laws, where None is an argument that is left out -/
/-- closed(*args): one error for all arguments and states; nothing is called and nothing changes. -/
def ClosedLaw (p : List V → M V) : Prop := ∀ a w s, p a w s = (.error (builtinX "ValueError" [] (cs "invalid operation on closed shelf")), s)
def ClosedReprLaw (p : M V) : Prop := ∀ w s, p w s = (.ok (st "<Closed Dictionary>"), s)
/-- Shelf(dict, protocol=None, writeback=False, keyencoding='utf-8', *, serializer=None, deserializer=None), and the same of BsdDbShelf -/
def InitLaw (p : V → O → O → O → O → O → M V) : Prop := ∀ d a b c e f a' b' c' e' f', Arg a V.none a' → Arg b (.bool false) b' → Arg c (st "utf-8") c' → Arg e V.none e' → Arg f V.none f' → ∀ w s, ShelfInitAt d a' b' c' e' f' w s (p d a b c e f w s)
def initA (d : V) (a b c e f : O) : M V := shelfInit d (dflt a .none) (dflt b (.bool false)) (dflt c (st "utf-8")) (dflt e .none) (dflt f .none)
/-- get(key, default=None) -/
def GetLaw (p : V → O → M V) : Prop := ∀ k d d', Arg d V.none d' → ∀ w s, ShelfGetAt k d' w s (p k d w s)
def getA (k : V) (d : O) : M V := shelfGet k (dflt d .none)
def ExitLaw (p : V → V → V → M V) : Prop := ∀ a b c, L0 (ShelfExitAt a b c) (p a b c)
/-- DbfilenameShelf(filename, flag='c', protocol=None, writeback=False, *, serializer=None, deserializer=None) -/
def FileInitLaw (p : V → O → O → O → O → O → M V) : Prop := ∀ n a b c e f a' b' c' e' f', Arg a (st "c") a' → Arg b V.none b' → Arg c (.bool false) c' → Arg e V.none e' → Arg f V.none f' → ∀ w s, FileInitAt n a' b' c' e' f' w s (p n a b c e f w s)
def fileInitA (n : V) (a b c e f : O) : M V := fileInit n (dflt a (st "c")) (dflt b .none) (dflt c (.bool false)) (dflt e .none) (dflt f .none)
/-- open, with the same arguments -/
def OpenLaw (p : V → O → O → O → O → O → M V) : Prop := ∀ n a b c e f a' b' c' e' f', Arg a (st "c") a' → Arg b V.none b' → Arg c (.bool false) c' → Arg e V.none e' → Arg f V.none f' → ∀ w s, OpenShelfAt n a' b' c' e' f' w s (p n a b c e f w s)
def openA (n : V) (a b c e f : O) : M V := openShelf n (dflt a (st "c")) (dflt b .none) (dflt c (.bool false)) (dflt e .none) (dflt f .none)
def ReadHere : Prop := ClosedLaw closed ∧ ClosedReprLaw closedRepr ∧ InitLaw initA ∧ Each0 ShelfIterAt shelfIter ∧ L0 ShelfLenAt shelfLen ∧ L1 InDict inDict ∧ GetLaw getA ∧ L1 GetItemAt getItem
theorem readHere : ReadHere := ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ _ _ _ _ _ _ _ a b c d e _ _ => by rw [arg_iff.1 a, arg_iff.1 b, arg_iff.1 c, arg_iff.1 d, arg_iff.1 e]; exact shelfInit_iff.2 rfl, ⟨fun _ _ _ => shelfIter_iff.2 rfl, shelfIter_settled⟩,
  fun _ _ => shelfLen_iff.2 rfl, fun _ _ _ => inDict_iff.2 rfl, fun _ _ _ a _ _ => by rw [arg_iff.1 a]; exact shelfGet_iff.2 rfl, fun _ _ _ => getItem_iff.2 rfl⟩
def WriteHere : Prop := L2 SetItemAt setItem ∧ L1 DelItemAt delItem ∧ EnterLaw shelfEnter ∧ ExitLaw shelfExit ∧ L0 ShelfCloseAt shelfClose ∧ L0 ShelfDelAt shelfDel ∧ L0 ShelfSyncAt shelfSync ∧ L0 ReorganizeAt reorganize
theorem writeHere : WriteHere := ⟨fun _ _ _ _ => setItem_iff.2 rfl, fun _ _ _ => delItem_iff.2 rfl, fun _ _ => rfl, fun _ _ _ _ _ => shelfExit_iff.2 rfl, fun _ _ => shelfClose_iff.2 rfl, fun _ _ => shelfDel_iff.2 rfl, fun _ _ => shelfSync_iff.2 rfl, fun _ _ => reorganize_iff.2 rfl⟩
def KindsHere : Prop := InitLaw initA ∧ L1 (fun k => RecordAt "set_location" [k]) (fun k => record "set_location" [k]) ∧ L0 (RecordAt "next" []) (record "next" []) ∧ L0 (RecordAt "previous" []) (record "previous" []) ∧ L0 (RecordAt "first" []) (record "first" []) ∧
  L0 (RecordAt "last" []) (record "last" []) ∧ FileInitLaw fileInitA ∧ L0 ShelfClearAt shelfClear ∧ OpenLaw openA
theorem kindsHere : KindsHere := ⟨readHere.2.2.1, fun _ _ _ => record_iff.2 rfl, fun _ _ => record_iff.2 rfl, fun _ _ => record_iff.2 rfl, fun _ _ => record_iff.2 rfl, fun _ _ => record_iff.2 rfl,
  fun _ _ _ _ _ _ _ _ _ _ _ a b c d e _ _ => by rw [arg_iff.1 a, arg_iff.1 b, arg_iff.1 c, arg_iff.1 d, arg_iff.1 e]; exact fileInit_iff.2 rfl, fun _ _ => shelfClear_iff.2 rfl, fun _ _ _ _ _ _ _ _ _ _ _ a b c d e _ _ => by rw [arg_iff.1 a, arg_iff.1 b, arg_iff.1 c, arg_iff.1 d, arg_iff.1 e]; exact rfl⟩

def attrsV : List String := ["self.dict", "self._protocol", "self.writeback", "self.cache", "the dict self.cache", "self.keyencoding", "self.serializer", "self.deserializer"]
def onS (wb : Bool) (c : List (V × V)) (l : List (String × V) := []) : S := have_ (l ++ [("self.dict", .obj 1), ("self._protocol", .int 5), ("self.writeback", .bool wb), ("self.cache", dictV c), ("the dict self.cache", .int 0), ("self.keyencoding", st "utf-8"), ("self.serializer", .obj 2), ("self.deserializer", .obj 3)])
def keyX : A := .error (builtinX "KeyError" ["LookupError"] (cs "m"))
def attX : A := .error (builtinX "AttributeError" [] (cs "m"))
/-! ### The closed dict -/
/-- Nothing is raised. -/
theorem cld_wrong1 : ¬ClosedLaw (fun _ => return .none) := fun L => absurd (L [] (tell []) e0) (by intro h; cases h)
/-- The error is a ShelveError. -/
theorem cld_wrong2 : ¬ClosedLaw (fun _ => raise (builtinX "ShelveError" [] (cs "invalid operation on closed shelf"))) := fun L => absurd (L [] (tell []) e0) (by intro h; injection h with h; injection h with h; revert h; decide +kernel)
/-- The text says closed file. -/
theorem cld_wrong3 : ¬ClosedLaw (fun _ => raise (builtinX "ValueError" [] (cs "I/O operation on closed file"))) := fun L => absurd (L [] (tell []) e0) (by intro h; injection h with h; injection h with h; revert h; decide +kernel)
/-- A key is told as missing. -/
theorem cld_wrong4 : ¬ClosedLaw (fun a => if a = [] then closed a else raise (builtinX "KeyError" ["LookupError"])) := fun L => absurd (L [.none] (tell []) e0) (by intro h; injection h with h; injection h with h; revert h; decide +kernel)
theorem clr_wrong {p : M V} (d : (p (tell []) e0).1.toOption ≠ some (st "<Closed Dictionary>")) : ¬ClosedReprLaw p := fun L => d (by rw [L]; rfl)
/-- repr raises as all else. -/
theorem clr_wrong1 : ¬ClosedReprLaw (closed []) := clr_wrong (by decide +kernel)
/-- It is the repr of an empty dict. -/
theorem clr_wrong2 : ¬ClosedReprLaw (return st "{}") := clr_wrong (by decide +kernel)
/-- The text is in small letters. -/
theorem clr_wrong3 : ¬ClosedReprLaw (return st "<closed dictionary>") := clr_wrong (by decide +kernel)

/-! ### __init__ -/
theorem shi_wrong {p : V → O → O → O → O → O → M V} (a b c e f) (n : look attrsV (p (.obj 1) a b c e f (tell []) e0) ≠ look attrsV (initA (.obj 1) a b c e f (tell []) e0)) : ¬InitLaw p := fun L =>
  off attrsV (shelfInit_iff.1 (L (.obj 1) a b c e f _ _ _ _ _ (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) _ _)) n
/-- The protocol is 4 when it is left out. -/
theorem shi_wrong1 : ¬InitLaw (fun d a b c e f => initA d (some (dflt a (.int 4))) b c e f) := shi_wrong none none none none none (by decide +kernel)
/-- None as the protocol stays None. -/
theorem shi_wrong2 : ¬InitLaw (fun d a b c e f => do let r ← initA d a b c e f; set "self._protocol" (dflt a .none); return r) := shi_wrong none none none none none (by decide +kernel)
/-- writeback is True when it is left out. -/
theorem shi_wrong3 : ¬InitLaw (fun d a b c e f => initA d a (some (dflt b (.bool true))) c e f) := shi_wrong none none none none none (by decide +kernel)
/-- One of the two functions is enough. -/
theorem shi_wrong4 : ¬InitLaw (fun d a b c e f => tryX (initA d a b c e f) ["ShelveError"] fun _ => return .none) := shi_wrong none none none (some (.obj 2)) none (by decide +kernel)
/-- The two functions change places. -/
theorem shi_wrong5 : ¬InitLaw (fun d a b c e f => initA d a b c f e) := shi_wrong none none none (some (.obj 2)) (some (.obj 3)) (by decide +kernel)
/-- The encoding of the keys is dropped. -/
theorem shi_wrong6 : ¬InitLaw (fun d a b _ e f => initA d a b none e f) := shi_wrong none none (some (st "ascii")) none none (by decide +kernel)

/-! ### Reading -/
def bk (t : String) : V := bytesV (cs t)
theorem sit_wrong {p : Nat → M V} (l) (d : look attrsV (p 3 (tell l) (onS false [])) ≠ look attrsV (shelfIter 3 (tell l) (onS false []))) : ¬Each0 ShelfIterAt p := fun L => no0 (At := ShelfIterAt 3) shelfIter_iff attrsV _ _ d (L.1 3)
/-- The keys are given as bytes. -/
theorem sit_wrong1 : ¬Each0 ShelfIterAt (fun n => inGen (do let ks ← call "keys" [← sa "dict"]; forA ks (fun k _ => do let _ ← call "yield" [k]; return .none) n .none)) := sit_wrong [.ok (V.list [bk "a"])] (by decide +kernel)
/-- A key that cannot be decoded is left out. -/
theorem sit_wrong2 : ¬Each0 ShelfIterAt (fun n => tryX (shelfIter n) ["UnicodeDecodeError"] fun _ => return .none) := sit_wrong [.ok (V.list [bytesV [255]])] (by decide +kernel)
/-- Only the first key is given. -/
theorem sit_wrong3 : ¬Each0 ShelfIterAt (fun n => inGen (do let ks ← call "keys" [← sa "dict"]; forA (V.list (((seqOf ks).getD []).take 1)) (fun k _ => do let _ ← call "yield" [← decodeK k]; return .none) n .none)) := sit_wrong [.ok (V.list [bk "a", bk "b"])] (by decide +kernel)
/-- A StopIteration that is thrown into it comes out as it is. -/
theorem sit_wrong4 : ¬Each0 ShelfIterAt (fun n => tryX (shelfIter n) ["RuntimeError"] fun _ => raise (builtinX "StopIteration" [])) := sit_wrong [.ok (V.list [bk "a"]), .error (builtinX "StopIteration" [])] (by decide +kernel)
theorem sln_wrong {p : M V} (l) (d : look attrsV (p (tell l) (onS false [(st "a", .none)])) ≠ look attrsV (shelfLen (tell l) (onS false [(st "a", .none)]))) : ¬L0 ShelfLenAt p := no0 shelfLen_iff attrsV _ _ d
/-- The cache is counted. -/
theorem sln_wrong1 : ¬L0 ShelfLenAt (do let _ ← shelfLen; return .int 1) := sln_wrong [.ok (.int 5)] (by decide +kernel)
/-- An error of len is 0. -/
theorem sln_wrong2 : ¬L0 ShelfLenAt (tryX shelfLen ["ValueError"] fun _ => return .int 0) := sln_wrong [boom] (by decide +kernel)
/-- The keys are asked. -/
theorem sln_wrong3 : ¬L0 ShelfLenAt (do call "len" [← call "keys" [← sa "dict"]]) := sln_wrong [] (by decide +kernel)
theorem sin_wrong {p : V → M V} (k l) (d : look attrsV (p k (tell l) (onS true [(st "a", .none)])) ≠ look attrsV (inDict k (tell l) (onS true [(st "a", .none)]))) : ¬L1 InDict p := no1 inDict_iff k attrsV _ _ d
/-- The key is not encoded. -/
theorem sin_wrong1 : ¬L1 InDict (fun k => do call "in" [k, ← sa "dict"]) := sin_wrong (st "a") [] (by decide +kernel)
/-- The encoding is always latin-1. -/
theorem sin_wrong2 : ¬L1 InDict (seen "self.keyencoding" (st "latin-1") ∘ inDict) := sin_wrong (st "é") [] (by decide +kernel)
/-- A key of a wrong type is not there. -/
theorem sin_wrong3 : ¬L1 InDict (fun k => tryX (inDict k) ["AttributeError"] fun _ => return .bool false) := sin_wrong (.int 5) [] (by decide +kernel)
theorem sge_wrong {p : V → O → M V} (o l) (d : look attrsV (p (st "a") o (tell l) (onS false [])) ≠ look attrsV (getA (st "a") o (tell l) (onS false []))) : ¬GetLaw p := fun L => off attrsV (shelfGet_iff.1 (L _ o _ (arg_iff.2 rfl) _ _)) d
/-- The default is dropped. -/
theorem sge_wrong1 : ¬GetLaw (fun k _ => getA k none) := sge_wrong (some (.int 5)) [no_] (by decide +kernel)
/-- A missing key is an error. -/
theorem sge_wrong2 : ¬GetLaw (fun k _ => call "self.__getitem__" [k]) := sge_wrong none [no_] (by decide +kernel)
/-- A KeyError of the look-up gives the default. -/
theorem sge_wrong3 : ¬GetLaw (fun k d => tryX (getA k d) ["KeyError"] fun _ => return dflt d .none) := sge_wrong none [yes_, keyX] (by decide +kernel)
/-- The default is '' when it is left out. -/
theorem sge_wrong4 : ¬GetLaw (fun k d => getA k (some (dflt d (st "")))) := sge_wrong none [no_] (by decide +kernel)
theorem sgi_wrong {p : V → M V} (k l s) (d : look attrsV (p k (tell l) s) ≠ look attrsV (getItem k (tell l) s)) : ¬L1 GetItemAt p := no1 getItem_iff k attrsV _ _ d
/-- The cache is not looked at. -/
theorem sgi_wrong1 : ¬L1 GetItemAt fetch := sgi_wrong (st "a") [] (onS false [(st "a", .obj 7)]) (by decide +kernel)
/-- What is fetched goes to the cache also without writeback. -/
theorem sgi_wrong2 : ¬L1 GetItemAt (fun k => do let v ← getItem k; let _ ← putIn "self.cache" "Shelf" k v; return v) := sgi_wrong (st "a") [ob 5, ob 6] (onS false []) (by decide +kernel)
/-- What is fetched never goes to the cache. -/
theorem sgi_wrong3 : ¬L1 GetItemAt (fun k => seen "self.writeback" (.bool false) (getItem k)) := sgi_wrong (st "a") [ob 5, ob 6] (onS true []) (by decide +kernel)
/-- The bytes are given and not the value. -/
theorem sgi_wrong4 : ¬L1 GetItemAt (fun k => do call "[]" [← sa "dict", ← encodeK k]) := sgi_wrong (st "a") [ob 5, ob 6] (onS false []) (by decide +kernel)
/-- Each error of the hash is a miss. -/
theorem sgi_wrong5 : ¬L1 GetItemAt (fun k => tryX (getItem k) ["TypeError"] fun _ => fetch k) := sgi_wrong (V.list [st "a"]) [] (onS false []) (by decide +kernel)

/-! ### Writing -/
theorem sse_wrong {p : V → V → M V} (l b) (d : look attrsV (p (st "a") (.obj 7) (tell l) (onS b [])) ≠ look attrsV (setItem (st "a") (.obj 7) (tell l) (onS b []))) : ¬L2 SetItemAt p := no2 setItem_iff _ _ attrsV _ _ d
/-- The cache is not filled. -/
theorem sse_wrong1 : ¬L2 SetItemAt (fun k v => seen "self.writeback" (.bool false) (setItem k v)) := sse_wrong [ob 5] true (by decide +kernel)
/-- The cache is always filled. -/
theorem sse_wrong2 : ¬L2 SetItemAt (fun k v => do let _ ← setItem k v; quiet (putIn "self.cache" "Shelf" k v)) := sse_wrong [ob 5] false (by decide +kernel)
/-- The protocol is dropped. -/
theorem sse_wrong3 : ¬L2 SetItemAt (fun k v => relog "call" (fun c => { c with args := c.args.take 2 }) (setItem k v)) := sse_wrong [ob 5] false (by decide +kernel)
/-- With writeback nothing is written yet. -/
theorem sse_wrong4 : ¬L2 SetItemAt (fun k v => do ifV (← sa "writeback") (putIn "self.cache" "Shelf" k v) (setItem k v)) := sse_wrong [ob 5] true (by decide +kernel)
/-- An error of the serializer takes the key out of the cache. -/
theorem sse_wrong5 : ¬L2 SetItemAt (fun k v => tryX (setItem k v) ["ValueError"] fun e => do let _ ← delIn k; raise e) := sse_wrong [boom] true (by decide +kernel)
theorem sde_wrong {p : V → M V} (l c) (d : look attrsV (p (st "a") (tell l) (onS true c)) ≠ look attrsV (delItem (st "a") (tell l) (onS true c))) : ¬L1 DelItemAt p := no1 delItem_iff _ attrsV _ _ d
/-- The key stays in the cache. -/
theorem sde_wrong1 : ¬L1 DelItemAt (fun k => quiet (do call "del []" [← sa "dict", ← encodeK k])) := sde_wrong [] [(st "a", .none)] (by decide +kernel)
/-- A key that self.dict has not is no error. -/
theorem sde_wrong2 : ¬L1 DelItemAt (fun k => tryX (delItem k) ["KeyError"] fun _ => return .none) := sde_wrong [keyX] [] (by decide +kernel)
/-- A key that the cache has not is an error. -/
theorem sde_wrong3 : ¬L1 DelItemAt (fun k => do let g ← getIn "self.cache" "Shelf" k; let _ ← delItem k; if g = none then raise (builtinX "KeyError" ["LookupError"]) else return .none) := sde_wrong [] [] (by decide +kernel)
/-- The cache is emptied. -/
theorem sde_wrong4 : ¬L1 DelItemAt (fun k => do let r ← delItem k; set "self.cache" (dictV []); return r) := sde_wrong [] [(st "a", .none), (st "b", .none)] (by decide +kernel)
theorem sex_wrong {p : V → V → V → M V} (a l) (d : look attrsV (p a a a (tell l) (onS false [])) ≠ look attrsV (shelfExit a a a (tell l) (onS false []))) : ¬ExitLaw p := fun L => off attrsV (shelfExit_iff.1 (L a a a _ _)) d
/-- What close gives is the result, which can hide an exception. -/
theorem sex_wrong1 : ¬ExitLaw (fun _ _ _ => call "self.close") := sex_wrong .none [yes_] (by decide +kernel)
/-- After an exception nothing is closed. -/
theorem sex_wrong2 : ¬ExitLaw (fun a b c => if a = .none then shelfExit a b c else return .none) := sex_wrong (.int 1) [] (by decide +kernel)
/-- An error of close is passed over. -/
theorem sex_wrong3 : ¬ExitLaw (fun a b c => tryX (shelfExit a b c) ["ValueError"] fun _ => return .none) := sex_wrong .none [boom] (by decide +kernel)
theorem scl_wrong {p : M V} (l s) (d : look attrsV (p (tell l) s) ≠ look attrsV (shelfClose (tell l) s)) : ¬L0 ShelfCloseAt p := no0 shelfClose_iff attrsV _ _ d
/-- An error of sync leaves self.dict as it is. -/
theorem scl_wrong1 : ¬L0 ShelfCloseAt (do let d ← sa "dict"; tryX shelfClose ["ValueError"] fun e => do set "self.dict" d; raise e) := scl_wrong [boom, ob 9] (onS false []) (by decide +kernel)
/-- An error of sync is passed over. -/
theorem scl_wrong2 : ¬L0 ShelfCloseAt (tryX shelfClose ["ValueError"] fun _ => return .none) := scl_wrong [boom, ob 9] (onS false []) (by decide +kernel)
/-- An object without close is an error. -/
theorem scl_wrong3 : ¬L0 ShelfCloseAt (do if (← sa "dict") = .none then return .none else thenClosed (do let _ ← call "self.sync"; quiet (call "close" [← sa "dict"]))) := scl_wrong [okN, attX, ob 9] (onS false []) (by decide +kernel)
/-- self.dict becomes None. -/
theorem scl_wrong4 : ¬L0 ShelfCloseAt (do let r ← shelfClose; set "self.dict" .none; return r) := scl_wrong [okN, okN, ob 9] (onS false []) (by decide +kernel)
/-- A closed dict that cannot be made is an error. -/
theorem scl_wrong5 : ¬L0 ShelfCloseAt (do let r ← shelfClose; if (← sa "dict") = .none then raise (valueX "x") else return r) := scl_wrong [okN, okN, boom] (onS false []) (by decide +kernel)
/-- With None for self.dict sync is called. -/
theorem scl_wrong6 : ¬L0 ShelfCloseAt (thenClosed (quiet (call "self.sync"))) := scl_wrong [] (onS false [] [("self.dict", .none)]) (by decide +kernel)
theorem sdl_wrong {p : M V} (l s) (d : look attrsV (p (tell l) s) ≠ look attrsV (shelfDel (tell l) s)) : ¬L0 ShelfDelAt p := no0 shelfDel_iff attrsV _ _ d
/-- close is always called. -/
theorem sdl_wrong1 : ¬L0 ShelfDelAt (quiet (call "self.close")) := sdl_wrong [] e0 (by decide +kernel)
/-- close is only called when writeback is true. -/
theorem sdl_wrong2 : ¬L0 ShelfDelAt (do ifV (← sa "writeback") shelfDel (return .none)) := sdl_wrong [] (onS false []) (by decide +kernel)
/-- An error of close is passed over. -/
theorem sdl_wrong3 : ¬L0 ShelfDelAt (tryX shelfDel ["ValueError"] fun _ => return .none) := sdl_wrong [boom] (onS false []) (by decide +kernel)
theorem ssy_wrong {p : M V} (l c) (d : look attrsV (p (tell l) (onS true c)) ≠ look attrsV (shelfSync (tell l) (onS true c))) : ¬L0 ShelfSyncAt p := no0 shelfSync_iff attrsV _ _ d
def two : List (V × V) := [(st "a", .obj 7), (st "b", .obj 8)]
/-- writeback is set again after an exception too. -/
theorem ssy_wrong1 : ¬L0 ShelfSyncAt (tryX shelfSync ["ValueError"] fun e => do set "self.writeback" (.bool true); raise e) := ssy_wrong [boom] two (by decide +kernel)
/-- The cache is emptied in place, and is no new dict. -/
theorem ssy_wrong2 : ¬L0 ShelfSyncAt (do let r ← shelfSync; set "the dict self.cache" (.int 0); return r) := ssy_wrong [] two (by decide +kernel)
/-- The cache is kept. -/
theorem ssy_wrong3 : ¬L0 ShelfSyncAt (do let c ← sa "cache"; let r ← shelfSync; set "self.cache" c; return r) := ssy_wrong [] two (by decide +kernel)
/-- writeback stays False. -/
theorem ssy_wrong4 : ¬L0 ShelfSyncAt (do let r ← shelfSync; set "self.writeback" (.bool false); return r) := ssy_wrong [] two (by decide +kernel)
/-- An object without sync is asked all the same. -/
theorem ssy_wrong5 : ¬L0 ShelfSyncAt (do let _ ← shelfSync; quiet (call "sync" [← sa "dict"])) := ssy_wrong [no_] [] (by decide +kernel)
/-- Only the first pair is written. -/
theorem ssy_wrong6 : ¬L0 ShelfSyncAt (fun w s => match shelfSync w s with | (r, t) => (r, { t with log := t.log.filter fun c => c.args.head? != some (st "b") })) := ssy_wrong [] two (by decide +kernel)
theorem sre_wrong {p : M V} (l) (d : look attrsV (p (tell l) (onS false [])) ≠ look attrsV (reorganize (tell l) (onS false []))) : ¬L0 ReorganizeAt p := no0 reorganize_iff attrsV _ _ d
/-- sync is left out. -/
theorem sre_wrong1 : ¬L0 ReorganizeAt (ifHas "reorganize") := sre_wrong [] (by decide +kernel)
/-- An object without reorganize is an error. -/
theorem sre_wrong2 : ¬L0 ReorganizeAt (do let _ ← call "self.sync"; quiet (call "reorganize" [← sa "dict"])) := sre_wrong [okN, no_] (by decide +kernel)
/-- What reorganize gives is the result. -/
theorem sre_wrong3 : ¬L0 ReorganizeAt (do let _ ← reorganize; return .int 1) := sre_wrong [okN, yes_, .ok (.int 1)] (by decide +kernel)

/-! ### The two other classes, and open -/
/-- With the place f of a method and its arguments -/
theorem rec_wrong {f a} {p : M V} (l) (d : look attrsV (p (tell l) (onS false [])) ≠ look attrsV (record f a (tell l) (onS false []))) : ¬L0 (RecordAt f a) p := no0 record_iff attrsV _ _ d
def recT : List A := [.ok (Dt.tupleV [bk "k", bk "v"]), ob 6]
/-- The key stays bytes. -/
def rawKey (f : String) (a : List V) : M V := do let r ← record f a; match tupleOf r with | some [_, v] => return Dt.tupleV [bk "k", v] | _ => return r
/-- The value stays bytes. -/
def rawValue (f : String) (a : List V) : M V := do let d ← sa "dict"; let p ← unpack2 (← call f (d :: a)); return Dt.tupleV [← decodeK p.1, p.2]
/-- At the end there is None. -/
def noneAt (f : String) (a : List V) : M V := tryX (record f a) ["KeyError"] fun _ => return .none
theorem loc_wrong {p : V → M V} (h : ¬L0 (RecordAt "set_location" [st "k"]) (p (st "k"))) : ¬L1 (fun k => RecordAt "set_location" [k]) p := fun L => h (L _)
theorem loc_wrong1 : ¬L1 (fun k => RecordAt "set_location" [k]) (fun k => rawKey "set_location" [k]) := loc_wrong (rec_wrong recT (by decide +kernel))
theorem loc_wrong2 : ¬L1 (fun k => RecordAt "set_location" [k]) (fun k => rawValue "set_location" [k]) := loc_wrong (rec_wrong recT (by decide +kernel))
theorem loc_wrong3 : ¬L1 (fun k => RecordAt "set_location" [k]) (fun k => noneAt "set_location" [k]) := loc_wrong (rec_wrong [keyX] (by decide +kernel))
/-- The key is encoded before. -/
theorem loc_wrong4 : ¬L1 (fun k => RecordAt "set_location" [k]) (fun k => do record "set_location" [← encodeK k]) := loc_wrong (rec_wrong recT (by decide +kernel))
theorem nex_wrong1 : ¬L0 (RecordAt "next" []) (rawKey "next" []) := rec_wrong recT (by decide +kernel)
theorem nex_wrong2 : ¬L0 (RecordAt "next" []) (rawValue "next" []) := rec_wrong recT (by decide +kernel)
theorem nex_wrong3 : ¬L0 (RecordAt "next" []) (noneAt "next" []) := rec_wrong [keyX] (by decide +kernel)
theorem nex_wrong4 : ¬L0 (RecordAt "next" []) (record "previous" []) := rec_wrong recT (by decide +kernel)
theorem pre_wrong1 : ¬L0 (RecordAt "previous" []) (rawKey "previous" []) := rec_wrong recT (by decide +kernel)
theorem pre_wrong2 : ¬L0 (RecordAt "previous" []) (rawValue "previous" []) := rec_wrong recT (by decide +kernel)
theorem pre_wrong3 : ¬L0 (RecordAt "previous" []) (noneAt "previous" []) := rec_wrong [keyX] (by decide +kernel)
theorem pre_wrong4 : ¬L0 (RecordAt "previous" []) (record "next" []) := rec_wrong recT (by decide +kernel)
theorem fir_wrong1 : ¬L0 (RecordAt "first" []) (rawKey "first" []) := rec_wrong recT (by decide +kernel)
theorem fir_wrong2 : ¬L0 (RecordAt "first" []) (rawValue "first" []) := rec_wrong recT (by decide +kernel)
theorem fir_wrong3 : ¬L0 (RecordAt "first" []) (noneAt "first" []) := rec_wrong [keyX] (by decide +kernel)
theorem fir_wrong4 : ¬L0 (RecordAt "first" []) (record "last" []) := rec_wrong recT (by decide +kernel)
theorem las_wrong1 : ¬L0 (RecordAt "last" []) (rawKey "last" []) := rec_wrong recT (by decide +kernel)
theorem las_wrong2 : ¬L0 (RecordAt "last" []) (rawValue "last" []) := rec_wrong recT (by decide +kernel)
theorem las_wrong3 : ¬L0 (RecordAt "last" []) (noneAt "last" []) := rec_wrong [keyX] (by decide +kernel)
theorem las_wrong4 : ¬L0 (RecordAt "last" []) (record "first" []) := rec_wrong recT (by decide +kernel)
theorem sfi_wrong {p : V → O → O → O → O → O → M V} (a b c e f l) (n : look attrsV (p (st "f") a b c e f (tell l) e0) ≠ look attrsV (fileInitA (st "f") a b c e f (tell l) e0)) : ¬FileInitLaw p := fun L =>
  off attrsV (fileInit_iff.1 (L (st "f") a b c e f _ _ _ _ _ (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) _ _)) n
/-- The flag is r when it is left out. -/
theorem sfi_wrong1 : ¬FileInitLaw (fun n a b c e f => fileInitA n (some (dflt a (st "r"))) b c e f) := sfi_wrong none none none none none [ob 1] (by decide +kernel)
/-- writeback is dropped. -/
theorem sfi_wrong2 : ¬FileInitLaw (fun n a b _ e f => fileInitA n a b none e f) := sfi_wrong none none (some (.bool true)) none none [ob 1] (by decide +kernel)
/-- The two functions are looked at before the file is opened. -/
theorem sfi_wrong3 : ¬FileInitLaw (fun n a b c e f => if (dflt e .none = .none) ≠ (dflt f .none = .none) then raise notTogether else fileInitA n a b c e f) := sfi_wrong none none none hO none [ob 1] (by decide +kernel)
/-- An error of dbm.open is passed over. -/
theorem sfi_wrong4 : ¬FileInitLaw (fun n a b c e f => tryX (fileInitA n a b c e f) ["OSError"] fun _ => return .none) := sfi_wrong none none none none none [.error osX] (by decide +kernel)
theorem sca_wrong {p : M V} (l) (d : look attrsV (p (tell l) (onS true two)) ≠ look attrsV (shelfClear (tell l) (onS true two))) : ¬L0 ShelfClearAt p := no0 shelfClear_iff attrsV _ _ d
/-- The cache stays. -/
theorem sca_wrong1 : ¬L0 ShelfClearAt (do quiet (call "clear" [← sa "dict"])) := sca_wrong [] (by decide +kernel)
/-- The cache is a new dict. -/
theorem sca_wrong2 : ¬L0 ShelfClearAt (do let r ← shelfClear; set "the dict self.cache" (cls "a new dict"); return r) := sca_wrong [] (by decide +kernel)
/-- self.dict is not emptied. -/
theorem sca_wrong3 : ¬L0 ShelfClearAt (without "clear" shelfClear) := sca_wrong [] (by decide +kernel)
/-- After an error of self.dict the cache is there again. -/
theorem sca_wrong4 : ¬L0 ShelfClearAt (tryX shelfClear ["ValueError"] fun e => do set "self.cache" (dictV two); raise e) := sca_wrong [boom] (by decide +kernel)
theorem sop_wrong {p : V → O → O → O → O → O → M V} (a b c e f l) (n : look attrsV (p (st "f") a b c e f (tell l) e0) ≠ look attrsV (openA (st "f") a b c e f (tell l) e0)) : ¬OpenLaw p := fun L =>
  off attrsV (show p (st "f") a b c e f (tell l) e0 = openA (st "f") a b c e f (tell l) e0 from L (st "f") a b c e f _ _ _ _ _ (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) _ _) n
/-- The flag is r when it is left out. -/
theorem sop_wrong1 : ¬OpenLaw (fun n a b c e f => openA n (some (dflt a (st "r"))) b c e f) := sop_wrong none none none none none [] (by decide +kernel)
/-- protocol and writeback change places. -/
theorem sop_wrong2 : ¬OpenLaw (fun n a b c e f => openA n a c b e f) := sop_wrong none (some (.int 4)) none none none [] (by decide +kernel)
/-- The two functions are dropped. -/
theorem sop_wrong3 : ¬OpenLaw (fun n a b c _ _ => openA n a b c none none) := sop_wrong none none none hO hO [] (by decide +kernel)
/-- An error of the file is None. -/
theorem sop_wrong4 : ¬OpenLaw (fun n a b c e f => tryX (openA n a b c e f) ["OSError"] fun _ => return .none) := sop_wrong none none none none none [.error osX] (by decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sv
