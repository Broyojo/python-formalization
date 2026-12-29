import PyLean.TextLibs.Os.Environ
import PyLean.TextLibs.Os.ExecWrong

/-! Wrong functions that the laws of _Environ, getenv and getenvb refute -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Os

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

def envNs : List String := ["self._data", "self.encodekey", "self.decodekey", "self.encodevalue", "self.decodevalue"]
def eS : S := have_ [("self._data", .obj 1), ("self.encodekey", .obj 2), ("self.decodekey", .obj 3), ("self.encodevalue", .obj 4), ("self.decodevalue", .obj 5), ("os.environ", .obj 6), ("os.environb", .obj 7)]
theorem envInit_wrong {p : V → V → V → V → V → M V} (d : look envNs (p (.obj 11) (.obj 12) (.obj 13) (.obj 14) (.obj 15) (tell []) eS) ≠ look envNs (envInit (.obj 11) (.obj 12) (.obj 13) (.obj 14) (.obj 15) (tell []) eS)) : ¬EnvInitLaw p := fun L => by
  obtain ⟨s', e, l, h1, h2, h3, h4, h5, _⟩ := L (.obj 11) (.obj 12) (.obj 13) (.obj 14) (.obj 15) (tell []) eS
  apply d; rw [e]; unfold look; simp only [envNs, List.map_cons, List.map_nil, l, h1, h2, h3, h4, h5]; rfl
/-- Encoding and decoding are the wrong way round. -/
theorem envInit_wrong1 : ¬EnvInitLaw (fun d a b c e => envInit d b a e c) := envInit_wrong (by decide +kernel)
/-- The functions for keys serve for values too. -/
theorem envInit_wrong2 : ¬EnvInitLaw (fun d a b _ _ => envInit d a b a b) := envInit_wrong (by decide +kernel)
/-- The table is not kept. -/
theorem envInit_wrong3 : ¬EnvInitLaw (fun _ a b c d => envInit (.dict .nil) a b c d) := envInit_wrong (by decide +kernel)
theorem envGet_wrong {p} (w) (d : look envNs (p (st "K") w eS) ≠ look envNs (envGet (st "K") w eS)) : ¬EnvGetLaw p := fun L => off envNs (envGet_iff.1 (L _ w eS)) d
/-- The KeyError is the one of the table, with the encoded key. -/
theorem envGet_wrong1 : ¬EnvGetLaw (fun k => do let d ← ea "self._data"; let k ← through "self.encodekey" k; let v ← call "getitem" [d, k]; through "self.decodevalue" v) := envGet_wrong (tell [o 8, .error (builtinX "KeyError" ["LookupError"] (cs "enc"))]) (by decide +kernel)
/-- The value is given as it is kept. -/
theorem envGet_wrong2 : ¬EnvGetLaw (fun k => tryX (do let d ← ea "self._data"; let k ← through "self.encodekey" k; call "getitem" [d, k]) ["KeyError"] fun _ => raise (keyError k)) := envGet_wrong (tell [o 8, o 9, tx "v"]) (by decide +kernel)
/-- The key is not encoded. -/
theorem envGet_wrong3 : ¬EnvGetLaw (fun k => do let d ← ea "self._data"; let v ← call "getitem" [d, k]; through "self.decodevalue" v) := envGet_wrong (tell [o 8, o 9, tx "v"]) (by decide +kernel)
/-- A key that is not there gives None. -/
theorem envGet_wrong4 : ¬EnvGetLaw (fun k => tryX (envGet k) ["KeyError"] fun _ => return .none) := envGet_wrong (tell [o 8, .error (builtinX "KeyError" ["LookupError"] (cs "enc"))]) (by decide +kernel)
theorem envSet_wrong {p} (w) (d : look envNs (p (st "K") (st "v") w eS) ≠ look envNs (envSet (st "K") (st "v") w eS)) : ¬EnvSetLaw p := fun L => off envNs (envSet_iff.1 (L _ _ w eS)) d
/-- The table is changed before the environment of the process, so that it stays changed when putenv refuses the name. -/
theorem envSet_wrong1 : ¬EnvSetLaw (fun k v => do let k ← through "self.encodekey" k; let v ← through "self.encodevalue" v; let d ← ea "self._data"; let _ ← call "setitem" [d, k, v]; let _ ← call "putenv" [k, v]; return .none) := envSet_wrong (tell [o 8, o 9]) (by decide +kernel)
/-- The value is not encoded. -/
theorem envSet_wrong2 : ¬EnvSetLaw (fun k v => do let k ← through "self.encodekey" k; let _ ← call "putenv" [k, v]; let d ← ea "self._data"; let _ ← call "setitem" [d, k, v]; return .none) := envSet_wrong (tell [o 8, o 9]) (by decide +kernel)
/-- The environment of the process stays as it was. -/
theorem envSet_wrong3 : ¬EnvSetLaw (fun k v => do let k ← through "self.encodekey" k; let v ← through "self.encodevalue" v; let d ← ea "self._data"; let _ ← call "setitem" [d, k, v]; return .none) := envSet_wrong (tell [o 8, o 9]) (by decide +kernel)
/-- The value is encoded with the function for keys. -/
theorem envSet_wrong4 : ¬EnvSetLaw (fun k v => do let k ← through "self.encodekey" k; let v ← through "self.encodekey" v; let _ ← call "putenv" [k, v]; let d ← ea "self._data"; let _ ← call "setitem" [d, k, v]; return .none) := envSet_wrong (tell [o 8, o 9]) (by decide +kernel)
theorem envDel_wrong {p} (w) (d : look envNs (p (st "K") w eS) ≠ look envNs (envDel (st "K") w eS)) : ¬EnvDelLaw p := fun L => off envNs (envDel_iff.1 (L _ w eS)) d
/-- The KeyError is the one of the table, with the encoded key. -/
theorem envDel_wrong1 : ¬EnvDelLaw (fun k => do let k ← through "self.encodekey" k; let _ ← call "unsetenv" [k]; let d ← ea "self._data"; let _ ← call "delitem" [d, k]; return .none) := envDel_wrong (tell [o 8, ok, .error (builtinX "KeyError" ["LookupError"] (cs "enc"))]) (by decide +kernel)
/-- unsetenv comes only after the table, and not for a key that is not there. -/
theorem envDel_wrong2 : ¬EnvDelLaw (fun k => do let e ← through "self.encodekey" k; let d ← ea "self._data"; let _ ← tryX (call "delitem" [d, e]) ["KeyError"] (fun _ => raise (keyError k)); let _ ← call "unsetenv" [e]; return .none) := envDel_wrong (tell [o 8, .error (builtinX "KeyError" ["LookupError"] (cs "enc"))]) (by decide +kernel)
/-- unsetenv gets the key as it is. -/
theorem envDel_wrong3 : ¬EnvDelLaw (fun k => altered (renamed "unsetenv" fun c => { c with args := [k] }) (envDel k)) := envDel_wrong (tell [o 8]) (by decide +kernel)
theorem envIter_wrong {p} (w) (d : look envNs (p w eS) ≠ look envNs (envIter w eS)) : ¬EnvIterLaw p := fun L => off envNs (envIter_iff.1 (L w eS)) d
/-- The keys come as they are kept. -/
theorem envIter_wrong1 : ¬EnvIterLaw (do let d ← ea "self._data"; let l ← listM (← call "list" [d]); eachP (fun k => call "yield" [k]) l) := envIter_wrong (tell [vl [.obj 8, .obj 9], tx "a", ok, tx "b"]) (by decide +kernel)
/-- All keys are decoded before the first one is given. -/
theorem envIter_wrong2 : ¬EnvIterLaw (do let d ← ea "self._data"; let l ← listM (← call "list" [d]); let l ← l.mapM (through "self.decodekey"); eachP (fun k => call "yield" [k]) l) := envIter_wrong (tell [vl [.obj 8, .obj 9], tx "a", ok, tx "b"]) (by decide +kernel)
/-- The last key is left out. -/
theorem envIter_wrong3 : ¬EnvIterLaw (do let d ← ea "self._data"; let l ← listM (← call "list" [d]); eachP (fun k => do let v ← through "self.decodekey" k; call "yield" [v]) l.dropLast) := envIter_wrong (tell [vl [.obj 8, .obj 9], tx "a", ok, tx "b"]) (by decide +kernel)
def SI : A := .error (builtinX "StopIteration" [] [])
/-- An iterator class with the same steps, where a StopIteration goes on and ends the loop of the one who asks -/
theorem envIter_wrong4 : ¬EnvIterLaw envKeys := envIter_wrong (tell [vl [.obj 8, .obj 9], SI]) (by decide +kernel)
/-- One that is thrown in at the first key goes on too. -/
theorem envIter_wrong5 : ¬EnvIterLaw envKeys := envIter_wrong (tell [vl [.obj 8, .obj 9], tx "a", SI]) (by decide +kernel)
theorem envLen_wrong {p} (w) (d : look envNs (p w eS) ≠ look envNs (envLen  w eS)) : ¬EnvLenLaw p := fun L => off envNs (envLen_iff.1 (L w eS)) d
/-- It is always 0. -/
theorem envLen_wrong1 : ¬EnvLenLaw (return .int 0) := envLen_wrong (tell [.ok (.int 3)]) (by decide +kernel)
/-- An empty table for one that cannot be asked -/
theorem envLen_wrong2 : ¬EnvLenLaw (tryX envLen ["Exception"] fun _ => return .int 0) := envLen_wrong (tell [.error (builtinX "KeyError" ["LookupError"] (cs "enc"))]) (by decide +kernel)
/-- One more -/
theorem envLen_wrong3 : ¬EnvLenLaw (do match ← envLen with | .int i => return .int (i + 1) | v => return v) := envLen_wrong (tell [.ok (.int 3)]) (by decide +kernel)
theorem envRepr_wrong {p} (w) (d : look envNs (p w eS) ≠ look envNs (envRepr  w eS)) : ¬EnvReprLaw p := fun L => off envNs (envRepr_iff.1 (L w eS)) d
/-- It is written as a dict. -/
theorem envRepr_wrong1 : ¬EnvReprLaw (do match ← envRepr with | .str t => return .str ((t.drop 8).dropLast) | v => return v) := envRepr_wrong (tell [vl [V.list [.obj 8, .obj 9], V.list [.obj 8, .obj 9]], tx "k", tx "v", tx "l", tx "w"]) (by decide +kernel)
/-- The values are decoded with the function for keys. -/
theorem envRepr_wrong2 : ¬EnvReprLaw (fun w s => envRepr w { s with attrs := fun n => if n = cs "self.decodevalue" then s.attrs (cs "self.decodekey") else s.attrs n }) := envRepr_wrong (tell [vl [V.list [.obj 8, .obj 9], V.list [.obj 8, .obj 9]], tx "k", tx "v", tx "l", tx "w"]) (by decide +kernel)
/-- Only the first item is shown. -/
theorem envRepr_wrong3 : ¬EnvReprLaw (fun w s => envRepr { w with run := fun c s => if c.fn = cs "items" then (.ok (V.list [V.list [.obj 8, .obj 9]]), s.attrs) else w.run c s } s) := envRepr_wrong (tell [vl [V.list [.obj 8, .obj 9], V.list [.obj 8, .obj 9]], tx "k", tx "v", tx "l", tx "w"]) (by decide +kernel)
/-- A plain loop over the items: a StopIteration of decodekey goes on. -/
theorem envRepr_wrong4 : ¬EnvReprLaw (do let d ← ea "self._data"; let l ← listM (← call "items" [d]); reprItems l []) := envRepr_wrong (tell [vl [V.list [.obj 8, .obj 9]], SI]) (by decide +kernel)
/-- The items are asked for inside of the generator too, so that their StopIteration is a RuntimeError. -/
theorem envRepr_wrong5 : ¬EnvReprLaw (inGenerator envRepr) := envRepr_wrong (tell [SI]) (by decide +kernel)
theorem envCopy_wrong {p} (w) (d : look envNs (p w eS) ≠ look envNs (envCopy w eS)) : ¬EnvCopyLaw p := fun L => off envNs (L w eS) d
/-- It is the same object. -/
theorem envCopy_wrong1 : ¬EnvCopyLaw (return me) := envCopy_wrong (tell [o 8]) (by decide +kernel)
/-- It is a dict of the encoded names. -/
theorem envCopy_wrong2 : ¬EnvCopyLaw (do let d ← ea "self._data"; call "dict" [d]) := envCopy_wrong (tell [o 8]) (by decide +kernel)
/-- An error gives an empty dict. -/
theorem envCopy_wrong3 : ¬EnvCopyLaw (tryX envCopy ["Exception"] fun _ => return .dict .nil) := envCopy_wrong (tell [.error (builtinX "KeyError" ["LookupError"] (cs "enc"))]) (by decide +kernel)
theorem envSetdefault_wrong {p} (w) (d : look envNs (p (st "K") (st "v") w eS) ≠ look envNs (envSetdefault (st "K") (st "v") w eS)) : ¬EnvSetdefaultLaw p := fun L => off envNs (envSetdefault_iff.1 (L _ _ w eS)) d
/-- The value that was given is the result. -/
theorem envSetdefault_wrong1 : ¬EnvSetdefaultLaw (fun k v => do let _ ← envSetdefault k v; return v) := envSetdefault_wrong (tell [no, ok, tx "u"]) (by decide +kernel)
/-- What is there is replaced. -/
theorem envSetdefault_wrong2 : ¬EnvSetdefaultLaw (fun k v => do let _ ← call "in" [k, me]; let _ ← call "self.__setitem__" [k, v]; call "self.__getitem__" [k]) := envSetdefault_wrong (tell [yes, tx "u"]) (by decide +kernel)
/-- The value is given, but not kept. -/
theorem envSetdefault_wrong3 : ¬EnvSetdefaultLaw (fun k v => do if (← call "in" [k, me]).truth = true then call "self.__getitem__" [k] else return v) := envSetdefault_wrong (tell [no, ok, tx "u"]) (by decide +kernel)
theorem envIor_wrong {p} (w) (d : look envNs (p (.obj 8) w eS) ≠ look envNs (envIor (.obj 8) w eS)) : ¬EnvIorLaw p := fun L => off envNs (envIor_iff.1 (L _ w eS)) d
/-- The result is None, and the name is lost. -/
theorem envIor_wrong1 : ¬EnvIorLaw (fun x => do let _ ← envIor x; return .none) := envIor_wrong (tell [ok]) (by decide +kernel)
/-- The result is a new dict. -/
theorem envIor_wrong2 : ¬EnvIorLaw (fun x => do let n ← call "dict" [me]; let _ ← call "update" [n, x]; return n) := envIor_wrong (tell [o 9]) (by decide +kernel)
/-- What cannot be put in is left out. -/
theorem envIor_wrong3 : ¬EnvIorLaw (fun x => tryX (envIor x) ["TypeError"] fun _ => return me) := envIor_wrong (tell [TE]) (by decide +kernel)
theorem envOr_wrong {p} (w) (d : look envNs (p (.obj 8) w eS) ≠ look envNs (envOr (.obj 8) w eS)) : ¬EnvOrLaw p := fun L => off envNs (merged_iff.1 (L _ w eS)) d
/-- The values of the environment win. -/
theorem envOr_wrong1 : ¬EnvOrLaw (fun x => merged x x me) := envOr_wrong (tell [yes, o 9]) (by decide +kernel)
/-- What is no mapping is used too. -/
theorem envOr_wrong2 : ¬EnvOrLaw (fun x => do let _ ← call "isinstance" [x, .meth (cs "Mapping")]; let n ← call "dict" [me]; let _ ← call "update" [n, x]; return n) := envOr_wrong (tell [no, o 9]) (by decide +kernel)
/-- The result is that of update. -/
theorem envOr_wrong3 : ¬EnvOrLaw (fun x => do if (← call "isinstance" [x, .meth (cs "Mapping")]).truth = true then call "update" [← call "dict" [me], x] else return .meth (cs "NotImplemented")) := envOr_wrong (tell [yes, o 9]) (by decide +kernel)
/-- What is no mapping is a TypeError at once. -/
theorem envOr_wrong4 : ¬EnvOrLaw (fun x => do match ← envOr x with | .meth _ => raise (typeX []) | v => return v) := envOr_wrong (tell [no]) (by decide +kernel)
theorem envRor_wrong {p} (w) (d : look envNs (p (.obj 8) w eS) ≠ look envNs (envRor (.obj 8) w eS)) : ¬EnvRorLaw p := fun L => off envNs (merged_iff.1 (L _ w eS)) d
/-- The other one wins. -/
theorem envRor_wrong1 : ¬EnvRorLaw (fun x => merged x me x) := envRor_wrong (tell [yes, o 9]) (by decide +kernel)
/-- What is no mapping is used too. -/
theorem envRor_wrong2 : ¬EnvRorLaw (fun x => do let _ ← call "isinstance" [x, .meth (cs "Mapping")]; let n ← call "dict" [x]; let _ ← call "update" [n, me]; return n) := envRor_wrong (tell [no, o 9]) (by decide +kernel)
/-- The result is that of update. -/
theorem envRor_wrong3 : ¬EnvRorLaw (fun x => do if (← call "isinstance" [x, .meth (cs "Mapping")]).truth = true then call "update" [← call "dict" [x], me] else return .meth (cs "NotImplemented")) := envRor_wrong (tell [yes, o 9]) (by decide +kernel)
/-- What is no mapping is a TypeError at once. -/
theorem envRor_wrong4 : ¬EnvRorLaw (fun x => do match ← envRor x with | .meth _ => raise (typeX []) | v => return v) := envRor_wrong (tell [no]) (by decide +kernel)
theorem envClear_wrong {p} (w) (d : look envNs (p w eS) ≠ look envNs (envClear  w eS)) : ¬EnvClearLaw p := fun L => off envNs (envClear_iff.1 (L w eS)) d
/-- The environment of the process stays as it was. -/
theorem envClear_wrong1 : ¬EnvClearLaw (do let d ← ea "self._data"; let _ ← call "clear" [d]; return .none) := envClear_wrong (tell [ok]) (by decide +kernel)
/-- The table stays as it was. -/
theorem envClear_wrong2 : ¬EnvClearLaw (do let _ ← call "_clearenv"; return .none) := envClear_wrong (tell [ok]) (by decide +kernel)
/-- The table is emptied also when the environment of the process cannot be. -/
theorem envClear_wrong3 : ¬EnvClearLaw (do let _ ← tryX (call "_clearenv") ["OSError"] (fun _ => return .none); let d ← ea "self._data"; let _ ← call "clear" [d]; return .none) := envClear_wrong (tell [osE]) (by decide +kernel)
theorem getenv_wrong {p} (w) (d : look envNs (p (st "K") none w eS) ≠ look envNs (getenvA (st "K") none w eS)) : ¬GetenvLaw p := fun L => off envNs (getenv_iff.1 (L _ none _ (arg_iff.2 rfl) w eS)) d
/-- The default is an empty text. -/
theorem getenv_wrong1 : ¬GetenvLaw (fun k d => getenvA k (some (dflt d (st "")))) := getenv_wrong (tell [o 8]) (by decide +kernel)
/-- The other table is asked. -/
theorem getenv_wrong2 : ¬GetenvLaw (fun k d => do let e ← nameM "environb"; call "get" [e, k, dflt d .none]) := getenv_wrong (tell [o 8]) (by decide +kernel)
/-- What is not there is a KeyError. -/
theorem getenv_wrong3 : ¬GetenvLaw (fun k _ => do let e ← nameM "environ"; call "getitem" [e, k]) := getenv_wrong (tell [o 8]) (by decide +kernel)
theorem getenvb_wrong {p} (w) (d : look envNs (p (st "K") none w eS) ≠ look envNs (getenvbA (st "K") none w eS)) : ¬GetenvbLaw p := fun L => off envNs (getenvb_iff.1 (L _ none _ (arg_iff.2 rfl) w eS)) d
/-- The default is an empty text. -/
theorem getenvb_wrong1 : ¬GetenvbLaw (fun k d => getenvbA k (some (dflt d (st "")))) := getenvb_wrong (tell [o 8]) (by decide +kernel)
/-- The other table is asked. -/
theorem getenvb_wrong2 : ¬GetenvbLaw (fun k d => do let e ← nameM "environ"; call "get" [e, k, dflt d .none]) := getenvb_wrong (tell [o 8]) (by decide +kernel)
/-- What is not there is a KeyError. -/
theorem getenvb_wrong3 : ¬GetenvbLaw (fun k _ => do let e ← nameM "environb"; call "getitem" [e, k]) := getenvb_wrong (tell [o 8]) (by decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
