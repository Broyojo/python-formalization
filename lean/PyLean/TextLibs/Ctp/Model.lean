import PyLean.TextLibs.Cpr.Model
import PyLean.TextLibs.Aio.ReplMain

/-! Lib/ctypes/__init__.py, CPython 3.15.2: the mirrors with their laws. The line numbers are those of this file. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

def ctpFall : V := cls "_pointer_type_cache_fallback"
def ctpFuncs : V := cls "_c_functype_cache"
def ctpOs : V := cls "_os"
def ctpSys : V := cls "_sys"
/-- isinstance(v, bytes) -/
def ctpIsBytes (v : V) : Bool := decide (kindName v = cs "bytes")
/-! ### Buffers -/
/-- `buftype = t * z`, `buf = buftype()`, and `buf.value = i` when v (:56-59, :62-64, :368-371, :374-376) -/
def ctpFill (t i z : V) (v : Bool) : L V := do let k ← fn "*" [t, z] []; let b ← app k [] []; if v = true then do let _ ← sets b "value" i; return b else return b
def CtpFill (t i z : V) (v : Bool) (w : World) (s : S) (y : R V) : Prop := On (w.ask "*" [t, z] s []) y fun k s => Called k [] [] w s y fun b s => (v = true → Put b "value" i w s y fun s => y = (.ok (b), s)) ∧ (¬v = true → y = (.ok (b), s))
theorem ctpFill_iff {t i z v w s y} : CtpFill t i z v w s y ↔ Gives (ctpFill t i z v) w s y := by
  unfold CtpFill ctpFill; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_if (step_iff (fun _ h => put_iff h) fun _ _ => gives_pure) (gives_pure)
/-- create_string_buffer(init, size=None) (:47-65) -/
def ctpBytes (a : V × Option V) : L V := do let z := dflt a.2 .none; if ctpIsBytes a.1 = true then do let n ← lift (lenZ a.1); let z := if z = .none then V.int (n + 1) else z; let _ ← fn "_sys.audit" [st "ctypes.create_string_buffer", a.1, z] []; ctpFill (cls "c_char") a.1 z true >>= fun b => return b else do if (numOf a.1).isSome = true then do let _ ← fn "_sys.audit" [st "ctypes.create_string_buffer", .none, a.1] []; ctpFill (cls "c_char") a.1 a.1 false >>= fun b => return b else do let t ← lift (strA a.1); fail (typeX t)
def CtpBytes (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ z, Arg a.2 .none z → (ctpIsBytes a.1 = true → LenZ a.1 w s y fun n s => (let z := if z = .none then V.int (n + 1) else z; On (w.ask "_sys.audit" [st "ctypes.create_string_buffer", a.1, z] s []) y fun _ s => Behind (CtpFill (cls "c_char") a.1 z true w s) y fun b s => y = (.ok (b), s))) ∧ (¬(ctpIsBytes a.1 = true) → ((numOf a.1).isSome = true → On (w.ask "_sys.audit" [st "ctypes.create_string_buffer", .none, a.1] s []) y fun _ s => Behind (CtpFill (cls "c_char") a.1 a.1 false w s) y fun b s => y = (.ok (b), s)) ∧ (¬((numOf a.1).isSome = true) → StrA a.1 w s y fun t s => y = (.error (typeX t), s)))
theorem ctpBytes_iff {a w s y} : CtpBytes a w s y ↔ Gives (ctpBytes a) w s y := by
  unfold CtpBytes ctpBytes; exact (one_iff fun _ => arg_iff).trans (gives_if (step_iff (fun _ h => lenZ_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => behind_iff (fun _ => ctpFill_iff) fun _ _ => gives_pure) (gives_if (step_iff (fun _ h => on_iff h) fun _ _ => behind_iff (fun _ => ctpFill_iff) fun _ _ => gives_pure) (step_iff (fun _ h => strA_iff h) fun _ _ => gives_raise)))
/-- How many wchar_t the text t takes, with the one that ends it (:358-366) -/
def ctpWide (t : T) : L V := do let n ← fn "sizeof" [cls "c_wchar"] []; let e ← lift (eqM n (.int 2)); let b ← lift (truthM e); if b = true then return .int ((t.map fun c => if c > 65535 then (2 : Int) else 1).sum + 1) else return .int (t.length + 1)
def CtpWide (t : T) (w : World) (s : S) (y : R V) : Prop := On (w.ask "sizeof" [cls "c_wchar"] s []) y fun n s => Compared n (.int 2) w s y fun e s => Truth e w s y fun b s => (b = true → y = (.ok (.int ((t.map fun c => if c > 65535 then (2 : Int) else 1).sum + 1)), s)) ∧ (¬b = true → y = (.ok (.int (t.length + 1)), s))
theorem ctpWide_iff {t w s y} : CtpWide t w s y ↔ Gives (ctpWide t) w s y := by
  unfold CtpWide ctpWide; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => compared_iff' h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (gives_pure)
/-- create_unicode_buffer(init, size=None) (:351-377) -/
def ctpText (a : V × Option V) : L V := do let z := dflt a.2 .none; optL (hmaText a.1) (fun t => (do if z = .none then do let z ← ctpWide t; let _ ← fn "_sys.audit" [st "ctypes.create_unicode_buffer", a.1, z] []; ctpFill (cls "c_wchar") a.1 z true >>= fun b => return b else do let _ ← fn "_sys.audit" [st "ctypes.create_unicode_buffer", a.1, z] []; ctpFill (cls "c_wchar") a.1 z true >>= fun b => return b)) (do if (numOf a.1).isSome = true then do let _ ← fn "_sys.audit" [st "ctypes.create_unicode_buffer", .none, a.1] []; ctpFill (cls "c_wchar") a.1 a.1 false >>= fun b => return b else do let t ← lift (strA a.1); fail (typeX t))
def CtpText (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ z, Arg a.2 .none z → (∀ t, (hmaText a.1) = some t → (z = .none → Behind (CtpWide t w s) y fun z s => On (w.ask "_sys.audit" [st "ctypes.create_unicode_buffer", a.1, z] s []) y fun _ s => Behind (CtpFill (cls "c_wchar") a.1 z true w s) y fun b s => y = (.ok (b), s)) ∧ (¬z = .none → On (w.ask "_sys.audit" [st "ctypes.create_unicode_buffer", a.1, z] s []) y fun _ s => Behind (CtpFill (cls "c_wchar") a.1 z true w s) y fun b s => y = (.ok (b), s))) ∧ ((hmaText a.1) = none → ((numOf a.1).isSome = true → On (w.ask "_sys.audit" [st "ctypes.create_unicode_buffer", .none, a.1] s []) y fun _ s => Behind (CtpFill (cls "c_wchar") a.1 a.1 false w s) y fun b s => y = (.ok (b), s)) ∧ (¬((numOf a.1).isSome = true) → StrA a.1 w s y fun t s => y = (.error (typeX t), s)))
theorem ctpText_iff {a w s y} : CtpText a w s y ↔ Gives (ctpText a) w s y := by
  unfold CtpText ctpText; exact (one_iff fun _ => arg_iff).trans (optL_iff (fun _ => gives_if (behind_iff (fun _ => ctpWide_iff) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => behind_iff (fun _ => ctpFill_iff) fun _ _ => gives_pure) (step_iff (fun _ h => on_iff h) fun _ _ => behind_iff (fun _ => ctpFill_iff) fun _ _ => gives_pure)) (gives_if (step_iff (fun _ h => on_iff h) fun _ _ => behind_iff (fun _ => ctpFill_iff) fun _ _ => gives_pure) (step_iff (fun _ h => strA_iff h) fun _ _ => gives_raise)))
/-- ARRAY(typ, len) (:379-380) -/
def ctpArray (a : V × V) : L V := fn "*" [a.1, a.2] [] >>= fun v => return v
def CtpArray (a : V × V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "*" [a.1, a.2] s []) y fun v s => y = (.ok (v), s)
theorem ctpArray_iff {a w s y} : CtpArray a w s y ↔ Gives (ctpArray a) w s y := by
  unfold CtpArray ctpArray; exact step_iff (fun _ h => on_iff h) fun _ _ => gives_pure
/-! ### Function prototypes -/
/-- What a keyword that may be left out is: its value, or False -/
def ctpKw (k : Names) (n : String) : V := ((k.find? fun p => p.1 = cs n).map (·.2)).getD (.bool false)
structure CtpFuncBy where
  res : V
  args : V
  kw : Names := []
/-- `_c_functype_cache[(restype, argtypes, flags)]`, or a new class that is put there (:95-105) -/
def ctpProto (r p f : V) : L V := do match ← tryL (α := V) (lift (itemGet ctpFuncs (V.list [r, p, f])) >>= fun v => return v) ["KeyError"] with | .inl _e => (do let c ← fn "class" [st "CFunctionType", cls "_CFuncPtr", dictOf [(st "_argtypes_", p), (st "_restype_", r), (st "_flags_", f)]] []; let _ ← lift (itemSet ctpFuncs (V.list [r, p, f]) c); return c) | .inr v => (return v)
def CtpProto (r p f : V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => ItemGet ctpFuncs (V.list [r, p, f]) w s z' fun v s => z' = (.ok (v), s)) ["KeyError"] y (fun _e s => On (w.ask "class" [st "CFunctionType", cls "_CFuncPtr", dictOf [(st "_argtypes_", p), (st "_restype_", r), (st "_flags_", f)]] s []) y fun c s => ItemSet ctpFuncs (V.list [r, p, f]) c w s y fun s => y = (.ok (c), s)) (fun v s => y = (.ok (v), s))
theorem ctpProto_iff {r p f w s y} : CtpProto r p f w s y ↔ Gives (ctpProto r p f) w s y := by
  unfold CtpProto ctpProto; exact caught_iff (fun _ => step_iff (fun _ h => itemGet_iff h) fun _ _ => gives_pure) (fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => itemSet_iff h) fun _ _ => gives_pure) (fun _ _ => gives_pure)
/-- CFUNCTYPE(restype, *argtypes, **kw) (:71-105), where argtypes is the tuple of the further arguments -/
def ctpFunc (a : CtpFuncBy) : L V := do let e ← lift (truthM (ctpKw a.kw "use_errno")); let l ← lift (truthM (ctpKw a.kw "use_last_error")); let k := (a.kw.filter fun p => p.1 ≠ cs "use_errno" ∧ p.1 ≠ cs "use_last_error").map fun p => V.str p.1; if k = [] then ctpProto a.res a.args (.int (1 + (if e = true then 8 else 0) + (if l = true then 16 else 0))) >>= fun v => return v else do let t ← lift (repA (listV k)); fail (valueX (cs "unexpected keyword argument(s) dict_keys(" ++ (t ++ cs ")")))
def CtpFunc (a : CtpFuncBy) (w : World) (s : S) (y : R V) : Prop := Truth (ctpKw a.kw "use_errno") w s y fun e s => Truth (ctpKw a.kw "use_last_error") w s y fun l s => (let k := (a.kw.filter fun p => p.1 ≠ cs "use_errno" ∧ p.1 ≠ cs "use_last_error").map fun p => V.str p.1; (k = [] → Behind (CtpProto a.res a.args (.int (1 + (if e = true then 8 else 0) + (if l = true then 16 else 0))) w s) y fun v s => y = (.ok (v), s)) ∧ (¬(k = []) → RepW w y .whole (listV k) s fun t s => y = (.error (valueX (cs "unexpected keyword argument(s) dict_keys(" ++ (t ++ cs ")"))), s)))
theorem ctpFunc_iff {a w s y} : CtpFunc a w s y ↔ Gives (ctpFunc a) w s y := by
  unfold CtpFunc ctpFunc; exact step_iff (fun _ h => truth_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (behind_iff (fun _ => ctpProto_iff) fun _ _ => gives_pure) (step_iff (fun _ h => repW_iff h) fun _ _ => gives_raise)
/-- PYFUNCTYPE(restype, *argtypes) (:597-602) -/
def ctpPy (a : V × V) : L V := fn "class" [st "CFunctionType", cls "_CFuncPtr", dictOf [(st "_argtypes_", a.2), (st "_restype_", a.1), (st "_flags_", .int 5)]] [] >>= fun c => return c
def CtpPy (a : V × V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "class" [st "CFunctionType", cls "_CFuncPtr", dictOf [(st "_argtypes_", a.2), (st "_restype_", a.1), (st "_flags_", .int 5)]] s []) y fun c s => y = (.ok (c), s)
theorem ctpPy_iff {a w s y} : CtpPy a w s y ↔ Gives (ctpPy a) w s y := by
  unfold CtpPy ctpPy; exact step_iff (fun _ h => on_iff h) fun _ _ => gives_pure
/-! ### The simple types -/
/-- An int in decimal digits -/
def ctpNum (i : Int) : T := (if i < 0 then cs "-" else []) ++ Bd.num i.natAbs
/-- :150-153 -/
def ctpSized (t c : V) : L V := do let n ← fn "sizeof" [t] []; let m ← fn "calcsize" [c] []; optL (numOf n) (fun i => (optL (numOf m) (fun j => (do if i = j then return V.none else do let t ← lift (strA t); fail (builtinX "SystemError" [] (cs "sizeof(" ++ (t ++ (cs ") wrong: " ++ (ctpNum i ++ (cs " instead of " ++ ctpNum j)))))))) (fail badShape))) (fail badShape)
def CtpSized (t c : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "sizeof" [t] s []) y fun n s => On (w.ask "calcsize" [c] s []) y fun m s => (∀ i, (numOf n) = some i → (∀ j, (numOf m) = some j → (i = j → y = (.ok (V.none), s)) ∧ (¬i = j → StrA t w s y fun t s => y = (.error (builtinX "SystemError" [] (cs "sizeof(" ++ (t ++ (cs ") wrong: " ++ (ctpNum i ++ (cs " instead of " ++ ctpNum j)))))), s))) ∧ ((numOf m) = none → y = (.error badShape, s))) ∧ ((numOf n) = none → y = (.error badShape, s))
theorem ctpSized_iff {t c w s y} : CtpSized t c w s y ↔ Gives (ctpSized t c) w s y := by
  unfold CtpSized ctpSized; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => optL_iff (fun _ => optL_iff (fun _ => gives_if (gives_pure) (step_iff (fun _ h => strA_iff h) fun _ _ => gives_raise)) (gives_raise)) (gives_raise)
/-- _check_size(typ, typecode=None) (:143-153) -/
def ctpSize (a : V × Option V) : L V := do let c := dflt a.2 .none; if c = .none then do let c ← rd a.1 "_type_"; ctpSized a.1 c >>= fun v => return v else ctpSized a.1 c >>= fun v => return v
def CtpSize (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ c, Arg a.2 .none c → (c = .none → ReadP a.1 "_type_" w s y fun c s => Behind (CtpSized a.1 c w s) y fun v s => y = (.ok (v), s)) ∧ (¬c = .none → Behind (CtpSized a.1 c w s) y fun v s => y = (.ok (v), s))
theorem ctpSize_iff {a w s y} : CtpSize a w s y ↔ Gives (ctpSize a) w s y := by
  unfold CtpSize ctpSize; exact (one_iff fun _ => arg_iff).trans (gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => ctpSized_iff) fun _ _ => gives_pure) (behind_iff (fun _ => ctpSized_iff) fun _ _ => gives_pure))
/-- py_object.__repr__(self) (:157-161) -/
def ctpObject (o : V) : L V := do match ← tryL (α := V) (fn "super().__repr__" [] [] >>= fun v => return v) ["ValueError"] with | .inl e => (do let c ← fn "type" [o] (handling e); let n ← rd c "__name__"; let n ← lift (strA n); return .str (n ++ cs "(<NULL>)")) | .inr v => (return v)
def CtpObject (o : V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => On (w.ask "super().__repr__" [] s []) z' fun v s => z' = (.ok (v), s)) ["ValueError"] y (fun e s => On (w.ask "type" [o] s (handling e)) y fun c s => ReadP c "__name__" w s y fun n s => StrA n w s y fun n s => y = (.ok (.str (n ++ cs "(<NULL>)")), s)) (fun v s => y = (.ok (v), s))
theorem ctpObject_iff {o w s y} : CtpObject o w s y ↔ Gives (ctpObject o) w s y := by
  unfold CtpObject ctpObject; exact caught_iff (fun _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => strA_iff h) fun _ _ => gives_pure) (fun _ _ => gives_pure)
/-- c_char_p.__repr__(self) (:254-255) and c_wchar_p.__repr__(self) (:335-336) -/
def ctpAddr (o : V) : L V := do let c ← rd o "__class__"; let n ← rd c "__name__"; let n ← lift (strA n); let p ← me (cls "c_void_p") "from_buffer" [o] []; let v ← rd p "value"; let v ← lift (strA v); return .str (n ++ (cs "(" ++ (v ++ cs ")")))
def CtpAddr (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "__class__" w s y fun c s => ReadP c "__name__" w s y fun n s => StrA n w s y fun n s => MethK (cls "c_void_p") "from_buffer" [o] [] w s y fun p s => ReadP p "value" w s y fun v s => StrA v w s y fun v s => y = (.ok (.str (n ++ (cs "(" ++ (v ++ cs ")")))), s)
theorem ctpAddr_iff {o w s y} : CtpAddr o w s y ↔ Gives (ctpAddr o) w s y := by
  unfold CtpAddr ctpAddr; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => strA_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => strA_iff h) fun _ _ => gives_pure
/-! ### Pointers -/
/-- POINTER(cls) for a class that knows no pointer type (:278-290) -/
def ctpMake (c : V) : L V := optL (hmaText c) (fun t => (do let _ ← fn "warnings._deprecated" [st "ctypes.POINTER with string"] [(cs "remove", V.list [.int 3, .int 19])]; match ← tryL (α := V) (lift (itemGet ctpFall c) >>= fun v => return v) ["KeyError"] with | .inl e => (do let d ← lift (newM 0 (dictOf [])); let r ← fn "type" [.str (cs "LP_" ++ t), V.list [cls "_Pointer"], d] (handling e); let _ ← lift (itemSet ctpFall c r); return r) | .inr v => (return v))) (do let n ← rd c "__name__"; let n ← lift (fmtA n); let d ← lift (newM 0 (dictOf [(st "_type_", c)])); fn "type" [.str (cs "LP_" ++ n), V.list [cls "_Pointer"], d] [] >>= fun r => return r)
def CtpMake (c : V) (w : World) (s : S) (y : R V) : Prop := (∀ t, (hmaText c) = some t → On (w.ask "warnings._deprecated" [st "ctypes.POINTER with string"] s [(cs "remove", V.list [.int 3, .int 19])]) y fun _ s => Caught (fun z' : R V => ItemGet ctpFall c w s z' fun v s => z' = (.ok (v), s)) ["KeyError"] y (fun e s => NewD (dictOf []) s y fun d s => On (w.ask "type" [.str (cs "LP_" ++ t), V.list [cls "_Pointer"], d] s (handling e)) y fun r s => ItemSet ctpFall c r w s y fun s => y = (.ok (r), s)) (fun v s => y = (.ok (v), s))) ∧ ((hmaText c) = none → ReadP c "__name__" w s y fun n s => FmtA n w s y fun n s => NewD (dictOf [(st "_type_", c)]) s y fun d s => On (w.ask "type" [.str (cs "LP_" ++ n), V.list [cls "_Pointer"], d] s []) y fun r s => y = (.ok (r), s))
theorem ctpMake_iff {c w s y} : CtpMake c w s y ↔ Gives (ctpMake c) w s y := by
  unfold CtpMake ctpMake; exact optL_iff (fun _ => step_iff (fun _ h => on_iff h) fun _ _ => caught_iff (fun _ => step_iff (fun _ h => itemGet_iff h) fun _ _ => gives_pure) (fun _ _ => step_iff (fun _ h => newD_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => itemSet_iff h) fun _ _ => gives_pure) (fun _ _ => gives_pure)) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => fmtA_iff h) fun _ _ => step_iff (fun _ h => newD_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure)
/-- POINTER(cls) (:266-290) -/
def ctpPointerTo (c : V) : L V := do if c = .none then return cls "c_void_p" else do let p ← tryA c "__pointer_type__"; optL p (fun q => (return q)) (ctpMake c >>= fun r => return r)
def CtpPointerTo (c : V) (w : World) (s : S) (y : R V) : Prop := (c = .none → y = (.ok (cls "c_void_p"), s)) ∧ (¬c = .none → Behind (TryA c "__pointer_type__" w s) y fun p s => (∀ q, p = some q → y = (.ok (q), s)) ∧ (p = none → Behind (CtpMake c w s) y fun r s => y = (.ok (r), s)))
theorem ctpPointerTo_iff {c w s y} : CtpPointerTo c w s y ↔ Gives (ctpPointerTo c) w s y := by
  unfold CtpPointerTo ctpPointerTo; exact gives_if (gives_pure) (behind_iff (fun _ => tryA_iff) fun _ _ => optL_iff (fun _ => gives_pure) (behind_iff (fun _ => ctpMake_iff) fun _ _ => gives_pure))
/-- pointer(obj) (:292-300) -/
def ctpPointer (o : V) : L V := do let t ← fn "type" [o] []; let t ← fn "POINTER" [t] []; app t [o] [] >>= fun p => return p
def CtpPointer (o : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "type" [o] s []) y fun t s => On (w.ask "POINTER" [t] s []) y fun t s => Called t [o] [] w s y fun p s => y = (.ok (p), s)
theorem ctpPointer_iff {o w s y} : CtpPointer o w s y ↔ Gives (ctpPointer o) w s y := by
  unfold CtpPointer ctpPointer; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure
/-- The warning of the old table of pointer types -/
def ctpOld : V := st "ctypes._pointer_type_cache"
/-- _PointerTypeCache.__setitem__(self, cls, pointer_type) (:303-309); a is self, cls, pointer_type -/
def ctpPut (a : V × V × V) : L V := do let _ ← fn "warnings._deprecated" [ctpOld] [(cs "remove", V.list [.int 3, .int 19])]; match ← tryL (α := V) (do let _ ← sets a.2.1 "__pointer_type__" a.2.2; return V.none) ["AttributeError"] with | .inl _e => (do let _ ← lift (itemSet ctpFall a.2.1 a.2.2); return V.none) | .inr _v => (return V.none)
def CtpPut (a : V × V × V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "warnings._deprecated" [ctpOld] s [(cs "remove", V.list [.int 3, .int 19])]) y fun _ s => Caught (fun z' : R V => Put a.2.1 "__pointer_type__" a.2.2 w s z' fun s => z' = (.ok (V.none), s)) ["AttributeError"] y (fun _e s => ItemSet ctpFall a.2.1 a.2.2 w s y fun s => y = (.ok (V.none), s)) (fun _v s => y = (.ok (V.none), s))
theorem ctpPut_iff {a w s y} : CtpPut a w s y ↔ Gives (ctpPut a) w s y := by
  unfold CtpPut ctpPut; exact step_iff (fun _ h => on_iff h) fun _ _ => caught_iff (fun _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure) (fun _ _ => step_iff (fun _ h => itemSet_iff h) fun _ _ => gives_pure) (fun _ _ => gives_pure)
/-- _PointerTypeCache.__getitem__(self, cls) (:311-317) -/
def ctpTake (a : V × V) : L V := do let _ ← fn "warnings._deprecated" [ctpOld] [(cs "remove", V.list [.int 3, .int 19])]; let p ← tryA a.2 "__pointer_type__"; optL p (fun q => (return q)) (lift (itemGet ctpFall a.2) >>= fun v => return v)
def CtpTake (a : V × V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "warnings._deprecated" [ctpOld] s [(cs "remove", V.list [.int 3, .int 19])]) y fun _ s => Behind (TryA a.2 "__pointer_type__" w s) y fun p s => (∀ q, p = some q → y = (.ok (q), s)) ∧ (p = none → ItemGet ctpFall a.2 w s y fun v s => y = (.ok (v), s))
theorem ctpTake_iff {a w s y} : CtpTake a w s y ↔ Gives (ctpTake a) w s y := by
  unfold CtpTake ctpTake; exact step_iff (fun _ h => on_iff h) fun _ _ => behind_iff (fun _ => tryA_iff) fun _ _ => optL_iff (fun _ => gives_pure) (step_iff (fun _ h => itemGet_iff h) fun _ _ => gives_pure)
/-- _PointerTypeCache.get(self, cls, default=None) (:319-325) -/
def ctpGet (a : V × V × Option V) : L V := do let d := dflt a.2.2 .none; let _ ← fn "warnings._deprecated" [ctpOld] [(cs "remove", V.list [.int 3, .int 19])]; match ← tryL (α := V) (rd a.2.1 "__pointer_type__" >>= fun p => return p) ["AttributeError"] with | .inl e => (me ctpFall "get" [a.2.1, d] (handling e) >>= fun v => return v) | .inr p => (return p)
def CtpGet (a : V × V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ d, Arg a.2.2 .none d → On (w.ask "warnings._deprecated" [ctpOld] s [(cs "remove", V.list [.int 3, .int 19])]) y fun _ s => Caught (fun z' : R V => ReadP a.2.1 "__pointer_type__" w s z' fun p s => z' = (.ok (p), s)) ["AttributeError"] y (fun e s => MethK ctpFall "get" [a.2.1, d] (handling e) w s y fun v s => y = (.ok (v), s)) (fun p s => y = (.ok (p), s))
theorem ctpGet_iff {a w s y} : CtpGet a w s y ↔ Gives (ctpGet a) w s y := by
  unfold CtpGet ctpGet; exact (one_iff fun _ => arg_iff).trans (step_iff (fun _ h => on_iff h) fun _ _ => caught_iff (fun _ => step_iff (fun _ h => readP_iff h) fun _ _ => gives_pure) (fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (fun _ _ => gives_pure))
/-- _PointerTypeCache.__contains__(self, cls) (:327-328) -/
def ctpHas (a : V × V) : L V := do let p ← tryA a.2 "__pointer_type__"; return .bool p.isSome
def CtpHas (a : V × V) (w : World) (s : S) (y : R V) : Prop := Behind (TryA a.2 "__pointer_type__" w s) y fun p s => y = (.ok (.bool p.isSome), s)
theorem ctpHas_iff {a w s y} : CtpHas a w s y ↔ Gives (ctpHas a) w s y := by
  unfold CtpHas ctpHas; exact behind_iff (fun _ => tryA_iff) fun _ _ => gives_pure
/-- `POINTER(t).from_param = c.from_param`, whose right side is read first -/
def ctpParam (t c : String) : L Unit := do let f ← rd (cls c) "from_param"; let p ← fn "POINTER" [cls t] []; let _ ← sets p "from_param" f; return ()
def CtpParam (t c : String) (w : World) (s : S) (y : R Unit) : Prop := ReadP (cls c) "from_param" w s y fun f s => On (w.ask "POINTER" [cls t] s []) y fun p s => Put p "from_param" f w s y fun s => y = (.ok (()), s)
theorem ctpParam_iff {t c w s y} : CtpParam t c w s y ↔ Gives (ctpParam t c) w s y := by
  unfold CtpParam ctpParam; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure
/-- _reset_cache() (:341-349) -/
def ctpReset (_u : Unit) : L V := do let _ ← me ctpFall "clear" [] []; let _ ← me ctpFuncs "clear" [] []; let n ← rd ctpOs "name"; let e ← lift (eqM n (st "nt")); let b ← lift (truthM e); let _ ← whenL b (do let _ ← me (cls "_win_functype_cache") "clear" [] []; return ()); let _ ← ctpParam "c_wchar" "c_wchar_p"; let _ ← ctpParam "c_char" "c_char_p"; return V.none
def CtpReset (_u : Unit) (w : World) (s : S) (y : R V) : Prop := MethK ctpFall "clear" [] [] w s y fun _ s => MethK ctpFuncs "clear" [] [] w s y fun _ s => ReadP ctpOs "name" w s y fun n s => Compared n (st "nt") w s y fun e s => Truth e w s y fun b s => Behind (WhenL b (fun s z' => MethK (cls "_win_functype_cache") "clear" [] [] w s z' fun _ s => z' = (.ok (()), s)) s) y fun _ s => Behind (CtpParam "c_wchar" "c_wchar_p" w s) y fun _ s => Behind (CtpParam "c_char" "c_char_p" w s) y fun _ s => y = (.ok (V.none), s)
theorem ctpReset_iff {_u w s y} : CtpReset _u w s y ↔ Gives (ctpReset _u) w s y := by
  unfold CtpReset ctpReset; exact step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => compared_iff' h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) fun _ _ => behind_iff (fun _ => ctpParam_iff) fun _ _ => behind_iff (fun _ => ctpParam_iff) fun _ _ => gives_pure
/-! ### Libraries -/
structure CtpLibBy where
  self : V
  name : V
  mode : Option V := none
  handle : Option V := none
  errno : Option V := none
  last : Option V := none
  win : Option V := none
/-- `if u: _flags_ |= i` -/
def ctpFlag (f u : V) (i : Int) : L V := do let b ← lift (truthM u); if b = true then lift (bitM "|=" f (.int i)) >>= fun f => return f else return f
def CtpFlag (f u : V) (i : Int) (w : World) (s : S) (y : R V) : Prop := Truth u w s y fun b s => (b = true → BitM "|=" f (.int i) w s y fun f s => y = (.ok (f), s)) ∧ (¬b = true → y = (.ok (f), s))
theorem ctpFlag_iff {f u i w s y} : CtpFlag f u i w s y ↔ Gives (ctpFlag f u i) w s y := by
  unfold CtpFlag ctpFlag; exact step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => bitM_iff h) fun _ _ => gives_pure) (gives_pure)
/-- `if name: name = _os.fspath(name)` -/
def ctpPath (n : V) : L V := do let b ← lift (truthM n); if b = true then fn "_os.fspath" [n] [] >>= fun n => return n else return n
def CtpPath (n : V) (w : World) (s : S) (y : R V) : Prop := Truth n w s y fun b s => (b = true → On (w.ask "_os.fspath" [n] s []) y fun n s => y = (.ok (n), s)) ∧ (¬b = true → y = (.ok (n), s))
theorem ctpPath_iff {n w s y} : CtpPath n w s y ↔ Gives (ctpPath n) w s y := by
  unfold CtpPath ctpPath; exact step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (gives_pure)
/-- CDLL.__init__(self, name, mode=DEFAULT_MODE, handle=None, use_errno=False, use_last_error=False, winmode=None) (:406-422); DEFAULT_MODE is RTLD_LOCAL, 0 -/
def ctpLib (a : CtpLibBy) : L V := do let m := dflt a.mode (.int 0); let h := dflt a.handle .none; let e := dflt a.errno (.bool false); let l := dflt a.last (.bool false); let i := dflt a.win .none; let f ← rd a.self "_func_flags_"; let r ← rd a.self "_func_restype_"; let f ← ctpFlag f e 8; let f ← ctpFlag f l 16; let c ← fn "class" [st "_FuncPtr", cls "_CFuncPtr", dictOf [(st "_flags_", f), (st "_restype_", r)]] []; let _ ← sets a.self "_FuncPtr" c; let n ← ctpPath a.name; let h ← me a.self "_load_library" [n, m, h, i] []; let _ ← sets a.self "_handle" h; return V.none
def CtpLib (a : CtpLibBy) (w : World) (s : S) (y : R V) : Prop := ∀ m, Arg a.mode (.int 0) m → ∀ h, Arg a.handle .none h → ∀ e, Arg a.errno (.bool false) e → ∀ l, Arg a.last (.bool false) l → ∀ i, Arg a.win .none i → ReadP a.self "_func_flags_" w s y fun f s => ReadP a.self "_func_restype_" w s y fun r s => Behind (CtpFlag f e 8 w s) y fun f s => Behind (CtpFlag f l 16 w s) y fun f s => On (w.ask "class" [st "_FuncPtr", cls "_CFuncPtr", dictOf [(st "_flags_", f), (st "_restype_", r)]] s []) y fun c s => Put a.self "_FuncPtr" c w s y fun s => Behind (CtpPath a.name w s) y fun n s => MethK a.self "_load_library" [n, m, h, i] [] w s y fun h s => Put a.self "_handle" h w s y fun s => y = (.ok (V.none), s)
theorem ctpLib_iff {a w s y} : CtpLib a w s y ↔ Gives (ctpLib a) w s y := by
  unfold CtpLib ctpLib; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => ctpFlag_iff) fun _ _ => behind_iff (fun _ => ctpFlag_iff) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => behind_iff (fun _ => ctpPath_iff) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure)))))
/-- `name and name.endswith(t)` -/
def ctpEnds (n : V) (t : String) : L Bool := do let b ← lift (truthM n); if b = true then lift (Wh.endsIn t n) >>= fun b => return b else return false
def CtpEnds (n : V) (t : String) (w : World) (s : S) (y : R Bool) : Prop := Truth n w s y fun b s => (b = true → Wh.EndsIn t n w s y fun b s => y = (.ok (b), s)) ∧ (¬b = true → y = (.ok (false), s))
theorem ctpEnds_iff {n t w s y} : CtpEnds n t w s y ↔ Gives (ctpEnds n t) w s y := by
  unfold CtpEnds ctpEnds; exact step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => Wh.endsIn_iff h) fun _ _ => gives_pure) (gives_pure)
/-- The name in an .fwork file (:447-452) -/
def ctpFile (n : V) : L V := do let b ← ctpEnds n ".fwork"; if b = true then do let o ← fn "open" [n] []; let v ← withO o (fun f => (do let j ← rd (cls "_os.path") "join"; let x ← rd ctpSys "executable"; let d ← fn "_os.path.dirname" [x] []; let r ← me f "read" [] []; let r ← lift (stripM r); app j [d, r] [] >>= fun v => return v : L V)); return v.getD n else return n
def CtpFile (n : V) (w : World) (s : S) (y : R V) : Prop := Behind (CtpEnds n ".fwork" w s) y fun b s => (b = true → On (w.ask "open" [n] s []) y fun o s => Behind (fun z => WithO o (fun f s z' => ReadP (cls "_os.path") "join" w s z' fun j s => ReadP ctpSys "executable" w s z' fun x s => On (w.ask "_os.path.dirname" [x] s []) z' fun d s => MethK f "read" [] [] w s z' fun r s => Strip r w s z' fun r s => Called j [d, r] [] w s z' fun v s => z' = (.ok (v), s)) w s z) y fun v s => y = (.ok (v.getD n), s)) ∧ (¬b = true → y = (.ok (n), s))
theorem ctpFile_iff {n w s y} : CtpFile n w s y ↔ Gives (ctpFile n) w s y := by
  unfold CtpFile ctpFile; exact behind_iff (fun _ => ctpEnds_iff) fun _ _ => gives_if (step_iff (fun _ h => on_iff h) fun _ _ => behind_iff (fun _ => withO_iff fun _ _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => strip_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure) fun _ _ => gives_pure) (gives_pure)
/-- The mode for "archive(member)" on AIX (:453-460) -/
def ctpMember (n m : V) : L V := do let p ← rd ctpSys "platform"; optL (hmaText p) (fun t => (do if starts (cs "aix") t = true then do let b ← ctpEnds n ")"; if b = true then do let b ← lift (inM (st ".a(") n); if b = true then do let x ← rd ctpOs "RTLD_MEMBER"; let z ← rd ctpOs "RTLD_NOW"; let x ← lift (bitM "|" x z); lift (bitM "|=" m x) >>= fun m => return m else return m else return m else return m)) (fail badShape)
def CtpMember (n m : V) (w : World) (s : S) (y : R V) : Prop := ReadP ctpSys "platform" w s y fun p s => (∀ t, (hmaText p) = some t → (starts (cs "aix") t = true → Behind (CtpEnds n ")" w s) y fun b s => (b = true → InAt (st ".a(") n w s y fun b s => (b = true → ReadP ctpOs "RTLD_MEMBER" w s y fun x s => ReadP ctpOs "RTLD_NOW" w s y fun z s => BitM "|" x z w s y fun x s => BitM "|=" m x w s y fun m s => y = (.ok (m), s)) ∧ (¬b = true → y = (.ok (m), s))) ∧ (¬b = true → y = (.ok (m), s))) ∧ (¬(starts (cs "aix") t = true) → y = (.ok (m), s))) ∧ ((hmaText p) = none → y = (.error badShape, s))
theorem ctpMember_iff {n m w s y} : CtpMember n m w s y ↔ Gives (ctpMember n m) w s y := by
  unfold CtpMember ctpMember; exact step_iff (fun _ h => readP_iff h) fun _ _ => optL_iff (fun _ => gives_if (behind_iff (fun _ => ctpEnds_iff) fun _ _ => gives_if (step_iff (fun _ h => in_iff h) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => bitM_iff h) fun _ _ => step_iff (fun _ h => bitM_iff h) fun _ _ => gives_pure) (gives_pure)) (gives_pure)) (gives_pure)) (gives_raise)
/-- CDLL._load_library(self, name, mode, handle, winmode) (:443-464); a is self, name, mode, handle, winmode -/
def ctpLoad (a : V × V × V × V × V) : L V := do let n ← ctpFile a.2.1; let m ← ctpMember n a.2.2.1; let _ ← sets a.1 "_name" n; if a.2.2.2.1 = .none then fn "_dlopen" [n, m] [] >>= fun h => return h else return a.2.2.2.1
def CtpLoad (a : V × V × V × V × V) (w : World) (s : S) (y : R V) : Prop := Behind (CtpFile a.2.1 w s) y fun n s => Behind (CtpMember n a.2.2.1 w s) y fun m s => Put a.1 "_name" n w s y fun s => (a.2.2.2.1 = .none → On (w.ask "_dlopen" [n, m] s []) y fun h s => y = (.ok (h), s)) ∧ (¬a.2.2.2.1 = .none → y = (.ok (a.2.2.2.1), s))
theorem ctpLoad_iff {a w s y} : CtpLoad a w s y ↔ Gives (ctpLoad a) w s y := by
  unfold CtpLoad ctpLoad; exact behind_iff (fun _ => ctpFile_iff) fun _ _ => behind_iff (fun _ => ctpMember_iff) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_if (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (gives_pure)
/-- sys.maxsize*2 + 1 -/
def ctpMax : V := .int 18446744073709551615
/-- An int in hexadecimal digits, as %x gives it -/
def ctpHex (v : V) : L T := optL (numOf v) (fun i => (return Cs.hexT i)) (fail badShape)
def CtpHex (v : V) (_ : World) (s : S) (y : R T) : Prop := (∀ i, (numOf v) = some i → y = (.ok (Cs.hexT i), s)) ∧ ((numOf v) = none → y = (.error badShape, s))
theorem ctpHex_iff {v w s y} : CtpHex v w s y ↔ Gives (ctpHex v) w s y := by
  unfold CtpHex ctpHex; exact optL_iff (fun _ => gives_pure) (gives_raise)
/-- CDLL.__repr__(self) (:466-470) -/
def ctpRepr (o : V) : L V := do let c ← rd o "__class__"; let n ← rd c "__name__"; let x ← rd o "_name"; let h ← rd o "_handle"; let h ← lift (bitM "&" h ctpMax); let i ← fn "id" [o] []; let i ← lift (bitM "&" i ctpMax); let n ← lift (strA n); let x ← lift (strA x); let h ← ctpHex h; let i ← ctpHex i; return .str (cs "<" ++ (n ++ (cs " '" ++ (x ++ (cs "', handle " ++ (h ++ (cs " at 0x" ++ (i ++ cs ">"))))))))
def CtpRepr (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "__class__" w s y fun c s => ReadP c "__name__" w s y fun n s => ReadP o "_name" w s y fun x s => ReadP o "_handle" w s y fun h s => BitM "&" h ctpMax w s y fun h s => On (w.ask "id" [o] s []) y fun i s => BitM "&" i ctpMax w s y fun i s => StrA n w s y fun n s => StrA x w s y fun x s => Behind (CtpHex h w s) y fun h s => Behind (CtpHex i w s) y fun i s => y = (.ok (.str (cs "<" ++ (n ++ (cs " '" ++ (x ++ (cs "', handle " ++ (h ++ (cs " at 0x" ++ (i ++ cs ">"))))))))), s)
theorem ctpRepr_iff {o w s y} : CtpRepr o w s y ↔ Gives (ctpRepr o) w s y := by
  unfold CtpRepr ctpRepr; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => bitM_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => bitM_iff h) fun _ _ => step_iff (fun _ h => strA_iff h) fun _ _ => step_iff (fun _ h => strA_iff h) fun _ _ => behind_iff (fun _ => ctpHex_iff) fun _ _ => behind_iff (fun _ => ctpHex_iff) fun _ _ => gives_pure
/-- CDLL.__getattr__(self, name) (:472-477), where name is a text -/
def ctpLook (a : V × T) : L V := do if starts (cs "__") a.2 ∧ cs "__" <:+ a.2 then fail (builtinX "AttributeError" [] a.2) else do let f ← me a.1 "__getitem__" [.str a.2] []; let _ ← fn "setattr" [a.1, .str a.2, f] []; return f
def CtpLook (a : V × T) (w : World) (s : S) (y : R V) : Prop := (starts (cs "__") a.2 ∧ cs "__" <:+ a.2 → y = (.error (builtinX "AttributeError" [] a.2), s)) ∧ (¬(starts (cs "__") a.2 ∧ cs "__" <:+ a.2) → MethK a.1 "__getitem__" [.str a.2] [] w s y fun f s => On (w.ask "setattr" [a.1, .str a.2, f] s []) y fun _ s => y = (.ok (f), s))
theorem ctpLook_iff {a w s y} : CtpLook a w s y ↔ Gives (ctpLook a) w s y := by
  unfold CtpLook ctpLook; exact gives_if (gives_raise) (step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure)
/-- CDLL.__getitem__(self, name_or_ordinal) (:479-483) -/
def ctpItem (a : V × V) : L V := do let f ← me a.1 "_FuncPtr" [V.list [a.2, a.1]] []; if (numOf a.2).isSome = true then return f else do let _ ← sets f "__name__" a.2; return f
def CtpItem (a : V × V) (w : World) (s : S) (y : R V) : Prop := MethK a.1 "_FuncPtr" [V.list [a.2, a.1]] [] w s y fun f s => ((numOf a.2).isSome = true → y = (.ok (f), s)) ∧ (¬((numOf a.2).isSome = true) → Put f "__name__" a.2 w s y fun s => y = (.ok (f), s))
theorem ctpItem_iff {a w s y} : CtpItem a w s y ↔ Gives (ctpItem a) w s y := by
  unfold CtpItem ctpItem; exact step_iff (fun _ h => methK_iff' h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => put_iff h) fun _ _ => gives_pure)
/-- LibraryLoader.__init__(self, dlltype) (:526-527) -/
def ctpLoader (a : V × V) : L V := do let _ ← sets a.1 "_dlltype" a.2; return V.none
def CtpLoader (a : V × V) (w : World) (s : S) (y : R V) : Prop := Put a.1 "_dlltype" a.2 w s y fun s => y = (.ok (V.none), s)
theorem ctpLoader_iff {a w s y} : CtpLoader a w s y ↔ Gives (ctpLoader a) w s y := by
  unfold CtpLoader ctpLoader; exact step_iff (fun _ h => put_iff h) fun _ _ => gives_pure
/-- LibraryLoader.__getattr__(self, name) (:529-537), where name is a text -/
def ctpFind (a : V × T) : L V := do if a.2 = [] then fail (builtinX "IndexError" ["LookupError"] (cs "string index out of range")) else do if a.2.head? = some 95 then fail (builtinX "AttributeError" [] a.2) else do match ← tryL (α := V) (me a.1 "_dlltype" [.str a.2] [] >>= fun d => return d) ["OSError"] with | .inl _e => (fail (builtinX "AttributeError" [] a.2)) | .inr d => (do let _ ← fn "setattr" [a.1, .str a.2, d] []; return d)
def CtpFind (a : V × T) (w : World) (s : S) (y : R V) : Prop := (a.2 = [] → y = (.error (builtinX "IndexError" ["LookupError"] (cs "string index out of range")), s)) ∧ (¬(a.2 = []) → (a.2.head? = some 95 → y = (.error (builtinX "AttributeError" [] a.2), s)) ∧ (¬(a.2.head? = some 95) → Caught (fun z' : R V => MethK a.1 "_dlltype" [.str a.2] [] w s z' fun d s => z' = (.ok (d), s)) ["OSError"] y (fun _e s => y = (.error (builtinX "AttributeError" [] a.2), s)) (fun d s => On (w.ask "setattr" [a.1, .str a.2, d] s []) y fun _ s => y = (.ok (d), s))))
theorem ctpFind_iff {a w s y} : CtpFind a w s y ↔ Gives (ctpFind a) w s y := by
  unfold CtpFind ctpFind; exact gives_if (gives_raise) (gives_if (gives_raise) (caught_iff (fun _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (fun _ _ => gives_raise) (fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure)))
/-- LibraryLoader.__getitem__(self, name) (:539-540): getattr(self, name), which takes a text, also one of a subclass, and refuses any other name -/
def ctpEntry (c : Kinds) (a : V × V) : L V := optL (hmaText (c.see a.2)) (fun _n => (fn "getattr" [a.1, a.2] [] >>= fun v => return v)) (fail (badNameX (c.of a.2)))
def CtpEntry (c : Kinds) (a : V × V) (w : World) (s : S) (y : R V) : Prop := (∀ _n, (hmaText (c.see a.2)) = some _n → On (w.ask "getattr" [a.1, a.2] s []) y fun v s => y = (.ok (v), s)) ∧ ((hmaText (c.see a.2)) = none → y = (.error (badNameX (c.of a.2)), s))
theorem ctpEntry_iff {c a w s y} : CtpEntry c a w s y ↔ Gives (ctpEntry c a) w s y := by
  unfold CtpEntry ctpEntry; exact optL_iff (fun _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (gives_raise)
/-- LibraryLoader.LoadLibrary(self, name) (:542-543) -/
def ctpOpen (a : V × V) : L V := me a.1 "_dlltype" [a.2] [] >>= fun v => return v
def CtpOpen (a : V × V) (w : World) (s : S) (y : R V) : Prop := MethK a.1 "_dlltype" [a.2] [] w s y fun v s => y = (.ok (v), s)
theorem ctpOpen_iff {a w s y} : CtpOpen a w s y ↔ Gives (ctpOpen a) w s y := by
  unfold CtpOpen ctpOpen; exact step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
/-! ### Memory, and the attributes of the module -/
/-- cast(obj, typ) (:605-606) -/
def ctpCast (a : V × V) : L V := fn "_cast" [a.1, a.1, a.2] [] >>= fun v => return v
def CtpCast (a : V × V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "_cast" [a.1, a.1, a.2] s []) y fun v s => y = (.ok (v), s)
theorem ctpCast_iff {a w s y} : CtpCast a w s y ↔ Gives (ctpCast a) w s y := by
  unfold CtpCast ctpCast; exact step_iff (fun _ h => on_iff h) fun _ _ => gives_pure
/-- string_at(ptr, size=-1) (:609-613) -/
def ctpString (a : V × Option V) : L V := do let z := dflt a.2 (.int (-1)); fn "_string_at" [a.1, z] [] >>= fun v => return v
def CtpString (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ z, Arg a.2 (.int (-1)) z → On (w.ask "_string_at" [a.1, z] s []) y fun v s => y = (.ok (v), s)
theorem ctpString_iff {a w s y} : CtpString a w s y ↔ Gives (ctpString a) w s y := by
  unfold CtpString ctpString; exact (one_iff fun _ => arg_iff).trans (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure)
/-- memoryview_at(ptr, size, readonly=False) (:617-621) -/
def ctpView (a : V × V × Option V) : L V := do let r := dflt a.2.2 (.bool false); let b ← lift (truthM r); fn "_memoryview_at" [a.1, a.2.1, .bool b] [] >>= fun v => return v
def CtpView (a : V × V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ r, Arg a.2.2 (.bool false) r → Truth r w s y fun b s => On (w.ask "_memoryview_at" [a.1, a.2.1, .bool b] s []) y fun v s => y = (.ok (v), s)
theorem ctpView_iff {a w s y} : CtpView a w s y ↔ Gives (ctpView a) w s y := by
  unfold CtpView ctpView; exact (one_iff fun _ => arg_iff).trans (step_iff (fun _ h => truth_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure)
/-- wstring_at(ptr, size=-1) (:629-633) -/
def ctpWstring (a : V × Option V) : L V := do let z := dflt a.2 (.int (-1)); fn "_wstring_at" [a.1, z] [] >>= fun v => return v
def CtpWstring (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ z, Arg a.2 (.int (-1)) z → On (w.ask "_wstring_at" [a.1, z] s []) y fun v s => y = (.ok (v), s)
theorem ctpWstring_iff {a w s y} : CtpWstring a w s y ↔ Gives (ctpWstring a) w s y := by
  unfold CtpWstring ctpWstring; exact (one_iff fun _ => arg_iff).trans (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure)
/-- __getattr__(name) of the module (:678-684) -/
def ctpModule (n : V) : L V := do let e ← lift (eqM n (st "__version__")); let b ← lift (truthM e); if b = true then do let _ ← fn "warnings._deprecated" [st "__version__"] [(cs "remove", V.list [.int 3, .int 20])]; return st "1.1.0" else do let r ← lift (repA n); fail (builtinX "AttributeError" [] (cs "module 'ctypes' has no attribute " ++ r))
def CtpModule (n : V) (w : World) (s : S) (y : R V) : Prop := Compared n (st "__version__") w s y fun e s => Truth e w s y fun b s => (b = true → On (w.ask "warnings._deprecated" [st "__version__"] s [(cs "remove", V.list [.int 3, .int 20])]) y fun _ s => y = (.ok (st "1.1.0"), s)) ∧ (¬b = true → RepW w y .whole n s fun r s => y = (.error (builtinX "AttributeError" [] (cs "module 'ctypes' has no attribute " ++ r)), s))
theorem ctpModule_iff {n w s y} : CtpModule n w s y ↔ Gives (ctpModule n) w s y := by
  unfold CtpModule ctpModule; exact step_iff (fun _ h => compared_iff' h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (step_iff (fun _ h => repW_iff h) fun _ _ => gives_raise)

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

