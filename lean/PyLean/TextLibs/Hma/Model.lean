import PyLean.TextLibs.Zco.Model

/-! Lib/hmac.py, CPython 3.15.2: the mirrors with their laws. The line numbers are those of this file. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- Which of the modules _hashlib and _hmac could be imported (:6-19) -/
structure HmaHas where
  ossl : Bool
  hacl : Bool
  deriving DecidableEq
/-- digest_like: any value, or a digest_wrapper() of _get_digest_constructor(), for the name t or for the object v that has new() -/
inductive HmaFn | given (v : V) | named (t : T) | module (v : V)
  deriving DecidableEq
def hmaNo : V := bytesV []
/-- callable(v); only an object can be it. -/
def hmaCallable (v : V) : L Bool := do if isObj v = true then askF "callable" [v] [] >>= fun b => return b else return false
def HmaCallable (v : V) (w : World) (s : S) (y : R Bool) : Prop := (isObj v = true → Behind (AskF "callable" [v] [] w s) y fun b s => y = (.ok (b), s)) ∧ (¬(isObj v = true) → y = (.ok (false), s))
theorem hmaCallable_iff {v w s y} : HmaCallable v w s y ↔ Gives (hmaCallable v) w s y := by
  unfold HmaCallable hmaCallable; exact gives_if (behind_iff (fun _ => askF_iff) fun _ _ => gives_pure) (gives_pure)
/-- `v.n`, for a name that no value but an object has -/
def hmaAttr (v : V) (n : String) : L V := do if isObj v = true then rd v n >>= fun f => return f else fail (builtinX "AttributeError" [] (cs "'" ++ (kindName v ++ (cs "' object has no attribute '" ++ (cs n ++ cs "'")))))
def HmaAttr (v : V) (n : String) (w : World) (s : S) (y : R V) : Prop := (isObj v = true → ReadP v n w s y fun f s => y = (.ok (f), s)) ∧ (¬(isObj v = true) → y = (.error (builtinX "AttributeError" [] (cs "'" ++ (kindName v ++ (cs "' object has no attribute '" ++ (cs n ++ cs "'"))))), s))
theorem hmaAttr_iff {v n w s y} : HmaAttr v n w s y ↔ Gives (hmaAttr v n) w s y := by
  unfold HmaAttr hmaAttr; exact gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => gives_pure) (gives_raise)
/-- The given object is called. -/
def hmaGiven (v : V) (d : Option V) : L V := app v d.toList [] >>= fun h => return h
def HmaGiven (v : V) (d : Option V) (w : World) (s : S) (y : R V) : Prop := Called v d.toList [] w s y fun h s => y = (.ok (h), s)
theorem hmaGiven_iff {v d w s y} : HmaGiven v d w s y ↔ Gives (hmaGiven v d) w s y := by
  unfold HmaGiven hmaGiven; exact step_iff (fun _ h => called_iff h) fun _ _ => gives_pure
/-- digest_wrapper(d=b'') of a name (:43-45) -/
def hmaNamed (t : T) (d : Option V) : L V := do let x := dflt d hmaNo; fn "hashlib.new" [V.str t, x] [] >>= fun h => return h
def HmaNamed (t : T) (d : Option V) (w : World) (s : S) (y : R V) : Prop := ∀ x, Arg d hmaNo x → On (w.ask "hashlib.new" [V.str t, x] s []) y fun h s => y = (.ok (h), s)
theorem hmaNamed_iff {t d w s y} : HmaNamed t d w s y ↔ Gives (hmaNamed t d) w s y := by
  unfold HmaNamed hmaNamed; exact (one_iff fun _ => arg_iff).trans (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure)
/-- digest_wrapper(d=b'') of another object (:47-48) -/
def hmaModule (v : V) (d : Option V) : L V := do let x := dflt d hmaNo; let f ← hmaAttr v "new"; app f [x] [] >>= fun h => return h
def HmaModule (v : V) (d : Option V) (w : World) (s : S) (y : R V) : Prop := ∀ x, Arg d hmaNo x → Behind (HmaAttr v "new" w s) y fun f s => Called f [x] [] w s y fun h s => y = (.ok (h), s)
theorem hmaModule_iff {v d w s y} : HmaModule v d w s y ↔ Gives (hmaModule v d) w s y := by
  unfold HmaModule hmaModule; exact (one_iff fun _ => arg_iff).trans (behind_iff (fun _ => hmaAttr_iff) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure)
/-- A digest constructor is called, with data or without. -/
def hmaMake (c : HmaFn) (d : Option V) : L V := match c with | .given v => hmaGiven v d | .named t => hmaNamed t d | .module v => hmaModule v d
def HmaMake (c : HmaFn) (d : Option V) (w : World) (s : S) (y : R V) : Prop := match c with | .given v => HmaGiven v d w s y | .named t => HmaNamed t d w s y | .module v => HmaModule v d w s y
theorem hmaMake_iff {c d w s y} : HmaMake c d w s y ↔ Gives (hmaMake c d) w s y := by
  cases c <;> first | exact hmaGiven_iff | exact hmaNamed_iff | exact hmaModule_iff
/-- What is no text is no name. -/
def hmaText : V → Option T | .str t => some t | _ => none
/-- name.startswith(("shake", "SHAKE")) -/
def hmaSh (t : T) : Bool := (cs "shake").isPrefixOf t || (cs "SHAKE").isPrefixOf t
/-- :33-36 -/
def hmaName (h : V) : L Bool := do let n ← tryA h "name"; optL (n.bind hmaText) (fun t => (return hmaSh t)) (return false)
def HmaName (h : V) (w : World) (s : S) (y : R Bool) : Prop := Behind (TryA h "name" w s) y fun n s => (∀ t, (n.bind hmaText) = some t → y = (.ok (hmaSh t), s)) ∧ ((n.bind hmaText) = none → y = (.ok (false), s))
theorem hmaName_iff {h w s y} : HmaName h w s y ↔ Gives (hmaName h) w s y := by
  unfold HmaName hmaName; exact behind_iff (fun _ => tryA_iff) fun _ _ => optL_iff (fun _ => gives_pure) (gives_pure)
/-- `digest_like() if callable(digest_like) else digest_like.new()` (:33) -/
def hmaProbe (v : V) : L V := do let b ← hmaCallable v; if b = true then app v [] [] >>= fun h => return h else do let f ← hmaAttr v "new"; app f [] [] >>= fun h => return h
def HmaProbe (v : V) (w : World) (s : S) (y : R V) : Prop := Behind (HmaCallable v w s) y fun b s => (b = true → Called v [] [] w s y fun h s => y = (.ok (h), s)) ∧ (¬b = true → Behind (HmaAttr v "new" w s) y fun f s => Called f [] [] w s y fun h s => y = (.ok (h), s))
theorem hmaProbe_iff {v w s y} : HmaProbe v w s y ↔ Gives (hmaProbe v) w s y := by
  unfold HmaProbe hmaProbe; exact behind_iff (fun _ => hmaCallable_iff) fun _ _ => gives_if (step_iff (fun _ h => called_iff h) fun _ _ => gives_pure) (behind_iff (fun _ => hmaAttr_iff) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure)
/-- _is_shake_constructor(digest_like) of a value (:29-36) -/
def hmaShakeV (v : V) : L Bool := optL (hmaText v) (fun t => (return hmaSh t)) (do let h ← hmaProbe v; hmaName h >>= fun r => return r)
def HmaShakeV (v : V) (w : World) (s : S) (y : R Bool) : Prop := (∀ t, (hmaText v) = some t → y = (.ok (hmaSh t), s)) ∧ ((hmaText v) = none → Behind (HmaProbe v w s) y fun h s => Behind (HmaName h w s) y fun r s => y = (.ok (r), s))
theorem hmaShakeV_iff {v w s y} : HmaShakeV v w s y ↔ Gives (hmaShakeV v) w s y := by
  unfold HmaShakeV hmaShakeV; exact optL_iff (fun _ => gives_pure) (behind_iff (fun _ => hmaProbe_iff) fun _ _ => behind_iff (fun _ => hmaName_iff) fun _ _ => gives_pure)
/-- _is_shake_constructor(digest_like) of a digest_wrapper(), which can be called -/
def hmaShakeF (c : HmaFn) : L Bool := do let h ← hmaMake c none; hmaName h >>= fun r => return r
def HmaShakeF (c : HmaFn) (w : World) (s : S) (y : R Bool) : Prop := Behind (HmaMake c none w s) y fun h s => Behind (HmaName h w s) y fun r s => y = (.ok (r), s)
theorem hmaShakeF_iff {c w s y} : HmaShakeF c w s y ↔ Gives (hmaShakeF c) w s y := by
  unfold HmaShakeF hmaShakeF; exact behind_iff (fun _ => hmaMake_iff) fun _ _ => behind_iff (fun _ => hmaName_iff) fun _ _ => gives_pure
/-- _is_shake_constructor(digest_like) -/
def hmaShake (c : HmaFn) : L Bool := match c with | .given v => hmaShakeV v | c => hmaShakeF c
def HmaShake (c : HmaFn) (w : World) (s : S) (y : R Bool) : Prop := match c with | .given v => HmaShakeV v w s y | c => HmaShakeF c w s y
theorem hmaShake_iff {c w s y} : HmaShake c w s y ↔ Gives (hmaShake c) w s y := by
  cases c <;> first | exact hmaShakeV_iff | exact hmaShakeF_iff
/-- _get_digest_constructor(digest_like) (:39-49) -/
def hmaCons (v : V) : L HmaFn := do let b ← hmaCallable v; if b = true then return HmaFn.given v else optL (hmaText v) (fun t => (return HmaFn.named t)) (return HmaFn.module v)
def HmaCons (v : V) (w : World) (s : S) (y : R HmaFn) : Prop := Behind (HmaCallable v w s) y fun b s => (b = true → y = (.ok (HmaFn.given v), s)) ∧ (¬b = true → (∀ t, (hmaText v) = some t → y = (.ok (HmaFn.named t), s)) ∧ ((hmaText v) = none → y = (.ok (HmaFn.module v), s)))
theorem hmaCons_iff {v w s y} : HmaCons v w s y ↔ Gives (hmaCons v) w s y := by
  unfold HmaCons hmaCons; exact behind_iff (fun _ => hmaCallable_iff) fun _ _ => gives_if (gives_pure) (optL_iff (fun _ => gives_pure) (gives_pure))
/-- warnings.warn(m, RuntimeWarning, stacklevel=l) -/
def hmaWarn (m : T) (l : V) : L V := fn "warnings.warn" [V.str m, cls "RuntimeWarning"] [(cs "stacklevel", l)] >>= fun r => return r
def HmaWarn (m : T) (l : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "warnings.warn" [V.str m, cls "RuntimeWarning"] s [(cs "stacklevel", l)]) y fun r s => y = (.ok (r), s)
theorem hmaWarn_iff {m l w s y} : HmaWarn m l w s y ↔ Gives (hmaWarn m l) w s y := by
  unfold HmaWarn hmaWarn; exact step_iff (fun _ h => on_iff h) fun _ _ => gives_pure
structure HmaSz where
  obj : V
  dflt : V
  level : Option V := none
/-- _select_blocksize(obj, default, stacklevel=3) (:52-69) -/
def hmaSize (a : HmaSz) : L V := do let l := dflt a.level (.int 3); let h ← tryA a.obj "block_size"; optL h (fun _h => (do let b ← rd a.obj "block_size"; let r ← lift (ltZ b (.int 16)); let r ← lift (truthM r); if r = true then do let t ← lift (fmtA b); let u ← lift (fmtA a.dflt); let _ ← hmaWarn (cs "block_size of " ++ (t ++ (cs " seems too small; using our default of " ++ (u ++ cs ".")))) l; return a.dflt else return b)) (do let u ← lift (fmtA a.dflt); let _ ← hmaWarn (cs "No block_size attribute on given digest object; Assuming " ++ (u ++ cs ".")) l; return a.dflt)
def HmaSize (a : HmaSz) (w : World) (s : S) (y : R V) : Prop := ∀ l, Arg a.level (.int 3) l → Behind (TryA a.obj "block_size" w s) y fun h s => (∀ _h, h = some _h → ReadP a.obj "block_size" w s y fun b s => LtZ b (.int 16) w s y fun r s => Truth r w s y fun r s => (r = true → FmtA b w s y fun t s => FmtA a.dflt w s y fun u s => Behind (HmaWarn (cs "block_size of " ++ (t ++ (cs " seems too small; using our default of " ++ (u ++ cs ".")))) l w s) y fun _ s => y = (.ok (a.dflt), s)) ∧ (¬r = true → y = (.ok (b), s))) ∧ (h = none → FmtA a.dflt w s y fun u s => Behind (HmaWarn (cs "No block_size attribute on given digest object; Assuming " ++ (u ++ cs ".")) l w s) y fun _ s => y = (.ok (a.dflt), s))
theorem hmaSize_iff {a w s y} : HmaSize a w s y ↔ Gives (hmaSize a) w s y := by
  unfold HmaSize hmaSize; exact (one_iff fun _ => arg_iff).trans (behind_iff (fun _ => tryA_iff) fun _ _ => optL_iff (fun _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => ltZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => fmtA_iff h) fun _ _ => step_iff (fun _ h => fmtA_iff h) fun _ _ => behind_iff (fun _ => hmaWarn_iff) fun _ _ => gives_pure) (gives_pure)) (step_iff (fun _ h => fmtA_iff h) fun _ _ => behind_iff (fun _ => hmaWarn_iff) fun _ _ => gives_pure))
/-- kind gives the name of the class. `if not isinstance(key, (bytes, bytearray)): raise TypeError(...)` (:101-103, :277-279) -/
def hmaKey (kind : V → T) (k : V) : L V := do if (rawIn k).isSome = true then return V.none else do let r ← lift (repA (.str (kind k))); fail (typeX (cs "key: expected bytes or bytearray, but got " ++ r))
def HmaKey (kind : V → T) (k : V) (w : World) (s : S) (y : R V) : Prop := ((rawIn k).isSome = true → y = (.ok (V.none), s)) ∧ (¬((rawIn k).isSome = true) → RepW w y .whole (.str (kind k)) s fun r s => y = (.error (typeX (cs "key: expected bytes or bytearray, but got " ++ r)), s))
theorem hmaKey_iff {kind k w s y} : HmaKey kind k w s y ↔ Gives (hmaKey kind k) w s y := by
  unfold HmaKey hmaKey; exact gives_if (gives_pure) (step_iff (fun _ h => repW_iff h) fun _ _ => gives_raise)
structure HmaBy where
  self : V
  key : V
  msg : V := .none
  mod : V
structure HmaArgs where
  self : V
  key : V
  msg : Option V := none
  mod : Option V := none
/-- HMAC.__init__(self, key, msg=None, digestmod='') (:87-108) -/
def hmaInit (kind : V → T) (a : HmaArgs) : L V := do let m := dflt a.msg .none; let d := dflt a.mod (st ""); let _ ← hmaKey kind a.key; let b ← lift (truthM d); if b = true then do let _ ← me a.self "_HMAC__init" [a.key, m, d] []; return V.none else fail (typeX (cs "Missing required argument 'digestmod'."))
def HmaInit (kind : V → T) (a : HmaArgs) (w : World) (s : S) (y : R V) : Prop := ∀ m, Arg a.msg .none m → ∀ d, Arg a.mod (st "") d → Behind (HmaKey kind a.key w s) y fun _ s => Truth d w s y fun b s => (b = true → MethK a.self "_HMAC__init" [a.key, m, d] [] w s y fun _ s => y = (.ok (V.none), s)) ∧ (¬b = true → y = (.error (typeX (cs "Missing required argument 'digestmod'.")), s))
theorem hmaInit_iff {kind a w s y} : HmaInit kind a w s y ↔ Gives (hmaInit kind a) w s y := by
  unfold HmaInit hmaInit; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (behind_iff (fun _ => hmaKey_iff) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (gives_raise)))
/-- isinstance(digestmod, (str, _functype)), where _functype is the class of the functions of _hashlib -/
def hmaBuiltin (d : V) : L Bool := do if isObj d = true then askF "isinstance" [d, V.list [cls "str", cls "_functype"]] [] >>= fun b => return b else return (hmaText d).isSome
def HmaBuiltin (d : V) (w : World) (s : S) (y : R Bool) : Prop := (isObj d = true → Behind (AskF "isinstance" [d, V.list [cls "str", cls "_functype"]] [] w s) y fun b s => y = (.ok (b), s)) ∧ (¬(isObj d = true) → y = (.ok ((hmaText d).isSome), s))
theorem hmaBuiltin_iff {d w s y} : HmaBuiltin d w s y ↔ Gives (hmaBuiltin d) w s y := by
  unfold HmaBuiltin hmaBuiltin; exact gives_if (behind_iff (fun _ => askF_iff) fun _ _ => gives_pure) (gives_pure)
/-- self._init_old(key, msg, digestmod) (:123) -/
def hmaLast (a : HmaBy) : L V := do let _ ← me a.self "_init_old" [a.key, a.msg, a.mod] []; return V.none
def HmaLast (a : HmaBy) (w : World) (s : S) (y : R V) : Prop := MethK a.self "_init_old" [a.key, a.msg, a.mod] [] w s y fun _ s => y = (.ok (V.none), s)
theorem hmaLast_iff {a w s y} : HmaLast a w s y ↔ Gives (hmaLast a) w s y := by
  unfold HmaLast hmaLast; exact step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
/-- `try: self.n(key, msg, digestmod); return`, `except c: pass`: whether it returned -/
def hmaReturns (n : String) (c : List String) (a : HmaBy) : L Bool := do match ← tryL (α := V) (do let _ ← me a.self n [a.key, a.msg, a.mod] []; return V.none) c with | .inl _e => (return false) | .inr _v => (return true)
def HmaReturns (n : String) (c : List String) (a : HmaBy) (w : World) (s : S) (y : R Bool) : Prop := Caught (fun z' : R V => MethK a.self n [a.key, a.msg, a.mod] [] w s z' fun _ s => z' = (.ok (V.none), s)) c y (fun _e s => y = (.ok (false), s)) (fun _v s => y = (.ok (true), s))
theorem hmaReturns_iff {n c a w s y} : HmaReturns n c a w s y ↔ Gives (hmaReturns n c a) w s y := by
  unfold HmaReturns hmaReturns; exact caught_iff (fun _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (fun _ _ => gives_pure) (fun _ _ => gives_pure)
/-- :117-123 -/
def hmaSecond (g : HmaHas) (a : HmaBy) : L V := do if g.hacl = true ∧ (hmaText a.mod).isSome = true then do let b ← hmaReturns "_init_builtin_hmac" ["UnknownHashError"] a; if b = true then return V.none else hmaLast a >>= fun r => return r else hmaLast a >>= fun r => return r
def HmaSecond (g : HmaHas) (a : HmaBy) (w : World) (s : S) (y : R V) : Prop := (g.hacl = true ∧ (hmaText a.mod).isSome = true → Behind (HmaReturns "_init_builtin_hmac" ["UnknownHashError"] a w s) y fun b s => (b = true → y = (.ok (V.none), s)) ∧ (¬b = true → Behind (HmaLast a w s) y fun r s => y = (.ok (r), s))) ∧ (¬(g.hacl = true ∧ (hmaText a.mod).isSome = true) → Behind (HmaLast a w s) y fun r s => y = (.ok (r), s))
theorem hmaSecond_iff {g a w s y} : HmaSecond g a w s y ↔ Gives (hmaSecond g a) w s y := by
  unfold HmaSecond hmaSecond; exact gives_if (behind_iff (fun _ => hmaReturns_iff) fun _ _ => gives_if (gives_pure) (behind_iff (fun _ => hmaLast_iff) fun _ _ => gives_pure)) (behind_iff (fun _ => hmaLast_iff) fun _ _ => gives_pure)
/-- HMAC.__init(self, key, msg, digestmod) (:110-123) -/
def hmaPriv (g : HmaHas) (a : HmaBy) : L V := do if g.ossl = true then do let b ← hmaBuiltin a.mod; if b = true then do let b ← hmaReturns "_init_openssl_hmac" ["UnsupportedDigestmodError"] a; if b = true then return V.none else hmaSecond g a >>= fun r => return r else hmaSecond g a >>= fun r => return r else hmaSecond g a >>= fun r => return r
def HmaPriv (g : HmaHas) (a : HmaBy) (w : World) (s : S) (y : R V) : Prop := (g.ossl = true → Behind (HmaBuiltin a.mod w s) y fun b s => (b = true → Behind (HmaReturns "_init_openssl_hmac" ["UnsupportedDigestmodError"] a w s) y fun b s => (b = true → y = (.ok (V.none), s)) ∧ (¬b = true → Behind (HmaSecond g a w s) y fun r s => y = (.ok (r), s))) ∧ (¬b = true → Behind (HmaSecond g a w s) y fun r s => y = (.ok (r), s))) ∧ (¬g.ossl = true → Behind (HmaSecond g a w s) y fun r s => y = (.ok (r), s))
theorem hmaPriv_iff {g a w s y} : HmaPriv g a w s y ↔ Gives (hmaPriv g a) w s y := by
  unfold HmaPriv hmaPriv; exact gives_if (behind_iff (fun _ => hmaBuiltin_iff) fun _ _ => gives_if (behind_iff (fun _ => hmaReturns_iff) fun _ _ => gives_if (gives_pure) (behind_iff (fun _ => hmaSecond_iff) fun _ _ => gives_pure)) (behind_iff (fun _ => hmaSecond_iff) fun _ _ => gives_pure)) (behind_iff (fun _ => hmaSecond_iff) fun _ _ => gives_pure)
/-- _init_openssl_hmac(self, key, msg, digestmod) (:125-129), with f = _hashopenssl.hmac_new, and _init_builtin_hmac() (:133-137), with _hmac.new -/
def hmaInner (f : String) (a : HmaBy) : L V := do let h ← fn f [a.key, a.msg] [(cs "digestmod", a.mod)]; let _ ← sets a.self "_hmac" h; let _ ← sets a.self "_inner" V.none; let _ ← sets a.self "_outer" V.none; let h ← rd a.self "_hmac"; let n ← rd h "digest_size"; let _ ← sets a.self "digest_size" n; let h ← rd a.self "_hmac"; let n ← rd h "block_size"; let _ ← sets a.self "block_size" n; return V.none
def HmaInner (f : String) (a : HmaBy) (w : World) (s : S) (y : R V) : Prop := On (w.ask f [a.key, a.msg] s [(cs "digestmod", a.mod)]) y fun h s => Put a.self "_hmac" h w s y fun s => Put a.self "_inner" V.none w s y fun s => Put a.self "_outer" V.none w s y fun s => ReadP a.self "_hmac" w s y fun h s => ReadP h "digest_size" w s y fun n s => Put a.self "digest_size" n w s y fun s => ReadP a.self "_hmac" w s y fun h s => ReadP h "block_size" w s y fun n s => Put a.self "block_size" n w s y fun s => y = (.ok (V.none), s)
theorem hmaInner_iff {f a w s y} : HmaInner f a w s y ↔ Gives (hmaInner f a) w s y := by
  unfold HmaInner hmaInner; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure
/-- bytes or a bytearray, whose numbers are changed by f; the class stays. -/
def hmaMap (f : T → T) : V → V | .dict (.cons k (.cons (.str t) .nil)) => .dict (.cons k (.cons (.str (f t)) .nil)) | v => v
/-- What translate() makes of bytes, or of a text, whose characters from 256 on stay -/
def hmaXor (x : Nat) (t : T) : T := t.map fun c => if c < 256 then c ^^^ x else c
def hmaFill (n : Int) (t : T) : T := t ++ List.replicate (n - t.length).toNat 0
/-- `key.ljust(blocksize, b'\0')` -/
def hmaPad (k b : V) : L V := do if isObj k = true then me k "ljust" [b, bytesV [0]] [] >>= fun k => return k else do if (rawIn k).isSome ∨ kindName k = cs "str" then do let n ← lift (indexO b); if n < -9223372036854775808 ∨ 9223372036854775807 < n then fail (builtinX "OverflowError" ["ArithmeticError"] (cs "Python int too large to convert to C ssize_t")) else do if (rawIn k).isSome = true then return hmaMap (hmaFill n) k else fail (typeX (cs "The fill character must be a unicode character, not bytes")) else hmaAttr k "ljust" >>= fun f => return f
def HmaPad (k b : V) (w : World) (s : S) (y : R V) : Prop := (isObj k = true → MethK k "ljust" [b, bytesV [0]] [] w s y fun k s => y = (.ok (k), s)) ∧ (¬(isObj k = true) → ((rawIn k).isSome ∨ kindName k = cs "str" → IndexO b w s y fun n s => (n < -9223372036854775808 ∨ 9223372036854775807 < n → y = (.error (builtinX "OverflowError" ["ArithmeticError"] (cs "Python int too large to convert to C ssize_t")), s)) ∧ (¬(n < -9223372036854775808 ∨ 9223372036854775807 < n) → ((rawIn k).isSome = true → y = (.ok (hmaMap (hmaFill n) k), s)) ∧ (¬((rawIn k).isSome = true) → y = (.error (typeX (cs "The fill character must be a unicode character, not bytes")), s)))) ∧ (¬((rawIn k).isSome ∨ kindName k = cs "str") → Behind (HmaAttr k "ljust" w s) y fun f s => y = (.ok (f), s)))
theorem hmaPad_iff {k b w s y} : HmaPad k b w s y ↔ Gives (hmaPad k b) w s y := by
  unfold HmaPad hmaPad; exact gives_if (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (gives_if (step_iff (fun _ h => indexO_iff h) fun _ _ => gives_if (gives_raise) (gives_if (gives_pure) (gives_raise))) (behind_iff (fun _ => hmaAttr_iff) fun _ _ => gives_pure))
/-- `key.translate(table)`, where table has the numbers 0 to 255, each xor x -/
def hmaTrans (x : Nat) (k : V) : L V := do if isObj k = true then me k "translate" [bytesV ((List.range 256).map (· ^^^ x))] [] >>= fun k => return k else optL (hmaText k) (fun t => (return V.str (hmaXor x t))) (do if (rawIn k).isSome = true then return hmaMap (hmaXor x) k else hmaAttr k "translate" >>= fun f => return f)
def HmaTrans (x : Nat) (k : V) (w : World) (s : S) (y : R V) : Prop := (isObj k = true → MethK k "translate" [bytesV ((List.range 256).map (· ^^^ x))] [] w s y fun k s => y = (.ok (k), s)) ∧ (¬(isObj k = true) → (∀ t, (hmaText k) = some t → y = (.ok (V.str (hmaXor x t)), s)) ∧ ((hmaText k) = none → ((rawIn k).isSome = true → y = (.ok (hmaMap (hmaXor x) k), s)) ∧ (¬((rawIn k).isSome = true) → Behind (HmaAttr k "translate" w s) y fun f s => y = (.ok (f), s))))
theorem hmaTrans_iff {x k w s y} : HmaTrans x k w s y ↔ Gives (hmaTrans x k) w s y := by
  unfold HmaTrans hmaTrans; exact gives_if (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (optL_iff (fun _ => gives_pure) (gives_if (gives_pure) (behind_iff (fun _ => hmaAttr_iff) fun _ _ => gives_pure)))
/-- `if len(key) > blocksize: key = digest_cons(key).digest()` (:150-151, :285-286) -/
def hmaShort (c : HmaFn) (k b : V) : L V := do let n ← lift (lenZ k); let r ← lift (gtZ (.int n) b); let r ← lift (truthM r); if r = true then do let h ← hmaMake c (some k); me h "digest" [] [] >>= fun k => return k else return k
def HmaShort (c : HmaFn) (k b : V) (w : World) (s : S) (y : R V) : Prop := LenZ k w s y fun n s => GtZ (.int n) b w s y fun r s => Truth r w s y fun r s => (r = true → Behind (HmaMake c (some k) w s) y fun h s => MethK h "digest" [] [] w s y fun k s => y = (.ok (k), s)) ∧ (¬r = true → y = (.ok (k), s))
theorem hmaShort_iff {c k b w s y} : HmaShort c k b w s y ↔ Gives (hmaShort c k b) w s y := by
  unfold HmaShort hmaShort; exact step_iff (fun _ h => lenZ_iff h) fun _ _ => step_iff (fun _ h => gtZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (behind_iff (fun _ => hmaMake_iff) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (gives_pure)
/-- `h.update(key.translate(table))`: the method is looked up before its argument is made. -/
def hmaPour (h : V) (x : Nat) (k : V) : L V := do let f ← hmaAttr h "update"; let t ← hmaTrans x k; let _ ← app f [t] []; return V.none
def HmaPour (h : V) (x : Nat) (k : V) (w : World) (s : S) (y : R V) : Prop := Behind (HmaAttr h "update" w s) y fun f s => Behind (HmaTrans x k w s) y fun t s => Called f [t] [] w s y fun _ s => y = (.ok (V.none), s)
theorem hmaPour_iff {h x k w s y} : HmaPour h x k w s y ↔ Gives (hmaPour h x k) w s y := by
  unfold HmaPour hmaPour; exact behind_iff (fun _ => hmaAttr_iff) fun _ _ => behind_iff (fun _ => hmaTrans_iff) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure
/-- `self._outer.update(key.translate(trans_5C))`, and with _inner -/
def hmaFeed (o : V) (n : String) (x : Nat) (k : V) : L V := do let h ← rd o n; let _ ← hmaPour h x k; return V.none
def HmaFeed (o : V) (n : String) (x : Nat) (k : V) (w : World) (s : S) (y : R V) : Prop := ReadP o n w s y fun h s => Behind (HmaPour h x k w s) y fun _ s => y = (.ok (V.none), s)
theorem hmaFeed_iff {o n x k w s y} : HmaFeed o n x k w s y ↔ Gives (hmaFeed o n x k) w s y := by
  unfold HmaFeed hmaFeed; exact step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => hmaPour_iff) fun _ _ => gives_pure
/-- `raise ValueError(f"unsupported hash algorithm {digestmod}")` -/
def hmaRefuse (d : V) : L V := do let t ← lift (fmtA d); fail (valueX (cs "unsupported hash algorithm " ++ t))
def HmaRefuse (d : V) (w : World) (s : S) (y : R V) : Prop := FmtA d w s y fun t s => y = (.error (valueX (cs "unsupported hash algorithm " ++ t)), s)
theorem hmaRefuse_iff {d w s y} : HmaRefuse d w s y ↔ Gives (hmaRefuse d) w s y := by
  unfold HmaRefuse hmaRefuse; exact step_iff (fun _ h => fmtA_iff h) fun _ _ => gives_raise
/-- _init_old(self, key, msg, digestmod) (:139-159) -/
def hmaOld (a : HmaBy) : L V := do let c ← hmaCons a.mod; let b ← hmaShake c; if b = true then hmaRefuse a.mod >>= fun r => return r else do let _ ← sets a.self "_hmac" V.none; let h ← hmaMake c none; let _ ← sets a.self "_outer" h; let h ← hmaMake c none; let _ ← sets a.self "_inner" h; let h ← rd a.self "_inner"; let n ← rd h "digest_size"; let _ ← sets a.self "digest_size" n; let h ← rd a.self "_inner"; let d ← rd a.self "blocksize"; let b ← hmaSize ⟨h, d, none⟩; let k ← hmaShort c a.key b; let _ ← sets a.self "block_size" b; let k ← hmaPad k b; let _ ← hmaFeed a.self "_outer" 0x5C k; let _ ← hmaFeed a.self "_inner" 0x36 k; if a.msg = .none then return V.none else do let _ ← me a.self "update" [a.msg] []; return V.none
def HmaOld (a : HmaBy) (w : World) (s : S) (y : R V) : Prop := Behind (HmaCons a.mod w s) y fun c s => Behind (HmaShake c w s) y fun b s => (b = true → Behind (HmaRefuse a.mod w s) y fun r s => y = (.ok (r), s)) ∧ (¬b = true → Put a.self "_hmac" V.none w s y fun s => Behind (HmaMake c none w s) y fun h s => Put a.self "_outer" h w s y fun s => Behind (HmaMake c none w s) y fun h s => Put a.self "_inner" h w s y fun s => ReadP a.self "_inner" w s y fun h s => ReadP h "digest_size" w s y fun n s => Put a.self "digest_size" n w s y fun s => ReadP a.self "_inner" w s y fun h s => ReadP a.self "blocksize" w s y fun d s => Behind (HmaSize ⟨h, d, none⟩ w s) y fun b s => Behind (HmaShort c a.key b w s) y fun k s => Put a.self "block_size" b w s y fun s => Behind (HmaPad k b w s) y fun k s => Behind (HmaFeed a.self "_outer" 0x5C k w s) y fun _ s => Behind (HmaFeed a.self "_inner" 0x36 k w s) y fun _ s => (a.msg = .none → y = (.ok (V.none), s)) ∧ (¬a.msg = .none → MethK a.self "update" [a.msg] [] w s y fun _ s => y = (.ok (V.none), s)))
theorem hmaOld_iff {a w s y} : HmaOld a w s y ↔ Gives (hmaOld a) w s y := by
  unfold HmaOld hmaOld; exact behind_iff (fun _ => hmaCons_iff) fun _ _ => behind_iff (fun _ => hmaShake_iff) fun _ _ => gives_if (behind_iff (fun _ => hmaRefuse_iff) fun _ _ => gives_pure) (step_iff (fun _ h => put_iff h) fun _ _ => behind_iff (fun _ => hmaMake_iff) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => behind_iff (fun _ => hmaMake_iff) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => hmaSize_iff) fun _ _ => behind_iff (fun _ => hmaShort_iff) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => behind_iff (fun _ => hmaPad_iff) fun _ _ => behind_iff (fun _ => hmaFeed_iff) fun _ _ => behind_iff (fun _ => hmaFeed_iff) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure))
/-- name (:161-166) -/
def hmaTitle (o : V) : L V := do let h ← rd o "_hmac"; let b ← lift (truthM h); if b = true then do let h ← rd o "_hmac"; rd h "name" >>= fun n => return n else do let h ← rd o "_inner"; let n ← rd h "name"; let t ← lift (fmtA n); return .str (cs "hmac-" ++ t)
def HmaTitle (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_hmac" w s y fun h s => Truth h w s y fun b s => (b = true → ReadP o "_hmac" w s y fun h s => ReadP h "name" w s y fun n s => y = (.ok (n), s)) ∧ (¬b = true → ReadP o "_inner" w s y fun h s => ReadP h "name" w s y fun n s => FmtA n w s y fun t s => y = (.ok (.str (cs "hmac-" ++ t)), s))
theorem hmaTitle_iff {o w s y} : HmaTitle o w s y ↔ Gives (hmaTitle o) w s y := by
  unfold HmaTitle hmaTitle; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => fmtA_iff h) fun _ _ => gives_pure)
/-- `self._hmac or self._inner` -/
def hmaInst (o : V) : L V := do let h ← rd o "_hmac"; let b ← lift (truthM h); if b = true then return h else rd o "_inner" >>= fun h => return h
def HmaInst (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_hmac" w s y fun h s => Truth h w s y fun b s => (b = true → y = (.ok (h), s)) ∧ (¬b = true → ReadP o "_inner" w s y fun h s => y = (.ok (h), s))
theorem hmaInst_iff {o w s y} : HmaInst o w s y ↔ Gives (hmaInst o) w s y := by
  unfold HmaInst hmaInst; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => gives_pure)
/-- update(self, msg) (:168-171) -/
def hmaUpdate (a : V × V) : L V := do let h ← hmaInst a.1; let _ ← me h "update" [a.2] []; return V.none
def HmaUpdate (a : V × V) (w : World) (s : S) (y : R V) : Prop := Behind (HmaInst a.1 w s) y fun h s => MethK h "update" [a.2] [] w s y fun _ s => y = (.ok (V.none), s)
theorem hmaUpdate_iff {a w s y} : HmaUpdate a w s y ↔ Gives (hmaUpdate a) w s y := by
  unfold HmaUpdate hmaUpdate; exact behind_iff (fun _ => hmaInst_iff) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
/-- `other.n = self.n.copy()` -/
def hmaTwin (o p : V) (n : String) : L V := do let h ← rd o n; let h ← me h "copy" [] []; let _ ← sets p n h; return V.none
def HmaTwin (o p : V) (n : String) (w : World) (s : S) (y : R V) : Prop := ReadP o n w s y fun h s => MethK h "copy" [] [] w s y fun h s => Put p n h w s y fun s => y = (.ok (V.none), s)
theorem hmaTwin_iff {o p n w s y} : HmaTwin o p n w s y ↔ Gives (hmaTwin o p n) w s y := by
  unfold HmaTwin hmaTwin; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure
/-- copy(self) (:173-189) -/
def hmaCopy (o : V) : L V := do let c ← rd o "__class__"; let f ← rd c "__new__"; let d ← rd o "__class__"; let p ← app f [d] []; let n ← rd o "digest_size"; let _ ← sets p "digest_size" n; let n ← rd o "block_size"; let _ ← sets p "block_size" n; let h ← rd o "_hmac"; let b ← lift (truthM h); if b = true then do let _ ← hmaTwin o p "_hmac"; let _ ← sets p "_inner" V.none; let _ ← sets p "_outer" V.none; return p else do let _ ← sets p "_hmac" V.none; let _ ← hmaTwin o p "_inner"; let _ ← hmaTwin o p "_outer"; return p
def HmaCopy (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "__class__" w s y fun c s => ReadP c "__new__" w s y fun f s => ReadP o "__class__" w s y fun d s => Called f [d] [] w s y fun p s => ReadP o "digest_size" w s y fun n s => Put p "digest_size" n w s y fun s => ReadP o "block_size" w s y fun n s => Put p "block_size" n w s y fun s => ReadP o "_hmac" w s y fun h s => Truth h w s y fun b s => (b = true → Behind (HmaTwin o p "_hmac" w s) y fun _ s => Put p "_inner" V.none w s y fun s => Put p "_outer" V.none w s y fun s => y = (.ok (p), s)) ∧ (¬b = true → Put p "_hmac" V.none w s y fun s => Behind (HmaTwin o p "_inner" w s) y fun _ s => Behind (HmaTwin o p "_outer" w s) y fun _ s => y = (.ok (p), s))
theorem hmaCopy_iff {o w s y} : HmaCopy o w s y ↔ Gives (hmaCopy o) w s y := by
  unfold HmaCopy hmaCopy; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (behind_iff (fun _ => hmaTwin_iff) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure) (step_iff (fun _ h => put_iff h) fun _ _ => behind_iff (fun _ => hmaTwin_iff) fun _ _ => behind_iff (fun _ => hmaTwin_iff) fun _ _ => gives_pure)
/-- _current(self) (:191-201) -/
def hmaCurrent (o : V) : L V := do let h ← rd o "_hmac"; let b ← lift (truthM h); if b = true then rd o "_hmac" >>= fun h => return h else do let h ← rd o "_outer"; let h ← me h "copy" [] []; let f ← hmaAttr h "update"; let i ← rd o "_inner"; let d ← me i "digest" [] []; let _ ← app f [d] []; return h
def HmaCurrent (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_hmac" w s y fun h s => Truth h w s y fun b s => (b = true → ReadP o "_hmac" w s y fun h s => y = (.ok (h), s)) ∧ (¬b = true → ReadP o "_outer" w s y fun h s => MethK h "copy" [] [] w s y fun h s => Behind (HmaAttr h "update" w s) y fun f s => ReadP o "_inner" w s y fun i s => MethK i "digest" [] [] w s y fun d s => Called f [d] [] w s y fun _ s => y = (.ok (h), s))
theorem hmaCurrent_iff {o w s y} : HmaCurrent o w s y ↔ Gives (hmaCurrent o) w s y := by
  unfold HmaCurrent hmaCurrent; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => behind_iff (fun _ => hmaAttr_iff) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure)
/-- digest(self) (:203-211) and hexdigest(self) (:213-217) -/
def hmaDigest (n : String) (o : V) : L V := do let h ← me o "_current" [] []; me h n [] [] >>= fun d => return d
def HmaDigest (n : String) (o : V) (w : World) (s : S) (y : R V) : Prop := MethK o "_current" [] [] w s y fun h s => MethK h n [] [] w s y fun d s => y = (.ok (d), s)
theorem hmaDigest_iff {n o w s y} : HmaDigest n o w s y ↔ Gives (hmaDigest n o) w s y := by
  unfold HmaDigest hmaDigest; exact step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
structure HmaMake3 where
  key : V
  msg : Option V := none
  mod : Option V := none
/-- new(key, msg=None, digestmod='') (:220-237) -/
def hmaNew (a : HmaMake3) : L V := do let m := dflt a.msg .none; let d := dflt a.mod (st ""); fn "HMAC" [a.key, m, d] [] >>= fun h => return h
def HmaNew (a : HmaMake3) (w : World) (s : S) (y : R V) : Prop := ∀ m, Arg a.msg .none m → ∀ d, Arg a.mod (st "") d → On (w.ask "HMAC" [a.key, m, d] s []) y fun h s => y = (.ok (h), s)
theorem hmaNew_iff {a w s y} : HmaNew a w s y ↔ Gives (hmaNew a) w s y := by
  unfold HmaNew hmaNew; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure))
/-- `return _compute_digest_fallback(key, msg, digest)` -/
def hmaFall (k m d : V) (h : Names) : L V := fn "_compute_digest_fallback" [k, m, d] h >>= fun r => return r
def HmaFall (k m d : V) (h : Names) (w : World) (s : S) (y : R V) : Prop := On (w.ask "_compute_digest_fallback" [k, m, d] s h) y fun r s => y = (.ok (r), s)
theorem hmaFall_iff {k m d h w s y} : HmaFall k m d h w s y ↔ Gives (hmaFall k m d h) w s y := by
  unfold HmaFall hmaFall; exact step_iff (fun _ h => on_iff h) fun _ _ => gives_pure
/-- :264-271 -/
def hmaHacl (k m d : V) : L (Option V) := do match ← tryL (α := V) (fn "_hmac.compute_digest" [k, m, d] [] >>= fun r => return r) ["OverflowError", "UnknownHashError"] with | .inl _e => (return none) | .inr r => (return some r)
def HmaHacl (k m d : V) (w : World) (s : S) (y : R (Option V)) : Prop := Caught (fun z' : R V => On (w.ask "_hmac.compute_digest" [k, m, d] s []) z' fun r s => z' = (.ok (r), s)) ["OverflowError", "UnknownHashError"] y (fun _e s => y = (.ok (none), s)) (fun r s => y = (.ok (some r), s))
theorem hmaHacl_iff {k m d w s y} : HmaHacl k m d w s y ↔ Gives (hmaHacl k m d) w s y := by
  unfold HmaHacl hmaHacl; exact caught_iff (fun _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (fun _ _ => gives_pure) (fun _ _ => gives_pure)
/-- :250-260; the fallback is called while the OverflowError is handled. -/
def hmaOssl (k m d : V) : L (Option V) := do match ← tryL (α := V) (fn "_hashopenssl.hmac_digest" [k, m, d] [] >>= fun r => return r) ["OverflowError", "UnsupportedDigestmodError"] with | .inl e => (do if e.is "OverflowError" = true then do let r ← hmaFall k m d (handling e); return some r else return none) | .inr r => (return some r)
def HmaOssl (k m d : V) (w : World) (s : S) (y : R (Option V)) : Prop := Caught (fun z' : R V => On (w.ask "_hashopenssl.hmac_digest" [k, m, d] s []) z' fun r s => z' = (.ok (r), s)) ["OverflowError", "UnsupportedDigestmodError"] y (fun e s => (e.is "OverflowError" = true → Behind (HmaFall k m d (handling e) w s) y fun r s => y = (.ok (some r), s)) ∧ (¬(e.is "OverflowError" = true) → y = (.ok (none), s))) (fun r s => y = (.ok (some r), s))
theorem hmaOssl_iff {k m d w s y} : HmaOssl k m d w s y ↔ Gives (hmaOssl k m d) w s y := by
  unfold HmaOssl hmaOssl; exact caught_iff (fun _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (fun _ _ => gives_if (behind_iff (fun _ => hmaFall_iff) fun _ _ => gives_pure) (gives_pure)) (fun _ _ => gives_pure)
/-- :262-273 -/
def hmaOne2 (g : HmaHas) (k m d : V) : L V := do if g.hacl = true ∧ (hmaText d).isSome = true then do let r ← hmaHacl k m d; optL r (fun v => (return v)) (hmaFall k m d [] >>= fun r => return r) else hmaFall k m d [] >>= fun r => return r
def HmaOne2 (g : HmaHas) (k m d : V) (w : World) (s : S) (y : R V) : Prop := (g.hacl = true ∧ (hmaText d).isSome = true → Behind (HmaHacl k m d w s) y fun r s => (∀ v, r = some v → y = (.ok (v), s)) ∧ (r = none → Behind (HmaFall k m d [] w s) y fun r s => y = (.ok (r), s))) ∧ (¬(g.hacl = true ∧ (hmaText d).isSome = true) → Behind (HmaFall k m d [] w s) y fun r s => y = (.ok (r), s))
theorem hmaOne2_iff {g k m d w s y} : HmaOne2 g k m d w s y ↔ Gives (hmaOne2 g k m d) w s y := by
  unfold HmaOne2 hmaOne2; exact gives_if (behind_iff (fun _ => hmaHacl_iff) fun _ _ => optL_iff (fun _ => gives_pure) (behind_iff (fun _ => hmaFall_iff) fun _ _ => gives_pure)) (behind_iff (fun _ => hmaFall_iff) fun _ _ => gives_pure)
/-- digest(key, msg, digest) (:240-273) -/
def hmaOne (g : HmaHas) (a : V × V × V) : L V := do if g.ossl = true then do let b ← hmaBuiltin a.2.2; if b = true then do let r ← hmaOssl a.1 a.2.1 a.2.2; optL r (fun v => (return v)) (hmaOne2 g a.1 a.2.1 a.2.2 >>= fun r => return r) else hmaOne2 g a.1 a.2.1 a.2.2 >>= fun r => return r else hmaOne2 g a.1 a.2.1 a.2.2 >>= fun r => return r
def HmaOne (g : HmaHas) (a : V × V × V) (w : World) (s : S) (y : R V) : Prop := (g.ossl = true → Behind (HmaBuiltin a.2.2 w s) y fun b s => (b = true → Behind (HmaOssl a.1 a.2.1 a.2.2 w s) y fun r s => (∀ v, r = some v → y = (.ok (v), s)) ∧ (r = none → Behind (HmaOne2 g a.1 a.2.1 a.2.2 w s) y fun r s => y = (.ok (r), s))) ∧ (¬b = true → Behind (HmaOne2 g a.1 a.2.1 a.2.2 w s) y fun r s => y = (.ok (r), s))) ∧ (¬g.ossl = true → Behind (HmaOne2 g a.1 a.2.1 a.2.2 w s) y fun r s => y = (.ok (r), s))
theorem hmaOne_iff {g a w s y} : HmaOne g a w s y ↔ Gives (hmaOne g a) w s y := by
  unfold HmaOne hmaOne; exact gives_if (behind_iff (fun _ => hmaBuiltin_iff) fun _ _ => gives_if (behind_iff (fun _ => hmaOssl_iff) fun _ _ => optL_iff (fun _ => gives_pure) (behind_iff (fun _ => hmaOne2_iff) fun _ _ => gives_pure)) (behind_iff (fun _ => hmaOne2_iff) fun _ _ => gives_pure)) (behind_iff (fun _ => hmaOne2_iff) fun _ _ => gives_pure)
/-- _compute_digest_fallback(key, msg, digest) (:276-293) -/
def hmaWhole (kind : V → T) (a : V × V × V) : L V := do let _ ← hmaKey kind a.1; let c ← hmaCons a.2.2; let b ← hmaShake c; if b = true then hmaRefuse a.2.2 >>= fun r => return r else do let i ← hmaMake c none; let o ← hmaMake c none; let b ← hmaSize ⟨i, .int 64, none⟩; let k ← hmaShort c a.1 b; let k ← hmaPad k b; let _ ← hmaPour i 0x36 k; let _ ← hmaPour o 0x5C k; let _ ← me i "update" [a.2.1] []; let f ← hmaAttr o "update"; let d ← me i "digest" [] []; let _ ← app f [d] []; me o "digest" [] [] >>= fun d => return d
def HmaWhole (kind : V → T) (a : V × V × V) (w : World) (s : S) (y : R V) : Prop := Behind (HmaKey kind a.1 w s) y fun _ s => Behind (HmaCons a.2.2 w s) y fun c s => Behind (HmaShake c w s) y fun b s => (b = true → Behind (HmaRefuse a.2.2 w s) y fun r s => y = (.ok (r), s)) ∧ (¬b = true → Behind (HmaMake c none w s) y fun i s => Behind (HmaMake c none w s) y fun o s => Behind (HmaSize ⟨i, .int 64, none⟩ w s) y fun b s => Behind (HmaShort c a.1 b w s) y fun k s => Behind (HmaPad k b w s) y fun k s => Behind (HmaPour i 0x36 k w s) y fun _ s => Behind (HmaPour o 0x5C k w s) y fun _ s => MethK i "update" [a.2.1] [] w s y fun _ s => Behind (HmaAttr o "update" w s) y fun f s => MethK i "digest" [] [] w s y fun d s => Called f [d] [] w s y fun _ s => MethK o "digest" [] [] w s y fun d s => y = (.ok (d), s))
theorem hmaWhole_iff {kind a w s y} : HmaWhole kind a w s y ↔ Gives (hmaWhole kind a) w s y := by
  unfold HmaWhole hmaWhole; exact behind_iff (fun _ => hmaKey_iff) fun _ _ => behind_iff (fun _ => hmaCons_iff) fun _ _ => behind_iff (fun _ => hmaShake_iff) fun _ _ => gives_if (behind_iff (fun _ => hmaRefuse_iff) fun _ _ => gives_pure) (behind_iff (fun _ => hmaMake_iff) fun _ _ => behind_iff (fun _ => hmaMake_iff) fun _ _ => behind_iff (fun _ => hmaSize_iff) fun _ _ => behind_iff (fun _ => hmaShort_iff) fun _ _ => behind_iff (fun _ => hmaPad_iff) fun _ _ => behind_iff (fun _ => hmaPour_iff) fun _ _ => behind_iff (fun _ => hmaPour_iff) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => behind_iff (fun _ => hmaAttr_iff) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

