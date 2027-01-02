import PyLean.TextLibs.Hsl.Model
import PyLean.TextLibs.Sbi.Model
import PyLean.TextLibs.Lcl.Model
import PyLean.TextLibs.Scm.Model

/-! Lib/concurrent/interpreters/_crossinterp.py, CPython 3.15.2: the mirrors with their laws. The line numbers are those of this file. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- classonly.__init__(self, value) (:15-18) -/
def cipInit (o v : V) : L V := do let _ ← sets o "value" v; let m ← fn "classmethod" [v] []; let g ← rd m "__get__"; let _ ← sets o "getter" g; let _ ← sets o "name" .none; return V.none
def CipInit (o v : V) (w : World) (s : S) (y : R V) : Prop := Put o "value" v w s y fun s => On (w.ask "classmethod" [v] s []) y fun m s => ReadP m "__get__" w s y fun g s => Put o "getter" g w s y fun s => Put o "name" .none w s y fun s => y = (.ok (V.none), s)
theorem cipInit_iff {o v w s y} : CipInit o v w s y ↔ Gives (cipInit o v) w s y := by
  unfold CipInit cipInit; exact step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure
/-- classonly.__set_name__(self, cls, name) (:20-23), which does not look at cls -/
def cipName (o n : V) : L V := do let m ← rd o "name"; if m = .none then do let _ ← sets o "name" n; return V.none else fail (typeX (cs "already used"))
def CipName (o n : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "name" w s y fun m s => (m = .none → Put o "name" n w s y fun s => y = (.ok (V.none), s)) ∧ (¬m = .none → y = (.error (typeX (cs "already used")), s))
theorem cipName_iff {o n w s y} : CipName o n w s y ↔ Gives (cipName o n) w s y := by
  unfold CipName cipName; exact step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (step_iff (fun _ h => put_iff h) fun _ _ => gives_pure) (gives_raise)
/-- classonly.__get__(self, obj, cls) (:25-29), where a is self and obj -/
def cipGet (a : V × V) (c : V) : L V := do if a.2 = .none then me a.1 "getter" [.none, c] [] >>= fun r => return r else do let n ← rd a.1 "name"; optL (hmaText n) (fun t => (fail (builtinX "AttributeError" [] t))) (do if n = .none then fail (builtinX "AttributeError" [] (cs "None")) else fail badShape)
def CipGet (a : V × V) (c : V) (w : World) (s : S) (y : R V) : Prop := (a.2 = .none → MethK a.1 "getter" [.none, c] [] w s y fun r s => y = (.ok (r), s)) ∧ (¬a.2 = .none → ReadP a.1 "name" w s y fun n s => (∀ t, (hmaText n) = some t → y = (.error (builtinX "AttributeError" [] t), s)) ∧ ((hmaText n) = none → (n = .none → y = (.error (builtinX "AttributeError" [] (cs "None")), s)) ∧ (¬n = .none → y = (.error badShape, s))))
theorem cipGet_iff {a c w s y} : CipGet a c w s y ↔ Gives (cipGet a c) w s y := by
  unfold CipGet cipGet; exact gives_if (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => optL_iff (fun _ => gives_raise) (gives_if (gives_raise) (gives_raise)))
/-- KIND in the TypeError of str.replace(): the name of the type of q, of which at most 50 bytes of UTF-8 stand in the text -/
def cipKind (ty : V → T) (q : V) : T := if q = .none then cs "None" else Ut.cutB 50 (ty q)
/-- v.replace(p, q) for a text p that is not empty; ty gives the name of the type -/
def cipChange (ty : V → T) (v p q : V) : L V := optL (hmaText v) (fun t => (optL (hmaText q) (fun u => (return .str (scmSwap (clzName p) u 0 t))) (fail (typeX (cs "replace() argument 2 must be str, not " ++ cipKind ty q))))) (do if isObj v = true then me v "replace" [p, q] [] >>= fun r => return r else do if (bytesIn v).isSome = true then fail (typeX (cs "a bytes-like object is required, not 'str'")) else fail (builtinX "AttributeError" [] (cs "'" ++ kindName v ++ cs "' object has no attribute 'replace'")))
def CipChange (ty : V → T) (v p q : V) (w : World) (s : S) (y : R V) : Prop := (∀ t, (hmaText v) = some t → (∀ u, (hmaText q) = some u → y = (.ok (.str (scmSwap (clzName p) u 0 t)), s)) ∧ ((hmaText q) = none → y = (.error (typeX (cs "replace() argument 2 must be str, not " ++ cipKind ty q)), s))) ∧ ((hmaText v) = none → (isObj v = true → MethK v "replace" [p, q] [] w s y fun r s => y = (.ok (r), s)) ∧ (¬(isObj v = true) → ((bytesIn v).isSome = true → y = (.error (typeX (cs "a bytes-like object is required, not 'str'")), s)) ∧ (¬((bytesIn v).isSome = true) → y = (.error (builtinX "AttributeError" [] (cs "'" ++ kindName v ++ cs "' object has no attribute 'replace'")), s))))
theorem cipChange_iff {ty v p q w s y} : CipChange ty v p q w s y ↔ Gives (cipChange ty v p q) w s y := by
  unfold CipChange cipChange; exact optL_iff (fun _ => optL_iff (fun _ => gives_pure) (gives_raise)) (gives_if (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (gives_if (gives_raise) (gives_raise)))
/-- bytes.capitalize() -/
def cipCap : T → T | [] => [] | c :: r => (if 97 ≤ c ∧ c ≤ 122 then c - 32 else c) :: r.map fun c => if 65 ≤ c ∧ c ≤ 90 then c + 32 else c
/-- v.capitalize() -/
def cipUpper (v : V) : L V := optL (hmaText v) (fun t => (return .str (match UnicodeObj.unicodeCapitalize t with | .ok u => u | .error _ => t))) (do if isObj v = true then me v "capitalize" [] [] >>= fun r => return r else optL (bytesIn v) (fun b => (return bytesV (cipCap b))) (fail (builtinX "AttributeError" [] (cs "'" ++ kindName v ++ cs "' object has no attribute 'capitalize'"))))
def CipUpper (v : V) (w : World) (s : S) (y : R V) : Prop := (∀ t, (hmaText v) = some t → y = (.ok (.str (match UnicodeObj.unicodeCapitalize t with | .ok u => u | .error _ => t)), s)) ∧ ((hmaText v) = none → (isObj v = true → MethK v "capitalize" [] [] w s y fun r s => y = (.ok (r), s)) ∧ (¬(isObj v = true) → (∀ b, (bytesIn v) = some b → y = (.ok (bytesV (cipCap b)), s)) ∧ ((bytesIn v) = none → y = (.error (builtinX "AttributeError" [] (cs "'" ++ kindName v ++ cs "' object has no attribute 'capitalize'")), s))))
theorem cipUpper_iff {v w s y} : CipUpper v w s y ↔ Gives (cipUpper v) w s y := by
  unfold CipUpper cipUpper; exact optL_iff (fun _ => gives_pure) (gives_if (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (optL_iff (fun _ => gives_pure) (gives_raise)))
/-- :44-50, where d is cls.__doc__ -/
def cipDoc (ty : V → T) (d k : V) : L V := do let b ← lift (truthM d); if b = true then do let d ← cipChange ty d (st "cross-interpreter container") k; cipChange ty d (st "cross-interpreter") k >>= fun d => return d else return d
def CipDoc (ty : V → T) (d k : V) (w : World) (s : S) (y : R V) : Prop := Truth d w s y fun b s => (b = true → Behind (CipChange ty d (st "cross-interpreter container") k w s) y fun d s => Behind (CipChange ty d (st "cross-interpreter") k w s) y fun d s => y = (.ok (d), s)) ∧ (¬b = true → y = (.ok (d), s))
theorem cipDoc_iff {ty d k w s y} : CipDoc ty d k w s y ↔ Gives (cipDoc ty d k) w s y := by
  unfold CipDoc cipDoc; exact step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (behind_iff (fun _ => cipChange_iff) fun _ _ => behind_iff (fun _ => cipChange_iff) fun _ _ => gives_pure) (gives_pure)
/-- UnboundItem.singleton(cls, kind, module, name='UNBOUND') (:42-59) -/
def cipMake (ty : V → T) (c k m : V) (name : Option V) : L V := do let n := dflt name (st "UNBOUND"); let d ← rd c "__doc__"; let d ← cipDoc ty d k; let u ← cipUpper k; let u ← lift (fmtA u); let q ← fn "type" [.str (cs "Unbound" ++ u ++ cs "Item"), V.list [c], dictOf [(st "_MODULE", m), (st "_NAME", n), (st "__doc__", d)]] []; fn "object.__new__" [q] [] >>= fun r => return r
def CipMake (ty : V → T) (c k m : V) (name : Option V) (w : World) (s : S) (y : R V) : Prop := ∀ n, Arg name (st "UNBOUND") n → ReadP c "__doc__" w s y fun d s => Behind (CipDoc ty d k w s) y fun d s => Behind (CipUpper k w s) y fun u s => FmtA u w s y fun u s => On (w.ask "type" [.str (cs "Unbound" ++ u ++ cs "Item"), V.list [c], dictOf [(st "_MODULE", m), (st "_NAME", n), (st "__doc__", d)]] s []) y fun q s => On (w.ask "object.__new__" [q] s []) y fun r s => y = (.ok (r), s)
theorem cipMake_iff {ty c k m name w s y} : CipMake ty c k m name w s y ↔ Gives (cipMake ty c k m name) w s y := by
  unfold CipMake cipMake; exact (one_iff fun _ => arg_iff).trans (step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => cipDoc_iff) fun _ _ => behind_iff (fun _ => cipUpper_iff) fun _ _ => step_iff (fun _ h => fmtA_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure)
/-- f'{o._MODULE}.{o._NAME}' -/
def cipPath (o : V) : L T := do let m ← rd o "_MODULE"; let m ← lift (fmtA m); let n ← rd o "_NAME"; let n ← lift (fmtA n); return (m ++ cs "." ++ n)
def CipPath (o : V) (w : World) (s : S) (y : R T) : Prop := ReadP o "_MODULE" w s y fun m s => FmtA m w s y fun m s => ReadP o "_NAME" w s y fun n s => FmtA n w s y fun n s => y = (.ok ((m ++ cs "." ++ n)), s)
theorem cipPath_iff {o w s y} : CipPath o w s y ↔ Gives (cipPath o) w s y := by
  unfold CipPath cipPath; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => fmtA_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => fmtA_iff h) fun _ _ => gives_pure
/-- UnboundItem.__new__(cls) (:64-65) -/
def cipNew (c : V) : L V := do let p ← cipPath c; fail (builtinX "Exception" [] (cs "use " ++ p))
def CipNew (c : V) (w : World) (s : S) (y : R V) : Prop := Behind (CipPath c w s) y fun p s => y = (.error (builtinX "Exception" [] (cs "use " ++ p)), s)
theorem cipNew_iff {c w s y} : CipNew c w s y ↔ Gives (cipNew c) w s y := by
  unfold CipNew cipNew; exact behind_iff (fun _ => cipPath_iff) fun _ _ => gives_raise
/-- UnboundItem.__repr__(self) (:67-68) -/
def cipShow (o : V) : L V := do let p ← cipPath o; return .str p
def CipShow (o : V) (w : World) (s : S) (y : R V) : Prop := Behind (CipPath o w s) y fun p s => y = (.ok (.str p), s)
theorem cipShow_iff {o w s y} : CipShow o w s y ↔ Gives (cipShow o) w s y := by
  unfold CipShow cipShow; exact behind_iff (fun _ => cipPath_iff) fun _ _ => gives_pure
/-- UNBOUND_REMOVE, UNBOUND_ERROR and UNBOUND with their flags (:76-80) -/
def cipFlags : List (V × V) := [(cls "UNBOUND_REMOVE", .int 1), (cls "UNBOUND_ERROR", .int 2), (cls "UNBOUND", .int 3)]
/-- l[v] for a dict l, or none for a KeyError -/
def cipLook (l : List (V × V)) (v : V) : L (Option V) := optL (Ut.noHash v) (fun t => (fail (typeX (cs "cannot use '" ++ kindName v ++ cs "' as a dict key (unhashable type: '" ++ t ++ cs "')")))) (return (l.find? fun p => sameVal p.1 v).map (·.2))
def CipLook (l : List (V × V)) (v : V) (_ : World) (s : S) (y : R (Option V)) : Prop := (∀ t, (Ut.noHash v) = some t → y = (.error (typeX (cs "cannot use '" ++ kindName v ++ cs "' as a dict key (unhashable type: '" ++ t ++ cs "')")), s)) ∧ ((Ut.noHash v) = none → y = (.ok ((l.find? fun p => sameVal p.1 v).map (·.2)), s))
theorem cipLook_iff {l v w s y} : CipLook l v w s y ↔ Gives (cipLook l v) w s y := by
  unfold CipLook cipLook; exact optL_iff (fun _ => gives_raise) (gives_pure)
/-- repr(v); that of UNBOUND is that of an UnboundItem of this module -/
def cipRepr (v : V) : L T := do if v = cls "UNBOUND" then return cs "concurrent.interpreters._crossinterp.UNBOUND" else lift (repA v) >>= fun t => return t
def CipRepr (v : V) (w : World) (s : S) (y : R T) : Prop := (v = cls "UNBOUND" → y = (.ok (cs "concurrent.interpreters._crossinterp.UNBOUND"), s)) ∧ (¬(v = cls "UNBOUND") → RepW w y .whole v s fun t s => y = (.ok (t), s))
theorem cipRepr_iff {v w s y} : CipRepr v w s y ↔ Gives (cipRepr v) w s y := by
  unfold CipRepr cipRepr; exact gives_if (gives_pure) (step_iff (fun _ h => repW_iff h) fun _ _ => gives_pure)
/-- The NotImplementedError of a KeyError -/
def cipNone (v : V) : L V := do let t ← cipRepr v; fail (Cp.noImplX (cs "unsupported unbound replacement op " ++ t))
def CipNone (v : V) (w : World) (s : S) (y : R V) : Prop := Behind (CipRepr v w s) y fun t s => y = (.error (Cp.noImplX (cs "unsupported unbound replacement op " ++ t)), s)
theorem cipNone_iff {v w s y} : CipNone v w s y ↔ Gives (cipNone v) w s y := by
  unfold CipNone cipNone; exact behind_iff (fun _ => cipRepr_iff) fun _ _ => gives_raise
/-- serialize_unbound(unbound) (:85-91) -/
def cipFlag (v : V) : L V := do let r ← cipLook cipFlags v; optL r (fun f => (return V.list [f])) (cipNone v)
def CipFlag (v : V) (w : World) (s : S) (y : R V) : Prop := Behind (CipLook cipFlags v w s) y fun r s => (∀ f, r = some f → y = (.ok (V.list [f]), s)) ∧ (r = none → CipNone v w s y)
theorem cipFlag_iff {v w s y} : CipFlag v w s y ↔ Gives (cipFlag v) w s y := by
  unfold CipFlag cipFlag; exact behind_iff (fun _ => cipLook_iff) fun _ _ => optL_iff (fun _ => gives_pure) (cipNone_iff)
/-- resolve_unbound(flag, exctype_destroyed) (:94-107) -/
def cipBack (v x : V) : L V := do let r ← cipLook (cipFlags.map fun p => (p.2, p.1)) v; optL r (fun f => (do if f = cls "UNBOUND_REMOVE" then fail (Cp.noImplX []) else do if f = cls "UNBOUND_ERROR" then do let e ← app x [st "item's original interpreter destroyed"] []; raiseE e else return cls "UNBOUND")) (cipNone v)
def CipBack (v x : V) (w : World) (s : S) (y : R V) : Prop := Behind (CipLook (cipFlags.map fun p => (p.2, p.1)) v w s) y fun r s => (∀ f, r = some f → (f = cls "UNBOUND_REMOVE" → y = (.error (Cp.noImplX []), s)) ∧ (¬(f = cls "UNBOUND_REMOVE") → (f = cls "UNBOUND_ERROR" → Called x [st "item's original interpreter destroyed"] [] w s y fun e s => RaiseE e s y) ∧ (¬(f = cls "UNBOUND_ERROR") → y = (.ok (cls "UNBOUND"), s)))) ∧ (r = none → CipNone v w s y)
theorem cipBack_iff {v x w s y} : CipBack v x w s y ↔ Gives (cipBack v x) w s y := by
  unfold CipBack cipBack; exact behind_iff (fun _ => cipLook_iff) fun _ _ => optL_iff (fun _ => gives_if (gives_raise) (gives_if (step_iff (fun _ h => called_iff h) fun _ _ => raiseE_iff) (gives_pure))) (cipNone_iff)

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

