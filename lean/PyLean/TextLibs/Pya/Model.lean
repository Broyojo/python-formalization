import PyLean.TextLibs.Hsl.Model
import PyLean.TextLibs.Sbi.Model
import PyLean.TextLibs.Lcl.Model
import PyLean.TextLibs.Ptm.Model

/-! Lib/_py_abc.py, CPython 3.15.2: the mirrors with their laws. The line numbers are those of this file. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

def pyaMeta : V := cls "ABCMeta"
/-- t put into an ascending list, each text once -/
def pyaIns (t : T) : List T → List T | [] => [t] | a :: l => if t = a then a :: l else if t < a then t :: a :: l else a :: pyaIns t l
/-- A set of names: the names, each once, ascending -/
def pyaNames (l : List T) : V := V.list (cls "frozenset" :: (l.foldr pyaIns []).map .str)
/-- get_cache_token() (:4-11) -/
def pyaToken (_u : Unit) : L V := rd pyaMeta "_abc_invalidation_counter" >>= fun n => return n
def PyaToken (_u : Unit) (w : World) (s : S) (y : R V) : Prop := ReadP pyaMeta "_abc_invalidation_counter" w s y fun n s => y = (.ok (n), s)
theorem pyaToken_iff {_u w s y} : PyaToken _u w s y ↔ Gives (pyaToken _u) w s y := by
  unfold PyaToken pyaToken; exact step_iff (fun _ h => readP_iff h) fun _ _ => gives_pure
/-- The truth of `getattr(value, "__isabstractmethod__", False)` -/
def pyaAbstract (v : V) : L Bool := do let b ← lift (getOr v "__isabstractmethod__" (.bool false)); lift (truthM b) >>= fun b => return b
def PyaAbstract (v : V) (w : World) (s : S) (y : R Bool) : Prop := GetOr v "__isabstractmethod__" (.bool false) w s y fun b s => Truth b w s y fun b s => y = (.ok (b), s)
theorem pyaAbstract_iff {v w s y} : PyaAbstract v w s y ↔ Gives (pyaAbstract v) w s y := by
  unfold PyaAbstract pyaAbstract; exact step_iff (fun _ h => getOr_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_pure
/-- The set l with the name v -/
def pyaName (v : V) (l : List T) : L (List T) := optL (hmaText v) (fun t => (return (l ++ [t]))) (fail badShape)
def PyaName (v : V) (l : List T) (_ : World) (s : S) (y : R (List T)) : Prop := (∀ t, (hmaText v) = some t → y = (.ok ((l ++ [t])), s)) ∧ ((hmaText v) = none → y = (.error badShape, s))
theorem pyaName_iff {v l w s y} : PyaName v l w s y ↔ Gives (pyaName v l) w s y := by
  unfold PyaName pyaName; exact optL_iff (fun _ => gives_pure) (gives_raise)
/-- The set of the names of the new class that are abstract (:38-40), where d is the namespace -/
def pyaOwn (d : V) : L (List T) := do let q ← pairsOf d; (forL q [] fun l p => (do let m ← lift (unpackS 2 p); let b ← pyaAbstract (m.getD 1 .none); if b = true then pyaName (m.getD 0 .none) l >>= fun l => return l else return l)) >>= fun l => return l
def PyaOwn (d : V) (w : World) (s : S) (y : R (List T)) : Prop := Behind (PairsOf d w s) y fun q s => For q [] (fun l p s z' => UnpackS 2 p w s z' fun m s => Behind (PyaAbstract (m.getD 1 .none) w s) z' fun b s => (b = true → Behind (PyaName (m.getD 0 .none) l w s) z' fun l s => z' = (.ok (l), s)) ∧ (¬b = true → z' = (.ok (l), s))) w s y fun l s => y = (.ok (l), s)
theorem pyaOwn_iff {d w s y} : PyaOwn d w s y ↔ Gives (pyaOwn d) w s y := by
  unfold PyaOwn pyaOwn; exact behind_iff (fun _ => pairsOf_iff) fun _ _ => for_iff (fun _ _ _ _ => step_iff (fun _ h => unpackS_iff h) fun _ _ => behind_iff (fun _ => pyaAbstract_iff) fun _ _ => gives_if (behind_iff (fun _ => pyaName_iff) fun _ _ => gives_pure) (gives_pure)) fun _ _ => gives_pure
/-- :42-45 for one base b, where c is the new class and l the set -/
def pyaHeld (c b : V) (l : List T) : L (List T) := do let q ← lift (getOr b "__abstractmethods__" (V.list [])); (forL q l fun l n => (do let v ← fn "getattr" [c, n, .none] []; let b ← pyaAbstract v; if b = true then pyaName n l >>= fun l => return l else return l)) >>= fun l => return l
def PyaHeld (c b : V) (l : List T) (w : World) (s : S) (y : R (List T)) : Prop := GetOr b "__abstractmethods__" (V.list []) w s y fun q s => For q l (fun l n s z' => On (w.ask "getattr" [c, n, .none] s []) z' fun v s => Behind (PyaAbstract v w s) z' fun b s => (b = true → Behind (PyaName n l w s) z' fun l s => z' = (.ok (l), s)) ∧ (¬b = true → z' = (.ok (l), s))) w s y fun l s => y = (.ok (l), s)
theorem pyaHeld_iff {c b l w s y} : PyaHeld c b l w s y ↔ Gives (pyaHeld c b l) w s y := by
  unfold PyaHeld pyaHeld; exact step_iff (fun _ h => getOr_iff h) fun _ _ => for_iff (fun _ _ _ _ => step_iff (fun _ h => on_iff h) fun _ _ => behind_iff (fun _ => pyaAbstract_iff) fun _ _ => gives_if (behind_iff (fun _ => pyaName_iff) fun _ _ => gives_pure) (gives_pure)) fun _ _ => gives_pure
structure PyaNewBy where
  mcls : V
  name : V
  bases : V
  space : V
  kw : Names := []
/-- ABCMeta.__new__(mcls, name, bases, namespace, /, **kwargs) (:35-52) -/
def pyaNew (a : PyaNewBy) : L V := do let c ← fn "super().__new__" [a.mcls, a.name, a.bases, a.space] a.kw; let l ← pyaOwn a.space; let l ← forL a.bases l fun l b => (pyaHeld c b l >>= fun l => return l); let _ ← sets c "__abstractmethods__" (pyaNames l); let q ← fn "WeakSet" [] []; let _ ← sets c "_abc_registry" q; let q ← fn "WeakSet" [] []; let _ ← sets c "_abc_cache" q; let q ← fn "WeakSet" [] []; let _ ← sets c "_abc_negative_cache" q; let n ← rd pyaMeta "_abc_invalidation_counter"; let _ ← sets c "_abc_negative_cache_version" n; return c
def PyaNew (a : PyaNewBy) (w : World) (s : S) (y : R V) : Prop := On (w.ask "super().__new__" [a.mcls, a.name, a.bases, a.space] s a.kw) y fun c s => Behind (PyaOwn a.space w s) y fun l s => For a.bases l (fun l b s z' => Behind (PyaHeld c b l w s) z' fun l s => z' = (.ok (l), s)) w s y fun l s => Put c "__abstractmethods__" (pyaNames l) w s y fun s => On (w.ask "WeakSet" [] s []) y fun q s => Put c "_abc_registry" q w s y fun s => On (w.ask "WeakSet" [] s []) y fun q s => Put c "_abc_cache" q w s y fun s => On (w.ask "WeakSet" [] s []) y fun q s => Put c "_abc_negative_cache" q w s y fun s => ReadP pyaMeta "_abc_invalidation_counter" w s y fun n s => Put c "_abc_negative_cache_version" n w s y fun s => y = (.ok (c), s)
theorem pyaNew_iff {a w s y} : PyaNew a w s y ↔ Gives (pyaNew a) w s y := by
  unfold PyaNew pyaNew; exact step_iff (fun _ h => on_iff h) fun _ _ => behind_iff (fun _ => pyaOwn_iff) fun _ _ => for_iff (fun _ _ _ _ => behind_iff (fun _ => pyaHeld_iff) fun _ _ => gives_pure) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure
/-- isinstance(v, type) -/
def pyaIsType (v : V) : L Bool := do if isObj v = true then askF "isinstance" [v, cls "type"] [] >>= fun b => return b else return false
def PyaIsType (v : V) (w : World) (s : S) (y : R Bool) : Prop := (isObj v = true → Behind (AskF "isinstance" [v, cls "type"] [] w s) y fun b s => y = (.ok (b), s)) ∧ (¬(isObj v = true) → y = (.ok (false), s))
theorem pyaIsType_iff {v w s y} : PyaIsType v w s y ↔ Gives (pyaIsType v) w s y := by
  unfold PyaIsType pyaIsType; exact gives_if (behind_iff (fun _ => askF_iff) fun _ _ => gives_pure) (gives_pure)
/-- ABCMeta.register(cls, subclass) (:54-70) -/
def pyaRegister (a : V × V) : L V := do let b ← pyaIsType a.2; if b = true then do let b ← askF "issubclass" [a.2, a.1] []; if b = true then return a.2 else do let b ← askF "issubclass" [a.1, a.2] []; if b = true then fail (builtinX "RuntimeError" [] (cs "Refusing to create an inheritance cycle")) else do let r ← rd a.1 "_abc_registry"; let _ ← me r "add" [a.2] []; let n ← rd pyaMeta "_abc_invalidation_counter"; let n ← lift (plusM "+=" n (.int 1)); let _ ← sets pyaMeta "_abc_invalidation_counter" n; return a.2 else fail (typeX (cs "Can only register classes"))
def PyaRegister (a : V × V) (w : World) (s : S) (y : R V) : Prop := Behind (PyaIsType a.2 w s) y fun b s => (b = true → Behind (AskF "issubclass" [a.2, a.1] [] w s) y fun b s => (b = true → y = (.ok (a.2), s)) ∧ (¬b = true → Behind (AskF "issubclass" [a.1, a.2] [] w s) y fun b s => (b = true → y = (.error (builtinX "RuntimeError" [] (cs "Refusing to create an inheritance cycle")), s)) ∧ (¬b = true → ReadP a.1 "_abc_registry" w s y fun r s => MethK r "add" [a.2] [] w s y fun _ s => ReadP pyaMeta "_abc_invalidation_counter" w s y fun n s => PlusAt "+=" n (.int 1) w s y fun n s => Put pyaMeta "_abc_invalidation_counter" n w s y fun s => y = (.ok (a.2), s)))) ∧ (¬b = true → y = (.error (typeX (cs "Can only register classes")), s))
theorem pyaRegister_iff {a w s y} : PyaRegister a w s y ↔ Gives (pyaRegister a) w s y := by
  unfold PyaRegister pyaRegister; exact behind_iff (fun _ => pyaIsType_iff) fun _ _ => gives_if (behind_iff (fun _ => askF_iff) fun _ _ => gives_if (gives_pure) (behind_iff (fun _ => askF_iff) fun _ _ => gives_if (gives_raise) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => plusAt_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure))) (gives_raise)
/-- The truth of `name.startswith("_abc_")` -/
def pyaStarts (n : V) : L Bool := optL (hmaText n) (fun t => (return decide (cs "_abc_" <+: t))) (askB n "startswith" [st "_abc_"] [] >>= fun b => return b)
def PyaStarts (n : V) (w : World) (s : S) (y : R Bool) : Prop := (∀ t, (hmaText n) = some t → y = (.ok (decide (cs "_abc_" <+: t)), s)) ∧ ((hmaText n) = none → Behind (AskB n "startswith" [st "_abc_"] [] w s) y fun b s => y = (.ok (b), s))
theorem pyaStarts_iff {n w s y} : PyaStarts n w s y ↔ Gives (pyaStarts n) w s y := by
  unfold PyaStarts pyaStarts; exact optL_iff (fun _ => gives_pure) (behind_iff (fun _ => askB_iff) fun _ _ => gives_pure)
/-- `if isinstance(value, WeakSet): value = set(value)` (:79-80) -/
def pyaShown (v : V) : L V := do if isObj v = true then do let b ← askF "isinstance" [v, cls "WeakSet"] []; if b = true then fn "set" [v] [] >>= fun v => return v else return v else return v
def PyaShown (v : V) (w : World) (s : S) (y : R V) : Prop := (isObj v = true → Behind (AskF "isinstance" [v, cls "WeakSet"] [] w s) y fun b s => (b = true → On (w.ask "set" [v] s []) y fun v s => y = (.ok (v), s)) ∧ (¬b = true → y = (.ok (v), s))) ∧ (¬(isObj v = true) → y = (.ok (v), s))
theorem pyaShown_iff {v w s y} : PyaShown v w s y ↔ Gives (pyaShown v) w s y := by
  unfold PyaShown pyaShown; exact gives_if (behind_iff (fun _ => askF_iff) fun _ _ => gives_if (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (gives_pure)) (gives_pure)
/-- ABCMeta._dump_registry(cls, file=None) (:72-81) -/
def pyaDump (o : V) (file : Option V) : L V := do let f := dflt file .none; let m ← rd o "__module__"; let m ← lift (fmtA m); let q ← rd o "__qualname__"; let q ← lift (fmtA q); let _ ← fn "print" [.str (cs "Class: " ++ (m ++ (cs "." ++ q)))] [(cs "file", f)]; let n ← fn "get_cache_token" [] []; let n ← lift (fmtA n); let _ ← fn "print" [.str (cs "Inv. counter: " ++ n)] [(cs "file", f)]; let d ← rd o "__dict__"; let _ ← forL d () fun _ n => (do let b ← pyaStarts n; whenL b (do let v ← fn "getattr" [o, n] []; let v ← pyaShown v; let n ← lift (fmtA n); let v ← lift (repA v); let _ ← fn "print" [.str (n ++ (cs ": " ++ v))] [(cs "file", f)]; return ()) : L Unit); return V.none
def PyaDump (o : V) (file : Option V) (w : World) (s : S) (y : R V) : Prop := ∀ f, Arg file .none f → ReadP o "__module__" w s y fun m s => FmtA m w s y fun m s => ReadP o "__qualname__" w s y fun q s => FmtA q w s y fun q s => On (w.ask "print" [.str (cs "Class: " ++ (m ++ (cs "." ++ q)))] s [(cs "file", f)]) y fun _ s => On (w.ask "get_cache_token" [] s []) y fun n s => FmtA n w s y fun n s => On (w.ask "print" [.str (cs "Inv. counter: " ++ n)] s [(cs "file", f)]) y fun _ s => ReadP o "__dict__" w s y fun d s => For d () (fun _ n s z' => Behind (PyaStarts n w s) z' fun b s => WhenL b (fun s z' => On (w.ask "getattr" [o, n] s []) z' fun v s => Behind (PyaShown v w s) z' fun v s => FmtA n w s z' fun n s => RepW w z' .whole v s fun v s => On (w.ask "print" [.str (n ++ (cs ": " ++ v))] s [(cs "file", f)]) z' fun _ s => z' = (.ok (()), s)) s z') w s y fun _ s => y = (.ok (V.none), s)
theorem pyaDump_iff {o file w s y} : PyaDump o file w s y ↔ Gives (pyaDump o file) w s y := by
  unfold PyaDump pyaDump; exact (one_iff fun _ => arg_iff).trans (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => fmtA_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => fmtA_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => fmtA_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => for_iff (fun _ _ _ _ => behind_iff (fun _ => pyaStarts_iff) fun _ _ => whenL_iff fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => behind_iff (fun _ => pyaShown_iff) fun _ _ => step_iff (fun _ h => fmtA_iff h) fun _ _ => step_iff (fun _ h => repW_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) fun _ _ => gives_pure)
/-- ABCMeta._abc_registry_clear(cls) (:83-85) -/
def pyaForget (o : V) : L V := do let r ← rd o "_abc_registry"; let _ ← me r "clear" [] []; return V.none
def PyaForget (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_abc_registry" w s y fun r s => MethK r "clear" [] [] w s y fun _ s => y = (.ok (V.none), s)
theorem pyaForget_iff {o w s y} : PyaForget o w s y ↔ Gives (pyaForget o) w s y := by
  unfold PyaForget pyaForget; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
/-- ABCMeta._abc_caches_clear(cls) (:87-90) -/
def pyaClear (o : V) : L V := do let r ← rd o "_abc_cache"; let _ ← me r "clear" [] []; let r ← rd o "_abc_negative_cache"; let _ ← me r "clear" [] []; return V.none
def PyaClear (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_abc_cache" w s y fun r s => MethK r "clear" [] [] w s y fun _ s => ReadP o "_abc_negative_cache" w s y fun r s => MethK r "clear" [] [] w s y fun _ s => y = (.ok (V.none), s)
theorem pyaClear_iff {o w s y} : PyaClear o w s y ↔ Gives (pyaClear o) w s y := by
  unfold PyaClear pyaClear; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
/-- type(v) -/
def pyaType (v : V) : L V := do if isObj v = true then fn "type" [v] [] >>= fun t => return t else return .meth (kindName v)
def PyaType (v : V) (w : World) (s : S) (y : R V) : Prop := (isObj v = true → On (w.ask "type" [v] s []) y fun t s => y = (.ok (t), s)) ∧ (¬(isObj v = true) → y = (.ok (.meth (kindName v)), s))
theorem pyaType_iff {v w s y} : PyaType v w s y ↔ Gives (pyaType v) w s y := by
  unfold PyaType pyaType; exact gives_if (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (gives_pure)
/-- :95-100: the class that the instance v names -/
def pyaClass (v : V) : L V := do if isObj v = true then do match ← tryL (α := V) (rd v "__class__" >>= fun c => return c) ["AttributeError"] with | .inl e => (fn "type" [v] (handling e) >>= fun t => return t) | .inr c => (return c) else return .meth (kindName v)
def PyaClass (v : V) (w : World) (s : S) (y : R V) : Prop := (isObj v = true → Caught (fun z' : R V => ReadP v "__class__" w s z' fun c s => z' = (.ok (c), s)) ["AttributeError"] y (fun e s => On (w.ask "type" [v] s (handling e)) y fun t s => y = (.ok (t), s)) (fun c s => y = (.ok (c), s))) ∧ (¬(isObj v = true) → y = (.ok (.meth (kindName v)), s))
theorem pyaClass_iff {v w s y} : PyaClass v w s y ↔ Gives (pyaClass v) w s y := by
  unfold PyaClass pyaClass; exact gives_if (caught_iff (fun _ => step_iff (fun _ h => readP_iff h) fun _ _ => gives_pure) (fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (fun _ _ => gives_pure)) (gives_pure)
/-- :104-106 -/
def pyaDenied (o c : V) : L Bool := do let n ← rd o "_abc_negative_cache_version"; let m ← rd pyaMeta "_abc_invalidation_counter"; let b ← lift (eqZ n m); let b ← lift (truthM b); if b = true then do let q ← rd o "_abc_negative_cache"; lift (inM c q) >>= fun b => return b else return false
def PyaDenied (o c : V) (w : World) (s : S) (y : R Bool) : Prop := ReadP o "_abc_negative_cache_version" w s y fun n s => ReadP pyaMeta "_abc_invalidation_counter" w s y fun m s => EqZ w y n m s fun b s => Truth b w s y fun b s => (b = true → ReadP o "_abc_negative_cache" w s y fun q s => InAt c q w s y fun b s => y = (.ok (b), s)) ∧ (¬b = true → y = (.ok (false), s))
theorem pyaDenied_iff {o c w s y} : PyaDenied o c w s y ↔ Gives (pyaDenied o c) w s y := by
  unfold PyaDenied pyaDenied; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => eqZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => in_iff h) fun _ _ => gives_pure) (gives_pure)
/-- `cls.__subclasscheck__(c)` in the generator expression (:111) -/
def pyaAsk (o c : V) : L V := do match ← tryL (α := V) (me o "__subclasscheck__" [c] [] >>= fun v => return v) ["StopIteration"] with | .inl _e => (fail (builtinX "RuntimeError" [] (cs "generator raised StopIteration"))) | .inr v => (return v)
def PyaAsk (o c : V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => MethK o "__subclasscheck__" [c] [] w s z' fun v s => z' = (.ok (v), s)) ["StopIteration"] y (fun _e s => y = (.error (builtinX "RuntimeError" [] (cs "generator raised StopIteration")), s)) (fun v s => y = (.ok (v), s))
theorem pyaAsk_iff {o c w s y} : PyaAsk o c w s y ↔ Gives (pyaAsk o c) w s y := by
  unfold PyaAsk pyaAsk; exact caught_iff (fun _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (fun _ _ => gives_raise) (fun _ _ => gives_pure)
/-- ABCMeta.__instancecheck__(cls, instance) (:92-111) -/
def pyaInstance (a : V × V) : L V := do let c ← pyaClass a.2; let q ← rd a.1 "_abc_cache"; let b ← lift (inM c q); if b = true then return .bool true else do let t ← pyaType a.2; if t = c then do let b ← pyaDenied a.1 c; if b = true then return .bool false else me a.1 "__subclasscheck__" [c] [] >>= fun v => return v else do let r ← forB (V.list [c, t]) fun x => (do let v ← pyaAsk a.1 x; let b ← lift (truthM v); return (if b = true then some (.bool true) else none)); return r.getD (.bool false)
def PyaInstance (a : V × V) (w : World) (s : S) (y : R V) : Prop := Behind (PyaClass a.2 w s) y fun c s => ReadP a.1 "_abc_cache" w s y fun q s => InAt c q w s y fun b s => (b = true → y = (.ok (.bool true), s)) ∧ (¬b = true → Behind (PyaType a.2 w s) y fun t s => (t = c → Behind (PyaDenied a.1 c w s) y fun b s => (b = true → y = (.ok (.bool false), s)) ∧ (¬b = true → MethK a.1 "__subclasscheck__" [c] [] w s y fun v s => y = (.ok (v), s))) ∧ (¬t = c → ForB (V.list [c, t]) (fun x s z' => Behind (PyaAsk a.1 x w s) z' fun v s => Truth v w s z' fun b s => z' = (.ok ((if b = true then some (.bool true) else none)), s)) w s y fun r s => y = (.ok (r.getD (.bool false)), s)))
theorem pyaInstance_iff {a w s y} : PyaInstance a w s y ↔ Gives (pyaInstance a) w s y := by
  unfold PyaInstance pyaInstance; exact behind_iff (fun _ => pyaClass_iff) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => in_iff h) fun _ _ => gives_if (gives_pure) (behind_iff (fun _ => pyaType_iff) fun _ _ => gives_if (behind_iff (fun _ => pyaDenied_iff) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)) (forB_iff (fun _ _ _ => behind_iff (fun _ => pyaAsk_iff) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_pure) fun _ _ => gives_pure))
/-- c goes into the set n of o, and v is the answer -/
def pyaAdd (o c : V) (n : String) (v : V) : L V := do let q ← rd o n; let _ ← me q "add" [c] []; return v
def PyaAdd (o c : V) (n : String) (v : V) (w : World) (s : S) (y : R V) : Prop := ReadP o n w s y fun q s => MethK q "add" [c] [] w s y fun _ s => y = (.ok (v), s)
theorem pyaAdd_iff {o c n v w s y} : PyaAdd o c n v w s y ↔ Gives (pyaAdd o c n v) w s y := by
  unfold PyaAdd pyaAdd; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
/-- Is c a subclass of one of the classes in q? -/
def pyaBelow (c q : V) : L Bool := do let r ← forB q fun x => (do let b ← askF "issubclass" [c, x] []; return (if b = true then some (V.bool true) else none)); return r.isSome
def PyaBelow (c q : V) (w : World) (s : S) (y : R Bool) : Prop := ForB q (fun x s z' => Behind (AskF "issubclass" [c, x] [] w s) z' fun b s => z' = (.ok ((if b = true then some (V.bool true) else none)), s)) w s y fun r s => y = (.ok (r.isSome), s)
theorem pyaBelow_iff {c q w s y} : PyaBelow c q w s y ↔ Gives (pyaBelow c q) w s y := by
  unfold PyaBelow pyaBelow; exact forB_iff (fun _ _ _ => behind_iff (fun _ => askF_iff) fun _ _ => gives_pure) fun _ _ => gives_pure
/-- :133-152, behind a hook that gives NotImplemented -/
def pyaSearch (o c : V) : L V := do let m ← lift (getOr c "__mro__" (V.list [])); let b ← ptmIn o m; if b = true then pyaAdd o c "_abc_cache" (.bool true) else do let q ← rd o "_abc_registry"; let b ← pyaBelow c q; if b = true then pyaAdd o c "_abc_cache" (.bool true) else do let q ← me o "__subclasses__" [] []; let b ← pyaBelow c q; if b = true then pyaAdd o c "_abc_cache" (.bool true) else pyaAdd o c "_abc_negative_cache" (.bool false)
def PyaSearch (o c : V) (w : World) (s : S) (y : R V) : Prop := GetOr c "__mro__" (V.list []) w s y fun m s => Behind (PtmIn o m w s) y fun b s => (b = true → PyaAdd o c "_abc_cache" (.bool true) w s y) ∧ (¬b = true → ReadP o "_abc_registry" w s y fun q s => Behind (PyaBelow c q w s) y fun b s => (b = true → PyaAdd o c "_abc_cache" (.bool true) w s y) ∧ (¬b = true → MethK o "__subclasses__" [] [] w s y fun q s => Behind (PyaBelow c q w s) y fun b s => (b = true → PyaAdd o c "_abc_cache" (.bool true) w s y) ∧ (¬b = true → PyaAdd o c "_abc_negative_cache" (.bool false) w s y)))
theorem pyaSearch_iff {o c w s y} : PyaSearch o c w s y ↔ Gives (pyaSearch o c) w s y := by
  unfold PyaSearch pyaSearch; exact step_iff (fun _ h => getOr_iff h) fun _ _ => behind_iff (fun _ => ptmIn_iff) fun _ _ => gives_if (pyaAdd_iff) (step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => pyaBelow_iff) fun _ _ => gives_if (pyaAdd_iff) (step_iff (fun _ h => methK_iff' h) fun _ _ => behind_iff (fun _ => pyaBelow_iff) fun _ _ => gives_if (pyaAdd_iff) (pyaAdd_iff)))
/-- :127-152 -/
def pyaHook (o c : V) : L V := do let v ← me o "__subclasshook__" [c] []; if v = cls "NotImplemented" then pyaSearch o c else do if v = .bool true then pyaAdd o c "_abc_cache" v else do if v = .bool false then pyaAdd o c "_abc_negative_cache" v else fail (builtinX "AssertionError" [] [])
def PyaHook (o c : V) (w : World) (s : S) (y : R V) : Prop := MethK o "__subclasshook__" [c] [] w s y fun v s => (v = cls "NotImplemented" → PyaSearch o c w s y) ∧ (¬(v = cls "NotImplemented") → (v = .bool true → PyaAdd o c "_abc_cache" v w s y) ∧ (¬(v = .bool true) → (v = .bool false → PyaAdd o c "_abc_negative_cache" v w s y) ∧ (¬(v = .bool false) → y = (.error (builtinX "AssertionError" [] []), s))))
theorem pyaHook_iff {o c w s y} : PyaHook o c w s y ↔ Gives (pyaHook o c) w s y := by
  unfold PyaHook pyaHook; exact step_iff (fun _ h => methK_iff' h) fun _ _ => gives_if (pyaSearch_iff) (gives_if (pyaAdd_iff) (gives_if (pyaAdd_iff) (gives_raise)))
/-- ABCMeta.__subclasscheck__(cls, subclass) (:113-152) -/
def pyaSub (a : V × V) : L V := do let b ← pyaIsType a.2; if b = true then do let q ← rd a.1 "_abc_cache"; let b ← lift (inM a.2 q); if b = true then return .bool true else do let n ← rd a.1 "_abc_negative_cache_version"; let m ← rd pyaMeta "_abc_invalidation_counter"; let b ← lift (ltZ n m); let b ← lift (truthM b); if b = true then do let q ← fn "WeakSet" [] []; let _ ← sets a.1 "_abc_negative_cache" q; let m ← rd pyaMeta "_abc_invalidation_counter"; let _ ← sets a.1 "_abc_negative_cache_version" m; pyaHook a.1 a.2 else do let q ← rd a.1 "_abc_negative_cache"; let b ← lift (inM a.2 q); if b = true then return .bool false else pyaHook a.1 a.2 else fail (typeX (cs "issubclass() arg 1 must be a class"))
def PyaSub (a : V × V) (w : World) (s : S) (y : R V) : Prop := Behind (PyaIsType a.2 w s) y fun b s => (b = true → ReadP a.1 "_abc_cache" w s y fun q s => InAt a.2 q w s y fun b s => (b = true → y = (.ok (.bool true), s)) ∧ (¬b = true → ReadP a.1 "_abc_negative_cache_version" w s y fun n s => ReadP pyaMeta "_abc_invalidation_counter" w s y fun m s => LtZ n m w s y fun b s => Truth b w s y fun b s => (b = true → On (w.ask "WeakSet" [] s []) y fun q s => Put a.1 "_abc_negative_cache" q w s y fun s => ReadP pyaMeta "_abc_invalidation_counter" w s y fun m s => Put a.1 "_abc_negative_cache_version" m w s y fun s => PyaHook a.1 a.2 w s y) ∧ (¬b = true → ReadP a.1 "_abc_negative_cache" w s y fun q s => InAt a.2 q w s y fun b s => (b = true → y = (.ok (.bool false), s)) ∧ (¬b = true → PyaHook a.1 a.2 w s y)))) ∧ (¬b = true → y = (.error (typeX (cs "issubclass() arg 1 must be a class")), s))
theorem pyaSub_iff {a w s y} : PyaSub a w s y ↔ Gives (pyaSub a) w s y := by
  unfold PyaSub pyaSub; exact behind_iff (fun _ => pyaIsType_iff) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => in_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => ltZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => pyaHook_iff) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => in_iff h) fun _ _ => gives_if (gives_pure) (pyaHook_iff)))) (gives_raise)

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

