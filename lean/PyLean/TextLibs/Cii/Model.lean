import PyLean.TextLibs.Hsl.Model
import PyLean.TextLibs.Sbi.Model
import PyLean.TextLibs.Cip.Model

/-! Lib/concurrent/interpreters/__init__.py, CPython 3.15.2: the mirrors with their laws. The line numbers are those of this file. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- f'{x.type.__name__}' -/
def ciiType (x : V) : L T := do let c ← rd x "type"; let n ← rd c "__name__"; lift (fmtA n) >>= fun t => return t
def CiiType (x : V) (w : World) (s : S) (y : R T) : Prop := ReadP x "type" w s y fun c s => ReadP c "__name__" w s y fun n s => FmtA n w s y fun t s => y = (.ok (t), s)
theorem ciiType_iff {x w s y} : CiiType x w s y ↔ Gives (ciiType x) w s y := by
  unfold CiiType ciiType; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => fmtA_iff h) fun _ _ => gives_pure
/-- the truth of `x.type and x.msg` -/
def ciiBoth (x : V) : L Bool := do let b ← flagL x "type"; if b = true then flagL x "msg" >>= fun b => return b else return false
def CiiBoth (x : V) (w : World) (s : S) (y : R Bool) : Prop := Behind (FlagL x "type" w s) y fun b s => (b = true → Behind (FlagL x "msg" w s) y fun b s => y = (.ok (b), s)) ∧ (¬b = true → y = (.ok (false), s))
theorem ciiBoth_iff {x w s y} : CiiBoth x w s y ↔ Gives (ciiBoth x) w s y := by
  unfold CiiBoth ciiBoth; exact behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (behind_iff (fun _ => flagL_iff) fun _ _ => gives_pure) (gives_pure)
/-- msg (:42-47) -/
def ciiText (x : V) : L V := do let m ← rd x "formatted"; let b ← lift (truthM m); if b = true then return m else do let b ← ciiBoth x; if b = true then do let t ← ciiType x; let g ← rd x "msg"; let u ← lift (fmtA g); return .str (t ++ cs ": " ++ u) else do let c ← rd x "type"; let n ← rd c "__name__"; let b ← lift (truthM n); if b = true then return n else rd x "msg" >>= fun g => return g
def CiiText (x : V) (w : World) (s : S) (y : R V) : Prop := ReadP x "formatted" w s y fun m s => Truth m w s y fun b s => (b = true → y = (.ok (m), s)) ∧ (¬b = true → Behind (CiiBoth x w s) y fun b s => (b = true → Behind (CiiType x w s) y fun t s => ReadP x "msg" w s y fun g s => FmtA g w s y fun u s => y = (.ok (.str (t ++ cs ": " ++ u)), s)) ∧ (¬b = true → ReadP x "type" w s y fun c s => ReadP c "__name__" w s y fun n s => Truth n w s y fun b s => (b = true → y = (.ok (n), s)) ∧ (¬b = true → ReadP x "msg" w s y fun g s => y = (.ok (g), s))))
theorem ciiText_iff {x w s y} : CiiText x w s y ↔ Gives (ciiText x) w s y := by
  unfold CiiText ciiText; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (behind_iff (fun _ => ciiBoth_iff) fun _ _ => gives_if (behind_iff (fun _ => ciiType_iff) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => fmtA_iff h) fun _ _ => gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => gives_pure)))
/-- ExecutionFailed.__init__(self, excinfo) (:41-49) -/
def ciiFail (o x : V) : L V := do let m ← ciiText x; let _ ← fn "super().__init__" [m] []; let _ ← sets o "excinfo" x; return V.none
def CiiFail (o x : V) (w : World) (s : S) (y : R V) : Prop := Behind (CiiText x w s) y fun m s => On (w.ask "super().__init__" [m] s []) y fun _ s => Put o "excinfo" x w s y fun s => y = (.ok (V.none), s)
theorem ciiFail_iff {o x w s y} : CiiFail o x w s y ↔ Gives (ciiFail o x) w s y := by
  unfold CiiFail ciiFail; exact behind_iff (fun _ => ciiText_iff) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure
/-- ExecutionFailed.__str__(self) (:51-60), with _EXEC_FAILURE_STR (:27-33) -/
def ciiStr (o : V) : L V := do match ← tryL (α := V) (do let x ← rd o "excinfo"; rd x "errdisplay" >>= fun d => return d) ["Exception"] with | .inl e => (fn "super().__str__" [] (handling e) >>= fun t => return t) | .inr d => (do let t ← fn "super().__str__" [] []; let t ← lift (fmtA t); let u ← lift (fmtA d); return .str (t ++ cs "\n\nUncaught in the interpreter:\n\n" ++ u))
def CiiStr (o : V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => ReadP o "excinfo" w s z' fun x s => ReadP x "errdisplay" w s z' fun d s => z' = (.ok (d), s)) ["Exception"] y (fun e s => On (w.ask "super().__str__" [] s (handling e)) y fun t s => y = (.ok (t), s)) (fun d s => On (w.ask "super().__str__" [] s []) y fun t s => FmtA t w s y fun t s => FmtA d w s y fun u s => y = (.ok (.str (t ++ cs "\n\nUncaught in the interpreter:\n\n" ++ u)), s))
theorem ciiStr_iff {o w s y} : CiiStr o w s y ↔ Gives (ciiStr o) w s y := by
  unfold CiiStr ciiStr; exact caught_iff (fun _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => gives_pure) (fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => fmtA_iff h) fun _ _ => step_iff (fun _ h => fmtA_iff h) fun _ _ => gives_pure)
/-- create() (:63-66) -/
def ciiCreate (_u : Unit) : L V := do let i ← fn "_interpreters.create" [] [(cs "reqrefs", .bool true)]; fn "Interpreter" [i] [(cs "_ownsref", .bool true)] >>= fun r => return r
def CiiCreate (_u : Unit) (w : World) (s : S) (y : R V) : Prop := On (w.ask "_interpreters.create" [] s [(cs "reqrefs", .bool true)]) y fun i s => On (w.ask "Interpreter" [i] s [(cs "_ownsref", .bool true)]) y fun r s => y = (.ok (r), s)
theorem ciiCreate_iff {_u w s y} : CiiCreate _u w s y ↔ Gives (ciiCreate _u) w s y := by
  unfold CiiCreate ciiCreate; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure
/-- :73-77, or none for an interpreter that is gone -/
def ciiListed (i h : V) : L (Option V) := do match ← tryL (α := V) (fn "Interpreter" [i] [(cs "_whence", h)] >>= fun r => return r) ["InterpreterNotFoundError"] with | .inl _e => (return none) | .inr r => (return some r)
def CiiListed (i h : V) (w : World) (s : S) (y : R (Option V)) : Prop := Caught (fun z' : R V => On (w.ask "Interpreter" [i] s [(cs "_whence", h)]) z' fun r s => z' = (.ok (r), s)) ["InterpreterNotFoundError"] y (fun _e s => y = (.ok (none), s)) (fun r s => y = (.ok (some r), s))
theorem ciiListed_iff {i h w s y} : CiiListed i h w s y ↔ Gives (ciiListed i h) w s y := by
  unfold CiiListed ciiListed; exact caught_iff (fun _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (fun _ _ => gives_pure) (fun _ _ => gives_pure)
/-- list_all() (:69-78) -/
def ciiList (_u : Unit) : L V := do let p ← fn "_interpreters.list_all" [] [(cs "require_ready", .bool true)]; let l ← forL p [] fun l x => (do let m ← lift (unpackS 2 x); let r ← ciiListed (m.getD 0 .none) (m.getD 1 .none); return (l ++ r.toList)); lift (newOf l) >>= fun l => return l
def CiiList (_u : Unit) (w : World) (s : S) (y : R V) : Prop := On (w.ask "_interpreters.list_all" [] s [(cs "require_ready", .bool true)]) y fun p s => For p [] (fun l x s z' => UnpackS 2 x w s z' fun m s => Behind (CiiListed (m.getD 0 .none) (m.getD 1 .none) w s) z' fun r s => z' = (.ok ((l ++ r.toList)), s)) w s y fun l s => NewOf l s y fun l s => y = (.ok (l), s)
theorem ciiList_iff {_u w s y} : CiiList _u w s y ↔ Gives (ciiList _u) w s y := by
  unfold CiiList ciiList; exact step_iff (fun _ h => on_iff h) fun _ _ => for_iff (fun _ _ _ _ => step_iff (fun _ h => unpackS_iff h) fun _ _ => behind_iff (fun _ => ciiListed_iff) fun _ _ => gives_pure) fun _ _ => step_iff (fun _ h => newOf_iff h) fun _ _ => gives_pure
/-- get_current() (:81-84) -/
def ciiNow (_u : Unit) : L V := do let p ← fn "_interpreters.get_current" [] []; let m ← lift (unpackS 2 p); fn "Interpreter" [m.getD 0 .none] [(cs "_whence", m.getD 1 .none)] >>= fun r => return r
def CiiNow (_u : Unit) (w : World) (s : S) (y : R V) : Prop := On (w.ask "_interpreters.get_current" [] s []) y fun p s => UnpackS 2 p w s y fun m s => On (w.ask "Interpreter" [m.getD 0 .none] s [(cs "_whence", m.getD 1 .none)]) y fun r s => y = (.ok (r), s)
theorem ciiNow_iff {_u w s y} : CiiNow _u w s y ↔ Gives (ciiNow _u) w s y := by
  unfold CiiNow ciiNow; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => unpackS_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure
/-- get_main() (:87-91), where WHENCE_RUNTIME is 1 -/
def ciiMain (_u : Unit) : L V := do let p ← fn "_interpreters.get_main" [] []; let m ← lift (unpackS 2 p); let b ← lift (eqZ (m.getD 1 .none) (.int 1)); let b ← lift (truthM b); if b = true then fn "Interpreter" [m.getD 0 .none] [(cs "_whence", m.getD 1 .none)] >>= fun r => return r else do let t ← lift (repA (m.getD 1 .none)); fail (builtinX "AssertionError" [] t)
def CiiMain (_u : Unit) (w : World) (s : S) (y : R V) : Prop := On (w.ask "_interpreters.get_main" [] s []) y fun p s => UnpackS 2 p w s y fun m s => EqZ w y (m.getD 1 .none) (.int 1) s fun b s => Truth b w s y fun b s => (b = true → On (w.ask "Interpreter" [m.getD 0 .none] s [(cs "_whence", m.getD 1 .none)]) y fun r s => y = (.ok (r), s)) ∧ (¬b = true → RepW w y .whole (m.getD 1 .none) s fun t s => y = (.error (builtinX "AssertionError" [] t), s))
theorem ciiMain_iff {_u w s y} : CiiMain _u w s y ↔ Gives (ciiMain _u) w s y := by
  unfold CiiMain ciiMain; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => unpackS_iff h) fun _ _ => step_iff (fun _ h => eqZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (step_iff (fun _ h => repW_iff h) fun _ _ => gives_raise)
/-- Interpreter._WHENCE_TO_STR with the numbers of _interpreters (:109-116) -/
def ciiWords : List (V × V) := [(.int 0, st "unknown"), (.int 1, st "runtime init"), (.int 2, st "legacy C-API"), (.int 3, st "C-API"), (.int 4, st "cross-interpreter C-API"), (.int 5, st "_interpreters module")]
/-- The TypeError for an id that is no int -/
def ciiNoId (v : V) : L V := do let t ← lift (repA v); fail (typeX (cs "id must be an int, got " ++ t))
def CiiNoId (v : V) (w : World) (s : S) (y : R V) : Prop := RepW w y .whole v s fun t s => y = (.error (typeX (cs "id must be an int, got " ++ t)), s)
theorem ciiNoId_iff {v w s y} : CiiNoId v w s y ↔ Gives (ciiNoId v) w s y := by
  unfold CiiNoId ciiNoId; exact step_iff (fun _ h => repW_iff h) fun _ _ => gives_raise
/-- `isinstance(id, int)` and `int(id)` -/
def ciiId (v : V) : L V := optL (numOf v) (fun i => (return .int i)) (do if isObj v = true then do let b ← askF "isinstance" [v, cls "int"] []; if b = true then fn "int" [v] [] >>= fun i => return i else ciiNoId v else ciiNoId v)
def CiiId (v : V) (w : World) (s : S) (y : R V) : Prop := (∀ i, (numOf v) = some i → y = (.ok (.int i), s)) ∧ ((numOf v) = none → (isObj v = true → Behind (AskF "isinstance" [v, cls "int"] [] w s) y fun b s => (b = true → On (w.ask "int" [v] s []) y fun i s => y = (.ok (i), s)) ∧ (¬b = true → CiiNoId v w s y)) ∧ (¬(isObj v = true) → CiiNoId v w s y))
theorem ciiId_iff {v w s y} : CiiId v w s y ↔ Gives (ciiId v) w s y := by
  unfold CiiId ciiId; exact optL_iff (fun _ => gives_pure) (gives_if (behind_iff (fun _ => askF_iff) fun _ _ => gives_if (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (ciiNoId_iff)) (ciiNoId_iff))
/-- _whence with its default and its check (:123-128) -/
def ciiWhence (i h : V) (own : V) : L V := do if h = .none then do let b ← lift (truthM own); if b = true then return .int 5 else fn "_interpreters.whence" [i] [] >>= fun r => return r else return h
def CiiWhence (i h : V) (own : V) (w : World) (s : S) (y : R V) : Prop := (h = .none → Truth own w s y fun b s => (b = true → y = (.ok (.int 5), s)) ∧ (¬b = true → On (w.ask "_interpreters.whence" [i] s []) y fun r s => y = (.ok (r), s))) ∧ (¬h = .none → y = (.ok (h), s))
theorem ciiWhence_iff {i h own w s y} : CiiWhence i h own w s y ↔ Gives (ciiWhence i h own) w s y := by
  unfold CiiWhence ciiWhence; exact gives_if (step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure)) (gives_pure)
/-- `assert _whence in cls._WHENCE_TO_STR, repr(_whence)` (:128) -/
def ciiKnown (h : V) : L Unit := do let r ← cipLook ciiWords h; if r = none then do let t ← lift (repA h); fail (builtinX "AssertionError" [] t) else return ()
def CiiKnown (h : V) (w : World) (s : S) (y : R Unit) : Prop := Behind (CipLook ciiWords h w s) y fun r s => (r = none → RepW w y .whole h s fun t s => y = (.error (builtinX "AssertionError" [] t), s)) ∧ (¬r = none → y = (.ok (()), s))
theorem ciiKnown_iff {h w s y} : CiiKnown h w s y ↔ Gives (ciiKnown h) w s y := by
  unfold CiiKnown ciiKnown; exact behind_iff (fun _ => cipLook_iff) fun _ _ => gives_if (step_iff (fun _ h => repW_iff h) fun _ _ => gives_raise) (gives_pure)
/-- the interpreter that is known, or a KeyError (:132-133) -/
def ciiOld (i : V) : L V := do let o ← fn "_known.__getitem__" [i] []; let b ← lift (Ut.hasM o "_ownsref"); if b = true then return o else fail (builtinX "AssertionError" [] [])
def CiiOld (i : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "_known.__getitem__" [i] s []) y fun o s => Ut.Has o "_ownsref" w s y fun b s => (b = true → y = (.ok (o), s)) ∧ (¬b = true → y = (.error (builtinX "AssertionError" [] []), s))
theorem ciiOld_iff {i w s y} : CiiOld i w s y ↔ Gives (ciiOld i) w s y := by
  unfold CiiOld ciiOld; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => Ut.has_iff h) fun _ _ => gives_if (gives_pure) (gives_raise)
/-- :135-142, where e is the KeyError -/
def ciiFresh (c i h own : V) (e : X) : L V := do let o ← fn "super().__new__" [c] (handling e); let _ ← fn "_known.__setitem__" [i, o] (handling e); let _ ← sets o "_id" i; let _ ← sets o "_whence" h; let _ ← sets o "_ownsref" own; let b ← lift (truthM own); let _ ← whenL b (do let _ ← fn "_interpreters.incref" [i] (handling e); return ()); return o
def CiiFresh (c i h own : V) (e : X) (w : World) (s : S) (y : R V) : Prop := On (w.ask "super().__new__" [c] s (handling e)) y fun o s => On (w.ask "_known.__setitem__" [i, o] s (handling e)) y fun _ s => Put o "_id" i w s y fun s => Put o "_whence" h w s y fun s => Put o "_ownsref" own w s y fun s => Truth own w s y fun b s => Behind (WhenL b (fun s z' => On (w.ask "_interpreters.incref" [i] s (handling e)) z' fun _ s => z' = (.ok (()), s)) s) y fun _ s => y = (.ok (o), s)
theorem ciiFresh_iff {c i h own e w s y} : CiiFresh c i h own e w s y ↔ Gives (ciiFresh c i h own e) w s y := by
  unfold CiiFresh ciiFresh; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) fun _ _ => gives_pure
structure CiiIn where
  cls_ : V
  id : V
  whence : Option V := none
  own : Option V := none
/-- :131-143 -/
def ciiGet (c i h own : V) : L V := do match ← tryL (α := V) (ciiOld i >>= fun r => return r) ["KeyError"] with | .inl e => (ciiFresh c i h own e) | .inr o => (return o)
def CiiGet (c i h own : V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => Behind (CiiOld i w s) z' fun r s => z' = (.ok (r), s)) ["KeyError"] y (fun e s => CiiFresh c i h own e w s y) (fun o s => y = (.ok (o), s))
theorem ciiGet_iff {c i h own w s y} : CiiGet c i h own w s y ↔ Gives (ciiGet c i h own) w s y := by
  unfold CiiGet ciiGet; exact caught_iff (fun _ => behind_iff (fun _ => ciiOld_iff) fun _ _ => gives_pure) (fun _ _ => ciiFresh_iff) (fun _ _ => gives_pure)
/-- Interpreter.__new__(cls, id, /, _whence=None, _ownsref=None) (:118-143), where WHENCE_STDLIB is 5 -/
def ciiNew (a : CiiIn) : L V := do let h := dflt a.whence .none; let own := dflt a.own .none; let i ← ciiId a.id; let h ← ciiWhence i h own; let _ ← ciiKnown h; if own = .none then ciiGet a.cls_ i h (.bool (sameVal h (.int 5))) else ciiGet a.cls_ i h own
def CiiNew (a : CiiIn) (w : World) (s : S) (y : R V) : Prop := ∀ h, Arg a.whence .none h → ∀ own, Arg a.own .none own → Behind (CiiId a.id w s) y fun i s => Behind (CiiWhence i h own w s) y fun h s => Behind (CiiKnown h w s) y fun _ s => (own = .none → CiiGet a.cls_ i h (.bool (sameVal h (.int 5))) w s y) ∧ (¬own = .none → CiiGet a.cls_ i h own w s y)
theorem ciiNew_iff {a w s y} : CiiNew a w s y ↔ Gives (ciiNew a) w s y := by
  unfold CiiNew ciiNew; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (behind_iff (fun _ => ciiId_iff) fun _ _ => behind_iff (fun _ => ciiWhence_iff) fun _ _ => behind_iff (fun _ => ciiKnown_iff) fun _ _ => gives_if (ciiGet_iff) (ciiGet_iff)))
/-- Interpreter.__repr__(self) (:145-146) -/
def ciiRepr (o : V) : L V := do let c ← fn "type" [o] []; let n ← rd c "__name__"; let n ← lift (fmtA n); let i ← rd o "id"; let i ← lift (fmtA i); return .str (n ++ cs "(" ++ i ++ cs ")")
def CiiRepr (o : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "type" [o] s []) y fun c s => ReadP c "__name__" w s y fun n s => FmtA n w s y fun n s => ReadP o "id" w s y fun i s => FmtA i w s y fun i s => y = (.ok (.str (n ++ cs "(" ++ i ++ cs ")")), s)
theorem ciiRepr_iff {o w s y} : CiiRepr o w s y ↔ Gives (ciiRepr o) w s y := by
  unfold CiiRepr ciiRepr; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => fmtA_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => fmtA_iff h) fun _ _ => gives_pure
/-- The hash of an int: its remainder by 2 ** 61 - 1 with its sign, where -1 becomes -2 -/
def ciiMod (i : Int) : Int := if i.tmod (2 ^ 61 - 1) = -1 then -2 else i.tmod (2 ^ 61 - 1)
/-- Interpreter.__hash__(self) (:148-149) -/
def ciiHash (o : V) : L V := do let v ← rd o "_id"; optL (numOf v) (fun i => (return .int (ciiMod i))) (fn "hash" [v] [] >>= fun h => return h)
def CiiHash (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_id" w s y fun v s => (∀ i, (numOf v) = some i → y = (.ok (.int (ciiMod i)), s)) ∧ ((numOf v) = none → On (w.ask "hash" [v] s []) y fun h s => y = (.ok (h), s))
theorem ciiHash_iff {o w s y} : CiiHash o w s y ↔ Gives (ciiHash o) w s y := by
  unfold CiiHash ciiHash; exact step_iff (fun _ h => readP_iff h) fun _ _ => optL_iff (fun _ => gives_pure) (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure)
/-- Interpreter.__del__(self) (:151-152) -/
def ciiDel (o : V) : L V := do let _ ← me o "_decref" [] []; return V.none
def CiiDel (o : V) (w : World) (s : S) (y : R V) : Prop := MethK o "_decref" [] [] w s y fun _ s => y = (.ok (V.none), s)
theorem ciiDel_iff {o w s y} : CiiDel o w s y ↔ Gives (ciiDel o) w s y := by
  unfold CiiDel ciiDel; exact step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
/-- Interpreter.__reduce__(self) (:155-156) -/
def ciiReduce (o : V) : L V := do let c ← fn "type" [o] []; let i ← rd o "_id"; return V.list [c, V.list [i]]
def CiiReduce (o : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "type" [o] s []) y fun c s => ReadP o "_id" w s y fun i s => y = (.ok (V.list [c, V.list [i]]), s)
theorem ciiReduce_iff {o w s y} : CiiReduce o w s y ↔ Gives (ciiReduce o) w s y := by
  unfold CiiReduce ciiReduce; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => gives_pure
/-- `_interp_decref(i)`, where none is the default of the parameter -/
def ciiDrop (f : Option V) (i : V) : L V := optL f (fun g => (app g [i] [] >>= fun r => return r)) (fn "_interpreters.decref" [i] [] >>= fun r => return r)
def CiiDrop (f : Option V) (i : V) (w : World) (s : S) (y : R V) : Prop := (∀ g, f = some g → Called g [i] [] w s y fun r s => y = (.ok (r), s)) ∧ (f = none → On (w.ask "_interpreters.decref" [i] s []) y fun r s => y = (.ok (r), s))
theorem ciiDrop_iff {f i w s y} : CiiDrop f i w s y ↔ Gives (ciiDrop f i) w s y := by
  unfold CiiDrop ciiDrop; exact optL_iff (fun _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure) (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure)
structure CiiDec where
  gone : Option String := none
  decref : Option V := none
/-- Interpreter._decref(self, *, InterpreterNotFoundError, _interp_decref) (:160-170), where a.gone is the name of the exception class -/
def ciiDecref (o : V) (a : CiiDec) : L V := do let b ← flagL o "_ownsref"; if b = true then do let _ ← sets o "_ownsref" (.bool false); match ← tryL (α := V) (do let i ← rd o "_id"; let _ ← ciiDrop a.decref i; return V.none) [a.gone.getD "InterpreterNotFoundError"] with | .inl _e => (return V.none) | .inr v => (return v) else return V.none
def CiiDecref (o : V) (a : CiiDec) (w : World) (s : S) (y : R V) : Prop := Behind (FlagL o "_ownsref" w s) y fun b s => (b = true → Put o "_ownsref" (.bool false) w s y fun s => Caught (fun z' : R V => ReadP o "_id" w s z' fun i s => Behind (CiiDrop a.decref i w s) z' fun _ s => z' = (.ok (V.none), s)) [a.gone.getD "InterpreterNotFoundError"] y (fun _e s => y = (.ok (V.none), s)) (fun v s => y = (.ok (v), s))) ∧ (¬b = true → y = (.ok (V.none), s))
theorem ciiDecref_iff {o a w s y} : CiiDecref o a w s y ↔ Gives (ciiDecref o a) w s y := by
  unfold CiiDecref ciiDecref; exact behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (step_iff (fun _ h => put_iff h) fun _ _ => caught_iff (fun _ => step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => ciiDrop_iff) fun _ _ => gives_pure) (fun _ _ => gives_pure) (fun _ _ => gives_pure)) (gives_pure)
/-- Interpreter.id(self) (:173-174) -/
def ciiIdOf (o : V) : L V := rd o "_id" >>= fun i => return i
def CiiIdOf (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_id" w s y fun i s => y = (.ok (i), s)
theorem ciiIdOf_iff {o w s y} : CiiIdOf o w s y ↔ Gives (ciiIdOf o) w s y := by
  unfold CiiIdOf ciiIdOf; exact step_iff (fun _ h => readP_iff h) fun _ _ => gives_pure
/-- Interpreter.whence(self) (:177-178) -/
def ciiWord (o : V) : L V := do let h ← rd o "_whence"; let r ← cipLook ciiWords h; optL r (fun t => (return t)) (do let t ← lift (repA h); fail (builtinX "KeyError" ["LookupError"] t))
def CiiWord (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_whence" w s y fun h s => Behind (CipLook ciiWords h w s) y fun r s => (∀ t, r = some t → y = (.ok (t), s)) ∧ (r = none → RepW w y .whole h s fun t s => y = (.error (builtinX "KeyError" ["LookupError"] t), s))
theorem ciiWord_iff {o w s y} : CiiWord o w s y ↔ Gives (ciiWord o) w s y := by
  unfold CiiWord ciiWord; exact step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => cipLook_iff) fun _ _ => optL_iff (fun _ => gives_pure) (step_iff (fun _ h => repW_iff h) fun _ _ => gives_raise)
/-- Interpreter.is_running(self) (:180-182) -/
def ciiRuns (o : V) : L V := do let i ← rd o "_id"; fn "_interpreters.is_running" [i] [] >>= fun r => return r
def CiiRuns (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_id" w s y fun i s => On (w.ask "_interpreters.is_running" [i] s []) y fun r s => y = (.ok (r), s)
theorem ciiRuns_iff {o w s y} : CiiRuns o w s y ↔ Gives (ciiRuns o) w s y := by
  unfold CiiRuns ciiRuns; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure
/-- Interpreter.close(self) (:187-193) -/
def ciiClose (o : V) : L V := do let i ← rd o "_id"; fn "_interpreters.destroy" [i] [(cs "restrict", .bool true)] >>= fun r => return r
def CiiClose (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_id" w s y fun i s => On (w.ask "_interpreters.destroy" [i] s [(cs "restrict", .bool true)]) y fun r s => y = (.ok (r), s)
theorem ciiClose_iff {o w s y} : CiiClose o w s y ↔ Gives (ciiClose o) w s y := by
  unfold CiiClose ciiClose; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure
/-- kwargs as a value: a new dict with texts for keys -/
def ciiKw (k : Names) : V := dictOf (k.map fun p => (.str p.1, p.2))
/-- `dict(ns, **kwargs) if ns is not None else kwargs` (:200) -/
def ciiSpace (n : V) (k : Names) : L V := do if n = .none then return ciiKw k else fn "dict" [n] k >>= fun d => return d
def CiiSpace (n : V) (k : Names) (w : World) (s : S) (y : R V) : Prop := (n = .none → y = (.ok (ciiKw k), s)) ∧ (¬n = .none → On (w.ask "dict" [n] s k) y fun d s => y = (.ok (d), s))
theorem ciiSpace_iff {n k w s y} : CiiSpace n k w s y ↔ Gives (ciiSpace n k) w s y := by
  unfold CiiSpace ciiSpace; exact gives_if (gives_pure) (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure)
/-- Interpreter.prepare_main(self, ns=None, /, **kwargs) (:195-201) -/
def ciiPrepare (o : V) (d : Option V) (k : Names) : L V := do let n := dflt d .none; let d ← ciiSpace n k; let i ← rd o "_id"; let _ ← fn "_interpreters.set___main___attrs" [i, d] [(cs "restrict", .bool true)]; return V.none
def CiiPrepare (o : V) (d : Option V) (k : Names) (w : World) (s : S) (y : R V) : Prop := ∀ n, Arg d .none n → Behind (CiiSpace n k w s) y fun d s => ReadP o "_id" w s y fun i s => On (w.ask "_interpreters.set___main___attrs" [i, d] s [(cs "restrict", .bool true)]) y fun _ s => y = (.ok (V.none), s)
theorem ciiPrepare_iff {o d k w s y} : CiiPrepare o d k w s y ↔ Gives (ciiPrepare o d k) w s y := by
  unfold CiiPrepare ciiPrepare; exact (one_iff fun _ => arg_iff).trans (behind_iff (fun _ => ciiSpace_iff) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure)
/-- `raise ExecutionFailed(excinfo)` -/
def ciiRaise (x : V) : L V := do let e ← fn "ExecutionFailed" [x] []; raiseE e
def CiiRaise (x : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "ExecutionFailed" [x] s []) y fun e s => RaiseE e s y
theorem ciiRaise_iff {x w s y} : CiiRaise x w s y ↔ Gives (ciiRaise x) w s y := by
  unfold CiiRaise ciiRaise; exact step_iff (fun _ h => on_iff h) fun _ _ => raiseE_iff
/-- Interpreter.exec(self, code, /) (:203-223) -/
def ciiExec (o c : V) : L V := do let i ← rd o "_id"; let x ← fn "_interpreters.exec" [i, c] [(cs "restrict", .bool true)]; if x = .none then return V.none else ciiRaise x
def CiiExec (o c : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_id" w s y fun i s => On (w.ask "_interpreters.exec" [i, c] s [(cs "restrict", .bool true)]) y fun x s => (x = .none → y = (.ok (V.none), s)) ∧ (¬x = .none → CiiRaise x w s y)
theorem ciiExec_iff {o c w s y} : CiiExec o c w s y ↔ Gives (ciiExec o c) w s y := by
  unfold CiiExec ciiExec; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_if (gives_pure) (ciiRaise_iff)
/-- Interpreter._call(self, callable, args, kwargs) (:225-229) -/
def ciiCallee (o : V) (a : V × V × V) : L V := do let i ← rd o "_id"; let p ← fn "_interpreters.call" [i, a.1, a.2.1, a.2.2] [(cs "restrict", .bool true)]; let m ← lift (unpackS 2 p); if m.getD 1 .none = .none then return m.getD 0 .none else ciiRaise (m.getD 1 .none)
def CiiCallee (o : V) (a : V × V × V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_id" w s y fun i s => On (w.ask "_interpreters.call" [i, a.1, a.2.1, a.2.2] s [(cs "restrict", .bool true)]) y fun p s => UnpackS 2 p w s y fun m s => (m.getD 1 .none = .none → y = (.ok (m.getD 0 .none), s)) ∧ (¬(m.getD 1 .none = .none) → CiiRaise (m.getD 1 .none) w s y)
theorem ciiCallee_iff {o a w s y} : CiiCallee o a w s y ↔ Gives (ciiCallee o a) w s y := by
  unfold CiiCallee ciiCallee; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => unpackS_iff h) fun _ _ => gives_if (gives_pure) (ciiRaise_iff)
structure CiiJob where
  self : V
  func : V
  args : List V
  kw : Names
/-- Interpreter.call(self, callable, /, *args, **kwargs) (:231-244) -/
def ciiCall (a : CiiJob) : L V := me a.self "_call" [a.func, V.list a.args, ciiKw a.kw] [] >>= fun r => return r
def CiiCall (a : CiiJob) (w : World) (s : S) (y : R V) : Prop := MethK a.self "_call" [a.func, V.list a.args, ciiKw a.kw] [] w s y fun r s => y = (.ok (r), s)
theorem ciiCall_iff {a w s y} : CiiCall a w s y ↔ Gives (ciiCall a) w s y := by
  unfold CiiCall ciiCall; exact step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
/-- Interpreter.call_in_thread(self, callable, /, *args, **kwargs) (:246-253) -/
def ciiThread (a : CiiJob) : L V := do let f ← rd a.self "_call"; let t ← fn "threading.Thread" [] [(cs "target", f), (cs "args", V.list [a.func, V.list a.args, ciiKw a.kw])]; let _ ← me t "start" [] []; return t
def CiiThread (a : CiiJob) (w : World) (s : S) (y : R V) : Prop := ReadP a.self "_call" w s y fun f s => On (w.ask "threading.Thread" [] s [(cs "target", f), (cs "args", V.list [a.func, V.list a.args, ciiKw a.kw])]) y fun t s => MethK t "start" [] [] w s y fun _ s => y = (.ok (t), s)
theorem ciiThread_iff {a w s y} : CiiThread a w s y ↔ Gives (ciiThread a) w s y := by
  unfold CiiThread ciiThread; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

