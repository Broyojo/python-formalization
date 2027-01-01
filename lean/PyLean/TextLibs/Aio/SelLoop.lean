import PyLean.TextLibs.Aio.BeState
import PyLean.TextLibs.Aio.BaseSub

/-! Lib/asyncio/selector_events.py, CPython 3.15.2: the event loop, with the laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-! ### The numbers in a mask -/
/-- `a & b` of two ints, in two's complement -/
def andI : Int → Int → Int
  | .ofNat a, .ofNat b => .ofNat (a &&& b)
  | .ofNat a, .negSucc b => .ofNat (a - (a &&& b))
  | .negSucc a, .ofNat b => .ofNat (b - (b &&& a))
  | .negSucc a, .negSucc b => .negSucc (a ||| b)
/-- `a | b` of two ints -/
def orI : Int → Int → Int
  | .ofNat a, .ofNat b => .ofNat (a ||| b)
  | .ofNat a, .negSucc b => .negSucc (b - (b &&& a))
  | .negSucc a, .ofNat b => .negSucc (a - (a &&& b))
  | .negSucc a, .negSucc b => .negSucc (a &&& b)
def bitB (o : String) (x y : Bool) : Bool := if o = "&" ∨ o = "&=" then x && y else x || y
def bitI (o : String) (x y : Int) : Int := if o = "&" ∨ o = "&=" then andI x y else orI x y
/-- `a o b`, where o is &, &= or |: of two ints, or asked when one of the two is an object -/
def bitM (o : String) (a b : V) : M V := if isObj a = true ∨ isObj b = true then call o [a, b] else match a, b with
  | .bool x, .bool y => return .bool (bitB o x y)
  | _, _ => match numOf a, numOf b with
    | some x, some y => return .int (bitI o x y)
    | _, _ => raise (typeX (cs s!"unsupported operand type(s) for {o}: '" ++ (kindName a ++ (cs "' and '" ++ (kindName b ++ cs "'")))))
def BitM {β : Type} (o : String) (a b : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop :=
  (isObj a = true ∨ isObj b = true → On (w.ask o [a, b] s) y K) ∧
  (¬(isObj a = true ∨ isObj b = true) → (∀ x z, a = .bool x → b = .bool z → K (.bool (bitB o x z)) s) ∧
    ((∀ x z, ¬(a = .bool x ∧ b = .bool z)) → (∀ x z, numOf a = some x → numOf b = some z → K (.int (bitI o x z)) s) ∧
      (numOf a = none ∨ numOf b = none → y = (.error (typeX (cs s!"unsupported operand type(s) for {o}: '" ++ (kindName a ++ (cs "' and '" ++ (kindName b ++ cs "'"))))), s))))
theorem bitM_iff {β : Type} {o a b w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : BitM o a b w s y K ↔ y = Then (bitM o a b w s) k := by
  unfold BitM bitM; rw [ite_run, then_ite]; refine if_iff (on_iff h) ?_
  split
  · rename_i x z; rw [pure_run, then_ok, ← h]
    exact ⟨fun g => g.1 x z rfl rfl, fun g => ⟨fun _ _ e f => by cases e; cases f; exact g, fun n => absurd ⟨rfl, rfl⟩ (n x z)⟩⟩
  · rename_i hn
    cases ha : numOf a with
    | none =>
      dsimp only; rw [raise_run, then_error]
      exact ⟨fun g => (g.2 fun p q c => hn p q c.1 c.2).2 (.inl rfl), fun g => ⟨fun p q c d => absurd d (hn p q c), fun _ => ⟨(fun p q c => nomatch c), fun _ => g⟩⟩⟩
    | some x => cases hb : numOf b with
      | none =>
        dsimp only; rw [raise_run, then_error]
        exact ⟨fun g => (g.2 fun p q c => hn p q c.1 c.2).2 (.inr rfl), fun g => ⟨fun p q c d => absurd d (hn p q c), fun _ => ⟨(fun p q _ c => nomatch c), fun _ => g⟩⟩⟩
      | some z =>
        dsimp only; rw [pure_run, then_ok, ← h]
        exact ⟨fun g => (g.2 fun p q c => hn p q c.1 c.2).1 x z rfl rfl, fun g => ⟨fun p q c d => absurd d (hn p q c), fun _ => ⟨fun p q c d => by cases c; cases d; exact g, fun c => by rcases c with c | c <;> nomatch c⟩⟩⟩
/-- `a -= n` for an int or an object -/
def lessM (a : V) (n : Int) : M V := if isObj a = true then call "-=" [a, .int n] else match numOf a with
  | some i => return .int (i - n)
  | none => raise (typeX (cs "unsupported operand type(s) for -=: '" ++ (kindName a ++ cs "' and 'int'")))
def LessM {β : Type} (a : V) (n : Int) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := (isObj a = true → On (w.ask "-=" [a, .int n] s) y K) ∧
  (¬isObj a = true → (∀ i, numOf a = some i → K (.int (i - n)) s) ∧ (numOf a = none → y = (.error (typeX (cs "unsupported operand type(s) for -=: '" ++ (kindName a ++ cs "' and 'int'"))), s)))
theorem lessM_iff {β : Type} {a n w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : LessM a n w s y K ↔ y = Then (lessM a n w s) k := by
  unfold LessM lessM; rw [ite_run, then_ite]; refine if_iff (on_iff h) ?_
  cases numOf a with
  | some i => dsimp only; rw [pure_run, then_ok, ← h]; exact ⟨fun g => g.1 i rfl, fun g => ⟨fun _ e => by cases e; exact g, fun e => nomatch e⟩⟩
  | none => dsimp only; rw [raise_run, then_error]; exact ⟨fun g => g.2 rfl, fun g => ⟨fun _ e => (nomatch e), fun _ => g⟩⟩
/-- READ is 1 and WRITE is 2; the pair (reader, writer) has the handle at the place of its bit. -/
def bitOf (r : Bool) : Int := if r = true then 1 else 2
def sideOf (r : Bool) (l : List V) : V := nthV l (if r = true then 0 else 1)
def pairOf (r : Bool) (new : V) (l : List V) : V := if r = true then V.list [new, nthV l 1] else V.list [nthV l 0, new]

/-! ### The selector (:42-50, 267-369) -/
/-- _test_selector_event(selector, fd, event) -/
def slTest (a : V × V × V) : L V := do match ← tryL (α := V) (me a.1 "get_key" [a.2.1] [] >>= fun k => return k) ["KeyError"] with | .inl _e => (return .bool false) | .inr k => (do let m ← rd k "events"; let v ← lift (bitM "&" m a.2.2); let b ← lift (truthM v); return .bool b)
def SlTest (a : V × V × V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => MethK a.1 "get_key" [a.2.1] [] w s z' fun k s => z' = (.ok (k), s)) ["KeyError"] y (fun _e s => y = (.ok (.bool false), s)) (fun k s => ReadP k "events" w s y fun m s => BitM "&" m a.2.2 w s y fun v s => Truth v w s y fun b s => y = (.ok (.bool b), s))
theorem slTest_iff {a w s y} : SlTest a w s y ↔ Gives (slTest a) w s y := by
  unfold SlTest slTest; exact caught_iff (fun _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (fun _ _ => gives_pure) (fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => bitM_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_pure)
/-- isinstance(v, int): an object is asked -/
def isIntL (v : V) : L Bool := if isObj v = true then askF "isinstance" [v, cls "int"] [] else return (numOf v).isSome
def IsIntL (v : V) (w : World) (s : S) (y : R Bool) : Prop := (isObj v = true → AskF "isinstance" [v, cls "int"] [] w s y) ∧ (¬isObj v = true → y = (.ok (numOf v).isSome, s))
theorem isIntL_iff {v w s y} : IsIntL v w s y ↔ Gives (isIntL v) w s y := gives_if askF_iff gives_pure
/-- int(v): a number is itself; anything else is asked -/
def asIntL (v : V) : L V := optL (numOf v) (fun i => return .int i) (fn "int" [v] [] >>= fun r => return r)
def AsIntL (v : V) (w : World) (s : S) (y : R V) : Prop := (∀ i, numOf v = some i → y = (.ok (.int i), s)) ∧ (numOf v = none → On (w.ask "int" [v] s []) y fun r s => y = (.ok r, s))
theorem asIntL_iff {v w s y} : AsIntL v w s y ↔ Gives (asIntL v) w s y := optL_iff (fun _ => gives_pure) (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure)
/-- The number of a file object (:268-275) -/
def slFileNo (v : V) : L V := do let b ← isIntL v; if b = true then return v else do match ← tryL (α := V) (do let n ← me v "fileno" [] []; asIntL n >>= fun i => return i) ["AttributeError", "TypeError", "ValueError"] with | .inl _e => (do let r ← lift (repA v); fail (builtinX "ValueError" [] (cs "Invalid file object: " ++ r))) | .inr i => (return i)
def SlFileNo (v : V) (w : World) (s : S) (y : R V) : Prop := Behind (IsIntL v w s) y fun b s => (b = true → y = (.ok (v), s)) ∧ (¬b = true → Caught (fun z' : R V => MethK v "fileno" [] [] w s z' fun n s => Behind (AsIntL n w s) z' fun i s => z' = (.ok (i), s)) ["AttributeError", "TypeError", "ValueError"] y (fun _e s => RepW w y .whole v s fun r s => y = (.error (builtinX "ValueError" [] (cs "Invalid file object: " ++ r)), s)) (fun i s => y = (.ok (i), s)))
theorem slFileNo_iff {v w s y} : SlFileNo v w s y ↔ Gives (slFileNo v) w s y := by
  unfold SlFileNo slFileNo; exact behind_iff (fun _ => isIntL_iff) fun _ _ => gives_if (gives_pure) (caught_iff (fun _ => step_iff (fun _ h => methK_iff' h) fun _ _ => behind_iff (fun _ => asIntL_iff) fun _ _ => gives_pure) (fun _ _ => step_iff (fun _ h => repW_iff h) fun _ _ => gives_raise) (fun _ _ => gives_pure))
/-- _ensure_fd_no_transport(fd) -/
def slEnsure (a : V × V) : L V := do let n ← slFileNo a.2; let d ← rd a.1 "_transports"; let t ← me d "get" [n] []; let b ← lift (truthM t); if b = true then do let c ← askB t "is_closing" [] []; if c = true then return .none else do let r ← lift (repA a.2); let q ← lift (repA t); fail (rtX (cs "File descriptor " ++ (r ++ (cs " is used by transport " ++ q)))) else return .none
def SlEnsure (a : V × V) (w : World) (s : S) (y : R V) : Prop := Behind (SlFileNo a.2 w s) y fun n s => ReadP a.1 "_transports" w s y fun d s => MethK d "get" [n] [] w s y fun t s => Truth t w s y fun b s => (b = true → Behind (AskB t "is_closing" [] [] w s) y fun c s => (c = true → y = (.ok (.none), s)) ∧ (¬c = true → RepW w y .whole a.2 s fun r s => RepW w y .whole t s fun q s => y = (.error (rtX (cs "File descriptor " ++ (r ++ (cs " is used by transport " ++ q)))), s))) ∧ (¬b = true → y = (.ok (.none), s))
theorem slEnsure_iff {a w s y} : SlEnsure a w s y ↔ Gives (slEnsure a) w s y := by
  unfold SlEnsure slEnsure; exact behind_iff (fun _ => slFileNo_iff) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (behind_iff (fun _ => askB_iff) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => repW_iff h) fun _ _ => step_iff (fun _ h => repW_iff h) fun _ _ => gives_raise)) (gives_pure)
/-- `self._selector.get_map().get(fd)` -/
def slKey (o fd : V) : L V := do let p ← rd o "_selector"; let m ← me p "get_map" [] []; me m "get" [fd] [] >>= fun k => return k
def SlKey (o fd : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_selector" w s y fun p s => MethK p "get_map" [] [] w s y fun m s => MethK m "get" [fd] [] w s y fun k s => y = (.ok (k), s)
theorem slKey_iff {o fd w s y} : SlKey o fd w s y ↔ Gives (slKey o fd) w s y := by
  unfold SlKey slKey; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
structure WatchBy where
  self : V
  fd : V
  callback : V
  args : List V
  context : Option V
/-- A handle that was there is cancelled, if any -/
def slCancel (h : V) : L V := do if h = .none then return .bool false else do let _ ← me h "cancel" [] []; return .bool true
def SlCancel (h : V) (w : World) (s : S) (y : R V) : Prop := (h = .none → y = (.ok (.bool false), s)) ∧ (¬h = .none → MethK h "cancel" [] [] w s y fun _ s => y = (.ok (.bool true), s))
theorem slCancel_iff {h w s y} : SlCancel h w s y ↔ Gives (slCancel h) w s y := by
  unfold SlCancel slCancel; exact gives_if (gives_pure) (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)
/-- _add_reader(fd, callback, *args, context=None) for r = true and _add_writer() for false (:281-294, 315-328) -/
def slAdd (r : Bool) (a : WatchBy) : L V := do let c := dflt a.context .none; let _ ← me a.self "_check_closed" [] []; let h ← fn "events.Handle" [a.callback, V.list a.args, a.self] [(cs "context",c)]; let k ← slKey a.self a.fd; if k = .none then do let p ← rd a.self "_selector"; let _ ← me p "register" [a.fd, .int (bitOf r), pairOf r h [.none, .none]] []; return h else do let m ← rd k "events"; let d ← rd k "data"; let l ← lift (unpackS 2 d); let p ← rd a.self "_selector"; let f ← rd p "modify"; let m ← lift (bitM "|" m (.int (bitOf r))); let _ ← app f [a.fd, m, pairOf r h l] []; let _ ← slCancel (sideOf r l); return h
def SlAdd (r : Bool) (a : WatchBy) (w : World) (s : S) (y : R V) : Prop := ∀ c, Arg a.context .none c → MethK a.self "_check_closed" [] [] w s y fun _ s => On (w.ask "events.Handle" [a.callback, V.list a.args, a.self] s [(cs "context",c)]) y fun h s => Behind (SlKey a.self a.fd w s) y fun k s => (k = .none → ReadP a.self "_selector" w s y fun p s => MethK p "register" [a.fd, .int (bitOf r), pairOf r h [.none, .none]] [] w s y fun _ s => y = (.ok (h), s)) ∧ (¬k = .none → ReadP k "events" w s y fun m s => ReadP k "data" w s y fun d s => UnpackS 2 d w s y fun l s => ReadP a.self "_selector" w s y fun p s => ReadP p "modify" w s y fun f s => BitM "|" m (.int (bitOf r)) w s y fun m s => Called f [a.fd, m, pairOf r h l] [] w s y fun _ s => Behind (SlCancel (sideOf r l) w s) y fun _ s => y = (.ok (h), s))
theorem slAdd_iff {r a w s y} : SlAdd r a w s y ↔ Gives (slAdd r a) w s y := by
  unfold SlAdd slAdd; exact (one_iff fun _ => arg_iff).trans (step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => behind_iff (fun _ => slKey_iff) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => unpackS_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => bitM_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => behind_iff (fun _ => slCancel_iff) fun _ _ => gives_pure))
/-- What is left of the mask is given to the selector p (:302-306, 338-342). -/
def slPut (p fd m d : V) (b : Bool) : L V := do if b = true then do let _ ← me p "modify" [fd, m, d] []; return .none else do let _ ← me p "unregister" [fd] []; return .none
def SlPut (p fd m d : V) (b : Bool) (w : World) (s : S) (y : R V) : Prop := (b = true → MethK p "modify" [fd, m, d] [] w s y fun _ s => y = (.ok (.none), s)) ∧ (¬b = true → MethK p "unregister" [fd] [] w s y fun _ s => y = (.ok (.none), s))
theorem slPut_iff {p fd m d b w s y} : SlPut p fd m d b w s y ↔ Gives (slPut p fd m d b) w s y := by
  unfold SlPut slPut; exact gives_if (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)
/-- _remove_reader(fd) for r = true and _remove_writer(fd) for false (:296-313, 330-349) -/
def slRemove (r : Bool) (a : V × V) : L V := do let c ← askB a.1 "is_closed" [] []; if c = true then return .bool false else do let k ← slKey a.1 a.2; if k = .none then return .bool false else do let m ← rd k "events"; let d ← rd k "data"; let l ← lift (unpackS 2 d); let m ← lift (bitM "&=" m (.int (-1 - bitOf r))); let b ← lift (truthM m); let p ← rd a.1 "_selector"; let _ ← slPut p a.2 m (pairOf r .none l) b; slCancel (sideOf r l)
def SlRemove (r : Bool) (a : V × V) (w : World) (s : S) (y : R V) : Prop := Behind (AskB a.1 "is_closed" [] [] w s) y fun c s => (c = true → y = (.ok (.bool false), s)) ∧ (¬c = true → Behind (SlKey a.1 a.2 w s) y fun k s => (k = .none → y = (.ok (.bool false), s)) ∧ (¬k = .none → ReadP k "events" w s y fun m s => ReadP k "data" w s y fun d s => UnpackS 2 d w s y fun l s => BitM "&=" m (.int (-1 - bitOf r)) w s y fun m s => Truth m w s y fun b s => ReadP a.1 "_selector" w s y fun p s => Behind (SlPut p a.2 m (pairOf r .none l) b w s) y fun _ s => SlCancel (sideOf r l) w s y))
theorem slRemove_iff {r a w s y} : SlRemove r a w s y ↔ Gives (slRemove r a) w s y := by
  unfold SlRemove slRemove; exact behind_iff (fun _ => askB_iff) fun _ _ => gives_if (gives_pure) (behind_iff (fun _ => slKey_iff) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => unpackS_iff h) fun _ _ => step_iff (fun _ h => bitM_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => slPut_iff) fun _ _ => slCancel_iff))
/-- add_reader(fd, callback, *args) and add_writer() (:351-354, 361-364) -/
def slAddPub (r : Bool) (a : WatchBy) : L V := do let _ ← me a.self "_ensure_fd_no_transport" [a.fd] []; let _ ← me a.self (if r = true then "_add_reader" else "_add_writer") (a.fd::a.callback::a.args) []; return .none
def SlAddPub (r : Bool) (a : WatchBy) (w : World) (s : S) (y : R V) : Prop := MethK a.self "_ensure_fd_no_transport" [a.fd] [] w s y fun _ s => MethK a.self (if r = true then "_add_reader" else "_add_writer") (a.fd::a.callback::a.args) [] w s y fun _ s => y = (.ok (.none), s)
theorem slAddPub_iff {r a w s y} : SlAddPub r a w s y ↔ Gives (slAddPub r a) w s y := by
  unfold SlAddPub slAddPub; exact step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
/-- remove_reader(fd) and remove_writer(fd) (:356-359, 366-369) -/
def slRemovePub (r : Bool) (a : V × V) : L V := do let _ ← me a.1 "_ensure_fd_no_transport" [a.2] []; me a.1 (if r = true then "_remove_reader" else "_remove_writer") [a.2] [] >>= fun v => return v
def SlRemovePub (r : Bool) (a : V × V) (w : World) (s : S) (y : R V) : Prop := MethK a.1 "_ensure_fd_no_transport" [a.2] [] w s y fun _ s => MethK a.1 (if r = true then "_remove_reader" else "_remove_writer") [a.2] [] w s y fun v s => y = (.ok (v), s)
theorem slRemovePub_iff {r a w s y} : SlRemovePub r a w s y ↔ Gives (slRemovePub r a) w s y := by
  unfold SlRemovePub slRemovePub; exact step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
/-- One half of a member of _process_events() (:752-761) -/
def slEvent (r : Bool) (o f m h : V) : L Unit := do let v ← lift (bitM "&" m (.int (bitOf r))); let b ← lift (truthM v); whenL (b && decide (h ≠ .none)) (do let c ← flagL h "_cancelled"; if c = true then do let _ ← me o (if r = true then "_remove_reader" else "_remove_writer") [f] []; return () else do let _ ← me o "_add_callback" [h] []; return ())
def SlEvent (r : Bool) (o f m h : V) (w : World) (s : S) (y : R Unit) : Prop := BitM "&" m (.int (bitOf r)) w s y fun v s => Truth v w s y fun b s => WhenL (b && decide (h ≠ .none)) (fun s z' => Behind (FlagL h "_cancelled" w s) z' fun c s => (c = true → MethK o (if r = true then "_remove_reader" else "_remove_writer") [f] [] w s z' fun _ s => z' = (.ok (()), s)) ∧ (¬c = true → MethK o "_add_callback" [h] [] w s z' fun _ s => z' = (.ok (()), s))) s y
theorem slEvent_iff {r o f m h w s y} : SlEvent r o f m h w s y ↔ Gives (slEvent r o f m h) w s y := by
  unfold SlEvent slEvent; exact step_iff (fun _ h => bitM_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => whenL_iff fun _ _ => behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)
/-- _process_events(event_list) (:749-761) -/
def slEvents (a : V × V) : L V := do let _ ← forL a.2 () fun _ x => (do let u ← lift (unpackS 2 x); let f ← rd (nthV u 0) "fileobj"; let d ← rd (nthV u 0) "data"; let l ← lift (unpackS 2 d); let _ ← slEvent true a.1 f (nthV u 1) (nthV l 0); let _ ← slEvent false a.1 f (nthV u 1) (nthV l 1); return () : L Unit); return .none
def SlEvents (a : V × V) (w : World) (s : S) (y : R V) : Prop := For a.2 () (fun _ x s z' => UnpackS 2 x w s z' fun u s => ReadP (nthV u 0) "fileobj" w s z' fun f s => ReadP (nthV u 0) "data" w s z' fun d s => UnpackS 2 d w s z' fun l s => Behind (SlEvent true a.1 f (nthV u 1) (nthV l 0) w s) z' fun _ s => Behind (SlEvent false a.1 f (nthV u 1) (nthV l 1) w s) z' fun _ s => z' = (.ok (()), s)) w s y fun _ s => y = (.ok (.none), s)
theorem slEvents_iff {a w s y} : SlEvents a w s y ↔ Gives (slEvents a) w s y := by
  unfold SlEvents slEvents; exact for_iff (fun _ _ _ _ => step_iff (fun _ h => unpackS_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => unpackS_iff h) fun _ _ => behind_iff (fun _ => slEvent_iff) fun _ _ => behind_iff (fun _ => slEvent_iff) fun _ _ => gives_pure) fun _ _ => gives_pure
/-- _stop_serving(sock) (:763-765) -/
def slStop (a : V × V) : L V := do let f ← rd a.1 "_remove_reader"; let n ← me a.2 "fileno" [] []; let _ ← app f [n] []; let _ ← me a.2 "close" [] []; return .none
def SlStop (a : V × V) (w : World) (s : S) (y : R V) : Prop := ReadP a.1 "_remove_reader" w s y fun f s => MethK a.2 "fileno" [] [] w s y fun n s => Called f [n] [] w s y fun _ s => MethK a.2 "close" [] [] w s y fun _ s => y = (.ok (.none), s)
theorem slStop_iff {a w s y} : SlStop a w s y ↔ Gives (slStop a) w s y := by
  unfold SlStop slStop; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure

/-! ### The loop and its self-pipe (:59-67, 100-158) -/
/-- The selector that is given, or a new one -/
def slSelector (p : V) : L V := do if p = .none then fn "selectors.DefaultSelector" [] [] >>= fun q => return q else return p
def SlSelector (p : V) (w : World) (s : S) (y : R V) : Prop := (p = .none → On (w.ask "selectors.DefaultSelector" [] s []) y fun q s => y = (.ok (q), s)) ∧ (¬p = .none → y = (.ok (p), s))
theorem slSelector_iff {p w s y} : SlSelector p w s y ↔ Gives (slSelector p) w s y := by
  unfold SlSelector slSelector; exact gives_if (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (gives_pure)
/-- __init__(selector=None); super().__init__() is that of BaseEventLoop. -/
def slInit (a : V × Option V) : L V := do let p := dflt a.2 .none; let _ ← beMake a.1; let p ← slSelector p; let c ← rd p "__class__"; let n ← rd c "__name__"; let _ ← fn "logger.debug" [st "Using selector: %s",n] []; let _ ← sets a.1 "_selector" p; let _ ← me a.1 "_make_self_pipe" [] []; let d ← fn "weakref.WeakValueDictionary" [] []; let _ ← sets a.1 "_transports" d; return .none
def SlInit (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ p, Arg a.2 .none p → Behind (BeMake a.1 w s) y fun _ s => Behind (SlSelector p w s) y fun p s => ReadP p "__class__" w s y fun c s => ReadP c "__name__" w s y fun n s => On (w.ask "logger.debug" [st "Using selector: %s",n] s []) y fun _ s => Put a.1 "_selector" p w s y fun s => MethK a.1 "_make_self_pipe" [] [] w s y fun _ s => On (w.ask "weakref.WeakValueDictionary" [] s []) y fun d s => Put a.1 "_transports" d w s y fun s => y = (.ok (.none), s)
theorem slInit_iff {a w s y} : SlInit a w s y ↔ Gives (slInit a) w s y := by
  unfold SlInit slInit; exact (one_iff fun _ => arg_iff).trans (behind_iff (fun _ => beMake_iff) fun _ _ => behind_iff (fun _ => slSelector_iff) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure)
/-- close(); super().close() is that of BaseEventLoop. -/
def slClose (o : V) : L V := do let b ← askB o "is_running" [] []; if b = true then fail (rtX (cs "Cannot close a running event loop")) else do let b ← askB o "is_closed" [] []; if b = true then return .none else do let _ ← me o "_close_self_pipe" [] []; let _ ← beClose o; let p ← rd o "_selector"; if p = .none then return .none else do let p ← rd o "_selector"; let _ ← me p "close" [] []; let _ ← sets o "_selector" .none; return .none
def SlClose (o : V) (w : World) (s : S) (y : R V) : Prop := Behind (AskB o "is_running" [] [] w s) y fun b s => (b = true → y = (.error (rtX (cs "Cannot close a running event loop")), s)) ∧ (¬b = true → Behind (AskB o "is_closed" [] [] w s) y fun b s => (b = true → y = (.ok (.none), s)) ∧ (¬b = true → MethK o "_close_self_pipe" [] [] w s y fun _ s => Behind (BeClose o w s) y fun _ s => ReadP o "_selector" w s y fun p s => (p = .none → y = (.ok (.none), s)) ∧ (¬p = .none → ReadP o "_selector" w s y fun p s => MethK p "close" [] [] w s y fun _ s => Put o "_selector" .none w s y fun s => y = (.ok (.none), s))))
theorem slClose_iff {o w s y} : SlClose o w s y ↔ Gives (slClose o) w s y := by
  unfold SlClose slClose; exact behind_iff (fun _ => askB_iff) fun _ _ => gives_if (gives_raise) (behind_iff (fun _ => askB_iff) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => methK_iff' h) fun _ _ => behind_iff (fun _ => beClose_iff) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure)))
/-- _close_self_pipe() -/
def slPipeEnd (o : V) : L V := do let f ← rd o "_remove_reader"; let q ← rd o "_ssock"; let n ← me q "fileno" [] []; let _ ← app f [n] []; let q ← rd o "_ssock"; let _ ← me q "close" [] []; let _ ← sets o "_ssock" .none; let q ← rd o "_csock"; let _ ← me q "close" [] []; let _ ← sets o "_csock" .none; let i ← rd o "_internal_fds"; let i ← lift (lessM i 1); let _ ← sets o "_internal_fds" i; return .none
def SlPipeEnd (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_remove_reader" w s y fun f s => ReadP o "_ssock" w s y fun q s => MethK q "fileno" [] [] w s y fun n s => Called f [n] [] w s y fun _ s => ReadP o "_ssock" w s y fun q s => MethK q "close" [] [] w s y fun _ s => Put o "_ssock" .none w s y fun s => ReadP o "_csock" w s y fun q s => MethK q "close" [] [] w s y fun _ s => Put o "_csock" .none w s y fun s => ReadP o "_internal_fds" w s y fun i s => LessM i 1 w s y fun i s => Put o "_internal_fds" i w s y fun s => y = (.ok (.none), s)
theorem slPipeEnd_iff {o w s y} : SlPipeEnd o w s y ↔ Gives (slPipeEnd o) w s y := by
  unfold SlPipeEnd slPipeEnd; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => lessM_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure
/-- _make_self_pipe() -/
def slPipe (o : V) : L V := do let p ← fn "socket.socketpair" [] []; let l ← lift (unpackS 2 p); let _ ← sets o "_ssock" (nthV l 0); let _ ← sets o "_csock" (nthV l 1); let q ← rd o "_ssock"; let _ ← me q "setblocking" [.bool false] []; let q ← rd o "_csock"; let _ ← me q "setblocking" [.bool false] []; let i ← rd o "_internal_fds"; let i ← lift (plusM "+=" i (.int 1)); let _ ← sets o "_internal_fds" i; let f ← rd o "_add_reader"; let q ← rd o "_ssock"; let n ← me q "fileno" [] []; let r ← rd o "_read_from_self"; let _ ← app f [n,r] []; return .none
def SlPipe (o : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "socket.socketpair" [] s []) y fun p s => UnpackS 2 p w s y fun l s => Put o "_ssock" (nthV l 0) w s y fun s => Put o "_csock" (nthV l 1) w s y fun s => ReadP o "_ssock" w s y fun q s => MethK q "setblocking" [.bool false] [] w s y fun _ s => ReadP o "_csock" w s y fun q s => MethK q "setblocking" [.bool false] [] w s y fun _ s => ReadP o "_internal_fds" w s y fun i s => PlusAt "+=" i (.int 1) w s y fun i s => Put o "_internal_fds" i w s y fun s => ReadP o "_add_reader" w s y fun f s => ReadP o "_ssock" w s y fun q s => MethK q "fileno" [] [] w s y fun n s => ReadP o "_read_from_self" w s y fun r s => Called f [n,r] [] w s y fun _ s => y = (.ok (.none), s)
theorem slPipe_iff {o w s y} : SlPipe o w s y ↔ Gives (slPipe o) w s y := by
  unfold SlPipe slPipe; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => unpackS_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => plusAt_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure
/-- _process_self_data(data) -/
def slData (_a : V × V) : L V := return .none
def SlData (_a : V × V) (_ : World) (s : S) (y : R V) : Prop := y = (.ok (.none), s)
theorem slData_iff {_a w s y} : SlData _a w s y ↔ Gives (slData _a) w s y := by
  unfold SlData slData; exact gives_pure
/-- One turn of _read_from_self() (:131-140) -/
def slRead (o : V) (_ : Unit) : L (Unit ⊕ V) := do match ← tryL (α := Bool) (do let q ← rd o "_ssock"; let d ← me q "recv" [.int 4096] []; let b ← lift (truthM d); if b = true then do let _ ← me o "_process_self_data" [d] []; return true else return false) ["InterruptedError", "BlockingIOError"] with | .inl e => (do if e.is "InterruptedError" = true then return .inl () else return .inr .none) | .inr b => (do if b = true then return .inl () else return .inr .none)
def SlRead (o : V) (w : World) (_ : Unit) (s : S) (y : R (Unit ⊕ V)) : Prop := Caught (fun z' : R Bool => ReadP o "_ssock" w s z' fun q s => MethK q "recv" [.int 4096] [] w s z' fun d s => Truth d w s z' fun b s => (b = true → MethK o "_process_self_data" [d] [] w s z' fun _ s => z' = (.ok (true), s)) ∧ (¬b = true → z' = (.ok (false), s))) ["InterruptedError", "BlockingIOError"] y (fun e s => (e.is "InterruptedError" = true → y = (.ok (.inl ()), s)) ∧ (¬(e.is "InterruptedError" = true) → y = (.ok (.inr .none), s))) (fun b s => (b = true → y = (.ok (.inl ()), s)) ∧ (¬b = true → y = (.ok (.inr .none), s)))
theorem slRead_iff {o w u s y} : SlRead o w u s y ↔ Gives (slRead o u) w s y := by
  unfold SlRead slRead; exact caught_iff (fun _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (gives_pure)) (fun _ _ => gives_if (gives_pure) (gives_pure)) (fun _ _ => gives_if (gives_pure) (gives_pure))
/-- _read_from_self() -/
def slReadAll (o : V) : L V := loop (slRead o) () >>= fun v => return v
def SlReadAll (o : V) (w : World) (s : S) (y : R V) : Prop := Behind (Runs (SlRead o w) () s) y fun v s => y = (.ok (v), s)
theorem slReadAll_iff {o w s y} : SlReadAll o w s y ↔ Gives (slReadAll o) w s y := by
  unfold SlReadAll slReadAll; exact behind_iff (fun _ => gives_loop (At := SlRead _ w) (step := slRead _) fun _ _ _ => slRead_iff) fun _ _ => gives_pure
/-- _write_to_self() -/
def slWrite (o : V) : L V := do let c ← rd o "_csock"; if c = .none then return .none else do match ← tryL (α := V) (do let _ ← me c "send" [bytesV [0]] []; return .none) ["OSError"] with | .inl e => (do let d ← flagL o "_debug"; let _ ← whenL d (do let _ ← fn "logger.debug" [st "Fail to write a null byte into the self-pipe socket"] ((cs "exc_info",.bool true)::handling e); return ()); return .none) | .inr _v => (return .none)
def SlWrite (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_csock" w s y fun c s => (c = .none → y = (.ok (.none), s)) ∧ (¬c = .none → Caught (fun z' : R V => MethK c "send" [bytesV [0]] [] w s z' fun _ s => z' = (.ok (.none), s)) ["OSError"] y (fun e s => Behind (FlagL o "_debug" w s) y fun d s => Behind (WhenL d (fun s z' => On (w.ask "logger.debug" [st "Fail to write a null byte into the self-pipe socket"] s ((cs "exc_info",.bool true)::handling e)) z' fun _ s => z' = (.ok (()), s)) s) y fun _ s => y = (.ok (.none), s)) (fun _v s => y = (.ok (.none), s)))
theorem slWrite_iff {o w s y} : SlWrite o w s y ↔ Gives (slWrite o) w s y := by
  unfold SlWrite slWrite; exact step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (gives_pure) (caught_iff (fun _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (fun _ _ => behind_iff (fun _ => flagL_iff) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) fun _ _ => gives_pure) (fun _ _ => gives_pure))
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

