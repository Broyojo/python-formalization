import PyLean.TextLibs.Ut.Magic

/-! Lib/unittest/mock.py:3081-3154, CPython 3.15.2: ThreadingMixin, with its laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- `kw.get(n)` -/
def kwGet (kw : Names) (n : String) : V := ((kw.find? fun p => decide (p.1 = cs n)).map (·.2)).getD .none
/-- `kw[n] = v`: a name that is there keeps its place. -/
def kwPut (n : String) (v : V) : Names → Names
  | [] => [(cs n, v)]
  | p :: l => if p.1 = cs n then (p.1, v) :: l else p :: kwPut n v l
/-- `kw[n]` -/
def kwItem (kw : Names) (n : String) : M V := match kw.find? fun p => decide (p.1 = cs n) with | some p => return p.2 | none => raise (builtinX "KeyError" ["LookupError"] (cs "'" ++ (cs n ++ cs "'")))
def KwItem {β : Type} (kw : Names) (n : String) (s : S) (y : R β) (K : V → Prop) : Prop := (∀ p, kw.find? (fun p => decide (p.1 = cs n)) = some p → K p.2) ∧ (kw.find? (fun p => decide (p.1 = cs n)) = none → y = (.error (builtinX "KeyError" ["LookupError"] (cs "'" ++ (cs n ++ cs "'"))), s))
theorem kwItem_iff {β : Type} {kw n w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v, K v ↔ y = k v s) : KwItem kw n s y K ↔ y = Then (kwItem kw n w s) k := by
  unfold KwItem kwItem; cases kw.find? fun p => decide (p.1 = cs n) with
  | some p => exact Iff.trans ⟨fun l => l.1 p rfl, fun l => ⟨fun _ q => (by cases q; exact l), fun q => by cases q⟩⟩ (h _)
  | none => exact ⟨fun l => l.2 rfl, fun l => ⟨fun _ q => (by cases q), fun _ => l⟩⟩
def thChild (_o : V) (kw : Names) : M V := do
  if (← isA "isinstance" [kwGet kw "parent", cls "ThreadingMixin"]) = true then do let p ← kwItem kw "parent"; let t ← readP p "_mock_wait_timeout"; call "super()._get_child_mock" [] (kwPut "timeout" t kw)
  else if (← isA "isinstance" [kwGet kw "_new_parent", cls "ThreadingMixin"]) = true then do let p ← kwItem kw "_new_parent"; let t ← readP p "_mock_wait_timeout"; call "super()._get_child_mock" [] (kwPut "timeout" t kw)
  else call "super()._get_child_mock" [] kw
def ThChildAt (_o : V) (kw : Names) (w : World) (s : S) (y : R V) : Prop :=
  IsA "isinstance" [kwGet kw "parent", .meth (cs "ThreadingMixin")] w s y fun b s => (b = true → KwItem kw "parent" s y fun p => ReadP p "_mock_wait_timeout" w s y fun t s => y = w.ask "super()._get_child_mock" [] s (kwPut "timeout" t kw)) ∧ (¬b = true →
    IsA "isinstance" [kwGet kw "_new_parent", .meth (cs "ThreadingMixin")] w s y fun b s => (b = true → KwItem kw "_new_parent" s y fun p => ReadP p "_mock_wait_timeout" w s y fun t s => y = w.ask "super()._get_child_mock" [] s (kwPut "timeout" t kw)) ∧ (¬b = true →
      y = w.ask "super()._get_child_mock" [] s kw))
theorem thChild_iff {o k w s y} : ThChildAt o k w s y ↔ y = thChild o k w s := by
  unfold ThChildAt thChild; simp only [bind_run, ite_run]
  exact isA_iff fun _ _ => if_iff (kwItem_iff fun _ => readP_iff fun _ _ => Iff.rfl) (isA_iff fun _ _ => if_iff (kwItem_iff fun _ => readP_iff fun _ _ => Iff.rfl) Iff.rfl)

/-- A method without `/` behind self: the keyword self is an error of the call. -/
def onlySelf (f : String) (kw : Names) (m : M V) : M V := if kw.any (fun p => decide (p.1 = cs "self")) = true then raise (typeX (cs "ThreadingMixin." ++ (cs f ++ cs "() got multiple values for argument 'self'"))) else m
def OnlySelf (f : String) (kw : Names) (s : S) (y : R V) (K : Prop) : Prop := (kw.any (fun p => decide (p.1 = cs "self")) = true → y = (.error (builtinX "TypeError" [] (cs "ThreadingMixin." ++ (cs f ++ cs "() got multiple values for argument 'self'"))), s)) ∧ (¬kw.any (fun p => decide (p.1 = cs "self")) = true → K)
theorem onlySelf_iff {f kw m w s y} {K : Prop} (h : K ↔ y = m w s) : OnlySelf f kw s y K ↔ y = onlySelf f kw m w s := by unfold OnlySelf onlySelf; rw [ite_run]; exact if_iff Iff.rfl h
/-- `self.__dict__[n] = v` -/
def keep (o : V) (n : String) (v : V) : M V := do let d ← readP o "__dict__"; call "[]=" [d, .str (cs n), v]
def Keep {β : Type} (o : V) (n : String) (v : V) (w : World) (s : S) (y : R β) (K : S → Prop) : Prop := ReadP o "__dict__" w s y fun d s => On (w.ask "[]=" [d, .str (cs n), v] s) y fun _ s => K s
theorem keep_iff {β : Type} {o n v w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K s ↔ y = k v s) : Keep o n v w s y K ↔ y = Then (keep o n v w s) k := by
  unfold Keep keep; rw [bind_run, then_then]; exact readP_iff fun _ _ => on_iff h
def thInitB (o : V) (args : List V) (timeout : Option V) (kw : Names) : M V := do
  let _ ← call "super().__init__" args kw
  let rest (t : V) : M V := do
    let e ← call "threading.Event"; let _ ← keep o "_mock_event" e; let _ ← keep o "_mock_calls_events" (← newM 0 .nil)
    let l ← call "threading.Lock"; let _ ← keep o "_mock_calls_events_lock" l; let _ ← keep o "_mock_wait_timeout" t
    return .none
  match timeout with | some t => rest t | none => do rest (← readP o "DEFAULT_TIMEOUT")
def ThInitAtB (o : V) (args : List V) (timeout : Option V) (kw : Names) (w : World) (s : S) (y : R V) : Prop := On (w.ask "super().__init__" args s kw) y fun _ s =>
  let rest := fun (t : V) s => On (w.ask "threading.Event" [] s) y fun e s => Keep o "_mock_event" e w s y fun s => Keep o "_mock_calls_events" (newV s 0 .nil) w s y fun s =>
    On (w.ask "threading.Lock" [] s) y fun l s => Keep o "_mock_calls_events_lock" l w s y fun s => Keep o "_mock_wait_timeout" t w s y fun s => y = (.ok .none, s)
  (∀ t, timeout = some t → rest t s) ∧ (timeout = none → ReadP o "DEFAULT_TIMEOUT" w s y fun t s => rest t s)
theorem thInitB_iff {o a t k w s y} : ThInitAtB o a t k w s y ↔ y = thInitB o a t k w s := by
  unfold ThInitAtB thInitB; rw [bind_run]; refine on_iff fun _ s => ?_
  cases t with
  | some t =>
    refine Iff.trans ⟨fun l => l.1 t rfl, fun l => ⟨fun _ q => (by cases q; exact l), fun q => by cases q⟩⟩ ?_
    simp only [bind_run]; exact on_iff fun _ _ => keep_iff fun _ _ => keep_iff fun _ _ => on_iff fun _ _ => keep_iff fun _ _ => keep_iff fun _ _ => Iff.rfl
  | none =>
    refine Iff.trans ⟨fun l => l.2 rfl, fun l => ⟨fun _ q => (by cases q), fun _ => l⟩⟩ ?_
    simp only [bind_run]; exact readP_iff fun _ _ => on_iff fun _ _ => keep_iff fun _ _ => keep_iff fun _ _ => on_iff fun _ _ => keep_iff fun _ _ => keep_iff fun _ _ => Iff.rfl
def thReset (o : V) (args : List V) (kw : Names) : M V := do
  let _ ← call "super().reset_mock" args kw; let e ← call "threading.Event"; let _ ← keep o "_mock_event" e; let _ ← keep o "_mock_calls_events" (← newM 0 .nil); return .none
def ThResetAt (o : V) (args : List V) (kw : Names) (w : World) (s : S) (y : R V) : Prop := On (w.ask "super().reset_mock" args s kw) y fun _ s => On (w.ask "threading.Event" [] s) y fun e s =>
  Keep o "_mock_event" e w s y fun s => Keep o "_mock_calls_events" (newV s 0 .nil) w s y fun s => y = (.ok .none, s)
theorem thReset_iff {o a k w s y} : ThResetAt o a k w s y ↔ y = thReset o a k w s := by unfold ThResetAt thReset; simp only [bind_run]; exact on_iff fun _ _ => on_iff fun _ _ => keep_iff fun _ _ => keep_iff fun _ _ => Iff.rfl

/-! ### The lock and the events -/
/-- What leaves `with l:`, r, behind the __exit__ of l; a lock swallows no exception. -/
def lockLeft (l : V) (r : R V) (w : World) : R V := Then (w.ask "__exit__" [l] r.2) fun _ s => (r.1, s)
def LockLeft (l : V) (r z : R V) (w : World) : Prop := On (w.ask "__exit__" [l] r.2) z fun _ s => z = (r.1, s)
theorem lockLeft_iff {l r z w} : LockLeft l r z w ↔ z = lockLeft l r w := on_iff fun _ _ => Iff.rfl
/-- `with self._mock_calls_events_lock:` and m in it -/
def locked (o : V) (m : M V) : M V := do let l ← readP o "_mock_calls_events_lock"; let _ ← call "__enter__" [l]; fun w s => lockLeft l (m w s) w
def Locked (o : V) (At : S → R V → Prop) (w : World) (s : S) (y : R V) : Prop := ReadP o "_mock_calls_events_lock" w s y fun l s => On (w.ask "__enter__" [l] s) y fun _ s => ∀ r, At s r → LockLeft l r y w
theorem locked_iff {o m At w s y} (h : ∀ s r, At s r ↔ r = m w s) : Locked o At w s y ↔ y = locked o m w s := by
  unfold Locked locked; simp only [bind_run]
  refine readP_iff fun _ _ => on_iff fun _ s => ?_
  exact ⟨fun l => lockLeft_iff.1 (l _ ((h _ _).2 rfl)), fun l r q => by rw [(h _ _).1 q]; exact lockLeft_iff.2 l⟩
/-- The first event whose two are equal to args and kwargs; the second is asked only when the first is equal. -/
def findEvent (a k : V) : List V → M (Option V)
  | [] => return none
  | x :: l => do
    let (b, c, e) ← unpack3 x
    if (← isA "==" [b, a]) = true then do if (← isA "==" [c, k]) = true then return some e else findEvent a k l
    else findEvent a k l
def FindEvent (a k : V) (w : World) (y : R V) (K : Option V → S → Prop) : List V → S → Prop
  | [], s => K none s
  | x :: l, s => Unpack3 x w s y fun b c e s => IsA "==" [b, a] w s y fun q s => (q = true → IsA "==" [c, k] w s y fun q s => (q = true → K (some e) s) ∧ (¬q = true → FindEvent a k w y K l s)) ∧ (¬q = true → FindEvent a k w y K l s)
theorem findEvent_iff {a b w y K} {k : Option V → S → R V} (h : ∀ v s, K v s ↔ y = k v s) : ∀ {l s}, FindEvent a b w y K l s ↔ y = Then (findEvent a b l w s) k
  | [], s => h _ _
  | x :: l, s => by
    unfold FindEvent findEvent; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]
    exact unpack3_iff fun _ _ _ _ => isA_iff fun _ _ => if_iff (isA_iff fun _ _ => if_iff (h _ _) (findEvent_iff h)) (findEvent_iff h)
def eventIn (o a k : V) : M V := do
  let l ← iterM (← readP o "_mock_calls_events")
  match ← findEvent a k l with
  | some e => return e
  | none => do let e ← call "threading.Event"; let _ ← meth (← readP o "_mock_calls_events") "append" [V.list [a, k, e]]; return e
def EventIn (o a k : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_mock_calls_events" w s y fun l s => Iter l w s y fun l s => FindEvent a k w y (fun e s =>
  (∀ v, e = some v → y = (.ok v, s)) ∧ (e = none → On (w.ask "threading.Event" [] s) y fun n s => ReadP o "_mock_calls_events" w s y fun l s => Meth l "append" [.cons a (.cons k (.cons n .nil))] w s y fun _ s => y = (.ok n, s))) l s
theorem eventIn_iff {o a k w s y} : EventIn o a k w s y ↔ y = eventIn o a k w s := by
  unfold EventIn eventIn; simp only [bind_run]
  refine readP_iff fun _ _ => iter_iff fun _ _ => findEvent_iff fun e s => ?_
  cases e with
  | some e => exact ⟨fun l => l.1 e rfl, fun l => ⟨fun _ q => (by cases q; exact l), fun q => by cases q⟩⟩
  | none =>
    refine Iff.trans ⟨fun l => l.2 rfl, fun l => ⟨fun _ q => (by cases q), fun _ => l⟩⟩ ?_
    simp only [bind_run]; exact on_iff fun _ _ => readP_iff fun _ _ => meth_iff fun _ _ => Iff.rfl
def getEvent (o a k : V) : M V := locked o (eventIn o a k)
def GetEventAt (o a k : V) (w : World) (s : S) (y : R V) : Prop := Locked o (fun s r => EventIn o a k w s r) w s y
theorem getEvent_iff {o a k w s y} : GetEventAt o a k w s y ↔ y = getEvent o a k w s := locked_iff fun _ _ => eventIn_iff
/-- `self.__get_event`, by its mangled name -/
def eventName : String := "_ThreadingMixin__get_event"
def thCallB (o : V) (args : List V) (kw : Names) : M V := do
  let r ← call "super()._mock_call" args kw; let e ← meth o eventName [V.list args, dictV kw]; let _ ← meth e "set"; let _ ← meth (← readP o "_mock_event") "set"; return r
def ThCallAtB (o : V) (args : List V) (kw : Names) (w : World) (s : S) (y : R V) : Prop := On (w.ask "super()._mock_call" args s kw) y fun r s => Meth o "_ThreadingMixin__get_event" [V.list args, dictV kw] w s y fun e s => Meth e "set" [] w s y fun _ s =>
  ReadP o "_mock_event" w s y fun e s => Meth e "set" [] w s y fun _ s => y = (.ok r, s)
theorem thCallB_iff {o a k w s y} : ThCallAtB o a k w s y ↔ y = thCallB o a k w s := by unfold ThCallAtB thCallB eventName; simp only [bind_run]; exact on_iff fun _ _ => meth_iff fun _ _ => meth_iff fun _ _ => readP_iff fun _ _ => meth_iff fun _ _ => Iff.rfl
def thInc (o : V) (args : List V) (kw : Names) : M V := locked o (do let _ ← call "super()._increment_mock_call" args kw; return .none)
def ThIncAt (o : V) (args : List V) (kw : Names) (w : World) (s : S) (y : R V) : Prop := Locked o (fun s r => On (w.ask "super()._increment_mock_call" args s kw) r fun _ s => r = (.ok .none, s)) w s y
theorem thInc_iff {o a k w s y} : ThIncAt o a k w s y ↔ y = thInc o a k w s := locked_iff fun _ _ => by rw [bind_run]; exact on_iff fun _ _ => Iff.rfl

/-! ### wait_until_called, wait_until_any_call_with -/
def waitFor (o t : V) : M V := do
  if (← truthM (← methK (← readP o "_mock_event") "wait" [] [(cs "timeout", t)])) = true then return .none
  else do
    let n ← readP o "_mock_name"
    let a ← shown (if (← truthM n) = true then n else st "mock"); let b ← shown t
    raise (failT (a ++ (cs " was not called before timeout(" ++ (b ++ cs ")."))))
def WaitFor (o t : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_mock_event" w s y fun e s => MethK e "wait" [] [(cs "timeout", t)] w s y fun r s => Truth r w s y fun b s => (b = true → y = (.ok .none, s)) ∧ (¬b = true →
  ReadP o "_mock_name" w s y fun n s => Truth n w s y fun b s => ∀ m, (b = true → m = n) ∧ (¬b = true → m = .str (cs "mock")) → Shown m w s y fun a s => Shown t w s y fun b s =>
    y = (.error (builtinX "AssertionError" [] (a ++ (cs " was not called before timeout(" ++ (b ++ cs ").")))), s))
theorem waitFor_iff {o t w s y} : WaitFor o t w s y ↔ y = waitFor o t w s := by
  unfold WaitFor waitFor; simp only [bind_run, ite_run, pure_run]
  refine readP_iff fun _ _ => methK_iff fun _ _ => truth_iff fun _ _ => if_iff Iff.rfl (readP_iff fun n _ => truth_iff fun b _ => ?_)
  refine (one_iff (c := if b = true then n else st "mock") fun m => ?_).trans (shown_iff fun _ _ => shown_iff fun _ _ => Iff.rfl)
  by_cases p : b = true
  · simp only [p, if_true, true_implies, not_true_eq_false, false_implies, and_true]
  · simp only [p, if_false, false_implies, not_false_eq_true, true_implies, true_and, Bool.false_eq_true]; exact Iff.rfl
def waitCalled (o : V) (timeout : Option V) : M V := match timeout with | some t => waitFor o t | none => do waitFor o (← readP o "_mock_wait_timeout")
def WaitCalledAt (o : V) (timeout : Option V) (w : World) (s : S) (y : R V) : Prop := (∀ t, timeout = some t → WaitFor o t w s y) ∧ (timeout = none → ReadP o "_mock_wait_timeout" w s y fun t s => WaitFor o t w s y)
theorem waitCalled_iff {o t w s y} : WaitCalledAt o t w s y ↔ y = waitCalled o t w s := by
  unfold WaitCalledAt waitCalled; cases t with
  | some t => exact Iff.trans ⟨fun l => l.1 t rfl, fun l => ⟨fun _ q => (by cases q; exact l), fun q => by cases q⟩⟩ waitFor_iff
  | none => refine Iff.trans ⟨fun l => l.2 rfl, fun l => ⟨fun _ q => (by cases q), fun _ => l⟩⟩ ?_; dsimp only; rw [bind_run]; exact readP_iff fun _ _ => waitFor_iff
def waitAnyB (o : V) (args : List V) (kw : Names) : M V := do
  let e ← meth o eventName [V.list args, dictV kw]
  let f ← readP e "wait"; let t ← readP o "_mock_wait_timeout"
  if (← truthM (← callV f [] [(cs "timeout", t)])) = true then return .none
  else do let a ← shown (← meth o "_format_mock_call_signature" [V.list args, dictV kw]); raise (failT (a ++ cs " call not found"))
def WaitAnyAtB (o : V) (args : List V) (kw : Names) (w : World) (s : S) (y : R V) : Prop := Meth o "_ThreadingMixin__get_event" [V.list args, dictV kw] w s y fun e s => ReadP e "wait" w s y fun f s => ReadP o "_mock_wait_timeout" w s y fun t s =>
  Called f [] [(cs "timeout", t)] w s y fun r s => Truth r w s y fun b s => (b = true → y = (.ok .none, s)) ∧ (¬b = true →
    Meth o "_format_mock_call_signature" [V.list args, dictV kw] w s y fun a s => Shown a w s y fun a s => y = (.error (builtinX "AssertionError" [] (a ++ cs " call not found")), s))
theorem waitAnyB_iff {o a k w s y} : WaitAnyAtB o a k w s y ↔ y = waitAnyB o a k w s := by
  unfold WaitAnyAtB waitAnyB eventName; simp only [bind_run, ite_run]
  exact meth_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => called_iff fun _ _ => truth_iff fun _ _ => if_iff Iff.rfl (meth_iff fun _ _ => shown_iff fun _ _ => Iff.rfl)

/-! ### The three methods whose self can also be given by name -/
def thInit (o : V) (args : List V) (timeout : Option V) (kw : Names) : M V := onlySelf "__init__" kw (thInitB o args timeout kw)
def ThInitAt (o : V) (args : List V) (timeout : Option V) (kw : Names) (w : World) (s : S) (y : R V) : Prop := OnlySelf "__init__" kw s y (ThInitAtB o args timeout kw w s y)
theorem thInit_iff {o a t k w s y} : ThInitAt o a t k w s y ↔ y = thInit o a t k w s := onlySelf_iff thInitB_iff
def thCall (o : V) (args : List V) (kw : Names) : M V := onlySelf "_mock_call" kw (thCallB o args kw)
def ThCallAt (o : V) (args : List V) (kw : Names) (w : World) (s : S) (y : R V) : Prop := OnlySelf "_mock_call" kw s y (ThCallAtB o args kw w s y)
theorem thCall_iff {o a k w s y} : ThCallAt o a k w s y ↔ y = thCall o a k w s := onlySelf_iff thCallB_iff
def waitAny (o : V) (args : List V) (kw : Names) : M V := onlySelf "wait_until_any_call_with" kw (waitAnyB o args kw)
def WaitAnyAt (o : V) (args : List V) (kw : Names) (w : World) (s : S) (y : R V) : Prop := OnlySelf "wait_until_any_call_with" kw s y (WaitAnyAtB o args kw w s y)
theorem waitAny_iff {o a k w s y} : WaitAnyAt o a k w s y ↔ y = waitAny o a k w s := onlySelf_iff waitAnyB_iff
end PyLean.TextLibs.Pdb.Out.Dt.Ut
