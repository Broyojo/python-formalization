import PyLean.TextLibs.Ut.MagicWrong
import PyLean.TextLibs.Ut.Threading

/-! The laws of Ut/Threading.lean (ThreadingMixin of Lib/unittest/mock.py), and wrong functions that do not have them -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

def SelfL (F : V → List V → Names → World → S → R V → Prop) (p : SelfArgs → M V) : Prop := Obeys (fun a => F a.1 a.2.1 a.2.2) p
def ThChildL (p : V × Names → M V) : Prop := Obeys (fun a => ThChildAt a.1 a.2) p
def thChildA (a : V × Names) : M V := thChild a.1 a.2
theorem thChild_law : ThChildL thChildA := obeys fun _ _ _ _ => thChild_iff
def tkW (b : A) : World := ckW [("_mock_wait_timeout", .ok (.int 7))] [] [("isinstance", b)]
theorem thChild_wrong {p} (k : Names) (b) (d : look clNs (p (me1, k) (tkW b) ab) ≠ look clNs (thChildA (me1, k) (tkW b) ab)) : ¬ThChildL p := not_obeys (f := thChildA) (fun _ _ _ _ => thChild_iff) clNs _ _ ab d
/-- The timeout of the parent is not taken over. -/
theorem thChild_wrong1 : ¬ThChildL (fun a => call "super()._get_child_mock" [] a.2) := thChild_wrong [(cs "parent", .obj 2)] yes (by decide +kernel)
/-- Only parent= is looked at, not _new_parent=. -/
theorem thChild_wrong2 : ¬ThChildL (fun a => do
    if (← isA "isinstance" [kwGet a.2 "parent", cls "ThreadingMixin"]) = true then do let p ← kwItem a.2 "parent"; let t ← readP p "_mock_wait_timeout"; call "super()._get_child_mock" [] (kwPut "timeout" t a.2)
    else call "super()._get_child_mock" [] a.2) := thChild_wrong [(cs "_new_parent", .obj 2)] no (by decide +kernel)
/-- A timeout that the caller has given stays. -/
theorem thChild_wrong3 : ¬ThChildL (fun a => altered (renamed "super()._get_child_mock" fun c => { c with kw := if a.2.any (fun p => decide (p.1 = cs "timeout")) then a.2 else c.kw }) (thChildA a)) := thChild_wrong [(cs "timeout", .int 1), (cs "parent", .obj 2)] yes (by decide +kernel)
def ThInitL (p : (V × Option V) × List V × Names → M V) : Prop := Obeys (fun a => ThInitAt a.1.1 a.2.1 a.1.2 a.2.2) p
def thInitA (a : (V × Option V) × List V × Names) : M V := thInit a.1.1 a.2.1 a.1.2 a.2.2
theorem thInit_law : ThInitL thInitA := obeys fun _ _ _ _ => thInit_iff
def tqW : World := ckW [("__dict__", o 5), ("DEFAULT_TIMEOUT", .ok (.int 7))] [] [("threading.Event", o 6), ("threading.Lock", o 8)]
theorem thInit_wrong {p} (t) (d : look clNs (p ((me1, t), [.int 1], [(cs "k", .int 2)]) tqW ab) ≠ look clNs (thInitA ((me1, t), [.int 1], [(cs "k", .int 2)]) tqW ab)) : ¬ThInitL p := not_obeys (f := thInitA) (fun _ _ _ _ => thInit_iff) clNs _ tqW ab d
/-- None is the default: DEFAULT_TIMEOUT of a subclass is not looked at. -/
theorem thInit_wrong1 : ¬ThInitL (fun a => thInitA ((a.1.1, some (dflt a.1.2 .none)), a.2)) := thInit_wrong none (by decide +kernel)
/-- timeout=None counts as left out. -/
theorem thInit_wrong2 : ¬ThInitL (fun a => thInitA ((a.1.1, if a.1.2 = some .none then none else a.1.2), a.2)) := thInit_wrong (some .none) (by decide +kernel)
theorem thInit_wrong3 : ¬ThInitL (fun a => without "threading.Lock" (thInitA a)) := thInit_wrong none (by decide +kernel)
theorem thInit_wrong4 : ¬ThInitL (fun a => thInitA (a.1, a.2.1, [])) := thInit_wrong none (by decide +kernel)
/-- One list, made with the class, is put in every mock: all share their events. -/
def shareList (m : M V) : M V := altered (renamed "[]=" fun c => if (c.args.drop 1).take 1 = [st "_mock_calls_events"] then { c with args := c.args.take 2 ++ [.dict (V.list [.int 0, .int 0, .nil])] } else c) m
theorem thInit_wrong5 : ¬ThInitL (fun a => shareList (thInitA a)) := thInit_wrong none (by decide +kernel)
def thResetA (a : SelfArgs) : M V := thReset a.1 a.2.1 a.2.2
theorem thReset_law : SelfL ThResetAt thResetA := obeys fun _ _ _ _ => thReset_iff
def saA : SelfArgs := (me1, [.int 1], [(cs "k", .int 2)])
theorem thReset_wrong {p} (d : look clNs (p saA tqW ab) ≠ look clNs (thResetA saA tqW ab)) : ¬SelfL ThResetAt p := not_obeys (f := thResetA) (fun _ _ _ _ => thReset_iff) clNs _ tqW ab d
/-- The events of earlier calls stay. -/
theorem thReset_wrong1 : ¬SelfL ThResetAt (fun a => do let _ ← call "super().reset_mock" a.2.1 a.2.2; let e ← call "threading.Event"; let _ ← keep a.1 "_mock_event" e; return .none) := thReset_wrong (by decide +kernel)
theorem thReset_wrong2 : ¬SelfL ThResetAt (fun a => thResetA (a.1, [], a.2.2)) := thReset_wrong (by decide +kernel)
theorem thReset_wrong3 : ¬SelfL ThResetAt (fun a => call "super().reset_mock" a.2.1 a.2.2) := thReset_wrong (by decide +kernel)
/-- The list of a reset is one that all resets share. -/
theorem thReset_wrong4 : ¬SelfL ThResetAt (fun a => shareList (thResetA a)) := thReset_wrong (by decide +kernel)

/-! ### The events -/
def GetEventL (p : V × V × V → M V) : Prop := Obeys (fun a => GetEventAt a.1 a.2.1 a.2.2) p
def getEventA (a : V × V × V) : M V := getEvent a.1 a.2.1 a.2.2
theorem getEvent_law : GetEventL getEventA := obeys fun _ _ _ _ => getEvent_iff
/-- q: what the comparisons give; x: what the lock gives at its end; new: what Event() gives -/
def evW (q new : A) : World := ckW [("_mock_calls_events_lock", o 5), ("_mock_calls_events", .ok (listV [V.list [.obj 11, .obj 12, .obj 13], V.list [.obj 14, .obj 15, .obj 16]])), ("append", o 17)] [] [("==", q), ("threading.Event", new)]
/-- The same with no event so far, and a list that can take one -/
def ewW (new : A) : World := ckW [("_mock_calls_events_lock", o 5), ("_mock_calls_events", o 6), ("append", o 17)] [] [("iter", .ok (listV [])), ("threading.Event", new)]
theorem getEvent_wrong {p} (w) (d : look clNs (p (me1, .obj 2, .obj 3) w ab) ≠ look clNs (getEventA (me1, .obj 2, .obj 3) w ab)) : ¬GetEventL p := not_obeys (f := getEventA) (fun _ _ _ _ => getEvent_iff) clNs _ w ab d
/-- The lock is not taken: two threads can make two events for one call. -/
theorem getEvent_wrong1 : ¬GetEventL (fun a => eventIn a.1 a.2.1 a.2.2) := getEvent_wrong (evW yes ok) (by decide +kernel)
/-- An exception leaves the lock taken. -/
theorem getEvent_wrong2 : ¬GetEventL (fun a => do let l ← readP a.1 "_mock_calls_events_lock"; let _ ← call "__enter__" [l]; let r ← eventIn a.1 a.2.1 a.2.2; let _ ← call "__exit__" [l]; return r) := getEvent_wrong (ewW (.error AE)) (by decide +kernel)
/-- A new event is not kept. -/
theorem getEvent_wrong3 : ¬GetEventL (fun a => locked a.1 (do
    match ← findEvent a.2.1 a.2.2 (← iterM (← readP a.1 "_mock_calls_events")) with | some e => return e | none => call "threading.Event")) := getEvent_wrong (ewW (o 7)) (by decide +kernel)
/-- The keyword arguments are not compared. -/
theorem getEvent_wrong4 : ¬GetEventL (fun a => locked a.1 (do
    match ← iterM (← readP a.1 "_mock_calls_events") with
    | x :: _ => do let (b, _, e) ← unpack3 x; if (← isA "==" [b, a.2.1]) = true then return e else return .none
    | [] => return .none)) := getEvent_wrong (evW yes ok) (by decide +kernel)
def thCallA (a : SelfArgs) : M V := thCall a.1 a.2.1 a.2.2
theorem thCall_law : SelfL ThCallAt thCallA := obeys fun _ _ _ _ => thCall_iff
def tmW (r : A) : World := ckW [("_ThreadingMixin__get_event", o 5), ("set", o 7), ("wait", o 8), ("_mock_event", o 9), ("_mock_wait_timeout", .ok (.int 3)), ("_mock_name", .ok (st "n")), ("_format_mock_call_signature", o 10), ("_mock_calls_events_lock", o 11)] [(.obj 5, o 6), (.obj 8, r), (.obj 10, .ok (st "f(1)"))] [("super()._mock_call", o 12), ("super()._increment_mock_call", r)]
theorem thCall_wrong {p} (d : look clNs (p saA (tmW no) ab) ≠ look clNs (thCallA saA (tmW no) ab)) : ¬SelfL ThCallAt p := not_obeys (f := thCallA) (fun _ _ _ _ => thCall_iff) clNs _ _ ab d
/-- The return value is lost. -/
theorem thCall_wrong1 : ¬SelfL ThCallAt (fun a => lost (thCallA a)) := thCall_wrong (by decide +kernel)
/-- wait_until_called() does not learn of the call. -/
theorem thCall_wrong2 : ¬SelfL ThCallAt (fun a => do let r ← call "super()._mock_call" a.2.1 a.2.2; let e ← meth a.1 eventName [V.list a.2.1, dictV a.2.2]; let _ ← meth e "set"; return r) := thCall_wrong (by decide +kernel)
/-- The events are set before the call is made. -/
theorem thCall_wrong3 : ¬SelfL ThCallAt (fun a => do let e ← meth a.1 eventName [V.list a.2.1, dictV a.2.2]; let _ ← meth e "set"; let _ ← meth (← readP a.1 "_mock_event") "set"; call "super()._mock_call" a.2.1 a.2.2) := thCall_wrong (by decide +kernel)
def thIncA (a : SelfArgs) : M V := thInc a.1 a.2.1 a.2.2
theorem thInc_law : SelfL ThIncAt thIncA := obeys fun _ _ _ _ => thInc_iff
theorem thInc_wrong {p} (r) (d : look clNs (p saA (tmW r) ab) ≠ look clNs (thIncA saA (tmW r) ab)) : ¬SelfL ThIncAt p := not_obeys (f := thIncA) (fun _ _ _ _ => thInc_iff) clNs _ _ ab d
theorem thInc_wrong1 : ¬SelfL ThIncAt (fun a => lost (call "super()._increment_mock_call" a.2.1 a.2.2)) := thInc_wrong no (by decide +kernel)
theorem thInc_wrong2 : ¬SelfL ThIncAt (fun a => locked a.1 (call "super()._increment_mock_call" a.2.1 a.2.2)) := thInc_wrong no (by decide +kernel)
/-- An exception leaves the lock taken. -/
theorem thInc_wrong3 : ¬SelfL ThIncAt (fun a => do let l ← readP a.1 "_mock_calls_events_lock"; let _ ← call "__enter__" [l]; let _ ← call "super()._increment_mock_call" a.2.1 a.2.2; lost (call "__exit__" [l])) := thInc_wrong (.error AE) (by decide +kernel)

/-- As a `/` behind self would have it: self is one more keyword. -/
theorem thCall_wrong4 : ¬SelfL ThCallAt (fun a => thCallB a.1 a.2.1 a.2.2) := not_obeys (f := thCallA) (fun _ _ _ _ => thCall_iff) clNs (me1, [], [(cs "self", .int 1)]) (tmW no) ab (by decide +kernel)

/-! ### Waiting -/
def WaitCalledL (p : V × Option V → M V) : Prop := Obeys (fun a => WaitCalledAt a.1 a.2) p
def waitCalledA (a : V × Option V) : M V := waitCalled a.1 a.2
theorem waitCalled_law : WaitCalledL waitCalledA := obeys fun _ _ _ _ => waitCalled_iff
theorem waitCalled_wrong {p} (t) (d : look clNs (p (me1, t) (tmW no) ab) ≠ look clNs (waitCalledA (me1, t) (tmW no) ab)) : ¬WaitCalledL p := not_obeys (f := waitCalledA) (fun _ _ _ _ => waitCalled_iff) clNs _ _ ab d
/-- Without an argument it waits for ever: the timeout of the constructor is not looked at. -/
theorem waitCalled_wrong1 : ¬WaitCalledL (fun a => waitCalledA (a.1, some (dflt a.2 .none))) := waitCalled_wrong none (by decide +kernel)
/-- timeout=None counts as left out. -/
theorem waitCalled_wrong2 : ¬WaitCalledL (fun a => waitCalledA (a.1, if a.2 = some .none then none else a.2)) := waitCalled_wrong (some .none) (by decide +kernel)
/-- False at the end of the time, no error -/
theorem waitCalled_wrong3 : ¬WaitCalledL (fun a => quiet (waitCalledA a)) := waitCalled_wrong (some (.int 5)) (by decide +kernel)
def waitAnyA (a : SelfArgs) : M V := waitAny a.1 a.2.1 a.2.2
theorem waitAny_law : SelfL WaitAnyAt waitAnyA := obeys fun _ _ _ _ => waitAny_iff
theorem waitAny_wrong {p} (d : look clNs (p saA (tmW no) ab) ≠ look clNs (waitAnyA saA (tmW no) ab)) : ¬SelfL WaitAnyAt p := not_obeys (f := waitAnyA) (fun _ _ _ _ => waitAny_iff) clNs _ _ ab d
theorem waitAny_wrong1 : ¬SelfL WaitAnyAt (fun a => quiet (waitAnyA a)) := waitAny_wrong (by decide +kernel)
theorem waitAny_wrong2 : ¬SelfL WaitAnyAt (fun a => waitAnyA (a.1, a.2.1, [])) := waitAny_wrong (by decide +kernel)
/-- It waits without a timeout. -/
theorem waitAny_wrong3 : ¬SelfL WaitAnyAt (fun a => altered (fun c => if c.fn = cs "()" ∧ c.args = [.obj 8] then { c with kw := [] } else c) (waitAnyA a)) := waitAny_wrong (by decide +kernel)

/-- A call of a ThreadingMock takes each keyword that a call of a Mock takes, whatever its name is. -/
def ThreadingNames : Prop := ∀ (o : V) (args : List V) (kw : Names) (w : World) (s : S), ∃ l, (thCall o args kw w s).2.log = s.log ++ ⟨cs "super()._mock_call", args, kw⟩ :: l
theorem threadingNames_refuted : ¬ThreadingNames := fun h => by
  obtain ⟨l, q⟩ := h (.obj 1) [] [(cs "self", .int 1)] w0 ab
  have q := congrArg List.length q
  have e : (thCall (.obj 1) [] [(cs "self", .int 1)] w0 ab).2.log.length = ab.log.length := by decide +kernel
  rw [e, List.length_append, List.length_cons] at q
  omega

/-! ### What the entry says -/
def ThreadingHere : Prop := ThChildL thChildA ∧ ThInitL thInitA ∧ SelfL ThResetAt thResetA ∧ GetEventL getEventA ∧ SelfL ThCallAt thCallA ∧ SelfL ThIncAt thIncA ∧ WaitCalledL waitCalledA ∧ SelfL WaitAnyAt waitAnyA
theorem threadingHere : ThreadingHere := ⟨thChild_law, thInit_law, thReset_law, getEvent_law, thCall_law, thInc_law, waitCalled_law, waitAny_law⟩
end PyLean.TextLibs.Pdb.Out.Dt.Ut
