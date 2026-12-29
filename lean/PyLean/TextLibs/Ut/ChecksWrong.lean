import PyLean.TextLibs.Ut.SetupWrong
import PyLean.TextLibs.Ut.Checks

/-! The laws of Ut/Checks.lean (Lib/unittest/mock.py), and wrong functions that do not have them -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

def ckNs : List String := ["error.__cause__"]
/-- r: the attributes, by their names; m: what a call of each function gives; l: the other calls -/
def ckW (r : List (String × A)) (m : List (V × A) := []) (l : List (String × A) := []) : World := ⟨fun c s =>
  (if c.fn = cs "getattr" then (match c.args with | [_, .str n] => (r.find? fun x => cs x.1 = n).elim (.error AE) (·.2) | _ => ok)
    else if c.fn = cs "()" then (match c.args with | f :: _ => (m.find? fun x => decide (x.1 = f)).elim ok (·.2) | _ => ok)
    else (l.find? fun x => cs x.1 = c.fn).elim ok (·.2), s.attrs), fun _ _ => ([], none)⟩
/-- The text of an exception is another one. -/
def retold (f : T → T) (m : M V) : M V := fun w s => match m w s with | (.error e, s) => (.error { e with text := f e.text }, s) | r => r
/-- `raise ... ` without `from` -/
def causeless (m : M V) : M V := fun w s => match m w s with | (r, s') => (r, { s' with attrs := s.attrs })
def me1 : V := .obj 1

/-! ### _format_mock_call_signature and _format_mock_failure_message -/
def MockSigL (p : V × V × V → M V) : Prop := Obeys (fun a => MockSigAt a.1 a.2.1 a.2.2) p
def mockSigA (a : V × V × V) : M V := mockSig a.1 a.2.1 a.2.2
theorem mockSig_law : MockSigL mockSigA := obeys fun _ _ _ _ => mockSig_iff
theorem mockSig_wrong {p} (n : A) (d : look ckNs (p (me1, .nil, k1) (ckW [("_mock_name", n)]) ab) ≠ look ckNs (mockSigA (me1, .nil, k1) (ckW [("_mock_name", n)]) ab)) : ¬MockSigL p := not_obeys (f := mockSigA) (fun _ _ _ _ => mockSig_iff) ckNs _ _ ab d
/-- `self._mock_name` alone -/
theorem mockSig_wrong1 : ¬MockSigL (fun a => do call "_format_call_signature" [← readP a.1 "_mock_name", a.2.1, a.2.2]) := mockSig_wrong ok (by decide +kernel)
/-- 'mock' only for None: an empty name stays. -/
theorem mockSig_wrong2 : ¬MockSigL (fun a => do let n ← readP a.1 "_mock_name"; call "_format_call_signature" [if n = .none then st "mock" else n, a.2.1, a.2.2]) := mockSig_wrong (.ok (st "")) (by decide +kernel)
/-- The keyword arguments are dropped. -/
theorem mockSig_wrong3 : ¬MockSigL (fun a => mockSigA (a.1, a.2.1, .dict .nil)) := mockSig_wrong ok (by decide +kernel)
abbrev FailArgs := (V × V × V) × Option V
def FailTextL (p : FailArgs → M V) : Prop := Obeys (fun a => FailTextAt a.1.1 a.1.2.1 a.1.2.2 a.2) p
def failTextA (a : FailArgs) : M V := failText a.1.1 a.1.2.1 a.1.2.2 a.2
theorem failText_law : FailTextL failTextA := obeys fun _ _ _ _ => failText_iff
def failW : World := ckW [("_format_mock_call_signature", o 5), ("call_args", .ok (V.list [.nil, k1]))] [(.obj 5, .ok (st "f"))]
theorem failText_wrong {p} (n : Option V) (w := failW) (d : look ckNs (p ((me1, .nil, k1), n) w ab) ≠ look ckNs (failTextA ((me1, .nil, k1), n) w ab)) : ¬FailTextL p := not_obeys (f := failTextA) (fun _ _ _ _ => failText_iff) ckNs _ w ab d
/-- The default is 'await'. -/
theorem failText_wrong1 : ¬FailTextL (fun a => failTextA (a.1, some (dflt a.2 (st "await")))) := failText_wrong none (d := by decide +kernel)
/-- action is not used. -/
theorem failText_wrong2 : ¬FailTextL (fun a => failTextA (a.1, none)) := failText_wrong (some (st "await")) (d := by decide +kernel)
/-- `self._format_mock_call_signature(call_args)` without the star -/
theorem failText_wrong3 : ¬FailTextL (fun a => altered (renamed "()" fun c => if c.args = [.obj 5, .nil, k1] then { c with args := [.obj 5, V.list [.nil, k1]] } else c) (failTextA a)) := failText_wrong none (d := by decide +kernel)

/-! ### _get_call_signature_from_name -/
def SigNamedL (p : V × V → M V) : Prop := Obeys (fun a => SigNamedAt a.1 a.2) p
def sigNamedA (a : V × V) : M V := sigNamed a.1 a.2
theorem sigNamed_law : SigNamedL sigNamedA := obeys fun _ _ _ _ => sigNamed_iff
def snW (child : A) (state : A := no) : World := ckW [("_mock_children", o 5), ("get", o 6), ("_spec_signature", o 7)] [(.obj 6, child)] [("isinstance", state), ("_extract_mock", o 9)]
theorem sigNamed_wrong {p} (n : String) (w) (d : look ckNs (p (me1, st n) w ab) ≠ look ckNs (sigNamedA (me1, st n) w ab)) : ¬SigNamedL p := not_obeys (f := sigNamedA) (fun _ _ _ _ => sigNamed_iff) ckNs _ w ab d
/-- The '()' stay in the names. -/
theorem sigNamed_wrong1 : ¬SigNamedL (fun a => match a.2 with | .str (c :: t) => do sigDown (← readP a.1 "_mock_children") .none ((splitC 46 (c :: t)).map .str) | _ => sigNamedA a) := sigNamed_wrong "a().b" (snW (o 8)) (by decide +kernel)
/-- A child that was not used yet is asked too. -/
theorem sigNamed_wrong2 : ¬SigNamedL (fun a w s => sigNamedA a { w with run := fun c s => if c.fn = cs "isinstance" then (no, s.attrs) else w.run c s } s) := sigNamed_wrong "a" (snW (o 8) yes) (by decide +kernel)
/-- Without a child of this name: the signature of the mock itself -/
theorem sigNamed_wrong3 : ¬SigNamedL (fun a => do let r ← sigNamedA a; if r = .none then readP a.1 "_spec_signature" else return r) := sigNamed_wrong "a" (snW ok) (by decide +kernel)
/-- An empty name is looked for among the children. -/
theorem sigNamed_wrong4 : ¬SigNamedL (fun a => do sigDown (← readP a.1 "_mock_children") .none (← iterM (← partsOf a.2))) := sigNamed_wrong "" (snW ok) (by decide +kernel)

/-! ### _call_matcher -/
def MatcherL (p : V × V → M V) : Prop := Obeys (fun a => MatcherAt a.1 a.2) p
def matcherA (a : V × V) : M V := matcher a.1 a.2
theorem matcher_law : MatcherL matcherA := obeys fun _ _ _ _ => matcher_iff
def mtW (b : A) : World := ckW [("_spec_signature", o 5), ("_get_call_signature_from_name", o 6), ("bind", o 7), ("args", o 11), ("kwargs", o 12)] [(.obj 6, o 5), (.obj 7, b)] [("isinstance", yes), ("call", o 9)]
def two2 : V := V.list [V.list [.int 1], k1]
def three3 : V := V.list [st "n", V.list [.int 1], k1]
theorem matcher_wrong {p} (k) (w) (d : look ckNs (p (me1, k) w ab) ≠ look ckNs (matcherA (me1, k) w ab)) : ¬MatcherL p := not_obeys (f := matcherA) (fun _ _ _ _ => matcher_iff) ckNs _ w ab d
/-- A TypeError of bind is not caught. -/
theorem matcher_wrong1 : ¬MatcherL (fun a => do let r ← matcherA a; match asX r with | some e => raise e | none => return r) := matcher_wrong two2 (mtW (.error TE)) (by decide +kernel)
/-- Any exception is the answer. -/
theorem matcher_wrong2 : ¬MatcherL (fun a => tryX (matcherA a) ["Exception"] fun e => return excObj e) := matcher_wrong two2 (mtW (.error RT)) (by decide +kernel)
/-- The name is dropped. -/
theorem matcher_wrong3 : ¬MatcherL (fun a => altered (renamed "call" fun c => { c with args := st "" :: c.args.drop 1 }) (matcherA a)) := matcher_wrong three3 (mtW (o 8)) (by decide +kernel)
/-- The arguments as they were given, not as they were bound -/
theorem matcher_wrong4 : ¬MatcherL (fun a => altered (renamed "call" fun c => { c with args := [st "", V.list [.int 1], k1] }) (matcherA a)) := matcher_wrong two2 (mtW (o 8)) (by decide +kernel)
/-- The signature of the mock itself for a call with a name -/
theorem matcher_wrong5 : ¬MatcherL (fun a => do let _ ← isA "isinstance" [a.2, cls "tuple"]; matchWith a.2 (← readP a.1 "_spec_signature")) := matcher_wrong three3 (mtW (o 8)) (by decide +kernel)

/-! ### assert_not_called, assert_called, assert_called_once, assert_called_once_with -/
def NotCalledL (p : V → M V) : Prop := Obeys NotCalledAt p
def CalledOneL (p : V → M V) : Prop := Obeys CalledOneAt p
def CalledOnceL (p : V → M V) : Prop := Obeys CalledOnceAt p
theorem notCalled_law : NotCalledL notCalled := obeys fun _ _ _ _ => notCalled_iff
theorem calledOne_law : CalledOneL calledOne := obeys fun _ _ _ _ => calledOne_iff
theorem calledOnce_law : CalledOnceL calledOnce := obeys fun _ _ _ _ => calledOnce_iff
def cnW (n : Int) (name : A := ok) : World := ckW [("_mock_name", name), ("call_count", .ok (.int n)), ("_calls_repr", o 5), ("assert_called_with", o 6)] [(.obj 5, .ok (st "\nCalls: [].")), (.obj 6, o 7)]
theorem notCalled_wrong {p} (n) (d : look ckNs (p me1 (cnW n) ab) ≠ look ckNs (notCalled me1 (cnW n) ab)) : ¬NotCalledL p := not_obeys (At := NotCalledAt) (fun _ _ _ _ => notCalled_iff) ckNs _ _ ab d
/-- One call is let pass. -/
theorem notCalled_wrong1 : ¬NotCalledL (fun a => do let c ← readP a "call_count"; if c = .int 1 then return .none else notCalled a) := notCalled_wrong 1 (by decide +kernel)
/-- The list of the calls is left out. -/
theorem notCalled_wrong2 : ¬NotCalledL (fun a => retold (fun t => t.take (t.length - (cs "\nCalls: [].").length)) (notCalled a)) := notCalled_wrong 2 (by decide +kernel)
/-- The default name is dropped. -/
theorem notCalled_wrong3 : ¬NotCalledL (fun a => do
    if (← truthM (← neM (← readP a "call_count") (.int 0))) = true then do
      let n ← strM (← readP a "_mock_name"); let c ← strM (← readP a "call_count"); let r ← strM (← meth a "_calls_repr")
      raise (failT (cs "Expected '" ++ (n ++ (cs "' to not have been called. Called " ++ (c ++ (cs " times." ++ r))))))
    else return .none) := notCalled_wrong 2 (by decide +kernel)
theorem calledOne_wrong {p} (w) (s := ab) (d : look ckNs (p me1 w s) ≠ look ckNs (calledOne me1 w s)) : ¬CalledOneL p := not_obeys (At := CalledOneAt) (fun _ _ _ _ => calledOne_iff) ckNs _ w s d
/-- More than one call is an error too. -/
theorem calledOne_wrong1 : ¬CalledOneL (fun a => do let c ← readP a "call_count"; if c = .int 0 ∨ c = .int 1 then calledOne a else raise (failT [])) := calledOne_wrong (cnW 2) (d := by decide +kernel)
theorem calledOne_wrong2 : ¬CalledOneL (fun a => retold (· ++ cs " Called 0 times.") (calledOne a)) := calledOne_wrong (cnW 0) (d := by decide +kernel)
/-- `% (self._mock_name or 'mock',)`: a name that is a tuple is shown as a whole. -/
theorem calledOne_wrong3 : ¬CalledOneL (fun a => asWhole (calledOne a)) := calledOne_wrong (ckW [("_mock_name", o 7), ("call_count", .ok (.int 0))] [] [("bool", yes), ("str", .ok (st "x"))]) (have_ [("%7", V.list [st "q"])]) (d := by decide +kernel)
theorem calledOne_wrong4 : ¬CalledOneL (fun a => quiet (calledOne a) "AssertionError") := calledOne_wrong (cnW 0) (d := by decide +kernel)
theorem calledOnce_wrong {p} (n) (d : look ckNs (p me1 (cnW n) ab) ≠ look ckNs (calledOnce me1 (cnW n) ab)) : ¬CalledOnceL p := not_obeys (At := CalledOnceAt) (fun _ _ _ _ => calledOnce_iff) ckNs _ _ ab d
/-- No call at all is let pass. -/
theorem calledOnce_wrong1 : ¬CalledOnceL (fun a => do let c ← readP a "call_count"; if c = .int 0 then return .none else calledOnce a) := calledOnce_wrong 0 (by decide +kernel)
/-- As assert_called: two calls are enough. -/
theorem calledOnce_wrong2 : ¬CalledOnceL calledOne := calledOnce_wrong 2 (by decide +kernel)
/-- The text of assert_called_once_with -/
theorem calledOnce_wrong3 : ¬CalledOnceL (fun o => do if (← isNum (← readP o "call_count") 1) = true then return .none else countX "Expected '" "' to be called once. Called " o) := calledOnce_wrong 2 (by decide +kernel)
def OnceWithL (p : FnArgs → M V) : Prop := Obeys (fun a => OnceWithAt a.1 a.2.1 a.2.2) p
def onceWithA (a : FnArgs) : M V := onceWith a.1 a.2.1 a.2.2
theorem onceWith_law : OnceWithL onceWithA := obeys fun _ _ _ _ => onceWith_iff
theorem onceWith_wrong {p} (n) (d : look ckNs (p passA (cnW n) ab) ≠ look ckNs (onceWithA passA (cnW n) ab)) : ¬OnceWithL p := not_obeys (f := onceWithA) (fun _ _ _ _ => onceWith_iff) ckNs _ _ ab d
/-- The arguments are not looked at. -/
theorem onceWith_wrong1 : ¬OnceWithL (fun a => calledOnce a.1) := onceWith_wrong 1 (by decide +kernel)
theorem onceWith_wrong2 : ¬OnceWithL (fun a => onceWithA (a.1, a.2.1, [])) := onceWith_wrong 1 (by decide +kernel)
theorem onceWith_wrong3 : ¬OnceWithL (fun a => lost (onceWithA a)) := onceWith_wrong 1 (by decide +kernel)
/-- As assert_called_with: the last call decides. -/
theorem onceWith_wrong4 : ¬OnceWithL (fun a => do let _ ← readP a.1 "call_count"; methK a.1 "assert_called_with" a.2.1 a.2.2) := onceWith_wrong 2 (by decide +kernel)

/-! ### assert_called_with, assert_any_call -/
def CalledWithL (p : FnArgs → M V) : Prop := Obeys (fun a => CalledWithAt a.1 a.2.1 a.2.2) p
def calledWithA (a : FnArgs) : M V := calledWith a.1 a.2.1 a.2.2
theorem calledWith_law : CalledWithL calledWithA := obeys fun _ _ _ _ => calledWith_iff
def cwW (args : A) (e : A) (ne exc : A) : World := ckW [("call_args", args), ("call_args_list", .ok (V.list [.obj 21, .obj 22])), ("_call_matcher", o 5), ("_format_mock_call_signature", o 6), ("_format_mock_failure_message", o 6)] [(.obj 5, e), (.obj 6, .ok (st "f(1)"))]
  [("!=", ne), ("isinstance", exc), ("_Call", o 8), ("_AnyComparer", o 9), ("in", no)]
theorem calledWith_wrong {p} (w) (d : look ckNs (p passA w ab) ≠ look ckNs (calledWithA passA w ab)) : ¬CalledWithL p := not_obeys (f := calledWithA) (fun _ _ _ _ => calledWith_iff) ckNs _ w ab d
/-- A mock without a call is let pass. -/
theorem calledWith_wrong1 : ¬CalledWithL (fun a => do if (← readP a.1 "call_args") = .none then return .none else calledWithA a) := calledWith_wrong (cwW ok ok no no) (by decide +kernel)
/-- `raise` without `from cause` -/
theorem calledWith_wrong2 : ¬CalledWithL (fun a => causeless (calledWithA a)) := calledWith_wrong (cwW (o 3) (ax TE) yes yes) (by decide +kernel)
/-- The matcher is called without its argument. -/
theorem calledWith_wrong3 : ¬CalledWithL (fun a => altered (renamed "()" fun c => { c with args := c.args.take 1 }) (calledWithA a)) := calledWith_wrong (cwW (o 3) (o 4) yes no) (by decide +kernel)
/-- two=True is left out: the pair would be read as a name and the arguments. -/
theorem calledWith_wrong4 : ¬CalledWithL (fun a => altered (renamed "_Call" fun c => { c with kw := [] }) (calledWithA a)) := calledWith_wrong (cwW (o 3) (o 4) no no) (by decide +kernel)
def AnyCalledL (p : FnArgs → M V) : Prop := Obeys (fun a => AnyCalledAt a.1 a.2.1 a.2.2) p
def anyCalledA (a : FnArgs) : M V := anyCalled a.1 a.2.1 a.2.2
theorem anyCalled_law : AnyCalledL anyCalledA := obeys fun _ _ _ _ => anyCalled_iff
theorem anyCalled_wrong {p} (w) (d : look ckNs (p passA w ab) ≠ look ckNs (anyCalledA passA w ab)) : ¬AnyCalledL p := not_obeys (f := anyCalledA) (fun _ _ _ _ => anyCalled_iff) ckNs _ w ab d
theorem anyCalled_wrong1 : ¬AnyCalledL (fun a => causeless (anyCalledA a)) := anyCalled_wrong (cwW ok (ax TE) yes yes) (by decide +kernel)
/-- `expected not in actual`, a plain list: ANY may stand at the wrong side of ==. -/
theorem anyCalled_wrong2 : ¬AnyCalledL (fun a => altered (renamed "_AnyComparer" fun c => { c with fn := cs "list" }) (anyCalledA a)) := anyCalled_wrong (cwW ok (o 4) yes no) (by decide +kernel)
/-- The text of assert_called_with -/
theorem anyCalled_wrong3 : ¬AnyCalledL (fun a => retold (cs "expected " ++ ·) (anyCalledA a)) := anyCalled_wrong (cwW ok (o 4) yes no) (by decide +kernel)
/-- Expected arguments that do not fit the signature are looked for like others. -/
theorem anyCalled_wrong4 : ¬AnyCalledL (fun a w s => anyCalledA a { w with run := fun c s => if c.fn = cs "isinstance" then (no, s.attrs) else w.run c s } s) := anyCalled_wrong (cwW ok (ax TE) yes yes) (by decide +kernel)

/-! ### assert_has_calls -/
abbrev HasArgs := V × V × Option V
def HasCallsL (p : HasArgs → M V) : Prop := Obeys (fun a => HasCallsAt a.1 a.2.1 a.2.2) p
def hasCallsA (a : HasArgs) : M V := hasCalls a.1 a.2.1 a.2.2
theorem hasCalls_law : HasCallsL hasCallsA := obeys fun _ _ _ _ => hasCalls_iff
def hcW (e : A) (exc within all : A) : World := ckW [("_mock_name", ok), ("mock_calls", .ok (V.list [.obj 21])), ("_call_matcher", o 5)] [(.obj 5, e)] [("isinstance", exc), ("in", within), ("_CallList", all), ("safe_repr", .ok (st "[]")), ("format", .ok (st "[c]")), ("repr", .ok (st "r")), ("==", no)]
def calls2 : V := V.list [.obj 31, .obj 32]
theorem hasCalls_wrong {p} (g : Option V) (w) (d : look ckNs (p (me1, calls2, g) w ab) ≠ look ckNs (hasCallsA (me1, calls2, g) w ab)) : ¬HasCallsL p := not_obeys (f := hasCallsA) (fun _ _ _ _ => hasCalls_iff) ckNs _ w ab d
/-- any_order=True is the default. -/
theorem hasCalls_wrong1 : ¬HasCallsL (fun a => hasCallsA (a.1, a.2.1, some (dflt a.2.2 (.bool true)))) := hasCalls_wrong none (hcW (o 4) no no (.ok (V.list [.obj 4]))) (by decide +kernel)
/-- any_order is not looked at. -/
theorem hasCalls_wrong2 : ¬HasCallsL (fun a => hasCallsA (a.1, a.2.1, none)) := hasCalls_wrong (some (.bool true)) (hcW (o 4) no no (.ok (V.list [.obj 4]))) (by decide +kernel)
theorem hasCalls_wrong3 : ¬HasCallsL (fun a => causeless (hasCallsA a)) := hasCalls_wrong none (hcW (ax TE) yes no (o 9)) (by decide +kernel)
/-- A call that was found stays in the list, so one call stands for two that are expected. -/
theorem hasCalls_wrong4 : ¬HasCallsL (fun a => do
    if a.2.2 = some (.bool true) then do let _ ← quiet (hasCallsA a) "AssertionError"; return .none else hasCallsA a) := hasCalls_wrong (some (.bool true)) (hcW (o 4) no no (.ok (V.list [.obj 4]))) (by decide +kernel)
/-- A StopIteration of the matcher ends the list of the calls. -/
theorem hasCalls_wrong5 : ¬HasCallsL (fun a => do if a.2.1 = .nil then tryX (hasCallsA a) ["RuntimeError"] fun _ => return .none else hasCallsA a) :=
  not_obeys (f := hasCallsA) (fun _ _ _ _ => hasCalls_iff) ckNs (me1, .nil, none) (hcW (.error (builtinX "StopIteration" [])) no yes (o 9)) ab (by decide +kernel)
/-- As if two exceptions with one class and one text were equal -/
def alike (m : M V) : M V := fun w s => m { w with run := fun c s => match c.args with | [a, b] => if c.fn = cs "==" ∧ (asX a).isSome = true ∧ asX a = asX b then (.ok (.bool true), s.attrs) else w.run c s | _ => w.run c s } s
/-- A misfit call is found when another one gave the same error text: any_order=True then passes, where 3.15.2 raises. -/
theorem hasCalls_wrong6 : ¬HasCallsL (fun a => alike (hasCallsA a)) := hasCalls_wrong (some (.bool true)) (hcW (.ok (excV 1 TE)) yes no (.ok (V.list [excV 2 TE, excV 3 TE]))) (by decide +kernel)

/-! ### _AnyComparer.__contains__ -/
def AnyHasL (p : List V × V → M V) : Prop := ∀ a w s, AnyHasAt a.2 w (p a w s) a.1 s
def anyHasA (a : List V × V) : M V := anyHas a.2 a.1
theorem anyHas_law : AnyHasL anyHasA := fun _ _ _ => anyHas_iff.2 rfl
theorem anyHas_wrong {p : List V × V → M V} (l i) (w) (d : look ckNs (p (l, i) w ab) ≠ look ckNs (anyHasA (l, i) w ab)) : ¬AnyHasL p := fun L => off ckNs (anyHas_iff.1 (L (l, i) w ab)) d
/-- Another length is no hit, without an error. -/
theorem anyHas_wrong1 : ¬AnyHasL (fun a => quiet (anyHasA a) "AssertionError") := anyHas_wrong [V.list [.int 1]] .nil w0 (by decide +kernel)
/-- `actual == expected`: ANY of the call that was made would count. -/
theorem anyHas_wrong2 : ¬AnyHasL (fun a => altered (renamed "==" fun c => { c with args := c.args.reverse }) (anyHasA a)) := anyHas_wrong [V.list [.obj 2]] (V.list [.obj 3]) w0 (by decide +kernel)
/-- One equal member is enough. -/
theorem anyHas_wrong3 : ¬AnyHasL (fun a => match a.1, a.2.members with | [c], some l => return .bool (l.any fun x => (c.members.getD []).contains x) | _, _ => anyHasA a) := anyHas_wrong [V.list [.int 1, .int 2]] (V.list [.int 1, .int 3]) w0 (by decide +kernel)
/-- Only the first call is looked at. -/
theorem anyHas_wrong4 : ¬AnyHasL (fun a => anyHasA (a.1.take 1, a.2)) := anyHas_wrong [V.list [.int 2], V.list [.int 1]] (V.list [.int 1]) w0 (by decide +kernel)
/-- An exception is taken for the pair of its class and its text. -/
theorem anyHas_wrong5 : ¬AnyHasL (fun a => anyHasA (a.1.map fun v => match asX v with | some e => V.list [V.list (e.mro.map .str), .str e.text] | none => v, a.2)) := anyHas_wrong [excV 1 TE] (V.list [.int 1, .int 2]) w0 (by decide +kernel)
/-- An exception in the list is passed over. -/
theorem anyHas_wrong6 : ¬AnyHasL (fun a => anyHasA (a.1.filter fun v => (excClass v).isNone, a.2)) := anyHas_wrong [excV 1 TE, V.list [.int 1]] (V.list [.int 1]) w0 (by decide +kernel)

/-! ### What the entries say -/
def CountHere : Prop := NotCalledL notCalled ∧ CalledOneL calledOne ∧ CalledOnceL calledOnce ∧ OnceWithL onceWithA
theorem countHere : CountHere := ⟨notCalled_law, calledOne_law, calledOnce_law, onceWith_law⟩
def MatchHere : Prop := MatcherL matcherA ∧ SigNamedL sigNamedA ∧ AnyHasL anyHasA
theorem matchHere : MatchHere := ⟨matcher_law, sigNamed_law, anyHas_law⟩
def AssertCallsHere : Prop := CalledWithL calledWithA ∧ AnyCalledL anyCalledA ∧ HasCallsL hasCallsA ∧ MockSigL mockSigA ∧ FailTextL failTextA
theorem assertCallsHere : AssertCallsHere := ⟨calledWith_law, anyCalled_law, hasCalls_law, mockSig_law, failText_law⟩
end PyLean.TextLibs.Pdb.Out.Dt.Ut
