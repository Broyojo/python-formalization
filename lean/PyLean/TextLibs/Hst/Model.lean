import PyLean.TextLibs.Cpr.Model

/-! Lib/http/__init__.py, CPython 3.15.2: the mirrors with their laws. The line numbers are those of this file. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

structure HstStatusBy where
  cls : V
  value : V
  phrase : V
  text : Option V := none
/-- HTTPStatus.__new__(cls, value, phrase, description='') (:26-31) -/
def hstStatus (a : HstStatusBy) : L V := do let t := dflt a.text (st ""); let o ← fn "int.__new__" [a.cls, a.value] []; let _ ← sets o "_value_" a.value; let _ ← sets o "phrase" a.phrase; let _ ← sets o "description" t; return o
def HstStatus (a : HstStatusBy) (w : World) (s : S) (y : R V) : Prop := ∀ t, Arg a.text (st "") t → On (w.ask "int.__new__" [a.cls, a.value] s []) y fun o s => Put o "_value_" a.value w s y fun s => Put o "phrase" a.phrase w s y fun s => Put o "description" t w s y fun s => y = (.ok (o), s)
theorem hstStatus_iff {a w s y} : HstStatus a w s y ↔ Gives (hstStatus a) w s y := by
  unfold HstStatus hstStatus; exact (one_iff fun _ => arg_iff).trans (step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure)
/-- HTTPStatus.is_informational (:34-35). self is a member, which is an int; these compare it as an int. -/
def hstInformational (n : Int) : L V := return .bool (decide (100 ≤ n ∧ n ≤ 199))
def HstInformational (n : Int) (_ : World) (s : S) (y : R V) : Prop := y = (.ok (.bool (decide (100 ≤ n ∧ n ≤ 199))), s)
theorem hstInformational_iff {n w s y} : HstInformational n w s y ↔ Gives (hstInformational n) w s y := by
  unfold HstInformational hstInformational; exact gives_pure
/-- HTTPStatus.is_success (:38-39) -/
def hstSuccess (n : Int) : L V := return .bool (decide (200 ≤ n ∧ n ≤ 299))
def HstSuccess (n : Int) (_ : World) (s : S) (y : R V) : Prop := y = (.ok (.bool (decide (200 ≤ n ∧ n ≤ 299))), s)
theorem hstSuccess_iff {n w s y} : HstSuccess n w s y ↔ Gives (hstSuccess n) w s y := by
  unfold HstSuccess hstSuccess; exact gives_pure
/-- HTTPStatus.is_redirection (:42-43) -/
def hstRedirection (n : Int) : L V := return .bool (decide (300 ≤ n ∧ n ≤ 399))
def HstRedirection (n : Int) (_ : World) (s : S) (y : R V) : Prop := y = (.ok (.bool (decide (300 ≤ n ∧ n ≤ 399))), s)
theorem hstRedirection_iff {n w s y} : HstRedirection n w s y ↔ Gives (hstRedirection n) w s y := by
  unfold HstRedirection hstRedirection; exact gives_pure
/-- HTTPStatus.is_client_error (:46-47) -/
def hstClient (n : Int) : L V := return .bool (decide (400 ≤ n ∧ n ≤ 499))
def HstClient (n : Int) (_ : World) (s : S) (y : R V) : Prop := y = (.ok (.bool (decide (400 ≤ n ∧ n ≤ 499))), s)
theorem hstClient_iff {n w s y} : HstClient n w s y ↔ Gives (hstClient n) w s y := by
  unfold HstClient hstClient; exact gives_pure
/-- HTTPStatus.is_server_error (:50-51) -/
def hstServer (n : Int) : L V := return .bool (decide (500 ≤ n ∧ n ≤ 599))
def HstServer (n : Int) (_ : World) (s : S) (y : R V) : Prop := y = (.ok (.bool (decide (500 ≤ n ∧ n ≤ 599))), s)
theorem hstServer_iff {n w s y} : HstServer n w s y ↔ Gives (hstServer n) w s y := by
  unfold HstServer hstServer; exact gives_pure
/-- HTTPMethod.__new__(cls, value, description) (:196-200) -/
def hstMethod (a : V × V × V) : L V := do let o ← fn "str.__new__" [a.1, a.2.1] []; let _ ← sets o "_value_" a.2.1; let _ ← sets o "description" a.2.2; return o
def HstMethod (a : V × V × V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "str.__new__" [a.1, a.2.1] s []) y fun o s => Put o "_value_" a.2.1 w s y fun s => Put o "description" a.2.2 w s y fun s => y = (.ok (o), s)
theorem hstMethod_iff {a w s y} : HstMethod a w s y ↔ Gives (hstMethod a) w s y := by
  unfold HstMethod hstMethod; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure
/-- HTTPMethod.__repr__(self) (:202-203) -/
def hstRepr (o : V) : L V := do let c ← rd o "__class__"; let c ← rd c "__name__"; let c ← lift (strA c); let n ← rd o "_name_"; let n ← lift (strA n); return .str (cs "<" ++ (c ++ (cs "." ++ (n ++ cs ">"))))
def HstRepr (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "__class__" w s y fun c s => ReadP c "__name__" w s y fun c s => StrA c w s y fun c s => ReadP o "_name_" w s y fun n s => StrA n w s y fun n s => y = (.ok (.str (cs "<" ++ (c ++ (cs "." ++ (n ++ cs ">"))))), s)
theorem hstRepr_iff {o w s y} : HstRepr o w s y ↔ Gives (hstRepr o) w s y := by
  unfold HstRepr hstRepr; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => strA_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => strA_iff h) fun _ _ => gives_pure

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

