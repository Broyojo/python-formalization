import PyLean.TextLibs.Rt.AddrsMail
import PyLean.TextLibs.Rt.AddrReadWrong

/-! Wrong versions of `getaddresses`, each with texts for which its result is another one. -/

set_option linter.unusedVariables false
namespace PyLean.TextLibs.Rt.Adr

open PyLean PyLean.JsonMod PyLean.JsonMod.Any PyLean.TextLibs.Gp PyLean.TextLibs.Ck PyLean.TextLibs.Em
open PyLean.JsonMod.DecObj (JM Exn Out Then raise lift bind_run pure_run raise_run ite_run)

local macro "no" h:term : term => `(absurd $h (by decide +kernel))
def val (o : Out St V V) : Option V := match o with | (.ok v, _) => some v | _ => none
def nil : St := { tape := [] }
def room (F : Nat) (vs : List PStr) : Bool := vs.length < F && vs.all (fun v => v.length + 9 < F) && 2 * (joinT (cs ", ") (vs.map keep)).length + 2 < F && (joinT (cs ", ") vs).length < 1000 && (joinT (cs ", ") (vs.map keep)).length < 1000 &&
  (joinT (cs ", ") vs).all (fun c => !UnicodeObj.isSpace c || (cs " \t\r\n").contains c) && (joinT (cs ", ") (vs.map keep)).all (fun c => !UnicodeObj.isSpace c || (cs " \t\r\n").contains c)
theorem mail_at {f : MailFn} (h : AddressesLaw f) (l : List String) (b : Bool) (q : room 90 (l.map cs) = true) :
    val (f 90 0 (.list (.chain (strs (l.map cs))), .bool b) nil) = val (real2 90 0 (.list (.chain (strs (l.map cs))), .bool b) nil) := by
  simp only [room, Bool.and_eq_true, decide_eq_true_eq] at q
  obtain ⟨⟨⟨⟨⟨⟨q1, q2⟩, q3⟩, q4⟩, q5⟩, q6⟩, q7⟩ := q
  have big : (1000 : Int) < ssizeMax := by decide
  have R : Room 90 (l.map cs) := ⟨q1, fun v hv => by simpa using List.all_eq_true.1 q2 v hv, q3, by omega, by omega⟩
  have tm : ∀ t : PStr, t.all (fun c => !UnicodeObj.isSpace c || (cs " \t\r\n").contains c) = true → Tame t := fun t h c m e => by
    have := List.all_eq_true.1 h c m; rw [e] at this; simpa using this
  cases b with
  | false =>
    obtain ⟨m, L⟩ := listReal_proven.2 _ (tm _ q6)
    obtain ⟨s1, e1⟩ := (h 90 0 _ nil R).1 m L
    obtain ⟨s2, e2⟩ := (addressesReal_proven 90 0 _ nil R).1 m L
    rw [show real2 90 0 _ nil = _ from e2, e1]; rfl
  | true =>
    obtain ⟨m, L⟩ := listReal_proven.2 _ (tm _ q7)
    obtain ⟨s1, e1⟩ := (h 90 0 _ nil R).2 m L
    obtain ⟨s2, e2⟩ := (addressesReal_proven 90 0 _ nil R).2 m L
    rw [show real2 90 0 _ nil = _ from e2, e1]; rfl
/-- One function of the module another one -/
def with_ (name : String) (r : List V → JM St V V) : MailFn := fun F n => getaddressesP F { utQ F (n + 5) with call := fun f a => if f = .glob name then r a else (utQ F (n + 5)).call f a }
/-- The commas in quoted names count too; the texts are put together with a blank; parentheses that do not match are let through; an address with a bracket is given;
the strict mode is always off; always on; the first pairs are given if there are too many -/
theorem mail_wrong : ¬AddressesLaw (with_ "_strip_quoted_realnames" fun a => pure (a.headD .none)) ∧
    ¬AddressesLaw (fun F n => getaddressesP F { utQ F (n + 5) with op := fun o a => match o, a with | .meth "join", [_, x] => (utQ F (n + 5)).op (.meth "join") [.str [32], x] | _, _ => (utQ F (n + 5)).op o a }) ∧
    ¬AddressesLaw (with_ "_pre_parse_validation" fun a => pure (a.headD .none)) ∧ ¬AddressesLaw (with_ "_post_parse_validation" fun a => pure (a.headD .none)) ∧
    ¬AddressesLaw (fun F n a => real2 F n (a.1, .bool false)) ∧ ¬AddressesLaw (fun F n a => real2 F n (a.1, .bool true)) :=
  ⟨fun h => no mail_at h ["\"a, b\" <c@d>"] true (by decide +kernel), fun h => no mail_at h ["a@b", "c@d"] false (by decide +kernel), fun h => no mail_at h ["a@b (x"] true (by decide +kernel),
    fun h => no mail_at h ["a@[b"] true (by decide +kernel), fun h => no mail_at h ["a@b <c@d>"] true (by decide +kernel), fun h => no mail_at h ["a@b <c@d>"] false (by decide +kernel)⟩
end PyLean.TextLibs.Rt.Adr
