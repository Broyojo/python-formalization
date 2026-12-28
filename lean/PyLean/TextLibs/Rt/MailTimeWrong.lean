import PyLean.TextLibs.Rt.MailTime
/-! Wrong versions of `mktime_tz` that differ in a result on actual values. -/
namespace PyLean.TextLibs.Rt.Mail
open PyLean PyLean.JsonMod PyLean.JsonMod.Any PyLean.TextLibs.Gp PyLean.TextLibs.Ck PyLean.TextLibs.Em
open PyLean.JsonMod.DecObj (JM Exn Out raise lift bind_run pure_run)

local macro "no" h:term : term => `(absurd $h (by decide +kernel))
/-- A `time.mktime` that shows the flag and the year -/
def mkShow (l : List V) : Except PyExc Int := match l with | [.int y, _, _, _, _, _, _, _, .int f] => .ok (10 * y + f) | _ => .error (.typeError "")
def tup10 (l : List Int) (z : V) : V := .tup (.chain (l.map .int ++ [z]))
def val (r : Out St V V) : V := match r.1 with | .ok v => v | .error _ => .glob "raised"

/-- 9 November 2001, 01:08:47 -0500 is 1005286127; 1 March 2000 at +0100; the flag of mktime -/
theorem mk_at {f : (List V → Except PyExc Int) → V → JM St V V} (h : MktimeTzLaw f) :
    val (f mkShow (tup10 [2001, 11, 9, 1, 8, 47, 0, 1, 1] (.int (-18000))) { tape := [] }) = .int 1005286127 ∧
    val (f mkShow (tup10 [2001, 11, 9, 1, 8, 47, 0, 1, 1] .none) { tape := [] }) = .int 20009 := by
  constructor
  · obtain ⟨t, r, e⟩ := (h mkShow { tape := [] } 2001 11 9 1 8 47 0 1 1 (by decide) (by decide) (by decide) (by decide)).1 (-18000)
    have : t = 1005286127 := by
      rw [show secondsTo 2001 11 9 1 8 47 = 1005268127 by decide +kernel] at e; omega
    exact (congrArg val r).trans (by rw [this]; rfl)
  · exact (congrArg val (h mkShow { tape := [] } 2001 11 9 1 8 47 0 1 1 (by decide) (by decide) (by decide) (by decide)).2).trans rfl

def sub2 (mk : List V → Except PyExc Int) (o : Op → List V → Option (JM St V V)) : XWorld St V := { dW mk with op := fun a l => (o a l).getD ((dW mk).op a l) }
/-- The offset is added; it is left out; no zone counts as UTC; the flag of the data goes to `time.mktime` -/
theorem mk_wrong :
    ¬MktimeTzLaw (fun mk => mktimeTzP (sub2 mk fun o l => match o, l with | .sub, [.int a, .int b] => some (pure (.int (a + b))) | _, _ => none)) ∧
    ¬MktimeTzLaw (fun mk => mktimeTzP (sub2 mk fun o l => match o, l with | .sub, [a, _] => some (pure a) | _, _ => none)) ∧
    ¬MktimeTzLaw (fun mk a => match a with | .tup t => mktimeTzP (dW mk) (.tup (.chain (t.items.take 9 ++ [match (t.items[9]? : Option V) with | some (V.int z) => V.int z | _ => V.int 0]))) | a => mktimeTzP (dW mk) a) ∧
    ¬MktimeTzLaw (fun mk => mktimeTzP (sub2 mk fun o l => match o, l with | .slice, [.tup t, .none, _] => some (pure (.tup (.chain (t.items.take 9)))) | .add, [a, _] => some (pure a) | _, _ => none)) :=
  ⟨fun h => no (mk_at h).1, fun h => no (mk_at h).1, fun h => no (mk_at h).2, fun h => no (mk_at h).2⟩
end PyLean.TextLibs.Rt.Mail
