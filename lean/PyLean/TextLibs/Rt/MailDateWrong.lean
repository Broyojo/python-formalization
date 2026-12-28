import PyLean.TextLibs.Rt.MailDate
/-! Wrong versions of `format_datetime` and `formatdate` that differ in a result on actual values. -/
namespace PyLean.TextLibs.Rt.Mail
open PyLean PyLean.JsonMod PyLean.JsonMod.Any PyLean.TextLibs.Gp PyLean.TextLibs.Ck PyLean.TextLibs.Em
open PyLean.JsonMod.DecObj (JM Exn Out raise lift bind_run pure_run)

local macro "no" h:term : term => `(absurd $h (by decide +kernel))
def textOf (r : Out St V V) : PStr := match r.1 with | .ok (.str t) => t | .ok _ => cs "other" | .error (.py (.valueError t)) => cs t | .error _ => cs "raised"
def st0 : St := { tape := [] }
/-- 9 November 2001, 01:08:47 -/
theorem fri : Falls 1005268127 2001 11 9 1 8 47 := by constructor <;> decide +kernel
theorem fri2 : Falls (1005268127 + 60 * -90) 2001 11 8 23 38 47 := by constructor <;> decide +kernel

theorem fd_at {f : V × V → JM St V V} (h : FormatDtLaw f) :
    textOf (f (stampV 1005268127 utcV, .bool true) st0) = cs "Fri, 09 Nov 2001 01:08:47 GMT" ∧
    textOf (f (stampV 1005268127 (zoneV 60), .bool true) st0) = cs "usegmt option requires a UTC datetime" ∧
    textOf (f (stampV 1005268127 .none, .bool false) st0) = cs "Fri, 09 Nov 2001 01:08:47 -0000" ∧
    textOf (f (stampV 1005268127 (zoneV (-90)), .bool false) st0) = cs "Fri, 09 Nov 2001 01:08:47 -0130" ∧
    textOf (f (stampV 1005268127 .none, .bool true) st0) = cs "usegmt option requires a UTC datetime" := by
  obtain ⟨a, n, b, c, _, d⟩ := h st0 _ _ _ _ _ _ _ fri
  exact ⟨(congrArg textOf a).trans (by decide +kernel), (congrArg textOf (b 60)).trans (by decide +kernel), (congrArg textOf c).trans (by decide +kernel), (congrArg textOf (d (-90))).trans (by decide +kernel),
    (congrArg textOf n).trans (by decide +kernel)⟩
def sW2 (o : Op → List V → Option (JM St V V)) (p : String → List V → Option (JM St V V)) : XWorld St V :=
  let w := sW (fun _ => 0) sCall0
  { w with op := fun a l => (o a l).getD (w.op a l), prim := fun a l => (p a l).getD (w.prim a l) }
/-- GMT for every tzinfo; +0000 without a tzinfo; the sign of the offset is lost; the first day of the week is Sunday; GMT also without a tzinfo -/
theorem fdt_wrong :
    ¬FormatDtLaw (formatDtP (sW2 (fun _ _ => none) fun n _ => if n = "!=" then some (pure (.bool false)) else none)) ∧
    ¬FormatDtLaw (fun a => match a with | (.cons c (.cons t (.cons .none .nil)), .bool false) => formatDtP (sW (fun _ => 0) sCall0) (.cons c (.cons t (.cons utcV .nil)), .bool false) | a => formatDtP (sW (fun _ => 0) sCall0) a) ∧
    ¬FormatDtLaw (formatDtP (sW2 (fun o l => match o, l with | .meth "strftime", [.cons _ (.cons _ (.cons (.cons _ (.int m)) .nil)), _] => some (pure (.str (offText m.natAbs))) | _, _ => none) fun _ _ => none)) ∧
    ¬FormatDtLaw (formatDtP (sW2 (fun o l => match o, l with
      | .meth "timetuple", [.cons _ (.cons (.int w) _)] => some (match tupleV w with | .tup t => pure (.tup (.chain (t.items.set 6 (.int ((w / 86400 + 4) % 7))))) | v => pure v)
      | _, _ => none) fun _ _ => none)) ∧
    ¬FormatDtLaw (fun a => match a with | (.cons c (.cons t (.cons .none .nil)), .bool true) => formatDtP (sW (fun _ => 0) sCall0) (.cons c (.cons t (.cons utcV .nil)), .bool true) | a => formatDtP (sW (fun _ => 0) sCall0) a) :=
  ⟨fun h => no (fd_at h).2.1, fun h => no (fd_at h).2.2.1, fun h => no (fd_at h).2.2.2.1, fun h => no (fd_at h).1, fun h => no (fd_at h).2.2.2.2⟩

theorem fo_at {f : (Int → Int) → Int → V × V × V → JM St V V} (h : FormatdateLaw f) :
    textOf (f (fun _ => -90) 1005268127 (.none, .bool false, .bool false) st0) = cs "Fri, 09 Nov 2001 01:08:47 -0000" ∧
    textOf (f (fun _ => -90) 5 (.int 1005268127, .bool false, .bool true) st0) = cs "Fri, 09 Nov 2001 01:08:47 GMT" ∧
    textOf (f (fun _ => -90) 5 (.int 1005268127, .bool true, .bool true) st0) = cs "Thu, 08 Nov 2001 23:38:47 -0130" := by
  have a := h (fun _ => -90) 1005268127 st0 1005268127 .none (.inr ⟨rfl, rfl⟩)
  have b := h (fun _ => -90) 5 st0 1005268127 _ (.inl rfl)
  exact ⟨(congrArg textOf (a.1 _ _ _ _ _ _ fri).2).trans (by decide +kernel), (congrArg textOf (b.1 _ _ _ _ _ _ fri).1).trans (by decide +kernel), (congrArg textOf (b.2 _ _ _ _ _ _ fri2 true)).trans (by decide +kernel)⟩
def sW3 (off : Int → Int) (now : Int) (o : Op → List V → Option (JM St V V)) : XWorld St V :=
  let w := sW off (sCall off now)
  { w with op := fun a l => (o a l).getD (w.op a l) }
/-- None counts as 0; the local time gets the offset the other way; the tzinfo stays, so +0000; `usegmt` goes before `localtime` -/
theorem fdate_wrong :
    ¬FormatdateLaw (fun off now a => formatdateP (sW off (sCall off now)) (if a.1 = .none then .int 0 else a.1, a.2)) ∧
    ¬FormatdateLaw (fun off now => formatdateP (sW3 off now fun o l => match o, l with | .meth "astimezone", [.cons _ (.cons (.int w) _)] => some (pure (stampV (w - 60 * off w) (zoneV (off w)))) | _, _ => none)) ∧
    ¬FormatdateLaw (fun off now => formatdateP (sW3 off now fun o l => match o, l with | .meth "replace(tzinfo=)", [d, _] => some (pure d) | _, _ => none)) ∧
    ¬FormatdateLaw (fun off now a => formatdateP (sW off (sCall off now)) (a.1, if a.2.2 = .bool true then .bool false else a.2.1, a.2.2)) :=
  ⟨fun h => no (fo_at h).1, fun h => no (fo_at h).2.2, fun h => no (fo_at h).1, fun h => no (fo_at h).2.2⟩
end PyLean.TextLibs.Rt.Mail
