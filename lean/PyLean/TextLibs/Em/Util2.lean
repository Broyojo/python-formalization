import PyLean.TextLibs.Em.Util

/-! Lib/email/utils.py, CPython 3.15.2, over arbitrary objects: the dates, `make_msgid`, and the RFC 2231 functions. The notation is that of Util.lean. -/

namespace PyLean.TextLibs.Em

open PyLean PyLean.JsonMod PyLean.JsonMod.Any PyLean.TextLibs.Gp PyLean.TextLibs.Ck
open PyLean.JsonMod.DecObj (JM Exn Out Then raise lift bind_run pure_run raise_run ite_run)

/-! ### Dates, :230-284, 315-326, 482-493 -/

def weekT : List PStr := ["Mon", "Tue", "Wed", "Thu", "Fri", "Sat", "Sun"].map cs
def monT : List PStr := ["Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec"].map cs

def fmtTimeP : Fn Gp.Two := fun W (t, zone) => do
  let day ← W.op .item [W.list (weekT.map W.str), ← W.op .item [t, W.int 6]]
  let d ← W.op .item [t, W.int 2]
  let m ← W.op .sub [← W.op .item [t, W.int 1], W.int 1]
  let month ← W.op .item [W.list (monT.map W.str), m]
  let y ← W.op .item [t, W.int 0]
  let h ← W.op .item [t, W.int 3]
  let mi ← W.op .item [t, W.int 4]
  let sec ← W.op .item [t, W.int 5]
  pct W "%s, %02d %s %04d %02d:%02d:%02d %s" [day, d, month, y, h, mi, sec, zone]
/-- The items of `timetuple` are read in the order 6, 2, 1, 0, 3, 4, 5, the name of the day after the first and that of the month after the third, and then formatted. -/
def FmtTimeSteps : Steps Gp.Two := fun W a s R =>
  let t := a.1
  Then (W.op .item [t, W.int 6] s) R fun x s => Then (W.op .item [W.list (weekT.map W.str), x] s) R fun day s => Then (W.op .item [t, W.int 2] s) R fun d s =>
  Then (W.op .item [t, W.int 1] s) R fun m s => Then (W.op .sub [m, W.int 1] s) R fun m s => Then (W.op .item [W.list (monT.map W.str), m] s) R fun month s =>
  Then (W.op .item [t, W.int 0] s) R fun y s => Then (W.op .item [t, W.int 3] s) R fun h s => Then (W.op .item [t, W.int 4] s) R fun mi s =>
  Then (W.op .item [t, W.int 5] s) R fun sec s =>
  R = W.prim "%" [W.str (cs "%s, %02d %s %04d %02d:%02d:%02d %s"), W.tuple [day, d, month, y, h, mi, sec, a.2]] s
theorem fmtTime_exact : Exact FmtTimeSteps fmtTimeP := Fixes.exact fun σ O W a s R => by
  rw [← then_last (fmtTimeP W a s) R]
  simp only [fmtTimeP, FmtTimeSteps, pct, then_bind]
  simp only [then_last]

def formatdateP : Fn Three := fun W (timeval, localtime, usegmt) => do
  let timeval ← if W.isNone timeval then g W "time.time" [] else pure timeval
  let dt ← g W "datetime.datetime.fromtimestamp" [timeval, W.glob "datetime.timezone.utc"]
  if ← W.truth localtime then g W "format_datetime" [← W.op (.meth "astimezone") [dt], W.bool false]
  else if ← W.truth usegmt then g W "format_datetime" [dt, usegmt]
  else g W "format_datetime" [← W.op (.meth "replace(tzinfo=)") [dt, W.none], usegmt]
/-- `dt = datetime.datetime.fromtimestamp(timeval, datetime.timezone.utc)`, with `time.time()` for None. The result is `format_datetime(dt.astimezone(), False)`
if `localtime` is true, else `format_datetime(dt, usegmt)` if `usegmt` is, else `format_datetime(dt.replace(tzinfo=None), usegmt)`. -/
def FormatdateSteps : Steps Three := fun W a s R =>
  let rest (t : _) (s : _) : Prop := Then (W.call (W.glob "datetime.datetime.fromtimestamp") [t, W.glob "datetime.timezone.utc"] s) R fun dt s =>
    Then (W.truth a.2.1 s) R fun loc s => if loc then Then (W.op (.meth "astimezone") [dt] s) R fun dt s => R = W.call (W.glob "format_datetime") [dt, W.bool false] s
    else Then (W.truth a.2.2 s) R fun gmt s => if gmt then R = W.call (W.glob "format_datetime") [dt, a.2.2] s
    else Then (W.op (.meth "replace(tzinfo=)") [dt, W.none] s) R fun dt s => R = W.call (W.glob "format_datetime") [dt, a.2.2] s
  if W.isNone a.1 = true then Then (W.call (W.glob "time.time") [] s) R rest else rest a.1 s
theorem formatdate_exact : Exact FormatdateSteps formatdateP := Fixes.exact fun σ O W a s R => by
  rw [← then_last (formatdateP W a s) R]
  simp only [formatdateP, FormatdateSteps, then_bind, then_ite, then_pure, g]
  simp only [then_last]

section
variable {σ O : Type}
def tzOf (W : XWorld σ O) (dt : O) : JM σ O O := W.getattr dt "tzinfo"
end

def formatDtP : Fn Gp.Two := fun W (dt, usegmt) => do
  let now ← W.op (.meth "timetuple") [dt]
  if ← W.truth usegmt then
    let bad ← if W.isNone (← tzOf W dt) then pure true else do cmpB W "!=" (← tzOf W dt) (W.glob "datetime.timezone.utc")
    if bad then raise (W.exc "ValueError" (cs "usegmt option requires a UTC datetime"))
    else g W "_format_timetuple_and_zone" [now, W.str (cs "GMT")]
  else if W.isNone (← tzOf W dt) then g W "_format_timetuple_and_zone" [now, W.str (cs "-0000")]
  else
    let zone ← W.op (.meth "strftime") [dt, W.str (cs "%z")]
    g W "_format_timetuple_and_zone" [now, zone]
/-- `now = dt.timetuple()`. With a true `usegmt` ValueError('usegmt option requires a UTC datetime') if `dt.tzinfo` is None or, read again, `!= datetime.timezone.utc`,
else the zone is 'GMT'. Without it the zone is '-0000' for a `dt.tzinfo` that is None and else `dt.strftime('%z')`. The result is `_format_timetuple_and_zone(now, zone)`. -/
def FormatDtSteps : Steps Gp.Two := fun W a s R =>
  let dt := a.1
  Then (W.op (.meth "timetuple") [dt] s) R fun now s =>
  let out (zone : _) (s : _) : Prop := R = W.call (W.glob "_format_timetuple_and_zone") [now, zone] s
  Then (W.truth a.2 s) R fun gmt s => Then (W.getattr dt "tzinfo" s) R fun tz s =>
  if gmt then
    let bad (s : _) : Prop := R = (.error (W.exc "ValueError" (cs "usegmt option requires a UTC datetime")), s)
    if W.isNone tz = true then bad s
    else Then (W.getattr dt "tzinfo" s) R fun tz s => Then (cmpB W "!=" tz (W.glob "datetime.timezone.utc") s) R fun ne s => if ne then bad s else out (W.str (cs "GMT")) s
  else if W.isNone tz = true then out (W.str (cs "-0000")) s else Then (W.op (.meth "strftime") [dt, W.str (cs "%z")] s) R out
theorem formatDt_exact : Exact FormatDtSteps formatDtP := Fixes.exact fun σ O W a s R => by
  rw [← then_last (formatDtP W a s) R]
  simp only [formatDtP, FormatDtSteps, tzOf, then_bind, then_ite, then_pure, then_raise, g]
  simp only [then_last]
  refine then_congr fun now s => then_congr fun gmt s => ?_
  cases gmt <;> simp only [Bool.false_eq_true, ite_false, ite_true]

def makeMsgidP : Fn Gp.Two := fun W (idstring, domain) => do
  let t ← W.prim "*" [← g W "time.time" [], W.int 100]
  let timeval ← g W "int" [t]
  let pid ← g W "os.getpid" []
  let randint ← g W "random.getrandbits" [W.int 64]
  let idstring ← if W.isNone idstring then pure (W.str []) else W.op .add [W.str (cs "."), idstring]
  let domain ← if W.isNone domain then g W "socket.getfqdn" [] else pure domain
  pct W "<%d.%d.%d%s@%s>" [timeval, pid, randint, idstring, domain]
/-- `int(time.time() * 100)`, `os.getpid()` and `random.getrandbits(64)`; then `'.' + idstring`, or `''` for None; then `socket.getfqdn()` for a domain that is None;
and the five are formatted by `'<%d.%d.%d%s@%s>'`. -/
def MakeMsgidSteps : Steps Gp.Two := fun W a s R =>
  Then (W.call (W.glob "time.time") [] s) R fun t s => Then (W.prim "*" [t, W.int 100] s) R fun t s => Then (W.call (W.glob "int") [t] s) R fun timeval s =>
  Then (W.call (W.glob "os.getpid") [] s) R fun pid s => Then (W.call (W.glob "random.getrandbits") [W.int 64] s) R fun rand s =>
  let rest (id : _) (s : _) : Prop :=
    let out (domain : _) (s : _) : Prop := R = W.prim "%" [W.str (cs "<%d.%d.%d%s@%s>"), W.tuple [timeval, pid, rand, id, domain]] s
    if W.isNone a.2 = true then Then (W.call (W.glob "socket.getfqdn") [] s) R out else out a.2 s
  if W.isNone a.1 = true then rest (W.str []) s else Then (W.op .add [W.str (cs "."), a.1] s) R rest
theorem makeMsgid_exact : Exact MakeMsgidSteps makeMsgidP := Fixes.exact fun σ O W a s R => by
  rw [← then_last (makeMsgidP W a s) R]
  simp only [makeMsgidP, MakeMsgidSteps, pct, then_bind, then_ite, then_pure, g]
  simp only [then_last]

section
variable {σ O β : Type}
/-- `raise ValueError('Invalid date value or format "%s"' % str(data))` -/
def badDate (W : XWorld σ O) (data : O) : JM σ O O := do
  let t ← W.text (← g W "str" [data])
  raise (W.exc "ValueError" (cs "Invalid date value or format \"" ++ t ++ cs "\""))
def BadDate (W : XWorld σ O) (data : O) (s : σ) (R : Out σ O β) : Prop :=
  Then (W.call (W.glob "str") [data] s) R fun x s => Then (W.text x s) R fun t s =>
  R = (.error (W.exc "ValueError" (cs "Invalid date value or format \"" ++ t ++ cs "\"")), s)
theorem badDate_iff (W : XWorld σ O) (data : O) (s : σ) (R : Out σ O β) (k : O → σ → Prop) : Then (badDate W data s) R k ↔ BadDate W data s R := by
  simp only [badDate, BadDate, then_bind, then_raise, g]

theorem try_last {α : Type} (m : JM σ O α) (p : Exn O → Bool) (h : Exn O → JM σ O α) (s : σ) (R : Out σ O β) (k : α → σ → Prop) :
    Then (tryX m p h s) R k ↔ Tries (m s) p R k fun e s => Then (h e s) R k := then_try m p h s R k
end

def toDatetimeP : Fn Gp.One := fun W data => do
  let p ← g W "_parsedate_tz" [data]
  if W.isNone p then badDate W data
  else
    let (dtuple, tz) ← W.unpack2 (← W.prim "*init, last" [p])
    if W.isNone tz then
      tryX (do
        let a ← W.op .slice [dtuple, W.none, W.int 6]
        W.prim "f(*args)" [W.glob "datetime.datetime", a]) (W.excIs "OverflowError") fun _ => badDate W data
    else
      tryX (do
        let a ← W.op .slice [dtuple, W.none, W.int 6]
        let d ← g W "datetime.timedelta(seconds=)" [tz]
        let z ← g W "datetime.timezone" [d]
        W.prim "f(*args, tzinfo=)" [W.glob "datetime.datetime", a, z]) (W.excIs "OverflowError") fun _ => badDate W data
/-- `p = _parsedate_tz(data)`; ValueError with `str(data)` if it is None. Else `*dtuple, tz = p`, and `datetime.datetime(*dtuple[:6])`, for a `tz` that is not None
with `tzinfo=datetime.timezone(datetime.timedelta(seconds=tz))`; an OverflowError of any of these steps becomes the same ValueError, and every other exception goes out. -/
def ToDatetimeSteps : Steps Gp.One := fun W data s R =>
  let Try (r : _) (k : _ → _ → Prop) : Prop := Tries r (W.excIs "OverflowError") R k fun _ s => BadDate W data s R
  Then (W.call (W.glob "_parsedate_tz") [data] s) R fun p s => if W.isNone p = true then BadDate W data s R else
  Then (W.prim "*init, last" [p] s) R fun q s => Then (W.unpack2 q s) R fun q s =>
  if W.isNone q.2 = true then
    Try (W.op .slice [q.1, W.none, W.int 6] s) fun a s => Try (W.prim "f(*args)" [W.glob "datetime.datetime", a] s) fun r s => R = (.ok r, s)
  else
    Try (W.op .slice [q.1, W.none, W.int 6] s) fun a s => Try (W.call (W.glob "datetime.timedelta(seconds=)") [q.2] s) fun d s =>
    Try (W.call (W.glob "datetime.timezone") [d] s) fun z s => Try (W.prim "f(*args, tzinfo=)" [W.glob "datetime.datetime", a, z] s) fun r s => R = (.ok r, s)
theorem toDatetime_exact : Exact ToDatetimeSteps toDatetimeP := Fixes.exact fun σ O W a s R => by
  rw [← then_last (toDatetimeP W a s) R]
  simp only [toDatetimeP, ToDatetimeSteps, then_bind, then_ite, try_bind, g, badDate_iff]
  refine then_congr fun p s => ite_iff Iff.rfl (then_congr fun q s => then_congr fun q s => ite_iff (tries_congr (fun a s => ?_) fun _ s => Iff.rfl)
    (tries_congr (fun a s => tries_congr (fun d s => tries_congr (fun z s => ?_) fun _ s => Iff.rfl) fun _ s => Iff.rfl) fun _ s => Iff.rfl))
  · rw [then_try]; exact tries_congr (fun _ _ => Iff.rfl) fun _ s => (badDate_iff W _ s R _).symm
  · rw [then_try]; exact tries_congr (fun _ _ => Iff.rfl) fun _ s => (badDate_iff W _ s R _).symm

def localtimeP : Fn Gp.One := fun W dt => do
  let dt ← if W.isNone dt then g W "datetime.datetime.now" [] else pure dt
  W.op (.meth "astimezone") [dt]
/-- `dt.astimezone()`, with `datetime.datetime.now()` for None. -/
def LocaltimeSteps : Steps Gp.One := fun W dt s R =>
  let rest (dt : _) (s : _) : Prop := R = W.op (.meth "astimezone") [dt] s
  if W.isNone dt = true then Then (W.call (W.glob "datetime.datetime.now") [] s) R rest else rest dt s
theorem localtime_exact : Exact LocaltimeSteps localtimeP := Fixes.exact fun σ O W a s R => by
  rw [← then_last (localtimeP W a s) R]
  simp only [localtimeP, LocaltimeSteps, then_bind, then_ite, then_pure, g]
  simp only [then_last]

/-! ### RFC 2231, :372-392 and :452-473 -/

def dec2231P : Fn Gp.One := fun W s => do
  let parts ← W.op (.meth "split") [s, W.str (cs "'"), W.int 2]
  if ← cmpB W "<=" (← g W "len" [parts]) (W.int 2) then return W.tuple [W.none, W.none, s] else return parts
/-- `parts = s.split("'", 2)`; `(None, None, s)` if `len(parts) <= 2`, else `parts` itself. -/
def Dec2231Steps : Steps Gp.One := fun W a s R =>
  Then (W.op (.meth "split") [a, W.str (cs "'"), W.int 2] s) R fun parts s => Then (W.call (W.glob "len") [parts] s) R fun n s =>
  Then (cmpB W "<=" n (W.int 2) s) R fun few s => if few then R = (.ok (W.tuple [W.none, W.none, a]), s) else R = (.ok parts, s)
theorem dec2231_exact : Exact Dec2231Steps dec2231P := Fixes.exact fun σ O W a s R => by
  rw [← then_last (dec2231P W a s) R]
  simp only [dec2231P, Dec2231Steps, then_bind, then_ite, then_pure, g]

def enc2231P : Fn Three := fun W (s, charset, language) => do
  let enc := if ← W.truth charset then charset else W.str (cs "ascii")
  let s ← g W "urllib.parse.quote(safe=, encoding=)" [s, W.str [], enc]
  if W.isNone charset && W.isNone language then return s
  else
    let language := if W.isNone language then W.str [] else language
    let c ← strF W charset
    let l ← strF W language
    let t ← strF W s
    return W.str (c ++ cs "'" ++ l ++ cs "'" ++ t)
/-- `urllib.parse.quote(s, safe='', encoding=charset or 'ascii')`; this itself if both are None. Else the text `charset'language'` before it, with `''` for a
language that is None, and `str(charset)` for any charset. -/
def Enc2231Steps : Steps Three := fun W a s R =>
  Then (W.truth a.2.1 s) R fun c s =>
  Then (W.call (W.glob "urllib.parse.quote(safe=, encoding=)") [a.1, W.str [], if c then a.2.1 else W.str (cs "ascii")] s) R fun q s =>
  if (W.isNone a.2.1 && W.isNone a.2.2) = true then R = (.ok q, s)
  else Then (strF W a.2.1 s) R fun c s => Then (strF W (if W.isNone a.2.2 = true then W.str [] else a.2.2) s) R fun l s => Then (strF W q s) R fun t s =>
    R = (.ok (W.str (c ++ cs "'" ++ l ++ cs "'" ++ t)), s)
theorem enc2231_exact : Exact Enc2231Steps enc2231P := Fixes.exact fun σ O W a s R => by
  rw [← then_last (enc2231P W a s) R]
  simp only [enc2231P, Enc2231Steps, then_bind, then_ite, then_pure, g]

def collapseP : Fn Three := fun W (value, errors, fallback) => do
  let bad ← if ← W.isinst value "tuple" then do cmpB W "!=" (← g W "len" [value]) (W.int 3) else pure true
  if bad then g W "unquote" [value]
  else
    let v ← W.unpack 3 value
    let charset := if W.isNone (v 0) then fallback else v 0
    let raw ← g W "bytes" [v 2, W.str (cs "raw-unicode-escape")]
    tryX (do
      let _ ← g W "codecs.lookup" [charset]
      g W "str" [raw, charset, errors]) (W.excIs "LookupError") fun _ => g W "unquote" [v 2]
/-- `unquote(value)` for what is no tuple or has not `len(value) == 3`. Else `charset, language, text = value`; `bytes(text, 'raw-unicode-escape')`; and, with
`fallback_charset` for a charset that is None, `codecs.lookup(charset)` and `str(rawbytes, charset, errors)`; a LookupError of these two gives `unquote(text)`,
and every other exception goes out. -/
def CollapseSteps : Steps Three := fun W a s R =>
  let plain (s : _) : Prop := R = W.call (W.glob "unquote") [a.1] s
  Then (W.isinst a.1 "tuple" s) R fun tuple s => if tuple then
    Then (W.call (W.glob "len") [a.1] s) R fun n s => Then (cmpB W "!=" n (W.int 3) s) R fun ne s => if ne then plain s else
    Then (W.unpack 3 a.1 s) R fun v s =>
    let charset := if W.isNone (v 0) = true then a.2.2 else v 0
    let unknown (s : _) : Prop := R = W.call (W.glob "unquote") [v 2] s
    Then (W.call (W.glob "bytes") [v 2, W.str (cs "raw-unicode-escape")] s) R fun raw s =>
    Tries (W.call (W.glob "codecs.lookup") [charset] s) (W.excIs "LookupError") R
      (fun _ s => Tries (W.call (W.glob "str") [raw, charset, a.2.1] s) (W.excIs "LookupError") R (fun r s => R = (.ok r, s)) fun _ s => unknown s) fun _ s => unknown s
  else plain s
theorem collapse_exact : Exact CollapseSteps collapseP := Fixes.exact fun σ O W a s R => by
  rw [← then_last (collapseP W a s) R]
  simp only [collapseP, CollapseSteps, then_bind, then_ite, then_pure, try_bind, g]
  simp only [then_try, ite_true]
  simp only [then_last]

/-! ### `decode_params`, :398-450 -/

section
variable {σ O β : Type}
/-- The first loop, :408-418; the variable is `new_params`, and `d` is `rfc2231_params`. -/
def parPass (W : XWorld σ O) (d : O) (new : List O) (x : O) : JM σ O (List O) := do
  let (name, value) ← W.unpack2 x
  let encoded ← W.op (.meth "endswith") [name, W.str (cs "*")]
  let value ← g W "unquote" [value]
  let mo ← g W "rfc2231_continuation.match" [name]
  if ← W.truth mo then
    let (name, num) ← W.unpack2 (← W.op (.meth "group") [mo, W.str (cs "name"), W.str (cs "num")])
    let num ← if W.isNone num then pure num else g W "int" [num]
    let l ← W.op (.meth "setdefault") [d, name, W.list []]
    let _ ← W.op (.meth "append") [l, W.tuple [num, value, encoded]]
    return new
  else
    let t ← W.text (← g W "quote" [value])
    return new ++ [W.tuple [name, W.str (cs "\"" ++ t ++ cs "\"")]]

/-- For `name, value` of a parameter: `name.endswith('*')`, `unquote(value)` and the match of the name. Without a match `(name, '"%s"' % quote(value))` is added
to `new_params`. With one, `name, num` are its groups, `num` is made an int if it is not None, and `(num, value, encoded)` is appended to the list
`rfc2231_params.setdefault(name, [])`. -/
def ParPass (W : XWorld σ O) (d : O) (new : List O) (x : O) (s : σ) (R : Out σ O β) (again : List O → σ → Prop) : Prop :=
  Then (W.unpack2 x s) R fun p s => Then (W.op (.meth "endswith") [p.1, W.str (cs "*")] s) R fun encoded s => Then (W.call (W.glob "unquote") [p.2] s) R fun value s =>
  Then (W.call (W.glob "rfc2231_continuation.match") [p.1] s) R fun mo s => Then (W.truth mo s) R fun found s =>
  if found then
    Then (W.op (.meth "group") [mo, W.str (cs "name"), W.str (cs "num")] s) R fun q s => Then (W.unpack2 q s) R fun q s =>
    let put (num : O) (s : σ) : Prop := Then (W.op (.meth "setdefault") [d, q.1, W.list []] s) R fun l s =>
      Then (W.op (.meth "append") [l, W.tuple [num, value, encoded]] s) R fun _ s => again new s
    if W.isNone q.2 = true then put q.2 s else Then (W.call (W.glob "int") [q.2] s) R put
  else Then (W.call (W.glob "quote") [value] s) R fun q s => Then (W.text q s) R fun t s => again (new ++ [W.tuple [p.1, W.str (cs "\"" ++ t ++ cs "\"")]]) s
theorem parPass_iff (W : XWorld σ O) (d : O) (new : List O) (x : O) (s : σ) (R : Out σ O β) (again : List O → σ → Prop) :
    ParPass W d new x s R again ↔ Then (parPass W d new x s) R again := by
  simp only [ParPass, parPass, then_bind, then_ite, then_pure, g]

/-- `any(x[0] == 0 for x in continuations)` -/
def hasZero (W : XWorld σ O) (fuel : Nat) (c : O) : JM σ O Bool := do
  let it ← W.op .iter [c]
  whileX (fun (_ : Unit) => do
    match ← W.next it with
    | none => return .inr false
    | some x =>
      let y ← inGen W (W.op .item [x, W.int 0])
      let r ← inGen W (W.op .eq [y, W.int 0])
      if ← W.truth r then return .inr true else return .inl ()) fuel ()
def HasZero (W : XWorld σ O) (fuel : Nat) (c : O) (s : σ) (R : Out σ O β) (k : Bool → σ → Prop) : Prop :=
  Then (W.op .iter [c] s) R fun it s => LoopThen (fun (_ : Unit) s again done => Then (W.next it s) R fun x s => (x = none → done false s) ∧ ∀ x', x = some x' →
      GenThen W (W.op .item [x', W.int 0] s) R fun y s => GenThen W (W.op .eq [y, W.int 0] s) R fun r s => Then (W.truth r s) R fun zero s =>
      if zero then done true s else again () s) R k fuel () s
theorem hasZero_iff (W : XWorld σ O) (fuel : Nat) (c : O) (s : σ) (R : Out σ O β) (k : Bool → σ → Prop) :
    HasZero W fuel c s R k ↔ Then (hasZero W fuel c s) R k := by
  simp only [HasZero, hasZero, then_bind]
  refine then_congr fun it s => loop_iff (fun v => v) (fun v s again => ?_) fuel _ s
  simp only [then_bind]
  refine then_congr fun x s => ?_
  cases x with
  | none => simp [then_pure, onward]
  | some y => simp [then_bind, then_ite, then_pure, onward, inGen, then_try, then_raise, GenThen]

/-- The list that is sorted, :426-429. -/
def numbered (W : XWorld σ O) (fuel : Nat) (zero : Bool) (c : O) : JM σ O (List O) := do
  let it ← W.op .iter [c]
  if zero then
    forX W it (fun l x => do if W.isNone (← W.op .item [x, W.int 0]) then return l else return l ++ [x]) fuel []
  else
    forX W it (fun l x => do
      let a ← W.op .item [x, W.int 0]
      let a := if ← W.truth a then a else W.int 0
      let b ← W.op .item [x, W.int 1]
      let c ← W.op .item [x, W.int 2]
      return l ++ [W.tuple [a, b, c]]) fuel []
/-- With a 0: the `x` whose `x[0]` is not None. Without one: `(x[0] or 0, x[1], x[2])` for every `x`. -/
def Numbered (W : XWorld σ O) (fuel : Nat) (zero : Bool) (c : O) (s : σ) (R : Out σ O β) (k : List O → σ → Prop) : Prop :=
  Then (W.op .iter [c] s) R fun it s => if zero then
    ForThen W it R (fun l x s again => Then (W.op .item [x, W.int 0] s) R fun a s => if W.isNone a = true then again l s else again (l ++ [x]) s) k fuel [] s
  else ForThen W it R (fun l x s again => Then (W.op .item [x, W.int 0] s) R fun a s => Then (W.truth a s) R fun t s => Then (W.op .item [x, W.int 1] s) R fun b s =>
    Then (W.op .item [x, W.int 2] s) R fun c s => again (l ++ [W.tuple [if t then a else W.int 0, b, c]]) s) k fuel [] s
theorem numbered_iff (W : XWorld σ O) (fuel : Nat) (zero : Bool) (c : O) (s : σ) (R : Out σ O β) (k : List O → σ → Prop) :
    Numbered W fuel zero c s R k ↔ Then (numbered W fuel zero c s) R k := by
  simp only [Numbered, numbered, then_bind, then_ite]
  refine then_congr fun it s => ite_iff (for_iff (fun v x s again => ?_) _ fuel _ s) (for_iff (fun v x s again => ?_) _ fuel _ s)
  · simp only [then_bind, then_ite, then_pure]
  · simp only [then_bind, then_pure]

/-- A pass of :436-443; the variables are `value` and `extended`. -/
def segPass (W : XWorld σ O) (v : List O × Bool) (x : O) : JM σ O (List O × Bool) := do
  let p ← W.unpack 3 x
  if ← W.truth (p 2) then return (v.1 ++ [← g W "urllib.parse.unquote(encoding=)" [p 1, W.str (cs "latin-1")]], true)
  else return (v.1 ++ [p 1], v.2)

/-- A pass of the second loop, :420-449, for the item `x` of `rfc2231_params.items()`. -/
def conPass (W : XWorld σ O) (fuel : Nat) (new : List O) (x : O) : JM σ O (List O) := do
  let (name, c) ← W.unpack2 x
  let zero ← hasZero W fuel c
  let l ← numbered W fuel zero c
  let c ← W.prim "sort(key=x[0])" [W.list l]
  let it ← W.op .iter [c]
  let (value, extended) ← forX W it (segPass W) fuel ([], false)
  let value ← g W "quote" [← W.op (.meth "join") [W.str [], W.list value]]
  if extended then
    let p ← W.unpack 3 (← g W "decode_rfc2231" [value])
    let t ← W.text (p 2)
    return new ++ [W.tuple [name, W.tuple [p 0, p 1, W.str (cs "\"" ++ t ++ cs "\"")]]]
  else
    let t ← W.text value
    return new ++ [W.tuple [name, W.str (cs "\"" ++ t ++ cs "\"")]]

/-- For a name and its continuations: they are numbered (`HasZero`, `Numbered`) and sorted by their numbers. The values are gathered in this order, one whose
`encoded` is true through `urllib.parse.unquote(s, encoding='latin-1')`, joined, and quoted. If one was encoded, `charset, language, value = decode_rfc2231(value)`
and `(name, (charset, language, '"%s"' % value))` is added to `new_params`, else `(name, '"%s"' % value)`. -/
def ConPass (W : XWorld σ O) (fuel : Nat) (new : List O) (x : O) (s : σ) (R : Out σ O β) (again : List O → σ → Prop) : Prop :=
  Then (W.unpack2 x s) R fun n s => HasZero W fuel n.2 s R fun zero s => Numbered W fuel zero n.2 s R fun l s =>
  Then (W.prim "sort(key=x[0])" [W.list l] s) R fun c s => Then (W.op .iter [c] s) R fun it s =>
  ForThen W it R (fun v x s again => Then (W.unpack 3 x s) R fun p s => Then (W.truth (p 2) s) R fun encoded s =>
      if encoded then Then (W.call (W.glob "urllib.parse.unquote(encoding=)") [p 1, W.str (cs "latin-1")] s) R fun t s => again (v.1 ++ [t], true) s
      else again (v.1 ++ [p 1], v.2) s)
    (fun v s => Then (W.op (.meth "join") [W.str [], W.list v.1] s) R fun t s => Then (W.call (W.glob "quote") [t] s) R fun value s =>
      if v.2 = true then Then (W.call (W.glob "decode_rfc2231") [value] s) R fun q s => Then (W.unpack 3 q s) R fun p s => Then (W.text (p 2) s) R fun t s =>
        again (new ++ [W.tuple [n.1, W.tuple [p 0, p 1, W.str (cs "\"" ++ t ++ cs "\"")]]]) s
      else Then (W.text value s) R fun t s => again (new ++ [W.tuple [n.1, W.str (cs "\"" ++ t ++ cs "\"")]]) s) fuel ([], false) s
theorem conPass_iff (W : XWorld σ O) (fuel : Nat) (new : List O) (x : O) (s : σ) (R : Out σ O β) (again : List O → σ → Prop) :
    ConPass W fuel new x s R again ↔ Then (conPass W fuel new x s) R again := by
  simp only [ConPass, conPass, then_bind, hasZero_iff, numbered_iff]
  refine then_congr fun n s => then_congr fun zero s => then_congr fun l s => then_congr fun c s => then_congr fun it s =>
    Iff.trans (for_iff (body := segPass W) (fun v x s again => ?_) _ fuel _ s) (then_congr fun v s => ?_)
  · simp only [segPass, then_bind, then_ite, then_pure, g]
  · simp only [then_bind, then_ite, then_pure, g]
end

def decParamsP (fuel : Nat) : Fn Gp.One := fun W params => do
  let first ← W.op .item [params, W.int 0]
  let d ← W.prim "{}" []
  let it ← W.op .iter [← W.op .slice [params, W.int 1, W.none]]
  let new ← forX W it (parPass W d) fuel [first]
  if ← W.truth d then
    let it ← W.op .iter [← W.op (.meth "items") [d]]
    let new ← forX W it (conPass W fuel) fuel new
    return W.list new
  else return W.list new
/-- `new_params` begins as `[params[0]]`; the parameters of `params[1:]` are met in turn (`ParPass`), and then, if `rfc2231_params` is not empty, its items
(`ConPass`). The result is `new_params`. -/
def DecParamsSteps (fuel : Nat) : Steps Gp.One := fun W params s R =>
  Then (W.op .item [params, W.int 0] s) R fun first s => Then (W.prim "{}" [] s) R fun d s => Then (W.op .slice [params, W.int 1, W.none] s) R fun l s =>
  Then (W.op .iter [l] s) R fun it s => ForThen W it R (fun new x s again => ParPass W d new x s R again) (fun new s => Then (W.truth d s) R fun some_ s =>
    if some_ then Then (W.op (.meth "items") [d] s) R fun l s => Then (W.op .iter [l] s) R fun it s =>
      ForThen W it R (fun new x s again => ConPass W fuel new x s R again) (fun new s => R = (.ok (W.list new), s)) fuel new s
    else R = (.ok (W.list new), s)) fuel [first] s
theorem decParams_exact (fuel : Nat) : Exact (DecParamsSteps fuel) (decParamsP fuel) := Fixes.exact fun σ O W a s R => by
  rw [← then_last (decParamsP fuel W a s) R]
  simp only [DecParamsSteps, decParamsP, then_bind, then_ite]
  refine then_congr fun first s => then_congr fun d s => then_congr fun l s => then_congr fun it s =>
    Iff.trans (for_iff (fun v x s again => parPass_iff W d v x s R again) _ fuel _ s) (then_congr fun new s => then_congr fun some_ s =>
      ite_iff (then_congr fun l s => then_congr fun it s => Iff.trans (for_iff (fun v x s again => conPass_iff W fuel v x s R again) _ fuel _ s) (then_congr fun new s => ?_)) ?_)
  · simp only [then_pure]
  · simp only [then_pure]

end PyLean.TextLibs.Em
