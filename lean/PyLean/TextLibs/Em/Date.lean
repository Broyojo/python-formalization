import PyLean.TextLibs.Em.Quo

/-!
The date functions and `quote` of Lib/email/_parseaddr.py, CPython 3.15.2, over arbitrary objects.

`"delitem"`, `"setitem"` and `"setslice"` of `prim` are `del a[b]`, `a[b] = c` and `a[b:c] = d`; `"//"`, `"mod"`, `"*"`, `"-="` and `"neg"` are the operators.
`_daynames`, `_monthnames` and `_timezones` are globals, and so are `int`, `len`, `tuple`, `time.mktime` and `calendar.timegm`.
-/

namespace PyLean.TextLibs.Em

open PyLean PyLean.JsonMod PyLean.JsonMod.Any PyLean.TextLibs.Gp PyLean.TextLibs.Ck
open PyLean.JsonMod.DecObj (JM Exn Out Then raise lift bind_run pure_run raise_run ite_run)

section
variable {σ O β : Type}

/-- `len(a) == n` -/
def lenIs (W : XWorld σ O) (a : O) (n : Int) : JM σ O Bool := do eqX W (← g W "len" [a]) (W.int n)
def LenIs (W : XWorld σ O) (a : O) (n : Int) (s : σ) (R : Out σ O β) (k : Bool → σ → Prop) : Prop :=
  Then (W.call (W.glob "len") [a] s) R fun l s => Then (W.op .eq [l, W.int n] s) R fun r s => Then (W.truth r s) R k
theorem lenIs_iff (W : XWorld σ O) (a : O) (n : Int) (s : σ) (R : Out σ O β) (k : Bool → σ → Prop) : Then (lenIs W a n s) R k ↔ LenIs W a n s R k := by
  simp only [lenIs, LenIs, then_bind, g, eqX, eqB]

/-! ### The five fields, :69-97 -/

/-- `data[0].endswith(',') or data[0].lower() in _daynames` -/
def hasDay (W : XWorld σ O) (data : O) : JM σ O Bool := do
  if ← W.truth (← W.op (.meth "endswith") [← W.op .item [data, W.int 0], W.str (cs ",")]) then return true
  else inB W (← W.op (.meth "lower") [← W.op .item [data, W.int 0]]) (W.glob "_daynames")
def HasDay (W : XWorld σ O) (data : O) (s : σ) (R : Out σ O β) (k : Bool → σ → Prop) : Prop :=
  Then (W.op .item [data, W.int 0] s) R fun x s => Then (W.op (.meth "endswith") [x, W.str (cs ",")] s) R fun r s => Then (W.truth r s) R fun comma s =>
  if comma then k true s else Then (W.op .item [data, W.int 0] s) R fun x s => Then (W.op (.meth "lower") [x] s) R fun x s => Then (inB W x (W.glob "_daynames") s) R k
theorem hasDay_iff (W : XWorld σ O) (data : O) (s : σ) (R : Out σ O β) (k : Bool → σ → Prop) : Then (hasDay W data s) R k ↔ HasDay W data s R k := by
  simp only [hasDay, HasDay, then_bind, then_ite, then_pure]

/-- :74-80 -/
def dropDay (W : XWorld σ O) (data : O) : JM σ O Unit := do
  if ← hasDay W data then
    let _ ← W.prim "delitem" [data, W.int 0]
    return ()
  else
    let i ← W.op (.meth "rfind") [← W.op .item [data, W.int 0], W.str (cs ",")]
    if ← cmpB W ">=" i (W.int 0) then
      let x ← W.op .item [data, W.int 0]
      let j ← W.op .add [i, W.int 1]
      let y ← W.op .slice [x, j, W.none]
      let _ ← W.prim "setitem" [data, W.int 0, y]
      return ()
    else return ()
/-- If `data[0].endswith(',')` or `data[0].lower() in _daynames`, `del data[0]`. Else, with `i = data[0].rfind(',')`, `data[0] = data[0][i+1:]` if `i >= 0`. -/
def DropDay (W : XWorld σ O) (data : O) (s : σ) (R : Out σ O β) (k : σ → Prop) : Prop :=
  HasDay W data s R fun day s => if day then Then (W.prim "delitem" [data, W.int 0] s) R fun _ s => k s
  else Then (W.op .item [data, W.int 0] s) R fun x s => Then (W.op (.meth "rfind") [x, W.str (cs ",")] s) R fun i s => Then (cmpB W ">=" i (W.int 0) s) R fun c s =>
    if c then Then (W.op .item [data, W.int 0] s) R fun x s => Then (W.op .add [i, W.int 1] s) R fun j s => Then (W.op .slice [x, j, W.none] s) R fun y s =>
      Then (W.prim "setitem" [data, W.int 0, y] s) R fun _ s => k s
    else k s
theorem dropDay_iff (W : XWorld σ O) (data : O) (s : σ) (R : Out σ O β) (k : Unit → σ → Prop) : Then (dropDay W data s) R k ↔ DropDay W data s R (k ()) := by
  simp only [dropDay, DropDay, then_bind, then_ite, then_pure, hasDay_iff]

/-- :81-84 -/
def split850 (W : XWorld σ O) (data : O) : JM σ O O := do
  if ← lenIs W data 3 then
    let stuff ← W.op (.meth "split") [← W.op .item [data, W.int 0], W.str (cs "-")]
    if ← lenIs W stuff 3 then
      let r ← W.op .slice [data, W.int 1, W.none]
      W.op .add [stuff, r]
    else return data
  else return data
/-- With three fields the first is split at `'-'`; if this gives three parts, `data` is now these and `data[1:]`. -/
def Split850 (W : XWorld σ O) (data : O) (s : σ) (R : Out σ O β) (k : O → σ → Prop) : Prop :=
  LenIs W data 3 s R fun c s => if c then
    Then (W.op .item [data, W.int 0] s) R fun x s => Then (W.op (.meth "split") [x, W.str (cs "-")] s) R fun stuff s => LenIs W stuff 3 s R fun c s =>
    if c then Then (W.op .slice [data, W.int 1, W.none] s) R fun r s => Then (W.op .add [stuff, r] s) R k else k data s
  else k data s
theorem split850_iff (W : XWorld σ O) (data : O) (s : σ) (R : Out σ O β) (k : O → σ → Prop) : Then (split850 W data s) R k ↔ Split850 W data s R k := by
  simp only [split850, Split850, then_bind, then_ite, then_pure, lenIs_iff]

/-- :85-93 -/
def splitZone (W : XWorld σ O) (data : O) : JM σ O Unit := do
  if ← lenIs W data 4 then
    let t ← W.op .item [data, W.int 3]
    let i ← W.op (.meth "find") [t, W.str (cs "+")]
    let i ← if ← eqX W i (W.int (-1)) then W.op (.meth "find") [t, W.str (cs "-")] else pure i
    if ← cmpB W ">" i (W.int 0) then
      let a ← W.op .slice [t, W.none, i]
      let b ← W.op .slice [t, i, W.none]
      let _ ← W.prim "setslice" [data, W.int 3, W.none, W.list [a, b]]
      return ()
    else
      let _ ← W.op (.meth "append") [data, W.str []]
      return ()
  else return ()
/-- With four fields, and `i` the place of `'+'` in the last one or, if that is -1, of `'-'`: `data[3:] = [s[:i], s[i:]]` if `i > 0`, else `data.append('')`. -/
def SplitZone (W : XWorld σ O) (data : O) (s : σ) (R : Out σ O β) (k : σ → Prop) : Prop :=
  LenIs W data 4 s R fun c s => if c then
    Then (W.op .item [data, W.int 3] s) R fun t s =>
    let rest (i : O) (s : σ) : Prop := Then (cmpB W ">" i (W.int 0) s) R fun c s =>
      if c then Then (W.op .slice [t, W.none, i] s) R fun a s => Then (W.op .slice [t, i, W.none] s) R fun b s =>
        Then (W.prim "setslice" [data, W.int 3, W.none, W.list [a, b]] s) R fun _ s => k s
      else Then (W.op (.meth "append") [data, W.str []] s) R fun _ s => k s
    Then (W.op (.meth "find") [t, W.str (cs "+")] s) R fun i s => Then (eqX W i (W.int (-1)) s) R fun c s =>
    if c then Then (W.op (.meth "find") [t, W.str (cs "-")] s) R rest else rest i s
  else k s
theorem splitZone_iff (W : XWorld σ O) (data : O) (s : σ) (R : Out σ O β) (k : Unit → σ → Prop) : Then (splitZone W data s) R k ↔ SplitZone W data s R (k ()) := by
  simp only [splitZone, SplitZone, then_bind, then_ite, then_pure, lenIs_iff]

/-- `data[-1] == ','` -/
def endsComma (W : XWorld σ O) (x : O) : JM σ O Bool := do eqX W (← W.op .item [x, W.int (-1)]) (W.str (cs ","))
def EndsComma (W : XWorld σ O) (x : O) (s : σ) (R : Out σ O β) (k : Bool → σ → Prop) : Prop :=
  Then (W.op .item [x, W.int (-1)] s) R fun c s => Then (eqX W c (W.str (cs ",")) s) R k
theorem endsComma_iff (W : XWorld σ O) (x : O) (s : σ) (R : Out σ O β) (k : Bool → σ → Prop) : Then (endsComma W x s) R k ↔ EndsComma W x s R k := by
  simp only [endsComma, EndsComma, then_bind]

/-- `x = x[:-1]` if `x[-1] == ','` -/
def cutComma (W : XWorld σ O) (x : O) : JM σ O O := do if ← endsComma W x then W.op .slice [x, W.none, W.int (-1)] else return x
def CutComma (W : XWorld σ O) (x : O) (s : σ) (R : Out σ O β) (k : O → σ → Prop) : Prop :=
  EndsComma W x s R fun c s => if c then Then (W.op .slice [x, W.none, W.int (-1)] s) R k else k x s
theorem cutComma_iff (W : XWorld σ O) (x : O) (s : σ) (R : Out σ O β) (k : O → σ → Prop) : Then (cutComma W x s) R k ↔ CutComma W x s R k := by
  simp only [cutComma, CutComma, then_bind, then_ite, then_pure, endsComma_iff]

/-! ### Day, month, year, :98-120 -/

/-- `dd and mm and yy` -/
def allTrue (W : XWorld σ O) (a b c : O) : JM σ O Bool := do
  if ← W.truth a then
    if ← W.truth b then W.truth c else return false
  else return false

/-- `dd` and the lower case name of the month, :100-104; none if neither field is one. -/
def monthOf (W : XWorld σ O) (dd mm : O) : JM σ O (Option (O × O)) := do
  let mm ← W.op (.meth "lower") [mm]
  if ← inB W mm (W.glob "_monthnames") then return some (dd, mm)
  else
    let m ← W.op (.meth "lower") [dd]
    if ← inB W m (W.glob "_monthnames") then return some (mm, m) else return none
/-- `mm.lower()`; if it is not in `_monthnames` the two change places, with `dd.lower()`, and `k none` holds if this is not in it either. -/
def MonthOf (W : XWorld σ O) (dd mm : O) (s : σ) (R : Out σ O β) (k : Option (O × O) → σ → Prop) : Prop :=
  Then (W.op (.meth "lower") [mm] s) R fun mm s => Then (inB W mm (W.glob "_monthnames") s) R fun c s => if c then k (some (dd, mm)) s
  else Then (W.op (.meth "lower") [dd] s) R fun m s => Then (inB W m (W.glob "_monthnames") s) R fun c s => if c then k (some (mm, m)) s else k none s
theorem monthOf_iff (W : XWorld σ O) (dd mm : O) (s : σ) (R : Out σ O β) (k : Option (O × O) → σ → Prop) : Then (monthOf W dd mm s) R k ↔ MonthOf W dd mm s R k := by
  simp only [monthOf, MonthOf, then_bind, then_ite, then_pure]

/-- The number of a month, :105-107. -/
def monthNo (W : XWorld σ O) (mm : O) : JM σ O O := do
  let i ← W.op (.meth "index") [W.glob "_monthnames", mm]
  let mm ← W.op .add [i, W.int 1]
  if ← cmpB W ">" mm (W.int 12) then W.prim "-=" [mm, W.int 12] else return mm
def MonthNo (W : XWorld σ O) (mm : O) (s : σ) (R : Out σ O β) (k : O → σ → Prop) : Prop :=
  Then (W.op (.meth "index") [W.glob "_monthnames", mm] s) R fun i s => Then (W.op .add [i, W.int 1] s) R fun mm s => Then (cmpB W ">" mm (W.int 12) s) R fun c s =>
  if c then Then (W.prim "-=" [mm, W.int 12] s) R k else k mm s
theorem monthNo_iff (W : XWorld σ O) (mm : O) (s : σ) (R : Out σ O β) (k : O → σ → Prop) : Then (monthNo W mm s) R k ↔ MonthNo W mm s R k := by
  simp only [monthNo, MonthNo, then_bind, then_ite, then_pure]

/-- `yy`, `tm`, `tz`, :110-120; none for an empty year. -/
def yearOf (W : XWorld σ O) (yy tm tz : O) : JM σ O (Option (O × O × O)) := do
  let i ← W.op (.meth "find") [yy, W.str (cs ":")]
  let swap ← cmpB W ">" i (W.int 0)
  let (yy, tm) := if swap then (tm, yy) else (yy, tm)
  let comma ← endsComma W yy
  let yy ← if comma then W.op .slice [yy, W.none, W.int (-1)] else pure yy
  let there ← if comma then W.truth yy else pure true
  if there then
    let dig ← W.truth (← W.op (.meth "isdigit") [← W.op .item [yy, W.int 0]])
    let (yy, tz) := if dig then (yy, tz) else (tz, yy)
    let tm ← cutComma W tm
    return some (yy, tm, tz)
  else return none
/-- `yy` and `tm` change places if `yy.find(':') > 0`. A comma at the end of `yy` is cut off, and `k none` holds if nothing is left. `yy` and `tz` change places
unless `yy[0].isdigit()`. A comma at the end of `tm` is cut off. -/
def YearOf (W : XWorld σ O) (yy tm tz : O) (s : σ) (R : Out σ O β) (k : Option (O × O × O) → σ → Prop) : Prop :=
  let third (yy tm : O) (s : σ) : Prop := Then (W.op .item [yy, W.int 0] s) R fun c s => Then (W.op (.meth "isdigit") [c] s) R fun d s => Then (W.truth d s) R fun d s =>
    CutComma W tm s R fun tm s => if d then k (some (yy, tm, tz)) s else k (some (tz, tm, yy)) s
  let second (yy tm : O) (s : σ) : Prop := EndsComma W yy s R fun c s => if c then
      Then (W.op .slice [yy, W.none, W.int (-1)] s) R fun yy s => Then (W.truth yy s) R fun some_ s => if some_ then third yy tm s else k none s
    else third yy tm s
  Then (W.op (.meth "find") [yy, W.str (cs ":")] s) R fun i s => Then (cmpB W ">" i (W.int 0) s) R fun swap s => if swap then second tm yy s else second yy tm s
theorem yearOf_iff (W : XWorld σ O) (yy tm tz : O) (s : σ) (R : Out σ O β) (k : Option (O × O × O) → σ → Prop) :
    Then (yearOf W yy tm tz s) R k ↔ YearOf W yy tm tz s R k := by
  simp only [yearOf, YearOf, then_bind, endsComma_iff, cutComma_iff]
  refine then_congr fun i s => then_congr fun swap s => ?_
  cases swap <;>
  · simp only [ite_true, ite_false, Bool.false_eq_true, EndsComma]
    refine then_congr fun x s => then_congr fun c s => ?_
    cases c
    · simp only [Bool.false_eq_true, ite_false, then_pure, then_ite, then_bind, cutComma_iff, ite_true]
      refine then_congr fun x s => then_congr fun d s => then_congr fun d s => ?_
      cases d <;> simp only [Bool.false_eq_true, ite_false, ite_true]
    · simp only [ite_true, then_bind, then_ite, cutComma_iff, then_pure]
      refine then_congr fun x s => then_congr fun some_ s => ite_iff ?_ Iff.rfl
      refine then_congr fun x s => then_congr fun d s => then_congr fun d s => ?_
      cases d <;> simp only [Bool.false_eq_true, ite_false, ite_true]

/-! ### The time, :121-138 -/

def two (W : XWorld σ O) (o tss : O) : JM σ O (Option (O × O × O)) := do
  let v ← W.unpack 2 o
  return some (v 0, v 1, tss)
def three (W : XWorld σ O) (o : O) : JM σ O (Option (O × O × O)) := do
  let v ← W.unpack 3 o
  return some (v 0, v 1, v 2)
/-- `len(tm) == 1 and '.' in tm[0]` -/
def oneDot (W : XWorld σ O) (tm : O) : JM σ O Bool := do
  if ← lenIs W tm 1 then inB W (W.str (cs ".")) (← W.op .item [tm, W.int 0]) else return false
/-- `thh`, `tmm`, `tss`; none if `tm` has another form. -/
def timeOf (W : XWorld σ O) (tm : O) : JM σ O (Option (O × O × O)) := do
  let tm ← W.op (.meth "split") [tm, W.str (cs ":")]
  if ← lenIs W tm 2 then two W tm (W.str (cs "0"))
  else if ← lenIs W tm 3 then three W tm
  else if ← oneDot W tm then
    let tm ← W.op (.meth "split") [← W.op .item [tm, W.int 0], W.str (cs ".")]
    if ← lenIs W tm 2 then two W tm (W.int 0)
    else if ← lenIs W tm 3 then three W tm
    else return none
  else return none
/-- `tm.split(':')`: two parts and `'0'` for the seconds, or three; one part with a `'.'` in it is split at the dots: two parts and 0, or three. `k none` for
any other number. -/
def TimeOf (W : XWorld σ O) (tm : O) (s : σ) (R : Out σ O β) (k : Option (O × O × O) → σ → Prop) : Prop :=
  let parts (tm tss : O) (s : σ) (other : σ → Prop) : Prop :=
    LenIs W tm 2 s R fun c s => if c then Then (W.unpack 2 tm s) R fun v s => k (some (v 0, v 1, tss)) s
    else LenIs W tm 3 s R fun c s => if c then Then (W.unpack 3 tm s) R fun v s => k (some (v 0, v 1, v 2)) s else other s
  Then (W.op (.meth "split") [tm, W.str (cs ":")] s) R fun tm s => parts tm (W.str (cs "0")) s fun s =>
  LenIs W tm 1 s R fun c s => if c then
    Then (W.op .item [tm, W.int 0] s) R fun x s => Then (inB W (W.str (cs ".")) x s) R fun c s => if c then
      Then (W.op .item [tm, W.int 0] s) R fun x s => Then (W.op (.meth "split") [x, W.str (cs ".")] s) R fun tm s => parts tm (W.int 0) s (k none)
    else k none s
  else k none s
theorem timeOf_iff (W : XWorld σ O) (tm : O) (s : σ) (R : Out σ O β) (k : Option (O × O × O) → σ → Prop) : Then (timeOf W tm s) R k ↔ TimeOf W tm s R k := by
  simp only [timeOf, TimeOf, oneDot, two, three, then_bind, then_ite, then_pure, lenIs_iff, Bool.false_eq_true, ite_false]

/-! ### The numbers, :139-178 -/

/-- `yy`, `dd`, `thh`, `tmm`, `tss` as numbers; none after a ValueError. -/
def intsOf (W : XWorld σ O) (yy dd thh tmm tss : O) : JM σ O (Option (O × O × O × O × O)) :=
  tryX (do
    let yy ← g W "int" [yy]
    let dd ← g W "int" [dd]
    let thh ← g W "int" [thh]
    let tmm ← g W "int" [tmm]
    let tss ← g W "int" [tss]
    return some (yy, dd, thh, tmm, tss)) (W.excIs "ValueError") fun _ => pure none

/-- `int(x)` in the `try`: a ValueError leads to `k none`, every other exception goes out. -/
def IntThen (W : XWorld σ O) (x : O) (s : σ) (R : Out σ O β) (none_ : σ → Prop) (k : O → σ → Prop) : Prop :=
  Tries (W.call (W.glob "int") [x] s) (W.excIs "ValueError") R k fun _ s => none_ s
def IntsOf (W : XWorld σ O) (yy dd thh tmm tss : O) (s : σ) (R : Out σ O β) (k : Option (O × O × O × O × O) → σ → Prop) : Prop :=
  IntThen W yy s R (k none) fun yy s => IntThen W dd s R (k none) fun dd s => IntThen W thh s R (k none) fun thh s =>
  IntThen W tmm s R (k none) fun tmm s => IntThen W tss s R (k none) fun tss s => k (some (yy, dd, thh, tmm, tss)) s
theorem try_bind {α γ : Type} (m : JM σ O α) (f : α → JM σ O γ) (p : Exn O → Bool) (h : Exn O → JM σ O γ) (s : σ) (R : Out σ O β) (k : γ → σ → Prop) :
    Then (tryX (m >>= f) p h s) R k ↔ Tries (m s) p R (fun a s => Then (tryX (f a) p h s) R k) fun e s => Then (h e s) R k := by
  simp only [then_try, bind_run]
  rcases m s with ⟨e | a, s⟩
  · simp only [tries_error]
  · simp only [tries_ok, then_try]
theorem try_pure {γ : Type} (a : γ) (p : Exn O → Bool) (h : Exn O → JM σ O γ) (s : σ) (R : Out σ O β) (k : γ → σ → Prop) :
    Then (tryX (pure a) p h s) R k ↔ k a s := by rw [then_try, pure_run, tries_ok]
theorem intsOf_iff (W : XWorld σ O) (yy dd thh tmm tss : O) (s : σ) (R : Out σ O β) (k : Option (O × O × O × O × O) → σ → Prop) :
    Then (intsOf W yy dd thh tmm tss s) R k ↔ IntsOf W yy dd thh tmm tss s R k := by
  simp only [intsOf, IntsOf, IntThen, try_bind, try_pure, then_pure, g]

/-- :153-159 -/
def century (W : XWorld σ O) (yy : O) : JM σ O O := do
  if ← cmpB W "<" yy (W.int 100) then
    if ← cmpB W ">" yy (W.int 68) then W.prim "+=" [yy, W.int 1900] else W.prim "+=" [yy, W.int 2000]
  else return yy
/-- 1900 is added to a year from 69 to 99, 2000 to one below. -/
def Century (W : XWorld σ O) (yy : O) (s : σ) (R : Out σ O β) (k : O → σ → Prop) : Prop :=
  Then (cmpB W "<" yy (W.int 100) s) R fun c s => if c then
    Then (cmpB W ">" yy (W.int 68) s) R fun c s => if c then Then (W.prim "+=" [yy, W.int 1900] s) R k else Then (W.prim "+=" [yy, W.int 2000] s) R k
  else k yy s
theorem century_iff (W : XWorld σ O) (yy : O) (s : σ) (R : Out σ O β) (k : O → σ → Prop) : Then (century W yy s) R k ↔ Century W yy s R k := by
  simp only [century, Century, then_bind, then_ite, then_pure]

/-- `tzoffset == 0 and tz.startswith('-')` -/
def minusZero (W : XWorld σ O) (off tz : O) : JM σ O Bool := do
  if ← eqX W off (W.int 0) then W.truth (← W.op (.meth "startswith") [tz, W.str (cs "-")]) else return false

/-- `tzoffset`, :160-170. -/
def zoneOf (W : XWorld σ O) (tz : O) : JM σ O O := do
  let tz ← W.op (.meth "upper") [tz]
  if ← inB W tz (W.glob "_timezones") then W.op .item [W.glob "_timezones", tz]
  else
    let off ← tryX (g W "int" [tz]) (W.excIs "ValueError") fun _ => pure W.none
    if ← minusZero W off tz then return W.none else return off
/-- With `tz = tz.upper()`: `_timezones[tz]` if `tz in _timezones`. Else `int(tz)`, or None after a ValueError; and None if this `== 0` and `tz.startswith('-')`. -/
def ZoneOf (W : XWorld σ O) (tz : O) (s : σ) (R : Out σ O β) (k : O → σ → Prop) : Prop :=
  Then (W.op (.meth "upper") [tz] s) R fun tz s => Then (inB W tz (W.glob "_timezones") s) R fun c s =>
  if c then Then (W.op .item [W.glob "_timezones", tz] s) R k
  else
    let rest (off : O) (s : σ) : Prop := Then (eqX W off (W.int 0) s) R fun zero s =>
      if zero then Then (W.op (.meth "startswith") [tz, W.str (cs "-")] s) R fun r s => Then (W.truth r s) R fun c s => if c then k W.none s else k off s
      else k off s
    Tries (W.call (W.glob "int") [tz] s) (W.excIs "ValueError") R rest fun _ s => rest W.none s
theorem zoneOf_iff (W : XWorld σ O) (tz : O) (s : σ) (R : Out σ O β) (k : O → σ → Prop) : Then (zoneOf W tz s) R k ↔ ZoneOf W tz s R k := by
  simp only [zoneOf, ZoneOf, minusZero, then_bind, then_ite, then_pure, then_try, g, Bool.false_eq_true, ite_false]

/-- :172-178 -/
def seconds (W : XWorld σ O) (off : O) : JM σ O O := do
  if ← W.truth off then
    let less ← cmpB W "<" off (W.int 0)
    let off ← if less then W.prim "neg" [off] else pure off
    let a ← W.prim "//" [off, W.int 100]
    let a ← W.prim "*" [a, W.int 3600]
    let b ← W.prim "mod" [off, W.int 100]
    let b ← W.prim "*" [b, W.int 60]
    let c ← W.op .add [a, b]
    W.prim "*" [W.int (if less then -1 else 1), c]
  else return off
/-- An offset that is true becomes `tzsign * ((tzoffset//100)*3600 + (tzoffset % 100)*60)`, with `tzsign` -1 and `-tzoffset` for one that is `< 0`, and else 1. -/
def Seconds (W : XWorld σ O) (off : O) (s : σ) (R : Out σ O β) (k : O → σ → Prop) : Prop :=
  let rest (sign : Int) (off : O) (s : σ) : Prop :=
    Then (W.prim "//" [off, W.int 100] s) R fun a s => Then (W.prim "*" [a, W.int 3600] s) R fun a s => Then (W.prim "mod" [off, W.int 100] s) R fun b s =>
    Then (W.prim "*" [b, W.int 60] s) R fun b s => Then (W.op .add [a, b] s) R fun c s => Then (W.prim "*" [W.int sign, c] s) R k
  Then (W.truth off s) R fun some_ s => if some_ then
    Then (cmpB W "<" off (W.int 0) s) R fun less s => if less then Then (W.prim "neg" [off] s) R (rest (-1)) else rest 1 off s
  else k off s
theorem seconds_iff (W : XWorld σ O) (off : O) (s : σ) (R : Out σ O β) (k : O → σ → Prop) : Then (seconds W off s) R k ↔ Seconds W off s R k := by
  simp only [seconds, Seconds, then_bind, then_ite, then_pure]
  refine then_congr fun some_ s => ite_iff (then_congr fun less s => ?_) Iff.rfl
  cases less <;> simp only [Bool.false_eq_true, ite_false, ite_true]
end

/-! ### `_parsedate_tz`, :57-180 -/

section
variable {σ O : Type}
/-- After the fields are cut, :98-180. -/
def dateBody (W : XWorld σ O) (dd mm yy tm tz : O) : JM σ O O := do
  if ← allTrue W dd mm yy then
    match ← monthOf W dd mm with
    | none => return W.none
    | some (dd, mm) =>
      let mm ← monthNo W mm
      let dd ← cutComma W dd
      match ← yearOf W yy tm tz with
      | none => return W.none
      | some (yy, tm, tz) => match ← timeOf W tm with
        | none => return W.none
        | some (thh, tmm, tss) => match ← intsOf W yy dd thh tmm tss with
          | none => return W.none
          | some (yy, dd, thh, tmm, tss) =>
            let yy ← century W yy
            let off ← zoneOf W tz
            let off ← seconds W off
            return W.list [yy, mm, dd, thh, tmm, tss, W.int 0, W.int 1, W.int (-1), off]
  else return W.none

/-- None unless `dd`, `mm` and `yy` are true, tested in this order. Then in turn the name of the month (`MonthOf`) and its number (`MonthNo`), a comma cut off
`dd`, the year (`YearOf`), the time (`TimeOf`), the numbers (`IntsOf`), the century, the zone (`ZoneOf`) and its seconds; None where one of them has nothing.
The result is `[yy, mm, dd, thh, tmm, tss, 0, 1, -1, tzoffset]`. -/
def DateThen (W : XWorld σ O) (dd mm yy tm tz : O) (s : σ) (R : Out σ O O) : Prop :=
  let no (s : σ) : Prop := R = (.ok W.none, s)
  let main (s : σ) : Prop := MonthOf W dd mm s R fun r s => match r with
    | none => no s
    | some (dd, mm) => MonthNo W mm s R fun mm s => CutComma W dd s R fun dd s => YearOf W yy tm tz s R fun r s => match r with
      | none => no s
      | some (yy, tm, tz) => TimeOf W tm s R fun r s => match r with
        | none => no s
        | some (thh, tmm, tss) => IntsOf W yy dd thh tmm tss s R fun r s => match r with
          | none => no s
          | some (yy, dd, thh, tmm, tss) => Century W yy s R fun yy s => ZoneOf W tz s R fun off s => Seconds W off s R fun off s =>
            R = (.ok (W.list [yy, mm, dd, thh, tmm, tss, W.int 0, W.int 1, W.int (-1), off]), s)
  Then (W.truth dd s) R fun c s => if c then Then (W.truth mm s) R fun c s => if c then Then (W.truth yy s) R fun c s => if c then main s else no s
  else no s else no s

theorem opt_then {α : Type} (x : Option α) (b : JM σ O O) (f : α → JM σ O O) (s : σ) (R : Out σ O O) (k : O → σ → Prop) :
    Then ((match x with | none => b | some a => f a : JM σ O O) s) R k ↔ match x with | none => Then (b s) R k | some a => Then (f a s) R k := by cases x <;> rfl

theorem date_iff (W : XWorld σ O) (dd mm yy tm tz : O) (s : σ) (R : Out σ O O) :
    Then (dateBody W dd mm yy tm tz s) R (fun a s => R = (.ok a, s)) ↔ DateThen W dd mm yy tm tz s R := by
  simp only [dateBody, DateThen, allTrue, then_bind, then_ite, then_pure, monthOf_iff, Bool.false_eq_true, ite_false]
  refine then_congr fun c s => ite_iff (then_congr fun c s => ite_iff (then_congr fun c s => ite_iff ?_ Iff.rfl) Iff.rfl) Iff.rfl
  rw [← monthOf_iff, ← monthOf_iff]
  refine then_congr fun r s => ?_
  rcases r with _ | ⟨dd, mm⟩
  · exact then_pure _ _ _ _
  simp only [then_bind]
  rw [← monthNo_iff]
  refine then_congr fun mm s => ?_
  rw [← cutComma_iff]
  refine then_congr fun dd s => ?_
  rw [← yearOf_iff]
  refine then_congr fun r s => ?_
  rcases r with _ | ⟨yy, tm, tz⟩
  · exact then_pure _ _ _ _
  simp only [then_bind]
  rw [← timeOf_iff]
  refine then_congr fun r s => ?_
  rcases r with _ | ⟨thh, tmm, tss⟩
  · exact then_pure _ _ _ _
  simp only [then_bind]
  rw [← intsOf_iff]
  refine then_congr fun r s => ?_
  rcases r with _ | ⟨yy, dd, thh, tmm, tss⟩
  · exact then_pure _ _ _ _
  simp only [then_bind, century_iff, zoneOf_iff, seconds_iff, then_pure]
end

def parsedateTzP : Fn Gp.One := fun W data => do
  if ← W.truth data then
    let data ← W.op (.meth "split") [data]
    if ← W.truth data then
      dropDay W data
      let data ← split850 W data
      splitZone W data
      if ← cmpB W "<" (← g W "len" [data]) (W.int 5) then return W.none
      else
        let data ← W.op .slice [data, W.none, W.int 5]
        let v ← W.unpack 5 data
        dateBody W (v 0) (v 1) (v 2) (v 3) (v 4)
    else return W.none
  else return W.none

/-- None for something false, and for `data.split()` that is false. Then the name of the day goes (`DropDay`), a first field of three is split at `'-'`
(`Split850`), and a zone at the end of a fourth field is cut off it (`SplitZone`). None if `len(data) < 5`. Else `dd, mm, yy, tm, tz = data[:5]`, and `DateThen`. -/
def ParsedateTzSteps : Steps Gp.One := fun W a s R =>
  Then (W.truth a s) R fun some_ s => if some_ then Then (W.op (.meth "split") [a] s) R fun data s => Then (W.truth data s) R fun some_ s => if some_ then
    DropDay W data s R fun s => Split850 W data s R fun data s => SplitZone W data s R fun s =>
    Then (W.call (W.glob "len") [data] s) R fun n s => Then (cmpB W "<" n (W.int 5) s) R fun few s => if few then R = (.ok W.none, s)
    else Then (W.op .slice [data, W.none, W.int 5] s) R fun data s => Then (W.unpack 5 data s) R fun v s => DateThen W (v 0) (v 1) (v 2) (v 3) (v 4) s R
  else R = (.ok W.none, s) else R = (.ok W.none, s)

theorem parsedateTz_exact : Exact ParsedateTzSteps parsedateTzP := Fixes.exact fun σ O W a s R => by
  rw [← then_last (parsedateTzP W a s) R]
  simp only [parsedateTzP, ParsedateTzSteps, then_bind, then_ite, then_pure, dropDay_iff, split850_iff, splitZone_iff, date_iff, g]

/-! ### `parsedate_tz`, `parsedate`, `mktime_tz`, `quote`, :45-55, :183-212 -/

def parsedateTz1P : Fn Gp.One := fun W data => do
  let res ← g W "_parsedate_tz" [data]
  if ← W.truth res then
    let z ← W.op .item [res, W.int 9]
    if W.isNone z then
      let _ ← W.prim "setitem" [res, W.int 9, W.int 0]
      g W "tuple" [res]
    else g W "tuple" [res]
  else return W.none
/-- `res = _parsedate_tz(data)`; None if it is false; `res[9] = 0` if `res[9]` is None; `tuple(res)`. -/
def ParsedateTz1Steps : Steps Gp.One := fun W a s R =>
  Then (W.call (W.glob "_parsedate_tz") [a] s) R fun res s => Then (W.truth res s) R fun some_ s =>
  if some_ then Then (W.op .item [res, W.int 9] s) R fun z s =>
    if W.isNone z then Then (W.prim "setitem" [res, W.int 9, W.int 0] s) R fun _ s => R = W.call (W.glob "tuple") [res] s
    else R = W.call (W.glob "tuple") [res] s
  else R = (.ok W.none, s)
theorem parsedateTz1_exact : Exact ParsedateTz1Steps parsedateTz1P := Fixes.exact fun σ O W a s R => by
  rw [← then_last (parsedateTz1P W a s) R]
  simp only [parsedateTz1P, ParsedateTz1Steps, then_bind, then_ite, then_pure, g]
  simp only [then_last]

def parsedateP : Fn Gp.One := fun W data => do
  let t ← g W "parsedate_tz" [data]
  if ← W.isinst t "tuple" then W.op .slice [t, W.none, W.int 9] else return t
/-- `t = parsedate_tz(data)`; `t[:9]` for a tuple, else `t`. -/
def ParsedateSteps : Steps Gp.One := fun W a s R =>
  Then (W.call (W.glob "parsedate_tz") [a] s) R fun t s => Then (W.isinst t "tuple" s) R fun c s => if c then R = W.op .slice [t, W.none, W.int 9] s else R = (.ok t, s)
theorem parsedate_exact : Exact ParsedateSteps parsedateP := Fixes.exact fun σ O W a s R => by
  rw [← then_last (parsedateP W a s) R]
  simp only [parsedateP, ParsedateSteps, then_bind, then_ite, then_pure, g]
  simp only [then_last]

def mktimeTzP : Fn Gp.One := fun W data => do
  let z ← W.op .item [data, W.int 9]
  if W.isNone z then
    let a ← W.op .slice [data, W.none, W.int 8]
    let a ← W.op .add [a, W.tuple [W.int (-1)]]
    g W "time.mktime" [a]
  else
    let t ← g W "calendar.timegm" [data]
    let z ← W.op .item [data, W.int 9]
    W.op .sub [t, z]
/-- If `data[9]` is None, `time.mktime(data[:8] + (-1,))`; else `calendar.timegm(data) - data[9]`, with `data[9]` read again after the call. -/
def MktimeTzSteps : Steps Gp.One := fun W a s R =>
  Then (W.op .item [a, W.int 9] s) R fun z s =>
  if W.isNone z then Then (W.op .slice [a, W.none, W.int 8] s) R fun b s => Then (W.op .add [b, W.tuple [W.int (-1)]] s) R fun b s => R = W.call (W.glob "time.mktime") [b] s
  else Then (W.call (W.glob "calendar.timegm") [a] s) R fun t s => Then (W.op .item [a, W.int 9] s) R fun z s => R = W.op .sub [t, z] s
theorem mktimeTz_exact : Exact MktimeTzSteps mktimeTzP := Fixes.exact fun σ O W a s R => by
  rw [← then_last (mktimeTzP W a s) R]
  simp only [mktimeTzP, MktimeTzSteps, then_bind, then_ite, g]
  simp only [then_last]

def quoteStrP : Fn Gp.One := fun W str => do
  let t ← W.op (.meth "replace") [str, W.str (cs "\\"), W.str (cs "\\\\")]
  W.op (.meth "replace") [t, W.str (cs "\""), W.str (cs "\\\"")]
/-- `str.replace('\\', '\\\\').replace('"', '\\"')` -/
def QuoteStrSteps : Steps Gp.One := fun W a s R =>
  Then (W.op (.meth "replace") [a, W.str (cs "\\"), W.str (cs "\\\\")] s) R fun t s => R = W.op (.meth "replace") [t, W.str (cs "\""), W.str (cs "\\\"")] s
theorem quoteStr_exact : Exact QuoteStrSteps quoteStrP := Fixes.exact fun σ O W a s R => by
  rw [← then_last (quoteStrP W a s) R]
  simp only [quoteStrP, QuoteStrSteps, then_bind]
  simp only [then_last]

end PyLean.TextLibs.Em
