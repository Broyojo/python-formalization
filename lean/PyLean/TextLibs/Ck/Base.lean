import PyLean.TextLibs.Gp.Path

/-!
Parts that the bodies of Lib/http/cookies.py share: conditions, `f"{a!r}"`, a `for` loop, and the check of 3.15 for control characters.
-/

namespace PyLean.TextLibs.Ck

open PyLean PyLean.JsonMod PyLean.JsonMod.Any PyLean.TextLibs.Gp
open PyLean.JsonMod.DecObj (JM Exn Out Then raise lift bind_run pure_run raise_run ite_run)

section
variable {σ O α β γ : Type}

/-- `x in c` as a condition: `c.__contains__(x)`, then the truth of what it gives. -/
def inB (W : XWorld σ O) (x c : O) : JM σ O Bool := do W.truth (← W.op .contains [c, x])
/-- `a == b` as a condition. -/
abbrev eqX (W : XWorld σ O) (a b : O) : JM σ O Bool := eqB W.toOWorld a b
/-- `a != b` and `a < b` as conditions. -/
def cmpB (W : XWorld σ O) (op : String) (a b : O) : JM σ O Bool := do W.truth (← W.prim op [a, b])
/-- The text of `f"{a!r}"`: `repr(a)`, then its `format`. -/
def reprF (W : XWorld σ O) (a : O) : JM σ O PStr := do W.format (← W.prim "repr" [a])
/-- The text of `f"{a!s}"`: `str(a)`, then its `format`. -/
def strF (W : XWorld σ O) (a : O) : JM σ O PStr := do W.format (← W.prim "str" [a])
/-- `fmt % (args)` with a `%d`. A format with `%s` and `%r` only, applied to a tuple that is written out, is compiled as an f-string: every
argument is computed and at once converted, before the next one (`strF` and `reprF`; `_PyAST_Preprocess`, Python/ast_preprocess.c). -/
def pct (W : XWorld σ O) (fmt : String) (args : List O) : JM σ O O := W.prim "%" [W.str (cs fmt), W.tuple args]
/-- `raise CookieError("pre %r ... %r" % (args))`. -/
def cookieErr (W : XWorld σ O) : PStr → List O → JM σ O α
  | t, [] => raise (W.exc "CookieError" t)
  | t, a :: l => do
    let r ← reprF W a
    cookieErr W (t ++ cs " " ++ r) l

/-- The outcome `R` is a `CookieError` with the text `t` and, after a space each, the `repr` of the arguments, made in turn; or the first
exception of making one. -/
def ErrIs (W : XWorld σ O) : PStr → List O → σ → Out σ O β → Prop
  | t, [], s, R => R = (.error (W.exc "CookieError" t), s)
  | t, a :: l, s, R => Then (reprF W a s) R fun r s => ErrIs W (t ++ cs " " ++ r) l s R

theorem err_iff (W : XWorld σ O) (R : Out σ O β) (k : α → σ → Prop) : ∀ (args : List O) (t : PStr) (s : σ),
    Then ((cookieErr W t args : JM σ O α) s) R k ↔ ErrIs W t args s R
  | [], t, s => by simp only [cookieErr, ErrIs, then_raise]
  | a :: l, t, s => by simp only [cookieErr, ErrIs, then_bind, err_iff W R k l]

/-! ### `for x in it` without `break` -/

def forX (W : XWorld σ O) (it : O) (body : β → O → JM σ O β) : Nat → β → JM σ O β
  | 0, _ => raise .fuel
  | n + 1, b => do
    match ← W.next it with
    | none => return b
    | some x => forX W it body n (← body b x)

/-- The items of `it` are met in turn, `step b x s again` saying what is done with `x` before the next one, and at the end `k` holds of what
was gathered. `n` bounds the items: an iterator need not end. -/
def ForThen (W : XWorld σ O) (it : O) (R : Out σ O γ) (step : β → O → σ → (β → σ → Prop) → Prop) (k : β → σ → Prop) : Nat → β → σ → Prop
  | 0, _, s => R = (.error .fuel, s)
  | n + 1, b, s => Then (W.next it s) R fun x s => (x = none → k b s) ∧ ∀ y, x = some y → step b y s (ForThen W it R step k n)

theorem for_iff {W : XWorld σ O} {it : O} {R : Out σ O γ} {step : β → O → σ → (β → σ → Prop) → Prop} {body : β → O → JM σ O β}
    (h : ∀ b y s again, step b y s again ↔ Then (body b y s) R again) (k : β → σ → Prop) : ∀ (n : Nat) (b : β) (s : σ),
    ForThen W it R step k n b s ↔ Then (forX W it body n b s) R k
  | 0, b, s => by simp only [ForThen, forX, then_raise]
  | n + 1, b, s => by
    have ih : ForThen W it R step k n = fun b s => Then (forX W it body n b s) R k := by
      funext b s; exact propext (for_iff h k n b s)
    simp only [ForThen, forX, then_bind, ih]
    refine then_congr fun x s => ?_
    cases x with
    | none => simp [then_pure]
    | some y => simp [then_bind, h]

/-! ### `_has_control_character(*val)`, :177-181 -/

/-- What a generator does with a `StopIteration` of its body (PEP 479). -/
def inGen (W : XWorld σ O) (m : JM σ O α) : JM σ O α :=
  tryX m (W.excIs "StopIteration") fun _ => raise (W.exc "RuntimeError" (cs "generator raised StopIteration"))

def ctlGo (W : XWorld σ O) : List O → JM σ O Bool
  | [] => pure false
  | v :: l => do
    let r ← inGen W (do g W "_control_character_re.search" [← g W "str" [v]])
    if ← W.truth r then return true else ctlGo W l

/-- The next step `r` runs in the body of a generator: its `StopIteration` goes out as a `RuntimeError`, another exception as it is. -/
def GenThen (W : XWorld σ O) (r : Out σ O α) (R : Out σ O γ) (k : α → σ → Prop) : Prop :=
  Tries r (W.excIs "StopIteration") R k fun _ s => R = (.error (W.exc "RuntimeError" (cs "generator raised StopIteration")), s)

/-- The values are met in turn, for each `str(v)` is made and searched, both in the body of the generator; at the first in which something is
found it is true, and the others are not looked at; after the last one it is false. -/
def CtlThen (W : XWorld σ O) (R : Out σ O γ) (k : Bool → σ → Prop) : List O → σ → Prop
  | [], s => k false s
  | v :: l, s => GenThen W (W.call (W.glob "str") [v] s) R fun t s => GenThen W (W.call (W.glob "_control_character_re.search") [t] s) R fun r s =>
    Then (W.truth r s) R fun b s => if b then k true s else CtlThen W R k l s

theorem gen_bind (W : XWorld σ O) (m : JM σ O α) (f : α → JM σ O β) (s : σ) (R : Out σ O γ) (k : β → σ → Prop) :
    Then (inGen W (m >>= f) s) R k ↔ GenThen W (m s) R fun a s => GenThen W (f a s) R k := by
  simp only [inGen, GenThen, then_try, then_raise, bind_run]
  rcases m s with ⟨e | a, s⟩
  · simp only [tries_error]
  · simp only [tries_ok]

theorem ctl_iff (W : XWorld σ O) (R : Out σ O γ) (k : Bool → σ → Prop) : ∀ (l : List O) (s : σ), CtlThen W R k l s ↔ Then (ctlGo W l s) R k
  | [], s => by simp only [CtlThen, ctlGo, then_pure]
  | v :: l, s => by simp only [CtlThen, ctlGo, then_bind, gen_bind, then_ite, then_pure, g, ctl_iff W R k l]
end

abbrev Many (O : Type) := List O

def hasCtlP : Fn Many := fun W val => do return W.bool (← ctlGo W val)
def HasCtlSteps : Steps Many := fun W val s R => CtlThen W R (fun b s => R = (.ok (W.bool b), s)) val s

theorem hasCtl_exact : Exact HasCtlSteps hasCtlP := Fixes.exact fun σ O W a s R => by
  rw [← then_last (hasCtlP W a s) R]
  simp only [hasCtlP, HasCtlSteps, then_bind, then_pure, ctl_iff]

/-! ### Quoting, :184-223 -/

/-- `_quote(str)`. -/
def quoteP : Fn Gp.One := fun W str => do
  let plain ← if W.isNone str then pure true else do W.truth (← g W "_is_legal_key" [str])
  if plain then return str
  else
    let t ← W.op (.meth "translate") [str, W.glob "_Translator"]
    let a ← W.op .add [W.str [34], t]
    W.op .add [a, W.str [34]]

/-- `None` is given back without a call, and so is an object for which `_is_legal_key` gives something true; for another one the result is
`'"' + str.translate(_Translator) + '"'`. -/
def QuoteSteps : Steps Gp.One := fun W str s R =>
  let rest (plain : Bool) (s : _) : Prop :=
    if plain then R = (.ok str, s)
    else Then (W.op (.meth "translate") [str, W.glob "_Translator"] s) R fun t s => Then (W.op .add [W.str (cs "\""), t] s) R fun a s =>
      R = W.op .add [a, W.str (cs "\"")] s
  if W.isNone str then rest true s else Then (W.call (W.glob "_is_legal_key") [str] s) R fun r s => Then (W.truth r s) R rest

theorem qq : cs "\"" = [34] := rfl

theorem quote_fixes : Fixes QuoteSteps quoteP := fun σ O W a s R => by
  rw [← then_last (quoteP W a s) R]
  simp only [quoteP, QuoteSteps, then_bind, then_ite, then_pure, g, qq]
  simp only [then_last]

/-- `_unquote_replace(m)`. -/
def unqReplaceP : Fn Gp.One := fun W m => do
  if ← W.truth (← W.op .item [m, W.int 1]) then
    let a ← W.op .item [m, W.int 1]
    let i ← g W "int" [a, W.int 8]
    g W "chr" [i]
  else W.op .item [m, W.int 2]

/-- If `m[1]` is true, `chr(int(m[1], 8))`, with `m[1]` read a second time; else `m[2]`. -/
def UnqReplaceSteps : Steps Gp.One := fun W m s R =>
  Then (W.op .item [m, W.int 1] s) R fun a s => Then (W.truth a s) R fun t s =>
  if t then Then (W.op .item [m, W.int 1] s) R fun a s => Then (W.call (W.glob "int") [a, W.int 8] s) R fun i s => R = W.call (W.glob "chr") [i] s
  else R = W.op .item [m, W.int 2] s

theorem unqReplace_exact : Exact UnqReplaceSteps unqReplaceP := Fixes.exact fun σ O W a s R => by
  rw [← then_last (unqReplaceP W a s) R]
  simp only [unqReplaceP, UnqReplaceSteps, then_bind, then_ite, g]
  simp only [then_last]

/-- `_unquote(str)`. -/
def unquoteP : Fn Gp.One := fun W str => do
  let short ← if W.isNone str then pure true else do cmpB W "<" (← g W "len" [str]) (W.int 2)
  if short then return str
  else
    let bare ← if ← cmpB W "!=" (← W.op .item [str, W.int 0]) (W.str [34]) then pure true
      else cmpB W "!=" (← W.op .item [str, W.int (-1)]) (W.str [34])
    if bare then return str
    else
      let t ← W.op .slice [str, W.int 1, W.int (-1)]
      g W "_unquote_sub" [W.glob "_unquote_replace", t]

/-- `None`, something shorter than 2, and something whose first or whose last item is not `'"'` are given back as they came; the last item is
looked at only if the first one is `'"'`. For anything else the result is `_unquote_sub(_unquote_replace, str[1:-1])`. -/
def UnquoteSteps : Steps Gp.One := fun W str s R =>
  let sub (s : _) : Prop := Then (W.op .slice [str, W.int 1, W.int (-1)] s) R fun t s =>
    R = W.call (W.glob "_unquote_sub") [W.glob "_unquote_replace", t] s
  let same (s : _) : Prop := R = (.ok str, s)
  if W.isNone str then same s else
  Then (W.call (W.glob "len") [str] s) R fun n s => Then (cmpB W "<" n (W.int 2) s) R fun short s =>
  if short then same s else
  Then (W.op .item [str, W.int 0] s) R fun a s => Then (cmpB W "!=" a (W.str (cs "\"")) s) R fun x s =>
  if x then same s else
  Then (W.op .item [str, W.int (-1)] s) R fun a s => Then (cmpB W "!=" a (W.str (cs "\"")) s) R fun x s =>
  if x then same s else sub s

theorem unquote_fixes : Fixes UnquoteSteps unquoteP := fun σ O W a s R => by
  rw [← then_last (unquoteP W a s) R]
  simp only [unquoteP, UnquoteSteps, then_bind, then_ite, then_pure, g, qq, ite_true]
  simp only [then_last]

/-! ### `_getdate`, :238-243 -/

abbrev Three (O : Type) := O × O × O

def getdateP : Fn Three := fun W (future, weekdayname, monthname) => do
  let now ← g W "time.time" []
  let t ← W.op .add [now, future]
  let t ← g W "time.gmtime" [t]
  let u ← W.unpack 9 t
  let wd ← W.op .item [weekdayname, u 6]
  let mo ← W.op .item [monthname, u 1]
  pct W "%s, %02d %3s %4d %02d:%02d:%02d GMT" [wd, u 2, mo, u 0, u 3, u 4, u 5]

/-- `time()`, then `gmtime(now + future)`, which must unpack into 9: year, month, day, hour, minute, second, weekday and two more. The names are
looked up, the weekday first, and the result is the text `weekday, day month year hour:minute:second GMT` of the format. -/
def GetdateSteps : Steps Three := fun W a s R =>
  Then (W.call (W.glob "time.time") [] s) R fun now s => Then (W.op .add [now, a.1] s) R fun t s =>
  Then (W.call (W.glob "time.gmtime") [t] s) R fun t s => Then (W.unpack 9 t s) R fun u s =>
  Then (W.op .item [a.2.1, u 6] s) R fun weekday s => Then (W.op .item [a.2.2, u 1] s) R fun month s =>
  let day := u 2; let year := u 0; let hour := u 3; let minute := u 4; let second := u 5
  R = W.prim "%" [W.str (cs "%s, %02d %3s %4d %02d:%02d:%02d GMT"), W.tuple [weekday, day, month, year, hour, minute, second]] s

theorem getdate_exact : Exact GetdateSteps getdateP := Fixes.exact fun σ O W a s R => by
  rw [← then_last (getdateP W a s) R]
  simp only [getdateP, GetdateSteps, then_bind, g, pct]
  simp only [then_last]

end PyLean.TextLibs.Ck
