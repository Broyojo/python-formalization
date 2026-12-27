import PyLean.TextLibs.Em.Addr

/-! `AddrlistClass`, second part: `getdomain`, `getaddrspec`, `getrouteaddr`, `getaddress`, `getaddrlist`, over arbitrary objects. -/

namespace PyLean.TextLibs.Em

open PyLean PyLean.JsonMod PyLean.JsonMod.Any PyLean.TextLibs.Gp PyLean.TextLibs.Ck
open PyLean.JsonMod.DecObj (JM Exn Out Then raise lift bind_run pure_run raise_run ite_run)

/-! ### `getdomain`, :403-424 -/

section
variable {σ O β : Type}
/-- A pass; the loop ends with `some sdlist`, or with `none` for `return ''`. -/
def domainPass (W : XWorld σ O) (self : O) (l : List O) : JM σ O (List O ⊕ Option (List O)) := do
  if ← posCmp W "<" self then
    if ← curInAttr W self "LWS" then
      adv W self
      return .inl l
    else if ← isCh W self "(" then
      comment W self
      return .inl l
    else if ← isCh W self "[" then
      let t ← self1 W self "getdomainliteral"
      return .inl (l ++ [t])
    else if ← isCh W self "." then
      adv W self
      return .inl (l ++ [W.str (cs ".")])
    else if ← isCh W self "@" then return .inr none
    else if ← curInAttr W self "atomends" then return .inr (some l)
    else
      let t ← self1 W self "getatom"
      return .inl (l ++ [t])
  else return .inr (some l)

/-- A pass, by the character: one in `self.LWS` is passed; `(` begins a comment, which is added to the comments; `[` a domain literal and any
character that is none of these a word, which are gathered, as is a `.`; at `@` the function gives `''` (`none`); at another one in `self.atomends`, and
at the end of the field, the loop ends. -/
def DomainPass (W : XWorld σ O) (self : O) (R : Out σ O β) (l : List O) (s : σ) (again : List O → σ → Prop) (done : Option (List O) → σ → Prop) : Prop :=
  PosCmp W "<" self s R fun more s => if more then
    CurInAttr W self "LWS" s R fun c s => if c then Adv W self s R (again l)
    else IsCh W self "(" s R fun c s => if c then Comment W self s R (again l)
    else IsCh W self "[" s R fun c s => if c then Then (W.op (.meth "getdomainliteral") [self] s) R fun t s => again (l ++ [t]) s
    else IsCh W self "." s R fun c s => if c then Adv W self s R (again (l ++ [W.str (cs ".")]))
    else IsCh W self "@" s R fun c s => if c then done none s
    else CurInAttr W self "atomends" s R fun c s => if c then done (some l) s
    else Then (W.op (.meth "getatom") [self] s) R fun t s => again (l ++ [t]) s
  else done (some l) s
theorem domainPass_iff (W : XWorld σ O) (self : O) (R : Out σ O β) (l : List O) (s : σ) (again : List O → σ → Prop) (done : Option (List O) → σ → Prop) :
    DomainPass W self R l s again done ↔ Then (domainPass W self l s) R (onward again done) := by
  simp only [domainPass, DomainPass, then_bind, then_ite, then_pure, onward_inl, onward_inr, posCmp_iff, curInAttr_iff, isCh_iff, adv_iff, comment_iff]
end

def getdomainP (fuel : Nat) : Fn Gp.One := fun W self => do
  match ← whileX (domainPass W self) fuel [] with
  | none => return W.str []
  | some l => joinE W l
/-- Passes (`DomainPass`); the result is `''` if one ends with `none`, else `''.join` of what they gathered. -/
def GetdomainSteps (fuel : Nat) : Steps Gp.One := fun W self s R =>
  LoopThen (DomainPass W self R) R
    (fun r s => match r with | none => R = (.ok (W.str []), s) | some l => R = W.op (.meth "join") [W.str [], W.list l] s) fuel [] s

theorem getdomain_exact (fuel : Nat) : Exact (GetdomainSteps fuel) (getdomainP fuel) := Fixes.exact fun σ O W self s R => by
  rw [← then_last (getdomainP fuel W self s) R]
  simp only [getdomainP, GetdomainSteps, then_bind]
  refine Iff.trans (loop_iff (fun v => v) (pass := domainPass W self) (fun v s again => domainPass_iff W self R v s again _) fuel [] s) (then_congr fun r s => ?_)
  cases r with
  | none => simp only [then_pure]
  | some l => simp only [then_last]

/-! ### `getaddrspec`, :365-401 -/

section
variable {σ O β : Type}
/-- `if aslist and not aslist[-1].strip(): aslist.pop()` -/
def dropBlank (W : XWorld σ O) (l : List O) : JM σ O (List O) :=
  match l.getLast? with
  | none => pure l
  | some x => do if ← W.truth (← W.op (.meth "strip") [x]) then return l else return l.dropLast
/-- `k` holds of the list without its last item `x`, if there is one and `x.strip()` is false, else of the list. -/
def DropBlank (W : XWorld σ O) (l : List O) (s : σ) (R : Out σ O β) (k : List O → σ → Prop) : Prop :=
  match l.getLast? with
  | none => k l s
  | some x => Then (W.op (.meth "strip") [x] s) R fun t s => Then (W.truth t s) R fun some_ s => if some_ then k l s else k l.dropLast s
theorem dropBlank_iff (W : XWorld σ O) (l : List O) (s : σ) (R : Out σ O β) (k : List O → σ → Prop) : Then (dropBlank W l s) R k ↔ DropBlank W l s R k := by
  unfold dropBlank DropBlank
  cases l.getLast? with
  | none => exact then_pure _ _ _ _
  | some x => simp only [then_bind, then_ite, then_pure]

/-- `ws = self.gotonext()`, which is gathered if it is true and `preserve_ws`. -/
def specWs (W : XWorld σ O) (self : O) (preserve_ws : Bool) (l : List O) : JM σ O (List O) := do
  let ws ← self1 W self "gotonext"
  if preserve_ws then do if ← W.truth ws then return l ++ [ws] else return l
  else return l
def SpecWs (W : XWorld σ O) (self : O) (preserve_ws : Bool) (l : List O) (s : σ) (R : Out σ O β) (k : List O → σ → Prop) : Prop :=
  Then (W.op (.meth "gotonext") [self] s) R fun ws s =>
  if preserve_ws then Then (W.truth ws s) R fun some_ s => if some_ then k (l ++ [ws]) s else k l s else k l s
theorem specWs_iff (W : XWorld σ O) (self : O) (p : Bool) (l : List O) (s : σ) (R : Out σ O β) (k : List O → σ → Prop) :
    Then (specWs W self p l s) R k ↔ SpecWs W self p l s R k := by
  simp only [specWs, SpecWs, then_bind, then_ite, then_pure]

def specPass (W : XWorld σ O) (self : O) (l : List O) : JM σ O (List O ⊕ List O) := do
  if ← posCmp W "<" self then
    if ← isCh W self "." then
      let l ← dropBlank W l
      adv W self
      let l ← specWs W self false (l ++ [W.str (cs ".")])
      return .inl l
    else if ← isCh W self "\"" then
      let q ← self1 W self "getquote"
      let q ← g W "quote" [q]
      let t ← W.prim "%" [W.str (cs "\"%s\""), q]
      let l ← specWs W self true (l ++ [t])
      return .inl l
    else if ← curInAttr W self "atomends" then
      let l ← dropBlank W l
      return .inr l
    else
      let a ← self1 W self "getatom"
      let l ← specWs W self true (l ++ [a])
      return .inl l
  else return .inr l

/-- A pass, by the character. A `.`: a blank last item is taken off, `'.'` is gathered and passed, and the white space after it is dropped. A quote begins
a quoted string `q`, and `'"%s"' % quote(q)` is gathered. One in `self.atomends` ends the loop, after a blank last item is taken off. Any other one
begins an atom, which is gathered. The white space after a quoted string or an atom, with the comments in it passed over, is gathered if it is true. -/
def SpecPass (W : XWorld σ O) (self : O) (R : Out σ O β) (l : List O) (s : σ) (again done : List O → σ → Prop) : Prop :=
  PosCmp W "<" self s R fun more s => if more then
    IsCh W self "." s R fun c s => if c then DropBlank W l s R fun l s => Adv W self s R fun s => SpecWs W self false (l ++ [W.str (cs ".")]) s R again
    else IsCh W self "\"" s R fun c s => if c then
      Then (W.op (.meth "getquote") [self] s) R fun q s => Then (W.call (W.glob "quote") [q] s) R fun q s =>
      Then (W.prim "%" [W.str (cs "\"%s\""), q] s) R fun t s => SpecWs W self true (l ++ [t]) s R again
    else CurInAttr W self "atomends" s R fun c s => if c then DropBlank W l s R done
    else Then (W.op (.meth "getatom") [self] s) R fun a s => SpecWs W self true (l ++ [a]) s R again
  else done l s
theorem specPass_iff (W : XWorld σ O) (self : O) (R : Out σ O β) (l : List O) (s : σ) (again done : List O → σ → Prop) :
    SpecPass W self R l s again done ↔ Then (specPass W self l s) R (onward again done) := by
  simp only [specPass, SpecPass, then_bind, then_ite, then_pure, onward_inl, onward_inr, posCmp_iff, curInAttr_iff, isCh_iff, adv_iff, dropBlank_iff, specWs_iff, g]
end

def getaddrspecP (fuel : Nat) : Fn Gp.One := fun W self => do
  let _ ← self1 W self "gotonext"
  let l ← whileX (specPass W self) fuel []
  let out ← if ← posCmp W ">=" self then pure true else do cmpB W "!=" (← cur W self) (W.str (cs "@"))
  if out then joinE W l
  else
    adv W self
    let _ ← self1 W self "gotonext"
    let domain ← self1 W self "getdomain"
    if ← W.truth domain then
      let t ← joinE W (l ++ [W.str (cs "@")])
      W.op .add [t, domain]
    else return W.str []

/-- `self.gotonext()`, then passes (`SpecPass`). At the end of the field and at a character that is not `@` the result is `''.join` of what they
gathered. Else the `@` is passed, then `self.gotonext()` and `domain = self.getdomain()`; the result is `''` if `domain` is false, else `''.join` of what was
gathered and `'@'`, and then `+ domain`. -/
def GetaddrspecSteps (fuel : Nat) : Steps Gp.One := fun W self s R =>
  Then (W.op (.meth "gotonext") [self] s) R fun _ s =>
  LoopThen (SpecPass W self R) R (fun l s =>
    let alone (s : _) : Prop := R = W.op (.meth "join") [W.str [], W.list l] s
    PosCmp W ">=" self s R fun over s => if over then alone s else
    Cur W self s R fun x s => Then (cmpB W "!=" x (W.str (cs "@")) s) R fun other s => if other then alone s else
    Adv W self s R fun s => Then (W.op (.meth "gotonext") [self] s) R fun _ s => Then (W.op (.meth "getdomain") [self] s) R fun domain s =>
    Then (W.truth domain s) R fun some_ s =>
    if some_ then Then (W.op (.meth "join") [W.str [], W.list (l ++ [W.str (cs "@")])] s) R fun t s => R = W.op .add [t, domain] s
    else R = (.ok (W.str []), s)) fuel [] s

theorem getaddrspec_exact (fuel : Nat) : Exact (GetaddrspecSteps fuel) (getaddrspecP fuel) := Fixes.exact fun σ O W self s R => by
  rw [← then_last (getaddrspecP fuel W self s) R]
  simp only [getaddrspecP, GetaddrspecSteps, then_bind]
  refine then_congr fun _ s => Iff.trans (loop_iff (fun v => v) (pass := specPass W self) (fun v s again => specPass_iff W self R v s again _) fuel [] s) (then_congr fun l s => ?_)
  simp only [then_ite, then_bind, then_pure, posCmp_iff, cur_iff, adv_iff, ite_true]
  simp only [then_last]

/-! ### `getrouteaddr`, :333-363 -/

section
variable {σ O β : Type}
/-- A pass; the variable is `expectroute`. The loop ends with `none` where `adlist` is still `''`. -/
def routePass (W : XWorld σ O) (self : O) (expectroute : Bool) : JM σ O (Bool ⊕ Option O) := do
  if ← posCmp W "<" self then
    if expectroute then
      let _ ← self1 W self "getdomain"
      let _ ← self1 W self "gotonext"
      return .inl false
    else if ← isCh W self ">" then
      adv W self
      return .inr none
    else if ← isCh W self "@" then
      adv W self
      let _ ← self1 W self "gotonext"
      return .inl true
    else if ← isCh W self ":" then
      adv W self
      let _ ← self1 W self "gotonext"
      return .inl false
    else
      let a ← self1 W self "getaddrspec"
      adv W self
      return .inr (some a)
  else return .inr none

/-- A pass. After an `@` a domain is read and dropped. Else, by the character: `>` is passed and ends the loop, `@` and `:` are passed, and any other one
begins the address, `self.getaddrspec()`, after which one more character is passed, whatever it is, and the loop ends. `self.gotonext()` at the end of
a pass that does not end the loop. -/
def RoutePass (W : XWorld σ O) (self : O) (R : Out σ O β) (expectroute : Bool) (s : σ) (again : Bool → σ → Prop) (done : Option O → σ → Prop) : Prop :=
  let next (e : Bool) (s : σ) : Prop := Then (W.op (.meth "gotonext") [self] s) R fun _ s => again e s
  PosCmp W "<" self s R fun more s => if more then
    if expectroute then Then (W.op (.meth "getdomain") [self] s) R fun _ s => next false s
    else IsCh W self ">" s R fun c s => if c then Adv W self s R (done none)
    else IsCh W self "@" s R fun c s => if c then Adv W self s R (next true)
    else IsCh W self ":" s R fun c s => if c then Adv W self s R (next false)
    else Then (W.op (.meth "getaddrspec") [self] s) R fun a s => Adv W self s R (done (some a))
  else done none s
theorem routePass_iff (W : XWorld σ O) (self : O) (R : Out σ O β) (e : Bool) (s : σ) (again : Bool → σ → Prop) (done : Option O → σ → Prop) :
    RoutePass W self R e s again done ↔ Then (routePass W self e s) R (onward again done) := by
  simp only [routePass, RoutePass, then_bind, then_ite, then_pure, onward_inl, onward_inr, posCmp_iff, isCh_iff, adv_iff]
end

def getrouteaddrP (fuel : Nat) : Fn Gp.One := fun W self => do
  if ← cmpB W "!=" (← cur W self) (W.str (cs "<")) then return W.none
  else
    adv W self
    let _ ← self1 W self "gotonext"
    match ← whileX (routePass W self) fuel false with
    | none => return W.str []
    | some a => return a

/-- None if `self.field[self.pos] != '<'`. Else this is passed, then `self.gotonext()` and the passes (`RoutePass`); the result is the address read, or
`''` if none was. -/
def GetrouteaddrSteps (fuel : Nat) : Steps Gp.One := fun W self s R =>
  Cur W self s R fun x s => Then (cmpB W "!=" x (W.str (cs "<")) s) R fun other s => if other then R = (.ok W.none, s)
  else Adv W self s R fun s => Then (W.op (.meth "gotonext") [self] s) R fun _ s =>
    LoopThen (RoutePass W self R) R (fun r s => match r with | none => R = (.ok (W.str []), s) | some a => R = (.ok a, s)) fuel false s

theorem getrouteaddr_exact (fuel : Nat) : Exact (GetrouteaddrSteps fuel) (getrouteaddrP fuel) := Fixes.exact fun σ O W self s R => by
  rw [← then_last (getrouteaddrP fuel W self s) R]
  have h : ∀ s, LoopThen (RoutePass W self R) R (fun r s => match r with | none => R = (.ok (W.str []), s) | some a => R = (.ok a, s)) fuel false s ↔
      Then (whileX (routePass W self) fuel false s) R fun r s => Then ((match r with | none => pure (W.str []) | some a => pure a : JM σ O O) s) R fun a s => R = (.ok a, s) := fun s =>
    Iff.trans (loop_iff (fun v => v) (pass := routePass W self) (fun v s again => routePass_iff W self R v s again _) fuel _ s)
      (then_congr fun r s => by cases r <;> simp only [then_pure])
  simp only [getrouteaddrP, GetrouteaddrSteps, then_bind, then_ite, then_pure, cur_iff, adv_iff, h]

/-! ### `getaddress`, :274-331 -/

section
variable {σ O β : Type}
/-- `self.pos < end and self.field[self.pos] == ';'` with `end = fieldlen` -/
def atSemi (W : XWorld σ O) (self fieldlen : O) : JM σ O Bool := do
  if ← cmpB W "<" (← W.getattr self "pos") fieldlen then isCh W self ";" else return false

/-- A pass of the loop over the members of a group; the variable is `returnlist`. -/
def groupPass (W : XWorld σ O) (self fieldlen returnlist : O) : JM σ O (O ⊕ O) := do
  if ← posCmp W "<" self then
    let _ ← self1 W self "gotonext"
    if ← atSemi W self fieldlen then
      adv W self
      return .inr returnlist
    else
      let a ← self1 W self "getaddress"
      let r ← W.op .add [returnlist, a]
      return .inl r
  else return .inr returnlist
/-- A pass: `self.gotonext()`; a `;` before `fieldlen` is passed and ends the loop; else `returnlist + self.getaddress()` is the new `returnlist`. -/
def GroupPass (W : XWorld σ O) (self fieldlen : O) (R : Out σ O β) (returnlist : O) (s : σ) (again done : O → σ → Prop) : Prop :=
  let member (s : σ) : Prop := Then (W.op (.meth "getaddress") [self] s) R fun a s => Then (W.op .add [returnlist, a] s) R again
  PosCmp W "<" self s R fun more s => if more then
    Then (W.op (.meth "gotonext") [self] s) R fun _ s => Then (W.getattr self "pos" s) R fun p s => Then (cmpB W "<" p fieldlen s) R fun inside s =>
    if inside then IsCh W self ";" s R fun c s => if c then Adv W self s R (done returnlist) else member s
    else member s
  else done returnlist s
theorem groupPass_iff (W : XWorld σ O) (self fieldlen : O) (R : Out σ O β) (r : O) (s : σ) (again done : O → σ → Prop) :
    GroupPass W self fieldlen R r s again done ↔ Then (groupPass W self fieldlen r s) R (onward again done) := by
  simp only [groupPass, GroupPass, atSemi, then_bind, then_ite, then_pure, onward_inl, onward_inr, posCmp_iff, isCh_iff, adv_iff, Bool.false_eq_true, ite_false]

/-- `[(' '.join(self.commentlist), plist[0])]` -/
def oneAddr (W : XWorld σ O) (self plist : O) : JM σ O O := do
  let l ← W.getattr self "commentlist"
  let t ← W.op (.meth "join") [W.str (cs " "), l]
  let a ← W.op .item [plist, W.int 0]
  return W.list [W.tuple [t, a]]
def OneAddr (W : XWorld σ O) (self plist : O) (s : σ) (R : Out σ O β) (k : O → σ → Prop) : Prop :=
  Then (W.getattr self "commentlist" s) R fun l s => Then (W.op (.meth "join") [W.str (cs " "), l] s) R fun t s => Then (W.op .item [plist, W.int 0] s) R fun a s =>
  k (W.list [W.tuple [t, a]]) s
theorem oneAddr_iff (W : XWorld σ O) (self plist : O) (s : σ) (R : Out σ O β) (k : O → σ → Prop) :
    Then (oneAddr W self plist s) R k ↔ OneAddr W self plist s R k := by simp only [oneAddr, OneAddr, then_bind, then_pure]

/-- The part after a `<`, :312-320. -/
def routeAddr (W : XWorld σ O) (self plist : O) : JM σ O O := do
  let routeaddr ← self1 W self "getrouteaddr"
  if ← W.truth (← W.getattr self "commentlist") then
    let t ← W.op (.meth "join") [W.str (cs " "), plist]
    let t ← W.op .add [t, W.str (cs " (")]
    let l ← W.getattr self "commentlist"
    let c ← W.op (.meth "join") [W.str (cs " "), l]
    let t ← W.op .add [t, c]
    let t ← W.op .add [t, W.str (cs ")")]
    return W.list [W.tuple [t, routeaddr]]
  else
    let t ← W.op (.meth "join") [W.str (cs " "), plist]
    return W.list [W.tuple [t, routeaddr]]
/-- `routeaddr = self.getrouteaddr()`. The list goes to `k` whose one item is the pair of `' '.join(plist)`, with `' (' + ' '.join(self.commentlist) + ')'`
added if `self.commentlist` is true, and `routeaddr`. -/
def RouteAddr (W : XWorld σ O) (self plist : O) (s : σ) (R : Out σ O β) (k : O → σ → Prop) : Prop :=
  Then (W.op (.meth "getrouteaddr") [self] s) R fun a s => Then (W.getattr self "commentlist" s) R fun l s => Then (W.truth l s) R fun some_ s =>
  Then (W.op (.meth "join") [W.str (cs " "), plist] s) R fun t s =>
  if some_ then
    Then (W.op .add [t, W.str (cs " (")] s) R fun t s => Then (W.getattr self "commentlist" s) R fun l s =>
    Then (W.op (.meth "join") [W.str (cs " "), l] s) R fun c s => Then (W.op .add [t, c] s) R fun t s => Then (W.op .add [t, W.str (cs ")")] s) R fun t s =>
    k (W.list [W.tuple [t, a]]) s
  else k (W.list [W.tuple [t, a]]) s
theorem routeAddr_iff (W : XWorld σ O) (self plist : O) (s : σ) (R : Out σ O β) (k : O → σ → Prop) :
    Then (routeAddr W self plist s) R k ↔ RouteAddr W self plist s R k := by
  simp only [routeAddr, RouteAddr, then_bind, then_ite, then_pure]
  refine then_congr fun a s => then_congr fun l s => then_congr fun t s => ?_
  cases t <;> simp

/-- `returnlist`, :284-326. -/
def addrBody (W : XWorld σ O) (fuel : Nat) (self oldpos oldcl plist : O) : JM σ O O := do
  if ← posCmp W ">=" self then
    if ← W.truth plist then oneAddr W self plist else return W.list []
  else if ← curIn W self (W.str (cs ".@")) then
    W.setattr self "pos" oldpos
    W.setattr self "commentlist" oldcl
    let addrspec ← self1 W self "getaddrspec"
    let l ← W.getattr self "commentlist"
    let t ← W.op (.meth "join") [W.str (cs " "), l]
    return W.list [W.tuple [t, addrspec]]
  else if ← isCh W self ":" then
    let f ← W.getattr self "field"
    let fieldlen ← g W "len" [f]
    adv W self
    whileX (groupPass W self fieldlen) fuel (W.list [])
  else if ← isCh W self "<" then routeAddr W self plist
  else if ← W.truth plist then oneAddr W self plist
  else if ← curInAttr W self "specials" then
    adv W self
    return W.list []
  else return W.list []

/-- What was read goes to `k`. At the end of the field: `[(' '.join(self.commentlist), plist[0])]` (`OneAddr`) if `plist` is true, else `[]`. At one of `'.@'`:
`self.pos` and `self.commentlist` are set back to `oldpos` and to the object `oldcl`, and it is `[(' '.join(self.commentlist), addrspec)]` with
`addrspec = self.getaddrspec()`, read first. At `:` this is passed and the members of the group are gathered (`GroupPass`). At `<`: `RouteAddr`. At any other
character: `OneAddr` if `plist` is true; else `[]`, and the character is passed if it is in `self.specials`. -/
def AddrThen (W : XWorld σ O) (fuel : Nat) (self oldpos oldcl plist : O) (s : σ) (R : Out σ O β) (k : O → σ → Prop) : Prop :=
  PosCmp W ">=" self s R fun over s => if over then Then (W.truth plist s) R fun some_ s => if some_ then OneAddr W self plist s R k else k (W.list []) s
  else CurIn W self (W.str (cs ".@")) s R fun c s => if c then
    Then (W.setattr self "pos" oldpos s) R fun _ s => Then (W.setattr self "commentlist" oldcl s) R fun _ s =>
    Then (W.op (.meth "getaddrspec") [self] s) R fun addrspec s => Then (W.getattr self "commentlist" s) R fun l s =>
    Then (W.op (.meth "join") [W.str (cs " "), l] s) R fun t s => k (W.list [W.tuple [t, addrspec]]) s
  else IsCh W self ":" s R fun c s => if c then
    Then (W.getattr self "field" s) R fun f s => Then (W.call (W.glob "len") [f] s) R fun fieldlen s => Adv W self s R fun s =>
    LoopThen (GroupPass W self fieldlen R) R k fuel (W.list []) s
  else IsCh W self "<" s R fun c s => if c then RouteAddr W self plist s R k
  else Then (W.truth plist s) R fun some_ s => if some_ then OneAddr W self plist s R k
  else CurInAttr W self "specials" s R fun c s => if c then Adv W self s R (k (W.list [])) else k (W.list []) s
theorem addr_iff (W : XWorld σ O) (fuel : Nat) (self oldpos oldcl plist : O) (s : σ) (R : Out σ O β) (k : O → σ → Prop) :
    Then (addrBody W fuel self oldpos oldcl plist s) R k ↔ AddrThen W fuel self oldpos oldcl plist s R k := by
  have h : ∀ (fieldlen : O) s, LoopThen (GroupPass W self fieldlen R) R k fuel (W.list []) s ↔ Then (whileX (groupPass W self fieldlen) fuel (W.list []) s) R k :=
    fun fieldlen s => loop_iff (fun v => v) (pass := groupPass W self fieldlen) (fun v s again => groupPass_iff W self fieldlen R v s again _) fuel _ s
  simp only [addrBody, AddrThen, then_bind, then_ite, then_pure, posCmp_iff, curIn_iff, isCh_iff, curInAttr_iff, adv_iff, oneAddr_iff, routeAddr_iff, g, h]
end

def getaddressP (fuel : Nat) : Fn Gp.One := fun W self => do
  W.setattr self "commentlist" (W.list [])
  let _ ← self1 W self "gotonext"
  let oldpos ← W.getattr self "pos"
  let oldcl ← W.getattr self "commentlist"
  let plist ← self1 W self "getphraselist"
  let _ ← self1 W self "gotonext"
  let returnlist ← addrBody W fuel self oldpos oldcl plist
  let _ ← self1 W self "gotonext"
  let c ← if ← posCmp W "<" self then isCh W self "," else pure false
  if c then
    adv W self
    return returnlist
  else return returnlist

/-- `self.commentlist` is a new empty list; `self.gotonext()`; `oldpos` and `oldcl` are `self.pos` and `self.commentlist`, the list itself and no copy;
`plist = self.getphraselist()`; `self.gotonext()`; then `returnlist` is read (`AddrThen`), `self.gotonext()` is called, and a `,` is passed. The result is
`returnlist`. -/
def GetaddressSteps (fuel : Nat) : Steps Gp.One := fun W self s R =>
  Then (W.setattr self "commentlist" (W.list []) s) R fun _ s => Then (W.op (.meth "gotonext") [self] s) R fun _ s =>
  Then (W.getattr self "pos" s) R fun oldpos s => Then (W.getattr self "commentlist" s) R fun oldcl s =>
  Then (W.op (.meth "getphraselist") [self] s) R fun plist s => Then (W.op (.meth "gotonext") [self] s) R fun _ s =>
  AddrThen W fuel self oldpos oldcl plist s R fun returnlist s => Then (W.op (.meth "gotonext") [self] s) R fun _ s =>
  PosCmp W "<" self s R fun more s =>
  if more then IsCh W self "," s R fun c s => if c then Adv W self s R fun s => R = (.ok returnlist, s) else R = (.ok returnlist, s)
  else R = (.ok returnlist, s)

theorem getaddress_exact (fuel : Nat) : Exact (GetaddressSteps fuel) (getaddressP fuel) := Fixes.exact fun σ O W self s R => by
  rw [← then_last (getaddressP fuel W self s) R]
  simp only [getaddressP, GetaddressSteps, then_bind, then_ite, then_pure, addr_iff, posCmp_iff, isCh_iff, adv_iff, Bool.false_eq_true, ite_false]

/-! ### `getaddrlist`, :260-272 -/

section
variable {σ O β : Type}
/-- A pass; the variable is `result`. `result += ad` meets the items of `ad` in turn. -/
def listPass (W : XWorld σ O) (fuel : Nat) (self : O) (result : List O) : JM σ O (List O ⊕ List O) := do
  if ← posCmp W "<" self then
    let ad ← self1 W self "getaddress"
    if ← W.truth ad then
      let it ← W.op .iter [ad]
      let r ← forX W it (fun l x => pure (l ++ [x])) fuel result
      return .inl r
    else return .inl (result ++ [W.tuple [W.str [], W.str []]])
  else return .inr result
/-- A pass: `ad = self.getaddress()`; if it is true its items are added to `result`, else the pair `('', '')`. At the end of the field the loop ends. -/
def ListPass (W : XWorld σ O) (fuel : Nat) (self : O) (R : Out σ O β) (result : List O) (s : σ) (again done : List O → σ → Prop) : Prop :=
  PosCmp W "<" self s R fun more s => if more then
    Then (W.op (.meth "getaddress") [self] s) R fun ad s => Then (W.truth ad s) R fun some_ s =>
    if some_ then Then (W.op .iter [ad] s) R fun it s => ForThen W it R (fun l x s next => next (l ++ [x]) s) again fuel result s
    else again (result ++ [W.tuple [W.str [], W.str []]]) s
  else done result s
theorem listPass_iff (W : XWorld σ O) (fuel : Nat) (self : O) (R : Out σ O β) (l : List O) (s : σ) (again done : List O → σ → Prop) :
    ListPass W fuel self R l s again done ↔ Then (listPass W fuel self l s) R (onward again done) := by
  have h : ∀ it s, ForThen W it R (fun l x s next => next (l ++ [x]) s) again fuel l s ↔ Then (forX W it (fun l x => pure (l ++ [x])) fuel l s) R again :=
    fun it s => for_iff (fun b y s again => by simp only [then_pure]) _ fuel l s
  simp only [listPass, ListPass, then_bind, then_ite, then_pure, onward_inl, onward_inr, posCmp_iff, h]
end

def getaddrlistP (fuel : Nat) : Fn Gp.One := fun W self => do
  let l ← whileX (listPass W fuel self) fuel []
  return W.list l
/-- Passes (`ListPass`) from an empty list on; the result is the list of what they gathered. -/
def GetaddrlistSteps (fuel : Nat) : Steps Gp.One := fun W self s R =>
  LoopThen (ListPass W fuel self R) R (fun l s => R = (.ok (W.list l), s)) fuel [] s

theorem getaddrlist_exact (fuel : Nat) : Exact (GetaddrlistSteps fuel) (getaddrlistP fuel) := Fixes.exact fun σ O W self s R => by
  rw [← then_last (getaddrlistP fuel W self s) R]
  simp only [getaddrlistP, GetaddrlistSteps, then_bind]
  refine Iff.trans (loop_iff (fun v => v) (pass := listPass W fuel self) (fun v s again => listPass_iff W fuel self R v s again _) fuel [] s) (then_congr fun l s => ?_)
  simp only [then_pure]

/-! ### `AddressList`, :518-563 -/

def alInitP : Fn Two := fun W (self, field) => do
  let _ ← g W "AddrlistClass.__init__" [self, field]
  if ← W.truth field then
    let l ← self1 W self "getaddrlist"
    W.setattr self "addresslist" l
    return W.none
  else
    W.setattr self "addresslist" (W.list [])
    return W.none
/-- `AddrlistClass.__init__(self, field)`; then `self.addresslist` is `self.getaddrlist()` if `field` is true, else a new empty list. -/
def AlInitSteps : Steps Two := fun W a s R =>
  Then (W.call (W.glob "AddrlistClass.__init__") [a.1, a.2] s) R fun _ s => Then (W.truth a.2 s) R fun some_ s =>
  if some_ then Then (W.op (.meth "getaddrlist") [a.1] s) R fun l s => Then (W.setattr a.1 "addresslist" l s) R fun _ s => R = (.ok W.none, s)
  else Then (W.setattr a.1 "addresslist" (W.list []) s) R fun _ s => R = (.ok W.none, s)
theorem alInit_exact : Exact AlInitSteps alInitP := Fixes.exact fun σ O W a s R => by
  rw [← then_last (alInitP W a s) R]
  simp only [alInitP, AlInitSteps, then_bind, then_ite, then_pure, g]

def alLenP : Fn Gp.One := fun W self => do g W "len" [← W.getattr self "addresslist"]
/-- `len(self.addresslist)` -/
def AlLenSteps : Steps Gp.One := fun W self s R => Then (W.getattr self "addresslist" s) R fun l s => R = W.call (W.glob "len") [l] s
theorem alLen_exact : Exact AlLenSteps alLenP := Fixes.exact fun σ O W a s R => by
  rw [← then_last (alLenP W a s) R]
  simp only [alLenP, AlLenSteps, then_bind, g]
  simp only [then_last]

def alItemP : Fn Two := fun W (self, index) => do W.op .item [← W.getattr self "addresslist", index]
/-- `self.addresslist[index]` -/
def AlItemSteps : Steps Two := fun W a s R => Then (W.getattr a.1 "addresslist" s) R fun l s => R = W.op .item [l, a.2] s
theorem alItem_exact : Exact AlItemSteps alItemP := Fixes.exact fun σ O W a s R => by
  rw [← then_last (alItemP W a s) R]
  simp only [alItemP, AlItemSteps, then_bind]
  simp only [then_last]

section
variable {σ O β : Type}
/-- `for x in xs.addresslist: if x in ys.addresslist (or not in, for want = False): zs.addresslist.name(x)` -/
def setLoop (W : XWorld σ O) (fuel : Nat) (xs ys zs : O) (want : Bool) (name : String) : JM σ O Unit := do
  let l ← W.getattr xs "addresslist"
  let it ← W.op .iter [l]
  forX W it (fun _ x => do
    let l ← W.getattr ys "addresslist"
    if (← inB W x l) = want then
      let l ← W.getattr zs "addresslist"
      let f ← W.getattr l name
      let _ ← W.call f [x]
      return ()
    else return ()) fuel ()
/-- The items `x` of `xs.addresslist` are met in turn, by one iterator; `ys.addresslist` is read for each, and if `x in` it has the truth `want`,
`zs.addresslist.name(x)` is called. After the last one `k` holds. -/
def SetLoop (W : XWorld σ O) (fuel : Nat) (xs ys zs : O) (want : Bool) (name : String) (s : σ) (R : Out σ O β) (k : σ → Prop) : Prop :=
  Then (W.getattr xs "addresslist" s) R fun l s => Then (W.op .iter [l] s) R fun it s =>
  ForThen W it R (fun (_ : Unit) x s next => Then (W.getattr ys "addresslist" s) R fun l s => Then (inB W x l s) R fun there s =>
    if there = want then Then (W.getattr zs "addresslist" s) R fun l s => Then (W.getattr l name s) R fun f s => Then (W.call f [x] s) R fun _ s => next () s
    else next () s) (fun _ s => k s) fuel () s
theorem setLoop_iff (W : XWorld σ O) (fuel : Nat) (xs ys zs : O) (want : Bool) (name : String) (s : σ) (R : Out σ O β) (k : Unit → σ → Prop) :
    Then (setLoop W fuel xs ys zs want name s) R k ↔ SetLoop W fuel xs ys zs want name s R (k ()) := by
  simp only [setLoop, SetLoop, then_bind]
  refine then_congr fun l s => then_congr fun it s => (for_iff (fun b y s again => ?_) _ fuel () s).symm
  simp only [then_bind, then_ite, then_pure]
end

def alAddP (fuel : Nat) : Fn Two := fun W (self, other) => do
  let newaddr ← g W "AddressList" [W.none]
  let l ← W.getattr self "addresslist"
  let l ← W.op .slice [l, W.none, W.none]
  W.setattr newaddr "addresslist" l
  setLoop W fuel other self newaddr false "append"
  return newaddr
/-- `newaddr = AddressList(None)`, `newaddr.addresslist = self.addresslist[:]`; every `x` of `other.addresslist` that is not in `self.addresslist` is
appended to `newaddr.addresslist`; `newaddr`. -/
def AlAddSteps (fuel : Nat) : Steps Two := fun W a s R =>
  Then (W.call (W.glob "AddressList") [W.none] s) R fun n s => Then (W.getattr a.1 "addresslist" s) R fun l s =>
  Then (W.op .slice [l, W.none, W.none] s) R fun l s => Then (W.setattr n "addresslist" l s) R fun _ s =>
  SetLoop W fuel a.2 a.1 n false "append" s R fun s => R = (.ok n, s)
theorem alAdd_exact (fuel : Nat) : Exact (AlAddSteps fuel) (alAddP fuel) := Fixes.exact fun σ O W a s R => by
  rw [← then_last (alAddP fuel W a s) R]
  simp only [alAddP, AlAddSteps, then_bind, then_pure, setLoop_iff, g]

def alIaddP (fuel : Nat) : Fn Two := fun W (self, other) => do
  setLoop W fuel other self self false "append"
  return self
/-- Every `x` of `other.addresslist` that is not in `self.addresslist` is appended to it; `self`. -/
def AlIaddSteps (fuel : Nat) : Steps Two := fun W a s R => SetLoop W fuel a.2 a.1 a.1 false "append" s R fun s => R = (.ok a.1, s)
theorem alIadd_exact (fuel : Nat) : Exact (AlIaddSteps fuel) (alIaddP fuel) := Fixes.exact fun σ O W a s R => by
  rw [← then_last (alIaddP fuel W a s) R]
  simp only [alIaddP, AlIaddSteps, then_bind, then_pure, setLoop_iff]

def alSubP (fuel : Nat) : Fn Two := fun W (self, other) => do
  let newaddr ← g W "AddressList" [W.none]
  setLoop W fuel self other newaddr false "append"
  return newaddr
/-- `newaddr = AddressList(None)`; every `x` of `self.addresslist` that is not in `other.addresslist` is appended to `newaddr.addresslist`; `newaddr`. -/
def AlSubSteps (fuel : Nat) : Steps Two := fun W a s R =>
  Then (W.call (W.glob "AddressList") [W.none] s) R fun n s => SetLoop W fuel a.1 a.2 n false "append" s R fun s => R = (.ok n, s)
theorem alSub_exact (fuel : Nat) : Exact (AlSubSteps fuel) (alSubP fuel) := Fixes.exact fun σ O W a s R => by
  rw [← then_last (alSubP fuel W a s) R]
  simp only [alSubP, AlSubSteps, then_bind, then_pure, setLoop_iff, g]

def alIsubP (fuel : Nat) : Fn Two := fun W (self, other) => do
  setLoop W fuel other self self true "remove"
  return self
/-- For every `x` of `other.addresslist` that is in `self.addresslist`, `self.addresslist.remove(x)`; `self`. -/
def AlIsubSteps (fuel : Nat) : Steps Two := fun W a s R => SetLoop W fuel a.2 a.1 a.1 true "remove" s R fun s => R = (.ok a.1, s)
theorem alIsub_exact (fuel : Nat) : Exact (AlIsubSteps fuel) (alIsubP fuel) := Fixes.exact fun σ O W a s R => by
  rw [← then_last (alIsubP fuel W a s) R]
  simp only [alIsubP, AlIsubSteps, then_bind, then_pure, setLoop_iff]

end PyLean.TextLibs.Em
