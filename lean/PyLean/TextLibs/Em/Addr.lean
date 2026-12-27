import PyLean.TextLibs.Em.Quo

/-!
`AddrlistClass` of Lib/email/_parseaddr.py, CPython 3.15.2, over arbitrary objects, first part: `__init__`, `gotonext`, `getphraselist` and the
methods that read one token. `self` is an object of any type: every read of an attribute, every method of it and every store can run code.

`"%"` of `prim` is the operator with a template and one object (which may be a tuple), `len` and `quote` are globals. A list that a function makes
and that no other object sees before the end (`wslist`, `slist`, `atomlist`, `plist`) is a list of objects here.
-/

namespace PyLean.TextLibs.Em

open PyLean PyLean.JsonMod PyLean.JsonMod.Any PyLean.TextLibs.Gp PyLean.TextLibs.Ck
open PyLean.JsonMod.DecObj (JM Exn Out Then raise lift bind_run pure_run raise_run ite_run)

/-! ### What every method does with `self.field` and `self.pos` -/

section
variable {σ O β : Type}

/-- `self.name()` for a method of the parser. -/
abbrev self1 (W : XWorld σ O) (self : O) (name : String) : JM σ O O := W.op (.meth name) [self]

/-- `self.pos < len(self.field)` and `self.pos >= len(self.field)`. -/
def posCmp (W : XWorld σ O) (op : String) (self : O) : JM σ O Bool := do
  let p ← W.getattr self "pos"
  let f ← W.getattr self "field"
  let n ← g W "len" [f]
  cmpB W op p n
/-- `self.pos`, `self.field`, its `len`, the comparison `op` and its truth, which goes to `k`. -/
def PosCmp (W : XWorld σ O) (op : String) (self : O) (s : σ) (R : Out σ O β) (k : Bool → σ → Prop) : Prop :=
  Then (W.getattr self "pos" s) R fun p s => Then (W.getattr self "field" s) R fun f s => Then (W.call (W.glob "len") [f] s) R fun n s =>
  Then (W.prim op [p, n] s) R fun r s => Then (W.truth r s) R k
theorem posCmp_iff (W : XWorld σ O) (op : String) (self : O) (s : σ) (R : Out σ O β) (k : Bool → σ → Prop) :
    Then (posCmp W op self s) R k ↔ PosCmp W op self s R k := by simp only [posCmp, PosCmp, then_bind, g, cmpB]

/-- `self.field[self.pos]` -/
def cur (W : XWorld σ O) (self : O) : JM σ O O := do
  let f ← W.getattr self "field"
  let p ← W.getattr self "pos"
  W.op .item [f, p]
def Cur (W : XWorld σ O) (self : O) (s : σ) (R : Out σ O β) (k : O → σ → Prop) : Prop :=
  Then (W.getattr self "field" s) R fun f s => Then (W.getattr self "pos" s) R fun p s => Then (W.op .item [f, p] s) R k
theorem cur_iff (W : XWorld σ O) (self : O) (s : σ) (R : Out σ O β) (k : O → σ → Prop) : Then (cur W self s) R k ↔ Cur W self s R k := by
  simp only [cur, Cur, then_bind]

/-- `self.field[self.pos] == 'c'` -/
def isCh (W : XWorld σ O) (self : O) (c : String) : JM σ O Bool := do eqX W (← cur W self) (W.str (cs c))
def IsCh (W : XWorld σ O) (self : O) (c : String) (s : σ) (R : Out σ O β) (k : Bool → σ → Prop) : Prop :=
  Cur W self s R fun x s => Then (W.op .eq [x, W.str (cs c)] s) R fun r s => Then (W.truth r s) R k
theorem isCh_iff (W : XWorld σ O) (self : O) (c : String) (s : σ) (R : Out σ O β) (k : Bool → σ → Prop) :
    Then (isCh W self c s) R k ↔ IsCh W self c s R k := by simp only [isCh, IsCh, then_bind, cur_iff, eqX, eqB]

/-- `self.field[self.pos] in c` for an object `c` that is there. -/
def curIn (W : XWorld σ O) (self c : O) : JM σ O Bool := do inB W (← cur W self) c
def CurIn (W : XWorld σ O) (self c : O) (s : σ) (R : Out σ O β) (k : Bool → σ → Prop) : Prop :=
  Cur W self s R fun x s => Then (W.op .contains [c, x] s) R fun r s => Then (W.truth r s) R k
theorem curIn_iff (W : XWorld σ O) (self c : O) (s : σ) (R : Out σ O β) (k : Bool → σ → Prop) :
    Then (curIn W self c s) R k ↔ CurIn W self c s R k := by simp only [curIn, CurIn, then_bind, cur_iff, inB]

/-- `self.field[self.pos] in self.name` -/
def curInAttr (W : XWorld σ O) (self : O) (name : String) : JM σ O Bool := do
  let x ← cur W self
  let c ← W.getattr self name
  inB W x c
def CurInAttr (W : XWorld σ O) (self : O) (name : String) (s : σ) (R : Out σ O β) (k : Bool → σ → Prop) : Prop :=
  Cur W self s R fun x s => Then (W.getattr self name s) R fun c s => Then (W.op .contains [c, x] s) R fun r s => Then (W.truth r s) R k
theorem curInAttr_iff (W : XWorld σ O) (self : O) (name : String) (s : σ) (R : Out σ O β) (k : Bool → σ → Prop) :
    Then (curInAttr W self name s) R k ↔ CurInAttr W self name s R k := by simp only [curInAttr, CurInAttr, then_bind, cur_iff, inB]

/-- `self.pos += 1` -/
def adv (W : XWorld σ O) (self : O) : JM σ O Unit := do
  let p ← W.getattr self "pos"
  let p ← W.prim "+=" [p, W.int 1]
  W.setattr self "pos" p
def Adv (W : XWorld σ O) (self : O) (s : σ) (R : Out σ O β) (k : σ → Prop) : Prop :=
  Then (W.getattr self "pos" s) R fun p s => Then (W.prim "+=" [p, W.int 1] s) R fun p s => Then (W.setattr self "pos" p s) R fun _ s => k s
theorem adv_iff (W : XWorld σ O) (self : O) (s : σ) (R : Out σ O β) (k : Unit → σ → Prop) : Then (adv W self s) R k ↔ Adv W self s R (k ()) := by
  simp only [adv, Adv, then_bind]

/-- `self.commentlist.append(self.getcomment())`: the method `append` is looked up before the comment is read. -/
def comment (W : XWorld σ O) (self : O) : JM σ O Unit := do
  let l ← W.getattr self "commentlist"
  let f ← W.getattr l "append"
  let c ← self1 W self "getcomment"
  let _ ← W.call f [c]
  return ()
def Comment (W : XWorld σ O) (self : O) (s : σ) (R : Out σ O β) (k : σ → Prop) : Prop :=
  Then (W.getattr self "commentlist" s) R fun l s => Then (W.getattr l "append" s) R fun f s => Then (W.op (.meth "getcomment") [self] s) R fun c s =>
  Then (W.call f [c] s) R fun _ s => k s
theorem comment_iff (W : XWorld σ O) (self : O) (s : σ) (R : Out σ O β) (k : Unit → σ → Prop) : Then (comment W self s) R k ↔ Comment W self s R (k ()) := by
  simp only [comment, Comment, then_bind, then_pure]

/-- `''.join(l)` -/
abbrev joinE (W : XWorld σ O) (l : List O) : JM σ O O := W.op (.meth "join") [W.str [], W.list l]
end

/-! ### `__init__`, :225-244 -/

def adInitP : Fn Two := fun W (self, field) => do
  W.setattr self "specials" (W.str (cs "()<>@,:;.\"[]"))
  W.setattr self "pos" (W.int 0)
  W.setattr self "LWS" (W.str (cs " \t"))
  W.setattr self "CR" (W.str (cs "\r\n"))
  let a ← W.getattr self "LWS"
  let b ← W.getattr self "CR"
  let c ← W.op .add [a, b]
  W.setattr self "FWS" c
  let a ← W.getattr self "specials"
  let b ← W.getattr self "LWS"
  let c ← W.op .add [a, b]
  let b ← W.getattr self "CR"
  let c ← W.op .add [c, b]
  W.setattr self "atomends" c
  let a ← W.getattr self "atomends"
  let c ← W.op (.meth "replace") [a, W.str (cs "."), W.str []]
  W.setattr self "phraseends" c
  W.setattr self "field" field
  W.setattr self "commentlist" (W.list [])
  return W.none

/-- The attributes are stored in this order: `specials`, `pos` 0, `LWS`, `CR`, `FWS` = `LWS + CR`, `atomends` = `specials + LWS + CR`, `phraseends` =
`atomends.replace('.', '')`, `field`, and `commentlist`, a new empty list; those that others are made of are read again. -/
def AdInitSteps : Steps Two := fun W a s R =>
  let self := a.1
  Then (W.setattr self "specials" (W.str (cs "()<>@,:;.\"[]")) s) R fun _ s => Then (W.setattr self "pos" (W.int 0) s) R fun _ s =>
  Then (W.setattr self "LWS" (W.str (cs " \t")) s) R fun _ s => Then (W.setattr self "CR" (W.str (cs "\r\n")) s) R fun _ s =>
  Then (W.getattr self "LWS" s) R fun lws s => Then (W.getattr self "CR" s) R fun cr s => Then (W.op .add [lws, cr] s) R fun fws s =>
  Then (W.setattr self "FWS" fws s) R fun _ s =>
  Then (W.getattr self "specials" s) R fun sp s => Then (W.getattr self "LWS" s) R fun lws s => Then (W.op .add [sp, lws] s) R fun c s =>
  Then (W.getattr self "CR" s) R fun cr s => Then (W.op .add [c, cr] s) R fun c s => Then (W.setattr self "atomends" c s) R fun _ s =>
  Then (W.getattr self "atomends" s) R fun c s => Then (W.op (.meth "replace") [c, W.str (cs "."), W.str []] s) R fun c s =>
  Then (W.setattr self "phraseends" c s) R fun _ s => Then (W.setattr self "field" a.2 s) R fun _ s =>
  Then (W.setattr self "commentlist" (W.list []) s) R fun _ s => R = (.ok W.none, s)

theorem adInit_exact : Exact AdInitSteps adInitP := Fixes.exact fun σ O W a s R => by
  rw [← then_last (adInitP W a s) R]
  simp only [adInitP, AdInitSteps, then_bind, then_pure]

/-! ### `gotonext`, :246-258 -/

section
variable {σ O β : Type}
def goPass (W : XWorld σ O) (self : O) (l : List O) : JM σ O (List O ⊕ List O) := do
  if ← posCmp W "<" self then
    let x ← cur W self
    let a ← W.getattr self "LWS"
    let c ← W.op .add [a, W.str (cs "\n\r")]
    if ← inB W x c then
      if ← curIn W self (W.str (cs "\n\r")) then
        adv W self
        return .inl l
      else
        let x ← cur W self
        adv W self
        return .inl (l ++ [x])
    else if ← isCh W self "(" then
      comment W self
      return .inl l
    else return .inr l
  else return .inr l

/-- A pass: a character in `self.LWS + '\n\r'` is passed, and gathered if it is not in `'\n\r'`; a `(` begins a comment, which is added to the
comments; at anything else, and at the end of the field, the loop ends. -/
def GoPass (W : XWorld σ O) (self : O) (R : Out σ O β) (l : List O) (s : σ) (again done : List O → σ → Prop) : Prop :=
  PosCmp W "<" self s R fun more s => if more then
    Cur W self s R fun x s => Then (W.getattr self "LWS" s) R fun a s => Then (W.op .add [a, W.str (cs "\n\r")] s) R fun c s =>
    Then (inB W x c s) R fun white s => if white then
      CurIn W self (W.str (cs "\n\r")) s R fun nl s => if nl then Adv W self s R (again l) else Cur W self s R fun x s => Adv W self s R (again (l ++ [x]))
    else IsCh W self "(" s R fun open_ s => if open_ then Comment W self s R (again l) else done l s
  else done l s

theorem goPass_iff (W : XWorld σ O) (self : O) (R : Out σ O β) (l : List O) (s : σ) (again done : List O → σ → Prop) :
    GoPass W self R l s again done ↔ Then (goPass W self l s) R (onward again done) := by
  simp only [goPass, GoPass, then_bind, then_ite, then_pure, onward_inl, onward_inr, posCmp_iff, cur_iff, curIn_iff, isCh_iff, adv_iff, comment_iff]
end

def gotonextP (fuel : Nat) : Fn Gp.One := fun W self => do
  let l ← whileX (goPass W self) fuel []
  joinE W l

/-- Passes (`GoPass`) from no characters on; the result is `''.join` of the ones gathered. -/
def GotonextSteps (fuel : Nat) : Steps Gp.One := fun W self s R =>
  LoopThen (GoPass W self R) R (fun l s => R = W.op (.meth "join") [W.str [], W.list l] s) fuel [] s

theorem gotonext_exact (fuel : Nat) : Exact (GotonextSteps fuel) (gotonextP fuel) := Fixes.exact fun σ O W self s R => by
  rw [← then_last (gotonextP fuel W self s) R]
  simp only [gotonextP, GotonextSteps, then_bind]
  refine Iff.trans (loop_iff (fun v => v) (pass := goPass W self) (fun v s again => goPass_iff W self R v s again _) fuel [] s) (then_congr fun l s => ?_)
  simp only [then_last]

/-! ### `getatom`, :475-493 -/

section
variable {σ O β : Type}
def atomPass (W : XWorld σ O) (self atomends : O) (l : List O) : JM σ O (List O ⊕ List O) := do
  if ← posCmp W "<" self then
    if ← curIn W self atomends then return .inr l
    else
      let x ← cur W self
      adv W self
      return .inl (l ++ [x])
  else return .inr l
/-- A pass: at a character in `atomends` and at the end of the field the loop ends; any other one is gathered and passed. -/
def AtomPass (W : XWorld σ O) (self atomends : O) (R : Out σ O β) (l : List O) (s : σ) (again done : List O → σ → Prop) : Prop :=
  PosCmp W "<" self s R fun more s => if more then
    CurIn W self atomends s R fun stop s => if stop then done l s else Cur W self s R fun x s => Adv W self s R (again (l ++ [x]))
  else done l s
theorem atomPass_iff (W : XWorld σ O) (self atomends : O) (R : Out σ O β) (l : List O) (s : σ) (again done : List O → σ → Prop) :
    AtomPass W self atomends R l s again done ↔ Then (atomPass W self atomends l s) R (onward again done) := by
  simp only [atomPass, AtomPass, then_bind, then_ite, then_pure, onward_inl, onward_inr, posCmp_iff, cur_iff, curIn_iff, adv_iff]
end

def getatomP (fuel : Nat) : Fn Two := fun W (self, atomends) => do
  let atomends ← if W.isNone atomends then W.getattr self "atomends" else pure atomends
  let l ← whileX (atomPass W self atomends) fuel [W.str []]
  joinE W l

/-- `self.atomends` is read if `atomends` is None. Then passes (`AtomPass`), and `''.join` of `''` and what they gathered. -/
def GetatomSteps (fuel : Nat) : Steps Two := fun W a s R =>
  let rest (atomends : _) (s : _) : Prop :=
    LoopThen (AtomPass W a.1 atomends R) R (fun l s => R = W.op (.meth "join") [W.str [], W.list l] s) fuel [W.str []] s
  if W.isNone a.2 then Then (W.getattr a.1 "atomends" s) R rest else rest a.2 s

theorem getatom_exact (fuel : Nat) : Exact (GetatomSteps fuel) (getatomP fuel) := Fixes.exact fun σ O W a s R => by
  rw [← then_last (getatomP fuel W a s) R]
  have h : ∀ e s, LoopThen (AtomPass W a.1 e R) R (fun l s => R = W.op (.meth "join") [W.str [], W.list l] s) fuel [W.str []] s ↔
      Then (whileX (atomPass W a.1 e) fuel [W.str []] s) R fun l s => Then (joinE W l s) R fun a s => R = (.ok a, s) := fun e s =>
    Iff.trans (loop_iff (fun v => v) (pass := atomPass W a.1 e) (fun v s again => atomPass_iff W a.1 e R v s again _) fuel _ s) (then_congr fun l s => by simp only [then_last])
  simp only [getatomP, GetatomSteps, then_bind, then_ite, then_pure, h]

/-! ### `getdelimited`, `getquote`, `getcomment`, `getdomainliteral`, :426-473 -/

section
variable {σ O β : Type}
/-- A pass; the variables are `slist` and `quote`. -/
def delimPass (W : XWorld σ O) (self endchars allowcomments : O) (v : List O × Bool) : JM σ O ((List O × Bool) ⊕ List O) := do
  if ← posCmp W "<" self then
    if v.2 then
      let x ← cur W self
      adv W self
      return .inl (v.1 ++ [x], false)
    else if ← curIn W self endchars then
      adv W self
      return .inr v.1
    else
      let c ← if ← W.truth allowcomments then isCh W self "(" else pure false
      if c then
        let t ← self1 W self "getcomment"
        return .inl (v.1 ++ [t], false)
      else if ← isCh W self "\\" then
        adv W self
        return .inl (v.1, true)
      else
        let x ← cur W self
        adv W self
        return .inl (v.1 ++ [x], false)
  else return .inr v.1

/-- A pass: at the end of the field the loop ends. The character after a backslash is gathered, whatever it is. One in `endchars` is passed and the
loop ends. If comments are allowed, a `(` begins one, whose text is gathered. A backslash is passed and only noted. Any other character is
gathered and passed. -/
def DelimPass (W : XWorld σ O) (self endchars allowcomments : O) (R : Out σ O β) (v : List O × Bool) (s : σ)
    (again : List O × Bool → σ → Prop) (done : List O → σ → Prop) : Prop :=
  let plain (s : σ) : Prop := IsCh W self "\\" s R fun back s =>
    if back then Adv W self s R (again (v.1, true)) else Cur W self s R fun x s => Adv W self s R (again (v.1 ++ [x], false))
  PosCmp W "<" self s R fun more s => if more then
    if v.2 then Cur W self s R fun x s => Adv W self s R (again (v.1 ++ [x], false))
    else CurIn W self endchars s R fun stop s => if stop then Adv W self s R (done v.1)
    else Then (W.truth allowcomments s) R fun allow s => if allow then
      IsCh W self "(" s R fun open_ s => if open_ then Then (W.op (.meth "getcomment") [self] s) R fun t s => again (v.1 ++ [t], false) s else plain s
    else plain s
  else done v.1 s

theorem delimPass_iff (W : XWorld σ O) (self endchars allowcomments : O) (R : Out σ O β) (v : List O × Bool) (s : σ)
    (again : List O × Bool → σ → Prop) (done : List O → σ → Prop) :
    DelimPass W self endchars allowcomments R v s again done ↔ Then (delimPass W self endchars allowcomments v s) R (onward again done) := by
  simp only [delimPass, DelimPass, then_bind, then_ite, then_pure, onward_inl, onward_inr, posCmp_iff, cur_iff, curIn_iff, isCh_iff, adv_iff, Bool.false_eq_true, ite_false]
end

def getdelimitedP (fuel : Nat) : Fn Gp.Four := fun W (self, beginchar, endchars, allowcomments) => do
  let x ← cur W self
  if ← cmpB W "!=" x beginchar then return W.str []
  else
    adv W self
    let l ← whileX (delimPass W self endchars allowcomments) fuel ([W.str []], false)
    joinE W l

/-- `''` if `self.field[self.pos] != beginchar`. Else this character is passed, and the result is `''.join` of what the passes (`DelimPass`) gather. -/
def GetdelimitedSteps (fuel : Nat) : Steps Gp.Four := fun W a s R =>
  let self := a.1
  Cur W self s R fun x s => Then (cmpB W "!=" x a.2.1 s) R fun other s => if other then R = (.ok (W.str []), s)
  else Adv W self s R fun s =>
    LoopThen (DelimPass W self a.2.2.1 a.2.2.2 R) R (fun l s => R = W.op (.meth "join") [W.str [], W.list l] s) fuel ([W.str []], false) s

theorem getdelimited_exact (fuel : Nat) : Exact (GetdelimitedSteps fuel) (getdelimitedP fuel) := Fixes.exact fun σ O W a s R => by
  rw [← then_last (getdelimitedP fuel W a s) R]
  have h : ∀ s, LoopThen (DelimPass W a.1 a.2.2.1 a.2.2.2 R) R (fun l s => R = W.op (.meth "join") [W.str [], W.list l] s) fuel ([W.str []], false) s ↔
      Then (whileX (delimPass W a.1 a.2.2.1 a.2.2.2) fuel ([W.str []], false) s) R fun l s => Then (joinE W l s) R fun a s => R = (.ok a, s) := fun s =>
    Iff.trans (loop_iff (fun v => v) (pass := delimPass W a.1 a.2.2.1 a.2.2.2) (fun v s again => delimPass_iff W a.1 _ _ R v s again _) fuel _ s)
      (then_congr fun l s => by simp only [then_last])
  simp only [getdelimitedP, GetdelimitedSteps, then_bind, then_ite, then_pure, cur_iff, adv_iff, h]

def getquoteP : Fn Gp.One := fun W self => W.op (.meth "getdelimited") [self, W.str (cs "\""), W.str (cs "\"\r"), W.bool false]
def getcommentP : Fn Gp.One := fun W self => W.op (.meth "getdelimited") [self, W.str (cs "("), W.str (cs ")\r"), W.bool true]
def getdomainliteralP : Fn Gp.One := fun W self => do
  let t ← W.op (.meth "getdelimited") [self, W.str (cs "["), W.str (cs "]\r"), W.bool false]
  W.prim "%" [W.str (cs "[%s]"), t]

/-- `self.getdelimited('"', '"\r', False)` -/
def GetquoteSteps : Steps Gp.One := fun W self s R => R = W.op (.meth "getdelimited") [self, W.str (cs "\""), W.str (cs "\"\r"), W.bool false] s
/-- `self.getdelimited('(', ')\r', True)` -/
def GetcommentSteps : Steps Gp.One := fun W self s R => R = W.op (.meth "getdelimited") [self, W.str (cs "("), W.str (cs ")\r"), W.bool true] s
/-- `'[%s]' % self.getdelimited('[', ']\r', False)` -/
def GetdomainliteralSteps : Steps Gp.One := fun W self s R =>
  Then (W.op (.meth "getdelimited") [self, W.str (cs "["), W.str (cs "]\r"), W.bool false] s) R fun t s => R = W.prim "%" [W.str (cs "[%s]"), t] s

theorem getquote_exact : Exact GetquoteSteps getquoteP := Fixes.exact fun _ _ _ _ _ _ => Iff.rfl
theorem getcomment_exact : Exact GetcommentSteps getcommentP := Fixes.exact fun _ _ _ _ _ _ => Iff.rfl
theorem getdomainliteral_exact : Exact GetdomainliteralSteps getdomainliteralP := Fixes.exact fun σ O W a s R => by
  rw [← then_last (getdomainliteralP W a s) R]
  simp only [getdomainliteralP, GetdomainliteralSteps, then_bind]
  simp only [then_last]

/-! ### `getphraselist`, :495-516 -/

section
variable {σ O β : Type}
def phrasePass (W : XWorld σ O) (self : O) (l : List O) : JM σ O (List O ⊕ List O) := do
  if ← posCmp W "<" self then
    if ← curInAttr W self "FWS" then
      adv W self
      return .inl l
    else if ← isCh W self "\"" then
      let q ← self1 W self "getquote"
      return .inl (l ++ [q])
    else if ← isCh W self "(" then
      comment W self
      return .inl l
    else if ← curInAttr W self "phraseends" then return .inr l
    else
      let f ← W.getattr self "getatom"
      let e ← W.getattr self "phraseends"
      let a ← W.call f [e]
      return .inl (l ++ [a])
  else return .inr l

/-- A pass, by the character: one in `self.FWS` is passed; a quote begins a quoted string, which is gathered; a `(` a comment, which is added to the
comments; one in `self.phraseends` ends the loop; any other one begins an atom, which is gathered: `self.getatom(self.phraseends)`, the method being looked up
before the argument. -/
def PhrasePass (W : XWorld σ O) (self : O) (R : Out σ O β) (l : List O) (s : σ) (again done : List O → σ → Prop) : Prop :=
  PosCmp W "<" self s R fun more s => if more then
    CurInAttr W self "FWS" s R fun c s => if c then Adv W self s R (again l)
    else IsCh W self "\"" s R fun c s => if c then Then (W.op (.meth "getquote") [self] s) R fun q s => again (l ++ [q]) s
    else IsCh W self "(" s R fun c s => if c then Comment W self s R (again l)
    else CurInAttr W self "phraseends" s R fun c s => if c then done l s
    else Then (W.getattr self "getatom" s) R fun f s => Then (W.getattr self "phraseends" s) R fun e s => Then (W.call f [e] s) R fun a s => again (l ++ [a]) s
  else done l s
theorem phrasePass_iff (W : XWorld σ O) (self : O) (R : Out σ O β) (l : List O) (s : σ) (again done : List O → σ → Prop) :
    PhrasePass W self R l s again done ↔ Then (phrasePass W self l s) R (onward again done) := by
  simp only [phrasePass, PhrasePass, then_bind, then_ite, then_pure, onward_inl, onward_inr, posCmp_iff, curInAttr_iff, isCh_iff, adv_iff, comment_iff]
end

def getphraselistP (fuel : Nat) : Fn Gp.One := fun W self => do
  let l ← whileX (phrasePass W self) fuel []
  return W.list l
/-- Passes (`PhrasePass`) from an empty list on; the result is the list of what they gathered. -/
def GetphraselistSteps (fuel : Nat) : Steps Gp.One := fun W self s R =>
  LoopThen (PhrasePass W self R) R (fun l s => R = (.ok (W.list l), s)) fuel [] s

theorem getphraselist_exact (fuel : Nat) : Exact (GetphraselistSteps fuel) (getphraselistP fuel) := Fixes.exact fun σ O W self s R => by
  rw [← then_last (getphraselistP fuel W self s) R]
  simp only [getphraselistP, GetphraselistSteps, then_bind]
  refine Iff.trans (loop_iff (fun v => v) (pass := phrasePass W self) (fun v s again => phrasePass_iff W self R v s again _) fuel [] s) (then_congr fun l s => ?_)
  simp only [then_pure]

end PyLean.TextLibs.Em
