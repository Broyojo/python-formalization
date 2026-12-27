import PyLean.TextLibs.Ck.Morsel

/-! `BaseCookie` and `SimpleCookie` of Lib/http/cookies.py, 3.15.2, over arbitrary objects. -/

namespace PyLean.TextLibs.Ck

open PyLean PyLean.JsonMod PyLean.JsonMod.Any PyLean.TextLibs.Gp
open PyLean.JsonMod.DecObj (JM Exn Out Then raise lift bind_run pure_run raise_run ite_run)

/-! ### `value_decode` and `value_encode`, :495-511 and :647-652 -/

def baDecodeP : Fn Two := fun W (_, val) => pure (W.tuple [val, val])
/-- The tuple `(val, val)`; nothing runs. -/
def BaDecodeSteps : Steps Two := fun W a s R => R = (.ok (W.tuple [a.2, a.2]), s)
theorem baDecode_exact : Exact BaDecodeSteps baDecodeP := Fixes.exact fun _ _ _ _ _ _ => Iff.rfl

def baEncodeP : Fn Two := fun W (_, val) => do
  let t ← g W "str" [val]
  return W.tuple [t, t]
/-- `str(val)` is made once; the result is the tuple with it twice. -/
def BaEncodeSteps : Steps Two := fun W a s R => Then (W.call (W.glob "str") [a.2] s) R fun t s => R = (.ok (W.tuple [t, t]), s)
theorem baEncode_exact : Exact BaEncodeSteps baEncodeP := Fixes.exact fun σ O W a s R => by
  rw [← then_last (baEncodeP W a s) R]
  simp only [baEncodeP, BaEncodeSteps, then_bind, then_pure, g]

def siDecodeP : Fn Two := fun W (_, val) => do
  let t ← g W "_unquote" [val]
  return W.tuple [t, val]
/-- The tuple `(_unquote(val), val)`. -/
def SiDecodeSteps : Steps Two := fun W a s R => Then (W.call (W.glob "_unquote") [a.2] s) R fun t s => R = (.ok (W.tuple [t, a.2]), s)
theorem siDecode_exact : Exact SiDecodeSteps siDecodeP := Fixes.exact fun σ O W a s R => by
  rw [← then_last (siDecodeP W a s) R]
  simp only [siDecodeP, SiDecodeSteps, then_bind, then_pure, g]

def siEncodeP : Fn Two := fun W (_, val) => do
  let t ← g W "str" [val]
  let q ← g W "_quote" [t]
  return W.tuple [t, q]
/-- `t = str(val)`, then the tuple `(t, _quote(t))`. -/
def SiEncodeSteps : Steps Two := fun W a s R =>
  Then (W.call (W.glob "str") [a.2] s) R fun t s => Then (W.call (W.glob "_quote") [t] s) R fun q s => R = (.ok (W.tuple [t, q]), s)
theorem siEncode_exact : Exact SiEncodeSteps siEncodeP := Fixes.exact fun σ O W a s R => by
  rw [← then_last (siEncodeP W a s) R]
  simp only [siEncodeP, SiEncodeSteps, then_bind, then_pure, g]

/-! ### `__init__`, `__set`, `__setitem__`, :513-530 -/

def baInitP : Fn Two := fun W (self, input) => do
  if ← W.truth input then
    let _ ← W.op (.meth "load") [self, input]
    return W.none
  else return W.none
/-- `self.load(input)` if `input` is true, else nothing; the result is None. -/
def BaInitSteps : Steps Two := fun W a s R =>
  Then (W.truth a.2 s) R fun t s => if t then Then (W.op (.meth "load") [a.1, a.2] s) R fun _ s => R = (.ok W.none, s) else R = (.ok W.none, s)
theorem baInit_exact : Exact BaInitSteps baInitP := Fixes.exact fun σ O W a s R => by
  rw [← then_last (baInitP W a s) R]
  simp only [baInitP, BaInitSteps, then_bind, then_ite, then_pure]

def baSetP : Fn Four := fun W (self, key, real, coded) => do
  let get ← W.getattr self "get"
  let new ← g W "Morsel" []
  let m ← W.call get [key, new]
  let _ ← W.op (.meth "set") [m, key, real, coded]
  let _ ← g W "dict.__setitem__" [self, key, m]
  return W.none
/-- `M = self.get(key, Morsel())`, a new morsel made in every case; `M.set(key, real_value, coded_value)`; only if that raises nothing
`dict.__setitem__(self, key, M)`; None. -/
def BaSetSteps : Steps Four := fun W a s R =>
  let self := a.1; let key := a.2.1
  Then (W.getattr self "get" s) R fun get s => Then (W.call (W.glob "Morsel") [] s) R fun new s => Then (W.call get [key, new] s) R fun M s =>
  Then (W.op (.meth "set") [M, key, a.2.2.1, a.2.2.2] s) R fun _ s => Then (W.call (W.glob "dict.__setitem__") [self, key, M] s) R fun _ s =>
  R = (.ok W.none, s)
theorem baSet_exact : Exact BaSetSteps baSetP := Fixes.exact fun σ O W a s R => by
  rw [← then_last (baSetP W a s) R]
  simp only [baSetP, BaSetSteps, then_bind, then_pure, g]

def baSetitemP : Fn Three := fun W (self, key, value) => do
  if ← W.isinst value "Morsel" then
    let _ ← g W "dict.__setitem__" [self, key, value]
    return W.none
  else
    let (r, c) ← W.unpack2 (← W.op (.meth "value_encode") [self, value])
    let _ ← W.op (.meth "_BaseCookie__set") [self, key, r, c]
    return W.none
/-- A `Morsel` is stored as it is, with `dict.__setitem__` and without a look at the key. Anything else goes through
`rval, cval = self.value_encode(value)` and `self.__set(key, rval, cval)`. The result is None. -/
def BaSetitemSteps : Steps Three := fun W a s R =>
  let self := a.1; let key := a.2.1; let value := a.2.2
  Then (W.isinst value "Morsel" s) R fun morsel s =>
  if morsel then Then (W.call (W.glob "dict.__setitem__") [self, key, value] s) R fun _ s => R = (.ok W.none, s)
  else Then (W.op (.meth "value_encode") [self, value] s) R fun p s => Then (W.unpack2 p s) R fun rc s =>
    Then (W.op (.meth "_BaseCookie__set") [self, key, rc.1, rc.2] s) R fun _ s => R = (.ok W.none, s)
theorem baSetitem_exact : Exact BaSetitemSteps baSetitemP := Fixes.exact fun σ O W a s R => by
  rw [← then_last (baSetitemP W a s) R]
  simp only [baSetitemP, BaSetitemSteps, then_bind, then_ite, then_pure, g]

/-! ### `output`, `__repr__` and `js_output`, :532-563 -/

section
variable {σ O β : Type}
/-- `iter(sorted(self.items()))`. -/
def sortedItems (W : XWorld σ O) (self : O) : JM σ O O := do
  let l ← g W "sorted" [← W.op (.meth "items") [self]]
  W.op .iter [l]
/-- The next steps make `iter(sorted(self.items()))`. -/
def SortedThen (W : XWorld σ O) (self : O) (R : Out σ O β) (k : O → σ → Prop) (s : σ) : Prop :=
  Then (W.op (.meth "items") [self] s) R fun items s => Then (W.call (W.glob "sorted") [items] s) R fun l s => Then (W.op .iter [l] s) R k
theorem sorted_iff (W : XWorld σ O) (self : O) (R : Out σ O β) (k : O → σ → Prop) (s : σ) :
    Then (sortedItems W self s) R k ↔ SortedThen W self R k s := by
  simp only [sortedItems, SortedThen, then_bind, g]
end

def baOutputP (n : Nat) : Fn Four := fun W (self, attrs, header, sep) => do
  let it ← sortedItems W self
  let result ← forX W it (fun result item => do
    let (_, value) ← W.unpack2 item
    let t ← W.op (.meth "output") [value, attrs, header]
    if ← ctlB W [t] then raise (W.exc "CookieError" (cs ctlText)) else return result ++ [t]) n []
  W.op (.meth "join") [sep, W.list result]
/-- The items `(key, value)` of `sorted(self.items())` are met in turn: `t = value.output(attrs, header)`, and
`CookieError("Control characters are not allowed in cookies")` at the first with `_has_control_character(t)`. At the end the result is
`sep.join` of the texts in this order. -/
def BaOutputSteps (n : Nat) : Steps Four := fun W a s R =>
  SortedThen W a.1 R (fun it s => ForThen W it R (fun texts item s again => Then (W.unpack2 item s) R fun kv s =>
      Then (W.op (.meth "output") [kv.2, a.2.1, a.2.2.1] s) R fun t s => Then (ctlB W [t] s) R fun bad s =>
      if bad then R = (.error (W.exc "CookieError" (cs "Control characters are not allowed in cookies")), s) else again (texts ++ [t]) s)
    (fun texts s => R = W.op (.meth "join") [a.2.2.2, W.list texts] s) n [] s) s
theorem baOutput_exact (n : Nat) : Exact (BaOutputSteps n) (baOutputP n) := Fixes.exact fun σ O W a s R => by
  rw [← then_last (baOutputP n W a s) R]
  simp only [baOutputP, BaOutputSteps, then_bind, sorted_iff]
  simp only [then_last]
  unfold SortedThen
  refine then_congr fun _ s => then_congr fun _ s => then_congr fun it s => for_iff (fun b y s again => ?_) _ n [] s
  simp only [then_bind, then_ite, then_pure, then_raise, ctlText]

def baReprP (n : Nat) : Fn Gp.One := fun W self => do
  let it ← sortedItems W self
  let l ← forX W it (fun l item => do
    let (key, value) ← W.unpack2 item
    let k ← strF W key
    let v ← W.getattr value "value"
    let r ← strF W (← W.prim "repr" [v])
    return l ++ [W.str (k ++ cs "=" ++ r)]) n []
  let c ← W.getattr self "__class__"
  let c ← strF W (← W.getattr c "__name__")
  let t ← strF W (← g W "_spacejoin" [W.list l])
  return W.str (cs "<" ++ c ++ cs ": " ++ t ++ cs ">")
/-- For each item `(key, value)` of `sorted(self.items())` there is the text `'%s=%s' % (key, repr(value.value))`; the result is
`'<%s: %s>' % (self.__class__.__name__, ' '.join(texts))`. -/
def BaReprSteps (n : Nat) : Steps Gp.One := fun W self s R =>
  SortedThen W self R (fun it s => ForThen W it R (fun texts item s again => Then (W.unpack2 item s) R fun kv s =>
      Then (strF W kv.1 s) R fun k s => Then (W.getattr kv.2 "value" s) R fun v s => Then (W.prim "repr" [v] s) R fun r s =>
      Then (strF W r s) R fun r s => again (texts ++ [W.str (k ++ cs "=" ++ r)]) s)
    (fun texts s => Then (W.getattr self "__class__" s) R fun c s => Then (W.getattr c "__name__" s) R fun name s =>
      Then (strF W name s) R fun c s => Then (W.call (W.glob "_spacejoin") [W.list texts] s) R fun t s => Then (strF W t s) R fun t s =>
      R = (.ok (W.str (cs "<" ++ c ++ cs ": " ++ t ++ cs ">")), s)) n [] s) s
theorem baRepr_exact (n : Nat) : Exact (BaReprSteps n) (baReprP n) := Fixes.exact fun σ O W a s R => by
  rw [← then_last (baReprP n W a s) R]
  simp only [baReprP, BaReprSteps, then_bind, then_pure, sorted_iff, g]
  unfold SortedThen
  refine then_congr fun _ s => then_congr fun _ s => then_congr fun it s => for_iff (fun b y s again => ?_) _ n [] s
  simp only [then_bind, then_pure]

def baJsP (n : Nat) : Fn Two := fun W (self, attrs) => do
  let _ ← deprecated W "http.cookies.BaseCookie.js_output"
  let it ← sortedItems W self
  let l ← forX W it (fun l item => do
    let (_, value) ← W.unpack2 item
    return l ++ [← W.op (.meth "_js_output") [value, attrs]]) n []
  g W "_nulljoin" [W.list l]
/-- The deprecation warning first; then `value._js_output(attrs)` for the values of `sorted(self.items())` in turn, joined without anything
between them. -/
def BaJsSteps (n : Nat) : Steps Two := fun W a s R =>
  Then (W.op .add [W.glob "warnings._DEPRECATED_MSG", W.str (cs "; use output() instead")] s) R fun m s =>
  Then (W.call (W.glob "warnings._deprecated") [W.str (cs "http.cookies.BaseCookie.js_output"), m, W.tuple [W.int 3, W.int 19]] s) R fun _ s =>
  SortedThen W a.1 R (fun it s => ForThen W it R (fun texts item s again => Then (W.unpack2 item s) R fun kv s =>
      Then (W.op (.meth "_js_output") [kv.2, a.2] s) R fun t s => again (texts ++ [t]) s)
    (fun texts s => R = W.call (W.glob "_nulljoin") [W.list texts] s) n [] s) s
theorem baJs_exact (n : Nat) : Exact (BaJsSteps n) (baJsP n) := Fixes.exact fun σ O W a s R => by
  rw [← then_last (baJsP n W a s) R]
  simp only [baJsP, BaJsSteps, then_bind, sorted_iff, deprecated, g]
  simp only [then_last]
  unfold SortedThen
  refine then_congr fun _ s => then_congr fun _ s => then_congr fun _ s => then_congr fun _ s => then_congr fun it s =>
    for_iff (fun b y s again => ?_) _ n [] s
  simp only [then_bind, then_pure]

/-! ### `load`, :565-577 -/

def baLoadP (n : Nat) : Fn Two := fun W (self, raw) => do
  if ← W.isinst raw "str" then
    let _ ← W.op (.meth "_BaseCookie__parse_string") [self, raw]
    return W.none
  else
    let it ← W.op .iter [← W.op (.meth "items") [raw]]
    let _ ← forX W it (fun (_ : Unit) item => do
      let (key, value) ← W.unpack2 item
      let _ ← W.prim "setitem" [self, key, value]
      return ()) n ()
    return W.none
/-- A `str` goes to `self.__parse_string`. For anything else `self[key] = value` for the items of `rawdata.items()` in turn: what was set
before an exception stays. The result is None. -/
def BaLoadSteps (n : Nat) : Steps Two := fun W a s R =>
  Then (W.isinst a.2 "str" s) R fun text s =>
  if text then Then (W.op (.meth "_BaseCookie__parse_string") [a.1, a.2] s) R fun _ s => R = (.ok W.none, s)
  else Then (W.op (.meth "items") [a.2] s) R fun items s => Then (W.op .iter [items] s) R fun it s =>
    ForThen W it R (fun (_ : Unit) item s again => Then (W.unpack2 item s) R fun kv s => Then (W.prim "setitem" [a.1, kv.1, kv.2] s) R fun _ s => again () s)
      (fun _ s => R = (.ok W.none, s)) n () s
theorem baLoad_exact (n : Nat) : Exact (BaLoadSteps n) (baLoadP n) := Fixes.exact fun σ O W a s R => by
  rw [← then_last (baLoadP n W a s) R]
  simp only [baLoadP, BaLoadSteps, then_bind, then_ite, then_pure]
  refine then_congr fun _ s => ite_iff Iff.rfl (then_congr fun _ s => then_congr fun it s => for_iff (fun b y s again => ?_) _ n () s)
  simp only [then_bind, then_pure]

/-! ### `__parse_string`, :579-637 -/

/-- A line of `parsed_items`: `(TYPE_ATTRIBUTE, key, value)` or `(TYPE_KEYVALUE, key, value)`. -/
inductive Item (O : Type) where
  | attr (key value : O)
  | pair (key value : O)

/-- The variables of the first loop. -/
structure PV (O : Type) where
  i : O
  items : List (Item O) := []
  seen : Bool := false

section
variable {σ O β : Type}

/-- `0 <= i < n`. -/
def inText (W : XWorld σ O) (i n : O) : JM σ O Bool := do if ← cmpB W "<=" (W.int 0) i then cmpB W "<" i n else return false
/-- `key.lower() in Morsel.a`. -/
def lowerIn (W : XWorld σ O) (key : O) (a : String) : JM σ O Bool := do
  let k ← W.op (.meth "lower") [key]
  inB W k (← W.getattr (W.glob "Morsel") a)

/-- A pass of the first loop. It ends the loop with the lines, or with `none` for `return`. -/
def parsePass (W : XWorld σ O) (self str patt n : O) (v : PV O) : JM σ O (PV O ⊕ Option (List (Item O))) := do
  if ← inText W v.i n then
    let m ← W.op (.meth "match") [patt, str, v.i]
    if ← W.truth m then
      let key ← W.op (.meth "group") [m, W.str (cs "key")]
      let value ← W.op (.meth "group") [m, W.str (cs "val")]
      let i ← W.op (.meth "end") [m, W.int 0]
      if ← eqX W (← W.op .item [key, W.int 0]) (W.str (cs "$")) then
        if v.seen then
          let k ← W.op .slice [key, W.int 1, W.none]
          return .inl { v with i, items := v.items ++ [.attr k value] }
        else return .inl { v with i }
      else if ← lowerIn W key "_reserved" then
        if v.seen then
          if W.isNone value then
            if ← lowerIn W key "_flags" then return .inl { v with i, items := v.items ++ [.attr key (W.bool true)] }
            else return .inr none
          else
            let u ← g W "_unquote" [value]
            return .inl { v with i, items := v.items ++ [.attr key u] }
        else return .inr none
      else if W.isNone value then return .inr none
      else
        let d ← W.op (.meth "value_decode") [self, value]
        return .inl { i, items := v.items ++ [.pair key d], seen := true }
    else return .inr (some v.items)
  else return .inr (some v.items)

/-- The second loop, with the current morsel `m`. -/
def applyItems (W : XWorld σ O) (self : O) : List (Item O) → O → JM σ O O
  | [], _ => pure W.none
  | .attr k v :: l, m =>
    if W.isNone m then raise (W.exc "AssertionError" []) else do
    let _ ← W.prim "setitem" [m, k, v]
    applyItems W self l m
  | .pair k v :: l, _ => do
    let (r, c) ← W.unpack2 v
    let _ ← W.op (.meth "_BaseCookie__set") [self, k, r, c]
    applyItems W self l (← W.op .item [self, k])

/-- The lines are applied in turn: `M[key] = value` for an attribute, where `M` is the morsel of the last pair (`AssertionError` if it is
None); for a pair `rval, cval = value`, `self.__set(key, rval, cval)`, `M = self[key]`. The result is None. -/
def ApplyThen (W : XWorld σ O) (self : O) (R : Out σ O O) : List (Item O) → O → σ → Prop
  | [], _, s => R = (.ok W.none, s)
  | .attr k v :: l, m, s =>
    if W.isNone m then R = (.error (W.exc "AssertionError" []), s) else Then (W.prim "setitem" [m, k, v] s) R fun _ s => ApplyThen W self R l m s
  | .pair k v :: l, _, s => Then (W.unpack2 v s) R fun rc s => Then (W.op (.meth "_BaseCookie__set") [self, k, rc.1, rc.2] s) R fun _ s =>
    Then (W.op .item [self, k] s) R (ApplyThen W self R l)

theorem apply_iff (W : XWorld σ O) (self : O) (R : Out σ O O) : ∀ (l : List (Item O)) (m : O) (s : σ),
    ApplyThen W self R l m s ↔ Then (applyItems W self l m s) R fun a s => R = (.ok a, s)
  | [], m, s => by simp only [ApplyThen, applyItems, then_pure]
  | .attr k v :: l, m, s => by simp only [ApplyThen, applyItems, then_bind, then_ite, then_raise, apply_iff W self R l]
  | .pair k v :: l, m, s => by
    simp only [ApplyThen, applyItems, then_bind]
    refine then_congr fun _ s => then_congr fun _ s => then_congr fun m s => apply_iff W self R l m s

/-- What a match does. `again` is the next pass from the end `i` of the match, with the lines and whether a pair was seen; `invalid` is `return`. -/
def MatchThen (W : XWorld σ O) (self : O) (R : Out σ O β) (items : List (Item O)) (seen : Bool) (key value : O)
    (again : List (Item O) → Bool → σ → Prop) (invalid : σ → Prop) (s : σ) : Prop :=
  Then (W.op .item [key, W.int 0] s) R fun c s => Then (eqX W c (W.str (cs "$")) s) R fun dollar s =>
  if dollar then
    if seen then Then (W.op .slice [key, W.int 1, W.none] s) R fun k s => again (items ++ [.attr k value]) true s else again items false s
  else Then (lowerIn W key "_reserved" s) R fun reserved s =>
  if reserved then
    if seen then
      if W.isNone value then Then (lowerIn W key "_flags" s) R fun flag s =>
        if flag then again (items ++ [.attr key (W.bool true)]) true s else invalid s
      else Then (W.call (W.glob "_unquote") [value] s) R fun u s => again (items ++ [.attr key u]) true s
    else invalid s
  else if W.isNone value then invalid s
  else Then (W.op (.meth "value_decode") [self, value] s) R fun d s => again (items ++ [.pair key d]) true s
end

def baParseP (fuel : Nat) : Fn Three := fun W (self, str, patt) => do
  let n ← g W "len" [str]
  match ← whileX (parsePass W self str patt n) fuel { i := W.int 0 } with
  | none => return W.none
  | some items => applyItems W self items W.none

/-- `n = len(str)`, `i = 0`. While `0 <= i < n`: `match = patt.match(str, i)`; the loop ends if it is false; else `key` and `value` are its
groups `'key'` and `'val'` and `i` its end. A key that begins with `$` is an attribute, without the `$` and with the value as it is, and is
ignored before the first pair. One of `Morsel._reserved` (lower case) is an attribute with the unquoted value, or True without a value if it
is in `Morsel._flags`. Any other one is a pair with `self.value_decode(value)`. Without anything being set the function returns at a
reserved key before the first pair, at one without a value that is no flag, and at a pair without a value. After the loop, also if it ended
at a text that does not match, the lines are applied (ApplyThen). -/
def BaParseSteps (fuel : Nat) : Steps Three := fun W a s R =>
  let self := a.1; let str := a.2.1; let patt := a.2.2
  Then (W.call (W.glob "len") [str] s) R fun n s =>
  LoopThen (fun (v : PV _) s again done =>
      Then (inText W v.i n s) R fun more s => if more then
        Then (W.op (.meth "match") [patt, str, v.i] s) R fun m s => Then (W.truth m s) R fun t s => if t then
          Then (W.op (.meth "group") [m, W.str (cs "key")] s) R fun key s => Then (W.op (.meth "group") [m, W.str (cs "val")] s) R fun value s =>
          Then (W.op (.meth "end") [m, W.int 0] s) R fun i s =>
          MatchThen W self R v.items v.seen key value (fun items seen => again { i, items, seen }) (done none) s
        else done (some v.items) s
      else done (some v.items) s)
    R (fun r s => match r with | none => R = (.ok W.none, s) | some items => ApplyThen W self R items W.none s) fuel { i := W.int 0 } s

theorem baParse_exact (fuel : Nat) : Exact (BaParseSteps fuel) (baParseP fuel) := Fixes.exact fun σ O W a s R => by
  rw [← then_last (baParseP fuel W a s) R]
  simp only [baParseP, BaParseSteps, then_bind, g]
  refine then_congr fun n s => ?_
  refine Iff.trans (loop_iff (fun v => v) (pass := parsePass W a.1 a.2.1 a.2.2 n) (fun v s again => ?_) fuel { i := W.int 0 } s) (then_congr fun r s => ?_)
  · obtain ⟨i, items, seen⟩ := v
    cases seen <;>
    simp only [parsePass, MatchThen, then_bind, then_ite, then_pure, onward_inl, onward_inr, g, Bool.false_eq_true, ite_false, ite_true]
  · cases r with
    | none => simp only [then_pure]
    | some items => simp only [apply_iff]

end PyLean.TextLibs.Ck
