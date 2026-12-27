import PyLean.TextLibs.Ck.Base

/-!
`Morsel` of Lib/http/cookies.py, 3.15.2, over arbitrary objects. The functions of the module (`_has_control_character`, `_is_legal_key`,
`_quote`, `_getdate`), `dict`'s own methods and `Morsel()` are calls of globals; the bodies of the first ones are in Base.lean.
`"{}"` and `"setitem"` are a new empty dict and `a[b] = c`; `"%"` is a format, `"repr"` is `repr`.
-/

namespace PyLean.TextLibs.Ck

open PyLean PyLean.JsonMod PyLean.JsonMod.Any PyLean.TextLibs.Gp
open PyLean.JsonMod.DecObj (JM Exn Out Then raise lift bind_run pure_run raise_run ite_run)

section
variable {σ O α β : Type}

/-- `key in self._reserved` as a condition: the attribute, `__contains__`, the truth. -/
def reservedB (W : XWorld σ O) (self key : O) : JM σ O Bool := do inB W key (← W.getattr self "_reserved")
/-- `if _has_control_character(vals)`. -/
def ctlB (W : XWorld σ O) (vals : List O) : JM σ O Bool := do W.truth (← g W "_has_control_character" vals)

def ctlText : String := "Control characters are not allowed in cookies"
end

/-! ### `__init__`, :284-289 -/

def moInitP : Fn Gp.One := fun W self => do
  W.setattr self "_key" W.none
  W.setattr self "_value" W.none
  W.setattr self "_coded_value" W.none
  let d ← W.getattr self "_reserved_defaults"
  let _ ← g W "dict.update" [self, d]
  return W.none

/-- `_key`, `_value` and `_coded_value` are set to None, in this order; then `dict.update(self, self._reserved_defaults)`; the result is None. -/
def MoInitSteps : Steps Gp.One := fun W self s R =>
  Then (W.setattr self "_key" W.none s) R fun _ s => Then (W.setattr self "_value" W.none s) R fun _ s =>
  Then (W.setattr self "_coded_value" W.none s) R fun _ s => Then (W.getattr self "_reserved_defaults" s) R fun d s =>
  Then (W.call (W.glob "dict.update") [self, d] s) R fun _ s => R = (.ok W.none, s)

theorem moInit_exact : Exact MoInitSteps moInitP := Fixes.exact fun σ O W a s R => by
  rw [← then_last (moInitP W a s) R]
  simp only [moInitP, MoInitSteps, then_bind, then_pure, g]

/-! ### `__setitem__` and `setdefault`, :303-317 -/

def moSetitemP : Fn Three := fun W (self, k, v) => do
  let k ← W.op (.meth "lower") [k]
  if ← reservedB W self k then
    if ← ctlB W [k, v] then
      cookieErr W (cs "Control characters are not allowed in cookies") [k, v]
    else
      let _ ← g W "dict.__setitem__" [self, k, v]
      return W.none
  else cookieErr W (cs "Invalid attribute") [k]

/-- `K = K.lower()`. If `K` is not in `self._reserved`: `CookieError("Invalid attribute %r" % (K,))`. Else, if `_has_control_character(K, V)`
is true, `CookieError(f"Control characters are not allowed in cookies {K!r} {V!r}")`. Else `dict.__setitem__(self, K, V)`, and None. -/
def MoSetitemSteps : Steps Three := fun W a s R =>
  let self := a.1; let V := a.2.2
  Then (W.op (.meth "lower") [a.2.1] s) R fun K s => Then (reservedB W self K s) R fun reserved s =>
  if reserved then
    Then (ctlB W [K, V] s) R fun bad s =>
    if bad then ErrIs W (cs "Control characters are not allowed in cookies") [K, V] s R
    else Then (W.call (W.glob "dict.__setitem__") [self, K, V] s) R fun _ s => R = (.ok W.none, s)
  else ErrIs W (cs "Invalid attribute") [K] s R

theorem moSetitem_exact : Exact MoSetitemSteps moSetitemP := Fixes.exact fun σ O W a s R => by
  rw [← then_last (moSetitemP W a s) R]
  simp only [moSetitemP, MoSetitemSteps, then_bind, then_ite, then_pure, then_raise, err_iff, g]

def moSetdefaultP : Fn Three := fun W (self, key, val) => do
  let key ← W.op (.meth "lower") [key]
  if ← reservedB W self key then
    if ← ctlB W [key, val] then cookieErr W (cs "Control characters are not allowed in cookies") [key, val]
    else g W "dict.setdefault" [self, key, val]
  else cookieErr W (cs "Invalid attribute") [key]

/-- The checks of `__setitem__`, with the same two errors, then the result of `dict.setdefault(self, key, val)`. -/
def MoSetdefaultSteps : Steps Three := fun W a s R =>
  let self := a.1; let val := a.2.2
  Then (W.op (.meth "lower") [a.2.1] s) R fun key s => Then (reservedB W self key s) R fun reserved s =>
  if reserved then
    Then (ctlB W [key, val] s) R fun bad s =>
    if bad then ErrIs W (cs "Control characters are not allowed in cookies") [key, val] s R
    else R = W.call (W.glob "dict.setdefault") [self, key, val] s
  else ErrIs W (cs "Invalid attribute") [key] s R

theorem moSetdefault_exact : Exact MoSetdefaultSteps moSetdefaultP := Fixes.exact fun σ O W a s R => by
  rw [← then_last (moSetdefaultP W a s) R]
  simp only [moSetdefaultP, MoSetdefaultSteps, then_bind, then_ite, err_iff, g]
  simp only [then_last]

/-! ### `__eq__`, :319-325 -/

section
variable {σ O : Type}
/-- `r and (self.k == morsel.k and ...)` for the attributes `ks`. -/
def andEqs (W : XWorld σ O) (self morsel : O) : List String → O → JM σ O O
  | [], r => pure r
  | k :: ks, r => do
    if ← W.truth r then
      let a ← W.getattr self k
      let b ← W.getattr morsel k
      andEqs W self morsel ks (← W.op .eq [a, b])
    else return r

/-- The result so far is the outcome if it is false or nothing is left; else the next attribute of both is compared. -/
def AndSteps (W : XWorld σ O) (self morsel : O) (R : Out σ O O) : List String → O → σ → Prop
  | [], r, s => R = (.ok r, s)
  | k :: ks, r, s => Then (W.truth r s) R fun t s =>
    if t then Then (W.getattr self k s) R fun a s => Then (W.getattr morsel k s) R fun b s => Then (W.op .eq [a, b] s) R fun r s =>
      AndSteps W self morsel R ks r s
    else R = (.ok r, s)

theorem and_iff (W : XWorld σ O) (self morsel : O) (R : Out σ O O) : ∀ (ks : List String) (r : O) (s : σ),
    AndSteps W self morsel R ks r s ↔ Then (andEqs W self morsel ks r s) R fun a s => R = (.ok a, s)
  | [], r, s => by simp only [AndSteps, andEqs, then_pure]
  | k :: ks, r, s => by simp only [AndSteps, andEqs, then_bind, then_ite, then_pure, and_iff W self morsel R ks]
end

def moEqP : Fn Two := fun W (self, morsel) => do
  if ← W.isinst morsel "Morsel" then
    let r ← g W "dict.__eq__" [self, morsel]
    andEqs W self morsel ["_value", "_key", "_coded_value"] r
  else return W.glob "NotImplemented"

/-- NotImplemented for something that is no `Morsel`. Else `dict.__eq__(self, morsel)`, and while the result is true the comparison of
`_value`, of `_key` and of `_coded_value`, `self` on the left; the last result is given as it is. -/
def MoEqSteps : Steps Two := fun W a s R =>
  Then (W.isinst a.2 "Morsel" s) R fun m s =>
  if m then Then (W.call (W.glob "dict.__eq__") [a.1, a.2] s) R fun r s => AndSteps W a.1 a.2 R ["_value", "_key", "_coded_value"] r s
  else R = (.ok (W.glob "NotImplemented"), s)

theorem moEq_exact : Exact MoEqSteps moEqP := Fixes.exact fun σ O W a s R => by
  rw [← then_last (moEqP W a s) R]
  simp only [moEqP, MoEqSteps, then_bind, then_ite, then_pure, g, and_iff]

/-! ### `copy`, :329-333 -/

def moCopyP : Fn Gp.One := fun W self => do
  let m ← g W "Morsel" []
  let _ ← g W "dict.update" [m, self]
  let d ← W.getattr m "__dict__"
  let u ← W.getattr d "update"
  let e ← W.getattr self "__dict__"
  let _ ← W.call u [e]
  return m

/-- `m = Morsel()`, `dict.update(m, self)`, `m.__dict__.update(self.__dict__)`; the result is `m`. -/
def MoCopySteps : Steps Gp.One := fun W self s R =>
  Then (W.call (W.glob "Morsel") [] s) R fun m s => Then (W.call (W.glob "dict.update") [m, self] s) R fun _ s =>
  Then (W.getattr m "__dict__" s) R fun d s => Then (W.getattr d "update" s) R fun update s =>
  Then (W.getattr self "__dict__" s) R fun e s => Then (W.call update [e] s) R fun _ s => R = (.ok m, s)

theorem moCopy_exact : Exact MoCopySteps moCopyP := Fixes.exact fun σ O W a s R => by
  rw [← then_last (moCopyP W a s) R]
  simp only [moCopyP, MoCopySteps, then_bind, then_pure, g]

/-! ### `update` and `__ior__`, :335-349 -/

section
variable {σ O : Type}
def moUpdatePass (W : XWorld σ O) (self data : O) (_ : Unit) (item : O) : JM σ O Unit := do
  let (key, val) ← W.unpack2 item
  let key ← W.op (.meth "lower") [key]
  if ← reservedB W self key then
    if ← ctlB W [key, val] then
      cookieErr W (cs "Control characters are not allowed in cookies") [key, val]
    else
      let _ ← W.prim "setitem" [data, key, val]
      return ()
  else cookieErr W (cs "Invalid attribute") [key]
end

def moUpdateP (n : Nat) : Fn Two := fun W (self, values) => do
  let data ← W.prim "{}" []
  let d ← g W "dict" [values]
  let it ← W.op .iter [← W.op (.meth "items") [d]]
  let _ ← forX W it (moUpdatePass W self data) n ()
  let _ ← g W "dict.update" [self, data]
  return W.none

/-- `data = {}`. The items `(key, val)` of `dict(values).items()` are met in turn: `key = key.lower()`, the two checks of `__setitem__` with
their errors, `data[key] = val`. Only after the last one `dict.update(self, data)`: an item that is refused leaves `self` as it was. -/
def MoUpdateSteps (n : Nat) : Steps Two := fun W a s R =>
  let self := a.1
  Then (W.prim "{}" [] s) R fun data s => Then (W.call (W.glob "dict") [a.2] s) R fun d s => Then (W.op (.meth "items") [d] s) R fun items s =>
  Then (W.op .iter [items] s) R fun it s =>
  ForThen W it R (fun (_ : Unit) item s again => Then (W.unpack2 item s) R fun kv s => Then (W.op (.meth "lower") [kv.1] s) R fun key s =>
      Then (reservedB W self key s) R fun reserved s =>
      if reserved then
        Then (ctlB W [key, kv.2] s) R fun bad s =>
        if bad then ErrIs W (cs "Control characters are not allowed in cookies") [key, kv.2] s R
        else Then (W.prim "setitem" [data, key, kv.2] s) R fun _ s => again () s
      else ErrIs W (cs "Invalid attribute") [key] s R)
    (fun _ s => Then (W.call (W.glob "dict.update") [self, data] s) R fun _ s => R = (.ok W.none, s)) n () s

theorem moUpdate_exact (n : Nat) : Exact (MoUpdateSteps n) (moUpdateP n) := Fixes.exact fun σ O W a s R => by
  rw [← then_last (moUpdateP n W a s) R]
  simp only [moUpdateP, MoUpdateSteps, then_bind, then_pure, g]
  refine then_congr fun data s => then_congr fun d s => then_congr fun items s => then_congr fun it s => ?_
  refine for_iff (fun b y s again => ?_) _ n () s
  simp only [moUpdatePass, then_bind, then_ite, then_pure, then_raise, err_iff]

def moIorP : Fn Two := fun W (self, values) => do
  let _ ← W.op (.meth "update") [self, values]
  return self

/-- `self.update(values)`; the result is `self`. -/
def MoIorSteps : Steps Two := fun W a s R => Then (W.op (.meth "update") [a.1, a.2] s) R fun _ s => R = (.ok a.1, s)

theorem moIor_exact : Exact MoIorSteps moIorP := Fixes.exact fun σ O W a s R => by
  rw [← then_last (moIorP W a s) R]
  simp only [moIorP, MoIorSteps, then_bind, then_pure]

/-! ### `isReservedKey` and `set`, :351-366 -/

def moIsReservedP : Fn Two := fun W (self, k) => do
  let k ← W.op (.meth "lower") [k]
  return W.bool (← reservedB W self k)

/-- The `bool` of `K.lower() in self._reserved`. -/
def MoIsReservedSteps : Steps Two := fun W a s R =>
  Then (W.op (.meth "lower") [a.2] s) R fun k s => Then (reservedB W a.1 k s) R fun r s => R = (.ok (W.bool r), s)

theorem moIsReserved_exact : Exact MoIsReservedSteps moIsReservedP := Fixes.exact fun σ O W a s R => by
  rw [← then_last (moIsReservedP W a s) R]
  simp only [moIsReservedP, MoIsReservedSteps, then_bind, then_pure]

def moSetP : Fn Four := fun W (self, key, val, coded) => do
  let k ← W.op (.meth "lower") [key]
  if ← reservedB W self k then cookieErr W (cs "Attempt to set a reserved key") [key]
  else if ← W.truth (← g W "_is_legal_key" [key]) then
    if ← ctlB W [key, val, coded] then cookieErr W (cs "Control characters are not allowed in cookies") [key, val, coded]
    else
      W.setattr self "_key" key
      W.setattr self "_value" val
      W.setattr self "_coded_value" coded
      return W.none
  else cookieErr W (cs "Illegal key") [key]

/-- `CookieError('Attempt to set a reserved key %r' % (key,))` if `key.lower()` is in `self._reserved`; else `CookieError('Illegal key %r' %
(key,))` if `_is_legal_key(key)` gives something false; else `CookieError("Control characters are not allowed in cookies %r %r %r" % (key,
val, coded_val))` if `_has_control_character(key, val, coded_val)`; the errors show `key` as it was given. Else `_key`, `_value` and
`_coded_value` are set, in this order, and the result is None. -/
def MoSetSteps : Steps Four := fun W a s R =>
  let self := a.1; let key := a.2.1; let val := a.2.2.1; let coded := a.2.2.2
  Then (W.op (.meth "lower") [key] s) R fun k s => Then (reservedB W self k s) R fun reserved s =>
  if reserved then ErrIs W (cs "Attempt to set a reserved key") [key] s R else
  Then (W.call (W.glob "_is_legal_key") [key] s) R fun r s => Then (W.truth r s) R fun legal s =>
  if legal then Then (ctlB W [key, val, coded] s) R fun bad s =>
    if bad then ErrIs W (cs "Control characters are not allowed in cookies") [key, val, coded] s R else
    Then (W.setattr self "_key" key s) R fun _ s => Then (W.setattr self "_value" val s) R fun _ s =>
    Then (W.setattr self "_coded_value" coded s) R fun _ s => R = (.ok W.none, s)
  else ErrIs W (cs "Illegal key") [key] s R

theorem moSet_exact : Exact MoSetSteps moSetP := Fixes.exact fun σ O W a s R => by
  rw [← then_last (moSetP W a s) R]
  simp only [moSetP, MoSetSteps, then_bind, then_ite, then_pure, err_iff, g]

/-! ### `__getstate__` and `__setstate__`, :368-384 -/

def moGetstateP : Fn Gp.One := fun W self => do
  let k ← W.getattr self "_key"
  let v ← W.getattr self "_value"
  let c ← W.getattr self "_coded_value"
  W.prim "{}" [W.str (cs "key"), k, W.str (cs "value"), v, W.str (cs "coded_value"), c]

/-- The new dict `{'key': self._key, 'value': self._value, 'coded_value': self._coded_value}`, the attributes read in this order. -/
def MoGetstateSteps : Steps Gp.One := fun W self s R =>
  Then (W.getattr self "_key" s) R fun k s => Then (W.getattr self "_value" s) R fun v s => Then (W.getattr self "_coded_value" s) R fun c s =>
  R = W.prim "{}" [W.str (cs "key"), k, W.str (cs "value"), v, W.str (cs "coded_value"), c] s

theorem moGetstate_exact : Exact MoGetstateSteps moGetstateP := Fixes.exact fun σ O W a s R => by
  rw [← then_last (moGetstateP W a s) R]
  simp only [moGetstateP, MoGetstateSteps, then_bind]
  simp only [then_last]

def moSetstateP : Fn Two := fun W (self, state) => do
  let k ← W.op .item [state, W.str (cs "key")]
  let v ← W.op .item [state, W.str (cs "value")]
  let c ← W.op .item [state, W.str (cs "coded_value")]
  if ← ctlB W [k, v, c] then cookieErr W (cs "Control characters are not allowed in cookies") [k, v, c]
  else
    W.setattr self "_key" k
    W.setattr self "_value" v
    W.setattr self "_coded_value" c
    return W.none

/-- The items `'key'`, `'value'` and `'coded_value'` of the state are read; `CookieError(f"Control characters are not allowed in cookies
{key!r} {value!r} {coded_value!r}")` if `_has_control_character` of the three; else the three attributes are set, and None. The key is
not checked otherwise: neither whether it is reserved nor whether it is legal. -/
def MoSetstateSteps : Steps Two := fun W a s R =>
  let self := a.1; let state := a.2
  Then (W.op .item [state, W.str (cs "key")] s) R fun k s => Then (W.op .item [state, W.str (cs "value")] s) R fun v s =>
  Then (W.op .item [state, W.str (cs "coded_value")] s) R fun c s => Then (ctlB W [k, v, c] s) R fun bad s =>
  if bad then ErrIs W (cs "Control characters are not allowed in cookies") [k, v, c] s R
  else Then (W.setattr self "_key" k s) R fun _ s => Then (W.setattr self "_value" v s) R fun _ s =>
    Then (W.setattr self "_coded_value" c s) R fun _ s => R = (.ok W.none, s)

theorem moSetstate_exact : Exact MoSetstateSteps moSetstateP := Fixes.exact fun σ O W a s R => by
  rw [← then_last (moSetstateP W a s) R]
  simp only [moSetstateP, MoSetstateSteps, then_bind, then_ite, then_pure, err_iff]

/-! ### `output`, `__repr__`, `_js_output` and `js_output`, :386-418 -/

def moOutputP : Fn Three := fun W (self, attrs, header) => do
  let h ← strF W header
  let t ← strF W (← W.op (.meth "OutputString") [self, attrs])
  return W.str (h ++ cs " " ++ t)

/-- `"%s %s" % (header, self.OutputString(attrs))`: the text of the header first, then the call and its text. -/
def MoOutputSteps : Steps Three := fun W a s R =>
  Then (strF W a.2.2 s) R fun h s => Then (W.op (.meth "OutputString") [a.1, a.2.1] s) R fun t s => Then (strF W t s) R fun t s =>
  R = (.ok (W.str (h ++ cs " " ++ t)), s)

theorem moOutput_exact : Exact MoOutputSteps moOutputP := Fixes.exact fun σ O W a s R => by
  rw [← then_last (moOutputP W a s) R]
  simp only [moOutputP, MoOutputSteps, then_bind, then_pure]

def moReprP : Fn Gp.One := fun W self => do
  let c ← W.getattr self "__class__"
  let c ← strF W (← W.getattr c "__name__")
  let t ← strF W (← W.op (.meth "OutputString") [self])
  return W.str (cs "<" ++ c ++ cs ": " ++ t ++ cs ">")

/-- `'<%s: %s>' % (self.__class__.__name__, self.OutputString())`. -/
def MoReprSteps : Steps Gp.One := fun W self s R =>
  Then (W.getattr self "__class__" s) R fun c s => Then (W.getattr c "__name__" s) R fun name s =>
  Then (strF W name s) R fun c s => Then (W.op (.meth "OutputString") [self] s) R fun t s => Then (strF W t s) R fun t s =>
  R = (.ok (W.str (cs "<" ++ c ++ cs ": " ++ t ++ cs ">")), s)

theorem moRepr_exact : Exact MoReprSteps moReprP := Fixes.exact fun σ O W a s R => by
  rw [← then_last (moReprP W a s) R]
  simp only [moReprP, MoReprSteps, then_bind, then_pure]

/-- The text before and after the encoded cookie (:404-410). -/
def jsPre : String := "\n        <script type=\"text/javascript\">\n        <!-- begin hiding\n        document.cookie = decodeURIComponent(\""
def jsPost : String := "\");\n        // end hiding -->\n        </script>\n        "

def moJsP : Fn Two := fun W (self, attrs) => do
  let t ← W.op (.meth "OutputString") [self, attrs]
  if ← ctlB W [t] then raise (W.exc "CookieError" (cs ctlText))
  else
    let e ← g W "urllib.parse.quote" [t, W.str [], W.str (cs "utf-8")]
    return W.str (cs jsPre ++ (← strF W e) ++ cs jsPost)

/-- `t = self.OutputString(attrs)`; `CookieError("Control characters are not allowed in cookies")` if `_has_control_character(t)`; else
`urllib.parse.quote(t, safe='', encoding='utf-8')` is put into the text of the script. -/
def MoJsSteps : Steps Two := fun W a s R =>
  Then (W.op (.meth "OutputString") [a.1, a.2] s) R fun t s => Then (ctlB W [t] s) R fun bad s =>
  if bad then R = (.error (W.exc "CookieError" (cs "Control characters are not allowed in cookies")), s)
  else Then (W.call (W.glob "urllib.parse.quote") [t, W.str [], W.str (cs "utf-8")] s) R fun e s =>
    Then (strF W e s) R fun e s => R = (.ok (W.str (cs jsPre ++ e ++ cs jsPost)), s)

theorem moJs_exact : Exact MoJsSteps moJsP := Fixes.exact fun σ O W a s R => by
  rw [← then_last (moJsP W a s) R]
  simp only [moJsP, MoJsSteps, then_bind, then_ite, then_raise, then_pure, g, ctlText]

section
variable {σ O : Type}
/-- `warnings._deprecated(name, message=warnings._DEPRECATED_MSG + "; use output() instead", remove=(3, 19))`. -/
def deprecated (W : XWorld σ O) (name : String) : JM σ O O := do
  let m ← W.op .add [W.glob "warnings._DEPRECATED_MSG", W.str (cs "; use output() instead")]
  g W "warnings._deprecated" [W.str (cs name), m, W.tuple [W.int 3, W.int 19]]
end

def moJsOutputP : Fn Two := fun W (self, attrs) => do
  let _ ← deprecated W "http.cookies.Morsel.js_output"
  W.op (.meth "_js_output") [self, attrs]

/-- The warning first (its exception goes out and nothing is made), then the result of `self._js_output(attrs)`. -/
def MoJsOutputSteps : Steps Two := fun W a s R =>
  Then (W.op .add [W.glob "warnings._DEPRECATED_MSG", W.str (cs "; use output() instead")] s) R fun m s =>
  Then (W.call (W.glob "warnings._deprecated") [W.str (cs "http.cookies.Morsel.js_output"), m, W.tuple [W.int 3, W.int 19]] s) R fun _ s =>
  R = W.op (.meth "_js_output") [a.1, a.2] s

theorem moJsOutput_exact : Exact MoJsOutputSteps moJsOutputP := Fixes.exact fun σ O W a s R => by
  rw [← then_last (moJsOutputP W a s) R]
  simp only [moJsOutputP, MoJsOutputSteps, deprecated, then_bind, g]
  simp only [then_last]

/-! ### `OutputString`, :420-451 -/

section
variable {σ O : Type}
/-- `self._reserved[key]`. -/
def nameOf (W : XWorld σ O) (self key : O) : JM σ O O := do W.op .item [← W.getattr self "_reserved", key]

/-- `a and isinstance(value, C)` for a condition `a`. -/
def andIs (W : XWorld σ O) (a : JM σ O Bool) (value : O) (c : String) : JM σ O Bool := do if ← a then W.isinst value c else return false

def osPass (W : XWorld σ O) (self attrs : O) (result : List O) (item : O) : JM σ O (List O) := do
  let (key, value) ← W.unpack2 item
  if ← eqX W value (W.str []) then return result
  else if ← inB W key attrs then
    if ← andIs W (eqX W key (W.str (cs "expires"))) value "int" then
      let n ← strF W (← nameOf W self key)
      let d ← strF W (← g W "_getdate" [value])
      return result ++ [W.str (n ++ cs "=" ++ d)]
    else if ← andIs W (eqX W key (W.str (cs "max-age"))) value "int" then
      let n ← nameOf W self key
      return result ++ [← pct W "%s=%d" [n, value]]
    else if ← andIs W (eqX W key (W.str (cs "comment"))) value "str" then
      let n ← strF W (← nameOf W self key)
      let q ← strF W (← g W "_quote" [value])
      return result ++ [W.str (n ++ cs "=" ++ q)]
    else if ← inB W key (← W.getattr self "_flags") then
      if ← W.truth value then
        let n ← nameOf W self key
        return result ++ [← g W "str" [n]]
      else return result
    else
      let n ← strF W (← nameOf W self key)
      let v ← strF W value
      return result ++ [W.str (n ++ cs "=" ++ v)]
  else return result
end

def osP (n : Nat) : Fn Two := fun W (self, attrs) => do
  let k ← strF W (← W.getattr self "key")
  let c ← strF W (← W.getattr self "coded_value")
  let first := W.str (k ++ cs "=" ++ c)
  let attrs ← if W.isNone attrs then W.getattr self "_reserved" else pure attrs
  let l ← g W "sorted" [← W.op (.meth "items") [self]]
  let it ← W.op .iter [l]
  let result ← forX W it (osPass W self attrs) n [first]
  g W "_semispacejoin" [W.list result]

section
variable {σ O β : Type}
/-- What is appended for the attribute `key` with the value `value`, if anything: `k x s` goes on with the piece `x`, `skip s` without one. -/
def PieceThen (W : XWorld σ O) (self key value : O) (R : Out σ O β) (k : O → σ → Prop) (skip : σ → Prop) (s : σ) : Prop :=
  let named (n : PStr) (v : O) (s : σ) : Prop := Then (strF W v s) R fun v s => k (W.str (n ++ cs "=" ++ v)) s
  let other (s : σ) : Prop := Then (W.getattr self "_flags" s) R fun flags s => Then (inB W key flags s) R fun flag s =>
    if flag then Then (W.truth value s) R fun on s =>
      if on then Then (nameOf W self key s) R fun n s => Then (W.call (W.glob "str") [n] s) R k else skip s
    else Then (nameOf W self key s) R fun n s => Then (strF W n s) R fun n s => named n value s
  let comment (s : σ) : Prop := Then (andIs W (eqX W key (W.str (cs "comment"))) value "str" s) R fun yes s =>
    if yes then Then (nameOf W self key s) R fun n s => Then (strF W n s) R fun n s =>
      Then (W.call (W.glob "_quote") [value] s) R (named n) else other s
  let maxAge (s : σ) : Prop := Then (andIs W (eqX W key (W.str (cs "max-age"))) value "int" s) R fun yes s =>
    if yes then Then (nameOf W self key s) R fun n s => Then (W.prim "%" [W.str (cs "%s=%d"), W.tuple [n, value]] s) R k else comment s
  Then (andIs W (eqX W key (W.str (cs "expires"))) value "int" s) R fun yes s =>
    if yes then Then (nameOf W self key s) R fun n s => Then (strF W n s) R fun n s =>
      Then (W.call (W.glob "_getdate") [value] s) R (named n) else maxAge s
end

/-- The first piece is `"%s=%s" % (self.key, self.coded_value)`, the text of the key being made before `coded_value` is read. `attrs` that is None stands for `self._reserved`. The items `(key, value)`
of `sorted(self.items())` are met in turn; one whose value equals `''`, and then one whose key is not in `attrs`, is left out. For the
others there is a piece `Name=...`, with `Name = self._reserved[key]`: `_getdate(value)` for `'expires'` and an `int`, `%d` of the value
for `'max-age'` and an `int`, `_quote(value)` for `'comment'` and a `str`; for a key in `self._flags` it is `str(Name)` alone, if the value is
true, and nothing if not; for any other one it is `%s` of the value. The result is `'; '.join` of the pieces in this order. -/
def OsSteps (n : Nat) : Steps Two := fun W a s R =>
  let self := a.1
  Then (W.getattr self "key" s) R fun k s => Then (strF W k s) R fun k s => Then (W.getattr self "coded_value" s) R fun c s => Then (strF W c s) R fun c s =>
  let first := W.str (k ++ cs "=" ++ c)
  let rest (attrs : _) (s : _) : Prop := Then (W.op (.meth "items") [self] s) R fun items s => Then (W.call (W.glob "sorted") [items] s) R fun l s =>
    Then (W.op .iter [l] s) R fun it s =>
    ForThen W it R (fun pieces item s again => Then (W.unpack2 item s) R fun kv s => Then (eqX W kv.2 (W.str []) s) R fun empty s =>
        if empty then again pieces s else Then (inB W kv.1 attrs s) R fun wanted s =>
        if wanted then PieceThen W self kv.1 kv.2 R (fun x => again (pieces ++ [x])) (again pieces) s else again pieces s)
      (fun pieces s => R = W.call (W.glob "_semispacejoin") [W.list pieces] s) n [first] s
  if W.isNone a.2 then Then (W.getattr self "_reserved" s) R rest else rest a.2 s

theorem os_exact (n : Nat) : Exact (OsSteps n) (osP n) := Fixes.exact fun σ O W a s R => by
  rw [← then_last (osP n W a s) R]
  simp only [osP, OsSteps, then_bind, then_ite, then_pure, g, pct]
  simp only [then_last]
  have h (attrs : O) (k : List O → σ → Prop) (it : O) (b : List O) (s : σ) := for_iff (W := W) (it := it) (R := R)
    (step := fun pieces item s again => Then (W.unpack2 item s) R fun kv s => Then (eqX W kv.2 (W.str []) s) R fun empty s =>
        if empty then again pieces s else Then (inB W kv.1 attrs s) R fun wanted s =>
        if wanted then PieceThen W a.1 kv.1 kv.2 R (fun x => again (pieces ++ [x])) (again pieces) s else again pieces s)
    (body := osPass W a.1 attrs) (fun b y s again => by
      simp only [osPass, PieceThen, then_bind, then_ite, then_pure, g, pct]) k n b s
  simp only [h]

end PyLean.TextLibs.Ck
