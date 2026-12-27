import PyLean.TextLibs.Em.Date

/-!
Lib/email/utils.py, CPython 3.15.2, over arbitrary objects: the address functions and the dates.

`"yield"` of `prim` is a `yield` of a generator: whoever runs it may do anything there, and may throw an exception into it. `W.text x` is `'%s' % x`.
`"*init, last"` gives the two names of `*a, b = o` as a pair, and `"f(*args)"` is a call with the items of an object. A keyword in the name of a function,
as in `replace(tzinfo=)`, says how an argument is passed.
-/

namespace PyLean.TextLibs.Em

open PyLean PyLean.JsonMod PyLean.JsonMod.Any PyLean.TextLibs.Gp PyLean.TextLibs.Ck
open PyLean.JsonMod.DecObj (JM Exn Out Then raise lift bind_run pure_run raise_run ite_run)

section
variable {σ O : Type}
/-- `('', '')` -/
def noPair (W : XWorld σ O) : O := W.tuple [W.str [], W.str []]
end

/-! ### `_has_surrogates`, :47-56, and `_sanitize`, :60-66 -/

def hasSurP : Fn Gp.One := fun W s =>
  tryX (do let _ ← W.op (.meth "encode") [s]; return W.bool false) (W.excIs "UnicodeEncodeError") fun _ => return W.bool true
/-- `s.encode()`: False, True after a UnicodeEncodeError, and every other exception goes out. -/
def HasSurSteps : Steps Gp.One := fun W a s R =>
  Tries (W.op (.meth "encode") [a] s) (W.excIs "UnicodeEncodeError") R (fun _ s => R = (.ok (W.bool false), s)) fun _ s => R = (.ok (W.bool true), s)
theorem hasSur_exact : Exact HasSurSteps hasSurP := Fixes.exact fun σ O W a s R => by
  rw [← then_last (hasSurP W a s) R]
  simp only [hasSurP, HasSurSteps, try_bind, try_pure, then_pure]

def sanitizeP : Fn Gp.One := fun W a => do
  let b ← W.op (.meth "encode") [a, W.str (cs "utf-8"), W.str (cs "surrogateescape")]
  W.op (.meth "decode") [b, W.str (cs "utf-8"), W.str (cs "replace")]
def SanitizeSteps : Steps Gp.One := fun W a s R =>
  Then (W.op (.meth "encode") [a, W.str (cs "utf-8"), W.str (cs "surrogateescape")] s) R fun b s =>
  R = W.op (.meth "decode") [b, W.str (cs "utf-8"), W.str (cs "replace")] s
theorem sanitize_exact : Exact SanitizeSteps sanitizeP := Fixes.exact fun σ O W a s R => by
  rw [← then_last (sanitizeP W a s) R]
  simp only [sanitizeP, SanitizeSteps, then_bind]
  simp only [then_last]

/-! ### `formataddr`, :72-104 -/

section
variable {σ O : Type}
/-- `name.encode('ascii')`: is it encoded. -/
def isAscii (W : XWorld σ O) (name : O) : JM σ O Bool :=
  tryX (do let _ ← W.op (.meth "encode") [name, W.str (cs "ascii")]; return true) (W.excIs "UnicodeEncodeError") fun _ => return false
end

def formataddrP : Fn Gp.Two := fun W (pair, charset) => do
  let (name, address) ← W.unpack2 pair
  let _ ← W.op (.meth "encode") [address, W.str (cs "ascii")]
  if ← W.truth name then
    if ← isAscii W name then
      let r ← g W "specialsre.search" [name]
      let quotes := if ← W.truth r then cs "\"" else []
      let name ← g W "escapesre.sub" [W.str (cs "\\\\\\g<0>"), name]
      let n ← strF W name
      let a ← strF W address
      return W.str (quotes ++ n ++ quotes ++ cs " <" ++ a ++ cs ">")
    else
      let charset ← if ← W.isinst charset "str" then g W "Charset" [charset] else pure charset
      let e ← W.op (.meth "header_encode") [charset, name]
      let n ← strF W e
      let a ← strF W address
      return W.str (n ++ cs " <" ++ a ++ cs ">")
  else return address

/-- `name, address = pair`; `address.encode('ascii')`; the address itself if `name` is false. If `name.encode('ascii')` is a UnicodeEncodeError:
`charset.header_encode(name)`, with `Charset(charset)` for a `str`, and `'<that> <address>'`. Else `specialsre.search(name)`, then
`escapesre.sub(r'\\\g<0>', name)`, and `'name <address>'`, with quotes about the name if something was found. -/
def FormataddrSteps : Steps Gp.Two := fun W a s R =>
  Then (W.unpack2 a.1 s) R fun p s => Then (W.op (.meth "encode") [p.2, W.str (cs "ascii")] s) R fun _ s => Then (W.truth p.1 s) R fun named s =>
  if named then
    Tries (W.op (.meth "encode") [p.1, W.str (cs "ascii")] s) (W.excIs "UnicodeEncodeError") R
      (fun _ s => Then (W.call (W.glob "specialsre.search") [p.1] s) R fun r s => Then (W.truth r s) R fun special s =>
        let quotes := if special then cs "\"" else []
        Then (W.call (W.glob "escapesre.sub") [W.str (cs "\\\\\\g<0>"), p.1] s) R fun name s => Then (strF W name s) R fun n s => Then (strF W p.2 s) R fun a s =>
        R = (.ok (W.str (quotes ++ n ++ quotes ++ cs " <" ++ a ++ cs ">")), s))
      fun _ s =>
        let rest (charset : _) (s : _) : Prop := Then (W.op (.meth "header_encode") [charset, p.1] s) R fun e s => Then (strF W e s) R fun n s =>
          Then (strF W p.2 s) R fun a s => R = (.ok (W.str (n ++ cs " <" ++ a ++ cs ">")), s)
        Then (W.isinst a.2 "str" s) R fun str s => if str then Then (W.call (W.glob "Charset") [a.2] s) R rest else rest a.2 s
  else R = (.ok p.2, s)

theorem formataddr_exact : Exact FormataddrSteps formataddrP := Fixes.exact fun σ O W a s R => by
  rw [← then_last (formataddrP W a s) R]
  simp only [formataddrP, FormataddrSteps, isAscii, then_bind, then_ite, then_pure, try_bind, try_pure, g, Bool.false_eq_true, ite_false, ite_true]

/-! ### `_iter_escaped_chars`, :107-119 -/

section
variable {σ O : Type}
def yieldE (W : XWorld σ O) (pos x : O) : JM σ O Unit := do let _ ← W.prim "yield" [W.tuple [pos, x]]; return ()
/-- A pass; the variables are `pos` and `escape`. -/
def escPass (W : XWorld σ O) (v : O × Bool) (x : O) : JM σ O (O × Bool) := do
  let (pos, c) ← W.unpack2 x
  if v.2 then
    yieldE W pos (← W.op .add [W.str (cs "\\"), c])
    return (pos, false)
  else if ← eqX W c (W.str (cs "\\")) then return (pos, true)
  else
    yieldE W pos c
    return (pos, false)
def escBody (W : XWorld σ O) (fuel : Nat) (addr : O) : JM σ O O := do
  let it ← W.op .iter [← g W "enumerate" [addr]]
  let v ← forX W it (escPass W) fuel (W.int 0, false)
  if v.2 then
    yieldE W v.1 (W.str (cs "\\"))
    return W.none
  else return W.none
end

def iterEscP (fuel : Nat) : Fn Gp.One := fun W addr => inGen W (escBody W fuel addr)

/-- For each `pos, ch` of `enumerate(addr)`: `(pos, '\\' + ch)` is yielded after a backslash, a backslash that is not after one is kept back, and `(pos, ch)` is
yielded for any other. At the end `(pos, '\\')` for one that is kept back, with the last `pos`. A StopIteration of a step goes out as a RuntimeError. -/
def IterEscSteps (fuel : Nat) : Steps Gp.One := fun W addr s R =>
  let Body (R' : _) : Prop :=
    Then (W.call (W.glob "enumerate") [addr] s) R' fun e s => Then (W.op .iter [e] s) R' fun it s =>
    ForThen W it R' (fun v x s again => Then (W.unpack2 x s) R' fun p s =>
        if v.2 = true then Then (W.op .add [W.str (cs "\\"), p.2] s) R' fun c s => Then (W.prim "yield" [W.tuple [p.1, c]] s) R' fun _ s => again (p.1, false) s
        else Then (eqX W p.2 (W.str (cs "\\")) s) R' fun back s =>
          if back then again (p.1, true) s else Then (W.prim "yield" [W.tuple [p.1, p.2]] s) R' fun _ s => again (p.1, false) s)
      (fun v s => if v.2 = true then Then (W.prim "yield" [W.tuple [v.1, W.str (cs "\\")]] s) R' fun _ s => R' = (.ok W.none, s) else R' = (.ok W.none, s))
      fuel (W.int 0, false) s
  ∃ R', Body R' ∧ GenThen W R' R fun a s => R = (.ok a, s)

theorem escBody_iff {σ O : Type} (W : XWorld σ O) (fuel : Nat) (addr : O) (s : σ) (R : Out σ O O) :
    Then (escBody W fuel addr s) R (fun a s => R = (.ok a, s)) ↔
    Then (W.call (W.glob "enumerate") [addr] s) R fun e s => Then (W.op .iter [e] s) R fun it s =>
    ForThen W it R (fun v x s again => Then (W.unpack2 x s) R fun p s =>
        if v.2 = true then Then (W.op .add [W.str (cs "\\"), p.2] s) R fun c s => Then (W.prim "yield" [W.tuple [p.1, c]] s) R fun _ s => again (p.1, false) s
        else Then (eqX W p.2 (W.str (cs "\\")) s) R fun back s =>
          if back then again (p.1, true) s else Then (W.prim "yield" [W.tuple [p.1, p.2]] s) R fun _ s => again (p.1, false) s)
      (fun v s => if v.2 = true then Then (W.prim "yield" [W.tuple [v.1, W.str (cs "\\")]] s) R fun _ s => R = (.ok W.none, s) else R = (.ok W.none, s))
      fuel (W.int 0, false) s := by
  simp only [escBody, then_bind, g]
  refine then_congr fun e s => then_congr fun it s => Iff.symm (Iff.trans (for_iff (body := escPass W) (fun v x s again => ?_) _ fuel _ s) (then_congr fun v s => ?_))
  · simp only [escPass, yieldE, then_bind, then_ite, then_pure]
  · simp only [yieldE, then_bind, then_ite, then_pure]

theorem iterEsc_exact (fuel : Nat) : Exact (IterEscSteps fuel) (iterEscP fuel) := Fixes.exact fun σ O W a s R => by
  rw [← then_last (iterEscP fuel W a s) R]
  simp only [IterEscSteps, iterEscP, inGen, then_try, then_raise, GenThen]
  constructor
  · rintro ⟨R', h, t⟩
    rw [← escBody_iff, then_last] at h
    exact h ▸ t
  · exact fun t => ⟨_, (escBody_iff W fuel a s _).1 ((then_last _ _).2 rfl), t⟩

/-! ### `_strip_quoted_realnames`, :122-144 -/

section
variable {σ O : Type}
/-- A pass; the variables are `start`, `open_pos` and `result`. -/
def stripPass (W : XWorld σ O) (addr : O) (v : O × O × List O) (x : O) : JM σ O (O × O × List O) := do
  let (start, open_pos, result) := v
  let (pos, c) ← W.unpack2 x
  if ← eqX W c (W.str (cs "\"")) then
    if W.isNone open_pos then return (start, pos, result)
    else
      if ← cmpB W "!=" start open_pos then
        let part ← W.op .slice [addr, start, open_pos]
        let start ← W.op .add [pos, W.int 1]
        return (start, W.none, result ++ [part])
      else
        let start ← W.op .add [pos, W.int 1]
        return (start, W.none, result)
  else return v
end

def stripP (fuel : Nat) : Fn Gp.One := fun W addr => do
  if ← inB W (W.str (cs "\"")) addr then
    let it ← W.op .iter [← g W "_iter_escaped_chars" [addr]]
    let v ← forX W it (stripPass W addr) fuel (W.int 0, W.none, [])
    let n ← g W "len" [addr]
    if ← cmpB W "<" v.1 n then
      let r ← W.op .slice [addr, v.1, W.none]
      W.op (.meth "join") [W.str [], W.list (v.2.2 ++ [r])]
    else W.op (.meth "join") [W.str [], W.list v.2.2]
  else return addr

/-- `addr` itself if `'"'` is not in it. Else for each `pos, ch` of `_iter_escaped_chars(addr)` with `ch == '"'`: the first is an `open_pos`; at the next one
`addr[start:open_pos]` is gathered if `start != open_pos`, and `start = pos + 1`. At the end `addr[start:]` is gathered if `start < len(addr)`, and the result is `''.join`. -/
def StripSteps (fuel : Nat) : Steps Gp.One := fun W addr s R =>
  Then (inB W (W.str (cs "\"")) addr s) R fun quote s => if quote then
    Then (W.call (W.glob "_iter_escaped_chars") [addr] s) R fun e s => Then (W.op .iter [e] s) R fun it s =>
    ForThen W it R (fun v x s again => Then (W.unpack2 x s) R fun p s => Then (eqX W p.2 (W.str (cs "\"")) s) R fun q s =>
        if q then
          if W.isNone v.2.1 = true then again (v.1, p.1, v.2.2) s
          else Then (cmpB W "!=" v.1 v.2.1 s) R fun ne s =>
            let close (result : List _) (s : _) : Prop := Then (W.op .add [p.1, W.int 1] s) R fun start s => again (start, W.none, result) s
            if ne then Then (W.op .slice [addr, v.1, v.2.1] s) R fun part s => close (v.2.2 ++ [part]) s else close v.2.2 s
        else again v s)
      (fun v s => Then (W.call (W.glob "len") [addr] s) R fun n s => Then (cmpB W "<" v.1 n s) R fun more s =>
        if more then Then (W.op .slice [addr, v.1, W.none] s) R fun r s => R = W.op (.meth "join") [W.str [], W.list (v.2.2 ++ [r])] s
        else R = W.op (.meth "join") [W.str [], W.list v.2.2] s)
      fuel (W.int 0, W.none, []) s
  else R = (.ok addr, s)

theorem strip_exact (fuel : Nat) : Exact (StripSteps fuel) (stripP fuel) := Fixes.exact fun σ O W a s R => by
  rw [← then_last (stripP fuel W a s) R]
  simp only [StripSteps, stripP, then_bind, then_ite, then_pure, g]
  refine then_congr fun q s => ite_iff (then_congr fun e s => then_congr fun it s => ?_) Iff.rfl
  refine Iff.trans (for_iff (body := stripPass W a) (fun v x s again => ?_) _ fuel _ s) (then_congr fun v s => ?_)
  · simp only [stripPass, then_bind, then_ite, then_pure]
  · simp only [then_last]

/-! ### `getaddresses`, :149-190 -/

section
variable {σ O : Type}
/-- `[str(v) for v in fieldvalues]`; `gen` in the body of a generator. -/
def strAll (W : XWorld σ O) (fuel : Nat) (gen : Bool) (fieldvalues : O) : JM σ O (List O) := do
  let it ← W.op .iter [fieldvalues]
  forX W it (fun l v => do return l ++ [← if gen then inGen W (g W "str" [v]) else g W "str" [v]]) fuel []
end

def getaddressesP (fuel : Nat) : Fn Gp.Two := fun W (fieldvalues, strict) => do
  if ← W.truth strict then
    let l ← strAll W fuel false fieldvalues
    let fieldvalues ← g W "_pre_parse_validation" [W.list l]
    let addr ← W.op (.meth "join") [W.str (cs ", "), fieldvalues]
    let a ← g W "_AddressList" [addr]
    let result ← g W "_post_parse_validation" [← W.getattr a "addresslist"]
    let it ← W.op .iter [fieldvalues]
    let n ← forX W it (fun n v => do
      let v ← g W "_strip_quoted_realnames" [v]
      let c ← W.op (.meth "count") [v, W.str (cs ",")]
      let c ← W.op .add [W.int 1, c]
      W.prim "+=" [n, c]) fuel (W.int 0)
    let k ← g W "len" [result]
    if ← cmpB W "!=" k n then return W.list [noPair W] else return result
  else
    let l ← strAll W fuel true fieldvalues
    let all ← W.op (.meth "join") [W.str (cs ", "), W.list l]
    let a ← g W "_AddressList" [all]
    W.getattr a "addresslist"

/-- Not strict: `_AddressList(', '.join(str(v) for v in fieldvalues)).addresslist`, where a StopIteration of `str(v)` goes out as a RuntimeError. Strict: the
`str(v)` in turn, `_pre_parse_validation` of their list, `_AddressList` of what it gives, joined, `_post_parse_validation` of its `addresslist`; then
`n` is the sum of `1 + _strip_quoted_realnames(v).count(',')` over the validated values, and the result is `[('', '')]` if `len(result) != n`. -/
def GetaddressesSteps (fuel : Nat) : Steps Gp.Two := fun W a s R =>
  Then (W.truth a.2 s) R fun strict s => Then (W.op .iter [a.1] s) R fun it s => if strict then
    ForThen W it R (fun l v s again => Then (W.call (W.glob "str") [v] s) R fun t s => again (l ++ [t]) s) (fun l s =>
      Then (W.call (W.glob "_pre_parse_validation") [W.list l] s) R fun values s => Then (W.op (.meth "join") [W.str (cs ", "), values] s) R fun addr s =>
      Then (W.call (W.glob "_AddressList") [addr] s) R fun a s => Then (W.getattr a "addresslist" s) R fun l s =>
      Then (W.call (W.glob "_post_parse_validation") [l] s) R fun result s => Then (W.op .iter [values] s) R fun it s =>
      ForThen W it R (fun n v s again => Then (W.call (W.glob "_strip_quoted_realnames") [v] s) R fun v s =>
          Then (W.op (.meth "count") [v, W.str (cs ",")] s) R fun c s => Then (W.op .add [W.int 1, c] s) R fun c s => Then (W.prim "+=" [n, c] s) R again)
        (fun n s => Then (W.call (W.glob "len") [result] s) R fun k s => Then (cmpB W "!=" k n s) R fun ne s =>
          if ne then R = (.ok (W.list [W.tuple [W.str [], W.str []]]), s) else R = (.ok result, s)) fuel (W.int 0) s) fuel [] s
  else
    ForThen W it R (fun l v s again => GenThen W (W.call (W.glob "str") [v] s) R fun t s => again (l ++ [t]) s) (fun l s =>
      Then (W.op (.meth "join") [W.str (cs ", "), W.list l] s) R fun all s => Then (W.call (W.glob "_AddressList") [all] s) R fun a s =>
      R = W.getattr a "addresslist" s) fuel [] s

theorem getaddresses_exact (fuel : Nat) : Exact (GetaddressesSteps fuel) (getaddressesP fuel) := Fixes.exact fun σ O W a s R => by
  rw [← then_last (getaddressesP fuel W a s) R]
  simp only [GetaddressesSteps, getaddressesP, strAll, then_bind, then_ite, g]
  refine then_congr fun strict s => ?_
  cases strict
  · simp only [Bool.false_eq_true, ite_false, ite_true]
    refine then_congr fun it s => Iff.trans (for_iff (fun v x s again => ?_) _ fuel _ s) (then_congr fun v s => ?_)
    · simp only [then_bind, then_pure, inGen, then_try, then_raise, GenThen]
    · simp only [then_last]
  · simp only [Bool.false_eq_true, ite_false, ite_true]
    refine then_congr fun it s => Iff.trans (for_iff (fun v x s again => ?_) _ fuel _ s) (then_congr fun v s => then_congr fun values s =>
      then_congr fun addr s => then_congr fun a s => then_congr fun l s => then_congr fun result s => then_congr fun it s =>
      Iff.trans (for_iff (fun v x s again => ?_) _ fuel _ s) (then_congr fun v s => ?_))
    · simp only [then_bind, then_pure]
    · simp only [then_bind]
    · simp only [then_pure, noPair]

/-! ### `_check_parenthesis`, :193-205, `_pre_parse_validation`, :208-215, and `_post_parse_validation`, :218-227 -/

section
variable {σ O : Type}
/-- A pass; the variable is `opens`, and `none` is the end with False. -/
def parenPass (W : XWorld σ O) (it : O) (opens : Int) : JM σ O (Int ⊕ O) := do
  match ← W.next it with
  | none => return .inr (W.bool (opens = 0))
  | some x =>
    let (_, c) ← W.unpack2 x
    if ← eqX W c (W.str (cs "(")) then return .inl (opens + 1)
    else if ← eqX W c (W.str (cs ")")) then
      if opens - 1 < 0 then return .inr (W.bool false) else return .inl (opens - 1)
    else return .inl opens
end

def checkParenP (fuel : Nat) : Fn Gp.One := fun W addr => do
  let addr ← g W "_strip_quoted_realnames" [addr]
  let it ← W.op .iter [← g W "_iter_escaped_chars" [addr]]
  whileX (parenPass W it) fuel 0

/-- For the `pos, ch` of `_iter_escaped_chars(_strip_quoted_realnames(addr))`, `opens` goes up at `ch == '('` and down at `ch == ')'`: False as soon as it is
below 0, and at the end whether it is 0. -/
def CheckParenSteps (fuel : Nat) : Steps Gp.One := fun W addr s R =>
  Then (W.call (W.glob "_strip_quoted_realnames") [addr] s) R fun addr s => Then (W.call (W.glob "_iter_escaped_chars") [addr] s) R fun e s => Then (W.op .iter [e] s) R fun it s =>
  LoopThen (fun (opens : Int) s again done => Then (W.next it s) R fun x s => (x = none → done (W.bool (opens = 0)) s) ∧ ∀ y, x = some y →
      Then (W.unpack2 y s) R fun p s => Then (eqX W p.2 (W.str (cs "(")) s) R fun c s => if c then again (opens + 1) s
      else Then (eqX W p.2 (W.str (cs ")")) s) R fun c s => if c then if opens - 1 < 0 then done (W.bool false) s else again (opens - 1) s else again opens s)
    R (fun r s => R = (.ok r, s)) fuel 0 s

theorem checkParen_exact (fuel : Nat) : Exact (CheckParenSteps fuel) (checkParenP fuel) := Fixes.exact fun σ O W a s R => by
  rw [← then_last (checkParenP fuel W a s) R]
  simp only [CheckParenSteps, checkParenP, then_bind, g]
  refine then_congr fun a s => then_congr fun e s => then_congr fun it s => loop_iff (fun v => v) (fun v s again => ?_) fuel _ s
  simp only [parenPass, then_bind]
  refine then_congr fun x s => ?_
  cases x with
  | none => simp [then_pure, onward]
  | some y => simp [then_bind, then_ite, then_pure, onward]

def preP (fuel : Nat) : Fn Gp.One := fun W fields => do
  let it ← W.op .iter [fields]
  let l ← forX W it (fun l v => do
    if ← W.truth (← g W "_check_parenthesis" [v]) then return l ++ [v] else return l ++ [W.str (cs "('', '')")]) fuel []
  return W.list l
/-- The items in turn, with the text `('', '')` for one of which `_check_parenthesis` is false. -/
def PreSteps (fuel : Nat) : Steps Gp.One := fun W fields s R =>
  Then (W.op .iter [fields] s) R fun it s =>
  ForThen W it R (fun l v s again => Then (W.call (W.glob "_check_parenthesis") [v] s) R fun r s => Then (W.truth r s) R fun fine s =>
    if fine then again (l ++ [v]) s else again (l ++ [W.str (cs "('', '')")]) s) (fun l s => R = (.ok (W.list l), s)) fuel [] s
theorem pre_exact (fuel : Nat) : Exact (PreSteps fuel) (preP fuel) := Fixes.exact fun σ O W a s R => by
  rw [← then_last (preP fuel W a s) R]
  simp only [PreSteps, preP, then_bind, g]
  refine then_congr fun it s => Iff.trans (for_iff (fun v x s again => ?_) _ fuel _ s) (then_congr fun v s => ?_)
  · simp only [then_bind, then_ite, then_pure]
  · simp only [then_pure]

def postP (fuel : Nat) : Fn Gp.One := fun W pairs => do
  let it ← W.op .iter [pairs]
  let l ← forX W it (fun l v => do
    if ← inB W (W.str (cs "[")) (← W.op .item [v, W.int 1]) then return l ++ [noPair W] else return l ++ [v]) fuel []
  return W.list l
/-- The items in turn, with the pair `('', '')` for one with `'[' in v[1]`. -/
def PostSteps (fuel : Nat) : Steps Gp.One := fun W pairs s R =>
  Then (W.op .iter [pairs] s) R fun it s =>
  ForThen W it R (fun l v s again => Then (W.op .item [v, W.int 1] s) R fun a s => Then (inB W (W.str (cs "[")) a s) R fun literal s =>
    if literal then again (l ++ [W.tuple [W.str [], W.str []]]) s else again (l ++ [v]) s) (fun l s => R = (.ok (W.list l), s)) fuel [] s
theorem post_exact (fuel : Nat) : Exact (PostSteps fuel) (postP fuel) := Fixes.exact fun σ O W a s R => by
  rw [← then_last (postP fuel W a s) R]
  simp only [PostSteps, postP, then_bind]
  refine then_congr fun it s => Iff.trans (for_iff (fun v x s again => ?_) _ fuel _ s) (then_congr fun v s => ?_)
  · simp only [then_bind, then_ite, then_pure, noPair]
  · simp only [then_pure]

/-! ### `parseaddr`, :329-356 -/

def parseaddrP : Fn Gp.Two := fun W (addr, strict) => do
  if ← W.truth strict then
    let addr ← if ← W.isinst addr "list" then W.op .item [addr, W.int 0] else pure addr
    if ← W.isinst addr "str" then
      let addr ← W.op .item [← g W "_pre_parse_validation" [W.list [addr]], W.int 0]
      let a ← g W "_AddressList" [addr]
      let addrs ← g W "_post_parse_validation" [← W.getattr a "addresslist"]
      if ← W.truth addrs then
        if ← cmpB W ">" (← g W "len" [addrs]) (W.int 1) then return noPair W else W.op .item [addrs, W.int 0]
      else return noPair W
    else return noPair W
  else
    let a ← g W "_AddressList" [addr]
    let addrs ← W.getattr a "addresslist"
    if ← W.truth addrs then W.op .item [addrs, W.int 0] else return noPair W

/-- Not strict: the first item of `_AddressList(addr).addresslist`, `('', '')` if this is false. Strict: `addr[0]` for a list, `('', '')` for what is no `str`;
then `_AddressList` of the only item that `_pre_parse_validation` gives, `_post_parse_validation` of its `addresslist`, and the first item, or `('', '')` if it is
false or has a length `> 1`. -/
def ParseaddrSteps : Steps Gp.Two := fun W a s R =>
  let no (s : _) : Prop := R = (.ok (W.tuple [W.str [], W.str []]), s)
  Then (W.truth a.2 s) R fun strict s => if strict then
    let rest (addr : _) (s : _) : Prop := Then (W.isinst addr "str" s) R fun str s => if str then
        Then (W.call (W.glob "_pre_parse_validation") [W.list [addr]] s) R fun l s => Then (W.op .item [l, W.int 0] s) R fun addr s =>
        Then (W.call (W.glob "_AddressList") [addr] s) R fun a s => Then (W.getattr a "addresslist" s) R fun l s =>
        Then (W.call (W.glob "_post_parse_validation") [l] s) R fun addrs s => Then (W.truth addrs s) R fun some_ s => if some_ then
          Then (W.call (W.glob "len") [addrs] s) R fun n s => Then (cmpB W ">" n (W.int 1) s) R fun many s => if many then no s else R = W.op .item [addrs, W.int 0] s
        else no s
      else no s
    Then (W.isinst a.1 "list" s) R fun list s => if list then Then (W.op .item [a.1, W.int 0] s) R rest else rest a.1 s
  else Then (W.call (W.glob "_AddressList") [a.1] s) R fun a s => Then (W.getattr a "addresslist" s) R fun addrs s => Then (W.truth addrs s) R fun some_ s =>
    if some_ then R = W.op .item [addrs, W.int 0] s else no s

theorem parseaddr_exact : Exact ParseaddrSteps parseaddrP := Fixes.exact fun σ O W a s R => by
  rw [← then_last (parseaddrP W a s) R]
  simp only [ParseaddrSteps, parseaddrP, then_bind, then_ite, then_pure, g, noPair]
  simp only [then_last]

/-! ### `unquote`, :360-367 -/

section
variable {σ O : Type}
/-- `str.startswith(a) and str.endswith(b)` -/
def between (W : XWorld σ O) (x : O) (a b : String) : JM σ O Bool := do
  if ← W.truth (← W.op (.meth "startswith") [x, W.str (cs a)]) then W.truth (← W.op (.meth "endswith") [x, W.str (cs b)]) else return false
end

def unquP : Fn Gp.One := fun W str => do
  if ← cmpB W ">" (← g W "len" [str]) (W.int 1) then
    if ← between W str "\"" "\"" then
      let t ← W.op .slice [str, W.int 1, W.int (-1)]
      let t ← W.op (.meth "replace") [t, W.str (cs "\\\\"), W.str (cs "\\")]
      W.op (.meth "replace") [t, W.str (cs "\\\""), W.str (cs "\"")]
    else if ← between W str "<" ">" then W.op .slice [str, W.int 1, W.int (-1)]
    else return str
  else return str
/-- With `len(str) > 1`: `str[1:-1].replace('\\\\', '\\').replace('\\"', '"')` between quotes, else `str[1:-1]` between `<` and `>`. Else `str` itself. -/
def UnquSteps : Steps Gp.One := fun W a s R =>
  let Between (x y : String) (s : _) (k : Bool → _ → Prop) : Prop :=
    Then (W.op (.meth "startswith") [a, W.str (cs x)] s) R fun r s => Then (W.truth r s) R fun c s =>
      if c then Then (W.op (.meth "endswith") [a, W.str (cs y)] s) R fun r s => Then (W.truth r s) R k else k false s
  Then (W.call (W.glob "len") [a] s) R fun n s => Then (cmpB W ">" n (W.int 1) s) R fun long s => if long then
    Between "\"" "\"" s fun q s => if q then
      Then (W.op .slice [a, W.int 1, W.int (-1)] s) R fun t s => Then (W.op (.meth "replace") [t, W.str (cs "\\\\"), W.str (cs "\\")] s) R fun t s =>
        R = W.op (.meth "replace") [t, W.str (cs "\\\""), W.str (cs "\"")] s
    else Between "<" ">" s fun q s => if q then R = W.op .slice [a, W.int 1, W.int (-1)] s else R = (.ok a, s)
  else R = (.ok a, s)
theorem unqu_exact : Exact UnquSteps unquP := Fixes.exact fun σ O W a s R => by
  rw [← then_last (unquP W a s) R]
  simp only [UnquSteps, unquP, between, then_bind, then_ite, then_pure, g]
  simp only [then_last]

end PyLean.TextLibs.Em
