import PyLean.TextLibs.Em.Quo

/-! `body_encode` and `decode` of Lib/email/quoprimime.py, CPython 3.15.2, over arbitrary objects. -/

namespace PyLean.TextLibs.Em

open PyLean PyLean.JsonMod PyLean.JsonMod.Any PyLean.TextLibs.Gp PyLean.TextLibs.Ck
open PyLean.JsonMod.DecObj (JM Exn Out Then raise lift bind_run pure_run raise_run ite_run)

/-! ### `body_encode`, :153-226 -/

section
variable {σ O : Type}

/-- A pass of `while start <= laststart`; the variables are `start` and `encoded_body`. -/
def bePass (W : XWorld σ O) (line maxlinelen1 laststart : O) (v : O × List O) : JM σ O ((O × List O) ⊕ (O × List O)) := do
  if ← cmpB W "<=" v.1 laststart then
    let stop ← W.op .add [v.1, maxlinelen1]
    if ← eqX W (← W.op .item [line, ← W.op .sub [stop, W.int 2]]) (W.str (cs "=")) then
      let p ← W.op .slice [line, v.1, ← W.op .sub [stop, W.int 1]]
      let start ← W.op .sub [stop, W.int 2]
      return .inl (start, v.2 ++ [p])
    else if ← eqX W (← W.op .item [line, ← W.op .sub [stop, W.int 1]]) (W.str (cs "=")) then
      let p ← W.op .slice [line, v.1, stop]
      let start ← W.op .sub [stop, W.int 1]
      return .inl (start, v.2 ++ [p])
    else
      let p ← W.op .slice [line, v.1, stop]
      let p ← W.op .add [p, W.str (cs "=")]
      return .inl (stop, v.2 ++ [p])
  else return .inr v

/-- `q`, :207-217. -/
def beQ (W : XWorld σ O) (line soft_break room : O) : JM σ O O := do
  if ← cmpB W ">=" room (W.int 3) then g W "quote" [← W.op .item [line, W.int (-1)]]
  else if ← eqX W room (W.int 2) then W.op .add [← W.op .item [line, W.int (-1)], soft_break]
  else W.op .add [soft_break, ← g W "quote" [← W.op .item [line, W.int (-1)]]]

/-- The rest of a line, :204-220. -/
def beRest (W : XWorld σ O) (line soft_break start laststart : O) : JM σ O O := do
  let ws ← if ← W.truth line then inB W (← W.op .item [line, W.int (-1)]) (W.str (cs " \t")) else pure false
  if ws then
    let room ← W.op .sub [start, laststart]
    let q ← beQ W line soft_break room
    let p ← W.op .slice [line, start, W.int (-1)]
    W.op .add [p, q]
  else W.op .slice [line, start, W.none]

def beLine (W : XWorld σ O) (fuel : Nat) (maxlinelen soft_break maxlinelen1 : O) (acc : List O) (line : O) : JM σ O (List O) := do
  let n ← g W "len" [line]
  let n ← W.op .sub [n, W.int 1]
  let laststart ← W.op .sub [n, maxlinelen]
  let v ← whileX (bePass W line maxlinelen1 laststart) fuel (W.int 0, acc)
  let p ← beRest W line soft_break v.1 laststart
  return v.2 ++ [p]

/-- The piece at the end of a line, after which `k` holds. With `x = line[-1]`, read anew each time, one of `' \t'`: the piece is `line[start:-1] + q`, where
`room = start - laststart` and `q` is `quote(x)` for `room >= 3`, `x + '=' + eol` for `room == 2`, and else `'=' + eol + quote(x)`. For another
last character, and for an empty line, it is `line[start:]`. -/
def RestThen (W : XWorld σ O) (line soft_break start laststart : O) (s : σ) {α : Type} (R : Out σ O α) (k : O → σ → Prop) : Prop :=
  let plain (s : σ) : Prop := Then (W.op .slice [line, start, W.none] s) R k
  let last (s : σ) (k : O → σ → Prop) : Prop := Then (W.op .item [line, W.int (-1)] s) R k
  let ends (q : O) (s : σ) : Prop := Then (W.op .slice [line, start, W.int (-1)] s) R fun p s => Then (W.op .add [p, q] s) R k
  Then (W.truth line s) R fun nonempty s =>
  if nonempty then last s fun x s => Then (inB W x (W.str (cs " \t")) s) R fun ws s =>
    if ws then
      Then (W.op .sub [start, laststart] s) R fun room s => Then (cmpB W ">=" room (W.int 3) s) R fun wide s =>
      if wide then last s fun x s => Then (W.call (W.glob "quote") [x] s) R ends
      else Then (eqX W room (W.int 2) s) R fun two s =>
      if two then last s fun x s => Then (W.op .add [x, soft_break] s) R ends
      else last s fun x s => Then (W.call (W.glob "quote") [x] s) R fun q s => Then (W.op .add [soft_break, q] s) R ends
    else plain s
  else plain s

theorem rest_iff (W : XWorld σ O) (line soft start last : O) (s : σ) {α : Type} (R : Out σ O α) (k : O → σ → Prop) :
    Then (beRest W line soft start last s) R k ↔ RestThen W line soft start last s R k := by
  simp only [beRest, beQ, RestThen, then_bind, then_ite, then_pure, g, Bool.false_eq_true, ite_false]

/-- A pass: while `start <= laststart`, `stop = start + maxlinelen1`. If `line[stop - 2] == '='` the piece is `line[start:stop - 1]` and the
next start `stop - 2`; else if `line[stop - 1] == '='` the piece is `line[start:stop]` and the next start `stop - 1`; else the piece is
`line[start:stop] + '='` and the next start `stop`. -/
def PassThen (W : XWorld σ O) (line maxlinelen1 laststart : O) {α : Type} (R : Out σ O α) (v : O × List O) (s : σ) (again k : O × List O → σ → Prop) : Prop :=
  let start := v.1
  let equals (i : O) (s : σ) (k : Bool → σ → Prop) : Prop := Then (W.op .item [line, i] s) R fun c s => Then (eqX W c (W.str (cs "=")) s) R k
  Then (cmpB W "<=" start laststart s) R fun more s =>
  if more then Then (W.op .add [start, maxlinelen1] s) R fun stop s =>
    Then (W.op .sub [stop, W.int 2] s) R fun i s => equals i s fun e s =>
    if e then Then (W.op .sub [stop, W.int 1] s) R fun j s => Then (W.op .slice [line, start, j] s) R fun p s =>
      Then (W.op .sub [stop, W.int 2] s) R fun next s => again (next, v.2 ++ [p]) s
    else Then (W.op .sub [stop, W.int 1] s) R fun i s => equals i s fun e s =>
    if e then Then (W.op .slice [line, start, stop] s) R fun p s => Then (W.op .sub [stop, W.int 1] s) R fun next s => again (next, v.2 ++ [p]) s
    else Then (W.op .slice [line, start, stop] s) R fun p s => Then (W.op .add [p, W.str (cs "=")] s) R fun p s => again (stop, v.2 ++ [p]) s
  else k v s

theorem pass_iff (W : XWorld σ O) (line m last : O) {α : Type} (R : Out σ O α) (v : O × List O) (s : σ) (again k : O × List O → σ → Prop) :
    PassThen W line m last R v s again k ↔ Then (bePass W line m last v s) R (onward again k) := by
  simp only [bePass, PassThen, then_bind, then_ite, then_pure, onward_inl, onward_inr]

/-- The pieces of a line are added to `acc`: `laststart = len(line) - 1 - maxlinelen`, the passes from `start = 0`, the rest. -/
def LineThen (W : XWorld σ O) (fuel : Nat) (maxlinelen soft_break maxlinelen1 : O) {α : Type} (R : Out σ O α) (acc : List O) (line : O) (s : σ)
    (again : List O → σ → Prop) : Prop :=
  Then (W.call (W.glob "len") [line] s) R fun n s => Then (W.op .sub [n, W.int 1] s) R fun n s => Then (W.op .sub [n, maxlinelen] s) R fun laststart s =>
  LoopThen (PassThen W line maxlinelen1 laststart R) R (fun v s => RestThen W line soft_break v.1 laststart s R fun p s => again (v.2 ++ [p]) s)
    fuel (W.int 0, acc) s

theorem line_iff (W : XWorld σ O) (fuel : Nat) (m soft m1 : O) {α : Type} (R : Out σ O α) (acc : List O) (line : O) (s : σ) (again : List O → σ → Prop) :
    LineThen W fuel m soft m1 R acc line s again ↔ Then (beLine W fuel m soft m1 acc line s) R again := by
  simp only [beLine, LineThen, then_bind, then_pure, g, rest_iff]
  refine then_congr fun n s => then_congr fun n s => then_congr fun last s => ?_
  exact loop_iff (fun v => v) (fun v s again => pass_iff W line m1 last R v s again _) fuel _ s
end

def bodyEncodeP (fuel : Nat) : Fn Three := fun W (body, maxlinelen, eol) => do
  if ← cmpB W "<" maxlinelen (W.int 4) then raise (W.exc "ValueError" (cs "maxlinelen must be at least 4"))
  else if ← W.truth body then
    let body ← W.op (.meth "translate") [body, W.glob "_QUOPRI_BODY_ENCODE_MAP"]
    let soft_break ← W.op .add [W.str (cs "="), eol]
    let maxlinelen1 ← W.op .sub [maxlinelen, W.int 1]
    let it ← W.op .iter [← W.op (.meth "splitlines") [body]]
    let l ← forX W it (beLine W fuel maxlinelen soft_break maxlinelen1) fuel []
    let c ← W.op .item [body, W.int (-1)]
    let l ← if ← inB W c (W.str (cs "\r\n")) then pure (l ++ [W.str []]) else pure l
    W.op (.meth "join") [eol, W.list l]
  else return body

/-- `ValueError("maxlinelen must be at least 4")` if `maxlinelen < 4`, whatever the body is; a false `body` is given back. Else, for
`body.translate(_QUOPRI_BODY_ENCODE_MAP)`, the lines of its `splitlines()` are met in turn and their pieces gathered (`LineThen`), one more
piece `''` is added if its last character is in `'\r\n'`, and the result is `eol.join(pieces)`. -/
def BodyEncodeSteps (fuel : Nat) : Steps Three := fun W a s R =>
  let maxlinelen := a.2.1; let eol := a.2.2
  Then (cmpB W "<" maxlinelen (W.int 4) s) R fun small s =>
  if small then R = (.error (W.exc "ValueError" (cs "maxlinelen must be at least 4")), s)
  else Then (W.truth a.1 s) R fun some_ s =>
  if some_ then
    Then (W.op (.meth "translate") [a.1, W.glob "_QUOPRI_BODY_ENCODE_MAP"] s) R fun body s => Then (W.op .add [W.str (cs "="), eol] s) R fun soft_break s =>
    Then (W.op .sub [maxlinelen, W.int 1] s) R fun maxlinelen1 s => Then (W.op (.meth "splitlines") [body] s) R fun lines s =>
    Then (W.op .iter [lines] s) R fun it s =>
    ForThen W it R (fun acc line s again => LineThen W fuel maxlinelen soft_break maxlinelen1 R acc line s again)
      (fun pieces s => Then (W.op .item [body, W.int (-1)] s) R fun c s => Then (inB W c (W.str (cs "\r\n")) s) R fun nl s =>
        R = W.op (.meth "join") [eol, W.list (if nl then pieces ++ [W.str []] else pieces)] s) fuel [] s
  else R = (.ok a.1, s)

theorem bodyEncode_exact (fuel : Nat) : Exact (BodyEncodeSteps fuel) (bodyEncodeP fuel) := Fixes.exact fun σ O W a s R => by
  rw [← then_last (bodyEncodeP fuel W a s) R]
  simp only [bodyEncodeP, BodyEncodeSteps, then_bind, then_ite, then_pure, then_raise]
  refine then_congr fun small s => ite_iff Iff.rfl (then_congr fun t s => ite_iff ?_ Iff.rfl)
  refine then_congr fun body s => then_congr fun soft s => then_congr fun m1 s => then_congr fun lines s => then_congr fun it s => ?_
  refine Iff.trans (for_iff (fun b y s again => line_iff W fuel _ _ _ R b y s again) _ fuel [] s) (then_congr fun l s => then_congr fun c s => then_congr fun nl s => ?_)
  cases nl <;> simp only [Bool.false_eq_true, ite_false, ite_true, then_last]

/-! ### `decode`, :232-276 -/

section
variable {σ O : Type}

/-- `x in hexdigits` for `line[i + k]`. -/
def hexAt (W : XWorld σ O) (line i : O) (k : Int) : JM σ O Bool := do
  inB W (← W.op .item [line, ← W.op .add [i, W.int k]]) (W.str (cs "0123456789abcdefABCDEF"))

/-- `i+2 < n and line[i+1] in hexdigits and line[i+2] in hexdigits`. -/
def dePair (W : XWorld σ O) (line n i : O) : JM σ O Bool := do
  if ← cmpB W "<" (← W.op .add [i, W.int 2]) n then
    if ← hexAt W line i 1 then hexAt W line i 2 else return false
  else return false

/-- The end of a pass, :271-272. -/
def dePassEnd (W : XWorld σ O) (eol n decoded i : O) : JM σ O ((O × O) ⊕ O) := do
  if ← eqX W i n then return .inl (← W.prim "+=" [decoded, eol], i) else return .inl (decoded, i)

/-- A pass of `while i < n`; the variables are `decoded` and `i`. -/
def dePass (W : XWorld σ O) (eol line n : O) (v : O × O) : JM σ O ((O × O) ⊕ O) := do
  let (decoded, i) := v
  let lit (c : O) : JM σ O ((O × O) ⊕ O) := do
    let decoded ← W.prim "+=" [decoded, c]
    let i ← W.prim "+=" [i, W.int 1]
    dePassEnd W eol n decoded i
  if ← cmpB W "<" i n then
    let c ← W.op .item [line, i]
    if ← cmpB W "!=" c (W.str (cs "=")) then lit c
    else if ← eqX W (← W.op .add [i, W.int 1]) n then
      let i ← W.prim "+=" [i, W.int 1]
      return .inl (decoded, i)
    else
      let esc ← dePair W line n i
      if esc then
        let t ← W.op .slice [line, i, ← W.op .add [i, W.int 3]]
        let decoded ← W.prim "+=" [decoded, ← g W "unquote" [t]]
        let i ← W.prim "+=" [i, W.int 3]
        dePassEnd W eol n decoded i
      else lit c
  else return .inr decoded

def deLine (W : XWorld σ O) (fuel : Nat) (eol decoded line : O) : JM σ O O := do
  let line ← W.op (.meth "rstrip") [line]
  if ← W.truth line then
    let n ← g W "len" [line]
    whileX (dePass W eol line n) fuel (decoded, W.int 0)
  else W.prim "+=" [decoded, eol]

/-- A pass: while `i < n`, `c = line[i]`. A `c != '='` is added to `decoded` and `i` goes on by one. A `'='` with `i + 1 == n` is a soft line break:
`i` goes on by one, and nothing is added, `eol` neither. If `i + 2 < n` and `line[i + 1]` and `line[i + 2]` are hexadecimal digits,
`unquote(line[i:i + 3])` is added and `i` goes on by three; else the `'='` itself is added. After any but a soft break, if `i == n`, `eol` is added. -/
def DecodeThen (W : XWorld σ O) (eol line n : O) {α : Type} (R : Out σ O α) (v : O × O) (s : σ) (again : O × O → σ → Prop) (k : O → σ → Prop) : Prop :=
  let decoded := v.1; let i := v.2
  let goOn (t : O) (d : Int) (s : σ) : Prop := Then (W.prim "+=" [decoded, t] s) R fun decoded s => Then (W.prim "+=" [i, W.int d] s) R fun i s =>
    Then (eqX W i n s) R fun e s => if e then Then (W.prim "+=" [decoded, eol] s) R fun decoded s => again (decoded, i) s else again (decoded, i) s
  let hex (k : Int) (s : σ) (then_ : Bool → σ → Prop) : Prop := Then (W.op .add [i, W.int k] s) R fun j s => Then (W.op .item [line, j] s) R fun x s =>
    Then (inB W x (W.str (cs "0123456789abcdefABCDEF")) s) R then_
  Then (cmpB W "<" i n s) R fun more s =>
  if more then Then (W.op .item [line, i] s) R fun c s => Then (cmpB W "!=" c (W.str (cs "=")) s) R fun other s =>
    if other then goOn c 1 s
    else Then (W.op .add [i, W.int 1] s) R fun j s => Then (eqX W j n s) R fun soft s =>
    if soft then Then (W.prim "+=" [i, W.int 1] s) R fun i s => again (decoded, i) s
    else Then (W.op .add [i, W.int 2] s) R fun j s => Then (cmpB W "<" j n s) R fun two s =>
    if two then hex 1 s fun h1 s => if h1 then hex 2 s fun h2 s =>
        if h2 then Then (W.op .add [i, W.int 3] s) R fun j s => Then (W.op .slice [line, i, j] s) R fun t s =>
          Then (W.call (W.glob "unquote") [t] s) R fun u s => goOn u 3 s
        else goOn c 1 s
      else goOn c 1 s
    else goOn c 1 s
  else k decoded s

theorem dePass_iff (W : XWorld σ O) (eol line n : O) {α : Type} (R : Out σ O α) (v : O × O) (s : σ) (again : O × O → σ → Prop) (k : O → σ → Prop) :
    DecodeThen W eol line n R v s again k ↔ Then (dePass W eol line n v s) R (onward again k) := by
  simp only [dePass, dePair, dePassEnd, hexAt, DecodeThen, then_bind, then_ite, then_pure, onward_inl, onward_inr, g, Bool.false_eq_true, ite_false]

/-- `line = line.rstrip()`. If nothing is left `decoded + eol`; else the passes from `i = 0`, with `n = len(line)`. -/
def DecodeLine (W : XWorld σ O) (fuel : Nat) (eol : O) {α : Type} (R : Out σ O α) (decoded line : O) (s : σ) (again : O → σ → Prop) : Prop :=
  Then (W.op (.meth "rstrip") [line] s) R fun line s => Then (W.truth line s) R fun some_ s =>
  if some_ then Then (W.call (W.glob "len") [line] s) R fun n s => LoopThen (DecodeThen W eol line n R) R again fuel (decoded, W.int 0) s
  else Then (W.prim "+=" [decoded, eol] s) R again

theorem deLine_iff (W : XWorld σ O) (fuel : Nat) (eol : O) {α : Type} (R : Out σ O α) (decoded line : O) (s : σ) (again : O → σ → Prop) :
    DecodeLine W fuel eol R decoded line s again ↔ Then (deLine W fuel eol decoded line s) R again := by
  simp only [deLine, DecodeLine, then_bind, then_ite, g]
  refine then_congr fun line s => then_congr fun t s => ite_iff (then_congr fun n s => ?_) Iff.rfl
  exact loop_iff (fun v => v) (fun v s again' => dePass_iff W eol line n R v s again' again) fuel _ s
end

def decodeP (fuel : Nat) : Fn Two := fun W (encoded, eol) => do
  if ← W.truth encoded then
    let it ← W.op .iter [← W.op (.meth "splitlines") [encoded]]
    let decoded ← forX W it (deLine W fuel eol) fuel (W.str [])
    let nl ← inB W (← W.op .item [encoded, W.int (-1)]) (W.str (cs "\r\n"))
    let cut ← if nl then pure false else do W.truth (← W.op (.meth "endswith") [decoded, eol])
    if cut then W.op .slice [decoded, W.none, ← W.prim "neg" [← g W "len" [eol]]]
    else return decoded
  else return encoded

/-- A false `encoded` is given back. Else the lines of `encoded.splitlines()` are met in turn (`DecodeLine`) with `decoded = ''` at first. At the end,
if `encoded[-1]` is not in `'\r\n'` and `decoded.endswith(eol)`, the result is `decoded[:-len(eol)]`; else `decoded`. -/
def DecodeSteps (fuel : Nat) : Steps Two := fun W a s R =>
  let eol := a.2
  Then (W.truth a.1 s) R fun some_ s =>
  if some_ then
    Then (W.op (.meth "splitlines") [a.1] s) R fun lines s => Then (W.op .iter [lines] s) R fun it s =>
    ForThen W it R (fun decoded line s again => DecodeLine W fuel eol R decoded line s again)
      (fun decoded s => Then (W.op .item [a.1, W.int (-1)] s) R fun c s => Then (inB W c (W.str (cs "\r\n")) s) R fun nl s =>
        if nl then R = (.ok decoded, s)
        else Then (W.op (.meth "endswith") [decoded, eol] s) R fun e s => Then (W.truth e s) R fun cut s =>
          if cut then Then (W.call (W.glob "len") [eol] s) R fun n s => Then (W.prim "neg" [n] s) R fun n s => R = W.op .slice [decoded, W.none, n] s
          else R = (.ok decoded, s)) fuel (W.str []) s
  else R = (.ok a.1, s)

theorem decode_exact (fuel : Nat) : Exact (DecodeSteps fuel) (decodeP fuel) := Fixes.exact fun σ O W a s R => by
  rw [← then_last (decodeP fuel W a s) R]
  simp only [decodeP, DecodeSteps, then_bind, then_ite, then_pure, g]
  refine then_congr fun small s => ite_iff ?_ Iff.rfl
  refine then_congr fun lines s => then_congr fun it s => ?_
  refine Iff.trans (for_iff (fun b y s again => deLine_iff W fuel _ R b y s again) _ fuel _ s) (then_congr fun l s => then_congr fun c s => then_congr fun nl s => ?_)
  cases nl <;> simp only [Bool.false_eq_true, ite_false, ite_true, then_last]

end PyLean.TextLibs.Em
