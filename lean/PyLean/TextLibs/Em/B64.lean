import PyLean.TextLibs.Em.Quo

/-!
The functions of Lib/email/base64mime.py, CPython 3.15.2, over arbitrary objects. `divmod`, `len`, `bytes`, `b64encode`, `b2a_base64` and
`a2b_base64` are globals; a keyword argument is a pair of its name and value.
-/

namespace PyLean.TextLibs.Em

open PyLean PyLean.JsonMod PyLean.JsonMod.Any PyLean.TextLibs.Gp PyLean.TextLibs.Ck
open PyLean.JsonMod.DecObj (JM Exn Out Then raise lift bind_run pure_run raise_run ite_run)

/-! ### `header_length`, :49-56 -/

def b64LengthP : Fn Gp.One := fun W bytearray => do
  let n ← g W "len" [bytearray]
  let d ← g W "divmod" [n, W.int 3]
  let (groups_of_3, leftover) ← W.unpack2 d
  let n ← W.prim "*" [groups_of_3, W.int 4]
  if ← W.truth leftover then W.prim "+=" [n, W.int 4] else return n

/-- `groups_of_3, leftover = divmod(len(bytearray), 3)`; the result is `groups_of_3 * 4`, and 4 more if `leftover` is true. -/
def B64LengthSteps : Steps Gp.One := fun W a s R =>
  Then (W.call (W.glob "len") [a] s) R fun n s => Then (W.call (W.glob "divmod") [n, W.int 3] s) R fun d s => Then (W.unpack2 d s) R fun p s =>
  Then (W.prim "*" [p.1, W.int 4] s) R fun n s => Then (W.truth p.2 s) R fun t s => if t then R = W.prim "+=" [n, W.int 4] s else R = (.ok n, s)

theorem b64Length_exact : Exact B64LengthSteps b64LengthP := Fixes.exact fun σ O W a s R => by
  rw [← then_last (b64LengthP W a s) R]
  simp only [b64LengthP, B64LengthSteps, then_bind, then_ite, then_pure, g]
  simp only [then_last]

/-! ### `header_encode`, :59-70 -/

def b64HeaderP : Fn Two := fun W (header_bytes, charset) => do
  if ← W.truth header_bytes then
    let h ← if ← W.isinst header_bytes "str" then W.op (.meth "encode") [header_bytes, charset] else pure header_bytes
    let e ← g W "b64encode" [h]
    let e ← W.op (.meth "decode") [e, W.str (cs "ascii")]
    chromeP W "?b?" charset e
  else return W.str []

/-- `''` for something false. A `str` is encoded with `charset` first. The result is `=?{charset}?b?{e}?=` with `e = b64encode(...).decode('ascii')`. -/
def B64HeaderSteps : Steps Two := fun W a s R =>
  let rest (h : _) (s : _) : Prop := Then (W.call (W.glob "b64encode") [h] s) R fun e s => Then (W.op (.meth "decode") [e, W.str (cs "ascii")] s) R fun e s =>
    ChromeIs W "?b?" a.2 e s R
  Then (W.truth a.1 s) R fun t s =>
  if t then Then (W.isinst a.1 "str" s) R fun isStr s => if isStr then Then (W.op (.meth "encode") [a.1, a.2] s) R rest else rest a.1 s
  else R = (.ok (W.str []), s)

theorem b64Header_exact : Exact B64HeaderSteps b64HeaderP := Fixes.exact fun σ O W a s R => by
  rw [← then_last (b64HeaderP W a s) R]
  simp only [b64HeaderP, B64HeaderSteps, then_bind, then_ite, then_pure, g, chrome_iff]

/-! ### `body_encode`, :73-94 -/

def b64BodyP : Fn Three := fun W (t, maxlinelen, eol) => do
  if ← W.truth t then
    if ← W.truth eol then
      let e ← g W "b2a_base64" [t, W.tuple [W.str (cs "wrapcol"), maxlinelen]]
      let enc ← W.op (.meth "decode") [e, W.str (cs "ascii")]
      if ← cmpB W "!=" eol (W.str (cs "\n")) then W.op (.meth "replace") [enc, W.str (cs "\n"), eol] else return enc
    else
      let e ← g W "b2a_base64" [t, W.tuple [W.str (cs "newline"), W.bool false]]
      W.op (.meth "decode") [e, W.str (cs "ascii")]
  else return W.str []

/-- `''` for something false. For a false `eol` it is `b2a_base64(s, newline=False).decode('ascii')`: `maxlinelen` is not used. Else
`enc = b2a_base64(s, wrapcol=maxlinelen).decode('ascii')`, with `'\n'` replaced by `eol` if `eol != '\n'`. -/
def B64BodySteps : Steps Three := fun W a s R =>
  let maxlinelen := a.2.1; let eol := a.2.2
  Then (W.truth a.1 s) R fun some_ s =>
  if some_ then Then (W.truth eol s) R fun ends s =>
    if ends then Then (W.call (W.glob "b2a_base64") [a.1, W.tuple [W.str (cs "wrapcol"), maxlinelen]] s) R fun e s =>
      Then (W.op (.meth "decode") [e, W.str (cs "ascii")] s) R fun enc s => Then (cmpB W "!=" eol (W.str (cs "\n")) s) R fun other s =>
      if other then R = W.op (.meth "replace") [enc, W.str (cs "\n"), eol] s else R = (.ok enc, s)
    else Then (W.call (W.glob "b2a_base64") [a.1, W.tuple [W.str (cs "newline"), W.bool false]] s) R fun e s =>
      R = W.op (.meth "decode") [e, W.str (cs "ascii")] s
  else R = (.ok (W.str []), s)

theorem b64Body_exact : Exact B64BodySteps b64BodyP := Fixes.exact fun σ O W a s R => by
  rw [← then_last (b64BodyP W a s) R]
  simp only [b64BodyP, B64BodySteps, then_bind, then_ite, then_pure, g]
  simp only [then_last]

/-! ### `decode`, :97-109 -/

def b64DecodeP : Fn Gp.One := fun W t => do
  if ← W.truth t then
    if ← W.isinst t "str" then
      let b ← W.op (.meth "encode") [t, W.str (cs "raw-unicode-escape")]
      g W "a2b_base64" [b]
    else g W "a2b_base64" [t]
  else g W "bytes" []

/-- `bytes()` for something false; `a2b_base64` of the string itself, or for a `str` of `string.encode('raw-unicode-escape')`. -/
def B64DecodeSteps : Steps Gp.One := fun W a s R =>
  Then (W.truth a s) R fun some_ s =>
  if some_ then Then (W.isinst a "str" s) R fun isStr s =>
    if isStr then Then (W.op (.meth "encode") [a, W.str (cs "raw-unicode-escape")] s) R fun b s => R = W.call (W.glob "a2b_base64") [b] s
    else R = W.call (W.glob "a2b_base64") [a] s
  else R = W.call (W.glob "bytes") [] s

theorem b64Decode_exact : Exact B64DecodeSteps b64DecodeP := Fixes.exact fun σ O W a s R => by
  rw [← then_last (b64DecodeP W a s) R]
  simp only [b64DecodeP, B64DecodeSteps, then_bind, then_ite, g]
  simp only [then_last]

end PyLean.TextLibs.Em
