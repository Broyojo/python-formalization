import PyLean.TextLibs.Ck.Base

/-!
The functions of Lib/email/quoprimime.py, CPython 3.15.2, over arbitrary objects (JsonMod/AnyProg.lean, Gp/Base.lean).

`"!="`, `"<"`, `"<="`, `">="`, `"+="` and `"neg"` of `prim` are the operators, `"setitem"` is `a[b] = c`. The tables `_QUOPRI_HEADER_MAP`,
`_QUOPRI_BODY_MAP`, `_QUOPRI_MAP` and `_QUOPRI_BODY_ENCODE_MAP`, the builtins `chr`, `ord`, `int`, `len` and the functions `quote` and
`unquote` of the module are globals; the constant strings `CRLF` and `hexdigits` are their values.
-/

namespace PyLean.TextLibs.Em

open PyLean PyLean.JsonMod PyLean.JsonMod.Any PyLean.TextLibs.Gp PyLean.TextLibs.Ck
open PyLean.JsonMod.DecObj (JM Exn Out Then raise lift bind_run pure_run raise_run ite_run)

/-! ### `header_check`, `body_check`, :74-81 -/

/-- `chr(octet) != MAP[octet]`. -/
def checkP (map : String) : Fn Gp.One := fun W octet => do
  let c ← g W "chr" [octet]
  let e ← W.op .item [W.glob map, octet]
  W.prim "!=" [c, e]

/-- `chr(octet)`, then `MAP[octet]`; the result is that of `!=` on the two, as it is. -/
def CheckSteps (map : String) : Steps Gp.One := fun W octet s R =>
  Then (W.call (W.glob "chr") [octet] s) R fun c s => Then (W.op .item [W.glob map, octet] s) R fun e s => R = W.prim "!=" [c, e] s

theorem check_exact (map : String) : Exact (CheckSteps map) (checkP map) := Fixes.exact fun σ O W a s R => by
  rw [← then_last (checkP map W a s) R]
  simp only [checkP, CheckSteps, then_bind, g]
  simp only [then_last]

/-! ### `header_length`, `body_length`, :84-104 -/

section
variable {σ O : Type}
/-- An item of the generator: `len(MAP[octet])`. -/
def lenItem (W : XWorld σ O) (map : String) (octet : O) : JM σ O O :=
  inGen W (do g W "len" [← W.op .item [W.glob map, octet]])
end

/-- `sum(len(MAP[octet]) for octet in bytearray)`. -/
def lengthP (map : String) (n : Nat) : Fn Gp.One := fun W bytearray => do
  let it ← W.op .iter [bytearray]
  forX W it (fun acc octet => do W.op .add [acc, ← lenItem W map octet]) n (W.int 0)

/-- `iter(bytearray)`; for its items in turn `len(MAP[octet])` is made and added to the sum so far, which begins as 0; at the end the sum is
the result. A `StopIteration` of the item or of `len` goes out as a `RuntimeError`, every other exception as it is. -/
def LengthSteps (map : String) (n : Nat) : Steps Gp.One := fun W bytearray s R =>
  Then (W.op .iter [bytearray] s) R fun it s =>
  ForThen W it R (fun acc octet s again =>
      GenThen W (W.op .item [W.glob map, octet] s) R fun e s => GenThen W (W.call (W.glob "len") [e] s) R fun l s =>
      Then (W.op .add [acc, l] s) R again)
    (fun acc s => R = (.ok acc, s)) n (W.int 0) s

theorem length_exact (map : String) (n : Nat) : Exact (LengthSteps map n) (lengthP map n) := Fixes.exact fun σ O W a s R => by
  rw [← then_last (lengthP map n W a s) R]
  simp only [lengthP, LengthSteps, then_bind]
  refine then_congr fun it s => for_iff (fun b y s again => ?_) _ n _ s
  simp only [then_bind, lenItem, gen_bind, g]

/-! ### `_max_append`, :107-115 -/

section
variable {σ O : Type}
/-- `L.append(s.lstrip())`: the method is looked up before `lstrip` runs. -/
def appendStripped (W : XWorld σ O) (L s : O) : JM σ O O := do
  let f ← W.getattr L "append"
  let t ← W.op (.meth "lstrip") [s]
  let _ ← W.call f [t]
  return W.none

def AppendStripped (W : XWorld σ O) (L t : O) (s : σ) (R : Out σ O O) : Prop :=
  Then (W.getattr L "append" s) R fun f s => Then (W.op (.meth "lstrip") [t] s) R fun t s => Then (W.call f [t] s) R fun _ s => R = (.ok W.none, s)

theorem append_iff (W : XWorld σ O) (L t : O) (s : σ) (R : Out σ O O) :
    Then (appendStripped W L t s) R (fun a s => R = (.ok a, s)) ↔ AppendStripped W L t s R := by
  simp only [appendStripped, AppendStripped, then_bind, then_pure]
end

def maxAppendP : Fn Gp.Four := fun W (L, s, maxlen, extra) => do
  let s ← if ← W.isinst s "str" then pure s else g W "chr" [s]
  if ← W.truth L then
    let last ← W.op .item [L, W.int (-1)]
    let a ← g W "len" [last]
    let b ← g W "len" [s]
    if ← cmpB W "<=" (← W.op .add [a, b]) maxlen then
      let last ← W.op .item [L, W.int (-1)]
      let t ← W.op .add [extra, s]
      let u ← W.prim "+=" [last, t]
      let _ ← W.prim "setitem" [L, W.int (-1), u]
      return W.none
    else appendStripped W L s
  else appendStripped W L s

/-- Something that is no `str` is replaced by `chr(s)`. If `L` is true and `len(L[-1]) + len(s) <= maxlen`, `L[-1] += extra + s`, with `L[-1]`
read again; the lengths do not count `extra`. Else `L.append(s.lstrip())`. None. -/
def MaxAppendSteps : Steps Gp.Four := fun W a s R =>
  let L := a.1; let maxlen := a.2.2.1; let extra := a.2.2.2
  let rest (t : _) (s : _) : Prop :=
    Then (W.truth L s) R fun some_ s =>
    if some_ then
      Then (W.op .item [L, W.int (-1)] s) R fun last s => Then (W.call (W.glob "len") [last] s) R fun n s =>
      Then (W.call (W.glob "len") [t] s) R fun m s => Then (W.op .add [n, m] s) R fun sum s => Then (cmpB W "<=" sum maxlen s) R fun fits s =>
      if fits then
        Then (W.op .item [L, W.int (-1)] s) R fun last s => Then (W.op .add [extra, t] s) R fun u s => Then (W.prim "+=" [last, u] s) R fun v s =>
        Then (W.prim "setitem" [L, W.int (-1), v] s) R fun _ s => R = (.ok W.none, s)
      else AppendStripped W L t s R
    else AppendStripped W L t s R
  Then (W.isinst a.2.1 "str" s) R fun isStr s => if isStr then rest a.2.1 s else Then (W.call (W.glob "chr") [a.2.1] s) R rest

theorem maxAppend_exact : Exact MaxAppendSteps maxAppendP := Fixes.exact fun σ O W a s R => by
  rw [← then_last (maxAppendP W a s) R]
  simp only [maxAppendP, MaxAppendSteps, then_bind, then_ite, then_pure, g, append_iff]

/-! ### `unquote`, `quote`, `_unquote_match`, `header_decode`, :118-124, :285-300 -/

/-- `chr(int(s[1:3], 16))`. -/
def unquoteP : Fn Gp.One := fun W t => do
  let u ← W.op .slice [t, W.int 1, W.int 3]
  let i ← g W "int" [u, W.int 16]
  g W "chr" [i]
def UnquoteSteps : Steps Gp.One := fun W t s R =>
  Then (W.op .slice [t, W.int 1, W.int 3] s) R fun u s => Then (W.call (W.glob "int") [u, W.int 16] s) R fun i s => R = W.call (W.glob "chr") [i] s

theorem unquote_exact : Exact UnquoteSteps unquoteP := Fixes.exact fun σ O W a s R => by
  rw [← then_last (unquoteP W a s) R]
  simp only [unquoteP, UnquoteSteps, then_bind, g]
  simp only [then_last]

/-- `_QUOPRI_MAP[ord(c)]`. -/
def quoteP : Fn Gp.One := fun W c => do W.op .item [W.glob "_QUOPRI_MAP", ← g W "ord" [c]]
def QuoteSteps : Steps Gp.One := fun W c s R => Then (W.call (W.glob "ord") [c] s) R fun i s => R = W.op .item [W.glob "_QUOPRI_MAP", i] s

theorem quote_exact : Exact QuoteSteps quoteP := Fixes.exact fun σ O W a s R => by
  rw [← then_last (quoteP W a s) R]
  simp only [quoteP, QuoteSteps, then_bind, g]
  simp only [then_last]

/-- `unquote(match.group(0))`. -/
def unquoteMatchP : Fn Gp.One := fun W m => do g W "unquote" [← W.op (.meth "group") [m, W.int 0]]
def UnquoteMatchSteps : Steps Gp.One := fun W m s R =>
  Then (W.op (.meth "group") [m, W.int 0] s) R fun t s => R = W.call (W.glob "unquote") [t] s

theorem unquoteMatch_exact : Exact UnquoteMatchSteps unquoteMatchP := Fixes.exact fun σ O W a s R => by
  rw [← then_last (unquoteMatchP W a s) R]
  simp only [unquoteMatchP, UnquoteMatchSteps, then_bind, g]
  simp only [then_last]

/-- `re.sub(r'=[a-fA-F0-9]{2}', _unquote_match, s.replace('_', ' '), flags=re.ASCII)`; a keyword argument is a pair of its name and value. -/
def headerDecodeP : Fn Gp.One := fun W t => do
  let t ← W.op (.meth "replace") [t, W.str (cs "_"), W.str (cs " ")]
  g W "re.sub" [W.str (cs "=[a-fA-F0-9]{2}"), W.glob "_unquote_match", t, W.tuple [W.str (cs "flags"), W.glob "re.ASCII"]]
def HeaderDecodeSteps : Steps Gp.One := fun W t s R =>
  Then (W.op (.meth "replace") [t, W.str (cs "_"), W.str (cs " ")] s) R fun t s =>
  R = W.call (W.glob "re.sub") [W.str (cs "=[a-fA-F0-9]{2}"), W.glob "_unquote_match", t, W.tuple [W.str (cs "flags"), W.glob "re.ASCII"]] s

theorem headerDecode_exact : Exact HeaderDecodeSteps headerDecodeP := Fixes.exact fun σ O W a s R => by
  rw [← then_last (headerDecodeP W a s) R]
  simp only [headerDecodeP, HeaderDecodeSteps, then_bind, g]
  simp only [then_last]

/-! ### `header_encode`, :127-145 -/

section
variable {σ O : Type}
/-- `'=?%s?X?%s?=' % (charset, encoded)`, which is compiled as an f-string: the text of `charset` is made first. -/
def chromeP (W : XWorld σ O) (x : String) (charset encoded : O) : JM σ O O := do
  let c ← strF W charset
  let e ← strF W encoded
  return W.str (cs "=?" ++ c ++ cs x ++ e ++ cs "?=")
def ChromeIs (W : XWorld σ O) (x : String) (charset encoded : O) (s : σ) (R : Out σ O O) : Prop :=
  Then (strF W charset s) R fun c s => Then (strF W encoded s) R fun e s => R = (.ok (W.str (cs "=?" ++ c ++ cs x ++ e ++ cs "?=")), s)
theorem chrome_iff (W : XWorld σ O) (x : String) (c e : O) (s : σ) (R : Out σ O O) :
    Then (chromeP W x c e s) R (fun a s => R = (.ok a, s)) ↔ ChromeIs W x c e s R := by
  simp only [chromeP, ChromeIs, then_bind, then_pure]
end

def headerEncodeP : Fn Two := fun W (header_bytes, charset) => do
  if ← W.truth header_bytes then
    let t ← W.op (.meth "decode") [header_bytes, W.str (cs "latin1")]
    let e ← W.op (.meth "translate") [t, W.glob "_QUOPRI_HEADER_MAP"]
    chromeP W "?q?" charset e
  else return W.str []

/-- `''` for something false. Else `=?{charset}?q?{e}?=` with `e = header_bytes.decode('latin1').translate(_QUOPRI_HEADER_MAP)`. -/
def HeaderEncodeSteps : Steps Two := fun W a s R =>
  Then (W.truth a.1 s) R fun t s =>
  if t then
    Then (W.op (.meth "decode") [a.1, W.str (cs "latin1")] s) R fun t s =>
    Then (W.op (.meth "translate") [t, W.glob "_QUOPRI_HEADER_MAP"] s) R fun e s => ChromeIs W "?q?" a.2 e s R
  else R = (.ok (W.str []), s)

theorem headerEncode_exact : Exact HeaderEncodeSteps headerEncodeP := Fixes.exact fun σ O W a s R => by
  rw [← then_last (headerEncodeP W a s) R]
  simp only [headerEncodeP, HeaderEncodeSteps, then_bind, then_ite, then_pure, chrome_iff]

end PyLean.TextLibs.Em
