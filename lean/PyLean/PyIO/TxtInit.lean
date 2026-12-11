import PyLean.PyIO.Txt

/-!
`TextIOWrapper.__init__` (:2090-2120), `_check_newline` (:2122-2126) over values,
`_configure` (:2128-2153) and `reconfigure` (:2201-2242), over the same abstract objects as
`PyIO/Txt.lean`.
-/

namespace PyLean.PyIO.Txt

open Dlg (Exc R)

variable {σ : Type}

/-- `fmt % v` for a format with one `%r` (`"<pre>%r<post>"`): a tuple supplies the
arguments (one element is formatted, none or several are `TypeError`s), any other value is
the one argument. -/
def pctR (env : Env σ) (pre post : String) (v : PV) : M σ String :=
  match v with
  | .tup [x] => do let r ← pyRepr env x; pure (pre ++ r ++ post)
  | .tup [] => raise "TypeError" "not enough arguments for format string (got 0)"
  | .tup l => raise "TypeError"
      ("not all arguments converted during string formatting (required 1, got " ++ toString l.length ++ ")")
  | v => do let r ← pyRepr env v; pure (pre ++ r ++ post)

/-- `repr(type(v))`; an object's class is `typeRepr` of its name (`Env`-independent: a
class's repr runs no code, metaclasses out of scope). -/
def typeRepr (objRepr : String → String) : PV → String
  | .obj c _ => objRepr c
  | v => "<class '" ++ v.tn ++ "'>"

/-- `newline in (None, "", "\n", "\r", "\r\n")` -/
def legalNewline : PV → Bool
  | .none => true
  | .str s => s = [] || s = [10] || s = [13] || s = [13, 10]
  | _ => false

/-- `_check_newline(newline)` (:2122-2126). `objRepr` is `repr` of a class named `c`. -/
def checkNewline (env : Env σ) (objRepr : String → String) (newline : PV) : M σ Unit := do
  match newline with
  | .none | .str _ => pure ()
  | v => raise "TypeError" ("illegal newline type: " ++ typeRepr objRepr v)
  if !legalNewline newline then
    let r ← pyRepr env newline
    raise "ValueError" ("illegal newline value: " ++ r)

/-- `_configure(encoding, errors, newline, line_buffering, write_through)` (:2128-2153). -/
def configure (env : Env σ) (encoding errors newline lineBuffering writeThrough : PV) : M σ Unit := do
  -- :2130-2134
  setW fun w => { w with encoding := encoding, errors := errors, encoder := PV.none, decoder := PV.none, b2c := ⟨0, 0⟩ }
  -- :2136-2140
  let nt ← truth env newline
  setW fun w => { w with readuniversal := !nt }
  setW fun w => { w with readtranslate := newline.isNone }
  setW fun w => { w with readnl := newline }
  setW fun w => { w with writetranslate := match newline with | .str [] => false | _ => true }
  let wn ← if ← truth env newline then pure newline else pure (PV.str env.linesep)
  setW fun w => { w with writenl := wn }
  -- :2142-2143
  setW fun w => { w with lineBuffering := lineBuffering, writeThrough := writeThrough }
  -- :2146-2153 `if self._seekable and self.writable():`
  let go ← if ← truth env (← getW).seekable then do
      let wr ← callM env (← getW).buffer "writable" []
      truth env wr
    else pure false
  if go then
    let position ← callM env (← getW).buffer "tell" []
    if !position.eq0 then
      fun s =>
        let body : M σ Unit := do
          let e ← getEncoder env
          discard (callM env e "setstate" [.int 0])
        match body s with
        | .error e s => if e.isa "LookupError" then .ok () s else .error e s
        | .ok _ s => .ok () s

/-- `__init__(buffer, encoding, errors, newline, line_buffering, write_through)`
(:2090-2120). -/
def initWith (env : Env σ) (objRepr : String → String)
    (buffer encoding errors newline lineBuffering writeThrough : PV) : M σ Unit := do
  checkNewline env objRepr newline
  -- :2093-2096
  let encoding ← env.textEncoding encoding
  let encoding ← match encoding with
    | .str [108, 111, 99, 97, 108, 101] => env.localeEncoding
    | e => pure e
  -- :2098-2103
  match encoding with
  | .str _ => pure ()
  | e => do let m ← pctR env "invalid encoding: " "" e; raise "ValueError" m
  if !(← env.isTextEncoding encoding) then
    let m ← pctR env "" " is not a text encoding" encoding
    raise "LookupError" m
  -- :2105-2111
  let errors ← match errors with
    | .none => pure (PV.str [115, 116, 114, 105, 99, 116])
    | .str e => do
      match env.lookupError with
      | some f => f (.str e)
      | none => pure ()
      pure (PV.str e)
    | e => do let m ← pctR env "invalid errors: " "" e; raise "ValueError" m
  -- :2113-2118
  setW fun w => { w with buffer := buffer }
  setW fun w => { w with decoded := .str [], used := 0, snapshot := .none }
  let sk ← callM env (← getW).buffer "seekable" []
  setW fun w => { w with seekable := sk, telling := sk }
  -- `hasattr(self.buffer, 'read1')`
  let h1 ← fun s => match gattr env s.w.buffer "read1" s with
    | .error e s => if e.isa "AttributeError" then .ok false s else .error e s
    | .ok _ s => .ok true s
  setW fun w => { w with hasRead1 := h1 }
  -- :2119-2120
  configure env encoding errors newline lineBuffering writeThrough

/-- `__init__` with the difftest's class `Opq` defined in module `__main__`. -/
def init (env : Env σ) (buffer encoding errors newline lineBuffering writeThrough : PV) : M σ Unit :=
  initWith env (fun c => "<class '__main__." ++ c ++ "'>") buffer encoding errors newline
    lineBuffering writeThrough

/-- `reconfigure(*, encoding, errors, newline, line_buffering, write_through)`
(:2201-2242); `newline = none` is the default `Ellipsis`. -/
def reconfigureWith (env : Env σ) (objRepr : String → String)
    (encoding errors : PV) (newline : Option PV) (lineBuffering writeThrough : PV) : M σ Unit := do
  -- :2207-2212
  if !(← getW).decoder.isNone && (!encoding.isNone || !errors.isNone || newline.isSome) then
    raise "UnsupportedOperation"
      "It is not possible to set the encoding or newline of stream after the first read"
  -- :2214-2220
  let errors ← match errors with
    | .none => if encoding.isNone then pure (← getW).errors else pure (PV.str [115, 116, 114, 105, 99, 116])
    | .str e => pure (PV.str e)
    | e => do let m ← pctR env "invalid errors: " "" e; raise "TypeError" m
  -- :2222-2228
  let encoding ← match encoding with
    | .none => pure (← getW).encoding
    | .str [108, 111, 99, 97, 108, 101] => env.localeEncoding
    | .str e => pure (PV.str e)
    | e => do let m ← pctR env "invalid encoding: " "" e; raise "TypeError" m
  -- :2230-2232
  let newline ← match newline with
    | none => pure (← getW).readnl
    | some n => pure n
  checkNewline env objRepr newline
  -- :2234-2237
  let lineBuffering ← if lineBuffering.isNone then pure (← getW).lineBuffering else pure lineBuffering
  let writeThrough ← if writeThrough.isNone then pure (← getW).writeThrough else pure writeThrough
  -- :2239-2241
  flush env
  configure env encoding errors newline lineBuffering writeThrough

def reconfigure (env : Env σ) (encoding errors : PV) (newline : Option PV) (lineBuffering writeThrough : PV) :
    M σ Unit :=
  reconfigureWith env (fun c => "<class '__main__." ++ c ++ "'>") encoding errors newline lineBuffering
    writeThrough

end PyLean.PyIO.Txt
