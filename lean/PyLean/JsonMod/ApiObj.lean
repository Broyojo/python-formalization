import PyLean.JsonMod.DecObjLaws
import PyLean.JsonMod.Api

/-!
`dump`, `dumps`, `detect_encoding`, `load` and `loads` (Lib/json/__init__.py, CPython 3.15.2) as programs over the state
that user code can see. `JM`, `Exn` and `JWorld` are those of DecObj.lean: an object is a value of any type, and every
operation on one that can run code of a user is any function of the state, so it can raise any exception, change anything
and answer differently the next time.

`cls`, every other argument, `fp`, the document and what `encode`, `iterencode` and `decode` return are any objects. The
arguments are bound: a parameter left out has its default, `dumpDefaults` or `None`, and `kw` holds the other keywords in
the order of the call, none of which has the name of a parameter. `x is None` and `not kw` run no code.

The names `JSONEncoder`, `JSONDecoder`, `JSONDecodeError`, `loads`, `_default_encoder` and `_default_decoder` are globals
(`glob`), and calling one is a call like any other; what `JSONDecodeError(...)` returns is an exception, as `raise` needs. `detect_encoding` is called as its body. The loop of `dump` has fuel;
`Exn.fuel` is never an outcome of Python. Not modelled: the `__context__` of an exception.
-/

namespace PyLean.JsonMod.ApiObj

open PyLean PyLean.JsonMod PyLean.JsonMod.DecObj

/-- `JWorld` with the operations that only `Lib/json/__init__.py` uses. -/
structure IWorld (σ O : Type) extends JWorld σ O where
  tuple : List O → O
  bytes : List Nat → O
  /-- A new `TypeError` with this text. -/
  typeError : PStr → O
  isinstance : O → O → JM σ O Bool
  /-- `f'{o}'` -/
  format : O → JM σ O PStr
  len : O → JM σ O Int
  /-- `o[i]` -/
  item : O → Int → JM σ O O
  iter : O → JM σ O O
  /-- The step of a `for` loop: `none` at the end, a `StopIteration`. -/
  next : O → JM σ O (Option O)

/-- The arguments of `dumps`, and of `dump` besides `fp`. -/
structure DumpArgs (O : Type) where
  skipkeys : O
  ensureAscii : O
  checkCircular : O
  allowNan : O
  cls : O
  indent : O
  separators : O
  default : O
  sortKeys : O
  kw : List (String × O)

/-- The arguments of `loads` and `load` besides the first. -/
structure LoadArgs (O : Type) where
  cls : O
  objectHook : O
  parseFloat : O
  parseInt : O
  parseConstant : O
  objectPairsHook : O
  arrayHook : O
  kw : List (String × O)

section
variable {σ O : Type}

/-- The defaults of the signatures, Lib/json/__init__.py:119-121 and :184-186. -/
def dumpDefaults (W : IWorld σ O) : DumpArgs O :=
  ⟨W.glob "False", W.glob "True", W.glob "True", W.glob "True", W.none, W.none, W.none, W.none, W.glob "False", []⟩

/-- The defaults of the signatures, Lib/json/__init__.py:277-279 and :313-315. -/
def loadDefaults (W : IWorld σ O) : LoadArgs O := ⟨W.none, W.none, W.none, W.none, W.none, W.none, W.none, []⟩

/-! ### `dumps` and `dump` -/

/-- The test for the cached encoder, Lib/json/__init__.py:166-169 and :230-233. -/
def fastDump (W : IWorld σ O) (a : DumpArgs O) : JM σ O Bool := do
  let b ← W.truth a.skipkeys
  if b = true then pure false else do
  let b ← W.truth a.ensureAscii
  if b = false then pure false else do
  let b ← W.truth a.checkCircular
  if b = false then pure false else do
  let b ← W.truth a.allowNan
  if b = false then pure false else
  if W.isNone a.cls = false then pure false else
  if W.isNone a.indent = false then pure false else
  if W.isNone a.separators = false then pure false else
  if W.isNone a.default = false then pure false else do
  let b ← W.truth a.sortKeys
  if b = true then pure false else pure a.kw.isEmpty

/-- `_default_encoder.<meth>(obj)` or `cls(skipkeys=skipkeys, ...).<meth>(obj)`, Lib/json/__init__.py:166-177 with
`iterencode` and :230-241 with `encode`. -/
def encodeVia (W : IWorld σ O) (meth : String) (obj : O) (a : DumpArgs O) : JM σ O O := do
  let fast ← fastDump W a
  if fast = true then do
    let m ← W.getattr (W.glob "_default_encoder") meth
    W.call m [obj] []
  else do
    let cls := if W.isNone a.cls = true then W.glob "JSONEncoder" else a.cls
    let enc ← W.call cls [] ([("skipkeys", a.skipkeys), ("ensure_ascii", a.ensureAscii),
      ("check_circular", a.checkCircular), ("allow_nan", a.allowNan), ("indent", a.indent),
      ("separators", a.separators), ("default", a.default), ("sort_keys", a.sortKeys)] ++ a.kw)
    let m ← W.getattr enc meth
    W.call m [obj] []

/-- `dumps(obj, ...)`, Lib/json/__init__.py:184-241. -/
def dumps (W : IWorld σ O) (obj : O) (a : DumpArgs O) : JM σ O O := encodeVia W "encode" obj a

/-- `for chunk in <it>: fp.write(chunk)`, Lib/json/__init__.py:180-181. -/
def writeLoop (W : IWorld σ O) (fp it : O) : Nat → JM σ O Unit
  | 0 => raise .fuel
  | n + 1 => do
    match ← W.next it with
    | none => pure ()
    | some chunk => do
      let m ← W.getattr fp "write"
      let _ ← W.call m [chunk] []
      writeLoop W fp it n

/-- `dump(obj, fp, ...)`, Lib/json/__init__.py:119-181. -/
def dump (W : IWorld σ O) (fuel : Nat) (obj fp : O) (a : DumpArgs O) : JM σ O Unit := do
  let iterable ← encodeVia W "iterencode" obj a
  let it ← W.iter iterable
  writeLoop W fp it fuel

/-! ### `detect_encoding` -/

/-- `if <test>` for a test that is a call. -/
def callTruth (W : IWorld σ O) (f : O) (args : List O) : JM σ O Bool := do
  let r ← W.call f args []
  W.truth r

/-- `if o[i]` -/
def itemTruth (W : IWorld σ O) (o : O) (i : Int) : JM σ O Bool := do
  let r ← W.item o i
  W.truth r

/-- `detect_encoding(b)`, Lib/json/__init__.py:247-274. -/
def detect (W : IWorld σ O) (b : O) : JM σ O O := do
  let bstartswith ← W.getattr b "startswith"
  let t ← callTruth W bstartswith [W.tuple [W.bytes bomU32Be, W.bytes bomU32Le]]
  if t = true then pure (W.text (cs "utf-32")) else do
  let t ← callTruth W bstartswith [W.tuple [W.bytes bomU16Be, W.bytes bomU16Le]]
  if t = true then pure (W.text (cs "utf-16")) else do
  let t ← callTruth W bstartswith [W.bytes bomUtf8]
  if t = true then pure (W.text (cs "utf-8-sig")) else do
  let n ← W.len b
  if n ≥ 4 then do
    let b0 ← itemTruth W b 0
    if b0 = false then do
      let b1 ← itemTruth W b 1
      pure (W.text (cs (if b1 = true then "utf-16-be" else "utf-32-be")))
    else do
    let b1 ← itemTruth W b 1
    if b1 = false then do
      let b2 ← itemTruth W b 2
      if b2 = true then pure (W.text (cs "utf-16-le")) else do
      let b3 ← itemTruth W b 3
      pure (W.text (cs (if b3 = true then "utf-16-le" else "utf-32-le")))
    else pure (W.text (cs "utf-8"))
  else do
  let n ← W.len b
  if n = 2 then do
    let b0 ← itemTruth W b 0
    if b0 = false then pure (W.text (cs "utf-16-be")) else do
    let b1 ← itemTruth W b 1
    if b1 = false then pure (W.text (cs "utf-16-le")) else pure (W.text (cs "utf-8"))
  else pure (W.text (cs "utf-8"))

/-! ### `loads` and `load` -/

/-- The test for the cached decoder, Lib/json/__init__.py:367-370. -/
def fastLoad (W : IWorld σ O) (a : LoadArgs O) : Bool :=
  W.isNone a.cls && W.isNone a.objectHook && W.isNone a.parseInt && W.isNone a.parseFloat && W.isNone a.parseConstant &&
    W.isNone a.objectPairsHook && W.isNone a.arrayHook && a.kw.isEmpty

/-- The keywords for `cls`, Lib/json/__init__.py:374-385. `kw[name] = v` adds a new item: `name` is a parameter of `loads`,
so `kw` has no item of that name. -/
def loadKws (W : IWorld σ O) (a : LoadArgs O) : List (String × O) :=
  let kw := a.kw
  let kw := if W.isNone a.objectHook = false then kw ++ [("object_hook", a.objectHook)] else kw
  let kw := if W.isNone a.objectPairsHook = false then kw ++ [("object_pairs_hook", a.objectPairsHook)] else kw
  let kw := if W.isNone a.arrayHook = false then kw ++ [("array_hook", a.arrayHook)] else kw
  let kw := if W.isNone a.parseFloat = false then kw ++ [("parse_float", a.parseFloat)] else kw
  let kw := if W.isNone a.parseInt = false then kw ++ [("parse_int", a.parseInt)] else kw
  if W.isNone a.parseConstant = false then kw ++ [("parse_constant", a.parseConstant)] else kw

/-- `loads` once `s` is a `str`, Lib/json/__init__.py:367-386. -/
def decodeVia (W : IWorld σ O) (s : O) (a : LoadArgs O) : JM σ O O :=
  if fastLoad W a = true then do
    let m ← W.getattr (W.glob "_default_decoder") "decode"
    W.call m [s] []
  else do
    let cls := if W.isNone a.cls = true then W.glob "JSONDecoder" else a.cls
    let dec ← W.call cls [] (loadKws W a)
    let m ← W.getattr dec "decode"
    W.call m [s] []

/-- `loads(s, ...)`, Lib/json/__init__.py:313-386. -/
def loads (W : IWorld σ O) (s : O) (a : LoadArgs O) : JM σ O O := do
  let isStr ← W.isinstance s (W.glob "str")
  if isStr = true then do
    let m ← W.getattr s "startswith"
    let bom ← callTruth W m [W.text [0xfeff]]
    if bom = true then do
      let e ← W.call (W.glob "JSONDecodeError") [W.text (cs "Unexpected UTF-8 BOM (decode using utf-8-sig)"), s, W.int 0] []
      raise (.obj e)
    else decodeVia W s a
  else do
    let isBytes ← W.isinstance s (W.tuple [W.glob "bytes", W.glob "bytearray"])
    if isBytes = false then do
      let c ← W.getattr s "__class__"
      let n ← W.getattr c "__name__"
      let t ← W.format n
      raise (.obj (W.typeError (cs "the JSON object must be str, bytes or bytearray, not " ++ t)))
    else do
      let m ← W.getattr s "decode"
      let enc ← detect W s
      let s ← W.call m [enc, W.text (cs "surrogatepass")] []
      decodeVia W s a

/-- `load(fp, ...)`, Lib/json/__init__.py:277-310. -/
def load (W : IWorld σ O) (fp : O) (a : LoadArgs O) : JM σ O O := do
  let m ← W.getattr fp "read"
  let s ← W.call m [] []
  W.call (W.glob "loads") [s] ([("cls", a.cls), ("object_hook", a.objectHook), ("parse_float", a.parseFloat),
    ("parse_int", a.parseInt), ("parse_constant", a.parseConstant), ("object_pairs_hook", a.objectPairsHook),
    ("array_hook", a.arrayHook)] ++ a.kw)

end

end PyLean.JsonMod.ApiObj
