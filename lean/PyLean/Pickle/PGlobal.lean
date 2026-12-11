import PyLean.Pickle.PWhichProps
import PyLean.Pickle.UGlob

/-!
`_Pickler.__init__`, `save_global`, `_save_toplevel_by_name`, `save_type`, `_dump`, `_dumps`
and `_main` (`Lib/pickle.py`, 3.15.2) over user objects and callbacks, as in `PModel.lean`.

**`__init__`.** `protocol` is `None`, an `int` (or `bool`), a `float` (exact binary64), or any
other object, whose comparisons with the ints the source writes (`protocol < 0`, `0 <= protocol`,
`protocol <= HIGHEST_PROTOCOL`, `protocol < 5`, `protocol >= 1`, `protocol < 3`) and `int()` are
actions (they may raise and re-enter). `fix_imports` is any object; its truth test is an action,
and `self.fix_imports` stores the object `fix_imports and protocol < 3` evaluates to. The lookup
`file.write` is an action; only `AttributeError` (any subclass) becomes the `TypeError`.

**`save_global`.** `getattr(obj, '__qualname__', None)` and `obj.__name__` are actions answering a
`str` or `None`; the module global `whichmodule` (`PWhich.lean`), `self.save` and
`self._save_toplevel_by_name` are parameters (a subclass or user code may replace them); `self.write`
is the framer's `write` (`fWrite`), `self.memoize` the `_Pickler` method (`pMemoize`).
`copyreg._extension_registry` and the `_compat_pickle` tables are module globals read at call time
(functions of the state).

Scope (stated, not proven), besides `PModel.lean`'s: the comparisons of an object `protocol`
answer `bool`s (a comparison answering another object, whose truth `self.bin` would test at every
read, is out of scope) and its `int()` is non-negative (the pickler state holds a `Nat`); module
names and `__qualname__`/`__name__` answers are exact `str`s (so the dictionary lookups run no
code), and a `str` that `whichmodule` receives keeps its code points (`PWhich.lean` takes a Lean
`String`, which has no lone surrogates); the identities of the `str`s `'.'.join` and `str.split`
create are functions of the state (a one-character `str` or `''` is a cached singleton, which the
memo then sees); extension codes are `int`s (`copyreg.add_extension` checks the type; the range is
modelled, since the dict can be edited); the `_compat_pickle` tables map `str`s to `str`s; `repr`
of a `str` uses `str.isprintable` (a parameter, `pr`).
-/

namespace PyLean.Pickle.P

open PyLean PyLean.Pickle

/-! ## `_Pickler.__init__` (:436-491) -/

/-- The `protocol` argument. -/
inductive PArg where
  | none
  | int (i : Int)
  | float (f : Binary64.F64)
  | obj (o : Nat)
  deriving Repr, DecidableEq

/-- The comparisons `__init__` makes, as the source writes them. -/
inductive COp where
  | lt0 | ge0 | le5 | lt5 | ge1 | lt3
  deriving Repr, DecidableEq

/-- What `__init__` asks of its arguments. -/
structure IEnv where
  /-- For an object `protocol`: the comparison and the truth of its answer. -/
  cmp : Nat → COp → PM Bool
  /-- `int(protocol)` for an object `protocol`. -/
  toInt : Nat → PM Nat
  /-- `bool(fix_imports)` (`__bool__`/`__len__`). -/
  truth : Nat → PM Bool
  /-- The objects `True` and `False`. -/
  trueObj : Nat
  falseObj : Nat
  /-- The identity of the new `dict` (`self.memo = {}`). -/
  newDict : PS → Nat

/-- The comparison on an int. -/
def cmpInt (i : Int) : COp → Bool
  | .lt0 => decide (i < 0) | .ge0 => decide (0 ≤ i) | .le5 => decide (i ≤ 5)
  | .lt5 => decide (i < 5) | .ge1 => decide (1 ≤ i) | .lt3 => decide (i < 3)

/-- The comparison on a float (exact against the int; false for NaN). -/
def cmpFloat (f : Binary64.F64) : COp → Bool
  | .lt0 => f.lt (.ofInt 0) | .ge0 => (Binary64.F64.ofInt 0).le f | .le5 => f.le (.ofInt 5)
  | .lt5 => f.lt (.ofInt 5) | .ge1 => (Binary64.F64.ofInt 1).le f
  | .lt3 => f.lt (.ofInt 3)

/-- `None < 0` (unreachable: `None` is replaced first). -/
def noneCmpErr : PyExc := .typeError "'<' not supported between instances of 'NoneType' and 'int'"

def pCmp (I : IEnv) : PArg → COp → PM Bool
  | .none, _ => fun s => .error ⟨noneCmpErr, [], []⟩ s
  | .int i, op => fun s => .ok (cmpInt i op) s
  | .float f, op => fun s => .ok (cmpFloat f op) s
  | .obj o, op => I.cmp o op

/-- `int(protocol)`: an int is itself, a float truncates. -/
def pToInt (I : IEnv) : PArg → PM Nat
  | .none => fun s => .ok 5 s
  | .int i => fun s => .ok i.toNat s
  | .float f => fun s => .ok f.truncInt.toNat s
  | .obj o => I.toInt o

/-- The arguments of `_Pickler(file, protocol, fix_imports=..., buffer_callback=...)`. -/
structure IArgs where
  protocol : PArg := .none
  fixImports : Nat
  /-- `none` is `None`. -/
  bufcb : Option Nat := none

/-- The attributes `__init__` sets. -/
structure InitR where
  bufcb : Option Nat
  fw : FileW
  memoId : Nat
  proto : Nat
  bin : Bool
  fix : Nat

def protoMsg : String := "pickle protocol must be <= 5"
def bufMsg : String := "buffer_callback needs protocol >= 5"
def writeAttrMsg : String := "file must have a 'write' attribute"

/-- `__init__` from :477 on, with the `protocol` the checks left: the `buffer_callback` test,
`file.write` (`getW`; only `AttributeError` becomes the `TypeError`), `_Framer`, `memo = {}`,
`int(protocol)`, `protocol >= 1`, `fix_imports and protocol < 3`. -/
def pInitRest (I : IEnv) (isAttr : PyExc → Bool) (getW : PM FileW) (a : IArgs) (pv : PArg) : PM InitR :=
  fun s =>
  let r1 : EStateM.Result PErr PS Bool :=
    match a.bufcb with
    | none => .ok false s
    | some _ => pCmp I pv .lt5 s
  match r1 with
  | .error e s1 => .error e s1
  | .ok true s1 => .error ⟨.valueError bufMsg, [], []⟩ s1
  | .ok false s1 =>
    match getW s1 with
    | .error e s2 =>
      if isAttr e.exc then .error ⟨.typeError writeAttrMsg, [], e.held⟩ s2 else .error e s2
    | .ok fw s2 =>
      let mid := I.newDict s2
      match pToInt I pv s2 with
      | .error e s3 => .error e s3
      | .ok n s3 =>
        match pCmp I pv .ge1 s3 with
        | .error e s4 => .error e s4
        | .ok b s4 =>
          match I.truth a.fixImports s4 with
          | .error e s5 => .error e s5
          | .ok false s5 => .ok ⟨a.bufcb, fw, mid, n, b, a.fixImports⟩ s5
          | .ok true s5 =>
            match pCmp I pv .lt3 s5 with
            | .error e s6 => .error e s6
            | .ok c s6 => .ok ⟨a.bufcb, fw, mid, n, b, if c then I.trueObj else I.falseObj⟩ s6

/-- **`_Pickler.__init__(file, protocol, *, fix_imports, buffer_callback)`** (:436-491):
`None` is `DEFAULT_PROTOCOL` (5); `protocol < 0` gives `HIGHEST_PROTOCOL` (5); else
`not 0 <= protocol <= 5` (a chained comparison: `protocol <= 5` only when `0 <= protocol`)
raises `ValueError("pickle protocol must be <= 5")`; then `pInitRest`. -/
def pInit (I : IEnv) (isAttr : PyExc → Bool) (getW : PM FileW) (a : IArgs) : PM InitR := fun s =>
  let pv := match a.protocol with | .none => PArg.int 5 | p => p
  match pCmp I pv .lt0 s with
  | .error e s1 => .error e s1
  | .ok true s1 => pInitRest I isAttr getW a (.int 5) s1
  | .ok false s1 =>
    match pCmp I pv .ge0 s1 with
    | .error e s2 => .error e s2
    | .ok false s2 => .error ⟨.valueError protoMsg, [], []⟩ s2
    | .ok true s2 =>
      match pCmp I pv .le5 s2 with
      | .error e s3 => .error e s3
      | .ok false s3 => .error ⟨.valueError protoMsg, [], []⟩ s3
      | .ok true s3 => pInitRest I isAttr getW a pv s3

/-- The pickler `__init__` built, as `PS` holds it (no frame, an empty memo, `fast = 0`;
`self.fix_imports` and `self._buffer_callback` are attributes the savers read by name). -/
def initPS (r : InitR) (s : PS) : PS :=
  { s with frame := none, memo := [], memoId := r.memoId, proto := r.proto, bin := r.bin,
           fast := false, inited := true,
           user := ("fix_imports", r.fix) :: (match r.bufcb with
             | some b => [("_buffer_callback", b)] | none => []) ++ s.user }

/-! ## `_dump` and `_dumps` (:1892-1902) -/

/-- **`_dump(obj, file, protocol, *, fix_imports, buffer_callback)`** (:1892-1894):
`_Pickler(file, ...)` then its `dump(obj)` (`pDump`, with `self.save` the `_Pickler` method
`pSave` over `E`). -/
def pDumpFn (I : IEnv) (isAttr : PyExc → Bool) (getW : PM FileW) (E : SEnv) (a : IArgs) (o : Nat) :
    PM Unit := fun s =>
  match pInit I isAttr getW a s with
  | .error e s1 => .error e s1
  | .ok r s1 => pDump r.fw "_Pickler" (fun x spid => pSave r.fw E x spid) o (initPS r s1)

/-- `io.BytesIO().write(b)`: appends (a fresh `BytesIO` nobody else holds has no export). -/
def bioW : FileW := fun d s => .ok () { s with out := s.out ++ d }

/-- **`_dumps(obj, protocol, *, fix_imports, buffer_callback)`** (:1896-1902): a new `BytesIO`
(`out` starts empty; the caller's is restored after), `_dump` into it, `f.getvalue()` (always
`bytes`, so the `assert` holds). -/
def pDumps (I : IEnv) (E : SEnv) (a : IArgs) (o : Nat) : PM Bytes := fun s =>
  match pDumpFn I (fun _ => false) (fun t => .ok bioW t) E a o { s with out := [] } with
  | .error e s1 => .error e { s1 with out := s.out }
  | .ok _ s1 => .ok s1.out { s1 with out := s.out }

/-! ## `_save_toplevel_by_name` (:1229-1253) -/

/-- `bytes(x, 'ascii')`. -/
def asciiEnc (x : List Nat) : Option Bytes := if x.all (· < 128) then some (x.map Nat.toUInt8) else none

/-- `bytes(x, 'utf-8')` (strict: a lone surrogate raises). -/
def utf8Strict (x : List Nat) : Option Bytes :=
  if x.any (fun c => 0xD800 ≤ c ∧ c ≤ 0xDFFF) then none else some (utf8Enc x)

/-- What `_save_toplevel_by_name` reads. -/
structure TopEnv where
  /-- `self.fix_imports` in the state it is read in. -/
  fixOf : PS → Nat
  /-- Its truth test. -/
  truth : Nat → PM Bool
  /-- `_compat_pickle.REVERSE_NAME_MAPPING` and `REVERSE_IMPORT_MAPPING` in the state they are
  read in. -/
  rName : PS → List Nat × List Nat → Option (List Nat × List Nat)
  rImport : PS → List Nat → Option (List Nat)
  /-- `str.isprintable` of a code point past `0x7f`, for `repr`. -/
  pr : Nat → Bool
  /-- `isinstance(e, UnicodeEncodeError)` for a user exception. -/
  sub : PyExc → Bool

/-- `try: self.write(head + bytes(x, encoding) + b'\n') except UnicodeEncodeError: raise
PicklingError(...)`: the encoding fails before the write; a `UnicodeEncodeError` the file's
`write` raises is caught too; the message reads `self.proto` when it is formatted. -/
def topWrite (T : TopEnv) (fw : FileW) (enc : List Nat → Option Bytes) (head : Bytes) (what : String)
    (x : List Nat) : PM Unit := fun s =>
  let r : EStateM.Result PErr PS Unit :=
    match enc x with
    | none => .error ⟨asciiUEE, [], []⟩ s
    | some b => fWrite fw (head ++ b ++ [nl]) s
  match r with
  | .ok _ s1 => .ok () s1
  | .error e s1 =>
    if isUEE T.sub e.exc then
      .error ⟨picklingError s!"can't pickle {what} identifier {U.strRepr T.pr x} using pickle protocol {s1.proto}", [], e.held⟩ s1
    else .error e s1

/-- **`_Pickler._save_toplevel_by_name(module_name, name)`** (:1229-1253): from protocol 3
UTF-8; below, when `self.fix_imports` is true, `REVERSE_NAME_MAPPING[(module_name, name)]`
renames both, else `REVERSE_IMPORT_MAPPING[module_name]` the module; ASCII; then
`GLOBAL module\n` and `name\n` in two writes, each failing encoding a `PicklingError`. -/
def pSaveTop (T : TopEnv) (fw : FileW) (mc nm : List Nat) : PM Unit := fun s =>
  let r1 : EStateM.Result PErr PS (List Nat × List Nat × Bool) :=
    if s.proto ≥ 3 then .ok (mc, nm, true) s
    else
      match T.truth (T.fixOf s) s with
      | .error e s1 => .error e s1
      | .ok false s1 => .ok (mc, nm, false) s1
      | .ok true s1 =>
        match T.rName s1 (mc, nm) with
        | some (m', n') => .ok (m', n', false) s1
        | none =>
          match T.rImport s1 mc with
          | some m' => .ok (m', nm, false) s1
          | none => .ok (mc, nm, false) s1
  match r1 with
  | .error e s1 => .error e s1
  | .ok (m, n, u8) s1 =>
    let enc := if u8 then utf8Strict else asciiEnc
    match topWrite T fw enc [oGLOBAL] "module" m s1 with
    | .error e s2 => .error e s2
    | .ok _ s2 => topWrite T fw enc [] "global" n s2

/-! ## `save_global` (:1164-1227) -/

/-- `name.split('.')` on code points. -/
def splitN : List Nat → List Nat → List (List Nat)
  | [], cur => [cur.reverse]
  | c :: r, cur => if c = 46 then cur.reverse :: splitN r [] else splitN r (c :: cur)

def splitDotsN (x : List Nat) : List (List Nat) := splitN x []

/-- `'.'.join(parts)`. -/
def joinDotsN : List (List Nat) → List Nat
  | [] => []
  | [p] => p
  | p :: ps => p ++ [46] ++ joinDotsN ps

/-- `x.lstrip('_')`. -/
def lstripU : List Nat → List Nat
  | [] => []
  | c :: r => if c = 95 then lstripU r else c :: r

/-- `subpath.startswith('__') and not subpath.endswith('__')`. -/
def isPrivN (x : List Nat) : Bool := x.take 2 == [95, 95] && !(x.reverse.take 2 == [95, 95])

/-- The `for i, subpath in enumerate(dotted_path)` loop past `i = 0` (:1173-1179): `prev` is the
previous original part; a private part becomes `_` + `prev.lstrip('_')` + part when that is
non-empty. -/
def mangleGo (prev : List Nat) : List (List Nat) → List (List Nat)
  | [] => []
  | sp :: rest =>
    (if isPrivN sp then (let p := lstripU prev; if p ≠ [] then [95] ++ lstripU p ++ sp else sp) else sp)
      :: mangleGo sp rest

def mangleN : List (List Nat) → List (List Nat)
  | [] => []
  | p :: rest => p :: mangleGo p rest

/-- `'.__' in name`. -/
def hasDotDunder : List Nat → Bool
  | [] => false
  | c :: r => (c = 46 && r.take 2 == [95, 95]) || hasDotDunder r

/-- What `save_global` asks of `self`, the object and the module globals. -/
structure GEnv where
  /-- `getattr(obj, attr)` for `'__qualname__'` and `'__name__'`: a `str` (identity and code
  points) or `None` (`none`). -/
  ga : Nat → String → PM (Option (Nat × List Nat))
  /-- `isinstance(e, AttributeError)`. -/
  isAttr : PyExc → Bool
  /-- The module global `whichmodule(obj, name)` (default `pWhichmodule`). -/
  which : Nat → List Nat → PM Nat
  /-- The code points of a module name. -/
  modChars : Nat → List Nat
  /-- The identity of the `str` `'.'.join` makes, and of the parts `name.split('.')` makes. -/
  joinId : PS → List Nat → Nat
  splitIds : PS → List Nat → List Nat
  /-- `copyreg._extension_registry.get((module_name, name))` in the state it is read in. -/
  ext : PS → List Nat → List Nat → Option Int
  /-- `self.save(x)`. -/
  save : Nat → PM Unit
  /-- `self._save_toplevel_by_name(module_name, name)` (default `pSaveTop`). -/
  saveTop : List Nat → List Nat → PM Unit
  /-- The builtin `getattr`. -/
  getattrObj : Nat

def extZeroMsg : String := "extension code 0 is out of range"

/-- The `EXT1`/`EXT2`/`EXT4` write of :1186-1199: `pack("<B")` (a negative code raises
`struct.error`), the code-0 `RuntimeError`, `pack("<H")`, `pack("<i")` (past `0x7fffffff`
`struct.error`). -/
def extWrite (fw : FileW) (code : Int) : PM Unit := fun s =>
  if code ≤ 0xff then
    if code < 0 then .error ⟨structError "'B' format requires 0 <= number <= 255", [], []⟩ s
    else if code = 0 then .error ⟨.named "RuntimeError" extZeroMsg, [], []⟩ s
    else fWrite fw [oEXT1, code.toNat.toUInt8] s
  else if code ≤ 0xffff then fWrite fw (oEXT2 :: leBytes code.toNat 2) s
  else if code > 2147483647 then
    .error ⟨structError "'i' format requires -2147483648 <= number <= 2147483647", [], []⟩ s
  else fWrite fw (oEXT4 :: leBytes code.toNat 4) s

/-- `for attrname in dotted_path: save(getattr); if self.proto < 2: write(MARK)`. -/
def gLoop1 (G : GEnv) (fw : FileW) : List Nat → PM Unit
  | [] => fun s => .ok () s
  | _ :: rest => fun s =>
    match G.save G.getattrObj s with
    | .error e s1 => .error e s1
    | .ok _ s1 =>
      let r : EStateM.Result PErr PS Unit := if s1.proto < 2 then fWrite fw [oMARK] s1 else .ok () s1
      match r with
      | .error e s2 => .error e s2
      | .ok _ s2 => gLoop1 G fw rest s2

/-- `for attrname in dotted_path: save(attrname); write(TUPLE or TUPLE2); write(REDUCE)`. -/
def gLoop2 (G : GEnv) (fw : FileW) : List Nat → PM Unit
  | [] => fun s => .ok () s
  | a :: rest => fun s =>
    match G.save a s with
    | .error e s1 => .error e s1
    | .ok _ s1 =>
      match fWrite fw [if s1.proto < 2 then oTUPLE else oTUPLE2] s1 with
      | .error e s2 => .error e s2
      | .ok _ s2 =>
        match fWrite fw [oREDUCE] s2 with
        | .error e s3 => .error e s3
        | .ok _ s3 => gLoop2 G fw rest s3

/-- From :1201 on (no extension code): `STACK_GLOBAL` from protocol 4; a dotted name below 4
as `getattr(getattr(module.first, a), b)`; else `_save_toplevel_by_name`. -/
def gGen (G : GEnv) (fw : FileW) (mn nid : Nat) (nm : List Nat) : PM Unit := fun s =>
  if s.proto ≥ 4 then
    match G.save mn s with
    | .error e s1 => .error e s1
    | .ok _ s1 =>
      match G.save nid s1 with
      | .error e s2 => .error e s2
      | .ok _ s2 => fWrite fw [oSTACK_GLOBAL] s2
  else if 46 ∈ nm then
    let parts := splitDotsN nm
    let ids := G.splitIds s nm
    match gLoop1 G fw ids.tail s with
    | .error e s1 => .error e s1
    | .ok _ s1 =>
      match G.saveTop (G.modChars mn) parts.head! s1 with
      | .error e s2 => .error e s2
      | .ok _ s2 => gLoop2 G fw ids.tail s2
  else G.saveTop (G.modChars mn) nm s

/-- **`_Pickler.save_global(obj, name=None)`** (:1164-1227). -/
def pSaveGlobal (G : GEnv) (fw : FileW) (o : Nat) (name : Option (Nat × List Nat)) : PM Unit := fun s =>
  let r0 : EStateM.Result PErr PS (Option (Nat × List Nat)) :=
    match name with
    | some n => .ok (some n) s
    | none =>
      match G.ga o "__qualname__" s with
      | .ok (some n) s1 => .ok (some n) s1
      | .ok none s1 => G.ga o "__name__" s1
      | .error e s1 => if G.isAttr e.exc then G.ga o "__name__" (dropErr e s1) else .error e s1
  match r0 with
  | .error e s1 => .error e s1
  | .ok none s1 => .error ⟨.typeError "argument of type 'NoneType' is not a container or iterable", [], []⟩ s1
  | .ok (some (nid0, nm0)) s1 =>
    let nm := if hasDotDunder nm0 then joinDotsN (mangleN (splitDotsN nm0)) else nm0
    let nid := if hasDotDunder nm0 then G.joinId s1 nm else nid0
    match G.which o nm s1 with
    | .error e s2 => .error e s2
    | .ok mn s2 =>
      let rx : EStateM.Result PErr PS Bool :=
        if s2.proto ≥ 2 then
          match G.ext s2 (G.modChars mn) nm with
          | some code =>
            match extWrite fw code s2 with
            | .error e s3 => .error e s3
            | .ok _ s3 => .ok true s3
          | none => .ok false s2
        else .ok false s2
      match rx with
      | .error e s3 => .error e s3
      | .ok true s3 => .ok () s3
      | .ok false s3 =>
        match gGen G fw mn nid nm s3 with
        | .error e s4 => .error e s4
        | .ok _ s4 => pMemoize fw o s4

/-! ## `save_type` (:1255-1262) -/

/-- What `save_type` asks of `self` and the builtins. -/
structure YEnv where
  /-- `type(None)`, `type(NotImplemented)`, `type(...)`, `type` and `Ellipsis`. -/
  noneType : Nat
  notImplType : Nat
  ellipsisType : Nat
  typeObj : Nat
  ellipsis : Nat
  /-- `self.save_reduce(func, args, obj=obj)`. -/
  saveReduce : Nat → List Nat → Nat → PM Unit
  /-- `self.save_global(obj)`. -/
  saveGlobal : Nat → PM Unit

/-- **`_Pickler.save_type(obj)`** (:1255-1262): the three singleton types reduce to
`type(singleton)`; every other class goes to `save_global`. -/
def pSaveType (Y : YEnv) (o : Nat) : PM Unit :=
  if o = Y.noneType then Y.saveReduce Y.typeObj [noneId] o
  else if o = Y.notImplType then Y.saveReduce Y.typeObj [notImplId] o
  else if o = Y.ellipsisType then Y.saveReduce Y.typeObj [Y.ellipsis] o
  else Y.saveGlobal o

/-! ## `_main` (:1935-1951) -/

/-- One `argparse` call as written: its positional arguments and its keyword arguments in
source order, each by value (all are `str` literals in `_main`). -/
structure ArgCall where
  pos : List String
  kw : List (String × String)
  deriving DecidableEq, Repr

/-- The parser `_main` builds: the `ArgumentParser(...)` call and the `add_argument` calls made
on it so far, in order. `parse_args` receives this value. -/
structure ParserSpec where
  ctor : ArgCall
  added : List ArgCall
  deriving DecidableEq, Repr

/-- `argparse.ArgumentParser(description='display contents of the pickle files',)`
(:1938-1940). -/
def mainCtor : ArgCall := ⟨[], [("description", "display contents of the pickle files")]⟩

/-- `parser.add_argument('pickle_file', nargs='+', help='the pickle file')` (:1941-1943). -/
def mainAdd : ArgCall := ⟨["pickle_file"], [("nargs", "+"), ("help", "the pickle file")]⟩

/-- `open(fn, 'rb')` (:1949): the builtin's positional arguments, by value. -/
def mainOpen (fn : String) : ArgCall := ⟨[fn, "rb"], []⟩

/-- What `_main` calls. Every argument the source passes is a parameter of the action, by value
(strings) or by identity (object ids). -/
structure MEnv where
  /-- `import argparse`, `import pprint`. -/
  imp : String → PM Unit
  /-- `argparse.ArgumentParser(**kw)`: may raise (user code can replace `argparse`). -/
  newParser : ArgCall → PM Unit
  /-- `parser.add_argument(...)` on the parser built so far: may raise (`ValueError`,
  `ArgumentError` for a bad spec). -/
  addArgument : ParserSpec → ArgCall → PM Unit
  /-- `parser.parse_args(args)` (`Lib/argparse.py`, its own rows) for the exact parser built:
  the `Namespace` as (attribute, value) pairs, or `SystemExit` (help, usage errors); `none` is
  `args=None` (`sys.argv[1:]`). -/
  parse : ParserSpec → Option (List String) → PM (List (String × List String))
  /-- `sys.<name>`: an attribute of the module global `sys`. -/
  sysAttr : String → PM Nat
  /-- `o.<name>`: an attribute of object `o`. -/
  getAttr : Nat → String → PM Nat
  /-- The global `open(...)` (the builtin unless rebound) with its arguments: the context
  manager. -/
  openF : ArgCall → PM Nat
  /-- `with` entry on manager `m` (`Python/codegen.c:5348-5353`): `__exit__` looked up, then
  `__enter__` looked up and called; the answer is bound to `f`. Raising here calls no
  `__exit__`. -/
  enter : Nat → PM Nat
  /-- `__exit__` of manager `m`: `none` is `__exit__(None, None, None)` after a normal body
  (`Python/codegen.c:5385-5386`, result discarded); `some e` is `__exit__(type(e), e,
  e.__traceback__)` after the body raised `e` (`WITH_EXCEPT_START`,
  `Python/bytecodes.c:4153-4186`), answering the truth of its result (`TO_BOOL`,
  `Python/codegen.c:5175-5176`): true suppresses `e`. -/
  exit : Nat → Option PErr → PM Bool
  /-- The module global `load(file)`. -/
  load : Nat → PM Nat
  /-- `pprint.pprint(obj)`. -/
  pprint : Nat → PM Unit

/-- `args.pickle_file` on the `Namespace` (a plain instance attribute): the first binding of
the name, else `AttributeError`. -/
def nsGet (ns : List (String × List String)) (a : String) : PM (List String) := fun s =>
  match ns.lookup a with
  | some v => .ok v s
  | none => .error ⟨.named "AttributeError" s!"'Namespace' object has no attribute '{a}'", [], []⟩ s

/-- `with open(fn, 'rb') as f: obj = load(f)` (:1949-1950, `Python/codegen.c:5333-5400`): the
manager from `open`, `enter` (no `__exit__` when it raises), `load` of the entered value, then
`__exit__`: after a normal body with `None`s (its error propagates, else `obj` is bound); after
`load` raised `e`, with `e` (its error replaces `e`; a true answer suppresses `e` and leaves
`obj` as it was: `none`). -/
def withOpen (M : MEnv) (fn : String) : PM (Option Nat) := fun s =>
  match M.openF (mainOpen fn) s with
  | .error e s1 => .error e s1
  | .ok m s1 =>
    match M.enter m s1 with
    | .error e s2 => .error e s2
    | .ok f s2 =>
      match M.load f s2 with
      | .ok v s3 =>
        match M.exit m none s3 with
        | .error e s4 => .error e s4
        | .ok _ s4 => .ok (some v) s4
      | .error e s3 =>
        match M.exit m (some e) s3 with
        | .error e2 s4 => .error e2 s4
        | .ok true s4 => .ok none s4
        | .ok false s4 => .error e s4

/-- `pprint.pprint(obj)` reading the local `obj` while unbound (a suppressed first body). -/
def unboundObj : PErr :=
  ⟨.named "UnboundLocalError"
    "cannot access local variable 'obj' where it is not associated with a value", [], []⟩

/-- `for fn in args.pickle_file: ...; pprint.pprint(obj)` (:1945-1951); `obj` is the local
carried between iterations (`none`: unbound). -/
def mainLoop (M : MEnv) (obj : Option Nat) : List String → PM Unit
  | [] => fun s => .ok () s
  | fn :: rest => fun s =>
    let r : EStateM.Result PErr PS (Option Nat) :=
      if fn = "-" then
        match M.sysAttr "stdin" s with
        | .error e s1 => .error e s1
        | .ok i s1 =>
          match M.getAttr i "buffer" s1 with
          | .error e s2 => .error e s2
          | .ok b s2 =>
            match M.load b s2 with
            | .error e s3 => .error e s3
            | .ok v s3 => .ok (some v) s3
      else withOpen M fn s
    match r with
    | .error e s1 => .error e s1
    | .ok o s1 =>
      match o <|> obj with
      | none => .error unboundObj s1
      | some v =>
        match M.pprint v s1 with
        | .error e s2 => .error e s2
        | .ok _ s2 => mainLoop M (some v) rest s2

/-- **`_main(args=None)`** (:1935-1951): the imports (:1936-1937), the parser built with its
literal arguments (:1938-1943), `parse_args(args)` of that parser (:1944), then
`args.pickle_file` looped over (:1945-1951) with `obj` unbound. -/
def pMain (M : MEnv) (args : Option (List String)) : PM Unit := fun s =>
  match M.imp "argparse" s with
  | .error e s1 => .error e s1
  | .ok _ s1 =>
    match M.imp "pprint" s1 with
    | .error e s2 => .error e s2
    | .ok _ s2 =>
      match M.newParser mainCtor s2 with
      | .error e s3 => .error e s3
      | .ok _ s3 =>
        match M.addArgument ⟨mainCtor, []⟩ mainAdd s3 with
        | .error e s4 => .error e s4
        | .ok _ s4 =>
          match M.parse ⟨mainCtor, [mainAdd]⟩ args s4 with
          | .error e s5 => .error e s5
          | .ok ns s5 =>
            match nsGet ns "pickle_file" s5 with
            | .error e s6 => .error e s6
            | .ok fns s6 => mainLoop M none fns s6

end PyLean.Pickle.P
