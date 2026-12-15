import PyLean.DiffCore
import PyLean.StrSearch.Diff
import PyLean.UnicodeObj.CodecUtf8
import PyLean.UnicodeObj.CodecWide
import PyLean.UnicodeObj.CodecsPyRead
import PyLean.UnicodeObj.CodecsPyStreamDiff

/-! Difftest handler for `codecspy_read` cases: `StreamReader.read`/`readline` on a subclass of
`codecs.StreamReader` whose `decode` is `codecs.utf_8_decode`, `codecs.utf_16_le_decode`,
`codecs.latin_1_decode`, an identity bytes decoder or a scripted decoder, over a stream that answers
`read` with the case's chunks (then `b''`). A case runs several calls in turn and records each
result and the reader's state after it.

`{"t": "sub", "i": k}` is an instance of `SubS(str)` holding the case's `subs[k]`: a subclass that
overrides only `__str__` (raising) and `endswith` (logged, then `str.endswith`), so its operators,
`len`, slicing and `splitlines` are `str`'s (their answers plain `str`), which the hooks below
compute.

`cbt = "bytearray"` makes `charbuffertype = bytearray`: the reader's `_empty_charbuffer` and
`charbuffer` start as one heap object (address 0), and each step also records the bytes of
`_empty_charbuffer`, whether `charbuffer is _empty_charbuffer`, and whether the result is it.
Every `bytearray` a chunk, an initial attribute or a decoder answer holds is a new heap object.
A decoder may answer an exact `list` or `dict` (`{"t": "list"|"dict", "v": items or keys}`, kept in
`objs`, iterated through `iters`) or an instance of a class with any name (`{"t": "named"}`, no
`__iter__`). -/

namespace PyLean.UnicodeObj.CodecsPyReadDiff

open Lean PyLean PyLean.Diff PyLean.StrSearch PyLean.UnicodeObj PyLean.UnicodeObj.Codecs
  PyLean.UnicodeObj.CodecsPy

/-- A `__release_buffer__` of a join case (`MBR`, `BASR` items): it logs `["release", i]`, then
`"bb"` sets `reader.bytebuffer = bytes(rb)`, `"set"` stores `c` at index 0 of its target (a heap
address, or `none` for `self._empty_charbuffer`; `IndexError` when empty), `"grow"` appends `c`
(`BufferError` while exported), `"raise"` raises `ValueError("rel")`, `"none"` nothing. -/
structure RelS where
  i : Nat
  op : String
  tgt : Option Nat
  c : Nat
  rb : Bytes

/-- An `MB` item of a join case: its `__buffer__` logs `["buffer", i]`, then runs `op` on its
target (`tgt`: a heap address, or `none` for `self._empty_charbuffer` read then): `"set"` stores `c`
at index 0 (`IndexError` when empty), `"grow"` appends `c` (`BufferError` while exported),
`"raise"` raises `ValueError`; then answers `memoryview(bytes(ans))`, or for `"view"`
`memoryview(target)[off:]`. -/
structure MBS where
  i : Nat
  op : String
  tgt : Option Nat
  c : Nat
  ans : Bytes
  off : Nat
  /-- `some` for an `MBR` item (a subclass of `MB` with a `__release_buffer__`). -/
  rel : Option RelS := none

structure RW where
  /-- The `MB` items: `.obj (4000 + k) "MB"` (or `"MBR"`) is `mbs[k]`. -/
  mbs : Array MBS := #[]
  /-- The `__release_buffer__` of each `BASR` item, by heap address. -/
  basr : List (Nat × RelS) := []
  /-- `sys.unraisablehook` also sets `reader.bytebuffer = b"u"`. -/
  uh : Bool := false
  /-- The heap addresses of the `bytearray` items (exact or `BAS`) of the initial `linebuffer`,
  reported after each step. -/
  lbHeap : List Nat := []
  chunks : List Val
  dscript : List Json
  log : Array Json := #[]
  dec : String
  /-- `self.decode` rebound (in the instance `__dict__`) to the case's `alt` function. -/
  alt : Bool := false
  /-- `decode` is a class property: 0 no, 1 logging its load, 2 also setting `self.errors = 'ignore'`. -/
  pload : Nat := 0
  /-- The items of the lists and dicts decoders answered: `.obj (2000 + k) "list"|"dict"`. -/
  objs : Array (List Val) := #[]
  /-- Iterators over them: (object index, position); `.obj (3000 + j) "iterator"`. -/
  iters : Array (Nat × Nat) := #[]

abbrev S := RS RW

/-- A value with every `bytearray` in it made a new heap object. -/
partial def allocDeep (v : Val) : PyS S Val :=
  match v with
  | .bytearray b => newBA b
  | .tuple i items e => fun s =>
    let rec go : List Val → S → S × List Val
      | [], s => (s, [])
      | x :: xs, s =>
        match allocDeep x s with
        | (s1, .ok y) => let (s2, ys) := go xs s1; (s2, y :: ys)
        | (s1, .error _) => let (s2, ys) := go xs s1; (s2, x :: ys)
    let (s1, ys) := go items s
    (s1, .ok (.tuple i ys e))
  | v => PyS.pure' v

def decV := CodecsPyStreamDiff.decV
def encV := CodecsPyStreamDiff.encV
def encRes {α : Type} := @CodecsPyStreamDiff.encRes α

/-- A `SubS` instance: `subs[k]` is `.obj (1000 + k) "SubS"`. -/
partial def decR (j : Json) : Except String Val := do
  match ← getStr j "t" with
  | "sub" => return .obj (1000 + (← getNat j "i")) "SubS"
  | "tuple" => return .tuple 0 (← (← (← field j "v").getArr?).toList.mapM decR) true
  | _ => decV j

/-- The characters of a `SubS` instance. -/
def subOf (tbl : List Str) : Val → Option Str
  | .obj n "SubS" => if 1000 ≤ n then tbl[n - 1000]? else none
  | _ => none

partial def encR (tbl : List Str) (b : RB) : Val → Json
  | .tuple _ items _ => Json.mkObj [("t", "tuple"), ("v", Json.arr (items.map (encR tbl b)).toArray)]
  | .obj a "BAS" => Json.mkObj [("t", "bas"), ("v", toJson (baData b a))]
  | .obj a "BASR" => Json.mkObj [("t", "bas"), ("v", toJson (baData b a))]
  | v => match subOf tbl v with
    | some d => Json.mkObj [("t", "sub"), ("v", toJson d)]
    | none => encV (deref b v)

/-- `str`'s view of a value: a `str` or a `SubS` instance. -/
def strLike (tbl : List Str) : Val → Option Str
  | .str x => some x
  | v => subOf tbl v

/-- `a + b` / `a += b` (`op`) where an operand is a `SubS` instance: `str` concatenation (plain
`str`), else CPython's `TypeError`. -/
def subAdd {S : Type} (tbl : List Str) (op : String) (a b : Val) : PyS S Val :=
  match strLike tbl a, strLike tbl b with
  | some x, some y => PyS.pure' (.str (x ++ y))
  | some _, none => PyS.raise' (.typeError s!"can only concatenate str (not \"{b.tpName}\") to str")
  | none, _ => match a with
    | .bytes _ => PyS.raise' (.typeError s!"can't concat {b.tpName} to bytes")
    | .bytearray _ => PyS.raise' (.typeError s!"can't concat {b.tpName} to bytearray")
    | _ => PyS.raise' (.typeError s!"unsupported operand type(s) for {op}: '{a.tpName}' and '{b.tpName}'")

def logE (j : Json) : S → S := fun s => (s.1, { s.2 with log := s.2.log.push j })

/-- A value as the log shows it (a `bytearray` object's bytes). -/
def encS (s : S) (v : Val) : Json := encV (deref s.1 v)

def harness {α : Type} (m : String) : PyS S α := PyS.raise' (.named "HarnessError" m)

def streamV : Val := .obj 7 "Stream"

/-- `"m3"` is -3, `"7"` is 7 (the case's class names carry signed ints this way). -/
def intTag (t : String) : Option Int :=
  if t.startsWith "m" then (t.drop 1).toNat?.map (fun n => -(n : Int)) else t.toNat?.map Int.ofNat

def hooks0 : Hooks S where
  add _ _ := harness "add"
  index v := match v with
    | .obj 1 "bool" => PyS.pure' 1
    | .obj 0 "bool" => PyS.pure' 0
    | .obj 51 "IdxR" => fun s =>
        (logE (Json.arr #["index", "r"]) s, .error (.valueError "idx"))
    | .obj 60 "float" => PyS.raise' (.typeError sliceIdxMsg)
    | .obj 52 t => match intTag (t.drop 4).toString with
      | some n => fun s => (logE (Json.arr #["index", toJson n]) s, .ok n)
      | none => harness "index"
    | .obj 54 t => match intTag (t.drop 3).toString with
      | some n => fun s =>
        let s := logE (Json.arr #["index", toJson n]) s
        ((s.1, { s.2 with alt := true }), .ok n)
      | none => harness "index"
    | _ => harness "index"
  truth v := match v with
    | .obj 1 "bool" => PyS.pure' true
    | .obj 0 "bool" => PyS.pure' false
    | _ => harness "truth"
  str _ := harness "str"
  slice _ _ := harness "slice"
  item0 _ := harness "item0"
  iter v := match v with
    | .obj n tp =>
      if (tp == "list" || tp == "dict") && 2000 ≤ n then fun s =>
        ((s.1, { s.2 with iters := s.2.iters.push (n - 2000, 0) }), .ok (.obj (3000 + s.2.iters.size) "iterator"))
      else PyS.raise' (.typeError s!"'{tp}' object is not iterable")
    | _ => harness "iter"
  ownIter _ := false
  noIter v := match v with
    | .obj _ tp => !(tp == "list" || tp == "dict")
    | _ => true
  next v := match v with
    | .obj n "iterator" => fun s =>
      match s.2.iters[n - 3000]? with
      | some (k, pos) =>
        let items := s.2.objs[k]?.getD []
        ((s.1, { s.2 with iters := s.2.iters.set! (n - 3000) (k, pos + 1) }), .ok items[pos]?)
      | none => (s, .error (.named "HarnessError" "next"))
    | _ => harness "next"
  method v name as := fun s =>
    match v, name with
    | .obj 7 "Stream", "read" =>
      let s := logE (Json.arr #["read", Json.arr (as.map (encS s)).toArray]) s
      match s.2.chunks with
      | [] => (s, .ok (.bytes []))
      | c :: rest => allocDeep c ((s.1, { s.2 with chunks := rest }))
    | _, _ => harness s!"method {name}" s
  call _ _ _ := harness "call"

def hooks (tbl : List Str) : Hooks S :=
  { hooks0 with
    add := fun a b =>
      if (subOf tbl a).isSome || (subOf tbl b).isSome then subAdd tbl "+" a b else harness "add"
    truth := fun v => match subOf tbl v with
      | some d => PyS.pure' !d.isEmpty
      | none => hooks0.truth v
    slice := fun v st => match subOf tbl v with
      | some d => do let i ← sliceIdx hooks0 st; PyS.pure' (.str (d.drop (startOf i d.length)))
      | none => harness "slice"
    method := fun v name as => match subOf tbl v, name, as with
      | some d, "endswith", [a] => fun s =>
        let s := logE (Json.arr #["endswith", encV a]) s
        match a with
        | .str t => (s, .ok (if d.drop (d.length - t.length) == t then vTrue else vFalse))
        | _ => (s, .error (.named "HarnessError" "endswith"))
      | _, _, _ => hooks0.method v name as }

def handlerOf : Val → ErrHandler
  | .str s => if s == lit "replace" then .replace else if s == lit "ignore" then .ignore else .strict
  | _ => .strict

def bytesOf : Val → Option Bytes
  | .bytes b | .bytearray b => some b
  | _ => none

def pair (a : Val) (n : Nat) : Val := .tuple 0 [a, .int n] true

/-- `start` of a `UnicodeDecodeError` from its message ("... in position N..."). -/
def startOfMsg (m : String) : Option Int :=
  match m.splitOn "position " with
  | _ :: rest :: _ =>
    let neg := rest.startsWith "-"
    let ds := (if neg then rest.drop 1 else rest).takeWhile Char.isDigit
    if ds.isEmpty then none else
    let n : Int := ds.toNat!
    some (if neg then -n else n)
  | _ => none

/-- The case's `self.decode(data, errors)`. -/
def decode (data0 errors : Val) : PyS S Val := fun s =>
  let s := logE (Json.arr #["decode", encS s data0, encS s errors]) s
  let data := deref s.1 data0
  let notBytes : PyExc := .typeError s!"a bytes-like object is required, not '{data.tpName}'"
  let ofPy (r : Py (Str × Nat)) : Py Val := match r with
    | .ok (t, n) => .ok (pair (.str t) n)
    | .error e => .error e
  match s.2.dec with
  | "utf8" => match bytesOf data with
    | some b => (s, ofPy (utf8DecodeStateful b (handlerOf errors)))
    | none => (s, .error notBytes)
  | "utf16le" => match bytesOf data with
    | some b => (s, ofPy (utf16DecodeFull b (-1) (handlerOf errors) false))
    | none => (s, .error notBytes)
  | "latin1" => match bytesOf data with
    | some b => (s, .ok (pair (.str b) b.length))
    | none => (s, .error notBytes)
  | "ident" => match data with
    | .bytes b | .bytearray b => (s, .ok (pair (.bytes b) b.length))
    | .str _ => (s, .error (.typeError "string argument without an encoding"))
    | _ => (s, .error (.named "HarnessError" "ident"))
  | _ =>
    match s.2.dscript with
    | [] => (s, .ok (pair (.str []) 0))
    | r :: rest =>
      let s : S := (s.1, { s.2 with dscript := rest })
      match r.getObjValAs? String "udemsg" with
      | .ok m =>
        let cls := match (r.getObjValAs? String "startk").toOption with
          | some k => "UDE_" ++ k
          | none => if (r.getObjValAs? Bool "sub").toOption == some true then "UDESub" else "UnicodeDecodeError"
        (s, .error (.named cls m))
      | .error _ =>
      match r.getObjValAs? String "uerr" with
      | .ok m => (s, .error (.named "UnicodeError" m))
      | .error _ =>
      match r.getObjValAs? String "raise" with
      | .ok m => (s, .error (.valueError m))
      | .error _ =>
        match r.getObjVal? "ret" with
        | .ok j =>
          match getStr j "t" with
          | .ok "list" | .ok "dict" =>
            match (do (← (← field j "v").getArr?).toList.mapM decR) with
            | .ok items =>
              let tp := (getStr j "t").toOption.getD "list"
              ((s.1, { s.2 with objs := s.2.objs.push items }), .ok (.obj (2000 + s.2.objs.size) tp))
            | .error e => (s, .error (.named "HarnessError" e))
          | .ok "named" =>
            match getStr j "n" with
            | .ok n => (s, .ok (.obj 4000 n))
            | .error e => (s, .error (.named "HarnessError" e))
          | _ =>
            match decR j with
            | .ok v => allocDeep v s
            | .error e => (s, .error (.named "HarnessError" e))
        | .error e => (s, .error (.named "HarnessError" e))

/-- The case's `alt(data, errors)`, bound in the instance `__dict__` by a rebinding hook: logged,
answers `("Z", len(data))`. -/
def altDecode (data0 errors : Val) : PyS S Val := fun s =>
  let s := logE (Json.arr #["alt", encS s data0, encS s errors]) s
  match deref s.1 data0 with
  | .str t | .bytes t | .bytearray t => (s, .ok (pair (.str (lit "Z")) t.length))
  | _ => (s, .error (.named "HarnessError" "alt"))

/-- The load of `self.decode`: the property's getter (logged; with `pload = 2` it sets
`self.errors = 'ignore'`), then the instance `__dict__`'s `alt` or the class's function. -/
def decodeLoad : PyS S (Val → Val → PyS S Val) := fun s =>
  let s := if s.2.pload ≥ 1 then logE (Json.arr #["load"]) s else s
  let s : S := if s.2.pload == 2 then ({ s.1 with errors := .str (lit "ignore") }, s.2) else s
  (s, .ok (if s.2.alt then altDecode else decode))

/-- `exc.start` on the case's classes: `UDE_<kind>` subclasses override it (a class attribute
`None`, `"x"`, `b"x"`, `1.5`, an int, an `__index__` object, or a property that raises or sets
`self.errors`); `UnicodeDecodeError` and `UDESub` keep the member. -/
def startAttr (e : PyExc) : StartAttr S :=
  let m := match e with
    | .named _ m => m
    | _ => ""
  let mem : StartAttr S := .member ((startOfMsg m).getD 0)
  match e with
  | .named c _ =>
    if c == "UDE_none" then .user (PyS.pure' .none)
    else if c == "UDE_str" then .user (PyS.pure' (.str (lit "x")))
    else if c == "UDE_bytes" then .user (PyS.pure' (.bytes [120]))
    else if c == "UDE_float" then .user (PyS.pure' (.obj 60 "float"))
    else if c == "UDE_idxr" then .user (PyS.pure' (.obj 51 "IdxR"))
    else if c == "UDE_raise" then .user (fun s =>
      (logE (Json.arr #["start"]) s, .error (.valueError "prop")))
    else if c == "UDE_mut" then .user (fun s =>
      let s := logE (Json.arr #["start"]) s
      (({ s.1 with errors := .str (lit "ignore") }, s.2), .ok (.int 2)))
    else if c == "UDE_rbmut" then .user (fun s =>
      let s := logE (Json.arr #["start"]) s
      ((s.1, { s.2 with alt := true }), .ok (.int 2)))
    else if c.startsWith "UDE_rb_" then .user (PyS.pure' (.obj 54 s!"Rb_{c.drop 7}"))
    else if c.startsWith "UDE_int_" then
      match intTag (c.drop 8).toString with
      | some n => .user (PyS.pure' (.int n))
      | none => mem
    else if c.startsWith "UDE_idx_" then .user (PyS.pure' (.obj 52 s!"Idx_{c.drop 8}"))
    else mem
  | _ => mem

/-- An `MB` item's buffer request. -/
def mbRun (m : MBS) : PyS S (Option BufV) := fun s =>
  let s := logE (Json.arr #["buffer", toJson m.i]) s
  let tgt : Option (Nat × BA) := match m.tgt with
    | some a => (s.1.heap[a]?).map fun x => (a, x)
    | none => baAt s.1 s.1.empty
  match m.op, tgt with
  | "raise", _ => (s, .error (.valueError "mb"))
  | "set", some (a, x) =>
    if x.data.isEmpty then (s, .error (.indexError "bytearray index out of range"))
    else (baMod a (fun z => { z with data := z.data.set 0 m.c }) s, .ok (some (.bytes m.ans)))
  | "grow", some (a, x) =>
    if 0 < x.exports then (s, .error bufErr)
    else (baMod a (fun z => { z with data := z.data ++ [m.c] }) s, .ok (some (.bytes m.ans)))
  | "view", some (a, x) =>
    let o := min m.off x.data.length
    (s, .ok (some (.view a o (x.data.length - o))))
  | "none", _ => (s, .ok (some (.bytes m.ans)))
  | _, _ => (s, .error (.named "HarnessError" "mb"))

/-- A `__release_buffer__` run (`RelS`). -/
def relRun (r : RelS) : PyS S Unit := fun s =>
  let s := logE (Json.arr #["release", toJson r.i]) s
  let tgt : Option (Nat × BA) := match r.tgt with
    | some a => (s.1.heap[a]?).map fun x => (a, x)
    | none => baAt s.1 s.1.empty
  match r.op, tgt with
  | "none", _ => (s, .ok ())
  | "bb", _ => (({ s.1 with bytebuffer := .bytes r.rb }, s.2), .ok ())
  | "raise", _ => (s, .error (.valueError "rel"))
  | "set", some (a, x) =>
    if x.data.isEmpty then (s, .error (.indexError "bytearray index out of range"))
    else (baMod a (fun z => { z with data := z.data.set 0 r.c }) s, .ok ())
  | "grow", some (a, x) =>
    if 0 < x.exports then (s, .error bufErr)
    else (baMod a (fun z => { z with data := z.data ++ [r.c] }) s, .ok ())
  | _, _ => (s, .error (.named "HarnessError" "rel"))

def rx (tbl : List Str) : RX S where
  decode := decodeLoad
  ude e := match e with
    | .named c _ => c == "UnicodeDecodeError" || c == "UDESub" || c.startsWith "UDE_"
    | _ => false
  start := startAttr
  cmp op _ _ := harness s!"cmp {op}"
  len v := match subOf tbl v with
    | some d => PyS.pure' d.length
    | none => harness "len"
  sliceTo v st := match subOf tbl v with
    | some d => do let i ← sliceIdx hooks0 st; PyS.pure' (.str (d.take (stopOf i d.length)))
    | none => harness "sliceTo"
  iadd a b :=
    if (subOf tbl a).isSome || (subOf tbl b).isSome then subAdd tbl "+=" a b else harness "iadd"
  imul v _ := match v with
    | .obj 1 "bool" => PyS.pure' (.int 2)
    | .obj 0 "bool" => PyS.pure' (.int 0)
    | _ => harness "imul"
  splitlines v k := match subOf tbl v with
    | some d => PyS.pure' ((StrSearch.strSplitlines d k).map .str)
    | none => harness "splitlines"
  join _ := harness "join"
  buffer v := match v with
    | .obj a "BAS" | .obj a "BASR" => fun s => (s, .ok (some (.view a 0 (baData s.1 a).length)))
    | .obj n "MB" | .obj n "MBR" => fun s => match s.2.mbs[n - 4000]? with
      | some m => mbRun m s
      | none => (s, .error (.named "HarnessError" "mb"))
    | _ => PyS.pure' none
  release v _ := match v with
    | .obj n "MBR" => fun s => match s.2.mbs[n - 4000]? with
      | some { rel := some r, .. } => relRun r s
      | _ => (s, .error (.named "HarnessError" "mbr"))
    | .obj a "BASR" => fun s => match s.2.basr.lookup a with
      | some r => relRun r s
      | none => (s, .error (.named "HarnessError" "basr"))
    | _ => PyS.pure' ()
  unraisable e msg := fun s =>
    let s := logE (Json.arr #["unraisable", toJson e.className, toJson msg]) s
    if s.2.uh then (({ s.1 with bytebuffer := .bytes [117] }, s.2), .ok ()) else (s, .ok ())
  strSub := subOf tbl
  bytesSub _ := false
  seqSize v s := match v with
    | .obj n tp => if (tp == "list" || tp == "dict") && 2000 ≤ n then (s.2.objs[n - 2000]?).map List.length else none
    | _ => none

def encLB (tbl : List Str) (b : RB) : Option (List Val) → Json
  | none => Json.mkObj [("t", "none")]
  | some xs => Json.mkObj [("t", "list"), ("v", Json.arr (xs.map (encR tbl b)).toArray)]

def stateJ (tbl : List Str) (b : RB) : Json :=
  Json.arr #[encR tbl b b.bytebuffer, encR tbl b b.charbuffer, encLB tbl b b.linebuffer]

def runOps (tbl : List Str) (fuel : Nat) (ba : Bool) : List Json → S → Except String (List Json × S)
  | [], s => pure ([], s)
  | op :: ops, s => do
    let a ← op.getArr?
    let name ← a[0]!.getStr?
    let args ← (a.toList.drop 1).mapM decV
    let arg := fun i d => args.getD i d
    let H := hooks tbl
    let X := rx tbl
    let (s1, r) := match name with
      | "read" => srRead H X fuel (arg 0 (.int (-1))) (arg 1 (.int (-1))) (arg 2 vFalse) s
      | _ => srReadline H X (srReadCall H X fuel) fuel (arg 0 .none) (arg 1 vTrue) s
    let (rest, s2) ← runOps tbl fuel ba ops s1
    let al : List (String × Json) := if ba then
      [("al", Json.arr #[encR tbl s1.1 s1.1.empty, toJson (s1.1.charbuffer.is s1.1.empty),
        toJson (match r with | .ok v => v.is s1.1.empty | .error _ => false)])] else []
    let al := if s1.2.lbHeap.isEmpty then al else al ++
      [("lbh", Json.arr (s1.2.lbHeap.map fun a =>
        Json.arr #[toJson (baData s1.1 a), toJson (decide (0 < ((s1.1.heap[a]?).map (·.exports)).getD 0))]).toArray)]
    pure (Json.mkObj ([("res", encRes (encR tbl s1.1) r), ("st", stateJ tbl s1.1)] ++ al) :: rest, s2)

/-- The `"rel"` of a join item; `rk` an item index (its heap address) or `"sep"`. -/
def parseRel (x : Json) (ys : List Val) : Except String RelS := do
  let r ← field x "rel"
  let tgt : Option Nat ← match (r.getObjVal? "rk").toOption with
    | some (Json.str "sep") => pure none
    | some kj => do
      let ki ← kj.getNat?
      match ys[ki]? with
      | some (.obj a _) => pure (some a)
      | _ => throw "rel target"
    | none => pure none
  return { i := ← getNat r "i", op := ← getStr r "rop", tgt, c := ← getNat r "c", rb := ← getSeq r "rb" }

def runRead (j : Json) : Except String Json := do
  let chunks ← (← (← field j "chunks").getArr?).toList.mapM decV
  let dscript := match j.getObjVal? "dscript" with
    | .ok a => (a.getArr?.toOption.getD #[]).toList
    | .error _ => []
  let dec ← getStr j "dec"
  let errors := Val.str (lit (← getStr j "errors"))
  let cbt ← getStr j "cbt"
  let ba := cbt == "bytearray"
  let empty : Val := if cbt == "bytes" then .bytes [] else if ba then .obj 0 "bytearray" else .str []
  let init ← field j "init"
  let bb ← match init.getObjVal? "bytebuffer" with
    | .ok v => decV v
    | .error _ => pure (.bytes [])
  let tbl : List Str ← match j.getObjVal? "subs" with
    | .ok a => do (← a.getArr?).toList.mapM fun x => do (← x.getArr?).toList.mapM (·.getNat?)
    | .error _ => pure []
  let cb ← match init.getObjVal? "charbuffer" with
    | .ok v => decR v
    | .error _ => pure empty
  let lbJ : Option (List Json) := match init.getObjVal? "linebuffer" with
    | .ok v => match v.getArr? with
      | .ok xs => some xs.toList
      | .error _ => none
    | .error _ => none
  -- `bas` and `mb` items are built after the others are allocated; a placeholder until then
  let lb ← match lbJ with
    | some xs => pure (some (← xs.mapM fun x => do
        match (← getStr x "t") with
        | "bas" | "basr" => pure (Val.bytearray (← getSeq x "v"))
        | "mb" => pure Val.none
        | _ => decR x))
    | none => pure none
  let heap0 : List BA := if ba then [{ data := [] }] else []
  let b0 : RB := { stream := streamV, errors := errors, bytebuffer := Val.none, empty := empty,
                   charbuffer := Val.none, linebuffer := none, heap := heap0 }
  let pload := match j.getObjValAs? Nat "pload" with
    | .ok n => n
    | .error _ => 0
  let uh : Bool := (j.getObjValAs? Bool "uh").toOption.getD false
  let w : RW := { chunks, dscript, dec, pload, uh }
  -- each `bytearray` in the initial attributes is its own new object
  let s0 : S := (b0, w)
  let (s0, bb) := match allocDeep bb s0 with | (s', .ok v) => (s', v) | (s', .error _) => (s', bb)
  let (s0, cb) := match allocDeep cb s0 with | (s', .ok v) => (s', v) | (s', .error _) => (s', cb)
  let rec allocL : List Val → S → S × List Val
    | [], s => (s, [])
    | x :: xs, s => match allocDeep x s with
      | (s1, .ok y) => let (s2, ys) := allocL xs s1; (s2, y :: ys)
      | (s1, .error _) => let (s2, ys) := allocL xs s1; (s2, x :: ys)
  let (s0, lb) := match lb with
    | some xs => let (s', ys) := allocL xs s0; (s', some ys)
    | none => (s0, none)
  -- `BAS` items: the allocated object with the subclass's name; `MB` items: their specs
  let (s0, lb) ← match lb, lbJ with
    | some ys, some xs => do
      let mut out : List Val := []
      let mut mbs : Array MBS := #[]
      let mut basr : List (Nat × RelS) := []
      for (y, x) in ys.zip xs do
        match (← getStr x "t") with
        | "bas" => match y with
          | .obj a _ => out := out ++ [.obj a "BAS"]
          | _ => throw "bas"
        | "basr" => match y with
          | .obj a _ =>
            out := out ++ [.obj a "BASR"]
            basr := basr ++ [(a, ← parseRel x ys)]
          | _ => throw "basr"
        | "mb" =>
          let k : Option Json := (x.getObjVal? "k").toOption
          let tgt : Option Nat ← match k with
            | some (Json.str "sep") => pure none
            | some kj => do
              let ki ← kj.getNat?
              match ys[ki]? with
              | some (.obj a _) => pure (some a)
              | _ => throw "mb target"
            | none => pure none
          let mi ← getNat x "i"
          let mop ← getStr x "op"
          let mans ← getSeq x "ans"
          let mc : Nat := (x.getObjValAs? Nat "c").toOption.getD 0
          let moff : Nat := (x.getObjValAs? Nat "off").toOption.getD 0
          let rel : Option RelS ← match (x.getObjVal? "rel").toOption with
            | some _ => pure (some (← parseRel x ys))
            | none => pure none
          let m : MBS := { i := mi, op := mop, tgt, c := mc, ans := mans, off := moff, rel }
          out := out ++ [.obj (4000 + mbs.size) (if rel.isSome then "MBR" else "MB")]
          mbs := mbs.push m
        | _ => out := out ++ [y]
      let heapAddrs := (ys.zip xs).filterMap fun (y, _) => match y with
        | .obj a "bytearray" => some a
        | _ => none
      pure ((s0.1, { s0.2 with mbs, basr, lbHeap := heapAddrs }), some out)
    | lb, _ => pure (s0, lb)
  let s0 : S := ({ s0.1 with bytebuffer := bb, charbuffer := cb, linebuffer := lb }, s0.2)
  let ops := (← (← field j "ops").getArr?).toList
  let (steps, s) ← runOps tbl 200 ba ops s0
  return Json.mkObj [("ok", Json.mkObj [("steps", Json.arr steps.toArray), ("log", Json.arr s.2.log)])]

end PyLean.UnicodeObj.CodecsPyReadDiff
