import PyLean.DiffCore
import PyLean.TextLibs.DifflibHtml
import PyLean.TextLibs.DifflibBytes
import PyLean.TextLibs.DifflibCloseDiff
import PyLean.TextLibs.DifflibSetupDiff
import PyLean.TextLibs.DifflibRatio
import PyLean.TextLibs.DifflibGenDiff
import PyLean.TextLibs.DifflibDifferDiff

/-! `difflib.*` difftest cases; see `difftest/textlibs_diff.py`. -/

namespace PyLean.TextLibs.Difflib

open Lean PyLean PyLean.Diff

def nats (j : Json) : Except String (List Nat) := do
  (← j.getArr?).toList.mapM Json.getNat?

def tagS : Tag → String
  | .replace => "replace" | .delete => "delete" | .insert => "insert" | .equal => "equal"

def opJ (o : Op) : Json :=
  Json.arr #[toJson (tagS o.1), toJson o.2.1, toJson o.2.2.1, toJson o.2.2.2.1, toJson o.2.2.2.2]

def tJ (t : T) : Json := Json.arr #[toJson t.1, toJson t.2.1, toJson t.2.2]

def excJ (e : PyExc) : Json := Json.arr #[toJson "exc", encPy (fun (_ : Unit) => Json.null) (.error e)]

/-- Run a list of method calls; a raising call is reported and the rest are still run. -/
def step (s : SM) (c : Json) : Except String (SM × Json) := do
  let op ← getStr c "op"
  match op with
  | "blocks" =>
    match getBlocks s with
    | .ok (s, r) => return (s, Json.arr (r.map tJ).toArray)
    | .error e => return (s, excJ e)
  | "opcodes" =>
    match getOpcodes s with
    | .ok (s, r) => return (s, Json.arr (r.map opJ).toArray)
    | .error e => return (s, excJ e)
  | "grouped" =>
    match getGrouped s (← getNat c "n") with
    | .ok (s, r) => return (s, Json.arr (r.map fun g => Json.arr (g.map opJ).toArray).toArray)
    | .error e => return (s, excJ e)
  | "ratio" =>
    match ratioPair s with
    | .ok (s, m, l) => return (s, Json.arr #[toJson m, toJson l])
    | .error e => return (s, excJ e)
  | "quick" =>
    let (s, m, l) := quickPair s
    return (s, Json.arr #[toJson m, toJson l])
  | "real" =>
    let (m, l) := realQuickPair s
    return (s, Json.arr #[toJson m, toJson l])
  | "longest" =>
    match findLongest s (← getNat c "alo") (← getNat c "ahi") (← getNat c "blo") (← getNat c "bhi") with
    | .ok r => return (s, tJ r)
    | .error e => return (s, excJ e)
  | "seq1" => return (setSeq1 s (← nats (← field c "x")) (← getBool c "same"), Json.null)
  | "seq2" =>
    match setSeq2 s (← nats (← field c "x")) (← getBool c "same") with
    | (s, .ok ()) => return (s, Json.null)
    | (s, .error e) => return (s, excJ e)
  | "seqs" =>
    match setSeqs s (← nats (← field c "x")) (← nats (← field c "y")) (← getBool c "same") (← getBool c "same2") with
    | (s, .ok ()) => return (s, Json.null)
    | (s, .error e) => return (s, excJ e)
  | _ => throw s!"unknown op {op}"

/-- An element of `difflib.obj`: its value, its `__hash__`, which raises if `none`, the elements its `__eq__` raises on, and
its kind: an object of our class whose `__hash__` raises `ValueError`, `TypeError` (`"T"`) or a subclass of it (`"S"`), or a
`list`, `set` or `frozenset` (`"fs"`) of the value, or a set of a subclass whose `__hash__` raises `TypeError` (`"setT"`), a
subclass of it (`"setS"`) or `ValueError` (`"setV"`). An object of our class with `nan` equals nothing. An element is its index
in the table, so `is` is equality of indices. -/
structure El where
  v : Nat
  h : Option Nat
  bad : List Nat
  k : String := "V"
  nan : Bool := false

def El.isSet (x : El) : Bool := x.k == "set" || x.k == "setT" || x.k == "setS" || x.k == "setV"

def El.plain (x : El) : Bool := x.k == "list" || x.k == "fs" || x.isSet

def elOps (t : Array El) : Ops Nat where
  hash i :=
    let x := t.getD i {v := 0, h := none, bad := []}
    match x.h, x.k with
    | some h, _ => .ok h
    | none, "fs" => .ok (1000000 + x.v)
    | none, "list" => .error (.typeError "unhashable type: 'list'")
    | none, "set" => .error (.typeError "unhashable type: 'set'")
    | none, "T" | none, "setT" => .error (.typeError s!"hash {i}")
    | none, "S" | none, "setS" => .error (.named "Sub" s!"hash {i}")
    | none, _ => .error (.valueError s!"hash {i}")
  eq i j :=
    let x := t.getD i {v := 0, h := none, bad := []}
    let y := t.getD j {v := 0, h := none, bad := []}
    if x.plain && y.plain then .ok (x.v == y.v && (x.k == "list") == (y.k == "list"))
    else
      let (i, j, x) := if x.plain then (j, i, y) else (i, j, x)  -- `__eq__` of our class, reflected
      if x.bad.contains j then .error (.valueError s!"eq {i} {j}")
      else .ok (x.v == (t.getD j {v := 0, h := none, bad := []}).v && !x.nan)
  same i j := i == j
  ty i :=
    let x := t.getD i {v := 0, h := none, bad := []}
    if x.k == "fs" then "frozenset" else if x.isSet && x.k != "set" then "mod.Out." ++ x.k else if x.plain then x.k else "mod.Out.El"
  frozen i :=
    let x := t.getD i {v := 0, h := none, bad := []}
    if x.isSet then some (1000000 + x.v) else none
  subTE c := c == "Sub"

/-- An argument that may be left out (`"-"`) or `None`. -/
def argOf (c : Json) (k : String) : Except String (Option (Option Nat)) := do
  match ← field c k with
  | Json.null => return some none
  | Json.str _ => return none
  | x => return some (some (← x.getNat?))

/-- The outcomes of `k` calls of `next()`. -/
def nexts (o : Ops Nat) (n : Option Nat) : Nat → SMO Nat → GenG → List Json → SMO Nat × List Json
  | 0, s, _, out => (s, out)
  | k + 1, s, g, out =>
    let (s, r, g) := groupedNext o n s g
    nexts o n k s g (out ++ [match r with
      | .error e => excJ e
      | .ok none => Json.null
      | .ok (some l) => Json.arr (l.map opJ).toArray])

def stepO (o : Ops Nat) (s : SMO Nat) (c : Json) : Except String (SMO Nat × Json) := do
  let op ← getStr c "op"
  match op with
  | "blocks" =>
    match getBlocksO o s with
    | .ok (s, r) => return (s, Json.arr (r.map tJ).toArray)
    | .error e => return (s, excJ e)
  | "opcodes" =>
    match getOpcodesO o s with
    | (s, .ok r) => return (s, Json.arr (r.map opJ).toArray)
    | (s, .error e) => return (s, excJ e)
  | "grouped" =>
    match getGroupedO o s (← getNat c "n") with
    | (s, .ok r) => return (s, Json.arr (r.map fun g => Json.arr (g.map opJ).toArray).toArray)
    | (s, .error e) => return (s, excJ e)
  | "ratio" =>
    match ratioPairO o s with
    | .ok (s, m, l) => return (s, Json.arr #[toJson m, toJson l])
    | .error e => return (s, excJ e)
  | "quick" =>
    match quickPairO o s with
    | (s, .ok (m, l)) => return (s, Json.arr #[toJson m, toJson l])
    | (s, .error e) => return (s, excJ e)
  | "real" => return (s, Json.arr #[toJson (min s.a.length s.b.length), toJson (s.a.length + s.b.length)])
  | "longest" =>
    match findLongestO o s (← getNat c "alo") (← getNat c "ahi") (← getNat c "blo") (← getNat c "bhi") with
    | .ok r => return (s, tJ r)
    | .error e => return (s, excJ e)
  | "seq1" => return (setSeq1O s (← nats (← field c "x")) (← getBool c "same"), Json.null)
  | "seq2" =>
    match setSeq2O o s (← nats (← field c "x")) (← getBool c "same") with
    | (s, .ok ()) => return (s, Json.null)
    | (s, .error e) => return (s, excJ e)
  | "seqs" =>
    match setSeqsO o s (← nats (← field c "x")) (← nats (← field c "y")) (← getBool c "same") (← getBool c "same2") with
    | (s, .ok ()) => return (s, Json.null)
    | (s, .error e) => return (s, excJ e)
  | "find" =>
    match findM o s ((← argOf c "alo").map (·.getD 0)) (← argOf c "ahi") ((← argOf c "blo").map (·.getD 0)) (← argOf c "bhi") with
    | .ok r => return (s, tJ r)
    | .error e => return (s, excJ e)
  | "float" =>
    let r := match ← getStr c "f" with
      | "ratio" => ratioM o s
      | "quick_ratio" => quickM o s
      | _ => realQuickM s
    return (r.1, match r.2 with | .ok x => toJson x.bits | .error e => excJ e)
  | "next" =>
    let (s, l) := nexts o ((← argOf c "n").map (·.getD 0)) (← getNat c "k") s .fresh []
    return (s, Json.arr l.toArray)
  | "caches" =>
    let f {β : Type} (g : β → Json) (x : Option (List β)) : Json := match x with
      | some l => Json.arr (l.map g).toArray
      | none => Json.null
    return (s, Json.arr #[f tJ s.blocks, f opJ s.opcodes, f (fun (e : Nat × Nat × Nat) => Json.arr #[toJson e.1, toJson e.2.2]) s.fullb])
  | _ => throw s!"unknown op {op}"

def elOf (j : Json) : Except String El := do
  let v ← getNat j "v"
  let h : Option Nat ← match j.getObjVal? "h" with
    | .ok Json.null => pure none
    | .ok x => pure (some (← x.getNat?))
    | .error _ => pure none
  let k := match j.getObjVal? "k" with
    | .ok (.str k) => k
    | _ => "V"
  let nan := match j.getObjVal? "nan" with
    | .ok (.bool b) => b
    | _ => false
  return { v, h, bad := ← nats (← field j "bad"), k, nan }

/-- The objects `difflib.text` puts among its lines. -/
def otherLine : Nat → LineO
  | 0 => .other "int" (toStr "1") true
  | 1 => .other "bytes" (toStr "b'x'") true
  | 2 => .other "NoneType" (toStr "None") true
  | _ => .other "list" (toStr "[1]") false

def lineOf (j : Json) : Except String LineO := do
  match j.getObjVal? "o" with
  | .ok k => return otherLine (← k.getNat?)
  | .error _ => return .str (← nats j)

def seqOf (j : Json) : Except String SeqArg := do
  match j.getObjVal? "str" with
  | .ok x => return .str (← nats x)
  | .error _ => return .lines ((← (← j.getArr?).mapM lineOf).toList)

def textArg (j : Json) (k : String) : Except String TextArg := do
  let x ← field j k
  match x.getObjVal? "bad" with
  | .ok _ => return .other "b'x'"
  | .error _ => return .str (← nats x)

def strsJ (l : List Str) : Json := Json.arr (l.map fun s => Json.arr (s.map toJson).toArray).toArray

def emitJ (e : Emit) : Json :=
  match e.2 with
  | .ok () => Json.arr #[strsJ e.1, Json.null]
  | .error x => Json.arr #[strsJ e.1, excJ x]

def strsOf (j : Json) : Except String (List Str) := do
  return (← (← j.getArr?).mapM nats).toList

/-- `null`, or the junk and the raising items of a callback. -/
def lineFn (j : Json) : Except String (Option (Str → Py Bool)) := do
  if j.isNull then return none
  let junk ← strsOf (← field j "junk")
  let boom ← strsOf (← field j "boom")
  return some fun x => if boom.contains x then .error (.valueError "boom") else .ok (junk.contains x)

def charFn (j : Json) : Except String (Option (Nat → Py Bool)) := do
  if j.isNull then return none
  match j.getStr? with
  | .ok _ => return some fun c => .ok (isCharJunk c)
  | .error _ =>
    let junk ← nats (← field j "junk")
    let boom ← nats (← field j "boom")
    return some fun x => if boom.contains x then .error (.valueError "boom") else .ok (junk.contains x)

/-- An int, or `{"p10": k, "add": a, "neg": b}` for `±(10 ** k + a)` (JSON cannot carry ints past the
`str` limit). -/
def djintSpec (j : Json) : Except String Int := do
  match j.getInt? with
  | .ok n => return n
  | .error _ =>
    let k ← getNat j "p10"
    let a ← getInt j "add"
    let v : Int := (10 : Int) ^ k + a
    return if (← getBool j "neg") then -v else v

def runText (j : Json) : Except String Json := do
  let op ← getStr j "op"
  match op with
  | "unified" =>
    let r := unifiedDiff (← seqOf (← field j "a")) (← seqOf (← field j "b")) (← textArg j "f") (← textArg j "t")
      (← textArg j "fd") (← textArg j "td") (← getNat j "n") (← textArg j "lt")
    return encPy strsJ r
  | "context" =>
    let r := contextDiff (← seqOf (← field j "a")) (← seqOf (← field j "b")) (← textArg j "f") (← textArg j "t")
      (← textArg j "fd") (← textArg j "td") (← getNat j "n") (← textArg j "lt")
    return encPy (fun (x : Json) => x) (.ok (emitJ r))
  | "ndiff" =>
    let e := compareO (← lineFn (← field j "lj")) (← charFn (← field j "cj")) (← strsOf (← field j "a")) (← strsOf (← field j "b"))
    let r1 := if e.2 matches .ok () then restoreO e.1 1 else .ok []
    let r2 := if e.2 matches .ok () then restoreO e.1 2 else .ok []
    return encPy (fun (x : Json) => x) (.ok (Json.arr #[emitJ e, encPy strsJ r1, encPy strsJ r2]))
  | "restore" => return encPy strsJ (restoreO (← strsOf (← field j "d")) (← getInt j "which"))
  | "range" =>
    return encPy (fun (x : Json) => x) (.ok (strsJ [fmtRangeU (← getNat j "s") (← getNat j "e"), fmtRangeC (← getNat j "s") (← getNat j "e")]))
  | "junk" =>
    let l ← nats (← field j "s")
    return encPy (fun (x : Json) => x) (.ok (Json.arr #[toJson (isLineJunk l), toJson (l.map isCharJunk)]))
  | "keepws" =>
    return encPy strsJ (.ok [keepWs (← nats (← field j "s")) (← nats (← field j "tags"))])
  | "ratio" =>
    return encPy (fun (x : PyLean.Binary64.F64) => toJson x.bits) (calcRatioPy (← djintSpec (← field j "m")) (← djintSpec (← field j "l")))
  | "charjunk" =>
    let ch : ChArg ← match (← field j "ch").getStr? with
      | .ok ty => pure (.other ty)
      | .error _ => pure (.str (← nats (← field j "ch")))
    let ws : WsArg ← match j.getObjVal? "ws" with
      | .ok w =>
        match w.getObjVal? "list" with
        | .ok l =>
          let mem ← strsOf l
          let boom := (w.getObjVal? "boom").toOption.isSome
          pure (.other fun c => if boom then .error (.valueError "boom") else
            match c with
            | .str c => .ok (mem.contains c)
            | .other _ => .ok false)
        | .error _ => pure (.str (← nats w))
      | .error _ => pure wsDefault
    return encPy toJson (isCharJunkPy ch ws)
  | "rangeI" =>
    let s ← djintSpec (← field j "s")
    let e ← djintSpec (← field j "e")
    return encPy (fun (x : Json) => x) (.ok (Json.arr #[encPy (fun (x : Str) => Json.arr (x.map toJson).toArray) (fmtRangeUPy s e), encPy (fun (x : Str) => Json.arr (x.map toJson).toArray) (fmtRangeCPy s e)]))
  | "close" =>
    return encPy strsJ (closeMatchesG charOps CloseDiff.strPoss CloseDiff.sorter (← nats (← field j "w"))
      false (← strsOf (← field j "ps")) (← getInt j "n") (.float (PyLean.Binary64.F64.ofBits (← getNat j "cut"))))
  | _ => throw s!"unknown op {op}"


/-! ### `_mdiff` and `HtmlDiff` cases -/

def djstrJ (s : Str) : Json := Json.arr (s.map toJson).toArray

def djlnJ : LN → Json
  | .int n => Json.mkObj [("i", toJson n)]
  | .str s => Json.mkObj [("s", djstrJ s)]
  | .none => Json.null

def djsideJ : Option Side → Json
  | some (l, t) => Json.arr #[djlnJ l, djstrJ t]
  | none => Json.null

def djflagJ : Option Bool → Json
  | some b => toJson b
  | none => Json.null

def djitemJ (i : Item) : Json := Json.arr #[djsideJ i.1, djsideJ i.2.1, djflagJ i.2.2]

def djgenJ {β : Type} (f : β → Json) (g : Gen β) : Json :=
  Json.arr #[Json.arr (g.1.map f).toArray, match g.2 with | .ok () => Json.null | .error e => excJ e]

def djresJ {β : Type} (f : β → Json) : Py β → Json
  | .ok v => f v
  | .error e => excJ e

def djlnOf (j : Json) : Except String LN := do
  if j.isNull then return .none
  match j.getObjVal? "i" with
  | .ok v => return .int (← v.getInt?)
  | .error _ => return .str (← nats (← field j "s"))

def djsideOf (j : Json) : Except String (Option Side) := do
  if j.isNull then return none
  let a ← j.getArr?
  return some (← djlnOf (a.getD 0 Json.null), ← nats (a.getD 1 Json.null))

def djflagOf (j : Json) : Except String (Option Bool) := do
  if j.isNull then return none
  return some (← j.getBool?)

def djitemOf (j : Json) : Except String Item := do
  let a ← j.getArr?
  return (← djsideOf (a.getD 0 Json.null), ← djsideOf (a.getD 1 Json.null), ← djflagOf (a.getD 2 Json.null))

def djitemsOf (j : Json) : Except String (Gen Item) := do
  let items ← (← (← field j "items").getArr?).toList.mapM djitemOf
  let fin : Py Unit := if (← getBool j "boom") then .error (.valueError "boom") else .ok ()
  return (items, fin)

def djoptStrJ : Option Str → Json
  | some s => djstrJ s
  | none => Json.null

def djxml (c : Nat) : Str := toStr "&#" ++ decS c ++ [59]

/-- A code point as three or four bytes, and back. -/
def dj3 (c : Nat) : List Nat := [c / 65536, c / 256 % 256, c % 256]
def djun3 : List Nat → Str
  | a :: b :: c :: r => (a * 65536 + b * 256 + c) :: djun3 r
  | _ => []
def dj4 (c : Nat) : List Nat := [c % 256, c / 256 % 256, c / 65536 % 256, c / 16777216]
def djun4 : List Nat → Str
  | a :: b :: c :: d :: r => (a + b * 256 + c * 65536 + d * 16777216) :: djun4 r
  | _ => []

/-- A built-in codec as `make_file` sees it: with `'xmlcharrefreplace'` the characters it cannot encode
become `&#..;`, and the decoder gives back what was encoded (the byte layout is not observable here). -/
def djcpC (keep : Nat → Bool) : TextCodec where
  enc s e := if e = toStr "xmlcharrefreplace" then
      .ok (.bytes ((s.flatMap fun c => if keep c then [c] else djxml c).flatMap dj3))
    else .error (.named "UnicodeEncodeError" "strict")
  dec b := .ok (.str (djun3 b))

/-- The codecs `textlibs_diff.py` registers (`pfx-*`), and the built-in ones it uses. -/
def djlookOf (n : String) : Lookup :=
  match n with
  | "utf-8" | "utf-16" => .text (djcpC fun c => !(0xD800 ≤ c && c ≤ 0xDFFF))
  | "ascii" => .text (djcpC fun c => c < 128)
  | "latin-1" => .text (djcpC fun c => c < 256)
  | "rot13" | "base64" | "pfx-nontext" => .nonText
  | "pfx-search" => .fails (.valueError "s")
  | "pfx-tag" => .text ⟨fun _ e => .ok (.bytes (if e = toStr "xmlcharrefreplace" then [65] else [66])),
      fun b => .ok (.str (b ++ [33]))⟩
  | "pfx-echo" => .text ⟨fun s _ => .ok (.bytes (s.flatMap dj4)), fun b => .ok (.str (djun4 b))⟩
  | "pfx-empty" => .text ⟨fun _ _ => .ok (.bytes []), fun _ => .error (.valueError "d")⟩
  | "pfx-decerr" => .text ⟨fun _ _ => .ok (.bytes [65]), fun _ => .error (.valueError "d")⟩
  | "pfx-ba" => .text ⟨fun _ _ => .ok (.bytearray [65]), fun _ => .ok (.str (toStr "ok"))⟩
  | "pfx-other" => .text ⟨fun _ _ => .ok (.other "str"), fun _ => .ok (.str [])⟩
  | "pfx-notpair" => .text ⟨fun _ _ => .ok .notPair, fun _ => .ok (.str [])⟩
  | "pfx-eraise" => .text ⟨fun _ _ => .error (.valueError "e"), fun _ => .ok (.str [])⟩
  | "pfx-dother" => .text ⟨fun _ _ => .ok (.bytes [65]), fun _ => .ok (.other "int")⟩
  | "pfx-dnot" => .text ⟨fun _ _ => .ok (.bytes [65]), fun _ => .ok .notPair⟩
  | _ => .unknown

def djcharsetOf (n : Str) (we : Bool) : Charset :=
  ⟨n, djlookOf (String.ofList (n.map Char.ofNat)), we⟩

def djhdState (h : HD) (dp : Int) : Json :=
  Json.arr #[toJson dp, match h.pfx with | some (a, b) => Json.arr #[djstrJ a, djstrJ b] | none => Json.null]

/-- One method call on the object: its result, and the state after it. -/
def djhtmlStep (h : HD) (dp : Int) (c : Json) : Except String (HD × Int × Json) := do
  let op ← getStr c "op"
  match op with
  | "table" | "file" =>
    let a ← strsOf (← field c "a")
    let b ← strsOf (← field c "b")
    let fd ← nats (← field c "fd")
    let td ← nats (← field c "td")
    let ctx ← getBool c "ctx"
    let nlj ← field c "nl"
    let nl : NumL ← match nlj.getInt? with
      | .ok n => pure (.int n)
      | .error _ => pure (.float (PyLean.Binary64.F64.ofBits (← getNat nlj "f")))
    let cs ← if op == "table" then pure [] else nats (← field c "cs")
    let we ← if op == "table" then pure false else getBool c "we"
    let r :=
      if op == "table" then makeTable h dp a b fd td ctx nl
      else makeFile h dp a b fd td ctx nl (djcharsetOf cs we)
    return (r.1.1, r.1.2, djresJ djstrJ r.2)
  | "fmt" =>
    return (h, dp, djresJ djstrJ (formatLine h (← getInt c "side") (← djflagOf (← field c "flag")) (← djlnOf (← field c "ln"))
      (← nats (← field c "text"))))
  | "split" =>
    let g := splitTop h.wrapcolumn (← djlnOf (← field c "ln")) (← nats (← field c "text"))
    return (h, dp, djgenJ (fun (s : Side) => djsideJ (some s)) g)
  | "conv" =>
    let fl ← (← (← field c "fl").getArr?).toList.mapM fun x => if x.isNull then pure none else some <$> nats x
    let tl ← (← (← field c "tl").getArr?).toList.mapM fun x => if x.isNull then pure none else some <$> nats x
    let gl ← (← (← field c "gl").getArr?).toList.mapM djflagOf
    let nlj ← field c "nl"
    let nl : NumL ← match nlj.getInt? with
      | .ok n => pure (.int n)
      | .error _ => pure (.float (PyLean.Binary64.F64.ofBits (← getNat nlj "f")))
    let r := convertFlags h fl tl gl (← getBool c "ctx") nl
    return (h, dp, djresJ (fun (x : List (Option Str) × List (Option Str) × List (Option Bool) × List Str × List Str) =>
      Json.arr #[Json.arr (x.1.map djoptStrJ).toArray, Json.arr (x.2.1.map djoptStrJ).toArray,
        Json.arr (x.2.2.1.map djflagJ).toArray, strsJ x.2.2.2.1, strsJ x.2.2.2.2]) r)
  | "collect" =>
    let r := collectLines h (← djitemsOf c)
    return (h, dp, djresJ (fun (x : List (Option Str) × List (Option Str) × List (Option Bool)) =>
      Json.arr #[Json.arr (x.1.map djoptStrJ).toArray, Json.arr (x.2.1.map djoptStrJ).toArray,
        Json.arr (x.2.2.map djflagJ).toArray]) r)
  | "wrap" =>
    return (h, dp, djgenJ djitemJ (lineWrapper h (← djitemsOf c)))
  | "tabs" =>
    let r := tabNewlineReplace h (← strsOf (← field c "a")) (← strsOf (← field c "b"))
    return (h, dp, djresJ (fun (x : List Str × List Str) => Json.arr #[strsJ x.1, strsJ x.2]) r)
  | "prefix" =>
    match makePrefix h dp with
    | .ok (h, dp) => return (h, dp, Json.null)
    | .error e => return (h, dp, excJ e)
  | _ => throw s!"unknown op {op}"

def djrunHtml (j : Json) : Except String Json := do
  let i ← field j "init"
  let ts : TabArg ← match (← field i "tabsize").getInt? with
    | .ok n => pure (.int n)
    | .error _ => pure (.other (← getStr i "tabsize"))
  let wc ← getOptInt i "wc"
  let h := hdInit ts wc (← lineFn (← field i "lj")) (← charFn (← field i "cj"))
  let mut h := h
  let dp0 ← djintSpec (← field j "dp")
  let big := ((← field j "dp").getInt?).toOption.isNone
  let mut dp := dp0
  let mut out : Array Json := #[]
  for c in (← (← field j "ops").getArr?) do
    let (h', dp', r) ← djhtmlStep h dp c
    h := h'
    dp := dp'
    out := out.push (Json.arr #[r, if big then (match djhdState h dp with | Json.arr a => Json.arr (a.set! 0 (Json.mkObj [("d", toJson (dp - dp0))])) | x => x) else djhdState h dp])
  return encPy (fun (x : Json) => x) (.ok (Json.arr out))

def djrunMdiff (j : Json) : Except String Json := do
  let g := mdiff (← strsOf (← field j "a")) (← strsOf (← field j "b")) (← getOptInt j "ctx")
    (← lineFn (← field j "lj")) (← charFn (← field j "cj"))
  return encPy (fun (x : Json) => x) (.ok (djgenJ djitemJ g))

/-! ### `diff_bytes` cases: objects of a table of user classes; `dfunc` yields the decoded `a`, `b`, the five
named arguments, `n` when asked, then extra lines -/

def djbobjOf (j : Json) : Except String BObj := do
  match j.getObjVal? "b" with
  | .ok v => return .bytes (← getBool j "ba") (← nats v)
  | .error _ =>
    match j.getObjVal? "s" with
    | .ok v => return .str (← nats v)
    | .error _ => return .user (← getNat j "u")

def djexcOf (j : Json) : Except String PyExc := do
  match ← getStr j "raise" with
  | "ValueError" => return .valueError (← getStr j "msg")
  | "StopIteration" => return .stopIteration
  | c => return .named c (← getStr j "msg")

/-- A method of a user class: absent (`null`), returning an object, or raising. -/
def djmethOf (ty name : String) (j : Json) : Except String (Py BObj) := do
  if j.isNull then return .error (.named "AttributeError" s!"'{ty}' object has no attribute '{name}'")
  match j.getObjVal? "ret" with
  | .ok v => return .ok (← djbobjOf v)
  | .error _ => return .error (← djexcOf j)

structure DjUser where
  ty : String
  repr : Py Str
  dec : Py BObj
  enc : Py BObj

def djuserOf (j : Json) : Except String DjUser := do
  let ty ← getStr j "ty"
  let r ← field j "repr"
  let repr : Py Str ← if r.isNull then pure (.error (.valueError "repr boom")) else pure (.ok (← nats r))
  return { ty, repr, dec := ← djmethOf ty "decode" (← field j "dec"), enc := ← djmethOf ty "encode" (← field j "enc") }

def djworld (us : List DjUser) : BWorld where
  decode k := match us[k]? with | some u => u.dec | none => .error (.named "AttributeError" "?")
  encode k := match us[k]? with | some u => u.enc | none => .error (.named "AttributeError" "?")
  tyName k := match us[k]? with | some u => u.ty | none => "?"
  repr k := match us[k]? with | some u => u.repr | none => .ok []
  attrSub c := c == "MyAttr"
  stopSub _ := false

def djbsideOf (j : Json) : Except String (Py (Gen BObj)) := do
  let xs ← (← (← field j "items").getArr?).toList.mapM djbobjOf
  match ← (← field j "end").getStr? with
  | "boom" => return .ok (xs, .error (.valueError "iter boom"))
  | "noniter" => return .error (.typeError "'int' object is not iterable")
  | "iterstop" => return .error .stopIteration
  | _ => return .ok (xs, .ok ())

def djbobjJ : BObj → Json
  | .bytes false b => Json.mkObj [("b", toJson b)]
  | .bytes true b => Json.mkObj [("ba", toJson b)]
  | .str s => Json.mkObj [("s", toJson s)]
  | .user k => Json.mkObj [("u", toJson k)]

def djrunBytes (j : Json) : Except String Json := do
  let us ← (← (← field j "users").getArr?).toList.mapM djuserOf
  let W := djworld us
  let extra ← (← (← field j "extra").getArr?).toList.mapM djbobjOf
  let dboom ← getBool j "dboom"
  let yn ← getBool j "yn"
  let dcall ← getStr j "dcall"
  let df : DFunc := fun a b f t fd td n lt =>
    match dcall with
    | "raise" => .error (.valueError "dfunc call")
    | "stop" => .error .stopIteration
    | _ => .ok (a ++ b ++ [f, t, fd, td, lt] ++ (if yn then [n] else []) ++ extra,
        if dboom then .error (.valueError "dfunc boom") else .ok ())
  let ns ← (← (← field j "named").getArr?).toList.mapM djbobjOf
  let e : BObj := .bytes false []
  let g := diffBytes W df (← djbsideOf (← field j "a")) (← djbsideOf (← field j "b"))
    (ns.getD 0 e) (ns.getD 1 e) (ns.getD 2 e) (ns.getD 3 e) (← djbobjOf (← field j "n")) (ns.getD 4 e)
  return encPy (fun (x : Json) => x) (.ok (djgenJ djbobjJ g))


def poOf (j : Json) : Except String CloseDiff.PO := do
  return ⟨← nats (← field j "e"), ← getInt j "k", ← getBool j "eqb", ← getBool j "ltb", ← getBool j "gtb"⟩

/-- `difflib.close`: `get_close_matches` over element objects and possibility objects. -/
def runClose (j : Json) : Except String Json := do
  let t ← ((← (← field j "elems").getArr?).mapM elOf)
  let pt ← ((← (← field j "poss").getArr?).mapM poOf)
  let (word, ws) ← match j.getObjVal? "w" with
    | .ok (.str _) => pure ([], true)
    | .ok w => pure (← nats w, false)
    | .error e => throw e
  let cut ← field j "cut"
  let cutoff : Cutoff ← match cut.getObjVal? "f" with
    | .ok b => pure (.float (PyLean.Binary64.F64.ofBits (← b.getNat?)))
    | .error _ => pure (.int (← djintSpec (← field cut "i")))
  let r := closeMatchesG (elOps t) (CloseDiff.poOps pt) CloseDiff.sorter word ws (← nats (← field j "ps"))
    (← djintSpec (← field j "n")) cutoff
  return encPy (fun (l : List Nat) => Json.arr (l.map toJson).toArray) r

def run (fn : String) (j : Json) : Except String Json := do
  match fn with
  | "difflib.close" => runClose j
  | "difflib.differ" => DifferDiff.runDiffer j
  | "difflib.fancy" => DifferDiff.runFancy j
  | "difflib.gen" => GenDiff.runGen j
  | "difflib.matcher" =>
    let t ← ((← (← field j "elems").getArr?).mapM elOf)
    runMatcher (elOps t) (fun x => (t.getD x {v := 0, h := none, bad := []}).v) tJ opJ j
  | "difflib.text" => runText j
  | "difflib.html" => djrunHtml j
  | "difflib.mdiff" => djrunMdiff j
  | "difflib.bytes" => djrunBytes j
  | "difflib.obj" =>
    let t ← ((← (← field j "elems").getArr?).mapM elOf)
    let o := elOps t
    let junk ← nats (← field j "junk")
    let boom ← nats (← field j "boom")
    let f : Nat → Py Bool := fun x =>
      if boom.contains x then .error (.valueError "boom") else .ok (junk.contains (t.getD x {v := 0, h := none, bad := []}).v)
    let isjunk := if ← getBool j "hasjunk" then some f else none
    match makeO o isjunk (← nats (← field j "a")) (← nats (← field j "b")) (← getBool j "auto") with
    | .error e => return encPy (fun (x : Json) => x) (.error e)
    | .ok s =>
      let ends ← (← (← field j "ends").getArr?).mapM Json.getStr?
      let mut s := { s with enda := .indexError (ends.getD 0 ""), endb := .indexError (ends.getD 1 "") }
      let mut out : Array Json := #[]
      for c in (← (← field j "ops").getArr?) do
        let (s', r) ← stepO o s c
        s := s'
        out := out.push r
      return encPy (fun (x : Json) => x) (.ok (Json.arr out))
  | "difflib.seq" =>
    let junk ← nats (← field j "junk")
    let boom ← nats (← field j "boom")
    let hasJunk ← getBool j "hasjunk"
    let f : Nat → Py Bool := fun x =>
      if boom.contains x then .error (.valueError "boom") else .ok (junk.contains x)
    let isjunk := if hasJunk then some f else none
    match make isjunk (← nats (← field j "a")) (← nats (← field j "b")) (← getBool j "auto") with
    | .error e => return encPy (fun (x : Json) => x) (.error e)
    | .ok s =>
      let mut s := s
      let mut out : Array Json := #[]
      for c in (← (← field j "ops").getArr?) do
        let (s', r) ← step s c
        s := s'
        out := out.push r
      return encPy (fun (x : Json) => x) (.ok (Json.arr out))
  | _ => throw s!"unknown fn {fn}"

end PyLean.TextLibs.Difflib
