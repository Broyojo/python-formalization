import PyLean.JsonMod.DecObjLaws

/-!
A concrete world for the bodies of `DecObj.lean`. Every operation on a scripted object `ext n` writes a line to a log and
takes its outcome from a tape: a value, or `StopIteration` with any value, a `ValueError`, or another exception. The
wrong functions of `DecObjWrong.lean` run in it, and so does the difftest `difftest/json_obj_diff.py`.

`real` is a decoder with its own `_scan_once` (Lib/json/scanner.py:29-72), its own `scanstring` and scripted hooks.
-/

namespace PyLean.JsonMod.DecObj

open PyLean PyLean.JsonMod

inductive TV where
  | none
  | int (i : Int)
  | bool (b : Bool)
  | str (t : PStr)
  | glob (s : String)
  /-- A scripted object; from 100 on it has no `__index__` and no `__int__`. -/
  | ext (n : Nat)
  | tup (a b : TV)
  /-- Lists and dicts, as a chain of their items. -/
  | nil
  | cons (a t : TV)
  | list (t : TV)
  | dict (t : TV)
  deriving DecidableEq, Inhabited

def TV.chain : List TV → TV
  | [] => .nil
  | a :: t => .cons a (chain t)

/-- What a scripted operation does. -/
inductive Act where
  | ret (v : TV)
  | stop (v : TV)
  | valueError (msg : String)
  | err (n : Nat)
  deriving DecidableEq

structure St where
  tape : List Act
  log : List TV
  deriving DecidableEq

/-- A scripted operation; an empty tape gives `None`. -/
def step (op : String) (args : List TV) : JM St TV TV := fun s =>
  let s' : St := ⟨s.tape.drop 1, .cons (.glob op) (.chain args) :: s.log⟩
  match s.tape.head? with
  | some (.ret v) => (.ok v, s')
  | some (.stop v) => (.error (.stop v), s')
  | some (.valueError m) => (.error (.py (.valueError m)), s')
  | some (.err n) => (.error (.obj (.ext n)), s')
  | none => (.ok .none, s')

def TV.typeName : TV → String
  | .none => "NoneType"
  | .int _ => "int"
  | .bool _ => "bool"
  | .str _ => "str"
  | .glob _ => "type"
  | .ext n => if n < 100 then "Ext" else "Ext2"
  | .tup _ _ => "tuple"
  | .list _ => "list"
  | .dict _ => "dict"
  | .nil | .cons _ _ => "?"

def TV.asInt : TV → Option Int
  | .int i => some i
  | .bool b => some (if b then 1 else 0)
  | _ => Option.none

def tErr {α : Type} (m : String) : JM St TV α := raise (.py (.typeError m))

def wantInt : TV → JM St TV Int
  | .int i => pure i
  | .bool b => pure (if b then 1 else 0)
  | v => tErr s!"Ext.__index__() must return an int, not {v.typeName}"

def tapeUnpack : TV → JM St TV (TV × TV)
  | .tup a b => pure (a, b)
  | .str t => raise (.py (.valueError (if t.length < 2 then s!"not enough values to unpack (expected 2, got {t.length})"
      else "too many values to unpack (expected 2)")))
  | v => tErr s!"cannot unpack non-iterable {v.typeName} object"

def tape (lim : Nat) : JWorld St TV where
  none := .none
  int := .int
  text := .str
  list vs := .list (.chain vs)
  pairs ps := .list (.chain (ps.map fun p => .tup (.str p.1) p.2))
  dict ps := .dict (.chain (ps.map fun p => .tup (.str p.1) p.2))
  glob s := if s = "True" then .bool true else .glob s
  isNone v := v = .none
  asInt := TV.asInt
  typeName := TV.typeName
  hasIndex | .ext n => n < 100 | _ => false
  index o := do let v ← step "index" [o]; wantInt v
  sub o k := match o with
    | .ext _ => step "sub" [o, .int k]
    | _ => tErr s!"unsupported operand type(s) for -: '{o.typeName}' and 'int'"
  fmtD k o :=
    let bad : JM St TV PStr := tErr s!"format argument {k}: %d requires a real number, not {o.typeName}"
    match o with
    | .ext n =>
      if n < 100 then do
        match (← step "int" [o]).asInt with
        | some i => lift (decText lim i)
        | none => bad
      else bad
    | _ => bad
  str o := match o with
    | .str t => pure t
    | .none => pure (cs "None")
    | .int i => lift (decText lim i)
    | .bool b => pure (cs (if b then "True" else "False"))
    | _ => do
      match ← step "str" [o] with
      | .str t => pure t
      | v => tErr s!"__str__ returned non-string (type {v.typeName})"
  decInt := decText lim
  truth o := match o with
    | .none => pure false
    | .int i => pure (i ≠ 0)
    | .bool b => pure b
    | .str t => pure (t ≠ [])
    | .ext _ => do
      match ← step "bool" [o] with
      | .bool b => pure b
      | v => tErr s!"__bool__ should return bool, returned {v.typeName}"
    | _ => pure true
  getattr o k := step "get" [o, .glob k]
  setattr o k v := do let _ ← step "set" [o, .glob k, v]
  call f args kws := match f with
    | .ext _ | .glob _ => step "call" (f :: args ++ kws.map fun p => .tup (.glob p.1) p.2)
    | _ => tErr s!"'{f.typeName}' object is not callable"
  unpack2 := tapeUnpack
  unpackEnd o := do
    let (a, b) ← tapeUnpack o
    match b.asInt with
    | some i => pure (a, i)
    | none => raise .fuel
  valueErrorInit o t := do let _ ← step "ValueError.__init__" [o, .str t]
  scanstring s e strict := do
    match ← step "call" [.glob "scanstring", .str s, .int e, strict] with
    | .tup (.str t) (.int i) => pure (t, i)
    | _ => raise .fuel
  newDict s := (.dict .nil, s)
  none_none := by decide
  int_int _ := rfl
  none_int o h := by cases o <;> first | rfl | simp at h
  str_text _ _ := rfl
  truth_none _ := rfl

/-! ### A real decoder with scripted hooks -/

def ofDErr {α : Type} (W : JWorld St TV) (s : PStr) : DErr → JM St TV α
  | .jde m p => raiseJde W m s (.int p) false
  | .exc e => raise (.py e)
  | _ => raise .fuel

/-- `_scan_once(s, i)` without floats and constants. -/
def scanOnce (W : JWorld St TV) (strict oh ph ah : TV) (s : PStr) (i : Int) : JM St TV TV :=
  let word (t : String) (v : TV) : Option TV := if pySlice s i (i + t.length) = cs t then some (.tup v (.int (i + t.length))) else none
  let two {α : Type} (g : α → TV) (m : JM St TV (α × Int)) : JM St TV TV := do let (v, e) ← m; pure (.tup (g v) (.int e))
  match pyIndex s i with
  | none => raise (.stop (.int i))
  | some 34 => two .str (W.scanstring s (i + 1) strict)
  | some 123 => two id (jsonObject W (s.length + 1) s (i + 1) strict (.glob "scan") oh ph)
  | some 91 => two id (jsonArray W (s.length + 1) s (i + 1) (.glob "scan") ah)
  | some _ => match word "null" .none, word "true" (.bool true), word "false" (.bool false) with
    | some v, _, _ | _, some v, _ | _, _, some v => pure v
    | _, _, _ => match numberRe (s.drop (clampPos s i)) with
      | some (t, [], []) => match pyIntOfText t with
        | .ok v => pure (.tup (.int v) (.int (clampPos s i + t.length : Nat)))
        | .error e => raise (.py e)
      | some _ => raise .fuel
      | none => raise (.stop (.int i))

/-- The world of a decoder `glob "decoder"`, `n` calls deep. -/
def real (lim : Nat) (strict oh ph ah : TV) : Nat → JWorld St TV
  | 0 => { tape lim with call := fun _ _ _ => raise .fuel }
  | n + 1 =>
    let W := real lim strict oh ph ah n
    { tape lim with
      getattr := fun o k => if k = "raw_decode" then pure (.glob "raw_decode") else if k = "scan_once" then pure (.glob "scan")
        else step "get" [o, .glob k]
      scanstring := fun s e st => match pyScanstring s e (st ≠ .bool false) with
        | .ok r => pure r
        | .error e => ofDErr W s e
      call := fun f args kws => match f, args, kws with
        | .glob "scan", [.str s, .int i], [] => scanOnce W strict oh ph ah s i
        | .glob "raw_decode", [.str s], [("idx", i)] => do
          let (a, b) ← rawDecode W (.glob "decoder") s (some i)
          pure (.tup a b)
        | _, _, _ => (tape lim).call f args kws }

end PyLean.JsonMod.DecObj
