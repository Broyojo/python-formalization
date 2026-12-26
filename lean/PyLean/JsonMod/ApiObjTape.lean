import PyLean.JsonMod.ApiObjSpec
import PyLean.JsonMod.DecObjTape

/-!
Concrete worlds for the bodies of `ApiObj.lean`, and how the two classes of the module refuse a keyword.

`itape` has the scripted objects `ext n` of DecObjTape.lean, whose every operation writes a line to a log and takes its
outcome from a tape, and real `str`, `bytes`, `int`, `bool` and `None` values. The wrong functions of `ApiObjWrong.lean`
run in it, and so does the difftest `difftest/json_api_diff.py`.
-/

namespace PyLean.JsonMod.ApiObj

open PyLean PyLean.JsonMod PyLean.JsonMod.DecObj

/-! ### Keywords of `JSONEncoder(...)` and `JSONDecoder(...)` -/

/-- The parameters of `JSONEncoder.__init__`, Lib/json/encoder.py:105-107. -/
def encParams : List String :=
  ["skipkeys", "ensure_ascii", "check_circular", "allow_nan", "sort_keys", "indent", "separators", "default"]

/-- The first keyword that `<cls>.__init__(self, *, <params>)` refuses, Python/ceval.c, initialize_locals. -/
def badKw {O : Type} (cls : String) (params : List String) (suggest : String → Option String) : List (String × O) → Option PyExc
  | [] => none
  | (k, _) :: t =>
    if k = "self" then some (.typeError s!"{cls}.__init__() got multiple values for argument 'self'")
    else if k ∈ params then badKw cls params suggest t
    else some (.typeError (match suggest k with
      | some w => s!"{cls}.__init__() got an unexpected keyword argument '{k}'. Did you mean '{w}'?"
      | none => s!"{cls}.__init__() got an unexpected keyword argument '{k}'"))

/-! ### The world -/

def bytesTV (l : List Nat) : TV := .tup (.glob "bytes") (.list (.chain (l.map fun n : Nat => TV.int n)))

def TV.items : TV → List TV
  | .cons a t => a :: items t
  | _ => []

def bytesOf : TV → Option (List Nat)
  | .tup (.glob "bytes") (.list t) => some ((TV.items t).filterMap fun | .int i => some i.toNat | _ => none)
  | _ => none

def tname (v : TV) : String := if (bytesOf v).isSome then "bytes" else v.typeName

def attrErr {α : Type} (v : TV) (k : String) : JM St TV α :=
  raise (.py (.named "AttributeError" s!"'{tname v}' object has no attribute '{k}'"))

def itapeGet (o : TV) (k : String) : JM St TV TV :=
  match o with
  | .ext _ | .glob _ => step "get" [o, .glob k]
  | .tup (.glob "class") n => if k = "__name__" then pure n else attrErr o k
  | _ =>
    if k = "__class__" then pure (.tup (.glob "class") (.str (cs (tname o))))
    else match o, bytesOf o, k with
      | .str _, _, "startswith" | _, some _, "startswith" | _, some _, "decode" => pure (.tup (.glob ("method " ++ k)) o)
      | _, _, _ => attrErr o k

def itapeCall (suggest : String → Option String) (f : TV) (args : List TV) (kws : List (String × TV)) : JM St TV TV :=
  let run := step "call" (f :: args ++ kws.map fun p => .tup (.glob p.1) p.2)
  let init (c : String) (ps : List String) : JM St TV TV := match badKw c ps suggest kws with
    | some e => raise (.py e)
    | none => run
  match f, args with
  | .glob "JSONEncoder", _ => init "JSONEncoder" encParams
  | .glob "JSONDecoder", _ => init "JSONDecoder" initParams
  | .ext _, _ | .glob _, _ => run
  | .tup (.glob "method startswith") (.str t), [.str p] => pure (.bool (startsWith t p))
  | .tup (.glob "method startswith") b, [p] =>
    match bytesOf b, bytesOf p, p with
    | some l, some q, _ => pure (.bool (startsWith l q))
    | some l, none, .tup p q => pure (.bool (startsWith l ((bytesOf p).getD []) || startsWith l ((bytesOf q).getD [])))
    | _, _, _ => raise .fuel
  | .tup (.glob "method decode") b, [.str e, _] =>
    match bytesOf b with
    | some l => do
      let t ← lift (decodeBytes (String.ofList (e.map Char.ofNat)) l)
      pure (.str t)
    | none => raise .fuel
  | _, _ => tErr s!"'{tname f}' object is not callable"

def itape (lim : Nat) (suggest : String → Option String) : IWorld St TV where
  toJWorld := { tape lim with
    glob := fun s => if s = "True" then .bool true else if s = "False" then .bool false else .glob s
    truth := fun o => match o with
      | .none => pure false
      | .int i => pure (i ≠ 0)
      | .bool b => pure b
      | .str t => pure (t ≠ [])
      | .ext _ => do
        match ← step "bool" [o] with
        | .bool b => pure b
        | v => tErr s!"{o.typeName}.__bool__() must return a bool, not {tname v}"
      | _ => pure true
    truth_none := fun _ => rfl
    getattr := itapeGet
    call := itapeCall suggest }
  tuple | [a, b] => .tup a b | l => .list (.chain l)
  bytes := bytesTV
  typeError t := .tup (.glob "TypeError") (.str t)
  isinstance o t := match o with
    | .ext _ => do
      match ← step "isinstance" [o, t] with
      | .bool b => pure b
      | _ => raise .fuel
    | .str _ => pure (t = .glob "str")
    | _ => pure (t ≠ .glob "str" && (bytesOf o).isSome)
  format o := match o with
    | .str t => pure t
    | .none => pure (cs "None")
    | .int i => lift (decText lim i)
    | .bool b => pure (cs (if b then "True" else "False"))
    | _ => do
      match ← step "format" [o] with
      | .str t => pure t
      | v => tErr s!"{o.typeName}.__format__() must return a str, not {tname v}"
  len o := match bytesOf o with
    | some l => pure l.length
    | none => do
      let v ← step "len" [o]
      match v.asInt with
      | some i =>
        if i < 0 then raise (.py (.valueError "__len__() should return >= 0"))
        else if i > 2 ^ 63 - 1 then raise (.py (.overflowError s!"cannot fit '{tname v}' into an index-sized integer"))
        else pure i
      | none => tErr s!"'{tname v}' object cannot be interpreted as an integer"
  item o i := match bytesOf o with
    | some l => pure (.int (l.getD i.toNat 0 : Nat))
    | none => step "item" [o, .int i]
  iter o :=
    let no : JM St TV TV := tErr s!"'{tname o}' object is not iterable"
    match o with
    | .ext n => if n < 100 then do
        let v ← step "iter" [o]
        match v with
        | .ext k => if k < 100 then pure v else tErr s!"Ext.__iter__() must return an iterator, not {tname v}"
        | _ => tErr s!"Ext.__iter__() must return an iterator, not {tname v}"
      else no
    | _ => no
  next o := fun s => match step "next" [o] s with
    | (.ok v, s) => (.ok (some v), s)
    | (.error (.stop _), s) => (.ok none, s)
    | (.error e, s) => (.error e, s)

end PyLean.JsonMod.ApiObj
