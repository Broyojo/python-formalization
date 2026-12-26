import PyLean.CoreLibs.EnumDC.DcEff
import PyLean.CoreLibs.Functools.EffTape

/-!
A concrete world for the bodies of `DcEff.lean`. A scripted object `o0` to `o5` writes a line to a log for every operation
and takes the outcome from a tape; `c0` to `c5` are their classes, scripted too (through a metaclass). `n0`, `n1`, ... are
real lists, tuples, dicts and `Field` objects in a heap, those of the case and those the body makes. The difftest
(`difftest/corelibs_diff.py`, `enumdc.df_*`) runs CPython's functions on objects with the same scripts and compares outcome and
log; `DcEffWrong.lean` runs wrong functions here.
-/

namespace PyLean.CoreLibs.EnumDC.Eff.Tape

open PyLean PyLean.CoreLibs.Functools.Eff
open PyLean.CoreLibs.Functools.Eff.Tape (encS decS showInt readInt startsWith after)

/-- An object is named by its label. -/
abbrev L (s : String) : Ref := encS s
def un (r : Ref) : String := String.ofList (decS (Nat.log2 r + 2) r)

theorem encC_pos (c : Char) (n : Nat) : n * 2097152 + (c.toNat + 1) ≠ 0 := by omega

theorem char_lt (c : Char) : c.toNat + 1 < 2097152 := by
  have := c.valid
  have h : c.toNat < 0x110000 := by
    rcases this with h | h
    · exact Nat.lt_trans h (by decide)
    · exact h.2
  omega

def encL (l : List Char) : Nat := l.foldr (fun c n => n * 2097152 + (c.toNat + 1)) 0

theorem decS_encL : ∀ (l : List Char) (f : Nat), l.length < f → decS f (encL l) = l
  | [], f + 1, _ => by simp [encL, decS]
  | c :: l, f + 1, h => by
    have hc := char_lt c
    have e : encL (c :: l) = encL l * 2097152 + (c.toNat + 1) := rfl
    have h0 : encL (c :: l) ≠ 0 := by rw [e]; exact encC_pos c _
    have h1 : encL (c :: l) % 2097152 - 1 = c.toNat := by rw [e]; omega
    have h2 : encL (c :: l) / 2097152 = encL l := by rw [e]; omega
    rcases hn : encL (c :: l) with _ | m
    · exact absurd hn h0
    · have : decS (f + 1) (m + 1) = Char.ofNat ((m + 1) % 2097152 - 1) :: decS f ((m + 1) / 2097152) := rfl
      rw [this, ← hn, h1, h2, decS_encL l f (by simpa using h), Char.ofNat_toNat]

theorem encL_len : ∀ l : List Char, l ≠ [] → 2 ^ (l.length - 1) ≤ encL l
  | [], h => absurd rfl h
  | [c], _ => by simp [encL]
  | c :: d :: l, _ => by
    have ih := encL_len (d :: l) (by simp)
    have e : encL (c :: d :: l) = encL (d :: l) * 2097152 + (c.toNat + 1) := rfl
    have : 2 ^ ((c :: d :: l).length - 1) = 2 ^ ((d :: l).length - 1) * 2 := by simp [Nat.pow_succ]
    rw [e, this]; omega

/-- A label names one object. -/
theorem un_L (s : String) : un (L s) = s := by
  have : decS (Nat.log2 (encL s.toList) + 2) (encL s.toList) = s.toList := by
    refine decS_encL _ _ ?_
    by_cases h : s.toList = []
    · simp [h]
    · have h1 := encL_len _ h
      have h2 : s.toList.length - 1 ≤ Nat.log2 (encL s.toList) :=
        (Nat.le_log2 (by have := Nat.two_pow_pos (s.toList.length - 1); omega)).2 h1
      omega
  show String.ofList (decS (Nat.log2 (encL s.toList) + 2) (encL s.toList)) = s
  rw [this]; simp

/-- A real object. -/
inductive HObj where
  | list (l : List Ref)
  | tuple (l : List Ref)
  | dict (l : List (Ref × Ref))
  /-- An iterator, and a view of a dict, with what is left. -/
  | iter (l : List Ref)
  | field (slots : List (String × Ref))
  deriving DecidableEq

structure DS where
  /-- The outcomes each operation can have, by its key; `kind:o0` and `text:o0` are facts of the object. -/
  vals : List (String × List String)
  tape : List Nat
  log : List String
  heap : List HObj
  deriving DecidableEq

def digits (n : Nat) : String := String.ofList (showInt (.ofNat n))
def note (s : String) : EM DS Unit := fun t => (.ok (), { t with log := s :: t.log })

def pick (keys : List String) : EM DS String := fun t =>
  let xs := (keys.findSome? (fun k => t.vals.lookup k)).getD []
  let n := t.tape.headD 0
  let t' := { t with tape := t.tape.drop 1 }
  match (xs[n % xs.length]?).getD "!V" with
  | "!A" => (.error (.named "AttributeError" "a"), t')
  | "!V" => (.error (.valueError "v"), t')
  | "!T" => (.error (.typeError "t"), t')
  | "!S" => (.error .stopIteration, t')
  | "!U" => (.error (.named "UnicodeError" "u"), t')
  | "!K" => (.error (.named "KeyboardInterrupt" "k"), t')
  | s => (.ok s, t')

/-- The label of the last object made is the length of the heap before it. -/
def hnew (h : HObj) (s : DS) : Ref × DS := (L ("n" ++ digits s.heap.length), { s with heap := s.heap ++ [h] })
def mk (h : HObj) : EM DS Ref := fun s => (.ok (hnew h s).1, (hnew h s).2)

def isTag (c : Char) (s : String) : Bool := match s.toList with
  | [d, e] => d == c && e.isDigit
  | _ => false
def isO : String → Bool := isTag 'o'
def isC : String → Bool := isTag 'c'
/-- `o3` and `c3`. -/
def scripted (s : String) : Bool := isO s || isC s

def hidx (s : String) : Option Nat := match s.toList with
  | 'n' :: ds => match readInt ds with
    | some (.ofNat i) => some i
    | _ => none
  | _ => none
def hget (r : Ref) (s : DS) : Option HObj := (hidx (un r)).bind fun i => s.heap[i]?
def hset (r : Ref) (h : HObj) : EM DS Unit := fun s =>
  (.ok (), match hidx (un r) with
    | some i => { s with heap := s.heap.set i h }
    | none => s)
def obj (r : Ref) : EM DS (Option HObj) := fun s => (.ok (hget r s), s)

def kindOf (s : DS) (o : String) : String := ((s.vals.lookup ("kind:" ++ o)).getD []).headD "object"

/-- An object as the log and the result show it. -/
def rend (h : List HObj) : Nat → Ref → String
  | 0, _ => "..."
  | n + 1, r =>
    let l := un r
    match (hidx l).bind fun i => h[i]? with
    | none => l
    | some (.list xs) => "[" ++ ",".intercalate (xs.map (rend h n)) ++ "]"
    | some (.tuple xs) => "(" ++ ",".intercalate (xs.map (rend h n)) ++ ")"
    | some (.dict xs) => "{" ++ ",".intercalate (xs.map fun p => rend h n p.1 ++ "=" ++ rend h n p.2) ++ "}"
    | some (.iter _) => "<iter>"
    | some (.field xs) => "F(" ++ ",".intercalate (xs.map fun p => p.1 ++ "=" ++ rend h n p.2) ++ ")"
def show' (r : Ref) : EM DS String := fun s => (.ok (rend s.heap 40 r), s)
def shows (l : List Ref) : EM DS String := fun s => (.ok (",".intercalate (l.map (rend s.heap 40))), s)

def typeA (r : Ref) (s : DS) : String :=
  let l := un r
  match hget r s with
  | some (.list _) => "glob:list"
  | some (.tuple _) => "glob:tuple"
  | some (.dict _) => "glob:dict"
  | some (.iter _) => "glob:iterator"
  | some (.field _) => "glob:Field"
  | none =>
    if isO l then "c" ++ String.ofList (l.toList.drop 1)
    else if startsWith l "str:" then "glob:str" else if startsWith l "int:" then "glob:int"
    else if l = "None" then "glob:NoneType" else if l = "True" ∨ l = "False" then "glob:bool"
    else if l = "glob:MISSING" then "glob:sentinel" else if l = "glob:InitVarInst" then "glob:InitVar"
    else if l ∈ ["glob:_FIELD", "glob:_FIELD_CLASSVAR", "glob:_FIELD_INITVAR"] then "glob:_FIELD_BASE"
    else "glob:type"

/-- `type(o).__name__`. -/
def tname (r : Ref) (s : DS) : String :=
  let t := typeA r s
  if isC t then "T" ++ String.ofList (t.toList.drop 1) else after t "glob:"

def tn (r : Ref) : EM DS String := fun s => (.ok (tname r s), s)
def attrErr {α : Type} : EM DS α := raise (.named "AttributeError" "~")
def typeErr {α : Type} (m : String) : EM DS α := raise (.typeError m)

def getA (o : Ref) (a : String) : EM DS Ref := do
  let l := un o
  if scripted l then do
    note ("get " ++ l ++ " " ++ a)
    pure (L (← pick [a, "get"]))
  else if a = "__class__" then fun s => (.ok (L (typeA o s)), s)
  else if a = "__hash__" ∧ startsWith l "glob:" then pure (L (if l = "glob:list" ∨ l = "glob:dict" then "None" else "glob:hash"))
  else if l = "glob:dataclasses" ∧ a = "InitVar" then pure (L "glob:InitVar")
  else do
    match ← obj o with
    | some (.field xs) => match xs.lookup a with
      | some v => pure v
      | none => attrErr
    | some (.dict _) => if a = "values" ∨ a = "items" then pure (L (a ++ ":" ++ l)) else attrErr
    | _ => attrErr

/-- The hash of a dict key: `none` is a hash, `some t` the unhashable type inside. A tuple asks its items. -/
def hashA : Nat → Ref → EM DS (Option String)
  | 0, _ => pure none
  | n + 1, r => do
    if isO (un r) then do
      note ("hash " ++ un r)
      let _ ← pick ["hash"]
      pure none
    else match ← obj r with
      | some (.list _) => pure (some "list")
      | some (.dict _) => pure (some "dict")
      | some (.tuple xs) =>
        foldE (fun acc x => match acc with
          | some t => pure (some t)
          | none => hashA n x) xs none
      | _ => pure none

def hashKey (r : Ref) : EM DS Unit := do
  match ← hashA 20 r with
  | none => pure ()
  | some t => do typeErr ("cannot use '" ++ (← tn r) ++ "' as a dict key (unhashable type: '" ++ t ++ "')")

def putKey (l : List (Ref × Ref)) (h : List HObj) (k v : Ref) : List (Ref × Ref) :=
  if l.any (fun p => rend h 40 p.1 == rend h 40 k) then
    l.map fun p => if rend h 40 p.1 == rend h 40 k then (p.1, v) else p
  else l ++ [(k, v)]

def setitemA (d k v : Ref) : EM DS Unit := do
  match ← obj d with
  | some (.dict l) => do
    hashKey k
    fun s => hset d (.dict (putKey l s.heap k v)) s
  | _ =>
    if isO (un d) then do
      note ("setitem " ++ un d ++ " " ++ (← show' k) ++ " " ++ (← show' v))
      let _ ← pick ["set"]
      pure ()
    else do typeErr ("'" ++ (← tn d) ++ "' object does not support item assignment")

def iterA (o : Ref) : EM DS Ref := do
  if isO (un o) then do
    note ("iter " ++ un o)
    pure (L (← pick ["iter"]))
  else match ← obj o with
    | some (.list l) | some (.tuple l) | some (.iter l) => mk (.iter l)
    | some (.dict l) => mk (.iter (l.map (·.1)))
    | _ => do typeErr ("'" ++ (← tn o) ++ "' object is not iterable")

def nextA (it : Ref) : EM DS (Option Ref) := do
  match ← obj it with
  | some (.iter []) => pure none
  | some (.iter (x :: xs)) => do hset it (.iter xs); pure (some x)
  | _ => do
    note ("next " ++ un it)
    let x ← pick ["next"]
    pure (if x = "stop" then none else some (L x))

def pullAll (it : Ref) : Nat → EM DS (List Ref)
  | 0 => pure []
  | n + 1 => do
    match ← nextA it with
    | none => pure []
    | some x => do pure (x :: (← pullAll it n))

def unpackErr (few : Bool) (got : String) : EM DS (Ref × Ref) :=
  raise (.valueError ((if few then "not enough" else "too many") ++ " values to unpack (expected 2" ++ got ++ ")"))

def exact2 : List Ref → EM DS (Ref × Ref)
  | [a, b] => pure (a, b)
  | xs => unpackErr (decide (xs.length < 2)) (", got " ++ digits xs.length)

def unpackA (o : Ref) : EM DS (Ref × Ref) := do
  let l := un o
  if isO l then do
    let it ← iterA o
    match ← pullAll it 3 with
    | [a, b] => pure (a, b)
    | [] => unpackErr true ", got 0"
    | [_] => unpackErr true ", got 1"
    | _ => unpackErr false ""
  else match ← obj o with
    | some (.list xs) | some (.tuple xs) => exact2 xs
    | some (.dict xs) => exact2 (xs.map (·.1))
    | _ =>
      if startsWith l "str:" then
        match (after l "str:").toList with
        | [a, b] => pure (L ("str:" ++ String.ofList [a]), L ("str:" ++ String.ofList [b]))
        | cs => unpackErr (decide (cs.length < 2)) (if cs.length < 2 then ", got " ++ digits cs.length else "")
      else do typeErr ("cannot unpack non-iterable " ++ (← tn o) ++ " object")

/-- The items a consumer takes from a generator. -/
def drain (step : EM DS (Option Ref)) : Nat → EM DS (List Ref)
  | 0 => pure []
  | n + 1 => do
    match ← step with
    | none => pure []
    | some x => do pure (x :: (← drain step n))

def callable (l : String) : Bool := scripted l && l != "o1"

def callA (f : Ref) (args : List Ref) (kw : List (String × Ref)) : EM DS Ref := do
  let l := un f
  if callable l then do
    let ks ← foldE (fun acc p => do pure (acc ++ [p.1 ++ "=" ++ (← show' p.2)])) kw []
    note ("call " ++ l ++ "(" ++ (← shows args) ++ ";" ++ ",".intercalate ks ++ ")")
    pure (L (← pick ["call:" ++ l, "call"]))
  else if l = "glob:copy.deepcopy" then do
    note ("deepcopy " ++ (← shows args))
    pure (L (← pick ["deepcopy"]))
  else match l, args with
    | "glob:str", [r] =>
      if isO (un r) then do
        note ("str " ++ un r)
        pure (L (← pick ["str"]))
      else pure r
    | "glob:Field", [d, df, i, r, h, c, m, k, doc] =>
      mk (.field [("name", L "None"), ("type", L "None"), ("default", d), ("default_factory", df), ("init", i), ("repr", r),
        ("hash", h), ("compare", c), ("metadata", if un m = "None" then L "glob:_EMPTY_METADATA" else m), ("kw_only", k),
        ("doc", doc), ("_field_type", L "None")])
    | "glob:list", [r] => do match ← obj r with
      | some (.list xs) => mk (.list xs)
      | _ => typeErr "~"
    | "glob:tuple", [r] => do match ← obj r with
      | some (.list xs) => mk (.tuple xs)
      | _ => typeErr "~"
    | _, _ => do
      if startsWith l "values:" ∨ startsWith l "items:" then do
        let isV := startsWith l "values:"
        match ← obj (L (after l (if isV then "values:" else "items:"))) with
        | some (.dict xs) =>
          if isV then mk (.iter (xs.map (·.2)))
          else do
            let ts ← mapE (fun p => mk (.tuple [p.1, p.2])) xs
            mk (.iter ts)
        | _ => typeErr "~"
      else do typeErr ("'" ++ (← tn f) ++ "' object is not callable")

def callGenA (f : Ref) (step : EM DS (Option Ref)) : EM DS Ref := do
  let l := un f
  if callable l then do
    note ("callgen " ++ l)
    let k ← pick ["drain"]
    let xs ← drain step (if k = "all" then 60 else if k = "one" then 1 else 0)
    note ("got " ++ (← shows xs))
    pure (L (← pick ["call:" ++ l, "call"]))
  else if l = "glob:list" then do mk (.list (← drain step 60))
  else if l = "glob:tuple" then do mk (.tuple (← drain step 60))
  else if l = "glob:dict" then do
    let d ← mk (.dict [])
    let _ ← pullN d 60
    pure d
  else do typeErr ("'" ++ (← tn f) ++ "' object is not callable")
where
  pullN (d : Ref) : Nat → EM DS Unit
    | 0 => pure ()
    | n + 1 => do
      match ← step with
      | none => pure ()
      | some x => do
        match ← obj x with
        | some (.tuple [k, v]) => do setitemA d k v; pullN d n
        | _ => typeErr "~"

def isinstA (o : Ref) (c : String) : EM DS Bool := do
  let l := un o
  let k ← (fun s => (.ok (if isO l then kindOf s l else after (typeA o s) "glob:"), s) : EM DS String)
  if k = c then pure true
  else if isO l then do
    note ("get " ++ l ++ " __class__")
    let r ← tryE (pick ["__class__", "get"]) (fun e => e.className = "AttributeError") (pure "")
    pure (decide (r = "glob:" ++ c))
  else pure false

def textOf (op : String) (o : Ref) : EM DS String := do
  let l := un o
  if isO l then do
    note (op ++ " " ++ l)
    pure (after (← pick [op]) "str:")
  else if startsWith l "str:" then pure (if op = "repr" then "'" ++ after l "str:" ++ "'" else after l "str:")
  else if startsWith l "int:" then pure (after l "int:")
  else if isC l then pure ("<class 'mod.T" ++ String.ofList (l.toList.drop 1) ++ "'>")
  else if l ∈ ["glob:list", "glob:dict", "glob:tuple", "glob:int", "glob:str", "glob:bool", "glob:type", "glob:NoneType",
      "glob:sentinel"] then pure ("<class '" ++ after l "glob:" ++ "'>")
  else if l ∈ ["glob:Field", "glob:InitVar", "glob:_FIELD_BASE"] then pure ("<class 'dataclasses." ++ after l "glob:" ++ "'>")
  else if startsWith l "glob:" then pure (after l "glob:")
  else match ← obj o with
    | some (.list []) => pure "[]"
    | _ => pure l

theorem starts_str (a : String) : startsWith ("str:" ++ a) "str:" = true := by
  simp [startsWith, String.toList_append]
theorem after_str (a : String) : after ("str:" ++ a) "str:" = a := by
  simp [after, String.toList_append, show "str:".length = 4 from rfl]
theorem isO_str (a : String) : isO ("str:" ++ a) = false := by
  simp only [isO, isTag, String.toList_append]
  rfl

def tape : DWorld DS where
  getattr := getA
  getattrO o nm := do
    if startsWith (un nm) "str:" then getA o (after (un nm) "str:")
    else do typeErr ("attribute name must be string, not '" ++ (← tn nm) ++ "'")
  setattr o a v := do
    let l := un o
    if scripted l then do
      note ("set " ++ l ++ " " ++ a ++ " " ++ (← show' v))
      let _ ← pick ["set"]
      pure ()
    else match ← obj o with
      | some (.field xs) => hset o (.field (xs.map fun p => if p.1 = a then (a, v) else p))
      | _ => attrErr
  call := callA
  callGen := callGenA
  callMap f d := do
    let l := un f
    let bad : Bool := match ← obj d with
      | some (.dict xs) => xs.any fun p => !startsWith (un p.1) "str:"
      | _ => false
    if callable l && bad then typeErr "keywords must be strings"
    else if callable l then do
      note ("callmap " ++ l ++ " " ++ (← show' d))
      pure (L (← pick ["call:" ++ l, "call"]))
    else do typeErr ("'" ++ (← tn f) ++ "' object is not callable")
  isinst := isinstA
  subtype t c s :=
    let l := un t
    decide ((if isC l then kindOf s ("o" ++ String.ofList (l.toList.drop 1)) else after l "glob:") = c)
  typeOf o s := L (typeA o s)
  truth o := do
    let l := un o
    if isO l then do
      note ("bool " ++ l)
      pure (decide ((← pick ["truth"]) = "True"))
    else match ← obj o with
      | some (.list []) | some (.tuple []) | some (.dict []) => pure false
      | _ => pure (decide (l ∉ ["False", "None", "int:0", "str:"]))
  repr := textOf "repr"
  format o := match un o with
    | l => if startsWith l "str:" then pure (after l "str:") else textOf "format" o
  eq a b := do
    if a = b then pure true
    else if isO (un b) then do
      note ("eq " ++ un b ++ " " ++ un a)
      pure (decide ((← pick ["eq"]) = "True"))
    else pure false
  contains d k := do
    match ← obj d with
    | some (.dict l) => do
      hashKey k
      fun s => (.ok (l.any fun p => rend s.heap 40 p.1 == rend s.heap 40 k), s)
    | _ => typeErr "~"
  setitem := setitemA
  iter := iterA
  next := nextA
  unpack2 := unpackA
  join l := do
    match l.findIdx? fun r => !startsWith (un r) "str:" with
    | none => pure (",".intercalate (l.map fun r => after (un r) "str:"))
    | some i => do
      typeErr ("sequence item " ++ digits i ++ ": expected str instance, " ++ (← tn (l.getD i 0)) ++ " found")
  add a b := do
    let x := un a
    let y := un b
    if startsWith x "str:" ∧ startsWith y "str:" then pure (L ("str:" ++ (after x "str:" ++ after y "str:")))
    else if isO x then do
      note ("add " ++ x ++ " " ++ y)
      pure (L (← pick ["add"]))
    else do typeErr ("unsupported operand type(s) for +: '" ++ (← tn a) ++ "' and '" ++ (← tn b) ++ "'")
  replace o _ _ := pure (L ("str:" ++ String.ofList (dropArrowNone (after (un o) "str:").toList)))
  text o := if startsWith (un o) "str:" then .ok (after (un o) "str:").toList
    else .error (.typeError ("~expected string or bytes-like object"))
  modules k := do
    let r ← show' k
    note ("modules " ++ r)
    pure (L (← pick ["modules:" ++ r, "modules"]))
  thisModule := pure (L "glob:dataclasses")
  importInspect := do
    note "import inspect"
    pure (L (← pick ["import"]))
  new m s := match m with
    | .list l => hnew (.list l) s
    | .tuple l => hnew (.tuple l) s
    | .dict l => hnew (.dict (l.map fun p => (L ("str:" ++ p.1), p.2))) s
    | .copy d => hnew ((hget d s).getD (.dict [])) s
  isAttr e := decide (e.className = "AttributeError")
  isExc e := decide (e.className ≠ "KeyboardInterrupt" ∧ e ≠ .modelFuel)
  isType e := decide (e.className = "TypeError")
  isValue e := decide (e.className = "ValueError" ∨ e.className = "UnicodeError")
  none := L "None"
  bool b := L (if b then "True" else "False")
  str s := L ("str:" ++ s)
  glob s := L ("glob:" ++ s)
  getattrO_str o a s := by simp only [un_L, starts_str, after_str, if_true]
  format_str a s := by simp only [un_L, starts_str, after_str, if_true]; rfl
  join_str l s := by
    have h : (l.map fun a => L ("str:" ++ a)).findIdx? (fun r => !startsWith (un r) "str:") = none := by
      simp [List.findIdx?_eq_none_iff, un_L, starts_str]
    have h2 : (l.map fun a => L ("str:" ++ a)).map (fun r => after (un r) "str:") = l := by
      simp [List.map_map, Function.comp_def, un_L, after_str]
    simp only [h, h2]; rfl
  add_str a b s := by simp only [un_L, starts_str, after_str, and_self, if_true]; rfl
  replace_str a s := by simp only [un_L, after_str]; rfl

end PyLean.CoreLibs.EnumDC.Eff.Tape
