import PyLean.TextLibs.CsvObjSpec
import PyLean.DiffCore

/-!
A concrete world for the bodies of `CsvObj.lean`: every operation on a scripted object writes a line to a log and takes its
outcome, an object or an exception, from a tape; with an empty tape it raises `StopIteration`. The `csv.obj` cases of
difftest/textlibs_diff.py run the functions of Lib/csv.py on objects with the same scripts, `self` included, and with
scripted `reader`, `writer`, `zip`, `dict`, `list` and `map`, and compare the outcome and the log. `CsvObjWrong.lean` runs
wrong functions in it.
-/

namespace PyLean.TextLibs.Csv.Obj.Tape

open PyLean PyLean.CoreLibs.Functools.Eff

inductive TV where
  /-- A scripted object. -/
  | n (i : Nat)
  | none
  | int (i : Int)
  | str (s : String)
  | bool (b : Bool)
  | tup (l : List TV)
  | glob (name : String)
  /-- A new `[]`. -/
  | empty
  /-- `s.name`, a method of a `str`. -/
  | meth (s name : String)
  | gen (self rowdict it : TV)
  /-- The class that `sniff` makes, with its namespace. -/
  | cls (name : String) (base : TV) (ns : List (String × TV))
  deriving Repr, Inhabited

mutual
def beqTV : TV → TV → Bool
  | .n a, .n b => a == b
  | .none, .none => true
  | .int a, .int b => a == b
  | .str a, .str b => a == b
  | .bool a, .bool b => a == b
  | .glob a, .glob b => a == b
  | .meth a b, .meth c d => a == c && b == d
  | .tup a, .tup b => beqTVs a b
  | _, _ => false
def beqTVs : List TV → List TV → Bool
  | [], [] => true
  | a :: as, b :: bs => beqTV a b && beqTVs as bs
  | _, _ => false
end

/-- The text of an object in the log. -/
def rep : TV → String
  | .n i => "N" ++ toString i
  | .none => "None"
  | .int i => toString i
  | .str s => "'" ++ s ++ "'"
  | .bool b => if b then "True" else "False"
  | .tup _ => "tuple"
  | .glob g => "<" ++ g ++ ">"
  | .empty => "[]"
  | .meth _ _ => "method"
  | .gen _ _ _ => "gen"
  | .cls _ _ _ => "class"

structure TS where
  tape : List (Py TV)
  log : List String

abbrev M := EM TS

def note (l : String) : M Unit := fun s => (.ok (), { s with log := l :: s.log })

def stopExc : PyExc := .named "StopIteration" ""

def pop : M TV := fun s =>
  match s.tape with
  | [] => (.error stopExc, s)
  | x :: t => (x, { s with tape := t })

def terr {α : Type} : M α := raise (.typeError "~")

def isFalse : TV → Bool
  | .bool false => true
  | _ => false

def truthT : TV → M Bool
  | .n i => do note s!"truth N{i}"; let x ← pop; pure (!isFalse x)
  | .none => pure false
  | .int i => pure (i != 0)
  | .str s => pure (s != "")
  | .bool b => pure b
  | .tup l => pure (!l.isEmpty)
  | .empty => pure false
  | _ => pure true

/-- `==` of two built-in objects: `True == 1`. -/
def eqConst : TV → TV → Bool
  | .bool a, .int b => (if a then 1 else 0) == b
  | .int a, .bool b => a == (if b then 1 else 0)
  | a, b => beqTV a b

def eqT (a b : TV) : M TV :=
  match a, b with
  | .n i, b => do note s!"N{i} == {rep b}"; pop
  | a, .n i => do note s!"N{i} == {rep a}"; pop
  | a, b => pure (.bool (eqConst a b))

def neT (a b : TV) : M TV :=
  match a, b with
  | .n i, b => do note s!"N{i} != {rep b}"; pop
  | a, .n i => do note s!"N{i} != {rep a}"; pop
  | a, b => pure (.bool (!eqConst a b))

def inTupleT (a : TV) : List TV → M Bool
  | [] => pure false
  | b :: r => do
    let t ← eqT b a
    let x ← truthT t
    if x then pure true else inTupleT a r

def intOf : TV → Option Int
  | .int i => some i
  | .bool b => some (if b then 1 else 0)
  | _ => Option.none

def strOf : TV → String
  | .str s => s
  | _ => "t"

def natOf : TV → Int
  | .int i => i.natAbs
  | _ => 0

def isStopT : PyExc → Bool
  | .named "StopIteration" _ => true
  | _ => false

def iterT : TV → M TV
  | .n i => do
    note s!"iter N{i}"
    let r ← pop
    match r with
    | .n _ => pure r
    | _ => terr
  | _ => terr

def nextT : TV → M TV
  | .n i => do note s!"next N{i}"; pop
  | _ => terr

/-- `n` items of an unpacking, and then its end. -/
def unpackN (o : TV) (n : Nat) : M (List TV) :=
  match o with
  | .tup l => if l.length = n then pure l else raise (.valueError "~")
  | o => do
    let it ← iterT o
    let rec go : Nat → List TV → M (List TV)
      | 0, acc => do
        let e ← tryE (do let _ ← nextT it; pure false) isStopT (pure true)
        if e then pure acc else raise (.valueError "~")
      | k + 1, acc => do
        let x ← tryE (do let x ← nextT it; pure (some x)) isStopT (pure Option.none)
        match x with
        | some x => go k (acc ++ [x])
        | Option.none => raise (.valueError "~")
    go n []

def commas (l : List String) : String := ", ".intercalate l

def callText (args : List TV) (kwds : List (String × TV)) : String :=
  commas (args.map rep ++ kwds.map fun p => p.1 ++ "=" ++ rep p.2)

def lowerS (s : String) : String := String.ofList (s.toList.map fun c => if 'A' ≤ c ∧ c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c)

/-- `s.replace(a, b)` for the two calls of `sniff`. -/
def crlfC : List Char → List Char
  | '\r' :: '\n' :: r => '\n' :: crlfC r
  | c :: r => c :: crlfC r
  | [] => []
def replaceS (s a b : String) : String :=
  if a = "\r\n" ∧ b = "\n" then String.ofList (crlfC s.toList)
  else String.ofList (s.toList.map fun c => if a = String.singleton c then b.toList.headD c else c)

/-- `f % t` for one `%s`. -/
def percentC (t : List Char) : List Char → List Char
  | '%' :: 's' :: r => t ++ r
  | c :: r => c :: percentC t r
  | [] => []

def callT (f : TV) (args : List TV) (kwds : List (String × TV)) : M TV :=
  match f with
  | .n i => do note s!"call N{i}({callText args kwds})"; pop
  | .glob g => do note s!"{g}({callText args kwds})"; pop
  | .meth s "lower" => match args with
    | [] => pure (.str (lowerS s))
    | _ => terr
  | .meth s "replace" => match args with
    | [.str a, .str b] => pure (.str (replaceS s a b))
    | _ => terr
  | _ => terr

def world : CWorld TS TV where
  same := beqTV
  getattr o a := match o with
    | .n i => do note s!"get N{i}.{a}"; pop
    | .str s => if a = "lower" ∨ a = "replace" then pure (.meth s a) else raise (.named "AttributeError" "~")
    | _ => raise (.named "AttributeError" "~")
  setattr o a v := match o with
    | .n i => do note s!"set N{i}.{a} {rep v}"; let _ ← pop; pure ()
    | .cls _ _ _ => do note s!"set class.{a} {rep v}"; let _ ← pop; pure ()
    | _ => raise (.named "AttributeError" "~")
  call := callT
  iter := iterT
  next := nextT
  isStop := isStopT
  truth := truthT
  eq := eqT
  ne := neT
  sub a b := match a with
    | .n i => do note s!"N{i} - {rep b}"; pop
    | a => match intOf a, intOf b with
      | some x, some y => pure (.int (x - y))
      | _, _ => terr
  inTuple := inTupleT
  len o := match o with
    | .n i => do note s!"len N{i}"; let x ← pop; pure (natOf x)
    | _ => terr
  sliceFrom o k := match o with
    | .n i => do note s!"N{i}[{k}:]"; pop
    | _ => terr
  setitem o k v := match o with
    | .n i => do note s!"N{i}[{rep k}] = {rep v}"; let _ ← pop; pure ()
    | _ => terr
  repr o := match o with
    | .n i => do note s!"repr N{i}"; let x ← pop; pure (strOf x)
    | o => pure (rep o)
  percent f o := do
    let t ← (match o with
      | .n i => do note s!"str N{i}"; let x ← pop; pure (strOf x)
      | .str s => pure s
      | o => pure (rep o) : M String)
    pure (String.ofList (percentC t.toList f.toList))
  unpack2 o := do
    let l ← unpackN o 2
    match l with
    | [a, b] => pure (a, b)
    | _ => terr
  unpack4 o := do
    let l ← unpackN o 4
    match l with
    | [a, b, c, d] => pure (a, b, c, d)
    | _ => terr
  emptyList s := (.empty, s)
  newGen self d it s := (.gen self d it, s)
  newClass n b ns s := (.cls n b ns, s)
  none := .none
  int := .int
  str := .str
  bool := .bool
  glob := .glob

/-! ### Difftest -/

open Lean PyLean.Diff

partial def decV (j : Json) : Except String TV := do
  if j.isNull then return .none
  if let .ok n := j.getNat? then return .n n
  if let .ok s := j.getStr? then return .str s
  if let .ok b := j.getBool? then return .bool b
  if let .ok i := j.getObjVal? "i" then return .int (← i.getInt?)
  if let .ok g := j.getObjVal? "g" then return .glob (← g.getStr?)
  return .tup (← (← (← field j "t").getArr?).toList.mapM decV)

def decOut (j : Json) : Except String (Py TV) := do
  if let .ok x := j.getObjVal? "x" then
    let m ← getStr j "m"
    return .error (match (← x.getStr?) with
      | "ValueError" => .valueError m
      | "TypeError" => .typeError m
      | c => .named c m)
  return .ok (← decV j)

partial def encV : TV → Json
  | .cls n b ns => Json.arr (#[toJson "class", toJson n, encV b] ++ (ns.map fun p => Json.arr #[toJson p.1, encV p.2]).toArray)
  | v => toJson (rep v)

def outcome (r : Py TV) : Json := match r with
  | .ok v => Json.arr #[toJson "ok", encV v]
  | .error e => Json.arr #[toJson "exc", toJson e.className, toJson e.message]

/-- `next()` of the generator until it ends or raises. -/
def drain (self d it : TV) : Nat → TS → List Json → List Json × TS
  | 0, s, acc => (acc, s)
  | k + 1, s, acc =>
    match genStep world self d it s with
    | (.ok Option.none, s) => (acc ++ [toJson "end"], s)
    | (.ok (some v), s) => drain self d it k s (acc ++ [encV v])
    | (.error e, s) => (acc ++ [outcome (.error e)], s)

def runObj (j : Json) : Except String Json := do
  let m ← getStr j "m"
  let a ← (← (← field j "a").getArr?).toList.mapM fun x => do
    if let .ok _ := x.getObjVal? "absent" then return Option.none
    return some (← decV x)
  let kw ← (← (← field j "kw").getArr?).toList.mapM fun p => do
    let p ← p.getArr?
    return ((← p[0]!.getStr?), ← decV p[1]!)
  let extra ← (← (← field j "args").getArr?).toList.mapM decV
  let tape ← (← (← field j "tape").getArr?).toList.mapM decOut
  let s0 : TS := ⟨tape, []⟩
  let fuel := tape.length + 5
  let self : TV := .n 0
  let g (i : Nat) : Option TV := (a[i]?).join
  let v (i : Nat) : TV := (g i).getD .none
  let r ← (match m with
    | "Dialect.__init__" => pure (dialectInit world self s0)
    | "DictReader.__init__" => pure (readerInit world self (v 0) (g 1) (g 2) (g 3) (g 4) extra kw s0)
    | "DictReader.fieldnames" => pure (readerFieldnames world self s0)
    | "DictReader.__next__" => pure (readerNext world fuel self s0)
    | "DictWriter.__init__" => pure (writerInit world self (v 0) (v 1) (g 2) (g 3) (g 4) extra kw s0)
    | "DictWriter.writeheader" => pure (writeheader world self s0)
    | "DictWriter._dict_to_list" => pure (dictToList world fuel self (v 0) s0)
    | "DictWriter.writerow" => pure (writerow world self (v 0) s0)
    | "DictWriter.writerows" => pure (writerows world self (v 0) s0)
    | "Sniffer.sniff" => pure (sniffer world self (v 0) (g 1) s0)
    | _ => throw s!"unknown method {m}" : Except String (Py TV × TS))
  let (items, s) := match r with
    | (.ok (.gen a b c), s) => drain a b c fuel s []
    | (_, s) => ([], s)
  return Json.mkObj [("ok", Json.arr #[outcome r.1, Json.arr items.toArray, toJson s.log.reverse])]

end PyLean.TextLibs.Csv.Obj.Tape
