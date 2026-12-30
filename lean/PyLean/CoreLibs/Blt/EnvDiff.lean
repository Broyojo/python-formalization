import PyLean.CoreLibs.Blt.In
import PyLean.DiffCore

/-! Difftest of Blt/Env, difftest/corelibs_builtins2.py. The outside has the ordinary values and stand-ins: a method of a stand-in is written to the log and answers what is next on the tape of the case. -/

namespace PyLean.CoreLibs.Blt.EnvDiff

open Lean PyLean PyLean.Diff
open PyLean.Binary64 (F64)

abbrev D (α : Type) := Except String α
/-- ssub is of a subclass of str, x a stand-in with all methods, p an object without attributes of a class with this name, o the ordinary object of the case and od its dictionary, cls a class, tup a tuple of classes and stand-ins, pair and strs a tuple and a list that an operation made, G and L the globals and locals of the frame -/
inductive V | none | b (v : Bool) | i (v : Int) | f (v : F64) | s (v : String) | ssub (v : String) | y (v : List Nat) | a (v : List Nat) | x (n : Nat) | p (n : Nat) (name : String) | o | od | cls (n : String) | tup (l : List (String ⊕ Nat)) | pair (a b : Int) | strs (l : List String) | fn (name : String) | G | L
  deriving DecidableEq, Inhabited
inductive X | py (cls msg : String) | tape (kind : String) (n : Nat)
  deriving DecidableEq
inductive T | val (v : V) | raise (kind : String) (n : Nat)
structure St where
  tape : List T
  attrs : List (String × V)
  names : List String
  stdout : Option V
  hook : Option V
  stdin : Option V := Option.none
  stderr : Option V := Option.none
  /-- the line that waits at the terminal, and what the C library writes to stderr -/
  line : List Nat := []
  err : List Nat := []
  log : Array Json := #[]

def arr (l : List Json) : Json := .arr l.toArray
def nats (l : List Nat) : Json := arr (l.map fun (n : Nat) => (n : Json))
def enc : V → Json
  | .none => arr ["n"] | .b v => arr ["b", v] | .i v => arr ["i", toString v] | .f v => arr ["f", if v.isNaN then "nan" else toString v.bits] | .s v => arr ["s", v] | .ssub v => arr ["S", v] | .y v => arr ["y", nats v] | .a v => arr ["a", nats v]
  | .x n => arr ["x", n] | .p n t => arr ["p", n, t] | .o => arr ["o"] | .od => arr ["od"] | .cls t => arr ["k", t] | .fn t => arr ["fn", t] | .G => arr ["G"] | .L => arr ["L"]
  | .tup l => arr ["t", arr (l.map fun | .inl c => arr ["k", c] | .inr n => arr ["x", n])] | .pair a b => arr ["t", arr [arr ["i", toString a], arr ["i", toString b]]] | .strs l => arr ["new", arr (l.map fun (s : String) => arr ["s", (s : Json)])]
def tname : V → String
  | .none => "NoneType" | .b _ => "bool" | .i _ => "int" | .f _ => "float" | .s _ => "str" | .ssub _ => "StrSub" | .y _ => "bytes" | .a _ => "bytearray" | .x _ => "Stand" | .p _ n => n | .o => "Obj" | .od => "dict" | .cls _ => "type"
  | .tup _ => "tuple" | .pair _ _ => "tuple" | .strs _ => "list" | .fn _ => "function" | .G => "dict" | .L => "dict"
def cut (n : Nat) (v : V) : String := String.ofList (cutUtf8 n (tname v).toList)
def err (c m : String) : Except X α := .error (.py c m)
def te (m : String) : Except X α := err "TypeError" m
/-- A method of a stand-in -/
def pop (f : String) (args : List V) (s : St) (dflt : T := .val .none) (names : List String := []) : Except X V × St :=
  let s := { s with log := s.log.push (arr [f, arr (args.map enc), arr (names.map (fun (x : String) => (x : Json)))]) }
  let (t, s) := match s.tape with | [] => (dflt, s) | t :: r => (t, { s with tape := r })
  match t with | .val v => (.ok v, s) | .raise k n => (.error (.tape k n), s)
def map (f : α → β) (r : Except X α × St) : Except X β × St := match r with | (.ok a, s) => (.ok (f a), s) | (.error e, s) => (.error e, s)
def andThen (r : Except X α × St) (f : α → St → Except X β × St) : Except X β × St := match r with | (.ok a, s) => f a s | (.error e, s) => (.error e, s)
def asStr (d : String) : V → String | .s v => v | _ => d
def asInt : V → Int | .i v => v | _ => 7
def popStr (f d : String) (args : List V) (s : St) := map (asStr d) (pop f args s)
def intOf : V → Option Int | .b v => some v.toInt | .i v => some v | _ => none
def hexN (n w : Nat) : String := let d := String.ofList (Nat.toDigits 16 n); "".pushn '0' (w - d.length) ++ d
def esc (c : Char) : String := let n := c.toNat; if n < 256 then "\\x" ++ hexN n 2 else if n < 65536 then "\\u" ++ hexN n 4 else "\\U" ++ hexN n 8
def reprStr (t : String) : String :=
  let q := if t.toList.contains '\'' && !t.toList.contains '"' then '"' else '\''
  String.singleton q ++ String.join (t.toList.map fun c => if c = q then "\\" ++ String.singleton c else if c = '\\' then "\\\\" else if c = '\n' then "\\n" else if c = '\t' then "\\t" else if c = '\r' then "\\r" else if c.toNat < 32 || c.toNat = 127 then esc c else String.singleton c) ++ String.singleton q
def show_ (str : Bool) (v : V) (s : St) : Except X String × St := match v with
  | .none => (.ok "None", s) | .b v => (.ok (if v then "True" else "False"), s) | .i v => (.ok (toString v), s)
  | .s v => (.ok (if str then v else reprStr v), s) | .ssub v => (.ok (if str then v else reprStr v), s)
  | .x _ => if str then popStr "str" "S" [v] s else popStr "repr" "R" [v] s
  | .p _ _ => (.ok "P", s)
  | _ => (te "NO TEXT IN THE TEST", s)
def index (v : V) (s : St) : Except X Int × St := match v with
  | .x _ => map asInt (pop "index" [v] s)
  | v => match intOf v with | some i => (.ok i, s) | none => (te s!"'{cut 200 v}' object cannot be interpreted as an integer", s)
def base (n : Int) (b : Nat) : String := (if n < 0 then "-" else "") ++ (if b = 2 then "0b" else if b = 8 then "0o" else "0x") ++ String.ofList (Nat.toDigits b n.natAbs)
def truth (v : V) (s : St) : Except X Bool × St := match v with
  | .x _ => map (fun | .b v => v | .i v => v ≠ 0 | _ => false) (pop "bool" [v] s)
  | .none => (.ok false, s) | .b v => (.ok v, s) | .i v => (.ok (v ≠ 0), s) | .s v => (.ok (v ≠ ""), s) | _ => (.ok true, s)
def format (v : V) (spec : Option V) (s : St) : Except X V × St :=
  let sp := match spec with | some (.s t) => t | _ => ""
  match v with
  | .x _ => map .s (popStr "format" "F" [v, .s sp] s)
  | .i n => (.ok (.s (toString n)), s)
  | .b w => if sp = "" then map .s (show_ true v s) else (.ok (.s (toString w.toInt)), s)
  | .s _ => if sp = "" then (.ok v, s) else (err "ValueError" "Unknown format code 'd' for object of type 'str'", s)
  | _ => if sp = "" then map .s (show_ true v s) else (te s!"unsupported format string passed to {cut 200 v}.__format__", s)
def hashInt (n : Int) : Int := let h : Int := (n.natAbs % (2 ^ 61 - 1) : Nat); let h := if n < 0 then -h else h; if h = -1 then -2 else h
/-- Half to even -/
def roundEven (q : Rat) : Int := let f := q.floor; let r := q - f; if r < 1/2 then f else if 1/2 < r then f + 1 else if f % 2 = 0 then f else f + 1
def mro : String → List String | "bool" => ["bool", "int", "object"] | "object" => ["object"] | t => [t, "object"]
def members (l : List (String ⊕ Nat)) (f : V → St → Except X Bool × St) (s : St) : Except X Bool × St := match l with
  | [] => (.ok false, s)
  | c :: l => andThen (f (match c with | .inl c => .cls c | .inr n => .x n) s) fun r s => if r then (.ok true, s) else members l f s
def isInst (x c : V) (s : St) : Except X Bool × St := match c with
  | .cls c => (.ok ((mro (tname x)).contains c), s)
  | .x _ => andThen (pop "instancecheck" [c, x] s) truth
  | _ => (te "isinstance() arg 2 must be a type, a tuple of types, or a union", s)
def isSub (x c : V) (s : St) : Except X Bool × St := match c, x with
  | .x _, _ => andThen (pop "subclasscheck" [c, x] s) truth
  | .cls c, .cls x => (.ok ((mro x).contains c), s)
  | _, .cls _ => (te "issubclass() arg 2 must be a class, a tuple of classes, or a union", s)
  | _, _ => (te "issubclass() arg 1 must be a class", s)
def isAttr : X → Bool | .py c _ => c == "AttributeError" | .tape k _ => k == "attr" || k == "subattr"
def badName (n : V) : Except X α := te s!"attribute name must be string, not '{cut 200 n}'"
def getAttr (v n : V) (s : St) : Except X V × St := match n with
  | .s t => match v with
    | .x _ => if t = "__dict__" then match pop "dict" [v] s with
        | (.error e, s) => if isAttr e then pop "getattr" [v, n] s (.raise "attr" 0) else (.error e, s)
        | r => r
      else pop "getattr" [v, n] s (.raise "attr" 0)
    | .o => if t = "__dict__" then (.ok .od, s) else match s.attrs.lookup t with | some r => (.ok r, s) | none => (err "AttributeError" s!"'Obj' object has no attribute '{t}'", s)
    | _ => (err "AttributeError" s!"'{cut 100 v}' object has no attribute '{t}'", s)
  | _ => (badName n, s)
def noDict (v : V) (t : String) : Except X α := err "AttributeError" s!"'{cut 100 v}' object has no attribute '{t}' and no __dict__ for setting new attributes"
def write (t : String) (f : V) (s : St) : Except X Unit × St := map (fun _ => ()) (pop "write" [f, .s t] s)
def noWrite (f : V) : Except X α := err "AttributeError" s!"'{cut 100 f}' object has no attribute 'write'"
def sorted (l : List String) : List String := l.mergeSort fun a b => decide (a ≤ b)
def world : Env V X St where
  none := .none
  ofBool := .b
  ofInt := .i
  ofStr l := .s (String.ofList (l.map Char.ofNat))
  tname v _ := tname v
  chars | .s v => .str (v.toList.map Char.toNat) | .ssub v => .str (v.toList.map Char.toNat) | .y v => .bytes v | .a v => .bytearray v | _ => .other
  absolute v s := match v with
    | .x _ => pop "abs" [v] s
    | .f v => (.ok (.f (if v.sign then v.neg else v)), s)
    | v => match intOf v with | some i => (.ok (.i i.natAbs), s) | none => (te s!"bad operand type for abs(): '{cut 200 v}'", s)
  ascii v s := map (fun t => .s (String.join (t.toList.map fun c => if c.toNat < 128 then String.singleton c else esc c))) (show_ false v s)
  repr v s := map .s (show_ false v s)
  toBase v b s := map (fun n => .s (base n b.toNat)) (index v s)
  format := format
  divmod v w s := match v with
    | .x _ => pop "divmod" [v, w] s
    | _ => match intOf v, intOf w with
      | some a, some b => (if b = 0 then err "ZeroDivisionError" "division by zero" else .ok (.pair (Int.fdiv a b) (Int.fmod a b)), s)
      | _, _ => (te s!"unsupported operand type(s) for divmod(): '{cut 100 v}' and '{cut 100 w}'", s)
  power v w m s := match v with
    | .x _ => pop "pow" (if m = .none then [v, w] else [v, w, m]) s
    | _ => match intOf v, intOf w, m with
      | some a, some b, .none => (.ok (.i (a ^ b.toNat)), s)
      | some a, some b, m => match intOf m with
        | some m => (if m = 0 then err "ValueError" "pow() 3rd argument cannot be 0" else .ok (.i (Int.fmod (a ^ b.toNat) m)), s)
        | none => (te s!"unsupported operand type(s) for ** or pow(): '{cut 100 v}', '{cut 100 w}', '{cut 100 m}'", s)
      | _, _, .none => (te s!"unsupported operand type(s) for ** or pow(): '{cut 100 v}' and '{cut 100 w}'", s)
      | _, _, m => (te s!"unsupported operand type(s) for ** or pow(): '{cut 100 v}', '{cut 100 w}', '{cut 100 m}'", s)
  hash v s := match v with
    | .x _ => map (fun v => let n := asInt v; if -2 ^ 63 ≤ n && n < 2 ^ 63 then (if n = -1 then -2 else n) else hashInt n) (pop "hash" [v] s)
    | v => match intOf v with | some i => (.ok (hashInt i), s) | none => (te s!"unhashable type: '{cut 200 v}'", s)
  size v s := match v with
    | .x _ => andThen (pop "len" [v] s) fun v s => let n := asInt v; (if n < 0 then err "ValueError" "__len__() should return >= 0" else if 2 ^ 63 ≤ n then err "OverflowError" "cannot fit 'int' into an index-sized integer" else .ok n, s)
    | .s v => (.ok v.length, s) | .y v => (.ok v.length, s) | .a v => (.ok v.length, s)
    | v => (te s!"object of type '{cut 200 v}' has no len()", s)
  isInstance x c s := match c with | .tup l => members l (isInst x) s | c => isInst x c s
  isSubclass x c s := match c with | .tup l => members l (isSub x) s | c => isSub x c s
  callable | .x _ => true | .fn _ => true | .cls _ => true | _ => false
  address | .x n => 10 ^ 30 + n | _ => 0
  setAttr v n w s := match n with
    | .s t => match v with
      | .x _ => map (fun _ => ()) (pop "setattr" [v, n, w] s)
      | .o => (.ok (), { s with attrs := if (s.attrs.lookup t).isSome then s.attrs.map fun p => if p.1 = t then (t, w) else p else s.attrs ++ [(t, w)] })
      | _ => (noDict v t, s)
    | _ => (badName n, s)
  delAttr v n s := match n with
    | .s t => match v with
      | .x _ => map (fun _ => ()) (pop "delattr" [v, n] s)
      | .o => if (s.attrs.lookup t).isSome then (.ok (), { s with attrs := s.attrs.filter fun p => p.1 ≠ t }) else (err "AttributeError" s!"'Obj' object has no attribute '{t}'", s)
      | _ => (noDict v t, s)
    | _ => (badName n, s)
  getAttr := getAttr
  optAttr v n s := match getAttr v n s with | (.ok v, s) => (.ok (some v), s) | (.error e, s) => if isAttr e then (.ok none, s) else (.error e, s)
  dictName := .s "__dict__"
  audit e v s := map (fun _ => ()) (pop ("audit " ++ e) [v] s)
  index := index
  special v _ l s := match v, l with
    | .x _, _ => map some (pop "round" (v :: l) s)
    | .i _, [] => (.ok (some v), s)
    | .i _, w :: _ => map (fun _ => some v) (index w s)
    | .f f, _ => (if f.isNaN then err "ValueError" "cannot convert float NaN to integer" else if f.isInf then err "OverflowError" "cannot convert float infinity to integer" else .ok (some (.i (roundEven f.toRat))), s)
    | _, _ => (.ok none, s)
  dir v s := match v with
    | none => (.ok (.strs (sorted s.names)), s)
    | some v => map (fun t => .strs (sorted [t, "m"])) (popStr "dir" "q" [v] s)
  frame _ := true
  globals s := (.ok .G, s)
  locals s := (.ok .L, s)
  mainGlobals s := (te "NO FRAME IN THE TEST", s)
  sys n s := (match if n = "stdout" then s.stdout else if n = "stdin" then s.stdin else if n = "stderr" then s.stderr else s.hook with | some v => .ok v | none => err "RuntimeError" ("lost sys." ++ n), s)
  call f l kw s := match f with
    | .x _ => pop "call" (f :: l ++ kw.map (·.2)) s (names := kw.map (·.1))
    | .fn _ => (.ok (.i (l.length + kw.length)), s)
    | _ => (te s!"'{cut 200 f}' object is not callable", s)
  writeStr t f s := match f with | .x _ => write t f s | _ => (noWrite f, s)
  writeObj v f s := match f with | .x _ => andThen (show_ true v s) fun t s => write t f s | _ => (noWrite f, s)
  flush f s := map (fun _ => ()) (pop "flush" [f] s)

def utf8Of (t : String) : List Nat := t.toUTF8.toList.map (·.toNat)
def longText : V → Except X Int
  | .i n => if -2 ^ 63 ≤ n ∧ n < 2 ^ 63 then .ok n else err "OverflowError" "Python int too large to convert to C long"
  | _ => te "NO INT"
def outOfRange (codec : String) (lim : Nat) (t : List Char) : Except X α :=
  let i := (t.takeWhile fun c => c.toNat < lim).length
  let run := ((t.drop i).takeWhile fun c => lim ≤ c.toNat).length
  let c := (t[i]!)
  err "UnicodeEncodeError" (if run = 1 then s!"'{codec}' codec can't encode character '{esc c}' in position {i}: ordinal not in range({lim})" else s!"'{codec}' codec can't encode characters in position {i}-{i + run - 1}: ordinal not in range({lim})")
/-- The prompt in utf-8, latin-1 or ascii, strict or with `?` -/
def encodeAs (t e r : String) : Except X (List Nat) :=
  let narrow (codec : String) (lim : Nat) : Except X (List Nat) :=
    if t.toList.all fun c => c.toNat < lim then .ok (t.toList.map Char.toNat) else if r = "replace" then .ok (t.toList.map fun c => if c.toNat < lim then c.toNat else 63) else if r = "strict" then outOfRange codec lim t.toList else err "LookupError" s!"unknown error handler name '{r}'"
  if e = "utf-8" then .ok (utf8Of t) else if e = "latin-1" then narrow "latin-1" 256 else if e = "ascii" then narrow "ascii" 128 else err "LookupError" s!"unknown encoding: {e}"
def decodeAs (l : List Nat) (e r : String) : Except X V :=
  if l.isEmpty then .ok (.s "")
  else if e = "latin-1" then .ok (.s (String.ofList (l.map Char.ofNat)))
  else if e = "ascii" then
    match l.findIdx? (128 ≤ ·) with
    | none => .ok (.s (String.ofList (l.map Char.ofNat)))
    | some i => if r = "replace" then .ok (.s (String.ofList (l.map fun c => if c < 128 then Char.ofNat c else '\uFFFD'))) else if r = "strict" then err "UnicodeDecodeError" s!"'ascii' codec can't decode byte 0x{hexN l[i]! 2} in position {i}: ordinal not in range(128)" else err "LookupError" s!"unknown error handler name '{r}'"
  else if e = "utf-8" then match String.fromUTF8? ⟨(l.map UInt8.ofNat).toArray⟩ with | some t => .ok (.s t) | none => te "NO UTF-8 IN THE TEST"
  else err "LookupError" s!"unknown encoding: {e}"
def inWorld : InEnv V X St where
  toEnv := world
  fileno f s := pop "fileno" [f] s
  asLong v s := match v with
    | .x _ => andThen (index v s) fun n s => (longText (.i n), s)
    | v => andThen (index v s) fun n s => (longText (.i n), s)
  cIn := 0
  cOut := 1
  isatty n _ := n = 0 || n = 1 || n = 2
  encodingName := .s "encoding"
  errorsName := .s "errors"
  utf8 v s := (match v with | .s t => .ok (String.ofList (t.toList.takeWhile (· ≠ '\x00'))) | .ssub t => .ok t | _ => te "NO STR", s)
  str v s := map .s (show_ true v s)
  encode v e r s := (match v with | .s t => encodeAs t e r | _ => te "NO STR", s)
  decode l e r s := (decodeAs l e r, s)
  readline p s := (.ok (some s.line), { s with err := s.err ++ p })
  signals s := (.ok (), s)
  getLine f _ s := andThen (pop "readline" [f] s) fun v s => (match v with
    | .s "" => err "EOFError" "EOF when reading a line"
    | .y [] => err "EOFError" "EOF when reading a line"
    | .s t => .ok (.s (if t.toList.getLast? = some '\n' then String.ofList t.toList.dropLast else t))
    | .y l => .ok (.y (if l.getLast? = some 10 then l.dropLast else l))
    | v => te s!"Stand.readline() must return a str, not {tname v}", s)

def list (f : Json → D α) (j : Json) : D (List α) := do (← j.getArr?).toList.mapM f
def valJ (j : Json) : D V := do
  match (← j.getArr?).toList with
  | [] => .error "val"
  | t :: l => match (← t.getStr?), l with
    | "n", [] => return .none
    | "o", [] => return .o
    | "b", [v] => return .b (← v.getBool?)
    | "i", [v] => match (← v.getStr?).toInt? with | some i => return .i i | none => .error "int"
    | "f", [v] => match (← v.getStr?).toNat? with | some n => return .f (F64.ofBits n) | none => .error "bits"
    | "s", [v] => return .s (← v.getStr?)
    | "S", [v] => return .ssub (← v.getStr?)
    | "y", [v] => return .y (← list (·.getNat?) v)
    | "a", [v] => return .a (← list (·.getNat?) v)
    | "x", [v] => return .x (← v.getNat?)
    | "p", [v, n] => return .p (← v.getNat?) (← n.getStr?)
    | "k", [v] => return .cls (← v.getStr?)
    | "fn", [v] => return .fn (← v.getStr?)
    | "t", [v] => return .tup (← list (fun j => do match (← j.getArr?).toList with | [t, v] => if (← t.getStr?) = "k" then return .inl (← v.getStr?) else return .inr (← v.getNat?) | _ => .error "tuple") v)
    | s, _ => .error ("val " ++ s)
def tapeJ (j : Json) : D T := do match (← j.getArr?).toList with | [t, k, n] => if (← t.getStr?) = "raise" then return .raise (← k.getStr?) (← n.getNat?) else return .val (← valJ j) | _ => return .val (← valJ j)
def pairJ (j : Json) : D (List (String × V)) := list (fun p => do match (← p.getArr?).toList with | [k, v] => return (← k.getStr?, ← valJ v) | _ => .error "pair") j
def optJ (j : Json) : D (Option V) := if j.isNull then return none else return some (← valJ j)
def encX : Exc X → Json
  | .new c m => arr ["raise", c, m]
  | .out (.py c m) => arr ["raise", c, m]
  | .out (.tape k n) => arr ["raise", (if k = "attr" then "AttributeError" else if k = "subattr" then "SubAttr" else "Boom"), s!"#{n}"]
def handler : Handler := fun fn j => some do
  let args ← list valJ (← field j "args")
  let kw ← pairJ (← field j "kw")
  let sy ← list optJ (← field j "sys")
  let s : St := { tape := ← list tapeJ (← field j "tape"), attrs := ← pairJ (← field j "attrs"), names := ← list (·.getStr?) (← field j "names"), stdout := sy[0]!, hook := sy[1]! }
  if fn = "input" then
    let line ← match j.getObjVal? "line" with | .ok .null => pure [] | .ok l => list (·.getNat?) l | .error e => .error e
    let s := { s with stdin := sy[0]!, stdout := sy[1]!, stderr := sy[2]!, line := line }
    let (r, s) := match (input_ inWorld args.head?).run 100 s with | none => (("STEPS" : Json), s) | some (.ok v, s) => (enc v, s) | some (.error e, s) => (encX e, s)
    return Json.mkObj [("ok", arr [r, arr s.log.toList, nats s.err])]
  let ok (p : L X St V) : D Json :=
    let (r, s) := match p.run 100 s with | none => (("STEPS" : Json), s) | some (.ok v, s) => (enc v, s) | some (.error e, s) => (encX e, s)
    return Json.mkObj [("ok", arr [r, arr s.log.toList, arr (s.attrs.map fun p => arr [p.1, enc p.2])])]
  match fn, args with
  | "abs", [x] => ok (abs_ world x)
  | "ascii", [x] => ok (ascii_ world x)
  | "repr", [x] => ok (repr_ world x)
  | "bin", [x] => ok (bin_ world x)
  | "oct", [x] => ok (oct_ world x)
  | "hex", [x] => ok (hex_ world x)
  | "format", [x] => ok (format_ world x none)
  | "format", [x, y] => ok (format_ world x (some y))
  | "divmod", [x, y] => ok (divmod_ world x y)
  | "pow", [x, y] => ok (pow_ world x y (kw.lookup "mod"))
  | "pow", [x, y, z] => ok (pow_ world x y (some z))
  | "hash", [x] => ok (hash_ world x)
  | "len", [x] => ok (len_ world x)
  | "callable", [x] => ok (callable_ world x)
  | "isinstance", [x, y] => ok (isinstance_ world x y)
  | "issubclass", [x, y] => ok (issubclass_ world x y)
  | "setattr", [x, y, z] => ok (setattr_ world x y z)
  | "delattr", [x, y] => ok (delattr_ world x y)
  | "getattr", l => ok (getattr_ world l)
  | "hasattr", [x, y] => ok (hasattr_ world x y)
  | "id", [x] => ok (id_ world x)
  | "round", [x] => ok (round_ world x (kw.lookup "ndigits"))
  | "round", [x, y] => ok (round_ world x (some y))
  | "breakpoint", l => ok (breakpoint_ world l kw)
  | "dir", l => ok (dir_ world l)
  | "vars", l => ok (vars_ world l)
  | "globals", [] => ok (globals_ world)
  | "locals", [] => ok (locals_ world)
  | "chr", [x] => ok (chr_ world x)
  | "ord", [x] => ok (ord_ world x)
  | "print", l => ok (print_ world l (kw.lookup "sep") (kw.lookup "end") (kw.lookup "file") ((kw.lookup "flush").map fun v => v == .b true))
  | f, _ => .error ("fn " ++ f)
end PyLean.CoreLibs.Blt.EnvDiff
