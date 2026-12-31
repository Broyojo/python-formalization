import PyLean.CoreLibs.Gta.Model

/-! What each of these functions of Python/getargs.c gives, for each state and each outside (CPython 3.15.2) -/

namespace PyLean.CoreLibs.Gta

open PyLean.Binary64 (F64)

structure Fns where
  checkPositional : ∀ {O S : Type}, Option T → Int → Int → Int → St O S → Bool × St O S
  unpackStack : ∀ {O S : Type}, List O → Option T → Int → Int → List Nat → St O S → Bool × St O S
  unpackTuple : ∀ {O S : Type}, World O S → O → Option T → Int → Int → List Nat → St O S → Bool × St O S
  unpackArray : ∀ {O S : Type}, List O → Option T → Int → Int → List Nat → St O S → Bool × St O S
  noKeywords : ∀ {O S : Type}, World O S → T → Option O → St O S → Bool × St O S
  noPositional : ∀ {O S : Type}, World O S → T → Option O → St O S → Bool × St O S
  noKwnames : ∀ {O S : Type}, World O S → T → Option O → St O S → Bool × St O S
  validate : ∀ {O S : Type}, World O S → O → St O S → Bool × St O S
  badArgument : ∀ {O S : Type} [DecidableEq O], World O S → T → T → T → O → St O S → St O S
  converterr : ∀ {O S : Type} [DecidableEq O], World O S → Nat → T → O → St O S → B
  convertcharerr : Nat → T → T → Nat → B
  seterror : ∀ {O S : Type}, Nat → B → List Nat → Option T → Option T → St O S → St O S
  cleanupPtr : ∀ {O S : Type}, Nat → St O S → St O S
  cleanupBuffer : ∀ {O S : Type}, World O S → Nat → St O S → St O S
  addcleanup : Clean → List Clean → List Clean
  cleanreturn : ∀ {O S : Type}, World O S → Bool → List Clean → St O S → Bool × St O S
  getbuffer : ∀ {O S : Type}, World O S → O → Nat → St O S → Except T (Buf O) × St O S
  convertbuffer : ∀ {O S : Type}, World O S → O → Nat → St O S → Except T B × St O S
  simple : ∀ {O S : Type} [DecidableEq O], World O S → Nat → O → Step O S
  tuple : ∀ {O S : Type} [DecidableEq O], World O S → Nat → (O → Step O S) → O → Step O S
  item : ∀ {O S : Type} [DecidableEq O], World O S → Nat → Nat → O → Step O S
  impl : ∀ {O S : Type} [DecidableEq O], World O S → Nat → Option O → List O → T → List (VA O) → Bool → St O S → Ret × St O S
  vgetargs1 : ∀ {O S : Type} [DecidableEq O], World O S → Nat → Option O → T → List (VA O) → Bool → St O S → Ret × St O S
  parse : ∀ {O S : Type} [DecidableEq O], World O S → Option O → T → List (VA O) → St O S → Ret × St O S
  parseSizeT : ∀ {O S : Type} [DecidableEq O], World O S → Option O → T → List (VA O) → St O S → Ret × St O S
  parseTuple : ∀ {O S : Type} [DecidableEq O], World O S → O → T → List (VA O) → St O S → Ret × St O S
  parseTupleSizeT : ∀ {O S : Type} [DecidableEq O], World O S → O → T → List (VA O) → St O S → Ret × St O S
  parseStack : ∀ {O S : Type} [DecidableEq O], World O S → List O → T → List (VA O) → St O S → Ret × St O S
  parseArray : ∀ {O S : Type} [DecidableEq O], World O S → List O → T → List (VA O) → St O S → Ret × St O S
  vaParse : ∀ {O S : Type} [DecidableEq O], World O S → O → T → List (VA O) → St O S → Ret × St O S
  vaParseSizeT : ∀ {O S : Type} [DecidableEq O], World O S → O → T → List (VA O) → St O S → Ret × St O S
def fns : Fns where
  checkPositional := checkPositional_
  unpackStack := unpackStack_
  unpackTuple := unpackTuple_
  unpackArray := unpackArray_
  noKeywords := noKeywords_
  noPositional := noPositional_
  noKwnames := noKwnames_
  validate := validateKeywords_
  badArgument := fun W => badArgument_ W
  converterr := fun W => converterr_ W
  convertcharerr := convertcharerr_
  seterror := seterror_
  cleanupPtr := cleanupPtr_
  cleanupBuffer := cleanupBuffer_
  addcleanup := addcleanup_
  cleanreturn := cleanreturn_
  getbuffer := getbuffer_
  convertbuffer := convertbuffer_
  simple := fun W => simple_ W
  tuple := fun W => tuple_ W
  item := fun W => item_ W
  impl := fun W => impl_ W
  vgetargs1 := fun W => vgetargs1_ W
  parse := fun W => parse_ W
  parseSizeT := fun W => parseSizeT_ W
  parseTuple := fun W => parseTuple_ W
  parseTupleSizeT := fun W => parseTupleSizeT_ W
  parseStack := fun W => parseStack_ W
  parseArray := fun W => parseArray_ W
  vaParse := fun W => vaParse_ W
  vaParseSizeT := fun W => vaParseSizeT_ W

/-! ### Counts -/

/-- `n argument`, `n arguments`: the plural for each number but 1 -/
def many (what : String) (n : Int) : T := int n ++ ' ' :: cs what ++ (if n = 1 then [] else ['s'])
/-- The text for a wrong count, where `bound` is the limit that is not kept and `least` says which it is -/
def countText (name : Option T) (exact least : Bool) (bound n : Int) : T :=
  let how := if exact then [] else if least then cs "at least " else cs "at most "
  match name with
  | some f => cutUtf8 200 f ++ cs " expected " ++ how ++ many "argument" bound ++ cs ", got " ++ int n
  | none => cs "unpacked tuple should have " ++ how ++ many "element" bound ++ cs ", but has " ++ int n
section
variable {O S : Type}
def CountAt (name : Option T) (n min max : Int) (s : St O S) (y : Bool × St O S) : Prop :=
  (n < min → y = (false, s.format "TypeError" (countText name (decide (min = max)) true min n))) ∧
  (min ≤ n → (n = 0 ∨ n ≤ max) → y = (true, s)) ∧
  (min ≤ n → n ≠ 0 → max < n → y = (false, s.format "TypeError" (countText name (decide (min = max)) false max n)))
/-- The targets get the objects in order, one each; the targets behind them keep what they have. -/
def UnpackAt (args : List O) (name : Option T) (min max : Int) (o : List Nat) (s : St O S) (y : Bool × St O S) : Prop :=
  (min ≤ args.length → args.length ≤ max → y = (true, { s with mem := ((o.zip args).map fun p => (p.1, .obj p.2)).reverse ++ s.mem })) ∧
  ((args.length : Int) < min → y = (false, s.format "TypeError" (countText name (decide (min = max)) true min args.length))) ∧
  (min ≤ args.length → args.length ≠ 0 → max < args.length → y = (false, s.format "TypeError" (countText name (decide (min = max)) false max args.length)))
/-- NULL and an object without items are good; one of another type is the fault of the caller. -/
def EmptyAt (x : Option O) (exact : O → Bool) (len : O → Nat) (line : String) (file text : T) (s : St O S) (y : Bool × St O S) : Prop :=
  (x = none → y = (true, s)) ∧ ∀ v, x = some v →
    (exact v = false → y = (false, s.format "SystemError" (file ++ cs line ++ cs ": bad argument to internal function"))) ∧
    (exact v = true → len v = 0 → y = (true, s)) ∧ (exact v = true → len v ≠ 0 → y = (false, s.format "TypeError" text))

/-! ### Messages -/

/-- What the messages call an object: None, or the name of its class -/
def called [DecidableEq O] (W : World O S) (arg : O) (s : St O S) : T := if arg = W.none then cs "None" else W.tpName arg s
/-- `must be E, not N`, each cut at 50 bytes, and all at n - 1 -/
def mustBe (n : Nat) (E N : T) : B := (b8 "must be " ++ (utf8 E).take 50 ++ b8 ", not " ++ (utf8 N).take 50).take (n - 1)
/-- `, item N` for each level -/
def places (l : List Nat) : B := l.flatMap fun k => b8 ", item " ++ utf8 (nat (k - 1))
/-- The places are told up to the first 0, at most 32 of them, and none after 220 bytes. -/
def IsPlaces (head : B) (levels used : List Nat) : Prop :=
  used <+: levels ∧ used.length ≤ 32 ∧ (∀ k ∈ used, k ≠ 0) ∧ (∀ l r, used = l ++ r → r ≠ [] → ((head ++ places l).take 511).length < 220) ∧
  (used.length = 32 ∨ levels.drop used.length = [] ∨ (levels.drop used.length).head? = some 0 ∨ 220 ≤ ((head ++ places used).take 511).length)
/-- The text of an error: the message of the format, or the name, the place and what is wrong, cut at 511 bytes -/
def ErrText (iarg : Nat) (msg : B) (levels : List Nat) (fname message : Option T) (t : B) : Prop :=
  (∀ m, message = some m → t = utf8 m) ∧ (message = none → ∃ head used,
    head = (match fname with | some f => (utf8 f).take 200 ++ b8 "() " | none => []) ++ b8 "argument" ++ (if iarg = 0 then [] else 32 :: utf8 (nat iarg)) ∧
    (iarg = 0 → used = []) ∧ (iarg ≠ 0 → IsPlaces head levels used) ∧ t = (head ++ places used ++ 32 :: msg.take 256).take 511)

/-! ### Units -/

/-- A call of the outside: E when it raises, with the exception set, K when it answers -/
def Call {α : Type} (r : Except (Exc O) α × St O S) (E : St O S → Prop) (K : α → St O S → Prop) : Prop :=
  (∀ e s, r = (.error e, s) → E { s with cur := some e }) ∧ ∀ a s, r = (.ok a, s) → K a s
/-- A call that gives a C number: -1 with an exception that is set counts as a failure, wherever the exception comes from. -/
def Num (r : Except (Exc O) Int × St O S) (E : St O S → Prop) (K : Int → St O S → Prop) : Prop :=
  Call r E fun v s => (v = -1 ∧ s.cur ≠ none → E s) ∧ (¬(v = -1 ∧ s.cur ≠ none) → K v s)
section
variable [DecidableEq O] (W : World O S) (n : Nat) (arg : O) (va : List (VA O)) (fr : List Clean)
/-- The unit fails, with this message for seterror(); nothing for an exception that is set already. -/
def Fails (t : B) (y : Got O × St O S) (s : St O S) : Prop := y = (.bad ⟨t, []⟩ fr, s)
def Wrong (E : String) (y : Got O × St O S) (s : St O S) : Prop := Fails fr (mustBe n (cs E) (called W arg s)) y s
/-- The unit is done: g is left of the format, and j arguments behind it are used. -/
def Done (g : T) (j : Nat) (fr : List Clean) (y : Got O × St O S) (s : St O S) : Prop := y = (.ok ⟨g, va.drop j, fr⟩, s)
/-- The address that is argument j behind the format -/
def at_ (j : Nat) : Nat := ((va.drop j).headD (.adr 0)).toAdr
def Plain (g : T) (l : List Char) : Prop := ∀ c g', g = c :: g' → c ∉ l
/-- The buffer of an object without PyBUF_WRITABLE goes to *p. -/
def BufAt (g : T) (y : Got O × St O S) (s : St O S) : Prop := Call (W.getBuffer arg false (at_ va 0) s) (Wrong W n arg fr "bytes-like object" y) fun b s => Done va g 1 (fr ++ [.buf (at_ va 0)]) y (s.put (at_ va 0) (.buf b))
/-- The bytes of an object, which must be one whose buffer nobody has to release; *p is NULL at first. -/
def BytesAt (p : Nat) (E : String → St O S → Prop) (K : B → St O S → Prop) (s : St O S) : Prop :=
  let s := s.put p .null
  (W.releases arg s = true → E "read-only bytes-like object" s) ∧ (W.releases arg s = false → Call (W.getBuffer arg false 0 s) (E "bytes-like object") fun v s =>
    let free (s : St O S) := if v.obj = none then s else W.release v s
    (∀ b, v.data = some b → K b (free (s.put p (.str arg b)))) ∧ (v.data = none → K [] (free (s.put p .null))))
/-- b, h and i: the C type, its least and greatest number, and what the messages call it -/
def ranges : List (Char × String × Int × Int × String) := [('b', "unsigned char", 0, 255, "unsigned byte integer"), ('h', "short", -32768, 32767, "signed short integer"), ('i', "int", -2147483648, 2147483647, "signed integer")]
/-- The low bytes of an int, without a check but for the warning -/
def BitsAt (ty : String) (size : Nat) (g : T) (y : Got O × St O S) (s : St O S) : Prop := Call (W.asNative arg size s) (Fails fr [] y) fun v s =>
  let s := s.put (at_ va 0) (.num ty v.1)
  (v.2 ≤ size → Done va g 1 fr y s) ∧ (size < v.2 → Call (W.warn "DeprecationWarning" (cs "integer value out of range") 1 s) (Fails fr [] y) (fun _ => Done va g 1 fr y))
def FloatAt (cell : F64 → Cell O) (g : T) (y : Got O × St O S) (s : St O S) : Prop := Call (W.asDouble arg s) (Fails fr [] y) fun x s =>
  (x = F64.ofBits 0xbff0000000000000 ∧ s.cur ≠ none → Fails fr [] y s) ∧ (¬(x = F64.ofBits 0xbff0000000000000 ∧ s.cur ≠ none) → Done va g 1 fr y (s.put (at_ va 0) (cell x)))
/-- es, es#, et, et#: the bytes b go to new memory, or to that of the caller. -/
def PutAt (hash : Bool) (g : T) (b : B) (y : Got O × St O S) (s : St O S) : Prop :=
  let p := at_ va 1
  let q := at_ va 2
  let mem (K : St O S → Prop) := (W.alloc (b.length + 1) s = false → Fails fr [] y (s.format "MemoryError" [])) ∧ (W.alloc (b.length + 1) s = true → K (s.put p (.fresh b)))
  (hash = false → (0 ∈ b → Wrong W n arg fr "encoded string without null bytes" y s) ∧ (0 ∉ b → mem (Done va g 2 (fr ++ [.ptr p]) y))) ∧
  (hash = true → (q = 0 → Fails fr ((b8 "(buffer_len is NULL)").take (n - 1)) y s) ∧ (q ≠ 0 →
    (s.get p = .null → mem fun s => Done va g 3 (fr ++ [.ptr p]) y (s.put q (.num "Py_ssize_t" b.length))) ∧
    (s.get p ≠ .null → ∀ size : Int, size = (match s.get q with | .num _ v => v | _ => 0) →
      (size ≤ b.length → Fails fr [] y (s.format "ValueError" (cs "encoded string too long (" ++ int b.length ++ cs ", maximum length " ++ int (size - 1) ++ cs ")"))) ∧
      (b.length < size → Done va g 3 fr y ((s.put p (.room b)).put q (.num "Py_ssize_t" b.length))))))
/-- The encoding that argument 0 names; NULL stands for UTF-8. -/
def encName : List (VA O) → T | .enc t :: _ => t | _ => cs "utf-8"
/-- t: whether bytes and bytearrays pass as they are -/
def EncAt (t hash : Bool) (g : T) (y : Got O × St O S) (s : St O S) : Prop :=
  (at_ va 1 = 0 → Fails fr ((b8 "(buffer is NULL)").take (n - 1)) y s) ∧ (at_ va 1 ≠ 0 →
    let raw := t = true ∧ (W.isBytes arg s = true ∨ W.isBytearray arg s = true)
    (raw → PutAt W n arg va fr hash g (W.bytesOf arg s) y s) ∧
    (¬raw → W.isStr arg s = true → Call (W.encode arg (encName va) s) (Fails fr ((b8 "(encoding failed)").take (n - 1)) y) fun o s => PutAt W n arg va fr hash g (W.bytesOf o s) y s) ∧
    (¬raw → W.isStr arg s = false → Wrong W n arg fr (if t = true then "str, bytes or bytearray" else "str") y s))
def OneAt (l : List Nat) (ty E what : String) (g : T) (y : Got O × St O S) (s : St O S) : Prop :=
  (∀ b, l = [b] → Done va g 1 fr y (s.put (at_ va 0) (.num ty b))) ∧
  (l.length ≠ 1 → Fails fr ((b8 "must be " ++ b8 E ++ b8 ", not " ++ b8 what ++ b8 " of length " ++ utf8 (nat l.length)).take (n - 1)) y s)
def IsAt (ok : Bool) (E : String) (g : T) (y : Got O × St O S) (s : St O S) : Prop := (ok = true → Done va g 1 fr y (s.put (at_ va 0) (.obj arg))) ∧ (ok = false → Wrong W n arg fr E y s)
def Units : List Char := ['b', 'B', 'h', 'H', 'i', 'I', 'n', 'l', 'k', 'L', 'K', 'f', 'd', 'D', 'c', 'C', 'p', 'y', 's', 'z', 'e', 'S', 'Y', 'U', 'O', 'w']
/-- Each unit of a format; y is what the function gives for a format, and g is what stands behind the unit. -/
structure UnitLaw (s : St O S) (y : T → Got O × St O S) : Prop where
  small : ∀ c ty lo hi what g, (c, ty, lo, hi, what) ∈ ranges → Num (W.asLong arg s) (Fails fr [] (y (c :: g))) fun v s =>
    (v < lo → Fails fr [] (y (c :: g)) (s.setString "OverflowError" (b8 what ++ b8 " is less than minimum"))) ∧ (hi < v → Fails fr [] (y (c :: g)) (s.setString "OverflowError" (b8 what ++ b8 " is greater than maximum"))) ∧
    (lo ≤ v → v ≤ hi → Done va g 1 fr (y (c :: g)) (s.put (at_ va 0) (.num ty v)))
  long : ∀ g, Num (W.asLong arg s) (Fails fr [] (y ('l' :: g))) fun v s => Done va g 1 fr (y ('l' :: g)) (s.put (at_ va 0) (.num "long" v))
  longlong : ∀ g, Num (W.asLongLong arg s) (Fails fr [] (y ('L' :: g))) fun v s => Done va g 1 fr (y ('L' :: g)) (s.put (at_ va 0) (.num "long long" v))
  ssize : ∀ g, Call (W.index arg s) (Fails fr [] (y ('n' :: g))) fun i s => Num (W.asSsize i s) (Fails fr [] (y ('n' :: g))) fun v s => Done va g 1 fr (y ('n' :: g)) (s.put (at_ va 0) (.num "Py_ssize_t" v))
  bits : ∀ c ty size g, (c, ty, size) ∈ [('B', "unsigned char", 1), ('H', "unsigned short", 2), ('I', "unsigned int", 4)] → BitsAt W arg va fr ty size g (y (c :: g)) s
  bitsLong : ∀ c ty g, (c, ty) ∈ [('k', "unsigned long"), ('K', "unsigned long long")] → (W.isIndex arg s = false → Wrong W n arg fr "int" (y (c :: g)) s) ∧ (W.isIndex arg s = true → BitsAt W arg va fr ty 8 g (y (c :: g)) s)
  float : ∀ g, FloatAt W arg va fr (fun x => .flt (TextLibs.castDoubleToFloat x.bits)) g (y ('f' :: g)) s
  double : ∀ g, FloatAt W arg va fr .dbl g (y ('d' :: g)) s
  complex : ∀ g, Call (W.asComplex arg s) (Fails fr [] (y ('D' :: g))) fun x s => (s.cur ≠ none → Fails fr [] (y ('D' :: g)) s) ∧ (s.cur = none → Done va g 1 fr (y ('D' :: g)) (s.put (at_ va 0) (.cpl x.1 x.2)))
  truth : ∀ g, Call (W.isTrue arg s) (Fails fr [] (y ('p' :: g))) fun v s => Done va g 1 fr (y ('p' :: g)) (s.put (at_ va 0) (.num "int" (if v = true then 1 else 0)))
  char : ∀ g, let E := "a byte string of length 1"
    (W.isBytes arg s = true → OneAt n va fr (W.bytesOf arg s) "char" E "a bytes object" g (y ('c' :: g)) s) ∧ (W.isBytes arg s = false → W.isBytearray arg s = true → OneAt n va fr (W.bytesOf arg s) "char" E "a bytearray object" g (y ('c' :: g)) s) ∧
    (W.isBytes arg s = false → W.isBytearray arg s = false → Wrong W n arg fr E (y ('c' :: g)) s)
  uchar : ∀ g, (W.isStr arg s = true → OneAt n va fr (W.chars arg s) "int" "a unicode character" "a string" g (y ('C' :: g)) s) ∧ (W.isStr arg s = false → Wrong W n arg fr "a unicode character" (y ('C' :: g)) s)
  bytesStar : ∀ g, BufAt W n arg va fr g (y ('y' :: '*' :: g)) s
  bytesHash : ∀ g, let y := y ('y' :: '#' :: g); BytesAt W arg (at_ va 0) (fun E => Wrong W n arg fr E y) (fun b s => Done va g 2 fr y (s.put (at_ va 1) (.num "Py_ssize_t" b.length))) s
  bytes : ∀ g, Plain g ['*', '#'] → let y := y ('y' :: g)
    BytesAt W arg (at_ va 0) (fun E => Wrong W n arg fr E y) (fun b s => (0 ∈ b → Fails fr [] y (s.setString "ValueError" (b8 "embedded null byte"))) ∧ (0 ∉ b → Done va g 1 fr y s)) s
  /-- z takes None and gives NULL. -/
  textStar : ∀ c g, c = 's' ∨ c = 'z' → let y := y (c :: '*' :: g)
    let fin (b : Buf O) (s : St O S) := Done va g 1 (fr ++ [.buf (at_ va 0)]) y (s.put (at_ va 0) (.buf b))
    (c = 'z' → arg = W.none → fin ⟨none, none, true⟩ s) ∧ (¬(c = 'z' ∧ arg = W.none) →
      (W.isStr arg s = true → Call (W.asUtf8 arg s) (Fails fr ((b8 "(unicode conversion error)").take (n - 1)) y) fun b s => fin ⟨some arg, some b, true⟩ s) ∧ (W.isStr arg s = false → BufAt W n arg va fr g y s))
  textHash : ∀ c g, c = 's' ∨ c = 'z' → let y := y (c :: '#' :: g)
    let fin (b : B) (s : St O S) := Done va g 2 fr y (s.put (at_ va 1) (.num "Py_ssize_t" b.length))
    (c = 'z' → arg = W.none → fin [] (s.put (at_ va 0) .null)) ∧ (¬(c = 'z' ∧ arg = W.none) →
      (W.isStr arg s = true → Call (W.asUtf8 arg s) (Fails fr ((b8 "(unicode conversion error)").take (n - 1)) y) fun b s => fin b (s.put (at_ va 0) (.str arg b))) ∧ (W.isStr arg s = false → BytesAt W arg (at_ va 0) (fun E => Wrong W n arg fr E y) fin s))
  text : ∀ c g, c = 's' ∨ c = 'z' → Plain g ['*', '#'] → let y := y (c :: g)
    (c = 'z' → arg = W.none → Done va g 1 fr y (s.put (at_ va 0) .null)) ∧ (¬(c = 'z' ∧ arg = W.none) →
      (W.isStr arg s = true → Call (W.asUtf8 arg s) (Fails fr ((b8 "(unicode conversion error)").take (n - 1)) y) fun b s =>
        (0 ∈ b → Fails fr [] y (s.setString "ValueError" (b8 "embedded null character"))) ∧ (0 ∉ b → Done va g 1 fr y (s.put (at_ va 0) (.str arg b)))) ∧
      (W.isStr arg s = false → Wrong W n arg fr (if c = 'z' then "str or None" else "str") y s))
  enc : ∀ c g, c = 's' ∨ c = 't' → Plain g ['#'] → EncAt W n arg va fr (decide (c = 't')) false g (y ('e' :: c :: g)) s
  encHash : ∀ c g, c = 's' ∨ c = 't' → EncAt W n arg va fr (decide (c = 't')) true g (y ('e' :: c :: '#' :: g)) s
  encElse : ∀ g, Plain g ['s', 't'] → Fails fr ((b8 "(unknown parser marker combination)").take (n - 1)) (y ('e' :: g)) s
  isBytes : ∀ g, IsAt W n arg va fr (W.isBytes arg s) "bytes" g (y ('S' :: g)) s
  isBytearray : ∀ g, IsAt W n arg va fr (W.isBytearray arg s) "bytearray" g (y ('Y' :: g)) s
  isStr : ∀ g, IsAt W n arg va fr (W.isStr arg s) "str" g (y ('U' :: g)) s
  object : ∀ g, Plain g ['!', '&'] → Done va g 1 fr (y ('O' :: g)) (s.put (at_ va 0) (.obj arg))
  ofClass : ∀ g c va', va = .typ c :: va' → (W.isInstance arg c s = true → Done va g 2 fr (y ('O' :: '!' :: g)) (s.put (at_ va 1) (.obj arg))) ∧
    (W.isInstance arg c s = false → Fails fr (if (W.className c s).head? = some '(' then ((utf8 (W.className c s)).take 100).take (n - 1) else mustBe n (W.className c s) (called W arg s)) (y ('O' :: '!' :: g)) s)
  /-- The converter gives 0 for a failure; Py_CLEANUP_SUPPORTED, 0x20000, for an object that it must be asked to clean up after a later failure. -/
  convert : ∀ g f va', va = .conv f :: va' → ∀ r s', W.convert f (some arg) (at_ va 1) s = (r, s') → let y := y ('O' :: '&' :: g)
    (r = 0 → Fails fr ((b8 "(unspecified)").take (n - 1)) y s') ∧ (r = 0x20000 → Done va g 2 (fr ++ [.conv f (at_ va 1)]) y s') ∧ (r ≠ 0 → r ≠ 0x20000 → Done va g 2 fr y s')
  writable : ∀ g, let y := y ('w' :: '*' :: g)
    (∀ e s', W.getBuffer arg true (at_ va 0) s = (.error e, s') → Wrong W n arg fr "read-write bytes-like object" y { s' with cur := none }) ∧ ∀ b s', W.getBuffer arg true (at_ va 0) s = (.ok b, s') → Done va g 1 (fr ++ [.buf (at_ va 0)]) y (s'.put (at_ va 0) (.buf b))
  writableElse : ∀ g, Plain g ['*'] → Fails fr ((b8 "(invalid use of 'w' format character)").take (n - 1)) (y ('w' :: g)) s
  other : ∀ f, Plain f Units → Fails fr ((b8 "(impossible<bad format char>)").take (n - 1)) (y f) s
end

/-! ### Tuples in the format -/

/-- How many items stand in f before the ')' of this level, a ':', a ';' or the end, and whether one of them, at any depth, gives something that belongs to its object -/
def inside : T → Nat → Nat × Bool
  | [], _ => (0, false)
  | '(' :: f, l => let r := inside f (l + 1); (if l = 0 then r.1 + 1 else r.1, r.2)
  | ')' :: _, 0 => (0, false)
  | ')' :: f, l + 1 => inside f l
  | ':' :: _, _ => (0, false)
  | ';' :: _, _ => (0, false)
  | 'e' :: 's' :: f, l => let r := inside f l; (if l = 0 then r.1 + 1 else r.1, r.2)
  | 'e' :: 't' :: f, l => let r := inside f l; (if l = 0 then r.1 + 1 else r.1, r.2)
  | c :: f, l => let r := inside f l
    (if l = 0 ∧ alpha c = true then r.1 + 1 else r.1, r.2 || decide (c ∈ ['y', 's', 'z'] ∧ f.head? ≠ some '*') || decide (c ∈ ['S', 'Y', 'U']) || decide (c = 'O' ∧ f.head? ≠ some '&'))
/-- One item after the other from number i on: E for the first that fails, K when all are converted; before each item g changes the place. -/
def Each (item : O → Step O S) (g : Cur O → Cur O) (E : Nat → Msg → List Clean → St O S → Prop) (K : Cur O → St O S → Prop) : Nat → List O → Cur O → St O S → Prop
  | _, [], k, s => K k s
  | i, a :: l, k, s => (∀ m fr s', item a (g k) s = (.bad m fr, s') → E i m fr s') ∧ ∀ k' s', item a (g k) s = (.ok k', s') → Each item g E K (i + 1) l k' s'
section
variable [DecidableEq O] (W : World O S) (n : Nat)
/-- arg against the tuple in the format whose items begin at k.f: a tuple with as many items; or, when nothing is borrowed from an item, another sequence, but no str, bytes or bytearray -/
def TupleAt (item : O → Step O S) (arg : O) (k : Cur O) (s : St O S) (y : Got O × St O S) : Prop :=
  let m := (inside k.f 0).1
  let len (o : O) (s : St O S) := (W.items o s).length
  let go (o : O) (s : St O S) := (len o s ≠ m → Fails k.fr ((b8 "must be tuple of length " ++ utf8 (nat m) ++ b8 ", not " ++ utf8 (nat (len o s))).take (n - 1)) y s) ∧
    (len o s = m → Each item id (fun i t fr s => y = (.bad ⟨t.text, i :: t.levels⟩ fr, s)) (fun k s => y = (.ok k, s)) 1 (W.items o s) k s)
  let no := W.isSeq arg s = false ∨ W.isStr arg s = true ∨ W.isBytes arg s = true ∨ W.isBytearray arg s = true
  (W.isTuple arg s = true → go arg s) ∧ (W.isTuple arg s = false →
    (no → Fails k.fr ((b8 "must be " ++ utf8 (nat m) ++ b8 "-item tuple, not " ++ (utf8 (called W arg s)).take 50).take (n - 1)) y s) ∧
    (¬no →
      let sized (what : String) (s : St O S) := let bad (l : Int) := Fails k.fr ((b8 "must be " ++ b8 what ++ b8 " of length " ++ utf8 (nat m) ++ b8 ", not " ++ utf8 (int l)).take (n - 1)) y
        Call (W.size arg s) (bad (-1)) fun l s => (l ≠ m → bad l s) ∧ (l = m → Call (W.toTuple arg s) (Fails k.fr [] y) go)
      ((inside k.f 0).2 = false → sized "sequence" s) ∧
      ((inside k.f 0).2 = true → Call (W.warn "DeprecationWarning" (cs "argument must be " ++ nat m ++ cs "-item tuple, not " ++ W.fullName arg s) 0 s) (Fails k.fr [] y) fun _ => sized "tuple")))
end

/-! ### The whole format -/

/-- What a format asks for: the least and the greatest number of arguments, the name behind ':', the message behind ';' -/
structure Wants where
  before : Option Nat := none
  all : Nat := 0
  name : Option T := none
  message : Option T := none
/-- f from its begin on, within l tuples; `before` counts the items before the last '|' that is in no tuple. -/
def wants : T → Nat → Except String Wants
  | [], 0 => .ok {}
  | ':' :: f, 0 => .ok { name := some f }
  | ';' :: f, 0 => .ok { message := some f }
  | [], _ + 1 | ':' :: _, _ + 1 | ';' :: _, _ + 1 => .error "missing ')' in getargs format"
  | ')' :: _, 0 => .error "excess ')' in getargs format"
  | ')' :: f, l + 1 => wants f l
  | '(' :: f, l => if l < 29 then (wants f (l + 1)).map fun w => if l = 0 then { w with before := w.before.map (· + 1), all := w.all + 1 } else w else .error "too many tuple nesting levels in argument format string"
  | '|' :: f, l => (wants f l).map fun w => if l = 0 ∧ w.before = none then { w with before := some 0 } else w
  | c :: f, l => (wants f l).map fun w => if l = 0 ∧ alpha c = true ∧ c ≠ 'e' then { w with before := w.before.map (· + 1), all := w.all + 1 } else w
/-- `f()`, with the name cut at N bytes, or `function` without a name -/
def funcName (N : Nat) : Option T → T | some f => cutUtf8 N f ++ cs "()" | none => cs "function"
section
variable [DecidableEq O]
def bar (k : Cur O) : Cur O := match k with | ⟨'|' :: f, va, fr⟩ => ⟨f, va, fr⟩ | k => k
/-- A failure that is told: the message of the unit becomes an exception unless one is set, and then everything is cleaned up. -/
def Told (F : Fns) (W : World O S) (w : Wants) (iarg : Nat) (text : B) (levels : List Nat) (fr : List Clean) (s : St O S) (y : Ret × St O S) : Prop :=
  y = (.no, (F.cleanreturn W false fr (F.seterror iarg text levels w.name w.message s)).2)
/-- PyArg_Parse(): one object for a format of one unit; NULL and a format without units -/
def OldAt (F : Fns) (W : World O S) (n : Nat) (args : Option O) (format : T) (va : List (VA O)) (w : Wants) (s : St O S) (y : Ret × St O S) : Prop :=
  let no (t : String) := y = (.no, s.format "TypeError" (funcName 200 w.name ++ cs t))
  (w.all = 0 → (args = none → y = (.yes, s)) ∧ (args ≠ none → no " takes no arguments")) ∧
  (w.all = 1 → w.before.getD 1 = 1 → (args = none → no " takes at least one argument") ∧ ∀ a, args = some a →
    (∀ k s', F.item W n format.length a ⟨format, va, []⟩ s = (.ok k, s') → y = (.yes, s')) ∧
    ∀ m fr s', F.item W n format.length a ⟨format, va, []⟩ s = (.bad m fr, s') → Told F W w (m.levels.headD 0) m.text m.levels.tail fr s' y) ∧
  (w.all ≠ 0 → ¬(w.all = 1 ∧ w.before.getD 1 = 1) → y = (.no, s.setString "SystemError" (b8 "old style getargs format uses new features")))
/-- The arguments in args against a format: their number, each in turn, and what is left of the format -/
def NewAt (F : Fns) (W : World O S) (n : Nat) (args : List O) (format : T) (va : List (VA O)) (w : Wants) (s : St O S) (y : Ret × St O S) : Prop :=
  let least := w.before.getD w.all
  let count (how : String) (bound : Nat) := (∀ m, w.message = some m → y = (.no, s.setString "TypeError" (utf8 m))) ∧ (w.message = none →
    y = (.no, s.format "TypeError" (funcName 150 w.name ++ cs " takes " ++ cs (if least = w.all then "exactly" else how) ++ ' ' :: many "argument" bound ++ cs " (" ++ nat args.length ++ cs " given)")))
  (args.length < least → count "at least" least) ∧ (least ≤ args.length → w.all < args.length → count "at most" w.all) ∧
  (least ≤ args.length → args.length ≤ w.all → Each (F.item W n format.length) bar (fun i m fr s => Told F W w i m.text m.levels fr s y)
    (fun k s => let good := k.f.head? = none ∨ ∃ c, k.f.head? = some c ∧ (alpha c = true ∨ c ∈ ['\x00', '(', '|', ':', ';'])
      (good → y = (.yes, s)) ∧ (¬good → y = (.no, (F.cleanreturn W false k.fr (s.format "SystemError" (cs "bad format string: " ++ cutUtf8 200 format))).2))) 1 args ⟨format, va, []⟩ s)
def ImplAt (F : Fns) (W : World O S) (n : Nat) (compatArgs : Option O) (args : List O) (format : T) (va : List (VA O)) (compat : Bool) (s : St O S) (y : Ret × St O S) : Prop :=
  (∀ t, wants format 0 = .error t → y = (.fatal t, s)) ∧ ∀ w, wants format 0 = .ok w →
    (8 < w.all → W.alloc (w.all * 16) s = false → y = (.no, s.format "MemoryError" [])) ∧
    (w.all ≤ 8 ∨ W.alloc (w.all * 16) s = true → (compat = true → OldAt F W n compatArgs format va w s y) ∧ (compat = false → NewAt F W n args format va w s y))
end

/-- PyArg_ParseTuple(): args must be a tuple. -/
def TupleOf [DecidableEq O] (F : Fns) (W : World O S) (args : O) (format : T) (va : List (VA O)) (s : St O S) (y : Ret × St O S) : Prop :=
  (W.isTuple args s = false → y = (.no, s.setString "SystemError" (b8 "new style getargs format but argument is not a tuple"))) ∧
  (W.isTuple args s = true → ImplAt F W 256 (some args) (W.items args s) format va false s y)

end
structure Law (F : Fns) : Prop where
  checkPositional : ∀ {O S : Type} name nargs min max (s : St O S), CountAt name nargs min max s (F.checkPositional name nargs min max s)
  /-- o has a target for each of the max arguments. -/
  unpackStack : ∀ {O S : Type} args name min (max : Int) (o : List Nat) (s : St O S), max ≤ o.length → UnpackAt args name min max o s (F.unpackStack args name min max o s)
  unpackArray : ∀ {O S : Type} args name min (max : Int) (o : List Nat) (s : St O S), max ≤ o.length → UnpackAt args name min max o s (F.unpackArray args name min max o s)
  unpackTuple : ∀ {O S : Type} (W : World O S) args name min (max : Int) (o : List Nat) s, max ≤ o.length →
    (W.isTuple args s = false → F.unpackTuple W args name min max o s = (false, s.setString "SystemError" (b8 "PyArg_UnpackTuple() argument list is not a tuple"))) ∧
    (W.isTuple args s = true → UnpackAt (W.items args s) name min max o s (F.unpackTuple W args name min max o s))
  noKeywords : ∀ {O S : Type} (W : World O S) f x s, EmptyAt x (W.dictExact · s) (fun x => (W.keys x s).length) ":2949" W.file (cutUtf8 200 f ++ cs "() takes no keyword arguments") s (F.noKeywords W f x s)
  noPositional : ∀ {O S : Type} (W : World O S) f x s, EmptyAt x (W.tupleExact · s) (fun x => (W.items x s).length) ":2967" W.file (cutUtf8 200 f ++ cs "() takes no positional arguments") s (F.noPositional W f x s)
  noKwnames : ∀ {O S : Type} (W : World O S) f x s, EmptyAt x (fun _ => true) (fun x => (W.items x s).length) "" W.file (f ++ cs "() takes no keyword arguments") s (F.noKwnames W f x s)
  validate : ∀ {O S : Type} (W : World O S) x s, let y := F.validate W x s
    (W.isDict x s = false → y = (false, s.format "SystemError" (W.file ++ cs ":1642: bad argument to internal function"))) ∧ (W.isDict x s = true → (∀ k ∈ W.keys x s, W.isStr k s = true) → y = (true, s)) ∧
    (W.isDict x s = true → (∃ k ∈ W.keys x s, W.isStr k s = false) → y = (false, s.setString "TypeError" (b8 "keywords must be strings")))
  badArgument : ∀ {O S : Type} [DecidableEq O] (W : World O S) f d e x s, F.badArgument W f d e x s =
    s.format "TypeError" (cutUtf8 200 f ++ cs "() " ++ cutUtf8 200 d ++ cs " must be " ++ cutUtf8 50 e ++ cs ", not " ++ cutUtf8 50 (called W x s))
  converterr : ∀ {O S : Type} [DecidableEq O] (W : World O S) n e x s, (∀ r, e = '(' :: r → F.converterr W n e x s = ((utf8 e).take 100).take (n - 1)) ∧ ((∀ r, e ≠ '(' :: r) → F.converterr W n e x s = mustBe n e (called W x s))
  convertcharerr : ∀ n e w l, F.convertcharerr n e w l = (b8 "must be " ++ (utf8 e).take 50 ++ b8 ", not " ++ (utf8 w).take 50 ++ b8 " of length " ++ utf8 (nat l)).take (n - 1)
  seterror : ∀ {O S : Type} i msg levels fname message (s : St O S), (s.cur ≠ none → F.seterror i msg levels fname message s = s) ∧
    (s.cur = none → ∃ t, ErrText i msg levels fname message t ∧ ((∃ r, msg = 40 :: r) → F.seterror i msg levels fname message s = s.setString "SystemError" t) ∧ ((∀ r, msg ≠ 40 :: r) → F.seterror i msg levels fname message s = s.setString "TypeError" t))
  cleanupPtr : ∀ {O S : Type} p (s : St O S), F.cleanupPtr p s = { s with mem := (p, .null) :: s.mem }
  cleanupBuffer : ∀ {O S : Type} (W : World O S) p s, (∀ b, p ≠ 0 → s.get p = .buf b → b.obj ≠ none → F.cleanupBuffer W p s = (W.release b s).put p .released) ∧
    ((p = 0 ∨ ∀ b, s.get p = .buf b → b.obj = none) → F.cleanupBuffer W p s = s)
  addcleanup : ∀ e fr, F.addcleanup e fr = fr ++ [e]
  /-- After a failure every entry is cleaned up once, in the order of the units; after a success none. -/
  cleanreturn : ∀ {O S : Type} (W : World O S) fr s, F.cleanreturn W true fr s = (true, s) ∧
    F.cleanreturn W false fr s = (false, fr.foldl (fun s e => match e with | .ptr p => F.cleanupPtr p s | .buf p => F.cleanupBuffer W p s | .conv f p => (W.convert f none p s).2) s)
  getbuffer : ∀ {O S : Type} (W : World O S) x p s, Call (W.getBuffer x false p s) (fun s' => F.getbuffer W x p s = (.error (cs "bytes-like object"), s')) fun b s' => F.getbuffer W x p s = (.ok b, s')
  convertbuffer : ∀ {O S : Type} (W : World O S) x p s, BytesAt W x p (fun E s' => F.convertbuffer W x p s = (.error (cs E), s')) (fun b s' => F.convertbuffer W x p s = (.ok b, s')) s
  simple : ∀ {O S : Type} [DecidableEq O] (W : World O S) n arg va fr s, UnitLaw W n arg va fr s fun f => F.simple W n arg ⟨f, va, fr⟩ s
  tuple : ∀ {O S : Type} [DecidableEq O] (W : World O S) n item arg k s, TupleAt W n item arg k s (F.tuple W n item arg k s)
  /-- A '(' begins a tuple, whose items are read in the same way, and behind which one character, the ')', is passed over. -/
  item : ∀ {O S : Type} [DecidableEq O] (W : World O S) n d arg f va fr s, ('('∉ f.head? → F.item W n d arg ⟨f, va, fr⟩ s = F.simple W n arg ⟨f, va, fr⟩ s) ∧
    ∀ g, f = '(' :: g → f.count '(' ≤ d → let r := F.tuple W n (F.item W n (d - 1)) arg ⟨g, va, fr⟩ s
      (∀ k s', r = (.ok k, s') → F.item W n d arg ⟨f, va, fr⟩ s = (.ok ⟨k.f.tail, k.va, k.fr⟩, s')) ∧ ∀ m fr' s', r = (.bad m fr', s') → F.item W n d arg ⟨f, va, fr⟩ s = (.bad m fr', s')
  impl : ∀ {O S : Type} [DecidableEq O] (W : World O S) n compatArgs args format va compat s, ImplAt F W n compatArgs args format va compat s (F.impl W n compatArgs args format va compat s)
  vgetargs1 : ∀ {O S : Type} [DecidableEq O] (W : World O S) n args format va s, F.vgetargs1 W n args format va true s = F.impl W n args [] format va true s ∧
    (args = none → F.vgetargs1 W n args format va false s = (.no, s)) ∧ ∀ a, args = some a →
      (W.isTuple a s = false → F.vgetargs1 W n args format va false s = (.no, s.setString "SystemError" (b8 "new style getargs format but argument is not a tuple"))) ∧
      (W.isTuple a s = true → F.vgetargs1 W n args format va false s = F.impl W n args (W.items a s) format va false s)
  parse : ∀ {O S : Type} [DecidableEq O] (W : World O S) args format va s, ImplAt F W 256 args [] format va true s (F.parse W args format va s)
  parseSizeT : ∀ {O S : Type} [DecidableEq O] (W : World O S) args format va s, ImplAt F W 256 args [] format va true s (F.parseSizeT W args format va s)
  parseTuple : ∀ {O S : Type} [DecidableEq O] (W : World O S) args format va s, TupleOf F W args format va s (F.parseTuple W args format va s)
  parseTupleSizeT : ∀ {O S : Type} [DecidableEq O] (W : World O S) args format va s, TupleOf F W args format va s (F.parseTupleSizeT W args format va s)
  vaParse : ∀ {O S : Type} [DecidableEq O] (W : World O S) args format va s, TupleOf F W args format va s (F.vaParse W args format va s)
  vaParseSizeT : ∀ {O S : Type} [DecidableEq O] (W : World O S) args format va s, TupleOf F W args format va s (F.vaParseSizeT W args format va s)
  parseStack : ∀ {O S : Type} [DecidableEq O] (W : World O S) args format va s, ImplAt F W 256 none args format va false s (F.parseStack W args format va s)
  parseArray : ∀ {O S : Type} [DecidableEq O] (W : World O S) args format va s, ImplAt F W 256 none args format va false s (F.parseArray W args format va s)
end PyLean.CoreLibs.Gta
