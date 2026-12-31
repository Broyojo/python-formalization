import PyLean.CoreLibs.Gta.Base

/-! Python/getargs.c, CPython 3.15.2, as it is written: the counts, the messages, and the parsing of a tuple or an array of arguments by a format -/

namespace PyLean.CoreLibs.Gta

open PyLean.Binary64 (F64)

variable {O S : Type}
section
variable (W : World O S)

/-! ### Counts -/

/-- _PyArg_CheckPositional() (:2835-2877) -/
def checkPositional_ (name : Option T) (nargs min max : Int) (s : St O S) : Bool × St O S :=
  if nargs < min then
    match name with
    | some name => (false, s.format "TypeError" (cutUtf8 200 name ++ cs " expected " ++ (if min = max then [] else cs "at least ") ++ int min ++ cs " argument" ++ (if min = 1 then [] else ['s']) ++ cs ", got " ++ int nargs))
    | none => (false, s.format "TypeError" (cs "unpacked tuple should have " ++ (if min = max then [] else cs "at least ") ++ int min ++ cs " element" ++ (if min = 1 then [] else ['s']) ++ cs ", but has " ++ int nargs))
  else if nargs = 0 then (true, s)
  else if nargs > max then
    match name with
    | some name => (false, s.format "TypeError" (cutUtf8 200 name ++ cs " expected " ++ (if min = max then [] else cs "at most ") ++ int max ++ cs " argument" ++ (if max = 1 then [] else ['s']) ++ cs ", got " ++ int nargs))
    | none => (false, s.format "TypeError" (cs "unpacked tuple should have " ++ (if min = max then [] else cs "at most ") ++ int max ++ cs " element" ++ (if max = 1 then [] else ['s']) ++ cs ", but has " ++ int nargs))
  else (true, s)
/-- The loop of unpack_stack() (:2890-2893) -/
def store_ : List O → List Nat → St O S → St O S
  | a :: args, o, s => store_ args o.tail (s.put (o.headD 0) (.obj a))
  | [], _, s => s
/-- unpack_stack() (:2879-2895); o is the list of the targets. -/
def unpackStack_ (args : List O) (name : Option T) (min max : Int) (o : List Nat) (s : St O S) : Bool × St O S :=
  match checkPositional_ name args.length min max s with
  | (false, s) => (false, s)
  | (true, s) => (true, store_ args o s)
/-- PyArg_UnpackTuple() (:2897-2917) and _PyArg_UnpackStack() (:2919-2930) -/
def unpackTuple_ (args : O) (name : Option T) (min max : Int) (o : List Nat) (s : St O S) : Bool × St O S :=
  if W.isTuple args s = false then (false, s.setString "SystemError" (b8 "PyArg_UnpackTuple() argument list is not a tuple"))
  else unpackStack_ (W.items args s) name min max o s
def unpackArray_ (args : List O) (name : Option T) (min max : Int) (o : List Nat) (s : St O S) : Bool × St O S := unpackStack_ args name min max o s
/-- PyErr_BadInternalCall() in this line -/
def badCall (line : Nat) (s : St O S) : St O S := s.format "SystemError" (W.file ++ ':' :: nat line ++ cs ": bad argument to internal function")
/-- _PyArg_NoKeywords() (:2942-2959), _PyArg_NoPositional() (:2961-2976), _PyArg_NoKwnames() (:2978-2993) -/
def noKeywords_ (funcname : T) (kwargs : Option O) (s : St O S) : Bool × St O S :=
  match kwargs with
  | none => (true, s)
  | some kwargs =>
    if W.dictExact kwargs s = false then (false, badCall W 2949 s)
    else if (W.keys kwargs s).length = 0 then (true, s)
    else (false, s.format "TypeError" (cutUtf8 200 funcname ++ cs "() takes no keyword arguments"))
def noPositional_ (funcname : T) (args : Option O) (s : St O S) : Bool × St O S :=
  match args with
  | none => (true, s)
  | some args =>
    if W.tupleExact args s = false then (false, badCall W 2967 s)
    else if (W.items args s).length = 0 then (true, s)
    else (false, s.format "TypeError" (cutUtf8 200 funcname ++ cs "() takes no positional arguments"))
def noKwnames_ (funcname : T) (kwnames : Option O) (s : St O S) : Bool × St O S :=
  match kwnames with
  | none => (true, s)
  | some kwnames =>
    if (W.items kwnames s).length = 0 then (true, s)
    else (false, s.format "TypeError" (funcname ++ cs "() takes no keyword arguments"))
/-- PyArg_ValidateKeywordArguments() (:1638-1651) -/
def validateKeywords_ (kwargs : O) (s : St O S) : Bool × St O S :=
  if W.isDict kwargs s = false then (false, badCall W 1642 s)
  else if (W.keys kwargs s).all (fun k => W.isStr k s) = false then (false, s.setString "TypeError" (b8 "keywords must be strings"))
  else (true, s)

/-! ### Messages -/

/-- `arg == Py_None ? "None" : Py_TYPE(arg)->tp_name` -/
def typeName [DecidableEq O] (arg : O) (s : St O S) : T := if arg = W.none then cs "None" else W.tpName arg s
/-- _PyArg_BadArgument() (:662-670) -/
def badArgument_ [DecidableEq O] (fname displayname expected : T) (arg : O) (s : St O S) : St O S :=
  s.format "TypeError" (cutUtf8 200 fname ++ cs "() " ++ cutUtf8 200 displayname ++ cs " must be " ++ cutUtf8 50 expected ++ cs ", not " ++ cutUtf8 50 (typeName W arg s))
/-- PyOS_snprintf() of a text into n bytes: what stands before the NUL -/
def snp (n : Nat) (b : B) : B := b.take (n - 1)
/-- converterr() (:672-687) and convertcharerr() (:689-698) with msgbuf of n bytes -/
def converterr_ [DecidableEq O] (n : Nat) (expected : T) (arg : O) (s : St O S) : B :=
  if expected.headD '\x00' = '(' then snp n ((utf8 expected).take 100)
  else snp n (b8 "must be " ++ (utf8 expected).take 50 ++ b8 ", not " ++ (utf8 (typeName W arg s)).take 50)
def convertcharerr_ (n : Nat) (expected what : T) (size : Nat) : B :=
  snp n (b8 "must be " ++ (utf8 expected).take 50 ++ b8 ", not " ++ (utf8 what).take 50 ++ b8 " of length " ++ utf8 (nat size))
/-- PyOS_snprintf() of one more text behind those in buf, which has 512 bytes -/
def more (buf b : B) : B := buf ++ snp (512 - buf.length) b
/-- The loop of seterror() (:459-464), whose int i is 32 - k -/
def levels_ : Nat → List Nat → B → B
  | k + 1, l :: levels, p => if 0 < l ∧ p.length < 220 then levels_ k levels (more p (b8 ", item " ++ utf8 (int (l - 1 : Int)))) else p
  | _, _, p => p
/-- seterror() (:438-479) -/
def seterror_ (iarg : Nat) (msg : B) (levels : List Nat) (fname message : Option T) (s : St O S) : St O S :=
  if s.cur.isSome = true then s else
  let message := match message with
    | some m => utf8 m
    | none =>
      let p := match fname with | some fname => snp 512 ((utf8 fname).take 200 ++ b8 "() ") | none => []
      let p := if iarg ≠ 0 then levels_ 32 levels (more p (b8 "argument " ++ utf8 (nat iarg))) else more p (b8 "argument")
      more p (32 :: msg.take 256)
  if msg.headD 0 = 40 then s.setString "SystemError" message else s.setString "TypeError" message

/-! ### Cleaning up -/

/-- cleanup_ptr() (:202-209), cleanup_buffer() (:211-219); PyBuffer_Release() does nothing for a buffer without an object. -/
def cleanupPtr_ (ptr : Nat) (s : St O S) : St O S := s.put ptr .null
def cleanupBuffer_ (ptr : Nat) (s : St O S) : St O S :=
  if ptr = 0 then s else match s.get ptr with
  | .buf b => if b.obj.isNone = true then s else (W.release b s).put ptr .released
  | _ => s
/-- addcleanup() (:221-233): the entry comes behind the others. -/
def addcleanup_ (e : Clean) (fr : List Clean) : List Clean := fr ++ [e]
/-- cleanreturn() (:235-252) -/
def cleanAll_ : List Clean → St O S → St O S
  | [], s => s
  | .ptr p :: l, s => cleanAll_ l (cleanupPtr_ p s)
  | .buf p :: l, s => cleanAll_ l (cleanupBuffer_ W p s)
  | .conv f p :: l, s => cleanAll_ l (W.convert f none p s).2
def cleanreturn_ (retval : Bool) (fr : List Clean) (s : St O S) : Bool × St O S := if retval = false then (retval, cleanAll_ W fr s) else (retval, s)

/-! ### One unit of the format -/

/-- getbuffer() (:1405-1415) for the Py_buffer at p, 0 for a local one: the errmsg, or the buffer -/
def getbuffer_ (arg : O) (p : Nat) (s : St O S) : Except T (Buf O) × St O S := match W.getBuffer arg false p s with
  | (.error e, s) => (.error (cs "bytes-like object"), { s with cur := some e })
  | (.ok b, s) => (.ok b, s)
/-- convertbuffer() (:1383-1403): *p is NULL first; what it gets is the pointer of the released buffer. -/
def convertbuffer_ (arg : O) (p : Nat) (s : St O S) : Except T B × St O S :=
  let s := s.put p .null
  if W.releases arg s = true then (.error (cs "read-only bytes-like object"), s) else
  match getbuffer_ W arg 0 s with
  | (.error m, s) => (.error m, s)
  | (.ok view, s) =>
    let s := match view.data with | some b => s.put p (.str arg b) | none => s.put p .null
    (.ok (view.data.getD []), if view.obj.isNone = true then s else W.release view s)

section
variable [DecidableEq O] (n : Nat) (arg : O)
/-- `RETURN_ERR_OCCURRED`: msgbuf as it is; an exception is set, and seterror() does not look at it. -/
def errSet (k : Cur O) (s : St O S) : Got O × St O S := (.bad ⟨[], []⟩ k.fr, s)
def errMsg (m : B) (k : Cur O) (s : St O S) : Got O × St O S := (.bad ⟨m, []⟩ k.fr, s)
/-- `*p_format = format; return NULL;` -/
def done (k : Cur O) (s : St O S) : Got O × St O S := (.ok k, s)
/-- `x == -1 && PyErr_Occurred()` after a call that gives an int: bad, or the int -/
def intCall {α : Type} (r : Except (Exc O) Int × St O S) (bad : St O S → α) (go : Int → St O S → α) : α := match r with
  | (.error e, s) => bad { s with cur := some e }
  | (.ok v, s) => if v = -1 ∧ s.cur.isSome = true then bad s else go v s
/-- The units b, h and i, with their first and second check -/
def small_ (ty : String) (bad1 : Int → Bool) (t1 : String) (bad2 : Int → Bool) (t2 : String) (k : Cur O) (s : St O S) : Got O × St O S :=
  intCall (W.asLong arg s) (errSet k) fun v s =>
    if bad1 v = true then errSet k (s.setString "OverflowError" (b8 t1))
    else if bad2 v = true then errSet k (s.setString "OverflowError" (b8 t2))
    else done { k with va := k.va.tail } (s.put (adr k.va) (.num ty v))
/-- The units B, H, I, k and K for size bytes; what PyLong_AsNativeBytes() writes stays also when the warning is an error. -/
def bits_ (ty : String) (size : Nat) (k : Cur O) (s : St O S) : Got O × St O S := match W.asNative arg size s with
  | (.error e, s) => errSet k { s with cur := some e }
  | (.ok (v, bytes), s) =>
    let s := s.put (adr k.va) (.num ty v)
    if size < bytes then match W.warn "DeprecationWarning" (cs "integer value out of range") 1 s with
      | (.error e, s) => errSet k { s with cur := some e }
      | (.ok _, s) => done { k with va := k.va.tail } s
    else done { k with va := k.va.tail } s
/-- `x == -1.0 && PyErr_Occurred()` -/
def float_ (cell : F64 → Cell O) (k : Cur O) (s : St O S) : Got O × St O S := match W.asDouble arg s with
  | (.error e, s) => errSet k { s with cur := some e }
  | (.ok x, s) => if x.bits = 0xbff0000000000000 ∧ s.cur.isSome = true then errSet k s else done { k with va := k.va.tail } (s.put (adr k.va) (cell x))
def utf8_ (k : Cur O) (s : St O S) (go : B → St O S → Got O × St O S) : Got O × St O S := match W.asUtf8 arg s with
  | (.error e, s) => let s := { s with cur := some e }; errMsg (converterr_ W n (cs "(unicode conversion error)") arg s) k s
  | (.ok b, s) => go b s
/-- The buffer units y*, and s* and z* for what is no str -/
def star_ (k : Cur O) (s : St O S) : Got O × St O S := match getbuffer_ W arg (adr k.va) s with
  | (.error m, s) => errMsg (converterr_ W n m arg s) k s
  | (.ok b, s) => done { k with f := k.f.tail, va := k.va.tail, fr := addcleanup_ (.buf (adr k.va)) k.fr } (s.put (adr k.va) (.buf b))
/-- 'y' (:1011-1040) -/
def unitY (k : Cur O) (s : St O S) : Got O × St O S :=
  let p := adr k.va
  if k.f.headD '\x00' = '*' then star_ W n arg k s else
  match convertbuffer_ W arg p s with
  | (.error m, s) => errMsg (converterr_ W n m arg s) k s
  | (.ok b, s) =>
    if k.f.headD '\x00' = '#' then done { k with f := k.f.tail, va := k.va.tail.tail } (s.put (adr k.va.tail) (.num "Py_ssize_t" b.length))
    else if 0 ∈ b then errSet k (s.setString "ValueError" (b8 "embedded null byte"))
    else done { k with va := k.va.tail } s
/-- 's' and 'z' (:1042-1121) -/
def unitS (z : Bool) (k : Cur O) (s : St O S) : Got O × St O S :=
  let p := adr k.va
  if k.f.headD '\x00' = '*' then
    let fin (b : Buf O) (s : St O S) := done { k with f := k.f.tail, va := k.va.tail, fr := addcleanup_ (.buf p) k.fr } (s.put p (.buf b))
    if z = true ∧ arg = W.none then fin ⟨none, none, true⟩ s
    else if W.isStr arg s = true then utf8_ W n arg k s fun b s => fin ⟨some arg, some b, true⟩ s
    else star_ W n arg k s
  else if k.f.headD '\x00' = '#' then
    let q := adr k.va.tail
    let fin (len : Nat) (s : St O S) := done { k with f := k.f.tail, va := k.va.tail.tail } (s.put q (.num "Py_ssize_t" len))
    if z = true ∧ arg = W.none then fin 0 (s.put p .null)
    else if W.isStr arg s = true then utf8_ W n arg k s fun b s => fin b.length (s.put p (.str arg b))
    else match convertbuffer_ W arg p s with
      | (.error m, s) => errMsg (converterr_ W n m arg s) k s
      | (.ok b, s) => fin b.length s
  else
    if z = true ∧ arg = W.none then done { k with va := k.va.tail } (s.put p .null)
    else if W.isStr arg s = true then utf8_ W n arg k s fun b s =>
      if 0 ∈ b then errSet k (s.setString "ValueError" (b8 "embedded null character"))
      else done { k with va := k.va.tail } (s.put p (.str arg b))
    else errMsg (converterr_ W n (if z = true then cs "str or None" else cs "str") arg s) k s
/-- The size in *psize -/
def Cell.toInt : Cell O → Int | .num _ v => v | _ => 0
/-- The encoding, or "utf-8" for NULL -/
def encoding_ : List (VA O) → T | .enc t :: _ => t | _ => cs "utf-8"
/-- 'e' (:1123-1281) -/
def unitE (k : Cur O) (s : St O S) : Got O × St O S :=
  let encoding := encoding_ k.va
  let bad (m : T) (s : St O S) := errMsg (converterr_ W n m arg s) k s
  let m := k.f.headD '\x00'
  if m ≠ 's' ∧ m ≠ 't' then bad (cs "(unknown parser marker combination)") s else
  let recode := decide (m = 's')
  let buffer := adr k.va.tail
  let f := k.f.tail
  if buffer = 0 then bad (cs "(buffer is NULL)") s else
  let write (b : B) (s : St O S) : Got O × St O S :=
    if f.headD '\x00' = '#' then
      let psize := adr k.va.tail.tail
      let fin (s : St O S) (fr : List Clean) := done ⟨f.tail, k.va.tail.tail.tail, fr⟩ (s.put psize (.num "Py_ssize_t" b.length))
      if psize = 0 then bad (cs "(buffer_len is NULL)") s
      else if s.get buffer = .null then
        if W.alloc (b.length + 1) s = false then errSet k (s.format "MemoryError" [])
        else fin (s.put buffer (.fresh b)) (addcleanup_ (.ptr buffer) k.fr)
      else
        let size := (s.get psize).toInt
        if (b.length : Int) + 1 > size then errSet k (s.format "ValueError" (cs "encoded string too long (" ++ int b.length ++ cs ", maximum length " ++ int (size - 1) ++ cs ")"))
        else fin (s.put buffer (.room b)) k.fr
    else if 0 ∈ b then bad (cs "encoded string without null bytes") s
    else if W.alloc (b.length + 1) s = false then errSet k (s.format "MemoryError" [])
    else done ⟨f, k.va.tail.tail, addcleanup_ (.ptr buffer) k.fr⟩ (s.put buffer (.fresh b))
  if recode = false ∧ (W.isBytes arg s = true ∨ W.isBytearray arg s = true) then write (W.bytesOf arg s) s
  else if W.isStr arg s = true then match W.encode arg encoding s with
    | (.error e, s) => bad (cs "(encoding failed)") { s with cur := some e }
    | (.ok o, s) => write (W.bytesOf o s) s
  else bad (if recode = true then cs "str" else cs "str, bytes or bytearray") s
/-- S, Y and U -/
def typed_ (ok : Bool) (expected : String) (k : Cur O) (s : St O S) : Got O × St O S :=
  if ok = true then done { k with va := k.va.tail } (s.put (adr k.va) (.obj arg)) else errMsg (converterr_ W n (cs expected) arg s) k s
/-- 'O' (:1311-1343); Py_CLEANUP_SUPPORTED is 0x20000. -/
def unitO (k : Cur O) (s : St O S) : Got O × St O S :=
  if k.f.headD '\x00' = '!' then match k.va.headD (.adr 0) with
    | .typ type =>
      if W.isInstance arg type s = true then done { k with f := k.f.tail, va := k.va.tail.tail } (s.put (adr k.va.tail) (.obj arg))
      else errMsg (converterr_ W n (W.className type s) arg s) k s
    | _ => errMsg [] k s
  else if k.f.headD '\x00' = '&' then
    let f := (k.va.headD (.adr 0)).toFn
    let addr := adr k.va.tail
    match W.convert f (some arg) addr s with
    | (res, s) =>
      if res = 0 then errMsg (converterr_ W n (cs "(unspecified)") arg s) k s
      else done ⟨k.f.tail, k.va.tail.tail, if res = 0x20000 then addcleanup_ (.conv f addr) k.fr else k.fr⟩ s
  else done { k with va := k.va.tail } (s.put (adr k.va) (.obj arg))
/-- 'w' (:1346-1370) -/
def unitW (k : Cur O) (s : St O S) : Got O × St O S :=
  if k.f.headD '\x00' ≠ '*' then errMsg (converterr_ W n (cs "(invalid use of 'w' format character)") arg s) k s else
  match W.getBuffer arg true (adr k.va) s with
  | (.error _, s) => let s := s.clear; errMsg (converterr_ W n (cs "read-write bytes-like object") arg s) k s
  | (.ok b, s) => done { k with f := k.f.tail, va := k.va.tail, fr := addcleanup_ (.buf (adr k.va)) k.fr } (s.put (adr k.va) (.buf b))
/-- 'c' (:953-974) and 'C' (:976-994) -/
def unitC (k : Cur O) (s : St O S) : Got O × St O S :=
  let one (what : String) : Got O × St O S := match W.bytesOf arg s with
    | [b] => done { k with va := k.va.tail } (s.put (adr k.va) (.num "char" b))
    | l => errMsg (convertcharerr_ n (cs "a byte string of length 1") (cs what) l.length) k s
  if W.isBytes arg s = true then one "a bytes object"
  else if W.isBytearray arg s = true then one "a bytearray object"
  else errMsg (converterr_ W n (cs "a byte string of length 1") arg s) k s
def unitU (k : Cur O) (s : St O S) : Got O × St O S :=
  if W.isStr arg s = false then errMsg (converterr_ W n (cs "a unicode character") arg s) k s else
  match W.chars arg s with
  | [c] => done { k with va := k.va.tail } (s.put (adr k.va) (.num "int" c))
  | l => errMsg (convertcharerr_ n (cs "a unicode character") (cs "a string") l.length) k s
/-- convertsimple() (:700-1381). k.f is the format behind the unit when a unit of its own is called. -/
def simple_ (k : Cur O) (s : St O S) : Got O × St O S :=
  let c := k.f.headD '\x00'
  let k1 := { k with f := k.f.tail }
  match c with
  | 'b' => small_ W arg "unsigned char" (· < 0) "unsigned byte integer is less than minimum" (· > 255) "unsigned byte integer is greater than maximum" k1 s
  | 'B' => bits_ W arg "unsigned char" 1 k1 s
  | 'h' => small_ W arg "short" (· < -32768) "signed short integer is less than minimum" (· > 32767) "signed short integer is greater than maximum" k1 s
  | 'H' => bits_ W arg "unsigned short" 2 k1 s
  | 'i' => small_ W arg "int" (· > 2147483647) "signed integer is greater than maximum" (· < -2147483648) "signed integer is less than minimum" k1 s
  | 'I' => bits_ W arg "unsigned int" 4 k1 s
  | 'n' => match W.index arg s with
    | (.error e, s) => errSet k1 { s with cur := some e }
    | (.ok i, s) => intCall (W.asSsize i s) (errSet k1) fun v s => done { k1 with va := k1.va.tail } (s.put (adr k1.va) (.num "Py_ssize_t" v))
  | 'l' => intCall (W.asLong arg s) (errSet k1) fun v s => done { k1 with va := k1.va.tail } (s.put (adr k1.va) (.num "long" v))
  | 'k' => if W.isIndex arg s = false then errMsg (converterr_ W n (cs "int") arg s) k1 s else bits_ W arg "unsigned long" 8 k1 s
  | 'L' => intCall (W.asLongLong arg s) (errSet k1) fun v s => done { k1 with va := k1.va.tail } (s.put (adr k1.va) (.num "long long" v))
  | 'K' => if W.isIndex arg s = false then errMsg (converterr_ W n (cs "int") arg s) k1 s else bits_ W arg "unsigned long long" 8 k1 s
  | 'f' => float_ W arg (fun x => .flt (TextLibs.castDoubleToFloat x.bits)) k1 s
  | 'd' => float_ W arg .dbl k1 s
  | 'D' => match W.asComplex arg s with
    | (.error e, s) => errSet k1 { s with cur := some e }
    | (.ok x, s) => if s.cur.isSome = true then errSet k1 s else done { k1 with va := k1.va.tail } (s.put (adr k1.va) (.cpl x.1 x.2))
  | 'c' => unitC W n arg k1 s
  | 'C' => unitU W n arg k1 s
  | 'p' => match W.isTrue arg s with
    | (.error e, s) => errSet k1 { s with cur := some e }
    | (.ok v, s) => done { k1 with va := k1.va.tail } (s.put (adr k1.va) (.num "int" (if v = true then 1 else 0)))
  | 'y' => unitY W n arg k1 s
  | 's' => unitS W n arg false k1 s
  | 'z' => unitS W n arg true k1 s
  | 'e' => unitE W n arg k1 s
  | 'S' => typed_ W n arg (W.isBytes arg s) "bytes" k1 s
  | 'Y' => typed_ W n arg (W.isBytearray arg s) "bytearray" k1 s
  | 'U' => typed_ W n arg (W.isStr arg s) "str" k1 s
  | 'O' => unitO W n arg k1 s
  | 'w' => unitW W n arg k1 s
  | _ => errMsg (converterr_ W n (cs "(impossible<bad format char>)") arg s) k1 s
end

/-! ### Tuples in the format -/

/-- The first loop of converttuple() (:513-557), behind the '(': the number of the items, and whether it must be a tuple -/
def count_ : T → Nat → Nat → Bool → Nat × Bool
  | [], _, m, t => (m, t)
  | c :: f, level, m, t =>
    if c = '(' then count_ f (level + 1) (if level = 0 then m + 1 else m) t
    else if c = ')' then (if level = 0 then (m, t) else count_ f (level - 1) m t)
    else if c = ':' ∨ c = ';' then (m, t)
    else
      let m := if level = 0 ∧ alpha c = true then m + 1 else m
      if c = 'e' ∧ (f.headD '\x00' = 's' ∨ f.headD '\x00' = 't') then count_ f.tail level m t
      else count_ f level m (t || (c = 'y' ∨ c = 's' ∨ c = 'z') && f.headD '\x00' ≠ '*' || (c = 'S' ∨ c = 'Y' ∨ c = 'U') || c = 'O' && f.headD '\x00' ≠ '&')
termination_by f => f.length
decreasing_by all_goals simp <;> omega

section
variable [DecidableEq O] (n : Nat)
/-- The last loop of converttuple() (:607-619), from the item i on; item is convertitem(). -/
def items_ (item : O → Step O S) : Nat → List O → Step O S
  | _, [], k, s => (.ok k, s)
  | i, a :: l, k, s => match item a k s with
    | (.bad m fr, s) => (.bad { m with levels := (i + 1) :: m.levels } fr, s)
    | (.ok k, s) => items_ item (i + 1) l k s
/-- converttuple() (:481-626). The two failures without a message have an exception set, and seterror() does not look at msgbuf and levels then. -/
def tuple_ (item : O → Step O S) (arg : O) (k : Cur O) (s : St O S) : Got O × St O S :=
  let istuple := W.isTuple arg s
  let (m, mustbetuple) := count_ k.f 0 0 istuple
  let rest (arg : O) (s : St O S) : Got O × St O S :=
    let len := (W.items arg s).length
    if len ≠ m then errMsg (snp n (b8 "must be tuple of length " ++ utf8 (nat m) ++ b8 ", not " ++ utf8 (nat len))) k s
    else items_ item 0 (W.items arg s) k s
  if istuple = true then rest arg s
  else if W.isSeq arg s = false ∨ W.isStr arg s = true ∨ W.isBytes arg s = true ∨ W.isBytearray arg s = true then
    errMsg (snp n (b8 "must be " ++ utf8 (nat m) ++ b8 "-item tuple, not " ++ (utf8 (typeName W arg s)).take 50)) k s
  else
    let sized (s : St O S) : Got O × St O S :=
      let (len, s) := match W.size arg s with | (.ok v, s) => (v, s) | (.error e, s) => (-1, { s with cur := some e })
      if len ≠ m then errMsg (snp n (b8 "must be " ++ b8 (if mustbetuple = true then "tuple" else "sequence") ++ b8 " of length " ++ utf8 (nat m) ++ b8 ", not " ++ utf8 (int len))) k s
      else match W.toTuple arg s with
        | (.error e, s) => errSet k { s with cur := some e }
        | (.ok arg, s) => rest arg s
    if mustbetuple = true then match W.warn "DeprecationWarning" (cs "argument must be " ++ nat m ++ cs "-item tuple, not " ++ W.fullName arg s) 0 s with
      | (.error e, s) => errSet k { s with cur := some e }
      | (.ok _, s) => sized s
    else sized s
/-- convertitem() (:631-654); d is how deep the tuples in the format may still be, at least the number of the '(' that are left. -/
def item_ : Nat → O → Step O S
  | d, arg, k, s => if k.f.headD '\x00' = '(' then
      match d with
      | 0 => errMsg (b8 "TOO DEEP") k s
      | d + 1 => match tuple_ W n (item_ d) arg { k with f := k.f.tail } s with
        | (.ok k, s) => (.ok { k with f := k.f.tail }, s)
        | r => r
    else simple_ W n arg k s

/-! ### The whole format -/

/-- What the first loop of vgetargs1_impl() (:282-328) finds: the least and the greatest number of arguments, the name and the message, or the end of the process -/
def scan_ : T → (level mx : Nat) → (mn : Option Nat) → Except String (Nat × Nat × Option T × Option T)
  | [], level, mx, mn => close level mx mn none none
  | c :: f, level, mx, mn =>
    if c = '(' then
      if 30 ≤ level + 1 then .error "too many tuple nesting levels in argument format string"
      else scan_ f (level + 1) (if level = 0 then mx + 1 else mx) mn
    else if c = ')' then (if level = 0 then .error "excess ')' in getargs format" else scan_ f (level - 1) mx mn)
    else if c = ':' then close level mx mn (some f) none
    else if c = ';' then close level mx mn none (some f)
    else if c = '|' then scan_ f level mx (if level = 0 then some mx else mn)
    else scan_ f level (if level = 0 ∧ alpha c = true ∧ c ≠ 'e' then mx + 1 else mx) mn
where close (level mx : Nat) (mn : Option Nat) (fname message : Option T) : Except String (Nat × Nat × Option T × Option T) :=
  if level ≠ 0 then .error "missing ')' in getargs format" else .ok (mn.getD mx, mx, fname, message)
/-- `fname==NULL ? "function" : fname` as %.Ns with `fname==NULL ? "" : "()"` -/
def func_ (n : Nat) (fname : Option T) : T := match fname with | none => cs "function" | some f => cutUtf8 n f ++ cs "()"
/-- The loop over the arguments (:389-399), from the argument i on; the arguments that are converted, or what the function gives -/
def args_ (d : Nat) (fname message : Option T) : Nat → List O → Cur O → St O S → Except (Bool × St O S) (Cur O × St O S)
  | _, [], k, s => .ok (k, s)
  | i, a :: l, k, s =>
    let k := if k.f.headD '\x00' = '|' then { k with f := k.f.tail } else k
    match item_ W n d a k s with
    | (.bad m fr, s) => .error (cleanreturn_ W false fr (seterror_ (i + 1) m.text m.levels fname message s))
    | (.ok k, s) => args_ d fname message (i + 1) l k s
def toRet (r : Bool × St O S) : Ret × St O S := (if r.1 = true then .yes else .no, r.2)
/-- vgetargs1_impl() (:255-410) -/
def impl_ (compatArgs : Option O) (stack : List O) (format : T) (va : List (VA O)) (compat : Bool) (s : St O S) : Ret × St O S :=
  match scan_ format 0 0 none with
  | .error t => (.fatal t, s)
  | .ok (min, max, fname, message) =>
    if 8 < max ∧ W.alloc (max * 16) s = false then (.no, s.format "MemoryError" []) else
    let k : Cur O := ⟨format, va, []⟩
    if compat = true then
      if max = 0 then match compatArgs with
        | none => (.yes, s)
        | some _ => toRet (cleanreturn_ W false [] (s.format "TypeError" (func_ 200 fname ++ cs " takes no arguments")))
      else if min = 1 ∧ max = 1 then match compatArgs with
        | none => toRet (cleanreturn_ W false [] (s.format "TypeError" (func_ 200 fname ++ cs " takes at least one argument")))
        | some a => match item_ W n format.length a k s with
          | (.ok k, s) => toRet (cleanreturn_ W true k.fr s)
          | (.bad m fr, s) => toRet (cleanreturn_ W false fr (seterror_ (m.levels.headD 0) m.text m.levels.tail fname message s))
      else toRet (cleanreturn_ W false [] (s.setString "SystemError" (b8 "old style getargs format uses new features")))
    else
    let nargs := stack.length
    if nargs < min ∨ max < nargs then
      let s := match message with
        | none => s.format "TypeError" (func_ 150 fname ++ cs " takes " ++ cs (if min = max then "exactly" else if nargs < min then "at least" else "at most") ++ ' ' :: nat (if nargs < min then min else max) ++
            cs " argument" ++ (if (if nargs < min then min else max) = 1 then [] else ['s']) ++ cs " (" ++ nat nargs ++ cs " given)")
        | some m => s.setString "TypeError" (utf8 m)
      toRet (cleanreturn_ W false [] s)
    else match args_ W n format.length fname message 0 stack k s with
      | .error r => toRet r
      | .ok (k, s) =>
        let c := k.f.headD '\x00'
        if c ≠ '\x00' ∧ alpha c = false ∧ c ≠ '(' ∧ c ≠ '|' ∧ c ≠ ':' ∧ c ≠ ';' then
          toRet (cleanreturn_ W false k.fr (s.format "SystemError" (cs "bad format string: " ++ cutUtf8 200 format)))
        else toRet (cleanreturn_ W true k.fr s)
/-- vgetargs1() (:412-436); flags is FLAG_COMPAT or 0. Without FLAG_COMPAT the C code reads args without a look for NULL: that input is outside, and the laws say nothing about it. -/
def vgetargs1_ (args : Option O) (format : T) (va : List (VA O)) (compat : Bool) (s : St O S) : Ret × St O S :=
  if compat = false then match args with
    | none => (.no, s)
    | some a =>
      if W.isTuple a s = false then (.no, s.setString "SystemError" (b8 "new style getargs format but argument is not a tuple"))
      else impl_ W n args (W.items a s) format va compat s
  else impl_ W n args [] format va compat s
end

/-! ### The entry points (:77-197); msgbuf has 256 bytes -/
section
variable [DecidableEq O]
def parse_ (args : Option O) (format : T) (va : List (VA O)) (s : St O S) : Ret × St O S := vgetargs1_ W 256 args format va true s
def parseSizeT_ (args : Option O) (format : T) (va : List (VA O)) (s : St O S) : Ret × St O S := vgetargs1_ W 256 args format va true s
def parseTuple_ (args : O) (format : T) (va : List (VA O)) (s : St O S) : Ret × St O S := vgetargs1_ W 256 (some args) format va false s
def parseTupleSizeT_ (args : O) (format : T) (va : List (VA O)) (s : St O S) : Ret × St O S := vgetargs1_ W 256 (some args) format va false s
def parseStack_ (args : List O) (format : T) (va : List (VA O)) (s : St O S) : Ret × St O S := impl_ W 256 none args format va false s
def parseArray_ (args : List O) (format : T) (va : List (VA O)) (s : St O S) : Ret × St O S := impl_ W 256 none args format va false s
def vaParse_ (args : O) (format : T) (va : List (VA O)) (s : St O S) : Ret × St O S := vgetargs1_ W 256 (some args) format va false s
def vaParseSizeT_ (args : O) (format : T) (va : List (VA O)) (s : St O S) : Ret × St O S := vgetargs1_ W 256 (some args) format va false s
end
end
end PyLean.CoreLibs.Gta
