import PyLean.Binary64.FloatObj

/-!
The conversions of times, strftime(), the time zone and the module itself, of Modules/timemodule.c of CPython 3.15.2, as it is compiled for 64-bit Linux with glibc on x86-64: HAVE_STRUCT_TM_TM_ZONE, HAVE_MKTIME, HAVE_WCSFTIME and HAVE_WORKING_TZSET are set, HAVE_DECL_TZNAME and HAVE_ALTZONE are not.

Each call out of these functions is a `Call` with its arguments, and the world says what it answers; it can change the rest of the state, of which nothing is known here. Objects and blocks of memory are numbers, 0 is NULL and 1 is None.
-/

namespace PyLean.CoreLibs.Tmk
open PyLean.Binary64 (F64)

abbrev Obj := Nat
def NONE : Obj := 1

/-- struct tm; tm_zone by its bytes, `none` for NULL -/
structure Tm where
  year : Int := 0
  mon : Int := 0
  mday : Int := 0
  hour : Int := 0
  min : Int := 0
  sec : Int := 0
  wday : Int := 0
  yday : Int := 0
  isdst : Int := 0
  zone : Option (List Nat) := none
  gmtoff : Int := 0
  deriving DecidableEq

inductive Call where
  /-- PyStructSequence_New(state->struct_time_type), PyStructSequence_SET_ITEM(v, i, o) -/
  | newStruct | setItem (v : Obj) (i : Nat) (o : Obj)
  /-- PyLong_FromLong(), PyFloat_FromDouble(), PyUnicode_DecodeLocale(zone, "surrogateescape"), PyUnicode_FromFormat() by its text -/
  | long (n : Int) | float (x : F64) | decodeLocale (zone : Option (List Nat)) | str (t : String)
  | incref (o : Obj) | decref (o : Obj)
  /-- PyArg_ParseTuple(args, format, ...) of a method, and of the time tuple; PyArg_UnpackTuple(args, name, min, max, ...) -/
  | parse (format : String) | parseOf (o : Obj) (format : String) | unpack (name : String) (min max : Nat)
  /-- time(NULL), _PyTime_ObjectToTime_t(o, &t, round) -/
  | time | toTimeT (o : Obj) (round : Int)
  /-- _PyTime_gmtime(t, &tm), with errno 0 before, _PyTime_localtime(t, &tm), mktime(&tm) -/
  | gmtime (t : Int) | localtime (t : Int) | mktime (tm : Tm)
  | moduleState (module : Obj)
  /-- PyTuple_Check(o), Py_IS_TYPE(o, state->struct_time_type), PyStructSequence_GET_ITEM(o, i), PyUnicode_AsUTF8(o), PyLong_AsLong(o), PyErr_Occurred() -/
  | isTuple (o : Obj) | isStruct (o : Obj) | getItem (o : Obj) (i : Nat) | asUtf8 (o : Obj) | asLong (o : Obj) | occurred
  | raise (cls text : String) | noMemory
  /-- PyMem_Malloc(n), PyMem_Realloc(block, n), PyMem_Free(block) -/
  | malloc (n : Nat) | realloc (b : Obj) (n : Nat) | free (b : Obj)
  /-- wcsftime(buffer, size, format, tm), PyUnicode_FromWideChar(text, len) -/
  | wcsftime (size : Nat) (format : List Nat) (tm : Tm) | fromWide (text : List Nat)
  /-- PyUnicodeWriter_Create(0), _WriteStr(), _WriteSubstring(writer, o, start, end), _Finish(), _Discard() -/
  | writer | writeStr (w o : Obj) | writeSub (w o : Obj) (i j : Nat) | finish (w : Obj) | discard (w : Obj)
  /-- PyImport_ImportModuleAttrString(), PyObject_Call(f, args, NULL), PyImport_ImportModule(), tzset() -/
  | importAttr (module name : String) | call (f args : Obj) | import' (name : String) | tzset
  /-- PyModule_AddIntConstant(), Py_BuildValue("(zz)", a, b), PyModule_Add(), PyModule_AddType(), PyStructSequence_NewType(&struct_time_type_desc) -/
  | addInt (module : Obj) (name : String) (n : Int) | pair (a b : List Nat) | add (module : Obj) (name : String) (o : Obj) | addType (module o : Obj) | newType
  /-- _Py_GetTicksPerSecond(&n), _PyTimeFraction_Set(&state->times_base or &state->clock_base, numer, denom), PyModuleDef_Init() of a definition by its name -/
  | ticksPerSecond | fraction (ofTimes : Bool) (numer denom : Int) | moduleDef (name : String)
  deriving DecidableEq

/-- What a call answers: its result, and what it stores -/
structure Ans where
  r : Int := 0
  xs : List Int := []
  text : Option (List Nat) := none
  tm : Tm := {}

structure World (S : Type) where
  ask : Call → S → Ans × S
  /-- The characters of a str -/
  chars : Obj → List Nat
variable {S : Type} (W : World S)
def World.act (c : Call) (s : S) : S := (W.ask c s).2
/-- A call that gives an object or a block -/
def World.obj (c : Call) (s : S) : Obj × S := let (a, s) := W.ask c s; (a.r.toNat, s)
/-- The value of an int of C for this number: the build has -fno-strict-overflow -/
def int32 (x : Int) : Int := (x + 2 ^ 31) % 2 ^ 32 - 2 ^ 31

/-- SET_ITEM, timemodule.c:466-474, one after the other -/
def setItems (v : Obj) : List (Nat × Call) → S → Obj × S
  | [], s => (v, s)
  | (i, c) :: l, s =>
    let (obj, s) := W.obj c s
    if obj = 0 then (0, W.act (.decref v) s) else setItems v l (W.act (.setItem v i obj) s)
/-- timemodule.c:456-501 -/
def tmtotuple (p : Tm) (s : S) : Obj × S :=
  let (v, s) := W.obj .newStruct s
  if v = 0 then (0, s)
  else setItems W v [(0, .long (int32 (p.year + 1900))), (1, .long (int32 (p.mon + 1))), (2, .long p.mday), (3, .long p.hour), (4, .long p.min), (5, .long p.sec),
    (6, .long ((int32 (p.wday + 6)).tmod 7)), (7, .long (int32 (p.yday + 1))), (8, .long p.isdst), (9, .decodeLocale p.zone), (10, .long p.gmtoff)] s
/-- timemodule.c:507-524: *pwhen, or `none` for 0 -/
def parseTimeT (format : String) (s : S) : Option Int × S :=
  let (a, s) := W.ask (.parse format) s
  if a.r = 0 then (none, s)
  else
    let ot := (a.xs.getD 0 0).toNat
    if ot = 0 ∨ ot = NONE then
      let (t, s) := W.ask .time s
      (some t.r, s)
    else
      let (t, s) := W.ask (.toTimeT ot 0) s
      if t.r = -1 then (none, s) else (some (t.xs.getD 0 0), s)
/-- timemodule.c:526-545 -/
def gmtime (module : Obj) (s : S) : Obj × S :=
  match parseTimeT W "|O:gmtime" s with
  | (none, s) => (0, s)
  | (some when', s) =>
    let (a, s) := W.ask (.gmtime when') s
    if a.r ≠ 0 then (0, s) else tmtotuple W a.tm (W.act (.moduleState module) s)
/-- timemodule.c:570-594 -/
def localtime (module : Obj) (s : S) : Obj × S :=
  match parseTimeT W "|O:localtime" s with
  | (none, s) => (0, s)
  | (some when', s) =>
    let (a, s) := W.ask (.localtime when') s
    if a.r ≠ 0 then (0, s) else tmtotuple W a.tm (W.act (.moduleState module) s)
/-- timemodule.c:641-670: tm_zone and tm_gmtoff of a struct_time; `none` for 0 -/
def structZone (args : Obj) (p : Tm) (s : S) : Option Tm × S :=
  let (t, s) := W.ask (.isStruct args) s
  if t.r ≠ 0 then
    let (item, s) := W.obj (.getItem args 9) s
    let (p, bad, s) : Tm × Bool × S := if item ≠ NONE then (let (z, s) := W.ask (.asUtf8 item) s; ({ p with zone := z.text }, z.text.isNone, s)) else (p, false, s)
    if bad then (none, s)
    else
      let (item, s) := W.obj (.getItem args 10) s
      if item ≠ NONE then
        let (n, s) := W.ask (.asLong item) s
        let p := { p with gmtoff := n.r }
        let (e, s) := W.ask .occurred s
        if e.r ≠ 0 then (none, s) else (some p, s)
      else (some p, s)
  else (some p, s)
/-- timemodule.c:636-640 -/
def tmOf (x : Nat → Int) : Tm :=
  { year := x 0 - 1900, mon := int32 (x 1 - 1), mday := x 2, hour := x 3, min := x 4, sec := x 5, wday := (int32 (x 6 + 1)).tmod 7, yday := int32 (x 7 - 1), isdst := x 8 }
/-- timemodule.c:610-672: *p, or `none` for 0 -/
def gettmarg (args : Obj) (format : String) (s : S) : Option Tm × S :=
  let (t, s) := W.ask (.isTuple args) s
  if t.r = 0 then (none, W.act (.raise "TypeError" "Tuple or struct_time argument required") s)
  else
    let (a, s) := W.ask (.parseOf args format) s
    if a.r = 0 then (none, s)
    else if a.xs.getD 0 0 < -(2 ^ 31) + 1900 then (none, W.act (.raise "OverflowError" "year out of range") s)
    else structZone W args (tmOf fun i => a.xs.getD i 0) s
/-- timemodule.c:678-742: *buf, or `none` for 0 -/
def checktm (b : Tm) (s : S) : Option Tm × S :=
  let no (t : String) (s : S) : Option Tm × S := (none, W.act (.raise "ValueError" t) s)
  if b.mon ≠ -1 ∧ (b.mon < 0 ∨ b.mon > 11) then no "month out of range" s
  else
    let b := if b.mon = -1 then { b with mon := 0 } else b
    if b.mday ≠ 0 ∧ (b.mday < 0 ∨ b.mday > 31) then no "day of month out of range" s
    else
      let b := if b.mday = 0 then { b with mday := 1 } else b
      if b.hour < 0 ∨ b.hour > 23 then no "hour out of range" s
      else if b.min < 0 ∨ b.min > 59 then no "minute out of range" s
      else if b.sec < 0 ∨ b.sec > 61 then no "seconds out of range" s
      else if b.wday < 0 then no "day of week out of range" s
      else if b.yday ≠ -1 ∧ (b.yday < 0 ∨ b.yday > 365) then no "day of year out of range" s
      else (some (if b.yday = -1 then { b with yday := 0 } else b), s)

/-- timemodule.c:885-896 and 1045-1055, which are the same but for the format: buf, or `none` for the end of the function -/
def timeOrNow (tup : Obj) (format : String) (s : S) : Option Tm × S :=
  if tup = 0 then
    let (tt, s) := W.ask .time s
    let (a, s) := W.ask (.localtime tt.r) s
    if a.r ≠ 0 then (none, s) else (some a.tm, s)
  else match gettmarg W tup format s with
    | (none, s) => (none, s)
    | (some b, s) => checktm W b s

/-- PY_SSIZE_T_MAX / sizeof(wchar_t) -/
def MAXSIZE : Nat := (2 ^ 63 - 1) / 4
/-- timemodule.c:783-867: the str, *outbuf and *bufsize. 64 steps are enough, for bufsize is at least 1 and doubles. -/
def strftime1 (format : List Nat) (tm : Tm) : Nat → (outbuf bufsize : Nat) → S → (Obj × Obj × Nat) × S
  | 0, outbuf, bufsize, s => ((0, outbuf, bufsize), s)
  | n + 1, outbuf, bufsize, s =>
    if bufsize > MAXSIZE then ((0, outbuf, bufsize), W.act .noMemory s)
    else
      let (tmp, s) := W.obj (.realloc outbuf (bufsize * 4)) s
      if tmp = 0 then ((0, 0, bufsize), W.act .noMemory (W.act (.free outbuf) s))
      else
        let (a, s) := W.ask (.wcsftime bufsize format tm) s
        let text := a.text.getD []
        if text.length = 0 ∧ bufsize < 256 * format.length then strftime1 format tm n tmp (bufsize + bufsize) s
        else
          let (o, s) := W.obj (.fromWide text) s
          ((o, tmp, bufsize), s)
/-- timemodule.c:935-941: the characters before a NUL and before one that is not ASCII, and the rest -/
def readAscii : List Nat → List Nat × List Nat
  | [] => ([], [])
  | c :: l => if c = 0 ∨ c > 127 then ([], c :: l) else let r := readAscii l; (c :: r.1, r.2)
/-- timemodule.c:957-962: the characters before a "%", and the rest -/
def readPlain : List Nat → List Nat × List Nat
  | [] => ([], [])
  | c :: l => if c = 37 then ([], c :: l) else let r := readPlain l; (c :: r.1, r.2)
/-- timemodule.c:932-967: whether no step failed, and outbuf; l is the format from i on, and each round takes something of it -/
def formatLoop (writer format : Obj) (tm : Tm) : Nat → (i : Nat) → (l : List Nat) → (outbuf bufsize : Nat) → S → (Bool × Obj) × S
  | 0, _, _, outbuf, _, s => ((true, outbuf), s)
  | n + 1, i, l, outbuf, bufsize, s =>
    if l.isEmpty then ((true, outbuf), s)
    else
      let (a, l) := readAscii l
      let i := i + a.length
      let ((ok, outbuf, bufsize), s) : (Bool × Obj × Nat) × S :=
        if a.length ≠ 0 then
          let ((u, outbuf, bufsize), s) := strftime1 W a tm 64 outbuf bufsize s
          if u = 0 then ((false, outbuf, bufsize), s)
          else
            let (r, s) := W.ask (.writeStr writer u) s
            ((decide (¬ r.r < 0), outbuf, bufsize), W.act (.decref u) s)
        else ((true, outbuf, bufsize), s)
      if !ok then ((false, outbuf), s)
      else
        let (t, l) := readPlain l
        let (r, s) := W.ask (.writeSub writer format i (i + t.length)) s
        if r.r < 0 then ((false, outbuf), s) else formatLoop writer format tm n (i + t.length) l outbuf bufsize s
/-- timemodule.c:869-976 -/
def strftime (module : Obj) (s : S) : Obj × S :=
  let (a, s) := W.ask (.parse "U|O:strftime") s
  if a.r = 0 then (0, s)
  else
    let format := (a.xs.getD 0 0).toNat
    let tup := (a.xs.getD 1 0).toNat
    let s := W.act (.moduleState module) s
    match timeOrNow W tup "iiiiiiiii;strftime(): illegal time tuple argument" s with
    | (none, s) => (0, s)
    | (some buf, s) =>
      let buf := if buf.isdst < -1 then { buf with isdst := -1 } else if buf.isdst > 1 then { buf with isdst := 1 } else buf
      let l := W.chars format
      if l.length > MAXSIZE - 1 then (0, W.act .noMemory s)
      else
        let (block, s) := W.obj (.malloc ((l.length + 1) * 4)) s
        if block = 0 then (0, W.act .noMemory s)
        else
          let error (writer outbuf : Obj) (s : S) : Obj × S := (0, W.act (.discard writer) (W.act (.free block) (W.act (.free outbuf) s)))
          let (writer, s) := W.obj .writer s
          if writer = 0 then error writer 0 s
          else
            let ((ok, outbuf), s) := formatLoop W writer format buf l.length 0 l 0 1024 s
            if ok then W.obj (.finish writer) (W.act (.free block) (W.act (.free outbuf) s)) else error writer outbuf s
/-- timemodule.c:989-1002; args is the tuple of the method -/
def strptime (args : Obj) (s : S) : Obj × S :=
  let (func, s) := W.obj (.importAttr "_strptime" "_strptime_time") s
  if func = 0 then (0, s)
  else
    let (result, s) := W.obj (.call func args) s
    (result, W.act (.decref func) s)

/-- %3d, and %.2d, of PyUnicode_FromFormat() -/
def width3 (n : Int) : String := let t := toString n; String.ofList (List.replicate (3 - t.length) ' ') ++ t
def digits2 (n : Int) : String := let t := toString n.natAbs; (if n < 0 then "-" else "") ++ String.ofList (List.replicate (2 - t.length) '0') ++ t
/-- timemodule.c:1013-1032; an index out of the range of a table is undefined in C, here it is an empty text -/
def asctimeOf (t : Tm) (s : S) : Obj × S :=
  let wday := ["Sun", "Mon", "Tue", "Wed", "Thu", "Fri", "Sat"].getD t.wday.toNat ""
  let mon := ["Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec"].getD t.mon.toNat ""
  W.obj (.str (wday ++ " " ++ mon ++ width3 t.mday ++ " " ++ digits2 t.hour ++ ":" ++ digits2 t.min ++ ":" ++ digits2 t.sec ++ " " ++ toString (int32 (1900 + t.year)))) s
/-- timemodule.c:1034-1056 -/
def asctime (module : Obj) (s : S) : Obj × S :=
  let (a, s) := W.ask (.unpack "asctime" 0 1) s
  if a.r = 0 then (0, s)
  else
    let tup := (a.xs.getD 0 0).toNat
    let s := W.act (.moduleState module) s
    match timeOrNow W tup "iiiiiiiii;asctime(): illegal time tuple argument" s with
    | (none, s) => (0, s)
    | (some b, s) => asctimeOf W b s
/-- timemodule.c:1065-1075 -/
def ctime (s : S) : Obj × S :=
  match parseTimeT W "|O:ctime" s with
  | (none, s) => (0, s)
  | (some tt, s) =>
    let (a, s) := W.ask (.localtime tt) s
    if a.r ≠ 0 then (0, s) else asctimeOf W a.tm s
/-- timemodule.c:1085-1153 -/
def mktime (module tuple : Obj) (s : S) : Obj × S :=
  let s := W.act (.moduleState module) s
  match gettmarg W tuple "iiiiiiiii;mktime(): illegal time tuple argument" s with
  | (none, s) => (0, s)
  | (some tm, s) =>
    let (a, s) := W.ask (.mktime { tm with wday := -1 }) s
    if a.r = -1 ∧ a.tm.wday = -1 then (0, W.act (.raise "OverflowError" "mktime argument out of range") s)
    else W.obj (.float (F64.ofInt a.r)) s

/-- timemodule.c:1769-1778: what strncpy() leaves in zone, up to the first NUL -/
def getZone (n : Nat) (p : Tm) : List Nat := ((p.zone.getD [32, 32, 32]).takeWhile (· ≠ 0)).take n
/-- timemodule.c:1780-1788 -/
def getGmtoff (_t : Int) (p : Tm) : Int := p.gmtoff
def YEAR : Int := (365 * 24 + 6) * 3600
def MAX_TIMEZONE : Int := 48 * 3600
/-- The steps of a function that gives -1 when one of them gives less than 0 -/
def steps : List Call → S → Bool × S
  | [], s => (true, s)
  | c :: l, s => let (a, s) := W.ask c s; if a.r < 0 then (false, s) else steps l s
/-- timemodule.c:1858-1906: from the two zones on -/
def addZone (m : Obj) (janzone julyzone : Int) (janname julyname : List Nat) (s : S) : Int × S :=
  if janzone < -MAX_TIMEZONE ∨ janzone > MAX_TIMEZONE ∨ julyzone < -MAX_TIMEZONE ∨ julyzone > MAX_TIMEZONE then (-1, W.act (.raise "RuntimeError" "invalid GMT offset") s)
  else
    let differ : Int := if janzone ≠ julyzone then 1 else 0
    let ((ok, a, b), s) : (Bool × List Nat × List Nat) × S :=
      if janzone < julyzone then
        let (ok, s) := steps W [.addInt m "timezone" julyzone, .addInt m "altzone" janzone, .addInt m "daylight" differ] s
        ((ok, julyname, janname), s)
      else
        let (ok, s) := steps W [.addInt m "timezone" janzone, .addInt m "altzone" julyzone, .addInt m "daylight" differ] s
        ((ok, janname, julyname), s)
    if !ok then (-1, s)
    else
      let (o, s) := W.obj (.pair a b) s
      let (r, s) := W.ask (.add m "tzname" o) s
      if r.r < 0 then (-1, s)
      else
        let (e, s) := W.ask .occurred s
        if e.r ≠ 0 then (-1, s) else (0, s)
/-- timemodule.c:1791-1908; the answers of _PyTime_localtime() are not looked at -/
def initTimezone (m : Obj) (s : S) : Int × S :=
  let (now, s) := W.ask .time s
  let t := now.r.tdiv YEAR * YEAR
  let (p, s) := W.ask (.localtime t) s
  let janname := getZone 9 p.tm
  let janzone := -(getGmtoff t p.tm)
  let t := t + YEAR / 2
  let (p, s) := W.ask (.localtime t) s
  let julyname := getZone 9 p.tm
  let julyzone := -(getGmtoff t p.tm)
  addZone W m janzone julyzone janname julyname s
/-- timemodule.c:1167-1191 -/
def tzset (s : S) : Obj × S :=
  let (m, s) := W.obj (.import' "time") s
  if m = 0 then (0, s)
  else
    let s := W.act .tzset s
    let (r, s) := initTimezone W m s
    let s := W.act (.decref m) s
    if r < 0 then (0, s)
    else
      let (e, s) := W.ask .occurred s
      if e.r ≠ 0 then (0, s) else (NONE, s)

/-! The module: its state has the type struct_time. -/
structure St (S : Type) where
  type : Obj
  rest : S
  deriving DecidableEq
variable (V : World (St S))
/-- timemodule.c:2103-2168: what time_exec() does after the clock ids -/
def execRest (module : Obj) (s : St S) : Int × St S :=
  let (r, s) := V.ask (.addInt module "_STRUCT_TM_ITEMS" 11) s
  if r.r ≠ 0 then (-1, s)
  else
    let (t, s) := V.obj .newType s
    let s := { s with type := t }
    if t = 0 then (-1, s)
    else
      let (r, s) := V.ask (.addType module t) s
      if r.r ≠ 0 then (-1, s)
      else
        let (n, s) := V.ask .ticksPerSecond s
        if n.r < 0 then (-1, V.act (.raise "RuntimeError" "cannot read ticks_per_second") s)
        else
          let (r, s) := V.ask (.fraction true 1000000000 (n.xs.getD 0 0)) s
          if r.r < 0 then (-1, V.act (.raise "OverflowError" "ticks_per_second is too large") s)
          else
            let (r, s) := V.ask (.fraction false 1000000000 1000000) s
            if r.r < 0 then (-1, V.act (.raise "OverflowError" "CLOCKS_PER_SEC is too large") s) else (0, s)
/-- timemodule.c:1987-2169 -/
def exec (module : Obj) (s : St S) : Int × St S :=
  let s := V.act (.moduleState module) s
  let (r, s) := initTimezone V module s
  if r < 0 then (-1, s)
  else
    let (ok, s) := steps V [.addInt module "CLOCK_REALTIME" 0, .addInt module "CLOCK_MONOTONIC" 1, .addInt module "CLOCK_MONOTONIC_RAW" 4, .addInt module "CLOCK_PROCESS_CPUTIME_ID" 2, .addInt module "CLOCK_THREAD_CPUTIME_ID" 3, .addInt module "CLOCK_BOOTTIME" 7, .addInt module "CLOCK_TAI" 11] s
    if !ok then (-1, s) else execRest V module s
/-- timemodule.c:2181-2187 -/
def clear (module : Obj) (s : St S) : Int × St S :=
  let s := V.act (.moduleState module) s
  (0, if s.type ≠ 0 then V.act (.decref s.type) { s with type := 0 } else s)
/-- timemodule.c:2190-2194 -/
def free (module : Obj) (s : St S) : St S := (clear V module s).2
/-- timemodule.c:2217-2221 -/
def init (s : S) : Obj × S := W.obj (.moduleDef "time") s

end PyLean.CoreLibs.Tmk
