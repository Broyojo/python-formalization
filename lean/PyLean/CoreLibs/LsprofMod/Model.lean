import PyLean.CoreLibs.TraceMod.Laws

/-!
Modules/_lsprof.c, CPython 3.15.2: the profiler object of cProfile.

A code object, a method definition, a timer is a number (its identity). The rotating tree of the entries is a dict with the identity as key; its order by address is left out. The two lists of contexts are one stack, since the list of free ones has no effect.
What the profiler calls outside (the clock, the timer, sys.unraisablehook, sys.monitoring) is any function of a world.
-/

namespace PyLean.CoreLibs.LsprofMod
open PyLean.Binary64 PyLean.CoreLibs.PstatsMod
open PyLean.CoreLibs.TraceMod (Steps)

/-! ### State -/

/-- What an entry stands for: a code object, or the text for a builtin -/
inductive User where
  | code (id : Nat) | text (t : Txt)
  deriving DecidableEq, Repr
/-- ProfilerSubEntry, :23-30 -/
structure Sub where
  tt : Int := 0
  it : Int := 0
  count : Int := 0
  recs : Int := 0
  level : Int := 0
  deriving DecidableEq, Repr
/-- ProfilerEntry, :33-42 -/
structure Entry where
  user : User
  tt : Int := 0
  it : Int := 0
  count : Int := 0
  recs : Int := 0
  level : Int := 0
  calls : Dict Nat Sub := []
  deriving DecidableEq, Repr
/-- ProfilerContext, :44-49 -/
structure Ctx where
  t0 : Int := 0
  subt : Int := 0
  entry : Nat
  deriving DecidableEq, Repr
/-- The bits of `flags`, :65-68 -/
structure Flags where
  subcalls : Bool := false
  builtins : Bool := false
  enabled : Bool := false
  nomem : Bool := false
  deriving DecidableEq, Repr
/-- ProfilerObject, :51-61; a new object is all zero. -/
structure Prof where
  entries : Dict Nat Entry := []
  stack : List Ctx := []
  flags : Flags := {}
  active : Nat := 0
  timer : Option Nat := none
  unit : F64 := F64.zero false
  tool : Int := 0
  missing : Option Nat := none
  deriving DecidableEq, Repr

/-- What the timer gives: an exception; an int; a float; another object with `__index__` or with `__float__` and what these give; another object, by the name of its type -/
inductive Ans where
  | raised (e : Exc) | int (n : Int) | float (x : F64) | index (r : R Int) | asFloat (ty : Txt) (r : R F64) | other (ty : Txt)
/-- A call into sys.monitoring; an event is its bit. -/
inductive Mon where
  | use (tool : Int) (name : Txt) | attr (name : Txt) | register (tool event : Int) (callback : Option Txt) | set (tool events : Int) | free (tool : Int)
  deriving DecidableEq, Repr
structure World (ω : Type) where
  clock : ω → Int × ω
  /-- The timer with its conversion, and the profiler as the code in it finds it. That code can change only the flags: see `Quiet`. -/
  timer : Nat → Prof → ω → Ans × Flags × ω
  /-- `sys.unraisablehook` with 'Exception ignored while calling _lsprof timer REPR', the exception and the timer, and the profiler as the hook finds it -/
  unraisable : Nat → Exc → Prof → ω → Flags × ω
  /-- `sys.monitoring` -/
  monitoring : ω → Option Exc × ω
  mon : Mon → ω → Option Exc × ω
  /-- `monitoring.MISSING` -/
  missing : ω → R Nat × ω

/-! ### Timer -/

def inI64 (n : Int) : Bool := decide (-2 ^ 63 ≤ n ∧ n < 2 ^ 63)
/-- PyTime_t arithmetic; CPython is built with -fwrapv. -/
def w64 (n : Int) : Int := (n + 2 ^ 63) % 2 ^ 64 - 2 ^ 63
def overflow (t : String) : Exc := .raised (tx "OverflowError") (tx t)
/-- `%.200s`, `%.50s`: as many characters as fit in `n` bytes of UTF-8 -/
def cut : Nat → Txt → Txt
  | _, [] => []
  | n, c :: l => let k := if c < 128 then 1 else if c < 2048 then 2 else if c < 65536 then 3 else 4; if k ≤ n then c :: cut (n - k) l else []
/-- `PyLong_AsInt64`, Objects/longobject.c:6808-6834 -/
def asInt64 : Ans → R Int
  | .raised e => .error e
  | .int n => if inI64 n then .ok n else .error (overflow "Python int too large to convert to C int64_t")
  | .index r => (match r with | .error e => .error e | .ok n => if inI64 n then .ok n else .error (overflow "Python int too large to convert to C int64_t"))
  | .float _ => .error (.typeError (tx "'float' object cannot be interpreted as an integer"))
  | .asFloat ty _ => .error (.typeError (tx "'" ++ cut 200 ty ++ tx "' object cannot be interpreted as an integer"))
  | .other ty => .error (.typeError (tx "'" ++ cut 200 ty ++ tx "' object cannot be interpreted as an integer"))
def tooFar : Exc := overflow "timestamp out of range for C PyTime_t"
def e9 : F64 := F64.ofInt 1000000000
def isOverflow : Exc → Bool | .raised c _ => c == tx "OverflowError" | _ => false
def intSeconds (n : Int) : R Int := if inI64 n then (if inI64 (n * 1000000000) then .ok (n * 1000000000) else .error tooFar) else .error tooFar
/-- `pytime_from_double` with ROUND_FLOOR -/
def floatSeconds (x : F64) : R Int :=
  if x.isNaN then .error (.raised (tx "ValueError") (tx "Invalid value NaN (not a number)"))
  else let d := F64.mul x e9
    if d.isInf then .error tooFar else if inI64 d.toRat.floor then .ok d.toRat.floor else .error tooFar
/-- `_PyTime_FromSecondsObject(&result, o, _PyTime_ROUND_FLOOR)`, Python/pytime.c:650-693 -/
def fromSeconds : Ans → R Int
  | .raised e => .error e
  | .int n => intSeconds n
  | .index r => (match r with | .error e => .error (if isOverflow e then tooFar else e) | .ok n => intSeconds n)
  | .float x => floatSeconds x
  | .asFloat _ r => (match r with | .error e => .error e | .ok x => floatSeconds x)
  | .other ty => .error (.typeError (tx "must be real number, not " ++ cut 50 ty))
def positive (x : F64) : Bool := !x.isNaN && !x.isZero && !x.sign
section
variable {ω : Type} (W : World ω)
/-- `CallExternalTimer`, :93-123 -/
def callExternal (id : Nat) (p : Prof) (w : ω) : Int × Prof × ω := match W.timer id p w with
  | (.raised e, fl, w) => let r := W.unraisable id e { p with flags := fl } w; (0, { p with flags := r.1 }, r.2)
  | (a, fl, w) => match if positive p.unit then asInt64 a else fromSeconds a with
    | .ok n => (n, { p with flags := fl }, w)
    | .error e => let r := W.unraisable id e { p with flags := fl } w; (0, { p with flags := r.1 }, r.2)
/-- `call_timer`, :126-141 -/
def callTimer (p : Prof) (w : ω) : Int × Prof × ω := match p.timer with
  | some id => let r := callExternal W id { p with active := p.active + 1 } w; (r.1, { r.2.1 with active := r.2.1.active - 1 }, r.2.2)
  | none => let r := W.clock w; (r.1, p, r.2)

/-! ### Builtins -/

/-- `m_module` of a builtin: NULL; a str; a module and its name or the exception of asking for it; another object -/
inductive ModRef where
  | none | str (t : Txt) | module (r : R Txt) | other
  deriving DecidableEq, Repr
/-- A PyCFunction: the method definition with its name; `m_self`, if it is not NULL, by what the type of it has under that name: nothing, or an object with the outcome of its `repr()` -/
structure CFn where
  ml : Nat
  name : Txt
  self : Option (Option (R Txt))
  module : ModRef
  deriving DecidableEq, Repr
/-- `normalizeUserObj` of a builtin, :147-211; another object stays as it is. -/
def describe (f : CFn) : Txt := match f.self with
  | none =>
    let modname : Option Txt := match f.module with | .str t => some t | .module (.ok t) => some t | _ => none
    (match modname with
      | some m => if m ≠ tx "builtins" then tx "<" ++ m ++ [46] ++ f.name ++ tx ">" else tx "<" ++ f.name ++ tx ">"
      | none => tx "<" ++ f.name ++ tx ">")
  | some at' =>
    let other := match f.module with
      | .str m => tx "<built-in method " ++ m ++ [46] ++ f.name ++ tx ">"
      | _ => tx "<built-in method " ++ f.name ++ tx ">"
    (match at' with | some (.ok r) => r | _ => other)
/-- What a call calls: a builtin; a method descriptor and what its `__get__` gives (none: an exception, or no builtin); another object -/
inductive Callable where
  | cfunc (f : CFn) | descr (bound : Option CFn) | other
  deriving DecidableEq, Repr
/-- `get_cfunc_from_callable`, :691-718 -/
def getCfunc (c : Callable) (selfArg : Nat) (missing : Option Nat) : Option CFn := match c with
  | .cfunc f => some f
  | .descr bound => if some selfArg = missing then none else bound
  | .other => none

/-! ### Entries and contexts -/

def Prof.entry (p : Prof) (k : Nat) (f : Entry → Entry) : Prof := match p.entries.get k with | some e => { p with entries := p.entries.set k (f e) } | none => p
/-- `newProfilerEntry`, :214-239 -/
def newEntry (p : Prof) (k : Nat) (u : User) : Prof := { p with entries := p.entries.set k { user := u } }
/-- `getSubEntry`, `newSubEntry` and `++recursionLevel`, :316-322 -/
def enterSub (k : Nat) (e : Entry) : Entry := match e.calls.get k with
  | some s => { e with calls := e.calls.set k { s with level := s.level + 1 } }
  | none => { e with calls := e.calls.set k { level := 1 } }
/-- `initContext`, :308-325 -/
def initContext (p : Prof) (k : Nat) (w : ω) : Prof × ω :=
  let previous := p.stack.head?
  let p := { p with stack := { entry := k } :: p.stack }
  let p := p.entry k fun e => { e with level := e.level + 1 }
  let p := match previous with | some c => if p.flags.subcalls then p.entry c.entry (enterSub k) else p | none => p
  let r := callTimer W p w
  ({ r.2.1 with stack := match r.2.1.stack with | c :: l => { c with t0 := r.1 } :: l | [] => [] }, r.2.2)
def addTime (tt it : Int) (e : Entry) : Entry :=
  let e := { e with level := e.level - 1 }
  let e := if e.level = 0 then { e with tt := w64 (e.tt + tt) } else { e with recs := e.recs + 1 }
  { e with it := w64 (e.it + it), count := e.count + 1 }
def addSubTime (tt it : Int) (s : Sub) : Sub :=
  let s := { s with level := s.level - 1 }
  let s := if s.level = 0 then { s with tt := w64 (s.tt + tt) } else { s with recs := s.recs + 1 }
  { s with it := w64 (s.it + it), count := s.count + 1 }
/-- `self->previous->subt += tt` -/
def pass (tt : Int) : List Ctx → List Ctx
  | [] => []
  | q :: l => { q with subt := w64 (q.subt + tt) } :: l
def endSub (tt it : Int) (k : Nat) (e : Entry) : Entry := match e.calls.get k with | some s => { e with calls := e.calls.set k (addSubTime tt it s) } | none => e
/-- `Stop`, :328-354, of the context `c` with the others below it; the flags are read after the timer. -/
def stop (p : Prof) (c : Ctx) (rest : List Ctx) (k : Nat) (w : ω) : Prof × ω :=
  let r := callTimer W p w
  let tt := w64 (r.1 - c.t0)
  let it := w64 (tt - c.subt)
  let p := Prof.entry { r.2.1 with stack := pass tt rest } k (addTime tt it)
  let p := match rest.head? with
    | some q => if p.flags.subcalls then p.entry q.entry (endSub tt it k) else p
    | none => p
  (p, r.2.2)
/-- `ptrace_enter_call`, :357-403 -/
def enter (p : Prof) (k : Nat) (u : User) (w : ω) : Prof × ω :=
  if p.active ≠ 0 then (p, w)
  else match p.entries.get k with
    | some _ => initContext W p k w
    | none => initContext W (newEntry p k u) k w
/-- `ptrace_leave_call`, :406-430 -/
def leave (p : Prof) (k : Nat) (w : ω) : Prof × ω :=
  if p.active ≠ 0 then (p, w)
  else match p.stack with
    | [] => (p, w)
    | c :: rest => match p.entries.get k with
      | some _ => stop W p c rest k w
      | none => ({ p with stack := rest }, w)
/-- `_pystart_callback`, :637-644; `_pythrow_callback`, :658-666; `_pyreturn_callback`, :680-689; all give None. -/
def pyStart (p : Prof) (code : Nat) (w : ω) : R Unit × Prof × ω := (.ok (), enter W p code (.code code) w)
def pyThrow (p : Prof) (code : Nat) (w : ω) : R Unit × Prof × ω := (.ok (), enter W p code (.code code) w)
def pyReturn (p : Prof) (code : Nat) (w : ω) : R Unit × Prof × ω := (.ok (), leave W p code w)
/-- `_ccall_callback`, :733-749 -/
def cCall (p : Prof) (c : Callable) (selfArg : Nat) (w : ω) : R Unit × Prof × ω :=
  if p.flags.builtins then match getCfunc c selfArg p.missing with
    | some f => (.ok (), enter W p f.ml (.text (describe f)) w)
    | none => (.ok (), p, w)
  else (.ok (), p, w)
/-- `_creturn_callback`, :764-780 -/
def cReturn (p : Prof) (c : Callable) (selfArg : Nat) (w : ω) : R Unit × Prof × ω :=
  if p.flags.builtins then match getCfunc c selfArg p.missing with
    | some f => (.ok (), leave W p f.ml w)
    | none => (.ok (), p, w)
  else (.ok (), p, w)

/-! ### getstats -/

structure SubStat where
  user : User
  count : Int
  recs : Int
  total : F64
  inline : F64
  deriving DecidableEq, Repr
structure Stat where
  user : User
  count : Int
  recs : Int
  total : F64
  inline : F64
  calls : Option (List SubStat)
  deriving DecidableEq, Repr
def runtime (t : String) : Exc := .raised (tx "RuntimeError") (tx t)
/-- `pending_exception`, :433-442 -/
def pending (p : Prof) : R Unit × Prof :=
  if p.flags.nomem then (.error (.raised (tx "MemoryError") (tx "memory was exhausted while profiling")), { p with flags := { p.flags with nomem := false } }) else (.ok (), p)
/-- `statsForSubEntry`, :486-505; the key of a sub-entry is an entry of the profiler. -/
def subStat (p : Prof) (factor : F64) (x : Nat × Sub) : List SubStat := match p.entries.get x.1 with
  | some e => [⟨e.user, x.2.count, x.2.recs, F64.mul factor (F64.ofInt x.2.tt), F64.mul factor (F64.ofInt x.2.it)⟩]
  | none => []
/-- `statsForEntry`, :507-544 -/
def entryStat (p : Prof) (factor : F64) (e : Entry) : List Stat :=
  if e.count = 0 then []
  else [⟨e.user, e.count, e.recs, F64.mul factor (F64.ofInt e.tt), F64.mul factor (F64.ofInt e.it), if e.calls.isEmpty then none else some (e.calls.flatMap (subStat p factor))⟩]
def factorOf (p : Prof) : F64 := if p.timer = none ∨ p.unit.isZero then F64.div (F64.ofInt 1) (F64.ofInt 1000000000) else p.unit
/-- `getstats`, :578-603 -/
def getstats (p : Prof) : R (List Stat) × Prof := match pending p with
  | (.error e, p) => (.error e, p)
  | (.ok _, p) => (.ok (p.entries.flatMap fun x => entryStat p (factorOf p) x.2), p)

/-! ### enable, disable, clear, __init__ -/

/-- `setSubcalls`, `setBuiltins`, :606-624 -/
def setSubcalls (p : Prof) (n : Int) : Prof := if n = 0 then { p with flags := { p.flags with subcalls := false } } else if 0 < n then { p with flags := { p.flags with subcalls := true } } else p
def setBuiltins (p : Prof) (n : Int) : Prof := if n = 0 then { p with flags := { p.flags with builtins := false } } else if 0 < n then { p with flags := { p.flags with builtins := true } } else p
/-- `callback_table`, :783-797 -/
def callbacks : List (Nat × Txt) := [(0, tx "_pystart_callback"), (1, tx "_pystart_callback"), (14, tx "_pythrow_callback"), (2, tx "_pyreturn_callback"), (3, tx "_pyreturn_callback"), (13, tx "_pyreturn_callback"),
  (4, tx "_ccall_callback"), (16, tx "_creturn_callback"), (17, tx "_creturn_callback")]
def b01 (b : Bool) : Int := if b then 1 else 0
def registerAll (tool : Int) : List (Nat × Txt) → Nat → ω → R Nat × ω
  | [], all, w => (.ok all, w)
  | (e, n) :: l, all, w => match W.mon (.attr n) w with
    | (some x, w) => (.error x, w)
    | (none, w) => match W.mon (.register tool (1 <<< e : Nat) (some n)) w with
      | (some x, w) => (.error x, w)
      | (none, w) => registerAll tool l (all ||| (1 <<< e)) w
/-- `enable`, :815-869 -/
def enable (p : Prof) (subcalls : Bool := true) (builtins : Bool := true) (w : ω) : R Unit × Prof × ω :=
  let p := setBuiltins (setSubcalls p (b01 subcalls)) (b01 builtins)
  match W.monitoring w with
  | (some e, w) => (.error e, p, w)
  | (none, w) => match W.mon (.use p.tool (tx "cProfile")) w with
    | (some e, w) => (.error e, p, w)
    | (none, w) => match registerAll W p.tool callbacks 0 w with
      | (.error e, w) => (.error e, p, w)
      | (.ok all, w) => match W.mon (.set p.tool all) w with
        | (some e, w) => (.error e, p, w)
        | (none, w) => (.ok (), { p with flags := { p.flags with enabled := true } }, w)
/-- `flush_unmatched`, :872-885: `n` turns, one for each context -/
def flush : Nat → Prof → ω → Prof × ω
  | 0, p, w => (p, w)
  | n + 1, p, w => match p.stack with
    | [] => (p, w)
    | c :: rest => let r := stop W p c rest c.entry w; flush n r.1 r.2
def unregisterAll (tool : Int) : List (Nat × Txt) → ω → Option Exc × ω
  | [], w => (none, w)
  | (e, _) :: l, w => match W.mon (.register tool (1 <<< e : Nat) none) w with
    | (some x, w) => (some x, w)
    | (none, w) => unregisterAll tool l w
/-- `disable`, :896-946 -/
def disable (p : Prof) (w : ω) : R Unit × Prof × ω :=
  if p.active ≠ 0 then (.error (runtime "cannot disable profiler in external timer"), p, w)
  else if p.flags.enabled then match W.monitoring w with
    | (some e, w) => (.error e, p, w)
    | (none, w) => match unregisterAll W p.tool callbacks w with
      | (some e, w) => (.error e, p, w)
      | (none, w) => match W.mon (.set p.tool 0) w with
        | (some e, w) => (.error e, p, w)
        | (none, w) => match W.mon (.free p.tool) w with
          | (some e, w) => (.error e, p, w)
          | (none, w) => let r := flush W p.stack.length { p with flags := { p.flags with enabled := false } } w; let q := pending r.1; (q.1, q.2, r.2)
  else let q := pending p; (q.1, q.2, w)
/-- `clear`, :956-966, with `clearEntries`, :289-305 -/
def clear (p : Prof) : R Unit × Prof :=
  if p.active ≠ 0 then (.error (runtime "cannot clear profiler in external timer"), p) else (.ok (), { p with entries := [], stack := [] })
/-- `Profiler(timer, timeunit, subcalls, builtins)`, :1022-1049; `timer` is `none` if it is not given (an explicit None is an object like others). -/
def init (p : Prof) (timer : Option Nat := none) (timeunit : F64 := F64.zero false) (subcalls : Bool := true) (builtins : Bool := true) (w : ω) : R Unit × Prof × ω :=
  if p.active ≠ 0 then (.error (runtime "cannot initialize profiler in external timer"), p, w)
  else
    let p := { setBuiltins (setSubcalls p (b01 subcalls)) (b01 builtins) with unit := timeunit, timer := timer, tool := 2 }
    match W.monitoring w with
    | (some e, w) => (.error e, p, w)
    | (none, w) => match W.missing w with
      | (.error e, w) => (.error e, { p with missing := none }, w)
      | (.ok m, w) => (.ok (), { p with missing := some m }, w)
end
end PyLean.CoreLibs.LsprofMod
