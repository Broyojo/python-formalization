import PyLean.CoreLibs.Cln.Model

/-! The bytes of a code object and what its instructions say: Objects/codeobject.c:2096-2174, 2200-2249, 2674-2687, CPython 3.15.2, as it is written -/

namespace PyLean.CoreLibs.Ccd
open PyLean.CoreLibs.Flp (T cs)
open PyLean.CoreLibs.Cwx (Err)
open PyLean.CoreLibs.Cln (Field put memory)

/-- A code unit: the opcode and its argument, a byte each -/
abbrev Unit2 := Nat × Nat
/-- What is outside. S is the rest of the state: the code as it stands in the object now, too. -/
structure World (O S : Type) where
  /-- _PyOpcode_Caches -/
  caches : Nat → Nat
  /-- code unit i as it stands in co_code_adaptive -/
  raw : S → Nat → Unit2
  /-- _Py_GetBaseCodeUnit(co, i): the unit as it was before the instruction was specialized or instrumented. Asked for i = -1 it reads what stands in front of the code. -/
  base : S → Int → Unit2
  /-- PyMem_New() for _PyCoCached, false when there is no memory -/
  newCache : S → Bool × S
  /-- PyBytes_FromStringAndSize() for so many code units, NULL with a MemoryError when there is no memory; for 0 it gives the one empty bytes object. -/
  newBytes : Nat → S → Option O × S
/-- _co_cached of the code object, `none` for NULL; what the bytes objects hold, two bytes for a code unit -/
structure St (O S : Type) where
  cached : Option (Field → Option O)
  bytes : O → List Unit2
  out : S

/-- The inner loop of deopt_code() (:2208-2210): j from 1 on, n times -/
def zero_ (i : Nat) : Nat → Nat → List Unit2 → List Unit2
  | 0, _, l => l
  | n + 1, j, l => zero_ i n (j + 1) (l.set (i + j) (0, 0))
/-- The loop of deopt_code() (:2201-2215); it needs no more than len rounds. A write behind the end, which C does not stop, is no write here; the law asks that there is none. -/
def deopt_ (caches : Nat → Nat) (base : Int → Unit2) (len : Nat) : Nat → Nat → List Unit2 → List Unit2
  | 0, _, l => l
  | n + 1, i, l =>
    if i < len then
      let inst := base i
      let c := caches inst.1
      deopt_ caches base len n (i + c + 1) (zero_ i c 1 (l.set i inst))
    else l
section
variable {O S : Type} [DecidableEq O] (W : World O S)
/-- _PyCode_GetCode() (:2217-2243) with init_co_cached() (:348-373) in front, for a code object of len units -/
def getCode_ (len : Nat) (s : St O S) : Except Err O × St O S :=
  let r : Bool × St O S := match s.cached with
    | some _ => (true, s)
    | none => match W.newCache s.out with
      | (false, x) => (false, { s with out := x })
      | (true, x) => (true, { s with cached := some fun _ => none, out := x })
  if r.1 = false then (.error memory, r.2) else
  let s := r.2
  let c := s.cached.getD fun _ => none
  match c .code with
  | some b => (.ok b, s)
  | none => match W.newBytes len s.out with
    | (none, x) => (.error memory, { s with out := x })
    | (some b, x) =>
      let copy := (List.range len).map (W.raw x)
      (.ok b, { cached := some (put c .code (some b)), bytes := put s.bytes b (deopt_ W.caches (W.base x) len len 0 copy), out := x })
/-- PyCode_GetCode() (:2245-2249) and code_getcode() (:2682-2687) -/
def getCodeC_ (len : Nat) (s : St O S) : Except Err O × St O S := getCode_ W len s
def getCodeG_ (len : Nat) (s : St O S) : Except Err O × St O S := getCode_ W len s
/-- code_getcodeadaptive() (:2674-2680) -/
def adaptive_ (len : Nat) (s : St O S) : Except Err O × St O S := match W.newBytes len s.out with
  | (none, x) => (.error memory, { s with out := x })
  | (some b, x) => (.ok b, { s with bytes := put s.bytes b ((List.range len).map (W.raw x)), out := x })
end

/-- _PyCode_CheckPureFunction() (:2097-2121); p is *p_errmsg, `none` when p_errmsg is NULL. -/
def pure_ (flags : Nat) (p : Option (Option T)) : Nat × Option (Option T) :=
  let errmsg : Option T :=
    if flags &&& 0x20 ≠ 0 then some (cs "generators not supported")
    else if flags &&& 0x80 ≠ 0 then some (cs "coroutines not supported")
    else if flags &&& 0x100 ≠ 0 then some (cs "coroutines not supported")
    else if flags &&& 0x200 ≠ 0 then some (cs "generators not supported")
    else none
  match errmsg with
  | some m => (0, p.map fun _ => some m)
  | none => (1, p)
/-- The search for None in co_consts (:2137-2142), n places from i on; an item is true when it is None. -/
def noneIndex_ (consts : List Bool) : Nat → Nat → Nat
  | 0, i => i
  | n + 1, i => if consts.getD i false = true then i else noneIndex_ consts n (i + 1)
/-- What _Py_GetBaseCodeUnit() reads, for one code object: the tables _PyOpcode_Deopt and DE_INSTRUMENT; the units as they stand; _co_monitoring->lines with the opcode that stood at a place before, and _co_monitoring->per_instruction_opcodes, each `none` when it or _co_monitoring is NULL;
co_executors, `none` for NULL, with the opcode and argument of the executor in a place, `none` where there is no executor. -/
structure Reads where
  deopt : Nat → Nat
  strip : Nat → Nat
  raw : Int → Unit2
  lines : Option (Int → Nat)
  per : Option (Int → Nat)
  execs : Option (Nat → Option Unit2)
/-- _Py_GetBaseCodeUnit() (Python/instrumentation.c:636-674); `none`: there is no answer, since it reads through a pointer that is NULL. -/
def unit_ (R : Reads) (i : Int) : Option Unit2 :=
  let inst := R.raw i
  let opcode := inst.1
  if opcode < 233 then some (R.deopt opcode, inst.2) else
  if opcode = 254 then
    match R.execs with
    | none => none
    | some e => (e inst.2).map fun x => (R.deopt x.1, x.2)
  else
    let opcode := if opcode = 253 then R.lines.map (· i) else some opcode
    let opcode := opcode.bind fun o => if o = 237 then R.per.map (· i) else some o
    opcode.map fun o => (if R.strip o ≠ 0 then R.strip o else R.deopt o, inst.2)
/-- The loop over the instructions (:2144-2162); `none` when a unit that it asks for has no answer -/
def onlyLoop_ (caches : Nat → Nat) (base : Int → Option Unit2) (len nconsts noneIndex : Nat) : Nat → Nat → Option Nat
  | 0, _ => some 1
  | n + 1, i =>
    if i < len then
      match base i with
      | none => none
      | some inst =>
        let next := i + (1 + caches inst.1)
        if inst.1 ≠ 33 then onlyLoop_ caches base len nconsts noneIndex n next else
        match base ((i : Int) - 1) with
        | none => none
        | some prev =>
          if prev.1 = 80 ∧ prev.2 = 7 then onlyLoop_ caches base len nconsts noneIndex n next else
          if noneIndex < nconsts ∧ prev.1 = 81 ∧ prev.2 = noneIndex then onlyLoop_ caches base len nconsts noneIndex n next else some 0
    else some 1
/-- code_returns_only_none() (:2123-2164) and _PyCode_ReturnsOnlyNone() (:2166-2174) -/
def onlyNone_ (caches : Nat → Nat) (R : Reads) (len flags : Nat) (consts : List Bool) : Option Nat :=
  if (pure_ flags none).1 = 0 then some 0 else onlyLoop_ caches (unit_ R) len consts.length (noneIndex_ consts consts.length 0) len 0
def onlyNoneC_ (caches : Nat → Nat) (R : Reads) (len flags : Nat) (consts : List Bool) : Option Nat := onlyNone_ caches R len flags consts
end PyLean.CoreLibs.Ccd
