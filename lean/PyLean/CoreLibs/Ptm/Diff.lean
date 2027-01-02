import PyLean.DiffCore
import PyLean.CoreLibs.Ptm.Model

/-! Difftest of Ptm, difftest/corelibs_ptm.py: the functions of Python/pytime.c; the state has what the calls are told and the answers that are left. -/

namespace PyLean.CoreLibs.Ptm.Diff
open Lean PyLean PyLean.Diff PyLean.Binary64

structure Rest where
  log : List String
  tape : List (Bool × Int × Int × Int)

def tell (t : String) (s : St Rest) : St Rest := { s with rest := { s.rest with log := s.rest.log ++ [t] } }
def answer (s : St Rest) : Option (Int × Int) × St Rest :=
  match s.rest.tape with
  | [] => (none, { s with errno := -999 })
  | (ok, a, b, e) :: l =>
    let s := { s with rest := { s.rest with tape := l } }
    if ok then (some (a, b), s) else (none, { s with errno := e })
/-- An exception of an outside call: its place in the list of the case, or 1000 + errno -/
def raised (texts : List (Bool × String)) (i : Int) : Option Exc :=
  if i < 0 then none else some (.other ((texts.getD i.toNat (false, "")).1) i.toNat)

def world (isIndex : Bool) (ll dbl : Int × Int) (texts : List (Bool × String)) : World Unit Rest Int where
  isIndex _ := isIndex
  asLongLong _ s := let s := tell "longlong" s; (ll.1, match raised texts ll.2 with | some e => s.set e | none => s)
  asDouble _ s := let s := tell "double" s; (F64.ofBits dbl.1.toNat, match raised texts dbl.2 with | some e => s.set e | none => s)
  fromLongLong v s := let r := answer (tell s!"fromlonglong {v}" s); (r.1.map fun _ => (), match r.1 with | some _ => r.2 | none => r.2.set (.other false 999))
  gettime i s := answer (tell s!"gettime {i}" s)
  getres i s := answer (tell s!"getres {i}" s)
  fromErrno c s := (tell s!"fromerrno {c}" s).set (.other false (1000 + s.errno.toNat))
  localtime t s := let r := answer (tell s!"localtime {t} {s.errno}" s); (r.1.map (·.1), r.2)
  gmtime t s := let r := answer (tell s!"gmtime {t} {s.errno}" s); (r.1.map (·.1), r.2)

def handler : Handler := fun fn j => some do
  let get (k : String) := j.getObjVal? k
  let int (k : String) := do (← get k).getInt?
  let bool (k : String) := do (← get k).getBool?
  let pair (k : String) := do let p ← (← get k).getArr?; pure ((← p[0]!.getInt?), (← p[1]!.getInt?))
  let texts ← (← (← get "texts").getArr?).toList.mapM fun p => do let p ← p.getArr?; pure ((← p[0]!.getBool?), (← p[1]!.getStr?))
  let tape ← (← (← get "tape").getArr?).toList.mapM fun p => do let p ← p.getArr?; pure ((← p[0]!.getBool?), (← p[1]!.getInt?), (← p[2]!.getInt?), (← p[3]!.getInt?))
  let W := world (← bool "isindex") (← pair "ll") (← pair "dbl") texts
  let a ← int "a"; let b ← int "b"; let c ← int "c"; let m ← int "m"; let r ← bool "r"; let i ← bool "i"
  let d := F64.ofBits (← int "d").toNat
  let s : St Rest := ⟨raised texts (← int "exc"), ← int "errno", ⟨[], tape⟩⟩
  let n (x : Int) : String := toString x
  let on : Option Int → String | some x => toString x | none => "NULL"
  let fl (x : F64) : String := toString x.bits
  let nanned (x : F64) : String := if x.isNaN then "nan" else fl x
  let info : Option Info → List String
    | none => ["NULL"]
    | some i => [i.implementation, n i.monotonic, n i.adjustable, (i.resolution.map fl).getD "NULL"]
  let pure' (l : List String) : Option (List String × St Rest) := some (l, s)
  let two (r : Two × St Rest) : Option (List String × St Rest) := some ([n r.1.code, on r.1.sec, on r.1.num], r.2)
  let out (r : (Int × Option Int) × St Rest) : List String × St Rest := ([n r.1.1, on r.1.2], r.2)
  let pr (r : (Int × Int) × St Rest) : List String × St Rest := ([n r.1.1, n r.1.2], r.2)
  let tri (r : (Int × Int × Int) × St Rest) : List String × St Rest := ([n r.1.1, n r.1.2.1, n r.1.2.2], r.2)
  let clock (r : Clock × St Rest) : List String × St Rest := ([n r.1.code, on r.1.time] ++ info r.1.info, r.2)
  let one (x : Option Int) : Option (List String × St Rest) := x.map fun x => ([n x], s)
  let r ← match fn with
    | "gcd" => pure (pure' [n (gcd_ a b)])
    | "fracset" => pure (let r := fracSet_ a b; pure' [n r.1, on (r.2.map (·.1)), on (r.2.map (·.2))])
    | "resolution" => pure (pure' [fl (resolution_ a b)])
    | "timetoverflow" => pure (some ([], timeTOverflow_ s))
    | "overflow" => pure (some ([], overflow_ s))
    | "add" => pure ((add_ a b).map fun r => ([n r.1, n r.2], s))
    | "Add" => pure (one (Add_ a b))
    | "mulcheck" => pure (pure' [if mulCheck_ a b then "1" else "0"])
    | "mul" => pure ((mul_ a b).map fun r => ([n r.1, n r.2], s))
    | "Mul" => pure (one (Mul_ a b))
    | "fracmul" => pure (one (fracMul_ a b c))
    | "astimet" => pure (let r := asTimeT_ W () s; some ([n r.1], r.2))
    | "fromtimet" => pure (let r := fromTimeT_ W a s; some ([if r.1.isSome then n a else "NULL"], r.2))
    | "narrow" => pure (let r := narrow_ a; pure' [n r.1, n r.2])
    | "halfeven" => pure (pure' [nanned (halfEven_ d)])
    | "round" => pure (pure' [nanned (round_ d m)])
    | "doubleto" => pure (two (doubleTo_ d c m s))
    | "objectto" => pure (two (objectTo_ W () c m s))
    | "objecttotimet" => pure (some (out (objectToTimeT_ W () m s)))
    | "objecttotimespec" => pure (two (objectToTimespec_ W () m s))
    | "objecttotimeval" => pure (two (objectToTimeval_ W () m s))
    | "fromseconds" => pure (one (fromSeconds_ a))
    | "frommicroseconds" => pure (one (fromMicroseconds_ a))
    | "fromtimespec" => pure ((fromTimespec_ a b r s).map pr)
    | "Fromtimespec" => pure ((FromTimespec_ a b s).map pr)
    | "fromtimeval" => pure ((fromTimeval_ a b r s).map pr)
    | "Fromtimeval" => pure ((FromTimeval_ a b s).map pr)
    | "fromdouble" => pure (some (out (fromDouble_ d m c s)))
    | "fromobject" => pure ((fromObject_ W () m c s).map out)
    | "fromsecondsobject" => pure ((fromSecondsObject_ W () m s).map out)
    | "frommillisecondsobject" => pure ((fromMillisecondsObject_ W () m s).map out)
    | "assecondsdouble" => pure (pure' [fl (asSecondsDouble_ a)])
    | "fromsecondsdouble" => pure (some (out (fromSecondsDouble_ d m s)))
    | "divideup" => pure (one (divideUp_ a c))
    | "divide" => pure (one (divide_ a c m))
    | "divmod" => pure ((divmod_ a c).map fun r => tri (r, s))
    | "asmicroseconds" => pure (one (asMicroseconds_ a m))
    | "asmilliseconds" => pure (one (asMilliseconds_ a m))
    | "timeval" => pure ((timeval_ a m).map fun r => tri (r, s))
    | "timevalstruct" => pure ((timevalStruct_ a m r s).map tri)
    | "astimeval" => pure ((asTimeval_ a m s).map tri)
    | "astimevalclamp" => pure ((asTimevalClamp_ a m s).map pr)
    | "astimevaltimet" => pure ((asTimevalTimeT_ a m s).map fun r => ([n r.1.1, on r.1.2.1, n r.1.2.2], r.2))
    | "timespec" => pure ((timespec_ a r s).map tri)
    | "astimespecclamp" => pure ((asTimespecClamp_ a s).map pr)
    | "astimespec" => pure ((asTimespec_ a s).map tri)
    | "system" => pure ((system_ W i r s).map clock)
    | "time" => pure ((time_ W s).map out)
    | "timeraw" => pure ((timeRaw_ W s).map out)
    | "timewithinfo" => pure ((timeWithInfo_ W i s).map clock)
    | "init" => pure (let r := init_ s; some ([if r.1 then "1" else "0"], r.2))
    | "monotonic" => pure ((monotonic_ W i r s).map clock)
    | "Monotonic" => pure ((Monotonic_ W s).map out)
    | "monotonicraw" => pure ((monotonicRaw_ W s).map out)
    | "monotonicwithinfo" => pure ((monotonicWithInfo_ W i s).map clock)
    | "perfwithinfo" => pure ((perfWithInfo_ W i s).map clock)
    | "perf" => pure ((perf_ W s).map out)
    | "perfraw" => pure ((perfRaw_ W s).map out)
    | "localtime" => pure (some (out (localtime_ W a s)))
    | "gmtime" => pure (some (out (gmtime_ W a s)))
    | "deadlineinit" => pure ((deadlineInit_ W a s).map fun r => ([n r.1], r.2))
    | "deadlineget" => pure ((deadlineGet_ W a s).map fun r => ([n r.1], r.2))
    | _ => throw s!"no function {fn}"
  let said : Option Exc → String
    | none => "NULL"
    | some (.overflow t) => "OverflowError: " ++ t
    | some (.value t) => "ValueError: " ++ t
    | some (.other _ i) => if i = 999 then "MemoryError: " else if 1000 ≤ i then s!"OSError {i - 1000}" else (texts.getD i (false, "")).2
  match r with
  | none => pure (Json.mkObj [("ok", .arr #[.str "undefined"])])
  | some (l, t) =>
    let no := if (fn = "localtime" ∨ fn = "gmtime" ∨ fn = "system" ∨ fn = "monotonic") ∧ t.exc.isNone then n t.errno else ""
    pure (Json.mkObj [("ok", .arr ((l ++ [said t.exc, no] ++ t.rest.log).toArray.map .str))])
end PyLean.CoreLibs.Ptm.Diff
