import PyLean.DiffCore
import PyLean.CoreLibs.Cli.Replay
import PyLean.CoreLibs.UuidMod.Node
import PyLean.CoreLibs.UuidMod.Main

/-! Difftest of Lib/uuid.py, difftest/corelibs_uuid_diff.py. The model has to ask for the calls that CPython made, in the same order, and gets their recorded outcomes. -/

namespace PyLean.CoreLibs.UuidMod

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli PyLean.CoreLibs.Cli.Argparse

/-- The recorded calls that are left, and what went wrong. -/
structure Ext where
  todo : List Json := []
  bad : Option String := none

def items (j : Json) : List Json := (j.getArr?.toOption.getD #[]).toList
def nats (j : Json) : PStr := (items j).map fun x => x.getNat?.toOption.getD 0
def toBytes (j : Json) : Bytes := (nats j).map (·.toUInt8)
def intOf (j : Json) : Int := j.getInt?.toOption.getD 0
def optOf (j : Json) : Option Int := if j.isNull then none else some (intOf j)
def bytesJ (b : Bytes) : Json := toJson (b.map (·.toNat))
def excOf (j : Json) : PyExc := match items j with
  | [c, m] => Replay.mkExc (c.getStr?.toOption.getD "") (m.getStr?.toOption.getD "")
  | _ => .modelFuel
def ask {α : Type} (name : String) (args : List Json) (dec : Json → Option α) : M Ext α := fun s =>
  let stop (m : String) : Except PyExc α × St Ext := (.error .modelFuel, { s with ext := ⟨[], s.ext.bad <|> some m⟩ })
  match s.ext.todo with
  | [] => stop s!"asks for {name} at the end"
  | j :: l => match items j with
    | [n, a, r] =>
      if n == toJson name ∧ a == .arr args.toArray then
        let s := { s with ext := { s.ext with todo := l } }
        match r.getObjVal? "e" with
        | .ok e => (.error (excOf e), s)
        | .error _ => match dec ((r.getObjVal? "v").toOption.getD .null) with
          | some v => (.ok v, s)
          | none => stop "bad answer"
      else stop s!"asks for {name} {(Json.arr args.toArray).compress}, recorded: {j.compress}"
    | _ => stop "bad record"
def bytesN (n : Nat) (j : Json) : Option (BytesN n) := let b := toBytes j; if h : b.length = n then some ⟨b, h⟩ else none
def world (j : Json) : World Ext :=
  let get (k : String) : Json := (j.getObjVal? k).toOption.getD .null
  { timeNs := ask "time_ns" [] (some ∘ intOf)
    urandom := fun n => ask "urandom" [toJson n] (bytesN n)
    getrandbits := fun k => ask "getrandbits" [toJson k] (some ∘ intOf)
    encode := fun s => ask "encode" [toJson s] (some ∘ toBytes)
    md5 := fun b => ask "md5" [bytesJ b] (bytesN 16)
    sha1 := fun b => ask "sha1" [bytesJ b] (bytesN 20)
    timeSafe := if get "safe" == .bool true then some (ask "time_safe" [] fun r => match items r with | [b, v] => some (toBytes b, optOf v) | _ => none) else none
    uuidCreate := if get "create" == .bool true then some (ask "create" [] (some ∘ toBytes)) else none
    stableNode := get "stable" == .bool true
    osGetters := (List.range ((get "getters").getNat?.toOption.getD 0)).map fun i => ask "getter" [toJson i] (some ∘ optOf)
    osName := cs ((get "os").getStr?.toOption.getD "") }
def outJ {α : Type} (f : α → Json) : Py α → Json | .ok a => f a | .error e => Json.mkObj [("e", Replay.excJ e)]
def safeJ (s : Safe) : Json := match s.value with | some n => toJson n | none => .null
def optJ : Option Int → Json | some n => toJson n | none => .null
/-- All that can be asked of a UUID. -/
def describe (cls : PStr) (u : UUID) : Json :=
  let st := getState u
  .arr #[toJson u.int, safeJ u.safe, outJ bytesJ (bytes u), outJ bytesJ (bytesLe u), outJ (toJson ·) (hex u), outJ (toJson ·) (str u), outJ (toJson ·) (urn u), outJ (toJson ·) (repr cls u),
    toJson (fields u), toJson (timeLow u), toJson (timeMid u), toJson (timeHiVersion u), toJson (clockSeqHiVariant u), toJson (clockSeqLow u), toJson (node u),
    toJson (time u), toJson (clockSeq u), toJson (variant u).text, optJ (version u), toJson (hash u), toJson (toInt u),
    outJ (fun _ => .null) (setAttr u "x"), .arr #[optJ st.int, match st.safe with | some v => .arr #[optJ v] | none => .null]]
def finishG {α : Type} (f : α → Json) (vars : Bool) (r : Except PyExc α × St Ext) : Json :=
  match r.2.ext.bad, r.2.ext.todo with
  | some b, _ => toJson b
  | none, t :: _ => toJson s!"does not ask for {t.compress}"
  | none, [] => .arr #[outJ f r.1, if vars then .arr #[optJ r.2.node, optJ r.2.last1, optJ r.2.last6, optJ r.2.last7, toJson r.2.counter7] else .null]
def ok (j : Json) : Json := Json.mkObj [("ok", j)]
def ofPy (r : Py Json) : Json := match r with | .ok a => ok a | .error e => Json.mkObj [("exc", e.className), ("msg", e.message)]

/-- The process is a number. -/
def sys (j : Json) : Sys Ext Int :=
  let get (k : String) : Json := (j.getObjVal? k).toOption.getD .null
  { environ := ask "environ" [] fun r => some ((items r).map fun p => (nats (items p)[0]!, nats (items p)[1]!))
    defpath := nats (get "defpath")
    pathsep := (get "pathsep").getNat?.toOption.getD 0
    which := fun c p => ask "which" [toJson c, toJson p] fun r => some (if r.isNull then none else some (nats r))
    popen := fun c e => ask "popen" [toJson c, toJson (e.map fun p => [p.1, p.2])] fun r => some (if r.isNull then none else some (intOf r))
    communicate := fun h => ask "communicate" [toJson h] (some ∘ nats)
    isOs := fun e => e.className ∈ ["OSError", "FileNotFoundError", "PermissionError"]
    isSub := fun e => e.className ∈ ["SubprocessError", "TimeoutExpired"]
    hasGethostbyname := get "hasip" == .bool true
    gethostname := ask "hostname" [] (some ∘ nats)
    gethostbyname := fun h => ask "ip" [toJson h] (some ∘ nats)
    fsencode := fun h => ask "fsencode" [toJson h] (some ∘ nats)
    delim := (get "delim").getNat?.toOption.getD 0
    short := get "short" == .bool true }
def idxOf (k : String) (n : Int) : Int → Int := if k = "const" then fun _ => n else (· + n)

def handler : Handler := fun fn j =>
  let get (k : String) : Json := (j.getObjVal? k).toOption.getD .null
  let safe : Safe := match Safe.of (optOf (get "is_safe")) with | .ok s => s | .error _ => .unknown
  let barg (k : String) : Option BArg := let v := get k
    if v.isNull then none else match v.getObjVal? "len" with
      | .ok n => some (.other (.ok (n.getNat?.toOption.getD 0)) (.ok (((v.getObjVal? "repr").toOption.bind (·.getStr?.toOption)).getD "")))
      | .error _ => some (.bytes (toBytes v))
  match fn with
  | "init" => some do
    let a : Args := {
      hex := if (get "hex").isNull then none else some (nats (get "hex")), bytes := barg "bytes", bytesLe := barg "bytes_le"
      fields := if (get "fields").isNull then none else some ((items (get "fields")).map intOf), int := optOf (get "int"), version := optOf (get "version"), safe }
    return ofPy ((init a).map (describe (nats (get "cls"))))
  | "from_int" => some do return ofPy ((fromInt (intOf (get "int"))).map (describe (nats (get "cls"))))
  | "setstate" => some do
    let s : State := { int := optOf (get "int"), safe := match items (get "safe") with | [v] => some (optOf v) | _ => none }
    let (r, i, sf) := setState s (none, none)
    return ok (.arr #[outJ (fun _ => .null) r, optJ i, match sf with | some s => .arr #[safeJ s] | none => .null,
      match r, i, sf with | .ok _, some n, some s => describe (nats (get "cls")) ⟨n, s⟩ | _, _, _ => .null])
  | "compare" => some do
    let u : UUID := ⟨intOf (get "a"), .safe⟩
    let o : Option UUID := (optOf (get "b")).map fun n => ⟨n, .notSafe⟩
    return ok (toJson ([eq, lt, gt, le, ge].map fun f => f u o))
  | "calls" => some do
    let W := world j
    let st := (items (get "vars")).map optOf
    let s0 : St Ext := { node := st[0]!, last1 := st[1]!, last6 := st[2]!, last7 := st[3]!, counter7 := (st[4]!).getD 0, ext := {} }
    let D := describe (cs "UUID")
    let (_, out) := (items (get "calls")).foldl (fun (acc : St Ext × List Json) c =>
      let s : St Ext := { acc.1 with ext := { todo := items (items c)[2]! } }
      let a := (items (items c)[1]!)
      let o (i : Nat) : Option Int := optOf (a.getD i .null)
      let ns : UUID := ⟨(o 0).getD 0, .unknown⟩
      let nm : Name := match (a.getD 1 .null).getObjVal? "s" with | .ok s => .str (nats s) | .error _ => .bytes (toBytes (a.getD 1 .null))
      let I (n : Int) : Json := toJson n
      let run {α : Type} (f : α → Json) (m : M Ext α) : St Ext × List Json := let r := m s; (r.2, finishG f true r :: acc.2)
      match ((items c)[0]!).getStr?.toOption.getD "" with
      | "uuid1" => run D (uuid1 W (o 0) (o 1))
      | "uuid3" => run D (uuid3 W ns nm)
      | "uuid4" => run D (uuid4 W)
      | "uuid5" => run D (uuid5 W ns nm)
      | "uuid6" => run D (uuid6 W (o 0) (o 1))
      | "uuid7" => run D (uuid7 W)
      | "uuid8" => run D (uuid8 W (o 0) (o 1) (o 2))
      | "getnode" => run I (getnode W)
      | "_random_getnode" => run I (randomGetnode W)
      | "_unix_getnode" => run optJ (unixGetnode W)
      | "_windll_getnode" => run optJ (windllGetnode W)
      | "_uuid7_get_counter_and_tail" => run (fun p : Nat × Nat => toJson [p.1, p.2]) (counterAndTail W)
      | n => (s, toJson n :: acc.2)) (s0, [])
    return ok (.arr out.reverse.toArray)
  | "search" => some do
    let Y := sys j
    let s : St Ext := { ext := { todo := items (get "trace") } }
    let a := items (get "args")
    let P (i : Nat) : PStr := nats (a.getD i .null)
    let m : M Ext (Option Int) := match (get "name").getStr?.toOption.getD "" with
      | "near" => findNear Y (P 0) (P 1) ((items (a.getD 2 .null)).map nats) (idxOf ((a.getD 3 .null).getStr?.toOption.getD "") (intOf (a.getD 4 .null)))
      | "under" => findUnder Y (P 0) (P 1) (P 2)
      | "_ifconfig_getnode" => ifconfigGetnode Y
      | "_ip_getnode" => ipGetnode Y
      | "_arp_getnode" => arpGetnode Y
      | "_lanscan_getnode" => lanscanGetnode Y
      | _ => netstatGetnode Y
    return ok (finishG optJ false (m s))
  | "stdout" => some do
    let a := items (get "args")
    return ok (finishG (fun o : Option PStr => match o with | some b => toJson b | none => .null) false
      (getStdout (sys j) (nats (a.headD .null)) (a.tail.map nats) { ext := { todo := items (get "trace") } }))
  | "mac" => some do
    let Y := sys j
    return ok (match parseMac Y (nats (get "word")) with | some m => .arr #[toJson m, toJson (isUniversal m)] | none => .null)
  | "main" => some do
    Replay.result (fun _ => Json.null) j (mainX (Replay.cliR j) fun f a => Replay.askV "gen" [toJson f, match a with | some (u, n) => .arr #[toJson u.int, toJson n] | none => .null])
  | "parser" => some do return Replay.parserJ uuidParser
  | _ => none
end PyLean.CoreLibs.UuidMod
