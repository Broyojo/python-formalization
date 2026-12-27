import PyLean.CoreLibs.UuidMod.ObjRows

/-!
The generators of Lib/uuid.py, :645-932, and `getnode`, CPython 3.15.2, over an arbitrary world: the clock, the random numbers, the hash functions and the functions of `_uuid` are any
functions of the state, which may raise and change the variables of the module.
-/

namespace PyLean.CoreLibs.UuidMod

open PyLean PyLean.CoreLibs.Cli

/-- The variables of the module, and all else. -/
structure St (ω : Type) where
  node : Option Int := none
  last1 : Option Int := none
  last6 : Option Int := none
  last7 : Option Int := none
  counter7 : Int := 0
  ext : ω
  deriving DecidableEq, Repr
abbrev M (ω : Type) := XM PyExc (St ω)
/-- `n` bytes. -/
abbrev BytesN (n : Nat) := { b : Bytes // b.length = n }

structure World (ω : Type) where
  /-- `time.time_ns()`. -/
  timeNs : M ω Int
  /-- `os.urandom(n)`. -/
  urandom : (n : Nat) → M ω (BytesN n)
  /-- `random.getrandbits(k)`, with the import before it. -/
  getrandbits : Nat → M ω Int
  /-- `bytes(s, "utf-8")`. -/
  encode : PStr → M ω Bytes
  /-- `hashlib.md5(b, usedforsecurity=False).digest()`, `hashlib.sha1`, with the import before them. -/
  md5 : Bytes → M ω (BytesN 16)
  sha1 : Bytes → M ω (BytesN 20)
  /-- `_generate_time_safe` and `_UuidCreate`, which may be None, and `_has_stable_extractable_node`. -/
  timeSafe : Option (M ω (Bytes × Option Int))
  uuidCreate : Option (M ω Bytes)
  stableNode : Bool
  /-- The functions of `_OS_GETTERS`. -/
  osGetters : List (M ω (Option Int))
  /-- `os.name`, when the module was imported. -/
  osName : PStr

section
variable {ω : Type} (W : World ω)
def lift {α : Type} (r : Py α) : M ω α := fun s => (r, s)

/-! ### `getnode` -/

/-- :645-649, :651-655. -/
def unixGetnode : M ω (Option Int) :=
  match W.timeSafe with
  | some f => if W.stableNode then do let r ← f; let u ← lift (init { bytes := some (.bytes r.1) }); return some (node u) else return none
  | none => return none
def windllGetnode : M ω (Option Int) :=
  match W.uuidCreate with
  | some f => if W.stableNode then do let r ← f; let u ← lift (init { bytesLe := some (.bytes r) }); return some (node u) else return none
  | none => return none
/-- :657-672. -/
def randomGetnode : M ω Int := do let b ← W.urandom 6; return ((fromBytes b.1 ||| (1 <<< 40) : Nat) : Int)
/-- `_GETTERS + [_random_getnode]`, :693-698. -/
def getters : List (M ω (Option Int)) :=
  (if W.osName = cs "posix" then [unixGetnode W] else if W.osName = cs "nt" then [windllGetnode W] else []) ++ W.osGetters ++ [do let n ← randomGetnode W; return some n]
/-- The loop of :714-721. An exception of any class goes on with the next one; `_node` keeps every value that was given. -/
def tryGetters : List (M ω (Option Int)) → M ω Int
  | [] => fun s => (.error (.assertionError ("_random_getnode() returned invalid value: " ++ showOpt s.node)), s)
  | g :: l => fun s => match g s with
    | (.error _, s) => tryGetters l s
    | (.ok v, s) =>
      let s := { s with node := v }
      match v with
      | some n => if 0 ≤ n ∧ n < 2 ^ 48 then (.ok n, s) else tryGetters l s
      | none => tryGetters l s
/-- :702-721. -/
def getnode : M ω Int := fun s => match s.node with
  | some n => (.ok n, s)
  | none => tryGetters (getters W) s

/-! ### The versions -/

/-- 100 ns from 1582-10-15 to 1970-01-01. -/
def epoch : Int := 0x01b21dd213814000
def getOr (o : Option Int) (m : M ω Int) : M ω Int := match o with | some v => pure v | none => m
/-- :747-750 and :810-813: not before the last one. -/
def tick1 (ns : Int) : M ω Int := fun s =>
  let t := ns / 100 + epoch
  let t := match s.last1 with | some l => if t ≤ l then l + 1 else t | none => t
  (.ok t, { s with last1 := some t })
def tick6 (ns : Int) : M ω Int := fun s =>
  let t := ns / 100 + epoch
  let t := match s.last6 with | some l => if t ≤ l then l + 1 else t | none => t
  (.ok t, { s with last6 := some t })
/-- :726-762. -/
def uuid1 (node clockSeq : Option Int) : M ω UUID :=
  match W.timeSafe, node, clockSeq with
  | some f, none, none => do
    let r ← f
    lift (init { bytes := some (.bytes r.1), safe := match Safe.of r.2 with | .ok s => s | .error _ => .unknown })
  | _, _, _ => do
    let ns ← W.timeNs
    let t ← tick1 ns
    let c ← getOr clockSeq (W.getrandbits 14)
    let low := band t 0xffffffff
    let mid := band (t >>> 32) 0xffff
    let hi := band (t >>> 48) 0x0fff
    let cl := band c 0xff
    let chv := band (c >>> 8) 0x3f
    let n ← getOr node (getnode W)
    lift (init { fields := some [low, mid, hi, chv, cl, n], version := some 1 })
/-- A name: a str is encoded, anything else has to be bytes. -/
inductive Name where | str (s : PStr) | bytes (b : Bytes)
def nameBytes : Name → M ω Bytes | .str s => W.encode s | .bytes b => pure b
/-- :764-773 and :782-791. -/
def uuid3 (ns : UUID) (name : Name) : M ω UUID := do
  let name ← nameBytes W name
  let b ← lift (bytes ns)
  let h ← W.md5 (b ++ name)
  lift (fromInt ((andNot (fromBytes h.1) clearFlags ||| flags 3 : Nat) : Int))
def uuid5 (ns : UUID) (name : Name) : M ω UUID := do
  let name ← nameBytes W name
  let b ← lift (bytes ns)
  let h ← W.sha1 (b ++ name)
  lift (fromInt ((andNot (fromBytes (h.1.take 16)) clearFlags ||| flags 5 : Nat) : Int))
/-- :775-780. -/
def uuid4 : M ω UUID := do
  let b ← W.urandom 16
  lift (fromInt ((andNot (fromBytes b.1) clearFlags ||| flags 4 : Nat) : Int))
/-- :796-830. -/
def uuid6 (node clockSeq : Option Int) : M ω UUID := do
  let ns ← W.timeNs
  let t ← tick6 ns
  let c ← getOr clockSeq (W.getrandbits 14)
  let hm := band (t >>> 12) 0xffffffffffff
  let lo := band t 0x0fff
  let cs := band c 0x3fff
  let n ← getOr node (getnode W)
  lift (fromInt ((((((hm <<< 80) ||| (lo <<< 64)) ||| (cs <<< 48)) ||| band n 0xffffffffffff) ||| flags 6 : Nat) : Int))
/-- :836-842. -/
def counterAndTail : M ω (Nat × Nat) := do
  let b ← W.urandom 10
  let r := fromBytes b.1
  return ((r >>> 32) &&& 0x1ffffffffff, r &&& 0xffffffff)
/-- A new counter for this millisecond, :870 and :879. -/
def next7 (ms : Int) : M ω (Int × Int × Int) := do let p ← counterAndTail W; return (ms, (p.1 : Int), (p.2 : Int))
/-- The clock has not moved on, :872-882. -/
def same7 (ms last : Int) : M ω (Int × Int × Int) := fun s =>
  let ms := if ms < last then last + 1 else ms
  let c := s.counter7 + 1
  if c > 0x3ffffffffff then next7 W (ms + 1) s
  else (do let b ← W.urandom 4; return (ms, c, (fromBytes b.1 : Int)) : M ω _) s
def choose7 (ms : Int) : M ω (Int × Int × Int) := fun s => match s.last7 with
  | none => next7 W ms s
  | some l => if ms > l then next7 W ms s else same7 W ms l s
/-- :903-905. -/
def set7 (ms c : Int) : M ω Unit := fun s => (.ok (), { s with last7 := some ms, counter7 := c })
/-- :845-906. -/
def uuid7 : M ω UUID := do
  let ns ← W.timeNs
  let ms := ns / 1000000
  let (ms, counter, tail) ← choose7 W ms
  let ts := band ms 0xffffffffffff
  let hi := band (counter >>> 30) 0x0fff
  let lo := band counter 0x3fffffff
  let tail := band tail 0xffffffff
  let u ← lift (fromInt (((((ts <<< 80) ||| (hi <<< 64)) ||| (lo <<< 32)) ||| tail ||| flags 7 : Nat) : Int))
  set7 ms counter
  return u
/-- :909-932. -/
def uuid8 (a b c : Option Int) : M ω UUID := do
  let a ← getOr a (W.getrandbits 48)
  let b ← getOr b (W.getrandbits 12)
  let c ← getOr c (W.getrandbits 62)
  lift (fromInt ((((band a 0xffffffffffff <<< 80) ||| (band b 0xfff <<< 64)) ||| band c 0x3fffffffffffffff ||| flags 8 : Nat) : Int))
end
end PyLean.CoreLibs.UuidMod
