import PyLean.TypeObj.FloatOps
import PyLean.LongObj.FromString

/-!
The abstract object protocols: rich comparison, truth, hashing, repr/str
(`Objects/object.c`), numbers, sequences, mappings, iteration, `isinstance`
(`Objects/abstract.c`), and the `slot_*` dispatchers behind them
(`Objects/typeobject.c:10643-11344`).

Each `call*` function applies the C function stored in a slot. The builtin value types
(`int`, `str`, `tuple`, `list`, `dict`) have just enough of their C slots to exercise the
protocols; the full semantics of those types belongs to the `LongObj`, `UnicodeObj`,
`Sequences` and `DictSet` modules.
-/

namespace PyLean.TypeObj

/-- Loop bound for iteration. A model limit, not a Python one. -/
def iterFuel : Nat := 100000

/-! ## Truth and comparison -/

/-- `PyObject_RichCompareBool`, `Objects/object.c:1122`. -/
def richCompareBool (rt : Rt) (v w : Val) (op : CmpOp) : M Bool := do
  if v.is w then
    if op == .eq then return true
    else if op == .ne then return false
  let res ← rt.richCompare v w op
  match res with
  | .bool b => pure b
  | r => rt.isTrue r

/-- `Py_RETURN_RICHCOMPARE(a, b, op)` on integers. -/
def cmpInt (a b : Int) : CmpOp → Bool
  | .lt => a < b | .le => a ≤ b | .eq => a = b | .ne => a ≠ b | .gt => a > b | .ge => a ≥ b

/-- The shared loop of `list_richcompare_impl` (`Objects/listobject.c:3459`) and
`tuple_richcompare` (`Objects/tupleobject.c:738`) after the length shortcut: find the
first index whose items are not equal. `none` means one sequence ran out. -/
def firstDiff (rt : Rt) : List Val → List Val → M (Option (Val × Val))
  | [], _ | _, [] => pure none
  | a :: as, b :: bs => do
    if a.is b then firstDiff rt as bs
    else
      let k ← richCompareBool rt a b .eq
      if k then firstDiff rt as bs else pure (some (a, b))

/-- `tuple_richcompare`, `Objects/tupleobject.c:738`, given both item lists. -/
def seqRichcompare (rt : Rt) (vs ws : List Val) (op : CmpOp) : M Val := do
  match ← firstDiff rt vs ws with
  | none => pure (.bool (cmpInt vs.length ws.length op))
  | some (a, b) =>
    if op == .eq then pure (.bool false)
    else if op == .ne then pure (.bool true)
    else rt.richCompare a b op

/-- `list_richcompare_impl`, `Objects/listobject.c:3459`: adds the length shortcut. -/
def listRichcompare (rt : Rt) (vs ws : List Val) (op : CmpOp) : M Val :=
  if vs.length != ws.length && (op == .eq || op == .ne) then
    pure (.bool (op == .ne))
  else seqRichcompare rt vs ws op

/-- Lexicographic order of code points, `PyUnicode_Compare`. -/
def strCompare : List Char → List Char → Int
  | [], [] => 0
  | [], _ => -1
  | _, [] => 1
  | a :: as, b :: bs =>
    if a.toNat < b.toNat then -1 else if b.toNat < a.toNat then 1 else strCompare as bs

/-- The value has one object in CPython 3.15.2, so equal values are the same object: `None`,
`NotImplemented`, `Ellipsis`, the bools, the small ints `-5..256` (`_PyLong_SMALL_INTS`), the empty
string and the one-character Latin-1 strings (`_Py_LATIN1_CHR`), the empty tuple, and heap objects
(by address). -/
def identityDetermined : Val → Bool
  | .obj _ | .none | .notImpl | .ellipsis | .bool _ => true
  | .int i => decide (-5 ≤ i) && decide (i ≤ 256)
  | .str s => decide (s.toList.length ≤ 1) && s.toList.all (fun c => decide (c.toNat < 256))
  | .tuple [] => true
  | _ => false

/-- `self == other` on `PyObject *`, where the model knows it. Different values are different
objects (`Val.is` is implied by identity). Equal values of a kind without a unique object (a big
`int`, a `float`, a longer `str`, a non-empty tuple) may or may not be one object in CPython:
`object.__eq__(int('1'*30), int('1'*30))` is `NotImplemented` there, while `x = 10**30;
object.__eq__(x, x)` is `True`. The model does not track that identity, so it answers `none`. -/
def identityKnown (v w : Val) : Option Bool :=
  if !v.is w then some false else if identityDetermined v then some true else none

/-- `object_richcompare`, `Objects/typeobject.c:7577-7618`, for the cases that do not recurse
into the slot. `eqSlot` is `tp_richcompare(self, other, Py_EQ)` of the type of `self`, and is
`NotImplemented` when that slot is NULL (`:7593-7596`, `callRichcompare`). `Py_EQ` compares
pointers (`:7587`); where the model cannot tell (`identityKnown`), it stops (`gap%`). -/
def objectRichcompare (rt : Rt) (eqSlot : M Val) (self other : Val) (op : CmpOp) : M Val :=
  match op with
  | .eq =>
    match identityKnown self other with
    | some true => pure (.bool true)
    | some false => pure .notImpl
    | none => gap%
  | .ne => do
    let res ← eqSlot
    match res with
    | .notImpl => pure .notImpl
    | r =>
      let ok ← rt.isTrue r
      pure (.bool (!ok))
  | _ => pure .notImpl

/-- `slot_tp_richcompare`, `Objects/typeobject.c:11172`. -/
def slotTpRichcompare (rt : Rt) (self other : Val) (op : CmpOp) : M Val := do
  match ← maybeCallSpecial rt self op.dunder [other] false with
  | .res r => pure r
  | _ => pure .notImpl

/-- `method_richcompare`, `Objects/classobject.c:225`. -/
def methodRichcompare (rt : Rt) (self other : Val) (op : CmpOp) : M Val := do
  let w ← getW
  match op, payloadOf w self, payloadOf w other with
  | .eq, some (.bound f1 s1), some (.bound f2 s2)
  | .ne, some (.bound f1 s1), some (.bound f2 s2) =>
    let eq ← richCompareBool rt f1 f2 .eq
    let eq := eq && s1.is s2
    pure (.bool (if op == .eq then eq else !eq))
  | _, _, _ => pure .notImpl

/-- `Py_RETURN_RICHCOMPARE` result for `long_richcompare`, `Objects/longobject.c:3626`. -/
def longRichcompare (w : World) (a b : Val) (op : CmpOp) : Val :=
  match intOf w a, intOf w b with
  | some x, some y => .bool (cmpInt x y op)
  | _, _ => .notImpl

/-- `PyUnicode_RichCompare`, `Objects/unicodeobject.c:11263`. -/
def unicodeRichcompare (w : World) (a b : Val) (op : CmpOp) : Val :=
  match strOf w a, strOf w b with
  | some x, some y => .bool (cmpInt (strCompare x.toList y.toList) 0 op)
  | _, _ => .notImpl

/-- `do_lookup(mp, dk, key, hash, compare_generic)`, `Objects/dictobject.c:1082-1123`, from slot
`i` with `perturb`, on the keys object `ver` that the lookup started on. At each slot: an entry
index goes to `compare_generic` (`:1182-1207`): the identical key matches; an entry of equal
`me_hash` runs `PyObject_RichCompareBool(startkey, key, Py_EQ)`, whose error propagates
(`DKIX_ERROR`), and afterwards the match counts only if `dk == mp->ma_keys && ep->me_key ==
startkey`, else the lookup restarts (`DKIX_KEY_CHANGED`, `none` here); `DKIX_EMPTY` ends the
lookup, absent (`some none`); `DKIX_DUMMY` and a different hash go on along the probe sequence.
The table is read again at each slot: the comparison may have changed it in place. `some (some
j)` is the found entry as its position among the live entries. An index with no live entry
behind it, which no table of the model has (deletion leaves `DKIX_DUMMY`), is passed over.

`unicodekeys_lookup_generic` (`compare_unicode_generic`, `:1126-1153`) has no identity test,
which cannot matter (its key is not an exact `str`, every stored key is), and
`unicodekeys_lookup_unicode` (`:1161-1179`) compares two exact strs without running Python code,
which the `str` comparison of the model does not either. -/
def doLookup (rt : Rt) (a : Addr) (key : Val) (hash : Int) (ver : Nat) :
    Nat → Nat → Nat → M (Option (Option Nat))
  | 0, _, _ => raise .fuel
  | fuel + 1, i, perturb => do
    let w ← getW
    let t := dictKeysOf w a
    let ix := t.slot i
    let (i', p') := probeNext t.log2 i perturb
    if ix ≥ 0 then
      match (dictEntries w a)[t.livePos ix.toNat]? with
      | none => doLookup rt a key hash ver fuel i' p'
      | some (k, _) =>
        if k.is key then pure (some (some (t.livePos ix.toNat)))
        else if storedHash w a k == hash then
          let cmp ← richCompareBool rt k key .eq
          let w ← getW
          let t' := dictKeysOf w a
          if t'.ver == ver && t'.live.getD ix.toNat false then
            if cmp then pure (some (some (t'.livePos ix.toNat)))
            else doLookup rt a key hash ver fuel i' p'
          else pure none
        else doLookup rt a key hash ver fuel i' p'
    else if ix == -1 then pure (some none)
    else doLookup rt a key hash ver fuel i' p'

/-- `_Py_dict_lookup`, `Objects/dictobject.c:1328-1390`: start on the current keys object at slot
`hash & mask` (`start:`), and start again after `DKIX_KEY_CHANGED`. `some j` is the found entry,
as its position among the live entries. -/
def dictProbe (rt : Rt) (a : Addr) (key : Val) (hash : Int) : Nat → M (Option Nat)
  | 0 => raise .fuel
  | fuel + 1 => do
    let t := dictKeysOf (← getW) a
    match ← doLookup rt a key hash t.ver iterFuel (hashBits hash % t.size) (hashBits hash) with
    | some r => pure r
    | none => dictProbe rt a key hash fuel

/-- The loop of `dict_equal_lock_held`, `Objects/dictobject.c:4632-4676`: for each entry index `i`
of `a`'s current keys object (deleted entries skipped), look its key up in `b` with the stored
hash, then compare `aval` with `bval`. Both dicts are read again each time, because the
comparisons can change them. -/
def dictEqualLoop (rt : Rt) (a b : Addr) : Nat → Nat → M Bool
  | 0, _ => raise .fuel
  | fuel + 1, i => do
    let w ← getW
    let ta := dictKeysOf w a
    if i ≥ ta.nentries then pure true
    else if !(ta.live.getD i false) then dictEqualLoop rt a b fuel (i + 1)
    else
    match (dictEntries w a)[ta.livePos i]? with
    | none => pure true
    | some (k, aval) =>
      match ← dictProbe rt b k (storedHash w a k) iterFuel with
      | none => pure false
      | some j =>
        let w ← getW
        match (dictEntries w b)[j]? with
        | none => pure false
        | some (_, bval) =>
          if ← richCompareBool rt aval bval .eq then dictEqualLoop rt a b fuel (i + 1)
          else pure false

/-- `dict_richcompare`, `Objects/dictobject.c:4695`. -/
def dictRichcompare (rt : Rt) (a b : Addr) (op : CmpOp) : M Val := do
  if op == .eq || op == .ne then
    let w ← getW
    let eq ← if (dictEntries w a).length != (dictEntries w b).length then pure false
      else dictEqualLoop rt a b iterFuel 0
    pure (.bool (if op == .eq then eq else !eq))
  else pure .notImpl

/-- `pp->mapping` of a `mappingproxy`. The proxy of a class has no dict object in this model, so
`tp_dict` is read out as one at each use, which is when C reads it. -/
def proxyMapping (self : Val) : M Val := do
  let w ← getW
  match payloadOf w self with
  | some (.proxy m) => pure m
  | some (.typeDictProxy t) =>
    alloc B.dict (.dict ((tdata w t).dict.map fun (k, v) => (Val.str k, v)))
  | _ => gap%

/-- A `tp_richcompare` that never reaches back into `object_richcompare` with `Py_NE`. -/
def callRichcompareEq (rt : Rt) (f : SlotFn) (a b : Val) (op : CmpOp) : M Val := do
  let w ← getW
  match f with
  | .generic => slotTpRichcompare rt a b op
  | .c .object | .c .none => objectRichcompare rt (pure .notImpl) a b op
  | .c .int | .c .bool => pure (longRichcompare w a b op)
  | .c .str => pure (unicodeRichcompare w a b op)
  | .c .tuple =>
    match tupleOf w a, tupleOf w b with
    | some x, some y => seqRichcompare rt x y op
    | _, _ => pure .notImpl
  | .c .list =>
    match listOf w a, listOf w b with
    | some x, some y => listRichcompare rt x y op
    | _, _ => pure .notImpl
  | .c .method => methodRichcompare rt a b op
  | .c .mappingproxy =>
    -- `mappingproxy_richcompare`, `Objects/descrobject.c:1233`: an exact `dict` is only handed to
    -- what cannot keep it, and anything else gets a copy.
    if op == .eq || op == .ne then
      let m ← proxyMapping a
      let w ← getW
      if typeOf w m == B.dict &&
          !(typeOf w b == B.dict || typeOf w b == B.frozendict || typeOf w b == B.mappingproxy) then
        let c ← allocCell (.val { (w.objAt (match m with
          | .obj x => x
          | _ => 0)) with cls := B.dict, dict := none, slotVals := [] })
        rt.richCompare (.obj c) b op
      else rt.richCompare m b op
    else pure .notImpl
  | .c .dict | .c .frozendict =>
    match a, b, anyDictOf w a, anyDictOf w b with
    | .obj x, .obj y, some _, some _ => dictRichcompare rt x y op
    | _, _, _, _ => pure .notImpl
  | .c .float =>
    -- `float_richcompare`, `Objects/floatobject.c:406`, with its exact comparison of an int.
    match floatOf w a with
    | some x =>
      let bop : Binary64.CmpOp := match op with
        | .lt => .lt
        | .le => .le
        | .eq => .eq
        | .ne => .ne
        | .gt => .gt
        | .ge => .ge
      match Binary64.float_richcompare x (floatObj w b) bop with
      | some r => pure (.bool r)
      | none => pure .notImpl
    | none => pure .notImpl
  | .c .builtinFn =>
    -- `meth_richcompare`, `Objects/methodobject.c:318`.
    match op, payloadOf w a, payloadOf w b with
    | .eq, some (.builtin f s1), some (.builtin g s2)
    | .ne, some (.builtin f s1), some (.builtin g s2) =>
      let same := (match s1, s2 with
        | some x, some y => x.is y
        | none, none => true
        | _, _ => false) && f == g
      pure (.bool (if op == .eq then same else !same))
    | _, _, _ => pure .notImpl
  | .c .methodWrapper =>
    -- `wrapper_richcompare`, `Objects/descrobject.c:1344`.
    match op, payloadOf w a, payloadOf w b with
    | .eq, some (.methodWrapper d1 s1), some (.methodWrapper d2 s2)
    | .ne, some (.methodWrapper d1 s1), some (.methodWrapper d2 s2) =>
      let same := d1.is d2 && s1.is s2
      pure (.bool (if op == .eq then same else !same))
    | _, _, _ => pure .notImpl
  | _ => gap%

/-- Call the `tp_richcompare` function `f`. `object_richcompare` with `Py_NE` calls
`Py_TYPE(self)->tp_richcompare(self, other, Py_EQ)`. -/
def callRichcompare (rt : Rt) (f : SlotFn) (a b : Val) (op : CmpOp) : M Val := do
  match f with
  | .c .object | .c .none =>
    let eqSlot : M Val := do
      let w ← getW
      match slotOf w (typeOf w a) .tp_richcompare with
      | none => pure .notImpl
      | some g => callRichcompareEq rt g a b .eq
    objectRichcompare rt eqSlot a b op
  | _ => callRichcompareEq rt f a b op

/-- `do_richcompare`, `Objects/object.c:1049`. -/
def doRichcompare (rt : Rt) (v w' : Val) (op : CmpOp) : M Val := do
  let w ← getW
  let tv := typeOf w v
  let tw := typeOf w w'
  let (checked, r1) ←
    if tv != tw && isSubtype w tw tv then
      match slotOf w tw .tp_richcompare with
      | some f => do
        let r ← callRichcompare rt f w' v op.swapped
        pure (true, r)
      | none => pure (false, Val.notImpl)
    else pure (false, Val.notImpl)
  match r1 with
  | .notImpl =>
    let w ← getW
    let r2 ← match slotOf w (typeOf w v) .tp_richcompare with
      | some f => callRichcompare rt f v w' op
      | none => pure Val.notImpl
    match r2 with
    | .notImpl =>
      let w ← getW
      let r3 ←
        if !checked then
          match slotOf w (typeOf w w') .tp_richcompare with
          | some f => callRichcompare rt f w' v op.swapped
          | none => pure Val.notImpl
        else pure Val.notImpl
      match r3 with
      | .notImpl =>
        let w ← getW
        match op with
        | .eq => pure (.bool (v.is w'))
        | .ne => pure (.bool (!v.is w'))
        | _ =>
          typeErr s!"'{op.str}' not supported between instances of '{trunc 100 (typeName w v)}' and '{trunc 100 (typeName w w')}'"
      | r => pure r
    | r => pure r
  | r => pure r

/-- `PyObject_Hash` failure, `PyObject_HashNotImplemented`, `Objects/object.c:1151`. -/
def hashNotImplemented {α : Type} (v : Val) : M α := do
  let w ← getW
  typeErr s!"unhashable type: '{trunc 200 (typeName w v)}'"

/-- `_PyHASH_MODULUS`, 2^61 - 1. -/
def hashModulus : Nat := 2 ^ 61 - 1

/-- `long_hash`, `Objects/longobject.c`. -/
def longHash (i : Int) : Int :=
  let h := (i.natAbs % hashModulus : Nat)
  let r : Int := if i < 0 then -(h : Int) else h
  if r == -1 then -2 else r

/-- The transformation of `slot_tp_hash`, `Objects/typeobject.c:11026-11036`. -/
def hashOfInt (i : Int) : Int :=
  let h := if inSsize i then i else longHash i
  if h == -1 then -2 else h

/-- `slot_tp_hash`, `Objects/typeobject.c:11004`. -/
def slotTpHash (rt : Rt) (self : Val) : M Int := do
  let m ← maybeCallSpecial rt self "__hash__" [] true
  match m with
  | .isNone | .missing => hashNotImplemented self
  | .res res =>
    let w ← getW
    match intOf w res with
    | none => typeErr "__hash__ method should return an integer"
    | some i => pure (hashOfInt i)

/-- The loop of `tuple_hash`, `Objects/tupleobject.c:392-401`, over 64-bit unsigned values. -/
def tupleHashLoop (rt : Rt) (acc : Nat) : List Val → M Nat
  | [] => pure acc
  | x :: xs => do
    let h ← rt.hash x
    let lane := (h % 2 ^ 64).toNat
    let acc := (acc + lane * 14029467366897019727) % 2 ^ 64
    let acc := ((acc <<< 31) % 2 ^ 64) ||| (acc >>> 33)
    tupleHashLoop rt ((acc * 11400714785074694791) % 2 ^ 64) xs

/-- `tuple_hash`, `Objects/tupleobject.c:372`. -/
def tupleHash (rt : Rt) (xs : List Val) : M Int := do
  let acc : Nat ← tupleHashLoop rt 2870177450012600261 xs
  let acc : Nat := (acc + (xs.length ^^^ (2870177450012600261 ^^^ 3527539))) % 2 ^ 64
  let acc : Nat := if acc == 2 ^ 64 - 1 then 1546275796 else acc
  pure (if acc ≥ 2 ^ 63 then (acc : Int) - 2 ^ 64 else (acc : Int))

/-- `PyObject_GenericHash`: a hash of the address. Values without identity in the model share one,
so that `a.is b` implies equal hashes. -/
def genericHash : Val → Int
  | .obj a => a
  | _ => 0

/-- The tail of `method_hash`, `meth_hash` and `wrapper_hash`: `x ^ y` on `Py_hash_t`, with `-1`
kept for errors. -/
def hashMix (x y : Int) : Int :=
  let r : Nat := (x % 2 ^ 64).toNat ^^^ (y % 2 ^ 64).toNat
  let s : Int := if r ≥ 2 ^ 63 then (r : Int) - 2 ^ 64 else r
  if s == -1 then -2 else s

/-- Call the `tp_hash` function `f`. -/
def callHash (rt : Rt) (f : SlotFn) (v : Val) : M Int := do
  let w ← getW
  match f with
  | .hashNotImpl => hashNotImplemented v
  | .generic => slotTpHash rt v
  | .c .int | .c .bool => pure (longHash ((intOf w v).getD 0))
  | .c .none => pure 0xfca86420
  | .c .object | .c .type | .c .function | .c .property =>
    pure (match v with
      | .obj a => (a : Int)
      | _ => 0)
  | .c .method =>
    -- `method_hash`, `Objects/classobject.c:281`: the hash of `__func__` can raise.
    match payloadOf w v with
    | some (.bound func s) =>
      let y ← rt.hash func
      pure (hashMix (genericHash s) y)
    | _ => gap%
  | .c .builtinFn =>
    -- `meth_hash`, `Objects/methodobject.c:343`. `ml_meth` is the builtin itself.
    match payloadOf w v with
    | some (.builtin b s) => pure (hashMix (genericHash (s.getD .none)) (strHash (toString (repr b))))
    | _ => gap%
  | .c .methodWrapper =>
    -- `wrapper_hash`, `Objects/descrobject.c:1370`.
    match payloadOf w v with
    | some (.methodWrapper d s) => pure (hashMix (genericHash s) (genericHash d))
    | _ => gap%
  | .c .mappingproxy =>
    -- `mappingproxy_hash`, `Objects/descrobject.c:1204`.
    let m ← proxyMapping v
    rt.hash m
  | .c .str => pure (strHash ((strOf w v).getD ""))
  | .c .float =>
    -- `float_hash`, `Objects/floatobject.c:532`: a NaN hashes by address.
    match floatOf w v with
    | some x =>
      match Binary64.float_hash x with
      | some h => pure h
      | none => pure (match v with
        | .obj a => (a : Int)
        | _ => 0)
    | none => gap%
  | .c .tuple =>
    -- `tuple_hash`, `Objects/tupleobject.c:372`. C keeps the result in `ob_hash`, so a second
    -- hash of one tuple does not call the items again; a tuple value here has no such place.
    tupleHash rt ((tupleOf w v).getD [])
  | _ => gap%

/-- `PyObject_Hash`, `Objects/object.c:1159`. -/
def pyHash (rt : Rt) (v : Val) : M Int := do
  let w ← getW
  match slotOf w (typeOf w v) .tp_hash with
  | some f => callHash rt f v
  | none => hashNotImplemented v

/-- `slot_tp_repr`, `Objects/typeobject.c:10988`. The address is rendered as `0x0`:
addresses are not part of the model. -/
def slotTpRepr (rt : Rt) (self : Val) : M Val := do
  match ← maybeCallSpecial rt self "__repr__" [] false with
  | .res r => pure r
  | _ =>
    let w ← getW
    pure (.str s!"<{typeName w self} object at 0x0>")

/-- `object_repr`, `Objects/typeobject.c:7538`. -/
def objectRepr (w : World) (self : Val) : String :=
  let tp := typeOf w self
  let d := tdata w tp
  let mod : Option String :=
    if d.heap then
      match NameDict.get? d.dict "__module__" with
      | some (.str m) => some m
      | _ => none
    else
      match (d.name.splitOn ".") with
      | [_] => some "builtins"
      | parts => some (".".intercalate parts.dropLast)
  match mod with
  | some m =>
    if m != "builtins" then s!"<{m}.{typeQualname w tp} object at 0x0>"
    else s!"<{d.name} object at 0x0>"
  | none => s!"<{d.name} object at 0x0>"

/-- `type_repr`, `Objects/typeobject.c:2434`. -/
def typeRepr (w : World) (t : Addr) : String :=
  let d := tdata w t
  let mod : Option String :=
    if d.heap then
      match NameDict.get? d.dict "__module__" with
      | some (.str m) => some m
      | _ => none
    else
      match (d.name.splitOn ".") with
      | [_] => some "builtins"
      | parts => some (".".intercalate parts.dropLast)
  match mod with
  | some m =>
    if m != "builtins" then s!"<class '{m}.{typeQualname w t}'>"
    else s!"<class '{d.name}'>"
  | none => s!"<class '{d.name}'>"

/-- The `CFn` families that belong to `Objects/exceptions.c`. -/
def isExcFamily : CFn → Bool
  | .exception | .exceptionGroup | .stopIteration | .systemExit | .importError | .osError
  | .nameError | .attributeError | .syntaxError | .keyError | .memoryError
  | .unicodeEncodeError | .unicodeDecodeError | .unicodeTranslateError => true
  | _ => false

/-- Comma-joined reprs. -/
def reprList (rt : Rt) : List Val → M (List String)
  | [] => pure []
  | x :: xs => do
    let r ← rt.repr x
    let rs ← reprList rt xs
    pure (r :: rs)

/-- Remove the first entry that is `v`: the search of `Py_ReprLeave`, `Objects/object.c:3158`. -/
def reprStackErase (v : Val) : List Val → List Val
  | [] => []
  | x :: xs => if x.is v then xs else x :: reprStackErase v xs

/-- `Py_ReprEnter`, `Objects/object.c:3108`, and `Py_ReprLeave`, `:3142`, around `body`: an
object already on the stack gives `cycle`, and every exit from `body` leaves the stack, as the
`error:` labels of `list_repr_impl` and `dict_repr_lock_held` do. -/
def withRepr (v : Val) (cycle : String) (body : M Val) : M Val := do
  let w ← getW
  if w.reprStack.any (·.is v) then pure (.str cycle)
  else
    modW fun w => { w with reprStack := v :: w.reprStack }
    let leave : M Unit := modW fun w => { w with reprStack := reprStackErase v w.reprStack }
    let r ← tryM body fun e => do
      leave
      raise e
    leave
    pure r

/-- The loop of `list_repr_impl`, `Objects/listobject.c:623`: `repr` may mutate the list, so the
size and the item are read again each time. -/
def listReprLoop (rt : Rt) (v : Val) : Nat → Nat → List String → M (List String)
  | 0, _, _ => raise .fuel
  | fuel + 1, i, acc => do
    let w ← getW
    match ((listOf w v).getD [])[i]? with
    | none => pure acc.reverse
    | some item =>
      let r ← rt.repr item
      listReprLoop rt v fuel (i + 1) (r :: acc)

/-- The loop of `anydict_repr_impl`, `Objects/dictobject.c:3642`: `repr(key)`, then
`repr(value)`, pair by pair, with the dict read again each time. A deletion during the loop is
not exact: `_PyDict_Next` walks a table with dummy entries, and the model has a list. -/
def dictReprLoop (rt : Rt) (v : Val) : Nat → Nat → List String → M (List String)
  | 0, _, _ => raise .fuel
  | fuel + 1, i, acc => do
    let w ← getW
    match ((anyDictOf w v).getD [])[i]? with
    | none => pure acc.reverse
    | some (k, x) =>
      let kr ← rt.repr k
      let vr ← rt.repr x
      dictReprLoop rt v fuel (i + 1) ((kr ++ ": " ++ vr) :: acc)

/-- The calling convention of a builtin: `METH_NOARGS`, `METH_O`, `METH_FASTCALL` without
keywords, or keywords accepted. -/
inductive MethConv where
  | noargs | o | fast | keywords

/-- `ml_name` and `ml_flags` of a `Builtin`. -/
def builtinConv : Builtin → String × MethConv
  | .objectInitSubclass => ("__init_subclass__", .noargs)
  | .objectSubclasshook => ("__subclasshook__", .o)
  | .objectFormat => ("__format__", .o)
  | .strDunderFormat => ("__format__", .o)
  | .numDunderFormat => ("__format__", .o)
  | .objectDir => ("__dir__", .noargs)
  | .objectSizeof => ("__sizeof__", .noargs)
  | .objectGetstate => ("__getstate__", .noargs)
  | .objectReduce => ("__reduce__", .noargs)
  | .objectReduceEx => ("__reduce_ex__", .o)
  | .classGetitem => ("__class_getitem__", .o)
  | .typeMro => ("mro", .noargs)
  | .typeSubclasses => ("__subclasses__", .noargs)
  | .typeInstancecheck => ("__instancecheck__", .o)
  | .typeSubclasscheck => ("__subclasscheck__", .o)
  | .typeDir => ("__dir__", .noargs)
  | .typeSizeof => ("__sizeof__", .noargs)
  | .isinstance => ("isinstance", .fast)
  | .issubclass => ("issubclass", .fast)
  | .getattr => ("getattr", .fast)
  | .setattr => ("setattr", .fast)
  | .delattr => ("delattr", .fast)
  | .hasattr => ("hasattr", .fast)
  | .len => ("len", .o)
  | .iter => ("iter", .fast)
  | .next => ("next", .fast)
  | .repr => ("repr", .o)
  | .hash => ("hash", .o)
  | .callable => ("callable", .o)
  | .dir => ("dir", .fast)
  | .abs => ("abs", .o)
  | .divmod => ("divmod", .fast)
  | .countOf => ("countOf", .fast)
  | .indexOf => ("indexOf", .fast)
  | .format => ("format", .fast)
  | .propertyGetter => ("getter", .o)
  | .propertySetter => ("setter", .o)
  | .propertyDeleter => ("deleter", .o)
  | .listAppend => ("append", .o)
  | .dunderGetitem => ("__getitem__", .o)
  | .dunderContains => ("__contains__", .o)
  | .dictKeysMethod => ("keys", .noargs)
  | .floatMethod "__round__" => ("__round__", .fast)
  | .floatMethod "fromhex" => ("fromhex", .o)
  | .floatMethod n => (n, .noargs)
  | .proxyCall "get" => ("get", .fast)
  | .proxyCall n => (n, .noargs)
  | .getnewargs => ("__getnewargs__", .noargs)
  | .reduceName _ | .reduceBound | .reduceCFunction | .reduceWrapper | .reduceDescr =>
    ("__reduce__", .noargs)
  | .iterLengthHint => ("__length_hint__", .noargs)
  | _ => ("", .keywords)

/-- `ml_name` of a builtin, when the model knows it. -/
def builtinName (b : Builtin) : Option String :=
  match b with
  | .stub n | .excMethod n => (n.splitOn ".").getLast?
  | _ =>
    let n := (builtinConv b).1
    if n == "" then none else some n

/-- `descr_repr`, `Objects/descrobject.c:42`. A descriptor of `object` names no owner. -/
def descrRepr (w : World) (kind : String) (o : Addr) (n : Name) : String :=
  if o == B.object then s!"<{kind} '{n}'>"
  else s!"<{kind} '{n}' of '{tpName w o}' objects>"

/-- `sys.flags.int_max_str_digits`, the default `_PY_LONG_DEFAULT_MAX_STR_DIGITS` (4300). -/
def intMaxStrDigits : Nat := 4300

/-- `_MAX_STR_DIGITS_ERROR_FMT_TO_STR`, `Objects/longobject.c:33`, at the default limit. -/
def intStrLimitMsg : String :=
  "Exceeds the limit (4300 digits) for integer string conversion; use sys.set_int_max_str_digits() to increase the limit"

/-- Does `str(i)` exceed the digit limit? `long_to_decimal_string_internal`,
`Objects/longobject.c:2125-2134` and `:2207-2216`: the pre-check only fires for values that also
fail the exact check, which compares the digit count without the sign to the limit. -/
def intStrTooLong (i : Int) : Bool := decide ((Nat.toDigits 10 i.natAbs).length > intMaxStrDigits)

/-- `long_to_decimal_string`, `Objects/longobject.c:2116-2290`: `repr`/`str` of an `int`, which
raises `ValueError` above 4300 digits. -/
def intDecimalString (i : Int) : M String :=
  if intStrTooLong i then valueErr intStrLimitMsg else pure (toString i)

/-- Call the `tp_repr` function `f`. -/
def callRepr (rt : Rt) (f : SlotFn) (v : Val) : M Val := do
  let w ← getW
  match f with
  | .generic => slotTpRepr rt v
  | .c .object => pure (.str (objectRepr w v))
  | .c .none => pure (.str "None")
  | .c .notImpl => pure (.str "NotImplemented")
  | .c .ellipsis => pure (.str "Ellipsis")
  | .c .bool =>
    match v with
    | .bool b => pure (.str (if b then "True" else "False"))
    | _ => .str <$> intDecimalString ((intOf w v).getD 0)
  | .c .int => .str <$> intDecimalString ((intOf w v).getD 0)
  | .c .str => pure (.str (reprStr ((strOf w v).getD "")))
  | .c .type =>
    match v with
    | .obj a => pure (.str (typeRepr w a))
    | _ => gap%
  | .c .tuple =>
    -- `tuple_repr`, `Objects/tupleobject.c:286`: the empty check comes before the guard.
    let xs := (tupleOf w v).getD []
    if xs.isEmpty then pure (.str "()") else
    withRepr v "(...)" do
      let rs ← reprList rt xs
      match rs with
      | [r] => pure (.str s!"({r},)")
      | _ => pure (.str ("(" ++ ", ".intercalate rs ++ ")"))
  | .c .list =>
    -- `list_repr_impl`, `Objects/listobject.c:602`.
    withRepr v "[...]" do
      let rs ← listReprLoop rt v iterFuel 0 []
      pure (.str ("[" ++ ", ".intercalate rs ++ "]"))
  | .c .dict =>
    -- `anydict_repr_impl`, `Objects/dictobject.c:3642`: the guard comes before the empty check.
    withRepr v "{...}" do
      let rs ← dictReprLoop rt v iterFuel 0 []
      pure (.str ("{" ++ ", ".intercalate rs ++ "}"))
  | .c .float =>
    match floatOf w v with
    | some x => .str <$> floatReprStr x
    | none => gap%
  | .c .wrapperDescr =>
    match payloadOf w v with
    | some (.wrapperDescr o p _) => pure (.str (descrRepr w "slot wrapper" o p.name))
    | _ => gap%
  | .c .methodDescr | .c .classmethodDescr =>
    match payloadOf w v with
    | some (.methodDescr o n _) | some (.classmethodDescr o n _) =>
      pure (.str (descrRepr w "method" o n))
    | _ => gap%
  | .c .memberDescr =>
    match payloadOf w v with
    | some (.memberDescr o n _) => pure (.str (descrRepr w "member" o n))
    | _ => gap%
  | .c .getsetDescr =>
    match payloadOf w v with
    | some (.getsetDescr o n _) => pure (.str (descrRepr w "attribute" o n))
    | _ => gap%
  | .c .function =>
    -- `func_repr`, `Objects/funcobject.c:1237`.
    match payloadOf w v with
    | some (.func fd) => pure (.str s!"<function {fd.qualname} at 0x0>")
    | _ => gap%
  | .c .method =>
    -- `method_repr`, `Objects/classobject.c:253`: `__qualname__`, then `__name__`, and `?`
    -- when neither is a str. Either lookup can raise.
    match payloadOf w v with
    | some (.bound func self) =>
      let q ← rt.getOptionalAttr func "__qualname__"
      let n ← match q with
        | some _ => pure q
        | none => rt.getOptionalAttr func "__name__"
      let w ← getW
      let text := match n with
        | some x => (strOf w x).getD "?"
        | none => "?"
      let r ← rt.repr self
      pure (.str s!"<bound method {text} of {r}>")
    | _ => gap%
  | .c .builtinFn =>
    -- `meth_repr`, `Objects/methodobject.c:303`.
    match payloadOf w v with
    | some (.builtin b self) =>
      match builtinName b, self with
      | some n, none => pure (.str s!"<built-in function {n}>")
      | some n, some s =>
        pure (.str s!"<built-in method {n} of {typeName w s} object at 0x0>")
      | none, _ => gap%
    | _ => gap%
  | .c .methodWrapper =>
    -- `wrapper_repr`, `Objects/descrobject.c:1383`.
    match payloadOf w v with
    | some (.methodWrapper d s) =>
      match payloadOf w d with
      | some (.wrapperDescr _ p _) =>
        pure (.str s!"<method-wrapper '{p.name}' of {typeName w s} object at 0x0>")
      | _ => gap%
    | _ => gap%
  | .c .classmethod =>
    -- `cm_repr`, `Objects/funcobject.c:1655`.
    match payloadOf w v with
    | some (.classmethod f) => pure (.str s!"<classmethod({← rt.repr f})>")
    | _ => gap%
  | .c .staticmethod =>
    -- `sm_repr`, `Objects/funcobject.c:1923`.
    match payloadOf w v with
    | some (.staticmethod f) => pure (.str s!"<staticmethod({← rt.repr f})>")
    | _ => gap%
  | .c .super =>
    -- `super_repr`, `Objects/typeobject.c:12673`, which tolerates a NULL type.
    match payloadOf w v with
    | some (.super ty _ ot) =>
      let t := match ty with
        | some a => tpName w a
        | none => "NULL"
      match ot with
      | some o => pure (.str s!"<super: <class '{t}'>, <{tpName w o} object>>")
      | none => pure (.str s!"<super: <class '{t}'>, NULL>")
    | _ => gap%
  | .c .mappingproxy =>
    -- `mappingproxy_repr`, `Objects/descrobject.c:1218`.
    let m ← proxyMapping v
    pure (.str s!"mappingproxy({← rt.repr m})")
  | .c .frozendict =>
    -- `frozendict_repr`, `Objects/dictobject.c:8342`, with `anydict_repr_impl`, `:3642`.
    if ((anyDictOf w v).getD []).isEmpty then pure (.str s!"{tpName w (typeOf w v)}()")
    else
      let r ← withRepr v "{...}" do
        let rs ← dictReprLoop rt v iterFuel 0 []
        pure (.str ("{" ++ ", ".intercalate rs ++ "}"))
      match r with
      | .str s => pure (.str s!"{tpName w (typeOf w v)}({s})")
      | _ => gap%
  | .c .dictKeys =>
    -- `dictview_repr`, `Objects/dictobject.c`: the guard, then the keys as a list.
    withRepr v "..." do
      match payloadOf w v with
      | some (.seqIter (some d) _) =>
        let l ← alloc B.list (.list ((dictOf w d).getD [] |>.map (·.1)))
        pure (.str s!"dict_keys({← rt.repr l})")
      | _ => gap%
  | .c .unmodelled =>
    -- `bytes_repr`, `Objects/bytesobject.c:1510-1513`, and `bytearray_repr_lock_held`,
    -- `Objects/bytearrayobject.c:1185-1198`, of the exact types: `_Py_bytes_repr` with smart quotes
    -- (`LongObj.reprBytes`), inside `bytearray(...)` for a `bytearray`; `memory_repr`,
    -- `Objects/memoryobject.c:2456-2463`, of a memoryview, which the model never releases, with
    -- the address rendered as `0x0` as for `object_repr`. The other types of this family keep
    -- their `repr` unmodelled.
    match payloadOf w v with
    | some (.bytes bs) =>
      if typeOf w v == B.bytes then pure (.str (String.ofList (PyLean.LongObj.reprBytes bs)))
      else if typeOf w v == B.bytearray then
        pure (.str ("bytearray(" ++ String.ofList (PyLean.LongObj.reprBytes bs) ++ ")"))
      else if typeOf w v == B.memoryview then pure (.str "<memory at 0x0>")
      else gap%
    | _ => gap%
  | .c e => if isExcFamily e then excCallRepr rt e v else gap%
  | _ => gap%

/-- `PyObject_Repr`, `Objects/object.c:760`. -/
def pyRepr (rt : Rt) (v : Val) : M String := do
  let w ← getW
  let res ← match slotOf w (typeOf w v) .tp_repr with
    | some f => callRepr rt f v
    | none => pure (.str s!"<{typeName w v} object at 0x0>")
  let w ← getW
  match strOf w res with
  | some s => pure s
  | none => typeErr s!"{objFQN w v}.__repr__() must return a str, not {objFQN w res}"

/-- Call the `tp_str` function `f`. -/
def callStr (rt : Rt) (f : SlotFn) (v : Val) : M Val := do
  let w ← getW
  match f with
  | .generic => vectorcallMethod rt "__str__" [v]
  | .c e =>
    if isExcFamily e then excCallStr rt e v else
    match e with
    | .object =>
      match slotOf w (typeOf w v) .tp_repr with
      | some r => callRepr rt r v
      | none => pure (.str (objectRepr w v))
    | .str => pure (.str ((strOf w v).getD ""))
    | .mappingproxy =>
      -- `mappingproxy_str`, `Objects/descrobject.c:1211`.
      let m ← proxyMapping v
      pure (.str (← rt.str m))
    | _ => gap%
  | _ => gap%

/-- `PyObject_Str`, `Objects/object.c:801`. -/
def pyStr (rt : Rt) (v : Val) : M String := do
  match v with
  | .str s => pure s
  | _ =>
    let w ← getW
    match slotOf w (typeOf w v) .tp_str with
    | none => rt.repr v
    | some f =>
      let res ← callStr rt f v
      let w ← getW
      match strOf w res with
      | some s => pure s
      | none => typeErr s!"{objFQN w v}.__str__() must return a str, not {objFQN w res}"

/-- `PyObject_Str`, `Objects/object.c:801-841`, returning the object as C does: an exact `str`
is returned as it is (`:808-810`), and `tp_str`'s result only has to pass `PyUnicode_Check`
(`:832-837`), so a `str` subclass instance comes back as itself. With no `tp_str` the result is
`PyObject_Repr`'s (`:811-812`), which `rt.repr` gives as text. -/
def pyStrObj (rt : Rt) (v : Val) : M Val := do
  match v with
  | .str _ => pure v
  | _ =>
    let w ← getW
    match slotOf w (typeOf w v) .tp_str with
    | none => .str <$> rt.repr v
    | some f =>
      let res ← callStr rt f v
      let w ← getW
      match strOf w res with
      | some _ => pure res
      | none => typeErr s!"{objFQN w v}.__str__() must return a str, not {objFQN w res}"

/-! ## Index conversion -/

/-- `_PyIndex_Check`: the type has `nb_index`. -/
def indexCheck (w : World) (v : Val) : Bool :=
  hasGroup w (typeOf w v) .number && (slotOf w (typeOf w v) .nb_index).isSome

/-- Call `nb_index`. -/
def callUnaryNb (rt : Rt) (s : Slot) (dunder : Name) (f : SlotFn) (v : Val) : M Val := do
  let w ← getW
  match f, s with
  | .generic, _ => vectorcallMethod rt dunder [v]
  | .c .int, .nb_index | .c .int, .nb_int | .c .int, .nb_positive | .c .bool, .nb_index
  | .c .bool, .nb_int =>
    pure (.int ((intOf w v).getD 0))
  | .c .int, .nb_negative => pure (.int (-((intOf w v).getD 0)))
  | .c .int, .nb_invert | .c .bool, .nb_invert => pure (.int (-((intOf w v).getD 0) - 1))
  | .c .int, .nb_absolute => pure (.int ((((intOf w v).getD 0).natAbs : Nat) : Int))
  | .c .float, .nb_negative =>
    match floatOf w v with
    | some x => mkFloat x.neg
    | none => gap%
  | .c .float, .nb_absolute =>
    match floatOf w v with
    | some x => mkFloat x.abs
    | none => gap%
  | .c .float, .nb_positive | .c .float, .nb_float =>
    -- `float_float`, `Objects/floatobject.c`: an exact float is returned as it is.
    match floatOf w v with
    | some x => if typeOf w v == B.float then pure v else mkFloat x
    | none => gap%
  | .c .float, .nb_int =>
    match floatOf w v with
    | some x => .int <$> pyToM (Binary64.float_trunc x)
    | none => gap%
  | .c .int, .nb_float | .c .bool, .nb_float =>
    -- `long_float`, `Objects/longobject.c`.
    let x ← pyToM (Binary64.PyLong_AsDouble ((intOf w v).getD 0))
    mkFloat x
  | _, _ => gap%

/-- The text of the `DeprecationWarning` of `_PyNumber_Index`, `PyNumber_Long` and
`PyNumber_Float` for a result of a strict subclass (`Objects/abstract.c:1438-1441`,
`:1550-1553`, `:1628-1631`): `dunder` is `__index__`, `__int__` or `__float__`, `kind` is `int` or
`float`. -/
def strictSubclassMsg (w : World) (o res : Val) (dunder kind : String) : String :=
  s!"{objFQN w o}.{dunder}() must return {if kind == "int" then "an" else "a"} {kind}, not {objFQN w res}.  The ability to return an instance of a strict subclass of {kind} is deprecated, and may be removed in a future version of Python."

/-- `_PyNumber_Index`, `Objects/abstract.c:1409-1449`. A result that is not an `int` is the
`TypeError`; an exact `int` is returned; a strict subclass (a `bool` too) raises the
`DeprecationWarning`, which only an `"error"` filter turns into an exception, and is then
returned as it is. The C tests `PyLong_CheckExact` before `PyLong_Check`; `intOf` is
`PyLong_Check`, and an exact `int` passes both, so testing `PyLong_Check` first selects the same
branch. -/
def numberIndex (rt : Rt) (item : Val) : M Val := do
  let w ← getW
  match intOf w item with
  | some _ => pure item
  | none =>
    if !indexCheck w item then
      typeErr s!"'{trunc 200 (typeName w item)}' object cannot be interpreted as an integer"
    else
      match slotOf w (typeOf w item) .nb_index with
      | none => gap%
      | some f =>
        let result ← callUnaryNb rt .nb_index "__index__" f item
        let w ← getW
        match intOf w result with
        | none => typeErr s!"{objFQN w item}.__index__() must return an int, not {objFQN w result}"
        | some _ =>
          if typeOf w result == B.int then pure result
          else do
            warnC B.DeprecationWarning (strictSubclassMsg w item result "__index__" "int")
            pure result

/-- `PyNumber_Index`, `Objects/abstract.c:1455-1463`: `_PyNumber_Index`, and a result that is
not an exact `int` replaced by `_PyLong_Copy`, an exact `int` of the same value. -/
def pyNumberIndexObj (rt : Rt) (item : Val) : M Val := do
  let r ← numberIndex rt item
  let w ← getW
  if typeOf w r == B.int then pure r else pure (.int ((intOf w r).getD 0))

/-- `PyNumber_Index` as an exact `int`. -/
def pyNumberIndex (rt : Rt) (item : Val) : M Int := do
  let v ← numberIndex rt item
  let w ← getW
  pure ((intOf w v).getD 0)

/-- `PyNumber_AsSsize_t`, `Objects/abstract.c:1468`. `err = none` clips to the
`Py_ssize_t` range. -/
def numberAsSsize (rt : Rt) (item : Val) (err : Option Addr) : M Int := do
  let i ← pyNumberIndex rt item
  if inSsize i then pure i else
  match err with
  | none => pure (if i < 0 then PyLean.ssizeMin else PyLean.ssizeMax)
  | some e =>
    let w ← getW
    raiseC e s!"cannot fit '{trunc 200 (typeName w item)}' into an index-sized integer"

/-! ## Sizes -/

/-- `slot_sq_length`, `Objects/typeobject.c:10720-10745`. -/
def slotSqLength (rt : Rt) (self : Val) : M Int := do
  let res ← vectorcallMethod rt "__len__" [self]
  -- `Py_SETREF(res, _PyNumber_Index(res))`, `:10729`: an `int` subclass result is kept as is.
  let v ← numberIndex rt res
  let w ← getW
  let idx := (intOf w v).getD 0
  if idx < 0 then valueErr "__len__() should return >= 0"
  else numberAsSsize rt v (some B.OverflowError)

/-- Call `sq_length` or `mp_length`. -/
def callLen (rt : Rt) (f : SlotFn) (v : Val) : M Int := do
  let w ← getW
  match f with
  | .generic => slotSqLength rt v
  | .c .str => pure (((strOf w v).getD "").toList.length : Nat)
  | .c .tuple => pure (((tupleOf w v).getD []).length : Nat)
  | .c .list => pure (((listOf w v).getD []).length : Nat)
  | .c .dict => pure (((dictOf w v).getD []).length : Nat)
  | .c .mappingproxy =>
    -- `mappingproxy_len`, `Objects/descrobject.c:1045`.
    let m ← proxyMapping v
    rt.size m
  | .c .dictKeys =>
    -- `dictview_len`, `Objects/dictobject.c`.
    match payloadOf w v with
    | some (.seqIter (some d) _) => pure (((dictOf w d).getD []).length : Nat)
    | _ => gap%
  | _ => gap%

/-- The filled slot `s` of the type of `v`, honouring NULL `tp_as_*` structs. -/
def slotIn (w : World) (v : Val) (s : Slot) : Option SlotFn :=
  if hasGroup w (typeOf w v) s.group then slotOf w (typeOf w v) s else none

/-- `PyMapping_Size`, `Objects/abstract.c:2276`. -/
def pyMappingSize (rt : Rt) (o : Val) : M Int := do
  let w ← getW
  match slotIn w o .mp_length with
  | some f => callLen rt f o
  | none =>
    match slotIn w o .sq_length with
    | some _ => typeErr s!"{trunc 200 (typeName w o)} is not a mapping"
    | none => typeErr s!"object of type '{trunc 200 (typeName w o)}' has no len()"

/-- `PyObject_Size`, `Objects/abstract.c:57`. -/
def pyObjectSize (rt : Rt) (o : Val) : M Int := do
  let w ← getW
  match slotIn w o .sq_length with
  | some f => callLen rt f o
  | none => pyMappingSize rt o

/-- `PySequence_Size`, `Objects/abstract.c:1690`. -/
def pySequenceSize (rt : Rt) (s : Val) : M Int := do
  let w ← getW
  match slotIn w s .sq_length with
  | some f => callLen rt f s
  | none =>
    match slotIn w s .mp_length with
    | some _ => typeErr s!"{trunc 200 (typeName w s)} is not a sequence"
    | none => typeErr s!"object of type '{trunc 200 (typeName w s)}' has no len()"

/-- `_PyObject_HasLen`, `Objects/abstract.c:82-86`. -/
def hasLen (w : World) (o : Val) : Bool :=
  (slotIn w o .sq_length).isSome || (slotIn w o .mp_length).isSome

/-- The `__length_hint__` half of `PyObject_LengthHint`, `Objects/abstract.c:113-151`. -/
def lengthHintTail (rt : Rt) (o : Val) (dflt : Int) : M Int := do
  match ← lookupSpecial rt o "__length_hint__" with
  | none => pure dflt
  | some hint =>
    let r? ← catchMatch B.TypeError (some <$> rt.call hint [] []) (pure none)
    match r? with
    | none => pure dflt
    | some .notImpl => pure dflt
    | some result =>
      let w ← getW
      match intOf w result with
      | none =>
        typeErr s!"{objFQN w o}.__length_hint__() must return an int, not {objFQN w result}"
      | some i =>
        if !inSsize i then overflowErr "Python int too large to convert to C ssize_t"
        else if i < 0 then valueErr s!"{objFQN w o}.__length_hint__() must return a non-negative int"
        else pure i

/-- `PyObject_LengthHint`, `Objects/abstract.c:94-152`: `PyObject_Length` when `_PyObject_HasLen`,
falling through only on a `TypeError`, then `lengthHintTail`. -/
def pyLengthHint (rt : Rt) (o : Val) (dflt : Int) : M Int := do
  let w ← getW
  if hasLen w o then
    match ← catchMatch B.TypeError (some <$> pyObjectSize rt o) (pure none) with
    | some r => pure r
    | none => lengthHintTail rt o dflt
  else lengthHintTail rt o dflt

/-- `slot_nb_bool`, `Objects/typeobject.c:10904`. -/
def slotNbBool (rt : Rt) (self : Val) : M Bool := do
  let m ← maybeCallSpecial rt self "__bool__" [] true
  let w ← getW
  match m with
  | .isNone => typeErr s!"'{trunc 200 (typeName w self)}' cannot be interpreted as a boolean"
  | .missing =>
    match ← maybeCallSpecial rt self "__len__" [] false with
    | .res v => rt.isTrue v
    | _ => pure true
  | .res value =>
    match value with
    | .bool b => pure b
    | _ => typeErr s!"{objFQN w self}.__bool__() must return a bool, not {objFQN w value}"

/-- `PyObject_IsTrue`, `Objects/object.c:2139`. -/
def pyIsTrue (rt : Rt) (v : Val) : M Bool := do
  match v with
  | .bool b => pure b
  | .none => pure false
  | _ =>
    let w ← getW
    match slotIn w v .nb_bool with
    | some f =>
      match f with
      | .generic => slotNbBool rt v
      | .c .int | .c .bool => pure (((intOf w v).getD 0) != 0)
      | .c .float =>
        match floatOf w v with
        | some x => pure (Binary64.float_bool x)
        | none => gap%
      | .c .notImpl => typeErr "NotImplemented should not be used in a boolean context"
      | .c .none => pure false
      | _ => gap%
    | none =>
      match slotIn w v .mp_length with
      | some f =>
        let n ← callLen rt f v
        pure (n > 0)
      | none =>
        match slotIn w v .sq_length with
        | some f =>
          let n ← callLen rt f v
          pure (n > 0)
        | none => pure true

/-! ## Binary operators -/

/-- `method_is_overloaded`, `Objects/typeobject.c:10643`. -/
def methodIsOverloaded (rt : Rt) (left right : Val) (n : Name) : M Bool := do
  let w ← getW
  match ← rt.getOptionalAttr (.obj (typeOf w right)) n with
  | none => pure false
  | some b =>
    let w ← getW
    match ← rt.getOptionalAttr (.obj (typeOf w left)) n with
    | none => pure true
    | some a => richCompareBool rt a b .ne

/-- `SLOT1BINFULL`, `Objects/typeobject.c:10673`, for slot `s` with `extra` trailing
arguments (`slot_nb_power` with a modulus copies this macro, `:10851`). -/
def slot1Bin (rt : Rt) (s : Slot) (dunder rdunder : Name) (self other : Val)
    (extra : List Val) : M Val := do
  let w ← getW
  let doOther := typeOf w self != typeOf w other && slotIn w other s == some .generic
  if slotIn w self s == some .generic then
    let tryRev : M (Option Val × Bool) :=
      if doOther && isSubtype w (typeOf w other) (typeOf w self) then do
        if ← methodIsOverloaded rt self other rdunder then
          let r ← vectorcallMaybe rt rdunder ([other, self] ++ extra)
          match r with
          | .notImpl => pure (none, false)
          | r => pure (some r, false)
        else pure (none, doOther)
      else pure (none, doOther)
    let (early, doOther') ← tryRev
    match early with
    | some r => pure r
    | none =>
      let r ← vectorcallMaybe rt dunder ([self, other] ++ extra)
      let w ← getW
      match r with
      | .notImpl =>
        if typeOf w other == typeOf w self then pure r
        else if doOther' then vectorcallMaybe rt rdunder ([other, self] ++ extra)
        else pure .notImpl
      | r => pure r
  else if doOther then vectorcallMaybe rt rdunder ([other, self] ++ extra)
  else pure .notImpl

/-- Slot and dunder names of each binary number operation. -/
structure NbOp where
  slot : Slot
  islot : Slot
  dunder : Name
  rdunder : Name
  idunder : Name
  /-- `op_name` for `binop_type_error`, and the same for the in-place form. -/
  name : String
  iname : String
  deriving Repr, Inhabited

def nbAdd : NbOp := ⟨.nb_add, .nb_inplace_add, "__add__", "__radd__", "__iadd__", "+", "+="⟩
def nbSub : NbOp := ⟨.nb_subtract, .nb_inplace_subtract, "__sub__", "__rsub__", "__isub__", "-", "-="⟩
def nbMul : NbOp := ⟨.nb_multiply, .nb_inplace_multiply, "__mul__", "__rmul__", "__imul__", "*", "*="⟩
def nbMatmul : NbOp := ⟨.nb_matrix_multiply, .nb_inplace_matrix_multiply, "__matmul__", "__rmatmul__", "__imatmul__", "@", "@="⟩
def nbMod : NbOp := ⟨.nb_remainder, .nb_inplace_remainder, "__mod__", "__rmod__", "__imod__", "%", "%="⟩
def nbFloordiv : NbOp := ⟨.nb_floor_divide, .nb_inplace_floor_divide, "__floordiv__", "__rfloordiv__", "__ifloordiv__", "//", "//="⟩
def nbTruediv : NbOp := ⟨.nb_true_divide, .nb_inplace_true_divide, "__truediv__", "__rtruediv__", "__itruediv__", "/", "/="⟩
def nbLshift : NbOp := ⟨.nb_lshift, .nb_inplace_lshift, "__lshift__", "__rlshift__", "__ilshift__", "<<", "<<="⟩
def nbRshift : NbOp := ⟨.nb_rshift, .nb_inplace_rshift, "__rshift__", "__rrshift__", "__irshift__", ">>", ">>="⟩
def nbAnd : NbOp := ⟨.nb_and, .nb_inplace_and, "__and__", "__rand__", "__iand__", "&", "&="⟩
def nbOr : NbOp := ⟨.nb_or, .nb_inplace_or, "__or__", "__ror__", "__ior__", "|", "|="⟩
def nbXor : NbOp := ⟨.nb_xor, .nb_inplace_xor, "__xor__", "__rxor__", "__ixor__", "^", "^="⟩
def nbDivmod : NbOp := ⟨.nb_divmod, .nb_divmod, "__divmod__", "__rdivmod__", "", "divmod()", ""⟩

/-- The `NbOp` of a binary number slot. -/
def nbOpOfSlot : Slot → NbOp
  | .nb_add => nbAdd | .nb_subtract => nbSub | .nb_multiply => nbMul
  | .nb_matrix_multiply => nbMatmul | .nb_remainder => nbMod | .nb_divmod => nbDivmod
  | .nb_floor_divide => nbFloordiv | .nb_true_divide => nbTruediv
  | .nb_lshift => nbLshift | .nb_rshift => nbRshift | .nb_and => nbAnd | .nb_or => nbOr
  | .nb_xor => nbXor
  | _ => nbAdd

/-- `x & y` on Python ints, two's complement of unbounded width. -/
def intAnd (a b : Int) : Int :=
  if a ≥ 0 then
    if b ≥ 0 then ((a.toNat &&& b.toNat : Nat) : Int)
    else (PyLean.notAnd (-b - 1).toNat a.toNat : Nat)
  else if b ≥ 0 then (PyLean.notAnd (-a - 1).toNat b.toNat : Nat)
  else -(((-a - 1).toNat ||| (-b - 1).toNat : Nat) : Int) - 1

/-- `x | y` on Python ints: `~(~x & ~y)`. -/
def intOr (a b : Int) : Int := -(intAnd (-a - 1) (-b - 1)) - 1

/-- `x ^ y` on Python ints. -/
def intXor (a b : Int) : Int :=
  let ua := if a ≥ 0 then a.toNat else (-a - 1).toNat
  let ub := if b ≥ 0 then b.toNat else (-b - 1).toNat
  let r : Int := ((ua ^^^ ub : Nat) : Int)
  if (a < 0) != (b < 0) then -r - 1 else r

/-- Hash a dict key with `dict_unhashable_type`, `Objects/dictobject.c`: an unhashable
key's `TypeError` is replaced. -/
def dictHashKey (rt : Rt) (key : Val) : M Int := do
  tryM (rt.hash key) fun e => do
    let w ← getW
    match e with
    | .exc c m v =>
      if c == B.TypeError then
        let t ← match v with
          | some x => rt.str x
          | none => pure m
        typeErr s!"cannot use '{typeFQN w (typeOf w key)}' as a dict key ({t})"
      else raise e
    | _ => raise e

/-- `_PyErr_FormatNote`, `Python/errors.c:1271`: `_PyException_AddNote` on the raised exception,
which is raised again. If adding the note fails, that error is what propagates; C chains the first
exception to it (`:1292`), which the model does not. -/
def raiseWithNote {α : Type} (rt : Rt) (e : PyErr) (note : String) : M α := do
  let x ← excObject e
  pyExceptionAddNote rt x (.str note)
  raise (match e with
    | .exc c m _ => .exc c m (some x)
    | e => e)

/-- The table side of storing a new key `k` of hash `h` in the dict at `addr`:
`insert_to_emptydict` on `Py_EMPTY_KEYS`, else `insert_combined_dict`, `Objects/dictobject.c:1868-1909`,
whose resizes refuse a size of `2 ** 64` slots or more with `PyErr_NoMemory()` (`dictresize`,
`:2162-2165`). The pair goes at the end of the entries with its hash recorded. -/
def dictInsertNew (addr : Addr) (k : Val) (h : Int) (v : Val) : M Unit := do
  let o := (← getW).objAt addr
  let t := objTable o
  if !t.isEmptyKeys && ((t.unicode && !isExactStr k) || t.usable ≤ 0) &&
      growthLog2 (objLiveHashes o).length ≥ 64 then
    raiseC B.MemoryError ""
  modObj addr fun o =>
    match o.body with
    | .dict es =>
      { o with body := .dict (es ++ [(k, v)]), keyHashes := (k, h) :: o.keyHashes,
               table := some ((objTable o).insertNew (objLiveHashes o) (hashBits h) (isExactStr k)) }
    | body => { o with body := body }

/-- `insertdict`, `Objects/dictobject.c:2001-2048`, with a known hash, on a combined table: the
lookup (`_Py_dict_lookup`, which can run `__eq__`); an existing entry keeps its key and takes the
value (`replace_value`); otherwise `insert_combined_dict`. -/
def dictInsert (rt : Rt) (addr : Addr) (k : Val) (h : Int) (v : Val) : M Unit := do
  match ← dictProbe rt addr k h iterFuel with
  | some i =>
    modObj addr fun o =>
      match o.body with
      | .dict es => { o with body := .dict (es.modify i fun e => (e.1, v)) }
      | body => { o with body := body }
  | none => dictInsertNew addr k h v

/-- `setitem_take2_lock_held_known_hash`, `Objects/dictobject.c:2734-2746`: `insert_to_emptydict`
without a lookup on `Py_EMPTY_KEYS`, else `insertdict`. -/
def dictSetKnownHash (rt : Rt) (addr : Addr) (k : Val) (h : Int) (v : Val) : M Unit := do
  if (dictKeysOf (← getW) addr).isEmptyKeys then dictInsertNew addr k h v
  else dictInsert rt addr k h v

/-- `setitem_lock_held` (and `PyDict_SetItem`) on the dict at `addr`: hash the key, then
`setitem_take2_lock_held_known_hash`. -/
def dictSetAt (rt : Rt) (addr : Addr) (k v : Val) : M Unit := do
  let h ← dictHashKey rt k
  dictSetKnownHash rt addr k h v

/-- `delitem_common(mp, hash, ix, old_value)`, `Objects/dictobject.c:2883-2923`, on the dict at
`addr` for the live entry at position `j`, found by a lookup with hash `h`: `lookdict_index` finds
its slot, which becomes `DKIX_DUMMY`, and the entry loses its key. -/
def dictDelAt (addr : Addr) (j : Nat) (h : Int) : M Unit := do
  let t := dictKeysOf (← getW) addr
  match t.entryOfPos j with
  | none => gap%
  | some ix =>
    match t.delete (hashBits h) ix with
    | none => gap%
    | some t' =>
      modObj addr fun ob =>
        match ob.body with
        | .dict es => { ob with body := .dict (es.eraseIdx j), table := some t' }
        | body => { ob with body := body }

/-- The loop of `dict_dict_merge`, `Objects/dictobject.c:4214-4256`: `_PyDict_Next` over the
entry indices of `other`'s current keys object (deleted entries skipped), each pair through
`insertdict` with its stored hash, which can run `__eq__`, and that can change `other`; a change
of `other`'s size stops the loop (`:4249-4253`). -/
def dictDictMergeLoop (rt : Rt) (addr other : Addr) (orig : Nat) : Nat → Nat → M Unit
  | 0, _ => raise .fuel
  | fuel + 1, i => do
    let w ← getW
    let t := dictKeysOf w other
    if i ≥ t.nentries then pure ()
    else if !(t.live.getD i false) then dictDictMergeLoop rt addr other orig fuel (i + 1)
    else
    match (dictEntries w other)[t.livePos i]? with
    | none => pure ()
    | some (k, v) =>
      dictInsert rt addr k (storedHash w other k) v
      let w ← getW
      if (dictEntries w other).length != orig then runtimeErr "dict mutated during update"
      dictDictMergeLoop rt addr other orig fuel (i + 1)

/-- `dict_dict_merge`, `Objects/dictobject.c:4170-4257`, with `override` 1. An empty target takes a
clone of `other`'s keys object when `other` has no deleted entry and is either of minimal size
or more than a third full (`:4179-4199`, `clone_combined_dict_keys`); otherwise one resize to
`estimate_log2_keysize(used + other used)` when `other` would not fit (`:4204-4211`), then the
loop. -/
def dictDictMerge (rt : Rt) (addr other : Addr) : M Unit := do
  let w ← getW
  let es := dictEntries w other
  if other == addr || es.isEmpty then pure ()
  else
  let tm := dictKeysOf w addr
  let tother := dictKeysOf w other
  if (dictEntries w addr).isEmpty && tother.used == tother.nentries &&
      (tother.log2 == 3 || usableFraction (tother.size / 2) < tother.used) then
    let hashes := (w.objAt other).keyHashes
    modObj addr fun o => { o with body := .dict es, keyHashes := hashes,
                                  table := some { tother with ver := (objTable o).ver + 1 } }
  else
    if usableFraction tm.size < es.length then
      let n := estimateLog2Keysize ((dictEntries w addr).length + es.length)
      if n ≥ 64 then raiseC B.MemoryError ""
      modObj addr fun o =>
        { o with table := some ((objTable o).resize n tother.unicode (objLiveHashes o)) }
    dictDictMergeLoop rt addr other es.length iterFuel 0

/-- `PySequence_Fast(v, "object is not iterable")`, `Objects/abstract.c`: an exact list or tuple
is used as it is, and only a `TypeError` from `PyObject_GetIter` is replaced. -/
def seqFastItems (rt : Rt) (v : Val) : M (List Val) := do
  let w ← getW
  match v with
  | .tuple xs => pure xs
  | _ =>
    if typeOf w v == B.list then pure ((listOf w v).getD []) else
    let it ← tryM (rt.getIter v) fun e => do
      let w ← getW
      if excMatches w e B.TypeError then typeErr "object is not iterable" else raise e
    rt.listItems it

/-- The loop of `PyDict_MergeFromSeq2`, `Objects/dictobject.c:4068-4126`: each pair is stored as
it arrives, so the pairs before a failure stay in the dict. -/
def mergeSeq2Loop (rt : Rt) (addr : Addr) (it : Val) : Nat → Nat → M Unit
  | 0, _ => raise .fuel
  | fuel + 1, i => do
    match ← rt.iterNext it with
    | none => pure ()
    | some item =>
      let items ← tryM (seqFastItems rt item) fun e => do
        let w ← getW
        if excMatches w e B.TypeError then
          raiseWithNote rt e s!"Cannot convert dictionary update sequence element #{i} to a sequence"
        else raise e
      match items with
      | [k, v] =>
        dictSetAt rt addr k v
        mergeSeq2Loop rt addr it fuel (i + 1)
      | _ =>
        valueErr s!"dictionary update sequence element #{i} has length {items.length}; 2 is required"

/-- The generic loop of `dict_merge`, `Objects/dictobject.c:4305-4341`: `b[key]`, then the store,
key by key. -/
def dictMergeLoop (rt : Rt) (addr : Addr) (b it : Val) : Nat → M Unit
  | 0 => raise .fuel
  | fuel + 1 => do
    match ← rt.iterNext it with
    | none => pure ()
    | some k =>
      let v ← rt.getItem b k
      dictSetAt rt addr k v
      dictMergeLoop rt addr b it fuel

/-- `dict_merge`, `Objects/dictobject.c:4259`, with `override` 1. -/
def dictMerge (rt : Rt) (addr : Addr) (x : Val) : M Unit := do
  let w ← getW
  match x, dictOf w x, slotOf w (typeOf w x) .tp_iter == some (.c .dict) with
  | .obj other, some _, true => dictDictMerge rt addr other
  | _, _, _ =>
    -- `PyMapping_Keys`, then `method_output_as_list`, `Objects/abstract.c:2433`: an exact
    -- list is returned as it is, so the loop below sees later changes to it.
    let f ← rt.getAttr x "keys"
    let out ← rt.call f [] []
    let w ← getW
    let keys ← if typeOf w out == B.list then pure out else do
      let it ← tryM (rt.getIter out) fun e => do
        let w ← getW
        if excMatches w e B.TypeError then
          typeErr s!"{objFQN w x}.keys() must return an iterable, not {objFQN w out}"
        else raise e
      let xs ← rt.listItems it
      alloc B.list (.list xs)
    let it ← rt.getIter keys
    dictMergeLoop rt addr x it iterFuel

/-- `dict_update_arg`, `Objects/dictobject.c:3992`, into the dict at `addr`, which `dict_or`,
`dict_ior` and `dict_update_common` each supply. -/
def dictUpdateArg (rt : Rt) (addr : Addr) (x : Val) : M Unit := do
  let w ← getW
  if typeOf w x == B.dict then dictMerge rt addr x
  else
    match ← rt.getOptionalAttr x "keys" with
    | some _ => dictMerge rt addr x
    | none =>
      let it ← rt.getIter x
      mergeSeq2Loop rt addr it iterFuel 0

/-- `PyDict_Copy`, `Objects/dictobject.c:4549`, with `copy_lock_held_untracked`, `:4433-4546`: an
empty dict copies to a new one and runs nothing, whatever its type overrides. A dict whose type
keeps `dict`'s `tp_iter` and that is at least two thirds live (`:4489-4527`) gets a clone of its
keys object (`clone_combined_dict_keys`), which runs nothing either. Otherwise a fresh dict is
filled by `dict_merge`, which sees an overridden `tp_iter`. -/
def dictCopy (rt : Rt) (x : Val) : M Addr := do
  let w ← getW
  if ((anyDictOf w x).getD []).isEmpty then
    return ← allocCell (.val { cls := B.dict, body := .dict [] })
  match x with
  | .obj xa =>
    let t := dictKeysOf w xa
    if slotOf w (typeOf w x) .tp_iter == some (.c .dict) && t.used ≥ (t.nentries * 2) / 3 then
      let o := w.objAt xa
      return ← allocCell (.val { cls := B.dict, body := .dict (dictEntries w xa),
                                 keyHashes := o.keyHashes, table := some { t with ver := 1 } })
  | _ => pure ()
  let d ← allocCell (.val { cls := B.dict, body := .dict [] })
  dictMerge rt d x
  pure d

/-- `long_add`, `long_sub`, ... on values that passed `CHECK_BINOP`. -/
def longBinary (s : Slot) (a b : Int) : M Val :=
  match s with
  | .nb_add => pure (.int (a + b))
  | .nb_subtract => pure (.int (a - b))
  | .nb_multiply => pure (.int (a * b))
  | .nb_floor_divide =>
    if b == 0 then raiseC B.ZeroDivisionError "division by zero"
    else pure (.int (Int.fdiv a b))
  | .nb_true_divide => longTrueDivide a b
  | .nb_remainder =>
    if b == 0 then raiseC B.ZeroDivisionError "division by zero"
    else pure (.int (Int.fmod a b))
  | .nb_divmod =>
    if b == 0 then raiseC B.ZeroDivisionError "division by zero"
    else pure (.tuple [.int (Int.fdiv a b), .int (Int.fmod a b)])
  | .nb_and => pure (.int (intAnd a b))
  | .nb_or => pure (.int (intOr a b))
  | .nb_xor => pure (.int (intXor a b))
  | .nb_lshift =>
    if b < 0 then valueErr "negative shift count"
    else if b > 100000 then gap%
    else pure (.int (a * 2 ^ b.toNat))
  | .nb_rshift =>
    if b < 0 then valueErr "negative shift count"
    else if b > 100000 then pure (.int (if a < 0 then -1 else 0))
    else pure (.int (Int.fdiv a (2 ^ b.toNat)))
  | _ => gap%

/-! ### `X | Y` on classes (`Objects/unionobject.c`) -/

/-- `_PyUnion_Check(v)`: `Py_IS_TYPE(v, &_PyUnion_Type)`, an exact type test (the type is not
subclassable). -/
def unionCheck (w : World) (v : Val) : Bool := typeOf w v == B.unionType

/-- `_Py_union_args(v)`, `Objects/unionobject.c:439`: the `args` tuple of a union. -/
def unionArgs (w : World) (v : Val) : List Val :=
  match payloadOf w v with
  | some (.union xs) => xs
  | _ => []

/-- `unionbuilder_add_single_unchecked`, `Objects/unionobject.c:168`: `PyObject_Hash(arg)` and
`PySet_Contains`, then append. Classes are compared by identity, which is what the hash and
equality of `type` do; a metaclass with its own `__hash__` or `__eq__` (run as user code here)
is out of scope and reported as a gap. -/
def unionAddUnchecked (acc : List Val) (arg : Val) : M (List Val) := do
  let w ← getW
  let mt := typeOf w arg
  let cfn (f : Option SlotFn) : Bool := f == some (.c .object) || f == some (.c .type)
  if !(cfn (slotOf w mt .tp_hash) && cfn (slotOf w mt .tp_richcompare)) then gap% else
  if acc.any (·.is arg) then pure acc else pure (acc ++ [arg])

/-- `unionbuilder_add_single`, `Objects/unionobject.c:208`: `None` stands for `type(None)`, and a
union adds its members (`unionbuilder_add_tuple`, `:232`). The members of a union are never
`None` or unions, so they go straight to `unionbuilder_add_single_unchecked`. -/
def unionAddSingle (acc : List Val) (arg : Val) : M (List Val) := do
  let w ← getW
  if arg.is .none then unionAddUnchecked acc (.obj B.noneType)
  else if unionCheck w arg then (unionArgs w arg).foldlM unionAddUnchecked acc
  else unionAddUnchecked acc arg

/-- `_Py_union_type_or`, `Objects/unionobject.c:258`, the `nb_or` of `type` and of the union
type, with `is_unionable` (`:244`) and `make_union` (`:551`). Of the unionable objects the model
has `None`, classes and unions; a `types.GenericAlias` (whose arguments it does not keep) is a
gap. -/
def unionTypeOr (self other : Val) : M Val := do
  let w ← getW
  if typeOf w self == B.genericAlias || typeOf w other == B.genericAlias then gap% else
  let unionable (x : Val) : Bool := x.is .none || typeCheck w x || unionCheck w x
  if !unionable self || !unionable other then pure .notImpl else
  let acc ← unionAddSingle [] self
  let args ← unionAddSingle acc other
  match args with
  | [] => typeErr "Cannot take a Union of no types."
  | [x] => pure x
  | xs => alloc B.unionType (.union xs)

/-- Call a binary number slot function `f`. -/
def callNbBinary (rt : Rt) (s : Slot) (f : SlotFn) (a b : Val) : M Val := do
  let w ← getW
  match f with
  | .c .float => floatBinary s a b
  | .generic =>
    let op := nbOpOfSlot s
    slot1Bin rt s op.dunder op.rdunder a b []
  | .c .mappingproxy =>
    -- `mappingproxy_or`, `Objects/descrobject.c:1065`: both sides are unwrapped.
    let unwrap (x : Val) : M Val := do
      if isSubtype w (typeOf w x) B.mappingproxy then proxyMapping x else pure x
    let l ← unwrap a
    let r ← unwrap b
    rt.numberOr l r
  | .c .int =>
    match intOf w a, intOf w b with
    | some x, some y => longBinary s x y
    | _, _ => pure .notImpl
  | .c .bool =>
    match a, b with
    | .bool x, .bool y =>
      match s with
      | .nb_and => pure (.bool (x && y))
      | .nb_or => pure (.bool (x || y))
      | .nb_xor => pure (.bool (xor x y))
      | _ => gap%
    | _, _ =>
      match intOf w a, intOf w b with
      | some x, some y => longBinary s x y
      | _, _ => pure .notImpl
  | .c .type =>
    if s == .nb_or then unionTypeOr a b else gap%
  | .c .str =>
    -- `unicode_mod`: `%` formatting needs a `str` on the left. Only format strings with
    -- no conversion are modelled: `PyUnicode_Format` then checks the arguments were used.
    match strOf w a with
    | none => pure .notImpl
    | some fmt =>
      if fmt.contains '%' then gap%
      else if (slotIn w b .mp_subscript).isSome && (tupleOf w b).isNone && (strOf w b).isNone then
        pure (.str fmt)
      else
        -- `Objects/unicode_format.c:1094`: `arglen` is `-1` when `b` is not a tuple.
        match tupleOf w b with
        | some [] => pure (.str fmt)
        | some xs =>
          typeErr s!"not all arguments converted during string formatting (required 0, got {xs.length})"
        | none => typeErr "not all arguments converted during string formatting (required 0, got 1)"
  | .c .dict =>
    -- `dict_or`, `Objects/dictobject.c`, through `dict_update_arg`: a non-exact dict is first
    -- asked for `keys`, then merged directly if it has `dict_iter`.
    match dictOf w a, dictOf w b with
    | some _, some _ =>
      -- A failed update drops the copy, so its partial state cannot be seen.
      let addr ← dictCopy rt a
      dictUpdateArg rt addr b
      pure (.obj addr)
    | _, _ => pure .notImpl
  | _ => gap%

/-- `binary_op1`, `Objects/abstract.c:940`. -/
def binaryOp1 (rt : Rt) (v w' : Val) (s : Slot) : M Val := do
  let w ← getW
  let slotv := slotIn w v s
  let slotw0 : Option SlotFn :=
    if typeOf w w' != typeOf w v then
      let sw := slotIn w w' s
      if sw == slotv then none else sw
    else none
  let afterV (slotw : Option SlotFn) : M Val :=
    match slotw with
    | some sw => callNbBinary rt s sw v w'
    | none => pure .notImpl
  match slotv with
  | some sv =>
    let first : M (Option Val × Option SlotFn) :=
      match slotw0 with
      | some sw =>
        if isSubtype w (typeOf w w') (typeOf w v) then do
          let x ← callNbBinary rt s sw v w'
          match x with
          | .notImpl => pure (none, none)
          | x => pure (some x, none)
        else pure (none, slotw0)
      | none => pure (none, slotw0)
    let (early, slotw) ← first
    match early with
    | some x => pure x
    | none =>
      let x ← callNbBinary rt s sv v w'
      match x with
      | .notImpl => afterV slotw
      | x => pure x
  | none => afterV slotw0

/-- `binop_type_error`, `Objects/abstract.c:999`. -/
def binopTypeError {α : Type} (v w' : Val) (name : String) : M α := do
  let w ← getW
  typeErr s!"unsupported operand type(s) for {trunc 100 name}: '{trunc 100 (typeName w v)}' and '{trunc 100 (typeName w w')}'"

/-- `binary_op`, `Objects/abstract.c:1011`. -/
def binaryOp (rt : Rt) (v w' : Val) (s : Slot) (name : String) : M Val := do
  match ← binaryOp1 rt v w' s with
  | .notImpl => binopTypeError v w' name
  | r => pure r

/-- Python-level `str` repetition. -/
def strRepeat (s : String) (n : Int) : String :=
  String.join (List.replicate n.toNat s)

/-- Repeat a list, `n` copies. -/
def listRepeat (xs : List Val) (n : Int) : List Val :=
  (List.replicate n.toNat xs).flatten

/-- `sq_concat` of the builtin sequences. -/
def callSqConcat (rt : Rt) (f : SlotFn) (a b : Val) : M Val := do
  let w ← getW
  match f with
  | .c .str =>
    match strOf w a, strOf w b with
    | some x, some y => pure (.str (x ++ y))
    | _, _ => typeErr s!"can only concatenate str (not \"{trunc 200 (typeName w b)}\") to str"
  | .c .tuple =>
    match tupleOf w a, tupleOf w b with
    | some x, some y => pure (.tuple (x ++ y))
    | _, _ => typeErr s!"can only concatenate tuple (not \"{trunc 200 (typeName w b)}\") to tuple"
  | .c .list =>
    match listOf w a, listOf w b with
    | some x, some y => alloc B.list (.list (x ++ y))
    | _, _ => typeErr s!"can only concatenate list (not \"{trunc 200 (typeName w b)}\") to list"
  | _ =>
    let _ := rt
    gap%

/-- `sq_repeat` of the builtin sequences. -/
def callSqRepeat (f : SlotFn) (a : Val) (n : Int) : M Val := do
  let w ← getW
  let k := if n < 0 then 0 else n
  let size : Nat := match f with
    | .c .str => ((strOf w a).getD "").length
    | .c .tuple => ((tupleOf w a).getD []).length
    | .c .list => ((listOf w a).getD []).length
    | _ => 0
  -- An allocation of 2^48 items fails: `PyErr_NoMemory` in `list_repeat` and friends.
  if size != 0 && k * size ≥ 2 ^ 48 then
    if (k * size : Int) > PyLean.ssizeMax && f == .c .str then
      overflowErr "repeated string is too long"
    raiseC B.MemoryError ""
  if size != 0 && k * size > 1000000 then gap% else
  let k := if size == 0 then 0 else k
  match f with
  | .c .str => pure (.str (strRepeat ((strOf w a).getD "") k))
  | .c .tuple => pure (.tuple (listRepeat ((tupleOf w a).getD []) k))
  | .c .list => alloc B.list (.list (listRepeat ((listOf w a).getD []) k))
  | _ => gap%

/-- Append `items` to the list at `addr`. -/
def listAppendAll (addr : Addr) (items : List Val) : M Unit :=
  modObj addr fun o =>
    match o.body with
    | .list xs => { o with body := .list (xs ++ items) }
    | body => { o with body := body }

/-- The reservation of `list_extend_iter_lock_held`, `Objects/listobject.c:1317-1335`. When
`m + n` overflows the hint is ignored (:1317), so the loop still runs. Otherwise
`list_preallocate_exact` or `list_resize` fails on a size no allocator can serve. -/
def listReserve (m n : Int) : M Unit :=
  if m > PyLean.ssizeMax - n then pure ()
  else if m + n ≥ 2 ^ 48 then raiseC B.MemoryError ""
  else pure ()

/-- The loop of `list_extend_iter_lock_held`, `Objects/listobject.c:1338-1359`: each item goes
into the list as it arrives, so the items before a raising `__next__` stay, and the iterator
sees and can change the list. -/
def listExtendLoop (rt : Rt) (addr : Addr) (it : Val) : Nat → M Unit
  | 0 => raise .fuel
  | fuel + 1 => do
    match ← rt.iterNext it with
    | none => pure ()
    | some x =>
      listAppendAll addr [x]
      listExtendLoop rt addr it fuel

/-- `list_extend_iter_lock_held`, `Objects/listobject.c:1301`. -/
def listExtendIter (rt : Rt) (addr : Addr) (b : Val) : M Unit := do
  let it ← rt.getIter b
  let n ← pyLengthHint rt b 8
  let w ← getW
  listReserve ((listOf w (.obj addr)).getD []).length n
  listExtendLoop rt addr it iterFuel

/-- The keys of a dict, in order. -/
def dictKeyList (w : World) (d : Val) : List Val := ((dictOf w d).getD []).map (·.1)

/-- `_list_extend`, `Objects/listobject.c:1478`, in the order of its branches. Extending a list
with itself is `list_inplace_repeat(self, 2)` (:1483) and runs no Python code; exact lists,
tuples, dicts and `dict_keys` are read directly; anything else is iterated. -/
def listExtend (rt : Rt) (self : Val) (addr : Addr) (b : Val) : M Unit := do
  let w ← getW
  if self.is b then listAppendAll addr ((listOf w self).getD [])
  else
    match b with
    | .tuple xs => listAppendAll addr xs
    | _ =>
      if typeOf w b == B.list then listAppendAll addr ((listOf w b).getD [])
      else if typeOf w b == B.dict then listAppendAll addr (dictKeyList w b)
      else if typeOf w b == B.dictKeys then
        match payloadOf w b with
        | some (.seqIter (some d) _) => listAppendAll addr (dictKeyList w d)
        | _ => gap%
      else listExtendIter rt addr b

/-- `sq_inplace_concat` of `list`: `list_inplace_concat` extends with any iterable and
returns the list; the other sequences have only `sq_concat`. -/
def callSqInplaceConcat (rt : Rt) (f : SlotFn) (a b : Val) : M Val := do
  match f, a with
  | .c .list, .obj addr =>
    listExtend rt a addr b
    pure a
  | _, _ => callSqConcat rt f a b

/-- `sq_inplace_repeat` of `list`: `list_inplace_repeat`. -/
def callSqInplaceRepeat (f : SlotFn) (a : Val) (n : Int) : M Val := do
  match f, a with
  | .c .list, .obj addr =>
    let r ← callSqRepeat f a n
    let w ← getW
    modObj addr fun o => { o with body := .list ((listOf w r).getD []) }
    pure a
  | _, _ => callSqRepeat f a n

/-- `sequence_repeat`, `Objects/abstract.c:1157`. -/
def sequenceRepeat (rt : Rt) (f : SlotFn) (seq n : Val) : M Val := do
  let w ← getW
  if indexCheck w n then
    let count ← numberAsSsize rt n (some B.OverflowError)
    callSqRepeat f seq count
  else typeErr s!"can't multiply sequence by non-int of type '{trunc 200 (typeName w n)}'"

/-- `sequence_repeat` with the `sq_inplace_repeat` function. -/
def sequenceRepeatInplace (rt : Rt) (f : SlotFn) (seq n : Val) : M Val := do
  let w ← getW
  if indexCheck w n then
    let count ← numberAsSsize rt n (some B.OverflowError)
    callSqInplaceRepeat f seq count
  else typeErr s!"can't multiply sequence by non-int of type '{trunc 200 (typeName w n)}'"

/-- `PyNumber_Add`, `Objects/abstract.c:1138`. -/
def pyNumberAdd (rt : Rt) (v w' : Val) : M Val := do
  match ← binaryOp1 rt v w' .nb_add with
  | .notImpl =>
    let w ← getW
    match slotIn w v .sq_concat with
    | some f => callSqConcat rt f v w'
    | none => binopTypeError v w' "+"
  | r => pure r

/-- `PyNumber_Multiply`, `Objects/abstract.c:1176`. -/
def pyNumberMultiply (rt : Rt) (v w' : Val) : M Val := do
  match ← binaryOp1 rt v w' .nb_multiply with
  | .notImpl =>
    let w ← getW
    match slotIn w v .sq_repeat with
    | some f => sequenceRepeat rt f v w'
    | none =>
      match slotIn w w' .sq_repeat with
      | some f => sequenceRepeat rt f w' v
      | none => binopTypeError v w' "*"
  | r => pure r

/-- `binary_iop1`, `Objects/abstract.c:1228`. -/
def binaryIop1 (rt : Rt) (v w' : Val) (islot s : Slot) : M Val := do
  let w ← getW
  let r1 ← match slotIn w v islot with
    | some f => callInplace rt f (nbOpOfISlot islot).idunder v w'
    | none => pure Val.notImpl
  match r1 with
  | .notImpl => binaryOp1 rt v w' s
  | r => pure r
where
  nbOpOfISlot : Slot → NbOp
    | .nb_inplace_add => nbAdd | .nb_inplace_subtract => nbSub | .nb_inplace_multiply => nbMul
    | .nb_inplace_matrix_multiply => nbMatmul | .nb_inplace_remainder => nbMod
    | .nb_inplace_floor_divide => nbFloordiv | .nb_inplace_true_divide => nbTruediv
    | .nb_inplace_lshift => nbLshift | .nb_inplace_rshift => nbRshift
    | .nb_inplace_and => nbAnd | .nb_inplace_or => nbOr | .nb_inplace_xor => nbXor
    | _ => nbAdd
  /-- `SLOT1(slot_nb_inplace_*, __i*__)`, `Objects/typeobject.c:10964`. -/
  callInplace (rt : Rt) (f : SlotFn) (idunder : Name) (a b : Val) : M Val := do
    match f, a with
    | .generic, _ => vectorcallMethod rt idunder [a, b]
    | .c .dict, .obj addr =>
      -- `_PyDict_IOr`, `Objects/dictobject.c:5192`.
      dictUpdateArg rt addr b
      pure a
    | .c .mappingproxy, _ =>
      -- `mappingproxy_ior`, `Objects/descrobject.c:1077`.
      let w ← getW
      typeErr s!"'|=' is not supported by {typeName w a}; use '|' instead"
    | .c .list, .obj _ =>
      -- `update_one_slot` puts `list_inplace_concat` in `nb_inplace_add` of a list subclass:
      -- `__iadd__` has the same wrapper for `nb_inplace_add` and `sq_inplace_concat`.
      if idunder == "__iadd__" then callSqInplaceConcat rt f a b else gap%
    | _, _ => gap%

/-- `binary_iop`, `Objects/abstract.c:1260`. -/
def binaryIop (rt : Rt) (v w' : Val) (islot s : Slot) (name : String) : M Val := do
  match ← binaryIop1 rt v w' islot s with
  | .notImpl => binopTypeError v w' name
  | r => pure r

/-- `PyNumber_InPlaceAdd`, `Objects/abstract.c:1307`. -/
def pyNumberInPlaceAdd (rt : Rt) (v w' : Val) : M Val := do
  match ← binaryIop1 rt v w' .nb_inplace_add .nb_add with
  | .notImpl =>
    let w ← getW
    if hasGroup w (typeOf w v) .sequence then
      match slotIn w v .sq_inplace_concat, slotIn w v .sq_concat with
      | some f, _ => callSqInplaceConcat rt f v w'
      | none, some f => callSqConcat rt f v w'
      | none, none => binopTypeError v w' "+="
    else binopTypeError v w' "+="
  | r => pure r

/-- `PyNumber_InPlaceMultiply`, `Objects/abstract.c:1330`. Note the `else if` at `:1346`:
the right operand's `sq_repeat` is consulted only when the left operand has no
`tp_as_sequence` at all. -/
def pyNumberInPlaceMultiply (rt : Rt) (v w' : Val) : M Val := do
  match ← binaryIop1 rt v w' .nb_inplace_multiply .nb_multiply with
  | .notImpl =>
    let w ← getW
    if hasGroup w (typeOf w v) .sequence then
      match slotIn w v .sq_inplace_repeat, slotIn w v .sq_repeat with
      | some f, _ => sequenceRepeatInplace rt f v w'
      | none, some f => sequenceRepeat rt f v w'
      | none, none => binopTypeError v w' "*="
    else if hasGroup w (typeOf w w') .sequence then
      match slotIn w w' .sq_repeat with
      | some f => sequenceRepeat rt f w' v
      | none => binopTypeError v w' "*="
    else binopTypeError v w' "*="
  | r => pure r

/-- `slot_nb_power`, `Objects/typeobject.c:10851`. -/
def slotNbPower (rt : Rt) (self other modulus : Val) : M Val :=
  match modulus with
  | .none => slot1Bin rt .nb_power "__pow__" "__rpow__" self other []
  | m => slot1Bin rt .nb_power "__pow__" "__rpow__" self other [m]

/-- `long_pow` for the cases with an exact result: non-negative exponent, no modulus. -/
def longPow (w : World) (a b z : Val) : M Val :=
  match intOf w a, intOf w b, z with
  | some x, some y, .none =>
    -- `long_pow` hands negative exponents to `float_pow`.
    if y < 0 then floatPow a b .none
    else if y > 10000 then gap% else pure (.int (x ^ y.toNat))
  | some x, some y, z' =>
    match intOf w z' with
    | none => pure .notImpl
    | some m =>
      if m == 0 then valueErr "pow() 3rd argument cannot be 0"
      else if y < 0 || y > 10000 then gap%
      else pure (.int (Int.fmod (x ^ y.toNat) m))
  | _, _, _ => pure .notImpl

/-- Call `nb_power`. -/
def callNbPower (rt : Rt) (f : SlotFn) (a b c : Val) : M Val := do
  let w ← getW
  match f with
  | .generic => slotNbPower rt a b c
  | .c .int => longPow w a b c
  | .c .float => floatPow a b c
  | _ => gap%

/-- The third operand of `ternary_op`, `Objects/abstract.c:1084-1119`: its `nb_power`, read now,
unless it equals `slotv` or `slotw`; then the `TypeError`, with the type names read last. -/
def ternaryOpZ (rt : Rt) (v w' z : Val) (name : String) (slotv slotw : Option SlotFn) :
    M Val := do
  let w ← getW
  let slotz0 := slotIn w z .nb_power
  let slotz := if slotz0 == slotv || slotz0 == slotw then none else slotz0
  let x ← match slotz with
    | some f => callNbPower rt f v w' z
    | none => pure Val.notImpl
  match x with
  | .notImpl =>
    let w ← getW
    if z.is .none then
      typeErr s!"unsupported operand type(s) for {trunc 100 name}: '{trunc 100 (typeName w v)}' and '{trunc 100 (typeName w w')}'"
    else
      typeErr s!"unsupported operand type(s) for {trunc 100 name}: '{trunc 100 (typeName w v)}', '{trunc 100 (typeName w w')}', '{trunc 100 (typeName w z)}'"
  | x => pure x

/-- `if (slotw)`, `Objects/abstract.c:1075-1082`, then the third operand. -/
def ternaryOpW (rt : Rt) (v w' z : Val) (name : String) (slotv slotw : Option SlotFn) :
    M Val := do
  let x ← match slotw with
    | some f => callNbPower rt f v w' z
    | none => pure Val.notImpl
  match x with
  | .notImpl => ternaryOpZ rt v w' z name slotv slotw
  | x => pure x

/-- `ternary_op`, `Objects/abstract.c:1029-1121`. `slotv` and `slotw` are read before any call
(`:1037-1056`); with both, a right operand whose type is a subtype goes first and `slotw` is
cleared after it declines (`:1060-1067`); then `slotv` (`:1068-1073`), then `ternaryOpW`. -/
def ternaryOp (rt : Rt) (v w' z : Val) (name : String) : M Val := do
  let w ← getW
  let slotv := slotIn w v .nb_power
  let slotw0 : Option SlotFn :=
    if typeOf w w' != typeOf w v then
      let sw := slotIn w w' .nb_power
      if sw == slotv then none else sw
    else none
  match slotv with
  | some sv =>
    match slotw0 with
    | some sw =>
      if isSubtype w (typeOf w w') (typeOf w v) then
        match ← callNbPower rt sw v w' z with
        | .notImpl =>
          match ← callNbPower rt sv v w' z with
          | .notImpl => ternaryOpW rt v w' z name slotv none
          | x => pure x
        | x => pure x
      else
        match ← callNbPower rt sv v w' z with
        | .notImpl => ternaryOpW rt v w' z name slotv slotw0
        | x => pure x
    | none =>
      match ← callNbPower rt sv v w' z with
      | .notImpl => ternaryOpW rt v w' z name slotv slotw0
      | x => pure x
  | none => ternaryOpW rt v w' z name slotv slotw0

/-- `PyNumber_Power`, `Objects/abstract.c:1200`. -/
def pyNumberPower (rt : Rt) (v w' z : Val) : M Val := ternaryOp rt v w' z "** or pow()"

/-- `_PyNumber_PowerNoMod`, `Objects/abstract.c:1205-1209`: `PyNumber_Power(lhs, rhs, None)`. -/
def pyNumberPowerNoMod (rt : Rt) (lhs rhs : Val) : M Val := pyNumberPower rt lhs rhs .none

/-- `ternary_iop`, `Objects/abstract.c:1272`. `slot_nb_inplace_power` drops the third
argument (`Objects/typeobject.c:10971`). -/
def ternaryIop (rt : Rt) (v w' z : Val) : M Val := do
  let w ← getW
  let x ← match slotIn w v .nb_inplace_power with
    | some .generic => vectorcallMethod rt "__ipow__" [v, w']
    | some _ => gap%
    | none => pure Val.notImpl
  match x with
  | .notImpl => ternaryOp rt v w' z "**="
  | x => pure x

/-- `PyNumber_InPlacePower`, `Objects/abstract.c:1359-1363`: `ternary_iop` with
`nb_inplace_power`, `nb_power` and `"**="`, which `ternaryIop` fixes. -/
def pyNumberInPlacePower (rt : Rt) (v w' z : Val) : M Val := ternaryIop rt v w' z

/-- `_PyNumber_InPlacePowerNoMod`, `Objects/abstract.c:1366-1369`: `x **= y`, with `z = None`. -/
def pyNumberInPlacePowerNoMod (rt : Rt) (lhs rhs : Val) : M Val :=
  pyNumberInPlacePower rt lhs rhs .none

/-- `UNARY_FUNC`, `Objects/abstract.c:1374`. -/
def unaryFunc (rt : Rt) (s : Slot) (dunder descr : String) (o : Val) : M Val := do
  let w ← getW
  match slotIn w o s with
  | some f => callUnaryNb rt s dunder f o
  | none => typeErr s!"bad operand type for {descr}: '{trunc 200 (typeName w o)}'"

def pyNumberNegative (rt : Rt) := unaryFunc rt .nb_negative "__neg__" "unary -"
def pyNumberPositive (rt : Rt) := unaryFunc rt .nb_positive "__pos__" "unary +"
def pyNumberInvert (rt : Rt) := unaryFunc rt .nb_invert "__invert__" "unary ~"
def pyNumberAbsolute (rt : Rt) := unaryFunc rt .nb_absolute "__abs__" "abs()"

/-- `PyNumber_Check`, `Objects/abstract.c:912-919`: a non-NULL `tp_as_number` with `nb_index`,
`nb_int` or `nb_float`, or `PyComplex_Check(o)`, which is `PyObject_TypeCheck(o, &PyComplex_Type)`
(`Include/complexobject.h:13`): `complex` or a subclass. The `nb &&` test comes first, as in C;
`complex` and every heap type have a `tp_as_number`. -/
def pyNumberCheck (w : World) (o : Val) : Bool :=
  hasGroup w (typeOf w o) .number &&
    ((slotOf w (typeOf w o) .nb_index).isSome || (slotOf w (typeOf w o) .nb_int).isSome ||
      (slotOf w (typeOf w o) .nb_float).isSome || isSubtype w (typeOf w o) B.complex)

/-- `PyLong_FromString(s, &end, 10)` with its end check, for the ASCII text this model parses:
spaces (`' '`, `\t`, `\n`, `\r`), a sign, decimal digits. `none` is a text it rejects. -/
def parseIntLiteral (s : String) : Option Int :=
  let isSp (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n' || c == '\r'
  let t := ((s.toList.dropWhile isSp).reverse.dropWhile isSp).reverse
  let (neg, digits) := match t with
    | '-' :: r => (true, r)
    | '+' :: r => (false, r)
    | r => (false, r)
  if digits.isEmpty || !digits.all Char.isDigit then none
  else
    let n : Nat := digits.foldl (fun acc c => acc * 10 + (c.toNat - 48)) 0
    some (if neg then -(n : Int) else n)

/-- The text `parseIntLiteral` decides as CPython does: printable ASCII and the four spaces
above, no `_` (digit separators), at most 4300 characters (the digit limit). -/
def plainIntText (cs : List Char) : Bool :=
  cs.length ≤ 4300 && cs.all fun c =>
    c == ' ' || c == '\t' || c == '\n' || c == '\r' ||
      (decide (32 ≤ c.toNat) && decide (c.toNat < 127) && c != '_')

/-- `PyLong_FromUnicodeObject(u, 10)`, `Objects/longobject.c:3185-3212`, for the text
`plainIntText` accepts: the value, or `invalid literal for int() with base 10: %.200R` with the
`repr` of `u` itself (so a `str` subclass's `__repr__` runs). Other text (non-ASCII digits and
spaces, `_`, the digit limit) belongs to `LongObj`'s parser and is a gap here. -/
def longFromUnicode10 (rt : Rt) (u : Val) (s : String) : M Val := do
  if !plainIntText s.toList then gap% else
  match parseIntLiteral s with
  | some i => pure (.int i)
  | none =>
    let r ← rt.repr u
    valueErr s!"invalid literal for int() with base 10: {truncChars 200 r}"

/-- `_PyLong_FromBytes(s, len, 10)`, `Objects/longobject.c:3166-3183`, on the bytes of a `bytes`, a
`bytearray` or a buffer copy, through the mirror `LongObj.pyLongFromBytes` (`LongObj/FromString.lean`,
registry entry `longobj-int-bytes-grammar`) with the default limit of 4300 digits. Past 6000
digits C calls `_pylong`, which the 4300-digit limit refuses first, so the hook is never reached
(a `modelFuel` there would be a gap, not a Python outcome). A message `LongObj` marks with `~`
(text compared only up to an object) is a gap here. -/
def longFromBytes10 (bs : List Nat) : M Val :=
  match PyLean.LongObj.pyLongFromBytes (fun _ => .error .modelFuel) 4300 bs 10 with
  | .ok v => pure (.int v.toInt)
  | .error (.valueError m) => if m.startsWith "~" then gap% else valueErr m
  | .error _ => gap%

/-- A `Py_buffer` that `PyObject_GetBuffer(o, &view, PyBUF_SIMPLE)` filled: `buf[0:len]` as `data`,
and what `view.obj` is. `mv = some m` is the `_buffer_wrapper` that `slot_bf_getbuffer` installs
(`Objects/typeobject.c:11443-11451`), holding the `memoryview` `m` that `__buffer__` returned;
`mv = none` is a C exporter (`bytes`, `bytearray`, `memoryview`) whose `bf_releasebuffer` has no
Python-visible effect (`bytes` has none; `bytearray_releasebuffer`,
`Objects/bytearrayobject.c:99-106`, and `memory_releasebuf`, `Objects/memoryobject.c:1638-1644`,
only decrement an export count). -/
structure PyBuf where
  data : List Nat
  mv : Option Val

/-- `slot_bf_getbuffer`, `Objects/typeobject.c:11418-11461`: `vectorcall_method(__buffer__, self,
flags)` (its error propagates), the `TypeError` `%T.__buffer__() must return a memoryview, not %T`
unless the result is exactly a `memoryview` (`PyMemoryView_Check` is `Py_IS_TYPE`,
`Include/memoryobject.h:11`), then `PyObject_GetBuffer(ret, buffer, flags)`, which is
`memory_getbuf` (`Objects/memoryobject.c:1557-1635`). The model's memoryviews are views of a
`bytes` or `bytearray` made by the harness (`_memoryview`), never released or restricted, 1-D,
C-contiguous, with format `B`, so `memory_getbuf` with `PyBUF_SIMPLE` succeeds on them with their
bytes. -/
def slotBfGetbuffer (rt : Rt) (self : Val) (flags : Int) : M PyBuf := do
  let ret ← vectorcallMethod rt "__buffer__" [self, .int flags]
  let w ← getW
  if typeOf w ret != B.memoryview then
    typeErr s!"{objFQN w self}.__buffer__() must return a memoryview, not {objFQN w ret}"
  match payloadOf w ret with
  | some (.bytes bs) => pure ⟨bs, some ret⟩
  | _ => gap%

/-- `PyObject_GetBuffer(obj, view, PyBUF_SIMPLE)`, `Objects/abstract.c:438-458`: no `bf_getbuffer`
is the `TypeError` `a bytes-like object is required, not '%.100s'`; a class's `__buffer__` is
`slot_bf_getbuffer`; the C exporters of the model (`bytes_buffer_getbuffer`,
`Objects/bytesobject.c:1793-1798`, `bytearray_getbuffer`, `Objects/bytearrayobject.c:70-96`,
`memory_getbuf`) all succeed for `PyBUF_SIMPLE` and expose the object's bytes. -/
def pyObjectGetBuffer (rt : Rt) (o : Val) : M PyBuf := do
  let w ← getW
  match slotIn w o .bf_getbuffer with
  | none => typeErr s!"a bytes-like object is required, not '{trunc 100 (typeName w o)}'"
  | some .generic => slotBfGetbuffer rt o 0
  | some _ =>
    match payloadOf w o with
    | some (.bytes bs) => pure ⟨bs, none⟩
    | _ => gap%

/-- `PyBuffer_Release(&view)`, `Objects/abstract.c:816-829`, of a buffer `PyObject_GetBuffer(o, ..)`
filled. For the `_buffer_wrapper` of `slot_bf_getbuffer` it is `bufferwrapper_releasebuf`
(`Objects/typeobject.c:11374-11399`): the memoryview's own `memory_releasebuf` (no visible
effect), then, when `mv->view.obj != obj` and `o`'s type has `bf_releasebuffer ==
slot_bf_releasebuffer` (a class with `__release_buffer__`, read now, after the body ran),
`releasebuffer_call_python` (`:11515-11572`): `__release_buffer__(o, mv)` with the same
memoryview, a pending exception stashed and restored around it (`:11522`, `:11571`), and an
exception it raises reported as unraisable (`:11553`) and dropped. In the model `mv->view.obj` is
the `bytes` or `bytearray` the harness viewed, never `o`, whose `bf_getbuffer` is
`slot_bf_getbuffer`. -/
def pyBufferRelease (rt : Rt) (o : Val) (b : PyBuf) : M Unit := do
  match b.mv with
  | none => pure ()
  | some mv =>
    let w ← getW
    if slotIn w o .bf_releasebuffer == some .generic then
      tryM (do let _ ← vectorcallMethod rt "__release_buffer__" [o, mv]; pure ())
        fun e => match e with
          | .exc _ _ _ => pure ()
          | e => raise e

/-- `result = body; PyBuffer_Release(&view); return result;`: the release runs whether `body`
raised or not, and a Python exception of `body` survives it (`releasebuffer_call_python` stashes
and restores it). A model gap or fuel exhaustion ends everything. -/
def withRelease {α : Type} (body : M α) (rel : M Unit) : M α := fun w =>
  match body w with
  | .ok a w1 =>
    match rel w1 with
    | .ok _ w2 => .ok a w2
    | .err e w2 => .err e w2
  | .err e w1 =>
    match e with
    | .exc _ _ _ =>
      match rel w1 with
      | .ok _ w2 => .err e w2
      | .err e' w2 => .err e' w2
    | e => .err e w1

/-- `PyObject_GetBuffer(o, &view, PyBUF_SIMPLE) == 0` as a test: a Python exception from the
attempt (no `bf_getbuffer`, or `__buffer__` raising or returning a non-memoryview) is `none` and
stays pending, as C leaves it; both callers (`PyNumber_Long`, `PyFloat_FromString`) then raise
their own `TypeError` with `PyErr_Format`, which clears it first (`Python/errors.c:1226`). -/
def tryGetBuffer (rt : Rt) (o : Val) : M (Option PyBuf) :=
  tryM (do let b ← pyObjectGetBuffer rt o; pure (some b)) fun e => match e with
    | .exc _ _ _ => pure none
    | e => raise e

/-- `PyNumber_Long`, `Objects/abstract.c:1518-1599`, every branch in order: an exact `int` as it
is; `nb_int` (an `int` subclass result raises the `DeprecationWarning` and is copied, anything
else not an `int` is the `TypeError`); `nb_index` through `PyNumber_Index`; a `str` through
`PyLong_FromUnicodeObject`; a `bytes` (`:1569-1575`), then a `bytearray` (`:1577-1579`), through
`_PyLong_FromBytes`; then `PyObject_GetBuffer` (`:1581-1595`): on success the bytes are copied and
parsed by `_PyLong_FromBytes`, and the buffer released after the parse whether it raised or not;
on failure the `TypeError` (`:1597-1598`), with the type name read after `__buffer__` ran. As
for `numberIndex`, `PyLong_Check` is tested before `PyLong_CheckExact`, which selects the same
branch. -/
def pyNumberLong (rt : Rt) (o : Val) : M Val := do
  let w ← getW
  if typeOf w o == B.int then pure o
  else
    match slotIn w o .nb_int with
    | some f =>
      let result ← callUnaryNb rt .nb_int "__int__" f o
      let w ← getW
      match intOf w result with
      | none => typeErr s!"{objFQN w o}.__int__() must return an int, not {objFQN w result}"
      | some i =>
        if typeOf w result == B.int then pure result
        else do
          warnC B.DeprecationWarning (strictSubclassMsg w o result "__int__" "int")
          pure (.int i)
    | none =>
      match slotIn w o .nb_index with
      | some _ => pyNumberIndexObj rt o
      | none =>
        match strOf w o with
        | some st => longFromUnicode10 rt o st
        | none =>
          if isSubtype w (typeOf w o) B.bytes then
            match payloadOf w o with
            | some (.bytes bs) => longFromBytes10 bs
            | _ => gap%
          else if isSubtype w (typeOf w o) B.bytearray then
            match payloadOf w o with
            | some (.bytes bs) => longFromBytes10 bs
            | _ => gap%
          else
            match ← tryGetBuffer rt o with
            | some b => withRelease (longFromBytes10 b.data) (pyBufferRelease rt o b)
            | none =>
              let w ← getW
              typeErr s!"int() argument must be a string, a bytes-like object or a real number, not '{trunc 200 (typeName w o)}'"

/-- The conversion `PyFloat_FromString` applies to the text of `v` (`Objects/floatobject.c:222-223`):
`_Py_string_to_number_with_underscores` with `float_from_string_inner`, mirrored by
`Binary64.PyFloat_FromString` (which also does the `str` transformation of `:188-196`), and on
its `ValueError` the message `could not convert string to float: %R` of `v` itself, so `repr(v)`
runs (and its exception propagates, `PyErr_Format` failing). -/
def floatParse (rt : Rt) (o : Val) (a : Binary64.StrArg) : M Val :=
  match Binary64.PyFloat_FromString a with
  | .ok x => mkFloat x
  | .error (.valueError _) => do
    valueErr s!"could not convert string to float: {← rt.repr o}"
  | .error e => pyToM (.error e)

/-- `PyFloat_FromString`, `Objects/floatobject.c:179-227`, every branch in order: a `str` through
`_PyUnicode_TransformDecimalAndSpaceToASCII` (`:188-196`); a `bytes` (`:197-200`), then a
`bytearray` (`:201-204`), as they are; then `PyObject_GetBuffer` (`:205-214`), whose bytes are
copied; otherwise the `TypeError` (`:216-220`), with the type name read after `__buffer__` ran.
The text goes to `_Py_string_to_number_with_underscores` with `float_from_string_inner`
(`:222-223`), mirrored by `Binary64.PyFloat_FromString`; its `ValueError` is
`could not convert string to float: %R` of `v` itself (`:150-152`, `:166-168`,
`Python/pystrtod.c:398-400`), so `repr(v)` runs (a class's `__repr__`) before the buffer is
released (`:224`). -/
def floatFromString (rt : Rt) (o : Val) : M Val := do
  let w ← getW
  match strOf w o with
  | some s => floatParse rt o (.str (s.toList.map (·.toNat)))
  | none =>
    if isSubtype w (typeOf w o) B.bytes then
      match payloadOf w o with
      | some (.bytes bs) => floatParse rt o (.bytes bs)
      | _ => gap%
    else if isSubtype w (typeOf w o) B.bytearray then
      match payloadOf w o with
      | some (.bytes bs) => floatParse rt o (.bytes bs)
      | _ => gap%
    else
      match ← tryGetBuffer rt o with
      | some b => withRelease (floatParse rt o (.bytes b.data)) (pyBufferRelease rt o b)
      | none =>
        let w ← getW
        typeErr s!"float() argument must be a string or a real number, not '{trunc 200 (typeName w o)}'"

/-- `PyNumber_Float`, `Objects/abstract.c:1601-1658`, every branch in order: an exact `float` as
it is; `nb_float` (an exact `float` result returned, a strict subclass raising the
`DeprecationWarning` and copied, anything else the `TypeError`); `nb_index` through
`_PyNumber_Index` and `PyLong_AsDouble` (`OverflowError` past the double range); a `float`
subclass with no `nb_float`, copied; otherwise `PyFloat_FromString` (`floatFromString`). -/
def pyNumberFloat (rt : Rt) (o : Val) : M Val := do
  let w ← getW
  if typeOf w o == B.float then pure o
  else
    match slotIn w o .nb_float with
    | some f =>
      let res ← callUnaryNb rt .nb_float "__float__" f o
      let w ← getW
      if typeOf w res == B.float then pure res
      else
        match floatOf w res with
        | none =>
          typeErr s!"{objFQN w o}.__float__() must return a float, not {objFQN w res}"
        | some x => do
          warnC B.DeprecationWarning (strictSubclassMsg w o res "__float__" "float")
          mkFloat x
    | none =>
      match slotIn w o .nb_index with
      | some _ =>
        let r ← numberIndex rt o
        let w ← getW
        let x ← pyToM (Binary64.PyLong_AsDouble ((intOf w r).getD 0))
        mkFloat x
      | none =>
        match floatOf w o with
        | some x => mkFloat x
        | none => floatFromString rt o

/-- `_PyLong_Format(v, base)`, `Objects/longobject.c`, for the four bases: decimal through
`long_to_decimal_string` (with its 4300-digit limit), the others with the `0b`/`0o`/`0x`
prefix after the sign and lower-case digits. -/
def longFormat (i : Int) (base : Nat) : M Val :=
  if base == 10 then .str <$> intDecimalString i
  else
    let pre := if base == 2 then "0b" else if base == 8 then "0o" else "0x"
    pure (.str ((if i < 0 then "-" else "") ++ pre ++ String.ofList (Nat.toDigits base i.natAbs)))

/-- `PyNumber_ToBase`, `Objects/abstract.c:1661-1675`: the `SystemError` for a base other than
2, 8, 10 and 16, then `_PyNumber_Index` (its error propagating), then `_PyLong_Format`. -/
def pyNumberToBase (rt : Rt) (n : Val) (base : Int) : M Val := do
  if !(base == 2 || base == 8 || base == 10 || base == 16) then
    systemErr "PyNumber_ToBase: base must be 2, 8, 10 or 16"
  else
    let index ← numberIndex rt n
    let w ← getW
    longFormat ((intOf w index).getD 0) base.toNat

/-- `slot_sq_contains`, `sq_item`, ... use these. `PySequence_Check`,
`Objects/abstract.c:1681`. -/
def pySequenceCheck (w : World) (s : Val) : Bool :=
  (dictOf w s).isNone && (slotIn w s .sq_item).isSome

/-- `PyMapping_Check`, `Objects/abstract.c:2269`. -/
def pyMappingCheck (w : World) (o : Val) : Bool := (slotIn w o .mp_subscript).isSome

/-- `PySequence_Concat`, `Objects/abstract.c:1720-1744`: the left operand's `sq_concat`; without
it, when both operands pass `PySequence_Check`, `binary_op1` with `nb_add`; a declined or missing
`+` is the `TypeError` `'<type>' object can't be concatenated`, the type name read last. -/
def pySequenceConcat (rt : Rt) (s o : Val) : M Val := do
  let w ← getW
  match slotIn w s .sq_concat with
  | some f => callSqConcat rt f s o
  | none =>
    let r ← if pySequenceCheck w s && pySequenceCheck w o then binaryOp1 rt s o .nb_add
      else pure Val.notImpl
    match r with
    | .notImpl =>
      let w ← getW
      typeErr s!"'{trunc 200 (typeName w s)}' object can't be concatenated"
    | x => pure x

/-- `PySequence_Repeat`, `Objects/abstract.c:1746-1775`: the operand's `sq_repeat` with the
`Py_ssize_t` count; without it, for a sequence, `binary_op1(o, int(count))` with `nb_multiply`;
a declined or missing `*` is the `TypeError` `'<type>' object can't be repeated`. -/
def pySequenceRepeat (rt : Rt) (o : Val) (count : Int) : M Val := do
  let w ← getW
  match slotIn w o .sq_repeat with
  | some f => callSqRepeat f o count
  | none =>
    let r ← if pySequenceCheck w o then binaryOp1 rt o (.int count) .nb_multiply
      else pure Val.notImpl
    match r with
    | .notImpl =>
      let w ← getW
      typeErr s!"'{trunc 200 (typeName w o)}' object can't be repeated"
    | x => pure x

/-- `PySequence_InPlaceConcat`, `Objects/abstract.c:1777-1804`: `sq_inplace_concat`, else
`sq_concat`, else for two sequences `binary_iop1` with `nb_inplace_add` and `nb_add`; then the
`TypeError` `'<type>' object can't be concatenated`. -/
def pySequenceInPlaceConcat (rt : Rt) (s o : Val) : M Val := do
  let w ← getW
  match slotIn w s .sq_inplace_concat with
  | some f => callSqInplaceConcat rt f s o
  | none =>
    match slotIn w s .sq_concat with
    | some f => callSqConcat rt f s o
    | none =>
      let r ← if pySequenceCheck w s && pySequenceCheck w o then
          binaryIop1 rt s o .nb_inplace_add .nb_add
        else pure Val.notImpl
      match r with
      | .notImpl =>
        let w ← getW
        typeErr s!"'{trunc 200 (typeName w s)}' object can't be concatenated"
      | x => pure x

/-- `PySequence_InPlaceRepeat`, `Objects/abstract.c:1806-1838`: `sq_inplace_repeat`, else
`sq_repeat`, else for a sequence `binary_iop1(o, int(count))` with `nb_inplace_multiply` and
`nb_multiply`; then the `TypeError` `'<type>' object can't be repeated`. -/
def pySequenceInPlaceRepeat (rt : Rt) (o : Val) (count : Int) : M Val := do
  let w ← getW
  match slotIn w o .sq_inplace_repeat with
  | some f => callSqInplaceRepeat f o count
  | none =>
    match slotIn w o .sq_repeat with
    | some f => callSqRepeat f o count
    | none =>
      let r ← if pySequenceCheck w o then
          binaryIop1 rt o (.int count) .nb_inplace_multiply .nb_multiply
        else pure Val.notImpl
      match r with
      | .notImpl =>
        let w ← getW
        typeErr s!"'{trunc 200 (typeName w o)}' object can't be repeated"
      | x => pure x

/-- `slot_sq_item`, `Objects/typeobject.c:10748`, and `sq_item` of builtin sequences. -/
def callSqItem (rt : Rt) (f : SlotFn) (s : Val) (i : Int) : M Val := do
  let w ← getW
  let at' (xs : List Val) (msg : String) : M Val :=
    if i < 0 then indexErr msg else
    match xs[i.toNat]? with
    | some x => pure x
    | none => indexErr msg
  match f with
  | .generic => vectorcallMethod rt "__getitem__" [s, .int i]
  | .c .tuple => at' ((tupleOf w s).getD []) "tuple index out of range"
  | .c .list => at' ((listOf w s).getD []) "list index out of range"
  | .c .str =>
    at' (((strOf w s).getD "").toList.map fun c => Val.str c.toString) "string index out of range"
  | _ => gap%

/-- Call `mp_subscript`. Builtin sequences take integer indices; slices belong to the
`RangeSlice` and `Sequences` modules. -/
def callMpSubscript (rt : Rt) (f : SlotFn) (o key : Val) : M Val := do
  let w ← getW
  let bySeq (slotF : SlotFn) (kind : String) : M Val := do
    if indexCheck w key then
      let i ← numberAsSsize rt key (some B.IndexError)
      let n ← callLen rt slotF o
      callSqItem rt slotF o (if i < 0 then i + n else i)
    else if kind == "str" then
      typeErr s!"string indices must be integers, not '{trunc 200 (typeName w key)}'"
    else
      typeErr s!"{kind} indices must be integers or slices, not {trunc 200 (typeName w key)}"
  match f with
  | .generic => vectorcallMethod rt "__getitem__" [o, key]
  | .c .list => bySeq f "list"
  | .c .tuple => bySeq f "tuple"
  | .c .str => bySeq f "str"
  | .c .dict =>
    -- `_PyDict_Subscript`, `Objects/dictobject.c:3786`.
    let h ← dictHashKey rt key
    let found ← match o with
      | .obj a =>
        match ← dictProbe rt a key h iterFuel with
        | some i =>
          let w ← getW
          pure (((dictEntries w a)[i]?).map (·.2))
        | none => pure none
      | _ => gap%
    match found with
    | some v => pure v
    | none =>
      let w ← getW
      let missing ← if typeOf w o == B.dict then pure none else lookupSpecial rt o "__missing__"
      match missing with
      | some m => rt.call m [key] []
      | none =>
        let x ← alloc B.KeyError (.exc { args := [key] })
        raise (.exc B.KeyError "" (some x))
  | .c .mappingproxy =>
    -- `mappingproxy_getitem`, `Objects/descrobject.c:1052`.
    let m ← proxyMapping o
    rt.getItem m key
  | _ => gap%

/-- `PySequence_GetItem`, `Objects/abstract.c:1841`. -/
def pySequenceGetItem (rt : Rt) (s : Val) (i : Int) : M Val := do
  let w ← getW
  match slotIn w s .sq_item with
  | some f =>
    let i' ← if i < 0 then
        match slotIn w s .sq_length with
        | some lf => do
          let l ← callLen rt lf s
          pure (i + l)
        | none => pure i
      else pure i
    callSqItem rt f s i'
  | none =>
    match slotIn w s .mp_subscript with
    | some _ => typeErr s!"{trunc 200 (typeName w s)} is not a sequence"
    | none => typeErr s!"'{trunc 200 (typeName w s)}' object does not support indexing"

/-- `PyObject_GetItem`, `Objects/abstract.c:155-206`. `type[int]` is `Py_GenericAlias(o, key)`,
`:188-190`, an object of `types.GenericAlias` whose arguments this model does not keep. -/
def pyGetItem (rt : Rt) (o key : Val) : M Val := do
  let w ← getW
  -- `:161-165`
  match slotIn w o .mp_subscript with
  | some f => callMpSubscript rt f o key
  | none =>
    -- `:168-180`
    match slotIn w o .sq_item with
    | some _ =>
      if indexCheck w key then
        let v ← numberAsSsize rt key (some B.IndexError)
        pySequenceGetItem rt o v
      else
        typeErr s!"sequence index must be integer, not '{trunc 200 (typeName w key)}'"
    | none =>
      -- `:183-203`
      match asType w o with
      | some oa =>
        if oa == B.type then alloc B.genericAlias .plain else
        let meth ← rt.getOptionalAttr o "__class_getitem__"
        -- `tp_name` is read after the lookup, which may run Python code (`:201`).
        let w ← getW
        match meth with
        | some m =>
          if m.is .none then typeErr s!"type '{trunc 200 (tpName w oa)}' is not subscriptable"
          else rt.call m [key] []
        | none => typeErr s!"type '{trunc 200 (tpName w oa)}' is not subscriptable"
      | none => typeErr s!"'{trunc 200 (typeName w o)}' object is not subscriptable"

/-- `slot_mp_ass_subscript`/`slot_sq_ass_item` and the list and dict `mp_ass_subscript`. -/
def callAssSubscript (rt : Rt) (f : SlotFn) (o key : Val) (value : Option Val) : M Unit := do
  let w ← getW
  match f with
  | .generic =>
    match value with
    | none => let _ ← vectorcallMethod rt "__delitem__" [o, key]
    | some v => let _ ← vectorcallMethod rt "__setitem__" [o, key, v]
  | .c .dict =>
    -- `_PyDict_StoreSubscript`, `Objects/dictobject.c:3797`: `PyDict_SetItem` or `PyDict_DelItem`.
    let h ← dictHashKey rt key
    match o with
    | .obj a =>
      match value with
      | some v => dictSetKnownHash rt a key h v
      | none =>
        match ← dictProbe rt a key h iterFuel with
        | some i => dictDelAt a i h
        | none =>
          let x ← alloc B.KeyError (.exc { args := [key] })
          raise (.exc B.KeyError "" (some x))
    | _ => gap%
  | .c .list =>
    let xs := (listOf w o).getD []
    if indexCheck w key then
      let i ← numberAsSsize rt key (some B.IndexError)
      let i := if i < 0 then i + xs.length else i
      if i < 0 || i ≥ xs.length then indexErr "list assignment index out of range" else
      match o, value with
      | .obj a, some v => modObj a fun ob => { ob with body := .list (xs.set i.toNat v) }
      | .obj a, none => modObj a fun ob => { ob with body := .list (xs.eraseIdx i.toNat) }
      | _, _ => gap%
    else typeErr s!"list indices must be integers or slices, not {trunc 200 (typeName w key)}"
  | _ => gap%

/-- Call `sq_ass_item` with a `Py_ssize_t` index: `slot_sq_ass_item`,
`Objects/typeobject.c`, calls `__setitem__(self, index, value)` or `__delitem__(self, index)`;
`list_ass_item`, `Objects/listobject.c:1159-1190`, takes the index as it is, with no
negative-index adjustment. -/
def callSqAssItem (rt : Rt) (f : SlotFn) (s : Val) (i : Int) (value : Option Val) : M Unit := do
  let w ← getW
  match f with
  | .generic =>
    match value with
    | none => let _ ← vectorcallMethod rt "__delitem__" [s, .int i]
    | some v => let _ ← vectorcallMethod rt "__setitem__" [s, .int i, v]
  | .c .list =>
    let xs := (listOf w s).getD []
    if i < 0 || i ≥ xs.length then indexErr "list assignment index out of range" else
    match s, value with
    | .obj a, some v => modObj a fun ob => { ob with body := .list (xs.set i.toNat v) }
    | .obj a, none => modObj a fun ob => { ob with body := .list (xs.eraseIdx i.toNat) }
    | _, _ => gap%
  | _ => gap%

/-- `PySequence_SetItem`/`PySequence_DelItem`, `Objects/abstract.c:1893-1923`, `:1926-1956`. -/
def pySequenceSetItem (rt : Rt) (s : Val) (i : Int) (value : Option Val) : M Unit := do
  let w ← getW
  let verb := match value with
    | some _ => "does not support item assignment"
    | none => "doesn't support item deletion"
  match slotIn w s .sq_ass_item with
  | some f =>
    let i' ← if i < 0 then
        match slotIn w s .sq_length with
        | some lf => do
          let l ← callLen rt lf s
          pure (i + l)
        | none => pure i
      else pure i
    callSqAssItem rt f s i' value
  | none =>
    match slotIn w s .mp_ass_subscript with
    | some _ => typeErr s!"{trunc 200 (typeName w s)} is not a sequence"
    | none => typeErr s!"'{trunc 200 (typeName w s)}' object {verb}"

/-- `PyObject_SetItem` and `PyObject_DelItem`, `Objects/abstract.c:236`, `:270`. -/
def pySetItem (rt : Rt) (o key : Val) (value : Option Val) : M Unit := do
  let w ← getW
  let verb := match value with
    | some _ => "assignment"
    | none => "deletion"
  match slotIn w o .mp_ass_subscript with
  | some f => callAssSubscript rt f o key value
  | none =>
    if hasGroup w (typeOf w o) .sequence then
      if indexCheck w key then
        let v ← numberAsSsize rt key (some B.IndexError)
        pySequenceSetItem rt o v value
      else if (slotIn w o .sq_ass_item).isSome then
        typeErr s!"sequence index must be integer, not '{trunc 200 (typeName w key)}'"
      else typeErr s!"'{trunc 200 (typeName w o)}' object does not support item {verb}"
    else typeErr s!"'{trunc 200 (typeName w o)}' object does not support item {verb}"

/-- `PySeqIter_New`, `Objects/iterobject.c`. -/
def pySeqIterNew (seq : Val) : M Val := alloc B.seqIter (.seqIter (some seq) 0)

/-- `has_dunder_getitem`, `Objects/typeobject.c:11184-11194`: whether `lookup_maybe_method` found
`__getitem__`. An exception from the lookup (a raising `__get__`) is left set and the result is
`0`; its only caller, `slot_tp_iter`, then replaces it with its own `TypeError`
(`PyErr_Format` clears the pending error, `Python/errors.c:1226`), so here it is dropped. -/
def hasDunderGetitem (rt : Rt) (self : Val) : M Bool :=
  tryM (do
      match ← lookupMethodEx rt self "__getitem__" false with
      | .missing => pure false
      | _ => pure true)
    fun e => match e with
      | .exc _ _ _ => pure false
      | e => raise e

/-- `slot_tp_iter`, `Objects/typeobject.c:11197-11216`. `attr_is_none` is tested before
`has_dunder_getitem` (`:11208`), so `__iter__ = None` never looks up `__getitem__`. -/
def slotTpIter (rt : Rt) (self : Val) : M Val := do
  let m ← maybeCallSpecial rt self "__iter__" [] true
  match m with
  | .res r => pure r
  | m =>
    let attrIsNone := match m with
      | .isNone => true
      | _ => false
    let notIter : M Val := do
      let w ← getW
      typeErr s!"'{trunc 200 (typeName w self)}' object is not iterable"
    if attrIsNone then notIter
    else if !(← hasDunderGetitem rt self) then notIter
    else pySeqIterNew self

/-- Call the `tp_iter` function `f`. -/
def callIter (rt : Rt) (f : SlotFn) (o : Val) : M Val := do
  match f with
  | .generic => slotTpIter rt o
  | .c .list => alloc B.listIter (.seqIter (some o) 0)
  | .c .dict =>
    let w ← getW
    let keys ← alloc B.list (.list (((dictOf w o).getD []).map (·.1)))
    alloc B.dictKeyIter (.seqIter (some keys) 0)
  | .c .dictKeys =>
    -- `dictkeys_iter`, `Objects/dictobject.c:6592`: a key iterator over the view's dict.
    let w ← getW
    match o with
    | .obj a =>
      match w.get a with
      | .val { body := .seqIter (some d) _, .. } =>
        let keys ← alloc B.list (.list (((dictOf w d).getD []).map (·.1)))
        alloc B.dictKeyIter (.seqIter (some keys) 0)
      | _ => gap%
    | _ => gap%
  | .c .tuple => alloc B.tupleIter (.seqIter (some o) 0)
  | .c .str =>
    -- `unicode_iter`, `Objects/unicodeobject.c`: compact ASCII has an iterator of its own, and an
    -- instance of a subclass is not compact.
    let ascii := match o with
      | .str s => s.toList.all (·.toNat < 128)
      | _ => false
    alloc (if ascii then B.strIter else B.strIterU) (.seqIter (some o) 0)
  | .c .mappingproxy =>
    -- `mappingproxy_getiter`, `Objects/descrobject.c:1197`.
    let m ← proxyMapping o
    rt.getIter m
  | .c .seqIter | .c .listIter | .c .tupleIter | .c .strIter => pure o
  | _ => gap%

/-- `PyIter_Check`, `Objects/abstract.c:2856`. -/
def pyIterCheck (w : World) (o : Val) : Bool :=
  match slotOf w (typeOf w o) .tp_iternext with
  | none | some .nextNotImpl => false
  | some _ => true

/-- `PyObject_GetIter`, `Objects/abstract.c:2813`. -/
def pyGetIter (rt : Rt) (o : Val) : M Val := do
  let w ← getW
  match slotOf w (typeOf w o) .tp_iter with
  | none =>
    if pySequenceCheck w o then pySeqIterNew o
    else typeErr s!"'{trunc 200 (typeName w o)}' object is not iterable"
  | some f =>
    let res ← callIter rt f o
    let w ← getW
    if pyIterCheck w res then pure res
    else typeErr s!"{objFQN w o}.__iter__() must return an iterator, not {objFQN w res}"

/-- `iter_iternext`, `Objects/iterobject.c:53`. `none` is NULL with no exception. -/
def seqIterNext (rt : Rt) (a : Addr) : M (Option Val) := do
  let w ← getW
  match w.get a with
  | .val { body := .seqIter none _, .. } => pure none
  | .val { body := .seqIter (some seq) i, .. } =>
    if i == PyLean.ssizeMax then overflowErr "iter index too large" else
    let clear : M (Option Val) := do
      modObj a fun o => { o with body := .seqIter none i }
      pure none
    tryM (do
        let r ← pySequenceGetItem rt seq i
        modObj a fun o => { o with body := .seqIter (some seq) (i + 1) }
        pure (some r))
      fun e => do
        let w ← getW
        if excMatches w e B.IndexError || excMatches w e B.StopIteration then clear
        else raise e
  | _ => gap%

/-- `listiter_next`/`tupleiter_next`/`unicodeiter_next`: stop at the end of the sequence
and drop the reference, `Objects/listobject.c:4089`. -/
def builtinIterNext (rt : Rt) (f : SlotFn) (a : Addr) : M (Option Val) := do
  let w ← getW
  match w.get a with
  | .val { body := .seqIter none _, .. } => pure none
  | .val { body := .seqIter (some seq) i, .. } =>
    let itemF : SlotFn := match f with
      | .c .listIter => .c .list
      | .c .tupleIter => .c .tuple
      | _ => .c .str
    let n ← callLen rt itemF seq
    if i < n then
      let r ← callSqItem rt itemF seq i
      modObj a fun o => { o with body := .seqIter (some seq) (i + 1) }
      pure (some r)
    else
      modObj a fun o => { o with body := .seqIter none i }
      pure none
  | _ => gap%

/-- Call `tp_iternext`; `none` is NULL with no exception set. -/
def callIterNext (rt : Rt) (f : SlotFn) (it : Val) : M (Option Val) := do
  let w ← getW
  match f, it with
  | .generic, _ => some <$> vectorcallMethod rt "__next__" [it]
  | .nextNotImpl, _ => typeErr s!"'{trunc 200 (typeName w it)}' object is not iterable"
  | .c .seqIter, .obj a => seqIterNext rt a
  | .c .listIter, .obj a | .c .tupleIter, .obj a | .c .strIter, .obj a =>
    builtinIterNext rt f a
  | _, _ => gap%

/-- `iternext` and `PyIter_Next`, `Objects/abstract.c:2873`, `:2923`. -/
def pyIterNext (rt : Rt) (it : Val) : M (Option Val) := do
  let w ← getW
  match slotOf w (typeOf w it) .tp_iternext with
  | some f => catchMatch B.StopIteration (callIterNext rt f it) (pure none)
  | none => gap%

/-- `PyAIter_Check`, `Objects/abstract.c:2863-2870`: `tp_as_async` with an `am_anext` other than
`_PyObject_NextNotImplemented`. -/
def pyAIterCheck (w : World) (o : Val) : Bool :=
  match slotIn w o .am_anext with
  | none | some .nextNotImpl => false
  | some _ => true

/-- `PyObject_GetAIter`, `Objects/abstract.c:2836-2853`: no `am_aiter` is the `TypeError`;
otherwise `am_aiter` (for a class, `slot_am_aiter`, which calls `__aiter__`), and a result that
fails `PyAIter_Check` is the `TypeError` `%T.__aiter__() must return an async iterator, not %T`.
-/
def pyGetAIter (rt : Rt) (o : Val) : M Val := do
  let w ← getW
  match slotIn w o .am_aiter with
  | none => typeErr s!"'{trunc 200 (typeName w o)}' object is not an async iterable"
  | some _ =>
    let it ← vectorcallMethod rt "__aiter__" [o]
    let w ← getW
    if pyAIterCheck w it then pure it
    else typeErr s!"{objFQN w o}.__aiter__() must return an async iterator, not {objFQN w it}"

/-- `PyIter_NextItem`, `Objects/abstract.c:2899-2912`: no `tp_iternext` is the `TypeError`,
otherwise the static `iternext` (`:2873-2893`), which is `pyIterNext`. -/
def pyIterNextItem (rt : Rt) (it : Val) : M (Option Val) := do
  let w ← getW
  match slotOf w (typeOf w it) .tp_iternext with
  | none => typeErr s!"expected an iterator, got '{typeFQN w (typeOf w it)}'"
  | some _ => pyIterNext rt it

/-- `PySequence_List` by iteration; `fuel` bounds the loop. -/
def collectIter (rt : Rt) (it : Val) : Nat → M (List Val)
  | 0 => raise .fuel
  | fuel + 1 => do
    match ← rt.iterNext it with
    | none => pure []
    | some x =>
      let rest ← collectIter rt it fuel
      pure (x :: rest)

/-- `PySequence_Tuple`, `Objects/abstract.c:2005`, items only. The eight-item stack
buffer of `:2030` changes nothing visible. -/
def pySequenceTuple (rt : Rt) (v : Val) : M (List Val) := do
  match v with
  | .tuple xs => pure xs
  | _ =>
    let w ← getW
    match listOf w v, typeOf w v == B.list with
    | some xs, true => pure xs
    | _, _ =>
      let it ← rt.getIter v
      collectIter rt it iterFuel

/-- `PySequence_List`, `Objects/abstract.c:2081`, items only, through `list_extend`
(`Objects/listobject.c`): exact lists and tuples are copied, anything else is iterated
after `PyObject_LengthHint(iterable, 8)` sizes the result. The hint is observable: it
calls `__len__` or `__length_hint__`. -/
def pySequenceList (rt : Rt) (v : Val) : M (List Val) := do
  let w ← getW
  match v with
  | .tuple xs => pure xs
  | _ =>
    match listOf w v, typeOf w v == B.list with
    | some xs, true => pure xs
    | _, _ =>
      let it ← rt.getIter v
      let n ← pyLengthHint rt v 8
      -- `list_preallocate_exact`: a size no allocator can serve.
      if n ≥ 2 ^ 48 then raiseC B.MemoryError ""
      collectIter rt it iterFuel

/-- The three operations of `_PySequence_IterSearch`. -/
inductive IterSearchOp where
  | count | index | contains
  deriving DecidableEq, Repr

/-- `++n` on a `Py_ssize_t`, `Objects/abstract.c:2210`: at `PY_SSIZE_T_MAX` it wraps to
`PY_SSIZE_T_MIN` (CPython is built with `-fwrapv`). -/
def ssizeInc (n : Int) : Int := if n == PyLean.ssizeMax then PyLean.ssizeMin else n + 1

/-- The loop of `_PySequence_IterSearch`, `Objects/abstract.c:2165-2219`, from its counter `n`
and the `wrapped` flag of `PY_ITERSEARCH_INDEX`; the result is the function's return value.
`PyIter_Next` and `PyObject_RichCompareBool` are the runtime's, so both may raise and re-enter.
`fuel` bounds the loop; running out is not a Python outcome. -/
def iterSearchLoop (rt : Rt) (it obj : Val) (op : IterSearchOp) : Nat → Int → Bool → M Int
  | 0, _, _ => raise .fuel
  | fuel + 1, n, wrapped => do
    -- `:2168-2173`: `NULL` with an exception set is `Fail`, without one the end of the loop.
    match ← rt.iterNext it with
    | none =>
      -- `:2214-2219`
      if op != .index then pure n
      else valueErr "sequence.index(x): x not in sequence"
    | some item =>
      -- `:2175-2178`
      let cmp ← richCompareBool rt item obj .eq
      if cmp then
        match op with
        | .count =>
          -- `:2181-2187`
          if n == PyLean.ssizeMax then overflowErr "count exceeds C integer size"
          else iterSearchLoop rt it obj op fuel (n + 1) wrapped
        | .index =>
          -- `:2190-2196`
          if wrapped then overflowErr "index exceeds C integer size" else pure n
        | .contains =>
          -- `:2198-2200`
          pure 1
      else if op == .index then
        -- `:2207-2211`
        iterSearchLoop rt it obj op fuel (ssizeInc n) (wrapped || n == PyLean.ssizeMax)
      else iterSearchLoop rt it obj op fuel n wrapped

/-- `_PySequence_IterSearch`, `Objects/abstract.c:2138-2227`. -/
def pySequenceIterSearch (rt : Rt) (seq obj : Val) (op : IterSearchOp) : M Int := do
  -- `:2149-2162`: a `TypeError` (or subclass) from `PyObject_GetIter` is replaced.
  let it ← tryM (rt.getIter seq) fun e => do
    let w ← getW
    if excMatches w e B.TypeError then
      if op == .contains then
        typeErr s!"argument of type '{trunc 200 (typeName w seq)}' is not a container or iterable"
      else
        typeErr s!"argument of type '{trunc 200 (typeName w seq)}' is not iterable"
    else raise e
  iterSearchLoop rt it obj op iterFuel 0 false

/-- `slot_sq_contains`, `Objects/typeobject.c:10791`. -/
def slotSqContains (rt : Rt) (self value : Val) : M Bool := do
  match ← maybeCallSpecial rt self "__contains__" [value] true with
  | .isNone =>
    let w ← getW
    typeErr s!"'{trunc 200 (typeName w self)}' object is not a container"
  | .missing =>
    let r ← pySequenceIterSearch rt self value .contains
    pure (r != 0)
  | .res r => rt.isTrue r

/-- `list_contains`/`tuple_contains`: identity-or-equality search. -/
def anyEq (rt : Rt) (x : Val) : List Val → M Bool
  | [] => pure false
  | y :: ys => do
    if ← richCompareBool rt y x .eq then pure true else anyEq rt x ys

/-- `PyUnicode_Contains`. -/
def strContains (s t : List Char) : Bool :=
  match s with
  | [] => t.isEmpty
  | _ :: rest => t.isPrefixOf s || strContains rest t

/-- Call `sq_contains`. -/
def callContains (rt : Rt) (f : SlotFn) (seq ob : Val) : M Bool := do
  let w ← getW
  match f with
  | .generic => slotSqContains rt seq ob
  | .c .tuple => anyEq rt ob ((tupleOf w seq).getD [])
  | .c .list => anyEq rt ob ((listOf w seq).getD [])
  | .c .dict =>
    -- `PyDict_Contains`, `Objects/dictobject.c:5248`.
    let h ← dictHashKey rt ob
    match seq with
    | .obj a => pure (← dictProbe rt a ob h iterFuel).isSome
    | _ => gap%
  | .c .mappingproxy =>
    -- `mappingproxy_contains`, `Objects/descrobject.c:1089`: `PyDict_Contains` on an exact
    -- dict is the `sq_contains` of that dict.
    let m ← proxyMapping seq
    rt.contains m ob
  | .c .dictKeys =>
    -- `dictkeys_contains`, `Objects/dictobject.c`: the dict's own table, never an override.
    match payloadOf w seq with
    | some (.seqIter (some (.obj d)) _) =>
      let h ← dictHashKey rt ob
      pure (← dictProbe rt d ob h iterFuel).isSome
    | _ => gap%
  | .c .str =>
    match strOf w ob with
    | some t => pure (strContains ((strOf w seq).getD "").toList t.toList)
    | none =>
      -- `PyUnicode_Contains`, `Objects/unicodeobject.c:11305-11309`: `%.100s`.
      typeErr s!"'in <string>' requires string as left operand, not {trunc 100 (typeName w ob)}"
  | _ => gap%

/-- `PySequence_Contains`, `Objects/abstract.c:2240`. -/
def pySequenceContains (rt : Rt) (seq ob : Val) : M Bool := do
  let w ← getW
  match slotIn w seq .sq_contains with
  | some f => callContains rt f seq ob
  | none =>
    let r ← pySequenceIterSearch rt seq ob .contains
    pure (r != 0)

/-! ## `isinstance` and `issubclass` -/

/-- `abstract_get_bases`, `Objects/abstract.c:2522`. -/
def abstractGetBases (rt : Rt) (cls : Val) : M (Option (List Val)) := do
  match ← rt.getOptionalAttr cls "__bases__" with
  | none => pure none
  | some b =>
    let w ← getW
    pure (tupleOf w b)

mutual
  /-- `abstract_issubclass`, `Objects/abstract.c:2536`. `fuel` stands in for the
  recursion limit and bounds the loop. -/
  def abstractIssubclass (rt : Rt) (fuel : Nat) (derived cls : Val) : M Bool :=
    match fuel with
    | 0 => raise .fuel
    | fuel + 1 => do
      if derived.is cls then return true
      match ← abstractGetBases rt derived with
      | none => pure false
      | some [] => pure false
      | some [b] => abstractIssubclass rt fuel b cls
      | some bs => abstractAny rt fuel bs cls
  /-- The `for` at `Objects/abstract.c:2575`. -/
  def abstractAny (rt : Rt) (fuel : Nat) (bs : List Val) (cls : Val) : M Bool :=
    match bs with
    | [] => pure false
    | b :: rest => do
      if ← abstractIssubclass rt fuel b cls then pure true
      else
        match fuel with
        | 0 => raise .fuel
        | fuel + 1 => abstractAny rt fuel rest cls
end

/-- `check_class`, `Objects/abstract.c:2587`: `false` raises. -/
def checkClass (rt : Rt) (cls : Val) (error : String) : M Unit := do
  match ← abstractGetBases rt cls with
  | none => typeErr error
  | some _ => pure ()

/-- Recursion bound for class walks. A model limit: the interpreter would raise
`RecursionError` first. -/
def walkFuel : Nat := 2000

/-- `object_isinstance`, `Objects/abstract.c:2603`. -/
def objectIsinstance (rt : Rt) (inst cls : Val) : M Bool := do
  let w ← getW
  match asType w cls with
  | some ca =>
    if isSubtype w (typeOf w inst) ca then pure true
    else
      match ← rt.getOptionalAttr inst "__class__" with
      | none => pure false
      | some icls =>
        let w ← getW
        match asType w icls with
        | some ia =>
          if ia != typeOf w inst then pure (isSubtype w ia ca) else pure false
        | none => pure false
  | none =>
    checkClass rt cls "isinstance() arg 2 must be a type, a tuple of types, or a union"
    match ← rt.getOptionalAttr inst "__class__" with
    | none => pure false
    | some icls => abstractIssubclass rt walkFuel icls cls

/-- `object_recursive_isinstance`, `Objects/abstract.c:2639-2700`. `fuel` stands in for
`_Py_EnterRecursiveCallTstate`; running out is not a Python outcome. -/
def objectRecursiveIsinstance (rt : Rt) : Nat → Val → Val → M Bool
  | 0, _, _ => raise .fuel
  | fuel + 1, inst, cls => do
    let w ← getW
    -- `:2642-2644`: `Py_IS_TYPE(inst, cls)`, a pointer comparison.
    if (Val.obj (typeOf w inst)).is cls then return true
    -- `:2647-2649`
    if typeOf w cls == B.type then return ← objectIsinstance rt inst cls
    -- `:2651-2653`: a union is replaced by its `args` tuple.
    let cls := if unionCheck w cls then Val.tuple (unionArgs w cls) else cls
    -- `:2655-2672`
    match tupleOf w cls with
    | some xs =>
      anyTuple fuel inst xs
    | none =>
      match ← lookupSpecial rt cls "__instancecheck__" with
      | some checker =>
        let res ← rt.call checker [inst] []
        rt.isTrue res
      | none => objectIsinstance rt inst cls
where
  anyTuple (fuel : Nat) (inst : Val) : List Val → M Bool
    | [] => pure false
    | x :: xs => do
      if ← objectRecursiveIsinstance rt fuel inst x then pure true else anyTuple fuel inst xs

/-- `PyObject_IsInstance`, `Objects/abstract.c:2704`. -/
def pyIsInstance (rt : Rt) (inst cls : Val) : M Bool :=
  objectRecursiveIsinstance rt walkFuel inst cls

/-- `recursive_issubclass`, `Objects/abstract.c:2712-2729`. -/
def recursiveIssubclass (rt : Rt) (derived cls : Val) : M Bool := do
  let w ← getW
  match asType w cls, asType w derived with
  | some c, some d => pure (isSubtype w d c)
  | _, _ =>
    checkClass rt derived "issubclass() arg 1 must be a class"
    -- `:2722-2726`: a union is not asked for `__bases__`.
    let w ← getW
    if !unionCheck w cls then
      checkClass rt cls "issubclass() arg 2 must be a class, a tuple of classes, or a union"
    abstractIssubclass rt walkFuel derived cls

/-- `object_issubclass`, `Objects/abstract.c:2732`. -/
def objectIssubclass (rt : Rt) : Nat → Val → Val → M Bool
  | 0, _, _ => raise .fuel
  | fuel + 1, derived, cls => do
    let w ← getW
    if typeOf w cls == B.type then
      if derived.is cls then return true
      return ← recursiveIssubclass rt derived cls
    -- `:2744-2746`: a union is replaced by its `args` tuple.
    let cls := if unionCheck w cls then Val.tuple (unionArgs w cls) else cls
    match tupleOf w cls with
    | some xs => anyTuple fuel derived xs
    | none =>
      match ← lookupSpecial rt cls "__subclasscheck__" with
      | some checker =>
        let res ← rt.call checker [derived] []
        rt.isTrue res
      | none => recursiveIssubclass rt derived cls
where
  anyTuple (fuel : Nat) (derived : Val) : List Val → M Bool
    | [] => pure false
    | x :: xs => do
      if ← objectIssubclass rt fuel derived x then pure true else anyTuple fuel derived xs

/-- `PyObject_IsSubclass`, `Objects/abstract.c:2792`. -/
def pyIsSubclass (rt : Rt) (derived cls : Val) : M Bool :=
  objectIssubclass rt walkFuel derived cls

end PyLean.TypeObj
