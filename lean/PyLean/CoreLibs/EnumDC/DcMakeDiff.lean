import PyLean.DiffCore
import PyLean.CoreLibs.EnumDC.DcMake
import PyLean.CoreLibs.EnumDC.DcProcessDiff

/-! Differential-testing cases `enumdc.dm_make`: `makeDataclassS` (`make_dataclass`, Lib/dataclasses.py:1649-1773) run
over a universe mirroring the objects the Python side builds:
- field specs: exact `str`s; `str` subclasses (`sub k t id`) whose `__hash__` logs and raises `ValueError` (`HV`) or
  `TypeError` (`HT`), logs and returns `7` with an `__eq__` that logs and is always true (`E`), always false (`F`) or
  raises `ValueError` (`Q`), logs and returns `8 * n + 3` (`C`) or `n` (`K`) for a counter `n` shared by both and
  bumped per call (with `__eq__ = str.__eq__`), or whose `isidentifier` logs and returns `0` (`I`) or raises `KeyError`
  (`R`); the same instance again (`re`); instances of `set` subclasses (`sset k i`, its `int` elements in the state)
  whose `__class__` is a property giving `str` (so `isinstance(o, str)` is true) and whose `isidentifier` logs and is
  true, with `set`'s `__hash__ = None` (`S`) or a `__hash__` that logs and raises a `TypeError` subclass (`SH`),
  `ValueError` (`SV`), `TypeError` (`SX`), or adds `100 + len(self)` to the set and raises `TypeError` (`SM`); `str`
  subclass instances whose `__hash__` logs and returns a given number and whose `__eq__` logs and is true (`tsub`), or
  whose `__class__` is a property giving `set` and whose `__hash__` logs and raises `TypeError` (`nsub`); tuples and
  lists; `int`s, `None`, `[]`; objects whose `__len__` logs and gives
  the next of a list of lengths, with an `__iter__` over items (`w`) or with no iteration (`wn`);
- `fields` itself an exact list, a generator logging each `next` (and raising `RuntimeError('g')` at its end, `genfail`),
  or the `int` `5`;
- `types.new_class` as `Lib/types.py:86-94` runs for these bases (no `__mro_entries__`, metaclass `type`): a new dict from
  `type.__prepare__`, `exec_body(ns)`, then `type(name, bases, ns)`, whose namespace is a copy of `ns` with
  `__module__` set to `'types'` (the globals of `new_class`'s frame) when absent;
- every dict of the universe a table of `DcHashTab.lean` (`HDict`), compared by the rich comparison of Python
  (`mEqB`: the reflected method of a `str` subclass first against an exact `str`, `NotImplemented` falling back to the
  other side, then identity); `ns.update(x)` is `dict_dict_merge` (Objects/dictobject.c:4170-4257: nothing for an empty
  `x`, the clone of a small or full `x` into an empty `ns`, else one resize and `insertdict` per entry with its stored
  hash, no hashing); `type()` copies `ns` (a clone) and adds `__module__` when `PyDict_Contains` misses it;
- `sys._getframemodulename`/`sys._getframe` as the case replaces or deletes them; `sys.modules.get('typing')` gives
  `typing` except during the decorator's FORWARDREF call when the case removes it;
- the decorator is the Python side's stub: it records the keywords, `cls.__module__`, the class namespace and the
  bases, calls `cls.__annotate__` (the function `make_dataclass` stored, run by `annotateMethodBody`) with each format,
  logging results, then raises, returns `7` or returns the class; `annotations_to_string` builds its dict hashing each
  key (`Lib/annotationlib.py:1150-1158`). -/

namespace PyLean.CoreLibs.EnumDC

open Lean PyLean PyLean.Diff

inductive MO where
  | none
  | bool (b : Bool)
  | int (n : Int)
  | str (t : List Char)
  /-- An instance of a `str` subclass: kind, text, identity. -/
  | sub (k : String) (t : List Char) (id : Nat)
  /-- An instance of a `set` subclass claiming `str` as `__class__`: kind, its index in `DmS.ssets`. -/
  | sset (k : String) (i : Nat)
  /-- A `str` subclass instance of the given hash, always equal (`T`): text, hash, identity. -/
  | tsub (t : List Char) (h : Int) (id : Nat)
  /-- A `str` subclass instance claiming `set` as `__class__`, unhashable (`N`): text, identity. -/
  | nsub (t : List Char) (id : Nat)
  /-- An exact `tuple` or `list`, its items in the state (`DmS.seqs`). -/
  | tup (i : Nat)
  | lst (i : Nat)
  | typ (n : String)
  | fld (d : Int)
  | w (i : Nat)
  | wn (i : Nat)
  /-- A list iterator, its remaining items in the state. -/
  | lit (i : Nat)
  | gen
  | cls
  | dict (i : Nat)
  | cell (i : Nat)
  | annfn (i : Nat)
  | execfn (i : Nat)
  | marker
  | annlib
  | fmtCls
  | sysO
  | emptyTup
  | basesTup
  | dcfn
  | deco
  | anyT
  | fwdref
  | fwdrefCls
  | ann2str
  | typingMod
  | modsDict
  | getM (o : MO)
  | isidM (o : MO)
  | updM (i : Nat)
  | gfmF
  | gfF
  | frame (k : String)
  | fglob (k : String)
  deriving Inhabited, DecidableEq

instance : Inhabited (AnnMCells MO) := ⟨⟨[], .none⟩⟩
instance : Inhabited (ExecCells MO) := ⟨⟨.none, .none⟩⟩

structure DmS where
  seqs : Array (List MO) := #[]
  dicts : Array (HDict MO) := #[]
  /-- The counter of the `C` and `K` hashes. -/
  hctr : Nat := 0
  /-- The `str` subclass instances made so far, in order (`re` refers to them). -/
  subs : Array MO := #[]
  /-- The elements of each `sset`, in the order they were added. -/
  ssets : Array (List Int) := #[]
  iters : Array (List MO) := #[]
  gen : List MO := []
  genFail : Bool := false
  wlens : Array (List Int) := #[]
  wk : Array Nat := #[]
  witems : Array (List MO) := #[]
  cells : Array Bool := #[]
  annc : Array (AnnMCells MO) := #[]
  execc : Array (ExecCells MO) := #[]
  clsNs : Nat := 0
  clsAnn : MO := .none
  clsBases : List String := []
  log : Array Json := #[]
  gfm : String := "keep"
  gf : String := "keep"
  /-- `typing` is out of `sys.modules` now. -/
  noTyping : Bool := false
  notyping : Bool := false
  mode : String := "ok"
  fmts : List Int := []
  callermod : String := ""
  stash : Option MO := none
  deriving Inhabited

abbrev DmM := PyS DmS

def mTxt : MO → List Char
  | .str t => t
  | .sub _ t _ => t
  | .tsub t _ _ => t
  | .nsub t _ => t
  | _ => []

def mLog (j : Json) : DmM Unit := modify fun s => { s with log := s.log.push j }

def mStrHash (t : List Char) : Int := textHash t + 100

def mSep : List (List Char) → List Char
  | [] => []
  | [x] => x
  | x :: r => x ++ ", ".toList ++ mSep r

def mRepr (s : DmS) : Nat → MO → List Char
  | 0, _ => "<deep>".toList
  | d + 1, o => match o with
    | .none => "None".toList
    | .bool b => (if b then "True" else "False").toList
    | .int n => intText n
    | .str t => strRepr t
    | .sub _ t _ => strRepr t
    | .tsub t _ _ => strRepr t
    | .nsub t _ => strRepr t
    | .sset k _ => ("<".toList ++ k.toList ++ ">".toList)
    | .tup i =>
      let xs := s.seqs.getD i []
      ['('] ++ mSep (xs.map (mRepr s d)) ++ (if xs.length == 1 then [','] else []) ++ [')']
    | .lst i => ['['] ++ mSep ((s.seqs.getD i []).map (mRepr s d)) ++ [']']
    | .typ n => "<class '".toList ++ n.toList ++ "'>".toList
    | .w _ | .wn _ => "W".toList
    | _ => "<obj>".toList

def mNewDict (d : HDict MO) : DmS → MO × DmS := fun s =>
  (.dict s.dicts.size, { s with dicts := s.dicts.push d })

def mDictGet (s : DmS) (i : Nat) : List (MO × MO) := (s.dicts.getD i none).items

def mDictSet (s : DmS) (i : Nat) (d : HDict MO) : DmS := { s with dicts := s.dicts.set! i d }

def mAttrErr (n : List Char) : PyExc := .named "AttributeError" s!"~no attribute {String.ofList n}"

def mGetattr (o : MO) (n : List Char) : DmM MO := fun s =>
  let r : Option MO := match o with
    | .sysO =>
      if n == "_getframemodulename".toList then (if s.gfm == "del" then none else some .gfmF)
      else if n == "_getframe".toList then (if s.gf == "del" then none else some .gfF)
      else if n == "modules".toList then some .modsDict
      else none
    | .modsDict => if n == "get".toList then some (.getM .modsDict) else none
    | .frame k => if n == "f_globals".toList then some (.fglob k) else none
    | .fglob k => if n == "get".toList then some (.getM (.fglob k)) else none
    | .annlib =>
      if n == "Format".toList then some .fmtCls
      else if n == "ForwardRef".toList then some .fwdrefCls
      else if n == "annotations_to_string".toList then some .ann2str
      else none
    | .fmtCls =>
      if n == "STRING".toList then some (.int 4)
      else if n == "FORWARDREF".toList then some (.int 3)
      else if n == "VALUE".toList then some (.int 1)
      else none
    | .typingMod => if n == "Any".toList then some .anyT else none
    | .str _ | .sub .. | .tsub .. | .nsub .. | .sset .. =>
      if n == "isidentifier".toList then some (.isidM o) else none
    | .dict i => if n == "update".toList then some (.updM i) else none
    | _ => none
  match r with
  | some v => .ok v s
  | none => .error (mAttrErr n) s

def mLogHash (t : List Char) : DmM Unit := mLog (toJson [toJson "hash", toJson (String.ofList t)])

def mHash (o : MO) : DmM Int :=
  match o with
  | .str t => pure (mStrHash t)
  | .sub k t _ =>
    if k == "HV" then do mLogHash t; throw (.valueError "h")
    else if k == "HT" then do mLogHash t; throw (.typeError "ht")
    else if k == "E" || k == "F" || k == "Q" then do mLogHash t; pure 7
    else if k == "C" then do
      mLogHash t
      modify fun s => { s with hctr := s.hctr + 1 }
      let s ← get
      pure (8 * s.hctr + 3)
    else if k == "K" then do
      mLogHash t
      modify fun s => { s with hctr := s.hctr + 1 }
      let s ← get
      pure s.hctr
    else pure (mStrHash t)
  | .tsub t h _ => do mLogHash t; pure h
  | .nsub t _ => do mLogHash t; throw (.typeError "n")
  | .sset k i =>
    if k == "S" then throw (.typeError "unhashable type: 'enumdc_DmS'")
    else do
      mLogHash k.toList
      if k == "SH" then throw (.named "enumdc_DmTE" "sh")
      else if k == "SV" then throw (.valueError "sv")
      else if k == "SX" then throw (.typeError "sx")
      else do
        modify fun s =>
          let es := s.ssets.getD i []
          { s with ssets := s.ssets.set! i (es ++ [((100 + es.length : Nat) : Int)]) }
        throw (.typeError "sm")
  | .int n => pure n
  | .lst _ => throw (.typeError "unhashable type: 'list'")
  | _ => pure 1234567

/-- `PyUnicode_Check(o)`: the real type (a `sset` is not a `str`, whatever its `__class__`). -/
def mIsStr (o : MO) : Bool := match o with | .str _ | .sub .. | .tsub .. | .nsub .. => true | _ => false

/-- `type(a).__eq__(a, b)`: `none` for `NotImplemented`. `E`, `F`, `Q` log; `str.__eq__` compares the texts of two
`str` instances; `int.__eq__` two `int`s; `object.__eq__` is identity. -/
def mEqOwn (a b : MO) : Option (DmM Bool) :=
  let lg (x : List Char) (r : DmM Bool) : DmM Bool := do
    mLog (toJson [toJson "eq", toJson (String.ofList x), toJson (if mIsStr b then String.ofList (mTxt b) else "?")])
    r
  match a with
  | .sub "E" x _ => some (lg x (pure true))
  | .sub "F" x _ => some (lg x (pure false))
  | .sub "Q" x _ => some (lg x (throw (.valueError "eq")))
  | .tsub x _ _ => some (do mLog (toJson [toJson "eqT", toJson (String.ofList x)]); pure true)
  | .str x => if mIsStr b then some (pure (x == mTxt b)) else none
  | .sub _ x _ => if mIsStr b then some (pure (x == mTxt b)) else none
  | .nsub x _ => if mIsStr b then some (pure (x == mTxt b)) else none
  | .int n => match b with
    | .int m => some (pure (n == m))
    | _ => none
  | _ => if a == b then some (pure true) else none

/-- `PyObject_RichCompare(a, b, Py_EQ)` and its truth (`do_richcompare`, Objects/object.c): `b`'s method first when
`type(b)` is a proper subclass of `type(a)` (a `str` subclass against an exact `str`), else `a`'s then `b`'s; both
`NotImplemented` is identity. -/
def mEqB (a b : MO) : DmM Bool :=
  let refl := match a, b with
    | .str _, .sub .. | .str _, .tsub .. | .str _, .nsub .. => true
    | _, _ => false
  if refl then
    match mEqOwn b a with
    | some r => r
    | none => match mEqOwn a b with
      | some r => r
      | none => pure (a == b)
  else
    match mEqOwn a b with
    | some r => r
    | none => match mEqOwn b a with
      | some r => r
      | none => pure (a == b)

def mStrOf (o : MO) : Option (List Char) := match o with | .str t => some t | _ => none

/-- `PyErr_ExceptionMatches(PyExc_TypeError)` in the universe: `TypeError` and the subclass `enumdc_DmTE`. -/
def mCatchesTE (e : PyExc) : Bool :=
  excIs (fun c => if c == "enumdc_DmTE" then ["TypeError"] else builtinParent c) e "TypeError"

/-- The table of a set of `int`s (`hash(n) == n` for these), each added in order to a new set (`set_add_entry`, no
compare matches: the `int`s are distinct). -/
def mIntSetTab (es : List Int) : STab MO :=
  (es.foldl (fun acc e => acc.bind fun t => setInsertNew t (MO.int e) e) (some {})).getD {}

/-- The `SetObj` of an `sset`'s elements: its slots, `fill == used` (no deletion). -/
def mSetObj (es : List Int) : DictSet.SetObj MO :=
  let t := mIntSetTab es
  { fill := t.fill, used := t.fill, mask := t.mask,
    table := t.slots.map fun e => match e with | none => .null | some (k, h) => .active k h }

/-- `PySet_Check(o)` and its table: only an `sset` is a `set`. -/
def mSetOf (s : DmS) (o : MO) : Option (DictSet.SetObj MO) :=
  match o with
  | .sset _ i => some (mSetObj (s.ssets.getD i []))
  | _ => none

/-- The operations the universe's dicts run on keys. -/
def dmH : HOps DmS MO := ⟨mHash, mEqB, (· == ·), mStrOf, fun _ => "object".toList, mCatchesTE, mSetOf⟩

/-- The keys object `Py_EMPTY_KEYS` (a unicode table of size 8, no usable entry). -/
def mEmptyKeys : DTab MO := { dictNewKeys 3 true with usable := 0 }

/-- `insertdict(mp, key, hash, value)` (Objects/dictobject.c:2001-2051) on a combined table, the hash known. -/
def mInsertKnown (t : DTab MO) (k : MO) (h : Int) (v : MO) : DmM (DTab MO) := do
  match ← dictLookup dmH t k h with
  | some ix => pure { t with ents := t.ents.modify ix fun e => (e.1, e.2.1, v) }
  | none =>
    match dictInsertCombined dmH t h k v with
    | some t' => pure t'
    | none => throw .modelFuel

/-- `dict_dict_merge(mp, other, 1)` (Objects/dictobject.c:4170-4257) of tables without deletions. -/
def mMerge (mp other : HDict MO) : DmM (HDict MO) := do
  let oents := match other with | none => [] | some t => t.ents
  if oents.isEmpty then return mp
  let used := match mp with | none => 0 | some t => t.ents.length
  match other with
  | some ot =>
    if used == 0 && (ot.log2 == 3 || ((2 ^ ot.log2 / 2) * 2) / 3 < oents.length) then return some ot
  | none => pure ()
  let t0 := mp.getD mEmptyKeys
  let t1 ← if (2 ^ t0.log2 * 2) / 3 < oents.length then
      match dictResize t0 (calcLog2Keysize (((used + oents.length) * 3 + 1) / 2)) (other.map (·.unicode) |>.getD true) with
      | some t => pure t
      | none => throw .modelFuel
    else pure t0
  let t2 ← oents.foldlM (fun t e => mInsertKnown t e.1 e.2.1 e.2.2) t1
  pure (some t2)

/-- `annotations_to_string(annos)`, Lib/annotationlib.py:1150-1158: a new dict from a comprehension, per item the value
(a `str` kept, a class by its qualified name, `None` by its repr), then the store hashing the key. -/
def mAnn2Str : List (MO × MO) → HDict MO → DmM (HDict MO)
  | [], acc => pure acc
  | (k, v) :: rest, acc => do
    let v' : MO := match v with
      | .str t => .str t
      | .typ n => .str n.toList
      | .none => .str "None".toList
      | .anyT => .str "typing.Any".toList
      | o => o
    let acc' ← dictSetItem dmH acc k v'
    mAnn2Str rest acc'

def mCall (f : MO) (args : List MO) : DmM MO := fun s =>
  match f, args with
  | .isidM o, [] =>
    match o with
    | .sset k _ => .ok (.bool true) { s with log := s.log.push (toJson [toJson "isid", toJson k]) }
    | .sub "I" t _ => .ok (.int 0) { s with log := s.log.push (toJson [toJson "isid", toJson (String.ofList t)]) }
    | .sub "R" t _ => .error (.keyError "'i'") { s with log := s.log.push (toJson [toJson "isid", toJson (String.ofList t)]) }
    | _ => .ok (.bool (isIdent (String.ofList (mTxt o)))) s
  | .gfmF, [_] =>
    if s.gfm == "keep" then .ok (.str s.callermod.toList) s else
    let s1 := { s with log := s.log.push (toJson [toJson "gfm"]) }
    match s.gfm with
    | "none" => .ok .none s1
    | "empty" => .ok (.str []) s1
    | "zero" => .ok (.int 0) s1
    | "x" => .ok (.str "xmod".toList) s1
    | "ve" => .error (.valueError "gv") s1
    | _ => .error (.named "enumdc_DmAE" "ga") s1
  | .gfF, [_] =>
    if s.gf == "keep" then .ok (.frame "real") s else
    let s1 := { s with log := s.log.push (toJson [toJson "gf"]) }
    match s.gf with
    | "ve" => .error (.valueError "gfv") s1
    | "te" => .error (.typeError "gt") s1
    | "x" => .ok (.frame "x") s1
    | _ => .ok (.frame "nokey") s1
  | .getM .modsDict, [_] => .ok (if s.noTyping then .none else .typingMod) s
  | .getM (.fglob k), [_, _] =>
    .ok (if k == "real" then .str s.callermod.toList else if k == "x" then .str "gmod".toList else .str "__main__".toList) s
  | .updM i, [.dict j] =>
    match mMerge (s.dicts.getD i none) (s.dicts.getD j none) s with
    | .ok d s1 => .ok .none (mDictSet s1 i d)
    | .error e s1 => .error e s1
  | .ann2str, [.dict j] =>
    match mAnn2Str (mDictGet s j) none s with
    | .ok d s1 => let (o, s2) := mNewDict d s1; .ok o s2
    | .error e s1 => .error e s1
  | _, _ => .error (.typeError "~not callable") s

def mIter (o : MO) : DmM MO := fun s =>
  match o with
  | .lst i | .tup i => .ok (.lit s.iters.size) { s with iters := s.iters.push (s.seqs.getD i []) }
  | .gen => .ok .gen s
  | .w i =>
    .ok (.lit s.iters.size) { s with iters := s.iters.push (s.witems.getD i []), log := s.log.push (toJson [toJson "iter"]) }
  | .wn _ => .error (.typeError "'enumdc_DmWN' object is not iterable") s
  | .int _ => .error (.typeError "'int' object is not iterable") s
  | .none => .error (.typeError "'NoneType' object is not iterable") s
  | _ => .error (.typeError "~not iterable") s

def mNext (o : MO) : DmM (Option MO) := fun s =>
  match o with
  | .lit i => match s.iters.getD i [] with
    | [] => .ok none s
    | x :: r => .ok (some x) { s with iters := s.iters.set! i r }
  | .gen =>
    let s1 := { s with log := s.log.push (toJson [toJson "next"]) }
    match s.gen with
    | x :: r => .ok (some x) { s1 with gen := r }
    | [] => if s.genFail then .error (.named "RuntimeError" "g") s1 else .ok none s1
  | _ => .error (.typeError "~not an iterator") s

def mLen (o : MO) : DmM Int := fun s =>
  match o with
  | .tup i | .lst i => .ok (s.seqs.getD i []).length s
  | .str t | .sub _ t _ => .ok t.length s
  | .w i | .wn i =>
    let lens := s.wlens.getD i [1]
    let k := s.wk.getD i 0
    let n := lens.getD (min k (lens.length - 1)) 1
    let s1 := { s with wk := s.wk.set! i (k + 1), log := s.log.push (toJson [toJson "len", toJson n]) }
    if n < 0 then .error (.valueError "__len__() should return >= 0") s1 else .ok n s1
  | .int _ => .error (.typeError "object of type 'int' has no len()") s
  | .none => .error (.typeError "object of type 'NoneType' has no len()") s
  | _ => .error (.typeError "~no len()") s

def mSetattr (o : MO) (n : List Char) (v : MO) : DmM Unit := fun s =>
  match o with
  | .cls =>
    if n == "__annotate__".toList then .ok () { s with clsAnn := v }
    else
      match dictSetItem dmH (s.dicts.getD s.clsNs none) (.str n) v s with
      | .ok d s1 => .ok () (mDictSet s1 s1.clsNs d)
      | .error e s1 => .error e s1
  | _ => .error (.typeError "~setattr") s

def dmEnv : DcEnv DmS MO where
  repr o := fun s => .ok (mRepr s 8 o) s
  str o := fun s => .ok (mRepr s 8 o) s
  truth o := pure (match o with
    | .none => false
    | .bool b => b
    | .int n => n != 0
    | .str t => !t.isEmpty
    | .sub _ t _ => !t.isEmpty
    | .tsub t _ _ | .nsub t _ => !t.isEmpty
    | _ => true)
  call := mCall
  hash := mHash
  getattr := mGetattr
  getitem _ _ := throw (.typeError "~not subscriptable")
  isNone o := o == .none
  asStr o := match o with | .str t => some t | _ => none
  asInt o := match o with | .int n => some n | _ => none
  ofStr t := .str t
  tupleItems _ := none
  excParent c :=
    if c == "enumdc_DmAE" then ["AttributeError"] else if c == "enumdc_DmTE" then ["TypeError"] else builtinParent c
  same a b := a == b
  typeOf _ := .typ "type"
  noneO := .none
  fmt o := fun s => .ok (mRepr s 8 o) s
  isType o := pure (match o with | .typ _ | .cls => true | _ => false)
  -- `isinstance(o, str)`: the real type, then `__class__` (a `sset` claims `str`)
  isStrInst o := pure (match o with | .str _ | .sub .. | .tsub .. | .nsub .. | .sset .. => true | _ => false)
  getattrO _ _ := throw (.typeError "~getattr")
  setattr := mSetattr
  objSetattr _ _ _ := pure ()
  iter := mIter
  next := mNext
  iterAll _ := throw (.typeError "~iter")
  dictTab _ _ := none
  neZero _ := pure true
  proxyable _ := false
  tpName o := match o with
    | .wn _ => "enumdc_DmWN".toList
    | .w _ => "enumdc_DmW".toList
    | .int _ => "int".toList
    | .none => "NoneType".toList
    | _ => "object".toList
  proxy o := o

def dmCallKwBase : MO → List MO → List (List Char × MO) → DmM MO
  | .fwdrefCls, _, _ => pure .fwdref
  | _, _, _ => throw (.typeError "~not callable")

/-- `types.new_class(name, bases, kwds, exec_body)` for these bases (Lib/types.py:86-94): `type.__prepare__` gives a
new dict, `exec_body` runs on it, then `type_new` copies it into the class namespace, adding `__module__` (`'types'`)
when absent. -/
def mNewClass (_name bases _kwds eb : MO) : DmM MO := fun s =>
  let (ns, s1) := mNewDict none s
  let cells := match eb with
    | .execfn i => s1.execc.getD i default
    | _ => default
  match execBodyBody dmEnv cells ns s1 with
  | .error e s2 => .error e s2
  | .ok _ s2 =>
    let i := match ns with | .dict i => i | _ => 0
    -- `type_new`: `PyDict_Copy(ns)` (a clone), then `__module__` set when `PyDict_Contains` misses it
    let d := s2.dicts.getD i none
    let r : DmM (HDict MO) := do
      let has ← match d with
        | none => pure false
        | some t => do
          let ix ← dictLookup dmH t (.str "__module__".toList) (mStrHash "__module__".toList)
          pure ix.isSome
      if has then pure d else dictSetItem dmH d (.str "__module__".toList) (.str "types".toList)
    match r s2 with
    | .error e s3 => .error e s3
    | .ok d' s3 =>
      let (c, s4) := mNewDict d' s3
      let di := match c with | .dict i => i | _ => 0
      .ok .cls { s4 with clsNs := di, clsBases := if bases == .basesTup then ["enumdc_DmB"] else ["object"] }

def dmMWith (tfq : List Char) (ck : MO → List MO → List (List Char × MO) → DmM MO) : MkEnv DmS MO where
  eqB := mEqB
  lenO := mLen
  noIterSeq o := match o with | .wn _ | .int _ | .none => true | _ => false
  exactLen s o := match o with | .tup i | .lst i => some (s.seqs.getD i []).length | _ => none
  callKw := ck
  typeFQ o := match o with
    | .sub "HT" _ _ => tfq
    | .sset k _ => (tfq.take (tfq.length - "enumdc_DmHT".length)) ++ "enumdc_Dm".toList ++ k.toList
    | .nsub .. => (tfq.take (tfq.length - "enumdc_DmHT".length)) ++ "enumdc_DmN".toList
    | .lst _ => "list".toList
    | _ => "object".toList
  strHash := mStrHash
  setOf := mSetOf
  mkDict d := mNewDict d
  newCell b s := (.cell s.cells.size, { s with cells := s.cells.push b })
  cellGet s c := match c with | .cell i => s.cells.getD i true | _ => true
  cellSet s c b := match c with | .cell i => { s with cells := s.cells.set! i b } | _ => s
  newAnnotate c s := (.annfn s.annc.size, { s with annc := s.annc.push c })
  newExecBody c s := (.execfn s.execc.size, { s with execc := s.execc.push c })
  newClass := mNewClass
  importFrom _ _ := pure .anyT
  anyMarker := .marker
  annlib := .annlib
  sysO := .sysO
  oneO := .int 1
  emptyTuple := .emptyTup
  dataclassO := .dcfn

def dmM0 (tfq : List Char) : MkEnv DmS MO := dmMWith tfq dmCallKwBase

/-- The cells of the function stored as `cls.__annotate__`. -/
def mAnnCells (s : DmS) : AnnMCells MO :=
  match s.clsAnn with
  | .annfn i => s.annc.getD i default
  | _ => default

def mEnc0 : MO → Json
  | .none => Json.null
  | .bool b => toJson b
  | .int n => toJson n
  | .str t => toJson [toJson "s", toJson (String.ofList t)]
  | .sub _ t _ => toJson [toJson "s", toJson (String.ofList t)]
  | .tsub t _ _ | .nsub t _ => toJson [toJson "s", toJson (String.ofList t)]
  | .anyT => toJson [toJson "any"]
  | .fwdref => toJson [toJson "fr"]
  | .typ n => toJson [toJson "t", toJson n]
  | .cls => toJson [toJson "t", toJson "C"]
  | .fld d => toJson [toJson "f", toJson d]
  | _ => toJson [toJson "o", toJson "?"]

def mEnc (s : DmS) : MO → Json
  | .dict i => toJson [toJson "d", toJson ((mDictGet s i).map fun p => toJson [mEnc0 p.1, mEnc0 p.2])]
  | o => mEnc0 o

def mExcJ (e : PyExc) : Json := toJson [toJson "exc", toJson e.className, toJson e.message]

/-- The decorator stub of the Python side (`enumdc_dmdeco`). -/
def mDeco (tfq : List Char) (c : MO) (kw : List (List Char × MO)) : DmM MO := fun s0 =>
  let s := { s0 with stash := some c }
  let ns := mDictGet s s.clsNs
  let mod := ((ns.find? (·.1 == .str "__module__".toList)).map (·.2)).getD .none
  let ent := toJson [toJson "deco", toJson (kw.map fun p => toJson [toJson (String.ofList p.1), mEnc0 p.2]), mEnc0 mod,
    toJson (ns.map fun p => toJson [mEnc0 p.1, mEnc0 p.2]), toJson s.clsBases]
  let s := { s with log := s.log.push ent }
  let s := s.fmts.foldl (fun st fmt =>
      let st1 := { st with noTyping := st.notyping && fmt == 3 }
      match annotateMethodBody dmEnv (dmM0 tfq) (mAnnCells st1) (.int fmt) st1 with
      | .ok r st2 => { st2 with noTyping := false, log := st2.log.push (toJson [toJson "ann", toJson fmt, mEnc st2 r]) }
      | .error e st2 =>
        { st2 with noTyping := false, log := st2.log.push (toJson [toJson "annexc", toJson fmt, toJson e.className, toJson e.message]) })
    s
  if s.mode == "raise" then .error (.named "RuntimeError" "deco") s
  else if s.mode == "ret7" then .ok (.int 7) s
  else .ok c s

def dmM (tfq : List Char) : MkEnv DmS MO :=
  dmMWith tfq fun f a kw => match f, a with
    | .deco, [c] => mDeco tfq c kw
    | _, _ => dmCallKwBase f a kw

/-- An item of the case. -/
partial def mDec (j : Json) : StateM DmS MO := do
  let a := (j.getArr?.toOption).getD #[]
  let tag := ((a.getD 0 .null).getStr?.toOption).getD ""
  let str (i : Nat) : String := ((a.getD i .null).getStr?.toOption).getD ""
  let arr (i : Nat) : List Json := (((a.getD i .null).getArr?.toOption).getD #[]).toList
  match tag with
  | "s" => pure (.str (str 1).toList)
  | "sub" => do
    let s ← get
    let o := MO.sub (str 1) (str 2).toList s.log.size
    set { s with log := s.log.push Json.null, subs := s.subs.push o }
    pure o
  | "re" => do
    let s ← get
    pure (s.subs.getD (((a.getD 1 .null).getNat?.toOption).getD 0) .none)
  | "ss" => do
    let s ← get
    let o := MO.sset (str 1) s.ssets.size
    let es := (arr 2).map fun (x : Json) => (x.getInt?.toOption).getD 0
    set { s with ssets := s.ssets.push es, subs := s.subs.push o }
    pure o
  | "ts" => do
    let s ← get
    let o := MO.tsub (str 1).toList (((a.getD 2 .null).getInt?.toOption).getD 0) s.log.size
    set { s with log := s.log.push Json.null, subs := s.subs.push o }
    pure o
  | "ns" => do
    let s ← get
    let o := MO.nsub (str 1).toList s.log.size
    set { s with log := s.log.push Json.null, subs := s.subs.push o }
    pure o
  | "i" => pure (.int (((a.getD 1 .null).getInt?.toOption).getD 0))
  | "none" => pure .none
  | "tu" | "li" => do
    let xs ← (arr 1).mapM mDec
    let s ← get
    set { s with seqs := s.seqs.push xs }
    pure (if tag == "tu" then .tup s.seqs.size else .lst s.seqs.size)
  | "t" => pure (.typ (str 1))
  | "f" => pure (.fld (((a.getD 1 .null).getInt?.toOption).getD 0))
  | "w" | "wn" => do
    let lens := (arr 1).map fun x => (x.getInt?.toOption).getD 0
    let items ← (arr 2).mapM mDec
    let s ← get
    let i := s.wlens.size
    set { s with wlens := s.wlens.push lens, wk := s.wk.push 0, witems := s.witems.push items }
    pure (if tag == "w" then .w i else .wn i)
  | _ => pure .none

def mJsonVal (j : Json) : MO :=
  match j with
  | .str x => .str x.toList
  | j => match j.getInt? with
    | .ok n => .int n
    | .error _ => .none

def runDM (j : Json) : Except String Json := do
  let (items, s0) := ((dpArr j "items").toList.mapM mDec).run {}
  -- the identities given to `str` subclass instances were counted in `log`; start the log empty
  let s0 := { s0 with log := #[] }
  let fk := jStr j "fields"
  let fields : MO :=
    if fk == "list" then .lst s0.seqs.size else if fk == "gen" || fk == "genfail" then .gen else .int 5
  let s0 := { s0 with gen := items, genFail := fk == "genfail", seqs := s0.seqs.push items }
  let kwl := dpArr j "kw"
  let kwOf (k : String) : Option MO := (kwl.toList.findSome? fun e =>
    let a := (e.getArr?.toOption).getD #[]
    if ((a.getD 0 .null).getStr?.toOption) == some k then
      some (MO.bool (((a.getD 1 .null).getBool?.toOption).getD false)) else none)
  let k : DcKw MO :=
    { init := kwOf "init", repr := kwOf "repr", eq := kwOf "eq", order := kwOf "order",
      unsafeHash := kwOf "unsafe_hash", frozen := kwOf "frozen", matchArgs := kwOf "match_args",
      kwOnly := kwOf "kw_only", slots := kwOf "slots", weakrefSlot := kwOf "weakref_slot" }
  let bases : Option MO := if jTrue j "bases" then some .basesTup else none
  let nsJ := (j.getObjVal? "ns").toOption.getD .null
  let (nsOpt, s0) : Option MO × DmS := match nsJ with
    | .null => (none, s0)
    | .str _ => (some .none, s0)
    | .arr es =>
      let its := es.toList.map fun e =>
        let a := (e.getArr?.toOption).getD #[]
        (MO.str (((a.getD 0 .null).getStr?.toOption).getD "").toList, mJsonVal (a.getD 1 .null))
      -- `{k: v for k, v in case["ns"]}`: stores into a new dict, exact `str` keys
      let hd := match its.foldlM (fun d p => dictSetItem dmH d p.1 p.2) none s0 with
        | .ok d _ => d
        | .error _ _ => none
      let (d, s1) := mNewDict hd s0
      (some d, s1)
    | _ => (none, s0)
  let modJ := (j.getObjVal? "module").toOption.getD .null
  let module : Option MO := match modJ with
    | .str "absent" => none
    | .null => some .none
    | j' => some (mJsonVal j')
  let fmts := (dpArr j "fmts").toList.map fun x => (x.getInt?.toOption).getD 0
  let s0 :=
    { s0 with gfm := jStr j "gfm", gf := jStr j "gf", notyping := jTrue j "notyping", mode := jStr j "mode",
              fmts := fmts, callermod := jStr j "callermod" }
  let tfq := (jStr j "tfq").toList
  let r := makeDataclassS dmEnv (dmM tfq) (fun b => .bool b) (.str "C".toList) fields bases nsOpt k module (some .deco) s0
  let (res, s1) := match r with
    | .ok v s1 => (toJson [toJson "ok", mEnc s1 v], s1)
    | .error e s1 => (mExcJ e, s1)
  let (post, s2) : Json × DmS := match s1.stash with
    | none => (Json.null, s1)
    | some _ =>
      match annotateMethodBody dmEnv (dmM0 tfq) (mAnnCells s1) (.int 1) s1 with
      | .ok d s2 =>
        let ns := mDictGet s2 s2.clsNs
        let mod := ((ns.find? (·.1 == .str "__module__".toList)).map (·.2)).getD .none
        (toJson [toJson "ok", mEnc s2 d, mEnc0 mod], s2)
      | .error e s2 => (mExcJ e, s2)
  pure (Json.mkObj [("ok", toJson [res, post, toJson s2.log.toList])])

end PyLean.CoreLibs.EnumDC
