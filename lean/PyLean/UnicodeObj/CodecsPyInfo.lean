import PyLean.UnicodeObj.CodecsPyModel
import PyLean.UnicodeObj.CodecsRegProps2

/-! Properties of `CodecInfo.__new__`, `__repr__` and `__getnewargs__` (Lib/codecs.py:94-115). -/

namespace PyLean.UnicodeObj.CodecsPy

open PyLean PyLean.UnicodeObj PyLean.UnicodeObj.Codecs

/-! ## __new__ -/

/-- The `__dict__` codecs.py:98-106 leave in a new instance, in insertion order. -/
def infoDict (encode decode streamreader streamwriter incrementalencoder incrementaldecoder name
    isText : Val) : Dict :=
  [("name", name), ("encode", encode), ("decode", decode),
   ("incrementalencoder", incrementalencoder), ("incrementaldecoder", incrementaldecoder),
   ("streamwriter", streamwriter), ("streamreader", streamreader)] ++
  (match isText with
   | .none => []
   | t => [("_is_text_encoding", t)])

/-- An attribute read on an instance with `__dict__` `d` and class attributes `cls`. -/
def instRead (d : Dict) (cls : String → Option Val) (n : String) : Option Val :=
  match d.lookup n with
  | some v => some v
  | none => cls n

/-- The `staticbase` walk is a search: the first of `cls`, `cls->tp_base`, ... whose `tp_new` is
not `slot_tp_new`. -/
theorem staticBase_eq (l : List (String × NewSlot)) :
    staticBase l = l.find? (fun b => b.2 != .slotTpNew) := by
  induction l with
  | nil => rfl
  | cons b rest ih =>
    by_cases h : b.2 = .slotTpNew
    · simp [staticBase, h, ih]
    · simp [staticBase, h]

/-- Whether a class attribute is a data descriptor. -/
def SetDescr.isData {σ : Type} : SetDescr σ → Bool
  | .data _ => true
  | _ => false

/-- Stores run one after another, each on the state the previous one left; the first exception
stops the sequence with the state at that point. -/
def storeSeq {σ : Type} (tp : String) (hasDict : Bool) (F : SetFacts σ) (obj : Val) :
    List (String × Val) → PyS (St σ) Unit
  | [] => fun s => (s, .ok ())
  | (n, v) :: rest => fun s =>
    match setAttrG tp hasDict F obj n v s with
    | (s1, .ok _) => storeSeq tp hasDict F obj rest s1
    | (s1, .error e) => (s1, .error e)

/-- **CodecInfo.__new__ runs tuple.__new__'s checks in order, then stores the seven attributes
and the optional eighth through the instance type's `__setattr__` machinery.** For every `cls`
(any object: a non-type, or a type known by its `tp_name`, whether it is a subtype of `tuple`,
its `tp_base` chain with each `tp_new`, whether it is `tuple` itself and whether its instances
have a `__dict__`), every way stores into its instances behave (`F`: a `__setattr__` of the
class, or, per name, what the MRO holds: nothing, a data descriptor with a fallible effectful
`__set__`, or another attribute), every argument and every state:
* `tuple.__new__(cls, (encode, decode, streamreader, streamwriter))`
  (Objects/typeobject.c:10513-10589) raises, with nothing changed, for a non-type
  "tuple.__new__(X): X is not a type object (<its type's name>)", for a type that is not a subtype
  of `tuple` "tuple.__new__(C): C is not a subtype of tuple", and otherwise on the `staticbase`
  (the first of `cls`, `cls.tp_base`, ... whose `tp_new` is not `slot_tp_new`): "cannot create 'C'
  instances" for a `NULL` `tp_new` (`type(sys.version_info)`), "tuple.__new__(C) is not safe, use
  S.__new__()" for another `tp_new` than `tuple_new` (`time.struct_time`);
* when there is no such base or its `tp_new` is `tuple_new`, the result is the tuple
  `(encode, decode, streamreader, streamwriter)` with identity `fid` (exact for `tuple` itself)
  after exactly the stores `name, encode, decode, incrementalencoder, incrementaldecoder,
  streamwriter, streamreader` and then `_is_text_encoding` only when that argument is not `None`,
  in this order, the first failing store's exception and state being the result;
* one store `obj.n = v` calls the class's `__setattr__(obj, n, v)` when it has one; else a data
  descriptor's `__set__(obj, v)`; else, on an instance with a `__dict__`, sets `n` in it; else
  raises `AttributeError` "'T' object attribute 'n' is read-only" when the MRO has another
  attribute `n` (`class T(tuple): __slots__ = (); def name(self): pass`) and "'T' object has no
  attribute 'n' and no __dict__ for setting new attributes" when it has none, with `T` cut to 100
  UTF-8 bytes, changing nothing;
* so on a fresh instance (empty `__dict__`) of a class with a `__dict__`, no `__setattr__` and no
  data descriptor, the result is that tuple with the `__dict__` `name, encode, decode,
  incrementalencoder, incrementaldecoder, streamwriter, streamreader`, then `_is_text_encoding`
  when not `None`; read through any world that reads the instance's attributes it satisfies
  `ItemsMatchAttrs`, the invariant the reviewed `CApiMatchesLib` assumes, and the registry's text
  check (`_PyCodec_LookupTextEncoding`) takes the truth of `_is_text_encoding`, falling back to the
  class attribute `True`. -/
def CodecInfoNewSpec : Prop :=
  ∀ (σ : Type) (cls : Cls) (F : SetFacts σ) (fid : Nat) (encode decode streamreader streamwriter
      incrementalencoder incrementaldecoder name isText : Val) (s : St σ),
    let r := codecInfoNew cls F fid encode decode streamreader streamwriter incrementalencoder
      incrementaldecoder name isText s
    let stores : List (String × Val) :=
      [("name", name), ("encode", encode), ("decode", decode),
       ("incrementalencoder", incrementalencoder), ("incrementaldecoder", incrementaldecoder),
       ("streamwriter", streamwriter), ("streamreader", streamreader)] ++
      (match isText with
       | .none => []
       | t => [("_is_text_encoding", t)])
    (∀ tp, cls = .notType tp → r = (s, .error (.typeError s!"tuple.__new__(X): X is not a type object ({tp})"))) ∧
    (∀ T, cls = .type T →
      (T.subTuple = false →
        r = (s, .error (.typeError s!"tuple.__new__({T.name}): {T.name} is not a subtype of tuple"))) ∧
      (T.subTuple = true → ∀ bn, T.bases.find? (fun b => b.2 != .slotTpNew) = some (bn, .null) →
        r = (s, .error (.typeError s!"cannot create '{T.name}' instances"))) ∧
      (T.subTuple = true → ∀ bn slot, T.bases.find? (fun b => b.2 != .slotTpNew) = some (bn, slot) →
        slot ≠ .null → slot ≠ .tupleNew →
        r = (s, .error (.typeError s!"tuple.__new__({T.name}) is not safe, use {bn}.__new__()"))) ∧
      (T.subTuple = true → (∀ b, T.bases.find? (fun b => b.2 != .slotTpNew) = some b → b.2 = .tupleNew) →
        let self := Val.tuple fid [encode, decode, streamreader, streamwriter] T.isTuple
        (∀ s' u, storeSeq T.name T.hasDict F self stores s = (s', u) →
          r = (s', u.map fun _ => self)) ∧
        (F.setattro = none → T.hasDict = true → (∀ n, (F.lookup n).isData = false) → s.1 = [] →
          T.isTuple = false →
          r = ((infoDict encode decode streamreader streamwriter incrementalencoder incrementaldecoder
                name isText, s.2), .ok self) ∧
          ∀ W : World, (∀ a, W.getattr self a = .ok (instRead (infoDict encode decode streamreader
              streamwriter incrementalencoder incrementaldecoder name isText) codecInfoClsAttr a)) →
            ItemsMatchAttrs W self ∧
            isTextCodec W self = W.truth (match isText with
              | .none => vTrue
              | t => t)))) ∧
    (∀ (tp : String) (hasDict : Bool) (obj : Val) (n : String) (v : Val),
      (∀ f, F.setattro = some f → setAttrG tp hasDict F obj n v s = f obj n v s) ∧
      (F.setattro = none →
        (∀ set, F.lookup n = .data set → setAttrG tp hasDict F obj n v s = set obj v s) ∧
        ((F.lookup n).isData = false → hasDict = true →
          setAttrG tp hasDict F obj n v s = ((Codecs.dictSet s.1 n v, s.2), .ok ())) ∧
        (F.lookup n = .plain → hasDict = false →
          setAttrG tp hasDict F obj n v s =
            (s, .error (.named "AttributeError" s!"'{cut100 tp}' object attribute '{n}' is read-only"))) ∧
        (F.lookup n = .absent → hasDict = false →
          setAttrG tp hasDict F obj n v s = (s, .error (.named "AttributeError"
            s!"'{cut100 tp}' object has no attribute '{n}' and no __dict__ for setting new attributes")))))

theorem PyS.bind'_assoc {σ α β γ : Type} (x : PyS σ α) (f : α → PyS σ β) (g : β → PyS σ γ) :
    PyS.bind' (PyS.bind' x f) g = PyS.bind' x (fun a => PyS.bind' (f a) g) := by
  funext s
  simp only [PyS.bind']
  rcases x s with ⟨s1, _ | a⟩ <;> rfl

/-- `storeSeq` then a result, as nested binds. -/
theorem storeSeq_then {σ : Type} (tp : String) (hd : Bool) (F : SetFacts σ) (obj : Val)
    (l : List (String × Val)) (s : St σ) (x : Val) :
    PyS.bind' (storeSeq tp hd F obj l) (fun _ => PyS.pure' x) s =
      (match storeSeq tp hd F obj l s with
       | (s', u) => (s', u.map fun _ => x)) := by
  simp only [PyS.bind', PyS.pure']
  rcases storeSeq tp hd F obj l s with ⟨s', _ | _⟩ <;> rfl

theorem storeSeq_cons {σ : Type} (tp : String) (hd : Bool) (F : SetFacts σ) (obj : Val)
    (n : String) (v : Val) (rest : List (String × Val)) :
    storeSeq tp hd F obj ((n, v) :: rest) =
      PyS.bind' (setAttrG tp hd F obj n v) (fun _ => storeSeq tp hd F obj rest) := by
  funext s
  simp only [storeSeq, PyS.bind']
  rcases setAttrG tp hd F obj n v s with ⟨s1, _ | _⟩ <;> rfl

/-- The body after the checks is the stores of `stores`, then `self`. -/
theorem codecInfoNew_ok {σ : Type} (cls : Cls) (F : SetFacts σ) (fid : Nat) (encode decode
    streamreader streamwriter ie idc name isText : Val) (T : TypeFacts)
    (h : tupleNewCheck cls = .ok T) (s : St σ) :
    codecInfoNew cls F fid encode decode streamreader streamwriter ie idc name isText s =
      (match storeSeq T.name T.hasDict F (Val.tuple fid [encode, decode, streamreader, streamwriter] T.isTuple)
          ([("name", name), ("encode", encode), ("decode", decode),
            ("incrementalencoder", ie), ("incrementaldecoder", idc),
            ("streamwriter", streamwriter), ("streamreader", streamreader)] ++
           (match isText with
            | .none => []
            | t => [("_is_text_encoding", t)])) s with
       | (s', u) => (s', u.map fun _ => Val.tuple fid [encode, decode, streamreader, streamwriter] T.isTuple)) := by
  rw [← storeSeq_then]
  simp only [codecInfoNew, h, PyS.bind_eq, PyS.pure_eq]
  cases isText <;>
    simp only [List.cons_append, List.nil_append, storeSeq_cons, PyS.bind'_assoc] <;>
    simp only [storeSeq] <;> rfl

/-- With no `__setattr__`, a `__dict__` and no data descriptor, the stores fill the dictionary. -/
theorem storeSeq_dict {σ : Type} (tp : String) (F : SetFacts σ) (obj : Val)
    (hs : F.setattro = none) (hl : ∀ n, (F.lookup n).isData = false) :
    ∀ (l : List (String × Val)) (s : St σ),
      storeSeq tp true F obj l s = ((l.foldl (fun d p => Codecs.dictSet d p.1 p.2) s.1, s.2), .ok ()) := by
  intro l
  induction l with
  | nil => intro s; rfl
  | cons p rest ih =>
    intro s
    obtain ⟨n, v⟩ := p
    have hset : setAttrG tp true F obj n v s = ((Codecs.dictSet s.1 n v, s.2), .ok ()) := by
      have := hl n
      simp only [setAttrG, hs]
      revert this
      cases F.lookup n <;> simp [SetDescr.isData, setA]
    simp only [storeSeq, hset, ih, List.foldl_cons]

theorem codecInfoNewSpec_proven : CodecInfoNewSpec := by
  intro σ cls F fid encode decode streamreader streamwriter incrementalencoder incrementaldecoder name isText s
  refine ⟨fun tp h => by subst h; rfl, fun T h => ?_, fun tp hasDict obj n v => ?_⟩
  · subst h
    have hsb := staticBase_eq T.bases
    refine ⟨fun hs => by simp [codecInfoNew, tupleNewCheck, hs, PyS.raise'], fun hs bn hf => ?_,
      fun hs bn slot hf hn ht => ?_, fun hs hb => ?_⟩
    · rw [← hsb] at hf
      simp [codecInfoNew, tupleNewCheck, hs, hf, PyS.raise']
    · rw [← hsb] at hf
      simp [codecInfoNew, tupleNewCheck, hs, hf, hn, ht, PyS.raise']
    · rw [← hsb] at hb
      have hck : tupleNewCheck (.type T) = .ok T := by
        cases hst : staticBase T.bases with
        | none => simp [tupleNewCheck, hs, hst]
        | some b =>
          obtain ⟨bn, slot⟩ := b
          have := hb _ hst
          simp only at this
          subst this
          simp [tupleNewCheck, hs, hst]
      have hok := codecInfoNew_ok (.type T) F fid encode decode streamreader streamwriter
        incrementalencoder incrementaldecoder name isText T hck s
      refine ⟨fun s' u hsq => by rw [hok, hsq], fun hset hd hl hs0 hi => ?_⟩
      have hdict : codecInfoNew (.type T) F fid encode decode streamreader streamwriter
          incrementalencoder incrementaldecoder name isText s =
          ((infoDict encode decode streamreader streamwriter incrementalencoder incrementaldecoder
            name isText, s.2), .ok (Val.tuple fid [encode, decode, streamreader, streamwriter] T.isTuple)) := by
        rw [hok, hd, storeSeq_dict T.name F _ hset hl, hs0]
        cases isText <;> simp [infoDict, Codecs.dictSet, Except.map]
      refine ⟨hdict, fun W hW => ⟨?_, ?_⟩⟩
      · rw [hi] at hW ⊢
        refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [hW] <;> cases isText <;>
          simp [instRead, infoDict, tupleItem, List.lookup]
      · rw [hi] at hW ⊢
        simp only [isTextCodec]
        rw [hW]
        cases isText <;> simp [instRead, infoDict, List.lookup, codecInfoClsAttr]
  · refine ⟨fun f hf => by simp [setAttrG, hf], fun hn => ⟨fun set hl => by simp [setAttrG, hn, hl],
      fun hl hd => ?_, fun hl hd => by simp [setAttrG, hn, hl, hd, readOnlyErr, PyS.raise'],
      fun hl hd => by simp [setAttrG, hn, hl, hd, noDictErr, PyS.raise']⟩⟩
    simp only [setAttrG, hn]
    revert hl
    cases F.lookup n <;> simp [SetDescr.isData, hd, setA]

/-! ### Witnesses, each run on CPython 3.15.2 -/

/-- The exception of a failed `__new__`, or `modelFuel` for a success (witness helper). -/
def newExc {σ : Type} : St σ × Py Val → PyExc
  | (_, .error e) => e
  | (_, .ok _) => .modelFuel

/-- Stores into instances of a class with `__slots__ = ()`, no `__setattr__`, and class
attributes `attrs` (none of them a data descriptor). -/
def plainSet (attrs : List String) : SetFacts Unit :=
  { setattro := none, lookup := fun n => if attrs.contains n then .plain else .absent }

/-- `time.struct_time`: a static tuple subtype with its own `tp_new` (`structseq_new`). -/
def tfStructTime : TypeFacts :=
  { name := "time.struct_time", subTuple := true,
    bases := [("time.struct_time", .other), ("tuple", .tupleNew), ("object", .other)],
    isTuple := false, hasDict := false }

/-- `type(sys.version_info)`: a static tuple subtype whose `tp_new` is `NULL`. -/
def tfVersionInfo : TypeFacts :=
  { name := "sys.version_info", subTuple := true,
    bases := [("sys.version_info", .null), ("tuple", .tupleNew), ("object", .other)],
    isTuple := false, hasDict := false }

/-- `class T(tuple): __slots__ = ()`, with whatever class attributes. -/
def tfSlotted (n : String) : TypeFacts :=
  { name := n, subTuple := true,
    bases := [(n, .tupleNew), ("tuple", .tupleNew), ("object", .other)],
    isTuple := false, hasDict := false }

def runNew (cls : Cls) (F : SetFacts Unit) : St Unit × Py Val :=
  codecInfoNew cls F 0 .none .none .none .none .none .none (.str (lit "nm")) .none ([], ())

/-- `CodecInfo.__new__(time.struct_time, ...)` is refused as unsafe (3.15.2: "tuple.__new__(time.struct_time)
is not safe, use time.struct_time.__new__()"); a model without the `staticbase` check would accept it. -/
theorem codecInfoNew_structTime :
    newExc (runNew (.type tfStructTime) (plainSet [])) =
      .typeError "tuple.__new__(time.struct_time) is not safe, use time.struct_time.__new__()" := by
  decide +kernel

/-- `CodecInfo.__new__(type(sys.version_info), ...)`: "cannot create 'sys.version_info' instances", not the
"not safe" message. -/
theorem codecInfoNew_versionInfo :
    newExc (runNew (.type tfVersionInfo) (plainSet [])) =
      .typeError "cannot create 'sys.version_info' instances" := by
  decide +kernel

/-- `CodecInfo.__new__(5, ...)`: "tuple.__new__(X): X is not a type object (int)". -/
theorem codecInfoNew_five :
    newExc (runNew (.notType "int") (plainSet [])) =
      .typeError "tuple.__new__(X): X is not a type object (int)" := by
  decide +kernel

/-- The review's case, 3.15.2: `class T(tuple): __slots__ = (); def name(self): pass`, then
`CodecInfo.__new__(T, 1, 2, 3, 4, 5, 6, 'nm')` raises "'T' object attribute 'name' is read-only". -/
theorem codecInfoNew_readOnly :
    newExc (runNew (.type (tfSlotted "T")) (plainSet ["name"])) =
      .named "AttributeError" "'T' object attribute 'name' is read-only" := by
  decide +kernel

/-- Without the method the same class gives the no-`__dict__` message (3.15.2). -/
theorem codecInfoNew_noDict :
    newExc (runNew (.type (tfSlotted "T")) (plainSet [])) =
      .named "AttributeError" "'T' object has no attribute 'name' and no __dict__ for setting new attributes" := by
  decide +kernel

/-- A data descriptor `name` whose `__set__` succeeds lets the next store fail: 3.15.2 gives
"'T3' object has no attribute 'encode' and no __dict__ for setting new attributes" after calling
`__set__` with `'nm'`. -/
theorem codecInfoNew_dataThenNoDict :
    newExc (runNew (.type (tfSlotted "T3"))
      { setattro := none, lookup := fun n => if n == "name" then .data (fun _ _ => PyS.pure' ()) else .absent }) =
      .named "AttributeError" "'T3' object has no attribute 'encode' and no __dict__ for setting new attributes" := by
  decide +kernel

/-- `tp_name` is cut to 100 bytes: 3.15.2 prints 100 `X`s for a class named with 150. -/
theorem codecInfoNew_cut :
    newExc (runNew (.type (tfSlotted (String.ofList (List.replicate 150 'X')))) (plainSet ["name"])) =
      .named "AttributeError" s!"'{String.ofList (List.replicate 100 'X')}' object attribute 'name' is read-only" := by
  decide +kernel

/-! ## __repr__ -/

/-- `str(v)` of the values `%s` prints without a hook. -/
def builtinStr : Val → Option Str
  | .str s => some s
  | .none => some (lit "None")
  | .int n => some (lit (toString n))
  | _ => none

/-- The text of codecs.py:110: `<module.qualname object for encoding name at 0x...>`. -/
def reprText (m q n : Str) (selfId : Nat) : Str :=
  lit "<" ++ m ++ lit "." ++ q ++ lit " object for encoding " ++ n ++ lit " at 0x" ++
    (Nat.toDigits 16 selfId).map Char.toNat ++ lit ">"

/-- **CodecInfo.__repr__ prints module, qualname, name and `id` in hex.** For every instance
(`__dict__`, class attributes, `__module__` and `__qualname__` of its class), every world and
every `id`: a missing `name` raises `AttributeError` before anything is converted; with a `str`
`__module__` and `__qualname__`, the result is
`"<" + module + "." + qualname + " object for encoding " + str(name) + " at 0x" + hex(id) + ">"`
for a name that is a `str`, `None` or an `int`, and for any other name its `str()` (the hook) is
spliced in, or its exception propagates; a `__module__` whose `str()` raises raises before the
name is converted. Nothing else runs: the state is the state the conversions leave. -/
def CodecInfoReprSpec : Prop :=
  ∀ (σ : Type) (I : Inst) (C : ReprCls) (H : Hooks (St σ)) (selfId : Nat) (s : St σ),
    (instRead s.1 I.clsAttr "name" = none →
      codecInfoRepr I C H selfId s = (s, .error (attrMissing I.tp "name"))) ∧
    (∀ m q name, C.module = .str m → C.qualname = .str q → instRead s.1 I.clsAttr "name" = some name →
      (∀ n, builtinStr name = some n →
        codecInfoRepr I C H selfId s = (s, .ok (reprText m q n selfId))) ∧
      (builtinStr name = none → ∀ s' r, H.str name s = (s', r) →
        codecInfoRepr I C H selfId s = (s', r.map fun n => reprText m q n selfId))) ∧
    (∀ name s' e, instRead s.1 I.clsAttr "name" = some name → builtinStr C.module = none →
      H.str C.module s = (s', .error e) → codecInfoRepr I C H selfId s = (s', .error e))

theorem getA_eq {σ : Type} (I : Inst) (n : String) (s : St σ) :
    getA I n s = (s, match instRead s.1 I.clsAttr n with
      | some v => .ok v
      | none => .error (attrMissing I.tp n)) := by
  unfold getA instRead
  cases s.1.lookup n <;> simp
  cases I.clsAttr n <;> rfl

theorem strV_builtin {σ : Type} (H : Hooks σ) (v : Val) (n : Str) (h : builtinStr v = some n)
    (s : σ) : strV H v s = (s, .ok n) := by
  cases v <;> simp [builtinStr] at h <;> subst h <;> rfl

theorem strV_hook {σ : Type} (H : Hooks σ) (v : Val) (h : builtinStr v = none) :
    strV H v = H.str v := by
  cases v <;> simp [builtinStr] at h <;> rfl

theorem codecInfoReprSpec_proven : CodecInfoReprSpec := by
  intro σ I C H selfId s
  refine ⟨fun h => ?_, fun m q name hm hq hn => ⟨fun n hb => ?_, fun hb s' r hr => ?_⟩,
    fun name s' e hn hb hr => ?_⟩
  · simp only [codecInfoRepr, PyS.bind_eq, PyS.bind', getA_eq, h]
  · obtain ⟨mo, qu⟩ := C
    simp only at hm hq
    subst hm hq
    simp only [codecInfoRepr, PyS.bind_eq, PyS.bind', getA_eq, hn,
      strV_builtin H (.str m) m rfl, strV_builtin H (.str q) q rfl, strV_builtin H name n hb]
    simp [PyS.pure_eq, PyS.pure', reprText, hexAlt, lit]
  · obtain ⟨mo, qu⟩ := C
    simp only at hm hq
    subst hm hq
    simp only [codecInfoRepr, PyS.bind_eq, PyS.bind', getA_eq, hn,
      strV_builtin H (.str m) m rfl, strV_builtin H (.str q) q rfl, strV_hook H name hb, hr]
    cases r <;> simp [PyS.pure_eq, PyS.pure', reprText, hexAlt, lit, Except.map]
  · simp only [codecInfoRepr, PyS.bind_eq, PyS.bind', getA_eq, hn, strV_hook H _ hb, hr]

/-! ## __getnewargs__ -/

/-- A user iterator `it`, from state `s`, yields `xs` and then ends: `none` for
`StopIteration`, `some e` for the exception `__next__` raised; `s'` is the state then. -/
inductive Yields {σ : Type} (H : Hooks σ) (it : Val) : σ → List Val → Option PyExc → σ → Prop
  | stop (s s' : σ) : H.next it s = (s', .ok none) → Yields H it s [] none s'
  | raise (s s' : σ) (e : PyExc) : H.next it s = (s', .error e) → Yields H it s [] (some e) s'
  | item (s s1 : σ) (x : Val) (xs : List Val) (e : Option PyExc) (s' : σ) :
      H.next it s = (s1, .ok (some x)) → Yields H it s1 xs e s' → Yields H it s (x :: xs) e s'

/-- What a finished iteration gives: the items, or the exception. -/
def endWith {α : Type} (v : α) : Option PyExc → Py α
  | none => .ok v
  | some e => .error e

theorem drainI_user {σ : Type} (H : Hooks σ) (it : Val) (s : σ) (xs : List Val) (e : Option PyExc)
    (s' : σ) (hy : Yields H it s xs e s') :
    ∀ fuel, xs.length < fuel → drainI H fuel (.user it) s = (s', endWith xs e) := by
  induction hy with
  | stop s s' h =>
    intro fuel hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    simp [drainI, nextI, PyS.bind', PyS.pure', h, endWith]
  | raise s s' e h =>
    intro fuel hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    simp [drainI, nextI, PyS.bind', h, endWith]
  | item s s1 x xs e s' h _ ih =>
    intro fuel hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    simp only [List.length_cons] at hf
    simp only [drainI, nextI, PyS.bind_eq, PyS.bind', h, PyS.pure_eq, PyS.pure', ih f (by omega)]
    cases e <;> rfl

theorem drainI_seq {σ : Type} (H : Hooks σ) (xs : List Val) (s : σ) :
    ∀ fuel, xs.length < fuel → drainI H fuel (.seq xs) s = (s, .ok xs) := by
  induction xs with
  | nil => intro fuel hf; obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩; rfl
  | cons x xs ih =>
    intro fuel hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    simp only [List.length_cons] at hf
    simp only [drainI, nextI, PyS.bind_eq, PyS.bind', PyS.pure_eq, PyS.pure', ih f (by omega)]

/-- **CodecInfo.__getnewargs__ is `tuple(self)`, and it gives back what `__new__` was given.**
For every world and object: an exact tuple is returned as the same object; a tuple subclass whose
class defines no `__iter__` gives a new exact tuple of its items; one whose class defines
`__iter__`, or any other user object, gives the items its iterator yields until
`StopIteration`, or the exception the iterator (or `__iter__`) raised; `None` and an `int` raise
"object is not iterable". For a `CodecInfo` built by `__new__` from any arguments, the result is
`(encode, decode, streamreader, streamwriter)`, and `__new__` applied to them, whenever its stores
succeed, builds a tuple with the same items (what `copy`/`pickle` rely on; the other attributes
travel in `__dict__`). `fuel`
bounds the number of items, a model artifact. -/
def CodecInfoGetnewargsSpec : Prop :=
  ∀ (σ : Type) (H : Hooks σ) (fid fuel : Nat) (s : σ),
    (∀ i items, codecInfoGetnewargs H fid fuel (.tuple i items true) s = (s, .ok (.tuple i items true))) ∧
    (∀ i items, H.ownIter (.tuple i items false) = false → items.length < fuel →
      codecInfoGetnewargs H fid fuel (.tuple i items false) s = (s, .ok (.tuple fid items true))) ∧
    (∀ self, (∃ i items, self = .tuple i items false ∧ H.ownIter self = true) ∨ (∃ i tp, self = .obj i tp) →
      (∀ s1 e, H.iter self s = (s1, .error e) → codecInfoGetnewargs H fid fuel self s = (s1, .error e)) ∧
      (∀ s1 it xs e s', H.iter self s = (s1, .ok it) → Yields H it s1 xs e s' → xs.length < fuel →
        codecInfoGetnewargs H fid fuel self s = (s', endWith (.tuple fid xs true) e))) ∧
    (codecInfoGetnewargs H fid fuel .none s = (s, .error (.typeError "'NoneType' object is not iterable"))) ∧
    (∀ n, codecInfoGetnewargs H fid fuel (.int n) s = (s, .error (.typeError "'int' object is not iterable"))) ∧
    (∀ (τ : Type) cls (F : SetFacts τ) fid0 encode decode streamreader streamwriter ie idc name isText
        (s0 s1 : St τ) self,
      codecInfoNew cls F fid0 encode decode streamreader streamwriter ie idc name isText s0 = (s1, .ok self) →
      H.ownIter self = false → 4 < fuel →
      (∃ i, codecInfoGetnewargs H fid fuel self s = (s, .ok (.tuple i [encode, decode, streamreader, streamwriter] true))) ∧
      ∀ fid1 (s2 s3 : St τ) v, codecInfoNew cls F fid1 encode decode streamreader streamwriter .none .none .none .none s2 =
        (s3, .ok v) → ∃ b, v = .tuple fid1 [encode, decode, streamreader, streamwriter] b)

/-- A successful `__new__` returns the tuple of its first four arguments. -/
theorem codecInfoNew_shape {τ : Type} (cls : Cls) (F : SetFacts τ) (fid : Nat) (encode decode streamreader
    streamwriter ie idc name isText : Val) (s0 s1 : St τ) (self : Val) :
    codecInfoNew cls F fid encode decode streamreader streamwriter ie idc name isText s0 = (s1, .ok self) →
    ∃ b, self = .tuple fid [encode, decode, streamreader, streamwriter] b := by
  intro h
  cases hck : tupleNewCheck cls with
  | error e => simp [codecInfoNew, hck, PyS.raise'] at h
  | ok T =>
    rw [codecInfoNew_ok cls F fid encode decode streamreader streamwriter ie idc name isText T hck] at h
    revert h
    rcases storeSeq T.name T.hasDict F _ _ s0 with ⟨s', _ | _⟩ <;> simp only [Except.map, Prod.mk.injEq,
      reduceCtorEq, and_false, false_implies, Except.ok.injEq]
    intro ⟨_, h⟩; exact ⟨_, h.symm⟩

theorem codecInfoGetnewargsSpec_proven : CodecInfoGetnewargsSpec := by
  intro σ H fid fuel s
  refine ⟨fun i items => rfl, fun i items ho hf => ?_, fun self hself => ⟨fun s1 e he => ?_,
    fun s1 it xs e s' hi hy hf => ?_⟩, rfl, fun n => rfl, ?_⟩
  · have hd := drainI_seq H items s fuel hf
    simp [codecInfoGetnewargs, iterV, ho, PyS.bind', PyS.pure', hd]
  · rcases hself with ⟨i, items, rfl, ho⟩ | ⟨i, tp, rfl⟩
    · simp [codecInfoGetnewargs, iterV, ho, PyS.bind', he]
    · simp [codecInfoGetnewargs, iterV, PyS.bind', he]
  · rcases hself with ⟨i, items, rfl, ho⟩ | ⟨i, tp, rfl⟩
    · simp only [codecInfoGetnewargs, iterV, ho, PyS.bind_eq, PyS.bind', hi, PyS.pure_eq, PyS.pure',
        drainI_user H it s1 xs e s' hy fuel hf, ite_true]
      cases e <;> rfl
    · simp only [codecInfoGetnewargs, iterV, PyS.bind_eq, PyS.bind', hi, PyS.pure_eq, PyS.pure',
        drainI_user H it s1 xs e s' hy fuel hf]
      cases e <;> rfl
  · intro τ cls F fid0 encode decode streamreader streamwriter ie idc name isText s0 s1 self hnew ho hf
    refine ⟨?_, fun fid1 s2 s3 v h => codecInfoNew_shape cls F fid1 encode decode streamreader streamwriter
      .none .none .none .none s2 s3 v h⟩
    obtain ⟨b, rfl⟩ := codecInfoNew_shape cls F fid0 encode decode streamreader streamwriter ie idc name
      isText s0 s1 self hnew
    cases b
    · have hd := drainI_seq H [encode, decode, streamreader, streamwriter] s fuel (by simpa using hf)
      exact ⟨fid, by simp [codecInfoGetnewargs, iterV, ho, PyS.bind', PyS.pure', hd]⟩
    · exact ⟨fid0, rfl⟩

end PyLean.UnicodeObj.CodecsPy
