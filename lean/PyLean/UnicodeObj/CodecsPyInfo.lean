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

/-- **CodecInfo.__new__ builds the tuple and the attributes the codec machinery reads.** For every
`cls` and arguments: `tuple.__new__(cls, ...)` refuses a non-type and a non-tuple type with its
message, and an instance without `__dict__` (`tuple` itself, a slotted tuple subclass) fails at
the first store, `self.name`; for a tuple subclass with a `__dict__` (`CodecInfo` and its
subclasses) the result is the non-exact tuple `(encode, decode, streamreader, streamwriter)` with
identity `fid` and the `__dict__` `name, encode, decode, incrementalencoder, incrementaldecoder,
streamwriter, streamreader`, then `_is_text_encoding` only when that argument is not `None`.
Read through any world that reads the instance's attributes, the result satisfies
`ItemsMatchAttrs`, the invariant the reviewed `CApiMatchesLib` assumes, and the registry's text
check (`_PyCodec_LookupTextEncoding`) takes the truth of `_is_text_encoding`, falling back to the
class attribute `True`. -/
def CodecInfoNewSpec : Prop :=
  ∀ (cls : Cls) (fid : Nat) (encode decode streamreader streamwriter incrementalencoder
      incrementaldecoder name isText : Val),
    let r := codecInfoNew cls fid encode decode streamreader streamwriter incrementalencoder
      incrementaldecoder name isText
    (∀ tp, cls = .notType tp → r = .error (.typeError s!"tuple.__new__(X): X is not a type object ({tp})")) ∧
    (∀ n, cls = .notTuple n → r = .error (.typeError s!"tuple.__new__({n}): {n} is not a subtype of tuple")) ∧
    (cls = .tuple → r = .error (.named "AttributeError"
      "'tuple' object has no attribute 'name' and no __dict__ for setting new attributes")) ∧
    (∀ n, cls = .slotted n → r = .error (noDictErr n "name")) ∧
    (∀ n, cls = .sub n →
      r = .ok (.tuple fid [encode, decode, streamreader, streamwriter] false,
        infoDict encode decode streamreader streamwriter incrementalencoder incrementaldecoder name isText) ∧
      ∀ W : World,
        (∀ a, W.getattr (.tuple fid [encode, decode, streamreader, streamwriter] false) a =
          .ok (instRead (infoDict encode decode streamreader streamwriter incrementalencoder
            incrementaldecoder name isText) codecInfoClsAttr a)) →
        ItemsMatchAttrs W (.tuple fid [encode, decode, streamreader, streamwriter] false) ∧
        isTextCodec W (.tuple fid [encode, decode, streamreader, streamwriter] false) =
          W.truth (match isText with
            | .none => vTrue
            | t => t))

theorem codecInfoNewSpec_proven : CodecInfoNewSpec := by
  intro cls fid encode decode streamreader streamwriter incrementalencoder incrementaldecoder name isText
  refine ⟨fun tp h => by subst h; rfl, fun n h => by subst h; rfl, fun h => by subst h; rfl,
    fun n h => by subst h; rfl, fun n h => ?_⟩
  subst h
  have hd : codecInfoNew (.sub n) fid encode decode streamreader streamwriter incrementalencoder
      incrementaldecoder name isText =
      .ok (.tuple fid [encode, decode, streamreader, streamwriter] false,
        infoDict encode decode streamreader streamwriter incrementalencoder incrementaldecoder name isText) := by
    cases isText <;> simp [codecInfoNew, infoDict, Codecs.dictSet]
  refine ⟨hd, fun W hW => ⟨?_, ?_⟩⟩
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [hW] <;> cases isText <;>
      simp [instRead, infoDict, tupleItem, List.lookup]
  · simp only [isTextCodec]
    rw [hW]
    cases isText <;> simp [instRead, infoDict, List.lookup, codecInfoClsAttr]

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
`(encode, decode, streamreader, streamwriter)`, and `__new__` applied to them builds a tuple with
the same items (what `copy`/`pickle` rely on; the other attributes travel in `__dict__`). `fuel`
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
    (∀ n fid0 encode decode streamreader streamwriter ie idc name isText self d,
      codecInfoNew (.sub n) fid0 encode decode streamreader streamwriter ie idc name isText = .ok (self, d) →
      H.ownIter self = false → 4 < fuel →
      codecInfoGetnewargs H fid fuel self s = (s, .ok (.tuple fid [encode, decode, streamreader, streamwriter] true)) ∧
      ∀ fid1, ∃ d1, codecInfoNew (.sub n) fid1 encode decode streamreader streamwriter .none .none .none .none =
        .ok (.tuple fid1 [encode, decode, streamreader, streamwriter] false, d1))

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
  · intro n fid0 encode decode streamreader streamwriter ie idc name isText self d hnew ho hf
    have h := (codecInfoNewSpec_proven (.sub n) fid0 encode decode streamreader streamwriter ie idc
      name isText).2.2.2.2 n rfl
    rw [hnew] at h
    obtain ⟨h1, -⟩ := h
    cases h1
    refine ⟨?_, fun fid1 => ⟨_, ((codecInfoNewSpec_proven (.sub n) fid1 encode decode streamreader
      streamwriter .none .none .none .none).2.2.2.2 n rfl).1⟩⟩
    have hd := drainI_seq H [encode, decode, streamreader, streamwriter] s fuel (by simpa using hf)
    simp [codecInfoGetnewargs, iterV, ho, PyS.bind', PyS.pure', hd]

end PyLean.UnicodeObj.CodecsPy
