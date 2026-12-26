import PyLean.CoreLibs.Operator.AbcObj

/-!
What the bodies of `AbcObj.lean` do, on every path and in every world.

`Then (step) R k` says that an exception of the step is the outcome `R` of the whole body, with the state the step left,
and that after a value the rest `k` holds of it and of the state. No step is assumed to succeed, to be free of effects, or
to give the same answer twice. A statement `XThen ... s R k` describes in the same way what a helper does when it starts in
the state `s`. For each function there is a theorem `x_unique`: the mirror is the only function that satisfies the
statement.
-/

namespace PyLean.CoreLibs.Operator.AbcObj

open PyLean PyLean.CoreLibs.Functools.Eff

section
variable {σ α β γ : Type}

/-! ### Helpers -/

/-- `o.name` is read, and `k` gets the value, or `none` for an `AttributeError`. Any other exception goes out. -/
def OptThen (W : AWorld σ) (o name : Ref) (R : Py β × St σ) (s : St σ) (k : Option Ref → St σ → Prop) : Prop :=
  (∀ v s1, W.getattr o name s = (.ok v, s1) → k (some v) s1) ∧
  (∀ e s1, W.getattr o name s = (.error e, s1) →
    (W.isAttrErr e = true → k none s1) ∧ (W.isAttrErr e = false → R = (.error e, s1)))

/-- `o.name(*args)`: the attribute is read, then called. -/
def MethodThen (W : AWorld σ) (o : Ref) (name : String) (args : List Ref) (R : Py β × St σ) (s : St σ)
    (k : Ref → St σ → Prop) : Prop :=
  Then (W.getattr o (W.str name) s) R fun m s => Then (W.call m args [] s) R k

/-- Is `v` abstract: the truth of `v.__isabstractmethod__`, and no when there is none. -/
def AbstractThen (W : AWorld σ) (v : Ref) (R : Py β × St σ) (s : St σ) (k : Bool → St σ → Prop) : Prop :=
  OptThen W v (W.str "__isabstractmethod__") R s fun a s =>
    (a = none → k false s) ∧ (∀ o, a = some o → Then (W.truth o s) R k)

/-- `o` is added to the set when `b` is true. -/
def AddIfThen (W : AWorld σ) (b : Bool) (set o : Ref) (R : Py β × St σ) (s : St σ) (k : St σ → Prop) : Prop :=
  (b = true → Then (W.setAdd set o s) R fun _ s => k s) ∧ (b = false → k s)

/-- `self._abc_impl` is read, and `k` gets it; what is no `_abc_data` object is a `TypeError`. -/
def ImplThen (W : AWorld σ) (self : Ref) (R : Py β × St σ) (s : St σ) (k : Ref → St σ → Prop) : Prop :=
  Then (W.getattr self (W.str "_abc_impl") s) R fun impl s =>
    ((s.2.data.lookup impl).isSome = true → k impl s) ∧
    ((s.2.data.lookup impl).isSome = false → R = (.error (.typeError "_abc_impl is set to a wrong type"), s))

/-- Is `o` in the set of `impl`: no for an empty set, without a look at `o`; no for an `o` that has no weak references (a
`TypeError`); otherwise what the lookup in the set says. Any other exception goes out. -/
def InSetThen (W : AWorld σ) (impl : Ref) (kind : Slot) (o : Ref) (R : Py β × St σ) (s : St σ) (k : Bool → St σ → Prop) :
    Prop :=
  (s.2.members impl kind = [] → k false s) ∧
  (s.2.members impl kind ≠ [] →
    (∀ s1, W.weakref o s = (.ok (), s1) → Then (W.setHas (s1.2.members impl kind) o s1) R k) ∧
    (∀ e s1, W.weakref o s = (.error e, s1) →
      (W.isTypeErr e = true → k false s1) ∧ (W.isTypeErr e = false → R = (.error e, s1))))

/-- `o` goes into the set of `impl`, which is made if it is not there; an equal one that is there already stays alone. Here
the `TypeError` of an `o` without weak references goes out too. -/
def PutThen (W : AWorld σ) (impl : Ref) (kind : Slot) (o : Ref) (R : Py β × St σ) (s : St σ) (k : St σ → Prop) : Prop :=
  Then (W.weakref o (makeSet s impl kind)) R fun _ s => Then (W.setHas (s.2.members impl kind) o s) R fun there s =>
    (there = true → k s) ∧ (there = false → k (insertRef s impl kind o))

/-! ### `ABCMeta.__new__` -/

/-- The class's own items, in order: each must give two items `key, value`, and `key` is added when `value` is abstract. The
first exception ends it. -/
def OwnThen (W : AWorld σ) (abstracts : Ref) (R : Py β × St σ) : List Ref → St σ → (St σ → Prop) → Prop
  | [], s, k => k s
  | item :: items, s, k => Then (W.seqFast item s) R fun it s =>
    (it.length ≠ 2 → R = (.error (.typeError "items() returned item which size is not 2"), s)) ∧
    (∀ key value, it = [key, value] → AbstractThen W value R s fun b s =>
      AddIfThen W b abstracts key R s fun s => OwnThen W abstracts R items s k)

/-- The names that one base lists, in order: `self.key` is read; a `key` that is not there is passed over; otherwise `key` is
added when the value is abstract. -/
def NamesThen (W : AWorld σ) (self abstracts it : Ref) (R : Py β × St σ) : Nat → St σ → (St σ → Prop) → Prop
  | 0, s, _ => R = (.error .modelFuel, s)
  | n + 1, s, k => Then (W.next it s) R fun key s =>
    (key = none → k s) ∧
    (∀ name, key = some name → OptThen W self name R s fun v s =>
      (v = none → NamesThen W self abstracts it R n s k) ∧
      (∀ value, v = some value → AbstractThen W value R s fun b s =>
        AddIfThen W b abstracts name R s fun s => NamesThen W self abstracts it R n s k))

/-- The bases, in order: one without `__abstractmethods__` is passed over, and the names of any other are gone through. -/
def BasesThen (W : AWorld σ) (fuel : Nat) (self abstracts : Ref) (R : Py β × St σ) : List Ref → St σ → (St σ → Prop) → Prop
  | [], s, k => k s
  | base :: bases, s, k => OptThen W base (W.str "__abstractmethods__") R s fun names s =>
    (names = none → BasesThen W fuel self abstracts R bases s k) ∧
    (∀ l, names = some l → Then (W.iter l s) R fun it s =>
      NamesThen W self abstracts it R fuel s fun s => BasesThen W fuel self abstracts R bases s k)

/-- `compute_abstract_methods(self)`: a new frozenset; the items of `self.__dict__`; the names of `self.__bases__`, which must
be a tuple; and only then the set is stored as `self.__abstractmethods__`. -/
def ComputeThen (W : AWorld σ) (fuel : Nat) (self : Ref) (R : Py β × St σ) (s : St σ) (k : St σ → Prop) : Prop :=
  Then (W.newSet true s) R fun abstracts s =>
  Then (W.getattr self (W.str "__dict__") s) R fun ns s =>
  Then (W.mappingItems ns s) R fun items s =>
  OwnThen W abstracts R items s fun s =>
  Then (W.getattr self (W.str "__bases__") s) R fun bases s =>
    (W.tupleItems bases = none → R = (.error (.typeError "__bases__ is not tuple"), s)) ∧
    (∀ l, W.tupleItems bases = some l → BasesThen W fuel self abstracts R l s fun s =>
      Then (W.setattr self (W.str "__abstractmethods__") abstracts s) R fun _ s => k s)

/-- `__abc_tpflags__` is taken out of the namespace of a type. What is no exact `int` is dropped. An `int` that is no C
`long` is an `OverflowError`; one with both flags is a `TypeError`, and the class has none of them; otherwise the flags it
has are added to those of the class. -/
def TpflagsThen (W : AWorld σ) (self : Ref) (R : Py β × St σ) (s : St σ) (k : St σ → Prop) : Prop :=
  let s1 := (W.popTpflags self s).2
  ((W.popTpflags self s).1 = none → k s1) ∧
  (∀ f, (W.popTpflags self s).1 = some f →
    (W.exactInt f = none → k s1) ∧
    (∀ v, W.exactInt f = some v →
      (¬ (-(2 ^ 63) ≤ v ∧ v < 2 ^ 63) → R = (.error (.overflowError "Python int too large to convert to C long"), s1)) ∧
      (-(2 ^ 63) ≤ v ∧ v < 2 ^ 63 →
        (v / 32 % 2 = 1 ∧ v / 64 % 2 = 1 →
          R = (.error (.typeError "__abc_tpflags__ cannot be both Py_TPFLAGS_SEQUENCE and Py_TPFLAGS_MAPPING"), s1)) ∧
        (¬ (v / 32 % 2 = 1 ∧ v / 64 % 2 = 1) →
          k (s1.1, { s1.2 with flags := setFlagsIn s1.2.flags self (s1.2.flagsOf self ||| collBits v) })))))

/-- `_abc_init(self)`: the abstract methods; then a new `_abc_data` without any set, whose version is the counter of that
moment, stored as `self._abc_impl`; then, for a type, `__abc_tpflags__`. -/
def InitThen (W : AWorld σ) (fuel : Nat) (self : Ref) (R : Py β × St σ) (s : St σ) (k : St σ → Prop) : Prop :=
  ComputeThen W fuel self R s fun s =>
    let data := (W.newData s).1
    let s := (W.newData s).2
    Then (W.setattr self (W.str "_abc_impl") data (s.1, s.2.upd data ⟨none, none, none, s.2.counter⟩)) R fun _ s =>
      (W.isType self s = true → TpflagsThen W self R s k) ∧ (W.isType self s = false → k s)

/-! ### `ABCMeta.register` -/

/-- A type with a collection flag gives it to `subclass` and to its subclasses, as `spreadFlags` says. -/
def CopyFlagsThen (W : AWorld σ) (fuel : Nat) (self subclass : Ref) (R : Py β × St σ) (s : St σ) (k : St σ → Prop) : Prop :=
  (W.isType self s = false ∨ s.2.flagsOf self = 0 → k s) ∧
  (W.isType self s = true → s.2.flagsOf self ≠ 0 →
    let fl := spreadFlags W.immutable (fun c => W.children c s) (s.2.flagsOf self) fuel subclass s.2.flags
    (fl = none → R = (.error .modelFuel, s)) ∧ (∀ l, fl = some l → k (s.1, { s.2 with flags := l })))

/-- `register(self, subclass)`. -/
def RegisterIs (F : ∀ {σ : Type}, AWorld σ → Nat → Ref → Ref → AM σ Ref) : Prop :=
  ∀ (σ : Type) (W : AWorld σ) (fuel : Nat) (self subclass : Ref) (s : St σ),
    let R := F W fuel self subclass s
    (W.isType subclass s = false → R = (.error (.typeError "Can only register classes"), s)) ∧
    (W.isType subclass s = true → Then (W.issub subclass self s) R fun already s =>
      (already = true → R = (.ok subclass, s)) ∧
      (already = false → Then (W.issub self subclass s) R fun cycle s =>
        (cycle = true → R = (.error (.named "RuntimeError" "Refusing to create an inheritance cycle"), s)) ∧
        (cycle = false → ImplThen W self R s fun impl s => PutThen W impl .registry subclass R s fun s =>
          CopyFlagsThen W fuel self subclass R (s.1, { s.2 with counter := (s.2.counter + 1) % 2 ^ 64 }) fun s =>
            R = (.ok subclass, s))))

/-! ### `ABCMeta.__instancecheck__` -/

/-- `isinstance(instance, self)`, for a `self` whose class has this `__instancecheck__`. -/
def InstancecheckIs (F : ∀ {σ : Type}, AWorld σ → Ref → Ref → AM σ Ref) : Prop :=
  ∀ (σ : Type) (W : AWorld σ) (self inst : Ref) (s : St σ),
    let R := F W self inst s
    ImplThen W self R s fun impl s => OptThen W inst (W.str "__class__") R s fun c s =>
      let subclass := c.getD (W.typeOf inst s)
      InSetThen W impl .cache subclass R s fun incache s =>
        (incache = true → R = (.ok (W.bool true), s)) ∧
        (incache = false →
          let subtype := W.typeOf inst s
          let check (c : Ref) (s : St σ) (k : Ref → St σ → Prop) := MethodThen W self "__subclasscheck__" [c] R s k
          (subtype = subclass →
            let ask (s : St σ) := check subclass s fun r s => R = (.ok r, s)
            ((s.2.dataOf impl).version ≠ s.2.counter → ask s) ∧
            ((s.2.dataOf impl).version = s.2.counter → InSetThen W impl .negative subclass R s fun neg s =>
              (neg = true → R = (.ok (W.bool false), s)) ∧ (neg = false → ask s))) ∧
          (subtype ≠ subclass → check subclass s fun r s => Then (W.truth r s) R fun b s =>
            (b = true → R = (.ok r, s)) ∧
            (b = false → check subtype s fun r s => R = (.ok r, s))))

/-! ### `ABCMeta.__subclasscheck__` -/

/-- The classes of the copy of the registry, in its order: one that is gone is passed over; `issubclass(subclass, c)` is
asked of the others until one is true, and then `subclass` goes into the cache. An exception goes out at once. `k` gets
whether one was true. -/
def RegistryThen (W : AWorld σ) (impl subclass : Ref) (R : Py β × St σ) : List Ref → St σ → (Bool → St σ → Prop) → Prop
  | [], s, k => k false s
  | c :: rest, s, k =>
    (W.alive c s = false → RegistryThen W impl subclass R rest s k) ∧
    (W.alive c s = true → Then (W.issub subclass c s) R fun r s =>
      (r = true → PutThen W impl .cache subclass R s fun s => k true s) ∧
      (r = false → RegistryThen W impl subclass R rest s k))

/-- The classes of the list `l`, from index `i` to the end it has at that moment, in the same way. -/
def SubclassesThen (W : AWorld σ) (impl subclass l : Ref) (R : Py β × St σ) : Nat → Nat → St σ → (Bool → St σ → Prop) → Prop
  | 0, _, s, _ => R = (.error .modelFuel, s)
  | n + 1, i, s, k =>
    (W.listItem l i s = none → k false s) ∧
    (∀ c, W.listItem l i s = some c → Then (W.issub subclass c s) R fun r s =>
      (r = true → PutThen W impl .cache subclass R s fun s => k true s) ∧
      (r = false → SubclassesThen W impl subclass l R n (i + 1) s k))

/-- The rest of the check when neither cache has the answer: the hook; the MRO; the registry; the subclasses. -/
def HookThen (W : AWorld σ) (fuel : Nat) (impl self subclass : Ref) (R : Py Bool × St σ) (s : St σ) : Prop :=
  let yes (s : St σ) : Prop := R = (.ok true, s)
  let cached (s : St σ) : Prop := PutThen W impl .cache subclass R s yes
  let refused (s : St σ) : Prop := PutThen W impl .negative subclass R s fun s => R = (.ok false, s)
  MethodThen W self "__subclasshook__" [subclass] R s fun ok s =>
    (ok = W.bool true → cached s) ∧
    (ok ≠ W.bool true → ok = W.bool false → refused s) ∧
    (ok ≠ W.bool true → ok ≠ W.bool false → ok ≠ W.notImplemented →
      R = (.error (.assertionError "__subclasshook__ must return either False, True, or NotImplemented"), s)) ∧
    (ok ≠ W.bool true → ok ≠ W.bool false → ok = W.notImplemented →
      (W.isSubtype subclass self s = true → cached s) ∧
      (W.isSubtype subclass self s = false →
        InSetThen W impl .registry subclass R s fun registered s =>
          (registered = true → yes s) ∧
          (registered = false →
            RegistryThen W impl subclass R (W.order (s.2.members impl .registry) s) s fun r s =>
              (r = true → yes s) ∧
              (r = false → MethodThen W self "__subclasses__" [] R s fun l s =>
                (W.isList l = false → R = (.error (.typeError "__subclasses__() must return a list"), s)) ∧
                (W.isList l = true → SubclassesThen W impl subclass l R fuel 0 s fun r s =>
                  (r = true → yes s) ∧ (r = false → refused s))))))

/-- `issubclass(subclass, self)`, for a `self` whose class has this `__subclasscheck__`. -/
def SubclasscheckIs (F : ∀ {σ : Type}, AWorld σ → Nat → Ref → Ref → AM σ Bool) : Prop :=
  ∀ (σ : Type) (W : AWorld σ) (fuel : Nat) (self subclass : Ref) (s : St σ),
    let R := F W fuel self subclass s
    (W.isType subclass s = false → R = (.error (.typeError "issubclass() arg 1 must be a class"), s)) ∧
    (W.isType subclass s = true → ImplThen W self R s fun impl s => InSetThen W impl .cache subclass R s fun incache s =>
      (incache = true → R = (.ok true, s)) ∧
      (incache = false →
        let d := s.2.dataOf impl
        (d.version < s.2.counter → HookThen W fuel impl self subclass R
          (s.1, s.2.upd impl { d with negative := d.negative.map (fun _ => []), version := s.2.counter })) ∧
        (¬ d.version < s.2.counter → InSetThen W impl .negative subclass R s fun neg s =>
          (neg = true → R = (.ok false, s)) ∧ (neg = false → HookThen W fuel impl self subclass R s))))

/-! ### Lib/abc.py -/

/-- `ABCMeta.__new__`: `super().__new__` gets the five arguments as they were given; `_abc_init` gets the class that it made;
then the result is that class, whatever `_abc_init` returned. -/
def NewIs (F : ∀ {σ : Type}, AWorld σ → AbcFns σ → Ref → Ref → Ref → Ref → List (String × Ref) → AM σ Ref) : Prop :=
  ∀ (σ : Type) (W : AWorld σ) (A : AbcFns σ) (mcls name bases ns : Ref) (kw : List (String × Ref)) (s : St σ),
    let R := F W A mcls name bases ns kw s
    Then (W.superNew mcls name bases ns kw s) R fun cls s => Then (A.init cls s) R fun _ s => R = (.ok cls, s)

/-- `_abc_init(self)` returns `None` after `InitThen`. -/
def InitIs (F : ∀ {σ : Type}, AWorld σ → Nat → Ref → AM σ Ref) : Prop :=
  ∀ (σ : Type) (W : AWorld σ) (fuel : Nat) (self : Ref) (s : St σ),
    InitThen W fuel self (F W fuel self s) s fun s' => F W fuel self s = (.ok W.none, s')

/-- `print(<parts>, file=file)`. -/
def PrintThen (W : AWorld σ) (file : Ref) (text : List Piece) (R : Py β × St σ) (s : St σ) (k : St σ → Prop) : Prop :=
  Then (W.call W.print [W.joined text] [("file", file)] s) R fun _ s => k s

/-- The line of `x`: its `repr`, formatted, after the label. -/
def LineThen (W : AWorld σ) (file : Ref) (label : String) (x : Ref) (R : Py β × St σ) (s : St σ) (k : St σ → Prop) : Prop :=
  Then (W.repr x s) R fun r s => Then (W.format r s) R fun t s => PrintThen W file [.lit label, .obj t] R s k

/-- `cls._dump_registry(file)`: six lines, each made and printed before the next is looked at. The counter is read after the
first line, and the four values of `_get_dump(cls)` after the second. -/
def DumpIs (F : ∀ {σ : Type}, AWorld σ → AbcFns σ → Ref → Ref → AM σ Ref) : Prop :=
  ∀ (σ : Type) (W : AWorld σ) (A : AbcFns σ) (cls file : Ref) (s : St σ),
    let R := F W A cls file s
    Then (W.getattr cls (W.str "__module__") s) R fun m s => Then (W.format m s) R fun m s =>
    Then (W.getattr cls (W.str "__qualname__") s) R fun q s => Then (W.format q s) R fun q s =>
    PrintThen W file [.lit "Class: ", .obj m, .lit ".", .obj q] R s fun s =>
    Then (A.cacheToken s) R fun token s => Then (W.format token s) R fun token s =>
    PrintThen W file [.lit "Inv. counter: ", .obj token] R s fun s =>
    Then (A.getDump cls s) R fun d s => Then (W.unpack4 d s) R fun d s =>
    LineThen W file "_abc_registry: " d.1 R s fun s =>
    LineThen W file "_abc_cache: " d.2.1 R s fun s =>
    LineThen W file "_abc_negative_cache: " d.2.2.1 R s fun s =>
    LineThen W file "_abc_negative_cache_version: " d.2.2.2 R s fun s => R = (.ok W.none, s)

/-- `_get_dump(self)`: a tuple of copies of the registry, the cache and the negative cache, in this order, and the version. -/
def GetDumpIs (F : ∀ {σ : Type}, AWorld σ → Ref → AM σ Ref) : Prop :=
  ∀ (σ : Type) (W : AWorld σ) (self : Ref) (s : St σ),
    ImplThen W self (F W self s) s fun impl s' =>
      F W self s = W.newDump (s'.2.members impl .registry) (s'.2.members impl .cache) (s'.2.members impl .negative)
        (s'.2.dataOf impl).version s'

/-! ### `update_abstractmethods` -/

/-- The names that one base lists: `cls.name` is read, `None` when it is not there, and the name is added when that is
abstract. -/
def UpdNamesThen (W : AWorld σ) (cls abstracts it : Ref) (R : Py β × St σ) : Nat → St σ → (St σ → Prop) → Prop
  | 0, s, _ => R = (.error .modelFuel, s)
  | n + 1, s, k => Then (W.next it s) R fun key s =>
    (key = none → k s) ∧
    (∀ name, key = some name → OptThen W cls name R s fun v s => AbstractThen W (v.getD W.none) R s fun b s =>
      AddIfThen W b abstracts name R s fun s => UpdNamesThen W cls abstracts it R n s k)

/-- The bases that the iterator gives: one without `__abstractmethods__` adds nothing. -/
def UpdBasesThen (W : AWorld σ) (fuel : Nat) (cls abstracts it : Ref) (R : Py β × St σ) : Nat → St σ → (St σ → Prop) → Prop
  | 0, s, _ => R = (.error .modelFuel, s)
  | n + 1, s, k => Then (W.next it s) R fun base s =>
    (base = none → k s) ∧
    (∀ scls, base = some scls → OptThen W scls (W.str "__abstractmethods__") R s fun names s =>
      (names = none → UpdBasesThen W fuel cls abstracts it R n s k) ∧
      (∀ l, names = some l → Then (W.iter l s) R fun names s =>
        UpdNamesThen W cls abstracts names R fuel s fun s => UpdBasesThen W fuel cls abstracts it R n s k))

/-- The items of the class itself. -/
def UpdOwnThen (W : AWorld σ) (abstracts it : Ref) (R : Py β × St σ) : Nat → St σ → (St σ → Prop) → Prop
  | 0, s, _ => R = (.error .modelFuel, s)
  | n + 1, s, k => Then (W.next it s) R fun item s =>
    (item = none → k s) ∧
    (∀ i, item = some i → Then (W.unpack2 i s) R fun p s => AbstractThen W p.2 R s fun b s =>
      AddIfThen W b abstracts p.1 R s fun s => UpdOwnThen W abstracts it R n s k)

/-- `update_abstractmethods(cls)`. -/
def UpdateIs (F : ∀ {σ : Type}, AWorld σ → Nat → Ref → AM σ Ref) : Prop :=
  ∀ (σ : Type) (W : AWorld σ) (fuel : Nat) (cls : Ref) (s : St σ),
    let R := F W fuel cls s
    OptThen W cls (W.str "__abstractmethods__") R s fun old s =>
      (old = none → R = (.ok cls, s)) ∧
      (old ≠ none →
        Then (W.newSet false s) R fun abstracts s =>
        Then (W.getattr cls (W.str "__bases__") s) R fun bases s => Then (W.iter bases s) R fun it s =>
        UpdBasesThen W fuel cls abstracts it R fuel s fun s =>
        Then (W.getattr cls (W.str "__dict__") s) R fun d s => MethodThen W d "items" [] R s fun items s =>
        Then (W.iter items s) R fun it s =>
        UpdOwnThen W abstracts it R fuel s fun s =>
        Then (W.frozenOf abstracts s) R fun f s =>
        Then (W.setattr cls (W.str "__abstractmethods__") f s) R fun _ s => R = (.ok cls, s))

end

end PyLean.CoreLibs.Operator.AbcObj
