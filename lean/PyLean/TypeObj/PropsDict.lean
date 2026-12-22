import PyLean.TypeObj.Call

/-!
Properties of the dict lookup, `_Py_dict_lookup` through `compare_generic`,
`Objects/dictobject.c:1182`, modelled by `dictProbe` over the index table (`DictTable.lean`). They
quantify over every `Rt`, so over every `__eq__` and `__hash__`, and over every dict.
-/

namespace PyLean.TypeObj

/-- A slot the lookup passes without running Python code: not `DKIX_EMPTY`, and an entry there
is neither the key nor of the key's hash. -/
def Skippable (w : World) (a : Addr) (key : Val) (h : Int) (s : Nat) : Prop :=
  (dictKeysOf w a).slot s ≠ -1 ∧
  ∀ k v, 0 ≤ (dictKeysOf w a).slot s →
    (dictEntries w a)[(dictKeysOf w a).livePos ((dictKeysOf w a).slot s).toNat]? = some (k, v) →
    k.is key = false ∧ storedHash w a k ≠ h

/-- One slot passed: `do_lookup` goes on to the next slot of the probe sequence with the world
unchanged. -/
theorem doLookup_skip (rt : Rt) (a : Addr) (key : Val) (h : Int) (ver fuel i p : Nat) (w : World)
    (hs : Skippable w a key h i) :
    doLookup rt a key h ver (fuel + 1) i p w =
      doLookup rt a key h ver fuel (probeNext (dictKeysOf w a).log2 i p).1
        (probeNext (dictKeysOf w a).log2 i p).2 w := by
  obtain ⟨hne, hent⟩ := hs
  rw [doLookup]
  simp only [M.bind_app, getW_app]
  by_cases hge : 0 ≤ (dictKeysOf w a).slot i
  · simp only [hge, if_true]
    cases he : (dictEntries w a)[(dictKeysOf w a).livePos ((dictKeysOf w a).slot i).toNat]? with
    | none => rfl
    | some e =>
      obtain ⟨k, v⟩ := e
      obtain ⟨h1, h2⟩ := hent k v hge he
      simp [h1, h2]
  · simp [hge, hne]

/-- The walk over the first `n` slots of the probe sequence, all passed. -/
theorem doLookup_walk (rt : Rt) (a : Addr) (key : Val) (h : Int) (ver : Nat) (w : World) :
    ∀ (n fuel i p : Nat), (∀ s ∈ probeSlots (dictKeysOf w a).log2 n i p, Skippable w a key h s) →
      doLookup rt a key h ver (fuel + n) i p w =
        doLookup rt a key h ver fuel (probeIter (dictKeysOf w a).log2 n i p).1
          (probeIter (dictKeysOf w a).log2 n i p).2 w := by
  intro n
  induction n with
  | zero => intro fuel i p _; rfl
  | succ n ih =>
    intro fuel i p hall
    simp only [probeSlots, List.mem_cons] at hall
    have h0 := hall i (.inl rfl)
    rw [show fuel + (n + 1) = (fuel + n) + 1 by omega, doLookup_skip rt a key h ver _ i p w h0,
      ih fuel _ _ (fun s hs => hall s (.inr hs))]
    rfl

/-- **A different hash never runs `__eq__`.** When no entry of the dict is the key or shares its
hash, the lookup answers "absent" and leaves the world exactly as it was, whatever `Rt` does: no
comparison ran. The hypothesis on the probe sequence is the invariant that ends C's `for (;;)` in
`do_lookup` (`dk_usable` keeps `DKIX_EMPTY` slots, and the sequence reaches every slot), within
the model's step bound. -/
def DictProbeSkipsOtherHashes : Prop :=
  ∀ (rt : Rt) (a : Addr) (key : Val) (h : Int) (w : World) (n : Nat),
    n ≤ iterFuel →
    (∃ s ∈ probeSlots (dictKeysOf w a).log2 n (hashBits h % (dictKeysOf w a).size) (hashBits h),
      (dictKeysOf w a).slot s = -1) →
    (∀ k v, (k, v) ∈ dictEntries w a → k.is key = false ∧ storedHash w a k ≠ h) →
    dictProbe rt a key h iterFuel w = .ok none w

/-- The walk stops at the first `DKIX_EMPTY` slot of the first `n`. -/
theorem doLookup_empty (rt : Rt) (a : Addr) (key : Val) (h : Int) (ver : Nat) (w : World)
    (hent : ∀ k v, (k, v) ∈ dictEntries w a → k.is key = false ∧ storedHash w a k ≠ h) :
    ∀ (n fuel i p : Nat), n ≤ fuel →
      (∃ s ∈ probeSlots (dictKeysOf w a).log2 n i p, (dictKeysOf w a).slot s = -1) →
      doLookup rt a key h ver fuel i p w = .ok (some none) w := by
  intro n
  induction n with
  | zero => intro fuel i p _ hex; simp [probeSlots] at hex
  | succ n ih =>
    intro fuel i p hle hex
    obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    by_cases hi : (dictKeysOf w a).slot i = -1
    · rw [doLookup]
      simp [hi]
    · have hsk : Skippable w a key h i := by
        refine ⟨hi, fun k v _ he => hent k v ?_⟩
        exact List.mem_of_getElem? he
      rw [doLookup_skip rt a key h ver fuel i p w hsk]
      simp only [probeSlots, List.mem_cons] at hex
      obtain ⟨s, hs, hse⟩ := hex
      rcases hs with rfl | hs
      · exact absurd hse hi
      · exact ih fuel _ _ (by omega) ⟨s, hs, hse⟩

theorem dictProbeSkipsOtherHashes_proven : DictProbeSkipsOtherHashes := by
  intro rt a key h w n hn hex hent
  rw [show iterFuel = 99999 + 1 from rfl, dictProbe]
  simp only [M.bind_app, getW_app]
  rw [doLookup_empty rt a key h _ w hent n _ _ _ (by simpa [iterFuel] using hn) hex]
  rfl

/-- **A key object already in the dict is found without running Python code** when every slot
before its own on its hash's probe sequence is passed over (`DKIX_DUMMY`, or an entry that is
neither the key nor of its hash): the identity test comes before any `__eq__` (`compare_generic`,
`Objects/dictobject.c:1187`), whatever `Rt` does. "Before" is the probe order of the table, not
insertion order (`typeobj-dict-lookup-identity-insertion-order` is refuted). -/
def DictProbeFindsIdentical : Prop :=
  ∀ (rt : Rt) (a : Addr) (key : Val) (h : Int) (w : World) (pre : List Nat) (s : Nat) (k v : Val),
    probeSlots (dictKeysOf w a).log2 (pre.length + 1) (hashBits h % (dictKeysOf w a).size)
      (hashBits h) = pre ++ [s] →
    pre.length < iterFuel →
    0 ≤ (dictKeysOf w a).slot s →
    (dictEntries w a)[(dictKeysOf w a).livePos ((dictKeysOf w a).slot s).toNat]? = some (k, v) →
    k.is key = true →
    (∀ s' ∈ pre, Skippable w a key h s') →
    dictProbe rt a key h iterFuel w =
      .ok (some ((dictKeysOf w a).livePos ((dictKeysOf w a).slot s).toNat)) w

theorem probeSlots_succ_last (log2 : Nat) :
    ∀ (n i p : Nat), probeSlots log2 (n + 1) i p =
      probeSlots log2 n i p ++ [(probeIter log2 n i p).1] := by
  intro n
  induction n with
  | zero => intro i p; rfl
  | succ n ih =>
    intro i p
    show i :: probeSlots log2 (n + 1) (probeNext log2 i p).1 (probeNext log2 i p).2 =
      (i :: probeSlots log2 n (probeNext log2 i p).1 (probeNext log2 i p).2) ++
        [(probeIter log2 n (probeNext log2 i p).1 (probeNext log2 i p).2).1]
    rw [ih]
    rfl

theorem dictProbeFindsIdentical_proven : DictProbeFindsIdentical := by
  intro rt a key h w pre s k v hsl hlen hge he hk hpre
  rw [probeSlots_succ_last] at hsl
  have hlen' := congrArg List.length hsl
  simp only [List.length_append, List.length_singleton] at hlen'
  obtain ⟨h1, h2⟩ := List.append_inj hsl (by
    have := probeSlots_length (dictKeysOf w a).log2 pre.length
      (hashBits h % (dictKeysOf w a).size) (hashBits h)
    omega)
  have hs : (probeIter (dictKeysOf w a).log2 pre.length (hashBits h % (dictKeysOf w a).size)
      (hashBits h)).1 = s := by simpa using h2
  rw [show iterFuel = 99999 + 1 from rfl, dictProbe]
  simp only [M.bind_app, getW_app]
  have hw := doLookup_walk rt a key h (dictKeysOf w a).ver w pre.length
    (iterFuel - pre.length) (hashBits h % (dictKeysOf w a).size) (hashBits h)
    (fun s' hs' => hpre s' (h1 ▸ hs'))
  rw [show iterFuel - pre.length + pre.length = iterFuel by omega] at hw
  rw [hw, hs]
  obtain ⟨f, hf⟩ : ∃ f, iterFuel - pre.length = f + 1 := ⟨iterFuel - pre.length - 1, by omega⟩
  rw [hf, doLookup]
  simp [hge, he, hk]

/-- **The first entry of equal hash on the probe sequence is compared, and its error ends the
lookup.** When every slot before slot `s` on the hash's probe sequence is passed over, and slot
`s` holds an entry that is not the key but has the key's hash, the lookup runs
`PyObject_RichCompareBool(startkey, key, Py_EQ)` on it (`compare_generic`,
`Objects/dictobject.c:1191-1197`), and an exception from it is the lookup's (`DKIX_ERROR`), with
the world the comparison left, for every `Rt`. -/
def DictProbeFirstCompareRaises : Prop :=
  ∀ (rt : Rt) (a : Addr) (key : Val) (h : Int) (w : World) (pre : List Nat) (s : Nat) (k v : Val)
    (e : PyErr) (w1 : World),
    probeSlots (dictKeysOf w a).log2 (pre.length + 1) (hashBits h % (dictKeysOf w a).size)
      (hashBits h) = pre ++ [s] →
    pre.length < iterFuel →
    0 ≤ (dictKeysOf w a).slot s →
    (dictEntries w a)[(dictKeysOf w a).livePos ((dictKeysOf w a).slot s).toNat]? = some (k, v) →
    k.is key = false → storedHash w a k = h →
    (∀ s' ∈ pre, Skippable w a key h s') →
    richCompareBool rt k key .eq w = .err e w1 →
    dictProbe rt a key h iterFuel w = .err e w1

theorem dictProbeFirstCompareRaises_proven : DictProbeFirstCompareRaises := by
  intro rt a key h w pre s k v e w1 hsl hlen hge he hk hh hpre hc
  rw [probeSlots_succ_last] at hsl
  obtain ⟨h1, h2⟩ := List.append_inj hsl (by
    have := probeSlots_length (dictKeysOf w a).log2 pre.length
      (hashBits h % (dictKeysOf w a).size) (hashBits h)
    omega)
  have hs : (probeIter (dictKeysOf w a).log2 pre.length (hashBits h % (dictKeysOf w a).size)
      (hashBits h)).1 = s := by simpa using h2
  rw [show iterFuel = 99999 + 1 from rfl, dictProbe]
  simp only [M.bind_app, getW_app]
  have hw := doLookup_walk rt a key h (dictKeysOf w a).ver w pre.length
    (iterFuel - pre.length) (hashBits h % (dictKeysOf w a).size) (hashBits h)
    (fun s' hs' => hpre s' (h1 ▸ hs'))
  rw [show iterFuel - pre.length + pre.length = iterFuel by omega] at hw
  rw [hw, hs]
  obtain ⟨f, hf⟩ : ∃ f, iterFuel - pre.length = f + 1 := ⟨iterFuel - pre.length - 1, by omega⟩
  rw [hf, doLookup]
  simp [hge, he, hk, hh, hc]

/-- The earlier statement of `typeobj-dict-lookup-identity`, with "earlier" read as insertion
order, which the model used to probe in: a key object already in the dict is found without
running Python code when no entry inserted before it is the key or shares its hash. -/
def DictProbeFindsIdenticalInsertionOrder : Prop :=
  ∀ (rt : Rt) (a : Addr) (key : Val) (h : Int) (w : World) (i : Nat) (k v : Val),
    (dictEntries w a)[i]? = some (k, v) → k.is key = true →
    (∀ (j : Nat) (k' v' : Val), j < i → (dictEntries w a)[j]? = some (k', v') →
      k'.is key = false ∧ storedHash w a k' ≠ h) →
    dictProbe rt a key h iterFuel w = .ok (some i) w

/-- The dict after `d[a] = 1; d[c] = 3; del d[a]; d[e] = 4` with three keys of hash 1 (`a` is
`.obj 1`, `c` is `.obj 2`, `e` is `.obj 3`): `a` took slot 1 and `c` slot 6 (the next of the
sequence 1, 6, 7, ...); `del d[a]` left `DKIX_DUMMY` in slot 1, which `find_empty_slot` gives to
`e`. The entries are `c`, `e` in this order. -/
def reuseDict : Obj :=
  { cls := B.dict, body := .dict [(.obj 2, .int 3), (.obj 3, .int 4)],
    keyHashes := [(.obj 3, 1), (.obj 2, 1), (.obj 1, 1)],
    table := some { log2 := 3, unicode := false, indices := [-1, 2, -1, -1, -1, -1, 1, -1],
                    live := [false, true, true], usable := 2, ver := 1 } }

def reuseWorld : World := { heap := #[.val reuseDict] }

/-- An `Rt` whose comparisons log `eq` and answer `False`. -/
def loggingRt : Rt :=
  { (default : Rt) with richCompare := fun _ _ _ => do logEvent "eq"; pure (.bool false) }

/-- `c in d` on that dict: `c` is the first entry, but the probe meets `e` first (slot 1) and runs
`e.__eq__(c)`. On 3.15.2: `reuse [('e', 'q'), ('c', 'q')]` for a key `q` of hash 1, and
`bugs/typeobj-dict-lookup-probe-order.yaml`. -/
theorem dictProbeFindsIdenticalInsertionOrder_refuted : ¬ DictProbeFindsIdenticalInsertionOrder := by
  intro H
  have h1 := H loggingRt 0 (.obj 2) 1 reuseWorld 0 (.obj 2) (.int 3) rfl rfl
    (fun j _ _ hj => absurd hj (Nat.not_lt_zero j))
  have h2 : (match dictProbe loggingRt 0 (.obj 2) 1 iterFuel reuseWorld with
      | .ok _ w => w.trace
      | .err _ w => w.trace) = ([] : List String) := by
    rw [h1]; rfl
  revert h2
  decide

/-- **A NaN is unequal to every float, itself included, through `do_richcompare`.** With
`typeobj-richcomparebool-identity`, which makes `x == x` true in a container by the identity test,
this fixes `[nan] == [nan]`: true for one object and false for two. The two together reject both
a comparison that always answers true and one that always answers false. The operands are exact
floats, and `float`'s `tp_richcompare` is the C function, which is a type invariant. -/
def NanNeverEqual : Prop :=
  ∀ (rt : Rt) (a b : Addr) (x y : PyLean.Binary64.F64) (w : World),
    typeOf w (.obj a) = B.float → typeOf w (.obj b) = B.float →
    floatOf w (.obj a) = some x → floatOf w (.obj b) = some y → x.isNaN = true →
    slotOf w B.float .tp_richcompare = some (.c .float) →
    doRichcompare rt (.obj a) (.obj b) .eq w = .ok (.bool false) w ∧
    doRichcompare rt (.obj a) (.obj b) .ne w = .ok (.bool true) w

theorem nanNeverEqual_proven : NanNeverEqual := by
  intro rt a b x y w ta tb fa fb hn hs
  have hobj : floatObj w (.obj b) = .float y := by simp [floatObj, fb, tb]
  have heq : PyLean.Binary64.F64.eq x y = false := by
    simp [PyLean.Binary64.F64.eq, hn]
  have hne : PyLean.Binary64.F64.ne x y = true := by
    simp [PyLean.Binary64.F64.ne, heq]
  constructor
  · simp [doRichcompare, ta, tb, hs, callRichcompare, callRichcompareEq, fa, hobj,
      PyLean.Binary64.float_richcompare, PyLean.Binary64.compareDoubles, heq]
  · simp [doRichcompare, ta, tb, hs, callRichcompare, callRichcompareEq, fa, hobj,
      PyLean.Binary64.float_richcompare, PyLean.Binary64.compareDoubles, hne]

end PyLean.TypeObj
