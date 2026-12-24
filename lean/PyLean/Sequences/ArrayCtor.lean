import PyLean.Sequences.ArrayPickle

/-!
`array.array` construction, pickling and teardown (`Modules/arraymodule.c`, CPython 3.15.2):
`array_new`, `array._array_reconstructor`, `__reduce_ex__`, the machine format code of `u` and
`w`, `buffer_info` and `array_dealloc`.
-/

namespace PyLean.Sequences

open PyLean

set_option linter.unusedSectionVars false

/-! ### `array_dealloc` -/

/-- `PyObject_ClearWeakRefs` as a loop: every callback runs on a dead reference, in list order, on
the world the previous one left, and an exception does not stop the loop; the exceptions are
reported in that order. -/
def clearStepA {W : Type} (acc : W × List PyExc) : AWRef W → W × List PyExc
  | .basic => acc
  | .cb f => ((f false acc.1).1, acc.2 ++ (f false acc.1).2.toList)

theorem clearA_fold {W : Type} : ∀ (wl : List (AWRef W)) (w : W) (es : List PyExc),
    wl.foldl clearStepA (w, es) = ((clearWeakRefsA wl w).1, es ++ (clearWeakRefsA wl w).2)
  | [], w, es => by simp [clearWeakRefsA]
  | .basic :: rest, w, es => by
    simp only [List.foldl_cons, clearStepA, clearWeakRefsA]
    exact clearA_fold rest w es
  | .cb f :: rest, w, es => by
    simp only [List.foldl_cons, clearStepA, clearWeakRefsA]
    rw [clearA_fold rest (f false w).1 (es ++ (f false w).2.toList)]
    simp

/-- `array_dealloc`, whole body, for every world, type-release hook and weak reference list: the
callbacks of the weak references all run first (`FT_CLEAR_WEAKREFS`, :899), each on a reference
already dead, in list order, in the world the previous one left, with their exceptions reported
to `sys.unraisablehook` in that order and none stopping the rest; only then is the type released
(:904), in the world the callbacks left. The witness: callbacks `a` (raises), `b`, `c` (raises)
log `a b c`, then the release logs `D`, and both exceptions are reported in order. -/
def ArrayDealloc : Prop :=
  (∀ (W : Type) (h : ArrDeallocHooks W) (wl : List (AWRef W)) (w : W),
    arrDealloc h wl w = (h.dropType (wl.foldl clearStepA (w, [])).1, (wl.foldl clearStepA (w, [])).2)) ∧
  arrDealloc (W := List Nat) ⟨fun w => w ++ [68]⟩
      [.cb (fun alive w => (w ++ [if alive then 0 else 97], some (.valueError "E1"))), .basic,
       .cb (fun alive w => (w ++ [if alive then 0 else 98], none)),
       .cb (fun alive w => (w ++ [if alive then 0 else 99], some (.typeError "E2")))] [] =
    ([97, 98, 99, 68], [.valueError "E1", .typeError "E2"])

theorem arrayDealloc_proven : ArrayDealloc := by
  refine ⟨fun W h wl w => ?_, by decide⟩
  rw [clearA_fold wl w []]
  unfold arrDealloc
  cases wl with
  | nil => simp [clearWeakRefsA]
  | cons r rest => simp

/-! ### `buffer_info` -/

/-- `a.buffer_info()` for every array (type invariant `Alloc`: `len <= allocated`, a NULL buffer
only when empty) and every non-zero buffer address: the length times the item size is the size of
the buffer in bytes (Doc/library/array.rst, buffer_info: "The size of the memory buffer in bytes
can be computed as `array.buffer_info()[1] * array.itemsize`"); the address is 0 exactly when the
array has no buffer, which happens only for an empty array, and is the buffer's address otherwise.
A new array of `n` items reports `(addr, n)`, or `(0, 0)` when empty. -/
def ArrayBufferInfo : Prop :=
  (∀ (a : Arr) (addr : Nat), addr ≠ 0 → a.Alloc →
    (arrBufferInfo a addr).2 * a.tc.itemsize = (arrToBytes a).length ∧
    ((arrBufferInfo a addr).1 = 0 ↔ a.hasBuf = false) ∧
    ((arrBufferInfo a addr).1 = 0 → a.items = []) ∧
    (a.hasBuf = true → (arrBufferInfo a addr).1 = addr)) ∧
  (∀ (t : String) (tc : TC) (n : Int) (addr : Nat) (a : Arr), 0 ≤ n → newArr t tc n = .ok a →
    arrBufferInfo a addr = (if n > 0 then (addr : Int) else 0, n))

theorem arrayBufferInfo_proven : ArrayBufferInfo := by
  refine ⟨fun a addr h0 ha => ⟨?_, ?_, ?_, ?_⟩, fun t tc n addr a hn h => ?_⟩
  · unfold arrBufferInfo
    simp only
    rw [length_arrToBytes, Int.natCast_mul]
    congr 1
    rcases itemsize_cases a.tc with h | h | h | h | h <;> rw [h] <;> rfl
  · unfold arrBufferInfo
    cases hb : a.hasBuf <;> simp [h0]
  · intro h
    apply ha.2
    unfold arrBufferInfo at h
    cases hb : a.hasBuf
    · rfl
    · simp [hb] at h; omega
  · intro hb
    simp [arrBufferInfo, hb]
  · unfold newArr at h
    split at h
    · simp at h
    · have : a = ⟨tc, List.replicate n.toNat 0, n, decide (n > 0), 0, t⟩ := by simpa using h.symm
      subst this
      simp only [arrBufferInfo, List.length_replicate]
      by_cases hp : n > 0
      · simp [hp]; omega
      · simp [hp]; omega

/-! ### `typecode_to_mformat_code` for `u` and `w` -/

theorem itemBytes_uw (tc : TC) (htc : tc = .u ∨ tc = .w) : itemBytes tc = itemBytes .w := by
  rcases htc with h | h <;> subst h <;> rfl

theorem decodeUTF32_items (cps : List Nat) (hv : ∀ c ∈ cps, c ≤ 1114111 ∧ ¬ (55296 ≤ c ∧ c ≤ 57343))
    (tc : TC) (htc : tc = .u ∨ tc = .w) :
    decodeUTF32 ((cps.map (fun c : Nat => (c : Int))).flatMap (itemBytes tc)) false = .ok cps := by
  rw [itemBytes_uw tc htc]
  have hl : ((cps.map (fun c : Nat => (c : Int))).flatMap (itemBytes .w)).length = cps.length * 4 := by
    have := length_arrToBytes ⟨.w, cps.map (fun c : Nat => (c : Int)), 0, false, 0, ""⟩
    simp only [arrToBytes, List.length_map] at this
    rw [this]; rfl
  have hunits : utf32Units ((cps.map (fun c : Nat => (c : Int))).flatMap (itemBytes .w)) false = cps := by
    unfold utf32Units
    have hc := chunks_flatMap .w (cps.map (fun c : Nat => (c : Int)))
      ((cps.map (fun c : Nat => (c : Int))).flatMap (itemBytes .w)).length (by
        rw [hl]; simp only [List.length_map]; omega)
    simp only [show TC.itemsize .w = 4 from rfl, Int.reduceToNat] at hc
    rw [hc, List.map_map, List.map_map]
    conv => rhs; rw [← List.map_id cps]
    apply List.map_congr_left
    intro c hcm
    have hr := hv c hcm
    have hib := itemOfBytes_itemBytes .w (c : Int) (by simp only [TC.lo, TC.hi]; omega)
    simp only [itemOfBytes, TC.isSigned, Bool.false_or, Bool.false_eq_true, ite_false,
      show (TC.w == TC.u) = false from rfl] at hib
    simp only [Function.comp, id, Bool.false_eq_true, ite_false]
    omega
  unfold decodeUTF32
  rw [hl, iteF (by omega), hunits]
  have : cps.any (fun u => decide (u > 1114111 ∨ (55296 ≤ u ∧ u ≤ 57343))) = false := by
    rw [List.any_eq_false]
    intro c hc
    have := hv c hc
    simp only [decide_eq_true_eq]
    omega
  dsimp only
  rw [this]
  rfl

/-- `typecode_to_mformat_code` for `u` and `w` (arraymodule.c:2151-2161, `sizeof(wchar_t) == 4`,
little-endian): the code names the row whose decoding recovers the characters. For every `u` or
`w` array holding characters that are Unicode scalar values (no surrogate; the C items, `wchar_t`
or `Py_UCS4`, as `array('u'/'w', s)` stores them), the reconstructor's slow-path conversion for
the code `typecode_to_mformat_code(a.typecode)` turns `a.tobytes()` back into the str `s`, which
`make_array` then gets with the same typecode; both typecodes share the code, a little-endian row.
A code naming another row (`UTF16_LE`, an integer row, `UTF32_BE`) decodes `'a'` to another string,
to a list, or fails. -/
def ArrayMformatUW : Prop :=
  mformatOf .u = mformatOf .w ∧ (mformatDescr (mformatOf .w)).2.2 = false ∧
  ∀ (a : Arr) (cps : List Nat), (a.tc = .u ∨ a.tc = .w) → a.items = cps.map (fun c : Nat => (c : Int)) →
    (∀ c ∈ cps, c ≤ 1114111 ∧ ¬ (55296 ≤ c ∧ c ≤ 57343)) →
    mformatConvert a.tc a.tc.code (mformatOf a.tc) (arrToBytes a) = .ok (a.tc.code, .str cps)

theorem arrayMformatUW_proven : ArrayMformatUW := by
  refine ⟨rfl, rfl, fun a cps htc hi hv => ?_⟩
  have hd := decodeUTF32_items cps hv a.tc htc
  have hm : mformatOf a.tc = 20 := by rcases htc with h | h <;> rw [h] <;> rfl
  unfold mformatConvert arrToBytes
  rw [hm, hi]
  simp only [mformatDescr, Int.reduceEq, or_self, ite_false, or_false, false_or, ite_true,
    decide_true, decide_false]
  rw [hd]

/-! ### `array._array_reconstructor` -/

/-- `array__array_reconstructor_impl`, its checks in C order and the two ways it reads `items`, for
every audit/warning environment, typecode, code and items: a non-type first argument raises
`TypeError("first argument must be a type object, not T")` whatever the other arguments are; a type
that is not a subtype of `array.array` raises `TypeError("N is not a subtype of array.array")`
before the typecode is looked at; then an unknown typecode raises the `ValueError` before the code
is checked, a code outside `0..27` the `ValueError` before `items` is checked, and a non-`bytes`
`items` the `TypeError`. `PyBytes_Check` accepts `bytes` subclasses: on the fast path (the code of
the typecode) `make_array` hands the object to `array_new`, whose `frombytes` reads it through its
buffer protocol (a `__buffer__` the class defines), while the slow path reads the contents
directly and is the same as for exact bytes; a slow-path length that is not a multiple of the row's
size raises `ValueError("string length not a multiple of item size")`. Witness (3.15.2):
`_array_reconstructor(array, 'i', 8, B(b'\x01\x00'))` with `B.__buffer__` giving
`memoryview(b'\x07\x00\x00\x00')` is `array('i', [7])`. The conversions of the slow path are
`ArrayMformatSlow`, `ArrayMformatUW` and `ArrayReconstructUTF`. -/
def ArrayReconstructChecks : Prop :=
  ∀ (env : NewEnv) (typecode : String) (m : Int) (items : ItemsArg),
    (∀ t, reconstructImpl env (.notType t) typecode m items =
      .error (.typeError s!"first argument must be a type object, not {tname200 t}")) ∧
    (∀ n, reconstructImpl env (.type n false) typecode m items =
      .error (.typeError s!"{tname200 n} is not a subtype of array.array")) ∧
    (∀ n, (∀ tc : TC, tc.code ≠ typecode) → reconstructImpl env (.type n true) typecode m items =
      .error (.valueError "second argument must be a valid type code")) ∧
    (∀ n (tc : TC), (m < 0 ∨ m > 27) → reconstructImpl env (.type n true) tc.code m items =
      .error (.valueError "third argument must be a valid machine format code.")) ∧
    (∀ n (tc : TC) t, 0 ≤ m → m ≤ 27 → reconstructImpl env (.type n true) tc.code m (.other t) =
      .error (.typeError s!"fourth argument should be bytes, not {tname200 t}")) ∧
    (∀ n (tc : TC) bs, reconstructImpl env (.type n true) tc.code (mformatOf tc) (.bytes bs) =
      makeArray env n tc.code (.bytes bs)) ∧
    (∀ n (tc : TC) bs view, reconstructImpl env (.type n true) tc.code (mformatOf tc) (.bytesSub bs view) =
      makeArray env n tc.code (.buf view)) ∧
    (∀ n (tc : TC) bs view, 0 ≤ m → m ≤ 27 → m ≠ mformatOf tc →
      reconstructImpl env (.type n true) tc.code m (.bytesSub bs view) =
        reconstructImpl env (.type n true) tc.code m (.bytes bs)) ∧
    (∀ n (tc : TC) bs, 0 ≤ m → m ≤ 27 → m ≠ mformatOf tc → bs.length % (mformatDescr m).1 ≠ 0 →
      reconstructImpl env (.type n true) tc.code m (.bytes bs) =
        .error (.valueError "string length not a multiple of item size")) ∧
    (∃ b, reconstructImpl NewEnv.quiet (.type "array" true) "i" 8 (.bytesSub [1, 0] (.ok ([7, 0, 0, 0], 1))) = .ok b ∧
      b.items = [7] ∧ b.tc = .i)

theorem find_none (typecode : String) (h : ∀ tc : TC, tc.code ≠ typecode) :
    TC.all.find? (fun t => t.code == typecode) = none := by
  rw [List.find?_eq_none]
  intro t _
  simp only [beq_iff_eq]
  exact h t

theorem arrayReconstructChecks_proven : ArrayReconstructChecks := by
  intro env typecode m items
  have hr := mformat_range
  refine ⟨fun t => rfl, fun n => rfl, fun n h => ?_, fun n tc h => ?_, fun n tc t h0 h1 => ?_,
    fun n tc bs => ?_, fun n tc bs view => ?_, fun n tc bs view h0 h1 hne => ?_,
    fun n tc bs h0 h1 hne hl => ?_, ⟨_, rfl, rfl, rfl⟩⟩
  · simp only [reconstructImpl, find_none typecode h]
  · simp only [reconstructImpl, find_code]
    rw [iteT h]
  · have hA : ¬ (m < 0 ∨ m > 27) := by omega
    simp only [reconstructImpl, find_code, hA, ite_false]
  · simp only [reconstructImpl, find_code, hr tc, ite_false, reconstructBytes, true_or, ite_true]
  · simp only [reconstructImpl, find_code, hr tc, ite_false, reconstructBytes, true_or, ite_true]
  · have hA : ¬ (m < 0 ∨ m > 27) := by omega
    have hB : ¬ (m = mformatOf tc ∨ m = -1) := by omega
    simp only [reconstructImpl, find_code, hA, hB, ite_false, reconstructBytes]
  · have hA : ¬ (m < 0 ∨ m > 27) := by omega
    have hB : ¬ (m = mformatOf tc ∨ m = -1) := by omega
    simp only [reconstructImpl, find_code, hA, hB, ite_false, reconstructBytes]
    rw [iteT hl]

/-! ### `__reduce_ex__` -/

/-- `array_array___reduce_ex___impl`, whole body, for every array, outcome of the first import of
`array._array_reconstructor`, outcome of the `__dict__` lookup and argument: a failed import is
raised first, whatever the argument; an argument that is neither an int nor an instance of an int
subclass raises `TypeError("__reduce_ex__ argument should be an integer")` before `__dict__` is
looked up, even one with `__index__`; an int subclass (`bool` included) counts by its value, its
own `__index__` not called; a value outside a C `long` raises `OverflowError` before `__dict__`
is looked up; then an exception of the `__dict__` lookup is raised; otherwise protocols below 3
give `(type(a), (typecode, a.tolist()), dict)`, raising the error of `tolist` (a `u`/`w` item
outside `range(0x110000)`), and protocols from 3 on give
`(_array_reconstructor, (type(a), typecode, typecode_to_mformat_code(typecode), a.tobytes()), dict)`,
`dict` being the `__dict__` object or `None` when there is none. Smoke-tested on 3.15.2:
`__reduce_ex__(True)` gives the list form, an int subclass whose `__index__` returns 8 and whose
value is 1 the list form, `__reduce_ex__(Idx(3))` and `3.0` `TypeError`, a `__dict__` property
raising `KeyError` raises it for protocol 1 but `OverflowError` wins for `2**63`. -/
def ArrayReduceEx : Prop :=
  (∀ (t : String) (n : Int) (f i c : Option Ret), longCheck (.user t (.int n) f i c) = some n) ∧
  (∀ n : Int, longCheck (.int n) = some n) ∧
  (∀ v : PyVal, (∀ n, v ≠ .int n) → (∀ t n f i c, v ≠ .user t (.int n) f i c) → longCheck v = none) ∧
  ∀ (D : Type) (a : Arr) (recon : Py Unit) (getDict : Py (Option D)) (v : PyVal),
    (∀ e, recon = .error e → arrReduceEx a recon getDict v = .error e) ∧
    (recon = .ok () → longCheck v = none →
      arrReduceEx a recon getDict v = .error (.typeError "__reduce_ex__ argument should be an integer")) ∧
    (∀ p, recon = .ok () → longCheck v = some p → (p < longMin ∨ p > longMax) →
      arrReduceEx a recon getDict v = .error (.overflowError "Python int too large to convert to C long")) ∧
    (∀ p e, recon = .ok () → longCheck v = some p → longMin ≤ p → p ≤ longMax → getDict = .error e →
      arrReduceEx a recon getDict v = .error e) ∧
    (∀ p d, recon = .ok () → longCheck v = some p → longMin ≤ p → p < 3 → getDict = .ok d →
      arrReduceEx a recon getDict v = (arrToList a).map (fun vs => .asList a.tname a.tc.code vs d)) ∧
    (∀ p d, recon = .ok () → longCheck v = some p → 3 ≤ p → p ≤ longMax → getDict = .ok d →
      arrReduceEx a recon getDict v = .ok (.asBytes a.tname a.tc.code (mformatOf a.tc) (arrToBytes a) d))

theorem arrayReduceEx_proven : ArrayReduceEx := by
  refine ⟨fun _ _ _ _ _ => rfl, fun _ => rfl, fun v h1 h2 => ?_, fun D a recon getDict v =>
    ⟨fun e he => ?_, fun hr hl => ?_, fun p hr hl hp => ?_, fun p e hr hl h0 h1 hd => ?_,
     fun p d hr hl h0 h1 hd => ?_, fun p d hr hl h0 h1 hd => ?_⟩⟩
  · cases v with
    | int n => exact absurd rfl (h1 n)
    | user t b f i c =>
      cases b with
      | int n => exact absurd rfl (h2 t n f i c)
      | _ => rfl
    | _ => rfl
  · subst he; rfl
  · subst hr; simp only [arrReduceEx, hl]
  · subst hr; simp only [arrReduceEx, hl]; rw [iteT hp]
  · subst hr hd; simp only [arrReduceEx, hl]
    rw [iteF (by unfold longMin longMax at *; omega)]
  · subst hr hd
    have hm := mformat_range a.tc
    simp only [arrReduceEx, hl]
    rw [iteF (by unfold longMin longMax at *; omega), iteT (Or.inr h1)]
    cases arrToList a <;> rfl
  · subst hr hd
    have hm := mformat_range a.tc
    simp only [arrReduceEx, hl]
    rw [iteF (by unfold longMin longMax at *; omega), iteF (by omega)]

/-! ### `array_new` -/

/-- `array_new`, whole body up to the initialiser, for every environment, type and argument tuple:
keyword arguments are refused first (for `array.array` and subclasses that keep its `__init__`),
whatever the positional arguments; then `PyArg_ParseTuple` counts the arguments (none: "at least
1", three or more: "at most 2 ... (N given)") before it converts the typecode, whose error comes
before the audit hook runs; a refusing audit hook comes before the `'u'` warning and before the
initialiser is looked at; the `'u'` `DeprecationWarning`, when a filter makes it an error, is raised
for `'u'` and only for `'u'` (not `'w'`); otherwise the initialiser decides (`arrNew`), the
typecode alone giving no initialiser. -/
def ArrayNewCall : Prop :=
  ∀ (env : NewEnv) (tname : String),
    (∀ args, arrNewCall env true tname args = .error (.typeError "array.array() takes no keyword arguments")) ∧
    arrNewCall env false tname (.count 0) = .error (.typeError "array() takes at least 1 argument (0 given)") ∧
    (∀ n, 3 ≤ n → arrNewCall env false tname (.count n) =
      .error (.typeError s!"array() takes at most 2 arguments ({n} given)")) ∧
    (∀ tc e init, arrCtorCheck tc = .error e → arrNewCall env false tname (.two tc init) = .error e ∧
      arrNewCall env false tname (.one tc) = .error e) ∧
    (∀ tc s init, arrCtorCheck tc = .ok s → arrNewCall env false tname (.two tc init) = arrNewParsed env tname s init ∧
      arrNewCall env false tname (.one tc) = arrNewParsed env tname s .none) ∧
    (∀ s init e, env.audit = .error e → arrNewParsed env tname s init = .error e) ∧
    (∀ init e, env.audit = .ok () → env.warnU = some e → arrNewParsed env tname "u" init = .error e) ∧
    (∀ s init, env.audit = .ok () → s ≠ "u" → arrNewParsed env tname s init = arrNew tname s init) ∧
    (∀ s init, env.audit = .ok () → env.warnU = none → arrNewParsed env tname s init = arrNew tname s init)

theorem arrayNewCall_proven : ArrayNewCall := by
  intro env tname
  refine ⟨fun _ => rfl, rfl, fun n hn => ?_, fun tc e init he => ?_, fun tc s init hs => ?_,
    fun s init e he => ?_, fun init e ha hw => ?_, fun s init ha hs => ?_, fun s init ha hw => ?_⟩
  · simp only [arrNewCall, Bool.false_eq_true, ite_false]; rw [iteF (show ¬ n = 0 by omega)]
  · simp only [arrNewCall, he]; exact ⟨rfl, rfl⟩
  · simp only [arrNewCall, hs]; exact ⟨rfl, rfl⟩
  · simp only [arrNewParsed, he]
  · simp only [arrNewParsed, ha, hw]; rfl
  · simp only [arrNewParsed, ha]
    rw [iteF (by simpa using hs)]
  · simp only [arrNewParsed, ha, hw, ite_self]

/-- `array_new` from the initialiser checks on (arraymodule.c:3032-3178), for every type name,
typecode string and initialiser:
* a str initialiser for a typecode other than `u`/`w` raises
  `TypeError("cannot use a str to initialize an array with typecode 's'")`, and a `u`/`w` array
  `TypeError("cannot use a unicode array ...")`, for every string `s`, a bad typecode included
  (the checks run before the descriptor search);
* a non-iterable initialiser (anything but a list, tuple, bytes, bytearray, str or array) raises
  `PyObject_GetIter`'s `TypeError` before a bad typecode is noticed; otherwise a bad typecode
  raises `ValueError("bad typecode (...)")`;
* `bytes`/`bytearray` go through `frombytes`; a `bytes`/`bytearray` subclass instance through its
  buffer (`__buffer__`): its exception, or `frombytes` of the bytes and item size it gives;
* a list or tuple (subclass) is read with `PySequence_GetItem` and stored with `setarrayitem`,
  index by index, the first failure of either raised;
* an array of the same typecode is copied without reading its items, one of another typecode is
  iterated (`arrItems`: a `u`/`w` item outside `range(0x110000)` stops it with `ValueError`). -/
def ArrayNewInit : Prop :=
  ∀ (t s : String),
    (s ≠ "u" → s ≠ "w" → ∀ cps, arrNew t s (.str cps) =
      .error (.typeError s!"cannot use a str to initialize an array with typecode '{s}'")) ∧
    (s ≠ "u" → s ≠ "w" → ∀ o : Arr, (o.tc = .u ∨ o.tc = .w) → arrNew t s (.arr o) =
      .error (.typeError s!"cannot use a unicode array to initialize an array with typecode '{s}'")) ∧
    (∀ tn, arrNew t s (.iter (.notIterable tn)) = .error (notIterableErr tn)) ∧
    ((∀ tc : TC, tc.code ≠ s) → ∀ init,
      (init = .none ∨ (∃ vs, init = .list vs) ∨ (∃ vs, init = .tuple vs) ∨ (∃ bs, init = .bytes bs) ∨
        (∃ v, init = .buf v) ∨ (∃ n g, init = .seq n g) ∨ (∃ xs e, init = .iter (.iter xs e))) →
      arrNew t s init =
        .error (.valueError "bad typecode (must be b, B, u, w, h, H, i, I, l, L, q, Q, e, f, d, Zf or Zd)")) ∧
    ∀ tc : TC, s = tc.code →
      (∀ bs, arrNew t s (.bytes bs) = arrFromBytes ⟨tc, [], 0, false, 0, t⟩ bs 1) ∧
      (∀ e, arrNew t s (.buf (.error e)) = .error e) ∧
      (∀ bs isz, arrNew t s (.buf (.ok (bs, isz))) = arrFromBytes ⟨tc, [], 0, false, 0, t⟩ bs isz) ∧
      (∀ (n : Nat) (get : Nat → Py PyVal), (n : Int) ≤ ssizeMax / tc.itemsize → arrNew t s (.seq n get) =
        ((List.range n).mapM (fun i => get i >>= tcSetitem tc true)).map
          (fun xs => ⟨tc, xs, n, decide ((n : Int) > 0), 0, t⟩)) ∧
      (∀ o : Arr, o.tc = tc → (o.items.length : Int) ≤ ssizeMax / tc.itemsize →
        ∃ b, arrNew t s (.arr o) = .ok b ∧ b.items = o.items ∧ b.tc = tc ∧ b.tname = t) ∧
      (∀ o : Arr, o.tc ≠ tc → (s = "u" ∨ s = "w" ∨ (o.tc ≠ .u ∧ o.tc ≠ .w)) →
        arrNew t s (.arr o) = arrNew t s (.iter (arrItems o)))

theorem arrNewBad_ok (s : String) (init : Init) (h1 : ∀ cps, init ≠ .str cps) (h2 : ∀ o, init ≠ .arr o) :
    arrNewBad s init = .ok () := by
  unfold arrNewBad
  split
  · rfl
  · cases init with
    | str cps => exact absurd rfl (h1 cps)
    | arr o => exact absurd rfl (h2 o)
    | _ => rfl

theorem arrayNewInit_proven : ArrayNewInit := by
  intro t s
  refine ⟨fun hu hw cps => ?_, fun hu hw o ho => ?_, fun tn => ?_, fun hbad init hk => ?_, fun tc hs => ?_⟩
  · simp only [arrNew, arrNewBad]
    rw [iteF (by simp [hu, hw])]
  · simp only [arrNew, arrNewBad]
    rw [iteF (by simp [hu, hw])]
    try simp only
    rw [iteT (by rcases ho with h | h <;> simp [h])]
  · unfold arrNew
    rw [arrNewBad_ok s (.iter (.notIterable tn)) (fun _ h => nomatch h) (fun _ h => nomatch h)]
  · unfold arrNew
    rw [arrNewBad_ok s init (by rintro cps rfl; simp at hk) (by rintro o rfl; simp at hk)]
    simp only
    rw [find_none s hbad]
    rcases hk with h | ⟨vs, h⟩ | ⟨vs, h⟩ | ⟨bs, h⟩ | ⟨v, h⟩ | ⟨n, g, h⟩ | ⟨xs, e, h⟩ <;> subst h <;> rfl
  · subst hs
    have hfind := find_code tc
    have hn0 : newArr t tc 0 = .ok ⟨tc, [], 0, false, 0, t⟩ :=
      newArr_ok t tc 0 (fits_zero ⟨tc, [], 0, false, 0, t⟩)
    refine ⟨fun bs => arrNew_bytes t tc bs, fun e => ?_, fun bs isz => ?_, fun n get hf => ?_,
      fun o ho hf => ?_, fun o ho hk => ?_⟩
    · unfold arrNew
      rw [arrNewBad_ok _ (.buf (.error e)) (fun _ h => nomatch h) (fun _ h => nomatch h)]
      simp only [hfind, Option.isSome_none, Bool.false_eq_true, ite_false, hn0]
    · unfold arrNew
      rw [arrNewBad_ok _ (.buf (.ok (bs, isz))) (fun _ h => nomatch h) (fun _ h => nomatch h)]
      simp only [hfind, Option.isSome_none, Bool.false_eq_true, ite_false, hn0]
      cases arrFromBytes ⟨tc, [], 0, false, 0, t⟩ bs isz <;> rfl
    · unfold arrNew
      rw [arrNewBad_ok _ (.seq n get) (fun _ h => nomatch h) (fun _ h => nomatch h)]
      simp only [hfind, Option.isSome_none, Bool.false_eq_true, ite_false, newArr_ok t tc n hf]
      cases (List.range n).mapM (fun i => get i >>= tcSetitem tc true) <;> rfl
    · subst ho
      have hb : arrNewBad o.tc.code (.arr o) = .ok () := by
        unfold arrNewBad
        split
        · rfl
        · simp only
          rw [iteF]
          intro h
          rcases (show o.tc = .u ∨ o.tc = .w by cases ho' : o.tc <;> simp_all) with h' | h' <;>
            simp_all [TC.code]
      unfold arrNew
      rw [hb]
      simp only [beq_self_eq_true, ite_true, hfind, Option.isSome_none, Bool.false_eq_true, ite_false,
        newArr_ok t o.tc _ hf]
      by_cases hl : (o.items.length : Int) > 0
      · rw [iteT hl]; exact ⟨_, rfl, rfl, rfl, rfl⟩
      · rw [iteF hl]
        have : o.items = [] := List.eq_nil_of_length_eq_zero (by omega)
        refine ⟨_, rfl, ?_, rfl, rfl⟩
        simp [this]
    · have hne : (tc.code == o.tc.code) = false := by
        cases tc <;> cases h : o.tc <;> simp_all [TC.code]
      have hb : arrNewBad tc.code (.arr o) = .ok () := by
        unfold arrNewBad
        split
        · rfl
        · simp only
          rw [iteF]
          rintro h
          rcases hk with h1 | h1 | ⟨h1, h2⟩
          · simp_all
          · simp_all
          · cases h' : o.tc <;> simp_all
      obtain ⟨xs, e, hxe⟩ : ∃ xs e, arrItems o = .iter xs e := ⟨_, _, rfl⟩
      unfold arrNew
      rw [hb, arrNewBad_ok _ (.iter (arrItems o)) (fun _ h => nomatch h) (fun _ h => nomatch h)]
      simp only [hne, Bool.false_eq_true, ite_false, hxe, Option.isSome_some, ↓reduceIte]

end PyLean.Sequences
