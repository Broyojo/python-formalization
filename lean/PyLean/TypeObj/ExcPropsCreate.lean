import PyLean.TypeObj.ExcPropsGroup2
import PyLean.TypeObj.Interp

/-!
Properties of the `ExcCreate` functions: `_PyExc_CreateExceptionGroup`,
`BaseExceptionGroup.derive`, `PyUnicodeDecodeError_Create`, `_PyUnicodeTranslateError_Create`,
the `split` entry point, `_PyExc_InitState`, `create_exception_group_class` and
`_PyBuiltins_AddExceptions` (`Objects/exceptions.c`, CPython 3.15.2).

Hypotheses used here:

* `CLenOk`: a C string is at most `PY_SSIZE_T_MAX` bytes long. Type invariant: no object in
  memory is larger.
* `BegStatic w`: in `w`, `BaseExceptionGroup` is an instance of `type`, `type.tp_call` is
  `type_call`, and `BaseExceptionGroup.tp_new` is `BaseExceptionGroup_new`. Type invariant: both
  are static types with `Py_TPFLAGS_IMMUTABLETYPE`, so no Python code can change these slots, and
  the builtins world has them (`Builtins.lean`, `rowData`).
-/

namespace PyLean.TypeObj

/-! ## Strict UTF-8 of a C string -/

/-- The loop restated in `ExcCreate` is the reviewed `utf8StrictLoop` of `AbstractCApi.lean`. -/
theorem excUtf8Loop_eq (len : Nat) : ∀ (fuel pos : Nat) (rest : List Nat) (out : List Char),
    excUtf8Loop len fuel pos rest out = utf8StrictLoop len fuel pos rest out := by
  intro fuel
  induction fuel with
  | zero => intro pos rest out; rfl
  | succ f ih =>
    intro pos rest out
    cases rest with
    | nil => rfl
    | cons b t =>
      simp only [excUtf8Loop, utf8StrictLoop]
      split <;> simp_all

/-- A C string is at most `PY_SSIZE_T_MAX` bytes long. -/
def CLenOk (buf : List Nat) : Prop := ((cStrBytes buf).length : Int) ≤ PyLean.ssizeMax

/-- Strict UTF-8 of the C string in `buf`: its text, or its first malformed sequence. -/
def cStrDecode (buf : List Nat) : Option (Except (Nat × Nat × String) (List Char)) :=
  excUtf8Loop (cStrBytes buf).length ((cStrBytes buf).length + 1) 0 (cStrBytes buf) []

/-- What `s` passes for a pointer whose string decodes: `None` for `NULL`, else the text. -/
def CStrVal : Option (List Nat) → Val → Prop
  | none, v => v = .none
  | some buf, v => ∃ cs, cStrDecode buf = some (.ok cs) ∧ v = .str (String.ofList cs)

/-- The `UnicodeDecodeError` that strict UTF-8 raises for the malformed sequence `(s, e, r)` of
`u`: `PyUnicodeDecodeError_Create("utf-8", u, len(u), s, e, r)`, raised. -/
def decodeRaise (rt : Rt) (u : List Nat) (s e : Nat) (r : String) : M Val := do
  let x ← pyUnicodeDecodeErrorCreate rt "utf-8" u s e r
  let w ← getW
  raise (.exc (typeOf w x) "" (some x))

theorem decodeRaise_noOk (rt : Rt) (u : List Nat) (s e : Nat) (r : String) (w : World) :
    ∀ a w', decodeRaise rt u s e r w ≠ .ok a w' := by
  intro a w'
  simp only [decodeRaise, M.bind_app]
  cases pyUnicodeDecodeErrorCreate rt "utf-8" u s e r w <;> simp

theorem bind_of_noOk {α : Type} {x : M α} {f : α → M α} {w : World}
    (h : ∀ a w', x w ≠ .ok a w') : (x >>= f) w = x w := by
  rw [M.bind_app]
  cases hx : x w with
  | ok a w' => exact absurd hx (h a w')
  | err e w' => rfl

theorem mkValueS_ok {rt : Rt} {buf : List Nat} {cs : List Char} (w : World) (hl : CLenOk buf)
    (hd : cStrDecode buf = some (.ok cs)) :
    mkValueS rt (some buf) w = .ok (.str (String.ofList cs)) w := by
  have hn : ¬ (((cStrBytes buf).length : Int) > PyLean.ssizeMax) := Int.not_lt.mpr hl
  simp only [cStrDecode] at hd
  simp only [mkValueS, if_neg hn, excDecodeUtf8, hd]
  rfl

theorem mkValueS_bad {rt : Rt} {buf : List Nat} {s e : Nat} {r : String} (w : World)
    (hl : CLenOk buf) (hd : cStrDecode buf = some (.error (s, e, r))) :
    mkValueS rt (some buf) w = decodeRaise rt (cStrBytes buf) s e r w := by
  have hn : ¬ (((cStrBytes buf).length : Int) > PyLean.ssizeMax) := Int.not_lt.mpr hl
  simp only [cStrDecode] at hd
  simp only [mkValueS, if_neg hn, excDecodeUtf8, hd]
  rfl

theorem mkValueS_val {rt : Rt} {o : Option (List Nat)} {v : Val} (w : World)
    (hl : ∀ b, o = some b → CLenOk b) (hv : CStrVal o v) : mkValueS rt o w = .ok v w := by
  cases o with
  | none =>
    simp only [CStrVal] at hv
    subst hv
    rfl
  | some b =>
    obtain ⟨cs, hd, hv⟩ := hv
    subst hv
    exact mkValueS_ok w (hl b rfl) hd

/-- What `y#` builds: `None` for `NULL`, else a new bytes object (the next heap cell) of the
first `length` bytes, or of the bytes before the NUL for a negative `length`. -/
def yArgW (obj : Option (List Nat)) (n : Int) (w : World) : Val × World :=
  match obj with
  | none => (.none, w)
  | some buf =>
    let bs := if n < 0 then cStrBytes buf else buf.take n.toNat
    (.obj w.heap.size, { w with heap := w.heap.push (.val { cls := B.bytes, body := .bytes bs }) })

theorem mkValueYHash_eq (obj : Option (List Nat)) (n : Int) (w : World)
    (hl : ∀ b, obj = some b → CLenOk b) :
    mkValueYHash obj n w = .ok (yArgW obj n w).1 (yArgW obj n w).2 := by
  cases obj with
  | none => rfl
  | some buf =>
    have hn : ¬ (((cStrBytes buf).length : Int) > PyLean.ssizeMax) := Int.not_lt.mpr (hl buf rfl)
    by_cases h : n < 0
    · simp only [mkValueYHash, yArgW, if_pos h, if_neg hn]
      rfl
    · simp only [mkValueYHash, yArgW, if_neg h]
      rfl

/-! ## `PyUnicodeDecodeError_Create` and `_PyUnicodeTranslateError_Create` -/

/-- What `do_ignore` leaves when the first failure was `er` and the last remaining code ended in
`r`: `er`, in the world that code left, whether it built a value (dropped) or raised a Python
exception (discarded). A model-limit outcome (`fuel`, `gap`) passes on. -/
def keepFirst (er : PyErr) : R Val → R Val
  | .ok _ w' => .err er w'
  | .err (.exc _ _ _) w' => .err er w'
  | .err l w' => .err l w'

/-- **`PyUnicodeDecodeError_Create`, every outcome.** `Objects/exceptions.c:3930-3937`. For every
`rt` and all arguments (C strings within `PY_SSIZE_T_MAX`):
* an `encoding` whose string is not UTF-8 makes the strict decoder raise its `UnicodeDecodeError`
  `er`; `do_ignore` still builds `object`, `start`, `end` and `reason`, so the result is `er` in
  the world after the `y#` bytes object was made and `reason` decoded; a malformed `reason`'s own
  error is discarded (`keepFirst`: the first error wins) and the class is not called;
* with `encoding` built (`None` for `NULL`, its text up to the NUL otherwise), `object` becomes
  `None` or a new bytes object of exactly `length` bytes (NULs kept), or of the bytes before the
  NUL when `length < 0`; then a `reason` that is not UTF-8 raises, and otherwise the class
  `UnicodeDecodeError` is called with exactly `(encoding, object, start, end, reason)`, `start`
  and `end` as ints. -/
def DecodeCreateExact : Prop :=
  ∀ (rt : Rt) (enc obj reason : Option (List Nat)) (n s e : Int) (w : World),
    (∀ b, enc = some b → CLenOk b) → (∀ b, obj = some b → CLenOk b) →
    (∀ b, reason = some b → CLenOk b) →
    (∀ buf s' e' r', enc = some buf → cStrDecode buf = some (.error (s', e', r')) →
      ∃ er w1, decodeRaise rt (cStrBytes buf) s' e' r' w = .err er w1 ∧
        (∀ v4, CStrVal reason v4 →
          pyUnicodeDecodeErrorCreateC rt enc obj n s e reason w = .err er (yArgW obj n w1).2) ∧
        (∀ rb s2 e2 r2, reason = some rb → cStrDecode rb = some (.error (s2, e2, r2)) →
          pyUnicodeDecodeErrorCreateC rt enc obj n s e reason w =
            keepFirst er (decodeRaise rt (cStrBytes rb) s2 e2 r2 (yArgW obj n w1).2))) ∧
    (∀ v0, CStrVal enc v0 →
      (∀ buf s' e' r', reason = some buf → cStrDecode buf = some (.error (s', e', r')) →
        pyUnicodeDecodeErrorCreateC rt enc obj n s e reason w =
          decodeRaise rt (cStrBytes buf) s' e' r' (yArgW obj n w).2) ∧
      (∀ v4, CStrVal reason v4 →
        pyUnicodeDecodeErrorCreateC rt enc obj n s e reason w =
          rt.call (.obj B.UnicodeDecodeError)
            [v0, (yArgW obj n w).1, .int s, .int e, v4] [] (yArgW obj n w).2))

theorem doMkstack_nil_app (w : World) : doMkstack [] w = .ok [] w := rfl

theorem doMkstack_cons_app (x : M Val) (xs : List (M Val)) (w : World) :
    doMkstack (x :: xs) w =
      match x w with
      | .ok v w' =>
        (match doMkstack xs w' with
         | .ok vs w'' => .ok (v :: vs) w''
         | .err e w'' => .err e w'')
      | .err e w' => doIgnore e xs w' := by
  show (match x w with
      | .ok v w' => (doMkstack xs >>= fun vs => pure (v :: vs)) w'
      | .err e w' => doIgnore e xs w') = _
  cases x w with
  | ok v w' =>
    simp only [M.bind_app, M.pure_app]
    cases doMkstack xs w' <;> rfl
  | err e w' => rfl

theorem doIgnore_nil_app (e : PyErr) (w : World) : doIgnore e [] w = .err e w := rfl

theorem doIgnore_cons_app (e : PyErr) (x : M Val) (xs : List (M Val)) (w : World) :
    doIgnore e (x :: xs) w =
      match x w with
      | .ok _ w' => doIgnore e xs w'
      | .err (.exc _ _ _) w' => doIgnore e xs w'
      | .err l w' => .err l w' := rfl

theorem decodeRaise_err (rt : Rt) (u : List Nat) (s e : Nat) (r : String) (w : World) :
    ∃ er w1, decodeRaise rt u s e r w = .err er w1 := by
  cases h : decodeRaise rt u s e r w with
  | ok a w' => exact absurd h (decodeRaise_noOk rt u s e r w a w')
  | err er w1 => exact ⟨er, w1, rfl⟩

theorem keepFirst_err {er e : PyErr} {w : World} : keepFirst er (.err e w) =
    match e with
    | .exc _ _ _ => .err er w
    | l => .err l w := by
  cases e <;> rfl

theorem decodeCreateExact_proven : DecodeCreateExact := by
  intro rt enc obj reason n s e w he ho hr
  refine ⟨?_, ?_⟩
  · intro buf s' e' r' hb hd
    subst hb
    obtain ⟨er, w1, hx⟩ := decodeRaise_err rt (cStrBytes buf) s' e' r' w
    have h0 : mkValueS rt (some buf) w = .err er w1 := by rw [mkValueS_bad w (he buf rfl) hd, hx]
    have h1 := mkValueYHash_eq obj n w1 ho
    refine ⟨er, w1, hx, ?_, ?_⟩
    · intro v4 hv4
      simp only [pyUnicodeDecodeErrorCreateC, M.bind_app, doMkstack_cons_app, doMkstack_nil_app, doIgnore_cons_app, doIgnore_nil_app, h0, h1,
        M.pure_app, mkValueS_val (yArgW obj n w1).2 hr hv4, raise_app]
    · intro rb s2 e2 r2 hrb hd2
      subst hrb
      simp only [pyUnicodeDecodeErrorCreateC, M.bind_app, doMkstack_cons_app, doMkstack_nil_app, doIgnore_cons_app, doIgnore_nil_app, h0, h1,
        M.pure_app, mkValueS_bad (yArgW obj n w1).2 (hr rb rfl) hd2]
      obtain ⟨e3, w3, h3⟩ := decodeRaise_err rt (cStrBytes rb) s2 e2 r2 (yArgW obj n w1).2
      rw [h3]
      cases e3 <;> rfl
  · intro v0 hv0
    have h0 : mkValueS rt enc w = .ok v0 w := mkValueS_val w he hv0
    have h1 := mkValueYHash_eq obj n w ho
    refine ⟨?_, ?_⟩
    · intro buf s' e' r' hb hd
      subst hb
      simp only [pyUnicodeDecodeErrorCreateC, M.bind_app, doMkstack_cons_app, doMkstack_nil_app,
        doIgnore_nil_app, h0, h1, M.pure_app, mkValueS_bad (yArgW obj n w).2 (hr buf rfl) hd]
      obtain ⟨e3, w3, h3⟩ := decodeRaise_err rt (cStrBytes buf) s' e' r' (yArgW obj n w).2
      rw [h3]
    · intro v4 hv4
      simp only [pyUnicodeDecodeErrorCreateC, M.bind_app, doMkstack_cons_app, doMkstack_nil_app, h0, h1, M.pure_app,
        mkValueS_val (yArgW obj n w).2 hr hv4]

/-- A runtime whose call returns its second argument: for the strict decoder's call of
`UnicodeDecodeError`, the bytes object of the input, so the raised error names that cell. -/
def rtEchoArg : Rt := { (default : Rt) with call := fun _ args _ => pure (args.getD 1 .none) }

/-- The class, message, address of the value, and heap size of a raised Python exception. -/
def excOut : R Val → Option (Addr × String × Option Addr × Nat)
  | .err (.exc c m (some (.obj a))) w' => some (c, m, some a, w'.heap.size)
  | .err (.exc c m _) w' => some (c, m, none, w'.heap.size)
  | _ => none

/-- **The codes after the first failure still run, and the first error wins.** Encoding
`b'\xff'` and reason `b'\xfe'` are both malformed, object `b'a'`: in `rtEchoArg` from an empty
heap, the encoding's error is made first (its bytes are cell 0); `do_ignore` then still makes the
`y#` bytes object (cell 1) and decodes the reason, whose own error is made too (cell 2); the result
is the encoding's error (cell 0), not the reason's, and the heap holds all three. A `do_mkstack`
that stopped at the first `NULL` would leave one cell; one where the later error won would name
cell 2. On 3.15.2 the same order is visible with a replaced `strict` handler, which is called for
`b'\xff'` and then for `b'\xfe'`, while the error raised names `b'\xff'`. -/
def DecodeCreateIgnoreWitness : Prop :=
  excOut (pyUnicodeDecodeErrorCreateC rtEchoArg (some [0xff]) (some [0x61]) 1 0 0 (some [0xfe])
    default) = some (B.bytes, "", some 0, 3)

theorem decodeCreateIgnoreWitness_proven : DecodeCreateIgnoreWitness := by
  unfold DecodeCreateIgnoreWitness
  decide +kernel

/-- The bytes of an ASCII string. -/
def asciiBytes (s : String) : List Nat := s.toList.map Char.toNat

theorem cStrVal_ascii (r : String) (hr : r ∈ ["utf-8", "invalid start byte",
    "invalid continuation byte", "unexpected end of data"]) :
    CStrVal (some (asciiBytes r)) (.str r) ∧ CLenOk (asciiBytes r) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with h | h | h | h <;> subst h <;>
    exact ⟨⟨_, rfl, congrArg Val.str (by decide +kernel)⟩, by unfold CLenOk; decide +kernel⟩

/-- **The strict UTF-8 decoder's own call is this function.** When `PyUnicode_FromString` (and
every strict UTF-8 decode) meets a malformed sequence, `make_decode_exception` calls
`PyUnicodeDecodeError_Create("utf-8", s, size, start, end, reason)` with one of three reasons;
there the row's body gives exactly the `pyUnicodeDecodeErrorCreate` the decoders of this model
(`excDecodeUtf8`, `unicodeFromString`) raise. -/
def DecodeCreateStrictCall : Prop :=
  ∀ (rt : Rt) (u : List Nat) (s e : Nat) (r : String) (w : World),
    r ∈ ["invalid start byte", "invalid continuation byte", "unexpected end of data"] →
    pyUnicodeDecodeErrorCreateC rt (some (asciiBytes "utf-8")) (some u) u.length s e
        (some (asciiBytes r)) w =
      pyUnicodeDecodeErrorCreate rt "utf-8" u s e r w

theorem decodeCreateStrictCall_proven : DecodeCreateStrictCall := by
  intro rt u s e r w hr
  obtain ⟨hv0, hl0⟩ := cStrVal_ascii "utf-8" (by simp)
  obtain ⟨hv4, hl4⟩ := cStrVal_ascii r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; exact Or.inr hr)
  have h0 : mkValueS rt (some (asciiBytes "utf-8")) w = .ok (.str "utf-8") w :=
    mkValueS_val w (fun b hb => by cases hb; exact hl0) hv0
  have hn : ¬ ((u.length : Int) < 0) := by omega
  have ht : u.take (u.length : Int).toNat = u := by simp
  simp only [pyUnicodeDecodeErrorCreateC, pyUnicodeDecodeErrorCreate, M.bind_app, doMkstack_cons_app, doMkstack_nil_app, h0,
    M.pure_app, mkValueYHash, if_neg hn, ht, alloc_app,
    mkValueS_val _ (fun b hb => by cases hb; exact hl4) hv4]

/-- **`_PyUnicodeTranslateError_Create`, every outcome.** `Objects/exceptions.c:4036-4043`. A
`NULL` object is the `SystemError` of `Py_BuildValue`, but `do_ignore` still builds `start`, `end`
and `reason` first: with a decodable `reason` the `SystemError` comes in the unchanged world; with
a malformed one, `reason`'s strict `UnicodeDecodeError` is made and discarded, and the
`SystemError` is the result in the world that left (`keepFirst`). Otherwise a `reason` that is not
UTF-8 raises, and else the class `UnicodeTranslateError` is called with
`(object, start, end, reason)`, `object` being the caller's object itself (identity, not a copy).
The callers have no exception pending (`Python/modsupport.c:464-474`). -/
def TranslateCreateExact : Prop :=
  ∀ (rt : Rt) (obj : Option Val) (s e : Int) (reason : Option (List Nat)) (w : World),
    (∀ b, reason = some b → CLenOk b) →
    (obj = none →
      (∀ v3, CStrVal reason v3 → pyUnicodeTranslateErrorCreateC rt obj s e reason w =
        .err (.exc B.SystemError "NULL object passed to Py_BuildValue" none) w) ∧
      (∀ buf s' e' r', reason = some buf → cStrDecode buf = some (.error (s', e', r')) →
        pyUnicodeTranslateErrorCreateC rt obj s e reason w =
          keepFirst (.exc B.SystemError "NULL object passed to Py_BuildValue" none)
            (decodeRaise rt (cStrBytes buf) s' e' r' w))) ∧
    (∀ o, obj = some o →
      (∀ buf s' e' r', reason = some buf → cStrDecode buf = some (.error (s', e', r')) →
        pyUnicodeTranslateErrorCreateC rt obj s e reason w =
          decodeRaise rt (cStrBytes buf) s' e' r' w) ∧
      (∀ v3, CStrVal reason v3 →
        pyUnicodeTranslateErrorCreateC rt obj s e reason w =
          rt.call (.obj B.UnicodeTranslateError) [o, .int s, .int e, v3] [] w))

theorem translateCreateExact_proven : TranslateCreateExact := by
  intro rt obj s e reason w hr
  refine ⟨?_, ?_⟩
  · intro h
    subst h
    refine ⟨?_, ?_⟩
    · intro v3 hv3
      simp only [pyUnicodeTranslateErrorCreateC, doMkstack_cons_app, doMkstack_nil_app, doIgnore_cons_app, doIgnore_nil_app, mkValueO, systemErr, raiseC,
        M.bind_app, M.pure_app, raise_app, mkValueS_val w hr hv3]
    · intro buf s' e' r' hb hd
      subst hb
      simp only [pyUnicodeTranslateErrorCreateC, doMkstack_cons_app, doMkstack_nil_app, doIgnore_cons_app, doIgnore_nil_app, mkValueO, M.bind_app,
        systemErr, raiseC, raise_app, M.pure_app, mkValueS_bad w (hr buf rfl) hd]
      obtain ⟨e3, w3, h3⟩ := decodeRaise_err rt (cStrBytes buf) s' e' r' w
      rw [h3]
      cases e3 <;> rfl
  · intro o ho
    subst ho
    refine ⟨?_, ?_⟩
    · intro buf s' e' r' hb hd
      subst hb
      simp only [pyUnicodeTranslateErrorCreateC, doMkstack_cons_app, doMkstack_nil_app, mkValueO, M.bind_app, M.pure_app,
        mkValueS_bad w (hr buf rfl) hd]
      obtain ⟨e3, w3, h3⟩ := decodeRaise_err rt (cStrBytes buf) s' e' r' w
      rw [h3]
      rfl
    · intro v3 hv3
      simp only [pyUnicodeTranslateErrorCreateC, doMkstack_cons_app, doMkstack_nil_app, mkValueO, M.bind_app, M.pure_app,
        mkValueS_val w hr hv3]

/-- **A `NULL` object still has `reason` decoded.** In `rtEchoArg` from an empty heap, a `NULL`
object with the malformed reason `b'\xfe'`: the result is the `SystemError` of `Py_BuildValue`,
not the reason's `UnicodeDecodeError`, and the heap holds the bytes cell the reason's error was
made with. A `do_mkstack` that stopped at the `NULL` would leave the heap empty; one where the
later error won would raise the bytes-named error. -/
def TranslateCreateIgnoreWitness : Prop :=
  excOut (pyUnicodeTranslateErrorCreateC rtEchoArg none 0 0 (some [0xfe]) default) =
    some (B.SystemError, "NULL object passed to Py_BuildValue", none, 1)

theorem translateCreateIgnoreWitness_proven : TranslateCreateIgnoreWitness := by
  unfold TranslateCreateIgnoreWitness
  decide +kernel

/-! ## Calling `BaseExceptionGroup` -/

/-- The static-type facts the call of `BaseExceptionGroup` reads (see the head of the file). -/
structure BegStatic (w : World) : Prop where
  isType : typeOf w (.obj B.BaseExceptionGroup) = B.type
  typeCallSlot : slotOf w B.type .tp_call = some (.c .type)
  begNew : slotOf w B.BaseExceptionGroup .tp_new = some (.c .exceptionGroup)

/-- What `BaseExceptionGroup(m, x)` does in the runtime `rtOf exec (n + 1)`: `type_call`
(`Objects/typeobject.c:2470-2534`) runs `BaseExceptionGroup_new` (`Objects/exceptions.c:881-1006`:
the checks of `egNewParse`, then a new object of the class it chose, `BaseExceptionGroup` or
`ExceptionGroup`, holding `args`, the message, the items and the saved repr), and then, when that
class is still a subclass of `BaseExceptionGroup`, the `tp_init` of the new object's class with the
same arguments, whose failure is the result. -/
def egClassCallSpec (exec : Rt → Nat → Val → NameDict → M Val) (n : Nat) (m x : Val) : M Val := do
  let (msg, items, s, cls) ← egNewParse (rtOf exec n) B.BaseExceptionGroup [m, x]
  let obj ← alloc cls (.exc { args := [m, x], egMessage := some msg, egExceptions := items,
                              egExcsStr := s })
  let w ← getW
  unless isSubtype w cls B.BaseExceptionGroup do return obj
  match slotOf w cls .tp_init with
  | some g =>
    callTpInit (rtOf exec n) g obj [m, x] []
    pure obj
  | none => pure obj

theorem callTpCall_type (rt : Rt) (t : Addr) (args : List Val) (kw : Kw) :
    callTpCall rt (.c .type) (.obj t) args kw = typeCall rt t args kw := rfl

theorem callTpNew_eg (rt : Rt) (t : Addr) (args : List Val) (kw : Kw) :
    callTpNew rt (.c .exceptionGroup) t args kw = baseExceptionGroupNew rt t args := rfl

theorem typeOf_push_size (w : World) (c : Addr) (b : Payload) :
    typeOf { w with heap := w.heap.push (.val { cls := c, body := b }) } (.obj w.heap.size) = c := by
  simp [typeOf, get_push_size]

/-- `BaseExceptionGroup(m, x)` in every runtime is `egClassCallSpec`. -/
theorem egClassCall_eq (exec : Rt → Nat → Val → NameDict → M Val) (n : Nat) (m x : Val)
    (w : World) (hs : BegStatic w) :
    (rtOf exec (n + 1)).call (.obj B.BaseExceptionGroup) [m, x] [] w =
      egClassCallSpec exec n m x w := by
  show pyCall (rtOf exec n) (.obj B.BaseExceptionGroup) [m, x] [] w = _
  have h1 : (B.BaseExceptionGroup == B.super) = false := by decide
  have h2 : (B.BaseExceptionGroup == B.type) = false := by decide
  simp only [pyCall, M.bind_app, getW_app, hs.isType, hs.typeCallSlot, h1, h2, Bool.false_and,
    Bool.false_eq_true, if_false, callTpCall_type]
  simp only [typeCall, M.bind_app, getW_app, h2, Bool.false_eq_true, if_false, hs.begNew,
    callTpNew_eg, baseExceptionGroupNew, egClassCallSpec]
  cases hp : egNewParse (rtOf exec n) B.BaseExceptionGroup [m, x] w with
  | err e w1 => rfl
  | ok r w1 =>
    obtain ⟨msg, items, s, cls⟩ := r
    simp only [alloc_app, getW_app, typeOf_push_size]
    rfl

/-- **`BaseExceptionGroup.derive`, whole body.** `Objects/exceptions.c:1135-1148`: for every
runtime and every world satisfying `BegStatic`, `self.derive(excs)` is
`BaseExceptionGroup(self->msg, excs)`: `BaseExceptionGroup` itself, never `type(self)`; the
message stored in `self`, not `self.args[0]`; the constructor's checks, the class it chooses, and
the `__init__` of that class, all as `egClassCallSpec` states. -/
def DeriveExact : Prop :=
  ∀ (exec : Rt → Nat → Val → NameDict → M Val) (n : Nat) (self excs : Val) (w : World),
    BegStatic w →
    baseExceptionGroupDerive (rtOf exec (n + 1)) self excs w =
      egClassCallSpec exec n ((excDataOf w self).egMessage.getD .none) excs w

theorem deriveExact_proven : DeriveExact := by
  intro exec n self excs w hs
  simp only [baseExceptionGroupDerive, M.bind_app, getW_app]
  exact egClassCall_eq exec n _ excs w hs

/-- **`_PyExc_CreateExceptionGroup`, every outcome.** `Objects/exceptions.c:1009-1023`. For every
`rt`: a message whose C string is not UTF-8 is the strict decoder's `UnicodeDecodeError` and the
class is not called; otherwise `BaseExceptionGroup` is called with `(msg, excs)`, which in every
runtime and world satisfying `BegStatic` is `egClassCallSpec` with that message. The model of
`_PyExc_PrepReraiseStar` calls it with `""` (`:1688`), where it is `createExceptionGroup`. -/
def CreateExceptionGroupExact : Prop :=
  (∀ (rt : Rt) (msg : List Nat) (excs : Val) (w : World), CLenOk msg →
    (∀ s e r, cStrDecode msg = some (.error (s, e, r)) →
      createExceptionGroupC rt msg excs w = decodeRaise rt (cStrBytes msg) s e r w) ∧
    (∀ v, CStrVal (some msg) v →
      createExceptionGroupC rt msg excs w = rt.call (.obj B.BaseExceptionGroup) [v, excs] [] w)) ∧
  (∀ (exec : Rt → Nat → Val → NameDict → M Val) (n : Nat) (msg : List Nat) (excs v : Val)
      (w : World), CLenOk msg → BegStatic w → CStrVal (some msg) v →
    createExceptionGroupC (rtOf exec (n + 1)) msg excs w = egClassCallSpec exec n v excs w) ∧
  (∀ (rt : Rt) (excs : Val) (w : World),
    createExceptionGroupC rt [] excs w = createExceptionGroup rt "" excs w)

theorem createEgC_ok {rt : Rt} {msg : List Nat} {excs v : Val} (w : World) (hl : CLenOk msg)
    (hv : CStrVal (some msg) v) :
    createExceptionGroupC rt msg excs w = rt.call (.obj B.BaseExceptionGroup) [v, excs] [] w := by
  have hn : ¬ (((cStrBytes msg).length : Int) > PyLean.ssizeMax) := Int.not_lt.mpr hl
  obtain ⟨cs, hd, hv⟩ := hv
  subst hv
  simp only [cStrDecode] at hd
  simp only [createExceptionGroupC, M.bind_app, if_neg hn, excDecodeUtf8, hd]
  rfl

theorem createExceptionGroupExact_proven : CreateExceptionGroupExact := by
  refine ⟨?_, ?_, ?_⟩
  · intro rt msg excs w hl
    have hn : ¬ (((cStrBytes msg).length : Int) > PyLean.ssizeMax) := Int.not_lt.mpr hl
    refine ⟨?_, fun v hv => createEgC_ok w hl hv⟩
    intro s e r hd
    simp only [cStrDecode] at hd
    simp only [createExceptionGroupC, M.bind_app, if_neg hn, excDecodeUtf8, hd]
    cases hx : decodeRaise rt (cStrBytes msg) s e r w with
    | ok a w' => exact absurd hx (decodeRaise_noOk rt _ s e r w a w')
    | err ee w' =>
      have : (pyUnicodeDecodeErrorCreate rt "utf-8" (cStrBytes msg) s e r >>= fun x => do
          let w ← getW
          raise (.exc (typeOf w x) "" (some x))) w = .err ee w' := hx
      simp only [M.bind_app] at this ⊢
      cases hc : pyUnicodeDecodeErrorCreate rt "utf-8" (cStrBytes msg) s e r w with
      | ok a w1 => simp [hc] at this ⊢; exact this
      | err e1 w1 => simp [hc] at this ⊢; exact this
  · intro exec n msg excs v w hl hs hv
    rw [createEgC_ok w hl hv]
    exact egClassCall_eq exec n v excs w hs
  · intro rt excs w
    rfl

/-! ## `BaseExceptionGroup.split` -/

/-- **`BaseExceptionGroup.split`, the body around the recursion.** `Objects/exceptions.c:1439-1463`:
`get_matcher_type`'s refusal is the result before any matcher, `derive` or `__notes__` code runs;
the recursion's exception is the result; otherwise the pair `(match, rest)`, each part `None` when
the recursion left it NULL. With `SplitComputesSpec` (the parts) and `SplitFullMatchIdentity`
(`(self, None)` for a full match, by identity) this pins the whole result. -/
def SplitImplPaths : Prop :=
  ∀ (rt : Rt) (sc : StackCheck) (fuel : Nat) (self mv : Val) (w : World),
    (∀ e w1, getMatcherType mv w = .err e w1 →
      baseExceptionGroupSplit rt sc fuel self mv w = .err e w1) ∧
    (∀ mt w1, getMatcherType mv w = .ok mt w1 →
      (∀ e w2, splitRecursive rt mt mv true sc fuel 0 self w1 = .err e w2 →
        baseExceptionGroupSplit rt sc fuel self mv w = .err e w2) ∧
      (∀ m r w2, splitRecursive rt mt mv true sc fuel 0 self w1 = .ok (m, r) w2 →
        baseExceptionGroupSplit rt sc fuel self mv w = .ok (.tuple [m.getD .none, r.getD .none]) w2))

theorem splitImplPaths_proven : SplitImplPaths := by
  intro rt sc fuel self mv w
  refine ⟨?_, ?_⟩
  · intro e w1 h
    simp [baseExceptionGroupSplit, M.bind_app, h]
  · intro mt w1 h
    refine ⟨?_, ?_⟩
    · intro e w2 h2
      simp [baseExceptionGroupSplit, M.bind_app, h, h2]
    · intro m r w2 h2
      simp [baseExceptionGroupSplit, M.bind_app, h, h2]

/-! ## `_PyExc_InitState` -/

/-- **`errnomap` is what `_PyExc_InitState` builds.** The `ADD_ERRNO` calls in order, through
`PyDict_SetItem` (an existing key keeps its place and takes the later class), give exactly the
table `OSError_new` consults (`errnoLookup`, `ExcOs.lean`): eighteen codes from nineteen calls,
`EWOULDBLOCK` merging into `EAGAIN`'s entry, `ESHUTDOWN` present on Linux. A later `ADD_ERRNO` of a
code already present replaces its class. -/
def InitStateErrnomap : Prop :=
  excInitStateErrnomap = errnoMap ∧ addErrnoCalls.length = 19 ∧ excInitStateErrnomap.length = 18 ∧
  (∀ (d : List (Int × Addr)) (k i : Int) (v : Addr),
    ((errnoDictSet d k v).find? (fun p => p.1 == i)).map (·.2) =
      if k == i then some v else (d.find? (fun p => p.1 == i)).map (·.2))

theorem errnoDictSet_find (d : List (Int × Addr)) (k i : Int) (v : Addr) :
    ((errnoDictSet d k v).find? (fun p => p.1 == i)).map (·.2) =
      if k == i then some v else (d.find? (fun p => p.1 == i)).map (·.2) := by
  induction d with
  | nil => by_cases h : k = i <;> simp [errnoDictSet, h]
  | cons p rest ih =>
    obtain ⟨k', v'⟩ := p
    by_cases h1 : k' = k
    · subst h1
      by_cases h2 : k' = i <;> simp [errnoDictSet, h2]
    · by_cases h2 : k' = i
      · subst h2
        have : ¬ k = k' := fun h => h1 h.symm
        simp [errnoDictSet, h1, this]
      · simp [errnoDictSet, h1, h2, ih]

theorem initStateErrnomap_proven : InitStateErrnomap :=
  ⟨by decide, by decide, by decide, errnoDictSet_find⟩

/-! ## `create_exception_group_class` -/

/-- **`ExceptionGroup` is `type('ExceptionGroup', (BaseExceptionGroup, Exception),
{'__module__': 'builtins'})`.** `Objects/exceptions.c:1767-1783` and `PyErr_NewException`,
`Python/errors.c:1296-1347`: the name splits at its last dot into the class name and
`__module__`, and the bases are the pair in that order. The class the model installs
(`BuiltinTable.lean` row 50 through `rowData`) has that name, those bases, is a heap type and
mutable (not `Py_TPFLAGS_IMMUTABLETYPE`), and its MRO is the C3 merge (`pmerge`,
`Objects/typeobject.c:3400-3468`) of the bases' MROs and the bases. Its dict is exactly
`__module__ = 'builtins'` (the one entry `PyErr_NewException` passes), then what `type()` adds for
that dict: the `__weakref__` getset (`type_new_descriptors`, `Objects/typeobject.c:4709-4787`,
as `BaseException` has no weakref slot) and `__doc__ = None` (`type_dict_set_doc`, `:9202-9234`:
the dict has no `__doc__`, so `tp_doc` is `NULL`); no doc is copied from a base and nothing else is
added. -/
def CreateExceptionGroupClassSpec : Prop :=
  createExceptionGroupClassArgs =
    .ok ("ExceptionGroup", [B.BaseExceptionGroup, B.Exception], [("__module__", .str "builtins")]) ∧
  pmerge 100 [rowMro 100 B.BaseExceptionGroup, rowMro 100 B.Exception,
      [B.BaseExceptionGroup, B.Exception]] = .ok (rowMro 100 B.ExceptionGroup).tail ∧
  (rowMro 100 B.ExceptionGroup).head? = some B.ExceptionGroup ∧
  (builtinTable.find? (·.addr == B.ExceptionGroup)).map (·.name) = some "ExceptionGroup" ∧
  (builtinTable.find? (·.addr == B.ExceptionGroup)).map rowBases =
    some [B.BaseExceptionGroup, B.Exception] ∧
  (builtinTable.find? (·.addr == B.ExceptionGroup)).map (fun r => (rowData r).heap) = some true ∧
  (builtinTable.find? (·.addr == B.ExceptionGroup)).map (fun r => (rowData r).immutable) =
    some false ∧
  (builtinTable.find? (·.addr == B.ExceptionGroup)).map (·.entries) =
    some [("__module__", .docStr "builtins"), ("__weakref__", .g false), ("__doc__", .noneV)]

theorem createExceptionGroupClassSpec_proven : CreateExceptionGroupClassSpec := by
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-! ## `_PyBuiltins_AddExceptions` -/

theorem nameDict_get_set_same (d : NameDict) (n : Name) (v : Val) :
    NameDict.get? (NameDict.set d n v) n = some v := by
  induction d with
  | nil => simp [NameDict.set, NameDict.get?]
  | cons p rest ih =>
    obtain ⟨k, x⟩ := p
    by_cases h : k = n
    · subst h; simp [NameDict.set, NameDict.get?]
    · simp [NameDict.set, NameDict.get?, h, ih]

theorem nameDict_get_set_ne (d : NameDict) (n m : Name) (v : Val) (h : n ≠ m) :
    NameDict.get? (NameDict.set d n v) m = NameDict.get? d m := by
  induction d with
  | nil => simp [NameDict.set, NameDict.get?, h]
  | cons p rest ih =>
    obtain ⟨k, x⟩ := p
    by_cases h1 : k = n
    · subst h1; simp [NameDict.set, NameDict.get?, h]
    · by_cases h2 : k = m
      · subst h2; simp [NameDict.set, NameDict.get?, h1]
      · simp [NameDict.set, NameDict.get?, h1, h2, ih]

theorem nameDict_set_fresh (d : NameDict) (n : Name) (v : Val) (h : NameDict.get? d n = none) :
    NameDict.set d n v = d ++ [(n, v)] := by
  induction d with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨k, x⟩ := p
    by_cases h1 : k = n
    · subst h1; simp [NameDict.get?] at h
    · simp [NameDict.get?, h1] at h
      simp [NameDict.set, h1, ih h]

/-- The stores of a list of `(name, class)` pairs. -/
def setAll (L : List (String × Addr)) (d : NameDict) : NameDict :=
  L.foldl (fun d p => NameDict.set d p.1 (.obj p.2)) d

theorem setAll_other (L : List (String × Addr)) (d : NameDict) (n : Name)
    (h : n ∉ L.map (·.1)) : NameDict.get? (setAll L d) n = NameDict.get? d n := by
  induction L generalizing d with
  | nil => rfl
  | cons p L ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [setAll, List.foldl_cons] at ih ⊢
    rw [ih _ h.2, nameDict_get_set_ne _ _ _ _ (fun e => h.1 e.symm)]

theorem setAll_mem (L : List (String × Addr)) (d : NameDict) (hnd : (L.map (·.1)).Nodup) :
    ∀ p ∈ L, NameDict.get? (setAll L d) p.1 = some (.obj p.2) := by
  induction L generalizing d with
  | nil => intro p hp; simp at hp
  | cons q L ih =>
    intro p hp
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [setAll, List.foldl_cons] at ih ⊢
    rcases List.mem_cons.1 hp with h | h
    · subst h
      rw [show L.foldl (fun d p => NameDict.set d p.1 (.obj p.2)) (NameDict.set d p.1 (.obj p.2)) =
        setAll L (NameDict.set d p.1 (.obj p.2)) from rfl, setAll_other _ _ _ hnd.1,
        nameDict_get_set_same]
    · exact ih _ hnd.2 p h

theorem nameDict_get_append (a b : NameDict) (n : Name) :
    NameDict.get? (a ++ b) n = (NameDict.get? a n).or (NameDict.get? b n) := by
  induction a with
  | nil => simp [NameDict.get?]
  | cons p rest ih =>
    obtain ⟨k, x⟩ := p
    by_cases h : k = n
    · subst h; simp [NameDict.get?]
    · simp [NameDict.get?, h, ih]

theorem nameDict_get_none (d : NameDict) (n : Name) (h : n ∉ d.map (·.1)) :
    NameDict.get? d n = none := by
  induction d with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨k, x⟩ := p
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have hk : k ≠ n := fun e => h.1 e.symm
    simp [NameDict.get?, hk, ih h.2]

theorem setAll_fresh (L : List (String × Addr)) (d : NameDict) (hnd : (L.map (·.1)).Nodup)
    (h : ∀ n ∈ L.map (·.1), NameDict.get? d n = none) :
    setAll L d = d ++ L.map (fun p => (p.1, Val.obj p.2)) := by
  induction L generalizing d with
  | nil => simp [setAll]
  | cons q L ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hq : NameDict.get? d q.1 = none := h q.1 (List.mem_cons_self)
    have hL : ∀ n ∈ L.map (·.1), NameDict.get? (d ++ [(q.1, Val.obj q.2)]) n = none := by
      intro n hn
      have hne : q.1 ≠ n := fun e => hnd.1 (e ▸ hn)
      rw [nameDict_get_append, h n (List.mem_cons_of_mem _ hn)]
      simp [NameDict.get?, hne]
    simp only [setAll, List.foldl_cons] at ih ⊢
    rw [nameDict_set_fresh _ _ _ hq, ih _ hnd.2 hL]
    simp

/-- The names `_PyBuiltins_AddExceptions` binds, in order. -/
def addedNames : List String :=
  staticExceptions.map (·.1) ++ ["ExceptionGroup", "EnvironmentError", "IOError"]

/-- **`_PyBuiltins_AddExceptions` binds every exception name, and only those.**
`Objects/exceptions.c:4591-4626` on a build without `MS_WINDOWS`. For every module dict `d` and
the class `eg` that `create_exception_group_class` made: each `static_exceptions` name is bound to
its class, `ExceptionGroup` to `eg`, `EnvironmentError` and `IOError` to `OSError` itself (an
alias, not a subclass); every other name (`WindowsError` included) keeps its binding; and when
`d` binds none of these names, as the fresh `builtins` dict does, the new keys follow in table order
then `ExceptionGroup`, `EnvironmentError`, `IOError`. The table's 69 names are distinct, and each
names the class at its address in the model (`BuiltinTable.lean`). -/
def AddExceptionsBinds : Prop :=
  (staticExceptions.map (·.1)).Nodup ∧
  staticExceptions.all (fun p => (builtinTable.find? (·.addr == p.2)).map (·.name) == some p.1) ∧
  ∀ (eg : Val) (d : NameDict),
    (∀ p ∈ staticExceptions, NameDict.get? (pyBuiltinsAddExceptions eg d) p.1 = some (.obj p.2)) ∧
    NameDict.get? (pyBuiltinsAddExceptions eg d) "ExceptionGroup" = some eg ∧
    NameDict.get? (pyBuiltinsAddExceptions eg d) "EnvironmentError" = some (.obj B.OSError) ∧
    NameDict.get? (pyBuiltinsAddExceptions eg d) "IOError" = some (.obj B.OSError) ∧
    (∀ n, n ∉ addedNames → NameDict.get? (pyBuiltinsAddExceptions eg d) n = NameDict.get? d n) ∧
    ((∀ n ∈ addedNames, NameDict.get? d n = none) →
      pyBuiltinsAddExceptions eg d = d ++ staticExceptions.map (fun p => (p.1, Val.obj p.2)) ++
        [("ExceptionGroup", eg), ("EnvironmentError", .obj B.OSError), ("IOError", .obj B.OSError)])

theorem addExceptionsBinds_proven : AddExceptionsBinds := by
  have hnd : (staticExceptions.map (·.1)).Nodup := by decide +kernel
  have hEG : "ExceptionGroup" ∉ staticExceptions.map (·.1) := by decide +kernel
  have hEnv : "EnvironmentError" ∉ staticExceptions.map (·.1) := by decide +kernel
  have hIO : "IOError" ∉ staticExceptions.map (·.1) := by decide +kernel
  refine ⟨hnd, by decide +kernel, ?_⟩
  intro eg d
  have hdef : pyBuiltinsAddExceptions eg d = NameDict.set (NameDict.set (NameDict.set
      (setAll staticExceptions d) "ExceptionGroup" eg) "EnvironmentError" (.obj B.OSError))
      "IOError" (.obj B.OSError) := rfl
  have n1 : ("ExceptionGroup" : String) ≠ "EnvironmentError" := by decide
  have n2 : ("ExceptionGroup" : String) ≠ "IOError" := by decide
  have n3 : ("EnvironmentError" : String) ≠ "IOError" := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have hp1 : p.1 ∈ staticExceptions.map (·.1) := List.mem_map_of_mem hp
    have a1 : ("IOError" : String) ≠ p.1 := fun e => hIO (by rw [e]; exact hp1)
    have a2 : ("EnvironmentError" : String) ≠ p.1 := fun e => hEnv (by rw [e]; exact hp1)
    have a3 : ("ExceptionGroup" : String) ≠ p.1 := fun e => hEG (by rw [e]; exact hp1)
    rw [hdef, nameDict_get_set_ne _ _ _ _ a1, nameDict_get_set_ne _ _ _ _ a2,
      nameDict_get_set_ne _ _ _ _ a3]
    exact setAll_mem _ d hnd p hp
  · rw [hdef, nameDict_get_set_ne _ _ _ _ n2.symm, nameDict_get_set_ne _ _ _ _ n1.symm,
      nameDict_get_set_same]
  · rw [hdef, nameDict_get_set_ne _ _ _ _ n3.symm, nameDict_get_set_same]
  · rw [hdef, nameDict_get_set_same]
  · intro n hn
    simp only [addedNames, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      not_or] at hn
    obtain ⟨hs, h1, h2, h3⟩ := hn
    rw [hdef, nameDict_get_set_ne _ _ _ _ (Ne.symm h3), nameDict_get_set_ne _ _ _ _ (Ne.symm h2),
      nameDict_get_set_ne _ _ _ _ (Ne.symm h1)]
    exact setAll_other _ d n hs
  · intro hfresh
    have hs : ∀ n ∈ staticExceptions.map (·.1), NameDict.get? d n = none :=
      fun n hn => hfresh n (List.mem_append_left _ hn)
    rw [hdef, setAll_fresh _ d hnd hs]
    have hkeys : (staticExceptions.map (fun p => (p.1, Val.obj p.2))).map (·.1) =
        staticExceptions.map (·.1) := by simp [List.map_map, Function.comp_def]
    have fM : ∀ n, n ∉ staticExceptions.map (·.1) →
        NameDict.get? (staticExceptions.map (fun p => (p.1, Val.obj p.2))) n = none :=
      fun n hn => nameDict_get_none _ n (by rw [hkeys]; exact hn)
    have hd : ∀ n, n ∈ ["ExceptionGroup", "EnvironmentError", "IOError"] → NameDict.get? d n = none :=
      fun n hn => hfresh n (List.mem_append_right _ hn)
    have g1 : NameDict.get? (d ++ staticExceptions.map (fun p => (p.1, Val.obj p.2)))
        "ExceptionGroup" = none := by
      rw [nameDict_get_append, hd _ (by simp), fM _ hEG]; rfl
    rw [nameDict_set_fresh _ _ _ g1]
    have g2 : NameDict.get? (d ++ staticExceptions.map (fun p => (p.1, Val.obj p.2)) ++
        [("ExceptionGroup", eg)]) "EnvironmentError" = none := by
      rw [nameDict_get_append, nameDict_get_append, hd _ (by simp), fM _ hEnv]
      simp [NameDict.get?, n1]
    rw [nameDict_set_fresh _ _ _ g2]
    have g3 : NameDict.get? (d ++ staticExceptions.map (fun p => (p.1, Val.obj p.2)) ++
        [("ExceptionGroup", eg)] ++ [("EnvironmentError", Val.obj B.OSError)]) "IOError" = none := by
      rw [nameDict_get_append, nameDict_get_append, nameDict_get_append, hd _ (by simp), fM _ hIO]
      simp [NameDict.get?, n2, n3]
    rw [nameDict_set_fresh _ _ _ g3]
    simp

end PyLean.TypeObj
