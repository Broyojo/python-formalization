import PyLean.JsonMod.ApiObj

/-!
What the bodies of `ApiObj.lean` do, on every path and in every world, in the manner of DecObjSpec.lean: `Then (step) R k`
says that an exception of the step is the outcome `R`, and that after a value the rest `k` holds. No step is assumed to
succeed. `x_unique` says that the mirror is the only function that satisfies the statement.
-/

namespace PyLean.JsonMod.ApiObj

open PyLean PyLean.JsonMod PyLean.JsonMod.DecObj

section
variable {σ O β : Type}

/-! ### `dumps` and `dump` -/

/-- `kf` holds for the cached encoder, `ks` for one of its own. The cached one is used when `skipkeys` is false,
`ensure_ascii`, `check_circular` and `allow_nan` are true, `cls`, `indent`, `separators` and `default` are `None`,
`sort_keys` is false and there is no other keyword. The truth of each is asked at most once, in this order, and nothing
more is asked once one has decided. -/
def FastThen (W : IWorld σ O) (a : DumpArgs O) (s : σ) (R : Out σ O β) (kf ks : σ → Prop) : Prop :=
  Then (W.truth a.skipkeys s) R fun b s => (b = true → ks s) ∧ (b = false →
  Then (W.truth a.ensureAscii s) R fun b s => (b = false → ks s) ∧ (b = true →
  Then (W.truth a.checkCircular s) R fun b s => (b = false → ks s) ∧ (b = true →
  Then (W.truth a.allowNan s) R fun b s => (b = false → ks s) ∧ (b = true →
  (W.isNone a.cls = false ∨ W.isNone a.indent = false ∨ W.isNone a.separators = false ∨ W.isNone a.default = false → ks s) ∧
  (W.isNone a.cls = true → W.isNone a.indent = true → W.isNone a.separators = true → W.isNone a.default = true →
  Then (W.truth a.sortKeys s) R fun b s =>
    (b = true ∨ a.kw ≠ [] → ks s) ∧ (b = false → a.kw = [] → kf s))))))

/-- The encoder is `_default_encoder`, or else what `cls` (`JSONEncoder` for `None`) returns when it is called with the eight
options under their own names, as they were given, and the other keywords after them; then its method `meth` is read and
called with `obj` alone, and `k` holds of what that returns. -/
def EncodeThen (W : IWorld σ O) (meth : String) (obj : O) (a : DumpArgs O) (s : σ) (R : Out σ O β) (k : O → σ → Prop) : Prop :=
  FastThen W a s R
    (fun s =>
      Then (W.getattr (W.glob "_default_encoder") meth s) R fun m s => Then (W.call m [obj] [] s) R k)
    (fun s =>
      let ctor (cls : O) : Prop :=
        Then (W.call cls [] ([("skipkeys", a.skipkeys), ("ensure_ascii", a.ensureAscii),
          ("check_circular", a.checkCircular), ("allow_nan", a.allowNan), ("indent", a.indent),
          ("separators", a.separators), ("default", a.default), ("sort_keys", a.sortKeys)] ++ a.kw) s) R fun enc s =>
        Then (W.getattr enc meth s) R fun m s => Then (W.call m [obj] [] s) R k
      (W.isNone a.cls = true → ctor (W.glob "JSONEncoder")) ∧ (W.isNone a.cls = false → ctor a.cls))

abbrev DumpsFn := ∀ (σ O : Type), IWorld σ O → O → DumpArgs O → JM σ O O

/-- `dumps(obj, ...)` is `<encoder>.encode(obj)`, and its result is returned as it is, whatever it is. -/
def DumpsIs (F : DumpsFn) : Prop :=
  ∀ (σ O : Type) (W : IWorld σ O) (obj : O) (a : DumpArgs O) (s : σ),
    EncodeThen W "encode" obj a s (F σ O W obj a s) fun r s' => F σ O W obj a s = (.ok r, s')

/-- The loop: one step of the iterator, then `fp.write` is read and called with that chunk alone, and so on, until the
iterator ends or something raises. Nothing is written after an exception, and no chunk is asked for before the last one is
written. -/
def Writes (W : IWorld σ O) (fp it : O) (R : Out σ O Unit) : Nat → σ → Prop
  | 0, s => R = (.error .fuel, s)
  | n + 1, s =>
    Then (W.next it s) R fun chunk s =>
      (chunk = none → R = (.ok (), s)) ∧
      ∀ c, chunk = some c →
        Then (W.getattr fp "write" s) R fun m s => Then (W.call m [c] [] s) R fun _ s => Writes W fp it R n s

abbrev DumpFn := ∀ (σ O : Type), IWorld σ O → Nat → O → O → DumpArgs O → JM σ O Unit

/-- `dump(obj, fp, ...)`: the iterable is `<encoder>.iterencode(obj)`, and each of its chunks is written to `fp`. -/
def DumpIs (F : DumpFn) : Prop :=
  ∀ (σ O : Type) (W : IWorld σ O) (fuel : Nat) (obj fp : O) (a : DumpArgs O) (s : σ),
    let R := F σ O W fuel obj fp a s
    EncodeThen W "iterencode" obj a s R fun iterable s => Then (W.iter iterable s) R fun it s => Writes W fp it R fuel s

/-! ### `detect_encoding` -/

/-- `f(*args)` is called and its truth asked. -/
def AskCall (W : IWorld σ O) (f : O) (args : List O) (s : σ) (R : Out σ O β) (yes no : σ → Prop) : Prop :=
  Then (W.call f args [] s) R fun r s => Then (W.truth r s) R fun b s => (b = true → yes s) ∧ (b = false → no s)

/-- `o[i]` is read and its truth asked: `nz` when it is true, not zero. -/
def AskItem (W : IWorld σ O) (o : O) (i : Int) (s : σ) (R : Out σ O β) (nz z : σ → Prop) : Prop :=
  Then (W.item o i s) R fun r s => Then (W.truth r s) R fun b s => (b = true → nz s) ∧ (b = false → z s)

/-- The rest of `detect_encoding(b)` for a `b` without a BOM, by the zeros among its first bytes. `ret name` is the
outcome. -/
def ZerosThen (W : IWorld σ O) (b : O) (s : σ) (R : Out σ O O) : Prop :=
  let ret (name : String) (s : σ) : Prop := R = (.ok (W.text (cs name)), s)
  Then (W.len b s) R fun n s =>
    (4 ≤ n →
      AskItem W b 0 s R
        (fun s => AskItem W b 1 s R (ret "utf-8") fun s =>
          AskItem W b 2 s R (ret "utf-16-le") fun s => AskItem W b 3 s R (ret "utf-16-le") (ret "utf-32-le"))
        (fun s => AskItem W b 1 s R (ret "utf-16-be") (ret "utf-32-be"))) ∧
    (n < 4 → Then (W.len b s) R fun n s =>
      (n = 2 → AskItem W b 0 s R (fun s => AskItem W b 1 s R (ret "utf-8") (ret "utf-16-le")) (ret "utf-16-be")) ∧
      (n ≠ 2 → ret "utf-8" s))

abbrev DetectFn := ∀ (σ O : Type), IWorld σ O → O → JM σ O O

/-- `detect_encoding(b)`: `b.startswith` is read once and asked for the BOMs of UTF-32 (either order), then of UTF-16
(either order), then of UTF-8; then the zeros decide. -/
def DetectIs (F : DetectFn) : Prop :=
  ∀ (σ O : Type) (W : IWorld σ O) (b : O) (s : σ),
    let R := F σ O W b s
    let ret (name : String) (s : σ) : Prop := R = (.ok (W.text (cs name)), s)
    Then (W.getattr b "startswith" s) R fun sw s =>
    AskCall W sw [W.tuple [W.bytes [0, 0, 0xfe, 0xff], W.bytes [0xff, 0xfe, 0, 0]]] s R (ret "utf-32") fun s =>
    AskCall W sw [W.tuple [W.bytes [0xfe, 0xff], W.bytes [0xff, 0xfe]]] s R (ret "utf-16") fun s =>
    AskCall W sw [W.bytes [0xef, 0xbb, 0xbf]] s R (ret "utf-8-sig") fun s =>
    ZerosThen W b s R

/-! ### `loads` and `load` -/

/-- One keyword for `cls`: only when the hook is not `None`. -/
def given (W : IWorld σ O) (name : String) (v : O) : List (String × O) := if W.isNone v = true then [] else [(name, v)]

/-- `loads` once the document is a `str`. With `cls` and all six hooks `None` and no other keyword it is
`_default_decoder.decode(s)`. Else `cls` (`JSONDecoder` for `None`) is called with the other keywords and then each hook
that is not `None` under its own name, and the document goes to `decode` of what that returns. The result is returned as
it is. -/
def DecodeThen (W : IWorld σ O) (doc : O) (a : LoadArgs O) (s : σ) (R : Out σ O O) : Prop :=
  let plain := W.isNone a.cls = true ∧ W.isNone a.objectHook = true ∧ W.isNone a.objectPairsHook = true ∧
    W.isNone a.arrayHook = true ∧ W.isNone a.parseFloat = true ∧ W.isNone a.parseInt = true ∧
    W.isNone a.parseConstant = true ∧ a.kw = []
  let decode (dec : O) (s : σ) : Prop :=
    Then (W.getattr dec "decode" s) R fun m s => Then (W.call m [doc] [] s) R fun r s => R = (.ok r, s)
  let ctor (cls : O) : Prop :=
    Then (W.call cls [] (a.kw ++ given W "object_hook" a.objectHook ++ given W "object_pairs_hook" a.objectPairsHook ++
      given W "array_hook" a.arrayHook ++ given W "parse_float" a.parseFloat ++ given W "parse_int" a.parseInt ++
      given W "parse_constant" a.parseConstant) s) R decode
  (plain → decode (W.glob "_default_decoder") s) ∧
  (¬plain → (W.isNone a.cls = true → ctor (W.glob "JSONDecoder")) ∧ (W.isNone a.cls = false → ctor a.cls))

abbrev LoadsFn := ∀ (σ O : Type), IWorld σ O → O → LoadArgs O → JM σ O O

/-- `loads(s, ...)`. A `str` that starts with U+FEFF raises `JSONDecodeError(..., s, 0)`; any other `str` is the document.
What is no `str`, `bytes` or `bytearray` is a `TypeError` that names `s.__class__.__name__`. For `bytes` and `bytearray`
the document is `s.decode(detect_encoding(s), 'surrogatepass')`. -/
def LoadsIs (F : LoadsFn) : Prop :=
  ∀ (σ O : Type) (W : IWorld σ O) (x : O) (a : LoadArgs O) (s : σ),
    let R := F σ O W x a s
    Then (W.isinstance x (W.glob "str") s) R fun isStr s =>
      (isStr = true → Then (W.getattr x "startswith" s) R fun m s =>
        AskCall W m [W.text [0xfeff]] s R
          (fun s => Then (W.call (W.glob "JSONDecodeError")
            [W.text (cs "Unexpected UTF-8 BOM (decode using utf-8-sig)"), x, W.int 0] [] s) R fun e s => R = (.error (.obj e), s))
          (fun s => DecodeThen W x a s R)) ∧
      (isStr = false → Then (W.isinstance x (W.tuple [W.glob "bytes", W.glob "bytearray"]) s) R fun isBytes s =>
        (isBytes = false →
          Then (W.getattr x "__class__" s) R fun c s => Then (W.getattr c "__name__" s) R fun n s =>
          Then (W.format n s) R fun t s =>
            R = (.error (.obj (W.typeError (cs "the JSON object must be str, bytes or bytearray, not " ++ t))), s)) ∧
        (isBytes = true →
          Then (W.getattr x "decode" s) R fun m s => Then (detect W x s) R fun enc s =>
          Then (W.call m [enc, W.text (cs "surrogatepass")] [] s) R fun doc s => DecodeThen W doc a s R))

/-- `load(fp, ...)`: `fp.read` is read and called once, without arguments, before anything else, and the outcome is that of
`loads` with what it returned and each of the seven arguments under its own name, `None` or not, and the other keywords. -/
def LoadIs (F : LoadsFn) : Prop :=
  ∀ (σ O : Type) (W : IWorld σ O) (fp : O) (a : LoadArgs O) (s : σ),
    let R := F σ O W fp a s
    Then (W.getattr fp "read" s) R fun m s => Then (W.call m [] [] s) R fun x s =>
      R = W.call (W.glob "loads") [x] ([("cls", a.cls), ("object_hook", a.objectHook), ("parse_float", a.parseFloat),
        ("parse_int", a.parseInt), ("parse_constant", a.parseConstant), ("object_pairs_hook", a.objectPairsHook),
        ("array_hook", a.arrayHook)] ++ a.kw) s

/-! ### Proofs -/

theorem bind_pure' (m : JM σ O β) : m >>= pure = m := by
  funext s; simp only [bind_run]; rcases m s with ⟨_ | _, _⟩ <;> rfl

/-- The last step: its value is the outcome. -/
theorem then_last {m : JM σ O β} {s : σ} {R : Out σ O β} (hR : R = m s) : Then (m s) R fun r s => R = (.ok r, s) :=
  then_step (f := pure) (by rw [bind_pure']; exact hR) fun _ _ h => h

theorem fast_step {W : IWorld σ O} {a : DumpArgs O} {f : Bool → JM σ O β} {s : σ} {R : Out σ O β} {kf ks : σ → Prop}
    (hR : R = (fastDump W a >>= f) s) (hf : ∀ s', R = f true s' → kf s') (hs : ∀ s', R = f false s' → ks s') :
    FastThen W a s R kf ks := by
  simp only [fastDump, bind_assoc'] at hR
  refine then_step hR fun b s hR => ⟨fun hb => hs _ ?_, fun hb => ?_⟩
  · rw [hR, hb]; rfl
  simp only [hb, Bool.false_eq_true, ite_false, bind_assoc'] at hR
  refine then_step hR fun b s hR => ⟨fun hb => hs _ ?_, fun hb => ?_⟩
  · rw [hR, hb]; rfl
  simp only [hb, Bool.true_eq_false, ite_false, bind_assoc'] at hR
  refine then_step hR fun b s hR => ⟨fun hb => hs _ ?_, fun hb => ?_⟩
  · rw [hR, hb]; rfl
  simp only [hb, Bool.true_eq_false, ite_false, bind_assoc'] at hR
  refine then_step hR fun b s hR => ⟨fun hb => hs _ ?_, fun hb => ⟨fun hn => hs _ ?_, fun h1 h2 h3 h4 => ?_⟩⟩
  · rw [hR, hb]; rfl
  · rw [hR, hb]
    cases h1 : W.isNone a.cls
    · rfl
    cases h2 : W.isNone a.indent
    · rfl
    cases h3 : W.isNone a.separators
    · rfl
    cases h4 : W.isNone a.default
    · rfl
    simp [h1, h2, h3, h4] at hn
  simp only [hb, h1, h2, h3, h4, Bool.true_eq_false, ite_false, bind_assoc'] at hR
  refine then_step hR fun b s hR => ⟨fun hb => hs _ ?_, fun hb hk => hf _ ?_⟩
  · rw [hR]
    cases b with
    | true => rfl
    | false =>
      have : a.kw.isEmpty = false := by simpa using hb
      simp only [Bool.false_eq_true, ite_false, this]; rfl
  · rw [hR, hb, hk]; rfl

theorem fast_det {W : IWorld σ O} {a : DumpArgs O} {s : σ} {R R' : Out σ O β} {kf ks kf' ks' : σ → Prop}
    (h : FastThen W a s R kf ks) (h' : FastThen W a s R' kf' ks') (hf : ∀ s, kf s → kf' s → R = R')
    (hs : ∀ s, ks s → ks' s → R = R') : R = R' := by
  refine then_det h h' fun b s h h' => ?_
  cases b with
  | true => exact hs _ (h.1 rfl) (h'.1 rfl)
  | false =>
  refine then_det (h.2 rfl) (h'.2 rfl) fun b s h h' => ?_
  cases b with
  | false => exact hs _ (h.1 rfl) (h'.1 rfl)
  | true =>
  refine then_det (h.2 rfl) (h'.2 rfl) fun b s h h' => ?_
  cases b with
  | false => exact hs _ (h.1 rfl) (h'.1 rfl)
  | true =>
  refine then_det (h.2 rfl) (h'.2 rfl) fun b s h h' => ?_
  cases b with
  | false => exact hs _ (h.1 rfl) (h'.1 rfl)
  | true =>
  have h := h.2 rfl
  have h' := h'.2 rfl
  by_cases hn : W.isNone a.cls = false ∨ W.isNone a.indent = false ∨ W.isNone a.separators = false ∨ W.isNone a.default = false
  · exact hs _ (h.1 hn) (h'.1 hn)
  · simp only [not_or, Bool.not_eq_false] at hn
    refine then_det (h.2 hn.1 hn.2.1 hn.2.2.1 hn.2.2.2) (h'.2 hn.1 hn.2.1 hn.2.2.1 hn.2.2.2) fun b s h h' => ?_
    by_cases hb : b = true ∨ a.kw ≠ []
    · exact hs _ (h.1 hb) (h'.1 hb)
    · simp only [not_or, Bool.not_eq_true, ne_eq, Decidable.not_not] at hb
      exact hf _ (h.2 hb.1 hb.2) (h'.2 hb.1 hb.2)

theorem encode_step {W : IWorld σ O} {meth : String} {obj : O} {a : DumpArgs O} {f : O → JM σ O β} {s : σ} {R : Out σ O β}
    {k : O → σ → Prop} (hR : R = (encodeVia W meth obj a >>= f) s) (h : ∀ r s', R = f r s' → k r s') :
    EncodeThen W meth obj a s R k := by
  simp only [encodeVia, bind_assoc'] at hR
  refine fast_step hR (fun s hR => ?_) fun s hR => ⟨fun hc => ?_, fun hc => ?_⟩
  · simp only [ite_true, bind_assoc'] at hR
    exact then_step hR fun _ _ hR => then_step hR h
  · simp only [hc, ite_true, Bool.false_eq_true, ite_false, bind_assoc'] at hR
    exact then_step hR fun _ _ hR => then_step hR fun _ _ hR => then_step hR h
  · simp only [hc, Bool.false_eq_true, ite_false, bind_assoc'] at hR
    exact then_step hR fun _ _ hR => then_step hR fun _ _ hR => then_step hR h

theorem encode_det {W : IWorld σ O} {meth : String} {obj : O} {a : DumpArgs O} {s : σ} {R R' : Out σ O β}
    {k k' : O → σ → Prop} (h : EncodeThen W meth obj a s R k) (h' : EncodeThen W meth obj a s R' k')
    (hk : ∀ r s, k r s → k' r s → R = R') : R = R' := by
  refine fast_det h h' (fun s h h' => then_det h h' fun _ _ h h' => then_det h h' hk) fun s h h' => ?_
  cases hc : W.isNone a.cls with
  | true => exact then_det (h.1 hc) (h'.1 hc) fun _ _ h h' => then_det h h' fun _ _ h h' => then_det h h' hk
  | false => exact then_det (h.2 hc) (h'.2 hc) fun _ _ h h' => then_det h h' fun _ _ h h' => then_det h h' hk

theorem dumps_is : DumpsIs @dumps := by
  intro σ O W obj a s
  exact encode_step (f := pure) (by rw [bind_pure']; rfl) fun _ _ h => h

theorem dumps_unique {F : DumpsFn} (h : DumpsIs F) (W : IWorld σ O) (obj : O) (a : DumpArgs O) (s : σ) :
    F σ O W obj a s = dumps W obj a s :=
  encode_det (h σ O W obj a s) (dumps_is σ O W obj a s) fun _ _ a b => a.trans b.symm

theorem writes_step {W : IWorld σ O} {fp it : O} {R : Out σ O Unit} : ∀ (n : Nat) (s : σ), R = writeLoop W fp it n s →
    Writes W fp it R n s
  | 0, _, h => h
  | n + 1, s, h => by
    refine then_step h fun chunk s hR => ⟨fun hc => ?_, fun c hc => ?_⟩
    · subst hc; exact hR
    · subst hc
      exact then_step hR fun _ _ hR => then_step hR fun _ s hR => writes_step n s hR

theorem writes_det {W : IWorld σ O} {fp it : O} {R R' : Out σ O Unit} : ∀ (n : Nat) (s : σ), Writes W fp it R n s →
    Writes W fp it R' n s → R = R'
  | 0, _, h, h' => h.trans h'.symm
  | n + 1, s, h, h' => by
    refine then_det h h' fun chunk s h h' => ?_
    cases chunk with
    | none => exact (h.1 rfl).trans (h'.1 rfl).symm
    | some c => exact then_det (h.2 c rfl) (h'.2 c rfl) fun _ _ h h' => then_det h h' fun _ s h h' => writes_det n s h h'

theorem dump_is : DumpIs @dump := by
  intro σ O W fuel obj fp a s
  exact encode_step rfl fun _ _ hR => then_step hR fun _ s hR => writes_step fuel s hR

theorem dump_unique {F : DumpFn} (h : DumpIs F) (W : IWorld σ O) (fuel : Nat) (obj fp : O) (a : DumpArgs O) (s : σ) :
    F σ O W fuel obj fp a s = dump W fuel obj fp a s :=
  encode_det (h σ O W fuel obj fp a s) (dump_is σ O W fuel obj fp a s) fun _ _ h h' =>
    then_det h h' fun _ s h h' => writes_det fuel s h h'

theorem askCall_step {W : IWorld σ O} {g : O} {args : List O} {f : Bool → JM σ O β} {s : σ} {R : Out σ O β}
    {yes no : σ → Prop} (hR : R = (callTruth W g args >>= f) s) (hy : ∀ s', R = f true s' → yes s')
    (hn : ∀ s', R = f false s' → no s') : AskCall W g args s R yes no := by
  simp only [callTruth, bind_assoc'] at hR
  exact then_step hR fun _ _ hR => then_step hR fun b s hR => ⟨fun h => hy _ (h ▸ hR), fun h => hn _ (h ▸ hR)⟩

theorem askItem_step {W : IWorld σ O} {o : O} {i : Int} {f : Bool → JM σ O β} {s : σ} {R : Out σ O β}
    {yes no : σ → Prop} (hR : R = (itemTruth W o i >>= f) s) (hy : ∀ s', R = f true s' → yes s')
    (hn : ∀ s', R = f false s' → no s') : AskItem W o i s R yes no := by
  simp only [itemTruth, bind_assoc'] at hR
  exact then_step hR fun _ _ hR => then_step hR fun b s hR => ⟨fun h => hy _ (h ▸ hR), fun h => hn _ (h ▸ hR)⟩

theorem askCall_det {W : IWorld σ O} {g : O} {args : List O} {s : σ} {R R' : Out σ O β} {y n y' n' : σ → Prop}
    (h : AskCall W g args s R y n) (h' : AskCall W g args s R' y' n') (hy : ∀ s, y s → y' s → R = R')
    (hn : ∀ s, n s → n' s → R = R') : R = R' :=
  then_det h h' fun _ _ h h' => then_det h h' fun b _ h h' => by
    cases b with
    | true => exact hy _ (h.1 rfl) (h'.1 rfl)
    | false => exact hn _ (h.2 rfl) (h'.2 rfl)

theorem askItem_det {W : IWorld σ O} {o : O} {i : Int} {s : σ} {R R' : Out σ O β} {y n y' n' : σ → Prop}
    (h : AskItem W o i s R y n) (h' : AskItem W o i s R' y' n') (hy : ∀ s, y s → y' s → R = R')
    (hn : ∀ s, n s → n' s → R = R') : R = R' :=
  then_det h h' fun _ _ h h' => then_det h h' fun b _ h h' => by
    cases b with
    | true => exact hy _ (h.1 rfl) (h'.1 rfl)
    | false => exact hn _ (h.2 rfl) (h'.2 rfl)

theorem detect_is : DetectIs @detect := by
  intro σ O W b s
  refine then_step rfl fun sw s hR => askCall_step hR (fun s h => h) fun s hR => ?_
  simp only [Bool.false_eq_true, ite_false] at hR
  refine askCall_step hR (fun s h => h) fun s hR => ?_
  simp only [Bool.false_eq_true, ite_false] at hR
  refine askCall_step hR (fun s h => h) fun s hR => ?_
  simp only [Bool.false_eq_true, ite_false] at hR
  refine then_step hR fun n s hR => ⟨fun hn => ?_, fun hn => ?_⟩
  · have hn : n ≥ 4 := hn
    simp only [hn, ite_true] at hR
    refine askItem_step hR (fun s hR => ?_) fun s hR => ?_
    · simp only [Bool.true_eq_false, ite_false] at hR
      refine askItem_step hR (fun s h => h) fun s hR => ?_
      simp only [ite_true] at hR
      refine askItem_step hR (fun s h => h) fun s hR => ?_
      simp only [Bool.false_eq_true, ite_false] at hR
      exact askItem_step hR (fun s h => h) fun s h => h
    · simp only [ite_true] at hR
      exact askItem_step hR (fun s h => h) fun s h => h
  · have hn : ¬ n ≥ 4 := by omega
    simp only [hn, ite_false] at hR
    refine then_step hR fun n s hR => ⟨fun hn => ?_, fun hn => ?_⟩
    · simp only [hn, ite_true] at hR
      refine askItem_step hR (fun s hR => ?_) fun s h => h
      simp only [Bool.true_eq_false, ite_false] at hR
      exact askItem_step hR (fun s h => h) fun s h => h
    · simp only [hn, ite_false] at hR
      exact hR

theorem detect_unique {F : DetectFn} (h : DetectIs F) (W : IWorld σ O) (b : O) (s : σ) : F σ O W b s = detect W b s := by
  have e : ∀ {x : Out σ O O} {s : σ}, F σ O W b s = x → detect W b s = x → F σ O W b s = detect W b s :=
    fun h h' => h.trans h'.symm
  refine then_det (h σ O W b s) (detect_is σ O W b s) fun _ _ h h' =>
    askCall_det h h' (fun _ a b => a.trans b.symm) fun _ h h' =>
    askCall_det h h' (fun _ a b => a.trans b.symm) fun _ h h' =>
    askCall_det h h' (fun _ a b => a.trans b.symm) fun _ h h' => then_det h h' fun n _ h h' => ?_
  by_cases hn : 4 ≤ n
  · exact askItem_det (h.1 hn) (h'.1 hn)
      (fun _ h h' => askItem_det h h' (fun _ a b => a.trans b.symm) fun _ h h' =>
        askItem_det h h' (fun _ a b => a.trans b.symm) fun _ h h' =>
        askItem_det h h' (fun _ a b => a.trans b.symm) fun _ a b => a.trans b.symm)
      fun _ h h' => askItem_det h h' (fun _ a b => a.trans b.symm) fun _ a b => a.trans b.symm
  · refine then_det (h.2 (by omega)) (h'.2 (by omega)) fun n _ h h' => ?_
    by_cases hn : n = 2
    · exact askItem_det (h.1 hn) (h'.1 hn)
        (fun _ h h' => askItem_det h h' (fun _ a b => a.trans b.symm) fun _ a b => a.trans b.symm)
        fun _ a b => a.trans b.symm
    · exact (h.2 hn).trans (h'.2 hn).symm

theorem loadKws_eq (W : IWorld σ O) (a : LoadArgs O) : loadKws W a =
    a.kw ++ given W "object_hook" a.objectHook ++ given W "object_pairs_hook" a.objectPairsHook ++
      given W "array_hook" a.arrayHook ++ given W "parse_float" a.parseFloat ++ given W "parse_int" a.parseInt ++
      given W "parse_constant" a.parseConstant := by
  have e : ∀ (n : String) (v : O) (kw : List (String × O)),
      (if W.isNone v = false then kw ++ [(n, v)] else kw) = kw ++ given W n v := by
    intro n v kw; cases h : W.isNone v <;> simp [given, h]
  simp only [loadKws, e]

theorem decodeVia_step {W : IWorld σ O} {doc : O} {a : LoadArgs O} {s : σ} {R : Out σ O O}
    (hR : R = decodeVia W doc a s) : DecodeThen W doc a s R := by
  have hf : fastLoad W a = true ↔ (W.isNone a.cls = true ∧ W.isNone a.objectHook = true ∧ W.isNone a.objectPairsHook = true ∧
      W.isNone a.arrayHook = true ∧ W.isNone a.parseFloat = true ∧ W.isNone a.parseInt = true ∧
      W.isNone a.parseConstant = true ∧ a.kw = []) := by
    simp only [fastLoad, Bool.and_eq_true, List.isEmpty_iff]
    constructor
    · rintro ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩; exact ⟨h1, h2, h6, h7, h4, h3, h5, h8⟩
    · rintro ⟨h1, h2, h6, h7, h4, h3, h5, h8⟩; exact ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
  refine ⟨fun hp => ?_, fun hp => ⟨fun hc => ?_, fun hc => ?_⟩⟩
  · simp only [decodeVia, hf.2 hp, ite_true] at hR
    exact then_step hR fun _ _ hR => then_last hR
  · have hp : ¬ fastLoad W a = true := fun h => hp (hf.1 h)
    simp only [decodeVia, hp, hc, ite_true, ite_false, loadKws_eq] at hR
    exact then_step hR fun _ _ hR => then_step hR fun _ _ hR => then_last hR
  · have hp : ¬ fastLoad W a = true := fun h => hp (hf.1 h)
    simp only [decodeVia, hp, hc, Bool.false_eq_true, ite_false, loadKws_eq] at hR
    exact then_step hR fun _ _ hR => then_step hR fun _ _ hR => then_last hR

theorem decodeVia_det {W : IWorld σ O} {doc : O} {a : LoadArgs O} {s : σ} {R R' : Out σ O O} (h : DecodeThen W doc a s R)
    (h' : DecodeThen W doc a s R') : R = R' := by
  by_cases hp : W.isNone a.cls = true ∧ W.isNone a.objectHook = true ∧ W.isNone a.objectPairsHook = true ∧
    W.isNone a.arrayHook = true ∧ W.isNone a.parseFloat = true ∧ W.isNone a.parseInt = true ∧
    W.isNone a.parseConstant = true ∧ a.kw = []
  · exact then_det (h.1 hp) (h'.1 hp) fun _ _ h h' => then_det h h' fun _ _ a b => a.trans b.symm
  · cases hc : W.isNone a.cls with
    | true => exact then_det ((h.2 hp).1 hc) ((h'.2 hp).1 hc) fun _ _ h h' => then_det h h' fun _ _ h h' =>
        then_det h h' fun _ _ a b => a.trans b.symm
    | false => exact then_det ((h.2 hp).2 hc) ((h'.2 hp).2 hc) fun _ _ h h' => then_det h h' fun _ _ h h' =>
        then_det h h' fun _ _ a b => a.trans b.symm

theorem loads_is : LoadsIs @loads := by
  intro σ O W x a s
  refine then_step rfl fun isStr s hR => ⟨fun hb => ?_, fun hb => ?_⟩
  · simp only [hb, ite_true] at hR
    refine then_step hR fun m s hR => askCall_step hR (fun s hR => ?_) fun s hR => ?_
    · simp only [ite_true] at hR
      exact then_step hR fun _ _ h => h
    · simp only [Bool.false_eq_true, ite_false] at hR
      exact decodeVia_step hR
  · simp only [hb, Bool.false_eq_true, ite_false] at hR
    refine then_step hR fun isBytes s hR => ⟨fun hb => ?_, fun hb => ?_⟩
    · simp only [hb, ite_true] at hR
      exact then_step hR fun _ _ hR => then_step hR fun _ _ hR => then_step hR fun _ _ h => h
    · simp only [hb, Bool.true_eq_false, ite_false] at hR
      exact then_step hR fun _ _ hR => then_step hR fun _ _ hR => then_step hR fun _ _ hR => decodeVia_step hR

theorem loads_unique {F : LoadsFn} (h : LoadsIs F) (W : IWorld σ O) (x : O) (a : LoadArgs O) (s : σ) :
    F σ O W x a s = loads W x a s := by
  refine then_det (h σ O W x a s) (loads_is σ O W x a s) fun b _ h h' => ?_
  cases b with
  | true =>
    exact then_det (h.1 rfl) (h'.1 rfl) fun _ _ h h' => askCall_det h h'
      (fun _ h h' => then_det h h' fun _ _ a b => a.trans b.symm) fun _ h h' => decodeVia_det h h'
  | false =>
    refine then_det (h.2 rfl) (h'.2 rfl) fun b _ h h' => ?_
    cases b with
    | false => exact then_det (h.1 rfl) (h'.1 rfl) fun _ _ h h' => then_det h h' fun _ _ h h' =>
        then_det h h' fun _ _ a b => a.trans b.symm
    | true => exact then_det (h.2 rfl) (h'.2 rfl) fun _ _ h h' => then_det h h' fun _ _ h h' =>
        then_det h h' fun _ _ h h' => decodeVia_det h h'

theorem load_is : LoadIs @load := by
  intro σ O W fp a s
  exact then_step rfl fun _ _ hR => then_step hR fun _ _ h => h

theorem load_unique {F : LoadsFn} (h : LoadIs F) (W : IWorld σ O) (fp : O) (a : LoadArgs O) (s : σ) :
    F σ O W fp a s = load W fp a s :=
  then_det (h σ O W fp a s) (load_is σ O W fp a s) fun _ _ h h' => then_det h h' fun _ _ a b => a.trans b.symm

end

end PyLean.JsonMod.ApiObj
