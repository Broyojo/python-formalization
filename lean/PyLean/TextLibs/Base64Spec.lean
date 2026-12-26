import PyLean.TextLibs.Base64Eff

/-!
What the bodies of `Lib/base64.py` do, on every path and in every world.

A statement `XIs f` follows the outcome `R` of `f` from step to step. `Then (step) R fun a s => ...` says that an
exception of the step is `R`, with the state the step left, and that after a value `a` the rest holds in the new state.
No step is assumed to succeed, to be free of effects, or to give the same answer twice. For each there is a theorem
`x_unique`: the mirror of Base64Eff.lean is the only function that satisfies it.

The last step of a codec is the C function of `BinasciiC.lean` on the bytes the held buffers show at that moment; what it
gives, with every message, is in `Base64Laws.lean`.
-/

namespace PyLean.TextLibs.Base64

open PyLean PyLean.TextLibs.Binascii
open PyLean.CoreLibs.Functools.Eff (EM Ref raise tryE lift bind_run pure_run raise_run ite_run tryE_run lift_run Then Stops)

section
variable {σ α β γ : Type}

/-! ### Reading a program as steps -/

theorem then_ok (a : α) (s : σ) (R : Py β × σ) (k : α → σ → Prop) : Then ((.ok a, s) : Py α × σ) R k ↔ k a s := by
  refine ⟨fun h => h.2 a s rfl, fun h => ⟨fun e s' he => ?_, fun b s' hb => ?_⟩⟩
  · simp at he
  · simp only [Prod.mk.injEq, Except.ok.injEq] at hb; obtain ⟨rfl, rfl⟩ := hb; exact h

theorem then_error (e : PyExc) (s : σ) (R : Py β × σ) (k : α → σ → Prop) :
    Then ((.error e, s) : Py α × σ) R k ↔ R = (.error e, s) := by
  refine ⟨fun h => h.1 e s rfl, fun h => ⟨fun e s' he => ?_, fun b s' hb => ?_⟩⟩
  · simp only [Prod.mk.injEq, Except.error.injEq] at he; obtain ⟨rfl, rfl⟩ := he; exact h
  · simp at hb

theorem then_bind (m : EM σ α) (f : α → EM σ γ) (s : σ) (R : Py β × σ) (k : γ → σ → Prop) :
    Then ((m >>= f) s) R k ↔ Then (m s) R fun a s => Then (f a s) R k := by
  rw [bind_run]
  rcases m s with ⟨e | a, s1⟩
  · simp only [then_error]
  · simp only [then_ok]

theorem then_pure (a : α) (s : σ) (R : Py β × σ) (k : α → σ → Prop) : Then ((pure a : EM σ α) s) R k ↔ k a s :=
  then_ok a s R k

theorem then_raise (e : PyExc) (s : σ) (R : Py β × σ) (k : α → σ → Prop) :
    Then ((raise e : EM σ α) s) R k ↔ R = (.error e, s) := then_error e s R k

theorem then_lift (r : Py α) (s : σ) (R : Py β × σ) (k : α → σ → Prop) :
    Then ((lift r : EM σ α) s) R k ↔ Then (r, s) R k := Iff.rfl

theorem then_now (f : σ → Py α) (s : σ) (R : Py β × σ) (k : α → σ → Prop) :
    Then (now f s) R k ↔ Then (f s, s) R k := Iff.rfl

theorem then_ite (c : Prop) [Decidable c] (a b : EM σ α) (s : σ) (R : Py β × σ) (k : α → σ → Prop) :
    Then ((if c then a else b) s) R k ↔ if c then Then (a s) R k else Then (b s) R k := by
  split <;> rfl

/-- The outcome is `R` itself: nothing follows. -/
theorem then_last (r R : Py α × σ) : Then r R (fun a s => R = (.ok a, s)) ↔ R = r := by
  rcases r with ⟨e | a, s⟩
  · exact then_error _ _ _ _
  · exact then_ok _ _ _ _

theorem then_congr {r : Py α × σ} {R : Py β × σ} {k k' : α → σ → Prop} (h : ∀ a s, k a s ↔ k' a s) :
    Then r R k ↔ Then r R k' := by
  have : k = k' := by funext a s; exact propext (h a s)
  rw [this]

/-- The next step is `m` under `except <p>`: a value goes to `k`, an exception that `p` holds of to `h`, and any other is the
outcome `R`. -/
def Tries (r : Py α × σ) (p : PyExc → Bool) (R : Py β × σ) (k : α → σ → Prop) (h : σ → Prop) : Prop :=
  (∀ a s, r = (.ok a, s) → k a s) ∧
  (∀ e s, r = (.error e, s) → (p e = true → h s) ∧ (p e = false → R = (.error e, s)))

theorem then_try (m : EM σ α) (p : PyExc → Bool) (h : EM σ α) (s : σ) (R : Py β × σ) (k : α → σ → Prop) :
    Then (tryE m p h s) R k ↔ Tries (m s) p R k fun s => Then (h s) R k := by
  rw [tryE_run, Tries]
  rcases m s with ⟨e | a, s1⟩
  · dsimp only
    cases hp : p e
    · simp only [Bool.false_eq_true, ite_false, then_error]
      constructor
      · intro hR
        refine ⟨fun a s h => by simp at h, fun e' s' he => ?_⟩
        simp only [Prod.mk.injEq, Except.error.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact ⟨fun h => by simp [hp] at h, fun _ => hR⟩
      · intro hR; exact (hR.2 e s1 rfl).2 hp
    · simp only [ite_true]
      constructor
      · intro hR
        refine ⟨fun a s h => by simp at h, fun e' s' he => ?_⟩
        simp only [Prod.mk.injEq, Except.error.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact ⟨fun _ => hR, fun h => by simp [hp] at h⟩
      · intro hR; exact (hR.2 e s1 rfl).1 hp
  · dsimp only
    rw [then_ok]
    constructor
    · intro hR
      refine ⟨fun a' s' h => ?_, fun e s h => by simp at h⟩
      simp only [Prod.mk.injEq, Except.ok.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact hR
    · intro hR; exact hR.1 a s1 rfl

/-! ### The conversions of the clinic wrappers -/

/-- An option: left out, or converted by `X`. -/
def OptThen (X : Val → σ → Py β × σ → (α → σ → Prop) → Prop) (o : Option Val) (s : σ) (R : Py β × σ)
    (k : Option α → σ → Prop) : Prop :=
  match o with
  | none => k none s
  | some v => X v s R fun a s => k (some a) s

/-- `bool(v)`, and a buffer request. -/
def TruthThen (W : BWorld σ) (v : Val) (s : σ) (R : Py β × σ) (k : Bool → σ → Prop) : Prop := Then (W.truth v s) R k
def BufThen (W : BWorld σ) (v : Val) (s : σ) (R : Py β × σ) (k : Hdl → σ → Prop) : Prop := Then (W.buffer v s) R k

/-- A `size_t`: `__index__`, then the two refusals by value. -/
def SizeThen (W : BWorld σ) (v : Val) (s : σ) (R : Py β × σ) (k : Nat → σ → Prop) : Prop :=
  Then (W.index v s) R fun n s =>
    if n < 0 then R = (.error (.valueError "Cannot convert negative int"), s)
    else if n ≥ 2 ^ 64 then R = (.error (.overflowError "Python int too large for C size_t"), s)
    else k n.toNat s

/-- A `Py_ssize_t`. -/
def SsizeThen (W : BWorld σ) (v : Val) (s : σ) (R : Py β × σ) (k : Int → σ → Prop) : Prop :=
  Then (W.index v s) R fun n s =>
    if n < -(2 ^ 63) ∨ n > 2 ^ 63 - 1 then R = (.error (.overflowError "Python int too large to convert to C ssize_t"), s)
    else k n s

/-- The data of a decoder: an ASCII `str` or a buffer. A `str` that is not ASCII is a `ValueError`; every exception of the
buffer request becomes the `TypeError`. -/
def AsciiThen (W : BWorld σ) (v : Val) (s : σ) (R : Py β × σ) (k : Hdl → σ → Prop) : Prop :=
  match W.strData v with
  | some l =>
    if l.all (· < 128) then k (.fixed l) s
    else R = (.error (.valueError "string argument should contain only ASCII characters"), s)
  | none => Tries (W.buffer v s) (fun _ => true) R k fun s =>
      R = (.error (.typeError s!"argument should be bytes, buffer or ASCII string, not '{W.tpName 100 v}'"), s)

/-- The alphabet of a decoder: `bytes` or left out. The refusal names the type, but `None` as `None`. -/
def AlphaThen (W : BWorld σ) (fname : String) (o : Option Val) (s : σ) (R : Py β × σ) (k : AlphaArg → σ → Prop) : Prop :=
  match o with
  | none => k .absent s
  | some v =>
    match W.bytesData v with
    | some b => k (.bytes b) s
    | none => R = (.error (.typeError s!"{fname}() argument 'alphabet' must be bytes, not {if v = .none then "None" else W.tpName 50 v}"), s)

theorem truth_iff (W : BWorld σ) (v : Val) (s : σ) (R : Py β × σ) (k : Bool → σ → Prop) :
    Then (W.truth v s) R k ↔ TruthThen W v s R k := Iff.rfl
theorem buf_iff (W : BWorld σ) (v : Val) (s : σ) (R : Py β × σ) (k : Hdl → σ → Prop) :
    Then (W.buffer v s) R k ↔ BufThen W v s R k := Iff.rfl

theorem opt_iff {f : Val → EM σ α} {X : Val → σ → Py β × σ → (α → σ → Prop) → Prop}
    (h : ∀ v s R k, Then (f v s) R k ↔ X v s R k) (o : Option Val) (s : σ) (R : Py β × σ) (k : Option α → σ → Prop) :
    Then (optE f o s) R k ↔ OptThen X o s R k := by
  cases o with
  | none => exact then_pure _ _ _ _
  | some v => simp only [optE, OptThen, then_bind, then_pure, ← h]

theorem size_iff (W : BWorld σ) (v : Val) (s : σ) (R : Py β × σ) (k : Nat → σ → Prop) :
    Then (sizeE W v s) R k ↔ SizeThen W v s R k := by
  simp only [sizeE, SizeThen, then_bind, then_lift]
  refine then_congr fun n s => ?_
  simp only [sizeT]
  split
  · exact then_error _ _ _ _
  · split
    · exact then_error _ _ _ _
    · exact then_ok _ _ _ _

theorem ssize_iff (W : BWorld σ) (v : Val) (s : σ) (R : Py β × σ) (k : Int → σ → Prop) :
    Then (ssizeE W v s) R k ↔ SsizeThen W v s R k := by
  simp only [ssizeE, SsizeThen, then_bind, then_ite, then_raise, then_pure]

theorem ascii_iff (W : BWorld σ) (v : Val) (s : σ) (R : Py β × σ) (k : Hdl → σ → Prop) :
    Then (asciiBuf W v s) R k ↔ AsciiThen W v s R k := by
  unfold asciiBuf AsciiThen
  cases W.strData v with
  | none => simp only [then_try, then_raise]
  | some l => simp only [then_ite, then_raise, then_pure, nonAscii]

theorem alpha_iff (W : BWorld σ) (fname : String) (o : Option Val) (s : σ) (R : Py β × σ) (k : AlphaArg → σ → Prop) :
    Then (alphaE W fname o s) R k ↔ AlphaThen W fname o s R k := by
  unfold alphaE AlphaThen
  cases o with
  | none => exact then_pure _ _ _ _
  | some v =>
    dsimp only
    cases W.bytesData v with
    | none => exact then_raise _ _ _ _
    | some b => exact then_pure _ _ _ _

/-! ### The calls into `binascii` -/

/-- `binascii.b2a_base64(data, padded=, wrapcol=, newline=, alphabet=)`: the conversions in this order, then the C function on
the bytes the buffers show now. -/
def B2a64Then (W : BWorld σ) (data : Val) (padded wrapcol newline alphabet : Option Val) (s : σ) (R : Py β × σ)
    (k : List Nat → σ → Prop) : Prop :=
  BufThen W data s R fun d s => OptThen (TruthThen W) padded s R fun p s => OptThen (SizeThen W) wrapcol s R fun w s =>
  OptThen (TruthThen W) newline s R fun n s => OptThen (BufThen W) alphabet s R fun a s =>
    Then (b2aB64 (.bytes (W.rd d s)) (p.getD true) (w.getD 0 : Nat) (n.getD true) (a.map fun a => .bytes (W.rd a s)), s) R k

/-- `binascii.a2b_base64(data, strict_mode=, padded=, alphabet=, ignorechars=, canonical=)`. -/
def A2b64Then (W : BWorld σ) (data : Val) (strict padded alphabet ignorechars canonical : Option Val) (s : σ) (R : Py β × σ)
    (k : List Nat → σ → Prop) : Prop :=
  AsciiThen W data s R fun d s => OptThen (TruthThen W) strict s R fun m s => OptThen (TruthThen W) padded s R fun p s =>
  AlphaThen W "a2b_base64" alphabet s R fun a s => OptThen (BufThen W) ignorechars s R fun g s =>
  OptThen (TruthThen W) canonical s R fun c s =>
    Then (a2bB64 (.bytes (W.rd d s)) m (p.getD true) a (g.map fun g => .bytes (W.rd g s)) (c.getD false), s) R k

/-- `binascii.b2a_base32(data, padded=, wrapcol=, alphabet=)`. -/
def B2a32Then (W : BWorld σ) (data : Val) (padded wrapcol alphabet : Option Val) (s : σ) (R : Py β × σ)
    (k : List Nat → σ → Prop) : Prop :=
  BufThen W data s R fun d s => OptThen (TruthThen W) padded s R fun p s => OptThen (SizeThen W) wrapcol s R fun w s =>
  OptThen (BufThen W) alphabet s R fun a s =>
    Then (b2aB32 (.bytes (W.rd d s)) (p.getD true) (w.getD 0 : Nat) (a.map fun a => .bytes (W.rd a s)), s) R k

/-- `binascii.a2b_base32(data, padded=, alphabet=, ignorechars=, canonical=)`. -/
def A2b32Then (W : BWorld σ) (data : Val) (padded alphabet ignorechars canonical : Option Val) (s : σ) (R : Py β × σ)
    (k : List Nat → σ → Prop) : Prop :=
  AsciiThen W data s R fun d s => OptThen (TruthThen W) padded s R fun p s =>
  AlphaThen W "a2b_base32" alphabet s R fun a s => OptThen (BufThen W) ignorechars s R fun g s =>
  OptThen (TruthThen W) canonical s R fun c s =>
    Then (a2bB32 (.bytes (W.rd d s)) (p.getD true) a (.bytes ((g.map fun g => W.rd g s).getD [])) (c.getD false), s) R k

/-- `binascii.b2a_ascii85(data, foldspaces=, wrapcol=, pad=, adobe=)`. -/
def B2aA85Then (W : BWorld σ) (data : Val) (foldspaces wrapcol pad adobe : Option Val) (s : σ) (R : Py β × σ)
    (k : List Nat → σ → Prop) : Prop :=
  BufThen W data s R fun d s => OptThen (TruthThen W) foldspaces s R fun f s => OptThen (SizeThen W) wrapcol s R fun w s =>
  OptThen (TruthThen W) pad s R fun p s => OptThen (TruthThen W) adobe s R fun a s =>
    Then (b2aA85 (.bytes (W.rd d s)) (f.getD false) (w.getD 0 : Nat) (p.getD false) (a.getD false), s) R k

/-- `binascii.a2b_ascii85(data, foldspaces=, adobe=, ignorechars=, canonical=)`. -/
def A2bA85Then (W : BWorld σ) (data : Val) (foldspaces adobe ignorechars canonical : Option Val) (s : σ) (R : Py β × σ)
    (k : List Nat → σ → Prop) : Prop :=
  AsciiThen W data s R fun d s => OptThen (TruthThen W) foldspaces s R fun f s => OptThen (TruthThen W) adobe s R fun a s =>
  OptThen (BufThen W) ignorechars s R fun g s => OptThen (TruthThen W) canonical s R fun c s =>
    Then (a2bA85 (.bytes (W.rd d s)) (f.getD false) (a.getD false) (.bytes ((g.map fun g => W.rd g s).getD []))
      (c.getD false), s) R k

/-- `binascii.b2a_base85(data, pad=, wrapcol=, alphabet=)`. -/
def B2a85Then (W : BWorld σ) (data : Val) (pad wrapcol alphabet : Option Val) (s : σ) (R : Py β × σ)
    (k : List Nat → σ → Prop) : Prop :=
  BufThen W data s R fun d s => OptThen (TruthThen W) pad s R fun p s => OptThen (SizeThen W) wrapcol s R fun w s =>
  OptThen (BufThen W) alphabet s R fun a s =>
    Then (b2aB85 (.bytes (W.rd d s)) (p.getD false) (w.getD 0 : Nat) (a.map fun a => .bytes (W.rd a s)), s) R k

/-- `binascii.a2b_base85(data, alphabet=, ignorechars=, canonical=)`. -/
def A2b85Then (W : BWorld σ) (data : Val) (alphabet ignorechars canonical : Option Val) (s : σ) (R : Py β × σ)
    (k : List Nat → σ → Prop) : Prop :=
  AsciiThen W data s R fun d s => AlphaThen W "a2b_base85" alphabet s R fun a s =>
  OptThen (BufThen W) ignorechars s R fun g s => OptThen (TruthThen W) canonical s R fun c s =>
    Then (a2bB85 (.bytes (W.rd d s)) a (.bytes ((g.map fun g => W.rd g s).getD [])) (c.getD false), s) R k

/-- `binascii.hexlify(data)`, or `binascii.hexlify(data, bytes_per_sep=k, sep=b'\n')`. -/
def HexThen (W : BWorld σ) (data : Val) (sepBy : Option Val) (s : σ) (R : Py β × σ) (k : List Nat → σ → Prop) : Prop :=
  BufThen W data s R fun d s => OptThen (SsizeThen W) sepBy s R fun n s =>
    Then (match n with
      | none => strhexBytes (W.rd d s) .absent 1
      | some n => strhexBytes (W.rd d s) (.bytes [10]) n, s) R k

/-- `binascii.unhexlify(data, ignorechars=)`. -/
def UnhexThen (W : BWorld σ) (data ignorechars : Val) (s : σ) (R : Py β × σ) (k : List Nat → σ → Prop) : Prop :=
  AsciiThen W data s R fun d s => BufThen W ignorechars s R fun g s =>
    Then (a2bHexI (.bytes (W.rd d s)) (.bytes (W.rd g s)), s) R k

theorem b2a64_iff (W : BWorld σ) (d : Val) (p w n a : Option Val) (s : σ) (R : Py β × σ) (k : List Nat → σ → Prop) :
    Then (b2aBase64E W d p w n a s) R k ↔ B2a64Then W d p w n a s R k := by
  simp only [b2aBase64E, B2a64Then, then_bind, then_now, buf_iff, opt_iff (truth_iff W), opt_iff (size_iff W),
    opt_iff (buf_iff W)]

theorem a2b64_iff (W : BWorld σ) (d : Val) (m p a g c : Option Val) (s : σ) (R : Py β × σ) (k : List Nat → σ → Prop) :
    Then (a2bBase64E W d m p a g c s) R k ↔ A2b64Then W d m p a g c s R k := by
  simp only [a2bBase64E, A2b64Then, then_bind, then_now, ascii_iff, alpha_iff, opt_iff (truth_iff W), opt_iff (buf_iff W)]

theorem b2a32_iff (W : BWorld σ) (d : Val) (p w a : Option Val) (s : σ) (R : Py β × σ) (k : List Nat → σ → Prop) :
    Then (b2aBase32E W d p w a s) R k ↔ B2a32Then W d p w a s R k := by
  simp only [b2aBase32E, B2a32Then, then_bind, then_now, buf_iff, opt_iff (truth_iff W), opt_iff (size_iff W),
    opt_iff (buf_iff W)]

theorem a2b32_iff (W : BWorld σ) (d : Val) (p a g c : Option Val) (s : σ) (R : Py β × σ) (k : List Nat → σ → Prop) :
    Then (a2bBase32E W d p a g c s) R k ↔ A2b32Then W d p a g c s R k := by
  simp only [a2bBase32E, A2b32Then, then_bind, then_now, ascii_iff, alpha_iff, opt_iff (truth_iff W), opt_iff (buf_iff W)]

theorem b2aA85_iff (W : BWorld σ) (d : Val) (f w p a : Option Val) (s : σ) (R : Py β × σ) (k : List Nat → σ → Prop) :
    Then (b2aAscii85E W d f w p a s) R k ↔ B2aA85Then W d f w p a s R k := by
  simp only [b2aAscii85E, B2aA85Then, then_bind, then_now, buf_iff, opt_iff (truth_iff W), opt_iff (size_iff W)]

theorem a2bA85_iff (W : BWorld σ) (d : Val) (f a g c : Option Val) (s : σ) (R : Py β × σ) (k : List Nat → σ → Prop) :
    Then (a2bAscii85E W d f a g c s) R k ↔ A2bA85Then W d f a g c s R k := by
  simp only [a2bAscii85E, A2bA85Then, then_bind, then_now, ascii_iff, opt_iff (truth_iff W), opt_iff (buf_iff W)]

theorem b2a85_iff (W : BWorld σ) (d : Val) (p w a : Option Val) (s : σ) (R : Py β × σ) (k : List Nat → σ → Prop) :
    Then (b2aBase85E W d p w a s) R k ↔ B2a85Then W d p w a s R k := by
  simp only [b2aBase85E, B2a85Then, then_bind, then_now, buf_iff, opt_iff (truth_iff W), opt_iff (size_iff W),
    opt_iff (buf_iff W)]

theorem a2b85_iff (W : BWorld σ) (d : Val) (a g c : Option Val) (s : σ) (R : Py β × σ) (k : List Nat → σ → Prop) :
    Then (a2bBase85E W d a g c s) R k ↔ A2b85Then W d a g c s R k := by
  simp only [a2bBase85E, A2b85Then, then_bind, then_now, ascii_iff, alpha_iff, opt_iff (truth_iff W), opt_iff (buf_iff W)]

theorem hex_iff (W : BWorld σ) (d : Val) (b : Option Val) (s : σ) (R : Py β × σ) (k : List Nat → σ → Prop) :
    Then (hexlifyE W d b s) R k ↔ HexThen W d b s R k := by
  simp only [hexlifyE, HexThen, then_bind, then_now, buf_iff, opt_iff (ssize_iff W)]
  rfl

theorem unhex_iff (W : BWorld σ) (d g : Val) (s : σ) (R : Py β × σ) (k : List Nat → σ → Prop) :
    Then (unhexlifyE W d g s) R k ↔ UnhexThen W d g s R k := by
  simp only [unhexlifyE, UnhexThen, then_bind, then_now, ascii_iff, buf_iff]

/-! ### `_bytes_from_decode_data` -/

/-- `_bytes_from_decode_data(v)` as a step. A `str` is encoded with ASCII, and only a `UnicodeEncodeError` becomes the
`ValueError`. A `bytes` or `bytearray` is given back itself, not a copy. Any other object is copied through a
`memoryview`, and only a `TypeError` of that is replaced, by one that names the class of `v`. -/
def FromDecodeThen (W : BWorld σ) (v : Val) (s : σ) (R : Py β × σ) (k : Val → σ → Prop) : Prop :=
  Then (W.isStr v s) R fun b s =>
    if b then Tries (W.encodeAscii v s) W.isEncodeErr R k fun s =>
      R = (.error (.valueError "string argument should contain only ASCII characters"), s)
    else Then (W.isBin v s) R fun b s =>
      if b then k v s
      else Tries (W.tobytes v s) W.isTypeErr R (fun l s => k (.bytes l) s) fun s =>
        Then (W.className v s) R fun n s => R = (.error (.typeError
          s!"argument should be a bytes-like object or ASCII string, not {txt (UnicodeObj.unicodeRepr n)}"), s)

theorem fromDecode_iff (W : BWorld σ) (v : Val) (s : σ) (R : Py β × σ) (k : Val → σ → Prop) :
    Then (bytesFromDecode W v s) R k ↔ FromDecodeThen W v s R k := by
  simp only [bytesFromDecode, FromDecodeThen, then_bind, then_ite, then_pure, then_try, then_raise, nonAscii, Tries]
  refine then_congr fun b s => ?_
  cases b
  · simp only [Bool.false_eq_true, ite_false]
    refine then_congr fun b s => ?_
    cases b
    · simp only [Bool.false_eq_true, ite_false]
      rw [bind_run]
      rcases W.tobytes v s with ⟨e | l, s1⟩
      · simp
      · simp [pure_run]
    · rfl
  · rfl

/-- The outcome `R` is the value `r` in the state `s`: the body ends here. -/
def Ends (R : Py α × σ) (r : α) (s : σ) : Prop := R = (.ok r, s)

theorem ends_iff (r R : Py α × σ) : Then r R (Ends R) ↔ R = r := then_last r R

/-- `f` is `_bytes_from_decode_data`. -/
def BytesFromDecodeIs (f : {σ : Type} → BWorld σ → Val → EM σ Val) : Prop :=
  ∀ (σ : Type) (W : BWorld σ) (v : Val) (s : σ), FromDecodeThen W v s (f W v s) (Ends (f W v s))

theorem bytesFromDecode_unique {f : {σ : Type} → BWorld σ → Val → EM σ Val} (h : BytesFromDecodeIs f) (W : BWorld σ)
    (v : Val) (s : σ) : f W v s = bytesFromDecode W v s :=
  (ends_iff _ _).1 ((fromDecode_iff W v s _ _).2 (h σ W v s))

def BytesFromDecodeBody : Prop := BytesFromDecodeIs bytesFromDecode

theorem bytesFromDecodeBody_proven : BytesFromDecodeBody := fun _ W v s =>
  (fromDecode_iff W v s _ _).1 ((ends_iff _ _).2 rfl)

/-! ### The functions that are one call into `binascii` -/

/-- A function of the data and `n` options, each of them given or left out. -/
abbrev Fn1 := {σ : Type} → BWorld σ → Val → EM σ (List Nat)
abbrev Fn2 := {σ : Type} → BWorld σ → Val → Option Val → EM σ (List Nat)
abbrev Fn3 := {σ : Type} → BWorld σ → Val → Option Val → Option Val → EM σ (List Nat)
abbrev Fn4 := {σ : Type} → BWorld σ → Val → Option Val → Option Val → Option Val → EM σ (List Nat)
abbrev Fn5 := {σ : Type} → BWorld σ → Val → Option Val → Option Val → Option Val → Option Val → EM σ (List Nat)
abbrev Fn6 := {σ : Type} → BWorld σ → Val → Option Val → Option Val → Option Val → Option Val → Option Val → EM σ (List Nat)

/-- `f` is `b32encode`: `padded` (default `True`) and `wrapcol` (default 0) go where they belong, with the standard
alphabet; a `newline` does not exist. -/
def B32encodeIs (f : Fn3) : Prop :=
  ∀ (σ : Type) (W : BWorld σ) (v : Val) (padded wrapcol : Option Val) (s : σ),
    B2a32Then W v (some (padded.getD (.bool true))) (some (wrapcol.getD (.int 0))) none s (f W v padded wrapcol s)
      (Ends (f W v padded wrapcol s))

/-- `f` is `b32hexencode`: the same with `BASE32HEX_ALPHABET`. -/
def B32hexencodeIs (f : Fn3) : Prop :=
  ∀ (σ : Type) (W : BWorld σ) (v : Val) (padded wrapcol : Option Val) (s : σ),
    B2a32Then W v (some (padded.getD (.bool true))) (some (wrapcol.getD (.int 0))) (some (.bytes b32hexAlpha)) s
      (f W v padded wrapcol s) (Ends (f W v padded wrapcol s))

/-- `f` is `urlsafe_b64encode`: `padded` (default `True`), no newline at the end, no wrapping, the URL-safe alphabet. -/
def UrlsafeB64encodeIs (f : Fn2) : Prop :=
  ∀ (σ : Type) (W : BWorld σ) (v : Val) (padded : Option Val) (s : σ),
    B2a64Then W v (some (padded.getD (.bool true))) none (some (.bool false)) (some (.bytes urlAlpha)) s (f W v padded s)
      (Ends (f W v padded s))

/-- `f` is `standard_b64encode`, which is `b64encode(s)` with every default: no `altchars`, `padded=True`, `wrapcol=0`, and
no newline at the end. -/
def StandardB64encodeIs (f : Fn1) : Prop :=
  ∀ (σ : Type) (W : BWorld σ) (v : Val) (s : σ),
    B2a64Then W v (some (.bool true)) (some (.int 0)) (some (.bool false)) none s (f W v s) (Ends (f W v s))

/-- `f` is `standard_b64decode`, which is `b64decode(s)` with every default: the conversion of `s`, then `a2b_base64` with
`strict_mode=False`, `padded=True`, the standard alphabet, `ignorechars=b''` and `canonical=False`. -/
def StandardB64decodeIs (f : Fn1) : Prop :=
  ∀ (σ : Type) (W : BWorld σ) (v : Val) (s0 : σ), FromDecodeThen W v s0 (f W v s0) fun x s =>
    A2b64Then W x (some (.bool false)) (some (.bool true)) none (some (.bytes [])) (some (.bool false)) s (f W v s0)
      (Ends (f W v s0))

/-- `f` is `a85encode`: each option is given on under its own name, and is off, or 0, when it is left out. -/
def A85encodeIs (f : Fn5) : Prop :=
  ∀ (σ : Type) (W : BWorld σ) (v : Val) (foldspaces wrapcol pad adobe : Option Val) (s : σ),
    B2aA85Then W v (some (foldspaces.getD (.bool false))) (some (wrapcol.getD (.int 0))) (some (pad.getD (.bool false)))
      (some (adobe.getD (.bool false))) s (f W v foldspaces wrapcol pad adobe s) (Ends (f W v foldspaces wrapcol pad adobe s))

/-- `f` is `a85decode`: `ignorechars` left out is `b' \t\n\r\v'`. The data goes to `a2b_ascii85` as it is, without
`_bytes_from_decode_data`. -/
def A85decodeIs (f : Fn5) : Prop :=
  ∀ (σ : Type) (W : BWorld σ) (v : Val) (foldspaces adobe ignorechars canonical : Option Val) (s : σ),
    A2bA85Then W v (some (foldspaces.getD (.bool false))) (some (adobe.getD (.bool false)))
      (some (ignorechars.getD (.bytes [32, 9, 10, 13, 11]))) (some (canonical.getD (.bool false))) s
      (f W v foldspaces adobe ignorechars canonical s) (Ends (f W v foldspaces adobe ignorechars canonical s))

/-- `f` is `b85encode`: `pad` (default `False`) and `wrapcol` (default 0), with the standard base85 alphabet. -/
def B85encodeIs (f : Fn3) : Prop :=
  ∀ (σ : Type) (W : BWorld σ) (v : Val) (pad wrapcol : Option Val) (s : σ),
    B2a85Then W v (some (pad.getD (.bool false))) (some (wrapcol.getD (.int 0))) none s (f W v pad wrapcol s)
      (Ends (f W v pad wrapcol s))

/-- `f` is `z85encode`: the same with `Z85_ALPHABET`. -/
def Z85encodeIs (f : Fn3) : Prop :=
  ∀ (σ : Type) (W : BWorld σ) (v : Val) (pad wrapcol : Option Val) (s : σ),
    B2a85Then W v (some (pad.getD (.bool false))) (some (wrapcol.getD (.int 0))) (some (.bytes z85Alpha)) s
      (f W v pad wrapcol s) (Ends (f W v pad wrapcol s))

/-- `f` is `b85decode`: `ignorechars` (default `b''`) and `canonical` (default `False`), with the standard alphabet. -/
def B85decodeIs (f : Fn3) : Prop :=
  ∀ (σ : Type) (W : BWorld σ) (v : Val) (ignorechars canonical : Option Val) (s : σ),
    A2b85Then W v none (some (ignorechars.getD (.bytes []))) (some (canonical.getD (.bool false))) s
      (f W v ignorechars canonical s) (Ends (f W v ignorechars canonical s))

/-- `f` is `z85decode`: the same with `Z85_ALPHABET`. -/
def Z85decodeIs (f : Fn3) : Prop :=
  ∀ (σ : Type) (W : BWorld σ) (v : Val) (ignorechars canonical : Option Val) (s : σ),
    A2b85Then W v (some (.bytes z85Alpha)) (some (ignorechars.getD (.bytes []))) (some (canonical.getD (.bool false))) s
      (f W v ignorechars canonical s) (Ends (f W v ignorechars canonical s))

theorem b32encode_unique {f : Fn3} (h : B32encodeIs f) (W : BWorld σ) (v : Val) (p w : Option Val) (s : σ) :
    f W v p w s = b32encodeE W v p w s := (ends_iff _ _).1 ((b2a32_iff ..).2 (h σ W v p w s))
theorem b32hexencode_unique {f : Fn3} (h : B32hexencodeIs f) (W : BWorld σ) (v : Val) (p w : Option Val) (s : σ) :
    f W v p w s = b32hexencodeE W v p w s := (ends_iff _ _).1 ((b2a32_iff ..).2 (h σ W v p w s))
theorem urlsafeB64encode_unique {f : Fn2} (h : UrlsafeB64encodeIs f) (W : BWorld σ) (v : Val) (p : Option Val) (s : σ) :
    f W v p s = urlsafeB64encodeE W v p s := (ends_iff _ _).1 ((b2a64_iff ..).2 (h σ W v p s))
theorem a85encode_unique {f : Fn5} (h : A85encodeIs f) (W : BWorld σ) (v : Val) (a b c d : Option Val) (s : σ) :
    f W v a b c d s = a85encodeE W v a b c d s := (ends_iff _ _).1 ((b2aA85_iff ..).2 (h σ W v a b c d s))
theorem a85decode_unique {f : Fn5} (h : A85decodeIs f) (W : BWorld σ) (v : Val) (a b c d : Option Val) (s : σ) :
    f W v a b c d s = a85decodeE W v a b c d s := (ends_iff _ _).1 ((a2bA85_iff ..).2 (h σ W v a b c d s))
theorem b85encode_unique {f : Fn3} (h : B85encodeIs f) (W : BWorld σ) (v : Val) (p w : Option Val) (s : σ) :
    f W v p w s = b85encodeE W v p w s := (ends_iff _ _).1 ((b2a85_iff ..).2 (h σ W v p w s))
theorem z85encode_unique {f : Fn3} (h : Z85encodeIs f) (W : BWorld σ) (v : Val) (p w : Option Val) (s : σ) :
    f W v p w s = z85encodeE W v p w s := (ends_iff _ _).1 ((b2a85_iff ..).2 (h σ W v p w s))
theorem b85decode_unique {f : Fn3} (h : B85decodeIs f) (W : BWorld σ) (v : Val) (g c : Option Val) (s : σ) :
    f W v g c s = b85decodeE W v g c s := (ends_iff _ _).1 ((a2b85_iff ..).2 (h σ W v g c s))
theorem z85decode_unique {f : Fn3} (h : Z85decodeIs f) (W : BWorld σ) (v : Val) (g c : Option Val) (s : σ) :
    f W v g c s = z85decodeE W v g c s := (ends_iff _ _).1 ((a2b85_iff ..).2 (h σ W v g c s))

def B32encodeBody : Prop := B32encodeIs b32encodeE
def B32hexencodeBody : Prop := B32hexencodeIs b32hexencodeE
def UrlsafeB64encodeBody : Prop := UrlsafeB64encodeIs urlsafeB64encodeE
def A85encodeBody : Prop := A85encodeIs a85encodeE
def A85decodeBody : Prop := A85decodeIs a85decodeE
def B85encodeBody : Prop := B85encodeIs b85encodeE
def Z85encodeBody : Prop := Z85encodeIs z85encodeE
def B85decodeBody : Prop := B85decodeIs b85decodeE
def Z85decodeBody : Prop := Z85decodeIs z85decodeE

theorem b32encodeBody_proven : B32encodeBody := fun _ W _ _ _ _ => (b2a32_iff W ..).1 ((ends_iff _ _).2 rfl)
theorem b32hexencodeBody_proven : B32hexencodeBody := fun _ W _ _ _ _ => (b2a32_iff W ..).1 ((ends_iff _ _).2 rfl)
theorem urlsafeB64encodeBody_proven : UrlsafeB64encodeBody := fun _ W _ _ _ => (b2a64_iff W ..).1 ((ends_iff _ _).2 rfl)
theorem a85encodeBody_proven : A85encodeBody := fun _ W _ _ _ _ _ _ => (b2aA85_iff W ..).1 ((ends_iff _ _).2 rfl)
theorem a85decodeBody_proven : A85decodeBody := fun _ W _ _ _ _ _ _ => (a2bA85_iff W ..).1 ((ends_iff _ _).2 rfl)
theorem b85encodeBody_proven : B85encodeBody := fun _ W _ _ _ _ => (b2a85_iff W ..).1 ((ends_iff _ _).2 rfl)
theorem z85encodeBody_proven : Z85encodeBody := fun _ W _ _ _ _ => (b2a85_iff W ..).1 ((ends_iff _ _).2 rfl)
theorem b85decodeBody_proven : B85decodeBody := fun _ W _ _ _ _ => (a2b85_iff W ..).1 ((ends_iff _ _).2 rfl)
theorem z85decodeBody_proven : Z85decodeBody := fun _ W _ _ _ _ => (a2b85_iff W ..).1 ((ends_iff _ _).2 rfl)

/-! ### `b64encode` and `b64decode` -/

/-- `b64encode(v, altchars, padded=, wrapcol=)` as steps to the outcome `R`. Without `altchars` (or with `None`) the
standard alphabet. Otherwise `len(altchars)` must be 2, before `v` is looked at, or its `repr` is in the `ValueError`; then
`BASE64_ALPHABET[:-2] + altchars` is the alphabet. `newline` is always off. -/
def B64encodeSteps (W : BWorld σ) (v : Val) (altchars padded wrapcol : Option Val) (s : σ) (R : Py (List Nat) × σ) : Prop :=
  if altchars.getD .none = .none then
    B2a64Then W v (some (padded.getD (.bool true))) (some (wrapcol.getD (.int 0))) (some (.bool false)) none s R (Ends R)
  else
    Then (W.len (altchars.getD .none) s) R fun n s =>
      if n = 2 then
        Then (W.cat (b64Alpha.take 62) (altchars.getD .none) s) R fun alphabet s =>
          B2a64Then W v (some (padded.getD (.bool true))) (some (wrapcol.getD (.int 0))) (some (.bool false)) (some alphabet)
            s R (Ends R)
      else Then (W.repr (altchars.getD .none) s) R fun r s =>
        R = (.error (.valueError s!"invalid altchars: {txt r}"), s)

theorem badAltchars_iff (W : BWorld σ) (alt : Val) (s : σ) (R : Py β × σ) (k : α → σ → Prop) :
    Then ((badAltchars W alt : EM σ α) s) R k ↔ Then (W.repr alt s) R fun r s =>
      R = (.error (.valueError s!"invalid altchars: {txt r}"), s) := by
  simp only [badAltchars, then_bind, then_raise]

theorem b64encodeSteps_iff (W : BWorld σ) (v : Val) (a p w : Option Val) (s : σ) (R : Py (List Nat) × σ) :
    B64encodeSteps W v a p w s R ↔ R = b64encodeE W v a p w s := by
  rw [← ends_iff]
  simp only [B64encodeSteps, b64encodeE, ne_eq, then_ite, then_bind, b2a64_iff, badAltchars_iff, ite_not]

def B64encodeIs (f : Fn4) : Prop := ∀ (σ : Type) (W : BWorld σ) (v : Val) (altchars padded wrapcol : Option Val) (s : σ),
  B64encodeSteps W v altchars padded wrapcol s (f W v altchars padded wrapcol s)

theorem b64encode_unique {f : Fn4} (h : B64encodeIs f) (W : BWorld σ) (v : Val) (a p w : Option Val) (s : σ) :
    f W v a p w s = b64encodeE W v a p w s := (b64encodeSteps_iff ..).1 (h σ W v a p w s)

def B64encodeBody : Prop := B64encodeIs b64encodeE
theorem b64encodeBody_proven : B64encodeBody := fun _ _ _ _ _ _ _ => (b64encodeSteps_iff ..).2 rfl

theorem standardB64encodeSteps_iff (W : BWorld σ) (v : Val) (s : σ) (R : Py (List Nat) × σ) :
    B2a64Then W v (some (.bool true)) (some (.int 0)) (some (.bool false)) none s R (Ends R) ↔
      R = standardB64encodeE W v s := by
  rw [standardB64encodeE, ← b64encodeSteps_iff]
  simp [B64encodeSteps]

theorem standardB64encode_unique {f : Fn1} (h : StandardB64encodeIs f) (W : BWorld σ) (v : Val) (s : σ) :
    f W v s = standardB64encodeE W v s := (standardB64encodeSteps_iff ..).1 (h σ W v s)

def StandardB64encodeBody : Prop := StandardB64encodeIs standardB64encodeE
theorem standardB64encodeBody_proven : StandardB64encodeBody := fun _ _ _ _ => (standardB64encodeSteps_iff ..).2 rfl

/-- The scan for a standard character that `alt` does not cover and the data `x` holds. The membership tests run in this
order, and stop at the first hit; without `alt` only the data is asked. -/
def BadcharThen (W : BWorld σ) (alt : Option Val) (x : Val) (R : Py β × σ) (k : Option Nat → σ → Prop) :
    List Nat → σ → Prop
  | [], s => k none s
  | b :: bs, s =>
    match alt with
    | none => Then (W.contains b x s) R fun h s => if h then k (some b) s else BadcharThen W alt x R k bs s
    | some a => Then (W.contains b a s) R fun c s =>
        if c then BadcharThen W alt x R k bs s
        else Then (W.contains b x s) R fun h s => if h then k (some b) s else BadcharThen W alt x R k bs s

theorem badchar_iff (W : BWorld σ) (alt : Option Val) (x : Val) (R : Py β × σ) (k : Option Nat → σ → Prop) :
    ∀ (l : List Nat) (s : σ), Then (badcharE W alt x l s) R k ↔ BadcharThen W alt x R k l s
  | [], s => then_pure _ _ _ _
  | b :: bs, s => by
    have ih := badchar_iff W alt x R k bs
    cases alt with
    | none =>
      simp only [badcharE, optE, BadcharThen, then_bind, then_pure, then_ite, ih, reduceCtorEq, ite_false]
    | some a =>
      simp only [badcharE, optE, BadcharThen, then_bind, then_pure, then_ite, ih, Option.some.injEq]

/-- `bytes.maketrans(frm, to)`. -/
def MaketransThen (W : BWorld σ) (frm to : Val) (s : σ) (R : Py β × σ) (k : Table → σ → Prop) : Prop :=
  BufThen W frm s R fun f s => BufThen W to s R fun t s =>
    if (W.rd f s).length ≠ (W.rd t s).length then
      R = (.error (.valueError "maketrans arguments must have same length"), s)
    else k (W.rd f s, W.rd t s) s

theorem maketrans_iff (W : BWorld σ) (frm to : Val) (s : σ) (R : Py β × σ) (k : Table → σ → Prop) :
    Then (maketransE W frm to s) R k ↔ MaketransThen W frm to s R k := by
  simp only [maketransE, MaketransThen, then_bind, then_now, BufThen]
  refine then_congr fun f s => then_congr fun t s => ?_
  split
  · exact then_error _ _ _ _
  · exact then_ok _ _ _ _

/-- The `FutureWarning` or, when `validate` is true (asked again here), the `DeprecationWarning` of `b64decode`, with
`stacklevel=2`. When `warnings.warn` raises, that exception is the outcome. -/
def B64WarnThen (W : BWorld σ) (b : Nat) (alt validate : Val) (s : σ) (R : Py β × σ) (k : σ → Prop) : Prop :=
  Then (W.truth validate s) R fun v s => Then (W.repr alt s) R fun r s =>
    Then (if v then W.warn "DeprecationWarning" ("invalid character " ++ txt [39, b, 39] ++ " in Base64 data with altchars=" ++
        txt r ++ " and validate=True will be an error in future Python versions") 2 s
      else W.warn "FutureWarning" ("invalid character " ++ txt [39, b, 39] ++ " in Base64 data with altchars=" ++
        txt r ++ " and validate=False will be discarded in future Python versions") 2 s) R fun _ s => k s

theorem b64Warn_iff (W : BWorld σ) (b : Nat) (alt validate : Val) (s : σ) (R : Py β × σ) (k : σ → Prop) :
    Then (b64WarnE W b alt validate s) R (fun _ s => k s) ↔ B64WarnThen W b alt validate s R k := by
  simp only [b64WarnE, B64WarnThen, then_bind, then_ite]
  refine then_congr fun v s => ?_
  cases v <;> rfl

/-- The end of `b64decode`: the warning, if the scan found a character, and the result `r`. -/
def B64FinishThen (W : BWorld σ) (badchar : Option Nat) (alt validate : Val) (r : List Nat) (s : σ)
    (R : Py (List Nat) × σ) : Prop :=
  match badchar with
  | none => R = (.ok r, s)
  | some b => B64WarnThen W b alt validate s R fun s => R = (.ok r, s)

theorem b64Finish_iff (W : BWorld σ) (b : Option Nat) (alt validate : Val) (r : List Nat) (s : σ)
    (R : Py (List Nat) × σ) : Then (b64FinishE W alt validate r b s) R (Ends R) ↔ B64FinishThen W b alt validate r s R := by
  cases b with
  | none => exact then_pure _ _ _ _
  | some b => simp only [b64FinishE, B64FinishThen, then_bind, then_pure, Ends, b64Warn_iff]

/-- `b64decode(v, altchars, validate, padded=, ignorechars=, canonical=)` as steps to the outcome `R`. `validate` left out is
true exactly when `ignorechars` is given. `altchars` is converted after `v`, and its length checked. With `ignorechars` the
two characters become part of the alphabet and there is no warning. Without, the scan runs on the data as it was before the
translation of `altchars` to `+/`, and the warning comes after a successful decode only. -/
def B64decodeSteps (W : BWorld σ) (v : Val) (altchars validate padded ignorechars canonical : Option Val) (s : σ)
    (R : Py (List Nat) × σ) : Prop :=
  FromDecodeThen W v s R fun x s =>
    if altchars.getD .none = .none then
      A2b64Then W x (some (validate.getD (.bool ignorechars.isSome))) (some (padded.getD (.bool true))) none
        (some (ignorechars.getD (.bytes []))) (some (canonical.getD (.bool false))) s R (Ends R)
    else FromDecodeThen W (altchars.getD .none) s R fun alt s => Then (W.len alt s) R fun n s =>
      if n = 2 then
        match ignorechars with
        | some g => Then (W.cat (b64Alpha.take 62) alt s) R fun alphabet s =>
            A2b64Then W x (some (validate.getD (.bool true))) (some (padded.getD (.bool true))) (some alphabet) (some g)
              (some (canonical.getD (.bool false))) s R (Ends R)
        | none => BadcharThen W (some alt) x R (fun badchar s =>
            MaketransThen W alt (.bytes [43, 47]) s R fun t s => Then (W.translate x t s) R fun y s =>
              A2b64Then W y (some (validate.getD (.bool false))) (some (padded.getD (.bool true))) none (some (.bytes []))
                (some (canonical.getD (.bool false))) s R fun r s =>
                  B64FinishThen W badchar alt (validate.getD (.bool false)) r s R) [43, 47] s
      else Then (W.repr alt s) R fun r s => R = (.error (.valueError s!"invalid altchars: {txt r}"), s)

theorem a2b64_congr {W : BWorld σ} {d : Val} {m p a g c : Option Val} {s : σ} {R : Py β × σ} {k k' : List Nat → σ → Prop}
    (h : ∀ r s, k r s ↔ k' r s) : A2b64Then W d m p a g c s R k ↔ A2b64Then W d m p a g c s R k' := by
  have : k = k' := by funext r s; exact propext (h r s)
  rw [this]

theorem b64decodeSteps_iff (W : BWorld σ) (v : Val) (a m p g c : Option Val) (s : σ) (R : Py (List Nat) × σ) :
    B64decodeSteps W v a m p g c s R ↔ R = b64decodeE W v a m p g c s := by
  rw [← ends_iff]
  cases g with
  | some g =>
    simp only [b64decodeE, B64decodeSteps, then_bind, fromDecode_iff, ne_eq, ite_not, then_ite, a2b64_iff, badAltchars_iff,
      Option.isSome_some]
  | none =>
    simp only [b64decodeE, B64decodeSteps, then_bind, fromDecode_iff, ne_eq, ite_not, then_ite, a2b64_iff, badAltchars_iff,
      Option.isSome_none, badchar_iff, maketrans_iff, b64Finish_iff]

def B64decodeIs (f : Fn6) : Prop :=
  ∀ (σ : Type) (W : BWorld σ) (v : Val) (altchars validate padded ignorechars canonical : Option Val) (s : σ),
    B64decodeSteps W v altchars validate padded ignorechars canonical s
      (f W v altchars validate padded ignorechars canonical s)

theorem b64decode_unique {f : Fn6} (h : B64decodeIs f) (W : BWorld σ) (v : Val) (a m p g c : Option Val) (s : σ) :
    f W v a m p g c s = b64decodeE W v a m p g c s := (b64decodeSteps_iff ..).1 (h σ W v a m p g c s)

def B64decodeBody : Prop := B64decodeIs b64decodeE
theorem b64decodeBody_proven : B64decodeBody := fun _ _ _ _ _ _ _ _ _ => (b64decodeSteps_iff ..).2 rfl

theorem standardB64decodeSteps_iff (W : BWorld σ) (v : Val) (s : σ) (R : Py (List Nat) × σ) :
    (FromDecodeThen W v s R fun x s => A2b64Then W x (some (.bool false)) (some (.bool true)) none (some (.bytes []))
      (some (.bool false)) s R (Ends R)) ↔ R = standardB64decodeE W v s := by
  rw [standardB64decodeE, ← b64decodeSteps_iff]
  simp [B64decodeSteps]

theorem standardB64decode_unique {f : Fn1} (h : StandardB64decodeIs f) (W : BWorld σ) (v : Val) (s : σ) :
    f W v s = standardB64decodeE W v s := (standardB64decodeSteps_iff ..).1 (h σ W v s)

def StandardB64decodeBody : Prop := StandardB64decodeIs standardB64decodeE
theorem standardB64decodeBody_proven : StandardB64decodeBody := fun _ _ _ _ => (standardB64decodeSteps_iff ..).2 rfl

/-- The end of `urlsafe_b64decode`: the warning, if the scan found a character, and the result `r`. -/
def UrlFinishThen (W : BWorld σ) (badchar : Option Nat) (r : List Nat) (s : σ) (R : Py (List Nat) × σ) : Prop :=
  match badchar with
  | none => R = (.ok r, s)
  | some b => Then (W.warn "FutureWarning" ("invalid character " ++ txt [39, b, 39] ++
      " in URL-safe Base64 data will be discarded in future Python versions") 2 s) R fun _ s => R = (.ok r, s)

theorem urlFinish_iff (W : BWorld σ) (b : Option Nat) (r : List Nat) (s : σ) (R : Py (List Nat) × σ) :
    Then (urlFinishE W r b s) R (Ends R) ↔ UrlFinishThen W b r s R := by
  cases b with
  | none => exact then_pure _ _ _ _
  | some b => simp only [urlFinishE, UrlFinishThen, then_bind, then_pure, Ends, quoted]

/-- `urlsafe_b64decode(v, padded=)` as steps to `R`. The scan asks the data for `+`, then `/`; `-_` is translated to `+/`, so
`+` and `/` themselves still decode; `strict_mode` is off and `padded` is off when left out. The `FutureWarning`, with
`stacklevel=2`, comes after a successful decode only. -/
def UrlsafeB64decodeSteps (W : BWorld σ) (v : Val) (padded : Option Val) (s : σ) (R : Py (List Nat) × σ) : Prop :=
  FromDecodeThen W v s R fun x s => BadcharThen W none x R (fun badchar s =>
    Then (W.translate x ([45, 95], [43, 47]) s) R fun y s =>
      A2b64Then W y (some (.bool false)) (some (padded.getD (.bool false))) none none none s R fun r s =>
        UrlFinishThen W badchar r s R)
      [43, 47] s

theorem urlsafeB64decodeSteps_iff (W : BWorld σ) (v : Val) (p : Option Val) (s : σ) (R : Py (List Nat) × σ) :
    UrlsafeB64decodeSteps W v p s R ↔ R = urlsafeB64decodeE W v p s := by
  rw [← ends_iff]
  simp only [urlsafeB64decodeE, UrlsafeB64decodeSteps, then_bind, fromDecode_iff, a2b64_iff, badchar_iff, urlFinish_iff]

def UrlsafeB64decodeIs (f : Fn2) : Prop := ∀ (σ : Type) (W : BWorld σ) (v : Val) (padded : Option Val) (s : σ),
  UrlsafeB64decodeSteps W v padded s (f W v padded s)

theorem urlsafeB64decode_unique {f : Fn2} (h : UrlsafeB64decodeIs f) (W : BWorld σ) (v : Val) (p : Option Val) (s : σ) :
    f W v p s = urlsafeB64decodeE W v p s := (urlsafeB64decodeSteps_iff ..).1 (h σ W v p s)

def UrlsafeB64decodeBody : Prop := UrlsafeB64decodeIs urlsafeB64decodeE
theorem urlsafeB64decodeBody_proven : UrlsafeB64decodeBody := fun _ _ _ _ _ => (urlsafeB64decodeSteps_iff ..).2 rfl

/-! ### `b32decode` and `b32hexdecode` -/

/-- `if casefold: x = x.upper()`. -/
def CasefoldThen (W : BWorld σ) (casefold x : Val) (s : σ) (R : Py β × σ) (k : Val → σ → Prop) : Prop :=
  Then (W.truth casefold s) R fun c s => if c then Then (W.upper x s) R k else k x s

theorem casefold_iff (W : BWorld σ) (c x : Val) (s : σ) (R : Py β × σ) (k : Val → σ → Prop) :
    Then (casefoldE W c x s) R k ↔ CasefoldThen W c x s R k := by
  simp only [casefoldE, CasefoldThen, then_bind, then_ite, then_pure]

/-- `b32decode(v, casefold, map01, padded=, ignorechars=, canonical=)` as steps to `R`. `map01`, when given and not `None`, is
converted after `v`, and `01` translated to `O` and it, whether or not `casefold` is set; then `casefold` (default off) is
`upper()`; then `a2b_base32` with the standard alphabet and each option under its own name. -/
def B32decodeSteps (W : BWorld σ) (v : Val) (casefold map01 padded ignorechars canonical : Option Val) (s : σ)
    (R : Py (List Nat) × σ) : Prop :=
  let rest (x : Val) (s : σ) : Prop := CasefoldThen W (casefold.getD (.bool false)) x s R fun y s =>
    A2b32Then W y (some (padded.getD (.bool true))) none (some (ignorechars.getD (.bytes [])))
      (some (canonical.getD (.bool false))) s R (Ends R)
  FromDecodeThen W v s R fun x s =>
    if map01.getD .none = .none then rest x s
    else FromDecodeThen W (map01.getD .none) s R fun m s => Then (W.cat [79] m s) R fun to s =>
      MaketransThen W (.bytes [48, 49]) to s R fun t s => Then (W.translate x t s) R rest

theorem b32decodeSteps_iff (W : BWorld σ) (v : Val) (f m p g c : Option Val) (s : σ) (R : Py (List Nat) × σ) :
    B32decodeSteps W v f m p g c s R ↔ R = b32decodeE W v f m p g c s := by
  rw [← ends_iff]
  simp only [b32decodeE, B32decodeSteps, then_bind, fromDecode_iff, ne_eq, ite_not, then_ite, then_pure, maketrans_iff,
    casefold_iff, a2b32_iff]

def B32decodeIs (f : Fn6) : Prop :=
  ∀ (σ : Type) (W : BWorld σ) (v : Val) (casefold map01 padded ignorechars canonical : Option Val) (s : σ),
    B32decodeSteps W v casefold map01 padded ignorechars canonical s (f W v casefold map01 padded ignorechars canonical s)

theorem b32decode_unique {f : Fn6} (h : B32decodeIs f) (W : BWorld σ) (v : Val) (a m p g c : Option Val) (s : σ) :
    f W v a m p g c s = b32decodeE W v a m p g c s := (b32decodeSteps_iff ..).1 (h σ W v a m p g c s)

def B32decodeBody : Prop := B32decodeIs b32decodeE
theorem b32decodeBody_proven : B32decodeBody := fun _ _ _ _ _ _ _ _ _ => (b32decodeSteps_iff ..).2 rfl

/-- `f` is `b32hexdecode`: no `map01`, and `BASE32HEX_ALPHABET`. -/
def B32hexdecodeIs (f : Fn5) : Prop :=
  ∀ (σ : Type) (W : BWorld σ) (v : Val) (casefold padded ignorechars canonical : Option Val) (s0 : σ),
    FromDecodeThen W v s0 (f W v casefold padded ignorechars canonical s0) fun x s =>
      CasefoldThen W (casefold.getD (.bool false)) x s (f W v casefold padded ignorechars canonical s0) fun y s =>
        A2b32Then W y (some (padded.getD (.bool true))) (some (.bytes b32hexAlpha)) (some (ignorechars.getD (.bytes [])))
          (some (canonical.getD (.bool false))) s (f W v casefold padded ignorechars canonical s0)
          (Ends (f W v casefold padded ignorechars canonical s0))

theorem b32hexdecodeSteps_iff (W : BWorld σ) (v : Val) (f p g c : Option Val) (s : σ) (R : Py (List Nat) × σ) :
    (FromDecodeThen W v s R fun x s => CasefoldThen W (f.getD (.bool false)) x s R fun y s =>
      A2b32Then W y (some (p.getD (.bool true))) (some (.bytes b32hexAlpha)) (some (g.getD (.bytes [])))
        (some (c.getD (.bool false))) s R (Ends R)) ↔ R = b32hexdecodeE W v f p g c s := by
  rw [← ends_iff]
  simp only [b32hexdecodeE, then_bind, fromDecode_iff, casefold_iff, a2b32_iff]

theorem b32hexdecode_unique {f : Fn5} (h : B32hexdecodeIs f) (W : BWorld σ) (v : Val) (a p g c : Option Val) (s : σ) :
    f W v a p g c s = b32hexdecodeE W v a p g c s := (b32hexdecodeSteps_iff ..).1 (h σ W v a p g c s)

def B32hexdecodeBody : Prop := B32hexdecodeIs b32hexdecodeE
theorem b32hexdecodeBody_proven : B32hexdecodeBody := fun _ _ _ _ _ _ _ _ => (b32hexdecodeSteps_iff ..).2 rfl

/-! ### `b16encode` and `b16decode` -/

/-- `b16encode(v, wrapcol=)` as steps to `R`. A false `wrapcol` gives plain upper-case hexadecimal. Otherwise a negative one is
refused before `v` is looked at, one below 2 becomes 2, and `hexlify` gets a newline as separator and `-(wrapcol // 2)`. -/
def B16encodeSteps (W : BWorld σ) (v : Val) (wrapcol : Option Val) (s : σ) (R : Py (List Nat) × σ) : Prop :=
  let w := wrapcol.getD (.int 0)
  Then (W.truth w s) R fun t s =>
    if t then Then (W.lt w 0 s) R fun neg s =>
      if neg then R = (.error (.valueError "Negative wrapcol"), s)
      else Then (W.lt w 2 s) R fun small s => Then (W.half (if small then .int 2 else w) s) R fun h s =>
        Then (W.neg h s) R fun k s => HexThen W v (some k) s R fun r s => R = (.ok (Binascii.upper r), s)
    else HexThen W v none s R fun r s => R = (.ok (Binascii.upper r), s)

theorem b16encodeSteps_iff (W : BWorld σ) (v : Val) (w : Option Val) (s : σ) (R : Py (List Nat) × σ) :
    B16encodeSteps W v w s R ↔ R = b16encodeE W v w s := by
  rw [← ends_iff]
  simp only [b16encodeE, B16encodeSteps, then_bind, then_ite, then_pure, then_raise, hex_iff, Ends]
  refine (then_congr fun t s => ?_).symm
  cases t <;> simp

def B16encodeIs (f : Fn2) : Prop := ∀ (σ : Type) (W : BWorld σ) (v : Val) (wrapcol : Option Val) (s : σ),
  B16encodeSteps W v wrapcol s (f W v wrapcol s)

theorem b16encode_unique {f : Fn2} (h : B16encodeIs f) (W : BWorld σ) (v : Val) (w : Option Val) (s : σ) :
    f W v w s = b16encodeE W v w s := (b16encodeSteps_iff ..).1 (h σ W v w s)

def B16encodeBody : Prop := B16encodeIs b16encodeE
theorem b16encodeBody_proven : B16encodeBody := fun _ _ _ _ _ => (b16encodeSteps_iff ..).2 rfl

/-- The scan for lower-case digits: the first one that the data `x` holds and `g` does not is refused. -/
def LowerThen (W : BWorld σ) (x g : Val) (R : Py β × σ) (k : σ → Prop) : List Nat → σ → Prop
  | [], s => k s
  | b :: bs, s => Then (W.contains b x s) R fun h s =>
      if h then Then (W.contains b g s) R fun i s =>
        if i then LowerThen W x g R k bs s else R = (.error (.named "Error" "Non-base16 digit found"), s)
      else LowerThen W x g R k bs s

theorem lower_iff (W : BWorld σ) (x g : Val) (R : Py β × σ) (k : σ → Prop) :
    ∀ (l : List Nat) (s : σ), Then (lowerScanE W x g l s) R (fun _ s => k s) ↔ LowerThen W x g R k l s
  | [], s => then_pure _ _ _ _
  | b :: bs, s => by
    simp only [lowerScanE, LowerThen, then_bind, then_ite, then_raise, lower_iff W x g R k bs, err]

/-- `b16decode(v, casefold, ignorechars=)` as steps to `R`. With `casefold` everything goes to `unhexlify` at once. Without it
`v` is converted, then an `ignorechars` that is no `bytes` is copied through a `memoryview`; a lower-case digit in the data
and not in `ignorechars` is refused; the lower-case digits left, all ignored ones, are deleted, so `unhexlify` does not read
them as digits. -/
def B16decodeSteps (W : BWorld σ) (v : Val) (casefold ignorechars : Option Val) (s : σ) (R : Py (List Nat) × σ) : Prop :=
  let ig := ignorechars.getD (.bytes [])
  Then (W.truth (casefold.getD (.bool false)) s) R fun c s =>
    if c then UnhexThen W v ig s R (Ends R)
    else FromDecodeThen W v s R fun x s => Then (W.isBytes ig s) R fun b s =>
      let rest (g : Val) (s : σ) : Prop := LowerThen W x g R (fun s => Then (W.delete x [97, 98, 99, 100, 101, 102] s) R
        fun y s => UnhexThen W y g s R (Ends R)) [97, 98, 99, 100, 101, 102] s
      if b then rest ig s else Then (W.tobytes ig s) R fun l s => rest (.bytes l) s

theorem b16decodeSteps_iff (W : BWorld σ) (v : Val) (f g : Option Val) (s : σ) (R : Py (List Nat) × σ) :
    B16decodeSteps W v f g s R ↔ R = b16decodeE W v f g s := by
  rw [← ends_iff]
  simp only [b16decodeE, B16decodeSteps, then_bind, then_ite, then_pure, fromDecode_iff, unhex_iff, lower_iff, abcdef]

def B16decodeIs (f : Fn3) : Prop := ∀ (σ : Type) (W : BWorld σ) (v : Val) (casefold ignorechars : Option Val) (s : σ),
  B16decodeSteps W v casefold ignorechars s (f W v casefold ignorechars s)

theorem b16decode_unique {f : Fn3} (h : B16decodeIs f) (W : BWorld σ) (v : Val) (c g : Option Val) (s : σ) :
    f W v c g s = b16decodeE W v c g s := (b16decodeSteps_iff ..).1 (h σ W v c g s)

def B16decodeBody : Prop := B16decodeIs b16decodeE
theorem b16decodeBody_proven : B16decodeBody := fun _ _ _ _ _ _ => (b16decodeSteps_iff ..).2 rfl

/-! ### `_input_type_check`, `encodebytes` and `decodebytes` -/

/-- `_input_type_check(v)` as a step. Only a `TypeError` of `memoryview(v)` is replaced. The format is checked before the
number of dimensions, and must be `c`, `b` or `B`; `%r` of it is the `repr` of a `str`. -/
def TypeCheckThen (W : BWorld σ) (v : Val) (s : σ) (R : Py β × σ) (k : σ → Prop) : Prop :=
  Tries (W.view v s) W.isTypeErr R (fun m s =>
    if m.1 ∉ [[99], [98], [66]] then Then (W.className v s) R fun n s => R = (.error (.typeError
      s!"expected single byte elements, not {txt (UnicodeObj.unicodeRepr m.1)} from {txt n}"), s)
    else if m.2 ≠ 1 then Then (W.className v s) R fun n s => R = (.error (.typeError
      s!"expected 1-D data, not {m.2}-D data from {txt n}"), s)
    else k s) fun s => Then (W.className v s) R fun n s =>
      R = (.error (.typeError s!"expected bytes-like object, not {txt n}"), s)

theorem typeCheck_iff (W : BWorld σ) (v : Val) (s : σ) (R : Py β × σ) (k : σ → Prop) :
    Then (inputTypeCheckE W v s) R (fun _ s => k s) ↔ TypeCheckThen W v s R k := by
  simp only [inputTypeCheckE, TypeCheckThen, then_bind, then_ite, then_pure, then_try, then_raise]

def InputTypeCheckIs (f : {σ : Type} → BWorld σ → Val → EM σ Unit) : Prop :=
  ∀ (σ : Type) (W : BWorld σ) (v : Val) (s : σ), TypeCheckThen W v s (f W v s) fun s' => f W v s = (.ok (), s')

theorem inputTypeCheck_unique {f : {σ : Type} → BWorld σ → Val → EM σ Unit} (h : InputTypeCheckIs f) (W : BWorld σ)
    (v : Val) (s : σ) : f W v s = inputTypeCheckE W v s :=
  (ends_iff _ _).1 ((typeCheck_iff W v s _ _).2 (h σ W v s))

def InputTypeCheckBody : Prop := InputTypeCheckIs inputTypeCheckE
theorem inputTypeCheckBody_proven : InputTypeCheckBody := fun _ W v s =>
  (typeCheck_iff W v s _ _).1 ((ends_iff _ _).2 rfl)

/-- `f` is `encodebytes`: the type check, then `b2a_base64(v, wrapcol=76)`, padded and with the last newline, which asks `v`
for its buffer again; a lone newline becomes `b''`. -/
def EncodebytesIs (f : Fn1) : Prop :=
  ∀ (σ : Type) (W : BWorld σ) (v : Val) (s0 : σ), TypeCheckThen W v s0 (f W v s0) fun s =>
    B2a64Then W v none (some (.int 76)) none none s (f W v s0) fun r s =>
      if r = [10] then f W v s0 = (.ok [], s) else f W v s0 = (.ok r, s)

theorem encodebytesSteps_iff (W : BWorld σ) (v : Val) (s : σ) (R : Py (List Nat) × σ) :
    (TypeCheckThen W v s R fun s => B2a64Then W v none (some (.int 76)) none none s R fun r s =>
      if r = [10] then R = (.ok [], s) else R = (.ok r, s)) ↔ R = encodebytesE W v s := by
  rw [← ends_iff]
  simp only [encodebytesE, then_bind, typeCheck_iff, b2a64_iff, then_ite, then_pure, Ends]

theorem encodebytes_unique {f : Fn1} (h : EncodebytesIs f) (W : BWorld σ) (v : Val) (s : σ) :
    f W v s = encodebytesE W v s := (encodebytesSteps_iff ..).1 (h σ W v s)

def EncodebytesBody : Prop := EncodebytesIs encodebytesE
theorem encodebytesBody_proven : EncodebytesBody := fun _ _ _ _ => (encodebytesSteps_iff ..).2 rfl

/-- `f` is `decodebytes`: the type check, then `a2b_base64(v)` with every option left out. -/
def DecodebytesIs (f : Fn1) : Prop :=
  ∀ (σ : Type) (W : BWorld σ) (v : Val) (s0 : σ), TypeCheckThen W v s0 (f W v s0) fun s =>
    A2b64Then W v none none none none none s (f W v s0) (Ends (f W v s0))

theorem decodebytesSteps_iff (W : BWorld σ) (v : Val) (s : σ) (R : Py (List Nat) × σ) :
    (TypeCheckThen W v s R fun s => A2b64Then W v none none none none none s R (Ends R)) ↔ R = decodebytesE W v s := by
  rw [← ends_iff]
  simp only [decodebytesE, then_bind, typeCheck_iff, a2b64_iff]

theorem decodebytes_unique {f : Fn1} (h : DecodebytesIs f) (W : BWorld σ) (v : Val) (s : σ) :
    f W v s = decodebytesE W v s := (decodebytesSteps_iff ..).1 (h σ W v s)

def DecodebytesBody : Prop := DecodebytesIs decodebytesE
theorem decodebytesBody_proven : DecodebytesBody := fun _ _ _ _ => (decodebytesSteps_iff ..).2 rfl

/-! ### `encode` and `decode` -/

/-- `n` passes of a loop, each of them going on, lead from the variables `b` and the state `s` to `b1` and `s1`. -/
def Passes (pass : β → EM σ (β ⊕ α)) : Nat → β → σ → β → σ → Prop
  | 0, b, s, b1, s1 => b1 = b ∧ s1 = s
  | n + 1, b, s, b1, s1 => ∃ b2 s2, pass b s = (.ok (.inl b2), s2) ∧ Passes pass n b2 s2 b1 s1

/-- The next step is the loop: after any number `n` of passes the next one may raise, which is the outcome `R` with the state
it left, or end the loop, and then the rest holds. A loop that still runs after `fuel` passes is left open:
`PyExc.modelFuel` is no outcome of Python. -/
def WhileThen (pass : β → EM σ (β ⊕ α)) (fuel : Nat) (b : β) (s : σ) (R : Py γ × σ) (k : α → σ → Prop) : Prop :=
  ∀ n b1 s1, Passes pass n b s b1 s1 →
    (n = fuel → R = (.error .modelFuel, s1)) ∧
    (n < fuel → Then (pass b1 s1) R fun r s => ∀ a, r = .inr a → k a s)

theorem while_iff (pass : β → EM σ (β ⊕ α)) (R : Py γ × σ) (k : α → σ → Prop) : ∀ (fuel : Nat) (b : β) (s : σ),
    Then (whileE pass fuel b s) R k ↔ WhileThen pass fuel b s R k
  | 0, b, s => by
    simp only [whileE, then_raise, WhileThen]
    constructor
    · intro h n b1 s1 hp
      refine ⟨fun hn => ?_, fun hn => absurd hn (by omega)⟩
      subst hn
      obtain ⟨rfl, rfl⟩ := hp
      exact h
    · intro h; exact (h 0 b s ⟨rfl, rfl⟩).1 rfl
  | fuel + 1, b, s => by
    have e : Then (whileE pass (fuel + 1) b s) R k ↔
        Then (pass b s) R fun r s => (∀ b2, r = .inl b2 → WhileThen pass fuel b2 s R k) ∧ ∀ a, r = .inr a → k a s := by
      simp only [whileE, then_bind]
      refine then_congr fun r s => ?_
      cases r with
      | inl b2 => simp only [while_iff pass R k fuel b2 s, Sum.inl.injEq, forall_eq', reduceCtorEq, false_implies,
          implies_true, and_true]
      | inr a => simp only [then_pure, Sum.inr.injEq, forall_eq', reduceCtorEq, false_implies, implies_true, true_and]
    rw [e]
    constructor
    · intro h n b1 s1 hp
      cases n with
      | zero =>
        obtain ⟨rfl, rfl⟩ := hp
        refine ⟨fun hn => absurd hn (by omega), fun _ => ⟨h.1, fun r s hr => (h.2 r s hr).2⟩⟩
      | succ n =>
        obtain ⟨b2, s2, h1, h2⟩ := hp
        have := (h.2 _ _ h1).1 b2 rfl n b1 s1 h2
        exact ⟨fun hn => this.1 (by omega), fun hn => this.2 (by omega)⟩
    · intro h
      have h0 := (h 0 b s ⟨rfl, rfl⟩).2 (by omega)
      refine ⟨h0.1, fun r s1 hr => ⟨fun b2 hb n b1 s2 hp => ?_, h0.2 r s1 hr⟩⟩
      subst hb
      have := h (n + 1) b1 s2 ⟨b2, s1, hr, hp⟩
      exact ⟨fun hn => this.1 (by omega), fun hn => this.2 (by omega)⟩

/-- One pass of the inner loop of `encode` on the bytes `v` read so far: with 57 or more of them, or after an empty read, the
line is complete; otherwise `57 - len(v)` more are asked for and added at the end. -/
def FillSteps (W : BWorld σ) (input v : Val) (s : σ) (R : Py (Val ⊕ Val) × σ) : Prop :=
  Then (W.len v s) R fun n s =>
    if n < 57 then Then (W.len v s) R fun n s => Then (W.read input (57 - n) s) R fun ns s =>
      Then (W.truth ns s) R fun b s =>
        if b then Then (W.iadd v ns s) R fun v s => R = (.ok (.inl v), s) else R = (.ok (.inr v), s)
    else R = (.ok (.inr v), s)

theorem fillSteps_iff (W : BWorld σ) (i v : Val) (s : σ) (R : Py (Val ⊕ Val) × σ) :
    FillSteps W i v s R ↔ R = fillPass W i v s := by
  rw [← ends_iff]
  simp only [fillPass, FillSteps, then_bind, then_ite, then_pure, Ends]

/-- One pass of the outer loop: 57 bytes are asked for; an empty read ends the loop; otherwise the line is filled, encoded with
`b2a_base64(line)` and every default, and written with one `write`, whose value is ignored. When a `read`, the encoder or the
`write` raises, that is the outcome, and nothing more is read or written: the bytes of the unfinished line are gone. -/
def EncodePassSteps (W : BWorld σ) (fill : Val → EM σ (Val ⊕ Val)) (fuel : Nat) (input output : Val) (s : σ)
    (R : Py (Unit ⊕ Unit) × σ) : Prop :=
  Then (W.read input 57 s) R fun v s => Then (W.truth v s) R fun b s =>
    if b then WhileThen fill fuel v s R fun v s => B2a64Then W v none none none none s R fun line s =>
      Then (W.write output (.bytes line) s) R fun _ s => R = (.ok (.inl ()), s)
    else R = (.ok (.inr ()), s)

theorem encodePassSteps_iff (W : BWorld σ) (fuel : Nat) (i o : Val) (s : σ) (R : Py (Unit ⊕ Unit) × σ) :
    EncodePassSteps W (fillPass W i) fuel i o s R ↔ R = encodePass W fuel i o () s := by
  rw [← ends_iff]
  simp only [encodePass, EncodePassSteps, then_bind, then_ite, then_pure, while_iff, b2a64_iff, Ends]

abbrev FnFile := {σ : Type} → BWorld σ → Nat → Val → Val → EM σ Unit

/-- `fill`, `pass` and `f` are the two loops of `encode` and `encode` itself. -/
def EncodeIs (fill : {σ : Type} → BWorld σ → Val → Val → EM σ (Val ⊕ Val))
    (pass : {σ : Type} → BWorld σ → Nat → Val → Val → Unit → EM σ (Unit ⊕ Unit)) (f : FnFile) : Prop :=
  ∀ (σ : Type) (W : BWorld σ) (fuel : Nat) (input output : Val) (s : σ),
    (∀ v, FillSteps W input v s (fill W input v s)) ∧
    EncodePassSteps W (fill W input) fuel input output s (pass W fuel input output () s) ∧
    WhileThen (pass W fuel input output) fuel () s (f W fuel input output s) (Ends (f W fuel input output s))

theorem encode_unique {fill : {σ : Type} → BWorld σ → Val → Val → EM σ (Val ⊕ Val)}
    {pass : {σ : Type} → BWorld σ → Nat → Val → Val → Unit → EM σ (Unit ⊕ Unit)} {f : FnFile} (h : EncodeIs fill pass f)
    (W : BWorld σ) (fuel : Nat) (i o : Val) (s : σ) :
    (∀ v, fill W i v s = fillPass W i v s) ∧ pass W fuel i o () s = encodePass W fuel i o () s ∧
      f W fuel i o s = encodeE W fuel i o s := by
  have h1 : fill W i = fillPass W i := by
    funext v s; exact (fillSteps_iff ..).1 ((h σ W fuel i o s).1 v)
  have h2 : pass W fuel i o = encodePass W fuel i o := by
    funext u s
    have : EncodePassSteps W (fill W i) fuel i o s (pass W fuel i o () s) := (h σ W fuel i o s).2.1
    rw [h1] at this
    exact (encodePassSteps_iff ..).1 this
  refine ⟨fun v => by rw [h1], by rw [h2], ?_⟩
  have : WhileThen (pass W fuel i o) fuel () s (f W fuel i o s) (Ends (f W fuel i o s)) := (h σ W fuel i o s).2.2
  rw [h2] at this
  exact (ends_iff _ _).1 ((while_iff ..).2 this)

def EncodeBody : Prop := EncodeIs fillPass encodePass encodeE
theorem encodeBody_proven : EncodeBody := fun _ _ _ _ _ _ =>
  ⟨fun _ => (fillSteps_iff ..).2 rfl, (encodePassSteps_iff ..).2 rfl, (while_iff ..).1 ((ends_iff _ _).2 rfl)⟩

/-- One pass of the loop of `decode`: an empty line ends it; otherwise the line is decoded on its own with
`a2b_base64(line)` and every default, and written with one `write`, whose value is ignored. When `readline`, the decoder or
the `write` raises, that is the outcome, and nothing more is read or written. -/
def DecodePassSteps (W : BWorld σ) (input output : Val) (s : σ) (R : Py (Unit ⊕ Unit) × σ) : Prop :=
  Then (W.readline input s) R fun v s => Then (W.truth v s) R fun b s =>
    if b then A2b64Then W v none none none none none s R fun l s =>
      Then (W.write output (.bytes l) s) R fun _ s => R = (.ok (.inl ()), s)
    else R = (.ok (.inr ()), s)

theorem decodePassSteps_iff (W : BWorld σ) (i o : Val) (s : σ) (R : Py (Unit ⊕ Unit) × σ) :
    DecodePassSteps W i o s R ↔ R = decodePass W i o () s := by
  rw [← ends_iff]
  simp only [decodePass, DecodePassSteps, then_bind, then_ite, then_pure, a2b64_iff, Ends]

/-- `pass` and `f` are the loop of `decode` and `decode` itself. -/
def DecodeIs (pass : {σ : Type} → BWorld σ → Val → Val → Unit → EM σ (Unit ⊕ Unit)) (f : FnFile) : Prop :=
  ∀ (σ : Type) (W : BWorld σ) (fuel : Nat) (input output : Val) (s : σ),
    DecodePassSteps W input output s (pass W input output () s) ∧
    WhileThen (pass W input output) fuel () s (f W fuel input output s) (Ends (f W fuel input output s))

theorem decode_unique {pass : {σ : Type} → BWorld σ → Val → Val → Unit → EM σ (Unit ⊕ Unit)} {f : FnFile}
    (h : DecodeIs pass f) (W : BWorld σ) (fuel : Nat) (i o : Val) (s : σ) :
    pass W i o () s = decodePass W i o () s ∧ f W fuel i o s = decodeE W fuel i o s := by
  have h2 : pass W i o = decodePass W i o := by
    funext u s; exact (decodePassSteps_iff ..).1 (h σ W fuel i o s).1
  refine ⟨by rw [h2], ?_⟩
  have : WhileThen (pass W i o) fuel () s (f W fuel i o s) (Ends (f W fuel i o s)) := (h σ W fuel i o s).2
  rw [h2] at this
  exact (ends_iff _ _).1 ((while_iff ..).2 this)

def DecodeBody : Prop := DecodeIs decodePass decodeE
theorem decodeBody_proven : DecodeBody := fun _ _ _ _ _ _ =>
  ⟨(decodePassSteps_iff ..).2 rfl, (while_iff ..).1 ((ends_iff _ _).2 rfl)⟩

end

end PyLean.TextLibs.Base64
