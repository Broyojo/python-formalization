import PyLean.TextLibs.Base64Spec
import PyLean.TextLibs.BinasciiB64b
import PyLean.TextLibs.BinasciiB64e
import PyLean.TextLibs.BinasciiB32d
import PyLean.TextLibs.BinasciiB85h
import PyLean.TextLibs.BinasciiB85e
import PyLean.TextLibs.BinasciiA85b
import PyLean.TextLibs.BinasciiA85c
import PyLean.TextLibs.BinasciiEq3

/-!
What the functions of `Lib/base64.py` give, in every world: the exact bytes, or the exception with its text, for every
option. The bodies of Base64Eff.lean are composed with the exact and option laws of the C codecs.

An encoder takes any object that exports a buffer; a decoder is stated on `bytes` and on ASCII `str` (`TextArg`); options
are values of the exact built-in types. The remaining arguments (an object with its own `__buffer__`, `__bool__`,
`__index__`, ...) are in the statements of Base64Spec.lean.
-/

namespace PyLean.TextLibs.Base64

open PyLean PyLean.TextLibs.Binascii
open PyLean.CoreLibs.Functools.Eff (EM Ref raise tryE lift bind_run pure_run raise_run ite_run tryE_run lift_run)

variable {σ : Type}

/-! ### Arguments -/

/-- The option is left out or a value of an exact built-in type. -/
def Ex (o : Option Val) : Prop := ∀ v, o = some v → v.exact = true

/-- Its truth, with the default `d`. -/
def tv (o : Option Val) (d : Bool) : Bool := (o.map Val.truthV).getD d

/-- `wrapcol` is left out (0) or the `int` or `bool` `n`. -/
def IntArg (o : Option Val) (n : Int) : Prop := (o.getD (.int 0)).intV = some n

/-- `ignorechars` is left out (with the default `d`) or a `bytes`. -/
def BytesArg (o : Option Val) (d g : List Nat) : Prop := o.getD (.bytes d) = .bytes g

/-- Text for a decoder: the `bytes` `l`, or the `str` of the ASCII characters `l`. -/
def TextArg (v : Val) (l : List Nat) : Prop := v = .bytes l ∨ (v = .str l ∧ l.all (· < 128) = true)

/-- The buffer of `v` is taken; its exception is the outcome, and otherwise the outcome is `f` of its bytes. -/
def onData (W : BWorld σ) (v : Val) (s : σ) (f : List Nat → Py (List Nat)) : Py (List Nat) × σ :=
  match W.buffer v s with
  | (.error e, s1) => (.error e, s1)
  | (.ok h, s1) => (f (W.rd h s1), s1)

/-- What a buffer shows are bytes: an invariant of every buffer. -/
def ByteData (W : BWorld σ) (v : Val) (s : σ) : Prop := ∀ h s1, W.buffer v s = (.ok h, s1) → ∀ x ∈ W.rd h s1, x < 256

def notBytes (v : Val) : PyExc := .typeError s!"a bytes-like object is required, not '{v.tname}'"

/-! ### Exact outputs -/

/-- The refusals of a `size_t` `wrapcol`, then the output. -/
def wcap (n : Int) (out : Nat → List Nat) : Py (List Nat) :=
  if n < 0 then .error (.valueError "Cannot convert negative int")
  else if n ≥ 2 ^ 64 then .error (.overflowError "Python int too large for C size_t")
  else .ok (out n.toNat)

/-- Base64 of `d` in the alphabet `a`, padding dropped unless `p`, lines of `w` rounded down to a multiple of 4. -/
def enc64 (a d : List Nat) (p : Bool) (w : Nat) : List Nat :=
  let s := ((b2aBase64 d false).filter (fun c => p || c != 61)).map (trAlpha a)
  let w' := if w = 0 then 0 else if w < 4 then 4 else w / 4 * 4
  if w' = 0 then s else wraplinesC s w'

def enc32 (a d : List Nat) (p : Bool) (w : Nat) : List Nat :=
  let s := ((b2a32Core b32Alpha d true 0).filter (fun c => p || c != 61)).map (tr32 a)
  if w ≠ 0 ∧ !s.isEmpty then wraplinesC s (if w < 8 then 8 else w / 8 * 8) else s

def encB85 (a d : List Nat) (pad : Bool) (w : Nat) : List Nat :=
  let s := (b2aB85Core b85Alpha (d ++ zeros85 d pad) false 0).map (tr85 a)
  if w ≠ 0 ∧ !s.isEmpty then wraplinesC s (if w < 5 then 5 else w / 5 * 5) else s

theorem b2aB64_val (d : List Nat) (hd : ∀ x ∈ d, x < 256) (p : Bool) (w : Nat) (hw : w < 2 ^ 64) (a : Option (List Nat))
    (ha : ∀ b, a = some b → b.length = 64) :
    b2aB64 (.bytes d) p w false (a.map .bytes) = .ok (enc64 (a.getD b64Alpha) d p w) := by
  rw [b2a64OptionLaw_proven.1 d p w false a hd hw ha]; simp [enc64]

theorem b2aB32_val (d : List Nat) (p : Bool) (w : Nat) (hw : w < 2 ^ 64) (a : Option (List Nat))
    (ha : ∀ b, a = some b → b.length = 32) :
    b2aB32 (.bytes d) p w (a.map .bytes) = .ok (enc32 (a.getD b32Alpha) d p w) := by
  rw [b2a32OptionLaw_proven.1 d p w a hw ha]
  have : b2aB32 (.bytes d) true 0 none = .ok (b2a32Core b32Alpha d true 0) := by
    simp [b2aB32, bufData, sizeT, bufOpt, encTable, bind, Except.bind, pure, Except.pure]
  rw [this]; rfl

theorem b2aB85_val (d : List Nat) (p : Bool) (w : Nat) (hw : w < 2 ^ 64) (a : Option (List Nat))
    (ha : ∀ b, a = some b → b.length = 85) :
    b2aB85 (.bytes d) p w (a.map .bytes) = .ok (encB85 (a.getD b85Alpha) d p w) := by
  rw [b2a85OptionLaw_proven.1 d p w a hw ha]
  have : ∀ d, b2aB85 (.bytes d) false 0 none = .ok (b2aB85Core b85Alpha d false 0) := by
    intro d; simp [b2aB85, bufData, sizeT, bufOpt, encTable, bind, Except.bind, pure, Except.pure]
  rw [this]; rfl

/-! ### The converters on ordinary values -/

variable (W : BWorld σ)

theorem truthE (o : Option Val) (d : Bool) (h : Ex o) (s : σ) :
    W.truth (o.getD (.bool d)) s = (.ok (tv o d), s) := by
  cases o with
  | none => simp [tv, W.truth_v (.bool d) s rfl, Val.truthV]
  | some v => simp [tv, W.truth_v v s (h v rfl)]

theorem optE_some {α : Type} (f : Val → EM σ α) (v : Val) (s : σ) :
    optE f (some v) s = match f v s with | (.ok a, s1) => (.ok (some a), s1) | (.error e, s1) => (.error e, s1) := by
  simp only [optE, bind_run]
  rcases f v s with ⟨_ | _, _⟩ <;> rfl

theorem sizeE_run (v : Val) (n : Int) (h : v.intV = some n) (s : σ) : sizeE W v s = (sizeT n, s) := by
  simp only [sizeE, bind_run, W.index_int v n s h, lift_run]

theorem asciiBuf_text (v : Val) (l : List Nat) (h : TextArg v l) (s : σ) : asciiBuf W v s = (.ok (.fixed l), s) := by
  rcases h with rfl | ⟨rfl, h⟩
  · simp only [asciiBuf, W.strData_v (.bytes l) rfl rfl, tryE_run, W.buffer_bytes]
  · simp only [asciiBuf, W.strData_str, h, if_true]; rfl

theorem asciiBuf_uni (l : List Nat) (h : l.all (· < 128) = false) (s : σ) :
    asciiBuf W (.str l) s = (.error (.valueError nonAscii), s) := by
  simp only [asciiBuf, W.strData_str, h]; rfl

theorem asciiBuf_other (v : Val) (h : v.exact = true) (hs : v.isStrV = false) (hb : v.isBytesV = false) (s : σ) :
    asciiBuf W v s = (.error (.typeError s!"argument should be bytes, buffer or ASCII string, not '{v.tname}'"), s) := by
  simp only [asciiBuf, W.strData_v v h hs, tryE_run, W.buffer_v v s h hb, if_true, raise_run, W.tpName_v 100 v (by omega) h]

theorem from_text (v : Val) (l : List Nat) (h : TextArg v l) (s : σ) : bytesFromDecode W v s = (.ok (.bytes l), s) := by
  rcases h with rfl | ⟨rfl, h⟩
  · simp [bytesFromDecode, bind_run, W.isStr_v (.bytes l) s rfl, W.isBin_v (.bytes l) s rfl, Val.isStrV, Val.isBytesV, pure_run]
  · simp only [bytesFromDecode, bind_run, W.isStr_v (.str l) s rfl, Val.isStrV, if_true, tryE_run, W.encode_str, h]

theorem from_uni (l : List Nat) (h : l.all (· < 128) = false) (s : σ) :
    bytesFromDecode W (.str l) s = (.error (.valueError nonAscii), s) := by
  simp [bytesFromDecode, bind_run, W.isStr_v (.str l) s rfl, Val.isStrV, tryE_run, W.encode_str, h, W.encode_isEncode, raise_run]

/-- The refusal of an object that is neither text nor a buffer. -/
def notText (v : Val) : PyExc :=
  .typeError s!"argument should be a bytes-like object or ASCII string, not {txt (UnicodeObj.unicodeRepr (cps v.tname))}"

theorem from_other (v : Val) (h : v.exact = true) (hs : v.isStrV = false) (hb : v.isBytesV = false) (s : σ) :
    bytesFromDecode W v s = (.error (notText v), s) := by
  simp [bytesFromDecode, bind_run, W.isStr_v _ s h, W.isBin_v _ s h, hs, hb, tryE_run, W.tobytes_v v s h hb, W.type_isType,
    W.className_v v s h, raise_run, notText]

/-! ### The C wrappers on ordinary options -/

theorem enc_shape (v : Val) (s : σ) (f : List Nat → Nat → Py (List Nat)) (n : Int) (out : List Nat → Nat → List Nat)
    (hb : ByteData W v s) (hf : ∀ d w, (∀ x ∈ d, x < 256) → w < 2 ^ 64 → f d w = .ok (out d w)) :
    (match W.buffer v s with
      | (.error e, s1) => (.error e, s1)
      | (.ok h, s1) => (match sizeT n with
        | .error e => (.error e, s1)
        | .ok w => (f (W.rd h s1) w, s1) : Py (List Nat) × σ)) = onData W v s fun d => wcap n (out d) := by
  unfold onData
  rcases hx : W.buffer v s with ⟨e | h, s1⟩
  · rfl
  · dsimp only
    unfold sizeT wcap
    by_cases h1 : n < 0
    · simp only [if_pos h1]
    · by_cases h2 : n ≥ 2 ^ 64
      · simp only [if_neg h1, if_pos h2]
      · simp only [if_neg h1, if_neg h2]
        rw [hf _ _ (hb h s1 hx) (by omega)]

theorem b2a64_law (v : Val) (s : σ) (p w : Option Val) (n : Int) (a : Option (List Nat)) (hp : Ex p) (hw : IntArg w n)
    (ha : ∀ b, a = some b → b.length = 64) (hb : ByteData W v s) :
    b2aBase64E W v (some (p.getD (.bool true))) (some (w.getD (.int 0))) (some (.bool false)) (a.map .bytes) s =
      onData W v s fun d => wcap n (enc64 (a.getD b64Alpha) d (tv p true)) := by
  rw [← enc_shape W v s (fun d w => b2aB64 (.bytes d) (tv p true) w false (a.map .bytes)) n
    (enc64 (a.getD b64Alpha) · (tv p true)) hb (fun d w hd h => b2aB64_val d hd _ w h a ha)]
  simp only [b2aBase64E, bind_run]
  rcases W.buffer v s with ⟨e | h, s1⟩
  · rfl
  · simp only [optE_some, truthE W p true hp, sizeE_run W _ n hw]
    cases sizeT n with
    | error e => rfl
    | ok w =>
      simp only [W.truth_v (.bool false) _ rfl]
      cases a with
      | none => rfl
      | some b => simp only [Option.map_some, optE_some, W.buffer_bytes]; rfl

theorem b2a32_law (v : Val) (s : σ) (p w : Option Val) (n : Int) (a : Option (List Nat)) (hp : Ex p) (hw : IntArg w n)
    (ha : ∀ b, a = some b → b.length = 32) (hb : ByteData W v s) :
    b2aBase32E W v (some (p.getD (.bool true))) (some (w.getD (.int 0))) (a.map .bytes) s =
      onData W v s fun d => wcap n (enc32 (a.getD b32Alpha) d (tv p true)) := by
  rw [← enc_shape W v s (fun d w => b2aB32 (.bytes d) (tv p true) w (a.map .bytes)) n
    (enc32 (a.getD b32Alpha) · (tv p true)) hb (fun d w _ h => b2aB32_val d _ w h a ha)]
  simp only [b2aBase32E, bind_run]
  rcases W.buffer v s with ⟨e | h, s1⟩
  · rfl
  · simp only [optE_some, truthE W p true hp, sizeE_run W _ n hw]
    cases sizeT n with
    | error e => rfl
    | ok w =>
      cases a with
      | none => rfl
      | some b => simp only [Option.map_some, optE_some, W.buffer_bytes]; rfl

theorem b2a85_law (v : Val) (s : σ) (p w : Option Val) (n : Int) (a : Option (List Nat)) (hp : Ex p) (hw : IntArg w n)
    (ha : ∀ b, a = some b → b.length = 85) (hb : ByteData W v s) :
    b2aBase85E W v (some (p.getD (.bool false))) (some (w.getD (.int 0))) (a.map .bytes) s =
      onData W v s fun d => wcap n (encB85 (a.getD b85Alpha) d (tv p false)) := by
  rw [← enc_shape W v s (fun d w => b2aB85 (.bytes d) (tv p false) w (a.map .bytes)) n
    (encB85 (a.getD b85Alpha) · (tv p false)) hb (fun d w _ h => b2aB85_val d _ w h a ha)]
  simp only [b2aBase85E, bind_run]
  rcases W.buffer v s with ⟨e | h, s1⟩
  · rfl
  · simp only [optE_some, truthE W p false hp, sizeE_run W _ n hw]
    cases sizeT n with
    | error e => rfl
    | ok w =>
      cases a with
      | none => rfl
      | some b => simp only [Option.map_some, optE_some, W.buffer_bytes]; rfl

/-- A `str` or another value that is no buffer is refused before anything else is looked at. -/
theorem enc_refuse (v : Val) (s : σ) (h : v.exact = true) (hb : v.isBytesV = false) :
    (∀ p w n a, b2aBase64E W v p w n a s = (.error (notBytes v), s)) ∧
    (∀ p w a, b2aBase32E W v p w a s = (.error (notBytes v), s)) ∧
    (∀ p w a, b2aBase85E W v p w a s = (.error (notBytes v), s)) ∧
    (∀ f w p a, b2aAscii85E W v f w p a s = (.error (notBytes v), s)) ∧
    ∀ k, hexlifyE W v k s = (.error (notBytes v), s) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
    simp only [b2aBase64E, b2aBase32E, b2aBase85E, b2aAscii85E, hexlifyE, bind_run, W.buffer_v v s h hb, notBytes]

/-! ### The encoders -/

def B64encodeLaw : Prop :=
  ∀ (σ : Type) (W : BWorld σ) (v : Val) (s : σ) (p w : Option Val) (n : Int), Ex p → IntArg w n → ByteData W v s →
    -- no altchars
    (∀ a, a = none ∨ a = some .none →
      b64encodeE W v a p w s = onData W v s fun d => wcap n (enc64 b64Alpha d (tv p true))) ∧
    -- altchars, of length 2 and of another length, which is refused before the data is looked at
    (∀ x y, b64encodeE W v (some (.bytes [x, y])) p w s =
      onData W v s fun d => wcap n (enc64 (b64Alpha.take 62 ++ [x, y]) d (tv p true))) ∧
    (∀ a, a.length ≠ 2 → b64encodeE W v (some (.bytes a)) p w s =
      (.error (.valueError ("invalid altchars: " ++ txt (Path.bytesReprNt a))), s)) ∧
    -- a `str` or an `int` as altchars
    (∀ x y, b64encodeE W v (some (.str [x, y])) p w s = (.error (.typeError "can't concat str to bytes"), s)) ∧
    (∀ a, a.length ≠ 2 → b64encodeE W v (some (.str a)) p w s =
      (.error (.valueError ("invalid altchars: " ++ txt (UnicodeObj.unicodeRepr a))), s)) ∧
    (∀ m, b64encodeE W v (some (.int m)) p w s = (.error (.typeError "object of type 'int' has no len()"), s)) ∧
    -- data that is no buffer
    (v.exact = true → v.isBytesV = false → b64encodeE W v none p w s = (.error (notBytes v), s))

theorem b64encodeLaw_proven : B64encodeLaw := by
  intro σ W v s p w n hp hw hb
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    have := b2a64_law W v s p w n none hp hw (by simp) hb
    rcases ha with rfl | rfl <;> simpa [b64encodeE] using this
  · intro x y
    have := b2a64_law W v s p w n (some (b64Alpha.take 62 ++ [x, y])) hp hw (by intro b h; cases h; rfl) hb
    simpa [b64encodeE, bind_run, W.len_bytes, W.cat_bytes] using this
  · intro a ha
    have : ¬((a.length : Int) = 2) := by omega
    simp [b64encodeE, bind_run, W.len_bytes, badAltchars, W.repr_bytes, raise_run, this]; rfl
  · intro x y
    simp [b64encodeE, bind_run, W.len_str, W.cat_str]
  · intro a ha
    have : ¬((a.length : Int) = 2) := by omega
    simp [b64encodeE, bind_run, W.len_str, badAltchars, W.repr_str, raise_run, this]; rfl
  · intro m
    simp [b64encodeE, bind_run, W.len_int]
  · intro h h'
    simpa [b64encodeE] using (enc_refuse W v s h h').1 _ _ _ _

def StandardB64encodeLaw : Prop :=
  ∀ (σ : Type) (W : BWorld σ) (v : Val) (s : σ), ByteData W v s →
    (standardB64encodeE W v s = onData W v s fun d => .ok (b2aBase64 d false)) ∧
    (v.exact = true → v.isBytesV = false → standardB64encodeE W v s = (.error (notBytes v), s))

theorem standardB64encodeLaw_proven : StandardB64encodeLaw := by
  intro σ W v s hb
  refine ⟨?_, fun h h' => by simpa [standardB64encodeE, b64encodeE] using (enc_refuse W v s h h').1 _ _ _ _⟩
  have h1 : standardB64encodeE W v s = _ := (b64encodeLaw_proven σ W v s none none 0 (by simp [Ex]) rfl hb).1 none (Or.inl rfl)
  rw [h1]
  unfold onData
  rcases hx : W.buffer v s with ⟨e | h, s1⟩
  · rfl
  · have h2 := b2aB64_val (W.rd h s1) (hb h s1 hx) true 0 (by omega) none (by simp)
    have h3 := b2aB64_eq (W.rd h s1) (hb h s1 hx) false
    have h4 : enc64 b64Alpha (W.rd h s1) true 0 = b2aBase64 (W.rd h s1) false := by
      have := h2.symm.trans h3
      simpa using this
    simp [wcap, tv, h4]

def UrlsafeB64encodeLaw : Prop :=
  ∀ (σ : Type) (W : BWorld σ) (v : Val) (s : σ) (p : Option Val), Ex p → ByteData W v s →
    (urlsafeB64encodeE W v p s = onData W v s fun d => .ok (enc64 urlAlpha d (tv p true) 0)) ∧
    (∀ d q, ∀ x ∈ enc64 urlAlpha d q 0, x ≠ 43 ∧ x ≠ 47) ∧
    (v.exact = true → v.isBytesV = false → urlsafeB64encodeE W v p s = (.error (notBytes v), s))

theorem trUrl (c : Nat) : trAlpha urlAlpha c ≠ 43 ∧ trAlpha urlAlpha c ≠ 47 := by
  unfold trAlpha
  split
  · rename_i h
    have : ∀ c ∈ b64Alpha, urlAlpha.getD (b64Alpha.idxOf c) 0 ≠ 43 ∧ urlAlpha.getD (b64Alpha.idxOf c) 0 ≠ 47 := by
      decide +kernel
    exact this c h
  · rename_i h
    refine ⟨?_, ?_⟩ <;> rintro rfl <;> exact h (by decide +kernel)

theorem urlsafeB64encodeLaw_proven : UrlsafeB64encodeLaw := by
  intro σ W v s p hp hb
  refine ⟨?_, ?_, fun h h' => (enc_refuse W v s h h').1 _ _ _ _⟩
  · have hv : ∀ d, (∀ x ∈ d, x < 256) → b2aB64 (.bytes d) (tv p true) 0 false (some (.bytes urlAlpha)) =
        .ok (enc64 urlAlpha d (tv p true) 0) := fun d hd =>
      b2aB64_val d hd (tv p true) 0 (by omega) (some urlAlpha) (by intro b h; cases h; decide +kernel)
    simp only [urlsafeB64encodeE, b2aBase64E, onData, bind_run]
    rcases hx : W.buffer v s with ⟨e | h, s1⟩
    · rfl
    · simp only [optE_some, truthE W p true hp, W.truth_v (.bool false) _ rfl, W.buffer_bytes]
      have := hv _ (hb h s1 hx)
      simpa [optE, pure_run, now, BWorld.rd, Val.truthV] using this
  · intro d q x hx
    simp only [enc64, if_true, List.mem_map] at hx
    obtain ⟨c, _, rfl⟩ := hx
    exact trUrl c

def B32encodeLaw : Prop :=
  ∀ (σ : Type) (W : BWorld σ) (v : Val) (s : σ) (p w : Option Val) (n : Int), Ex p → IntArg w n → ByteData W v s →
    (b32encodeE W v p w s = onData W v s fun d => wcap n (enc32 b32Alpha d (tv p true))) ∧
    (v.exact = true → v.isBytesV = false → b32encodeE W v p w s = (.error (notBytes v), s))

theorem b32encodeLaw_proven : B32encodeLaw := fun _ W v s p w n hp hw hb =>
  ⟨b2a32_law W v s p w n none hp hw (by simp) hb, fun h h' => (enc_refuse W v s h h').2.1 _ _ _⟩

def B32hexencodeLaw : Prop :=
  ∀ (σ : Type) (W : BWorld σ) (v : Val) (s : σ) (p w : Option Val) (n : Int), Ex p → IntArg w n → ByteData W v s →
    (b32hexencodeE W v p w s = onData W v s fun d => wcap n (enc32 b32hexAlpha d (tv p true))) ∧
    (v.exact = true → v.isBytesV = false → b32hexencodeE W v p w s = (.error (notBytes v), s))

theorem b32hexencodeLaw_proven : B32hexencodeLaw := fun _ W v s p w n hp hw hb =>
  ⟨b2a32_law W v s p w n (some b32hexAlpha) hp hw (by intro b h; cases h; decide) hb,
    fun h h' => (enc_refuse W v s h h').2.1 _ _ _⟩

def B85encodeLaw : Prop :=
  ∀ (σ : Type) (W : BWorld σ) (v : Val) (s : σ) (p w : Option Val) (n : Int), Ex p → IntArg w n → ByteData W v s →
    (b85encodeE W v p w s = onData W v s fun d => wcap n (encB85 b85Alpha d (tv p false))) ∧
    (v.exact = true → v.isBytesV = false → b85encodeE W v p w s = (.error (notBytes v), s))

theorem b85encodeLaw_proven : B85encodeLaw := fun _ W v s p w n hp hw hb =>
  ⟨b2a85_law W v s p w n none hp hw (by simp) hb, fun h h' => (enc_refuse W v s h h').2.2.1 _ _ _⟩

def Z85encodeLaw : Prop :=
  ∀ (σ : Type) (W : BWorld σ) (v : Val) (s : σ) (p w : Option Val) (n : Int), Ex p → IntArg w n → ByteData W v s →
    (z85encodeE W v p w s = onData W v s fun d => wcap n (encB85 z85Alpha d (tv p false))) ∧
    (v.exact = true → v.isBytesV = false → z85encodeE W v p w s = (.error (notBytes v), s))

theorem z85encodeLaw_proven : Z85encodeLaw := fun _ W v s p w n hp hw hb =>
  ⟨b2a85_law W v s p w n (some z85Alpha) hp hw (by intro b h; cases h; decide) hb,
    fun h h' => (enc_refuse W v s h h').2.2.1 _ _ _⟩

def A85encodeLaw : Prop :=
  ∀ (σ : Type) (W : BWorld σ) (v : Val) (s : σ) (fs w pad adobe : Option Val) (n : Int),
    Ex fs → IntArg w n → Ex pad → Ex adobe → ByteData W v s →
    (a85encodeE W v fs w pad adobe s =
      onData W v s fun d => wcap n fun w => a85encode d (tv fs false) w (tv pad false) (tv adobe false)) ∧
    (v.exact = true → v.isBytesV = false → a85encodeE W v fs w pad adobe s = (.error (notBytes v), s))

theorem a85encodeLaw_proven : A85encodeLaw := by
  intro σ W v s fs w pad adobe n hf hw hp ha hb
  refine ⟨?_, fun h h' => (enc_refuse W v s h h').2.2.2.1 _ _ _ _⟩
  rw [← enc_shape W v s (fun d w => b2aA85 (.bytes d) (tv fs false) w (tv pad false) (tv adobe false)) n
    (fun d w => a85encode d (tv fs false) w (tv pad false) (tv adobe false)) hb (fun d w hd h => by
      rw [a85EncExact_proven d _ w _ _ hd, if_neg (by omega), if_neg (by omega)])]
  simp only [a85encodeE, b2aAscii85E, bind_run]
  rcases W.buffer v s with ⟨e | h, s1⟩
  · rfl
  · simp only [optE_some, truthE W fs false hf, sizeE_run W _ n hw]
    cases sizeT n with
    | error e => rfl
    | ok w => simp only [truthE W pad false hp, truthE W adobe false ha]; rfl

/-- `k` bytes a line, counted from the left. -/
def hexLines (k : Nat) (d : List Nat) : List Nat :=
  if k ≥ d.length then b2aHex d else hexLeft 10 k ((d.length - 1) / k) d

/-- `wrapcol` 1 counts as 2; a line holds `wrapcol // 2` bytes; the sign is checked before the data is looked at, the
`Py_ssize_t` range after. -/
def B16encodeLaw : Prop :=
  ∀ (σ : Type) (W : BWorld σ) (v : Val) (s : σ) (w : Option Val) (n : Int), IntArg w n →
    (n = 0 → b16encodeE W v w s = onData W v s fun d => .ok (upper (b2aHex d))) ∧
    (n < 0 → b16encodeE W v w s = (.error (.valueError "Negative wrapcol"), s)) ∧
    (0 < n → b16encodeE W v w s = onData W v s fun d =>
      if max n 2 / 2 > 2 ^ 63 then .error (.overflowError "Python int too large to convert to C ssize_t")
      else .ok (upper (hexLines (max n 2 / 2).toNat d))) ∧
    (0 ≤ n → v.exact = true → v.isBytesV = false → b16encodeE W v w s = (.error (notBytes v), s))

theorem intV_exact (v : Val) (n : Int) (h : v.intV = some n) : v.exact = true ∧ v.truthV = decide (n ≠ 0) := by
  cases v <;> simp [Val.intV, Val.exact, Val.truthV] at h ⊢
  · rename_i b; cases b <;> simp at h <;> subst h <;> decide
  · subst h; by_cases h : (‹Int›) = 0 <;> simp [h]

theorem b16_pos (W : BWorld σ) (v : Val) (s : σ) (w : Option Val) (n : Int) (hw : IntArg w n) (h : 0 < n) :
    b16encodeE W v w s = (hexlifyE W v (some (.int (-(max n 2 / 2)))) >>= fun r => pure (upper r)) s := by
  obtain ⟨h1, h2⟩ := intV_exact _ n hw
  have hn : ¬ n = 0 := by omega
  have hh : W.half (if n < 2 then .int 2 else w.getD (.int 0)) s = (.ok (.int (max n 2 / 2)), s) := by
    split
    · rw [W.half_v _ 2 s rfl, show max n 2 = 2 by omega]
    · rw [W.half_v _ n s hw, show max n 2 = n by omega]
  simp [b16encodeE, bind_run, W.truth_v _ s h1, h2, hn, W.lt_v _ n _ s hw, show ¬ n < 0 by omega, hh, W.neg_int]

theorem b16encodeLaw_proven : B16encodeLaw := by
  intro σ W v s w n hw
  obtain ⟨h1, h2⟩ := intV_exact _ n hw
  have z : n = 0 → b16encodeE W v w s = (hexlifyE W v none >>= fun r => pure (upper r)) s := by
    rintro rfl
    simp [b16encodeE, bind_run, W.truth_v _ s h1, h2]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h he hb => ?_⟩
  · rw [z h]
    simp only [hexlifyE, onData, bind_run]
    rcases W.buffer v s with ⟨e | h, s1⟩ <;> rfl
  · have hn : ¬ n = 0 := by omega
    simp [b16encodeE, bind_run, W.truth_v _ s h1, h2, hn, W.lt_v _ n _ s hw, h, raise_run]
  · rw [b16_pos W v s w n hw h]
    simp only [hexlifyE, onData, bind_run]
    rcases W.buffer v s with ⟨e | h, s1⟩
    · rfl
    · simp only [optE_some, ssizeE, bind_run, W.index_int (.int _) _ s1 rfl, ite_run, raise_run, pure_run]
      by_cases hk : max n 2 / 2 > 2 ^ 63
      · rw [if_pos (by omega)]; simp only [if_pos hk]
      · rw [if_neg (by omega)]
        have e1 : (-(max n 2 / 2)).natAbs = (max n 2 / 2).toNat := by omega
        have e2 : ¬ -(max n 2 / 2) = 0 := by omega
        have e3 : -(max n 2 / 2) < 0 := by omega
        have : strhexBytes (W.rd h s1) (.bytes [10]) (-(max n 2 / 2)) =
            .ok (hexLines (max n 2 / 2).toNat (W.rd h s1)) := by
          simp only [strhexBytes, strhexSep, bind, Except.bind, pure, Except.pure, e1, e2, e3, false_or, if_true, hexLines]
          split <;> rfl
        simp only [now, this, if_neg hk]
  · by_cases h0 : n = 0
    · rw [z h0, bind_run, (enc_refuse W v s he hb).2.2.2.2]
    · rw [b16_pos W v s w n hw (by omega), bind_run, (enc_refuse W v s he hb).2.2.2.2]

/-! ### The type checks -/

def BytesFromDecodeLaw : Prop :=
  ∀ (σ : Type) (W : BWorld σ) (v : Val) (s : σ),
    (∀ l, TextArg v l → bytesFromDecode W v s = (.ok (.bytes l), s)) ∧
    (∀ l, l.all (· < 128) = false →
      bytesFromDecode W (.str l) s = (.error (.valueError "string argument should contain only ASCII characters"), s)) ∧
    (v.exact = true → v.isStrV = false → v.isBytesV = false → bytesFromDecode W v s = (.error (notText v), s)) ∧
    -- any other object: a `bytearray` is returned itself, and a buffer is copied
    (∀ s1 s2, W.isStr v s = (.ok false, s1) → W.isBin v s1 = (.ok true, s2) → bytesFromDecode W v s = (.ok v, s2)) ∧
    (∀ s1 s2 b s3, W.isStr v s = (.ok false, s1) → W.isBin v s1 = (.ok false, s2) → W.tobytes v s2 = (.ok b, s3) →
      bytesFromDecode W v s = (.ok (.bytes b), s3)) ∧
    -- only a `TypeError` of the conversion is replaced
    (∀ s1 s2 e s3, W.isStr v s = (.ok false, s1) → W.isBin v s1 = (.ok false, s2) → W.tobytes v s2 = (.error e, s3) →
      (W.isTypeErr e = false → bytesFromDecode W v s = (.error e, s3)) ∧
      (∀ n s4, W.isTypeErr e = true → W.className v s3 = (.ok n, s4) → bytesFromDecode W v s = (.error (.typeError
        ("argument should be a bytes-like object or ASCII string, not " ++ txt (UnicodeObj.unicodeRepr n))), s4)))

theorem bytesFromDecodeLaw_proven : BytesFromDecodeLaw := by
  intro σ W v s
  refine ⟨fun l h => from_text W v l h s, fun l h => from_uni W l h s, fun h h1 h2 => from_other W v h h1 h2 s, ?_, ?_, ?_⟩
  · intro s1 s2 h1 h2; simp [bytesFromDecode, bind_run, h1, h2, pure_run]
  · intro s1 s2 b s3 h1 h2 h3; simp [bytesFromDecode, bind_run, h1, h2, tryE_run, h3, pure_run]
  · intro s1 s2 e s3 h1 h2 h3
    refine ⟨fun h => ?_, fun n s4 h h4 => ?_⟩
    · simp [bytesFromDecode, bind_run, h1, h2, tryE_run, h3, h]
    · simp [bytesFromDecode, bind_run, h1, h2, tryE_run, h3, h, h4, raise_run]; rfl

def oneByte (f : List Nat) : Prop := f = [99] ∨ f = [98] ∨ f = [66]

/-- `_input_type_check`: the format comes before the dimensions. -/
def InputTypeCheckLaw : Prop :=
  ∀ (σ : Type) (W : BWorld σ) (v : Val) (s : σ),
    (∀ b, inputTypeCheckE W (.bytes b) s = (.ok (), s)) ∧
    (v.exact = true → v.isBytesV = false → inputTypeCheckE W v s =
      (.error (.typeError ("expected bytes-like object, not " ++ txt (cps v.tname))), s)) ∧
    (∀ e s1, W.view v s = (.error e, s1) →
      (W.isTypeErr e = false → inputTypeCheckE W v s = (.error e, s1)) ∧
      (∀ n s2, W.isTypeErr e = true → W.className v s1 = (.ok n, s2) →
        inputTypeCheckE W v s = (.error (.typeError ("expected bytes-like object, not " ++ txt n)), s2))) ∧
    (∀ f d s1, W.view v s = (.ok (f, d), s1) →
      (oneByte f → d = 1 → inputTypeCheckE W v s = (.ok (), s1)) ∧
      (∀ n s2, W.className v s1 = (.ok n, s2) →
        (¬oneByte f → inputTypeCheckE W v s = (.error (.typeError
          ("expected single byte elements, not " ++ txt (UnicodeObj.unicodeRepr f) ++ " from " ++ txt n)), s2)) ∧
        (oneByte f → d ≠ 1 → inputTypeCheckE W v s = (.error (.typeError
          ("expected 1-D data, not " ++ toString d ++ "-D data from " ++ txt n)), s2))))

theorem inputTypeCheckLaw_proven : InputTypeCheckLaw := by
  intro σ W v s
  refine ⟨fun b => ?_, fun h h' => ?_, fun e s1 h1 => ⟨fun h => ?_, fun n s2 h h2 => ?_⟩, fun f d s1 h1 => ⟨fun h hd => ?_, fun n s2 h2 =>
    ⟨fun h => ?_, fun h hd => ?_⟩⟩⟩
  · simp [inputTypeCheckE, bind_run, tryE_run, W.view_bytes, pure_run]
  · simp [inputTypeCheckE, bind_run, tryE_run, W.view_v v s h h', W.type_isType, W.className_v v s h, raise_run]; rfl
  · simp [inputTypeCheckE, bind_run, tryE_run, h1, h]
  · simp [inputTypeCheckE, bind_run, tryE_run, h1, h, h2, raise_run]; rfl
  · have h' : f ∈ [[99], [98], [66]] := by simpa [oneByte] using h
    simp only [inputTypeCheckE, bind_run, tryE_run, h1, h', hd, not_true_eq_false, if_false, ne_eq, pure_run]
  · have h' : ¬ f ∈ [[99], [98], [66]] := by simpa [oneByte] using h
    simp only [inputTypeCheckE, bind_run, tryE_run, h1, h', not_false_eq_true, if_true, h2, raise_run]; rfl
  · have h' : f ∈ [[99], [98], [66]] := by simpa [oneByte] using h
    simp only [inputTypeCheckE, bind_run, tryE_run, h1, h', hd, not_true_eq_false, if_false, ne_eq, not_false_eq_true, if_true,
      h2, raise_run]; rfl

/-! ### The decoders -/

/-- The refusals of the data shared by the decoders that convert it first. -/
def Refuses (f : Val → Py (List Nat) × σ) (s : σ) : Prop :=
  (∀ l, l.all (· < 128) = false →
    f (.str l) = (.error (.valueError "string argument should contain only ASCII characters"), s)) ∧
  ∀ v, v.exact = true → v.isStrV = false → v.isBytesV = false → f v = (.error (notText v), s)

/-- Those of a C decoder. -/
def RefusesC (f : Val → Py (List Nat) × σ) (s : σ) : Prop :=
  (∀ l, l.all (· < 128) = false →
    f (.str l) = (.error (.valueError "string argument should contain only ASCII characters"), s)) ∧
  ∀ v, v.exact = true → v.isStrV = false → v.isBytesV = false →
    f v = (.error (.typeError s!"argument should be bytes, buffer or ASCII string, not '{v.tname}'"), s)

/-- What `a2b_base64` gives for `l`, with `strict_mode`, `ignorechars` and `canonical` given. -/
def dec64 (a : List Nat) (strict padded : Bool) (g : List Nat) (canonical : Bool) (l : List Nat) : Py (List Nat) :=
  spec64 ⟨strict, padded, revT a (some 61), igEff (some strict) (some g)⟩ canonical l

theorem bytes_arg (o : Option Val) (d g : List Nat) (h : BytesArg o d g) (s : σ) :
    W.buffer (o.getD (.bytes d)) s = (.ok (.fixed g), s) := by
  rw [h, W.buffer_bytes]

theorem a2b64_run (v : Val) (l : List Nat) (h : TextArg v l) (s : σ) (m p g c : Val) (gb : List Nat) (a : Option (List Nat))
    (hm : m.exact = true) (hp : p.exact = true) (hc : c.exact = true) (hg : g = .bytes gb)
    (ha : ∀ b, a = some b → b.length = 64) :
    a2bBase64E W v (some m) (some p) (a.map .bytes) (some g) (some c) s =
      (dec64 (a.getD b64Alpha) m.truthV p.truthV gb c.truthV l, s) := by
  subst hg
  have key : ∀ A : AlphaArg, A = (match a with | none => .absent | some b => .bytes b) →
      a2bB64 (.bytes l) (some m.truthV) p.truthV A (some (.bytes gb)) c.truthV =
        dec64 (a.getD b64Alpha) m.truthV p.truthV gb c.truthV l := by
    intro A hA
    have h1 : (alphaChars A).length = 64 := by
      subst hA; cases a with
      | none => rfl
      | some b => exact ha b rfl
    have h2 : alphaChars A = a.getD b64Alpha := by subst hA; cases a <;> rfl
    have := b64Exact_proven l (some m.truthV) p.truthV A (some gb) c.truthV h1
    rw [h2] at this
    exact this
  simp only [a2bBase64E, bind_run, asciiBuf_text W v l h, optE_some, W.truth_v _ _ hm, W.truth_v _ _ hp]
  cases a with
  | none =>
    simp only [Option.map_none, alphaE, pure_run, W.buffer_bytes, W.truth_v _ _ hc, now_run]
    rw [← key .absent rfl]; rfl
  | some b =>
    simp only [Option.map_some, alphaE, W.bytesData_bytes, pure_run, W.buffer_bytes, W.truth_v _ _ hc, now_run]
    rw [← key (.bytes b) rfl]; rfl

theorem getD_exact (o : Option Val) (d : Bool) (h : Ex o) : (o.getD (.bool d)).exact = true ∧
    (o.getD (.bool d)).truthV = tv o d := by
  cases o with
  | none => exact ⟨rfl, rfl⟩
  | some v => exact ⟨h v rfl, rfl⟩

/-- `for b in b'+/'`: the first of the two that `alt` does not cover and `l` holds. -/
def badchar (alt : Option (List Nat)) (l : List Nat) : Option Nat :=
  if !(alt.getD []).contains 43 && l.contains 43 then some 43
  else if !(alt.getD []).contains 47 && l.contains 47 then some 47
  else none

theorem badcharE_run (alt : Option (List Nat)) (l : List Nat) (s : σ) :
    badcharE W (alt.map .bytes) (.bytes l) [43, 47] s = (.ok (badchar alt l), s) := by
  cases alt with
  | none =>
    simp only [badcharE, Option.map_none, optE, bind_run, pure_run, ite_run, W.contains_bytes, badchar]
    cases h1 : l.contains 43 <;> cases h2 : l.contains 47 <;> simp [h1, h2]
  | some a =>
    simp only [badcharE, Option.map_some, optE_some, bind_run, pure_run, ite_run, W.contains_bytes, badchar]
    cases h1 : l.contains 43 <;> cases h2 : l.contains 47 <;> cases h3 : a.contains 43 <;> cases h4 : a.contains 47 <;>
      simp only [h1, h2, h3, h4, Option.some.injEq, Bool.false_eq_true, Bool.true_eq_false, reduceCtorEq, if_true, if_false,
        pure_run, bind_run, ite_run, optE_some, W.contains_bytes, Option.getD_some, Bool.not_true, Bool.not_false, Bool.and_true,
        Bool.and_false, Bool.true_and, Bool.false_and]

/-- A decoding error wins; else the warning is given, whose exception replaces the result. -/
def warned (r : Py (List Nat)) (w : EM σ Unit) (s : σ) : Py (List Nat) × σ :=
  match r with
  | .error e => (.error e, s)
  | .ok b => match w s with
    | (.ok _, s1) => (.ok b, s1)
    | (.error e, s1) => (.error e, s1)

/-- The warning of `b64decode` about the character `b`. -/
def b64Warning (b : Nat) (alt : List Nat) (validate : Bool) : EM σ Unit :=
  if validate then W.warn "DeprecationWarning" ("invalid character " ++ quoted b ++ " in Base64 data with altchars=" ++
    txt (Path.bytesReprNt alt) ++ " and validate=True will be an error in future Python versions") 2
  else W.warn "FutureWarning" ("invalid character " ++ quoted b ++ " in Base64 data with altchars=" ++
    txt (Path.bytesReprNt alt) ++ " and validate=False will be discarded in future Python versions") 2

theorem b64Finish_run (alt : List Nat) (m : Val) (mb : Bool) (hm : m.exact = true) (hb : m.truthV = mb) (r : List Nat)
    (b : Option Nat) (s : σ) :
    b64FinishE W (.bytes alt) m r b s = warned (.ok r) (match b with
      | none => pure ()
      | some b => b64Warning W b alt mb) s := by
  cases b with
  | none => rfl
  | some b =>
    simp only [b64FinishE, warned, b64Warning, bind_run, b64WarnE, W.truth_v _ _ hm, hb]
    cases mb <;> simp only [Bool.false_eq_true, if_true, if_false, bind_run, W.repr_bytes] <;> split <;> simp_all [pure_run]

def B64decodeLaw : Prop :=
  ∀ (σ : Type) (W : BWorld σ) (v : Val) (l : List Nat) (s : σ) (m p g c : Option Val) (gb : List Nat),
    Ex m → Ex p → BytesArg g [] gb → Ex c → TextArg v l →
    -- no altchars; `validate` is true by default exactly when `ignorechars` is given
    (∀ a, a = none ∨ a = some .none →
      b64decodeE W v a m p g c s = (dec64 b64Alpha (tv m g.isSome) (tv p true) gb (tv c false) l, s)) ∧
    -- altchars of another length than 2, of either type
    (∀ a al, TextArg a al → al.length ≠ 2 → b64decodeE W v (some a) m p g c s =
      (.error (.valueError ("invalid altchars: " ++ txt (Path.bytesReprNt al))), s)) ∧
    (∀ a x y, TextArg a [x, y] →
      -- altchars with ignorechars: they are the last two of the alphabet
      (g ≠ none → b64decodeE W v (some a) m p g c s =
        (dec64 (b64Alpha.take 62 ++ [x, y]) (tv m true) (tv p true) gb (tv c false) l, s)) ∧
      -- without: they are translated to `+` and `/`, which still count, with a warning after a successful decoding
      (g = none → b64decodeE W v (some a) m p g c s =
        warned (dec64 b64Alpha (tv m false) (tv p true) [] (tv c false) (Binascii.translate [x, y] [43, 47] l))
          (match badchar (some [x, y]) l with
            | none => pure ()
            | some b => b64Warning W b [x, y] (tv m false)) s)) ∧
    Refuses (fun v => b64decodeE W v none m p g c s) s ∧
    -- altchars that are no text
    (∀ a, a.all (· < 128) = false → b64decodeE W v (some (.str a)) m p g c s =
      (.error (.valueError "string argument should contain only ASCII characters"), s)) ∧
    (∀ a, a ≠ .none → a.exact = true → a.isStrV = false → a.isBytesV = false →
      b64decodeE W v (some a) m p g c s = (.error (notText a), s))

theorem b64decodeLaw_proven : B64decodeLaw := by
  intro σ W v l s m p g c gb hm hp hg hc hv
  have hm' : ∀ d, _ := fun d => getD_exact m d hm
  have hp' := getD_exact p true hp
  have hc' := getD_exact c false hc
  have len2 : ∀ n : Nat, n ≠ 2 → ¬((n : Int) = 2) := by omega
  have ne : ∀ a al, TextArg a al → a ≠ Val.none := by rintro a al (rfl | ⟨rfl, _⟩) <;> simp
  refine ⟨?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro a ha
    have := a2b64_run W (.bytes l) l (Or.inl rfl) s (m.getD (.bool g.isSome)) (p.getD (.bool true)) (g.getD (.bytes []))
      (c.getD (.bool false)) gb none (hm' _).1 hp'.1 hc'.1 hg (by simp)
    rw [(hm' _).2, hp'.2, hc'.2] at this
    rcases ha with rfl | rfl <;> simpa [b64decodeE, bind_run, from_text W v l hv] using this
  · intro a al ha hl
    simp [b64decodeE, bind_run, from_text W v l hv, from_text W a al ha, ne a al ha, W.len_bytes, len2 _ hl, badAltchars,
      W.repr_bytes, raise_run]; rfl
  · intro a x y ha
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨gv, rfl⟩ := Option.ne_none_iff_exists'.1 h
      have := a2b64_run W (.bytes l) l (Or.inl rfl) s (m.getD (.bool true)) (p.getD (.bool true)) gv
        (c.getD (.bool false)) gb (some (b64Alpha.take 62 ++ [x, y])) (hm' _).1 hp'.1 hc'.1 hg (by intro b h; cases h; rfl)
      rw [(hm' _).2, hp'.2, hc'.2] at this
      simpa [b64decodeE, bind_run, from_text W v l hv, from_text W a _ ha, ne a _ ha, W.len_bytes, W.cat_bytes] using this
    · subst h
      have h1 := a2b64_run W (.bytes (Binascii.translate [x, y] [43, 47] l)) _ (Or.inl rfl) s (m.getD (.bool false))
        (p.getD (.bool true)) (.bytes []) (c.getD (.bool false)) [] none (hm' _).1 hp'.1 hc'.1 rfl (by simp)
      rw [(hm' _).2, hp'.2, hc'.2] at h1
      simp only [Option.map_none, Option.getD_none] at h1
      have h2 := badcharE_run W (some [x, y]) l s
      simp only [Option.map_some] at h2
      have h3 : maketransE W (.bytes [x, y]) (.bytes [43, 47]) s = (.ok ([x, y], [43, 47]), s) := by
        simp [maketransE, bind_run, W.buffer_bytes, now, BWorld.rd]
      simp only [b64decodeE, bind_run, from_text W v l hv, Option.getD_some, ne a _ ha, ne_eq, not_false_eq_true, if_true,
        from_text W a _ ha, W.len_bytes, List.length_cons, List.length_nil, Option.isSome_none]
      simp only [show ((0 + 1 + 1 : Nat) : Int) = 2 from rfl, not_true_eq_false, if_false, bind_run, h2, h3, W.translate_bytes, h1]
      cases dec64 b64Alpha (tv m false) (tv p true) [] (tv c false) (Binascii.translate [x, y] [43, 47] l) with
      | error e => rfl
      | ok r => exact b64Finish_run W [x, y] _ _ (hm' _).1 (hm' _).2 r _ s
  · intro l h; simp [b64decodeE, bind_run, from_uni W l h, nonAscii]
  · intro v h h1 h2; simp [b64decodeE, bind_run, from_other W v h h1 h2]
  · intro l' h; simp [b64decodeE, bind_run, from_text W v l hv, from_uni W l' h, nonAscii]
  · intro a h0 h h1 h2; simp [b64decodeE, bind_run, from_text W v l hv, h0, from_other W a h h1 h2]

def StandardB64decodeLaw : Prop :=
  ∀ (σ : Type) (W : BWorld σ) (v : Val) (l : List Nat) (s : σ), TextArg v l →
    standardB64decodeE W v s = (dec64 b64Alpha false true [] false l, s) ∧ Refuses (fun v => standardB64decodeE W v s) s

theorem ex_none : Ex none := by simp [Ex]

theorem standardB64decodeLaw_proven : StandardB64decodeLaw := by
  intro σ W v l s hv
  obtain ⟨h1, _, _, h2, _⟩ := b64decodeLaw_proven σ W v l s none none none none [] ex_none ex_none rfl ex_none hv
  exact ⟨h1 none (Or.inl rfl), h2⟩

/-- The two characters `-` and `_` are translated; `+` and `/` still count as 62 and 63, with a warning after a successful
decoding; the default is `padded=False`. -/
def UrlsafeB64decodeLaw : Prop :=
  ∀ (σ : Type) (W : BWorld σ) (v : Val) (l : List Nat) (s : σ) (p : Option Val), Ex p → TextArg v l →
    urlsafeB64decodeE W v p s =
      warned (dec64 b64Alpha false (tv p false) [] false (Binascii.translate [45, 95] [43, 47] l))
        (match badchar none l with
          | none => pure ()
          | some b => W.warn "FutureWarning" ("invalid character " ++ quoted b ++
              " in URL-safe Base64 data will be discarded in future Python versions") 2) s ∧
    Refuses (fun v => urlsafeB64decodeE W v p s) s

theorem urlsafeB64decodeLaw_proven : UrlsafeB64decodeLaw := by
  intro σ W v l s p hp hv
  have hp' := getD_exact p false hp
  refine ⟨?_, ?_, ?_⟩
  · have h1 : a2bBase64E W (.bytes (Binascii.translate [45, 95] [43, 47] l)) (some (.bool false))
        (some (p.getD (.bool false))) none none none s =
        (dec64 b64Alpha false (tv p false) [] false (Binascii.translate [45, 95] [43, 47] l), s) := by
      have e := b64Exact_proven (Binascii.translate [45, 95] [43, 47] l) (some false) (tv p false) .absent none false rfl
      simp only [a2bBase64E, bind_run, asciiBuf_text W _ _ (Or.inl rfl), optE_some, W.truth_v (.bool false) s rfl,
        W.truth_v _ _ hp'.1, hp'.2, alphaE, optE, pure_run, now_run]
      exact congrArg (·, s) e
    have h2 := badcharE_run W none l s
    simp only [Option.map_none] at h2
    simp only [urlsafeB64decodeE, bind_run, from_text W v l hv, h2, W.translate_bytes, h1]
    cases dec64 b64Alpha false (tv p false) [] false (Binascii.translate [45, 95] [43, 47] l) with
    | error e => rfl
    | ok r =>
      cases badchar none l with
      | none => rfl
      | some b => simp only [urlFinishE, warned, bind_run]; split <;> simp_all [pure_run]
  · intro l h; simp [urlsafeB64decodeE, bind_run, from_uni W l h, nonAscii]
  · intro v h h1 h2; simp [urlsafeB64decodeE, bind_run, from_other W v h h1 h2]

/-! ### Base32 -/

/-- What `a2b_base32` gives for `l`. -/
def dec32 (a : AlphaArg) (padded : Bool) (g : List Nat) (canonical : Bool) (l : List Nat) : Py (List Nat) :=
  spec32 (tbl32 a) padded (if g.isEmpty then none else some g) canonical l

theorem a2b32_run (v : Val) (l : List Nat) (h : TextArg v l) (s : σ) (p g c : Val) (gb : List Nat) (a : Option (List Nat))
    (hp : p.exact = true) (hc : c.exact = true) (hg : g = .bytes gb) (ha : ∀ b, a = some b → b.length = 32) :
    a2bBase32E W v (some p) (a.map .bytes) (some g) (some c) s =
      (dec32 (match a with | none => .absent | some b => .bytes b) p.truthV gb c.truthV l, s) := by
  subst hg
  simp only [a2bBase32E, bind_run, asciiBuf_text W v l h, optE_some, W.truth_v _ _ hp]
  cases a with
  | none =>
    simp only [Option.map_none, alphaE, pure_run, W.buffer_bytes, W.truth_v _ _ hc, now_run]
    exact congrArg (·, s) (b32Exact_proven l p.truthV .absent gb c.truthV rfl)
  | some b =>
    simp only [Option.map_some, alphaE, W.bytesData_bytes, pure_run, W.buffer_bytes, W.truth_v _ _ hc, now_run]
    exact congrArg (·, s) (b32Exact_proven l p.truthV (.bytes b) gb c.truthV (ha b rfl))

/-- `if casefold: s = s.upper()`. -/
def folded (cf : Bool) (l : List Nat) : List Nat := if cf then upper l else l

theorem casefold_run (cf : Option Val) (l : List Nat) (h : Ex cf) (s : σ) :
    casefoldE W (cf.getD (.bool false)) (.bytes l) s = (.ok (.bytes (folded (tv cf false) l)), s) := by
  obtain ⟨h1, h2⟩ := getD_exact cf false h
  simp only [casefoldE, bind_run, W.truth_v _ _ h1, h2, folded]
  cases tv cf false
  · rfl
  · simp only [if_true, W.upper_bytes]

/-- `s` is converted first, then `map01`, which must be one character: `0` reads as `O` and `1` as that character. The
case is folded after, and only with `casefold`. -/
def B32decodeLaw : Prop :=
  ∀ (σ : Type) (W : BWorld σ) (v : Val) (l : List Nat) (s : σ) (cf p g c : Option Val) (gb : List Nat),
    Ex cf → Ex p → BytesArg g [] gb → Ex c → TextArg v l →
    (∀ m, m = none ∨ m = some .none →
      b32decodeE W v cf m p g c s = (dec32 .absent (tv p true) gb (tv c false) (folded (tv cf false) l), s)) ∧
    (∀ m x, TextArg m [x] → b32decodeE W v cf (some m) p g c s =
      (dec32 .absent (tv p true) gb (tv c false) (folded (tv cf false) (Binascii.translate [48, 49] [79, x] l)), s)) ∧
    (∀ m ml, TextArg m ml → ml.length ≠ 1 → b32decodeE W v cf (some m) p g c s =
      (.error (.valueError "maketrans arguments must have same length"), s)) ∧
    (∀ m, Refuses (fun v => b32decodeE W v cf m p g c s) s) ∧
    (∀ a, a.all (· < 128) = false → b32decodeE W v cf (some (.str a)) p g c s =
      (.error (.valueError "string argument should contain only ASCII characters"), s)) ∧
    (∀ a, a ≠ .none → a.exact = true → a.isStrV = false → a.isBytesV = false →
      b32decodeE W v cf (some a) p g c s = (.error (notText a), s))

theorem b32decodeLaw_proven : B32decodeLaw := by
  intro σ W v l s cf p g c gb hf hp hg hc hv
  have hp' := getD_exact p true hp
  have hc' := getD_exact c false hc
  have ne : ∀ a al, TextArg a al → a ≠ Val.none := by rintro a al (rfl | ⟨rfl, _⟩) <;> simp
  have dec : ∀ l, a2bBase32E W (.bytes l) (some (p.getD (.bool true))) none (some (g.getD (.bytes [])))
      (some (c.getD (.bool false))) s = (dec32 .absent (tv p true) gb (tv c false) l, s) := by
    intro l
    have := a2b32_run W (.bytes l) l (Or.inl rfl) s _ (g.getD (.bytes [])) _ gb none hp'.1 hc'.1 hg (by simp)
    rw [hp'.2, hc'.2] at this
    exact this
  refine ⟨?_, ?_, ?_, fun m => ⟨?_, ?_⟩, ?_, ?_⟩
  · rintro m (rfl | rfl) <;> simp [b32decodeE, bind_run, from_text W v l hv, pure_run, casefold_run W cf _ hf, dec]
  · intro m x hm
    simp [b32decodeE, bind_run, from_text W v l hv, ne m _ hm, from_text W m _ hm, W.cat_bytes, maketransE, W.buffer_bytes,
      now, BWorld.rd, W.translate_bytes, casefold_run W cf _ hf, dec]
  · intro m ml hm hl
    simp [b32decodeE, bind_run, from_text W v l hv, ne m _ hm, from_text W m _ hm, W.cat_bytes, maketransE, W.buffer_bytes,
      now, BWorld.rd, hl]
  · intro l h; simp [b32decodeE, bind_run, from_uni W l h, nonAscii]
  · intro v h h1 h2; simp [b32decodeE, bind_run, from_other W v h h1 h2]
  · intro a h; simp [b32decodeE, bind_run, from_text W v l hv, from_uni W a h, nonAscii]
  · intro a h0 h h1 h2; simp [b32decodeE, bind_run, from_text W v l hv, h0, from_other W a h h1 h2]

def B32hexdecodeLaw : Prop :=
  ∀ (σ : Type) (W : BWorld σ) (v : Val) (l : List Nat) (s : σ) (cf p g c : Option Val) (gb : List Nat),
    Ex cf → Ex p → BytesArg g [] gb → Ex c → TextArg v l →
    b32hexdecodeE W v cf p g c s =
      (dec32 (.bytes b32hexAlpha) (tv p true) gb (tv c false) (folded (tv cf false) l), s) ∧
    Refuses (fun v => b32hexdecodeE W v cf p g c s) s

theorem b32hexdecodeLaw_proven : B32hexdecodeLaw := by
  intro σ W v l s cf p g c gb hf hp hg hc hv
  have hp' := getD_exact p true hp
  have hc' := getD_exact c false hc
  refine ⟨?_, ?_, ?_⟩
  · have := a2b32_run W (.bytes (folded (tv cf false) l)) _ (Or.inl rfl) s _ (g.getD (.bytes [])) _ gb (some b32hexAlpha)
      hp'.1 hc'.1 hg (by intro b h; cases h; decide)
    rw [hp'.2, hc'.2] at this
    simpa [b32hexdecodeE, bind_run, from_text W v l hv, casefold_run W cf _ hf] using this
  · intro l h; simp [b32hexdecodeE, bind_run, from_uni W l h, nonAscii]
  · intro v h h1 h2; simp [b32hexdecodeE, bind_run, from_other W v h h1 h2]

/-! ### Base16 -/

def isHex (c : Nat) : Bool := decide (digitValue c < 16)

def hexPairs : List Nat → List Nat
  | a :: b :: r => (digitValue a * 16 + digitValue b) :: hexPairs r
  | _ => []

/-- What `unhexlify` gives: the bytes of `g` that are no hex digits are dropped, then any other byte that is no digit is
refused, then an odd number of digits; a digit counts even when it is in `g`. -/
def unhex (g l : List Nat) : Py (List Nat) :=
  let t := l.filter fun c => isHex c || !g.contains c
  if t.all isHex = false then .error (err "Non-hexadecimal digit found")
  else if t.length % 2 = 1 then .error (err "Odd number of hexadecimal digits")
  else .ok (hexPairs t)

theorem hexIg_spec : ∀ (t : List Nat) (out : List Nat),
    a2bHexIg none t none out =
      (if t.all isHex = false then .error (err "Non-hexadecimal digit found")
      else if t.length % 2 = 1 then .error (err "Odd number of hexadecimal digits")
      else .ok (out ++ hexPairs t)) ∧
    ∀ d, a2bHexIg none t (some (digitValue d)) out =
      (if t.all isHex = false then .error (err "Non-hexadecimal digit found")
      else if t.length % 2 = 0 then .error (err "Odd number of hexadecimal digits")
      else .ok (out ++ hexPairs (d :: t))) := by
  intro t
  induction t with
  | nil => intro out; simp [a2bHexIg, hexPairs]
  | cons c cs ih =>
    intro out
    by_cases hc : digitValue c < 16
    · have h1 : ¬ digitValue c ≥ 16 := by omega
      have h2 : isHex c = true := by simp [isHex, hc]
      refine ⟨?_, fun d => ?_⟩
      · simp only [a2bHexIg, h1, if_false, (ih out).2 c, List.all_cons, h2, Bool.true_and, List.length_cons]
        split
        · rfl
        · by_cases h : cs.length % 2 = 0
          · rw [if_pos h, if_pos (by omega)]
          · rw [if_neg h, if_neg (by omega)]
      · simp only [a2bHexIg, h1, if_false, (ih _).1, List.all_cons, h2, Bool.true_and, List.length_cons, hexPairs]
        split
        · rfl
        · by_cases h : cs.length % 2 = 1
          · rw [if_pos h, if_pos (by omega)]
          · rw [if_neg h, if_neg (by omega)]; simp
    · have h1 : digitValue c ≥ 16 := by omega
      have h2 : isHex c = false := by simp [isHex]; omega
      simp [a2bHexIg, h1, ign, h2]

theorem unhex_eq (g l : List Nat) : a2bHexI (.bytes l) (.bytes g) = unhex g l := by
  rw [hexIgnoreLaw_proven l g]
  have e : keepHex g = fun c => isHex c || !g.contains c := by
    funext c
    unfold keepHex isHex
    by_cases h : digitValue c < 16
    · simp [h]
    · simp [h]
  have := (hexIg_spec (l.filter (keepHex g)) []).1
  simpa [a2bHexI, asciiBuffer, bufData, bind, Except.bind, unhex, e] using this

theorem unhexlify_run (v : Val) (l g : List Nat) (h : TextArg v l) (s : σ) :
    unhexlifyE W v (.bytes g) s = (unhex g l, s) := by
  simp only [unhexlifyE, bind_run, asciiBuf_text W v l h, W.buffer_bytes, now_run, BWorld.rd, unhex_eq]

/-- With `casefold` both cases are digits. Without, a lower-case digit is refused, or dropped when it is in
`ignorechars`. -/
def B16decodeLaw : Prop :=
  ∀ (σ : Type) (W : BWorld σ) (v : Val) (l : List Nat) (s : σ) (cf g : Option Val) (gb : List Nat),
    Ex cf → TextArg v l →
    (BytesArg g [] gb → tv cf false = true → b16decodeE W v cf g s = (unhex gb l, s)) ∧
    (BytesArg g [] gb → tv cf false = false → b16decodeE W v cf g s =
      (if ∃ b ∈ abcdef, b ∈ l ∧ b ∉ gb then .error (err "Non-base16 digit found")
       else unhex gb (l.filter fun c => !abcdef.contains c), s)) ∧
    -- `ignorechars` that is no buffer
    (∀ a, a.exact = true → a.isBytesV = false →
      (tv cf false = true → b16decodeE W v cf (some a) s = (.error (notBytes a), s)) ∧
      (tv cf false = false → b16decodeE W v cf (some a) s =
        (.error (.typeError s!"memoryview: a bytes-like object is required, not '{a.tname}'"), s))) ∧
    (tv cf false = true → RefusesC (fun v => b16decodeE W v cf g s) s) ∧
    (tv cf false = false → Refuses (fun v => b16decodeE W v cf g s) s)

theorem lowerScan_run (l g : List Nat) (s : σ) : ∀ bs : List Nat, lowerScanE W (.bytes l) (.bytes g) bs s =
    (if ∃ b ∈ bs, b ∈ l ∧ b ∉ g then .error (err "Non-base16 digit found") else .ok (), s) := by
  intro bs
  induction bs with
  | nil => simp [lowerScanE, pure_run]
  | cons b bs ih =>
    simp only [lowerScanE, bind_run, W.contains_bytes, ite_run, raise_run]
    by_cases h1 : b ∈ l <;> by_cases h2 : b ∈ g <;> simp [h1, h2, ih, bind_run, W.contains_bytes, ite_run, raise_run]

theorem b16decodeLaw_proven : B16decodeLaw := by
  intro σ W v l s cf g gb hf hv
  obtain ⟨h1, h2⟩ := getD_exact cf false hf
  refine ⟨fun hg h => ?_, fun hg h => ?_, fun a ha hb => ⟨fun h => ?_, fun h => ?_⟩, fun h => ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩⟩
  · unfold BytesArg at hg
    simp only [b16decodeE, bind_run, W.truth_v _ _ h1, h2, h, if_true, hg, unhexlify_run W v l gb hv]
  · unfold BytesArg at hg
    simp only [b16decodeE, bind_run, W.truth_v _ _ h1, h2, h, Bool.false_eq_true, if_false, hg, from_text W v l hv,
      W.isBytes_v (.bytes gb) _ rfl, Val.isBytesV, if_true, pure_run, lowerScan_run]
    by_cases hx : ∃ b ∈ abcdef, b ∈ l ∧ b ∉ gb
    · simp only [if_pos hx]
    · simp only [if_neg hx, W.delete_bytes, unhexlify_run W _ _ gb (Or.inl rfl)]
  · simp only [b16decodeE, bind_run, W.truth_v _ _ h1, h2, h, if_true, Option.getD_some, unhexlifyE, asciiBuf_text W v l hv,
      W.buffer_v a s ha hb, notBytes]
  · simp only [b16decodeE, bind_run, W.truth_v _ _ h1, h2, h, Bool.false_eq_true, if_false, Option.getD_some,
      from_text W v l hv, W.isBytes_v a _ ha, hb, W.tobytes_v a s ha hb]
  · intro l h'; simp only [b16decodeE, bind_run, W.truth_v _ _ h1, h2, h, if_true, unhexlifyE, asciiBuf_uni W l h', nonAscii]
  · intro v hv h3 h4; simp only [b16decodeE, bind_run, W.truth_v _ _ h1, h2, h, if_true, unhexlifyE, asciiBuf_other W v hv h3 h4]
  · intro l h'; simp only [b16decodeE, bind_run, W.truth_v _ _ h1, h2, h, Bool.false_eq_true, if_false, from_uni W l h', nonAscii]
  · intro v hv h3 h4; simp only [b16decodeE, bind_run, W.truth_v _ _ h1, h2, h, Bool.false_eq_true, if_false, from_other W v hv h3 h4]

/-! ### Ascii85 and Base85 -/

/-- The default of `ignorechars` is space, tab, newline, return and vertical tab. -/
def A85decodeLaw : Prop :=
  ∀ (σ : Type) (W : BWorld σ) (v : Val) (l : List Nat) (s : σ) (fs ad g c : Option Val) (gb : List Nat),
    Ex fs → Ex ad → BytesArg g [32, 9, 10, 13, 11] gb → Ex c → TextArg v l →
    a85decodeE W v fs ad g c s = (specA85 (tv fs false) (tv ad false) gb (tv c false) l, s) ∧
    RefusesC (fun v => a85decodeE W v fs ad g c s) s

theorem a85decodeLaw_proven : A85decodeLaw := by
  intro σ W v l s fs ad g c gb hf ha hg hc hv
  refine ⟨?_, ?_, ?_⟩
  · unfold BytesArg at hg
    simp only [a85decodeE, a2bAscii85E, bind_run, asciiBuf_text W v l hv, optE_some, truthE W fs false hf, truthE W ad false ha,
      show a85Ignore = [32, 9, 10, 13, 11] from rfl, hg, W.buffer_bytes, truthE W c false hc, now_run]
    exact congrArg (·, s) (a85Exact_proven l _ _ gb _)
  · intro l h; simp only [a85decodeE, a2bAscii85E, bind_run, asciiBuf_uni W l h, nonAscii]
  · intro v h h1 h2; simp only [a85decodeE, a2bAscii85E, bind_run, asciiBuf_other W v h h1 h2]

theorem a2b85_law (a : Option (List Nat)) (v : Val) (l : List Nat) (s : σ) (g c : Option Val) (gb : List Nat)
    (hg : BytesArg g [] gb) (hc : Ex c) (hv : TextArg v l) :
    a2bBase85E W v (a.map .bytes) (some (g.getD (.bytes []))) (some (c.getD (.bool false))) s =
      (specB85 (match a with | none => .absent | some b => .bytes b) gb (tv c false) l, s) ∧
    RefusesC (fun v => a2bBase85E W v (a.map .bytes) (some (g.getD (.bytes []))) (some (c.getD (.bool false))) s) s := by
  refine ⟨?_, ?_, ?_⟩
  · unfold BytesArg at hg
    cases a with
    | none =>
      simp only [a2bBase85E, bind_run, asciiBuf_text W v l hv, Option.map_none, alphaE, pure_run, optE_some, hg, W.buffer_bytes,
        truthE W c false hc, now_run]
      exact congrArg (·, s) (b85Exact_proven l _ gb _)
    | some b =>
      simp only [a2bBase85E, bind_run, asciiBuf_text W v l hv, Option.map_some, alphaE, W.bytesData_bytes, pure_run, optE_some, hg,
        W.buffer_bytes, truthE W c false hc, now_run]
      exact congrArg (·, s) (b85Exact_proven l _ gb _)
  · intro l h; simp only [a2bBase85E, bind_run, asciiBuf_uni W l h, nonAscii]
  · intro v h h1 h2; simp only [a2bBase85E, bind_run, asciiBuf_other W v h h1 h2]

def B85decodeLaw : Prop :=
  ∀ (σ : Type) (W : BWorld σ) (v : Val) (l : List Nat) (s : σ) (g c : Option Val) (gb : List Nat),
    BytesArg g [] gb → Ex c → TextArg v l →
    b85decodeE W v g c s = (specB85 .absent gb (tv c false) l, s) ∧ RefusesC (fun v => b85decodeE W v g c s) s

theorem b85decodeLaw_proven : B85decodeLaw := fun _ W v l s g c gb hg hc hv => a2b85_law W none v l s g c gb hg hc hv

def Z85decodeLaw : Prop :=
  ∀ (σ : Type) (W : BWorld σ) (v : Val) (l : List Nat) (s : σ) (g c : Option Val) (gb : List Nat),
    BytesArg g [] gb → Ex c → TextArg v l →
    z85decodeE W v g c s = (specB85 (.bytes z85Alpha) gb (tv c false) l, s) ∧ RefusesC (fun v => z85decodeE W v g c s) s

theorem z85decodeLaw_proven : Z85decodeLaw := fun _ W v l s g c gb hg hc hv =>
  a2b85_law W (some z85Alpha) v l s g c gb hg hc hv

/-! ### `encodebytes` and `decodebytes` -/

/-- One line of `encode` and `encodebytes`: the base64 of the bytes and a newline. -/
def line64 (d : List Nat) : List Nat := b2aBase64 d true

/-- `d` cut into pieces of 57 bytes, the last one shorter, none empty. -/
def pieces (d : List Nat) : List (List Nat) :=
  if h : d = [] then [] else d.take 57 :: pieces (d.drop 57)
termination_by d.length
decreasing_by
  have := List.length_pos_iff.2 h
  simp only [List.length_drop]; omega

theorem stream_pieces : ∀ (f : Nat) (d : List Nat), d.length ≤ f → encodeStream f d = ((pieces d).map line64).flatten := by
  intro f
  induction f with
  | zero => intro d h; cases d with
    | nil => rw [pieces]; rfl
    | cons => simp at h
  | succ f ih =>
    intro d h
    cases d with
    | nil => rw [pieces]; rfl
    | cons x xs =>
      rw [encodeStream.eq_3 _ _ (by simp), pieces, dif_neg (by simp), List.map_cons, List.flatten_cons,
        ih _ (by simp only [List.length_drop, MAXBINSIZE]; simp only [List.length_cons] at h ⊢; omega)]
      rfl

theorem checked_ok (v : Val) (s s1 : σ) (f : List Nat) (hf : oneByte f) (h : W.view v s = (.ok (f, 1), s1)) :
    inputTypeCheckE W v s = (.ok (), s1) := ((inputTypeCheckLaw_proven σ W v s).2.2.2 f 1 s1 h).1 hf rfl

/-- Every line and its newline for data that passes the check; `b''` for empty data; the refusals of the check. -/
def EncodebytesLaw : Prop :=
  ∀ (σ : Type) (W : BWorld σ) (v : Val) (s : σ),
    (∀ f s1, oneByte f → W.view v s = (.ok (f, 1), s1) → ByteData W v s1 →
      encodebytesE W v s = onData W v s1 fun d => .ok ((pieces d).map line64).flatten) ∧
    (∀ d, (∀ x ∈ d, x < 256) → encodebytesE W (.bytes d) s = (.ok ((pieces d).map line64).flatten, s)) ∧
    (∀ e s1, inputTypeCheckE W v s = (.error e, s1) → encodebytesE W v s = (.error e, s1)) ∧
    (∀ l, encodebytesE W (.str l) s = (.error (.typeError "expected bytes-like object, not str"), s))

theorem encodebytesLaw_proven : EncodebytesLaw := by
  intro σ W v s
  have main : ∀ (v : Val) f s1, oneByte f → W.view v s = (.ok (f, 1), s1) → ByteData W v s1 →
      encodebytesE W v s = onData W v s1 fun d => .ok ((pieces d).map line64).flatten := by
    intro v f s1 hf h hb
    simp only [encodebytesE, bind_run, checked_ok W v s s1 f hf h, b2aBase64E, onData]
    rcases hx : W.buffer v s1 with ⟨e | h, s2⟩
    · rfl
    · have hd := hb h s2 hx
      have e1 : ∀ d : List Nat, b2aB64 (.bytes d) true 76 true none = .ok (b2a64Core b64Alpha d true 76 true) := by
        intro d; simp [b2aB64, bufData, sizeT, bufOpt, encTable, bind, Except.bind, pure, Except.pure]
      have e2 := pyEncodebytes_eq _ hd
      rw [encodebytes, stream_pieces _ _ (Nat.le_succ _)] at e2
      simp only [optE, pure_run, optE_some, sizeE_run W (.int 76) 76 rfl, show sizeT 76 = .ok 76 from rfl, now_run, bind_run,
        Option.getD_none, Option.getD_some, Option.map_none]
      have e3 := e1 (W.rd h s2)
      simp only [show ((76 : Nat) : Int) = 76 from rfl, e3, ite_run, pure_run, ← e2, pyEncodebytes, beq_iff_eq]
      split <;> rfl
  refine ⟨main v, ?_, ?_, ?_⟩
  · intro d hd
    have := main (.bytes d) [66] s (by simp [oneByte]) (W.view_bytes d s) (by
      intro h s1 hx; rw [W.buffer_bytes] at hx; cases hx; exact hd)
    rw [this, onData, W.buffer_bytes]; rfl
  · intro e s1 h; simp only [encodebytesE, bind_run, h]
  · intro l
    simp only [encodebytesE, bind_run, (inputTypeCheckLaw_proven σ W (.str l) s).2.1 rfl rfl]
    exact congrArg (fun m => ((.error (.typeError m), s) : Py (List Nat) × σ))
      (show "expected bytes-like object, not " ++ txt (cps "str") = _ by decide)

def DecodebytesLaw : Prop :=
  ∀ (σ : Type) (W : BWorld σ) (v : Val) (s : σ),
    (∀ f s1 h s2, oneByte f → W.view v s = (.ok (f, 1), s1) → W.strData v = none → W.buffer v s1 = (.ok h, s2) →
      decodebytesE W v s = (dec64 b64Alpha false true [] false (W.rd h s2), s2)) ∧
    (∀ l, decodebytesE W (.bytes l) s = (dec64 b64Alpha false true [] false l, s)) ∧
    (∀ e s1, inputTypeCheckE W v s = (.error e, s1) → decodebytesE W v s = (.error e, s1)) ∧
    (∀ l, decodebytesE W (.str l) s = (.error (.typeError "expected bytes-like object, not str"), s))

theorem dec64_default (l : List Nat) : a2bB64 (.bytes l) none true .absent none false = dec64 b64Alpha false true [] false l :=
  b64Exact_proven l none true .absent none false rfl

theorem decodebytesLaw_proven : DecodebytesLaw := by
  intro σ W v s
  have main : ∀ (v : Val) f s1 h s2, oneByte f → W.view v s = (.ok (f, 1), s1) → W.strData v = none →
      W.buffer v s1 = (.ok h, s2) → decodebytesE W v s = (dec64 b64Alpha false true [] false (W.rd h s2), s2) := by
    intro v f s1 h s2 hf hv hs hb
    simp only [decodebytesE, bind_run, checked_ok W v s s1 f hf hv, a2bBase64E, asciiBuf, hs, tryE_run, hb, optE, pure_run, alphaE,
      now_run]
    exact congrArg (·, s2) (dec64_default _)
  refine ⟨main v, ?_, ?_, ?_⟩
  · intro l
    exact main (.bytes l) [66] s (.fixed l) s (by simp [oneByte]) (W.view_bytes l s) (W.strData_v _ rfl rfl) (W.buffer_bytes l s)
  · intro e s1 h; simp only [decodebytesE, bind_run, h]
  · intro l
    simp only [decodebytesE, bind_run, (inputTypeCheckLaw_proven σ W (.str l) s).2.1 rfl rfl]
    exact congrArg (fun m => ((.error (.typeError m), s) : Py (List Nat) × σ))
      (show "expected bytes-like object, not " ++ txt (cps "str") = _ by decide)

end PyLean.TextLibs.Base64
