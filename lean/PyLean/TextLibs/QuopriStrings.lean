import PyLean.TextLibs.QuopriFiles
import PyLean.TextLibs.QpProps

/-!
`encodestring` and `decodestring` of `Lib/quopri.py` on real data, with both bodies, and the bodies of `encode` and `decode`
that call `binascii`, for whatever `input.read()` gives.
-/

namespace PyLean.TextLibs.Quopri.Any

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

open PyLean PyLean.TextLibs.Binascii
open PyLean.CoreLibs.Functools.Eff (EM Ref raise tryE lift bind_run pure_run raise_run ite_run tryE_run)
open PyLean.TextLibs.Base64 (Val BWorld Hdl whileE now now_run runItems atEnd asciiBuf nonAscii)

variable {σ α β : Type}

/-! ### Lines of a `BytesIO` -/

/-- The data cut after each newline. -/
def byteLines : List Nat → List (List Nat)
  | [] => []
  | c :: t => if c = 10 then [10] :: byteLines t else match byteLines t with
    | [] => [[c]]
    | l :: ls => (c :: l) :: ls

theorem byteLines_first : ∀ d : List Nat, d ≠ [] → byteLines d = (firstLine d).1 :: byteLines (firstLine d).2
  | [], h => absurd rfl h
  | c :: t, _ => by
    simp only [byteLines, firstLine]
    split
    · rfl
    · cases t with
      | nil => rfl
      | cons b t => rw [byteLines_first (b :: t) (by simp)]

theorem byteLines_flatten : ∀ d : List Nat, (byteLines d).flatten = d
  | [] => rfl
  | c :: t => by
    have ih := byteLines_flatten t
    simp only [byteLines]
    split
    · rename_i h; simp [h, ih]
    · split
      · rename_i h; rw [h] at ih; simpa using ih
      · rename_i h; rw [h] at ih; simpa using ih

theorem byteLines_ne : ∀ d : List Nat, [] ∉ byteLines d
  | [] => by simp [byteLines]
  | c :: t => by
    have ih := byteLines_ne t
    simp only [byteLines]
    split
    · simp [ih]
    · split
      · simp
      · rename_i h
        rw [h] at ih
        simp only [List.mem_cons, not_or] at ih
        simp [ih.2]

theorem byteLines_length : ∀ d : List Nat, (byteLines d).length ≤ d.length
  | [] => by simp [byteLines]
  | c :: t => by
    have ih := byteLines_length t
    simp only [byteLines]
    split
    · simp; exact ih
    · split
      · simp
      · rename_i h; rw [h] at ih; simp at ih ⊢; omega

theorem mem_byteLines {d l : List Nat} (h : l ∈ byteLines d) : (∀ x ∈ l, x ∈ d) ∧ l.length ≤ d.length := by
  have e := byteLines_flatten d
  have s := List.sublist_flatten_of_mem h
  rw [e] at s
  exact ⟨fun x hx => s.subset hx, s.length_le⟩

theorem linesOf_self : ∀ l : List (List Nat), [] ∉ l → linesOf l = l
  | [], _ => rfl
  | x :: l, h => by
    simp only [List.mem_cons, not_or] at h
    have hx : ¬ x = [] := fun e => h.1 e.symm
    have ih := linesOf_self l h.2
    unfold linesOf at ih ⊢
    simp only [List.takeWhile_cons, ne_eq, hx, not_false_eq_true, decide_true, if_true]
    exact congrArg _ ih

theorem linesOf_bytes (d : List Nat) : linesOf (byteLines d) = byteLines d := linesOf_self _ (byteLines_ne d)

/-- The two `BytesIO` are a file that never fails, and nothing outside sees them. -/
theorem bytesIO_file (W : QWorld σ) (s0 : σ) :
    LineFile (bytesIO W) (fun src out s => s.1 = s0 ∧ src = byteLines s.2.1 ∧ s.2.2 = out.flatten) none (fun _ => none) where
  readline src out s h := by
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨(s.1, ((firstLine s.2.1).2, s.2.2)), ⟨h1, ?_, h3⟩, ?_⟩
    · subst h2
      by_cases hd : s.2.1 = []
      · rw [hd]; rfl
      · rw [byteLines_first _ hd]; rfl
    · subst h2
      by_cases hd : s.2.1 = []
      · simp only [bytesIO, hd]; rfl
      · rw [byteLines_first _ hd]; rfl
  write src out s h := by
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨0, s, rfl, fun b => ⟨(s.1, (s.2.1, s.2.2 ++ b)), ⟨h1, h2, by simp [h3]⟩, ?_⟩⟩
    simp only [bytesIO, bind_run, aside, W.buffer_bytes, putBytes, BWorld.rd]

theorem runItems_free (l : List (List Nat)) : ∀ k, runItems (fun _ => none) none k (l.map .ok) = (.ok (), l) := by
  induction l with
  | nil => intro k; rfl
  | cons x l ih => intro k; simp only [List.map_cons, runItems, ih]

/-! ### The laws -/

/-- `encodestring`, for flags of built-in types (left out, they are `False`). For data `v` with a buffer that shows the bytes
`d`: with `binascii`, `b2a_qp(d)` in text mode; without, what `encode` writes for the lines of `d`, joined. No other code runs.
A value of another built-in type is a `TypeError` that names the type, but `None` without `binascii` is an empty `BytesIO`, so
the result is `b''`. -/
def EncodestringLaw : Prop :=
  ∀ (σ : Type) (W : QWorld σ) (q h : Option Val) (s : σ), (q.getD (.bool false)).exact = true → (h.getD (.bool false)).exact = true →
    let qt := (q.getD (.bool false)).truthV
    let ht := (h.getD (.bool false)).truthV
    (∀ (v : Val) (b : Hdl) (s1 : σ), v ≠ .none → W.buffer v s = (.ok b, s1) → (∀ x ∈ W.rd b s1, x < 256) →
      encodestringE W true v q h s = (.ok (b2aQp (W.rd b s1) ⟨qt, true, ht⟩), s1) ∧
      encodestringE W false v q h s = (.ok (encItems qt ht false (byteLines (W.rd b s1))).flatten, s1)) ∧
    (∀ v, v.exact = true → v.isBytesV = false →
      encodestringE W true v q h s = (.error (.typeError s!"a bytes-like object is required, not '{v.tname}'"), s) ∧
      encodestringE W false v q h s = (if v = .none then .ok [] else
        .error (.typeError s!"a bytes-like object is required, not '{v.tname}'"), s))

theorem encodestring_py (W : QWorld σ) (q h : Val) (hq : q.exact = true) (hh : h.exact = true) (d : List Nat)
    (hd : ∀ x ∈ d, x < 256) (s : σ) :
    onBytes d (encodeE (W.up _) (bytesIO W) false (d.length + 1) q (some h)) s =
      (.ok (encItems q.truthV h.truthV false (byteLines d)).flatten, s) := by
  have := encodeFileLaw_proven _ (W.up _) (bytesIO W) _ none (fun _ => none) q (some h) (d.length + 1) (byteLines d) [] (s, (d, []))
    (bytesIO_file W s) hq hh ⟨rfl, rfl, rfl⟩
    (fun l hl => ⟨fun x hx => hd x ((mem_byteLines hl).1 x hx), by have := (mem_byteLines hl).2; omega⟩)
    (by have := byteLines_length d; omega)
  simp only [failOf, byteLines_ne, if_false, Option.isSome_none, linesOf_bytes, runItems_free, Option.getD_some, List.nil_append] at this
  obtain ⟨s', rest, h1, h2, h3, h4⟩ := this
  simp only [onBytes, h1, h2, h4]

theorem encodestringLaw_proven : EncodestringLaw := by
  intro σ W q h s hq hh
  refine ⟨fun v b s1 hv hb hx => ⟨?_, ?_⟩, fun v hv hb => ⟨?_, ?_⟩⟩
  · simp only [encodestringE, if_true, b2aQpE, bind_run, hb, W.truth_v _ _ hq, W.truth_v _ _ hh, now_run]
  · simp only [encodestringE, Bool.false_eq_true, if_false, initE, hv, bind_run, hb, now_run]
    exact encodestring_py W _ _ hq hh _ hx s1
  · simp only [encodestringE, if_true, b2aQpE, bind_run, W.buffer_v v s hv hb]
  · by_cases hn : v = .none
    · simp only [encodestringE, Bool.false_eq_true, if_false, initE, hn, if_true, bind_run, pure_run]
      exact encodestring_py W _ _ hq hh [] (by simp) s
    · simp only [encodestringE, Bool.false_eq_true, if_false, initE, hn, bind_run, W.buffer_v v s hv hb]

/-- `decodestring`, for a `header` of a built-in type (left out, it is `False`). For data `v` with a buffer that shows the bytes
`d`: with `binascii`, `a2b_qp(d)`; without, what `decode` writes for the lines of `d`, joined. With `binascii` an ASCII `str` is
its characters, any other `str` a `ValueError`, and a value of another built-in type a `TypeError`; without, every value that is
no `bytes` is a `TypeError`, but `None` gives `b''`. -/
def DecodestringLaw : Prop :=
  ∀ (σ : Type) (W : QWorld σ) (h : Option Val) (s : σ), (h.getD (.bool false)).exact = true →
    let ht := (h.getD (.bool false)).truthV
    let a2b (d : List Nat) := a2bQpLoop ht (d.length + 1) d
    (∀ (v : Val) (b : Hdl) (s1 : σ), v ≠ .none → W.strData v = none → W.buffer v s = (.ok b, s1) → (∀ x ∈ W.rd b s1, x < 256) →
      decodestringE W true v h s = (.ok (a2b (W.rd b s1)), s1) ∧
      decodestringE W false v h s = (.ok (decItems ht false [] (byteLines (W.rd b s1))).flatten, s1)) ∧
    (∀ l, decodestringE W true (.str l) h s =
      (if ∀ c ∈ l, c < 128 then .ok (a2b l) else .error (.valueError "string argument should contain only ASCII characters"), s)) ∧
    (∀ v, v.exact = true → v.isBytesV = false →
      (v.isStrV = false → decodestringE W true v h s =
        (.error (.typeError s!"argument should be bytes, buffer or ASCII string, not '{v.tname}'"), s)) ∧
      decodestringE W false v h s = (if v = .none then .ok [] else
        .error (.typeError s!"a bytes-like object is required, not '{v.tname}'"), s))

theorem decodestring_py (W : QWorld σ) (h : Val) (hh : h.exact = true) (d : List Nat)
    (hd : ∀ x ∈ d, x < 256) (s : σ) :
    onBytes d (decodeE (W.up _) (bytesIO W) false (d.length + 1) (some h)) s =
      (.ok (decItems h.truthV false [] (byteLines d)).flatten, s) := by
  have := decodeFileLaw_proven _ (W.up _) (bytesIO W) _ none (fun _ => none) (some h) (d.length + 1) (byteLines d) [] (s, (d, []))
    (bytesIO_file W s) hh ⟨rfl, rfl, rfl⟩
    (fun l hl => ⟨fun x hx => hd x ((mem_byteLines hl).1 x hx), by have := (mem_byteLines hl).2; omega⟩)
    (by have := byteLines_length d; omega)
  simp only [failOf, byteLines_ne, if_false, Option.isSome_none, linesOf_bytes, runItems_free, Option.getD_some, List.nil_append] at this
  obtain ⟨s', rest, h1, h2, h3, h4⟩ := this
  simp only [onBytes, h1, h2, h4]

theorem a2bQp_run (l : List Nat) (h : Bool) : a2bQp (.bytes l) h = .ok (a2bQpLoop h (l.length + 1) l) := rfl

theorem a2bE_str (W : QWorld σ) (l : List Nat) (h : Val) (hh : h.exact = true) (s : σ) :
    a2bQpE W (.str l) h s = (if ∀ c ∈ l, c < 128 then .ok (a2bQpLoop h.truthV (l.length + 1) l) else
      .error (.valueError "string argument should contain only ASCII characters"), s) := by
  have e : (l.all fun c => decide (c < 128)) = decide (∀ c ∈ l, c < 128) := by rw [Bool.eq_iff_iff]; simp
  simp only [a2bQpE, asciiBuf, W.strData_str, e, decide_eq_true_eq, bind_run, ite_run, pure_run, raise_run]
  by_cases hl : ∀ c ∈ l, c < 128
  · simp only [if_pos hl, W.truth_v _ _ hh, now_run, BWorld.rd, a2bQp_run]
  · simp only [if_neg hl]
    rfl

theorem a2bE_other (W : QWorld σ) (v h : Val) (hv : v.exact = true) (hb : v.isBytesV = false) (hs : v.isStrV = false) (s : σ) :
    a2bQpE W v h s = (.error (.typeError s!"argument should be bytes, buffer or ASCII string, not '{v.tname}'"), s) := by
  simp only [a2bQpE, asciiBuf, W.strData_v v hv hs, bind_run, tryE_run, W.buffer_v v s hv hb, if_true, raise_run,
    W.tpName_v 100 v (by omega) hv]

theorem a2bE_buffer (W : QWorld σ) (v h : Val) (hh : h.exact = true) (b : Hdl) (s s1 : σ) (hs : W.strData v = none)
    (hb : W.buffer v s = (.ok b, s1)) :
    a2bQpE W v h s = (.ok (a2bQpLoop h.truthV ((W.rd b s1).length + 1) (W.rd b s1)), s1) := by
  simp only [a2bQpE, asciiBuf, hs, bind_run, tryE_run, hb, W.truth_v _ _ hh, now_run, a2bQp_run]

theorem decodestringLaw_proven : DecodestringLaw := by
  intro σ W h s hh
  refine ⟨fun v b s1 hv hs hb hx => ⟨?_, ?_⟩, fun l => ?_, fun v hv hb => ⟨fun hs => ?_, ?_⟩⟩
  · simp only [decodestringE, if_true]
    exact a2bE_buffer W v _ hh b s s1 hs hb
  · simp only [decodestringE, Bool.false_eq_true, if_false, initE, hv, bind_run, hb, now_run]
    exact decodestring_py W _ hh _ hx s1
  · simp only [decodestringE, if_true]
    exact a2bE_str W l _ hh s
  · simp only [decodestringE, if_true]
    exact a2bE_other W v _ hv hb hs s
  · by_cases hn : v = .none
    · simp only [decodestringE, Bool.false_eq_true, if_false, initE, hn, if_true, bind_run, pure_run]
      exact decodestring_py W _ hh [] (by simp) s
    · simp only [decodestringE, Bool.false_eq_true, if_false, initE, hn, bind_run, W.buffer_v v s hv hb]

/-- `output.write(b)`. -/
def putE (F : QFiles σ) (b : List Nat) : EM σ Unit := do
  let w ← F.writer
  F.write w (.bytes b)

/-- `encode` with `binascii`, for any files and flags of built-in types: when `input.read()` raises, that is the outcome and
nothing is written; when it gives a `bytes`, there is one `write`, of `b2a_qp` of it in text mode, and its outcome is that of
`encode`; when it gives a value of another built-in type, such as a `str`, it is a `TypeError` and nothing is written. -/
def EncodeAccelLaw : Prop :=
  ∀ (σ : Type) (W : QWorld σ) (F : QFiles σ) (fuel : Nat) (q : Val) (h : Option Val) (s s1 : σ),
    q.exact = true → (h.getD (.bool false)).exact = true →
    (∀ e, F.read s = (.error e, s1) → encodeE W F true fuel q h s = (.error e, s1)) ∧
    (∀ d, F.read s = (.ok (.bytes d), s1) →
      encodeE W F true fuel q h s = putE F (b2aQp d ⟨q.truthV, true, (h.getD (.bool false)).truthV⟩) s1) ∧
    (∀ v, F.read s = (.ok v, s1) → v.exact = true → v.isBytesV = false →
      encodeE W F true fuel q h s = (.error (.typeError s!"a bytes-like object is required, not '{v.tname}'"), s1))

theorem encodeAccelLaw_proven : EncodeAccelLaw := by
  intro σ W F fuel q h s s1 hq hh
  refine ⟨fun e hr => ?_, fun d hr => ?_, fun v hr hv hb => ?_⟩
  · simp only [encodeE, if_true, bind_run, hr]
  · simp only [encodeE, if_true, bind_run, hr, b2aQpE, W.buffer_bytes, W.truth_v _ _ hq, W.truth_v _ _ hh, now_run, BWorld.rd, putE]
  · simp only [encodeE, if_true, bind_run, hr, b2aQpE, W.buffer_v v s1 hv hb]

/-- `decode` with `binascii`: the same with `a2b_qp`, which also takes an ASCII `str`. -/
def DecodeAccelLaw : Prop :=
  ∀ (σ : Type) (W : QWorld σ) (F : QFiles σ) (fuel : Nat) (h : Option Val) (s s1 : σ), (h.getD (.bool false)).exact = true →
    let a2b (d : List Nat) := a2bQpLoop (h.getD (.bool false)).truthV (d.length + 1) d
    (∀ e, F.read s = (.error e, s1) → decodeE W F true fuel h s = (.error e, s1)) ∧
    (∀ d, F.read s = (.ok (.bytes d), s1) → decodeE W F true fuel h s = putE F (a2b d) s1) ∧
    (∀ l, F.read s = (.ok (.str l), s1) → decodeE W F true fuel h s = if ∀ c ∈ l, c < 128 then putE F (a2b l) s1
      else (.error (.valueError "string argument should contain only ASCII characters"), s1)) ∧
    (∀ v, F.read s = (.ok v, s1) → v.exact = true → v.isBytesV = false → v.isStrV = false →
      decodeE W F true fuel h s = (.error (.typeError s!"argument should be bytes, buffer or ASCII string, not '{v.tname}'"), s1))

theorem decodeAccelLaw_proven : DecodeAccelLaw := by
  intro σ W F fuel h s s1 hh
  refine ⟨fun e hr => ?_, fun d hr => ?_, fun l hr => ?_, fun v hr hv hb hs => ?_⟩
  · simp only [decodeE, if_true, bind_run, hr]
  · have := a2bE_buffer W (.bytes d) _ hh (.fixed d) s1 s1 (W.strData_v _ rfl rfl) (W.buffer_bytes d s1)
    simp only [decodeE, if_true, bind_run, hr, this, BWorld.rd, putE]
  · simp only [decodeE, if_true, bind_run, hr, a2bE_str W l _ hh s1]
    by_cases hl : ∀ c ∈ l, c < 128
    · simp only [if_pos hl, putE, bind_run]
    · simp only [if_neg hl]
  · simp only [decodeE, if_true, bind_run, hr, a2bE_other W v _ hv hb hs s1]

/-- With `binascii`, `decodestring` undoes `encodestring` for the same `header`, for all bytes, any `quotetabs` and both
functions run in full. Precondition: no `\r\n` in the data, the case that `QpRoundTrip` refutes. -/
def StringRoundTrip : Prop :=
  ∀ (σ : Type) (W : QWorld σ) (d : List Nat) (q h : Bool) (s : σ), (∀ x ∈ d, x < 256) → noCL d = true →
    (do let e ← encodestringE W true (.bytes d) (some (.bool q)) (some (.bool h))
        decodestringE W true (.bytes e) (some (.bool h)) : EM σ (List Nat)) s = (.ok d, s)

theorem stringRoundTrip_proven : StringRoundTrip := by
  intro σ W d q h s hb hn
  have h1 : encodestringE W true (.bytes d) (some (.bool q)) (some (.bool h)) s = (.ok (b2aQp d ⟨q, true, h⟩), s) := by
    simp only [encodestringE, if_true, b2aQpE, bind_run, W.buffer_bytes, Option.getD_some, truth_bool, now_run, BWorld.rd]
  have ht := qpRoundTripNarrow_proven d ⟨q, true, h⟩ hb (.inr hn)
  simp only [a2bQp_run, Except.ok.injEq] at ht
  have h3 := a2bE_buffer W (.bytes (b2aQp d ⟨q, true, h⟩)) (.bool h) rfl (.fixed (b2aQp d ⟨q, true, h⟩)) s s (W.strData_v _ rfl rfl) (W.buffer_bytes _ _)
  simp only [bind_run, h1, decodestringE, if_true, Option.getD_some, h3, BWorld.rd, Val.truthV, ht]

end PyLean.TextLibs.Quopri.Any
