import PyLean.UnicodeObj.CodecCharmapDec

/-!
The charmap decoder (CodecCharmapDec.lean) against the codecs documentation, for every error
handler: each byte goes through the table or the mapping (`cmStrSpec`, `cmMapSpec`, written from
the documentation of `codecs.charmap_decode` and the codec tutorial in `Lib/encodings`), an
undefined byte goes to the handler with `character maps to <undefined>` over that one byte, and the
same decoder goes on from the position the handler returns.
-/

namespace PyLean.UnicodeObj

open PyLean

/-- What a byte decodes to: characters, nothing defined, or an exception. -/
inductive CmOut where
  | chars (w : Str)
  | undefined
  | raise (e : PyExc)
  deriving DecidableEq

/-- A `str` table: the character at the byte's index; past the end, or U+FFFE, is undefined. -/
def cmStrSpec (t : Str) (x : Nat) : CmOut :=
  if h : x < t.length then (if t[x] = 0xFFFE then .undefined else .chars [t[x]]) else .undefined

/-- A mapping's answer for a byte: an `int` is that code point (U+FFFE undefined, outside
`range(0x110000)` a TypeError), a `str` is inserted (a lone U+FFFE undefined), `None`, a missing key
or a `LookupError` is undefined, any other object a TypeError, and another exception propagates. -/
def cmMapSpec (it : MapItem) : CmOut :=
  match it with
  | .missing | .pyNone => .undefined
  | .int v =>
    if v = 0xFFFE then .undefined
    else if 0 ≤ v ∧ v ≤ 0x10FFFF then .chars [v.toNat]
    else .raise (.typeError "character mapping must be in range(0x110000)")
  | .str s => if s = [0xFFFE] then .undefined else .chars s
  | .wrong => .raise (.typeError "character mapping must return integer, None or str")
  | .raises e l => if excMatchesLookup e l then .undefined else .raise e

/-- A step of the decoder does what `o` says. -/
def StepIs (d : DStep) (o : CmOut) : Prop :=
  match o with
  | .chars w => d = .multi w 1 ∨ ∃ c, w = [c] ∧ d = .char c 1
  | .undefined => d = .fail cmReason 0 1
  | .raise e => d = .raise e

theorem str_stepIs (t : Str) (x : Nat) (r : List Nat) : StepIs (cmStrStep t (x :: r)) (cmStrSpec t (x % 256)) := by
  simp only [cmStrStep]
  unfold cmStrSpec cmTableChar
  by_cases h : x % 256 < t.length
  · have hg : t.getD (x % 256) 0 = t[x % 256] := by simp [List.getD_eq_getElem?_getD, h]
    rw [dif_pos h, if_pos h, hg]
    by_cases hf : t[x % 256] = 0xFFFE
    · simp [hf, StepIs]
    · have : (t[x % 256] == 0xfffe) = false := by simpa using hf
      simp [hf, this, StepIs]
  · rw [dif_neg h, if_neg h]; simp [StepIs]

theorem map_stepIs (m : Mapping) (x : Nat) (r : List Nat) : StepIs (stepCharmapMapping m (x :: r)) (cmMapSpec (m x)) := by
  simp only [stepCharmapMapping]
  cases hm : m x with
  | missing => simp [cmMapSpec, StepIs, cmReason]
  | pyNone => simp [cmMapSpec, StepIs, cmReason]
  | raises e l => cases hl : excMatchesLookup e l <;> simp [cmMapSpec, StepIs, cmReason, hl]
  | wrong => simp [cmMapSpec, StepIs]
  | int v =>
    simp only [cmMapSpec]
    by_cases h1 : v = 0xFFFE
    · simp [h1, StepIs, cmReason]
    · simp only [h1, if_false]
      by_cases h2 : v < 0 ∨ v > maxUnicode
      · rw [if_pos h2, if_neg (by unfold maxUnicode at h2; omega)]; simp [StepIs]
      · rw [if_neg h2, if_pos (by unfold maxUnicode at h2; omega)]; simp [StepIs]
  | str s =>
    simp only [cmMapSpec]
    match s with
    | [] => simp [StepIs]
    | [v] =>
      by_cases h : v = 0xFFFE
      · simp [h, StepIs, cmReason]
      · have : (v == 0xFFFE) = false := by simpa using h
        simp [h, this, StepIs]
    | a :: b :: t => simp [StepIs]

/-- The characters of a byte that decodes to characters. -/
def cmW (o : CmOut) : Str := match o with | .chars w => w | _ => []

section
variable (step : List Nat → DStep) (f : Nat → CmOut) (hstep : ∀ x r, StepIs (step (x :: r)) (f x))
include hstep

/-- One byte of the decoder, for every handler. -/
theorem cm_one_step (H : DH) (fuel : Nat) (input : Bytes) (hist : List DecView) (pos x : Nat) (r : List Nat)
    (out : Str) :
    decodeDriverX step H "charmap" .unknown none (fuel + 1) input hist pos (x :: r) out =
      match f x with
      | .chars w => decodeDriverX step H "charmap" .unknown none fuel input hist (pos + 1) r (out ++ w)
      | .undefined =>
        match handlerStep H "charmap" .unknown cmReason input hist pos (pos + 1) with
        | .error e => .error e
        | .ok (hist', input', rep, newpos) =>
          decodeDriverX step H "charmap" .unknown none fuel input' hist' newpos (input'.drop newpos) (out ++ rep)
      | .raise e => .error e := by
  have h := hstep x r
  simp only [decodeDriverX]
  generalize step (x :: r) = d at h ⊢
  cases hf : f x with
  | chars w =>
    rw [hf] at h
    rcases h with rfl | ⟨c, rfl, rfl⟩ <;> rfl
  | undefined => rw [hf] at h; subst h; simp only [Nat.add_zero]; rfl
  | raise e => rw [hf] at h; subst h; rfl

/-- Bytes that decode to characters go through one by one. -/
theorem cm_prefix (H : DH) (input : Bytes) (hist : List DecView) :
    ∀ (pre rest : List Nat) (fuel pos : Nat) (out : Str), (∀ x ∈ pre, ∃ w, f x = .chars w) →
      pre.length ≤ fuel →
      decodeDriverX step H "charmap" .unknown none fuel input hist pos (pre ++ rest) out =
        decodeDriverX step H "charmap" .unknown none (fuel - pre.length) input hist (pos + pre.length) rest
          (out ++ pre.flatMap (fun x => cmW (f x))) := by
  intro pre
  induction pre with
  | nil => intro rest fuel pos out _ _; simp
  | cons x t ih =>
    intro rest fuel pos out hc hl
    obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by simp at hl; omega⟩
    obtain ⟨w, hw⟩ := hc x List.mem_cons_self
    rw [List.cons_append, cm_one_step step f hstep, hw]
    dsimp only
    rw [ih rest k (pos + 1) _ (fun y hy => hc y (List.mem_cons_of_mem _ hy)) (by simp at hl; omega)]
    rw [show k + 1 - (x :: t).length = k - t.length by simp,
      show pos + (x :: t).length = pos + 1 + t.length by simp; omega]
    simp [List.flatMap_cons, hw, cmW]

/-- With a standard handler that, for every undefined byte, writes `g` of it and goes on after it,
and no byte raising, the decoder writes each byte's characters or `g` of it. -/
theorem cm_std_closed (h : ErrHandler) (g : Nat → Str) (input : Bytes) (hist : List DecView)
    (hg : ∀ p x r, input.drop p = x :: r → f x = .undefined →
      decodeHandlerCall h "charmap" .unknown input p (p + 1) cmReason = .ok (g x, p + 1))
    (hnr : ∀ x ∈ input, ∀ e, f x ≠ .raise e) (hnil : step [] = .stop) :
    ∀ fuel pos out, (input.drop pos).length < fuel →
      decodeDriverX step (.std h) "charmap" .unknown none fuel input hist pos (input.drop pos) out =
        .ok (out ++ (input.drop pos).flatMap (fun x => match f x with | .undefined => g x | o => cmW o),
          max pos input.length) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ h; omega
  | succ fuel ih =>
    intro pos out hf
    cases hd : input.drop pos with
    | nil =>
      have : input.length ≤ pos := by have := congrArg List.length hd; simp at this; omega
      rw [show max pos input.length = pos by omega]
      simp [decodeDriverX, stopPos, hnil]
    | cons x r =>
      have hx : x ∈ input := List.mem_of_mem_drop (hd ▸ List.mem_cons_self)
      have hr : input.drop (pos + 1) = r := by rw [← List.drop_drop, hd]; rfl
      have hl : (input.drop (pos + 1)).length < fuel := by
        rw [hd] at hf; rw [hr]; simp at hf; omega
      have hpl : pos < input.length := by
        have := congrArg List.length hd; simp at this; omega
      rw [cm_one_step step f hstep]
      cases hfx : f x with
      | chars w =>
        dsimp only
        rw [← hr, ih (pos + 1) _ hl, hr]
        simp [hfx, cmW, List.append_assoc]; omega
      | undefined =>
        dsimp only
        simp only [handlerStep, hg pos x r hd hfx]
        rw [← hr, ih (pos + 1) _ hl, hr]
        simp [hfx, List.append_assoc]; omega
      | raise e => exact absurd hfx (hnr x hx e)

end

/-- A table or a mapping (`PyUnicode_DecodeCharmap` with a non-NULL mapping). -/
inductive CmMap where
  | str (t : Str)
  | map (m : Mapping)

def CmMap.dec : CmMap → CmDecMap
  | .str t => .str t
  | .map m => .map m

/-- The mirror's step (CodecCharmapDec.lean, CodecCharmap.lean). -/
def CmMap.step : CmMap → List Nat → DStep
  | .str t => cmStrStep t
  | .map m => stepCharmapMapping m

/-- The specification of each byte (above). -/
def CmMap.spec : CmMap → Nat → CmOut
  | .str t => fun x => cmStrSpec t (x % 256)
  | .map m => fun x => cmMapSpec (m x)

theorem CmMap.stepIs (mp : CmMap) (x : Nat) (r : List Nat) : StepIs (mp.step (x :: r)) (mp.spec x) := by
  cases mp with
  | str t => exact str_stepIs t x r
  | map m => exact map_stepIs m x r

theorem CmMap.step_nil (mp : CmMap) : mp.step [] = .stop := by
  cases mp <;> rfl

/-- Whether a byte decodes to characters. -/
def CmOut.isChars : CmOut → Bool
  | .chars _ => true
  | _ => false

theorem driver_end (step : List Nat → DStep) (hnil : step [] = .stop) (H : DH) (fuel : Nat) (input : Bytes)
    (hist : List DecView) (pos : Nat) (out : Str) :
    (decodeDriverX step H "charmap" .unknown none (fuel + 1) input hist pos [] out).map (·.1) = .ok out := by
  simp [decodeDriverX, hnil, Except.map]

theorem flat_single (f : Nat → CmOut) (g : Nat → Nat) : ∀ (b : List Nat), (∀ x ∈ b, f x = .chars [g x]) →
    b.flatMap (fun x => cmW (f x)) = b.map g := by
  intro b
  induction b with
  | nil => intro _; rfl
  | cons x t ih =>
    intro h
    rw [List.flatMap_cons, List.map_cons, ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    simp [h x List.mem_cons_self, cmW]

/-- Both fast paths of `charmap_decode_string` give what its general loop gives. -/
theorem api_driver (mp : CmMap) (H : DH) (b : Bytes) (fuel : Nat) (hf : b.length < fuel) :
    charmapDecodeC b mp.dec H fuel =
      (decodeDriverX mp.step H "charmap" .unknown none fuel b [] 0 b []).map (·.1) := by
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
  cases mp with
  | map m =>
    simp only [CmMap.dec, CmMap.step, charmapDecodeC]
    split
    · rename_i he; simp at he; subst he; exact (driver_end _ rfl H k [] [] 0 []).symm
    · rfl
  | str t =>
    simp only [CmMap.dec, CmMap.step, charmapDecodeC]
    split
    · rename_i he; simp at he; subst he; exact (driver_end _ rfl H k [] [] 0 []).symm
    · split
      · rename_i hc
        have hall : ∀ c ∈ t, c < 256 := (width1_iff t).1 (by simp [hc.1])
        have hch : ∀ x ∈ b, (CmMap.str t).spec x = .chars [t.getD (x % 256) 0] := by
          intro x _
          have hx : x % 256 < t.length := by have := Nat.mod_lt x (show 256 > 0 by omega); omega
          have := hall _ (List.getElem_mem hx)
          simp only [CmMap.spec, cmStrSpec, dif_pos hx, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hx, Option.getD_some]
          rw [if_neg (by omega)]
        have hp := cm_prefix (CmMap.str t).step (CmMap.str t).spec (CmMap.stepIs _) H b [] b [] (k + 1) 0 []
          (fun x hx => ⟨_, hch x hx⟩) (by omega)
        simp only [List.append_nil, CmMap.step] at hp
        rw [hp, show k + 1 - b.length = (k - b.length) + 1 by omega, driver_end _ rfl,
          cmDecStr1_text, flat_single _ _ b hch]
      · exact cmDecStr_general t H (k + 1) b [] 0 b _

/-- `PyUnicode_DecodeCharmap` with a `str` table or another mapping, for every input and every
handler: the longest prefix of bytes that decode to characters (`spec`) is decoded byte by byte;
the next byte, if any, raises its exception, or is undefined and goes to the handler once with
`character maps to <undefined>` over that one byte, and the same loop resumes where the handler
says, on the object it returns. `CharmapDecodeStep` says what that loop does with each byte. -/
def CharmapDecodeExact : Prop :=
  ∀ (mp : CmMap) (H : DH) (b : Bytes) (fuel : Nat), b.length < fuel →
    let pre := b.takeWhile (fun x => (mp.spec x).isChars)
    let out := pre.flatMap (fun x => cmW (mp.spec x))
    charmapDecodeC b mp.dec H fuel =
      match b.drop pre.length with
      | [] => .ok out
      | x :: _ =>
        match mp.spec x with
        | .raise e => .error e
        | _ =>
          match handlerStep H "charmap" .unknown cmReason b [] pre.length (pre.length + 1) with
          | .error e => .error e
          | .ok (hist', b', rep, newpos) =>
            (decodeDriverX mp.step H "charmap" .unknown none (fuel - pre.length - 1) b' hist' newpos
              (b'.drop newpos) (out ++ rep)).map (·.1)

theorem charmapDecodeExact_proven : CharmapDecodeExact := by
  intro mp H b fuel hf
  dsimp only
  rw [api_driver mp H b fuel hf]
  generalize hp : b.takeWhile (fun x => (mp.spec x).isChars) = pre
  have hpl : pre.length ≤ b.length := hp ▸ takeWhile_len_le _ _
  have hb : b = pre ++ b.drop pre.length := by
    conv => lhs; rw [← List.take_append_drop pre.length b]
    rw [← hp, take_takeWhile]
  have hc : ∀ x ∈ pre, ∃ w, mp.spec x = .chars w := by
    intro x hx
    have := mem_takeWhile (hp ▸ hx)
    revert this; cases mp.spec x <;> simp [CmOut.isChars]
  have hpre := cm_prefix mp.step mp.spec mp.stepIs H b [] pre (b.drop pre.length) fuel 0 [] hc (by omega)
  rw [show decodeDriverX mp.step H "charmap" .unknown none fuel b [] 0 b [] =
    decodeDriverX mp.step H "charmap" .unknown none fuel b [] 0 (pre ++ b.drop pre.length) [] by
      rw [← hb]]
  rw [hpre]
  simp only [List.nil_append, Nat.zero_add]
  cases hd : b.drop pre.length with
  | nil =>
    rw [show fuel - pre.length = (fuel - pre.length - 1) + 1 by omega, driver_end _ mp.step_nil]
  | cons x r =>
    have hlt : pre.length < b.length := by
      have := congrArg List.length hd; simp at this; omega
    obtain ⟨y, t, hyt, hy⟩ := drop_takeWhile_head (fun x => (mp.spec x).isChars) b (hp ▸ hlt)
    rw [hp, hd] at hyt
    have hxy := (List.cons.inj hyt).1
    rw [← hxy] at hy
    obtain ⟨k, hk⟩ : ∃ k, fuel - pre.length = k + 1 := ⟨fuel - pre.length - 1, by omega⟩
    rw [show fuel - pre.length - 1 = k by omega, hk, cm_one_step mp.step mp.spec mp.stepIs]
    cases hs : mp.spec x with
    | chars w => rw [hs] at hy; simp [CmOut.isChars] at hy
    | undefined =>
      simp only [hs]
      cases handlerStep H "charmap" .unknown cmReason b [] pre.length (pre.length + 1) with
      | error e => rfl
      | ok v => rfl
    | raise e => simp only [hs]; rfl

/-- What the loop of `charmap_decode_string` and `charmap_decode_mapping` does with each byte, for
every handler and position: the byte's characters are written, an exception propagates, and an
undefined byte calls the handler once over that byte and resumes where it says. -/
def CharmapDecodeStep : Prop :=
  ∀ (mp : CmMap) (H : DH) (fuel : Nat) (input : Bytes) (hist : List DecView) (pos x : Nat)
    (r : List Nat) (out : Str),
    decodeDriverX mp.step H "charmap" .unknown none (fuel + 1) input hist pos (x :: r) out =
      match mp.spec x with
      | .chars w => decodeDriverX mp.step H "charmap" .unknown none fuel input hist (pos + 1) r (out ++ w)
      | .undefined =>
        match handlerStep H "charmap" .unknown cmReason input hist pos (pos + 1) with
        | .error e => .error e
        | .ok (hist', input', rep, newpos) =>
          decodeDriverX mp.step H "charmap" .unknown none fuel input' hist' newpos (input'.drop newpos)
            (out ++ rep)
      | .raise e => .error e

theorem charmapDecodeStep_proven : CharmapDecodeStep := by
  intro mp H fuel input hist pos x r out
  exact cm_one_step mp.step mp.spec mp.stepIs H fuel input hist pos x r out

/-- With `strict`, decoding stops at the first byte that does not decode to characters: its
exception, or `UnicodeDecodeError('charmap', b, p, p + 1, 'character maps to <undefined>')`. -/
def CharmapDecodeStrict : Prop :=
  ∀ (mp : CmMap) (b : Bytes) (fuel : Nat), b.length < fuel →
    let pre := b.takeWhile (fun x => (mp.spec x).isChars)
    charmapDecodeC b mp.dec (.std .strict) fuel =
      match b.drop pre.length with
      | [] => .ok (pre.flatMap (fun x => cmW (mp.spec x)))
      | x :: _ =>
        match mp.spec x with
        | .raise e => .error e
        | _ => .error (decodeError "charmap" b pre.length (pre.length + 1) cmReason)

theorem charmapDecodeStrict_proven : CharmapDecodeStrict := by
  intro mp b fuel hf
  dsimp only
  rw [charmapDecodeExact_proven mp _ b fuel hf]
  split
  · rfl
  · split <;> simp [handlerStep, decodeHandlerCall]

/-- The other standard handlers, when no byte's lookup raises: each undefined byte becomes nothing
(`ignore`), U+FFFD (`replace`), `\xNN` (`backslashreplace`), or U+DC80..U+DCFF when every
undefined byte is at least 128 (`surrogateescape`). -/
def CharmapDecodeStd : Prop :=
  ∀ (mp : CmMap) (b : Bytes) (fuel : Nat), b.length < fuel → (∀ x ∈ b, ∀ e, mp.spec x ≠ .raise e) →
    let g (u : Nat → Str) : Str := b.flatMap (fun x => match mp.spec x with | .undefined => u x | o => cmW o)
    charmapDecodeC b mp.dec (.std .ignore) fuel = .ok (g fun _ => []) ∧
    charmapDecodeC b mp.dec (.std .replace) fuel = .ok (g fun _ => [0xfffd]) ∧
    charmapDecodeC b mp.dec (.std .backslashreplace) fuel = .ok (g fun x => [92, 120] ++ hexDigits 2 x) ∧
    ((∀ x ∈ b, mp.spec x = .undefined → 128 ≤ x) →
      charmapDecodeC b mp.dec (.std .surrogateescape) fuel = .ok (g fun x => [x + 0xdc00]))

theorem charmapDecodeStd_proven : CharmapDecodeStd := by
  intro mp b fuel hf hnr
  dsimp only
  have key : ∀ (h : ErrHandler) (u : Nat → Str),
      (∀ p x r, b.drop p = x :: r → mp.spec x = .undefined →
        decodeHandlerCall h "charmap" .unknown b p (p + 1) cmReason = .ok (u x, p + 1)) →
      charmapDecodeC b mp.dec (.std h) fuel =
        .ok (b.flatMap (fun x => match mp.spec x with | .undefined => u x | o => cmW o)) := by
    intro h u hu
    rw [api_driver mp _ b fuel hf]
    have := cm_std_closed mp.step mp.spec mp.stepIs h u b [] hu hnr mp.step_nil fuel 0 [] (by simp; omega)
    simp only [List.drop_zero] at this
    rw [this]; rfl
  refine ⟨key _ _ (fun p x r _ _ => rfl), key _ _ (fun p x r _ _ => rfl), key _ _ ?_, fun h128 => key _ _ ?_⟩
  · intro p x r hd _
    simp [decodeHandlerCall, hd]
  · intro p x r hd hu
    have hx : x ∈ b := List.mem_of_mem_drop (hd ▸ List.mem_cons_self)
    have := h128 x hx hu
    simp [decodeHandlerCall, hd, escapeRun, show ¬ x < 128 by omega]

end PyLean.UnicodeObj
