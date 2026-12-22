import PyLean.UnicodeObj.CharmapCutWrong
import PyLean.UnicodeObj.CodecCharmapDecThm
import PyLean.UnicodeObj.TranslateAll

/-!
The `LookupError` rule of the three charmap lookups, and wrong rules the charmap and translate
entries reject.

`charmapencode_lookup` (Objects/unicodeobject.c:8720-8724), `charmap_decode_mapping` (:8404-8409)
and `charmaptranslate_lookup` (:9196-9202) clear an exception of `__getitem__` that
`PyErr_ExceptionMatches(PyExc_LookupError)`, so a `LookupError` or any subclass (`KeyError`,
`IndexError`, a user subclass, a class with `LookupError` among several bases) means "undefined"
(encode, decode) or "keep the character" (translate); any other exception propagates. The model
says this with `excMatchesLookup` (TextTranslate.lean).

Each entry's statement is restated here with the rule as a parameter `R` (`...L R`); at
`excMatchesLookup` it is the registered statement (`..._L_iff`). The wrong rules:
* `lkNever`: every exception propagates. This is what the model and these entries said before
  2026-12-22 (review 64d9009b: `EncItem.raises` passed a `LookupError` on), so `lkNever` gives the
  first readings (`..._firstReading_false`).
* `lkExact`: an exact class test, only `LookupError` itself is cleared.
* `lkKeyOnly`: only `KeyError`, what `PyMapping_GetOptionalItem` clears by itself (:8714-8719),
  as if the `PyErr_ExceptionMatches` branch were missing.
* `lkAll`: every exception is cleared.
Witnesses: `__getitem__` raising `IndexError` (cleared on 3.15.2; rejects the first three) and
raising `ValueError` (propagates on 3.15.2; rejects `lkAll`). On CPython 3.15.2, with a mapping
whose `__getitem__` raises `IndexError('x')`, `codecs.charmap_encode('a', 'strict', m)` raises
`UnicodeEncodeError`, `codecs.charmap_decode(b'a', 'strict', m)` raises `UnicodeDecodeError`,
`codecs.charmap_decode(b'a', 'replace', m)` is `('\ufffd', 1)` and `'ab'.translate(m)` is `'ab'`;
the same with `KeyError`, `LookupError`, `class L(LookupError)` and `class VL(ValueError,
LookupError)`; with `ValueError('x')` or `RuntimeError('x')` each raises that exception (difftest
slices codec, l1cm, cmtr, text: `LK_EXC`).
-/

namespace PyLean.UnicodeObj.LookupWrong

open PyLean PyLean.UnicodeObj PyLean.UnicodeObj.TrAll

/-! ## The rules -/

def lkNever : PyExc → Bool → Bool := fun _ _ => false

def lkExact : PyExc → Bool → Bool
  | .named "LookupError" _, _ => true
  | _, _ => false

def lkKeyOnly : PyExc → Bool → Bool
  | .keyError _, _ => true
  | _, _ => false

def lkAll : PyExc → Bool → Bool := fun _ _ => true

/-- The `IndexError` witness: cleared by CPython, propagated by a rule that gives `false`. -/
def KeepsIndex (R : PyExc → Bool → Bool) : Prop := R (.indexError "x") false = false

/-- The `ValueError` witness: propagated by CPython, cleared by a rule that gives `true`. -/
def ClearsValue (R : PyExc → Bool → Bool) : Prop := R (.valueError "boom") false = true

theorem wrong_rules :
    KeepsIndex lkNever ∧ KeepsIndex lkExact ∧ KeepsIndex lkKeyOnly ∧ ClearsValue lkAll ∧
    excMatchesLookup (.indexError "x") false = true ∧
    excMatchesLookup (.valueError "boom") false = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A mapping whose `__getitem__` raises `e` (not a `.named` class) for every key. -/
def rmap (e : PyExc) : Mapping := fun _ => .raises e false
def rEnc (e : PyExc) : EncMap := .map fun _ => .raises e false

/-! ## The encoder (`CharmapEncodeError`, `CharmapEncodeStep`) -/

def ceItemSpecL (R : PyExc → Bool → Bool) : EncItem → CeOut
  | .missing | .pyNone => .undefined
  | .int v => if 0 ≤ v ∧ v ≤ 255 then .bytes [v.toNat] else .raise (.typeError "character mapping must be in range(256)")
  | .bytes b => .bytes b
  | .wrong t => .raise (.typeError s!"character mapping must return integer, bytes or None, not {tpCutS 400 t}")
  | .raises e l => if R e l then .undefined else .raise e

def ceSpecL (R : PyExc → Bool → Bool) : EncMap → Nat → CeOut
  | .map m => fun c => ceItemSpecL R (m c)
  | .trie t => fun c => match encodingMapLookup c t with | some r => .bytes [r] | none => .undefined

def ceThroughL (R : PyExc → Bool → Bool) (mp : EncMap) (bad : PyExc) (l : List Nat) : Py Bytes :=
  let k := (l.takeWhile (fun c => (ceSpecL R mp c).isBytes)).length
  match l.drop k with
  | [] => .ok (l.flatMap (fun c => (ceSpecL R mp c).bytesOf))
  | c :: _ => match ceSpecL R mp c with | .raise e => .error e | _ => .error bad

def CharmapEncodeErrorL (R : PyExc → Bool → Bool) : Prop :=
  ∀ (input : Str) (mp : EncMap) (H : EH) (nameOf : Nat → Option Str) (hist : List EncView) (pos : Nat),
    let tail := input.drop (pos + 1)
    let n := (tail.takeWhile (fun c => (ceSpecL R mp c).isUndef)).length
    let e := pos + 1 + n
    let bad := encodeError "charmap" input pos e cmReason
    let run := (input.drop pos).take (e - pos)
    let wr (l : List Nat) (h' : List EncView) (np : Nat) : Py (List EncView × Bytes × Nat) :=
      return (h', ← ceThroughL R mp bad l, np)
    charmapEncodingErrorX input mp H nameOf hist pos =
      match (tail.drop n).head?.map (ceSpecL R mp) with
      | some (.raise x) => .error x
      | _ =>
        match H with
        | .std .strict => .error bad
        | .std .replace => wr (List.replicate run.length 63) hist e
        | .std .ignore => .ok (hist, [], e)
        | .std .xmlcharrefreplace => wr (run.flatMap xmlRef) hist e
        | _ =>
          do
            let (h', rep, np) ← encHandlerStep H nameOf "charmap" .unknown cmReason input hist pos e
            match rep with
            | .bytes b => .ok (h', b, np)
            | .str r => wr r h' np

def CharmapEncodeStepL (R : PyExc → Bool → Bool) : Prop :=
  (∀ (input : Str) (mp : EncMap) (H : EH) (nameOf : Nat → Option Str) (fuel : Nat)
      (hist : List EncView) (pos c : Nat) (cs : List Nat) (out : Bytes),
    charmapEncodeLoopX input mp H nameOf (fuel + 1) hist pos (c :: cs) out =
      match ceSpecL R mp c with
      | .bytes b => charmapEncodeLoopX input mp H nameOf fuel hist (pos + 1) cs (out ++ b)
      | .raise e => .error e
      | .undefined =>
        match charmapEncodingErrorX input mp H nameOf hist pos with
        | .error e => .error e
        | .ok (h', b, np) => charmapEncodeLoopX input mp H nameOf fuel h' np (input.drop np) (out ++ b)) ∧
  (∀ (mp : EncMap) (H : EH) (nameOf : Nat → Option Str) (fuel : Nat),
    charmapEncodeC [] (some mp) H nameOf fuel = .ok []) ∧
  (∀ (mp : Option EncMap) (nameOf : Nat → Option Str) (fuel : Nat),
    asCharmapString .nonStr mp nameOf fuel = .error badArgument) ∧
  (∀ (u : U1Arg) (nameOf : Nat → Option Str) (fuel : Nat),
    asCharmapString u none nameOf fuel = .error badArgument) ∧
  (∀ (s : Str) (mp : EncMap) (nameOf : Nat → Option Str) (fuel : Nat),
    asCharmapString (.str s) (some mp) nameOf fuel = charmapEncodeC s (some mp) (.std .strict) nameOf fuel)

theorem ceSpecL_eq : ceSpecL excMatchesLookup = ceSpec := by
  funext mp c
  cases mp with
  | trie t => rfl
  | map m => simp only [ceSpecL, ceSpec]; cases m c <;> rfl

theorem ceThroughL_eq : ceThroughL excMatchesLookup = ceThrough := by
  funext mp bad l
  unfold ceThroughL ceThrough
  rw [ceSpecL_eq]
  rfl

theorem charmapEncodeErrorL_iff : CharmapEncodeErrorL excMatchesLookup ↔ CharmapEncodeError := by
  unfold CharmapEncodeErrorL CharmapEncodeError
  rw [ceSpecL_eq, ceThroughL_eq]
  exact Iff.rfl

theorem charmapEncodeStepL_iff : CharmapEncodeStepL excMatchesLookup ↔ CharmapEncodeStep := by
  unfold CharmapEncodeStepL CharmapEncodeStep
  rw [ceSpecL_eq]
  exact Iff.rfl

theorem encStep_keep_rejects (R : PyExc → Bool → Bool) (hR : KeepsIndex R) : ¬CharmapEncodeStepL R := by
  intro h
  have h1 := h.1 [0] (rEnc (.indexError "x")) (.std .strict) (fun _ => none) 0 [] 0 0 [] []
  unfold KeepsIndex at hR
  simp only [ceSpecL, ceItemSpecL, rEnc, hR, Bool.false_eq_true, ite_true, ite_false] at h1
  all_goals exact absurd h1 (by decide)

theorem encStep_clear_rejects (R : PyExc → Bool → Bool) (hR : ClearsValue R) : ¬CharmapEncodeStepL R := by
  intro h
  have h1 := h.1 [0] (rEnc (.valueError "boom")) (.std .strict) (fun _ => none) 0 [] 0 0 [] []
  unfold ClearsValue at hR
  simp only [ceSpecL, ceItemSpecL, rEnc, hR, Bool.false_eq_true, ite_true, ite_false] at h1
  all_goals exact absurd h1 (by decide)

/-- What `unicodeobj-codec-charmap-encode-step` said before this fix: a `LookupError` from
`__getitem__` propagates. False on 3.15.2: `IndexError` is undefined. -/
theorem charmapEncodeStep_lookup_firstReading_false : ¬CharmapEncodeStepL lkNever :=
  encStep_keep_rejects _ wrong_rules.1

theorem encStep_rejects :
    ¬CharmapEncodeStepL lkNever ∧ ¬CharmapEncodeStepL lkExact ∧ ¬CharmapEncodeStepL lkKeyOnly ∧
    ¬CharmapEncodeStepL lkAll :=
  ⟨encStep_keep_rejects _ wrong_rules.1, encStep_keep_rejects _ wrong_rules.2.1,
    encStep_keep_rejects _ wrong_rules.2.2.1, encStep_clear_rejects _ wrong_rules.2.2.2.1⟩

/-- `0` undefined (missing), then `e` raised for every other character. -/
def rEncAfter (e : PyExc) : EncMap := .map fun c => if c = 0 then .missing else .raises e false

theorem encError_keep_rejects (R : PyExc → Bool → Bool) (hR : KeepsIndex R) : ¬CharmapEncodeErrorL R := by
  intro h
  have h1 := h [0, 1] (rEncAfter (.indexError "x")) (.std .ignore) (fun _ => none) [] 0
  unfold KeepsIndex at hR
  simp only [ceSpecL, rEncAfter, apply_ite (ceItemSpecL R)] at h1
  simp only [ceItemSpecL, hR, Bool.false_eq_true, ite_true, ite_false] at h1
  all_goals exact absurd h1 (by decide)

theorem encError_clear_rejects (R : PyExc → Bool → Bool) (hR : ClearsValue R) : ¬CharmapEncodeErrorL R := by
  intro h
  have h1 := h [0, 1] (rEncAfter (.valueError "boom")) (.std .ignore) (fun _ => none) [] 0
  unfold ClearsValue at hR
  simp only [ceSpecL, rEncAfter, apply_ite (ceItemSpecL R)] at h1
  simp only [ceItemSpecL, hR, Bool.false_eq_true, ite_true, ite_false] at h1
  all_goals exact absurd h1 (by decide)

/-- What `unicodeobj-codec-charmap-encode-error` said before this fix: a `LookupError` from
`__getitem__` propagates. False on 3.15.2: `IndexError` is undefined and joins the run. -/
theorem charmapEncodeError_lookup_firstReading_false : ¬CharmapEncodeErrorL lkNever :=
  encError_keep_rejects _ wrong_rules.1

theorem encError_rejects :
    ¬CharmapEncodeErrorL lkNever ∧ ¬CharmapEncodeErrorL lkExact ∧ ¬CharmapEncodeErrorL lkKeyOnly ∧
    ¬CharmapEncodeErrorL lkAll :=
  ⟨encError_keep_rejects _ wrong_rules.1, encError_keep_rejects _ wrong_rules.2.1,
    encError_keep_rejects _ wrong_rules.2.2.1, encError_clear_rejects _ wrong_rules.2.2.2.1⟩

/-! ## The decoder (`CharmapDecodeExact`, `-Step`, `-Strict`, `-Std`) -/

def cmMapSpecL (R : PyExc → Bool → Bool) (it : MapItem) : CmOut :=
  match it with
  | .missing | .pyNone => .undefined
  | .int v =>
    if v = 0xFFFE then .undefined
    else if 0 ≤ v ∧ v ≤ 0x10FFFF then .chars [v.toNat]
    else .raise (.typeError "character mapping must be in range(0x110000)")
  | .str s => if s = [0xFFFE] then .undefined else .chars s
  | .wrong => .raise (.typeError "character mapping must return integer, None or str")
  | .raises e l => if R e l then .undefined else .raise e

def specL (R : PyExc → Bool → Bool) : CmMap → Nat → CmOut
  | .str t => fun x => cmStrSpec t (x % 256)
  | .map m => fun x => cmMapSpecL R (m x)

def CharmapDecodeExactL (R : PyExc → Bool → Bool) : Prop :=
  ∀ (mp : CmMap) (H : DH) (b : Bytes) (fuel : Nat), b.length < fuel →
    let pre := b.takeWhile (fun x => (specL R mp x).isChars)
    let out := pre.flatMap (fun x => cmW (specL R mp x))
    charmapDecodeC b mp.dec H fuel =
      match b.drop pre.length with
      | [] => .ok out
      | x :: _ =>
        match specL R mp x with
        | .raise e => .error e
        | _ =>
          match handlerStep H "charmap" .unknown cmReason b [] pre.length (pre.length + 1) with
          | .error e => .error e
          | .ok (hist', b', rep, newpos) =>
            (decodeDriverX mp.step H "charmap" .unknown none (fuel - pre.length - 1) b' hist' newpos
              (b'.drop newpos) (out ++ rep)).map (·.1)

def CharmapDecodeStepL (R : PyExc → Bool → Bool) : Prop :=
  ∀ (mp : CmMap) (H : DH) (fuel : Nat) (input : Bytes) (hist : List DecView) (pos x : Nat)
    (r : List Nat) (out : Str),
    decodeDriverX mp.step H "charmap" .unknown none (fuel + 1) input hist pos (x :: r) out =
      match specL R mp x with
      | .chars w => decodeDriverX mp.step H "charmap" .unknown none fuel input hist (pos + 1) r (out ++ w)
      | .undefined =>
        match handlerStep H "charmap" .unknown cmReason input hist pos (pos + 1) with
        | .error e => .error e
        | .ok (hist', input', rep, newpos) =>
          decodeDriverX mp.step H "charmap" .unknown none fuel input' hist' newpos (input'.drop newpos)
            (out ++ rep)
      | .raise e => .error e

def CharmapDecodeStrictL (R : PyExc → Bool → Bool) : Prop :=
  ∀ (mp : CmMap) (b : Bytes) (fuel : Nat), b.length < fuel →
    let pre := b.takeWhile (fun x => (specL R mp x).isChars)
    charmapDecodeC b mp.dec (.std .strict) fuel =
      match b.drop pre.length with
      | [] => .ok (pre.flatMap (fun x => cmW (specL R mp x)))
      | x :: _ =>
        match specL R mp x with
        | .raise e => .error e
        | _ => .error (decodeError "charmap" b pre.length (pre.length + 1) cmReason)

def CharmapDecodeStdL (R : PyExc → Bool → Bool) : Prop :=
  ∀ (mp : CmMap) (b : Bytes) (fuel : Nat), b.length < fuel → (∀ x ∈ b, ∀ e, specL R mp x ≠ .raise e) →
    let g (u : Nat → Str) : Str := b.flatMap (fun x => match specL R mp x with | .undefined => u x | o => cmW o)
    charmapDecodeC b mp.dec (.std .ignore) fuel = .ok (g fun _ => []) ∧
    charmapDecodeC b mp.dec (.std .replace) fuel = .ok (g fun _ => [0xfffd]) ∧
    charmapDecodeC b mp.dec (.std .backslashreplace) fuel = .ok (g fun x => [92, 120] ++ hexDigits 2 x) ∧
    ((∀ x ∈ b, specL R mp x = .undefined → 128 ≤ x) →
      charmapDecodeC b mp.dec (.std .surrogateescape) fuel = .ok (g fun x => [x + 0xdc00]))

theorem specL_eq : specL excMatchesLookup = CmMap.spec := by
  funext mp x
  cases mp with
  | str t => rfl
  | map m => simp only [specL, CmMap.spec]; cases m x <;> rfl

theorem charmapDecodeExactL_iff : CharmapDecodeExactL excMatchesLookup ↔ CharmapDecodeExact := by
  unfold CharmapDecodeExactL CharmapDecodeExact
  rw [specL_eq]
  exact Iff.rfl

theorem charmapDecodeStepL_iff : CharmapDecodeStepL excMatchesLookup ↔ CharmapDecodeStep := by
  unfold CharmapDecodeStepL CharmapDecodeStep
  rw [specL_eq]
  exact Iff.rfl

theorem charmapDecodeStrictL_iff : CharmapDecodeStrictL excMatchesLookup ↔ CharmapDecodeStrict := by
  unfold CharmapDecodeStrictL CharmapDecodeStrict
  rw [specL_eq]
  exact Iff.rfl

theorem charmapDecodeStdL_iff : CharmapDecodeStdL excMatchesLookup ↔ CharmapDecodeStd := by
  unfold CharmapDecodeStdL CharmapDecodeStd
  rw [specL_eq]
  exact Iff.rfl

theorem decExact_keep_rejects (R : PyExc → Bool → Bool) (hR : KeepsIndex R) : ¬CharmapDecodeExactL R := by
  intro h
  have h1 := h (.map (rmap (.indexError "x"))) (.std .ignore) [0] 2 (by decide)
  unfold KeepsIndex at hR
  simp only [specL, cmMapSpecL, rmap, hR, Bool.false_eq_true, ite_true, ite_false] at h1
  all_goals exact absurd h1 (by decide)

theorem decExact_clear_rejects (R : PyExc → Bool → Bool) (hR : ClearsValue R) : ¬CharmapDecodeExactL R := by
  intro h
  have h1 := h (.map (rmap (.valueError "boom"))) (.std .strict) [0] 2 (by decide)
  unfold ClearsValue at hR
  simp only [specL, cmMapSpecL, rmap, hR, Bool.false_eq_true, ite_true, ite_false] at h1
  all_goals exact absurd h1 (by decide)

/-- What `unicodeobj-codec-charmap-decode-exact` said before this fix: a `LookupError` from
`__getitem__` propagates. False on 3.15.2: `IndexError` is undefined (`ignore` drops the byte). -/
theorem charmapDecodeExact_lookup_firstReading_false : ¬CharmapDecodeExactL lkNever :=
  decExact_keep_rejects _ wrong_rules.1

theorem decExact_rejects :
    ¬CharmapDecodeExactL lkNever ∧ ¬CharmapDecodeExactL lkExact ∧ ¬CharmapDecodeExactL lkKeyOnly ∧
    ¬CharmapDecodeExactL lkAll :=
  ⟨decExact_keep_rejects _ wrong_rules.1, decExact_keep_rejects _ wrong_rules.2.1,
    decExact_keep_rejects _ wrong_rules.2.2.1, decExact_clear_rejects _ wrong_rules.2.2.2.1⟩

theorem decStep_keep_rejects (R : PyExc → Bool → Bool) (hR : KeepsIndex R) : ¬CharmapDecodeStepL R := by
  intro h
  have h1 := h (.map (rmap (.indexError "x"))) (.std .ignore) 1 [0] [] 0 0 [] []
  unfold KeepsIndex at hR
  simp only [specL, cmMapSpecL, rmap, hR, Bool.false_eq_true, ite_true, ite_false] at h1
  all_goals exact absurd h1 (by decide)

theorem decStep_clear_rejects (R : PyExc → Bool → Bool) (hR : ClearsValue R) : ¬CharmapDecodeStepL R := by
  intro h
  have h1 := h (.map (rmap (.valueError "boom"))) (.std .ignore) 1 [0] [] 0 0 [] []
  unfold ClearsValue at hR
  simp only [specL, cmMapSpecL, rmap, hR, Bool.false_eq_true, ite_true, ite_false] at h1
  all_goals exact absurd h1 (by decide)

/-- What `unicodeobj-codec-charmap-decode-step` said before this fix: a `LookupError` from
`__getitem__` propagates. False on 3.15.2: `IndexError` goes to the handler. -/
theorem charmapDecodeStep_lookup_firstReading_false : ¬CharmapDecodeStepL lkNever :=
  decStep_keep_rejects _ wrong_rules.1

theorem decStep_rejects :
    ¬CharmapDecodeStepL lkNever ∧ ¬CharmapDecodeStepL lkExact ∧ ¬CharmapDecodeStepL lkKeyOnly ∧
    ¬CharmapDecodeStepL lkAll :=
  ⟨decStep_keep_rejects _ wrong_rules.1, decStep_keep_rejects _ wrong_rules.2.1,
    decStep_keep_rejects _ wrong_rules.2.2.1, decStep_clear_rejects _ wrong_rules.2.2.2.1⟩

theorem decStrict_keep_rejects (R : PyExc → Bool → Bool) (hR : KeepsIndex R) : ¬CharmapDecodeStrictL R := by
  intro h
  have h1 := h (.map (rmap (.indexError "x"))) [0] 2 (by decide)
  unfold KeepsIndex at hR
  simp only [specL, cmMapSpecL, rmap, hR, Bool.false_eq_true, ite_true, ite_false] at h1
  all_goals exact absurd h1 (by decide)

theorem decStrict_clear_rejects (R : PyExc → Bool → Bool) (hR : ClearsValue R) : ¬CharmapDecodeStrictL R := by
  intro h
  have h1 := h (.map (rmap (.valueError "boom"))) [0] 2 (by decide)
  unfold ClearsValue at hR
  simp only [specL, cmMapSpecL, rmap, hR, Bool.false_eq_true, ite_true, ite_false] at h1
  all_goals exact absurd h1 (by decide)

/-- What `unicodeobj-codec-charmap-decode-strict` said before this fix: a `LookupError` from
`__getitem__` propagates. False on 3.15.2: `IndexError` gives `UnicodeDecodeError`. -/
theorem charmapDecodeStrict_lookup_firstReading_false : ¬CharmapDecodeStrictL lkNever :=
  decStrict_keep_rejects _ wrong_rules.1

theorem decStrict_rejects :
    ¬CharmapDecodeStrictL lkNever ∧ ¬CharmapDecodeStrictL lkExact ∧ ¬CharmapDecodeStrictL lkKeyOnly ∧
    ¬CharmapDecodeStrictL lkAll :=
  ⟨decStrict_keep_rejects _ wrong_rules.1, decStrict_keep_rejects _ wrong_rules.2.1,
    decStrict_keep_rejects _ wrong_rules.2.2.1, decStrict_clear_rejects _ wrong_rules.2.2.2.1⟩

/-- `CharmapDecodeStd` assumes no byte's lookup raises, so under a rule that propagates more it only
says less (`CharmapDecodeStdL lkNever` holds: its hypothesis excludes every raising lookup). The
rule that clears too much is rejected. -/
theorem decStd_clear_rejects (R : PyExc → Bool → Bool) (hR : ClearsValue R) : ¬CharmapDecodeStdL R := by
  intro h
  unfold ClearsValue at hR
  have h1 := (h (.map (rmap (.valueError "boom"))) [0] 2 (by decide) (by
    intro x _ e
    simp [specL, cmMapSpecL, rmap, hR])).1
  simp only [specL, cmMapSpecL, rmap, hR, Bool.false_eq_true, ite_true, ite_false] at h1
  all_goals exact absurd h1 (by decide)

/-! ## `str.translate` (`FastTranslateExact`, `TranslateCharmapWhole`, `TranslateDocReading`,
`TranslateBadItem`) -/

def trSpecL (R : PyExc → Bool → Bool) (c : Nat) : MapItem → TrOut
  | .missing => .chars [c]
  | .pyNone => .deleted
  | .int v => if 0 ≤ v ∧ v ≤ 0x10FFFF then .chars [v.toNat]
      else .raise (.valueError "character mapping must be in range(0x110000)")
  | .str s => .chars s
  | .wrong => .raise (.typeError "character mapping must return integer, None or str")
  | .raises e l => if R e l then .chars [c] else .raise e

def isDelL (R : PyExc → Bool → Bool) (m : Mapping) (c : Nat) : Bool := trSpecL R c (m c) == .deleted

def fastSpecL (R : PyExc → Bool → Bool) (m : Mapping) (ignore : Bool) (s : Str) (out : Str) (pos : Nat) :
    Py (Bool × Str × Nat) :=
  let k := (s.takeWhile fun c => fastOk ignore (trSpecL R c (m c))).length
  let w := (s.take k).flatMap fun c => trImg (trSpecL R c (m c))
  match s.drop k with
  | [] => .ok (true, out ++ w, pos + k)
  | c :: _ =>
    match trSpecL R c (m c) with
    | .raise e => .error e
    | _ => .ok (false, out ++ w, pos + k)

def FastTranslateExactL (R : PyExc → Bool → Bool) : Prop :=
  ∀ (m : Mapping) (ignore : Bool) (s : Str), (∀ c ∈ s, c < 128) →
    (fastTranslateLoopX (pureH m) ignore s (fun _ => 0xff) [] 0 []).map
        (fun r => (r.1, r.2.1, r.2.2.1)) = fastSpecL R m ignore s [] 0

def TranslateStepL (R : PyExc → Bool → Bool) : Prop :=
  ∀ (m : Mapping) (H : TH) (input : Str) (fuel i ch : Nat) (cs out hist : List Nat)
    (th : List TransView),
    input.drop i = ch :: cs →
    translateLoopX (pureH m) H input (fuel + 1) i (ch :: cs) out hist th =
      match trSpecL R ch (m ch) with
      | .raise e => .error e
      | .chars w => translateLoopX (pureH m) H input fuel (i + 1) cs (out ++ w) (hist ++ [ch]) th
      | .deleted =>
        match cs.drop (cs.takeWhile (isDelL R m)).length with
        | [] => trResume m H input fuel i (i + 1 + cs.length) [] out (hist ++ ch :: cs) th
        | c :: r =>
          match trSpecL R c (m c) with
          | .raise e => .error e
          | _ =>
            trResume m H input fuel i (i + 1 + (cs.takeWhile (isDelL R m)).length) (c :: r) out
              (hist ++ ch :: cs.take ((cs.takeWhile (isDelL R m)).length + 1)) th

def TranslateCharmapWholeL (R : PyExc → Bool → Bool) : Prop :=
  (∀ (H : TH) (s : Str) (fuel : Nat),
    translateCharmapC none H s fuel = .error (.typeError "bad argument type for built-in operation")) ∧
  (∀ (m : MapH) (H : TH) (fuel : Nat), translateCharmapC (some m) H [] fuel = .ok []) ∧
  TranslateFastSlowAll ∧ TranslateStepL R ∧
  (∀ (m : Mapping) (H : TH) (input : Str) (fuel i : Nat) (out hist : List Nat) (th : List TransView),
    translateLoopX (pureH m) H input (fuel + 1) i [] out hist th = .ok out) ∧
  (∀ (m : Mapping) (input : Str) (fuel i collend : Nat) (rest out hist : List Nat)
    (th : List TransView) (name : String),
    trResume m (.named name none) input fuel i collend rest out hist th =
      .error (.named "LookupError" s!"unknown error handler name '{cfmtS400 name}'")) ∧
  (∀ (m : Mapping) (input : Str) (fuel i collend : Nat) (rest out hist : List Nat)
    (th : List TransView),
    trResume m .strict input fuel i collend rest out hist th = .error (translateError input i collend))

theorem trSpecL_eq : trSpecL excMatchesLookup = trSpec := by
  funext c it
  cases it <;> rfl

theorem isDelL_eq : isDelL excMatchesLookup = isDel := by
  funext m c
  simp only [isDelL, isDel, trSpecL_eq]

theorem fastSpecL_eq : fastSpecL excMatchesLookup = fastSpec := by
  funext m ignore s out pos
  simp only [fastSpecL, fastSpec, trSpecL_eq]
  rfl

theorem fastTranslateExactL_iff : FastTranslateExactL excMatchesLookup ↔ FastTranslateExact := by
  unfold FastTranslateExactL FastTranslateExact
  rw [fastSpecL_eq]

theorem translateStepL_iff : TranslateStepL excMatchesLookup ↔ TranslateStep := by
  unfold TranslateStepL TranslateStep
  rw [trSpecL_eq, isDelL_eq]
  exact Iff.rfl

theorem translateCharmapWholeL_iff : TranslateCharmapWholeL excMatchesLookup ↔ TranslateCharmapWhole := by
  unfold TranslateCharmapWholeL TranslateCharmapWhole
  rw [translateStepL_iff]

theorem trStep_keep_rejects (R : PyExc → Bool → Bool) (hR : KeepsIndex R) : ¬TranslateStepL R := by
  intro h
  have h1 := h (rmap (.indexError "x")) .strict [97] 1 0 97 [] [] [] [] rfl
  unfold KeepsIndex at hR
  simp only [trSpecL, rmap, hR, Bool.false_eq_true, ite_true, ite_false] at h1
  all_goals exact absurd h1 (by decide)

theorem trStep_clear_rejects (R : PyExc → Bool → Bool) (hR : ClearsValue R) : ¬TranslateStepL R := by
  intro h
  have h1 := h (rmap (.valueError "boom")) .strict [97] 1 0 97 [] [] [] [] rfl
  unfold ClearsValue at hR
  simp only [trSpecL, rmap, hR, Bool.false_eq_true, ite_true, ite_false] at h1
  all_goals exact absurd h1 (by decide)

theorem trWhole_keep_rejects (R : PyExc → Bool → Bool) (hR : KeepsIndex R) : ¬TranslateCharmapWholeL R :=
  fun h => trStep_keep_rejects R hR h.2.2.2.1

theorem trWhole_clear_rejects (R : PyExc → Bool → Bool) (hR : ClearsValue R) : ¬TranslateCharmapWholeL R :=
  fun h => trStep_clear_rejects R hR h.2.2.2.1

/-- What `unicodeobj-text-translate-charmap-whole` said before this fix: a `LookupError` from
`__getitem__` propagates. False on 3.15.2: `'a'.translate` with `IndexError` gives `'a'`. -/
theorem translateCharmapWhole_lookup_firstReading_false : ¬TranslateCharmapWholeL lkNever :=
  trWhole_keep_rejects _ wrong_rules.1

theorem trWhole_rejects :
    ¬TranslateCharmapWholeL lkNever ∧ ¬TranslateCharmapWholeL lkExact ∧
    ¬TranslateCharmapWholeL lkKeyOnly ∧ ¬TranslateCharmapWholeL lkAll :=
  ⟨trWhole_keep_rejects _ wrong_rules.1, trWhole_keep_rejects _ wrong_rules.2.1,
    trWhole_keep_rejects _ wrong_rules.2.2.1, trWhole_clear_rejects _ wrong_rules.2.2.2.1⟩

theorem fast_keep_rejects (R : PyExc → Bool → Bool) (hR : KeepsIndex R) : ¬FastTranslateExactL R := by
  intro h
  have h1 := h (rmap (.indexError "x")) false [97] (by decide)
  unfold KeepsIndex at hR
  simp only [fastSpecL, trSpecL, rmap, hR, Bool.false_eq_true, ite_true, ite_false] at h1
  all_goals exact absurd h1 (by decide)

theorem fast_clear_rejects (R : PyExc → Bool → Bool) (hR : ClearsValue R) : ¬FastTranslateExactL R := by
  intro h
  have h1 := h (rmap (.valueError "boom")) false [97] (by decide)
  unfold ClearsValue at hR
  simp only [fastSpecL, trSpecL, rmap, hR, Bool.false_eq_true, ite_true, ite_false] at h1
  all_goals exact absurd h1 (by decide)

/-- What `unicodeobj-text-translate-fast-exact` said before this fix: a `LookupError` from
`__getitem__` stops the fast path with that exception. False on 3.15.2: `IndexError` keeps the
character. -/
theorem fastTranslateExact_lookup_firstReading_false : ¬FastTranslateExactL lkNever :=
  fast_keep_rejects _ wrong_rules.1

theorem fast_rejects :
    ¬FastTranslateExactL lkNever ∧ ¬FastTranslateExactL lkExact ∧ ¬FastTranslateExactL lkKeyOnly ∧
    ¬FastTranslateExactL lkAll :=
  ⟨fast_keep_rejects _ wrong_rules.1, fast_keep_rejects _ wrong_rules.2.1,
    fast_keep_rejects _ wrong_rules.2.2.1, fast_clear_rejects _ wrong_rules.2.2.2.1⟩

/-- `docImage` with the rule as a parameter; `ItemOk` (which answers the docstring allows) stays. -/
def docImageL (R : PyExc → Bool → Bool) (m : Mapping) (c : Nat) : Str :=
  match m c with
  | .missing => [c]
  | .pyNone => []
  | .int v => [v.toNat]
  | .str s => s
  | .raises e l => if R e l then [c] else []
  | _ => []

def TranslateDocReadingL (R : PyExc → Bool → Bool) : Prop :=
  ∀ (m : Mapping) (s : Str), (∀ c ∈ s, ItemOk (m c)) →
    translateCharmapX (pureH m) .ignore s (s.length + 1) = .ok (s.flatMap (docImageL R m))

theorem docImageL_eq : docImageL excMatchesLookup = docImage := by
  funext m c
  simp only [docImageL, docImage]
  cases m c <;> rfl

theorem translateDocReadingL_iff : TranslateDocReadingL excMatchesLookup ↔ TranslateDocReading := by
  unfold TranslateDocReadingL TranslateDocReading
  rw [docImageL_eq]

theorem tr_ignore_index : translateCharmapX (pureH (rmap (.indexError "x"))) .ignore [97] 2 = .ok [97] := by
  decide

/-- With `ItemOk` fixed, a rule that clears too much agrees with CPython on every allowed answer, so
`TranslateDocReading` rejects the rules that clear too little (no theorem here pins the rules that clear too much). -/
theorem doc_keep_rejects (R : PyExc → Bool → Bool) (hR : KeepsIndex R) : ¬TranslateDocReadingL R := by
  intro h
  have h1 := h (rmap (.indexError "x")) [97] (by intro c _; simp [rmap, ItemOk, excMatchesLookup])
  unfold KeepsIndex at hR
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, docImageL, rmap, hR, Bool.false_eq_true, ite_true, ite_false] at h1
  all_goals exact absurd h1 (by decide)

theorem doc_rejects :
    ¬TranslateDocReadingL lkNever ∧ ¬TranslateDocReadingL lkExact ∧ ¬TranslateDocReadingL lkKeyOnly :=
  ⟨doc_keep_rejects _ wrong_rules.1, doc_keep_rejects _ wrong_rules.2.1,
    doc_keep_rejects _ wrong_rules.2.2.1⟩

def badItemL (R : PyExc → Bool → Bool) : MapItem → Option PyExc
  | .int v =>
    if v < 0 ∨ v > maxUnicode then some (.valueError "character mapping must be in range(0x110000)")
    else none
  | .wrong => some (.typeError "character mapping must return integer, None or str")
  | .raises e l => if R e l then none else some e
  | _ => none

def TranslateBadItemL (R : PyExc → Bool → Bool) : Prop :=
  ∀ (m : Mapping) (pre : Str) (c : Nat) (post : Str) (e : PyExc), (∀ x ∈ pre, ItemOk (m x)) →
    badItemL R (m c) = some e →
    translateCharmapX (pureH m) .ignore (pre ++ c :: post) ((pre ++ c :: post).length + 1) = .error e

theorem badItemL_eq : badItemL excMatchesLookup = badItem := by
  funext it
  cases it <;> rfl

theorem translateBadItemL_iff : TranslateBadItemL excMatchesLookup ↔ TranslateBadItem := by
  unfold TranslateBadItemL TranslateBadItem
  rw [badItemL_eq]

theorem badItem_keep_rejects (R : PyExc → Bool → Bool) (hR : KeepsIndex R) : ¬TranslateBadItemL R := by
  intro h
  unfold KeepsIndex at hR
  have h1 := h (rmap (.indexError "x")) [] 97 [] (.indexError "x") (by simp) (by simp [badItemL, rmap, hR])
  have h2 := tr_ignore_index
  simp only [List.nil_append, List.length_singleton] at h1
  rw [h1] at h2
  all_goals cases h2

/-- What `unicodeobj-text-translate-bad-item` said before this fix: an exception from `__getitem__`
decides the result whatever its class. False on 3.15.2: `'a'.translate` with `IndexError` is
`'a'`. -/
theorem translateBadItem_lookup_firstReading_false : ¬TranslateBadItemL lkNever :=
  badItem_keep_rejects _ wrong_rules.1

theorem badItem_rejects :
    ¬TranslateBadItemL lkNever ∧ ¬TranslateBadItemL lkExact ∧ ¬TranslateBadItemL lkKeyOnly :=
  ⟨badItem_keep_rejects _ wrong_rules.1, badItem_keep_rejects _ wrong_rules.2.1,
    badItem_keep_rejects _ wrong_rules.2.2.1⟩

end PyLean.UnicodeObj.LookupWrong
