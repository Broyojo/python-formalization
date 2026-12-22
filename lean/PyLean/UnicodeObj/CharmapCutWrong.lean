import PyLean.UnicodeObj.CodecCharmapEncThm
import PyLean.UnicodeObj.MethCutWrong

/-!
The `%.400s` cut of a type name in `charmapencode_lookup` ("character mapping must return integer,
bytes or None, not %.400s", Objects/unicodeobject.c:8745-8747), in the charmap encoder entries,
and wrong cuts they reject.

`CharmapEncodeErrorBy W` and `CharmapEncodeStepBy W` are `CharmapEncodeError` and
`CharmapEncodeStep` with the type name of a wrong answer shown by `W 400`; at `tpCutS` (CPython's
cut: whole characters within 400 UTF-8 bytes) they are the registered statements
(`charmapEncodeErrorBy_cut`, `charmapEncodeStepBy_cut`). The wrong readings are those of
`CutWrong`: no cut (`cutNone`, what these entries said before 2026-12-22), 400 code points
(`cutChars`), and 400 bytes with the cut sequence replaced by U+FFFD (`cutRepl`).

Witness `nmSt 400`, `'A' * 399 + 'é' + 'B' * 10`, the type of a mapping's answer: on CPython 3.15.2
`codecs.charmap_encode('a', 'strict', m)` with `m[97]` an instance of it shows 399 characters
(difftest slice `codec`, the `REG_OBJ_NAMES` classes: 450 ASCII characters, a 2- or 4-byte
character straddling byte 400, a 3-byte one ending there).
-/

namespace PyLean.UnicodeObj.CutWrong

open PyLean PyLean.UnicodeObj

/-- `ceItemSpec` with the type name shown by `W 400`. -/
def ceItemSpecW (W : Nat → String → String) : EncItem → CeOut
  | .missing | .pyNone => .undefined
  | .int v => if 0 ≤ v ∧ v ≤ 255 then .bytes [v.toNat] else .raise (.typeError "character mapping must be in range(256)")
  | .bytes b => .bytes b
  | .wrong t => .raise (.typeError s!"character mapping must return integer, bytes or None, not {W 400 t}")
  | .raises e l => if excMatchesLookup e l then .undefined else .raise e

def ceSpecW (W : Nat → String → String) : EncMap → Nat → CeOut
  | .map m => fun c => ceItemSpecW W (m c)
  | .trie t => fun c => match encodingMapLookup c t with | some r => .bytes [r] | none => .undefined

def ceThroughW (W : Nat → String → String) (mp : EncMap) (bad : PyExc) (l : List Nat) : Py Bytes :=
  let k := (l.takeWhile (fun c => (ceSpecW W mp c).isBytes)).length
  match l.drop k with
  | [] => .ok (l.flatMap (fun c => (ceSpecW W mp c).bytesOf))
  | c :: _ => match ceSpecW W mp c with | .raise e => .error e | _ => .error bad

/-- `CharmapEncodeError` with the type name shown by `W 400`. -/
def CharmapEncodeErrorBy (W : Nat → String → String) : Prop :=
  ∀ (input : Str) (mp : EncMap) (H : EH) (nameOf : Nat → Option Str) (hist : List EncView) (pos : Nat),
    let tail := input.drop (pos + 1)
    let n := (tail.takeWhile (fun c => (ceSpecW W mp c).isUndef)).length
    let e := pos + 1 + n
    let bad := encodeError "charmap" input pos e cmReason
    let run := (input.drop pos).take (e - pos)
    let wr (l : List Nat) (h' : List EncView) (np : Nat) : Py (List EncView × Bytes × Nat) :=
      return (h', ← ceThroughW W mp bad l, np)
    charmapEncodingErrorX input mp H nameOf hist pos =
      match (tail.drop n).head?.map (ceSpecW W mp) with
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

/-- `CharmapEncodeStep` with the type name shown by `W 400`. -/
def CharmapEncodeStepBy (W : Nat → String → String) : Prop :=
  (∀ (input : Str) (mp : EncMap) (H : EH) (nameOf : Nat → Option Str) (fuel : Nat)
      (hist : List EncView) (pos c : Nat) (cs : List Nat) (out : Bytes),
    charmapEncodeLoopX input mp H nameOf (fuel + 1) hist pos (c :: cs) out =
      match ceSpecW W mp c with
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

theorem ceSpecW_cut (mp : EncMap) (c : Nat) : ceSpecW tpCutS mp c = ceSpec mp c := by
  cases mp with
  | trie t => rfl
  | map m => simp only [ceSpecW, ceSpec]; cases m c <;> rfl

theorem ceSpecW_eq : ceSpecW tpCutS = ceSpec := funext fun mp => funext fun c => ceSpecW_cut mp c

theorem ceThroughW_eq : ceThroughW tpCutS = ceThrough := by
  funext mp bad l
  unfold ceThroughW ceThrough
  rw [ceSpecW_eq]
  rfl

theorem charmapEncodeErrorBy_cut : CharmapEncodeErrorBy tpCutS ↔ CharmapEncodeError := by
  unfold CharmapEncodeErrorBy CharmapEncodeError
  rw [ceSpecW_eq, ceThroughW_eq]
  exact Iff.rfl

theorem charmapEncodeStepBy_cut : CharmapEncodeStepBy tpCutS ↔ CharmapEncodeStep := by
  unfold CharmapEncodeStepBy CharmapEncodeStep
  rw [ceSpecW_eq]
  exact Iff.rfl

theorem nmSt400_lens :
    (tpCutS 400 (nmSt 400)).length = 399 ∧ (cutNone 400 (nmSt 400)).length = 410 ∧
    (cutChars 400 (nmSt 400)).length = 400 ∧ (cutRepl 400 (nmSt 400)).length = 400 := by
  simp only [tpCutS, cutNone, cutChars, cutRepl, nmSt, String.length_ofList, String.toList_ofList]
  decide +kernel

theorem wrong400 : Wrong cutNone 400 ∧ Wrong cutChars 400 ∧ Wrong cutRepl 400 := by
  have := nmSt400_lens
  unfold Wrong
  omega

/-- A mapping whose answer for every character is an instance of the class `nmSt 400`. -/
def mWrong : EncMap := .map fun _ => .wrong (nmSt 400)

/-- `0` undefined, then every other character an instance of the class `nmSt 400`. -/
def mUndefWrong : EncMap := .map fun c => if c = 0 then .missing else .wrong (nmSt 400)

theorem step_rejects_of (W : Nat → String → String) (hW : Wrong W 400) : ¬CharmapEncodeStepBy W := by
  intro h
  have h1 : charmapEncodeLoopX [0] mWrong (.std .strict) (fun _ => none) 1 [] 0 [0] [] =
      .error (.typeError s!"character mapping must return integer, bytes or None, not {W 400 (nmSt 400)}") :=
    (h.1 [0] mWrong (.std .strict) (fun _ => none) 0 [] 0 0 [] []).trans rfl
  have h2 : charmapEncodeLoopX [0] mWrong (.std .strict) (fun _ => none) 1 [] 0 [0] [] =
      .error (.typeError s!"character mapping must return integer, bytes or None, not {tpCutS 400 (nmSt 400)}") :=
    (charmapEncodeStep_proven.1 [0] mWrong (.std .strict) (fun _ => none) 0 [] 0 0 [] []).trans rfl
  have h3 := h1.symm.trans h2
  simp only [Except.error.injEq, PyExc.typeError.injEq] at h3
  have hl := congrArg String.length h3
  simp only [String.length_append, ts] at hl
  have := nmSt400_lens.1
  unfold Wrong at hW
  omega

/-- What `unicodeobj-codec-charmap-encode-step` said before 2026-12-22 (review b746cf18): the type
name uncut. False on 3.15.2: an answer of class `nmSt 400` shows 399 characters. -/
theorem charmapEncodeStep_firstReading_false : ¬CharmapEncodeStepBy cutNone :=
  step_rejects_of _ wrong400.1

theorem step_rejects :
    ¬CharmapEncodeStepBy cutNone ∧ ¬CharmapEncodeStepBy cutChars ∧ ¬CharmapEncodeStepBy cutRepl :=
  ⟨step_rejects_of _ wrong400.1, step_rejects_of _ wrong400.2.1, step_rejects_of _ wrong400.2.2⟩

theorem error_rejects_of (W : Nat → String → String) (hW : Wrong W 400) :
    ¬CharmapEncodeErrorBy W := by
  intro h
  have h1 : charmapEncodingErrorX [0, 1] mUndefWrong (.std .strict) (fun _ => none) [] 0 =
      .error (.typeError s!"character mapping must return integer, bytes or None, not {W 400 (nmSt 400)}") :=
    (h [0, 1] mUndefWrong (.std .strict) (fun _ => none) [] 0).trans rfl
  have h2 : charmapEncodingErrorX [0, 1] mUndefWrong (.std .strict) (fun _ => none) [] 0 =
      .error (.typeError s!"character mapping must return integer, bytes or None, not {tpCutS 400 (nmSt 400)}") :=
    (charmapEncodeError_proven [0, 1] mUndefWrong (.std .strict) (fun _ => none) [] 0).trans rfl
  have h3 := h1.symm.trans h2
  simp only [Except.error.injEq, PyExc.typeError.injEq] at h3
  have hl := congrArg String.length h3
  simp only [String.length_append, ts] at hl
  have := nmSt400_lens.1
  unfold Wrong at hW
  omega

/-- What `unicodeobj-codec-charmap-encode-error` said before 2026-12-22: the type name uncut. False
on 3.15.2: the character after an undefined one answering an instance of class `nmSt 400` shows 399
characters. -/
theorem charmapEncodeError_firstReading_false : ¬CharmapEncodeErrorBy cutNone :=
  error_rejects_of _ wrong400.1

theorem error_rejects :
    ¬CharmapEncodeErrorBy cutNone ∧ ¬CharmapEncodeErrorBy cutChars ∧ ¬CharmapEncodeErrorBy cutRepl :=
  ⟨error_rejects_of _ wrong400.1, error_rejects_of _ wrong400.2.1, error_rejects_of _ wrong400.2.2⟩

end PyLean.UnicodeObj.CutWrong
