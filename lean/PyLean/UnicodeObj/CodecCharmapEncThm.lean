import PyLean.UnicodeObj.CodecCharmapEnc

/-!
The charmap encoder (CodecCharmapEnc.lean) against the codecs documentation, for every error
handler. `ceItemSpec` is what a mapping's answer means for a character (written from the
documentation of `codecs.charmap_encode` and the codec tutorial in `Lib/encodings`): an int in
`range(256)` is that byte, bytes are copied, `None`, a missing key or a `LookupError` is undefined,
an int out of range or another object a TypeError, another exception propagates. `ceThrough` is
what writing characters "through the mapping" means for the handler paths: their bytes, or the
first failure, with an undefined character raising the original `UnicodeEncodeError`.
-/

namespace PyLean.UnicodeObj

open PyLean

/-- What a character encodes to. -/
inductive CeOut where
  | bytes (b : Bytes)
  | undefined
  | raise (e : PyExc)

def CeOut.isBytes : CeOut → Bool | .bytes _ => true | _ => false
def CeOut.isUndef : CeOut → Bool | .undefined => true | _ => false
def CeOut.bytesOf : CeOut → Bytes | .bytes b => b | _ => []

/-- A mapping's answer for a character. -/
def ceItemSpec : EncItem → CeOut
  | .missing | .pyNone => .undefined
  | .int v => if 0 ≤ v ∧ v ≤ 255 then .bytes [v.toNat] else .raise (.typeError "character mapping must be in range(256)")
  | .bytes b => .bytes b
  | .wrong t => .raise (.typeError s!"character mapping must return integer, bytes or None, not {tpCutS 400 t}")
  | .raises e l => if excMatchesLookup e l then .undefined else .raise e

/-- A mapping or an `EncodingMap`. -/
def ceSpec : EncMap → Nat → CeOut
  | .map m => fun c => ceItemSpec (m c)
  | .trie t => fun c => match encodingMapLookup c t with | some r => .bytes [r] | none => .undefined

/-- Characters written through the mapping: their bytes, or the first failure. -/
def ceThrough (mp : EncMap) (bad : PyExc) (l : List Nat) : Py Bytes :=
  let k := (l.takeWhile (fun c => (ceSpec mp c).isBytes)).length
  match l.drop k with
  | [] => .ok (l.flatMap (fun c => (ceSpec mp c).bytesOf))
  | c :: _ => match ceSpec mp c with | .raise e => .error e | _ => .error bad

theorem ce_out (mp : EncMap) (c : Nat) :
    charmapencodeOutput mp c = match ceSpec mp c with
      | .bytes b => .ok (some b) | .undefined => .ok none | .raise e => .error e := by
  cases mp with
  | trie t => simp only [charmapencodeOutput, ceSpec]; cases encodingMapLookup c t <;> rfl
  | map m =>
    simp only [charmapencodeOutput, ceSpec, charmapencodeLookup]
    cases m c with
    | missing => rfl
    | pyNone => rfl
    | raises e l => cases hl : excMatchesLookup e l <;> simp [ceItemSpec, hl]
    | bytes b => rfl
    | wrong t => rfl
    | int v =>
      simp only [ceItemSpec]
      by_cases h : v < 0 ∨ v > 255
      · rw [if_pos h, if_neg (by omega)]
      · rw [if_neg h, if_pos (by omega)]

theorem collect_eq (mp : EncMap) : ∀ (l : List Nat),
    charmapCollect mp l =
      match (l.drop (l.takeWhile (fun c => (ceSpec mp c).isUndef)).length).head?.map (ceSpec mp) with
      | some (.raise x) => .error x
      | _ => .ok (l.takeWhile (fun c => (ceSpec mp c).isUndef)).length := by
  intro l
  induction l with
  | nil => rfl
  | cons c cs ih =>
    simp only [charmapCollect, ce_out]
    cases h : ceSpec mp c with
    | bytes b => simp [h, CeOut.isUndef]
    | raise e => simp [h, CeOut.isUndef]
    | undefined =>
      have hu : (ceSpec mp c).isUndef = true := by rw [h]; rfl
      simp only [List.takeWhile_cons, hu, if_true, List.length_cons, List.drop_succ_cons]
      rw [ih]
      generalize (Option.map (ceSpec mp) (List.drop (List.takeWhile (fun c => (ceSpec mp c).isUndef) cs).length cs).head?) = X
      cases X with
      | none => rfl
      | some o => cases o <;> rfl

theorem through_eq (mp : EncMap) (bad : PyExc) : ∀ (l : List Nat), charmapWriteAll mp bad l = ceThrough mp bad l := by
  intro l
  induction l with
  | nil => rfl
  | cons c cs ih =>
    simp only [charmapWriteAll, ce_out, ih]
    unfold ceThrough
    cases h : ceSpec mp c with
    | bytes b =>
      have hb : (ceSpec mp c).isBytes = true := by rw [h]; rfl
      simp only [List.takeWhile_cons, hb, if_true, List.length_cons, List.drop_succ_cons]
      simp only [List.flatMap_cons, h, CeOut.bytesOf]
      generalize List.drop (List.takeWhile (fun c => (ceSpec mp c).isBytes) cs).length cs = D
      cases D with
      | nil => rfl
      | cons d _ => dsimp only; cases ceSpec mp d <;> rfl
    | raise e => simp [h, CeOut.isBytes]
    | undefined => simp [h, CeOut.isBytes]

/-- `charmap_encoding_error`, for every handler: the run of undefined characters after `pos` is
collected (a lookup that raises on the way is the result); then `strict` raises
`UnicodeEncodeError('charmap', s, pos, e, 'character maps to <undefined>')`, `replace` writes one
`?` per character through the mapping, `ignore` nothing, `xmlcharrefreplace` `&#N;` through the
mapping, and any other handler is called once over `pos..e`: bytes are copied, a str goes through
the mapping, and encoding resumes at the position it returns. Through the mapping, an undefined
character raises the original `UnicodeEncodeError`. -/
def CharmapEncodeError : Prop :=
  ∀ (input : Str) (mp : EncMap) (H : EH) (nameOf : Nat → Option Str) (hist : List EncView) (pos : Nat),
    let tail := input.drop (pos + 1)
    let n := (tail.takeWhile (fun c => (ceSpec mp c).isUndef)).length
    let e := pos + 1 + n
    let bad := encodeError "charmap" input pos e cmReason
    let run := (input.drop pos).take (e - pos)
    let wr (l : List Nat) (h' : List EncView) (np : Nat) : Py (List EncView × Bytes × Nat) :=
      return (h', ← ceThrough mp bad l, np)
    charmapEncodingErrorX input mp H nameOf hist pos =
      match (tail.drop n).head?.map (ceSpec mp) with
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

theorem charmapEncodeError_proven : CharmapEncodeError := by
  intro input mp H nameOf hist pos
  dsimp only
  unfold charmapEncodingErrorX
  rw [collect_eq]
  generalize (input.drop (pos + 1)).takeWhile (fun c => (ceSpec mp c).isUndef) = pre
  generalize Option.map (ceSpec mp) ((input.drop (pos + 1)).drop pre.length).head? = X
  rcases X with _ | (b | _ | x)
  all_goals try rfl
  all_goals
    simp only [bind, Except.bind, pure, Except.pure, through_eq, cmReason]
    cases H with
    | std hh =>
      cases hh
      all_goals dsimp only
      all_goals try rfl
      all_goals
        cases encHandlerStep _ _ _ _ _ _ _ _ _ with
        | error x => rfl
        | ok v => obtain ⟨h', rep, np⟩ := v; cases rep <;> rfl
    | custom cb =>
      cases encHandlerStep _ _ _ _ _ _ _ _ _ with
      | error x => rfl
      | ok v => obtain ⟨h', rep, np⟩ := v; cases rep <;> rfl
    | missing nm =>
      cases encHandlerStep _ _ _ _ _ _ _ _ _ with
      | error x => rfl
      | ok v => obtain ⟨h', rep, np⟩ := v; cases rep <;> rfl

/-- The encoder's loop at any position, with any handler and history: a character whose lookup
gives bytes (or an int in `range(256)`) writes them and moves on; a lookup that raises (including
the TypeErrors for an int out of range and another type) is the result; an undefined character
goes to `charmap_encoding_error` (`CharmapEncodeError`) and the loop resumes at the position it
returns. An empty str encodes to b''; `PyUnicode_AsCharmapString` refuses an object that is not a
str and a NULL mapping with TypeError('bad argument type for built-in operation') and is otherwise
the strict encoder. -/
def CharmapEncodeStep : Prop :=
  (∀ (input : Str) (mp : EncMap) (H : EH) (nameOf : Nat → Option Str) (fuel : Nat)
      (hist : List EncView) (pos c : Nat) (cs : List Nat) (out : Bytes),
    charmapEncodeLoopX input mp H nameOf (fuel + 1) hist pos (c :: cs) out =
      match ceSpec mp c with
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

theorem charmapEncodeStep_proven : CharmapEncodeStep := by
  refine ⟨?_, fun _ _ _ _ => rfl, fun mp _ _ => by cases mp <;> rfl, fun u _ _ => by cases u <;> rfl,
    fun _ _ _ _ => rfl⟩
  intro input mp H nameOf fuel hist pos c cs out
  simp only [charmapEncodeLoopX, ce_out]
  cases ceSpec mp c <;> rfl

end PyLean.UnicodeObj
