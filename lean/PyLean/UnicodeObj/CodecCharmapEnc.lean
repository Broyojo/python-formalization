import PyLean.UnicodeObj.CodecCharmapDecThm

/-!
The charmap encoder of 3.15.2 with its `PyBytesWriter` accounting: `_PyUnicode_EncodeCharmap`
(Objects/unicodeobject.c:8977-9083), `charmapencode_output` (:8773-8831), `charmap_encoding_error`
(:8836-8974) and `PyUnicode_AsCharmapString` (:9086-9094). The lookup, `charmapencode_lookup`
(:8707-8751), is `charmapencodeLookup` (CodecCharmap.lean) over a mapping given as what its
`__getitem__` gives (`EncItem`); the `EncodingMap` that `codecs.charmap_build` makes is
`encodingMapLookup` over the trie.

`CmW` is the writer: the bytes written (`respos` is their number) and `writer->size`, with `fits`
recording whether every write stayed inside it. Each write first resizes when the size read
before it is smaller than `respos` plus the bytes to write, to `max(required, 2 * size)`
(`charmapencode_resize`, :8754-8761; `PyBytesWriter_Resize` sets the size, bytesobject.c:3959-3978).
The `EncodingMap` loop keeps `outsize` in a local (:9026-9027), refreshed after a resize and after
an error (:9041-9042, :9054-9055); `cmEncTrie` carries it as `osz`. The end is
`PyBytesWriter_FinishWithSize(writer, respos)` (bytesobject.c:3865-3880), which refuses a size past
the writer's.

Scope: a mapping is a function of the character. MemoryError is not modelled.
-/

namespace PyLean.UnicodeObj

open PyLean

/-- The writer: bytes written, `writer->size`, and whether every write fitted. -/
structure CmW where
  out : Bytes
  size : Nat
  fits : Bool := true

/-- Write `b` at `respos`, after `if (outsize < requiredsize) charmapencode_resize(...)` with
`outsize` read before. -/
def cmPutAt (outsize : Nat) (w : CmW) (b : Bytes) : CmW :=
  let req := w.out.length + b.length
  let w := if outsize < req then { w with size := max req (2 * w.size) } else w
  { w with out := w.out ++ b, fits := w.fits && decide (req ≤ w.size) }

/-- `charmapencode_output`, :8773-8831: `ok true` is `enc_SUCCESS`, `ok false` `enc_FAILED`, an
error `enc_EXCEPTION`. `outsize` is read at its start (:8780). -/
def cmOutput (mapping : EncMap) (c : Nat) (w : CmW) : CmW × Py Bool :=
  let outsize := w.size
  match mapping with
  | .trie t =>
    match encodingMapLookup c t with
    | none => (w, .ok false)
    | some r => (cmPutAt outsize w [r], .ok true)
  | .map m =>
    match charmapencodeLookup m c with
    | .error e => (w, .error e)
    | .ok none => (w, .ok false)
    | .ok (some b) => (cmPutAt outsize w b, .ok true)

/-- The loops of `charmap_encoding_error` that put characters through the mapping (:8893-8901,
:8908-8922, :8954-8968): `enc_FAILED` raises `bad`. -/
def cmWriteAllW (mapping : EncMap) (bad : PyExc) : List Nat → CmW → CmW × Py Unit
  | [], w => (w, .ok ())
  | c :: cs, w =>
    match cmOutput mapping c w with
    | (w, .error e) => (w, .error e)
    | (w, .ok false) => (w, .error bad)
    | (w, .ok true) => cmWriteAllW mapping bad cs w

/-- After a run of writes: the error, or the handler's view and the new `inpos`. -/
def cmAfter (r : CmW × Py Unit) (h : List EncView) (p : Nat) : CmW × Py (List EncView × Nat) :=
  match r with
  | (w, .error e) => (w, .error e)
  | (w, .ok ()) => (w, .ok (h, p))

/-- The `default:` branch of `charmap_encoding_error` (:8925-8970) after the handler call: bytes
are copied after a resize check (:8931-8946), a str's characters go through the mapping. -/
def cmDefault (mapping : EncMap) (bad : PyExc) (w : CmW) :
    Py (List EncView × EncRep × Nat) → CmW × Py (List EncView × Nat)
  | .error e => (w, .error e)
  | .ok (hist', .bytes b, newpos) => (cmPutAt w.size w b, .ok (hist', newpos))
  | .ok (hist', .str r, newpos) => cmAfter (cmWriteAllW mapping bad r w) hist' newpos

/-- `charmap_encoding_error`, :8836-8974: the handler's view of the exception and the new
`inpos`. -/
def cmEncErr (input : Str) (mapping : EncMap) (H : EH) (nameOf : Nat → Option Str)
    (hist : List EncView) (inpos : Nat) (w : CmW) : CmW × Py (List EncView × Nat) :=
  match charmapCollect mapping (input.drop (inpos + 1)) with
  | .error e => (w, .error e)
  | .ok n =>
    let collend := inpos + 1 + n
    let bad := encodeError "charmap" input inpos collend cmReason
    let run := (input.drop inpos).take (collend - inpos)
    match H with
    | .std .strict => (w, .error bad)
    | .std .replace => cmAfter (cmWriteAllW mapping bad (List.replicate run.length 63) w) hist collend
    | .std .ignore => (w, .ok (hist, collend))
    | .std .xmlcharrefreplace => cmAfter (cmWriteAllW mapping bad (run.flatMap xmlRef) w) hist collend
    | _ => cmDefault mapping bad w (encHandlerStep H nameOf "charmap" .unknown cmReason input hist inpos collend)

/-- The generic loop of `_PyUnicode_EncodeCharmap`, :9050-9069. -/
def cmEncGen (input : Str) (mapping : EncMap) (H : EH) (nameOf : Nat → Option Str) :
    Nat → List EncView → Nat → List Nat → CmW → CmW × Py Unit
  | 0, _, _, _, w => (w, .error .modelFuel)
  | _ + 1, _, _, [], w => (w, .ok ())
  | fuel + 1, hist, pos, c :: cs, w =>
    match cmOutput mapping c w with
    | (w, .error e) => (w, .error e)
    | (w, .ok true) => cmEncGen input mapping H nameOf fuel hist (pos + 1) cs w
    | (w, .ok false) =>
      match cmEncErr input mapping H nameOf hist pos w with
      | (w, .error e) => (w, .error e)
      | (w, .ok (hist', newpos)) => cmEncGen input mapping H nameOf fuel hist' newpos (input.drop newpos) w

/-- The `EncodingMap` loop of `_PyUnicode_EncodeCharmap`, :9024-9047, with the cached `outsize`. -/
def cmEncTrie (input : Str) (t : Trie) (H : EH) (nameOf : Nat → Option Str) :
    Nat → List EncView → Nat → List Nat → Nat → CmW → CmW × Py Unit
  | 0, _, _, _, _, w => (w, .error .modelFuel)
  | _ + 1, _, _, [], _, w => (w, .ok ())
  | fuel + 1, hist, pos, c :: cs, osz, w =>
    match encodingMapLookup c t with
    | some r =>
      let req := w.out.length + 1
      let (w, osz) := if osz < req then
          let w := { w with size := max req (2 * w.size) }
          (w, w.size)
        else (w, osz)
      cmEncTrie input t H nameOf fuel hist (pos + 1) cs osz
        { w with out := w.out ++ [r], fits := w.fits && decide (req ≤ w.size) }
    | none =>
      match cmEncErr input (.trie t) H nameOf hist pos w with
      | (w, .error e) => (w, .error e)
      | (w, .ok (hist', newpos)) =>
        cmEncTrie input t H nameOf fuel hist' newpos (input.drop newpos) w.size w

/-- `_PyUnicode_EncodeCharmap`, :8977-9083 (`mapping` NULL is `none`: Latin-1). -/
def charmapEncodeC (s : Str) (mapping : Option EncMap) (H : EH) (nameOf : Nat → Option Str)
    (fuel : Nat) : Py Bytes :=
  match mapping with
  | none => ucs1EncodeC s 256 H nameOf fuel
  | some mp =>
    if s.isEmpty then .ok []
    else
      let w0 : CmW := { out := [], size := s.length }
      let r := match mp with
        | .trie t => cmEncTrie s t H nameOf fuel [] 0 s w0.size w0
        | .map _ => cmEncGen s mp H nameOf fuel [] 0 s w0
      match r with
      | (_, .error e) => .error e
      | (w, .ok ()) =>
        if w.out.length ≤ w.size then .ok w.out else .error (.valueError "size larger than allocated size")

/-- `PyUnicode_AsCharmapString`, :9086-9094 (`errors` NULL is strict). -/
def asCharmapString (u : U1Arg) (mapping : Option EncMap) (nameOf : Nat → Option Str) (fuel : Nat) :
    Py Bytes :=
  match u, mapping with
  | .str s, some mp => charmapEncodeC s (some mp) (.std .strict) nameOf fuel
  | _, _ => .error badArgument

/-! ## The writer never overflows: the 3.15 loop writes what the loop without a writer writes -/

/-- Every write so far fitted, and `respos` is within the writer. -/
def CmW.Inv (w : CmW) : Prop := w.fits = true ∧ w.out.length ≤ w.size


theorem putAt_inv (w : CmW) (b : Bytes) (h : w.Inv) :
    (cmPutAt w.size w b).Inv ∧ (cmPutAt w.size w b).out = w.out ++ b := by
  obtain ⟨h1, h2⟩ := h
  simp only [cmPutAt]
  by_cases hc : w.size < w.out.length + b.length
  · rw [if_pos hc]; simp [CmW.Inv, h1]; omega
  · rw [if_neg hc]; simp [CmW.Inv, h1]; omega

theorem cmOutput_eq (mp : EncMap) (c : Nat) (w : CmW) :
    cmOutput mp c w = match charmapencodeOutput mp c with
      | .error e => (w, .error e)
      | .ok none => (w, .ok false)
      | .ok (some b) => (cmPutAt w.size w b, .ok true) := by
  cases mp with
  | trie t => cases h : encodingMapLookup c t <;> simp [cmOutput, charmapencodeOutput, h]
  | map m =>
    unfold cmOutput charmapencodeOutput
    cases charmapencodeLookup m c with
    | error e => rfl
    | ok o => cases o <;> rfl

theorem writeAll_eq (mp : EncMap) (bad : PyExc) : ∀ (l : List Nat) (w : CmW), w.Inv →
    (cmWriteAllW mp bad l w).1.Inv ∧
    (cmWriteAllW mp bad l w).2.map (fun _ => (cmWriteAllW mp bad l w).1.out) =
      (charmapWriteAll mp bad l).map (w.out ++ ·) := by
  intro l
  induction l with
  | nil => intro w h; exact ⟨h, by simp [cmWriteAllW, charmapWriteAll, Except.map]⟩
  | cons c cs ih =>
    intro w h
    simp only [cmWriteAllW, charmapWriteAll, cmOutput_eq]
    cases charmapencodeOutput mp c with
    | error e => exact ⟨h, rfl⟩
    | ok o =>
      cases o with
      | none => exact ⟨h, rfl⟩
      | some b =>
        obtain ⟨hi, ho⟩ := putAt_inv w b h
        obtain ⟨h1, h2⟩ := ih _ hi
        refine ⟨h1, ?_⟩
        dsimp only
        rw [h2, ho]
        cases charmapWriteAll mp bad cs <;> simp [Except.map]

theorem after_eq (r : CmW × Py Unit) (w : CmW) (old : Py Bytes) (hh : List EncView) (p : Nat)
    (h1 : r.1.Inv) (h2 : r.2.map (fun _ => r.1.out) = old.map (w.out ++ ·)) :
    (cmAfter r hh p).1.Inv ∧ (cmAfter r hh p).2.map (fun (q : List EncView × Nat) => (q.1, (cmAfter r hh p).1.out, q.2)) =
      (match old with
        | .error e => (.error e : Py (List EncView × Bytes × Nat))
        | .ok v => .ok (hh, v, p)).map (fun (q : List EncView × Bytes × Nat) => (q.1, w.out ++ q.2.1, q.2.2)) := by
  obtain ⟨w', r⟩ := r
  cases r with
  | error e => cases old <;> simp_all [cmAfter, Except.map]
  | ok u => cases old <;> simp_all [cmAfter, Except.map]

theorem dflt_eq (mp : EncMap) (bad : PyExc) (w : CmW) (h : w.Inv) (r : Py (List EncView × EncRep × Nat)) :
    (cmDefault mp bad w r).1.Inv ∧
    (cmDefault mp bad w r).2.map (fun q => (q.1, (cmDefault mp bad w r).1.out, q.2)) =
      (do
        let (hist', rep, newpos) ← r
        match rep with
        | .bytes b => .ok (hist', b, newpos)
        | .str s => .ok (hist', ← charmapWriteAll mp bad s, newpos) : Py (List EncView × Bytes × Nat)).map
        (fun q => (q.1, w.out ++ q.2.1, q.2.2)) := by
  cases r with
  | error e => exact ⟨h, rfl⟩
  | ok v =>
    obtain ⟨hist', rep, newpos⟩ := v
    cases rep with
    | bytes b =>
      obtain ⟨hi, ho⟩ := putAt_inv w b h
      exact ⟨hi, by simp [cmDefault, ho, Except.map, bind, Except.bind]⟩
    | str s =>
      obtain ⟨h1, h2⟩ := writeAll_eq mp bad s w h
      have := after_eq _ w _ hist' newpos h1 h2
      have e : cmDefault mp bad w (.ok (hist', .str s, newpos)) = cmAfter (cmWriteAllW mp bad s w) hist' newpos := rfl
      rw [e]
      refine ⟨this.1, ?_⟩
      rw [this.2]
      cases hw : charmapWriteAll mp bad s <;> simp [hw, bind, Except.bind, pure, Except.pure, Except.map]

theorem encErr_eq (input : Str) (mp : EncMap) (H : EH) (nameOf : Nat → Option Str)
    (hist : List EncView) (pos : Nat) (w : CmW) (h : w.Inv) :
    (cmEncErr input mp H nameOf hist pos w).1.Inv ∧
    (cmEncErr input mp H nameOf hist pos w).2.map
        (fun p => (p.1, (cmEncErr input mp H nameOf hist pos w).1.out, p.2)) =
      (charmapEncodingErrorX input mp H nameOf hist pos).map (fun p => (p.1, w.out ++ p.2.1, p.2.2)) := by
  unfold cmEncErr charmapEncodingErrorX
  cases charmapCollect mp (input.drop (pos + 1)) with
  | error e => exact ⟨h, rfl⟩
  | ok n =>
    have wa := fun l => writeAll_eq mp (encodeError "charmap" input pos (pos + 1 + n) cmReason) l w h
    cases H with
    | std hh =>
      cases hh
      case strict => exact ⟨h, rfl⟩
      case ignore => exact ⟨h, by simp [Except.map, bind, Except.bind, pure, Except.pure]⟩
      case replace =>
        have := after_eq _ w _ hist (pos + 1 + n)
          (wa (List.replicate ((input.drop pos).take (pos + 1 + n - pos)).length 63)).1 (wa _).2
        simp only [bind, Except.bind, pure, Except.pure, cmReason] at this ⊢
        refine ⟨this.1, ?_⟩
        rw [this.2]
        cases charmapWriteAll _ _ _ <;> rfl
      case xmlcharrefreplace =>
        have := after_eq _ w _ hist (pos + 1 + n)
          (wa (((input.drop pos).take (pos + 1 + n - pos)).flatMap xmlRef)).1 (wa _).2
        simp only [bind, Except.bind, pure, Except.pure, cmReason] at this ⊢
        refine ⟨this.1, ?_⟩
        rw [this.2]
        cases charmapWriteAll _ _ _ <;> rfl
      all_goals exact dflt_eq mp _ w h _
    | custom cb => exact dflt_eq mp _ w h _
    | missing nm => exact dflt_eq mp _ w h _

/-- After the error branch: the loops continue alike. -/
theorem err_cont (input : Str) (mp : EncMap) (H : EH) (nameOf : Nat → Option Str)
    (hist : List EncView) (pos : Nat) (w : CmW) (h : w.Inv) (P : CmW → Prop)
    (cont : List EncView → Nat → CmW → CmW × Py Unit) (old : List EncView → Nat → Bytes → Py Bytes)
    (ih : ∀ hist' newpos (w' : CmW), w'.Inv →
      (cont hist' newpos w').1.Inv ∧ (cont hist' newpos w').2.map (fun _ => (cont hist' newpos w').1.out) =
        old hist' newpos w'.out) :
    (match cmEncErr input mp H nameOf hist pos w with
      | (w, .error e) => ((w, .error e) : CmW × Py Unit)
      | (w, .ok (hist', newpos)) => cont hist' newpos w).1.Inv ∧
    (match cmEncErr input mp H nameOf hist pos w with
      | (w, .error e) => ((w, .error e) : CmW × Py Unit)
      | (w, .ok (hist', newpos)) => cont hist' newpos w).2.map
      (fun _ => (match cmEncErr input mp H nameOf hist pos w with
        | (w, .error e) => ((w, .error e) : CmW × Py Unit)
        | (w, .ok (hist', newpos)) => cont hist' newpos w).1.out) =
    (match charmapEncodingErrorX input mp H nameOf hist pos with
      | .error e => .error e
      | .ok (hist', b, newpos) => old hist' newpos (w.out ++ b)) := by
  obtain ⟨e1, e2⟩ := encErr_eq input mp H nameOf hist pos w h
  generalize cmEncErr input mp H nameOf hist pos w = r at e1 e2
  obtain ⟨w', r⟩ := r
  cases r with
  | error e =>
    cases hx : charmapEncodingErrorX input mp H nameOf hist pos with
    | error e' => simp [hx, Except.map] at e2; subst e2; exact ⟨e1, rfl⟩
    | ok u => simp [hx, Except.map] at e2
  | ok v =>
    obtain ⟨hist', newpos⟩ := v
    cases hx : charmapEncodingErrorX input mp H nameOf hist pos with
    | error e' => simp [hx, Except.map] at e2
    | ok u =>
      obtain ⟨h2', bts, np⟩ := u
      simp only [hx, Except.map, Except.ok.injEq, Prod.mk.injEq] at e2
      obtain ⟨rfl, ho, rfl⟩ := e2
      dsimp only
      rw [← ho]
      exact ih _ _ w' e1

theorem gen_eq (input : Str) (mp : EncMap) (H : EH) (nameOf : Nat → Option Str) :
    ∀ (fuel : Nat) (hist : List EncView) (pos : Nat) (rest : List Nat) (w : CmW), w.Inv →
      (cmEncGen input mp H nameOf fuel hist pos rest w).1.Inv ∧
      (cmEncGen input mp H nameOf fuel hist pos rest w).2.map
          (fun _ => (cmEncGen input mp H nameOf fuel hist pos rest w).1.out) =
        charmapEncodeLoopX input mp H nameOf fuel hist pos rest w.out := by
  intro fuel
  induction fuel with
  | zero => intro hist pos rest w h; exact ⟨h, rfl⟩
  | succ fuel ih =>
    intro hist pos rest w h
    cases rest with
    | nil => exact ⟨h, rfl⟩
    | cons c cs =>
      simp only [cmEncGen, charmapEncodeLoopX, cmOutput_eq]
      cases charmapencodeOutput mp c with
      | error e => exact ⟨h, rfl⟩
      | ok o =>
        cases o with
        | some b =>
          obtain ⟨hi, ho⟩ := putAt_inv w b h
          have := ih hist (pos + 1) cs _ hi
          rw [ho] at this
          exact this
        | none =>
          exact err_cont input mp H nameOf hist pos w h (fun _ => True) _ _
            (fun hist' newpos w' hw' => ih hist' newpos (input.drop newpos) w' hw')

theorem trie_eq (input : Str) (t : Trie) (H : EH) (nameOf : Nat → Option Str) :
    ∀ (fuel : Nat) (hist : List EncView) (pos : Nat) (rest : List Nat) (w : CmW), w.Inv →
      (cmEncTrie input t H nameOf fuel hist pos rest w.size w).1.Inv ∧
      (cmEncTrie input t H nameOf fuel hist pos rest w.size w).2.map
          (fun _ => (cmEncTrie input t H nameOf fuel hist pos rest w.size w).1.out) =
        charmapEncodeLoopX input (.trie t) H nameOf fuel hist pos rest w.out := by
  intro fuel
  induction fuel with
  | zero => intro hist pos rest w h; exact ⟨h, rfl⟩
  | succ fuel ih =>
    intro hist pos rest w h
    cases rest with
    | nil => exact ⟨h, rfl⟩
    | cons c cs =>
      simp only [cmEncTrie, charmapEncodeLoopX, charmapencodeOutput]
      cases encodingMapLookup c t with
      | some r =>
        obtain ⟨h1, h2⟩ := h
        dsimp only [Option.map]
        by_cases hc : w.size < w.out.length + 1
        · rw [if_pos hc]
          have := ih hist (pos + 1) cs
            { out := w.out ++ [r], size := max (w.out.length + 1) (2 * w.size),
              fits := w.fits && decide (w.out.length + 1 ≤ max (w.out.length + 1) (2 * w.size)) }
            ⟨by simp [h1]; omega, by simp; omega⟩
          exact this
        · rw [if_neg hc]
          have := ih hist (pos + 1) cs
            { out := w.out ++ [r], size := w.size, fits := w.fits && decide (w.out.length + 1 ≤ w.size) }
            ⟨by simp [h1]; omega, by simp; omega⟩
          exact this
      | none =>
        exact err_cont input (.trie t) H nameOf hist pos w h (fun _ => True) _ _
          (fun hist' newpos w' hw' => ih hist' newpos (input.drop newpos) w' hw')

/-- The loop `_PyUnicode_EncodeCharmap` runs on a non-empty string. -/
def cmEncRun (s : Str) (mp : EncMap) (H : EH) (nameOf : Nat → Option Str) (fuel : Nat) : CmW × Py Unit :=
  match mp with
  | .trie t => cmEncTrie s t H nameOf fuel [] 0 s s.length { out := [], size := s.length }
  | .map _ => cmEncGen s mp H nameOf fuel [] 0 s { out := [], size := s.length }

theorem charmapEncodeC_run (s : Str) (mp : EncMap) (H : EH) (nameOf : Nat → Option Str) (fuel : Nat)
    (hs : s ≠ []) :
    charmapEncodeC s (some mp) H nameOf fuel =
      match cmEncRun s mp H nameOf fuel with
      | (_, .error e) => .error e
      | (w, .ok ()) =>
        if w.out.length ≤ w.size then .ok w.out else .error (.valueError "size larger than allocated size") := by
  have : s.isEmpty = false := by cases s <;> simp_all
  simp only [charmapEncodeC, this, Bool.false_eq_true, if_false]
  cases mp <;> rfl

/-- `_PyUnicode_EncodeCharmap` for every non-empty str, every mapping (an `EncodingMap` or any
other mapping) and every error handler, standard, missing, or a user function called any number of
times that returns bytes or str of any length and any position: every write stays inside the
`PyBytesWriter` (each is preceded by its resize check, and the `EncodingMap` loop's cached
`outsize` is the writer's size whenever it is read), `respos` never passes the writer's size, so
`PyBytesWriter_FinishWithSize` never refuses, and the result is what the loop without a writer
(`charmapEncodeLoopX`) writes. -/
def CharmapEncodeFits : Prop :=
  ∀ (s : Str) (mp : EncMap) (H : EH) (nameOf : Nat → Option Str) (fuel : Nat), s ≠ [] →
    (cmEncRun s mp H nameOf fuel).1.fits = true ∧
    (cmEncRun s mp H nameOf fuel).1.out.length ≤ (cmEncRun s mp H nameOf fuel).1.size ∧
    charmapEncodeC s (some mp) H nameOf fuel = charmapEncodeLoopX s mp H nameOf fuel [] 0 s []

theorem charmapEncodeFits_proven : CharmapEncodeFits := by
  intro s mp H nameOf fuel hs
  have hinv : CmW.Inv { out := [], size := s.length } := ⟨rfl, by simp⟩
  have key : (cmEncRun s mp H nameOf fuel).1.Inv ∧
      (cmEncRun s mp H nameOf fuel).2.map (fun _ => (cmEncRun s mp H nameOf fuel).1.out) =
        charmapEncodeLoopX s mp H nameOf fuel [] 0 s [] := by
    cases mp with
    | trie t => exact trie_eq s t H nameOf fuel [] 0 s _ hinv
    | map m => exact gen_eq s (.map m) H nameOf fuel [] 0 s _ hinv
  refine ⟨key.1.1, key.1.2, ?_⟩
  rw [charmapEncodeC_run s mp H nameOf fuel hs, ← key.2]
  obtain ⟨⟨_, hle⟩, _⟩ := key
  generalize cmEncRun s mp H nameOf fuel = r at hle
  obtain ⟨w, r⟩ := r
  cases r with
  | error e => rfl
  | ok u => simp only at hle; simp [hle, Except.map]

end PyLean.UnicodeObj
