import PyLean.TextLibs.Chs.Model

/-! The table encodings: the four functions keep the laws of Chs/Model.lean, and what follows for
errors='strict', for single bytes and for a text that is encoded and decoded again. -/

namespace PyLean.TextLibs.Chs

open PyLean PyLean.UnicodeObj PyLean.UnicodeObj.Wrap

theorem strict_ok (fn : String) : errorsArg fn (some strictO) = .ok (some (lit "strict")) := by
  have : cText (lit "strict") = .ok (lit "strict") := by decide +kernel
  simp [errorsArg, strictO, this, Except.map]
theorem errorsD_iff {β} {fn o} {y : Py β} {K} {k : Option Str → Py β} (h : ∀ v, K v ↔ y = k v) :
    ErrorsD fn o y K ↔ y = (errorsArg fn (some (o.getD strictO))).bind k := by
  unfold ErrorsD
  cases o with
  | none => simp [strict_ok, Except.bind, h]
  | some v => simp only [Option.getD_some, reduceCtorEq, false_implies, true_and, Option.some.injEq, forall_eq']; exact errors_iff h
theorem tuple_iff {α : Type} {r : Py α} {len : Nat} {y} : (Then r y fun v => y = .ok (v, len)) ↔ y = Codecs.codecTuple r len := pair_iff

variable {f : File} (h : f.fine = true)
include h

theorem encode_iff {E : Env} {n self input errors y} (hn : 0 < n) : EncodeAt f.dec E n input errors y ↔ y = encode f E n self input errors := by
  have e : encode f E n self input errors = (textArg "charmap_encode" "argument 1" input).bind fun s =>
      (errorsArg "charmap_encode" (some (errors.getD strictO))).bind fun e => Codecs.codecTuple (encText f.dec (encH E e) E.name s n [] 0 []) s.length := by
    simp only [← encText_eq f h _ _ _ _ hn]; rfl
  rw [e]; exact text_iff fun s => errorsD_iff fun e => tuple_iff

theorem incEncode_iff {E : Env} {n input final y} {self : Inc} (hn : 0 < n) : IncEncodeAt f.dec E n self input y ↔ y = incEncode f E n self input final := by
  unfold IncEncodeAt incEncode SelfErrors Inc.read
  cases self.errors with
  | none => simp [noErrors, Except.bind]
  | some o =>
    have e : (charmapEnc E n [input, o, f.encO]).bind (fun r => .ok r.1) = (textArg "charmap_encode" "argument 1" input).bind fun s =>
        (errorsArg "charmap_encode" (some o)).bind fun e => encText f.dec (encH E e) E.name s n [] 0 [] := by
      simp only [← encText_eq f h _ _ _ _ hn]
      rw [show charmapEnc E n [input, o, f.encO] = (textArg "charmap_encode" "argument 1" input).bind fun s =>
        (errorsArg "charmap_encode" (some o)).bind fun e => Codecs.codecTuple (charmapEncodeC s (some f.encMap) (encH E e) E.name n) s.length from rfl]
      cases textArg "charmap_encode" "argument 1" input with
      | error _ => rfl
      | ok s =>
        simp only [Except.bind]
        cases errorsArg "charmap_encode" (some o) with
        | error _ => rfl
        | ok e => simp only [Codecs.codecTuple]; cases charmapEncodeC s (some f.encMap) (encH E e) E.name n <;> rfl
    simp only [reduceCtorEq, false_implies, true_and, Option.some.injEq, forall_eq']
    rw [show (Except.ok o : Py O).bind (fun e => (charmapEnc E n [input, e, f.encO]).bind fun r => .ok r.1) = (charmapEnc E n [input, o, f.encO]).bind (fun r => .ok r.1) from rfl, e]
    exact text_iff fun s => errors_iff fun e => Iff.rfl

/-- n steps are more than the data has bytes; a handler that goes back can need more. -/
theorem decode_iff {E : Env} {n self input errors y} (hn : ∀ data, input.buffer = some (.ok data) → data.length < n) :
    DecodeAt f.dec E n input errors y ↔ y = decode f E n self input errors := by
  have e : decode f E n self input errors = (bufferOf input).bind fun data =>
      (errorsArg "charmap_decode" (some (errors.getD strictO))).bind fun e => Codecs.codecTuple (decText f.dec (decH E e) n data [] 0 []) data.length := by
    rw [show decode f E n self input errors = (bufferOf input).bind fun data =>
      (errorsArg "charmap_decode" (some (errors.getD strictO))).bind fun e => Codecs.codecTuple (charmapDecodeC data (.str f.dec) (decH E e) n) data.length from rfl]
    cases q : bufferOf input with
    | error _ => rfl
    | ok data =>
      have : input.buffer = some (.ok data) := by
        unfold bufferOf at q; split at q
        · cases q
        · rename_i r hr; rw [hr, q]
      simp only [Except.bind, decText_eq f h _ n data (hn data this)]
  rw [e]; exact buffer_iff fun data => errorsD_iff fun e => tuple_iff

theorem incDecode_iff {E : Env} {n input final y} {self : Inc} (hn : ∀ data, input.buffer = some (.ok data) → data.length < n) :
    IncDecodeAt f.dec E n self input y ↔ y = incDecode f E n self input final := by
  unfold IncDecodeAt incDecode SelfErrors Inc.read
  cases self.errors with
  | none => simp [noErrors, Except.bind]
  | some o =>
    have e : (charmapDec E n [input, o, f.decO]).bind (fun r => .ok r.1) = (bufferOf input).bind fun data =>
        (errorsArg "charmap_decode" (some o)).bind fun e => decText f.dec (decH E e) n data [] 0 [] := by
      rw [show charmapDec E n [input, o, f.decO] = (bufferOf input).bind fun data =>
        (errorsArg "charmap_decode" (some o)).bind fun e => Codecs.codecTuple (charmapDecodeC data (.str f.dec) (decH E e) n) data.length from rfl]
      cases q : bufferOf input with
      | error _ => rfl
      | ok data =>
        have : input.buffer = some (.ok data) := by
          unfold bufferOf at q; split at q
          · cases q
          · rename_i r hr; rw [hr, q]
        simp only [Except.bind, decText_eq f h _ n data (hn data this)]
        cases errorsArg "charmap_decode" (some o) with
        | error _ => rfl
        | ok e => simp only [Codecs.codecTuple]; cases decText f.dec (decH E e) n data [] 0 [] <;> rfl
    simp only [reduceCtorEq, false_implies, true_and, Option.some.injEq, forall_eq']
    rw [show (Except.ok o : Py O).bind (fun e => (charmapDec E n [input, e, f.decO]).bind fun r => .ok r.1) = (charmapDec E n [input, o, f.decO]).bind (fun r => .ok r.1) from rfl, e]
    exact buffer_iff fun s => errors_iff fun e => Iff.rfl

omit h

/-! ### errors='strict' -/

theorem drop_one {α} {s r : List α} {c : α} {pos : Nat} (q : s.drop pos = c :: r) : r = s.drop (pos + 1) := by
  have := congrArg (List.drop 1) q; simpa [List.drop_drop] using this.symm

/-- Characters that have a byte, whatever the handler is -/
theorem encText_all (t : List Nat) (H : EH) (nm : Nat → Option Str) (s : Str) : ∀ (n : Nat) (hist : List EncView) (pos : Nat) (out : Bytes),
    (∀ c ∈ s.drop pos, (byteOf t c).isSome = true) → (s.drop pos).length < n →
    encText t H nm s n hist pos out = .ok (out ++ (s.drop pos).filterMap (byteOf t))
  | 0, _, _, _, _, hn => by omega
  | n + 1, hist, pos, out, ha, hn => by
    rw [encText]
    cases q : s.drop pos with
    | nil => simp
    | cons c r =>
      rw [q] at ha hn
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (ha c List.mem_cons_self)
      have hr := drop_one q
      simp only [hb]
      rw [encText_all t H nm s n hist (pos + 1) _ (hr ▸ fun c w => ha c (List.mem_cons_of_mem _ w)) (by rw [← hr]; simp only [List.length_cons] at hn; omega), ← hr]
      simp [hb]
/-- The first character without a byte, and the run that begins with it -/
theorem encText_bad (t : List Nat) (nm : Nat → Option Str) (s : Str) : ∀ (n : Nat) (hist : List EncView) (pos : Nat) (out : Bytes),
    ¬(∀ c ∈ s.drop pos, (byteOf t c).isSome = true) → (s.drop pos).length < n →
    let k := pos + ((s.drop pos).takeWhile fun c => (byteOf t c).isSome).length
    encText t (.std .strict) nm s n hist pos out = .error (encodeError "charmap" s k (k + gap t (s.drop k)) "character maps to <undefined>")
  | 0, _, _, _, _, hn => by omega
  | n + 1, hist, pos, out, ha, hn => by
    dsimp only
    rw [encText]
    cases q : s.drop pos with
    | nil => rw [q] at ha; exact absurd (by simp) ha
    | cons c r =>
      have hr := drop_one q
      cases z : byteOf t c with
      | none => simp only [z, List.takeWhile_cons, Option.isSome_none, Bool.false_eq_true, if_false, List.length_nil, Nat.add_zero, q]; rfl
      | some b =>
        rw [q] at ha hn
        have := encText_bad t nm s n hist (pos + 1) (out ++ [b]) (fun w => ha fun d hd => by
          rcases List.mem_cons.1 hd with rfl | hd
          · simp [z]
          · exact w d (hr ▸ hd)) (by rw [← hr]; simp only [List.length_cons] at hn; omega)
        simp only [z, List.takeWhile_cons, Option.isSome_some, if_true, List.length_cons]
        rw [this, ← hr, show pos + 1 + (r.takeWhile fun c => (byteOf t c).isSome).length = pos + ((r.takeWhile fun c => (byteOf t c).isSome).length + 1) by omega]

theorem decText_all (t : List Nat) (H : DH) (data : Bytes) : ∀ (n : Nat) (hist : List DecView) (pos : Nat) (out : Str),
    (∀ b ∈ data.drop pos, t.getD (b % 256) 0xFFFE ≠ 0xFFFE) → (data.drop pos).length < n →
    decText t H n data hist pos out = .ok (out ++ (data.drop pos).map fun b => t.getD (b % 256) 0xFFFE)
  | 0, _, _, _, _, hn => by omega
  | n + 1, hist, pos, out, ha, hn => by
    rw [decText]
    cases q : data.drop pos with
    | nil => simp
    | cons c r =>
      rw [q] at ha hn
      have hr := drop_one q
      dsimp only
      rw [if_neg (ha c List.mem_cons_self)]
      rw [decText_all t H data n hist (pos + 1) _ (hr ▸ fun c w => ha c (List.mem_cons_of_mem _ w)) (by rw [← hr]; simp only [List.length_cons] at hn; omega), ← hr]
      simp
theorem decText_bad (t : List Nat) (data : Bytes) : ∀ (n : Nat) (hist : List DecView) (pos : Nat) (out : Str),
    ¬(∀ b ∈ data.drop pos, t.getD (b % 256) 0xFFFE ≠ 0xFFFE) → (data.drop pos).length < n →
    let k := pos + ((data.drop pos).takeWhile fun b => t.getD (b % 256) 0xFFFE != 0xFFFE).length
    decText t (.std .strict) n data hist pos out = .error (decodeError "charmap" data k (k + 1) "character maps to <undefined>")
  | 0, _, _, _, _, hn => by omega
  | n + 1, hist, pos, out, ha, hn => by
    dsimp only
    rw [decText]
    cases q : data.drop pos with
    | nil => rw [q] at ha; exact absurd (by simp) ha
    | cons c r =>
      have hr := drop_one q
      by_cases z : t.getD (c % 256) 0xFFFE = 0xFFFE
      · dsimp only; rw [if_pos z]; simp only [List.takeWhile_cons, z, bne_self_eq_false, Bool.false_eq_true, if_false, List.length_nil, Nat.add_zero]; rfl
      · rw [q] at ha hn
        have := decText_bad t data n hist (pos + 1) (out ++ [t.getD (c % 256) 0xFFFE]) (fun w => ha fun d hd => by
          rcases List.mem_cons.1 hd with rfl | hd
          · exact z
          · exact w d (hr ▸ hd)) (by rw [← hr]; simp only [List.length_cons] at hn; omega)
        dsimp only; rw [if_neg z]
        simp only [List.takeWhile_cons, bne_iff_ne, ne_eq, z, not_false_eq_true, if_true, List.length_cons]
        rw [this, ← hr, show pos + 1 + (r.takeWhile fun b => t.getD (b % 256) 0xFFFE != 0xFFFE).length = pos + ((r.takeWhile fun b => t.getD (b % 256) 0xFFFE != 0xFFFE).length + 1) by omega]

/-! ### One file -/

def bytesO (data : Bytes) : O := { tp := "bytes", buffer := some (.ok data) }
def textO (s : Str) : O := { tp := "str", text := some s }

theorem encode_strict (h : f.fine = true) (E : Env) (n : Nat) (self : O) (s : Str) (hn : s.length < n) :
    encode f E n self (textO s) none = if ∀ c ∈ s, (byteOf f.dec c).isSome = true then .ok (s.filterMap (byteOf f.dec), s.length) else
      let k := (s.takeWhile fun c => (byteOf f.dec c).isSome).length
      .error (encodeError "charmap" s k (k + gap f.dec (s.drop k)) "character maps to <undefined>") := by
  symm
  refine (encode_iff h (self := self) (by omega)).1 ?_
  refine ⟨fun q => (by cases q), fun t q => ?_⟩
  cases q
  refine ⟨fun _ => ?_, fun _ q => by cases q⟩
  dsimp only
  rw [show encH E (some (lit "strict")) = .std .strict from rfl]
  have a := encText_all f.dec (.std .strict) E.name s n [] 0 []
  have b := encText_bad f.dec E.name s n [] 0 []
  simp only [List.drop_zero, List.nil_append, Nat.zero_add] at a b
  by_cases z : ∀ c ∈ s, (byteOf f.dec c).isSome = true
  · rw [if_pos z, a z hn]; exact ⟨fun _ q => (by cases q), fun _ q => by cases q; rfl⟩
  · rw [if_neg z, b z hn]; exact ⟨fun _ q => by cases q; rfl, fun _ q => by cases q⟩

theorem decode_strict (h : f.fine = true) (E : Env) (n : Nat) (self : O) (data : Bytes) (hn : data.length < n) :
    decode f E n self (bytesO data) none = if ∀ b ∈ data, f.dec.getD (b % 256) 0xFFFE ≠ 0xFFFE then .ok (data.map fun b => f.dec.getD (b % 256) 0xFFFE, data.length) else
      let k := (data.takeWhile fun b => f.dec.getD (b % 256) 0xFFFE != 0xFFFE).length
      .error (decodeError "charmap" data k (k + 1) "character maps to <undefined>") := by
  symm
  refine (decode_iff h (self := self) (fun d q => by cases q; exact hn)).1 ?_
  refine ⟨fun q => (by cases q), fun r q => ?_⟩
  cases q
  refine ⟨fun _ q => (by cases q), fun t q => ?_⟩
  cases q
  refine ⟨fun _ => ?_, fun _ q => by cases q⟩
  dsimp only
  rw [show decH E (some (lit "strict")) = .std .strict from rfl]
  have a := decText_all f.dec (.std .strict) data n [] 0 []
  have b := decText_bad f.dec data n [] 0 []
  simp only [List.drop_zero, List.nil_append, Nat.zero_add] at a b
  by_cases z : ∀ b ∈ data, f.dec.getD (b % 256) 0xFFFE ≠ 0xFFFE
  · rw [if_pos z, a z hn]; exact ⟨fun _ q => (by cases q), fun _ q => by cases q; rfl⟩
  · rw [if_neg z, b z hn]; exact ⟨fun _ q => by cases q; rfl, fun _ q => by cases q⟩

/-- bare: the bytes that have no character; hidden: the bytes whose character has another, later
byte, with this byte. -/
def File.check (f : File) (bare : List Nat) (hidden : List (Nat × Nat)) : Bool :=
  f.fine && (List.range 256).all fun b => decide (b ∈ bare ↔ f.dec.getD b 0xFFFE = 0xFFFE) &&
    (bare.contains b || decide (byteOf f.dec (f.dec.getD b 0xFFFE) = some ((hidden.lookup b).getD b)))

theorem byteOf_back {t : List Nat} {c b : Nat} (ht : t.length = 256) (q : byteOf t c = some b) : b < 256 ∧ t.getD b 0xFFFE = c ∧ c ≠ 0xFFFE := by
  unfold byteOf at q; split at q
  · cases q
  · rename_i g; have ⟨_, h2, h3⟩ := lastIn_lt 0 t c b q; exact ⟨by omega, by simpa using h3, g⟩

/-- The functions of a file whose table is f.dec. -/
structure FileLaw (f : File) (bare : List Nat) (hidden : List (Nat × Nat)) : Prop where
  encode : ∀ E n self input errors y, 0 < n → (EncodeAt f.dec E n input errors y ↔ y = encode f E n self input errors)
  decode : ∀ E n self input errors y, (∀ data, input.buffer = some (.ok data) → data.length < n) →
    (DecodeAt f.dec E n input errors y ↔ y = decode f E n self input errors)
  incEncode : ∀ E n self input final y, 0 < n → (IncEncodeAt f.dec E n self input y ↔ y = incEncode f E n self input final)
  incDecode : ∀ E n self input final y, (∀ data, input.buffer = some (.ok data) → data.length < n) →
    (IncDecodeAt f.dec E n self input y ↔ y = incDecode f E n self input final)
  /-- Each single byte -/
  byte : ∀ E n self b, b < 256 → 1 < n → Chs.decode f E n self (bytesO [b]) none =
    if b ∈ bare then .error (.named "UnicodeDecodeError" ("'charmap' codec can't decode byte 0x" ++ toLeanString (hexDigits 2 b) ++ " in position 0: character maps to <undefined>"))
    else .ok ([f.dec.getD b 0xFFFE], 1)
  /-- Each single character that the table does not have; 0xFFFE is never one. -/
  other : ∀ E n self c, 1 < n → (c ∉ f.dec ∨ c = 0xFFFE) → Chs.encode f E n self (textO [c]) none =
    .error (.named "UnicodeEncodeError" ("'charmap' codec can't encode character '" ++ toLeanString (escapeEncodeChar c) ++ "' in position 0: character maps to <undefined>"))
  /-- Decoded and encoded again: the same bytes, but for the hidden ones. -/
  back : ∀ E n self data, data.length < n → (∀ b ∈ data, b < 256 ∧ b ∉ bare) → ∃ s, Chs.decode f E n self (bytesO data) none = .ok (s, data.length) ∧
    Chs.encode f E n self (textO s) none = .ok (data.map fun b => (hidden.lookup b).getD b, data.length)
  /-- Encoded and decoded again: the same text. -/
  forth : ∀ E n self s data k, s.length < n → Chs.encode f E n self (textO s) none = .ok (data, k) →
    Chs.decode f E n self (bytesO data) none = .ok (s, s.length)

theorem first_place (a x : String) (o : String) (h : o ++ (Nat.repr 0 ++ (": " ++ "character maps to <undefined>")) = x) :
    a ++ o ++ Nat.repr 0 ++ ": " ++ "character maps to <undefined>" = a ++ x := by
  simp only [String.append_assoc, h]

theorem fileLaw (f : File) (bare : List Nat) (hidden : List (Nat × Nat)) (q : f.check bare hidden = true) : FileLaw f bare hidden := by
  unfold File.check at q
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, Bool.or_eq_true, List.contains_iff_mem] at q
  obtain ⟨h, q⟩ := q
  have ht : f.dec.length = 256 := by have := h; unfold File.fine at this; simp only [Bool.and_eq_true] at this; simpa using this.1.1
  refine ⟨fun _ _ _ _ _ _ hn => encode_iff h hn, fun _ _ _ _ _ _ hn => decode_iff h hn, fun _ _ _ _ _ _ hn => incEncode_iff h hn, fun _ _ _ _ _ _ hn => incDecode_iff h hn, ?_, ?_, ?_, ?_⟩
  · intro E n self b hb hn
    rw [decode_strict h E n self [b] (by simpa using hn)]
    have hm : b % 256 = b := Nat.mod_eq_of_lt hb
    have hq := (q b hb).1
    by_cases z : b ∈ bare
    · have w := hq.1 z
      rw [List.getD_eq_getElem?_getD] at w
      have e := first_place ("'charmap' codec can't decode byte 0x" ++ toLeanString (hexDigits 2 b)) " in position 0: character maps to <undefined>" " in position " (by decide +kernel)
      simp [z, hm, w, decodeError, toString, e]
    · have : f.dec.getD b 0xFFFE ≠ 0xFFFE := fun w => z (hq.2 w)
      rw [if_neg z, if_pos (by simpa [hm] using this)]; simp [hm]
  · intro E n self c hn hc
    have hb : byteOf f.dec c = none := by
      unfold byteOf
      rcases hc with hc | hc
      · rw [CmBuild.lastIn_none 0 _ c hc]; simp
      · rw [if_pos hc]
    rw [encode_strict h E n self [c] (by simpa using hn)]
    have e := first_place ("'charmap' codec can't encode character '" ++ toLeanString (escapeEncodeChar c)) "' in position 0: character maps to <undefined>" "' in position " (by decide +kernel)
    simp [hb, gap, encodeError, toString, e]
  · intro E n self data hn hd
    have h1 : ∀ b ∈ data, f.dec.getD (b % 256) 0xFFFE ≠ 0xFFFE := fun b w => by
      have ⟨x, y⟩ := hd b w
      rw [Nat.mod_eq_of_lt x]; exact fun z => y ((q b x).1.2 z)
    refine ⟨_, by rw [decode_strict h E n self data hn, if_pos h1], ?_⟩
    have h2 : ∀ b ∈ data, byteOf f.dec (f.dec.getD (b % 256) 0xFFFE) = some ((hidden.lookup b).getD b) := fun b w => by
      have ⟨x, y⟩ := hd b w
      rw [Nat.mod_eq_of_lt x]; exact (q b x).2.resolve_left y
    rw [encode_strict h E n self _ (by simpa using hn), if_pos (by
      intro c w; obtain ⟨b, hb, rfl⟩ := List.mem_map.1 w; rw [h2 b hb]; rfl)]
    have : ∀ l : List Nat, (∀ b ∈ l, byteOf f.dec (f.dec.getD (b % 256) 0xFFFE) = some ((hidden.lookup b).getD b)) →
        (l.map fun b => f.dec.getD (b % 256) 0xFFFE).filterMap (byteOf f.dec) = l.map fun b => (hidden.lookup b).getD b := by
      intro l; induction l with
      | nil => intro _; rfl
      | cons b l ih => intro w; rw [List.map_cons, List.filterMap_cons, w b List.mem_cons_self, ih fun b z => w b (List.mem_cons_of_mem _ z)]; rfl
    rw [this data h2, List.length_map]
  · intro E n self s data k hn he
    rw [encode_strict h E n self s hn] at he
    split at he
    · rename_i ha
      cases he
      have : ∀ l : List Nat, (∀ c ∈ l, (byteOf f.dec c).isSome = true) →
          (∀ b ∈ l.filterMap (byteOf f.dec), f.dec.getD (b % 256) 0xFFFE ≠ 0xFFFE) ∧ (l.filterMap (byteOf f.dec)).map (fun b => f.dec.getD (b % 256) 0xFFFE) = l := by
        intro l; induction l with
        | nil => intro _; simp
        | cons c l ih =>
          intro w
          obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (w c List.mem_cons_self)
          have ⟨x, y, z⟩ := byteOf_back ht hb
          have ⟨i1, i2⟩ := ih fun c z => w c (List.mem_cons_of_mem _ z)
          simp only [List.filterMap_cons, hb, List.map_cons, Nat.mod_eq_of_lt x, y, i2, List.mem_cons, forall_eq_or_imp, and_true]
          exact ⟨z, i1⟩
      have ⟨a, b⟩ := this s ha
      have hl : (s.filterMap (byteOf f.dec)).length = s.length := by have := congrArg List.length b; simpa using this
      rw [decode_strict h E n self _ (by rw [hl]; exact hn), if_pos a, b, hl]
    · cases he

end PyLean.TextLibs.Chs
