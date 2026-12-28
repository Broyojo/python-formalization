import PyLean.TextLibs.Em.CompatFold
import PyLean.TextLibs.Em.QuoLaw
import PyLean.CoreLibs.ValMod.PmVal

/-! `Message.set_charset` (Lib/email/message.py:363-408) on actual headers and payloads, with `Charset.body_encode` (Lib/email/charset.py:412-441), `add_header` for the headers it adds and `encode_7or8bit` (Lib/email/encoders.py:53-69) -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Em.Sc

open PyLean PyLean.TextLibs.Em PyLean.TextLibs.Em.Dec PyLean.TextLibs.Em.Enc PyLean.TextLibs.Em.Cf PyLean.TextLibs.Binascii
open PyLean.CoreLibs.ValMod.Pm (Heads Pa setF delF)

/-! ### The body -/
/-- What the function reads of a Charset: input_charset, `get_output_charset()`, body_encoding (None, QP = 1, BASE64 = 2), and `t.encode(output_charset)` -/
structure Ch where
  inp : Str
  out : Str
  benc : Option Nat
  enc : Str → Except PyExc (List Nat)
/-- `_payload`: None, a text or a list of n parts -/
inductive Pay | none | text (t : Str) | parts (n : Nat)
  deriving DecidableEq
structure Msg where
  heads : Heads
  pay : Pay
  charset : Option Ch
/-- An exception as the bodies of set_param and del_param give it, or another one -/
inductive Err | params (v : PyLean.CoreLibs.ValMod.V) | py (e : PyExc)
def Pay.isTrue : Pay → Bool | .none => false | .text t => t != [] | .parts n => n != 0
/-- `base64mime.body_encode(b)`, lines of 76 characters -/
def b64Body (b : List Nat) : Str := if b = [] then [] else b2a64Core b64Alpha b true 76 true
/-- `quoprimime.body_encode(b.decode('latin1'))`, lines of 76 characters -/
def quoBody (b : List Nat) : Str := if b = [] then [] else encodeT 76 [10] b
/-- The message of the UnicodeDecodeError of `b.decode('ascii')`, for the first byte that is not ascii -/
def decMsg (b : List Nat) : String := let a := b.takeWhile (· < 128); "'ascii' codec can't decode byte 0x" ++ esc (b.getD a.length 0) 2 ++ " in position " ++ toString a.length ++ ": ordinal not in range(128)"
def bytesBody (c : Ch) (b : List Nat) : Except PyExc Str :=
  if c.benc = some 2 then .ok (b64Body b) else if c.benc = some 1 then .ok (quoBody b)
  else if b.all (· < 128) then .ok b else .error (.named "UnicodeDecodeError" (decMsg b))
/-- `Charset.body_encode` -/
def bodyEncode (c : Ch) (p : Pay) : Except PyExc Pay :=
  if p.isTrue = false then .ok p else
  match p with
  | .none => .ok .none
  | .text t => match c.enc t with
    | .ok b => (bytesBody c b).map .text
    | .error e => .error e
  | .parts n => if c.benc = some 2 then .error (.typeError "a bytes-like object is required, not 'list'") else if c.benc = some 1 then .error (.named "AttributeError" "'list' object has no attribute 'decode'") else .ok (.parts n)
def lowerT (t : Str) : Str := PyLean.CoreLibs.ValMod.lower t
/-- `n in self` -/
def has (n : Str) (hs : Heads) : Bool := hs.any fun h => lowerT h.1 == lowerT n
def mimeV : Str := sTxt "MIME-Version"
def ctype : Str := sTxt "Content-Type"
def cte : Str := sTxt "Content-Transfer-Encoding"
/-- `_formatparam('charset', out)` behind text/plain; utils.quote puts a backslash before `\` and `"` -/
def plainType (out : Str) : Str := sTxt "text/plain; charset=\"" ++ out.flatMap (fun c => if c = 92 ∨ c = 34 then [92, c] else [c]) ++ [34]
/-- `orig.decode('ascii')` in encode_7or8bit works, or there is no payload; orig is the text in ascii with surrogateescape, or else in raw-unicode-escape -/
def sevenBit : Pay → Bool
  | .text t => (match escMsg 0 t with | none => t.map (· % 256) | some _ => rawEsc t).all (· < 128)
  | _ => true
/-- `payload.encode('ascii', 'surrogateescape')`, or for a UnicodeError `payload.encode(charset.output_charset)` -/
def textBytes (c : Ch) (t : Str) : Except PyExc (List Nat) := match escMsg 0 t with | none => .ok (t.map (· % 256)) | some _ => c.enc t
/-- The payload in the `except TypeError` branch (:397-407) -/
def encodePay (c : Ch) (p : Pay) : Except PyExc Pay :=
  if p.isTrue = false then bodyEncode c p else
  match p with
  | .none => .ok .none
  | .parts _ => .error (.named "AttributeError" "'list' object has no attribute 'encode'")
  | .text t => match textBytes c t with
    | .ok b => (bytesBody c b).map .text
    | .error e => .error e
/-- `set_param('charset', out)` with its defaults -/
def setP (p : Pa) (hs : Heads) (out : Str) := setF p hs ⟨sTxt "charset", .str out, ctype, true, .none, [], false⟩
/-- `del_param('charset')` with its defaults -/
def delP (p : Pa) (hs : Heads) := delF p hs (sTxt "charset") (sTxt "content-type") true
abbrev Res := Except Err Unit × Msg
/-- The argument: None, or the Charset that is given or that `Charset(name)` makes, or the exception of `Charset(name)` -/
def setCharset (p : Pa) (m : Msg) : Option (Except PyExc Ch) → Res
  | none =>
    let r := delP p m.heads
    match r.1 with
    | .ok _ => (.ok (), { m with heads := r.2, charset := none })
    | .error e => (.error (.params e), { m with heads := r.2 })
  | some (.error e) => (.error (.py e), m)
  | some (.ok c) =>
    let m := { m with charset := some c }
    let m := if has mimeV m.heads = false then { m with heads := m.heads ++ [(mimeV, sTxt "1.0")] } else m
    match (if has ctype m.heads = false then (.ok (), m.heads ++ [(ctype, plainType c.out)]) else setP p m.heads c.out) with
    | (.error e, hs) => (.error (.params e), { m with heads := hs })
    | (.ok _, hs) =>
      let m := { m with heads := hs }
      match (if c.inp ≠ lowerT c.out then bodyEncode c m.pay else .ok m.pay) with
      | .error e => (.error (.py e), m)
      | .ok q =>
        let m := { m with pay := q }
        if has cte m.heads = false then
          match c.benc with
          | none => (.ok (), { m with heads := m.heads ++ [(cte, if sevenBit m.pay then sTxt "7bit" else sTxt "8bit")] })
          | some k => match encodePay c m.pay with
            | .error e => (.error (.py e), m)
            | .ok q => (.ok (), { m with pay := q, heads := m.heads ++ [(cte, if k = 1 then sTxt "quoted-printable" else sTxt "base64")] })
        else (.ok (), m)

/-! ### What it says -/
def Named (n : Str) (hs : Heads) : Prop := ∃ h ∈ hs, lowerT h.1 = lowerT n
/-- The bytes of a payload that is a text are written in base64 or quoted-printable; the bytes are those of the text in ascii, with the bytes that surrogateescape stands for, or else those of the output charset -/
def BytesOf (c : Ch) (t : Str) (b : Except PyExc (List Nat)) : Prop := ((∀ x ∈ t, x < 128 ∨ isEsc x = true) ∧ b = .ok (t.map (· % 256))) ∨ ((∃ x ∈ t, 128 ≤ x ∧ isEsc x = false) ∧ b = c.enc t)
/-- No payload, no text and no parts -/
def Nothing (p : Pay) : Prop := p = .none ∨ p = .text [] ∨ p = .parts 0
/-- The payload for a charset that is written as another one -/
inductive Converted (c : Ch) : Pay → Except PyExc Pay → Prop
  | same p : c.inp = lowerT c.out → Converted c p (.ok p)
  | nothing p : c.inp ≠ lowerT c.out → Nothing p → Converted c p (.ok p)
  | text t b r : c.inp ≠ lowerT c.out → t ≠ [] → c.enc t = .ok b → bytesBody c b = r → Converted c (.text t) (r.map .text)
  | bad t e : c.inp ≠ lowerT c.out → t ≠ [] → c.enc t = .error e → Converted c (.text t) (.error e)
  | parts n : c.inp ≠ lowerT c.out → n ≠ 0 → c.benc ≠ some 1 → c.benc ≠ some 2 → Converted c (.parts n) (.ok (.parts n))
  | partsQ n : c.inp ≠ lowerT c.out → n ≠ 0 → c.benc = some 1 → Converted c (.parts n) (.error (.named "AttributeError" "'list' object has no attribute 'decode'"))
  | partsB n : c.inp ≠ lowerT c.out → n ≠ 0 → c.benc = some 2 → Converted c (.parts n) (.error (.typeError "a bytes-like object is required, not 'list'"))
/-- What is done if no Content-Transfer-Encoding is there: its value and the payload, or the exception -/
inductive Encoded (c : Ch) : Pay → Except PyExc (Str × Pay) → Prop
  | seven p : c.benc = none → (∀ t, p = .text t → ∀ x ∈ t, x < 128 ∨ 256 ≤ x ∧ isEsc x = false) → Encoded c p (.ok (sTxt "7bit", p))
  | mixed t : c.benc = none → (∃ x ∈ t, 256 ≤ x ∧ isEsc x = false) → (∃ x ∈ t, isEsc x = true) → (∀ x ∈ t, x < 128 ∨ 256 ≤ x) → Encoded c (.text t) (.ok (sTxt "7bit", .text t))
  | eight t : c.benc = none → ((∃ x ∈ t, 128 ≤ x ∧ x < 256) ∨ (∃ x ∈ t, isEsc x = true) ∧ ∀ x ∈ t, x < 128 ∨ isEsc x = true) → Encoded c (.text t) (.ok (sTxt "8bit", .text t))
  | nothing k p : c.benc = some k → Nothing p → Encoded c p (.ok (if k = 1 then sTxt "quoted-printable" else sTxt "base64", p))
  | text k t b r : c.benc = some k → t ≠ [] → BytesOf c t (.ok b) → bytesBody c b = .ok r → Encoded c (.text t) (.ok (if k = 1 then sTxt "quoted-printable" else sTxt "base64", .text r))
  | undone k t b e : c.benc = some k → t ≠ [] → BytesOf c t (.ok b) → bytesBody c b = .error e → Encoded c (.text t) (.error e)
  | bad k t e : c.benc = some k → t ≠ [] → BytesOf c t (.error e) → Encoded c (.text t) (.error e)
  | parts k n : c.benc = some k → n ≠ 0 → Encoded c (.parts n) (.error (.named "AttributeError" "'list' object has no attribute 'encode'"))
/-- The headers after MIME-Version and Content-Type, and the exception of set_param if there is one -/
inductive Typed (p : Pa) (hs : Heads) (c : Ch) : Except PyLean.CoreLibs.ValMod.V Unit → Heads → Prop
  | added hs' : (Named mimeV hs ∧ hs' = hs ∨ ¬ Named mimeV hs ∧ hs' = hs ++ [(mimeV, sTxt "1.0")]) → ¬ Named ctype hs → Typed p hs c (.ok ()) (hs' ++ [(ctype, plainType c.out)])
  | set hs' : (Named mimeV hs ∧ hs' = hs ∨ ¬ Named mimeV hs ∧ hs' = hs ++ [(mimeV, sTxt "1.0")]) → Named ctype hs → Typed p hs c (setP p hs' c.out).1 (setP p hs' c.out).2
inductive Sets (p : Pa) (m : Msg) : Option (Except PyExc Ch) → Res → Prop
  | removed : (delP p m.heads).1 = .ok () → Sets p m none (.ok (), ⟨(delP p m.heads).2, m.pay, none⟩)
  | kept e : (delP p m.heads).1 = .error e → Sets p m none (.error (.params e), ⟨(delP p m.heads).2, m.pay, m.charset⟩)
  | refused e : Sets p m (some (.error e)) (.error (.py e), m)
  | noType c e hs : Typed p m.heads c (.error e) hs → Sets p m (some (.ok c)) (.error (.params e), ⟨hs, m.pay, some c⟩)
  | noBody c e hs : Typed p m.heads c (.ok ()) hs → Converted c m.pay (.error e) → Sets p m (some (.ok c)) (.error (.py e), ⟨hs, m.pay, some c⟩)
  | there c hs q : Typed p m.heads c (.ok ()) hs → Converted c m.pay (.ok q) → Named cte hs → Sets p m (some (.ok c)) (.ok (), ⟨hs, q, some c⟩)
  | added c hs q v q' : Typed p m.heads c (.ok ()) hs → Converted c m.pay (.ok q) → ¬ Named cte hs → Encoded c q (.ok (v, q')) → Sets p m (some (.ok c)) (.ok (), ⟨hs ++ [(cte, v)], q', some c⟩)
  | noCte c hs q e : Typed p m.heads c (.ok ()) hs → Converted c m.pay (.ok q) → ¬ Named cte hs → Encoded c q (.error e) → Sets p m (some (.ok c)) (.error (.py e), ⟨hs, q, some c⟩)
abbrev Fn := Pa → Msg → Option (Except PyExc Ch) → Res
def SetLaw (f : Fn) : Prop := ∀ p m a, (∃ R, Sets p m a R) ∧ ∀ R, Sets p m a R → f p m a = R
/-- A message with a text and none of the three headers: they stand behind the others now, and the payload is decoded to the bytes of the text (quoted-printable: with `\n` for each line end) -/
def FreshLaw (f : Fn) : Prop := ∀ p m (t : Str) (c : Ch) (b : List Nat), m.pay = .text t → t ≠ [] → ¬ Named mimeV m.heads → ¬ Named ctype m.heads → ¬ Named cte m.heads →
  c.inp = lowerT c.out → BytesOf c t (.ok b) → b ≠ [] → Oct b →
  (c.benc = some 2 → ∃ e, f p m (some (.ok c)) = (.ok (), ⟨m.heads ++ [(mimeV, sTxt "1.0"), (ctype, plainType c.out), (cte, sTxt "base64")], .text e, some c⟩) ∧ a2bB64 (.bytes e) none true .absent none false = .ok b) ∧
  (c.benc = some 1 → ∃ e, f p m (some (.ok c)) = (.ok (), ⟨m.heads ++ [(mimeV, sTxt "1.0"), (ctype, plainType c.out), (cte, sTxt "quoted-printable")], .text e, some c⟩) ∧ decodeT [10] e = withEol [10] b ∧ ∀ l ∈ linesT e, l.length ≤ 76) ∧
  (c.benc = none → (∀ x ∈ t, x < 128) → f p m (some (.ok c)) = (.ok (), ⟨m.heads ++ [(mimeV, sTxt "1.0"), (ctype, plainType c.out), (cte, sTxt "7bit")], .text t, some c⟩))

/-! ### The proof -/
theorem has_iff {n hs} : has n hs = true ↔ Named n hs := by simp [has, Named]
theorem has_no {n hs} : has n hs = false ↔ ¬ Named n hs := by rw [← has_iff]; simp
theorem esc_none : ∀ {t : Str} {i}, escMsg i t = none ↔ ∀ x ∈ t, x < 128 ∨ isEsc x = true
  | [], i => by simp [escMsg]
  | c :: t, i => by
    rw [escMsg]
    by_cases h : c < 128 ∨ isEsc c = true
    · rw [if_pos (by simpa using h), esc_none]; simp [h]
    · rw [if_neg (by simpa using h)]; simp [h]
theorem nothing_iff {p : Pay} : p.isTrue = false ↔ Nothing p := by
  cases p <;> simp [Pay.isTrue, Nothing]
theorem conv_ok {c p r} (h : Converted c p r) : (if c.inp ≠ lowerT c.out then bodyEncode c p else .ok p) = r := by
  have tt : ∀ {t : Str}, t ≠ [] → (Pay.text t).isTrue = true := fun h => by simp [Pay.isTrue, h]
  have pt : ∀ {n : Nat}, n ≠ 0 → (Pay.parts n).isTrue = true := fun h => by simp [Pay.isTrue, h]
  cases h with
  | same _ h => rw [if_neg (by simp [h])]
  | nothing _ h h1 => rw [if_pos h]; unfold bodyEncode; rw [if_pos (nothing_iff.2 h1)]
  | text t b r h h1 h2 h3 => rw [if_pos h]; unfold bodyEncode; rw [if_neg (by simp [tt h1])]; simp only [h2, h3]
  | bad t e h h1 h2 => rw [if_pos h]; unfold bodyEncode; rw [if_neg (by simp [tt h1])]; simp only [h2]
  | parts n h h1 h2 h3 => rw [if_pos h]; unfold bodyEncode; rw [if_neg (by simp [pt h1])]; simp only [h2, h3, if_false]
  | partsQ n h h1 h2 => rw [if_pos h]; unfold bodyEncode; rw [if_neg (by simp [pt h1])]; simp [h2]
  | partsB n h h1 h2 => rw [if_pos h]; unfold bodyEncode; rw [if_neg (by simp [pt h1])]; simp [h2]
theorem conv_ex (c p) : ∃ r, Converted c p r := by
  by_cases h : c.inp = lowerT c.out
  · exact ⟨_, .same p h⟩
  by_cases n : Nothing p
  · exact ⟨_, .nothing p h n⟩
  cases p with
  | none => exact absurd (.inl rfl) n
  | text t =>
    have ht : t ≠ [] := fun e => n (.inr (.inl (by rw [e])))
    cases e : c.enc t with
    | ok b => exact ⟨_, .text t b _ h ht e rfl⟩
    | error e' => exact ⟨_, .bad t e' h ht e⟩
  | parts k =>
    have hk : k ≠ 0 := fun e => n (.inr (.inr (by rw [e])))
    by_cases h1 : c.benc = some 1
    · exact ⟨_, .partsQ k h hk h1⟩
    · by_cases h2 : c.benc = some 2
      · exact ⟨_, .partsB k h hk h2⟩
      · exact ⟨_, .parts k h hk h1 h2⟩
theorem bytes_ok {c t b} (h : BytesOf c t b) : textBytes c t = b := by
  unfold textBytes
  rcases h with ⟨h, rfl⟩ | ⟨⟨x, hx, h1, h2⟩, rfl⟩
  · rw [esc_none.2 h]
  · cases e : escMsg 0 t with
    | none => rcases esc_none.1 e x hx with h | h; omega; rw [h2] at h; cases h
    | some _ => rfl
theorem bytes_ex (c t) : ∃ b, BytesOf c t b := by
  by_cases h : ∀ x ∈ t, x < 128 ∨ isEsc x = true
  · exact ⟨_, .inl ⟨h, rfl⟩⟩
  · refine ⟨_, .inr ⟨?_, rfl⟩⟩; simp only [Classical.not_forall, not_or] at h; obtain ⟨x, hx, h1, h2⟩ := h; exact ⟨x, hx, by omega, by simpa using h2⟩
theorem raw_all {t : Str} : (rawEsc t).all (· < 128) = true ↔ ∀ x ∈ t, x < 128 ∨ 256 ≤ x := by
  have hx : ∀ n w, ∀ y ∈ hexLow n w, y < 128 := by
    intro n w y hy; obtain ⟨i, _, h⟩ := List.mem_map.1 hy; dsimp only at h; have := Nat.mod_lt (n / 16 ^ i) (show 16 > 0 by decide); split at h <;> omega
  rw [List.all_eq_true]
  constructor
  · intro h x hx'
    by_cases a : x < 256
    · have := h x (List.mem_flatMap.2 ⟨x, hx', by rw [if_pos a]; exact .head _⟩); left; simpa using this
    · right; omega
  · intro h y hy
    obtain ⟨x, hx', h1⟩ := List.mem_flatMap.1 hy
    have := h x hx'
    split at h1
    · rw [List.mem_singleton.1 h1]; simp; omega
    · split at h1 <;> rcases List.mem_append.1 h1 with h1 | h1
      · simp at h1; rcases h1 with rfl | rfl <;> decide
      · simpa using hx _ _ y h1
      · simp at h1; rcases h1 with rfl | rfl <;> decide
      · simpa using hx _ _ y h1
theorem esc_big {x} (h : isEsc x = true) : 256 ≤ x ∧ 128 ≤ x % 256 := by simp [isEsc] at h; omega
theorem seven_iff (t : Str) : sevenBit (.text t) = true ↔ (∀ x ∈ t, x < 128 ∨ 256 ≤ x ∧ isEsc x = false) ∨ (∃ x ∈ t, 256 ≤ x ∧ isEsc x = false) ∧ (∀ x ∈ t, x < 128 ∨ 256 ≤ x) := by
  unfold sevenBit; dsimp only
  cases e : escMsg 0 t with
  | none =>
    have h := esc_none.1 e
    dsimp only; rw [List.all_eq_true]
    constructor
    · intro a; left; intro x hx; rcases h x hx with q | q
      · exact .inl q
      · have := a (x % 256) (List.mem_map_of_mem hx); have := (esc_big q).2; simp at *; omega
    · intro a y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      have : x < 128 := by
        rcases a with a | ⟨⟨z, hz, h1, h2⟩, _⟩
        · rcases a x hx with q | ⟨q, q2⟩
          · exact q
          · rcases h x hx with r | r; omega; rw [q2] at r; cases r
        · rcases h z hz with r | r; omega; rw [h2] at r; cases r
      simp; omega
  | some m =>
    dsimp only; rw [raw_all]
    constructor
    · intro a; right; refine ⟨?_, a⟩
      apply Classical.byContradiction; intro n
      have : escMsg 0 t = none := esc_none.2 fun x hx => by
        rcases a x hx with q | q
        · exact .inl q
        · right; cases r : isEsc x with
          | true => rfl
          | false => exact absurd ⟨x, hx, q, r⟩ n
      rw [this] at e; cases e
    · rintro (a | ⟨_, a⟩)
      · exact fun x hx => (a x hx).imp id (·.1)
      · exact a
def encF (c : Ch) (p : Pay) : Except PyExc (Str × Pay) := match c.benc with
  | none => .ok (if sevenBit p then sTxt "7bit" else sTxt "8bit", p)
  | some k => (encodePay c p).map fun q => (if k = 1 then sTxt "quoted-printable" else sTxt "base64", q)
theorem encP_text {c t} (h : t ≠ []) : encodePay c (.text t) = match textBytes c t with | .ok b => (bytesBody c b).map .text | .error e => .error e := by
  unfold encodePay; rw [if_neg (by simp [Pay.isTrue, h])]
theorem encP_parts {c n} (h : n ≠ 0) : encodePay c (.parts n) = .error (.named "AttributeError" "'list' object has no attribute 'encode'") := by
  unfold encodePay; rw [if_neg (by simp [Pay.isTrue, h])]
theorem enc_ok {c p r} (h : Encoded c p r) : encF c p = r := by
  have tt : ∀ {t : Str}, t ≠ [] → (Pay.text t).isTrue = true := fun h => by simp [Pay.isTrue, h]
  cases h with
  | seven p h h1 =>
    have : sevenBit p = true := by cases p with
      | text t => exact (seven_iff t).2 (.inl (h1 t rfl))
      | none => rfl
      | parts _ => rfl
    simp only [encF, h, this, if_true]
  | mixed t h h1 _ h3 => simp only [encF, h, (seven_iff t).2 (.inr ⟨h1, h3⟩), if_true]
  | eight t h h1 =>
    have : sevenBit (.text t) = false := by
      rw [← Bool.not_eq_true, seven_iff]
      rintro (a | ⟨⟨z, hz, h2, h3⟩, a⟩) <;> rcases h1 with ⟨x, hx, q⟩ | ⟨⟨x, hx, q⟩, q2⟩
      · rcases a x hx with r | r <;> omega
      · rcases a x hx with r | r; have := (esc_big q).1; omega; rw [r.2] at q; cases q
      · rcases a x hx with r | r <;> omega
      · rcases q2 z hz with r | r; omega; rw [h3] at r; cases r
    simp only [encF, h, this]; rfl
  | nothing k p h h1 => simp only [encF, h, encodePay, bodyEncode, if_pos (nothing_iff.2 h1)]; rfl
  | text k t b r h h1 h2 h3 => unfold encF; rw [h]; dsimp only; rw [encP_text h1, bytes_ok h2]; simp only [h3]; rfl
  | undone k t b e h h1 h2 h3 => unfold encF; rw [h]; dsimp only; rw [encP_text h1, bytes_ok h2]; simp only [h3]; rfl
  | bad k t e h h1 h2 => unfold encF; rw [h]; dsimp only; rw [encP_text h1, bytes_ok h2]; rfl
  | parts k n h h1 => unfold encF; rw [h]; dsimp only; rw [encP_parts h1]; rfl
theorem enc_ex (c p) : ∃ r, Encoded c p r := by
  cases h : c.benc with
  | none =>
    cases p with
    | none => exact ⟨_, .seven _ h (by simp)⟩
    | parts n => exact ⟨_, .seven _ h (by simp)⟩
    | text t =>
      by_cases a : ∃ x ∈ t, 128 ≤ x ∧ x < 256
      · exact ⟨_, .eight t h (.inl a)⟩
      have a' : ∀ x ∈ t, x < 128 ∨ 256 ≤ x := fun x hx => Classical.byContradiction fun n => a ⟨x, hx, by omega, by omega⟩
      by_cases b : ∃ x ∈ t, isEsc x = true
      · by_cases d : ∃ x ∈ t, 256 ≤ x ∧ isEsc x = false
        · exact ⟨_, .mixed t h d b a'⟩
        · refine ⟨_, .eight t h (.inr ⟨b, fun x hx => (a' x hx).imp id fun q => ?_⟩)⟩
          cases r : isEsc x with
          | true => rfl
          | false => exact absurd ⟨x, hx, q, r⟩ d
      · refine ⟨_, .seven _ h fun u e x hx => ?_⟩
        cases e
        exact (a' x hx).imp id fun q => ⟨q, by cases r : isEsc x with | false => rfl | true => exact absurd ⟨x, hx, r⟩ b⟩
  | some k =>
    by_cases n : Nothing p
    · exact ⟨_, .nothing k p h n⟩
    cases p with
    | none => exact absurd (.inl rfl) n
    | parts j => exact ⟨_, .parts k j h fun e => n (.inr (.inr (by rw [e])))⟩
    | text t =>
      have ht : t ≠ [] := fun e => n (.inr (.inl (by rw [e])))
      obtain ⟨b, hb⟩ := bytes_ex c t
      cases b with
      | error e => exact ⟨_, .bad k t e h ht hb⟩
      | ok b => cases q : bytesBody c b with
        | ok r => exact ⟨_, .text k t b r h ht hb q⟩
        | error e => exact ⟨_, .undone k t b e h ht hb q⟩
def mimed (hs : Heads) : Heads := if has mimeV hs = false then hs ++ [(mimeV, sTxt "1.0")] else hs
def typeF (p : Pa) (hs : Heads) (c : Ch) : Except PyLean.CoreLibs.ValMod.V Unit × Heads := if has ctype (mimed hs) = false then (.ok (), mimed hs ++ [(ctype, plainType c.out)]) else setP p (mimed hs) c.out
theorem mimed_iff {hs hs'} : (Named mimeV hs ∧ hs' = hs ∨ ¬ Named mimeV hs ∧ hs' = hs ++ [(mimeV, sTxt "1.0")]) ↔ mimed hs = hs' := by
  unfold mimed
  by_cases h : Named mimeV hs
  · rw [if_neg (by rw [has_no]; simpa using h)]; simp [h, eq_comm]
  · rw [if_pos (has_no.2 h)]; simp [h, eq_comm]
theorem named_mimed {hs} : Named ctype (mimed hs) ↔ Named ctype hs := by
  unfold mimed; split
  · have : lowerT mimeV ≠ lowerT ctype := by decide +kernel
    simp [Named, or_and_right, exists_or, this]
  · rfl
theorem typed_iff {p hs c r hs'} : Typed p hs c r hs' ↔ typeF p hs c = (r, hs') := by
  unfold typeF
  constructor
  · intro h; cases h with
    | added hs' h1 h2 =>
      have h1 := mimed_iff.1 h1; subst h1; rw [if_pos (has_no.2 (mt named_mimed.1 h2))]
    | set hs' h1 h2 => rw [if_neg (by rw [has_no]; simpa [named_mimed] using h2), mimed_iff.1 h1]
  · intro h
    by_cases n : Named ctype hs
    · rw [if_neg (by rw [has_no]; simpa [named_mimed] using n)] at h
      have := Typed.set (p := p) (c := c) (mimed hs) (mimed_iff.2 rfl) n; rw [h] at this; exact this
    · rw [if_pos (has_no.2 (mt named_mimed.1 n))] at h; cases h
      exact .added _ (mimed_iff.2 rfl) n
theorem run_eq (p m c) : setCharset p m (some (.ok c)) = match typeF p m.heads c with
    | (.error e, hs) => (.error (.params e), ⟨hs, m.pay, some c⟩)
    | (.ok _, hs) => match (if c.inp ≠ lowerT c.out then bodyEncode c m.pay else .ok m.pay) with
      | .error e => (.error (.py e), ⟨hs, m.pay, some c⟩)
      | .ok q => if has cte hs = false then (match encF c q with
          | .error e => (.error (.py e), ⟨hs, q, some c⟩)
          | .ok (v, q') => (.ok (), ⟨hs ++ [(cte, v)], q', some c⟩)) else (.ok (), ⟨hs, q, some c⟩) := by
  have e : (if has mimeV m.heads = false then ({ heads := m.heads ++ [(mimeV, sTxt "1.0")], pay := m.pay, charset := some c } : Msg) else { heads := m.heads, pay := m.pay, charset := some c }) = ⟨mimed m.heads, m.pay, some c⟩ := by
    unfold mimed; split <;> rfl
  unfold setCharset; dsimp only; rw [e]; dsimp only
  show (match typeF p m.heads c with | (.error e, hs) => _ | (.ok _, hs) => _) = _
  rcases typeF p m.heads c with ⟨r, hs⟩
  cases r with
  | error e => rfl
  | ok _ =>
    dsimp only
    cases (if c.inp ≠ lowerT c.out then bodyEncode c m.pay else Except.ok m.pay) with
    | error e => rfl
    | ok q =>
      dsimp only
      split
      · unfold encF; cases c.benc with
        | none => rfl
        | some k => dsimp only; cases encodePay c q <;> rfl
      · rfl
theorem setLaw_proven : SetLaw setCharset := by
  intro p m a
  constructor
  · match a with
    | none => cases e : (delP p m.heads).1 with
      | ok _ => exact ⟨_, .removed e⟩
      | error v => exact ⟨_, .kept v e⟩
    | some (.error e) => exact ⟨_, .refused e⟩
    | some (.ok c) =>
      rcases h : typeF p m.heads c with ⟨r, hs⟩
      have h := typed_iff.2 h
      cases r with
      | error e => exact ⟨_, .noType c e hs h⟩
      | ok _ =>
        obtain ⟨r, h2⟩ := conv_ex c m.pay
        cases r with
        | error e => exact ⟨_, .noBody c e hs h h2⟩
        | ok q =>
          by_cases n : Named cte hs
          · exact ⟨_, .there c hs q h h2 n⟩
          · obtain ⟨r, h3⟩ := enc_ex c q
            cases r with
            | error e => exact ⟨_, .noCte c hs q e h h2 n h3⟩
            | ok z => exact ⟨_, .added c hs q z.1 z.2 h h2 n h3⟩
  · intro R r
    cases r with
    | removed h => unfold setCharset; dsimp only; rw [h]
    | kept e h => unfold setCharset; dsimp only; rw [h]
    | refused e => rfl
    | noType c e hs h => rw [run_eq, typed_iff.1 h]
    | noBody c e hs h h2 => rw [run_eq, typed_iff.1 h]; dsimp only; rw [conv_ok h2]
    | there c hs q h h2 n => rw [run_eq, typed_iff.1 h]; dsimp only; rw [conv_ok h2]; dsimp only; rw [if_neg (by rw [has_no]; simpa using n)]
    | added c hs q v q' h h2 n h3 => rw [run_eq, typed_iff.1 h]; dsimp only; rw [conv_ok h2]; dsimp only; rw [if_pos (has_no.2 n), enc_ok h3]
    | noCte c hs q e h h2 n h3 => rw [run_eq, typed_iff.1 h]; dsimp only; rw [conv_ok h2]; dsimp only; rw [if_pos (has_no.2 n), enc_ok h3]
theorem b64_back (d : List Nat) (hd : Oct d) (h0 : d ≠ []) : a2bB64 (.bytes (b64Body d)) none true .absent none false = .ok d := by
  have h : b2aB64 (.bytes d) true 76 true none = .ok (b64Body d) := by unfold b64Body; rw [if_neg h0]; rfl
  exact b64RoundTripAll_proven d none true 76 true none none false _ hd (by simp) (by simp) h
theorem freshLaw_proven : FreshLaw setCharset := by
  intro p m t c b hp ht h1 h2 h3 hc hb b0 ho
  have ty : Typed p m.heads c (.ok ()) ((m.heads ++ [(mimeV, sTxt "1.0")]) ++ [(ctype, plainType c.out)]) := .added _ (.inr ⟨h1, rfl⟩) h2
  have n : ¬ Named cte ((m.heads ++ [(mimeV, sTxt "1.0")]) ++ [(ctype, plainType c.out)]) := by
    have a : lowerT mimeV ≠ lowerT cte := by decide +kernel
    have b : lowerT ctype ≠ lowerT cte := by decide +kernel
    simp only [Named, List.mem_append, List.mem_singleton]
    rintro ⟨h, (h' | rfl) | rfl, e⟩
    · exact h3 ⟨h, h', e⟩
    · exact a e
    · exact b e
  have go : ∀ v q, Encoded c (.text t) (.ok (v, q)) → setCharset p m (some (.ok c)) = (.ok (), ⟨m.heads ++ [(mimeV, sTxt "1.0"), (ctype, plainType c.out), (cte, v)], q, some c⟩) := by
    intro v q he
    have := (setLaw_proven p m (some (.ok c))).2 _ (.added c _ (.text t) v q ty (by rw [hp]; exact .same _ hc) n he)
    simpa using this
  refine ⟨fun k => ⟨_, go _ _ (.text 2 t b (b64Body b) k ht hb (by simp [bytesBody, k])), b64_back b ho b0⟩, fun k => ⟨_, go _ _ (.text 1 t b (quoBody b) k ht hb (by simp [bytesBody, k])), ?_⟩, fun k ha => go _ _ (.seven _ k fun u e x hx => by cases e; exact .inl (ha x hx))⟩
  obtain ⟨a, _, d⟩ := round_trip 76 (by decide) [10] (.inl rfl) b b0 ho
  unfold quoBody; rw [if_neg b0]; exact ⟨d, a⟩

/-! ### Wrong functions -/
theorem set_eq {f} (h : SetLaw f) (p m a) : f p m a = setCharset p m a := by obtain ⟨R, r⟩ := (h p m a).1; rw [(h p m a).2 R r, (setLaw_proven p m a).2 R r]
def view (r : Res) : Bool × Heads × Pay × Option Str := (match r.1 with | .ok _ => true | .error _ => false, r.2.heads, r.2.pay, r.2.charset.map (·.inp))
def pa0 : Pa := ⟨fun _ => [], fun _ => [], fun _ => [], fun _ _ => [], fun _ => [], fun _ => none⟩
theorem refuteS {f} (m a) (n : view (f pa0 m a) ≠ view (setCharset pa0 m a)) : ¬ SetLaw f := fun h => n (by rw [set_eq h])
def u8 : Ch := ⟨sTxt "utf-8", sTxt "utf-8", some 2, fun t => .ok (t.flatMap utf8Ch)⟩
def asciiC : Ch := ⟨sTxt "us-ascii", sTxt "us-ascii", none, fun t => .ok t⟩
/-- no MIME-Version -/
theorem sc_wrong1 : ¬ SetLaw (fun p m a => match setCharset p m a with | (r, m') => (r, { m' with heads := m'.heads.filter fun h => h.1 != mimeV })) := refuteS ⟨[], .none, none⟩ (some (.ok u8)) (by decide +kernel)
/-- the payload left as it is -/
theorem sc_wrong2 : ¬ SetLaw (fun p m a => match setCharset p m a with | (r, m') => (r, { m' with pay := m.pay })) := refuteS ⟨[], .text [97], none⟩ (some (.ok u8)) (by decide +kernel)
/-- the payload encoded though there is a Content-Transfer-Encoding -/
theorem sc_wrong3 : ¬ SetLaw (fun p m a => match setCharset p m a with
    | (r, m') => match a, m.pay with | some (.ok c), .text t => if has cte m.heads then (r, { m' with pay := .text (b64Body t) }) else (r, m') | _, _ => (r, m')) := refuteS ⟨[(cte, sTxt "7bit")], .text [97], none⟩ (some (.ok u8)) (by decide +kernel)
/-- always 7bit -/
theorem sc_wrong4 : ¬ SetLaw (fun p m a => match setCharset p m a with | (r, m') => (r, { m' with heads := m'.heads.map fun h => if h.2 = sTxt "8bit" then (h.1, sTxt "7bit") else h })) := refuteS ⟨[], .text [233], none⟩ (some (.ok asciiC)) (by decide +kernel)
/-- None forgets the charset only -/
theorem sc_wrong5 : ¬ SetLaw (fun p m a => match a with | none => (.ok (), { m with charset := none }) | a => setCharset p m a) := fun h => by
  have := congrArg view (set_eq h { pa0 with prm := fun _ _ => [(sTxt "text/plain", .str []), (sTxt "charset", .str (sTxt "x"))] } ⟨[(ctype, sTxt "text/plain; charset=x")], .none, none⟩ none)
  exact absurd this (by decide +kernel)
/-- nothing changed if an exception comes out -/
theorem sc_wrong6 : ¬ SetLaw (fun p m a => match setCharset p m a with | (.error e, _) => (.error e, m) | r => r) := refuteS ⟨[], .parts 1, none⟩ (some (.ok u8)) (by decide +kernel)

def SetLawHere : Prop := SetLaw setCharset ∧ FreshLaw setCharset
theorem setLawHere : SetLawHere := ⟨setLaw_proven, freshLaw_proven⟩
end PyLean.TextLibs.Em.Sc
