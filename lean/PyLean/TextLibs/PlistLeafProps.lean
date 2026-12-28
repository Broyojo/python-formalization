import PyLean.TextLibs.PlistLeaf

/-! What the leaf functions of `Lib/plistlib.py` do, for every input, in primitive terms. -/

namespace PyLean.TextLibs.Plist

open PyLean PyLean.TextLibs PyLean.Binary64

set_option linter.unusedSimpArgs false

/-! ## `UID` -/

/-- `UID(data)` (:81-88) accepts exactly the ints `0 <= data < 2**64` (a `bool` among them) and
stores the object itself (`UID(True).data` is `True`); otherwise, in this order of checks: a
non-int raises `TypeError('data must be an int')`, an int `>= 2**64` `ValueError('UIDs cannot be
>= 2**64')`, a negative one `ValueError('UIDs must be positive')`. -/
def UidInitSpec : Prop :=
  (∀ o, uidInit (.obj o) = .error (.typeError "data must be an int")) ∧
  (∀ v : Int, 2 ^ 64 ≤ v → uidInit (.int v) = .error (.valueError "UIDs cannot be >= 2**64")) ∧
  (∀ v : Int, v < 0 → uidInit (.int v) = .error (.valueError "UIDs must be positive")) ∧
  (∀ v : Int, 0 ≤ v → v < 2 ^ 64 → uidInit (.int v) = .ok (.int v)) ∧
  (∀ b, uidInit (.bool b) = .ok (.bool b))

theorem uidInitSpec_proven : UidInitSpec := by
  refine ⟨fun o => rfl, fun v h => ?_, fun v h => ?_, fun v h0 h1 => ?_, fun b => ?_⟩
  · simp only [uidInit, UData.intVal]; rw [if_pos (by omega)]
  · simp only [uidInit, UData.intVal]; rw [if_neg (by omega), if_pos h]
  · simp only [uidInit, UData.intVal]; rw [if_neg (by omega), if_neg (by omega)]
  · cases b <;> simp [uidInit, UData.intVal]

/-- `repr(UID)` (:93-94) is the class's `__name__`, `(`, `repr(data)`, `)`: the decimal digits of
an int data (the int/str limit `ValueError` past 4300 digits), `True`/`False` for a bool, and the
other object's own `repr()` (its exception passing through). -/
def UidReprSpec : Prop :=
  (∀ E name (v : Int), (toString v.natAbs).length ≤ 4300 →
    uidRepr E name (.int v) = .ok (name ++ "(" ++ toString v ++ ")")) ∧
  (∀ E name (v : Int), 4300 < (toString v.natAbs).length → uidRepr E name (.int v) = .error intStrLimitErr) ∧
  (∀ E name b, uidRepr E name (.bool b) = .ok (name ++ "(" ++ (if b then "True" else "False") ++ ")")) ∧
  (∀ E name o, uidRepr E name (.obj o) =
    match E.repr o with
    | .ok r => .ok (name ++ "(" ++ r ++ ")")
    | .error e => .error e)

theorem uidReprSpec_proven : UidReprSpec := by
  refine ⟨fun E name v h => ?_, fun E name v h => ?_, fun E name b => rfl, fun E name o => ?_⟩
  · have h' : ¬ 4300 < (toString v.natAbs).length := by omega
    simp only [uidRepr, UData.repr, intRepr, if_neg h', bind, Except.bind, pure, Except.pure]
  · simp only [uidRepr, UData.repr, intRepr, if_pos h, bind, Except.bind]
  · simp only [uidRepr, UData.repr, bind, Except.bind, pure, Except.pure]
    cases E.repr o <;> rfl

/-- `UID.__reduce__` (:96-97) gives the instance's class and the 1-tuple of its data object, so
rebuilding a `UID` the way `copy` and `pickle` do (calling the class with those arguments) gives
an instance of the same class holding the same data object whenever that data passes
`__init__`, and `__init__`'s refusal otherwise (a `data` reassigned after construction). -/
def UidReduceSpec : Prop :=
  (∀ cls d, uidReduce cls d = (cls, [d])) ∧
  (∀ cls d, uidInit d = .ok d → uidCall (uidReduce cls d).1 (uidReduce cls d).2 = .ok (cls, d)) ∧
  (∀ cls d e, uidInit d = .error e → uidCall (uidReduce cls d).1 (uidReduce cls d).2 = .error e)

theorem uidReduceSpec_proven : UidReduceSpec := by
  refine ⟨fun _ _ => rfl, fun cls d h => ?_, fun cls d e h => ?_⟩
  · simp [uidReduce, uidCall, h, bind, Except.bind, pure, Except.pure]
  · simp [uidReduce, uidCall, h, bind, Except.bind]

/-- `UID.__eq__(other)` (:99-102) returns `NotImplemented` (`none`) for anything that is not a
`UID`; for a `UID` it returns `self.data == other.data` with `self.data` on the left: `True` or
`False` by value for two ints or bools, and otherwise whatever the objects' `==` returns or
raises. -/
def UidEqSpec : Prop :=
  (∀ E d, uidEqM E d .notUid = .ok none) ∧
  (∀ E d d' x y, d.intVal = some x → d'.intVal = some y →
    uidEqM E d (.uid d') = .ok (some (.bool (decide (x = y))))) ∧
  (∀ E d d', (d.intVal = none ∨ d'.intVal = none) →
    uidEqM E d (.uid d') = match E.eq d d' with
      | .ok r => .ok (some r)
      | .error e => .error e)

theorem uidEqSpec_proven : UidEqSpec := by
  refine ⟨fun _ _ => rfl, fun E d d' x y hx hy => ?_, fun E d d' h => ?_⟩
  · simp only [uidEqM, UData.eqOp, hx, hy, bind, Except.bind, pure, Except.pure]
    cases h : decide (x = y) <;> simp_all
  · rcases h with h | h
    · simp only [uidEqM, UData.eqOp, h, bind, Except.bind, pure, Except.pure]
      cases E.eq d d' <;> rfl
    · simp only [uidEqM, UData.eqOp, h, bind, Except.bind, pure, Except.pure]
      cases d.intVal <;> cases E.eq d d' <;> rfl

/-- `UID.__hash__` (:104-105) is `hash(data)`: for an int data `n >= 0` (every data `__init__`
accepts) it is `n % (2**61 - 1)`; a negative int hashes to minus that of its absolute value
(`-1` becoming `-2`), a bool to 0 or 1, any other object to its own `hash()` (or its
exception). Two UIDs whose int data compare equal hash equal. -/
def UidHashSpec : Prop :=
  (∀ E (n : Nat), uidHash E (.int n) = .ok ((n % (2 ^ 61 - 1) : Nat) : Int)) ∧
  (∀ E (v : Int), v < 0 → uidHash E (.int v) =
    .ok (if ((-v).toNat % (2 ^ 61 - 1) : Nat) = 1 then -2 else -(((-v).toNat % (2 ^ 61 - 1) : Nat) : Int))) ∧
  (∀ E b, uidHash E (.bool b) = .ok (if b then 1 else 0)) ∧
  (∀ E o, uidHash E (.obj o) = E.hash o) ∧
  (∀ E d d', d.intVal.isSome → d'.intVal.isSome →
    uidEqM E d (.uid d') = .ok (some (.bool true)) → uidHash E d = uidHash E d')

theorem hash_of_intVal (E : UEnv) (d : UData) (x : Int) (h : d.intVal = some x) :
    uidHash E d = .ok (hashInt x) := by
  cases d with
  | int v => simp [UData.intVal] at h; subst h; rfl
  | bool b =>
    simp [UData.intVal] at h; subst h
    have h0 : hashInt 0 = 0 := by decide
    have h1 : hashInt 1 = 1 := by decide
    cases b
    · simp only [uidHash, UData.hash, h0]; rfl
    · simp only [uidHash, UData.hash, h1]; rfl
  | obj o => cases h

theorem uidHashSpec_proven : UidHashSpec := by
  refine ⟨fun E n => ?_, fun E v hv => ?_, fun E b => rfl, fun E o => rfl, fun E d d' h1 h2 h => ?_⟩
  · simp only [uidHash, UData.hash, hashInt, hashModulus]
    have : (0 : Int) ≤ (n : Int) := by omega
    simp only [this, if_true, Int.toNat_natCast]
    rw [if_neg (by omega)]
  · simp only [uidHash, UData.hash, hashInt, hashModulus]
    have : ¬ (0 ≤ v) := by omega
    simp only [this, ite_false]
    congr 1
    split <;> split <;> omega
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h1
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp h2
    have := (uidEqSpec_proven.2.1 E d d' x y hx hy).symm.trans h
    simp only [Except.ok.injEq, Option.some.injEq, UData.bool.injEq, decide_eq_true_eq] at this
    subst this
    rw [hash_of_intVal E d x hx, hash_of_intVal E d' x hy]

/-! ## Base64 -/

/-- The wrapping width `b2a_base64` uses for `wrapcol=w`: a non-zero width rounded down to a
multiple of 4, at least 4. -/
def wrapWidth (w : Nat) : Nat := if w = 0 then 0 else if w < 4 then 4 else w / 4 * 4

/-- `_encode_base64(s, maxlinelength)` (:124-125) is standard padded base64 of `s` without a final
newline, cut into lines of `maxlinelength` rounded down to a multiple of 4 (no cut for 0); then
its refusals, in argument order: a `str` or non-buffer `s`, an exception of `s`'s buffer, a
negative `maxlinelength`, one of `2**64` or more. What it writes decodes back to `s` through
`_decode_base64`, at every width. -/
def EncodeBase64Spec : Prop :=
  (∀ (d : List Nat) (w : Nat), (∀ x ∈ d, x < 256) → w < 2 ^ 64 →
    encodeBase64 (.bytes d) w =
      .ok (if wrapWidth w = 0 then Binascii.b2aBase64 d false
           else Binascii.wraplinesC (Binascii.b2aBase64 d false) (wrapWidth w))) ∧
  (∀ (s : List Nat) (w : Int), encodeBase64 (.str s) w =
    .error (.typeError "a bytes-like object is required, not 'str'")) ∧
  (∀ (t : String) (w : Int), encodeBase64 (.notBuffer t) w =
    .error (.typeError s!"a bytes-like object is required, not '{Binascii.cut100 t}'")) ∧
  (∀ (t : String) (e : PyExc) (w : Int), encodeBase64 (.raises t e) w = .error e) ∧
  (∀ (d : List Nat) (w : Int), w < 0 → encodeBase64 (.bytes d) w =
    .error (.valueError "Cannot convert negative int")) ∧
  (∀ (d : List Nat) (w : Int), 2 ^ 64 ≤ w → encodeBase64 (.bytes d) w =
    .error (.overflowError "Python int too large for C size_t")) ∧
  (∀ (d : List Nat) (w : Int) (out : List Nat), (∀ x ∈ d, x < 256) →
    encodeBase64 (.bytes d) w = .ok out → decodeBase64 (.bytes out) = .ok d)

theorem a2bB64_none (d : Binascii.Data) :
    Binascii.a2bB64 d none true .absent none false = Binascii.a2bBase64 false d := by
  rw [← Binascii.a2bB64_eq false d]
  rfl

theorem encodeBase64Spec_proven : EncodeBase64Spec := by
  have law := Binascii.b2a64OptionLaw_proven
  refine ⟨fun d w hd hw => ?_, fun s w => ?_, fun t w => ?_, fun t e w => ?_, fun d w hw => ?_,
    fun d w hw => ?_, fun d w out hd h => ?_⟩
  · have := law.1 d true w false none hd hw (by simp)
    simp only [encodeBase64]
    rw [show (none : Option Binascii.Data) = (none : Option (List Nat)).map .bytes from rfl, this]
    have hm : ∀ l : List Nat, l.map (Binascii.trAlpha Binascii.b64Alpha) = l := by
      intro l; apply List.map_id''; intro c
      unfold Binascii.trAlpha; split
      · rename_i hc
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hc)]
        simp [List.getElem_idxOf]
      · rfl
    have hf : ∀ l : List Nat, l.filter (fun _ => true) = l := fun l => List.filter_eq_self.mpr (by simp)
    simp [wrapWidth, hm, hf]
  · rfl
  · rfl
  · rfl
  · exact law.2.1 d true w false none hw
  · exact law.2.2.1 d true w false none hw
  · have := Binascii.b64RoundTripAll_proven d none true w false none none false out hd (by simp)
      (by simp) h
    simpa [decodeBase64, Binascii.decAlphaOf] using this

/-- `_decode_base64(s)` (:127-132) is the lenient standard decoder (`a2bBase64Bytes false`, which
skips the bytes outside the alphabet) on the bytes of `s`, a `str` first encoded to UTF-8: so a
`str` with non-ASCII characters decodes as if they were absent, and a lone surrogate raises the
`UnicodeEncodeError` of `str.encode`; a non-buffer raises the `TypeError` of `a2b_base64`. -/
def DecodeBase64Spec : Prop :=
  (∀ b, decodeBase64 (.bytes b) = Binascii.a2bBase64Bytes false b) ∧
  (∀ s, (∀ c ∈ s, UnicodeObj.isSurrogate c = false) →
    decodeBase64 (.str s) = Binascii.a2bBase64Bytes false (s.flatMap UnicodeObj.utf8EncodeChar)) ∧
  (∀ s, decodeBase64 (.str s) =
    match UnicodeObj.utf8Encode s .strict with
    | .ok b => Binascii.a2bBase64Bytes false b
    | .error e => .error e) ∧
  (∀ t, decodeBase64 (.notBuffer t) =
    .error (.typeError s!"argument should be bytes, buffer or ASCII string, not '{Binascii.cut100 t}'")) ∧
  (∀ t e, decodeBase64 (.raises t e) =
    .error (.typeError s!"argument should be bytes, buffer or ASCII string, not '{Binascii.cut100 t}'"))

theorem decodeBase64Spec_proven : DecodeBase64Spec := by
  refine ⟨fun b => ?_, fun s hs => ?_, fun s => ?_, fun t => ?_, fun t e => ?_⟩
  · simp [decodeBase64, a2bB64_none, Binascii.a2bBase64, Binascii.asciiBuffer, bind, Except.bind]
  · simp only [decodeBase64, UnicodeObj.utf8Encode]
    rw [UnicodeObj.utf8EncodeLoop_plain s .strict s hs (s.length + 1) 0 [] (by omega)]
    simp [a2bB64_none, Binascii.a2bBase64, Binascii.asciiBuffer, bind, Except.bind]
  · simp only [decodeBase64, bind, Except.bind]
    cases UnicodeObj.utf8Encode s .strict <;>
      simp [a2bB64_none, Binascii.a2bBase64, Binascii.asciiBuffer, bind, Except.bind]
  · simp [decodeBase64, a2bB64_none, Binascii.a2bBase64, Binascii.asciiBuffer, bind, Except.bind]
  · simp [decodeBase64, a2bB64_none, Binascii.a2bBase64, Binascii.asciiBuffer, bind, Except.bind]

/-! ## `_escape` -/

/-- DOS (`\r\n`) and Mac (`\r`) line endings made `\n`, in one pass from the left. -/
def normNl : List Nat → List Nat
  | [] => []
  | 13 :: 10 :: r => 10 :: normNl r
  | 13 :: r => 10 :: normNl r
  | c :: r => c :: normNl r

/-- The XML escape of one character. -/
def escChar (c : Nat) : List Nat :=
  if c = 38 then asc "&amp;" else if c = 60 then asc "&lt;" else if c = 62 then asc "&gt;" else [c]

/-- `_escape(text)` (:181-191) refuses a text holding a C0 control other than tab, newline and
carriage return with `ValueError("strings can't contain control characters; use bytes
instead")`; otherwise it returns the text with line endings made `\n` and `&`, `<`, `>`
escaped, each character once (so `&lt;` in the text becomes `&amp;lt;`, never `&lt;`). -/
def EscapeSpec : Prop :=
  ∀ t : List Nat, escape t =
    if ∃ c ∈ t, c < 32 ∧ c ≠ 9 ∧ c ≠ 10 ∧ c ≠ 13 then
      .error (.valueError "strings can't contain control characters; use bytes instead")
    else .ok ((normNl t).flatMap escChar)

def crlf : List Nat → List Nat
  | [] => []
  | 13 :: 10 :: r => 10 :: crlf r
  | c :: r => c :: crlf r

theorem normNl_crlf (r : List Nat) : normNl (13 :: 10 :: r) = 10 :: normNl r := by simp [normNl]
theorem normNl_cr (r : List Nat) (h : r.head? ≠ some 10) : normNl (13 :: r) = 10 :: normNl r := by
  cases r with
  | nil => simp [normNl]
  | cons y ys =>
    have : y ≠ 10 := by simpa using h
    rw [normNl.eq_def]; split <;> simp_all
theorem normNl_other (c : Nat) (r : List Nat) (h : c ≠ 13) : normNl (c :: r) = c :: normNl r := by
  rw [normNl.eq_def]; split <;> simp_all
theorem crlf_crlf (r : List Nat) : crlf (13 :: 10 :: r) = 10 :: crlf r := by simp [crlf]
theorem crlf_other (c : Nat) (r : List Nat) (h : ¬ (c = 13 ∧ r.head? = some 10)) : crlf (c :: r) = c :: crlf r := by
  rw [crlf.eq_def]; split <;> simp_all

theorem replaceAll_one (c : Nat) (w : List Nat) :
    ∀ (f : Nat) (s : List Nat), s.length < f → replaceAll [c] w f s = s.flatMap (fun x => if x = c then w else [x])
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, [], _ => rfl
  | f + 1, x :: xs, h => by
    have ih := replaceAll_one c w f xs (by simp at h; omega)
    by_cases hx : x = c
    · subst hx
      simp [replaceAll, List.isPrefixOf, ih]
    · have : ([c].isPrefixOf (x :: xs)) = false := by
        simp [List.isPrefixOf]; omega
      simp [replaceAll, this, ih, hx]

theorem replaceAll_crlf : ∀ (f : Nat) (s : List Nat), s.length < f → replaceAll [13, 10] [10] f s = crlf s
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, [], _ => rfl
  | f + 1, x :: xs, h => by
    by_cases hc : x = 13 ∧ xs.head? = some 10
    · obtain ⟨rfl, hy⟩ := hc
      cases xs with
      | nil => cases hy
      | cons y ys =>
        simp at hy; subst hy
        have ih := replaceAll_crlf f ys (by simp at h; omega)
        simp [replaceAll, List.isPrefixOf, crlf_crlf, ih]
    · have ih := replaceAll_crlf f xs (by simp at h; omega)
      have hp : ([13, 10].isPrefixOf (x :: xs)) = false := by
        cases xs with
        | nil => simp [List.isPrefixOf]
        | cons y ys => simp [List.isPrefixOf]; intro h1 h2; exact hc ⟨h1.symm, by simp [h2]⟩
      rw [crlf_other x xs hc]
      simp [replaceAll, hp, ih]

theorem crlf_then_cr : ∀ (s : List Nat),
    (crlf s).flatMap (fun x => if x = 13 then [10] else [x]) = normNl s
  | [] => rfl
  | [c] => by
    by_cases hc : c = 13
    · subst hc; rfl
    · rw [crlf_other c [] (by simp), normNl_other c [] hc]; simp [hc]; rfl
  | c :: y :: r => by
    by_cases hc : c = 13
    · subst hc
      by_cases hy : y = 10
      · subst hy; rw [crlf_crlf, normNl_crlf]; simp [crlf_then_cr r]
      · rw [crlf_other 13 (y :: r) (by simp [hy]), normNl_cr (y :: r) (by simp [hy])]
        simp [crlf_then_cr (y :: r)]
    · rw [crlf_other c (y :: r) (by simp [hc]), normNl_other c (y :: r) hc]
      simp [hc, crlf_then_cr (y :: r)]

theorem flatMap_one_len (c : Nat) (w s : List Nat) :
    strReplace [c] w s = s.flatMap (fun x => if x = c then w else [x]) :=
  replaceAll_one c w _ s (Nat.lt_succ_self _)

theorem escapeSpec_proven : EscapeSpec := by
  intro t
  unfold escape
  have hb : (t.any isCtl = true) ↔ ∃ c ∈ t, c < 32 ∧ c ≠ 9 ∧ c ≠ 10 ∧ c ≠ 13 := by
    simp [List.any_eq_true, isCtl, and_assoc]
  by_cases h : ∃ c ∈ t, c < 32 ∧ c ≠ 9 ∧ c ≠ 10 ∧ c ≠ 13
  · rw [if_pos (hb.mpr h), if_pos h]
  · rw [if_neg (fun e => h (hb.mp e)), if_neg h]
    simp only [flatMap_one_len]
    rw [strReplace, replaceAll_crlf _ t (Nat.lt_succ_self _), crlf_then_cr]
    congr 1
    simp only [List.flatMap_assoc]
    congr 1
    funext x
    by_cases h1 : x = 38
    · subst h1; simp [escChar, asc]
    · by_cases h2 : x = 60
      · subst h2; simp [escChar, asc]
      · by_cases h3 : x = 62
        · subst h3; simp [escChar, asc]
        · simp [escChar, h1, h2, h3]

/-! ## Format detection -/

/-- The eight byte strings an XML plist header may start with: `<?xml` and `<plist` as they are,
after a UTF-8 byte order mark, and in UTF-16 (big-endian after `FE FF`, little-endian after
`FF FE`). -/
def xmlHeads : List (List Nat) :=
  [asc "<?xml", asc "<plist",
   [0xEF, 0xBB, 0xBF] ++ asc "<?xml", [0xEF, 0xBB, 0xBF] ++ asc "<plist",
   [0xFE, 0xFF] ++ (asc "<?xml").flatMap (fun c => [0, c]), [0xFE, 0xFF] ++ (asc "<plist").flatMap (fun c => [0, c]),
   [0xFF, 0xFE] ++ (asc "<?xml").flatMap (fun c => [c, 0]), [0xFF, 0xFE] ++ (asc "<plist").flatMap (fun c => [c, 0])]

/-- `_is_fmt_xml(header)` (:434-460) is true exactly when the header starts with one of
`xmlHeads`. -/
def IsFmtXmlSpec : Prop := ∀ h : List Nat, isFmtXml h = xmlHeads.any (fun p => p.isPrefixOf h)

theorem take_beq_iff (p h : List Nat) : (h.take p.length == p) = p.isPrefixOf h := by
  rw [Bool.eq_iff_iff, beq_iff_eq, List.isPrefixOf_iff_prefix, List.prefix_iff_eq_take]
  exact ⟨fun e => e.symm, fun e => e.symm⟩

theorem bom_and (bom s h : List Nat) : (bom.isPrefixOf h && (bom ++ s).isPrefixOf h) = (bom ++ s).isPrefixOf h := by
  cases h2 : (bom ++ s).isPrefixOf h
  · simp
  · have : bom.isPrefixOf h = true := by
      rw [List.isPrefixOf_iff_prefix] at h2 ⊢
      exact List.IsPrefix.trans (List.prefix_append bom s) h2
    simp [this]

theorem isFmtXmlSpec_proven : IsFmtXmlSpec := by
  intro h
  simp only [isFmtXml, xmlHeads, take_beq_iff]
  simp only [List.any_cons, List.any_nil, Bool.or_false]
  have e : ∀ (bom s1 s2 : List Nat), (bom.isPrefixOf h &&
      ((bom ++ s1).isPrefixOf h || (bom ++ s2).isPrefixOf h)) =
      ((bom ++ s1).isPrefixOf h || (bom ++ s2).isPrefixOf h) := by
    intro bom s1 s2
    rw [Bool.and_or_distrib_left, bom_and, bom_and]
  simp only [encodeAscii, asciiBytes, asc, e]
  cases (List.map Char.toNat "<?xml".toList).isPrefixOf h <;>
    cases (List.map Char.toNat "<plist".toList).isPrefixOf h <;> simp [Bool.or_assoc]

/-- `_is_fmt_binary(header)` (:872-873) is true exactly when the header starts with
`b'bplist00'` (a header of fewer than 8 bytes never does). -/
def IsFmtBinarySpec : Prop := ∀ h : List Nat, isFmtBinary h = true ↔ ∃ t, h = asc "bplist00" ++ t

theorem isFmtBinarySpec_proven : IsFmtBinarySpec := by
  intro h
  simp only [isFmtBinary, asciiBytes, asc]
  have := take_beq_iff (List.map Char.toNat "bplist00".toList) h
  have hl : (List.map Char.toNat "bplist00".toList).length = 8 := rfl
  rw [hl] at this
  rw [this, List.isPrefixOf_iff_prefix]
  exact ⟨fun ⟨t, ht⟩ => ⟨t, ht.symm⟩, fun ⟨t, ht⟩ => ⟨t, ht.symm⟩⟩

end PyLean.TextLibs.Plist
