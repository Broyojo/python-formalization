import PyLean.CoreLibs.ValMod.MgFormat
import PyLean.CoreLibs.EmailRest.WordLaw
import PyLean.TextLibs.Em.B64Law

/-!
`_encode`, `Charset.__init__`, `_get_encoder`, `header_encode` and `body_encode` on actual names, texts and bytes: Lib/email/charset.py:188-192, 239-281, 318-335, 398-442

The tables ALIASES, CHARSETS and CODEC_MAP are those of the module as it is imported (add_alias, add_charset and add_codec change them). The codecs are ASCII, UTF-8, Latin-1 and `unknown-8bit`. The encoders of the modules base64mime and quoprimime are the functions of TextLibs/Em, for which the laws of these modules are proven.
-/

namespace PyLean.CoreLibs.ValMod.Csv

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailRest
open PyLean.TextLibs.Url (Enc)
open PyLean.TextLibs.Em (Oct one64 headCh phraseChar subQ under encodeT decodeT withEol linesT transT)
open Mg (encOf fitB fitB_iff unfitErr tryX_any)
open PyLean.CoreLibs.Cli (raise cs bind_run pure_run raise_run)

/-! ### The tables -/

def aliases : List (T × T) := [("ascii", "us-ascii"), ("big5hkscs", "big5-hkscs"), ("cp037", "ibm037"), ("cp1026", "ibm1026"), ("cp1140", "ibm01140"), ("cp1250", "windows-1250"), ("cp1251", "windows-1251"), ("cp1252", "windows-1252"), ("cp1253", "windows-1253"), ("cp1254", "windows-1254"),
  ("cp1255", "windows-1255"), ("cp1256", "windows-1256"), ("cp1257", "windows-1257"), ("cp1258", "windows-1258"), ("cp273", "ibm273"), ("cp424", "ibm424"), ("cp437", "ibm437"), ("cp500", "ibm500"), ("cp775", "ibm775"), ("cp850", "ibm850"), ("cp852", "ibm852"), ("cp855", "ibm855"), ("cp857", "ibm857"),
  ("cp858", "ibm00858"), ("cp860", "ibm860"), ("cp861", "ibm861"), ("cp862", "ibm862"), ("cp863", "ibm863"), ("cp864", "ibm864"), ("cp865", "ibm865"), ("cp866", "ibm866"), ("cp869", "ibm869"), ("cp874", "windows-874"), ("euc_jp", "euc-jp"), ("euc_kr", "euc-kr"), ("hz", "hz-gb-2312"),
  ("iso2022_jp", "iso-2022-jp"), ("iso2022_jp_2", "iso-2022-jp-2"), ("iso2022_kr", "iso-2022-kr"), ("iso8859-1", "iso-8859-1"), ("iso8859-10", "iso-8859-10"), ("iso8859-11", "iso-8859-11"), ("iso8859-13", "iso-8859-13"), ("iso8859-14", "iso-8859-14"), ("iso8859-15", "iso-8859-15"),
  ("iso8859-16", "iso-8859-16"), ("iso8859-2", "iso-8859-2"), ("iso8859-3", "iso-8859-3"), ("iso8859-4", "iso-8859-4"), ("iso8859-5", "iso-8859-5"), ("iso8859-6", "iso-8859-6"), ("iso8859-7", "iso-8859-7"), ("iso8859-8", "iso-8859-8-i"), ("iso8859-9", "iso-8859-9"), ("kz1048", "kz-1048"),
  ("mac-roman", "macintosh"), ("cp949", "ks_c_5601-1987")].map fun p => (cs p.1, cs p.2)
/-- The charsets with quoted-printable for headers and bodies -/
def qpNames : List T := ["iso-8859-1", "iso-8859-2", "iso-8859-3", "iso-8859-4", "iso-8859-9", "iso-8859-10", "iso-8859-13", "iso-8859-14", "iso-8859-15", "iso-8859-16", "windows-1252", "viscii"].map cs
/-- Those with base64 for both -/
def b64Names : List T := ["big5", "gb2312", "koi8-r"].map cs
def jpNames : List T := ["euc-jp", "shift_jis", "iso-2022-jp"].map cs
/-- The table CHARSETS in its order: header, body, output -/
def charsets : List (T × V × V × V) := (qpNames.map fun n => (n, V.int 1, V.int 1, V.none)) ++ [(cs "us-ascii", V.none, V.none, V.none)] ++ (["big5", "gb2312"].map fun n => (cs n, V.int 2, V.int 2, V.none)) ++
  [(cs "euc-jp", V.int 2, V.none, V.str (cs "iso-2022-jp")), (cs "shift_jis", V.int 2, V.none, V.str (cs "iso-2022-jp")), (cs "iso-2022-jp", V.int 2, V.none, V.none), (cs "koi8-r", V.int 2, V.int 2, V.none)]
def aliasOf (n : T) : T := (aliases.lookup n).getD n
def codecOf (n : T) : V := if n = cs "us-ascii" then .none else .str n

/-! ### The world -/

/-- The bytes of a text for a codec, or the error -/
def encB (t n : T) : Option (Except V T) := (encOf n).map fun e => if t.all (fitB e) = true then .ok (e.bytesOf t) else .error (unfitErr e t)
def back8 (c : Nat) : Bool := decide (c < 128) || (decide (0xDC80 ≤ c) && decide (c ≤ 0xDCFF))
def low8 (c : Nat) : Nat := if c < 128 then c else c - 0xDC00
/-- `t.encode('ascii', 'surrogateescape')`: the error is for the run of characters from the first that has no byte. -/
def escB (t : T) : Except V T := if t.all back8 = true then .ok (t.map low8) else
  let a := (t.takeWhile back8).length
  .error (.exc "UnicodeEncodeError" [.str (cs "ascii"), .str t, .int a, .int (a + ((t.drop a).takeWhile fun c => decide (128 ≤ c)).length : Nat), .str (cs "ordinal not in range(128)")])
def ofB {S : Type} : Except V T → M S V V | .ok b => pure (.byt b) | .error e => raise e
def ofS {S : Type} : Except V T → M S V V | .ok b => pure (.str b) | .error e => raise e
/-- `b.decode('ascii')`: the first byte from 128 on is the error. -/
def decA (b : T) : Except V T := if b.all (fun c => decide (c < 128)) = true then .ok b else
  let a := (b.takeWhile fun c => decide (c < 128)).length
  .error (.exc "UnicodeDecodeError" [.str (cs "ascii"), .byt b, .int a, .int (a + 1 : Nat), .str (cs "ordinal not in range(128)")])
/-- `email.base64mime.body_encode(b)`, the body in TextLibs/Em/B64.lean with its defaults -/
def lines64 (b : T) : T := match (TextLibs.Em.b64BodyP TextLibs.Em.emQ (.bytes b, .int 76, .str [10]) ({ tape := [] } : JsonMod.Any.St)).1 with | .ok (.str e) => e | _ => []
/-- `header_encode(b, c)` of base64mime and quoprimime -/
def wordOf (q : Bool) (c b : T) : T := if b = [] then [] else wordT c [] (codeT q) (coded q b)
def csT (look : T → Option T) (n : String) (a : List V) : Option M1 := match n, a with
  | "_.encode(_)", [.str t, .str c] => (encB t c).map ofB
  | "_.encode(_, _)", [.str t, .str c, .str h] => if c = cs "ascii" ∧ h = cs "surrogateescape" then some (ofB (escB t)) else none
  | "str(_, _)", [.byt b, .str c] => if c = cs "ascii" then some (ofS (decA b)) else none
  | "_.decode(_)", [.byt b, .str c] => if c = cs "ascii" then some (ofS (decA b)) else if c = cs "latin1" then some (pure (.str b)) else none
  | "_[_]", [.name "ALIASES", .str t] => some (match aliases.lookup t with | some r => pure (.str r) | none => raise (.exc "KeyError" [.str t]))
  | "ALIASES.get(_, _)", [.str t, d] => some (pure (match aliases.lookup t with | some r => .str r | none => d))
  | "CHARSETS.get(_, _)", [.str t, d] => some (pure (match charsets.lookup t with | some r => .tup [r.1, r.2.1, r.2.2] | none => d))
  | "CODEC_MAP.get(_, _)", [.str t, d] => some (pure (if t = cs "us-ascii" then .none else d))
  | "codecs.lookup(_)", [.str t] => some (match look t with | some r => pure (.obj "CodecInfo" [("name", .str r)]) | none => raise (bad "LookupError" "unknown encoding"))
  | "_encode(_, _)", [.str t, .str c] => some (if c = cs "unknown-8bit" then ofB (escB t) else match encB t c with | some r => ofB r | none => unmodelled)
  | "email.base64mime.header_length(_)", [.byt b] => some (pure (.int (((b.length + 2) / 3 * 4 : Nat) : Int)))
  | "email.quoprimime.header_length(_)", [.byt b] => some (pure (.int ((b.flatMap headCh).length : Int)))
  | "_.header_encode(_, _)", [.name m, .byt b, .str c] => some (if m = "email.base64mime" then pure (.str (wordOf false c b)) else if m = "email.quoprimime" then pure (.str (wordOf true c b)) else unmodelled)
  | "email.base64mime.body_encode(_)", [.byt b] => some (pure (.str (lines64 b)))
  | "email.quoprimime.body_encode(_)", [.str t] => some (pure (.str (if t = [] then [] else encodeT 76 [10] t)))
  | n, a => txt n a
def csC (n : String) (a : List V) : Option Bool := match n, a with
  | "isinstance(_, str)", [.str _] => some true
  | "isinstance(_, str)", [.byt _] => some false
  | "_ in _", [.str t, .name "ALIASES"] => some (aliases.lookup t).isSome
  | "_ == _", [.none, .int _] => some false
  | n, a => cmps n a
def wS (l : Tbl St) (t : TTbl) : World St V := { vI l t with
  same := fun a b => match a, b with | .int a, .int b => a == b | _, _ => false
  isExc := fun c v => isExcV c v || (c == "UnicodeError" && (isExcV "UnicodeEncodeError" v || isExcV "UnicodeDecodeError" v))
  triple := fun v => match v with | .tup [a, b, c] => pure (a, b, c) | _ => unmodelled }
def Wcs (look : T → Option T) : World St V := wS (csT look) csC
def Wcs2 (look : T → Option T) : World St V := wS (fun n a => match n, a with | "_._get_encoder(_)", [c, b] => some (getEncoder (Wcs look) (c, b)) | n, a => csT look n a) csC
structure Cs where
  input : T
  henc : V
  benc : V
  out : T
  ic : V
  oc : V
def Cs.v (c : Cs) : V := .obj "Charset" [("input_charset", .str c.input), ("header_encoding", c.henc), ("body_encoding", c.benc), ("output_charset", .str c.out), ("input_codec", c.ic), ("output_codec", c.oc)]
def noLook : T → Option T := fun _ => none
def run1 (m : M1) : Except V V := (m ⟨[], []⟩).1
/-- What `__init__` leaves: the six attributes, or its exception -/
def initF (look : T → Option T) (c : Option V) : Except V Cs := match charsetInit (Wcs look) (.name "self", c) ⟨[], []⟩ with
  | (.error e, _) => .error e
  | (.ok _, s) => match look' s "input_charset", look' s "header_encoding", look' s "body_encoding", look' s "output_charset", look' s "input_codec", look' s "output_codec" with
    | some (.str i), some h, some b, some (.str o), some ic, some oc => .ok ⟨i, h, b, o, ic, oc⟩
    | _, _, _, _, _, _ => .error .none
where look' (s : St) (n : String) : Option V := ValMod.look n s.attrs
def encodeF (t c : T) : Except V V := run1 (encodeAs (Wcs noLook) (.str t, .str c))
def encoderF (c : Cs) (b : T) : Except V V := run1 (getEncoder (Wcs noLook) (c.v, .byt b))
def headerF (c : Cs) (t : T) : Except V V := run1 (headerEncode (Wcs2 noLook) (c.v, .str t))
def bodyF (c : Cs) (v : V) : Except V V := run1 (bodyEncode (Wcs noLook) (c.v, v))

/-! ### The statement -/

/-- `i` is the name of the charset for the name `n`, in lower case: its alias, else for a codec of Python the alias of its name or that name, else `n`. -/
def Official (look : T → Option T) (n i : T) : Prop := (n, i) ∈ aliases ∨ ((∀ p ∈ aliases, p.1 ≠ n) ∧ ((look n = none ∧ i = n) ∨ ∃ d, look n = some d ∧ ((d, i) ∈ aliases ∨ ((∀ p ∈ aliases, p.1 ≠ d) ∧ i = d))))
/-- The encodings of a charset, 1 for quoted-printable, 2 for base64 and 3 for the shorter one, and the charset of its output -/
def Encodings (i : T) (h b : V) (o : T) : Prop := (i ∈ qpNames ∧ h = .int 1 ∧ b = .int 1 ∧ o = i) ∨ (i ∈ b64Names ∧ h = .int 2 ∧ b = .int 2 ∧ o = i) ∨ (i ∈ jpNames ∧ h = .int 2 ∧ b = .none ∧ o = cs "iso-2022-jp") ∨
  (i = cs "us-ascii" ∧ h = .none ∧ b = .none ∧ o = i) ∨ (i ∉ qpNames ∧ i ∉ b64Names ∧ i ∉ jpNames ∧ i ≠ cs "us-ascii" ∧ h = .int 3 ∧ b = .int 2 ∧ ((i, o) ∈ aliases ∨ ((∀ p ∈ aliases, p.1 ≠ i) ∧ o = i)))
/-- The codec of us-ascii is None. -/
def Codec (n : T) (c : V) : Prop := (n = cs "us-ascii" ∧ c = .none) ∨ (n ≠ cs "us-ascii" ∧ c = .str n)
def InitLaw (f : (T → Option T) → Option V → Except V Cs) : Prop := ∀ look,
  (∀ (t : T) v, v = .str t ∨ v = .byt t → (∀ c ∈ t, c < 128) → ∃ r, f look (some v) = .ok r ∧ Official look (lower t) r.input ∧ Encodings r.input r.henc r.benc r.out ∧ Codec r.input r.ic ∧ Codec r.out r.oc) ∧
  (∀ (t : T) v, v = .str t ∨ v = .byt t → (∃ c ∈ t, 128 ≤ c) → f look (some v) = .error (.exc "errors.CharsetError" [v])) ∧ f look none = f look (some (.str (cs "us-ascii")))
/-- `b` is what `t` is in the codec `n`: for `unknown-8bit` the characters below 128 are bytes and U+DC80 to U+DCFF stand for the bytes 0x80 to 0xFF; for the others the codec gives `t` back from `b`. -/
def Coded (n t b : T) : Prop := (n = cs "unknown-8bit" ∧ Oct b ∧ t = b.map fun x => if x < 128 then x else x + 0xDC00) ∨ ∃ e, encOf n = some e ∧ (∀ c ∈ t, e.fits c) ∧ b = e.bytesOf t ∧ TextLibs.Url.decodeWith e .strict b = .ok t
/-- A codec that the model has -/
def Known (n : T) : Prop := n = cs "unknown-8bit" ∨ (encOf n).isSome
def isEnc : V → Bool | .exc c _ => c == "UnicodeEncodeError" | _ => false
def EncodeLaw (f : T → T → Except V V) : Prop := ∀ n, Known n → ∀ t, (∀ b, Coded n t b → f t n = .ok (.byt b)) ∧ ((∀ b, ¬Coded n t b) → ∃ x, f t n = .error x ∧ isEnc x = true)
def b64mod : V := .name "email.base64mime"
def qpmod : V := .name "email.quoprimime"
/-- The length of the base64 of `n` bytes, and that of the q encoding: one character for a letter, a digit, a blank and the six signs of `plainQ`, and three for every other byte -/
def size64 (b : T) : Nat := 4 * ((b.length + 2) / 3)
def plainQ (c : Nat) : Bool := decide (65 ≤ c ∧ c ≤ 90) || decide (97 ≤ c ∧ c ≤ 122) || decide (48 ≤ c ∧ c ≤ 57) || (cs " !*+-/").contains c
def sizeQ (b : T) : Nat := b.countP plainQ + 3 * b.countP fun c => !plainQ c
/-- The module of the encoding of the charset; for 3 base64mime exactly if its text is shorter than the other one -/
def EncoderLaw (f : Cs → T → Except V V) : Prop := ∀ (c : Cs) (b : T), Oct b →
  (c.henc = .int 2 → f c b = .ok b64mod) ∧ (c.henc = .int 1 → f c b = .ok qpmod) ∧ (c.henc = .none → f c b = .ok .none) ∧
  (c.henc = .int 3 → (size64 b < sizeQ b → f c b = .ok b64mod) ∧ (sizeQ b ≤ size64 b → f c b = .ok qpmod))
/-- `x` is an encoding of the bytes `b`, only of the characters that RFC 2047 allows in a phrase: with the letter q `b` comes back from it when `_` is a blank and `=` with two hexadecimal digits a byte; with b it is the base64 of `b`, as binascii decodes it. -/
def Carries (k x b : T) : Prop := (∀ c ∈ x, phraseChar c = true) ∧ ((k = cs "q" ∧ subQ (x.flatMap under) = b ∧ x.length = sizeQ b) ∨ (k = cs "b" ∧ TextLibs.Binascii.a2bB64 (.bytes x) none true .absent none false = .ok b ∧ x.length = size64 b))
def nameOr (v : V) : T := match v with | .str t => if t = [] then cs "us-ascii" else t | _ => cs "us-ascii"
/-- A text as an encoded word of the charset; if it is not in the codec, UnicodeEncodeError -/
def HeaderLaw (f : Cs → T → Except V V) : Prop := ∀ (c : Cs) (t : T), (c.oc = .none ∨ ∃ n, c.oc = .str n) → Known (nameOr c.oc) → c.henc = .none ∨ c.henc = .int 1 ∨ c.henc = .int 2 ∨ c.henc = .int 3 →
  ((∀ b, ¬Coded (nameOr c.oc) t b) → ∃ x, f c t = .error x ∧ isEnc x = true) ∧ ∀ b, Coded (nameOr c.oc) t b →
  (c.henc = .none → f c t = .ok (.str t)) ∧ (b = [] → c.henc ≠ .none → f c t = .ok (.str [])) ∧
  (b ≠ [] → c.henc ≠ .none → ∃ k x, f c t = .ok (.str (cs "=?" ++ nameOr c.oc ++ cs "?" ++ k ++ cs "?" ++ x ++ cs "?=")) ∧ Carries k x b ∧
    (c.henc = .int 1 → k = cs "q") ∧ (c.henc = .int 2 → k = cs "b") ∧ (c.henc = .int 3 → x.length = min (size64 b) (sizeQ b)))
/-- The text `e` in lines for the bytes `b`: `decode` of base64mime gives `b`, every line has at most 76 characters, and it ends in a line feed. -/
def Lines64 (e b : T) : Prop := (TextLibs.Em.b64DecodeP TextLibs.Em.emQ (.str e) ({ tape := [] } : JsonMod.Any.St)).1 = .ok (.bytes b) ∧ (∀ l ∈ linesT e, l.length ≤ 76) ∧ [10] <:+ e
/-- For quoted-printable: `decode` of quoprimime gives the bytes with a line feed for every line end; every line has at most 76 characters. -/
def LinesQ (e b : T) : Prop := decodeT [10] e = withEol [10] b ∧ ∀ l ∈ linesT e, l.length ≤ 76
/-- A body, a text or bytes. An empty one is given back. With base64 (2) or quoted-printable (1) its bytes, for a text those of the output charset, are encoded in lines; without an encoding bytes are given back, and so is a text of ASCII, while any other text is an exception. -/
def BodyLaw (f : Cs → V → Except V V) : Prop := ∀ (c : Cs), (∃ e, encOf c.out = some e) →
  f c (.str []) = .ok (.str []) ∧ f c (.byt []) = .ok (.byt []) ∧
  (∀ (v : V) (b : T), b ≠ [] → Oct b → (v = .byt b ∨ ∃ t e, v = .str t ∧ encOf c.out = some e ∧ (∀ x ∈ t, e.fits x) ∧ b = e.bytesOf t) →
    (c.benc = .int 2 → ∃ x, f c v = .ok (.str x) ∧ Lines64 x b) ∧ (c.benc = .int 1 → ∃ x, f c v = .ok (.str x) ∧ LinesQ x b) ∧
    (c.benc = .none → (v = .byt b → f c v = .ok v) ∧ ((∀ x ∈ b, x < 128) → ∀ t, v = .str t → f c v = .ok (.str t)) ∧
      ((∃ x ∈ b, 128 ≤ x) → ∀ t, v = .str t → ∃ l, f c v = .error (.exc "UnicodeDecodeError" l)))) ∧
  ∀ (t : T) (e : Enc), encOf c.out = some e → (∃ x ∈ t, ¬e.fits x) → c.benc = .none ∨ c.benc = .int 1 ∨ c.benc = .int 2 → ∃ x, f c (.str t) = .error x ∧ isEnc x = true

/-! ### Proofs -/

theorem lookup_mem {α : Type} {t : T} {r : α} : ∀ {l : List (T × α)}, l.lookup t = some r → (t, r) ∈ l
  | [], h => by simp at h
  | (k, v) :: l, h => by
    rw [List.lookup_cons] at h
    by_cases e : t = k
    · subst e; simp only [beq_self_eq_true] at h; injection h with h; subst h; simp
    · rw [show (t == k) = false by simpa using e] at h; exact List.mem_cons_of_mem _ (lookup_mem h)
theorem lookup_no {α : Type} {t : T} : ∀ {l : List (T × α)}, l.lookup t = none → ∀ p ∈ l, p.1 ≠ t
  | [], _, _, h => by cases h
  | (k, v) :: l, h, p, hp => by
    rw [List.lookup_cons] at h
    by_cases e : t = k
    · subst e; simp only [beq_self_eq_true] at h; cases h
    · rw [show (t == k) = false by simpa using e] at h
      rcases List.mem_cons.1 hp with rfl | hp
      · exact fun h => e h.symm
      · exact lookup_no h p hp
theorem unk_none : encOf (cs "unknown-8bit") = none := by decide
theorem low_back : ∀ (t : T), t.all back8 = true → t = (t.map low8).map (fun x => if x < 128 then x else x + 0xDC00) ∧ Oct (t.map low8)
  | [], _ => ⟨rfl, fun c h => by cases h⟩
  | c :: t, h => by
    rw [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := low_back t h.2
    have hc := h.1; simp [back8] at hc
    constructor
    · rw [List.map_cons, List.map_cons, ← h1]; congr 1; unfold low8; repeat' split
      all_goals omega
    · intro x hx; rw [List.map_cons] at hx
      rcases List.mem_cons.1 hx with rfl | hx
      · unfold low8; split <;> omega
      · exact h2 x hx
theorem back_low : ∀ (b : T), Oct b → (b.map fun x => if x < 128 then x else x + 0xDC00).all back8 = true ∧ (b.map fun x => if x < 128 then x else x + 0xDC00).map low8 = b
  | [], _ => ⟨rfl, rfl⟩
  | c :: b, h => by
    obtain ⟨h1, h2⟩ := back_low b fun x hx => h x (by simp [hx])
    have hc := h c (by simp)
    constructor
    · rw [List.map_cons, List.all_cons, h1, Bool.and_true]; simp only [back8]; split <;> simp <;> omega
    · rw [List.map_cons, List.map_cons, h2]; congr 1; unfold low8; repeat' split
      all_goals omega
/-- What `_encode` gives: the bytes or an exception -/
def encR (t n : T) : Option (Except V T) := if n = cs "unknown-8bit" then some (escB t) else encB t n
theorem encR_yes {n t b : T} (h : Coded n t b) : encR t n = some (.ok b) := by
  unfold encR
  rcases h with ⟨h1, h2, h3⟩ | ⟨e, h1, h2, h3, _⟩
  · rw [ite_eq_left h1, h3]; unfold escB; rw [ite_eq_left (back_low b h2).1, (back_low b h2).2]
  · have : n ≠ cs "unknown-8bit" := by rintro rfl; rw [unk_none] at h1; cases h1
    rw [ite_eq_right this]; unfold encB; rw [h1, h3]
    have : t.all (fitB e) = true := List.all_eq_true.2 fun c hc => (fitB_iff e c).2 (h2 c hc)
    simp only [Option.map_some, ite_eq_left this]
theorem encR_no {n t : T} (hk : Known n) (h : ∀ b, ¬Coded n t b) : ∃ x, encR t n = some (.error x) ∧ isEnc x = true := by
  unfold encR
  by_cases h1 : n = cs "unknown-8bit"
  · rw [ite_eq_left h1]; unfold escB
    by_cases h2 : t.all back8 = true
    · exact absurd (.inl ⟨h1, (low_back t h2).2, (low_back t h2).1⟩) (h _)
    · rw [ite_eq_right h2]; exact ⟨_, rfl, rfl⟩
  · rw [ite_eq_right h1]
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 (hk.resolve_left h1)
    unfold encB; rw [he]
    by_cases h2 : t.all (fitB e) = true
    · have := fun c hc => (fitB_iff e c).1 (List.all_eq_true.1 h2 c hc)
      exact absurd (.inr ⟨e, he, this, rfl, TextLibs.Url.decodeWith_fits e .strict t this⟩) (h _)
    · simp only [Option.map_some, ite_eq_right h2]; exact ⟨_, rfl, rfl⟩
theorem coded_oct {n t b : T} (h : Coded n t b) : Oct b := by
  rcases h with ⟨_, h, _⟩ | ⟨e, _, h, rfl, _⟩
  · exact h
  · exact TextLibs.Url.bytesOf_lt e t h
theorem step_encode (look : T → Option T) (t n : T) (s : St) : encodeAs (Wcs look) (.str t, .str n) s = (match encR t n with | some r => ofB r | none => unmodelled) s := by
  have a1 : (Wcs look).test "_ == _" [.str n, (Wcs look).s "unknown-8bit"] s = (.ok (n == cs "unknown-8bit"), s) := rfl
  unfold encodeAs encR
  simp only [bind_run, a1]
  by_cases h : n = cs "unknown-8bit"
  · subst h; rfl
  · have : (n == cs "unknown-8bit") = false := by simpa using h
    simp only [this, Bool.false_eq_true, ite_false, h]
    show ((((encB t n).map ofB : Option M1).getD unmodelled : M1)) s = _
    cases encB t n <;> rfl
theorem encodeLaw_proven : EncodeLaw encodeF := by
  intro n hn t
  refine ⟨fun b h => ?_, fun h => ?_⟩
  · unfold encodeF run1; rw [step_encode, encR_yes h]; rfl
  · obtain ⟨x, h1, h2⟩ := encR_no hn h
    exact ⟨x, by unfold encodeF run1; rw [step_encode, h1]; rfl, h2⟩
theorem size_q {b : T} (h : Oct b) : (b.flatMap headCh).length = sizeQ b := by
  have key : ∀ c < 256, (headCh c).length = if plainQ c then 1 else 3 := by decide +kernel
  induction b with
  | nil => rfl
  | cons c b ih =>
    rw [List.flatMap_cons, List.length_append, ih fun x hx => h x (by simp [hx]), key c (h c (by simp))]
    unfold sizeQ; rw [List.countP_cons, List.countP_cons]; cases plainQ c <;> simp <;> omega
theorem size_b {b : T} (h : Oct b) : (one64 b).length = size64 b := by rw [one_len h]; unfold size64; omega
/-- The module that `_get_encoder` gives -/
def modOf (h : V) (b : T) : V := match h with
  | .int n => if n = 2 then b64mod else if n = 1 then qpmod else if n = 3 then (if size64 b < sizeQ b then b64mod else qpmod) else .none
  | _ => .none
theorem step_encoder (look : T → Option T) (c : Cs) (b : T) (hb : Oct b) (hc : c.henc = .none ∨ ∃ n, c.henc = .int n) (s : St) : getEncoder (Wcs look) (c.v, .byt b) s = (.ok (modOf c.henc b), s) := by
  obtain ⟨i, h, be, o, ic, oc⟩ := c
  dsimp only at hc ⊢
  rcases hc with rfl | ⟨n, rfl⟩
  · rfl
  have a0 : (Wcs look).attr "header_encoding" (Cs.v ⟨i, .int n, be, o, ic, oc⟩) s = (.ok (.int n), s) := rfl
  have a1 : ∀ k : Int, (Wcs look).test "_ == _" [.int n, (Wcs look).int k] s = (.ok (n == k), s) := fun _ => rfl
  have a2 : (Wcs look).call "email.base64mime.header_length(_)" [.byt b] s = (.ok (.int (((b.length + 2) / 3 * 4 : Nat) : Int)), s) := rfl
  have a3 : (Wcs look).call "email.quoprimime.header_length(_)" [.byt b] s = (.ok (.int ((b.flatMap headCh).length : Int)), s) := rfl
  have a4 : ∀ x y : Int, (Wcs look).test "_ < _" [.int x, .int y] s = (.ok (decide (x < y)), s) := fun _ _ => rfl
  unfold getEncoder modOf
  by_cases h2 : n = 2
  · subst h2; rfl
  by_cases h1 : n = 1
  · subst h1; rfl
  have b2 : (n == 2) = false := by simpa using h2
  have b1 : (n == 1) = false := by simpa using h1
  by_cases h3 : n = 3
  · have b3 : (n == 3) = true := by simpa using h3
    simp only [bind_run, a0, a1, b1, b2, b3, Bool.false_eq_true, ite_false, ite_true, a2, a3, a4, size_q hb, h1, h2]
    rw [ite_eq_left h3]
    have : (((b.length + 2) / 3 * 4 : Nat) : Int) < (sizeQ b : Int) ↔ size64 b < sizeQ b := by unfold size64; omega
    by_cases h : size64 b < sizeQ b
    · simp only [decide_eq_true (this.2 h), h, ite_true]; rfl
    · simp only [decide_eq_false (fun x => h (this.1 x)), h, Bool.false_eq_true, ite_false]; rfl
  · have b3 : (n == 3) = false := by simpa using h3
    simp only [bind_run, a0, a1, b1, b2, b3, Bool.false_eq_true, ite_false, h1, h2, h3]; rfl
theorem encoderLaw_proven : EncoderLaw encoderF := by
  intro c b hb
  have key : c.henc = .none ∨ (∃ n, c.henc = .int n) → encoderF c b = .ok (modOf c.henc b) := fun h => by unfold encoderF run1; rw [step_encoder _ c b hb h]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ⟨fun h1 => ?_, fun h1 => ?_⟩⟩ <;> rw [key (by simp [h]), h]
  · rfl
  · rfl
  · rfl
  · unfold modOf; simp [h1]
  · unfold modOf; simp [Nat.not_lt.2 h1]
theorem step_codec (W : World St V) (look : T → Option T) (hW : ∀ n v, W.attr n v = (Wcs look).attr n v) (ht : W.truth = (Wcs look).truth) (hs : W.s = (Wcs look).s) (c : Cs) (hc : c.oc = .none ∨ ∃ n, c.oc = .str n) (s : St) :
    outputCodec W c.v s = (.ok (.str (nameOr c.oc)), s) := by
  obtain ⟨i, h, be, o, ic, oc⟩ := c
  unfold outputCodec TextLibs.Lg.orV
  rw [bind_run, hW, ht, hs]
  rcases hc with h | ⟨n, h⟩ <;> dsimp only at h <;> subst h
  · rfl
  · cases n <;> rfl
theorem subQ_back {b : T} (h : Oct b) : subQ ((b.flatMap headCh).flatMap under) = b := by
  have tr : ∀ b : T, Oct b → transT headCh b = b.flatMap headCh := by
    intro d; induction d with
    | nil => intro _; rfl
    | cons c d ih =>
      intro hd
      have := ih fun x hx => hd x (by simp [hx])
      simp only [transT] at this ⊢
      rw [List.flatMap_cons, List.flatMap_cons, this, if_pos (hd c (by simp))]
  rw [← tr b h]; exact TextLibs.Em.sub_back b h
theorem headerLaw_proven : HeaderLaw headerF := by
  intro c t hc hk hh
  have a0 : outputCodec (Wcs2 noLook) c.v ⟨[], []⟩ = (.ok (.str (nameOr c.oc)), ⟨[], []⟩) := step_codec _ noLook (fun _ _ => rfl) rfl rfl c hc _
  have a1 : (Wcs2 noLook).call "_encode(_, _)" [.str t, .str (nameOr c.oc)] ⟨[], []⟩ = (match encR t (nameOr c.oc) with | some r => ofB r | none => unmodelled) ⟨[], []⟩ := by
    show (if nameOr c.oc = cs "unknown-8bit" then ofB (escB t) else match encB t (nameOr c.oc) with | some r => ofB r | none => unmodelled : M1) _ = _
    unfold encR; split
    · rfl
    · rfl
  constructor
  · intro h
    obtain ⟨x, h1, h2⟩ := encR_no hk h
    refine ⟨x, ?_, h2⟩
    unfold headerF run1 headerEncode
    simp only [bind_run, a0, a1, h1]; rfl
  · intro b hb
    have ho := coded_oct hb
    have a2 : (Wcs2 noLook).call "_._get_encoder(_)" [c.v, .byt b] ⟨[], []⟩ = (.ok (modOf c.henc b), ⟨[], []⟩) :=
      step_encoder noLook c b ho (by rcases hh with h | h | h | h <;> simp [h]) _
    have key : headerF c t = (if isNoneV (modOf c.henc b) = true then .ok (.str t) else run1 ((Wcs2 noLook).call "_.header_encode(_, _)" [modOf c.henc b, .byt b, .str (nameOr c.oc)])) := by
      unfold headerF run1 headerEncode
      simp only [bind_run, a0, a1, encR_yes hb]
      simp only [show (ofB (.ok b) ⟨[], []⟩ : R St) = (.ok (.byt b), ⟨[], []⟩) from rfl, a2]
      show ((if isNoneV (modOf c.henc b) = true then _ else _ : M1) _).1 = _
      split <;> rfl
    have h64 : run1 ((Wcs2 noLook).call "_.header_encode(_, _)" [b64mod, .byt b, .str (nameOr c.oc)]) = .ok (.str (wordOf false (nameOr c.oc) b)) := rfl
    have hqp : run1 ((Wcs2 noLook).call "_.header_encode(_, _)" [qpmod, .byt b, .str (nameOr c.oc)]) = .ok (.str (wordOf true (nameOr c.oc) b)) := rfl
    have mods : c.henc ≠ .none → (modOf c.henc b = b64mod ∧ c.henc ≠ .int 1 ∧ (c.henc = .int 3 → size64 b < sizeQ b)) ∨ (modOf c.henc b = qpmod ∧ c.henc ≠ .int 2 ∧ (c.henc = .int 3 → sizeQ b ≤ size64 b)) := by
      intro h0
      rcases hh with h | h | h | h
      · exact absurd h h0
      · right; rw [h]; exact ⟨rfl, by simp, by simp⟩
      · left; rw [h]; exact ⟨rfl, by simp, by simp⟩
      · rw [h]
        by_cases hl : size64 b < sizeQ b
        · left; exact ⟨by unfold modOf; simp [hl], by simp, fun _ => hl⟩
        · right; exact ⟨by unfold modOf; simp [hl], by simp, fun _ => by omega⟩
    refine ⟨fun h => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_⟩
    · rw [key, h]; rfl
    · subst h1; rcases mods h2 with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [key, h] <;> rfl
    · rcases mods h2 with ⟨h, h3, h4⟩ | ⟨h, h3, h4⟩
      · refine ⟨cs "b", one64 b, ?_, ⟨b_chars ho, .inr ⟨rfl, TextLibs.Em.one_back b ho, size_b ho⟩⟩, fun h => absurd h h3, fun _ => rfl, fun h5 => ?_⟩
        · rw [key, h, ite_eq_right (by decide), h64]; unfold wordOf wordT; rw [ite_eq_right h1]; simp [codeT, coded, cs]
        · rw [size_b ho]; have := h4 h5; omega
      · refine ⟨cs "q", b.flatMap headCh, ?_, ⟨q_chars ho, .inl ⟨rfl, subQ_back ho, size_q ho⟩⟩, fun _ => rfl, fun h => absurd h h3, fun h5 => ?_⟩
        · rw [key, h, ite_eq_right (by decide), hqp]; unfold wordOf wordT; rw [ite_eq_right h1]; simp [codeT, coded, cs]
        · rw [size_q ho]; have := h4 h5; omega
theorem lines64_ok {b : T} (h : Oct b) (h0 : b ≠ []) : Lines64 (lines64 b) b := by
  obtain ⟨e, h1, h2, h3, h4⟩ := TextLibs.Em.b64Lines_proven b h h0 76 (by decide) [10] (.inl rfl) ({ tape := [] } : JsonMod.Any.St)
  have he : lines64 b = e := by unfold lines64; rw [show ((76 : Nat) : Int) = 76 from rfl] at h1; rw [h1]
  rw [he]
  refine ⟨by rw [h2], ?_, h3⟩
  · simpa using h4
theorem ascii_same (e : Enc) : ∀ (t b : T), (∀ x ∈ t, e.fits x) → b = e.bytesOf t → (∀ x ∈ b, x < 128) → b = t
  | t, _, _, rfl, hx => by
    cases e with
    | ascii => rfl
    | latin1 => rfl
    | utf8 =>
      induction t with
      | nil => rfl
      | cons c t ih =>
        have hc : ∀ x ∈ UnicodeObj.utf8EncodeChar c, x < 128 := fun y hy => hx y (by show y ∈ (c :: t).flatMap _; rw [List.flatMap_cons]; exact List.mem_append_left _ hy)
        have ih := ih (fun y hy => ‹∀ x ∈ c :: t, _› y (by simp [hy])) (fun y hy => hx y (by show y ∈ (c :: t).flatMap _; rw [List.flatMap_cons]; exact List.mem_append_right _ hy))
        show (c :: t).flatMap _ = _
        rw [List.flatMap_cons, show t.flatMap UnicodeObj.utf8EncodeChar = t from ih]
        have : UnicodeObj.utf8EncodeChar c = [c] := by
          unfold UnicodeObj.utf8EncodeChar at hc ⊢
          split
          · rfl
          · rename_i h; rw [if_neg h] at hc
            exfalso
            split at hc
            · have := hc _ (List.mem_cons_self ..); omega
            · split at hc <;> · have := hc _ (List.mem_cons_self ..); omega
        rw [this]; rfl
theorem bodyLaw_proven : BodyLaw bodyF := by
  rintro ⟨i, h, be, o, ic, oc⟩ ⟨e0, he0⟩
  dsimp only at he0 ⊢
  refine ⟨rfl, rfl, fun v b hb ho hv => ?_, fun t e he hx hbe => ?_⟩
  · have hbe : b.isEmpty = false := by cases b <;> simp at hb ⊢
    have tv : truthV v = true := by
      rcases hv with rfl | ⟨t, e, rfl, _, _, rfl⟩
      · simp [truthV, hbe]
      · cases t with
        | nil => cases e <;> exact absurd rfl hb
        | cons => rfl
    have bb : ∀ s, bodyBytes (Wcs noLook) (Cs.v ⟨i, h, be, o, ic, oc⟩) v s = (.ok (.byt b), s) := by
      intro s
      rcases hv with rfl | ⟨t, e, rfl, h1, h2, h3⟩
      · rfl
      · show ((((encB t o).map ofB : Option M1).getD unmodelled : M1)) s = _
        have : t.all (fitB e) = true := List.all_eq_true.2 fun c hc => (fitB_iff e c).2 (h2 c hc)
        unfold encB; rw [h1]; simp only [Option.map_some, ite_eq_left this, h3]; rfl
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl
      refine ⟨lines64 b, ?_, lines64_ok ho hb⟩
      unfold bodyF run1 bodyEncode
      simp only [bind_run, show (Wcs noLook).truth v ⟨[], []⟩ = (.ok (truthV v), ⟨[], []⟩) from rfl, tv, Bool.true_eq_false, ite_false, show (Wcs noLook).attr "body_encoding" (Cs.v ⟨i, h, .int 2, o, ic, oc⟩) ⟨[], []⟩ = (.ok (.int 2), ⟨[], []⟩) from rfl,
        show (Wcs noLook).same (.int 2) ((Wcs noLook).int 2) = true from rfl, ite_true, bb]
      rfl
    · rintro rfl
      refine ⟨encodeT 76 [10] b, ?_, ?_⟩
      · unfold bodyF run1 bodyEncode
        simp only [bind_run, show (Wcs noLook).truth v ⟨[], []⟩ = (.ok (truthV v), ⟨[], []⟩) from rfl, tv, Bool.true_eq_false, ite_false, show (Wcs noLook).attr "body_encoding" (Cs.v ⟨i, h, .int 1, o, ic, oc⟩) ⟨[], []⟩ = (.ok (.int 1), ⟨[], []⟩) from rfl,
          show (Wcs noLook).same (.int 1) ((Wcs noLook).int 2) = false from rfl, show (Wcs noLook).same (.int 1) ((Wcs noLook).int 1) = true from rfl, Bool.false_eq_true, ite_true, bb]
        show Except.ok (V.str (if b = [] then [] else encodeT 76 [10] b)) = _
        rw [ite_eq_right hb]
      · obtain ⟨h1, _, h3⟩ := TextLibs.Em.round_trip 76 (by decide) [10] (.inl rfl) b hb ho
        exact ⟨h3, h1⟩
    · rintro rfl
      refine ⟨?_, ?_, ?_⟩
      · rintro rfl; unfold bodyF run1 bodyEncode; cases b with
        | nil => exact absurd rfl hb
        | cons => rfl
      all_goals
        intro hx t ht
        obtain ⟨e, h1, h2, h3⟩ : ∃ e, encOf o = some e ∧ (∀ x ∈ t, Enc.fits e x) ∧ b = e.bytesOf t := by
          rcases hv with hv | ⟨t', e, hv, h1, h2, h3⟩ <;> rw [ht] at hv
          · cases hv
          · injection hv with hv; subst hv; exact ⟨e, h1, h2, h3⟩
        have key : bodyF ⟨i, h, .none, o, ic, oc⟩ v = run1 (ofS (decA b)) := by
          subst ht
          unfold bodyF run1 bodyEncode
          have ee : (Wcs noLook).call "_.encode(_)" [.str t, .str o] ⟨[], []⟩ = (.ok (.byt b), ⟨[], []⟩) := bb _
          simp only [bind_run, show (Wcs noLook).truth (.str t) ⟨[], []⟩ = (.ok (truthV (.str t)), ⟨[], []⟩) from rfl, tv, Bool.true_eq_false, ite_false, show (Wcs noLook).attr "body_encoding" (Cs.v ⟨i, h, .none, o, ic, oc⟩) ⟨[], []⟩ = (.ok .none, ⟨[], []⟩) from rfl,
            show ∀ x, (Wcs noLook).same .none x = false from fun _ => rfl, Bool.false_eq_true, show (Wcs noLook).test "isinstance(_, str)" [.str t] ⟨[], []⟩ = (.ok true, ⟨[], []⟩) from rfl, ite_true,
            show (Wcs noLook).attr "output_charset" (Cs.v ⟨i, h, .none, o, ic, oc⟩) ⟨[], []⟩ = (.ok (.str o), ⟨[], []⟩) from rfl, ee]
          rfl
        rw [key]
      · have : b.all (fun c => decide (c < 128)) = true := by simpa using hx
        unfold decA; rw [ite_eq_left this]
        show Except.ok (V.str b) = _
        rw [ascii_same e t b h2 h3 hx]
      · have : ¬b.all (fun c => decide (c < 128)) = true := by
          obtain ⟨x, h1, h2⟩ := hx; intro h; have := List.all_eq_true.1 h x h1; simp at this; omega
        unfold decA; rw [ite_eq_right this]; exact ⟨_, rfl⟩
  · have hn : ¬t.all (fitB e) = true := by
      obtain ⟨x, h1, h2⟩ := hx; intro h; exact h2 ((fitB_iff e x).1 (List.all_eq_true.1 h x h1))
    have ee : ∀ s, (Wcs noLook).call "_.encode(_)" [.str t, .str o] s = (.error (unfitErr e t), s) := by
      intro s
      show ((((encB t o).map ofB : Option M1).getD unmodelled : M1)) s = _
      unfold encB; rw [he]; simp only [Option.map_some, ite_eq_right hn]; rfl
    have ht : truthV (.str t) = true := by
      cases t with
      | nil => exact absurd rfl hn
      | cons => rfl
    have bb : ∀ be s, bodyBytes (Wcs noLook) (Cs.v ⟨i, h, be, o, ic, oc⟩) (.str t) s = (.error (unfitErr e t), s) := fun _ s => ee s
    refine ⟨unfitErr e t, ?_, rfl⟩
    unfold bodyF run1 bodyEncode
    rcases hbe with rfl | rfl | rfl
    · simp only [bind_run, show (Wcs noLook).truth (.str t) ⟨[], []⟩ = (.ok (truthV (.str t)), ⟨[], []⟩) from rfl, ht, Bool.true_eq_false, ite_false, show (Wcs noLook).attr "body_encoding" (Cs.v ⟨i, h, .none, o, ic, oc⟩) ⟨[], []⟩ = (.ok .none, ⟨[], []⟩) from rfl,
        show ∀ x, (Wcs noLook).same .none x = false from fun _ => rfl, Bool.false_eq_true, show (Wcs noLook).test "isinstance(_, str)" [.str t] ⟨[], []⟩ = (.ok true, ⟨[], []⟩) from rfl, ite_true,
        show (Wcs noLook).attr "output_charset" (Cs.v ⟨i, h, .none, o, ic, oc⟩) ⟨[], []⟩ = (.ok (.str o), ⟨[], []⟩) from rfl, ee]
    · simp only [bind_run, show (Wcs noLook).truth (.str t) ⟨[], []⟩ = (.ok (truthV (.str t)), ⟨[], []⟩) from rfl, ht, Bool.true_eq_false, ite_false, show (Wcs noLook).attr "body_encoding" (Cs.v ⟨i, h, .int 1, o, ic, oc⟩) ⟨[], []⟩ = (.ok (.int 1), ⟨[], []⟩) from rfl,
        show (Wcs noLook).same (.int 1) ((Wcs noLook).int 2) = false from rfl, show (Wcs noLook).same (.int 1) ((Wcs noLook).int 1) = true from rfl, Bool.false_eq_true, ite_true, bb]
    · simp only [bind_run, show (Wcs noLook).truth (.str t) ⟨[], []⟩ = (.ok (truthV (.str t)), ⟨[], []⟩) from rfl, ht, Bool.true_eq_false, ite_false, show (Wcs noLook).attr "body_encoding" (Cs.v ⟨i, h, .int 2, o, ic, oc⟩) ⟨[], []⟩ = (.ok (.int 2), ⟨[], []⟩) from rfl,
        show (Wcs noLook).same (.int 2) ((Wcs noLook).int 2) = true from rfl, ite_true, bb]

/-! `__init__` -/

theorem split3 (i : T) : (∃ h b o, charsets.lookup i = some (h, b, o)) ∨ charsets.lookup i = none := by
  cases h : charsets.lookup i with
  | none => exact .inr rfl
  | some r => exact .inl ⟨r.1, r.2.1, r.2.2, rfl⟩
/-- What the last ten lines of `__init__` leave -/
def restOf (i : T) : Cs :=
  let r := (charsets.lookup i).getD (.int 3, .int 2, .none)
  let conv := if truthV r.2.2 = false then i else match r.2.2 with | .str o => o | _ => i
  ⟨i, r.1, r.2.1, aliasOf conv, codecOf i, codecOf (aliasOf conv)⟩
theorem alias_cases (i : T) : (i, aliasOf i) ∈ aliases ∨ ((∀ p ∈ aliases, p.1 ≠ i) ∧ aliasOf i = i) := by
  unfold aliasOf
  cases h : aliases.lookup i with
  | none => exact .inr ⟨lookup_no h, rfl⟩
  | some r => exact .inl (lookup_mem h)
theorem codec_ok (n : T) : Codec n (codecOf n) := by unfold codecOf; by_cases h : n = cs "us-ascii" <;> simp [h, Codec]
theorem rest_enc (i : T) : Encodings i (restOf i).henc (restOf i).benc (restOf i).out := by
  by_cases h1 : i ∈ qpNames
  · left; refine ⟨h1, ?_⟩
    have : ∀ i ∈ qpNames, charsets.lookup i = some (.int 1, .int 1, .none) ∧ aliases.lookup i = none := by
      have : qpNames.all (fun i => (match charsets.lookup i with | some (.int 1, .int 1, .none) => true | _ => false) && (aliases.lookup i).isNone) = true := by decide +kernel
      intro i hi; have := List.all_eq_true.1 this i hi; rw [Bool.and_eq_true] at this
      refine ⟨?_, by simpa using this.2⟩
      have := this.1; split at this
      · assumption
      · cases this
    unfold restOf aliasOf; simp only [(this i h1).1, Option.getD_some, truthV, ite_true, (this i h1).2, Option.getD_none, and_self]
  by_cases h2 : i ∈ b64Names
  · right; left; refine ⟨h2, ?_⟩
    simp only [b64Names, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h2
    rcases h2 with rfl | rfl | rfl <;> exact ⟨rfl, rfl, by decide +kernel⟩
  by_cases h3 : i ∈ jpNames
  · right; right; left; refine ⟨h3, ?_⟩
    simp only [jpNames, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h3
    rcases h3 with rfl | rfl | rfl <;> exact ⟨rfl, rfl, by decide +kernel⟩
  by_cases h4 : i = cs "us-ascii"
  · right; right; right; left; subst h4; exact ⟨rfl, rfl, rfl, by decide +kernel⟩
  right; right; right; right; refine ⟨h1, h2, h3, h4, ?_⟩
  have : charsets.lookup i = none := by
    cases h : charsets.lookup i with
    | none => rfl
    | some r =>
      have := lookup_mem h
      have k : ∀ p ∈ charsets, p.1 ∈ qpNames ∨ p.1 ∈ b64Names ∨ p.1 ∈ jpNames ∨ p.1 = cs "us-ascii" := by
        have : ∀ n ∈ charsets.map (·.1), n ∈ qpNames ∨ n ∈ b64Names ∨ n ∈ jpNames ∨ n = cs "us-ascii" := by decide +kernel
        exact fun p hp => this _ (List.mem_map_of_mem hp)
      rcases k _ this with h | h | h | h
      · exact absurd h h1
      · exact absurd h h2
      · exact absurd h h3
      · exact absurd h h4
  have e : restOf i = ⟨i, .int 3, .int 2, aliasOf i, codecOf i, codecOf (aliasOf i)⟩ := by unfold restOf; rw [this]; rfl
  rw [e]; exact ⟨rfl, rfl, alias_cases i⟩
/-- The name after the aliases and the codecs -/
def nameOf (look : T → Option T) (n : T) : T := match aliases.lookup n with | some r => r | none => match look n with | some d => aliasOf d | none => n
theorem nameOf_ok (look : T → Option T) (n : T) : Official look n (nameOf look n) := by
  unfold nameOf Official
  cases h : aliases.lookup n with
  | some r => exact .inl (lookup_mem h)
  | none => refine .inr ⟨lookup_no h, ?_⟩; cases h2 : look n with
    | none => exact .inl ⟨rfl, rfl⟩
    | some d => exact .inr ⟨d, rfl, alias_cases d⟩
theorem step_official (look : T → Option T) (n : T) (s : St) : officialName (Wcs look) (.str n) s = (.ok (.str (nameOf look n)), s) := by
  have a1 : (Wcs look).test "_ in _" [.str n, (Wcs look).glob "ALIASES"] s = (.ok (aliases.lookup n).isSome, s) := rfl
  have a2 : EmailMod.idx (Wcs look) ((Wcs look).glob "ALIASES") (.str n) s = (match aliases.lookup n with | some r => pure (.str r) | none => raise (.exc "KeyError" [.str n]) : M1) s := rfl
  have a3 : (Wcs look).call "codecs.lookup(_)" [.str n] s = (match look n with | some r => pure (.obj "CodecInfo" [("name", .str r)]) | none => raise (bad "LookupError" "unknown encoding") : M1) s := rfl
  unfold officialName nameOf
  simp only [bind_run, a1]
  cases h : aliases.lookup n with
  | some r => simp only [Option.isSome_some, ite_true]; rw [a2, h]; rfl
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
    rw [bind_run, tryX_any, bind_run, a3]
    cases h2 : look n with
    | none => rfl
    | some d =>
      show ((Wcs look).call "ALIASES.get(_, _)" [.str d, .str d]) s = _
      show ((pure (match aliases.lookup d with | some r => V.str r | none => V.str d)) : M1) s = _
      dsimp only; unfold aliasOf; cases aliases.lookup d <;> rfl
/-- The name as a text: a text of ASCII is itself, and so are bytes of ASCII. -/
theorem step_ascii (look : T → Option T) (t : T) (v : V) (hv : v = .str t ∨ v = .byt t) (s : St) : asciiName (Wcs look) v s = if (∀ c ∈ t, c < 128) then (.ok (.str t), s) else (.error (.exc "errors.CharsetError" [v]), s) := by
  have fit : (t.all (fitB .ascii) = true) ↔ ∀ c ∈ t, c < 128 := by simp [fitB]
  have fit2 : (t.all (fun c => decide (c < 128)) = true) ↔ ∀ c ∈ t, c < 128 := by simp
  unfold asciiName
  rw [tryX_any, bind_run]
  rcases hv with rfl | rfl
  · have a1 : (Wcs look).test "isinstance(_, str)" [.str t] s = (.ok true, s) := rfl
    have a2 : (Wcs look).call "_.encode(_)" [.str t, (Wcs look).s "ascii"] s = (ofB (if t.all (fitB .ascii) = true then .ok t else .error (unfitErr .ascii t)) : M1) s := rfl
    simp only [a1, ite_true, do_, bind_run, a2]
    by_cases h : ∀ c ∈ t, c < 128
    · rw [ite_eq_left (fit.2 h), ite_eq_left h]; rfl
    · rw [ite_eq_right (fun x => h (fit.1 x)), ite_eq_right h]; rfl
  · have a1 : (Wcs look).test "isinstance(_, str)" [.byt t] s = (.ok false, s) := rfl
    have a2 : (Wcs look).call "str(_, _)" [.byt t, (Wcs look).s "ascii"] s = (ofS (decA t) : M1) s := rfl
    simp only [a1, Bool.false_eq_true, ite_false, a2]
    unfold decA
    by_cases h : ∀ c ∈ t, c < 128
    · rw [ite_eq_left (fit2.2 h), ite_eq_left h]; rfl
    · rw [ite_eq_right (fun x => h (fit2.1 x)), ite_eq_right h]; rfl
theorem init_run (look : T → Option T) (t : T) (v : V) (hv : v = .str t ∨ v = .byt t) : initF look (some v) = if (∀ c ∈ t, c < 128) then .ok (restOf (nameOf look (lower t))) else .error (.exc "errors.CharsetError" [v]) := by
  have a0 := step_ascii look t v hv ⟨[], []⟩
  unfold initF charsetInit
  dsimp only [Option.getD_some]
  rw [bind_run, a0]
  by_cases h : ∀ c ∈ t, c < 128
  · rw [ite_eq_left h, ite_eq_left h]
    have a1 : (Wcs look).call "_.lower()" [.str t] ⟨[], []⟩ = (.ok (.str (lower t)), ⟨[], []⟩) := rfl
    dsimp only
    rw [bind_run, a1]; dsimp only
    rw [bind_run, step_official]; dsimp only
    generalize nameOf look (lower t) = i
    have b1 : ∀ (n : String) (v : V) (s : St), (Wcs look).setattr n (.name "self") v s = (.ok (), { s with attrs := (n, v) :: s.attrs }) := fun _ _ _ => rfl
    have b2 : ∀ (n : String) (s : St), (Wcs look).attr n (.name "self") s = (match ValMod.look n s.attrs with | some x => (.ok x, s) | none => unmodelled s) := fun _ _ => rfl
    have b3 : ∀ d s, (Wcs look).call "CHARSETS.get(_, _)" [.str i, d] s = (.ok (match charsets.lookup i with | some r => .tup [r.1, r.2.1, r.2.2] | none => d), s) := fun _ _ => rfl
    have b4 : ∀ (n : T) s, (Wcs look).call "ALIASES.get(_, _)" [.str n, .str n] s = (.ok (.str (aliasOf n)), s) := by
      intro n s
      show ((pure (match aliases.lookup n with | some r => V.str r | none => V.str n)) : M1) s = _
      unfold aliasOf; cases aliases.lookup n <;> rfl
    have b5 : ∀ (n : T) s, (Wcs look).call "CODEC_MAP.get(_, _)" [.str n, .str n] s = (.ok (codecOf n), s) := fun _ _ => rfl
    have b6 : ∀ a b c s, (Wcs look).triple (.tup [a, b, c]) s = (.ok (a, b, c), s) := fun _ _ _ _ => rfl
    have b7 : ∀ v s, (Wcs look).truth v s = (.ok (truthV v), s) := fun _ _ => rfl
    have conv : (truthV ((charsets.lookup i).getD (.int 3, .int 2, .none)).2.2 = false) ∨ ∃ o, ((charsets.lookup i).getD (.int 3, .int 2, .none)).2.2 = .str o ∧ truthV (.str o) = true := by
      cases h : charsets.lookup i with
      | none => exact .inl rfl
      | some r =>
        have k : ∀ p ∈ charsets, truthV p.2.2.2 = false ∨ p.2.2.2 = .str (cs "iso-2022-jp") := by
          intro p hp
          simp only [charsets, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with ((⟨_, _, rfl⟩ | rfl) | ⟨_, _, rfl⟩) | rfl | rfl | rfl | rfl <;> first | exact .inl rfl | exact .inr rfl
        rcases k _ (lookup_mem h) with h | h
        · exact .inl h
        · exact .inr ⟨_, h, rfl⟩
    have tr : (match charsets.lookup i with | some r => V.tup [r.1, r.2.1, r.2.2] | none => (Wcs look).tup [(Wcs look).int 3, (Wcs look).int 2, (Wcs look).none]) = (let r := (charsets.lookup i).getD (.int 3, .int 2, .none); .tup [r.1, r.2.1, r.2.2]) := by
      cases charsets.lookup i <;> rfl
    unfold restOf
    generalize hr : (charsets.lookup i).getD (.int 3, .int 2, .none) = r at conv tr ⊢
    obtain ⟨h1, h2, h3⟩ := r
    simp only [bind_run, b1, b2, ValMod.look, ite_true, b3, tr, b6, b7]
    rcases conv with hc | ⟨o, hc, ho⟩
    · dsimp only at hc
      simp only [hc, ite_true, b2, bind_run, ValMod.look, b4, b5]
      rfl
    · dsimp only at hc; subst hc
      simp only [ho, Bool.true_eq_false, ite_false, pure_run, b2, bind_run, ValMod.look, b4, b5]
      rfl
  · rw [ite_eq_right h, ite_eq_right h]
theorem initLaw_proven : InitLaw initF := by
  intro look
  refine ⟨fun t v hv h => ?_, fun t v hv h => ?_, rfl⟩
  · refine ⟨_, by rw [init_run look t v hv, ite_eq_left h], nameOf_ok look _, rest_enc _, codec_ok _, codec_ok _⟩
  · rw [init_run look t v hv, ite_eq_right]; obtain ⟨c, h1, h2⟩ := h; intro h; have := h c h1; omega

/-- The five functions together -/
def CharsetValues : Prop := EncodeLaw encodeF ∧ InitLaw initF ∧ EncoderLaw encoderF ∧ HeaderLaw headerF ∧ BodyLaw bodyF
theorem charsetValues_proven : CharsetValues := ⟨encodeLaw_proven, initLaw_proven, encoderLaw_proven, headerLaw_proven, bodyLaw_proven⟩
end PyLean.CoreLibs.ValMod.Csv
