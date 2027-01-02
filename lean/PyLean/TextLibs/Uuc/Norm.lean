import PyLean.UnicodeObj.CodecsMend
import PyLean.TextLibs.Chs.Laws
import PyLean.Registry

/-! normalize_encoding() of Lib/encodings/__init__.py (:45-66), CPython 3.15.2. -/

namespace PyLean.TextLibs.Uuc.Norm

open PyLean PyLean.UnicodeObj PyLean.UnicodeObj.Wrap

/-- The argument: a str, bytes, a bytearray, or an object of a class without a method isascii; instances of subclasses too -/
inductive Name where
  | text (t : Str)
  | bytes (b : Bytes)
  | bytearray (b : Bytes)
  | other (cls : String)
deriving Repr, DecidableEq
/-- A call of warnings.warn(): message, category, stacklevel -/
abbrev Warned := List (String × String × Nat)
def told : String × String × Nat := ("Support for non-ascii encoding names will be removed in 3.17", "DeprecationWarning", 2)
/-- str(b, "ascii") (:58) -/
def fromBytes (b : Bytes) : Py Str := (asciiDec {} (b.length + 1) [Chs.bytesO b]).map (·.1)
/-- isascii() of a str and of a bytearray (:60) -/
def isAscii (t : List Nat) : Bool := t.all (· < 128)
/-- The calls of warnings.warn() and the outcome; warn is what this call does: nothing, or it raises. -/
def normalize (warn : Py Unit) (x : Name) : Warned × Py Str :=
  let x : Py Name := match x with | .bytes b => (fromBytes b).map .text | x => .ok x
  match x with
  | .error e => ([], .error e)
  | .ok (.other c) => ([], .error (.named "AttributeError" ("'" ++ tpCutS 100 c ++ "' object has no attribute 'isascii'")))
  | .ok (.text t) => if isAscii t then ([], Codecs.normalizeEncodingC t) else ([told], warn.bind fun _ => Codecs.normalizeEncodingC t)
  | .ok (.bytearray b) | .ok (.bytes b) =>
    let refuse := .error (.typeError "_normalize_encoding() argument 'encoding' must be str, not bytearray")
    if isAscii b then ([], refuse) else ([told], warn.bind fun _ => refuse)

/-- The words of a name in ASCII, up to its first NUL, with one `_` between two of them -/
def joined (t : Str) : Str := [95].intercalate (Codecs.nameWords (t.takeWhile (· ≠ 0)))
def warning : String × String × Nat := ("Support for non-ascii encoding names will be removed in 3.17", "DeprecationWarning", 2)
def NormLaw (f : Py Unit → Name → Warned × Py Str) : Prop := ∀ warn,
  (∀ t : Str, t.length < 2 ^ 63 → (∀ c ∈ t, c < 128) → f warn (.text t) = ([], .ok (joined t))) ∧
  (∀ t : Str, (∃ c ∈ t, 128 ≤ c) → (∀ e, warn = .error e → f warn (.text t) = ([warning], .error e)) ∧ (warn = .ok () → f warn (.text t) = ([warning], Codecs.normalizeEncodingC t))) ∧
  (∀ b : Bytes, (∀ t, fromBytes b = .ok t → f warn (.bytes b) = f warn (.text t)) ∧ ∀ e, fromBytes b = .error e → f warn (.bytes b) = ([], .error e)) ∧
  (∀ c, f warn (.other c) = ([], .error (.named "AttributeError" ("'" ++ tpCutS 100 c ++ "' object has no attribute 'isascii'")))) ∧
  ∀ b : Bytes, ((∀ c ∈ b, c < 128) → f warn (.bytearray b) = ([], .error (.typeError "_normalize_encoding() argument 'encoding' must be str, not bytearray"))) ∧
    ((∃ c ∈ b, 128 ≤ c) → (∀ e, warn = .error e → f warn (.bytearray b) = ([warning], .error e)) ∧
      (warn = .ok () → f warn (.bytearray b) = ([warning], .error (.typeError "_normalize_encoding() argument 'encoding' must be str, not bytearray"))))
/-- For a name that is not ASCII, the callee has this law for a lone surrogate. -/
def NormHere : Prop := NormLaw normalize ∧ ∀ s e, utf8Encode s .strict = .error e → Codecs.normalizeEncodingC s = .error e

theorem ascii_iff (t : List Nat) : isAscii t = true ↔ ∀ c ∈ t, c < 128 := by simp [isAscii]
theorem ascii_not {t : List Nat} (h : ∃ c ∈ t, 128 ≤ c) : isAscii t = false := by
  cases q : isAscii t with
  | false => rfl
  | true => obtain ⟨c, m, g⟩ := h; have := (ascii_iff t).1 q c m; omega
theorem normHere : NormHere := by
  refine ⟨fun warn => ⟨fun t l h => ?_, fun t h => ?_, fun b => ⟨fun t h => ?_, fun e h => ?_⟩, fun c => rfl, fun b => ⟨fun h => ?_, fun h => ?_⟩⟩, Codecs.Mend.norm_proven.2⟩
  · simp only [normalize, (ascii_iff t).2 h, if_true, Codecs.Mend.norm_proven.1 t l h, joined]
  · simp only [normalize, ascii_not h]
    exact ⟨fun e q => by rw [q]; rfl, fun q => by rw [q]; rfl⟩
  · simp only [normalize, h, Except.map]
  · simp only [normalize, h, Except.map]
  · simp only [normalize, (ascii_iff b).2 h, if_true]
  · simp only [normalize, ascii_not h]
    exact ⟨fun e q => by rw [q]; rfl, fun q => by rw [q]; rfl⟩

/-! ### Wrong functions -/

/-- No warning -/
theorem norm_wrong1 : ¬NormLaw (fun w x => ([], (normalize w x).2)) := fun l => absurd (((l (.ok ())).2.1 [233] ⟨233, by simp, by omega⟩).2 rfl) (by decide +kernel)
/-- Small letters -/
theorem norm_wrong2 : ¬NormLaw (fun w x => match x with | .text t => normalize w (.text (t.map fun c => if 65 ≤ c ∧ c ≤ 90 then c + 32 else c)) | x => normalize w x) := fun l => absurd ((l (.ok ())).1 [65] (by decide) (by decide)) (by decide +kernel)
/-- A dot is a separator. -/
theorem norm_wrong3 : ¬NormLaw (fun w x => match x with | .text t => normalize w (.text (t.map fun c => if c = 46 then 45 else c)) | x => normalize w x) := fun l => absurd ((l (.ok ())).1 [97, 46, 97] (by decide) (by decide)) (by decide +kernel)
/-- A warning that is an error is passed over. -/
theorem norm_wrong4 : ¬NormLaw (fun _ x => normalize (.ok ()) x) := fun l => absurd (((l (.error (.named "DeprecationWarning" ""))).2.1 [233] ⟨233, by simp, by omega⟩).1 _ rfl) (by decide +kernel)
/-- bytes are refused. -/
theorem norm_wrong5 : ¬NormLaw (fun w x => match x with | .bytes _ => normalize w (.other "bytes") | x => normalize w x) := fun l => absurd (((l (.ok ())).2.2.1 [97]).1 [97] (by decide +kernel)) (by decide +kernel)
/-- A bytearray is taken as bytes. -/
theorem norm_wrong6 : ¬NormLaw (fun w x => match x with | .bytearray b => normalize w (.bytes b) | x => normalize w x) := fun l => absurd (((l (.ok ())).2.2.2.2 [97]).1 (by decide)) (by decide +kernel)

end PyLean.TextLibs.Uuc.Norm
namespace PyLean.TextLibs
open PyLean.Registry

def encNormEntries : List Entry := [
  { id := "encodings-normalize-encoding", pyFile := "Lib/encodings/__init__.py", pyFns := ["normalize_encoding"]
    statement := "normalize_encoding(encoding). bytes are first decoded with str(encoding, 'ascii'), whose UnicodeDecodeError goes on for one that is not ASCII. For a text in ASCII: its words, the longest runs of letters, digits and dots before the first NUL, joined by one '_', with their case kept; so what stands before the first and behind the last word leaves nothing, and the answer may be empty. For another text: warnings.warn('Support for non-ascii encoding names will be removed in 3.17', DeprecationWarning, stacklevel=2) is called once; if that raises, by the filters, this exception goes on, and else the answer is that of _codecs._normalize_encoding(encoding), which for a text with a lone surrogate is the UnicodeEncodeError of UTF-8. No warning is given in any other case but the next. A bytearray has a method isascii too: one that is not ASCII gives the same warning, and then each is a TypeError \"_normalize_encoding() argument 'encoding' must be str, not bytearray\". An object of a class K without a method isascii, such as None or a number, is an AttributeError \"'K' object has no attribute 'isascii'\", where K is cut behind 100 bytes."
    source := "Lib/encodings/__init__.py:45-66", status := .proven, prop := ``Uuc.Norm.NormHere, thm := some ``Uuc.Norm.normHere
    notes := "Uuc/Norm.lean. The function of _codecs is the model of UnicodeObj (normalizeEncodingC), with the entries unicodeobj-codecs-normalize-encoding-doc and unicodeobj-codecs-normalize-encoding-value; what it gives for a text that is not ASCII, where each such character parts two words, is its model and checked by the difftest, and not said as a rule here. str(encoding, 'ascii') is the model of the ASCII decoder. Wrong functions refuted there: norm_wrong1 to 6. Limits: instances of subclasses of str, bytes and bytearray are taken by their content; one that overrides isascii, and an object of another class with a method isascii, such as a UserString, is outside; so is a bytearray of a subclass, whose own name the TypeError has. A text has fewer than 2 ** 63 characters. MemoryError is outside. An exception is known by its class and its text. Difftest: difftest/textlibs_uucodec.py runs the real function with warnings that are recorded or are errors." }
]
end PyLean.TextLibs
