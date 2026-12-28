import PyLean.TextLibs.BinasciiSpecUu
import PyLean.TextLibs.BinasciiSpecHex
import PyLean.TextLibs.BinasciiSpecQpEnc

/-!
The laws of the uu, hex and quoted-printable functions of `Modules/binascii.c` fix the functions, and mistakes that a
person could make in them are refuted.
-/

set_option linter.deprecated false
set_option maxRecDepth 100000

namespace PyLean.TextLibs.Binascii

open PyLean

/-- `binascii_hexlify_impl`, `Modules/binascii.c:2260-2266`: its body is the text of `binascii_b2a_hex_impl`. -/
def hexlifyA (d : Data) (sep : SepArg) (group : Py Int) : Py (List Nat) := do
  let b ← bufData d
  let g ← group
  if g < -(2 ^ 63) ∨ g > 2 ^ 63 - 1 then
    throw (.overflowError "Python int too large to convert to C ssize_t")
  strhexBytes b sep g

/-- `binascii_unhexlify_impl`, `Modules/binascii.c:2361-2366`: one call of `binascii_a2b_hex_impl`. -/
def unhexlifyA (d ig : Data) : Py (List Nat) := a2bHexI d ig

def HexEncodeBoth : Prop := HexEncodeLaw b2aHexA ∧ HexEncodeLaw hexlifyA
theorem hexEncodeBoth_proven : HexEncodeBoth := ⟨hexEncode_proven, hexEncode_proven⟩
def HexDecodeBoth : Prop := HexDecodeLaw a2bHexI ∧ HexDecodeLaw unhexlifyA
theorem hexDecodeBoth_proven : HexDecodeBoth := ⟨hexDecode_proven, hexDecode_proven⟩
def UuDecodeProp : Prop := UuDecodeLaw a2bUuA
theorem uuDecodeProp_proven : UuDecodeProp := uuDecode_proven
def UuEncodeProp : Prop := UuEncodeLaw b2aUuA
theorem uuEncodeProp_proven : UuEncodeProp := uuEncode_proven
def QpDecodeProp : Prop := QpDecodeLaw a2bQpA
theorem qpDecodeProp_proven : QpDecodeProp := qpDecode_proven
def QpEncodeProp : Prop := QpEncodeLaw b2aQpA
theorem qpEncodeProp_proven : QpEncodeProp := qpEncode_proven

/-! ### The laws leave no choice -/

theorem qpDecode_unique (f : Data → Py Bool → Py (List Nat)) (hf : QpDecodeLaw f) (s : List Nat) (h : Bool) :
    f (.bytes s) (.ok h) = a2bQpA (.bytes s) (.ok h) := by
  obtain ⟨ps, hg, rfl⟩ := hf.1 s
  rw [hf.2.1 ps h hg, qpDecode_proven.2.1 ps h hg]

theorem qpEncode_unique (f : Data → Py Bool → Py Bool → Py Bool → Py (List Nat)) (hf : QpEncodeLaw f) (d : List Nat)
    (hd : ∀ c ∈ d, c < 256) (q t h : Bool) :
    f (.bytes d) (.ok q) (.ok t) (.ok h) = b2aQpA (.bytes d) (.ok q) (.ok t) (.ok h) := by
  have hc : qpCrlf d = true ↔ FirstEndCr d := qpCrlf_iff d
  cases t with
  | true =>
    obtain ⟨ls, last, rows, h1, h2, h3, h4, rfl⟩ := hf.2.1 q h d
    rw [hf.1 q h _ ls last rows h1 h2 h3 h4 hc hd, qpEncode_proven.1 q h _ ls last rows h1 h2 h3 h4 hc hd]
  | false =>
    obtain ⟨rows, h3, h4⟩ := hf.2.2.2.1 q h d
    rw [hf.2.2.1 q h _ d rows h3 h4 hc hd, qpEncode_proven.2.2.1 q h _ d rows h3 h4 hc hd]

/-! ### Type names in the messages: a function that never cuts them, and one that cuts at 100 characters -/

def longName : String := String.ofList (List.replicate 101 'a')
/-- 100 characters of two bytes each. -/
def wideName : String := String.ofList (List.replicate 100 'é')

theorem cut_long : cut100 longName ≠ longName := by decide
theorem cut_wide : cut100 wideName ≠ String.ofList (wideName.toList.take 100) := by decide

/-- The message with the name as `nm` gives it. -/
def withName (nm : String → String) (pre : String) (d : Data) (r : Py (List Nat)) : Py (List Nat) :=
  match d with
  | .notBuffer t => .error (.typeError (pre ++ nm t ++ "'"))
  | _ => r
def preY : String := "a bytes-like object is required, not '"
def preA : String := "argument should be bytes, buffer or ASCII string, not '"

theorem withName_ne {nm : String → String} {pre t : String} {r : Py (List Nat)} (h : cut100 t ≠ nm t)
    (e : withName nm pre (.notBuffer t) r = .error (.typeError (pre ++ cut100 t ++ "'"))) : False := by
  simp only [withName, Except.error.injEq, PyExc.typeError.injEq] at e
  have e := congrArg String.toList e
  simp only [String.toList_append, List.append_assoc, List.append_cancel_left_eq, List.append_cancel_right_eq] at e
  exact h (String.toList_inj.1 e).symm

/-- None of the six laws lets a function pass that writes names as `nm` does. -/
def NamesWrong (nm : String → String) : Prop :=
    ¬ UuDecodeLaw (fun d => withName nm preA d (a2bUuA d)) ∧
    ¬ UuEncodeLaw (fun d q => withName nm preY d (b2aUuA d q)) ∧
    ¬ HexEncodeLaw (fun d s g => withName nm preY d (b2aHexA d s g)) ∧
    ¬ HexDecodeLaw (fun d g => withName nm preA d (a2bHexI d g)) ∧
    ¬ QpDecodeLaw (fun d q => withName nm preA d (a2bQpA d q)) ∧
    ¬ QpEncodeLaw (fun d q t h => withName nm preY d (b2aQpA d q t h))

theorem names_wrong (nm : String → String) (t : String) (h : cut100 t ≠ nm t) : NamesWrong nm := by
  refine ⟨fun H => withName_ne h (H.2.2.2 t default).1, fun H => withName_ne h (H.2.2.2.2.1 t (.ok true)),
    fun H => withName_ne h (H.2.2.2.2.2.2.2.2.2.2.1 t .absent (.ok 1)), fun H => withName_ne h (H.2.2.2.1 t default default).1,
    fun H => withName_ne h (H.2.2.2.2.1 t default (.ok true)).1, fun H => withName_ne h (H.2.2.2.2.2.1 t (.ok true) (.ok true) (.ok true))⟩

/-- `names_wrong` for the name as it is, and for its first 100 characters. -/
theorem uncut_wrong : NamesWrong id := names_wrong id longName cut_long
theorem cutChars_wrong : NamesWrong (fun t => String.ofList (t.toList.take 100)) := names_wrong (fun t => String.ofList (t.toList.take 100)) wideName cut_wide

/-- The separator of a subclass instance is what its own `__len__` and the text say together: a function that tests the
length of the text instead. -/
theorem hexSubLen_wrong : ¬ HexEncodeLaw (fun d s g => match s with
    | .sub true v _ => b2aHexA d (.str v) g | .sub false v _ => b2aHexA d (.bytes v) g | s => b2aHexA d s g) := fun h =>
  absurd (h.2.2.2.2.2.2.1 [1, 2] true [58, 59] 1 1 (by decide) (by decide) (by decide)) (by decide)

/-! ### `a2b_uu` -/

/-- No test of the characters: any other is masked to six bits. -/
def uuDecNoIllegal : Data → Py (List Nat)
  | .bytes (c :: r) => a2bUuA (.bytes (c :: r.map fun x => if uuLegal x then x else 32 + (x + 224) % 64))
  | d => a2bUuA d
theorem uuDecNoIllegal_wrong : ¬ UuDecodeLaw uuDecNoIllegal := fun h => absurd (h.1 [35, 1, 32, 32, 32]) (by decide)

/-- What follows the characters of the line is not looked at. -/
def uuDecNoTrail : Data → Py (List Nat)
  | .bytes (c :: r) => a2bUuA (.bytes (c :: r.take (uuChars ((c + 224) % 64))))
  | d => a2bUuA d
theorem uuDecNoTrail_wrong : ¬ UuDecodeLaw uuDecNoTrail := fun h => absurd (h.1 [32, 65]) (by decide)

/-- A short line gives only the bytes that are there. -/
def uuDecNoFill : Data → Py (List Nat)
  | .bytes (c :: r) => (a2bUuA (.bytes (c :: r))).map (·.take (r.length * 6 / 8))
  | d => a2bUuA d
theorem uuDecNoFill_wrong : ¬ UuDecodeLaw uuDecNoFill := fun h => absurd (h.1 [35, 65]) (by decide)

/-- Empty data is an empty line. -/
def uuDecEmpty : Data → Py (List Nat)
  | .bytes [] => .ok []
  | d => a2bUuA d
theorem uuDecEmpty_wrong : ¬ UuDecodeLaw uuDecEmpty := fun h => absurd (h.1 []) (by decide)

/-- A backtick is refused. -/
def uuDecNoTick : Data → Py (List Nat)
  | .bytes (c :: r) => if (r.take (uuChars ((c + 224) % 64))).contains 96 then .error (err "Illegal char") else a2bUuA (.bytes (c :: r))
  | d => a2bUuA d
theorem uuDecNoTick_wrong : ¬ UuDecodeLaw uuDecNoTick := fun h => absurd (h.1 [33, 96, 96]) (by decide)

/-! ### `b2a_uu` -/

/-- `backtick` is ignored. -/
theorem uuEncNoTick_wrong : ¬ UuEncodeLaw (fun d q => do let _ ← q; b2aUuA d (.ok false)) := fun h =>
  absurd (h.1 [0] true (by decide) (by decide)) (by decide)
/-- No newline at the end. -/
theorem uuEncNoNl_wrong : ¬ UuEncodeLaw (fun d q => (b2aUuA d q).map List.dropLast) := fun h =>
  absurd (h.1 [0] true (by decide) (by decide)) (by decide)
/-- Only the characters that the data needs, as base64 without padding would have. -/
theorem uuEncShort_wrong : ¬ UuEncodeLaw (fun d q => (b2aUuA d q).map fun l =>
    match d with | .bytes b => l.take (1 + uuChars b.length) ++ [10] | _ => l) := fun h =>
  absurd (h.1 [1] false (by decide) (by decide)) (by decide)
/-- With `backtick` the length of empty data is still a space. -/
theorem uuEncLen_wrong : ¬ UuEncodeLaw (fun d q => match d, q with
    | .bytes [], .ok _ => .ok [32, 10] | d, q => b2aUuA d q) := fun h =>
  absurd (h.1 [] true (by decide) (by decide)) (by decide)
/-- 45 bytes are refused as well. -/
theorem uuEncLimit_wrong : ¬ UuEncodeLaw (fun d q => match d with
    | .bytes b => if b.length ≥ 45 then .error (err "At most 45 bytes at once") else b2aUuA d q
    | d => b2aUuA d q) := fun h =>
  absurd (h.1 (List.replicate 45 0) false (by decide) (by decide)) (by decide)

/-! ### `b2a_hex` -/

/-- Upper-case digits. -/
theorem hexUpper_wrong : ¬ HexEncodeLaw (fun d s g => (b2aHexA d s g).map upper) := fun h =>
  absurd (h.2.1 [171] 1 (by decide) (by decide) (by decide)) (by decide)
/-- Groups are counted from the left for every `bytes_per_sep`. -/
theorem hexLeft_wrong : ¬ HexEncodeLaw (fun d s g => b2aHexA d s (g.map fun g => -(g.natAbs : Int))) := fun h =>
  absurd (h.1 [1, 2, 3] (.bytes [58]) 58 2 (by decide) (by decide) (by decide) (Or.inl rfl)) (by decide)
/-- A separator behind the last group too. -/
theorem hexTail_wrong : ¬ HexEncodeLaw (fun d s g => (b2aHexA d s g).map fun l =>
    match s with | .bytes [c] => l ++ [c] | _ => l) := fun h =>
  absurd (h.1 [1] (.bytes [58]) 58 1 (by decide) (by decide) (by decide) (Or.inl rfl)) (by decide)
/-- The low digit first. -/
theorem hexSwap_wrong : ¬ HexEncodeLaw (fun d s g => match d with
    | .bytes b => b2aHexA (.bytes (b.map fun x => x % 16 * 16 + x / 16)) s g | d => b2aHexA d s g) := fun h =>
  absurd (h.2.1 [18] 1 (by decide) (by decide) (by decide)) (by decide)
/-- A `bytes_per_sep` of 0 is refused. -/
theorem hexZero_wrong : ¬ HexEncodeLaw (fun d s g => match g with
    | .ok 0 => .error (.valueError "bytes_per_sep must not be 0") | g => b2aHexA d s g) := fun h =>
  absurd (h.2.1 [18] 0 (by decide) (by decide) (by decide)) (by decide)

/-! ### `a2b_hex` -/

/-- An odd last digit is dropped. -/
theorem unhexOdd_wrong : ¬ HexDecodeLaw (fun d g => match d with
    | .bytes s => a2bHexI (.bytes (s.take (s.length / 2 * 2))) g | d => a2bHexI d g) := fun h =>
  absurd (h.1 [49] []) (by decide)
/-- A byte that is no digit counts as 0. -/
theorem unhexZero_wrong : ¬ HexDecodeLaw (fun d g => match d with
    | .bytes s => a2bHexI (.bytes (s.map fun c => if (hexValue c).isNone then 48 else c)) g | d => a2bHexI d g) := fun h =>
  absurd (h.1 [103, 49] []) (by decide)
/-- A digit that `ignorechars` names is left out. -/
theorem unhexIgnore_wrong : ¬ HexDecodeLaw (fun d g => match d, g with
    | .bytes s, .bytes i => a2bHexI (.bytes (s.filter fun c => !i.contains c)) (.bytes []) | d, g => a2bHexI d g) := fun h =>
  absurd (h.1 [49, 49] [49]) (by decide)
/-- The length is tested before the digits, as before 3.15. -/
theorem unhexOrder_wrong : ¬ HexDecodeLaw (fun d g => match d with
    | .bytes s => if s.length % 2 = 1 then .error (err "Odd number of hexadecimal digits") else a2bHexI d g
    | d => a2bHexI d g) := fun h =>
  absurd (h.1 [103] []) (by decide)
/-- Upper-case digits are refused. -/
theorem unhexLower_wrong : ¬ HexDecodeLaw (fun d g => match d with
    | .bytes s => if s.any (fun c => 65 ≤ c && c ≤ 70) then .error (err "Non-hexadecimal digit found") else a2bHexI d g
    | d => a2bHexI d g) := fun h =>
  absurd (h.1 [65, 65] []) (by decide)

/-! ### `a2b_qp` -/

/-- A wrong decoder of byte strings, for the other arguments the right one. -/
def qpDecBy (g : Bool → List Nat → List Nat) (d : Data) (h : Py Bool) : Py (List Nat) :=
  match d, h with
  | .bytes s, .ok h => .ok (g h s)
  | d, h => a2bQpA d h

/-- A `=` before something that is no code is dropped. -/
def qpDropBare (h : Bool) : List Nat → List Nat
  | 61 :: a :: r => if isHexChar a || a == 10 || a == 13 || a == 61 then a2bQpLoop h (r.length + 3) (61 :: a :: r)
      else a2bQpLoop h (r.length + 2) (a :: r)
  | s => a2bQpLoop h (s.length + 1) s
theorem qpDropBare_wrong : ¬ QpDecodeLaw (qpDecBy qpDropBare) := fun h =>
  absurd (qpDecode_unique _ h [61, 122, 122] false) (by decide)
/-- A `=` at the very end is kept. -/
theorem qpKeepLast_wrong : ¬ QpDecodeLaw (qpDecBy fun h s =>
    a2bQpLoop h (s.length + 1) s ++ (if s.getLast? = some 61 then [61] else [])) := fun h =>
  absurd (qpDecode_unique _ h [97, 61] false) (by decide)
/-- A soft break `=\r` ends with the `\r`, so what follows is kept. -/
theorem qpCrOnly_wrong : ¬ QpDecodeLaw (qpDecBy fun h s =>
    match s with | 61 :: 13 :: r => a2bQpLoop h (r.length + 1) r | s => a2bQpLoop h (s.length + 1) s) := fun h =>
  absurd (qpDecode_unique _ h [61, 13, 97, 10, 98] false) (by decide)
/-- `header` is ignored. -/
theorem qpNoHeader_wrong : ¬ QpDecodeLaw (qpDecBy fun _ s => a2bQpLoop false (s.length + 1) s) := fun h =>
  absurd (qpDecode_unique _ h [95] true) (by decide)
/-- `_` is a space in every text. -/
theorem qpAlwaysHeader_wrong : ¬ QpDecodeLaw (qpDecBy fun _ s => a2bQpLoop true (s.length + 1) s) := fun h =>
  absurd (qpDecode_unique _ h [95] false) (by decide)

/-! ### `b2a_qp` -/

def qpEncBy (g : QpOpts → List Nat → List Nat) (d : Data) (q t h : Py Bool) : Py (List Nat) :=
  match d, q, t, h with
  | .bytes s, .ok q, .ok t, .ok h => .ok (g ⟨q, t, h⟩ s)
  | d, q, t, h => b2aQpA d q t h

/-- Every byte as `=XX` without a line break. -/
theorem qpAllCodes_wrong : ¬ QpEncodeLaw (qpEncBy fun _ s => s.flatMap fun c => 61 :: toHex c) := fun h =>
  absurd (qpEncode_unique _ h [97] (by decide) false true false) (by decide)
/-- No soft line break. -/
theorem qpNoSoft_wrong : ¬ QpEncodeLaw (qpEncBy fun o s =>
    if s.length ≤ 100 ∧ s.all (fun c => c == 97) then s else b2aQp s o) := fun h =>
  absurd (qpEncode_unique _ h (List.replicate 80 97) (by decide) false true false) (by decide)
/-- Rows of 76 characters and the `=`: the test is `>` instead of `>=`. -/
theorem qpRow76_wrong : ¬ QpEncodeLaw (qpEncBy fun o s =>
    if s.length ≤ 100 ∧ s.all (fun c => c == 97) ∧ 77 ≤ s.length then s.take 76 ++ [61, 10] ++ s.drop 76 else b2aQp s o) := fun h =>
  absurd (qpEncode_unique _ h (List.replicate 80 97) (by decide) false true false) (by decide)
/-- A blank before a line end is left as it is. -/
def qpBlank (o : QpOpts) (s : List Nat) : List Nat :=
  match s with | [97, 32, 10] => [97, 32, 10] | s => b2aQp s o
theorem qpBlank_wrong : ¬ QpEncodeLaw (qpEncBy qpBlank) := fun h =>
  absurd (qpEncode_unique _ h [97, 32, 10] (by decide) false true false) (by decide)
/-- Every line keeps its own line end. -/
theorem qpOwnEnd_wrong : ¬ QpEncodeLaw (qpEncBy fun o s =>
    if s.all (fun c => c == 97 || c == 10 || c == 13) ∧ s.length ≤ 9 then s else b2aQp s o) := fun h =>
  absurd (qpEncode_unique _ h [97, 13, 10, 97, 10] (by decide) false true false) (by decide)
/-- `quotetabs` for tabs only, not for spaces. -/
theorem qpTabsOnly_wrong : ¬ QpEncodeLaw (qpEncBy fun o s => if s.contains 9 then b2aQp s o else b2aQp s { o with quotetabs := false }) :=
  fun h => absurd (qpEncode_unique _ h [32, 97] (by decide) true true false) (by decide)
/-- Line ends stay when the data is no text. -/
theorem qpBinary_wrong : ¬ QpEncodeLaw (qpEncBy fun o s => b2aQp s { o with istext := true }) := fun h =>
  absurd (qpEncode_unique _ h [97, 10] (by decide) false false false) (by decide)
/-- A dot that is alone on a line stays. -/
theorem qpDot_wrong : ¬ QpEncodeLaw (qpEncBy fun o s => if s = [46] then [46] else b2aQp s o) := fun h =>
  absurd (qpEncode_unique _ h [46] (by decide) false true false) (by decide)

end PyLean.TextLibs.Binascii
