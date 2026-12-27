import PyLean.CoreLibs.CBisect.Spec

/-!
Lib/secrets.py, CPython 3.15.2. `urandom` is `os.urandom`: any function of its argument and the state, which may raise. The methods of
`_sysrand`, a `random.SystemRandom()`, are modelled down to it: `randbytes` (Lib/random.py:918-922), `getrandbits` (:910-916) and `_randbelow`
(:245-252). Text is a list of code points and `bytes` a list of ints below 256.
-/

namespace PyLean.CoreLibs.SecretsLib

open PyLean PyLean.CoreLibs.CBisect
open PyLean.CoreLibs.Functools.Eff (EM Then raise bind_run pure_run raise_run)

/-- An argument: `None`, an int, or any other object. -/
inductive Arg (ω : Type) where
  | none
  | int (n : Int)
  | obj (o : ω)
  deriving DecidableEq

structure SWorld (σ ω : Type) where
  urandom : Arg ω → EM σ (List Nat)
  /-- The truth of `o <= 0`. -/
  le0 : ω → EM σ Bool
  /-- `_sysrand._randbelow(o)`, for an object with its own `bit_length` and comparisons. -/
  below : ω → EM σ (Arg ω)

section
variable {σ ω : Type} (W : SWorld σ ω)

/-- `n.bit_length()` for `n > 0`. -/
def bitLength (n : Nat) : Nat := n.log2 + 1

/-- `int.from_bytes(b)`. -/
def fromBytes (b : List Nat) : Nat := b.foldl (fun a x => a * 256 + x) 0

/-- `getrandbits(k)`. -/
def getrandbits (k : Nat) : EM σ Nat := do
  let numbytes := (k + 7) / 8
  let b ← W.urandom (.int numbytes)
  pure (fromBytes b / 2 ^ (numbytes * 8 - k))

/-- `_randbelow(n)`; `fuel` bounds the draws. -/
def draw (n k : Nat) : Nat → EM σ (Arg ω)
  | 0 => raise .modelFuel
  | fuel + 1 => do
    let r ← getrandbits W k
    if r ≥ n then draw n k fuel else pure (.int r)

def positiveErr : PyExc := .valueError "Upper bound must be positive."
def noneErr : PyExc := .typeError "'<=' not supported between instances of 'NoneType' and 'int'"

/-- `randbelow`, :25-29. -/
def randbelow (fuel : Nat) : Arg ω → EM σ (Arg ω)
  | .none => raise noneErr
  | .int n => if n ≤ 0 then raise positiveErr else draw W n.toNat (bitLength n.toNat) fuel
  | .obj o => do if ← W.le0 o then raise positiveErr else W.below o

/-- `if nbytes is None: nbytes = DEFAULT_ENTROPY`, :43-44. -/
def asked : Arg ω → Arg ω
  | .none => .int 32
  | n => n

/-- `token_bytes`, :33-45. -/
def tokenBytes (nbytes : Arg ω) : EM σ (List Nat) := W.urandom (asked nbytes)

def hexDigit (d : Nat) : Nat := if d < 10 then 48 + d else 87 + d
/-- `bytes.hex()`. -/
def hexOf (b : List Nat) : List Nat := b.flatMap fun x => [hexDigit (x / 16), hexDigit (x % 16)]

/-- `token_hex`, :47-58. -/
def tokenHex (nbytes : Arg ω) : EM σ (List Nat) := do
  let tok ← tokenBytes W nbytes
  pure (hexOf tok)

/-- The URL-safe alphabet: `A-Z`, `a-z`, `0-9`, `-`, `_`. -/
def urlChar (i : Nat) : Nat := if i < 26 then 65 + i else if i < 52 then 71 + i else if i < 62 then i - 4 else if i = 62 then 45 else 95

/-- `base64.urlsafe_b64encode`, with padding. -/
def b64pad : List Nat → List Nat
  | a :: b :: c :: l => urlChar (a / 4) :: urlChar (a % 4 * 16 + b / 16) :: urlChar (b % 16 * 4 + c / 64) :: urlChar (c % 64) :: b64pad l
  | [a, b] => [urlChar (a / 4), urlChar (a % 4 * 16 + b / 16), urlChar (b % 16 * 4), 61]
  | [a] => [urlChar (a / 4), urlChar (a % 4 * 16), 61, 61]
  | [] => []

/-- `s.rstrip(b'=')`. -/
def rstripEq (s : List Nat) : List Nat := (s.reverse.dropWhile (· = 61)).reverse

/-- `token_urlsafe`, :60-71. `.decode('ascii')` keeps the code points; none is above 127. -/
def tokenUrlsafe (nbytes : Arg ω) : EM σ (List Nat) := do
  let tok ← tokenBytes W nbytes
  let s := rstripEq (b64pad tok)
  if s.all (· < 128) then pure s else raise (.named "UnicodeDecodeError" "")

end

/-! ### The statements -/

section
variable {σ ω : Type} (W : SWorld σ ω)

/-- The draws of `k` bits: the top `k` bits of the bytes, big-endian, until one is below `n`; at most `fuel` of them. -/
def DrawIs (n k : Nat) : Nat → σ → Py (Arg ω) × σ → Prop
  | 0, s, r => r = (.error .modelFuel, s)
  | fuel + 1, s, r => Then (W.urandom (.int ((k + 7) / 8 : Nat)) s) r fun b s =>
    let x := fromBytes b / 2 ^ ((k + 7) / 8 * 8 - k)
    (x < n → r = (.ok (.int x), s)) ∧ (n ≤ x → DrawIs n k fuel s r)

def RandbelowIs (fuel : Nat) (n : Arg ω) (s : σ) (r : Py (Arg ω) × σ) : Prop :=
  (n = .none → r = (.error (.typeError "'<=' not supported between instances of 'NoneType' and 'int'"), s)) ∧
  (∀ i, n = .int i → i ≤ 0 → r = (.error (.valueError "Upper bound must be positive."), s)) ∧
  (∀ i k : Nat, n = .int i → 2 ^ k ≤ 2 * i → i < 2 ^ k → DrawIs W i k fuel s r) ∧
  (∀ o, n = .obj o → Then (W.le0 o s) r fun le s =>
    (le = true → r = (.error (.valueError "Upper bound must be positive."), s)) ∧ (le = false → r = W.below o s))

/-- The argument of `os.urandom`: 32 for `None`, else the argument itself. -/
def Asked (n m : Arg ω) : Prop := (n = .none → m = .int 32) ∧ (n ≠ .none → m = n)

def TokenBytesIs (n : Arg ω) (s : σ) (r : Py (List Nat) × σ) : Prop := ∃ m, Asked n m ∧ r = W.urandom m s

/-- Two lower case hex digits a byte, the high one first. -/
def hexDigits : List Nat := "0123456789abcdef".toList.map Char.toNat
def TokenHexIs (n : Arg ω) (s : σ) (r : Py (List Nat) × σ) : Prop := ∃ m, Asked n m ∧ Then (W.urandom m s) r fun b s =>
  r = (.ok (b.flatMap fun x => [hexDigit (x / 16), hexDigit (x % 16)]), s)

/-- Base64 of RFC 4648 with the URL-safe alphabet and without padding. -/
def b64 : List Nat → List Nat
  | a :: b :: c :: l => urlChar (a / 4) :: urlChar (a % 4 * 16 + b / 16) :: urlChar (b % 16 * 4 + c / 64) :: urlChar (c % 64) :: b64 l
  | [a, b] => [urlChar (a / 4), urlChar (a % 4 * 16 + b / 16), urlChar (b % 16 * 4)]
  | [a] => [urlChar (a / 4), urlChar (a % 4 * 16)]
  | [] => []
def TokenUrlsafeIs (n : Arg ω) (s : σ) (r : Py (List Nat) × σ) : Prop := ∃ m, Asked n m ∧ Then (W.urandom m s) r fun b s => r = (.ok (b64 b), s)

theorem draw_iff (n k : Nat) : ∀ (fuel : Nat) (s : σ) (r : Py (Arg ω) × σ), DrawIs W n k fuel s r ↔ r = draw W n k fuel s
  | 0, _, _ => Iff.rfl
  | fuel + 1, s, r => by
    have e : draw W n k (fuel + 1) = W.urandom (.int ((k + 7) / 8 : Nat)) >>= fun b =>
        if fromBytes b / 2 ^ ((k + 7) / 8 * 8 - k) ≥ n then draw W n k fuel else pure (.int (fromBytes b / 2 ^ ((k + 7) / 8 * 8 - k) : Nat)) := by
      funext s
      simp only [draw, getrandbits, bind_run]
      rcases W.urandom (.int ((k + 7) / 8 : Nat)) s with ⟨_ | _, _⟩ <;> rfl
    rw [e]
    refine then_iff fun b s => ?_
    dsimp only
    by_cases h : fromBytes b / 2 ^ ((k + 7) / 8 * 8 - k) ≥ n
    · rw [ite_eq_left h, ← draw_iff n k fuel s r]
      exact ⟨fun g => g.2 h, fun g => ⟨fun h' => absurd h (Nat.not_le.2 h'), fun _ => g⟩⟩
    · rw [ite_eq_right h]
      exact ⟨fun g => g.1 (Nat.not_le.1 h), fun g => ⟨fun _ => g, fun h' => absurd h' h⟩⟩

theorem bits_unique {i k : Nat} (h1 : 2 ^ k ≤ 2 * i) (h2 : i < 2 ^ k) : k = bitLength i := by
  have hi : i ≠ 0 := by rintro rfl; have := Nat.two_pow_pos k; omega
  have a1 := Nat.log2_self_le hi
  have a2 : i < 2 ^ (i.log2 + 1) := Nat.lt_log2_self
  unfold bitLength
  rcases Nat.lt_trichotomy k (i.log2 + 1) with h | h | h
  · have := Nat.pow_le_pow_right (n := 2) (by decide) (show k ≤ i.log2 by omega); omega
  · exact h
  · have := Nat.pow_le_pow_right (n := 2) (by decide) (show i.log2 + 2 ≤ k by omega); rw [Nat.pow_succ] at this; omega

theorem randbelow_iff (fuel : Nat) (n : Arg ω) (s : σ) (r : Py (Arg ω) × σ) : RandbelowIs W fuel n s r ↔ r = randbelow W fuel n s := by
  unfold RandbelowIs randbelow
  cases n with
  | none => simp [raise_run, noneErr]
  | int i =>
    by_cases h : i ≤ 0
    · simp only [reduceCtorEq, false_implies, implies_true, true_and, and_true, Arg.int.injEq, forall_eq', h, ite_eq_left h, raise_run, positiveErr, true_implies]
      exact ⟨fun g => g.1, fun g => ⟨g, fun j k h1 h2 h3 => by have := Nat.two_pow_pos k; omega⟩⟩
    · simp only [reduceCtorEq, false_implies, implies_true, true_and, and_true, Arg.int.injEq, forall_eq', h, if_false, ← draw_iff]
      have e : i = (i.toNat : Int) := by omega
      have h0 : i.toNat ≠ 0 := by omega
      have a1 := Nat.log2_self_le h0
      have a2 : i.toNat < 2 ^ (i.toNat.log2 + 1) := Nat.lt_log2_self
      constructor
      · exact fun g => g i.toNat (i.toNat.log2 + 1) e (by rw [Nat.pow_succ]; omega) a2
      · intro g j k h1 h2 h3
        have : j = i.toNat := by omega
        subst this
        rw [bits_unique h2 h3]; exact g
  | obj o =>
    simp only [reduceCtorEq, false_implies, implies_true, true_and, Arg.obj.injEq, forall_eq']
    refine then_iff fun le s => ?_
    cases le <;> simp [raise_run, positiveErr]

theorem asked_iff (n m : Arg ω) : Asked n m ↔ m = asked n := by cases n <;> simp [Asked, asked]

theorem tokenBytes_iff (n : Arg ω) (s : σ) (r : Py (List Nat) × σ) : TokenBytesIs W n s r ↔ r = tokenBytes W n s :=
  ex_iff fun m => asked_iff n m

theorem tokenHex_iff (n : Arg ω) (s : σ) (r : Py (List Nat) × σ) : TokenHexIs W n s r ↔ r = tokenHex W n s :=
  (ex_iff fun m => asked_iff n m).trans (then_iff fun _ _ => Iff.rfl)

theorem urlChar_range {i : Nat} (h : i < 64) : urlChar i < 128 ∧ urlChar i ≠ 61 := by unfold urlChar; repeat' split
                                                                                      all_goals omega

/-- Every byte is below 256. -/
def Bytes (b : List Nat) : Prop := ∀ x ∈ b, x < 256

theorem pad_shape : ∀ b : List Nat, Bytes b → ∃ p, b64pad b = b64 b ++ p ∧ (∀ x ∈ p, x = 61) ∧ ∀ x ∈ b64 b, x < 128 ∧ x ≠ 61
  | [], _ => ⟨[], rfl, by simp, by simp [b64]⟩
  | [a], h => by
    have ha : a < 256 := h a (by simp)
    refine ⟨[61, 61], rfl, by simp, ?_⟩
    simp only [b64, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨urlChar_range (by omega), urlChar_range (by omega)⟩
  | [a, b], h => by
    have ha : a < 256 := h a (by simp)
    have hb : b < 256 := h b (by simp)
    refine ⟨[61], rfl, by simp, ?_⟩
    simp only [b64, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨urlChar_range (by omega), urlChar_range (by omega), urlChar_range (by omega)⟩
  | a :: b :: c :: l, h => by
    have ha : a < 256 := h a (by simp)
    have hb : b < 256 := h b (by simp)
    have hc : c < 256 := h c (by simp)
    obtain ⟨p, h1, h2, h3⟩ := pad_shape l fun x hx => h x (by simp [hx])
    refine ⟨p, by simp [b64pad, b64, h1], h2, ?_⟩
    simp only [b64, List.mem_cons, forall_eq_or_imp]
    exact ⟨urlChar_range (by omega), urlChar_range (by omega), urlChar_range (by omega), urlChar_range (by omega), h3⟩

theorem rstrip_pad {l p : List Nat} (hl : ∀ x ∈ l, x < 128 ∧ x ≠ 61) (hp : ∀ x ∈ p, x = 61) : rstripEq (l ++ p) = l := by
  rw [rstripEq, List.reverse_append, List.dropWhile_append_of_pos (by simpa using hp)]
  have : l.reverse.dropWhile (· = 61) = l.reverse := by
    cases hr : l.reverse with
    | nil => rfl
    | cons x t =>
      have : x ∈ l := by rw [← List.mem_reverse, hr]; simp
      rw [List.dropWhile_cons_of_neg (by simpa using (hl x this).2)]
  rw [this, List.reverse_reverse]

/-- For a source that gives bytes. -/
theorem tokenUrlsafe_iff (hW : ∀ m s b s', W.urandom m s = (.ok b, s') → Bytes b) (n : Arg ω) (s : σ) (r : Py (List Nat) × σ) :
    TokenUrlsafeIs W n s r ↔ r = tokenUrlsafe W n s := by
  refine (ex_iff fun m => asked_iff n m).trans ?_
  show _ ↔ r = (W.urandom _ >>= _) s
  rw [bind_run]
  rcases hb : W.urandom (asked n) s with ⟨e | b, s'⟩
  · simp [Then, Functools.Eff.Stops]
  · obtain ⟨p, h1, h2, h3⟩ := pad_shape b (hW _ _ _ _ hb)
    have h4 : rstripEq (b64pad b) = b64 b := by rw [h1]; exact rstrip_pad h3 h2
    have h5 : (b64 b).all (· < 128) = true := by simpa using fun x hx => (h3 x hx).1
    simp [Then, Functools.Eff.Stops, h4, h5, pure_run]

/-! ### Laws -/

/-- `hex` read back: the value of a digit. -/
def hexVal (c : Nat) : Nat := if c < 58 then c - 48 else c - 87
def unhex : List Nat → List Nat
  | a :: b :: l => (hexVal a * 16 + hexVal b) :: unhex l
  | _ => []
def urlVal (c : Nat) : Nat := if c = 45 then 62 else if c = 95 then 63 else if c < 58 then c + 4 else if c < 91 then c - 65 else c - 71
def unb64 : List Nat → List Nat
  | a :: b :: c :: d :: l => (urlVal a * 4 + urlVal b / 16) :: (urlVal b % 16 * 16 + urlVal c / 4) :: (urlVal c % 4 * 64 + urlVal d) :: unb64 l
  | [a, b, c] => [urlVal a * 4 + urlVal b / 16, urlVal b % 16 * 16 + urlVal c / 4]
  | [a, b] => [urlVal a * 4 + urlVal b / 16]
  | _ => []

theorem hex_back : ∀ b : List Nat, Bytes b → unhex (hexOf b) = b
  | [], _ => rfl
  | x :: l, h => by
    have hx : x < 256 := h x (by simp)
    have ih := hex_back l fun y hy => h y (by simp [hy])
    have v : ∀ d, d < 16 → hexVal (hexDigit d) = d := fun d hd => by unfold hexVal hexDigit; split <;> split <;> omega
    change (hexVal (hexDigit (x / 16)) * 16 + hexVal (hexDigit (x % 16))) :: unhex (hexOf l) = _
    rw [ih, v _ (by omega), v _ (by omega)]
    congr 1; omega

theorem url_back {i : Nat} (h : i < 64) : urlVal (urlChar i) = i := by
  have : ∀ i : Fin 64, urlVal (urlChar i) = i := by decide
  exact this ⟨i, h⟩

theorem b64_back : ∀ b : List Nat, Bytes b → unb64 (b64 b) = b
  | [], _ => rfl
  | [a], h => by
    have ha : a < 256 := h a (by simp)
    simp only [b64, unb64, url_back (show a / 4 < 64 by omega), url_back (show a % 4 * 16 < 64 by omega)]
    congr 1; omega
  | [a, b], h => by
    have ha : a < 256 := h a (by simp)
    have hb : b < 256 := h b (by simp)
    simp only [b64, unb64, url_back (show a / 4 < 64 by omega), url_back (show a % 4 * 16 + b / 16 < 64 by omega),
      url_back (show b % 16 * 4 < 64 by omega)]
    congr 1
    · omega
    · congr 1; omega
  | a :: b :: c :: l, h => by
    have ha : a < 256 := h a (by simp)
    have hb : b < 256 := h b (by simp)
    have hc : c < 256 := h c (by simp)
    simp only [b64, unb64, url_back (show a / 4 < 64 by omega), url_back (show a % 4 * 16 + b / 16 < 64 by omega),
      url_back (show b % 16 * 4 + c / 64 < 64 by omega), url_back (show c % 64 < 64 by omega), b64_back l fun y hy => h y (by simp [hy])]
    congr 1
    · omega
    · congr 1
      · omega
      · congr 1; omega

theorem b64_length : ∀ b : List Nat, (b64 b).length = (4 * b.length + 2) / 3
  | [] => rfl
  | [_] => by simp [b64]
  | [_, _] => by simp [b64]
  | _ :: _ :: _ :: l => by simp only [b64, List.length_cons, b64_length l]; omega

end

/-- `os.urandom(n)` for an int from 0: `n` bytes. -/
def Honest {σ ω : Type} (W : SWorld σ ω) : Prop := ∀ (n : Nat) s, ∃ b s', W.urandom (.int n) s = (.ok b, s') ∧ b.length = n ∧ Bytes b

/-- The number of bytes meant: 32 by default. -/
def count {ω : Type} : Arg ω → Option Nat | .none => some 32 | .int n => if n < 0 then none else some n.toNat | .obj _ => none

/-- What the docstrings promise, for `None` or an int from 0: `token_bytes` gives that many bytes, 32 for `None`; `token_hex` two digits of
`0-9a-f` for each and `token_urlsafe` a third more characters, rounded up, of `A-Za-z0-9_-`; and both texts determine the bytes, so nothing of the
source is lost: they are the bytes read back. -/
def TokenLaw : Prop := ∀ (σ ω : Type) (W : SWorld σ ω), Honest W → ∀ (n : Arg ω) (m : Nat), count n = some m → ∀ s, ∃ b s',
  Bytes b ∧ b.length = m ∧ tokenBytes W n s = (.ok b, s') ∧
  (∃ t, tokenHex W n s = (.ok t, s') ∧ t.length = 2 * m ∧ (∀ c ∈ t, c ∈ hexDigits) ∧ unhex t = b) ∧
  (∃ t, tokenUrlsafe W n s = (.ok t, s') ∧ t.length = (4 * m + 2) / 3 ∧
    (∀ c ∈ t, 65 ≤ c ∧ c ≤ 90 ∨ 97 ≤ c ∧ c ≤ 122 ∨ 48 ≤ c ∧ c ≤ 57 ∨ c = 45 ∨ c = 95) ∧ unb64 t = b)

theorem hex_mem {b : List Nat} (h : Bytes b) : ∀ c ∈ hexOf b, c ∈ hexDigits := by
  have v : ∀ d : Fin 16, hexDigit d ∈ hexDigits := by decide
  intro c hc
  obtain ⟨x, hx, hc⟩ := List.mem_flatMap.1 hc
  have := h x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact v ⟨x / 16, by omega⟩
  · exact v ⟨x % 16, by omega⟩

theorem url_mem (i : Nat) : 65 ≤ urlChar i ∧ urlChar i ≤ 90 ∨ 97 ≤ urlChar i ∧ urlChar i ≤ 122 ∨ 48 ≤ urlChar i ∧ urlChar i ≤ 57 ∨ urlChar i = 45 ∨ urlChar i = 95 := by
  unfold urlChar
  repeat' split
  all_goals omega
theorem b64_mem : ∀ b : List Nat, ∀ c ∈ b64 b, 65 ≤ c ∧ c ≤ 90 ∨ 97 ≤ c ∧ c ≤ 122 ∨ 48 ≤ c ∧ c ≤ 57 ∨ c = 45 ∨ c = 95
  | [] => by simp [b64]
  | [a] => by simp only [b64, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨url_mem _, url_mem _⟩
  | [a, b] => by simp only [b64, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨url_mem _, url_mem _, url_mem _⟩
  | a :: b :: c :: l => by
    simp only [b64, List.mem_cons, forall_eq_or_imp]; exact ⟨url_mem _, url_mem _, url_mem _, url_mem _, b64_mem l⟩

theorem count_arg {ω : Type} {n : Arg ω} {m : Nat} (hm : count n = some m) : asked n = .int m := by
  cases n with
  | none => simp [count] at hm; subst hm; rfl
  | int i =>
    simp only [count] at hm
    split at hm
    · cases hm
    · cases hm; exact congrArg Arg.int (by omega)
  | obj o => cases hm

theorem tokenLaw_proven : TokenLaw := by
  intro σ ω W hW n m hm s
  have e := count_arg hm
  obtain ⟨b, s', h1, h2, h3⟩ := hW m s
  have hb : tokenBytes W n s = (.ok b, s') := by rw [tokenBytes, e]; exact h1
  obtain ⟨p, p1, p2, p3⟩ := pad_shape b h3
  have h4 : rstripEq (b64pad b) = b64 b := by rw [p1]; exact rstrip_pad p3 p2
  have h5 : (b64 b).all (· < 128) = true := by simpa using fun x hx => (p3 x hx).1
  refine ⟨b, s', h3, h2, hb, ⟨hexOf b, by rw [tokenHex, bind_run, hb]; rfl, ?_, hex_mem h3, hex_back b h3⟩, ⟨b64 b, ?_, by rw [b64_length, h2], b64_mem b, b64_back b h3⟩⟩
  · subst h2
    clear h1 hb h3 p1 p2 p3 h4 h5 hm e p
    induction b with
    | nil => rfl
    | cons x l ih => simp only [hexOf, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at *; omega
  · rw [tokenUrlsafe, bind_run, hb]
    dsimp only
    rw [h4, h5]; rfl

/-- `randbelow(n)` for an int `n > 0` is the first draw of `k = n.bit_length()` bits that is below `n`, unchanged: so it is in `[0, n)`, and if
each of the `2 ** k` draws is equally likely, so is each of the `n` results. At least half of the draws are taken. `d i` is the `i`-th draw. -/
def BelowLaw : Prop := ∀ (n : Nat) (d : Nat → Nat), 0 < n → ∃ k, 2 ^ k ≤ 2 * n ∧ n < 2 ^ k ∧
  ((∀ i, d i < 2 ^ k) → ∀ (ω : Type) (W : SWorld Nat ω), (∀ i, getrandbits W k i = (.ok (d i), i + 1)) →
    ∀ (fuel : Nat) (r : Arg ω) (i j : Nat), randbelow W fuel (.int n) i = (.ok r, j) →
      i < j ∧ r = .int (d (j - 1)) ∧ d (j - 1) < n ∧ ∀ l, i ≤ l → l < j - 1 → n ≤ d l)

theorem belowLaw_proven : BelowLaw := by
  intro n d hn
  have a1 := Nat.log2_self_le (show n ≠ 0 by omega)
  have a2 : n < 2 ^ (n.log2 + 1) := Nat.lt_log2_self
  refine ⟨bitLength n, by unfold bitLength; rw [Nat.pow_succ]; omega, a2, fun _ ω W hd fuel r i j h => ?_⟩
  rw [randbelow, ite_eq_right (by omega), Int.toNat_natCast] at h
  generalize bitLength n = k at h hd
  induction fuel generalizing i with
  | zero => cases h
  | succ fuel ih =>
    rw [draw, bind_run, hd] at h
    dsimp only at h
    by_cases hc : d i ≥ n
    · rw [ite_eq_left hc] at h
      obtain ⟨h1, h2, h3, h4⟩ := ih (i + 1) h
      refine ⟨by omega, h2, h3, fun l h5 h6 => ?_⟩
      by_cases h7 : l = i
      · subst h7; exact hc
      · exact h4 l (by omega) h6
    · rw [ite_eq_right hc] at h
      obtain ⟨h1, h2⟩ := (Prod.mk.injEq ..).mp h
      subst h2
      exact ⟨by omega, (Except.ok.inj h1).symm, by simpa using hc, fun l _ _ => by omega⟩

/-! ### The rows -/

abbrev BelowFn := {σ ω : Type} → SWorld σ ω → Nat → Arg ω → EM σ (Arg ω)
abbrev TokenFn := {σ ω : Type} → SWorld σ ω → Arg ω → EM σ (List Nat)
def IsBelow (f : BelowFn) : Prop := ∀ (σ ω : Type) (W : SWorld σ ω) (fuel : Nat) (n : Arg ω) (s : σ) r, RandbelowIs W fuel n s r ↔ r = f W fuel n s
def IsBytes (f : TokenFn) : Prop := ∀ (σ ω : Type) (W : SWorld σ ω) (n : Arg ω) (s : σ) r, TokenBytesIs W n s r ↔ r = f W n s
def IsHex (f : TokenFn) : Prop := ∀ (σ ω : Type) (W : SWorld σ ω) (n : Arg ω) (s : σ) r, TokenHexIs W n s r ↔ r = f W n s
/-- For every source that gives bytes, which `os.urandom` always does. -/
def IsUrlsafe (f : TokenFn) : Prop := ∀ (σ ω : Type) (W : SWorld σ ω), (∀ m s b s', W.urandom m s = (.ok b, s') → Bytes b) →
  ∀ (n : Arg ω) (s : σ) r, TokenUrlsafeIs W n s r ↔ r = f W n s

namespace Wrong

/-- The source counts up; the state is the next byte and the last argument. Object 0 is `<= 0`, 1 is not, 2 raises. -/
def world : SWorld (Nat × Option (Arg Nat)) Nat where
  urandom n s := match n with
    | .int k => if k < 0 then (.error (.valueError "negative argument not allowed"), s)
      else (.ok ((List.range k.toNat).map fun i => (s.1 + i) * 37 % 256), (s.1 + k.toNat, some n))
    | _ => (.error (.typeError "an integer is required"), (s.1, some n))
  le0 o s := if o = 0 then (.ok true, s) else if o = 1 then (.ok false, s) else (.error (.valueError "le"), s)
  below o s := (.ok (.obj (o + 7)), s)

/-- 0 is allowed. -/
def zeroOk : BelowFn := fun W fuel n => match n with
  | .int 0 => pure (.int 0)
  | n => randbelow W fuel n
/-- One draw, modulo `n`: not every result is equally likely. -/
def modulo : BelowFn := fun W fuel n => match n with
  | .int i => if i ≤ 0 then raise positiveErr else do let r ← getrandbits W (bitLength i.toNat); pure (.int (r % i))
  | n => randbelow W fuel n
/-- `n` itself is among the results. -/
def inclusive : BelowFn := fun W fuel n => match n with
  | .int i => if i ≤ 0 then raise positiveErr else randbelow W fuel (.int (i + 1))
  | n => randbelow W fuel n

def sixteen : TokenFn := fun W n => tokenBytes W (match n with | .none => .int 16 | n => n)
/-- `nbytes or DEFAULT_ENTROPY`. -/
def orDefault : TokenFn := fun W n => tokenBytes W (match n with | .int 0 => .none | n => n)
def twice : TokenFn := fun W n => do let _ ← tokenBytes W n; tokenBytes W n

/-- `nbytes` counts the characters. -/
def hexChars : TokenFn := fun W n => do let t ← tokenHex W n; pure (t.take (t.length / 2))
def hexUpper : TokenFn := fun W n => do let t ← tokenHex W n; pure (t.map fun c => if c > 96 then c - 32 else c)
def hexLow : TokenFn := fun W n => do let b ← tokenBytes W n; pure (b.flatMap fun x => [hexDigit (x % 16), hexDigit (x / 16)])

def padded : TokenFn := fun W n => do let b ← tokenBytes W n; pure (b64pad b)
/-- The alphabet with `+` and `/`. -/
def standard : TokenFn := fun W n => do let t ← tokenUrlsafe W n; pure (t.map fun c => if c = 45 then 43 else if c = 95 then 47 else c)
def asHex : TokenFn := tokenHex

def val {α : Type} (r : Py α × (Nat × Option (Arg Nat))) : Option α × Nat := ((match r.1 with | .ok a => some a | _ => none), r.2.1)

end Wrong

open Wrong in
def BelowRow : Prop := IsBelow randbelow ∧ ¬ IsBelow zeroOk ∧ ¬ IsBelow modulo ∧ ¬ IsBelow inclusive
open Wrong in
def BytesRow : Prop := IsBytes tokenBytes ∧ ¬ IsBytes sixteen ∧ ¬ IsBytes orDefault ∧ ¬ IsBytes twice
open Wrong in
def HexRow : Prop := IsHex tokenHex ∧ ¬ IsHex hexChars ∧ ¬ IsHex hexUpper ∧ ¬ IsHex hexLow
open Wrong in
def UrlsafeRow : Prop := IsUrlsafe tokenUrlsafe ∧ ¬ IsUrlsafe padded ∧ ¬ IsUrlsafe standard ∧ ¬ IsUrlsafe asHex

open Wrong in
theorem belowRow_proven : BelowRow :=
  have no {f : BelowFn} (n : Arg Nat) (s) (h : val (f world 9 n s) ≠ val (randbelow world 9 n s)) : ¬ IsBelow f := fun hf =>
    h (congrArg val ((randbelow_iff world 9 n s _).1 ((hf _ _ world 9 n s _).2 rfl)))
  ⟨fun _ _ W fuel n s r => randbelow_iff W fuel n s r, no (.int 0) (0, none) (by decide +kernel), no (.int 5) (5, none) (by decide +kernel),
    no (.int 4) (4, none) (by decide +kernel)⟩
open Wrong in
theorem bytesRow_proven : BytesRow :=
  have no {f : TokenFn} (n : Arg Nat) (h : val (f world n (0, none)) ≠ val (tokenBytes world n (0, none))) : ¬ IsBytes f := fun hf =>
    h (congrArg val ((tokenBytes_iff world n _ _).1 ((hf _ _ world n _ _).2 rfl)))
  ⟨fun _ _ W n s r => tokenBytes_iff W n s r, no .none (by decide +kernel), no (.int 0) (by decide +kernel), no (.int 1) (by decide +kernel)⟩
open Wrong in
theorem hexRow_proven : HexRow :=
  have no {f : TokenFn} (n : Arg Nat) (h : val (f world n (0, none)) ≠ val (tokenHex world n (0, none))) : ¬ IsHex f := fun hf =>
    h (congrArg val ((tokenHex_iff world n _ _).1 ((hf _ _ world n _ _).2 rfl)))
  ⟨fun _ _ W n s r => tokenHex_iff W n s r, no (.int 2) (by decide +kernel), no .none (by decide +kernel), no (.int 2) (by decide +kernel)⟩

theorem world_bytes : ∀ m s b s', Wrong.world.urandom m s = (.ok b, s') → Bytes b := by
  intro m s b s' h
  cases m with
  | int k =>
    simp only [Wrong.world] at h
    split at h
    · cases h
    · obtain ⟨h1, _⟩ := (Prod.mk.injEq ..).mp h
      rw [← Except.ok.inj h1]
      intro x hx
      obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
      omega
  | none => cases h
  | obj o => cases h

open Wrong in
theorem urlsafeRow_proven : UrlsafeRow :=
  have no {f : TokenFn} (n : Arg Nat) (h : val (f world n (0, none)) ≠ val (tokenUrlsafe world n (0, none))) : ¬ IsUrlsafe f := fun hf =>
    h (congrArg val ((tokenUrlsafe_iff world world_bytes n _ _).1 ((hf _ _ world world_bytes n _ _).2 rfl)))
  ⟨fun _ _ W hW n s r => tokenUrlsafe_iff W hW n s r, no (.int 1) (by decide +kernel), no (.int 100) (by decide +kernel), no (.int 2) (by decide +kernel)⟩

end PyLean.CoreLibs.SecretsLib
