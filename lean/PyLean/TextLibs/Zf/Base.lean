import PyLean.TextLibs.Wv.Base
import PyLean.TextLibs.UrlQuoteProps
import PyLean.TextLibs.PathModel
import PyLean.ImportSys.Zip

/-!
What the bodies of Lib/zipfile/__init__.py, CPython 3.15.2, share: `struct` with the formats of that file, the bit operations of ints, the two encodings of names, a file, and an entry of an archive.
-/

set_option linter.deprecated false
namespace PyLean.TextLibs.Zf

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb
open PyLean.TextLibs.Wv (B le unle)

/-! ### Numbers -/

/-- `a & b` for ints -/
def andI : Int → Int → Int
  | .ofNat a, .ofNat b => (a &&& b : Nat)
  | .ofNat a, .negSucc b => (a ^^^ (a &&& b) : Nat)
  | .negSucc a, .ofNat b => (b ^^^ (b &&& a) : Nat)
  | .negSucc a, .negSucc b => .negSucc (a ||| b)
/-- `a | b` for ints -/
def orI : Int → Int → Int
  | .ofNat a, .ofNat b => (a ||| b : Nat)
  | .ofNat a, .negSucc b => .negSucc (b ^^^ (b &&& a))
  | .negSucc a, .ofNat b => .negSucc (a ^^^ (a &&& b))
  | .negSucc a, .negSucc b => .negSucc (a &&& b)
/-- `~a` -/
def notI (a : Int) : Int := -a - 1
/-- `a & (1 << k)`, as the truth of it -/
def bit (a : Int) (k : Nat) : Bool := andI a (2 ^ k) ≠ 0
/-- `str` of an int -/
def dec (n : Int) : T := cs (toString n)
def hexN (n : Nat) : T := (Nat.toDigits 16 n).map Char.toNat
/-- `'%04x' % n` -/
def hex4 (n : Nat) : T := List.replicate (4 - (hexN n).length) 48 ++ hexN n
def str (t : T) : String := String.ofList (t.map Char.ofNat)

/-! ### `struct` -/

/-- The codes `B`, `H`, `L` and `Q` of a format that starts with `<` -/
inductive F | b | h | l | q
  deriving DecidableEq
def F.size : F → Nat | .b => 1 | .h => 2 | .l => 4 | .q => 8
def structErr (m : String) : PyExc := .named "error" m
/-- What `struct.pack` says of a number that does not fit -/
def F.err : F → Int → PyExc
  | .b, _ => structErr "'B' format requires 0 <= number <= 255"
  | .h, _ => structErr "'H' format requires 0 <= number <= 65535"
  | .l, _ => structErr "'L' format requires 0 <= number <= 4294967295"
  | .q, _ => structErr "'Q' format requires 0 <= number <= 18446744073709551615"
def F.fits (f : F) (n : Int) : Prop := 0 ≤ n ∧ n < 256 ^ f.size
instance (f : F) (n : Int) : Decidable (f.fits n) := inferInstanceAs (Decidable (_ ∧ _))
/-- `struct.pack` with these codes and values, taken from the left -/
def pack : List (F × Int) → Py B
  | [] => .ok []
  | (f, n) :: r => if f.fits n then do let t ← pack r; return le f.size n.toNat ++ t else .error (f.err n)
/-- `struct.unpack` of bytes that have the length of the format -/
def unpack : List F → B → List Nat
  | [], _ => []
  | f :: r, d => unle (d.take f.size) :: unpack r (d.drop f.size)

theorem pack_ok : ∀ l : List (F × Int), (∀ p ∈ l, p.1.fits p.2) → pack l = .ok (l.flatMap fun p => le p.1.size p.2.toNat)
  | [], _ => rfl
  | (f, n) :: r, h => by
    rw [pack, if_pos (h _ List.mem_cons_self), pack_ok r fun p hp => h p (List.mem_cons_of_mem _ hp)]; rfl
/-- The first number that does not fit is the error. -/
theorem pack_err : ∀ (l r : List (F × Int)) (f : F) (n : Int), (∀ p ∈ l, p.1.fits p.2) → ¬f.fits n → pack (l ++ (f, n) :: r) = .error (f.err n)
  | [], r, f, n, _, h => by rw [List.nil_append, pack, if_neg h]
  | (g, m) :: l, r, f, n, hl, h => by
    rw [List.cons_append, pack, if_pos (hl _ List.mem_cons_self), pack_err l r f n (fun p hp => hl p (List.mem_cons_of_mem _ hp)) h]; rfl
theorem unpack_pack : ∀ (l : List (F × Int)) (t : B), (∀ p ∈ l, p.1.fits p.2) → unpack (l.map (·.1)) ((l.flatMap fun p => le p.1.size p.2.toNat) ++ t) = l.map fun p => p.2.toNat
  | [], _, _ => rfl
  | (f, n) :: r, t, h => by
    have h1 := h _ List.mem_cons_self
    have hn : n.toNat < 256 ^ f.size := by
      have := h1.2; have h0 := h1.1; simp only at this h0
      have : ((n.toNat : Nat) : Int) < ((256 ^ f.size : Nat) : Int) := by rw [Int.toNat_of_nonneg h0, Int.natCast_pow]; exact this
      exact Int.ofNat_lt.1 this
    simp only [List.map_cons, List.flatMap_cons, unpack, List.append_assoc]
    rw [List.take_append_of_le_length (by rw [Wv.le_length]; exact Nat.le_refl _), List.take_of_length_le (by rw [Wv.le_length]; exact Nat.le_refl _), Wv.unle_le _ _ hn, List.drop_append_of_le_length (by rw [Wv.le_length]; exact Nat.le_refl _),
      List.drop_of_length_le (by rw [Wv.le_length]; exact Nat.le_refl _), List.nil_append, unpack_pack r t fun p hp => h p (List.mem_cons_of_mem _ hp)]

/-! ### Encodings -/

/-- `s.encode('cp437')`, none for a character that has no byte -/
def cp437Char (c : Nat) : Option Nat := if c < 128 then some c else (ImportSys.Zip.cp437High.findIdx? (· == c)).map (· + 128)
def encAscii (s : T) : Option B := if s.all (· < 128) then some s else none
def encCp437 (s : T) : Option B := s.mapM cp437Char
def decCp437 (b : B) : T := b.map ImportSys.Zip.cp437
def encUtf8 (s : T) : Py B := UnicodeObj.utf8Encode s .strict
def decUtf8 (b : B) : Py T := UnicodeObj.utf8Decode b .strict

theorem cp437_back {c b : Nat} (h : cp437Char c = some b) : ImportSys.Zip.cp437 b = c := by
  unfold cp437Char at h
  split at h
  · rename_i hc; cases h; rw [ImportSys.Zip.cp437, if_pos hc]
  · rcases hi : ImportSys.Zip.cp437High.findIdx? (· == c) with _ | i
    · rw [hi] at h; cases h
    · rw [hi] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
      rw [List.findIdx?_eq_some_iff_getElem] at hi
      obtain ⟨hl, hv, _⟩ := hi
      rw [ImportSys.Zip.cp437, if_neg (by omega), Nat.add_sub_cancel, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]
      simpa using hv
theorem decCp437_enc : ∀ {s : T} {b : B}, encCp437 s = some b → decCp437 b = s
  | [], b, h => by simp only [encCp437, List.mapM_nil, Option.pure_def, Option.some.injEq] at h; subst h; rfl
  | c :: s, b, h => by
    simp only [encCp437, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    have := decCp437_enc (s := s) (b := y) hy
    simp only [decCp437, List.map_cons, cp437_back hx] at this ⊢; rw [this]

/-! ### Names and the platform -/

/-- `os.sep` and `os.altsep`, each one character (`os.path.sep` and `os.path.altsep` are the same), and `sys.platform == 'win32'` -/
structure Os where
  sep : Nat := 47
  alt : Option Nat := none
  win : Bool := false
  deriving DecidableEq
def posix : Os := {}
def windows : Os := ⟨92, some 47, true⟩

/-! ### Files -/

/-- A file as the module uses one. Each method can give any value, raise anything and change everything. `seek` has the second argument only if one is given. -/
structure Fp (U : Type) where
  read : Int → M U B
  seek : Int → Option Int → M U Unit
  tell : M U Int
  /-- `except OSError` -/
  isOS : PyExc → Bool
  os_os : ∀ m, isOS (.named "OSError" m) = true
  bad_os : ∀ m, isOS (.named "BadZipFile" m) = false

def badZip (m : String) : PyExc := .named "BadZipFile" m
def ioErr : PyExc := .named "OSError" "Unknown I/O error"

/-- The bytes of a file and the place in it -/
structure Mem where
  data : B
  pos : Nat
  deriving DecidableEq
/-- A file in memory. With `disk` a place before the start is an OSError, as for a file of the system; else as in `io.BytesIO` it is a ValueError from the start and the start from elsewhere. -/
def mem (disk : Bool) : Fp Mem where
  read n s := let d := if n < 0 then s.data.drop s.pos else (s.data.drop s.pos).take n.toNat; (.ok d, { s with pos := s.pos + d.length })
  seek p w s :=
    let q := (match w with | some 1 => (s.pos : Int) | some 2 => s.data.length | _ => 0) + p
    if 0 ≤ q then (.ok (), { s with pos := q.toNat }) else if disk = true then (.error (.named "OSError" "[Errno 22] Invalid argument"), s)
    else if w = some 1 ∨ w = some 2 then (.ok (), { s with pos := 0 }) else (.error (.valueError ("negative seek value " ++ toString p)), s)
  tell s := (.ok s.pos, s)
  isOS e := e.className == "OSError"
  os_os _ := rfl
  bad_os _ := (by decide : ("BadZipFile" == "OSError") = false)

end PyLean.TextLibs.Zf
