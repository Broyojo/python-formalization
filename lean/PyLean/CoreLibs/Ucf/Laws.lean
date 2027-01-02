import PyLean.CoreLibs.Ucf.Model
import PyLean.CoreLibs.Ucd.Laws
import PyLean.CoreLibs.Ucn.Laws

/-! The laws for the normal forms, in the words of chapter 3 of the Unicode standard. -/

namespace PyLean.CoreLibs.Ucf
open PyLean.CoreLibs

/-! The decomposition -/
/-- The decomposition that the table has for a character: none for no characters, for a character that the older database does not have, and for a compatibility decomposition without k -/
def mapping (D : Db) (self : Self) (k : Bool) (c : Nat) : Option (List Nat) :=
  let i := if Ucd.older (changesOf self) c (fun _ => 255) 1 = 0 then 0 else Ucd.place D.T.decompIndex1 D.T.decompIndex2 c
  let n := D.T.decompData i / 256
  if n = 0 ∨ (D.T.decompData i % 256 ≠ 0 ∧ k = false) then none else some ((List.range n).map fun j => D.T.decompData (i + 1 + j))
def Hangul (c : Nat) : Prop := 0xAC00 ≤ c ∧ c ≤ 0xD7A3
/-- The correction of an older database, 0 for none -/
def corrected (self : Self) (c : Nat) : Nat := match self with | some o => o.norm c | none => 0
def syllable (l v t : Nat) : Nat := 0xAC00 + (l * 21 + v) * 28 + t
def jamo (l v t : Nat) : List Nat := if t = 0 then [0x1100 + l, 0x1161 + v] else [0x1100 + l, 0x1161 + v, 0x11A7 + t]
/-- The full decomposition of a text: each character is decomposed again and again. -/
inductive Full (D : Db) (self : Self) (k : Bool) : List Nat → List Nat → Prop
  | nil : Full D self k [] []
  | hangul {l v t : Nat} {rest s : List Nat} : l < 19 → v < 21 → t < 28 → Full D self k rest s → Full D self k (syllable l v t :: rest) (jamo l v t ++ s)
  | change {c : Nat} {rest s : List Nat} : ¬ Hangul c → corrected self c ≠ 0 → Full D self k (corrected self c :: rest) s → Full D self k (c :: rest) s
  | maps {c : Nat} {m rest s : List Nat} : ¬ Hangul c → corrected self c = 0 → mapping D self k c = some m → Full D self k (m ++ rest) s → Full D self k (c :: rest) s
  | stays {c : Nat} {rest s : List Nat} : ¬ Hangul c → corrected self c = 0 → mapping D self k c = none → Full D self k rest s → Full D self k (c :: rest) (c :: s)

/-! The canonical order -/
/-- Two neighbours that are to be exchanged -/
def Reorderable (D : Db) (a b : Nat) : Prop := 0 < D.ccc b ∧ D.ccc b < D.ccc a
/-- t comes from s by exchanges of neighbours. -/
inductive Swaps (D : Db) : List Nat → List Nat → Prop
  | refl (s : List Nat) : Swaps D s s
  | step {p q t : List Nat} {a b : Nat} : Reorderable D a b → Swaps D (p ++ b :: a :: q) t → Swaps D (p ++ a :: b :: q) t
def Canonical (D : Db) (s : List Nat) : Prop := ∀ p a b q, s = p ++ a :: b :: q → ¬ Reorderable D a b
/-- NFD, or NFKD with k -/
def FormD (D : Db) (self : Self) (k : Bool) (s t : List Nat) : Prop := ∃ l, Full D self k s l ∧ Swaps D l t ∧ Canonical D t

/-! The composition -/
/-- The character that the tables have for two, if there is one -/
def pair (D : Db) (a b : Nat) : Option Nat :=
  let f := Ucn.findIndex D.first a
  let l := Ucn.findIndex D.last b
  let index := f.toNat * D.totalLast + l.toNat
  let c := D.compData (D.compIndex (index / 4) * 4 + index % 4)
  if f = -1 ∨ l = -1 ∨ c = 0 then none else some c
/-- The character c takes what it can from the text after it: the result, and the text that is left. comb is the class of the last one that was not taken, 0 for none. One is blocked when its class is not above comb, and nothing is taken from behind a character of class 0 that stays. -/
def take (D : Db) : Nat → Nat → List Nat → Nat × List Nat
  | c, _, [] => (c, [])
  | c, comb, x :: l =>
    if comb ≠ 0 ∧ D.ccc x = 0 then (c, x :: l)
    else if comb ≠ 0 ∧ D.ccc x ≤ comb then let r := take D c comb l; (r.1, x :: r.2)
    else match pair D c x with
      | some z => take D z comb l
      | none => if D.ccc x = 0 then (c, x :: l) else let r := take D c (D.ccc x) l; (r.1, x :: r.2)
/-- At most n characters are made, from left to right. Hangul syllables are computed. -/
def composeN (D : Db) : Nat → List Nat → List Nat
  | 0, _ | _, [] => []
  | n + 1, c :: l =>
    let other := let r := take D c 0 l; r.1 :: composeN D n r.2
    match l with
    | v :: l' =>
      if 0x1100 ≤ c ∧ c < 0x1113 ∧ 0x1161 ≤ v ∧ v < 0x1176 then
        match l' with
        | t :: l'' => if 0x11A7 < t ∧ t < 0x11C3 then syllable (c - 0x1100) (v - 0x1161) (t - 0x11A7) :: composeN D n l'' else syllable (c - 0x1100) (v - 0x1161) 0 :: composeN D n l'
        | [] => [syllable (c - 0x1100) (v - 0x1161) 0]
      else other
    | [] => other
/-- The composition of a text makes at most as many characters as there are. -/
def compose (D : Db) (s : List Nat) : List Nat := composeN D s.length s

/-! What the tables of Unicode are like -/
/-- A character that begins a composition is a starter, a character of class 0. -/
structure Starts (D : Db) : Prop where
  first : ∀ c, Ucn.findIndex D.first c ≠ -1 → D.ccc c = 0
  jamo : ∀ l, l < 19 → D.ccc (0x1100 + l) = 0
/-- A conjoining jamo that a Hangul syllable can have: a leading consonant, a vowel or a trailing consonant -/
def Jamo (c : Nat) : Prop := (0x1100 ≤ c ∧ c ≤ 0x1112) ∨ (0x1161 ≤ c ∧ c ≤ 0x1175) ∨ (0x11A8 ≤ c ∧ c ≤ 0x11C2)
/-- The jamo have no decomposition. -/
def JamoStay (D : Db) (self : Self) (k : Bool) : Prop := ∀ c, Jamo c → Full D self k [c] [c]
/-- A composite has the decomposition of its two parts, when the second has none. -/
structure Undone (D : Db) (o : Self) (k : Bool) : Prop where
  starts : Starts D
  stay : JamoStay D o k
  pairs : ∀ a b c l, pair D a b = some c → Full D o k [a] l → Full D o k [b] [b] → Full D o k [c] (l ++ [b])

/-! Memory -/
def Ev.answer : Ev → Option Bool
  | .new _ b | .grow _ b | .str _ b | .resize _ b => some b
  | _ => none
def Ev.granted : Ev → Ev
  | .new n _ => .new n true | .grow n _ => .grow n true | .str s _ => .str s true | .resize n _ => .resize n true
  | e => e
/-- What is held: output, the buffer of the sort, a str -/
structure Held where
  out : Bool
  sort : Bool
  str : Bool
  deriving DecidableEq
/-- One step; none for a buffer that is made while there is one, or that is given back or changed when there is none -/
def Held.after (h : Held) : Ev → Option Held
  | .new _ b => if h.out then none else some { h with out := b }
  | .grow _ _ => if h.out then some h else none
  | .str _ b => if h.str then none else some { h with str := b }
  | .resize _ b => some { h with sort := h.sort || b }
  | .freeOut => if h.out then some { h with out := false } else none
  | .freeSort => some { h with sort := false }
  | .drop => if h.str then some { h with str := false } else none
def heldAfter (h : Held) (log : List Ev) : Option Held := log.foldlM Held.after h
def isOk {α β : Type} : Except α β → Bool
  | .ok _ => true
  | .error _ => false
/-- The outcome of a call: no write beyond the end of output; at the end only the result is held; each answer is the one that was given; all requests but the last were granted, and that one just when there is a result; the exception is the one of what was refused. -/
structure Tidy (W : Env) (r : Result) : Prop where
  inside : r.2.1 = false
  held : heldAfter ⟨false, false, false⟩ r.2.2 = some ⟨false, false, isOk r.1⟩
  honest : ∀ p e q b, r.2.2 = p ++ e :: q → e.answer = some b → b = W p e.granted
  asked : ∃ n, r.2.2.filterMap Ev.answer = List.replicate n true ++ [isOk r.1]
  which : ∀ e, r.1 = .error e → (e = .str ↔ ∃ s, Ev.str s false ∈ r.2.2)

structure Fns where
  counting : Db → List Nat → Nat → Nat → List Nat → List Nat
  nfd : Env → Db → Self → Bool → Nat → List Nat → Option Result
  nfc : Env → Db → Self → Bool → Nat → List Nat → Option Result
def fns : Fns := ⟨Ucf.counting, Ucf.nfd, Ucf.nfc⟩
/-- The call ends with the text r. -/
def Gives (f : Env → Db → Self → Bool → Nat → List Nat → Option Result) (W : Env) (D : Db) (self : Self) (k : Bool) (s r : List Nat) : Prop := ∃ n o log, f W D self k n s = some (.ok r, o, log)
/-- There is memory for all. -/
def plenty : Env := fun _ _ => true

structure Law (F : Fns) : Prop where
  counting : ∀ D a run b buf, run.length ≤ buf.length → F.counting D (a ++ run ++ b) a.length (a.length + run.length) buf = a ++ Ucn.ordered D.classes run ++ b
  nfdOk : ∀ W D self k s r, Gives F.nfd W D self k s r → FormD D self k s r
  nfdEnds : ∀ W D self k s t, FormD D self k s t → ∃ n r, F.nfd W D self k n s = some r
  nfdTidy : ∀ W D self k n s r, F.nfd W D self k n s = some r → Tidy W r
  nfcOk : ∀ W D self k s r, Starts D → Gives F.nfc W D self k s r → ∃ t, FormD D self k s t ∧ r = compose D t
  nfcEnds : ∀ W D self k s t, Starts D → FormD D self k s t → ∃ n r, F.nfc W D self k n s = some r
  nfcTidy : ∀ W D self k n s r, F.nfc W D self k n s = some r → Tidy W r
  /-- There is one text in canonical order, and one full decomposition. -/
  one : ∀ D self k s t u, FormD D self k s t → FormD D self k s u → t = u
  /-- The forms of the forms -/
  nfdTwice : ∀ D self k s t, JamoStay D self k → Gives F.nfd plenty D self k s t → Gives F.nfd plenty D self k t t
  nfcOfNfd : ∀ D self k s t r, JamoStay D self k → Gives F.nfd plenty D self k s t → (Gives F.nfc plenty D self k t r ↔ Gives F.nfc plenty D self k s r)
  nfdOfNfc : ∀ D self k s r, Undone D self k → Gives F.nfc plenty D self k s r → ∃ t, Gives F.nfd plenty D self k s t ∧ Gives F.nfd plenty D self k r t
  nfcTwice : ∀ D self k s r, Undone D self k → Gives F.nfc plenty D self k s r → Gives F.nfc plenty D self k r r

end PyLean.CoreLibs.Ucf
