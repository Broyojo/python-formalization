import PyLean.CoreLibs.Ucn.Model

/-! The laws. -/

namespace PyLean.CoreLibs.Ucn

/-- The characters in the order of their classes, and those of one class in the order in which they were -/
def ordered (T : Table) (l : List Nat) : List Nat := (List.range 256).flatMap fun c => l.filter fun x => byte (T.combining x) = c
/-- The answer of the quick check for one character: the two bits of its byte for the form -/
def answer (T : Table) (nfc k : Bool) (c : Nat) : Nat := T.quick c / (if nfc then 16 else 1) / (if k then 4 else 1) % 4
def class' (T : Table) (c : Nat) : Nat := T.combining c % 256
/-- The character at i has a class that is not 0 and is below the one before it. -/
def Falls (T : Table) (s : List Nat) (i : Nat) : Prop := ∃ a b, 0 < i ∧ s[i - 1]? = some a ∧ s[i]? = some b ∧ class' T b ≠ 0 ∧ class' T b < class' T a
def Ascii (s : List Nat) : Prop := ∀ c ∈ s, c < 128
/-- The ranges are in order, do not overlap, and do not begin at 0. -/
def InOrder (l : List Reindex) : Prop := (∀ r ∈ l, 0 < r.start) ∧ l.Pairwise fun a b => a.start + a.count < b.start
def Names (form : String) (nfc k : Bool) : Prop := form = (if nfc then (if k then "NFKC" else "NFC") else if k then "NFKD" else "NFD")

structure Fns where
  insertion : Table → List Nat → Nat → Nat → List Nat
  findIndex : List Reindex → Nat → Int
  quickcheck : Table → Bool → List Nat → Bool → Bool → Bool → Nat
  isNormalized : Table → Forms → Self → String → List Nat → Out
  normalize : Table → Forms → Self → String → List Nat → Out
def fns : Fns := ⟨Ucn.insertion, Ucn.findIndex, Ucn.quickcheck, Ucn.isNormalized, Ucn.normalize⟩

structure Law (F : Fns) : Prop where
  insertion : ∀ T a run b, F.insertion T (a ++ run ++ b) a.length (a.length + run.length) = a ++ ordered T run ++ b
  found : ∀ l code r, InOrder l → r ∈ l → r.start ≤ code → code ≤ r.start + r.count → F.findIndex (l ++ [⟨0, 0, 0⟩]) code = ((r.index + (code - r.start) : Nat) : Int)
  notFound : ∀ l code, InOrder l → (∀ r ∈ l, ¬ (r.start ≤ code ∧ code ≤ r.start + r.count)) → F.findIndex (l ++ [⟨0, 0, 0⟩]) code = -1
  quickOlder : ∀ T s nfc k y, F.quickcheck T true s nfc k y = 1
  quickAscii : ∀ T s nfc k y, Ascii s → F.quickcheck T false s nfc k y = 0
  quickAll : ∀ T s nfc k, ¬ Ascii s → (F.quickcheck T false s nfc k false = 2 ↔ (∃ i, Falls T s i) ∨ ∃ c ∈ s, answer T nfc k c = 2) ∧
    (F.quickcheck T false s nfc k false = 1 ↔ (¬ ∃ i, Falls T s i) ∧ (∀ c ∈ s, answer T nfc k c ≠ 2) ∧ ∃ c ∈ s, answer T nfc k c = 1) ∧ F.quickcheck T false s nfc k false ≤ 2
  /-- With yes_only the first thing that is not in order decides. -/
  quickYes : ∀ T s nfc k, ¬ Ascii s → (F.quickcheck T false s nfc k true = 0 ↔ (¬ ∃ i, Falls T s i) ∧ ∀ c ∈ s, answer T nfc k c = 0) ∧
    (F.quickcheck T false s nfc k true = 2 ↔ ∃ i, Falls T s i ∧ ∀ c ∈ s.take i, answer T nfc k c = 0) ∧ F.quickcheck T false s nfc k true ≤ 2
  emptyIs : ∀ T W o form, F.isNormalized T W o form [] = .bool true
  isNormalized : ∀ T W o form nfc k s, s ≠ [] → Names form nfc k → F.isNormalized T W o form s =
    if F.quickcheck T o.older s nfc k false = 0 then .bool true else if F.quickcheck T o.older s nfc k false = 2 then .bool false
    else match W nfc o k s with | .ok r => .bool (decide (r = s)) | .error e => .error e.1 e.2
  otherIs : ∀ T W o form s, s ≠ [] → form ∉ ["NFC", "NFKC", "NFD", "NFKD"] → F.isNormalized T W o form s = .error "ValueError" "invalid normalization form"
  emptyNormalize : ∀ T W o form, F.normalize T W o form [] = .input
  normalize : ∀ T W o form nfc k s, s ≠ [] → Names form nfc k → F.normalize T W o form s =
    if F.quickcheck T o.older s nfc k true = 0 then .input else match W nfc o k s with | .ok r => .made r | .error e => .error e.1 e.2
  otherNormalize : ∀ T W o form s, s ≠ [] → form ∉ ["NFC", "NFKC", "NFD", "NFKD"] → F.normalize T W o form s = .error "ValueError" "invalid normalization form"

end PyLean.CoreLibs.Ucn
