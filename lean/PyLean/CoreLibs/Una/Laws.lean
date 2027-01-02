import PyLean.CoreLibs.Una.Model

/-! The laws for the names: the packed table is a list of names in an order, and a character and its name find each other. -/

namespace PyLean.CoreLibs.Una
open PyLean.CoreLibs

/-! What is written in the packed table -/
/-- The number n is written from i on and ends before j: seven bits in each byte, the lowest first, and 128 more in each byte but the last. -/
inductive Num (B : Bytes) : Nat → Nat → Nat → Prop
  | last {i : Nat} : byte B i < 128 → Num B i (byte B i) (i + 1)
  | more {i n j : Nat} : 128 ≤ byte B i → Num B (i + 1) n j → Num B i (byte B i - 128 + 128 * n) j
/-- A number in at most five bytes -/
def Number (B : Bytes) (i n j : Nat) : Prop := Num B i n j ∧ j ≤ i + 5
/-- The label of an edge with the number num that ends before j: it begins at lo; its length is 1, or in the byte at j. -/
def Label (B : Bytes) (num j : Nat) (s : List Nat) (lo : Nat) : Prop :=
  (if num / 2 % 2 = 1 then s.length = 1 ∧ lo = j else byte B j = s.length ∧ lo = j + 1) ∧ (∀ i, i < s.length → byte B (lo + i) = s.getD i 0) ∧ s ≠ [] ∧ ∀ x ∈ s, up x = x
/-- The names that are written from a node on, or from an edge on to the last one of its node, in their order -/
inductive Spells (B : Bytes) : Mode → List (List Nat) → Prop
  | node {off num e : Nat} {rest : List (List Nat)} : Number B off num e → num / 2 = (if num % 2 = 1 then 1 else 0) + rest.length → Spells B (.edges true e e) rest →
      Spells B (.node off) ((if num % 2 = 1 then [[]] else []) ++ rest)
  | none {prev e j : Nat} : Number B e 0 j → Spells B (.edges true prev e) []
  | last {isFirst : Bool} {prev e num j lo : Nat} {s : List Nat} {sub : List (List Nat)} : Number B e num j → num % 2 = 1 → Label B num j s lo → Spells B (.node (prev + num / 4)) sub →
      Spells B (.edges isFirst prev e) (sub.map (s ++ ·))
  | more {isFirst : Bool} {prev e num j lo : Nat} {s : List Nat} {sub rest : List (List Nat)} : Number B e num j → num % 2 = 0 → ¬ (num = 0 ∧ isFirst = true) → Label B num j s lo → Spells B (.node (prev + num / 4)) sub →
      Spells B (.edges false (prev + num / 4) (lo + s.length)) rest → (∀ n ∈ rest, n.head? ≠ s.head?) →
      Spells B (.edges isFirst prev e) (sub.map (s ++ ·) ++ rest)

/-! Texts in memory -/
/-- The n bytes of a name in capital letters -/
def text (name : Nat → Nat) (n : Nat) : List Nat := (List.range n).map fun i => up (name i)
/-- A byte that is in no name: 0, or } in a string with \N{...} -/
def Ends (c : Nat) : Prop := c = 0 ∨ c = 125
def value (s : List Nat) : Nat := s.foldl (fun v c => v * 16 + (if c < 58 then c - 48 else c - 55)) 0
def Hex (c : Nat) : Prop := (48 ≤ c ∧ c ≤ 57) ∨ (65 ≤ c ∧ c ≤ 70)
def syl (column i : Nat) : List Nat := (syllables column).getD i []

/-! Which character has which name -/
/-- The names of the table, and that the tables belong together: each place has a code, which comes from the place back; the other codes have NOTFOUND. No name begins as the names that are computed, and no code of the table has such a name. -/
structure Together (T : Tables) (names : List (List Nat)) : Prop where
  spells : Spells T.B (.node 0) names
  small : names.length ≤ NOTFOUND
  code : ∀ p, p < names.length → T.code p < 0x110000 ∧ findPrefix (T.code p) ranges = -1 ∧ T.pos2 (T.pos1 (T.code p / 256) * 256 + T.code p % 256) = p
  pos : ∀ c, c < 0x110000 → findPrefix c ranges = -1 → T.pos2 (T.pos1 (c / 256) * 256 + c % 256) = NOTFOUND ∨ (T.pos2 (T.pos1 (c / 256) * 256 + c % 256) < names.length ∧ T.code (T.pos2 (T.pos1 (c / 256) * 256 + c % 256)) = c)
  plain : ∀ n ∈ names, ∀ p ∈ prefixes, ¬ p <+: n
/-- The character c has the name s. An alias or a named sequence has a code of its own here. -/
inductive Named (T : Tables) (names : List (List Nat)) : Nat → List Nat → Prop
  | hangul {l v t : Nat} : l < 19 → v < 21 → t < 28 → Named T names (0xAC00 + (l * 21 + v) * 28 + t) (prefixes.getD 0 [] ++ syl 0 l ++ syl 1 v ++ syl 2 t)
  | derived {c i : Nat} : 0 < i → findPrefix c ranges = i → Named T names c (prefixes.getD i [] ++ fmt04X c)
  | table {p : Nat} : p < names.length → Named T names (T.code p) (names.getD p [])
/-- What getname() does not tell: an alias or a named sequence if they are not asked for, and for an older database also what it does not have -/
def Hidden (self : Self) (withAll : Bool) (c : Nat) : Prop := ((isAlias c ∨ isSeq c) ∧ (withAll = false ∨ self.isSome)) ∨ ∃ old, self = some old ∧ old c = 0

structure Fns where
  findPrefix : Nat → Int
  varint : Bytes → Nat → Nat × Nat
  matchEdge : Bytes → (Nat → Nat) → Nat → Nat → Nat → Nat → Int
  decodeNode : Bytes → Nat → Nat × Bool
  isFinal : Bytes → Nat → Bool
  descendants : Bytes → Nat → Nat
  decodeEdge : Bytes → Bool → Nat → Nat → Option Edge
  lookupDawg : Bytes → Nat → (Nat → Nat) → Nat → Option Int
  inverseDawg : Bytes → Nat → Nat → Nat → Option (Bool × List Nat)
  findSyllable : (Nat → Nat) → Nat → Nat → Int → Nat × Int
  parseHex : (Nat → Nat) → Int → Option Nat
  getucname : Tables → Self → Nat → Nat → Nat → Bool → Option (Bool × List Nat)
  capiGetucname : Tables → Nat → Nat → Nat → Bool → Option (Bool × List Nat)
  getcode : Tables → Nat → (Nat → Nat) → Nat → Option (Option Nat)
  checkAlias : Tables → Nat → Bool → Bool × Nat
  capiGetcode : Tables → Nat → (Nat → Nat) → Nat → Bool → Option (Bool × Option Nat)
  name : Tables → Self → Nat → Int → Bool → Option Out
  lookup : Tables → Self → Nat → List Nat → Option Out
def fns : Fns := ⟨fun c => Una.findPrefix c ranges, Una.varint, Una.matchEdge, Una.decodeNode, Una.isFinal, Una.descendants, Una.decodeEdge, Una.lookupDawg, Una.inverseDawg, Una.findSyllable, Una.parseHex, Una.getucname, Una.capiGetucname, Una.getcode, Una.checkAlias, Una.capiGetcode, Una.name, Una.lookup⟩
/-- The call ends with r, and more turns change nothing. -/
def Ends' {α : Type} (f : Nat → Option α) (r : α) : Prop := ∃ n, ∀ m, f (n + m) = some r
/-- The code that is found for a name, and none when nobody has it -/
def Finds (T : Tables) (names : List (List Nat)) (s : List Nat) (r : Option Nat) : Prop := ∀ c, r = some c ↔ Named T names c s
/-- The answer of getname() for the code c and a buffer of this length -/
def Tells (T : Tables) (names : List (List Nat)) (self : Self) (c buflen : Nat) (withAll : Bool) (r : Bool × List Nat) : Prop :=
  r.2.length ≤ buflen ∧ (∀ s, Named T names c s → ¬ Hidden self withAll c → s.length + 1 < buflen → (0xAC00 ≤ c ∧ c ≤ 0xD7A3 → 27 ≤ buflen) → r = (true, s ++ [0])) ∧
  (r.1 = true → ∃ s, Named T names c s ∧ ¬ Hidden self withAll c ∧ r.2 = s ++ [0])

structure Law (F : Fns) : Prop where
  findPrefix : ∀ c i, F.findPrefix c = i ↔ (∃ r ∈ ranges, r.1 ≤ c ∧ c ≤ r.2.1 ∧ i = r.2.2) ∨ (i = -1 ∧ ∀ r ∈ ranges, c < r.1 ∨ r.2.1 < c)
  varint : ∀ B i n j, Number B i n j → F.varint B i = (j, n)
  /-- 1 for a label that is the next part of the name, -1 when only the first letter agrees -/
  matchEdge : ∀ B name namelen s label pos, pos < namelen → s ≠ [] → (∀ i, i < s.length → byte B (label + i) = s.getD i 0) →
    F.matchEdge B name namelen s.length label pos = (if s.length > 1 ∧ namelen - pos < s.length then 0 else if s <+: text (fun i => name (pos + i)) (namelen - pos) then 1 else if s.head? = some (up (name pos)) then -1 else 0)
  decodeNode : ∀ B i n j, Number B i n j → F.decodeNode B i = (j, decide (n % 2 = 1))
  isFinal : ∀ B i n j, Number B i n j → F.isFinal B i = decide (n % 2 = 1)
  descendants : ∀ B i n j, Number B i n j → F.descendants B i = n / 2
  noEdge : ∀ B prev i j, Number B i 0 j → F.decodeEdge B true prev i = none
  decodeEdge : ∀ B isFirst prev i n j s lo, Number B i n j → ¬ (n = 0 ∧ isFirst = true) → Label B n j s lo → F.decodeEdge B isFirst prev i = some ⟨decide (n % 2 = 1), s.length, lo, prev + n / 4⟩
  lookupDawg : ∀ B names name namelen, Spells B (.node 0) names → Ends' (fun n => F.lookupDawg B n name namelen) (match names.findIdx? (· == text name namelen) with | some p => (p : Int) | none => -1)
  inverseDawg : ∀ B names buflen pos, Spells B (.node 0) names → 1 ≤ buflen → ∃ r, Ends' (fun n => F.inverseDawg B n buflen pos) r ∧ r.2.length ≤ buflen ∧
    (match names[pos]? with | some s => if s.length + 1 < buflen then r = (true, s ++ [0]) else r.1 = false | none => r.1 = false)
  /-- The longest one that the text begins with; the first one of those that are as long -/
  findSyllable : ∀ str column pos, let n := (syllables column).length; let r := F.findSyllable str n column pos
    (∀ i, i < n → same str (syl column i) = true → (syl column i).length ≤ r.1) ∧
    ((∃ i : Nat, i < n ∧ r.2 = i ∧ same str (syl column i) = true ∧ r.1 = (syl column i).length ∧ ∀ j, j < i → same str (syl column j) = true → (syl column j).length < r.1) ∨ (r = (0, pos) ∧ ∀ i, i < n → same str (syl column i) = false))
  parseHex : ∀ name (n : Nat) v, F.parseHex name n = some v ↔ 4 ≤ n ∧ n ≤ 6 ∧ name 0 ≠ 48 ∧ (∀ c ∈ text name n, Hex c) ∧ v = value (text name n) ∧ v ≤ 0x10ffff
  parseNone : ∀ name (n : Int), n < 0 → F.parseHex name n = none
  getucname : ∀ T names self c buflen withAll, Together T names → 1 ≤ buflen → ∃ r, Ends' (fun n => F.getucname T self n c buflen withAll) r ∧ Tells T names self c buflen withAll r
  capiGetucname : ∀ T names c buflen withAll, Together T names → 1 ≤ buflen → ∃ r, Ends' (fun n => F.capiGetucname T n c buflen withAll) r ∧ Tells T names none c buflen withAll r
  getcode : ∀ T names name namelen, Together T names → Ends (name namelen) → ∃ r, Ends' (fun n => F.getcode T n name namelen) r ∧ Finds T names (text name namelen) r
  checkAlias : ∀ T c withSeq, F.checkAlias T c withSeq = (!(isSeq c && !withSeq), if isAlias c then T.alias (c - 0xf0000) else c)
  capiGetcode : ∀ T names name namelen withSeq, Together T names → Ends (name namelen) → ∃ r, Ends' (fun n => F.capiGetcode T n name namelen withSeq) r ∧
    (∀ c, Named T names c (text name namelen) → r = (!(isSeq c && !withSeq), some (if isAlias c then T.alias (c - 0xf0000) else c))) ∧ ((∀ c, ¬ Named T names c (text name namelen)) → r = (false, none))
  name : ∀ T names self (chr : Int) hasDefault, Together T names → (∀ n ∈ names, n.length < 255 ∧ 0 ∉ n) → ∃ r, Ends' (fun n => F.name T self n chr hasDefault) r ∧
    (∀ s, Named T names (chr % 2 ^ 32).toNat s → ¬ Hidden self false (chr % 2 ^ 32).toNat → r = .bytes s) ∧
    ((∀ s, Named T names (chr % 2 ^ 32).toNat s → Hidden self false (chr % 2 ^ 32).toNat) → r = if hasDefault then .default else .valueError "no such name")
  lookupLong : ∀ T self s n, 256 < s.length → F.lookup T self n s = some (.keyError "name too long" [])
  lookup : ∀ T names self s, Together T names → s.length ≤ 256 → ∃ r, Ends' (fun n => F.lookup T self n s) r ∧
    (∀ c, Named T names c (s.map up) → r = if isSeq c then (if self.isSome then .keyError "undefined character name '%s'" (s.takeWhile (· ≠ 0)) else .chars (T.seqs (c - 0xf0200)))
      else if isAlias c then (if self.isSome then .keyError "undefined character name '%s'" (s.takeWhile (· ≠ 0)) else .chars [T.alias (c - 0xf0000)]) else .chars [c]) ∧
    ((∀ c, ¬ Named T names c (s.map up)) → r = .keyError "undefined character name '%s'" (s.takeWhile (· ≠ 0)))
  /-- A character and its name find each other. -/
  back : ∀ T names c s, Together T names → (Named T names c s → (∀ x, Named T names c x → x = s) ∧ ∀ d, Named T names d s → d = c)

end PyLean.CoreLibs.Una
