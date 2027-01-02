import PyLean.CoreLibs.Ucg.Model

/-!
The laws for the grapheme clusters. The rules are said of the characters before a place, the last one first, without the states of the C code.
-/

namespace PyLean.CoreLibs.Ucg
open PyLean.CoreLibs.Ucd (Tables Rec getrecord)

/-- A linker or an extend of Indic_Conjunct_Break -/
def joins (r : Rec) : Bool := r.incb == 1 || r.incb == 3
def extends' (r : Rec) : Bool := r.grapheme == 5 && r.pict == 0
def isPict (r : Option Rec) : Bool := match r with | some r => r.pict != 0 | none => false
/-- GB11: a pictographic character, any number of Extend, and a ZWJ come before. -/
def emojiBefore : List Rec → Bool
  | [] => false
  | z :: l => z.grapheme == 13 && z.pict == 0 && isPict (l.dropWhile extends').head?
/-- GB9c: a consonant and then linkers and extends, with one linker at least, come before. -/
def conjunctBefore (l : List Rec) : Bool := (l.takeWhile joins).any (·.incb == 1) && (l.dropWhile joins).head?.any (·.incb == 2)
/-- GB12 and GB13: how many regional indicators come before, one after the other -/
def indicators (l : List Rec) : Nat := (l.takeWhile (·.grapheme == 6)).length
def control (g : Nat) : Prop := g = 2 ∨ g = 3 ∨ g = 4
instance (g : Nat) : Decidable (control g) := by unfold control; infer_instance
/-- GB6, GB7 and GB8 -/
def hangul (p c : Nat) : Prop := p = 8 ∧ (c = 8 ∨ c = 9 ∨ c = 11 ∨ c = 12) ∨ (p = 11 ∨ p = 9) ∧ (c = 9 ∨ c = 10) ∨ (p = 12 ∨ p = 10) ∧ c = 10
instance (p c : Nat) : Decidable (hangul p c) := by unfold hangul; infer_instance
/-- There is no boundary between the characters p and c, where l are all from the start to p, the last one, p, first. -/
def Joined (l : List Rec) (p c : Rec) : Prop :=
  p.grapheme = 2 ∧ c.grapheme = 3 ∨
  ¬ control p.grapheme ∧ ¬ control c.grapheme ∧ (hangul p.grapheme c.grapheme ∨ c.grapheme = 5 ∨ c.grapheme = 13 ∨ c.grapheme = 7 ∨ p.grapheme = 1 ∨
    c.incb = 2 ∧ conjunctBefore l = true ∨ c.pict ≠ 0 ∧ emojiBefore l = true ∨ p.grapheme = 6 ∧ c.grapheme = 6 ∧ indicators l % 2 = 1)
instance (l : List Rec) (p c : Rec) : Decidable (Joined l p c) := by unfold Joined; infer_instance
variable (T : Tables)
/-- The records from the place a to the one before i, the last one first -/
def before (str : List Nat) (a i : Nat) : List Rec := (((str.drop a).take (i - a)).map (getrecord T)).reverse
/-- A boundary at i for a text that starts at a -/
def Boundary (str : List Nat) (a i : Nat) : Prop := ¬ Joined (before T str a i) (getrecord T (str.getD (i - 1) 0)) (getrecord T (str.getD i 0))
instance (str : List Nat) (a i : Nat) : Decidable (Boundary T str a i) := by unfold Boundary; infer_instance
/-- The boundaries between a and b, and b -/
def ends (str : List Nat) (a b : Nat) : List Nat := (List.range' (a + 1) (b - a - 1)).filter (fun i => decide (Boundary T str a i)) ++ [b]
/-- The pairs of places that follow each other -/
def pairs : Nat → List Nat → List (Nat × Nat)
  | _, [] => []
  | a, b :: l => (a, b) :: pairs b l
def low (len n : Int) : Int := if n < 0 then max 0 (n + len) else n

structure Fns where
  updatePict : Nat → Nat → Bool → Nat
  updateIncb : Nat → Nat → Nat
  updateRi : Bool → Nat → Bool
  graphemeBreak : Nat → Nat → Nat → Bool → Nat → Bool
  init : List Nat → Nat → Nat → Iter
  next : Tables → Iter → Option Nat × Iter
  iternext : Tables → Bool → Iter → Made Segment × Iter
  iter : Bool → List Nat → Int → Int → Made Iter
  str : Segment → List Nat
  repr : Segment → String
def fns : Fns := ⟨Ucg.updatePict, Ucg.updateIncb, Ucg.updateRi, Ucg.graphemeBreak, Ucg.init, nextBreak, Ucg.iternext, iterGraphemes, segmentStr, segmentRepr⟩
/-- The states after the characters l, the last one first -/
def Fns.pictAfter (F : Fns) : List Rec → Nat
  | [] => 0
  | c :: l => F.updatePict (F.pictAfter l) c.grapheme (c.pict != 0)
def Fns.incbAfter (F : Fns) : List Rec → Nat
  | [] => 0
  | c :: l => F.updateIncb (F.incbAfter l) c.incb
def Fns.riAfter (F : Fns) : List Rec → Bool
  | [] => false
  | c :: l => F.updateRi (F.riAfter l) c.grapheme
/-- The iterator has read the places from a to its pos. -/
def Read (F : Fns) (a : Nat) (it : Iter) : Prop :=
  let l := before T it.str a it.pos
  it.gcb = (match l with | c :: _ => c.grapheme | [] => 0) ∧ it.ep = F.pictAfter l ∧ it.incb = F.incbAfter l ∧ it.ri = F.riAfter l
/-- All results of the iterator until NULL, each with memory; n is a bound for their number -/
def Fns.all (F : Fns) (T : Tables) : Nat → Iter → List Segment
  | 0, _ => []
  | n + 1, it => match F.iternext T true it with
    | (.new s, it) => s :: Fns.all F T n it
    | _ => []

structure Law (F : Fns) : Prop where
  pict : ∀ s g, F.updatePict s g true = (if s = 2 then 3 else 1) ∧ F.updatePict s g false = (if s = 1 ∨ s = 3 then (if g = 5 then 1 else if g = 13 then 2 else 0) else 0)
  pictMatched : ∀ c l, F.pictAfter (c :: l) = 3 ↔ c.pict ≠ 0 ∧ emojiBefore l = true
  incb : ∀ s, F.updateIncb s 2 = (if s = 2 then 3 else 1) ∧ F.updateIncb s 1 = (if s = 0 then 0 else 2) ∧ F.updateIncb s 3 = (if s = 0 then 0 else if s = 2 then 2 else 1) ∧ ∀ i, i = 0 ∨ 3 < i → F.updateIncb s i = 0
  incbMatched : ∀ c l, F.incbAfter (c :: l) = 3 ↔ c.incb = 2 ∧ conjunctBefore l = true
  ri : ∀ b g, F.updateRi b g = (decide (g = 6) && !b)
  riOdd : ∀ l, F.riAfter l = decide (indicators l % 2 = 1)
  graphemeBreak : ∀ p c ep ri incb, F.graphemeBreak p c ep ri incb = false ↔ p = 2 ∧ c = 3 ∨
    ¬ control p ∧ ¬ control c ∧ (hangul p c ∨ c = 5 ∨ c = 13 ∨ c = 7 ∨ p = 1 ∨ incb = 3 ∨ ep = 3 ∨ p = 6 ∧ c = 6 ∧ ri = false)
  init : ∀ s a b, F.init s a b = { str := s, start := a, pos := a, stop := b, gcb := 0, ep := 0, incb := 0, ri := false }
  /-- The end: -1, and nothing changes. -/
  nextOver : ∀ T it, it.stop ≤ it.start → F.next T it = (none, it)
  /-- Else the next boundary after the start, or the end; the iterator starts there, and has read the character there. -/
  next : ∀ T a it, a ≤ it.start → it.start ≤ it.pos → it.pos ≤ it.start + 1 → it.start < it.stop → it.stop ≤ it.str.length → Read T F a it →
    ∃ q it', F.next T it = (some q, it') ∧ it.start < q ∧ q ≤ it.stop ∧ (∀ i, it.start < i → i < q → ¬ Boundary T it.str a i) ∧ (q < it.stop → Boundary T it.str a q) ∧
      it'.str = it.str ∧ it'.stop = it.stop ∧ it'.start = q ∧ it'.pos = (if q < it.stop then q + 1 else q) ∧ Read T F a it'
  iternext : ∀ T memory it, F.iternext T memory it = ((match (F.next T it).1 with | none => .over | some q => if memory then .new ⟨it.str, it.start, q⟩ else .noMemory), (F.next T it).2)
  noIter : ∀ s a b, F.iter false s a b = .noMemory
  iter : ∀ s a b, F.iter true s a b = .new (F.init s (low s.length a).toNat (min (s.length : Int) (low s.length b)).toNat)
  /-- The segments go from the start to the end, and end at each boundary. -/
  all : ∀ T s a b n, b ≤ s.length → b - a < n → F.all T n (F.init s a b) = if a < b then (pairs a (ends T s a b)).map fun p => ⟨s, p.1, p.2⟩ else []
  str : ∀ s a b l m r, s = l ++ m ++ r → a = l.length → b = a + m.length → F.str ⟨s, a, b⟩ = m
  repr : ∀ s, F.repr s = "<Segment " ++ toString s.start ++ ":" ++ toString s.stop ++ ">"

end PyLean.CoreLibs.Ucg
