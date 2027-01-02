import PyLean.CoreLibs.Sug.Model

/-! What the functions of Python/suggestions.c do. -/

namespace PyLean.CoreLibs.Sug
open PyLean.TextLibs.Tb (T Dist)

/-- The small letter of an ASCII capital; any other byte is itself. -/
def low (c : Nat) : T := [if 65 ≤ c ∧ c ≤ 90 then c + 32 else c]
/-- Without what is common at the begin and then at the end, neither text is empty and one has more than 40 bytes. -/
def Far (a b : T) : Prop := ∃ p a' b' q, a = p ++ a' ++ q ∧ b = p ++ b' ++ q ∧ a' ≠ [] ∧ b' ≠ [] ∧ a'.head? ≠ b'.head? ∧ a'.getLast? ≠ b'.getLast? ∧ (40 < a'.length ∨ 40 < b'.length)
/-- The distance that the search sees: none is over every limit. -/
def Cost (a b : T) (d : Nat) : Prop := ¬Far a b ∧ Dist low a b d
/-- It is the cost if this is at most m, and else the cost or m + 1, which are both over m; it is always m + 1 when the texts are far. -/
def DistSays (a b : T) (m : Nat) (r : Int) : Prop :=
  ∃ v d : Nat, r = toS v ∧ Dist low a b d ∧ (Far a b → v = m + 1) ∧ (¬Far a b → (d ≤ m → v = d) ∧ (m < d → v = d ∨ v = m + 1))

variable {O S : Type}

/-- What holds for the real functions: the bytes of an object are always the same and decide whether two are equal; two names with one buffer are equal; a text is not as long as the memory. -/
structure Real (W : World O S) (bytes : O → T) : Prop where
  utf8 : ∀ o s b, (W.utf8 o s).1 = some b → b = bytes o
  equal : ∀ a b, W.equal a b = true ↔ bytes a = bytes b
  samePtr : ∀ a b, W.samePtr a b = true → bytes a = bytes b
  short : ∀ o, (bytes o).length < 1152921504606846976

/-- item is close enough: at most a third of the bytes of both and 1 more -/
def Near (bytes : O → T) (name item : O) (d : Nat) : Prop := bytes name ≠ bytes item ∧ Cost (bytes name) (bytes item) d ∧ d ≤ ((bytes name).length + (bytes item).length + 3) / 3
/-- The first of the closest names that are near -/
def Closest (bytes : O → T) (name : O) (dir : List O) : Option O → Prop
  | none => ∀ item ∈ dir, ∀ d, ¬Near bytes name item d
  | some o => ∃ before after d, dir = before ++ o :: after ∧ Near bytes name o d ∧ (∀ item ∈ before, ∀ e, Near bytes name item e → d < e) ∧ (∀ item ∈ after, ∀ e, Near bytes name item e → d ≤ e)
/-- The names other than `name` are encoded in a row, up to the first that fails. -/
def encode (W : World O S) (name : O) : List O → S → Bool × S
  | [], s => (true, s)
  | item :: dir, s => if W.equal name item then encode W name dir s else match W.utf8 item s with
    | (none, s) => (false, s)
    | (some _, s) => encode W name dir s

def CalcSays (W : World O S) (bytes : O → T) (dir : List O) (name : O) (s : S) (r : Option O × S) : Prop :=
  if 750 ≤ dir.length then r = (none, s)
  else match W.utf8 name s with
    | (none, s) => r = (none, s)
    | (some _, s) => match W.malloc 40 s with
      | (false, s) => r = (none, W.noMemory s)
      | (true, s) => match encode W name dir s with
        | (false, s) => r = (none, W.free s)
        | (true, s) => r.2 = W.free s ∧ Closest bytes name dir r.1
def CostSays (W : World O S) (bytes : O → T) (a b : O) (m : Int) (s : S) (r : Int × S) : Prop :=
  match W.utf8 a s with
  | (none, s) => r = (-1, s)
  | (some _, s) => match W.utf8 b s with
    | (none, s) => r = (-1, s)
    | (some _, s) => match W.malloc 40 s with
      | (false, s) => r = (-1, W.noMemory s)
      | (true, s) => r.2 = W.free s ∧ DistSays (bytes a) (bytes b) (toU (if m = -1 then 2 * ((max (bytes a).length (bytes b).length : Nat) : Int) else m)) r.1

structure Fns (O S : Type) where
  cost : Nat → Nat → Nat
  distance : Bool → T → T → Nat → Int
  calculate : World O S → List O → O → S → Option O × S
  editCost : World O S → O → O → Int → S → Int × S
def fns : Fns O S := ⟨substitution_cost, levenshtein_distance, calculateSuggestions, editCost⟩

structure Law (F : Fns O S) : Prop where
  cost : ∀ a b, (a = b → F.cost a b = 0) ∧ (a ≠ b → low a = low b → F.cost a b = 1) ∧ (low a ≠ low b → F.cost a b = 2)
  distance : ∀ same a b m, (same = true → a = b) → a.length < 1152921504606846976 → b.length < 1152921504606846976 → m < sizeMax → DistSays a b m (F.distance same a b m)
  same : ∀ a b m, F.distance true a b m = 0
  calculate : ∀ (W : World O S) bytes dir name s, Real W bytes → CalcSays W bytes dir name s (F.calculate W dir name s)
  editCost : ∀ (W : World O S) bytes a b m s, Real W bytes → -9223372036854775808 ≤ m → m ≤ 9223372036854775807 → CostSays W bytes a b m s (F.editCost W a b m s)

end PyLean.CoreLibs.Sug
