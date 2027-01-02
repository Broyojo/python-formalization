import PyLean.TextLibs.Tb.Lev

/-!
Python/suggestions.c: the distance between two names and the search for the closest one.

The bytes of a name are numbers below 256. `char` is signed: a byte from 128 on is below `'A'`, and its low five bits are those of the number. The loops
that cut the common ends off are `trimPre` and `trimPost` of lean/PyLean/TextLibs/Tb/Lev.lean, which has the same loops for Lib/traceback.py.
-/

namespace PyLean.CoreLibs.Sug
open PyLean.TextLibs.Tb (T trimPre trimPost)

def sizeMax : Nat := 18446744073709551615
/-- `size_t`, `Py_ssize_t` -/
def wrap (n : Nat) : Nat := n % 18446744073709551616
def toS (n : Nat) : Int := if n < 9223372036854775808 then n else (n : Int) - 18446744073709551616
def toU (n : Int) : Nat := (n % 18446744073709551616).toNat

/-- `substitution_cost(a, b)`, Python/suggestions.c:16-36 -/
def substitution_cost (a b : Nat) : Nat :=
  if a % 32 ≠ b % 32 then 2
  else if a = b then 0
  else
    let a := if 65 ≤ a ∧ a ≤ 90 then a + 32 else a
    let b := if 65 ≤ b ∧ b ≤ 90 then b + 32 else b
    if a = b then 1 else 2

/-- `for (size_t index = 0; index < a_size; index++)`, :92-118, over `a` with the items of the buffer; `distance`, `result`, `minimum` and the new buffer -/
def rowGo (code : Nat) : T → List Nat → Nat → Nat → Nat → Nat × Nat × List Nat
  | x :: a, old :: row, distance, result, minimum =>
    let substitute := distance + substitution_cost code x
    let insert_delete := min result old + 2
    let result := min insert_delete substitute
    let r := rowGo code a row old result (if result < minimum then result else minimum)
    (r.1, r.2.1, result :: r.2.2)
  | _, _, _, result, minimum => (result, minimum, [])
/-- `for (size_t b_index = 0; b_index < b_size; b_index++)`, :87-123 -/
def rows (a : T) (max_cost : Nat) : T → Nat → List Nat → Nat → Nat
  | [], _, _, result => result
  | code :: b, b_index, buffer, _ =>
    let r := rowGo code a buffer (b_index * 2) (b_index * 2) sizeMax
    if r.2.1 > max_cost then wrap (max_cost + 1) else rows a max_cost b (b_index + 1) r.2.2 r.1
/-- `levenshtein_distance(a, a_size, b, b_size, max_cost, buffer)`, :39-125; `same`: the two pointers are equal -/
def levenshtein_distance (same : Bool) (a b : T) (max_cost : Nat) : Int :=
  if same then 0
  else
    let p := trimPre a b
    let p := trimPost p.1 p.2
    let (a, b) := p
    if a = [] ∨ b = [] then toS (wrap (wrap (a.length + b.length) * 2))
    else if a.length > 40 ∨ b.length > 40 then toS (wrap (max_cost + 1))
    else
      let (a, b) := if b.length < a.length then (b, a) else (a, b)
      if (b.length - a.length) * 2 > max_cost then toS (wrap (max_cost + 1))
      else toS (rows a max_cost b 0 ((List.range a.length).map fun i => 2 * (i + 1)) 0)

/-- What the functions call. `S` has the exception that is set. -/
structure World (O S : Type) where
  /-- `PyUnicode_AsUTF8AndSize(o, &size)`; none is NULL -/
  utf8 : O → S → Option T × S
  /-- The pointers that it gives for the two are the same. -/
  samePtr : O → O → Bool
  /-- `_PyUnicode_Equal(a, b)` -/
  equal : O → O → Bool
  /-- `PyMem_New(size_t, n)` works -/
  malloc : Nat → S → Bool × S
  noMemory : S → S
  free : S → S

variable {O S : Type}

/-- The loop, :150-175; `best` is `suggestion` with `suggestion_distance`, which begins with PY_SSIZE_T_MAX. None is the return at :159. -/
def search (W : World O S) (name : O) (name_str : T) : List O → Option O → Int → S → Option (Option O) × S
  | [], suggestion, _, s => (some suggestion, s)
  | item :: dir, suggestion, suggestion_distance, s =>
    if W.equal name item then search W name name_str dir suggestion suggestion_distance s
    else match W.utf8 item s with
      | (none, s) => (none, W.free s)
      | (some item_str, s) =>
        let max_distance : Int := ((name_str.length + item_str.length + 3) * 2 / 6 : Nat)
        let max_distance := min max_distance (suggestion_distance - 1)
        let current_distance := levenshtein_distance (W.samePtr name item) name_str item_str (toU max_distance)
        if current_distance > max_distance then search W name name_str dir suggestion suggestion_distance s
        else if suggestion.isNone || decide (current_distance < suggestion_distance) then search W name name_str dir (some item) current_distance s
        else search W name name_str dir suggestion suggestion_distance s

/-- `_Py_CalculateSuggestions(dir, name)`, :127-178 -/
def calculateSuggestions (W : World O S) (dir : List O) (name : O) (s : S) : Option O × S :=
  if dir.length ≥ 750 then (none, s)
  else match W.utf8 name s with
    | (none, s) => (none, s)
    | (some name_str, s) => match W.malloc 40 s with
      | (false, s) => (none, W.noMemory s)
      | (true, s) => match search W name name_str dir none 9223372036854775807 s with
        | (none, s) => (none, s)
        | (some suggestion, s) => (suggestion, W.free s)

/-- `_Py_UTF8_Edit_Cost(a, b, max_cost)`, :180-205 -/
def editCost (W : World O S) (a b : O) (max_cost : Int) (s : S) : Int × S :=
  match W.utf8 a s with
  | (none, s) => (-1, s)
  | (some utf8_a, s) => match W.utf8 b s with
    | (none, s) => (-1, s)
    | (some utf8_b, s) =>
      let max_cost := if max_cost = -1 then 2 * ((max utf8_a.length utf8_b.length : Nat) : Int) else max_cost
      match W.malloc 40 s with
      | (false, s) => (-1, W.noMemory s)
      | (true, s) => (levenshtein_distance (W.samePtr a b) utf8_a utf8_b (toU max_cost), W.free s)

end PyLean.CoreLibs.Sug
