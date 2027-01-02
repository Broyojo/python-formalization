import PyLean.Registry

/-!
The quick check of Modules/unicodedata.c with normalize() and is_normalized(), the order of the combining characters in a short run, and the search in the tables of the composition.

What a record has for a character, its combining class and its byte for the quick check, is an argument, and so are nfd_nfkd() and nfc_nfkc(). A str is the list of its characters.
-/

namespace PyLean.CoreLibs.Ucn

/-- Two fields of _PyUnicode_DatabaseRecord, both an unsigned char -/
structure Table where
  combining : Nat → Nat
  quick : Nat → Nat
def byte (n : Nat) : Nat := n % 256

/-- unicodedata.c:570-578: k + 1 is j - start -/
def shift (T : Table) (c start : Nat) : Nat → List Nat → Nat × List Nat
  | 0, data => (start, data)
  | k + 1, data =>
    let previous := data.getD (start + k) 0
    if byte (T.combining previous) ≤ c then (start + k + 1, data) else shift T c start k (data.set (start + k + 1) previous)
/-- unicodedata.c:565-582: one turn -/
def place (T : Table) (start : Nat) (data : List Nat) (i : Nat) : List Nat :=
  let code := data.getD i 0
  let (j, data) := shift T (byte (T.combining code)) start (i - start) data
  if j ≠ i then data.set j code else data
/-- unicodedata.c:562-583 -/
def insertion (T : Table) (data : List Nat) (start stop : Nat) : List Nat := (List.range' (start + 1) (stop - (start + 1))).foldl (place T start) data

/-- struct reindex; the one with start 0 is the last -/
structure Reindex where
  start : Nat
  count : Nat
  index : Nat
  deriving DecidableEq
/-- unicodedata.c:785-798 -/
def findIndex : List Reindex → Nat → Int
  | [], _ => -1
  | r :: l, code => if r.start = 0 then -1 else if code < r.start then -1 else if code ≤ r.start + r.count then (r.index + (code - r.start) : Nat) else findIndex l code

/-- YES 0, MAYBE 1, NO 2, unicodedata.c:942. The loop: prev, and result -/
def quickLoop (T : Table) (shift : Nat) (yesOnly : Bool) : List Nat → Nat → Nat → Nat
  | [], _, result => result
  | ch :: l, prev, result =>
    let combining := byte (T.combining ch)
    if combining ≠ 0 ∧ prev > combining then 2
    else
      let whole := byte (T.quick ch)
      if yesOnly then (if whole &&& (3 <<< shift) ≠ 0 then 1 else quickLoop T shift yesOnly l combining result)
      else
        let q := (whole >>> shift) &&& 3
        if q = 2 then 2 else quickLoop T shift yesOnly l combining (if q = 1 then 1 else result)
/-- unicodedata.c:956-1005; older: UCD_Check(self) -/
def quickcheck (T : Table) (older : Bool) (input : List Nat) (nfc k yesOnly : Bool) : Nat :=
  if older then 1
  else if input.all (· < 128) then 0
  else quickLoop T ((if nfc then 4 else 0) + (if k then 2 else 0)) yesOnly input 0 0
inductive Out
  | bool (b : Bool)
  /-- PyUnicode_FromObject(input) -/
  | input
  /-- What nfc_nfkc(), for true, or nfd_nfkd() made, for the k that is given -/
  | made (s : List Nat)
  | error (cls text : String)
  deriving DecidableEq
/-- The self of the two methods and of the functions below them: the module, ucd_3_2_0, or NULL, as a call from C without a module has it -/
inductive Self
  | module | ucd320 | null
  deriving DecidableEq
/-- UCD_Check(), unicodedata.c:88 -/
def Self.older (s : Self) : Bool := s = .ucd320
/-- nfc_nfkc() for true, and nfd_nfkd() for false, with self, k and the input -/
abbrev Forms := Bool → Self → Bool → List Nat → Except (String × String) (List Nat)
def formOf (form : String) : Option (Bool × Bool) :=
  if form = "NFC" then some (true, false) else if form = "NFKC" then some (true, true) else if form = "NFD" then some (false, false) else if form = "NFKD" then some (false, true) else none
/-- unicodedata.c:1022-1073 -/
def isNormalized (T : Table) (W : Forms) (self : Self) (form : String) (input : List Nat) : Out :=
  if input.length = 0 then .bool true
  else match formOf form with
    | none => .error "ValueError" "invalid normalization form"
    | some (nfc, k) =>
      let m := quickcheck T self.older input nfc k false
      if m = 1 then (match W nfc self k input with
        | .error e => .error e.1 e.2
        | .ok cmp => .bool (input == cmp))
      else .bool (m == 0)
/-- unicodedata.c:1090-1130 -/
def normalize (T : Table) (W : Forms) (self : Self) (form : String) (input : List Nat) : Out :=
  let turn (nfc k : Bool) : Out :=
    if quickcheck T self.older input nfc k true = 0 then .input
    else match W nfc self k input with
      | .error e => .error e.1 e.2
      | .ok s => .made s
  if input.length = 0 then .input
  else if form = "NFC" then turn true false
  else if form = "NFKC" then turn true true
  else if form = "NFD" then turn false false
  else if form = "NFKD" then turn false true
  else .error "ValueError" "invalid normalization form"

end PyLean.CoreLibs.Ucn
