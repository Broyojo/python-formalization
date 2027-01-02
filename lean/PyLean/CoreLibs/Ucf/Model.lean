import PyLean.CoreLibs.Ucd.Model
import PyLean.CoreLibs.Ucn.Model
import PyLean.CoreLibs.Sgh.Loop

/-!
The normal forms of Modules/unicodedata.c: nfd_nfkd(), nfc_nfkc() and the counting sort of a long run.

The tables are arguments. A str is the list of its characters. A request for memory can be refused; what is asked for and given back is written down in order.
-/

namespace PyLean.CoreLibs.Ucf
open PyLean.CoreLibs PyLean.CoreLibs.Loop

/-- The tables; those of the composition are nfc_first, nfc_last, TOTAL_LAST, comp_index and comp_data. -/
structure Db where
  T : Ucd.Tables
  first : List Ucn.Reindex
  last : List Ucn.Reindex
  totalLast : Nat
  compIndex : Nat → Nat
  compData : Nat → Nat
/-- getrecord and normalization of a PreviousDBVersion -/
structure Older where
  changes : Nat → Ucd.Old
  norm : Nat → Nat
/-- UCD_Check(self): none for the module and for NULL -/
abbrev Self := Option Older
def changesOf (self : Self) : Ucd.Self := self.map (·.changes)
def Db.classes (D : Db) : Ucn.Table := ⟨fun c => (Ucd.getrecord D.T c).combining, fun _ => 0⟩
/-- _getrecord_ex(c)->combining, an unsigned char -/
def Db.ccc (D : Db) (c : Nat) : Nat := Ucn.byte (D.classes.combining c)

/-- What is asked for, with the answer, and what is given back: the buffer output, a str, the buffer of the sort -/
inductive Ev
  | new (n : Nat) (ok : Bool) | grow (n : Nat) (ok : Bool) | str (s : List Nat) (ok : Bool) | resize (n : Nat) (ok : Bool)
  | freeOut | freeSort | drop
  deriving DecidableEq
/-- The answer to a request, from all that was before it and the request itself -/
abbrev Env := List Ev → Ev → Bool
def ask (W : Env) (log : List Ev) (e : Bool → Ev) : Bool × List Ev := let a := W log (e true); (a, log ++ [e a])
/-- PyErr_NoMemory(), or the exception of PyUnicode_FromKindAndData() -/
inductive Fail
  | memory | str
  deriving DecidableEq

/-- input from i on, the stack with its top first, output with osize and space, and whether something was written at osize or beyond -/
structure St where
  rest : List Nat
  stack : List Nat
  data : List Nat
  size : Nat
  space : Int
  over : Bool
  log : List Ev
  deriving DecidableEq
def St.write (s : St) (c : Nat) : St := { s with data := s.data ++ [c], space := s.space - 1, over := s.over || decide (s.size ≤ s.data.length) }
/-- unicodedata.c:711-714 -/
def pushAll (D : Db) (index : Nat) : Nat → List Nat → List Nat
  | 0, stack => stack
  | count + 1, stack => pushAll D index count (D.T.decompData (index + count) :: stack)
/-- unicodedata.c:676-714, for the code that was taken from the stack -/
def decCode (D : Db) (self : Self) (k : Bool) (s : St) (code : Nat) : St :=
  if 0xAC00 ≤ code ∧ code < 0xAC00 + 11172 then
    let SIndex := code - 0xAC00
    let L := 0x1100 + SIndex / 588
    let V := 0x1161 + (SIndex % 588) / 28
    let T := 0x11A7 + SIndex % 28
    let s := (s.write L).write V
    if T ≠ 0x11A7 then s.write T else s
  else
    let value := match self with | some o => o.norm code | none => 0
    if value ≠ 0 then { s with stack := value :: s.stack }
    else
      let (index, pre, count) := Ucd.decompRecord D.T (changesOf self) code
      if count = 0 ∨ (pre ≠ 0 ∧ k = false) then s.write code
      else { s with stack := pushAll D index count s.stack }
/-- unicodedata.c:655-716: the loops over the input and over the stack; true at the end, false when there is no memory -/
def decTurn (W : Env) (D : Db) (self : Self) (k : Bool) (s : St) : St ⊕ Bool × St :=
  match s.stack with
  | [] => match s.rest with
    | [] => .inr (true, s)
    | c :: rest => .inl { s with rest := rest, stack := [c] }
  | code :: stack =>
    let s := { s with stack := stack }
    if s.space < (3 : Int) then
      let (ok, log) := ask W s.log (.grow (s.size + 10))
      if ok then .inl (decCode D self k { s with size := s.size + 10, space := s.space + 10, log := log } code)
      else .inr (false, { s with size := s.size + 10, space := s.space + 10, log := log ++ [.freeOut] })
    else .inl (decCode D self k s code)

/-- unicodedata.c:590-614. counts is the array of 256 numbers; sortbuf has what was in it. -/
def counting (D : Db) (data : List Nat) (start stop : Nat) (sortbuf : List Nat) : List Nat :=
  let run := (data.drop start).take (stop - start)
  let add (f : Nat → Nat) (c : Nat) : Nat → Nat := fun d => if d = c then f d + 1 else f d
  let counts := run.foldl (fun f code => add f (D.ccc code)) fun _ => 0
  let starts : (Nat → Nat) × Nat := (List.range 256).foldl (fun p i => (fun d => if d = i then p.2 else p.1 d, p.2 + p.1 i)) (counts, 0)
  let (_, sortbuf) := run.foldl (fun (p : (Nat → Nat) × List Nat) code => (add p.1 (D.ccc code), p.2.set (p.1 (D.ccc code)) code)) (starts.1, sortbuf)
  (List.range (stop - start)).foldl (fun data i => data.set (start + i) (sortbuf.getD i 0)) data

/-- unicodedata.c:741-752: from i on, with prev: the end of the run, and needs_sort -/
def scan (D : Db) : List Nat → Nat → Nat → Bool → Nat × Bool
  | [], i, _, needs => (i, needs)
  | ch :: l, i, prev, needs =>
    let cur := D.ccc ch
    if cur = 0 then (i, needs) else scan D l (i + 1) cur (needs || decide (prev > cur))
/-- i, the characters of result, sortbuflen and the log -/
abbrev Sorting := Nat × List Nat × Nat × List Ev
/-- unicodedata.c:728-780; the memory of the sort has 0 in it here -/
def sortTurn (W : Env) (D : Db) (p : Sorting) : Sorting ⊕ Except Fail (List Nat) × List Ev :=
  let (i, data, buflen, log) := p
  if i < data.length then
    let prev := D.ccc (data.getD i 0)
    if prev = 0 then .inl (i + 1, data, buflen, log)
    else
      let (stop, needs) := scan D (data.drop (i + 1)) (i + 1) prev false
      if !needs then .inl (stop, data, buflen, log)
      else if stop - i < 20 then .inl (stop, Ucn.insertion D.classes data i stop, buflen, log)
      else if buflen < stop - i then
        let (ok, log) := ask W log (.resize (stop - i))
        if ok then .inl (stop, counting D data i stop (List.replicate (stop - i) 0), stop - i, log)
        else .inr (.error .memory, log ++ [.freeSort, .drop])
      else .inl (stop, counting D data i stop (List.replicate buflen 0), buflen, log)
  else .inr (.ok data, log ++ [.freeSort])

/-- The result, whether something was written beyond the end of output, and the log -/
abbrev Result := Except Fail (List Nat) × Bool × List Ev
/-- unicodedata.c:618-782 -/
def nfd (W : Env) (D : Db) (self : Self) (k : Bool) (fuel : Nat) (input : List Nat) : Option Result :=
  let isize := input.length
  let space := if isize > 10 then (if isize ≤ 2 ^ 63 - 1 - 10 then isize + 10 else isize) else isize * 2
  let (ok, log) := ask W [] (.new space)
  if !ok then some (.error .memory, false, log)
  else
    match turns (decTurn W D self k) fuel ⟨input, [], [], space, (space : Int), false, log⟩ with
    | none => none
    | some (false, s) => some (.error .memory, s.over, s.log)
    | some (true, s) =>
      let (ok, log) := ask W s.log (.str s.data)
      let log := log ++ [.freeOut]
      if !ok then some (.error .str, s.over, log)
      else (turns (sortTurn W D) fuel (0, s.data, 0, log)).map fun (r, log) => (r, s.over, log)

/-- unicodedata.c:906-909 -/
def composite (D : Db) (f l : Nat) : Nat :=
  let index := f * D.totalLast + l
  D.compData ((D.compIndex (index >>> 2) <<< 2) + (index &&& 3))
/-- unicodedata.c:882-922: the characters from i1 on, with f, comb, output[o] and skipped -/
def absorb (D : Db) : List Nat → Nat → Nat → Nat → Nat → List Nat → Nat × List Nat
  | [], _, _, _, code, skipped => (code, skipped)
  | code1 :: rest, i1, f, comb, code, skipped =>
    let comb1 := D.ccc code1
    if comb ≠ 0 ∧ comb1 = 0 then (code, skipped)
    else if comb ≠ 0 ∧ comb ≥ comb1 then absorb D rest (i1 + 1) f comb code skipped
    else
      let l := Ucn.findIndex D.last code1
      let new := if l = -1 then 0 else composite D f l.toNat
      if new = 0 then (if comb1 = 0 then (code, skipped) else absorb D rest (i1 + 1) f comb1 code skipped)
      else
        let skipped := skipped ++ [i1]
        let f := Ucn.findIndex D.first new
        if f = -1 then (new, skipped) else absorb D rest (i1 + 1) f.toNat comb new skipped
/-- i, output, skipped, and whether something was written at the place len or beyond -/
abbrev Joining := Nat × List Nat × List Nat × Bool
/-- unicodedata.c:833-926 -/
def joinTurn (D : Db) (data : List Nat) (p : Joining) : Joining ⊕ List Nat × Bool :=
  let (i, output, skipped, over) := p
  if i < data.length then
    match skipped.findIdx? (· == i) with
    | some index => .inl (i + 1, output, (skipped.set index (skipped.getD (skipped.length - 1) 0)).dropLast, over)
    | none =>
      let over := over || decide (data.length ≤ output.length)
      let code := data.getD i 0
      let v := data.getD (i + 1) 0
      if 0x1100 ≤ code ∧ code < 0x1100 + 19 ∧ i + 1 < data.length ∧ 0x1161 ≤ v ∧ v < 0x1161 + 21 then
        let code := 0xAC00 + ((code - 0x1100) * 21 + (v - 0x1161)) * 28
        let t := data.getD (i + 2) 0
        if i + 2 < data.length ∧ 0x11A7 < t ∧ t < 0x11A7 + 28 then .inl (i + 3, output ++ [code + (t - 0x11A7)], skipped, over)
        else .inl (i + 2, output ++ [code], skipped, over)
      else
        let f := Ucn.findIndex D.first code
        if f = -1 then .inl (i + 1, output ++ [code], skipped, over)
        else
          let (code, skipped) := absorb D (data.drop (i + 1)) (i + 1) f.toNat 0 code skipped
          .inl (i + 1, output ++ [code], skipped, over)
  else .inr (output, over)
/-- unicodedata.c:801-937 -/
def nfc (W : Env) (D : Db) (self : Self) (k : Bool) (fuel : Nat) (input : List Nat) : Option Result :=
  match nfd W D self k fuel input with
  | none => none
  | some (.error e, over, log) => some (.error e, over, log)
  | some (.ok data, over, log) =>
    let (ok, log) := ask W log (.new data.length)
    if !ok then some (.error .memory, over, log ++ [.drop])
    else (turns (joinTurn D data) fuel (0, [], [], over)).map fun (output, over) =>
      if output.length = data.length then (.ok data, over, log ++ [.freeOut])
      else
        let (ok, log) := ask W (log ++ [.drop]) (.str output)
        (if ok then .ok output else .error .str, over, log ++ [.freeOut])

end PyLean.CoreLibs.Ucf
