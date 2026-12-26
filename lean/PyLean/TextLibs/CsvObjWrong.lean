import PyLean.TextLibs.CsvObjTape

/-!
The statements of `CsvObjSpec.lean` leave no choice: `x_unique` says that a function that satisfies one is the mirror, in every
world. So a wrong function is rejected by one run of it next to the mirror in the world of `CsvObjTape.lean`. Here are at
least three for each row, most of them ones that an earlier statement about the row let through.
-/

namespace PyLean.TextLibs.Csv.Obj

open PyLean PyLean.CoreLibs.Functools.Eff

namespace Tape

/-- What is seen of a run: the outcome and the log. -/
def seen (r : Py TV × TS) : String × String × List String :=
  match r with
  | (.ok v, s) => ("ok", rep v, s.log)
  | (.error e, s) => (e.className, e.message, s.log)

def seenOpt (r : Py (Option TV) × TS) : String × String × List String :=
  match r with
  | (.ok (some v), s) => ("ok", rep v, s.log)
  | (.ok none, s) => ("end", "", s.log)
  | (.error e, s) => (e.className, e.message, s.log)

/-- A state with this tape. -/
def on (tape : List (Py TV)) : TS := ⟨tape, []⟩
/-- The outcomes that are these objects. -/
def ns (l : List Nat) : List (Py TV) := l.map fun i => .ok (.n i)
def boom : Py TV := .error (.valueError "e1")
def ends : Py TV := .error stopExc
def yes : Py TV := .ok (.bool true)
def no : Py TV := .ok (.bool false)
def num (i : Int) : Py TV := .ok (.int i)

end Tape

open Tape

section
variable {σ O : Type}

/-! ### `Dialect.__init__` -/

/-- `_valid` is never stored. -/
def dialectInitW1 (W : CWorld σ O) (self : O) : EM σ O := do
  let m ← W.getattr self "_validate"
  let _ ← W.call m [] []
  return W.none
/-- It is stored for `Dialect` itself too. -/
def dialectInitW2 (W : CWorld σ O) (self : O) : EM σ O := do
  W.setattr self "_valid" (W.bool true)
  let m ← W.getattr self "_validate"
  let _ ← W.call m [] []
  return W.none
/-- It is stored only after `_validate` succeeds. -/
def dialectInitW3 (W : CWorld σ O) (self : O) : EM σ O := do
  let c ← W.getattr self "__class__"
  let t ← W.ne c (W.glob "Dialect")
  let b ← W.truth t
  let m ← W.getattr self "_validate"
  let _ ← W.call m [] []
  if b then W.setattr self "_valid" (W.bool true) else pure ()
  return W.none

theorem dialectInitW1_refuted : ¬DialectInitIs dialectInitW1 := fun h =>
  absurd (congrArg seen (dialectInit_unique h world (.n 0) (on (ns [1, 2, 3, 4, 5, 6])))) (by decide +kernel)
theorem dialectInitW2_refuted : ¬DialectInitIs dialectInitW2 := fun h =>
  absurd (congrArg seen (dialectInit_unique h world (.n 0) (on (.ok (.glob "Dialect") :: ns [1, 2, 3, 4, 5])))) (by decide +kernel)
theorem dialectInitW3_refuted : ¬DialectInitIs dialectInitW3 := fun h =>
  absurd (congrArg seen (dialectInit_unique h world (.n 0) (on (ns [1, 2, 3, 4, 5] ++ [boom])))) (by decide +kernel)

/-! ### `DictReader.__init__` -/

/-- The end of the constructor, after the names. -/
def readerRest (W : CWorld σ O) (self f names restkey restval dialect : O) (args : List O) (kwds : List (String × O)) : EM σ O := do
  W.setattr self "_fieldnames" names
  W.setattr self "restkey" restkey
  W.setattr self "restval" restval
  let r ← W.call (W.glob "reader") (f :: dialect :: args) kwds
  W.setattr self "reader" r
  W.setattr self "dialect" dialect
  W.setattr self "line_num" (W.int 0)
  return W.none

/-- `fieldnames` is dropped. -/
def readerInitW1 (W : CWorld σ O) (self f : O) (_ restkey restval dialect : Option O) (args : List O)
    (kwds : List (String × O)) : EM σ O :=
  readerRest W self f W.none (restkey.getD W.none) (restval.getD W.none) (dialect.getD (W.str "excel")) args kwds
/-- An iterator is kept as it is. -/
def readerInitW2 (W : CWorld σ O) (self f : O) (fieldnames restkey restval dialect : Option O) (args : List O)
    (kwds : List (String × O)) : EM σ O :=
  readerRest W self f (fieldnames.getD W.none) (restkey.getD W.none) (restval.getD W.none) (dialect.getD (W.str "excel")) args kwds
/-- `*args` does not reach `reader`. -/
def readerInitW3 (W : CWorld σ O) (self f : O) (fieldnames restkey restval dialect : Option O) (_ : List O)
    (kwds : List (String × O)) : EM σ O := readerInit W self f fieldnames restkey restval dialect [] kwds
/-- `restval` left out is `''`, as in `DictWriter`. -/
def readerInitW4 (W : CWorld σ O) (self f : O) (fieldnames restkey restval dialect : Option O) (args : List O)
    (kwds : List (String × O)) : EM σ O :=
  readerInit W self f fieldnames restkey (some (restval.getD (W.str ""))) dialect args kwds

theorem readerInitW1_refuted : ¬ReaderInitIs readerInitW1 := fun h =>
  absurd (congrArg seen (readerInit_unique h world (.n 0) (.n 1) (some (.n 2)) none none none [] [] (on (ns [3, 3, 3, 3, 3, 3, 3, 3]))))
    (by decide +kernel)
theorem readerInitW2_refuted : ¬ReaderInitIs readerInitW2 := fun h =>
  absurd (congrArg seen (readerInit_unique h world (.n 0) (.n 1) (some (.n 2)) none none none [] [] (on (ns [2, 3, 3, 3, 3, 3, 3, 3]))))
    (by decide +kernel)
theorem readerInitW3_refuted : ¬ReaderInitIs readerInitW3 := fun h =>
  absurd (congrArg seen (readerInit_unique h world (.n 0) (.n 1) none none none none [.n 4] [] (on (ns [3, 3, 3, 3, 3, 3, 3]))))
    (by decide +kernel)
theorem readerInitW4_refuted : ¬ReaderInitIs readerInitW4 := fun h =>
  absurd (congrArg seen (readerInit_unique h world (.n 0) (.n 1) none none none none [] [] (on (ns [3, 3, 3, 3, 3, 3, 3]))))
    (by decide +kernel)

/-! ### `DictReader.fieldnames` -/

/-- `StopIteration` is not caught. -/
def fieldnamesW1 (W : CWorld σ O) (self : O) : EM σ O := do
  let n ← W.getattr self "_fieldnames"
  if W.same n W.none then readHeader W self else pure ()
  finishFieldnames W self
/-- `line_num` is updated only when a row was read. -/
def fieldnamesW2 (W : CWorld σ O) (self : O) : EM σ O := do
  let n ← W.getattr self "_fieldnames"
  if W.same n W.none then do
    tryE (readHeader W self) W.isStop (pure ())
    finishFieldnames W self
  else pure n
/-- Every exception is swallowed. -/
def fieldnamesW3 (W : CWorld σ O) (self : O) : EM σ O := do
  let n ← W.getattr self "_fieldnames"
  if W.same n W.none then tryE (readHeader W self) (fun _ => true) (pure ()) else pure ()
  finishFieldnames W self

theorem fieldnamesW1_refuted : ¬FieldnamesIs fieldnamesW1 := fun h =>
  absurd (congrArg seen (readerFieldnames_unique h world (.n 0) (on (.ok .none :: ns [1] ++ ends :: ns [1, 2, 3, 4])))) (by decide +kernel)
theorem fieldnamesW2_refuted : ¬FieldnamesIs fieldnamesW2 := fun h =>
  absurd (congrArg seen (readerFieldnames_unique h world (.n 0) (on (ns [1, 2, 3, 4, 5])))) (by decide +kernel)
theorem fieldnamesW3_refuted : ¬FieldnamesIs fieldnamesW3 := fun h =>
  absurd (congrArg seen (readerFieldnames_unique h world (.n 0) (on (.ok .none :: ns [1] ++ boom :: ns [1, 2, 3, 4])))) (by decide +kernel)

/-! ### `DictReader.__next__` -/

/-- The field names are not read first. -/
def readerNextW1 (W : CWorld σ O) (fuel : Nat) (self : O) : EM σ O := readRow W fuel self
/-- Blank rows are not skipped. -/
def readerNextW2 (W : CWorld σ O) (fuel : Nat) (self : O) : EM σ O := do
  let l ← W.getattr self "line_num"
  let t ← W.eq l (W.int 0)
  let b ← W.truth t
  if b then do let _ ← W.getattr self "fieldnames"; pure () else pure ()
  let r ← W.getattr self "reader"
  let row ← W.next r
  let r ← W.getattr self "reader"
  let l ← W.getattr r "line_num"
  W.setattr self "line_num" l
  rowDict W fuel self row
/-- `line_num` is stored after the blank rows. -/
def readerNextW3 (W : CWorld σ O) (fuel : Nat) (self : O) : EM σ O := do
  let l ← W.getattr self "line_num"
  let t ← W.eq l (W.int 0)
  let b ← W.truth t
  if b then do let _ ← W.getattr self "fieldnames"; pure () else pure ()
  let r ← W.getattr self "reader"
  let row ← W.next r
  let row ← skipBlank W self fuel row
  let r ← W.getattr self "reader"
  let l ← W.getattr r "line_num"
  W.setattr self "line_num" l
  rowDict W fuel self row
/-- The dict is that of `zip`: nothing for the cells or the names left over. -/
def readerNextW4 (W : CWorld σ O) (fuel : Nat) (self : O) : EM σ O := do
  let l ← W.getattr self "line_num"
  let t ← W.eq l (W.int 0)
  let b ← W.truth t
  if b then do let _ ← W.getattr self "fieldnames"; pure () else pure ()
  let r ← W.getattr self "reader"
  let row ← W.next r
  let r ← W.getattr self "reader"
  let l ← W.getattr r "line_num"
  W.setattr self "line_num" l
  let row ← skipBlank W self fuel row
  let names ← W.getattr self "fieldnames"
  let z ← W.call (W.glob "zip") [names, row] []
  W.call (W.glob "dict") [z] []

/-- `line_num` is 3; one blank row; then a row with two names and a longer row. -/
def nextTape : List (Py TV) :=
  num 3 :: ns [1, 2, 1] ++ num 4 :: ns [9] ++ yes :: ns [1, 3] ++ no :: ns [4, 5, 6, 4] ++ num 2 :: num 3 :: ns [7, 8, 9]

theorem readerNextW1_refuted : ¬ReaderNextIs readerNextW1 := fun h =>
  absurd (congrArg seen (readerNext_unique h world 9 (.n 0) (on (num 0 :: nextTape)))) (by decide +kernel)
theorem readerNextW2_refuted : ¬ReaderNextIs readerNextW2 := fun h =>
  absurd (congrArg seen (readerNext_unique h world 9 (.n 0) (on nextTape))) (by decide +kernel)
theorem readerNextW3_refuted : ¬ReaderNextIs readerNextW3 := fun h =>
  absurd (congrArg seen (readerNext_unique h world 9 (.n 0) (on nextTape))) (by decide +kernel)
theorem readerNextW4_refuted : ¬ReaderNextIs readerNextW4 := fun h =>
  absurd (congrArg seen (readerNext_unique h world 9 (.n 0) (on nextTape))) (by decide +kernel)

/-! ### `DictWriter.__init__` -/

/-- The end of the constructor, from the test of `action` on. -/
def writerRest (W : CWorld σ O) (self f action dialect : O) (args : List O) (kwds : List (String × O)) : EM σ O := do
  let ok ← W.inTuple action [W.str "raise", W.str "ignore"]
  if ok then do
    W.setattr self "extrasaction" action
    let w ← W.call (W.glob "writer") (f :: dialect :: args) kwds
    W.setattr self "writer" w
    return W.none
  else do
    let msg ← W.percent actionMsg action
    raise (.valueError msg)
/-- `extrasaction` is not lowered. -/
def writerInitW1 (W : CWorld σ O) (self f fieldnames : O) (restval extrasaction dialect : Option O) (args : List O)
    (kwds : List (String × O)) : EM σ O := do
  let names ← listIfIterator W fieldnames
  W.setattr self "fieldnames" names
  W.setattr self "restval" (restval.getD (W.str ""))
  writerRest W self f (extrasaction.getD (W.str "raise")) (dialect.getD (W.str "excel")) args kwds
/-- Any action is accepted. -/
def writerInitW2 (W : CWorld σ O) (self f fieldnames : O) (restval extrasaction dialect : Option O) (args : List O)
    (kwds : List (String × O)) : EM σ O := do
  let names ← listIfIterator W fieldnames
  W.setattr self "fieldnames" names
  W.setattr self "restval" (restval.getD (W.str ""))
  let m ← W.getattr (extrasaction.getD (W.str "raise")) "lower"
  let action ← W.call m [] []
  W.setattr self "extrasaction" action
  let w ← W.call (W.glob "writer") (f :: dialect.getD (W.str "excel") :: args) kwds
  W.setattr self "writer" w
  return W.none
/-- `extrasaction` is tested before anything is stored. -/
def writerInitW3 (W : CWorld σ O) (self f fieldnames : O) (restval extrasaction dialect : Option O) (args : List O)
    (kwds : List (String × O)) : EM σ O := do
  let m ← W.getattr (extrasaction.getD (W.str "raise")) "lower"
  let action ← W.call m [] []
  let ok ← W.inTuple action [W.str "raise", W.str "ignore"]
  if ok then writerInit W self f fieldnames restval (some action) dialect args kwds
  else do
    let msg ← W.percent actionMsg action
    raise (.valueError msg)

theorem writerInitW1_refuted : ¬WriterInitIs writerInitW1 := fun h =>
  absurd (congrArg seen (writerInit_unique h world (.n 0) (.n 1) .none none (some (.n 5)) none [] [] (on (ns [3, 3, 3, 3, 3, 3, 3]))))
    (by decide +kernel)
theorem writerInitW2_refuted : ¬WriterInitIs writerInitW2 := fun h =>
  absurd (congrArg seen (writerInit_unique h world (.n 0) (.n 1) .none none (some (.n 5)) none [] [] (on (ns [3, 3, 3] ++ no :: no :: [boom]))))
    (by decide +kernel)
theorem writerInitW3_refuted : ¬WriterInitIs writerInitW3 := fun h =>
  absurd (congrArg seen (writerInit_unique h world (.n 0) (.n 1) .none none (some (.n 5)) none [] [] (on (ns [3, 3, 3, 3, 3, 3, 3]))))
    (by decide +kernel)

/-! ### `DictWriter.writeheader`, `writerow` and `writerows` -/

/-- The writer is called directly, not through `self.writerow`. -/
def writeheaderW1 (W : CWorld σ O) (self : O) : EM σ O := do
  let a ← W.getattr self "fieldnames"
  let w ← W.getattr self "writer"
  let m ← W.getattr w "writerow"
  W.call m [a] []
/-- `self.fieldnames` is read once. -/
def writeheaderW2 (W : CWorld σ O) (self : O) : EM σ O := do
  let a ← W.getattr self "fieldnames"
  let z ← W.call (W.glob "zip") [a, a] []
  let header ← W.call (W.glob "dict") [z] []
  let m ← W.getattr self "writerow"
  W.call m [header] []
/-- The result of `writerow` is dropped. -/
def writeheaderW3 (W : CWorld σ O) (self : O) : EM σ O := do
  let _ ← writeheader W self
  return W.none

theorem writeheaderW1_refuted : ¬WriteheaderIs writeheaderW1 := fun h =>
  absurd (congrArg seen (writeheader_unique h world (.n 0) (on (ns [1, 2, 3, 4, 5, 6])))) (by decide +kernel)
theorem writeheaderW2_refuted : ¬WriteheaderIs writeheaderW2 := fun h =>
  absurd (congrArg seen (writeheader_unique h world (.n 0) (on (ns [1, 2, 3, 4, 5, 6])))) (by decide +kernel)
theorem writeheaderW3_refuted : ¬WriteheaderIs writeheaderW3 := fun h =>
  absurd (congrArg seen (writeheader_unique h world (.n 0) (on (ns [1, 2, 3, 4, 5, 6])))) (by decide +kernel)

/-- The dict itself is written. -/
def writerowW1 (W : CWorld σ O) (self rowdict : O) : EM σ O := do
  let w ← W.getattr self "writer"
  let m ← W.getattr w "writerow"
  W.call m [rowdict] []
/-- An exception of `_dict_to_list` skips the row. -/
def writerowW2 (W : CWorld σ O) (self rowdict : O) : EM σ O := do
  let w ← W.getattr self "writer"
  let m ← W.getattr w "writerow"
  let f ← W.getattr self "_dict_to_list"
  let row ← tryE (do let r ← W.call f [rowdict] []; pure (some r)) (fun _ => true) (pure none)
  match row with
  | some row => W.call m [row] []
  | none => pure W.none
/-- The result of the writer is dropped. -/
def writerowW3 (W : CWorld σ O) (self rowdict : O) : EM σ O := do
  let _ ← writerow W self rowdict
  return W.none

theorem writerowW1_refuted : ¬WriterowIs writerowW1 := fun h =>
  absurd (congrArg seen (writerow_unique h world (.n 0) (.n 7) (on (ns [1, 2, 3, 4, 5])))) (by decide +kernel)
theorem writerowW2_refuted : ¬WriterowIs writerowW2 := fun h =>
  absurd (congrArg seen (writerow_unique h world (.n 0) (.n 7) (on (ns [1, 2, 3] ++ [boom])))) (by decide +kernel)
theorem writerowW3_refuted : ¬WriterowIs writerowW3 := fun h =>
  absurd (congrArg seen (writerow_unique h world (.n 0) (.n 7) (on (ns [1, 2, 3, 4, 5])))) (by decide +kernel)

/-- Every row is made before the writer runs. -/
def writerowsW1 (W : CWorld σ O) (self rowdicts : O) : EM σ O := do
  let w ← W.getattr self "writer"
  let m ← W.getattr w "writerows"
  let f ← W.getattr self "_dict_to_list"
  let rows ← W.call (W.glob "map") [f, rowdicts] []
  let rows ← W.call (W.glob "list") [rows] []
  W.call m [rows] []
/-- The dicts go to the writer as they are. -/
def writerowsW2 (W : CWorld σ O) (self rowdicts : O) : EM σ O := do
  let w ← W.getattr self "writer"
  let m ← W.getattr w "writerows"
  W.call m [rowdicts] []
/-- Nothing is written. -/
def writerowsW3 (W : CWorld σ O) (_ _ : O) : EM σ O := pure W.none

theorem writerowsW1_refuted : ¬WriterowsIs writerowsW1 := fun h =>
  absurd (congrArg seen (writerows_unique h world (.n 0) (.n 7) (on (ns [1, 2, 3, 4, 5, 6])))) (by decide +kernel)
theorem writerowsW2_refuted : ¬WriterowsIs writerowsW2 := fun h =>
  absurd (congrArg seen (writerows_unique h world (.n 0) (.n 7) (on (ns [1, 2, 3, 4, 5, 6])))) (by decide +kernel)
theorem writerowsW3_refuted : ¬WriterowsIs writerowsW3 := fun h =>
  absurd (congrArg seen (writerows_unique h world (.n 0) (.n 7) (on (ns [1, 2, 3, 4, 5, 6])))) (by decide +kernel)

/-! ### `DictWriter._dict_to_list` -/

/-- The keys are never tested. -/
def dictToListW1 (W : CWorld σ O) (_ : Nat) (self rowdict : O) : EM σ O := rowGen W self rowdict
/-- They are tested for `'ignore'` too. -/
def dictToListW2 (W : CWorld σ O) (fuel : Nat) (self rowdict : O) : EM σ O := do
  let _ ← W.getattr self "extrasaction"
  let m ← W.getattr rowdict "keys"
  let keys ← W.call m [] []
  let names ← W.getattr self "fieldnames"
  let wrong ← W.sub keys names
  let any ← W.truth wrong
  if any then do
    let it ← W.iter wrong
    let l ← reprAll W it fuel []
    raise (.valueError (extraMsg l))
  else rowGen W self rowdict
/-- The message does not list the fields. -/
def dictToListW3 (W : CWorld σ O) (_ : Nat) (self rowdict : O) : EM σ O := do
  let a ← W.getattr self "extrasaction"
  let t ← W.eq a (W.str "raise")
  let b ← W.truth t
  if b then do
    let m ← W.getattr rowdict "keys"
    let keys ← W.call m [] []
    let names ← W.getattr self "fieldnames"
    let wrong ← W.sub keys names
    let any ← W.truth wrong
    if any then raise (.valueError "dict contains fields not in fieldnames")
    else rowGen W self rowdict
  else rowGen W self rowdict

/-- `'raise'`, and two fields that are in no name. -/
def wrongTape : List (Py TV) := .ok (.str "raise") :: ns [1, 2, 3, 4] ++ yes :: ns [5, 6, 7, 8, 9] ++ [ends]

theorem dictToListW1_refuted : ¬DictToListIs dictToListW1 := fun h =>
  absurd (congrArg seen (dictToList_unique h world 9 (.n 0) (.n 7) (on wrongTape))) (by decide +kernel)
theorem dictToListW2_refuted : ¬DictToListIs dictToListW2 := fun h =>
  absurd (congrArg seen (dictToList_unique h world 9 (.n 0) (.n 7) (on (.ok (.str "ignore") :: ns [1, 2, 3, 4])))) (by decide +kernel)
theorem dictToListW3_refuted : ¬DictToListIs dictToListW3 := fun h =>
  absurd (congrArg seen (dictToList_unique h world 9 (.n 0) (.n 7) (on wrongTape))) (by decide +kernel)

/-- `rowdict[key]`, with no use of `restval`. -/
def genStepW1 (W : CWorld σ O) (_ rowdict it : O) : EM σ (Option O) := do
  let k ← tryE (do let k ← W.next it; pure (some k)) W.isStop (pure none)
  match k with
  | none => pure none
  | some key => do
    let g ← W.getattr rowdict "get"
    let v ← W.call g [key] []
    pure (some v)
/-- `StopIteration` of `get` ends the row. -/
def genStepW2 (W : CWorld σ O) (self rowdict it : O) : EM σ (Option O) := do
  let k ← tryE (do let k ← W.next it; pure (some k)) W.isStop (pure none)
  match k with
  | none => pure none
  | some key => tryE (do
      let g ← W.getattr rowdict "get"
      let v ← W.getattr self "restval"
      let x ← W.call g [key, v] []
      pure (some x)) W.isStop (pure none)
/-- `self.restval` is read before `rowdict.get`. -/
def genStepW3 (W : CWorld σ O) (self rowdict it : O) : EM σ (Option O) := do
  let k ← tryE (do let k ← W.next it; pure (some k)) W.isStop (pure none)
  match k with
  | none => pure none
  | some key => do
    let v ← W.getattr self "restval"
    let g ← W.getattr rowdict "get"
    let x ← W.call g [key, v] []
    pure (some x)

theorem genStepW1_refuted : ¬GenStepIs genStepW1 := fun h =>
  absurd (congrArg seenOpt (genStep_unique h world (.n 0) (.n 7) (.n 8) (on (ns [1, 2, 3, 4])))) (by decide +kernel)
theorem genStepW2_refuted : ¬GenStepIs genStepW2 := fun h =>
  absurd (congrArg seenOpt (genStep_unique h world (.n 0) (.n 7) (.n 8) (on (ns [1, 2, 3] ++ [ends])))) (by decide +kernel)
theorem genStepW3_refuted : ¬GenStepIs genStepW3 := fun h =>
  absurd (congrArg seenOpt (genStep_unique h world (.n 0) (.n 7) (.n 8) (on (ns [1, 2, 3, 4])))) (by decide +kernel)

/-! ### `Sniffer.sniff` -/

/-- It always raises. -/
def snifferW1 (_ : CWorld σ O) (_ _ : O) (_ : Option O) : EM σ O := raise (.named "Error" "Could not determine delimiter")
/-- `sniff` with this normalisation and this quote for a missing one, and `_guess_delimiter` only. -/
def snifferW2 (W : CWorld σ O) (self sample : O) (delimiters : Option O) : EM σ O := do
  let m ← W.getattr sample "replace"
  let s1 ← W.call m [W.str "\r\n", W.str "\n"] []
  let m ← W.getattr s1 "replace"
  let data ← W.call m [W.str "\r", W.str "\n"] []
  let f ← W.getattr self "_guess_delimiter"
  let r ← W.call f [data, delimiters.getD W.none] []
  let (delimiter, skip) ← W.unpack2 r
  sniffClass W (W.str "\"") (W.bool false) delimiter skip
/-- The sample is not normalised. -/
def snifferW3 (W : CWorld σ O) (self sample : O) (delimiters : Option O) : EM σ O := do
  let f ← W.getattr self "_guess_quote_and_delimiter"
  let r ← W.call f [sample, delimiters.getD W.none] []
  let (quotechar, doublequote, delimiter, skip) ← W.unpack4 r
  let b ← W.truth delimiter
  if b then sniffClass W quotechar doublequote delimiter skip
  else do
    let f ← W.getattr self "_guess_delimiter"
    let r ← W.call f [sample, delimiters.getD W.none] []
    let (delimiter, skip) ← W.unpack2 r
    sniffClass W quotechar doublequote delimiter skip
/-- `delimiters` is not given to the guessers. -/
def snifferW4 (W : CWorld σ O) (self sample : O) (_ : Option O) : EM σ O := sniffer W self sample none

def quoteTape : List (Py TV) := .ok (.n 1) :: .ok (.tup [.str "'", .bool false, .str ",", .bool true]) :: ns [2, 3, 4, 5, 6]

theorem snifferW1_refuted : ¬SnifferIs snifferW1 := fun h =>
  absurd (congrArg seen (sniffer_unique h world (.n 0) (.str "a") none (on quoteTape))) (by decide +kernel)
theorem snifferW2_refuted : ¬SnifferIs snifferW2 := fun h =>
  absurd (congrArg seen (sniffer_unique h world (.n 0) (.str "a") none (on quoteTape))) (by decide +kernel)
theorem snifferW3_refuted : ¬SnifferIs snifferW3 := fun h =>
  absurd (congrArg seen (sniffer_unique h world (.n 0) (.str "a\rb") none (on quoteTape))) (by decide +kernel)
theorem snifferW4_refuted : ¬SnifferIs snifferW4 := fun h =>
  absurd (congrArg seen (sniffer_unique h world (.n 0) (.str "a") (some (.n 7)) (on quoteTape))) (by decide +kernel)

end

end PyLean.TextLibs.Csv.Obj
