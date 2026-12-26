import PyLean.TextLibs.CsvDiaTape

/-!
Wrong functions, each refuted by one run next to the mirror in the world of `CsvDiaTape.lean`: `dialectNew_unique`,
`callDialect_unique` and `register_unique` say that a function that satisfies the statement is the mirror.
-/

namespace PyLean.TextLibs.Csv.Dia

open PyLean PyLean.CoreLibs.Functools.Eff

namespace Tape

/-- What is seen of a run: the outcome, the settings of a new dialect, the log and the names in the registry. -/
def seen (r : Py DV × DS) : String × String × Option Dialect × List String × List String :=
  let names := r.2.reg.map fun p => rep p.1
  match r.1 with
  | .ok v => ("ok", rep v, (match v with
      | .d k => (r.2.made[k]?).map (·.1)
      | _ => Option.none), r.2.log, names)
  | .error e => (e.className, e.message, Option.none, r.2.log, names)

def s (t : String) : DV := .str (strToList t)
def gives (l : List DV) : List (List Op × Py DV) := l.map fun v => ([], .ok v)
def boom : List Op × Py DV := ([], .error (.valueError "e1"))
def lacks : List Op × Py DV := ([], .error (.named "AttributeError" "e3"))

end Tape

open Tape

section
variable {σ O : Type}

/-! ### `dialect_new` -/

/-- Every keyword is refused. -/
def newW1 (W : DWorld σ O) (ty : O) (pos : List O) (kw : List (String × O)) : EM σ O :=
  if kw.isEmpty then dialectNew W ty pos kw else raise (.typeError "no keywords")
/-- An exception of the lookup or of an attribute gives the default dialect. -/
def newW2 (W : DWorld σ O) (ty : O) (pos : List O) (kw : List (String × O)) : EM σ O :=
  tryE (dialectNew W ty pos kw) (fun e => e.className == "ValueError") (dialectNew W ty [] [])
/-- An instance of `_csv.Dialect` is given back even when an option is given. -/
def newW3 (W : DWorld σ O) (ty : O) (pos : List O) (kw : List (String × O)) : EM σ O :=
  match pos with
  | [d] => if W.isDialect d then pure d else dialectNew W ty pos kw
  | _ => dialectNew W ty pos kw
/-- `quotechar=None` alone keeps `QUOTE_MINIMAL`, and so is refused. -/
def newW4 (W : DWorld σ O) (ty : O) (pos : List O) (kw : List (String × O)) : EM σ O :=
  dialectNew { W with isNone := fun _ => false, text := fun o => if W.isNone o then some [NOT_SET] else W.text o } ty pos kw
/-- Every exception of an attribute counts as a missing attribute. -/
def newW5 (W : DWorld σ O) (ty : O) (pos : List O) (kw : List (String × O)) : EM σ O :=
  dialectNew { W with isAttr := fun _ => true } ty pos kw
/-- Only an exact `AttributeError` counts as one. -/
def newW6 (W : DWorld σ O) (ty : O) (pos : List O) (kw : List (String × O)) : EM σ O :=
  dialectNew { W with isAttr := fun e => e.className == "AttributeError" } ty pos kw

theorem newW1_refuted : ¬DialectNewIs newW1 := fun h =>
  absurd (congrArg seen (dialectNew_unique h world .base [] [("strict", .bool true)] (start []) (by decide))) (by decide +kernel)
theorem newW2_refuted : ¬DialectNewIs newW2 := fun h =>
  absurd (congrArg seen (dialectNew_unique h world .base [.n 0] [] (start [boom]) (by decide))) (by decide +kernel)
theorem newW3_refuted : ¬DialectNewIs newW3 := fun h =>
  absurd (congrArg seen (dialectNew_unique h world .base [.d 0] [("delimiter", s ";")] (start []) (by decide))) (by decide +kernel)
theorem newW4_refuted : ¬DialectNewIs newW4 := fun h =>
  absurd (congrArg seen (dialectNew_unique h world .base [] [("quotechar", .none)] (start []) (by decide))) (by decide +kernel)
theorem newW5_refuted : ¬DialectNewIs newW5 := fun h =>
  absurd (congrArg seen (dialectNew_unique h world .base [.n 0] [] (start [lacks, boom]) (by decide))) (by decide +kernel)
theorem newW6_refuted : ¬DialectNewIs newW6 := fun h =>
  absurd (congrArg seen (dialectNew_unique h world .base [.n 0] [] (start [([], .error (.named "SubAttr" "e3"))]) (by decide)))
    (by decide +kernel)

/-! ### `_call_dialect` -/

/-- An exception of `dialect_new` gives the default dialect. -/
def callW1 (W : DWorld σ O) (inst : Option O) (kw : List (String × O)) : EM σ O :=
  tryE (callDialect W inst kw) (fun _ => true) (callDialect W none [])
/-- The `__init__` of a reused instance does not run. -/
def callW2 (W : DWorld σ O) (inst : Option O) (kw : List (String × O)) : EM σ O := dialectNew W W.base inst.toList kw
/-- With an instance the keywords are dropped. -/
def callW3 (W : DWorld σ O) (inst : Option O) (kw : List (String × O)) : EM σ O :=
  match inst with
  | some o => typeCall W [o] []
  | none => typeCall W [] kw
/-- The `__init__` of the instance runs only when it is given by position. -/
def callW4 (W : DWorld σ O) (inst : Option O) (kw : List (String × O)) : EM σ O :=
  match inst with
  | some o => typeCall W [o] kw
  | none => dialectNew W W.base [] kw

theorem callW1_refuted : ¬CallDialectIs callW1 := fun h =>
  absurd (congrArg seen (callDialect_unique h world none [("strict", .n 0)] (start [boom]))) (by decide +kernel)
theorem callW2_refuted : ¬CallDialectIs callW2 := fun h =>
  absurd (congrArg seen (callDialect_unique h world (some (.ds 1)) [] (start [boom]))) (by decide +kernel)
theorem callW3_refuted : ¬CallDialectIs callW3 := fun h =>
  absurd (congrArg seen (callDialect_unique h world (some (s "excel")) [("strict", .bool true)] (start []))) (by decide +kernel)
theorem callW4_refuted : ¬CallDialectIs callW4 := fun h =>
  absurd (congrArg seen (callDialect_unique h world none [("dialect", .ds 1)] (start [boom]))) (by decide +kernel)

/-! ### `csv_register_dialect` -/

/-- An exception of `_call_dialect` is swallowed, nothing is registered. -/
def registerW1 (W : DWorld σ O) (args : List O) (kw : List (String × O)) : EM σ O :=
  match args with
  | [name, d] => match W.text name with
    | none => raise (.typeError "dialect name must be a string")
    | some _ => tryE (do let d ← callDialect W (some d) kw; W.store name d; pure W.none) (fun _ => true) (pure W.none)
  | _ => registerDialect W args kw
/-- The dialect is made before the name is looked at. -/
def registerW2 (W : DWorld σ O) (args : List O) (kw : List (String × O)) : EM σ O :=
  match args with
  | [name, d] => do
    let d ← callDialect W (some d) kw
    match W.text name with
    | none => raise (.typeError "dialect name must be a string")
    | some _ => do W.store name d; pure W.none
  | _ => registerDialect W args kw
/-- Nothing is registered. -/
def registerW3 (W : DWorld σ O) (args : List O) (kw : List (String × O)) : EM σ O :=
  registerDialect { W with store := fun _ _ => pure () } args kw
/-- A third argument is ignored. -/
def registerW4 (W : DWorld σ O) (args : List O) (kw : List (String × O)) : EM σ O := registerDialect W (args.take 2) kw

theorem registerW1_refuted : ¬RegisterIs registerW1 := fun h =>
  absurd (congrArg seen (register_unique h world [s "a", s "nope"] [] (start []))) (by decide +kernel)
theorem registerW2_refuted : ¬RegisterIs registerW2 := fun h =>
  absurd (congrArg seen (register_unique h world [.int 1, s "nope"] [] (start []))) (by decide +kernel)
theorem registerW3_refuted : ¬RegisterIs registerW3 := fun h =>
  absurd (congrArg seen (register_unique h world [s "a"] [] (start []))) (by decide +kernel)
theorem registerW4_refuted : ¬RegisterIs registerW4 := fun h =>
  absurd (congrArg seen (register_unique h world [s "a", s "excel", .none] [] (start []))) (by decide +kernel)

end

end PyLean.TextLibs.Csv.Dia
