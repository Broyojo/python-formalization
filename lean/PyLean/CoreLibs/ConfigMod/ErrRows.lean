import PyLean.CoreLibs.ConfigMod.Obj

/-! The exceptions of Lib/configparser.py: what each constructor makes. -/

namespace PyLean.CoreLibs.ConfigMod

open PyLean PyLean.CoreLibs.Cli
set_option linter.unusedSectionVars false

section
variable {ω U F I α β : Type}

theorem then_peek (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : St ω U → St ω U → Prop) : Then (peek s) R k ↔ k s s := then_ok _ _ _ _
theorem then_change (f : St ω U → St ω U) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : Unit → St ω U → Prop) : Then (change f s) R k ↔ k () (f s) := then_ok _ _ _ _
theorem then_cfg (m : M ω U (Err U)) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : α → St ω U → Prop) :
    Then (cfg m s) R k ↔ Then (m s) R fun e s => R = (.error (.cfg e), s) := by
  unfold cfg; rw [then_bind]; exact then_congr fun e s => then_raise _ _ _ _
theorem then_key (o : Obj U) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : α → St ω U → Prop) :
    Then ((keyError o : M ω U α) s) R k ↔ R = (.error (.key o), s) := then_raise _ _ _ _
theorem then_fuel (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : α → St ω U → Prop) :
    Then ((fuel : M ω U α) s) R k ↔ R = (.error (.py .modelFuel), s) := then_raise _ _ _ _
theorem ite_and {c : Prop} [Decidable c] {P Q : Prop} : (if c then P else Q) ↔ (c → P) ∧ (¬ c → Q) := by split <;> simp [*]
end

section
variable {ω U F I β : Type} [DecidableEq U] (W : World ω U F I)

/-- The exception is made: this class, message, `args` and attributes. -/
def Makes (R : Out (Exc U) (St ω U) (Err U)) (s : St ω U) (cls : Cls) (msg : PStr) (args : List (Obj U)) (attrs : List (String × Obj U)) : Prop :=
  R = (.ok { cls, message := .str msg, args, attrs, errors := [] }, s)
/-- `While reading from S [line NN]: ` in front of a text that begins with a small letter, without the line if there is none, or `X ` for a None. -/
def PlaceIs (what1 what2 : String) (source lineno : Obj U) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : PStr → St ω U → Prop) : Prop :=
  (source = .none → k (cs what1) s) ∧ (source ≠ .none → Then (reprM W source s) R fun r s =>
    (lineno = .none → k (cs "While reading from " ++ r ++ cs what2) s) ∧
    (lineno ≠ .none → Then (fmt2 W lineno s) R fun l s => k (cs "While reading from " ++ r ++ cs " [line " ++ l ++ cs "]" ++ cs what2) s))
/-- Every text in it is asked for in the order given here, and an exception of one passes. -/
structure ErrorsAre (W : World ω U F I) (s : St ω U) (R : Out (Exc U) (St ω U) (Err U)) : Prop where
  noSection : ∀ sec, (Then (reprM W sec s) R fun r s => Makes R s .noSection (cs "No section: " ++ r) [sec] [("section", sec)]) ↔ R = noSectionError W sec s
  dupSection : ∀ sec source lineno, (Then (reprM W sec s) R fun r s => PlaceIs W "Section " ": section " source lineno s R fun p s =>
      Makes R s .dupSection (p ++ r ++ cs " already exists") [sec, source, lineno] [("section", sec), ("source", source), ("lineno", lineno)]) ↔
    R = dupSectionError W sec source lineno s
  dupOption : ∀ sec opt source lineno, (Then (reprM W opt s) R fun o s => Then (reprM W sec s) R fun r s => PlaceIs W "Option " ": option " source lineno s R fun p s =>
      Makes R s .dupOption (p ++ o ++ cs " in section " ++ r ++ cs " already exists") [sec, opt, source, lineno]
        [("section", sec), ("option", opt), ("source", source), ("lineno", lineno)]) ↔ R = dupOptionError W sec opt source lineno s
  noOption : ∀ opt sec, (Then (reprM W opt s) R fun o s => Then (reprM W sec s) R fun r s =>
      Makes R s .noOption (cs "No option " ++ o ++ cs " in section: " ++ r) [opt, sec] [("option", opt), ("section", sec)]) ↔ R = noOptionError W opt sec s
  missingOption : ∀ opt sec raw key, (Then (reprM W opt s) R fun o s => Then (reprM W sec s) R fun r s => Then (reprM W key s) R fun k s => Then (reprM W raw s) R fun v s =>
      Makes R s .missingOption (cs "Bad value substitution: option " ++ o ++ cs " in section " ++ r ++ cs " contains an interpolation key " ++ k ++
        cs " which is not a valid option name. Raw value: " ++ v) [opt, sec, raw, key] [("option", opt), ("section", sec), ("reference", key)]) ↔
    R = missingOptionError W opt sec raw key s
  depth : ∀ opt sec raw, (Then (reprM W opt s) R fun o s => Then (reprM W sec s) R fun r s => Then (reprM W raw s) R fun v s =>
      Makes R s .depth (cs "Recursion limit exceeded in value substitution: option " ++ o ++ cs " in section " ++ r ++
        cs " contains an interpolation key which cannot be substituted in " ++ cs "10" ++ cs " steps. Raw value: " ++ v) [opt, sec, raw] [("option", opt), ("section", sec)]) ↔
    R = depthError W opt sec raw s
  missingHeader : ∀ file lineno line, (Then (reprM W file s) R fun f s => Then (decM W 2 lineno s) R fun n s => Then (reprM W line s) R fun l s =>
      Makes R s .missingHeader (cs "File contains no section headers.\nfile: " ++ f ++ cs ", line: " ++ n ++ cs "\n" ++ l) [file, lineno, line]
        [("source", file), ("lineno", lineno), ("line", line)]) ↔ R = missingHeaderError W file lineno line s
  multiline : ∀ file lineno line, (Then (reprM W file s) R fun f s => Then (decM W 2 lineno s) R fun n s => Then (reprM W line s) R fun l s =>
      Makes R s .multiline (cs "Key without value continued with an indented line.\nfile: " ++ f ++ cs ", line: " ++ n ++ cs "\n" ++ l) [file, lineno, line]
        [("source", file), ("lineno", lineno), ("line", line)]) ↔ R = multilineError W file lineno line s

theorem errorsAre (s : St ω U) (R : Out (Exc U) (St ω U) (Err U)) : ErrorsAre W s R := by
  constructor
  · intro sec
    rw [← then_last]; unfold noSectionError Makes; simp only [then_bind, then_pure]; rfl
  · intro sec source lineno
    rw [← then_last]; unfold dupSectionError PlaceIs Makes whileReading
    simp only [then_bind]
    refine then_congr fun r s => ?_
    by_cases h : source = .none
    · simp [h, then_pure, Err.attr, Err.withArgs, errInit, put]
    · by_cases g : lineno = .none <;>
        simp [h, g, then_pure, then_bind, Err.attr, Err.withArgs, errInit, put]
  · intro sec opt source lineno
    rw [← then_last]; unfold dupOptionError PlaceIs Makes whileReading
    simp only [then_bind]
    refine then_congr fun o s => then_congr fun r s => ?_
    by_cases h : source = .none
    · simp [h, then_pure, Err.attr, Err.withArgs, errInit, put]
    · by_cases g : lineno = .none <;>
        simp [h, g, then_pure, then_bind, Err.attr, Err.withArgs, errInit, put]
  · intro opt sec
    rw [← then_last]; unfold noOptionError Makes; simp only [then_bind, then_pure]; rfl
  · intro opt sec raw key
    rw [← then_last]; unfold missingOptionError Makes; simp only [then_bind, then_pure]; rfl
  · intro opt sec raw
    rw [← then_last]; unfold depthError Makes; simp only [then_bind, then_pure]
    rw [show intText maxDepth = cs "10" by decide]; rfl
  · intro file lineno line
    rw [← then_last]; unfold missingHeaderError lineError Makes; simp only [then_bind, then_pure]; rfl
  · intro file lineno line
    rw [← then_last]; unfold multilineError lineError Makes; simp only [then_bind, then_pure]; rfl

/-! ### `ParsingError` -/

/-- `\n\t[line NN]: LINE`, the number first. -/
def LineTextIs (n l : Obj U) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : PStr → St ω U → Prop) : Prop :=
  Then (fmt2 W n s) R fun a s => Then (reprM W l s) R fun b s => k (cs "\n\t[line " ++ a ++ cs "]: " ++ b) s
theorem lineText_iff (n l : Obj U) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : PStr → St ω U → Prop) :
    LineTextIs W n l s R k ↔ Then (lineText W n l s) R k := by
  unfold LineTextIs lineText; simp only [then_bind, then_pure]
end
end PyLean.CoreLibs.ConfigMod
