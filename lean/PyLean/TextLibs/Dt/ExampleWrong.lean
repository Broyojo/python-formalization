import PyLean.TextLibs.Dt.Example
import PyLean.TextLibs.Dt.HelpWrong

/-! Wrong functions for the laws of Example and DocTest, and the statements of the entries -/

namespace PyLean.TextLibs.Pdb.Out.Dt

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

def exNs : List String := ["self.source", "self.want", "self.lineno", "self.indent", "self.options", "self.exc_msg"]
/-- The arguments of Example.__init__ that may be left out are None, 0, 0 and None then. -/
def ExampleInitLaw (p : T → Option T → Option (Option T) → Option V → Option V → Option V → M V) : Prop := ∀ a b xc xd xe xf c d e f, Arg xc none c → Arg xd (.int 0) d → Arg xe (.int 0) e → Arg xf .none f → ∀ w s, ExampleInitAt a b c d e f s (p a b xc xd xe xf w s)
theorem exampleInit_proven : ExampleInitLaw exampleInitA := fun _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 w _ => by rw [arg_iff.1 h1, arg_iff.1 h2, arg_iff.1 h3, arg_iff.1 h4]; exact (exampleInit_iff (w := w)).2 rfl
theorem exampleInit_wrong {p} (a b xc xd xe xf) (d : look exNs (p a b xc xd xe xf (tell []) ab) ≠ look exNs (exampleInitA a b xc xd xe xf (tell []) ab)) : ¬ExampleInitLaw p :=
  fun L => off exNs ((exampleInit_iff (w := tell [])).1 (L a b xc xd xe xf _ _ _ _ (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) (tell []) ab)) d
/-- An empty want gets a line end too. -/
theorem exampleInit_wrong1 : ¬ExampleInitLaw (fun a b c d e f => exampleInitA a (b.map ended) c d e f) := exampleInit_wrong [] (some []) none none none none (by decide +kernel)
/-- An empty exc_msg stays empty. -/
theorem exampleInit_wrong2 : ¬ExampleInitLaw (fun a b c d e f => if c = some (some []) then clAfter (exampleInitA a b c d e f) [("self.exc_msg", st "")] else exampleInitA a b c d e f) := exampleInit_wrong [] none (some (some [])) none none none (by decide +kernel)
/-- The line is 1 when it is left out. -/
theorem exampleInit_wrong3 : ¬ExampleInitLaw (fun a b c d e f => exampleInitA a b c (some (dflt d (.int 1))) e f) := exampleInit_wrong [] none none none none none (by decide +kernel)
/-- The options are None when they are left out. -/
theorem exampleInit_wrong4 : ¬ExampleInitLaw (fun a b c d e f => clAfter (exampleInitA a b c d e f) [("self.options", dflt f .none)]) := exampleInit_wrong [] none none none none none (by decide +kernel)
/-- A second line end is put behind the source. -/
theorem exampleInit_wrong5 : ¬ExampleInitLaw (fun a b c d e f => clAfter (exampleInitA a b c d e f) [("self.source", .str (a ++ [10]))]) := exampleInit_wrong [10] none none none none none (by decide +kernel)

/-! ### `__eq__` and `__hash__` -/
def EqLaw (fields : List String) (p : T → Bool → M V) : Prop := ∀ c b w s, EqAt fields c b w s (p c b w s)
def exF : List String := ["source", "want", "lineno", "indent", "options", "exc_msg"]
def dtF : List String := ["examples", "docstring", "globs", "name", "filename", "lineno"]
/-- Two objects with 1 in each field, but for the given ones -/
def two (l : List String) (more : List (String × V)) : S := have_ (more ++ (l.map fun n => ("self." ++ n, V.int 1)) ++ l.map fun n => ("other." ++ n, V.int 1))
theorem exampleEq_wrong {p} (b w s) (d : look [] (p (cs "Example") b w s) ≠ look [] (exampleEq (cs "Example") b w s)) : ¬EqLaw exF p := fun L => off [] (exampleEq_iff.1 (L _ b w s)) d
/-- Another class is not equal, instead of NotImplemented. -/
theorem exampleEq_wrong1 : ¬EqLaw exF (fun c b => if b = false then return .bool false else exampleEq c b) := exampleEq_wrong false (tell []) ab (by decide +kernel)
/-- The options are left out, as in the hash. -/
theorem exampleEq_wrong2 : ¬EqLaw exF (fun c b => if b = false then return notImpl else sameAll c ["source", "want", "lineno", "indent", "exc_msg"]) := exampleEq_wrong true (tell []) (two exF [("self.options", .int 2)]) (by decide +kernel)
/-- The answer is a bool, not the one of the last `==`. -/
theorem exampleEq_wrong3 : ¬EqLaw exF (fun c b => do let v ← exampleEq c b; if b = false then return v else return .bool v.truth) := exampleEq_wrong true (tell [o 7]) (two exF [("self.exc_msg", .obj 2)]) (by decide +kernel)
/-- All fields are compared, also behind one that differs. -/
theorem exampleEq_wrong4 : ¬EqLaw exF (fun c b => do let v ← exampleEq c b; let _ ← call "==" [.obj 1, .obj 1]; return v) := exampleEq_wrong true (tell []) (two exF [("self.source", .int 2)]) (by decide +kernel)
theorem docTestEq_wrong {p} (b w s) (d : look [] (p (cs "DocTest") b w s) ≠ look [] (docTestEq (cs "DocTest") b w s)) : ¬EqLaw dtF p := fun L => off [] (docTestEq_iff.1 (L _ b w s)) d
theorem docTestEq_wrong1 : ¬EqLaw dtF (fun c b => if b = false then return .bool false else docTestEq c b) := docTestEq_wrong false (tell []) ab (by decide +kernel)
/-- The globs are left out, as in the hash. -/
theorem docTestEq_wrong2 : ¬EqLaw dtF (fun c b => if b = false then return notImpl else sameAll c ["examples", "docstring", "name", "filename", "lineno"]) := docTestEq_wrong true (tell []) (two dtF [("self.globs", .int 2)]) (by decide +kernel)
/-- An exception of a comparison is not equal. -/
theorem docTestEq_wrong3 : ¬EqLaw dtF (fun c b => tryX (docTestEq c b) ["Exception"] fun _ => return .bool false) := docTestEq_wrong true (tell [.error RT]) (two dtF [("self.globs", .obj 2)]) (by decide +kernel)
def ExampleHashLaw (p : T → M V) : Prop := ∀ c w s, ExampleHashAt c w s (p c w s)
theorem exampleHash_wrong {p} (w s) (d : look [] (p (cs "Example") w s) ≠ look [] (exampleHash (cs "Example") w s)) : ¬ExampleHashLaw p := fun L => off [] (exampleHash_iff.1 (L _ w s)) d
/-- With the options, a dict, which would be a TypeError -/
theorem exampleHash_wrong1 : ¬ExampleHashLaw (fun c => do call "hash" [V.list (← fieldsOf c exF)]) := exampleHash_wrong (tell []) (two exF []) (by decide +kernel)
/-- exc_msg is left out. -/
theorem exampleHash_wrong2 : ¬ExampleHashLaw (fun c => do call "hash" [V.list (← fieldsOf c ["source", "want", "lineno", "indent"])]) := exampleHash_wrong (tell []) (two exF []) (by decide +kernel)
/-- want stands before the source. -/
theorem exampleHash_wrong3 : ¬ExampleHashLaw (fun c => do call "hash" [V.list (← fieldsOf c ["want", "source", "lineno", "indent", "exc_msg"])]) := exampleHash_wrong (tell []) (two exF [("self.want", .int 2)]) (by decide +kernel)
def DocTestHashLaw (p : T → M V) : Prop := ∀ c w s, DocTestHashAt c w s (p c w s)
theorem docTestHash_wrong {p} (w s) (d : look [] (p (cs "DocTest") w s) ≠ look [] (docTestHash (cs "DocTest") w s)) : ¬DocTestHashLaw p := fun L => off [] (docTestHash_iff.1 (L _ w s)) d
/-- With the examples, a list -/
theorem docTestHash_wrong1 : ¬DocTestHashLaw (fun c => do call "hash" [V.list (← fieldsOf c ["examples", "docstring", "name", "filename", "lineno"])]) := docTestHash_wrong (tell []) (two dtF []) (by decide +kernel)
/-- The line is left out. -/
theorem docTestHash_wrong2 : ¬DocTestHashLaw (fun c => do call "hash" [V.list (← fieldsOf c ["docstring", "name", "filename"])]) := docTestHash_wrong (tell []) (two dtF []) (by decide +kernel)
/-- A TypeError of the hash is 0. -/
theorem docTestHash_wrong3 : ¬DocTestHashLaw (fun c => tryX (docTestHash c) ["TypeError"] fun _ => return .int 0) := docTestHash_wrong (tell [.error (builtinX "TypeError" [])]) (two dtF []) (by decide +kernel)

/-! ### DocTest -/
def dtNs : List String := ["self.examples", "self.docstring", "self.globs", "self.name", "self.filename", "self.lineno"]
def DocTestInitLaw (p : V → V → V → V → V → V → M V) : Prop := ∀ a b c d e f w s, DocTestInitAt a b c d e f w s (p a b c d e f w s)
theorem docTestInit_wrong {p} (a w) (d : look dtNs (p a (.obj 1) (.int 3) (.int 4) (.int 5) (.int 6) w ab) ≠ look dtNs (docTestInit a (.obj 1) (.int 3) (.int 4) (.int 5) (.int 6) w ab)) : ¬DocTestInitLaw p := fun L => off dtNs (docTestInit_iff.1 (L _ _ _ _ _ _ w ab)) d
/-- The globs are not copied: the runs would change those of the caller. -/
theorem docTestInit_wrong1 : ¬DocTestInitLaw (fun a b c d e f => clAfter (docTestInit a b c d e f) [("self.globs", b)]) := docTestInit_wrong .nil (tell [o 2]) (by decide +kernel)
/-- A text is taken. -/
theorem docTestInit_wrong2 : ¬DocTestInitLaw (fun a b c d e f => if isStr a = true then docTestInit .nil b c d e f else docTestInit a b c d e f) := docTestInit_wrong (st "x") (tell [o 2]) (by decide +kernel)
/-- The line and the docstring are exchanged. -/
theorem docTestInit_wrong3 : ¬DocTestInitLaw (fun a b c d e f => docTestInit a b c d f e) := docTestInit_wrong .nil (tell [o 2]) (by decide +kernel)
def DocTestReprLaw (p : T → M V) : Prop := ∀ a w s, DocTestReprAt a w s (p a w s)
theorem docTestRepr_wrong {p} (n : Nat) (w) (d : look [] (p (cs "DocTest") w (two dtF [("self.examples", V.list (List.replicate n .none)), ("self.name", .obj 1)])) ≠ look [] (docTestRepr (cs "DocTest") w (two dtF [("self.examples", V.list (List.replicate n .none)), ("self.name", .obj 1)]))) : ¬DocTestReprLaw p :=
  fun L => off [] (docTestRepr_iff.1 (L _ w _)) d
def reprW (count : Nat → T) (cls : T) : M V := do
  let l ← listM (← fieldM "self" cls "examples")
  let a ← strM (← fieldM "self" cls "name"); let b ← strM (← fieldM "self" cls "filename"); let c ← strM (← fieldM "self" cls "lineno")
  return .str (cs "<" ++ cls ++ cs " " ++ a ++ cs " from " ++ b ++ cs ":" ++ c ++ cs " (" ++ count l.length ++ cs ")>")
def nm : World := tell [.ok (st "n")]
/-- One example is told as '1 examples'. -/
theorem docTestRepr_wrong1 : ¬DocTestReprLaw (reprW fun n => if n = 0 then cs "no examples" else Bd.num n ++ cs " examples") := docTestRepr_wrong 1 nm (by decide +kernel)
/-- None are told as '0 examples'. -/
theorem docTestRepr_wrong2 : ¬DocTestReprLaw (reprW fun n => if n = 1 then cs "1 example" else Bd.num n ++ cs " examples") := docTestRepr_wrong 0 nm (by decide +kernel)
/-- The class is always DocTest. -/
theorem docTestRepr_wrong3 : ¬DocTestReprLaw (fun _ => docTestRepr (cs "DocTest")) := fun L => off [] (docTestRepr_iff.1 (L (cs "Sub") (tell []) (two dtF [("self.examples", .nil)]))) (by decide +kernel)
/-- The name by its repr -/
theorem docTestRepr_wrong4 : ¬DocTestReprLaw (fun c => altered (renamed "str" fun x => { x with fn := cs "repr" }) (docTestRepr c)) := docTestRepr_wrong 1 nm (by decide +kernel)
def DocTestLtLaw (p : T → Bool → M V) : Prop := ∀ c b w s, DocTestLtAt c b w s (p c b w s)
def ids : World := tell [.ok (.int 1), .ok (.int 2)]
theorem docTestLt_wrong {p} (b w s) (d : look [] (p (cs "DocTest") b w s) ≠ look [] (docTestLt (cs "DocTest") b w s)) : ¬DocTestLtLaw p := fun L => off [] (docTestLt_iff.1 (L _ b w s)) d
def ltW (none : V) (order : List (V × V) → List (V × V)) (c : T) (b : Bool) : M V := do
  if b = false then return notImpl else
  let a ← fieldM "self" c "lineno"; let a := if a ≠ .none then a else none
  let b ← fieldM "other" c "lineno"; let b := if b ≠ .none then b else none
  let n1 ← fieldM "self" c "name"; let f1 ← fieldM "self" c "filename"; let i1 ← call "id" [me]
  let n2 ← fieldM "other" c "name"; let f2 ← fieldM "other" c "filename"; let i2 ← call "id" [other]
  tupleLt (order [(n1, n2), (f1, f2), (a, b), (i1, i2)])
/-- A line that is None is no -1, and is not compared with a number. -/
theorem docTestLt_wrong1 : ¬DocTestLtLaw (ltW .none id) := docTestLt_wrong true ids (two dtF [("self.lineno", .none)]) (by decide +kernel)
/-- None is 0. -/
theorem docTestLt_wrong2 : ¬DocTestLtLaw (ltW (.int 0) id) := docTestLt_wrong true (tell [.ok (.int 2), .ok (.int 1)]) (two dtF [("self.lineno", .none), ("other.lineno", .int 0)]) (by decide +kernel)
/-- The identity is dropped. -/
theorem docTestLt_wrong3 : ¬DocTestLtLaw (ltW (.int (-1)) (·.take 3)) := docTestLt_wrong true ids (two dtF []) (by decide +kernel)
/-- The file goes before the name. -/
theorem docTestLt_wrong4 : ¬DocTestLtLaw (ltW (.int (-1)) fun | a :: b :: l => b :: a :: l | l => l) := docTestLt_wrong true ids (two dtF [("self.name", .int 0), ("self.filename", .int 2)]) (by decide +kernel)
/-- Another object is a TypeError at once. -/
theorem docTestLt_wrong5 : ¬DocTestLtLaw (fun c b => if b = false then raise (typeX []) else docTestLt c b) := docTestLt_wrong false ids ab (by decide +kernel)

/-! ### The statements of the entries -/
def ExampleHere : Prop := ExampleInitLaw exampleInitA ∧ EqLaw ["source", "want", "lineno", "indent", "options", "exc_msg"] exampleEq ∧ ExampleHashLaw exampleHash
theorem exampleHere : ExampleHere := ⟨exampleInit_proven, fun _ _ _ _ => exampleEq_iff.2 rfl, fun _ _ _ => exampleHash_iff.2 rfl⟩
def DocTestHere : Prop := DocTestInitLaw docTestInit ∧ DocTestReprLaw docTestRepr ∧ EqLaw ["examples", "docstring", "globs", "name", "filename", "lineno"] docTestEq ∧ DocTestHashLaw docTestHash ∧ DocTestLtLaw docTestLt
theorem docTestHere : DocTestHere := ⟨fun _ _ _ _ _ _ _ _ => docTestInit_iff.2 rfl, fun _ _ _ => docTestRepr_iff.2 rfl, fun _ _ _ _ => docTestEq_iff.2 rfl, fun _ _ _ => docTestHash_iff.2 rfl, fun _ _ _ _ => docTestLt_iff.2 rfl⟩
end PyLean.TextLibs.Pdb.Out.Dt
