import PyLean.TextLibs.Bd.RunLaw

/-! Lib/bdb.py: bpprint, the module's set_trace, Tdb and the demo functions -/

namespace PyLean.TextLibs.Bd.Demo

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Bd

/-- sys.stdout: deleted, None, or a file -/
inductive Std | lost | none | file (f : Nat)
  deriving DecidableEq, Repr
/-- The state of the debugger, and that of the files -/
abbrev S (σ : Type) := W × σ
abbrev Res (σ α : Type) := Except E α × S σ
/-- `str(object)`: a call that may change the state and may raise -/
abbrev Str (σ : Type) := S σ → Res σ T
/-- The outer world: what sys.stdout is now, and the write method of each file, which may do anything and may raise -/
structure IO (σ : Type) where
  std : S σ → Std
  wr : Nat → T → S σ → Res σ Unit
variable {σ : Type}
def pure' (t : T) : Str σ := fun s => (.ok t, s)
/-- `str` of an int -/
def intS (n : Int) : Str σ := fun s => (numE n, s)
/-- `PyFile_WriteObject(v, file, Py_PRINT_RAW)` (Objects/fileobject.c:107-134) -/
def put (io : IO σ) (f : Nat) (v : Str σ) (s : S σ) : Res σ Unit := match v s with | (.ok t, s) => io.wr f t s | (.error e, s) => (.error e, s)
/-- The loop of `print` over its arguments (Python/bltinmodule.c:2360-2389): a blank before each but the first, and a line end -/
def loop (io : IO σ) (f : Nat) : Bool → List (Str σ) → S σ → Res σ Unit
  | _, [], s => put io f (pure' [10]) s
  | first, v :: l, s =>
    match (if first = true then (.ok (), s) else put io f (pure' [32]) s) with
    | (.error e, s) => (.error e, s)
    | (.ok (), s) => match put io f v s with | (.error e, s) => (.error e, s) | (.ok (), s) => loop io f false l s
/-- `print(*l, file=file)` (Python/bltinmodule.c:2323-2337) -/
def print (io : IO σ) (l : List (Str σ)) (file : Option Nat) (s : S σ) : Res σ Unit := match file with
  | some f => loop io f true l s
  | none => match io.std s with | .lost => (.error (err "RuntimeError" (cs "lost sys.stdout")), s) | .none => (.ok (), s) | .file f => loop io f true l s
/-- `Breakpoint.bpprint` (:1044-1052) -/
def bpprint (io : IO σ) (b : BP) (out : Option Nat) (s : S σ) : Res σ Unit :=
  let go (out : Option Nat) : Res σ Unit := match bpformat b with | .error e => (.error e, s) | .ok t => print io [pure' t] out s
  match out with
  | some f => go (some f)
  | none => match io.std s with | .lost => (.error (err "AttributeError" (cs "module 'sys' has no attribute 'stdout'")), s) | .none => go none | .file f => go (some f)
/-- `if not name: name = '???'` -/
def nameOr (t : T) : T := if t = [] then cs "???" else t
/-- `Tdb.user_call` (:1177-1180), `user_return` (:1188-1189) -/
def userCall (io : IO σ) (f : Nat) (a : Str σ) (s : S σ) : Res σ Unit := print io [pure' (cs "+++ call"), pure' (nameOr (s.1.fr f).code.name), a] none s
def userReturn (io : IO σ) (v : Str σ) (s : S σ) : Res σ Unit := print io [pure' (cs "+++ return"), v] none s
/-- `Tdb.user_line` (:1181-1187) -/
def userLine (io : IO σ) (f : Nat) (s : S σ) : Res σ Unit :=
  let name := nameOr (s.1.fr f).code.name
  let (fn, w) := canonic (s.1.fr f).code.file s.1
  let line := getline fn (w.fr f).line w
  print io [pure' (cs "+++"), pure' fn, intS (w.fr f).line, pure' name, pure' (cs ":"), pure' (strip line)] none (w, s.2)
/-- `Tdb.user_exception` (:1190-1192); c is the frame of the program that is running, or none -/
def userException (io : IO σ) (c : Option Nat) (x : Str σ) (s : S σ) : Res σ Unit := match print io [pure' (cs "+++ exception"), x] none s with
  | (.error e, s) => (.error e, s)
  | (.ok (), s) => (.ok (), (setContinue c s.1, s.2))
/-- The binary operators of Python on numbers -/
inductive BinOp | add | sub | mul | truediv | floordiv | mod | pow
  deriving DecidableEq, Repr
/-- What the objects do that foo and bar are given: `str(a)`, and an operator with any two objects. They may raise and may change the state. `int n` is the object of an int. -/
structure Ops (σ V : Type) where
  str : V → Str σ
  int : Int → V
  bin : BinOp → V → V → S σ → Res σ V
variable {V : Type}
/-- `bar` (:1199-1201) -/
def bar (io : IO σ) (o : Ops σ V) (a : V) (s : S σ) : Res σ V := match print io [pure' (cs "bar("), o.str a, pure' (cs ")")] none s with
  | (.error e, s) => (.error e, s)
  | (.ok (), s) => o.bin .truediv a (o.int 2) s
/-- `foo` (:1194-1197) -/
def foo (io : IO σ) (o : Ops σ V) (n : V) (s : S σ) : Res σ Unit := match print io [pure' (cs "foo("), o.str n, pure' (cs ")")] none s with
  | (.error e, s) => (.error e, s)
  | (.ok (), s) => match o.bin .mul n (o.int 10) s with
    | (.error e, s) => (.error e, s)
    | (.ok a, s) => match bar io o a s with
      | (.error e, s) => (.error e, s)
      | (.ok x, s) => print io [pure' (cs "bar returned"), o.str x] none s
/-- The user methods of a class of debuggers, which trace_dispatch calls -/
structure User (σ : Type) where
  call : Nat → Str σ → S σ → Res σ Unit
  line : Nat → S σ → Res σ Unit
  ret : Str σ → S σ → Res σ Unit
  exc : Option Nat → Str σ → S σ → Res σ Unit
/-- Those of Tdb (:1176-1192), and those of Bdb (:456-478), which do nothing -/
def tdb (io : IO σ) : User σ := ⟨userCall io, userLine io, userReturn io, userException io⟩
def plain : User σ := ⟨fun _ _ s => (.ok (), s), fun _ s => (.ok (), s), fun _ s => (.ok (), s), fun _ _ s => (.ok (), s)⟩
/-- `test` (:1203-1205); `compile` gives for a text the program, or the error. The program runs under the trace function of the debugger that has been made, so that it is given the user methods of its class. Tdb has the `__init__` of Bdb. -/
def test {α : Type} (io : IO σ) (compile : T → User σ → Cmd α) (w : W) : R Unit := bnd (mkBdb none (cs "settrace") w) fun _ w => runCmd (compile (cs "import bdb; bdb.foo(10)") (tdb io)) none none w
/-- The module's `set_trace` (:964-966); s is its own frame. `Bdb().set_trace()` is called without a frame, so it takes its caller, which is s. -/
def modSetTrace (s : Nat) (w : W) : R Unit := bnd (mkBdb none (cs "settrace") w) fun _ w => (.ok (), setTrace (some s) none w)

/-! ### The laws -/
/-- What is written, one call of write after another. An object gives its text just before it is written. The first exception ends it, and what is written stays. -/
inductive Says (io : IO σ) (f : Nat) : List (T ⊕ Str σ) → S σ → Res σ Unit → Prop
  | done {s} : Says io f [] s (.ok (), s)
  | text {t l s s' r} : io.wr f t s = (.ok (), s') → Says io f l s' r → Says io f (.inl t :: l) s r
  | fails {t l s e s'} : io.wr f t s = (.error e, s') → Says io f (.inl t :: l) s (.error e, s')
  | obj {v t l s s' r} : v s = (.ok t, s') → Says io f (.inl t :: l) s' r → Says io f (.inr v :: l) s r
  | none {v l s e s'} : v s = (.error e, s') → Says io f (.inr v :: l) s (.error e, s')
theorem says_only {io : IO σ} {f l s r r'} (h : Says io f l s r) (h' : Says io f l s r') : r = r' := by
  induction h with
  | done => cases h'; rfl
  | text a _ ih => cases h' with
    | text b c => rw [a] at b; cases b; exact ih c
    | fails b => rw [a] at b; cases b
  | fails a => cases h' with
    | text b c => rw [a] at b; cases b
    | fails b => rw [a] at b; cases b; rfl
  | obj a _ ih => cases h' with
    | obj b c => rw [a] at b; cases b; exact ih c
    | none b => rw [a] at b; cases b
  | none a => cases h' with
    | obj b c => rw [a] at b; cases b
    | none b => rw [a] at b; cases b; rfl
/-- To sys.stdout as it is now: RuntimeError when it is deleted, nothing when it is None -/
def ToStd (io : IO σ) (l : List (T ⊕ Str σ)) (s : S σ) (r : Res σ Unit) : Prop :=
  (io.std s = .lost ∧ r = (.error ⟨"RuntimeError", [.s (cs "lost sys.stdout")]⟩, s)) ∨ (io.std s = .none ∧ r = (.ok (), s)) ∨ ∃ f, io.std s = .file f ∧ Says io f l s r
theorem std_only {io : IO σ} {l s r r'} (h : ToStd io l s r) (h' : ToStd io l s r') : r = r' := by
  rcases h with ⟨a, b⟩ | ⟨a, b⟩ | ⟨f, a, b⟩ <;> rcases h' with ⟨a', b'⟩ | ⟨a', b'⟩ | ⟨f', a', b'⟩ <;> rw [a] at a' <;> cases a'
  · rw [b, b']
  · rw [b, b']
  · exact says_only b b'
/-- A blank between two, and a line end -/
def spaced : List (Str σ) → List (T ⊕ Str σ)
  | [] => [.inl [10]]
  | [v] => [.inr v, .inl [10]]
  | v :: l => .inr v :: .inl [32] :: spaced l
theorem says_text (io : IO σ) (f : Nat) (t : T) (l : List (T ⊕ Str σ)) (s : S σ) (k : S σ → Res σ Unit) (h : ∀ s, Says io f l s (k s)) :
    Says io f (.inl t :: l) s (match io.wr f t s with | (.error e, s) => (.error e, s) | (.ok (), s) => k s) := by
  cases e : io.wr f t s with
  | mk r s' => cases r with
    | error x => exact .fails e
    | ok u => exact .text e (h s')
theorem says_obj (io : IO σ) (f : Nat) (v : Str σ) (l : List (T ⊕ Str σ)) (s : S σ) (k : S σ → Res σ Unit) (h : ∀ s, Says io f l s (k s)) :
    Says io f (.inr v :: l) s (match put io f v s with | (.error e, s) => (.error e, s) | (.ok (), s) => k s) := by
  unfold put
  cases e : v s with
  | mk r s' => cases r with
    | error x => exact .none e
    | ok t => exact .obj e (says_text io f t l s' k h)
theorem says_end (io : IO σ) (f : Nat) (s : S σ) : Says io f [.inl [10]] s (io.wr f [10] s) := by
  have := says_text io f [10] [] s (fun s => (.ok (), s)) fun _ => .done
  cases e : io.wr f [10] s with | mk r s' => cases r <;> (rw [e] at this; exact this)
theorem loop_ok (io : IO σ) (f : Nat) : ∀ (l : List (Str σ)) (s : S σ), Says io f (match l with | [] => [.inl [10]] | _ => .inl [32] :: spaced l) s (loop io f false l s) ∧ (∀ v l', l = v :: l' → Says io f (spaced l) s (loop io f true l s))
  | [], s => ⟨says_end io f s, fun _ _ h => nomatch h⟩
  | v :: l, s => by
    have one : ∀ s, Says io f (spaced (v :: l)) s (match put io f v s with | (.error e, s) => (.error e, s) | (.ok (), s) => loop io f false l s) := fun s => by
      cases l with
      | nil => exact says_obj io f v _ s _ fun s => (loop_ok io f [] s).1
      | cons a l => exact says_obj io f v _ s _ fun s => (loop_ok io f (a :: l) s).1
    exact ⟨says_text io f [32] _ s _ one, fun _ _ _ => one s⟩
theorem print_file (io : IO σ) (v : Str σ) (l : List (Str σ)) (f : Nat) (s : S σ) : Says io f (spaced (v :: l)) s (print io (v :: l) (some f) s) := (loop_ok io f (v :: l) s).2 _ _ rfl
theorem print_std (io : IO σ) (v : Str σ) (l : List (Str σ)) (s : S σ) : ToStd io (spaced (v :: l)) s (print io (v :: l) none s) := by
  unfold print; dsimp only
  cases h : io.std s with
  | lost => exact .inl ⟨h, rfl⟩
  | none => exact .inr (.inl ⟨h, rfl⟩)
  | file f => exact .inr (.inr ⟨f, h, print_file io v l f s⟩)
/-- A text that is an argument is the text. -/
theorem says_pure {io : IO σ} {f t l s r} (h : Says io f (.inr (pure' t) :: l) s r) : Says io f (.inl t :: l) s r := by
  cases h with
  | obj a b => cases a; exact b
  | none a => cases a
theorem says_congr {io : IO σ} {f : Nat} {x : T ⊕ Str σ} {l l'} (h : ∀ s r, Says io f l s r → Says io f l' s r) : ∀ s r, Says io f (x :: l) s r → Says io f (x :: l') s r := fun s r a => by
  cases a with
  | text a b => exact .text a (h _ _ b)
  | fails a => exact .fails a
  | obj a b =>
    refine .obj a ?_
    cases b with
    | text a b => exact .text a (h _ _ b)
    | fails a => exact .fails a
  | none a => exact .none a
theorem std_mono {io : IO σ} {l l'} (h : ∀ f s r, Says io f l s r → Says io f l' s r) {s r} (a : ToStd io l s r) : ToStd io l' s r := by
  rcases a with a | a | ⟨f, a, b⟩
  · exact .inl a
  · exact .inr (.inl a)
  · exact .inr (.inr ⟨f, a, h f s r b⟩)
theorem drop1 {io : IO σ} {f t l l'} (h : ∀ s r, Says io f l s r → Says io f l' s r) : ∀ s r, Says io f (.inr (pure' t) :: l) s r → Says io f (.inl t :: l') s r := fun s r a => says_congr h s r (says_pure a)

/-- bpprint, for any file or none: the text of bpformat and a line end go to the file; without one to sys.stdout, nowhere when that is None. A deleted sys.stdout is an AttributeError before the text is made. The ValueError of a number of more than 4300 digits comes in each other case, before anything is written. -/
def BpprintLaw (p : IO σ → BP → Option Nat → S σ → Res σ Unit) : Prop := ∀ (io : IO σ) (b : BP) (out : Option Nat) (s : S σ),
  (out = none → io.std s = .lost → p io b out s = (.error ⟨"AttributeError", [.s (cs "module 'sys' has no attribute 'stdout'")]⟩, s)) ∧
  (∀ e, bpformat b = .error e → out ≠ none ∨ io.std s ≠ .lost → p io b out s = (.error e, s)) ∧
  (∀ t, bpformat b = .ok t → (out = none → io.std s = .none → p io b out s = (.ok (), s)) ∧ ∀ f, out = some f ∨ out = none ∧ io.std s = .file f → Says io f [.inl t, .inl [10]] s (p io b out s))
theorem bpprintLaw_proven : BpprintLaw (bpprint (σ := σ)) := by
  intro io b out s
  unfold bpprint
  dsimp only
  have go : ∀ t f, Says io f [.inl t, .inl [10]] s (print io [pure' t] (some f) s) := fun t f => says_pure (print_file io (pure' t) [] f s)
  refine ⟨fun h1 h2 => by rw [h1]; dsimp only; rw [h2]; rfl, fun e he h => ?_, fun t ht => ⟨fun h1 h2 => ?_, fun f h => ?_⟩⟩
  · rw [he]
    cases out with
    | some f => rfl
    | none => cases hs : io.std s with
      | lost => rcases h with h | h <;> exact absurd (by first | rfl | exact hs) h
      | none => rfl
      | file f => rfl
  · rw [h1, ht]; dsimp only; rw [h2]; dsimp only; unfold print; dsimp only; rw [h2]
  · rw [ht]
    rcases h with h | ⟨h, h2⟩
    · rw [h]; exact go t f
    · rw [h]; dsimp only; rw [h2]; exact go t f

/-- The name of a code, '???' for an empty one -/
def Named' (t n : T) : Prop := (t ≠ [] ∧ n = t) ∨ (t = [] ∧ n = cs "???")
theorem nameOr_ok (t : T) : Named' t (nameOr t) := by unfold nameOr Named'; by_cases h : t = [] <;> simp [h]
/-- user_call: '+++ call', the name and the argument. user_return: '+++ return' and the value. user_line: '+++', the canonical name of the file, the line number, the name of the code, ':' and the line as linecache has it, without the white space around it; the name of the file is kept from then on. user_exception: '+++ exception' and the exc_info, and when that is written set_continue; when it raises, not. -/
def TdbLaw (uc : IO σ → Nat → Str σ → S σ → Res σ Unit) (ul : IO σ → Nat → S σ → Res σ Unit) (ur : IO σ → Str σ → S σ → Res σ Unit) (ue : IO σ → Option Nat → Str σ → S σ → Res σ Unit) : Prop := ∀ (io : IO σ) (f : Nat) (a : Str σ) (s : S σ),
  (∃ n, Named' (s.1.fr f).code.name n ∧ ToStd io [.inl (cs "+++ call"), .inl [32], .inl n, .inl [32], .inr a, .inl [10]] s (uc io f a s)) ∧
  (∃ n fn w1 l, Named' (s.1.fr f).code.name n ∧ canonic (s.1.fr f).code.file s.1 = (fn, w1) ∧ Stripped (getline fn (s.1.fr f).line s.1) l ∧
    ToStd io [.inl (cs "+++"), .inl [32], .inl fn, .inl [32], .inr (intS (s.1.fr f).line), .inl [32], .inl n, .inl [32], .inl (cs ":"), .inl [32], .inl l, .inl [10]] (w1, s.2) (ul io f s)) ∧
  ToStd io [.inl (cs "+++ return"), .inl [32], .inr a, .inl [10]] s (ur io a s) ∧
  ∀ c, ∃ r, ToStd io [.inl (cs "+++ exception"), .inl [32], .inr a, .inl [10]] s r ∧ (∀ e s1, r = (.error e, s1) → ue io c a s = r) ∧ (∀ s1, r = (.ok (), s1) → ue io c a s = (.ok (), (setContinue c s1.1, s1.2)))
theorem canonic_same (f : T) (w : W) : (canonic f w).2.fr = w.fr ∧ (canonic f w).2.files = w.files := by
  unfold canonic; repeat' split
  all_goals exact ⟨rfl, rfl⟩
theorem tdbLaw_proven : TdbLaw (σ := σ) userCall userLine userReturn userException := by
  intro io f a s
  have two : ∀ t, ToStd io [.inl t, .inl [32], .inr a, .inl [10]] s (print io [pure' t, a] none s) := fun t =>
    std_mono (fun f => drop1 fun _ _ h => h) (print_std io (pure' t) [a] s)
  refine ⟨⟨_, nameOr_ok _, std_mono (fun f => drop1 (says_congr (drop1 fun _ _ h => h))) (print_std io _ _ s)⟩, ?_, two _, fun c => ⟨_, two _, fun e s1 h => ?_, fun s1 h => ?_⟩⟩
  · refine ⟨_, (canonic (s.1.fr f).code.file s.1).1, (canonic (s.1.fr f).code.file s.1).2, _, nameOr_ok _, rfl, strip_ok _, ?_⟩
    unfold userLine; dsimp only
    have e1 := canonic_same (s.1.fr f).code.file s.1
    have e2 : ∀ x l, getline x l (canonic (s.1.fr f).code.file s.1).2 = getline x l s.1 := fun x l => by unfold getline; rw [e1.2]
    rw [e2, e1.1]
    exact std_mono (fun f => drop1 (says_congr (drop1 (says_congr (says_congr (says_congr (drop1 (says_congr (drop1 (says_congr (drop1 fun _ _ h => h))))))))))) (print_std io _ _ _)
  · unfold userException; rw [h]
  · unfold userException; rw [h]

/-- What bar does, one step after another: the line, and then the operator `/` with a and the int 2 -/
inductive Bar (io : IO σ) (o : Ops σ V) (a : V) (s : S σ) : Res σ V → Prop
  | stops {e s1} : ToStd io [.inl (cs "bar("), .inl [32], .inr (o.str a), .inl [32], .inl (cs ")"), .inl [10]] s (.error e, s1) → Bar io o a s (.error e, s1)
  | half {s1} : ToStd io [.inl (cs "bar("), .inl [32], .inr (o.str a), .inl [32], .inl (cs ")"), .inl [10]] s (.ok (), s1) → Bar io o a s (o.bin .truediv a (o.int 2) s1)
/-- foo: the line, `n*10`, bar of that, and the line with its answer. The first exception ends it. -/
inductive Foo (io : IO σ) (o : Ops σ V) (n : V) (s : S σ) : Res σ Unit → Prop
  | stops {e s1} : ToStd io [.inl (cs "foo("), .inl [32], .inr (o.str n), .inl [32], .inl (cs ")"), .inl [10]] s (.error e, s1) → Foo io o n s (.error e, s1)
  | mul {s1 e s2} : ToStd io [.inl (cs "foo("), .inl [32], .inr (o.str n), .inl [32], .inl (cs ")"), .inl [10]] s (.ok (), s1) → o.bin .mul n (o.int 10) s1 = (.error e, s2) → Foo io o n s (.error e, s2)
  | bar {s1 a s2 e s3} : ToStd io [.inl (cs "foo("), .inl [32], .inr (o.str n), .inl [32], .inl (cs ")"), .inl [10]] s (.ok (), s1) → o.bin .mul n (o.int 10) s1 = (.ok a, s2) → Bar io o a s2 (.error e, s3) → Foo io o n s (.error e, s3)
  | all {s1 a s2 x s3 r} : ToStd io [.inl (cs "foo("), .inl [32], .inr (o.str n), .inl [32], .inl (cs ")"), .inl [10]] s (.ok (), s1) → o.bin .mul n (o.int 10) s1 = (.ok a, s2) → Bar io o a s2 (.ok x, s3) →
      ToStd io [.inl (cs "bar returned"), .inl [32], .inr (o.str x), .inl [10]] s3 r → Foo io o n s r
def FooLaw (pf : IO σ → Ops σ V → V → S σ → Res σ Unit) (pb : IO σ → Ops σ V → V → S σ → Res σ V) : Prop := ∀ io o a s, Foo io o a s (pf io o a s) ∧ Bar io o a s (pb io o a s)
theorem bar_only {io : IO σ} {o : Ops σ V} {a s r r'} (h : Bar io o a s r) (h' : Bar io o a s r') : r = r' := by
  cases h with
  | stops a => cases h' with
    | stops b => cases std_only a b; rfl
    | half b => cases std_only a b
  | half a => cases h' with
    | stops b => cases std_only a b
    | half b => cases std_only a b; rfl
theorem foo_only {io : IO σ} {o : Ops σ V} {n s r r'} (h : Foo io o n s r) (h' : Foo io o n s r') : r = r' := by
  cases h with
  | stops a => cases h' with
    | stops b => cases std_only a b; rfl
    | mul b | bar b | all b => cases std_only a b
  | mul a m => cases h' with
    | stops b => cases std_only a b
    | mul b k => cases std_only a b; rw [m] at k; cases k; rfl
    | bar b k | all b k => cases std_only a b; rw [m] at k; cases k
  | bar a m x => cases h' with
    | stops b => cases std_only a b
    | mul b k => cases std_only a b; rw [m] at k; cases k
    | bar b k y => cases std_only a b; rw [m] at k; cases k; cases bar_only x y; rfl
    | all b k y => cases std_only a b; rw [m] at k; cases k; cases bar_only x y
  | all a m x u => cases h' with
    | stops b => cases std_only a b
    | mul b k => cases std_only a b; rw [m] at k; cases k
    | bar b k y => cases std_only a b; rw [m] at k; cases k; cases bar_only x y
    | all b k y v => cases std_only a b; rw [m] at k; cases k; cases bar_only x y; exact std_only u v
theorem fooLaw_proven : FooLaw (σ := σ) (V := V) foo bar := by
  have three : ∀ (io : IO σ) t (a : Str σ) s, ToStd io [.inl t, .inl [32], .inr a, .inl [32], .inl (cs ")"), .inl [10]] s (print io [pure' t, a, pure' (cs ")")] none s) := fun io t a s =>
    std_mono (fun f => drop1 (says_congr (says_congr (says_congr (drop1 fun _ _ h => h))))) (print_std io _ _ s)
  have B : ∀ io (o : Ops σ V) a s, Bar io o a s (bar io o a s) := fun io o a s => by
    have h := three io (cs "bar(") (o.str a) s
    unfold bar
    revert h; cases print io [pure' (cs "bar("), o.str a, pure' (cs ")")] none s with
    | mk r s1 => cases r with
      | error e => exact .stops
      | ok u => exact .half
  intro io o n s
  refine ⟨?_, B io o n s⟩
  have h := three io (cs "foo(") (o.str n) s
  unfold foo
  revert h; cases print io [pure' (cs "foo("), o.str n, pure' (cs ")")] none s with
  | mk r s1 => cases r with
    | error e => exact .stops
    | ok u =>
      intro h; dsimp only
      cases hm : o.bin .mul n (o.int 10) s1 with
      | mk r s2 => cases r with
        | error e => exact .mul h hm
        | ok a =>
          have hb := B io o a s2
          dsimp only
          revert hb; cases bar io o a s2 with
          | mk r s3 => cases r with
            | error e => exact fun hb => .bar h hm hb
            | ok x => exact fun hb => .all h hm hb (std_mono (fun f => drop1 fun _ _ h => h) (print_std io _ _ s3))
/-- test: a new Tdb with settrace and without skip patterns, whose breaks are all places that have breakpoints in the lists of the class; it runs the text 'import bdb; bdb.foo(10)' in the namespace of `__main__`, as the law of run says. The user methods under which the program runs are those of Tdb: what they do is in TdbLaw. -/
def TestLaw (p : IO σ → (T → User σ → Cmd Nat) → W → R Unit) : Prop := ∀ (io : IO σ) (compile : T → User σ → Cmd Nat) (w : W), Cls w → Older w →
  ∃ b w1, Own { w with breaks := b } ∧ Stops { w with skip := [], mon := false, breaks := b, cache := [], saved := [], returning := none, opcodes := false, enter := none, bot := none } w1 none none 0 false none none ∧
    (∀ e, compile (cs "import bdb; bdb.foo(10)") ⟨userCall io, userLine io, userReturn io, userException io⟩ = .bad e → p io compile w = (.error e, w1)) ∧
    ∀ q, compile (cs "import bdb; bdb.foo(10)") ⟨userCall io, userLine io, userReturn io, userException io⟩ = .code q → Ends (q 0 0 { w1 with on := some .dispatch }) (fun _ => ()) (p io compile w)
/-- set_trace of the module: a new Bdb with settrace, whose breaks are all places that have breakpoints in the lists of the class. The trace function is on, all frames from that of set_trace itself (not of its caller) to the oldest are traced, with lines and opcodes, their old flags are kept, and the debugger stops at the next event. Nothing is raised. -/
def ModLaw (p : Nat → W → R Unit) : Prop := ∀ (s : Nat) (w : W), Cls w → Older w →
  ∃ b F sv r, p s w = (.ok (), { w with skip := [], mon := false, breaks := b, cache := [], returning := none, enter := none, stopf := none, retf := none, quitting := false, stopl := 0, cmdf := none, cmdl := none, opcodes := true, fr := F, saved := sv, bot := some r, on := some .dispatch }) ∧
    Own { w with breaks := b } ∧ Up w (some s) r ∧ (w.fr r).back = none ∧
    ∀ g, (Up w (some s) g → F g = { w.fr g with trace := true, lns := true, ops := true } ∧ dget g sv = some ((w.fr g).lns, (w.fr g).ops)) ∧ (¬Up w (some s) g → F g = w.fr g ∧ dget g sv = none)
def fresh (b : List (T × List Int)) (w : W) : W := { w with skip := [], mon := false, breaks := b, cache := [], saved := [], returning := none, opcodes := false, enter := none, cmdf := none, cmdl := none }
theorem testLaw_proven : TestLaw (σ := σ) test := by
  intro io compile w C O
  obtain ⟨b, s, m, e, h1, _, h3, h4⟩ := (initLaw_proven none (cs "settrace") w C).2 (.inl rfl)
  have hs := h1 rfl; subst hs
  have hm : m = false := by cases m with | false => rfl | true => exact absurd (h3.1 rfl) (by decide)
  subst hm
  have R := runLaw_proven (fresh b w) O
  refine ⟨b, reset (fresh b w), h4, R.1, fun x hx => ?_, fun q hq => ?_⟩
  · unfold test tdb; rw [e, hx]; exact (R.2.1 x none none).1
  · unfold test tdb; rw [e, hq]; exact (R.2.2.1 q none none 0 0 ⟨.inl ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩⟩).1
theorem modLaw_proven : ModLaw modSetTrace := by
  intro s w C O
  obtain ⟨b, sk, m, e, h1, _, h3, h4⟩ := (initLaw_proven none (cs "settrace") w C).2 (.inl rfl)
  have hs := h1 rfl; subst hs
  have hm : m = false := by cases m with | false => rfl | true => exact absurd (h3.1 rfl) (by decide)
  subst hm
  unfold modSetTrace; rw [e]
  obtain ⟨F, sv, r, a1, a2, a3, a4⟩ := (traceNowLaw_proven (some s) none (fresh b w) O).2 rfl s (.inr ⟨rfl, rfl⟩)
  have same : ∀ {o g}, Up (fresh b w) o g ↔ Up w o g := fun {o g} => ⟨Up.same (w := fresh b w) (w' := w) fun _ => rfl, Up.same (w := w) (w' := fresh b w) fun _ => rfl⟩
  refine ⟨b, F, sv, r, congrArg (Prod.mk _) a1, h4, same.1 a2, a3, fun g => ⟨fun h => (a4 g).1 (same.2 h), fun h => (a4 g).2 fun k => h (same.1 k)⟩⟩
end PyLean.TextLibs.Bd.Demo
