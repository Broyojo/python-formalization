import PyLean.CoreLibs.InspectMod.SigWrong

/-! Lib/inspect.py, CPython 3.15.2: `getargs`, `getargvalues`, `getcallargs` and its two helpers, `_get_code_position`. -/

namespace PyLean.CoreLibs.InspectMod

open PyLean PyLean.CoreLibs.Cli
set_option linter.unusedSimpArgs false

section
variable {ω U β L : Type}

/-! ### `getargs`, :1235-1259 -/

/-- What `getargs` reads of a code object. -/
structure Code where
  names : List PStr
  nargs : Nat
  nkw : Nat
  varargs : Bool
  varkw : Bool
  deriving DecidableEq, Repr
/-- `t[i]` of a tuple. -/
def index {A : Type} (l : List A) (i : Nat) : Except (Exc U) A := match l[i]? with | some a => .ok a | none => .error (.py "IndexError" (cs "tuple index out of range"))
abbrev Got := List PStr × Option PStr × Option PStr
def getArgs (co : Code) : Except (Exc U) Got := do
  let args := co.names.take co.nargs
  let kwonly := (co.names.drop co.nargs).take (co.nargs + co.nkw - co.nargs)
  let n := co.nargs + co.nkw
  let va ← if co.varargs then some <$> index co.names n else pure none
  let n := if co.varargs then n + 1 else n
  let vk ← if co.varkw then some <$> index co.names n else pure none
  pure (args ++ kwonly, va, vk)
def ofE {A : Type} (r : Except (Exc U) A) : M ω U A := fun s => (r, s)
/-- The object: a code object, or another one, whose repr is asked for the error. -/
def getArgsO (repr_ : U → M ω U PStr) : Code ⊕ U → M ω U Got
  | .inl co => ofE (getArgs co)
  | .inr o => do
    let r ← repr_ o
    err "TypeError" (r ++ cs " is not a code object")
/-- `getargvalues`, :1371-1372, for a frame with a code object: `f_locals` is read after that. -/
def getArgValues (locals : M ω U L) (co : Code) : M ω U (Got × L) := do
  let g ← ofE (getArgs co)
  let l ← locals
  pure (g, l)

/-- The names of a code object are the positional ones, the keyword-only ones, `*args`, `**kwargs`, and the local variables. -/
def GetArgsIs (co : Code) (r : Except (Exc U) Got) : Prop := ∀ pos kwo va vk rest, co.names = pos ++ kwo ++ va.toList ++ vk.toList ++ rest → pos.length = co.nargs → kwo.length = co.nkw →
  va.isSome = co.varargs → vk.isSome = co.varkw → r = .ok (pos ++ kwo, va, vk)
/-- A code object that has all the names. -/
def Code.Full (co : Code) : Prop := co.nargs + co.nkw + co.varargs.toNat + co.varkw.toNat ≤ co.names.length
instance (co : Code) : Decidable co.Full := inferInstanceAs (Decidable (_ ≤ _))
theorem at_ {A : Type} (a : List A) (x : A) (b : List A) (n : Nat) (h : n = a.length) : (a ++ x :: b)[n]? = some x := by subst h; simp
theorem getArgs_is (co : Code) : GetArgsIs co (getArgs co : Except (Exc U) Got) := by
  obtain ⟨names, n, m, a, k⟩ := co
  intro pos kwo va vk rest h1 h2 h3 h4 h5
  dsimp only at h1 h2 h3 h4 h5
  subst h1; subst h2; subst h3; subst h4; subst h5
  unfold getArgs index
  have t1 : (pos ++ kwo ++ va.toList ++ vk.toList ++ rest).take pos.length = pos := by simp [List.append_assoc]
  have t2 : ((pos ++ kwo ++ va.toList ++ vk.toList ++ rest).drop pos.length).take (pos.length + kwo.length - pos.length) = kwo := by simp [List.append_assoc]
  dsimp only
  rw [t1, t2]
  cases va with
  | none => cases vk with
    | none => rfl
    | some y =>
      have := at_ (pos ++ kwo) y rest (pos.length + kwo.length) (by simp)
      have e : pos ++ kwo ++ (none : Option PStr).toList ++ (some y).toList ++ rest = pos ++ kwo ++ y :: rest := by simp
      rw [e]; simp only [Option.isSome_none, Option.isSome_some, Bool.false_eq_true, if_false, if_true, this]; rfl
  | some x => cases vk with
    | none =>
      have := at_ (pos ++ kwo) x rest (pos.length + kwo.length) (by simp)
      have e : pos ++ kwo ++ (some x).toList ++ (none : Option PStr).toList ++ rest = pos ++ kwo ++ x :: rest := by simp
      rw [e]; simp only [Option.isSome_none, Option.isSome_some, Bool.false_eq_true, if_false, if_true, this]; rfl
    | some y =>
      have h1 := at_ (pos ++ kwo) x (y :: rest) (pos.length + kwo.length) (by simp)
      have h2 := at_ (pos ++ kwo ++ [x]) y rest (pos.length + kwo.length + 1) (by simp [Nat.add_assoc])
      have e1 : pos ++ kwo ++ (some x).toList ++ (some y).toList ++ rest = pos ++ kwo ++ x :: y :: rest := by simp
      have e2 : pos ++ kwo ++ [x] ++ y :: rest = pos ++ kwo ++ x :: y :: rest := by simp
      rw [e2] at h2
      rw [e1]; simp only [Option.isSome_some, if_true, h1, h2]; rfl
theorem full_split (co : Code) (h : co.Full) : ∃ (pos kwo : List PStr) (va vk : Option PStr) (rest : List PStr), co.names = pos ++ kwo ++ va.toList ++ vk.toList ++ rest ∧ pos.length = co.nargs ∧ kwo.length = co.nkw ∧ va.isSome = co.varargs ∧ vk.isSome = co.varkw := by
  obtain ⟨names, n, m, a, k⟩ := co
  unfold Code.Full at h
  dsimp only at h ⊢
  have one : ∀ (b : Bool) (l : List PStr), b.toNat ≤ l.length → ∃ (o : Option PStr) (rest : List PStr), l = o.toList ++ rest ∧ o.isSome = b ∧ rest.length = l.length - b.toNat := by
    intro b l hb
    cases b with
    | false => exact ⟨none, l, rfl, rfl, rfl⟩
    | true => cases l with
      | nil => simp at hb
      | cons x l => exact ⟨some x, l, rfl, rfl, by simp⟩
  obtain ⟨va, r1, e1, i1, l1⟩ := one a ((names.drop n).drop m) (by simp; omega)
  obtain ⟨vk, r2, e2, i2, _⟩ := one k r1 (by rw [l1]; simp; omega)
  refine ⟨names.take n, (names.drop n).take m, va, vk, r2, ?_, by simp; omega, by simp; omega, i1, i2⟩
  rw [List.append_assoc, List.append_assoc, ← e2, ← e1, List.append_assoc, List.take_append_drop, List.take_append_drop]
/-- No other function has this property on the code objects that have all their names. -/
theorem getArgs_only (co : Code) (h : co.Full) (r : Except (Exc U) Got) : GetArgsIs co r ↔ r = getArgs co := by
  obtain ⟨a, b, c, d, e, h1, h2, h3, h4, h5⟩ := full_split co h
  constructor
  · intro H; rw [H a b c d e h1 h2 h3 h4 h5, getArgs_is co a b c d e h1 h2 h3 h4 h5]
  · rintro rfl; exact getArgs_is co
/-- `f` is right on these code objects. -/
def IsGetArgs (f : Code → Except (Exc U) Got) : Prop := ∀ co, co.Full → ∀ r, GetArgsIs co r ↔ r = f co
/-- Wrong: the keyword-only names are left out; they come first; `**kwargs` is the name after the keyword-only ones though `*args` is there. -/
theorem getArgsWrong : ¬ IsGetArgs (U := Nat) (fun co => (getArgs co).map fun r => (r.1.take co.nargs, r.2)) ∧ ¬ IsGetArgs (U := Nat) (fun co => (getArgs co).map fun r => (r.1.drop co.nargs ++ r.1.take co.nargs, r.2)) ∧
    ¬ IsGetArgs (U := Nat) (fun co => (getArgs co).map fun r => (r.1, r.2.1, if co.varkw then co.names[co.nargs + co.nkw]? else none)) := by
  have k : ∀ f : Code → Except (Exc Nat) Got, f ⟨[cs "a", cs "b", cs "c", cs "d"], 1, 1, true, true⟩ ≠ getArgs ⟨[cs "a", cs "b", cs "c", cs "d"], 1, 1, true, true⟩ → ¬ IsGetArgs f :=
    fun f hn h => hn ((h _ (by decide) _).1 ((getArgs_only _ (by decide) _).2 rfl)).symm
  exact ⟨k _ (by decide +kernel), k _ (by decide +kernel), k _ (by decide +kernel)⟩
/-- For what is no code object, a TypeError with its repr. -/
def NoCodeIs (repr_ : U → M ω U PStr) (i : Code ⊕ U) (s : ω) (R : Out (Exc U) ω β) (k : Got → ω → Prop) : Prop := match i with
  | .inl co => Then ((getArgs co, s) : Out (Exc U) ω Got) R k
  | .inr o => Then (repr_ o s) R fun r s => R = (.error (.py "TypeError" (r ++ cs " is not a code object")), s)
theorem noCodeE (repr_ : U → M ω U PStr) : Only (NoCodeIs repr_) (getArgsO repr_) := only fun i s R k => by
  unfold NoCodeIs getArgsO
  cases i with
  | inl co => exact Iff.rfl
  | inr o => dsimp only; simp only [then_bind, then_err]
def ArgValuesIs (locals : M ω U L) (co : Code) (s : ω) (R : Out (Exc U) ω β) (k : Got × L → ω → Prop) : Prop :=
  (∀ e, (getArgs co : Except (Exc U) Got) = .error e → R = (.error e, s)) ∧ ∀ g, (getArgs co : Except (Exc U) Got) = .ok g → Then (locals s) R fun l s => k (g, l) s
theorem argValuesE (locals : M ω U L) : Only (ArgValuesIs locals) (getArgValues locals) := only fun co s R k => by
  unfold ArgValuesIs getArgValues
  simp only [then_bind, then_pure]
  unfold ofE
  cases (getArgs co : Except (Exc U) Got) with
  | error e => rw [then_error]; exact ⟨fun h => h.1 e rfl, fun h => ⟨fun _ e => by cases e; exact h, fun _ e => by cases e⟩⟩
  | ok g => rw [then_ok]; exact ⟨fun h => h.2 g rfl, fun h => ⟨fun _ e => (by cases e), fun _ e => by cases e; exact h⟩⟩
instance : DecidableEq Got := inferInstanceAs (DecidableEq (List PStr × Option PStr × Option PStr))
instance : DecidableEq (Got × Nat) := instDecidableEqProd
instance : DecidableEq (Out (Exc Nat) Sm (Got × Nat)) := inferInstanceAs (DecidableEq (Except (Exc Nat) (Got × Nat) × Sm))
/-- Wrong: another object is a code object without names; without its repr; the text of `getargvalues` for a frame. Wrong `getargvalues`: the locals first; without the locals; the names without the variadic ones. -/
theorem noCodeWrong : ¬ Only (NoCodeIs (fun u : Nat => (op 2 [u] [u] : M Sm Nat PStr))) (fun i => match i with | .inl co => getArgsO (fun u => op 2 [u] [u]) (.inl co) | .inr _ => pure ([], none, none)) ∧
    ¬ Only (NoCodeIs (fun u : Nat => (op 2 [u] [u] : M Sm Nat PStr))) (getArgsO fun _ => pure [79]) ∧ ¬ Only (NoCodeIs (fun u : Nat => (op 2 [u] [u] : M Sm Nat PStr))) (fun i => tryX (getArgsO (fun u => op 2 [u] [u]) i) fun _ => some (pure ([], none, none))) ∧
    ¬ Only (ArgValuesIs (op 3 [] 5 : M Sm Nat Nat)) (fun co => do let l ← op 3 [] 5; let g ← getArgValues (op 3 [] 5) co; pure (g.1, l)) ∧
    ¬ Only (ArgValuesIs (op 3 [] 5 : M Sm Nat Nat)) (getArgValues (op 3 [] 0)) ∧ ¬ Only (ArgValuesIs (op 3 [] 5 : M Sm Nat Nat)) (fun co => do let r ← getArgValues (op 3 [] 5) co; pure ((r.1.1, none, none), r.2)) :=
  ⟨notOnly (noCodeE _) (.inr 5) {} (by decide +kernel), notOnly (noCodeE _) (.inr 5) {} (by decide +kernel), notOnly (noCodeE _) (.inr 5) {} (by decide +kernel), notOnly (argValuesE _) ⟨[], 0, 0, false, false⟩ {} (by decide +kernel),
    notOnly (argValuesE _) ⟨[], 0, 0, false, false⟩ {} (by decide +kernel), notOnly (argValuesE _) ⟨[cs "a"], 0, 0, true, false⟩ {} (by decide +kernel)⟩

/-! ### `_missing_arguments`, :1421-1435, and `_too_many`, :1437-1456 -/

def dec_ (n : Int) : PStr := cs (toString n)
/-- The text of the TypeError; `have_` are the names that have values. -/
def missingArgs (f : PStr) (argnames : List PStr) (pos : Bool) (have_ : List PStr) : Except (Exc U) Unit :=
  let names := (argnames.filter fun n => n ∉ have_).map repr
  let fin (s : PStr) : Except (Exc U) Unit := .error (.py "TypeError" (f ++ cs "() missing " ++ dec_ names.length ++ cs " required " ++ (if pos then cs "positional" else cs "keyword-only") ++ cs " argument" ++
    (if names.length = 1 then [] else cs "s") ++ cs ": " ++ s))
  match names with
  | [a] => fin a
  | [a, b] => fin (a ++ cs " and " ++ b)
  | names => match names.drop (names.length - 2) with
    | [a, b] => fin (join (cs ", ") (names.take (names.length - 2)) ++ cs ", " ++ a ++ cs " and " ++ b)
    | _ => .error (.py "IndexError" (cs "Replacement index 0 out of range for positional args tuple"))
/-- `a`, `a and b`, `a, b and c`, and so on. -/
def listing : List PStr → PStr
  | [] => []
  | [a] => a
  | [a, b] => a ++ cs " and " ++ b
  | a :: l => a ++ cs ", " ++ listing l
/-- If a name lacks a value: the number of such names, and their reprs, in order. -/
def MissingIs (i : PStr × List PStr × Bool × List PStr) (r : Except (Exc U) Unit) : Prop :=
  let names := i.2.1.filter fun n => n ∉ i.2.2.2
  (names = [] → r = .error (.py "IndexError" (cs "Replacement index 0 out of range for positional args tuple"))) ∧
  (names ≠ [] → r = .error (.py "TypeError" (i.1 ++ cs "() missing " ++ dec_ names.length ++ (if i.2.2.1 then cs " required positional argument" else cs " required keyword-only argument") ++ (if names.length = 1 then [] else cs "s") ++ cs ": " ++ listing (names.map repr))))
theorem listing_eq : ∀ (l : List PStr) (a b : PStr), l ≠ [] → join (cs ", ") l ++ cs ", " ++ a ++ cs " and " ++ b = listing (l ++ [a, b])
  | [], _, _, h => absurd rfl h
  | [x], a, b, _ => by simp [join, listing]
  | x :: y :: l, a, b, _ => by
    have ih := listing_eq (y :: l) a b (by simp)
    have e : listing (x :: y :: l ++ [a, b]) = x ++ cs ", " ++ listing (y :: l ++ [a, b]) := by cases l <;> rfl
    rw [e, ← ih]; simp [join]
theorem last_two {A : Type} : ∀ l : List A, 3 ≤ l.length → ∃ m a b, l = m ++ [a, b] ∧ m ≠ [] := by
  intro l h
  rcases List.eq_nil_or_concat l with rfl | ⟨l1, b, rfl⟩
  · simp at h
  rcases List.eq_nil_or_concat l1 with rfl | ⟨l2, a, rfl⟩
  · simp at h
  · exact ⟨l2, a, b, by simp, by intro e; subst e; simp at h⟩
theorem missingE : OnlyP (MissingIs (U := U)) (fun i => missingArgs i.1 i.2.1 i.2.2.1 i.2.2.2) := fun i r => by
  obtain ⟨f, argnames, pos, have_⟩ := i
  unfold MissingIs missingArgs
  dsimp only
  generalize argnames.filter (fun n => n ∉ have_) = names
  have hp : ∀ s : PStr, cs " required " ++ (if pos = true then cs "positional" else cs "keyword-only") ++ cs " argument" ++ s = (if pos = true then cs " required positional argument" else cs " required keyword-only argument") ++ s := by
    intro s; cases pos <;> rfl
  match names with
  | [] => simp
  | [a] => cases pos <;> simp [listing] <;> rfl
  | [a, b] => cases pos <;> simp [listing] <;> rfl
  | a :: b :: c :: l =>
    obtain ⟨m, x, y, e, hm⟩ := last_two ((a :: b :: c :: l).map repr) (by simp)
    have hl : ((a :: b :: c :: l).map repr).length = m.length + 2 := by rw [e]; simp
    have e1 : ∀ (F : PStr → Except (Exc U) Unit), (match (a :: b :: c :: l).map repr with
        | [a] => F a
        | [a, b] => F (a ++ cs " and " ++ b)
        | names => match names.drop (names.length - 2) with
          | [a, b] => F (join (cs ", ") (names.take (names.length - 2)) ++ cs ", " ++ a ++ cs " and " ++ b)
          | _ => .error (.py "IndexError" (cs "Replacement index 0 out of range for positional args tuple"))) = F (listing ((a :: b :: c :: l).map repr)) := by
      intro F
      show (match ((a :: b :: c :: l).map repr).drop (((a :: b :: c :: l).map repr).length - 2) with | [a', b'] => F (join (cs ", ") (((a :: b :: c :: l).map repr).take (((a :: b :: c :: l).map repr).length - 2)) ++ cs ", " ++ a' ++ cs " and " ++ b') | _ => _) = _
      rw [hl, e]
      simp only [Nat.add_sub_cancel, List.drop_left, List.take_left]
      rw [listing_eq m x y hm]
    rw [e1]
    have hn : (a :: b :: c :: l).length ≠ 1 := by simp
    cases pos <;> simp <;> rfl
/-- Wrong: commas only; a comma before `and`; names that have values are listed too; the words for the kinds exchanged; `argument` without an s. -/
theorem missingWrong :
    ¬ OnlyP (MissingIs (U := Nat)) (fun i => .error (.py "TypeError" (i.1 ++ cs "() missing 3 required positional arguments: " ++ join (cs ", ") (i.2.1.map repr)))) ∧
    ¬ OnlyP (MissingIs (U := Nat)) (fun i => missingArgs i.1 i.2.1 i.2.2.1 []) ∧ ¬ OnlyP (MissingIs (U := Nat)) (fun i => missingArgs i.1 i.2.1 (!i.2.2.1) i.2.2.2) ∧ ¬ OnlyP (MissingIs (U := Nat)) (fun _ => .ok ()) :=
  ⟨notOnlyP missingE (cs "f", [cs "a", cs "b", cs "c"], true, []) (by decide +kernel), notOnlyP missingE (cs "f", [cs "a", cs "b", cs "c"], true, [cs "a"]) (by decide +kernel),
    notOnlyP missingE (cs "f", [cs "a"], true, []) (by decide +kernel), notOnlyP missingE (cs "f", [cs "a"], true, []) (by decide +kernel)⟩

structure TM where
  f : PStr
  nargs : Nat
  kwonly : List PStr
  varargs : Bool
  defcount : Nat
  given : Nat
  have_ : List PStr
def tooManyArgs (i : TM) : Except (Exc U) Unit :=
  let atleast : Int := i.nargs - i.defcount
  let kwGiven := (i.kwonly.filter fun n => n ∈ i.have_).length
  let (plural, sig) : Bool × PStr := if i.varargs then (decide (atleast ≠ 1), cs "at least " ++ dec_ atleast) else if i.defcount ≠ 0 then (true, cs "from " ++ dec_ atleast ++ cs " to " ++ dec_ i.nargs)
    else (decide (i.nargs ≠ 1), dec_ i.nargs)
  let kwSig := if kwGiven ≠ 0 then cs " positional argument" ++ (if i.given ≠ 1 then cs "s" else []) ++ cs " (and " ++ dec_ kwGiven ++ cs " keyword-only argument" ++ (if kwGiven ≠ 1 then cs "s" else []) ++ cs ")" else []
  .error (.py "TypeError" (i.f ++ cs "() takes " ++ sig ++ cs " positional argument" ++ (if plural then cs "s" else []) ++ cs " but " ++ dec_ i.given ++ kwSig ++ cs " " ++ (if i.given = 1 ∧ kwGiven = 0 then cs "was" else cs "were") ++ cs " given"))
/-- `n thing` or `n things`. -/
def count (n : Nat) (thing : String) : PStr := dec_ n ++ cs " " ++ cs thing ++ if n = 1 then [] else cs "s"
/-- How many are taken: `at least n`, for `*args`; `from n to m`, if there are defaults; or the number. How many were given; with keyword-only arguments they are counted too, and the verb is `were`. -/
def TooManyIs (i : TM) (r : Except (Exc U) Unit) : Prop :=
  let kw := (i.kwonly.filter fun n => n ∈ i.have_).length
  let least := i.nargs - i.defcount
  let takes := if i.varargs then cs "at least " ++ count least "positional argument" else if i.defcount = 0 then count i.nargs "positional argument" else cs "from " ++ dec_ least ++ cs " to " ++ dec_ i.nargs ++ cs " positional arguments"
  let got := if kw = 0 then dec_ i.given ++ (if i.given = 1 then cs " was" else cs " were") else count i.given "positional argument" ++ cs " (and " ++ count kw "keyword-only argument" ++ cs ") were"
  i.defcount ≤ i.nargs → r = .error (.py "TypeError" (i.f ++ cs "() takes " ++ takes ++ cs " but " ++ got ++ cs " given"))
def IsTooMany (f : TM → Except (Exc U) Unit) : Prop := ∀ i, i.defcount ≤ i.nargs → ∀ r, TooManyIs i r ↔ r = f i
theorem tooManyE : IsTooMany (U := U) tooManyArgs := fun i h r => by
  unfold TooManyIs tooManyArgs
  dsimp only
  simp only [h, true_implies]
  have e : ((i.nargs : Int) - i.defcount) = ((i.nargs - i.defcount : Nat) : Int) := by omega
  rw [e]
  generalize (i.kwonly.filter fun n => n ∈ i.have_).length = kw
  generalize i.nargs - i.defcount = least
  have e1 : ∀ n : Nat, ((n : Int) ≠ 1) ↔ ¬ n = 1 := by intro n; omega
  have s1 : cs " positional argument" = cs " " ++ cs "positional argument" := rfl
  have s2 : cs " keyword-only argument" = cs " " ++ cs "keyword-only argument" := rfl
  have s3 : cs " positional arguments" = cs " " ++ cs "positional argument" ++ cs "s" := rfl
  have s4 : cs " was" = cs " " ++ cs "was" := rfl
  have s5 : cs " were" = cs " " ++ cs "were" := rfl
  have s6 : cs ") were" = cs ")" ++ cs " " ++ cs "were" := rfl
  rw [s1, s2, s3, s4, s5, s6]
  unfold count
  by_cases h1 : i.varargs = true <;> by_cases h2 : i.defcount = 0 <;> by_cases h3 : kw = 0 <;> by_cases h4 : i.given = 1 <;> by_cases h5 : least = 1 <;> by_cases h6 : i.nargs = 1 <;> by_cases h7 : kw = 1 <;>
    simp [h1, h2, h3, h4, h5, h6, h7, e1] <;> simp_all
/-- Wrong: the defaults are not named; one argument `were` given; keyword-only arguments are not counted; without `at least`. -/
theorem tooManyWrong : ¬ IsTooMany (U := Nat) (fun i => tooManyArgs { i with defcount := 0 }) ∧ ¬ IsTooMany (U := Nat) (fun i => tooManyArgs { i with kwonly := [] }) ∧ ¬ IsTooMany (U := Nat) (fun i => tooManyArgs { i with varargs := false }) ∧
    ¬ IsTooMany (U := Nat) (fun i => tooManyArgs { i with given := i.nargs }) := by
  have k : ∀ (f : TM → Except (Exc Nat) Unit) (i : TM), i.defcount ≤ i.nargs → f i ≠ tooManyArgs i → ¬ IsTooMany f := fun f i h hn h' => hn ((h' i h _).1 ((tooManyE i h _).2 rfl)).symm
  exact ⟨k _ ⟨cs "f", 2, [], false, 1, 3, []⟩ (by decide) (by decide +kernel), k _ ⟨cs "f", 2, [cs "k"], false, 1, 3, [cs "k"]⟩ (by decide) (by decide +kernel),
    k _ ⟨cs "f", 2, [], true, 1, 3, []⟩ (by decide) (by decide +kernel), k _ ⟨cs "f", 2, [], false, 1, 3, []⟩ (by decide) (by decide +kernel)⟩
end
end PyLean.CoreLibs.InspectMod
