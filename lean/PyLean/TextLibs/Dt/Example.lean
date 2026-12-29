import PyLean.TextLibs.Dt.Help
import PyLean.UnicodeObj.CodecsPyModel

/-! Lib/doctest.py: Example (:460-525) and DocTest (:527-598), and their laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### `==`, `<` and `%s` for values: None, bools, ints and texts are compared here, other values by a call -/
def plain : V → Bool | .none | .bool _ | .int _ | .str _ => true | _ => false
def numOf : V → Option Int | .bool b => some (if b = true then 1 else 0) | .int i => some i | _ => none
/-- `a == b` for two plain values: True is 1 and False is 0. -/
def sameV (a b : V) : Bool := match numOf a, numOf b with | some i, some j => i == j | none, none => decide (a = b) | _, _ => false
def eqM (a b : V) : M V := if plain a = true ∧ plain b = true then pure (.bool (sameV a b)) else call "==" [a, b]
def ltM (a b : V) : M V := match numOf a, numOf b, a, b with
  | some i, some j, _, _ => pure (.bool (decide (i < j)))
  | _, _, .str t, .str u => pure (.bool (decide (t < u)))
  | _, _, a, b => if plain a = true ∧ plain b = true then raise (typeX (cs "'<' not supported between instances of '" ++ typeName a ++ cs "' and '" ++ typeName b ++ cs "'")) else call "<" [a, b]
/-- `(a, ...) < (b, ...)`: of the first two that are not the same object and not equal -/
def tupleLt : List (V × V) → M V
  | [] => return .bool false
  | (a, b) :: l => do
    if a = b then tupleLt l
    else if (← eqM a b).truth = true then tupleLt l else ltM a b
/-- `'%s' % v` -/
def strM (v : V) : M T := match v with
  | .str t => pure t
  | .int i => numT i
  | .bool b => pure (boolText b)
  | .none => pure (cs "None")
  | v => do text (← call "str" [v])

/-- a and b are the same number, where True is 1 and False is 0, or the same value -/
def Same (a b : V) : Prop := a = b ∨ ∃ i, numOf a = some i ∧ numOf b = some i
def Compared {β : Type} (a b : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop :=
  (plain a = true ∧ plain b = true → (Same a b → K (.bool true) s) ∧ (¬Same a b → K (.bool false) s)) ∧ (¬(plain a = true ∧ plain b = true) → On (w.ask "==" [a, b] s) y K)
/-- t is before u: it ends where u goes on, or has the smaller character at the first place where they differ. -/
def Before (t u : T) : Prop := ∃ a x y, t = a ++ x ∧ u = a ++ y ∧ ((x = [] ∧ y ≠ []) ∨ ∃ c d r r', x = c :: r ∧ y = d :: r' ∧ c < d)
def LessAt (a b : V) (w : World) (s : S) (y : R V) : Prop :=
  (∀ i j, numOf a = some i → numOf b = some j → (i < j → y = (.ok (.bool true), s)) ∧ (¬i < j → y = (.ok (.bool false), s))) ∧
  (∀ t u, a = .str t → b = .str u → (Before t u → y = (.ok (.bool true), s)) ∧ (¬Before t u → y = (.ok (.bool false), s))) ∧
  ((numOf a = none ∨ numOf b = none) → (∀ t u, ¬(a = .str t ∧ b = .str u)) →
    (plain a = true ∧ plain b = true → y = (.error (typeX (cs "'<' not supported between instances of '" ++ typeName a ++ cs "' and '" ++ typeName b ++ cs "'")), s)) ∧
    (¬(plain a = true ∧ plain b = true) → y = w.ask "<" [a, b] s))
def TupleAt (w : World) (y : R V) : List (V × V) → S → Prop
  | [], s => y = (.ok (.bool false), s)
  | (a, b) :: l, s => (a = b → TupleAt w y l s) ∧ (¬a = b → Compared a b w s y fun r s => (r.truth = true → TupleAt w y l s) ∧ (¬r.truth = true → LessAt a b w s y))
def Str {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : T → S → Prop) : Prop := match v with
  | .str t => K t s
  | .int i => IsNumT i s y fun t => K t s
  | .bool true => K (cs "True") s
  | .bool false => K (cs "False") s
  | .none => K (cs "None") s
  | v => On (w.ask "str" [v] s) y fun r s => IsText r s y fun t => K t s
theorem str_iff {β : Type} {v w s} {y : R β} {K : T → S → Prop} {k : T → S → R β} (h : ∀ t s, K t s ↔ y = k t s) : Str v w s y K ↔ y = Then (strM v w s) k := by
  have o : ∀ v, (On (w.ask "str" [v] s) y fun r s => IsText r s y fun t => K t s) ↔ y = Then ((do text (← call "str" [v])) w s) k := fun v => by
    rw [bind_run, ask_run, then_then]; exact on_iff fun _ _ => isText_iff fun _ => h _ _
  cases v with
  | none => exact h _ _
  | bool b => cases b <;> exact h _ _
  | int i => show IsNumT i s y (fun t => K t s) ↔ y = Then (numT i w s) k; exact isNumT_iff (K := fun t => K t s) fun t => h t s
  | str t => exact h _ _
  | obj n => exact o _
  | meth n => exact o _
  | nil => exact o _
  | cons a b => exact o _
  | dict l => exact o _
theorem same_iff (a b : V) : Same a b ↔ (sameV a b = true ∨ a = b) := by
  unfold Same sameV
  cases ha : numOf a with
  | none => cases hb : numOf b with
    | none => simp only [decide_eq_true_eq, or_iff_left_of_imp (fun q => q), reduceCtorEq, false_and, exists_false, or_false, or_self]
    | some j => simp only [reduceCtorEq, false_and, exists_false, or_false, Bool.false_eq_true, false_or]
  | some i => cases hb : numOf b with
    | none => simp
    | some j => exact ⟨fun h => h.elim .inr fun ⟨k, p, q⟩ => .inl (by cases p; cases q; exact beq_self_eq_true _), fun h => h.elim (fun q => .inr ⟨i, rfl, by rw [eq_of_beq q]⟩) .inl⟩
theorem sameV_refl (a : V) : sameV a a = true := by unfold sameV; cases numOf a <;> simp
theorem compared_iff {β : Type} {a b w s} {y : R β} {K : V → S → Prop} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Compared a b w s y K ↔ y = Then (eqM a b w s) k := by
  unfold Compared eqM; rw [ite_run, then_ite]
  refine if_iff ?_ (on_iff h)
  have e : Same a b ↔ sameV a b = true := (same_iff a b).trans ⟨fun q => q.elim id fun q => q ▸ sameV_refl a, .inl⟩
  rw [e, pure_run, then_ok]
  cases sameV a b with
  | true => exact ⟨fun l => (h _ _).1 (l.1 rfl), fun l => ⟨fun _ => (h _ _).2 l, fun q => absurd rfl q⟩⟩
  | false => exact ⟨fun l => (h _ _).1 (l.2 (by decide)), fun l => ⟨fun q => (by cases q), fun _ => (h _ _).2 l⟩⟩
theorem before_iff : ∀ t u : T, Before t u ↔ t < u
  | [], [] => ⟨fun ⟨a, x, y, h1, h2, h3⟩ => (by
      have h1 := h1.symm; have h2 := h2.symm; simp only [List.append_eq_nil_iff] at h1 h2
      rcases h3 with ⟨_, q⟩ | ⟨c, d, r, r', q, _⟩
      · exact absurd h2.2 q
      · rw [h1.2] at q; cases q), fun h => absurd h (List.lt_irrefl _)⟩
  | [], d :: u => ⟨fun _ => List.nil_lt_cons _ _, fun _ => ⟨[], [], d :: u, rfl, rfl, .inl ⟨rfl, by simp⟩⟩⟩
  | c :: t, [] => ⟨fun ⟨a, x, y, h1, h2, h3⟩ => (by
      have h2 := h2.symm; simp only [List.append_eq_nil_iff] at h2
      rcases h3 with ⟨_, q⟩ | ⟨_, _, _, _, _, q, _⟩
      · exact absurd h2.2 q
      · rw [h2.2] at q; cases q), fun h => by cases h⟩
  | c :: t, d :: u => by
    rw [List.cons_lt_cons_iff, ← before_iff t u]
    constructor
    · rintro ⟨a, x, y, h1, h2, h3⟩
      cases a with
      | nil =>
        simp only [List.nil_append] at h1 h2; subst h1; subst h2
        rcases h3 with ⟨q, _⟩ | ⟨_, _, _, _, q, q', l⟩
        · cases q
        · cases q; cases q'; exact .inl l
      | cons e a => simp only [List.cons_append, List.cons.injEq] at h1 h2; exact .inr ⟨h1.1.trans h2.1.symm, a, x, y, h1.2, h2.2, h3⟩
    · rintro (l | ⟨rfl, a, x, y, h1, h2, h3⟩)
      · exact ⟨[], c :: t, d :: u, rfl, rfl, .inr ⟨c, d, t, u, rfl, rfl, l⟩⟩
      · exact ⟨c :: a, x, y, by rw [h1]; rfl, by rw [h2]; rfl, h3⟩
theorem bool_iff {c : Prop} [Decidable c] {s : S} {y : R V} : ((c → y = (.ok (.bool true), s)) ∧ (¬c → y = (.ok (.bool false), s))) ↔ y = (.ok (.bool (decide c)), s) := by by_cases h : c <;> simp [h]
theorem less_iff {a b w s y} : LessAt a b w s y ↔ y = ltM a b w s := by
  have other : numOf a = none ∨ numOf b = none → (∀ t u, ¬(a = .str t ∧ b = .str u)) → (LessAt a b w s y ↔ y = ltM a b w s) := fun h1 h2 => by
    have e : ltM a b w s = if plain a = true ∧ plain b = true then (.error (typeX (cs "'<' not supported between instances of '" ++ typeName a ++ cs "' and '" ++ typeName b ++ cs "'")), s) else w.ask "<" [a, b] s := by
      cases a <;> cases b <;> first
        | exact absurd ⟨rfl, rfl⟩ (h2 _ _)
        | (exfalso; rcases h1 with q | q <;> cases q; done)
        | exact ite_run _ _ w s
    rw [e, ← if_iff (c := plain a = true ∧ plain b = true) Iff.rfl Iff.rfl]
    exact ⟨fun l => l.2.2 h1 h2, fun l => ⟨fun i j p q => (by rcases h1 with r | r <;> simp_all), fun t u p q => absurd ⟨p, q⟩ (h2 t u), fun _ _ => l⟩⟩
  cases ha : numOf a with
  | none =>
    by_cases q : ∃ t u, a = .str t ∧ b = .str u
    · obtain ⟨t, u, rfl, rfl⟩ := q
      show _ ↔ y = (.ok (.bool (decide (t < u))), s)
      rw [← bool_iff, ← before_iff]
      exact ⟨fun l => l.2.1 t u rfl rfl, fun l => ⟨fun _ _ q => (by cases q), fun _ _ p q => (by cases p; cases q; exact l), fun _ q => absurd ⟨rfl, rfl⟩ (q t u)⟩⟩
    · exact other (.inl ha) fun t u h => q ⟨t, u, h⟩
  | some i => cases hb : numOf b with
    | none => exact other (.inr hb) fun t u h => by rw [h.1] at ha; cases ha
    | some j =>
      have e : ltM a b w s = (.ok (.bool (decide (i < j))), s) := by unfold ltM; rw [ha, hb]; rfl
      rw [e, ← bool_iff]
      exact ⟨fun l => l.1 i j ha hb, fun l => ⟨fun _ _ p q => (by rw [ha] at p; rw [hb] at q; cases p; cases q; exact l), fun t u p _ => (by rw [p] at ha; cases ha), fun q => by rcases q with q | q <;> simp_all⟩⟩
theorem tuple_iff {w y} : ∀ (l : List (V × V)) (s), TupleAt w y l s ↔ y = tupleLt l w s
  | [], _ => Iff.rfl
  | (a, b) :: l, s => by
    unfold tupleLt; simp only [bind_run, ite_run]
    exact if_iff (tuple_iff l s) (compared_iff fun _ _ => if_iff (tuple_iff l _) less_iff)

/-- `%.100s`: at most 100 bytes of UTF-8, whole characters -/
def cut100 (c : T) : T := (UnicodeObj.CodecsPy.cutUtf8 100 (c.map Char.ofNat)).map Char.toNat
/-- An attribute n that an object of the class cls does not have; the name of the class is cut at 100 bytes. -/
def noField (cls : T) (n : String) : X := builtinX "AttributeError" [] (cs "'" ++ cut100 cls ++ cs "' object has no attribute '" ++ cs n ++ cs "'")
/-- `self.n` and `other.n` -/
def fieldM (who : String) (cls : T) (n : String) : M V := fun _ s => match s.attrs (cs (who ++ "." ++ n)) with | some v => (.ok v, s) | none => (.error (noField cls n), s)
def Field {β : Type} (s : S) (who : String) (cls : T) (n : String) (y : R β) (K : V → Prop) : Prop := (s.attrs (cs (who ++ "." ++ n)) = none → y = (.error (noField cls n), s)) ∧ ∀ v, s.attrs (cs (who ++ "." ++ n)) = some v → K v
theorem field_iff {β : Type} {s : S} {who n c} {y : R β} {K} {k : V → S → R β} {w} (h : ∀ v, K v ↔ y = k v s) : Field s who c n y K ↔ y = Then (fieldM who c n w s) k := by
  unfold Field fieldM
  cases hs : s.attrs (cs (who ++ "." ++ n)) with
  | none => exact ⟨fun l => l.1 rfl, fun l => ⟨fun _ => l, fun _ q => by cases q⟩⟩
  | some v => exact ⟨fun l => (h v).1 (l.2 v rfl), fun l => ⟨fun q => (by cases q), fun _ q => by cases q; exact (h v).2 l⟩⟩

/-! ### Example -/
def ended (t : T) : T := if t.getLast? = some 10 then t else t ++ [10]
/-- `__init__` (:494-510); want and exc_msg are texts or None. -/
def exampleInit (source : T) (want excMsg : Option T) (lineno indent options : V) : M V := do
  let source := ended source
  let want := match want with | some (c :: t) => some (ended (c :: t)) | w => w
  let excMsg := excMsg.map ended
  let o (t : Option T) : V := match t with | some t => .str t | none => .none
  puts [(cs "self.source", .str source), (cs "self.want", o want), (cs "self.lineno", lineno), (cs "self.indent", indent)]
  let options := if options = .none then V.dict .nil else options
  puts [(cs "self.options", options), (cs "self.exc_msg", o excMsg)]
  return .none
def exampleInitA (source : T) (want : Option T) (excMsg : Option (Option T)) (lineno indent options : Option V) : M V :=
  exampleInit source want (dflt excMsg none) (dflt lineno (.int 0)) (dflt indent (.int 0)) (dflt options .none)
/-- u is t, with a line end put behind it when it does not end in one. -/
def Ended (t u : T) : Prop := ((∃ a, t = a ++ [10]) → u = t) ∧ ((¬∃ a, t = a ++ [10]) → u = t ++ [10])
def ExampleInitAt (source : T) (want excMsg : Option T) (lineno indent options : V) (s : S) (y : R V) : Prop := ∃ (src : T) (w m o : V), Ended source src ∧
  (want = none → w = .none) ∧ (want = some [] → w = .str []) ∧ (∀ t, want = some t → t ≠ [] → ∃ u, Ended t u ∧ w = .str u) ∧
  (excMsg = none → m = .none) ∧ (∀ t, excMsg = some t → ∃ u, Ended t u ∧ m = .str u) ∧ (options = .none → o = .dict .nil) ∧ (options ≠ .none → o = options) ∧
  y = (.ok .none, s.put [(cs "self.source", .str src), (cs "self.want", w), (cs "self.lineno", lineno), (cs "self.indent", indent), (cs "self.options", o), (cs "self.exc_msg", m)])
theorem last_ends (t : T) : (∃ a, t = a ++ [10]) ↔ t.getLast? = some 10 := by rw [List.getLast?_eq_some_iff]
theorem endedT_iff {t u} : Ended t u ↔ u = ended t := by unfold Ended ended; rw [last_ends]; by_cases h : t.getLast? = some 10 <;> simp [h]
theorem exampleInit_iff {a b c d e f w s y} : ExampleInitAt a b c d e f s y ↔ y = exampleInit a b c d e f w s := by
  unfold exampleInit; simp only [bind_run, pure_run, puts, then_ok, put_put, List.cons_append, List.nil_append]
  unfold ExampleInitAt; simp only [endedT_iff]
  constructor
  · rintro ⟨_, w, m, o, rfl, h1, h2, h3, h4, h5, h6, h7, rfl⟩
    have ho : o = if f = .none then V.dict .nil else f := by by_cases q : f = .none <;> simp [q, h6, h7]
    subst ho
    have hm : m = (match c.map ended with | some t => V.str t | none => .none) := by
      cases c with
      | none => exact h4 rfl
      | some t => obtain ⟨_, rfl, h⟩ := h5 t rfl; exact h
    subst hm
    match b, h1, h2, h3 with
    | none, h1, _, _ => rw [h1 rfl]
    | some [], _, h2, _ => rw [h2 rfl]
    | some (x :: t), _, _, h3 => obtain ⟨_, rfl, h⟩ := h3 _ rfl (by simp); rw [h]
  · rintro rfl
    refine ⟨_, _, _, _, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
    · rintro rfl; rfl
    · rintro rfl; rfl
    · rintro t rfl ht; cases t with
      | nil => exact absurd rfl ht
      | cons x t => exact ⟨_, rfl, rfl⟩
    · rintro rfl; rfl
    · rintro t rfl; exact ⟨_, rfl, rfl⟩
    · intro h; rw [if_pos h]
    · intro h; rw [if_neg h]
def notImpl : V := .meth (cs "NotImplemented")
/-- `self.a == other.a and self.b == other.b and ...` -/
def sameAll (c : T) : List String → M V
  | [] => return .bool true
  | n :: l => do
    let r ← eqM (← fieldM "self" c n) (← fieldM "other" c n)
    if l = [] then return r else if r.truth = true then sameAll c l else return r
/-- `__eq__` (:512-521); same: the class of other is that of self, whose name is cls. -/
def exampleEq (cls : T) (same : Bool) : M V := if same = false then return notImpl else sameAll cls ["source", "want", "lineno", "indent", "options", "exc_msg"]
/-- `__eq__` of DocTest (:576-585) -/
def docTestEq (cls : T) (same : Bool) : M V := if same = false then return notImpl else sameAll cls ["examples", "docstring", "globs", "name", "filename", "lineno"]
/-- Field by field: the first answer of `==` that is false is the answer, and else that for the last field. -/
def FieldsAt (c : T) (w : World) (y : R V) : List String → S → Prop
  | [], s => y = (.ok (.bool true), s)
  | n :: l, s => Field s "self" c n y fun a => Field s "other" c n y fun b => Compared a b w s y fun r s =>
    (l = [] → y = (.ok r, s)) ∧ (¬l = [] → (r.truth = true → FieldsAt c w y l s) ∧ (¬r.truth = true → y = (.ok r, s)))
def EqAt (fields : List String) (cls : T) (same : Bool) (w : World) (s : S) (y : R V) : Prop := (same = false → y = (.ok (.meth (cs "NotImplemented")), s)) ∧ (¬same = false → FieldsAt cls w y fields s)
theorem fields_iff {c w y} : ∀ l s, FieldsAt c w y l s ↔ y = sameAll c l w s
  | [], _ => Iff.rfl
  | n :: l, s => by
    unfold sameAll; simp only [bind_run, ite_run]
    exact field_iff fun _ => field_iff fun _ => compared_iff fun _ _ => if_iff Iff.rfl (if_iff (fields_iff l _) Iff.rfl)
theorem exampleEq_iff {a b w s y} : EqAt ["source", "want", "lineno", "indent", "options", "exc_msg"] a b w s y ↔ y = exampleEq a b w s := by unfold exampleEq; rw [ite_run]; exact if_iff Iff.rfl (fields_iff _ _)
theorem docTestEq_iff {a b w s y} : EqAt ["examples", "docstring", "globs", "name", "filename", "lineno"] a b w s y ↔ y = docTestEq a b w s := by unfold docTestEq; rw [ite_run]; exact if_iff Iff.rfl (fields_iff _ _)
def fieldsOf (c : T) : List String → M (List V)
  | [] => return []
  | n :: l => do return (← fieldM "self" c n) :: (← fieldsOf c l)
/-- `__hash__` (:523-525): the options are left out. -/
def exampleHash (cls : T) : M V := do call "hash" [V.list (← fieldsOf cls ["source", "want", "lineno", "indent", "exc_msg"])]
def docTestHash (cls : T) : M V := do call "hash" [V.list (← fieldsOf cls ["docstring", "name", "filename", "lineno"])]
def ExampleHashAt (cls : T) (w : World) (s : S) (y : R V) : Prop := Field s "self" cls "source" y fun a => Field s "self" cls "want" y fun b => Field s "self" cls "lineno" y fun c => Field s "self" cls "indent" y fun d =>
  Field s "self" cls "exc_msg" y fun e => y = w.ask "hash" [V.list [a, b, c, d, e]] s
def DocTestHashAt (cls : T) (w : World) (s : S) (y : R V) : Prop := Field s "self" cls "docstring" y fun a => Field s "self" cls "name" y fun b => Field s "self" cls "filename" y fun c => Field s "self" cls "lineno" y fun d =>
  y = w.ask "hash" [V.list [a, b, c, d]] s
theorem exampleHash_iff {c w s y} : ExampleHashAt c w s y ↔ y = exampleHash c w s := by
  unfold exampleHash fieldsOf fieldsOf fieldsOf fieldsOf fieldsOf fieldsOf; simp only [bind_run, then_then, pure_run, then_ok]
  exact field_iff fun _ => field_iff fun _ => field_iff fun _ => field_iff fun _ => field_iff fun _ => Iff.rfl
theorem docTestHash_iff {c w s y} : DocTestHashAt c w s y ↔ y = docTestHash c w s := by
  unfold docTestHash fieldsOf fieldsOf fieldsOf fieldsOf fieldsOf; simp only [bind_run, then_then, pure_run, then_ok]
  exact field_iff fun _ => field_iff fun _ => field_iff fun _ => field_iff fun _ => Iff.rfl

/-! ### DocTest -/
/-- `__init__` (:551-563) -/
def docTestInit (examples globs name filename lineno docstring : V) : M V := do
  if isStr examples = true then raise (builtinX "AssertionError" [] (cs "DocTest no longer accepts str; use DocTestParser instead")) else
  puts [(cs "self.examples", examples), (cs "self.docstring", docstring)]
  set "self.globs" (← call "copy" [globs])
  puts [(cs "self.name", name), (cs "self.filename", filename), (cs "self.lineno", lineno)]
  return .none
def DocTestInitAt (examples globs name filename lineno docstring : V) (w : World) (s : S) (y : R V) : Prop :=
  ((∃ t, examples = .str t) → y = (.error (builtinX "AssertionError" [] (cs "DocTest no longer accepts str; use DocTestParser instead")), s)) ∧
  ((¬∃ t, examples = .str t) → On (w.ask "copy" [globs] (s.put [(cs "self.examples", examples), (cs "self.docstring", docstring)])) y fun g s =>
    y = (.ok .none, s.put [(cs "self.globs", g), (cs "self.name", name), (cs "self.filename", filename), (cs "self.lineno", lineno)]))
theorem docTestInit_iff {a b c d e f w s y} : DocTestInitAt a b c d e f w s y ↔ y = docTestInit a b c d e f w s := by
  unfold docTestInit; rw [ite_run]; unfold DocTestInitAt; rw [← isStr_iff]
  exact if_iff Iff.rfl (on_iff fun _ s => by show _ ↔ y = (.ok .none, (s.put _).put _); rw [put_put]; rfl)
/-- `__repr__` (:565-574); cls is the name of the class. The % with a tuple in the source is compiled as an f-string, so each value becomes text before the next one is read. -/
def docTestRepr (cls : T) : M V := do
  let l ← listM (← fieldM "self" cls "examples")
  let examples := if l.length = 0 then cs "no examples" else if l.length = 1 then cs "1 example" else Bd.num l.length ++ cs " examples"
  let a ← strM (← fieldM "self" cls "name"); let b ← strM (← fieldM "self" cls "filename"); let c ← strM (← fieldM "self" cls "lineno")
  return .str (cs "<" ++ cls ++ cs " " ++ a ++ cs " from " ++ b ++ cs ":" ++ c ++ cs " (" ++ examples ++ cs ")>")
def DocTestReprAt (cls : T) (w : World) (s : S) (y : R V) : Prop := Field s "self" cls "examples" y fun l => IsList l s y fun l =>
  Field s "self" cls "name" y fun a => Str a w s y fun a s => Field s "self" cls "filename" y fun b => Str b w s y fun b s => Field s "self" cls "lineno" y fun c => Str c w s y fun c s =>
    ∃ n, (l.length = 0 → n = cs "no examples") ∧ (l.length = 1 → n = cs "1 example") ∧ (2 ≤ l.length → n = Bd.num l.length ++ cs " examples") ∧
      y = (.ok (.str (cs "<" ++ cls ++ cs " " ++ a ++ cs " from " ++ b ++ cs ":" ++ c ++ cs " (" ++ n ++ cs ")>")), s)
theorem docTestRepr_iff {a w s y} : DocTestReprAt a w s y ↔ y = docTestRepr a w s := by
  unfold docTestRepr; simp only [bind_run]
  refine field_iff fun _ => isList_iff fun l => field_iff fun _ => str_iff fun _ _ => field_iff fun _ => str_iff fun _ _ => field_iff fun _ => str_iff fun _ _ => ?_
  match l with
  | [] => exact ⟨fun ⟨n, h, _, _, q⟩ => by rw [q, h rfl]; rfl, fun h => ⟨_, fun _ => rfl, fun q => (by cases q), fun q => (by simp at q), h⟩⟩
  | [_] => exact ⟨fun ⟨n, _, h, _, q⟩ => by rw [q, h rfl]; rfl, fun h => ⟨_, fun q => (by cases q), fun _ => rfl, fun q => (by simp at q), h⟩⟩
  | _ :: _ :: l => exact ⟨fun ⟨n, _, _, h, q⟩ => by rw [q, h (by simp)]; rfl, fun h => ⟨_, fun q => (by cases q), fun q => (by simp at q), fun _ => rfl, h⟩⟩
def other : V := .meth (cs "other")
/-- `__lt__` (:591-598); isTest: other is a DocTest; cls is the class of both when an attribute is not there. -/
def docTestLt (cls : T) (isTest : Bool) : M V := do
  if isTest = false then return notImpl else
  let a ← fieldM "self" cls "lineno"; let a := if a ≠ .none then a else .int (-1)
  let b ← fieldM "other" cls "lineno"; let b := if b ≠ .none then b else .int (-1)
  let n1 ← fieldM "self" cls "name"; let f1 ← fieldM "self" cls "filename"; let i1 ← call "id" [me]
  let n2 ← fieldM "other" cls "name"; let f2 ← fieldM "other" cls "filename"; let i2 ← call "id" [other]
  tupleLt [(n1, n2), (f1, f2), (a, b), (i1, i2)]
/-- By name, file, line, -1 for None, and identity: the first two that are neither the same object nor equal decide. -/
def DocTestLtAt (cls : T) (isTest : Bool) (w : World) (s : S) (y : R V) : Prop := (isTest = false → y = (.ok (.meth (cs "NotImplemented")), s)) ∧ (¬isTest = false →
  Field s "self" cls "lineno" y fun a => Field s "other" cls "lineno" y fun b => Field s "self" cls "name" y fun n1 => Field s "self" cls "filename" y fun f1 => On (w.ask "id" [me] s) y fun i1 s =>
  Field s "other" cls "name" y fun n2 => Field s "other" cls "filename" y fun f2 => On (w.ask "id" [.meth (cs "other")] s) y fun i2 s =>
    ∀ a' b', (a = .none → a' = .int (-1)) → (a ≠ .none → a' = a) → (b = .none → b' = .int (-1)) → (b ≠ .none → b' = b) → TupleAt w y [(n1, n2), (f1, f2), (a', b'), (i1, i2)] s)
theorem docTestLt_iff {c a w s y} : DocTestLtAt c a w s y ↔ y = docTestLt c a w s := by
  unfold docTestLt; rw [ite_run]
  refine if_iff Iff.rfl ?_
  simp only [bind_run]
  refine field_iff fun a => field_iff fun b => field_iff fun _ => field_iff fun _ => on_iff fun _ _ => field_iff fun _ => field_iff fun _ => on_iff fun _ _ => ?_
  have key : ∀ x x' : V, (x = .none → x' = .int (-1)) → (x ≠ .none → x' = x) → x' = if x ≠ .none then x else .int (-1) := fun x x' h1 h2 => by by_cases q : x = .none <;> simp [q, h1, h2]
  constructor
  · intro l; exact (tuple_iff _ _).1 (l _ _ (fun h => by simp [h]) (fun h => by simp [h]) (fun h => by simp [h]) fun h => by simp [h])
  · intro l a' b' h1 h2 h3 h4; rw [key _ _ h1 h2, key _ _ h3 h4]; exact (tuple_iff _ _).2 l
end PyLean.TextLibs.Pdb.Out.Dt
