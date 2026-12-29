import PyLean.TextLibs.Ut.Raises

/-! Lib/unittest/case.py: the assert methods without a diff (:774-805, 911-958, 1211-1236, 1317-1422, 1459-1558), with their laws. `c` is the name of the class of self. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### How a failure is told -/
/-- `self.fail(self._formatMessage(msg, std))`, the end of a method -/
def failWith (msg : V) (std : T) : M V := do
  let m ← call "self._formatMessage" [msg, .str std]
  let _ ← call "self.fail" [m]
  return .none
/-- `msg = self._formatMessage(msg, std); raise self.failureException(msg)` -/
def raiseWith (c : T) (msg : V) (std : T) : M V := do
  let m ← call "self._formatMessage" [msg, .str std]
  let f ← sf c "failureException"
  raiseV (← callV f [m])
/-- `'%s' % safe_repr(v)` -/
def safe (v : V) : M T := do strM (← call "safe_repr" [v])
def FailWith (msg : V) (std : T) (w : World) (s : S) (y : R V) : Prop := On (w.ask "self._formatMessage" [msg, .str std] s) y fun m s => On (w.ask "self.fail" [m] s) y fun _ s => y = (.ok .none, s)
def RaiseWith (c : T) (msg : V) (std : T) (w : World) (s : S) (y : R V) : Prop := On (w.ask "self._formatMessage" [msg, .str std] s) y fun m s => Self s c "failureException" y fun f => Called f [m] [] w s y fun e s => Raised e s y
def Safe {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : T → S → Prop) : Prop := On (w.ask "safe_repr" [v] s) y fun r s => Str r w s y K
theorem failWith_iff {m t w s y} : FailWith m t w s y ↔ y = failWith m t w s := by unfold failWith FailWith; ut
theorem raiseWith_iff {c m t w s y} : RaiseWith c m t w s y ↔ y = raiseWith c m t w s := by unfold raiseWith RaiseWith; utc
theorem safe_iff {β : Type} {v w s} {y : R β} {K} {k : T → S → R β} (h : ∀ t s, K t s ↔ y = k t s) : Safe v w s y K ↔ y = Then (safe v w s) k := by unfold safe Safe; rw [bind_run, then_then]; exact on_iff fun _ _ => str_iff h
/-- `try: m except c as e` -/
def tryE {α : Type} (m : M α) (c : List String) : M (X ⊕ α) := tryX (do return .inr (← m)) c fun e => return .inl e
theorem tryE_run {α β : Type} {m : M α} {c w s} {k : X ⊕ α → S → R β} : Then (tryE m c w s) k = Else (m w s) c (fun e s => k (.inl e) s) fun a s => k (.inr a) s := by
  unfold tryE; rw [try_run, bind_run]; unfold Else; rcases m w s with ⟨e | _, _⟩
  · simp only [then_error]; split <;> rfl
  · rfl
/-- Whether a value is a tuple; it is written as its members. -/
def isTuple : V → Bool | .nil | .cons _ _ => true | _ => false

/-! ### _formatMessage (:786-805), assertFalse, assertTrue (:774-784) -/
def formatMessage (c : T) (msg std : V) : M V := do
  if (← truthM (← sf c "longMessage")) = false then do if (← truthM msg) = true then return msg else return std
  else if msg = .none then return std
  else tryX (do let a ← strM std; let b ← strM msg; return .str (a ++ (cs " : " ++ b))) ["UnicodeDecodeError"] fun _ => do let a ← safe std; let b ← safe msg; return .str (a ++ (cs " : " ++ b))
/-- The two texts in one, and nothing behind it -/
def Joined (a b : V) (w : World) (s : S) (x : R V) : Prop := Str a w s x fun a s => Str b w s x fun b s => x = (.ok (.str (a ++ (cs " : " ++ b))), s)
def FormatMessageAt (c : T) (msg std : V) (w : World) (s : S) (y : R V) : Prop := Self s c "longMessage" y fun l => Truth l w s y fun l s => (l = false → Truth msg w s y fun b s => (b = true → y = (.ok msg, s)) ∧ (¬b = true → y = (.ok std, s))) ∧ (¬l = false →
  (msg = .none → y = (.ok std, s)) ∧ (¬msg = .none → ∀ x, Joined std msg w s x → Or x ["UnicodeDecodeError"] y (fun _ s => Safe std w s y fun a s => Safe msg w s y fun b s => y = (.ok (.str (a ++ (cs " : " ++ b))), s)) fun r s => y = (.ok r, s)))
theorem formatMessage_iff {c m t w s y} : FormatMessageAt c m t w s y ↔ y = formatMessage c m t w s := by
  unfold formatMessage FormatMessageAt; simp only [bind_run, ite_run, then_then, pure_run, try_run]
  refine self_iff fun _ => truth_iff fun _ s => if_iff (truth_iff fun _ _ => if_iff Iff.rfl Iff.rfl) (if_iff Iff.rfl ?_)
  refine (one_iff (c := (do let a ← strM t; let b ← strM m; return .str (a ++ (cs " : " ++ b)) : M V) w s) fun x => ?_).trans (or_iff (fun _ _ => safe_iff fun _ _ => safe_iff fun _ _ => Iff.rfl) fun _ _ => Iff.rfl)
  unfold Joined; simp only [bind_run, pure_run]; exact str_iff fun _ _ => str_iff fun _ _ => Iff.rfl
def truthLike (want : Bool) (text : String) (c : T) (e msg : V) : M V := do if (← truthM e) = want then return .none else do raiseWith c msg ((← safe e) ++ cs text)
def assertFalseU := truthLike false " is not false"
def assertTrueU := truthLike true " is not true"
def TruthLikeAt (want : Bool) (text : String) (c : T) (e msg : V) (w : World) (s : S) (y : R V) : Prop := Truth e w s y fun b s => (b = want → y = (.ok .none, s)) ∧ (¬b = want → Safe e w s y fun t s => RaiseWith c msg (t ++ cs text) w s y)
theorem truthLike_iff {a t c e m w s y} : TruthLikeAt a t c e m w s y ↔ y = truthLike a t c e m w s := by
  unfold truthLike TruthLikeAt; simp only [bind_run, ite_run, pure_run]; exact truth_iff fun _ _ => if_iff Iff.rfl (safe_iff fun _ _ => raiseWith_iff)

/-! ### Two values and an operator -/
/-- `'%s<mid>%s' % (safe_repr(a), safe_repr(b))`, and the failure with it -/
def failTwo (a b : V) (mid : String) (msg : V) : M V := do let x ← safe a; let z ← safe b; failWith msg (x ++ (cs mid ++ z))
def FailTwo (a b : V) (mid : String) (msg : V) (w : World) (s : S) (y : R V) : Prop := Safe a w s y fun x s => Safe b w s y fun z s => FailWith msg (x ++ (cs mid ++ z)) w s y
theorem failTwo_iff {a b t m w s y} : FailTwo a b t m w s y ↔ y = failTwo a b t m w s := by unfold failTwo FailTwo; simp only [bind_run]; exact safe_iff fun _ _ => safe_iff fun _ _ => failWith_iff
/-- `a in b`: a text in a text is found here; another container is asked. -/
def inM (a b : V) : M Bool := match a, b with
  | .str t, .str u => return decide (t <:+: u)
  | a, .str u => if plain a = true then raise (typeX (cs "'in <string>' requires string as left operand, not " ++ typeName a)) else do truthM (← call "in" [a, .str u])
  | a, b => if plain b = true then raise (typeX (cs "argument of type '" ++ (typeName b ++ cs "' is not a container or iterable"))) else do truthM (← call "in" [a, b])
def AskIn {β : Type} (a b : V) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := On (w.ask "in" [a, b] s) y fun r s => Truth r w s y K
def InAt {β : Type} (a b : V) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := match a, b with
  | .str t, .str u => ((∃ x z, x ++ t ++ z = u) → K true s) ∧ (¬(∃ x z, x ++ t ++ z = u) → K false s)
  | a, .str u => (plain a = true → y = (.error (typeX (cs "'in <string>' requires string as left operand, not " ++ typeName a)), s)) ∧ (¬plain a = true → AskIn a (.str u) w s y K)
  | a, b => (plain b = true → y = (.error (typeX (cs "argument of type '" ++ (typeName b ++ cs "' is not a container or iterable"))), s)) ∧ (¬plain b = true → AskIn a b w s y K)
theorem dec_iff {β : Type} {p : Prop} [Decidable p] {s} {y : R β} {K : Bool → S → Prop} {k : Bool → S → R β} (h : ∀ b s, K b s ↔ y = k b s) : ((p → K true s) ∧ (¬p → K false s)) ↔ y = k (decide p) s := by
  by_cases q : p
  · rw [decide_eq_true q]; exact ⟨fun l => (h _ _).1 (l.1 q), fun l => ⟨fun _ => (h _ _).2 l, fun r => absurd q r⟩⟩
  · rw [decide_eq_false q]; exact ⟨fun l => (h _ _).1 (l.2 q), fun l => ⟨fun r => absurd r q, fun _ => (h _ _).2 l⟩⟩
theorem in_iff {β : Type} {a b w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ b s, K b s ↔ y = k b s) : InAt a b w s y K ↔ y = Then (inM a b w s) k := by
  have ask : ∀ a b, AskIn a b w s y K ↔ y = Then ((do truthM (← call "in" [a, b]) : M Bool) w s) k := fun a b => by rw [bind_run, then_then]; exact on_iff fun _ _ => truth_iff h
  have gen : ∀ (a b : V) (p : Prop) [Decidable p] (e : X), ((p → y = (.error e, s)) ∧ (¬p → AskIn a b w s y K)) ↔ y = Then ((if p then raise e else do truthM (← call "in" [a, b]) : M Bool) w s) k := fun a b p _ e => by
    rw [ite_run, then_ite]; exact if_iff Iff.rfl (ask a b)
  cases b with
  | str u => cases a with
    | str t => exact dec_iff (p := t <:+: u) h
    | _ => exact gen _ _ _ _
  | _ => cases a <;> exact gen _ _ _ _
def inLike (want : Bool) (mid : String) (a b msg : V) : M V := do if (← inM a b) = want then return .none else failTwo a b mid msg
def assertInU := inLike true " not found in "
def assertNotInU := inLike false " unexpectedly found in "
def InLikeAt (want : Bool) (mid : String) (a b msg : V) (w : World) (s : S) (y : R V) : Prop := InAt a b w s y fun r s => (r = want → y = (.ok .none, s)) ∧ (¬r = want → FailTwo a b mid msg w s y)
theorem inLike_iff {n t a b m w s y} : InLikeAt n t a b m w s y ↔ y = inLike n t a b m w s := by unfold inLike InLikeAt; simp only [bind_run, ite_run, pure_run]; exact in_iff fun _ _ => if_iff Iff.rfl failTwo_iff
/-- `a is b` is `same`. -/
def assertIsU (same : Bool) (a b msg : V) : M V := if same = true then return .none else failTwo a b " is not " msg
def assertIsNotU (same : Bool) (a msg : V) : M V := if same = false then return .none else do failWith msg (cs "unexpectedly identical: " ++ (← safe a))
def assertIsNoneU (a msg : V) : M V := if a = .none then return .none else do failWith msg ((← safe a) ++ cs " is not None")
def assertIsNotNoneU (a msg : V) : M V := if a ≠ .none then return .none else failWith msg (cs "unexpectedly None")
def AssertIsAt (same : Bool) (a b msg : V) (w : World) (s : S) (y : R V) : Prop := (same = true → y = (.ok .none, s)) ∧ (¬same = true → FailTwo a b " is not " msg w s y)
def AssertIsNotAt (same : Bool) (a msg : V) (w : World) (s : S) (y : R V) : Prop := (same = false → y = (.ok .none, s)) ∧ (¬same = false → Safe a w s y fun t s => FailWith msg (cs "unexpectedly identical: " ++ t) w s y)
def AssertIsNoneAt (a msg : V) (w : World) (s : S) (y : R V) : Prop := (a = .none → y = (.ok .none, s)) ∧ (¬a = .none → Safe a w s y fun t s => FailWith msg (t ++ cs " is not None") w s y)
def AssertIsNotNoneAt (a msg : V) (w : World) (s : S) (y : R V) : Prop := (a ≠ .none → y = (.ok .none, s)) ∧ (¬a ≠ .none → FailWith msg (cs "unexpectedly None") w s y)
theorem assertIs_iff {n a b m w s y} : AssertIsAt n a b m w s y ↔ y = assertIsU n a b m w s := by unfold assertIsU AssertIsAt; rw [ite_run]; exact if_iff Iff.rfl failTwo_iff
theorem assertIsNot_iff {n a m w s y} : AssertIsNotAt n a m w s y ↔ y = assertIsNotU n a m w s := by unfold assertIsNotU AssertIsNotAt; simp only [ite_run, bind_run]; exact if_iff Iff.rfl (safe_iff fun _ _ => failWith_iff)
theorem assertIsNone_iff {a m w s y} : AssertIsNoneAt a m w s y ↔ y = assertIsNoneU a m w s := by unfold assertIsNoneU AssertIsNoneAt; simp only [ite_run, bind_run]; exact if_iff Iff.rfl (safe_iff fun _ _ => failWith_iff)
theorem assertIsNotNone_iff {a m w s y} : AssertIsNotNoneAt a m w s y ↔ y = assertIsNotNoneU a m w s := by unfold assertIsNotNoneU AssertIsNotNoneAt; simp only [ite_run]; exact if_iff Iff.rfl failWith_iff

/-- What an operator says when the left side is less or greater, or neither -/
def rel (op : String) (lt gt : Bool) : Bool := if op = "<" then lt else if op = "<=" then !gt else if op = ">" then gt else if op = ">=" then !lt else false
def Rel (op : String) (lt gt : Prop) : Prop := (op = "<" ∧ lt) ∨ (op = "<=" ∧ ¬gt) ∨ (op = ">" ∧ gt) ∨ (op = ">=" ∧ ¬lt)
theorem rel_iff {op : String} {p q : Prop} [Decidable p] [Decidable q] : Rel op p q ↔ rel op (decide p) (decide q) = true := by
  unfold Rel rel
  by_cases h1 : op = "<"
  · subst h1; simp
  by_cases h2 : op = "<="
  · subst h2; simp
  by_cases h3 : op = ">"
  · subst h3; simp
  by_cases h4 : op = ">="
  · subst h4; simp
  simp [h1, h2, h3, h4]
def cmpX (op : String) (a b : V) : X := typeX (cs "'" ++ (cs op ++ (cs "' not supported between instances of '" ++ (typeName a ++ (cs "' and '" ++ (typeName b ++ cs "'"))))))
/-- `a <op> b` for one of the four orders -/
def cmpM (op : String) (a b : V) : M V := match numOf a, numOf b, a, b with
  | some i, some j, _, _ => return .bool (rel op (decide (i < j)) (decide (j < i)))
  | _, _, .str t, .str u => return .bool (rel op (decide (t < u)) (decide (u < t)))
  | _, _, a, b => if plain a = true ∧ plain b = true then raise (cmpX op a b) else call op [a, b]
def Cmp {β : Type} (op : String) (a b : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop :=
  (∀ i j, numOf a = some i → numOf b = some j → (Rel op (i < j) (j < i) → K (.bool true) s) ∧ (¬Rel op (i < j) (j < i) → K (.bool false) s)) ∧
  (∀ t u, a = .str t → b = .str u → (Rel op (Before t u) (Before u t) → K (.bool true) s) ∧ (¬Rel op (Before t u) (Before u t) → K (.bool false) s)) ∧
  ((numOf a = none ∨ numOf b = none) → (∀ t u, ¬(a = .str t ∧ b = .str u)) → (plain a = true ∧ plain b = true → y = (.error (cmpX op a b), s)) ∧ (¬(plain a = true ∧ plain b = true) → On (w.ask op [a, b] s) y K))
theorem relK {β : Type} {op : String} {p q : Prop} [Decidable p] [Decidable q] {s} {y : R β} {K : V → S → Prop} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) :
    ((Rel op p q → K (.bool true) s) ∧ (¬Rel op p q → K (.bool false) s)) ↔ y = k (.bool (rel op (decide p) (decide q))) s := by
  rw [rel_iff]; cases rel op (decide p) (decide q) with
  | true => exact ⟨fun l => (h _ _).1 (l.1 rfl), fun l => ⟨fun _ => (h _ _).2 l, fun q => absurd rfl q⟩⟩
  | false => exact ⟨fun l => (h _ _).1 (l.2 (by decide)), fun l => ⟨fun q => (by cases q), fun _ => (h _ _).2 l⟩⟩
theorem cmp_iff {β : Type} {op a b w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Cmp op a b w s y K ↔ y = Then (cmpM op a b w s) k := by
  have other : numOf a = none ∨ numOf b = none → (∀ t u, ¬(a = .str t ∧ b = .str u)) → (Cmp op a b w s y K ↔ y = Then (cmpM op a b w s) k) := fun h1 h2 => by
    have e : cmpM op a b w s = if plain a = true ∧ plain b = true then (.error (cmpX op a b), s) else w.ask op [a, b] s := by
      cases a <;> cases b <;> first
        | exact absurd ⟨rfl, rfl⟩ (h2 _ _)
        | (exfalso; rcases h1 with q | q <;> cases q; done)
        | exact ite_run _ _ w s
    rw [e, then_ite, ← if_iff (c := plain a = true ∧ plain b = true) Iff.rfl (on_iff h)]
    exact ⟨fun l => l.2.2 h1 h2, fun l => ⟨fun i j p q => (by rcases h1 with r | r <;> simp_all), fun t u p q => absurd ⟨p, q⟩ (h2 t u), fun _ _ => l⟩⟩
  cases ha : numOf a with
  | none =>
    by_cases q : ∃ t u, a = .str t ∧ b = .str u
    · obtain ⟨t, u, rfl, rfl⟩ := q
      show _ ↔ y = k (.bool (rel op (decide (t < u)) (decide (u < t)))) s
      rw [← relK h, ← before_iff, ← before_iff]
      exact ⟨fun l => l.2.1 t u rfl rfl, fun l => ⟨fun _ _ q => (by cases q), fun _ _ p q => (by cases p; cases q; exact l), fun _ q => absurd ⟨rfl, rfl⟩ (q t u)⟩⟩
    · exact other (.inl ha) fun t u h => q ⟨t, u, h⟩
  | some i => cases hb : numOf b with
    | none => exact other (.inr hb) fun t u h => by rw [h.1] at ha; cases ha
    | some j =>
      have e : cmpM op a b w s = (.ok (.bool (rel op (decide (i < j)) (decide (j < i)))), s) := by unfold cmpM; rw [ha, hb]; rfl
      rw [e, then_ok, ← relK h]
      exact ⟨fun l => l.1 i j ha hb, fun l => ⟨fun _ _ p q => (by rw [ha] at p; rw [hb] at q; cases p; cases q; exact l), fun t u p _ => (by rw [p] at ha; cases ha), fun q => by rcases q with q | q <;> simp_all⟩⟩
def orderLike (op mid : String) (a b msg : V) : M V := do if (← truthM (← cmpM op a b)) = true then return .none else failTwo a b mid msg
def assertLessU := orderLike "<" " not less than "
def assertLessEqualU := orderLike "<=" " not less than or equal to "
def assertGreaterU := orderLike ">" " not greater than "
def assertGreaterEqualU := orderLike ">=" " not greater than or equal to "
def OrderLikeAt (op mid : String) (a b msg : V) (w : World) (s : S) (y : R V) : Prop := Cmp op a b w s y fun r s => Truth r w s y fun b' s => (b' = true → y = (.ok .none, s)) ∧ (¬b' = true → FailTwo a b mid msg w s y)
theorem orderLike_iff {o t a b m w s y} : OrderLikeAt o t a b m w s y ↔ y = orderLike o t a b m w s := by unfold orderLike OrderLikeAt; simp only [bind_run, ite_run, pure_run]; exact cmp_iff fun _ _ => truth_iff fun _ _ => if_iff Iff.rfl failTwo_iff

/-! ### Equality (:911-958) -/
/-- `a != b` -/
def neM (a b : V) : M V := if plain a = true ∧ plain b = true then return .bool (!sameV a b) else call "!=" [a, b]
def NotSame {β : Type} (a b : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := (plain a = true ∧ plain b = true → (Same a b → K (.bool false) s) ∧ (¬Same a b → K (.bool true) s)) ∧ (¬(plain a = true ∧ plain b = true) → On (w.ask "!=" [a, b] s) y K)
theorem notSame_iff {β : Type} {a b w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : NotSame a b w s y K ↔ y = Then (neM a b w s) k := by
  unfold NotSame neM; rw [ite_run, then_ite]; refine if_iff ?_ (on_iff h)
  rw [same_v, pure_run, then_ok]
  cases sameV a b with
  | true => exact ⟨fun l => (h _ _).1 (l.1 rfl), fun l => ⟨fun _ => (h _ _).2 l, fun q => absurd rfl q⟩⟩
  | false => exact ⟨fun l => (h _ _).1 (l.2 (by decide)), fun l => ⟨fun q => (by cases q), fun _ => (h _ _).2 l⟩⟩
/-- The first pair of l with the key k has the value v; None when there is none. -/
def Found (l : List (V × V)) (k v : V) : Prop := (∃ a r, l = a ++ (k, v) :: r ∧ ∀ x ∈ a, x.1 ≠ k) ∨ ((∀ x ∈ l, x.1 ≠ k) ∧ v = .none)
def found (l : List (V × V)) (k : V) : V := match l with | [] => .none | x :: l => if x.1 = k then x.2 else found l k
theorem found_iff {k v} : ∀ {l}, Found l k v ↔ v = found l k
  | [] => ⟨fun h => h.elim (fun ⟨a, r, q, _⟩ => by cases a <;> cases q) (·.2), fun h => .inr ⟨by simp, h⟩⟩
  | x :: l => by
    unfold found; by_cases q : x.1 = k
    · rw [if_pos q]; exact ⟨fun h => h.elim (fun ⟨a, r, p, g⟩ => by cases a with | nil => cases p; rfl | cons z a => cases p; exact absurd q (g _ (by simp))) fun h => absurd q (h.1 x (by simp)),
        fun h => .inl ⟨[], l, by rw [h, ← q]; rfl, by simp⟩⟩
    · rw [if_neg q, ← found_iff]
      constructor
      · rintro (⟨a, r, p, h⟩ | ⟨h, e⟩)
        · cases a with
          | nil => cases p; exact absurd rfl q
          | cons z a => cases p; exact .inl ⟨a, r, rfl, fun x hx => h x (by simp [hx])⟩
        · exact .inr ⟨fun z hz => h z (by simp [hz]), e⟩
      · rintro (⟨a, r, p, h⟩ | ⟨h, e⟩)
        · exact .inl ⟨x :: a, r, by rw [p]; rfl, fun z hz => (List.mem_cons.1 hz).elim (fun e => e ▸ q) (h z)⟩
        · exact .inr ⟨fun z hz => (List.mem_cons.1 hz).elim (fun e => e ▸ q) (h z), e⟩
/-- The function for two values of one type, if the table has one -/
def asserterOf (f : V) : M V := if f = .none then return cls "_baseAssertEqual" else match f with | .str n => call "getattr" [me, .str n] | f => return f
def getEqualityFunc (c : T) (a b : V) : M V := do
  let t ← call "type" [a]
  let u ← call "type" [b]
  if t = u then do
    let d ← sf c "_type_equality_funcs"
    let k ← call "type" [a]
    match d with
      | .dict l => asserterOf (found (pairsOf l) k)
      | _ => raise badShape
  else return cls "_baseAssertEqual"
def IsDict {β : Type} (d : V) (s : S) (y : R β) (K : V → Prop) : Prop := match d with | .dict l => K l | _ => y = (.error badShape, s)
def AsserterOf (f : V) (w : World) (s : S) (y : R V) : Prop := (f = .none → y = (.ok (.meth (cs "_baseAssertEqual")), s)) ∧ (¬f = .none → (∀ n, f = .str n → y = w.ask "getattr" [.meth (cs "self"), .str n] s) ∧ ((∀ n, f ≠ .str n) → y = (.ok f, s)))
theorem asserterOf_iff {f w s y} : AsserterOf f w s y ↔ y = asserterOf f w s := by
  unfold AsserterOf asserterOf; rw [ite_run]; refine if_iff Iff.rfl ?_
  cases f with
  | str n => exact ⟨fun l => l.1 n rfl, fun l => ⟨fun _ q => (by cases q; exact l), fun q => absurd rfl (q n)⟩⟩
  | _ => exact ⟨fun l => l.2 fun _ q => (by cases q), fun l => ⟨fun _ q => (by cases q), fun _ => l⟩⟩
def GetEqualityFuncAt (c : T) (a b : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "type" [a] s) y fun t s => On (w.ask "type" [b] s) y fun u s => (t = u → Self s c "_type_equality_funcs" y fun d => On (w.ask "type" [a] s) y fun k s =>
  IsDict d s y fun l => ∀ f, Found (pairsOf l) k f → AsserterOf f w s y) ∧ (¬t = u → y = (.ok (.meth (cs "_baseAssertEqual")), s))
theorem getEqualityFunc_iff {c a b w s y} : GetEqualityFuncAt c a b w s y ↔ y = getEqualityFunc c a b w s := by
  unfold getEqualityFunc GetEqualityFuncAt; simp only [bind_run, ite_run, pure_run, ask_run]
  refine on_iff fun _ _ => on_iff fun _ _ => if_iff (self_iff fun d => on_iff fun k s => ?_) Iff.rfl
  cases d with
  | dict l => exact (one_iff fun _ => found_iff).trans asserterOf_iff
  | _ => exact Iff.rfl
/-- `'%s != %s' % _common_shorten_repr(a, b)`: the function gives two texts. -/
def shortened (a b : V) : M T := do
  let (x, z) ← pair (← call "_common_shorten_repr" [a, b])
  let x ← strM x; let z ← strM z
  return x ++ (cs " != " ++ z)
def IsPair {β : Type} (v : V) (s : S) (y : R β) (K : V → V → Prop) : Prop := match v with | .cons a (.cons b .nil) => K a b | _ => y = (.error badShape, s)
theorem isPair_iff {β : Type} {v s w} {y : R β} {K} {k : V × V → S → R β} (h : ∀ a b, K a b ↔ y = k (a, b) s) : IsPair v s y K ↔ y = Then (pair v w s) k := by
  cases v with
  | cons a t => cases t with
    | cons b u => cases u with | nil => exact h _ _ | _ => exact Iff.rfl
    | _ => exact Iff.rfl
  | _ => exact Iff.rfl
def Shortened {β : Type} (a b : V) (w : World) (s : S) (y : R β) (K : T → S → Prop) : Prop := On (w.ask "_common_shorten_repr" [a, b] s) y fun r s => IsPair r s y fun x z => Str x w s y fun x s => Str z w s y fun z s => K (x ++ (cs " != " ++ z)) s
theorem shortened_iff {β : Type} {a b w s} {y : R β} {K} {k : T → S → R β} (h : ∀ t s, K t s ↔ y = k t s) : Shortened a b w s y K ↔ y = Then (shortened a b w s) k := by
  unfold Shortened shortened; simp only [bind_run, then_then, pure_run, then_ok, ask_run]; exact on_iff fun _ _ => isPair_iff fun _ _ => str_iff fun _ _ => str_iff fun _ _ => h _ _
def baseAssertEqual (c : T) (a b msg : V) : M V := do if (← truthM (← eqM a b)) = true then return .none else do raiseWith c msg (← shortened a b)
def BaseAssertEqualAt (c : T) (a b msg : V) (w : World) (s : S) (y : R V) : Prop := Compared a b w s y fun r s => Truth r w s y fun t s => (t = true → y = (.ok .none, s)) ∧ (¬t = true → Shortened a b w s y fun t s => RaiseWith c msg t w s y)
theorem baseAssertEqual_iff {c a b m w s y} : BaseAssertEqualAt c a b m w s y ↔ y = baseAssertEqual c a b m w s := by
  unfold baseAssertEqual BaseAssertEqualAt; simp only [bind_run, ite_run, pure_run]; exact compared_iff fun _ _ => truth_iff fun _ _ => if_iff Iff.rfl (shortened_iff fun _ _ => raiseWith_iff)
def assertEqualU (a b msg : V) : M V := do
  let f ← call "self._getAssertEqualityFunc" [a, b]
  let _ ← callV f [a, b] [(cs "msg", msg)]
  return .none
def AssertEqualAt (a b msg : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "self._getAssertEqualityFunc" [a, b] s) y fun f s => Called f [a, b] [(cs "msg", msg)] w s y fun _ s => y = (.ok .none, s)
theorem assertEqual_iff {a b m w s y} : AssertEqualAt a b m w s y ↔ y = assertEqualU a b m w s := by unfold assertEqualU AssertEqualAt; ut
def assertNotEqualU (c : T) (a b msg : V) : M V := do
  if (← truthM (← neM a b)) = true then return .none
  else do let x ← safe a; let z ← safe b; raiseWith c msg (x ++ (cs " == " ++ z))
def AssertNotEqualAt (c : T) (a b msg : V) (w : World) (s : S) (y : R V) : Prop := NotSame a b w s y fun r s => Truth r w s y fun t s => (t = true → y = (.ok .none, s)) ∧ (¬t = true → Safe a w s y fun x s => Safe b w s y fun z s => RaiseWith c msg (x ++ (cs " == " ++ z)) w s y)
theorem assertNotEqual_iff {c a b m w s y} : AssertNotEqualAt c a b m w s y ↔ y = assertNotEqualU c a b m w s := by
  unfold assertNotEqualU AssertNotEqualAt; simp only [bind_run, ite_run, pure_run]; exact notSame_iff fun _ _ => truth_iff fun _ _ => if_iff Iff.rfl (safe_iff fun _ _ => safe_iff fun _ _ => raiseWith_iff)
end PyLean.TextLibs.Pdb.Out.Dt.Ut
