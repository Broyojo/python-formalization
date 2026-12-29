import PyLean.UnicodeObj.TextCase
import PyLean.TextLibs.Ut.Asserts2

/-! Lib/unittest/case.py: assertAlmostEqual, assertNotAlmostEqual and the assert methods with a diff (:960-1209, 1238-1315), with their laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- A step in a try statement: At says what the step gives; H is for an exception of the classes c, K for its answer. -/
def TryStep {α β : Type} (At : R α → (α → S → Prop) → Prop) (c : List String) (y : R β) (H : X → S → Prop) (K : α → S → Prop) : Prop := ∀ x, At x (fun a s => x = (.ok a, s)) → Or x c y H K
theorem tryStep_iff {α β : Type} {m : M α} {At : R α → (α → S → Prop) → Prop} {w s c} {y : R β} {H K} {g : X → S → R β} {k : α → S → R β} (hm : ∀ (x : R α) (K : α → S → Prop) (k : α → S → R α), (∀ a s, K a s ↔ x = k a s) → (At x K ↔ x = Then (m w s) k))
    (h1 : ∀ e s, H e s ↔ y = g e s) (h : ∀ a s, K a s ↔ y = k a s) : TryStep At c y H K ↔ y = Else (m w s) c g k :=
  (one_iff fun x => by rw [hm x _ (fun a s => (.ok a, s)) fun _ _ => Iff.rfl, then_pure]).trans (or_iff h1 h)

/-! ### assertAlmostEqual, assertNotAlmostEqual (:960-1038) -/
def minusX (a b : V) : X := typeX (cs "unsupported operand type(s) for -: '" ++ (typeName a ++ (cs "' and '" ++ (typeName b ++ cs "'"))))
def absX (a : V) : X := typeX (cs "bad operand type for abs(): '" ++ (typeName a ++ cs "'"))
/-- `a - b` -/
def minusM (a b : V) : M V := match numOf a, numOf b with
  | some i, some j => return .int (i - j)
  | _, _ => if plain a = true ∧ plain b = true then raise (minusX a b) else call "-" [a, b]
def absM (a : V) : M V := match numOf a with
  | some i => return .int (if i < 0 then -i else i)
  | none => if plain a = true then raise (absX a) else call "abs" [a]
/-- `round(d, p)`: an int with p >= 0 stays as it is; everything else is asked. -/
def roundM (d p : V) : M V := match numOf d, numOf p with
  | some i, some j => if 0 ≤ j then return .int i else call "round" [d, p]
  | _, _ => call "round" [d, p]
def Minus {β : Type} (a b : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := (∀ i j, numOf a = some i → numOf b = some j → K (.int (i - j)) s) ∧
  (numOf a = none ∨ numOf b = none → (plain a = true ∧ plain b = true → y = (.error (minusX a b), s)) ∧ (¬(plain a = true ∧ plain b = true) → On (w.ask "-" [a, b] s) y K))
def Abs {β : Type} (a : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := (∀ i, numOf a = some i → (i < 0 → K (.int (-i)) s) ∧ (¬i < 0 → K (.int i) s)) ∧
  (numOf a = none → (plain a = true → y = (.error (absX a), s)) ∧ (¬plain a = true → On (w.ask "abs" [a] s) y K))
def Round {β : Type} (d p : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := (∀ i j, numOf d = some i → numOf p = some j → (0 ≤ j → K (.int i) s) ∧ (¬0 ≤ j → On (w.ask "round" [d, p] s) y K)) ∧ (numOf d = none ∨ numOf p = none → On (w.ask "round" [d, p] s) y K)
theorem minus_iff {β : Type} {a b w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Minus a b w s y K ↔ y = Then (minusM a b w s) k := by
  have o : ((plain a = true ∧ plain b = true → y = (.error (minusX a b), s)) ∧ (¬(plain a = true ∧ plain b = true) → On (w.ask "-" [a, b] s) y K)) ↔ y = Then ((if plain a = true ∧ plain b = true then raise (minusX a b) else call "-" [a, b] : M V) w s) k := by
    rw [ite_run, then_ite]; exact if_iff Iff.rfl (on_iff h)
  unfold Minus minusM; cases numOf a with
  | none => exact ⟨fun l => o.1 (l.2 (.inl rfl)), fun l => ⟨fun _ _ q => (by cases q), fun _ => o.2 l⟩⟩
  | some i => cases numOf b with
    | none => exact ⟨fun l => o.1 (l.2 (.inr rfl)), fun l => ⟨fun _ _ _ q => (by cases q), fun _ => o.2 l⟩⟩
    | some j => exact ⟨fun l => (h _ _).1 (l.1 _ _ rfl rfl), fun l => ⟨fun _ _ p q => (by cases p; cases q; exact (h _ _).2 l), fun q => (by rcases q with q | q <;> cases q)⟩⟩
theorem abs_iff {β : Type} {a w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Abs a w s y K ↔ y = Then (absM a w s) k := by
  have o : ((plain a = true → y = (.error (absX a), s)) ∧ (¬plain a = true → On (w.ask "abs" [a] s) y K)) ↔ y = Then ((if plain a = true then raise (absX a) else call "abs" [a] : M V) w s) k := by rw [ite_run, then_ite]; exact if_iff Iff.rfl (on_iff h)
  unfold Abs absM; cases numOf a with
  | none => exact ⟨fun l => o.1 (l.2 rfl), fun l => ⟨fun _ q => (by cases q), fun _ => o.2 l⟩⟩
  | some i =>
    show _ ↔ y = k (.int (if i < 0 then -i else i)) s
    have : k (.int (if i < 0 then -i else i)) s = if i < 0 then k (.int (-i)) s else k (.int i) s := by split <;> rfl
    rw [this, ← if_iff (c := i < 0) (h _ _) (h _ _)]; exact ⟨fun l => l.1 _ rfl, fun l => ⟨fun _ q => (by cases q; exact l), fun q => by cases q⟩⟩
theorem round_iff {β : Type} {a b w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Round a b w s y K ↔ y = Then (roundM a b w s) k := by
  unfold Round roundM; cases numOf a with
  | none => exact ⟨fun l => (on_iff h).1 (l.2 (.inl rfl)), fun l => ⟨fun _ _ q => (by cases q), fun _ => (on_iff h).2 l⟩⟩
  | some i => cases numOf b with
    | none => exact ⟨fun l => (on_iff h).1 (l.2 (.inr rfl)), fun l => ⟨fun _ _ _ q => (by cases q), fun _ => (on_iff h).2 l⟩⟩
    | some j =>
      have o : ((0 ≤ j → K (.int i) s) ∧ (¬0 ≤ j → On (w.ask "round" [a, b] s) y K)) ↔ y = Then ((if 0 ≤ j then return .int i else call "round" [a, b] : M V) w s) k := by rw [ite_run, then_ite]; exact if_iff (h _ _) (on_iff h)
      exact ⟨fun l => o.1 (l.1 _ _ rfl rfl), fun l => ⟨fun _ _ p q => (by cases p; cases q; exact o.2 l), fun q => (by rcases q with q | q <;> cases q)⟩⟩
def bothX : X := typeX (cs "specify delta or places not both")
/-- The failure for a delta; op is ' != ' or ' == '. -/
def deltaFail (c : T) (op : String) (a b delta d msg : V) : M V := do
  let x ← safe a; let z ← safe b; let e ← safe delta; let f ← safe d
  raiseWith c msg (x ++ (cs op ++ (z ++ (cs " within " ++ (e ++ (cs " delta (" ++ (f ++ cs " difference)")))))))
def DeltaFail (c : T) (op : String) (a b delta d msg : V) (w : World) (s : S) (y : R V) : Prop := Safe a w s y fun x s => Safe b w s y fun z s => Safe delta w s y fun e s => Safe d w s y fun f s =>
  RaiseWith c msg (x ++ (cs op ++ (z ++ (cs " within " ++ (e ++ (cs " delta (" ++ (f ++ cs " difference)"))))))) w s y
theorem deltaFail_iff {c o a b e d m w s y} : DeltaFail c o a b e d m w s y ↔ y = deltaFail c o a b e d m w s := by
  unfold DeltaFail deltaFail; simp only [bind_run]; exact safe_iff fun _ _ => safe_iff fun _ _ => safe_iff fun _ _ => safe_iff fun _ _ => raiseWith_iff
def seven (p : V) : V := if p = .none then .int 7 else p
def almostEqual (c : T) (a b places delta msg : V) : M V := do
  if (← truthM (← eqM a b)) = true then return .none
  else if delta ≠ .none ∧ places ≠ .none then raise bothX
  else do
    let d ← absM (← minusM a b)
    if delta ≠ .none then do if (← truthM (← cmpM "<=" d delta)) = true then return .none else deltaFail c " != " a b delta d msg
    else do
      if (← truthM (← eqM (← roundM d (seven places)) (.int 0))) = true then return .none
      else do
        let x ← safe a; let z ← safe b; let p ← reprM (seven places); let f ← safe d
        raiseWith c msg (x ++ (cs " != " ++ (z ++ (cs " within " ++ (p ++ (cs " places (" ++ (f ++ cs " difference)")))))))
/-- p is the number of places: 7 for None. -/
def Seven (p q : V) : Prop := (p = .none → q = .int 7) ∧ (p ≠ .none → q = p)
theorem seven_iff {p q} : Seven p q ↔ q = seven p := by unfold Seven seven; by_cases h : p = .none <;> simp [h]
def AlmostEqualAt (c : T) (a b places delta msg : V) (w : World) (s : S) (y : R V) : Prop := Compared a b w s y fun r s => Truth r w s y fun r s => (r = true → y = (.ok .none, s)) ∧ (¬r = true →
  (delta ≠ .none ∧ places ≠ .none → y = (.error bothX, s)) ∧ (¬(delta ≠ .none ∧ places ≠ .none) → Minus a b w s y fun d s => Abs d w s y fun d s =>
    (delta ≠ .none → Cmp "<=" d delta w s y fun r s => Truth r w s y fun r s => (r = true → y = (.ok .none, s)) ∧ (¬r = true → DeltaFail c " != " a b delta d msg w s y)) ∧
    (¬delta ≠ .none → ∀ q, Seven places q → Round d q w s y fun r s => Compared r (.int 0) w s y fun r s => Truth r w s y fun r s => (r = true → y = (.ok .none, s)) ∧ (¬r = true →
      Safe a w s y fun x s => Safe b w s y fun z s => Repr q w s y fun p s => Safe d w s y fun f s => RaiseWith c msg (x ++ (cs " != " ++ (z ++ (cs " within " ++ (p ++ (cs " places (" ++ (f ++ cs " difference)"))))))) w s y))))
theorem almostEqual_iff {c a b p e m w s y} : AlmostEqualAt c a b p e m w s y ↔ y = almostEqual c a b p e m w s := by
  unfold AlmostEqualAt almostEqual; simp only [bind_run, ite_run, pure_run, raise_run, then_then]
  refine compared_iff fun _ _ => truth_iff fun _ _ => if_iff Iff.rfl (if_iff Iff.rfl (minus_iff fun _ _ => abs_iff fun _ _ => if_iff (cmp_iff fun _ _ => truth_iff fun _ _ => if_iff Iff.rfl deltaFail_iff) ((one_iff fun _ => seven_iff).trans ?_)))
  exact round_iff fun _ _ => compared_iff fun _ _ => truth_iff fun _ _ => if_iff Iff.rfl (safe_iff fun _ _ => safe_iff fun _ _ => repr_iff fun _ _ => safe_iff fun _ _ => raiseWith_iff)
def notAlmostEqual (c : T) (a b places delta msg : V) : M V := do
  if delta ≠ .none ∧ places ≠ .none then raise bothX
  else do
    let d ← absM (← minusM a b)
    if delta ≠ .none then do
      if (← truthM (← eqM a b)) = true then deltaFail c " == " a b delta d msg
      else if (← truthM (← cmpM ">" d delta)) = true then return .none else deltaFail c " == " a b delta d msg
    else do
      let fail := do
        let x ← safe a; let z ← safe b; let p ← reprM (seven places)
        raiseWith c msg (x ++ (cs " == " ++ (z ++ (cs " within " ++ (p ++ cs " places")))))
      if (← truthM (← eqM a b)) = true then fail
      else if (← truthM (← neM (← roundM d (seven places)) (.int 0))) = true then return .none else fail
def NotAlmostEqualAt (c : T) (a b places delta msg : V) (w : World) (s : S) (y : R V) : Prop :=
  (delta ≠ .none ∧ places ≠ .none → y = (.error bothX, s)) ∧ (¬(delta ≠ .none ∧ places ≠ .none) → Minus a b w s y fun d s => Abs d w s y fun d s =>
    (delta ≠ .none → Compared a b w s y fun r s => Truth r w s y fun r s => (r = true → DeltaFail c " == " a b delta d msg w s y) ∧ (¬r = true → Cmp ">" d delta w s y fun r s => Truth r w s y fun r s => (r = true → y = (.ok .none, s)) ∧ (¬r = true → DeltaFail c " == " a b delta d msg w s y))) ∧
    (¬delta ≠ .none → ∀ q, Seven places q →
      let Fail (s : S) : Prop := Safe a w s y fun x s => Safe b w s y fun z s => Repr q w s y fun p s => RaiseWith c msg (x ++ (cs " == " ++ (z ++ (cs " within " ++ (p ++ cs " places"))))) w s y
      Compared a b w s y fun r s => Truth r w s y fun r s => (r = true → Fail s) ∧ (¬r = true → Round d q w s y fun r s => NotSame r (.int 0) w s y fun r s => Truth r w s y fun r s => (r = true → y = (.ok .none, s)) ∧ (¬r = true → Fail s))))
theorem notAlmostEqual_iff {c a b p e m w s y} : NotAlmostEqualAt c a b p e m w s y ↔ y = notAlmostEqual c a b p e m w s := by
  unfold NotAlmostEqualAt notAlmostEqual; simp only [bind_run, ite_run, pure_run, raise_run, then_then]
  refine if_iff Iff.rfl (minus_iff fun _ _ => abs_iff fun _ _ => if_iff (compared_iff fun _ _ => truth_iff fun _ _ => if_iff deltaFail_iff (cmp_iff fun _ _ => truth_iff fun _ _ => if_iff Iff.rfl deltaFail_iff)) ((one_iff fun _ => seven_iff).trans ?_))
  have f : ∀ s, (Safe a w s y fun x s => Safe b w s y fun z s => Repr (seven p) w s y fun p s => RaiseWith c m (x ++ (cs " == " ++ (z ++ (cs " within " ++ (p ++ cs " places"))))) w s y) ↔ _ := fun s => safe_iff fun _ _ => safe_iff fun _ _ => repr_iff fun _ _ => raiseWith_iff
  exact compared_iff fun _ _ => truth_iff fun _ _ => if_iff (f _) (round_iff fun _ _ => notSame_iff fun _ _ => truth_iff fun _ _ => if_iff Iff.rfl (f _))

/-! ### _truncateMessage (:1139-1143), and the end of the methods with a diff -/
def truncateMessage (c : T) (m d : T) : M V := do
  let x ← sf c "maxDiff"
  if x = .none then return .str (m ++ d)
  else if (← truthM (← cmpM "<=" (.int d.length) x)) = true then return .str (m ++ d)
  else return .str (m ++ (cs "\nDiff is " ++ (Bd.num d.length ++ cs " characters long. Set self.maxDiff to None to see it.")))
def TruncateMessageAt (c : T) (m d : T) (w : World) (s : S) (y : R V) : Prop := Self s c "maxDiff" y fun x => (x = .none → y = (.ok (.str (m ++ d)), s)) ∧ (¬x = .none → Cmp "<=" (.int d.length) x w s y fun r s => Truth r w s y fun r s =>
  (r = true → y = (.ok (.str (m ++ d)), s)) ∧ (¬r = true → y = (.ok (.str (m ++ (cs "\nDiff is " ++ (Bd.num d.length ++ cs " characters long. Set self.maxDiff to None to see it.")))), s)))
theorem truncateMessage_iff {c m d w s y} : TruncateMessageAt c m d w s y ↔ y = truncateMessage c m d w s := by
  unfold truncateMessage TruncateMessageAt; simp only [bind_run, ite_run, pure_run]; exact self_iff fun _ => if_iff Iff.rfl (cmp_iff fun _ _ => truth_iff fun _ _ => if_iff Iff.rfl Iff.rfl)
/-- `self.fail(self._formatMessage(msg, self._truncateMessage(std, diff)))` -/
def cutFail (msg : V) (std diff : T) : M V := do
  let m ← call "self._truncateMessage" [.str std, .str diff]
  let m ← call "self._formatMessage" [msg, m]
  let _ ← call "self.fail" [m]
  return .none
def CutFail (msg : V) (std diff : T) (w : World) (s : S) (y : R V) : Prop := On (w.ask "self._truncateMessage" [.str std, .str diff] s) y fun m s => On (w.ask "self._formatMessage" [msg, m] s) y fun m s => On (w.ask "self.fail" [m] s) y fun _ s => y = (.ok .none, s)
theorem cutFail_iff {m a b w s y} : CutFail m a b w s y ↔ y = cutFail m a b w s := by unfold cutFail CutFail; ut
/-- `v.splitlines()` for the text that pformat gives -/
def rows (v : V) : M V := match v with | .str t => return V.list ((StrSearch.strSplitlines t false).map .str) | _ => raise badShape
def Rows {β : Type} (v : V) (s : S) (y : R β) (K : V → Prop) : Prop := match v with | .str t => K (V.list ((StrSearch.strSplitlines t false).map .str)) | _ => y = (.error badShape, s)
theorem rows_iff {β : Type} {v s w} {y : R β} {K} {k : V → S → R β} (h : ∀ v, K v ↔ y = k v s) : Rows v s y K ↔ y = Then (rows v w s) k := by cases v <;> first | exact h _ | exact Iff.rfl
/-- `'\n' + '\n'.join(difflib.ndiff(pprint.pformat(a).splitlines(), pprint.pformat(b).splitlines()))` -/
def prettyDiff (a b : V) : M T := do
  let x ← rows (← call "pprint.pformat" [a])
  let z ← rows (← call "pprint.pformat" [b])
  let l ← textsM (← call "difflib.ndiff" [x, z])
  return cs "\n" ++ joinT (cs "\n") l
def PrettyDiff {β : Type} (a b : V) (w : World) (s : S) (y : R β) (K : T → S → Prop) : Prop := On (w.ask "pprint.pformat" [a] s) y fun x s => Rows x s y fun x => On (w.ask "pprint.pformat" [b] s) y fun z s => Rows z s y fun z =>
  On (w.ask "difflib.ndiff" [x, z] s) y fun l s => IsTexts l s y fun l => ∀ r, Between (cs "\n") l r → K (cs "\n" ++ r) s
theorem prettyDiff_iff {β : Type} {a b w s} {y : R β} {K} {k : T → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : PrettyDiff a b w s y K ↔ y = Then (prettyDiff a b w s) k := by
  unfold PrettyDiff prettyDiff; simp only [bind_run, then_then, pure_run, then_ok, ask_run]
  exact on_iff fun _ _ => rows_iff fun _ => on_iff fun _ _ => rows_iff fun _ => on_iff fun _ _ => isTexts_iff fun _ => (one_iff fun _ => between_iff).trans (h _ _)
/-- The two texts of `_common_shorten_repr(a, b)` -/
def twoM (a b : V) : M (T × T) := do
  let (x, z) ← pair (← call "_common_shorten_repr" [a, b])
  let x ← strM x; let z ← strM z
  return (x, z)
def Two {β : Type} (a b : V) (w : World) (s : S) (y : R β) (K : T → T → S → Prop) : Prop := On (w.ask "_common_shorten_repr" [a, b] s) y fun r s => IsPair r s y fun x z => Str x w s y fun x s => Str z w s y fun z s => K x z s
theorem pair2_iff {β : Type} {a b w s} {y : R β} {K} {k : T × T → S → R β} (h : ∀ t u s, K t u s ↔ y = k (t, u) s) : Two a b w s y K ↔ y = Then (twoM a b w s) k := by
  unfold Two twoM; simp only [bind_run, then_then, pure_run, then_ok, ask_run]; exact on_iff fun _ _ => isPair_iff fun _ _ => str_iff fun _ _ => str_iff fun _ _ => h _ _ _

/-! ### assertSequenceEqual (:1040-1137) -/
def lenErr : List String := ["TypeError", "NotImplementedError"]
def itemErr : List String := ["TypeError", "IndexError", "NotImplementedError"]
def sizeOf : V → Option Int | .str t => some t.length | v => (v.members).map fun l => l.length
def lenX (v : V) : X := typeX (cs "object of type '" ++ (typeName v ++ cs "' has no len()"))
def anInt (v : V) : M Int := match v with | .int i => return i | _ => raise badShape
def AnInt {β : Type} (v : V) (s : S) (y : R β) (K : Int → Prop) : Prop := match v with | .int i => K i | _ => y = (.error badShape, s)
theorem anInt_iff {β : Type} {v s w} {y : R β} {K} {k : Int → S → R β} (h : ∀ v, K v ↔ y = k v s) : AnInt v s y K ↔ y = Then (anInt v w s) k := by cases v <;> first | exact h _ | exact Iff.rfl
/-- `len(v)` -/
def lenM (v : V) : M Int := match sizeOf v with
  | some n => return n
  | none => if plain v = true then raise (lenX v) else do anInt (← call "len" [v])
def Len {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : Int → S → Prop) : Prop := (∀ n, sizeOf v = some n → K n s) ∧ (sizeOf v = none → (plain v = true → y = (.error (lenX v), s)) ∧ (¬plain v = true → On (w.ask "len" [v] s) y fun n s => AnInt n s y fun n => K n s))
theorem len_iff {β : Type} {v w s} {y : R β} {K} {k : Int → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Len v w s y K ↔ y = Then (lenM v w s) k := by
  have o : ((plain v = true → y = (.error (lenX v), s)) ∧ (¬plain v = true → On (w.ask "len" [v] s) y fun n s => AnInt n s y fun n => K n s)) ↔ y = Then ((if plain v = true then raise (lenX v) else do anInt (← call "len" [v]) : M Int) w s) k := by
    rw [ite_run, then_ite, bind_run, then_then]; exact if_iff Iff.rfl (on_iff fun _ _ => anInt_iff fun _ => h _ _)
  unfold Len lenM; cases sizeOf v with
  | some n => exact ⟨fun l => (h _ _).1 (l.1 _ rfl), fun l => ⟨fun _ q => (by cases q; exact (h _ _).2 l), fun q => by cases q⟩⟩
  | none => exact ⟨fun l => o.1 (l.2 rfl), fun l => ⟨fun _ q => (by cases q), fun _ => o.2 l⟩⟩
def rangeX : X := builtinX "IndexError" ["LookupError"] (cs "index out of range")
/-- `v[i]`, 0 <= i -/
def itemM (v : V) (i : Nat) : M V := match itemsOf v with
  | some l => match l[i]? with | some x => return x | none => raise rangeX
  | none => call "[]" [v, .int i]
where itemsOf : V → Option (List V) | .str t => some (t.map fun c => .str [c]) | v => v.members
def Item {β : Type} (v : V) (i : Nat) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop :=
  (∀ l, itemM.itemsOf v = some l → (∀ a x r, l = a ++ x :: r → a.length = i → K x s) ∧ (l.length ≤ i → y = (.error rangeX, s))) ∧ (itemM.itemsOf v = none → On (w.ask "[]" [v, .int i] s) y K)
theorem item_iff {β : Type} {v i w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Item v i w s y K ↔ y = Then (itemM v i w s) k := by
  unfold Item itemM; cases itemM.itemsOf v with
  | none => exact ⟨fun l => (on_iff h).1 (l.2 rfl), fun l => ⟨fun _ q => (by cases q), fun _ => (on_iff h).2 l⟩⟩
  | some l =>
    dsimp only; cases q : l[i]? with
    | none =>
      have := List.getElem?_eq_none_iff.1 q
      exact ⟨fun p => (p.1 l rfl).2 this, fun p => ⟨fun _ e => (by cases e; exact ⟨fun a x r e1 e2 => (by subst e1; simp at this; omega), fun _ => p⟩), fun e => by cases e⟩⟩
    | some x =>
      obtain ⟨hi, hx⟩ := List.getElem?_eq_some_iff.1 q
      constructor
      · intro p; refine (h _ _).1 ((p.1 l rfl).1 (l.take i) x (l.drop (i + 1)) ?_ (by rw [List.length_take]; omega))
        rw [← hx, List.getElem_cons_drop, List.take_append_drop]
      · intro p; refine ⟨fun _ e => (by cases e; exact ⟨fun a z r e1 e2 => (by subst e1; subst e2; simp at hx; subst hx; exact (h _ _).2 p), fun e => by omega⟩), fun e => by cases e⟩
def notItem (i : Int) (word name : T) : T := cs "nable to index element " ++ (Bd.num i ++ (cs " of " ++ (word ++ (cs " " ++ (name ++ cs "\n")))))
/-- The loop over k places from i on: what is added at a `break`, or none when it goes to its end -/
def elemsM (a b : V) (name : T) : Nat → Nat → M (Option T)
  | 0, _ => return none
  | k + 1, i => do
    match ← tryE (itemM a i) itemErr with
    | .inl _ => return some (cs "\nU" ++ notItem i (cs "first") name)
    | .inr x => match ← tryE (itemM b i) itemErr with
      | .inl _ => return some (cs "\nU" ++ notItem i (cs "second") name)
      | .inr z => do
        if (← truthM (← neM x z)) = true then do
          let (t, u) ← twoM x z
          return some (cs "\nFirst differing element " ++ (Bd.num i ++ (cs ":\n" ++ (t ++ (cs "\n" ++ (u ++ cs "\n"))))))
        else elemsM a b name k (i + 1)
def Elems {β : Type} (a b : V) (name : T) (w : World) (y : R β) (B : T → S → Prop) (E : S → Prop) : Nat → Nat → S → Prop
  | 0, _, s => E s
  | k + 1, i, s => TryStep (Item a i w s) itemErr y (fun _ s => B (cs "\nU" ++ notItem i (cs "first") name) s) fun x s => TryStep (Item b i w s) itemErr y (fun _ s => B (cs "\nU" ++ notItem i (cs "second") name) s) fun z s =>
    NotSame x z w s y fun r s => Truth r w s y fun r s => (r = true → Two x z w s y fun t u s => B (cs "\nFirst differing element " ++ (Bd.num i ++ (cs ":\n" ++ (t ++ (cs "\n" ++ (u ++ cs "\n")))))) s) ∧ (¬r = true → Elems a b name w y B E k (i + 1) s)
theorem elems_iff {β : Type} {a b name w} {y : R β} {B E} {k : Option T → S → R β} (hb : ∀ t s, B t s ↔ y = k (some t) s) (he : ∀ s, E s ↔ y = k none s) : ∀ n i s, Elems a b name w y B E n i s ↔ y = Then (elemsM a b name n i w s) k
  | 0, _, _ => he _
  | n + 1, i, s => by
    unfold Elems elemsM; rw [bind_run, then_then, tryE_run]
    refine tryStep_iff (fun _ _ _ h => item_iff h) (fun _ _ => hb _ _) fun x s => ?_
    dsimp only; rw [bind_run, then_then, tryE_run]
    refine tryStep_iff (fun _ _ _ h => item_iff h) (fun _ _ => hb _ _) fun z s => ?_
    simp only [bind_run, then_then, ite_run, then_ite, pure_run, then_ok]
    exact notSame_iff fun _ _ => truth_iff fun _ _ => if_iff (pair2_iff fun _ _ _ => hb _ _) (elems_iff hb he n _ _)
/-- `safe_repr(v[i])` -/
def safeItem (v : V) (i : Nat) : M T := do safe (← itemM v i)
def SafeItem {β : Type} (v : V) (i : Nat) (w : World) (s : S) (y : R β) (K : T → S → Prop) : Prop := Item v i w s y fun x s => Safe x w s y K
theorem safeItem_iff {β : Type} {v i w s} {y : R β} {K} {k : T → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : SafeItem v i w s y K ↔ y = Then (safeItem v i w s) k := by unfold SafeItem safeItem; rw [bind_run, then_then]; exact item_iff fun _ _ => safe_iff h
/-- What is told of the longer one, which has the length m; the other has n. -/
def longer (v : V) (Word word name : T) (m n : Int) : M T := do
  let h := cs "\n" ++ (Word ++ (cs " " ++ (name ++ (cs " contains " ++ (Bd.num (m - n) ++ cs " additional elements.\n")))))
  match ← tryE (safeItem v n.toNat) itemErr with
  | .inl _ => return h ++ (cs "U" ++ notItem n word name)
  | .inr t => return h ++ (cs "First extra element " ++ (Bd.num n ++ (cs ":\n" ++ (t ++ cs "\n"))))
def extraM (a b : V) (name : T) (m n : Int) : M T :=
  if n < m then longer a (cs "First") (cs "first") name m n else if m < n then longer b (cs "Second") (cs "second") name n m else return []
def Longer {β : Type} (v : V) (Word word name : T) (m n : Int) (w : World) (s : S) (y : R β) (K : T → S → Prop) : Prop :=
  let h := cs "\n" ++ (Word ++ (cs " " ++ (name ++ (cs " contains " ++ (Bd.num (m - n) ++ cs " additional elements.\n")))))
  TryStep (SafeItem v n.toNat w s) itemErr y (fun _ s => K (h ++ (cs "U" ++ notItem n word name)) s) fun t s => K (h ++ (cs "First extra element " ++ (Bd.num n ++ (cs ":\n" ++ (t ++ cs "\n"))))) s
theorem longer_iff {β : Type} {v a b name m n w s} {y : R β} {K} {k : T → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Longer v a b name m n w s y K ↔ y = Then (longer v a b name m n w s) k := by
  unfold Longer longer; dsimp only; rw [bind_run, then_then, tryE_run]; exact tryStep_iff (fun _ _ _ h => safeItem_iff h) (fun _ _ => h _ _) fun _ _ => h _ _
def Extra {β : Type} (a b : V) (name : T) (m n : Int) (w : World) (s : S) (y : R β) (K : T → S → Prop) : Prop :=
  (n < m → Longer a (cs "First") (cs "first") name m n w s y K) ∧ (¬n < m → (m < n → Longer b (cs "Second") (cs "second") name n m w s y K) ∧ (¬m < n → K [] s))
theorem extra_iff {β : Type} {a b name m n w s} {y : R β} {K} {k : T → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Extra a b name m n w s y K ↔ y = Then (extraM a b name m n w s) k := by
  unfold Extra extraM; simp only [ite_run, then_ite]; exact if_iff (longer_iff h) (if_iff (longer_iff h) (h _ _))
/-- `name.capitalize()` -/
def capM (name : T) : M T := match UnicodeObj.unicodeCapitalize name with | .ok t => return t | .error _ => raise badShape
def Cap {β : Type} (name : T) (s : S) (y : R β) (K : T → Prop) : Prop := (∀ t, UnicodeObj.unicodeCapitalize name = .ok t → K t) ∧ ((∀ t, UnicodeObj.unicodeCapitalize name ≠ .ok t) → y = (.error badShape, s))
theorem cap_iff {β : Type} {name s w} {y : R β} {K} {k : T → S → R β} (h : ∀ v, K v ↔ y = k v s) : Cap name s y K ↔ y = Then (capM name w s) k := by
  unfold Cap capM; cases UnicodeObj.unicodeCapitalize name with
  | ok t => exact ⟨fun l => (h _).1 (l.1 _ rfl), fun l => ⟨fun _ q => (by cases q; exact (h _).2 l), fun q => absurd rfl (q t)⟩⟩
  | error e => exact ⟨fun l => l.2 fun _ q => (by cases q), fun l => ⟨fun _ q => (by cases q), fun _ => l⟩⟩
/-- The end: the diff of the two, cut, with the message -/
def seqEnd (a b msg : V) (d : T) : M V := do cutFail msg d (← prettyDiff a b)
def SeqEnd (a b msg : V) (d : T) (w : World) (s : S) (y : R V) : Prop := PrettyDiff a b w s y fun t s => CutFail msg d t w s y
theorem seqEnd_iff {a b m d w s y} : SeqEnd a b m d w s y ↔ y = seqEnd a b m d w s := by unfold SeqEnd seqEnd; rw [bind_run]; exact prettyDiff_iff fun _ _ => cutFail_iff
/-- typed says that there is a seq_type. -/
def seqMain (a b msg : V) (typed : Bool) (name : T) : M V := do
  match ← tryE (lenM a) lenErr with
  | .inl _ => seqEnd a b msg (cs "First " ++ (name ++ cs " has no length.    Non-sequence?"))
  | .inr m => match ← tryE (lenM b) lenErr with
    | .inl _ => seqEnd a b msg (cs "Second " ++ (name ++ cs " has no length.    Non-sequence?"))
    | .inr n => do
      if (← truthM (← eqM a b)) = true then return .none
      else do
        let c ← capM name
        let (x, z) ← twoM a b
        let d := c ++ (cs "s differ: " ++ (x ++ (cs " != " ++ (z ++ cs "\n"))))
        match ← elemsM a b name (min m n).toNat 0 with
        | some t => do seqEnd a b msg (d ++ (t ++ (← extraM a b name m n)))
        | none =>
          if m = n ∧ typed = false then do
            let t ← call "type" [a]
            let u ← call "type" [b]
            if t ≠ u then return .none else do seqEnd a b msg (d ++ (← extraM a b name m n))
          else do seqEnd a b msg (d ++ (← extraM a b name m n))
def SeqMainAt (a b msg : V) (typed : Bool) (name : T) (w : World) (s : S) (y : R V) : Prop :=
  TryStep (Len a w s) lenErr y (fun _ s => SeqEnd a b msg (cs "First " ++ (name ++ cs " has no length.    Non-sequence?")) w s y) fun m s =>
  TryStep (Len b w s) lenErr y (fun _ s => SeqEnd a b msg (cs "Second " ++ (name ++ cs " has no length.    Non-sequence?")) w s y) fun n s =>
  Compared a b w s y fun r s => Truth r w s y fun r s => (r = true → y = (.ok .none, s)) ∧ (¬r = true → Cap name s y fun c => Two a b w s y fun x z s =>
    let d := c ++ (cs "s differ: " ++ (x ++ (cs " != " ++ (z ++ cs "\n"))))
    let Rest (s : S) : Prop := Extra a b name m n w s y fun e s => SeqEnd a b msg (d ++ e) w s y
    Elems a b name w y (fun t s => Extra a b name m n w s y fun e s => SeqEnd a b msg (d ++ (t ++ e)) w s y)
      (fun s => (m = n ∧ typed = false → On (w.ask "type" [a] s) y fun t s => On (w.ask "type" [b] s) y fun u s => (t ≠ u → y = (.ok .none, s)) ∧ (¬t ≠ u → Rest s)) ∧ (¬(m = n ∧ typed = false) → Rest s)) (min m n).toNat 0 s)
theorem seqMain_iff {a b msg t name w s y} : SeqMainAt a b msg t name w s y ↔ y = seqMain a b msg t name w s := by
  unfold SeqMainAt seqMain; rw [bind_run, tryE_run]
  refine tryStep_iff (fun _ _ _ h => len_iff h) (fun _ _ => seqEnd_iff) fun m s => ?_
  dsimp only; rw [bind_run, tryE_run]
  refine tryStep_iff (fun _ _ _ h => len_iff h) (fun _ _ => seqEnd_iff) fun n s => ?_
  simp only [bind_run, ite_run, pure_run]
  refine compared_iff fun _ _ => truth_iff fun _ _ => if_iff Iff.rfl (cap_iff fun c => pair2_iff fun x z s => elems_iff (fun t s => ?_) (fun s => ?_) _ _ _)
  · simp only [bind_run]; exact extra_iff fun _ _ => seqEnd_iff
  · simp only [bind_run, ite_run, pure_run]; exact if_iff (on_iff fun _ _ => on_iff fun _ _ => if_iff Iff.rfl (extra_iff fun _ _ => seqEnd_iff)) (extra_iff fun _ _ => seqEnd_iff)
/-- `if not isinstance(v, t): raise self.failureException('... sequence is not a <name>: <v>')` -/
def ofType (c : T) (which : String) (v t : V) (name : T) : M Unit := do
  if (← askM "isinstance" v t) = true then return ()
  else do
    let f ← sf c "failureException"
    let r ← safe v
    raiseV (← callV f [.str (cs which ++ (cs " sequence is not a " ++ (name ++ (cs ": " ++ r))))])
def OfType {β : Type} (c : T) (which : String) (v t : V) (name : T) (w : World) (s : S) (y : R β) (K : S → Prop) : Prop := Ask "isinstance" v t w s y fun r s => (r = true → K s) ∧ (¬r = true → Self s c "failureException" y fun f => Safe v w s y fun r s =>
  Called f [.str (cs which ++ (cs " sequence is not a " ++ (name ++ (cs ": " ++ r))))] [] w s y fun e s => Raised e s y)
theorem raised_then {β γ : Type} {v w s} {y : R β} {k : γ → S → R β} : Raised v s y ↔ y = Then (raiseV v w s) k := by rw [raised_iff (w := w)]; unfold raiseV; cases asX v <;> exact Iff.rfl
theorem ofType_iff {β : Type} {c n v t name w s} {y : R β} {K} {k : Unit → S → R β} (h : ∀ s, K s ↔ y = k () s) : OfType c n v t name w s y K ↔ y = Then (ofType c n v t name w s) k := by
  unfold OfType ofType; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]; exact ask_iff fun _ _ => if_iff (h _) (self_iff fun _ => safe_iff fun _ _ => called_iff fun _ _ => raised_then)
def aText (v : V) : M T := match v with | .str t => return t | _ => raise badShape
def AText {β : Type} (v : V) (s : S) (y : R β) (K : T → Prop) : Prop := match v with | .str t => K t | _ => y = (.error badShape, s)
theorem aText_iff {β : Type} {v s w} {y : R β} {K} {k : T → S → R β} (h : ∀ v, K v ↔ y = k v s) : AText v s y K ↔ y = Then (aText v w s) k := by cases v <;> first | exact h _ | exact Iff.rfl
def sequenceEqual (c : T) (a b t msg : V) : M V := do
  if t ≠ .none then do
    let name ← aText (← readP t "__name__")
    ofType c "First" a t name
    ofType c "Second" b t name
    seqMain a b msg true name
  else seqMain a b msg false (cs "sequence")
def SequenceEqualAt (c : T) (a b t msg : V) (w : World) (s : S) (y : R V) : Prop := (t ≠ .none → ReadP t "__name__" w s y fun n s => AText n s y fun n => OfType c "First" a t n w s y fun s => OfType c "Second" b t n w s y fun s => SeqMainAt a b msg true n w s y) ∧
  (¬t ≠ .none → SeqMainAt a b msg false (cs "sequence") w s y)
theorem sequenceEqual_iff {c a b t m w s y} : SequenceEqualAt c a b t m w s y ↔ y = sequenceEqual c a b t m w s := by
  unfold SequenceEqualAt sequenceEqual; simp only [bind_run, ite_run]; exact if_iff (readP_iff fun _ _ => aText_iff fun _ => ofType_iff fun _ => ofType_iff fun _ => seqMain_iff) seqMain_iff
/-! ### assertListEqual, assertTupleEqual (:1145-1166) -/
def ofKind (k : String) (a b msg : V) : M V := do let _ ← call "self.assertSequenceEqual" [a, b, msg] [(cs "seq_type", cls k)]; return .none
def listEqual := ofKind "list"
def tupleEqual := ofKind "tuple"
def OfKindAt (k : String) (a b msg : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "self.assertSequenceEqual" [a, b, msg] s [(cs "seq_type", .meth (cs k))]) y fun _ s => y = (.ok .none, s)
theorem ofKind_iff {k a b m w s y} : OfKindAt k a b m w s y ↔ y = ofKind k a b m w s := by unfold ofKind OfKindAt; ut

/-! ### assertSetEqual (:1168-1209) -/
def diffOf (a b : V) (which : String) : M (Option V) := do
  match ← tryE (do callV (← readP a "difference") [b]) ["TypeError", "AttributeError"] with
  | .inl e => do
    let _ ← call "self.fail" [.str (cs (if e.is "TypeError" = true then "invalid type when attempting set difference: " else which ++ " argument does not support set difference: ") ++ e.text)]
    return none
  | .inr d => return some d
def DiffOf {β : Type} (a b : V) (which : String) (w : World) (s : S) (y : R β) (K : Option V → S → Prop) : Prop := TryStep (fun x K => ReadP a "difference" w s x fun f s => Called f [b] [] w s x K) ["TypeError", "AttributeError"] y
  (fun e s => On (w.ask "self.fail" [.str (cs (if e.is "TypeError" = true then "invalid type when attempting set difference: " else which ++ " argument does not support set difference: ") ++ e.text)] s) y fun _ s => K none s) fun d s => K (some d) s
theorem diffOf_iff {β : Type} {a b n w s} {y : R β} {K} {k : Option V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : DiffOf a b n w s y K ↔ y = Then (diffOf a b n w s) k := by
  unfold DiffOf diffOf; rw [bind_run, then_then, tryE_run]
  exact tryStep_iff (m := do callV (← readP a "difference") [b]) (fun _ _ _ h => by rw [bind_run, then_then]; exact readP_iff fun _ _ => called_iff h) (fun _ _ => by dsimp only; rw [bind_run, then_then]; exact on_iff fun _ _ => h _ _) fun _ _ => h _ _
def unboundX (n : String) : X := builtinX "UnboundLocalError" ["NameError"] (cs "cannot access local variable '" ++ (cs n ++ cs "' where it is not associated with a value"))
/-- A local name; it has no value when self.fail gave an answer. -/
def bound (x : Option V) (n : String) : M V := match x with | some v => return v | none => raise (unboundX n)
def Bound {β : Type} (x : Option V) (n : String) (s : S) (y : R β) (K : V → Prop) : Prop := (∀ v, x = some v → K v) ∧ (x = none → y = (.error (unboundX n), s))
theorem bound_iff {β : Type} {x n s w} {y : R β} {K} {k : V → S → R β} (h : ∀ v, K v ↔ y = k v s) : Bound x n s y K ↔ y = Then (bound x n w s) k := by
  unfold Bound bound; cases x with
  | none => exact ⟨fun l => l.2 rfl, fun l => ⟨fun _ q => (by cases q), fun _ => l⟩⟩
  | some v => exact ⟨fun l => (h _).1 (l.1 _ rfl), fun l => ⟨fun _ q => (by cases q; exact (h _).2 l), fun q => by cases q⟩⟩
def iterX (v : V) : X := typeX (cs "'" ++ (typeName v ++ cs "' object is not iterable"))
/-- What a text, a tuple, a list or a dict is iterated over: its characters, its members, its keys -/
def itemsU (v : V) : Option (List V) := match v with
  | .str t => some (t.map fun c => .str [c])
  | v => match inner v with
    | .dict l => l.members.bind fun l => l.mapM fun p => match p with | .cons k (.cons _ .nil) => some k | _ => none
    | l => l.members
/-- `for x in v`: the members; another object is asked for all of them at once. -/
def iterM (v : V) : M (List V) := match itemsU v with | some l => return l | none => if plain v = true then raise (iterX v) else do listU (← call "iter" [v])
def Iter {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : List V → S → Prop) : Prop := (∀ l, itemsU v = some l → K l s) ∧ (itemsU v = none → (plain v = true → y = (.error (iterX v), s)) ∧ (¬plain v = true → On (w.ask "iter" [v] s) y fun l s => IsList l s y fun l => K l s))
theorem iter_iff {β : Type} {v w s} {y : R β} {K} {k : List V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Iter v w s y K ↔ y = Then (iterM v w s) k := by
  have o : ((plain v = true → y = (.error (iterX v), s)) ∧ (¬plain v = true → On (w.ask "iter" [v] s) y fun l s => IsList l s y fun l => K l s)) ↔ y = Then ((if plain v = true then raise (iterX v) else do listU (← call "iter" [v]) : M (List V)) w s) k := by
    rw [ite_run, then_ite, bind_run, then_then]; exact if_iff Iff.rfl (on_iff fun _ _ => list_iff fun _ => h _ _)
  unfold Iter iterM; cases itemsU v with
  | some n => exact ⟨fun l => (h _ _).1 (l.1 _ rfl), fun l => ⟨fun _ q => (by cases q; exact (h _ _).2 l), fun q => by cases q⟩⟩
  | none => exact ⟨fun l => o.1 (l.2 rfl), fun l => ⟨fun _ q => (by cases q), fun _ => o.2 l⟩⟩
def reprs : List V → M (List T) | [] => return [] | x :: l => do let t ← reprM x; return t :: (← reprs l)
def Reprs {β : Type} (w : World) (y : R β) : List V → (List T → S → Prop) → S → Prop | [], K, s => K [] s | x :: l, K, s => Repr x w s y fun t s => Reprs w y l (fun r s => K (t :: r) s) s
theorem reprs_iff {β : Type} {w} {y : R β} : ∀ {l K} {k : List T → S → R β} {s}, (∀ v s, K v s ↔ y = k v s) → (Reprs w y l K s ↔ y = Then (reprs l w s) k)
  | [], _, _, _, h => h _ _
  | x :: l, _, _, _, h => by unfold Reprs reprs; simp only [bind_run, then_then, pure_run, then_ok]; exact repr_iff fun _ _ => reprs_iff fun _ _ => h _ _
/-- The lines of one side: none for a difference that is false -/
def sideM (x : Option V) (n title : String) : M (List T) := do
  let v ← bound x n
  if (← truthM v) = true then do return cs title :: (← reprs (← iterM v)) else return []
def Side {β : Type} (x : Option V) (n title : String) (w : World) (s : S) (y : R β) (K : List T → S → Prop) : Prop := Bound x n s y fun v => Truth v w s y fun r s => (r = true → Iter v w s y fun l s => Reprs w y l (fun l s => K (cs title :: l) s) s) ∧ (¬r = true → K [] s)
theorem side_iff {β : Type} {x n t w s} {y : R β} {K} {k : List T → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Side x n t w s y K ↔ y = Then (sideM x n t w s) k := by
  unfold Side sideM; simp only [bind_run, then_then, ite_run, then_ite, pure_run, then_ok]; exact bound_iff fun _ => truth_iff fun _ _ => if_iff (iter_iff fun _ _ => reprs_iff fun _ _ => h _ _) (h _ _)
def setEqual (a b msg : V) : M V := do
  let d ← diffOf a b "first"
  let e ← diffOf b a "second"
  let any ← (do if (← truthM (← bound d "difference1")) = true then return true else truthM (← bound e "difference2") : M Bool)
  if any = false then return .none
  else do
    let l ← sideM d "difference1" "Items in the first set but not the second:"
    let r ← sideM e "difference2" "Items in the second set but not the first:"
    failWith msg (joinT (cs "\n") (l ++ r))
def SetEqualAt (a b msg : V) (w : World) (s : S) (y : R V) : Prop := DiffOf a b "first" w s y fun d s => DiffOf b a "second" w s y fun e s =>
  let Rest (s : S) : Prop := Side d "difference1" "Items in the first set but not the second:" w s y fun l s => Side e "difference2" "Items in the second set but not the first:" w s y fun r s => ∀ t, Between (cs "\n") (l ++ r) t → FailWith msg t w s y
  Bound d "difference1" s y fun v => Truth v w s y fun r s => (r = true → Rest s) ∧ (¬r = true → Bound e "difference2" s y fun v => Truth v w s y fun r s => (r = false → y = (.ok .none, s)) ∧ (¬r = false → Rest s))
theorem setEqual_iff {a b m w s y} : SetEqualAt a b m w s y ↔ y = setEqual a b m w s := by
  unfold SetEqualAt setEqual; simp only [bind_run, ite_run, pure_run, then_then, then_ite, then_ok]
  have rest : ∀ d e s, (Side d "difference1" "Items in the first set but not the second:" w s y fun l s => Side e "difference2" "Items in the second set but not the first:" w s y fun r s => ∀ t, Between (cs "\n") (l ++ r) t → FailWith m t w s y) ↔ _ :=
    fun d e s => side_iff fun _ _ => side_iff fun _ _ => (one_iff fun _ => between_iff).trans failWith_iff
  exact diffOf_iff fun _ _ => diffOf_iff fun _ _ => bound_iff fun _ => truth_iff fun _ _ => if_iff (rest _ _ _) (bound_iff fun _ => truth_iff fun _ _ => if_iff Iff.rfl (rest _ _ _))

/-! ### assertDictEqual (:1238-1248) -/
def dictEqual (a b msg : V) : M V := do
  let _ ← call "self.assertIsInstance" [a, cls "dict", st "First argument is not a dictionary"]
  let _ ← call "self.assertIsInstance" [b, cls "dict", st "Second argument is not a dictionary"]
  if (← truthM (← neM a b)) = true then do let t ← shortened a b; cutFail msg t (← prettyDiff a b) else return .none
def DictEqualAt (a b msg : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "self.assertIsInstance" [a, .meth (cs "dict"), .str (cs "First argument is not a dictionary")] s) y fun _ s => On (w.ask "self.assertIsInstance" [b, .meth (cs "dict"), .str (cs "Second argument is not a dictionary")] s) y fun _ s =>
  NotSame a b w s y fun r s => Truth r w s y fun r s => (r = true → Shortened a b w s y fun t s => PrettyDiff a b w s y fun d s => CutFail msg t d w s y) ∧ (¬r = true → y = (.ok .none, s))
theorem dictEqual_iff {a b m w s y} : DictEqualAt a b m w s y ↔ y = dictEqual a b m w s := by
  unfold DictEqualAt dictEqual; simp only [bind_run, ite_run, pure_run]
  exact on_iff fun _ _ => on_iff fun _ _ => notSame_iff fun _ _ => truth_iff fun _ _ => if_iff (shortened_iff fun _ _ => prettyDiff_iff fun _ _ => cutFail_iff) Iff.rfl

/-! ### assertCountEqual (:1250-1280) -/
/-- A Mismatch(actual, expected, value) -/
def tripleOf (v : V) : M (Int × Int × V) := match v.members with | some [.int m, .int n, x] => return (m, n, x) | _ => raise badShape
def TripleOf {β : Type} (v : V) (s : S) (y : R β) (K : Int → Int → V → Prop) : Prop := (∀ m n x, v.members = some [.int m, .int n, x] → K m n x) ∧ ((∀ m n x, v.members ≠ some [.int m, .int n, x]) → y = (.error badShape, s))
theorem tripleOf_iff {β : Type} {v s w} {y : R β} {K} {k : Int × Int × V → S → R β} (h : ∀ m n x, K m n x ↔ y = k (m, n, x) s) : TripleOf v s y K ↔ y = Then (tripleOf v w s) k := by
  unfold TripleOf tripleOf; generalize v.members = u; split
  · exact ⟨fun l => (h _ _ _).1 (l.1 _ _ _ rfl), fun l => ⟨fun _ _ _ q => (by cases q; exact (h _ _ _).2 l), fun q => absurd rfl (q _ _ _)⟩⟩
  · next e => exact ⟨fun l => l.2 e, fun l => ⟨fun _ _ _ q => absurd q (e _ _ _), fun _ => l⟩⟩
def countLines : List V → M (List T)
  | [] => return []
  | v :: l => do
    let (m, n, x) ← tripleOf v
    let m ← numT m; let n ← numT n; let x ← reprM x
    return (cs "First has " ++ (m ++ (cs ", Second has " ++ (n ++ (cs ":  " ++ x))))) :: (← countLines l)
def CountLines {β : Type} (w : World) (y : R β) : List V → (List T → S → Prop) → S → Prop
  | [], K, s => K [] s
  | v :: l, K, s => TripleOf v s y fun m n x => IsNumT m s y fun m => IsNumT n s y fun n => Repr x w s y fun x s => CountLines w y l (fun r s => K ((cs "First has " ++ (m ++ (cs ", Second has " ++ (n ++ (cs ":  " ++ x))))) :: r) s) s
theorem countLines_iff {β : Type} {w} {y : R β} : ∀ {l K} {k : List T → S → R β} {s}, (∀ v s, K v s ↔ y = k v s) → (CountLines w y l K s ↔ y = Then (countLines l w s) k)
  | [], _, _, _, h => h _ _
  | x :: l, _, _, _, h => by
    unfold CountLines countLines; simp only [bind_run, then_then, pure_run, then_ok]
    exact tripleOf_iff fun _ _ _ => isNumT_iff fun _ => isNumT_iff fun _ => repr_iff fun _ _ => countLines_iff fun _ _ => h _ _
def countFail (msg d : V) : M V := do if (← truthM d) = true then do let l ← countLines (← listU d); cutFail msg (cs "Element counts were not equal:\n") (joinT (cs "\n") l) else return .none
def countEqual (a b msg : V) : M V := do
  let f ← call "list" [a]
  let g ← call "list" [b]
  match ← tryE (do let x ← call "collections.Counter" [f]; let z ← call "collections.Counter" [g]; return (x, z)) ["TypeError"] with
  | .inl _ => do countFail msg (← call "_count_diff_all_purpose" [f, g])
  | .inr (x, z) => do if (← truthM (← eqM x z)) = true then return .none else do countFail msg (← call "_count_diff_hashable" [f, g])
def CountFail (msg d : V) (w : World) (s : S) (y : R V) : Prop := Truth d w s y fun r s => (r = true → IsList d s y fun l => CountLines w y l (fun l s => ∀ t, Between (cs "\n") l t → CutFail msg (cs "Element counts were not equal:\n") t w s y) s) ∧ (¬r = true → y = (.ok .none, s))
theorem countFail_iff {m d w s y} : CountFail m d w s y ↔ y = countFail m d w s := by
  unfold CountFail countFail; simp only [bind_run, ite_run, pure_run]; exact truth_iff fun _ _ => if_iff (list_iff fun _ => countLines_iff fun _ _ => (one_iff fun _ => between_iff).trans cutFail_iff) Iff.rfl
def CountEqualAt (a b msg : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "list" [a] s) y fun f s => On (w.ask "list" [b] s) y fun g s =>
  TryStep (fun x K => On (w.ask "collections.Counter" [f] s) x fun p s => On (w.ask "collections.Counter" [g] s) x fun q s => K (p, q) s) ["TypeError"] y (fun _ s => On (w.ask "_count_diff_all_purpose" [f, g] s) y fun d s => CountFail msg d w s y) fun p s =>
    Compared p.1 p.2 w s y fun r s => Truth r w s y fun r s => (r = true → y = (.ok .none, s)) ∧ (¬r = true → On (w.ask "_count_diff_hashable" [f, g] s) y fun d s => CountFail msg d w s y)
theorem countEqual_iff {a b m w s y} : CountEqualAt a b m w s y ↔ y = countEqual a b m w s := by
  unfold CountEqualAt countEqual; rw [bind_run]; refine on_iff fun f s => ?_; rw [bind_run]; refine on_iff fun g s => ?_; rw [bind_run, tryE_run]
  refine tryStep_iff (m := do let x ← call "collections.Counter" [f]; let z ← call "collections.Counter" [g]; return (x, z)) (fun _ _ _ h => ?_) (fun _ _ => ?_) fun p s => ?_
  · simp only [bind_run, then_then, pure_run, then_ok]; exact on_iff fun _ _ => on_iff fun _ _ => h _ _
  · dsimp only; rw [bind_run]; exact on_iff fun _ _ => countFail_iff
  · obtain ⟨x, z⟩ := p; simp only [bind_run, ite_run, pure_run]; exact compared_iff fun _ _ => truth_iff fun _ _ => if_iff Iff.rfl (on_iff fun _ _ => countFail_iff)

/-! ### assertMultiLineEqual (:1282-1315), for two texts -/
/-- `first_presplit, second_presplit` -/
def presplit (a b : T) : T × T :=
  if a ≠ [] ∧ b ≠ [] then (if a.getLast? ≠ some 10 ∨ b.getLast? ≠ some 10 then (a ++ [10], b ++ [10]) else (a, b))
  else if b ≠ [] ∧ b.getLast? ≠ some 10 then (a, b ++ [10])
  else if a ≠ [] ∧ a.getLast? ≠ some 10 then (a ++ [10], b)
  else (a, b)
/-- t ends with a line feed. -/
def Feed (t : T) : Prop := ∃ a, t = a ++ [10]
/-- Two texts get a line feed each when one of them ends without; a text beside an empty one gets one when it ends without; the empty one gets none. -/
def Presplit (a b p q : T) : Prop := (a ≠ [] ∧ b ≠ [] → (Feed a ∧ Feed b → p = a ∧ q = b) ∧ (¬(Feed a ∧ Feed b) → p = a ++ [10] ∧ q = b ++ [10])) ∧
  (a = [] → p = [] ∧ (b = [] ∨ Feed b → q = b) ∧ (¬(b = [] ∨ Feed b) → q = b ++ [10])) ∧ (a ≠ [] → b = [] → q = [] ∧ (Feed a → p = a) ∧ (¬Feed a → p = a ++ [10]))
theorem presplit_iff {a b} {x : T × T} : Presplit a b x.1 x.2 ↔ x = presplit a b := by
  obtain ⟨p, q⟩ := x
  have f : ∀ t : T, Feed t ↔ t.getLast? = some 10 := last_ends
  unfold Presplit presplit; simp only [f]
  by_cases ha : a = [] <;> by_cases hb : b = [] <;> by_cases h1 : a.getLast? = some 10 <;> by_cases h2 : b.getLast? = some 10 <;> simp_all [and_comm]
def multiLineEqual (c : T) (a b : T) (msg : V) : M V := do
  let _ ← call "self.assertIsInstance" [.str a, cls "str", st "First argument is not a string"]
  let _ ← call "self.assertIsInstance" [.str b, cls "str", st "Second argument is not a string"]
  if a = b then return .none
  else do
    let big ← (do if (← truthM (← cmpM ">" (.int a.length) (← sf c "_diffThreshold"))) = true then return true else truthM (← cmpM ">" (.int b.length) (← sf c "_diffThreshold")) : M Bool)
    if big = true then do let _ ← call "self._baseAssertEqual" [.str a, .str b, msg]
    let t ← shortened (.str a) (.str b)
    let d ← textsM (← call "difflib.ndiff" [linesV (presplit a b).1, linesV (presplit a b).2])
    cutFail msg t (cs "\n" ++ d.flatten)
def MultiLineEqualAt (c : T) (a b : T) (msg : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "self.assertIsInstance" [.str a, .meth (cs "str"), .str (cs "First argument is not a string")] s) y fun _ s => On (w.ask "self.assertIsInstance" [.str b, .meth (cs "str"), .str (cs "Second argument is not a string")] s) y fun _ s =>
  (a = b → y = (.ok .none, s)) ∧ (¬a = b →
    let Rest (s : S) : Prop := Shortened (.str a) (.str b) w s y fun t s => ∀ x : T × T, Presplit a b x.1 x.2 → On (w.ask "difflib.ndiff" [linesV x.1, linesV x.2] s) y fun d s => IsTexts d s y fun d => CutFail msg t (cs "\n" ++ d.flatten) w s y
    let Big (s : S) : Prop := On (w.ask "self._baseAssertEqual" [.str a, .str b, msg] s) y fun _ s => Rest s
    Self s c "_diffThreshold" y fun n => Cmp ">" (.int a.length) n w s y fun r s => Truth r w s y fun r s => (r = true → Big s) ∧ (¬r = true → Self s c "_diffThreshold" y fun n => Cmp ">" (.int b.length) n w s y fun r s => Truth r w s y fun r s => (r = true → Big s) ∧ (¬r = true → Rest s)))
theorem multiLineEqual_iff {c a b m w s y} : MultiLineEqualAt c a b m w s y ↔ y = multiLineEqual c a b m w s := by
  unfold MultiLineEqualAt multiLineEqual; simp only [bind_run, ite_run, pure_run, then_then, then_ite, then_ok]
  have rest : ∀ s, (Shortened (.str a) (.str b) w s y fun t s => ∀ x : T × T, Presplit a b x.1 x.2 → On (w.ask "difflib.ndiff" [linesV x.1, linesV x.2] s) y fun d s => IsTexts d s y fun d => CutFail m t (cs "\n" ++ d.flatten) w s y) ↔ _ :=
    fun s => shortened_iff fun _ _ => (one_iff fun _ => presplit_iff).trans (on_iff fun _ _ => isTexts_iff (w := w) fun _ => cutFail_iff)
  exact on_iff fun _ _ => on_iff fun _ _ => if_iff Iff.rfl (self_iff fun _ => cmp_iff fun _ _ => truth_iff fun _ _ => if_iff (on_iff fun _ _ => rest _) (self_iff fun _ => cmp_iff fun _ _ => truth_iff fun _ _ => if_iff (on_iff fun _ _ => rest _) (rest _)))
end PyLean.TextLibs.Pdb.Out.Dt.Ut
