import PyLean.TextLibs.Tm.Stats
import PyLean.TextLibs.Hs.Log

/-! Lib/tracemalloc.py:179-335: Traceback, get_object_traceback, Trace and _Traces, with their laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Tm

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open Hs (StarAt)

/-! ### `v[i]` and `v[a:b:c]` for a tuple, a list or a text -/
/-- slice(a, b, c) -/
def sliceW (a b c : V) : V := V.list [cls "slice", a, b, c]
def slicePts : V → Option (V × V × V) | .cons (.meth m) (.cons a (.cons b (.cons c .nil))) => if m = cs "slice" then some (a, b, c) else none | _ => none
/-- The end of a slice: none for None; the index of a value that is no int is a TypeError. -/
inductive End | none | at (i : Int) | bad
def endOf (v : V) : End := if v = .none then .none else match numOf v with | some i => .at i | _ => .bad
/-- An end as a position in n members: a negative one counts from behind, and one outside is moved to the edge. -/
def clip (n : Int) (back : Bool) (i : Int) : Int := let i := if i < 0 then i + n else i; if i < 0 then (if back = true then -1 else 0) else if n ≤ i then (if back = true then n - 1 else n) else i
/-- l[i], l[i + c], … as long as the position is before e, or behind e for a negative c; k is a bound for their number. -/
def stepped (l : List V) (c e : Int) : Nat → Int → List V
  | 0, _ => []
  | k + 1, i => if (0 < c ∧ i < e) ∨ (c < 0 ∧ e < i) then (l[i.toNat]?).toList ++ stepped l c e k (i + c) else []
def sliceL (l : List V) (a b : Option Int) (c : Int) : List V :=
  let n : Int := l.length; let back := decide (c < 0)
  stepped l c (b.elim (if back = true then -1 else n) (clip n back)) l.length (a.elim (if back = true then n - 1 else 0) (clip n back))
def endX : X := typeX (cs "slice indices must be integers or have an __index__ method")
def End.val : End → Option Int | .at i => some i | _ => Option.none
def End.isBad : End → Bool | .bad => true | _ => false
/-- `v[a:b:c]` for the members l of v; the step is looked at first. -/
def cutM (l : List V) (p : V × V × V) : M (List V) :=
  if (endOf p.2.2).isBad = true then raise endX else if (endOf p.2.2).val = some 0 then raise (builtinX "ValueError" [] (cs "slice step cannot be zero"))
  else if (endOf p.1).isBad = true ∨ (endOf p.2.1).isBad = true then raise endX
  else return sliceL l (endOf p.1).val (endOf p.2.1).val ((endOf p.2.2).val.getD 1)
/-- The members r as the kind of sequence that v is -/
def likeV (v : V) (r : List V) : V := match v with | .str _ => .str (r.flatMap fun x => match x with | .str t => t | _ => []) | v => if isTuple v = true then V.list r else listV r
def indexX (v i : V) : X := match v with
  | .str _ => typeX (cs "string indices must be integers, not '" ++ (kindName i ++ cs "'"))
  | v => typeX ((if isTuple v = true then cs "tuple" else cs "list") ++ (cs " indices must be integers or slices, not " ++ kindName i))
/-- An index that no Py_ssize_t holds has another text. -/
def outAt (v : V) (i : Int) : X := if -9223372036854775808 ≤ i ∧ i ≤ 9223372036854775807 then outOf v else builtinX "IndexError" ["LookupError"] (cs "cannot fit 'int' into an index-sized integer")
def getM (v i : V) : M V := match partsV v with
  | none => if plain v = true then raise (subX v) else call "[]" [v, i]
  | some l => match slicePts i with
    | some p => do let r ← cutM l p; return likeV v r
    | none => match numOf i with
      | some i => (match (if i < 0 then (if i + l.length < 0 then none else l[(i + l.length).toNat]?) else l[i.toNat]?) with | some x => return x | none => raise (outAt v i))
      | none => if plain i = true ∨ (inner i).members.isSome = true then raise (indexX v i) else raise badShape
def Cut {β : Type} (l : List V) (p : V × V × V) (s : S) (y : R β) (K : List V → Prop) : Prop :=
  (endOf p.2.2 = .bad → y = (.error endX, s)) ∧ (endOf p.2.2 = .at 0 → y = (.error (builtinX "ValueError" [] (cs "slice step cannot be zero")), s)) ∧
  (∀ c, (endOf p.2.2 = .none ∧ c = 1) ∨ (endOf p.2.2 = .at c ∧ c ≠ 0) → (endOf p.1 = .bad ∨ endOf p.2.1 = .bad → y = (.error endX, s)) ∧ (¬(endOf p.1 = .bad ∨ endOf p.2.1 = .bad) → K (sliceL l (endOf p.1).val (endOf p.2.1).val c)))
theorem isBad_iff {e : End} : e = .bad ↔ e.isBad = true := by cases e <;> simp [End.isBad]
theorem cut_iff {β : Type} {l p s w} {y : R β} {K} {k : List V → S → R β} (h : ∀ v, K v ↔ y = k v s) : Cut l p s y K ↔ y = Then (cutM l p w s) k := by
  unfold Cut cutM
  have r : ∀ c : Int, ((endOf p.1 = .bad ∨ endOf p.2.1 = .bad → y = (.error endX, s)) ∧ (¬(endOf p.1 = .bad ∨ endOf p.2.1 = .bad) → K (sliceL l (endOf p.1).val (endOf p.2.1).val c))) ↔
      y = Then ((if (endOf p.1).isBad = true ∨ (endOf p.2.1).isBad = true then raise endX else return sliceL l (endOf p.1).val (endOf p.2.1).val c : M (List V)) w s) k := fun c => by
    rw [isBad_iff, isBad_iff, ite_run, then_ite]; exact if_iff Iff.rfl (h _)
  cases endOf p.2.2 with
  | bad => exact ⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, fun q => (by cases q), fun _ q => by rcases q with ⟨q, _⟩ | ⟨q, _⟩ <;> cases q⟩⟩
  | none => exact ⟨fun g => (r 1).1 (g.2.2 1 (.inl ⟨rfl, rfl⟩)), fun g => ⟨fun q => (by cases q), fun q => (by cases q), fun c q => by rcases q with ⟨_, rfl⟩ | ⟨q, _⟩; exact (r 1).2 g; cases q⟩⟩
  | «at» c =>
    by_cases z : c = 0
    · subst z; exact ⟨fun g => g.2.1 rfl, fun g => ⟨fun q => (by cases q), fun _ => g, fun _ q => by rcases q with ⟨q, _⟩ | ⟨q, n⟩ <;> cases q; exact absurd rfl n⟩⟩
    · have e : (if (End.at c).isBad = true then raise endX else if (End.at c).val = some 0 then raise (builtinX "ValueError" [] (cs "slice step cannot be zero"))
          else if (endOf p.1).isBad = true ∨ (endOf p.2.1).isBad = true then raise endX else return sliceL l (endOf p.1).val (endOf p.2.1).val ((End.at c).val.getD 1) : M (List V)) =
          (if (endOf p.1).isBad = true ∨ (endOf p.2.1).isBad = true then raise endX else return sliceL l (endOf p.1).val (endOf p.2.1).val c) := by
        rw [if_neg (by simp [End.isBad]), if_neg (by simpa [End.val] using z)]; rfl
      rw [e]
      exact ⟨fun g => (r c).1 (g.2.2 c (.inr ⟨rfl, z⟩)), fun g => ⟨fun q => (by cases q), fun q => (by cases q; exact absurd rfl z), fun d q => by rcases q with ⟨q, _⟩ | ⟨q, _⟩ <;> cases q; exact (r c).2 g⟩⟩
/-- For the members l: i from 0 on, or from the end when it is negative -/
def Place (l : List V) (i : Int) (j : Nat) : Prop := (0 ≤ i ∧ i = j) ∨ (i < 0 ∧ i + l.length = j)
def GetM {β : Type} (v i : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop :=
  (partsV v = none → (plain v = true → y = (.error (subX v), s)) ∧ (¬plain v = true → On (w.ask "[]" [v, i] s) y K)) ∧
  (∀ l, partsV v = some l → (∀ p, slicePts i = some p → Cut l p s y fun r => K (likeV v r) s) ∧
    (slicePts i = none → (∀ n, numOf i = some n → (∀ j x, Place l n j → l[j]? = some x → K x s) ∧ ((¬∃ (j : Nat) (x : V), Place l n j ∧ l[j]? = some x) → y = (.error (outAt v n), s))) ∧
      (numOf i = none → (plain i = true ∨ (inner i).members.isSome = true → y = (.error (indexX v i), s)) ∧ (¬(plain i = true ∨ (inner i).members.isSome = true) → y = (.error badShape, s)))))
def placed (l : List V) (i : Int) : Option V := if i < 0 then (if i + l.length < 0 then none else l[(i + l.length).toNat]?) else l[i.toNat]?
theorem placed_iff {l : List V} {i : Int} {x : V} : (∃ j, Place l i j ∧ l[j]? = some x) ↔ placed l i = some x := by
  unfold Place placed
  constructor
  · rintro ⟨j, ⟨h, e⟩ | ⟨h, e⟩, q⟩
    · rw [if_neg (by omega), show i.toNat = j by omega]; exact q
    · rw [if_pos h, if_neg (by omega), show (i + l.length).toNat = j by omega]; exact q
  · intro q; split at q
    · split at q
      · cases q
      · exact ⟨_, .inr ⟨‹_›, by omega⟩, q⟩
    · exact ⟨_, .inl ⟨by omega, by omega⟩, q⟩
theorem get_iff {β : Type} {v i w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : GetM v i w s y K ↔ y = Then (getM v i w s) k := by
  unfold GetM getM; cases partsV v with
  | none => refine Iff.trans ⟨fun l => l.1 rfl, fun l => ⟨fun _ => l, fun _ q => by cases q⟩⟩ ?_; dsimp only; rw [ite_run, then_ite]; exact if_iff Iff.rfl (on_iff h)
  | some l =>
    refine Iff.trans ⟨fun g => g.2 l rfl, fun g => ⟨fun q => (by cases q), fun _ q => by cases q; exact g⟩⟩ ?_
    dsimp only; cases slicePts i with
    | some p => refine Iff.trans ⟨fun g => g.1 p rfl, fun g => ⟨fun _ q => (by cases q; exact g), fun q => by cases q⟩⟩ ?_; dsimp only; rw [bind_run, then_then]; exact cut_iff fun _ => h _ _
    | none =>
      refine Iff.trans ⟨fun g => g.2 rfl, fun g => ⟨fun _ q => (by cases q), fun _ => g⟩⟩ ?_
      dsimp only; cases numOf i with
      | none => refine Iff.trans ⟨fun g => g.2 rfl, fun g => ⟨fun _ q => (by cases q), fun _ => g⟩⟩ ?_; dsimp only; rw [ite_run, then_ite]; exact if_iff Iff.rfl Iff.rfl
      | some n =>
        refine Iff.trans ⟨fun g => g.1 n rfl, fun g => ⟨fun _ q => (by cases q; exact g), fun q => by cases q⟩⟩ ?_
        show _ ↔ y = Then ((match placed l n with | some x => return x | none => raise (outAt v n) : M V) w s) k
        cases e : placed l n with
        | some x => exact ⟨fun g => by obtain ⟨j, a, b⟩ := placed_iff.2 e; exact (h _ _).1 (g.1 j x a b), fun g => ⟨fun j x' a b => (by have := placed_iff.1 ⟨j, a, b⟩; rw [e] at this; cases this; exact (h _ _).2 g), fun n => absurd (let ⟨j, a, b⟩ := placed_iff.2 e; ⟨j, x, a, b⟩) n⟩⟩
        | none => exact ⟨fun g => g.2 fun ⟨j, x, a, b⟩ => (by have := placed_iff.1 ⟨j, a, b⟩; rw [e] at this; cases this), fun g => ⟨fun j x a b => (by have := placed_iff.1 ⟨j, a, b⟩; rw [e] at this; cases this), fun _ => g⟩⟩

/-! ### Traceback (:179-254) -/
def noRevX (v : V) : X := typeX (cs "'" ++ (typeName v ++ cs "' object is not reversible"))
/-- The members of `reversed(v)`; an object is asked for all of them at once. -/
def reversedM (v : V) : M (List V) := match itemsU v with | some l => return l.reverse | none => if plain v = true then raise (noRevX v) else do listU (← call "reversed" [v])
def Reversed {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : List V → S → Prop) : Prop := (∀ l, itemsU v = some l → K l.reverse s) ∧ (itemsU v = none → (plain v = true → y = (.error (noRevX v), s)) ∧ (¬plain v = true → On (w.ask "reversed" [v] s) y fun l s => IsList l s y fun l => K l s))
theorem reversed_iff {β : Type} {v w s} {y : R β} {K} {k : List V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Reversed v w s y K ↔ y = Then (reversedM v w s) k := by
  unfold Reversed reversedM; cases itemsU v with
  | some n => exact ⟨fun l => (h _ _).1 (l.1 _ rfl), fun l => ⟨fun _ q => (by cases q; exact (h _ _).2 l), fun q => by cases q⟩⟩
  | none =>
    refine Iff.trans ⟨fun l => l.2 rfl, fun l => ⟨fun _ q => (by cases q), fun _ => l⟩⟩ ?_
    dsimp only; rw [ite_run, then_ite, bind_run, then_then]; exact if_iff Iff.rfl (on_iff fun _ _ => list_iff fun _ => h _ _)
def tbInit (a : V × V × Option V) : M V := do
  let _ ← call "Sequence.__init__" [a.1]
  let l ← reversedM a.2.1
  initA a.1 [("_frames", V.list l), ("_total_nframe", dflt a.2.2 .none)]
def TbInitAt (a : V × V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ total, Arg a.2.2 .none total → On (w.ask "Sequence.__init__" [a.1] s) y fun _ s => Reversed a.2.1 w s y fun l s => PutAll a.1 w y [("_frames", V.list l), ("_total_nframe", total)] s
theorem tbInit_iff {a w s y} : TbInitAt a w s y ↔ y = tbInit a w s := by
  unfold TbInitAt tbInit; rw [one_iff fun _ => arg_iff]; simp only [bind_run]; exact on_iff fun _ _ => reversed_iff fun _ _ => putAll_iff
def tbTotal (o : V) : M V := readP o "_total_nframe"
def TbTotalAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_total_nframe" w s y fun v s => y = (.ok v, s)
theorem tbTotal_iff {o w s y} : TbTotalAt o w s y ↔ y = tbTotal o w s := Hs.readP_last
/-- `len(self.n)` -/
def lenAt (n : String) (o : V) : M V := do return .int (← lenM (← readP o n))
def LenAt (n : String) (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o n w s y fun v s => Len v w s y fun i s => y = (.ok (.int i), s)
theorem lenAt_iff {n o w s y} : LenAt n o w s y ↔ y = lenAt n o w s := by unfold LenAt lenAt; simp only [bind_run]; exact readP_iff fun _ _ => len_iff fun _ _ => Iff.rfl
def tbLen (o : V) : M V := lenAt "_frames" o
def TbLenAt (o : V) := LenAt "_frames" o
/-- `c(x)` in a generator expression -/
def madeIn (c : String) (x : V) : M V := noStopM (call c [x])
def MadeIn {β : Type} (c : String) (x : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := ∀ r : R V, NoStop (w.ask c [x] s) r → On r y K
theorem madeIn_iff {β : Type} {c x w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : MadeIn c x w s y K ↔ y = Then (madeIn c x w s) k := by
  unfold MadeIn; rw [one_iff fun _ => noStop_iff]; exact on_iff h
/-- `tuple(c(x) for x in self.n[index])` for a slice, and `c(self.n[index])` for another index -/
def itemOf (n c : String) (a : V × V) : M V := do
  if (← isA "isinstance" [a.2, cls "slice"]) = true then do return V.list (← eachM (madeIn c) (← iterM (← getM (← readP a.1 n) a.2)))
  else do call c [← getM (← readP a.1 n) a.2]
def ItemOf (n c : String) (a : V × V) (w : World) (s : S) (y : R V) : Prop := IsA "isinstance" [a.2, .meth (cs "slice")] w s y fun b s =>
  (b = true → ReadP a.1 n w s y fun v s => GetM v a.2 w s y fun v s => Iter v w s y fun l s => EachAt (fun x s K => MadeIn c x w s y K) l s fun l s => y = (.ok (V.list l), s)) ∧
  (¬b = true → ReadP a.1 n w s y fun v s => GetM v a.2 w s y fun v s => y = w.ask c [v] s)
theorem itemOf_iff {n c a w s y} : ItemOf n c a w s y ↔ y = itemOf n c a w s := by
  unfold ItemOf itemOf; simp only [bind_run, ite_run]
  exact isA_iff fun _ _ => if_iff (readP_iff fun _ _ => get_iff fun _ _ => iter_iff fun _ _ => each_iff (F := fun x s K => MadeIn c x w s y K) (f := madeIn c) (fun _ _ _ _ => madeIn_iff) fun _ _ => Iff.rfl) (readP_iff fun _ _ => get_iff fun _ _ => Iff.rfl)
def tbItem (a : V × V) : M V := itemOf "_frames" "Frame" a
def TbItemAt (a : V × V) := ItemOf "_frames" "Frame" a
/-- `x.m in self.n` -/
def hasIn (m n : String) (a : V × V) : M V := do let x ← readP a.2 m; let l ← readP a.1 n; return .bool (← inM x l)
def HasIn (m n : String) (a : V × V) (w : World) (s : S) (y : R V) : Prop := ReadP a.2 m w s y fun x s => ReadP a.1 n w s y fun l s => InAt x l w s y fun b s => y = (.ok (.bool b), s)
theorem hasIn_iff {m n a w s y} : HasIn m n a w s y ↔ y = hasIn m n a w s := by unfold HasIn hasIn; simp only [bind_run]; exact readP_iff fun _ _ => readP_iff fun _ _ => in_iff fun _ _ => Iff.rfl
def tbHas (a : V × V) : M V := hasIn "_frame" "_frames" a
def TbHasAt (a : V × V) := HasIn "_frame" "_frames" a
def tbHash (o : V) : M V := hashAt "_frames" o
def TbHashAt (o : V) := HashAt "_frames" o
def tbEq (a : V × V) : M V := eqOn "Traceback" ["_frames"] a
def TbEqAt (a : V × V) := EqOn "Traceback" ["_frames"] a
def tbLt (a : V × V) : M V := ltOn "Traceback" "_frames" a
def TbLtAt (a : V × V) := LtOn "Traceback" "_frames" a
def tbStr (o : V) : M V := do return .str (← strM (← getM o (.int 0)))
def TbStrAt (o : V) (w : World) (s : S) (y : R V) : Prop := GetM o (.int 0) w s y fun v s => Str v w s y fun t s => y = (.ok (.str t), s)
theorem tbStr_iff {o w s y} : TbStrAt o w s y ↔ y = tbStr o w s := by unfold TbStrAt tbStr; simp only [bind_run]; exact get_iff fun _ _ => str_iff fun _ _ => Iff.rfl
/-- `(a, b)`, `(a,)`, `()` -/
def inPar : List T → T | [] => cs "()" | [a] => 40 :: (a ++ cs ",)") | l => 40 :: (sepBy l ++ [41])
where sepBy : List T → T | [] => [] | [a] => a | a :: l => a ++ (cs ", " ++ sepBy l)
/-- `f'{v}'` for what tuple() gives -/
def tupleT (v : V) : M T := match v.members with | some l => do return inPar (← eachM reprM l) | none => fmtM v
def TupleT {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : T → S → Prop) : Prop := (∀ l, v.members = some l → EachAt (fun x s K => Repr x w s y K) l s fun l s => K (inPar l) s) ∧ (v.members = none → Fmt v w s y K)
theorem tupleT_iff {β : Type} {v w s} {y : R β} {K} {k : T → S → R β} (h : ∀ t s, K t s ↔ y = k t s) : TupleT v w s y K ↔ y = Then (tupleT v w s) k := by
  unfold TupleT tupleT; cases v.members with
  | none => exact Iff.trans ⟨fun l => l.2 rfl, fun l => ⟨fun _ q => (by cases q), fun _ => l⟩⟩ (fmt_iff h)
  | some l =>
    refine Iff.trans ⟨fun g => g.1 l rfl, fun g => ⟨fun _ q => (by cases q; exact g), fun q => by cases q⟩⟩ ?_
    dsimp only; rw [bind_run, then_then]; exact each_iff (F := fun x s K => Repr x w s y K) (f := reprM) (fun _ _ _ _ => repr_iff) fun _ _ => h _ _
def tbRepr (o : V) : M V := do
  let t ← tupleT (← call "tuple" [o])
  if (← readP o "_total_nframe") = .none then return .str (cs "<Traceback " ++ (t ++ cs ">"))
  else do let n ← fmtM (← readP o "total_nframe"); return .str (cs "<Traceback " ++ (t ++ (cs " total_nframe=" ++ (n ++ cs ">"))))
def TbReprAt (o : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "tuple" [o] s) y fun v s => TupleT v w s y fun t s => ReadP o "_total_nframe" w s y fun n s => (n = .none → y = (.ok (.str (cs "<Traceback " ++ (t ++ cs ">"))), s)) ∧
  (¬n = .none → ReadP o "total_nframe" w s y fun n s => Fmt n w s y fun n s => y = (.ok (.str (cs "<Traceback " ++ (t ++ (cs " total_nframe=" ++ (n ++ cs ">"))))), s))
theorem tbRepr_iff {o w s y} : TbReprAt o w s y ↔ y = tbRepr o w s := by
  unfold TbReprAt tbRepr; simp only [bind_run, ite_run]; exact on_iff fun _ _ => tupleT_iff fun _ _ => readP_iff fun _ _ => if_iff Iff.rfl (readP_iff fun _ _ => fmt_iff fun _ _ => Iff.rfl)
/-- The lines of one frame -/
def frameLines (f : V) : M (List V) := do
  let a ← strM (← readP f "filename"); let b ← strM (← readP f "lineno")
  let r ← call "linecache.getline" [← readP f "filename", ← readP f "lineno"]
  let r ← textOr r (fun t => return .str (strip t)) (meth r "strip")
  let l := V.str (cs "  File \"" ++ (a ++ (cs "\", line " ++ b)))
  if (← truthM r) = true then do let t ← strM r; return [l, .str (cs "    " ++ t)] else return [l]
def FrameLines {β : Type} (f : V) (w : World) (s : S) (y : R β) (K : List V → S → Prop) : Prop := ReadP f "filename" w s y fun a s => Str a w s y fun a s => ReadP f "lineno" w s y fun b s => Str b w s y fun b s =>
  ReadP f "filename" w s y fun n s => ReadP f "lineno" w s y fun i s => On (w.ask "linecache.getline" [n, i] s) y fun r s =>
  let Go : V → S → Prop := fun r s => Truth r w s y fun c s => (c = true → Str r w s y fun t s => K [.str (cs "  File \"" ++ (a ++ (cs "\", line " ++ b))), .str (cs "    " ++ t)] s) ∧ (¬c = true → K [.str (cs "  File \"" ++ (a ++ (cs "\", line " ++ b)))] s)
  TextOr r (fun t => ∀ u, Trim t u → Go (.str u) s) (Meth r "strip" [] w s y Go)
theorem frameLines_iff {β : Type} {f w s} {y : R β} {K} {k : List V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : FrameLines f w s y K ↔ y = Then (frameLines f w s) k := by
  unfold FrameLines frameLines; simp only [bind_run, then_then, ite_run, then_ite]
  refine readP_iff fun _ _ => str_iff fun _ _ => readP_iff fun _ _ => str_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => on_iff fun r s => ?_
  refine textOr_then (fun t => ?_) (meth_iff fun _ _ => truth_iff fun _ _ => if_iff (str_iff fun _ _ => h _ _) (h _ _))
  rw [one_iff fun _ => trim_iff]; exact truth_iff fun _ _ => if_iff (str_iff fun _ _ => h _ _) (h _ _)
def pieceOf (o limit : V) : M V := do
  if limit = .none then return o
  else if (← overM limit 0) = true then do let n ← negM limit; getM o (sliceW n .none .none) else getM o (sliceW .none limit .none)
def PieceOf {β : Type} (o limit : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := (limit = .none → K o s) ∧ (¬limit = .none → Over limit 0 w s y fun b s =>
  (b = true → Neg' limit w s y fun n s => GetM o (V.list [.meth (cs "slice"), n, .none, .none]) w s y K) ∧ (¬b = true → GetM o (V.list [.meth (cs "slice"), .none, limit, .none]) w s y K))
theorem pieceOf_iff {β : Type} {o l w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : PieceOf o l w s y K ↔ y = Then (pieceOf o l w s) k := by
  unfold PieceOf pieceOf; simp only [ite_run, bind_run, then_ite, then_then]
  exact if_iff (h _ _) (over_iff fun _ _ => if_iff (neg_iff fun _ _ => get_iff h) (get_iff h))
def tbFormat (a : V × Option V × Option V) : M V := do
  let r ← newM 0 .nil
  let p ← pieceOf a.1 (dflt a.2.1 .none)
  let l ← (do if (← truthM (dflt a.2.2 (.bool false))) = true then reversedM p else iterM p : M (List V))
  let l ← eachM frameLines l
  return refill r (V.list l.flatten)
def TbFormatAt (a : V × Option V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ limit, Arg a.2.1 .none limit → ∀ recent, Arg a.2.2 (.bool false) recent →
  let Go : List V → S → Prop := fun l t => EachAt (fun f s K => FrameLines f w s y K) l t fun l t => y = (.ok (newV s 0 (V.list l.flatten)), t)
  PieceOf a.1 limit w s y fun p t => Truth recent w t y fun b t => (b = true → Reversed p w t y Go) ∧ (¬b = true → Iter p w t y Go)
theorem tbFormat_iff {a w s y} : TbFormatAt a w s y ↔ y = tbFormat a w s := by
  unfold TbFormatAt tbFormat; rw [one_iff fun _ => arg_iff, one_iff fun _ => arg_iff]; simp only [bind_run, newM_run, then_ok, ite_run, then_ite, then_then]
  have go : ∀ l t, EachAt (fun f s K => FrameLines f w s y K) l t (fun l t => y = (.ok (newV s 0 (V.list l.flatten)), t)) ↔ y = Then (eachM frameLines l w t) fun l t => (.ok (newV s 0 (V.list l.flatten)), t) :=
    fun _ _ => each_iff (F := fun f s K => FrameLines f w s y K) (f := frameLines) (fun _ _ _ _ => frameLines_iff) fun _ _ => Iff.rfl
  exact pieceOf_iff fun _ _ => truth_iff fun _ _ => if_iff (reversed_iff go) (iter_iff go)

/-! ### get_object_traceback, Trace, _Traces (:257-335) -/
def objTb (v : V) : M V := do let f ← call "_get_object_traceback" [v]; if f ≠ .none then call "Traceback" [f] else return .none
def ObjTbAt (v : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "_get_object_traceback" [v] s) y fun f s => (f ≠ .none → y = w.ask "Traceback" [f] s) ∧ (¬f ≠ .none → y = (.ok .none, s))
theorem objTb_iff {o w s y} : ObjTbAt o w s y ↔ y = objTb o w s := by unfold ObjTbAt objTb; simp only [bind_run, ite_run]; exact on_iff fun _ _ => if_iff Iff.rfl Iff.rfl
def trInit (a : V × V) : M V := initA a.1 [("_trace", a.2)]
def TrInitAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := PutAll a.1 w y [("_trace", a.2)] s
theorem trInit_iff {a w s y} : TrInitAt a w s y ↔ y = trInit a w s := putAll_iff
def trDomain (o : V) : M V := fieldAt "_trace" 0 o
def TrDomainAt (o : V) := FieldAt "_trace" 0 o
def trSize (o : V) : M V := fieldAt "_trace" 1 o
def TrSizeAt (o : V) := FieldAt "_trace" 1 o
def trTb (o : V) : M V := do call "Traceback" (← Hs.starM (← getM (← readP o "_trace") (sliceW (.int 2) .none .none)))
def TrTbAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_trace" w s y fun t s => GetM t (V.list [.meth (cs "slice"), .int 2, .none, .none]) w s y fun v s => StarAt v w s y fun l s => y = w.ask "Traceback" l s
theorem trTb_iff {o w s y} : TrTbAt o w s y ↔ y = trTb o w s := by unfold TrTbAt trTb; simp only [bind_run]; exact readP_iff fun _ _ => get_iff fun _ _ => Hs.star_iff fun _ _ => Iff.rfl
def trEq (a : V × V) : M V := eqOn "Trace" ["_trace"] a
def TrEqAt (a : V × V) := EqOn "Trace" ["_trace"] a
def trHash (o : V) : M V := hashAt "_trace" o
def TrHashAt (o : V) := HashAt "_trace" o
def trStr (o : V) : M V := do let t ← strM (← readP o "traceback"); let z ← strM (← call "_format_size" [← readP o "size", .bool false]); return .str (t ++ (cs ": " ++ z))
def TrStrAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "traceback" w s y fun t s => Str t w s y fun t s => ReadP o "size" w s y fun z s => On (w.ask "_format_size" [z, .bool false] s) y fun z s => Str z w s y fun z s => y = (.ok (.str (t ++ (cs ": " ++ z))), s)
theorem trStr_iff {o w s y} : TrStrAt o w s y ↔ y = trStr o w s := by unfold TrStrAt trStr; simp only [bind_run]; exact readP_iff fun _ _ => str_iff fun _ _ => readP_iff fun _ _ => on_iff fun _ _ => str_iff fun _ _ => Iff.rfl
def trRepr (o : V) : M V := do
  let d ← strM (← readP o "domain"); let z ← strM (← call "_format_size" [← readP o "size", .bool false]); let t ← reprM (← readP o "traceback")
  return .str (cs "<Trace domain=" ++ (d ++ (cs " size=" ++ (z ++ (cs ", traceback=" ++ (t ++ cs ">"))))))
def TrReprAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "domain" w s y fun d s => Str d w s y fun d s => ReadP o "size" w s y fun z s => On (w.ask "_format_size" [z, .bool false] s) y fun z s => Str z w s y fun z s =>
  ReadP o "traceback" w s y fun t s => Repr t w s y fun t s => y = (.ok (.str (cs "<Trace domain=" ++ (d ++ (cs " size=" ++ (z ++ (cs ", traceback=" ++ (t ++ cs ">"))))))), s)
theorem trRepr_iff {o w s y} : TrReprAt o w s y ↔ y = trRepr o w s := by
  unfold TrReprAt trRepr; simp only [bind_run]; exact readP_iff fun _ _ => str_iff fun _ _ => readP_iff fun _ _ => on_iff fun _ _ => str_iff fun _ _ => readP_iff fun _ _ => repr_iff fun _ _ => Iff.rfl
def tsInit (a : V × V) : M V := do let _ ← call "Sequence.__init__" [a.1]; initA a.1 [("_traces", a.2)]
def TsInitAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "Sequence.__init__" [a.1] s) y fun _ s => PutAll a.1 w y [("_traces", a.2)] s
theorem tsInit_iff {a w s y} : TsInitAt a w s y ↔ y = tsInit a w s := by unfold TsInitAt tsInit; rw [bind_run]; exact on_iff fun _ _ => putAll_iff
def tsLen (o : V) : M V := lenAt "_traces" o
def TsLenAt (o : V) := LenAt "_traces" o
def tsItem (a : V × V) : M V := itemOf "_traces" "Trace" a
def TsItemAt (a : V × V) := ItemOf "_traces" "Trace" a
def tsHas (a : V × V) : M V := hasIn "_trace" "_traces" a
def TsHasAt (a : V × V) := HasIn "_trace" "_traces" a
def tsEq (a : V × V) : M V := eqOn "_Traces" ["_traces"] a
def TsEqAt (a : V × V) := EqOn "_Traces" ["_traces"] a
def tsRepr (o : V) : M V := do let n ← lenM o; return .str (cs "<Traces len=" ++ (Bd.num n ++ cs ">"))
def TsReprAt (o : V) (w : World) (s : S) (y : R V) : Prop := Len o w s y fun n s => y = (.ok (.str (cs "<Traces len=" ++ (Bd.num n ++ cs ">"))), s)
theorem tsRepr_iff {o w s y} : TsReprAt o w s y ↔ y = tsRepr o w s := by unfold TsReprAt tsRepr; rw [bind_run]; exact len_iff fun _ _ => Iff.rfl
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Tm
