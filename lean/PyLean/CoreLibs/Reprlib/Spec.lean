import PyLean.CoreLibs.Reprlib.Model

/-! The exact outcome of each function of Lib/reprlib.py, and that there is no other. -/

namespace PyLean.CoreLibs.Reprlib

open PyLean PyLean.CoreLibs.CBisect
open PyLean.CoreLibs.Functools.Eff (EM Then Stops raise bind_run pure_run raise_run)

section
variable {σ O It M : Type} (W : World σ O It M)

def ReprIs (x : O) (s : σ) (r : Py Str × σ) : Prop := r = W.repr1 x (W.lim .level s) s

/-- The name of the type, its words joined by `_` if there is a space in it. -/
def TypeKey (t k : Str) : Prop := (32 ∉ t → k = t) ∧ (32 ∈ t → k = join [95] (split [] t))

/-- The types whose own methods want a module. -/
def wanted : List (Str × Str) := [("tuple", "builtins"), ("list", "builtins"), ("array", "array"), ("set", "builtins"), ("frozenset", "builtins"),
  ("deque", "collections"), ("dict", "builtins"), ("str", "builtins"), ("int", "builtins")].map fun p => (str p.1, str p.2)

/-- The method `repr_<name>` if there is one and the module is not a wrong one, else `repr_instance`. The module is read after the method. -/
def Repr1Is (x : O) (level : Int) (s : σ) (r : Py Str × σ) : Prop := ∃ k, TypeKey (W.typeName x s) k ∧
  Then (W.method (str "repr_" ++ k) s) r fun m s =>
    (m = none → r = W.inst x level s) ∧
    (∀ f, m = some f → (∀ w, wanted.lookup k = some w → W.module x s = some w) → r = W.call f x level s) ∧
    (∀ f w, m = some f → wanted.lookup k = some w → W.module x s ≠ some w → r = W.inst x level s)

/-- The lines of an indented text: a separator before each piece and after the last, without its first comma and its last `|ind|` characters. -/
def IndentedIs (ind : Str) (pieces : List Str) (level maxlevel : Int) (t : Str) : Prop :=
  let sep := 44 :: 10 :: (List.replicate (maxlevel - level + 1).toNat ind).flatten
  let whole := (pieces.map fun p => sep ++ p).flatten ++ sep
  t = (whole.take (whole.length - ind.length)).drop 1

def JoinIs (pieces : List Str) (level : Int) (s : σ) (r : Py Str × σ) : Prop :=
  (W.indent s = .none → r = (.ok (join (str ", ") pieces), s)) ∧
  (W.indent s ≠ .none → pieces = [] → r = (.ok [], s)) ∧
  (pieces ≠ [] →
    (∀ n, W.indent s = .int n → n < 0 → r = (.error (.valueError ("Repr.indent cannot be negative int (was " ++ toString n ++ ")")), s)) ∧
    (∀ n : Nat, W.indent s = .int n → ∃ t, IndentedIs (List.replicate n 32) pieces level (W.lim .level s) t ∧ r = (.ok t, s)) ∧
    (∀ i, W.indent s = .str i → ∃ t, IndentedIs i pieces level (W.lim .level s) t ∧ r = (.ok t, s)) ∧
    (∀ ty, W.indent s = .other ty → r = (.error (.typeError ("Repr.indent must be a str, int or None, not " ++ ofStr ty)), s)))

/-- `islice(x, n)`: two ValueErrors for a number out of range, before `iter(x)`. -/
def SliceIs {β : Type} (x : O) (n : Int) (s : σ) (r : Py β × σ) (k : It → σ → Prop) : Prop :=
  (n = -1 ∨ n > 2 ^ 63 - 1 ∨ n < -2 ^ 63 →
    r = (.error (.valueError "Stop argument for islice() must be None or an integer: 0 <= x <= sys.maxsize."), s)) ∧
  (-2 ^ 63 ≤ n → n < -1 → r = (.error (.valueError "Indices for islice() must be None or an integer: 0 <= x <= sys.maxsize."), s)) ∧
  (0 ≤ n → n ≤ 2 ^ 63 - 1 → Then (W.iter x s) r k)

/-- One item after another, each made into its piece before the next is asked for; after `n` items none is asked for. -/
def EachIs (body : O → σ → (Py Str × σ → Prop)) (it : It) : Nat → σ → (Py (List Str) × σ → Prop)
  | 0, s, r => r = (.ok [], s)
  | n + 1, s, r => Then (W.next it s) r fun o s => (o = none → r = (.ok [], s)) ∧ (∀ x, o = some x →
      ∃ p, body x s p ∧ Then p r fun p s => ∃ l, EachIs body it n s l ∧ Then l r fun l s => r = (.ok (p :: l), s))

def IterableIs (x : O) (level : Int) (left right : Str) (maxiter : Int) (trail : Str) (s : σ) (r : Py Str × σ) : Prop :=
  Then (W.len x s) r fun n s =>
    (level ≤ 0 → n ≠ 0 → r = (.ok (left ++ W.fill s ++ right), s)) ∧
    (0 < level ∨ n = 0 → SliceIs W x maxiter s r fun it s =>
      ∃ l, EachIs W (fun e s r => r = W.repr1 e (level - 1) s) it maxiter.toNat s l ∧ Then l r fun l s =>
      ∃ t, JoinIs W (l ++ if maxiter < n then [W.fill s] else []) level s t ∧ Then t r fun t s =>
        (n = 1 → W.indent s = .none → r = (.ok (left ++ t ++ (trail ++ right)), s)) ∧
        (n ≠ 1 ∨ W.indent s ≠ .none → r = (.ok (left ++ t ++ right), s)))

/-- `sorted(x)`, or `list(x)` in the state after an Exception; any other exception passes. -/
def SortedIs (x : O) (s : σ) (r : Py O × σ) : Prop :=
  (∀ l s', W.sorted x s = (.ok l, s') → r = (.ok l, s')) ∧
  (∀ e s', W.sorted x s = (.error e, s') → (W.isExc e = true → r = W.list x s') ∧ (W.isExc e = false → r = (.error e, s')))

def TupleIs (x : O) (level : Int) (s : σ) (r : Py Str × σ) : Prop := IterableIs W x level (str "(") (str ")") (W.lim .tuple s) (str ",") s r
def ListIs (x : O) (level : Int) (s : σ) (r : Py Str × σ) : Prop := IterableIs W x level (str "[") (str "]") (W.lim .list s) [] s r
def DequeIs (x : O) (level : Int) (s : σ) (r : Py Str × σ) : Prop := IterableIs W x level (str "deque([") (str "])") (W.lim .deque s) [] s r
def ArrayIs (x : O) (level : Int) (s : σ) (r : Py Str × σ) : Prop := Then (W.truth x s) r fun b s => Then (W.typecode x s) r fun c s =>
  (b = false → r = (.ok (str "array('" ++ c ++ str "')"), s)) ∧
  (b = true → IterableIs W x level (str "array('" ++ c ++ str "', [") (str "])") (W.lim .array s) [] s r)
/-- A set or frozenset: `empty` if false, else the sorted items between `left` and `right`; the limit is read after the sorting. -/
def SetLikeIs (empty left right : String) (lim : Lim) (x : O) (level : Int) (s : σ) (r : Py Str × σ) : Prop := Then (W.truth x s) r fun b s =>
  (b = false → r = (.ok (str empty), s)) ∧
  (b = true → ∃ y, SortedIs W x s y ∧ Then y r fun y s => IterableIs W y level (str left) (str right) (W.lim lim s) [] s r)
def SetIs := SetLikeIs W "set()" "{" "}" .set
def FrozensetIs := SetLikeIs W "frozenset()" "frozenset({" "})" .frozenset

/-- The key, then the item of `x` for it, then the value. -/
def PairIs (x : O) (level : Int) (key : O) (s : σ) (r : Py Str × σ) : Prop :=
  Then (W.repr1 key (level - 1) s) r fun k s => Then (W.getitem x key s) r fun v s => Then (W.repr1 v (level - 1) s) r fun v s =>
    r = (.ok (k ++ str ": " ++ v), s)
def DictIs (x : O) (level : Int) (s : σ) (r : Py Str × σ) : Prop := Then (W.len x s) r fun n s =>
  (n = 0 → r = (.ok (str "{}"), s)) ∧
  (n ≠ 0 → level ≤ 0 → r = (.ok (str "{" ++ W.fill s ++ str "}"), s)) ∧
  (n ≠ 0 → 0 < level → ∃ keys, SortedIs W x s keys ∧ Then keys r fun keys s => SliceIs W keys (W.lim .dict s) s r fun it s1 =>
    ∃ l, EachIs W (PairIs W x level) it (W.lim .dict s).toNat s1 l ∧ Then l r fun l s =>
    ∃ t, JoinIs W (l ++ if W.lim .dict s < n then [W.fill s] else []) level s t ∧ Then t r fun t s => r = (.ok (str "{" ++ t ++ str "}"), s))

/-- A text cut to the limit `m`: `m - 3` characters of it, the smaller half from the left, and `fill` between them. -/
def CutIs (s fill : Str) (m : Int) (t : Str) : Prop := ∃ i j : Nat, (i : Int) = max 0 ((m - 3) / 2) ∧ (j : Int) = max 0 (m - 3 - i) ∧
  t = s.take i ++ fill ++ since s ((s.length : Int) - j)

def StrIs (x : Str) (_level : Int) (s : σ) (r : Py Str × σ) : Prop :=
  let m := W.lim .string s
  let t := W.reprStr (upto x m)
  (t.length ≤ m → r = (.ok t, s)) ∧
  (m < t.length → ∃ i j : Nat, (i : Int) = max 0 ((m - 3) / 2) ∧ (j : Int) = max 0 (m - 3 - i) ∧
    ∃ u, CutIs (W.reprStr (x.take i ++ since x ((x.length : Int) - j))) (W.fill s) m u ∧ r = (.ok u, s))

def IntIs (x : Int) (ident : Nat) (_level : Int) (s : σ) (r : Py Str × σ) : Prop :=
  let m := W.lim .long s
  let big := W.maxDigits s ≠ 0 ∧ W.maxDigits s < (dec x.natAbs).length
  (big → r = (.ok (str "<int instance with roughly " ++ dec (1 + W.log10 x.natAbs) ++ str " digits (limit at " ++ dec (W.maxDigits s) ++
    str ") at 0x" ++ hex ident ++ str ">"), s)) ∧
  (¬ big → (dec x).length ≤ m → r = (.ok (dec x), s)) ∧
  (¬ big → m < (dec x).length → ∃ u, CutIs (dec x) (W.fill s) m u ∧ r = (.ok u, s))

def InstanceIs (x : O) (_level : Int) (s : σ) (r : Py Str × σ) : Prop :=
  (∀ t s', W.repr x s = (.ok t, s') → (t.length ≤ W.lim .other s' → r = (.ok t, s')) ∧
    (W.lim .other s' < t.length → ∃ u, CutIs t (W.fill s') (W.lim .other s') u ∧ r = (.ok u, s'))) ∧
  (∀ e s', W.repr x s = (.error e, s') → (W.isExc e = false → r = (.error e, s')) ∧
    (W.isExc e = true → Then (W.className x s') r fun c s => r = (.ok (str "<" ++ c ++ str " instance at 0x" ++ hex (W.id x) ++ str ">"), s)))

/-! ### Correctness and uniqueness -/

theorem repr_iff (x : O) (s : σ) (r : Py Str × σ) : ReprIs W x s r ↔ r = reprM W x s := Iff.rfl

theorem key_iff (t k : Str) : TypeKey t k ↔ k = if 32 ∈ t then join (str "_") (split [] t) else t := by
  unfold TypeKey
  by_cases h : 32 ∈ t <;> simp [h, show str "_" = [95] from by decide +kernel]

theorem repr1_iff (x : O) (level : Int) (s : σ) (r : Py Str × σ) : Repr1Is W x level s r ↔ r = repr1M W x level s := by
  refine (ex_iff fun k => key_iff _ k).trans ?_
  unfold repr1M
  rw [bind_run, get_run]
  dsimp only
  generalize (if 32 ∈ W.typeName x s then join (str "_") (split [] (W.typeName x s)) else W.typeName x s) = k
  refine then_iff fun m s => ?_
  cases m with
  | none => simp
  | some f =>
    dsimp only
    rw [show wanted = lookup from rfl]
    cases hl : lookup.lookup k with
    | none => simp
    | some w =>
      dsimp only
      rw [bind_run, get_run]
      dsimp only
      by_cases h : W.module x s = some w
      · rw [ite_eq_left h]; simp [h]
      · rw [ite_eq_right h]; simp [h]

theorem join_seps (sep : Str) : ∀ (l : List Str), join sep ([] :: (l ++ [[]])) = (l.map fun p => sep ++ p).flatten ++ sep := by
  have h : ∀ (l : List Str) (a : Str), join sep (a :: (l ++ [[]])) = a ++ ((l.map fun p => sep ++ p).flatten ++ sep) := by
    intro l
    induction l with
    | nil => intro a; simp [join]
    | cons b l ih => intro a; rw [List.cons_append, join, ih b]; simp
  intro l; rw [h l []]; rfl

theorem joinWith_iff (ind : Str) (pieces : List Str) (level m : Int) (t : Str) : IndentedIs ind pieces level m t ↔ t = joinWith ind pieces level m := by
  unfold IndentedIs joinWith
  have e : ∀ X : Str, str ",\n" ++ X = 44 :: 10 :: X := fun X => by rw [show str ",\n" = [44, 10] by decide +kernel]; rfl
  dsimp only
  rw [e, show [[]] ++ pieces ++ [[]] = ([] :: (pieces ++ [[]]) : List Str) from rfl, join_seps]
  generalize (pieces.map _).flatten ++ _ = w
  by_cases h : ind = []
  · subst h; simp
  · rw [ite_eq_right h, upto, ite_eq_left (by have := List.length_pos_iff.2 h; omega),
      show ((w.length : Int) + -(ind.length : Int)).toNat = w.length - ind.length by omega]

theorem join_iff (pieces : List Str) (level : Int) (s : σ) (r : Py Str × σ) : JoinIs W pieces level s r ↔ r = joinM W pieces level s := by
  unfold JoinIs joinM
  rw [bind_run, get_run]
  dsimp only
  cases hi : W.indent s with
  | none => simp [pure_run]
  | int n =>
    dsimp only
    by_cases hp : pieces = []
    · simp [hp, pure_run]
    · rw [ite_eq_right hp, bind_run, get_run]
      dsimp only
      by_cases hn : n < 0
      · rw [ite_eq_left hn, raise_run]
        simp only [reduceCtorEq, false_implies, ne_eq, not_false_eq_true, true_implies, hp, Indent.int.injEq, forall_eq', hn, true_and, implies_true, and_true,
          indentErr]
        exact ⟨fun h => h.1, fun h => ⟨h, fun k hk => by omega⟩⟩
      · rw [ite_eq_right hn, pure_run]
        simp only [reduceCtorEq, false_implies, ne_eq, not_false_eq_true, true_implies, hp, Indent.int.injEq, forall_eq', hn, true_and, implies_true, and_true]
        constructor
        · intro h
          obtain ⟨t, h1, h2⟩ := h n.toNat (by omega)
          rw [h2, (joinWith_iff ..).1 h1]
        · intro h k hk
          exact ⟨_, (joinWith_iff ..).2 rfl, by rw [h, show n.toNat = k by omega]⟩
  | str i =>
    dsimp only
    by_cases hp : pieces = []
    · simp [hp, pure_run]
    · rw [ite_eq_right hp, bind_run, get_run]
      simp [hp, joinWith_iff, pure_run]
  | other t =>
    dsimp only
    by_cases hp : pieces = []
    · simp [hp, pure_run]
    · rw [ite_eq_right hp, bind_run, get_run]
      simp [hp, raise_run, indentTypeErr]

theorem slice_iff {β : Type} {x : O} {n : Int} {s : σ} {r : Py β × σ} {k : It → σ → Prop} {f : It → EM σ β} (h : 0 ≤ n → ∀ it s, k it s ↔ r = f it s) :
    SliceIs W x n s r k ↔ r = (islice W x n >>= f) s := by
  unfold SliceIs islice
  by_cases h1 : n = -1 ∨ n > 2 ^ 63 - 1 ∨ n < -2 ^ 63
  · rw [ite_eq_left h1]
    exact ⟨fun g => g.1 h1, fun g => ⟨fun _ => g, fun _ _ => by omega, fun _ _ => by omega⟩⟩
  rw [ite_eq_right h1]
  by_cases h2 : n < 0
  · rw [ite_eq_left h2]
    exact ⟨fun g => g.2.1 (by omega) (by omega), fun g => ⟨fun h => absurd h h1, fun _ _ => g, fun _ _ => by omega⟩⟩
  rw [ite_eq_right h2]
  have := then_iff (m := W.iter x) (s := s) (h (by omega))
  exact ⟨fun g => this.1 (g.2.2 (by omega) (by omega)), fun g => ⟨fun h => absurd h h1, fun _ _ => by omega, fun _ _ => this.2 g⟩⟩

theorem each_iff {P : O → σ → (Py Str × σ → Prop)} {body : O → EM σ Str} (h : ∀ x s r, P x s r ↔ r = body x s) (it : It) :
    ∀ (n : Nat) (s : σ) (r : Py (List Str) × σ), EachIs W P it n s r ↔ r = each W body it n s
  | 0, _, _ => Iff.rfl
  | n + 1, s, r => by
    unfold EachIs each
    refine then_iff fun o s => ?_
    cases o with
    | none => simp [pure_run]
    | some x =>
      simp only [reduceCtorEq, false_implies, Option.some.injEq, forall_eq', true_and]
      exact (ex_iff fun p => h x s p).trans (then_iff fun p s => (ex_iff fun l => each_iff h it n s l).trans (then_iff fun l s => Iff.rfl))

theorem iterable_iff (x : O) (level : Int) (left right : Str) (maxiter : Int) (trail : Str) (s : σ) (r : Py Str × σ) :
    IterableIs W x level left right maxiter trail s r ↔ r = iterableM W x level left right maxiter trail s := by
  unfold IterableIs iterableM
  refine then_iff fun n s => ?_
  by_cases h : level ≤ 0 ∧ n ≠ 0
  · rw [ite_eq_left h, bind_run, get_run]
    exact ⟨fun g => g.1 h.1 h.2, fun g => ⟨fun _ _ => g, fun g => by omega⟩⟩
  rw [ite_eq_right h]
  have h' : 0 < level ∨ n = 0 := by omega
  refine Iff.trans ⟨fun g => g.2 h', fun g => ⟨fun h1 h2 => absurd ⟨h1, h2⟩ h, fun _ => g⟩⟩ ?_
  refine slice_iff W fun _ it s => (ex_iff fun l => each_iff W (fun _ _ _ => Iff.rfl) it _ s l).trans (then_iff fun l s => ?_)
  rw [bind_run, get_run]
  dsimp only
  have e : (if n > maxiter then l ++ [W.fill s] else l) = l ++ if maxiter < n then [W.fill s] else [] := by
    by_cases c : maxiter < n
    · rw [ite_eq_left c, ite_eq_left c]
    · rw [ite_eq_right c, ite_eq_right c, List.append_nil]
  rw [e]
  refine (ex_iff fun t => join_iff W _ level s t).trans (then_iff fun t s => ?_)
  rw [bind_run, get_run]
  dsimp only
  rw [pure_run]
  by_cases h1 : n = 1
  · by_cases h2 : W.indent s = .none
    · by_cases h3 : trail = [] <;> simp [h1, h2, h3]
    · simp [h1, h2]
  · simp [h1]

theorem sorted_iff (x : O) (s : σ) (r : Py O × σ) : SortedIs W x s r ↔ r = possiblySorted W x s := by
  unfold SortedIs possiblySorted
  rcases W.sorted x s with ⟨e | l, s'⟩
  · cases h : W.isExc e <;> simp [h]
  · simp

theorem tuple_iff (x : O) (level : Int) (s : σ) (r : Py Str × σ) : TupleIs W x level s r ↔ r = tupleM W x level s := iterable_iff ..
theorem list_iff (x : O) (level : Int) (s : σ) (r : Py Str × σ) : ListIs W x level s r ↔ r = listM W x level s := iterable_iff ..
theorem deque_iff (x : O) (level : Int) (s : σ) (r : Py Str × σ) : DequeIs W x level s r ↔ r = dequeM W x level s := iterable_iff ..
theorem array_iff (x : O) (level : Int) (s : σ) (r : Py Str × σ) : ArrayIs W x level s r ↔ r = arrayM W x level s := by
  refine then_iff fun b s => ?_
  cases b with
  | true =>
    rw [ite_eq_left rfl]
    refine then_iff fun c s => ?_
    rw [bind_run, get_run]
    simpa using iterable_iff W x level _ _ _ _ s r
  | false =>
    rw [ite_eq_right (by simp)]
    exact then_iff fun c s => by simp [pure_run]
theorem setLike_iff (empty left right : String) (lim : Lim) (x : O) (level : Int) (s : σ) (r : Py Str × σ) :
    SetLikeIs W empty left right lim x level s r ↔ r = (W.truth x >>= fun b => if b = true then possiblySorted W x >>= fun y =>
      get (W.lim lim) >>= fun m => iterableM W y level (str left) (str right) m [] else pure (str empty)) s := by
  refine then_iff fun b s => ?_
  cases b with
  | true =>
    rw [ite_eq_left rfl]
    refine Iff.trans ⟨fun g => g.2 rfl, fun g => ⟨fun h => by simp at h, fun _ => g⟩⟩ ((ex_iff fun y => sorted_iff W x s y).trans (then_iff fun y s => ?_))
    exact iterable_iff ..
  | false => simp [pure_run]
theorem set_iff (x : O) (level : Int) (s : σ) (r : Py Str × σ) : SetIs W x level s r ↔ r = setM W x level s := setLike_iff ..
theorem frozenset_iff (x : O) (level : Int) (s : σ) (r : Py Str × σ) : FrozensetIs W x level s r ↔ r = frozensetM W x level s := setLike_iff ..

theorem pair_iff (x : O) (level : Int) (key : O) (s : σ) (r : Py Str × σ) : PairIs W x level key s r ↔ r = pair W x level key s :=
  then_iff fun _ _ => then_iff fun _ _ => then_iff fun _ _ => Iff.rfl

theorem dict_iff (x : O) (level : Int) (s : σ) (r : Py Str × σ) : DictIs W x level s r ↔ r = dictM W x level s := by
  unfold DictIs dictM
  refine then_iff fun n s => ?_
  by_cases h : n = 0
  · simp [h, pure_run]
  rw [ite_eq_right h]
  by_cases hl : level ≤ 0
  · rw [ite_eq_left hl, bind_run, get_run]
    simp only [h, false_implies, true_and, ne_eq, not_false_eq_true, true_implies, hl]
    exact ⟨fun g => g.1, fun g => ⟨g, fun _ => by omega⟩⟩
  rw [ite_eq_right hl]
  simp only [h, false_implies, true_and, ne_eq, not_false_eq_true, true_implies, hl, show 0 < level by omega]
  refine (ex_iff fun y => sorted_iff W x s y).trans (then_iff fun y s => ?_)
  rw [bind_run, get_run]
  refine slice_iff W fun _ it s1 => (ex_iff fun l => each_iff W (pair_iff W x level) it _ s1 l).trans (then_iff fun l s => ?_)
  rw [bind_run, get_run]
  dsimp only
  rw [bind_run, get_run]
  dsimp only
  have e : (if n > W.lim .dict s then l ++ [W.fill s] else l) = l ++ if W.lim .dict s < n then [W.fill s] else [] := by
    by_cases c : W.lim .dict s < n
    · rw [ite_eq_left c, ite_eq_left c]
    · rw [ite_eq_right c, ite_eq_right c, List.append_nil]
  rw [e]
  exact (ex_iff fun t => join_iff W _ level s t).trans (then_iff fun t s => Iff.rfl)

theorem upto_nat (s : Str) (i : Nat) : upto s i = s.take i := by unfold upto; rw [ite_eq_right (by omega)]; rfl

theorem parts (m : Int) (i j : Nat) : ((i : Int) = max 0 ((m - 3) / 2) ∧ (j : Int) = max 0 (m - 3 - i)) ↔
    i = (leftPart m).toNat ∧ j = (rightPart m).toNat := by unfold leftPart rightPart leftPart; omega

theorem cut_iff (s fill : Str) (m : Int) (t : Str) : CutIs s fill m t ↔ t = cut s fill m := by
  have h1 : 0 ≤ leftPart m := by unfold leftPart; omega
  have h2 : 0 ≤ rightPart m := by unfold rightPart; omega
  have e : cut s fill m = s.take (leftPart m).toNat ++ fill ++ since s ((s.length : Int) - (rightPart m).toNat) := by
    unfold cut
    rw [show upto s (leftPart m) = s.take (leftPart m).toNat by rw [← upto_nat]; congr 1; omega, show ((rightPart m).toNat : Int) = rightPart m by omega]
  rw [e]
  constructor
  · rintro ⟨i, j, hi, hj, rfl⟩
    obtain ⟨rfl, rfl⟩ := (parts m i j).1 ⟨hi, hj⟩
    rfl
  · rintro rfl
    obtain ⟨hi, hj⟩ := (parts m _ _).2 ⟨rfl, rfl⟩
    exact ⟨_, _, hi, hj, rfl⟩

theorem str_iff (x : Str) (level : Int) (s : σ) (r : Py Str × σ) : StrIs W x level s r ↔ r = strM W x level s := by
  unfold StrIs strM
  rw [bind_run, get_run]
  dsimp only
  generalize W.lim .string s = m
  by_cases h : ((W.reprStr (upto x m)).length : Int) > m
  · rw [ite_eq_left h, bind_run, get_run]
    refine Iff.trans ⟨fun g => g.2 h, fun g => ⟨fun h' => by omega, fun _ => g⟩⟩ ?_
    have h1 : 0 ≤ leftPart m := by unfold leftPart; omega
    have h2 : 0 ≤ rightPart m := by unfold rightPart; omega
    have e : x.take (leftPart m).toNat ++ since x ((x.length : Int) - (rightPart m).toNat) = upto x (leftPart m) ++ since x (x.length - rightPart m) := by
      rw [show upto x (leftPart m) = x.take (leftPart m).toNat by rw [← upto_nat]; congr 1; omega, show ((rightPart m).toNat : Int) = rightPart m by omega]
    constructor
    · rintro ⟨i, j, hi, hj, u, hu, rfl⟩
      obtain ⟨rfl, rfl⟩ := (parts m i j).1 ⟨hi, hj⟩
      rw [(cut_iff ..).1 hu, e]; rfl
    · rintro rfl
      obtain ⟨hi, hj⟩ := (parts m _ _).2 ⟨rfl, rfl⟩
      exact ⟨_, _, hi, hj, _, (cut_iff ..).2 rfl, by rw [e]; rfl⟩
  · rw [ite_eq_right h]
    exact ⟨fun g => g.1 (by omega), fun g => ⟨fun _ => g, fun h' => absurd h' h⟩⟩

theorem cutOr_iff (t fill : Str) (m : Int) (s : σ) (r : Py Str × σ) :
    ((t.length ≤ m → r = (.ok t, s)) ∧ (m < t.length → ∃ u, CutIs t fill m u ∧ r = (.ok u, s))) ↔
      r = (.ok (if t.length > m then cut t fill m else t), s) := by
  by_cases h : (t.length : Int) > m
  · rw [ite_eq_left h]
    exact ⟨fun g => by obtain ⟨u, hu, e⟩ := g.2 h; rw [e, (cut_iff ..).1 hu], fun g => ⟨fun _ => by omega, fun _ => ⟨_, (cut_iff ..).2 rfl, g⟩⟩⟩
  · rw [ite_eq_right h]
    exact ⟨fun g => g.1 (by omega), fun g => ⟨fun _ => g, fun h' => absurd h' h⟩⟩

theorem int_iff (x : Int) (ident : Nat) (level : Int) (s : σ) (r : Py Str × σ) : IntIs W x ident level s r ↔ r = intM W x ident level s := by
  unfold IntIs intM
  rw [bind_run, get_run]
  dsimp only
  by_cases h : W.maxDigits s ≠ 0 ∧ (dec x.natAbs).length > W.maxDigits s
  · rw [ite_eq_left h]
    exact ⟨fun g => g.1 h, fun g => ⟨fun _ => g, fun h' => absurd h h', fun h' => absurd h h'⟩⟩
  · rw [ite_eq_right h, bind_run, get_run]
    dsimp only
    rw [bind_run, get_run]
    refine Iff.trans ⟨fun g => ⟨g.2.1 h, g.2.2 h⟩, fun g => ⟨fun h' => absurd h' h, fun _ => g.1, fun _ => g.2⟩⟩ (cutOr_iff ..)

theorem instance_iff (x : O) (level : Int) (s : σ) (r : Py Str × σ) : InstanceIs W x level s r ↔ r = instanceM W x level s := by
  unfold InstanceIs instanceM
  rcases W.repr x s with ⟨e | t, s'⟩
  · dsimp only
    refine Iff.trans (b := (W.isExc e = false → r = (.error e, s')) ∧ (W.isExc e = true → Then (W.className x s') r fun c s =>
        r = (.ok (str "<" ++ c ++ str " instance at 0x" ++ hex (W.id x) ++ str ">"), s)))
      ⟨fun g => g.2 e s' rfl, fun g => ⟨fun _ _ h => by simp at h, fun e' s2 h => ?_⟩⟩ ?_
    · obtain ⟨h1, rfl⟩ := (Prod.mk.injEq ..).mp h
      cases Except.error.inj h1
      exact g
    · cases h : W.isExc e with
      | false => simp
      | true =>
        rw [ite_eq_left rfl]
        exact Iff.trans ⟨fun g => g.2 rfl, fun g => ⟨fun h => by simp at h, fun _ => g⟩⟩ (then_iff fun _ _ => Iff.rfl)
  · dsimp only
    refine Iff.trans ⟨fun g => g.1 t s' rfl, fun g => ⟨fun t' s2 h => ?_, fun _ _ h => by simp at h⟩⟩ (cutOr_iff t (W.fill s') (W.lim .other s') s' r)
    obtain ⟨h1, rfl⟩ := (Prod.mk.injEq ..).mp h
    cases Except.ok.inj h1
    exact g

end

/-! ### `Repr.__init__` and `recursive_repr` -/

/-- One attribute after the other. -/
def SetsAre {σ V : Type} (set : String → V → EM σ Unit) : List (String × V) → σ → (Py Unit × σ → Prop)
  | [], s, r => r = (.ok (), s)
  | (n, v) :: l, s, r => Then (set n v s) r fun _ s => SetsAre set l s r

/-- The attributes with the documented defaults. -/
def defaults : List (String × Lit) := [("maxlevel", .int 6), ("maxtuple", .int 6), ("maxlist", .int 6), ("maxarray", .int 5), ("maxdict", .int 4),
  ("maxset", .int 6), ("maxfrozenset", .int 6), ("maxdeque", .int 6), ("maxstring", .int 30), ("maxlong", .int 40), ("maxother", .int 30),
  ("fillvalue", .str "..."), ("indent", .none)]

def InitIs {σ V : Type} (lit : Lit → V) (set : String → V → EM σ Unit) (kwargs : String → Option V) (s : σ) (r : Py Unit × σ) : Prop :=
  SetsAre set (defaults.map fun (n, d) => (n, match kwargs n with | some v => v | none => lit d)) s r

theorem init_iff {σ V : Type} (lit : Lit → V) (set : String → V → EM σ Unit) (kwargs : String → Option V) (s : σ) (r : Py Unit × σ) :
    InitIs lit set kwargs s r ↔ r = init lit set kwargs s := by
  have e : ∀ n d, (match kwargs n with | some v => v | none => lit d) = (kwargs n).getD (lit d) := by intro n d; cases kwargs n <;> rfl
  unfold InitIs
  simp only [defaults, List.map_cons, List.map_nil, e, SetsAre]
  unfold init
  iterate 12 refine then_iff fun _ _ => ?_
  constructor
  · intro g
    refine (then_iff (m := set "indent" _) (f := fun _ => pure ()) fun _ _ => Iff.rfl).1 g |>.trans ?_
    rw [bind_run]
    rcases set "indent" _ _ with ⟨_ | _, _⟩ <;> rfl
  · intro g
    refine (then_iff (m := set "indent" _) (f := fun _ => pure ()) fun _ _ => Iff.rfl).2 (g.trans ?_)
    rw [bind_run]
    rcases set "indent" _ _ with ⟨_ | _, _⟩ <;> rfl

/-- The wrapper: `fill` at once if the pair of the object and the thread is there; else the outcome of the user function, value or exception, run
with the pair added, and in the end the pair taken away. -/
def WrapperIs {σ O α : Type} (ident : σ → Nat) (id : O → Nat) (fill : α) (user : O → EM (σ × Keys) α) (self : O) (s : σ × Keys)
    (r : Py α × σ × Keys) : Prop :=
  ((id self, ident s.1) ∈ s.2 → r = (.ok fill, s)) ∧
  ((id self, ident s.1) ∉ s.2 → r.1 = (user self (s.1, (id self, ident s.1) :: s.2)).1 ∧
    r.2.1 = (user self (s.1, (id self, ident s.1) :: s.2)).2.1 ∧
    r.2.2 = (user self (s.1, (id self, ident s.1) :: s.2)).2.2.filter fun k => ¬ (k.1 = id self ∧ k.2 = ident s.1))

theorem wrapper_iff {σ O α : Type} (ident : σ → Nat) (id : O → Nat) (fill : α) (user : O → EM (σ × Keys) α) (self : O) (s : σ × Keys)
    (r : Py α × σ × Keys) : WrapperIs ident id fill user self s r ↔ r = wrapper ident id fill user self s := by
  unfold WrapperIs wrapper
  dsimp only
  by_cases h : (id self, ident s.1) ∈ s.2
  · rw [ite_eq_left h]; simp [h]
  · rw [ite_eq_right h]
    rcases user self (s.1, (id self, ident s.1) :: s.2) with ⟨a, b, c⟩
    rcases r with ⟨x, y, z⟩
    simp [h, Prod.ext_iff]

/-- Six attributes read from the user function and set on the wrapper, one after the other, the last two with a default; then `__wrapped__`. -/
def DecorateIs {σ V : Type} (attr : String → Option V → EM σ V) (set : String → V → EM σ Unit) (none empty user : V) (s : σ) (r : Py Unit × σ) : Prop :=
  let rec go : List (String × Option V) → σ → Prop
    | [], s => r = set "__wrapped__" user s
    | (n, d) :: l, s => Then (attr n d s) r fun v s => Then (set n v s) r fun _ s => go l s
  go [("__module__", .none), ("__doc__", .none), ("__name__", .none), ("__qualname__", .none), ("__annotate__", some none), ("__type_params__", some empty)] s

theorem decorate_iff {σ V : Type} (attr : String → Option V → EM σ V) (set : String → V → EM σ Unit) (none empty user : V) (s : σ) (r : Py Unit × σ) :
    DecorateIs attr set none empty user s r ↔ r = decorate attr set none empty user s := by
  unfold DecorateIs decorate
  simp only [DecorateIs.go]
  iterate 12 refine then_iff fun _ _ => ?_
  exact Iff.rfl

end PyLean.CoreLibs.Reprlib
