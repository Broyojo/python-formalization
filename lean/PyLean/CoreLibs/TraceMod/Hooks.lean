import PyLean.CoreLibs.TraceMod.Init

/-! Lib/trace.py, CPython 3.15.2: the functions that `sys.settrace` calls. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace PyLean.CoreLibs.TraceMod
open PyLean.Binary64 PyLean.CoreLibs.PstatsMod

/-- What `f_globals.get('__file__', None)` gives: None (or nothing), a str or an int -/
inductive GFile where
  | none | txt (t : Txt) | num (n : Int)
  deriving DecidableEq, Repr
/-- A frame that is used: its code object, by a number for all that are equal to it, with `co_filename` and `co_name`; `f_lineno`; and the file of its globals -/
structure Frame where
  code : Nat
  file : Txt
  name : Txt
  line : Int
  gfile : GFile
  deriving DecidableEq, Repr
/-- Outside: `gc.get_referrers`, what the objects are (functions, dicts, with a `__bases__`, their `__name__`), `sys.stdout.write`, the clock, `linecache.getline`, and `bool(self.trace)` -/
structure Outer (ω : Type) where
  referrers : Nat → ω → R (List Nat) × ω
  isFunc : Nat → Bool
  isDict : Nat → Bool
  hasBases : Nat → ω → R Bool × ω
  nameOf : Nat → ω → R Txt × ω
  write : Txt → ω → Option Exc × ω
  clock : ω → R Num × ω
  getline : Txt → Int → ω → R Txt × ω
  truth : Nat → ω → R Bool × ω
abbrev Cache := Dict Nat (Option Txt)
section
variable {ω : Type} (W : Outer ω)

/-! ### `file_module_function_of` -/

/-- `[c for c in l if hasattr(c, "__bases__")]` -/
def withBases : List Nat → ω → R (List Nat) × ω
  | [], w => (.ok [], w)
  | c :: l, w => match W.hasBases c w with
    | (.error e, w) => (.error e, w)
    | (.ok b, w) => match withBases l w with
      | (.error e, w) => (.error e, w)
      | (.ok r, w) => (.ok (if b then c :: r else r), w)
/-- :486-506, the class that a code object belongs to: None is `clsname` at the end. -/
def classOf (code : Nat) (w : ω) : R (Option Txt) × ω :=
  match W.referrers code w with
  | (.error e, w) => (.error e, w)
  | (.ok l, w) => match l.filter W.isFunc with
    | [f] => match W.referrers f w with
      | (.error e, w) => (.error e, w)
      | (.ok l, w) => match l.filter W.isDict with
        | [d] => match W.referrers d w with
          | (.error e, w) => (.error e, w)
          | (.ok l, w) => match withBases W l w with
            | (.error e, w) => (.error e, w)
            | (.ok [c], w) => match W.nameOf c w with
              | (.error e, w) => (.error e, w)
              | (.ok n, w) => (.ok (some n), w)
            | (.ok _, w) => (.ok none, w)
        | _ => (.ok none, w)
    | _ => (.ok none, w)
/-- `Trace.file_module_function_of`, :470-509, on `_caller_cache` -/
def functionOf (fr : Frame) (c : Cache) (w : ω) : R Fn × (Cache × ω) :=
  let mod := if fr.file.isEmpty then none else some (modnameT fr.file)
  let answer (cls : Option Txt) : Fn := ⟨fr.file, mod, match cls with | some n => n ++ tx "." ++ fr.name | none => fr.name⟩
  match c.get fr.code with
  | some cls => (.ok (answer cls), (c, w))
  | none =>
    let c := c.set fr.code none
    match classOf W fr.code w with
    | (.error e, w) => (.error e, (c, w))
    | (.ok none, w) => (.ok (answer none), (c, w))
    | (.ok (some n), w) => (.ok (answer (some n)), (c.set fr.code (some n), w))

/-- Which of these objects have a `__bases__`; each is asked, in order. -/
inductive Based : List Nat → ω → R (List Nat) → ω → Prop
  | nil (w) : Based [] w (.ok []) w
  | stop (c l w e v) : W.hasBases c w = (.error e, v) → Based (c :: l) w (.error e) v
  | yes (c l w v r u) : W.hasBases c w = (.ok true, v) → Based l v (.ok r) u → Based (c :: l) w (.ok (c :: r)) u
  | no (c l w v r u) : W.hasBases c w = (.ok false, v) → Based l v (.ok r) u → Based (c :: l) w (.ok r) u
  | later (c l w b v e u) : W.hasBases c w = (.ok b, v) → Based l v (.error e) u → Based (c :: l) w (.error e) u
/-- `x` is the only one that refers to `o` and is a `P`; the exception, or none or more than one -/
inductive Only (P : Nat → Bool) (o : Nat) (w : ω) : R (Option Nat) → ω → Prop
  | one (l v x) : W.referrers o w = (.ok l, v) → l.filter P = [x] → Only P o w (.ok (some x)) v
  | not (l v) : W.referrers o w = (.ok l, v) → (l.filter P).length ≠ 1 → Only P o w (.ok none) v
  | bad (e v) : W.referrers o w = (.error e, v) → Only P o w (.error e) v
/-- The class of a code object: there is one function with this code, one dict that refers to the function, and one object with a `__bases__` that refers to the dict. If there is not exactly one, the search ends there without a class. -/
inductive Class (code : Nat) (w : ω) : R (Option Txt) → ω → Prop
  | noFunc (v) : Only W W.isFunc code w (.ok none) v → Class code w (.ok none) v
  | funcBad (e v) : Only W W.isFunc code w (.error e) v → Class code w (.error e) v
  | noDict (f v u) : Only W W.isFunc code w (.ok (some f)) v → Only W W.isDict f v (.ok none) u → Class code w (.ok none) u
  | dictBad (f v e u) : Only W W.isFunc code w (.ok (some f)) v → Only W W.isDict f v (.error e) u → Class code w (.error e) u
  | refBad (f v d u e z) : Only W W.isFunc code w (.ok (some f)) v → Only W W.isDict f v (.ok (some d)) u → W.referrers d u = (.error e, z) → Class code w (.error e) z
  | basesBad (f v d u l z e y) : Only W W.isFunc code w (.ok (some f)) v → Only W W.isDict f v (.ok (some d)) u → W.referrers d u = (.ok l, z) → Based W l z (.error e) y → Class code w (.error e) y
  | noClass (f v d u l z r y) : Only W W.isFunc code w (.ok (some f)) v → Only W W.isDict f v (.ok (some d)) u → W.referrers d u = (.ok l, z) → Based W l z (.ok r) y → r.length ≠ 1 → Class code w (.ok none) y
  | found (f v d u l z c y t x) : Only W W.isFunc code w (.ok (some f)) v → Only W W.isDict f v (.ok (some d)) u → W.referrers d u = (.ok l, z) → Based W l z (.ok [c]) y → W.nameOf c y = (t, x) → Class code w (t.map some) x
/-- The answer: the file; None for an empty file name, else the name of the module (`Stem`); the class, if there is one, a dot and the name -/
def Answer (fr : Frame) (cls : Option Txt) (a : Fn) : Prop :=
  a.file = fr.file ∧ (fr.file = [] ∧ a.mod = none ∨ fr.file ≠ [] ∧ ∃ m, a.mod = some m ∧ Stem fr.file m) ∧ (cls = none ∧ a.name = fr.name ∨ ∃ n, cls = some n ∧ a.name = n ++ 46 :: fr.name)
end
abbrev FnOf := ∀ {ω : Type}, Outer ω → Frame → Cache → ω → R Fn × (Cache × ω)
/-- What is in the cache is used, and nothing outside is asked. Else the class is looked for, and kept; None is kept too, also if the search raises. -/
def FunctionLaw (f : FnOf) : Prop := ∀ (ω : Type) (W : Outer ω) fr c w,
  (∀ cls, c.get fr.code = some cls → ∃ a, Answer fr cls a ∧ f W fr c w = (.ok a, (c, w))) ∧
  (fr.code ∉ c.keys → ∀ r v, Class W fr.code w r v →
    (∀ cls, r = .ok cls → ∃ a, Answer fr cls a ∧ f W fr c w = (.ok a, (c ++ [(fr.code, cls)], v))) ∧ ∀ e, r = .error e → f W fr c w = (.error e, (c ++ [(fr.code, none)], v)))

section
variable {ω : Type} (W : Outer ω)
theorem based_eq {l w r v} (h : Based W l w r v) : withBases W l w = (r, v) := by
  induction h with
  | nil => rfl
  | stop _ _ _ _ _ h => simp only [withBases, h]
  | yes _ _ _ _ _ _ h _ ih => simp only [withBases, h, ih, ite_true]
  | no _ _ _ _ _ _ h _ ih => simp only [withBases, h, ih, Bool.false_eq_true, ite_false]
  | later _ _ _ _ _ _ _ h _ ih => simp only [withBases, h, ih]
theorem based_all (l : List Nat) (w : ω) : ∃ r v, Based W l w r v := by
  induction l generalizing w with
  | nil => exact ⟨_, _, .nil w⟩
  | cons c l ih =>
    rcases h : W.hasBases c w with ⟨e | b, v⟩
    · exact ⟨_, _, .stop _ _ _ _ _ h⟩
    · obtain ⟨r | r, u, hr⟩ := ih v
      · exact ⟨_, _, .later _ _ _ _ _ _ _ h hr⟩
      · cases b
        · exact ⟨_, _, .no _ _ _ _ _ _ h hr⟩
        · exact ⟨_, _, .yes _ _ _ _ _ _ h hr⟩
theorem only_all (P) (o : Nat) (w : ω) : ∃ r v, Only W P o w r v := by
  rcases h : W.referrers o w with ⟨e | l, v⟩
  · exact ⟨_, _, .bad e v h⟩
  · by_cases hl : (l.filter P).length = 1
    · obtain ⟨x, hx⟩ := List.length_eq_one_iff.1 hl; exact ⟨_, _, .one l v x h hx⟩
    · exact ⟨_, _, .not l v h hl⟩
theorem class_all (code : Nat) (w : ω) : ∃ r v, Class W code w r v := by
  obtain ⟨e | _ | f, v, h1⟩ := only_all W W.isFunc code w
  · exact ⟨_, _, .funcBad e v h1⟩
  · exact ⟨_, _, .noFunc v h1⟩
  · obtain ⟨e | _ | d, u, h2⟩ := only_all W W.isDict f v
    · exact ⟨_, _, .dictBad f v e u h1 h2⟩
    · exact ⟨_, _, .noDict f v u h1 h2⟩
    · rcases h3 : W.referrers d u with ⟨e | l, z⟩
      · exact ⟨_, _, .refBad f v d u e z h1 h2 h3⟩
      · obtain ⟨e | r, y, h4⟩ := based_all W l z
        · exact ⟨_, _, .basesBad f v d u l z e y h1 h2 h3 h4⟩
        · by_cases hl : r.length = 1
          · obtain ⟨c, rfl⟩ := List.length_eq_one_iff.1 hl
            exact ⟨_, _, .found f v d u l z c y _ _ h1 h2 h3 h4 rfl⟩
          · exact ⟨_, _, .noClass f v d u l z r y h1 h2 h3 h4 hl⟩
theorem class_eq {code w r v} (h : Class W code w r v) : classOf W code w = (r, v) := by
  have one : ∀ {P o w x v}, Only W P o w (.ok (some x)) v → ∃ l, W.referrers o w = (.ok l, v) ∧ l.filter P = [x] := fun h => by cases h with | one l v x a b => exact ⟨l, a, b⟩
  have no : ∀ {P o w v}, Only W P o w (.ok none) v → ∃ l, W.referrers o w = (.ok l, v) ∧ (l.filter P).length ≠ 1 := fun h => by cases h with | not l v a b => exact ⟨l, a, b⟩
  have bad : ∀ {P o w e v}, Only W P o w (.error e) v → W.referrers o w = (.error e, v) := fun h => by cases h with | bad e v a => exact a
  unfold classOf
  cases h with
  | noFunc v h => obtain ⟨l, a, b⟩ := no h; simp only [a]; generalize List.filter W.isFunc l = m at b ⊢; rcases m with _ | ⟨x, _ | ⟨y, m⟩⟩; rfl; exact absurd rfl b; rfl
  | funcBad e v h => simp only [bad h]
  | noDict f v u h g => obtain ⟨l, a, b⟩ := one h; obtain ⟨l', a', b'⟩ := no g; simp only [a, b, a']; generalize List.filter W.isDict l' = m at b' ⊢; rcases m with _ | ⟨x, _ | ⟨y, m⟩⟩; rfl; exact absurd rfl b'; rfl
  | dictBad f v e u h g => obtain ⟨l, a, b⟩ := one h; simp only [a, b, bad g]
  | refBad f v d u e z h g k => obtain ⟨l, a, b⟩ := one h; obtain ⟨l', a', b'⟩ := one g; simp only [a, b, a', b', k]
  | basesBad f v d u l z e y h g k m => obtain ⟨l, a, b⟩ := one h; obtain ⟨l', a', b'⟩ := one g; simp only [a, b, a', b', k, based_eq W m]
  | noClass f v d u l z r y h g k m n =>
    obtain ⟨l, a, b⟩ := one h; obtain ⟨l', a', b'⟩ := one g; simp only [a, b, a', b', k, based_eq W m]
    match r, n with
    | [], _ => rfl
    | _ :: _ :: _, _ => rfl
    | [_], n => exact absurd rfl n
  | found f v d u l z c y t x h g k m n =>
    obtain ⟨l, a, b⟩ := one h; obtain ⟨l', a', b'⟩ := one g; simp only [a, b, a', b', k, based_eq W m, n]
    cases t <;> rfl
end
theorem set_set {K V : Type} [DecidableEq K] (c : Dict K V) (k : K) (x y : V) (h : k ∉ c.keys) : (c ++ [(k, x)]).set k y = c ++ [(k, y)] := by
  induction c with
  | nil => simp [Dict.set]
  | cons p c ih =>
    simp only [Dict.keys, List.map_cons, List.mem_cons, not_or] at h
    have := ih h.2
    simp [Dict.set, Ne.symm h.1, this]
theorem answer_is (fr : Frame) (cls : Option Txt) : Answer fr cls ⟨fr.file, if fr.file.isEmpty then none else some (modnameT fr.file), match cls with | some n => n ++ tx "." ++ fr.name | none => fr.name⟩ := by
  refine ⟨rfl, ?_, ?_⟩
  · by_cases h : fr.file = []
    · exact .inl ⟨h, by simp [h]⟩
    · exact .inr ⟨h, modnameT fr.file, by simp [h], stem_text _⟩
  · cases cls with
    | none => exact .inl ⟨rfl, rfl⟩
    | some n => refine .inr ⟨n, rfl, ?_⟩; show n ++ [46] ++ fr.name = _; simp
theorem function_law : FunctionLaw @functionOf := by
  intro ω W fr c w
  refine ⟨fun cls h => ⟨_, answer_is fr cls, ?_⟩, fun h r v hc => ⟨fun cls hr => ⟨_, answer_is fr cls, ?_⟩, fun e hr => ?_⟩⟩
  · simp only [functionOf, h]
  · subst hr
    simp only [functionOf, get_none c _ h, class_eq W hc, set_new c _ _ h]
    cases cls with
    | none => try rfl
    | some n => dsimp only; rw [set_set c _ _ _ h]
  · subst hr
    simp only [functionOf, get_none c _ h, class_eq W hc, set_new c _ _ h]
theorem answer_one {fr cls a b} (h : Answer fr cls a) (g : Answer fr cls b) : a = b := by
  obtain ⟨a1, a2, a3⟩ := a; obtain ⟨b1, b2, b3⟩ := b
  obtain ⟨h1, h2, h3⟩ := h; obtain ⟨g1, g2, g3⟩ := g
  dsimp only at h1 h2 h3 g1 g2 g3
  subst h1 g1
  have e2 : a2 = b2 := by
    rcases h2 with ⟨h, rfl⟩ | ⟨h, m, rfl, s⟩ <;> rcases g2 with ⟨g, rfl⟩ | ⟨g, n, rfl, t⟩
    · rfl
    · exact absurd h g
    · exact absurd g h
    · rw [stem_unique s t]
  have e3 : a3 = b3 := by
    rcases h3 with ⟨rfl, rfl⟩ | ⟨n, rfl, rfl⟩ <;> rcases g3 with ⟨g, rfl⟩ | ⟨m, g, rfl⟩ <;> cases g <;> rfl
  rw [e2, e3]
theorem get_mem {K V : Type} [DecidableEq K] (d : Dict K V) (k : K) (h : k ∈ d.keys) : ∃ v, d.get k = some v := by
  induction d with
  | nil => cases h
  | cons p d ih =>
    unfold Dict.get
    by_cases e : p.1 = k
    · exact ⟨p.2, by simp [e]⟩
    · simp only [Dict.keys, List.map_cons, List.mem_cons] at h
      obtain ⟨x, hx⟩ := ih (h.resolve_left (Ne.symm e)); exact ⟨x, by simp [e, hx]⟩
/-- The law has one solution. -/
theorem function_one {f g : FnOf} (h : FunctionLaw @f) (h' : FunctionLaw @g) {ω : Type} (W : Outer ω) (fr c w) : f W fr c w = g W fr c w := by
  obtain ⟨h1, h2⟩ := h ω W fr c w
  obtain ⟨g1, g2⟩ := h' ω W fr c w
  by_cases hk : fr.code ∈ c.keys
  · obtain ⟨cls, hc⟩ := get_mem c _ hk
    obtain ⟨a, ha, h1⟩ := h1 cls hc
    obtain ⟨b, hb, g1⟩ := g1 cls hc
    rw [h1, g1, answer_one ha hb]
  · obtain ⟨r, v, hr⟩ := class_all W fr.code w
    obtain ⟨a1, a2⟩ := h2 hk r v hr
    obtain ⟨b1, b2⟩ := g2 hk r v hr
    cases r with
    | error e => rw [a2 e rfl, b2 e rfl]
    | ok cls =>
      obtain ⟨a, ha, a1⟩ := a1 cls rfl
      obtain ⟨b, hb, b1⟩ := b1 cls rfl
      rw [a1, b1, answer_one ha hb]

/-! ### `globaltrace_trackcallers` and `globaltrace_countfuncs` -/

/-- `_callers` or `_calledfuncs`, and the cache -/
abbrev Hook (K : Type) := ∀ {ω : Type}, Outer ω → Txt → Dict K Int → Cache → ω → R Unit × (Dict K Int × Cache × ω)
def noCode : Exc := .raised (tx "AttributeError") (tx "'NoneType' object has no attribute 'f_code'")
section
variable {ω : Type} (W : Outer ω)
/-- `globaltrace_trackcallers`, :511-520, for a frame and its `f_back`, which can be None. It has no `return`. -/
def trackcallers (fr : Frame) (back : Option Frame) (why : Txt) (d : Dict (Fn × Fn) Int) (c : Cache) (w : ω) : R Unit × (Dict (Fn × Fn) Int × Cache × ω) :=
  if why = tx "call" then
    match functionOf W fr c w with
    | (.error e, s) => (.error e, (d, s))
    | (.ok this, (c, w)) => match back with
      | none => (.error noCode, (d, c, w))
      | some b => match functionOf W b c w with
        | (.error e, s) => (.error e, (d, s))
        | (.ok parent, s) => (.ok (), (d.set (parent, this) 1, s))
  else (.ok (), (d, c, w))
/-- `globaltrace_countfuncs`, :522-529 -/
def countfuncs (fr : Frame) (why : Txt) (d : Dict Fn Int) (c : Cache) (w : ω) : R Unit × (Dict Fn Int × Cache × ω) :=
  if why = tx "call" then
    match functionOf W fr c w with
    | (.error e, s) => (.error e, (d, s))
    | (.ok this, s) => (.ok (), (d.set this 1, s))
  else (.ok (), (d, c, w))
end
/-- `d` with the key `k`, whose value is 1; the others and their order stay, a new key is the last one. -/
def Marked {K : Type} [DecidableEq K] (d : Dict K Int) (k : K) (e : Dict K Int) : Prop :=
  e.keys = (if k ∈ d.keys then d.keys else d.keys ++ [k]) ∧ e.get k = some 1 ∧ ∀ j, j ≠ k → e.get j = d.get j
abbrev TrackFn := ∀ {ω : Type}, Outer ω → Frame → Option Frame → Txt → Dict (Fn × Fn) Int → Cache → ω → R Unit × (Dict (Fn × Fn) Int × Cache × ω)
abbrev CountsFn := ∀ {ω : Type}, Outer ω → Frame → Txt → Dict Fn Int → Cache → ω → R Unit × (Dict Fn Int × Cache × ω)
/-- For `g` as `file_module_function_of`: only a call counts. First the function that is called, then the one that called it, with the cache that the first left; the pair of caller and called is marked. -/
def TrackLaw (f : TrackFn) : Prop := ∀ (g : FnOf), FunctionLaw @g → ∀ (ω : Type) (W : Outer ω) fr back why d c w,
  (why ≠ tx "call" → f W fr back why d c w = (.ok (), (d, c, w))) ∧
  (why = tx "call" → (∀ e s, g W fr c w = (.error e, s) → f W fr back why d c w = (.error e, (d, s))) ∧
    ∀ this c1 w1, g W fr c w = (.ok this, (c1, w1)) →
      (back = none → f W fr back why d c w = (.error noCode, (d, c1, w1))) ∧
      ∀ b, back = some b → (∀ e s, g W b c1 w1 = (.error e, s) → f W fr back why d c w = (.error e, (d, s))) ∧
        ∀ parent s, g W b c1 w1 = (.ok parent, s) → ∃ d', Marked d (parent, this) d' ∧ f W fr back why d c w = (.ok (), (d', s)))
def CountsLaw (f : CountsFn) : Prop := ∀ (g : FnOf), FunctionLaw @g → ∀ (ω : Type) (W : Outer ω) fr why d c w,
  (why ≠ tx "call" → f W fr why d c w = (.ok (), (d, c, w))) ∧
  (why = tx "call" → (∀ e s, g W fr c w = (.error e, s) → f W fr why d c w = (.error e, (d, s))) ∧
    ∀ this s, g W fr c w = (.ok this, s) → ∃ d', Marked d this d' ∧ f W fr why d c w = (.ok (), (d', s)))
theorem marked_set {K : Type} [DecidableEq K] (d : Dict K Int) (k : K) : Marked d k (d.set k 1) := by
  have h1 := keys_set d k 1
  have h2 := fold_one [(k, 1)] d
  refine ⟨h1, by simpa [Dict.keys] using h2 k, fun j hj => by simpa [Dict.keys, hj] using h2 j⟩
theorem track_law : TrackLaw @trackcallers := by
  intro g hg ω W fr back why d c w
  have e : ∀ fr c w, g W fr c w = functionOf W fr c w := fun _ _ _ => function_one hg function_law W _ _ _
  simp only [e]
  refine ⟨fun h => if_neg h, fun h => ⟨fun e s h1 => ?_, fun this c1 w1 h1 => ⟨fun hb => ?_, fun b hb => ⟨fun e s h2 => ?_, fun parent s h2 => ⟨_, marked_set d _, ?_⟩⟩⟩⟩⟩
  · simp only [trackcallers, if_pos h, h1]
  · simp only [trackcallers, if_pos h, h1, hb]
  · simp only [trackcallers, if_pos h, h1, hb, h2]
  · simp only [trackcallers, if_pos h, h1, hb, h2]
theorem counts_law : CountsLaw @countfuncs := by
  intro g hg ω W fr why d c w
  have e : ∀ fr c w, g W fr c w = functionOf W fr c w := fun _ _ _ => function_one hg function_law W _ _ _
  simp only [e]
  refine ⟨fun h => if_neg h, fun h => ⟨fun e s h1 => ?_, fun this s h1 => ⟨_, marked_set d _, ?_⟩⟩⟩
  · simp only [countfuncs, if_pos h, h1]
  · simp only [countfuncs, if_pos h, h1]

/-! ### `globaltrace_lt` -/

section
variable {ω : Type} (W : Outer ω)
/-- `print(*args, end=fin)` on `sys.stdout`: one `write` after another -/
def says : List Txt → ω → Option Exc × ω
  | [], w => (none, w)
  | t :: l, w => match W.write t w with | (some e, w) => (some e, w) | (none, w) => says l w
def truthO (x : Ob) (w : ω) : R Bool × ω := match x with
  | .none => (.ok false, w) | .num n => (.ok (decide (n ≠ 0)), w) | .txt t => (.ok (!t.isEmpty), w) | .obj n => W.truth n w
def noLocal : Exc := .raised (tx "AttributeError") (tx "'Trace' object has no attribute 'localtrace'")
def noPath : Exc := .typeError (tx "expected str, bytes or os.PathLike object, not int")
/-- `return self.localtrace` -/
def locOf (t : Tracer) : R (Option Local) := match t.loc with | some l => .ok (some l) | none => .error noLocal
/-- `globaltrace_lt`, :531-552: None or `self.localtrace` -/
def globalLt (t : Tracer) (fr : Frame) (why : Txt) (w : ω) : R (Option Local) × (Tracer × ω) :=
  if why = tx "call" then
    match fr.gfile with
    | .none => (.ok none, (t, w))
    | .num n => if n ≠ 0 then (.error noPath, (t, w)) else (.ok none, (t, w))
    | .txt file =>
      if file.isEmpty then (.ok none, (t, w)) else
      let m := modnameT file
      let r := names t.ignore (some file) m
      let t := { t with ignore := r.2 }
      if r.1 = 0 then
        match truthO W t.trace w with
        | (.error e, w) => (.error e, (t, w))
        | (.ok b, w) =>
          match (if b then says W [tx " --- modulename: " ++ m ++ tx ", funcname: " ++ fr.name, [10]] w else (none, w)) with
          | (some e, w) => (.error e, (t, w))
          | (none, w) => (locOf t, (t, w))
      else (.ok none, (t, w))
  else (.ok none, (t, w))
end
abbrev LtFn := ∀ {ω : Type}, Outer ω → Tracer → Frame → Txt → ω → R (Option Local) × (Tracer × ω)
/-- The answer of `return self.localtrace` -/
def Gives (t : Tracer) (r : R (Option Local)) : Prop := (∃ l, t.loc = some l ∧ r = .ok (some l)) ∨ t.loc = none ∧ r = .error noLocal
/-- None, with nothing done, for another event, and without a file (None, '' or 0). For an int: the TypeError of `os.path`. Else `_Ignore.names` (`NamesLaw`) is asked with the file and its module; what it learns is kept. An ignored module gives None; for another one the line is printed if `self.trace` is true, and the answer is `self.localtrace`. -/
def LtLaw (f : LtFn) : Prop := ∀ (ω : Type) (W : Outer ω) (t : Tracer) fr why w,
  (why ≠ tx "call" ∨ fr.gfile = .none ∨ fr.gfile = .txt [] ∨ fr.gfile = .num 0 → f W t fr why w = (.ok none, (t, w))) ∧
  (why = tx "call" → ∀ n, fr.gfile = .num n → n ≠ 0 → f W t fr why w = (.error noPath, (t, w))) ∧
  (why = tx "call" → ∀ file, fr.gfile = .txt file → file ≠ [] → ∀ g, NamesLaw g → ∀ m, Stem file m → ∀ ig n, g t.ignore (some file) m = (n, ig) →
    (n ≠ 0 → f W t fr why w = (.ok none, ({ t with ignore := ig }, w))) ∧
    (n = 0 → (∀ e v, truthO W t.trace w = (.error e, v) → f W t fr why w = (.error e, ({ t with ignore := ig }, v))) ∧
      (∀ v, truthO W t.trace w = (.ok false, v) → ∃ r, Gives t r ∧ f W t fr why w = (r, ({ t with ignore := ig }, v))) ∧
      ∀ v, truthO W t.trace w = (.ok true, v) → ∀ x u, Steps [W.write (tx " --- modulename: " ++ m ++ tx ", funcname: " ++ fr.name), W.write [10]] v x u →
        (∀ e, x = some e → f W t fr why w = (.error e, ({ t with ignore := ig }, u))) ∧
        (x = none → ∃ r, Gives t r ∧ f W t fr why w = (r, ({ t with ignore := ig }, u)))))
theorem says_eq {ω : Type} (W : Outer ω) (l : List Txt) {w x v} (h : Steps (l.map W.write) w x v) : says W l w = (x, v) := by
  induction l generalizing w with
  | nil => cases h; rfl
  | cons t l ih =>
    cases h with
    | next _ _ _ v _ _ g g' => simp only [says, g, ih g']
    | stop _ _ _ _ _ g => simp only [says, g]
theorem gives_loc (t : Tracer) : Gives t (locOf t) := by
  unfold Gives locOf
  rcases t.loc with _ | l
  · exact .inr ⟨rfl, rfl⟩
  · exact .inl ⟨l, rfl, rfl⟩
theorem gives_one {t r r'} (h : Gives t r) (g : Gives t r') : r = r' := by
  rcases h with ⟨l, h, rfl⟩ | ⟨h, rfl⟩ <;> rcases g with ⟨l', g, rfl⟩ | ⟨g, rfl⟩ <;> rw [h] at g <;> cases g <;> rfl
theorem names_same {f} (h : NamesLaw f) (s g m) : f s g m = names s g m := by
  obtain ⟨h1, h2⟩ := h s g m
  obtain ⟨g1, g2⟩ := names_law s g m
  cases e : s.known.get m with
  | some v => rw [h1 v e, g1 v e]
  | none =>
    have hk : m ∉ s.known.keys := fun hm => by obtain ⟨v, hv⟩ := get_mem _ _ hm; rw [e] at hv; cases hv
    obtain ⟨a1, a2, a3⟩ := h2 hk
    obtain ⟨b1, b2, b3⟩ := g2 hk
    have : (f s g m).1 = (names s g m).1 := by by_cases hi : Ignored s g m
                                               · rw [a1 hi, b1 hi]
                                               · rw [a2 hi, b2 hi]
    exact Prod.ext this (by rw [a3, b3, this])
theorem lt_law : LtLaw @globalLt := by
  intro ω W t fr why w
  refine ⟨fun h => ?_, fun h n hf hn => ?_, fun h file hf hn g hg m hm ig n hi => ?_⟩
  · unfold globalLt
    by_cases hw : why = tx "call"
    · rw [if_pos hw]
      rcases h with h | h | h | h
      · exact absurd hw h
      all_goals (rw [h]; try rfl)
    · rw [if_neg hw]
  · simp only [globalLt, if_pos h, hf, if_pos hn]
  · obtain rfl := stem_unique hm (stem_text file)
    rw [names_same hg] at hi
    have he : file.isEmpty = false := by simpa using hn
    refine ⟨fun h0 => ?_, fun h0 => ⟨fun e v ht => ?_, fun v ht => ⟨_, gives_loc t, ?_⟩, fun v ht x u hs => ⟨fun e hx => ?_, fun hx => ⟨_, gives_loc t, ?_⟩⟩⟩⟩
    · simp only [globalLt, if_pos h, hf, he, Bool.false_eq_true, ite_false, hi, h0]
    · simp only [globalLt, if_pos h, hf, he, Bool.false_eq_true, ite_false, hi, h0, ite_true, ht]
    · simp only [globalLt, if_pos h, hf, he, Bool.false_eq_true, ite_false, hi, h0, ite_true, ht]; rfl
    · simp only [globalLt, if_pos h, hf, he, Bool.false_eq_true, ite_false, hi, h0, ite_true, ht, says_eq W [tx " --- modulename: " ++ modnameT file ++ tx ", funcname: " ++ fr.name, [10]] hs, hx]
    · simp only [globalLt, if_pos h, hf, he, Bool.false_eq_true, ite_false, hi, h0, ite_true, ht, says_eq W [tx " --- modulename: " ++ modnameT file ++ tx ", funcname: " ++ fr.name, [10]] hs, hx]; rfl

/-! ### `localtrace_trace_and_count` and `localtrace_trace` -/

/-- `'%.2f' % x`; an int that no float can hold is refused. -/
def fix2 (a : Num) : R Txt :=
  let x := a.toF
  if (match a with | .i _ => x.isInf | _ => false) then .error noFloat else
  if x.isNaN then .ok (tx "nan") else
  let s : Txt := if x.sign then [45] else []
  if x.isInf then .ok (s ++ tx "inf") else
  let m := halfEven (x.abs.toRat * 100)
  .ok (s ++ digits (m / 100) ++ [46, 48 + m / 10 % 10, 48 + m % 10])
/-- `now - start` -/
def since (now start : Num) : R Num := match now, start with
  | .i n, .f _ => if (F64.ofInt n).isInf then .error noFloat else .ok (now.sub start)
  | .f _, .i n => if (F64.ofInt n).isInf then .error noFloat else .ok (now.sub start)
  | _, _ => .ok (now.sub start)
def Zero : Num → Bool | .i n => decide (n = 0) | .f x => decide (x.isNaN = false ∧ x.isInf = false ∧ x.toRat = 0)
section
variable {ω : Type} (W : Outer ω)
/-- :561-570 and :579-587: the time, if there is a start, and the line -/
def showLine (start : Option Num) (file : Txt) (line : Int) (w : ω) : R Unit × ω :=
  let rest (w : ω) : R Unit × ω := match W.getline file line w with
    | (.error e, w) => (.error e, w)
    | (.ok l, w) => match decR line with
      | .error e => (.error e, w)
      | .ok n =>
        match says W (piece [basename file ++ 40 :: (n ++ [41])] []) w with
        | (some e, w) => (.error e, w)
        | (none, w) => match says W (if l.isEmpty then piece [] else piece [tx ": ", l] []) w with
          | (some e, w) => (.error e, w)
          | (none, w) => (.ok (), w)
  match start with
  | none => rest w
  | some s => if Zero s then rest w else match W.clock w with
    | (.error e, w) => (.error e, w)
    | (.ok n, w) => match since n s with
      | .error e => (.error e, w)
      | .ok d => match fix2 d with
        | .error e => (.error e, w)
        | .ok t => match says W (piece [t] [32]) w with
          | (some e, w) => (.error e, w)
          | (none, w) => rest w
/-- `localtrace_trace`, :573-588 -/
def localTrace (t : Tracer) (fr : Frame) (why : Txt) (w : ω) : R (Option Local) × (Tracer × ω) :=
  if why = tx "line" then match showLine W t.start fr.file fr.line w with
    | (.error e, w) => (.error e, (t, w))
    | (.ok _, w) => (locOf t, (t, w))
  else (locOf t, (t, w))
/-- `localtrace_trace_and_count`, :554-571 -/
def localTraceCount (t : Tracer) (fr : Frame) (why : Txt) (w : ω) : R (Option Local) × (Tracer × ω) :=
  if why = tx "line" then
    let t := { t with counts := t.counts.set (fr.file, fr.line) ((t.counts.get (fr.file, fr.line)).getD 0 + 1) }
    match showLine W t.start fr.file fr.line w with
    | (.error e, w) => (.error e, (t, w))
    | (.ok _, w) => (locOf t, (t, w))
  else (locOf t, (t, w))

/-- The time is printed if there is a start that is not 0: the clock is read, the difference to two digits is written, then a space. -/
inductive TimeShown (start : Option Num) (w : ω) : Option Exc → ω → Prop
  | off : (start = none ∨ ∃ s, start = some s ∧ Zero s = true) → TimeShown start w none w
  | clock (s e v) : start = some s → Zero s = false → W.clock w = (.error e, v) → TimeShown start w (some e) v
  | text (s n v e) : start = some s → Zero s = false → W.clock w = (.ok n, v) → (since n s).bind fix2 = .error e → TimeShown start w (some e) v
  | shown (s n v t x u) : start = some s → Zero s = false → W.clock w = (.ok n, v) → (since n s).bind fix2 = .ok t → Steps [W.write t, W.write [32]] v x u → TimeShown start w x u
/-- What is written about a line: the last component of the file and the number, then the text of the line behind a colon, or an end of line if there is none -/
def lineTexts (base number l : Txt) : List Txt := [base ++ 40 :: (number ++ [41]), []] ++ if l = [] then [[10]] else [tx ": ", [32], l, []]
/-- First the time, then `linecache.getline`, then the line. An exception ends it. -/
inductive Shown (start : Option Num) (file : Txt) (line : Int) (w : ω) : Option Exc → ω → Prop
  | time (e v) : TimeShown W start w (some e) v → Shown start file line w (some e) v
  | getline (v e u) : TimeShown W start w none v → W.getline file line v = (.error e, u) → Shown start file line w (some e) u
  | long (v l u) : TimeShown W start w none v → W.getline file line v = (.ok l, u) → Long line → Shown start file line w (some tooLong) u
  | line (v l u b x z) : TimeShown W start w none v → W.getline file line v = (.ok l, u) → ¬Long line → PyLean.TextLibs.Path.PxTailShape file b → Steps ((lineTexts b (dec line) l).map W.write) u x z → Shown start file line w x z
end
/-- `e` is `d` with `n` for the key `k`: the others and their order stay, a new key is the last one. -/
def Put {K : Type} [DecidableEq K] (d : Dict K Int) (k : K) (n : Int) (e : Dict K Int) : Prop :=
  e.keys = (if k ∈ d.keys then d.keys else d.keys ++ [k]) ∧ e.get k = some n ∧ ∀ j, j ≠ k → e.get j = d.get j
/-- For another event nothing is done. For a line it is shown, and for `counted` its count is one more before that, also if showing it raises. The answer is `self.localtrace`. -/
def LocalLaw (counted : Bool) (f : LtFn) : Prop := ∀ (ω : Type) (W : Outer ω) (t : Tracer) fr why w,
  (why ≠ tx "line" → ∃ r, Gives t r ∧ f W t fr why w = (r, (t, w))) ∧
  (why = tx "line" → ∀ x v, Shown W t.start fr.file fr.line w x v → ∃ c,
    (counted = false → c = t.counts) ∧
    (counted = true → Put t.counts (fr.file, fr.line) ((t.counts.get (fr.file, fr.line)).getD 0 + 1) c) ∧
    (∀ e, x = some e → f W t fr why w = (.error e, ({ t with counts := c }, v))) ∧ (x = none → ∃ r, Gives t r ∧ f W t fr why w = (r, ({ t with counts := c }, v))))
theorem says_append {ω : Type} (W : Outer ω) (a b : List Txt) (w : ω) : says W (a ++ b) w = match says W a w with | (some e, w) => (some e, w) | (none, w) => says W b w := by
  induction a generalizing w with
  | nil => rfl
  | cons t a ih =>
    simp only [List.cons_append, says]
    rcases W.write t w with ⟨_ | e, v⟩
    · exact ih v
    · rfl
theorem base_is (f : Txt) : PyLean.TextLibs.Path.PxTailShape f (basename f) := by
  refine ⟨(f.reverse.dropWhile (· != 47)).reverse, ?_, ?_, ?_⟩
  · unfold basename; rw [← List.reverse_append, List.takeWhile_append_dropWhile, List.reverse_reverse]
  · unfold basename; intro h
    have h := List.mem_reverse.1 h
    generalize f.reverse = l at h
    induction l with
    | nil => simp at h
    | cons c l ih =>
      by_cases hc : c = 47
      · subst hc; simp at h
      · simp only [List.takeWhile_cons, bne_iff_ne, ne_eq, hc, not_false_eq_true, ite_true, List.mem_cons] at h
        rcases h with h | h
        · exact hc h.symm
        · exact ih h
  · generalize f.reverse = l
    induction l with
    | nil => exact .inl rfl
    | cons c l ih =>
      by_cases hc : c = 47
      · subst hc; right; simp
      · simpa [List.dropWhile_cons, hc] using ih
def ended : Option Exc → R Unit | some e => .error e | none => .ok ()
theorem shown_eq {ω : Type} (W : Outer ω) {start file line w x v} (h : Shown W start file line w x v) : showLine W start file line w = (ended x, v) := by
  let rest (w : ω) : R Unit × ω := match W.getline file line w with
    | (.error e, w) => (.error e, w)
    | (.ok l, w) => match decR line with
      | .error e => (.error e, w)
      | .ok n =>
        match says W (piece [basename file ++ 40 :: (n ++ [41])] []) w with
        | (some e, w) => (.error e, w)
        | (none, w) => match says W (if l.isEmpty then piece [] else piece [tx ": ", l] []) w with
          | (some e, w) => (.error e, w)
          | (none, w) => (.ok (), w)
  have ht : ∀ {y u}, TimeShown W start w y u → showLine W start file line w = match y with | some e => (.error e, u) | none => rest u := by
    intro y u h
    cases h with
    | off h => rcases h with rfl | ⟨s, rfl, hz⟩
               · rfl
               · unfold showLine; dsimp only; rw [if_pos hz]
    | clock s e v h1 h2 h3 => subst h1; simp only [showLine, h2, h3, Bool.false_eq_true, ite_false]
    | text s n v e h1 h2 h3 h4 =>
      subst h1; simp only [showLine, h2, h3, Bool.false_eq_true, ite_false]
      cases hd : since n s with
      | error e' => rw [hd] at h4; cases h4; rfl
      | ok d => rw [hd] at h4; have h4 : fix2 d = .error e := h4; simp only [h4]
    | shown s n v t x u h1 h2 h3 h4 h5 =>
      subst h1; simp only [showLine, h2, h3, Bool.false_eq_true, ite_false]
      cases hd : since n s with
      | error e' => rw [hd] at h4; cases h4
      | ok d =>
        rw [hd] at h4; have h4 : fix2 d = .ok t := h4
        simp only [h4]
        rw [show piece [t] [32] = [t, [32]] from rfl, says_eq W [t, [32]] h5]
        cases y <;> rfl
  cases h with
  | time e v h => rw [ht h]; rfl
  | getline v e u h g => rw [ht h]; simp only [rest, g]; rfl
  | long v l u h g k => rw [ht h]; simp only [rest, g, decR, if_pos k]; rfl
  | line v l u b x z h g k hb hs =>
    rw [ht h]; simp only [rest, g, decR, if_neg k]
    obtain rfl := PyLean.TextLibs.Path.tail_unique hb (base_is file)
    have h1 := says_eq W _ hs
    unfold lineTexts at h1
    rw [says_append] at h1
    rw [show piece [basename file ++ 40 :: (dec line ++ [41])] [] = [basename file ++ 40 :: (dec line ++ [41]), []] from rfl]
    rcases h2 : says W [basename file ++ 40 :: (dec line ++ [41]), []] u with ⟨_ | e, u'⟩ <;> rw [h2] at h1
    · dsimp only at h1 ⊢
      have hl : (if l.isEmpty then piece [] else piece [tx ": ", l] []) = (if l = [] then [[10]] else [tx ": ", [32], l, []]) := by cases l <;> rfl
      rw [hl, h1]; cases x <;> rfl
    · cases h1; rfl
theorem shown_all {ω : Type} (W : Outer ω) (start file line w) : ∃ x v, Shown W start file line w x v := by
  have ht : ∃ y u, TimeShown W start w y u := by
    cases start with
    | none => exact ⟨_, _, .off (.inl rfl)⟩
    | some s =>
      cases hz : Zero s with
      | true => exact ⟨_, _, .off (.inr ⟨s, rfl, hz⟩)⟩
      | false =>
        rcases hc : W.clock w with ⟨e | n, v⟩
        · exact ⟨_, _, .clock s e v rfl hz hc⟩
        · cases ht : (since n s).bind fix2 with
          | error e => exact ⟨_, _, .text s n v e rfl hz hc ht⟩
          | ok t => obtain ⟨x, u, h⟩ := steps_all ω [W.write t, W.write [32]] v; exact ⟨_, _, .shown s n v t x u rfl hz hc ht h⟩
  obtain ⟨_ | e, u, h⟩ := ht
  · rcases hg : W.getline file line u with ⟨e | l, z⟩
    · exact ⟨_, _, .getline u e z h hg⟩
    · by_cases hl : Long line
      · exact ⟨_, _, .long u l z h hg hl⟩
      · obtain ⟨x, y, hs⟩ := steps_all ω ((lineTexts (basename file) (dec line) l).map W.write) z
        exact ⟨_, _, .line u l z _ x y h hg hl (base_is file) hs⟩
  · exact ⟨_, _, .time e u h⟩
theorem local_law : LocalLaw false @localTrace := by
  intro ω W t fr why w
  refine ⟨fun h => ⟨_, gives_loc t, by simp only [localTrace, if_neg h]⟩, fun h x v hs => ⟨t.counts, fun _ => rfl, (fun h => by cases h), fun e he => ?_, fun he => ⟨_, gives_loc t, ?_⟩⟩⟩
  · subst he; simp only [localTrace, if_pos h, shown_eq W hs, ended]
  · subst he; simp only [localTrace, if_pos h, shown_eq W hs, ended]
theorem get_set {K V : Type} [DecidableEq K] (d : Dict K V) (k : K) (v : V) : (d.set k v).get k = some v := by
  induction d with
  | nil => simp [Dict.set, Dict.get]
  | cons p d ih => by_cases h : p.1 = k <;> simp [Dict.set, Dict.get, h, ih]
theorem get_set_ne {K V : Type} [DecidableEq K] (d : Dict K V) (k : K) (v : V) (j : K) (hj : j ≠ k) : (d.set k v).get j = d.get j := by
  induction d with
  | nil => simp [Dict.set, Dict.get, Ne.symm hj]
  | cons p d ih =>
    by_cases h : p.1 = k
    · subst h; simp [Dict.set, Dict.get, Ne.symm hj]
    · simp [Dict.set, Dict.get, h, ih]
theorem count_up {K : Type} [DecidableEq K] (d : Dict K Int) (k : K) (n : Int) : Put d k n (d.set k n) :=
  ⟨keys_set d k n, get_set d k n, fun j hj => get_set_ne d k n j hj⟩
theorem localCount_law : LocalLaw true @localTraceCount := by
  intro ω W t fr why w
  refine ⟨fun h => ⟨_, gives_loc t, by simp only [localTraceCount, if_neg h]⟩, fun h x v hs => ⟨_, (fun h => by cases h), fun _ => count_up t.counts _ _, fun e he => ?_, fun he => ⟨_, gives_loc t, ?_⟩⟩⟩
  · subst he; simp only [localTraceCount, if_pos h, shown_eq W hs, ended]
  · subst he; simp only [localTraceCount, if_pos h, shown_eq W hs, ended]; rfl

/-! ### Wrong functions -/

/-- Code 1 has the function 10, of the dict 20, of the class 30 with the name "C"; code 2 has two functions; code 3 none, code 4 a function without a dict; `gc.get_referrers(5)` raises. What is asked and written is logged. The clock gives 7; line 1 of a file is "x". -/
def HW : Outer (List Nat) where
  referrers n w := (if n = 5 then .error (.ext 1) else .ok (if n = 1 then [10, 99] else if n = 2 then [10, 11] else if n = 4 then [12] else if n = 10 then [20] else if n = 20 then [30] else []), w ++ [n])
  isFunc n := n ≥ 10 && n < 20
  isDict n := n ≥ 20 && n < 30
  hasBases n w := (.ok (n = 30), w ++ [n])
  nameOf n w := (.ok [67], w ++ [n])
  write t w := (none, w ++ t)
  clock w := (.ok (.i 7), w ++ [77])
  getline _ n w := (.ok (if n = 1 then [120] else []), w ++ [78])
  truth n w := (.ok (n = 1), w ++ [n])
section
variable {ω : Type} (W : Outer ω)
/-- None in the cache is looked for again; the first of more functions; None is not kept; an empty module for an empty file; the cache never used -/
def wFo1 (fr : Frame) (c : Cache) (w : ω) : R Fn × (Cache × ω) := match c.get fr.code with | some none => functionOf W fr [] w | _ => functionOf W fr c w
def wFo2 (fr : Frame) (c : Cache) (w : ω) : R Fn × (Cache × ω) := functionOf { W with referrers := fun n w => match W.referrers n w with | (.ok l, w) => (.ok ((l.filter W.isFunc).take 1 ++ l.filter (!W.isFunc ·)), w) | r => r } fr c w
def wFo3 (fr : Frame) (c : Cache) (w : ω) : R Fn × (Cache × ω) := let r := functionOf W fr c w; (r.1, (r.2.1.filter (·.2.isSome), r.2.2))
def wFo4 (fr : Frame) (c : Cache) (w : ω) : R Fn × (Cache × ω) := let r := functionOf W fr c w; (r.1.map fun a => { a with mod := some (a.mod.getD []) }, r.2)
def wFo5 (fr : Frame) (c : Cache) (w : ω) : R Fn × (Cache × ω) := functionOf W { fr with code := 0 } c w
/-- Called and caller exchanged; also for a return; the calls counted; the caller first -/
def wTr1 (fr : Frame) (b : Option Frame) (why : Txt) (d : Dict (Fn × Fn) Int) (c : Cache) (w : ω) : R Unit × (Dict (Fn × Fn) Int × Cache × ω) := match b with | some b => trackcallers W b (some fr) why d c w | none => trackcallers W fr b why d c w
def wTr2 (fr : Frame) (b : Option Frame) (why : Txt) (d : Dict (Fn × Fn) Int) (c : Cache) (w : ω) : R Unit × (Dict (Fn × Fn) Int × Cache × ω) := trackcallers W fr b (tx "call") d c w
def wTr3 (fr : Frame) (b : Option Frame) (why : Txt) (d : Dict (Fn × Fn) Int) (c : Cache) (w : ω) : R Unit × (Dict (Fn × Fn) Int × Cache × ω) := let r := trackcallers W fr b why d c w; (r.1, (r.2.1.map fun p => (p.1, p.2 + (d.get p.1).getD 0), r.2.2))
def wTr4 (fr : Frame) (b : Option Frame) (why : Txt) (d : Dict (Fn × Fn) Int) (c : Cache) (w : ω) : R Unit × (Dict (Fn × Fn) Int × Cache × ω) := match b with | none => (.ok (), (d, c, w)) | b => trackcallers W fr b why d c w
/-- The calls counted; for every event; the class left out -/
def wCf1 (fr : Frame) (why : Txt) (d : Dict Fn Int) (c : Cache) (w : ω) : R Unit × (Dict Fn Int × Cache × ω) := let r := countfuncs W fr why d c w; (r.1, (r.2.1.map fun p => (p.1, p.2 + (d.get p.1).getD 0), r.2.2))
def wCf2 (fr : Frame) (why : Txt) (d : Dict Fn Int) (c : Cache) (w : ω) : R Unit × (Dict Fn Int × Cache × ω) := countfuncs W fr (tx "call") d c w
def wCf3 (fr : Frame) (why : Txt) (d : Dict Fn Int) (c : Cache) (w : ω) : R Unit × (Dict Fn Int × Cache × ω) := countfuncs W fr why d (c.set fr.code none) w
/-- An ignored module is traced; printed although `trace` is false; what was learnt is lost; None in place of the AttributeError -/
def wLt1 (t : Tracer) (fr : Frame) (why : Txt) (w : ω) : R (Option Local) × (Tracer × ω) := let r := globalLt W t fr why w; (match r.1 with | .ok none => locOf t | x => x, r.2)
def wLt2 (t : Tracer) (fr : Frame) (why : Txt) (w : ω) : R (Option Local) × (Tracer × ω) := let r := globalLt W { t with trace := .num 1 } fr why w; (r.1, ({ r.2.1 with trace := t.trace }, r.2.2))
def wLt3 (t : Tracer) (fr : Frame) (why : Txt) (w : ω) : R (Option Local) × (Tracer × ω) := let r := globalLt W t fr why w; (r.1, (t, r.2.2))
def wLt4 (t : Tracer) (fr : Frame) (why : Txt) (w : ω) : R (Option Local) × (Tracer × ω) := let r := globalLt W t fr why w; (match r.1 with | .error e => if e = noLocal then .ok none else .error e | x => x, r.2)
/-- Every event shown; the time left out; a line without text written as an empty one -/
def wLo1 (t : Tracer) (fr : Frame) (why : Txt) (w : ω) : R (Option Local) × (Tracer × ω) := localTrace W t fr (tx "line") w
def wLo2 (t : Tracer) (fr : Frame) (why : Txt) (w : ω) : R (Option Local) × (Tracer × ω) := let r := localTrace W { t with start := none } fr why w; (r.1, ({ r.2.1 with start := t.start }, r.2.2))
def wLo3 (t : Tracer) (fr : Frame) (why : Txt) (w : ω) : R (Option Local) × (Tracer × ω) := localTrace { W with getline := fun f n w => match W.getline f n w with | (.ok [], w) => (.ok [10], w) | r => r } t fr why w
/-- Counted only if showing it did not raise -/
def wLc1 (t : Tracer) (fr : Frame) (why : Txt) (w : ω) : R (Option Local) × (Tracer × ω) := let r := localTraceCount W t fr why w; match r.1 with | .error _ => (r.1, (t, r.2.2)) | _ => r
def wLc2 (t : Tracer) (fr : Frame) (why : Txt) (w : ω) : R (Option Local) × (Tracer × ω) := let r := localTraceCount W { t with start := none } fr why w; (r.1, ({ r.2.1 with start := t.start }, r.2.2))
end
theorem marked_one {K : Type} [DecidableEq K] {d : Dict K Int} {k e e'} (h : Marked d k e) (g : Marked d k e') : ∀ j, e.get j = e'.get j := fun j => by
  by_cases hj : j = k
  · subst hj; rw [h.2.1, g.2.1]
  · rw [h.2.2 j hj, g.2.2 j hj]
theorem track_one {f : TrackFn} (h : TrackLaw @f) {ω : Type} (W : Outer ω) (fr b why d c w) :
    (f W fr b why d c w).1 = (trackcallers W fr b why d c w).1 ∧ (∀ k, (f W fr b why d c w).2.1.get k = (trackcallers W fr b why d c w).2.1.get k) ∧ (f W fr b why d c w).2.2 = (trackcallers W fr b why d c w).2.2 := by
  obtain ⟨h1, h2⟩ := h @functionOf function_law ω W fr b why d c w
  obtain ⟨g1, g2⟩ := track_law @functionOf function_law ω W fr b why d c w
  by_cases hw : why = tx "call"
  · obtain ⟨h3, h4⟩ := h2 hw; obtain ⟨g3, g4⟩ := g2 hw
    rcases hf : functionOf W fr c w with ⟨e | this, c1, w1⟩
    · rw [h3 _ _ hf, g3 _ _ hf]; exact ⟨rfl, fun _ => rfl, rfl⟩
    · obtain ⟨h5, h6⟩ := h4 _ _ _ hf; obtain ⟨g5, g6⟩ := g4 _ _ _ hf
      rcases hb : b with _ | b'
      · rw [← hb, h5 hb, g5 hb]; exact ⟨rfl, fun _ => rfl, rfl⟩
      · rw [← hb]
        obtain ⟨h7, h8⟩ := h6 _ hb; obtain ⟨g7, g8⟩ := g6 _ hb
        rcases hf : functionOf W b' c1 w1 with ⟨e | p, s⟩
        · rw [h7 _ _ hf, g7 _ _ hf]; exact ⟨rfl, fun _ => rfl, rfl⟩
        · obtain ⟨d1, m1, e1⟩ := h8 _ _ hf; obtain ⟨d2, m2, e2⟩ := g8 _ _ hf
          rw [e1, e2]; exact ⟨rfl, marked_one m1 m2, rfl⟩
  · rw [h1 hw, g1 hw]; exact ⟨rfl, fun _ => rfl, rfl⟩
theorem counts_one {f : CountsFn} (h : CountsLaw @f) {ω : Type} (W : Outer ω) (fr why d c w) :
    (f W fr why d c w).1 = (countfuncs W fr why d c w).1 ∧ (∀ k, (f W fr why d c w).2.1.get k = (countfuncs W fr why d c w).2.1.get k) ∧ (f W fr why d c w).2.2 = (countfuncs W fr why d c w).2.2 := by
  obtain ⟨h1, h2⟩ := h @functionOf function_law ω W fr why d c w
  obtain ⟨g1, g2⟩ := counts_law @functionOf function_law ω W fr why d c w
  by_cases hw : why = tx "call"
  · obtain ⟨h3, h4⟩ := h2 hw; obtain ⟨g3, g4⟩ := g2 hw
    rcases hf : functionOf W fr c w with ⟨e | this, s⟩
    · rw [h3 _ _ hf, g3 _ _ hf]; exact ⟨rfl, fun _ => rfl, rfl⟩
    · obtain ⟨d1, m1, e1⟩ := h4 _ _ hf; obtain ⟨d2, m2, e2⟩ := g4 _ _ hf
      rw [e1, e2]; exact ⟨rfl, marked_one m1 m2, rfl⟩
  · rw [h1 hw, g1 hw]; exact ⟨rfl, fun _ => rfl, rfl⟩
/-- The law has one solution. -/
theorem lt_one {f : LtFn} (h : LtLaw @f) {ω : Type} (W : Outer ω) (t fr why w) : f W t fr why w = globalLt W t fr why w := by
  obtain ⟨h1, h2, h3⟩ := h ω W t fr why w
  obtain ⟨g1, g2, g3⟩ := lt_law ω W t fr why w
  by_cases hw : why = tx "call"
  · rcases hg : fr.gfile with _ | file | n
    · rw [h1 (.inr (.inl hg)), g1 (.inr (.inl hg))]
    · by_cases he : file = []
      · subst he; rw [h1 (.inr (.inr (.inl hg))), g1 (.inr (.inr (.inl hg)))]
      · rcases hn : names t.ignore (some file) (modnameT file) with ⟨n, ig⟩
        obtain ⟨h4, h5⟩ := h3 hw file hg he names names_law _ (stem_text file) _ _ hn
        obtain ⟨g4, g5⟩ := g3 hw file hg he names names_law _ (stem_text file) _ _ hn
        by_cases h0 : n = 0
        · obtain ⟨h6, h7, h8⟩ := h5 h0; obtain ⟨g6, g7, g8⟩ := g5 h0
          rcases ht : truthO W t.trace w with ⟨e | _ | _, v⟩
          · rw [h6 _ _ ht, g6 _ _ ht]
          · obtain ⟨r, a, b⟩ := h7 _ ht; obtain ⟨r', a', b'⟩ := g7 _ ht
            rw [b, b', gives_one a a']
          · obtain ⟨x, u, hs⟩ := steps_all ω [W.write (tx " --- modulename: " ++ modnameT file ++ tx ", funcname: " ++ fr.name), W.write [10]] v
            obtain ⟨h9, h10⟩ := h8 _ ht _ _ hs; obtain ⟨g9, g10⟩ := g8 _ ht _ _ hs
            rcases x with _ | e
            · obtain ⟨r, a, b⟩ := h10 rfl; obtain ⟨r', a', b'⟩ := g10 rfl
              rw [b, b', gives_one a a']
            · rw [h9 _ rfl, g9 _ rfl]
        · rw [h4 h0, g4 h0]
    · by_cases h0 : n = 0
      · subst h0; rw [h1 (.inr (.inr (.inr hg))), g1 (.inr (.inr (.inr hg)))]
      · rw [h2 hw n hg h0, g2 hw n hg h0]
  · rw [h1 (.inl hw), g1 (.inl hw)]
/-- Two solutions differ at most in the order of the counts. -/
theorem local_one {b : Bool} {f g : LtFn} (h : LocalLaw b @f) (h' : LocalLaw b @g) {ω : Type} (W : Outer ω) (t fr why w) :
    (f W t fr why w).1 = (g W t fr why w).1 ∧ (f W t fr why w).2.2 = (g W t fr why w).2.2 ∧ ∀ k, (f W t fr why w).2.1.counts.get k = (g W t fr why w).2.1.counts.get k := by
  obtain ⟨h1, h2⟩ := h ω W t fr why w
  obtain ⟨g1, g2⟩ := h' ω W t fr why w
  by_cases hw : why = tx "line"
  · obtain ⟨x, v, hs⟩ := shown_all W t.start fr.file fr.line w
    obtain ⟨c, a1, a2, a3, a4⟩ := h2 hw x v hs
    obtain ⟨c', b1, b2, b3, b4⟩ := g2 hw x v hs
    have hc : ∀ k, c.get k = c'.get k := by
      intro k
      cases b with
      | false => rw [a1 rfl, b1 rfl]
      | true =>
        by_cases hk : k = (fr.file, fr.line)
        · subst hk; rw [(a2 rfl).2.1, (b2 rfl).2.1]
        · rw [(a2 rfl).2.2 k hk, (b2 rfl).2.2 k hk]
    rcases x with _ | e
    · obtain ⟨r, a, e⟩ := a4 rfl; obtain ⟨r', a', e'⟩ := b4 rfl
      rw [e, e']; exact ⟨gives_one a a', rfl, hc⟩
    · rw [a3 e rfl, b3 e rfl]; exact ⟨rfl, rfl, hc⟩
  · obtain ⟨r, a, e⟩ := h1 hw; obtain ⟨r', a', e'⟩ := g1 hw
    rw [e, e']; exact ⟨gives_one a a', rfl, fun _ => rfl⟩
def fr1 : Frame := ⟨1, tx "d/a.py", [102], 1, .txt (tx "d/a.py")⟩
def fr2 : Frame := ⟨3, [], [103], 2, .none⟩
def tr2 : Tracer := ⟨.none, .none, ⟨[tx "b"], [], []⟩, [((tx "d/a.py", 1), 1)], 0, .num 0, [], [], some (.i 5), some .lt, some .trace⟩
theorem wFo1_no : ¬FunctionLaw @wFo1 := fun h => absurd (function_one h function_law HW fr1 [(1, none)] []) (by decide +kernel)
theorem wFo2_no : ¬FunctionLaw @wFo2 := fun h => absurd (function_one h function_law HW { fr1 with code := 2 } [] []) (by decide +kernel)
theorem wFo3_no : ¬FunctionLaw @wFo3 := fun h => absurd (function_one h function_law HW fr2 [] []) (by decide +kernel)
theorem wFo4_no : ¬FunctionLaw @wFo4 := fun h => absurd (function_one h function_law HW fr2 [] []) (by decide +kernel)
theorem wFo5_no : ¬FunctionLaw @wFo5 := fun h => absurd (function_one h function_law HW fr1 [] []) (by decide +kernel)
theorem wTr1_no : ¬TrackLaw @wTr1 := fun h => absurd (track_one h HW fr1 (some fr2) (tx "call") [] [] []).2.2 (by decide +kernel)
theorem wTr2_no : ¬TrackLaw @wTr2 := fun h => absurd (track_one h HW fr1 (some fr2) (tx "return") [] [] []).2.2 (by decide +kernel)
theorem wTr3_no : ¬TrackLaw @wTr3 := fun h => absurd ((track_one h HW fr2 (some fr2) (tx "call") [((⟨[], none, [103]⟩, ⟨[], none, [103]⟩), 1)] [] []).2.1 (⟨[], none, [103]⟩, ⟨[], none, [103]⟩)) (by decide +kernel)
theorem wTr4_no : ¬TrackLaw @wTr4 := fun h => absurd (track_one h HW fr1 none (tx "call") [] [] []).1 (by decide +kernel)
theorem wCf1_no : ¬CountsLaw @wCf1 := fun h => absurd ((counts_one h HW fr2 (tx "call") [(⟨[], none, [103]⟩, 1)] [] []).2.1 ⟨[], none, [103]⟩) (by decide +kernel)
theorem wCf2_no : ¬CountsLaw @wCf2 := fun h => absurd (counts_one h HW fr1 (tx "return") [] [] []).2.2 (by decide +kernel)
theorem wCf3_no : ¬CountsLaw @wCf3 := fun h => absurd (counts_one h HW fr1 (tx "call") [] [] []).2.2 (by decide +kernel)
theorem wLt1_no : ¬LtLaw @wLt1 := fun h => absurd (lt_one h HW { tr2 with ignore := ⟨[tx "a"], [], []⟩ } fr1 (tx "call") []) (by decide +kernel)
theorem wLt2_no : ¬LtLaw @wLt2 := fun h => absurd (lt_one h HW tr2 fr1 (tx "call") []) (by decide +kernel)
theorem wLt3_no : ¬LtLaw @wLt3 := fun h => absurd (lt_one h HW tr2 fr1 (tx "call") []) (by decide +kernel)
theorem wLt4_no : ¬LtLaw @wLt4 := fun h => absurd (lt_one h HW { tr2 with loc := none } fr1 (tx "call") []) (by decide +kernel)
theorem wLo1_no : ¬LocalLaw false @wLo1 := fun h => absurd (local_one h local_law HW tr2 fr1 (tx "return") []).2.1 (by decide +kernel)
theorem wLo2_no : ¬LocalLaw false @wLo2 := fun h => absurd (local_one h local_law HW tr2 fr1 (tx "line") []).2.1 (by decide +kernel)
theorem wLo3_no : ¬LocalLaw false @wLo3 := fun h => absurd (local_one h local_law HW tr2 { fr1 with line := 2 } (tx "line") []).2.1 (by decide +kernel)
theorem wLo4_no : ¬LocalLaw false @localTraceCount := fun h => absurd ((local_one h local_law HW tr2 fr1 (tx "line") []).2.2 (tx "d/a.py", 1)) (by decide +kernel)
theorem wLc1_no : ¬LocalLaw true @wLc1 := fun h => absurd ((local_one h localCount_law { HW with write := fun _ w => (some (.ext 1), w) } tr2 fr1 (tx "line") []).2.2 (tx "d/a.py", 1)) (by decide +kernel)
theorem wLc2_no : ¬LocalLaw true @wLc2 := fun h => absurd (local_one h localCount_law HW tr2 fr1 (tx "line") []).2.1 (by decide +kernel)
theorem wLc3_no : ¬LocalLaw true @localTrace := fun h => absurd ((local_one h localCount_law HW tr2 fr1 (tx "line") []).2.2 (tx "d/a.py", 1)) (by decide +kernel)
end PyLean.CoreLibs.TraceMod
