import PyLean.CoreLibs.TraceMod.Names

/-! Lib/trace.py, CPython 3.15.2: `CoverageResults.__init__`, `Trace.__init__` and `Trace.results`. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace PyLean.CoreLibs.TraceMod
open PyLean.CoreLibs.PstatsMod

/-- An argument: None, an int, a text, or another object by its number -/
inductive Ob where
  | none | num (n : Int) | txt (t : Txt) | obj (n : Nat)
  deriving DecidableEq, Repr
/-- The classes that `except (OSError, EOFError, ValueError)` names -/
inductive Kind where
  | os | eof | value
  deriving DecidableEq, Repr
/-- What `pickle.load` gives: three items, each a dict or None; another number of items; or an object that cannot be unpacked, with its exception. -/
inductive Loaded (A B C : Type) where
  | three (a : Option (Dict A Int)) (b : Option (Dict B Int)) (c : Option (Dict C Int)) | items (n : Nat) | bad (e : Exc)
/-- Outside: `bool()` and `repr()` of an object, the clock, files, `pickle.load`, the classes and texts of exceptions, `sys.stderr.write` -/
structure Host (A B C ω : Type) where
  truth : Nat → ω → R Bool × ω
  repr : Ob → ω → R Txt × ω
  clock : ω → R Num × ω
  opens : Ob → ω → R Nat × ω
  load : Nat → ω → R (Loaded A B C) × ω
  close : Nat → ω → Option Exc × ω
  isA : Exc → Kind → Bool
  str : Exc → ω → R Txt × ω
  stderr : Txt → ω → Option Exc × ω
/-- A dict object: what is in it, and whether it is the very dict that was the argument -/
structure Held (A : Type) where
  dict : Dict A Int
  given : Bool
/-- `x` if it is a dict, `{}` if it is None -/
def heldOr {A : Type} : Option (Dict A Int) → Held A | some d => ⟨d, true⟩ | none => ⟨[], false⟩
/-- `d.copy()`: another dict -/
def Held.copy {A : Type} (d : Held A) : Held A := { d with given := false }
/-- A `CoverageResults`; `given`, `givenCalled`, `givenCallers`: `self.counts`, `self.calledfuncs`, `self.callers` is the very dict that was the argument, so that what `update` puts into it is in the argument too. -/
structure Cov (A B C : Type) where
  res : Results A B C
  given : Bool
  givenCalled : Bool
  givenCallers : Bool
  counter : Dict A Int
  infile : Ob
  outfile : Ob
  deriving DecidableEq
section
variable {A B C ω : Type} (W : Host A B C ω)
def truthOf (x : Ob) (w : ω) : R Bool × ω := match x with
  | .none => (.ok false, w) | .num n => (.ok (decide (n ≠ 0)), w) | .txt t => (.ok (!t.isEmpty), w) | .obj n => W.truth n w
def valueError (s : String) : Exc := .raised (tx "ValueError") (tx s)
/-- `counts, calledfuncs, callers = …` -/
def unpack : Loaded A B C → R (Results A B C)
  | .three a b c => .ok ⟨a.getD [], b.getD [], c.getD []⟩
  | .items n => .error (.raised (tx "ValueError") (if n < 3 then tx "not enough values to unpack (expected 3, got " ++ digits n ++ tx ")" else tx "too many values to unpack (expected 3, got " ++ digits n ++ tx ")"))
  | .bad e => .error e
/-- The `with`, :171-172 -/
def readCounts (infile : Ob) (w : ω) : R (Results A B C) × ω :=
  match W.opens infile w with
  | (.error e, w) => (.error e, w)
  | (.ok f, w) =>
    let r := W.load f w
    let x := match r.1 with | .ok l => unpack l | .error e => .error e
    match W.close f r.2 with
    | (some e, w) => (.error e, w)
    | (none, w) => (x, w)
/-- `print(..., file=sys.stderr)`: the text, then the newline -/
def warn (t : Txt) (w : ω) : R Unit × ω := match W.stderr t w with
  | (some e, w) => (.error e, w)
  | (none, w) => match W.stderr [10] w with
    | (some e, w) => (.error e, w)
    | (none, w) => (.ok (), w)
variable [DecidableEq A] [DecidableEq B] [DecidableEq C]
/-- `CoverageResults.__init__`, :153-177 -/
def covInit (counts : Option (Dict A Int)) (called : Option (Dict B Int)) (infile : Ob) (callers : Option (Dict C Int)) (outfile : Ob) (w : ω) : R (Cov A B C) × ω :=
  let c := heldOr counts
  let counter := c.copy
  let f := (heldOr called).copy
  let g := (heldOr callers).copy
  let s : Cov A B C := ⟨⟨c.dict, f.dict, g.dict⟩, c.given, f.given, g.given, counter.dict, infile, outfile⟩
  match truthOf W infile w with
  | (.error e, w) => (.error e, w)
  | (.ok false, w) => (.ok s, w)
  | (.ok true, w) => match readCounts W infile w with
    | (.ok o, w) => (.ok { s with res := update s.res o }, w)
    | (.error e, w) =>
      if W.isA e .os || W.isA e .eof || W.isA e .value then
        match W.repr infile w with
        | (.error e, w) => (.error e, w)
        | (.ok r, w) => match W.str e w with
          | (.error e, w) => (.error e, w)
          | (.ok t, w) => match warn W (tx "Skipping counts file " ++ r ++ tx ": " ++ t) w with
            | (.error e, w) => (.error e, w)
            | (.ok _, w) => (.ok s, w)
      else (.error e, w)

/-! ### The laws of `CoverageResults.__init__` -/

/-- Unpacked: three items, None is an empty dict; else an exception. -/
def Unpacked : Loaded A B C → R (Results A B C) → Prop
  | .three a b c, r => ∃ x y z, r = .ok ⟨x, y, z⟩ ∧ (a = some x ∨ a = none ∧ x = []) ∧ (b = some y ∨ b = none ∧ y = []) ∧ (c = some z ∨ c = none ∧ z = [])
  | .items n, r => (n < 3 ∧ r = .error (.raised (tx "ValueError") (tx "not enough values to unpack (expected 3, got " ++ digits n ++ tx ")"))) ∨ (3 ≤ n ∧ r = .error (.raised (tx "ValueError") (tx "too many values to unpack (expected 3, got " ++ digits n ++ tx ")")))
  | .bad e, r => r = .error e
/-- Reading the file: it is opened once, `pickle.load` runs once, and what was opened is closed whatever happens; the exception of closing wins. -/
inductive Reads (infile : Ob) (w : ω) : R (Results A B C) → ω → Prop
  | noOpen (e v) : W.opens infile w = (.error e, v) → Reads infile w (.error e) v
  | noLoad (f v e u z) : W.opens infile w = (.ok f, v) → W.load f v = (.error e, u) → W.close f u = (none, z) → Reads infile w (.error e) z
  | loaded (f v l u r z) : W.opens infile w = (.ok f, v) → W.load f v = (.ok l, u) → Unpacked l r → W.close f u = (none, z) → Reads infile w r z
  | noClose (f v e z) : W.opens infile w = (.ok f, v) → W.close f (W.load f v).2 = (some e, z) → Reads infile w (.error e) z
/-- An exception that is skipped: one of the three classes -/
def Skipped (e : Exc) : Prop := ∃ k, W.isA e k = true
/-- The object without the file: the dicts given, or empty ones; `counts` is the argument itself, but the functions and callers are other dicts, so that the arguments stay as they are; `counter` is as `counts`. -/
def Plain (counts : Option (Dict A Int)) (called : Option (Dict B Int)) (infile : Ob) (callers : Option (Dict C Int)) (outfile : Ob) (s : Cov A B C) : Prop :=
  (counts = some s.res.counts ∧ s.given = true ∨ counts = none ∧ s.res.counts = [] ∧ s.given = false) ∧ (called = some s.res.called ∨ called = none ∧ s.res.called = []) ∧
  (callers = some s.res.callers ∨ callers = none ∧ s.res.callers = []) ∧ (s.givenCalled = false ∧ s.givenCallers = false) ∧ s.counter = s.res.counts ∧ s.infile = infile ∧ s.outfile = outfile
abbrev CovFn := ∀ {A B C ω : Type}, Host A B C ω → ∀ [DecidableEq A] [DecidableEq B] [DecidableEq C], Option (Dict A Int) → Option (Dict B Int) → Ob → Option (Dict C Int) → Ob → ω → R (Cov A B C) × ω
end
def CovLaw (f : CovFn) : Prop := ∀ (A B C ω : Type) (W : Host A B C ω) [DecidableEq A] [DecidableEq B] [DecidableEq C] counts called infile callers outfile w,
  ∃ s : Cov A B C, Plain counts called infile callers outfile s ∧
    (∀ e v, truthOf W infile w = (.error e, v) → f W counts called infile callers outfile w = (.error e, v)) ∧
    (∀ v, truthOf W infile w = (.ok false, v) → f W counts called infile callers outfile w = (.ok s, v)) ∧
    ∀ v, truthOf W infile w = (.ok true, v) → ∀ r u, Reads W infile v r u →
      (∀ o, r = .ok o → f W counts called infile callers outfile w = (.ok { s with res := update s.res o }, u)) ∧
      (∀ e, r = .error e → ¬Skipped W e → f W counts called infile callers outfile w = (.error e, u)) ∧
      ∀ e, r = .error e → Skipped W e →
        (∀ x z, W.repr infile u = (.error x, z) → f W counts called infile callers outfile w = (.error x, z)) ∧
        ∀ q z, W.repr infile u = (.ok q, z) →
          (∀ x y, W.str e z = (.error x, y) → f W counts called infile callers outfile w = (.error x, y)) ∧
          ∀ t y, W.str e z = (.ok t, y) → ∀ x n, Steps [W.stderr (tx "Skipping counts file " ++ q ++ tx ": " ++ t), W.stderr [10]] y x n →
            f W counts called infile callers outfile w = ((match x with | some x => .error x | none => .ok s), n)

theorem unpack_spec {A B C : Type} (l : Loaded A B C) (r) (h : Unpacked l r) : unpack l = r := by
  cases l with
  | three a b c =>
    obtain ⟨x, y, z, rfl, h1, h2, h3⟩ := h
    rcases h1 with rfl | ⟨rfl, rfl⟩ <;> rcases h2 with rfl | ⟨rfl, rfl⟩ <;> rcases h3 with rfl | ⟨rfl, rfl⟩ <;> rfl
  | items n =>
    rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩
    · simp only [unpack, if_pos h]
    · simp only [unpack, if_neg (Nat.not_lt.2 h)]
  | bad e => cases h; rfl
theorem reads_eq {A B C ω : Type} (W : Host A B C ω) {i w r v} (h : Reads W i w r v) : readCounts W i w = (r, v) := by
  cases h with
  | noOpen e v h => simp only [readCounts, h]
  | noLoad f v e u z h1 h2 h3 => simp only [readCounts, h1, h2, h3]
  | loaded f v l u r z h1 h2 h3 h4 => simp only [readCounts, h1, h2, h4, unpack_spec _ _ h3]
  | noClose f v e z h1 h2 => simp only [readCounts, h1, h2]
/-- Reading always ends in one of these ways. -/
theorem reads_all {A B C ω : Type} (W : Host A B C ω) (i w) : ∃ r v, Reads W i w r v := by
  rcases h1 : W.opens i w with ⟨e | f, v⟩
  · exact ⟨_, _, .noOpen e v h1⟩
  · rcases h3 : W.close f (W.load f v).2 with ⟨_ | e, z⟩
    · rcases h2 : W.load f v with ⟨e | l, u⟩
      · rw [h2] at h3; exact ⟨_, _, .noLoad f v e u z h1 h2 h3⟩
      · rw [h2] at h3
        have : ∃ r, Unpacked l r := by
          cases l with
          | three a b c => exact ⟨_, a.getD [], b.getD [], c.getD [], rfl, by cases a <;> simp, by cases b <;> simp, by cases c <;> simp⟩
          | items n => by_cases h : n < 3
                       · exact ⟨_, .inl ⟨h, rfl⟩⟩
                       · exact ⟨_, .inr ⟨Nat.not_lt.1 h, rfl⟩⟩
          | bad e => exact ⟨_, rfl⟩
        obtain ⟨r, hr⟩ := this
        exact ⟨r, _, .loaded f v l u r z h1 h2 hr h3⟩
    · exact ⟨_, _, .noClose f v e z h1 h3⟩
theorem steps_all (ω : Type) (l : List (ω → Option Exc × ω)) (w : ω) : ∃ x v, Steps l w x v := by
  induction l generalizing w with
  | nil => exact ⟨_, _, .done w⟩
  | cons a l ih =>
    rcases h : a w with ⟨_ | e, v⟩
    · obtain ⟨x, u, hu⟩ := ih v; exact ⟨x, u, .next a l w v x u h hu⟩
    · exact ⟨_, _, .stop a l w e v h⟩
theorem heldOr_dict {A : Type} (o : Option (Dict A Int)) : (heldOr o).dict = o.getD [] := by cases o <;> rfl
theorem heldOr_given {A : Type} (o : Option (Dict A Int)) : (heldOr o).given = o.isSome := by cases o <;> rfl
theorem copy_dict {A : Type} (d : Held A) : d.copy.dict = d.dict := rfl
theorem copy_given {A : Type} (d : Held A) : d.copy.given = false := rfl
theorem cov_law : CovLaw @covInit := by
  intro A B C ω W _ _ _ counts called infile callers outfile w
  refine ⟨⟨⟨counts.getD [], called.getD [], callers.getD []⟩, counts.isSome, false, false, counts.getD [], infile, outfile⟩, ⟨by cases counts <;> simp, by cases called <;> simp, by cases callers <;> simp, ⟨rfl, rfl⟩, rfl, rfl, rfl⟩, ?_, ?_, ?_⟩
  · intro e v h; simp only [covInit, heldOr_dict, heldOr_given, copy_dict, copy_given, h]
  · intro v h; simp only [covInit, heldOr_dict, heldOr_given, copy_dict, copy_given, h]
  · intro v h r u hr
    have hr := reads_eq W hr
    refine ⟨?_, ?_, ?_⟩
    · rintro o rfl; simp only [covInit, heldOr_dict, heldOr_given, copy_dict, copy_given, h, hr]
    · rintro e rfl hs
      have : (W.isA e .os || W.isA e .eof || W.isA e .value) = false := by
        cases h1 : (W.isA e .os || W.isA e .eof || W.isA e .value) with
        | false => rfl
        | true => simp only [Bool.or_eq_true] at h1; rcases h1 with (h1 | h1) | h1 <;> exact absurd ⟨_, h1⟩ hs
      simp only [covInit, heldOr_dict, heldOr_given, copy_dict, copy_given, h, hr, this, Bool.false_eq_true, ite_false]
    · rintro e rfl ⟨k, hk⟩
      have hb : (W.isA e .os || W.isA e .eof || W.isA e .value) = true := by cases k <;> simp [hk]
      refine ⟨?_, ?_⟩
      · intro x z h1; simp only [covInit, heldOr_dict, heldOr_given, copy_dict, copy_given, h, hr, hb, ite_true, h1]
      · intro q z h1
        refine ⟨?_, ?_⟩
        · intro x y h2; simp only [covInit, heldOr_dict, heldOr_given, copy_dict, copy_given, h, hr, hb, ite_true, h1, h2]
        · intro t y h2 x n hs
          cases hs with
          | stop _ _ _ e' _ g => simp only [covInit, heldOr_dict, heldOr_given, copy_dict, copy_given, h, hr, hb, ite_true, h1, h2, warn, g]
          | next _ _ _ v' _ _ g g' =>
            cases g' with
            | stop _ _ _ e' _ g2 => simp only [covInit, heldOr_dict, heldOr_given, copy_dict, copy_given, h, hr, hb, ite_true, h1, h2, warn, g, g2]
            | next _ _ _ v2 _ _ g2 g3 => cases g3; simp only [covInit, heldOr_dict, heldOr_given, copy_dict, copy_given, h, hr, hb, ite_true, h1, h2, warn, g, g2]
theorem plain_one {A B C : Type} {counts : Option (Dict A Int)} {called : Option (Dict B Int)} {i} {callers : Option (Dict C Int)} {o} {s t : Cov A B C} (h : Plain counts called i callers o s) (g : Plain counts called i callers o t) : s = t := by
  obtain ⟨⟨a1, a2, a3⟩, b, x, y, c, _, _⟩ := s; obtain ⟨⟨a1', a2', a3'⟩, b', x', y', c', _, _⟩ := t
  obtain ⟨h1, h2, h3, ⟨h7, h8⟩, h4, h5, h6⟩ := h; obtain ⟨g1, g2, g3, ⟨g7, g8⟩, g4, g5, g6⟩ := g
  dsimp only at h1 h2 h3 h4 h5 h6 h7 h8 g1 g2 g3 g4 g5 g6 g7 g8
  subst h5 h6 g5 g6 h4 g4 h7 h8 g7 g8
  rcases h1 with ⟨h1, rfl⟩ | ⟨h1, rfl, rfl⟩ <;> rcases g1 with ⟨g1, rfl⟩ | ⟨g1, rfl, rfl⟩ <;> rw [h1] at g1 <;> cases g1 <;>
  rcases h2 with h2 | ⟨h2, rfl⟩ <;> rcases g2 with g2 | ⟨g2, rfl⟩ <;> rw [h2] at g2 <;> cases g2 <;>
  rcases h3 with h3 | ⟨h3, rfl⟩ <;> rcases g3 with g3 | ⟨g3, rfl⟩ <;> rw [h3] at g3 <;> cases g3 <;> rfl
/-- The law has one solution. -/
theorem cov_one {f g : CovFn} (h : CovLaw @f) (h' : CovLaw @g) {A B C ω : Type} (W : Host A B C ω) [DecidableEq A] [DecidableEq B] [DecidableEq C] (c b i a o w) : f W c b i a o w = g W c b i a o w := by
  obtain ⟨s, p, h1, h2, h3⟩ := h A B C ω W c b i a o w
  obtain ⟨t, q, g1, g2, g3⟩ := h' A B C ω W c b i a o w
  obtain rfl := plain_one p q
  rcases ht : truthOf W i w with ⟨e | _ | _, v⟩
  · rw [h1 _ _ ht, g1 _ _ ht]
  · rw [h2 _ ht, g2 _ ht]
  · obtain ⟨r, u, hr⟩ := reads_all W i v
    obtain ⟨a1, a2, a3⟩ := h3 v ht r u hr
    obtain ⟨b1, b2, b3⟩ := g3 v ht r u hr
    cases r with
    | ok x => rw [a1 x rfl, b1 x rfl]
    | error e =>
      by_cases hs : Skipped W e
      · obtain ⟨a4, a5⟩ := a3 e rfl hs
        obtain ⟨b4, b5⟩ := b3 e rfl hs
        rcases hq : W.repr i u with ⟨x | q, z⟩
        · rw [a4 _ _ hq, b4 _ _ hq]
        · obtain ⟨a6, a7⟩ := a5 _ _ hq
          obtain ⟨b6, b7⟩ := b5 _ _ hq
          rcases hq : W.str e z with ⟨x | t, y⟩
          · rw [a6 _ _ hq, b6 _ _ hq]
          · obtain ⟨x, n, hn⟩ := steps_all ω [W.stderr (tx "Skipping counts file " ++ q ++ tx ": " ++ t), W.stderr [10]] y
            rw [a7 _ _ hq _ _ hn, b7 _ _ hq _ _ hn]
      · rw [a2 _ rfl hs, b2 _ rfl hs]

/-! ### `Trace.__init__` and `results` -/

/-- A file with a line, and `(filename, modulename, funcname)`; the module can be None. -/
abbrev Key := Txt × Int
structure Fn where
  file : Txt
  mod : Option Txt
  name : Txt
  deriving DecidableEq, Repr
inductive Local where
  | traceAndCount | trace | count
  deriving DecidableEq, Repr
/-- The arguments, with the defaults of the signature, :392-394 -/
structure TArgs where
  count : Ob := .num 1
  trace : Ob := .num 1
  countfuncs : Ob := .num 0
  countcallers : Ob := .num 0
  ignoremods : Arg := .iter (.ok false) [] none
  ignoredirs : Arg := .iter (.ok false) [] none
  infile : Ob := .none
  outfile : Ob := .none
  timing : Ob := .num 0
/-- A `Trace`; `global` and `local` are the attributes `globaltrace` and `localtrace`, which may be missing. The caches `pathtobasename` and `_caller_cache` are empty. -/
structure Tracer where
  infile : Ob
  outfile : Ob
  ignore : Ignore
  counts : Dict (Txt × Int) Int
  donothing : Int
  trace : Ob
  called : Dict Fn Int
  callers : Dict (Fn × Fn) Int
  start : Option Num
  global : Option Global
  loc : Option Local
  deriving DecidableEq
section
variable {A B C ω : Type} (W : Host A B C ω)
/-- `if x: t else: f` -/
def ask {α : Type} (x : Ob) (t f : ω → R α × ω) (w : ω) : R α × ω := match truthOf W x w with
  | (.error e, w) => (.error e, w)
  | (.ok true, w) => t w
  | (.ok false, w) => f w
/-- The choice of the handlers, :425-439 -/
def choose (a : TArgs) (ig : Ignore) (start : Option Num) : ω → R Tracer × ω :=
  let done (g : Option Global) (l : Option Local) (n : Int) (w : ω) : R Tracer × ω := (.ok ⟨a.infile, a.outfile, ig, [], n, a.trace, [], [], start, g, l⟩, w)
  let last := ask W a.count (done (some .lt) (some .count) 0) (done none none 1)
  let third := ask W a.trace (done (some .lt) (some .trace) 0) last
  ask W a.countcallers (done (some .trackcallers) none 0)
    (ask W a.countfuncs (done (some .countfuncs) none 0)
      (ask W a.trace (ask W a.count (done (some .lt) (some .traceAndCount) 0) third) third))
/-- `Trace.__init__`, :392-439 -/
def traceInit (a : TArgs) (w : ω) : R Tracer × ω :=
  match ignoreInit a.ignoremods a.ignoredirs with
  | .error e => (.error e, w)
  | .ok ig =>
    ask W a.timing (fun w => match W.clock w with
      | (.error e, w) => (.error e, w)
      | (.ok t, w) => choose W a ig (some t) w) (choose W a ig none) w

/-- These objects are asked for `bool()` in this order, with these answers. -/
def Asked : List (Ob × Bool) → ω → ω → Prop
  | [], w, v => v = w
  | (x, b) :: l, w, v => ∃ u, truthOf W x w = (.ok b, u) ∧ Asked l u v
/-- What is asked for, and the handlers that are chosen then; without one there is nothing to do. `trace` and `count` are asked a second time when they are not both true. -/
def choices (a : TArgs) : List (List (Ob × Bool) × Option Global × Option Local) :=
  let none2 := [(a.countcallers, false), (a.countfuncs, false)]
  [([(a.countcallers, true)], some .trackcallers, none),
   ([(a.countcallers, false), (a.countfuncs, true)], some .countfuncs, none),
   (none2 ++ [(a.trace, true), (a.count, true)], some .lt, some .traceAndCount),
   (none2 ++ [(a.trace, true), (a.count, false), (a.trace, true)], some .lt, some .trace),
   (none2 ++ [(a.trace, false), (a.trace, true)], some .lt, some .trace),
   (none2 ++ [(a.trace, true), (a.count, false), (a.trace, false), (a.count, true)], some .lt, some .count),
   (none2 ++ [(a.trace, false), (a.trace, false), (a.count, true)], some .lt, some .count),
   (none2 ++ [(a.trace, true), (a.count, false), (a.trace, false), (a.count, false)], none, none),
   (none2 ++ [(a.trace, false), (a.trace, false), (a.count, false)], none, none)]
/-- What was asked for, with the answers, when the next object, the second part, is asked. -/
def nexts (a : TArgs) : List (List (Ob × Bool) × Ob) :=
  let none2 := [(a.countcallers, false), (a.countfuncs, false)]
  [([], a.countcallers), ([(a.countcallers, false)], a.countfuncs), (none2, a.trace), (none2 ++ [(a.trace, true)], a.count), (none2 ++ [(a.trace, true), (a.count, false)], a.trace),
   (none2 ++ [(a.trace, false)], a.trace), (none2 ++ [(a.trace, true), (a.count, false), (a.trace, false)], a.count), (none2 ++ [(a.trace, false), (a.trace, false)], a.count)]
/-- The clock is read once if `timing` is true, before the handlers are chosen. -/
inductive Timed (t : Ob) (w : ω) : R (Option Num) → ω → Prop
  | no (v) : truthOf W t w = (.ok false, v) → Timed t w (.ok none) v
  | bad (e v) : truthOf W t w = (.error e, v) → Timed t w (.error e) v
  | yes (v n u) : truthOf W t w = (.ok true, v) → W.clock v = (.ok n, u) → Timed t w (.ok (some n)) u
  | noClock (v e u) : truthOf W t w = (.ok true, v) → W.clock v = (.error e, u) → Timed t w (.error e) u
end
abbrev InitFn := ∀ {A B C ω : Type}, Host A B C ω → TArgs → ω → R Tracer × ω
def TraceInitLaw (f : InitFn) : Prop := ∀ (A B C ω : Type) (W : Host A B C ω) a w,
  (∀ e, ignoreInit a.ignoremods a.ignoredirs = .error e → f W a w = (.error e, w)) ∧
  ∀ ig, ignoreInit a.ignoremods a.ignoredirs = .ok ig →
    (∀ e v, Timed W a.timing w (.error e) v → f W a w = (.error e, v)) ∧
    ∀ start v, Timed W a.timing w (.ok start) v →
      (∀ p ∈ choices a, ∀ u, Asked W p.1 v u → f W a w = (.ok ⟨a.infile, a.outfile, ig, [], if p.2.1 = none then 1 else 0, a.trace, [], [], start, p.2.1, p.2.2⟩, u)) ∧
      ∀ p ∈ nexts a, ∀ u e z, Asked W p.1 v u → truthOf W p.2 u = (.error e, z) → f W a w = (.error e, z)
theorem traceInit_timed {A B C ω : Type} (W : Host A B C ω) (a : TArgs) (w : ω) (ig) (h : ignoreInit a.ignoremods a.ignoredirs = .ok ig) {start v} (ht : Timed W a.timing w (.ok start) v) :
    traceInit W a w = choose W a ig start v := by
  cases ht with
  | no _ h1 => simp only [traceInit, h, ask, h1]
  | yes v n _ h1 h2 => simp only [traceInit, h, ask, h1, h2]
theorem traceInit_law : TraceInitLaw @traceInit := by
  intro A B C ω W a w
  refine ⟨fun e h => by simp only [traceInit, h], fun ig h => ⟨fun e v ht => ?_, fun start v ht => ⟨fun p hp u hu => ?_, fun p hp u e z hu hx => ?_⟩⟩⟩
  · cases ht with
    | bad _ _ h1 => simp only [traceInit, h, ask, h1]
    | noClock v _ _ h1 h2 => simp only [traceInit, h, ask, h1, h2]
  · rw [traceInit_timed W a w ig h ht]
    simp only [choices, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [List.cons_append, List.nil_append, Asked] at hu
    · obtain ⟨_, h1, rfl⟩ := hu; simp [choose, ask, h1]
    · obtain ⟨_, h1, _, h2, rfl⟩ := hu; simp [choose, ask, h1, h2]
    · obtain ⟨_, h1, _, h2, _, h3, _, h4, rfl⟩ := hu; simp [choose, ask, h1, h2, h3, h4]
    · obtain ⟨_, h1, _, h2, _, h3, _, h4, _, h5, rfl⟩ := hu; simp [choose, ask, h1, h2, h3, h4, h5]
    · obtain ⟨_, h1, _, h2, _, h3, _, h4, rfl⟩ := hu; simp [choose, ask, h1, h2, h3, h4]
    · obtain ⟨_, h1, _, h2, _, h3, _, h4, _, h5, _, h6, rfl⟩ := hu; simp [choose, ask, h1, h2, h3, h4, h5, h6]
    · obtain ⟨_, h1, _, h2, _, h3, _, h4, _, h5, rfl⟩ := hu; simp [choose, ask, h1, h2, h3, h4, h5]
    · obtain ⟨_, h1, _, h2, _, h3, _, h4, _, h5, _, h6, rfl⟩ := hu; simp [choose, ask, h1, h2, h3, h4, h5, h6]
    · obtain ⟨_, h1, _, h2, _, h3, _, h4, _, h5, rfl⟩ := hu; simp [choose, ask, h1, h2, h3, h4, h5]
  · rw [traceInit_timed W a w ig h ht]
    simp only [nexts, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [List.cons_append, List.nil_append, Asked] at hu hx
    · subst hu; simp [choose, ask, hx]
    · obtain ⟨_, h1, rfl⟩ := hu; simp [choose, ask, h1, hx]
    · obtain ⟨_, h1, _, h2, rfl⟩ := hu; simp [choose, ask, h1, h2, hx]
    · obtain ⟨_, h1, _, h2, _, h3, rfl⟩ := hu; simp [choose, ask, h1, h2, h3, hx]
    · obtain ⟨_, h1, _, h2, _, h3, _, h4, rfl⟩ := hu; simp [choose, ask, h1, h2, h3, h4, hx]
    · obtain ⟨_, h1, _, h2, _, h3, rfl⟩ := hu; simp [choose, ask, h1, h2, h3, hx]
    · obtain ⟨_, h1, _, h2, _, h3, _, h4, _, h5, rfl⟩ := hu; simp [choose, ask, h1, h2, h3, h4, h5, hx]
    · obtain ⟨_, h1, _, h2, _, h3, _, h4, rfl⟩ := hu; simp [choose, ask, h1, h2, h3, h4, hx]
/-- `Trace.results`, :598-602: a new `CoverageResults`, whose `counts` is the dict of the tracer itself, so that a file that is merged goes into it. -/
def results {ω : Type} (W : Host Key Fn (Fn × Fn) ω) (t : Tracer) (w : ω) : R (Cov Key Fn (Fn × Fn)) × (Tracer × ω) :=
  match covInit W (some t.counts) (some t.called) t.infile (some t.callers) t.outfile w with
  | (.error e, w) => (.error e, (t, w))
  | (.ok s, w) => (.ok s, ({ t with counts := if s.given then s.res.counts else t.counts, called := if s.givenCalled then s.res.called else t.called, callers := if s.givenCallers then s.res.callers else t.callers }, w))
abbrev ResultsFn := ∀ {ω : Type}, Host Key Fn (Fn × Fn) ω → Tracer → ω → R (Cov Key Fn (Fn × Fn)) × (Tracer × ω)
/-- It is the constructor (`CovLaw`) with the counts, functions, callers and both files of the tracer, whose counts are those of the result afterwards; nothing else of it changes. -/
def ResultsLaw (f : ResultsFn) : Prop := ∀ (init : CovFn), CovLaw @init → ∀ (ω : Type) (W : Host Key Fn (Fn × Fn) ω) t w,
  (f W t w).1 = (init W (some t.counts) (some t.called) t.infile (some t.callers) t.outfile w).1 ∧ (f W t w).2.2 = (init W (some t.counts) (some t.called) t.infile (some t.callers) t.outfile w).2 ∧
  (∀ e, (f W t w).1 = .error e → (f W t w).2.1 = t) ∧ ∀ s, (f W t w).1 = .ok s → (f W t w).2.1 = { t with counts := s.res.counts }
theorem cov_given {A B C ω : Type} (W : Host A B C ω) [DecidableEq A] [DecidableEq B] [DecidableEq C] (c b i a o w s v) (h : covInit W (some c) b i a o w = (.ok s, v)) : s.given = true ∧ s.givenCalled = false ∧ s.givenCallers = false := by
  unfold covInit at h
  dsimp only at h
  repeat' split at h
  all_goals first | (cases h; done) | (cases h; exact ⟨rfl, rfl, rfl⟩)
theorem results_law : ResultsLaw @results := by
  intro init hi ω W t w
  rw [cov_one hi cov_law]
  unfold results
  rcases h : covInit W (some t.counts) (some t.called) t.infile (some t.callers) t.outfile w with ⟨e | s, v⟩
  · exact ⟨rfl, rfl, fun _ _ => rfl, fun _ h => by cases h⟩
  · refine ⟨rfl, rfl, (fun _ h => by cases h), fun s' hs => ?_⟩
    cases hs
    obtain ⟨a, b, c⟩ := cov_given W _ _ _ _ _ _ _ _ h
    simp only [a, b, c]; rfl
/-- What the plain call `Trace()` makes: it traces and counts. -/
def DefaultLaw (f : InitFn) : Prop := ∀ (A B C ω : Type) (W : Host A B C ω) w, f W {} w = (.ok ⟨.none, .none, ⟨[], [], [(tx "<string>", 1)]⟩, [], 0, .num 1, [], [], none, some .lt, some .traceAndCount⟩, w)
theorem default_law : DefaultLaw @traceInit := fun _ _ _ _ _ _ => rfl

/-! ### Wrong functions -/

/-- A log. Object 1 is true, 2 false, 3 raises, 4 is true once and false then. File 1 opens; `pickle.load` gives `l`. -/
def host (l : R (Loaded Key Fn (Fn × Fn))) (closes : Option Exc := none) : Host Key Fn (Fn × Fn) (List Nat) where
  truth n w := (if n = 3 then .error (.ext 3) else .ok (decide (n = 1 ∨ n = 4 ∧ 4 ∉ w)), w ++ [n])
  repr _ w := (.ok [82], w ++ [82])
  clock w := (.ok (.i 5), w ++ [55])
  opens o w := (if o = .txt [1] then .ok 1 else .error (.ext 10), w ++ [100])
  load _ w := (l, w ++ [101])
  close _ w := (closes, w ++ [102])
  isA e k := match e with | .ext 10 => k = .os | .ext 11 => k = .eof | .raised c _ => c = tx "ValueError" && k = .value | _ => false
  str _ w := (.ok [83], w ++ [83])
  stderr t w := (none, w ++ t)
def three : R (Loaded Key Fn (Fn × Fn)) := .ok (.three (some [(([], 1), 2)]) none none)
section
variable {A B C ω : Type} (W : Host A B C ω) [DecidableEq A] [DecidableEq B] [DecidableEq C]
/-- `counter` after the merge; the file replaces the counts; every exception skipped; a ValueError not skipped; the file never read; not closed after an exception of `pickle.load` -/
def wCv1 (c : Option (Dict A Int)) (b : Option (Dict B Int)) (i : Ob) (a : Option (Dict C Int)) (o : Ob) (w : ω) : R (Cov A B C) × ω := ((covInit W c b i a o w).1.map fun s => { s with counter := s.res.counts }, (covInit W c b i a o w).2)
def wCv2 (c : Option (Dict A Int)) (b : Option (Dict B Int)) (i : Ob) (a : Option (Dict C Int)) (o : Ob) (w : ω) : R (Cov A B C) × ω := match truthOf W i w with
  | (.ok true, v) => match readCounts W i v with | (.ok r, u) => (.ok ⟨r, c.isSome, false, false, c.getD [], i, o⟩, u) | _ => covInit W c b i a o w
  | _ => covInit W c b i a o w
def wCv3 (c : Option (Dict A Int)) (b : Option (Dict B Int)) (i : Ob) (a : Option (Dict C Int)) (o : Ob) (w : ω) : R (Cov A B C) × ω := covInit { W with isA := fun _ _ => true } c b i a o w
def wCv4 (c : Option (Dict A Int)) (b : Option (Dict B Int)) (i : Ob) (a : Option (Dict C Int)) (o : Ob) (w : ω) : R (Cov A B C) × ω := covInit { W with isA := fun e k => decide (k ≠ .value) && W.isA e k } c b i a o w
def wCv5 (c : Option (Dict A Int)) (b : Option (Dict B Int)) (i : Ob) (a : Option (Dict C Int)) (o : Ob) (w : ω) : R (Cov A B C) × ω := ((covInit W c b .none a o w).1.map fun s => { s with infile := i }, w)
def wCv6 (c : Option (Dict A Int)) (b : Option (Dict B Int)) (i : Ob) (a : Option (Dict C Int)) (o : Ob) (w : ω) : R (Cov A B C) × ω := covInit { W with load := fun f w => match W.load f w with | (.error e, v) => (.error e, v) | r => r, close := fun f w => if (match W.load f w with | (.error _, _) => true | _ => false) then (none, w) else W.close f w } c b i a o w
/-- The functions, and the callers, without `.copy()`: a file that is merged goes into the argument. -/
def wCv8 (c : Option (Dict A Int)) (b : Option (Dict B Int)) (i : Ob) (a : Option (Dict C Int)) (o : Ob) (w : ω) : R (Cov A B C) × ω := ((covInit W c b i a o w).1.map fun s => { s with givenCalled := b.isSome }, (covInit W c b i a o w).2)
def wCv9 (c : Option (Dict A Int)) (b : Option (Dict B Int)) (i : Ob) (a : Option (Dict C Int)) (o : Ob) (w : ω) : R (Cov A B C) × ω := ((covInit W c b i a o w).1.map fun s => { s with givenCallers := a.isSome }, (covInit W c b i a o w).2)
/-- `given` left out: a copy of the counts -/
def wCv7 (c : Option (Dict A Int)) (b : Option (Dict B Int)) (i : Ob) (a : Option (Dict C Int)) (o : Ob) (w : ω) : R (Cov A B C) × ω := ((covInit W c b i a o w).1.map fun s => { s with given := false }, (covInit W c b i a o w).2)
/-- `count` first; the count of functions first; `donothing` never set; no second question; the time always taken -/
def wTi1 (a : TArgs) (w : ω) : R Tracer × ω := traceInit W { a with trace := a.count, count := a.trace } w
def wTi2 (a : TArgs) (w : ω) : R Tracer × ω := traceInit W { a with countcallers := a.countfuncs, countfuncs := a.countcallers } w
def wTi3 (a : TArgs) (w : ω) : R Tracer × ω := ((traceInit W a w).1.map fun t => { t with donothing := 0 }, (traceInit W a w).2)
def wTi4 (a : TArgs) (w : ω) : R Tracer × ω := match truthOf W a.trace w with | (.ok b, _) => traceInit W { a with trace := .num (if b then 1 else 0) } w | _ => traceInit W a w
def wTi5 (a : TArgs) (w : ω) : R Tracer × ω := traceInit W { a with timing := .num 1 } w
end
/-- A new dict for the result: the tracer keeps its counts; no file read; no callers -/
def wRs1 {ω : Type} (W : Host Key Fn (Fn × Fn) ω) (t : Tracer) (w : ω) : R (Cov Key Fn (Fn × Fn)) × (Tracer × ω) := ((results W t w).1, (t, (results W t w).2.2))
def wRs2 {ω : Type} (W : Host Key Fn (Fn × Fn) ω) (t : Tracer) (w : ω) : R (Cov Key Fn (Fn × Fn)) × (Tracer × ω) := results W { t with infile := .none } w
def wRs3 {ω : Type} (W : Host Key Fn (Fn × Fn) ω) (t : Tracer) (w : ω) : R (Cov Key Fn (Fn × Fn)) × (Tracer × ω) := results W { t with callers := [] } w
def runAsked : List (Ob × Bool) → List Nat → Option (List Nat)
  | [], w => some w
  | (x, b) :: l, w => match truthOf (host three) x w with | (.ok c, u) => if c = b then runAsked l u else none | _ => none
theorem runAsked_ok : ∀ l w u, runAsked l w = some u → Asked (host three) l w u
  | [], w, u, h => (Option.some.inj h).symm
  | (x, b) :: l, w, u, h => by
    unfold runAsked at h
    rcases ht : truthOf (host three) x w with ⟨e | c, v⟩
    · rw [ht] at h; cases h
    · rw [ht] at h; dsimp only at h
      split at h
      · rename_i hc; subst hc; exact ⟨v, ht, runAsked_ok l v u h⟩
      · cases h
/-- For the way number `i` the law gives the outcome. -/
theorem ti_one {f} (h : TraceInitLaw @f) (a : TArgs) (i : Nat) {ig p u} (hi : ignoreInit a.ignoremods a.ignoredirs = .ok ig) (ht : truthOf (host three) a.timing [] = (.ok false, []))
    (hp : (choices a)[i]? = some p) (hu : runAsked p.1 [] = some u) : f (host three) a [] = traceInit (host three) a [] :=
  ((((h _ _ _ _ (host three) a []).2 _ hi).2 none [] (.no _ ht)).1 p (List.mem_of_getElem? hp) u (runAsked_ok _ _ _ hu)).trans
    ((((traceInit_law _ _ _ _ (host three) a []).2 _ hi).2 none [] (.no _ ht)).1 p (List.mem_of_getElem? hp) u (runAsked_ok _ _ _ hu)).symm
theorem wCv1_no : ¬CovLaw @wCv1 := fun h => absurd (cov_one h cov_law (host three) (some [(([], 1), 1)]) none (.txt [1]) none .none []) (by decide +kernel)
theorem wCv2_no : ¬CovLaw @wCv2 := fun h => absurd (cov_one h cov_law (host three) (some [(([], 1), 1)]) none (.txt [1]) none .none []) (by decide +kernel)
theorem wCv3_no : ¬CovLaw @wCv3 := fun h => absurd (cov_one h cov_law (host (.error (.ext 12))) none none (.txt [1]) none .none []) (by decide +kernel)
theorem wCv4_no : ¬CovLaw @wCv4 := fun h => absurd (cov_one h cov_law (host (.ok (.items 2))) none none (.txt [1]) none .none []) (by decide +kernel)
theorem wCv5_no : ¬CovLaw @wCv5 := fun h => absurd (cov_one h cov_law (host three) none none (.txt [1]) none .none []) (by decide +kernel)
theorem wCv6_no : ¬CovLaw @wCv6 := fun h => absurd (cov_one h cov_law (host (.error (.ext 11))) none none (.txt [1]) none .none []) (by decide +kernel)
theorem wCv8_no : ¬CovLaw @wCv8 := fun h => absurd (cov_one h cov_law (host three) none (some []) .none none .none []) (by decide +kernel)
theorem wCv9_no : ¬CovLaw @wCv9 := fun h => absurd (cov_one h cov_law (host three) none none .none (some []) .none []) (by decide +kernel)
theorem wCv7_no : ¬CovLaw @wCv7 := fun h => absurd (cov_one h cov_law (host three) (some []) none .none none .none []) (by decide +kernel)
theorem wTi1_no : ¬TraceInitLaw @wTi1 := fun h => absurd (ti_one h { trace := .obj 2, count := .obj 1 } 6 rfl rfl rfl rfl) (by decide +kernel)
theorem wTi2_no : ¬TraceInitLaw @wTi2 := fun h => absurd (ti_one h { countcallers := .obj 1 } 0 rfl rfl rfl rfl) (by decide +kernel)
theorem wTi3_no : ¬TraceInitLaw @wTi3 := fun h => absurd (ti_one h { trace := .num 0, count := .num 0 } 8 rfl rfl rfl rfl) (by decide +kernel)
theorem wTi4_no : ¬TraceInitLaw @wTi4 := fun h => absurd (ti_one h { trace := .obj 4, count := .num 0 } 7 rfl rfl rfl rfl) (by decide +kernel)
theorem wTi5_no : ¬TraceInitLaw @wTi5 := fun h => absurd (ti_one h {} 2 rfl rfl rfl rfl) (by decide +kernel)
def tr1 : Tracer := ⟨.txt [1], .none, ⟨[], [], []⟩, [(([], 1), 1)], 0, .none, [], [((⟨[], none, []⟩, ⟨[], none, []⟩), 1)], none, none, none⟩
theorem results_one {f} (h : ResultsLaw @f) {ω : Type} (W : Host Key Fn (Fn × Fn) ω) (t w) : (f W t w).1 = (results W t w).1 ∧ ((f W t w).2.1.counts = (results W t w).2.1.counts) := by
  obtain ⟨h1, _, h3, h4⟩ := h @covInit cov_law ω W t w
  obtain ⟨g1, _, g3, g4⟩ := results_law @covInit cov_law ω W t w
  have e := h1.trans g1.symm
  refine ⟨e, ?_⟩
  rcases hr : (results W t w).1 with x | s
  · rw [h3 x (e.trans hr), g3 x hr]
  · rw [h4 s (e.trans hr), g4 s hr]
theorem wRs1_no : ¬ResultsLaw @wRs1 := fun h => absurd (results_one h (host three) tr1 []).2 (by decide +kernel)
theorem wRs2_no : ¬ResultsLaw @wRs2 := fun h => absurd (results_one h (host three) tr1 []).1 (by decide +kernel)
theorem wRs3_no : ¬ResultsLaw @wRs3 := fun h => absurd (results_one h (host three) tr1 []).1 (by decide +kernel)
end PyLean.CoreLibs.TraceMod
