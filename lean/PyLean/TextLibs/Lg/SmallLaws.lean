import PyLean.TextLibs.Lg.Tape

/-! Laws of the filters, of the names of levels, and of `validate`, each for the mirrored body in a small outside that says what the steps do. -/

namespace PyLean.TextLibs.Lg

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Op (over)
open PyLean.CoreLibs.Cli (raise tryX finallyX cs bind_run pure_run raise_run)

theorem okB {U O α β : Type} {m : M U O α} {f : α → M U O β} {s s' : U} {a : α} (h : m s = (.ok a, s')) : (m >>= f) s = f a s' := by rw [bind_run, h]
/-! ### Filter(name) -/

/-- The filter `ob 0` has the name `f` and the length that `Filter.__init__` stores; the record `ob 1` has the name `r`. `a.find(b, 0, n)` is asked for `n = len(b)` only, where it is 0 or -1. -/
def nW (f r : T) : World Unit V :=
  let odd {α : Type} : M Unit V α := raise (excV "odd" [])
  { none := .at 0 [], bool := fun b => .at 1 [if b then 1 else 0], int := .int, str := .at 2, tup := tupV, lst := lstV, glob := fun n => .at 4 (cs n), clo := fun n l => .pr (.at 8 (cs n)) (.list l), exc := excV
    isNone := fun v => v == .at 0 [], isNone_none := rfl, same := fun a b => a == b, isExc := isExcV
    attr := fun n o => match n, o with
      | "nlen", .at 3 [0] => pure (.int f.length)
      | "name", .at 3 [0] => pure (.at 2 f)
      | "name", .at 3 [1] => pure (.at 2 r)
      | _, _ => odd
    setattr := fun _ _ _ => odd
    call := fun n a => match n, a with
      | "_ == _", [.int a, .int b] => pure (.at 1 [if a = b then 1 else 0])
      | "_ == _", [.at 2 a, .at 2 b] => pure (.at 1 [if a = b then 1 else 0])
      | "_[_]", [.at 2 t, .int i] => fun s => match t[i.toNat]? with | some c => (.ok (.at 2 [c]), s) | none => (.error (excV "IndexError" []), s)
      | _, _ => odd
    num := fun n a => match n, a with
      | "_.find(_, _, _)", [.at 2 a, .at 2 b, .int 0, .int _] => pure (if b.isPrefixOf a then 0 else -1)
      | _, _ => odd
    test := fun _ _ => odd, callKw := fun _ _ _ => odd
    truth := fun v => match v with | .at 1 [n] => pure (n != 0) | _ => odd
    text := fun _ => odd, repr := fun _ => odd, items := fun _ => odd, pair := fun _ => odd, triple := fun _ => odd, next := fun _ => odd, out := outV }
/-- `Filter(f)` lets a record through if and only if `f` is empty, the name of the logger, or that of a logger above it: the name goes on with a dot. It raises nothing. -/
def SubtreeLaw : Prop := ∀ (f r : T) (s : Unit), ∃ b : Bool, nameFilter (nW f r) (ob 0, ob 1) s = (.ok (.at 1 [if b then 1 else 0]), s) ∧ (b = true ↔ f = [] ∨ r = f ∨ ∃ q, r = f ++ 46 :: q)
theorem subtreeLaw_proven : SubtreeLaw := fun f r s => by
  have run : nameFilter (nW f r) (ob 0, ob 1) s = if (f.length : Int) = 0 then (.ok (.at 1 [1]), s) else if f = r then (.ok (.at 1 [1]), s) else if f.isPrefixOf r = true then
      (match r[f.length]? with | some c => (.ok (.at 1 [if [c] = [46] then 1 else 0]), s) | none => (.error (excV "IndexError" []), s)) else (.ok (.at 1 [0]), s) := by
    unfold nameFilter; dsimp only
    refine Eq.trans (okB (a := V.int f.length) (s' := s) rfl) ?_
    refine Eq.trans (okB (a := decide ((f.length : Int) = 0)) (s' := s) ?_) ?_
    · show (Except.ok ((if (f.length : Int) = 0 then 1 else 0) != 0), s) = _; by_cases a : (f.length : Int) = 0
      · rw [ite_eq_left a, decide_eq_true a]; rfl
      · rw [ite_eq_right a, decide_eq_false a]; rfl
    by_cases a : (f.length : Int) = 0
    · rw [decide_eq_true a, ite_eq_left rfl, ite_eq_left a]; rfl
    rw [decide_eq_false a, ite_eq_right (by decide), ite_eq_right a]
    refine Eq.trans (okB (a := V.at 2 f) (s' := s) rfl) ?_
    refine Eq.trans (okB (a := V.at 2 r) (s' := s) rfl) ?_
    refine Eq.trans (okB (a := decide (f = r)) (s' := s) ?_) ?_
    · show (Except.ok ((if f = r then 1 else 0) != 0), s) = _; by_cases b : f = r
      · rw [ite_eq_left b, decide_eq_true b]; rfl
      · rw [ite_eq_right b, decide_eq_false b]; rfl
    by_cases b : f = r
    · rw [decide_eq_true b, ite_eq_left rfl, ite_eq_left b]; rfl
    rw [decide_eq_false b, ite_eq_right (by decide), ite_eq_right b]
    refine Eq.trans (okB (a := V.at 2 r) (s' := s) rfl) ?_
    refine Eq.trans (okB (a := V.at 2 f) (s' := s) rfl) ?_
    refine Eq.trans (okB (a := V.int f.length) (s' := s) rfl) ?_
    refine Eq.trans (okB (a := if f.isPrefixOf r = true then (0 : Int) else -1) (s' := s) rfl) ?_
    by_cases c : f.isPrefixOf r = true
    · rw [ite_eq_left c, ite_eq_left c, ite_eq_right (by decide)]
      refine Eq.trans (okB (a := V.at 2 r) (s' := s) rfl) ?_
      refine Eq.trans (okB (a := V.int f.length) (s' := s) rfl) ?_
      rw [bind_run]
      have : (nW f r).call "_[_]" [.at 2 r, .int f.length] s = (match r[f.length]? with | some c => (.ok (.at 2 [c]), s) | none => (.error (excV "IndexError" []), s)) := rfl
      rw [this]; cases r[f.length]? <;> rfl
    · rw [ite_eq_right c, ite_eq_right c, ite_eq_left (by decide)]; rfl
  rw [run]
  by_cases a : f = []
  · subst a; exact ⟨true, rfl, by simp⟩
  have a' : ¬(f.length : Int) = 0 := fun e => a (List.length_eq_zero_iff.1 (by omega))
  rw [ite_eq_right a']
  by_cases b : f = r
  · rw [ite_eq_left b]; exact ⟨true, rfl, by simp [b]⟩
  rw [ite_eq_right b]
  by_cases c : f.isPrefixOf r = true
  · rw [ite_eq_left c]; obtain ⟨q, rfl⟩ := List.isPrefixOf_iff_prefix.1 c
    cases q with
    | nil => simp at b
    | cons x q =>
      simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
      refine ⟨decide (x = 46), by simp, ?_⟩
      simp [a]
  · rw [ite_eq_right c]; refine ⟨false, rfl, ?_⟩
    simp only [Bool.false_eq_true, false_iff]; rintro (h | h | ⟨q, h⟩)
    · exact a h
    · exact b h.symm
    · exact c (List.isPrefixOf_iff_prefix.2 ⟨_, h.symm⟩)

/-! ### Filterer.filter -/

/-- What a filter says: no, yes, or another record in the place of this one -/
inductive Says where | no | yes | rcd (n : Nat)
/-- The record that the filters leave: each filter sees the one that those before it left, and none is asked after a no. -/
def through (A : Nat → Nat → Says) : List Nat → Nat → Option Nat
  | [], r => some r
  | f :: l, r => match A f r with | .no => none | .yes => through A l r | .rcd r' => through A l r'
/-- Filter `k` is `.at 20 [k]` and record `n` is `.at 21 [n]`; the state is what is left of the list. Some filters have a method `filter` and some are functions. -/
def fW (A : Nat → Nat → Says) (has : Nat → Bool) : World (List V) V :=
  let odd {α : Type} : M (List V) V α := raise (excV "odd" [])
  let say (f r : Nat) : M (List V) V V := pure (match A f r with | .no => .at 1 [0] | .yes => .at 1 [1] | .rcd n => .at 21 [n])
  { none := .at 0 [], bool := fun b => .at 1 [if b then 1 else 0], int := .int, str := .at 2, tup := tupV, lst := lstV, glob := fun n => .at 4 (cs n), clo := fun n l => .pr (.at 8 (cs n)) (.list l), exc := excV
    isNone := fun v => v == .at 0 [], isNone_none := rfl, same := fun a b => a == b, isExc := isExcV
    attr := fun n o => match n, o with | "filters", .at 3 [0] => pure (.at 5 []) | _, _ => odd
    setattr := fun _ _ _ => odd
    call := fun n a => match n, a with
      | "iter(_)", [.at 5 []] => pure (.at 5 [])
      | "_.filter(_)", [.at 20 [f], .at 21 [r]] => if has f then say f r else odd
      | "_(_)", [.at 20 [f], .at 21 [r]] => if has f then odd else say f r
      | _, _ => odd
    num := fun _ _ => odd
    test := fun n a => match n, a with
      | "hasattr(_, 'filter')", [.at 20 [f]] => pure (has f)
      | "isinstance(_, LogRecord)", [v] => pure (match v with | .at 21 _ => true | _ => false)
      | _, _ => odd
    callKw := fun _ _ _ => odd
    truth := fun v => match v with | .at 1 [n] => pure (n != 0) | _ => pure true
    text := fun _ => odd, repr := fun _ => odd, items := fun _ => odd, pair := fun _ => odd, triple := fun _ => odd
    next := fun _ s => match s with | [] => (.ok none, []) | x :: r => (.ok (some x), r)
    out := outV }
/-- `Filterer.filter` gives the last record that the filters leave, and False if one says no. -/
def LastRecordLaw : Prop := ∀ (A : Nat → Nat → Says) (has : Nat → Bool) (l : List Nat) (r n : Nat), l.length < n →
  (filtererFilter (fW A has) n (ob 0, .at 21 [r]) (l.map fun k => .at 20 [k])).1 = .ok (match through A l r with | some r => .at 21 [r] | none => .at 1 [0])
theorem lastRecordLaw_proven : LastRecordLaw := fun A has l r n hn => by
  unfold filtererFilter
  show (whileX (fW A has) _ n (V.at 21 [r]) _).1 = _
  induction l generalizing r n with
  | nil => obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩; rfl
  | cons f l ih =>
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hl : l.length < n := by simp at hn; omega
    unfold whileX through
    have step : filterStep (fW A has) (.at 20 [f]) (.at 21 [r]) (l.map fun k => V.at 20 [k]) = (.ok (match A f r with | .no => .inr () | .yes => .inl (.at 21 [r]) | .rcd n => .inl (.at 21 [n])), l.map fun k => V.at 20 [k]) := by
      unfold filterStep
      refine Eq.trans (okB (a := has f) (s' := l.map fun k => V.at 20 [k]) rfl) ?_
      have st : (fW A has).call "_.filter(_)" [.at 20 [f], .at 21 [r]] = (if has f then pure (match A f r with | .no => V.at 1 [0] | .yes => .at 1 [1] | .rcd n => .at 21 [n]) else raise (excV "odd" [])) := rfl
      have sf : (fW A has).call "_(_)" [.at 20 [f], .at 21 [r]] = (if has f then raise (excV "odd" []) else pure (match A f r with | .no => V.at 1 [0] | .yes => .at 1 [1] | .rcd n => .at 21 [n])) := rfl
      cases h : has f
      · rw [ite_eq_right (by decide), sf, h]; cases A f r <;> rfl
      · rw [ite_eq_left rfl, st, h]; cases A f r <;> rfl
    refine Eq.trans (congrArg Prod.fst (okB (a := (match A f r with | .no => .inr (V.at 1 [0]) | .yes => .inl (.at 21 [r]) | .rcd n => .inl (.at 21 [n]) : V ⊕ V)) (s' := l.map fun k => V.at 20 [k]) ?_)) ?_
    · refine Eq.trans (okB (a := some (V.at 20 [f])) (s' := l.map fun k => V.at 20 [k]) rfl) ?_
      refine Eq.trans (okB step) ?_
      cases A f r <;> rfl
    cases A f r with
    | no => rfl
    | yes => exact ih r n hl
    | rcd m => exact ih m n hl

/-! ### Names of levels -/

/-- The two dicts of the module, for levels that are ints and names that are texts -/
structure Names where
  name : Int → Option T
  level : T → Option Int
def lvW : World Names V :=
  let odd {α : Type} : M Names V α := raise (excV "odd" [])
  { none := .at 0 [], bool := fun b => .at 1 [if b then 1 else 0], int := .int, str := .at 2, tup := tupV, lst := lstV, glob := fun n => .at 4 (cs n), clo := fun n l => .pr (.at 8 (cs n)) (.list l), exc := excV
    isNone := fun v => v == .at 0 [], isNone_none := rfl, same := fun a b => a == b, isExc := isExcV, attr := fun _ _ => odd, setattr := fun _ _ _ => odd
    call := fun n a => match n, a with
      | "_.__enter__()", _ | "_.__exit__()", _ => pure (.at 0 [])
      | "_.get(_)", [.at 4 g, k] => fun s => (.ok (if g = cs "_levelToName" then (match k with | .int l => (match s.name l with | some t => .at 2 t | none => .at 0 []) | _ => .at 0 [])
          else match k with | .at 2 t => (match s.level t with | some l => .int l | none => .at 0 []) | _ => .at 0 []), s)
      | "_[_] = _", [.at 4 _, .int l, .at 2 t] => fun s => (.ok (.at 0 []), { s with name := fun x => if x = l then some t else s.name x })
      | "_[_] = _", [.at 4 _, .at 2 t, .int l] => fun s => (.ok (.at 0 []), { s with level := fun x => if x = t then some l else s.level x })
      | "_ % _", [.at 2 _, .int l] => pure (.pr (.at 8 (cs "Level")) (.int l))
      | "_ % _", [.at 2 _, .at 2 t] => pure (.at 2 (cs "Level " ++ t))
      | _, _ => odd
    num := fun _ _ => odd, test := fun _ _ => odd, callKw := fun _ _ _ => odd, truth := fun _ => odd, text := fun _ => odd, repr := fun _ => odd, items := fun _ => odd, pair := fun _ => odd, triple := fun _ => odd, next := fun _ => odd, out := outV }
/-- After `addLevelName(l, t)`: `getLevelName(l)` is `t` and `getLevelName(t)` is `l`; for each other level and each other name it is what it was before. So the old name of `l` still gives `l`, and the old level of `t` still gives `t`. -/
def LevelNameLaw : Prop := ∀ (s : Names) (l : Int) (t : T), ∃ s', addLevelName lvW (.int l, .at 2 t) s = (.ok (), s') ∧ getLevelName lvW (.int l) s' = (.ok (.at 2 t), s') ∧ getLevelName lvW (.at 2 t) s' = (.ok (.int l), s') ∧
  (∀ l', l' ≠ l → (getLevelName lvW (.int l') s').1 = (getLevelName lvW (.int l') s).1) ∧ (∀ t', t' ≠ t → (getLevelName lvW (.at 2 t') s').1 = (getLevelName lvW (.at 2 t') s).1)
theorem levelNameLaw_proven : LevelNameLaw := fun s l t => by
  let s' : Names := { name := fun x => if x = l then some t else s.name x, level := fun x => if x = t then some l else s.level x }
  have num : ∀ (l : Int) (s : Names), getLevelName lvW (.int l) s = (.ok (match s.name l with | some t => .at 2 t | none => .pr (.at 8 (cs "Level")) (.int l)), s) := fun l s => by
    unfold getLevelName; rw [bind_run]
    have : lvW.call "_.get(_)" [lvW.glob "_levelToName", .int l] s = (.ok (match s.name l with | some t => .at 2 t | none => .at 0 []), s) := rfl
    rw [this]; cases s.name l <;> rfl
  have name : ∀ (t : T) (s : Names), getLevelName lvW (.at 2 t) s = (.ok (match s.level t with | some l => .int l | none => .at 2 (cs "Level " ++ t)), s) := fun t s => by
    unfold getLevelName; rw [bind_run]
    have : lvW.call "_.get(_)" [lvW.glob "_levelToName", .at 2 t] s = (.ok (.at 0 []), s) := rfl
    rw [this]; dsimp only
    show (do let r ← lvW.call "_.get(_)" [lvW.glob "_nameToLevel", .at 2 t]; _ : M Names V V) s = _
    rw [bind_run]
    have : lvW.call "_.get(_)" [lvW.glob "_nameToLevel", .at 2 t] s = (.ok (match s.level t with | some l => .int l | none => .at 0 []), s) := rfl
    rw [this]; cases s.level t <;> rfl
  refine ⟨s', rfl, ?_, ?_, fun l' h => ?_, fun t' h => ?_⟩
  · rw [num]; show (Except.ok (match (if l = l then some t else s.name l) with | some t => _ | none => _), _) = _; rw [ite_eq_left rfl]
  · rw [name]; show (Except.ok (match (if t = t then some l else s.level t) with | some t => _ | none => _), _) = _; rw [ite_eq_left rfl]
  · rw [num, num]; show Except.ok (match (if l' = l then some t else s.name l') with | some t => _ | none => _) = _; rw [ite_eq_right h]
  · rw [name, name]; show Except.ok (match (if t' = t then some l else s.level t') with | some t => _ | none => _) = _; rw [ite_eq_right h]

/-! ### validate -/

def wordCh (c : Nat) : Bool := (48 ≤ c && c ≤ 57) || (65 ≤ c && c ≤ 90) || (97 ≤ c && c ≤ 122) || c == 95
def digit (c : Nat) : Bool := 48 ≤ c && c ≤ 57
/-- `(\*|\d+)` at the front: what is left -/
def starNum : T → Option T
  | 42 :: r => some r
  | c :: r => if digit c then some (r.dropWhile digit) else none
  | [] => none
/-- `[#0+ -]*(\*|\d+)?(\.(\*|\d+))?[diouxefgcrsa%]`, in any case, at the front: the letter and what is left -/
def spec (t : T) : Option (Nat × T) :=
  let t := t.dropWhile fun c => (cs "#0+ -").contains c
  let t := (starNum t).getD t
  let t := match t with | 46 :: r => (starNum r).getD t | _ => t
  match t with
  | c :: r => if (cs "diouxefgcrsaDIOUXEFGCRSA%").contains c then some (c, r) else none
  | [] => none
/-- `%\(\w+\)` and a `spec` at the front, for ASCII names -/
def percAt : T → Option (T × Nat × T)
  | 37 :: 40 :: r => match r.takeWhile wordCh, r.dropWhile wordCh with
    | c :: n, 41 :: r => (spec r).map fun x => (c :: n, x)
    | _, _ => none
  | _ => none
/-- `PercentStyle.validation_pattern.search(t)` finds something. -/
def percFound : T → Bool
  | [] => false
  | c :: r => (percAt (c :: r)).isSome || percFound r
/-- `t % values` for a dict in which each name has a text: `%%`, `%(name)s` and other characters. A `%` with anything else after it is taken to fail. -/
def percText : Nat → T → Option T
  | 0, _ => none
  | _ + 1, [] => some []
  | n + 1, 37 :: 37 :: r => (percText n r).map (37 :: ·)
  | n + 1, 37 :: r => match percAt (37 :: r) with
    | some (name, _, q) => if r = 40 :: name ++ 41 :: 115 :: q then (percText n q).map (name ++ ·) else none
    | none => none
  | n + 1, c :: r => (percText n r).map (c :: ·)
/-- The parts of a `{` format that has no `:`, no `!` and no doubled brace: the text before a field, and its name -/
def bracePartsOf : Nat → T → T → Option (List (T × Option T))
  | 0, _, _ => none
  | _ + 1, [], acc => some [(acc, none)]
  | n + 1, 123 :: r, acc => match r.dropWhile (fun c => wordCh c) with
    | 125 :: q => (bracePartsOf n q []).map ((acc, some (r.takeWhile fun c => wordCh c)) :: ·)
    | _ => none
  | n + 1, c :: r, acc => if c = 125 then none else bracePartsOf n r (acc ++ [c])
/-- `t.format(**values)` for such a format: a name of digits asks for a positional argument, and there is none. -/
def braceText (t : T) : Option T := do
  let l ← bracePartsOf (t.length + 1) t []
  l.foldlM (fun acc x => match x.2 with | none => some (acc ++ x.1) | some n => if n.all digit then none else some (acc ++ x.1 ++ n)) []
/-- The style `ob 0` has the format `t` and no defaults; the record `ob 1` has a text for each name. The state is what is left of the parts. -/
def stW (t : T) : World (List V) V :=
  let odd {α : Type} : M (List V) V α := raise (excV "odd" [])
  { none := .at 0 [], bool := fun b => .at 1 [if b then 1 else 0], int := .int, str := .at 2, tup := tupV, lst := lstV, glob := fun n => .at 4 (cs n), clo := fun n l => .pr (.at 8 (cs n)) (.list l), exc := excV
    isNone := fun v => v == .at 0 [], isNone_none := rfl, same := fun a b => a == b, isExc := isExcV
    attr := fun n o => match n, o with
      | "_fmt", .at 3 [0] => pure (.at 2 t)
      | "_defaults", .at 3 [0] => pure (.at 0 [])
      | "default_format", .at 3 [0] => pure (.at 2 (cs "%"))
      | "validation_pattern", .at 3 [0] | "field_spec", .at 3 [0] | "fmt_spec", .at 3 [0] => pure (.at 4 (cs n))
      | "__dict__", .at 3 [1] => pure (.at 5 [])
      | _, _ => odd
    setattr := fun _ _ _ => odd
    call := fun n a => match n, a with
      | "_.search(_)", [_, .at 2 t] => pure (.at 1 [if percFound t then 1 else 0])
      | "_.match(_)", [_, .at 2 t] => pure (.at 1 [if !t.isEmpty && t.all wordCh then 1 else 0])
      | "_ % _", [.at 2 t, .at 5 []] => match percText (t.length + 1) t with | some r => pure (.at 2 r) | none => raise (excV "ValueError" [])
      | "_.format(**_)", [.at 2 t, .at 5 []] => match braceText t with | some r => pure (.at 2 r) | none => raise (excV "IndexError" [])
      | "_[_]", [.at 2 (c :: _), .int 0] => pure (.at 2 [c])
      | "_.parse(_)", [_, .at 2 t] => fun s => match bracePartsOf (t.length + 1) t [] with
        | some l => (.ok (.at 5 []), l.filterMap fun x => if x.1 = [] ∧ x.2 = none then none else some (tupV [.at 2 x.1, (match x.2 with | some n => .at 2 n | none => .at 0 []), (match x.2 with | some _ => .at 2 [] | none => .at 0 []), .at 0 []]))
        | none => (.error (excV "ValueError" []), s)
      | "iter(_)", [v] => pure v
      | _, _ => odd
    num := fun _ _ => odd, test := fun _ _ => odd, callKw := fun _ _ _ => odd
    truth := fun v => match v with | .at 1 [n] => pure (n != 0) | .at 2 t => pure (!t.isEmpty) | .at 0 [] => pure false | _ => odd
    text := fun v => match v with | .at 2 t => pure t | _ => odd
    repr := fun _ => odd, items := fun v => match v with | .pr _ l => pure l.unlist | _ => odd
    pair := fun _ => odd, triple := fun _ => odd
    next := fun _ s => match s with | [] => (.ok none, []) | x :: r => (.ok (some x), r)
    out := outV }
/-- "A format that `validate` accepts does not fail for a record that has the fields": of `%`, for all formats -/
def PercentValidLaw : Prop := ∀ t : T, (percentValidate (stW t) (ob 0) []).1 = .ok () → ∃ v, (percentFormat_ (stW t) (ob 0, ob 1) []).1 = .ok v
/-- `%(message)s %` -/
theorem percentValidLaw_refuted : ¬PercentValidLaw := fun h => by
  obtain ⟨v, e⟩ := h (cs "%(message)s %") (by decide +kernel)
  have : (percentFormat_ (stW (cs "%(message)s %")) (ob 0, ob 1) []).1 = .error (excV "ValueError" []) := by decide +kernel
  rw [this] at e; cases e
/-- The same of `{` -/
def BraceValidLaw : Prop := ∀ (t : T) (n : Nat), (braceValidate (stW t) n (ob 0) []).1 = .ok () → ∃ v, (braceFormat_ (stW t) (ob 0, ob 1) []).1 = .ok v
/-- `{0}` -/
theorem braceValidLaw_refuted : ¬BraceValidLaw := fun h => by
  obtain ⟨v, e⟩ := h (cs "{0}") 5 (by decide +kernel)
  have : (braceFormat_ (stW (cs "{0}")) (ob 0, ob 1) []).1 = .error (excV "IndexError" []) := by decide +kernel
  rw [this] at e; cases e
/-- The outside is not one in which everything fails: the plain formats are accepted and give a text. -/
theorem styles_plain : (percentValidate (stW (cs "%(message)s")) (ob 0) []).1 = .ok () ∧ (percentFormat_ (stW (cs "%(message)s")) (ob 0, ob 1) []).1 = .ok (.at 2 (cs "message")) ∧
    (braceValidate (stW (cs "a {message}")) 5 (ob 0) []).1 = .ok () ∧ (braceFormat_ (stW (cs "a {message}")) (ob 0, ob 1) []).1 = .ok (.at 2 (cs "a message")) := by decide +kernel

/-! ### validate of `$` -/

/-- What `Template.pattern` finds in a format: `$$`, `$name`, `${name}`, and a `$` with anything else after it -/
inductive Tok where | esc | named (n : T) | braced (n : T) | bare
def Tok.field : Tok → Option T | .named n | .braced n => some n | _ => none
def tokV : Tok → V | .esc => .at 30 [] | .named n => .at 31 n | .braced n => .at 32 n | .bare => .at 33 []
/-- The format has the finds `l`; the record has the names of `has`. `substitute` raises ValueError for a bare `$` and KeyError for a name that is not there. -/
def doW (l : List Tok) (has : T → Bool) : World (List V) V :=
  let odd {α : Type} : M (List V) V α := raise (excV "odd" [])
  { stW [] with
    attr := fun n o => match n, o with
      | "_fmt", .at 3 [0] => pure (.at 2 [])
      | "_tpl", .at 3 [0] => pure (.at 12 [])
      | "_defaults", .at 3 [0] => pure (.at 0 [])
      | "__dict__", .at 3 [1] => pure (.at 5 [])
      | _, _ => odd
    call := fun n a => match n, a with
      | "Template.pattern", [] => pure (.at 13 [])
      | "_.finditer(_)", _ => fun _ => (.ok (.at 5 []), l.map tokV)
      | "iter(_)", [v] => pure v
      | "_.groupdict()", [v] => pure v
      | "_[_]", [.at 31 n, .at 2 g] => pure (if g = cs "named" then .at 2 n else .at 0 [])
      | "_[_]", [.at 32 n, .at 2 g] => pure (if g = cs "braced" then .at 2 n else .at 0 [])
      | "_[_]", _ => pure (.at 0 [])
      | "_.group(_)", [.at 30 [], _] => pure (.at 2 (cs "$$"))
      | "_.group(_)", [.at 33 [], _] => pure (.at 2 (cs "$"))
      | "_.substitute(**_)", [.at 12 [], .at 5 []] => if l.any (fun x => match x with | .bare => true | _ => false) then raise (excV "ValueError" []) else
          if l.all (fun x => match x.field with | some n => has n | none => true) then pure (.at 2 []) else raise (excV "KeyError" [])
      | _, _ => odd
    test := fun n a => match n, a with | "_ == _", [.at 2 a, .at 2 b] => pure (a == b) | _, _ => odd }
/-- `StringTemplateStyle.validate` accepts a format if and only if it has no bare `$` and names a field; and one that it accepts does not fail for a record that has the fields that it names. The names that the pattern finds are not empty. -/
def DollarValidLaw : Prop := ∀ (l : List Tok) (has : T → Bool) (n : Nat), (∀ x ∈ l, x.field ≠ some []) → l.length < n →
  ((dollarValidate (doW l has) n (ob 0) []).1 = .ok () ↔ (∀ x ∈ l, x ≠ .bare) ∧ ∃ x ∈ l, x.field ≠ none) ∧
  ((dollarValidate (doW l has) n (ob 0) []).1 = .ok () → (∀ x ∈ l, ∀ f, x.field = some f → has f = true) → ∃ v, (dollarFormat_ (doW l has) (ob 0, ob 1) []).1 = .ok v)
theorem dollar_part (l has) (b : Bool) (x : Tok) (hx : x.field ≠ some []) (s : List V) : dollarPart (doW l has) b (tokV x) s =
    ((match x with | .esc => .ok b | .bare => .error (excV "ValueError" [.at 2 (cs "invalid format: bare '$' not allowed")]) | _ => .ok true), s) := by
  cases x with
  | esc => rfl
  | bare => rfl
  | named n => cases n with | nil => exact absurd rfl hx | cons c n => rfl
  | braced n => cases n with | nil => exact absurd rfl hx | cons c n => rfl
theorem dollar_loop (l0 has) : ∀ (l : List Tok) (n : Nat) (b : Bool), (∀ x ∈ l, x.field ≠ some []) → l.length < n →
    (∃ e s, forX (doW l0 has) (dollarPart (doW l0 has)) (.at 5 []) n b (l.map tokV) = (.error e, s) ∧ ∃ x ∈ l, x = .bare) ∨
    (∃ b' s, forX (doW l0 has) (dollarPart (doW l0 has)) (.at 5 []) n b (l.map tokV) = (.ok b', s) ∧ (∀ x ∈ l, x ≠ .bare) ∧ (b' = true ↔ b = true ∨ ∃ x ∈ l, x.field ≠ none))
  | [], n, b, _, hn => by
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by simp at hn; omega⟩
    exact .inr ⟨b, [], rfl, by simp, by simp⟩
  | x :: l, n, b, hx, hn => by
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hl : l.length < n := by simp at hn; omega
    have ih := fun b => dollar_loop l0 has l n b (fun y hy => hx y (List.mem_cons_of_mem _ hy)) hl
    have p := dollar_part l0 has b x (hx x List.mem_cons_self) (l.map tokV)
    have go : ∀ b', dollarPart (doW l0 has) b (tokV x) (l.map tokV) = (.ok b', l.map tokV) →
        forX (doW l0 has) (dollarPart (doW l0 has)) (.at 5 []) (n + 1) b ((x :: l).map tokV) = forX (doW l0 has) (dollarPart (doW l0 has)) (.at 5 []) n b' (l.map tokV) := fun b' e => by
      unfold forX; rw [whileX]
      refine Eq.trans (okB (a := (.inl b' : Bool ⊕ Bool)) (s' := l.map tokV) ?_) rfl
      refine Eq.trans (okB (a := some (tokV x)) (s' := l.map tokV) rfl) ?_
      exact Eq.trans (okB e) rfl
    cases x with
    | bare =>
      refine .inl ⟨excV "ValueError" [.at 2 (cs "invalid format: bare '$' not allowed")], l.map tokV, ?_, .bare, List.mem_cons_self, rfl⟩
      rfl
    | esc =>
      rw [go b p]; rcases ih b with ⟨e, s, h, y, hy, r⟩ | ⟨b', s, h, h1, h2⟩
      · exact .inl ⟨e, s, h, y, List.mem_cons_of_mem _ hy, r⟩
      · exact .inr ⟨b', s, h, by simpa using h1, by rw [h2]; simp [Tok.field]⟩
    | named f =>
      rw [go true p]; rcases ih true with ⟨e, s, h, y, hy, r⟩ | ⟨b', s, h, h1, h2⟩
      · exact .inl ⟨e, s, h, y, List.mem_cons_of_mem _ hy, r⟩
      · exact .inr ⟨b', s, h, by simpa using h1, by rw [h2]; simp [Tok.field]⟩
    | braced f =>
      rw [go true p]; rcases ih true with ⟨e, s, h, y, hy, r⟩ | ⟨b', s, h, h1, h2⟩
      · exact .inl ⟨e, s, h, y, List.mem_cons_of_mem _ hy, r⟩
      · exact .inr ⟨b', s, h, by simpa using h1, by rw [h2]; simp [Tok.field]⟩
theorem dollarValidLaw_proven : DollarValidLaw := fun l has n hx hn => by
  have first : ((dollarValidate (doW l has) n (ob 0) []).1 = .ok () ↔ (∀ x ∈ l, x ≠ .bare) ∧ ∃ x ∈ l, x.field ≠ none) := by
    have run : dollarValidate (doW l has) n (ob 0) [] = (do let b ← forX (doW l has) (dollarPart (doW l has)) (.at 5 []) n false; if b = false then fail (doW l has) "ValueError" (cs "invalid format: no fields") : M (List V) V Unit) (l.map tokV) := rfl
    rw [run, bind_run]
    rcases dollar_loop l has l n false hx hn with ⟨e, s, h, y, hy, r⟩ | ⟨b', s, h, h1, h2⟩
    · rw [h]; constructor
      · intro h; cases h
      · intro h; exact absurd r (h.1 y hy)
    · rw [h]; dsimp only; cases b' with
      | true => exact ⟨fun _ => ⟨h1, by simpa using h2.1 rfl⟩, fun _ => rfl⟩
      | false => constructor
                 · intro h; cases h
                 · intro h; exact absurd (h2.2 (.inr h.2)) (by decide)
  refine ⟨first, fun h hf => ⟨.at 2 [], ?_⟩⟩
  have hb := (first.1 h).1
  have run : (dollarFormat_ (doW l has) (ob 0, ob 1) []).1 = ((if l.any (fun x => match x with | .bare => true | _ => false) then raise (excV "ValueError" []) else
          if l.all (fun x => match x.field with | some n => has n | none => true) then pure (.at 2 []) else raise (excV "KeyError" []) : M (List V) V V) []).1 := rfl
  rw [run, ite_eq_right, ite_eq_left]
  · rfl
  · rw [List.all_eq_true]; intro x hx; cases e : x.field with
    | none => rfl
    | some f => exact hf x hx f e
  · rw [List.any_eq_true]; rintro ⟨x, hx, e⟩; cases x with
    | bare => exact hb _ hx rfl
    | _ => cases e
end PyLean.TextLibs.Lg
