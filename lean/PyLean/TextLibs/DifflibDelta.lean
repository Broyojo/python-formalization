import PyLean.TextLibs.DifflibDiffer

/-!
`Differ.compare`, `ndiff` and `restore` (`Lib/difflib.py:836-875`, `:1324-1359`, `:2075-2105`). See DifflibDiffer.lean for the
limits.
-/

namespace PyLean.TextLibs.Difflib

open PyLean
open PyLean.CoreLibs.Functools.Eff (EM raise lift bind_run pure_run raise_run ite_run)

/-! ### `compare` and `ndiff` -/

/-- `SequenceMatcher(self.linejunk, a, b).get_opcodes()`, `:862-863`, on a new matcher. -/
def opsM {σ L : Type} (o : Ops L) (linejunk : Option (L → EM σ Bool)) (a b : List L) : EM σ (List Op) := fun s =>
  match initM o (some linejunk) (some (.seq 1 a)) (some (.seq 2 b)) none ({}, s) with
  | (.error e, (_, s)) => (.error e, s)
  | (.ok _, (m, s)) => match m.smo with
    | none => (.error .modelFuel, s)
    | some m => ((getOpcodesO o m).2, s)

/-- What `compare` runs on: `__hash__` and `__eq__` of the lines, `str()` of a line, and `self._fancy_replace`. -/
structure CmpW (σ L : Type) where
  ops : Ops L
  str : L → EM σ Str
  fancy : List L → Nat → Nat → List L → Nat → Nat → Prog σ Str

/-- The `g` of an opcode, `:864-873`. -/
def pieceM {σ L : Type} (W : CmpW σ L) (a b : List L) : Op → Prog σ Str
  | (.replace, alo, ahi, blo, bhi) => W.fancy a alo ahi b blo bhi
  | (.delete, alo, ahi, _, _) => dumpM W.str [45] a alo ahi
  | (.insert, _, _, blo, bhi) => dumpM W.str [43] b blo bhi
  | (.equal, alo, ahi, _, _) => dumpM W.str [32] a alo ahi

/-- `compare`, `:836-875`. -/
def compareM {σ L : Type} (W : CmpW σ L) (linejunk : Option (L → EM σ Bool)) (a b : List L) : Prog σ Str :=
  .act (opsM W.ops linejunk a b) fun ops => Prog.each ops (pieceM W a b)

/-- `ndiff`, `:1324-1359`: `Differ(linejunk, charjunk).compare(a, b)`. An argument left out is `none`. `W` is what a `Differ`
with this `charjunk` compares with. -/
def ndiffM {σ L : Type} (W : Option (Nat → EM σ Bool) → CmpW σ L) (a b : List L) (linejunk : Option (Option (L → EM σ Bool)))
    (charjunk : Option (Option (Nat → EM σ Bool))) : Prog σ Str :=
  compareM (W (charjunk.getD (some fun c => pure (isCharJunk c)))) (linejunk.getD none) a b

/-- The matcher of `compare` as `chained` leaves it: `linejunk` for `isjunk`, `autojunk` on, and empty caches. -/
def cmpStart {σ L : Type} (linejunk : Option (L → EM σ Bool)) (a b : List L) : MObj σ L :=
  { isjunk := linejunk, autojunk := true, a := .seq 1 a, b := .seq 2 b, b2j := none, bjunk := none, bpopular := none,
    matchingBlocks := some none, opcodes := some none, fullbcount := some none }

/-- The lines of an opcode: those of `_fancy_replace` for `replace`; `'- '` lines of `a` for `delete`, `'+ '` lines of `b` for
`insert` and `'  '` lines of `a` for `equal`. -/
def piece {σ L : Type} (W : CmpW σ L) (a b : List L) (x : Op) : Prog σ Str :=
  if x.1 = .replace then W.fancy a x.2.1 x.2.2.1 b x.2.2.2.1 x.2.2.2.2
  else Prog.each (if x.1 = .insert then tagged 43 b x.2.2.2.1 x.2.2.2.2 else tagged (if x.1 = .delete then 45 else 32) a x.2.1 x.2.2.1)
    (lineM W.str)

/-- `f` is `compare`, by what each `next()` does. The first one fills the matcher (`chained`, from `textlibs-difflib-chain-b-body`),
with every call of `linejunk`, and runs `get_opcodes`; an exception of these comes out there. Then the opcodes in order. -/
def CompareIs (f : ∀ {σ L : Type}, CmpW σ L → Option (L → EM σ Bool) → List L → List L → Prog σ Str) : Prop :=
  ∀ (σ L : Type) (W : CmpW σ L) (linejunk : Option (L → EM σ Bool)) (a b : List L) (n : Nat) (s : σ),
    match chained W.ops b (cmpStart linejunk a b) s with
    | (.error e, (_, s')) => (f W linejunk a b).runs (n + 1) s = (.error e, s') :: over n s'
    | (.ok (), (m, s')) => ∃ m', m.smo = some m' ∧ m'.a = a ∧ m'.b = b ∧ m'.blocks = none ∧ m'.opcodes = none ∧
      match (getOpcodesO W.ops m').2 with
      | .error e => (f W linejunk a b).runs (n + 1) s = (.error e, s') :: over n s'
      | .ok ops => (f W linejunk a b).runs (n + 1) s = (Prog.each ops (piece W a b)).runs (n + 1) s'

theorem piece_eq {σ L : Type} (W : CmpW σ L) (a b : List L) : pieceM W a b = piece W a b := by
  funext x
  obtain ⟨t, i, j, k, l⟩ := x
  cases t <;> simp [pieceM, piece, dumpM_eq]

def CompareBody : Prop := CompareIs compareM
theorem compareBody_proven : CompareBody := by
  intro σ L W ju a b n s
  have hi := initBody_proven σ L W.ops (some ju) (some (.seq 1 a)) (some (.seq 2 b)) none s
  have hi : initM W.ops (some ju) (some (.seq 1 a)) (some (.seq 2 b)) none ({}, s) = chained W.ops b (cmpStart ju a b) s := hi
  have ho : opsM W.ops ju a b s = match chained W.ops b (cmpStart ju a b) s with
      | (.error e, (_, s)) => (.error e, s)
      | (.ok _, (m, s)) => match m.smo with
        | none => (.error .modelFuel, s)
        | some m => ((getOpcodesO W.ops m).2, s) := by
    simp only [opsM, hi]
  have hm : ∀ m s', chained W.ops b (cmpStart ju a b) s = (.ok (), (m, s')) →
      ∃ m', m.smo = some m' ∧ m'.a = a ∧ m'.b = b ∧ m'.blocks = none ∧ m'.opcodes = none := by
    intro m s' h
    simp only [chained] at h
    split at h
    · cases h
    · split at h
      · cases h
      · simp only [Prod.mk.injEq, true_and] at h
        obtain ⟨rfl, _⟩ := h
        exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩
  rcases hc : chained W.ops b (cmpStart ju a b) s with ⟨r, m, s'⟩
  rw [hc] at ho
  cases r with
  | error e =>
    dsimp only at ho ⊢
    rw [compareM, act_runs, ho]
  | ok u =>
    obtain ⟨m', h1, h2, h3, h4, h5⟩ := hm m s' hc
    dsimp only at ho ⊢
    refine ⟨m', h1, h2, h3, h4, h5, ?_⟩
    rw [h1] at ho
    dsimp only at ho
    cases hg : (getOpcodesO W.ops m').2 with
    | error e => dsimp only; rw [compareM, act_runs, ho, hg]
    | ok ops => dsimp only; rw [compareM, act_runs, ho, hg, piece_eq]

theorem compare_unique {f : ∀ {σ L : Type}, CmpW σ L → Option (L → EM σ Bool) → List L → List L → Prog σ Str} (h : CompareIs f)
    {σ L : Type} (W : CmpW σ L) (ju : Option (L → EM σ Bool)) (a b : List L) (n : Nat) (s : σ) :
    (f W ju a b).runs n s = (compareM W ju a b).runs n s := by
  cases n with
  | zero => rfl
  | succ n =>
    have h1 := h σ L W ju a b n s
    have h2 := compareBody_proven σ L W ju a b n s
    rcases hc : chained W.ops b (cmpStart ju a b) s with ⟨r, m, s'⟩
    rw [hc] at h1 h2
    cases r with
    | error e => exact h1.trans h2.symm
    | ok u =>
      obtain ⟨m1, a1, _, _, _, _, h1⟩ := h1
      obtain ⟨m2, a2, _, _, _, _, h2⟩ := h2
      have hm : m1 = m2 := Option.some.inj (a1.symm.trans a2)
      subst hm
      cases hg : (getOpcodesO W.ops m1).2 with
      | error e => rw [hg] at h1 h2; exact h1.trans h2.symm
      | ok ops => rw [hg] at h1 h2; exact h1.trans h2.symm

/-- `f` is `ndiff`: `compare` with `linejunk` for the lines and `charjunk` for the characters. `linejunk` left out is `None`, and
`charjunk` left out is `IS_CHARACTER_JUNK`, true for a space and a tab alone; `charjunk=None` is no filter. -/
def NdiffIs (f : ∀ {σ L : Type}, (Option (Nat → EM σ Bool) → CmpW σ L) → List L → List L → Option (Option (L → EM σ Bool)) →
    Option (Option (Nat → EM σ Bool)) → Prog σ Str) : Prop :=
  ∀ (σ L : Type) (W : Option (Nat → EM σ Bool) → CmpW σ L) (a b : List L) (n : Nat) (s : σ),
    let blank : Nat → EM σ Bool := fun c s => (.ok (decide (c = 32 ∨ c = 9)), s)
    (∀ lj cj, (f W a b (some lj) (some cj)).runs n s = (compareM (W cj) lj a b).runs n s) ∧
    (∀ cj, (f W a b none (some cj)).runs n s = (compareM (W cj) none a b).runs n s) ∧
    (∀ lj, (f W a b (some lj) none).runs n s = (compareM (W (some blank)) lj a b).runs n s) ∧
    (f W a b none none).runs n s = (compareM (W (some blank)) none a b).runs n s

def NdiffBody : Prop := NdiffIs ndiffM
theorem ndiffBody_proven : NdiffBody := by
  intro σ L W a b n s blank
  have hb : (fun c => pure (isCharJunk c) : Nat → EM σ Bool) = blank := by
    funext c s
    simp only [pure_run, blank, isCharJunk]
    congr 2
  refine ⟨fun lj cj => rfl, fun cj => rfl, fun lj => ?_, ?_⟩ <;> simp only [ndiffM, Option.getD_none, Option.getD_some, hb]

theorem ndiff_unique {f : ∀ {σ L : Type}, (Option (Nat → EM σ Bool) → CmpW σ L) → List L → List L → Option (Option (L → EM σ Bool)) →
    Option (Option (Nat → EM σ Bool)) → Prog σ Str} (h : NdiffIs f) {σ L : Type} (W : Option (Nat → EM σ Bool) → CmpW σ L)
    (a b : List L) (lj : Option (Option (L → EM σ Bool))) (cj : Option (Option (Nat → EM σ Bool))) (n : Nat) (s : σ) :
    (f W a b lj cj).runs n s = (ndiffM W a b lj cj).runs n s := by
  have h1 := h σ L W a b n s
  have h2 := ndiffBody_proven σ L W a b n s
  cases lj <;> cases cj
  · exact h1.2.2.2.trans h2.2.2.2.symm
  · exact (h1.2.1 _).trans (h2.2.1 _).symm
  · exact (h1.2.2.1 _).trans (h2.2.2.1 _).symm
  · exact (h1.1 _ _).trans (h2.1 _ _).symm

/-! ### `restore` -/

/-- `for x in g: f(x)`, where `g` is any iterator. -/
def Prog.iter {σ β γ : Type} (f : γ → Prog σ β) : Prog σ γ → Prog σ β
  | .done => .done
  | .fail e => .fail e
  | .yield x k => f x ++ iter f k
  | .run w k => .run w fun s => iter f (k s)

/-- What `restore` runs: `int(which)`, `'%r' % which`, `iter(delta)`, and `line[:2]` and `line[2:]` of a line. `cut` gives `none`
for an object that equals no `str`; what `tail` gives is yielded as it is. -/
structure RestW (σ L O : Type) where
  int : EM σ Int
  repr : EM σ String
  delta : EM σ (Prog σ L)
  cut : L → EM σ (Option Str)
  tail : L → EM σ O

/-- `:2097-2101`: the second prefix. A `KeyError` of `int(which)` itself is caught too. -/
def tagM {σ L O : Type} (W : RestW σ L O) : EM σ Str := fun s =>
  let unknown : EM σ Str := do
    let r ← W.repr
    raise (.valueError ("unknown delta choice (must be 1 or 2): " ++ r))
  match W.int s with
  | (.ok i, s) => if i = 1 then (.ok [45, 32], s) else if i = 2 then (.ok [43, 32], s) else unknown s
  | (.error (.keyError _), s) => unknown s
  | (.error e, s) => (.error e, s)

/-- The body of the `for`, `:2104-2105`. -/
def restLine {σ L O : Type} (W : RestW σ L O) (tag : Str) (line : L) : Prog σ O :=
  .act (W.cut line) fun c => if c = some [32, 32] ∨ c = some tag then .act (W.tail line) fun o => .yield o .done else .done

/-- `restore`, `:2075-2105`. -/
def restoreM {σ L O : Type} (W : RestW σ L O) : Prog σ O :=
  .act (tagM W) fun tag => .act W.delta fun d => d.iter (restLine W tag)

/-- `g` is the loop of `restore` over what is left of a delta: the end and an exception of the delta come out; a line that starts
with two spaces or with the tag is yielded without them, and any other is dropped with no trace; exceptions of the slices come
out. -/
def LoopIs {σ L O : Type} (W : RestW σ L O) (tag : Str) (g : Prog σ L → Prog σ O) : Prop :=
  ∀ (d : Prog σ L) (n : Nat) (s : σ), match d.next s with
    | ((.ok none, s'), _) => (g d).runs (n + 1) s = (.ok none, s') :: over n s'
    | ((.error e, s'), _) => (g d).runs (n + 1) s = (.error e, s') :: over n s'
    | ((.ok (some x), s'), d') => match W.cut x s' with
      | (.error e, s') => (g d).runs (n + 1) s = (.error e, s') :: over n s'
      | (.ok c, s') =>
        (c ≠ some (toStr "  ") → c ≠ some tag → (g d).runs (n + 1) s = (g d').runs (n + 1) s') ∧
        (c = some (toStr "  ") ∨ c = some tag → (g d).runs (n + 1) s = match W.tail x s' with
          | (.error e, s') => (.error e, s') :: over n s'
          | (.ok o, s') => (.ok (some o), s') :: (g d').runs n s')

/-- `f` is `restore`. At the first `next()`: `int(which)`, whose exception comes out, except a `KeyError`; for 1 and 2 `iter(delta)`
and the loop with the tag `'- '` or `'+ '`; for any other number, and for that `KeyError`, `ValueError` with the `repr`. -/
def RestoreIs (f : ∀ {σ L O : Type}, RestW σ L O → Prog σ O) : Prop :=
  ∀ (σ L O : Type) (W : RestW σ L O), ∃ g : Str → Prog σ L → Prog σ O, (∀ tag, LoopIs W tag (g tag)) ∧ ∀ (n : Nat) (s : σ),
    let R := (f W).runs (n + 1) s
    let go (tag : Str) (s : σ) : Prop := match W.delta s with
      | (.error e, s') => R = (.error e, s') :: over n s'
      | (.ok d, s') => R = (g tag d).runs (n + 1) s'
    let unknown (s : σ) : Prop := match W.repr s with
      | (.error e, s') => R = (.error e, s') :: over n s'
      | (.ok r, s') => R = (.error (.valueError ("unknown delta choice (must be 1 or 2): " ++ r)), s') :: over n s'
    match W.int s with
    | (.ok i, s') => (i = 1 → go (toStr "- ") s') ∧ (i = 2 → go (toStr "+ ") s') ∧ (i ≠ 1 → i ≠ 2 → unknown s')
    | (.error (.keyError _), s') => unknown s'
    | (.error e, s') => R = (.error e, s') :: over n s'

theorem two_spaces : toStr "  " = [32, 32] := by decide

theorem iter_loop {σ L O : Type} (W : RestW σ L O) (tag : Str) : LoopIs W tag (Prog.iter (restLine W tag)) := by
  intro d
  induction d with
  | done => intro n s; exact done_runs s (n + 1)
  | fail e => intro n s; exact fail_runs e s n
  | run w k ih => intro n s; exact ih s n (w s)
  | yield x k _ =>
    intro n s
    simp only [Prog.next, Prog.iter, restLine]
    rw [Prog.act_append, act_runs]
    rcases W.cut x s with ⟨r, s'⟩
    cases r with
    | error e => rfl
    | ok c =>
      dsimp only
      rw [two_spaces]
      refine ⟨fun h h' => ?_, fun h => ?_⟩
      · rw [ite_eq_right (fun h2 => h2.elim h h')]
        rfl
      · rw [ite_eq_left h, Prog.act_append, act_runs]
        rcases W.tail x s' with ⟨r, s2⟩
        cases r <;> rfl

theorem loop_unique {σ L O : Type} {W : RestW σ L O} {tag : Str} {g g' : Prog σ L → Prog σ O} (h : LoopIs W tag g) (h' : LoopIs W tag g') :
    ∀ d n s, (g d).runs n s = (g' d).runs n s := by
  have step : ∀ d s, (∀ n s', (g (d.next s).2).runs n s' = (g' (d.next s).2).runs n s') → ∀ n, (g d).runs n s = (g' d).runs n s := by
    intro d s hd n
    cases n with
    | zero => rfl
    | succ n =>
      have h1 := h d n s
      have h2 := h' d n s
      rcases hn : d.next s with ⟨⟨r, s'⟩, d'⟩
      rw [hn] at h1 h2 hd
      cases r with
      | error e => exact h1.trans h2.symm
      | ok x =>
        cases x with
        | none => exact h1.trans h2.symm
        | some x =>
          dsimp only at h1 h2 hd
          rcases hc : W.cut x s' with ⟨r, s2⟩
          rw [hc] at h1 h2
          cases r with
          | error e => exact h1.trans h2.symm
          | ok c =>
            dsimp only at h1 h2
            by_cases hq : c = some (toStr "  ") ∨ c = some tag
            · rw [h1.2 hq, h2.2 hq]
              rcases W.tail x s2 with ⟨r, s3⟩
              cases r with
              | error e => rfl
              | ok o => dsimp only; rw [hd]
            · have q1 : c ≠ some (toStr "  ") := fun e => hq (.inl e)
              have q2 : c ≠ some tag := fun e => hq (.inr e)
              rw [h1.1 q1 q2, h2.1 q1 q2, hd]
  have all : ∀ d, (∀ s n s', (g (Prog.next d s).2).runs n s' = (g' (Prog.next d s).2).runs n s') ∧ ∀ n s, (g d).runs n s = (g' d).runs n s := by
    intro d
    have done : ∀ n s, (g .done).runs n s = (g' .done).runs n s := by
      intro n s
      cases n with
      | zero => rfl
      | succ n => exact (h .done n s).trans (h' .done n s).symm
    induction d with
    | done => exact ⟨fun _ => done, done⟩
    | fail e => exact ⟨fun _ => done, fun n s => step (.fail e) s done n⟩
    | yield x k ih => exact ⟨fun _ => ih.2, fun n s => step (.yield x k) s ih.2 n⟩
    | run w k ih => exact ⟨fun s => (ih s).1 (w s), fun n s => step (.run w k) s ((ih s).1 (w s)) n⟩
  exact fun d => (all d).2

def RestoreBody : Prop := RestoreIs restoreM
theorem restoreBody_proven : RestoreBody := by
  intro σ L O W
  refine ⟨fun tag => Prog.iter (restLine W tag), iter_loop W, ?_⟩
  intro n s
  have n1 : toStr "- " = [45, 32] := by decide
  have n2 : toStr "+ " = [43, 32] := by decide
  have go : ∀ tag s', tagM W s = (.ok tag, s') → match W.delta s' with
      | (.error e, s') => (restoreM W).runs (n + 1) s = (.error e, s') :: over n s'
      | (.ok d, s') => (restoreM W).runs (n + 1) s = (Prog.iter (restLine W tag) d).runs (n + 1) s' := by
    intro tag s' ht
    rw [restoreM, act_runs, ht]
    dsimp only
    rw [act_runs]
    rcases W.delta s' with ⟨r, s2⟩
    cases r <;> rfl
  have bad : ∀ e s', tagM W s = (.error e, s') → (restoreM W).runs (n + 1) s = (.error e, s') :: over n s' := by
    intro e s' ht
    rw [restoreM, act_runs, ht]
  have unknown : ∀ s', tagM W s = (do let r ← W.repr; raise (.valueError ("unknown delta choice (must be 1 or 2): " ++ r)) : EM σ Str) s' →
      match W.repr s' with
      | (.error e, s') => (restoreM W).runs (n + 1) s = (.error e, s') :: over n s'
      | (.ok r, s') => (restoreM W).runs (n + 1) s =
          (.error (.valueError ("unknown delta choice (must be 1 or 2): " ++ r)), s') :: over n s' := by
    intro s' ht
    rw [bind_run] at ht
    rcases hr : W.repr s' with ⟨r, s2⟩
    rw [hr] at ht
    cases r <;> exact bad _ _ ht
  dsimp only
  have htag : ∀ r, W.int s = r → tagM W s = match r with
      | (.ok i, s) => if i = 1 then (.ok [45, 32], s) else if i = 2 then (.ok [43, 32], s) else
          (do let r ← W.repr; raise (.valueError ("unknown delta choice (must be 1 or 2): " ++ r)) : EM σ Str) s
      | (.error (.keyError _), s) => (do let r ← W.repr; raise (.valueError ("unknown delta choice (must be 1 or 2): " ++ r)) : EM σ Str) s
      | (.error e, s) => (.error e, s) := by
    intro r h; subst h; rfl
  rcases hi : W.int s with ⟨r, s'⟩
  have ht := htag _ hi
  cases r with
  | ok i =>
    refine ⟨fun h => ?_, fun h => ?_, fun h h' => ?_⟩
    · subst h; rw [n1]; exact go _ _ ht
    · subst h; rw [n2]; exact go _ _ ht
    · dsimp only at ht
      rw [ite_eq_right h, ite_eq_right h'] at ht
      exact unknown _ ht
  | error e =>
    cases e with
    | keyError m => exact unknown _ ht
    | _ => exact bad _ _ ht

theorem restore_unique {f : ∀ {σ L O : Type}, RestW σ L O → Prog σ O} (h : RestoreIs f) {σ L O : Type} (W : RestW σ L O) (n : Nat) (s : σ) :
    (f W).runs n s = (restoreM W).runs n s := by
  cases n with
  | zero => rfl
  | succ n =>
    obtain ⟨g, hg, h1⟩ := h σ L O W
    obtain ⟨g', hg', h2⟩ := restoreBody_proven σ L O W
    replace h1 := h1 n s
    replace h2 := h2 n s
    dsimp only at h1 h2
    have go : ∀ (R R' : List (Py (Option O) × σ)) (tag : Str) (s' : σ),
        (match W.delta s' with
          | (.error e, s') => R = (.error e, s') :: over n s'
          | (.ok d, s') => R = (g tag d).runs (n + 1) s') →
        (match W.delta s' with
          | (.error e, s') => R' = (.error e, s') :: over n s'
          | (.ok d, s') => R' = (g' tag d).runs (n + 1) s') → R = R' := by
      intro R R' tag s' a a'
      rcases hd : W.delta s' with ⟨r, s2⟩
      rw [hd] at a a'
      cases r with
      | error e => exact a.trans a'.symm
      | ok d => exact a.trans ((loop_unique (hg tag) (hg' tag) d _ _).trans a'.symm)
    have unknown : ∀ (R R' : List (Py (Option O) × σ)) (s' : σ),
        (match W.repr s' with
          | (.error e, s') => R = (.error e, s') :: over n s'
          | (.ok r, s') => R = (.error (.valueError ("unknown delta choice (must be 1 or 2): " ++ r)), s') :: over n s') →
        (match W.repr s' with
          | (.error e, s') => R' = (.error e, s') :: over n s'
          | (.ok r, s') => R' = (.error (.valueError ("unknown delta choice (must be 1 or 2): " ++ r)), s') :: over n s') → R = R' := by
      intro R R' s' a a'
      rcases hd : W.repr s' with ⟨r, s2⟩
      rw [hd] at a a'
      cases r <;> exact a.trans a'.symm
    rcases hi : W.int s with ⟨r, s'⟩
    rw [hi] at h1 h2
    cases r with
    | ok i =>
      dsimp only at h1 h2
      by_cases c1 : i = 1
      · exact go _ _ _ _ (h1.1 c1) (h2.1 c1)
      · by_cases c2 : i = 2
        · exact go _ _ _ _ (h1.2.1 c2) (h2.2.1 c2)
        · exact unknown _ _ _ (h1.2.2 c1 c2) (h2.2.2 c1 c2)
    | error e =>
      cases e with
      | keyError m => exact unknown _ _ _ h1 h2
      | _ => exact h1.trans h2.symm

end PyLean.TextLibs.Difflib
