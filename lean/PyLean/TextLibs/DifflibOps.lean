import PyLean.TextLibs.DifflibWalk
import PyLean.TextLibs.DifflibHtmlProps
import PyLean.Binary64.DtoaQuick

/-!
`get_opcodes`, `get_grouped_opcodes`, `ratio` and `real_quick_ratio` (`Lib/difflib.py:493-662`), whole bodies, for any
elements and any matcher.
-/

namespace PyLean.TextLibs.Difflib

open PyLean PyLean.Binary64

variable {α : Type}

/-! ### `get_opcodes` -/

/-- The change between two matches: from `a[i:i']` to `b[j:j']`. -/
def gap (i i' j j' : Nat) : List Op :=
  match decide (i < i'), decide (j < j') with
  | true, true => [(.replace, i, i', j, j')]
  | true, false => [(.delete, i, i', j, j')]
  | false, true => [(.insert, i, i', j, j')]
  | false, false => []

/-- The opcodes of a list of blocks: for each block, the change since the end of the block before it (`(0, 0)` for the first),
then the block, unless it is empty. -/
def opsOf (l : List T) : List Op :=
  (((0, 0, 0) :: l).zip l).flatMap fun (p, x) =>
    gap (p.1 + p.2.2) x.1 (p.2.1 + p.2.2) x.2.1 ++
      if x.2.2 = 0 then [] else [(.equal, x.1, x.1 + x.2.2, x.2.1, x.2.1 + x.2.2)]

/-- `f` is `get_opcodes`: the cached list as it is; else those of `get_matching_blocks`, which are cached. When that raises, its
exception comes out, and the empty list assigned before the call (`:525`) stays in the cache. -/
def OpcodesIs (f : ∀ {α : Type}, Ops α → SMO α → SMO α × Py (List Op)) : Prop :=
  ∀ (α : Type) (o : Ops α) (s : SMO α),
    (∀ l, s.opcodes = some l → f o s = (s, .ok l)) ∧
    (s.opcodes = none →
      (∀ e, (blocksM o s).2 = .error e → f o s = ({ s with opcodes := some [] }, .error e)) ∧
      ∀ l, (blocksM o s).2 = .ok l → f o s = ({ s with blocks := some l, opcodes := some (opsOf l) }, .ok (opsOf l)))

theorem opLoop_eq : ∀ (l : List T) (p : T), opLoop l (p.1 + p.2.2) (p.2.1 + p.2.2) =
    ((p :: l).zip l).flatMap fun (p, x) => gap (p.1 + p.2.2) x.1 (p.2.1 + p.2.2) x.2.1 ++
      if x.2.2 = 0 then [] else [(.equal, x.1, x.1 + x.2.2, x.2.1, x.2.1 + x.2.2)] := by
  intro l
  induction l with
  | nil => intro p; rfl
  | cons x r ih =>
    intro p
    obtain ⟨ai, bj, k⟩ := x
    have := ih (ai, bj, k)
    simp only at this
    simp only [opLoop, this, List.zip_cons_cons, List.flatMap_cons, gap]
    congr 1
    congr 1
    · by_cases h1 : p.1 + p.2.2 < ai <;> by_cases h2 : p.2.1 + p.2.2 < bj <;> simp [h1, h2]
    · by_cases h : k = 0 <;> simp [h]

theorem opLoop_ops (l : List T) : opLoop l 0 0 = opsOf l := opLoop_eq l (0, 0, 0)

/-! `find_longest_match` and `get_matching_blocks` do not look at the cached opcodes. -/

theorem outer_opcodes (o : Ops α) (s : SMO α) (x : Option (List Op)) (blo bhi ahi : Nat) : ∀ (f i : Nat) (old : List (Nat × Nat))
    (best : Best), outerO o { s with opcodes := x } blo bhi ahi f i old best = outerO o s blo bhi ahi f i old best := by
  intro f
  induction f with
  | zero => intro i old best; rfl
  | succ f ih => intro i old best; simp only [outerO, ih]

theorem extL_opcodes (o : Ops α) (s : SMO α) (x : Option (List Op)) (junk : Bool) (alo blo : Nat) : ∀ (f : Nat) (b : Best),
    extendLeftO o { s with opcodes := x } junk alo blo f b = extendLeftO o s junk alo blo f b := by
  intro f
  induction f with
  | zero => intro b; rfl
  | succ f ih =>
    intro b
    have : ∀ i j, extTestO o { s with opcodes := x } junk i j = extTestO o s junk i j := fun _ _ => rfl
    simp only [extendLeftO, ih, this]

theorem extR_opcodes (o : Ops α) (s : SMO α) (x : Option (List Op)) (junk : Bool) (ahi bhi : Nat) : ∀ (f : Nat) (b : Best),
    extendRightO o { s with opcodes := x } junk ahi bhi f b = extendRightO o s junk ahi bhi f b := by
  intro f
  induction f with
  | zero => intro b; rfl
  | succ f ih =>
    intro b
    have : ∀ i j, extTestO o { s with opcodes := x } junk i j = extTestO o s junk i j := fun _ _ => rfl
    simp only [extendRightO, ih, this]

theorem find_opcodes (o : Ops α) (s : SMO α) (x : Option (List Op)) (a1 a2 b1 b2 : Nat) :
    findLongestO o { s with opcodes := x } a1 a2 b1 b2 = findLongestO o s a1 a2 b1 b2 := by
  simp only [findLongestO, outer_opcodes, extL_opcodes, extR_opcodes]

theorem blockLoop_opcodes (o : Ops α) (s : SMO α) (x : Option (List Op)) : ∀ (f : Nat) (q : List Box) (found : List T),
    blockLoopO o { s with opcodes := x } f q found = blockLoopO o s f q found := by
  intro f
  induction f with
  | zero => intro q found; rfl
  | succ f ih =>
    intro q found
    cases q with
    | nil => rfl
    | cons b q =>
      obtain ⟨a1, a2, b1, b2⟩ := b
      simp only [blockLoopO, find_opcodes, ih]

theorem blocks_val2 (o : Ops α) (s : SMO α) (l : List T) (h : (blocksM o s).2 = .ok l) :
    getBlocksO o s = .ok ({ s with blocks := some l }, l) := by
  simp only [blocksM] at h
  cases hb : getBlocksO o s with
  | error e => rw [hb] at h; cases h
  | ok p =>
    obtain ⟨s1, l1⟩ := p
    rw [hb] at h
    simp only [Except.ok.injEq] at h
    subst h
    obtain ⟨sa, sb, x1, x2, x3, x4, x5, blocks, x7, x8⟩ := s
    simp only [getBlocksO] at hb
    split at hb
    · simp only [Except.ok.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      simp_all
    · split at hb
      · cases hb
      · simp only [Except.ok.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        rfl

theorem getBlocks_opcodes (o : Ops α) (s : SMO α) (x : Option (List Op)) :
    getBlocksO o { s with opcodes := x } = match getBlocksO o s with
      | .error e => .error e
      | .ok (s', l) => .ok ({ s' with opcodes := x }, l) := by
  obtain ⟨sa, sb, x1, x2, x3, x4, x5, blocks, x7, x8, x9, x10⟩ := s
  cases blocks with
  | some l => rfl
  | none =>
    have h := blockLoop_opcodes o ⟨sa, sb, x1, x2, x3, x4, x5, none, x7, x8, x9, x10⟩ x
    simp only at h
    simp only [getBlocksO, h]
    split <;> rfl

def OpcodesBody : Prop := OpcodesIs getOpcodesO
theorem opcodesBody_proven : OpcodesBody := by
  intro α o s
  refine ⟨fun l hl => by simp only [getOpcodesO, hl], fun hn => ⟨fun e he => ?_, fun l hl => ?_⟩⟩
  · have : getBlocksO o s = .error e := by
      simp only [blocksM] at he
      cases hb : getBlocksO o s with
      | error e' => rw [hb] at he; simpa using he
      | ok p => rw [hb] at he; cases he
    simp only [getOpcodesO, hn, getBlocks_opcodes, this]
  · simp only [getOpcodesO, hn, getBlocks_opcodes, blocks_val2 o s l hl, opLoop_ops]

theorem opcodes_unique {f : ∀ {α : Type}, Ops α → SMO α → SMO α × Py (List Op)} (h : OpcodesIs f) (o : Ops α) (s : SMO α) :
    f o s = getOpcodesO o s := by
  have H := h α o s
  have B := opcodesBody_proven α o s
  cases hc : s.opcodes with
  | some l => exact (H.1 l hc).trans (B.1 l hc).symm
  | none =>
    cases hb : (blocksM o s).2 with
    | error e => exact ((H.2 hc).1 e hb).trans ((B.2 hc).1 e hb).symm
    | ok l => exact ((H.2 hc).2 l hb).trans ((B.2 hc).2 l hb).symm

/-! ### `get_grouped_opcodes` -/

/-- Where the generator stands: not started; in the loop, with the codes to come and the open group, newest first; finished. -/
inductive GenG where
  | fresh
  | run (codes group : List Op)
  | done

/-- The loop from one `yield` to the next, `Lib/difflib.py:586-596`. -/
def scanG (n : Nat) : List Op → List Op → Option (List Op) × GenG
  | [], [] => (none, .done)
  | [], [(.equal, _, _, _, _)] => (none, .done)
  | [], g => (some g.reverse, .done)
  | (t, i1, i2, j1, j2) :: r, group =>
    if t == .equal && decide (i2 - i1 > n + n) then
      (some ((t, i1, min i2 (i1 + n), j1, min j2 (j1 + n)) :: group).reverse, .run r [(t, max i1 (i2 - n), i2, max j1 (j2 - n), j2)])
    else scanG n r ((t, i1, i2, j1, j2) :: group)

/-- One `next()` on the generator of `get_grouped_opcodes(n=3)`: `none` is `StopIteration`. `codes` is the cached list itself, so
the two assignments at `:579` and `:582` write into the cache. -/
def groupedNext (o : Ops α) (n : Option Nat) (s : SMO α) : GenG → SMO α × Py (Option (List Op)) × GenG
  | .done => (s, .ok none, .done)
  | .run codes group => let r := scanG (n.getD 3) codes group; (s, .ok r.1, r.2)
  | .fresh =>
    match getOpcodesO o s with
    | (s, .error e) => (s, .error e, .done)
    | (s, .ok ops) =>
      let codes : List Op := if ops.isEmpty then [(.equal, 0, 1, 0, 1)] else ops
      let codes := fixLast (n.getD 3) (fixFirst (n.getD 3) codes)
      let s := if ops.isEmpty then s else { s with opcodes := some codes }
      let r := scanG (n.getD 3) codes []
      (s, .ok r.1, r.2)

/-- The first `n` and the last `n` lines of an opcode, when it is an equal one. -/
def front (n : Nat) : Op → Op
  | (.equal, i1, i2, j1, j2) => (.equal, i1, min i2 (i1 + n), j1, min j2 (j1 + n))
  | x => x
def back (n : Nat) : Op → Op
  | (.equal, i1, i2, j1, j2) => (.equal, max i1 (i2 - n), i2, max j1 (j2 - n), j2)
  | x => x

/-- The last `n` lines of a first equal opcode, the first `n` of a last one. -/
def trim (n : Nat) (l : List Op) : List Op := ((l.modifyHead (back n)).reverse.modifyHead (front n)).reverse

/-- An equal opcode of more than `2 * n` lines. -/
def long (n : Nat) (x : Op) : Bool := x.1 == .equal && decide (x.2.2.1 - x.2.1 > n + n)

/-- The groups: the list is cut in the middle of each long equal opcode, which leaves its first `n` lines to the group before
the cut and its last `n` to the one after. -/
def cutG (n : Nat) : List Op → List (List Op)
  | [] => [[]]
  | x :: r =>
    if long n x then [front n x] :: match cutG n r with
      | [] => []
      | g :: gs => (back n x :: g) :: gs
    else match cutG n r with
      | [] => []
      | g :: gs => (x :: g) :: gs

/-- Is it nothing, or one equal opcode? -/
def idle (g : List Op) : Bool := g.isEmpty || (g.length == 1 && g.all (·.1 == .equal))

/-- What the generator yields: all groups, but not a last one with no change. -/
def groups (n : Nat) (codes : List Op) : List (List Op) :=
  (cutG n codes).dropLast ++ ((cutG n codes).getLast?.toList.filter fun g => !idle g)

/-- What the `k + 1`-th `next()` does, on the matcher `s`. -/
def nth {G : Type} (next : SMO α → G → SMO α × Py (Option (List Op)) × G) : Nat → SMO α → G → SMO α × Py (Option (List Op))
  | 0, s, g => ((next s g).1, (next s g).2.1)
  | k + 1, s, g => nth next k (next s g).1 (next s g).2.2

/-- `new` and `next` are the generator of `get_grouped_opcodes`. The call itself has no matcher to change. The first `next()`
runs `get_opcodes`: its exception comes out there, and the generator is finished. Else the opcodes, or
`[('equal', 0, 1, 0, 1)]` for none, are trimmed at both ends, which the cached list shows from then on, and the groups come one
by one, and then `StopIteration`. `n` is 3 when left out. -/
def GroupedIs {G : Type} (new : G) (next : ∀ {α : Type}, Ops α → Option Nat → SMO α → G → SMO α × Py (Option (List Op)) × G) : Prop :=
  ∀ (α : Type) (o : Ops α) (s : SMO α) (n : Nat) (n? : Option Nat) (k : Nat), (n? = some n ∨ n? = none ∧ n = 3) →
    (∀ s1 e, getOpcodesO o s = (s1, .error e) → nth (next o n?) k s new = (s1, if k = 0 then .error e else .ok none)) ∧
    (∀ s1, getOpcodesO o s = (s1, .ok []) → nth (next o n?) k s new = (s1, .ok (groups n (trim n [(.equal, 0, 1, 0, 1)]))[k]?)) ∧
    ∀ s1 l, getOpcodesO o s = (s1, .ok l) → l ≠ [] →
      nth (next o n?) k s new = ({ s1 with opcodes := some (trim n l) }, .ok (groups n (trim n l))[k]?)

theorem fixFirst_eq (n : Nat) (l : List Op) : fixFirst n l = l.modifyHead (back n) := by
  cases l with
  | nil => rfl
  | cons x r => obtain ⟨t, i1, i2, j1, j2⟩ := x; cases t <;> rfl

theorem fixLast_eq (n : Nat) : ∀ l : List Op, fixLast n l = (l.reverse.modifyHead (front n)).reverse := by
  intro l
  induction l with
  | nil => rfl
  | cons x r ih =>
    cases r with
    | nil => obtain ⟨t, i1, i2, j1, j2⟩ := x; cases t <;> rfl
    | cons y r =>
      have h1 : ∀ m : List Op, m ≠ [] → (m ++ [x]).modifyHead (front n) = m.modifyHead (front n) ++ [x] := by
        intro m hm
        cases m with
        | nil => exact absurd rfl hm
        | cons z m => rfl
      rw [List.reverse_cons, h1 _ (by simp), List.reverse_append, ← ih]
      obtain ⟨t, i1, i2, j1, j2⟩ := x
      cases t <;> rfl

theorem cutG_ne (n : Nat) : ∀ l : List Op, cutG n l ≠ [] := by
  intro l
  induction l with
  | nil => simp [cutG]
  | cons x r ih =>
    simp only [cutG]
    cases h : cutG n r with
    | nil => exact absurd h ih
    | cons g gs => split <;> simp

/-- The groups still to come from a state of the loop: the open group goes in front of the first of them. -/
def rest (n : Nat) (codes group : List Op) : List (List Op) :=
  let l := match cutG n codes with
    | [] => []
    | g :: gs => (group.reverse ++ g) :: gs
  l.dropLast ++ (l.getLast?.toList.filter fun g => !idle g)

theorem rest_nil (n : Nat) (codes : List Op) : rest n codes [] = groups n codes := by
  simp only [rest, groups]
  cases h : cutG n codes <;> simp

def left (n : Nat) : GenG → List (List Op)
  | .fresh => []
  | .run codes group => rest n codes group
  | .done => []

theorem scanG_eq (n : Nat) : ∀ codes group : List Op, (scanG n codes group).1 = (rest n codes group)[0]? ∧
    left n (scanG n codes group).2 = (rest n codes group).tail ∧ (scanG n codes group).2 ≠ .fresh := by
  intro codes
  induction codes with
  | nil =>
    intro group
    match group with
    | [] => simp [scanG, rest, cutG, idle, left]
    | [(t, i1, i2, j1, j2)] => cases t <;> simp [scanG, rest, cutG, idle, left]
    | x :: y :: g => simp [scanG, rest, cutG, idle, left]
  | cons x r ih =>
    intro group
    obtain ⟨t, i1, i2, j1, j2⟩ := x
    by_cases hl : (t == Tag.equal && decide (i2 - i1 > n + n)) = true
    · have ht : t = .equal := by simp at hl; exact hl.1
      subst ht
      have h2 : long n (.equal, i1, i2, j1, j2) = true := hl
      simp only [scanG, hl, ite_true, rest, cutG, h2]
      cases h : cutG n r with
      | nil => exact absurd h (cutG_ne n r)
      | cons g gs => simp [left, rest, h, front, back]
    · have h2 : long n (t, i1, i2, j1, j2) = false := by simpa [long] using hl
      have e : rest n ((t, i1, i2, j1, j2) :: r) group = rest n r ((t, i1, i2, j1, j2) :: group) := by
        simp only [rest, cutG, h2]
        cases h : cutG n r with
        | nil => exact absurd h (cutG_ne n r)
        | cons g gs => simp
      rw [scanG, ite_eq_right hl, e]
      exact ih _

theorem nth_run (o : Ops α) (n? : Option Nat) (s : SMO α) : ∀ (k : Nat) (g : GenG), g ≠ .fresh →
    nth (groupedNext o n?) k s g = (s, .ok (left (n?.getD 3) g)[k]?) := by
  intro k
  induction k with
  | zero =>
    intro g hg
    cases g with
    | fresh => exact absurd rfl hg
    | done => rfl
    | run codes group => simp only [nth, groupedNext, left, (scanG_eq _ codes group).1]
  | succ k ih =>
    intro g hg
    cases g with
    | fresh => exact absurd rfl hg
    | done => simp only [nth, groupedNext]; rw [ih _ (by simp)]; simp [left]
    | run codes group =>
      obtain ⟨_, h2, h3⟩ := scanG_eq (n?.getD 3) codes group
      simp only [nth, groupedNext]
      rw [ih _ h3, h2]
      simp [left]

theorem nth_fresh (o : Ops α) (n? : Option Nat) (s s1 : SMO α) (codes : List Op) (k : Nat)
    (h : groupedNext o n? s .fresh = (s1, .ok (scanG (n?.getD 3) codes []).1, (scanG (n?.getD 3) codes []).2)) :
    nth (groupedNext o n?) k s .fresh = (s1, .ok (groups (n?.getD 3) codes)[k]?) := by
  obtain ⟨h1, h2, h3⟩ := scanG_eq (n?.getD 3) codes []
  rw [rest_nil] at h1 h2
  cases k with
  | zero => simp only [nth, h, h1]
  | succ k =>
    simp only [nth, h]
    rw [nth_run o n? s1 k _ h3, h2]
    simp

def GroupedBody : Prop := GroupedIs GenG.fresh groupedNext
theorem groupedBody_proven : GroupedBody := by
  intro α o s n n? k hn
  have hn : n?.getD 3 = n := by rcases hn with h | ⟨h, h'⟩ <;> subst h <;> simp [*]
  subst hn
  refine ⟨fun s1 e h => ?_, fun s1 h => ?_, fun s1 l h hl => ?_⟩
  · cases k with
    | zero => simp [nth, groupedNext, h]
    | succ k =>
      simp only [nth, groupedNext, h]
      rw [nth_run o n? s1 k _ (by simp)]
      simp [left]
  · refine nth_fresh o n? s s1 _ k ?_
    simp only [groupedNext, h, List.isEmpty_nil, ite_true, fixLast_eq, fixFirst_eq, trim]
  · have : l.isEmpty = false := by cases l <;> simp_all
    refine nth_fresh o n? s _ _ k ?_
    simp only [groupedNext, h, this, Bool.false_eq_true, ite_false, fixLast_eq, fixFirst_eq, trim]

/-- Every `next()` of a generator with the statement does what the mirror's does. -/
theorem grouped_unique {G : Type} {new : G} {next : ∀ {α : Type}, Ops α → Option Nat → SMO α → G → SMO α × Py (Option (List Op)) × G}
    (h : GroupedIs new next) (o : Ops α) (s : SMO α) (n? : Option Nat) (k : Nat) :
    nth (next o n?) k s new = nth (groupedNext o n?) k s .fresh := by
  have hn : n? = some (n?.getD 3) ∨ n? = none ∧ n?.getD 3 = 3 := by cases n? <;> simp
  have H := h α o s _ n? k hn
  have B := groupedBody_proven α o s _ n? k hn
  cases hg : getOpcodesO o s with
  | mk s1 r =>
    cases r with
    | error e => exact (H.1 s1 e hg).trans (B.1 s1 e hg).symm
    | ok l =>
      by_cases hl : l = []
      · subst hl; exact (H.2.1 s1 hg).trans (B.2.1 s1 hg).symm
      · exact (H.2.2 s1 l hg hl).trans (B.2.2 s1 l hg hl).symm

/-! ### `ratio` and `real_quick_ratio` -/

/-- `ratio`, `Lib/difflib.py:598-621`. -/
def ratioM (o : Ops α) (s : SMO α) : SMO α × Py F64 :=
  match getBlocksO o s with
  | .error e => (s, .error e)
  | .ok (s, l) => (s, calcRatioPy (sumBlocks l : Nat) (s.a.length + s.b.length : Nat))

/-- `real_quick_ratio`, `Lib/difflib.py:652-662`. -/
def realQuickM (s : SMO α) : SMO α × Py F64 :=
  let la := s.a.length
  let lb := s.b.length
  (s, calcRatioPy (min la lb : Nat) (la + lb : Nat))

/-- `f` is `ratio`: `_calculate_ratio` of the sum of the sizes of `get_matching_blocks` and of both lengths; the blocks are
cached; the exception of `get_matching_blocks` comes out. -/
def RatioIs (f : ∀ {α : Type}, Ops α → SMO α → SMO α × Py F64) : Prop :=
  ∀ (α : Type) (o : Ops α) (s : SMO α),
    (∀ e, (blocksM o s).2 = .error e → f o s = (s, .error e)) ∧
    ∀ l, (blocksM o s).2 = .ok l →
      f o s = ({ s with blocks := some l }, calcRatioPy ((l.map (·.2.2)).sum : Nat) (s.a.length + s.b.length : Nat))

theorem sumBlocks_eq : ∀ l : List T, sumBlocks l = (l.map (·.2.2)).sum := by
  intro l
  induction l with
  | nil => rfl
  | cons x r ih => obtain ⟨i, j, k⟩ := x; simp [sumBlocks, ih]

def RatioBody : Prop := RatioIs ratioM
theorem ratioBody_proven : RatioBody := by
  intro α o s
  refine ⟨fun e he => ?_, fun l hl => ?_⟩
  · simp only [blocksM] at he
    cases hb : getBlocksO o s with
    | error e' => rw [hb] at he; simp only [Except.error.injEq] at he; simp only [ratioM, hb, he]
    | ok p => rw [hb] at he; cases he
  · simp only [ratioM, blocks_val2 o s l hl, sumBlocks_eq]

theorem ratio_unique {f : ∀ {α : Type}, Ops α → SMO α → SMO α × Py F64} (h : RatioIs f) (o : Ops α) (s : SMO α) :
    f o s = ratioM o s := by
  cases hb : (blocksM o s).2 with
  | error e => exact ((h α o s).1 e hb).trans ((ratioBody_proven α o s).1 e hb).symm
  | ok l => exact ((h α o s).2 l hb).trans ((ratioBody_proven α o s).2 l hb).symm

end PyLean.TextLibs.Difflib
