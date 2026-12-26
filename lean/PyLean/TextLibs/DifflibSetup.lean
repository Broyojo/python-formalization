import PyLean.TextLibs.DifflibObjLaws
import PyLean.CoreLibs.Functools.Eff

/-!
`SequenceMatcher.__init__`, `set_seqs`, `set_seq1`, `set_seq2` and `__chain_b` (`Lib/difflib.py:121-304`) as programs over
the attributes of the matcher and the state `σ` that `isjunk` can see.

* An attribute that no statement has assigned yet is `none`, so a read of it would be an `AttributeError`.
* `a` and `b` are `None` or an object with an identity, so `is` is a comparison of identities.
* `isjunk` is any function of the state: it can raise, log its calls, and answer differently each time.
* `__hash__` and `__eq__` are those of `Ops` (DifflibObj.lean): any functions of their arguments that may raise.

Limits: a sequence is any object whose iteration and `len()` agree and do not raise, and that does not change while it is held; `isjunk`, `__hash__` and `__eq__` do not
touch the matcher; `isjunk` and `autojunk` enter `if` by their truth, which does not raise, so that `isjunk = none` is every
false `isjunk`.
-/

namespace PyLean.TextLibs.Difflib

open PyLean
open PyLean.CoreLibs.Functools.Eff (EM raise lift bind_run pure_run raise_run ite_run)

variable {σ α β : Type}

/-- An argument `a` or `b`: `None`, or the object `id` with these elements. -/
inductive SeqV (α : Type) where
  | none
  | seq (id : Nat) (l : List α)

/-- `x is y`. -/
def SeqV.is : SeqV α → SeqV α → Bool
  | .none, .none => true
  | .seq i _, .seq j _ => i == j
  | _, _ => false

/-- The attributes of a matcher. -/
structure MObj (σ α : Type) where
  isjunk : Option (α → EM σ Bool) := none
  autojunk : Bool := true
  a : SeqV α := .none
  b : SeqV α := .none
  b2j : Option (DictO α (List Nat)) := none
  bjunk : Option (SetO α) := none
  bpopular : Option (SetO α) := none
  matchingBlocks : Option (Option (List T)) := none
  opcodes : Option (Option (List Op)) := none
  fullbcount : Option (Option (DictO α Nat)) := none

/-- What a method runs on: the matcher, and the state of the callbacks. -/
abbrev MSt (σ α : Type) := MObj σ α × σ

/-- `self`, an assignment to attributes, and a call of user code. -/
def self : EM (MSt σ α) (MObj σ α) := fun s => (.ok s.1, s)
def assign (f : MObj σ α → MObj σ α) : EM (MSt σ α) Unit := fun s => (.ok (), (f s.1, s.2))
def user (m : EM σ β) : EM (MSt σ α) β := fun s => ((m s.2).1, (s.1, (m s.2).2))

/-- `for i, elt in enumerate(b): indices = b2j.setdefault(elt, []); indices.append(i)`, `Lib/difflib.py:281-283`. `b2j` is
`self.b2j` itself, so every step shows there. -/
def buildM (o : Ops α) : List α → Nat → DictO α (List Nat) → EM (MSt σ α) (DictO α (List Nat))
  | [], _, m => pure m
  | x :: r, i, m => do
    let h ← lift (o.dictHash x)
    let m ← lift (dput o x h (fun v => v.getD [] ++ [i]) m)
    assign fun s => { s with b2j := some m }
    buildM o r (i + 1) m

/-- `for elt in b2j.keys(): if isjunk(elt): junk.add(elt)`, `Lib/difflib.py:289-291`: the entries that stay, for the loop of
`:292-293`. `junk` is `self.bjunk` itself. `junk.add` and `del` only repeat comparisons that the `dict` has made. -/
def junkM (f : α → EM σ Bool) : DictO α (List Nat) → SetO α → EM (MSt σ α) (DictO α (List Nat))
  | [], _ => pure []
  | (k, h, v) :: r, junk => do
    if ← user (f k) then
      assign fun s => { s with bjunk := some (junk ++ [(k, h)]) }
      junkM f r (junk ++ [(k, h)])
    else
      let kept ← junkM f r junk
      pure ((k, h, v) :: kept)

/-- `if isjunk:`, `Lib/difflib.py:288-293`. -/
def purgeJunkM (isjunk : Option (α → EM σ Bool)) (m : DictO α (List Nat)) : EM (MSt σ α) (DictO α (List Nat)) :=
  match isjunk with
  | none => pure m
  | some f => do
    let kept ← junkM f m []
    assign fun s => { s with b2j := some kept }
    pure kept

/-- `__chain_b`, `Lib/difflib.py:267-304`. -/
def chainM (o : Ops α) : EM (MSt σ α) Unit := do
  let me ← self
  assign fun s => { s with b2j := some [] }
  match me.b with
  | .none => raise (.typeError "'NoneType' object is not iterable")
  | .seq _ b => do
    let b2j ← buildM o b 0 []
    assign fun s => { s with bjunk := some [] }
    let b2j ← purgeJunkM me.isjunk b2j
    assign fun s => { s with bpopular := some [] }
    let n := b.length
    if (me.autojunk && decide (n ≥ 200)) = true then
      let ntest := n / 100 + 1
      assign fun s => { s with
        bpopular := some ((b2j.filter fun e => decide (e.2.2.length > ntest)).map fun e => (e.1, e.2.1))
        b2j := some (b2j.filter fun e => !decide (e.2.2.length > ntest)) }
    else pure ()

/-- `set_seq1`, `Lib/difflib.py:197-221`. -/
def setSeq1M (a : SeqV α) : EM (MSt σ α) Unit := do
  let me ← self
  if a.is me.a = true then pure ()
  else assign fun s => { s with a, matchingBlocks := some none, opcodes := some none }

/-- `set_seq2`, `Lib/difflib.py:223-249`. -/
def setSeq2M (o : Ops α) (b : SeqV α) : EM (MSt σ α) Unit := do
  let me ← self
  if b.is me.b = true then pure ()
  else do
    assign fun s => { s with b, matchingBlocks := some none, opcodes := some none, fullbcount := some none }
    chainM o

/-- `set_seqs`, `Lib/difflib.py:185-195`. -/
def setSeqsM (o : Ops α) (a b : SeqV α) : EM (MSt σ α) Unit := do
  setSeq1M a
  setSeq2M o b

/-- The `''` that is the default of `a` and of `b`: one object, which no other sequence is. -/
def emptyStr : SeqV α := .seq 0 []

/-- `__init__`, `Lib/difflib.py:121-183`, on a new object, which has no attributes. An argument left out is `none`. -/
def initM (o : Ops α) (isjunk : Option (Option (α → EM σ Bool))) (a b : Option (SeqV α)) (autojunk : Option Bool) :
    EM (MSt σ α) Unit := do
  assign fun s => { s with isjunk := isjunk.getD none }
  assign fun s => { s with a := .none, b := .none }
  assign fun s => { s with autojunk := autojunk.getD true }
  setSeqsM o (a.getD emptyStr) (b.getD emptyStr)

/-- The matcher that the other methods get, when `a` and `b` are sequences and every attribute is there. They read neither
`isjunk` nor `autojunk`. -/
def MObj.smo (s : MObj σ α) : Option (SMO α) :=
  match s.a, s.b, s.b2j, s.bjunk, s.bpopular, s.matchingBlocks, s.opcodes, s.fullbcount with
  | .seq _ a, .seq _ b, some b2j, some bjunk, some bpopular, some blocks, some opcodes, some fullb =>
    some { a, b, autojunk := s.autojunk, b2j, bjunk, bpopular, blocks, opcodes, fullb }
  | _, _, _, _, _, _, _, _ => none

/-! ### What they do -/

/-- `isjunk` asked about each key, in this order, until it raises: the keys with a true answer, those with a false one, how
it ended, and the state. -/
def asked (f : α → EM σ Bool) : DictO α (List Nat) → σ → DictO α (List Nat) × DictO α (List Nat) × Py Unit × σ
  | [], w => ([], [], .ok (), w)
  | e :: r, w =>
    match f e.1 w with
    | (.error x, w) => ([], [], .error x, w)
    | (.ok true, w) => let q := asked f r w; (e :: q.1, q.2)
    | (.ok false, w) => let q := asked f r w; (q.1, e :: q.2.1, q.2.2)

/-- The keys of a `dict` as a `set`. -/
def keySet (m : DictO α (List Nat)) : SetO α := m.map fun e => (e.1, e.2.1)

/-- An element is popular when it is on more than `n // 100 + 1` of the `n >= 200` places of `b`. -/
def popular (auto : Bool) (n : Nat) (e : α × Nat × List Nat) : Bool :=
  auto && decide (200 ≤ n) && decide (n / 100 + 1 < e.2.2.length)

/-- What `__chain_b` leaves of the matcher `s`, whose `b` is the sequence `b`, and how it ends. `buildO` is the table of the
places of each element (`TableLaw` gives it in closed form), as far as `__hash__` and `__eq__` let it get. If they raise, `bjunk`
and `bpopular` are the old ones; if `isjunk` raises, `bjunk` has the junk found so far, `b2j` still has everything and
`bpopular` is the old one. -/
def chained (o : Ops α) (b : List α) (s : MObj σ α) (w : σ) : Py Unit × MSt σ α :=
  match buildO o b 0 [] with
  | (m, .error e) => (.error e, ({ s with b2j := some m }, w))
  | (m, .ok ()) =>
    let q : DictO α (List Nat) × DictO α (List Nat) × Py Unit × σ := match s.isjunk with
      | none => ([], m, .ok (), w)
      | some f => asked f m w
    match q with
    | (junk, _, .error e, w) => (.error e, ({ s with b2j := some m, bjunk := some (keySet junk) }, w))
    | (junk, rest, .ok (), w) =>
      (.ok (), ({ s with
        b2j := some (rest.filter fun e => !popular s.autojunk b.length e)
        bjunk := some (keySet junk)
        bpopular := some (keySet (rest.filter (popular s.autojunk b.length))) }, w))

/-- A method of a matcher with one argument, for all elements and states. -/
abbrev Method (A : Type → Type) : Type 1 := ∀ {σ α : Type}, Ops α → A α → EM (MSt σ α) Unit

/-- `f` is `__chain_b`. `b = None` leaves an empty `b2j` and is a `TypeError`. -/
def ChainIs (f : ∀ {σ α : Type}, Ops α → EM (MSt σ α) Unit) : Prop :=
  ∀ (σ α : Type) (o : Ops α) (s : MObj σ α) (w : σ), f o (s, w) =
    match s.b with
    | .none => (.error (.typeError "'NoneType' object is not iterable"), ({ s with b2j := some [] }, w))
    | .seq _ b => chained o b s w

/-- `f` is `set_seq1`: the object already held changes nothing; any other becomes `a` and clears the two caches that depend
on it, and nothing else. -/
def SetSeq1Is (f : ∀ {σ α : Type}, SeqV α → EM (MSt σ α) Unit) : Prop :=
  ∀ (σ α : Type) (a : SeqV α) (s : MObj σ α) (w : σ),
    (a.is s.a = true → f a (s, w) = (.ok (), (s, w))) ∧
    (a.is s.a = false → f a (s, w) = (.ok (), ({ s with a, matchingBlocks := some none, opcodes := some none }, w)))

/-- `f` is `set_seq2`: the object already held changes nothing; any other becomes `b`, clears the three caches, and goes
through `__chain_b`, whose failure comes out and leaves all this done. -/
def SetSeq2Is (f : Method SeqV) : Prop :=
  ∀ (σ α : Type) (o : Ops α) (b : SeqV α) (s : MObj σ α) (w : σ),
    (b.is s.b = true → f o b (s, w) = (.ok (), (s, w))) ∧
    (b.is s.b = false →
      let s1 := { s with b, matchingBlocks := some none, opcodes := some none, fullbcount := some none }
      f o b (s, w) = match b with
        | .none => (.error (.typeError "'NoneType' object is not iterable"), ({ s1 with b2j := some [] }, w))
        | .seq _ l => chained o l s1 w)

/-- `f` is `set_seqs`: `a` first, which cannot fail, then `b`, in each of the four cases of `is`. -/
def SetSeqsIs (f : ∀ {σ α : Type}, Ops α → SeqV α → SeqV α → EM (MSt σ α) Unit) : Prop :=
  ∀ (σ α : Type) (o : Ops α) (a b : SeqV α) (s : MObj σ α) (w : σ),
    (a.is s.a = true → b.is s.b = true → f o a b (s, w) = (.ok (), (s, w))) ∧
    (a.is s.a = false → b.is s.b = true →
      f o a b (s, w) = (.ok (), ({ s with a, matchingBlocks := some none, opcodes := some none }, w))) ∧
    (b.is s.b = false →
      let s1 := { s with a := if a.is s.a then s.a else a, b := b, matchingBlocks := some none, opcodes := some none,
                         fullbcount := some none }
      f o a b (s, w) = match b with
        | .none => (.error (.typeError "'NoneType' object is not iterable"), ({ s1 with b2j := some [] }, w))
        | .seq _ l => chained o l s1 w)

/-- `f` is `__init__`. The defaults are `isjunk=None`, `a=''`, `b=''`, `autojunk=True`. Two sequences are stored with empty
caches and go through `__chain_b`, whose exception comes out. `None` is what `self.a` and `self.b` hold at that time, so it
is taken for the sequence already there, with no exception: for `a` nothing else is missing, for `b` there is no `b2j`,
`bjunk`, `bpopular` or `fullbcount`, and for both no attribute but the first four. -/
def InitIs (f : ∀ {σ α : Type}, Ops α → Option (Option (α → EM σ Bool)) → Option (SeqV α) → Option (SeqV α) →
    Option Bool → EM (MSt σ α) Unit) : Prop :=
  ∀ (σ α : Type) (o : Ops α) (isjunk : Option (Option (α → EM σ Bool))) (a b : Option (SeqV α)) (auto : Option Bool) (w : σ),
    let ju := match isjunk with | none => none | some j => j
    let au := match auto with | none => true | some x => x
    let a' := match a with | none => SeqV.seq 0 [] | some x => x
    let b' := match b with | none => SeqV.seq 0 [] | some x => x
    let bare : MObj σ α :=
      { isjunk := ju, autojunk := au, a := a', b := b', b2j := none, bjunk := none, bpopular := none,
        matchingBlocks := none, opcodes := none, fullbcount := none }
    f o isjunk a b auto ({}, w) = match a', b' with
      | .none, .none => (.ok (), (bare, w))
      | .seq _ _, .none => (.ok (), ({ bare with matchingBlocks := some none, opcodes := some none }, w))
      | _, .seq _ l =>
        chained o l { bare with matchingBlocks := some none, opcodes := some none, fullbcount := some none } w

/-! ### The proofs -/

theorem self_run (s : MSt σ α) : self s = (.ok s.1, s) := rfl
theorem assign_run (f : MObj σ α → MObj σ α) (s : MSt σ α) : assign f s = (.ok (), (f s.1, s.2)) := rfl
theorem user_run (m : EM σ β) (s : MSt σ α) : user m s = ((m s.2).1, (s.1, (m s.2).2)) := rfl

theorem buildM_run (o : Ops α) : ∀ (l : List α) (i : Nat) (m : DictO α (List Nat)) (s : MObj σ α) (w : σ), s.b2j = some m →
    buildM o l i m (s, w) = match buildO o l i m with
      | (m, .error e) => (.error e, ({ s with b2j := some m }, w))
      | (m, .ok ()) => (.ok m, ({ s with b2j := some m }, w)) := by
  intro l
  induction l with
  | nil =>
    intro i m s w h
    simp only [buildM, buildO, pure_run, ← h]
  | cons x r ih =>
    intro i m s w h
    simp only [buildM, buildO, bind_run, lift]
    cases o.dictHash x with
    | error e => simp only [← h]
    | ok hx =>
      simp only
      cases dput o x hx (fun v => v.getD [] ++ [i]) m with
      | error e => simp only [← h]
      | ok m' =>
        simp only [assign_run]
        rw [ih (i + 1) m' _ w rfl]

theorem junkM_run (f : α → EM σ Bool) : ∀ (m : DictO α (List Nat)) (j : SetO α) (s : MObj σ α) (w : σ), s.bjunk = some j →
    junkM f m j (s, w) = match asked f m w with
      | (junk, _, .error e, w) => (.error e, ({ s with bjunk := some (j ++ keySet junk) }, w))
      | (junk, rest, .ok (), w) => (.ok rest, ({ s with bjunk := some (j ++ keySet junk) }, w)) := by
  intro m
  induction m with
  | nil =>
    intro j s w h
    simp only [junkM, asked, pure_run, keySet, List.map_nil, List.append_nil, ← h]
  | cons e r ih =>
    intro j s w h
    obtain ⟨k, h', v⟩ := e
    simp only [junkM, asked, bind_run, user_run]
    rcases f k w with ⟨_ | b, w'⟩
    · simp only [keySet, List.map_nil, List.append_nil, ← h]
    · cases b with
      | true =>
        simp only [ite_true, bind_run, assign_run]
        rw [ih _ _ w' rfl]
        rcases asked f r w' with ⟨q1, q2, _ | _, q4⟩ <;> simp [keySet]
      | false =>
        simp only [Bool.false_eq_true, ite_false, bind_run]
        rw [ih _ _ w' h]
        rcases asked f r w' with ⟨q1, q2, _ | _, q4⟩ <;> rfl

theorem chainM_run (o : Ops α) (s : MObj σ α) (w : σ) : chainM o (s, w) =
    match s.b with
    | .none => (.error (.typeError "'NoneType' object is not iterable"), ({ s with b2j := some [] }, w))
    | .seq _ b => chained o b s w := by
  obtain ⟨ju, au, sa, sb, x1, x2, x3, x4, x5, x6⟩ := s
  simp only [chainM, bind_run, self_run, assign_run]
  cases sb with
  | none => rfl
  | seq i b =>
    simp only [bind_run]
    rw [buildM_run o b 0 [] _ w rfl]
    simp only [chained]
    rcases buildO o b 0 [] with ⟨m, _ | _⟩
    · rfl
    · simp only [assign_run]
      have hp : ∀ (rest : DictO α (List Nat)),
          (rest.filter fun e => !popular false b.length e) = rest ∧ rest.filter (popular false b.length) = [] := by
        intro rest; simp [popular]
      have fin : ∀ (rest : DictO α (List Nat)) (w : σ) (t : MObj σ α), t.b2j = some rest →
          (if (au && decide (b.length ≥ 200)) = true then
            (assign fun s => { s with
              bpopular := some ((rest.filter fun e => decide (e.2.2.length > b.length / 100 + 1)).map fun e => (e.1, e.2.1))
              b2j := some (rest.filter fun e => !decide (e.2.2.length > b.length / 100 + 1)) } : EM (MSt σ α) Unit)
           else pure ()) (({ t with bpopular := some [] } : MObj σ α), w) =
          (.ok (), ({ t with
              b2j := some (rest.filter fun e => !popular au b.length e)
              bpopular := some (keySet (rest.filter (popular au b.length))) }, w)) := by
        intro rest w t h1
        by_cases hc : (au && decide (b.length ≥ 200)) = true
        · have hf : (popular au b.length : α × Nat × List Nat → Bool) =
              fun e => decide (e.2.2.length > b.length / 100 + 1) := by
            funext e
            simp only [popular, ge_iff_le] at hc ⊢
            rw [hc]
            rfl
          rw [ite_eq_left hc, hf]
          rfl
        · have hf : (popular au b.length : α × Nat × List Nat → Bool) = fun _ => false := by
            funext e
            simp only [popular, ge_iff_le, Bool.not_eq_true] at hc ⊢
            rw [hc]
            rfl
          rw [ite_eq_right hc, hf]
          have h2 : (rest.filter fun _ => !false) = rest := by simp
          have h3 : (rest.filter fun _ => false) = [] := by simp
          simp only [pure_run, h2, h3, keySet, List.map_nil, ← h1]
      cases ju with
      | none =>
        simp only [purgeJunkM, pure_run]
        exact fin m w (MObj.mk none au sa (.seq i b) (some m) (some []) x3 x4 x5 x6) rfl
      | some f =>
        simp only [purgeJunkM, bind_run]
        rw [junkM_run f m [] _ w rfl]
        rcases asked f m w with ⟨q1, q2, _ | _, q4⟩
        · rfl
        · simp only [assign_run, pure_run, List.nil_append]
          exact fin q2 q4 (MObj.mk (some f) au sa (.seq i b) (some q2) (some (keySet q1)) x3 x4 x5 x6) rfl

def ChainBody : Prop := ChainIs chainM
theorem chainBody_proven : ChainBody := fun _ _ o s w => chainM_run o s w

theorem setSeq1M_run (a : SeqV α) (s : MObj σ α) (w : σ) : setSeq1M a (s, w) =
    (.ok (), (if a.is s.a then s else { s with a, matchingBlocks := some none, opcodes := some none }, w)) := by
  simp only [setSeq1M, bind_run, self_run]
  cases a.is s.a <;> rfl

def SetSeq1Body : Prop := SetSeq1Is setSeq1M
theorem setSeq1Body_proven : SetSeq1Body := by
  intro σ α a s w
  constructor <;> intro h <;> dsimp only <;> rw [setSeq1M_run, h] <;> rfl

def SetSeq2Body : Prop := SetSeq2Is setSeq2M
theorem setSeq2Body_proven : SetSeq2Body := by
  intro σ α o b s w
  constructor
  · intro h; simp only [setSeq2M, bind_run, self_run, h, ite_true]; rfl
  · intro h
    simp only [setSeq2M, bind_run, self_run, h, Bool.false_eq_true, ite_false, assign_run]
    rw [chainM_run]

theorem setSeq2M_same {o : Ops α} {b : SeqV α} {s : MObj σ α} (w : σ) (h : b.is s.b = true) :
    setSeq2M o b (s, w) = (.ok (), (s, w)) := (setSeq2Body_proven σ α o b s w).1 h

def SetSeqsBody : Prop := SetSeqsIs setSeqsM
theorem setSeqsBody_proven : SetSeqsBody := by
  intro σ α o a b s w
  refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_, fun h => ?_⟩
  · simp only [setSeqsM, bind_run, setSeq1M_run, h1, ite_true]
    exact setSeq2M_same w h2
  · simp only [setSeqsM, bind_run, setSeq1M_run, h1, Bool.false_eq_true, ite_false]
    exact setSeq2M_same w h2
  · simp only [setSeqsM, bind_run, setSeq1M_run]
    cases h1 : a.is s.a
    · simp only [Bool.false_eq_true, ite_false]
      exact (setSeq2Body_proven σ α o b _ w).2 h
    · simp only [ite_true]
      exact (setSeq2Body_proven σ α o b _ w).2 h

def InitBody : Prop := InitIs initM
theorem initBody_proven : InitBody := by
  intro σ α o isjunk a b auto w
  simp only [initM, bind_run, assign_run]
  have hj : isjunk.getD none = (match isjunk with | none => none | some j => j) := by cases isjunk <;> rfl
  have hu : auto.getD true = (match auto with | none => true | some x => x) := by cases auto <;> rfl
  have ha : a.getD emptyStr = (match a with | none => SeqV.seq 0 [] | some x => x) := by cases a <;> rfl
  have hb : b.getD emptyStr = (match b with | none => SeqV.seq 0 [] | some x => x) := by cases b <;> rfl
  rw [hj, hu, ha, hb]
  generalize (match isjunk with | none => none | some j => j) = ju
  generalize (match auto with | none => true | some x => x) = au
  generalize (match a with | none => SeqV.seq 0 [] | some x => x) = a'
  generalize (match b with | none => SeqV.seq 0 [] | some x => x) = b'
  have H := setSeqsBody_proven σ α o a' b' { isjunk := ju, autojunk := au } w
  cases a' <;> cases b'
  · exact H.1 rfl rfl
  · exact H.2.2 rfl
  · exact H.2.1 rfl rfl
  · exact H.2.2 rfl

/-! Each statement holds for one function only. -/

theorem chain_unique {f : ∀ {σ α : Type}, Ops α → EM (MSt σ α) Unit} (h : ChainIs f) (o : Ops α) (s : MSt σ α) :
    f o s = chainM o s := by exact (h σ α o s.1 s.2).trans (chainBody_proven σ α o s.1 s.2).symm

theorem setSeq1_unique {f : ∀ {σ α : Type}, SeqV α → EM (MSt σ α) Unit} (h : SetSeq1Is f) (a : SeqV α) (s : MSt σ α) :
    f a s = setSeq1M a s := by
  cases hs : a.is s.1.a
  · exact ((h σ α a s.1 s.2).2 hs).trans ((setSeq1Body_proven σ α a s.1 s.2).2 hs).symm
  · exact ((h σ α a s.1 s.2).1 hs).trans ((setSeq1Body_proven σ α a s.1 s.2).1 hs).symm

theorem setSeq2_unique {f : Method SeqV} (h : SetSeq2Is f) (o : Ops α) (b : SeqV α) (s : MSt σ α) :
    f o b s = setSeq2M o b s := by
  cases hs : b.is s.1.b
  · exact ((h σ α o b s.1 s.2).2 hs).trans ((setSeq2Body_proven σ α o b s.1 s.2).2 hs).symm
  · exact ((h σ α o b s.1 s.2).1 hs).trans ((setSeq2Body_proven σ α o b s.1 s.2).1 hs).symm

theorem setSeqs_unique {f : ∀ {σ α : Type}, Ops α → SeqV α → SeqV α → EM (MSt σ α) Unit} (h : SetSeqsIs f) (o : Ops α)
    (a b : SeqV α) (s : MSt σ α) : f o a b s = setSeqsM o a b s := by
  have h1 := h σ α o a b s.1 s.2
  have h2 := setSeqsBody_proven σ α o a b s.1 s.2
  cases hb : b.is s.1.b
  · exact (h1.2.2 hb).trans (h2.2.2 hb).symm
  · cases ha : a.is s.1.a
    · exact (h1.2.1 ha hb).trans (h2.2.1 ha hb).symm
    · exact (h1.1 ha hb).trans (h2.1 ha hb).symm

theorem init_unique {f : ∀ {σ α : Type}, Ops α → Option (Option (α → EM σ Bool)) → Option (SeqV α) → Option (SeqV α) →
    Option Bool → EM (MSt σ α) Unit} (h : InitIs f) (o : Ops α) (ju : Option (Option (α → EM σ Bool)))
    (a b : Option (SeqV α)) (au : Option Bool) (w : σ) : f o ju a b au ({}, w) = initM o ju a b au ({}, w) := by
  exact (h σ α o ju a b au w).trans (initBody_proven σ α o ju a b au w).symm

end PyLean.TextLibs.Difflib
