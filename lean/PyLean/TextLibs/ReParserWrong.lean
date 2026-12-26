import PyLean.TextLibs.ReWidthProps
import PyLean.TextLibs.ReParserEscProps
import PyLean.TextLibs.ReTemplateProps
import PyLean.TextLibs.ReParseLaws

/-!
Wrong functions that the laws of `Lib/re/_parser.py` reject. `XBy f` is the law `X` with `f` in the place
of the model's function (`xBy_self`: at the model it is `X` itself); each `not_X_n` is a wrong `f`.
-/

namespace PyLean.TextLibs.Re.Psr.Wrong

open PyLean PyLean.TextLibs.Re PyLean.TextLibs.Re.Psr
open PyLean.UnicodeObj (unicodeRepr isXidStart isXidContinue)

set_option linter.unusedVariables false

instance (t : Tk) (i : Nat) : Decidable (At t i) := by unfold At; infer_instance

deriving instance DecidableEq for Except

/-- An escape's result as numbers: kind and value of the code, index after it, or the exception. -/
def tag : Except Exc (Node × Tk) → Option (Nat × Nat × Nat) × Option Exc
  | .ok (.literal c, t) => (some (0, c, t.index), none)
  | .ok (.groupref g, t) => (some (1, g, t.index), none)
  | .ok (.at_ _, t) => (some (2, 0, t.index), none)
  | .ok (_, t) => (some (3, 0, t.index), none)
  | .error e => (none, some e)

/-- What `_parse` gives, as text: the dump of the items, the index, the exception, the warnings. -/
def tagS : Seen (List Node) → Option (Str × Nat) × Option Exc × Log
  | .ok (p, s) => (some (dumpSpec 0 p, s.tk.index), none, s.log)
  | .error (e, l) => (none, some e, l)

/-- What `parse` gives: the dump of the tree, the number of groups, the flags and the printed text. -/
def tagP : Except Exc Result × Log → Option (Str × Nat × Nat × Str) × Option Exc × Log
  | (.ok r, l) => (some (dumpSpec 0 r.p, r.gs.groups, r.gs.flags, r.printed), none, l)
  | (.error e, l) => (none, some e, l)

/-- `StateInitLaw` with another function in the place of the model's. -/
def StateInitLawBy (s0 : GS) : Prop :=
  s0.flags = 0 ∧ s0.groups = 1 ∧ s0.groupwidths = [none] ∧
  (∀ name, (opengroup name s0).1 = .ok 1) ∧
  (∀ n : Str, s0.groupdict.lookup n = none) ∧
  (∀ g, checkgroup s0 g = false) ∧
  (∀ g t, checklookbehindgroup s0 g t = (.ok (), t)) ∧
  s0.grouprefpos = []

theorem stateInitLawBy_self : StateInitLawBy GS.init ↔ StateInitLaw := Iff.rfl

/-- A name on record. -/
theorem not_StateInitLaw_1 : ¬StateInitLawBy ⟨0, [([97], 0)], [none], none, []⟩ := by
  intro h
  exact absurd (h.2.2.2.2.1 [97]) (by decide)

/-- A lookbehind open from group 0. -/
theorem not_StateInitLaw_2 : ¬StateInitLawBy ⟨0, [], [none], some 0, []⟩ := by
  intro h
  exact absurd (h.2.2.2.2.2.2.1 0 (stand ⟨true, .str ([]), ([]), 0, none⟩ 0)) (by decide +kernel)

/-- Group 0 closed. -/
theorem not_StateInitLaw_3 : ¬StateInitLawBy ⟨0, [], [some (0, 0)], none, []⟩ := by
  intro h
  exact absurd (h.2.2.2.2.2.1 0) (by decide)

/-- A conditional number on record. -/
theorem not_StateInitLaw_4 : ¬StateInitLawBy ⟨0, [], [none], none, [(0, 0)]⟩ := by
  intro h
  exact absurd h.2.2.2.2.2.2.2 (by decide)

/-- `OpengroupLaw` with another function in the place of the model's. -/
def OpengroupLawBy (f : Option Str → M GS Nat) : Prop :=
  ∀ (s : GS) (name : Option Str),
    let gid := s.groupwidths.length
    (gid + 1 > MAXGROUPS → f name s = (.error (.pat (lit "too many groups") none none), s.push)) ∧
    (gid + 1 ≤ MAXGROUPS →
      f none s = (.ok gid, s.push) ∧
      ∀ n,
        (∀ og, s.groupdict.lookup n = some og → f (some n) s =
          (.error (.pat (lit "redefinition of group name " ++ unicodeRepr n ++ lit " as group " ++ dec gid
            ++ lit "; was group " ++ dec og) none none), s.push)) ∧
        (s.groupdict.lookup n = none →
          f (some n) s = (.ok gid, { s.push with groupdict := s.groupdict ++ [(n, gid)] }) ∧
          (s.groupdict ++ [(n, gid)]).lookup n = some gid ∧
          ∀ m, m ≠ n → (s.groupdict ++ [(n, gid)]).lookup m = s.groupdict.lookup m)) ∧
    checkgroup s.push gid = false ∧ ∀ g, g ≠ gid → checkgroup s.push g = checkgroup s g

theorem opengroupLawBy_self : OpengroupLawBy opengroup ↔ OpengroupLaw := Iff.rfl

/-- A name in use bound again, as `groupdict[name] = gid` without the test. -/
theorem not_OpengroupLaw_1 : ¬OpengroupLawBy (fun n s => (.ok s.groupwidths.length, { s.push with groupdict := s.groupdict ++ (n.toList.map (·, s.groupwidths.length)) })) := by
  intro h
  exact absurd ((((h ⟨0, [([97], 1)], [none, some (1, 1)], none, []⟩ none).2.1 (by decide)).2 [97]).1 1 rfl) (by decide +kernel)

/-- The number of groups after the append. -/
theorem not_OpengroupLaw_2 : ¬OpengroupLawBy (fun _ s => (.ok (s.groupwidths.length + 1), s.push)) := by
  intro h
  exact absurd ((h ⟨0, [([97], 1)], [none, some (1, 1)], none, []⟩ none).2.1 (by decide)).1 (by decide +kernel)

/-- The names dropped. -/
theorem not_OpengroupLaw_3 : ¬OpengroupLawBy (fun _ s => (.ok s.groupwidths.length, { s.push with groupdict := [] })) := by
  intro h
  exact absurd ((h ⟨0, [([97], 1)], [none, some (1, 1)], none, []⟩ none).2.1 (by decide)).1 (by decide +kernel)

/-- Always an exception. -/
theorem not_OpengroupLaw_4 : ¬OpengroupLawBy (fun _ s => (.error (.pat (lit "too many groups") none none), s.push)) := by
  intro h
  exact absurd ((h ⟨0, [([97], 1)], [none, some (1, 1)], none, []⟩ none).2.1 (by decide)).1 (by decide +kernel)

/-- `ClosegroupLaw` with another function in the place of the model's. -/
def ClosegroupLawBy (f : Nat → List Node → M GS Unit) : Prop :=
  ∀ (s : GS) (gid : Nat) (p : List Node),
    (∀ e, treeWidth s.groupwidths p = .error e → f gid p s = (.error e, s)) ∧
    (∀ w, treeWidth s.groupwidths p = .ok w →
      (gid ≥ s.groupwidths.length →
        f gid p s = (.error (.index (lit "list assignment index out of range")), s)) ∧
      (gid < s.groupwidths.length → ∃ s', f gid p s = (.ok (), s') ∧
        s' = { s with groupwidths := s'.groupwidths } ∧ s'.groupwidths.length = s.groupwidths.length ∧
        s'.groupwidths[gid]? = some (some w) ∧ checkgroup s' gid = true ∧
        ∀ g, g ≠ gid → s'.groupwidths[g]? = s.groupwidths[g]? ∧ checkgroup s' g = checkgroup s g))

theorem closegroupLawBy_self : ClosegroupLawBy closegroup ↔ ClosegroupLaw := Iff.rfl

/-- The width (0, 0) whatever the pattern. -/
theorem not_ClosegroupLaw_1 : ¬ClosegroupLawBy (fun g p s => match treeWidth s.groupwidths p with | .error e => (.error e, s) | .ok w => if g < s.groupwidths.length then (.ok (), { s with groupwidths := s.groupwidths.set g (some (0, 0)) }) else (.error (.index (lit "list assignment index out of range")), s)) := by
  intro h
  obtain ⟨s', h1, _, _, h2, _, h3⟩ := ((h ⟨0, [], [none, none, none], none, []⟩ 1 [.repeat_ .max 0 2 [.any]]).2 (0, 2) (by decide +kernel)).2 (by decide)
  cases h1
  exact absurd h2 (by decide +kernel)

/-- The bounds the wrong way round. -/
theorem not_ClosegroupLaw_2 : ¬ClosegroupLawBy (fun g p s => match treeWidth s.groupwidths p with | .error e => (.error e, s) | .ok w => if g < s.groupwidths.length then (.ok (), { s with groupwidths := s.groupwidths.set g (some (w.2, w.1)) }) else (.error (.index (lit "list assignment index out of range")), s)) := by
  intro h
  obtain ⟨s', h1, _, _, h2, _, h3⟩ := ((h ⟨0, [], [none, none, none], none, []⟩ 1 [.repeat_ .max 0 2 [.any]]).2 (0, 2) (by decide +kernel)).2 (by decide)
  cases h1
  exact absurd h2 (by decide +kernel)

/-- Every group closed. -/
theorem not_ClosegroupLaw_3 : ¬ClosegroupLawBy (fun g p s => match treeWidth s.groupwidths p with | .error e => (.error e, s) | .ok w => if g < s.groupwidths.length then (.ok (), { s with groupwidths := s.groupwidths.map fun _ => some w }) else (.error (.index (lit "list assignment index out of range")), s)) := by
  intro h
  obtain ⟨s', h1, _, _, h2, _, h3⟩ := ((h ⟨0, [], [none, none, none], none, []⟩ 1 [.repeat_ .max 0 2 [.any]]).2 (0, 2) (by decide +kernel)).2 (by decide)
  cases h1
  exact absurd (h3 2 (by decide)).1 (by decide +kernel)

/-- `CheckgroupLaw` with another function in the place of the model's. -/
def CheckgroupLawBy (f : GS → Nat → Bool) : Prop :=
  ∀ (s : GS) (gid : Nat),
    (f s gid = true ↔ ∃ w, s.groupwidths[gid]? = some (some w)) ∧
    (gid ≥ s.groupwidths.length → f s gid = false) ∧
    (s.groupwidths[gid]? = some none → f s gid = false)

theorem checkgroupLawBy_self : CheckgroupLawBy checkgroup ↔ CheckgroupLaw := Iff.rfl

/-- Without the test `gid < self.groups`. -/
theorem not_CheckgroupLaw_1 : ¬CheckgroupLawBy (fun s g => s.groupwidths.getD g (some (0, 0)) != none) := by
  intro h
  exact absurd ((h GS.init 5).2.1 (by decide)) (by decide)

/-- Only the last group looked at. -/
theorem not_CheckgroupLaw_2 : ¬CheckgroupLawBy (fun s _ => (s.groupwidths.getLast?.join).isSome) := by
  intro h
  exact absurd ((h ⟨0, [], [none, some (1, 1)], none, []⟩ 0).2.2 rfl) (by decide)

/-- Every group that exists. -/
theorem not_CheckgroupLaw_3 : ¬CheckgroupLawBy (fun s g => decide (g < s.groupwidths.length)) := by
  intro h
  exact absurd ((h GS.init 0).2.2 rfl) (by decide)

/-- `LookbehindLaw` with another function in the place of the model's. -/
def LookbehindLawBy (f : GS → Nat → M Tk Unit) : Prop :=
  ∀ (s : GS) (gid : Nat) (t : Tk) (i : Nat), At t i →
    (s.lookbehindgroups = none → f s gid t = (.ok (), t)) ∧
    ∀ lb, s.lookbehindgroups = some lb →
      (checkgroup s gid = false → f s gid t =
        (.error (perr t (lit "cannot refer to an open group") i), t)) ∧
      (checkgroup s gid = true → lb ≤ gid → f s gid t =
        (.error (perr t (lit "cannot refer to group defined in the same lookbehind subpattern") i), t)) ∧
      (checkgroup s gid = true → gid < lb → f s gid t = (.ok (), t))

theorem lookbehindLawBy_self : LookbehindLawBy checklookbehindgroup ↔ LookbehindLaw := Iff.rfl

/-- The number tested before the open group. -/
theorem not_LookbehindLaw_1 : ¬LookbehindLawBy (fun s g => match s.lookbehindgroups with | none => pure () | some lb => if g ≥ lb then err (lit "cannot refer to group defined in the same lookbehind subpattern") else if !checkgroup s g then err (lit "cannot refer to an open group") else pure ()) := by
  intro h
  exact absurd (((h ⟨0, [], [none, some (1, 1), some (1, 1), none], some 2, []⟩ 3 (stand ⟨true, .str ([97]), ([97]), 0, none⟩ 0) 0 (by decide +kernel)).2 2 rfl).1 (by decide +kernel)) (by decide +kernel)

/-- The number not tested. -/
theorem not_LookbehindLaw_2 : ¬LookbehindLawBy (fun s g => if s.lookbehindgroups ≠ none ∧ !checkgroup s g then err (lit "cannot refer to an open group") else pure ()) := by
  intro h
  exact absurd (((h ⟨0, [], [none, some (1, 1), some (1, 1), none], some 2, []⟩ 2 (stand ⟨true, .str ([97]), ([97]), 0, none⟩ 0) 0 (by decide +kernel)).2 2 rfl).2.1 (by decide +kernel) (by decide)) (by decide +kernel)

/-- Tested outside a lookbehind too. -/
theorem not_LookbehindLaw_3 : ¬LookbehindLawBy (fun s g => if !checkgroup s g then err (lit "cannot refer to an open group") else checklookbehindgroup s g) := by
  intro h
  exact absurd ((h GS.init 0 (stand ⟨true, .str ([97]), ([97]), 0, none⟩ 0) 0 (by decide +kernel)).1 rfl) (by decide +kernel)

/-- `SubInitLaw` with another function in the place of the model's. -/
def SubInitLawBy (f : ∀ {α : Type}, Nat → Option Nat → M (Heap α) SPObj) : Prop :=
  ∀ (α : Type) (h : Heap α) (state : Nat),
    (∀ d, f state (some d) h = (.ok ⟨state, d, none⟩, h)) ∧
    ∃ p, f state none h = (.ok p, h ++ [[]]) ∧ p.state = state ∧ p.width = none ∧
      (h ++ [[]])[p.data]? = some [] ∧ h[p.data]? = none ∧
      ∀ (x : α) (d : Nat), d < h.length → ((h ++ [[]]).modify p.data (· ++ [x]))[d]? = h[d]?

theorem subInitLawBy_self : SubInitLawBy (@spInit) ↔ SubInitLaw := Iff.rfl

/-- One default list for every pattern, as `data=[]` in the signature. -/
theorem not_SubInitLaw_1 : ¬SubInitLawBy (fun st d h => (.ok ⟨st, d.getD 0, none⟩, h)) := by
  intro h
  obtain ⟨p, h1, _⟩ := (h Nat [[]] 0).2
  exact absurd (congrArg (fun r => r.2.length) h1) (by simp)

/-- The width (0, 0) in the cache. -/
theorem not_SubInitLaw_2 : ¬SubInitLawBy (fun st d h => match d with | some d => (.ok ⟨st, d, some (0, 0)⟩, h) | none => (.ok ⟨st, h.length, some (0, 0)⟩, h ++ [[]])) := by
  intro h
  exact absurd ((h Nat [[]] 0).1 0) (by decide)

/-- The list given copied. -/
theorem not_SubInitLaw_3 : ¬SubInitLawBy (fun st d h => (.ok ⟨st, h.length, none⟩, h ++ [(d.bind (h[·]?)).getD []])) := by
  intro h
  exact absurd ((h Nat [[]] 0).1 0) (by decide)

/-- `SubGetitemLaw` with another function in the place of the model's. -/
def SubGetitemLawBy (f : ∀ {α : Type}, SPObj → Idx → M (Heap α) (SPObj ⊕ α)) : Prop :=
  (∀ (α : Type) (h : Heap α) (p : SPObj) (a b : Option Int),
    f p (.slice a b) h =
      (.ok (.inl ⟨p.state, h.length, none⟩), h ++ [listSlice (h.getD p.data []) a b])) ∧
  (∀ (α : Type) (l : List α) (a b : Option Int) (k : Nat),
    let pos (d : Int) (o : Option Int) : Int := match o with
      | none => d
      | some i => if i < 0 then max (i + l.length) 0 else min i l.length
    (listSlice l a b)[k]? = if (pos 0 a + k : Int) < pos l.length b then l[(pos 0 a + k).toNat]? else none) ∧
  (∀ (α : Type) (l : List α), listSlice l (some (-1)) none = l.getLast?.toList) ∧
  (∀ (α : Type) (h : Heap α) (p : SPObj) (i : Int),
    let l := h.getD p.data []
    (∀ x, 0 ≤ i → l[i.toNat]? = some x → f p (.int i) h = (.ok (.inr x), h)) ∧
    (∀ x, i < 0 → 0 ≤ i + l.length → l[(i + l.length).toNat]? = some x →
      f p (.int i) h = (.ok (.inr x), h)) ∧
    (i < -(l.length : Int) ∨ (l.length : Int) ≤ i →
      f p (.int i) h = (.error (.index (lit "list index out of range")), h)))

theorem subGetitemLawBy_self : SubGetitemLawBy (@spGetitem) ↔ SubGetitemLaw := Iff.rfl

/-- A slice that is a view of the same list. -/
theorem not_SubGetitemLaw_1 : ¬SubGetitemLawBy (fun p i => match i with | .slice _ _ => pure (.inl p) | i => spGetitem p i) := by
  intro h
  exact absurd (h.1 Nat [[7]] ⟨0, 0, none⟩ none none) (by decide)

/-- A slice that keeps the cached width. -/
theorem not_SubGetitemLaw_2 : ¬SubGetitemLawBy (fun p i h => match i with | .slice a b => (.ok (.inl ⟨p.state, h.length, p.width⟩), h ++ [listSlice (h.getD p.data []) a b]) | i => spGetitem p i h) := by
  intro h
  exact absurd (h.1 Nat [[7]] ⟨0, 0, some (1, 1)⟩ none none) (by decide)

/-- A negative index refused. -/
theorem not_SubGetitemLaw_3 : ¬SubGetitemLawBy (fun p i => match i with | .int i => if i < 0 then M.raise (.index (lit "list index out of range")) else spGetitem p (.int i) | i => spGetitem p i) := by
  intro h
  exact absurd ((h.2.2.2 Nat [[7]] ⟨0, 0, none⟩ (-1)).2.1 7 (by decide) (by decide) (by decide)) (by decide)

/-- `DumpLaw` with another function in the place of the model's. -/
def DumpLawBy (f : Nat → List Node → Str → Str) : Prop :=
  ∀ (level : Nat) (p : List Node) (out : Str), f level p out = out ++ dumpSpec level p

theorem dumpLawBy_self : DumpLawBy dumpOps ↔ DumpLaw := Iff.rfl

/-- The level ignored. -/
theorem not_DumpLaw_1 : ¬DumpLawBy (fun _ p out => dumpOps 0 p out) := by
  intro h
  exact absurd (h 1 [.any] []) (by decide +kernel)

/-- `ELSE` with the first branch under it again. -/
theorem not_DumpLaw_2 : ¬DumpLawBy (fun l p out => dumpOps l (p.map fun n => match n with | .grouprefExists g y (some _) => .grouprefExists g y (some y) | n => n) out) := by
  intro h
  exact absurd (h 0 [.grouprefExists 1 [.any] (some [.at_ .end_])] []) (by decide +kernel)

/-- Only the first alternative of a branch. -/
theorem not_DumpLaw_3 : ¬DumpLawBy (fun l p out => dumpOps l (p.map fun n => match n with | .branch (a :: _) => .branch [a] | n => n) out) := by
  intro h
  exact absurd (h 0 [.branch [[.any], []]] []) (by decide +kernel)

/-- Only the last item. -/
theorem not_DumpLaw_4 : ¬DumpLawBy (fun l p out => dumpOps l p.getLast?.toList out) := by
  intro h
  exact absurd (h 0 [.any, .any] []) (by decide +kernel)

/-- `GetwidthLaw` with another function in the place of the model's. -/
def GetwidthLawBy (f : List (Option (Nat × Nat)) → M WSub (Nat × Nat)) : Prop :=
  (∀ gw c data, f gw (.mk c data) =
    match widthSpec gw (.mk c data) with
    | .ok w => (.ok w, .mk (some w) data)
    | .error e => (.error e, .mk c data)) ∧
  (∀ gw w data, f gw (.mk (some w) data) = (.ok w, .mk (some w) data)) ∧
  (∀ gw p, RefsOk gw p → treeWidth gw p = .ok (getwidth gw p)) ∧
  (∀ gw p, WidthsOrdered gw → Shaped p → (getwidth gw p).1 ≤ (getwidth gw p).2 ∧ (getwidth gw p).2 ≤ MAXWIDTH)

theorem getwidthLawBy_self : GetwidthLawBy getwidthM ↔ GetwidthLaw := Iff.rfl

/-- (0, 0) for every pattern. -/
theorem not_GetwidthLaw_1 : ¬GetwidthLawBy (fun _ p => match p with | .mk _ d => (.ok (0, 0), .mk (some (0, 0)) d)) := by
  intro h
  exact absurd (congrArg Prod.fst (h.1 [] none [.unit])) (by decide +kernel)

/-- The items after `SUCCESS` counted. -/
theorem not_GetwidthLaw_2 : ¬GetwidthLawBy (fun gw p => match p with | .mk c d => getwidthM gw (.mk c (d.filter fun i => match i with | .success => false | _ => true))) := by
  intro h
  exact absurd (congrArg Prod.fst (h.1 [] none [.success, .unit])) (by decide +kernel)

/-- The cache not read. -/
theorem not_GetwidthLaw_3 : ¬GetwidthLawBy (fun gw p => match p with | .mk _ d => getwidthM gw (.mk none d)) := by
  intro h
  exact absurd (congrArg Prod.fst (h.2.1 [] (5, 5) [])) (by decide +kernel)

/-- The cache not written. -/
theorem not_GetwidthLaw_4 : ¬GetwidthLawBy (fun gw p => ((getwidthM gw p).1, p)) := by
  intro h
  have := congrArg (fun r => match r.2 with | .mk c _ => c) (h.1 [] none [.unit])
  exact absurd this (by decide +kernel)

/-- `InitLaw` with another function in the place of the model's. -/
def InitLawBy (f : Src → Except Exc Tk) : Prop :=
  (∀ s, f (.str s) = if s = [92] then .error (badEnd ⟨true, .str s, s, 0, none⟩)
    else .ok (stand ⟨true, .str s, s, 0, none⟩ 0)) ∧
  (∀ s, f (.bytes s) = if s = [92] then .error (badEnd ⟨false, .bytes s, s, 0, none⟩)
    else .ok (stand ⟨false, .bytes s, s, 0, none⟩ 0)) ∧
  (∀ ty, f (.other ty) =
    .error (.type_ (lit "decoding to str: need a bytes-like object, " ++ ty ++ lit " found"))) ∧
  (∀ src t, f src = .ok t → At t 0)

theorem initLawBy_self : InitLawBy Tk.new ↔ InitLaw := Iff.rfl

/-- `istext` always true. -/
theorem not_InitLaw_1 : ¬InitLawBy (fun s => (Tk.new s).map fun t => { t with istext := true }) := by
  intro h
  exact absurd (h.2.1 [97]) (by decide +kernel)

/-- A lone backslash accepted. -/
theorem not_InitLaw_2 : ¬InitLawBy (fun s => match Tk.new s with | .error (.pat _ _ _) => .ok ⟨true, s, [92], 1, some [92]⟩ | r => r) := by
  intro h
  exact absurd (h.1 [92]) (by decide +kernel)

/-- Bytes read as ASCII, other bytes dropped. -/
theorem not_InitLaw_3 : ¬InitLawBy (fun s => match s with | .bytes b => (Tk.new (.bytes (b.filter (· < 128)))) | s => Tk.new s) := by
  intro h
  exact absurd (h.2.1 [233]) (by decide +kernel)

/-- Any object accepted. -/
theorem not_InitLaw_4 : ¬InitLawBy (fun s => match s with | .other _ => Tk.new (.str []) | s => Tk.new s) := by
  intro h
  exact absurd (h.2.2.1 (lit "int")) (by decide +kernel)

/-- `NextLaw` with another function in the place of the model's. -/
def NextLawBy (f : M Tk Unit) : Prop :=
  ∀ t : Tk, f t = if lone t.dec t.index then (.error (badEnd t), t) else (.ok (), stand t t.index)

theorem nextLawBy_self : NextLawBy next_ ↔ NextLaw := Iff.rfl

/-- A backslash as a token of one character. -/
theorem not_NextLaw_1 : ¬NextLawBy (fun t => match t.dec[t.index]? with | none => (.ok (), { t with next := none }) | some c => (.ok (), { t with index := t.index + 1, next := some [c] })) := by
  intro h
  exact absurd (h ⟨true, .str [92, 97], [92, 97], 0, none⟩) (by decide +kernel)

/-- A lone backslash accepted. -/
theorem not_NextLaw_2 : ¬NextLawBy (fun t => match next_ t with | (.error _, _) => (.ok (), { t with index := t.index + 1, next := some [92] }) | r => r) := by
  intro h
  exact absurd (h ⟨true, .str [92], [92], 0, none⟩) (by decide +kernel)

/-- The index moved at the end of the text. -/
theorem not_NextLaw_3 : ¬NextLawBy (fun t => match t.dec[t.index]? with | none => (.ok (), { t with index := t.index + 1, next := none }) | some _ => next_ t) := by
  intro h
  exact absurd (h ⟨true, .str [], [], 0, none⟩) (by decide +kernel)

/-- `MatchLaw` with another function in the place of the model's. -/
def MatchLawBy (f : Nat → M Tk Bool) : Prop :=
  ∀ t i c, At t i → f c t =
    if tokAt t.dec i = some [c] then
      if lone t.dec (i + 1) then (.error (badEnd t), t) else (.ok true, stand t (i + 1))
    else (.ok false, t)

theorem matchLawBy_self : MatchLawBy match_ ↔ MatchLaw := Iff.rfl

/-- Always false. -/
theorem not_MatchLaw_1 : ¬MatchLawBy (fun _ => pure false) := by
  intro h
  exact absurd (h (stand ⟨true, .str ([97, 98]), ([97, 98]), 0, none⟩ 0) 0 97 (by decide +kernel)) (by decide +kernel)

/-- True without moving on. -/
theorem not_MatchLaw_2 : ¬MatchLawBy (fun c t => (.ok (t.next == some [c]), t)) := by
  intro h
  exact absurd (h (stand ⟨true, .str ([97, 98]), ([97, 98]), 0, none⟩ 0) 0 97 (by decide +kernel)) (by decide +kernel)

/-- Moving on without a match. -/
theorem not_MatchLaw_3 : ¬MatchLawBy (fun c t => match get_ t with | (.ok x, t') => (.ok (x == some [c]), t') | (.error e, t') => (.error e, t')) := by
  intro h
  exact absurd (h (stand ⟨true, .str ([97, 98]), ([97, 98]), 0, none⟩ 0) 0 98 (by decide +kernel)) (by decide +kernel)

/-- `GetLaw` with another function in the place of the model's. -/
def GetLawBy (f : M Tk (Option Str)) : Prop :=
  (∀ t i, At t i → f t = if lone t.dec (tokEnd t.dec i) then (.error (badEnd t), t)
    else (.ok (tokAt t.dec i), stand t (tokEnd t.dec i))) ∧
  (∀ t i, At t i → i ≥ t.dec.length → f t = (.ok none, t))

theorem getLawBy_self : GetLawBy get_ ↔ GetLaw := Iff.rfl

/-- The next token instead of this one. -/
theorem not_GetLaw_1 : ¬GetLawBy (fun t => match get_ t with | (.ok _, t') => (.ok t'.next, t') | r => r) := by
  intro h
  exact absurd (h.1 (stand ⟨true, .str ([97, 98]), ([97, 98]), 0, none⟩ 0) 0 (by decide +kernel)) (by decide +kernel)

/-- An escape without its backslash. -/
theorem not_GetLaw_2 : ¬GetLawBy (fun t => match get_ t with | (.ok (some [_, c]), t') => (.ok (some [c]), t') | r => r) := by
  intro h
  exact absurd (h.1 (stand ⟨true, .str ([92, 97]), ([92, 97]), 0, none⟩ 0) 0 (by decide +kernel)) (by decide +kernel)

/-- An empty string at the end. -/
theorem not_GetLaw_3 : ¬GetLawBy (fun t => match get_ t with | (.ok none, t') => (.ok (some []), t') | r => r) := by
  intro h
  exact absurd (h.1 (stand ⟨true, .str ([]), ([]), 0, none⟩ 0) 0 (by decide +kernel)) (by decide +kernel)

/-- `GetwhileLaw` with another function in the place of the model's. -/
def GetwhileLawBy (f : (Nat → Bool) → Nat → Str → M Tk Str) : Prop :=
  ∀ set n t i, At t i →
    let r := whileText set n (t.dec.drop i)
    f set n [] t =
      if lone t.dec (i + r.length) then (.error (badEnd t), stand t (i + r.length - 1))
      else (.ok r, stand t (i + r.length))

theorem getwhileLawBy_self : GetwhileLawBy getwhile ↔ GetwhileLaw := Iff.rfl

/-- Always empty. -/
theorem not_GetwhileLaw_1 : ¬GetwhileLawBy (fun _ _ _ => pure []) := by
  intro h
  exact absurd (h isHex 2 (stand ⟨true, .str ([97, 98]), ([97, 98]), 0, none⟩ 0) 0 (by decide +kernel)) (by decide +kernel)

/-- One character more than `n`. -/
theorem not_GetwhileLaw_2 : ¬GetwhileLawBy (fun s n r => getwhile s (n + 1) r) := by
  intro h
  exact absurd (h isHex 1 (stand ⟨true, .str ([97, 98]), ([97, 98]), 0, none⟩ 0) 0 (by decide +kernel)) (by decide +kernel)

/-- One character at most. -/
theorem not_GetwhileLaw_3 : ¬GetwhileLawBy (fun s n r => getwhile s (min n 1) r) := by
  intro h
  exact absurd (h isHex 2 (stand ⟨true, .str ([97, 98]), ([97, 98]), 0, none⟩ 0) 0 (by decide +kernel)) (by decide +kernel)

/-- The right text, nothing read. -/
theorem not_GetwhileLaw_4 : ¬GetwhileLawBy (fun s n r t => ((getwhile s n r t).1, t)) := by
  intro h
  exact absurd (h isHex 2 (stand ⟨true, .str ([97, 98]), ([97, 98]), 0, none⟩ 0) 0 (by decide +kernel)) (by decide +kernel)

/-- `GetuntilLaw` with another function in the place of the model's. -/
def GetuntilLawBy (f : Nat → Str → M Tk Str) : Prop :=
  (∀ term name t i, term ≠ 92 → At t i → obs (f term name t) = untilSpec term name t i) ∧
  (∀ term s, (untilSplit term s).1 ++ (untilSplit term s).2 = s ∧
    ((untilSplit term s).2 = [] ∨ (untilSplit term s).2 = [92] ∨ ∃ r, (untilSplit term s).2 = term :: r))

theorem getuntilLawBy_self : GetuntilLawBy getuntil ↔ GetuntilLaw := Iff.rfl

/-- An empty name accepted. -/
theorem not_GetuntilLaw_1 : ¬GetuntilLawBy (fun c n t => match t.next with | some x => if x = [c] then (match get_ t with | (.ok _, t') => (.ok [], t') | (.error e, t') => (.error e, t')) else getuntil c n t | none => getuntil c n t) := by
  intro h
  exact absurd (h.1 62 [110] (stand ⟨true, .str ([62]), ([62]), 0, none⟩ 0) 0 (by decide) (by decide +kernel)) (by decide +kernel)

/-- The end of the text as a terminator. -/
theorem not_GetuntilLaw_2 : ¬GetuntilLawBy (fun c n t => match getuntil c n t with | (.error _, t') => (.ok (t.dec.drop t.tell.toNat), t') | r => r) := by
  intro h
  exact absurd (h.1 62 [110] (stand ⟨true, .str ([97]), ([97]), 0, none⟩ 0) 0 (by decide) (by decide +kernel)) (by decide +kernel)

/-- The terminator kept in the name. -/
theorem not_GetuntilLaw_3 : ¬GetuntilLawBy (fun c n t => match getuntil c n t with | (.ok r, t') => (.ok (r ++ [c]), t') | r => r) := by
  intro h
  exact absurd (h.1 62 [110] (stand ⟨true, .str ([97, 62, 98]), ([97, 62, 98]), 0, none⟩ 0) 0 (by decide) (by decide +kernel)) (by decide +kernel)

/-- The terminator not read. -/
theorem not_GetuntilLaw_4 : ¬GetuntilLawBy (fun c n t => match getuntil c n t with | (.ok r, t') => (.ok r, stand t' (t'.tell.toNat - 1)) | r => r) := by
  intro h
  exact absurd (h.1 62 [110] (stand ⟨true, .str ([97, 62, 98]), ([97, 62, 98]), 0, none⟩ 0) 0 (by decide) (by decide +kernel)) (by decide +kernel)

/-- `TellLaw` with another function in the place of the model's. -/
def TellLawBy (ftell : Tk → Int) (fpos : Tk → Int) : Prop :=
  (∀ t i, At t i → ftell t = i ∧ fpos t = i) ∧
  (∀ src t, Tk.new src = .ok t → ftell t = 0) ∧
  (∀ t t' i, At t i → next_ t = (.ok (), t') → ftell t' = tokEnd t.dec i ∧ fpos t' = tokEnd t.dec i) ∧
  (∀ (t t' : Tk) (i : Nat), seek i t = (.ok (), t') → ftell t' = i ∧ fpos t' = i)

theorem tellLawBy_self : TellLawBy Tk.tell Tk.pos ↔ TellLaw := Iff.rfl

/-- `index - 1`, wrong at an escape and at the end (tell). -/
theorem not_TellLaw_1 : ¬TellLawBy (fun t => (t.index : Int) - 1) Tk.pos := by
  intro h
  exact absurd ((h.1 (stand ⟨true, .str ([]), ([]), 0, none⟩ 0) 0 (by decide +kernel)).1) (by decide +kernel)

/-- `index`, the end of the token (tell). -/
theorem not_TellLaw_2 : ¬TellLawBy (fun t => (t.index : Int)) Tk.pos := by
  intro h
  exact absurd ((h.1 (stand ⟨true, .str ([97, 98]), ([97, 98]), 0, none⟩ 0) 0 (by decide +kernel)).1) (by decide +kernel)

/-- 0 at the end of the text (tell). -/
theorem not_TellLaw_3 : ¬TellLawBy (fun t => if t.next = none then 0 else t.tell) Tk.pos := by
  intro h
  exact absurd ((h.1 (stand ⟨true, .str ([97]), ([97]), 0, none⟩ 1) 1 (by decide +kernel)).1) (by decide +kernel)

/-- `index - 1`, wrong at an escape and at the end (pos). -/
theorem not_TellLaw_4 : ¬TellLawBy Tk.tell (fun t => (t.index : Int) - 1) := by
  intro h
  exact absurd ((h.1 (stand ⟨true, .str ([]), ([]), 0, none⟩ 0) 0 (by decide +kernel)).2) (by decide +kernel)

/-- `index`, the end of the token (pos). -/
theorem not_TellLaw_5 : ¬TellLawBy Tk.tell (fun t => (t.index : Int)) := by
  intro h
  exact absurd ((h.1 (stand ⟨true, .str ([97, 98]), ([97, 98]), 0, none⟩ 0) 0 (by decide +kernel)).2) (by decide +kernel)

/-- 0 at the end of the text (pos). -/
theorem not_TellLaw_6 : ¬TellLawBy Tk.tell (fun t => if t.next = none then 0 else t.pos) := by
  intro h
  exact absurd ((h.1 (stand ⟨true, .str ([97]), ([97]), 0, none⟩ 1) 1 (by decide +kernel)).2) (by decide +kernel)

/-- `SeekLaw` with another function in the place of the model's. -/
def SeekLawBy (f : Nat → M Tk Unit) : Prop :=
  ∀ (t : Tk) (i : Nat), f i t =
    if lone t.dec i then (.error (badEnd t), { t with index := i }) else (.ok (), stand t i)

theorem seekLawBy_self : SeekLawBy seek ↔ SeekLaw := Iff.rfl

/-- `next` left as it was. -/
theorem not_SeekLaw_1 : ¬SeekLawBy (fun i t => (.ok (), { t with index := i })) := by
  intro h
  exact absurd (h (stand ⟨true, .str ([97, 98]), ([97, 98]), 0, none⟩ 0) 1) (by decide +kernel)

/-- No token read. -/
theorem not_SeekLaw_2 : ¬SeekLawBy (fun i t => (.ok (), { t with index := i, next := none })) := by
  intro h
  exact absurd (h (stand ⟨true, .str ([97, 98]), ([97, 98]), 0, none⟩ 0) 1) (by decide +kernel)

/-- Relative to the index. -/
theorem not_SeekLaw_3 : ¬SeekLawBy (fun i t => seek (t.index + i) t) := by
  intro h
  exact absurd (h (stand ⟨true, .str ([97, 98]), ([97, 98]), 0, none⟩ 0) 0) (by decide +kernel)

/-- `ErrorLaw` with another function in the place of the model's. -/
def ErrorLawBy (f : Tk → Str → Int → Exc) : Prop :=
  (∀ t i msg off, At t i → f t msg off =
    .pat (if t.istext then msg else asciiEsc msg) (some t.string) (some ((i : Int) - off))) ∧
  (∀ a b, asciiEsc (a ++ b) = asciiEsc a ++ asciiEsc b) ∧
  (∀ msg, (∀ c ∈ msg, c < 128) → asciiEsc msg = msg) ∧
  (∀ c, 128 ≤ c → asciiEsc [c] =
    if c < 0x100 then [92, 120] ++ UnicodeObj.hexDigits 2 c
    else if c < 0x10000 then [92, 117] ++ UnicodeObj.hexDigits 4 c
    else [92, 85] ++ UnicodeObj.hexDigits 8 c) ∧
  (∀ msg, ∀ c ∈ asciiEsc msg, c < 128)

theorem errorLawBy_self : ErrorLawBy (fun t m o => t.error m o) ↔ ErrorLaw := Iff.rfl

/-- The message of a bytes pattern not escaped. -/
theorem not_ErrorLaw_1 : ¬ErrorLawBy (fun t m o => .pat m (some t.string) (some (t.tell - o))) := by
  intro h
  exact absurd (h.1 (stand ⟨false, .bytes ([97]), ([97]), 0, none⟩ 0) 0 [233] 0 (by decide +kernel)) (by decide +kernel)

/-- The offset added. -/
theorem not_ErrorLaw_2 : ¬ErrorLawBy (fun t m o => t.error m (-o)) := by
  intro h
  exact absurd (h.1 (stand ⟨true, .str ([97, 98]), ([97, 98]), 0, none⟩ 0) 0 [97] 1 (by decide +kernel)) (by decide +kernel)

/-- The position of the index. -/
theorem not_ErrorLaw_3 : ¬ErrorLawBy (fun t m o => .pat (if t.istext then m else asciiEsc m) (some t.string) (some (t.index - o))) := by
  intro h
  exact absurd (h.1 (stand ⟨true, .str ([97, 98]), ([97, 98]), 0, none⟩ 0) 0 [97] 0 (by decide +kernel)) (by decide +kernel)

/-- `CheckNameLaw` with another function in the place of the model's. -/
def CheckNameLawBy (f : Str → Int → M Tk Unit) : Prop :=
  ∀ (t : Tk) (i : Nat) (name : Str) (off : Int), At t i →
    let ident := ∃ c r, name = c :: r ∧ (isXidStart c = true ∨ c = 95) ∧ ∀ d ∈ r, isXidContinue d = true
    let pos := (i : Int) - (name.length + off)
    (t.istext = false → (∃ c ∈ name, 128 ≤ c) → f name off t =
      (.error (perr t (lit "bad character in group name " ++ asciiEsc (unicodeRepr name)) pos), t)) ∧
    ((t.istext = true ∨ ∀ c ∈ name, c < 128) → ident → f name off t = (.ok (), t)) ∧
    ((t.istext = true ∨ ∀ c ∈ name, c < 128) → ¬ident → f name off t =
      (.error (perr t (lit "bad character in group name " ++ unicodeRepr name) pos), t))

theorem checkNameLawBy_self : CheckNameLawBy checkgroupname ↔ CheckNameLaw := Iff.rfl

/-- Non-ASCII names accepted in bytes. -/
theorem not_CheckNameLaw_1 : ¬CheckNameLawBy (fun n o => do if !UnicodeObj.pyUnicodeIsIdentifier n then err (lit "bad character in group name " ++ unicodeRepr n) (n.length + o) else pure ()) := by
  intro h
  exact absurd ((h (stand ⟨false, .bytes ([97]), ([97]), 0, none⟩ 0) 0 [233] 0 (by decide +kernel)).1 rfl ⟨233, by decide, by decide⟩) (by decide +kernel)

/-- Names restricted to ASCII in `str` too. -/
theorem not_CheckNameLaw_2 : ¬CheckNameLawBy (fun n o => do if !(n.all (· < 128)) then err (lit "bad character in group name " ++ asciiRepr n) (n.length + o) else checkgroupname n o) := by
  intro h
  exact absurd ((h (stand ⟨true, .str ([97, 98]), ([97, 98]), 0, none⟩ 0) 0 [233] 0 (by decide +kernel)).2.1 (.inl rfl) ⟨233, [], rfl, .inl (by decide +kernel), by simp⟩) (by decide +kernel)

/-- The offset dropped. -/
theorem not_CheckNameLaw_3 : ¬CheckNameLawBy (fun n _ => checkgroupname n 0) := by
  intro h
  exact absurd ((h (stand ⟨true, .str ([97, 98]), ([97, 98]), 0, none⟩ 0) 0 [49] 1 (by decide +kernel)).2.2 (.inl rfl) (by rintro ⟨c, r, h1, h2, _⟩; cases h1; revert h2; decide +kernel)) (by decide +kernel)

/-- Every name accepted. -/
theorem not_CheckNameLaw_4 : ¬CheckNameLawBy (fun _ _ => pure ()) := by
  intro h
  exact absurd ((h (stand ⟨true, .str ([97, 98]), ([97, 98]), 0, none⟩ 0) 0 [49] 1 (by decide +kernel)).2.2 (.inl rfl) (by rintro ⟨c, r, h1, h2, _⟩; cases h1; revert h2; decide +kernel)) (by decide +kernel)

/-- `ClassEscapeLaw` with another function in the place of the model's. -/
def ClassEscapeLawBy (f : Env → Str → M Tk Node) : Prop :=
  ∀ (E : Env) (t : Tk) (i c : Nat), At t i →
    obs (f E [92, c] t) = onto t (classSpec E t i c)

theorem classEscapeLawBy_self : ClassEscapeLawBy classEscape ↔ ClassEscapeLaw := Iff.rfl

/-- The character after the backslash, always. -/
theorem not_ClassEscapeLaw_1 : ¬ClassEscapeLawBy (fun _ e => pure (.literal (e.getD 1 0))) := by
  intro h
  exact absurd (congrArg tag (h {} (stand ⟨true, .str ([92, 110]), ([92, 110]), 0, none⟩ 2) 2 110 (by decide +kernel))) (by decide +kernel)

/-- `\\b` a word boundary, as outside a set. -/
theorem not_ClassEscapeLaw_2 : ¬ClassEscapeLawBy (fun E e => escape_ E e GS.init) := by
  intro h
  exact absurd (congrArg tag (h {} (stand ⟨true, .str ([92, 98]), ([92, 98]), 0, none⟩ 2) 2 98 (by decide +kernel))) (by decide +kernel)

/-- Unknown letters accepted. -/
theorem not_ClassEscapeLaw_3 : ¬ClassEscapeLawBy (fun E e t => match classEscape E e t with | (.error (.pat _ _ _), t') => (.ok (.literal (e.getD 1 0)), t') | r => r) := by
  intro h
  exact absurd (congrArg tag (h {} (stand ⟨true, .str ([92, 113]), ([92, 113]), 0, none⟩ 2) 2 113 (by decide +kernel))) (by decide +kernel)

/-- `\\u` read in bytes. -/
theorem not_ClassEscapeLaw_4 : ¬ClassEscapeLawBy (fun E e t => match classEscape E e { t with istext := true } with | (r, t') => (r, { t' with istext := t.istext })) := by
  intro h
  exact absurd (congrArg tag (h {} (stand ⟨false, .bytes ([92, 117, 48, 48, 52, 49]), ([92, 117, 48, 48, 52, 49]), 0, none⟩ 2) 2 117 (by decide +kernel))) (by decide +kernel)

/-- `EscapeLaw` with another function in the place of the model's. -/
def EscapeLawBy (f : Env → Str → GS → M Tk Node) : Prop :=
  ∀ (E : Env) (s : GS) (t : Tk) (i c : Nat), At t i →
    obs (f E [92, c] s t) = onto t (escapeSpec E s t i c)

theorem escapeLawBy_self : EscapeLawBy escape_ ↔ EscapeLaw := Iff.rfl

/-- As in a set. -/
theorem not_EscapeLaw_1 : ¬EscapeLawBy (fun E e _ => classEscape E e) := by
  intro h
  exact absurd (congrArg tag (h {} GS.init (stand ⟨true, .str ([92, 98]), ([92, 98]), 0, none⟩ 2) 2 98 (by decide +kernel))) (by decide +kernel)

/-- A reference to a group that does not exist accepted. -/
theorem not_EscapeLaw_2 : ¬EscapeLawBy (fun E e s t => match escape_ E e s t with | (.error (.pat _ _ _), t') => (.ok (.groupref (e.getD 1 0 - 48)), t') | r => r) := by
  intro h
  exact absurd (congrArg tag (h {} GS.init (stand ⟨true, .str ([92, 49]), ([92, 49]), 0, none⟩ 2) 2 49 (by decide +kernel))) (by decide +kernel)

/-- Three octal digits read as a group. -/
theorem not_EscapeLaw_3 : ¬EscapeLawBy (fun E e s t => if isDigit (e.getD 1 0) then (.ok (.groupref (e.getD 1 0 - 48)), t) else escape_ E e s t) := by
  intro h
  exact absurd (congrArg tag (h {} ⟨0, [], [none, some (1, 1)], none, []⟩ (stand ⟨true, .str ([92, 49, 48, 49]), ([92, 49, 48, 49]), 0, none⟩ 2) 2 49 (by decide +kernel))) (by decide +kernel)

/-- An open group accepted. -/
theorem not_EscapeLaw_4 : ¬EscapeLawBy (fun E e s => escape_ E e { s with groupwidths := s.groupwidths.map fun w => some (w.getD (0, 0)) }) := by
  intro h
  exact absurd (congrArg tag (h {} ⟨0, [], [none, none], none, []⟩ (stand ⟨true, .str ([92, 49]), ([92, 49]), 0, none⟩ 2) 2 49 (by decide +kernel))) (by decide +kernel)

/-- `UniqLaw` with another function in the place of the model's. -/
def UniqLawBy (f : ∀ {α : Type} [BEq α], List α → List α) : Prop :=
  ∀ (α : Type) [BEq α] [LawfulBEq α] (l : List α),
    f l = (l.zipIdx.filter fun p => !(l.take p.2).contains p.1).map (·.1) ∧
    (f l).Nodup ∧ (∀ x, x ∈ f l ↔ x ∈ l) ∧ (l.Nodup → f l = l)

theorem uniqLawBy_self : UniqLawBy (@uniq) ↔ UniqLaw := Iff.rfl

/-- The list as it is. -/
theorem not_UniqLaw_1 : ¬UniqLawBy (fun l => l) := by
  intro h
  exact absurd (h Nat [1, 1]).2.1 (by decide)

/-- The last of equal items kept. -/
theorem not_UniqLaw_2 : ¬UniqLawBy (fun l => (uniq l.reverse).reverse) := by
  intro h
  exact absurd (h Nat [1, 2, 1]).1 (by decide)

/-- In reverse order. -/
theorem not_UniqLaw_3 : ¬UniqLawBy (fun l => (uniq l).reverse) := by
  intro h
  exact absurd (h Nat [1, 2]).1 (by decide)

/-- `FixFlagsLaw` with another function in the place of the model's. -/
def FixFlagsLawBy (g : Bool → Nat → Except Exc Nat) : Prop :=
  ∀ f : Nat,
    let l := f &&& FLAG_LOCALE ≠ 0
    let a := f &&& FLAG_ASCII ≠ 0
    let u := f &&& FLAG_UNICODE ≠ 0
    (l → g true f = .error (.value (lit "cannot use LOCALE flag with a str pattern"))) ∧
    (¬l → ¬a → g true f = .ok (f ||| FLAG_UNICODE)) ∧
    (¬l → a → u → g true f = .error (.value (lit "ASCII and UNICODE flags are incompatible"))) ∧
    (¬l → a → ¬u → g true f = .ok f) ∧
    (u → g false f = .error (.value (lit "cannot use UNICODE flag with a bytes pattern"))) ∧
    (¬u → l → a → g false f = .error (.value (lit "ASCII and LOCALE flags are incompatible"))) ∧
    (¬u → ¬(l ∧ a) → g false f = .ok f)

theorem fixFlagsLawBy_self : FixFlagsLawBy fixFlags ↔ FixFlagsLaw := Iff.rfl

/-- ASCII with UNICODE accepted. -/
theorem not_FixFlagsLaw_1 : ¬FixFlagsLawBy (fun t f => if t ∧ f &&& FLAG_LOCALE = 0 then .ok (if f &&& FLAG_ASCII = 0 then f ||| FLAG_UNICODE else f) else fixFlags t f) := by
  intro h
  exact absurd ((h 288).2.2.1 (by decide) (by decide) (by decide)) (by decide +kernel)

/-- UNICODE added with ASCII. -/
theorem not_FixFlagsLaw_2 : ¬FixFlagsLawBy (fun t f => if t ∧ f = 256 then .ok 288 else fixFlags t f) := by
  intro h
  exact absurd ((h 256).2.2.2.1 (by decide) (by decide) (by decide)) (by decide +kernel)

/-- Every flag accepted for bytes. -/
theorem not_FixFlagsLaw_3 : ¬FixFlagsLawBy (fun t f => if t then fixFlags t f else .ok f) := by
  intro h
  exact absurd ((h 32).2.2.2.2.1 (by decide)) (by decide +kernel)

/-- `ParseFlagsLaw` with another function in the place of the model's. -/
def ParseFlagsLawBy (f : Str → M St (Option (Nat × Nat))) : Prop :=
  ∀ (st : St) (i c : Nat), At st.tk i → (flagBits.lookup c).isSome ∨ c = 45 →
    obs (f [c] st) =
      match flagsSpec st.tk i c with
      | .error e => .error e
      | .ok (.glob add j) =>
        .ok (none, { st with tk := stand st.tk j, gs := { st.gs with flags := st.gs.flags ||| add } })
      | .ok (.inner add del j) => .ok (some (add, del), { st with tk := stand st.tk j })

theorem parseFlagsLawBy_self : ParseFlagsLawBy parseFlags ↔ ParseFlagsLaw := Iff.rfl

/-- (0, 0) for every group with flags. -/
theorem not_ParseFlagsLaw_1 : ¬ParseFlagsLawBy (fun c s => match parseFlags c s with | (.ok (some _), s') => (.ok (some (0, 0)), s') | r => r) := by
  intro h
  exact absurd (h ⟨(stand ⟨true, .str ([105, 58]), ([105, 58]), 0, none⟩ 1), GS.init, []⟩ 1 105 (by decide +kernel) (.inl (by decide))) (by decide +kernel)

/-- Global flags not added to `state.flags`. -/
theorem not_ParseFlagsLaw_2 : ¬ParseFlagsLawBy (fun c s => match parseFlags c s with | (r, s') => (r, { s' with gs := s.gs })) := by
  intro h
  exact absurd (h ⟨(stand ⟨true, .str ([105, 41]), ([105, 41]), 0, none⟩ 1), GS.init, []⟩ 1 105 (by decide +kernel) (.inl (by decide))) (by decide +kernel)

/-- The flags after `-` turned on. -/
theorem not_ParseFlagsLaw_3 : ¬ParseFlagsLawBy (fun c s => match parseFlags c s with | (.ok (some (a, b)), s') => (.ok (some (a ||| b, 0)), s') | r => r) := by
  intro h
  exact absurd (h ⟨(stand ⟨true, .str ([45, 105, 58]), ([45, 105, 58]), 0, none⟩ 1), GS.init, []⟩ 1 45 (by decide +kernel) (.inr rfl)) (by decide +kernel)

/-- `L` accepted in a `str`. -/
theorem not_ParseFlagsLaw_4 : ¬ParseFlagsLawBy (fun c s => match parseFlags c { s with tk := { s.tk with istext := false } } with | (r, s') => (r, { s' with tk := { s'.tk with istext := s.tk.istext } })) := by
  intro h
  exact absurd (h ⟨(stand ⟨true, .str ([76, 58]), ([76, 58]), 0, none⟩ 1), GS.init, []⟩ 1 76 (by decide +kernel) (.inl (by decide))) (by decide +kernel)

/-- `TemplateLaw` with another function in the place of the model's. -/
def TemplateLawBy (f : Env → Src → Nat → List (Str × Nat) → Except Exc (List Part)) : Prop :=
  (∀ (E : Env) (src : Src) (groups : Nat) (groupindex : List (Str × Nat)), src.Bytes →
    f E src groups groupindex =
      match Tk.new src with
      | .error e => .error e
      | .ok t => (tplRun E groups groupindex t 0).map (assemble (ownType src) [])) ∧
  (∀ (E : Env) (src : Src) (groups : Nat) (groupindex : List (Str × Nat)) (r : List Part), src.Bytes →
    f E src groups groupindex = .ok r → ∀ x, .text x ∈ r →
      match src with
      | .str _ => ∃ s, x = .str s
      | _ => ∃ b, x = .bytes b ∧ ∀ c ∈ b, c < 256) ∧
  (∀ (E : Env) (groups : Nat) (groupindex : List (Str × Nat)) (t : Tk) (i j : Nat) (p : Piece),
    i < t.dec.length → tplStep E groups groupindex t i = .ok (p, j) → i < j)

theorem templateLawBy_self : TemplateLawBy parseTemplate ↔ TemplateLaw := Iff.rfl

/-- The law leaves no choice: a function that has it is `parse_template`, the types of the texts included. -/
theorem templateLawBy_unique {f : Env → Src → Nat → List (Str × Nat) → Except Exc (List Part)}
    (h : TemplateLawBy f) (E : Env) (src : Src) (groups : Nat) (groupindex : List (Str × Nat)) (hs : src.Bytes) :
    f E src groups groupindex = parseTemplate E src groups groupindex :=
  (h.1 E src groups groupindex hs).trans (templateLaw_proven.1 E src groups groupindex hs).symm

/-- Always an empty list. -/
theorem not_TemplateLaw_1 : ¬TemplateLawBy (fun _ _ _ _ => .ok []) := by
  intro h
  exact absurd (templateLawBy_unique h {} (.str [97]) 1 [] trivial) (by decide +kernel)

/-- Without the test of the group number. -/
theorem not_TemplateLaw_2 : ¬TemplateLawBy (fun E s _ gi => parseTemplate E s 99 gi) := by
  intro h
  exact absurd (templateLawBy_unique h {} (.str [92, 50]) 1 [] trivial) (by decide +kernel)

/-- Three octal digits read as a group of two and a digit. -/
theorem not_TemplateLaw_3 : ¬TemplateLawBy (fun E s g gi => if s = .str [92, 49, 48, 49] then .error (.pat (lit "invalid group reference 10") (some s) (some 1)) else parseTemplate E s g gi) := by
  intro h
  exact absurd (templateLawBy_unique h {} (.str [92, 49, 48, 49]) 1 [] trivial) (by decide +kernel)

/-- A bad escape kept as it is. -/
theorem not_TemplateLaw_4 : ¬TemplateLawBy (fun E s g gi => match parseTemplate E s g gi with | .error _ => .ok [] | r => r) := by
  intro h
  exact absurd (templateLawBy_unique h {} (.str [92, 113]) 1 [] trivial) (by decide +kernel)

/-- `str` texts whatever the template: `addliteral` without its `else` branch. -/
theorem not_TemplateLaw_5 : ¬TemplateLawBy (fun E s g gi => (parseTemplate E s g gi).map (·.map fun
    | .text x => .text (.str x.cps)
    | p => p)) := by
  intro h
  exact absurd (templateLawBy_unique h {} (.bytes [97]) 1 [] (by simp [Src.Bytes])) (by decide +kernel)

/-- Bytes texts whatever the template: `addliteral` with its `else` branch only. -/
theorem not_TemplateLaw_6 : ¬TemplateLawBy (fun E s g gi => (parseTemplate E s g gi).map (·.map fun
    | .text x => .text (.bytes x.cps)
    | p => p)) := by
  intro h
  exact absurd (templateLawBy_unique h {} (.str [97]) 1 [] trivial) (by decide +kernel)

/-- A bytes text encoded as UTF-8 and not as latin-1. -/
theorem not_TemplateLaw_7 : ¬TemplateLawBy (fun E s g gi => (parseTemplate E s g gi).map (·.map fun
    | .text (.bytes b) => .text (.bytes (b.flatMap fun c => if c < 128 then [c] else [192 + c / 64, 128 + c % 64]))
    | p => p)) := by
  intro h
  exact absurd (templateLawBy_unique h {} (.bytes [233]) 1 [] (by simp [Src.Bytes])) (by decide +kernel)

/-- The type of the last text only: the texts before a group stay `str`. -/
theorem not_TemplateLaw_8 : ¬TemplateLawBy (fun E s g gi => (parseTemplate E s g gi).map fun r =>
    (r.dropLast.map fun
      | .text x => .text (.str x.cps)
      | p => p) ++ r.getLast?.toList) := by
  intro h
  exact absurd (templateLawBy_unique h {} (.bytes [92, 49]) 1 [] (by simp [Src.Bytes])) (by decide +kernel)

/-- `ParseSeqLaw` with another function in the place of the model's. -/
def ParseSeqLawBy (f : Env → Nat → Bool → Nat → Bool → List Node → M St (List Node)) : Prop :=
  (∀ (E : Env) (verbose : Bool) (nested : Nat) (first : Bool) (sub : List Node) (s : St) (i : Nat), At s.tk i →
    seqR E verbose nested first sub s =
      seqStep E (seqR E) (bodyStep (seqR E) (subR E)) verbose nested first sub s i) ∧
  (∀ (E : Env) (verbose : Bool) (nested : Nat) (first : Bool) (sub r : List Node) (s s' : St) (i : Nat), At s.tk i →
    seqR E verbose nested first sub s = .ok (r, s') → ∃ j, i ≤ j ∧ At s'.tk j ∧ s'.tk = stand s.tk j) ∧
  (∀ (E : Env) (verbose : Bool) (nested : Nat) (first : Bool) (sub : List Node) (s : St) (i fuel : Nat), At s.tk i →
    4 * (s.tk.dec.length - i) + 1 ≤ fuel →
    obsS (f E fuel verbose nested first sub s) = seqR E verbose nested first sub s) ∧
  (∀ (E : Env) (P : SeqF) (S : SubF) (A : AltF), Steps E P S A → ∀ verbose nested first sub s i, At s.tk i →
    P verbose nested first sub s = seqR E verbose nested first sub s) ∧
  (∀ sub, unpackGroups sub = sub.flatMap fun n => match n with
    | .subpattern none 0 0 p => p
    | n => [n])

theorem parseSeqLawBy_self : ParseSeqLawBy parseSeq ↔ ParseSeqLaw := Iff.rfl

/-- Verbose mode ignored. -/
theorem not_ParseSeqLaw_1 : ¬ParseSeqLawBy (fun E F _ n b sub => parseSeq E F false n b sub) := by
  intro h
  exact absurd (congrArg tagS ((h.2.2.1 {} true 0 false [] ⟨(stand ⟨true, .str ([97, 32]), ([97, 32]), 0, none⟩ 0), GS.init, []⟩ 0 9 (by decide +kernel) (by decide +kernel)).trans (parseSeqLaw_proven.2.2.1 {} true 0 false [] ⟨(stand ⟨true, .str ([97, 32]), ([97, 32]), 0, none⟩ 0), GS.init, []⟩ 0 9 (by decide +kernel) (by decide +kernel)).symm)) (by decide +kernel)

/-- Group numbers dropped. -/
theorem not_ParseSeqLaw_2 : ¬ParseSeqLawBy (fun E F v n b sub s => match parseSeq E F v n b sub s with | (.ok p, s') => (.ok (p.map fun | .subpattern _ a d q => .subpattern none a d q | x => x), s') | r => r) := by
  intro h
  exact absurd (congrArg tagS ((h.2.2.1 {} false 0 false [] ⟨(stand ⟨true, .str ([40, 97, 41]), ([40, 97, 41]), 0, none⟩ 0), GS.init, []⟩ 0 13 (by decide +kernel) (by decide +kernel)).trans (parseSeqLaw_proven.2.2.1 {} false 0 false [] ⟨(stand ⟨true, .str ([40, 97, 41]), ([40, 97, 41]), 0, none⟩ 0), GS.init, []⟩ 0 13 (by decide +kernel) (by decide +kernel)).symm)) (by decide +kernel)

/-- `*` read as `+`. -/
theorem not_ParseSeqLaw_3 : ¬ParseSeqLawBy (fun E F v n b sub s => match parseSeq E F v n b sub s with | (.ok p, s') => (.ok (p.map fun | .repeat_ k _ m q => .repeat_ k 1 m q | x => x), s') | r => r) := by
  intro h
  exact absurd (congrArg tagS ((h.2.2.1 {} false 0 false [] ⟨(stand ⟨true, .str ([97, 42]), ([97, 42]), 0, none⟩ 0), GS.init, []⟩ 0 9 (by decide +kernel) (by decide +kernel)).trans (parseSeqLaw_proven.2.2.1 {} false 0 false [] ⟨(stand ⟨true, .str ([97, 42]), ([97, 42]), 0, none⟩ 0), GS.init, []⟩ 0 9 (by decide +kernel) (by decide +kernel)).symm)) (by decide +kernel)

/-- 'nothing to repeat' never raised. -/
theorem not_ParseSeqLaw_4 : ¬ParseSeqLawBy (fun E F v n b sub s => match parseSeq E F v n b sub s with | (.error (.pat _ _ _), s') => (.ok sub, s') | r => r) := by
  intro h
  exact absurd (congrArg tagS ((h.2.2.1 {} false 0 false [] ⟨(stand ⟨true, .str ([42]), ([42]), 0, none⟩ 0), GS.init, []⟩ 0 5 (by decide +kernel) (by decide +kernel)).trans (parseSeqLaw_proven.2.2.1 {} false 0 false [] ⟨(stand ⟨true, .str ([42]), ([42]), 0, none⟩ 0), GS.init, []⟩ 0 5 (by decide +kernel) (by decide +kernel)).symm)) (by decide +kernel)

/-- The position of an error one too far. -/
theorem not_ParseSeqLaw_5 : ¬ParseSeqLawBy (fun E F v n b sub s => match parseSeq E F v n b sub s with | (.error (.pat m p i), s') => (.error (.pat m p (i.map (· + 1))), s') | r => r) := by
  intro h
  exact absurd (congrArg tagS ((h.2.2.1 {} false 0 false [] ⟨(stand ⟨true, .str ([40, 97]), ([40, 97]), 0, none⟩ 0), GS.init, []⟩ 0 9 (by decide +kernel) (by decide +kernel)).trans (parseSeqLaw_proven.2.2.1 {} false 0 false [] ⟨(stand ⟨true, .str ([40, 97]), ([40, 97]), 0, none⟩ 0), GS.init, []⟩ 0 9 (by decide +kernel) (by decide +kernel)).symm)) (by decide +kernel)

/-- No warning. -/
theorem not_ParseSeqLaw_6 : ¬ParseSeqLawBy (fun E F v n b sub s => match parseSeq E F v n b sub s with | (r, s') => (r, { s' with log := s.log })) := by
  intro h
  exact absurd (congrArg tagS ((h.2.2.1 {} false 0 false [] ⟨(stand ⟨true, .str ([91, 91, 97, 93]), ([91, 91, 97, 93]), 0, none⟩ 0), GS.init, []⟩ 0 17 (by decide +kernel) (by decide +kernel)).trans (parseSeqLaw_proven.2.2.1 {} false 0 false [] ⟨(stand ⟨true, .str ([91, 91, 97, 93]), ([91, 91, 97, 93]), 0, none⟩ 0), GS.init, []⟩ 0 17 (by decide +kernel) (by decide +kernel)).symm)) (by decide +kernel)

/-- `ParseSubLaw` with another function in the place of the model's. -/
def ParseSubLawBy (f : Env → Nat → Bool → Nat → M St (List Node)) : Prop :=
  (∀ (E : Env) (verbose : Bool) (nested : Nat) (s : St) (i : Nat), At s.tk i →
    subR E verbose nested s = thenS (altR E verbose nested [] s) fun items s => .ok (finishSub items, s)) ∧
  (∀ (E : Env) (verbose : Bool) (nested : Nat) (items : List (List Node)) (s : St) (i : Nat), At s.tk i →
    altR E verbose nested items s = altStep (seqR E) (altR E) verbose nested items s) ∧
  (∀ one, finishSub [one] = one) ∧
  (∀ first alt rest, ∃ n, Agree first (alt :: rest) n ∧ ¬Agree first (alt :: rest) (n + 1) ∧
    finishSub (first :: alt :: rest) = first.take n ++ [restNode ((first :: alt :: rest).map (·.drop n))]) ∧
  (∀ (E : Env) (verbose : Bool) (nested : Nat) (s : St) (i fuel : Nat), At s.tk i →
    4 * (s.tk.dec.length - i) + 3 ≤ fuel → obsS (f E fuel verbose nested s) = subR E verbose nested s) ∧
  (∀ (E : Env) (P : SeqF) (S : SubF) (A : AltF), Steps E P S A → ∀ verbose nested s i, At s.tk i →
    S verbose nested s = subR E verbose nested s)

theorem parseSubLawBy_self : ParseSubLawBy parseSub ↔ ParseSubLaw := Iff.rfl

/-- A `BRANCH` of the alternatives as they are, with no common beginning taken out. -/
theorem not_ParseSubLaw_1 : ¬ParseSubLawBy (fun E F v n => do let items ← parseAlts E F v n []; pure (match items with | [one] => one | _ => [.branch items])) := by
  intro h
  exact absurd (congrArg tagS ((h.2.2.2.2.1 {} false 0 ⟨(stand ⟨true, .str ([97, 98, 124, 97]), ([97, 98, 124, 97]), 0, none⟩ 0), GS.init, []⟩ 0 19 (by decide +kernel) (by decide +kernel)).trans (parseSubLaw_proven.2.2.2.2.1 {} false 0 ⟨(stand ⟨true, .str ([97, 98, 124, 97]), ([97, 98, 124, 97]), 0, none⟩ 0), GS.init, []⟩ 0 19 (by decide +kernel) (by decide +kernel)).symm)) (by decide +kernel)

/-- Never a set. -/
theorem not_ParseSubLaw_2 : ¬ParseSubLawBy (fun E F v n s => match parseSub E F v n s with | (.ok [.in_ l], s') => (.ok [.branch (l.map fun | .literal c => [.literal c] | _ => [])], s') | r => r) := by
  intro h
  exact absurd (congrArg tagS ((h.2.2.2.2.1 {} false 0 ⟨(stand ⟨true, .str ([97, 124, 98]), ([97, 124, 98]), 0, none⟩ 0), GS.init, []⟩ 0 15 (by decide +kernel) (by decide +kernel)).trans (parseSubLaw_proven.2.2.2.2.1 {} false 0 ⟨(stand ⟨true, .str ([97, 124, 98]), ([97, 124, 98]), 0, none⟩ 0), GS.init, []⟩ 0 15 (by decide +kernel) (by decide +kernel)).symm)) (by decide +kernel)

/-- A negated set taken into a set. -/
theorem not_ParseSubLaw_3 : ¬ParseSubLawBy (fun E F v n s => match parseSub E F v n s with | (.ok [.branch [[.in_ a], [.literal c]]], s') => (.ok [.in_ (a ++ [.literal c])], s') | r => r) := by
  intro h
  exact absurd (congrArg tagS ((h.2.2.2.2.1 {} false 0 ⟨(stand ⟨true, .str ([91, 94, 97, 98, 93, 124, 99]), ([91, 94, 97, 98, 93, 124, 99]), 0, none⟩ 0), GS.init, []⟩ 0 31 (by decide +kernel) (by decide +kernel)).trans (parseSubLaw_proven.2.2.2.2.1 {} false 0 ⟨(stand ⟨true, .str ([91, 94, 97, 98, 93, 124, 99]), ([91, 94, 97, 98, 93, 124, 99]), 0, none⟩ 0), GS.init, []⟩ 0 31 (by decide +kernel) (by decide +kernel)).symm)) (by decide +kernel)

/-- Only the first alternative. -/
theorem not_ParseSubLaw_4 : ¬ParseSubLawBy (fun E F v n => do let items ← parseAlts E F v n []; pure (items.headD [])) := by
  intro h
  exact absurd (congrArg tagS ((h.2.2.2.2.1 {} false 0 ⟨(stand ⟨true, .str ([97, 124, 98]), ([97, 124, 98]), 0, none⟩ 0), GS.init, []⟩ 0 15 (by decide +kernel) (by decide +kernel)).trans (parseSubLaw_proven.2.2.2.2.1 {} false 0 ⟨(stand ⟨true, .str ([97, 124, 98]), ([97, 124, 98]), 0, none⟩ 0), GS.init, []⟩ 0 15 (by decide +kernel) (by decide +kernel)).symm)) (by decide +kernel)

/-- The top level never in verbose mode after global flags. -/
theorem not_ParseSubLaw_5 : ¬ParseSubLawBy (fun E F _ n => parseSeq E F false (n + 1) false []) := by
  intro h
  exact absurd (congrArg tagS ((h.2.2.2.2.1 {} false 0 ⟨(stand ⟨true, .str ([40, 63, 120, 41, 32]), ([40, 63, 120, 41, 32]), 0, none⟩ 0), GS.init, []⟩ 0 23 (by decide +kernel) (by decide +kernel)).trans (parseSubLaw_proven.2.2.2.2.1 {} false 0 ⟨(stand ⟨true, .str ([40, 63, 120, 41, 32]), ([40, 63, 120, 41, 32]), 0, none⟩ 0), GS.init, []⟩ 0 23 (by decide +kernel) (by decide +kernel)).symm)) (by decide +kernel)

/-- `ParseLaw` with another function in the place of the model's. -/
def ParseLawBy (f : Env → Src → Nat → Option GS → Except Exc Result × Log) : Prop :=
  (∀ (E : Env) (str : Src) (flags : Nat) (state : Option GS), f E str flags state = parseSpec E str flags state) ∧
  (∀ (E : Env), (∀ m n, E.warn m n ≠ .error .fuel) → (∀ n, E.lookup n ≠ .error .fuel) →
    ∀ str flags state, (f E str flags state).1 ≠ .error .fuel)

theorem parseLawBy_self : ParseLawBy parse ↔ ParseLaw := Iff.rfl

/-- 'unbalanced parenthesis' never raised. -/
theorem not_ParseLaw_1 : ¬ParseLawBy (fun E s fl st => match parse E s fl st with | (.error (.pat _ _ _), l) => (.ok { p := [], gs := GS.init, printed := [] }, l) | r => r) := by
  intro h
  exact absurd (congrArg tagP ((h.1 {} (.str [41]) 0 none).trans (parseLaw_proven.1 {} (.str [41]) 0 none).symm)) (by decide +kernel)

/-- The check of conditional group numbers left out. -/
theorem not_ParseLaw_2 : ¬ParseLawBy (fun E s fl st => match parse E s fl st with | (.error (.pat _ _ (some 3)), l) => (.ok { p := [], gs := GS.init, printed := [] }, l) | r => r) := by
  intro h
  exact absurd (congrArg tagP ((h.1 {} (.str [40, 63, 40, 49, 41, 97, 41]) 0 none).trans (parseLaw_proven.1 {} (.str [40, 63, 40, 49, 41, 97, 41]) 0 none).symm)) (by decide +kernel)

/-- The flags ignored. -/
theorem not_ParseLaw_3 : ¬ParseLawBy (fun E s _ st => parse E s 0 st) := by
  intro h
  exact absurd (congrArg tagP ((h.1 {} (.str [97, 32]) 64 none).trans (parseLaw_proven.1 {} (.str [97, 32]) 64 none).symm)) (by decide +kernel)

/-- Nothing printed under `re.DEBUG`. -/
theorem not_ParseLaw_4 : ¬ParseLawBy (fun E s fl st => match parse E s fl st with | (.ok r, l) => (.ok { r with printed := [] }, l) | r => r) := by
  intro h
  exact absurd (congrArg tagP ((h.1 {} (.str [97]) 128 none).trans (parseLaw_proven.1 {} (.str [97]) 128 none).symm)) (by decide +kernel)

/-- `fix_flags` left out for bytes. -/
theorem not_ParseLaw_5 : ¬ParseLawBy (fun E s fl st => match s with | .bytes b => parse E (.str b) fl st | _ => parse E s fl st) := by
  intro h
  exact absurd (congrArg tagP ((h.1 {} (.bytes [97]) 32 none).trans (parseLaw_proven.1 {} (.bytes [97]) 32 none).symm)) (by decide +kernel)

/-- The state given ignored. -/
theorem not_ParseLaw_6 : ¬ParseLawBy (fun E s fl _ => parse E s fl none) := by
  intro h
  exact absurd (congrArg tagP ((h.1 {} (.str [92, 49]) 0 (some ⟨0, [], [none, some (1, 1)], none, []⟩)).trans (parseLaw_proven.1 {} (.str [92, 49]) 0 (some ⟨0, [], [none, some (1, 1)], none, []⟩)).symm)) (by decide +kernel)

end PyLean.TextLibs.Re.Psr.Wrong
