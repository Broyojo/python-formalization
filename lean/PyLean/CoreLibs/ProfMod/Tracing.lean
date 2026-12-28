import PyLean.CoreLibs.ProfMod.Wrong2

/-! Lib/profiling/tracing/__init__.py, CPython 3.15.2 (`cProfile`): what the class adds to `_lsprof.Profiler`, whose methods are any functions of a world. -/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace PyLean.CoreLibs.ProfMod.CP
open PyLean.Binary64 PyLean.CoreLibs.PstatsMod

/-- `entry.code`: a text for a C function, else a code object; `id` is its identity. -/
inductive Code where
  | text (id : Nat) (t : Txt) | code (id : Nat) (file : Txt) (line : Int) (name : Txt)
  deriving DecidableEq, Repr
def Code.id : Code → Nat | .text i _ => i | .code i _ _ _ => i
/-- `label`, :139-143 -/
def label : Code → Func | .text _ t => ⟨tx "~", 0, t⟩ | .code _ f l n => ⟨f, l, n⟩
/-- `_lsprof.profiler_subentry` -/
structure Sub where
  code : Code
  callcount : Int
  reccallcount : Int
  totaltime : Num
  inlinetime : Num
  deriving DecidableEq, Repr
/-- `_lsprof.profiler_entry`; `calls` is None or a list. -/
structure CEntry where
  code : Code
  callcount : Int
  reccallcount : Int
  totaltime : Num
  inlinetime : Num
  calls : Option (List Sub)
  deriving DecidableEq, Repr
/-- `(nc, cc, tt, ct)` -/
abbrev Quad := Int × Int × Num × Num
/-- One subentry under the label `func`, :87-104 -/
def addSub (func : Func) (store : Dict Nat (Dict Func Quad)) (e : Sub) : Dict Nat (Dict Func Quad) :=
  match store.get e.code.id with
  | none => store
  | some callers =>
    let q : Quad := (e.callcount, e.callcount - e.reccallcount, e.inlinetime, e.totaltime)
    let q := match callers.get func with
      | some p => (q.1 + p.1, q.2.1 + p.2.1, q.2.2.1.add p.2.2.1, q.2.2.2.add p.2.2.2)
      | none => q
    store.set e.code.id (callers.set func q)
def quad (q : Quad) : Caller := .prof q.1 q.2.1 q.2.2.1 q.2.2.2
/-- The tuple of a function with its dict of callers -/
def finish (store : Dict Nat (Dict Func Quad)) (p : Int × Int × Num × Num × Nat) : Entry := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, ((store.get p.2.2.2.2).getD []).map fun q => (q.1, quad q.2)⟩
/-- `snapshot_stats`, :71-104; the dicts of callers are in a store, by the identity of the code. -/
def snapshot (entries : List CEntry) : Stats :=
  let r := entries.foldl (fun (r : Dict Func (Int × Int × Num × Num × Nat) × Dict Nat (Dict Func Quad)) e =>
    (r.1.set (label e.code) (e.callcount - e.reccallcount, e.callcount, e.inlinetime, e.totaltime, e.code.id), r.2.set e.code.id [])) ([], [])
  let store := entries.foldl (fun store e => match e.calls with
    | none => store
    | some l => l.foldl (addSub (label e.code)) store) r.2
  r.1.map fun p => (p.1, finish store p.2)

/-! ### The law of the snapshot -/

/-- The subentries for the code `i` in the entries with the label `g`, in order -/
def under (entries : List CEntry) (i : Nat) (g : Func) : List Sub := entries.flatMap fun e => if label e.code = g then (e.calls.getD []).filter fun s => decide (s.code.id = i) else []
/-- The labels that have a subentry for the code `i`, in the order in which they come up -/
def over (entries : List CEntry) (i : Nat) : List Func := (entries.flatMap fun e => ((e.calls.getD []).filter fun s => decide (s.code.id = i)).map fun _ => label e.code).foldl addTo []
/-- The numbers of subentries together: each next one plus what is there -/
def together : List Sub → Option Quad
  | [] => none
  | s :: l => some (l.foldl (fun q s => (s.callcount + q.1, s.callcount - s.reccallcount + q.2.1, s.inlinetime.add q.2.2.1, s.totaltime.add q.2.2.2)) (s.callcount, s.callcount - s.reccallcount, s.inlinetime, s.totaltime))
/-- The functions are the labels in the order in which they come up. The entry of a label is that of the last code with it: its numbers, and as callers the labels with a subentry for this very code, with the numbers of all their subentries together. A subentry for a code without an entry is passed over. `getstats` gives each code once. -/
def SnapshotLaw (f : List CEntry → Stats) : Prop := ∀ entries : List CEntry, (entries.map (·.code.id)).Nodup →
  (f entries).keys = (entries.map fun e => label e.code).foldl addTo [] ∧
  ∀ a e b, entries = a ++ e :: b → (∀ e' ∈ b, label e'.code ≠ label e.code) → ∃ x, (f entries).get (label e.code) = some x ∧
    x.cc = e.callcount - e.reccallcount ∧ x.nc = e.callcount ∧ x.tt = e.inlinetime ∧ x.ct = e.totaltime ∧ x.callers.keys = over entries e.code.id ∧
    ∀ g, x.callers.get g = (together (under entries e.code.id g)).map fun q => .prof q.1 q.2.1 q.2.2.1 q.2.2.2

/-- All subentries with the label of their entry -/
def flat (entries : List CEntry) : List (Func × Sub) := entries.flatMap fun e => (e.calls.getD []).map fun s => (label e.code, s)
theorem second_loop (entries : List CEntry) (st : Dict Nat (Dict Func Quad)) : entries.foldl (fun store e => match e.calls with | none => store | some l => l.foldl (addSub (label e.code)) store) st =
    (flat entries).foldl (fun st p => addSub p.1 st p.2) st := by
  induction entries generalizing st with
  | nil => rfl
  | cons e l ih =>
    rw [List.foldl_cons, ih, show flat (e :: l) = (e.calls.getD []).map (fun s => (label e.code, s)) ++ flat l from List.flatMap_cons .., List.foldl_append]
    congr 1
    rcases e.calls with _ | c
    · rfl
    · simp [List.foldl_map]
/-- What `addSub` does to one dict of callers -/
def upd (d : Dict Func Quad) (p : Func × Sub) : Dict Func Quad :=
  d.set p.1 (match d.get p.1 with
    | some q => (p.2.callcount + q.1, p.2.callcount - p.2.reccallcount + q.2.1, p.2.inlinetime.add q.2.2.1, p.2.totaltime.add q.2.2.2)
    | none => (p.2.callcount, p.2.callcount - p.2.reccallcount, p.2.inlinetime, p.2.totaltime))
theorem addSub_get (g st s i) : (addSub g st s).get i = if s.code.id = i then (st.get i).map fun d => upd d (g, s) else st.get i := by
  unfold addSub
  by_cases h : s.code.id = i
  · subst h
    rw [if_pos rfl]
    rcases h1 : st.get s.code.id with _ | d <;> dsimp only
    · exact h1
    · rw [get_set, if_pos rfl]; unfold upd; dsimp only [Option.map]
  · rw [if_neg h]
    rcases h1 : st.get s.code.id with _ | d <;> dsimp only
    rw [get_set, if_neg h]
theorem store_get (l : List (Func × Sub)) (st i) : (l.foldl (fun st p => addSub p.1 st p.2) st).get i = (st.get i).map fun d => (l.filter fun p => decide (p.2.code.id = i)).foldl upd d := by
  induction l generalizing st with
  | nil => simp
  | cons p l ih =>
    rw [List.foldl_cons, ih, addSub_get]
    by_cases h : p.2.code.id = i
    · rw [if_pos h, List.filter_cons, if_pos (by simpa using h)]; rcases st.get i with _ | d <;> rfl
    · rw [if_neg h, List.filter_cons, if_neg (by simpa using h)]
theorem upd_keys (l : List (Func × Sub)) (d : Dict Func Quad) : (l.foldl upd d).keys = (l.map (·.1)).foldl addTo d.keys := by
  induction l generalizing d with
  | nil => rfl
  | cons p l ih => rw [List.foldl_cons, ih, List.map_cons, List.foldl_cons]; unfold upd; rw [keys_set]
/-- `together`, after some numbers -/
def join (q : Option Quad) (l : List Sub) : Option Quad := match q with
  | none => together l
  | some q => some (l.foldl (fun q s => (s.callcount + q.1, s.callcount - s.reccallcount + q.2.1, s.inlinetime.add q.2.2.1, s.totaltime.add q.2.2.2)) q)
theorem upd_get (l : List (Func × Sub)) (d : Dict Func Quad) (g) : (l.foldl upd d).get g = join (d.get g) ((l.filter fun p => decide (p.1 = g)).map (·.2)) := by
  induction l generalizing d with
  | nil => cases h : d.get g <;> simp [join, together, h]
  | cons p l ih =>
    rw [List.foldl_cons, ih]
    unfold upd; rw [get_set]
    by_cases h : p.1 = g
    · subst h
      rw [if_pos rfl, List.filter_cons, if_pos (by simp)]
      cases d.get p.1 <;> rfl
    · rw [if_neg h, List.filter_cons, if_neg (by simpa using h)]
theorem first_loop (entries : List CEntry) (r : Dict Func (Int × Int × Num × Num × Nat) × Dict Nat (Dict Func Quad)) :
    entries.foldl (fun r e => (r.1.set (label e.code) (e.callcount - e.reccallcount, e.callcount, e.inlinetime, e.totaltime, e.code.id), r.2.set e.code.id [])) r =
    (entries.foldl (fun d e => Dict.set d (label e.code) (e.callcount - e.reccallcount, e.callcount, e.inlinetime, e.totaltime, e.code.id)) r.1, entries.foldl (fun d e => Dict.set d e.code.id []) r.2) := by
  induction entries generalizing r with
  | nil => rfl
  | cons e l ih => rw [List.foldl_cons, ih]; rfl
theorem fold_keys {α K V : Type} [DecidableEq K] (k : α → K) (v : α → V) (l : List α) (d : Dict K V) : (l.foldl (fun d e => Dict.set d (k e) (v e)) d).keys = (l.map k).foldl addTo d.keys := by
  induction l generalizing d with
  | nil => rfl
  | cons a l ih => rw [List.foldl_cons, ih, keys_set]; rfl
theorem fold_other {α K V : Type} [DecidableEq K] (k : α → K) (v : α → V) (l : List α) (d : Dict K V) (a : K) (h : ∀ e ∈ l, k e ≠ a) : (l.foldl (fun d e => Dict.set d (k e) (v e)) d).get a = d.get a := by
  induction l generalizing d with
  | nil => rfl
  | cons x l ih => rw [List.foldl_cons, ih _ fun e he => h e (by simp [he]), get_set, if_neg (h x (by simp))]
theorem fold_last {α K V : Type} [DecidableEq K] (k : α → K) (v : α → V) (a : List α) (e : α) (b : List α) (d : Dict K V) (h : ∀ x ∈ b, k x ≠ k e) : ((a ++ e :: b).foldl (fun d e => Dict.set d (k e) (v e)) d).get (k e) = some (v e) := by
  rw [List.foldl_append, List.foldl_cons, fold_other _ _ _ _ _ h, get_set, if_pos rfl]
theorem fold_const {α K V : Type} [DecidableEq K] (k : α → K) (c : V) (l : List α) (d : Dict K V) (a : K) (h : a ∈ l.map k) : (l.foldl (fun d e => Dict.set d (k e) c) d).get a = some c := by
  induction l generalizing d with
  | nil => cases h
  | cons x l ih =>
    rw [List.foldl_cons]
    by_cases h1 : a ∈ l.map k
    · exact ih _ h1
    · rw [List.map_cons, List.mem_cons] at h
      rw [fold_other k (fun _ => c) l _ a (fun e he h2 => h1 (List.mem_map.2 ⟨e, he, h2⟩)), get_set, if_pos (h.resolve_right h1).symm]
theorem flat_under (entries i g) : ((((flat entries).filter fun p => decide (p.2.code.id = i)).filter fun p => decide (p.1 = g)).map (·.2)) = under entries i g := by
  unfold flat under
  induction entries with
  | nil => rfl
  | cons e l ih =>
    rw [List.flatMap_cons, List.flatMap_cons, List.filter_append, List.filter_append, List.map_append, ih]
    congr 1
    generalize e.calls.getD [] = c
    induction c with
    | nil => simp
    | cons s c ih' =>
      by_cases h1 : s.code.id = i <;> by_cases h2 : label e.code = g <;> simp_all
theorem flat_over (entries i) : (((flat entries).filter fun p => decide (p.2.code.id = i)).map (·.1)) = entries.flatMap fun e => ((e.calls.getD []).filter fun s => decide (s.code.id = i)).map fun _ => label e.code := by
  unfold flat
  induction entries with
  | nil => rfl
  | cons e l ih =>
    rw [List.flatMap_cons, List.flatMap_cons, List.filter_append, List.map_append, ih]
    congr 1
    generalize e.calls.getD [] = c
    induction c with
    | nil => rfl
    | cons s c ih' => by_cases h1 : s.code.id = i <;> simp_all
theorem snapshot_law : SnapshotLaw snapshot := by
  intro entries hn
  unfold snapshot; dsimp only
  rw [first_loop, second_loop]
  refine ⟨?_, fun a e b he hb => ?_⟩
  · rw [keys_map]; exact fold_keys ..
  · rw [get_map]
    have h1 := fold_last (fun e : CEntry => label e.code) (fun e => (e.callcount - e.reccallcount, e.callcount, e.inlinetime, e.totaltime, e.code.id)) a e b [] hb
    rw [← he] at h1
    rw [h1]
    refine ⟨_, rfl, rfl, rfl, rfl, rfl, ?_⟩
    have h2 := fold_const (fun e : CEntry => e.code.id) ([] : Dict Func Quad) entries [] e.code.id (List.mem_map.2 ⟨e, by rw [he]; simp, rfl⟩)
    unfold finish; dsimp only
    rw [store_get, h2]; dsimp only [Option.map, Option.getD]
    refine ⟨?_, fun g => ?_⟩
    · rw [keys_map, upd_keys, flat_over]; rfl
    · rw [get_map, upd_get, flat_under]; rfl

/-! ### The methods -/

/-- `enable()`, `disable()`, `getstats()`; the program; and pstats -/
structure World (ω : Type) where
  ps : PstatsMod.World ω
  enable : ω → Option Exc × ω
  disable : ω → Option Exc × ω
  getstats : ω → R (List CEntry) × ω
  exec : Txt → Nat → Nat → Option Stats → ω → R Unit × (Option Stats × ω)
  call : Nat → List Ref → List (Txt × Ref) → Option Stats → ω → R Ref × (Option Stats × ω)
  main : Nat
/-- The attribute `stats`, missing at first -/
abbrev Obj := Option Stats
variable {ω : Type} (W : World ω)
def raised {α : Type} (x : Option Exc) (a : α) : R α := match x with | some e => .error e | none => .ok a
/-- `create_stats`, :67-69, with the reading of `snapshot_stats`: `self.stats` is only set when `getstats` has answered. -/
def snapshotStats (s : Obj) (w : ω) : R Unit × (Obj × ω) := match W.getstats w with
  | (.error e, w) => (.error e, (s, w))
  | (.ok l, w) => (.ok (), (some (snapshot l), w))
def createStats (s : Obj) (w : ω) : R Unit × (Obj × ω) := match W.disable w with
  | (some e, w) => (.error e, (s, w))
  | (none, w) => snapshotStats W s w
abbrev holder : Holder Obj ω := ⟨W.ps, createStats W, id, fun _ st => some st⟩
/-- `print_stats`, :55-59, and `dump_stats`, :61-65 -/
def printStats (X : Outside) (sort : SortArg) (s : Obj) (w : ω) : R Unit × (Obj × ω) := printG (holder W) X sort s w
/-- `print_stats()`: the sort is -1. -/
def printPlain (X : Outside) (s : Obj) (w : ω) : R Unit × (Obj × ω) := printStats W X (.one (.int false (-1))) s w
def dumpStats (file : Txt) (s : Obj) (w : ω) : R Unit × (Obj × ω) := dumpG (holder W) file s w
/-- `enable`; `m`; `disable` in any case -/
def enabled {α : Type} (m : Obj → ω → R α × (Obj × ω)) (s : Obj) (w : ω) : R α × (Obj × ω) := match W.enable w with
  | (some e, w) => (.error e, (s, w))
  | (none, w) =>
    let r := m s w
    match W.disable r.2.2 with
    | (some e, w) => (.error e, (r.2.1, w))
    | (none, w) => (r.1, (r.2.1, w))
/-- `runctx`, :114-120, which returns the object itself; `run`, :109-112; `runcall`, :123-128 -/
def runctx (cmd : Txt) (g l : Nat) (s : Obj) (w : ω) : R Ref × (Obj × ω) := let r := enabled W (W.exec cmd g l) s w; (r.1.map fun _ => .self, r.2)
def run (cmd : Txt) := runctx W cmd W.main W.main
def runcall (f : Nat) (args : List Ref) (kw : List (Txt × Ref)) := enabled W (W.call f args kw)
/-- `__enter__`, :130-132, which returns the object itself, and `__exit__`, :134-135, which returns None -/
def enter (s : Obj) (w : ω) : R Ref × (Obj × ω) := match W.enable w with | (some e, w) => (.error e, (s, w)) | (none, w) => (.ok .self, (s, w))
def exit (_args : List Ref) (s : Obj) (w : ω) : R Ref × (Obj × ω) := match W.disable w with | (some e, w) => (.error e, (s, w)) | (none, w) => (.ok .none, (s, w))

/-- `enable`, `m`, `disable`, also after an exception of `m`; one of `disable` wins, and one of `enable` ends it at once. -/
inductive Under {α : Type} (m : Obj → ω → R α × (Obj × ω)) (s : Obj) (w : ω) : R α → Obj → ω → Prop
  | noStart (e v) : W.enable w = (some e, v) → Under m s w (.error e) s v
  | ran (v r s' u x) : W.enable w = (none, v) → m s v = (r, (s', u)) → W.disable u = (none, x) → Under m s w r s' x
  | noEnd (v r s' u e x) : W.enable w = (none, v) → m s v = (r, (s', u)) → W.disable u = (some e, x) → Under m s w (.error e) s' x
theorem under_way {α : Type} (m : Obj → ω → R α × (Obj × ω)) (s w) : Under W m s w (enabled W m s w).1 (enabled W m s w).2.1 (enabled W m s w).2.2 := by
  unfold enabled
  rcases h1 : W.enable w with ⟨_ | e, v⟩ <;> dsimp only
  · rcases h2 : m s v with ⟨r, s', u⟩; dsimp only
    rcases h3 : W.disable u with ⟨_ | e, x⟩ <;> dsimp only
    · exact .ran _ _ _ _ _ h1 h2 h3
    · exact .noEnd _ _ _ _ _ _ h1 h2 h3
  · exact .noStart _ _ h1
theorem under_eq {α : Type} {m : Obj → ω → R α × (Obj × ω)} {s w r s' v} (h : Under W m s w r s' v) : enabled W m s w = (r, (s', v)) := by
  unfold enabled
  cases h with
  | noStart e _ h => rw [h]
  | ran v _ _ u _ h h1 h2 => rw [h]; dsimp only; rw [h1]; dsimp only; rw [h2]
  | noEnd v r _ u e _ h h1 h2 => rw [h]; dsimp only; rw [h1]; dsimp only; rw [h2]
/-- `snapshot_stats`: the stats of what `getstats` gives, or no change; `create_stats`: `disable` first. -/
inductive SnapWay (s : Obj) (w : ω) : R Unit → Obj → ω → Prop
  | noStats (e v) : W.getstats w = (.error e, v) → SnapWay s w (.error e) s v
  | made (l v) : W.getstats w = (.ok l, v) → SnapWay s w (.ok ()) (some (snapshot l)) v
inductive CreateWay (s : Obj) (w : ω) : R Unit → Obj → ω → Prop
  | noEnd (e v) : W.disable w = (some e, v) → CreateWay s w (.error e) s v
  | made (v r s' u) : W.disable w = (none, v) → SnapWay W s v r s' u → CreateWay s w r s' u
theorem snap_way (s w) : SnapWay W s w (snapshotStats W s w).1 (snapshotStats W s w).2.1 (snapshotStats W s w).2.2 := by
  unfold snapshotStats
  rcases h : W.getstats w with ⟨e | l, v⟩ <;> dsimp only
  · exact .noStats _ _ h
  · exact .made _ _ h
theorem snap_eq {s w r s' v} (h : SnapWay W s w r s' v) : snapshotStats W s w = (r, (s', v)) := by unfold snapshotStats; cases h with | noStats e _ h => rw [h] | made l _ h => rw [h]
theorem create_way (s w) : CreateWay W s w (createStats W s w).1 (createStats W s w).2.1 (createStats W s w).2.2 := by
  unfold createStats
  rcases h : W.disable w with ⟨_ | e, v⟩ <;> dsimp only
  · exact .made _ _ _ _ h (snap_way ..)
  · exact .noEnd _ _ h
theorem create_eq {s w r s' v} (h : CreateWay W s w r s' v) : createStats W s w = (r, (s', v)) := by unfold createStats; cases h with | noEnd e _ h => rw [h] | made v _ _ _ h h1 => rw [h]; exact snap_eq W h1
theorem makes (s : Obj) : Makes (holder W) (CreateWay W) s where
  way w := create_way W s w
  eq h := create_eq W h
  has h := by cases h with | made v _ _ _ _ h => cases h with | made l _ h => exact ⟨_, rfl⟩
def LabelLaw (f : Code → Func) : Prop := (∀ i t, f (.text i t) = ⟨tx "~", 0, t⟩) ∧ ∀ i a l n, f (.code i a l n) = ⟨a, l, n⟩
def SnapStatsLaw (f : ∀ {ω : Type}, World ω → Obj → ω → R Unit × (Obj × ω)) : Prop := ∀ (ω : Type) (W : World ω) s w, SnapWay W s w (f W s w).1 (f W s w).2.1 (f W s w).2.2
def CreateLaw (f : ∀ {ω : Type}, World ω → Obj → ω → R Unit × (Obj × ω)) : Prop := ∀ (ω : Type) (W : World ω) s w, CreateWay W s w (f W s w).1 (f W s w).2.1 (f W s w).2.2
def ReportLaw (f : ∀ {ω : Type}, World ω → Outside → SortArg → Obj → ω → R Unit × (Obj × ω)) : Prop := ∀ (ω : Type) (W : World ω) X sort s w, ReportWay (holder W) (CreateWay W) X sort s w (f W X sort s w).1 (f W X sort s w).2.1 (f W X sort s w).2.2
def DumpStatsLaw (f : ∀ {ω : Type}, World ω → Txt → Obj → ω → R Unit × (Obj × ω)) : Prop := ∀ (ω : Type) (W : World ω) file s w, DumpWay (holder W) (CreateWay W) file s w (f W file s w).1 (f W file s w).2.1 (f W file s w).2.2
/-- The program runs between `enable` and `disable`, and the answer is the profiler itself. -/
def Ran (cmd : Txt) (g l : Nat) (s : Obj) (w : ω) (x : R Ref) (s' : Obj) (v : ω) : Prop := ∃ r, Under W (W.exec cmd g l) s w r s' v ∧ x = r.map fun _ => .self
def RunctxLaw (f : ∀ {ω : Type}, World ω → Txt → Nat → Nat → Obj → ω → R Ref × (Obj × ω)) : Prop := ∀ (ω : Type) (W : World ω) cmd g l s w, Ran W cmd g l s w (f W cmd g l s w).1 (f W cmd g l s w).2.1 (f W cmd g l s w).2.2
def RunLaw (f : ∀ {ω : Type}, World ω → Txt → Obj → ω → R Ref × (Obj × ω)) : Prop := ∀ (ω : Type) (W : World ω) cmd s w, Ran W cmd W.main W.main s w (f W cmd s w).1 (f W cmd s w).2.1 (f W cmd s w).2.2
/-- The function is called with all arguments, and its answer comes back. -/
def RuncallLaw (f : ∀ {ω : Type}, World ω → Nat → List Ref → List (Txt × Ref) → Obj → ω → R Ref × (Obj × ω)) : Prop := ∀ (ω : Type) (W : World ω) n args kw s w,
  Under W (W.call n args kw) s w (f W n args kw s w).1 (f W n args kw s w).2.1 (f W n args kw s w).2.2
/-- One call of the base class, whose exception goes out; the object is as before. `__enter__` gives the object itself. `__exit__` gives None, which is false, so that `with` does not drop an exception; it does not look at its arguments. -/
def OnceLaw (enter : ∀ {ω : Type}, World ω → Obj → ω → R Ref × (Obj × ω)) (exit : ∀ {ω : Type}, World ω → List Ref → Obj → ω → R Ref × (Obj × ω)) : Prop := ∀ (ω : Type) (W : World ω) args s w v, (∀ e, W.enable w = (some e, v) → enter W s w = (.error e, (s, v))) ∧ (W.enable w = (none, v) → enter W s w = (.ok .self, (s, v))) ∧
  (∀ e, W.disable w = (some e, v) → exit W args s w = (.error e, (s, v))) ∧ (W.disable w = (none, v) → exit W args s w = (.ok .none, (s, v)))
theorem label_law : LabelLaw label := ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩
theorem snapStats_law : SnapStatsLaw @snapshotStats := fun ω W s w => snap_way W s w
theorem create_law : CreateLaw @createStats := fun ω W s w => create_way W s w
theorem report_law : ReportLaw @printStats := fun ω W X sort s w => report_way (makes W s) X sort w
theorem dump_law : DumpStatsLaw @dumpStats := fun ω W file s w => dump_way (makes W s) file w
theorem runctx_law : RunctxLaw @runctx := fun ω W cmd g l s w => ⟨_, under_way W _ s w, rfl⟩
theorem run_law : RunLaw @run := fun ω W cmd s w => ⟨_, under_way W _ s w, rfl⟩
theorem runcall_law : RuncallLaw @runcall := fun ω W n args kw s w => under_way W _ s w
theorem once_law : OnceLaw @enter @exit := fun ω W args s w v => ⟨fun e h => by unfold enter; rw [h], fun h => by unfold enter; rw [h], fun e h => by unfold exit; rw [h], fun h => by unfold exit; rw [h]⟩
theorem ran_eq {ω : Type} {W : World ω} {cmd g l s w x s' v} (h : Ran W cmd g l s w x s' v) : runctx W cmd g l s w = (x, (s', v)) := by
  obtain ⟨r, h, rfl⟩ := h; unfold runctx; rw [under_eq W h]

/-! ### What is lost -/

/-- The stats have all calls that the entries have. -/
def KeepsCalls : Prop := ∀ l : List CEntry, (l.map (·.code.id)).Nodup → ((snapshot l).map (·.2.nc)).sum = (l.map (·.callcount)).sum
theorem keepsCalls_refuted : ¬KeepsCalls := fun h => absurd (h [⟨.code 1 (tx "a") 3 (tx "<lambda>"), 1, 0, .i 0, .i 0, none⟩, ⟨.code 2 (tx "a") 3 (tx "<lambda>"), 2, 0, .i 0, .i 0, none⟩] (by decide)) (by decide)
/-- It holds if no two codes have one label. -/
def KeepsCallsIf : Prop := ∀ l : List CEntry, (l.map fun e => label e.code).Nodup → ((snapshot l).map (·.2.nc)).sum = (l.map (·.callcount)).sum
theorem keepsCallsIf_proven : KeepsCallsIf := by
  intro l h
  unfold snapshot; dsimp only
  rw [first_loop]; dsimp only
  have : l.foldl (fun d e => Dict.set d (label e.code) (e.callcount - e.reccallcount, e.callcount, e.inlinetime, e.totaltime, e.code.id)) ([] : Dict Func (Int × Int × Num × Num × Nat)) =
      l.map fun e => (label e.code, (e.callcount - e.reccallcount, e.callcount, e.inlinetime, e.totaltime, e.code.id)) := by
    have := copy_eq (d := l.map fun e => (label e.code, (e.callcount - e.reccallcount, e.callcount, e.inlinetime, e.totaltime, e.code.id))) (by simpa [Dict.keys, Function.comp_def] using h)
    rw [List.foldl_map] at this; exact this
  rw [this]; simp [Function.comp_def, finish]

/-! ### Wrong functions -/

theorem snapshot_one {f} (h : SnapshotLaw f) {l : List CEntry} (hn : (l.map (·.code.id)).Nodup) {a e b} (he : l = a ++ e :: b) (hb : ∀ e' ∈ b, label e'.code ≠ label e.code) :
    ((f l).get (label e.code)).map (fun x => (x.cc, x.nc, x.tt, x.ct, x.callers.keys)) = ((snapshot l).get (label e.code)).map (fun x => (x.cc, x.nc, x.tt, x.ct, x.callers.keys)) ∧
    ∀ g, ((f l).get (label e.code)).bind (fun x => x.callers.get g) = ((snapshot l).get (label e.code)).bind (fun x => x.callers.get g) := by
  obtain ⟨x, h1, h2, h3, h4, h5, h6, h7⟩ := (h l hn).2 a e b he hb
  obtain ⟨y, g1, g2, g3, g4, g5, g6, g7⟩ := (snapshot_law l hn).2 a e b he hb
  rw [h1, g1]
  exact ⟨by simp only [Option.map]; rw [h2, h3, h4, h5, h6, g2, g3, g4, g5, g6], fun g => by simp only [Option.bind]; rw [h7, g7]⟩
def cf : Code := .code 1 (tx "a") 1 (tx "f")
def cg : Code := .code 2 (tx "a") 1 (tx "f")
def ch : Code := .text 3 (tx "len")
/-- Two functions with the label of `f` call `len`, 3 and 4 times; `len` calls one that has no entry. -/
def ex : List CEntry := [⟨cf, 5, 2, .i 9, .i 4, some [⟨ch, 3, 1, .i 2, .i 1⟩]⟩, ⟨cg, 7, 0, .i 8, .i 6, some [⟨ch, 4, 0, .i 5, .i 3⟩]⟩, ⟨ch, 7, 1, .i 7, .i 4, some [⟨.text 9 [], 1, 0, .i 1, .i 1⟩]⟩]
/-- `nc` and `cc` exchanged; no sum over functions with one label; the totals for the own times -/
def wSs1 (l : List CEntry) : Stats := (snapshot l).map fun p => (p.1, { p.2 with nc := p.2.cc, cc := p.2.nc })
def wSs2 (l : List CEntry) : Stats := (snapshot l).map fun p => (p.1, { p.2 with callers := p.2.callers.map fun q => (q.1, match ((l.flatMap fun e => if label e.code = q.1 then (e.calls.getD []).filter fun s => decide (label s.code = p.1) else []).getLast?) with
  | some s => .prof s.callcount (s.callcount - s.reccallcount) s.inlinetime s.totaltime | none => q.2) })
def wSs3 (l : List CEntry) : Stats := (snapshot l).map fun p => (p.1, { p.2 with tt := p.2.ct })
/-- The first function with a label is kept. -/
def wSs4 (l : List CEntry) : Stats := snapshot l.reverse
theorem wSs1_no : ¬SnapshotLaw wSs1 := fun h => absurd (snapshot_one h (l := ex) (by decide) (a := ex.take 2) (e := ex[2]) (b := []) rfl (by decide)).1 (by decide +kernel)
theorem wSs2_no : ¬SnapshotLaw wSs2 := fun h => absurd ((snapshot_one h (l := ex) (by decide) (a := ex.take 2) (e := ex[2]) (b := []) rfl (by decide)).2 (label cf)) (by decide +kernel)
theorem wSs3_no : ¬SnapshotLaw wSs3 := fun h => absurd (snapshot_one h (l := ex) (by decide) (a := ex.take 2) (e := ex[2]) (b := []) rfl (by decide)).1 (by decide +kernel)
theorem wSs4_no : ¬SnapshotLaw wSs4 := fun h => absurd (snapshot_one h (l := ex) (by decide) (a := ex.take 1) (e := ex[1]) (b := ex.drop 2) rfl (by decide)).1 (by decide +kernel)
def wLb1 (c : Code) : Func := match c with | .text _ t => ⟨[], 0, t⟩ | c => label c
def wLb2 (c : Code) : Func := match c with | .code _ a _ n => ⟨a, 0, n⟩ | c => label c
def wLb3 (c : Code) : Func := match c with | .text _ t => ⟨tx "~", 0, tx "<" ++ t ++ tx ">"⟩ | c => label c
theorem wLb1_no : ¬LabelLaw wLb1 := fun h => absurd (h.1 0 []) (by decide)
theorem wLb2_no : ¬LabelLaw wLb2 := fun h => absurd (h.2 0 [] 1 []) (by decide)
theorem wLb3_no : ¬LabelLaw wLb3 := fun h => absurd (h.1 0 []) (by decide)

def WT : World Log where
  ps := { LW with opens := fun t wb w => (if t = [] then .error (.ext 1) else .ok 0, w ++ [tx "open"]), dump := fun _ s w => (.ok (), w ++ s.keys.map stdString) }
  enable w := (none, w ++ [tx "on"])
  disable w := (none, w ++ [tx "off"])
  getstats w := (.ok ex, w ++ [tx "get"])
  exec c g l s w := (if c.head? = some 120 then .error (.ext 5) else .ok (), (s, w ++ [c ++ dec g ++ dec l]))
  call n args kw s w := (if n = 0 then .error (.ext 5) else .ok (.obj (n + 1)), (s, w ++ [tx "call" ++ dec args.length ++ dec kw.length]))
  main := 7
/-- One whose `getstats` raises, and one whose `enable` does -/
def WG : World Log := { WT with getstats := fun w => (.error (.ext 3), w) }
def WE : World Log := { WT with enable := fun w => (some (.ext 3), w) }
section
variable {ω : Type} (W : World ω)
def wSp1 (s : Obj) (w : ω) : R Unit × (Obj × ω) := match W.getstats w with | (.error e, w) => (.error e, (some [], w)) | (.ok l, w) => (.ok (), (some (snapshot l), w))
def wSp2 (s : Obj) (w : ω) : R Unit × (Obj × ω) := ((snapshotStats W s w).1, (s, (snapshotStats W s w).2.2))
def wSp3 (s : Obj) (w : ω) : R Unit × (Obj × ω) := match W.getstats w with | (.error e, w) => (.error e, (s, w)) | (.ok l, w) => (.ok (), (some (s.getD [] ++ snapshot l), w))
def wCt1 (s : Obj) (w : ω) : R Unit × (Obj × ω) := snapshotStats W s w
def wCt2 (s : Obj) (w : ω) : R Unit × (Obj × ω) := match snapshotStats W s w with | (.ok _, (s, w)) => (raised (W.disable w).1 (), (s, (W.disable w).2)) | r => r
def wCt3 (s : Obj) (w : ω) : R Unit × (Obj × ω) := match s with | some st => (.ok (), (some st, w)) | none => createStats W s w
def wRp1 (X : Outside) (sort : SortArg) (s : Obj) (w : ω) : R Unit × (Obj × ω) := printStats W X (.tuple []) s w
def wRp2 (X : Outside) (sort : SortArg) (s : Obj) (w : ω) : R Unit × (Obj × ω) := let r := printStats W X sort s w; (r.1, ((createStats W s w).2.1, r.2.2))
/-- Stats that are there are not made again. -/
def wRp3 (X : Outside) (sort : SortArg) (s : Obj) (w : ω) : R Unit × (Obj × ω) := match s with | some _ => printG { holder W with create := fun s w => (.ok (), (s, w)) } X sort s w | none => printStats W X sort s w
def wDp1 (file : Txt) (s : Obj) (w : ω) : R Unit × (Obj × ω) := match createStats W s w with | (.error e, r) => (.error e, r) | (.ok _, (s, w)) => withFile (liftG (holder W)) file true (fun f s => (liftG (holder W)).dump f (s.1.getD []) s) (s, w)
def wDp2 (file : Txt) (s : Obj) (w : ω) : R Unit × (Obj × ω) := withFile (liftG (holder W)) file true (fun f s => (liftG (holder W)).dump f (s.1.getD []) s) (s, w)
def wDp3 (file : Txt) (s : Obj) (w : ω) : R Unit × (Obj × ω) := match (liftG (holder W)).opens file true (s, w) with
  | (.ok f, s) => (match bodyG (holder W) f s with | (.error e, s) => (.error e, s) | (.ok _, s) => (match (liftG (holder W)).close f s with | (none, s) => (.ok (), s) | (some e, s) => (.error e, s)))
  | (.error e, s) => (.error e, s)
/-- Not disabled after an exception; disabled though `enable` failed; not disabled at all -/
def wUn (k : Nat) {α : Type} (m : Obj → ω → R α × (Obj × ω)) (s : Obj) (w : ω) : R α × (Obj × ω) := match W.enable w, k with
  | (some e, w), 1 => (.error e, (s, (W.disable w).2))
  | (some e, w), _ => (.error e, (s, w))
  | (none, w), k => match m s w, k with
    | (.error e, r), 0 => (.error e, r)
    | r, 2 => r
    | (r, (s, w)), _ => match W.disable w with | (some e, w) => (.error e, (s, w)) | (none, w) => (r, (s, w))
end
theorem wSp1_no : ¬SnapStatsLaw @wSp1 := fun h => absurd (snap_eq WG (h _ WG none [])) (by decide +kernel)
theorem wSp2_no : ¬SnapStatsLaw @wSp2 := fun h => absurd (snap_eq WT (h _ WT none [])) (by decide +kernel)
theorem wSp3_no : ¬SnapStatsLaw @wSp3 := fun h => absurd (snap_eq WT (h _ WT (some (snapshot ex)) [])) (by decide +kernel)
theorem wCt1_no : ¬CreateLaw @wCt1 := fun h => absurd (create_eq WT (h _ WT none [])) (by decide +kernel)
theorem wCt2_no : ¬CreateLaw @wCt2 := fun h => absurd (create_eq WT (h _ WT none [])) (by decide +kernel)
theorem wCt3_no : ¬CreateLaw @wCt3 := fun h => absurd (create_eq WT (h _ WT (some []) [])) (by decide +kernel)
theorem report_one {f} (h : ReportLaw @f) (W : World Log) (X sort s w) : f W X sort s w = printStats W X sort s w := (report_eq (makes W s) (h _ W X sort s w)).symm
theorem wRp1_no : ¬ReportLaw @wRp1 := fun h => absurd (congrArg Prod.fst (report_one h WT X0 (.one (.text (tx "bad"))) none [])) (by decide +kernel)
theorem wRp2_no : ¬ReportLaw @wRp2 := fun h => absurd (congrArg (fun r => r.2.1) (report_one h WT X0 (.one (.text (tx "bad"))) none [])) (by decide +kernel)
theorem wRp3_no : ¬ReportLaw @wRp3 := fun h => absurd (congrArg (fun r => r.2.2) (report_one h WT X0 (.one (.text (tx "bad"))) (some []) [])) (by decide +kernel)
theorem wDp1_no : ¬DumpStatsLaw @wDp1 := fun h => absurd (dump_eq (makes WT none) (h _ WT [] none [])) (by decide +kernel)
theorem wDp2_no : ¬DumpStatsLaw @wDp2 := fun h => absurd (dump_eq (makes WT none) (h _ WT (tx "a") none [])) (by decide +kernel)
theorem wDp3_no : ¬DumpStatsLaw @wDp3 := fun h => absurd (dump_eq (makes WG none) (h _ WG (tx "a") none [])) (by decide +kernel)
def wEx {ω : Type} (W : World ω) (k : Nat) (cmd : Txt) (g l : Nat) (s : Obj) (w : ω) : R Ref × (Obj × ω) := let r := wUn W k (W.exec cmd g l) s w; (r.1.map fun _ => .self, r.2)
theorem wRn0_no : ¬RunctxLaw (fun W cmd g l => wEx W 0 cmd g l) ∧ ¬RunLaw (fun W cmd => wEx W 0 cmd W.main W.main) ∧ ¬RuncallLaw (fun W n a k => wUn W 0 (W.call n a k)) :=
  ⟨fun h => absurd (ran_eq (h _ WT (tx "x") 1 2 none [])) (by decide +kernel), fun h => absurd (ran_eq (h _ WT (tx "x") none [])) (by decide +kernel), fun h => absurd (under_eq WT (h _ WT 0 [] [] none [])) (by decide +kernel)⟩
theorem wRn1_no : ¬RunctxLaw (fun W cmd g l => wEx W 1 cmd g l) ∧ ¬RunLaw (fun W cmd => wEx W 1 cmd W.main W.main) ∧ ¬RuncallLaw (fun W n a k => wUn W 1 (W.call n a k)) :=
  ⟨fun h => absurd (ran_eq (h _ WE (tx "x") 1 2 none [])) (by decide +kernel), fun h => absurd (ran_eq (h _ WE (tx "x") none [])) (by decide +kernel), fun h => absurd (under_eq WE (h _ WE 0 [] [] none [])) (by decide +kernel)⟩
theorem wRn2_no : ¬RunctxLaw (fun W cmd g l => wEx W 2 cmd g l) ∧ ¬RunLaw (fun W cmd => wEx W 2 cmd W.main W.main) ∧ ¬RuncallLaw (fun W n a k => wUn W 2 (W.call n a k)) :=
  ⟨fun h => absurd (ran_eq (h _ WT (tx "a") 1 2 none [])) (by decide +kernel), fun h => absurd (ran_eq (h _ WT (tx "a") none [])) (by decide +kernel), fun h => absurd (under_eq WT (h _ WT 1 [] [] none [])) (by decide +kernel)⟩
/-- `runctx` and `run` without a `return` -/
def wNo {ω : Type} (W : World ω) (cmd : Txt) (g l : Nat) (s : Obj) (w : ω) : R Ref × (Obj × ω) := ((runctx W cmd g l s w).1.map fun _ => .none, (runctx W cmd g l s w).2)
theorem wRn3_no : ¬RunctxLaw @wNo ∧ ¬RunLaw (fun W cmd => wNo W cmd W.main W.main) :=
  ⟨fun h => absurd (ran_eq (h _ WT (tx "a") 1 2 none [])) (by decide +kernel), fun h => absurd (ran_eq (h _ WT (tx "a") none [])) (by decide +kernel)⟩
/-- `func(*args)`, `func()`, and an answer that is dropped -/
theorem wRn4_no : ¬RuncallLaw (fun W n a _ => runcall W n a []) ∧ ¬RuncallLaw (fun W n _ _ => runcall W n [] []) ∧ ¬RuncallLaw (fun W n a k s w => ((runcall W n a k s w).1.map fun _ => .none, (runcall W n a k s w).2)) :=
  ⟨fun h => absurd (under_eq WT (h _ WT 1 [.none] [(tx "x", .self)] none [])) (by decide +kernel), fun h => absurd (under_eq WT (h _ WT 1 [.none] [] none [])) (by decide +kernel),
   fun h => absurd (under_eq WT (h _ WT 1 [] [] none [])) (by decide +kernel)⟩
/-- `__enter__` that disables, that does nothing, and that forgets to return the object -/
theorem wOn_no : ¬OnceLaw (fun W s w => ((exit W [] s w).1.map fun _ => .self, (exit W [] s w).2)) @exit ∧ ¬OnceLaw (fun _ s w => (.ok .self, (s, w))) @exit ∧ ¬OnceLaw (fun W s w => ((enter W s w).1.map fun _ => .none, (enter W s w).2)) @exit :=
  ⟨fun h => absurd ((h _ WT [] none [] _).2.1 rfl) (by decide +kernel), fun h => absurd ((h _ WT [] none [] _).2.1 rfl) (by decide +kernel), fun h => absurd ((h _ WT [] none [] _).2.1 rfl) (by decide +kernel)⟩
/-- `__exit__` that drops the exception of `disable`, that drops the exception of the block with a true answer, and that disables only after an exception -/
theorem wOf_no : ¬OnceLaw @enter (fun W _ s w => (.ok .none, (s, (W.disable w).2))) ∧ ¬OnceLaw @enter (fun W a s w => ((exit W a s w).1.map fun _ => .obj 1, (exit W a s w).2)) ∧
    ¬OnceLaw @enter (fun W a s w => if a = [] ∨ a.head? = some .none then (.ok .none, (s, w)) else exit W a s w) :=
  ⟨fun h => absurd ((h _ { WT with disable := fun w => (some (.ext 3), w) } [] none [] _).2.2.1 _ rfl) (by decide +kernel), fun h => absurd ((h _ WT [] none [] _).2.2.2 rfl) (by decide +kernel),
   fun h => absurd ((h _ WT [.none, .none, .none] none [] _).2.2.2 rfl) (by decide +kernel)⟩
end PyLean.CoreLibs.ProfMod.CP
