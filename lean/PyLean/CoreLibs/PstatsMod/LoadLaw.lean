import PyLean.CoreLibs.PstatsMod.Load
import PyLean.CoreLibs.PstatsMod.Unique

/-! Lib/pstats.py: the ways out of loading, adding and dumping, each with its calls in order. Every relation is a function (`_eq`), so a law fixes the outcome and the world. -/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace PyLean.CoreLibs.PstatsMod
open PyLean.Binary64
variable {ω : Type} (W : World ω)

/-- `with open(t, mode) as f: op(f)`: the file is closed after `op`, whether it raised or not; an exception of `close` takes the place of the outcome. -/
inductive With {α : Type} (t : Txt) (wb : Bool) (op : Nat → ω → R α × ω) : ω → R α → ω → Prop
  | noOpen (w e v) : W.opens t wb w = (.error e, v) → With t wb op w (.error e) v
  | ran (w f v r u x) : W.opens t wb w = (.ok f, v) → op f v = (r, u) → W.close f u = (none, x) → With t wb op w r x
  | noClose (w f v r u e x) : W.opens t wb w = (.ok f, v) → op f v = (r, u) → W.close f u = (some e, x) → With t wb op w (.error e) x
theorem with_law {α : Type} (t wb) (op : Nat → ω → R α × ω) (w) : With W t wb op w (withFile W t wb op w).1 (withFile W t wb op w).2 := by
  unfold withFile
  rcases h1 : W.opens t wb w with ⟨e | f, v⟩
  · exact .noOpen _ _ _ h1
  · dsimp only
    rcases h2 : op f v with ⟨r, u⟩
    dsimp only
    rcases h3 : W.close f u with ⟨_ | e, x⟩
    · exact .ran _ _ _ _ _ _ h1 h2 h3
    · exact .noClose _ _ _ _ _ _ _ h1 h2 h3
theorem with_eq {α : Type} {t wb} {op : Nat → ω → R α × ω} {w r v} (h : With W t wb op w r v) : withFile W t wb op w = (r, v) := by
  unfold withFile; cases h with
  | noOpen e _ h => rw [h]
  | ran f v _ u _ h1 h2 h3 => rw [h1]; dsimp only; rw [h2]; dsimp only; rw [h3]
  | noClose f v r u e _ h1 h2 h3 => rw [h1]; dsimp only; rw [h2]; dsimp only; rw [h3]

/-- The name for a report: the time of the file, four spaces, the name; only the name if there is no time -/
def named (d : Option Txt) (t : Txt) : Txt := match d with | some s => s ++ tx "    " ++ t | none => t
def Marked (raw : Raw) : Prop := ∃ e, RawItem.marker e ∈ raw
def cannot (c : Bool) (what : Txt) : Exc := .typeError (tx "Cannot create or construct a " ++ W.reprCls c ++ tx " object from " ++ what)
/-- `load_stats` on an object with the class, `stats` and `files` of `s`: the outcome, and the three afterwards. -/
inductive LoadWay (s : Loaded) : Arg → ω → R Unit → Loaded → ω → Prop
  | none (w) : LoadWay s .none w (.ok ()) (s.1, [], s.2.2) w
  | noFile (t w e v) : With W t false W.load w (.error e) v → LoadWay s (.file t) w (.error e) s v
  /-- A file: its marker is taken out and makes the object a SampledStats. -/
  | file (t w raw v d u c) : With W t false W.load w (.ok raw) v → W.stamp t v = (d, u) → (c = true ↔ s.1 = true ∨ Marked raw) → (raw.filter fun i => !i.isMarker) ≠ [] →
      LoadWay s (.file t) w (.ok ()) (c, raw.filter fun i => !i.isMarker, [named d t]) u
  | empty (t w raw v d u c) : With W t false W.load w (.ok raw) v → W.stamp t v = (d, u) → (c = true ↔ s.1 = true ∨ Marked raw) → (raw.filter fun i => !i.isMarker) = [] →
      LoadWay s (.file t) w (.error (cannot W c (W.repr (named d t)))) (c, [], [named d t]) u
  /-- A profile object: `create_stats()`, its `stats` as they are, empty or not, and an empty dict left there -/
  | noCreate (p w e v) : W.create p w = (some e, v) → LoadWay s (.profile p) w (.error e) s v
  | noGet (p w v e u) : W.create p w = (.none, v) → W.getStats p v = (.error e, u) → LoadWay s (.profile p) w (.error e) s u
  | noClear (p w v raw u e x) : W.create p w = (.none, v) → W.getStats p v = (.ok raw, u) → W.clear p u = (some e, x) → LoadWay s (.profile p) w (.error e) (s.1, raw, s.2.2) x
  | profile (p w v raw u x) : W.create p w = (.none, v) → W.getStats p v = (.ok raw, u) → W.clear p u = (.none, x) → LoadWay s (.profile p) w (.ok ()) (s.1, raw, s.2.2) x
  /-- Any other object: refused if there is no table; an object with one keeps it. -/
  | other (i w) : s.2.1 = [] → LoadWay s (.other i) w (.error (cannot W s.1 (W.reprObj i))) s w
  | kept (i w) : s.2.1 ≠ [] → LoadWay s (.other i) w (.ok ()) s w
theorem marked_iff (raw : Raw) : raw.any RawItem.isMarker = true ↔ Marked raw := by
  rw [List.any_eq_true]; constructor
  · rintro ⟨x, h, hx⟩; cases x with
    | marker e => exact ⟨e, h⟩
    | _ => cases hx
  · rintro ⟨e, h⟩; exact ⟨_, h, rfl⟩
theorem unmarked (raw : Raw) : (if raw.any RawItem.isMarker = true then raw.filter fun i => !i.isMarker else raw) = raw.filter fun i => !i.isMarker := by
  split
  · rfl
  · rename_i h; symm; rw [List.filter_eq_self]; intro a ha
    simp only [List.any_eq_true, not_exists, not_and] at h; simpa using h a ha
theorem cls_iff (raw : Raw) (s : Bool) : (if raw.any RawItem.isMarker = true then true else s) = true ↔ s = true ∨ Marked raw := by
  rw [← marked_iff]; cases raw.any RawItem.isMarker <;> cases s <;> simp
theorem load_law (s a w) : LoadWay W s a w (loadStats W s a w).1 (loadStats W s a w).2.1 (loadStats W s a w).2.2 := by
  cases a with
  | none => exact .none _
  | other i =>
    unfold loadStats; dsimp only
    by_cases h : s.2.1 = []
    · rw [if_pos (by rw [h]; rfl)]; exact .other _ _ h
    · rw [if_neg (by simpa using h)]; exact .kept _ _ h
  | file t =>
    unfold loadStats; dsimp only
    have hw := with_law W t false W.load w
    rcases h : withFile W t false W.load w with ⟨e | raw, v⟩ <;> rw [h] at hw <;> dsimp only at hw ⊢
    · exact .noFile _ _ _ _ hw
    · rcases hd : W.stamp t v with ⟨d, u⟩
      dsimp only
      rw [unmarked]
      by_cases he : (raw.filter fun i => !i.isMarker) = []
      · rw [if_pos (by rw [he]; rfl)]
        have := LoadWay.empty (W := W) _ _ _ _ _ _ _ hw hd (cls_iff raw s.1) he
        rw [he]; exact this
      · rw [if_neg (by simpa [List.isEmpty_iff] using he)]
        exact .file _ _ _ _ _ _ _ hw hd (cls_iff raw s.1) he
  | profile p =>
    unfold loadStats; dsimp only
    rcases h1 : W.create p w with ⟨_ | e, v⟩ <;> dsimp only
    · rcases h2 : W.getStats p v with ⟨e | raw, u⟩ <;> dsimp only
      · exact .noGet _ _ _ _ _ h1 h2
      · rcases h3 : W.clear p u with ⟨_ | e, x⟩ <;> dsimp only
        · exact .profile _ _ _ _ _ _ h1 h2 h3
        · exact .noClear _ _ _ _ _ _ _ h1 h2 h3
    · exact .noCreate _ _ _ _ h1
theorem load_eq {s a w r s' v} (h : LoadWay W s a w r s' v) : loadStats W s a w = (r, (s', v)) := by
  cases h with
  | none => rfl
  | other _ _ h => unfold loadStats; dsimp only; rw [if_pos (by rw [h]; rfl)]; rfl
  | kept _ _ h => unfold loadStats; dsimp only; rw [if_neg (by simpa using h)]
  | noFile t _ e _ h => unfold loadStats; dsimp only; rw [with_eq W h]
  | file t _ raw u d _ c h h1 h2 h3 =>
    unfold loadStats; dsimp only; rw [with_eq W h]; dsimp only
    rw [h1, unmarked, if_neg (by simpa [List.isEmpty_iff] using h3), Bool.eq_iff_iff.2 (h2.trans (cls_iff raw s.1).symm)]; rfl
  | empty t _ raw u d _ c h h1 h2 h3 =>
    unfold loadStats; dsimp only; rw [with_eq W h]; dsimp only
    rw [h1, unmarked, h3, Bool.eq_iff_iff.2 (h2.trans (cls_iff raw s.1).symm)]; rfl
  | noCreate p _ e _ h => unfold loadStats; dsimp only; rw [h]
  | noGet p _ v e _ h h1 => unfold loadStats; dsimp only; rw [h]; dsimp only; rw [h1]
  | noClear p _ v raw u e _ h h1 h2 => unfold loadStats; dsimp only; rw [h]; dsimp only; rw [h1]; dsimp only; rw [h2]
  | profile p _ v raw u _ h h1 h2 => unfold loadStats; dsimp only; rw [h]; dsimp only; rw [h1]; dsimp only; rw [h2]

/-- After `load_stats`: the object with the totals of `get_top_level_stats`. At the first item that is no entry, or that has a line of more than 4300 digits, two texts go to the stream, and its exception goes out (or that of the stream). `ty` is the `sort_type` that the object has. -/
inductive FinishWay (st : Nat) (ty : Option Txt) (c : Bool) (files : List Txt) : Raw → ω → R Obj → ω → Prop
  | good (l : Stats) (w o) : topLevelStats { sampled := c, stats := l, files := files, sortType := ty } = (o, .ok ()) → FinishWay st ty c files (l.map fun p => .entry p.1 p.2) w (.ok o) w
  | long (l : Stats) (p : Func × Entry) (rest w y v) : (∀ q ∈ l, ¬Long q.1.line) → Long p.1.line → Sent (W.write st) [tx "Invalid timing data " ++ files.getLast?.getD [], nl] w y v →
      FinishWay st ty c files ((l.map fun p => .entry p.1 p.2) ++ .entry p.1 p.2 :: rest) w (outcome y (.error tooLong)) v
  | bad (l : Stats) (x e rest w y v) : (∀ q ∈ l, ¬Long q.1.line) → (x = .marker e ∨ x = .bad e) → Sent (W.write st) [tx "Invalid timing data " ++ files.getLast?.getD [], nl] w y v →
      FinishWay st ty c files ((l.map fun p => .entry p.1 p.2) ++ x :: rest) w (outcome y (.error e)) v
theorem entries_split (raw : Raw) : (∃ l : Stats, raw = l.map (fun p => .entry p.1 p.2) ∧ entries' raw = (l, none)) ∨
    ∃ (l : Stats) (x : RawItem) (e : Exc) (rest : Raw), raw = (l.map fun p => .entry p.1 p.2) ++ x :: rest ∧ (x = .marker e ∨ x = .bad e) ∧ entries' raw = (l, some e) := by
  induction raw with
  | nil => exact .inl ⟨[], rfl, rfl⟩
  | cons i raw ih =>
    cases i with
    | entry f e =>
      rcases ih with ⟨l, rfl, h⟩ | ⟨l, x, e', rest, rfl, h1, h⟩
      · exact .inl ⟨(f, e) :: l, rfl, by simp only [entries', h]⟩
      · exact .inr ⟨(f, e) :: l, x, e', rest, rfl, h1, by simp only [List.map_cons, List.cons_append, entries', h]⟩
    | marker e => exact .inr ⟨[], _, e, raw, rfl, .inl rfl, rfl⟩
    | bad e => exact .inr ⟨[], _, e, raw, rfl, .inr rfl, rfl⟩
theorem entries_good (l : Stats) : entries' (l.map fun p => .entry p.1 p.2) = (l, none) := by induction l with | nil => rfl | cons p l ih => simp only [List.map_cons, entries', ih]
theorem entries_bad (l : Stats) (x e rest) (h : x = RawItem.marker e ∨ x = .bad e) : entries' ((l.map fun p => .entry p.1 p.2) ++ x :: rest) = (l, some e) := by
  induction l with
  | nil => rcases h with rfl | rfl <;> rfl
  | cons p l ih => simp only [List.map_cons, List.cons_append, entries', ih]
theorem wrs_sent {σ : Type} {S : Stream σ} {l : List Txt} {o : Obj} {u x v} (h : Sent S l u x v) : wrs S l (o, u) = (outcome x (.ok ()), (o, v)) := by
  obtain ⟨y, w, h1, h2⟩ := does_wrs (W := S) (o := o) l u
  obtain ⟨rfl, rfl⟩ := sent_fun h h1; exact h2
theorem top_fine (o : Obj) (h : ∀ q ∈ o.stats, ¬Long q.1.line) : ∃ o', topLevelStats o = (o', .ok ()) := ⟨_, Prod.ext rfl ((top_law o).1 h).1⟩
theorem top_stops (o : Obj) (h : ∃ q ∈ o.stats, Long q.1.line) : ∃ o', topLevelStats o = (o', .error tooLong) := by
  have : ∀ l : Stats, (∃ q ∈ l, Long q.1.line) → ∃ a p b, l = a ++ p :: b ∧ (∀ q ∈ a, ¬Long q.1.line) ∧ Long p.1.line := by
    intro l; induction l with
    | nil => rintro ⟨q, h, _⟩; cases h
    | cons p l ih =>
      rintro ⟨q, hq, h⟩
      by_cases hp : Long p.1.line
      · exact ⟨[], p, l, rfl, by simp, hp⟩
      · rcases List.mem_cons.1 hq with rfl | hq
        · exact absurd h hp
        · obtain ⟨a, x, b, rfl, h1, h2⟩ := ih ⟨q, hq, h⟩
          exact ⟨p :: a, x, b, rfl, by intro q hq; rcases List.mem_cons.1 hq with rfl | hq; exact hp; exact h1 q hq, h2⟩
  obtain ⟨a, p, b, h1, h2, h3⟩ := this _ h
  exact ⟨_, Prod.ext rfl ((top_law o).2 a p b h1 h2 h3).1⟩
theorem entries_mid (l : Stats) (p : Func × Entry) (rest : Raw) : ∃ s x, entries' ((l.map fun p => .entry p.1 p.2) ++ .entry p.1 p.2 :: rest) = (l ++ p :: s, x) := by
  induction l with
  | nil => exact ⟨_, _, rfl⟩
  | cons q l ih => obtain ⟨s, x, h⟩ := ih; exact ⟨s, x, by simp only [List.map_cons, List.cons_append, entries', h]⟩
theorem finish_eq {st ty c files raw w r v} (h : FinishWay W st ty c files raw w r v) : finish W st ty (c, raw, files) w = (r, v) := by
  cases h with
  | good l _ o h => unfold finish; dsimp only; rw [entries_good]; dsimp only; rw [h]
  | long l p rest _ y _ h0 h1 h2 =>
    obtain ⟨s, x, he⟩ := entries_mid l p rest
    obtain ⟨o, ho⟩ := top_stops { sampled := c, stats := l ++ p :: s, files := files, sortType := ty } ⟨p, by simp, h1⟩
    unfold finish; dsimp only; rw [he]; dsimp only; rw [ho]; dsimp only
    rw [show piece [tx "Invalid timing data " ++ files.getLast?.getD []] = [tx "Invalid timing data " ++ files.getLast?.getD [], nl] from rfl, wrs_sent h2]
    cases y <;> rfl
  | bad l x e rest _ y _ h0 h1 h2 =>
    obtain ⟨o, ho⟩ := top_fine { sampled := c, stats := l, files := files, sortType := ty } h0
    unfold finish; dsimp only; rw [entries_bad l x e rest h1]; dsimp only; rw [ho]; dsimp only
    rw [show piece [tx "Invalid timing data " ++ files.getLast?.getD []] = [tx "Invalid timing data " ++ files.getLast?.getD [], nl] from rfl, wrs_sent h2]
    cases y <;> rfl
theorem split_long (l : Stats) : (∀ q ∈ l, ¬Long q.1.line) ∨ ∃ a p b, l = a ++ p :: b ∧ (∀ q ∈ a, ¬Long q.1.line) ∧ Long p.1.line := by
  induction l with
  | nil => exact .inl (by simp)
  | cons p l ih =>
    by_cases hp : Long p.1.line
    · exact .inr ⟨[], p, l, rfl, by simp, hp⟩
    · rcases ih with h | ⟨a, x, b, rfl, h1, h2⟩
      · exact .inl (by intro q hq; rcases List.mem_cons.1 hq with rfl | hq; exact hp; exact h q hq)
      · exact .inr ⟨p :: a, x, b, rfl, by intro q hq; rcases List.mem_cons.1 hq with rfl | hq; exact hp; exact h1 q hq, h2⟩
theorem finish_way (st ty c files raw w) : FinishWay W st ty c files raw w (finish W st ty (c, raw, files) w).1 (finish W st ty (c, raw, files) w).2 := by
  obtain ⟨y, v, h2⟩ := sent_total (W.write st) [tx "Invalid timing data " ++ files.getLast?.getD [], nl] w
  rcases entries_split raw with ⟨l, rfl, h⟩ | ⟨l, x, e, rest, rfl, h1, h⟩ <;> rcases split_long l with hl | ⟨a, p, b, rfl, h3, h4⟩
  · obtain ⟨o, ho⟩ := top_fine { sampled := c, stats := l, files := files, sortType := ty } hl
    have := FinishWay.good (W := W) (st := st) l w o ho; rw [finish_eq W this]; exact this
  · have := FinishWay.long (W := W) (st := st) (ty := ty) (c := c) (files := files) a p (b.map fun p => .entry p.1 p.2) w y v h3 h4 h2
    rw [show (a ++ p :: b).map (fun p : Func × Entry => RawItem.entry p.1 p.2) = (a.map fun p => .entry p.1 p.2) ++ .entry p.1 p.2 :: b.map fun p => .entry p.1 p.2 by simp, finish_eq W this]; exact this
  · have := FinishWay.bad (W := W) (st := st) (ty := ty) (c := c) (files := files) l x e rest w y v hl h1 h2; rw [finish_eq W this]; exact this
  · have := FinishWay.long (W := W) (st := st) (ty := ty) (c := c) (files := files) a p ((b.map fun p => .entry p.1 p.2) ++ x :: rest) w y v h3 h4 h2
    rw [show (a ++ p :: b).map (fun p : Func × Entry => RawItem.entry p.1 p.2) ++ x :: rest = (a.map fun p => .entry p.1 p.2) ++ .entry p.1 p.2 :: ((b.map fun p => .entry p.1 p.2) ++ x :: rest) by simp, finish_eq W this]; exact this
/-- `init` of an object of the class `s` with the `sort_type` `ty`; nothing else of it is still there. -/
inductive InitWay (s : Bool) (ty : Option Txt) (st : Nat) (a : Arg) (w : ω) : R Obj → ω → Prop
  | noLoad (e s' v) : LoadWay W (s, [], []) a w (.error e) s' v → InitWay s ty st a w (.error e) v
  | loaded (c raw files v r u) : LoadWay W (s, [], []) a w (.ok ()) (c, raw, files) v → FinishWay W st ty c files raw v r u → InitWay s ty st a w r u
theorem init_eq {s ty st a w r v} (h : InitWay W s ty st a w r v) : init W s ty st a w = (r, v) := by
  cases h with
  | noLoad e _ _ h => unfold init; rw [load_eq W h]
  | loaded c raw files u r _ h h1 => unfold init; rw [load_eq W h]; exact finish_eq W h1
theorem init_law (s ty st a w) : InitWay W s ty st a w (init W s ty st a w).1 (init W s ty st a w).2 := by
  have h := load_law W (s, [], []) a w
  unfold init
  rcases hl : loadStats W (s, [], []) a w with ⟨e | _, ⟨c, raw, files⟩, v⟩ <;> rw [hl] at h <;> dsimp only at h ⊢
  · exact .noLoad _ _ _ h
  · exact .loaded _ _ _ _ _ _ h (finish_way W st ty c files raw v)

/-- The items one after another, the last one first (the list here is turned round already): an object of the same class is added; for anything else a new `Stats` is made of it (which an object of the other class cannot be), and added. An exception ends it, with what was added before. -/
inductive AddWay : Obj → List (Option Item) → ω → R Unit → Obj → ω → Prop
  | nil (o w) : AddWay o [] w (.ok ()) o w
  /-- the object itself: it has what the items behind it have added -/
  | self (o l w o' r o'' v) : addOne o o = (o', .ok ()) → AddWay o' l w r o'' v → AddWay o (none :: l) w r o'' v
  | selfStop (o l w o' e) : addOne o o = (o', .error e) → AddWay o (none :: l) w (.error e) o' w
  | same (o p i l w o' r o'' v) : p.sampled = o.sampled → addOne o p = (o', .ok ()) → AddWay o' l w r o'' v → AddWay o (some (.stats p i) :: l) w r o'' v
  | sameStop (o p i l w o' e) : p.sampled = o.sampled → addOne o p = (o', .error e) → AddWay o (some (.stats p i) :: l) w (.error e) o' w
  | made (o i l w p u o' r o'' v) : (∀ p n, i = .stats p n → p.sampled ≠ o.sampled) → InitWay W false none 0 i.asArg w (.ok p) u → addOne o p = (o', .ok ()) → AddWay o' l u r o'' v → AddWay o (some i :: l) w r o'' v
  | madeStop (o i l w p u o' e) : (∀ p n, i = .stats p n → p.sampled ≠ o.sampled) → InitWay W false none 0 i.asArg w (.ok p) u → addOne o p = (o', .error e) → AddWay o (some i :: l) w (.error e) o' u
  | noItem (o i l w e u) : (∀ p n, i = .stats p n → p.sampled ≠ o.sampled) → InitWay W false none 0 i.asArg w (.error e) u → AddWay o (some i :: l) w (.error e) o u
def itemObj (o : Obj) (i : Item) (w : ω) : R Obj × ω := match i with
  | .stats p id => if p.sampled = o.sampled then (.ok p, w) else init W false none 0 (.other id) w
  | .arg a => init W false none 0 a w
theorem itemObj_other {o : Obj} {i : Item} (h : ∀ p n, i = .stats p n → p.sampled ≠ o.sampled) (w : ω) : itemObj W o i w = init W false none 0 i.asArg w := by
  cases i with
  | arg a => rfl
  | stats p n => exact if_neg (h p n rfl)
theorem addLoop_cons (o : Obj) (i : Item) (l : List (Option Item)) (w : ω) : addLoop' W o (some i :: l) w = match itemObj W o i w with
    | (.error e, w) => (.error e, (o, w))
    | (.ok p, w) => match addOne o p with
      | (o, .error e) => (.error e, (o, w))
      | (o, .ok _) => addLoop' W o l w := by
  cases i <;> simp only [addLoop', itemObj] <;> rfl
theorem addLoop_self (o : Obj) (l : List (Option Item)) (w : ω) : addLoop' W o (none :: l) w = match addOne o o with
    | (o, .error e) => (.error e, (o, w))
    | (o, .ok _) => addLoop' W o l w := by
  simp only [addLoop'] <;> rfl
theorem addLoop_way (l : List (Option Item)) : ∀ (o : Obj) (w : ω), AddWay W o l w (addLoop' W o l w).1 (addLoop' W o l w).2.1 (addLoop' W o l w).2.2 := by
  induction l with
  | nil => exact fun o w => .nil _ _
  | cons i l ih =>
    intro o w
    cases i with
    | none =>
      rw [addLoop_self]
      rcases h : addOne o o with ⟨o', e | u⟩ <;> dsimp only
      · exact .selfStop _ _ _ _ _ h
      · exact .self _ _ _ _ _ _ _ h (ih _ _)
    | some i =>
    rw [addLoop_cons]
    by_cases c : ∃ p n, i = .stats p n ∧ p.sampled = o.sampled
    · obtain ⟨p, n, rfl, hp⟩ := c
      rw [show itemObj W o (.stats p n) w = (.ok p, w) from if_pos hp]; dsimp only
      rcases h : addOne o p with ⟨o', e | u⟩ <;> dsimp only
      · exact .sameStop _ _ _ _ _ _ _ hp h
      · exact .same _ _ _ _ _ _ _ _ _ hp h (ih _ _)
    · have c' : ∀ p n, i = .stats p n → p.sampled ≠ o.sampled := fun p n h h' => c ⟨p, n, h, h'⟩
      rw [itemObj_other W c']
      have hi := init_law W false none 0 i.asArg w
      rcases h : init W false none 0 i.asArg w with ⟨e | p, u⟩ <;> rw [h] at hi <;> dsimp only at hi ⊢
      · exact .noItem _ _ _ _ _ _ c' hi
      · rcases h1 : addOne o p with ⟨o', e | u⟩ <;> dsimp only
        · exact .madeStop _ _ _ _ _ _ _ _ c' hi h1
        · exact .made _ _ _ _ _ _ _ _ _ _ c' hi h1 (ih _ _)
theorem addLoop_way_eq {o l w r o' v} (h : AddWay W o l w r o' v) : addLoop' W o l w = (r, (o', v)) := by
  induction h with
  | nil => rfl
  | self o l w o' r o'' v h _ ih => rw [addLoop_self, h]; exact ih
  | selfStop o l w o' e h => rw [addLoop_self, h]
  | same o p i l w o' r o'' v h h1 _ ih => rw [addLoop_cons, show itemObj W o (.stats p i) w = (.ok p, w) from if_pos h]; dsimp only; rw [h1]; exact ih
  | sameStop o p i l w o' e h h1 => rw [addLoop_cons, show itemObj W o (.stats p i) w = (.ok p, w) from if_pos h]; dsimp only; rw [h1]
  | made o i l w p u o' r o'' v h h1 h2 _ ih => rw [addLoop_cons, itemObj_other W h, init_eq W h1]; dsimp only; rw [h2]; exact ih
  | madeStop o i l w p u o' e h h1 h2 => rw [addLoop_cons, itemObj_other W h, init_eq W h1]; dsimp only; rw [h2]
  | noItem o i l w e u h h1 => rw [addLoop_cons, itemObj_other W h, init_eq W h1]

/-- The stream of the object: the one given if it is true, else `sys.stdout` -/
def StreamIs (s : Option (Nat × Bool)) (n : Nat) : Prop := s = some (n, true) ∨ ((∀ i, s ≠ some (i, true)) ∧ n = 0)
def firstArg : List Item → Arg | [] => .none | a :: _ => a.asArg
/-- `Stats(*args, stream=s)`: the first argument is loaded, and the others are added, from the last to the second. -/
inductive NewWay (c : Bool) (args : List Item) (s : Option (Nat × Bool)) (w : ω) : R (Obj × Nat) → ω → Prop
  | noInit (n e v) : StreamIs s n → InitWay W c none n (firstArg args) w (.error e) v → NewWay c args s w (.error e) v
  | noAdd (n o v e o' u) : StreamIs s n → InitWay W c none n (firstArg args) w (.ok o) v → AddWay W o (args.tail.map some).reverse v (.error e) o' u → NewWay c args s w (.error e) u
  | new (n o v o' u) : StreamIs s n → InitWay W c none n (firstArg args) w (.ok o) v → AddWay W o (args.tail.map some).reverse v (.ok ()) o' u → NewWay c args s w (.ok (o', n)) u
theorem stream_is (s : Option (Nat × Bool)) : StreamIs s (streamOf s) := by
  unfold streamOf
  rcases s with _ | ⟨i, _ | _⟩
  · exact .inr ⟨by simp, rfl⟩
  · exact .inr ⟨by simp, rfl⟩
  · exact .inl rfl
theorem stream_fun {s n m} (h : StreamIs s n) (h' : StreamIs s m) : n = m := by
  rcases h with rfl | ⟨h, rfl⟩ <;> rcases h' with h' | ⟨h', rfl⟩
  · cases h'; rfl
  · exact absurd rfl (h' _)
  · exact absurd h' (h _)
  · rfl
theorem new_split (c args s w) : newStats W c args s w = match init W c none (streamOf s) (firstArg args) w with
    | (.error e, w) => (.error e, w)
    | (.ok o, w) => match addItems W o (args.tail.map some) w with
      | (.error e, (_, w)) => (.error e, w)
      | (.ok _, (o, w)) => (.ok (o, (streamOf s)), w) := by cases args <;> rfl
theorem new_law (c args s w) : NewWay W c args s w (newStats W c args s w).1 (newStats W c args s w).2 := by
  rw [new_split]
  have h1 := init_law W c none (streamOf s) (firstArg args) w
  rcases h : init W c none (streamOf s) (firstArg args) w with ⟨e | o, v⟩ <;> rw [h] at h1 <;> dsimp only at h1 ⊢
  · exact .noInit _ _ _ (stream_is s) h1
  · have h2 := addLoop_way W (args.tail.map some).reverse o v
    unfold addItems
    rcases h' : addLoop' W o (args.tail.map some).reverse v with ⟨e | _, o', u⟩ <;> rw [h'] at h2 <;> dsimp only at h2 ⊢
    · exact .noAdd _ _ _ _ _ _ (stream_is s) h1 h2
    · exact .new _ _ _ _ _ (stream_is s) h1 h2
theorem new_eq {c args s w r v} (h : NewWay W c args s w r v) : newStats W c args s w = (r, v) := by
  rw [new_split]
  cases h with
  | noInit n e _ h h1 => rw [← stream_fun h (stream_is s), init_eq W h1]
  | noAdd n o v e o' _ h h1 h2 => rw [← stream_fun h (stream_is s), init_eq W h1]; dsimp only; unfold addItems; rw [addLoop_way_eq W h2]
  | new n o v o' _ h h1 h2 => rw [← stream_fun h (stream_is s), init_eq W h1]; dsimp only; unfold addItems; rw [addLoop_way_eq W h2]
/-- The object with the table of the words of SampledStats -/
def withWords (r : R (Obj × Nat)) : R (Obj × Nat) := match r with | .ok (o, n) => .ok ({ o with sortArg := sortSampled }, n) | .error e => .error e
/-- `stats_factory(raw)`: with the marker a SampledStats of the other items, with its words; else a Stats. An empty dict is no error, and `raw` is not changed (the argument is a value here). -/
inductive FactoryWay (raw : Raw) (w : ω) : R Obj → ω → Prop
  | sampledBad (e v) : Marked raw → FinishWay W 0 none true [] (raw.filter fun i => !i.isMarker) w (.error e) v → FactoryWay raw w (.error e) v
  | sampled (o v) : Marked raw → FinishWay W 0 none true [] (raw.filter fun i => !i.isMarker) w (.ok o) v → FactoryWay raw w (.ok { o with sortArg := sortSampled }) v
  | plain (r v) : ¬Marked raw → FinishWay W 0 none false [] raw w r v → FactoryWay raw w r v
theorem factory_law (raw w) : FactoryWay W raw w (factory W raw w).1 (factory W raw w).2 := by
  unfold factory; split
  · rename_i h
    have h1 := finish_way W 0 none true [] (raw.filter fun i => !i.isMarker) w
    rcases h2 : finish W 0 none (true, raw.filter (fun i => !i.isMarker), []) w with ⟨e | o, v⟩ <;> rw [h2] at h1 <;> dsimp only at h1 ⊢
    · exact .sampledBad _ _ ((marked_iff raw).1 h) h1
    · exact .sampled _ _ ((marked_iff raw).1 h) h1
  · rename_i h; exact .plain _ _ (fun h' => h ((marked_iff raw).2 h')) (finish_way W 0 none false [] raw w)
theorem factory_eq {raw w r v} (h : FactoryWay W raw w r v) : factory W raw w = (r, v) := by
  unfold factory
  cases h with
  | sampledBad e _ h h1 => rw [if_pos ((marked_iff raw).2 h), finish_eq W h1]
  | sampled o _ h h1 => rw [if_pos ((marked_iff raw).2 h), finish_eq W h1]
  | plain r _ h h1 => rw [if_neg (fun h' => h ((marked_iff raw).1 h')), finish_eq W h1]

/-! ### The laws -/

def LoadLaw (f : ∀ {ω : Type}, World ω → Loaded → Arg → ω → R Unit × (Loaded × ω)) : Prop := ∀ (ω : Type) (W : World ω) s a w, LoadWay W s a w (f W s a w).1 (f W s a w).2.1 (f W s a w).2.2
def InitLaw (f : ∀ {ω : Type}, World ω → Bool → Option Txt → Nat → Arg → ω → R Obj × ω) : Prop := ∀ (ω : Type) (W : World ω) s ty st a w, InitWay W s ty st a w (f W s ty st a w).1 (f W s ty st a w).2
def AddItemsLaw (f : ∀ {ω : Type}, World ω → Obj → List (Option Item) → ω → R Unit × (Obj × ω)) : Prop := ∀ (ω : Type) (W : World ω) o l w, AddWay W o l.reverse w (f W o l w).1 (f W o l w).2.1 (f W o l w).2.2
def NewLaw (f : ∀ {ω : Type}, World ω → List Item → Option (Nat × Bool) → ω → R (Obj × Nat) × ω) : Prop := ∀ (ω : Type) (W : World ω) l s w, NewWay W false l s w (f W l s w).1 (f W l s w).2
def NewSampledLaw (f : ∀ {ω : Type}, World ω → List Item → Option (Nat × Bool) → ω → R (Obj × Nat) × ω) : Prop := ∀ (ω : Type) (W : World ω) l s w,
  ∃ r, NewWay W true l s w r (f W l s w).2 ∧ (f W l s w).1 = withWords r
def DumpLaw (f : ∀ {ω : Type}, World ω → Obj → Txt → ω → R Unit × ω) : Prop := ∀ (ω : Type) (W : World ω) o t w, With W t true (fun n => W.dump n o.stats) w (f W o t w).1 (f W o t w).2
def FactoryLaw (f : ∀ {ω : Type}, World ω → Raw → ω → R Obj × ω) : Prop := ∀ (ω : Type) (W : World ω) raw w, FactoryWay W raw w (f W raw w).1 (f W raw w).2
/-- `SortKey.__new__`: the first value is the text of the member; all other values lead to it too. -/
def SortKeyLaw (f : List Txt → Dict Txt Member → R Member × Dict Txt Member) : Prop := ∀ m, f [] m = (.error (.indexError (tx "tuple index out of range")), m) ∧
  ∀ v l, ∃ d, f (v :: l) m = (.ok ⟨v, v :: l⟩, d) ∧ d.keys = l.foldl addTo m.keys ∧ ∀ k, d.get k = if k ∈ l then some ⟨v, v :: l⟩ else m.get k
theorem sampled_law : NewSampledLaw @newSampled := by
  intro ω W l s w
  have h := new_law W true l s w
  unfold newSampled
  rcases h1 : newStats W true l s w with ⟨e | ⟨o, n⟩, v⟩ <;> rw [h1] at h <;> exact ⟨_, h, rfl⟩
theorem sortKey_law : SortKeyLaw sortKeyNew := by
  intro m
  refine ⟨rfl, fun v l => ⟨_, rfl, ?_, ?_⟩⟩
  · generalize (⟨v, v :: l⟩ : Member) = x
    induction l generalizing m with
    | nil => rfl
    | cons a l ih => rw [List.foldl_cons, ih, keys_set]; rfl
  · generalize (⟨v, v :: l⟩ : Member) = x
    induction l generalizing m with
    | nil => intro k; simp
    | cons a l ih =>
      intro k; rw [List.foldl_cons, ih, get_set]
      by_cases h : k ∈ l
      · simp [h]
      · by_cases h' : a = k
        · simp [h, h']
        · simp [h, h', Ne.symm h']
end PyLean.CoreLibs.PstatsMod
