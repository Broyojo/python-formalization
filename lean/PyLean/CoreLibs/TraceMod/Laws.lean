import PyLean.CoreLibs.TraceMod.Model
import PyLean.CoreLibs.PstatsMod.Wrong

/-! Lib/trace.py: laws and wrong functions. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace PyLean.CoreLibs.TraceMod
open PyLean.CoreLibs.PstatsMod
open PyLean.CoreLibs.ProfMod (Ref)

/-! ### The ignore list -/

/-- The module is one of the list or below one; or it has no file; or its file is below one of the directories. -/
def Ignored (s : Ignore) (filename : Option Txt) (m : Txt) : Prop :=
  (∃ a ∈ s.mods, m = a ∨ ∃ r, m = a ++ tx "." ++ r) ∨ filename = none ∨ ∃ d ∈ s.dirs, ∃ r, filename = some (d ++ tx "/" ++ r)
/-- What is known is the answer, and nothing changes; else it is 1 or 0, 1 exactly if the module is ignored, and known from now on. -/
def NamesLaw (f : Ignore → Option Txt → Txt → Int × Ignore) : Prop := ∀ s filename m,
  (∀ v, s.known.get m = some v → f s filename m = (v, s)) ∧
  (m ∉ s.known.keys → (Ignored s filename m → (f s filename m).1 = 1) ∧ (¬Ignored s filename m → (f s filename m).1 = 0) ∧ (f s filename m).2 = { s with known := s.known ++ [(m, (f s filename m).1)] })
theorem starts_iff (p t : Txt) : starts p t = true ↔ ∃ r, t = p ++ r := by
  unfold starts; rw [List.isPrefixOf_iff_prefix]; exact ⟨fun ⟨r, h⟩ => ⟨r, h.symm⟩, fun ⟨r, h⟩ => ⟨r, h.symm⟩⟩
theorem get_none {K V : Type} [DecidableEq K] (d : Dict K V) (k : K) (h : k ∉ d.keys) : d.get k = none := by
  induction d with
  | nil => rfl
  | cons p d ih =>
    simp only [Dict.keys, List.map_cons, List.mem_cons, not_or] at h
    have := ih h.2
    simpa [Dict.get, List.find?_cons, Ne.symm h.1] using this
theorem set_new {K V : Type} [DecidableEq K] (d : Dict K V) (k : K) (v : V) (h : k ∉ d.keys) : d.set k v = d ++ [(k, v)] := by
  induction d with
  | nil => rfl
  | cons p d ih =>
    simp only [Dict.keys, List.map_cons, List.mem_cons, not_or] at h
    have := ih h.2
    simp_all [Dict.set, Ne.symm h.1]
theorem names_law : NamesLaw names := by
  intro s filename m
  refine ⟨fun v h => by unfold names; rw [h], fun h => ?_⟩
  unfold names
  rw [get_none _ _ h, set_new _ _ _ h, set_new _ _ _ h]
  dsimp only
  split
  · next h1 => exact ⟨fun _ => rfl, fun h2 => absurd (.inl ⟨m, h1, .inl rfl⟩) h2, rfl⟩
  · next h1 =>
    split
    · next h2 =>
      obtain ⟨a, ha, h2⟩ := List.any_eq_true.1 h2
      obtain ⟨r, h2⟩ := (starts_iff _ _).1 h2
      exact ⟨fun _ => rfl, fun h3 => absurd (.inl ⟨a, ha, .inr ⟨r, h2⟩⟩) h3, rfl⟩
    · next h2 =>
      cases filename with
      | none => exact ⟨fun _ => rfl, fun h3 => absurd (.inr (.inl rfl)) h3, rfl⟩
      | some g =>
        dsimp only
        split
        · next h3 =>
          obtain ⟨d, hd, h3⟩ := List.any_eq_true.1 h3
          obtain ⟨r, h3⟩ := (starts_iff _ _).1 h3
          exact ⟨fun _ => rfl, fun h4 => absurd (.inr (.inr ⟨d, hd, r, by rw [h3]⟩)) h4, rfl⟩
        · next h3 =>
          refine ⟨fun h4 => ?_, fun _ => rfl, rfl⟩
          rcases h4 with ⟨a, ha, rfl | ⟨r, h4⟩⟩ | h4 | ⟨d, hd, r, h4⟩
          · exact absurd ha h1
          · exact absurd (List.any_eq_true.2 ⟨a, ha, (starts_iff (a ++ tx ".") m).2 ⟨r, h4⟩⟩) h2
          · cases h4
          · exact absurd (List.any_eq_true.2 ⟨d, hd, (starts_iff (d ++ tx "/") g).2 ⟨r, by injection h4⟩⟩) h3
def IgnoredLaw (f : Txt → Bool) : Prop := ∀ t, f t = true ↔ (∃ r, t = 60 :: r) ∧ ∃ q, t = q ++ [62]
theorem ignored_law : IgnoredLaw isIgnored := by
  intro t
  unfold isIgnored
  rw [Bool.and_eq_true, starts_iff, List.isSuffixOf_iff_suffix]
  exact and_congr Iff.rfl ⟨fun ⟨q, h⟩ => ⟨q, h.symm⟩, fun ⟨q, h⟩ => ⟨q, h.symm⟩⟩

/-! ### Merging -/

/-- The keys are those of `s`, then the new ones of `o` in their order. A count of both is the sum, one of `o` alone is taken; a function or pair of `o` has 1; all else stays. -/
def UpdateLaw (f : ∀ {A B C : Type} [DecidableEq A] [DecidableEq B] [DecidableEq C], Results A B C → Results A B C → Results A B C) : Prop :=
  ∀ (A B C : Type) [DecidableEq A] [DecidableEq B] [DecidableEq C] (s o : Results A B C), o.counts.keys.Nodup →
    (f s o).counts.keys = o.counts.keys.foldl addTo s.counts.keys ∧ (f s o).called.keys = o.called.keys.foldl addTo s.called.keys ∧ (f s o).callers.keys = o.callers.keys.foldl addTo s.callers.keys ∧
    (∀ k n, o.counts.get k = some n → (f s o).counts.get k = some ((s.counts.get k).getD 0 + n)) ∧ (∀ k, k ∉ o.counts.keys → (f s o).counts.get k = s.counts.get k) ∧
    (∀ k, (f s o).called.get k = if k ∈ o.called.keys then some 1 else s.called.get k) ∧ ∀ k, (f s o).callers.get k = if k ∈ o.callers.keys then some 1 else s.callers.get k
theorem fold_keys {K V : Type} [DecidableEq K] (v : Dict K V → K × V → V) (l d : Dict K V) : (l.foldl (fun d p => Dict.set d p.1 (v d p)) d).keys = l.keys.foldl addTo d.keys := by
  induction l generalizing d with
  | nil => rfl
  | cons p l ih => rw [List.foldl_cons, ih, keys_set]; rfl
theorem fold_other {K V : Type} [DecidableEq K] (v : Dict K V → K × V → V) (l d : Dict K V) (k : K) (h : k ∉ l.keys) : (l.foldl (fun d p => Dict.set d p.1 (v d p)) d).get k = d.get k := by
  induction l generalizing d with
  | nil => rfl
  | cons p l ih =>
    simp only [Dict.keys, List.map_cons, List.mem_cons, not_or] at h
    rw [List.foldl_cons, ih _ h.2, get_set, if_neg (Ne.symm h.1)]
theorem fold_one {K : Type} [DecidableEq K] (l d : Dict K Int) (k : K) : (l.foldl (fun d p => Dict.set d p.1 1) d).get k = if k ∈ l.keys then some 1 else d.get k := by
  induction l generalizing d with
  | nil => simp [Dict.keys]
  | cons p l ih =>
    rw [List.foldl_cons, ih, get_set]
    by_cases h : p.1 = k <;> by_cases h1 : k ∈ Dict.keys l <;> simp_all [Dict.keys, eq_comm]
theorem fold_sum {K : Type} [DecidableEq K] (l d : Dict K Int) (hl : l.keys.Nodup) (k : K) (n : Int) (h : l.get k = some n) : (l.foldl (fun d p => Dict.set d p.1 ((d.get p.1).getD 0 + p.2)) d).get k = some ((d.get k).getD 0 + n) := by
  induction l generalizing d with
  | nil => cases h
  | cons p l ih =>
    have hl' := List.nodup_cons.1 (show (p.1 :: Dict.keys l).Nodup from hl)
    rw [List.foldl_cons]
    by_cases hp : p.1 = k
    · have : p.2 = n := by simpa [Dict.get, List.find?_cons, hp] using h
      rw [fold_other (fun d p => (Dict.get d p.1).getD 0 + p.2) l _ k (hp ▸ hl'.1), get_set, if_pos hp, this, hp]
    · have : Dict.get l k = some n := by simpa [Dict.get, List.find?_cons, hp] using h
      rw [ih _ hl'.2 this, get_set, if_neg hp]
theorem update_law : UpdateLaw @update := fun A B C _ _ _ s o hn =>
  ⟨fold_keys (fun d p => (d.get p.1).getD 0 + p.2) .., fold_keys (fun _ _ => 1) .., fold_keys (fun _ _ => 1) .., fun k n h => fold_sum _ _ hn k n h, fun k h => fold_other (fun d p => (d.get p.1).getD 0 + p.2) _ _ k h, fun k => fold_one .., fun k => fold_one ..⟩

/-! ### Lines -/

mutual
/-- All lines of a code object and of those in its constants, at any depth, in order -/
def allLines (lines : List (Option Int)) (consts : List Const) : List (Option Int) := lines ++ below consts
def below : List Const → List (Option Int)
  | [] => []
  | .other :: l => below l
  | .code ls cs :: l => allLines ls cs ++ below l
end
/-- Each line that is not in `strs` once, where it comes up first, with the value 1 -/
def once (strs l : List (Option Int)) : Lines := ((l.filter fun n => decide (n ∉ strs)).foldl addTo []).map fun n => (n, 1)
def LinesLaw (f : List (Option Int) → List (Option Int) → Lines) : Prop := ∀ lines strs, f lines strs = once strs lines
def FindLaw (f : List (Option Int) → List Const → List (Option Int) → Lines) : Prop := ∀ lines consts strs, f lines consts strs = once strs (allLines lines consts)
abbrev ones (l : List (Option Int)) : Lines := l.map fun n => (n, 1)
theorem ones_set (l : List (Option Int)) (n) : (ones l).set n 1 = ones (addTo l n) := by
  unfold ones addTo
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : a = n
    · subst h; simp [Dict.set]
    · by_cases h1 : n ∈ l <;> simp_all [Dict.set, Ne.symm h]
theorem ones_fold (m l : List (Option Int)) : m.foldl (fun d n => Dict.set d n 1) (ones l) = ones (m.foldl addTo l) := by
  induction m generalizing l with
  | nil => rfl
  | cons a m ih => rw [List.foldl_cons, List.foldl_cons, ones_set, ih]
theorem linesOf_from (lines strs l : List (Option Int)) : lines.foldl (fun d n => if n ∈ strs then d else Dict.set d n 1) (ones l) = ones ((lines.filter fun n => decide (n ∉ strs)).foldl addTo l) := by
  induction lines generalizing l with
  | nil => rfl
  | cons a m ih =>
    rw [List.foldl_cons]
    by_cases h : a ∈ strs
    · rw [if_pos h, ih, List.filter_cons, if_neg (by simpa using h)]
    · rw [if_neg h, ones_set, ih, List.filter_cons, if_pos (by simpa using h)]; rfl
theorem lines_law : LinesLaw linesOf := fun lines strs => linesOf_from lines strs []
theorem mem_fold (m l : List (Option Int)) (a) : a ∈ m.foldl addTo l ↔ a ∈ l ∨ a ∈ m := by
  induction m generalizing l with
  | nil => simp
  | cons b m ih => rw [List.foldl_cons, ih, mem_addTo, List.mem_cons]; exact ⟨fun h => h.elim (fun h => h.elim (fun h => .inr (.inl h)) .inl) (fun h => .inr (.inr h)), fun h => h.elim (fun h => .inl (.inr h)) (fun h => h.elim (fun h => .inl (.inl h)) .inr)⟩
/-- To add the distinct ones is to add them all. -/
theorem fold_fold (m k l : List (Option Int)) : (m.foldl addTo k).foldl addTo l = m.foldl addTo (k.foldl addTo l) := by
  induction m generalizing k with
  | nil => rfl
  | cons a m ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    congr 1
    by_cases h : a ∈ k
    · have h1 : a ∈ k.foldl addTo l := (mem_fold ..).2 (.inr h)
      simp only [addTo, if_pos h, if_pos h1]
    · simp only [addTo, if_neg h, List.foldl_append, List.foldl_cons, List.foldl_nil]
theorem update_ones (m l : List (Option Int)) : (ones m).foldl (fun d p => Dict.set d p.1 p.2) (ones l) = ones (m.foldl addTo l) := by
  rw [show (ones m).foldl (fun d p => Dict.set d p.1 p.2) (ones l) = m.foldl (fun d n => Dict.set d n 1) (ones l) from List.foldl_map .., ones_fold]
mutual
theorem find_eq (lines consts strs) : findLines lines consts strs = once strs (allLines lines consts) := by
  unfold findLines allLines
  rw [lines_law]; unfold once
  rw [show ((lines.filter fun n => decide (n ∉ strs)).foldl addTo []).map (fun n => (n, (1 : Int))) = ones ((lines.filter fun n => decide (n ∉ strs)).foldl addTo []) from rfl, loop_eq consts strs, List.filter_append, List.foldl_append]
theorem loop_eq : ∀ (consts : List Const) (strs l : List (Option Int)), loop consts strs (ones l) = ones (((below consts).filter fun n => decide (n ∉ strs)).foldl addTo l)
  | [], strs, l => by unfold loop below; rfl
  | .other :: c, strs, l => by unfold loop below; exact loop_eq c strs l
  | .code ls cs :: c, strs, l => by
    unfold loop below
    rw [find_eq ls cs strs]; unfold once
    rw [show (((allLines ls cs).filter fun n => decide (n ∉ strs)).foldl addTo []).map (fun n => (n, (1 : Int))) = ones (((allLines ls cs).filter fun n => decide (n ∉ strs)).foldl addTo []) from rfl,
      update_ones, loop_eq c strs, List.filter_append, List.foldl_append, fold_fold]; rfl
end
theorem find_law : FindLaw findLines := find_eq

/-! ### Counting -/

/-- At a line its count grows by one, from 0 if there is none; at any other event nothing changes. The answer is `self.localtrace`. -/
def CountLaw (f : Nat → Dict (Txt × Int) Int → Txt → Txt → Int → Nat × Dict (Txt × Int) Int) : Prop := ∀ loc d why file line, (f loc d why file line).1 = loc ∧
  (why ≠ tx "line" → (f loc d why file line).2 = d) ∧
  (why = tx "line" → (f loc d why file line).2.keys = addTo d.keys (file, line) ∧ (f loc d why file line).2.get (file, line) = some ((d.get (file, line)).getD 0 + 1) ∧ ∀ k, k ≠ (file, line) → (f loc d why file line).2.get k = d.get k)
theorem count_law : CountLaw localCount := by
  intro loc d why file line
  unfold localCount
  by_cases h : why = tx "line"
  · rw [if_pos h]; exact ⟨rfl, fun h1 => absurd h h1, fun _ => ⟨keys_set .., by rw [get_set, if_pos rfl], fun k hk => by rw [get_set, if_neg (Ne.symm hk)]⟩⟩
  · rw [if_neg h]; exact ⟨rfl, fun _ => rfl, fun h1 => absurd h1 h⟩

/-! ### Runs -/

variable {ω : Type} (W : World ω)
/-- One step after another; the first exception goes out. -/
inductive Steps : List (ω → Option Exc × ω) → ω → Option Exc → ω → Prop
  | done (w) : Steps [] w none w
  | next (a l w v x u) : a w = (none, v) → Steps l v x u → Steps (a :: l) w x u
  | stop (a l w e v) : a w = (some e, v) → Steps (a :: l) w (some e) v
/-- `on`, then `m`, then `off`, also after an exception of `m`; one of `on` ends it at once, and one of `off` wins. -/
inductive Between {α : Type} (on off : List (ω → Option Exc × ω)) (m : ω → R α × ω) (w : ω) : R α → ω → Prop
  | noStart (e v) : Steps on w (some e) v → Between on off m w (.error e) v
  | ran (v r u x) : Steps on w none v → m v = (r, u) → Steps off u none x → Between on off m w r x
  | noEnd (v r u e x) : Steps on w none v → m v = (r, u) → Steps off u (some e) x → Between on off m w (.error e) x
/-- The hooks before and after: `self.globaltrace` for each of these, then None for each of those; nothing at all without one -/
def onOf (t : Option Global) (l : List (Option Global → ω → Option Exc × ω)) : List (ω → Option Exc × ω) := match t with | none => [] | some t => l.map fun f => f (some t)
def offOf (t : Option Global) (l : List (Option Global → ω → Option Exc × ω)) : List (ω → Option Exc × ω) := match t with | none => [] | some _ => l.map fun f => f none
/-- `exec`, whose value is None -/
def execOf (cmd : Txt) (g l : Names) (w : ω) : R Ref × ω := ((W.exec cmd g l w).1.map fun _ => .none, (W.exec cmd g l w).2)
def RunctxLaw (f : ∀ {ω : Type}, World ω → Option Global → Txt → Option Nat → Option Nat → ω → R Ref × ω) : Prop := ∀ (ω : Type) (W : World ω) t cmd g l w,
  Between (onOf t [W.thread, W.sys]) (offOf t [W.sys, W.thread]) (execOf W cmd ((g.map .given).getD .newGlobals) ((l.map .given).getD .newLocals)) w (f W t cmd g l w).1 (f W t cmd g l w).2
def RunLaw (f : ∀ {ω : Type}, World ω → Option Global → Txt → ω → R Ref × ω) : Prop := ∀ (ω : Type) (W : World ω) t cmd w,
  Between (onOf t [W.thread, W.sys]) (offOf t [W.sys, W.thread]) (execOf W cmd (.given W.main) (.given W.main)) w (f W t cmd w).1 (f W t cmd w).2
/-- The function gets all its arguments, and its answer comes back. -/
def RunfuncLaw (f : ∀ {ω : Type}, World ω → Option Global → Nat → List Ref → List (Txt × Ref) → ω → R Ref × ω) : Prop := ∀ (ω : Type) (W : World ω) t n args kw w,
  Between (onOf t [W.sys]) (offOf t [W.sys]) (W.call n args kw) w (f W t n args kw w).1 (f W t n args kw w).2
theorem runctx_core (t : Option Global) (cmd : Txt) (g l : Option Nat) (w : ω) :
    Between (onOf t [W.thread, W.sys]) (offOf t [W.sys, W.thread]) (execOf W cmd ((g.map .given).getD .newGlobals) ((l.map .given).getD .newLocals)) w (runctx W t cmd g l w).1 (runctx W t cmd g l w).2 := by
  unfold runctx; dsimp only
  generalize (g.map Names.given).getD .newGlobals = g
  generalize (l.map Names.given).getD .newLocals = l
  cases t with
  | none => exact .ran _ _ _ _ (.done w) rfl (.done _)
  | some t =>
    dsimp only [onOf, offOf, List.map]
    rcases h1 : W.thread (some t) w with ⟨_ | e, v⟩ <;> dsimp only
    · rcases h2 : W.sys (some t) v with ⟨_ | e, u⟩ <;> dsimp only
      · have on := Steps.next _ _ _ _ _ _ h1 (.next _ _ _ _ _ _ h2 (.done u))
        rcases h3 : W.exec cmd g l u with ⟨r, x⟩; dsimp only
        have h3 : execOf W cmd g l u = (r.map fun _ => .none, x) := by unfold execOf; rw [h3]
        rcases h4 : W.sys none x with ⟨_ | e, y⟩ <;> dsimp only
        · rcases h5 : W.thread none y with ⟨_ | e, z⟩ <;> dsimp only
          · exact .ran _ _ _ _ on h3 (.next _ _ _ _ _ _ h4 (.next _ _ _ _ _ _ h5 (.done z)))
          · exact .noEnd _ _ _ _ _ on h3 (.next _ _ _ _ _ _ h4 (.stop _ _ _ _ _ h5))
        · exact .noEnd _ _ _ _ _ on h3 (.stop _ _ _ _ _ h4)
      · exact .noStart _ _ (.next _ _ _ _ _ _ h1 (.stop _ _ _ _ _ h2))
    · exact .noStart _ _ (.stop _ _ _ _ _ h1)
theorem runctx_law : RunctxLaw @runctx := fun ω W t cmd g l w => runctx_core W t cmd g l w
theorem runfunc_law : RunfuncLaw @runfunc := by
  intro ω W t n args kw w
  unfold runfunc
  cases t with
  | none => exact .ran _ _ _ _ (.done w) rfl (.done _)
  | some t =>
    dsimp only [onOf, offOf, List.map]
    rcases h1 : W.sys (some t) w with ⟨_ | e, v⟩ <;> dsimp only
    · have on := Steps.next _ _ _ _ _ _ h1 (.done v)
      rcases h2 : W.call n args kw v with ⟨r, u⟩; dsimp only
      rcases h3 : W.sys none u with ⟨_ | e, x⟩ <;> dsimp only
      · exact .ran _ _ _ _ on h2 (.next _ _ _ _ _ _ h3 (.done x))
      · exact .noEnd _ _ _ _ _ on h2 (.stop _ _ _ _ _ h3)
    · exact .noStart _ _ (.stop _ _ _ _ _ h1)
theorem steps_fun {l : List (ω → Option Exc × ω)} {w x v x' v'} (h : Steps l w x v) (h' : Steps l w x' v') : x = x' ∧ v = v' := by
  induction h with
  | done w => cases h'; exact ⟨rfl, rfl⟩
  | next a l w v x u h _ ih =>
    cases h' with
    | next _ _ _ v' _ _ g g' => rw [h] at g; cases g; exact ih g'
    | stop _ _ _ e _ g => rw [h] at g; cases g
  | stop a l w e v h =>
    cases h' with
    | next _ _ _ v' _ _ g g' => rw [h] at g; cases g
    | stop _ _ _ e _ g => rw [h] at g; cases g; exact ⟨rfl, rfl⟩
/-- The law has one solution. -/
theorem between_fun {α : Type} {on off : List (ω → Option Exc × ω)} {m : ω → R α × ω} {w r v r' v'} (h : Between on off m w r v) (h' : Between on off m w r' v') : (r, v) = (r', v') := by
  cases h with
  | noStart e _ h =>
    cases h' with
    | noStart e' _ g => obtain ⟨a, b⟩ := steps_fun h g; cases a; rw [b]
    | ran _ _ _ _ g => cases (steps_fun h g).1
    | noEnd _ _ _ _ _ g => cases (steps_fun h g).1
  | ran v₁ _ u _ h h1 h2 =>
    cases h' with
    | noStart e' _ g => cases (steps_fun h g).1
    | ran v₂ _ u₂ _ g g1 g2 => obtain ⟨_, b⟩ := steps_fun h g; subst b; rw [h1] at g1; cases g1; rw [(steps_fun h2 g2).2]
    | noEnd v₂ _ u₂ _ _ g g1 g2 => obtain ⟨_, b⟩ := steps_fun h g; subst b; rw [h1] at g1; cases g1; cases (steps_fun h2 g2).1
  | noEnd v₁ _ u e _ h h1 h2 =>
    cases h' with
    | noStart e' _ g => cases (steps_fun h g).1
    | ran v₂ _ u₂ _ g g1 g2 => obtain ⟨_, b⟩ := steps_fun h g; subst b; rw [h1] at g1; cases g1; cases (steps_fun h2 g2).1
    | noEnd v₂ _ u₂ _ _ g g1 g2 => obtain ⟨_, b⟩ := steps_fun h g; subst b; rw [h1] at g1; cases g1; obtain ⟨a, b⟩ := steps_fun h2 g2; cases a; rw [b]

/-- What `exec` gives is None, so `run` passes on what `runctx` gives. -/
theorem runctx_none (t cmd g l w) {a : Ref} (h : (runctx W t cmd g l w).1 = .ok a) : a = .none := by
  have key : ∀ r v, Between (onOf t [W.thread, W.sys]) (offOf t [W.sys, W.thread]) (execOf W cmd ((g.map .given).getD .newGlobals) ((l.map .given).getD .newLocals)) w r v → r = .ok a → a = .none := by
    intro r v hb hr
    cases hb with
    | noStart => cases hr
    | ran v r u x _ h2 _ =>
      subst hr; unfold execOf at h2; have := (Prod.mk.inj h2).1
      rcases hh : (W.exec cmd ((g.map .given).getD .newGlobals) ((l.map .given).getD .newLocals) v).1 with e | _ <;> rw [hh] at this <;> cases this; rfl
    | noEnd => cases hr
  exact key _ _ (runctx_core W t cmd g l w) h
theorem run_law : RunLaw @run := by
  intro ω W t cmd w
  have h := runctx_core W t cmd (some W.main) (some W.main) w
  have hn := fun a => runctx_none W t cmd (some W.main) (some W.main) w (a := a)
  unfold run
  rcases hr : runctx W t cmd (some W.main) (some W.main) w with ⟨e | a, v⟩ <;> rw [hr] at h hn
  · exact h
  · cases hn a rfl; exact h

/-! ### Wrong functions -/

/-- A directory without the slash; a prefix without the point; nothing kept; a module without a file is not ignored -/
def wNa1 (s : Ignore) (g : Option Txt) (m : Txt) : Int × Ignore := if s.known.get m = none ∧ s.dirs.any (fun d => starts d (g.getD [])) then (1, { s with known := s.known.set m 1 }) else names s g m
def wNa2 (s : Ignore) (g : Option Txt) (m : Txt) : Int × Ignore := if s.known.get m = none ∧ s.mods.any (fun a => starts a m) then (1, { s with known := s.known.set m 1 }) else names s g m
def wNa3 (s : Ignore) (g : Option Txt) (m : Txt) : Int × Ignore := ((names s g m).1, s)
def wNa4 (s : Ignore) (g : Option Txt) (m : Txt) : Int × Ignore := match g with | none => names s (some []) m | g => names s g m
theorem names_one {f} (h : NamesLaw f) (s g m) (hm : m ∉ s.known.keys) : f s g m = names s g m := by
  obtain ⟨h1, h2, h3⟩ := (h s g m).2 hm
  obtain ⟨g1, g2, g3⟩ := (names_law s g m).2 hm
  have : (f s g m).1 = (names s g m).1 := by
    by_cases hi : Ignored s g m
    · rw [h1 hi, g1 hi]
    · rw [h2 hi, g2 hi]
  exact Prod.ext this (by rw [h3, g3, this])
def ig : Ignore := ⟨[tx "cmp"], [tx "/usr"], [(tx "<string>", 1)]⟩
theorem wNa1_no : ¬NamesLaw wNa1 := fun h => absurd (names_one h ig (some (tx "/usr.py")) (tx "a") (by decide)) (by decide)
theorem wNa2_no : ¬NamesLaw wNa2 := fun h => absurd (names_one h ig (some (tx "/a.py")) (tx "cmpcache") (by decide)) (by decide)
theorem wNa3_no : ¬NamesLaw wNa3 := fun h => absurd (names_one h ig (some (tx "/a.py")) (tx "a") (by decide)) (by decide)
theorem wNa4_no : ¬NamesLaw wNa4 := fun h => absurd (names_one h ig none (tx "a") (by decide)) (by decide)
def wIg1 (t : Txt) : Bool := starts (tx "<") t
def wIg2 (t : Txt) : Bool := starts (tx "<") t || (tx ">").isSuffixOf t
def wIg3 (t : Txt) : Bool := decide (t = tx "<string>")
theorem ignored_one {f} (h : IgnoredLaw f) (t) : f t = isIgnored t := Bool.eq_iff_iff.2 ((h t).trans (ignored_law t).symm)
theorem wIg1_no : ¬IgnoredLaw wIg1 := fun h => absurd (ignored_one h (tx "<a")) (by decide)
theorem wIg2_no : ¬IgnoredLaw wIg2 := fun h => absurd (ignored_one h (tx "<a")) (by decide)
theorem wIg3_no : ¬IgnoredLaw wIg3 := fun h => absurd (ignored_one h (tx "<>")) (by decide)
/-- The counts of the other in place of the sum; `called` with the value of the other; the callers left out -/
def wUp1 {A B C : Type} [DecidableEq A] [DecidableEq B] [DecidableEq C] (s o : Results A B C) : Results A B C := { update s o with counts := o.counts.foldl (fun d p => d.set p.1 p.2) s.counts }
def wUp2 {A B C : Type} [DecidableEq A] [DecidableEq B] [DecidableEq C] (s o : Results A B C) : Results A B C := { update s o with called := o.called.foldl (fun d p => d.set p.1 p.2) s.called }
def wUp3 {A B C : Type} [DecidableEq A] [DecidableEq B] [DecidableEq C] (s o : Results A B C) : Results A B C := { update s o with callers := s.callers }
abbrev r1 : Results Nat Nat Nat := ⟨[(1, 2)], [], []⟩
abbrev r2 : Results Nat Nat Nat := ⟨[(1, 3)], [(4, 7)], [(5, 1)]⟩
theorem wUp1_no : ¬UpdateLaw @wUp1 := fun h => absurd ((h Nat Nat Nat r1 r2 (by decide)).2.2.2.1 1 3 rfl) (by decide)
theorem wUp2_no : ¬UpdateLaw @wUp2 := fun h => absurd ((h Nat Nat Nat r1 r2 (by decide)).2.2.2.2.2.1 4) (by decide)
theorem wUp3_no : ¬UpdateLaw @wUp3 := fun h => absurd (h Nat Nat Nat r1 r2 (by decide)).2.2.1 (by decide)
/-- `strs` not looked at; None left out; the times that a line comes up -/
def wLi1 (lines strs : List (Option Int)) : Lines := linesOf lines []
def wLi2 (lines strs : List (Option Int)) : Lines := linesOf (lines.filter (·.isSome)) strs
def wLi3 (lines strs : List (Option Int)) : Lines := lines.foldl (fun d n => if n ∈ strs then d else d.set n ((d.get n).getD 0 + 1)) []
theorem lines_one {f} (h : LinesLaw f) (a b) : f a b = linesOf a b := (h a b).trans (lines_law a b).symm
theorem wLi1_no : ¬LinesLaw wLi1 := fun h => absurd (lines_one h [some 1] [some 1]) (by decide)
theorem wLi2_no : ¬LinesLaw wLi2 := fun h => absurd (lines_one h [none] []) (by decide)
theorem wLi3_no : ¬LinesLaw wLi3 := fun h => absurd (lines_one h [some 1, some 2, some 1] []) (by decide)
/-- The code itself only; one level only; the inner ones without `strs` -/
def wFi1 (lines : List (Option Int)) (consts : List Const) (strs : List (Option Int)) : Lines := linesOf lines strs
def wFi2 (lines : List (Option Int)) (consts : List Const) (strs : List (Option Int)) : Lines := findLines lines (consts.map fun | .code l _ => .code l [] | c => c) strs
def wFi3 (lines : List (Option Int)) (consts : List Const) (strs : List (Option Int)) : Lines := (findLines [] consts []).foldl (fun d p => d.set p.1 p.2) (linesOf lines strs)
theorem wFi1_no : ¬FindLaw wFi1 := fun h => by
  have h := h [some 1] [.code [some 2] []] []
  simp only [wFi1, findLines, loop, allLines, below, List.map] at h
  revert h; decide +kernel
theorem wFi2_no : ¬FindLaw wFi2 := fun h => by
  have h := h [some 1] [.code [some 2] [.other, .code [some 3] []]] []
  simp only [wFi2, findLines, loop, allLines, below, List.map] at h
  revert h; decide +kernel
theorem wFi3_no : ¬FindLaw wFi3 := fun h => by
  have h := h [some 1] [.code [some 2] []] [some 2]
  simp only [wFi3, findLines, loop, allLines, below, List.map] at h
  revert h; decide +kernel
/-- Counted at every event; always 1; by the line alone (the file is dropped) -/
def wCo1 (loc : Nat) (d : Dict (Txt × Int) Int) (why file : Txt) (line : Int) : Nat × Dict (Txt × Int) Int := localCount loc d (tx "line") file line
def wCo2 (loc : Nat) (d : Dict (Txt × Int) Int) (why file : Txt) (line : Int) : Nat × Dict (Txt × Int) Int := if why = tx "line" then (loc, d.set (file, line) 1) else (loc, d)
def wCo3 (loc : Nat) (d : Dict (Txt × Int) Int) (why file : Txt) (line : Int) : Nat × Dict (Txt × Int) Int := localCount loc d why [] line
theorem wCo1_no : ¬CountLaw wCo1 := fun h => absurd ((h 0 [] [] [] 1).2.1 (by decide)) (by decide)
theorem wCo2_no : ¬CountLaw wCo2 := fun h => absurd ((h 0 [(([], 1), 1)] (tx "line") [] 1).2.2 rfl).2.1 (by decide)
theorem wCo3_no : ¬CountLaw wCo3 := fun h => absurd ((h 0 [] (tx "line") (tx "a") 1).2.2 rfl).1 (by decide)
def mark : Option Global → Nat | none => 0 | some .lt => 1 | some .countfuncs => 2 | some .trackcallers => 3
/-- A world that keeps a log; the program without text and the function 0 raise. -/
def WL : World (List Nat) where
  thread b w := (none, w ++ [20 + mark b])
  sys b w := (none, w ++ [30 + mark b])
  exec c g l w := (if c = [] then .error (.ext 5) else .ok (), w ++ [match g with | .given n => 10 + n | .newGlobals => 8 | .newLocals => 9, match l with | .given n => 10 + n | .newGlobals => 8 | .newLocals => 9])
  call n a k w := (if n = 0 then .error (.ext 5) else .ok (.obj n), w ++ [6, a.length, k.length])
  main := 7
section
/-- `off` only after a success -/
def after {α : Type} (t : Option Global) (on off : List (Option Global → ω → Option Exc × ω)) (m : ω → R α × ω) (w : ω) : R α × ω :=
  match t with
  | none => m w
  | some t =>
    let r := m (on.foldl (fun w a => (a (some t) w).2) w)
    match r.1 with
    | .error _ => r
    | .ok _ => (r.1, off.foldl (fun w a => (a none w).2) r.2)
/-- `off` only after a success; traced though there is nothing to do; the hook of threading left set; the same new dict for both; another hook for `sys`; the same other hook for both; an answer -/
def wRx1 (t : Option Global) (cmd : Txt) (g l : Option Nat) (w : ω) : R Ref × ω := after t [W.thread, W.sys] [W.sys, W.thread] (execOf W cmd ((g.map .given).getD .newGlobals) ((l.map .given).getD .newLocals)) w
def wRx2 (t : Option Global) (cmd : Txt) (g l : Option Nat) (w : ω) : R Ref × ω := runctx W (some (t.getD .lt)) cmd g l w
def wRx3 (t : Option Global) (cmd : Txt) (g l : Option Nat) (w : ω) : R Ref × ω := runctx { W with thread := fun b w => if b.isSome then W.thread b w else (none, w) } t cmd g l w
def wRx4 (t : Option Global) (cmd : Txt) (g l : Option Nat) (w : ω) : R Ref × ω := runctx { W with exec := fun c g l w => W.exec c g (if l = .newLocals then g else l) w } t cmd g l w
def wRx5 (t : Option Global) (cmd : Txt) (g l : Option Nat) (w : ω) : R Ref × ω := runctx { W with sys := fun b w => W.sys (b.map fun _ => .lt) w } t cmd g l w
def wRx6 (t : Option Global) (cmd : Txt) (g l : Option Nat) (w : ω) : R Ref × ω := runctx W (t.map fun _ => .lt) cmd g l w
def wRx7 (t : Option Global) (cmd : Txt) (g l : Option Nat) (w : ω) : R Ref × ω := ((runctx W t cmd g l w).1.map fun _ => .self, (runctx W t cmd g l w).2)
def wRu1 (t : Option Global) (cmd : Txt) (w : ω) : R Ref × ω := runctx W t cmd none none w
def wRu2 (t : Option Global) (cmd : Txt) (w : ω) : R Ref × ω := wRx1 W t cmd (some W.main) (some W.main) w
def wRu3 (t : Option Global) (cmd : Txt) (w : ω) : R Ref × ω := wRx2 W t cmd (some W.main) (some W.main) w
def wRu4 (t : Option Global) (cmd : Txt) (w : ω) : R Ref × ω := wRx6 W t cmd (some W.main) (some W.main) w
def wRu5 (t : Option Global) (cmd : Txt) (w : ω) : R Ref × ω := wRx7 W t cmd (some W.main) (some W.main) w
def wRf1 (t : Option Global) (n : Nat) (a : List Ref) (k : List (Txt × Ref)) (w : ω) : R Ref × ω := after t [W.sys] [W.sys] (W.call n a k) w
def wRf2 (t : Option Global) (n : Nat) (a : List Ref) (k : List (Txt × Ref)) (w : ω) : R Ref × ω := after t [W.thread, W.sys] [W.sys, W.thread] (W.call n a k) w
def wRf3 (t : Option Global) (n : Nat) (a : List Ref) (k : List (Txt × Ref)) (w : ω) : R Ref × ω := ((runfunc W t n a k w).1.map fun _ => .none, (runfunc W t n a k w).2)
/-- Without the keywords; without any argument; always the same hook -/
def wRf4 (t : Option Global) (n : Nat) (a : List Ref) (_ : List (Txt × Ref)) (w : ω) : R Ref × ω := runfunc W t n a [] w
def wRf5 (t : Option Global) (n : Nat) (_ : List Ref) (_ : List (Txt × Ref)) (w : ω) : R Ref × ω := runfunc W t n [] [] w
def wRf6 (t : Option Global) (n : Nat) (a : List Ref) (k : List (Txt × Ref)) (w : ω) : R Ref × ω := runfunc W (t.map fun _ => .lt) n a k w
end
theorem runctx_one {f} (h : RunctxLaw @f) (t c g l w) : f WL t c g l w = runctx WL t c g l w := between_fun (h _ WL t c g l w) (runctx_law _ WL t c g l w)
theorem run_one {f} (h : RunLaw @f) (t c w) : f WL t c w = run WL t c w := between_fun (h _ WL t c w) (run_law _ WL t c w)
theorem runfunc_one {f} (h : RunfuncLaw @f) (t n a k w) : f WL t n a k w = runfunc WL t n a k w := between_fun (h _ WL t n a k w) (runfunc_law _ WL t n a k w)
theorem wRx1_no : ¬RunctxLaw @wRx1 := fun h => absurd (runctx_one h (some .lt) [] none none []) (by decide +kernel)
theorem wRx2_no : ¬RunctxLaw @wRx2 := fun h => absurd (runctx_one h none [] none none []) (by decide +kernel)
theorem wRx3_no : ¬RunctxLaw @wRx3 := fun h => absurd (runctx_one h (some .lt) [] none none []) (by decide +kernel)
theorem wRx4_no : ¬RunctxLaw @wRx4 := fun h => absurd (runctx_one h (some .lt) [] none none []) (by decide +kernel)
theorem wRx5_no : ¬RunctxLaw @wRx5 := fun h => absurd (runctx_one h (some .countfuncs) [1] none none []) (by decide +kernel)
theorem wRx6_no : ¬RunctxLaw @wRx6 := fun h => absurd (runctx_one h (some .countfuncs) [1] none none []) (by decide +kernel)
theorem wRx7_no : ¬RunctxLaw @wRx7 := fun h => absurd (runctx_one h (some .lt) [1] none none []) (by decide +kernel)
theorem wRu1_no : ¬RunLaw @wRu1 := fun h => absurd (run_one h (some .lt) [] []) (by decide +kernel)
theorem wRu2_no : ¬RunLaw @wRu2 := fun h => absurd (run_one h (some .lt) [] []) (by decide +kernel)
theorem wRu3_no : ¬RunLaw @wRu3 := fun h => absurd (run_one h none [] []) (by decide +kernel)
theorem wRu4_no : ¬RunLaw @wRu4 := fun h => absurd (run_one h (some .countfuncs) [1] []) (by decide +kernel)
theorem wRu5_no : ¬RunLaw @wRu5 := fun h => absurd (run_one h (some .lt) [1] []) (by decide +kernel)
theorem wRf1_no : ¬RunfuncLaw @wRf1 := fun h => absurd (runfunc_one h (some .lt) 0 [] [] []) (by decide +kernel)
theorem wRf2_no : ¬RunfuncLaw @wRf2 := fun h => absurd (runfunc_one h (some .lt) 1 [] [] []) (by decide +kernel)
theorem wRf3_no : ¬RunfuncLaw @wRf3 := fun h => absurd (runfunc_one h (some .lt) 1 [] [] []) (by decide +kernel)
theorem wRf4_no : ¬RunfuncLaw @wRf4 := fun h => absurd (runfunc_one h (some .lt) 1 [.none] [(tx "x", .self)] []) (by decide +kernel)
theorem wRf5_no : ¬RunfuncLaw @wRf5 := fun h => absurd (runfunc_one h (some .lt) 1 [.none] [] []) (by decide +kernel)
theorem wRf6_no : ¬RunfuncLaw @wRf6 := fun h => absurd (runfunc_one h (some .countfuncs) 1 [] [] []) (by decide +kernel)
end PyLean.CoreLibs.TraceMod
