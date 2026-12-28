import PyLean.CoreLibs.ValMod.Robots4

/-! What a robots.txt says: lines as directives, directives as groups; and that `parse` reads just this, Lib/urllib/robotparser.py:93-164 -/

namespace PyLean.CoreLibs.ValMod.Web

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.NetMod
open PyLean.CoreLibs.Cli (raise cs bind_run pure_run raise_run)

/-! ### A line -/

theorem dw_idem (l : T) : (l.dropWhile isSpace).dropWhile isSpace = l.dropWhile isSpace := by
  induction l with
  | nil => rfl
  | cons c l ih => rw [List.dropWhile_cons]; split
                   · exact ih
                   · rename_i h; rw [List.dropWhile_cons, ite_eq_right h]
theorem rstrip_cons (c : Nat) (l : T) : rstrip (c :: l) = if rstrip l = [] ∧ isSpace c = true then [] else c :: rstrip l := by
  unfold rstrip
  rw [List.reverse_cons, List.dropWhile_append]
  cases h : l.reverse.dropWhile isSpace with
  | nil => simp only [List.isEmpty_nil, ite_true, List.reverse_nil, true_and]; by_cases h2 : isSpace c = true <;> simp [h2]
  | cons a m => simp
theorem strip_comm (l : T) : lstrip (rstrip l) = rstrip (lstrip l) := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    rw [rstrip_cons]
    by_cases hc : isSpace c = true
    · have e : lstrip (c :: l) = lstrip l := by unfold lstrip; rw [List.dropWhile_cons, ite_eq_left hc]
      rw [e, ← ih]
      by_cases h : rstrip l = []
      · rw [ite_eq_left ⟨h, hc⟩, h]
      · rw [ite_eq_right (fun x => h x.1)]; unfold lstrip; rw [List.dropWhile_cons, ite_eq_left hc]
    · have e : ∀ m : T, lstrip (c :: m) = c :: m := fun m => by unfold lstrip; rw [List.dropWhile_cons, ite_eq_right hc]
      rw [ite_eq_right (fun x => hc x.2), e, e, rstrip_cons, ite_eq_right (fun x => hc x.2)]
theorem rstrip_idem (l : T) : rstrip (rstrip l) = rstrip l := by unfold rstrip; rw [List.reverse_reverse, dw_idem]
theorem strip_l (l : T) : strip (lstrip l) = strip l := by unfold strip lstrip; rw [dw_idem]
theorem strip_r (l : T) : strip (rstrip l) = strip l := by unfold strip; rw [strip_comm, rstrip_idem]
theorem lstrip_app (a b : T) (c : Nat) (hc : isSpace c = false) : lstrip (a ++ c :: b) = lstrip a ++ c :: b := by
  unfold lstrip
  induction a with
  | nil => simp [hc]
  | cons d a ih => rw [List.cons_append, List.dropWhile_cons, List.dropWhile_cons]; split
                   · exact ih
                   · rfl
theorem rstrip_app (a b : T) (c : Nat) (hc : isSpace c = false) : rstrip (a ++ c :: b) = a ++ c :: rstrip b := by
  induction a with
  | nil => rw [List.nil_append, rstrip_cons, ite_eq_right (fun h => by rw [hc] at h; cases h.2)]; rfl
  | cons d a ih => rw [List.cons_append, rstrip_cons, ih, ite_eq_right (fun h => by simp at h)]; rfl
/-- The grammar of a line: a name, a colon, a value, and a comment that starts with `#`. The name is taken in lower case, and both without the blanks around them. A line with no colon before the comment says nothing. -/
theorem dir_line (a b c : T) (h1 : 58 ∉ a) (h2 : 35 ∉ a) (h3 : 35 ∉ b) (h4 : c = [] ∨ c.head? = some 35) : dirOf (a ++ 58 :: b ++ c) = dirKV (lower (strip a)) (strip b) := by
  have e : noComment (a ++ 58 :: b ++ c) = a ++ 58 :: b := by
    unfold noComment
    have hx : ∀ x ∈ a ++ 58 :: b, (x != 35) = true := by
      intro x hx; simp only [bne_iff_ne]; rintro rfl
      simp only [List.mem_append, List.mem_cons] at hx
      rcases hx with h | h | h; exacts [h2 h, absurd h (by decide), h3 h]
    rw [List.takeWhile_append_of_pos hx]
    rcases h4 with rfl | h4
    · simp
    · cases c with
      | nil => simp
      | cons d c => cases h4; simp
  unfold dirOf
  rw [e]
  have hs : isSpace 58 = false := by decide
  unfold strip
  rw [lstrip_app a b 58 hs, rstrip_app _ b 58 hs]
  have h5 : 58 ∉ lstrip a := fun h => h1 ((List.dropWhile_suffix _).subset h)
  have h6 : ∀ x ∈ lstrip a, (x != 58) = true := fun x hx => by simp only [bne_iff_ne]; rintro rfl; exact h5 hx
  have : halves (lstrip a ++ 58 :: rstrip b) = [lstrip a, rstrip b] := by
    unfold halves; rw [ite_eq_left (by simp), List.takeWhile_append_of_pos h6, List.dropWhile_append_of_pos h6]; simp
  rw [this]; dsimp only
  have e1 := strip_l a; have e2 := strip_r b
  unfold strip at e1 e2
  rw [e1, e2]
theorem dir_none (a c : T) (h1 : 58 ∉ a) (h2 : 35 ∉ a) (h4 : c = [] ∨ c.head? = some 35) : dirOf (a ++ c) = .skip := by
  have e : noComment (a ++ c) = a := by
    unfold noComment
    have hx : ∀ x ∈ a, (x != 35) = true := fun x hx => by simp only [bne_iff_ne]; rintro rfl; exact h2 hx
    rw [List.takeWhile_append_of_pos hx]
    rcases h4 with rfl | h4
    · simp
    · cases c with
      | nil => simp
      | cons d c => cases h4; simp
  unfold dirOf
  rw [e]
  have : 58 ∉ strip a := fun h => h1 (mem_strip h)
  unfold halves; rw [ite_eq_right this]

/-! ### Groups -/

def isAgent : Dir → Bool | .agent _ => true | _ => false
/-- Lines that belong to no group -/
def inert : Dir → Bool | .map _ => true | .skip => true | _ => false
def mapOf : Dir → Option T | .map t => some t | _ => none
def okO : Except V V → Option V | .ok v => some v | .error _ => none
def ruleD : Dir → Option V | .rule b p => okO (newRule p b) | _ => none
def delayD : Dir → Option V | .delay t => if isDec (strip t) = true then some (numV' t) else none | _ => none
def rateD : Dir → Option V | .rate t => rateOf t | _ => none
/-- A group: the names of its agents, and what is said for them -/
abbrev Grp := List T × List Dir
/-- The entry of a group: its rules in their order (those that are not refused), and the last good delay and rate -/
def Grp.entry (g : Grp) : Ent := ⟨g.1, g.2.filterMap ruleD, (g.2.filterMap delayD).getLast?.getD .none, (g.2.filterMap rateD).getLast?.getD .none⟩
/-- `gs` are the groups of the lines: a group is one or more names of agents and then what is said for them until the next name; what comes before the first name belongs to none. Only the last group may say nothing. -/
structure Cut (ds pre : List Dir) (gs : List Grp) : Prop where
  all : ds.filter (fun d => !inert d) = pre ++ gs.flatMap fun g => g.1.map .agent ++ g.2
  pre : ∀ d ∈ pre, isAgent d = false
  names : ∀ g ∈ gs, g.1 ≠ []
  body : ∀ g ∈ gs, ∀ d ∈ g.2, isAgent d = false
  says : ∀ g ∈ gs.dropLast, g.2 ≠ []
theorem cut_ex (ds : List Dir) : ∃ pre gs, Cut ds pre gs := by
  have key : ∀ n (l : List Dir), l.length = n → ∃ (pre : List Dir) (gs : List Grp), l = (pre ++ gs.flatMap fun g : Grp => g.1.map .agent ++ g.2) ∧ (∀ d ∈ pre, isAgent d = false) ∧ (∀ g ∈ gs, g.1 ≠ []) ∧ (∀ g ∈ gs, ∀ d ∈ g.2, isAgent d = false) ∧ ∀ g ∈ gs.dropLast, g.2 ≠ [] := by
    intro n
    induction n with
    | zero => intro l h; exact ⟨[], [], by simpa using h, by simp, by simp, by simp, by simp⟩
    | succ n ih =>
      intro l h
      rcases List.eq_nil_or_concat l with rfl | ⟨l, d, rfl⟩
      · simp at h
      · obtain ⟨pre, gs, rfl, h1, h2, h3, h4⟩ := ih l (by simpa using h)
        rcases List.eq_nil_or_concat gs with rfl | ⟨gs, g, rfl⟩
        · cases hd : isAgent d with
          | false => exact ⟨pre ++ [d], [], by simp, by intro x hx; rcases List.mem_append.1 hx with h | h; exacts [h1 x h, by simp at h; subst h; exact hd], by simp, by simp, by simp⟩
          | true =>
            cases d <;> cases hd
            rename_i t
            exact ⟨pre, [([t], [])], by simp, h1, by simp, by simp, by simp⟩
        · simp only [List.concat_eq_append, List.dropLast_concat, List.mem_append, List.mem_singleton] at h2 h3 h4 ⊢
          cases hd : isAgent d with
          | false =>
            refine ⟨pre, gs ++ [(g.1, g.2 ++ [d])], by simp, h1, ?_, ?_, by simpa using h4⟩
            · intro x hx; simp only [List.mem_append, List.mem_singleton] at hx; rcases hx with h | rfl; exacts [h2 x (.inl h), h2 g (.inr rfl)]
            · intro x hx; simp only [List.mem_append, List.mem_singleton] at hx; rcases hx with h | rfl
              · exact h3 x (.inl h)
              · intro y hy; rcases List.mem_append.1 hy with h | h; exacts [h3 g (.inr rfl) y h, by simp at h; subst h; exact hd]
          | true =>
            cases d <;> cases hd
            rename_i t
            by_cases h5 : g.2 = []
            · refine ⟨pre, gs ++ [(g.1 ++ [t], [])], by simp [h5], h1, ?_, ?_, by simpa using h4⟩
              · intro x hx; simp only [List.mem_append, List.mem_singleton] at hx; rcases hx with h | rfl; exacts [h2 x (.inl h), by simp]
              · intro x hx; simp only [List.mem_append, List.mem_singleton] at hx; rcases hx with h | rfl; exacts [h3 x (.inl h), by simp]
            · refine ⟨pre, gs ++ [g, ([t], [])], by simp, h1, ?_, ?_, ?_⟩
              · intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with h | rfl | rfl; exacts [h2 x (.inl h), h2 _ (.inr rfl), by simp]
              · intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with h | rfl | rfl; exacts [h3 x (.inl h), h3 _ (.inr rfl), by simp]
              · rw [show gs ++ [g, ([t], [])] = (gs ++ [g]) ++ [([t], [])] by simp, List.dropLast_concat]
                intro x hx; simp only [List.mem_append, List.mem_singleton] at hx; rcases hx with h | rfl; exacts [h4 x h, h5]
  obtain ⟨pre, gs, h1, h2, h3, h4, h5⟩ := key _ _ rfl
  exact ⟨pre, gs, h1, h2, h3, h4, h5⟩

/-! ### The steps of the parser give the groups -/

def run1 (ds : List Dir) (p : Int × Ps) : Int × Ps := ds.foldl (fun p d => act p.1 p.2 d) p
theorem run1_app (a b : List Dir) (p) : run1 (a ++ b) p = run1 b (run1 a p) := List.foldl_append ..
/-- Lines that belong to no group only add site maps. -/
def InertOk (ds : List Dir) (k : Int) (s s' : Ps) : Prop := (run1 ds (k, s)).1 = (run1 (ds.filter fun d => !inert d) (k, s')).1 ∧
    (run1 ds (k, s)).2.cur = (run1 (ds.filter fun d => !inert d) (k, s')).2.cur ∧ (run1 ds (k, s)).2.added = (run1 (ds.filter fun d => !inert d) (k, s')).2.added ∧
    (run1 ds (k, s)).2.maps = s.maps ++ ds.filterMap mapOf ∧ (run1 ds (k, s)).2.stamped = s.stamped
theorem run1_inert (ds : List Dir) : ∀ (k : Int) (s s' : Ps), s.cur = s'.cur → s.added = s'.added → InertOk ds k s s' := by
  induction ds with
  | nil => intro k s s' h1 h2; exact ⟨rfl, h1, h2, by simp [run1], rfl⟩
  | cons d ds ih =>
    intro k s s' h1 h2
    have go : ∀ (hd : inert d = false) (h3 : mapOf d = none), (act k s d).1 = (act k s' d).1 → (act k s d).2.cur = (act k s' d).2.cur → (act k s d).2.added = (act k s' d).2.added → (act k s d).2.maps = s.maps → (act k s d).2.stamped = s.stamped → InertOk (d :: ds) k s s' :=
      fun hd h3 a1 a2 a3 a4 a5 => by
        have := ih (act k s' d).1 (act k s d).2 (act k s' d).2 a2 a3
        unfold InertOk at this ⊢
        rw [← a1, a4, a5] at this
        rw [List.filter_cons, List.filterMap_cons, h3]
        simp only [hd, Bool.not_false, ite_true]
        unfold run1 at this ⊢
        rw [List.foldl_cons, List.foldl_cons]
        dsimp only
        rw [show act k s' d = ((act k s d).1, (act k s' d).2) by rw [a1]]
        exact this
    cases d with
    | agent t => refine go rfl rfl ?_ ?_ ?_ ?_ ?_ <;> unfold act <;> dsimp only <;> split <;> simp only [h1, h2]
    | rule b p => refine go rfl rfl ?_ ?_ ?_ ?_ ?_ <;> unfold act addRule <;> dsimp only <;> split <;> (try split) <;> simp only [h1, h2]
    | delay t => refine go rfl rfl ?_ ?_ ?_ ?_ ?_ <;> unfold act addDelay <;> dsimp only <;> split <;> (try split) <;> simp only [h1, h2]
    | rate t => refine go rfl rfl ?_ ?_ ?_ ?_ ?_ <;> unfold act addRate <;> dsimp only <;> split <;> (try split) <;> simp only [h1, h2]
    | map t =>
      have := ih k { s with maps := s.maps ++ [t] } s' h1 h2
      refine ⟨this.1, this.2.1, this.2.2.1, ?_, this.2.2.2.2⟩
      refine this.2.2.2.1.trans ?_
      simp [mapOf]
    | skip => exact ih k s s' h1 h2
theorem run1_pre (ds : List Dir) (h : ∀ d ∈ ds, isAgent d = false) (hi : ∀ d ∈ ds, inert d = false) (s : Ps) : run1 ds (0, s) = (0, s) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have h1 := ih (fun x hx => h x (by simp [hx])) (fun x hx => hi x (by simp [hx]))
    have h2 := h d (by simp); have h3 := hi d (by simp)
    unfold run1 at h1 ⊢
    rw [List.foldl_cons]
    cases d <;> first | (cases h2; done) | (cases h3; done) | exact h1
theorem last_opt (a b : Option V) (l : List V) : ((match a with | some x => x :: l | none => l).getLast?.getD (b.getD .none)) = l.getLast?.getD (match a with | some x => x | none => b.getD .none) := by
  cases a with
  | none => rfl
  | some x => cases l <;> simp [List.getLast?_cons]
theorem run1_body (ds : List Dir) : (∀ d ∈ ds, isAgent d = false) → (∀ d ∈ ds, inert d = false) → ∀ (k : Int) (s : Ps), k ≠ 0 →
    (run1 ds (k, s)).1 = (if ds = [] then k else 2) ∧ (run1 ds (k, s)).2.added = s.added ∧
    (run1 ds (k, s)).2.cur = ⟨s.cur.agents, s.cur.rules ++ ds.filterMap ruleD, (ds.filterMap delayD).getLast?.getD s.cur.delay, (ds.filterMap rateD).getLast?.getD s.cur.rate⟩ := by
  induction ds with
  | nil => intro _ _ k s _; exact ⟨rfl, rfl, by simp [run1]⟩
  | cons d ds ih =>
    intro h hi k s hk
    have h2 := h d (by simp); have h3 := hi d (by simp)
    have h1 := ih (fun x hx => h x (by simp [hx])) (fun x hx => hi x (by simp [hx])) 2 (act k s d).2 (by decide)
    have e : run1 (d :: ds) (k, s) = run1 ds (2, (act k s d).2) := by
      unfold run1; rw [List.foldl_cons]; congr 1
      cases d <;> first | (cases h2; done) | (cases h3; done) | (show act k s _ = _; unfold act; simp only [ite_eq_right hk])
    rw [e]
    refine ⟨by rw [h1.1]; split <;> simp, h1.2.1.trans ?_, h1.2.2.trans ?_⟩
    · cases d <;> first | (cases h2; done) | (cases h3; done) | (unfold act; simp only [ite_eq_right hk]; first | (unfold addRule; split <;> rfl) | (unfold addDelay; split <;> rfl) | (unfold addRate; split <;> rfl))
    · cases d with
      | agent _ => cases h2
      | map _ => cases h3
      | skip => cases h3
      | rule b p =>
        simp only [act, ite_eq_right hk, addRule, List.filterMap_cons, ruleD, delayD, rateD]
        cases newRule p b <;> simp [okO]
      | delay t =>
        simp only [act, ite_eq_right hk, addDelay, List.filterMap_cons, ruleD, delayD, rateD]
        by_cases h5 : isDec (strip t) = true
        · simp only [ite_eq_left h5]; congr 1; cases ds.filterMap delayD <;> simp [List.getLast?_cons]
        · simp only [ite_eq_right h5]
      | rate t =>
        simp only [act, ite_eq_right hk, addRate, List.filterMap_cons, ruleD, delayD, rateD]
        cases rateOf t with
        | none => rfl
        | some r => simp only; congr 1; cases ds.filterMap rateD <;> simp [List.getLast?_cons]
theorem run1_names (ns : List T) : ∀ (s : Ps), run1 (ns.map .agent) (1, s) = (1, { s with cur := { s.cur with agents := s.cur.agents ++ ns } }) := by
  induction ns with
  | nil => intro s; simp [run1]
  | cons a ns ih =>
    intro s
    have := ih { s with cur := { s.cur with agents := s.cur.agents ++ [a] } }
    unfold run1 at this ⊢
    rw [List.map_cons, List.foldl_cons]
    refine Eq.trans ?_ (this.trans ?_)
    · rfl
    · simp
def E0 : Ent := ⟨[], [], .none, .none⟩
/-- One group, from the start or after a group that says something -/
theorem run1_group (g : Grp) (h1 : g.1 ≠ []) (h2 : ∀ d ∈ g.2, isAgent d = false) (h3 : ∀ d ∈ g.2, inert d = false) (k : Int) (s : Ps) (hk : k = 2 ∨ (k = 0 ∧ s.cur = E0)) :
    let r := run1 (g.1.map .agent ++ g.2) (k, s)
    r.1 = (if g.2 = [] then 1 else 2) ∧ r.2.cur = g.entry ∧ r.2.added = if k = 2 then s.added ++ [s.cur] else s.added := by
  obtain ⟨ns, bs⟩ := g
  cases ns with
  | nil => exact absurd rfl h1
  | cons a ns =>
    dsimp only at h2 h3 ⊢
    have e : ∃ s1 : Ps, run1 ((a :: ns).map .agent) (k, s) = (1, s1) ∧ s1.cur = ⟨a :: ns, [], .none, .none⟩ ∧ s1.added = if k = 2 then s.added ++ [s.cur] else s.added := by
      rcases hk with rfl | ⟨rfl, hc⟩
      · exact ⟨_, run1_names ns { s with added := s.added ++ [s.cur], cur := ⟨[a], [], .none, .none⟩ }, rfl, rfl⟩
      · refine ⟨_, run1_names ns { s with cur := { s.cur with agents := s.cur.agents ++ [a] } }, ?_, rfl⟩
        rw [hc]; rfl
    obtain ⟨s1, e1, e2, e3⟩ := e
    rw [run1_app, e1]
    obtain ⟨h4, h5, h6⟩ := run1_body bs h2 h3 1 s1 (by decide)
    refine ⟨h4, h6.trans ?_, h5.trans e3⟩
    rw [e2]; simp [Grp.entry]
theorem run1_groups (gs : List Grp) : (∀ g ∈ gs, g.1 ≠ []) → (∀ g ∈ gs, ∀ d ∈ g.2, isAgent d = false) → (∀ g ∈ gs, ∀ d ∈ g.2, inert d = false) → (∀ g ∈ gs.dropLast, g.2 ≠ []) → ∀ (k : Int) (s : Ps), k = 2 ∨ (k = 0 ∧ s.cur = E0) →
    let r := run1 (gs.flatMap fun g => g.1.map .agent ++ g.2) (k, s)
    (if r.1 = 0 then r.2.added else r.2.added ++ [r.2.cur]) = (if k = 2 then s.added ++ [s.cur] else s.added) ++ gs.map Grp.entry := by
  induction gs with
  | nil => intro _ _ _ _ k s hk; rcases hk with rfl | ⟨rfl, _⟩ <;> simp [run1]
  | cons g gs ih =>
    intro h1 h2 h3 h4 k s hk
    dsimp only
    rw [List.flatMap_cons, run1_app]
    obtain ⟨a1, a2, a3⟩ := run1_group g (h1 g (by simp)) (h2 g (by simp)) (h3 g (by simp)) k s hk
    generalize run1 (g.1.map .agent ++ g.2) (k, s) = r at *
    obtain ⟨r1, r2⟩ := r
    dsimp only at a1 a2 a3
    cases gs with
    | nil =>
      have : r1 ≠ 0 := by rw [a1]; split <;> decide
      simp [run1, this, a2, a3]
    | cons g2 gs =>
      have h5 : g.2 ≠ [] := h4 g (by simp)
      rw [ite_eq_right h5] at a1
      have := ih (fun x hx => h1 x (by simp [hx])) (fun x hx => h2 x (by simp [hx])) (fun x hx => h3 x (by simp [hx])) (fun x hx => h4 x (by rw [List.dropLast_cons_cons]; simp [hx])) r1 r2 (.inl a1)
      dsimp only at this
      rw [this, a2, a3, ite_eq_left a1]; simp
theorem fold_run1 (lines : List T) : ∀ (k : Int) (s s' : Ps), Same s s' → (((lines.map V.str).foldl stepL ((.name "entry", .int k), s)).1.2 = .int (run1 (lines.map dirOf) (k, s')).1) ∧ Same ((lines.map V.str).foldl stepL ((.name "entry", .int k), s)).2 (run1 (lines.map dirOf) (k, s')).2 := by
  induction lines with
  | nil => intro k s s' h; exact ⟨rfl, h⟩
  | cons t lines ih =>
    intro k s s' h
    have h1 := act_same k { s with line := lineOf t s.line } s' (dirOf t) ⟨h.1, h.2, h.3, h.4⟩
    have := ih (act k s' (dirOf t)).1 _ _ h1.2
    rw [← h1.1] at this
    unfold run1 at this ⊢
    simp only [List.map_cons, List.foldl_cons]
    rw [show act (k, s').1 (k, s').2 (dirOf t) = ((act k { s with line := lineOf t s.line } (dirOf t)).1, (act k s' (dirOf t)).2) by rw [h1.1]]
    exact this
/-- `parse` gives `_add_entry` the entries of the groups, in their order, keeps the site maps, and calls `modified()`. -/
theorem parse_groups (n : Nat) (lines : List T) (hl : ∀ t ∈ lines, Sane t) (hn : lines.length < n) (s : Ps) :
    ∃ s', rpParse Wps n (.name "self", .lst (lines.map .str)) s = (.ok .none, s') ∧ s'.stamped = true ∧ s'.maps = s.maps ++ (lines.map dirOf).filterMap mapOf ∧
      ∀ pre gs, Cut (lines.map dirOf) pre gs → s'.added = s.added ++ gs.map Grp.entry := by
  obtain ⟨s', h1, h2⟩ := parse_v n lines hl hn s
  refine ⟨s', h1, ?_⟩
  obtain ⟨a1, a2⟩ := fold_run1 lines 0 { s with cur := ⟨[], [], .none, .none⟩, stamped := true } _ (Same.rfl _)
  dsimp only at h2
  rw [a1] at h2
  obtain ⟨b1, b2, b3, b4, b5⟩ := run1_inert (lines.map dirOf) 0 { s with cur := ⟨[], [], .none, .none⟩, stamped := true } _ rfl rfl
  refine ⟨?_, ?_, fun pre gs hc => ?_⟩
  · rw [h2.4]; split <;> exact a2.4.trans b5
  · rw [h2.3]; split <;> exact a2.3.trans b4
  · have hi : ∀ d ∈ pre ++ gs.flatMap (fun g => g.1.map .agent ++ g.2), inert d = false := fun d hd => by
      rw [← hc.all] at hd; simpa using (List.mem_filter.1 hd).2
    rw [hc.all, run1_app, run1_pre pre hc.pre (fun d hd => hi d (by simp [hd]))] at b1 b2 b3
    have := run1_groups gs hc.names hc.body (fun g hg d hd => hi d (by simp only [List.mem_append, List.mem_flatMap]; exact .inr ⟨g, hg, .inr hd⟩)) hc.says 0 { s with cur := ⟨[], [], .none, .none⟩, stamped := true } (.inr ⟨rfl, rfl⟩)
    dsimp only at this
    rw [ite_eq_right (by decide : ¬(0 : Int) = 2)] at this
    rw [← this, h2.2, ← b1, ← b2, ← b3]
    simp only [stOf]
    generalize run1 (lines.map dirOf) (0, { s with cur := ⟨[], [], .none, .none⟩, stamped := true }) = q at *
    by_cases hz : q.1 = 0
    · simp only [hz, ite_true]; exact a2.2
    · simp only [hz, ite_false]; rw [a2.2, a2.1]
end PyLean.CoreLibs.ValMod.Web
