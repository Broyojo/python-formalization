import PyLean.CoreLibs.ValMod.Big
import PyLean.CoreLibs.ValMod.Policy
import PyLean.CoreLibs.NetMod.RqHttp

/-! `urllib.request.parse_http_list` on actual texts -/

namespace PyLean.CoreLibs.ValMod.Web

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.NetMod
open PyLean.CoreLibs.EmailMod (overE)
open PyLean.CoreLibs.Cli (raise cs bind_run pure_run raise_run)

/-! ### parse_http_list -/

def chars (t : T) : List V := t.map fun c => .str [c]
def cellL (P : Cells) (v : V) : Option (List V) := (cellOf v).bind (P[·]?)
def hlT (n : String) (a : List V) : Option M1 := match n, a with
  | "iter(_)", [.str t] => some (newCell (chars t))
  | "iter(_)", [c] => some fun s => match cellL s.cells c with | some l => newCell l s | none => unmodelled s
  | _, _ => none
table hlT
abbrev Whl : World St V := vX (also hlT txt) cmps
/-- One character: the part so far, whether the last one was an escape, whether a quotation is open, and the parts that are finished -/
structure HL where
  part : T
  esc : Bool
  quote : Bool
  done : List T
def HL.step (s : HL) (c : Nat) : HL :=
  if s.esc then { s with part := s.part ++ [c], esc := false }
  else if s.quote then (if c = 92 then { s with esc := true } else { s with part := s.part ++ [c], quote := c != 34 })
  else if c = 44 then { s with part := [], done := s.done ++ [s.part] }
  else { s with part := s.part ++ [c], quote := c == 34 }
def HL.em (P : Cells) (s : HL) : (V × V × V) × Cells := ((.str s.part, .bool s.esc, .bool s.quote), P ++ [s.done.map .str])
def HL.out (s : HL) : List T := (if s.part = [] then s.done else s.done ++ [s.part]).map strip
theorem modify_mid (f : List V → List V) (x : List V) (c : Cells) : ∀ P : Cells, (P ++ x :: c).modify P.length f = P ++ f x :: c := by
  intro P; induction P with
  | nil => rfl
  | cons a P ih => simp only [List.cons_append, List.length_cons, List.modify_succ_cons, ih]
theorem app_v (P : Cells) (x : List V) (c : Cells) (A : List (String × V)) (v : V) : ((also iterT (also hlT txt) "_.append(_)" [cellV P.length, v]).getD unmodelled : M1) ⟨A, P ++ x :: c⟩ = (.ok .none, ⟨A, P ++ (x ++ [v]) :: c⟩) := by
  have hc : cellOf (cellV P.length) = some P.length := by simp [cellOf, cellV]
  unfold also; simp only [iterT, hc]; show (Except.ok V.none, (⟨A, (P ++ x :: c).modify P.length (· ++ [v])⟩ : St)) = _; rw [modify_mid]
theorem emptyD0 (t : T) : t.isEmpty = decide (t = []) := by cases t <;> rfl
theorem em_len (P : Cells) (s : HL) : (HL.em P s).2.length = (P ++ [[]]).length := by simp [HL.em]
def charOf : V → Nat | .str [c] => c | _ => 0
theorem fold_chars (t : T) : ∀ s : HL, (chars t).foldl (fun s x => s.step (charOf x)) s = t.foldl HL.step s := by
  induction t with
  | nil => intro s; rfl
  | cons c t ih => intro s; exact ih _
theorem fold_strip (l : List T) : ∀ b : List V, (l.map V.str).foldl (fun b x => b ++ [match x with | .str t => .str (strip t) | v => v]) b = b ++ (l.map strip).map .str := by
  induction l with
  | nil => simp
  | cons a l ih => intro b; simp only [List.map_cons, List.foldl_cons, ih]; simp
theorem done_len (t : T) : ∀ s : HL, (t.foldl HL.step s).done.length ≤ s.done.length + t.length := by
  induction t with
  | nil => intro s; simp
  | cons c t ih =>
    intro s
    have h := ih (s.step c)
    have h1 : (s.step c).done.length ≤ s.done.length + 1 := by unfold HL.step; repeat' split
                                                               all_goals simp
    simp only [List.foldl_cons, List.length_cons]; omega
theorem httpList_v (n : Nat) (t : T) (hn : t.length + 1 < n) : Gives (rqHttpList Whl n (.str t)) (.lst ((t.foldl HL.step ⟨[], false, false, []⟩).out.map .str)) := fun s => by
  obtain ⟨A, P⟩ := s
  unfold rqHttpList
  have h0 : ((also iterT (also hlT txt) "[]" []).getD unmodelled : M1) ⟨A, P⟩ = (.ok (cellV P.length), ⟨A, P ++ [[]]⟩) := rfl
  rw [bind_run, x_call, h0]
  dsimp only
  rw [bind_run, joined]
  rw [show ((Whl.s "", Whl.bool false, Whl.bool false) : V × V × V) = (HL.em P ⟨[], false, false, []⟩).1 from rfl]
  rw [Exists.choose_spec (over_sim (l := also hlT txt) (t := cmps) (g := []) (e := {}) n (.str t) (chars t) A (P ++ [[]]) rfl (by simp [chars]; omega) ⟨[], false, false, []⟩ _ (fun st => st) (HL.em P) (fun s x => s.step (charOf x)) rfl (em_len P) (by
    intro s x hx r c
    obtain ⟨k, _, rfl⟩ := List.mem_map.1 hx
    obtain ⟨p, e, q, d⟩ := s
    have h1 := app_v P (d.map .str) (r :: c) A (.str p)
    simp only [HL.em, List.append_assoc, List.singleton_append, charOf]
    refine ⟨c, ?_⟩
    cases e <;> cases q <;> by_cases k1 : k = 92 <;> by_cases k2 : k = 34 <;> by_cases k3 : k = 44 <;>
      first
        | omega
        | (run2 [↓h1, k1, k2, k3, joined, show cs "\\" = [92] from rfl, show cs "," = [44] from rfl, show cs "\"" = [34] from rfl, HL.step, List.map_append, List.map_cons, List.map_nil]; try simp [k1, k2, k3, joined, pure_run, bind_run])

    all_goals first | rfl | (simp only [show (k != 34) = true by simp [k2]]; rfl)))]
  generalize (Exists.choose _ : Cells) = c0
  rw [fold_chars]
  have hlen0 := done_len t ⟨[], false, false, []⟩
  generalize t.foldl HL.step ⟨[], false, false, []⟩ = f at hlen0 ⊢
  obtain ⟨p, e, q, d⟩ := f
  have last : ∀ (l : List T) (c0 : Cells), l.length < n → ∃ c, overE Whl n (cellV P.length) ([] : List V) (fun acc part => do
        let x6 ← Whl.call "_.strip()" [part]
        pure (Sum.inl (acc ++ [x6]))) (fun acc => Whl.lst acc) ⟨A, P ++ l.map .str :: c0⟩ = (.ok (.lst ((l.map strip).map .str)), ⟨A, P ++ c⟩) := by
    intro l c0 hl
    have hc : cellOf (cellV P.length) = some P.length := by simp [cellOf, cellV]
    obtain ⟨c, h⟩ := over_sim (l := also hlT txt) (t := cmps) (g := []) (e := {}) n (cellV P.length) (l.map .str) A (P ++ l.map .str :: c0) (by
        have h1 : ((also iterT (also hlT txt) "iter(_)" [cellV P.length]).getD unmodelled : M1) = fun s => match cellL s.cells (cellV P.length) with | some l => newCell l s | none => unmodelled s := rfl
        rw [h1]
        have h2 : cellL (P ++ l.map V.str :: c0) (cellV P.length) = some (l.map .str) := by unfold cellL; rw [hc]; simp
        simp only [h2]; rfl) (by simpa using hl) ([] : List V) (fun acc part => do
        let x6 ← Whl.call "_.strip()" [part]
        pure (Sum.inl (acc ++ [x6]))) (fun acc => Whl.lst acc) (fun b => (b, P ++ l.map .str :: c0)) (fun b x => b ++ [match x with | .str t => .str (strip t) | v => v]) rfl (fun _ => rfl) (by
        intro b x hx r c
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hx
        exact ⟨c, by run []⟩)
    rw [fold_strip] at h
    exact ⟨l.map .str :: c0 ++ c, by rw [h]; simp only [List.append_assoc]; rfl⟩
  unfold HL.out
  dsimp only [HL.em]
  have hlen : (if p = [] then d else d ++ [p]).length < n := by
    simp at hlen0; split <;> (try simp) <;> omega
  by_cases hp : p = []
  · subst hp
    obtain ⟨c, h⟩ := last d c0 (by simpa using hlen)
    refine ⟨c, ?_⟩
    try simp only [List.append_assoc, List.singleton_append]
    run2 [joined, emptyD0, decide_true]
    exact h
  · have h1 := app_v P (d.map .str) c0 A (.str p)
    obtain ⟨c, h⟩ := last (d ++ [p]) c0 (by simpa [hp] using hlen)
    refine ⟨c, ?_⟩
    rw [List.map_append, List.map_cons, List.map_nil] at h
    simp only [List.append_assoc, List.singleton_append, hp, ite_false]
    run2 [joined, ↓h1, emptyD0, hp, decide_false]
    exact h

/-! ### The grammar -/

/-- `Quo q o`: the text `q` inside of quotation marks stands for `o`: a backslash is dropped and what follows it stays, whatever it is. -/
inductive Quo : T → T → Prop
  | nil : Quo [] []
  | char (c : Nat) (q o : T) (h : c ≠ 34 ∧ c ≠ 92) (r : Quo q o) : Quo (c :: q) (c :: o)
  | pair (c : Nat) (q o : T) (r : Quo q o) : Quo (92 :: c :: q) (c :: o)
/-- `Item r o`: an item, with quotations that are closed. Outside of them a backslash is a character like others. -/
inductive Item : T → T → Prop
  | nil : Item [] []
  | char (c : Nat) (r o : T) (h : c ≠ 34 ∧ c ≠ 44) (i : Item r o) : Item (c :: r) (c :: o)
  | quoted (q oq r o : T) (h : Quo q oq) (i : Item r o) : Item (34 :: q ++ 34 :: r) (34 :: oq ++ 34 :: o)
/-- The items of a text: divided by commas; an empty one at the end does not count; a quotation without an end goes to the end of the text, and a backslash there is dropped. -/
inductive Items : T → List T → Prop
  | last (r o : T) (h : Item r o) : Items r (if o = [] then [] else [o])
  | open' (r o q oq e : T) (h : Item r o) (h2 : Quo q oq) (he : e = [] ∨ e = [92]) : Items (r ++ 34 :: q ++ e) [o ++ 34 :: oq]
  | cons (r o t : T) (l : List T) (h : Item r o) (h2 : Items t l) : Items (r ++ 44 :: t) (o :: l)
theorem quo_run {q o : T} (h : Quo q o) : ∀ p d t, (q ++ t).foldl HL.step ⟨p, false, true, d⟩ = t.foldl HL.step ⟨p ++ o, false, true, d⟩ := by
  induction h with
  | nil => intro p d t; simp
  | char c q o h r ih =>
    intro p d t
    have : HL.step ⟨p, false, true, d⟩ c = ⟨p ++ [c], false, true, d⟩ := by simp [HL.step, h.1, h.2]
    rw [List.cons_append, List.foldl_cons, this, ih]; simp
  | pair c q o r ih =>
    intro p d t
    have : HL.step (HL.step ⟨p, false, true, d⟩ 92) c = ⟨p ++ [c], false, true, d⟩ := by simp [HL.step]
    rw [List.cons_append, List.cons_append, List.foldl_cons, List.foldl_cons, this, ih]; simp
theorem item_run {r o : T} (h : Item r o) : ∀ p d t, (r ++ t).foldl HL.step ⟨p, false, false, d⟩ = t.foldl HL.step ⟨p ++ o, false, false, d⟩ := by
  induction h with
  | nil => intro p d t; simp
  | char c r o h i ih =>
    intro p d t
    have : HL.step ⟨p, false, false, d⟩ c = ⟨p ++ [c], false, false, d⟩ := by simp [HL.step, h.1, h.2]
    rw [List.cons_append, List.foldl_cons, this, ih]; simp
  | quoted q oq r o h i ih =>
    intro p d t
    have h1 : HL.step ⟨p, false, false, d⟩ 34 = ⟨p ++ [34], false, true, d⟩ := by simp [HL.step]
    have h2 : HL.step ⟨p ++ [34] ++ oq, false, true, d⟩ 34 = ⟨p ++ [34] ++ oq ++ [34], false, false, d⟩ := by simp [HL.step]
    rw [show 34 :: q ++ 34 :: r ++ t = 34 :: (q ++ 34 :: (r ++ t)) by simp, List.foldl_cons, h1, quo_run h, List.foldl_cons, h2, ih]; simp
theorem items_run {t : T} {l : List T} (h : Items t l) : ∀ d, (t.foldl HL.step ⟨[], false, false, d⟩).out = (d ++ l).map strip := by
  induction h with
  | last r o h =>
    intro d
    have := item_run h [] d []
    rw [List.append_nil] at this
    rw [this]; simp only [HL.out, List.foldl_nil, List.nil_append]
    by_cases ho : o = [] <;> simp [ho]
  | open' r o q oq e h h2 he =>
    intro d
    have h1 : HL.step ⟨[] ++ o, false, false, d⟩ 34 = ⟨o ++ [34], false, true, d⟩ := by simp [HL.step]
    rw [show r ++ 34 :: q ++ e = r ++ (34 :: (q ++ e)) by simp, item_run h, List.foldl_cons, h1, quo_run h2]
    rcases he with rfl | rfl <;> simp [HL.out, HL.step]
  | cons r o t l h h2 ih =>
    intro d
    have h1 : HL.step ⟨[] ++ o, false, false, d⟩ 44 = ⟨[], false, false, d ++ [o]⟩ := by simp [HL.step]
    rw [item_run h, List.foldl_cons, h1, ih]; simp
theorem quo_total : ∀ (n : Nat) (q : T), q.length ≤ n → ∃ a oa r, Quo a oa ∧ (q = a ++ 34 :: r ∨ (q = a ++ r ∧ (r = [] ∨ r = [92]))) := by
  intro n
  induction n with
  | zero => intro q h; have : q = [] := List.length_eq_zero_iff.1 (by omega); subst this; exact ⟨[], [], [], .nil, .inr ⟨rfl, .inl rfl⟩⟩
  | succ n ih =>
    intro q h
    match q with
    | [] => exact ⟨[], [], [], .nil, .inr ⟨rfl, .inl rfl⟩⟩
    | c :: q =>
      by_cases h1 : c = 34
      · subst h1; exact ⟨[], [], q, .nil, .inl rfl⟩
      · by_cases h2 : c = 92
        · subst h2
          match q with
          | [] => exact ⟨[], [], [92], .nil, .inr ⟨rfl, .inr rfl⟩⟩
          | c :: q =>
            obtain ⟨a, oa, r, ha, hq⟩ := ih q (by simp at h; omega)
            refine ⟨92 :: c :: a, c :: oa, r, .pair c a oa ha, ?_⟩
            rcases hq with hq | ⟨hq, hr⟩
            · exact .inl (by rw [hq]; rfl)
            · exact .inr ⟨by rw [hq]; rfl, hr⟩
        · obtain ⟨a, oa, r, ha, hq⟩ := ih q (by simp at h; omega)
          refine ⟨c :: a, c :: oa, r, .char c a oa ⟨h1, h2⟩ ha, ?_⟩
          rcases hq with hq | ⟨hq, hr⟩
          · exact .inl (by rw [hq]; rfl)
          · exact .inr ⟨by rw [hq]; rfl, hr⟩
/-- An item at the start of the text, up to the end, a comma or a quotation without an end -/
theorem item_total : ∀ (n : Nat) (t : T), t.length ≤ n → ∃ r o t', Item r o ∧ (t = r ∨ t = r ++ 44 :: t' ∨ ∃ q oq e, t = r ++ 34 :: q ++ e ∧ Quo q oq ∧ (e = [] ∨ e = [92])) := by
  intro n
  induction n with
  | zero => intro t h; have : t = [] := List.length_eq_zero_iff.1 (by omega); subst this; exact ⟨[], [], [], .nil, .inl rfl⟩
  | succ n ih =>
    intro t h
    match t with
    | [] => exact ⟨[], [], [], .nil, .inl rfl⟩
    | c :: t =>
      by_cases h1 : c = 44
      · subst h1; exact ⟨[], [], t, .nil, .inr (.inl rfl)⟩
      · by_cases h2 : c = 34
        · subst h2
          obtain ⟨a, oa, r, ha, hq⟩ := quo_total _ t (Nat.le_refl _)
          rcases hq with rfl | ⟨rfl, hr⟩
          · obtain ⟨r2, o, t', hi, hc⟩ := ih r (by simp at h; omega)
            refine ⟨34 :: a ++ 34 :: r2, _, t', .quoted a oa r2 o ha hi, ?_⟩
            rcases hc with rfl | rfl | ⟨q, oq, e, rfl, hq, he⟩
            · exact .inl (by simp)
            · exact .inr (.inl (by simp))
            · exact .inr (.inr ⟨q, oq, e, by simp, hq, he⟩)
          · exact ⟨[], [], [], .nil, .inr (.inr ⟨a, oa, r, by simp, ha, hr⟩)⟩
        · obtain ⟨r2, o, t', hi, hc⟩ := ih t (by simp at h; omega)
          refine ⟨c :: r2, c :: o, t', .char c r2 o ⟨h2, h1⟩ hi, ?_⟩
          rcases hc with rfl | rfl | ⟨q, oq, e, rfl, hq, he⟩
          · exact .inl rfl
          · exact .inr (.inl rfl)
          · exact .inr (.inr ⟨q, oq, e, rfl, hq, he⟩)
theorem items_total : ∀ (n : Nat) (t : T), t.length ≤ n → ∃ l, Items t l := by
  intro n
  induction n with
  | zero => intro t h; have : t = [] := List.length_eq_zero_iff.1 (by omega); subst this; exact ⟨_, .last [] [] .nil⟩
  | succ n ih =>
    intro t h
    obtain ⟨r, o, t', hi, hc⟩ := item_total _ t (Nat.le_refl _)
    rcases hc with rfl | rfl | ⟨q, oq, e, rfl, hq, he⟩
    · exact ⟨_, .last _ _ hi⟩
    · obtain ⟨l, hl⟩ := ih t' (by simp at h; omega)
      exact ⟨_, .cons _ _ _ _ hi hl⟩
    · exact ⟨_, .open' _ _ _ _ _ hi hq he⟩
/-- For every text there is a list by the grammar, and the function gives its items without the white space around them; so there is one such list only, but for that white space. -/
theorem httpList_is (n : Nat) (t : T) (hn : t.length + 1 < n) : (∃ l, Items t l) ∧ ∀ l, Items t l → Gives (rqHttpList Whl n (.str t)) (.lst ((l.map strip).map .str)) :=
  ⟨items_total _ t (Nat.le_refl _), fun l hl => by have := httpList_v n t hn; rwa [items_run hl [], List.nil_append] at this⟩
end PyLean.CoreLibs.ValMod.Web
