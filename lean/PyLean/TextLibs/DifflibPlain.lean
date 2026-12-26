import PyLean.TextLibs.DifflibGen
import PyLean.TextLibs.DifflibTextProps

/-!
`unified_diff` and `context_diff` on lists of `str` with `str` arguments: the generators of `DifflibGen.lean` yield the lines
of `unifiedDiff` and `contextDiff` in `DifflibText.lean`, so what `DifflibTextProps.lean` says of those holds of them. And two
equal lists give no line.
-/

namespace PyLean.TextLibs.Difflib

open PyLean
open PyLean.CoreLibs.Functools.Eff (EM raise bind_run pure_run raise_run ite_run)

/-! ### Equal sequences -/

section
variable {α : Type}

theorem make_setUp {o : Ops α} {a b : List α} (L : Lawful o (a ++ b)) (auto : Bool) :
    ∃ s, makeO o none a b auto = .ok s ∧ SetUp o a b (fun _ => false) auto s ∧ s.blocks = none ∧ s.opcodes = none := by
  have Lb : Lawful o b :=
    ⟨fun x h => L.hash_ok x (mem_right h), fun x h y h' => L.eq_ok x (mem_right h) y (mem_right h'), fun x h => L.refl x (mem_right h),
      fun x h y h' => L.symm x (mem_right h) y (mem_right h'),
      fun x h y h' z h'' => L.trans x (mem_right h) y (mem_right h') z (mem_right h''),
      fun x h y h' => L.hash_eq x (mem_right h) y (mem_right h'), fun x h y h' => L.same_eq x (mem_right h) y (mem_right h')⟩
  have ht := (tableLaw_proven α o b Lb).1
  refine ⟨_, by simp only [makeO, setSeq2O, Bool.false_eq_true, ite_false, chainBO, ht, junkStepO]; rfl, ⟨rfl, rfl, ?_, ?_⟩, rfl, rfl⟩
  · simp only [table, List.filter_map]
    congr 1
  · simp

/-- Blocks that follow one another on the diagonal from `x` to `y`. -/
def DiagL (y : Nat) : Nat → List T → Prop
  | x, [] => x = y
  | x, (i, j, k) :: r => i = x ∧ j = x ∧ k ≠ 0 ∧ DiagL y (x + k) r

theorem diagL_append (y z : Nat) (l' : List T) (h' : DiagL z y l') : ∀ (l : List T) (x : Nat), DiagL y x l → DiagL z x (l ++ l') := by
  intro l
  induction l with
  | nil => intro x h; simp only [DiagL] at h; subst h; exact h'
  | cons t r ih =>
    intro x h
    obtain ⟨i, j, k⟩ := t
    obtain ⟨h1, h2, h3, h4⟩ := h
    exact ⟨h1, h2, h3, ih _ h4⟩

theorem diagL_joined (y : Nat) : ∀ (l : List T) (x : Nat), DiagL y x l → x ≤ y ∧ joined l = if x = y then [] else [(x, x, y - x)] := by
  intro l
  induction l with
  | nil => intro x h; simp only [DiagL] at h; subst h; exact ⟨Nat.le_refl _, by simp [joined]⟩
  | cons t r ih =>
    intro x h
    obtain ⟨i, j, k⟩ := t
    obtain ⟨rfl, rfl, h3, h4⟩ := h
    obtain ⟨h5, h6⟩ := ih _ h4
    refine ⟨by omega, ?_⟩
    rw [ite_eq_right (by omega)]
    simp only [joined, h6]
    by_cases hc : j + k = y
    · rw [ite_eq_left hc]; simp only [List.cons.injEq, Prod.mk.injEq, and_true, true_and]; omega
    · rw [ite_eq_right hc]; simp only [and_self, ite_true, List.cons.injEq, Prod.mk.injEq, and_true, true_and]; omega

theorem walk_diagL {o : Ops α} {s : SMO α} (hs : Incr s) (n : Nat)
    (hd : ∀ lo hi, lo ≤ hi → hi ≤ n → ∃ x k, findLongestO o s lo hi lo hi = .ok (x, x, k) ∧ (lo < hi → k ≠ 0)) :
    ∀ {a1 a2 b1 b2 : Nat} {r : Py (List T)}, Walk (findLongestO o s) a1 a2 b1 b2 r → b1 = a1 → b2 = a2 → a1 ≤ a2 → a2 ≤ n →
      ∃ l, r = .ok l ∧ DiagL a2 a1 l := by
  intro a1 a2 b1 b2 r h
  induction h with
  | raises h =>
    intro e1 e2 h1 h2
    subst e1 e2
    obtain ⟨x, k, h3, _⟩ := hd _ _ h1 h2
    rw [h] at h3; cases h3
  | none h =>
    intro e1 e2 h1 h2
    subst e1 e2
    obtain ⟨x, k, h3, h4⟩ := hd _ _ h1 h2
    rw [h] at h3; cases h3
    refine ⟨[], rfl, ?_⟩
    simp only [DiagL]
    apply Classical.byContradiction
    intro hc
    exact h4 (by omega) rfl
  | @some _ _ b1 b2 x y k r l h hk hr hr' hl hl' ihr ihl =>
    intro e1 e2 h1 h2
    subst e1 e2
    obtain ⟨x', k', h3, h4⟩ := hd _ _ h1 h2
    have h3 := h.symm.trans h3
    simp only [Except.ok.injEq, Prod.mk.injEq] at h3
    have hxy : x = y := by omega
    subst hxy
    have hb := find_box o s hs _ _ _ _ h1 h1 _ _ _ h
    have R : ∃ l, r = Except.ok l ∧ DiagL b2 (x + k) l := by
      by_cases hc : x + k < b2 ∧ x + k < b2
      · exact ihr hc rfl rfl (by omega) h2
      · exact ⟨[], hr' hc, by simp only [DiagL]; omega⟩
    have Q : ∃ l', l = Except.ok l' ∧ DiagL x b1 l' := by
      by_cases hc : b1 < x ∧ b1 < x
      · exact ihl hc rfl rfl (by omega) (by omega)
      · exact ⟨[], hl' hc, by simp only [DiagL]; omega⟩
    obtain ⟨l1, g1, g2⟩ := R
    obtain ⟨l2, g3, g4⟩ := Q
    subst g1 g3
    exact ⟨_, rfl, diagL_append x b2 ((x, x, k) :: l1) ⟨rfl, rfl, hk, g2⟩ l2 b1 g4⟩

theorem groupLoop_eq (n : Nat) : ∀ (codes group : List Op) (gs : List (List Op)),
    (groupLoop n codes gs group).1 ++ closeGroup (groupLoop n codes gs group).2 = gs ++ rest n codes group := by
  intro codes
  induction codes with
  | nil =>
    intro group gs
    match group with
    | [] => simp [groupLoop, closeGroup, rest, cutG, idle]
    | [(t, i1, i2, j1, j2)] => cases t <;> simp [groupLoop, closeGroup, rest, cutG, idle]
    | x :: y :: g => simp [groupLoop, closeGroup, rest, cutG, idle]
  | cons x r ih =>
    intro group gs
    obtain ⟨t, i1, i2, j1, j2⟩ := x
    by_cases hl : (t == Tag.equal && decide (i2 - i1 > n + n)) = true
    · have ht : t = .equal := by simp at hl; exact hl.1
      subst ht
      have h2 : long n (.equal, i1, i2, j1, j2) = true := hl
      simp only [groupLoop, hl, ite_true, ih, rest, cutG, h2]
      cases h : cutG n r with
      | nil => exact absurd h (cutG_ne n r)
      | cons g gs => simp [front, back]
    · have h2 : long n (t, i1, i2, j1, j2) = false := by simpa [long] using hl
      simp only [groupLoop]
      rw [ite_eq_right hl, ih]
      simp only [rest, cutG, h2]
      cases h : cutG n r with
      | nil => exact absurd h (cutG_ne n r)
      | cons g gs => simp

/-- `list(s.get_grouped_opcodes(n))` in terms of the opcodes. -/
theorem getGrouped_eq (o : Ops α) (s : SMO α) (n : Nat) : (getGroupedO o s n).2 = match (getOpcodesO o s).2 with
    | .error e => .error e
    | .ok l => .ok (groups n (trim n (if l.isEmpty then [(.equal, 0, 1, 0, 1)] else l))) := by
  simp only [getGroupedO]
  rcases getOpcodesO o s with ⟨s1, r⟩
  cases r with
  | error e => rfl
  | ok l => simp only [groupLoop_eq, List.nil_append, rest_nil, fixLast_eq, fixFirst_eq, trim]

/-- One equal opcode is no group. -/
theorem groups_equal (n i1 i2 j1 j2 : Nat) : groups n (trim n [(.equal, i1, i2, j1, j2)]) = [] := by
  have h : ¬(min i2 (max i1 (i2 - n) + n) - max i1 (i2 - n) > n + n) := by omega
  simp [groups, trim, front, back, cutG, long, h, idle]

theorem grouped_same {o : Ops α} {a b : List α} (L : Lawful o (a ++ b)) (auto : Bool) (n : Nat)
    (hab : ∃ h : a.length = b.length, ∀ i (hi : i < a.length), o.eq a[i] (b[i]'(h ▸ hi)) = .ok true) :
    ∃ s, makeO o none a b auto = .ok s ∧ (getGroupedO o s n).2 = .ok [] := by
  obtain ⟨hl, he⟩ := hab
  obtain ⟨s, h1, S, h2, h3⟩ := make_setUp L auto
  refine ⟨s, h1, ?_⟩
  have hs := setUp_incr S
  obtain ⟨w, w1, w2⟩ := (blocksBody_proven α o s hs).2 h2
  rw [S.1, S.2.1, ← hl] at w1
  obtain ⟨l, h4, h5⟩ := walk_diagL hs a.length (find_diag L S hl he) w1 rfl rfl (by omega) (by omega)
  subst h4
  dsimp only at w2
  have h6 := ((opcodesBody_proven α o s).2 h3).2 _ (by rw [w2])
  dsimp only at h6
  rw [getGrouped_eq, h6, S.1, S.2.1, ← hl, (diagL_joined _ l 0 h5).2]
  by_cases h0 : 0 = a.length
  · rw [ite_eq_left h0, ← h0]
    have : opsOf ([] ++ [(0, 0, 0)]) = [] := by decide
    simp only [this, List.isEmpty_nil, ite_true, groups_equal]
  · rw [ite_eq_right h0]
    have h7 : a.length ≠ 0 := fun h => h0 h.symm
    have : opsOf ([(0, 0, a.length - 0)] ++ [(a.length, a.length, 0)]) = [(.equal, 0, a.length, 0, a.length)] := by
      simp [opsOf, gap, h7]
    rw [this]
    simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false, groups_equal]
end

/-- The groups of equal lists: none. -/
def SameNoGroup : Prop :=
  ∀ (σ V L : Type) (W : DWorld σ V L) (a b : V) (n : Nat), Lawful W.ops (W.elems a ++ W.elems b) →
    (∃ h : (W.elems a).length = (W.elems b).length, ∀ i (hi : i < (W.elems a).length), W.ops.eq (W.elems a)[i] ((W.elems b)[i]'(h ▸ hi)) = .ok true) →
    groupsM W a b n = .ok []

theorem sameNoGroup_proven : SameNoGroup := by
  intro σ V L W a b n hL hab
  obtain ⟨s, h1, h2⟩ := grouped_same hL true n hab
  simp only [groupsM, h1, h2]

/-! ### Generators that change nothing -/

/-- `g` yields `l` and finishes, and what it runs leaves every state as it is. -/
inductive Yields {σ β : Type} : Prog σ β → List β → Prop
  | done : Yields .done []
  | yield {x : β} {k : Prog σ β} {l : List β} (h : Yields k l) : Yields (.yield x k) (x :: l)
  | run {w : σ → σ} {k : σ → Prog σ β} {l : List β} (hw : ∀ s, w s = s) (h : ∀ s, Yields (k s) l) : Yields (.run w k) l

namespace Yields
variable {σ β γ : Type}

theorem append {g h : Prog σ β} {l m : List β} (hg : Yields g l) (hh : Yields h m) : Yields (g ++ h) (l ++ m) := by
  show Yields (g.append h) _
  induction hg with
  | done => exact hh
  | yield _ ih => exact .yield ih
  | run hw _ ih => exact .run hw ih

theorem act {m : EM σ γ} {x : γ} {k : γ → Prog σ β} {l : List β} (hm : ∀ s, m s = (.ok x, s)) (h : Yields (k x) l) : Yields (Prog.act m k) l := by
  refine .run (fun s => by rw [hm]) fun s => ?_
  rw [hm]
  exact h

theorem each {l : List γ} {f : γ → Prog σ β} {g : γ → List β} (h : ∀ x ∈ l, Yields (f x) (g x)) : Yields (Prog.each l f) (l.flatMap g) := by
  induction l with
  | nil => exact .done
  | cons x r ih => exact (h x (by simp)).append (ih fun y hy => h y (by simp [hy]))

theorem next_eq {g : Prog σ β} {l : List β} (h : Yields g l) (s : σ) : (g.next s).1 = (.ok l.head?, s) ∧ Yields (g.next s).2 l.tail := by
  induction h with
  | done => exact ⟨rfl, .done⟩
  | yield h _ => exact ⟨rfl, h⟩
  | run hw _ ih => simp only [Prog.next, hw]; exact ih s

theorem runs_eq (n : Nat) : ∀ {g : Prog σ β} {l : List β}, Yields g l → ∀ s, g.runs n s = (List.range n).map fun i => (.ok l[i]?, s) := by
  induction n with
  | zero => intro g l _ s; rfl
  | succ n ih =>
    intro g l h s
    obtain ⟨h1, h2⟩ := h.next_eq s
    simp only [Prog.runs, h1, ih h2, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    · simp [List.head?_eq_getElem?]
    · apply List.map_congr_left
      intro i _
      simp
end Yields

/-! ### Lists of `str` -/

/-- A list of lines, or a line. -/
inductive Obj where
  | list (l : List LineO)
  | line (x : LineO)

/-- A world where `str` objects are plain, with no color: nothing changes the state `σ`. Only `other` lines are not `str`. -/
def plainW (σ : Type) : DWorld σ Obj LineO where
  truth
    | .list l => pure !l.isEmpty
    | .line (.str t) => pure !t.isEmpty
    | .line (.other ..) => pure true
  first
    | .list (x :: _) => pure (.line x)
    | .list [] => raise (.indexError "list index out of range")
    | .line (.str (c :: _)) => pure (.line (.str [c]))
    | .line (.str []) => raise (.indexError "string index out of range")
    | .line (.other ty _ _) => raise (.typeError s!"'{ty}' object is not subscriptable")
  isStr
    | .line (.str _) => true
    | _ => false
  ty
    | .list _ => "list"
    | .line (.str _) => "str"
    | .line (.other ty _ _) => ty
  repr
    | .line (.other _ t _) => pure (String.ofList (t.map Char.ofNat))
    | _ => pure ""
  format
    | .line x => pure x.text
    | .list _ => pure []
  add p
    | .line (.str t) => pure (p ++ t)
    | .line (.other ty _ _) => raise (.typeError s!"can only concatenate str (not \"{ty}\") to str")
    | .list _ => raise (.typeError "can only concatenate str (not \"list\") to str")
  lit t := .line (.str t)
  elems
    | .list l => l
    | .line _ => []
  line := .line
  ops := lineOps
  canColorize := pure false
  theme _ := pure ⟨[], [], [], [], [], []⟩

/-- A list of `str`, and a `str`. -/
def strs (l : List Str) : Obj := .list (l.map .str)
def txt (s : Str) : Obj := .line (.str s)

/-- `f` and `g` yield, without an exception and without a change, the lines of `unifiedDiff` and `contextDiff` when everything is a
`str`; none for two equal lists, and some for two that differ. -/
def PlainDiffs : Prop :=
  ∀ (σ : Type) (a b : List Str) (ff tf fd td lt : Str) (n : Nat) (s : σ),
    let x : DArgs Obj := ⟨some (txt ff), some (txt tf), some (txt fd), some (txt td), some n, some (txt lt)⟩
    ∃ u c, unifiedDiff (.lines (a.map .str)) (.lines (b.map .str)) (.str ff) (.str tf) (.str fd) (.str td) n (.str lt) = .ok u ∧
      contextDiff (.lines (a.map .str)) (.lines (b.map .str)) (.str ff) (.str tf) (.str fd) (.str td) n (.str lt) = (c, .ok ()) ∧
      (∀ k, (unifiedM (plainW σ) (strs a) (strs b) x none).runs k s = (List.range k).map fun i => (.ok u[i]?, s)) ∧
      (∀ k, (contextM (plainW σ) (strs a) (strs b) x).runs k s = (List.range k).map fun i => (.ok c[i]?, s)) ∧
      (u = [] ↔ a = b) ∧ (c = [] ↔ a = b)

theorem plain_check (σ : Type) (a b : List Str) (l : List Str) (s : σ) : checkTypesM (plainW σ) (strs a) (strs b) (l.map txt) s = (.ok (), s) := by
  have h1 : ∀ (l : List Str) (s : σ), lineCheckM (plainW σ) (strs l) s = (.ok (), s) := by
    intro l s
    cases l <;> rfl
  have h2 : ∀ (l : List Str) (s : σ), argsCheckM (plainW σ) (l.map txt) s = (.ok (), s) := by
    intro l
    induction l with
    | nil => intro s; rfl
    | cons x r ih => intro s; exact ih s
  simp only [checkTypesM, bind_run, h1]
  exact h2 l s

theorem yieldF_plain (σ : Type) (p t q : Str) : Yields (yieldF (plainW σ) p (txt t) q) [p ++ t ++ q] :=
  .act (fun _ => rfl) (.yield .done)
theorem yieldA_plain (σ : Type) (p t : Str) : Yields (yieldA (plainW σ) p (txt t)) [p ++ t] :=
  .act (fun _ => rfl) (.yield .done)
theorem headM_plain (σ : Type) (p f d l : Str) : Yields (headM (plainW σ) p (txt f) d (txt l) []) [p ++ f ++ d ++ l] := by
  refine .act (x := f) (fun _ => rfl) (.act (x := l) (fun _ => rfl) ?_)
  have h : [p ++ f ++ d ++ l] = [p ++ f ++ d ++ l ++ []] := by rw [List.append_nil]
  rw [h]
  exact .yield .done
theorem dateM_plain (σ : Type) (d : Str) (s : σ) : dateM (plainW σ) (txt d) s = (.ok (dateOf d), s) := by
  cases d <;> rfl

theorem slice_strs (l : List Str) (i j : Nat) : sliceL (l.map LineO.str) i j = (sliceL l i j).map .str := by
  simp [sliceL, List.map_drop, List.map_take]

theorem lines_plain (σ : Type) (f : LineO → Prog σ Str) (g : Str → Str) (hf : ∀ t, Yields (f (.str t)) [g t]) (l : List Str) :
    Yields (Prog.each (l.map LineO.str) f) (l.map g) := by
  rw [each_map]
  rw [List.map_eq_flatMap]
  exact Yields.each fun t _ => hf t

theorem hunkU_plain (σ : Type) (a b : List Str) (lt : Str) (g : List Op) :
    Yields (hunkUM (plainW σ) ⟨[], [], [], [], [], []⟩ (strs a) (strs b) (txt lt) g) (hunkU (a.map .str) (b.map .str) lt g) := by
  have body : ∀ g : List Op, bodyU (a.map .str) (b.map .str) g = g.flatMap fun (t, i1, i2, j1, j2) =>
      if t = .equal then (sliceL a i1 i2).map (32 :: ·) else
        (if t = .replace ∨ t = .delete then (sliceL a i1 i2).map (45 :: ·) else []) ++
        (if t = .replace ∨ t = .insert then (sliceL b j1 j2).map (43 :: ·) else []) := by
    intro g
    induction g with
    | nil => rfl
    | cons x r ih =>
      obtain ⟨t, i1, i2, j1, j2⟩ := x
      simp only [bodyU, ih, List.flatMap_cons, slice_strs]
      cases t <;> simp [LineO.text, Function.comp_def]
  simp only [hunkUM, hunkU, body]
  refine Yields.append (l := [_]) ?_ (Yields.each fun x _ => ?_)
  · have := yieldF_plain σ (toStr "@@ -" ++ fmtRangeU (g.headD (.equal, 0, 0, 0, 0)).2.1 (g.getLastD (.equal, 0, 0, 0, 0)).2.2.1 ++ toStr " +" ++
      fmtRangeU (g.headD (.equal, 0, 0, 0, 0)).2.2.2.1 (g.getLastD (.equal, 0, 0, 0, 0)).2.2.2.2 ++ toStr " @@") lt []
    rw [List.append_nil] at this
    exact this
  · obtain ⟨t, i1, i2, j1, j2⟩ := x
    have hl : ∀ (c : Nat) (l : List Str) (i j : Nat), Yields (Prog.each (sliceL ((plainW σ).elems (strs l)) i j) fun x =>
        yieldF (plainW σ) ([] ++ [c]) ((plainW σ).line x) []) ((sliceL l i j).map (c :: ·)) := by
      intro c l i j
      show Yields (Prog.each (sliceL (l.map LineO.str) i j) _) _
      rw [slice_strs]
      refine lines_plain σ _ _ (fun t => ?_) _
      have := yieldF_plain σ ([] ++ [c]) t []
      rw [List.append_nil] at this
      exact this
    cases t
    · exact (hl 45 a i1 i2).append (hl 43 b j1 j2)
    · exact (hl 45 a i1 i2).append .done
    · exact Yields.append .done (hl 43 b j1 j2)
    · exact hl 32 a i1 i2

theorem hunkC_plain (σ : Type) (a b : List Str) (lt : Str) (g : List Op) :
    ∃ l, hunkC (a.map .str) (b.map .str) lt g = (l, .ok ()) ∧ l ≠ [] ∧ Yields (hunkCM (plainW σ) (strs a) (strs b) (txt lt) g) l := by
  have plus : ∀ (p : Str) (l : List Str), plusLines p (l.map .str) = (l.map (p ++ ·), .ok ()) := by
    intro p l
    induction l with
    | nil => rfl
    | cons x r ih => simp only [List.map_cons, plusLines, ih, Emit.and]; rfl
  have hl : ∀ (p : Str) (l : List Str) (i j : Nat), Yields (Prog.each (sliceL ((plainW σ).elems (strs l)) i j) fun x =>
      yieldA (plainW σ) p ((plainW σ).line x)) ((sliceL l i j).map (p ++ ·)) := by
    intro p l i j
    show Yields (Prog.each (sliceL (l.map LineO.str) i j) _) _
    rw [slice_strs]
    exact lines_plain σ _ _ (fun t => yieldA_plain σ p t) _
  have sa : ∀ g : List Op, ∃ l, sideA (a.map .str) g = (l, .ok ()) ∧ Yields (Prog.each g fun (tag, i1, i2, _, _) =>
      if tag ≠ .insert then Prog.each (sliceL ((plainW σ).elems (strs a)) i1 i2) fun x => yieldA (plainW σ) (prefixC tag) ((plainW σ).line x)
      else .done) l := by
    intro g
    induction g with
    | nil => exact ⟨[], rfl, .done⟩
    | cons x r ih =>
      obtain ⟨t, i1, i2, j1, j2⟩ := x
      obtain ⟨l, h1, h2⟩ := ih
      rw [each_cons]
      by_cases ht : t = .insert
      · subst ht
        exact ⟨l, by simp [sideA, h1], Yields.append .done h2⟩
      · refine ⟨(sliceL a i1 i2).map (prefixC t ++ ·) ++ l, ?_, ?_⟩
        · simp [sideA, ht, slice_strs, plus, h1, Emit.and]
        · refine Yields.append ?_ h2
          simp only [ne_eq, ht, not_false_eq_true, ite_true]
          exact hl _ _ _ _
  have sb : ∀ g : List Op, ∃ l, sideB (b.map .str) g = (l, .ok ()) ∧ Yields (Prog.each g fun (tag, _, _, j1, j2) =>
      if tag ≠ .delete then Prog.each (sliceL ((plainW σ).elems (strs b)) j1 j2) fun x => yieldA (plainW σ) (prefixC tag) ((plainW σ).line x)
      else .done) l := by
    intro g
    induction g with
    | nil => exact ⟨[], rfl, .done⟩
    | cons x r ih =>
      obtain ⟨t, i1, i2, j1, j2⟩ := x
      obtain ⟨l, h1, h2⟩ := ih
      rw [each_cons]
      by_cases ht : t = .delete
      · subst ht
        exact ⟨l, by simp [sideB, h1], Yields.append .done h2⟩
      · refine ⟨(sliceL b j1 j2).map (prefixC t ++ ·) ++ l, ?_, ?_⟩
        · simp [sideB, ht, slice_strs, plus, h1, Emit.and]
        · refine Yields.append ?_ h2
          simp only [ne_eq, ht, not_false_eq_true, ite_true]
          exact hl _ _ _ _
  have cond : ∀ (P : Bool) (e : Emit) (G : Prog σ Str) (l : List Str), e = (l, .ok ()) → Yields G l →
      ∃ l', (if P then e else ([], .ok ())) = (l', .ok ()) ∧ Yields (if P then G else .done) l' := by
    intro P e G l h1 h2
    cases P with
    | true => exact ⟨l, h1, h2⟩
    | false => exact ⟨[], rfl, .done⟩
  obtain ⟨l1, a1, a2⟩ := sa g
  obtain ⟨l2, b1, b2⟩ := sb g
  obtain ⟨l1, a1, a2⟩ := cond (g.any fun o => decide (o.1 = .replace ∨ o.1 = .delete)) _ _ _ a1 a2
  obtain ⟨l2, b1, b2⟩ := cond (g.any fun o => decide (o.1 = .replace ∨ o.1 = .insert)) _ _ _ b1 b2
  have c1 : (fun o : Op => o.1 == .replace || o.1 == .delete) = fun o => decide (o.1 = .replace ∨ o.1 = .delete) := by
    funext ⟨t, _⟩; cases t <;> rfl
  have c2 : (fun o : Op => o.1 == .replace || o.1 == .insert) = fun o => decide (o.1 = .replace ∨ o.1 = .insert) := by
    funext ⟨t, _⟩; cases t <;> rfl
  have F : ∀ p : Str, Yields (yieldF (plainW σ) p (txt lt) []) [p ++ lt] := by
    intro p
    have := yieldF_plain σ p lt []
    rwa [List.append_nil] at this
  refine ⟨_, by simp only [hunkC, c1, c2, a1, b1, Emit.and]; rfl, by simp, ?_⟩
  simp only [hunkCM]
  have := ((((yieldA_plain σ (toStr "***************") lt).append
    (F (toStr "*** " ++ fmtRangeC (g.headD (.equal, 0, 0, 0, 0)).2.1 (g.getLastD (.equal, 0, 0, 0, 0)).2.2.1 ++ toStr " ****"))).append a2).append
    (F (toStr "--- " ++ fmtRangeC (g.headD (.equal, 0, 0, 0, 0)).2.2.2.1 (g.getLastD (.equal, 0, 0, 0, 0)).2.2.2.2 ++ toStr " ----"))).append b2
  simpa [List.append_assoc] using this

theorem plainDiffs_proven : PlainDiffs := by
  intro σ a b ff tf fd td lt n s x
  have hck := check_strs a b ff tf fd td lt
  have hb : ∀ {β γ : Type} (x : β) (f : β → Py γ), (Except.ok x >>= f) = f x := fun _ _ => rfl
  have LL : Lawful lineOps (a.map LineO.str ++ b.map LineO.str) := by
    apply lineOps_lawful
    intro x hx
    rcases List.mem_append.mp hx with h | h <;> (obtain ⟨s, _, rfl⟩ := List.mem_map.mp h; exact ⟨s, rfl⟩)
  -- the groups, and that there are none exactly for equal lists
  have hg : ∃ m gs, makeO lineOps none (a.map LineO.str) (b.map LineO.str) true = .ok m ∧ (getGroupedO lineOps m n).2 = .ok gs ∧
      (gs = [] ↔ a = b) := by
    by_cases hab : a = b
    · subst hab
      obtain ⟨m, h1, h2⟩ := grouped_same LL true n ⟨rfl, fun i hi => by simp [lineOps]⟩
      exact ⟨m, [], h1, h2, by simp⟩
    · obtain ⟨m, gs, m2, h1, h2, h3⟩ := groups_of a b n hab
      exact ⟨m, gs, h1, by rw [h2], by simp [h3, hab]⟩
  obtain ⟨m, gs, g1, g2, g3⟩ := hg
  have hgs : groupsM (plainW σ) (strs a) (strs b) n = .ok gs := by
    unfold groupsM
    rw [show makeO (plainW σ).ops none ((plainW σ).elems (strs a)) ((plainW σ).elems (strs b)) true = .ok m from g1]
    exact g2
  have hc : ∀ s : σ, checkTypesM (plainW σ) (strs a) (strs b) [txt ff, txt tf, txt fd, txt td, txt lt] s = (.ok (), s) :=
    plain_check σ a b [ff, tf, fd, td, lt]
  have hcs : ∀ gs : List (List Op), ∃ l, hunksC (a.map .str) (b.map .str) lt gs = (l, .ok ()) ∧
      Yields (Prog.each gs (hunkCM (plainW σ) (strs a) (strs b) (txt lt))) l := by
    intro gs
    induction gs with
    | nil => exact ⟨[], rfl, .done⟩
    | cons g r ih =>
      obtain ⟨l, h1, h2⟩ := ih
      obtain ⟨l0, h3, _, h4⟩ := hunkC_plain σ a b lt g
      exact ⟨l0 ++ l, by simp only [hunksC, h1, h3, Emit.and], h4.append h2⟩
  cases gs with
  | nil =>
    have hab := g3.mp rfl
    refine ⟨[], [], ?_, ?_, ?_, ?_, by simp [hab], by simp [hab]⟩
    · simp only [unifiedDiff, hck, seqLines, g1, hb, g2]; rfl
    · simp only [contextDiff, hck, seqLines, g1, g2, List.isEmpty_nil, ite_true]
    · intro k
      refine Yields.runs_eq k ?_ s
      unfold unifiedM
      refine .act (m := themeM (plainW σ) none) (x := (⟨[], [], [], [], [], []⟩ : Theme)) (fun _ => rfl) ?_
      refine .act (x := ()) hc ?_
      simp only [x, Option.getD_some, hgs]
      exact .done
    · intro k
      refine Yields.runs_eq k ?_ s
      refine .act (x := ()) hc ?_
      simp only [x, Option.getD_some, hgs]
      exact .done
  | cons g r =>
    have hab : ¬a = b := fun h => by cases g3.mpr h
    obtain ⟨l, c1, c2⟩ := hcs (g :: r)
    refine ⟨[toStr "--- " ++ ff ++ dateOf fd ++ lt, toStr "+++ " ++ tf ++ dateOf td ++ lt] ++
        (g :: r).flatMap (hunkU (a.map .str) (b.map .str) lt),
      [toStr "*** " ++ ff ++ dateOf fd ++ lt, toStr "--- " ++ tf ++ dateOf td ++ lt] ++ l, ?_, ?_, ?_, ?_, by simp [hab], by simp [hab]⟩
    · simp only [unifiedDiff, hck, seqLines, g1, hb, g2, textOf]; rfl
    · simp only [contextDiff, hck, seqLines, g1, g2, textOf, List.isEmpty_cons, Bool.false_eq_true, ite_false, c1, Emit.and]
    · intro k
      refine Yields.runs_eq k ?_ s
      unfold unifiedM
      refine .act (m := themeM (plainW σ) none) (x := (⟨[], [], [], [], [], []⟩ : Theme)) (fun _ => rfl) ?_
      refine .act (x := ()) hc ?_
      simp only [x, Option.getD_some, hgs, loop_false]
      refine Yields.append ?_ (Yields.each fun g _ => hunkU_plain σ a b lt g)
      refine .act (x := dateOf fd) (dateM_plain σ fd) (.act (x := dateOf td) (dateM_plain σ td) ?_)
      exact (headM_plain σ _ _ _ _).append (headM_plain σ _ _ _ _)
    · intro k
      refine Yields.runs_eq k ?_ s
      refine .act (x := ()) hc ?_
      simp only [x, Option.getD_some, hgs, loop_false]
      refine Yields.append ?_ c2
      refine .act (x := dateOf fd) (dateM_plain σ fd) (.act (x := dateOf td) (dateM_plain σ td) ?_)
      exact (headM_plain σ _ _ _ _).append (headM_plain σ _ _ _ _)

theorem sameLinesNoDiff_proven : SameLinesNoDiff := by
  intro a f t fd td lt n
  obtain ⟨u, c, h1, _, _, _, h2, _⟩ := plainDiffs_proven Unit a a f t fd td lt n ()
  rw [h1, h2.mpr rfl]

end PyLean.TextLibs.Difflib
