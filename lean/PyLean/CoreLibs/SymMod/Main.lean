import PyLean.CoreLibs.SymMod.Memo

/-! What the memo holds is right, and `main`: the lines that it prints. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.SymMod
open PyLean.CoreLibs.PstatsMod
open PyLean.CoreLibs.TraceMod (M Steps bind_ok bind_err bind3)

/-! ### A sound heap -/

mutual
/-- The table and all tables in it: `C` gives the object of each identity, the type is one of the seven, and no name is there twice. -/
def Real (C : Nat → Raw) : Raw → Prop
  | .mk k n t i l e s ch => C k = .mk k n t i l e s ch ∧ (0 ≤ t ∧ t ≤ 6) ∧ (s.map Prod.fst).Nodup ∧ RealAll C ch
def RealAll (C : Nat → Raw) : List Raw → Prop
  | [] => True
  | r :: l => Real C r ∧ RealAll C l
end
/-- The memo leads to the object of that table and that file, and a symbol that a table keeps is the one of its name. -/
def Sound {F : Type} [DecidableEq F] (C : Nat → Raw) (h : Heap F) : Prop :=
  (∀ k f i, h.memo.get (k, f) = some i → ∃ t : Tab F, h.tabs[i]? = some t ∧ t.raw = C k ∧ t.file = f ∧ t.cls = (new (C k) f).cls) ∧
  (∀ (i : Nat) (t : Tab F), h.tabs[i]? = some t → ∀ n s, t.symbols.get n = some s → ∃ x y l, t.raw.symbols.get n = some x ∧ h.syms[s]? = some y ∧ y = symInit n x l (decide (t.raw.name = tx "top")))
/-- `h'` came later: no object is gone or another one. -/
def Later {F : Type} [DecidableEq F] (h h' : Heap F) : Prop :=
  (∀ (i : Nat) (t : Tab F), h.tabs[i]? = some t → ∃ t' : Tab F, h'.tabs[i]? = some t' ∧ t'.raw = t.raw ∧ t'.file = t.file ∧ t'.cls = t.cls) ∧ (∀ (s : Nat) (y : Sym), h.syms[s]? = some y → h'.syms[s]? = some y) ∧ ∀ k i, h.memo.get k = some i → h'.memo.get k = some i
/-- Each number is the object of its table and the file. -/
inductive Are {F : Type} (file : F) (h : Heap F) : List Raw → List Nat → Prop where
  | nil : Are file h [] []
  | cons (r l i is t) : h.tabs[i]? = some t → t.raw = r → t.file = file → t.cls = (new r file).cls → Are file h l is → Are file h (r :: l) (i :: is)

section
variable {F : Type} [DecidableEq F] {C : Nat → Raw}
theorem Later.refl (h : Heap F) : Later h h := ⟨fun i t a => ⟨t, a, rfl, rfl, rfl⟩, fun _ _ a => a, fun _ _ a => a⟩
theorem Later.trans {a b c : Heap F} (x : Later a b) (y : Later b c) : Later a c :=
  ⟨fun i t h => by obtain ⟨u, hu, a1, a2, a3⟩ := x.1 i t h; obtain ⟨v, hv, b1, b2, b3⟩ := y.1 i u hu; exact ⟨v, hv, b1.trans a1, b2.trans a2, b3.trans a3⟩,
   fun s z h => y.2.1 s z (x.2.1 s z h), fun k i h => y.2.2 k i (x.2.2 k i h)⟩
theorem Are.later {file : F} {h h' : Heap F} (x : Later h h') {l is} (a : Are file h l is) : Are file h' l is := by
  induction a with
  | nil => exact .nil
  | cons r l i is t b c d e _ ih => obtain ⟨u, hu, a1, a2, a3⟩ := x.1 i t b; exact .cons r l i is u hu (a1.trans c) (a2.trans d) (a3.trans e) ih
theorem get_append {A : Type} {l : List A} {i : Nat} {a : A} (h : l[i]? = some a) (b : A) : (l ++ [b])[i]? = some a := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]; exact h
theorem make_sound {N : Names F} {raw : Raw} {file : F} {h : Heap F} (hn : N.hash file = none) (hc : C raw.key = raw) (g : Sound C h) :
    ∃ i h', make N raw file h = (.ok i, h') ∧ Sound C h' ∧ Later h h' ∧ h'.memo.get (raw.key, file) = some i ∧ ∃ t : Tab F, h'.tabs[i]? = some t ∧ t.raw = raw ∧ t.file = file ∧ t.cls = (new raw file).cls := by
  obtain ⟨-, m⟩ := make_law F N raw file h
  obtain ⟨m1, m2⟩ := m hn
  rcases a : h.memo.get (raw.key, file) with _ | i
  · obtain ⟨h', e, e1, e2, -, e3⟩ := m2 a
    have new1 : h'.tabs[h.tabs.length]? = some (new raw file) := by rw [e1, List.getElem?_append_right (Nat.le_refl _)]; simp
    have nr : (new raw file).raw = raw ∧ (new raw file).file = file ∧ (new raw file).symbols = [] := by
      obtain ⟨n1, n2, n3⟩ := new_law F raw file
      by_cases c : raw.type = 0
      · rw [n1 c]; exact ⟨rfl, rfl, rfl⟩
      · by_cases d : raw.type = 1
        · rw [n2 d]; exact ⟨rfl, rfl, rfl⟩
        · rw [n3 c d]; exact ⟨rfl, rfl, rfl⟩
    refine ⟨_, h', e, ⟨fun k f i hi => ?_, fun i t ht n s hs => ?_⟩, ⟨fun i t ht => ⟨t, by rw [e1]; exact get_append ht _, rfl, rfl, rfl⟩, fun s y hy => by rw [e2]; exact hy, fun k i hi => ?_⟩, by rw [e3, if_pos rfl], _, new1, nr.1, nr.2.1, rfl⟩
    · rw [e3] at hi
      by_cases c : (k, f) = (raw.key, file)
      · rw [if_pos c] at hi; cases hi; cases c; rw [hc]; exact ⟨_, new1, nr.1, nr.2.1, rfl⟩
      · rw [if_neg c] at hi; obtain ⟨t, ht, r⟩ := g.1 k f i hi; exact ⟨t, by rw [e1]; exact get_append ht _, r⟩
    · rw [e2]
      by_cases c : i < h.tabs.length
      · rw [e1, List.getElem?_append_left c] at ht; exact g.2 i t ht n s hs
      · rw [e1, List.getElem?_append_right (Nat.le_of_not_lt c)] at ht
        rcases d : i - h.tabs.length with _ | j <;> rw [d] at ht
        · simp at ht; subst ht; rw [nr.2.2] at hs; cases hs
        · simp at ht
    · rw [e3]; split
      · rename_i c; subst c; rw [a] at hi; cases hi
      · exact hi
  · obtain ⟨t, ht, r1, r2, r3⟩ := g.1 _ _ _ a
    rw [hc] at r1 r3
    exact ⟨i, h, m1 i a, g, .refl h, a, t, ht, r1, r2, r3⟩
theorem makeAll_sound {N : Names F} {file : F} (hn : N.hash file = none) (l : List Raw) : ∀ (h : Heap F), (∀ r ∈ l, C r.key = r) → Sound C h →
    ∃ is h', makeAll N file l h = (.ok is, h') ∧ Sound C h' ∧ Later h h' ∧ Are file h' l is ∧ ∀ h'', Later h' h'' → makeAll N file l h'' = (.ok is, h'') := by
  induction l with
  | nil => intro h _ g; exact ⟨[], h, rfl, g, .refl h, .nil, fun _ _ => rfl⟩
  | cons r l ih =>
    intro h hc g
    obtain ⟨i, u, e, g1, l1, m1, t, ht, r1, r2, r3⟩ := make_sound hn (hc r (.head _)) g
    obtain ⟨is, v, e', g2, l2, a2, again⟩ := ih u (fun q hq => hc q (.tail _ hq)) g1
    obtain ⟨t', ht', b1, b2, b3⟩ := l2.1 i t ht
    refine ⟨i :: is, v, by simp only [makeAll, e, e'], g2, l1.trans l2, .cons r l i is t' ht' (b1.trans r1) (b2.trans r2) (b3.trans r3) a2, fun w hw => ?_⟩
    have : make N r file w = (.ok i, w) := ((make_law F N r file w).2 hn).1 i (hw.2.2 _ _ (l2.2.2 _ _ m1))
    simp only [makeAll, this, again w hw]
end
/-- `get_children()`: for a name that can be hashed it does not fail. Each child gives the object of that very table and of this file, a Function, a Class or a SymbolTable by its type, in order. The same objects come at every later time. -/
def ChildrenAre (f : KidsFn) : Prop := ∀ (F : Type) [DecidableEq F] (N : Names F) (C : Nat → Raw) (t : Tab F) (h : Heap F), N.hash t.file = none → (∀ r ∈ t.raw.children, C r.key = r) → Sound C h →
  ∃ is h', f N t h = (.ok is, h') ∧ Sound C h' ∧ Later h h' ∧ Are t.file h' t.raw.children is ∧ ∀ h'', Later h' h'' → f N t h'' = (.ok is, h'')
theorem childrenAre : ChildrenAre @getChildren := fun _ _ _ _ t h hn hc g => makeAll_sound hn t.raw.children h hc g

/-! ### The lines -/

def typeWord (t : Int) : Txt := if t = 0 then tx "function" else if t = 1 then tx "class" else if t = 2 then tx "module" else if t = 3 then tx "annotation" else if t = 4 then tx "type alias"
  else if t = 5 then tx "type parameters" else tx "type variable"
def spaces (n : Nat) : Txt := List.replicate n 32
/-- `symbol table for [nested ]TYPE 'NAME':`, or `from file 'FILE'` for a module -/
def titleLine (file : Txt) (r : Raw) (level : Nat) : Txt :=
  [spaces (4 * level), tx "symbol table for ", if r.nested = 0 then [] else tx "nested ", typeWord r.type, tx " ", if r.type = 2 then tx "from file " ++ reprT file else reprT r.name, tx ":"].flatten
/-- `SCOPE symbol 'NAME': FLAG, FLAG` -/
def nameLine (level : Nat) (p : Txt × Nat) : Txt :=
  let s := symInit p.1 p.2
  [spaces (4 * level + 4), lowerT s.scopeStr, tx " symbol ", reprT p.1, tx ": ", joinT (tx ", ") (s.flagsStr.map lowerT)].flatten
mutual
/-- The title, a line for each name, an empty line, and the same for each child, one level deeper -/
def lines (file : Txt) : Raw → Nat → List Txt
  | .mk k n t i l e s ch, level => titleLine file (.mk k n t i l e s ch) level :: s.map (nameLine level) ++ [[]] ++ linesAll file ch (level + 1)
def linesAll (file : Txt) : List Raw → Nat → List Txt
  | [], _ => []
  | r :: l, level => lines file r level ++ linesAll file l level
end

section
variable {ω : Type} (P : Prog ω) {C : Nat → Raw}
/-- Print the lines, up to the first exception -/
def emit : List Txt → ω → R Unit × ω
  | [], w => (.ok (), w)
  | t :: l, w => match P.out t w with | (.ok _, w) => emit l w | (.error e, w) => (.error e, w)
/-- From `h` on, `m` prints these lines and does nothing else outside. -/
def Does (C : Nat → Raw) (m : M (Heap Txt × ω) Unit) (h : Heap Txt) (l : List Txt) : Prop := ∀ w, ∃ h', Sound C h' ∧ Later h h' ∧ m (h, w) = ((emit P l w).1, h', (emit P l w).2)
theorem emit_append (a b : List Txt) (w : ω) : emit P (a ++ b) w = match emit P a w with | (.ok _, w) => emit P b w | (.error e, w) => (.error e, w) := by
  induction a generalizing w with
  | nil => rfl
  | cons t a ih =>
    simp only [List.cons_append, emit]
    rcases P.out t w with ⟨e | _, v⟩
    · rfl
    · exact ih v
theorem Does.bind {m : M (Heap Txt × ω) Unit} {k : Unit → M (Heap Txt × ω) Unit} {h a b} (x : Does P C m h a) (y : ∀ h', Sound C h' → Later h h' → Does P C (k ()) h' b) : Does P C (m >>= k) h (a ++ b) := by
  intro w
  obtain ⟨h', g, l, e⟩ := x w
  rw [emit_append]
  rcases c : emit P a w with ⟨e' | u, v⟩ <;> rw [c] at e
  · exact ⟨h', g, l, bind_err _ _ e⟩
  · obtain ⟨h'', g', l', e'⟩ := y h' g l v
    exact ⟨h'', g', l.trans l', (bind_ok _ _ e).trans e'⟩
theorem does_out {t : Txt} {h} (g : Sound C h) : Does P C (onWorld (P.out t)) h [t] := by
  intro w
  refine ⟨h, g, .refl h, ?_⟩
  show ((P.out t w).1, h, (P.out t w).2) = _
  simp only [emit]; rcases P.out t w with ⟨e | _, v⟩ <;> rfl
/-- A step on the heap that succeeds -/
theorem does_heap {α : Type} {f : Heap Txt → R α × Heap Txt} {k : α → M (Heap Txt × ω) Unit} {h h' a l} (e : f h = (.ok a, h')) (x : Later h h') (y : Does P C (k a) h' l) : Does P C (onHeap f >>= k) h l := by
  intro w
  obtain ⟨h'', g, l', e'⟩ := y w
  refine ⟨h'', g, x.trans l', ?_⟩
  have : onHeap (ω := ω) f (h, w) = (.ok a, h', w) := by show ((f h).1, (f h).2, w) = _; rw [e]
  exact (bind_ok _ _ this).trans e'
theorem indent_eq (n : Nat) : indent n = spaces (4 * n) := by
  unfold indent spaces
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, ih, show 4 * (n + 1) = 4 + 4 * n by omega, ← List.replicate_append_replicate]; rfl
theorem lower_append (a b : Txt) : lowerT (a ++ b) = lowerT a ++ lowerT b := List.map_append
theorem lower_join (l : List Txt) : lowerT (joinT (tx ", ") l) = joinT (tx ", ") (l.map lowerT) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l => show lowerT (a ++ tx ", " ++ joinT (tx ", ") (b :: l)) = lowerT a ++ tx ", " ++ joinT (tx ", ") ((b :: l).map lowerT); rw [lower_append, lower_append, ih]; rfl
theorem line_eq (n : Txt) (x : Nat) (l : Option (List Nat)) (b : Bool) (level : Nat) : symLine (symInit n x l b) level = nameLine level (n, x) := by
  unfold symLine nameLine
  rw [indent_eq, lower_join]
  have : tx "    " ++ spaces (4 * level) = spaces (4 * level + 4) := by unfold spaces; rw [Nat.add_comm, ← List.replicate_append_replicate]; rfl
  rw [this]; simp [Sym.getName, symInit, Sym.scopeStr, Sym.flagsStr]
theorem getType_eq {r : Raw} (h : 0 ≤ r.type ∧ r.type ≤ 6) : ∃ ty, getType r = .ok ty ∧ ty.value = typeWord r.type ∧ (ty.value = tx "module" ↔ r.type = 2) := by
  unfold getType typeWord
  have : r.type = 0 ∨ r.type = 1 ∨ r.type = 2 ∨ r.type = 3 ∨ r.type = 4 ∨ r.type = 5 ∨ r.type = 6 := by omega
  rcases this with e | e | e | e | e | e | e <;> rw [e] <;> exact ⟨_, rfl, by decide, by decide⟩
theorem head_eq {t : Tab Txt} {ty : TableType} {level : Nat} (h : ty.value = typeWord t.raw.type) (h' : ty.value = tx "module" ↔ t.raw.type = 2) : headLine t ty level = titleLine t.file t.raw level := by
  unfold headLine titleLine
  rw [indent_eq]
  have : (if ty.value = tx "module" then tx "from file " ++ reprT t.file else reprT (getName t)) = if t.raw.type = 2 then tx "from file " ++ reprT t.file else reprT t.raw.name := by
    by_cases c : t.raw.type = 2
    · rw [if_pos (h'.2 c), if_pos c]
    · rw [if_neg (fun x => c (h'.1 x)), if_neg c]; rfl
  dsimp only
  rw [this, h]
  have e : (if isNested t then tx "nested " else []) = if t.raw.nested = 0 then [] else tx "nested " := by unfold isNested; by_cases c : t.raw.nested = 0 <;> simp [c]
  rw [e]; simp [tx]
/-- `lookup` of a name of the table in a sound heap -/
theorem lookup_sound {i : Nat} {t : Tab Txt} {n : Txt} {x : Nat} {h : Heap Txt} (g : Sound C h) (ht : h.tabs[i]? = some t) (hx : t.raw.symbols.get n = some x) (hc : ∀ r ∈ t.raw.children, C r.key = r) :
    ∃ s h' l b, lookupAt i n h = (.ok s, h') ∧ Sound C h' ∧ Later h h' ∧ h'.syms[s]? = some (symInit n x l b) := by
  have hi : i < h.tabs.length := (List.getElem?_eq_some_iff.1 ht).1
  rcases a : t.symbols.get n with _ | s
  · obtain ⟨is, u, e, g1, l1, -, -⟩ := makeAll_sound (N := txtNames) (file := t.file) (C := C) rfl (t.raw.children.filter fun c => c.name = n) h (fun r hr => hc r (List.mem_filter.1 hr).1) g
    have e' : lookup txtNames t (.txt n) h = (.ok u.syms.length, { t with symbols := t.symbols.set n u.syms.length }, { u with syms := u.syms ++ [symInit n x (some is) (decide (t.raw.name = tx "top"))] }) := by
      simp only [lookup, a, hx, checkChildren, e]
    have old {s y} (h : u.syms[s]? = some y) : (u.syms ++ [symInit n x (some is) (decide (t.raw.name = tx "top"))])[s]? = some y := get_append h _
    have new1 : (u.syms ++ [symInit n x (some is) (decide (t.raw.name = tx "top"))])[u.syms.length]? = some (symInit n x (some is) (decide (t.raw.name = tx "top"))) := by
      rw [List.getElem?_append_right (Nat.le_refl _)]; simp
    obtain ⟨t', ht', b1, b2, b3⟩ := l1.1 i t ht
    have hu : i < u.tabs.length := (List.getElem?_eq_some_iff.1 ht').1
    have at' (j : Nat) (q : Tab Txt) (z : Tab Txt) (hz : u.tabs[j]? = some z) : (u.tabs.set i q)[j]? = some (if i = j then q else z) := by
      rw [List.getElem?_set]; split
      · rename_i c; subst c; simp [hu]
      · exact hz
    refine ⟨u.syms.length, { u with tabs := u.tabs.set i { t with symbols := t.symbols.set n u.syms.length }, syms := u.syms ++ [symInit n x (some is) (decide (t.raw.name = tx "top"))] }, some is, decide (t.raw.name = tx "top"),
      by simp only [lookupAt, ht, e'], ⟨fun k f j hj => ?_, fun j q hq m s hs => ?_⟩, l1.trans ⟨fun j z hz => ?_, fun s y hy => old hy, fun _ _ hk => hk⟩, new1⟩
    · obtain ⟨z, hz, r1, r2, r3⟩ := g1.1 k f j hj
      refine ⟨_, at' j _ z hz, ?_⟩
      split
      · rename_i c; subst c; rw [ht'] at hz; cases hz; exact ⟨b1.symm.trans r1, b2.symm.trans r2, b3.symm.trans r3⟩
      · exact ⟨r1, r2, r3⟩
    · show ∃ x' y l, _ ∧ (u.syms ++ _)[s]? = some y ∧ _
      by_cases c : i = j
      · subst c
        have := at' i { t with symbols := t.symbols.set n u.syms.length } t' ht'
        rw [if_pos rfl] at this
        have hq' : some { t with symbols := t.symbols.set n u.syms.length } = some q := this.symm.trans hq
        cases hq'
        rw [show (Dict.get (Dict.set t.symbols n u.syms.length) m) = _ from PstatsMod.get_set _ _ _ _] at hs
        by_cases d : n = m
        · subst d; rw [if_pos rfl] at hs; cases hs; exact ⟨x, _, _, hx, new1, rfl⟩
        · rw [if_neg d] at hs; obtain ⟨x', y, l, p1, p2, p3⟩ := g.2 i t ht m s hs; exact ⟨x', y, l, p1, old (l1.2.1 _ _ p2), p3⟩
      · have hq' : u.tabs[j]? = some q := by
          have : (u.tabs.set i { t with symbols := t.symbols.set n u.syms.length })[j]? = some q := hq
          rwa [List.getElem?_set, if_neg c] at this
        obtain ⟨x', y, l, p1, p2, p3⟩ := g1.2 j q hq' m s hs; exact ⟨x', y, l, p1, old p2, p3⟩
    · refine ⟨_, at' j _ z hz, ?_⟩
      split
      · rename_i c; subst c; rw [ht'] at hz; cases hz; exact ⟨b1.symm, b2.symm, b3.symm⟩
      · exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨x', y, l, p1, p2, p3⟩ := g.2 i t ht n s a
    rw [hx] at p1; cases p1
    have e : lookupAt i n h = (.ok s, { h with tabs := h.tabs.set i t }) := by simp only [lookupAt, ht, lookup, a]
    have e2 : ({ h with tabs := h.tabs.set i t } : Heap Txt) = h := by
      have : h.tabs.set i t = h.tabs := by
        have := (List.getElem?_eq_some_iff.1 ht).2; rw [← this]; exact List.set_getElem_self _
      rw [this]
    rw [e2] at e
    exact ⟨s, h, l, _, e, g, .refl h, by rw [p2, p3]⟩
theorem syms_does {i level : Nat} {r : Raw} (hc : ∀ c ∈ r.children, C c.key = c) (hd : InDict r) (l : List (Txt × Nat)) : ∀ (h : Heap Txt), (∀ p ∈ l, p ∈ r.symbols) → Sound C h → (∃ t : Tab Txt, h.tabs[i]? = some t ∧ t.raw = r) →
    Does P C (printSyms P i level (l.map Prod.fst)) h (l.map (nameLine level)) := by
  induction l with
  | nil => intro h _ g _ w; exact ⟨h, g, .refl h, rfl⟩
  | cons p l ih =>
    intro h hl g ⟨t, ht, hr⟩
    subst hr
    obtain ⟨s, u, sp, b, e, g1, l1, hs⟩ := lookup_sound g ht ((PstatsMod.get_mem hd).2 (hl p (.head _))) hc
    have e2 : symAt s u = (.ok (symInit p.1 p.2 sp b), u) := by simp only [symAt, hs]
    refine does_heap P e l1 (does_heap P e2 (.refl u) ?_)
    rw [line_eq]
    refine Does.bind P (a := [nameLine level p]) (does_out P g1) fun v g2 l2 => ih v (fun q hq => hl q (.tail _ hq)) g2 ?_
    obtain ⟨t', ht', b1, -, -⟩ := (l1.trans l2).1 i t ht
    exact ⟨t', ht', b1⟩
theorem realAll_key {l : List Raw} (h : RealAll C l) : ∀ c ∈ l, C c.key = c := by
  induction l with
  | nil => intro c hc; cases hc
  | cons r l ih =>
    intro c hc
    cases hc with
    | head => cases r; exact h.1.1
    | tail _ hc => exact ih h.2 c hc
mutual
theorem table_does (file : Txt) : (r : Raw) → ∀ (i level : Nat) (h : Heap Txt), Real C r → Sound C h → (∃ t : Tab Txt, h.tabs[i]? = some t ∧ t.raw = r ∧ t.file = file) → Does P C (printTable P r i level) h (lines file r level)
  | .mk k n ty id ln e s ch => by
    intro i level h hr g ⟨t, ht, r1, r2⟩
    obtain ⟨h1, h2, h3, h4⟩ := hr
    have hty : 0 ≤ t.raw.type ∧ t.raw.type ≤ 6 := by rw [r1]; exact h2
    obtain ⟨y, y1, y2, y3⟩ := getType_eq hty
    unfold printTable lines
    refine does_heap P (a := t) (h' := h) (by simp only [tabAt, ht]) (.refl h) (does_heap P (a := y) (h' := h) (by rw [y1]) (.refl h) ?_)
    rw [head_eq y2 y3, r1, r2, List.append_assoc, List.cons_append]
    refine Does.bind P (a := [_]) (does_out P g) fun u g1 l1 => ?_
    have hid : getIdentifiers t = s.map Prod.fst := by unfold getIdentifiers; rw [r1]; rfl
    rw [hid]
    refine Does.bind P (syms_does P (r := .mk k n ty id ln e s ch) (realAll_key h4) h3 s u (fun _ x => x) g1 ?_) fun v g2 l2 => ?_
    · obtain ⟨t', ht', b1, -, -⟩ := l1.1 i t ht; exact ⟨t', ht', b1.trans r1⟩
    refine Does.bind P (a := [[]]) (does_out P g2) fun x g3 l3 => ?_
    obtain ⟨is, z, e1, g4, l4, a4, -⟩ := childrenAre Txt txtNames C t x rfl (by rw [r1]; exact realAll_key h4) g3
    refine does_heap P e1 l4 ?_
    rw [r1, r2] at a4
    exact tables_does file ch is (level + 1) z h4 g4 a4
theorem tables_does (file : Txt) : (l : List Raw) → ∀ (is : List Nat) (level : Nat) (h : Heap Txt), RealAll C l → Sound C h → Are file h l is → Does P C (printTables P l is level) h (linesAll file l level)
  | [] => by
    intro is level h _ g a w
    cases a; unfold printTables linesAll; exact ⟨h, g, .refl h, rfl⟩
  | r :: l => by
    intro is level h hr g a
    cases a with
    | cons _ _ i is t a1 a2 a3 a4 a5 =>
      unfold printTables linesAll
      exact Does.bind P (table_does file r i level h hr.1 g ⟨t, a1, a2, a3⟩) fun u g1 l1 => tables_does file l is level u hr.2 g1 (a5.later l1)
end

/-! ### The law of main -/

/-- `P.out` as a step -/
def Prog.step (t : Txt) (w : ω) : Option Exc × ω := match P.out t w with | (.ok _, w) => (none, w) | (.error e, w) => (some e, w)
/-- The source of an argument, and its name: `-` is the standard input; a file is opened, read and closed in any case, and an exception of closing wins. -/
inductive Source : Txt → ω → R (Nat × Txt) → ω → Prop where
  | stdin (w s v) : P.stdin w = (.ok s, v) → Source (tx "-") w (.ok (s, tx "<stdin>")) v
  | noStdin (w e v) : P.stdin w = (.error e, v) → Source (tx "-") w (.error e) v
  | noFile (a w e v) : a ≠ tx "-" → P.openF a (tx "rb") w = (.error e, v) → Source a w (.error e) v
  | file (a w f v r u x) : a ≠ tx "-" → P.openF a (tx "rb") w = (.ok f, v) → P.read f v = (r, u) → P.close f u = (.ok (), x) → Source a w (r.map fun s => (s, a)) x
  | noClose (a w f v r u e x) : a ≠ tx "-" → P.openF a (tx "rb") w = (.ok f, v) → P.read f v = (r, u) → P.close f u = (.error e, x) → Source a w (.error e) x
/-- For one argument after the other: the source, the compiler's table for it in the mode 'exec', and its lines. The first exception ends all. -/
inductive Prints : List Txt → ω → R Unit → ω → Prop where
  | done (w) : Prints [] w (.ok ()) w
  | noSource (a l w e v) : Source P a w (.error e) v → Prints (a :: l) w (.error e) v
  | noTable (a l w s n v e u) : Source P a w (.ok (s, n)) v → P.csym s n (tx "exec") none v = (.error e, u) → Prints (a :: l) w (.error e) u
  | broken (a l w s n v r u e x) : Source P a w (.ok (s, n)) v → P.csym s n (tx "exec") none v = (.ok r, u) → Steps ((lines n r 0).map P.step) u (some e) x → Prints (a :: l) w (.error e) x
  | next (a l w s n v r u x q y) : Source P a w (.ok (s, n)) v → P.csym s n (tx "exec") none v = (.ok r, u) → Steps ((lines n r 0).map P.step) u none x → Prints l x q y → Prints (a :: l) w q y
end
abbrev MainFn := ∀ {ω : Type}, Prog ω → List Txt → M (Heap Txt × ω) Unit
/-- No argument is the same as `-`. For tables as the compiler makes them, and any objects of before. -/
def MainLaw (f : MainFn) : Prop := ∀ (ω : Type) (P : Prog ω) (C : Nat → Raw), (∀ s n m o w r v, P.csym s n m o w = (.ok r, v) → Real C r) → ∀ args h w, Sound C h →
  ∃ r h' v, Prints P (if args = [] then [tx "-"] else args) w r v ∧ f P args (h, w) = (r, h', v)

theorem emit_steps {ω : Type} (P : Prog ω) (l : List Txt) (w : ω) : Steps (l.map P.step) w (match (emit P l w).1 with | .ok _ => none | .error e => some e) (emit P l w).2 := by
  induction l generalizing w with
  | nil => exact .done w
  | cons t l ih =>
    rcases a : P.out t w with ⟨e | _, v⟩
    · have : emit P (t :: l) w = (.error e, v) := by simp only [emit, a]
      rw [this]; exact .stop _ _ _ _ _ (by simp only [Prog.step, a])
    · have : emit P (t :: l) w = emit P l v := by simp only [emit, a]
      rw [this]; exact .next _ _ _ _ _ _ (by simp only [Prog.step, a]) (ih v)
theorem source_ex {ω : Type} (P : Prog ω) (a : Txt) (w : ω) : ∃ r v, Source P a w (r.map fun s => (s, if a = tx "-" then tx "<stdin>" else a)) v ∧ (if a = tx "-" then P.stdin else readFile P a) w = (r, v) := by
  by_cases c : a = tx "-"
  · subst c; rw [if_pos rfl, if_pos rfl]
    rcases b : P.stdin w with ⟨e | s, v⟩
    · exact ⟨.error e, v, .noStdin w e v b, rfl⟩
    · exact ⟨.ok s, v, .stdin w s v b, rfl⟩
  · rw [if_neg c, if_neg c]
    rcases b : P.openF a (tx "rb") w with ⟨e | f, v⟩
    · exact ⟨.error e, v, .noFile a w e v c b, by simp only [readFile, b]⟩
    · rcases d : P.read f v with ⟨e | s, u⟩ <;> rcases g : P.close f u with ⟨e' | _, x⟩
      · exact ⟨.error e', x, .noClose a w f v _ u e' x c b d g, by simp only [readFile, b, d, g]⟩
      · exact ⟨.error e, x, .file a w f v (.error e) u x c b d g, by simp only [readFile, b, d, g]⟩
      · exact ⟨.error e', x, .noClose a w f v _ u e' x c b d g, by simp only [readFile, b, d, g]⟩
      · exact ⟨.ok s, x, .file a w f v (.ok s) u x c b d g, by simp only [readFile, b, d, g]⟩
theorem all_law {ω : Type} (P : Prog ω) (C : Nat → Raw) (hr : ∀ s n m o w r v, P.csym s n m o w = (.ok r, v) → Real C r) (l : List Txt) : ∀ h w, Sound C h → ∃ r h' v, Prints P l w r v ∧ mainAll P l (h, w) = (r, h', v) := by
  induction l with
  | nil => intro h w _; exact ⟨_, h, w, .done w, rfl⟩
  | cons a l ih =>
    intro h w g
    obtain ⟨r, v, s1, s2⟩ := source_ex P a w
    have o1 : onWorld (if a = tx "-" then P.stdin else readFile P a) (h, w) = (r, h, v) := by unfold onWorld; simp only [s2]
    rcases r with e | s
    · exact ⟨_, h, v, .noSource a l w e v s1, bind_err _ _ (bind_err _ _ o1)⟩
    generalize hn : (if a = tx "-" then tx "<stdin>" else a) = n at s1
    have one : mainOne P a (h, w) = (onWorld (P.csym s n (tx "exec") none) >>= fun raw => onHeap (make txtNames raw n) >>= fun i => printTable P raw i 0) (h, v) := by
      unfold mainOne; rw [bind_ok _ _ o1]; simp only [hn]
    rcases t1 : P.csym s n (tx "exec") none v with ⟨e | raw, u⟩
    · have o2 : onWorld (P.csym s n (tx "exec") none) (h, v) = (.error e, h, u) := by unfold onWorld; simp only [t1]
      exact ⟨_, h, u, .noTable a l w s n v e u s1 t1, bind_err _ _ (one.trans (bind_err _ _ o2))⟩
    · have o2 : onWorld (P.csym s n (tx "exec") none) (h, v) = (.ok raw, h, u) := by unfold onWorld; simp only [t1]
      have real := hr _ _ _ _ _ _ _ t1
      have key : C raw.key = raw := realAll_key (l := [raw]) ⟨real, trivial⟩ raw (.head _)
      obtain ⟨i, h1, e1, g1, l1, -, t, ht, r1, r2, -⟩ := make_sound (N := txtNames) (file := n) rfl key g
      obtain ⟨h2, g2, l2, e2⟩ := does_heap P (k := fun i => printTable P raw i 0) e1 l1 (table_does P n raw i 0 h1 real g1 ⟨t, ht, r1, r2⟩) u
      have o3 : mainOne P a (h, w) = ((emit P (lines n raw 0) u).1, h2, (emit P (lines n raw 0) u).2) := one.trans ((bind_ok _ _ o2).trans e2)
      have st := emit_steps P (lines n raw 0) u
      rcases em : emit P (lines n raw 0) u with ⟨e | _, x⟩ <;> rw [em] at o3 st
      · exact ⟨_, h2, x, .broken a l w s n v raw u e x s1 t1 st, bind_err _ _ o3⟩
      · obtain ⟨q, h3, y, p, e3⟩ := ih h2 x g2
        exact ⟨q, h3, y, .next a l w s n v raw u x q y s1 t1 st p, (bind_ok _ _ o3).trans e3⟩
theorem main_law : MainLaw @main := by
  intro ω P C hr args h w g
  obtain ⟨r, h', v, a, b⟩ := all_law P C hr (if args = [] then [tx "-"] else args) h w g
  refine ⟨r, h', v, a, ?_⟩
  have : (if args.isEmpty then [tx "-"] else args) = if args = [] then [tx "-"] else args := by cases args <;> rfl
  unfold main; rw [this]; exact b
end PyLean.CoreLibs.SymMod
