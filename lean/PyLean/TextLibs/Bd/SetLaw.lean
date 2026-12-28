import PyLean.TextLibs.Bd.BreakLaw

/-! set_break, the breakpoints of another Bdb, and where a breakpoint takes effect -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Bd

open PyLean PyLean.CoreLibs.Cli

/-! ### break_anywhere -/
/-- Some line with a breakpoint in the file of the frame is one of its code, and not above its first line. -/
def Any (w : W) (f : Nat) : Prop := ∃ l ∈ linesOf w (name w (w.fr f).code.file), (w.fr f).code.first ≤ l ∧ l ∈ (w.fr f).code.lines
def AnyLaw (p : Nat → W → Bool × W) (q : Int → Code → Bool) : Prop := (∀ f w, ∃ b w1, p f w = (b, w1) ∧ Named w w1 ∧ (b = true ↔ Any w f)) ∧ ∀ l c, q l c = true ↔ c.first ≤ l ∧ l ∈ c.lines
theorem lineno_iff (l : Int) (c : Code) : linenoIn l c = true ↔ c.first ≤ l ∧ l ∈ c.lines := by
  unfold linenoIn; split
  · next h => simp; intro h1; omega
  · next h => simp; intro _; omega
theorem anyLaw_proven : AnyLaw breakAnywhere linenoIn := by
  refine ⟨fun f w => ?_, lineno_iff⟩
  obtain ⟨hn, N⟩ := canonic_ok (w.fr f).code.file w
  have hf : (canonic (w.fr f).code.file w).2.fr = w.fr := by obtain ⟨c, h, _⟩ := N; rw [h]
  unfold breakAnywhere Any linesOf; dsimp only; rw [hn, N.breaks, hf]
  cases hd : dget (name w (w.fr f).code.file) w.breaks with
  | none => exact ⟨_, _, rfl, N, by simp⟩
  | some ls => exact ⟨_, _, rfl, N, by simp [lineno_iff]⟩

/-! ### The frames above -/
/-- g is f or one of its callers. -/
inductive Up (w : W) : Option Nat → Nat → Prop
  | here (f) : Up w (some f) f
  | back (f g) : Up w (w.fr f).back g → Up w (some f) g
/-- A frame is made after the frame that called it. -/
def Older (w : W) : Prop := ∀ f g, (w.fr f).back = some g → g < f
theorem Up.same {w w' : W} (h : ∀ f, (w'.fr f).back = (w.fr f).back) {o g} (u : Up w o g) : Up w' o g := by
  induction u with
  | here f => exact .here f
  | back f g _ ih => exact .back f g (by rw [h]; exact ih)
theorem Up.none {w : W} {g} (u : Up w none g) : False := by cases u
theorem Up.lt {w : W} (O : Older w) {o g} (u : Up w o g) : ∀ f, o = some f → g ≤ f := by
  induction u with
  | here f => intro f' h; cases h; exact Nat.le_refl _
  | back f g u ih =>
    intro f' h; cases h
    cases hb : (w.fr f).back with
    | none => rw [hb] at u; exact u.none.elim
    | some b => have := ih b hb; have := O f b hb; omega
theorem up_iff {w : W} (f g : Nat) : Up w (some f) g ↔ g = f ∨ Up w (w.fr f).back g := ⟨fun u => by cases u; exact .inl rfl; next h => exact .inr h, fun h => by rcases h with rfl | h; exact .here _; exact .back _ _ h⟩
/-- The frames get the trace function when a breakpoint may be in them; nothing else changes. -/
def Traced (w w' : W) (o : Option Nat) : Prop := ∃ c F, w' = { w with cache := c, fr := F } ∧ (∀ x, name w' x = name w x) ∧ ∀ g, ((Up w o g ∧ Any w g) → F g = { w.fr g with trace := true }) ∧ (¬(Up w o g ∧ Any w g) → F g = w.fr g)
theorem any_same {w w' : W} (h1 : w'.breaks = w.breaks) (h2 : ∀ x, name w' x = name w x) (g : Nat) (h3 : (w'.fr g).code = (w.fr g).code) : Any w' g ↔ Any w g := by
  unfold Any linesOf; rw [h1, h3, h2]
open Classical in
theorem traceFrames_ok : ∀ (n : Nat) (o : Option Nat) (w : W), Older w → fuel o ≤ n → Traced w (traceFrames n o w) o
  | n, none, w, _, _ => by
    have : traceFrames n none w = w := by cases n <;> rfl
    rw [this]; exact ⟨w.cache, w.fr, rfl, fun _ => rfl, fun g => ⟨fun h => h.1.none.elim, fun _ => rfl⟩⟩
  | 0, some f, w, _, h => by simp [fuel] at h
  | n + 1, some f, w, O, h => by
    obtain ⟨b, w1, e, N, hb⟩ := anyLaw_proven.1 f w
    unfold traceFrames; rw [e]; dsimp only
    obtain ⟨c, rfl, hN⟩ := N
    generalize hw : (if b = true then W.setFr { w with cache := c } f fun x => { x with trace := true } else { w with cache := c }) = w2
    have F2 : w2 = { w with cache := c, fr := fun g => if g = f ∧ Any w f then { w.fr g with trace := true } else w.fr g } := by
      rw [← hw]
      by_cases h1 : Any w f
      · rw [if_pos (hb.2 h1)]; unfold W.setFr; congr 1; funext g; unfold updN; by_cases h2 : g = f <;> simp [h1, h2]
      · rw [if_neg fun h2 => h1 (hb.1 h2)]; congr 1; funext g; simp [h1]
    have hbk : ∀ g, (w2.fr g).back = (w.fr g).back := fun g => by rw [F2]; dsimp only; split <;> rfl
    have hcd : ∀ g, (w2.fr g).code = (w.fr g).code := fun g => by rw [F2]; dsimp only; split <;> rfl
    have nm : ∀ x, name w2 x = name w x := fun x => by rw [← hN x, name_eq, name_eq, F2]
    have hbr : w2.breaks = w.breaks := by rw [F2]
    have O2 : Older w2 := fun a b h => O a b (by rw [← hbk]; exact h)
    have fu : fuel (w2.fr f).back ≤ n := by
      cases h1 : (w2.fr f).back with
      | none => simp [fuel]
      | some b => have := O2 f b h1; simp only [fuel] at h ⊢; omega
    obtain ⟨c3, F3, e3, n3, H⟩ := traceFrames_ok n (w2.fr f).back w2 O2 fu
    rw [e3] at n3 ⊢
    refine ⟨c3, F3, by rw [F2], fun x => (n3 x).trans (nm x), fun g => ?_⟩
    have a := any_same hbr nm g (hcd g)
    have u : Up w2 (w2.fr f).back g ↔ Up w (w.fr f).back g := by
      rw [hbk]; exact ⟨fun u => u.same fun x => (hbk x).symm, fun u => u.same hbk⟩
    have H := H g
    rw [a, u] at H
    have F2g : w2.fr g = if g = f ∧ Any w f then { w.fr g with trace := true } else w.fr g := by rw [F2]
    rw [up_iff]
    by_cases hu : Up w (w.fr f).back g ∧ Any w g
    · refine ⟨fun _ => ?_, fun h => absurd ⟨.inr hu.1, hu.2⟩ h⟩
      rw [H.1 hu, F2g]; split <;> rfl
    · rw [H.2 hu, F2g]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rcases h.1 with h1 | h1
        · subst h1; rw [if_pos ⟨rfl, h.2⟩]
        · exact absurd ⟨h1, h.2⟩ hu
      · rw [if_neg]; rintro ⟨h1, h2⟩; subst h1; exact h ⟨.inl rfl, h2⟩

/-! ### set_break -/
/-- The breakpoint that set_break makes -/
def fresh (w : W) (f : T) (l : Int) (t : Bool) (c u : Option T) : BP := { file := f, line := l, temp := t, cond := c, func := u, number := w.next }
/-- The state with one breakpoint more: the next number, at the end of the list by number, and behind the others of its line; the line at the end of those of the file, if it is not there. -/
def Set1 (w w' : W) (f : T) (l : Int) (t : Bool) (c u : Option T) : Prop := ∃ d b, w' = { w with bp := updN w.bp w.top fun _ => fresh w f l t c u, top := w.top + 1, next := w.next + 1, bynum := w.bynum ++ [some w.top], bplist := d, breaks := b } ∧ Own w' ∧
  (∀ k, atKey w' k = if k = (f, l) then atKey w k ++ [w.top] else atKey w k) ∧ ∀ g, dget g b = if g = f then some (if l ∈ linesOf w f then linesOf w f else linesOf w f ++ [l]) else dget g w.breaks
def SetLaw (p : T → Int → Bool → Option T → Option T → W → R (Option T)) : Prop := ∀ (f : T) (l : Int) (t : Bool) (c u : Option T) (w : W), Own w → Older w → ∃ w1, Named w w1 ∧
  (¬(1 ≤ l ∧ ∃ x, (w.files (name w f))[l.toNat - 1]? = some x ∧ x ≠ []) → p f l t c u w = (if Long l then .error limitE else .ok (some (cs "Line " ++ name w f ++ cs ":" ++ num l ++ cs " does not exist")), w1)) ∧
  (1 ≤ l ∧ (∃ x, (w.files (name w f))[l.toNat - 1]? = some x ∧ x ≠ []) → ∃ w2 w3, Set1 w1 w2 (name w f) l t c u ∧ Traced w2 w3 w2.enter ∧ p f l t c u w = (.ok none, w3))
theorem getline_iff (f : T) (l : Int) (w : W) : getline f l w ≠ [] ↔ 1 ≤ l ∧ ∃ x, (w.files f)[l.toNat - 1]? = some x ∧ x ≠ [] := by
  unfold getline
  by_cases h : 1 ≤ l ∧ l ≤ (w.files f).length
  · rw [if_pos h]
    have hl : l.toNat - 1 < (w.files f).length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]
    simp [h.1]
  · rw [if_neg h]
    refine ⟨fun h => absurd rfl h, fun ⟨h1, x, h2, _⟩ => ?_⟩
    have := (List.getElem?_eq_some_iff.1 h2).1
    omega
theorem mk_after {w : W} (O : Own w) (f : T) (l : Int) (t : Bool) (c u : Option T) : Set1 w (mkBp f l t c u (addToBreaks f l w)).2 f l t c u := by
  have C : Cls (addToBreaks f l w) := ⟨O.cls.next, O.cls.zero, O.cls.num, O.cls.keys, O.cls.list⟩
  obtain ⟨d, e, C2, A⟩ := mkBp_ok C f l t c u
  have G : ∀ g, dget g (addToBreaks f l w).breaks = if g = f then some (if l ∈ linesOf w f then linesOf w f else linesOf w f ++ [l]) else dget g w.breaks := fun g => dget_dset _ _ _ _
  have A : ∀ k, atKey (mkBp f l t c u (addToBreaks f l w)).2 k = if k = (f, l) then atKey w k ++ [w.top] else atKey w k := A
  have eb : (mkBp f l t c u (addToBreaks f l w)).2.breaks = (addToBreaks f l w).breaks := by rw [e]
  refine ⟨d, (addToBreaks f l w).breaks, by rw [e]; rfl, ⟨C2, by rw [eb]; exact nodup_dset _ _ O.files, fun g ls h => ?_, fun g m => ?_⟩, A, G⟩
  · rw [eb, G] at h; split at h
    · cases h; split
      · next h1 => exact ⟨List.ne_nil_of_mem h1, by unfold linesOf; cases hd : dget f w.breaks with | none => exact .nil | some x => exact (O.lines _ _ hd).2⟩
      · next h1 => refine ⟨by simp, List.nodup_append.2 ⟨by unfold linesOf; cases hd : dget f w.breaks with | none => exact .nil | some x => exact (O.lines _ _ hd).2, by simp, fun a ha b hb q => h1 (by simp at hb; rw [← hb, ← q]; exact ha)⟩⟩
    · exact O.lines g ls h
  · rw [eb, G, A]
    have om := O.mem g m
    by_cases hg : g = f
    · subst hg; rw [if_pos rfl]; dsimp only [Option.getD_some]
      have om : m ∈ linesOf w g ↔ atKey w (g, m) ≠ [] := om
      by_cases hm : m = l
      · subst hm; rw [if_pos rfl]; split <;> simp_all
      · rw [if_neg (c := (g, m) = (g, l)) (by simpa using hm), ← om]; split <;> simp [hm]
    · rw [if_neg hg, if_neg fun e => hg (Prod.mk.inj e).1]; exact om
theorem setLaw_proven : SetLaw setBreak := by
  intro f l t c u w O Ol
  obtain ⟨hn, N⟩ := canonic_ok f w
  have hfl : (canonic f w).2.files = w.files ∧ (canonic f w).2.fr = w.fr := by obtain ⟨c, h, _⟩ := N; rw [h]; exact ⟨rfl, rfl⟩
  have gl := getline_iff (name w f) l (canonic f w).2
  rw [hfl.1] at gl
  refine ⟨(canonic f w).2, N, fun h => ?_, fun h => ?_⟩
  · unfold setBreak; dsimp only; rw [hn, if_pos (Classical.not_not.1 fun h1 => h (gl.1 h1))]; unfold numE; by_cases h : Long l <;> simp [h, Except.map]
  · have S := mk_after (N.own O) (name w f) l t c u
    refine ⟨_, _, S, traceFrames_ok _ _ _ ?_ (Nat.le_refl _), ?_⟩
    · obtain ⟨d, b, e, _⟩ := S
      rw [e]; intro a b h; exact Ol a b (by rw [← hfl.2]; exact h)
    · unfold setBreak; dsimp only; rw [hn, if_neg (gl.2 h)]

/-! ### _load_breaks -/
/-- A new Bdb, which has no breaks, gets all places that have breakpoints: its breaks agree with the lists of the class then. -/
def LoadLaw (p : W → W) : Prop := ∀ w, Cls w → w.breaks = [] → ∃ b, p w = { w with breaks := b } ∧ Own { w with breaks := b }
theorem load_go : ∀ (L : List (Key × List Nat)) (w : W), ∃ b, L.foldl (fun w p => addToBreaks p.1.1 p.1.2 w) w = { w with breaks := b } ∧ ((w.breaks.map (·.1)).Nodup → (b.map (·.1)).Nodup) ∧
    ((∀ f ls, dget f w.breaks = some ls → ls ≠ [] ∧ ls.Nodup) → ∀ f ls, dget f b = some ls → ls ≠ [] ∧ ls.Nodup) ∧ ∀ f l, l ∈ (dget f b).getD [] ↔ l ∈ (dget f w.breaks).getD [] ∨ (f, l) ∈ L.map (·.1)
  | [], w => ⟨w.breaks, rfl, id, id, fun f l => by simp⟩
  | p :: r, w => by
    obtain ⟨b, e, h1, h2, h3⟩ := load_go r (addToBreaks p.1.1 p.1.2 w)
    have G : ∀ g, dget g (addToBreaks p.1.1 p.1.2 w).breaks = if g = p.1.1 then some (if p.1.2 ∈ linesOf w p.1.1 then linesOf w p.1.1 else linesOf w p.1.1 ++ [p.1.2]) else dget g w.breaks := fun g => dget_dset _ _ _ _
    refine ⟨b, e, fun h => h1 (nodup_dset _ _ h), fun h => h2 fun f ls hd => ?_, fun f l => ?_⟩
    · rw [G] at hd; split at hd
      · cases hd
        have nd : (linesOf w p.1.1).Nodup := by unfold linesOf; cases hd : dget p.1.1 w.breaks with | none => exact .nil | some x => exact (h _ _ hd).2
        split
        · next h1 => exact ⟨List.ne_nil_of_mem h1, nd⟩
        · next h1 => refine ⟨by simp, List.nodup_append.2 ⟨nd, by simp, fun a ha b hb e => ?_⟩⟩
                     simp at hb; subst hb; exact h1 (e ▸ ha)
      · exact h f ls hd
    · rw [h3, G]
      obtain ⟨⟨a, m⟩, x⟩ := p
      dsimp only
      by_cases hf : f = a
      · subst hf; rw [if_pos rfl]; dsimp only [Option.getD_some]
        show _ ↔ l ∈ linesOf w f ∨ _
        by_cases hm : l = m
        · subst hm; split <;> simp_all
        · have : ¬(f, l) = (f, m) := by simpa using hm
          simp only [List.map_cons, List.mem_cons, this, false_or]; split <;> simp [hm]
      · rw [if_neg hf]
        have : ¬(f, l) = (a, m) := fun e => hf (Prod.mk.inj e).1
        simp only [List.map_cons, List.mem_cons, this, false_or]
theorem mem_keys {K V : Type} [DecidableEq K] (k : K) : ∀ d : List (K × V), k ∈ d.map (·.1) ↔ dget k d ≠ none
  | [] => by simp [dget]
  | (a, v) :: r => by
    unfold dget; by_cases h : a = k
    · subst h; simp
    · rw [if_neg h, ← mem_keys k r]; simp only [List.map_cons, List.mem_cons]; exact ⟨fun q => q.resolve_left fun e => h e.symm, .inr⟩
theorem loadLaw_proven : LoadLaw loadBreaks := by
  intro w C h
  obtain ⟨b, e, h1, h2, h3⟩ := load_go w.bplist w
  refine ⟨b, e, ⟨C.next, C.zero, C.num, C.keys, C.list⟩, h1 (by rw [h]; exact .nil), h2 (by rw [h]; intro _ _ h; cases h), fun f l => ?_⟩
  show l ∈ (dget f b).getD [] ↔ atKey w (f, l) ≠ []
  rw [h3, h, mem_keys, C.list]
  simp [dget]

/-! ### checkfuncname and effective -/
/-- The frame is where the breakpoint is: by line, at its line; by function, in a function of that name, at the first line where it was seen there. -/
def Here (b : BP) (x : Fr) : Prop := (b.func = none ∨ b.func = some []) ∧ b.line = x.line ∨ ∃ n, b.func = some n ∧ n ≠ [] ∧ x.code.name = n ∧ (b.first = none ∨ b.first = some 0 ∨ b.first = some x.line)
/-- What the breakpoint keeps of it: the first line, when it is there by function -/
def seen (b : BP) (x : Fr) : BP := match b.func with | some (_ :: _) => { b with first := some x.line } | _ => b
def CheckLaw (p : BP → Fr → Bool × BP) : Prop := ∀ b x, (Here b x → p b x = (true, seen b x)) ∧ (¬Here b x → p b x = (false, b))
theorem checkLaw_proven : CheckLaw checkfuncname := by
  intro b x
  unfold checkfuncname Here seen
  cases hf : b.func with
  | none => simp only [truthy, if_true]; by_cases h : b.line = x.line <;> simp [h]
  | some n => cases n with
    | nil => simp only [truthy, if_true]; by_cases h : b.line = x.line <;> simp [h]
    | cons a r =>
      simp only [truthy]
      by_cases hn : x.code.name = a :: r
      · rw [hn]
        have fe : (∃ n, some (a :: r) = some n ∧ n ≠ [] ∧ a :: r = n ∧ (b.first = none ∨ b.first = some 0 ∨ b.first = some x.line)) ↔ (b.first = none ∨ b.first = some 0 ∨ b.first = some x.line) :=
          ⟨fun ⟨_, _, _, _, h⟩ => h, fun h => ⟨_, rfl, by simp, rfl, h⟩⟩
        by_cases h1 : b.first = none ∨ b.first = some 0
        · have : b.first = none ∨ b.first = some 0 ∨ b.first = some x.line := h1.elim .inl fun h => .inr (.inl h)
          rcases h1 with h1 | h1 <;> simp [h1]
        · by_cases h2 : b.first = some x.line
          · have h0 : x.line ≠ 0 := fun h => h1 (.inr (by rw [h2, h]))
            cases b; simp_all
          · simp [not_or.1 h1, h2]
      · have : ¬some (a :: r) = some x.code.name := fun e => hn (by injection e with e; exact e.symm)
        simp [hn, this]
/-- Whether the condition lets it count: none, or true -/
def Holds (ev : T → Ans) (b : BP) : Prop := b.cond = none ∨ b.cond = some [] ∨ ∃ c, b.cond = some c ∧ c ≠ [] ∧ ev c = .yes
def hit (b : BP) (x : Fr) : BP := { seen b x with hits := b.hits + 1 }
/-- What one breakpoint says: nothing (none), or that the debugger stops, and if a temporary one may go -/
inductive One (ev : T → Ans) (x : Fr) (b : BP) : BP → Option Bool → Prop
  | off : b.enabled = false ∨ ¬Here b x → One ev x b b none
  | no (c) : b.enabled = true → Here b x → b.cond = some c → c ≠ [] → ev c = .no → One ev x b (hit b x) none
  | ignored : b.enabled = true → Here b x → Holds ev b → 0 < b.ignore → One ev x b { hit b x with ignore := b.ignore - 1 } none
  | stop : b.enabled = true → Here b x → Holds ev b → b.ignore ≤ 0 → One ev x b (hit b x) (some true)
  | raises (c) : b.enabled = true → Here b x → b.cond = some c → c ≠ [] → ev c = .raises → One ev x b (hit b x) (some false)
/-- The breakpoints of the line are asked in order, up to the first that says stop. -/
inductive Walk (ev : T → Ans) (x : Fr) : W → List Nat → W → Option (Nat × Bool) → Prop
  | nil (w) : Walk ev x w [] w none
  | stop (w i r b a) : One ev x (w.bp i) b (some a) → Walk ev x w (i :: r) (w.setBp i fun _ => b) (some (i, a))
  | next (w i r b w' a) : One ev x (w.bp i) b none → Walk ev x (w.setBp i fun _ => b) r w' a → Walk ev x w (i :: r) w' a
def EffectiveLaw (p : (T → Ans) → T → Int → Fr → W → R (Option (Nat × Bool))) : Prop := ∀ (ev : T → Ans) (f : T) (l : Int) (x : Fr) (w : W),
  (dget (f, l) w.bplist = none → p ev f l x w = (.error (keyErr (f, l)), w)) ∧
  (∀ bs, dget (f, l) w.bplist = some bs → ∃ w' a, Walk ev x w bs w' a ∧ p ev f l x w = (.ok a, w'))
theorem setBp_twice (w : W) (i : Nat) (f g : BP → BP) : (w.setBp i f).setBp i g = w.setBp i fun b => g (f b) := by
  unfold W.setBp; congr 1; funext j; unfold updN; by_cases h : j = i <;> simp [h]
theorem setBp_const (w : W) (i : Nat) (f : BP → BP) : w.setBp i f = w.setBp i fun _ => f (w.bp i) := by
  unfold W.setBp; congr 1; funext j; unfold updN; by_cases h : j = i <;> simp [h]
theorem setBp_same (w : W) (i : Nat) : w.setBp i (fun _ => w.bp i) = w := by
  unfold W.setBp; rw [show updN w.bp i (fun _ => w.bp i) = w.bp by funext j; unfold updN; by_cases h : j = i <;> simp [h]]
theorem setBp_at (w : W) (i : Nat) (f : BP → BP) : (w.setBp i f).bp i = f (w.bp i) := by unfold W.setBp updN; simp
theorem effLoop_ok (ev : T → Ans) (x : Fr) : ∀ (l : List Nat) (w : W), Walk ev x w l (effLoop ev x l w).2 (effLoop ev x l w).1
  | [], w => .nil w
  | i :: r, w => by
    unfold effLoop
    by_cases he : (w.bp i).enabled = false
    · rw [if_pos he]; exact .next _ i r (w.bp i) _ _ (.off (.inl he)) (by rw [setBp_same]; exact effLoop_ok ev x r w)
    · rw [if_neg he]
      have he : (w.bp i).enabled = true := by simpa using he
      obtain ⟨c1, c2⟩ := checkLaw_proven (w.bp i) x
      by_cases hh : Here (w.bp i) x
      · rw [c1 hh]; dsimp only
        rw [if_neg (by simp)]
        have hs : ∀ b : BP, (seen b x).cond = b.cond ∧ (seen b x).ignore = b.ignore ∧ (seen b x).hits = b.hits := fun b => by unfold seen; split <;> exact ⟨rfl, rfl, rfl⟩
        obtain ⟨s1, s2, s3⟩ := hs (w.bp i)
        have hx : ((w.setBp i fun _ => seen (w.bp i) x).setBp i fun b => { b with hits := b.hits + 1 }) = w.setBp i fun _ => hit (w.bp i) x := by rw [setBp_twice]; unfold hit; rw [← s3]
        rw [hx, s1, s2]
        have ig : ({ hit (w.bp i) x with ignore := (hit (w.bp i) x).ignore - 1 } : BP) = { hit (w.bp i) x with ignore := (w.bp i).ignore - 1 } := by rw [show (hit (w.bp i) x).ignore = (w.bp i).ignore from s2]
        have hold : Holds ev (w.bp i) → Walk ev x w (i :: r)
            (if (w.bp i).ignore > 0 then effLoop ev x r ((w.setBp i fun _ => hit (w.bp i) x).setBp i fun b => { b with ignore := b.ignore - 1 }) else (some (i, true), w.setBp i fun _ => hit (w.bp i) x)).2
            (if (w.bp i).ignore > 0 then effLoop ev x r ((w.setBp i fun _ => hit (w.bp i) x).setBp i fun b => { b with ignore := b.ignore - 1 }) else (some (i, true), w.setBp i fun _ => hit (w.bp i) x)).1 := fun hd => by
          split
          · next h => rw [setBp_twice, ig]; exact .next _ i r _ _ _ (.ignored he hh hd h) (effLoop_ok ev x r _)
          · next h => exact .stop _ i r _ _ (.stop he hh hd (by omega))
        cases hc : (w.bp i).cond with
        | none => rw [if_pos (show truthy none = false from rfl)]; exact hold (.inl hc)
        | some c => cases c with
          | nil => rw [if_pos (show truthy (some []) = false from rfl)]; exact hold (.inr (.inl hc))
          | cons a t =>
            rw [if_neg (show ¬truthy (some (a :: t)) = false by simp [truthy])]
            dsimp only [Option.getD_some]
            cases hv : ev (a :: t) with
            | yes => exact hold (.inr (.inr ⟨_, hc, by simp, hv⟩))
            | no => exact .next _ i r _ _ _ (.no _ he hh hc (by simp) hv) (effLoop_ok ev x r _)
            | raises => exact .stop _ i r _ _ (.raises _ he hh hc (by simp) hv)
      · rw [c2 hh]; dsimp only; rw [if_pos rfl, setBp_same]
        exact .next _ i r (w.bp i) _ _ (.off (.inr hh)) (by rw [setBp_same]; exact effLoop_ok ev x r w)
theorem effectiveLaw_proven : EffectiveLaw effective := by
  intro ev f l x w
  refine ⟨fun h => by unfold effective; rw [h], fun bs h => ⟨_, _, effLoop_ok ev x bs w, by unfold effective; rw [h]⟩⟩

/-! ### break_here -/
/-- The breakpoints that a line event looks at: those of its line, or else those of the first line of the code -/
def spot (w : W) (f : Nat) : List Nat := let n := name w (w.fr f).code.file
  if atKey w (n, (w.fr f).line) ≠ [] then atKey w (n, (w.fr f).line) else atKey w (n, (w.fr f).code.first)
/-- None there: no. Else they are asked. When one says stop, its number is kept, and a temporary one goes by do_clear, unless its condition raised; then yes, or what do_clear raises. -/
def BreakLaw (p : (T → Ans) → (T → W → R Unit) → Nat → W → R Bool) : Prop := ∀ (ev : T → Ans) (dc : T → W → R Unit) (f : Nat) (w : W), Own w → ∃ w1 w2 a, Named w w1 ∧ Walk ev (w.fr f) w1 (spot w f) w2 a ∧ p ev dc f w = match a with
  | none => (.ok false, w2)
  | some (i, may) => let w3 := { w2 with current := some (w2.bp i).number }
    if may = true ∧ (w2.bp i).temp = true then if Long (w2.bp i).number then (.error limitE, w3) else (match dc (num (w2.bp i).number) w3 with | (.ok (), w4) => (.ok true, w4) | (.error e, w4) => (.error e, w4)) else (.ok true, w3)
theorem breakLaw_proven : BreakLaw breakHere := by
  intro ev dc f w O
  obtain ⟨hn, N⟩ := canonic_ok (w.fr f).code.file w
  have O1 := N.own O
  have go : ∀ l, atKey w (name w (w.fr f).code.file, l) ≠ [] → ∃ w2 a, Walk ev (w.fr f) (canonic (w.fr f).code.file w).2 (atKey w (name w (w.fr f).code.file, l)) w2 a ∧ effective ev (name w (w.fr f).code.file) l (w.fr f) (canonic (w.fr f).code.file w).2 = (.ok a, w2) := fun l hl => by
    have := O1.cls.list (name w (w.fr f).code.file, l)
    rw [N.at_, if_neg hl] at this
    exact (effectiveLaw_proven ev _ l (w.fr f) _).2 _ this
  refine ⟨(canonic (w.fr f).code.file w).2, ?_⟩
  unfold breakHere spot; dsimp only; rw [hn, N.breaks]
  cases hd : dget (name w (w.fr f).code.file) w.breaks with
  | none => rw [O.none hd, O.none hd]; exact ⟨_, none, N, by simpa using .nil _, rfl⟩
  | some ls =>
    dsimp only
    have m1 := O.some hd (w.fr f).line; have m2 := O.some hd (w.fr f).code.first
    by_cases h1 : (w.fr f).line ∈ ls
    · rw [if_pos (c := atKey w (name w (w.fr f).code.file, (w.fr f).line) ≠ []) (m1.1 h1), if_neg (fun h => h.1 h1), if_pos h1]
      obtain ⟨w2, a, W, e⟩ := go _ (m1.1 h1)
      refine ⟨w2, a, N, W, ?_⟩
      rw [e]; dsimp only [bnd]
      cases a with
      | none => rfl
      | some p => obtain ⟨i, may⟩ := p
                  dsimp only; split
                  · unfold numE; by_cases hl : Long (w2.bp i).number
                    · simp only [if_pos hl]
                    · simp only [if_neg hl]; generalize dc _ _ = z; obtain ⟨z, z'⟩ := z; cases z <;> rfl
                  · rfl
    · rw [if_neg (c := atKey w (name w (w.fr f).code.file, (w.fr f).line) ≠ []) (fun h => h1 (m1.2 h))]
      by_cases h2 : (w.fr f).code.first ∈ ls
      · rw [if_neg (fun h => h.2 h2), if_neg h1]
        obtain ⟨w2, a, W, e⟩ := go _ (m2.1 h2)
        refine ⟨w2, a, N, W, ?_⟩
        rw [e]; dsimp only [bnd]
        cases a with
        | none => rfl
        | some p => obtain ⟨i, may⟩ := p
                    dsimp only; split
                    · unfold numE; by_cases hl : Long (w2.bp i).number
                      · simp only [if_pos hl]
                      · simp only [if_neg hl]; generalize dc _ _ = z; obtain ⟨z, z'⟩ := z; cases z <;> rfl
                    · rfl
      · rw [if_pos ⟨h1, h2⟩]
        have : atKey w (name w (w.fr f).code.file, (w.fr f).code.first) = [] := by simpa using fun h => h2 (m2.2 h)
        rw [this]; exact ⟨_, none, N, .nil _, rfl⟩
end PyLean.TextLibs.Bd
