import PyLean.CoreLibs.Exs.Proofs

/-! What the laws of Exs mean for a program: setting an exception never fails to set one; the usual `raise`; chains of contexts stay finite; `except` with tuples in tuples -/

namespace PyLean.CoreLibs.Exs

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt
open PyLean.CoreLibs.Gal (Made Rec Lv)
open PyLean.CoreLibs.Osv (u8)

section
variable {O S : Type}
/-- A tuple with at most n levels of tuples in it -/
def Flat (W : World O S) (s : St O S) : Nat → O → Prop
  | 0, x => W.isTuple x s = false
  | n + 1, x => W.isTuple x s = true → ∀ i ∈ W.items x s, Flat W s n i
/-- l is x, or an item of it that is no tuple, at any level. -/
inductive Leaf (W : World O S) (s : St O S) : O → O → Prop
  | self {x} : W.isTuple x s = false → Leaf W s x x
  | item {x i l} : W.isTuple x s = true → i ∈ W.items x s → Leaf W s i l → Leaf W s x l
/-- `except l` takes e: the class of e, or e when it is no exception, is a subclass of l, or is l itself when one of the two is no class of exceptions. -/
def Fits (W : World O S) (s : St O S) (e l : O) : Prop := ∀ c, (W.isExc e s = true → c = W.typeOf e s) → (W.isExc e s = false → c = e) →
  (W.isExcClass c s = true ∧ W.isExcClass l s = true → W.subtype c l s = true) ∧ (¬(W.isExcClass c s = true ∧ W.isExcClass l s = true) → c = l)
/-- The chain of contexts from c ends. -/
def Ends (ctx : O → Option O) (c : O) : Prop := ∃ n, up ctx c n = none
end

structure Deep (F : Fns) : Prop where
  /-- PyErr_SetObject() comes back, and an exception is set: the one that was asked for, or the one of an error on the way. -/
  sets : ∀ {O S : Type} [DecidableEq O] (W : World O S) exc val s y, Gives (F.setObject W exc val) s y → ∃ s' e, y = (.ok (), s') ∧ s'.cur = some e
  /-- `raise C`: a new exception e without a traceback is set; the exception h that is handled becomes its context, and without one nothing but the set exception changes. -/
  raises : ∀ {O S : Type} [DecidableEq O] (W : World O S) t e s s1 i h, W.isExcClass t s = true → W.callNoArgs t (s.set none) = (.ok e, s1) → W.isExc e s1 = true → W.tb e s1 = none → TopAt s1 i h →
    (h = none ∨ h = some W.none → Gives (F.setNone W t) s (.ok (), s1.set (some e))) ∧
    (∀ c, h = some c → c ≠ W.none → c ≠ e → (∀ n, up s1.ctx c n ≠ some e) → Ends s1.ctx c → W.tb e { s1 with ctx := fun a => if a = e then some c else s1.ctx a } = none → W.isExc e { s1 with ctx := fun a => if a = e then some c else s1.ctx a } = true →
      Gives (F.setNone W t) s (.ok (), { s1 with cur := some e, ctx := fun a => if a = e then some c else s1.ctx a }))
  /-- The exception v gets the handled exception c as its context, and the chain of c is cut before v: when the chain of c ended, that of v ends too, and v is not in it twice. -/
  chains : ∀ {O S : Type} [DecidableEq O] v c (s s' : St O S), c ≠ v → CutTo v c s s' → Ends s.ctx c → Ends (fun a => if a = v then some c else s'.ctx a) v
  /-- `except x` for an exception, with tuples in tuples: whether one of the classes in them fits. Nothing changes. -/
  leaves : ∀ {O S : Type} [DecidableEq O] (W : World O S) n d e x s, Flat W s n x → (∀ k < n, W.reached (d + k) s = false) → ∃ b, Gives (F.given W d (some e) (some x)) s (.ok b, s) ∧ (b = true ↔ ∃ l, Leaf W s x l ∧ Fits W s e l)
  /-- What PyErr_Fetch() takes PyErr_Restore() puts back. -/
  back : ∀ {O S : Type} [DecidableEq O] (W : World O S) e s, s.cur = some e → (∀ b, W.tb e (s.set none) = some b → W.setTb e b (s.set none) = (.ok (), s.set none)) →
    Gives (F.fetch W >>= fun r => F.restore W r.1 r.2.1 r.2.2) s (.ok (), s)
  /-- _PyErr_FormatFromCause() with an exception e that is set: another one is set then, with e as its `__cause__` and its `__context__`. -/
  causes : ∀ {O S : Type} [DecidableEq O] (W : World O S) exc f s e y, s.cur = some e → Gives (F.formatCause W exc f) s y → ∃ s' e2, y = (.ok none, s') ∧ s'.cur = some e2 ∧ s'.cause e2 = some e ∧ s'.ctx e2 = some e ∧ s'.suppress e2 = true

section
variable {O S α β : Type} {W : World O S} {s : St O S}
/-- An exception is set, and the function has come back. -/
def Sets (y : R O S Unit) : Prop := ∃ s' e, y = (.ok (), s') ∧ s'.cur = some e
theorem call_fx {r : Except O α × St O S} {N : St O S → Prop} {K : α → St O S → Prop} {G : Prop} (h : Call r N K) (h1 : ∀ s e, s.cur = some e → N s → G) (h2 : ∀ a s, K a s → G) : G := by
  rcases r with ⟨e | a, s⟩
  · exact h1 _ e rfl h
  · exact h2 a s h
variable {Q : O × Option O → St O S → R O S Unit → Prop}
theorem format_sets (hQ : ∀ a s y, Q a s y → Sets y) {e f y} (h : FormatAt W Q e f s y) : Sets y :=
  call_fx h (fun s e a b => ⟨s, e, b, a⟩) fun _ _ g => hQ _ _ _ g
theorem put_sets {v b} {y : R O S Unit} (h : PutAt W v b s y) : Sets y := by
  cases b with
  | none => exact ⟨_, v, h.1 rfl, rfl⟩
  | some b => exact call_fx (h.2 b rfl) (fun s e a b => ⟨s, e, b, a⟩) fun _ s g => ⟨_, v, g, rfl⟩
theorem create_sets (hQ : ∀ a s y, Q a s y → Sets y) {t v} {y : R O S (Option O)} [DecidableEq O] (h : CreateAt W Q t v s y) : ∃ r s', y = (.ok r, s') ∧ (r = none → ∃ e, s'.cur = some e) := by
  have : ∃ r, Called W t v s r := by
    cases v with
    | none => exact ⟨_, fun _ => rfl, nofun⟩
    | some x =>
      by_cases e : x = W.none
      · exact ⟨W.callNoArgs t s, fun _ => rfl, fun _ a b => by cases a; exact absurd e b⟩
      · have n : ¬(some x = none ∨ some x = some W.none) := by simp [e]
        cases i : W.isTuple x s with
        | true => exact ⟨_, fun a => absurd a n, fun _ a _ => by cases a; exact ⟨fun _ => rfl, fun b => by rw [i] at b; cases b⟩⟩
        | false => exact ⟨_, fun a => absurd a n, fun _ a _ => by cases a; exact ⟨fun b => (by rw [i] at b; cases b), fun _ => rfl⟩⟩
  obtain ⟨r, hr⟩ := this
  refine call_fx (h r hr) (fun s e a b => ⟨none, s, b, fun _ => ⟨e, a⟩⟩) fun e s g => ?_
  cases i : W.isExc e s with
  | true => exact ⟨_, _, g.1 i, nofun⟩
  | false =>
    obtain ⟨r', a, b⟩ := g.2 i
    obtain ⟨s', e', rfl, c⟩ := format_sets hQ a
    exact ⟨none, s', b, fun _ => ⟨e', c⟩⟩
theorem note_ok {exc : O} {val : Option O} {y : R O S (Option O)} (h : NoteAt W exc val s y) : ∃ r s', y = (.ok r, s') := by
  have last {r : Except O O × St O S} (h : Call r (fun s => y = (.ok none, s)) fun n s => y = (.ok (some n), s)) : ∃ r s', y = (.ok r, s') := call_fx h (fun _ _ _ g => ⟨_, _, g⟩) fun _ _ g => ⟨_, _, g⟩
  unfold NoteAt at h; dsimp only at h
  exact call_fx h (fun _ _ _ g => call_fx g (fun _ _ _ g => last g) fun _ _ g => last g) fun _ _ g => last g
variable [DecidableEq O]
theorem finish_sets {v} {y : R O S Unit} (h : FinishAt W v s y) : Sets y := by
  have put {s : St O S} (g : ∀ b, (W.isExc v s = true → b = W.tb v s) → (W.isExc v s = false → b = none) → PutAt W v b s y) : Sets y := put_sets (tb_iff.1 g)
  have h := (tops (W := W)).1 h
  by_cases c : (topmost_ W s).2 = none ∨ (topmost_ W s).2 = some W.none ∨ (topmost_ W s).2 = some v
  · exact put (h.1 c)
  · cases e : (topmost_ W s).2 with
    | none => exact absurd (.inl e) c
    | some x =>
      rw [e] at c h
      obtain ⟨_, _, g⟩ := h.2 x rfl (fun z => c (.inr (.inl (by rw [z])))) (fun z => c (.inr (.inr (by rw [z]))))
      exact put g
theorem setAt_sets (hQ : ∀ a s y, Q a s y → Sets y) {a} {y : R O S Unit} (h : SetAt W Q a s y) : Sets y := by
  have mk {s : St O S} (g : MakeAt W Q a.1 a.2 y s) : Sets y := by
    obtain ⟨r, g1, g2⟩ := g
    obtain ⟨r, s', rfl, c⟩ := create_sets hQ g1
    cases r with
    | some v => exact finish_sets (g2.2 v rfl)
    | none =>
      obtain ⟨e, he⟩ := c rfl
      obtain ⟨n, a1, a2⟩ := g2.1 rfl
      obtain ⟨n, s2, rfl⟩ := note_ok a1
      cases n with
      | none => exact ⟨_, e, a2.1 rfl, he⟩
      | some n => exact call_fx ((a2.2 n rfl).2 e he) (fun s _ _ b => ⟨_, e, b, rfl⟩) fun _ _ b => ⟨_, e, b, rfl⟩
  cases i : W.isExcClass a.1 s with
  | false => exact format_sets hQ (h.1 i)
  | true =>
    have h := h.2 i
    by_cases c : ∃ v, a.2 = some v ∧ W.isExc v s = true
    · obtain ⟨v, c1, c2⟩ := c
      refine call_fx (h.1 v c1 c2) (fun s e a b => ⟨s, e, b, a⟩) fun b s g => ?_
      cases b with
      | true => exact finish_sets (g.1 rfl)
      | false => exact mk (g.2 rfl)
    · exact mk (h.2 fun v hv => by cases q : W.isExc v s with | false => rfl | true => exact absurd ⟨v, hv, q⟩ c)
theorem lv_sets : ∀ n a s y, Lv (SetAt W) n a s y → Sets y
  | 0, _, _, _, h => h.elim
  | n + 1, _, _, _, h => setAt_sets (lv_sets n) h
theorem obj_sets {exc : O} {val : Option O} {y : R O S Unit} (h : SetObj W exc val s y) : Sets y := let ⟨n, h⟩ := h; lv_sets n _ _ _ h
theorem text_sets {exc : O} {r : Except O O × St O S} {y : R O S Unit} (h : TextAt W exc r y) : Sets y := call_fx h (fun s e a b => ⟨s, e, b, a⟩) fun _ _ g => obj_sets g

omit [DecidableEq O] in
theorem up_same {f g : O → Option O} {c : O} : ∀ {n}, (∀ m < n, ∀ a, up f c m = some a → f a = g a) → up f c n = up g c n
  | 0, _ => rfl
  | n + 1, h => by
    have ih : up f c n = up g c n := up_same fun m l => h m (by omega)
    show (up f c n).bind f = (up g c n).bind g
    rw [← ih]
    cases q : up f c n with
    | none => rfl
    | some a => exact h n (by omega) a q
omit [DecidableEq O] in
theorem up_from {f : O → Option O} {v c : O} (h : f v = some c) : ∀ n, up f v (n + 1) = up f c n
  | 0 => h
  | n + 1 => congrArg (·.bind f) (up_from h n)
theorem ends_of {v c : O} {s s' : St O S} (n : c ≠ v) (h : CutTo v c s s') (e : Ends s.ctx c) : Ends (fun a => if a = v then some c else s'.ctx a) v := by
  have start {f : O → Option O} (hf : f v = some c) (g : Ends f c) : Ends f v := let ⟨k, g⟩ := g; ⟨k + 1, by rw [up_from hf]; exact g⟩
  refine start (if_pos rfl) ?_
  rcases h with ⟨k, o, a, b, d, rfl⟩ | ⟨a, _, rfl⟩
  · -- the chain up to o is as it was, and ends there
    have no : ∀ m ≤ k, up s.ctx c m ≠ some v := fun m l => by
      cases m with
      | zero => simpa [up] using n
      | succ m => exact d m (by omega)
    -- o comes once: the first place whose context is v
    have once : ∀ m < k, up s.ctx c m ≠ some o := fun m l q => d m l (by show (up s.ctx c m).bind s.ctx = _; rw [q]; exact b)
    refine ⟨k + 1, ?_⟩
    have same : up s.ctx c k = up (fun x => if x = v then some c else if x = o then none else s.ctx x) c k := up_same fun m l x hx => by
      rw [if_neg (fun z => no m (by omega) (by rw [hx, z])), if_neg (fun z => once m l (by rw [hx, z]))]
    show (up _ c k).bind _ = none
    rw [← same, a]
    show (if o = v then some c else if o = o then none else s.ctx o) = none
    rw [if_neg (fun z => no k (Nat.le_refl _) (by rw [a, z])), if_pos rfl]
  · obtain ⟨k, e⟩ := e
    refine ⟨k, ?_⟩
    rw [← e]; symm
    exact up_same fun m _ x hx => by
      rw [if_neg]; intro z
      cases m with
      | zero => cases hx; exact n z
      | succ m => exact a m (by rw [hx, z])

theorem leaf_of {T : Nat × Option O × Option O → St O S → R O S Bool → Prop} {e : O} {d : Nat} {A : O → Prop} : ∀ {l : List O}, (∀ i ∈ l, ∃ b, T (d, some e, some i) s (.ok b, s) ∧ (b = true ↔ A i)) →
    ∃ b, AnyAt (fun i => T (d, some e, some i)) l s (.ok b, s) ∧ (b = true ↔ ∃ i ∈ l, A i)
  | [], _ => ⟨false, rfl, by simp⟩
  | x :: l, h => by
    obtain ⟨b, h1, h2⟩ := h x (List.mem_cons_self ..)
    cases b with
    | true => exact ⟨true, ⟨_, h1, fun _ => rfl, nofun⟩, fun _ => ⟨x, List.mem_cons_self .., h2.1 rfl⟩, fun _ => rfl⟩
    | false =>
      obtain ⟨b, g1, g2⟩ := leaf_of (T := T) (e := e) (d := d) (A := A) (l := l) fun i hi => h i (List.mem_cons_of_mem _ hi)
      refine ⟨b, ⟨_, h1, nofun, fun _ => g1⟩, g2.trans ⟨fun ⟨i, a, c⟩ => ⟨i, List.mem_cons_of_mem _ a, c⟩, fun ⟨i, a, c⟩ => ?_⟩⟩
      rcases List.mem_cons.1 a with rfl | a
      · exact absurd (h2.2 c) nofun
      · exact ⟨i, a, c⟩
theorem given_one {T : Nat × Option O × Option O → St O S → R O S Bool → Prop} {e x : O} {d : Nat} (h : W.isTuple x s = false) : ∃ b, GivenAt W T (d, some e, some x) s (.ok b, s) ∧ (b = true ↔ ∃ l, Leaf W s x l ∧ Fits W s e l) := by
  have lf : (∃ l, Leaf W s x l ∧ Fits W s e l) ↔ Fits W s e x := ⟨fun ⟨l, a, b⟩ => (match l, a, b with | _, .self _, b => b | _, .item i _ _, _ => absurd (h.symm.trans i) nofun), fun g => ⟨x, .self h, g⟩⟩
  have key (c : O) (h1 : W.isExc e s = true → c = W.typeOf e s) (h2 : W.isExc e s = false → c = e) : ∃ b, GivenAt W T (d, some e, some x) s (.ok b, s) ∧ (b = true ↔ Fits W s e x) := by
    have uniq (c' : O) (g1 : W.isExc e s = true → c' = W.typeOf e s) (g2 : W.isExc e s = false → c' = e) : c' = c := by
      cases q : W.isExc e s with
      | true => rw [g1 q, h1 q]
      | false => rw [g2 q, h2 q]
    by_cases z : W.isExcClass c s = true ∧ W.isExcClass x s = true
    · refine ⟨W.subtype c x s, ⟨by simp, fun _ _ a b => ?_⟩, ⟨fun g c' g1 g2 => ?_, fun g => (g c h1 h2).1 z⟩⟩
      · cases a; cases b
        exact ⟨fun i => (by rw [h] at i; cases i), fun _ c' g1 g2 => by rw [uniq c' g1 g2]; exact ⟨fun _ => rfl, fun n => absurd z n⟩⟩
      · rw [uniq c' g1 g2]; exact ⟨fun _ => g, fun n => absurd z n⟩
    · refine ⟨decide (c = x), ⟨by simp, fun _ _ a b => ?_⟩, ⟨fun g c' g1 g2 => ?_, fun g => decide_eq_true ((g c h1 h2).2 z)⟩⟩
      · cases a; cases b
        exact ⟨fun i => (by rw [h] at i; cases i), fun _ c' g1 g2 => by rw [uniq c' g1 g2]; exact ⟨fun n => absurd n z, fun _ => ⟨_, decide_eq_true_iff, rfl⟩⟩⟩
      · rw [uniq c' g1 g2]; exact ⟨fun n => absurd n z, fun _ => of_decide_eq_true g⟩
  obtain ⟨b, h1, h2⟩ := key (if W.isExc e s = true then W.typeOf e s else e) (fun q => if_pos q) (fun q => if_neg (by rw [q]; decide))
  exact ⟨b, h1, h2.trans lf.symm⟩
theorem given_flat {e : O} : ∀ n d x, Flat W s n x → (∀ k < n, W.reached (d + k) s = false) → ∃ b, Lv (GivenAt W) (n + 1) (d, some e, some x) s (.ok b, s) ∧ (b = true ↔ ∃ l, Leaf W s x l ∧ Fits W s e l)
  | 0, d, x, h, _ => given_one h
  | n + 1, d, x, h, r => by
    cases i : W.isTuple x s with
    | false => exact given_one i
    | true =>
      obtain ⟨b, h1, h2⟩ := leaf_of (T := Lv (GivenAt W) (n + 1)) (e := e) (d := d + 1) (s := s) (A := fun i => ∃ l, Leaf W s i l ∧ Fits W s e l) (l := W.items x s)
        fun j hj => given_flat n (d + 1) j (h i j hj) fun k hk => by rw [show d + 1 + k = d + (k + 1) by omega]; exact r (k + 1) (by omega)
      refine ⟨b, ⟨by simp, fun _ _ a c => ?_⟩, h2.trans ⟨fun ⟨j, a, l, c, f⟩ => ⟨l, .item i a c, f⟩, fun ⟨l, c, f⟩ => ?_⟩⟩
      · cases a; cases c
        exact ⟨fun _ => ⟨fun z => (by have := r 0 (by omega); rw [Nat.add_zero] at this; rw [this] at z; cases z), fun _ => h1⟩, fun z => by rw [i] at z; cases z⟩
      · cases c with
        | self z => rw [i] at z; cases z
        | item _ a c => exact ⟨_, a, l, c, f⟩

theorem deep : Deep fns where
  sets _ _ _ _ _ h := obj_sets (set_law.2 h)
  raises W t e s s1 i h h1 h2 h3 h4 h5 := by
    have mk (y : R _ _ Unit) (f : FinishAt W e s1 y) : Gives (setObject_ W t none) s y := by
      refine set_law.1 ⟨1, fun z => (by rw [h1] at z; cases z), fun _ => ⟨nofun, fun _ => ⟨(.ok (some e), s1), fun r hr => ?_, nofun, fun v hv => ?_⟩⟩⟩
      · rw [hr.1 (.inl rfl), h2]; exact ⟨fun _ => rfl, fun z => by rw [h3] at z; cases z⟩
      · cases hv; exact f
    have put {s : St _ _} (a : W.isExc e s = true) (b : W.tb e s = none) (x : Option _) (g : W.isExc e s = true → x = W.tb e s) (_ : W.isExc e s = false → x = none) : PutAt W e x s (.ok (), s.set (some e)) := by
      rw [g a, b]; exact ⟨fun _ => rfl, nofun⟩
    have top (j : Nat) (x) (g : TopAt s1 j x) : x = h := by
      have a := (top_iff (W := W)).1 g; rw [(top_iff (W := W)).1 h5] at a; cases a; rfl
    refine ⟨fun a => mk _ fun j x g => ?_, fun c a n1 n2 a1 a2 a3 a4 => mk _ fun j x g => ?_⟩
    · rw [top j x g]
      refine ⟨fun _ => put h3 h4, fun c z n1 n2 => ?_⟩
      rcases a with a | a
      · rw [a] at z; cases z
      · rw [a] at z; cases z; exact absurd rfl n1
    · rw [top j x g, a]
      refine ⟨fun z => ?_, fun c' z _ _ => ?_⟩
      · rcases z with z | z | z
        · cases z
        · cases z; exact absurd rfl n1
        · cases z; exact absurd rfl n2
      · cases z
        obtain ⟨n, hn⟩ := a2
        exact ⟨s1, .inr ⟨fun m => a1 (m + 1), ⟨n, n + 1, by omega, .inl (up_none hn (by omega))⟩, rfl⟩, put a4 a3⟩
  chains _ _ _ _ := ends_of
  leaves W n d e x s h r := by
    obtain ⟨b, h1, h2⟩ := given_flat (e := e) n d x h r
    exact ⟨b, given_law.1 ⟨n + 1, h1⟩, h2⟩
  back W e s h h2 := by
    refine (fetch_iff (W := W) (K := fun t v b s' => RestoreAt W (Rec (SetAt W)) t v b s' (.ok (), s)) fun _ _ _ _ => restore_iff so_iff).1 ?_
    unfold FetchAt; rw [h]
    refine ⟨nofun, fun _ a => ?_⟩
    cases a
    refine ⟨nofun, fun _ a => ?_⟩
    cases a
    have k : (s.set none).set (some e) = s := by cases s; cases h; rfl
    refine ⟨fun _ a _ => ?_, fun n => absurd rfl (n e rfl)⟩
    cases a
    cases q : W.tb e (s.set none) with
    | none => exact ⟨fun _ => by rw [k], nofun⟩
    | some b => exact ⟨nofun, fun _ a => by cases a; rw [h2 b q]; show _ = _; rw [k]⟩
  causes W exc f s e y h g := by
    obtain ⟨r, a, b⟩ := (law.formatCause W exc f s y).2 g
    obtain ⟨s', e2, rfl, c⟩ := text_sets a
    exact ⟨_, e2, b.2 e e2 h c, c, by simp, by simp, by simp⟩
end
end PyLean.CoreLibs.Exs
