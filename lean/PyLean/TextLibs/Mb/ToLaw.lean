import PyLean.TextLibs.Mb.ToSpec

/-!
The law of the conversions: a message made from a message of another class says the same about every flag that both formats have.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace PyLean.TextLibs.Mb

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Ta
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B low self_ set_ lift)
open PyLean.TextLibs.Taf (catch_ tries_catch)
open PyLean.TextLibs.Sh (Only Go Ret Err run_iff tries_bind tries_pure tries_raise tries_ite tries_finally)

/-- What a flag can say -/
inductive Flag | seen | old | answered | flagged | deleted | passed deriving DecidableEq
/-- The flags of each format, as the tables of the documentation pair them -/
def Has : Kind → Flag → Bool
  | .plain, _ => false
  | .maildir, _ => true
  | .mbox, f => f ≠ .passed
  | .mh, f => f = .seen || f = .answered || f = .flagged
  | .babyl, f => f = .seen || f = .answered || f = .deleted || f = .passed
/-- What a message says: Maildir by its letters S, R, F, T, P and the directory cur, mbox and MMDF by their letters R, O, A, F, D, MH and Babyl by their sequences and labels, where `unseen` means not seen -/
def Says {U D C R : Type} (W : MsgW U D C R) (m : Msg D R) : Flag → Prop :=
  let mb := fun c => ∃ f, mbFlags W m = .ok f ∧ c ∈ f
  match m.kind with
  | .plain => fun _ => False
  | .maildir => fun | .seen => 83 ∈ mdFlags m | .old => m.subdir = cs "cur" | .answered => 82 ∈ mdFlags m | .flagged => 70 ∈ mdFlags m | .deleted => 84 ∈ mdFlags m | .passed => 80 ∈ mdFlags m
  | .mbox => fun | .seen => mb 82 | .old => mb 79 | .answered => mb 65 | .flagged => mb 70 | .deleted => mb 68 | .passed => False
  | .mh => fun | .seen => item "unseen" ∉ m.seqs | .answered => item "replied" ∈ m.seqs | .flagged => item "flagged" ∈ m.seqs | _ => False
  | .babyl => fun | .seen => item "unseen" ∉ m.labels | .answered => item "answered" ∈ m.labels | .deleted => item "deleted" ∈ m.labels | .passed => item "forwarded" ∈ m.labels ∨ item "resent" ∈ m.labels | _ => False
/-- What is assumed of `str.lower` and `validate_header_name`: the names Status and X-Status stay different, and a refused name is no KeyError. -/
structure Names {U D C R : Type} (W : MsgW U D C R) : Prop where
  ne : W.lower (cs "Status") ≠ W.lower (cs "X-Status")
  valid : ∀ n e, W.valid n = .error e → W.isA "KeyError" e = false
/-- `conv k m` makes a message of the class `k` from `m`. If the new one is an mbox message and the old one is not, the old one has no header Status or X-Status. -/
def ConvLaw (conv : ∀ {U D C R : Type}, MsgW U D C R → Kind → Src D R → M U (Msg D R)) : Prop :=
  ∀ (U D C R : Type) (W : MsgW U D C R), Names W → ∀ (k : Kind) (m m' : Msg D R) (u u' : U), conv W k (.msg m) u = (.ok m', u') →
    (k = .mbox → m.kind ≠ .mbox → hasB W m.base (cs "Status") = false ∧ hasB W m.base (cs "X-Status") = false) →
    ∀ f, Has m.kind f = true → Has k f = true → (Says W m' f ↔ Says W m f)
/-- The same without the condition on the headers -/
def ConvAll (conv : ∀ {U D C R : Type}, MsgW U D C R → Kind → Src D R → M U (Msg D R)) : Prop :=
  ∀ (U D C R : Type) (W : MsgW U D C R), Names W → ∀ (k : Kind) (m m' : Msg D R) (u u' : U), conv W k (.msg m) u = (.ok m', u') →
    ∀ f, Has m.kind f = true → Has k f = true → (Says W m' f ↔ Says W m f)

/-! ### The headers after a change -/

section
variable {U D C R : Type} {W : MsgW U D C R}
def look (W : MsgW U D C R) (l : List (T × HV)) (n : T) : Option (T × HV) := l.find? fun p => W.lower p.1 = W.lower n
theorem replace_ok {n v} : ∀ {l l' : List (T × HV)}, replaceIn W n v l = .ok l' → (∃ p, look W l' n = some (p, v)) ∧ ∀ n', W.lower n' ≠ W.lower n → look W l' n' = look W l n'
  | [], l', h => by simp [replaceIn] at h
  | p :: r, l', h => by
    unfold replaceIn at h; by_cases c : W.lower p.1 = W.lower n
    · rw [ite_eq_left c] at h; cases hv : W.valid p.1 with
      | error e => rw [hv] at h; cases h
      | ok _ =>
        rw [hv] at h; cases h
        exact ⟨⟨p.1, by unfold look; rw [List.find?_cons_of_pos (by simp [c])]⟩, fun n' hn => by unfold look; rw [List.find?_cons_of_neg (by simp [c]; exact fun e => hn e.symm), List.find?_cons_of_neg (by simp [c]; exact fun e => hn e.symm)]⟩
    · rw [ite_eq_right c] at h; cases hr : replaceIn W n v r with
      | error e => rw [hr] at h; cases h
      | ok r' =>
        rw [hr] at h; cases h; obtain ⟨⟨q, h1⟩, h2⟩ := replace_ok hr
        refine ⟨⟨q, by unfold look; rw [List.find?_cons_of_neg (by simp [c])]; exact h1⟩, fun n' hn => ?_⟩
        have := h2 n' hn; unfold look at this ⊢; rw [List.find?_cons, List.find?_cons, this]
theorem replace_none (N : Names W) {n v e} : ∀ {l : List (T × HV)}, replaceIn W n v l = .error e → W.isA "KeyError" e = true → look W l n = none
  | [], _, _ => rfl
  | p :: r, h, k => by
    unfold replaceIn at h; by_cases c : W.lower p.1 = W.lower n
    · rw [ite_eq_left c] at h; cases hv : W.valid p.1 with
      | error e' => rw [hv] at h; cases h; rw [N.valid _ _ hv] at k; cases k
      | ok _ => rw [hv] at h; cases h
    · rw [ite_eq_right c] at h; cases hr : replaceIn W n v r with
      | error e' => rw [hr] at h; cases h; unfold look; rw [List.find?_cons_of_neg (by simp [c])]; exact replace_none N hr k
      | ok r' => rw [hr] at h; cases h
theorem getB_look {b : Base R} {n : T} : getB W b n = (look W b.headers n).map fun p => fetch p.1 p.2 := rfl
/-- The text of a header, '' if there is none -/
def TextIs (W : MsgW U D C R) (b : Base R) (n : T) (t : T) : Prop := (getB W b n).getD (.s []) = .s t
theorem fetch_s {n t : T} (h : surr t = false) : fetch n (.s t) = .s t := by show (if surr t = true then HV.h n t else HV.s t) = _; rw [h]; rfl
theorem fetch_surr {n t : T} {v : HV} (h : fetch n v = .s t) : surr t = false := by
  cases v with
  | h _ _ => cases h
  | s x => change (if surr x = true then HV.h n x else HV.s x) = HV.s t at h; by_cases c : surr x = true
           · rw [ite_eq_left c] at h; cases h
           · rw [ite_eq_right c] at h; cases h; simpa using c
theorem text_surr {b : Base R} {n t : T} (h : TextIs W b n t) : surr t = false := by
  unfold TextIs at h; rw [getB_look] at h; cases c : look W b.headers n with
  | none => rw [c] at h; cases h; rfl
  | some p => rw [c] at h; exact fetch_surr h
/-- After `store` the header has the new text, and the header of another name the old one; nothing else changes. -/
theorem store_after (N : Names W) {n v : T} (hv : surr v = false) {s : Msg D R × U} {k : Unit → Msg D R × U → Prop}
    (H : ∀ b, TextIs W b n v → (∀ n' t, W.lower n' ≠ W.lower n → TextIs W s.1.base n' t → TextIs W b n' t) → k () ({ s.1 with base := b }, s.2)) : StoreIs W n v (fun _ _ => True) s k := by
  unfold StoreIs replaceB; cases hr : replaceIn W n (.s v) s.1.base.headers with
  | ok l =>
    obtain ⟨⟨p, h1⟩, h2⟩ := replace_ok hr
    refine H _ ?_ fun n' t hn ht => ?_
    · unfold TextIs; rw [getB_look]; show ((look W l n).map _).getD _ = _; rw [h1]; exact fetch_s hv
    · unfold TextIs at ht ⊢; rw [getB_look] at ht ⊢; show ((look W l n').map _).getD _ = _; rw [h2 n' hn]; exact ht
  | error e =>
    show if _ then _ else _; split
    · rename_i c; have h0 := replace_none N hr c
      unfold putB; cases W.valid n with
      | error _ => trivial
      | ok _ =>
        refine H _ ?_ fun n' t hn ht => ?_
        · unfold TextIs; rw [getB_look]; unfold look at h0 ⊢; show ((List.find? _ (s.1.base.headers ++ [(n, HV.s v)])).map _).getD _ = _
          rw [List.find?_append, h0]; simp [fetch_s hv]
        · unfold TextIs at ht ⊢; rw [getB_look] at ht ⊢; unfold look at ht ⊢; show ((List.find? _ (s.1.base.headers ++ [(n, HV.s v)])).map _).getD _ = _
          rw [List.find?_append]; have : List.find? (fun p => decide (W.lower p.1 = W.lower n')) [(n, HV.s v)] = none := by simp; exact fun e => hn e.symm
          rw [this, Option.or_none]; exact ht
    · trivial
theorem surr_iff {t : T} : surr t = false ↔ ∀ c ∈ t, ¬(0xD800 ≤ c ∧ c < 0xE000) := by unfold surr; simp [List.any_eq_false]
/-- The flags of an mbox message are a text with these letters. -/
def MbIs (W : MsgW U D C R) (m : Msg D R) (P : Nat → Prop) : Prop := ∃ f, mbFlags W m = .ok f ∧ surr f = false ∧ ∀ c, c ∈ f ↔ P c
theorem mbIs_of {m : Msg D R} {a b : T} (h1 : TextIs W m.base (cs "Status") a) (h2 : TextIs W m.base (cs "X-Status") b) {P : Nat → Prop} (h : ∀ c, c ∈ a ++ b ↔ P c) : MbIs W m P := by
  refine ⟨a ++ b, by unfold mbFlags; rw [h1, h2]; rfl, ?_, h⟩
  have s1 := surr_iff.1 (text_surr h1); have s2 := surr_iff.1 (text_surr h2)
  exact surr_iff.2 fun c hc => (List.mem_append.1 hc).elim (s1 c) (s2 c)
theorem mbSet_after (N : Names W) {f : T} (hf : surr f = false) {s : Msg D R × U} {k : Unit → Msg D R × U → Prop}
    (H : ∀ b, MbIs W { s.1 with base := b } (· ∈ f) → k () ({ s.1 with base := b }, s.2)) : MbSetIs W f (fun _ _ => True) s k := by
  have hs := surr_iff.1 hf
  have h1 : surr (pick (cs "RO") f) = false := surr_iff.2 fun c hc => hs c (by simpa using (List.mem_filter.1 hc).2)
  have mem : ∀ c, c ∈ sortN ((uniq f).filter fun c => c ∉ cs "RODFA") ↔ c ∈ f ∧ c ∉ cs "RODFA" := fun c => by rw [(sortN_sorted _).1.mem_iff, List.mem_filter, uniq_mem]; simp
  have h2 : surr (pick (cs "DFA") f ++ sortN ((uniq f).filter fun c => c ∉ cs "RODFA")) = false := surr_iff.2 fun c hc => hs c (by
    rcases List.mem_append.1 hc with hc | hc
    · simpa using (List.mem_filter.1 hc).2
    · exact ((mem c).1 hc).1)
  unfold MbSetIs; refine store_after N h1 fun b t1 _ => store_after N h2 fun b' t2 o => ?_
  refine H b' (mbIs_of (o _ _ N.ne t1) t2 fun c => ?_)
  rw [List.mem_append, List.mem_append, mem]; unfold pick; rw [List.mem_filter, List.mem_filter]
  have e1 : cs "RO" = [82, 79] := by decide
  have e2 : cs "DFA" = [68, 70, 65] := by decide
  have e3 : cs "RODFA" = [82, 79, 68, 70, 65] := by decide
  rw [e1, e2, e3]; simp only [List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq, not_or]
  constructor
  · rintro (h | h | h); exact h.2; exact h.2; exact h.1
  · intro h; by_cases c1 : c = 82 ∨ c = 79
    · exact .inl ⟨c1, h⟩
    · by_cases c2 : c = 68 ∨ c = 70 ∨ c = 65
      · exact .inr (.inl ⟨c2, h⟩)
      · refine .inr (.inr ⟨h, ?_⟩); omega

theorem tries_imp {α σ : Type} {r : Except PyExc α × σ} {k k' : α → σ → Prop} {h h' : PyExc → σ → Prop} (H : Tries r k h) (f : ∀ a s, k a s → k' a s) (g : ∀ e s, h e s → h' e s) : Tries r k' h' := ⟨fun a s e => f a s (H.1 a s e), fun x s e => g x s (H.2 x s e)⟩
/-! ### What a list of acts does to what the message says -/

/-- What a message says, whatever its class; `mb` only counts for an mbox message. -/
structure View where
  md : Nat → Prop
  sub : T
  mb : Nat → Prop
  sq : Item → Prop
  lb : Item → Prop
def eff (A : View) : Act D C → View
  | .mdSet f => { A with md := (· ∈ f) } | .mdAdd f => { A with md := fun c => A.md c ∨ c ∈ f } | .subdir t => { A with sub := t } | .date _ => A
  | .mbSet f => { A with mb := (· ∈ f) } | .mbAdd f => { A with mb := fun c => A.mb c ∨ c ∈ f } | .from_ _ _ => A
  | .seq x => { A with sq := fun y => A.sq y ∨ y = x } | .label x => { A with lb := fun y => A.lb y ∨ y = x }
def effs (A : View) (l : List (Act D C)) : View := l.foldl eff A
def Fits (W : MsgW U D C R) (kd : Kind) (m : Msg D R) (A : View) : Prop :=
  m.kind = kd ∧ (∀ c, c ∈ mdFlags m ↔ A.md c) ∧ m.subdir = A.sub ∧ (kd = .mbox → MbIs W m A.mb) ∧ (∀ x, x ∈ m.seqs ↔ A.sq x) ∧ ∀ x, x ∈ m.labels ↔ A.lb x
def Act.fine : Act D C → Prop | .mbSet f => surr f = false | .mbAdd f => surr f = false | _ => True
/-- Only an mbox message is told mbox flags. -/
def Act.for_ (kd : Kind) : Act D C → Prop | .mbSet _ => kd = .mbox | .mbAdd _ => kd = .mbox | _ => True
theorem mdFlags_two {m : Msg D R} {f : T} : mdFlags { m with info := cs "2," ++ f } = f := rfl
theorem act_after (N : Names W) {kd : Kind} {a : Act D C} (ha : a.fine) (hk : a.for_ kd) {s : Msg D R × U} {A : View} (F : Fits W kd s.1 A) :
    Tries (a.run W s) (fun _ s' => Fits W kd s'.1 (eff A a)) fun _ _ => True := by
  obtain ⟨F1, F2, F3, F4, F5, F6⟩ := F
  cases a with
  | mdSet f => exact (tries_set (f := fun x : Msg D R => { x with info := cs "2," ++ sortN f })).2 (show Fits W kd _ _ from ⟨F1, fun c => by show c ∈ sortN f ↔ _; exact (sortN_sorted f).1.mem_iff, F3, F4, F5, F6⟩)
  | mdAdd f =>
    show Tries ((self_ >>= fun s => mdSet (uniq (mdFlags s ++ f))) s) _ _; rw [tries_bind, tries_self]
    exact (tries_set (f := fun x : Msg D R => { x with info := cs "2," ++ sortN (uniq (mdFlags s.1 ++ f)) })).2 (show Fits W kd _ _ from ⟨F1, fun c => by show c ∈ sortN (uniq (mdFlags s.1 ++ f)) ↔ _; rw [(sortN_sorted _).1.mem_iff, uniq_mem, List.mem_append, F2]; exact Iff.rfl, F3, F4, F5, F6⟩)
  | subdir t =>
    show Tries (setSubdir t s) _ _; unfold setSubdir; rw [tries_ite]; split
    · exact (tries_set (f := fun x : Msg D R => { x with subdir := t })).2 (show Fits W kd _ _ from ⟨F1, F2, rfl, F4, F5, F6⟩)
    · exact tries_raise.2 trivial
  | date d => refine date_iff.2 (tries_congr (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) |>.2 ⟨fun x u _ => ⟨F1, F2, F3, F4, F5, F6⟩, fun _ _ _ => trivial⟩)
  | mbSet f => exact mbSet_iff.2 (mbSet_after N ha fun b hb => ⟨F1, F2, F3, fun _ => hb, F5, F6⟩)
  | mbAdd f =>
    refine mbAdd_iff.2 ?_; obtain ⟨g, h1, h2, h3⟩ := F4 hk; unfold MbAddIs; rw [h1]
    have hu : surr (uniq (g ++ f)) = false := surr_iff.2 fun c hc => (List.mem_append.1 (uniq_mem.1 hc)).elim (surr_iff.1 h2 c) (surr_iff.1 ha c)
    refine mbSet_after N hu fun b hb => ⟨F1, F2, F3, fun _ => ?_, F5, F6⟩
    obtain ⟨r, r1, r2, r3⟩ := hb; exact ⟨r, r1, r2, fun c => by rw [r3]; show c ∈ uniq (g ++ f) ↔ _; rw [uniq_mem, List.mem_append, h3]; exact Iff.rfl⟩
  | from_ f t =>
    refine from_iff.2 ?_; unfold FromIs; cases t with
    | none_ => exact ⟨F1, F2, F3, F4, F5, F6⟩
    | now => exact ⟨fun c u _ => ⟨fun a u _ => ⟨F1, F2, F3, F4, F5, F6⟩, fun _ _ _ => trivial⟩, fun _ _ _ => trivial⟩
    | at_ c => exact ⟨fun a u _ => ⟨F1, F2, F3, F4, F5, F6⟩, fun _ _ _ => trivial⟩
  | seq x =>
    cases x with
    | o ty n => exact tries_raise.2 trivial
    | s t =>
      refine (tries_set (f := fun x : Msg D R => { x with seqs := if Item.s t ∈ x.seqs then x.seqs else x.seqs ++ [Item.s t] })).2 (show Fits W kd _ _ from ⟨F1, F2, F3, F4, fun y => ?_, F6⟩)
      show y ∈ (if Item.s t ∈ s.1.seqs then s.1.seqs else s.1.seqs ++ [Item.s t]) ↔ A.sq y ∨ y = .s t
      rw [← F5]; split
      · rename_i c; exact ⟨.inl, fun h => h.elim id fun e => e ▸ c⟩
      · simp
  | label x =>
    cases x with
    | o ty n => exact tries_raise.2 trivial
    | s t =>
      refine (tries_set (f := fun x : Msg D R => { x with labels := if Item.s t ∈ x.labels then x.labels else x.labels ++ [Item.s t] })).2 (show Fits W kd _ _ from ⟨F1, F2, F3, F4, F5, fun y => ?_⟩)
      show y ∈ (if Item.s t ∈ s.1.labels then s.1.labels else s.1.labels ++ [Item.s t]) ↔ A.lb y ∨ y = .s t
      rw [← F6]; split
      · rename_i c; exact ⟨.inl, fun h => h.elim id fun e => e ▸ c⟩
      · simp
theorem acts_after (N : Names W) {kd : Kind} : ∀ {l : List (Act D C)}, (∀ a ∈ l, a.fine ∧ a.for_ kd) → ∀ {s : Msg D R × U} {A : View}, Fits W kd s.1 A → Tries (acts W l s) (fun _ s' => Fits W kd s'.1 (effs A l)) fun _ _ => True
  | [], _, s, A, F => tries_pure.2 F
  | a :: l, H, s, A, F => by
    show Tries ((a.run W >>= fun _ => acts W l) s) _ _; rw [tries_bind]
    exact tries_imp (act_after N (H a (.head _)).1 (H a (.head _)).2 F) (fun _ _ F' => acts_after N (fun a h => H a (.tail _ h)) F') fun _ _ h => h

theorem effs_append {A : View} {l r : List (Act D C)} : effs A (l ++ r) = effs (effs A l) r := List.foldl_append
theorem effs_on {A : View} {c : Prop} [Decidable c] {a : Act D C} : effs A (on c a) = if c then eff A a else A := by unfold on; split <;> rfl
theorem effs_one {A : View} {a : Act D C} : effs A [a] = eff A a := rfl
section
variable {A : View} {c : Prop} [Decidable c] {f t : T} {x y : Item} {n : Nat}
theorem md_on : (effs A (on c (.mdAdd f : Act D C))).md n ↔ A.md n ∨ (c ∧ n ∈ f) := by rw [effs_on]; split <;> simp_all [eff]
theorem mb_on : (effs A (on c (.mbAdd f : Act D C))).mb n ↔ A.mb n ∨ (c ∧ n ∈ f) := by rw [effs_on]; split <;> simp_all [eff]
theorem sq_on : (effs A (on c (.seq x : Act D C))).sq y ↔ A.sq y ∨ (c ∧ y = x) := by rw [effs_on]; split <;> simp_all [eff]
theorem lb_on : (effs A (on c (.label x : Act D C))).lb y ↔ A.lb y ∨ (c ∧ y = x) := by rw [effs_on]; split <;> simp_all [eff]
theorem sub_md : (effs A (on c (.mdAdd f : Act D C))).sub = A.sub := by rw [effs_on]; split <;> rfl
theorem md_sub : (effs A (on c (.subdir t : Act D C))).md = A.md := by rw [effs_on]; split <;> rfl
theorem sub_on : (effs A (on c (.subdir t : Act D C))).sub = if c then t else A.sub := by rw [effs_on]; split <;> rfl
end
theorem sq_map {A : View} {x : Item} : ∀ {l : List Item}, (effs A (l.map (.seq : Item → Act D C))).sq x ↔ A.sq x ∨ x ∈ l := by
  intro l; induction l generalizing A with
  | nil => show A.sq x ↔ _; simp
  | cons y l ih => show (effs (eff A (.seq y)) (l.map _)).sq x ↔ _; rw [ih]; simp [eff, or_assoc]
theorem lb_map {A : View} {x : Item} : ∀ {l : List Item}, (effs A (l.map (.label : Item → Act D C))).lb x ↔ A.lb x ∨ x ∈ l := by
  intro l; induction l generalizing A with
  | nil => show A.lb x ↔ _; simp
  | cons y l ih => show (effs (eff A (.label y)) (l.map _)).lb x ↔ _; rw [ih]; simp [eff, or_assoc]
theorem all_on {P : Act D C → Prop} {c : Prop} [Decidable c] {a : Act D C} (h : P a) : ∀ x ∈ on c a, P x := by
  unfold on; split
  · intro x hx; rw [List.mem_singleton.1 hx]; exact h
  · intro x hx; cases hx
theorem all_app {P : Act D C → Prop} {l r : List (Act D C)} (h : ∀ x ∈ l, P x) (h' : ∀ x ∈ r, P x) : ∀ x ∈ l ++ r, P x := fun x hx => (List.mem_append.1 hx).elim (h x) (h' x)
theorem all_one {P : Act D C → Prop} {a : Act D C} (h : P a) : ∀ x ∈ [a], P x := fun x hx => by rw [List.mem_singleton.1 hx]; exact h
theorem all_map {P : Act D C → Prop} {g : Item → Act D C} {l : List Item} (h : ∀ x, P (g x)) : ∀ x ∈ l.map g, P x := fun x hx => by obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx; exact h y

/-- What a view says as a message of a class -/
def SaysV (A : View) : Kind → Flag → Prop
  | .plain => fun _ => False
  | .maildir => fun | .seen => A.md 83 | .old => A.sub = cs "cur" | .answered => A.md 82 | .flagged => A.md 70 | .deleted => A.md 84 | .passed => A.md 80
  | .mbox => fun | .seen => A.mb 82 | .old => A.mb 79 | .answered => A.mb 65 | .flagged => A.mb 70 | .deleted => A.mb 68 | .passed => False
  | .mh => fun | .seen => ¬A.sq (item "unseen") | .answered => A.sq (item "replied") | .flagged => A.sq (item "flagged") | _ => False
  | .babyl => fun | .seen => ¬A.lb (item "unseen") | .answered => A.lb (item "answered") | .deleted => A.lb (item "deleted") | .passed => A.lb (item "forwarded") ∨ A.lb (item "resent") | _ => False
theorem mb_says {m : Msg D R} {P : Nat → Prop} (h : MbIs W m P) (c : Nat) : (∃ f, mbFlags W m = .ok f ∧ c ∈ f) ↔ P c := by
  obtain ⟨f, h1, _, h3⟩ := h; rw [← h3]; exact ⟨fun ⟨g, g1, g2⟩ => by rw [h1] at g1; cases g1; exact g2, fun hc => ⟨f, h1, hc⟩⟩
theorem says_fits {kd : Kind} {m : Msg D R} {A : View} (F : Fits W kd m A) (f : Flag) : Says W m f ↔ SaysV A kd f := by
  obtain ⟨F1, F2, F3, F4, F5, F6⟩ := F
  unfold Says; rw [F1]; cases kd <;> cases f <;> dsimp only [SaysV]
  all_goals first | exact Iff.rfl | exact F2 _ | rw [F3] | exact mb_says (F4 rfl) _ | exact F5 _ | exact F6 _ | exact not_congr (F5 _) | exact not_congr (F6 _) | exact or_congr (F6 _) (F6 _)
/-- The state in which a message of the class `kd` is told -/
def Ready (kd : Kind) (m : Msg D R) (s : Msg D R × U) : Prop := s.1.kind = kd ∧ s.1.base = m.base ∧ s.1.subdir = cs "new" ∧ s.1.info = [] ∧ s.1.seqs = [] ∧ s.1.labels = []
theorem make_after {kd : Kind} {m : Msg D R} {u : U} {K : Msg D R → Prop} (H : ∀ s : Msg D R × U, Ready kd m s → ExplainIs W m none (fun _ _ => True) s fun _ s => K s.1) :
    MakeIs W kd (.msg m) (fun _ _ => True) u fun _ s => K s.1 := by
  unfold MakeIs FillIs; cases kd with
  | plain => exact H _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | mh => exact H _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | babyl => exact H _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | maildir => exact ⟨fun d u _ => H _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ _ _ => trivial⟩
  | mbox =>
    refine ⟨fun c u _ => ⟨fun a u _ => ?_, fun _ _ _ => trivial⟩, fun _ _ _ => trivial⟩
    dsimp only; cases unixOf (.msg m : Src D R) with
    | none => exact H _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    | some t => dsimp only; split <;> exact H _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
def start (P : Nat → Prop) : View := ⟨fun _ => False, cs "new", P, fun _ => False, fun _ => False⟩
theorem ready_fits {kd : Kind} {m : Msg D R} {s : Msg D R × U} (h : Ready kd m s) {P : Nat → Prop} (hm : kd = .mbox → MbIs W m P) : Fits W kd s.1 (start P) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h1, fun c => ?_, h3, fun k => ?_, fun x => ?_, fun x => ?_⟩
  · unfold mdFlags; rw [h4]; exact ⟨fun h => (by cases h), fun h => False.elim h⟩
  · obtain ⟨f, f1, f2, f3⟩ := hm k; exact ⟨f, by rw [← f1]; unfold mbFlags; rw [h2], f2, f3⟩
  · rw [h5]; exact ⟨fun h => (by cases h), fun h => False.elim h⟩
  · rw [h6]; exact ⟨fun h => (by cases h), fun h => False.elim h⟩
theorem has_none {b : Base R} {n : T} (h : hasB W b n = false) : TextIs W b n [] := by
  unfold TextIs getB; have : (b.headers.find? fun p => decide (W.lower p.1 = W.lower n)) = none := by
    rw [List.find?_eq_none]; intro p hp; unfold hasB at h; rw [List.any_eq_false] at h; exact h p hp
  rw [this]; rfl
theorem flags_surr {m : Msg D R} {f : T} (h : mbFlags W m = .ok f) : surr f = false := by
  unfold mbFlags at h
  cases h1 : (getB W m.base (cs "Status")).getD (.s []) with
  | h _ _ => rw [h1] at h; cases h2 : (getB W m.base (cs "X-Status")).getD (.s []) <;> rw [h2] at h <;> cases h
  | s a =>
    rw [h1] at h; cases h2 : (getB W m.base (cs "X-Status")).getD (.s []) with
    | h _ _ => rw [h2] at h; cases h
    | s b =>
      rw [h2] at h; cases h; have s1 := surr_iff.1 (text_surr h1); have s2 := surr_iff.1 (text_surr h2)
      exact surr_iff.2 fun c hc => (List.mem_append.1 hc).elim (s1 c) (s2 c)
theorem letters : cs "R" = [82] ∧ cs "O" = [79] ∧ cs "D" = [68] ∧ cs "F" = [70] ∧ cs "A" = [65] ∧ cs "S" = [83] ∧ cs "T" = [84] ∧ cs "P" = [80] ∧ cs "RO" = [82, 79] := by decide
theorem names_ne : item "unseen" ≠ item "replied" ∧ item "unseen" ≠ item "flagged" ∧ item "unseen" ≠ item "answered" ∧ item "unseen" ≠ item "deleted" ∧ item "unseen" ≠ item "forwarded" ∧ item "unseen" ≠ item "resent" ∧
    item "replied" ≠ item "flagged" ∧ item "answered" ≠ item "deleted" ∧ item "answered" ≠ item "forwarded" ∧ item "deleted" ≠ item "forwarded" ∧ item "resent" ≠ item "answered" ∧ item "resent" ≠ item "deleted" ∧ item "resent" ≠ item "forwarded" := by decide
theorem new_cur : cs "new" ≠ cs "cur" := by decide
end

macro "says" : tactic => `(tactic| (
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9⟩ := letters
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13⟩ := names_ne
  have nc := new_cur
  simp only [effs_append, md_on, mb_on, sq_on, lb_on, sub_md, md_sub, sub_on, effs_one, eff, sq_map, lb_map, SaysV, start, l1, l2, l3, l4, l5, l6, l7, l8, l9]
  simp [n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n1.symm, n2.symm, n3.symm, n4.symm, n5.symm, n6.symm, n7.symm, n8.symm, n9.symm, n10.symm, n11.symm, n12.symm, n13.symm, nc]
  done))
macro "fineAll" : tactic => `(tactic| repeat' first | exact ⟨trivial, trivial⟩ | exact ⟨by show surr _ = false; decide, rfl⟩ | exact ⟨by show surr _ = false; split <;> decide, rfl⟩ | apply all_app | apply all_on | apply all_one | (apply all_map; intro _))

section
variable {U D C R : Type} {W : MsgW U D C R}
/-- From a list of acts to what the new message says -/
theorem conv_acts (N : Names W) {kd : Kind} {m : Msg D R} {s : Msg D R × U} {P : Nat → Prop} (F : Fits W kd s.1 (start P)) {l : List (Act D C)} (hl : ∀ a ∈ l, a.fine ∧ a.for_ kd) {K : Msg D R × U → Prop}
    (H : ∀ s', Fits W kd s'.1 (effs (start P) l) → K s') : Tries (acts W l s) (fun _ s' => K s') fun _ _ => True := tries_imp (acts_after N hl F) (fun _ s' h => H s' h) fun _ _ h => h
theorem fits_bare {kd : Kind} (h : kd ≠ .mbox) {m : Msg D R} {A : View} (F : Fits W kd m A) : Fits W kd (bare W m) A := ⟨F.1, F.2.1, F.2.2.1, fun e => absurd e h, F.2.2.2.2.1, F.2.2.2.2.2⟩
theorem dateOf_after {m : Msg D R} {s : Msg D R × U} {K : Msg D R → Prop} (H : ∀ d, K { s.1 with date := d }) : DateOf W m (fun _ _ => True) s fun _ s => K s.1 := by
  have H0 : K s.1 := H s.1.date
  have E : ∀ (e : PyExc) (t : Msg D R × U), t.1 = s.1 → (if (W.isA "ValueError" e || W.isA "OverflowError" e) = true then K t.1 else True) := fun e t ht => by split; rw [ht]; exact H0; trivial
  unfold DateOf; exact ⟨fun c u _ => ⟨fun d u _ => ⟨fun x u _ => H _, fun e u _ => E _ (s.1, u) rfl⟩, fun e u _ => E _ (s.1, u) rfl⟩, fun e u _ => E _ (s.1, u) rfl⟩
theorem conv_law : ConvLaw make := by
  intro U D C R W N k m m' u u' hrun hb
  have G : Tries (make W k (.msg m) u) (fun m' _ => ∀ f, Has m.kind f = true → Has k f = true → (Says W m' f ↔ Says W m f)) fun _ _ => True := by
    refine make_tries.2 (make_after (K := fun m' => ∀ f, Has m.kind f = true → Has k f = true → (Says W m' f ↔ Says W m f)) fun s r => ?_)
    have hk := r.1
    -- the flags of the told message before it is told anything
    have F0 : m.kind ≠ .mbox → Fits W k s.1 (start fun _ => False) := fun hm => ready_fits r fun e => by
      obtain ⟨b1, b2⟩ := hb e hm; exact mbIs_of (has_none b1) (has_none b2) fun c => by simp
    unfold ExplainIs; dsimp only
    rcases hq : m.kind with _ | _ | _ | _ | _ <;> dsimp only
    · intro f h; cases h
    · cases m.date with
      | none => trivial
      | some d =>
        dsimp only; rw [hk]; have F := F0 (by rw [hq]; decide)
        have M : ∀ f, Says W m f ↔ _ := fun f => by unfold Says; rw [hq]
        cases k with
        | plain => exact tries_pure.2 fun f _ h => by cases h
        | maildir =>
          refine conv_acts (m := m) N F (by unfold maildirActs; intro a ha; simp at ha; rcases ha with rfl | rfl | rfl <;> exact ⟨trivial, trivial⟩) fun s' F' => ?_
          intro f _ _; rw [says_fits F', M]; cases f <;> exact Iff.rfl
        | mbox =>
          refine conv_acts (m := m) N F (by unfold maildirActs; fineAll) fun s' F' => ?_
          refine ⟨fun c u _ => ⟨fun a u _ => ?_, fun _ _ _ => trivial⟩, fun _ _ _ => trivial⟩
          intro f _ h; have F'' : Fits W .mbox { s'.1 with from_ := cs "MAILER-DAEMON" ++ 32 :: a } _ := F'
          rw [says_fits F'', M]; unfold maildirActs; cases f <;> first | (cases h; done) | says
        | mh =>
          refine conv_acts (m := m) N F (by unfold maildirActs; fineAll) fun s' F' => ?_
          intro f _ h; rw [says_fits F', M]; unfold maildirActs; cases f <;> first | (cases h; done) | says
        | babyl =>
          refine conv_acts (m := m) N F (by unfold maildirActs; fineAll) fun s' F' => ?_
          intro f _ h; rw [says_fits F', M]; unfold maildirActs; cases f <;> first | (cases h; done) | says
    · rw [hk]; split
      · rename_i e; subst e; intro f _ h; cases h
      · cases hf : mbFlags W m with
        | error e => trivial
        | ok g =>
          have F : Fits W k s.1 (start (· ∈ g)) := ready_fits r fun _ => ⟨g, hf, flags_surr hf, fun _ => Iff.rfl⟩
          have M : ∀ c, (∃ f, mbFlags W m = .ok f ∧ c ∈ f) ↔ c ∈ g := fun c => mb_says ⟨g, hf, flags_surr hf, fun _ => Iff.rfl⟩ c
          have M' : ∀ f, Says W m f ↔ _ := fun f => by unfold Says; rw [hq]
          show Tries _ _ _
          rw [hk]
          cases k with
          | plain => contradiction
          | maildir =>
            refine conv_acts (m := m) N F (by unfold mboxActs; fineAll) fun s' F' => ?_
            refine dateOf_after (K := fun m' => ∀ f, Has .mbox f = true → Has .maildir f = true → (Says W m' f ↔ Says W m f)) fun d => ?_
            intro f h _; have F'' : Fits W .maildir { bare W s'.1 with date := d } _ := fits_bare (by decide) F'
            rw [says_fits F'', M']; unfold mboxActs; cases f <;> first | (cases h; done) | (dsimp only; rw [M]; says)
          | mbox =>
            refine conv_acts (m := m) N F (by unfold mboxActs; intro a ha; simp at ha; rcases ha with rfl | rfl; exact ⟨flags_surr hf, rfl⟩; exact ⟨trivial, trivial⟩) fun s' F' => ?_
            intro f h _; rw [says_fits F', M']; cases f <;> first | (cases h; done) | (dsimp only; rw [M]; exact Iff.rfl)
          | mh =>
            refine conv_acts (m := m) N F (by unfold mboxActs; fineAll) fun s' F' => ?_
            intro f h' h; rw [says_fits (fits_bare (by decide) F'), M']; unfold mboxActs; cases f <;> first | (cases h; done) | exact absurd h' (by decide) | (dsimp only; rw [M]; says)
          | babyl =>
            refine conv_acts (m := m) N F (by unfold mboxActs; fineAll) fun s' F' => ?_
            intro f h' h; rw [says_fits (fits_bare (by decide) F'), M']; unfold mboxActs; cases f <;> first | (cases h; done) | exact absurd h' (by decide) | (dsimp only; rw [M]; says)
    · rw [hk]; have F := F0 (by rw [hq]; decide)
      have M : ∀ f, Says W m f ↔ _ := fun f => by unfold Says; rw [hq]
      refine conv_acts (m := m) N F (by cases k <;> unfold mhActs <;> first | (intro a ha; cases ha; done) | (dsimp only; fineAll; done)) fun s' F' => ?_
      intro f h h'; rw [says_fits F', M]; unfold mhActs
      cases k <;> cases f <;> first | (cases h; done) | (cases h'; done) | says | (by_cases c : item "unseen" ∈ m.seqs <;> simp only [c, not_true, not_false_iff, ite_true, ite_false] <;> says)
    · rw [hk]
      have F : Fits W k (if k = .babyl then ({ s.1 with kind := k, visible := m.visible }, s.2) else s).1 (start fun _ => False) := by split; exact ⟨rfl, (F0 (by rw [hq]; decide)).2⟩; exact F0 (by rw [hq]; decide)
      have M : ∀ f, Says W m f ↔ _ := fun f => by unfold Says; rw [hq]
      refine conv_acts (m := m) N F (by cases k <;> unfold babylActs <;> first | (intro a ha; cases ha; done) | (dsimp only; fineAll; done)) fun s' F' => ?_
      intro f h h'; rw [says_fits F', M]; unfold babylActs
      cases k <;> cases f <;> first | (cases h; done) | (cases h'; done) | says | (by_cases c : item "unseen" ∈ m.labels <;> simp only [c, not_true, not_false_iff, ite_true, ite_false] <;> says)
  exact G.1 m' u' hrun
end
end PyLean.TextLibs.Mb
