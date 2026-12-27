import PyLean.TextLibs.Op.Cmd

/-! `parseT` gives exactly what the grammar gives. -/

namespace PyLean.TextLibs.Op

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (cs)

section
variable {S : Type} {E : Env S}

theorem halves_none {x : T} : halves x = none ↔ 61 ∉ x := by
  induction x with
  | nil => simp [halves]
  | cons c r ih => unfold halves; by_cases h : c = 61
                   · simp [h]
                   · simp [h, ih, Ne.symm h]
theorem halves_some {x a b : T} : halves x = some (a, b) ↔ x = a ++ 61 :: b ∧ 61 ∉ a := by
  induction x generalizing a with
  | nil => simp [halves]
  | cons c r ih =>
    unfold halves; by_cases h : c = 61
    · subst h; rw [if_pos rfl]; constructor
      · intro e; cases e; simp
      · rintro ⟨e, n⟩; cases a with
        | nil => simp at e; rw [e]
        | cons d a => simp at e; exact absurd (by rw [← e.1]; exact List.mem_cons_self) n
    · rw [if_neg h]; constructor
      · intro e; cases k : halves r with
        | none => rw [k] at e; cases e
        | some p => rw [k] at e; obtain ⟨p, q⟩ := p; cases e; obtain ⟨e1, e2⟩ := ih.1 k; exact ⟨by rw [e1]; rfl, by simp [Ne.symm h, e2]⟩
      · rintro ⟨e, n⟩; cases a with
        | nil => simp at e; exact absurd e.1 h
        | cons d a => simp at e n; rw [(ih (a := a)).2 ⟨e.2, n.2⟩, e.1]; rfl
theorem takeT_ok {o : T} {n : Nat} {r r' : List T} {v : Val} : takeT o n r = .ok (v, r') ↔ Takes n r v r' := by
  unfold takeT quit; constructor
  · intro h; split at h
    · cases h
    · rename_i hl; split at h
      · rename_i h1; subst h1; cases r with
        | nil => simp at hl
        | cons t r => cases h; exact .one t r
      · rename_i h1; cases h
        have := Takes.many n (r.take n) (r.drop n) h1 (by rw [List.length_take]; omega)
        rwa [List.take_append_drop] at this
  · intro h; cases h with
    | one t r => simp
    | many n l r h1 h2 => subst h2; simp [h1]
theorem names_iff (hE : E.keys.Nodup) {t w : T} : matchT E t = .ok w ↔ Names E t w := by
  unfold matchT Names
  by_cases h : t ∈ E.keys
  · rw [if_pos h]; constructor
    · intro e; cases e; exact ⟨h, .inl rfl⟩
    · rintro ⟨_, e | e⟩
      · rw [e]
      · exact absurd h e.1
  · rw [if_neg h]
    have hm : ∀ x, x ∈ E.keys.filter (t.isPrefixOf ·) ↔ x ∈ E.keys ∧ t <+: x := by intro x; rw [List.mem_filter, List.isPrefixOf_iff_prefix]
    constructor
    · intro e; split at e
      · rename_i v hf; cases e; have k := hm w; rw [hf] at k; have k := k.1 List.mem_cons_self
        refine ⟨k.1, .inr ⟨h, k.2, fun w' h1 h2 => ?_⟩⟩
        have := (hm w').2 ⟨h1, h2⟩; rw [hf] at this; exact List.mem_singleton.1 this
      · cases e
      · cases e
    · rintro ⟨hw, e | ⟨_, hp, hu⟩⟩
      · exact absurd (e ▸ hw) h
      · have hd : (E.keys.filter (t.isPrefixOf ·)).Nodup := hE.filter _
        have h1 := (hm w).2 ⟨hw, hp⟩
        have h2 : ∀ x ∈ E.keys.filter (t.isPrefixOf ·), x = w := fun x hx => hu x ((hm x).1 hx).1 ((hm x).1 hx).2
        match hf : E.keys.filter (t.isPrefixOf ·) with
        | [] => rw [hf] at h1; cases h1
        | [v] => rw [hf] at h2; rw [h2 v List.mem_cons_self]
        | a :: b :: r => rw [hf] at h2 hd; exact absurd ((h2 a (by simp)).trans (h2 b (by simp)).symm) (by simp at hd; exact hd.1.1)
theorem play_app (a b : List Ev) (s : S) : play E (a ++ b) s = match play E a s with | .ok s => play E b s | .error e => .error e := by
  induction a generalizing s with
  | nil => rfl
  | cons x a ih => obtain ⟨i, w, v⟩ := x; simp only [List.cons_append, play]; cases E.act i w v s with | ok s => exact ih s | error e => rfl
theorem map_ok {α β ε : Type} {x : Except ε α} {f : α → β} {b : β} : x.map f = .ok b ↔ ∃ a, x = .ok a ∧ f a = b := by
  cases x <;> simp [Except.map]
theorem shortT_iff {y : T} {r r' : List T} {s s' : S} : shortT E y r s = .ok (r', s') ↔ ∃ ev, Short E y r ev r' ∧ play E ev s = .ok s' := by
  induction y generalizing r s with
  | nil => unfold shortT; constructor
           · intro h; cases h; exact ⟨[], .nil _, rfl⟩
           · rintro ⟨ev, h, p⟩; cases h; cases p; rfl
  | cons c l ih =>
    unfold shortT; constructor
    · intro h; split at h
      · cases h
      · rename_i i hi; split at h
        · rename_i hn; split at h
          · rename_i s1 ha; obtain ⟨ev, k, p⟩ := ih.1 h; exact ⟨_, .flag c l r r' ev i hi hn k, by simp only [play, ha]; exact p⟩
          · cases h
        · rename_i n hn; split at h
          · cases h
          · rename_i v r1 ht; obtain ⟨s1, ha, e⟩ := map_ok.1 h; cases e; rw [takeT_ok] at ht
            by_cases hl : l = []
            · subst hl; exact ⟨_, .last c r _ i n v hi hn ht, by simp only [play, ha]⟩
            · rw [if_neg hl] at ht; exact ⟨_, .joined c l r _ i n v hl hi hn ht, by simp only [play, ha]⟩
    · rintro ⟨ev, h, p⟩; cases h with
      | flag _ _ _ _ ev i hi hn k =>
        simp only [play] at p; rw [hi]; dsimp only; rw [hn]; dsimp only; split at p
        · rename_i s1 ha; exact ih.2 ⟨ev, k, p⟩
        · cases p
      | last _ _ _ i n v hi hn ht =>
        simp only [play] at p; rw [hi]; dsimp only; rw [hn]; dsimp only; rw [if_pos rfl, takeT_ok.2 ht]; dsimp only; split at p
        · rename_i s1 ha; rw [ha]; cases p; rfl
        · cases p
      | joined _ _ _ _ i n v hl hi hn ht =>
        simp only [play] at p; rw [hi]; dsimp only; rw [hn]; dsimp only; rw [if_neg hl, takeT_ok.2 ht]; dsimp only; split at p
        · rename_i s1 ha; rw [ha]; cases p; rfl
        · cases p
theorem names_look {t w : T} (h : Names E t w) : ∃ i, look E.long w = some i := by
  have := h.1; unfold Env.keys at this; obtain ⟨x, hx, e⟩ := List.mem_map.1 this
  unfold look; cases k : E.long.find? fun x => x.1 == w with
  | some y => exact ⟨y.2, rfl⟩
  | none => exact absurd (List.find?_eq_none.1 k x hx) (by simp [e])

/-- One argument that begins with `--` and is not `--` -/
inductive Long (E : Env S) (x : T) (r : List T) : Ev → List T → Prop where
  | flag (w : T) (i : Nat) : 61 ∉ x → Names E x w → look E.long w = some i → E.nargs i = none → Long E x r (i, w, .none) r
  | apart (w : T) (i n : Nat) (v : Val) (r' : List T) : 61 ∉ x → Names E x w → look E.long w = some i → E.nargs i = some n → Takes n r v r' → Long E x r (i, w, v) r'
  | joined (y t w : T) (i n : Nat) (v : Val) (r' : List T) : x = y ++ 61 :: t → 61 ∉ y → Names E y w → look E.long w = some i → E.nargs i = some n → Takes n (t :: r) v r' → Long E x r (i, w, v) r'
theorem longT_iff (hE : E.keys.Nodup) {x : T} {r r' : List T} {s s' : S} : longT E x r s = .ok (r', s') ↔ ∃ i w v, Long E x r (i, w, v) r' ∧ E.act i w v s = .ok s' := by
  unfold longT quit; cases hh : halves x with
  | none =>
    dsimp only; have hx := halves_none.1 hh; constructor
    · intro h; split at h
      · cases h
      · rename_i w hw; rw [names_iff hE] at hw; split at h
        · cases h
        · rename_i i hi; split at h
          · rename_i n hn; split at h
            · cases h
            · rename_i v r1 ht; obtain ⟨s1, ha, e⟩ := map_ok.1 h; cases e; exact ⟨i, w, v, .apart w i n v _ hx hw hi hn (takeT_ok.1 ht), ha⟩
          · rename_i hn; simp only [Bool.false_eq_true, ite_false] at h; obtain ⟨s1, ha, e⟩ := map_ok.1 h; cases e; exact ⟨i, w, _, .flag w i hx hw hi hn, ha⟩
    · rintro ⟨i, w, v, h, ha⟩; cases h with
      | flag _ _ _ hw hi hn => rw [(names_iff hE).2 hw]; dsimp only; rw [hi]; dsimp only; rw [hn]; simp [ha, Except.map]
      | apart _ _ n _ _ _ hw hi hn ht => rw [(names_iff hE).2 hw]; dsimp only; rw [hi]; dsimp only; rw [hn]; dsimp only; rw [takeT_ok.2 ht]; simp [ha, Except.map]
      | joined y t _ _ _ _ _ e => exact absurd (by rw [e]; simp) hx
  | some p =>
    obtain ⟨y, t⟩ := p; dsimp only; obtain ⟨e, hy⟩ := halves_some.1 hh; constructor
    · intro h; split at h
      · cases h
      · rename_i w hw; rw [names_iff hE] at hw; split at h
        · cases h
        · rename_i i hi; split at h
          · rename_i n hn; split at h
            · cases h
            · rename_i v r1 ht; obtain ⟨s1, ha, e'⟩ := map_ok.1 h; cases e'; exact ⟨i, w, v, .joined y t w i n v _ e hy hw hi hn (takeT_ok.1 ht), ha⟩
          · simp at h
    · rintro ⟨i, w, v, h, ha⟩; cases h with
      | flag _ _ h => exact absurd (by rw [e]; simp) h
      | apart _ _ _ _ _ h => exact absurd (by rw [e]; simp) h
      | joined y' t' _ _ n _ _ e' hy' hw hi hn ht =>
        have := halves_some.2 ⟨e', hy'⟩; rw [hh] at this; cases this
        rw [(names_iff hE).2 hw]; dsimp only; rw [hi]; dsimp only; rw [hn]; dsimp only; rw [takeT_ok.2 ht]; simp [ha, Except.map]

/-! ### Each step makes the arguments shorter -/

theorem size_cons (t : T) (l : List T) : size (t :: l) = t.length + 1 + size l := by unfold size; simp
theorem size_app (a b : List T) : size (a ++ b) = size a + size b := by unfold size; simp
theorem Takes.size {n : Nat} {r r' : List T} {v : Val} (h : Takes n r v r') : size r' ≤ size r := by
  cases h with
  | one t => rw [size_cons]; omega
  | many _ l => rw [size_app]; omega
theorem Short.size {y : T} {r r' : List T} {ev : List Ev} (h : Short E y r ev r') : size r' ≤ y.length + size r := by
  induction h with
  | nil => simp
  | flag _ _ _ _ _ _ _ _ _ ih => simp only [List.length_cons]; omega
  | last _ _ _ _ _ _ _ _ ht => have := ht.size; simp only [List.length_cons]; omega
  | joined _ _ _ _ _ _ _ _ _ _ ht => have := ht.size; rw [size_cons] at this; simp only [List.length_cons]; omega
theorem Long.size {x : T} {r r' : List T} {e : Ev} (h : Long E x r e r') : Op.size r' < Op.size (x :: r) := by
  rw [size_cons]; cases h with
  | flag => omega
  | apart _ _ _ _ _ _ _ _ _ ht => have := ht.size; omega
  | joined y t _ _ _ _ _ e _ _ _ _ ht => have := ht.size; rw [size_cons] at this; rw [e, List.length_append, List.length_cons]; omega

/-! ### The whole line -/

theorem dd_take {x : T} : x.take 2 = dd ↔ dd <+: x := by
  unfold dd; rw [List.prefix_iff_eq_take]; exact eq_comm
theorem word_iff {x : T} (h : x.take 2 ≠ dd) : ¬(x.take 1 = [45] ∧ 1 < x.length) ↔ Word x := by
  unfold Word; match x with
  | [] => simp
  | [a] => simp; exact (Decidable.em _).symm
  | a :: b :: r => simp
theorem word_not {x : T} (h : Word x) : x ≠ dd ∧ x.take 2 ≠ dd ∧ ¬(x.take 1 = [45] ∧ 1 < x.length) := by
  have h2 : x.take 2 ≠ dd := by
    intro e; unfold dd at e; match x with
    | [] => cases e
    | [a] => cases e
    | a :: b :: r => simp at e; rcases h with h | h
                     · exact h (by rw [e.1]; rfl)
                     · cases h
  exact ⟨fun e => h2 (by rw [e]; rfl), h2, (word_iff h2).2 h⟩
theorem parseT_iff (hE : E.keys.Nodup) (n : Nat) : ∀ {args l0 l1 rest : List T} {s s' : S}, size args < n →
    (parseT E n args l0 s = .ok (rest, l1, s') ↔ ∃ ev l, l1 = l0 ++ l ∧ Cmd E args ev l rest ∧ play E ev s = .ok s') := by
  induction n with
  | zero => intro args _ _ _ _ _ h; omega
  | succ n ih =>
    intro args l0 l1 rest s s' hs
    cases args with
    | nil =>
      unfold parseT; constructor
      · intro h; cases h; exact ⟨[], [], by simp, .done, rfl⟩
      · rintro ⟨ev, l, e, h, p⟩; subst e; cases h; cases p; simp
    | cons x r =>
      unfold parseT
      by_cases h1 : x = dd
      · rw [if_pos h1]; subst h1; constructor
        · intro h; cases h; exact ⟨[], [], by simp, .stop _, rfl⟩
        · rintro ⟨ev, l, e, h, p⟩; subst e; cases h with
          | stop => cases p; simp
          | word _ _ _ _ _ _ hw => exact absurd rfl (word_not hw).1
          | halt _ _ _ hw => exact absurd rfl (word_not hw).1
          | flag _ _ _ _ _ _ _ _ h => exact absurd rfl h
          | apart _ _ _ _ _ _ _ _ _ _ _ h => exact absurd rfl h
          | joined z y t _ _ _ _ _ _ _ _ _ e => exact absurd (show 61 ∈ dd by rw [e]; simp) (by decide)
          | short y _ _ _ _ _ _ hy hy' => exact absurd rfl hy'
      · rw [if_neg h1]
        by_cases h2 : x.take 2 = dd
        · rw [if_pos h2]; have hp := dd_take.1 h2; constructor
          · intro h; split at h
            · rename_i r1 s1 hl; obtain ⟨i, w, v, hl, ha⟩ := (longT_iff hE).1 hl
              have hz := hl.size
              obtain ⟨ev, l, el, hc, p⟩ := (ih (by omega)).1 h
              refine ⟨(i, w, v) :: ev, l, el, ?_, by simp only [play, ha]; exact p⟩
              cases hl with
              | flag _ _ hx hw hi hn => exact .flag x w i _ ev l rest hp h1 hx hw hi hn hc
              | apart _ _ m _ _ hx hw hi hn ht => exact .apart x w i m v r r1 ev l rest hp h1 hx hw hi hn ht hc
              | joined y t _ _ m _ _ e hy hw hi hn ht =>
                subst e
                rcases Decidable.em (dd <+: y) with hd | hd
                · exact .joined _ y t w i m v r r1 ev l rest rfl hd hy hw hi hn ht hc
                · exfalso; unfold dd at hp hd; match y with
                  | [] => simp at hp
                  | [a] => simp at hp
                  | a :: b :: y => simp at hp hd; exact hd hp.1 hp.2
            · cases h
          · rintro ⟨ev, l, el, h, p⟩
            have step : ∀ {i : Nat} {w : T} {v : Val} {r1 : List T} {ev1 : List Ev}, Long E x r (i, w, v) r1 → Cmd E r1 ev1 l rest → play E ((i, w, v) :: ev1) s = .ok s' →
                (match longT E x r s with | .ok (r, s) => parseT E n r l0 s | .error e => .error e) = .ok (rest, l1, s') := by
              intro i w v r1 ev1 hl hc p
              have hz := hl.size
              simp only [play] at p; split at p
              · rename_i s1 ha; rw [(longT_iff hE).2 ⟨i, w, v, hl, ha⟩]; exact (ih (by omega)).2 ⟨ev1, l, el, hc, p⟩
              · cases p
            cases h with
            | stop => exact absurd rfl h1
            | word _ _ _ _ _ _ hw => exact absurd h2 (word_not hw).2.1
            | halt _ _ _ hw => exact absurd h2 (word_not hw).2.1
            | flag _ w i _ ev' _ _ _ _ hx hw hi hn hc => exact step (.flag w i hx hw hi hn) hc p
            | apart _ w i m v _ _ _ _ _ _ _ hx hw hi hn ht hc => exact step (.apart w i m v _ hx hw hi hn ht) hc p
            | joined _ y t w i m v _ _ _ _ _ e _ hx hw hi hn ht hc => exact step (.joined y t w i m v _ e hx hw hi hn ht) hc p
            | short y _ _ _ _ _ _ hy hy' => exfalso; cases y with
              | nil => exact hy rfl
              | cons a y => unfold dd at h2; simp at h2; exact hy' (by rw [h2]; rfl)
        · rw [if_neg h2]
          by_cases h3 : x.take 1 = [45] ∧ 1 < x.length
          · rw [if_pos h3]
            obtain ⟨y, e, hy, hy'⟩ : ∃ y, x = 45 :: y ∧ y ≠ [] ∧ y.head? ≠ some 45 := by
              match x with
              | [] => simp at h3
              | [a] => simp at h3
              | a :: b :: r => simp at h3; refine ⟨b :: r, by rw [h3], by simp, ?_⟩; intro e; simp at e; exact h2 (by rw [h3, e]; rfl)
            subst e; rw [List.tail_cons]; constructor
            · intro h; split at h
              · rename_i r1 s1 hl; obtain ⟨ev, hl, p⟩ := shortT_iff.1 hl
                have hz := hl.size; rw [size_cons, List.length_cons] at hs
                obtain ⟨ev', l, el, hc, p'⟩ := (ih (by omega)).1 h
                exact ⟨ev ++ ev', l, el, .short y r r1 ev ev' l rest hy hy' hl hc, by rw [play_app, p]; exact p'⟩
              · cases h
            · rintro ⟨ev, l, el, h, p⟩
              cases h with
              | stop => exact absurd rfl h1
              | word _ _ _ _ _ _ hw => exact absurd h3 (word_not hw).2.2
              | halt _ _ _ hw => exact absurd h3 (word_not hw).2.2
              | flag _ _ _ _ _ _ _ h => exact absurd (dd_take.2 h) h2
              | apart _ _ _ _ _ _ _ _ _ _ h => exact absurd (dd_take.2 h) h2
              | joined _ y t _ _ _ _ _ _ _ _ _ e h => exact absurd (dd_take.2 (e ▸ h.trans (List.prefix_append _ _))) h2
              | short _ _ r1 ev ev' _ _ _ _ hl hc =>
                rw [play_app] at p; split at p
                · rename_i s1 ha; rw [shortT_iff.2 ⟨ev, hl, ha⟩]; have hz := hl.size; rw [size_cons, List.length_cons] at hs; exact (ih (by omega)).2 ⟨ev', l, el, hc, p⟩
                · cases p
          · rw [if_neg h3]; have hw := (word_iff h2).1 h3
            have hz : size r < n := by rw [size_cons] at hs; omega
            by_cases h4 : E.inter = true
            · rw [if_pos h4, ih hz]; constructor
              · rintro ⟨ev, l, el, hc, p⟩; exact ⟨ev, x :: l, by rw [el]; simp, .word x r ev l rest h4 hw hc, p⟩
              · rintro ⟨ev, l, el, h, p⟩; cases h with
                | word _ _ _ l _ _ _ hc => exact ⟨ev, l, by rw [el]; simp, hc, p⟩
                | halt _ _ h => exact absurd h4 (by rw [h]; decide)
                | stop => exact absurd rfl h1
                | flag _ _ _ _ _ _ _ h => exact absurd (dd_take.2 h) h2
                | apart _ _ _ _ _ _ _ _ _ _ h => exact absurd (dd_take.2 h) h2
                | joined _ y t _ _ _ _ _ _ _ _ _ e h => exact absurd (dd_take.2 (e ▸ h.trans (List.prefix_append _ _))) h2
                | short y _ _ _ _ _ _ hy => exact absurd ⟨rfl, by cases y with | nil => exact absurd rfl hy | cons a y => simp⟩ h3
            · rw [if_neg h4]; constructor
              · intro h; cases h; exact ⟨[], [], by simp, .halt x r (by simpa using h4) hw, rfl⟩
              · rintro ⟨ev, l, el, h, p⟩; subst el; cases h with
                | word _ _ _ l _ h => exact absurd h h4
                | halt => cases p; simp
                | stop => exact absurd rfl h1
                | flag _ _ _ _ _ _ _ h => exact absurd (dd_take.2 h) h2
                | apart _ _ _ _ _ _ _ _ _ _ h => exact absurd (dd_take.2 h) h2
                | joined _ y t _ _ _ _ _ _ _ _ _ e h => exact absurd (dd_take.2 (e ▸ h.trans (List.prefix_append _ _))) h2
                | short y _ _ _ _ _ _ hy => exact absurd ⟨rfl, by cases y with | nil => exact absurd rfl hy | cons a y => simp⟩ h3

/-! ### Writing a command line -/

/-- How an option is written with its full string: `--name=value` for one value of a long one, else the string and then the values, each an argument of its own -/
def write (e : Ev) : List T :=
  match e.2.2 with
  | .none => [e.2.1]
  | .one v => if dd <+: e.2.1 then [e.2.1 ++ 61 :: v] else [e.2.1, v]
  | .many l => e.2.1 :: l
/-- The number, the string and the value fit the parser: the string is one of the option, a short one of two characters or a long one without `=`, and the value has the number of texts that the option takes. -/
def Fits (E : Env S) (e : Ev) : Prop :=
  (∃ c, c ≠ 45 ∧ e.2.1 = [45, c] ∧ look E.short e.2.1 = some e.1 ∨ dd <+: e.2.1 ∧ e.2.1 ≠ dd ∧ 61 ∉ e.2.1 ∧ look E.long e.2.1 = some e.1) ∧
  match e.2.2, E.nargs e.1 with | .none, none => True | .one _, some n => n = 1 | .many l, some n => n ≠ 1 ∧ l.length = n | _, _ => False
theorem look_key {l : List (T × Nat)} {w : T} {i : Nat} (h : look l w = some i) : w ∈ l.map (·.1) := by
  unfold look at h; cases k : l.find? fun x => x.1 == w with
  | none => rw [k] at h; cases h
  | some x => have := List.find?_some k; exact List.mem_map.2 ⟨x, List.mem_of_find?_eq_some k, by simpa using this⟩
/-- The options that are written, then `--` and any arguments, are read as these options with these values, and the arguments are the rest, also those that begin with `-`. -/
theorem write_cmd {evs : List Ev} (h : ∀ e ∈ evs, Fits E e) (pos : List T) : Cmd E (evs.flatMap write ++ dd :: pos) evs [] pos := by
  induction evs with
  | nil => exact .stop pos
  | cons e evs ih =>
    have ih := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    obtain ⟨i, w, v⟩ := e; obtain ⟨⟨c, hc⟩, hv⟩ := h _ List.mem_cons_self
    rw [List.flatMap_cons, List.append_assoc]; unfold write; dsimp only at hc hv ⊢
    rcases hc with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩
    · subst h2
      have hd : ¬dd <+: [45, c] := by unfold dd; simp; exact Ne.symm h1
      cases v with
      | none =>
        cases hn : E.nargs i with
        | none => exact .short [c] _ _ [_] evs [] pos (by simp) (by simpa using h1) (.flag c [] _ _ [] i h3 hn (.nil _)) ih
        | some n => rw [hn] at hv; exact absurd hv id
      | one t =>
        cases hn : E.nargs i with
        | none => rw [hn] at hv; exact absurd hv id
        | some n => rw [hn] at hv; dsimp only at hv; subst hv; dsimp only; rw [if_neg hd]
                    exact .short [c] _ _ [_] evs [] pos (by simp) (by simpa using h1) (.last c _ _ i 1 _ h3 hn (.one t _)) ih
      | many l =>
        cases hn : E.nargs i with
        | none => rw [hn] at hv; exact absurd hv id
        | some n => rw [hn] at hv; exact .short [c] _ _ [_] evs [] pos (by simp) (by simpa using h1) (.last c _ _ i n _ h3 hn (.many n l _ hv.1 hv.2)) ih
    · have hw : Names E w w := ⟨look_key h4, .inl rfl⟩
      cases v with
      | none =>
        cases hn : E.nargs i with
        | none => exact .flag w w i _ evs [] pos h1 h2 h3 hw h4 hn ih
        | some n => rw [hn] at hv; exact absurd hv id
      | one t =>
        cases hn : E.nargs i with
        | none => rw [hn] at hv; exact absurd hv id
        | some n => rw [hn] at hv; dsimp only at hv; subst hv; dsimp only; rw [if_pos h1]; exact .joined _ w t w i 1 _ _ _ evs [] pos rfl h1 h3 hw h4 hn (.one t _) ih
      | many l =>
        cases hn : E.nargs i with
        | none => rw [hn] at hv; exact absurd hv id
        | some n => rw [hn] at hv; exact .apart w w i n _ _ _ evs [] pos h1 h2 h3 hw h4 hn (.many n l _ hv.1 hv.2) ih
/-- The grammar gives at most one reading. -/
theorem cmd_unique (hE : E.keys.Nodup) {args : List T} {ev ev' : List Ev} {l l' rest rest' : List T} (h : Cmd E args ev l rest) (h' : Cmd E args ev' l' rest') : ev = ev' ∧ l = l' ∧ rest = rest' := by
  let F : Env (List Ev) := { short := E.short, long := E.long, nargs := E.nargs, inter := E.inter, act := fun i w v s => .ok (s ++ [(i, w, v)]) }
  have sh : ∀ {y r ev r'}, Short E y r ev r' → Short F y r ev r' := by
    intro y r ev r' h; induction h with
    | nil r => exact .nil r
    | flag c l r r' ev i h1 h2 _ ih => exact .flag c l r r' ev i h1 h2 ih
    | last c r r' i n v h1 h2 h3 => exact .last c r r' i n v h1 h2 h3
    | joined c l r r' i n v h0 h1 h2 h3 => exact .joined c l r r' i n v h0 h1 h2 h3
  have tr : ∀ {args ev l rest}, Cmd E args ev l rest → Cmd F args ev l rest := by
    intro args ev l rest h; induction h with
    | done => exact .done
    | stop r => exact .stop r
    | word x r ev l rest h1 h2 _ ih => exact .word x r ev l rest h1 h2 ih
    | halt x r h1 h2 => exact .halt x r h1 h2
    | flag x w i r ev l rest h1 h2 h3 h4 h5 h6 _ ih => exact .flag x w i r ev l rest h1 h2 h3 h4 h5 h6 ih
    | apart x w i n v r r' ev l rest h1 h2 h3 h4 h5 h6 h7 _ ih => exact .apart x w i n v r r' ev l rest h1 h2 h3 h4 h5 h6 h7 ih
    | joined z x t w i n v r r' ev l rest h0 h1 h2 h3 h4 h5 h6 _ ih => exact .joined z x t w i n v r r' ev l rest h0 h1 h2 h3 h4 h5 h6 ih
    | short y r r' ev ev' l rest h1 h2 h3 _ ih => exact .short y r r' ev ev' l rest h1 h2 (sh h3) ih
  have pl : ∀ (ev s : List Ev), play F ev s = .ok (s ++ ev) := by
    intro ev; induction ev with
    | nil => intro s; simp [play]
    | cons e ev ih => intro s; obtain ⟨i, w, v⟩ := e; show play F ev (s ++ [(i, w, v)]) = _; rw [ih]; simp
  have a := (parseT_iff (E := F) (l0 := []) (s := []) hE _ (Nat.lt_succ_self _)).2 ⟨ev, l, rfl, tr h, pl ev []⟩
  have b := (parseT_iff (E := F) (l0 := []) (s := []) hE _ (Nat.lt_succ_self _)).2 ⟨ev', l', rfl, tr h', pl ev' []⟩
  rw [a] at b; simp at b; exact ⟨b.2.2, b.2.1, b.1⟩
end
end PyLean.TextLibs.Op
