import PyLean.CoreLibs.GettextMod.Gram

/-! What `_parse` accepts is an expression, what it writes is the text of that expression, and what it raises is right. -/

namespace PyLean.CoreLibs.GettextMod

open PyLean

/-- The last token is the end or an invalid one, as in all that `_tokenize` gives. -/
def Ended : List Tok → Prop
  | [] => False
  | [t] => t = .eof ∨ ∃ v, t = .bad v
  | _ :: l => Ended l

def Fine (t : Tok) (l : List Tok) : Prop := (∀ v, t ≠ .bad v) ∧ (t ≠ .eof → Ended l)

theorem ended_tail {t : Tok} {l : List Tok} (h : Ended (t :: l)) (h1 : ∀ v, t ≠ .bad v) (h2 : t ≠ .eof) : Ended l := by
  cases l with
  | nil => rcases h with h | ⟨v, h⟩
           · exact absurd h h2
           · exact absurd h (h1 v)
  | cons => exact h

theorem ended_append {l : List Tok} : ∀ {ts : List Tok}, Ended l → Ended (ts ++ l)
  | [], h => h
  | t :: ts, h => by
    have := ended_append (ts := ts) h
    cases h' : ts ++ l with
    | nil => rw [h'] at this; exact this.elim
    | cons a b => rw [h'] at this; simpa [h', Ended] using this

/-- The next token of tokens that have an end. -/
theorem next_ended {l : List Tok} (h : Ended l) :
    (∃ v l', l = .bad v :: l' ∧ next l = .error (refused (.bad v))) ∨ ∃ t l', l = t :: l' ∧ next l = .ok (t, l') ∧ Fine t l' := by
  cases l with
  | nil => exact h.elim
  | cons t l =>
    by_cases c : ∃ v, t = .bad v
    · obtain ⟨v, rfl⟩ := c
      exact .inl ⟨v, l, rfl, rfl⟩
    · have c : ∀ v, t ≠ .bad v := fun v e => c ⟨v, e⟩
      exact .inr ⟨t, l, rfl, next_cons l c, c, ended_tail h c⟩

/-- The priorities of the calls. -/
def Prio (p : Int) : Prop := p = -1 ∨ p = 0 ∨ (2 ≤ p ∧ p ≤ 7)
/-- The outcome of `_parse(tokens, p)`. -/
def SoundAt (p : Int) (l : List Tok) : Py Out → Prop
  | .ok (r, t, l') => ∃ ts e, l = ts ++ t :: l' ∧ Gram p.toNat ts e ∧ r = e.textAt p ∧ Fine t l' ∧
      (∀ o, t = .op o → (o.level : Int) < p) ∧ (t = .quest → 0 < p)
  | .error x => x = recursionErr ∨ ∃ ts t l', l = ts ++ t :: l' ∧ Stuck p.toNat ts t x
def Sound (rec : Int → List Tok → Py Out) : Prop := ∀ p l, Prio p → Ended l → SoundAt p l (rec p l)

/-! ### An operand -/

def nots (k : Nat) (e : Ex) : Ex := k.repeat .not e
def notText : Nat → Str → Str
  | 0, s => s
  | k + 1, s => cs "not " ++ notText k s

theorem notText_append (k : Nat) (s u : Str) : notText k s ++ u = notText k (s ++ u) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [notText, ih, List.append_assoc]
theorem notText_not (k : Nat) : notText k [] ++ cs "not " = notText (k + 1) [] := by
  rw [notText_append]
  induction k with
  | zero => rfl
  | succ k ih => rw [notText, List.nil_append] at *; rw [ih]; rfl

theorem gram_nots {t : List Tok} {e : Ex} (h : Gram 7 t e) : ∀ k, Gram 7 (List.replicate k .bang ++ t) (nots k e)
  | 0 => h
  | k + 1 => .not (gram_nots h k)
theorem stuck_nots {t : List Tok} {x : Tok} {e : PyExc} (h : Stuck 7 t x e) : ∀ k, Stuck 7 (List.replicate k .bang ++ t) x e
  | 0 => h
  | k + 1 => .not (stuck_nots h k)

theorem bangs_split : ∀ (l : List Tok) (k : Nat), ∃ m l', l = List.replicate m .bang ++ l' ∧ l'.head? ≠ some .bang ∧
    bangs (notText k []) l = (match next l' with | .error e => .error e | .ok (t, l) => .ok (notText (k + m) [], t, l))
  | [], k => ⟨0, [], rfl, nofun, rfl⟩
  | t :: l, k => by
    by_cases h : t = .bang
    · subst h
      obtain ⟨m, l', h1, h2, h3⟩ := bangs_split l (k + 1)
      refine ⟨m + 1, l', by rw [h1]; rfl, h2, ?_⟩
      rw [bangs, notText_not, h3]
      congr 1; funext x; rw [show k + 1 + m = k + (m + 1) by omega]
    · refine ⟨0, t :: l, rfl, by simpa using h, ?_⟩
      cases t <;> first | rfl | exact absurd rfl h

theorem dec_head (k : Nat) : ∃ c s, dec k = c :: s ∧ c ≠ 110 ∧ c ≠ 40 := by
  unfold dec
  cases h : Nat.toDigits 10 k with
  | nil => exact absurd h (by simp)
  | cons c s =>
    have := Nat.isDigit_of_mem_toDigits (b := 10) (n := k) (c := c) (by omega) (by omega) (by rw [h]; simp)
    have : 48 ≤ c.toNat ∧ c.toNat ≤ 57 := by
      unfold Char.isDigit at this
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      exact ⟨UInt32.le_iff_toNat_le.1 this.1, UInt32.le_iff_toNat_le.1 this.2⟩
    exact ⟨_, _, rfl, by omega, by omega⟩

/-- The text of an operand without `!` does not begin with `not `. -/
def Plain (s : Str) : Prop := ∃ c u, s = c :: u ∧ (c = 110 → u = [])
theorem plain_not {s : Str} (h : Plain s) (u : Str) (e : s.take 4 = cs "not " ++ u) : False := by
  obtain ⟨c, v, rfl, h⟩ := h
  have : cs "not " = [110, 111, 116, 32] := by decide
  rw [this] at e
  simp only [List.take_succ_cons, List.cons_append, List.cons.injEq] at e
  rw [h e.1] at e
  simp at e

/-- An operand without `!`. -/
def Atom (e : Ex) : Prop := e.lev = 100 ∧ ∀ s, e.close s = s
theorem inner_nots {e : Ex} : ∀ k, (nots k e).inner = notText k e.inner
  | 0 => rfl
  | k + 1 => congrArg (cs "not " ++ ·) (inner_nots k)
theorem lev_nots {e : Ex} (h : e.lev = 100) : ∀ k, (nots k e).lev = 100
  | 0 => h
  | _ + 1 => rfl

/-- The operand with its `not`s, in brackets if there are any. -/
theorem wrap_nots {e : Ex} (h : Atom e) (hp : Plain e.inner) (k : Nat) :
    (if (notText k e.inner).take 4 = cs "not " then paren (notText k e.inner) else notText k e.inner) = (nots k e).text := by
  cases k with
  | zero =>
    have : ¬ (notText 0 e.inner).take 4 = cs "not " := fun e => plain_not hp [] (by simpa [notText] using e)
    rw [ite_eq_right this]; exact (h.2 _).symm
  | succ k =>
    have : (notText (k + 1) e.inner).take 4 = cs "not " := by
      have : cs "not " = [110, 111, 116, 32] := by decide
      simp [notText, this]
    rw [ite_eq_left this, ← inner_nots]; rfl

/-- `:126-138` for a token that is no `!`. -/
theorem primary_sound {sub : List Tok → Py Out} (hs : ∀ l, Ended l → SoundAt (-1) l (sub l)) (r0 : Str) {t : Tok} {l : List Tok} (hf : Fine t l) (hb : t ≠ .bang) :
    match primary sub r0 t l with
    | .ok (r, l') => ∃ ts e, t :: l = ts ++ l' ∧ r = r0 ++ e.inner ∧ Plain e.inner ∧ Gram 7 ts e ∧ Atom e ∧ Ended l'
    | .error x => x = recursionErr ∨ ∃ ts y l', t :: l = ts ++ y :: l' ∧ Stuck 7 ts y x := by
  have bad : ¬ starts t → ∃ ts y l', t :: l = ts ++ y :: l' ∧ Stuck 7 ts y (tokenError t.text) := fun h =>
    ⟨[], t, l, rfl, by rw [tokenError_eq hf.1]; exact .operand h⟩
  cases t with
  | n => exact ⟨[.n], .n, rfl, rfl, ⟨110, [], rfl, fun _ => rfl⟩, .n, ⟨rfl, fun _ => rfl⟩, hf.2 nofun⟩
  | num d =>
    obtain ⟨c, s, h1, h2, _⟩ := dec_head (value d)
    exact ⟨[.num d], .num (value d), rfl, rfl, ⟨c, s, h1, fun h => absurd h h2⟩, .num d, ⟨rfl, fun _ => rfl⟩, hf.2 nofun⟩
  | lp =>
    have := hs l (hf.2 nofun)
    unfold primary
    rcases q : sub l with x | ⟨s, t, l'⟩ <;> rw [q] at this
    · rcases this with h | ⟨ts, y, l', rfl, h⟩
      · exact .inl h
      · exact .inr ⟨.lp :: ts, y, l', rfl, .paren h⟩
    · obtain ⟨ts, e, rfl, h1, h2, h3, h4, h5⟩ := this
      dsimp only
      by_cases c : t = .rp
      · subst c
        rw [ite_eq_left rfl]
        exact ⟨.lp :: ts ++ [.rp], .paren e, by simp, by rw [h2]; rfl, ⟨40, e.text ++ cs ")", rfl, nofun⟩, .paren h1, ⟨rfl, fun _ => rfl⟩, h3.2 nofun⟩
      · rw [ite_eq_right c]
        refine .inr ⟨.lp :: ts, t, l', rfl, .close h1 (fun h => ?_) c h3.1⟩
        cases t <;> try exact h
        · have := h4 _ rfl; omega
        · have := h5 rfl; omega
  | bang => exact absurd rfl hb
  | bad v => exact absurd rfl (hf.1 v)
  | _ => exact .inr (bad id)

theorem operand_eq (sub : List Tok → Py Out) {l l' : List Tok} {r : Str} {t : Tok} (h : bangs [] l = .ok (r, t, l')) : operand sub l =
    match primary sub r t l' with
    | .error x => .error x
    | .ok (r, l) => match next l with
      | .error x => .error x
      | .ok (t, l) => .ok (if r.take 4 = cs "not " then paren r else r, t, l) := by
  show (bangs [] l >>= _ : Py Out) = _
  rw [h]
  show (primary sub r t l' >>= _ : Py Out) = _
  rcases primary sub r t l' with x | ⟨r, l⟩
  · rfl
  · show (next l >>= _ : Py Out) = match next l with | .error x => _ | .ok (t, l) => _
    rcases next l with x | ⟨t, l⟩ <;> rfl

theorem operand_sound {sub : List Tok → Py Out} (hs : ∀ l, Ended l → SoundAt (-1) l (sub l)) (l : List Tok) (hl : Ended l) :
    match operand sub l with
    | .ok (r, t, l') => ∃ ts e, l = ts ++ t :: l' ∧ Gram 7 ts e ∧ r = e.text ∧ e.lev = 100 ∧ Fine t l'
    | .error x => x = recursionErr ∨ ∃ ts y l', l = ts ++ y :: l' ∧ Stuck 7 ts y x := by
  obtain ⟨m, l0, rfl, h2, h3⟩ := bangs_split l 0
  have hl0 : Ended l0 := by
    clear h3
    induction m with
    | zero => exact hl
    | succ m ih => exact ih (ended_tail (t := .bang) hl nofun nofun)
  rw [show notText 0 [] = [] from rfl, Nat.zero_add] at h3
  rcases next_ended hl0 with ⟨v, l', rfl, h⟩ | ⟨t, l', rfl, h, hf⟩
  · rw [h] at h3
    have : operand sub (List.replicate m .bang ++ .bad v :: l') = .error (refused (.bad v)) := by
      show (bangs [] _ >>= _ : Py Out) = _
      rw [h3]; rfl
    rw [this]
    exact .inr ⟨_, _, _, rfl, by simpa using stuck_nots (.operand (x := .bad v) id) m⟩
  · rw [h] at h3
    rw [operand_eq sub h3]
    have := primary_sound hs (notText m []) hf (by simpa using h2)
    rcases q : primary sub (notText m []) t l' with x | ⟨r, l1⟩ <;> rw [q] at this
    · rcases this with h | ⟨ts, y, l1, h1, h4⟩
      · exact .inl h
      · exact .inr ⟨List.replicate m .bang ++ ts, y, l1, by rw [h1, List.append_assoc], stuck_nots h4 m⟩
    · obtain ⟨ts, e, h1, rfl, h4, h5, h6, h7⟩ := this
      have g := gram_nots h5 m
      dsimp only
      rcases next_ended h7 with ⟨v, l2, rfl, h⟩ | ⟨y, l2, rfl, h, hf⟩
      · rw [h]
        exact .inr ⟨_, _, _, by rw [h1, ← List.append_assoc], .invalid g⟩
      · rw [h]
        refine ⟨_, _, by rw [h1, ← List.append_assoc], g, ?_, lev_nots h6.1 m, hf⟩
        rw [notText_append, List.nil_append]
        exact wrap_nots h6 h4 m

/-! ### The loop -/

/-- The level of what the loop has read; `j` is the last operator's, 100 if there is none. -/
def cLevel (j : Nat) : Nat := if j = 100 then 7 else j

theorem fine_op {o : Op} {l : List Tok} (h : Fine (.op o) l) : Ended l := h.2 nofun

theorem loop_op (rec : Int → List Tok → Py Out) {p : Int} {o : Op} (h : ¬ (o.level : Int) < p) (n : Nat) (r : Str) (j : Nat) (l : List Tok) :
    loop rec p (n + 1) r j (.op o) l = match rec (o.level + 1) l with
      | .error x => .error x
      | .ok (u, t, l) => loop rec p n ((if (o.level = 3 ∨ o.level = 4) ∧ (j = 3 ∨ j = 4) then paren r else r) ++ cs " " ++ o.py ++ cs " " ++ u) o.level t l := by
  rw [loop, ite_eq_right h]
  show (rec (o.level + 1) l >>= _ : Py (Str × Nat × Tok × List Tok)) = match rec (o.level + 1) l with | .error x => _ | .ok (u, t, l) => _
  rcases rec (o.level + 1) l with x | ⟨u, t, l⟩ <;> rfl
theorem loop_stop (rec : Int → List Tok → Py Out) {p : Int} {t : Tok} (h : ∀ o, t = .op o → (o.level : Int) < p) (n : Nat) (r : Str) (j : Nat) (l : List Tok) :
    loop rec p (n + 1) r j t l = .ok (r, j, t, l) := by
  cases t with
  | op o => rw [loop, ite_eq_left (h o rfl)]
  | _ => rfl

theorem loop_sound {rec : Int → List Tok → Py Out} (hs : Sound rec) {p : Int} (hp : Prio p) :
    ∀ (n : Nat) (r : Str) (j : Nat) (t : Tok) (l ts : List Tok) (e : Ex), l.length < n → (j = 100 ∨ (1 ≤ j ∧ j ≤ 6)) →
      Gram (cLevel j) ts e → r = e.text → j = e.lev → Fine t l → (∀ o, t = .op o → o.level ≤ cLevel j) → p ≤ cLevel j →
      match loop rec p n r j t l with
      | .ok (r', j', t', l') => ∃ us e', t :: l = us ++ t' :: l' ∧ (j' = 100 ∨ (1 ≤ j' ∧ j' ≤ 6)) ∧ Gram (cLevel j') (ts ++ us) e' ∧
          r' = e'.text ∧ j' = e'.lev ∧ Fine t' l' ∧ (∀ o, t' = .op o → (o.level : Int) < p) ∧ p ≤ cLevel j'
      | .error x => x = recursionErr ∨ ∃ us y l', t :: l = us ++ y :: l' ∧ Stuck p.toNat (ts ++ us) y x
  | 0, _, _, _, _, _, _, h, _, _, _, _, _, _, _ => absurd h (by omega)
  | n + 1, r, j, t, l, ts, e, hn, hj, hg, hr, hr', hf, ho, hpj => by
    have stop : (∀ o, t = .op o → (o.level : Int) < p) → ∃ us e', t :: l = us ++ t :: l ∧ (j = 100 ∨ (1 ≤ j ∧ j ≤ 6)) ∧ Gram (cLevel j) (ts ++ us) e' ∧
          r = e'.text ∧ j = e'.lev ∧ Fine t l ∧ (∀ o, t = .op o → (o.level : Int) < p) ∧ p ≤ cLevel j := fun h =>
      ⟨[], e, rfl, hj, by simpa using hg, hr, hr', hf, h, hpj⟩
    by_cases c : ∀ o, t = .op o → (o.level : Int) < p
    · rw [loop_stop rec c]; exact stop c
    cases t with
    | op o =>
      have c : ¬ (o.level : Int) < p := fun h => c fun _ e => by cases e; exact h
      rw [loop_op rec c]
      have lv := o.level_pos
      have hoj := ho o rfl
      have hc : cLevel j ≤ 7 := by unfold cLevel; split <;> omega
      have := hs (o.level + 1) l (by unfold Prio; omega) (fine_op hf)
      have toNat : ((o.level : Int) + 1).toNat = o.level + 1 := by omega
      rcases q : rec (o.level + 1) l with x | ⟨u, t2, l2⟩ <;> rw [q] at this
      · rcases this with h | ⟨us, y, l', rfl, h⟩
        · exact .inl h
        · refine .inr ⟨.op o :: us, y, l', rfl, ?_⟩
          rw [toNat] at h
          exact (Stuck.right (hg.le hoj hc) h).le (by omega) (by omega)
      · obtain ⟨us, b, rfl, h1, h2, h3, h4, _⟩ := this
        rw [toNat] at h1
        have cl : cLevel o.level = o.level := by unfold cLevel; split <;> omega
        have tx : (if (o.level = 3 ∨ o.level = 4) ∧ (j = 3 ∨ j = 4) then paren r else r) ++ cs " " ++ o.py ++ cs " " ++ u = (Ex.bin o e b).text := by
          rw [hr, hr', h2]; rfl
        have ih := loop_sound hs hp n (Ex.bin o e b).text o.level t2 l2 (ts ++ .op o :: us) (.bin o e b) (by simp at hn; omega) (.inr lv)
          (by rw [cl]; exact .bin (hg.le hoj hc) h1) rfl rfl h3 (fun q h => by have := h4 q h; rw [cl]; omega) (by rw [cl]; omega)
        dsimp only
        rw [tx]
        rcases q' : loop rec p n _ o.level t2 l2 with x | ⟨r', j', t', l'⟩ <;> rw [q'] at ih
        · rcases ih with h | ⟨vs, y, l', h, h'⟩
          · exact .inl h
          · exact .inr ⟨.op o :: us ++ vs, y, l', by simp [h], by simpa using h'⟩
        · obtain ⟨vs, e', h, hj', hg', ho'⟩ := ih
          exact ⟨.op o :: us ++ vs, e', by simp [h], hj', by simpa using hg', ho'⟩
    | _ => exact absurd (fun _ h => by cases h) c

/-! ### The whole -/

theorem finish_stop (rec : Int → List Tok → Py Out) {p : Int} {t : Tok} (h : ¬ (t = .quest ∧ p ≤ 0)) (r : Str) (j : Nat) (l : List Tok) :
    finish rec p r j t l = .ok (if j = p ∧ p = 4 then paren r else r, t, l) := by
  unfold finish; dsimp only; rw [ite_eq_right h]
theorem finish_quest (rec : Int → List Tok → Py Out) {p : Int} (hp : p ≤ 0) (r : Str) (j : Nat) (l : List Tok) :
    finish rec p r j .quest l = match rec 0 l with
      | .error x => .error x
      | .ok (a, t, l) => if t ≠ .colon then .error (tokenError t.text) else match rec (-1) l with
        | .error x => .error x
        | .ok (b, t, l) => .ok (if p = 0 then paren (a ++ cs " if " ++ r ++ cs " else " ++ b) else a ++ cs " if " ++ r ++ cs " else " ++ b, t, l) := by
  unfold finish
  dsimp only
  rw [ite_eq_left ⟨rfl, hp⟩, ite_eq_right (show ¬ ((j : Int) = p ∧ p = 4) by omega)]
  show (rec 0 l >>= _ : Py Out) = match rec 0 l with | .error x => _ | .ok (u, t, l) => _
  rcases rec 0 l with x | ⟨u, t, l⟩
  · rfl
  · show (if _ then _ else _ : Py Out) = if _ then _ else _
    by_cases c : t ≠ .colon
    · rw [ite_eq_left c, ite_eq_left c]
    · rw [ite_eq_right c, ite_eq_right c]
      show (rec (-1) l >>= _ : Py Out) = match rec (-1) l with | .error x => _ | .ok (u, t, l) => _
      rcases rec (-1) l with x | ⟨u, t, l⟩ <;> rfl

theorem close_text {r : Str} {j : Nat} {p : Int} {e : Ex} (hr : r = e.text) (hr' : j = e.lev) (hj : j = 100 ∨ (1 ≤ j ∧ j ≤ 6)) :
    (if j = p ∧ p = 4 then paren r else r) = e.textAt p := by
  unfold Ex.textAt wrapAt
  rw [← hr, ← hr']
  by_cases c : (j : Int) = p ∧ p = 4
  · rw [ite_eq_left c, ite_eq_left (.inl (by omega))]
  · rw [ite_eq_right c, ite_eq_right (by omega)]

theorem finish_sound {rec : Int → List Tok → Py Out} (hs : Sound rec) {p : Int} (hp : Prio p) {r : Str} {j : Nat} {t : Tok} {l ts : List Tok} {e : Ex}
    (hj : j = 100 ∨ (1 ≤ j ∧ j ≤ 6)) (hg : Gram (cLevel j) ts e) (hr : r = e.text) (hr' : j = e.lev) (hf : Fine t l) (ho : ∀ o, t = .op o → (o.level : Int) < p)
    (hpj : p ≤ cLevel j) :
    match finish rec p r j t l with
    | .ok (r', t', l') => ∃ us e', t :: l = us ++ t' :: l' ∧ Gram p.toNat (ts ++ us) e' ∧ r' = e'.textAt p ∧ Fine t' l' ∧
        (∀ o, t' = .op o → (o.level : Int) < p) ∧ (t' = .quest → 0 < p)
    | .error x => x = recursionErr ∨ ∃ us y l', t :: l = us ++ y :: l' ∧ Stuck p.toNat (ts ++ us) y x := by
  have hc : 1 ≤ cLevel j ∧ cLevel j ≤ 7 := by unfold cLevel; split <;> omega
  by_cases c : t = .quest ∧ p ≤ 0
  · obtain ⟨rfl, hp0⟩ := c
    rw [finish_quest rec hp0]
    have g1 : Gram 1 ts e := hg.le hc.1 hc.2
    have pz : p.toNat = 0 := by omega
    rw [pz]
    have h0 := hs 0 l (.inr (.inl rfl)) (hf.2 nofun)
    rcases q : rec 0 l with x | ⟨a, y, l1⟩ <;> rw [q] at h0
    · rcases h0 with h | ⟨us, y, l', rfl, h⟩
      · exact .inl h
      · exact .inr ⟨.quest :: us, y, l', rfl, .yes g1 h⟩
    obtain ⟨us, a', rfl, g2, r2, f2, h1, h2⟩ := h0
    dsimp only
    by_cases c : y = .colon
    · subst c
      rw [ite_eq_right (fun h => h rfl)]
      have h0 := hs (-1) l1 (.inl rfl) (f2.2 nofun)
      rcases q : rec (-1) l1 with x | ⟨b, y, l2⟩ <;> rw [q] at h0
      · rcases h0 with h | ⟨vs, y, l', rfl, h⟩
        · exact .inl h
        · exact .inr ⟨.quest :: us ++ .colon :: vs, y, l', by simp, by simpa using Stuck.no g1 g2 h⟩
      obtain ⟨vs, b', rfl, g3, r3, f3, h3, h4⟩ := h0
      refine ⟨.quest :: us ++ .colon :: vs, .cond e a' b', by simp, by simpa using Gram.cond g1 g2 g3, ?_, f3, fun o h => ?_, fun h => ?_⟩
      · rw [hr, r2, r3]
        rcases hp with rfl | rfl | h
        · rfl
        · rfl
        · omega
      · have := h3 o h; omega
      · have := h4 h; omega
    · rw [ite_eq_left c, tokenError_eq f2.1]
      refine .inr ⟨.quest :: us, y, l1, rfl, .colon g1 g2 (fun h => ?_) c⟩
      cases y <;> try exact h
      · have := h1 _ rfl; have := Op.level_pos (by assumption); omega
      · have := h2 rfl; omega
  · rw [finish_stop rec c]
    refine ⟨[], e, rfl, by simpa using hg.le (by omega) hc.2, ?_, hf, ho, fun h => Int.not_le.1 fun h' => c ⟨h, h'⟩⟩
    exact close_text hr hr' hj

theorem parse_eq (n : Nat) (p : Int) (l : List Tok) : parse (n + 1) p l = match operand (parse n (-1)) l with
    | .error x => .error x
    | .ok (r, t, l) => match loop (parse n) p (l.length + 1) r 100 t l with
      | .error x => .error x
      | .ok (r, j, t, l) => finish (parse n) p r j t l := by
  rw [parse]
  show (operand (parse n (-1)) l >>= _ : Py Out) = match operand (parse n (-1)) l with | .error x => _ | .ok (r, t, l) => _
  rcases operand (parse n (-1)) l with x | ⟨r, t, l⟩
  · rfl
  · show (loop (parse n) p (l.length + 1) r 100 t l >>= _ : Py Out) = match loop (parse n) p (l.length + 1) r 100 t l with | .error x => _ | .ok (r, j, t, l) => _
    rcases loop (parse n) p (l.length + 1) r 100 t l with x | ⟨r, j, t, l⟩ <;> rfl

theorem parse_sound : ∀ n, Sound (parse n)
  | 0 => fun _ _ _ _ => .inl rfl
  | n + 1 => fun p l hp hl => by
    have hs := parse_sound n
    rw [parse_eq]
    have h1 := operand_sound (sub := parse n (-1)) (fun l h => hs (-1) l (.inl rfl) h) l hl
    rcases q : operand (parse n (-1)) l with x | ⟨r, t, l1⟩ <;> rw [q] at h1
    · rcases h1 with h | ⟨ts, y, l', rfl, h⟩
      · exact .inl h
      · exact .inr ⟨ts, y, l', rfl, h.le (by unfold Prio at hp; omega) (by omega)⟩
    obtain ⟨ts, e, rfl, g1, r1, r1', f1⟩ := h1
    have h2 := loop_sound hs hp (l1.length + 1) r 100 t l1 ts e (by omega) (.inl rfl) g1 r1 r1'.symm f1 (fun o _ => by have := o.level_pos; unfold cLevel; simp; omega)
      (by unfold Prio at hp; unfold cLevel; simp; omega)
    dsimp only
    rcases q : loop (parse n) p (l1.length + 1) r 100 t l1 with x | ⟨r, j, t2, l2⟩ <;> rw [q] at h2
    · rcases h2 with h | ⟨us, y, l', h, h'⟩
      · exact .inl h
      · exact .inr ⟨ts ++ us, y, l', by rw [h, List.append_assoc], h'⟩
    obtain ⟨us, e2, h, hj, g2, r2, r2', f2, h3, h4⟩ := h2
    rw [h, ← List.append_assoc]
    have h5 := finish_sound hs hp hj g2 r2 r2' f2 h3 h4
    dsimp only
    rcases q : finish (parse n) p r j t2 l2 with x | ⟨r, t3, l3⟩ <;> rw [q] at h5
    · rcases h5 with h | ⟨vs, y, l', h, h'⟩
      · exact .inl h
      · exact .inr ⟨ts ++ us ++ vs, y, l', by rw [h]; simp, h'⟩
    obtain ⟨vs, e3, h, g3⟩ := h5
    exact ⟨ts ++ us ++ vs, e3, by rw [h]; simp, g3⟩

end PyLean.CoreLibs.GettextMod
