import PyLean.CoreLibs.InspectMod.Comments

/-! What `getblock` returns, for all tokens, and for the tokens of a definition. -/

namespace PyLean.CoreLibs.InspectMod

open PyLean PyLean.CoreLibs.Cli
set_option linter.unusedSimpArgs false

/-- The state afterT tokens that raise nothing. -/
def afterT (b : BF) (l : List Tok) : BF := l.foldl (fun b t => (eat b t).1) b
/-- The tokens up to the first with which the block ends, if there is one: then the lines up to `last`. Without one, the end of the tokens decides: their end and an IndentationError change nothing, "unmatched" counts as a NEWLINE at the place of the last token, any other
exception passes. -/
def BlockIs (l : List PStr) (toks : List Tok) (e : End) (r : Except PStr (List PStr)) : Prop :=
  let quiet (p : List Tok) : Prop := ∀ a t c, p = a ++ t :: c → (eat (afterT {} a) t).2 = false
  (∀ a t c, toks = a ++ t :: c → quiet a → (eat (afterT {} a) t).2 = true → r = .ok (l.take (eat (afterT {} a) t).1.last)) ∧
  (quiet toks → match e with
    | .done | .indentation => r = .ok (l.take (afterT {} toks).last)
    | .other m => r = .error m
    | .unmatched => match toks.getLast? with
      | none => r = .error (cs "unbound")
      | some t => r = .ok (l.take (eat (afterT {} toks) { t with kind := .newline }).1.last))
theorem loop_spec (e : End) (l : List PStr) : ∀ (toks : List Tok) (b : BF) (lt : Option Tok) (r : Except PStr (List PStr)),
    let quiet (p : List Tok) : Prop := ∀ a t c, p = a ++ t :: c → (eat (afterT b a) t).2 = false
    ((∀ a t c, toks = a ++ t :: c → quiet a → (eat (afterT b a) t).2 = true → r = .ok (l.take (eat (afterT b a) t).1.last)) ∧
      (quiet toks → match e with
        | .done | .indentation => r = .ok (l.take (afterT b toks).last)
        | .other m => r = .error m
        | .unmatched => match toks.getLast?.or lt with
          | none => r = .error (cs "unbound")
          | some t => r = .ok (l.take (eat (afterT b toks) { t with kind := .newline }).1.last))) ↔
    r = match blockLoop e toks b lt with | .ok b => .ok (l.take b.last) | .error m => .error m
  | [], b, lt, r => by
    dsimp only
    have q : ∀ a t c, ([] : List Tok) = a ++ t :: c → (eat (afterT b a) t).2 = false := fun a t c h => by simp at h
    constructor
    · intro h; have := h.2 q; unfold blockLoop; cases e <;> simp_all [afterT]
      cases lt <;> simp_all
    · intro h; refine ⟨fun a t c h => by simp at h, fun _ => ?_⟩; unfold blockLoop at h; cases e <;> simp_all [afterT]
      cases lt <;> simp_all
  | t :: toks, b, lt, r => by
    have ih := loop_spec e l toks (eat b t).1 (some t) r
    dsimp only at ih ⊢
    unfold blockLoop
    dsimp only
    by_cases h : (eat b t).2 = true
    · rw [if_pos h]
      constructor
      · intro H; exact H.1 [] t toks rfl (fun a t c h => by simp at h) h
      · intro H
        refine ⟨fun a u c e1 q h2 => ?_, fun q => ?_⟩
        · cases a with
          | nil => simp at e1; obtain ⟨rfl, _⟩ := e1; exact H
          | cons x a => simp at e1; have := q [] x a rfl; rw [← e1.1] at this; simp only [afterT, List.foldl_nil] at this; rw [this] at h; simp at h
        · have := q [] t toks rfl; simp only [afterT, List.foldl_nil] at this; rw [this] at h; simp at h
    · rw [if_neg h, ← ih]
      have h' : (eat b t).2 = false := by simpa using h
      have qq : ∀ p : List Tok, (∀ a u c, t :: p = a ++ u :: c → (eat (afterT b a) u).2 = false) ↔ ∀ a u c, p = a ++ u :: c → (eat (afterT (eat b t).1 a) u).2 = false := fun p => by
        constructor
        · intro H a u c e1; exact H (t :: a) u c (by rw [e1]; rfl)
        · intro H a u c e1
          cases a with
          | nil => simp at e1; rw [← e1.1]; exact h'
          | cons x a => simp at e1; have := H a u c e1.2; rw [← e1.1]; exact this
      have gl : (t :: toks).getLast?.or lt = toks.getLast?.or (some t) := by cases toks with | nil => rfl | cons x y => simp [List.getLast?_cons]
      refine and_congr ⟨fun H a u c e1 q h2 => H (t :: a) u c (by rw [e1]; rfl) ((qq a).2 q) h2, fun H a u c e1 q h2 => ?_⟩ ?_
      · cases a with
        | nil => simp at e1; rw [← e1.1] at h2; exact absurd h2 h
        | cons x a => simp at e1; obtain ⟨rfl, e1⟩ := e1; exact H a u c e1 ((qq a).1 q) h2
      · rw [qq, gl]; exact Iff.rfl
theorem block_is (l : List PStr) (toks : List Tok) (e : End) (r : Except PStr (List PStr)) : BlockIs l toks e r ↔ r = getblock l toks e := by
  have := loop_spec e l toks {} none r
  dsimp only at this
  unfold BlockIs getblock
  dsimp only
  simp only [Option.or_none] at this
  exact this

/-! ### The tokens of a definition -/

def Plain_ (l : List Tok) : Prop := ∀ t ∈ l, t.kind = .other ∨ t.kind = .nl ∨ t.kind = .comment
def Filler (l : List Tok) : Prop := ∀ t ∈ l, t.kind = .nl ∨ t.kind = .comment
/-- The tokens of an indented body: a line; a line with a body below it; one after the other; and blank lines and lines of comments after them. -/
inductive Body : List Tok → Prop
  | line (l n) : Plain_ l → n.kind = .newline → Body (l ++ [n])
  | nest (l n f i s d) : Plain_ l → n.kind = .newline → Filler f → i.kind = .indent → Body s → d.kind = .dedent → Body (l ++ n :: (f ++ i :: (s ++ [d])))
  | seq (a b) : Body a → Body b → Body (a ++ b)
  | fill (a f) : Body a → Filler f → Body (a ++ f)
/-- The row of the last token that is the end of a line of code, or a comment that is indented at least as much as the body. -/
def mark (c : Nat) (r : Nat) (t : Tok) : Nat := if t.kind = .newline ∨ t.kind = .comment ∧ c ≤ t.col then t.row else r
def lastRow (c : Nat) (l : List Tok) (r : Nat) : Nat := l.foldl (mark c) r
structure In (b : BF) (c : Nat) : Prop where
  st : b.started = true
  sl : b.singleline = false
  de : b.indecorator = false
  bo : b.body = some c
  ind : 1 ≤ b.indent
theorem loop_app (e : End) : ∀ (l r : List Tok) (b : BF) (lt : Option Tok), (∀ a t c, l = a ++ t :: c → (eat (afterT b a) t).2 = false) → blockLoop e (l ++ r) b lt = blockLoop e r (afterT b l) (l.getLast?.or lt)
  | [], r, b, lt, _ => by simp [afterT]
  | t :: l, r, b, lt, h => by
    have h0 := h [] t l rfl
    simp only [afterT, List.foldl_nil] at h0
    rw [List.cons_append]; conv => lhs; unfold blockLoop
    dsimp only; rw [if_neg (by simp [h0]), loop_app e l r (eat b t).1 (some t) fun a u c e1 => h (t :: a) u c (by rw [e1]; rfl)]
    have : (t :: l).getLast?.or lt = l.getLast?.or (some t) := by cases l with | nil => rfl | cons x y => simp [List.getLast?_cons]
    rw [this, show afterT (eat b t).1 l = afterT b (t :: l) from rfl]
/-- `Quiet b l b'`: no token of `l` ends the block, and the state goes from `b` to `b'`. -/
def Quiet (b : BF) (l : List Tok) (b' : BF) : Prop := (∀ a t c, l = a ++ t :: c → (eat (afterT b a) t).2 = false) ∧ afterT b l = b'
theorem quiet_nil (b : BF) : Quiet b [] b := ⟨fun a t c h => by simp at h, rfl⟩
theorem quiet_cons {b b' : BF} {t : Tok} {l : List Tok} (h : (eat b t).2 = false) (h' : Quiet (eat b t).1 l b') : Quiet b (t :: l) b' := by
  refine ⟨fun a u c e => ?_, h'.2⟩
  cases a with
  | nil => simp at e; rw [← e.1]; exact h
  | cons x a => simp at e; have := h'.1 a u c e.2; rw [← e.1]; exact this
theorem quiet_app : ∀ {l r : List Tok} {b b' b'' : BF}, Quiet b l b' → Quiet b' r b'' → Quiet b (l ++ r) b''
  | [], r, b, b', b'', h, h' => by have : b = b' := h.2; subst this; exact h'
  | t :: l, r, b, b', b'', h, h' => quiet_cons (h.1 [] t l rfl) (quiet_app ⟨fun a u c e => h.1 (t :: a) u c (by rw [e]; rfl), h.2⟩ h')
theorem quiet_loop {b b' : BF} {l : List Tok} (h : Quiet b l b') (e : End) (r : List Tok) (lt : Option Tok) : blockLoop e (l ++ r) b lt = blockLoop e r b' (l.getLast?.or lt) := by rw [loop_app e l r b lt h.1, h.2]
/-- A line inside the block before its NEWLINE: only `last` may change. -/
theorem quiet_plain {c : Nat} : ∀ (l : List Tok) (b : BF), Plain_ l → In b c → ∃ r, Quiet b l { b with last := r } ∧ (b.passline = false → r = lastRow c l b.last)
  | [], b, _, _ => ⟨b.last, quiet_nil b, fun _ => rfl⟩
  | t :: l, b, h, hi => by
    have hk := h t (by simp)
    have key : ∃ r, eat b t = ({ b with last := r }, false) ∧ (b.passline = false → r = mark c b.last t) := by
      obtain ⟨h1, h2, h3, h4, h5⟩ := hi
      have h6 : b.indent ≠ 0 := by omega
      cases hp : b.passline with
      | true => refine ⟨b.last, ?_, by simp⟩; rcases hk with hk | hk | hk <;> simp [eat, h1, h2, h3, hk, hp] <;> (cases b; simp_all)
      | false =>
        refine ⟨mark c b.last t, ?_, fun _ => rfl⟩
        rcases hk with hk | hk | hk
        · simp [eat, h1, h2, h3, hk, hp, h6, mark]; cases b; simp_all
        · simp [eat, h1, h2, h3, hk, hp, h6, mark]; cases b; simp_all
        · by_cases hc : c ≤ t.col <;> simp [eat, h1, h2, h3, h4, hk, hp, mark, hc] <;> (cases b; simp_all)
    obtain ⟨r, e1, e2⟩ := key
    obtain ⟨r', q, e3⟩ := quiet_plain l { b with last := r } (fun x hx => h x (List.mem_cons_of_mem _ hx)) ⟨hi.st, hi.sl, hi.de, hi.bo, hi.ind⟩
    exact ⟨r', quiet_cons (by rw [e1]) (by rw [e1]; exact q), fun hp => by rw [e3 hp, e2 hp]; rfl⟩
theorem quiet_newline {b : BF} {c : Nat} {t : Tok} (hi : In b c) (h : t.kind = .newline) : Quiet b [t] { b with passline := false, last := t.row } := by
  have e : eat b t = ({ b with passline := false, last := t.row }, false) := by simp [eat, hi.st, hi.sl, hi.de, h]
  exact quiet_cons (by rw [e]) (by rw [e]; exact quiet_nil _)
theorem lastRow_app (c : Nat) (a b : List Tok) (r : Nat) : lastRow c (a ++ b) r = lastRow c b (lastRow c a r) := by simp [lastRow]
theorem lastRow_newline (c : Nat) (t : Tok) (r : Nat) (h : t.kind = .newline) : lastRow c [t] r = t.row := by simp [lastRow, mark, h]
theorem quiet_body {c : Nat} {s : List Tok} (h : Body s) : ∀ b : BF, In b c → Quiet b s { b with passline := false, last := lastRow c s b.last } := by
  induction h with
  | line l n hl hn =>
    intro b hi
    obtain ⟨r, q, _⟩ := quiet_plain l b hl hi
    have q2 := quiet_newline (b := { b with last := r }) (c := c) ⟨hi.st, hi.sl, hi.de, hi.bo, hi.ind⟩ hn
    rw [lastRow_app, lastRow_newline _ _ _ hn]; exact quiet_app q q2
  | nest l n f i s d hl hn hf hin _ hd ih =>
    intro b hi
    obtain ⟨r, q, _⟩ := quiet_plain l b hl hi
    have q2 := quiet_newline (b := { b with last := r }) (c := c) ⟨hi.st, hi.sl, hi.de, hi.bo, hi.ind⟩ hn
    obtain ⟨r3, q3, e3⟩ := quiet_plain (c := c) f { b with passline := false, last := n.row } (fun t ht => .inr (hf t ht)) ⟨hi.st, hi.sl, hi.de, hi.bo, hi.ind⟩
    have ei : eat { b with passline := false, last := r3 } i = ({ b with passline := true, last := r3, indent := b.indent + 1 }, false) := by simp [eat, hi.st, hi.sl, hi.de, hi.bo, hin]
    have hb : 1 ≤ b.indent + 1 := by have := hi.ind; omega
    have q4 := ih { b with passline := true, last := r3, indent := b.indent + 1 } ⟨hi.st, hi.sl, hi.de, hi.bo, hb⟩
    have ed : eat { b with passline := false, last := lastRow c s r3, indent := b.indent + 1 } d = ({ b with passline := false, last := lastRow c s r3 }, false) := by
      have : ¬ b.indent ≤ 0 := by have := hi.ind; omega
      simp [eat, hi.st, hi.sl, hi.de, hi.bo, hd, this]
    have q5 : Quiet { b with passline := false, last := lastRow c s r3, indent := b.indent + 1 } [d] { b with passline := false, last := lastRow c s r3 } := quiet_cons (by rw [ed]) (by rw [ed]; exact quiet_nil _)
    have e : lastRow c (l ++ n :: (f ++ i :: (s ++ [d]))) b.last = lastRow c s r3 := by
      have e1 : l ++ n :: (f ++ i :: (s ++ [d])) = l ++ ([n] ++ (f ++ ([i] ++ (s ++ [d])))) := by simp
      rw [e1, lastRow_app, lastRow_app, lastRow_newline _ _ _ hn, lastRow_app, lastRow_app, lastRow_app, ← e3 rfl]
      simp [lastRow, mark, hin, hd]
    rw [e]
    exact quiet_app q (quiet_app q2 (quiet_app q3 (quiet_cons (by rw [ei]) (by rw [ei]; exact quiet_app q4 q5))))
  | seq a s _ _ ih1 ih2 =>
    intro b hi
    rw [lastRow_app]
    exact quiet_app (ih1 b hi) (ih2 { b with passline := false, last := lastRow c a b.last } ⟨hi.st, hi.sl, hi.de, hi.bo, hi.ind⟩)
  | fill a f _ hf ih =>
    intro b hi
    rw [lastRow_app]
    obtain ⟨r3, q3, e3⟩ := quiet_plain (c := c) f { b with passline := false, last := lastRow c a b.last } (fun t ht => .inr (hf t ht)) ⟨hi.st, hi.sl, hi.de, hi.bo, hi.ind⟩
    rw [e3 rfl] at q3
    exact quiet_app (ih b hi) q3

/-- The lines of decorators in front of a definition: `@`, more tokens and a NEWLINE, and blank lines and comments between them. `async` may stand before `def`. -/
inductive Front : List Tok → Prop
  | none : Front []
  | deco (a l n r) : (a.kind = .other ∧ a.text = cs "@") → Plain_ l → n.kind = .newline → Front r → Front (a :: (l ++ n :: r))
  | gap (t r) : t.kind = .nl ∨ t.kind = .comment ∨ t.kind = .other ∧ t.text = cs "async" → Front r → Front (t :: r)
theorem quiet_pass : ∀ (l : List Tok) (b : BF), Plain_ l → (b.started = true ∨ b.indecorator = true) → b.passline = true → Quiet b l b
  | [], b, _, _, _ => quiet_nil b
  | t :: l, b, h, h1, h2 => by
    have e : eat b t = (b, false) := by
      have hk := h t (by simp)
      have : ¬ (¬ b.started = true ∧ ¬ b.indecorator = true) := fun h' => h1.elim h'.1 h'.2
      unfold eat; rw [if_neg this]; rcases hk with hk | hk | hk <;> simp [hk, h2]
    exact quiet_cons (by rw [e]) (by rw [e]; exact quiet_pass l b (fun x hx => h x (List.mem_cons_of_mem _ hx)) h1 h2)
theorem quiet_front {l : List Tok} (h : Front l) : ∀ b : BF, b.started = false → b.indecorator = false → b.singleline = false → ∃ p r, Quiet b l { b with passline := p, last := r } := by
  induction h with
  | none => intro b _ _ _; exact ⟨b.passline, b.last, quiet_nil b⟩
  | deco a l n r ha hl hn _ ih =>
    intro b h1 h2 hs
    have e : eat b a = ({ b with indecorator := true, passline := true }, false) := by
      have : cs "@" ≠ cs "async" := by decide
      simp [eat, h1, h2, ha.1, ha.2, this]
    have q := quiet_pass l { b with indecorator := true, passline := true } hl (.inr rfl) rfl
    · have en : eat { b with indecorator := true, passline := true } n = ({ b with passline := false, last := n.row }, false) := by simp [eat, h1, h2, hn, hs]
      obtain ⟨p, r', q'⟩ := ih { b with passline := false, last := n.row } h1 h2 hs
      exact ⟨p, r', quiet_cons (by rw [e]) (by rw [e]; exact quiet_app q (quiet_cons (by rw [en]) (by rw [en]; exact q')))⟩
  | gap t r ht _ ih =>
    intro b h1 h2 hs
    have e : eat b t = ({ b with passline := true }, false) := by rcases ht with ht | ht | ht <;> simp [eat, h1, h2, ht]
    obtain ⟨p, r', q'⟩ := ih { b with passline := true } h1 h2 hs
    exact ⟨p, r', quiet_cons (by rw [e]) (by rw [e]; exact q')⟩
/-- The state after the line of `def` or `class`, and after the blank lines and comments below it. -/
theorem quiet_head {fr l f : List Tok} {k n : Tok} (hf : Front fr) (hk : k.kind = .other ∧ (k.text = cs "def" ∨ k.text = cs "class")) (hl : Plain_ l) (hn : n.kind = .newline) (hg : Filler f) :
    Quiet {} (fr ++ k :: (l ++ n :: f)) { started := true, last := n.row } := by
  obtain ⟨p, r, q⟩ := quiet_front hf {} rfl rfl rfl
  have a1 : cs "def" ≠ cs "async" := by decide
  have a2 : cs "class" ≠ cs "async" := by decide
  have a3 : cs "def" ≠ cs "@" := by decide
  have a4 : cs "class" ≠ cs "@" := by decide
  have ek : eat { passline := p, last := r } k = ({ passline := true, last := r, started := true }, false) := by
    rcases hk with ⟨h1, h2 | h2⟩ <;> simp [eat, h1, h2, a1, a2, a3, a4]
  have en : eat { passline := true, last := r, started := true } n = ({ started := true, last := n.row }, false) := by simp [eat, hn]
  have ef : ∀ f : List Tok, Filler f → Quiet { started := true, last := n.row } f { started := true, last := n.row } := fun f => by
    induction f with
    | nil => intro _; exact quiet_nil _
    | cons t f ih =>
      intro h
      have e : eat { started := true, last := n.row } t = ({ started := true, last := n.row }, false) := by rcases h t (by simp) with h | h <;> simp [eat, h]
      exact quiet_cons (by rw [e]) (by rw [e]; exact ih fun x hx => h x (List.mem_cons_of_mem _ hx))
  exact quiet_app q (quiet_cons (by rw [ek]) (by rw [ek]; exact quiet_app (quiet_pass l _ hl (.inl rfl) rfl) (quiet_cons (by rw [en]) (by rw [en]; exact ef f hg))))
/-- A definition with an indented body: the lines up to the last line of code of the body, or the last comment behind it that is indented like the body. -/
theorem getblock_def (L : List PStr) (e : End) {fr l f s rest : List Tok} {k n i d : Tok} (hf : Front fr) (hk : k.kind = .other ∧ (k.text = cs "def" ∨ k.text = cs "class")) (hl : Plain_ l) (hn : n.kind = .newline) (hg : Filler f)
    (hi : i.kind = .indent) (hs : Body s) (hd : d.kind = .dedent) : getblock L (fr ++ k :: (l ++ n :: f) ++ i :: (s ++ d :: rest)) e = .ok (L.take (lastRow i.ecol s n.row)) := by
  unfold getblock
  rw [quiet_loop (quiet_head hf hk hl hn hg)]
  have ei : eat { started := true, last := n.row } i = ({ started := true, last := n.row, body := some i.ecol, indent := 1, passline := true }, false) := by simp [eat, hi]
  have q := quiet_body (c := i.ecol) hs { started := true, last := n.row, body := some i.ecol, indent := 1, passline := true } ⟨rfl, rfl, rfl, rfl, Int.le_refl _⟩
  conv => lhs; unfold blockLoop
  rw [ei]
  simp only [Bool.false_eq_true, if_false]
  rw [quiet_loop q]
  unfold blockLoop
  simp [eat, hd]
/-- A definition on one line, when code follows, or a DEDENT, or the end: the lines up to its NEWLINE. -/
theorem getblock_line (L : List PStr) (e : End) {fr l f rest : List Tok} {k n : Tok} (hf : Front fr) (hk : k.kind = .other ∧ (k.text = cs "def" ∨ k.text = cs "class")) (hl : Plain_ l) (hn : n.kind = .newline) (hg : Filler f)
    (hr : (∃ t r, rest = t :: r ∧ (t.kind = .other ∨ t.kind = .dedent)) ∨ rest = [] ∧ (e = .done ∨ e = .indentation)) : getblock L (fr ++ k :: (l ++ n :: f) ++ rest) e = .ok (L.take n.row) := by
  unfold getblock
  rw [quiet_loop (quiet_head hf hk hl hn hg)]
  rcases hr with ⟨t, r, rfl, h | h⟩ | ⟨rfl, rfl | rfl⟩
  · unfold blockLoop; simp [eat, h]
  · unfold blockLoop; simp [eat, h]
  · rfl
  · rfl
/-- Everything else, such as a line with a lambda: the lines up to the first NEWLINE. -/
theorem getblock_other (L : List PStr) (e : End) {fr l rest : List Tok} {k n : Tok} (hf : Front fr) (hk : k.kind = .other ∧ k.text ≠ cs "def" ∧ k.text ≠ cs "class" ∧ k.text ≠ cs "async" ∧ k.text ≠ cs "@") (hl : Plain_ l) (hn : n.kind = .newline) :
    getblock L (fr ++ k :: (l ++ n :: rest)) e = .ok (L.take n.row) := by
  obtain ⟨p, r, q⟩ := quiet_front hf {} rfl rfl rfl
  have ek : eat { passline := p, last := r } k = ({ passline := true, last := r, started := true, singleline := true }, false) := by simp [eat, hk]
  unfold getblock
  rw [quiet_loop q]
  conv => lhs; unfold blockLoop
  rw [ek]
  simp only [Bool.false_eq_true, if_false]
  rw [quiet_loop (quiet_pass l _ hl (.inl rfl) rfl)]
  unfold blockLoop
  simp [eat, hn]
end PyLean.CoreLibs.InspectMod
