import PyLean.CoreLibs.ConfigMod.InterpLaws

/-! `before_set` of the interpolations, and the bodies that are constant or give one attribute. -/

namespace PyLean.CoreLibs.ConfigMod

open PyLean PyLean.CoreLibs.Cli
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-- `v.replace('cc', '')`, from the left: a pair is left out, a single `c` stays. -/
inductive Unpaired (c : Nat) : PStr → PStr → Prop
  | free (v : PStr) : c ∉ v → Unpaired c v v
  | pair (a t u : PStr) : c ∉ a → Unpaired c t u → Unpaired c (a ++ c :: c :: t) (a ++ u)
  | single (a t u : PStr) : c ∉ a → t.head? ≠ some c → Unpaired c t u → Unpaired c (a ++ c :: t) (a ++ c :: u)
theorem drop_free (c : Nat) : ∀ (a t : PStr), c ∉ a → dropPairs c (a ++ t) = a ++ dropPairs c t
  | [], _, _ => rfl
  | x :: a, t, h => by
    have h1 : x ≠ c := fun e => h (by simp [e])
    rw [List.cons_append, drop_cons c x h1, drop_free c a t fun m => h (by simp [m])]; rfl
theorem unpaired_law (c : Nat) (v u : PStr) : Unpaired c v u ↔ u = dropPairs c v := by
  constructor
  · intro h
    induction h with
    | free v h => have := drop_free c v [] h; simpa [dropPairs] using this.symm
    | pair a t u h _ ih => rw [drop_free c _ _ h, dropPairs, if_pos ⟨rfl, rfl⟩, ← ih]
    | single a t u h g _ ih =>
      rw [drop_free c _ _ h]
      cases t with
      | nil => rw [ih]; rfl
      | cons y t => rw [dropPairs, if_neg (fun e => g (by simp [e.2])), ← ih]
  · rintro rfl
    have : ∀ (n : Nat) (v : PStr), v.length ≤ n → Unpaired c v (dropPairs c v) := by
      intro n
      induction n with
      | zero => intro v h; have : v = [] := List.length_eq_zero_iff.1 (by omega); subst this; exact .free [] (by simp)
      | succ n ih =>
        intro v h
        rcases split_at c v with g | ⟨a, t, rfl, g⟩
        · have := drop_free c v [] g
          rw [List.append_nil] at this; rw [this]; simp only [dropPairs, List.append_nil]; exact .free v g
        · rw [drop_free c _ _ g]
          simp only [List.length_append, List.length_cons] at h
          cases t with
          | nil => exact .single a [] [] g (by simp) (.free [] (by simp))
          | cons y t =>
            by_cases e : y = c
            · subst e; rw [dropPairs, if_pos ⟨rfl, rfl⟩]; exact .pair a t _ g (ih t (by simp at h; omega))
            · rw [dropPairs, if_neg (fun h => e h.2)]; exact .single a (y :: t) _ g (by simpa using e) (ih _ (by simp at h ⊢; omega))
    exact this _ v (Nat.le_refl _)

/-- `o`, a name with one character or more and none of them `c`, and `c z`. -/
def IsKey (o z : PStr) (c : Nat) (key : PStr) : Prop := ∃ name, name ≠ [] ∧ c ∉ name ∧ key = o ++ name ++ c :: z
/-- Every key is left out, the first one first; the search goes on behind it. -/
inductive Unkeyed (o z : PStr) (c : Nat) : PStr → PStr → Prop
  | none (t : PStr) : (∀ a key r, IsKey o z c key → t ≠ a ++ key ++ r) → Unkeyed o z c t t
  | one (a key r u : PStr) : IsKey o z c key → (∀ a1 a2 key' r', a = a1 ++ a2 → a2 ≠ [] → IsKey o z c key' → a2 ++ key ++ r ≠ key' ++ r') → Unkeyed o z c r u →
      Unkeyed o z c (a ++ key ++ r) (a ++ u)
def keyRx (o z : PStr) (c : Nat) : Rx := .seq (lit o) (.seq (.grp "1" (plus (.sat fun x => x != c))) (lit (c :: z)))
theorem key_at (o z : PStr) (c p : Nat) (b : Bool) (s : PStr) (e : Pos) :
    (keyRx o z c).m ⟨p, s, []⟩ (fun e => if b ∧ e.pos = p then none else some e) = some e ↔
      ∃ name t, e = ⟨p + (o ++ name ++ c :: z).length, t, [("1", name)]⟩ ∧ name ≠ [] ∧ c ∉ name ∧ s = o ++ name ++ c :: z ++ t := by
  have body : ∀ u : PStr, (Rx.seq (.grp "1" (plus (.sat fun x => x != c))) (lit (c :: z))).m ⟨p + o.length, u, []⟩ (fun e => if b ∧ e.pos = p then none else some e) = some e ↔
      ∃ name t, e = ⟨p + (o ++ name ++ c :: z).length, t, [("1", name)]⟩ ∧ name ≠ [] ∧ c ∉ name ∧ u = name ++ c :: z ++ t := by
    intro u
    rw [seq_m, grp_m, plus_sat]
    dsimp only
    constructor
    · intro e
      split at e
      · next pos =>
        obtain ⟨i, h1, h2, _⟩ := downFrom_some _ _ _ e
        have hi : i + 1 ≤ (u.takeWhile fun x => x != c).length := by omega
        have hl : i + 1 ≤ u.length := Nat.le_trans hi (List.takeWhile_prefix _).length_le
        rw [lit_m] at h2
        split at h2
        · next w =>
          obtain ⟨r, hr⟩ := List.isPrefixOf_iff_prefix.1 w
          split at h2
          · cases h2
          · simp only [adv, Option.some.injEq, Nat.add_sub_cancel_left] at h2 hr
            refine ⟨u.take (i + 1), r, ?_, ?_, take_free c u _ hi, ?_⟩
            · rw [← h2, ← hr]; simp [List.length_take, Nat.min_eq_left hl]; omega
            · intro e; have := congrArg List.length e; rw [List.length_take, List.length_nil] at this; omega
            · rw [List.append_assoc, hr, List.take_append_drop]
        · cases h2
      · cases e
    · rintro ⟨name, t, rfl, h1, h2, rfl⟩
      rw [List.append_assoc, List.cons_append, take_span c name _ h2]
      cases name with
      | nil => exact absurd rfl h1
      | cons a n =>
        have : (a != c) = true := by simp; intro e; exact h2 (by simp [e])
        rw [if_pos (by simp)]
        refine downFrom_top _ _ _ ?_
        have e : List.length (a :: n) - 1 + 1 = (a :: n).length := by simp
        rw [e]
        simp only [adv, Nat.add_sub_cancel_left, List.take_left, List.drop_left]
        rw [← List.cons_append, lit_app]
        rw [if_neg (by simp; intro _; omega)]
        simp; omega
  unfold keyRx
  rw [seq_m, lit_m]
  split
  · next w =>
    obtain ⟨u, rfl⟩ := List.isPrefixOf_iff_prefix.1 w
    simp only [adv, List.drop_left]
    rw [body u]
    simp only [List.append_assoc, List.append_cancel_left_eq]
  · next w =>
    constructor
    · intro e; cases e
    · rintro ⟨name, t, _, _, _, rfl⟩
      exact absurd (List.isPrefixOf_iff_prefix.2 ⟨name ++ (c :: z ++ t), by simp only [List.append_assoc]⟩) w
theorem key_search (o z : PStr) (c : Nat) : ∀ (s : PStr) (b : Bool) (p : Nat), match (keyRx o z c).search b ⟨p, s, []⟩ with
    | none => ∀ a key r, IsKey o z c key → s ≠ a ++ key ++ r
    | some (a, e) => ∃ key, IsKey o z c key ∧ s = a ++ key ++ e.rest ∧ (∀ a1 a2 key' r', a = a1 ++ a2 → a2 ≠ [] → IsKey o z c key' → a2 ++ key ++ e.rest ≠ key' ++ r') := by
  intro s
  induction s with
  | nil =>
    intro b p
    rw [Rx.search]
    cases h : (keyRx o z c).m ⟨p, [], []⟩ (fun e => if b ∧ e.pos = p then none else some e) with
    | some e => obtain ⟨name, t, _, _, _, h⟩ := (key_at ..).1 h; simp at h
    | none => rintro a key r ⟨name, _, _, rfl⟩ h; simp at h
  | cons x s ih =>
    intro b p
    rw [Rx.search]
    cases h : (keyRx o z c).m ⟨p, x :: s, []⟩ (fun e => if b ∧ e.pos = p then none else some e) with
    | some e =>
      obtain ⟨name, t, rfl, h1, h2, h3⟩ := (key_at ..).1 h
      refine ⟨_, ⟨name, h1, h2, rfl⟩, h3, ?_⟩
      intro a1 a2 _ _ e ne; exact absurd (List.append_eq_nil_iff.1 e.symm).2 ne
    | none =>
      have no : ∀ key r, IsKey o z c key → x :: s ≠ key ++ r := by
        rintro key r ⟨name, h1, h2, rfl⟩ g
        rw [(key_at o z c p b (x :: s) _).2 ⟨name, r, rfl, h1, h2, g⟩] at h; cases h
      dsimp only
      have := ih false (p + 1)
      cases h : (keyRx o z c).search false ⟨p + 1, s, []⟩ with
      | none =>
        rw [h] at this; dsimp only at this
        rintro (_ | ⟨y, a⟩) key r hk e
        · exact no key r hk e
        · cases e; exact this a key r hk rfl
      | some q =>
        obtain ⟨a, e⟩ := q
        rw [h] at this; dsimp only at this
        obtain ⟨key, k1, k2, k3⟩ := this
        refine ⟨key, k1, by rw [k2]; rfl, ?_⟩
        rintro (_ | ⟨y, a1⟩) a2 key' r' e1 ne hk g
        · cases e1; exact no key' r' hk (by rw [k2]; exact g)
        · cases e1; exact k3 a1 a2 key' r' rfl ne hk g
theorem unkeyed_sub (o z : PStr) (c : Nat) (s : PStr) : Unkeyed o z c s ((keyRx o z c).sub s) := by
  have : ∀ (n : Nat) (s : PStr) (b : Bool) (p : Nat), s.length < n → Unkeyed o z c s ((keyRx o z c).subGo n b ⟨p, s, []⟩) := by
    intro n
    induction n with
    | zero => intro s _ _ h; omega
    | succ n ih =>
      intro s b p h
      have := key_search o z c s b p
      unfold Rx.subGo
      cases g : (keyRx o z c).search b ⟨p, s, []⟩ with
      | none => rw [g] at this; exact .none s this
      | some q =>
        obtain ⟨a, e⟩ := q
        rw [g] at this; dsimp only at this ⊢
        obtain ⟨key, k1, k2, k3⟩ := this
        obtain ⟨name, _, _, k4⟩ := id k1
        have hl : e.rest.length < n := by
          have := congrArg List.length k2; rw [k4] at this; simp at this; omega
        have r := Unkeyed.one a key e.rest _ k1 k3 (ih e.rest (decide (e.pos = p + a.length)) e.pos hl)
        rw [← k2] at r; exact r
  exact this _ s false 0 (by omega)
theorem key_prefix (o z : PStr) (c : Nat) {k k' r r' : PStr} (h : IsKey o z c k) (h' : IsKey o z c k') (e : k ++ r = k' ++ r') : k = k' ∧ r = r' := by
  obtain ⟨n, _, a, rfl⟩ := h
  obtain ⟨n', _, a', rfl⟩ := h'
  simp only [List.append_assoc, List.append_cancel_left_eq, List.cons_append] at e
  have : n = n' := by rw [← take_span c n _ a, e, take_span c n' _ a']
  subst this
  exact ⟨rfl, by simpa using e⟩
theorem unkeyed_law (o z : PStr) (c : Nat) (s u : PStr) : Unkeyed o z c s u ↔ u = (keyRx o z c).sub s := by
  have det : ∀ s u, Unkeyed o z c s u → ∀ u', Unkeyed o z c s u' → u = u' := by
    intro s u h
    induction h with
    | none t h =>
      intro u' h'
      cases h' with
      | none => rfl
      | one a key r u hk _ _ => exact absurd rfl (h a key r hk)
    | one a key r u hk hf _ ih =>
      intro u' h'
      generalize hs : a ++ key ++ r = s at h'
      cases h' with
      | none _ h => exact absurd hs.symm (h a key r hk)
      | one a' key' r' u' hk' hf' h' =>
        have e : a = a' := by
          rw [List.append_assoc, List.append_assoc] at hs
          rcases List.append_eq_append_iff.1 hs with ⟨d, h1, h2⟩ | ⟨d, h1, h2⟩
          · by_cases q : d = []
            · simp [h1, q]
            · exact absurd (by rw [List.append_assoc]; exact h2.symm) (hf' a d key r h1 q hk)
          · by_cases q : d = []
            · simp [h1, q]
            · exact absurd (by rw [List.append_assoc]; exact h2.symm) (hf a' d key' r' h1 q hk')
        subst e
        rw [List.append_assoc, List.append_assoc, List.append_cancel_left_eq] at hs
        obtain ⟨_, rfl⟩ := key_prefix o z c hk hk' hs
        rw [ih u' h']
  exact ⟨fun h => det s u h _ (unkeyed_sub ..), fun h => h ▸ unkeyed_sub ..⟩

section
variable {ω U F I : Type} [DecidableEq U] (W : World ω U F I)
/-- `before_set` for the character `c` and the keys `o name c1 z`: without the pairs of `c` and then without the keys, no `c` may be left. The text of the error
has the place of the first `c` in what is left, not in the value. -/
def CheckIs (c : Nat) (o z : PStr) (c1 : Nat) (v : Obj U) (s : St ω U) (R : Out (Exc U) (St ω U) (Obj U)) : Prop := match v with
  | .str v => ∃ t u, Unpaired c v t ∧ Unkeyed o z c1 t u ∧ (c ∉ u ∧ R = (.ok (.str v), s) ∨
      ∃ a r, u = a ++ c :: r ∧ c ∉ a ∧ R = (.error (excOf "ValueError" (ofStr (cs "invalid interpolation syntax in " ++ UnicodeObj.unicodeRepr v ++ cs " at position " ++ intText a.length))), s))
  | v => R = (.error (attrExc W v "replace"), s)
theorem check_iff (c c1 : Nat) (o z v : PStr) (s : St ω U) (R : Out (Exc U) (St ω U) (Obj U)) : CheckIs W c o z c1 (.str v) s R ↔ R = checkSyntax c (keyRx o z c1) v s := by
  unfold CheckIs checkSyntax
  simp only [unpaired_law, unkeyed_law]
  constructor
  · rintro ⟨_, u, rfl, hu, h⟩
    rw [← hu]; clear hu
    rcases h with ⟨h, rfl⟩ | ⟨a, r, h, g, rfl⟩
    · rw [if_neg h]; rfl
    · subst h; rw [if_pos (by simp), (cut_law c _ a (c :: r)).2 ⟨rfl, g, by simp⟩]; rfl
  · intro h
    refine ⟨_, _, rfl, rfl, ?_⟩
    generalize (keyRx o z c1).sub (dropPairs c v) = u at h ⊢
    split at h
    · next m =>
      rcases split_at c u with g | ⟨a, r, rfl, g⟩
      · exact absurd m g
      · right; refine ⟨a, r, rfl, g, ?_⟩
        rw [(cut_law c _ a (c :: r)).2 ⟨rfl, g, by simp⟩] at h; exact h
    · next m => exact .inl ⟨m, h⟩
end
def BeforeSetRow : Prop := ∀ (ω U F I : Type) [DecidableEq U] (W : World ω U F I) (v : Obj U),
  Exact (CheckIs W 37 (cs "%(") (cs "s") 41 v) (basicSet W v) ∧ Exact (CheckIs W 36 (cs "${") [] 125 v) (extendedSet W v)
theorem beforeSetRow_proven : BeforeSetRow := by
  intro ω U F I _ W v
  cases v with
  | str v => exact ⟨check_iff W 37 41 (cs "%(") (cs "s") v, check_iff W 36 125 (cs "${") [] v⟩
  | _ => exact ⟨fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩

/-! ### Bodies that are constant or give one attribute -/

/-- The attributes of a parser that hold an object, :656-700, and those of a `SectionProxy`, :1305-1306: which object each of them holds. -/
structure ParserRefs (A : Type) where
  dict : A
  sections : A
  defaults : A
  converters : A
  proxies : A
structure ProxyRefs (A : Type) where
  parser : A
  name : A
/-- `RawConfigParser.defaults` and `converters`, :702-703 and 1263-1265: the object itself, no copy. -/
def defaultsOf {A : Type} : XM Empty (ParserRefs A) A := fun p => (.ok p.defaults, p)
def convertersOf {A : Type} : XM Empty (ParserRefs A) A := fun p => (.ok p.converters, p)
/-- `SectionProxy.parser` and `name`, :1344-1352. -/
def proxyParser {A : Type} : XM Empty (ProxyRefs A) A := fun p => (.ok p.parser, p)
def proxyName {A : Type} : XM Empty (ProxyRefs A) A := fun p => (.ok p.name, p)
/-- `Error.__repr__`, :183-184, which is `__str__` too, :186. -/
def errorRepr {U : Type} : XM Empty (Err U) (Obj U) := fun e => (.ok e.message, e)
def ConstRow : Prop := ∀ (ω U F I A : Type) [DecidableEq U] (W : World ω U F I),
  (∀ p : ParserRefs A, defaultsOf p = (.ok p.defaults, p) ∧ convertersOf p = (.ok p.converters, p)) ∧
  (∀ p : ProxyRefs A, proxyParser p = (.ok p.parser, p) ∧ proxyName p = (.ok p.name, p)) ∧
  (∀ e : Err U, errorRepr e = (.ok e.message, e)) ∧
  (∀ s : St ω U, reprM W .unnamed s = (.ok (cs "<UNNAMED_SECTION>"), s)) ∧
  (unnamedDisabledError : Err U) = { cls := .unnamedDisabled, message := .str (cs "Support for UNNAMED_SECTION is disabled."), args := [.str (cs "Support for UNNAMED_SECTION is disabled.")], attrs := [], errors := [] } ∧
  (({} : RS U) = { added := [], cursect := none, sectname := .none, optname := none, lineno := 0, indent := 0, cur := 0, errors := [] }) ∧
  (∀ g g2 i sec opt v map (s : St ω U), s.interp = .plain → beforeGet W g g2 i sec opt v map s = (.ok v, s)) ∧
  (∀ sec opt v (s : St ω U), s.interp = .plain → beforeSet W sec opt v s = (.ok v, s)) ∧
  ∀ sec opt v (s : St ω U), s.interp ≠ .user → beforeRead W sec opt v s = (.ok v, s) ∧ beforeWrite W sec opt v s = (.ok v, s)
theorem constRow_proven : ConstRow := by
  intro ω U F I A _ W
  refine ⟨fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, fun _ => rfl, fun _ => rfl, rfl, rfl, fun g g2 i sec opt v map s h => ?_, fun sec opt v s h => ?_, fun sec opt v s h => ⟨?_, ?_⟩⟩
  all_goals (symm; refine (then_last ..).1 ?_)
  · unfold beforeGet; rw [then_bind, then_peek, h]; dsimp only; rw [then_pure]
  · unfold beforeSet; rw [then_bind, then_peek, h]; dsimp only; rw [then_pure]
  · unfold beforeRead; rw [then_bind, then_peek]
    cases k : s.interp <;> first | exact absurd k h | (dsimp only; rw [then_pure])
  · unfold beforeWrite; rw [then_bind, then_peek]
    cases k : s.interp <;> first | exact absurd k h | (dsimp only; rw [then_pure])
end PyLean.CoreLibs.ConfigMod
