import PyLean.TextLibs.Rt.AddrRead3
import PyLean.TextLibs.Rt.AddrTotal

/-! The laws of the methods of `AddrlistClass`: what each one gives, what it leaves and which comments it finds, for every place in every text. -/

namespace PyLean.TextLibs.Rt.Adr

open PyLean PyLean.JsonMod PyLean.JsonMod.Any PyLean.TextLibs.Gp PyLean.TextLibs.Ck PyLean.TextLibs.Em
open PyLean.JsonMod.DecObj (JM Exn Out Then raise lift bind_run pure_run raise_run ite_run)

/-- A parser with a field that a `str` can hold, a position in it or behind it, and a list of comments; `F` passes of a loop and `n` open calls are enough. -/
structure Fits (F n : Nat) (s : Ps) : Prop where
  small : (s.field.length : Int) ≤ ssizeMax
  passes : 2 * s.field.length + 2 ≤ F
  calls : 20 * s.field.length + 6 ≤ n
  low : 0 ≤ s.pos
  live : s.cl < s.heap.length
/-- `self.commentlist` -/
def comments (s : Ps) : List V := s.heap.getD s.cl []
/-- The call gives `v`, the text `r` is then left to read, and the comments `k` are behind the ones that were there. -/
def Leaves (s : Ps) (o : Out Ps V V) (v : V) (r : PStr) (k : List PStr) : Prop :=
  ∃ s', o = (.ok v, s') ∧ s'.field = s.field ∧ rest s' = r ∧ comments s' = comments s ++ strs k
/-- A method: passes, depth, arguments -/
abbrev Meth := Nat → Nat → List V → JM Ps V V
def real (name : String) : Meth := fun F n a => methods F (adW F n) name a

/-- `getatom(e)`, and `getatom()` with the characters of `atomends`: the characters up to the first one of `e`, or up to the end. -/
def AtomLaw (f : Meth) : Prop := ∀ F n s, Fits F n s → ∀ a r,
  (∀ e, rest s = a ++ r → (∀ c ∈ a, c ∉ e) → Stops e r → Leaves s (f F n [.str e] s) (.str a) r []) ∧
  (rest s = a ++ r → (∀ c ∈ a, c ∉ cs "()<>@,:;.\"[] \t\r\n") → Stops (cs "()<>@,:;.\"[] \t\r\n") r → Leaves s (f F n [] s) (.str a) r [])
def AtomReal : Prop := AtomLaw (real "getatom")

/-- `getdelimited(b, e, n)` where a character `b` stands: the value of the fragment behind it; where another one stands: the empty text, and nothing is read. -/
def DelimLaw (f : Meth) : Prop := ∀ F n s, Fits F n s → ∀ (b : Nat) (e : PStr) (nest : Bool) (c : Nat) (t : PStr), rest s = c :: t →
  (∀ v r, c = b → Frag e nest t v r → Leaves s (f F n [.str [b], .str e, .bool nest] s) (.str v) r []) ∧
  (c ≠ b → Leaves s (f F n [.str [b], .str e, .bool nest] s) (.str []) (rest s) [])
def DelimReal : Prop := DelimLaw (real "getdelimited") ∧ ∀ (e : PStr) (nest : Bool) (t : PStr), 92 ∉ e → 40 ∉ e → ∃ v r, Frag e nest t v r

/-- `getquote()` where a quote stands: the text up to the next quote (or CR, or the end) without the backslashes that quote. So it gives `w` back for each `w` without a CR that
is written in quotes with a backslash before each quote and backslash of it. Elsewhere the empty text. -/
def QuoteLaw (f : Meth) : Prop := ∀ F n s, Fits F n s →
  (∀ t v r, rest s = 34 :: t → Quoted t v r → Leaves s (f F n [] s) (.str v) r []) ∧
  (∀ w r, 13 ∉ w → rest s = 34 :: (escT2 w ++ 34 :: r) → Leaves s (f F n [] s) (.str w) r []) ∧
  (∀ c t, rest s = c :: t → c ≠ 34 → Leaves s (f F n [] s) (.str []) (rest s) [])
def QuoteReal : Prop := QuoteLaw (real "getquote") ∧ ∀ t, ∃ v r, Quoted t v r

/-- A comment and what is in it: characters, quoted characters, and comments, each written in parentheses. -/
inductive Note where
  | nil
  | char (c : Nat) (l : Note)
  | quoted (c : Nat) (l : Note)
  | note (m l : Note)
def Note.text : Note → PStr
  | .nil => [41]
  | .char c l => c :: l.text
  | .quoted c l => 92 :: c :: l.text
  | .note m l => 40 :: (m.text ++ l.text)
def Note.value : Note → PStr
  | .nil => []
  | .char c l => c :: l.value
  | .quoted c l => c :: l.value
  | .note m l => m.value ++ l.value
def Note.plain : Note → Prop
  | .nil => True
  | .char c l => c ∉ cs "()\\\r" ∧ l.plain
  | .quoted _ l => l.plain
  | .note m l => m.plain ∧ l.plain
/-- `getcomment()` where a parenthesis opens: the text up to the one that closes it (or a CR, or the end), without the parentheses of the comments in it and without the backslashes
that quote. So a comment that is written from a tree of comments gives the characters of the tree. Elsewhere the empty text. -/
def CommentLaw (f : Meth) : Prop := ∀ F n s, Fits F n s →
  (∀ t v r, rest s = 40 :: t → Paren t v r → Leaves s (f F n [] s) (.str v) r []) ∧
  (∀ (m : Note) r, m.plain → rest s = 40 :: (m.text ++ r) → Leaves s (f F n [] s) (.str m.value) r []) ∧
  (∀ c t, rest s = c :: t → c ≠ 40 → Leaves s (f F n [] s) (.str []) (rest s) [])
def CommentReal : Prop := CommentLaw (real "getcomment") ∧ ∀ t, ∃ v r, Paren t v r

/-- `getdomainliteral()` where a bracket opens: the text up to the next `]` (or CR, or the end) without the backslashes that quote, in brackets; an open parenthesis is an ordinary
character. Elsewhere `[]`, and nothing is read. -/
def LiteralLaw (f : Meth) : Prop := ∀ F n s, Fits F n s →
  (∀ t v r, rest s = 91 :: t → Literal t v r → Leaves s (f F n [] s) (.str ([91] ++ v ++ [93])) r []) ∧
  (∀ w r, (∀ c ∈ w, c ∉ cs "\\]\r") → rest s = 91 :: (w ++ 93 :: r) → Leaves s (f F n [] s) (.str ([91] ++ w ++ [93])) r []) ∧
  (∀ c t, rest s = c :: t → c ≠ 91 → Leaves s (f F n [] s) (.str (cs "[]")) (rest s) [])
def LiteralReal : Prop := LiteralLaw (real "getdomainliteral") ∧ ∀ t, ∃ v r, Literal t v r

def NextLaw (f : Meth) : Prop := ∀ F n s, Fits F n s → ∀ b k r, Skip (rest s) b k r → Leaves s (f F n [] s) (.str b) r k
def NextReal : Prop := NextLaw (real "gotonext") ∧ ∀ t, ∃ b k r, Skip t b k r
def PhraseLaw (f : Meth) : Prop := ∀ F n s, Fits F n s → ∀ l k r, Words (rest s) l k r → Leaves s (f F n [] s) (.list (.chain (strs l))) r k
def PhraseReal : Prop := PhraseLaw (real "getphraselist") ∧ ∀ t, ∃ l k r, Words t l k r
/-- The domain; nothing if an `@` stands behind it. -/
def DomainLaw (f : Meth) : Prop := ∀ F n s, Fits F n s → ∀ d k r, Domain (rest s) d k r → Leaves s (f F n [] s) (.str (if r.head? = some 64 then [] else d)) r k
def DomainReal : Prop := DomainLaw (real "getdomain") ∧ ∀ t, ∃ d k r, Domain t d k r
def SpecLaw (f : Meth) : Prop := ∀ F n s, Fits F n s → ∀ a k r, Spec (rest s) a k r → Leaves s (f F n [] s) (.str a) r k
def SpecReal : Prop := SpecLaw (real "getaddrspec") ∧ ∀ t, Tame t → ∃ a k r, Spec t a k r
/-- `getrouteaddr()` at a `<`; elsewhere None, and nothing is read. -/
def RouteLaw (f : Meth) : Prop := ∀ F n s, Fits F n s →
  (∀ t b k u a k2 r, rest s = 60 :: t → Skip t b k u → Route u a k2 r → Leaves s (f F n [] s) (.str a) r (k ++ k2)) ∧
  (∀ c t, rest s = c :: t → c ≠ 60 → Leaves s (f F n [] s) .none (rest s) [])
def RouteReal : Prop := RouteLaw (real "getrouteaddr") ∧ ∀ t, Tame t → ∃ a k r, Route t a k r
/-- `getaddress()`: the list of pairs, and what is left; the list of comments is a new one. -/
def AddressLaw (f : Meth) : Prop := ∀ F n s, Fits F n s → ∀ m r, Addr (rest s) m r → ∃ s', f F n [] s = (.ok (.list (.chain (pairs m))), s') ∧ s'.field = s.field ∧ rest s' = r
def AddressReal : Prop := AddressLaw (real "getaddress") ∧ ∀ t, Tame t → ∃ m r, Addr t m r
/-- `getaddrlist()`: the pairs of the list, up to the end of the text. -/
def ListLaw (f : Meth) : Prop := ∀ F n s, Fits F n s → ∀ m, Listed (rest s) m → ∃ s', f F n [] s = (.ok (.list (.chain (pairs m))), s') ∧ s'.field = s.field ∧ rest s' = []
def ListReal : Prop := ListLaw (real "getaddrlist") ∧ ∀ t, Tame t → ∃ m, Listed t m

/-! ### Proofs -/

theorem Fits.ok {F n s} (h : Fits F n s) : Ok F s := ⟨h.small, h.passes, h.low⟩
theorem Fits.enough {F n s} (h : Fits F n s) : 20 * (rest s).length + 6 ≤ n := by
  have := h.calls; have : (rest s).length ≤ s.field.length := by { unfold rest; rw [List.length_drop]; omega }
  omega
theorem leaves_to {F : Nat} {s : Ps} {m : JM Ps V V} {v : V} {r : PStr} (h : Runs m s fun x s' => x = v ∧ To F s s' r) : Leaves s (m s) v r [] := by
  obtain ⟨x, s', e, rfl, t⟩ := h
  exact ⟨s', e, t.field, t.left, by unfold comments; rw [t.cl, t.heap]; simp [strs]⟩
theorem leaves_got {F : Nat} {s : Ps} {m : JM Ps V V} {v : V} {r : PStr} {k : List PStr} (h : Runs m s fun x s' => x = v ∧ Got F s s' r k) : Leaves s (m s) v r k := by
  obtain ⟨x, s', e, rfl, t⟩ := h
  exact ⟨s', e, t.field, t.left, t.com⟩
theorem below_eq (F n : Nat) (name : String) (a : List V) : below F (n + 1) name a = real name F n a := rfl
theorem Fits.val {F n s} (_ : Fits F n s) : Val F (below F (n + 1)) (n + 1) := vals F (n + 1)

theorem atomReal_proven : AtomReal := fun F n s h a r =>
  ⟨fun e er hf st => leaves_to (h.val.atom1 s e a r h.ok er hf st (by have := h.enough; omega)), fun er hf st => leaves_to (h.val.atom0 s a r h.ok er hf st (by have := h.enough; omega))⟩

theorem no_delim {F n : Nat} {s : Ps} (h : Fits F n s) {b c : Nat} {e t : PStr} {nest : Bool} (er : rest s = c :: t) (hc : c ≠ b) :
    real "getdelimited" F n [.str [b], .str e, .bool nest] s = (.ok (.str []), s) := by
  have m := more_of h.ok er
  show getdelimitedP F (adW F n) (me, .str [b], .str e, .bool nest) s = _
  rw [adW_eq]
  unfold getdelimitedP
  dsimp only
  rw [bind_run, p_cur _ s h.ok m]
  dsimp only
  rw [bind_run, p_ne, rest_ch er]
  simp [hc]; rfl
theorem stays (s : Ps) (v : V) : Leaves s (.ok v, s) v (rest s) [] := ⟨s, rfl, rfl, rfl, by simp [strs]⟩

theorem delimReal_proven : DelimReal := by
  refine ⟨fun F n s h b e nest c t er => ⟨fun v r hc f => ?_, fun hc => ?_⟩, fun e nest t h1 h2 => frag_total _ e nest t h1 h2 (Nat.le_refl _)⟩
  · subst hc
    exact leaves_to (h.val.delim s c e nest t v r h.ok er f (by have := h.enough; rw [er, List.length_cons] at this; omega))
  · rw [show real "getdelimited" F n _ s = _ from no_delim h er hc]; exact stays s _
/-- The method one call deeper -/
theorem deeper {F n : Nat} {s : Ps} (h : Fits F n s) {b c : Nat} {e t : PStr} {nest : Bool} (er : rest s = c :: t) (hc : c ≠ b) :
    (adW F n).op (.meth "getdelimited") [me, .str [b], .str e, .bool nest] s = (.ok (.str []), s) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := h.calls; omega⟩
  have m := more_of h.ok er
  show getdelimitedP F (adW F k) (me, .str [b], .str e, .bool nest) s = _
  rw [adW_eq]
  unfold getdelimitedP
  dsimp only
  rw [bind_run, p_cur _ s h.ok m]
  dsimp only
  rw [bind_run, p_ne, rest_ch er]
  simp [hc]; rfl

theorem quoted_esc (r : PStr) : ∀ w : PStr, 13 ∉ w → Quoted (escT2 w ++ 34 :: r) w r
  | [], _ => .close (by decide)
  | c :: w, h => by
    have ih := quoted_esc r w fun m => h (List.mem_cons_of_mem _ m)
    have h13 : c ≠ 13 := fun e => h (by simp [e])
    by_cases q : c = 92 ∨ c = 34
    · rw [show escT2 (c :: w) = 92 :: c :: escT2 w by simp [escT2, q]]
      exact .pair (by decide) ih
    · rw [show escT2 (c :: w) = c :: escT2 w by simp [escT2, q]]
      rw [not_or] at q
      exact .char (by rw [show cs "\"\r" = [34, 13] by decide]; simp [q.2, h13]) q.1 (by simp) ih
theorem quoteReal_proven : QuoteReal := by
  have key : ∀ F n s, Fits F n s → ∀ t v r, rest s = 34 :: t → Quoted t v r → Leaves s (real "getquote" F n [] s) (.str v) r [] := fun F n s h t v r er f =>
    leaves_to (h.val.quote_ s t v r h.ok er f (by have := h.enough; rw [er, List.length_cons] at this; omega))
  refine ⟨fun F n s h => ⟨key F n s h, fun w r hw er => key F n s h _ w r er (quoted_esc r w hw), fun c t er hc => ?_⟩, quoted_total⟩
  have : real "getquote" F n [] s = (.ok (.str []), s) := by
    have d := deeper (e := cs "\"\r") (nest := false) h er hc
    rw [adW_eq] at d
    show methods F (adW F n) "getquote" [] s = _
    rw [adW_eq]; exact d
  rw [this]; exact stays s _

theorem paren_note : ∀ (m : Note) (r : PStr), m.plain → Paren (m.text ++ r) m.value r
  | .nil, r, _ => .close (by decide)
  | .char c l, r, h => by
    have e : cs "()\\\r" = [40, 41, 92, 13] := by decide
    have h1 := h.1; rw [e] at h1
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h1
    exact .char (by rw [show cs ")\r" = [41, 13] by decide]; simp [h1]) h1.2.2.1 (fun _ => h1.1) (paren_note l r h.2)
  | .quoted c l, r, h => .pair (by decide) (paren_note l r h)
  | .note m l, r, h => by
    have : (Note.note m l).text ++ r = 40 :: (m.text ++ (l.text ++ r)) := by simp [Note.text]
    rw [this]
    exact .inner (by decide) (paren_note m _ h.1) (paren_note l r h.2)
theorem commentReal_proven : CommentReal := by
  have key : ∀ F n s, Fits F n s → ∀ t v r, rest s = 40 :: t → Paren t v r → Leaves s (real "getcomment" F n [] s) (.str v) r [] := fun F n s h t v r er f =>
    leaves_to (h.val.comment s t v r h.ok er f (by have := h.enough; rw [er, List.length_cons] at this; omega))
  refine ⟨fun F n s h => ⟨key F n s h, fun m r hm er => key F n s h _ _ r er (paren_note m r hm), fun c t er hc => ?_⟩, paren_total⟩
  have : real "getcomment" F n [] s = (.ok (.str []), s) := by
    have d := deeper (e := cs ")\r") (nest := true) h er hc
    rw [adW_eq] at d
    show methods F (adW F n) "getcomment" [] s = _
    rw [adW_eq]; exact d
  rw [this]; exact stays s _

theorem literal_plain (r : PStr) : ∀ w : PStr, (∀ c ∈ w, c ∉ cs "\\]\r") → Literal (w ++ 93 :: r) w r
  | [], _ => .close (by decide)
  | c :: w, h => by
    have h1 := h c (by simp)
    rw [show cs "\\]\r" = [92, 93, 13] by decide] at h1
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h1
    exact .char (by rw [show cs "]\r" = [93, 13] by decide]; simp [h1]) h1.1 (by simp) (literal_plain r w fun x m => h x (List.mem_cons_of_mem _ m))
theorem literalReal_proven : LiteralReal := by
  have key : ∀ F n s, Fits F n s → ∀ t v r, rest s = 91 :: t → Literal t v r → Leaves s (real "getdomainliteral" F n [] s) (.str ([91] ++ v ++ [93])) r [] := fun F n s h t v r er f =>
    leaves_to (h.val.literal s t v r h.ok er f (by have := h.enough; rw [er, List.length_cons] at this; omega))
  refine ⟨fun F n s h => ⟨key F n s h, fun w r hw er => key F n s h _ _ r er (literal_plain r w hw), fun c t er hc => ?_⟩, literal_total⟩
  have : real "getdomainliteral" F n [] s = (.ok (.str (cs "[]")), s) := by
    show getdomainliteralP (adW F n) me s = _
    have d := deeper (e := cs "]\r") (nest := false) h er hc
    rw [adW_eq] at d ⊢
    unfold getdomainliteralP
    rw [bind_run, show (adAt (below F n)).op (.meth "getdelimited") [me, (adAt (below F n)).str (cs "["), (adAt (below F n)).str (cs "]\r"), (adAt (below F n)).bool false] s = _ from d]
    rfl
  rw [this]; exact stays s _

theorem nextReal_proven : NextReal := ⟨fun _ _ s h b k r d => leaves_got (h.val.next s b k r h.ok h.live d (by have := h.enough; omega)), skip_total⟩
theorem phraseReal_proven : PhraseReal := ⟨fun _ _ s h l k r d => leaves_got (h.val.phrase s l k r h.ok h.live d (by have := h.enough; omega)), words_total⟩
theorem domainReal_proven : DomainReal := ⟨fun _ _ s h l k r d => leaves_got (h.val.domain s l k r h.ok h.live d (by have := h.enough; omega)), domain_total⟩
theorem specReal_proven : SpecReal := ⟨fun _ _ s h l k r d => leaves_got (h.val.spec s l k r h.ok h.live d (by have := h.enough; omega)), fun t q => let ⟨a, k, r, S, _⟩ := spec_n t q; ⟨a, k, r, S⟩⟩
theorem routeReal_proven : RouteReal := by
  refine ⟨fun F n s h => ⟨fun t b k u a k2 r er d R => leaves_got (h.val.route s t b k u a k2 r h.ok h.live er d R (by have := h.enough; omega)), fun c t er hc => ?_⟩, fun t q => route_n _ t q (Nat.le_refl _)⟩
  have : real "getrouteaddr" F n [] s = (.ok .none, s) := by
    have m := more_of h.ok er
    show getrouteaddrP F (adW F n) me s = _
    rw [adW_eq]
    unfold getrouteaddrP
    rw [bind_run, p_cur _ s h.ok m]
    dsimp only
    rw [bind_run, show cmpB (adAt (below F n)) "!=" (.str [ch s]) ((adAt (below F n)).str (cs "<")) s = _ from p_ne _ s _ _, rest_ch er, show cs "<" = [60] by decide]
    simp [hc]; rfl
  rw [this]; exact stays s _
theorem addressReal_proven : AddressReal := by
  refine ⟨fun F n s h m r A => ?_, addr_total⟩
  obtain ⟨x, s', e, rfl, f⟩ := h.val.address s m r h.ok A (by have := h.enough; omega)
  exact ⟨s', e, f.field, f.left⟩
theorem listReal_proven : ListReal := by
  refine ⟨fun F n s h m L => ?_, listed_total⟩
  have hF := h.passes
  have hl : (rest s).length ≤ s.field.length := by unfold rest; rw [List.length_drop]; omega
  obtain ⟨x, s', e, rfl, f, l⟩ := v_list (F := F) (n := n) F L s [] h.ok rfl (by omega) h.enough
  refine ⟨s', ?_, f, l⟩
  show getaddrlistP F (adW F n) me s = _
  unfold getaddrlistP
  rw [bind_run, show whileX (listPass (adW F n) F me) F [] s = _ from e]
  rw [adW_eq]; rfl
end PyLean.TextLibs.Rt.Adr
