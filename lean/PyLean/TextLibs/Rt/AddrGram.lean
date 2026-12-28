import PyLean.TextLibs.Em.PairAddr

/-!
The grammar of address lists for `AddrlistClass` (Lib/email/_parseaddr.py:215-516), after RFC 2822, section 3.4, with the obsolete forms of section 4.4.
Each relation has the text that is left, the value, the comments on the way, and the text behind. No relation speaks of a position, a loop or a list of
the parser. `Total` in AddrTotal.lean says that every text without exotic white space is read by them.
-/

namespace PyLean.TextLibs.Rt.Adr

open PyLean PyLean.JsonMod PyLean.JsonMod.Any PyLean.TextLibs.Gp PyLean.TextLibs.Ck PyLean.TextLibs.Em

/-- The text behind the opening character of a quoted string, a domain literal or a comment: its value up to the first closing character of `e`, or up to the end of
the text. A backslash makes the next character an ordinary one and is no part of the value. With `nest`, a comment inside gives its own value, without its
parentheses. -/
inductive Frag : PStr → Bool → PStr → PStr → PStr → Prop
  | over {e n} : Frag e n [] [] []
  | close {e n c t} : c ∈ e → Frag e n (c :: t) [] t
  | lone {e n} : 92 ∉ e → Frag e n [92] [] []
  | pair {e n c t v r} : 92 ∉ e → Frag e n t v r → Frag e n (92 :: c :: t) (c :: v) r
  | inner {e t w u v r} : 40 ∉ e → Frag (cs ")\r") true t w u → Frag e true u v r → Frag e true (40 :: t) (w ++ v) r
  | char {e n c t v r} : c ∉ e → c ≠ 92 → (n = true → c ≠ 40) → Frag e n t v r → Frag e n (c :: t) (c :: v) r
abbrev Quoted := Frag (cs "\"\r") false
abbrev Paren := Frag (cs ")\r") true
abbrev Literal := Frag (cs "]\r") false

/-- White space and comments (CFWS): the blanks and tabs, the comments. -/
inductive Skip : PStr → PStr → List PStr → PStr → Prop
  | done {r} : (∀ c u, r = c :: u → c ∉ blankT) → Skip r [] [] r
  | blank {c t b k r} : c ∈ cs " \t" → Skip t b k r → Skip (c :: t) (c :: b) k r
  | line {c t b k r} : c ∈ cs "\n\r" → Skip t b k r → Skip (c :: t) b k r
  | comment {t w u b k r} : Paren t w u → Skip u b k r → Skip (40 :: t) b (w :: k) r

/-- `a` stands at the front of `t` as a whole word: no character of `e` in it, and one behind it, or the end. -/
structure Word (e t a u : PStr) : Prop where
  is : t = a ++ u
  ne : a ≠ []
  free : ∀ c ∈ a, c ∉ e
  stop : Stops e u

/-- A phrase: words and quoted strings, with CFWS between, up to one of `)<>@,:;[]` or the end. -/
inductive Words : PStr → List PStr → List PStr → PStr → Prop
  | done {r} : Stops stopT r → Words r [] [] r
  | blank {c t l k r} : c ∈ cs " \t\r\n" → Words t l k r → Words (c :: t) l k r
  | quoted {t w u l k r} : Quoted t w u → Words u l k r → Words (34 :: t) (w :: l) k r
  | comment {t w u l k r} : Paren t w u → Words u l k r → Words (40 :: t) l (w :: k) r
  | word {t a u l k r} : Word phraseT t a u → Words u l k r → Words t (a :: l) k r

/-- A domain: words, dots and literals in brackets, put together; blanks, tabs and comments between them are not in it. -/
inductive Domain : PStr → PStr → List PStr → PStr → Prop
  | done {r} : Stops (cs ")<>@,:;\"]\r\n") r → Domain r [] [] r
  | blank {c t d k r} : c ∈ cs " \t" → Domain t d k r → Domain (c :: t) d k r
  | comment {t w u d k r} : Paren t w u → Domain u d k r → Domain (40 :: t) d (w :: k) r
  | literal {t w u d k r} : Literal t w u → Domain u d k r → Domain (91 :: t) ([91] ++ w ++ [93] ++ d) k r
  | dot {t d k r} : Domain t d k r → Domain (46 :: t) (46 :: d) k r
  | word {t a u d k r} : Word atomT t a u → Domain u d k r → Domain t (a ++ d) k r

/-- The words of a local part and its dots (`none`), each with the blanks behind it; a quoted string is written again with its quotes. A word that is only of other
white space (such as a no-break space) is not in the grammar. -/
inductive Local : PStr → List (Option PStr × PStr) → List PStr → PStr → Prop
  | done {r} : Stops (cs "()<>@,:;[] \t\r\n") r → Local r [] [] r
  | dot {t b k u l k2 r} : Skip t b k u → Local u l k2 r → Local (46 :: t) ((none, b) :: l) (k ++ k2) r
  | quoted {t w u b k x l k2 r} : Quoted t w u → Skip u b k x → Local x l k2 r → Local (34 :: t) ((some ([34] ++ escT2 w ++ [34]), b) :: l) (k ++ k2) r
  | word {t a u b k x l k2 r} : Word atomT t a u → (∃ c ∈ a, UnicodeObj.isSpace c = false) → Skip u b k x → Local x l k2 r → Local t ((some a, b) :: l) (k ++ k2) r
/-- The blanks between two words stay, the ones beside a dot do not; those behind the last word stay only at the end of the text. -/
def between (final : Bool) (b : PStr) : List (Option PStr × PStr) → PStr
  | [] => if final then b else []
  | (none, _) :: _ => []
  | (some _, _) :: _ => b
def written (final : Bool) : List (Option PStr × PStr) → PStr
  | [] => []
  | (none, _) :: l => 46 :: written final l
  | (some w, b) :: l => w ++ between final b l ++ written final l

/-- `local@domain`. Without an `@` the value is the local part; without a domain, or with a second `@` behind it, there is no address. -/
inductive Spec : PStr → PStr → List PStr → PStr → Prop
  | alone {t b k u l k2 r} : Skip t b k u → Local u l k2 r → r.head? ≠ some 64 → Spec t (written r.isEmpty l) (k ++ k2) r
  | bad {t b k u l k2 x b2 k3 y d k4 r} : Skip t b k u → Local u l k2 (64 :: x) → Skip x b2 k3 y → Domain y d k4 r → d = [] ∨ r.head? = some 64 → Spec t [] (k ++ k2 ++ k3 ++ k4) r
  | full {t b k u l k2 x b2 k3 y d k4 r} : Skip t b k u → Local u l k2 (64 :: x) → Skip x b2 k3 y → Domain y d k4 r → d ≠ [] → r.head? ≠ some 64 →
      Spec t (written false l ++ 64 :: d) (k ++ k2 ++ k3 ++ k4) r

/-- What stands behind `<`: a route `@domain:` is left out; the character behind the address is passed, whatever it is. -/
inductive Route : PStr → PStr → List PStr → PStr → Prop
  | over : Route [] [] [] []
  | close {t} : Route (62 :: t) [] [] t
  | cut {t b k} : Skip t b k [] → Route (64 :: t) [] k []
  | via {t b k u d k2 x b2 k3 y a k4 r} : Skip t b k u → u ≠ [] → Domain u d k2 x → Skip x b2 k3 y → Route y a k4 r → Route (64 :: t) a (k ++ k2 ++ k3 ++ k4) r
  | colon {t b k u a k2 r} : Skip t b k u → Route u a k2 r → Route (58 :: t) a (k ++ k2) r
  | spec {c t a k r} : c ∉ cs ">@:" → Spec (c :: t) a k r → Route (c :: t) a k r.tail

def spaced (l : List PStr) : PStr := joinT [32] l
/-- The display name, with the comments in parentheses if there are any. -/
def named (l k : List PStr) : PStr := if k = [] then spaced l else spaced l ++ cs " (" ++ spaced k ++ cs ")"

mutual
/-- An address, by the character behind the phrase `l` at its front; `k` are the comments so far. -/
inductive Core : List PStr → PStr → List PStr → List PStr → PStr → List (PStr × PStr) → PStr → Prop
  | nothing {k u k1} : Core k u [] k1 [] [] []
  | stray {k u k1 c x} : c ∉ cs "@:<" → Core k u [] k1 (c :: x) [] x
  | first {k u w l k1 x} : (∀ c y, x = c :: y → c ∉ cs "@:<") → Core k u (w :: l) k1 x [(spaced (k ++ k1), w)] x
  | spec {k u l k1 x a k2 y} : Spec u a k2 y → Core k u l k1 (64 :: x) [(spaced (k ++ k1 ++ k2), a)] y
  | angle {k u l k1 x b k2 y a k3 r} : Skip x b k2 y → Route y a k3 r → Core k u l k1 (60 :: x) [(named l (k ++ k1 ++ k2 ++ k3), a)] r
  | group {k u l k1 x m y} : Members x m y → Core k u l k1 (58 :: x) m y
/-- CFWS, an address, CFWS, and a comma if there is one. -/
inductive Addr : PStr → List (PStr × PStr) → PStr → Prop
  | mk {t b k u l k1 x m y b2 k2 z} : Skip t b k u → Words u l k1 x → Core k u l k1 x m y → Skip y b2 k2 z → Addr t m (if z.head? = some 44 then z.tail else z)
/-- The members of a group, up to its `;` or the end. -/
inductive Members : PStr → List (PStr × PStr) → PStr → Prop
  | over : Members [] [] []
  | close {t b k r} : t ≠ [] → Skip t b k (59 :: r) → Members t [] r
  | more {t b k u m v m2 r} : t ≠ [] → Skip t b k u → u.head? ≠ some 59 → Addr u m v → Members v m2 r → Members t (m ++ m2) r
end
/-- A list: the addresses one after the other; one that gives nothing (a stray character, an empty group) counts as a pair of two empty texts. -/
inductive Listed : PStr → List (PStr × PStr) → Prop
  | over : Listed [] []
  | more {t m u m2} : t ≠ [] → Addr t m u → Listed u m2 → Listed t ((if m = [] then [([], [])] else m) ++ m2)

/-! ### Nothing is read twice -/

theorem Frag.len {e n t v r} (h : Frag e n t v r) : r.length ≤ t.length := by
  induction h <;> simp only [List.length_cons, List.length_nil] at * <;> omega
theorem Skip.len {t b k r} (h : Skip t b k r) : r.length ≤ t.length := by
  induction h with
  | done => exact Nat.le_refl _
  | comment f _ ih => have := f.len; simp only [List.length_cons]; omega
  | _ => simp only [List.length_cons]; omega
theorem Word.len {e t a u} (h : Word e t a u) : u.length < t.length := by
  rw [h.is, List.length_append]; have := List.length_pos_iff.2 h.ne; omega
theorem Words.len {t l k r} (h : Words t l k r) : r.length ≤ t.length := by
  induction h with
  | done => exact Nat.le_refl _
  | blank _ _ ih => simp only [List.length_cons]; omega
  | quoted f _ ih | comment f _ ih => have := f.len; simp only [List.length_cons]; omega
  | word f _ ih => have := f.len; omega
theorem Domain.len {t l k r} (h : Domain t l k r) : r.length ≤ t.length := by
  induction h with
  | done => exact Nat.le_refl _
  | blank _ _ ih | dot _ ih => simp only [List.length_cons]; omega
  | literal f _ ih | comment f _ ih => have := f.len; simp only [List.length_cons]; omega
  | word f _ ih => have := f.len; omega
theorem Local.len {t l k r} (h : Local t l k r) : r.length ≤ t.length := by
  induction h with
  | done => exact Nat.le_refl _
  | dot s _ ih => have := s.len; simp only [List.length_cons]; omega
  | quoted f s _ ih => have := s.len; have := f.len; simp only [List.length_cons]; omega
  | word f _ s _ ih => have := s.len; have := f.len; omega
theorem Spec.len {t l k r} (h : Spec t l k r) : r.length ≤ t.length := by
  cases h with
  | alone s l => have := s.len; have := l.len; omega
  | bad s l s2 d => have := s.len; have := l.len; have := s2.len; have := d.len; simp only [List.length_cons] at *; omega
  | full s l s2 d => have := s.len; have := l.len; have := s2.len; have := d.len; simp only [List.length_cons] at *; omega
theorem Route.len {t l k r} (h : Route t l k r) : r.length ≤ t.length := by
  induction h with
  | over => exact Nat.le_refl _
  | close => simp
  | cut => simp
  | via s _ d s2 _ ih => have := s.len; have := d.len; have := s2.len; simp only [List.length_cons]; omega
  | colon s _ ih => have := s.len; simp only [List.length_cons]; omega
  | spec _ s => have := s.len; rw [List.length_tail]; omega
theorem Words.stops {t l k r} (h : Words t l k r) : Stops stopT r := by
  induction h with
  | done h => exact h
  | _ => assumption
theorem Skip.stops {t b k r} (h : Skip t b k r) : ∀ c u, r = c :: u → c ∉ blankT := by
  induction h with
  | done h => exact h
  | _ => assumption
theorem Skip.blanks {t b k r} (h : Skip t b k r) : ∀ c ∈ b, c ∈ cs " \t" := by
  induction h with
  | done => simp
  | blank hc _ ih => intro c m; rcases List.mem_cons.1 m with rfl | m; exact hc; exact ih c m
  | _ => assumption
end PyLean.TextLibs.Rt.Adr
