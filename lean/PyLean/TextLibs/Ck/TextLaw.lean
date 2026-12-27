import PyLean.TextLibs.Ck.Text
import PyLean.TextLibs.Ck.RxLaw

/-! What quoting means: `_unquote(_quote(t)) == t`, which texts are legal keys, and which characters a quoted text has. -/

namespace PyLean.TextLibs.Ck

open PyLean PyLean.JsonMod Rx

/-! ### Legal keys -/

theorem legal_star (n : Nat) : ∀ (t : PStr) (c : Caps), t.length ≤ n →
    (starGo (first (.cls legalCh)) (fun u c => if u = [] then some (c, u) else none) n t c).isSome = t.all legalCh := by
  induction n with
  | zero => intro t c h; cases t with | nil => rfl | cons => simp at h
  | succ n ih =>
    intro t c h
    cases t with
    | nil => rfl
    | cons a t =>
      rw [starGo_succ, cls_cons, List.all_cons]
      cases ha : legalCh a with
      | false => rfl
      | true =>
        have := ih t c (by simpa using h)
        simp only [ite_true, Bool.true_and, ← this]
        rw [if_neg (by simp), or_none]

/-- `_is_legal_key(t)`: at least one character, and all of them legal. -/
theorem legal_eq (t : PStr) : isLegalKey t = (t ≠ [] ∧ ∀ c ∈ t, legalCh c = true : Bool) := by
  cases t with
  | nil => rfl
  | cons a t =>
    have h := legal_star t.length t {} (Nat.le_refl _)
    have e : isLegalKey (a :: t) = (legalCh a && t.all legalCh) := by
      show (first (.cls legalCh) (a :: t) {} _).isSome = _
      rw [cls_cons]
      cases ha : legalCh a with
      | false => rfl
      | true => simpa using h
    rw [e, Bool.eq_iff_iff]
    simp [List.all_eq_true]

theorem legal_iff (t : PStr) : isLegalKey t = true ↔ t ≠ [] ∧ ∀ c ∈ t, legalCh c = true := by rw [legal_eq]; simp

/-- `_control_character_re.search(t)`: some character below 32, or 127. -/
theorem ctl_iff_any (t : PStr) : ctlSearch t = true ↔ ∃ c ∈ t, c < 32 ∨ c = 127 := by
  induction t with
  | nil => simp [ctlSearch]
  | cons a t ih =>
    have : (first (.cls isCtl) (a :: t) {} done).isSome = isCtl a := by rw [cls_cons]; cases isCtl a <;> rfl
    simp only [ctlSearch, this, Bool.or_eq_true, ih, List.mem_cons, exists_eq_or_imp]
    refine or_congr ?_ Iff.rfl
    simp [isCtl]; omega

/-! ### `_unquote(_quote(t)) == t` -/

/-- One escape sequence, and the character it is for. -/
def EscOk (c : Nat) : Prop := ∀ (u : PStr) (n : Nat), subT (n + 1) (transCh c ++ u) = c :: subT n u

theorem sub_other (n a : Nat) (u : PStr) (h : a ≠ 92) : subT (n + 1) (a :: u) = a :: subT n u := by
  have : first escRx (a :: u) {} done = none := by
    show (if (a == 92) = true then _ else none) = none
    rw [if_neg (by simpa using h)]
  simp only [subT, this]

theorem sub_char (n a : Nat) (u : PStr) (h : a = 34 ∨ a = 92) : subT (n + 1) (92 :: a :: u) = a :: subT n u := by
  have : first escRx (92 :: a :: u) {} done = some ({ val := some [a] }, u) := by
    rcases h with rfl | rfl <;>
    simp [escRx, first, one, done, between']
  simp only [subT, this]; rfl

theorem sub_oct (n x y z : Nat) (u : PStr) (hx : x < 4) (hy : y < 8) (hz : z < 8) :
    subT (n + 1) (92 :: (48 + x) :: (48 + y) :: (48 + z) :: u) = (8 * (8 * x + y) + z) :: subT n u := by
  have : first escRx (92 :: (48 + x) :: (48 + y) :: (48 + z) :: u) {} done = some ({ key := some [48 + x, 48 + y, 48 + z] }, u) := by
    have h1 : 48 + x ≤ 51 := by omega
    have h2 : 48 + y ≤ 55 := by omega
    have h3 : 48 + z ≤ 55 := by omega
    simp [escRx, first, one, done, h1, h2, h3]
    exact between_app [48 + x, 48 + y, 48 + z] u
  simp only [subT, this, unqReplaceT, List.foldl]
  simp

theorem escOk (c : Nat) : EscOk c := by
  intro u n
  unfold transCh
  split
  · rename_i h; subst h; exact sub_char n 34 u (.inl rfl)
  · split
    · rename_i h; subst h; exact sub_char n 92 u (.inr rfl)
    · rename_i h34 h92
      split
      · rename_i h
        have := sub_oct n (c / 64) (c / 8 % 8) (c % 8) u (by omega) (by omega) (by omega)
        refine this.trans ?_
        congr 1; omega
      · exact sub_other n c u h92

theorem trans_ne (c : Nat) : transCh c ≠ [] := by
  unfold transCh
  split
  · simp
  · split
    · simp
    · split <;> simp

theorem sub_quote : ∀ (t : PStr) (n : Nat), t.length ≤ n → subT n (t.flatMap transCh) = t
  | [], n, _ => by cases n <;> rfl
  | c :: t, 0, h => by simp at h
  | c :: t, n + 1, h => by
    rw [List.flatMap_cons, escOk c, sub_quote t n (by simpa using h)]

theorem len_quote (t : PStr) : t.length ≤ (t.flatMap transCh).length := by
  induction t with
  | nil => simp
  | cons c t ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have := List.length_pos_iff.2 (trans_ne c)
    omega

theorem legal_no_quote (t : PStr) (h : isLegalKey t = true) : t.head? ≠ some 34 := by
  intro e
  cases t with
  | nil => cases e
  | cons a t =>
    cases e
    exact absurd (((legal_iff _).1 h).2 34 (by simp)) (by decide)

/-- `_unquote(_quote(t)) == t` for every text. -/
theorem unquote_quote (t : PStr) : unquoteT (quoteT t) = t := by
  unfold quoteT
  split
  · rename_i h
    unfold unquoteT
    split
    · rfl
    · rw [if_pos (.inl (legal_no_quote t h))]
  · have h1 : ¬([34] ++ t.flatMap transCh ++ [34]).length < 2 := by simp
    unfold unquoteT
    rw [if_neg h1, if_neg (by rw [List.getLast?_concat]; simp)]
    have h2 : (([34] ++ t.flatMap transCh ++ [34]).drop 1).dropLast = t.flatMap transCh := by simp
    simp only [h2]
    exact sub_quote t _ (len_quote t)

/-! ### The characters of a quoted text -/

/-- A quoted text has no control character, no `;`, no `,`, and no character from 128 to 255. -/
theorem quote_chars (t : PStr) : ∀ c ∈ quoteT t, ¬(c < 32 ∨ c = 127) ∧ c ≠ 59 ∧ c ≠ 44 ∧ ¬(128 ≤ c ∧ c < 256) := by
  have key : ∀ c < 256, (legalCh c = true ∨ unescCh c = true) → ¬(c < 32 ∨ c = 127) ∧ c ≠ 59 ∧ c ≠ 44 ∧ ¬(128 ≤ c ∧ c < 256) := by decide +kernel
  have big : ∀ c, legalCh c = true → c < 256 := by
    intro c h
    simp only [legalCh, isLetter, isDigit, Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem] at h
    rcases h with (h | h) | h
    · omega
    · omega
    · have : ∀ x ∈ cs "!#$%&'*+-.^_`|~:", x < 256 := by decide +kernel
      exact this c h
  intro c hc
  unfold quoteT at hc
  split at hc
  · rename_i h
    have := ((legal_iff t).1 h).2 c hc
    exact key c (big c this) (.inl this)
  · simp only [List.mem_append, List.mem_singleton, List.mem_flatMap] at hc
    rcases hc with (rfl | ⟨a, _, ha⟩) | rfl
    · decide
    · unfold transCh at ha
      split at ha
      · simp at ha; omega
      · split at ha
        · simp at ha; omega
        · split at ha
          · simp at ha; omega
          · rename_i h
            simp only [List.mem_singleton] at ha; subst ha
            by_cases hb : c < 256
            · exact key c hb (.inr (by simpa [hb] using h))
            · omega
    · decide

end PyLean.TextLibs.Ck
