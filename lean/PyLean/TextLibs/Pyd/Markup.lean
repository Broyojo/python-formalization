import PyLean.TextLibs.Pyd.Routine

/-! Lib/pydoc.py: HTMLDoc.markup (:731-768), with its law. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- What the pattern finds: an address, the number of an RFC or a PEP, `self.` with a name, or a name -/
inductive Tok
  | url (all : T)
  | rfc (all num : T)
  | pep (all num : T)
  | own (name : T)
  | name (name : T)
def Tok.all : Tok → T | .url a => a | .rfc a _ => a | .pep a _ => a | .own n => cs "self." ++ n | .name n => n
def nonSpace (c : Nat) : Bool := !UnicodeObj.isSpace c
def urlEnd (c : Nat) : Bool := wordC c || c == 47
/-- The longest part of t that ends with a character for which e holds -/
def upTo (e : Nat → Bool) (t : T) : T := (t.reverse.dropWhile fun c => !e c).reverse
def cutP (p : T) (t : T) : Option T := if p <+: t then some (t.drop p.length) else none
/-- `://\S+[\w/]` -/
def urlTail (t : T) : Option T := match cutP (cs "://") t with
  | none => none
  | some r => let b := upTo urlEnd (r.takeWhile nonSpace); if 2 ≤ b.length then some b else none
def urlAt (t : T) : List String → Option Tok
  | [] => none
  | p :: l => match (cutP (cs p) t).bind urlTail with | some b => some (.url (cs p ++ (cs "://" ++ b))) | none => urlAt t l
def digits (t : T) : T := t.takeWhile UnicodeObj.isDecimalDigit
def sepOf : T → T | 45 :: _ => [45] | 32 :: _ => [32] | _ => []
/-- `NAME[- ]?(\d+)` -/
def numAt (p : T) (f : T → T → Tok) (t : T) : Option Tok := match cutP p t with
  | none => none
  | some r => let d := digits (r.drop (sepOf r).length); if d = [] then none else some (f (p ++ (sepOf r ++ d)) d)
def wordAt (t : T) : Tok := match cutP (cs "self.") t with
  | some r => if r.takeWhile wordC = [] then .name (t.takeWhile wordC) else .own (r.takeWhile wordC)
  | none => .name (t.takeWhile wordC)
def tokAt (t : T) : Tok := ((urlAt t ["http", "https", "ftp"]).or ((numAt (cs "RFC") .rfc t).or (numAt (cs "PEP") .pep t))).getD (wordAt t)
/-- The texts in front of the finds with the finds and what stands behind each, and the rest. prev: the last character was one of a word. -/
def scan : Nat → Bool → T → T → List (T × Tok × T) × T
  | 0, _, acc, t => ([], acc ++ t)
  | _ + 1, _, acc, [] => ([], acc)
  | n + 1, prev, acc, c :: r =>
    if wordC c = true ∧ prev = false then
      let k := tokAt (c :: r)
      let post := (c :: r).drop k.all.length
      let q := scan n ((k.all.getLast?.map wordC).getD false) [] post
      ((acc, k, post) :: q.1, q.2)
    else scan n (wordC c) (acc ++ [c]) r

/-- `int(t)` of decimal digits, of any script -/
def intOf (t : T) : M Nat := if 4300 < t.length then raise (valueX (cs "Exceeds the limit (4300 digits) for integer string conversion: value has " ++ (Bd.num t.length ++ cs " digits; use sys.set_int_max_str_digits() to increase the limit"))) else
  return t.foldl (fun n c => n * 10 + (UnicodeObj.toDecimalDigit c).toNat) 0
def pad4 (t : T) : T := List.replicate (4 - t.length) 48 ++ t
def escapeBy (escape : V) (t : T) : M T := if escape.truth = true then told "call" [escape, .str t] else told "self.escape" [.str t]
def called (post : T) : Bool := post.head? == some 40
def linkText (url t : T) : T := cs "<a href=\"" ++ (url ++ (cs "\">" ++ (t ++ cs "</a>")))
def quoted (t : T) : T := t.flatMap fun c => if c = 34 then cs "&quot;" else [c]
def markOne (escape funcs classes methods : V) (k : Tok) (post : T) : M T := match k with
  | .url all => do let u ← escapeBy escape all; return linkText (quoted u) (quoted u)
  | .rfc all d => do
    let n ← intOf d
    let u ← escapeBy escape all
    return linkText (cs "https://www.rfc-editor.org/rfc/rfc" ++ (Bd.num n ++ cs ".txt")) u
  | .pep all d => do
    let n ← intOf d
    let u ← escapeBy escape all
    return linkText (cs "https://peps.python.org/pep-" ++ (pad4 (Bd.num n) ++ cs "/")) u
  | .own n => if called post = true then do let l ← told "self.namelink" [.str n, methods]; return cs "self." ++ l else return cs "self.<strong>" ++ (n ++ cs "</strong>")
  | .name n => if called post = true then told "self.namelink" [.str n, methods, funcs, classes] else told "self.namelink" [.str n, classes]
def markAll (escape funcs classes methods : V) (last : T) : List (T × Tok × T) → T → M V
  | [], a => do let e ← escapeBy escape last; return .str (a ++ e)
  | (pre, k, post) :: l, a => do
    let e ← escapeBy escape pre
    let m ← markOne escape funcs classes methods k post
    markAll escape funcs classes methods last l (a ++ (e ++ m))
def markup (t escape funcs classes methods : V) : M V := do
  let t ← textOr t noStr
  markAll escape funcs classes methods (scan (t.length + 1) false [] t).2 (scan (t.length + 1) false [] t).1 []
def markupA (t : V) (escape funcs classes methods : Option V) : M V := markup t (dflt escape .none) (dflt funcs noDict) (dflt classes noDict) (dflt methods noDict)

/-! ### The law -/
/-- r begins with the longest part that has only characters of p. -/
def Run (p : Nat → Bool) (d r : T) : Prop := (∀ c ∈ d, p c = true) ∧ ∃ u, r = d ++ u ∧ ∀ c, u.head? = some c → p c = false
/-- all is an address at the start of t: a scheme, ://, then characters that are not blank, as many as there are up to the last one that is of a word or a slash, and at least one before this. -/
def UrlAt (t all : T) : Prop := ∃ p ∈ [cs "http", cs "https", cs "ftp"], ∃ b c u, all = p ++ (cs "://" ++ (b ++ [c])) ∧ t = all ++ u ∧ b ≠ [] ∧ (∀ x ∈ b ++ [c], UnicodeObj.isSpace x = false) ∧ urlEnd c = true ∧
  ∀ v x z, u = v ++ x :: z → (∀ q ∈ v ++ [x], UnicodeObj.isSpace q = false) → urlEnd x = false
/-- all is the name p, at most one - or blank, and all the decimal digits d, at least one. -/
def NumAt (p t all d : T) : Prop := ∃ q ∈ [[], cs "-", cs " "], ∃ r, all = p ++ (q ++ d) ∧ t = p ++ (q ++ r) ∧ d ≠ [] ∧ Run UnicodeObj.isDecimalDigit d r
def OwnAt (t n : T) : Prop := ∃ r, t = cs "self." ++ r ∧ n ≠ [] ∧ Run wordC n r
/-- The first of the five that is there -/
def TokAt (t : T) (k : Tok) : Prop :=
  (∀ a, UrlAt t a → k = .url a) ∧ ((¬∃ a, UrlAt t a) →
  (∀ a d, NumAt (cs "RFC") t a d → k = .rfc a d) ∧ ((¬∃ a d, NumAt (cs "RFC") t a d) →
  (∀ a d, NumAt (cs "PEP") t a d → k = .pep a d) ∧ ((¬∃ a d, NumAt (cs "PEP") t a d) →
  (∀ n, OwnAt t n → k = .own n) ∧ ((¬∃ n, OwnAt t n) → ∀ n, Run wordC n t → k = .name n))))
theorem mem_takeWhile {p : Nat → Bool} {c} : ∀ {r : T}, c ∈ r.takeWhile p → p c = true
  | [], h => by cases h
  | a :: r, h => by
    cases q : p a with
    | true =>
      rw [List.takeWhile_cons_of_pos q] at h
      rcases List.mem_cons.1 h with h | h
      · rw [h]; exact q
      · exact mem_takeWhile h
    | false => rw [List.takeWhile_cons_of_neg (by simp [q])] at h; cases h
theorem head_dropWhile {p : Nat → Bool} {c} : ∀ {r : T}, (r.dropWhile p).head? = some c → p c = false
  | [], h => by cases h
  | a :: r, h => by
    cases q : p a with
    | true => rw [List.dropWhile_cons_of_pos q] at h; exact head_dropWhile h
    | false => rw [List.dropWhile_cons_of_neg (by simp [q])] at h; cases h; exact q
theorem run_iff {p d r} : Run p d r ↔ d = r.takeWhile p := by
  constructor
  · rintro ⟨h1, u, rfl, h2⟩; exact (takeWhile_stop h1 h2).1.symm
  · rintro rfl
    exact ⟨fun c h => mem_takeWhile h, r.dropWhile p, (List.takeWhile_append_dropWhile).symm, fun c h => head_dropWhile h⟩
theorem cutP_iff {p t r : T} : cutP p t = some r ↔ t = p ++ r := by
  unfold cutP
  constructor
  · intro h; split at h
    · rename_i q; obtain ⟨u, rfl⟩ := q; cases h; simp
    · cases h
  · rintro rfl; rw [if_pos ⟨r, rfl⟩]; simp
theorem cutP_none {p t : T} : cutP p t = none ↔ ¬∃ r, t = p ++ r := by
  constructor
  · rintro h ⟨r, q⟩; rw [cutP_iff.2 q] at h; cases h
  · intro h; cases q : cutP p t with
    | none => rfl
    | some r => exact absurd ⟨r, cutP_iff.1 q⟩ h
theorem upTo_eq {e : Nat → Bool} {b v : T} {c : Nat} (hc : e c = true) (hv : ∀ x ∈ v, e x = false) : upTo e (b ++ [c] ++ v) = b ++ [c] := by
  unfold upTo
  have := (takeWhile_stop (p := fun c => !e c) (w := v.reverse) (r := c :: b.reverse) (fun x hx => by simp [hv x (List.mem_reverse.1 hx)]) (fun x hx => by cases hx; simp [hc])).2
  have q : (b ++ [c] ++ v).reverse = v.reverse ++ c :: b.reverse := by simp
  rw [q, this]; simp
theorem upTo_split (e : Nat → Bool) (m : T) : (∃ v, m = upTo e m ++ v ∧ ∀ x ∈ v, e x = false) ∧ ∀ b c, upTo e m = b ++ [c] → e c = true := by
  constructor
  · refine ⟨(m.reverse.takeWhile fun c => !e c).reverse, ?_, fun x hx => ?_⟩
    · unfold upTo; rw [← List.reverse_append, List.takeWhile_append_dropWhile, List.reverse_reverse]
    · simpa using mem_takeWhile (List.mem_reverse.1 hx)
  · intro b c h
    have q : (m.reverse.dropWhile fun c => !e c) = c :: b.reverse := by rw [← List.reverse_reverse (List.dropWhile _ _)]; unfold upTo at h; rw [h]; simp
    simpa using head_dropWhile (p := fun c => !e c) (r := m.reverse) (c := c) (by rw [q]; rfl)
theorem nonSpace_iff {c} : nonSpace c = true ↔ UnicodeObj.isSpace c = false := by unfold nonSpace; simp
theorem body_iff {r a : T} : (∃ b c u, a = b ++ [c] ∧ r = a ++ u ∧ b ≠ [] ∧ (∀ x ∈ b ++ [c], UnicodeObj.isSpace x = false) ∧ urlEnd c = true ∧
    ∀ v x z, u = v ++ x :: z → (∀ q ∈ v ++ [x], UnicodeObj.isSpace q = false) → urlEnd x = false) ↔ a = upTo urlEnd (r.takeWhile nonSpace) ∧ 2 ≤ a.length := by
  constructor
  · rintro ⟨b, c, u, rfl, rfl, hb, hs, hc, hm⟩
    have e : (b ++ [c] ++ u).takeWhile nonSpace = b ++ [c] ++ u.takeWhile nonSpace := List.takeWhile_append_of_pos fun x hx => nonSpace_iff.2 (hs x hx)
    refine ⟨?_, ?_⟩
    · rw [e]; refine (upTo_eq hc fun x hx => ?_).symm
      obtain ⟨v, z, q⟩ := List.append_of_mem hx
      refine hm v x (z ++ u.dropWhile nonSpace) ?_ fun y hy => nonSpace_iff.1 (mem_takeWhile (p := nonSpace) (r := u) ?_)
      · have := List.takeWhile_append_dropWhile (p := nonSpace) (l := u); rw [q] at this; simpa using this.symm
      · rw [q]; simp only [List.mem_append, List.mem_singleton, List.mem_cons] at hy ⊢; rcases hy with h | h
        · exact .inl h
        · exact .inr (.inl (by simpa using h))
    · have : b.length ≠ 0 := fun h => hb (List.eq_nil_of_length_eq_zero h)
      simp; omega
  · rintro ⟨h, hl⟩
    obtain ⟨⟨v, h1, h2⟩, h3⟩ := upTo_split urlEnd (r.takeWhile nonSpace)
    rw [← h] at h1 h3
    have ne : a ≠ [] := fun q => by rw [q] at hl; simp at hl
    have ea : a = a.dropLast ++ [a.getLast ne] := (List.dropLast_concat_getLast ne).symm
    have hr : r = a ++ (v ++ r.dropWhile nonSpace) := by rw [← List.append_assoc, ← h1, List.takeWhile_append_dropWhile]
    refine ⟨a.dropLast, a.getLast ne, v ++ r.dropWhile nonSpace, ea, hr, fun q => ?_, fun x hx => ?_, h3 _ _ ea, fun v0 x z q hq => ?_⟩
    · rw [q] at ea; rw [ea] at hl; simp at hl
    · rw [← ea] at hx; exact nonSpace_iff.1 (mem_takeWhile (p := nonSpace) (r := r) (by rw [h1]; exact List.mem_append_left _ hx))
    · refine h2 x ?_
      have t1 : (v ++ r.dropWhile nonSpace).takeWhile nonSpace = v := (takeWhile_stop (fun x hx => mem_takeWhile (p := nonSpace) (r := r) (by rw [h1]; exact List.mem_append_right _ hx)) fun c hc => head_dropWhile hc).1
      have t2 : (v ++ r.dropWhile nonSpace).takeWhile nonSpace = v0 ++ [x] ++ z.takeWhile nonSpace := by
        rw [q, show v0 ++ x :: z = v0 ++ [x] ++ z by simp]; exact List.takeWhile_append_of_pos fun x hx => nonSpace_iff.2 (hq x hx)
      rw [← t1, t2]; simp
theorem urlTail_iff {r b : T} : urlTail r = some b ↔ ∃ q, r = cs "://" ++ q ∧ b = upTo urlEnd (q.takeWhile nonSpace) ∧ 2 ≤ b.length := by
  unfold urlTail
  cases h : cutP (cs "://") r with
  | none => simp only [reduceCtorEq, false_iff]; rintro ⟨q, e, _⟩; exact cutP_none.1 h ⟨q, e⟩
  | some q =>
    simp only
    constructor
    · intro e; split at e
      · rename_i l; cases e; exact ⟨q, cutP_iff.1 h, rfl, l⟩
      · cases e
    · rintro ⟨q', e, rfl, l⟩
      have : q = q' := by have := cutP_iff.1 h; rw [this] at e; exact List.append_cancel_left e
      subst this; rw [if_pos l]
def Sch (p : String) (t a : T) : Prop := ∃ b, a = cs p ++ (cs "://" ++ b) ∧ ∃ r, t = cs p ++ r ∧ urlTail r = some b
theorem sch_iff {p t a} : Sch p t a ↔ ∃ b c u, a = cs p ++ (cs "://" ++ (b ++ [c])) ∧ t = a ++ u ∧ b ≠ [] ∧ (∀ x ∈ b ++ [c], UnicodeObj.isSpace x = false) ∧ urlEnd c = true ∧
    ∀ v x z, u = v ++ x :: z → (∀ q ∈ v ++ [x], UnicodeObj.isSpace q = false) → urlEnd x = false := by
  constructor
  · rintro ⟨b, rfl, r, rfl, h⟩
    obtain ⟨q, rfl, h2⟩ := urlTail_iff.1 h
    obtain ⟨b', c, u, rfl, rfl, h3⟩ := body_iff.2 h2
    exact ⟨b', c, u, rfl, by simp, h3⟩
  · rintro ⟨b, c, u, rfl, rfl, h3⟩
    exact ⟨b ++ [c], rfl, cs "://" ++ (b ++ [c] ++ u), by simp, urlTail_iff.2 ⟨_, rfl, body_iff.1 ⟨b, c, u, rfl, rfl, h3⟩⟩⟩
theorem urlAt_iff {t a : T} : UrlAt t a ↔ urlAt t ["http", "https", "ftp"] = some (.url a) := by
  have one : ∀ p, (∃ b, (cutP (cs p) t).bind urlTail = some b ∧ a = cs p ++ (cs "://" ++ b)) ↔ Sch p t a := fun p => by
    constructor
    · rintro ⟨b, h, e⟩
      cases q : cutP (cs p) t with
      | none => rw [q] at h; cases h
      | some r => rw [q] at h; exact ⟨b, e, r, cutP_iff.1 q, h⟩
    · rintro ⟨b, e, r, h1, h2⟩; exact ⟨b, by rw [cutP_iff.2 h1]; exact h2, e⟩
  have all : UrlAt t a ↔ Sch "http" t a ∨ Sch "https" t a ∨ Sch "ftp" t a := by
    unfold UrlAt; simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, sch_iff]
  have no1 : ∀ {r}, t = cs "https" ++ (cs "://" ++ r) → (cutP (cs "http") t).bind urlTail = none := fun {r} h => by
    have : cutP (cs "http") t = some (115 :: (cs "://" ++ r)) := cutP_iff.2 h
    rw [this]; cases q : urlTail (115 :: (cs "://" ++ r)) with
    | none => exact q
    | some b => obtain ⟨z, e, _⟩ := urlTail_iff.1 q; exact absurd (List.cons.inj e).1 (by decide)
  have no2 : ∀ {r} p, (p = "http" ∨ p = "https") → t = cs "ftp" ++ r → (cutP (cs p) t).bind urlTail = none := fun {r} p hp h => by
    have : cutP (cs p) t = none := cutP_none.2 fun ⟨q, e⟩ => by rcases hp with rfl | rfl <;> exact absurd (List.cons.inj (h.symm.trans e)).1 (by decide)
    rw [this]; rfl
  rw [all]; unfold urlAt urlAt urlAt urlAt
  constructor
  · rintro (h | h | h)
    · obtain ⟨b, h1, rfl⟩ := (one _).2 h; simp only [h1]
    · obtain ⟨b, h1, rfl⟩ := (one _).2 h; obtain ⟨_, _, r, h2, h3⟩ := h; obtain ⟨q, rfl, _⟩ := urlTail_iff.1 h3; simp only [no1 h2, h1]
    · obtain ⟨b, h1, rfl⟩ := (one _).2 h; obtain ⟨_, _, r, h2, h3⟩ := h; simp only [no2 _ (.inl rfl) h2, no2 _ (.inr rfl) h2, h1]
  · intro h
    split at h
    · rename_i b q; cases h; exact .inl ((one _).1 ⟨b, q, rfl⟩)
    · split at h
      · rename_i b q; cases h; exact .inr (.inl ((one _).1 ⟨b, q, rfl⟩))
      · split at h
        · rename_i b q; cases h; exact .inr (.inr ((one _).1 ⟨b, q, rfl⟩))
        · cases h
theorem urlAt_url {t k} : ∀ l, urlAt t l = some k → ∃ a, k = .url a
  | [], h => by cases h
  | p :: l, h => by unfold urlAt at h; split at h
                    · cases h; exact ⟨_, rfl⟩
                    · exact urlAt_url l h
theorem numAt_iff {p : T} {f : T → T → Tok} (hf : ∀ a b c d, f a b = f c d → a = c ∧ b = d) {t a d : T} : NumAt p t a d ↔ numAt p f t = some (f a d) := by
  unfold NumAt numAt; simp only [run_iff]
  constructor
  · rintro ⟨q, hq, r, rfl, rfl, hd, rfl⟩
    rw [cutP_iff.2 rfl]; simp only
    have e : sepOf (q ++ r) = q := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · show sepOf r = []
        unfold sepOf; split
        · exact absurd rfl hd
        · exact absurd rfl hd
        · rfl
      · rfl
      · rfl
    rw [e, List.drop_left]; unfold digits; exact if_neg hd
  · intro h
    split at h
    · cases h
    · rename_i r q
      split at h
      · cases h
      · rename_i n
        obtain ⟨rfl, rfl⟩ := hf _ _ _ _ (Option.some.inj h)
        have e : r = sepOf r ++ r.drop (sepOf r).length := by unfold sepOf; split <;> rfl
        refine ⟨sepOf r, by unfold sepOf; split <;> decide, r.drop (sepOf r).length, rfl, ?_, n, rfl⟩
        rw [← e]; exact cutP_iff.1 q
theorem numAt_num {p f t k} (h : numAt p f t = some k) : ∃ a d, k = f a d := by
  unfold numAt at h; split at h
  · cases h
  · simp only at h; split at h
    · cases h
    · cases h; exact ⟨_, _, rfl⟩
theorem tokAt_law (t : T) : TokAt t (tokAt t) := by
  have r := @numAt_iff (cs "RFC") .rfc (fun _ _ _ _ h => by cases h; exact ⟨rfl, rfl⟩) t
  have q := @numAt_iff (cs "PEP") .pep (fun _ _ _ _ h => by cases h; exact ⟨rfl, rfl⟩) t
  have o : ∀ n, OwnAt t n → wordAt t = .own n := by
    rintro n ⟨r, rfl, h, h2⟩; unfold wordAt; rw [cutP_iff.2 rfl]; simp only; rw [run_iff.1 h2] at h ⊢; rw [if_neg h]
  have o2 : (¬∃ n, OwnAt t n) → wordAt t = .name (t.takeWhile wordC) := fun h => by
    unfold wordAt; cases e : cutP (cs "self.") t with
    | none => rfl
    | some r => simp only; split
                · rfl
                · rename_i ne; exact absurd ⟨_, r, cutP_iff.1 e, ne, run_iff.2 rfl⟩ h
  unfold tokAt
  refine ⟨fun a h => by rw [urlAt_iff.1 h]; rfl, fun nu => ?_⟩
  have e1 : urlAt t ["http", "https", "ftp"] = none := by
    cases h : urlAt t ["http", "https", "ftp"] with
    | none => rfl
    | some k => obtain ⟨a, rfl⟩ := urlAt_url _ h; exact absurd ⟨a, urlAt_iff.2 h⟩ nu
  rw [e1]
  refine ⟨fun a d h => by rw [r.1 h]; rfl, fun nr => ?_⟩
  have e2 : numAt (cs "RFC") .rfc t = none := by
    cases h : numAt (cs "RFC") .rfc t with
    | none => rfl
    | some k => obtain ⟨a, d, rfl⟩ := numAt_num h; exact absurd ⟨a, d, r.2 h⟩ nr
  rw [e2]
  refine ⟨fun a d h => by rw [q.1 h]; rfl, fun np => ?_⟩
  have e3 : numAt (cs "PEP") .pep t = none := by
    cases h : numAt (cs "PEP") .pep t with
    | none => rfl
    | some k => obtain ⟨a, d, rfl⟩ := numAt_num h; exact absurd ⟨a, d, q.2 h⟩ np
  rw [e3]
  exact ⟨fun n h => o n h, fun no n h => by rw [run_iff.1 h]; exact o2 no⟩
theorem tokAt_iff {t k} : TokAt t k ↔ k = tokAt t := by
  refine ⟨fun h => ?_, fun h => h ▸ tokAt_law t⟩
  have l := tokAt_law t
  by_cases u : ∃ a, UrlAt t a
  · obtain ⟨a, u⟩ := u; rw [h.1 a u, l.1 a u]
  · have h := h.2 u; have l := l.2 u
    by_cases u : ∃ a d, NumAt (cs "RFC") t a d
    · obtain ⟨a, d, u⟩ := u; rw [h.1 a d u, l.1 a d u]
    · have h := h.2 u; have l := l.2 u
      by_cases u : ∃ a d, NumAt (cs "PEP") t a d
      · obtain ⟨a, d, u⟩ := u; rw [h.1 a d u, l.1 a d u]
      · have h := h.2 u; have l := l.2 u
        by_cases u : ∃ n, OwnAt t n
        · obtain ⟨n, u⟩ := u; rw [h.1 n u, l.1 n u]
        · rw [h.2 u _ (run_iff.2 rfl), l.2 u _ (run_iff.2 rfl)]
/-- What is found stands at the start of the text and is not empty. -/
theorem tok_front {c : Nat} {r : T} (hc : wordC c = true) : ∃ u, c :: r = (tokAt (c :: r)).all ++ u ∧ (tokAt (c :: r)).all ≠ [] := by
  have l := tokAt_law (c :: r)
  by_cases u : ∃ a, UrlAt (c :: r) a
  · obtain ⟨a, u⟩ := u; rw [l.1 a u]; obtain ⟨p, hp, b, c2, u, rfl, e, _⟩ := u; exact ⟨u, e, by simp [Tok.all]⟩
  · have l := l.2 u
    have num : ∀ {p : T} {a d}, p ≠ [] → NumAt p (c :: r) a d → ∃ u, c :: r = a ++ u ∧ a ≠ [] := by
      rintro p a d hp ⟨q, _, r2, rfl, e, _, _, u, rfl, _⟩; exact ⟨u, by rw [e]; simp, by simp [hp]⟩
    by_cases u : ∃ a d, NumAt (cs "RFC") (c :: r) a d
    · obtain ⟨a, d, u⟩ := u; rw [l.1 a d u]; exact num (by decide) u
    · have l := l.2 u
      by_cases u : ∃ a d, NumAt (cs "PEP") (c :: r) a d
      · obtain ⟨a, d, u⟩ := u; rw [l.1 a d u]; exact num (by decide) u
      · have l := l.2 u
        by_cases u : ∃ n, OwnAt (c :: r) n
        · obtain ⟨n, u⟩ := u; rw [l.1 n u]; obtain ⟨r2, e, _, _, u, rfl, _⟩ := u; exact ⟨u, by rw [e]; simp [Tok.all], by simp [Tok.all]; intro h; exact absurd h (by decide)⟩
        · rw [l.2 u _ (run_iff.2 rfl)]; exact ⟨(c :: r).dropWhile wordC, (List.takeWhile_append_dropWhile).symm, by simp [Tok.all, hc]⟩

/-- Whether the character before the end of a is one of a word; prev says it for an empty a. -/
def after (prev : Bool) (a : T) : Bool := (a.getLast?.map wordC).getD prev
/-- No word begins inside a. -/
def NoStart (prev : Bool) (a : T) : Prop := ∀ b c d, a = b ++ c :: d → wordC c = true → after prev b = true
/-- t is taken apart: in front of each find no word begins; the find stands where one begins, and is what TokAt says; the search goes on behind it. -/
def Found : Bool → T → List (T × Tok × T) → T → Prop
  | prev, t, [], last => last = t ∧ NoStart prev t
  | prev, t, (pre, k, post) :: l, last => t = pre ++ (k.all ++ post) ∧ NoStart prev pre ∧ after prev pre = false ∧ (∃ c r, k.all ++ post = c :: r ∧ wordC c = true) ∧ TokAt (k.all ++ post) k ∧ Found (after false k.all) post l last
def FoundA (prev : Bool) (acc t : T) (l : List (T × Tok × T)) (last : T) : Prop := match l with
  | [] => last = acc ++ t ∧ NoStart prev t
  | (pre, k, post) :: l => ∃ p, pre = acc ++ p ∧ t = p ++ (k.all ++ post) ∧ NoStart prev p ∧ after prev p = false ∧ (∃ c r, k.all ++ post = c :: r ∧ wordC c = true) ∧ TokAt (k.all ++ post) k ∧ Found (after false k.all) post l last
theorem foundA_nil {p t l last} : FoundA p [] t l last ↔ Found p t l last := by
  cases l with
  | nil => exact Iff.rfl
  | cons x l => obtain ⟨pre, k, post⟩ := x; exact ⟨fun ⟨_, h, q⟩ => by cases h; exact q, fun q => ⟨pre, rfl, q⟩⟩
theorem noStart_cons {p c r} (h : ¬(wordC c = true ∧ p = false)) : NoStart p (c :: r) ↔ NoStart (wordC c) r := by
  have a : ∀ b, after p (c :: b) = after (wordC c) b := fun b => by
    unfold after; cases b with
    | nil => rfl
    | cons x b => rw [List.getLast?_cons_cons]; cases q : (x :: b).getLast? with
                  | none => simp at q
                  | some _ => rfl
  constructor
  · intro k b x d e hx; rw [← a]; exact k (c :: b) x d (by rw [e]; rfl) hx
  · intro k b x d e hx
    cases b with
    | nil => cases e; show p = true; cases p with
             | true => rfl
             | false => exact absurd ⟨hx, rfl⟩ h
    | cons y b => cases e; rw [a]; exact k b x d rfl hx
theorem after_cons {p c b} : after p (c :: b) = after (wordC c) b := by
  unfold after; cases b with
  | nil => rfl
  | cons x b => rw [List.getLast?_cons_cons]; cases q : (x :: b).getLast? with
                | none => simp at q
                | some _ => rfl
theorem scan_iff : ∀ n prev acc t, t.length < n → ∀ l last, FoundA prev acc t l last ↔ (l, last) = scan n prev acc t
  | 0, _, _, _, h => by omega
  | n + 1, prev, acc, [], _ => fun l last => by
    unfold scan
    cases l with
    | nil => simp only [FoundA, List.append_nil, Prod.mk.injEq, true_and]; exact ⟨fun h => h.1, fun h => ⟨h, fun b c d e => by simp at e⟩⟩
    | cons x l =>
      obtain ⟨pre, k, post⟩ := x
      constructor
      · rintro ⟨p, _, e, _, _, ⟨c, r, e2, _⟩, _⟩; rw [e2] at e; simp at e
      · intro h; cases h
  | n + 1, prev, acc, c :: r, h => fun l last => by
    unfold scan
    by_cases st : wordC c = true ∧ prev = false
    · rw [if_pos st]; simp only
      obtain ⟨u, hu, ne⟩ := tok_front (r := r) st.1
      have hd : (c :: r).drop (tokAt (c :: r)).all.length = u := by conv => lhs; arg 2; rw [hu]
                                                                    simp
      rw [hd]
      have hl : u.length < n := by
        have := congrArg List.length hu; rw [List.length_append] at this
        have : (tokAt (c :: r)).all.length ≠ 0 := fun q => ne (List.eq_nil_of_length_eq_zero q)
        simp only [List.length_cons] at *; omega
      have ih := fun l last => (foundA_nil (p := after false (tokAt (c :: r)).all) (t := u) (l := l) (last := last)).symm.trans (scan_iff n _ [] u hl l last)
      cases l with
      | nil =>
        constructor
        · rintro ⟨_, q⟩; have := q [] c r rfl st.1; rw [show after prev [] = prev from rfl, st.2] at this; cases this
        · intro q; cases q
      | cons x l =>
        obtain ⟨pre, k, post⟩ := x
        constructor
        · rintro ⟨p, rfl, e, ns, _, _, tk, f⟩
          cases p with
          | cons y p => cases e; have := ns [] c p rfl st.1; rw [show after prev [] = prev from rfl, st.2] at this; cases this
          | nil =>
            simp only [List.nil_append] at e
            rw [← e] at tk; have tk := tokAt_iff.1 tk; subst tk
            have : post = u := List.append_cancel_left (e.symm.trans hu)
            subst this
            have := (ih _ _).1 f; simp only [List.append_nil]
            rw [show ((Option.map wordC (tokAt (c :: r)).all.getLast?).getD false) = after false (tokAt (c :: r)).all from rfl, ← this]
        · intro q
          simp only [Prod.mk.injEq, List.cons.injEq] at q
          obtain ⟨⟨⟨rfl, rfl, rfl⟩, h1⟩, h2⟩ := q
          refine ⟨[], by simp, hu, fun b c d e => by simp at e, st.2, ⟨c, r, hu.symm, st.1⟩, by rw [← hu]; exact tokAt_law _, (ih _ _).2 (Prod.ext h1 h2)⟩
    · rw [if_neg st, ← scan_iff n (wordC c) (acc ++ [c]) r (by simpa using h) l last]
      cases l with
      | nil => simp only [FoundA, noStart_cons st, List.append_assoc, List.singleton_append]
      | cons x l =>
        obtain ⟨pre, k, post⟩ := x
        constructor
        · rintro ⟨p, rfl, e, ns, af, ⟨c2, r2, e2, w2⟩, tk, f⟩
          cases p with
          | nil => simp only [List.nil_append] at e; rw [e2] at e; cases e; exact absurd ⟨w2, af⟩ st
          | cons y p =>
            simp only [List.cons_append, List.cons.injEq] at e; obtain ⟨rfl, e⟩ := e
            exact ⟨p, by simp, e, (noStart_cons st).1 ns, by rw [← after_cons]; exact af, ⟨c2, r2, e2, w2⟩, tk, f⟩
        · rintro ⟨p, rfl, rfl, ns, af, st2, tk, f⟩
          exact ⟨c :: p, by simp, rfl, (noStart_cons st).2 ns, by rw [after_cons]; exact af, st2, tk, f⟩

/-- The number that decimal digits of any script write -/
def Decimal : T → Nat | [] => 0 | c :: r => (UnicodeObj.toDecimalDigit c).toNat * 10 ^ r.length + Decimal r
theorem decimal_eq : ∀ (t : T) (n : Nat), t.foldl (fun n c => n * 10 + (UnicodeObj.toDecimalDigit c).toNat) n = n * 10 ^ t.length + Decimal t
  | [], n => by simp [Decimal]
  | c :: r, n => by rw [List.foldl_cons, decimal_eq r, show Decimal (c :: r) = (UnicodeObj.toDecimalDigit c).toNat * 10 ^ r.length + Decimal r from rfl, List.length_cons, Nat.pow_succ, Nat.add_mul]; ac_rfl
def IntOf (d : T) (s : S) (y : R V) (K : Nat → Prop) : Prop := (4300 < d.length → y = (.error (valueX (cs "Exceeds the limit (4300 digits) for integer string conversion: value has " ++ (Bd.num d.length ++ cs " digits; use sys.set_int_max_str_digits() to increase the limit"))), s)) ∧
  (¬4300 < d.length → K (Decimal d))
theorem intOf_iff {d w s y} {K : Nat → Prop} {k : Nat → S → R V} (h : ∀ n, K n ↔ y = k n s) : IntOf d s y K ↔ y = Then (intOf d w s) k := by
  unfold intOf IntOf; rw [decimal_eq, Nat.zero_mul, Nat.zero_add, ite_run, then_ite]; exact if_iff Iff.rfl (h _)
/-- The escape that was given, or that of self -/
def EscapeBy (escape : V) (t : T) (w : World) (s : S) (y : R V) (K : T → S → Prop) : Prop := (escape.truth = true → Told "call" [escape, .str t] w s y K) ∧ (¬escape.truth = true → Told "self.escape" [.str t] w s y K)
theorem escapeBy_iff {e t w s y} {K : T → S → Prop} {k : T → S → R V} (h : ∀ t s, K t s ↔ y = k t s) : EscapeBy e t w s y K ↔ y = Then (escapeBy e t w s) k := by
  unfold escapeBy EscapeBy; rw [ite_run, then_ite]; exact if_iff (told_iff_ h) (told_iff_ h)
/-- An address is a link to itself, with its quotes escaped; a number one to the document, a PEP with at least four digits; a name in front of a ( is looked up with the methods, and without self. also with the functions and classes; without a ( an attribute of self is strong, and another name is looked up in the classes. -/
def MarkOne (escape funcs classes methods : V) (k : Tok) (post : T) (w : World) (s : S) (y : R V) (K : T → S → Prop) : Prop := match k with
  | .url all => EscapeBy escape all w s y fun u s => ∀ q, q = (u.flatMap fun c => if c = 34 then cs "&quot;" else [c]) → K (cs "<a href=\"" ++ (q ++ (cs "\">" ++ (q ++ cs "</a>")))) s
  | .rfc all d => IntOf d s y fun n => EscapeBy escape all w s y fun u s => K (cs "<a href=\"" ++ ((cs "https://www.rfc-editor.org/rfc/rfc" ++ (Bd.num n ++ cs ".txt")) ++ (cs "\">" ++ (u ++ cs "</a>")))) s
  | .pep all d => IntOf d s y fun n => EscapeBy escape all w s y fun u s => K (cs "<a href=\"" ++ ((cs "https://peps.python.org/pep-" ++ ((List.replicate (4 - (Bd.num n).length) 48 ++ Bd.num n) ++ cs "/")) ++ (cs "\">" ++ (u ++ cs "</a>")))) s
  | .own n => (post.head? = some 40 → Told "self.namelink" [.str n, methods] w s y fun l s => K (cs "self." ++ l) s) ∧ (¬post.head? = some 40 → K (cs "self.<strong>" ++ (n ++ cs "</strong>")) s)
  | .name n => (post.head? = some 40 → Told "self.namelink" [.str n, methods, funcs, classes] w s y K) ∧ (¬post.head? = some 40 → Told "self.namelink" [.str n, classes] w s y K)
theorem markOne_iff {e f c m k p w s y} {K : T → S → Prop} {q : T → S → R V} (h : ∀ t s, K t s ↔ y = q t s) : MarkOne e f c m k p w s y K ↔ y = Then (markOne e f c m k p w s) q := by
  have cl : called p = true ↔ p.head? = some 40 := by unfold called; simp
  cases k with
  | url a => unfold MarkOne markOne; simp only [bind_run, then_then, pure_run, then_ok, forall_eq]; exact escapeBy_iff fun _ _ => h _ _
  | rfc a d => unfold MarkOne markOne; simp only [bind_run, then_then, pure_run, then_ok]; exact intOf_iff fun _ => escapeBy_iff fun _ _ => h _ _
  | pep a d => unfold MarkOne markOne; simp only [bind_run, then_then, pure_run, then_ok]; exact intOf_iff fun _ => escapeBy_iff fun _ _ => h _ _
  | own n => unfold MarkOne markOne; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok, cl]; exact if_iff (told_iff_ fun _ _ => h _ _) (h _ _)
  | name n => unfold MarkOne markOne; simp only [ite_run, then_ite, cl]; exact if_iff (told_iff_ h) (told_iff_ h)
def MarkAll (escape funcs classes methods : V) (last : T) (w : World) (y : R V) : List (T × Tok × T) → T → S → Prop
  | [], a, s => EscapeBy escape last w s y fun e s => y = (.ok (.str (a ++ e)), s)
  | (pre, k, post) :: l, a, s => EscapeBy escape pre w s y fun e s => MarkOne escape funcs classes methods k post w s y fun m s => MarkAll escape funcs classes methods last w y l (a ++ (e ++ m)) s
theorem markAll_iff {e f c m last w y} : ∀ l a s, MarkAll e f c m last w y l a s ↔ y = markAll e f c m last l a w s
  | [], a, s => by unfold MarkAll markAll; rw [bind_run]; exact escapeBy_iff fun _ _ => Iff.rfl
  | (pre, k, post) :: l, a, s => by unfold MarkAll markAll; simp only [bind_run]; exact escapeBy_iff fun _ _ => markOne_iff fun _ _ => markAll_iff l _ _
/-- The text in front of each find is escaped, also when it is empty, and so is the rest. -/
def MarkupAt (t escape funcs classes methods : V) (w : World) (s : S) (y : R V) : Prop := TextOr t noStr s y fun t => ∀ l last, Found false t l last → MarkAll escape funcs classes methods last w y l [] s
theorem markup_iff {t e f c m w s y} : MarkupAt t e f c m w s y ↔ y = markup t e f c m w s := by
  unfold markup MarkupAt; rw [bind_run]
  refine textOr_iff fun t => ?_
  have q := fun l last => (foundA_nil (p := false) (t := t) (l := l) (last := last)).symm.trans (scan_iff _ false [] t (Nat.lt_succ_self _) l last)
  rw [← markAll_iff]
  exact ⟨fun h => h _ _ ((q _ _).2 rfl), fun h l last f => by have := (q _ _).1 f; rw [← show l = _ from congrArg Prod.fst this, ← show last = _ from congrArg Prod.snd this] at h; exact h⟩
end PyLean.TextLibs.Pdb.Out.Dt.Pd
