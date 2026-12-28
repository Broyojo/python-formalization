import PyLean.TextLibs.Em.QuoLaw
import PyLean.TextLibs.Em.B64Law

/-! `decode_header` (Lib/email/header.py:59-156) on texts and on Header objects, the regular expression `ecre` (:34-43) included -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Em.Dec

open PyLean PyLean.TextLibs.Em PyLean.TextLibs.Binascii
open PyLean.UnicodeObj (isSpace isLinebreak)

abbrev Str := List Nat

/-! ### `ecre` -/
/-- `.*?\?=`: the text up to the first `?=`, and what stands behind it; `.` takes no LF -/
def payload : Str → Option (Str × Str)
  | [] => none
  | c :: t => if c = 63 ∧ t.head? = some 61 then some ([], t.drop 1) else if c = 10 then none else (payload t).map fun q => (c :: q.1, q.2)
def isEnc (c : Nat) : Bool := c == 113 || c == 81 || c == 98 || c == 66
/-- `ecre.match(t)`: charset, encoding and text, and what stands behind the match -/
def ecreAt (t : Str) : Option ((Str × Nat × Str) × Str) :=
  if t.take 2 = [61, 63] then
    let r := t.drop 2
    let cs := r.takeWhile (· != 63)
    match r.drop cs.length with
    | 63 :: e :: 63 :: u => if isEnc e then (payload u).map fun q => ((cs, e, q.1), q.2) else none
    | _ => none
  else none
/-- `ecre.search(t)` -/
def ecreIn : Str → Bool
  | [] => false
  | c :: t => (ecreAt (c :: t)).isSome || ecreIn t
/-- `ecre.split(t)`: a text without a match, and then for each match its three groups and the text behind it; n is above the length -/
def ecreSplit : Nat → Str → List Str
  | 0, t => [t]
  | _, [] => [[]]
  | n + 1, c :: t => match ecreAt (c :: t) with
    | some (g, r) => [] :: g.1 :: [g.2.1] :: g.2.2 :: ecreSplit n r
    | none => match ecreSplit n t with
      | p :: ps => (c :: p) :: ps
      | [] => [[c]]

/-! ### The body -/
/-- A member of `words`: the text, the encoding and the charset, None for text that is not encoded -/
structure W where
  text : Str
  enc : Option Str := none
  cs : Option Str := none
  deriving DecidableEq, Repr
/-- `while parts:` (:97-108) -/
def lineWords : Bool → List Str → List W
  | _, [] => []
  | first, u :: ps =>
    let u := if first then Email.lstrip u else u
    (if u ≠ [] then [⟨u, none, none⟩] else []) ++ match ps with
      | c :: e :: t :: ps => ⟨t, some (Email.lower e), some (Email.lower c)⟩ :: lineWords false ps
      | _ => []
def isSpaceT (t : Str) : Bool := t != [] && t.all isSpace
/-- `if n>1 and w[1] and words[n-2][1] and words[n-1][0].isspace(): droplist.append(n-1)` (:112-114) -/
def droplist (ws : List W) : List Nat := (List.range ws.length).filterMap fun n =>
  let at_ := fun i => ws.getD i ⟨[], none, none⟩
  if n > 1 ∧ (at_ n).enc.isSome ∧ (at_ (n - 2)).enc.isSome ∧ isSpaceT (at_ (n - 1)).text = true then some (n - 1) else none
/-- `for d in reversed(droplist): del words[d]` -/
def dropAll (ws : List W) : List W := (droplist ws).reverse.foldl (fun l d => l.eraseIdx d) ws
/-- the errors that leave the function -/
inductive Err | parse (m : String) | other (e : PyExc)
  deriving DecidableEq, Repr
/-- `email.quoprimime.header_decode(t)` -/
def qText (t : Str) : Str := subQ (replT [95] [32] t.length t)
/-- `encoded_string += '==='[:4 - paderr]` -/
def padded (t : Str) : Str := if t.length % 4 ≠ 0 then t ++ ([61, 61, 61] : Str).take (4 - t.length % 4) else t
/-- One word as bytes and charset (:123-147, and `bytes(word, 'raw-unicode-escape')` at :139-140 for a text) -/
def decodeW (w : W) : Except Err (List Nat × Option Str) :=
  match w.enc with
  | none => .ok (rawEsc w.text, w.cs)
  | some e =>
    if e = [113] then .ok (rawEsc (qText w.text), w.cs)
    else if e = [98] then
      if padded w.text = [] then .ok ([], w.cs)
      else match a2bB64 (.bytes (rawEsc (padded w.text))) none true .absent none false with
        | .ok d => .ok (d, w.cs)
        | .error _ => .error (.parse "Base64 decoding error")
    else .error (.other (.assertionError "Unexpected encoding"))
def decodeAll : List W → Except Err (List (List Nat × Option Str))
  | [] => .ok []
  | w :: ws => match decodeW w with
    | .ok d => (decodeAll ws).map (d :: ·)
    | .error e => .error e
/-- The last loop (:137-153), with last_word and last_charset -/
def collapse : Option (List Nat) → Option Str → List (List Nat × Option Str) → List (Option (List Nat) × Option Str)
  | w, c, [] => [(w, c)]
  | none, _, (d, c) :: r => collapse (some d) c r
  | some w, l, (d, c) :: r =>
    if c ≠ l then (some w, l) :: collapse (some d) c r
    else if l = none then collapse (some (w ++ 32 :: d)) l r
    else collapse (some (w ++ d)) l r
/-- A str, or a Header with its chunks: texts and `str(charset)` -/
inductive Arg | text (t : Str) | header (chunks : List (Str × Str))
/-- What the first member of a pair is -/
inductive Word | str (t : Str) | bytes (d : Option (List Nat))
  deriving DecidableEq, Repr
/-- `[(_charset._encode(s, c), c) for s, c in header._chunks]`; `codec s c` is `_encode(s, c)` -/
def encodeAll (codec : Str → Str → Except PyExc (List Nat)) : List (Str × Str) → Except Err (List (Word × Option Str))
  | [] => .ok []
  | (s, c) :: r => match codec s c with
    | .ok d => (encodeAll codec r).map ((.bytes (some d), some c) :: ·)
    | .error e => .error (.other e)
def decodeHeader (codec : Str → Str → Except PyExc (List Nat)) : Arg → Except Err (List (Word × Option Str))
  | .header cs => encodeAll codec cs
  | .text h =>
    if ecreIn h = false then .ok [(.str h, none)] else
    let words := (linesT h).flatMap fun l => lineWords true (ecreSplit (l.length + 1) l)
    (decodeAll (dropAll words)).map fun ds => (collapse none none ds).map fun q => (.bytes q.1, q.2)

/-! ### What it says -/
/-- t begins with an encoded word: `=?`, a charset without `?`, `?`, q or b, `?`, and a text without a line feed and without `?=`, up to `?=` -/
inductive EW : Str → Str → Nat → Str → Str → Prop
  | mk (c : Str) (e : Nat) (p r : Str) : 63 ∉ c → isEnc e = true → 10 ∉ p → (∀ a b, p ++ [63] ≠ a ++ 63 :: 61 :: b) → EW (61 :: 63 :: (c ++ 63 :: e :: 63 :: (p ++ 63 :: 61 :: r))) c e p r
/-- No encoded word begins in the text p where r stands behind it -/
def Clear (p r : Str) : Prop := ∀ a b, p = a ++ b → b ≠ [] → ¬ ∃ c e t u, EW (b ++ r) c e t u
def plainW (t : Str) : List W := if t = [] then [] else [⟨t, none, none⟩]
/-- A line as words: text and encoded words in turn, each encoded word as far to the left as one begins; white space at the start of the line is left out -/
inductive Line : Bool → Str → List W → Prop
  | last (first : Bool) (p : Str) : Clear p [] → Line first p (plainW (if first then Email.lstrip p else p))
  | word (first : Bool) (p v c : Str) (e : Nat) (t r : Str) (ws : List W) : Clear p v → EW v c e t r → Line false r ws →
      Line first (p ++ v) (plainW (if first then Email.lstrip p else p) ++ ⟨t, some (Email.lower [e]), some (Email.lower c)⟩ :: ws)
/-- The words of all lines together -/
inductive Lines : List Str → List W → Prop
  | nil : Lines [] []
  | cons (l : Str) (ls : List Str) (a b : List W) : Line true l a → Lines ls b → Lines (l :: ls) (a ++ b)
/-- Without the words that are only white space and stand between two encoded ones (`prev`: the word in front is encoded) -/
def kept : Bool → List W → List W
  | _, [] => []
  | prev, w :: ws => if prev = true ∧ isSpaceT w.text = true ∧ (ws.head?.bind (·.enc)).isSome = true then kept w.enc.isSome ws else w :: kept w.enc.isSome ws
/-- The pairs: the bytes of neighbours with the same charset are one pair, where text that was not encoded has a blank between its parts -/
def join (c : Option Str) : List (List Nat) → List Nat
  | [] => []
  | [d] => d
  | d :: ds => d ++ (if c = none then [32] else []) ++ join c ds
inductive Runs : List (List Nat × Option Str) → List (List Nat × Option Str) → Prop
  | nil : Runs [] []
  | run (c : Option Str) (ds : List (List Nat)) (l R : List (List Nat × Option Str)) : ds ≠ [] → Runs l R → l.head?.map (·.2) ≠ some c → Runs (ds.map (·, c) ++ l) ((join c ds, c) :: R)
/-- The result for a str -/
inductive Read (h : Str) : Except Err (List (Word × Option Str)) → Prop
  | plain : (∀ a b, h = a ++ b → ¬ ∃ c e t u, EW b c e t u) → Read h (.ok [(.str h, none)])
  | ok ws ds R : (∃ a b c e t u, h = a ++ b ∧ EW b c e t u) → Lines (linesT h) ws → decodeAll (kept false ws) = .ok ds → Runs ds R → Read h (.ok (R.map fun q => (.bytes (some q.1), q.2)))
  | err ws w a b : (∃ a b c e t u, h = a ++ b ∧ EW b c e t u) → Lines (linesT h) ws → kept false ws = a ++ w :: b → (∀ x ∈ a, ∃ d, decodeW x = .ok d) → decodeW w = .error (.parse "Base64 decoding error") → Read h (.error (.parse "Base64 decoding error"))
abbrev Fn := (Str → Str → Except PyExc (List Nat)) → Arg → Except Err (List (Word × Option Str))
/-- Each str has one reading and f gives it; for a Header the chunks are encoded in their order up to the first that cannot be -/
def DecodeLaw (f : Fn) : Prop := ∀ codec,
  (∀ h, (∃ R, Read h R) ∧ ∀ R, Read h R → f codec (.text h) = R) ∧
  (∀ (l : List (Str × Str)) (ds : List (List Nat)), l.map (fun q => codec q.1 q.2) = ds.map .ok → f codec (.header l) = .ok (List.zipWith (fun q d => (.bytes (some d), some q.2)) l ds)) ∧
  (∀ (l r : List (Str × Str)) q e, (∀ x ∈ l, ∃ d, codec x.1 x.2 = .ok d) → codec q.1 q.2 = .error e → f codec (.header (l ++ q :: r)) = .error (.other e))

/-! ### `ecre` finds encoded words -/
theorem payload_some : ∀ {u p r : Str}, payload u = some (p, r) ↔ u = p ++ 63 :: 61 :: r ∧ 10 ∉ p ∧ ∀ a b, p ++ [63] ≠ a ++ 63 :: 61 :: b := by
  have no : ∀ {c : Nat} {p : Str}, (∀ a b, c :: p ++ [63] ≠ a ++ 63 :: 61 :: b) ↔ ¬ (c = 63 ∧ (p ++ [63]).head? = some 61) ∧ ∀ a b, p ++ [63] ≠ a ++ 63 :: 61 :: b := by
    intro c p; constructor
    · intro h; refine ⟨fun ⟨h1, h2⟩ => ?_, fun a b e => h (c :: a) b (by simp [e])⟩
      cases hp : p ++ [63] with
      | nil => simp at hp
      | cons x y => rw [hp] at h2; have : x = 61 := by simpa using h2
                    exact h [] y (by simp [h1, hp, this])
    · rintro ⟨h1, h2⟩ a b e
      cases a with
      | nil => simp only [List.nil_append, List.cons_append, List.cons.injEq] at e; exact h1 ⟨e.1, by rw [e.2]; rfl⟩
      | cons x a => simp only [List.cons_append, List.cons.injEq] at e; exact h2 a b e.2
  intro u
  induction u with
  | nil => intro p r; simp [payload]
  | cons c t ih =>
    intro p r
    rw [payload]
    by_cases h : c = 63 ∧ t.head? = some 61
    · rw [if_pos h]
      obtain ⟨rfl, h2⟩ := h
      obtain ⟨t, rfl⟩ : ∃ s, t = 61 :: s := by cases t with
        | nil => cases h2
        | cons x s => have : x = 61 := by simpa using h2
                      exact ⟨s, by rw [this]⟩
      constructor
      · intro e; simp only [List.drop_succ_cons, List.drop_zero, Option.some.injEq, Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
        exact ⟨rfl, by simp, fun a b e => by have := congrArg List.length e; simp at this; omega⟩
      · rintro ⟨e, h10, hn⟩
        cases p with
        | nil => simp at e; simp [e]
        | cons x p =>
          simp only [List.cons_append, List.cons.injEq] at e
          exfalso; refine (no.1 hn).1 ⟨e.1.symm, ?_⟩
          cases p with
          | nil => simp at e
          | cons y p => have := e.2; simp only [List.cons_append, List.cons.injEq] at this; simp [this.1.symm]
    · rw [if_neg h]
      by_cases h10 : c = 10
      · rw [if_pos h10]; constructor
        · intro e; cases e
        · rintro ⟨e, h1, _⟩; subst h10
          cases p with
          | nil => simp at e
          | cons x p => simp only [List.cons_append, List.cons.injEq] at e; exact absurd (.head _) (e.1 ▸ h1)
      · rw [if_neg h10]
        constructor
        · intro e
          cases q : payload t with
          | none => rw [q] at e; cases e
          | some z =>
            rw [q] at e; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
            obtain ⟨h1, h2, h3⟩ := (ih (p := z.1) (r := z.2)).1 q
            refine ⟨by rw [h1]; simp, by simp [Ne.symm h10, h2], no.2 ⟨fun ⟨a, b⟩ => h ⟨a, ?_⟩, h3⟩⟩
            rw [h1]; cases hz : z.1 with
            | nil => rw [hz] at b; simp at b
            | cons x y => rw [hz] at b; simpa using b
        · rintro ⟨e, h1, h2⟩
          cases p with
          | nil => simp only [List.nil_append, List.cons.injEq] at e; exact absurd ⟨e.1, by rw [e.2]; rfl⟩ h
          | cons x p =>
            simp only [List.cons_append, List.cons.injEq] at e; obtain ⟨rfl, e⟩ := e
            rw [(ih (p := p) (r := r)).2 ⟨e, fun h => h1 (.tail _ h), (no.1 h2).2⟩]; rfl
theorem take_ne {c r : Str} (h : 63 ∉ c) : (c ++ 63 :: r).takeWhile (· != 63) = c := by
  rw [List.takeWhile_append_of_pos fun x hx => by simp; rintro rfl; exact h hx]; simp
theorem ecreAt_iff {t c p r : Str} {e : Nat} : ecreAt t = some ((c, e, p), r) ↔ EW t c e p r := by
  constructor
  · intro h
    unfold ecreAt at h
    split at h
    · next h2 =>
      obtain ⟨w, rfl⟩ : ∃ w, t = 61 :: 63 :: w := by
        match t, h2 with
        | a :: b :: w, h => have e : [a, b] = [61, 63] := h; cases e; exact ⟨w, rfl⟩
      simp only [List.drop_succ_cons, List.drop_zero] at h
      split at h
      · next e' u hd =>
        split at h
        · next he =>
          cases q : payload u with
          | none => rw [q] at h; cases h
          | some z =>
            rw [q] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := h
            obtain ⟨h1, h3, h4⟩ := payload_some.1 (show payload u = some (z.1, z.2) from q)
            have : w = w.takeWhile (· != 63) ++ 63 :: e' :: 63 :: (z.1 ++ 63 :: 61 :: z.2) := by
              conv => lhs; rw [← List.take_append_drop (w.takeWhile (· != 63)).length w]
              rw [hd, h1]; congr 1
              have := List.takeWhile_append_dropWhile (p := (· != 63)) (l := w)
              have := congrArg (List.take (w.takeWhile (· != 63)).length) this
              rw [List.take_left] at this; exact this.symm
            have k : 63 ∉ w.takeWhile (· != 63) := fun hh => by
              have : ∀ (l : Str), 63 ∉ l.takeWhile (· != 63) := by
                intro l; induction l with
                | nil => simp
                | cons x l ih => rw [List.takeWhile_cons]; split
                                 · next q => simp at q; simp [Ne.symm q, ih]
                                 · simp
              exact this _ hh
            generalize w.takeWhile (· != 63) = c at this k
            subst this
            exact .mk c e' z.1 z.2 k he h3 h4
        · cases h
      · cases h
    · cases h
  · rintro ⟨_, _, _, _, h1, h2, h3, h4⟩
    unfold ecreAt; rw [if_pos (by rfl)]
    simp only [List.drop_succ_cons, List.drop_zero, take_ne h1, List.drop_left, h2, if_true]
    rw [payload_some.2 ⟨rfl, h3, h4⟩]; rfl
theorem ecreAt_none {t : Str} : ecreAt t = none ↔ ¬ ∃ c e p r, EW t c e p r := by
  constructor
  · rintro h ⟨c, e, p, r, w⟩; rw [ecreAt_iff.2 w] at h; cases h
  · intro h; cases q : ecreAt t with
    | none => rfl
    | some z => exact absurd ⟨_, _, _, _, ecreAt_iff.1 (show ecreAt t = some ((z.1.1, z.1.2.1, z.1.2.2), z.2) from q)⟩ h
theorem ew_ne {c e p r} (h : EW [] c e p r) : False := by cases h
theorem ecreIn_iff : ∀ {h : Str}, ecreIn h = true ↔ ∃ a b c e t u, h = a ++ b ∧ EW b c e t u := by
  intro h
  induction h with
  | nil => simp only [ecreIn, Bool.false_eq_true, false_iff]; rintro ⟨a, b, c, e, t, u, h, w⟩
           have := (List.append_eq_nil_iff.1 h.symm).2; subst this; exact ew_ne w
  | cons x h ih =>
    rw [ecreIn, Bool.or_eq_true, ih]
    constructor
    · rintro (h1 | ⟨a, b, c, e, t, u, rfl, w⟩)
      · obtain ⟨z, h1⟩ := Option.isSome_iff_exists.1 h1
        exact ⟨[], _, _, _, _, _, rfl, ecreAt_iff.1 (show ecreAt _ = some ((z.1.1, z.1.2.1, z.1.2.2), z.2) from h1)⟩
      · exact ⟨x :: a, b, c, e, t, u, rfl, w⟩
    · rintro ⟨a, b, c, e, t, u, h1, w⟩
      cases a with
      | nil => left; rw [show x :: h = b from h1, ecreAt_iff.2 w]; rfl
      | cons y a => simp only [List.cons_append, List.cons.injEq] at h1; exact .inr ⟨a, b, c, e, t, u, h1.2, w⟩

/-! ### The words of a line -/
theorem clear_cons {x : Nat} {p r : Str} : Clear (x :: p) r ↔ ecreAt (x :: p ++ r) = none ∧ Clear p r := by
  rw [ecreAt_none]; constructor
  · intro h; exact ⟨h [] _ rfl (by simp), fun a b e n => h (x :: a) b (by rw [e]; rfl) n⟩
  · rintro ⟨h1, h2⟩ a b e n
    cases a with
    | nil => simp only [List.nil_append] at e; subst e; exact h1
    | cons y a => simp only [List.cons_append, List.cons.injEq] at e; exact h2 a b e.2 n
theorem ew_len {t c p r : Str} {e : Nat} (h : EW t c e p r) : r.length < t.length ∧ t ≠ [] := by cases h; simp; omega
theorem split_last : ∀ {n : Nat} {p : Str}, p.length < n → Clear p [] → ecreSplit n p = [p]
  | 0, _, h, _ => by omega
  | n + 1, [], _, _ => rfl
  | n + 1, x :: p, h, c => by
    have ⟨a, b⟩ := clear_cons.1 c
    rw [List.append_nil] at a
    rw [ecreSplit, a]; simp only [split_last (n := n) (p := p) (by simpa using h) b]
theorem split_word : ∀ {n : Nat} {p v c t r : Str} {e : Nat}, (p ++ v).length < n → Clear p v → EW v c e t r → ∃ m, r.length < m ∧ ecreSplit n (p ++ v) = p :: c :: [e] :: t :: ecreSplit m r
  | 0, _, _, _, _, _, _, h, _, _ => by omega
  | n + 1, [], v, c, t, r, e, h, _, w => by
    have l := ew_len w
    cases v with
    | nil => exact absurd rfl l.2
    | cons x v => exact ⟨n, by simp at h l; omega, by rw [List.nil_append, ecreSplit, ecreAt_iff.2 w]⟩
  | n + 1, x :: p, v, c, t, r, e, h, k, w => by
    have ⟨a, b⟩ := clear_cons.1 k
    obtain ⟨m, h1, h2⟩ := split_word (n := n) (p := p) (by simp at h ⊢; omega) b w
    exact ⟨m, h1, by rw [List.cons_append, ecreSplit, show ecreAt (x :: (p ++ v)) = none from a]; simp only [h2]⟩
theorem line_ok {first : Bool} {l : Str} {ws : List W} (h : Line first l ws) : ∀ n, l.length < n → lineWords first (ecreSplit n l) = ws := by
  induction h with
  | last first p c => intro n h; rw [split_last h c]; simp [lineWords, plainW]
  | word first p v c e t r ws k w _ ih =>
    intro n h
    obtain ⟨m, h1, h2⟩ := split_word h k w
    rw [h2, lineWords]; simp only [ih m h1]; congr 1; simp [plainW]
theorem line_ex : ∀ (n : Nat) (first : Bool) (l : Str), l.length < n → ∃ ws, Line first l ws := by
  have cut : ∀ l : Str, Clear l [] ∨ ∃ p v c e t r, l = p ++ v ∧ Clear p v ∧ EW v c e t r := by
    intro l; induction l with
    | nil => exact .inl fun a b e n => absurd (List.append_eq_nil_iff.1 e.symm).2 n
    | cons x l ih =>
      cases q : ecreAt (x :: l) with
      | some z => exact .inr ⟨[], _, _, _, _, _, rfl, fun a b e n => absurd (List.append_eq_nil_iff.1 e.symm).2 n, ecreAt_iff.1 (show ecreAt _ = some ((z.1.1, z.1.2.1, z.1.2.2), z.2) from q)⟩
      | none =>
        rcases ih with h | ⟨p, v, c, e, t, r, rfl, h, w⟩
        · exact .inl (clear_cons.2 ⟨by rw [List.append_nil]; exact q, h⟩)
        · exact .inr ⟨x :: p, v, c, e, t, r, rfl, clear_cons.2 ⟨q, h⟩, w⟩
  intro n
  induction n with
  | zero => intro _ _ h; omega
  | succ n ih =>
    intro first l h
    rcases cut l with k | ⟨p, v, c, e, t, r, rfl, k, w⟩
    · exact ⟨_, .last first l k⟩
    · obtain ⟨ws, hw⟩ := ih false r (by have := ew_len w; simp at h; omega)
      exact ⟨_, .word first p v c e t r ws k w hw⟩
theorem lines_ok {ls : List Str} {ws : List W} (h : Lines ls ws) : (ls.flatMap fun l => lineWords true (ecreSplit (l.length + 1) l)) = ws := by
  induction h with
  | nil => rfl
  | cons l ls a b h _ ih => rw [List.flatMap_cons, ih, line_ok h _ (Nat.lt_succ_self _)]
theorem lines_ex : ∀ ls : List Str, ∃ ws, Lines ls ws
  | [] => ⟨[], .nil⟩
  | l :: ls => by obtain ⟨a, h⟩ := line_ex _ true l (Nat.lt_succ_self _); obtain ⟨b, h2⟩ := lines_ex ls; exact ⟨_, .cons l ls a b h h2⟩

/-! ### The blank words -/
def drops : Bool → List W → List Nat
  | _, [] => []
  | prev, w :: ws => (if prev = true ∧ isSpaceT w.text = true ∧ (ws.head?.bind (·.enc)).isSome = true then [0] else []) ++ (drops w.enc.isSome ws).map (· + 1)
def at_ (ws : List W) (i : Nat) : W := ws.getD i ⟨[], none, none⟩
def G (prev : Bool) (ws : List W) (i : Nat) : Option Nat :=
  if (match i with | 0 => prev | i + 1 => (at_ ws i).enc.isSome) = true ∧ isSpaceT (at_ ws i).text = true ∧ (at_ ws (i + 1)).enc.isSome = true then some i else none
theorem opt_if (p : Prop) [Decidable p] (a : Nat) : (if p then some (a + 1) else none) = (if p then some a else none).map (· + 1) := by split <;> rfl
theorem drops_G : ∀ (prev : Bool) (ws : List W), (List.range ws.length).filterMap (G prev ws) = drops prev ws
  | _, [] => rfl
  | prev, w :: ws => by
    rw [List.length_cons, List.range_succ_eq_map, List.filterMap_cons, List.filterMap_map, drops, ← drops_G _ ws]
    have h : ∀ i, (G prev (w :: ws) ∘ Nat.succ) i = (G w.enc.isSome ws i).map (· + 1) := by
      intro i; unfold G; cases i <;> (simp only [at_, Function.comp, List.getD_cons_succ, List.getD_cons_zero]; exact opt_if _ _)
    have h0 : G prev (w :: ws) 0 = if prev = true ∧ isSpaceT w.text = true ∧ (ws.head?.bind (·.enc)).isSome = true then some 0 else none := by
      unfold G; cases ws with
      | nil => simp [at_]
      | cons x t => simp only [at_, List.getD_cons_succ, List.getD_cons_zero, List.head?_cons, Option.bind_some]; congr
    have h1 : List.filterMap (G prev (w :: ws) ∘ Nat.succ) (List.range ws.length) = ((List.range ws.length).filterMap (G w.enc.isSome ws)).map (· + 1) := by
      rw [List.map_filterMap]; exact congrArg (fun f => List.filterMap f _) (funext h)
    rw [h1, h0]; split
    · next q => split at q
                · cases q
                · next hh => rw [if_neg hh]; rfl
    · next q => split at q
                · next hh => cases q; rw [if_pos hh]; rfl
                · cases q
def dF (ws : List W) (n : Nat) : Option Nat := if n > 1 ∧ (at_ ws n).enc.isSome ∧ (at_ ws (n - 2)).enc.isSome ∧ isSpaceT (at_ ws (n - 1)).text = true then some (n - 1) else none
theorem droplist_eq (ws : List W) : droplist ws = drops false ws := by
  rw [← drops_G]
  show List.filterMap (dF ws) (List.range ws.length) = _
  cases h : ws.length with
  | zero => rfl
  | succ m =>
    rw [List.range_succ_eq_map, List.filterMap_cons, List.filterMap_map]
    have z : dF ws 0 = none := if_neg (by rintro ⟨h, _⟩; exact absurd h (by decide))
    rw [z]; dsimp only
    have last : G false ws m = none := by unfold G; rw [if_neg]; simp [at_, List.getD_eq_getElem?_getD, List.getElem?_eq_none (show ws.length ≤ m + 1 by omega)]
    rw [← List.range_succ_eq_map, List.range_succ, List.filterMap_append]
    simp only [List.filterMap_cons, last, List.filterMap_nil, List.append_nil]
    refine congrArg (fun f => List.filterMap f _) (funext fun i => ?_)
    unfold G dF; cases i with
    | zero => show (if _ then _ else _) = (if _ then _ else _); rw [if_neg (by rintro ⟨h, _⟩; exact absurd h (by decide)), if_neg (by rintro ⟨h, _⟩; cases h)]
    | succ i => simp [Function.comp, at_, and_comm, and_assoc, and_left_comm]
theorem erase_tail (w : W) : ∀ (l : List Nat) (ws : List W), (l.map (· + 1)).foldl (fun l d => l.eraseIdx d) (w :: ws) = w :: l.foldl (fun l d => l.eraseIdx d) ws
  | [], _ => rfl
  | i :: l, ws => by simp only [List.map_cons, List.foldl_cons, List.eraseIdx_cons_succ]; exact erase_tail w l _
theorem drop_kept : ∀ (prev : Bool) (ws : List W), (drops prev ws).reverse.foldl (fun l d => l.eraseIdx d) ws = kept prev ws
  | _, [] => rfl
  | prev, w :: ws => by
    rw [drops, List.reverse_append, List.foldl_append, ← List.map_reverse, erase_tail, drop_kept _ ws, kept]
    split <;> simp
theorem dropAll_eq (ws : List W) : dropAll ws = kept false ws := by unfold dropAll; rw [droplist_eq, drop_kept]

/-! ### The pairs -/
theorem join_step (c : Option Str) (w d : List Nat) (ds) : join c (w :: d :: ds) = join c ((if c = none then w ++ 32 :: d else w ++ d) :: ds) := by
  cases ds <;> (by_cases h : c = none <;> simp [join, h])
def rest_ : List (List Nat × Option Str) → List (Option (List Nat) × Option Str) | [] => [] | (d, c) :: r => collapse (some d) c r
theorem collapse_run (c : Option Str) (l : List (List Nat × Option Str)) (hl : l.head?.map (·.2) ≠ some c) : ∀ (ds : List (List Nat)) (w : List Nat),
    collapse (some w) c (ds.map (·, c) ++ l) = (some (join c (w :: ds)), c) :: rest_ l
  | [], w => by
    cases l with
    | nil => simp [collapse, join, rest_]
    | cons x l => obtain ⟨d, c'⟩ := x
                  have : c' ≠ c := by simpa using hl
                  simp [collapse, join, rest_, this]
  | d :: ds, w => by
    rw [join_step]
    simp only [List.map_cons, List.cons_append, collapse, ne_eq, not_true, if_false]
    by_cases h : c = none
    · simp only [h, if_true]; have := collapse_run c l hl ds (w ++ 32 :: d); rw [h] at this; exact this
    · simp only [h, if_false]; exact collapse_run c l hl ds (w ++ d)
theorem runs_rest {ds R} (h : Runs ds R) : rest_ ds = R.map fun q => (some q.1, q.2) := by
  induction h with
  | nil => rfl
  | run c ds l R hd _ hl ih =>
    cases ds with
    | nil => exact absurd rfl hd
    | cons d ds => show collapse (some d) c (ds.map (·, c) ++ l) = _; rw [collapse_run c l hl, ih]; rfl
theorem collapse_runs {ds R} (h : Runs ds R) (hd : ds ≠ []) : collapse none none ds = R.map fun q => (some q.1, q.2) := by
  rw [← runs_rest h]; cases ds with
  | nil => exact absurd rfl hd
  | cons x ds => rfl
theorem runs_ex : ∀ ds, ∃ R, Runs ds R
  | [] => ⟨_, .nil⟩
  | (d, c) :: l => by
    obtain ⟨R, h⟩ := runs_ex l
    by_cases e : l.head?.map (·.2) = some c
    · cases h with
      | nil => simp at e
      | run c' ds l' R' hd hr hl =>
        have : c' = c := by cases ds with
          | nil => exact absurd rfl hd
          | cons x ds => simpa using e
        subst this
        exact ⟨_, .run c' (d :: ds) l' R' (by simp) hr hl⟩
    · exact ⟨_, .run c [d] l R (by simp) h e⟩

/-! ### Every text has a reading -/
def Known (w : W) : Prop := w.enc = none ∨ w.enc = some [113] ∨ w.enc = some [98]
theorem lower_enc {e : Nat} (h : isEnc e = true) : Email.lower [e] = [113] ∨ Email.lower [e] = [98] := by
  have : e = 113 ∨ e = 81 ∨ e = 98 ∨ e = 66 := by simpa [isEnc, or_assoc] using h
  rcases this with rfl | rfl | rfl | rfl
  · left; decide +kernel
  · left; decide +kernel
  · right; decide +kernel
  · right; decide +kernel
theorem line_known {first l ws} (h : Line first l ws) : ∀ w ∈ ws, Known w := by
  have P : ∀ t, ∀ w ∈ plainW t, Known w := by intro t w h; unfold plainW at h; split at h; cases h; rw [List.mem_singleton.1 h]; exact .inl rfl
  induction h with
  | last first p _ => exact P _
  | word first p v c e t r ws k w _ ih =>
    intro x hx
    rcases List.mem_append.1 hx with h | h
    · exact P _ _ h
    · rcases List.mem_cons.1 h with rfl | h
      · cases w with | mk _ _ _ _ _ he _ _ => rcases lower_enc he with h | h <;> simp [Known, h]
      · exact ih x h
theorem lines_known {ls ws} (h : Lines ls ws) : ∀ w ∈ ws, Known w := by
  induction h with
  | nil => simp
  | cons l ls a b h _ ih => intro w hw; rcases List.mem_append.1 hw with q | q; exact line_known h w q; exact ih w q
theorem kept_sub : ∀ (prev : Bool) (ws : List W), ∀ w ∈ kept prev ws, w ∈ ws
  | _, [], _, h => h
  | prev, x :: ws, w, h => by
    rw [kept] at h; split at h
    · exact .tail _ (kept_sub _ ws w h)
    · rcases List.mem_cons.1 h with rfl | h
      · exact .head _
      · exact .tail _ (kept_sub _ ws w h)
theorem known_err {w : W} (h : Known w) {e} (d : decodeW w = .error e) : e = .parse "Base64 decoding error" := by
  unfold decodeW at d
  rcases h with h | h | h
  · rw [h] at d; cases d
  · rw [h] at d; cases d
  · rw [h] at d; simp only [show ([98] : Str) ≠ [113] by decide, if_false, if_true] at d
    split at d
    · cases d
    · split at d
      · cases d
      · cases d; rfl
theorem line_nonempty {first l ws} (h : Line first l ws) {x : Nat} (hx : x ∈ l) (hs : isSpace x = false) : ws ≠ [] := by
  have P : ∀ p : Str, x ∈ p → plainW (if first then Email.lstrip p else p) ≠ [] := by
    intro p hp
    have : (if first then Email.lstrip p else p) ≠ [] := by
      split
      · intro e
        have : ∀ q : Str, x ∈ q → q.dropWhile isSpace ≠ [] := by
          intro q; induction q with
          | nil => simp
          | cons y q ih => intro hq; rw [List.dropWhile_cons]; split
                           · next h => rcases List.mem_cons.1 hq with rfl | hq; rw [hs] at h; cases h; exact ih hq
                           · simp
        exact this p hp e
      · rintro rfl; cases hp
    unfold plainW; rw [if_neg this]; simp
  cases h with
  | last first p _ => exact P _ hx
  | word => simp
theorem lines_mem {x : Nat} (hx : isLinebreak x = false) (h13 : x ≠ 13) (h10 : x ≠ 10) : ∀ t : Str, x ∈ t → ∃ l ∈ linesT t, x ∈ l := by
  intro t
  induction t using linesT.induct with
  | case1 => simp
  | case2 t ih => intro h; have : x ∈ t := by simpa [h13, h10] using h
                  obtain ⟨l, a, b⟩ := ih this; exact ⟨l, by rw [linesT]; exact .tail _ a, b⟩
  | case3 c t hc h ih =>
    intro hm
    have : x ∈ t := by rcases List.mem_cons.1 hm with rfl | q; rw [hx] at h; cases h; exact q
    obtain ⟨l, a, b⟩ := ih this; exact ⟨l, by rw [linesT.eq_3 _ _ hc, if_pos h]; exact .tail _ a, b⟩
  | case4 c t hc h hn ih =>
    intro hm; rw [linesT.eq_3 _ _ hc, if_neg h, hn]
    rcases List.mem_cons.1 hm with rfl | q
    · exact ⟨_, .head _, .head _⟩
    · obtain ⟨l, a, b⟩ := ih q; rw [hn] at a; cases a
  | case5 c t hc h l r hn ih =>
    intro hm; rw [linesT.eq_3 _ _ hc, if_neg h, hn]
    rcases List.mem_cons.1 hm with rfl | q
    · exact ⟨_, .head _, .head _⟩
    · obtain ⟨l', a, b⟩ := ih q; rw [hn] at a
      rcases List.mem_cons.1 a with rfl | a
      · exact ⟨_, .head _, .tail _ b⟩
      · exact ⟨l', .tail _ a, b⟩
theorem lines_ne {ls ws} (h : Lines ls ws) {x : Nat} (hs : isSpace x = false) : (∃ l ∈ ls, x ∈ l) → ws ≠ [] := by
  induction h with
  | nil => rintro ⟨_, h, _⟩; cases h
  | cons l ls a b h _ ih =>
    rintro ⟨l', h1, h2⟩ e
    have ⟨e1, e2⟩ := List.append_eq_nil_iff.1 e
    rcases List.mem_cons.1 h1 with rfl | h1
    · exact line_nonempty h h2 hs e1
    · exact ih ⟨l', h1, h2⟩ e2
theorem words_ne {h : Str} (m : ∃ a b c e t u, h = a ++ b ∧ EW b c e t u) {ws} (l : Lines (linesT h) ws) : ws ≠ [] := by
  obtain ⟨a, b, c, e, t, u, rfl, w⟩ := m
  refine lines_ne l (x := 61) (by decide +kernel) (lines_mem (by decide +kernel) (by decide) (by decide) _ ?_)
  cases w; simp
theorem kept_ne {ws : List W} (h : ws ≠ []) : kept false ws ≠ [] := by cases ws with
  | nil => exact absurd rfl h
  | cons w ws => simp [kept]
theorem decodeAll_ok {ws ds} (h : decodeAll ws = .ok ds) : ds.length = ws.length := by
  induction ws generalizing ds with
  | nil => cases h; rfl
  | cons w ws ih =>
    rw [decodeAll] at h
    cases q : decodeW w with
    | error e => rw [q] at h; cases h
    | ok d => rw [q] at h; cases r : decodeAll ws with
      | error e => simp only [r, Except.map] at h; cases h
      | ok ds' => simp only [r, Except.map] at h; cases h; simp [ih r]
theorem decodeAll_err : ∀ {a : List W} {w b e}, (∀ x ∈ a, ∃ d, decodeW x = .ok d) → decodeW w = .error e → decodeAll (a ++ w :: b) = .error e
  | [], w, b, e, _, h => by rw [List.nil_append, decodeAll, h]
  | x :: a, w, b, e, h1, h => by
    obtain ⟨d, hd⟩ := h1 x (.head _)
    rw [List.cons_append, decodeAll, hd]; simp only [decodeAll_err (fun y hy => h1 y (.tail _ hy)) h]; rfl
theorem decodeAll_split : ∀ (ws : List W), (∃ ds, decodeAll ws = .ok ds) ∨ ∃ a w b e, ws = a ++ w :: b ∧ (∀ x ∈ a, ∃ d, decodeW x = .ok d) ∧ decodeW w = .error e
  | [] => .inl ⟨_, rfl⟩
  | w :: ws => by
    cases q : decodeW w with
    | error e => exact .inr ⟨[], w, ws, e, rfl, by simp, q⟩
    | ok d =>
      rcases decodeAll_split ws with ⟨ds, h⟩ | ⟨a, w', b, e, rfl, h1, h2⟩
      · exact .inl ⟨d :: ds, by rw [decodeAll, q]; simp only [h]; rfl⟩
      · exact .inr ⟨w :: a, w', b, e, rfl, fun x hx => by rcases List.mem_cons.1 hx with rfl | hx; exact ⟨d, q⟩; exact h1 x hx, h2⟩
theorem read_ok (codec) {h : Str} {R} (r : Read h R) : decodeHeader codec (.text h) = R := by
  have run : (∃ a b c e t u, h = a ++ b ∧ EW b c e t u) → ∀ {ws}, Lines (linesT h) ws → decodeHeader codec (.text h) = (decodeAll (kept false ws)).map fun ds => (collapse none none ds).map fun q => (.bytes q.1, q.2) := by
    intro m ws l
    unfold decodeHeader; dsimp only
    rw [if_neg (by rw [ecreIn_iff.2 m]; simp), lines_ok l, dropAll_eq]
  cases r with
  | plain n =>
    have : ecreIn h = false := by
      cases q : ecreIn h with
      | false => rfl
      | true => obtain ⟨a, b, c, e, t, u, h1, w⟩ := ecreIn_iff.1 q; exact absurd ⟨c, e, t, u, w⟩ (n a b h1)
    unfold decodeHeader; dsimp only; rw [if_pos this]
  | ok ws ds R m l d r =>
    rw [run m l, d]; simp only [Except.map]
    have : ds ≠ [] := fun e => kept_ne (words_ne m l) (List.eq_nil_of_length_eq_zero (by rw [← decodeAll_ok d, e]; rfl))
    rw [collapse_runs r this, List.map_map]; rfl
  | err ws w a b m l k h1 h2 => rw [run m l, k, decodeAll_err h1 h2]; rfl
theorem read_ex (h : Str) : ∃ R, Read h R := by
  by_cases m : ∃ a b c e t u, h = a ++ b ∧ EW b c e t u
  · obtain ⟨ws, l⟩ := lines_ex (linesT h)
    rcases decodeAll_split (kept false ws) with ⟨ds, d⟩ | ⟨a, w, b, e, k, h1, h2⟩
    · obtain ⟨R, r⟩ := runs_ex ds; exact ⟨_, .ok ws ds R m l d r⟩
    · have := known_err (lines_known l w (kept_sub false ws w (by rw [k]; simp))) h2
      subst this; exact ⟨_, .err ws w a b m l k h1 h2⟩
  · exact ⟨_, .plain fun a b e ⟨c, e', t, u, w⟩ => m ⟨a, b, c, e', t, u, e, w⟩⟩
theorem decodeLaw_proven : DecodeLaw decodeHeader := by
  intro codec
  refine ⟨fun h => ⟨read_ex h, fun R r => read_ok codec r⟩, ?_, ?_⟩
  · intro l
    induction l with
    | nil => intro ds h; cases ds with
      | nil => rfl
      | cons d ds => simp at h
    | cons q l ih => intro ds h; cases ds with
      | nil => simp at h
      | cons d ds =>
        simp only [List.map_cons, List.cons.injEq] at h
        have := ih ds h.2; simp only [decodeHeader] at this
        obtain ⟨s, c⟩ := q
        simp only [decodeHeader, encodeAll, h.1, this, Except.map, List.zipWith_cons_cons]
  · intro l r q e
    induction l with
    | nil => intro _ h; simp only [decodeHeader, List.nil_append, encodeAll, h]
    | cons x l ih => intro h1 h; obtain ⟨d, hd⟩ := h1 x (.head _)
                     have := ih (fun y hy => h1 y (.tail _ hy)) h; simp only [decodeHeader] at this
                     simp only [decodeHeader, List.cons_append, encodeAll, hd, this, Except.map]
end PyLean.TextLibs.Em.Dec
