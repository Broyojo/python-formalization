import PyLean.TextLibs.Hs.Parse

/-! Lib/http/server.py: BaseHTTPRequestHandler._colorize_request and log_message (:588-679), with their laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Hs

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### _control_char_table (:640-643) -/
/-- What the table has for a character: `\xNN` for the control characters 0-31 and 127-159, two backslashes for one, and nothing for the others, which stay -/
def shownC (c : Nat) : T := if c = 92 then [92, 92] else if c < 32 ∨ (127 ≤ c ∧ c < 160) then cs "\\x" ++ [hexC (c / 16), hexC (c % 16)] else [c]
def Digit16 (n d : Nat) : Prop := (n < 10 ∧ d = 48 + n) ∨ (10 ≤ n ∧ n < 16 ∧ d = 87 + n)
def ShownC (c : Nat) (r : T) : Prop := (c = 92 → r = cs "\\\\") ∧ ((c < 32 ∨ (127 ≤ c ∧ c < 160)) → ∃ a b x z, c = 16 * a + b ∧ Digit16 a x ∧ Digit16 b z ∧ r = cs "\\x" ++ [x, z]) ∧ ((c ≠ 92 ∧ ¬(c < 32 ∨ (127 ≤ c ∧ c < 160))) → r = [c])
theorem hexC_has {n : Nat} (h : n < 16) : Digit16 n (hexC n) := by unfold Digit16 hexC; split <;> omega
theorem digit16_one {n d : Nat} (h : Digit16 n d) : d = hexC n := by unfold Digit16 at h; unfold hexC; split <;> omega
theorem shownC_iff {c r} : ShownC c r ↔ r = shownC c := by
  unfold ShownC shownC
  by_cases h : c = 92
  · subst h; exact ⟨fun l => l.1 rfl, fun l => ⟨fun _ => l, fun q => by omega, fun q => absurd rfl q.1⟩⟩
  · rw [if_neg h]; by_cases g : c < 32 ∨ (127 ≤ c ∧ c < 160)
    · rw [if_pos g]; constructor
      · intro l; obtain ⟨a, b, x, z, e, ha, hb, hr⟩ := l.2.1 g
        have b16 : b < 16 := by unfold Digit16 at hb; omega
        rw [show c / 16 = a by omega, show c % 16 = b by omega, ← digit16_one ha, ← digit16_one hb]; exact hr
      · intro l; exact ⟨fun q => absurd q h, fun _ => ⟨c / 16, c % 16, _, _, by omega, hexC_has (by omega), hexC_has (by omega), l⟩, fun q => absurd g q.2⟩
    · rw [if_neg g]; exact ⟨fun l => l.2.2 ⟨h, g⟩, fun l => ⟨fun q => absurd q h, fun q => absurd q g, fun _ => l⟩⟩
def shownT (t : T) : T := t.flatMap shownC
/-- r is t with what the table has for each character. -/
inductive ShownT : T → T → Prop
  | nil : ShownT [] []
  | cons {c t a r} : ShownC c a → ShownT t r → ShownT (c :: t) (a ++ r)
theorem shownT_iff : ∀ {t r}, ShownT t r ↔ r = shownT t
  | [], r => ⟨fun h => by cases h; rfl, fun h => h ▸ .nil⟩
  | c :: t, r => ⟨fun h => by cases h with | cons a b => rw [shownC_iff.1 a, shownT_iff.1 b]; rfl, fun h => by rw [h]; exact .cons (shownC_iff.2 rfl) (shownT_iff.2 rfl)⟩
def tableV : V := cls "BaseHTTPRequestHandler._control_char_table"
/-- `v.translate(self._control_char_table)` -/
def translated (o v : V) : M V := textOr v (fun t => do let c ← readP o "_control_char_table"; if c = tableV then return .str (shownT t) else raise badShape) do
  let p ← readP v "translate"; let c ← readP o "_control_char_table"; callV p [c]
def Translated {β : Type} (o v : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := TextOr v
  (fun t => ReadP o "_control_char_table" w s y fun c s => (c = .meth (cs "BaseHTTPRequestHandler._control_char_table") → ∀ r, ShownT t r → K (.str r) s) ∧ (¬c = .meth (cs "BaseHTTPRequestHandler._control_char_table") → y = (.error badShape, s)))
  (ReadP v "translate" w s y fun p s => ReadP o "_control_char_table" w s y fun c s => Called p [c] [] w s y K)
theorem translated_iff {β : Type} {o v w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Translated o v w s y K ↔ y = Then (translated o v w s) k := by
  unfold Translated translated
  refine textOr_then (fun t => ?_) ?_ <;> sl0
  · exact readP_iff fun _ _ => if_iff (by rw [one_iff fun _ => shownT_iff]; exact h _ _) Iff.rfl
  · exact readP_iff fun _ _ => readP_iff fun _ _ => called_iff h

/-! ### `t.split(None, 2)` into three -/
def blank (c : Nat) : Bool := UnicodeObj.isSpace c
def black (c : Nat) : Bool := !UnicodeObj.isSpace c
/-- The first word and what stands behind it, without the blanks before it -/
def word1 (t : T) : Option (T × T) := match t.dropWhile blank with | [] => none | c :: r => some ((c :: r).takeWhile black, ((c :: r).dropWhile black).dropWhile blank)
def three (t : T) : Option (T × T × T) := match word1 t with | none => none | some (a, r) => match word1 r with | none => none | some (b, r) => if r = [] then none else some (a, b, r)
/-- A word: not empty, and without a blank -/
def Word (a : T) : Prop := a ≠ [] ∧ ∀ c ∈ a, UnicodeObj.isSpace c = false
def Blanks (a : T) : Prop := ∀ c ∈ a, UnicodeObj.isSpace c = true
/-- t is a word, blanks, a word, blanks and a rest that begins with no blank and is not empty; blanks may stand before all, and those at the end belong to the rest. -/
def Three (t a b r : T) : Prop := ∃ x p q, t = x ++ (a ++ (p ++ (b ++ (q ++ r)))) ∧ Blanks x ∧ Word a ∧ Blanks p ∧ p ≠ [] ∧ Word b ∧ Blanks q ∧ q ≠ [] ∧ ∃ c l, r = c :: l ∧ UnicodeObj.isSpace c = false
theorem word1_at {x a p r : T} (hx : Blanks x) (ha : Word a) (hp : Blanks p) (h : p ≠ []) (hr : ∀ c, r.head? = some c → blank c = false) : word1 (x ++ (a ++ (p ++ r))) = some (a, r) := by
  obtain ⟨c, a', rfl⟩ := List.exists_cons_of_ne_nil ha.1
  obtain ⟨d, p', rfl⟩ := List.exists_cons_of_ne_nil h
  have e1 := (split_at blank (a := x) (b := (c :: a') ++ ((d :: p') ++ r)) hx (fun k hk => by cases hk; exact ha.2 c (by simp))).2
  have e2 := split_at black (a := c :: a') (b := (d :: p') ++ r) (fun k hk => by unfold black; rw [ha.2 k hk]; rfl) (fun k hk => by cases hk; unfold black; rw [hp d (by simp)]; rfl)
  have e3 := (split_at blank (a := d :: p') (b := r) hp hr).2
  unfold word1; rw [e1]
  show some (((c :: a') ++ ((d :: p') ++ r)).takeWhile black, (((c :: a') ++ ((d :: p') ++ r)).dropWhile black).dropWhile blank) = _
  rw [e2.1, e2.2, e3]
theorem word1_some {t a r : T} (h : word1 t = some (a, r)) (n : r ≠ []) : ∃ x p, t = x ++ (a ++ (p ++ r)) ∧ Blanks x ∧ Word a ∧ Blanks p ∧ p ≠ [] ∧ ∀ c, r.head? = some c → blank c = false := by
  unfold word1 at h
  obtain ⟨x, u, e, hx, hu⟩ := split_has blank t
  rw [e, (split_at _ hx hu).2] at h
  cases u with
  | nil => cases h
  | cons c u =>
    have hc : blank c = false := hu c rfl
    dsimp only at h
    obtain ⟨b, v, e2, hb, hv⟩ := split_has black (c :: u)
    obtain ⟨p, z, e3, hp, hz⟩ := split_has blank v
    rw [e2, (split_at _ hb hv).1, (split_at _ hb hv).2, e3, (split_at _ hp hz).2] at h
    cases h
    refine ⟨x, p, by rw [e, e2, e3], hx, ⟨?_, fun k hk => by have := hb k hk; unfold black at this; simpa using this⟩, hp, ?_, hz⟩
    · rintro rfl
      have := hv c (by rw [← show c :: u = v from e2]; rfl)
      unfold black at this; unfold blank at hc; rw [hc] at this; cases this
    · rintro rfl
      obtain ⟨d, r', rfl⟩ := List.exists_cons_of_ne_nil n
      have a1 := hv d (by rw [e3]; rfl)
      have a2 := hz d rfl
      unfold black at a1; unfold blank at a2; rw [a2] at a1; cases a1
theorem three_iff {t a b r} : Three t a b r ↔ three t = some (a, b, r) := by
  constructor
  · rintro ⟨x, p, q, rfl, hx, ha, hp, p0, hb, hq, q0, c, l, rfl, hc⟩
    obtain ⟨d, b', rfl⟩ := List.exists_cons_of_ne_nil hb.1
    unfold three
    rw [word1_at hx ha hp p0 (fun k hk => by cases hk; exact hb.2 d (by simp))]; dsimp only
    rw [show (d :: b') ++ (q ++ c :: l) = [] ++ ((d :: b') ++ (q ++ c :: l)) from rfl, word1_at (x := []) (fun _ h => by cases h) hb hq q0 (fun k hk => by cases hk; exact hc)]
    exact if_neg (by simp)
  · intro h; unfold three at h
    split at h
    · cases h
    · next a' r' h1 =>
      split at h
      · cases h
      · next b' r2 h2 =>
        split at h
        · cases h
        · next n =>
          cases h
          have n' : r' ≠ [] := by rintro rfl; cases h2
          obtain ⟨x, p, e, hx, ha, hp, p0, hr⟩ := word1_some h1 n'
          obtain ⟨z, q, e2, hz, hb, hq, q0, hr2⟩ := word1_some h2 n
          obtain ⟨c, l, rfl⟩ := List.exists_cons_of_ne_nil n
          have : z = [] := by
            cases z with
            | nil => rfl
            | cons d z => have a1 := hr d (by rw [e2]; rfl); have a2 := hz d (by simp); unfold blank at a1; rw [a2] at a1; cases a1
          subst this
          exact ⟨x, p, q, by rw [e, e2]; rfl, hx, ha, hp, p0, hb, hq, q0, c, l, rfl, hr2 c rfl⟩

/-! ### _colorize_request (:588-612) -/
/-- An argument of int() that is no number and no text, and has no method for it -/
def noInt (v : V) : Bool := decide (v = .none) || isTuple v || (match v with | .dict l => (bytesKind (.dict l)).isNone | _ => false)
/-- The name in the theme for a number -/
def shade (n : Int) : String := if 500 ≤ n then "status_server_error" else if 400 ≤ n then "status_client_error" else if 300 ≤ n then "status_redirect" else if 200 ≤ n then "status_ok" else "status_informational"
/-- `int(code)`; none for a TypeError and a ValueError, so also for a nan, but not for the OverflowError of an infinity -/
def intOr (v : V) : M (Option Int) := match numC v with
  | some n => return some n
  | none => match fltOf v with
  | some x => fun _ s => Else (fltInt x, s) ["TypeError", "ValueError"] (fun _ s => (.ok none, s)) fun n s => (.ok (some n), s)
  | none => textOr v (fun t => return Pdb.int t) (if noInt v = true then return none else do
    match ← tryE (call "int" [v]) ["TypeError", "ValueError"] with | .inl _ => return none | .inr r => match r with | .int n => return some n | _ => raise badShape)
def color (code t : V) : M V := do match ← intOr code with | none => return st "" | some n => readP t (shade n)
/-- `a, b, c = v` -/
def few3 (n : Nat) : X := valueX (cs "not enough values to unpack (expected 3, got " ++ (Bd.num n ++ cs ")"))
def many3 (v : V) (n : Nat) : X := valueX (cs "too many values to unpack (expected 3" ++ ((match v with | .dict (.cons (.meth _) _) => [] | .cons _ _ | .dict _ => cs ", got " ++ Bd.num n | _ => []) ++ cs ")"))
def unpackThree (v : V) : M (V × V × V) := do
  if plain v = true ∧ itemsU v = none then raise (unpackX v) else do
    let l ← iterM v
    match l with | [a, b, c] => return (a, b, c) | l => raise (if l.length < 3 then few3 l.length else many3 v l.length)
def UnpackThree {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : V → V → V → S → Prop) : Prop := (plain v = true ∧ itemsU v = none → y = (.error (unpackX v), s)) ∧ (¬(plain v = true ∧ itemsU v = none) → Iter v w s y fun l s =>
  (∀ a b c, l = [a, b, c] → K a b c s) ∧ (l.length < 3 → y = (.error (few3 l.length), s)) ∧ (3 < l.length → y = (.error (many3 v l.length), s)))
theorem unpackThree_iff {β : Type} {v w s} {y : R β} {K} {k : V × V × V → S → R β} (h : ∀ a b c s, K a b c s ↔ y = k (a, b, c) s) : UnpackThree v w s y K ↔ y = Then (unpackThree v w s) k := by
  unfold UnpackThree unpackThree; rw [ite_run, then_ite]; refine if_iff Iff.rfl ?_
  rw [bind_run, then_then]; refine iter_iff fun l s => ?_
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩⟩
  case cons.cons.cons.nil => exact ⟨fun l => (h _ _ _ _).1 (l.1 a b c rfl), fun l => ⟨fun _ _ _ q => (by cases q; exact (h _ _ _ _).2 l), fun q => (by simp at q), fun q => by simp at q⟩⟩
  case cons.cons.cons.cons =>
    refine Iff.trans ⟨fun l => l.2.2 (by simp), fun l => ⟨fun _ _ _ q => (by cases q), fun q => (by simp at q; omega), fun _ => l⟩⟩ ?_
    show _ ↔ y = (.error (if (a :: b :: c :: d :: l).length < 3 then _ else _), s); rw [if_neg (by simp)]
  all_goals exact ⟨fun l => l.2.1 (by simp), fun l => ⟨fun _ _ _ q => (by cases q), fun _ => l, fun q => by simp at q⟩⟩
def lineOf (o t : V) : M T := do
  let v ← translated o (← readP o "requestline")
  textOr v (fun l => match three l with
    | some (a, b, r) => do let p ← fmtM (← readP t "path"); let e ← fmtM (← readP t "reset"); return a ++ 32 :: (p ++ (b ++ (e ++ 32 :: r)))
    | none => return l) do
    let q ← meth v "split" [.none, .int 2]
    if (← lenM q) = 3 then do
      let (a, b, r) ← unpackThree q
      let a ← fmtM a; let p ← fmtM (← readP t "path"); let b ← fmtM b; let e ← fmtM (← readP t "reset"); let r ← fmtM r
      return a ++ 32 :: (p ++ (b ++ (e ++ 32 :: r)))
    else fmtM v
def colorize (a : V × V × V × V) : M V := do
  let (o, code, size, t) := a
  let c ← color code t
  let l ← lineOf o t
  let c ← fmtM c; let n ← fmtM (plainCode code); let z ← fmtM (← readP t "size"); let v ← fmtM size; let e ← fmtM (← readP t "reset")
  return .str (34 :: (l ++ cs "\" " ++ (c ++ (n ++ 32 :: (z ++ (v ++ e))))))
def Shade {β : Type} (t : V) (n : Int) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := (500 ≤ n → ReadP t "status_server_error" w s y K) ∧ (400 ≤ n ∧ n < 500 → ReadP t "status_client_error" w s y K) ∧
  (300 ≤ n ∧ n < 400 → ReadP t "status_redirect" w s y K) ∧ (200 ≤ n ∧ n < 300 → ReadP t "status_ok" w s y K) ∧ (n < 200 → ReadP t "status_informational" w s y K)
theorem shade_iff {β : Type} {t n w s} {y : R β} {K} : Shade t n w s y K ↔ ReadP t (shade n) w s y K := by
  unfold Shade shade
  by_cases h5 : 500 ≤ n
  · rw [if_pos h5]; exact ⟨fun l => l.1 h5, fun l => ⟨fun _ => l, fun q => by omega, fun q => by omega, fun q => by omega, fun q => by omega⟩⟩
  rw [if_neg h5]; by_cases h4 : 400 ≤ n
  · rw [if_pos h4]; exact ⟨fun l => l.2.1 ⟨h4, by omega⟩, fun l => ⟨fun q => absurd q h5, fun _ => l, fun q => by omega, fun q => by omega, fun q => by omega⟩⟩
  rw [if_neg h4]; by_cases h3 : 300 ≤ n
  · rw [if_pos h3]; exact ⟨fun l => l.2.2.1 ⟨h3, by omega⟩, fun l => ⟨fun q => absurd q h5, fun q => absurd q.1 h4, fun _ => l, fun q => by omega, fun q => by omega⟩⟩
  rw [if_neg h3]; by_cases h2 : 200 ≤ n
  · rw [if_pos h2]; exact ⟨fun l => l.2.2.2.1 ⟨h2, by omega⟩, fun l => ⟨fun q => absurd q h5, fun q => absurd q.1 h4, fun q => absurd q.1 h3, fun _ => l, fun q => by omega⟩⟩
  rw [if_neg h2]; exact ⟨fun l => l.2.2.2.2 (by omega), fun l => ⟨fun q => absurd q h5, fun q => absurd q.1 h4, fun q => absurd q.1 h3, fun q => absurd q.1 h2, fun _ => l⟩⟩
def Color {β : Type} (code t : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop :=
  (∀ n, numC code = some n → Shade t n w s y K) ∧ (numC code = none → (∀ x, fltOf code = some x → ∀ r, FltInt x r → Or (r, s) ["TypeError", "ValueError"] y (fun _ s => K (.str []) s) fun n s => Shade t n w s y K) ∧ (fltOf code = none → TextOr code (fun u => (∀ n, Pdb.int u = some n → Shade t n w s y K) ∧ (Pdb.int u = none → K (.str []) s))
    ((noInt code = true → K (.str []) s) ∧ (¬noInt code = true → Or (w.ask "int" [code] s) ["TypeError", "ValueError"] y (fun _ s => K (.str []) s) fun r s => (∀ n, r = .int n → Shade t n w s y K) ∧ ((∀ n, r ≠ .int n) → y = (.error badShape, s))))))
theorem color_iff {β : Type} {c t w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Color c t w s y K ↔ y = Then (color c t w s) k := by
  have sh : ∀ n s, Shade t n w s y K ↔ y = Then (readP t (shade n) w s) k := fun n s => shade_iff.trans (readP_iff h)
  unfold Color color intOr
  cases q : numC c with
  | some n => exact ⟨fun l => (sh n s).1 (l.1 n rfl), fun l => ⟨fun _ e => (by cases e; exact (sh n s).2 l), fun e => by cases e⟩⟩
  | none =>
    refine Iff.trans ⟨fun l => l.2 rfl, fun l => ⟨fun _ e => (by cases e), fun _ => l⟩⟩ ?_
    dsimp only; cases fltOf c with
    | some x =>
      refine Iff.trans ⟨fun l => l.1 x rfl, fun l => ⟨fun _ q => (by cases q; exact l), fun q => by cases q⟩⟩ ?_
      rw [one_iff fun _ => fltInt_iff]; dsimp only; rw [bind_run, then_else]; simp only [then_ok]; rw [then_else]; exact or_iff (fun _ _ => h _ _) fun _ _ => sh _ _
    | none =>
    refine Iff.trans ⟨fun l => l.2 rfl, fun l => ⟨fun _ e => (by cases e), fun _ => l⟩⟩ ?_
    dsimp only; rw [bind_run, then_then]
    refine textOr_then (fun u => ?_) ?_
    · cases e : Pdb.int u with
      | some n => exact ⟨fun l => (sh n s).1 (l.1 n rfl), fun l => ⟨fun _ e => (by cases e; exact (sh n s).2 l), fun e => by cases e⟩⟩
      | none => exact ⟨fun l => (h _ _).1 (l.2 rfl), fun l => ⟨fun _ e => (by cases e), fun _ => (h _ _).2 l⟩⟩
    · rw [ite_run, then_ite]
      refine if_iff (h _ _) ?_
      rw [bind_run, tryE_run, then_else]
      refine or_iff (fun _ _ => h _ _) fun r s => ?_
      cases r with
      | int n => exact ⟨fun l => (sh n s).1 (l.1 n rfl), fun l => ⟨fun _ e => (by cases e; exact (sh n s).2 l), fun e => absurd rfl (e n)⟩⟩
      | _ => exact ⟨fun l => l.2 fun _ e => (by cases e), fun l => ⟨fun _ e => (by cases e), fun _ => l⟩⟩
/-- The line: of a text its three parts by the blanks between them; another value is asked for split(None, 2), the len() of the answer and, when that is 3, its members, and is written as it is when it is not 3. -/
def LineOf {β : Type} (o t : V) (w : World) (s : S) (y : R β) (K : T → S → Prop) : Prop := ReadP o "requestline" w s y fun v s => Translated o v w s y fun v s => TextOr v (fun l =>
  (∀ a b r, Three l a b r → ReadP t "path" w s y fun p s => Fmt p w s y fun p s => ReadP t "reset" w s y fun e s => Fmt e w s y fun e s => K (a ++ cs " " ++ p ++ b ++ e ++ cs " " ++ r) s) ∧ ((¬∃ a b r, Three l a b r) → K l s))
  (Meth v "split" [.none, .int 2] w s y fun q s => Len q w s y fun n s => (n = 3 → UnpackThree q w s y fun a b r s => Fmt a w s y fun a s => ReadP t "path" w s y fun p s => Fmt p w s y fun p s => Fmt b w s y fun b s =>
    ReadP t "reset" w s y fun e s => Fmt e w s y fun e s => Fmt r w s y fun r s => K (a ++ cs " " ++ p ++ b ++ e ++ cs " " ++ r) s) ∧ (¬n = 3 → Fmt v w s y K))
theorem lineOf_iff {β : Type} {o t w s} {y : R β} {K} {k : T → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : LineOf o t w s y K ↔ y = Then (lineOf o t w s) k := by
  have eq : ∀ a p b e r : T, a ++ cs " " ++ p ++ b ++ e ++ cs " " ++ r = a ++ 32 :: (p ++ (b ++ (e ++ 32 :: r))) := fun a p b e r => by simp [cs]
  unfold LineOf lineOf; simp only [bind_run, then_then, eq]
  refine readP_iff fun _ _ => translated_iff fun _ _ => textOr_then (fun l => ?_) ?_
  · cases q : three l with
    | none => exact ⟨fun g => (h _ _).1 (g.2 fun ⟨a, b, r, e⟩ => by rw [three_iff.1 e] at q; cases q), fun g => ⟨fun a b r e => (by rw [three_iff.1 e] at q; cases q), fun _ => (h _ _).2 g⟩⟩
    | some x =>
      obtain ⟨a, b, r⟩ := x
      refine Iff.trans ⟨fun g => g.1 a b r (three_iff.2 q), fun g => ⟨fun a' b' r' e => (by rw [three_iff.1 e] at q; cases q; exact g), fun n => absurd ⟨a, b, r, three_iff.2 q⟩ n⟩⟩ ?_
      simp only [bind_run, then_then]
      exact readP_iff fun _ _ => fmt_iff fun p _ => readP_iff fun _ _ => fmt_iff fun e s => h _ _
  · simp only [bind_run, then_then, ite_run, then_ite]
    exact meth_iff fun _ _ => len_iff fun _ _ => if_iff (unpackThree_iff fun _ _ _ _ => by
      simp only [bind_run, then_then]; exact fmt_iff fun _ _ => readP_iff fun _ _ => fmt_iff fun _ _ => fmt_iff fun _ _ => readP_iff fun _ _ => fmt_iff fun _ _ => fmt_iff fun _ _ => h _ _) (fmt_iff h)
def ColorizeAt (a : V × V × V × V) (w : World) (s : S) (y : R V) : Prop := Color a.2.1 a.2.2.2 w s y fun c s => LineOf a.1 a.2.2.2 w s y fun l s => Fmt c w s y fun c s => Fmt (plainCode a.2.1) w s y fun n s =>
  ReadP a.2.2.2 "size" w s y fun z s => Fmt z w s y fun z s => Fmt a.2.2.1 w s y fun v s => ReadP a.2.2.2 "reset" w s y fun e s => Fmt e w s y fun e s => y = (.ok (.str (cs "\"" ++ l ++ cs "\" " ++ c ++ n ++ cs " " ++ z ++ v ++ e)), s)
theorem colorize_iff {a w s y} : ColorizeAt a w s y ↔ y = colorize a w s := by
  unfold ColorizeAt colorize; simp only [bind_run]
  refine color_iff fun _ _ => lineOf_iff fun l _ => fmt_iff fun c _ => fmt_iff fun n _ => readP_iff fun _ _ => fmt_iff fun z _ => fmt_iff fun v _ => readP_iff fun _ _ => fmt_iff fun e _ => ?_
  rw [show cs "\"" ++ l ++ cs "\" " ++ c ++ n ++ cs " " ++ z ++ v ++ e = 34 :: (l ++ cs "\" " ++ (c ++ (n ++ 32 :: (z ++ (v ++ e))))) by simp [cs]]; exact Iff.rfl

/-! ### `format % args` for a tuple of arguments -/
/-- What a format is made of: a character that is no %, %%, %s, %r, %d -/
inductive Conv | char (c : Nat) | percent | s | r | d
  deriving DecidableEq
def Conv.text : Conv → T | .char c => [c] | .percent => cs "%%" | .s => cs "%s" | .r => cs "%r" | .d => cs "%d"
def Conv.fits : Conv → Prop | .char c => c ≠ 37 | _ => True
def Convs (t : T) (l : List Conv) : Prop := t = l.flatMap Conv.text ∧ ∀ p ∈ l, p.fits
def convs : T → Option (List Conv)
  | [] => some []
  | [c] => if c = 37 then none else some [.char c]
  | c :: d :: t => if c = 37 then (if d = 37 then (convs t).map (.percent :: ·) else if d = 115 then (convs t).map (.s :: ·) else if d = 114 then (convs t).map (.r :: ·) else if d = 100 then (convs t).map (.d :: ·) else none) else (convs (d :: t)).map (.char c :: ·)
theorem convs_char {c t} (h : c ≠ 37) : convs (c :: t) = (convs t).map (.char c :: ·) := by cases t <;> simp [convs, h]
theorem convs_of : ∀ {l : List Conv}, (∀ p ∈ l, p.fits) → convs (l.flatMap Conv.text) = some l
  | [], _ => rfl
  | p :: l, f => by
    have ih := convs_of (l := l) fun q hq => f q (by simp [hq])
    have fp := f p (by simp)
    rw [List.flatMap_cons]
    cases p with
    | char c => show convs (c :: l.flatMap Conv.text) = _; rw [convs_char fp, ih]; rfl
    | _ => simp [Conv.text, cs, convs, ih]
theorem conv_cons {p : Conv} {t : T} {l : List Conv} (h : Convs t l) (f : p.fits) : Convs (p.text ++ t) (p :: l) :=
  ⟨by rw [h.1]; rfl, fun q hq => (List.mem_cons.1 hq).elim (fun e => e ▸ f) (h.2 q)⟩
theorem convs_ok (t : T) : ∀ {l}, convs t = some l → Convs t l := by
  induction t using convs.induct with
  | case1 => intro l h; cases h; exact ⟨rfl, by simp⟩
  | case2 => intro l h; simp [convs] at h
  | case3 c q => intro l h; simp [convs, q] at h; subst h; exact conv_cons (p := .char c) (t := []) ⟨rfl, by simp⟩ q
  | case4 t ih => intro l h; simp [convs] at h; obtain ⟨r, hr, rfl⟩ := h; exact conv_cons (p := .percent) (ih hr) trivial
  | case5 t _ ih => intro l h; simp [convs] at h; obtain ⟨r, hr, rfl⟩ := h; exact conv_cons (p := .s) (ih hr) trivial
  | case6 t _ _ ih => intro l h; simp [convs] at h; obtain ⟨r, hr, rfl⟩ := h; exact conv_cons (p := .r) (ih hr) trivial
  | case7 t _ _ _ ih => intro l h; simp [convs] at h; obtain ⟨r, hr, rfl⟩ := h; exact conv_cons (p := .d) (ih hr) trivial
  | case8 d t a b c e => intro l h; simp [convs, a, b, c, e] at h
  | case9 c d t q ih => intro l h; rw [convs_char q] at h; obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 h; exact conv_cons (p := .char c) (ih hr) q
theorem convs_iff {t l} : Convs t l ↔ convs t = some l := ⟨fun ⟨e, f⟩ => e ▸ convs_of f, convs_ok t⟩
def fewX (n : Nat) : X := typeX (cs "not enough arguments for format string (got " ++ (Bd.num n ++ cs ")"))
def overflowX (i n : Nat) : X := typeX (cs "not all arguments converted during string formatting (required " ++ (Bd.num i ++ (cs ", got " ++ (Bd.num n ++ cs ")"))))
/-- `%s` and `%r`: a member of HTTPStatus gives its number, and its name with the number. -/
def reprX (v : V) : M T := match v, statusOf v with | .meth m, some n => return cs "<" ++ (m ++ (cs ": " ++ (Bd.num n ++ cs ">"))) | v, _ => reprM v
def ReprX {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : T → S → Prop) : Prop := (∀ m n, v = .meth m → statusOf v = some n → K (cs "<" ++ (m ++ (cs ": " ++ (Bd.num n ++ cs ">")))) s) ∧ (statusOf v = none → Repr v w s y K)
theorem reprX_iff {β : Type} {v w s} {y : R β} {K} {k : T → S → R β} (h : ∀ t s, K t s ↔ y = k t s) : ReprX v w s y K ↔ y = Then (reprX v w s) k := by
  unfold ReprX reprX; cases v with
  | meth m =>
    cases statusOf (.meth m) with
    | some n => exact Iff.trans ⟨fun l => l.1 m n rfl rfl, fun l => ⟨fun _ _ q r => (by cases q; cases r; exact l), fun q => by cases q⟩⟩ (h _ _)
    | none => exact Iff.trans ⟨fun l => l.2 rfl, fun l => ⟨fun _ _ _ r => (by cases r), fun _ => l⟩⟩ (repr_iff h)
  | _ => exact Iff.trans ⟨fun l => l.2 rfl, fun l => ⟨fun _ _ q => (by cases q), fun _ => l⟩⟩ (repr_iff h)
/-- The pieces one after the other, each with the next argument; n is the number of all, i that of those before -/
def filled (k : Kinds) (n : Nat) : Nat → List Conv → List V → M T
  | i, [], l => if l = [] then return [] else raise (overflowX i n)
  | i, .char c :: p, l => do let r ← filled k n i p l; return c :: r
  | i, .percent :: p, l => do let r ← filled k n i p l; return 37 :: r
  | _, _ :: _, [] => raise (fewX n)
  | i, .s :: p, a :: l => do let t ← strM (plainCode a); let r ← filled k n (i + 1) p l; return t ++ r
  | i, .r :: p, a :: l => do let t ← reprX a; let r ← filled k n (i + 1) p l; return t ++ r
  | i, .d :: p, a :: l => do let t ← intText k (i + 1) a; let r ← filled k n (i + 1) p l; return t ++ r
def Filled {β : Type} (k : Kinds) (n : Nat) (w : World) (y : R β) : Nat → List Conv → List V → S → (T → S → Prop) → Prop
  | i, [], l, s, K => (l = [] → K [] s) ∧ (¬l = [] → y = (.error (overflowX i n), s))
  | i, .char c :: p, l, s, K => Filled k n w y i p l s fun r s => K (c :: r) s
  | i, .percent :: p, l, s, K => Filled k n w y i p l s fun r s => K (37 :: r) s
  | _, _ :: _, [], s, _ => y = (.error (fewX n), s)
  | i, .s :: p, a :: l, s, K => Str (plainCode a) w s y fun t s => Filled k n w y (i + 1) p l s fun r s => K (t ++ r) s
  | i, .r :: p, a :: l, s, K => ReprX a w s y fun t s => Filled k n w y (i + 1) p l s fun r s => K (t ++ r) s
  | i, .d :: p, a :: l, s, K => IntText k (i + 1) a s y fun t => Filled k n w y (i + 1) p l s fun r s => K (t ++ r) s
theorem filled_iff {β : Type} {q n w} {y : R β} : ∀ {p i l s K} {k : T → S → R β}, (∀ t s, K t s ↔ y = k t s) → (Filled q n w y i p l s K ↔ y = Then (filled q n i p l w s) k)
  | [], _, _, _, _, _, h => by unfold Filled filled; rw [ite_run, then_ite]; exact if_iff (h _ _) Iff.rfl
  | .char _ :: _, _, _, _, _, _, h => by unfold Filled filled; rw [bind_run, then_then]; exact filled_iff fun _ _ => h _ _
  | .percent :: _, _, _, _, _, _, h => by unfold Filled filled; rw [bind_run, then_then]; exact filled_iff fun _ _ => h _ _
  | .s :: _, _, [], _, _, _, _ => by unfold Filled filled; exact Iff.rfl
  | .r :: _, _, [], _, _, _, _ => by unfold Filled filled; exact Iff.rfl
  | .d :: _, _, [], _, _, _, _ => by unfold Filled filled; exact Iff.rfl
  | .s :: _, _, _ :: _, _, _, _, h => by unfold Filled filled; simp only [bind_run, then_then]; exact str_iff fun _ _ => filled_iff fun _ _ => h _ _
  | .r :: _, _, _ :: _, _, _, _, h => by unfold Filled filled; simp only [bind_run, then_then]; exact reprX_iff fun _ _ => filled_iff fun _ _ => h _ _
  | .d :: _, _, _ :: _, _, _, _, h => by unfold Filled filled; simp only [bind_run, then_then]; exact intText_iff fun _ => filled_iff fun _ _ => h _ _
def noModX (v : V) : X := typeX (cs "unsupported operand type(s) for %: '" ++ (typeName v ++ cs "' and 'tuple'"))
def modM (k : Kinds) (f : V) (l : List V) : M V := textOr f (fun t => match convs t with | some p => do return .str (← filled k l.length 0 p l) | none => raise badShape) (if plain f = true then raise (noModX f) else call "%" [f, V.list l])
def ModAt {β : Type} (k : Kinds) (f : V) (l : List V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop :=
  TextOr f (fun t => (∀ p, Convs t p → Filled k l.length w y 0 p l s fun r s => K (.str r) s) ∧ ((¬∃ p, Convs t p) → y = (.error badShape, s))) ((plain f = true → y = (.error (noModX f), s)) ∧ (¬plain f = true → On (w.ask "%" [f, V.list l] s) y K))
theorem mod_iff {β : Type} {q f l w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : ModAt q f l w s y K ↔ y = Then (modM q f l w s) k := by
  unfold ModAt modM
  refine textOr_then (fun t => ?_) ?_
  · cases e : convs t with
    | none => exact ⟨fun g => g.2 fun ⟨p, hp⟩ => (by rw [convs_iff.1 hp] at e; cases e), fun g => ⟨fun p hp => (by rw [convs_iff.1 hp] at e; cases e), fun _ => g⟩⟩
    | some p =>
      refine Iff.trans ⟨fun g => g.1 p (convs_iff.2 e), fun g => ⟨fun p' hp => (by rw [convs_iff.1 hp] at e; cases e; exact g), fun n => absurd ⟨p, convs_iff.2 e⟩ n⟩⟩ ?_
      dsimp only; rw [bind_run, then_then]; exact filled_iff fun _ _ => h _ _
  · rw [ite_run, then_ite]; exact if_iff Iff.rfl (on_iff h)

/-! ### log_message (:645-679) -/
def starX (v : V) : X := typeX (cs "Value after * must be an iterable, not " ++ typeName v)
def starM (v : V) : M (List V) := if plain v = true ∧ itemsU v = none then raise (starX v) else iterM v
def StarAt {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : List V → S → Prop) : Prop := (plain v = true ∧ itemsU v = none → y = (.error (starX v), s)) ∧ (¬(plain v = true ∧ itemsU v = none) → Iter v w s y K)
theorem star_iff {β : Type} {v w s} {y : R β} {K} {k : List V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : StarAt v w s y K ↔ y = Then (starM v w s) k := by
  unfold StarAt starM; rw [ite_run, then_ite]; exact if_iff Iff.rfl (iter_iff h)
abbrev LogArgs := Kinds × V × V × List V
def stderrM : M V := readP (cls "sys") "stderr"
/-- What stands behind the date: the request in its colours, an error in its own, or the message as it is -/
def bodyOf (o t m : V) : M V := do
  let i ← getOr o "_log_request_info" .none
  if i ≠ .none then do
    let _ ← setV o "_log_request_info" .none
    let f ← readP o "_colorize_request"; let l ← starM i; callV f (l ++ [t])
  else do
    if (← truthM (← getOr o "_log_is_error" (.bool false))) = true then do
      let _ ← setV o "_log_is_error" (.bool false)
      let a ← fmtM (← readP t "error"); let m ← fmtM m; let r ← fmtM (← readP t "reset"); return .str (a ++ (m ++ r))
    else return m
def logMessage (a : LogArgs) : M V := do
  let (k, o, f, l) := a
  let m ← translated o (← modM k f l)
  let g ← call "_colorize.get_theme" [] [(cs "tty_file", ← stderrM)]
  let t ← readP g "http_server"
  let m ← bodyOf o t m
  let p ← readP (← stderrM) "write"
  let a ← fmtM (← readP t "timestamp"); let b ← fmtM (← meth o "address_string"); let d ← fmtM (← meth o "log_date_time_string"); let r ← fmtM (← readP t "reset"); let m ← fmtM m
  let _ ← callV p [.str (a ++ (b ++ (cs " - - [" ++ (d ++ (cs "]" ++ (r ++ (cs " " ++ (m ++ [10]))))))))]
  return .none
def BodyOf {β : Type} (o t m : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := GetOr o "_log_request_info" .none w s y fun i s =>
  (i ≠ .none → Put o "_log_request_info" .none w s y fun s => ReadP o "_colorize_request" w s y fun f s => StarAt i w s y fun l s => Called f (l ++ [t]) [] w s y K) ∧
  (¬i ≠ .none → GetOr o "_log_is_error" (.bool false) w s y fun e s => Truth e w s y fun b s =>
    (b = true → Put o "_log_is_error" (.bool false) w s y fun s => ReadP t "error" w s y fun a s => Fmt a w s y fun a s => Fmt m w s y fun m s => ReadP t "reset" w s y fun r s => Fmt r w s y fun r s => K (.str (a ++ (m ++ r))) s) ∧ (¬b = true → K m s))
theorem bodyOf_iff {β : Type} {o t m w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : BodyOf o t m w s y K ↔ y = Then (bodyOf o t m w s) k := by
  unfold BodyOf bodyOf; sl0
  exact getOr_iff fun _ _ => if_iff (put_iff fun _ _ => readP_iff fun _ _ => star_iff fun _ _ => called_iff h) (getOr_iff fun _ _ => truth_iff fun _ _ => if_iff (put_iff fun _ _ => readP_iff fun _ _ => fmt_iff fun _ _ => fmt_iff fun _ _ => readP_iff fun _ _ => fmt_iff fun _ _ => h _ _) (h _ _))
def LogMessageAt (a : LogArgs) (w : World) (s : S) (y : R V) : Prop := ModAt a.1 a.2.2.1 a.2.2.2 w s y fun v s => Translated a.2.1 v w s y fun m s => ReadP (.meth (cs "sys")) "stderr" w s y fun e s =>
  On (w.ask "_colorize.get_theme" [] s [(cs "tty_file", e)]) y fun g s => ReadP g "http_server" w s y fun t s => BodyOf a.2.1 t m w s y fun m s =>
  ReadP (.meth (cs "sys")) "stderr" w s y fun e s => ReadP e "write" w s y fun p s => ReadP t "timestamp" w s y fun x s => Fmt x w s y fun x s => Meth a.2.1 "address_string" [] w s y fun b s => Fmt b w s y fun b s =>
  Meth a.2.1 "log_date_time_string" [] w s y fun d s => Fmt d w s y fun d s => ReadP t "reset" w s y fun r s => Fmt r w s y fun r s => Fmt m w s y fun m s =>
  Called p [.str (x ++ (b ++ (cs " - - [" ++ (d ++ (cs "]" ++ (r ++ (cs " " ++ (m ++ [10]))))))))] [] w s y fun _ s => y = (.ok .none, s)
theorem logMessage_iff {a w s y} : LogMessageAt a w s y ↔ y = logMessage a w s := by
  unfold LogMessageAt logMessage stderrM; sl0
  refine mod_iff fun _ _ => translated_iff fun _ _ => readP_iff fun _ _ => on_iff fun _ _ => readP_iff fun _ _ => bodyOf_iff fun _ _ => ?_
  sl
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Hs
