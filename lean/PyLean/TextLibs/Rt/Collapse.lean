import PyLean.TextLibs.Rt.Params

/-! `email.utils.collapse_rfc2231_value` (Lib/email/utils.py:452-473) on texts and on the triples of `decode_params`. -/

set_option linter.deprecated false
namespace PyLean.TextLibs.Rt.Par

open PyLean PyLean.JsonMod PyLean.JsonMod.Any PyLean.TextLibs.Gp PyLean.TextLibs.Ck PyLean.TextLibs.Em
open PyLean.JsonMod.DecObj (JM Exn Out raise lift bind_run pure_run)

/-- The codecs: `codecs.lookup(c)`, and `str(b, c, errors)`. Any ones. -/
structure Codecs where
  look : PStr → Except PyExc Unit
  dec : List Nat → PStr → PStr → Except PyExc PStr
def giveT (r : Except PyExc PStr) : JM St V V := match r with | .ok v => pure (.str v) | .error e => raise (.py e)
def kW (K : Codecs) : XWorld St V := { utQ 0 3 with
  call := fun f a => match f, a with
    | .glob "bytes", [.str t, .str _] => pure (.bytes (rawEsc t))
    | .glob "codecs.lookup", [.str c] => match K.look c with | .ok _ => pure (.glob "codec") | .error e => raise (.py e)
    | .glob "str", [.bytes b, .str c, .str e] => giveT (K.dec b c e)
    | _, _ => (utQ 0 3).call f a }

def lowHex (c : Nat) : Prop := (48 ≤ c ∧ c ≤ 57) ∨ (97 ≤ c ∧ c ≤ 102)
def hexVal (l : PStr) : Nat := l.foldl (fun n c => 16 * n + (if c < 58 then c - 48 else c - 87)) 0
/-- `c` in `w` hexadecimal digits, small letters -/
def InHex (w c : Nat) (l : PStr) : Prop := l.length = w ∧ (∀ d ∈ l, lowHex d) ∧ hexVal l = c
/-- The bytes of a text: a character below 256 is its byte; each other one is backslash, `u` and four hexadecimal digits, or `U` and eight of them from 65536 on. -/
inductive Raw : PStr → List Nat → Prop
  | nil : Raw [] []
  | byte {c t r} : c < 256 → Raw t r → Raw (c :: t) (c :: r)
  | four {c l t r} : 256 ≤ c → c < 65536 → InHex 4 c l → Raw t r → Raw (c :: t) (92 :: 117 :: (l ++ r))
  | eight {c l t r} : 65536 ≤ c → InHex 8 c l → Raw t r → Raw (c :: t) (92 :: 85 :: (l ++ r))
def isLookup (e : PyExc) : Prop := e.className ∈ ["LookupError", "KeyError", "IndexError"]
instance (e : PyExc) : Decidable (isLookup e) := inferInstanceAs (Decidable (_ ∈ _))
/-- What `charset, language, value = decode_rfc2231(...)` may give for the first two -/
def optT : Option PStr → V | some t => .str t | none => .none
abbrev ColFn := Codecs → V × V × V → JM St V V
/-- `f(value, errors, fallback)`. A text: `unquote` of it. A triple: the bytes of its text, read with its charset, or with the fallback for a charset that is None; the language
is not looked at. If the codec is not known, or `str` says so, `unquote` of the text; another exception goes out. -/
def CollapseLaw (f : ColFn) : Prop := ∀ (K : Codecs) (s : St) (errors fallback : PStr),
  (∀ t, f K (.str t, .str errors, .str fallback) s = (.ok (.str (uq t)), s)) ∧
  ∀ (charset language : Option PStr) (t : PStr) (raw : List Nat), Raw t raw →
    let r := f K (.tup (.chain [optT charset, optT language, .str t]), .str errors, .str fallback) s
    let failed (e : PyExc) := r = if isLookup e then (.ok (.str (uq t)), s) else (.error (.py e), s)
    match K.look (charset.getD fallback) with
    | .error e => failed e
    | .ok _ => match K.dec raw (charset.getD fallback) errors with | .ok u => r = (.ok (.str u), s) | .error e => failed e
def collapseReal : ColFn := fun K => collapseP (kW K)
/-- Every text below 1114112 has its bytes. -/
def CollapseReal : Prop := CollapseLaw collapseReal ∧ (∀ t : PStr, (∀ c ∈ t, c < 1114112) → ∃ r, Raw t r) ∧ Unquoted

theorem hex_step (n w : Nat) : hexLow n (w + 1) = (let d := n / 16 ^ w % 16; if d < 10 then 48 + d else 87 + d) :: hexLow n w := by
  unfold hexLow; rw [List.range_succ, List.reverse_append]; rfl
theorem hex_fold (n : Nat) : ∀ (w a : Nat), (hexLow n w).foldl (fun n c => 16 * n + (if c < 58 then c - 48 else c - 87)) a = a * 16 ^ w + n % 16 ^ w
  | 0, a => by simp [hexLow, Nat.mod_one]
  | w + 1, a => by
    rw [hex_step, List.foldl_cons, hex_fold n w]
    have d : n / 16 ^ w % 16 < 16 := Nat.mod_lt _ (by omega)
    have e : n % 16 ^ (w + 1) = 16 ^ w * (n / 16 ^ w % 16) + n % 16 ^ w := by rw [Nat.pow_succ, Nat.mod_mul]; omega
    rw [e]
    dsimp only
    generalize n / 16 ^ w % 16 = q at *
    have : (if (if q < 10 then 48 + q else 87 + q) < 58 then (if q < 10 then 48 + q else 87 + q) - 48 else (if q < 10 then 48 + q else 87 + q) - 87) = q := by split <;> split <;> omega
    rw [this, Nat.pow_succ, Nat.add_mul, Nat.mul_comm (16 ^ w) q, Nat.add_assoc]
    congr 1
    rw [Nat.mul_comm (16 ^ w) 16, ← Nat.mul_assoc, Nat.mul_comm a 16]
theorem hex_in (n w : Nat) (h : n < 16 ^ w) : InHex w n (hexLow n w) := by
  refine ⟨by simp [hexLow], fun d hd => ?_, ?_⟩
  · unfold hexLow at hd
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hd
    have : n / 16 ^ i % 16 < 16 := Nat.mod_lt _ (by omega)
    unfold lowHex; dsimp only; split <;> omega
  · unfold hexVal; rw [hex_fold, Nat.mod_eq_of_lt h]; simp
theorem raw_total : ∀ t : PStr, (∀ c ∈ t, c < 1114112) → Raw t (rawEsc t)
  | [], _ => .nil
  | c :: t, h => by
    have ih := raw_total t fun x hx => h x (List.mem_cons_of_mem _ hx)
    have hc := h c (by simp)
    have e : rawEsc (c :: t) = (if c < 256 then [c] else if c < 65536 then [92, 117] ++ hexLow c 4 else [92, 85] ++ hexLow c 8) ++ rawEsc t := rfl
    rw [e]
    by_cases h1 : c < 256
    · rw [if_pos h1]; exact .byte h1 ih
    by_cases h2 : c < 65536
    · rw [if_neg h1, if_pos h2]; exact .four (by omega) h2 (hex_in c 4 h2) ih
    · rw [if_neg h1, if_neg h2]; exact .eight (by omega) (hex_in c 8 (by omega)) ih
theorem inHex_one : ∀ (a b : PStr), a.length = b.length → (∀ d ∈ a, lowHex d) → (∀ d ∈ b, lowHex d) → ∀ x y, a.foldl (fun n c => 16 * n + (if c < 58 then c - 48 else c - 87)) x = b.foldl (fun n c => 16 * n + (if c < 58 then c - 48 else c - 87)) y → a = b ∧ x = y
  | [], [], _, _, _, x, y, h => ⟨rfl, h⟩
  | [], _ :: _, h, _, _, _, _, _ => by cases h
  | _ :: _, [], h, _, _, _, _, _ => by cases h
  | c :: a, d :: b, h, ha, hb, x, y, e => by
    obtain ⟨r, q⟩ := inHex_one a b (by simpa using h) (fun z m => ha z (List.mem_cons_of_mem _ m)) (fun z m => hb z (List.mem_cons_of_mem _ m)) _ _ e
    have h1 := ha c (by simp); have h2 := hb d (by simp)
    unfold lowHex at h1 h2
    subst r
    have : c = d ∧ x = y := by
      dsimp only at q
      split at q <;> split at q <;> omega
    exact ⟨by rw [this.1], this.2⟩
/-- A text has only one text of bytes. -/
theorem raw_one {t r} (h : Raw t r) : ∀ r', Raw t r' → r = r' := by
  have key : ∀ {w c a b}, InHex w c a → InHex w c b → a = b := fun h1 h2 => (inHex_one _ _ (h1.1.trans h2.1.symm) h1.2.1 h2.2.1 0 0 (h1.2.2.trans h2.2.2.symm)).1
  induction h with
  | nil => intro r' h'; cases h'; rfl
  | byte h1 _ ih => intro r' h'; cases h' with
    | byte _ x => rw [ih _ x]
    | four _ _ _ _ => omega
    | eight _ _ _ => omega
  | four h1 h2 h3 _ ih => intro r' h'; cases h' with
    | byte _ _ => omega
    | four _ _ y x => rw [ih _ x, key h3 y]
    | eight _ _ _ => omega
  | eight h1 h3 _ ih => intro r' h'; cases h' with
    | byte _ _ => omega
    | four _ _ _ _ => omega
    | eight _ y x => rw [ih _ x, key h3 y]
theorem raw_small {t r} (h : Raw t r) : ∀ c ∈ t, c < 4294967296 := by
  induction h with
  | nil => intro c h; cases h
  | byte _ _ ih => intro c h; rcases List.mem_cons.1 h with rfl | h; omega; exact ih c h
  | four _ _ _ _ ih => intro c h; rcases List.mem_cons.1 h with rfl | h; omega; exact ih c h
  | @eight c l _ _ _ y _ ih =>
    intro x h; rcases List.mem_cons.1 h with rfl | h
    · have bound : ∀ (l : PStr), (∀ d ∈ l, lowHex d) → ∀ a, l.foldl (fun n c => 16 * n + (if c < 58 then c - 48 else c - 87)) a < (a + 1) * 16 ^ l.length := by
        intro l; induction l with
        | nil => intro _ a; simp
        | cons d l ih =>
          intro hl a
          have h1 := hl d (by simp); unfold lowHex at h1
          have := ih (fun z m => hl z (List.mem_cons_of_mem _ m)) (16 * a + (if d < 58 then d - 48 else d - 87))
          refine Nat.lt_of_lt_of_le this ?_
          rw [List.length_cons, Nat.pow_succ, Nat.mul_comm (16 ^ l.length) 16, ← Nat.mul_assoc]
          apply Nat.mul_le_mul_right; split <;> omega
      have := bound l y.2.1 0
      rw [y.1] at this
      have e := y.2.2; unfold hexVal at e; rw [e] at this; simpa using this
    · exact ih x h
theorem raw_is {t r} (h : Raw t r) : r = rawEsc t := by
  have total : ∀ t : PStr, (∀ c ∈ t, c < 4294967296) → Raw t (rawEsc t) := by
    intro t; induction t with
    | nil => intro _; exact .nil
    | cons c t ih =>
      intro h
      have ih := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
      have hc := h c (by simp)
      have e : rawEsc (c :: t) = (if c < 256 then [c] else if c < 65536 then [92, 117] ++ hexLow c 4 else [92, 85] ++ hexLow c 8) ++ rawEsc t := rfl
      rw [e]
      by_cases h1 : c < 256
      · rw [if_pos h1]; exact .byte h1 ih
      by_cases h2 : c < 65536
      · rw [if_neg h1, if_pos h2]; exact .four (by omega) h2 (hex_in c 4 h2) ih
      · rw [if_neg h1, if_neg h2]; exact .eight (by omega) (hex_in c 8 hc) ih
  exact raw_one h _ (total t (raw_small h))

theorem kunq (K : Codecs) (t : PStr) (s : St) : g (kW K) "unquote" [.str t] s = (.ok (.str (uq t)), s) := unq_val 0 0 t s
theorem collapseReal_proven : CollapseReal := by
  refine ⟨fun K s errors fallback => ⟨fun t => kunq K t s, fun charset language t raw h => ?_⟩, fun t h => ⟨_, raw_total t h⟩, unquoted_proven⟩
  have hr := raw_is h
  subst hr
  dsimp only
  generalize hc : charset.getD fallback = c
  have e : collapseReal K (.tup (.chain [optT charset, optT language, .str t]), .str errors, .str fallback) s =
      tryX (match K.look c with | .ok _ => giveT (K.dec (rawEsc t) c errors) | .error e => raise (.py e)) ((kW K).excIs "LookupError") (fun _ => g (kW K) "unquote" [.str t]) s := by
    subst hc
    cases charset with
    | none =>
      rw [show Option.getD none fallback = fallback from rfl]
      cases hl : K.look fallback <;> (show tryX (do let _ ← (match K.look fallback with | .ok _ => pure (V.glob "codec") | .error e => raise (.py e) : JM St V V); _) _ _ s = _; rw [hl]; rfl)
    | some x =>
      rw [show Option.getD (some x) fallback = x from rfl]
      cases hl : K.look x <;> (show tryX (do let _ ← (match K.look x with | .ok _ => pure (V.glob "codec") | .error e => raise (.py e) : JM St V V); _) _ _ s = _; rw [hl]; rfl)
  rw [e]
  have fail : ∀ e : PyExc, tryX (raise (.py e)) ((kW K).excIs "LookupError") (fun _ => g (kW K) "unquote" [.str t]) s = if isLookup e then (.ok (.str (uq t)), s) else (.error (.py e), s) := fun e => by
    show (if decide (e.className ∈ ["LookupError", "KeyError", "IndexError"]) = true then g (kW K) "unquote" [.str t] s else (.error (.py e), s)) = _
    by_cases q : isLookup e
    · rw [if_pos q, show decide (e.className ∈ ["LookupError", "KeyError", "IndexError"]) = true from decide_eq_true q]; exact kunq K t s
    · rw [if_neg q, show decide (e.className ∈ ["LookupError", "KeyError", "IndexError"]) = false from decide_eq_false q]; rfl
  cases K.look c with
  | error e => exact fail e
  | ok _ =>
    dsimp only
    cases K.dec (rawEsc t) c errors with
    | ok u => rfl
    | error e => exact fail e
end PyLean.TextLibs.Rt.Par
