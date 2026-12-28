import PyLean.CoreLibs.ValMod.CsVal
import PyLean.CoreLibs.EmailMod.MsgTwo

/-!
`get_content_charset` on actual values: Lib/email/message.py:925-953

Given is what `get_param('charset', missing)` returns, or nothing if there is no such parameter.
-/

namespace PyLean.CoreLibs.ValMod.Cg

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Url (Enc)
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.Cli (raise cs bind_run pure_run raise_run)
open Mg (encOf tryX_any)

/-- What `str(b, name)` does for a name that is not in encOf: a text, an error of the codec, or no such codec -/
inductive Dec | text (t : T) | fails | unknown
  deriving DecidableEq
def hexD (n : Nat) : Nat := if n < 10 then 48 + n else 87 + n
def hexes : Nat → Nat → T
  | 0, _ => []
  | k + 1, n => hexes k (n / 16) ++ [hexD (n % 16)]
/-- One character of `t.encode('raw-unicode-escape')` -/
def rawC (c : Nat) : T := if c < 256 then [c] else if c < 65536 then 92 :: 117 :: hexes 4 c else 92 :: 85 :: hexes 8 c
def rawE (t : T) : T := t.flatMap rawC
def decode (o : T → T → Dec) (n b : T) : Dec := match encOf n with
  | some e => (match TextLibs.Url.decodeWith e .strict b with | .ok t => .text t | .error _ => .fails)
  | none => o n b
def cgC (par : Option V) (o : T → T → Dec) (n : String) (a : List V) : M Unit V V := match n, a with
  | "object()", [] => pure (.name "missing")
  | "_.get_param(_, _)", [_, _, d] => pure (par.getD d)
  | "_[_]", [.tup l, .int 0] => match l[0]? with | some v => pure v | none => unmodelled
  | "_[_]", [.tup l, .int 2] => match l[2]? with | some v => pure v | none => unmodelled
  | "_.encode(_)", [.str t, .str n] => if n = cs "raw-unicode-escape" then pure (.byt (rawE t)) else if n = cs "us-ascii" then (if t.all (fun c => decide (c < 128)) = true then pure (.byt t) else raise (.exc "UnicodeEncodeError" [])) else unmodelled
  | "str(_, _)", [.byt b, .str n] => match decode o n b with | .text t => pure (.str t) | .fails => raise (.exc "UnicodeDecodeError" []) | .unknown => raise (.exc "LookupError" [])
  | "_.lower()", [.str t] => pure (.str (lower t))
  | _, _ => unmodelled
def Wcg (par : Option V) (o : T → T → Dec) : World Unit V := { vW (fun _ _ => none) cmps with
  call := cgC par o
  same := fun a b => match a, b with | .name a, .name b => a == b | _, _ => false
  test := fun n a => match n, a with | "isinstance(_, tuple)", [.tup _] => pure true | "isinstance(_, tuple)", [_] => pure false | _, _ => unmodelled
  isExc := fun c v => isExcV c v || (c == "UnicodeError" && (isExcV "UnicodeEncodeError" v || isExcV "UnicodeDecodeError" v)) }
def cgF (par : Option V) (o : T → T → Dec) (failobj : V) : Except V V := (contentCharset (Wcg par o) (.name "self", some failobj) ()).1

/-! ### The law -/

/-- The value of hexadecimal digits in lower case -/
def valD (d : Nat) : Nat := if d < 97 then d - 48 else d - 87
def hexVal (l : T) : Nat := l.foldl (fun a d => a * 16 + valD d) 0
/-- The bytes for a character: itself below 256, or \u and four or \U and eight digits of its number -/
def RawC (c : Nat) (b : T) : Prop := (c < 256 ∧ b = [c]) ∨ ∃ d, hexVal d = c ∧ (∀ x ∈ d, (48 ≤ x ∧ x ≤ 57) ∨ (97 ≤ x ∧ x ≤ 102)) ∧ ((256 ≤ c ∧ c < 65536 ∧ d.length = 4 ∧ b = 92 :: 117 :: d) ∨ (65536 ≤ c ∧ d.length = 8 ∧ b = 92 :: 85 :: d))
inductive Raw : T → T → Prop
  | nil : Raw [] []
  | cons {c b t r} : RawC c b → Raw t r → Raw (c :: t) (b ++ r)
/-- The text of the charset is `x`: nothing for a text; for a tuple the text of which the codec makes the bytes, or, if it does not know them or is not known, the third part as it is. -/
inductive Named (o : T → T → Dec) : V → T → Prop
  | text {t} : Named o (.str t) t
  | known {c l v n e b x} : ((c = .none ∨ c = .str []) ∧ n = cs "us-ascii" ∨ c = .str n ∧ n ≠ []) → encOf n = some e → Raw v b → (∀ y ∈ x, e.fits y) → e.bytesOf x = b → Named o (.tup [c, l, .str v]) x
  | broken {c l v n e b p} : ((c = .none ∨ c = .str []) ∧ n = cs "us-ascii" ∨ c = .str n ∧ n ≠ []) → encOf n = some e → Raw v b → TextLibs.Url.decodeWith e .strict b = .error p → Named o (.tup [c, l, .str v]) v
  | other {c l v b x} : c ≠ [] → encOf c = none → Raw v b → o c b = .text x → Named o (.tup [.str c, l, .str v]) x
  | none {c l v b} : c ≠ [] → encOf c = none → Raw v b → (o c b = .fails ∨ o c b = .unknown) → Named o (.tup [.str c, l, .str v]) v
/-- `y` is `x` with a to z for A to Z. -/
def Small (x y : T) : Prop := y.length = x.length ∧ ∀ (i : Nat) (c d : Nat), x[i]? = some c → y[i]? = some d → if 65 ≤ c ∧ c ≤ 90 then d = c + 32 else d = c
def CharsetLaw (f : Option V → (T → T → Dec) → V → Except V V) : Prop := ∀ o d,
  f none o d = .ok d ∧
  ∀ v x, Named o v x → ((∃ c ∈ x, 128 ≤ c) → f (some v) o d = .ok d) ∧ ((∀ c ∈ x, c < 128) → ∃ y, Small x y ∧ f (some v) o d = .ok (.str y))

theorem hexD_ok : ∀ n, n < 16 → valD (hexD n) = n ∧ ((48 ≤ hexD n ∧ hexD n ≤ 57) ∨ (97 ≤ hexD n ∧ hexD n ≤ 102)) := by decide
theorem hexes_ok : ∀ k n, n < 16 ^ k → hexVal (hexes k n) = n ∧ (hexes k n).length = k ∧ ∀ x ∈ hexes k n, (48 ≤ x ∧ x ≤ 57) ∨ (97 ≤ x ∧ x ≤ 102)
  | 0, n, h => by simp at h; subst h; exact ⟨rfl, rfl, by simp [hexes]⟩
  | k + 1, n, h => by
    obtain ⟨h1, h2, h3⟩ := hexes_ok k (n / 16) (by rw [Nat.pow_succ] at h; omega)
    have h4 := hexD_ok (n % 16) (by omega)
    refine ⟨?_, by simp [hexes, h2], fun x hx => ?_⟩
    · unfold hexVal at h1 ⊢; rw [hexes, List.foldl_append, h1]; simp [h4.1]; omega
    · rw [hexes] at hx; rcases List.mem_append.1 hx with hx | hx
      · exact h3 x hx
      · rw [List.mem_singleton.1 hx]; exact h4.2
theorem dig_inj {x y : Nat} (hx : (48 ≤ x ∧ x ≤ 57) ∨ (97 ≤ x ∧ x ≤ 102)) (hy : (48 ≤ y ∧ y ≤ 57) ∨ (97 ≤ y ∧ y ≤ 102)) (h : valD x = valD y) : x = y := by
  unfold valD at h; split at h <;> split at h <;> omega
theorem dig_lt {x : Nat} (hx : (48 ≤ x ∧ x ≤ 57) ∨ (97 ≤ x ∧ x ≤ 102)) : valD x < 16 := by unfold valD; split <;> omega
theorem hexVal_snoc (d : T) (x : Nat) : hexVal (d ++ [x]) = hexVal d * 16 + valD x := by unfold hexVal; rw [List.foldl_append]; rfl
theorem hex_uniq : ∀ (k : Nat) (d : T), d.length = k → (∀ x ∈ d, (48 ≤ x ∧ x ≤ 57) ∨ (97 ≤ x ∧ x ≤ 102)) → d = hexes k (hexVal d)
  | 0, d, h, _ => List.eq_nil_of_length_eq_zero h
  | k + 1, d, h, hd => by
    rcases List.eq_nil_or_concat d with rfl | ⟨d', x, rfl⟩
    · cases h
    · have hx := hd x (by simp)
      have i := hex_uniq k d' (by simpa using h) fun y hy => hd y (by simp [hy])
      have hl := dig_lt hx
      rw [List.concat_eq_append] at *
      rw [hexVal_snoc, hexes, show (hexVal d' * 16 + valD x) / 16 = hexVal d' by omega, show (hexVal d' * 16 + valD x) % 16 = valD x by omega, ← i]
      congr 2
      exact dig_inj hx (hexD_ok _ hl).2 (hexD_ok _ hl).1.symm
theorem rawC_iff (c : Nat) (b : T) (hc : c < 16 ^ 8) : RawC c b ↔ b = rawC c := by
  unfold RawC rawC
  constructor
  · rintro (⟨h, rfl⟩ | ⟨d, rfl, h2, ⟨h3, h4, h5, rfl⟩ | ⟨h3, h5, rfl⟩⟩)
    · rw [if_pos h]
    · rw [if_neg (by omega), if_pos h4, ← hex_uniq 4 d h5 h2]
    · rw [if_neg (by omega), if_neg (by omega), ← hex_uniq 8 d h5 h2]
  · rintro rfl
    by_cases h : c < 256
    · rw [if_pos h]; exact .inl ⟨h, rfl⟩
    · right; rw [if_neg h]
      by_cases h' : c < 65536
      · rw [if_pos h']; have := hexes_ok 4 c (by omega); exact ⟨_, this.1, this.2.2, .inl ⟨by omega, h', this.2.1, rfl⟩⟩
      · rw [if_neg h']; have := hexes_ok 8 c hc; exact ⟨_, this.1, this.2.2, .inr ⟨by omega, this.2.1, rfl⟩⟩
theorem rawE_ok : ∀ t : T, (∀ c ∈ t, c < 16 ^ 8) → Raw t (rawE t)
  | [], _ => .nil
  | c :: t, h => .cons ((rawC_iff c _ (h c (by simp))).2 rfl) (rawE_ok t fun x hx => h x (by simp [hx]))
theorem rawC_det {c : Nat} {b : T} (h : RawC c b) : b = rawC c := by
  refine (rawC_iff c b ?_).1 h
  rcases h with ⟨h, _⟩ | ⟨d, rfl, h2, h3⟩
  · omega
  · have key : ∀ k (d : T), d.length = k → (∀ x ∈ d, (48 ≤ x ∧ x ≤ 57) ∨ (97 ≤ x ∧ x ≤ 102)) → hexVal d < 16 ^ k := by
      intro k; induction k with
      | zero => intro d h _; rw [List.eq_nil_of_length_eq_zero h]; decide
      | succ k ih =>
        intro d h hd
        rcases List.eq_nil_or_concat d with rfl | ⟨d', x, rfl⟩
        · cases h
        · rw [List.concat_eq_append] at *
          have := ih d' (by simpa using h) fun y hy => hd y (by simp [hy])
          have := dig_lt (hd x (by simp))
          rw [hexVal_snoc, Nat.pow_succ]; omega
    rcases h3 with ⟨_, h, _, _⟩ | ⟨_, h, _⟩
    · omega
    · exact key 8 d h h2
theorem raw_det {t b : T} (h : Raw t b) : b = rawE t := by
  induction h with
  | nil => rfl
  | cons h1 _ ih => rw [rawC_det h1, ih]; rfl
theorem ascLow : ∀ c, c < 128 → (if 65 ≤ c ∧ c ≤ 90 then UnicodeObj.pyToLower c = c + 32 else UnicodeObj.pyToLower c = c) := by decide
theorem small_lower {x : T} (hx : ∀ c ∈ x, c < 128) : Small x (lower x) := by
  have h : lower x = x.map UnicodeObj.pyToLower := by
    unfold lower UnicodeObj.unicodeLower
    rw [if_pos (by unfold UnicodeObj.isAscii; simpa using hx)]; rfl
  rw [h]
  refine ⟨by simp, fun i c d h1 h2 => ?_⟩
  rw [List.getElem?_map, h1] at h2; injection h2 with h2; subst h2
  exact ascLow c (hx c (List.mem_of_getElem? h1))
/-- What follows when the text is found -/
theorem tail_run (par : Option V) (o : T → T → Dec) (d : V) (x : T) :
    ((do
      let ascii ← Cli.tryX (do do_ (Wcg par o) "_.encode(_)" [.str x, (Wcg par o).s "us-ascii"]; return true) (on (Wcg par o) "UnicodeError" fun _ => return false)
      if ascii = false then return d else (Wcg par o).call "_.lower()" [.str x] : M Unit V V) ()).1 = .ok (if x.all (fun c => decide (c < 128)) = true then .str (lower x) else d) := by
  have a : do_ (Wcg par o) "_.encode(_)" [.str x, (Wcg par o).s "us-ascii"] () = (if x.all (fun c => decide (c < 128)) = true then .ok () else .error (.exc "UnicodeEncodeError" []), ()) := by
    show ((if cs "us-ascii" = cs "raw-unicode-escape" then pure (.byt (rawE x)) else if cs "us-ascii" = cs "us-ascii" then (if x.all (fun c => decide (c < 128)) = true then pure (V.byt x) else raise (.exc "UnicodeEncodeError" [])) else unmodelled : M Unit V V) >>= fun _ => pure () : M Unit V Unit) () = _
    rw [if_neg (by decide), if_pos rfl]
    cases x.all (fun c => decide (c < 128)) <;> rfl
  rw [bind_run, tryX_any, bind_run, a]
  cases x.all (fun c => decide (c < 128)) <;> rfl
/-- The text of a tuple -/
def tupT (o : T → T → Dec) (c : V) (v : T) : T := match decode o (match c with | .str (a :: n) => a :: n | _ => cs "us-ascii") (rawE v) with | .text x => x | _ => v
theorem tuple_run (par : Option V) (o : T → T → Dec) (c l : V) (v : T) (hc : c = .none ∨ ∃ n, c = .str n) : charsetText (Wcg par o) (.tup [c, l, .str v]) () = (.ok (.str (tupT o c v)), ()) := by
  have key : ∀ n, Cli.tryX (do
      let b ← (Wcg par o).call "_.encode(_)" [.str v, (Wcg par o).s "raw-unicode-escape"]
      (Wcg par o).call "str(_, _)" [b, .str n]) (onAny (Wcg par o) ["LookupError", "UnicodeError"] fun _ => idx (Wcg par o) (.tup [c, l, .str v]) ((Wcg par o).int 2)) () = (.ok (.str (match decode o n (rawE v) with | .text x => x | _ => v)), ()) := by
    intro n
    rw [tryX_any, bind_run, show (Wcg par o).call "_.encode(_)" [.str v, (Wcg par o).s "raw-unicode-escape"] () = (.ok (.byt (rawE v)), ()) from rfl]; dsimp only
    rw [show (Wcg par o).call "str(_, _)" [.byt (rawE v), .str n] () = (match decode o n (rawE v) with | .text t => pure (.str t) | .fails => raise (.exc "UnicodeDecodeError" []) | .unknown => raise (.exc "LookupError" []) : M Unit V V) () from rfl]
    cases decode o n (rawE v) <;> rfl
  unfold tupT
  rcases hc with rfl | ⟨n, rfl⟩
  · exact key (cs "us-ascii")
  · cases n with
    | nil => exact key (cs "us-ascii")
    | cons a n => exact key (a :: n)
theorem run_text (o : T → T → Dec) (d : V) (x : T) : cgF (some (.str x)) o d = .ok (if x.all (fun c => decide (c < 128)) = true then .str (lower x) else d) := tail_run (some (.str x)) o d x
theorem run_tuple (o : T → T → Dec) (d c l : V) (v : T) (hc : c = .none ∨ ∃ n, c = .str n) : cgF (some (.tup [c, l, .str v])) o d = .ok (if (tupT o c v).all (fun c => decide (c < 128)) = true then .str (lower (tupT o c v)) else d) := by
  refine Eq.trans ?_ (tail_run (some (.tup [c, l, .str v])) o d (tupT o c v))
  show ((charsetText (Wcg (some (.tup [c, l, .str v])) o) (.tup [c, l, .str v]) >>= _ : M Unit V V) ()).1 = _
  rw [bind_run, tuple_run _ o c l v hc]; rfl
theorem dec_known {o : T → T → Dec} {c : V} {n v : T} {e : Enc} (hc : (c = .none ∨ c = .str []) ∧ n = cs "us-ascii" ∨ c = .str n ∧ n ≠ []) (he : encOf n = some e) :
    tupT o c v = match TextLibs.Url.decodeWith e .strict (rawE v) with | .ok t => t | .error _ => v := by
  have h : tupT o c v = match decode o n (rawE v) with | .text x => x | _ => v := by
    rcases hc with ⟨rfl | rfl, rfl⟩ | ⟨rfl, h⟩
    · rfl
    · rfl
    · cases n with
      | nil => exact absurd rfl h
      | cons a n => rfl
  rw [h]; unfold decode; rw [he]; dsimp only
  cases hd : TextLibs.Url.decodeWith e .strict (rawE v) <;> simp only [hd]
theorem named_run {o : T → T → Dec} {v : V} {x : T} (h : Named o v x) (d : V) : cgF (some v) o d = .ok (if x.all (fun c => decide (c < 128)) = true then .str (lower x) else d) := by
  cases h with
  | text => exact run_text o d x
  | @known c l v n e b _ hc he hr hf hb =>
    have ht : tupT o c v = x := by rw [dec_known hc he, ← raw_det hr, ← hb, TextLibs.Url.decodeWith_fits e .strict x hf]
    rw [run_tuple o d c l v (by rcases hc with ⟨rfl | rfl, _⟩ | ⟨rfl, _⟩; exacts [.inl rfl, .inr ⟨_, rfl⟩, .inr ⟨_, rfl⟩]), ht]
  | @broken c l _ n e b p hc he hr hb =>
    have ht : tupT o c x = x := by rw [dec_known hc he, ← raw_det hr, hb]
    rw [run_tuple o d c l x (by rcases hc with ⟨rfl | rfl, _⟩ | ⟨rfl, _⟩; exacts [.inl rfl, .inr ⟨_, rfl⟩, .inr ⟨_, rfl⟩]), ht]
  | @other c l v b _ hc he hr hb =>
    have ht : tupT o (.str c) v = x := by
      cases c with
      | nil => exact absurd rfl hc
      | cons a n => unfold tupT decode; dsimp only; rw [he, ← raw_det hr]; dsimp only; rw [hb]
    rw [run_tuple o d _ l v (.inr ⟨_, rfl⟩), ht]
  | @none c l _ b hc he hr hb =>
    have ht : tupT o (.str c) x = x := by
      cases c with
      | nil => exact absurd rfl hc
      | cons a n => unfold tupT decode; dsimp only; rw [he, ← raw_det hr]; dsimp only; rcases hb with hb | hb <;> rw [hb]
    rw [run_tuple o d _ l x (.inr ⟨_, rfl⟩), ht]
theorem charsetLaw_proven : CharsetLaw cgF := by
  intro o d
  refine ⟨rfl, fun v x h => ⟨fun ⟨c, h1, h2⟩ => ?_, fun h1 => ⟨lower x, small_lower h1, ?_⟩⟩⟩
  · rw [named_run h, if_neg]; intro h3; have := List.all_eq_true.1 h3 c h1; simp at this; omega
  · rw [named_run h, if_pos]; simpa using h1

/-! ### Wrong functions -/

/-- gives the charset of a text that is not ASCII too -/
def cg_w1 (par : Option V) (o : T → T → Dec) (d : V) : Except V V := match par with | some (.str t) => .ok (.str (lower t)) | p => cgF p o d
/-- does not decode a tuple -/
def cg_w2 (par : Option V) (o : T → T → Dec) (d : V) : Except V V := match par with | some (.tup [_, _, v]) => cgF (some v) o d | p => cgF p o d
/-- gives failobj for a tuple whose charset is not known -/
def cg_w3 (par : Option V) (o : T → T → Dec) (d : V) : Except V V := match par with | some (.tup [.str c, l, .str v]) => (match decode o c (rawE v) with | .text _ => cgF (some (.tup [.str c, l, .str v])) o d | _ => .ok d) | p => cgF p o d
/-- keeps the case -/
def cg_w4 (par : Option V) (o : T → T → Dec) (d : V) : Except V V := match par with | some (.str t) => .ok (if t.all (fun c => decide (c < 128)) = true then .str t else d) | p => cgF p o d
def got (r : Except V V) : T := match r with | .ok (.str t) => t | _ => [0]
def oT (n _b : T) : Dec := if n = cs "utf-16" then .text (cs "x") else .unknown
theorem cg_w1_no : ¬CharsetLaw cg_w1 := fun h => absurd (congrArg got (((h oT .none).2 _ (cs "é") .text).1 (by decide))) (by decide +kernel)
theorem same_small {x y : T} (h : Small x y) (hx : ∀ c ∈ x, ¬(65 ≤ c ∧ c ≤ 90)) : y = x := by
  refine List.ext_getElem? fun i => ?_
  cases hi : x[i]? with
  | none => rw [List.getElem?_eq_none_iff] at hi ⊢; rw [h.1]; exact hi
  | some c =>
    have hl : i < y.length := by rw [h.1]; exact (List.getElem?_eq_some_iff.1 hi).1
    rw [List.getElem?_eq_getElem hl]
    have := h.2 i c y[i] hi (List.getElem?_eq_getElem hl)
    rw [if_neg (hx c (List.mem_of_getElem? hi))] at this; rw [this]
theorem cg_no (f : Option V → (T → T → Dec) → V → Except V V) (v : V) (x : T) (hv : Named oT v x) (hx : ∀ c ∈ x, c < 128 ∧ ¬(65 ≤ c ∧ c ≤ 90)) (h : got (f (some v) oT .none) ≠ x) : ¬CharsetLaw f := by
  intro hf
  obtain ⟨y, h1, h2⟩ := ((hf oT .none).2 v x hv).2 fun c hc => (hx c hc).1
  rw [h2, same_small h1 fun c hc => (hx c hc).2] at h; exact h rfl
theorem cg_w2_no : ¬CharsetLaw cg_w2 := cg_no _ (.tup [.str (cs "utf-16"), .none, .str (cs "a")]) (cs "x") (.other (by decide) (by decide) (rawE_ok _ (by decide)) (by decide)) (by decide) (by decide +kernel)
theorem cg_w3_no : ¬CharsetLaw cg_w3 := cg_no _ (.tup [.str (cs "none"), .none, .str (cs "a")]) (cs "a") (.none (by decide) (by decide) (rawE_ok _ (by decide)) (by decide)) (by decide) (by decide +kernel)
theorem cg_w4_no : ¬CharsetLaw cg_w4 := by
  intro h
  obtain ⟨y, h1, h2⟩ := ((h oT .none).2 (.str (cs "A")) (cs "A") .text).2 (by decide)
  have h3 : y = cs "A" := by injection h2 with h2; injection h2 with h2; exact h2.symm
  subst h3
  have := h1.2 0 65 65 rfl rfl
  simp at this
/-- The law of the body itself -/
def CharsetReal : Prop := CharsetLaw cgF
theorem charsetReal_proven : CharsetReal := charsetLaw_proven
end PyLean.CoreLibs.ValMod.Cg
