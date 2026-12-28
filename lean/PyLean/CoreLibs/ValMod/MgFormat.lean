import PyLean.CoreLibs.ValMod.MgType
import PyLean.CoreLibs.ValMod.Mail
import PyLean.CoreLibs.ValMod.Request

/-!
`_formatparam` on actual texts: Lib/email/message.py:39-71. `utils.quote` puts a backslash before each backslash and quotation mark (Lib/email/utils.py, email.utils.quote); `utils.encode_rfc2231` is `charset'language'` and `urllib.parse.quote` of the text without safe characters. The codecs are ASCII, UTF-8 and Latin-1.
-/

namespace PyLean.CoreLibs.ValMod.Mg

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod
open PyLean.TextLibs.Url (Enc alwaysSafeSet hexUpper quoteSpec)
open PyLean.CoreLibs.Cli (raise cs bind_run pure_run raise_run)

theorem tryX_any {S α : Type} (m : M S V α) (h : V → Option (M S V α)) (s : S) : PyLean.CoreLibs.Cli.tryX m h s = match m s with
    | (.ok a, s) => (.ok a, s) | (.error e, s) => match h e with | some k => k s | none => (.error e, s) := by
  unfold PyLean.CoreLibs.Cli.tryX; rcases m s with ⟨x | _, _⟩
  · dsimp only; cases h x <;> rfl
  · rfl
/-- `[ \(\)<>@,;:\\"/\[\]\?=]` -/
def specials : T := cs " ()<>@,;:\\\"/[]?="
def encOf (n : T) : Option Enc := if n = [] ∨ n = cs "ascii" ∨ n = cs "us-ascii" then some .ascii else if n = cs "utf-8" then some .utf8 else if n = cs "iso-8859-1" ∨ n = cs "latin-1" then some .latin1 else none
def fitB (e : Enc) (c : Nat) : Bool := match e with | .utf8 => decide (c ≤ UnicodeObj.maxUnicode) && !UnicodeObj.isSurrogate c | .ascii => decide (c < 128) | .latin1 => decide (c < 256)
theorem fitB_iff (e : Enc) (c : Nat) : fitB e c = true ↔ e.fits c := by cases e <;> simp [fitB, Enc.fits]
/-- The UnicodeEncodeError for the text `v`: it names the codec, the text, and the first run of characters that do not fit. -/
def unfitErr (e : Enc) (v : T) : V :=
  let a := (v.takeWhile (fitB e)).length
  .exc "UnicodeEncodeError" [.str (cs (match e with | .utf8 => "utf-8" | .ascii => "ascii" | .latin1 => "latin-1")), .str v, .int a, .int (a + ((v.drop a).takeWhile fun c => !fitB e c).length : Nat),
    .str (cs (match e with | .utf8 => "surrogates not allowed" | .ascii => "ordinal not in range(128)" | .latin1 => "ordinal not in range(256)"))]
def nameT : V → T | .str t => t | _ => cs "None"
def rfcV (v c l : V) : Option (M Unit V V) := match v with
  | .str t => match (match c with | .none => some Enc.ascii | .str n => encOf n | _ => none) with
    | some e => some (match TextLibs.Url.quote (.str t) (.str []) (some e) none with
      | .ok q => pure (.str (if isNoneV c = true ∧ isNoneV l = true then q else nameT c ++ 39 :: ((match l with | .str t => t | _ => []) ++ 39 :: q)))
      | .error _ => raise (unfitErr e t))
    | none => none
  | _ => none
def fmtT (n : String) (a : List V) : Option (M Unit V V) := match n, a with
  | "_ % _", [.str f, .tup [.str a, .str b]] => some (if f = cs "%s=%s" then pure (.str (a ++ 61 :: b)) else if f = cs "%s=\"%s\"" then pure (.str (a ++ 61 :: 34 :: (b ++ [34]))) else unmodelled)
  | "utils.quote(_)", [.str t] => some (pure (.str (TextLibs.Email.makeQuotedPairs t)))
  | "utils.encode_rfc2231(_, _, _)", [v, c, l] => rfcV v c l
  | "_.encode(_)", [.str t, .str n] => if n = cs "ascii" then some (if t.all (fitB .ascii) = true then pure (.byt t) else raise (unfitErr .ascii t)) else none
  | n, a => txt n a
def fmtC (n : String) (a : List V) : Option Bool := match n, a with
  | "isinstance(_, tuple)", [.tup _] => some true
  | "isinstance(_, tuple)", [.str _] => some false
  | "tspecials.search(_)", [.str t] => some (t.any specials.contains)
  | n, a => cmps n a
/-- `tspecials.search(x)` is a match or None; only its truth is used. -/
def Wfo : World Unit V := vW (fun n a => match n, a with | "tspecials.search(_)", [.str t] => some (pure (if t.any specials.contains = true then .mat t 0 1 [] else .none)) | n, a => fmtT n a) fmtC
def fmtF (p : T) (v : Option V) (q : Option Bool) : Except V V := out (formatParam Wfo (.str p, v, q.map .bool))

/-! ### The statement -/

/-- `q` has for each byte of `b` the byte itself, if it is one of the 66 characters that a URL never escapes, else `%` and its two hexadecimal digits in upper case. -/
inductive Perc : T → T → Prop
  | nil : Perc [] []
  | keep (c : Nat) (b q : T) (h : c ∈ alwaysSafeSet) (r : Perc b q) : Perc (c :: b) (c :: q)
  | esc (h l : Nat) (b q : T) (h1 : h < 16) (h2 : l < 16) (h3 : 16 * h + l ∉ alwaysSafeSet) (r : Perc b q) : Perc ((16 * h + l) :: b) (37 :: hexUpper.getD h 0 :: hexUpper.getD l 0 :: q)
theorem perc_iff {b q : T} (hb : ∀ c ∈ b, c < 256) : Perc b q ↔ q = b.flatMap (quoteSpec []) := by
  induction b generalizing q with
  | nil => constructor
           · intro h; cases h; rfl
           · rintro rfl; exact .nil
  | cons c b ih =>
    have ih := fun q => ih (q := q) (fun d hd => hb d (by simp [hd]))
    have hc := hb c (by simp)
    rw [List.flatMap_cons]
    constructor
    · intro h
      generalize hx : c :: b = x at h
      cases h with
      | nil => cases hx
      | keep d b' q' h r => injection hx with h1 h2; subst h1; subst h2; rw [(ih _).1 r]; unfold quoteSpec; rw [ite_eq_left (.inl h)]; rfl
      | esc d l b' q' h1 h2 h3 r =>
        injection hx with h4 h5; subst h5; rw [(ih _).1 r, h4]; unfold quoteSpec
        rw [ite_eq_right (by simpa using h3), show (16 * d + l) / 16 = d by omega, show (16 * d + l) % 16 = l by omega]; rfl
    · rintro rfl
      unfold quoteSpec
      by_cases h : c ∈ alwaysSafeSet
      · rw [ite_eq_left (.inl h)]; exact .keep _ _ _ h ((ih _).2 rfl)
      · rw [ite_eq_right (by simpa using h)]
        have h1 : c = 16 * (c / 16) + c % 16 := by omega
        have := Perc.esc (c / 16) (c % 16) b _ (by omega) (by omega) (by rw [← h1]; exact h) ((ih _).2 rfl)
        rw [← h1] at this; exact this
/-- The text for a parameter. For None or an empty value it is the name alone. An ASCII value stands after `=`: in quotation marks, with a backslash before each `"` and backslash, if `quote` is true (it is by default) or the value has one of the characters ` ()<>@,;:\"/[]?=`; else as it is. Any other text gives name`*=utf-8''` and its UTF-8 bytes with percent escapes, a tuple of charset, language and text the same with its charset and language; a text that does not fit into the charset is a UnicodeEncodeError. -/
def FormatLaw (f : T → Option V → Option Bool → Except V V) : Prop := ∀ (p : T) (q : Option Bool),
  (∀ v, v = none ∨ v = some .none ∨ v = some (.str []) → f p v q = .ok (.str p)) ∧
  (∀ v : T, v ≠ [] → (∀ c ∈ v, c < 128) →
    ((q ≠ some false ∨ ∃ c ∈ v, c ∈ specials) → ∃ m, Sm.Escaped m v ∧ f p (some (.str v)) q = .ok (.str (p ++ cs "=\"" ++ m ++ cs "\""))) ∧
    (q = some false → (∀ c ∈ v, c ∉ specials) → f p (some (.str v)) q = .ok (.str (p ++ cs "=" ++ v)))) ∧
  (∀ v : T, (∃ c ∈ v, 128 ≤ c) →
    (Clean v → ∃ x, Perc (utf8 v) x ∧ f p (some (.str v)) q = .ok (.str (p ++ cs "*=utf-8''" ++ x))) ∧
    ((∃ c ∈ v, UnicodeObj.isSurrogate c = true) → f p (some (.str v)) q = .error (unfitErr .utf8 v))) ∧
  ∀ (c l v : T) (e : Enc), encOf c = some e →
    ((∀ x ∈ v, e.fits x) → ∃ x, Perc (e.bytesOf v) x ∧ f p (some (.tup [.str c, .str l, .str v])) q = .ok (.str (p ++ cs "*=" ++ c ++ cs "'" ++ l ++ cs "'" ++ x))) ∧
    ((∃ x ∈ v, e.unfit x = true) → f p (some (.tup [.str c, .str l, .str v])) q = .error (unfitErr e v))
theorem quote_fits {e : Enc} {v : T} (h : ∀ c ∈ v, e.fits c) : TextLibs.Url.quote (.str v) (.str []) (some e) none = .ok ((e.bytesOf v).flatMap (quoteSpec [])) := by
  have hb := TextLibs.Url.bytesOf_lt e v h
  cases v with
  | nil => cases e <;> rfl
  | cons c r =>
    have hq := TextLibs.Url.quoteFromBytes_eq (e.bytesOf (c :: r)) false (.str []) [] rfl
    rw [TextLibs.Url.flatMap_quoteSpec _ _ hb] at hq
    simp only [TextLibs.Url.quote, List.isEmpty_cons, Bool.false_eq_true, ite_false, Option.getD_some, Option.getD_none, TextLibs.Url.encodeWith_fits e .strict _ h, bind, Except.bind]
    exact hq
theorem rfc_fits {e : Enc} {v c l : T} (hc : encOf c = some e) (h : ∀ x ∈ v, e.fits x) : Wfo.call "utils.encode_rfc2231(_, _, _)" [.str v, .str c, .str l] () = (.ok (.str (c ++ 39 :: (l ++ 39 :: (e.bytesOf v).flatMap (quoteSpec [])))), ()) := by
  show ((rfcV (.str v) (.str c) (.str l)).getD unmodelled) () = _
  unfold rfcV; simp only [hc, quote_fits h]; rfl
theorem rfc_unfit {e : Enc} {v c l : T} (hc : encOf c = some e) (h : ∃ x ∈ v, e.unfit x = true) : Wfo.call "utils.encode_rfc2231(_, _, _)" [.str v, .str c, .str l] () = (.error (unfitErr e v), ()) := by
  show ((rfcV (.str v) (.str c) (.str l)).getD unmodelled) () = _
  obtain ⟨x, hx, _⟩ := TextLibs.Url.quote_str_raises v (.str []) (some e) none (by obtain ⟨c, h, _⟩ := h; rintro rfl; cases h) h (.inl rfl)
  unfold rfcV; simp only [hc, hx]; rfl
theorem formatLaw_proven : FormatLaw fmtF := by
  intro p q
  have tq : ∀ b : V, Wfo.truth ((q.map V.bool).getD (Wfo.bool true)) () = (.ok (q.getD true), ()) := by intro _; cases q <;> rfl
  refine ⟨?_, fun v hv ha => ?_, fun v hv => ?_, fun c l v e he => ?_⟩
  · rintro v (rfl | rfl | rfl) <;> rfl
  · have a1 : Wfo.num "len(_)" [.str v] () = (.ok (v.length : Int), ()) := rfl
    have hl : decide ((v.length : Int) > 0) = true := by cases v <;> simp at hv ⊢
    have a2 : Wfo.test "isinstance(_, tuple)" [.str v] () = (.ok false, ()) := rfl
    have a3 : Wfo.call "_.encode(_)" [.str v, Wfo.s "ascii"] () = (.ok (.byt v), ()) := by
      have : v.all (fitB .ascii) = true := by simpa [fitB] using ha
      show ((if v.all (fitB .ascii) = true then pure (.byt v) else _ : M Unit V V)) () = _
      rw [ite_eq_left this]; rfl
    have a4 : asks Wfo "tspecials.search(_)" [.str v] () = (.ok (v.any specials.contains), ()) := by
      show (do let x ← Wfo.call "tspecials.search(_)" [.str v]; Wfo.truth x : M Unit V Bool) () = _
      rw [bind_run, show Wfo.call "tspecials.search(_)" [.str v] () = (.ok (if v.any specials.contains = true then .mat v 0 1 [] else .none), ()) from rfl]
      cases v.any specials.contains <;> rfl
    have a5 : Wfo.call "utils.quote(_)" [.str v] () = (.ok (.str (TextLibs.Email.makeQuotedPairs v)), ()) := rfl
    have key : fmtF p (some (.str v)) q = .ok (.str (if q.getD true || v.any specials.contains then p ++ 61 :: 34 :: (TextLibs.Email.makeQuotedPairs v ++ [34]) else p ++ 61 :: v)) := by
      unfold fmtF out formatParam orB
      simp only [bind_run, Option.getD_some, show Wfo.isNone (.str v) = false from rfl, Bool.false_eq_true, ite_false, a1, hl, a2, tryX_any, a3, do_, pure_run, Bool.true_eq_false, tq .none]
      cases hq : q.getD true
      · simp only [Bool.false_eq_true, ite_false, a4, Bool.false_or]
        cases v.any specials.contains
        · simp only [Bool.false_eq_true, ite_false]; rfl
        · simp only [ite_true, bind_run, a5]; rfl
      · simp only [ite_true, pure_run, bind_run, a5, Bool.true_or]; rfl
    refine ⟨fun h => ⟨_, (Sm.escaped_iff v _).2 rfl, ?_⟩, fun h1 h2 => ?_⟩
    · have : (q.getD true || v.any specials.contains) = true := by
        rcases h with h | ⟨c, h1, h2⟩
        · cases q with
          | none => rfl
          | some b => cases b <;> simp at h ⊢
        · rw [Bool.or_eq_true]; right; rw [List.any_eq_true]; exact ⟨c, h1, by simpa using h2⟩
      rw [key, ite_eq_left this]; simp [cs]
    · have : (q.getD true || v.any specials.contains) = false := by
        subst h1; simp only [Option.getD_some, Bool.false_or]; rw [Bool.eq_false_iff]; intro h; obtain ⟨c, h3, h4⟩ := List.any_eq_true.1 h; exact h2 c h3 (by simpa using h4)
      rw [key, ite_eq_right (by rw [this]; simp)]; simp [cs]
  · have hne : v ≠ [] := by obtain ⟨c, h, _⟩ := hv; rintro rfl; cases h
    have a1 : Wfo.num "len(_)" [.str v] () = (.ok (v.length : Int), ()) := rfl
    have hl : decide ((v.length : Int) > 0) = true := by cases v <;> simp at hne ⊢
    have a2 : Wfo.test "isinstance(_, tuple)" [.str v] () = (.ok false, ()) := rfl
    have a3 : Wfo.call "_.encode(_)" [.str v, Wfo.s "ascii"] () = (.error (unfitErr .ascii v), ()) := by
      have : ¬v.all (fitB .ascii) = true := by
        obtain ⟨c, h1, h2⟩ := hv; intro h; have := List.all_eq_true.1 h c h1; simp [fitB] at this; omega
      show ((if v.all (fitB .ascii) = true then _ else raise (unfitErr .ascii v) : M Unit V V)) () = _
      rw [ite_eq_right this]; rfl
    have hon : on Wfo "UnicodeEncodeError" (fun _ => (return false : M Unit V Bool)) (unfitErr .ascii v) = some (return false) := rfl
    have key : fmtF p (some (.str v)) q = out (starText Wfo (.str (p ++ [42])) (.str v) (Wfo.s "utf-8") (Wfo.s "")) := by
      unfold fmtF out formatParam
      simp only [bind_run, Option.getD_some, show Wfo.isNone (.str v) = false from rfl, Bool.false_eq_true, ite_false, a1, hl, a2, tryX_any, a3, do_, pure_run, Bool.true_eq_false, hon, ite_true]
      rfl
    constructor
    · intro h
      refine ⟨_, (perc_iff (TextLibs.Url.bytesOf_lt .utf8 v h)).2 rfl, ?_⟩
      have := rfc_fits (l := []) (show encOf (cs "utf-8") = some .utf8 by decide) h
      rw [key]; unfold out starText pairText
      simp only [bind_run, show Wfo.s "utf-8" = V.str (cs "utf-8") from rfl, show Wfo.s "" = V.str [] from rfl, this]
      show Except.ok (V.str (p ++ [42] ++ 61 :: _)) = _
      simp [cs]
    · intro h
      have := rfc_unfit (l := []) (show encOf (cs "utf-8") = some .utf8 by decide) h
      rw [key]; unfold out starText pairText
      simp only [bind_run, show Wfo.s "utf-8" = V.str (cs "utf-8") from rfl, show Wfo.s "" = V.str [] from rfl, this]
  · have key : fmtF p (some (.tup [.str c, .str l, .str v])) q = out (starText Wfo (.str (p ++ [42])) (.str v) (.str c) (.str l)) := rfl
    constructor
    · intro h
      refine ⟨_, (perc_iff (TextLibs.Url.bytesOf_lt e v h)).2 rfl, ?_⟩
      rw [key]; unfold out starText pairText
      simp only [bind_run, rfc_fits he h]
      show Except.ok (V.str (p ++ [42] ++ 61 :: _)) = _
      simp [cs]
    · intro h
      rw [key]; unfold out starText pairText
      simp only [bind_run, rfc_unfit he h]

/-! ### Wrong functions -/

def strOf (r : Except V V) : Option T := match r with | .ok (.str t) => some t | _ => none
theorem fmt_no (f : T → Option V → Option Bool → Except V V) (v : T) (q : Option Bool) (hv : v ≠ []) (ha : ∀ c ∈ v, c < 128) (hq : q ≠ some false ∨ ∃ c ∈ v, c ∈ specials)
    (h : strOf (f (cs "a") (some (.str v)) q) ≠ some (cs "a=\"" ++ TextLibs.Email.makeQuotedPairs v ++ cs "\"")) : ¬FormatLaw f := by
  intro hf
  obtain ⟨m, h1, h2⟩ := ((hf (cs "a") q).2.1 v hv ha).1 hq
  rw [h2, (Sm.escaped_iff v m).1 h1] at h; exact h (by simp [strOf, cs])
def quoteAs (g : T → T) (p : T) (v : Option V) (q : Option Bool) : Except V V := match v with
  | some (.str (c :: r)) => if q ≠ some false ∨ (c :: r).any specials.contains = true then .ok (.str (p ++ cs "=\"" ++ g (c :: r) ++ cs "\"")) else .ok (.str (p ++ cs "=" ++ (c :: r)))
  | _ => .ok (.str p)
/-- The quotation marks are not escaped. -/
theorem fmt_w1 : ¬FormatLaw (quoteAs id) := fmt_no _ (cs "x\"y") none (by decide) (by decide) (.inl (by decide)) (by decide)
/-- Only the quotation marks are escaped, not the backslashes. -/
theorem fmt_w2 : ¬FormatLaw (quoteAs fun t => t.flatMap fun c => if c = 34 then [92, 34] else [c]) := fmt_no _ (cs "x\\") none (by decide) (by decide) (.inl (by decide)) (by decide)
/-- Quotation marks only where they are needed -/
theorem fmt_w3 : ¬FormatLaw (fun p v q => fmtF p v (if q = none then some false else q)) := fmt_no _ (cs "x") none (by decide) (by decide) (.inl (by decide)) (by decide)
/-- With `quote=False` never quotation marks -/
theorem fmt_w4 : ¬FormatLaw (fun p v q => match v, q with | some (.str (c :: r)), some false => .ok (.str (p ++ cs "=" ++ c :: r)) | v, q => fmtF p v q) := fmt_no _ (cs "a b") (some false) (by decide) (by decide) (.inr (by decide)) (by decide)
/-- `a=""` for an empty value -/
theorem fmt_w5 : ¬FormatLaw (fun p v q => if (match v with | some (.str []) => true | _ => false) = true then .ok (.str (p ++ cs "=\"\"")) else fmtF p v q) := by
  intro hf
  have := congrArg strOf ((hf (cs "a") none).1 (some (.str [])) (by simp))
  exact absurd this (by decide)
/-- The name has no asterisk after it. -/
theorem fmt_w6 : ¬FormatLaw (fun p v q => match v with | some (.str t) => if t.all (· < 128) then fmtF p v q else .ok (.str (p ++ cs "=utf-8''" ++ (utf8 t).flatMap (quoteSpec []))) | v => fmtF p v q) := by
  intro hf
  obtain ⟨x, h1, h2⟩ := ((hf (cs "a") none).2.2.1 [233] ⟨233, by simp, by omega⟩).1 (by intro c hc; simp at hc; subst hc; decide)
  rw [(perc_iff (by decide)).1 h1] at h2
  exact absurd (congrArg strOf h2) (by decide)
/-- The law of the body itself -/
def FormatReal : Prop := FormatLaw fmtF
theorem formatReal_proven : FormatReal := formatLaw_proven
end PyLean.CoreLibs.ValMod.Mg
