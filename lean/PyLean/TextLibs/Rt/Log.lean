import PyLean.TextLibs.Rt.Opt
import PyLean.TextLibs.Lg.Fmt
import PyLean.TextLibs.Lh.Net
import PyLean.TextLibs.Lf.File
import PyLean.TextLibs.Sh.Tree

/-! Functions of Lib/logging and Lib/shutil.py on actual values, in the world of `Val.lean` -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxRecDepth 100000
namespace PyLean.TextLibs.Rt

open PyLean PyLean.TextLibs.Sh PyLean.TextLibs.Op
open PyLean.CoreLibs.Cli (raise tryX cs bind_run pure_run raise_run)

/-! ### `_is_internal_frame` -/

/-- The text `t` stands somewhere in `f`. -/
def Within (t f : T) : Prop := ∃ a b, f = a ++ t ++ b
def hasSub (t : T) : T → Bool
  | [] => t.isEmpty
  | c :: f => t.isPrefixOf (c :: f) || hasSub t f
theorem hasSub_iff (t : T) : ∀ f, hasSub t f = true ↔ Within t f
  | [] => by
    simp only [hasSub, List.isEmpty_iff]
    exact ⟨fun h => ⟨[], [], by simp [h]⟩, fun ⟨a, b, h⟩ => by simp at h; exact h.2.1⟩
  | c :: f => by
    simp only [hasSub, Bool.or_eq_true, List.isPrefixOf_iff_prefix, hasSub_iff t f]
    constructor
    · rintro (⟨r, h⟩ | ⟨a, b, h⟩)
      · exact ⟨[], r, by simpa using h.symm⟩
      · exact ⟨c :: a, b, by simp [h]⟩
    · rintro ⟨a, b, h⟩
      cases a with
      | nil => exact .inl ⟨b, by simpa using h.symm⟩
      | cons x a => simp at h; exact .inr ⟨a, b, by simp [h.2]⟩
def intT (src : T) (n : String) (a : List V) : Option (Mv V) := match n, a with
  | "os.path.normcase(_)", [.str t] => some (pure (.str t))
  | "_srcfile", [] => some (pure (.str src))
  | "_ == _", [.str a, .str b] => some (pure (.bool (a == b)))
  | _, _ => none
rtable intT
def inT (n : String) (a : List V) : Option Bool := match n, a with
  | "_ in _", [.str a, .str b] => some (hasSub a b)
  | _, _ => none
rtable inT
abbrev Wi (src : T) : World St V := vW (also (intT src) base) (alsoT inT cmps)
/-- `_is_internal_frame(frame)` on POSIX, where `normcase` gives the path as it is: True if the file of the code is `_srcfile`, or if `importlib` and `_bootstrap` stand somewhere in its name, else False. Nothing changes. -/
def InternalLaw (f : T → V → Mv V) : Prop := ∀ (src : T) (s : St) (k c : Nat) (t : T), s.heap k "f_code" = some (.obj c) → s.heap c "co_filename" = some (.str t) →
  ∃ b, f src (.obj k) s = (.ok (.bool b), s) ∧ (b = true ↔ t = src ∨ (Within (cs "importlib") t ∧ Within (cs "_bootstrap") t))
def InternalReal : Prop := InternalLaw fun src => Lg.isInternal (Wi src)
theorem internalReal_proven : InternalReal := by
  intro src s k c t h1 h2
  refine ⟨t == src || (hasSub (cs "importlib") t && hasSub (cs "_bootstrap") t), ?_, ?_⟩
  · unfold Lg.isInternal Lg.now; run [h1, h2]
    cases h : t == src <;> cases h3 : hasSub (cs "importlib") t <;> simp
  · rw [Bool.or_eq_true, Bool.and_eq_true, hasSub_iff, hasSub_iff, beq_iff_eq]

/-! ### `PercentStyle.validate` -/

def isDig (c : Nat) : Bool := 48 ≤ c && c ≤ 57
/-- An ASCII letter, a digit or `_` -/
def isWord (c : Nat) : Bool := isDig c || (65 ≤ c && c ≤ 90) || (97 ≤ c && c ≤ 122) || c == 95
/-- `#0+ -` -/
def isFlag (c : Nat) : Bool := (cs "#0+ -").contains c
/-- A letter of a conversion, large or small, or `%` -/
def isConv (c : Nat) : Bool := (cs "diouxefgcrsa%DIOUXEFGCRSA").contains c
def Width (w : T) : Prop := w = [42] ∨ ∀ c ∈ w, isDig c = true
def Prec (p : T) : Prop := p = [] ∨ p = [46, 42] ∨ ∃ d, d ≠ [] ∧ (∀ c ∈ d, isDig c = true) ∧ p = 46 :: d
/-- `%(name)` with flags, a width, a precision and the letter of a conversion -/
def Field (x : T) : Prop := ∃ n f w p c, x = 37 :: 40 :: n ++ 41 :: f ++ w ++ p ++ [c] ∧ n ≠ [] ∧ (∀ c ∈ n, isWord c = true) ∧ (∀ c ∈ f, isFlag c = true) ∧ Width w ∧ Prec p ∧ isConv c = true
/-- `validation_pattern` at the start of a text, a direct matcher -/
def skipW : T → T | 42 :: r => r | t => t.dropWhile isDig
def skipP : T → T
  | 46 :: 42 :: r => r
  | 46 :: d :: r => if isDig d = true then r.dropWhile isDig else 46 :: d :: r
  | t => t
def headConv : T → Bool | c :: _ => isConv c | [] => false
def fieldAt : T → Bool
  | 37 :: 40 :: c :: r => isWord c && (match r.dropWhile isWord with | 41 :: r => headConv (skipP (skipW (r.dropWhile isFlag))) | _ => false)
  | _ => false
def searchField : T → Bool | [] => false | c :: r => fieldAt (c :: r) || searchField r
/-- `IDENTIFIER.match`, a direct matcher -/
def identB (t : T) : Bool := match t with | c :: r => (isWord c && !isDig c) && (let x := r.dropWhile isWord; x == [] || x == [10]) | [] => false
def patT (n : String) (a : List V) : Option (Mv V) := match n, a with
  | "_.search(_)", [.name "validation_pattern", .str t] => some (pure (.bool (searchField t)))
  | "IDENTIFIER.match(_)", [.str t] => some (pure (.bool (identB t)))
  | _, _ => none
rtable patT
abbrev Wp : World St V := vW (also patT base) cmps
theorem split_while (p : Nat → Bool) (t : T) : ∃ a, t = a ++ t.dropWhile p ∧ ∀ c ∈ a, p c = true := ⟨t.takeWhile p, List.takeWhile_append_dropWhile.symm, fun c h => by simpa using List.all_eq_true.1 (List.all_takeWhile (p := p) (l := t)) c h⟩
theorem drop_past (p : Nat → Bool) : ∀ (a : T) (c : Nat) (r : T), (∀ x ∈ a, p x = true) → p c = false → (a ++ c :: r).dropWhile p = c :: r
  | [], c, r, _, h => by simp [h]
  | x :: a, c, r, h, hc => by rw [List.cons_append, List.dropWhile_cons, if_pos (h x (by simp))]; exact drop_past p a c r (fun y hy => h y (by simp [hy])) hc
theorem drop_all (p : Nat → Bool) : ∀ (a : T), (∀ x ∈ a, p x = true) → a.dropWhile p = []
  | [], _ => rfl
  | x :: a, h => by rw [List.dropWhile_cons, if_pos (h x (by simp))]; exact drop_all p a fun y hy => h y (by simp [hy])
theorem skipW_ok (t : T) : ∃ w, t = w ++ skipW t ∧ Width w := by
  unfold skipW; split
  · next r => exact ⟨[42], rfl, .inl rfl⟩
  · obtain ⟨a, h, h2⟩ := split_while isDig t; exact ⟨a, h, .inr h2⟩
theorem skipP_ok (t : T) : ∃ p, t = p ++ skipP t ∧ Prec p := by
  unfold skipP; split
  · next r => exact ⟨[46, 42], rfl, .inr (.inl rfl)⟩
  · next d r _ =>
    split
    · next h => obtain ⟨a, h1, h2⟩ := split_while isDig r; exact ⟨46 :: d :: a, by simp [← h1], .inr (.inr ⟨d :: a, by simp, by simpa [h] using h2, rfl⟩)⟩
    · exact ⟨[], rfl, .inl rfl⟩
  · exact ⟨[], rfl, .inl rfl⟩
theorem fieldAt_iff (t : T) : fieldAt t = true ↔ ∃ x b, t = x ++ b ∧ Field x := by
  constructor
  · intro h; unfold fieldAt at h; split at h
    · next c r =>
      rw [Bool.and_eq_true] at h; obtain ⟨hc, h⟩ := h
      obtain ⟨n, e1, hn⟩ := split_while isWord r
      split at h
      · next r2 e2 =>
        rw [e2] at e1
        obtain ⟨f, e3, hf⟩ := split_while isFlag r2
        obtain ⟨w, e4, hw⟩ := skipW_ok (r2.dropWhile isFlag)
        obtain ⟨p, e5, hp⟩ := skipP_ok (skipW (r2.dropWhile isFlag))
        cases e6 : skipP (skipW (r2.dropWhile isFlag)) with
        | nil => rw [e6] at h; simp [headConv] at h
        | cons k b =>
          rw [e6] at h e5
          refine ⟨37 :: 40 :: (c :: n) ++ 41 :: f ++ w ++ p ++ [k], b, ?_, c :: n, f, w, p, k, rfl, by simp, by simpa [hc] using hn, hf, hw, hp, h⟩
          rw [e1, e3, e4, e5]; simp
      · simp at h
    · simp at h
  · rintro ⟨x, b, rfl, n, f, w, p, k, rfl, hn, h1, h2, h3, h4, h5⟩
    cases n with
    | nil => exact absurd rfl hn
    | cons c n =>
      have e1 : 37 :: 40 :: (c :: n) ++ 41 :: f ++ w ++ p ++ [k] ++ b = 37 :: 40 :: c :: (n ++ 41 :: (f ++ (w ++ (p ++ k :: b)))) := by simp
      rw [e1]; show (isWord c && (match (n ++ 41 :: (f ++ (w ++ (p ++ k :: b)))).dropWhile isWord with | 41 :: r => headConv (skipP (skipW (r.dropWhile isFlag))) | _ => false)) = true
      rw [drop_past isWord n 41 _ (fun x hx => h1 x (by simp [hx])) (by decide), h1 c (by simp)]
      simp only [Bool.true_and]
      have k1 : isFlag k = false ∧ isDig k = false ∧ k ≠ 46 ∧ k ≠ 42 := by
        have : ∀ k ∈ cs "diouxefgcrsa%DIOUXEFGCRSA", isFlag k = false ∧ isDig k = false ∧ k ≠ 46 ∧ k ≠ 42 := by decide
        exact this k (by simpa [isConv] using h5)
      -- what follows the width begins with something that is neither a flag nor a digit
      obtain ⟨y, z, e2, y1, y2, y3⟩ : ∃ y z, p ++ k :: b = y :: z ∧ isFlag y = false ∧ isDig y = false ∧ y ≠ 42 := by
        rcases h4 with rfl | rfl | ⟨d, _, _, rfl⟩
        · exact ⟨k, b, rfl, k1.1, k1.2.1, k1.2.2.2⟩
        · exact ⟨46, _, rfl, by decide, by decide, by decide⟩
        · exact ⟨46, _, rfl, by decide, by decide, by decide⟩
      have e3 : skipP (p ++ k :: b) = k :: b := by
        rcases h4 with rfl | rfl | ⟨d, hd, h6, rfl⟩
        · rw [List.nil_append]; unfold skipP; split
          · next h => simp at h; exact absurd h.1 k1.2.2.1
          · next h => simp at h; exact absurd h.1 k1.2.2.1
          · rfl
        · rfl
        · cases d with
          | nil => exact absurd rfl hd
          | cons d ds =>
            have hd1 := h6 d (by simp)
            show skipP (46 :: d :: (ds ++ k :: b)) = _
            unfold skipP; split
            · next h => simp at h; rw [h.1] at hd1; exact absurd hd1 (by decide)
            · next h => simp at h; obtain ⟨rfl, rfl⟩ := h; rw [if_pos hd1]; exact drop_past isDig ds k b (fun x hx => h6 x (by simp [hx])) k1.2.1
            · next h1 h2 => exact absurd rfl (h2 _ _)
      have e4 : skipW ((f ++ (w ++ (p ++ k :: b))).dropWhile isFlag) = p ++ k :: b := by
        rw [e2]
        have fl : ∀ (f : T), (∀ c ∈ f, isFlag c = true) → ∀ r, (f ++ r).dropWhile isFlag = r.dropWhile isFlag := by
          intro f; induction f with
          | nil => intro _ r; rfl
          | cons a f ih => intro h r; rw [List.cons_append, List.dropWhile_cons, if_pos (h a (by simp))]; exact ih (fun c hc => h c (by simp [hc])) r
        rw [fl f h2]
        rcases h3 with rfl | hw
        · rfl
        · have : ∀ w : T, (∀ c ∈ w, isDig c = true) → skipW ((w ++ y :: z).dropWhile isFlag) = y :: z := by
            intro w; induction w with
            | nil => intro _; rw [List.nil_append, List.dropWhile_cons, if_neg (by simp [y1])]; unfold skipW; split
                     · next h => simp at h; exact absurd h.1 y3
                     · exact drop_past isDig [] y z (by simp) y2
            | cons a w ih =>
              intro h; by_cases ha : isFlag a = true
              · rw [List.cons_append, List.dropWhile_cons, if_pos ha]; exact ih fun c hc => h c (by simp [hc])
              · rw [List.cons_append, List.dropWhile_cons, if_neg ha]; unfold skipW; split
                · next h' => simp at h'; have := h a (by simp); rw [h'.1] at this; exact absurd this (by decide)
                · exact drop_past isDig (a :: w) y z h y2
          exact this w hw
      rw [e4, e3]; exact h5
theorem search_iff : ∀ t, searchField t = true ↔ ∃ a x b, t = a ++ x ++ b ∧ Field x
  | [] => by
    simp only [searchField, Bool.false_eq_true, false_iff]; rintro ⟨a, x, b, h, n, f, w, p, c, rfl, _⟩; simp at h
  | c :: t => by
    rw [searchField, Bool.or_eq_true, fieldAt_iff, search_iff t]; constructor
    · rintro (⟨x, b, h, hx⟩ | ⟨a, x, b, h, hx⟩)
      · exact ⟨[], x, b, by simpa using h, hx⟩
      · exact ⟨c :: a, x, b, by simp [h], hx⟩
    · rintro ⟨a, x, b, h, hx⟩; cases a with
      | nil => exact .inl ⟨x, b, by simpa using h, hx⟩
      | cons y a => simp at h; exact .inr ⟨a, x, b, by simp [h.2], hx⟩
/-- `validate()` of a `%` style passes an ASCII format just if a field stands somewhere in it: `%(name)`, then flags of `#0+ -`, a width (`*` or digits, or none), a precision (`.` and `*` or digits, or none) and a letter of a conversion, large or small, or `%`. Else it is the ValueError that names the format and the sign of the style. What stands around the field, such as a bad field, is not looked at. Nothing changes. -/
def PercentLaw (f : V → Mv Unit) : Prop := ∀ (s : St) (k : Nat) (t : T), Ascii t → s.heap k "_fmt" = some (.str t) → s.heap k "validation_pattern" = some (.name "validation_pattern") → s.heap k "default_format" = some (.str (cs "%(message)s")) →
  ((∃ a x b, t = a ++ x ++ b ∧ Field x) → f (.obj k) s = (.ok (), s)) ∧ ((¬∃ a x b, t = a ++ x ++ b ∧ Field x) → f (.obj k) s = (.error (.exc "ValueError" [.str (cs "Invalid format '" ++ t ++ cs "' for '%' style")]), s))
def PercentReal : Prop := PercentLaw (Lg.percentValidate Wp)
theorem percentReal_proven : PercentReal := by
  intro s k t _ h1 h2 h3
  rw [← search_iff]
  have a0 : at_ (cs "%(message)s") 0 = some 37 := rfl
  unfold Lg.percentValidate; run [h1, h2, h3, a0]
  constructor
  · intro h; simp [h]
  · intro h; simp only [Bool.not_eq_true] at h; simp [h, cs]

/-! ### `valid_ident` -/

/-- A letter or `_`, then letters, digits and `_` -/
def IsName (w : T) : Prop := ∃ c r, w = c :: r ∧ isWord c = true ∧ isDig c = false ∧ ∀ x ∈ r, isWord x = true
/-- `valid_ident(t)` for an ASCII text is True if it is a name of letters, digits and `_` that does not begin with a digit. One line end behind it is let through as well, as `$` of the pattern does. Else it is the ValueError with the repr of the text. -/
def IdentLaw (f : V → Mv V) : Prop := ∀ (s : St) (t : T), Ascii t →
  ((IsName t ∨ ∃ w, IsName w ∧ t = w ++ [10]) → f (.str t) s = (.ok (.bool true), s)) ∧ (¬(IsName t ∨ ∃ w, IsName w ∧ t = w ++ [10]) → f (.str t) s = (.error (.exc "ValueError" [.str (cs "Not a valid Python identifier: " ++ UnicodeObj.unicodeRepr t)]), s))
def IdentReal : Prop := IdentLaw (Lf.validIdent (vW (also patT base) cmps))
theorem ident_iff (t : T) : identB t = true ↔ (IsName t ∨ ∃ w, IsName w ∧ t = w ++ [10]) := by
  cases t with
  | nil => simp only [identB, Bool.false_eq_true, false_iff]; rintro (⟨c, r, h, _⟩ | ⟨w, _, h⟩) <;> simp at h
  | cons c r =>
    simp only [identB, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true']
    obtain ⟨a, e, ha⟩ := split_while isWord r
    constructor
    · rintro ⟨⟨h1, h2⟩, h | h⟩
      · rw [h, List.append_nil] at e; exact .inl ⟨c, r, rfl, h1, h2, e ▸ ha⟩
      · rw [h] at e; exact .inr ⟨c :: a, ⟨c, a, rfl, h1, h2, ha⟩, by simp [← e]⟩
    · rintro (⟨c', r', h, h1, h2, h3⟩ | ⟨w, ⟨c', r', rfl, h1, h2, h3⟩, h⟩)
      · cases h; exact ⟨⟨h1, h2⟩, .inl (drop_all isWord r h3)⟩
      · simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨⟨h1, h2⟩, .inr (drop_past isWord r' 10 [] h3 (by decide))⟩
theorem identReal_proven : IdentReal := by
  intro s t _
  rw [← ident_iff]
  have p : pctM (cs "Not a valid Python identifier: %r") [.str t] s = (.ok (.str (cs "Not a valid Python identifier: " ++ UnicodeObj.unicodeRepr t)), s) := by
    have : pct (cs "Not a valid Python identifier: " ++ cs "%r") [.str t] = _ := pct_lit (cs "Not a valid Python identifier: ") (cs "%r") [.str t] (by decide)
    unfold pctM; rw [show cs "Not a valid Python identifier: %r" = cs "Not a valid Python identifier: " ++ cs "%r" from rfl, this, show pct (cs "%r") [.str t] = some (UnicodeObj.unicodeRepr t ++ []) from rfl, List.append_nil]; rfl
  unfold Lf.validIdent Lg.failF fmt; run [p]
  constructor
  · intro h; simp [h]
  · intro h; simp only [Bool.not_eq_true] at h; simp [h]
end PyLean.TextLibs.Rt
