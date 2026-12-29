import PyLean.TextLibs.Ut.Kinds
import PyLean.TextLibs.Ut.Patch
import PyLean.TextLibs.Ut.Open
import PyLean.TextLibs.Ut.Nc
import PyLean.TextLibs.Ut.LoaderPath
import PyLean.UnicodeObj.Ctype

/-! Lib/smtplib.py, CPython 3.15.2: what the models of this directory share, and quoteaddr, _addr_only, quotedata, _quote_periods and _fix_eols (:144-178). The frame is that of Pdb/Out.lean and Ut/Base.lean. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### Line ends and periods -/
/-- `re.sub(r'(?:\r\n|\n|\r(?!\n))', "\r\n", t)`: each \r\n, \n and \r is one line end. -/
def fixEols : T → T
  | 13 :: 10 :: r => 13 :: 10 :: fixEols r
  | c :: r => if c = 10 ∨ c = 13 then 13 :: 10 :: fixEols r else c :: fixEols r
  | [] => []
inductive FixEols : T → T → Prop
  | nil : FixEols [] []
  | crlf {r u} : FixEols r u → FixEols (13 :: 10 :: r) (13 :: 10 :: u)
  | lf {r u} : FixEols r u → FixEols (10 :: r) (13 :: 10 :: u)
  | cr {r u} : r.head? ≠ some 10 → FixEols r u → FixEols (13 :: r) (13 :: 10 :: u)
  | char {c r u} : c ≠ 10 → c ≠ 13 → FixEols r u → FixEols (c :: r) (c :: u)
theorem fixEols_has : ∀ t, FixEols t (fixEols t)
  | [] => by unfold fixEols; exact .nil
  | [c] => by
    rw [show fixEols [c] = if c = 10 ∨ c = 13 then 13 :: 10 :: fixEols [] else c :: fixEols [] from by rw [fixEols]; simp]; by_cases h : c = 10 ∨ c = 13
    · rw [if_pos h]; rcases h with rfl | rfl
      · exact .lf (fixEols_has [])
      · exact .cr (by simp) (fixEols_has [])
    · rw [if_neg h]; rw [not_or] at h; exact .char h.1 h.2 (fixEols_has [])
  | c :: d :: r => by
    by_cases q : c = 13 ∧ d = 10
    · obtain ⟨rfl, rfl⟩ := q; unfold fixEols; exact .crlf (fixEols_has r)
    · have e : fixEols (c :: d :: r) = if c = 10 ∨ c = 13 then 13 :: 10 :: fixEols (d :: r) else c :: fixEols (d :: r) := by
        rw [fixEols]; rintro r' rfl h; cases h; exact q ⟨rfl, rfl⟩
      rw [e]; by_cases h : c = 10 ∨ c = 13
      · rw [if_pos h]; rcases h with rfl | rfl
        · exact .lf (fixEols_has _)
        · exact .cr (fun h => q ⟨rfl, by simpa using h⟩) (fixEols_has _)
      · rw [if_neg h]; rw [not_or] at h; exact .char h.1 h.2 (fixEols_has _)
theorem fixEols_one {t u v} (h : FixEols t u) (g : FixEols t v) : u = v := by
  induction h generalizing v with
  | nil => cases g; rfl
  | crlf _ ih => cases g with
    | crlf g => rw [ih g]
    | cr n => exact absurd rfl n
    | char _ n => exact absurd rfl n
  | lf _ ih => cases g with
    | lf g => rw [ih g]
    | char n => exact absurd rfl n
  | cr n _ ih => cases g with
    | crlf => exact absurd rfl n
    | cr _ g => rw [ih g]
    | char _ n => exact absurd rfl n
  | char n m _ ih => cases g with
    | crlf => exact absurd rfl m
    | lf => exact absurd rfl n
    | cr => exact absurd rfl m
    | char _ _ g => rw [ih g]
theorem fixEols_iff {t u} : FixEols t u ↔ u = fixEols t := ⟨fun h => fixEols_one h (fixEols_has t), fun h => h ▸ fixEols_has t⟩
/-- `re.sub(r'(?m)^\.', '..', t)`: b says whether a line begins here, that is at the start and behind each \n. -/
def dots : Bool → T → T
  | _, [] => []
  | b, c :: r => if b = true ∧ c = 46 then 46 :: 46 :: dots false r else c :: dots (decide (c = 10)) r
inductive Dots : Bool → T → T → Prop
  | nil {b} : Dots b [] []
  | dot {r u} : Dots false r u → Dots true (46 :: r) (46 :: 46 :: u)
  | first {c r u} : c ≠ 46 → c ≠ 10 → Dots false r u → Dots true (c :: r) (c :: u)
  | inside {c r u} : c ≠ 10 → Dots false r u → Dots false (c :: r) (c :: u)
  | line {b r u} : Dots true r u → Dots b (10 :: r) (10 :: u)
theorem dots_has : ∀ b t, Dots b t (dots b t)
  | _, [] => .nil
  | b, c :: r => by
    unfold dots; by_cases h : c = 10
    · subst h; rw [if_neg (by simp)]; exact .line (dots_has _ r)
    · simp only [h, decide_false]
      cases b with
      | false => rw [if_neg (by simp)]; exact .inside h (dots_has _ r)
      | true => by_cases q : c = 46
                · subst q; rw [if_pos ⟨rfl, rfl⟩]; exact .dot (dots_has _ r)
                · rw [if_neg (by simp [q])]; exact .first q h (dots_has _ r)
theorem dots_one {b t u v} (h : Dots b t u) (g : Dots b t v) : u = v := by
  induction h generalizing v with
  | nil => cases g; rfl
  | dot _ ih => cases g with
    | dot g => rw [ih g]
    | first n => exact absurd rfl n
  | first n m _ ih => cases g with
    | dot => exact absurd rfl n
    | first _ _ g => rw [ih g]
    | line => exact absurd rfl m
  | inside n _ ih => cases g with
    | inside _ g => rw [ih g]
    | line => exact absurd rfl n
  | line _ ih => cases g with
    | first _ n => exact absurd rfl n
    | inside n => exact absurd rfl n
    | line g => rw [ih g]
theorem dots_iff {b t u} : Dots b t u ↔ u = dots b t := ⟨fun h => dots_one h (dots_has b t), fun h => h ▸ dots_has b t⟩

/-! ### bytes -/
def bytesV (t : T) : V := rawV "bytes" t
/-- What is in a bytes object -/
def bytesIn : V → Option T | .dict (.cons (.meth m) (.cons (.str t) .nil)) => if m = cs "bytes" then some t else none | _ => none
theorem bytesIn_some {v t} : bytesIn v = some t ↔ v = bytesV t := by
  constructor
  · intro h; unfold bytesIn at h; split at h
    · split at h
      · next q => cases h; rw [q]; rfl
      · cases h
    · cases h
  · rintro rfl; rfl
/-- In a bytes or bytearray object -/
def rawIn : V → Option T | .dict (.cons (.meth m) (.cons (.str t) .nil)) => if m = cs "bytes" ∨ m = cs "bytearray" then some t else none | _ => none
/-- The bytes that v gives as a buffer: bytes, a bytearray, and an object that k says so of, as a memoryview -/
def rawOf (k : Kinds) (v : V) : Option T := match v with | .obj n => k.buf n | v => rawIn v
def hexC (n : Nat) : Nat := if n < 10 then 48 + n else 87 + n
def byteC (q c : Nat) : T := if c = q ∨ c = 92 then [92, c] else if c = 9 then cs "\\t" else if c = 10 then cs "\\n" else if c = 13 then cs "\\r" else if c < 32 ∨ 127 ≤ c then cs "\\x" ++ [hexC (c / 16), hexC (c % 16)] else [c]
/-- `repr(b)` of a bytes object: in \" when there is a ' and no \" in it, else in ' -/
def bytesText (t : T) : T := let q := if 39 ∈ t ∧ 34 ∉ t then 34 else 39; 98 :: q :: (t.flatMap (byteC q) ++ [q])

/-! ### `t.encode(...)` -/
def hexN : Nat → Nat → T | 0, _ => [] | k + 1, n => hexN k (n / 16) ++ [hexC (n % 16)]
/-- A character in the text of a UnicodeEncodeError -/
def escC (c : Nat) : T := if c < 256 then cs "\\x" ++ hexN 2 c else if c < 65536 then cs "\\u" ++ hexN 4 c else cs "\\U" ++ hexN 8 c
/-- n characters from the place i on, the first of them c, are not in the codec. -/
def codeX (codec why : String) (c i n : Nat) : X := builtinX "UnicodeEncodeError" ["UnicodeError", "ValueError"] (cs ("'" ++ codec ++ "' codec can't encode character") ++ ((if n = 1 then cs " '" ++ (escC c ++ (cs "' in position " ++ Bd.num i)) else cs "s in position " ++ (Bd.num i ++ (cs "-" ++ Bd.num (i + n - 1 : Nat)))) ++ cs (": " ++ why)))
def encodeBy (codec why : String) (ok : Nat → Bool) (f : T → T) (t : T) : Except X T := match t.dropWhile ok with
  | [] => .ok (f t)
  | c :: r => .error (codeX codec why c (t.takeWhile ok).length (1 + (r.takeWhile (!ok ·)).length))
/-- When each character is in the codec the bytes f t; else the error names the first run of characters that are not. -/
def EncodeBy (codec why : String) (ok : Nat → Bool) (f : T → T) (t : T) (x : Except X T) : Prop := ((∀ c ∈ t, ok c = true) → x = .ok (f t)) ∧
  ∀ a c m b, t = a ++ c :: (m ++ b) → (∀ d ∈ a, ok d = true) → ok c = false → (∀ d ∈ m, ok d = false) → (∀ d, b.head? = some d → ok d = true) → x = .error (codeX codec why c a.length (1 + m.length))
theorem split_at (p : Nat → Bool) : ∀ {a b : T}, (∀ c ∈ a, p c = true) → (∀ c, b.head? = some c → p c = false) → (a ++ b).takeWhile p = a ∧ (a ++ b).dropWhile p = b
  | [], b, _, h => by cases b with
    | nil => exact ⟨rfl, rfl⟩
    | cons c b => have := h c rfl; simp [this]
  | c :: a, b, g, h => by have := g c (by simp); have ih := split_at p (a := a) (fun d hd => g d (by simp [hd])) h; simp [this, ih.1, ih.2]
theorem split_has (p : Nat → Bool) : ∀ t : T, ∃ a b, t = a ++ b ∧ (∀ c ∈ a, p c = true) ∧ ∀ c, b.head? = some c → p c = false
  | [] => ⟨[], [], rfl, by simp, by simp⟩
  | c :: t => by
    cases h : p c with
    | false => exact ⟨[], c :: t, rfl, by simp, by simp [h]⟩
    | true => obtain ⟨a, b, rfl, g, k⟩ := split_has p t; exact ⟨c :: a, b, rfl, by simpa [h] using g, k⟩
theorem encodeBy_iff {codec why ok f t x} : EncodeBy codec why ok f t x ↔ x = encodeBy codec why ok f t := by
  unfold EncodeBy encodeBy
  obtain ⟨a, b, rfl, ha, hb⟩ := split_has ok t
  have e := split_at _ ha hb
  rw [e.1, e.2]
  cases b with
  | nil =>
    simp only [List.append_nil]
    refine ⟨fun q => q.1 ha, fun q => ⟨fun _ => q, fun a' c m b e _ h => ?_⟩⟩
    have := ha c (by rw [e]; simp); rw [h] at this; cases this
  | cons c r =>
    have hc : ok c = false := hb c rfl
    obtain ⟨m, b, rfl, hm, hb'⟩ := split_has (!ok ·) r
    dsimp only; rw [(split_at _ hm hb').1]
    refine ⟨fun q => q.2 a c m b rfl ha hc (by simpa using hm) (by simpa using hb'), fun q => ⟨fun h => absurd (h c (by simp)) (by rw [hc]; decide), fun a' c' m' b' f' h1 h2 h3 h4 => ?_⟩⟩
    have e2 := split_at ok (a := a') (b := c' :: (m' ++ b')) h1 (fun d e => by cases e; exact h2)
    rw [← f', e.1, e.2] at e2
    obtain ⟨h5, e3⟩ := e2
    obtain ⟨h6, e4⟩ := List.cons.inj e3
    subst h5; subst h6
    have e5 := (split_at (!ok ·) hm hb').1; rw [e4, (split_at (!ok ·) (by simpa using h3) (by simpa using h4)).1] at e5
    rw [e5]; exact q
def noSur (c : Nat) : Bool := !(decide (0xd800 ≤ c) && decide (c ≤ 0xdfff))
def ascii (t : T) : Except X T := encodeBy "ascii" "ordinal not in range(128)" (· < 128) id t
def utf8 (t : T) : Except X T := encodeBy "utf-8" "surrogates not allowed" noSur (·.flatMap UnicodeObj.utf8EncodeChar) t
def asciiM (t : T) : M T := fun _ s => (ascii t, s)
/-- `t.encode('ascii')`: the characters under 128 are their bytes. -/
def Ascii {β : Type} (t : T) (s : S) (y : R β) (K : T → Prop) : Prop := ∀ x, EncodeBy "ascii" "ordinal not in range(128)" (· < 128) id t x → On (x, s) y fun b _ => K b
theorem ascii_iff {β : Type} {t w s} {y : R β} {K} {k : T → S → R β} (h : ∀ b, K b ↔ y = k b s) : Ascii t s y K ↔ y = Then (asciiM t w s) k := by
  unfold Ascii; rw [one_iff fun _ => encodeBy_iff]; show On (ascii t, s) y _ ↔ y = Then (ascii t, s) k
  cases ascii t with
  | error e => exact ⟨fun l => l.1 e s rfl, fun l => ⟨fun _ _ q => (by cases q; exact l), fun _ _ q => by cases q⟩⟩
  | ok b => exact ⟨fun l => (h b).1 (l.2 b s rfl), fun l => ⟨fun _ _ q => (by cases q), fun _ _ q => by cases q; exact (h b).2 l⟩⟩
/-- `t.encode(enc)` for the two codecs that the module gives to command_encoding; another one is out of scope. -/
def codecOf (enc : V) (t : T) : Except X T := if enc = st "ascii" then ascii t else if enc = st "utf-8" then utf8 t else .error badShape
def encodeM (enc : V) (t : T) : M T := fun _ s => (codecOf enc t, s)
def Encode {β : Type} (enc : V) (t : T) (s : S) (y : R β) (K : T → Prop) : Prop :=
  (enc = .str (cs "ascii") → ∀ x, EncodeBy "ascii" "ordinal not in range(128)" (· < 128) id t x → On (x, s) y fun b _ => K b) ∧ (¬enc = .str (cs "ascii") →
  (enc = .str (cs "utf-8") → ∀ x, EncodeBy "utf-8" "surrogates not allowed" noSur (·.flatMap UnicodeObj.utf8EncodeChar) t x → On (x, s) y fun b _ => K b) ∧ (¬enc = .str (cs "utf-8") → y = (.error badShape, s)))
theorem x_iff {β : Type} {x : Except X T} {s} {y : R β} {K : T → Prop} {k : T → S → R β} (h : ∀ b, K b ↔ y = k b s) : (On (x, s) y fun b _ => K b) ↔ y = Then (x, s) k := by
  cases x with
  | error e => exact ⟨fun l => l.1 e s rfl, fun l => ⟨fun _ _ q => (by cases q; exact l), fun _ _ q => by cases q⟩⟩
  | ok b => exact ⟨fun l => (h b).1 (l.2 b s rfl), fun l => ⟨fun _ _ q => (by cases q), fun _ _ q => by cases q; exact (h b).2 l⟩⟩
theorem encode_iff {β : Type} {e t w s} {y : R β} {K} {k : T → S → R β} (h : ∀ b, K b ↔ y = k b s) : Encode e t s y K ↔ y = Then (encodeM e t w s) k := by
  unfold Encode; rw [one_iff fun _ => encodeBy_iff, one_iff fun _ => encodeBy_iff]
  refine (if_iff (x_iff h) (if_iff (x_iff h) Iff.rfl)).trans ?_
  unfold encodeM codecOf st; split
  · rfl
  · split <;> rfl

/-! ### Replies, comparisons with a number, and the exceptions of the module -/
/-- `(code, msg) = v`: v is a tuple of an int and another value; what else a method of a subclass gives is out of scope. -/
def replyM (v : V) : M (Int × V) := match v with | .cons (.int c) (.cons m .nil) => return (c, m) | _ => raise badShape
def Reply {β : Type} (v : V) (s : S) (y : R β) (K : Int → V → Prop) : Prop := (∀ c m, v = V.list [.int c, m] → K c m) ∧ ((∀ c m, v ≠ V.list [.int c, m]) → y = (.error badShape, s))
theorem reply_iff {β : Type} {v w s} {y : R β} {K} {k : Int × V → S → R β} (h : ∀ c m, K c m ↔ y = k (c, m) s) : Reply v s y K ↔ y = Then (replyM v w s) k := by
  unfold Reply replyM; split
  · next c m => exact ⟨fun l => (h c m).1 (l.1 c m rfl), fun l => ⟨fun _ _ q => (by cases q; exact (h c m).2 l), fun q => absurd rfl (q c m)⟩⟩
  · next n => exact ⟨fun l => l.2 fun c m q => n c m q, fun l => ⟨fun c m q => absurd q (n c m), fun _ => l⟩⟩
/-- `raise C(...)` for a class of the module that keeps its arguments: the call is one of the outside, with what `__init__` gets, and what it gives is raised. -/
def raiseC {α : Type} (c : String) (args : List V) : M α := do raiseV (← call c args)
def RaiseC {β : Type} (c : String) (args : List V) (w : World) (s : S) (y : R β) : Prop := On (w.ask c args s) y fun v s => Raised v s y
theorem raiseC_iff {β : Type} {c a w s} {y : R β} : RaiseC c a w s y ↔ y = raiseC c a w s := on_iff fun _ _ => raised_iff
/-- An exception of the module with one text -/
def smtpX (c : String) (t : T) : X := builtinX c (if c = "SMTPException" then ["OSError"] else ["SMTPException", "OSError"]) t
def gone (t : T) : X := smtpX "SMTPServerDisconnected" t
/-- `v > n`: of a number; None and a text are a TypeError; an object is asked. -/
def overX (v : V) : X := typeX (cs "'>' not supported between instances of '" ++ (typeName v ++ cs "' and 'int'"))
def overM (v : V) (n : Int) : M Bool := match numOf v with | some i => return decide (n < i) | none => if plain v = true then raise (overX v) else do truthM (← call ">" [v, .int n])
def Over {β : Type} (v : V) (n : Int) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := (∀ i, numOf v = some i → (n < i → K true s) ∧ (¬n < i → K false s)) ∧
  (numOf v = none → (plain v = true → y = (.error (overX v), s)) ∧ (¬plain v = true → On (w.ask ">" [v, .int n] s) y fun b s => Truth b w s y K))
theorem over_iff {β : Type} {v n w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ b s, K b s ↔ y = k b s) : Over v n w s y K ↔ y = Then (overM v n w s) k := by
  unfold Over overM
  cases numOf v with
  | some i =>
    refine Iff.trans ⟨fun l => l.1 i rfl, fun l => ⟨fun _ q => (by cases q; exact l), fun q => by cases q⟩⟩ ?_
    refine (if_iff (h _ _) (h _ _)).trans ?_
    by_cases q : n < i <;> simp only [q, if_true, if_false, decide_true, decide_false, pure_run, then_ok]
  | none =>
    refine Iff.trans ⟨fun l => l.2 rfl, fun l => ⟨fun _ q => (by cases q), fun _ => l⟩⟩ ?_
    dsimp only; rw [ite_run, then_ite, bind_run, then_then]; exact if_iff Iff.rfl (on_iff fun _ _ => truth_iff h)
/-- `if self.debuglevel > 0: self._print_debug(*args)` -/
def debugM (o : V) (args : List V) : M Unit := do if (← overM (← readP o "debuglevel") 0) = true then do let _ ← meth o "_print_debug" args; return () else return ()
def Debug {β : Type} (o : V) (args : List V) (w : World) (s : S) (y : R β) (K : S → Prop) : Prop := ReadP o "debuglevel" w s y fun d s => Over d 0 w s y fun b s => (b = true → Meth o "_print_debug" args w s y fun _ s => K s) ∧ (¬b = true → K s)
theorem debug_iff {β : Type} {o a w s} {y : R β} {K} {k : Unit → S → R β} (h : ∀ u s, K s ↔ y = k u s) : Debug o a w s y K ↔ y = Then (debugM o a w s) k := by
  unfold Debug debugM; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]
  exact readP_iff fun _ _ => over_iff fun _ _ => if_iff (meth_iff fun _ _ => h () _) (h () _)
/-- The same where an argument is `repr(v)`, which is made first -/
def debugR (o : V) (a : String) (v : V) : M Unit := do if (← overM (← readP o "debuglevel") 0) = true then do let p ← readP o "_print_debug"; let r ← call "repr" [v]; let _ ← callV p [st a, r]; return () else return ()
def DebugR {β : Type} (o : V) (a : String) (v : V) (w : World) (s : S) (y : R β) (K : S → Prop) : Prop := ReadP o "debuglevel" w s y fun d s => Over d 0 w s y fun b s =>
  (b = true → ReadP o "_print_debug" w s y fun p s => On (w.ask "repr" [v] s) y fun r s => Called p [.str (cs a), r] [] w s y fun _ s => K s) ∧ (¬b = true → K s)
theorem debugR_iff {β : Type} {o a v w s} {y : R β} {K} {k : Unit → S → R β} (h : ∀ u s, K s ↔ y = k u s) : DebugR o a v w s y K ↔ y = Then (debugR o a v w s) k := by
  unfold DebugR debugR; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]
  exact readP_iff fun _ _ => over_iff fun _ _ => if_iff (readP_iff fun _ _ => on_iff fun _ _ => called_iff fun _ _ => h () _) (h () _)

/-- A text, or another value -/
def TextOr (v : V) (A : T → Prop) (B : Prop) : Prop := (∀ t, v = .str t → A t) ∧ ((∀ t, v ≠ .str t) → B)
def textOr {β : Type} (v : V) (a : T → M β) (b : M β) : M β := match v with | .str t => a t | _ => b
theorem textOr_iff {β : Type} {v w s} {y : R β} {A B} {a : T → M β} {b : M β} (h1 : ∀ t, A t ↔ y = a t w s) (h2 : B ↔ y = b w s) : TextOr v A B ↔ y = textOr v a b w s := by
  refine (isText_cases (n := v) (y := y) (a := fun t => a t w s) (b := fun _ => b w s) h1 h2).trans ?_; unfold textOr; cases v <;> rfl
theorem textOr_then {α β : Type} {v w s} {y : R β} {A B} {a : T → M α} {b : M α} {k : α → S → R β} (h1 : ∀ t, A t ↔ y = Then (a t w s) k) (h2 : B ↔ y = Then (b w s) k) : TextOr v A B ↔ y = Then (textOr v a b w s) k := by
  refine (isText_cases (n := v) (y := y) (a := fun t => Then (a t w s) k) (b := fun _ => Then (b w s) k) h1 h2).trans ?_; unfold textOr; cases v <;> rfl
/-- What is in a bytes object; another value is out of scope. -/
def bytesM (v : V) : M T := match bytesIn v with | some t => return t | none => raise badShape
def IsBytes {β : Type} (v : V) (s : S) (y : R β) (K : T → Prop) : Prop := (∀ t, v = bytesV t → K t) ∧ ((∀ t, v ≠ bytesV t) → y = (.error badShape, s))
theorem isBytes_iff {β : Type} {v w s} {y : R β} {K} {k : T → S → R β} (h : ∀ t, K t ↔ y = k t s) : IsBytes v s y K ↔ y = Then (bytesM v w s) k := by
  unfold IsBytes bytesM
  cases q : bytesIn v with
  | none => exact ⟨fun l => l.2 fun t e => (by rw [bytesIn_some.2 e] at q; cases q), fun l => ⟨fun t e => (by rw [bytesIn_some.2 e] at q; cases q), fun _ => l⟩⟩
  | some t => exact ⟨fun l => (h t).1 (l.1 t (bytesIn_some.1 q)), fun l => ⟨fun u e => (by rw [bytesIn_some.2 e] at q; cases q; exact (h _).2 l), fun n => absurd (bytesIn_some.1 q) (n t)⟩⟩
/-- `try: A except c: H else K`, where A says what the body of the try gives -/
def Attempt {α β : Type} (A : R α → Prop) (c : List String) (y : R β) (H : X → S → Prop) (K : α → S → Prop) : Prop := ∀ r, A r → Or r c y H K
theorem attempt_iff {α β : Type} {A : R α → Prop} {c} {y : R β} {H K} {m : R α} {g : X → S → R β} {k : α → S → R β} (hA : ∀ r, A r ↔ r = m) (h1 : ∀ e s, H e s ↔ y = g e s) (h : ∀ a s, K a s ↔ y = k a s) : Attempt A c y H K ↔ y = Else m c g k := by
  unfold Attempt; rw [one_iff hA]; exact or_iff h1 h
/-- `try: A finally: B`: B runs behind an answer and behind an exception; its own exception goes before. -/
def Final (A : R V → Prop) (y : R V) (B : S → (S → Prop) → Prop) : Prop := ∀ r, A r → B r.2 fun s => y = (r.1, s)
def finalM (m f : M V) : M V := fun w s => Then (f w (m w s).2) fun _ s' => ((m w s).1, s')
theorem final_iff {A : R V → Prop} {y : R V} {B} {m f : M V} {w s} (hA : ∀ r, A r ↔ r = m w s) (hB : ∀ s x, (B s fun s' => y = (x, s')) ↔ y = Then (f w s) fun _ s' => (x, s')) : Final A y B ↔ y = finalM m f w s := by
  unfold Final; rw [one_iff hA]; exact hB _ _
/-- An f-string's `{v}`: str() of None, a bool, an int and a text; an object is asked for its format. -/
def fmtM (v : V) : M T := if plain v = true then strM v else do text (← call "format" [v])
def Fmt {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : T → S → Prop) : Prop := (plain v = true → Str v w s y K) ∧ (¬plain v = true → On (w.ask "format" [v] s) y fun t s => IsText t s y fun t => K t s)
theorem fmt_iff {β : Type} {v w s} {y : R β} {K} {k : T → S → R β} (h : ∀ t s, K t s ↔ y = k t s) : Fmt v w s y K ↔ y = Then (fmtM v w s) k := by
  unfold Fmt fmtM; rw [ite_run, then_ite, bind_run, then_then]; exact if_iff (str_iff h) (on_iff fun _ _ => isText_iff fun _ => h _ _)
/-- `d[k] = v` for an object d; None, a bool, an int and a text refuse it. -/
def itemSet (d k v : V) : M V := if plain d = true then raise (noSetX d k) else call "[]=" [d, k, v]
def ItemSet {β : Type} (d k v : V) (w : World) (s : S) (y : R β) (K : S → Prop) : Prop := (plain d = true → y = (.error (noSetX d k), s)) ∧ (¬plain d = true → On (w.ask "[]=" [d, k, v] s) y fun _ s => K s)
theorem itemSet_iff {β : Type} {d a v w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K s ↔ y = k v s) : ItemSet d a v w s y K ↔ y = Then (itemSet d a v w s) k := by
  unfold ItemSet itemSet; rw [ite_run, then_ite]; exact if_iff Iff.rfl (on_iff h)

/-- One step of a proof that a law leaves one result, with the laws of this file -/
theorem cs_nil : cs "" = [] := rfl
theorem else_some {α β γ : Type} {r : R α} {f : α → γ} {c g} {k : γ → S → R β} : Else (Then r fun a s => (.ok (f a), s)) c g k = Else r c g fun a s => k (f a) s := by
  obtain ⟨x, s⟩ := r; cases x <;> rfl
macro "sl0" : tactic => `(tactic| simp only [bind_run, ite_run, ask_run, newM_run, pure_run, raise_run, try_run, then_then, then_ite, then_else, then_ok, then_error, else_some, cs_nil, st, cls, me])
macro "sl1" : tactic => `(tactic| first
  | with_reducible exact Iff.rfl
  | with_reducible exact raised_iff
  | with_reducible exact raiseC_iff
  | with_reducible exact meth_last
  | with_reducible refine readP_iff fun _ _ => ?_
  | with_reducible refine meth_iff fun _ _ => ?_
  | with_reducible refine called_iff fun _ _ => ?_
  | with_reducible refine put_iff fun _ _ => ?_
  | with_reducible refine truth_iff fun _ _ => ?_
  | with_reducible refine reply_iff fun _ _ => ?_
  | with_reducible refine debug_iff fun _ _ => ?_
  | with_reducible refine debugR_iff fun _ _ => ?_
  | with_reducible refine over_iff fun _ _ => ?_
  | with_reducible refine compared_iff fun _ _ => ?_
  | with_reducible refine str_iff fun _ _ => ?_
  | with_reducible refine fmt_iff fun _ _ => ?_
  | with_reducible refine isText_iff fun _ => ?_
  | with_reducible refine isBytes_iff fun _ => ?_
  | with_reducible refine in_iff fun _ _ => ?_
  | with_reducible refine iter_iff fun _ _ => ?_
  | with_reducible refine namesT_iff fun _ => ?_
  | with_reducible refine ascii_iff fun _ => ?_
  | with_reducible refine encode_iff fun _ => ?_
  | with_reducible refine itemSet_iff fun _ _ => ?_
  | with_reducible refine plus_iff fun _ _ => ?_
  | with_reducible refine second_iff fun _ _ => ?_
  | with_reducible refine textOr_iff (fun _ => ?_) ?_
  | with_reducible refine textOr_then (fun _ => ?_) ?_
  | with_reducible refine len_iff fun _ _ => ?_
  | with_reducible refine attempt_iff (fun _ => ?_) (fun _ _ => ?_) fun _ _ => ?_
  | with_reducible refine final_iff (fun _ => ?_) fun _ _ => ?_
  | with_reducible refine if_iff ?_ ?_
  | with_reducible refine on_iff fun _ _ => ?_
  | with_reducible refine or_iff (fun _ _ => ?_) fun _ _ => ?_
  | sl0
  | exact Iff.rfl
  | refine if_iff ?_ ?_
  | refine on_iff fun _ _ => ?_)
macro "sl" : tactic => `(tactic| ((try sl0); repeat' sl1))

/-! ### The functions of the module: quoteaddr, _addr_only, quotedata, _quote_periods, _fix_eols (:144-178) -/
/-- `email.utils.parseaddr(a)` gives a tuple of two texts. -/
def parsed (v : V) : M (T × T) := match v with | .cons (.str a) (.cons (.str b) .nil) => return (a, b) | _ => raise badShape
def Parsed {β : Type} (v : V) (s : S) (y : R β) (K : T → T → Prop) : Prop := (∀ a b, v = V.list [.str a, .str b] → K a b) ∧ ((∀ a b, v ≠ V.list [.str a, .str b]) → y = (.error badShape, s))
theorem parsed_iff {β : Type} {v w s} {y : R β} {K} {k : T × T → S → R β} (h : ∀ a b, K a b ↔ y = k (a, b) s) : Parsed v s y K ↔ y = Then (parsed v w s) k := by
  unfold Parsed parsed; split
  · next a b => exact ⟨fun l => (h a b).1 (l.1 a b rfl), fun l => ⟨fun _ _ q => (by cases q; exact (h a b).2 l), fun q => absurd rfl (q a b)⟩⟩
  · next n => exact ⟨fun l => l.2 fun c m q => n c m q, fun l => ⟨fun c m q => absurd q (n c m), fun _ => l⟩⟩
def angled (t : T) : T := cs "<" ++ (t ++ cs ">")
/-- `a.strip().startswith('<')` -/
def opens (a : V) : M Bool := textOr a (fun t => return decide ((strip t).head? = some 60)) do let r ← meth a "strip"; textOr r (fun t => return decide (t.head? = some 60)) do truthM (← meth r "startswith" [st "<"])
def Opens {β : Type} (a : V) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop :=
  TextOr a (fun t => ∀ u, Trim t u → ((∃ r, u = 60 :: r) → K true s) ∧ ((¬∃ r, u = 60 :: r) → K false s)) (Meth a "strip" [] w s y fun r s => TextOr r (fun u => ((∃ r, u = 60 :: r) → K true s) ∧ ((¬∃ r, u = 60 :: r) → K false s)) (Meth r "startswith" [.str (cs "<")] w s y fun b s => Truth b w s y K))
theorem head_ex {t : T} {c : Nat} : (∃ r, t = c :: r) ↔ t.head? = some c := by cases t <;> simp
theorem opens_iff {β : Type} {a w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ b s, K b s ↔ y = k b s) : Opens a w s y K ↔ y = Then (opens a w s) k := by
  unfold Opens opens; simp only [one_iff fun _ => trim_iff, head_ex]
  refine textOr_then (fun _ => dec_iff h) ?_
  simp only [bind_run, then_then]
  exact meth_iff fun _ _ => textOr_then (fun _ => dec_iff h) (by simp only [bind_run, then_then]; exact meth_iff fun _ _ => truth_iff h)
/-- `'...%s...' % a`: a tuple, also one of a subclass, is the list of the arguments. -/
def pctS (k : Kinds) (a : V) : M T := if isTuple (k.see a) = true then tupS (k.see a) else strM a
def PctS {β : Type} (k : Kinds) (a : V) (w : World) (s : S) (y : R β) (K : T → S → Prop) : Prop := (isTuple (k.see a) = true → TupS (k.see a) w s y K) ∧ (¬isTuple (k.see a) = true → Str a w s y K)
theorem pctS_iff {β : Type} {q a w s} {y : R β} {K} {k : T → S → R β} (h : ∀ t s, K t s ↔ y = k t s) : PctS q a w s y K ↔ y = Then (pctS q a w s) k := by
  unfold PctS pctS; rw [ite_run, then_ite]; exact if_iff (tupS_iff h) (str_iff h)
def quoteaddr (k : Kinds) (a : V) : M V := do
  let (name, addr) ← parsed (← call "email.utils.parseaddr" [a])
  if name = [] ∧ addr = [] then do if (← opens a) = true then return a else do let t ← pctS k a; return .str (angled t) else return .str (angled addr)
/-- When nothing is found: a itself, when its first character that is no white space is '<', else its text in < > -/
def Quoted {β : Type} (k : Kinds) (a : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := On (w.ask "email.utils.parseaddr" [a] s) y fun v s => Parsed v s y fun name addr =>
  (name = [] ∧ addr = [] → Opens a w s y fun b s => (b = true → K a s) ∧ (¬b = true → PctS k a w s y fun t s => K (.str (cs "<" ++ (t ++ cs ">"))) s)) ∧ (¬(name = [] ∧ addr = []) → K (.str (cs "<" ++ (addr ++ cs ">"))) s)
theorem quoted_iff {β : Type} {q a w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Quoted q a w s y K ↔ y = Then (quoteaddr q a w s) k := by
  unfold Quoted quoteaddr; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]
  exact on_iff fun _ _ => parsed_iff fun _ _ => if_iff (opens_iff fun _ _ => if_iff (h _ _) (pctS_iff fun _ _ => h _ _)) (h _ _)
def QuoteaddrAt (k : Kinds) (a : V) (w : World) (s : S) (y : R V) : Prop := Quoted k a w s y fun v s => y = (.ok v, s)
theorem quoteaddr_iff {k a w s y} : QuoteaddrAt k a w s y ↔ y = quoteaddr k a w s := (quoted_iff fun _ _ => Iff.rfl).trans (by rw [then_pure])
def addrOnly (a : V) : M V := do
  let (name, addr) ← parsed (← call "email.utils.parseaddr" [a])
  if name = [] ∧ addr = [] then return a else return .str addr
def Address {β : Type} (a : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := On (w.ask "email.utils.parseaddr" [a] s) y fun v s => Parsed v s y fun name addr => (name = [] ∧ addr = [] → K a s) ∧ (¬(name = [] ∧ addr = []) → K (.str addr) s)
theorem address_iff {β : Type} {a w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Address a w s y K ↔ y = Then (addrOnly a w s) k := by
  unfold Address addrOnly; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]
  exact on_iff fun _ _ => parsed_iff fun _ _ => if_iff (h _ _) (h _ _)
def AddrOnlyAt (a : V) (w : World) (s : S) (y : R V) : Prop := Address a w s y fun v s => y = (.ok v, s)
theorem addrOnly_iff {a w s y} : AddrOnlyAt a w s y ↔ y = addrOnly a w s := (address_iff fun _ _ => Iff.rfl).trans (by rw [then_pure])
/-- A pattern of texts for v: bytes, and what is neither -/
def noPatT (k : Kinds) (v : V) : X := if (rawOf k v).isSome = true then typeX (cs "cannot use a string pattern on a bytes-like object") else typeX (cs "expected string or bytes-like object, got '" ++ (cut200 (k.of v) ++ cs "'"))
def noPatB (k : Kinds) (v : V) : X := typeX (cs "expected string or bytes-like object, got '" ++ (cut200 (k.of v) ++ cs "'"))
def subT (k : Kinds) (f : T → T) (v : V) : M V := match k.see v with | .str t => return .str (f t) | _ => raise (noPatT k v)
def quotedata (k : Kinds) (v : V) : M V := subT k (fun t => dots true (fixEols t)) v
def fixEolsV (k : Kinds) (v : V) : M V := subT k fixEols v
def quotePeriods (k : Kinds) (v : V) : M V := match k.see v with | .str _ => raise (typeX (cs "cannot use a bytes pattern on a string-like object")) | _ => match rawOf k v with | some t => return bytesV (dots true t) | none => raise (noPatB k v)
/-- What is no text is a TypeError, that names the type of other things than bytes. -/
def SubT (k : Kinds) (v : V) (s : S) (y : R V) (P : T → T → Prop) : Prop := (∀ t, k.see v = .str t → ∀ u, P t u → y = (.ok (.str u), s)) ∧ ((∀ t, k.see v ≠ .str t) →
  ((rawOf k v).isSome = true → y = (.error (typeX (cs "cannot use a string pattern on a bytes-like object")), s)) ∧ (¬(rawOf k v).isSome = true → y = (.error (typeX (cs "expected string or bytes-like object, got '" ++ (cut200 (k.of v) ++ cs "'"))), s)))
def QuotedataAt (k : Kinds) (v : V) (_ : World) (s : S) (y : R V) : Prop := SubT k v s y fun t u => ∀ m, FixEols t m → Dots true m u
def FixEolsAt (k : Kinds) (v : V) (_ : World) (s : S) (y : R V) : Prop := SubT k v s y FixEols
def QuotePeriodsAt (k : Kinds) (v : V) (_ : World) (s : S) (y : R V) : Prop := (∀ t, k.see v = .str t → y = (.error (typeX (cs "cannot use a bytes pattern on a string-like object")), s)) ∧ ((∀ t, k.see v ≠ .str t) →
  (∀ t, rawOf k v = some t → ∀ u, Dots true t u → y = (.ok (bytesV u), s)) ∧ (rawOf k v = none → y = (.error (typeX (cs "expected string or bytes-like object, got '" ++ (cut200 (k.of v) ++ cs "'"))), s)))
theorem subT_iff {k f v w s y} {P : T → T → Prop} (h : ∀ t u, P t u ↔ u = f t) : SubT k v s y P ↔ y = subT k f v w s := by
  unfold SubT
  refine (isText_cases (n := k.see v) (y := y) (a := fun t => ((.ok (.str (f t)), s) : R V)) (b := fun _ => ((.error (noPatT k v), s) : R V)) (fun t => one_iff (P := P t) (Q := fun u => y = ((.ok (.str u), s) : R V)) (h t)) ?_).trans ?_
  · refine (if_iff Iff.rfl Iff.rfl).trans ?_; unfold noPatT; split <;> rfl
  · unfold subT; cases k.see v <;> rfl
theorem quotedata_iff {k v w s y} : QuotedataAt k v w s y ↔ y = quotedata k v w s := subT_iff fun t u => by rw [one_iff fun _ => fixEols_iff]; exact dots_iff
theorem fixEolsV_iff {k v w s y} : FixEolsAt k v w s y ↔ y = fixEolsV k v w s := subT_iff fun _ _ => fixEols_iff
theorem quotePeriods_iff {k v w s y} : QuotePeriodsAt k v w s y ↔ y = quotePeriods k v w s := by
  unfold QuotePeriodsAt
  refine (isText_cases (n := k.see v) (y := y) (a := fun _ => ((.error (typeX (cs "cannot use a bytes pattern on a string-like object")), s) : R V)) (b := fun _ => (match rawOf k v with | some t => (.ok (bytesV (dots true t)), s) | none => (.error (noPatB k v), s) : R V)) (fun _ => Iff.rfl) ?_).trans ?_
  · cases rawOf k v with
    | none => exact ⟨fun l => l.2 rfl, fun l => ⟨fun _ q => (by cases q), fun _ => l⟩⟩
    | some t => exact ⟨fun l => l.1 t rfl _ (dots_iff.2 rfl), fun l => ⟨fun _ q u h => (by cases q; rw [dots_iff.1 h]; exact l), fun q => by cases q⟩⟩
  · unfold quotePeriods; cases k.see v <;> dsimp only <;> cases rawOf k v <;> rfl
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl
