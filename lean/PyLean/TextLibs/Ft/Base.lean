import PyLean.TextLibs.Po.Wire
import PyLean.Binary64.CompareProps

/-! Lib/ftplib.py: what its functions are made of, in the frame of Pdb/Out.lean: attributes with the defaults of the class, comparisons with a text, int(), and what the replies 150, 227, 229 and 257 have in them -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Po

/-- The attributes of the class FTP (:98-107) -/
def ofClass : List (String × V) := [("debugging", .int 0), ("host", st ""), ("port", .int 21), ("maxline", .int 8192), ("sock", .none), ("file", .none), ("welcome", .none), ("passiveserver", .bool true), ("trust_server_pasv_ipv4_address", .bool false)]
/-- What self has under a name: its own, or that of the class -/
def held (n : String) (s : S) : Option V := match s.attrs (cs ("self." ++ n)) with | some v => some v | none => ofClass.lookup n
def fa (n : String) : M V := fun _ s => match held n s with | some v => (.ok v, s) | none => (.error (noOwn ("self." ++ n) (ownClass "FTP" s)), s)
/-- `self.n`; one that neither self nor the class has is an AttributeError with the name of the class of self, cut at 100 bytes. -/
def Fa {β : Type} (s : S) (n : String) (y : R β) (K : V → Prop) : Prop := OnSome (held n s) K (y = (.error (noOwn ("self." ++ n) (ownClass "FTP" s)), s))
theorem fa_iff {β : Type} {n : String} {w : World} {s : S} {y : R β} {K : V → Prop} {k : V → S → R β} (h : ∀ v, K v ↔ y = k v s) : Fa s n y K ↔ y = Then (fa n w s) k := by
  refine (optR_iff (p := fun v => k v s) h Iff.rfl).trans (iff_of_eq (congrArg (y = ·) ?_)); unfold fa; cases held n s <;> rfl
/-- An error of the module (:57-61) with one argument: a text is its text; what is no text is told under 'the refusal', as in Po/Base.lean. -/
def ftpX (c : String) (t : T) : X := builtinX c (if c = "Error" then [] else ["Error"]) t
def refuse {α : Type} (c : String) (v : V) : M α := onSome (textOf v) (fun t => raise (ftpX c t)) fun _ s => (.error (ftpX c []), s.put [(cs "the refusal", v)])
def Refuse {α : Type} (c : String) (v : V) (s : S) (y : R α) : Prop := OnSome (textOf v) (fun t => y = (.error (ftpX c t), s)) (y = (.error (ftpX c []), s.put [(cs "the refusal", v)]))
theorem refuse_iff {α : Type} {c v w s} {y : R α} : Refuse c v s y ↔ y = refuse c v w s := onSome_iff (fun _ => Iff.rfl) Iff.rfl
/-- `v == t` for a text t of the source -/
def eqT (v : V) (t : String) : M V := if known v = true then return .bool (decide (v = st t)) else call "==" [v, st t]
def EqT (v : V) (t : String) (w : World) (s : S) (y : R V) : Prop := (known v = true → (v = st t → y = (.ok (.bool true), s)) ∧ (¬v = st t → y = (.ok (.bool false), s))) ∧ (¬known v = true → y = w.ask "==" [v, st t] s)
theorem eqT_iff {v t w s y} : EqT v t w s y ↔ y = eqT v t w s := by
  unfold eqT; rw [ite_run]; refine if_iff ?_ Iff.rfl
  show _ ↔ y = (.ok (.bool (decide (v = st t))), s); by_cases h : v = st t <;> simp [h]
/-- `v != t` -/
def neT (v : V) (t : String) : M V := if known v = true then return .bool (decide (v ≠ st t)) else call "!=" [v, st t]
def NeT (v : V) (t : String) (w : World) (s : S) (y : R V) : Prop := (known v = true → (v = st t → y = (.ok (.bool false), s)) ∧ (¬v = st t → y = (.ok (.bool true), s))) ∧ (¬known v = true → y = w.ask "!=" [v, st t] s)
theorem neT_iff {v t w s y} : NeT v t w s y ↔ y = neT v t w s := by
  unfold neT; rw [ite_run]; refine if_iff ?_ Iff.rfl
  show _ ↔ y = (.ok (.bool (decide (v ≠ st t))), s); by_cases h : v = st t <;> simp [h]
/-- `v in {…}` for texts of the source: v is hashed; an instance of a subclass of str is found by its text. -/
def inSet (l : List String) (v : V) : M V := do let _ ← hashAs "set element" v; fun _ s => (.ok (.bool (decide (∃ t ∈ l, keyText s v = st t))), s)
def InSet (l : List String) (v : V) (w : World) (s : S) (y : R V) : Prop := Got (HashAs "set element" v w s) y fun _ s => ((∃ t ∈ l, keyText s v = st t) → y = (.ok (.bool true), s)) ∧ (¬(∃ t ∈ l, keyText s v = st t) → y = (.ok (.bool false), s))
theorem inSet_iff {l v w s y} : InSet l v w s y ↔ y = inSet l v w s := by
  unfold inSet; rw [bind_run]; refine got_iff (fun _ => hashAs_iff) fun _ s => ?_
  by_cases h : ∃ t ∈ l, keyText s v = st t <;> simp [h]
/-- `v.startswith(t)` for a text t of the source -/
def startsT (t : String) (v : V) : M V := onSome (textOf v) (fun u => return .bool (decide (cs t <+: u))) (if (rawOf v).isSome = true then raise (typeX (cs "startswith first arg must be bytes or a tuple of bytes, not str")) else method "startswith" v [st t])
def StartsT (t : String) (v : V) (w : World) (s : S) (y : R V) : Prop := OnSome (textOf v) (fun u => ((∃ r, u = cs t ++ r) → y = (.ok (.bool true), s)) ∧ (¬(∃ r, u = cs t ++ r) → y = (.ok (.bool false), s)))
  (((rawOf v).isSome = true → y = (.error (typeX (cs "startswith first arg must be bytes or a tuple of bytes, not str")), s)) ∧ (¬(rawOf v).isSome = true → Method "startswith" v [st t] [] w s y))
theorem startsT_iff {t v w s y} : StartsT t v w s y ↔ y = startsT t v w s := by
  refine onSome_iff (fun u => ?_) (by rw [ite_run]; exact if_iff Iff.rfl method_iff)
  have e : (∃ r, u = cs t ++ r) ↔ cs t <+: u := ⟨fun ⟨r, h⟩ => ⟨r, h.symm⟩, fun ⟨r, h⟩ => ⟨r, h.symm⟩⟩
  show _ ↔ y = (.ok (.bool (decide (cs t <+: u))), s)
  rw [e]; by_cases h : cs t <+: u <;> simp [h]
/-- The two cases of a search that gives the only parts P -/
theorem found_iff {α β : Type} {o : Option α} {P : α → Prop} {w : World} {s : S} {y : R β} {K : α → Prop} {Q : Prop} {k : α → M β} {q : M β} (h : ∀ a, P a ↔ o = some a) (h1 : ∀ a, K a ↔ y = k a w s) (h2 : Q ↔ y = q w s) :
    ((∀ a, P a → K a) ∧ ((∀ a, ¬P a) → Q)) ↔ y = onSome o k q w s := by
  simp only [h]
  exact (and_congr Iff.rfl ⟨fun q e => q fun i h => (by rw [e] at h; cases h), fun q h => q (by cases e : o with | none => rfl | some i => exact absurd e (h i))⟩).trans (onSome_iff h1 h2)

/-! ### int() with its two ValueErrors -/
/-- Digits as int() reads them, but more than 4300, n of them -/
def Many (d : T) (n : Nat) : Prop := (∀ c ∈ d, 48 ≤ c ∧ c ≤ 57 ∨ c = 95) ∧ d.head? ≠ some 95 ∧ d.getLast? ≠ some 95 ∧ ¬[95, 95] <:+: d ∧ n = (d.filter (· ≠ 95)).length ∧ 4300 < n
/-- The text t would be a number for int(), but has n digits, more than 4300. -/
def TooLong (t : T) (n : Nat) : Prop := ∃ a g d b, t = a ++ (g ++ (d ++ b)) ∧ (∀ c ∈ a, blankB c = true) ∧ (∀ c ∈ b, blankB c = true) ∧ (g = [] ∨ g = [43] ∨ g = [45]) ∧ Many d n
def tooLong (t : T) : Option Nat := let d := (signed (Po.trimmed blankB t)).2
  if (∀ c ∈ d, 48 ≤ c ∧ c ≤ 57 ∨ c = 95) ∧ d.head? ≠ some 95 ∧ d.getLast? ≠ some 95 ∧ ¬[95, 95] <:+: d ∧ 4300 < (d.filter (· ≠ 95)).length then some (d.filter (· ≠ 95)).length else none
theorem tooLong_iff {t n} : TooLong t n ↔ tooLong t = some n := by
  constructor
  · rintro ⟨a, g, d, b, rfl, ha, hb, hg, hd, h1, h2, h3, rfl, h4⟩
    have d0 : d ≠ [] := by rintro rfl; simp at h4
    have e1 : ∀ c, d.head? = some c → 48 ≤ c ∧ c ≤ 57 := fun c e => (hd c (List.mem_of_mem_head? e)).elim id fun q => absurd (q ▸ e) h1
    have e2 : ∀ c, d.getLast? = some c → 48 ≤ c ∧ c ≤ 57 := fun c e => (hd c (List.mem_of_getLast? e)).elim id fun q => absurd (q ▸ e) h2
    have e : Po.trimmed blankB (a ++ ((g ++ d) ++ b)) = g ++ d := by
      refine trim_eq ha hb (fun c h => ?_) (fun c h => ?_) (by simp [d0])
      · rcases hg with rfl | rfl | rfl
        · exact blankB_plain c (.inl (by have := e1 c h; omega))
        · cases h; exact blankB_plain _ (.inl (by omega))
        · cases h; exact blankB_plain _ (.inl (by omega))
      · rw [show (g ++ d).getLast? = d.getLast? by rw [List.getLast?_append]; cases k : d.getLast? with | some _ => rfl | none => exact absurd (List.getLast?_eq_none_iff.1 k) d0] at h
        exact blankB_plain c (.inl (by have := e2 c h; omega))
    have e3 : (signed (g ++ d)).2 = d := by
      rcases hg with rfl | rfl | rfl
      · cases d with
        | nil => exact absurd rfl d0
        | cons c d =>
          have := e1 c rfl
          unfold signed; split
          · rename_i e; cases e; omega
          · rename_i e; cases e; omega
          · rfl
      · rfl
      · rfl
    rw [← List.append_assoc g d b]
    unfold tooLong; dsimp only; rw [e, e3, if_pos ⟨hd, h1, h2, h3, h4⟩]
  · intro h
    obtain ⟨a, b, e, ha, hb⟩ := trim_has blankB t
    unfold tooLong at h; dsimp only at h; split at h
    · rename_i q; cases h
      have k : ∃ g, Po.trimmed blankB t = g ++ (signed (Po.trimmed blankB t)).2 ∧ (g = [] ∨ g = [43] ∨ g = [45]) := by
        generalize Po.trimmed blankB t = m
        unfold signed; split
        · exact ⟨[43], rfl, .inr (.inl rfl)⟩
        · exact ⟨[45], rfl, .inr (.inr rfl)⟩
        · exact ⟨[], rfl, .inl rfl⟩
      obtain ⟨g, e1, hg⟩ := k
      exact ⟨a, g, _, b, by rw [← List.append_assoc g, ← e1]; exact e, ha, hb, hg, q.1, q.2.1, q.2.2.1, q.2.2.2.1, rfl, q.2.2.2.2⟩
    · cases h
def valueT (t : T) : X := builtinX "ValueError" [] t
def exceeds (n : Nat) : X := valueT (cs "Exceeds the limit (4300 digits) for integer string conversion: value has " ++ (Bd.num n ++ cs " digits; use sys.set_int_max_str_digits() to increase the limit"))
def noInt (v : V) : M V := do let r ← reprV v; raise (valueT (cs "invalid literal for int() with base 10: " ++ r.take 200))
def intText (v : V) (t : T) : M V := onSome (numberOf blankB t) (fun i => return .int i) (onSome (tooLong t) (fun n => raise (exceeds n)) (noInt v))
def IntText (v : V) (t : T) (w : World) (s : S) (y : R V) : Prop := (∀ i, Number blankB t i → y = (.ok (.int i), s)) ∧ ((∀ i, ¬Number blankB t i) → (∀ n, TooLong t n → y = (.error (exceeds n), s)) ∧ ((∀ n, ¬TooLong t n) →
  ReprV w y v s fun r s => y = (.error (valueT (cs "invalid literal for int() with base 10: " ++ r.take 200)), s)))
theorem intText_iff {v t w s y} : IntText v t w s y ↔ y = intText v t w s := found_iff (fun _ => Po.number_iff blankB_plain) (fun _ => Iff.rfl) (found_iff (fun _ => tooLong_iff) (fun _ => Iff.rfl) (by unfold noInt; rw [bind_run]; exact reprV_iff _ _ _ _ fun _ _ => Iff.rfl))
/-- What int() makes of a character of a text (`_PyUnicode_TransformDecimalAndSpaceToASCII`, Objects/unicodeobject.c:9515-9560): one from 128 on is a blank when it is a space, the digit 0 to 9 when it is a decimal digit of any script, and else a question mark, which is in no number. -/
def plainOf (c : Nat) : Nat := if c < 128 then c else if UnicodeObj.isSpace c = true then 32 else if 0 ≤ UnicodeObj.toDecimalDigit c then 48 + (UnicodeObj.toDecimalDigit c).toNat else 63
def PlainOf (c a : Nat) : Prop := (c < 128 → a = c) ∧ (128 ≤ c → (UnicodeObj.isSpace c = true → a = 32) ∧ (UnicodeObj.isSpace c = false → (∀ d : Nat, UnicodeObj.toDecimalDigit c = d → a = 48 + d) ∧ (UnicodeObj.toDecimalDigit c < 0 → a = 63)))
theorem plainOf_iff {c a} : PlainOf c a ↔ a = plainOf c := by
  unfold PlainOf plainOf
  by_cases h : c < 128
  · rw [if_pos h]; exact ⟨fun q => q.1 h, fun q => ⟨fun _ => q, fun n => by omega⟩⟩
  rw [if_neg h]
  by_cases b : UnicodeObj.isSpace c = true
  · rw [if_pos b]; exact ⟨fun q => (q.2 (by omega)).1 b, fun q => ⟨fun n => absurd n h, fun _ => ⟨fun _ => q, fun n => by rw [b] at n; cases n⟩⟩⟩
  rw [if_neg b]
  have b' : UnicodeObj.isSpace c = false := by simpa using b
  by_cases d : 0 ≤ UnicodeObj.toDecimalDigit c
  · rw [if_pos d]
    exact ⟨fun q => ((q.2 (by omega)).2 b').1 _ (Int.toNat_of_nonneg d).symm, fun q => ⟨fun n => absurd n h, fun _ => ⟨fun n => absurd n b, fun _ => ⟨fun e he => by rw [q, he, Int.toNat_natCast], fun n => by omega⟩⟩⟩⟩
  · rw [if_neg d]
    exact ⟨fun q => ((q.2 (by omega)).2 b').2 (by omega), fun q => ⟨fun n => absurd n h, fun _ => ⟨fun n => absurd n b, fun _ => ⟨fun e he => by omega, fun _ => q⟩⟩⟩⟩
/-- u has a member for each of t, in its place, that R relates to it. -/
inductive Paired (R : Nat → Nat → Prop) : T → T → Prop
  | nil : Paired R [] []
  | cons {a b t u} : R a b → Paired R t u → Paired R (a :: t) (b :: u)
theorem plainAll_iff : ∀ {t u : T}, Paired PlainOf t u ↔ u = t.map plainOf
  | [], u => ⟨fun h => (by cases h; rfl), fun h => by cases h; exact .nil⟩
  | c :: t, u => ⟨fun h => (by cases h with | cons a b => rw [plainOf_iff.1 a, plainAll_iff.1 b]; rfl), fun h => by cases h; exact .cons (plainOf_iff.2 rfl) (plainAll_iff.2 rfl)⟩
/-- The whole number next to q on the side of 0 -/
def Whole (q : Rat) (i : Int) : Prop := (0 ≤ q → (i : Rat) ≤ q ∧ q < (i : Rat) + 1) ∧ (q < 0 → q ≤ (i : Rat) ∧ (i : Rat) - 1 < q)
theorem whole_iff {x : Binary64.F64} (h : x.isFinite = true) {i : Int} : Whole x.toRat i ↔ i = x.truncInt := by
  have b := PyLean.Binary64.trunc_bounds h
  have z : x.toRat = 0 → x.truncInt = 0 := fun e => by unfold Binary64.F64.truncInt Binary64.F64.ceilInt Binary64.F64.floorInt; rw [e]; split <;> rfl
  have le : ∀ {a b : Int}, (a : Rat) < (b : Rat) + 1 → a ≤ b := fun {a b} h => by
    have : (a : Rat) < ((b + 1 : Int) : Rat) := by rw [Rat.intCast_add]; exact h
    have := Rat.intCast_lt_intCast.1 this; omega
  have k : Whole x.toRat x.truncInt := by
    refine ⟨fun g => ?_, b.2⟩
    by_cases e : x.toRat = 0
    · rw [z e, e]; constructor <;> grind
    · exact b.1 (by grind)
  constructor
  · intro q
    by_cases g : 0 ≤ x.toRat
    · have q := q.1 g; have k := k.1 g
      exact Int.le_antisymm (le (by grind)) (le (by grind))
    · have g : x.toRat < 0 := by grind
      have q := q.2 g; have k := k.2 g
      exact Int.le_antisymm (le (by grind)) (le (by grind))
  · rintro rfl; exact k
def nanX : X := builtinX "ValueError" [] (cs "cannot convert float NaN to integer")
def infX : X := builtinX "OverflowError" ["ArithmeticError"] (cs "cannot convert float infinity to integer")
/-- `int(x)` for a float x (Objects/floatobject.c, PyLong_FromDouble) -/
def intFlt (x : Binary64.F64) : M V := if x.isNaN = true then raise nanX else if x.isFinite = true then return .int x.truncInt else raise infX
def IntFlt (x : Binary64.F64) (_ : World) (s : S) (y : R V) : Prop := (x.isNaN = true → y = (.error nanX, s)) ∧ (¬x.isNaN = true → (x.isFinite = true → ∀ i, Whole x.toRat i → y = (.ok (.int i), s)) ∧ (¬x.isFinite = true → y = (.error infX, s)))
theorem intFlt_iff {x w s y} : IntFlt x w s y ↔ y = intFlt x w s := by
  unfold IntFlt intFlt; simp only [ite_run]
  refine if_iff Iff.rfl (if_iff2 (fun h => ?_) fun _ => Iff.rfl)
  simp only [whole_iff h, forall_eq]; exact Iff.rfl
/-- `int(v)`. The message for a text shows it as it was given, and that for a bytearray its bytes. A float gives the whole number next to it on the side of 0. -/
def intE (v : V) : M V := onSome (numOf v) (fun i => return .int i) (onSome (textOf v) (fun t => intText v (t.map plainOf))
  (onSome (rawOf v) (fun t => intText (bytesV t) t) (onSome (Dt.Ut.fltOf v) intFlt (if known v = true then raise (typeX (cs "int() argument must be a string, a bytes-like object or a real number, not '" ++ (kindOf v ++ cs "'"))) else call "int" [v]))))
def IntE (v : V) (w : World) (s : S) (y : R V) : Prop := OnSome (numOf v) (fun i => y = (.ok (.int i), s)) (OnSome (textOf v) (fun t => ∀ u, Paired PlainOf t u → IntText v u w s y)
  (OnSome (rawOf v) (fun t => IntText (bytesV t) t w s y) (OnSome (Dt.Ut.fltOf v) (fun x => IntFlt x w s y) ((known v = true → y = (.error (typeX (cs "int() argument must be a string, a bytes-like object or a real number, not '" ++ (kindOf v ++ cs "'"))), s)) ∧ (¬known v = true → y = w.ask "int" [v] s)))))
theorem intE_iff {v w s y} : IntE v w s y ↔ y = intE v w s := onSome_iff (fun _ => Iff.rfl) (onSome_iff (fun _ => by simp only [plainAll_iff, forall_eq]; exact intText_iff) (onSome_iff (fun _ => intText_iff) (onSome_iff (fun _ => intFlt_iff) (by rw [ite_run]; exact if_iff Iff.rfl Iff.rfl))))

/-! ### The first and the last place in a text -/
def firstAt {β : Type} (f : T → Option β) : T → Option β
  | [] => f []
  | c :: l => match f (c :: l) with | some b => some b | none => firstAt f l
/-- P holds of what comes behind some place of t, and at no place before it does it hold of anything. -/
def First {β : Type} (P : T → β → Prop) (t : T) (b : β) : Prop := ∃ a u, t = a ++ u ∧ P u b ∧ ∀ a' u', t = a' ++ u' → a'.length < a.length → ∀ b', ¬P u' b'
theorem first_iff {β : Type} {P : T → β → Prop} {f : T → Option β} (h : ∀ u b, P u b ↔ f u = some b) : ∀ {t b}, First P t b ↔ firstAt f t = some b
  | [], b => by
    refine ⟨fun ⟨a, u, e, q, _⟩ => ?_, fun q => ⟨[], [], rfl, (h _ _).2 q, fun _ _ _ n => by cases n⟩⟩
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 e.symm; exact (h _ _).1 q
  | c :: l, b => by
    unfold firstAt
    cases k : f (c :: l) with
    | some x =>
      constructor
      · rintro ⟨a, u, e, q, n⟩
        cases a with
        | nil => cases e; have z := (h _ _).1 q; rw [k] at z; exact z
        | cons d a => exact absurd ((h _ _).2 k) (n [] _ rfl (by simp) x)
      · intro q; cases q; exact ⟨[], _, rfl, (h _ _).2 k, fun _ _ _ n => by cases n⟩
    | none =>
      dsimp only; rw [← first_iff h (t := l)]
      constructor
      · rintro ⟨a, u, e, q, n⟩
        cases a with
        | nil => cases e; rw [(h _ _).1 q] at k; cases k
        | cons d a => obtain ⟨rfl, rfl⟩ := List.cons.inj e; exact ⟨a, u, rfl, q, fun a' u' e' n' => n (c :: a') u' (by rw [e']; rfl) (by simpa using n')⟩
      · rintro ⟨a, u, rfl, q, n⟩
        refine ⟨c :: a, u, rfl, q, fun a' u' e' n' b' p => ?_⟩
        cases a' with
        | nil => cases e'; rw [(h _ _).1 p] at k; cases k
        | cons d a' => obtain ⟨rfl, e2⟩ := List.cons.inj e'; exact n a' u' e2 (by simpa using n') b' p
def lastAt {β : Type} (f : T → Option β) : T → Option β
  | [] => f []
  | c :: l => match (if c = 10 then none else lastAt f l) with | some b => some b | none => f (c :: l)
/-- P holds of what comes behind some place of the first line of t, and at no place of this line behind it does it hold of anything. -/
def Last {β : Type} (P : T → β → Prop) (t : T) (b : β) : Prop := ∃ a u, t = a ++ u ∧ 10 ∉ a ∧ P u b ∧ ∀ a' u', t = a' ++ u' → 10 ∉ a' → a.length < a'.length → ∀ b', ¬P u' b'
theorem last_iff {β : Type} {P : T → β → Prop} {f : T → Option β} (h : ∀ u b, P u b ↔ f u = some b) : ∀ {t b}, Last P t b ↔ lastAt f t = some b
  | [], b => by
    refine ⟨fun ⟨a, u, e, _, q, _⟩ => ?_, fun q => ⟨[], [], rfl, by simp, (h _ _).2 q, fun a' u' e _ n => ?_⟩⟩
    · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 e.symm; exact (h _ _).1 q
    · obtain ⟨rfl, _⟩ := List.append_eq_nil_iff.1 e.symm; cases n
  | c :: l, b => by
    have ih := fun b => last_iff h (t := l) (b := b)
    unfold lastAt
    by_cases hc : c = 10
    · subst hc; rw [if_pos rfl]; dsimp only
      constructor
      · rintro ⟨a, u, e, na, q, _⟩
        cases a with
        | nil => cases e; exact (h _ _).1 q
        | cons d a => cases e; simp at na
      · intro q
        refine ⟨[], _, rfl, by simp, (h _ _).2 q, fun a' u' e na n => ?_⟩
        cases a' with
        | nil => cases n
        | cons d a' => cases e; simp at na
    · rw [if_neg hc]
      cases k : lastAt f l with
      | some x =>
        obtain ⟨a, u, e, na, q, n⟩ := (ih x).2 k
        dsimp only
        constructor
        · rintro ⟨a2, u2, e2, na2, q2, n2⟩
          cases a2 with
          | nil => exact absurd q (n2 (c :: a) u (by rw [e]; rfl) (by simp [na]; exact fun h => hc h.symm) (by simp) x)
          | cons d a2 =>
            obtain ⟨rfl, e3⟩ := List.cons.inj e2
            rw [← k]; exact (ih b).1 ⟨a2, u2, e3, fun m => na2 (by simp [m]), q2, fun a' u' e' na' n' => n2 (c :: a') u' (by rw [e']; rfl) (by simp [na']; exact fun h => hc h.symm) (by simpa using n')⟩
        · intro z; cases z
          refine ⟨c :: a, u, by rw [e]; rfl, by simp [na]; exact fun h => hc h.symm, q, fun a' u' e' na' n' => ?_⟩
          cases a' with
          | nil => cases n'
          | cons d a' => obtain ⟨rfl, e3⟩ := List.cons.inj e'; exact n a' u' e3 (fun m => na' (by simp [m])) (by simpa using n')
      | none =>
        dsimp only
        have no : ∀ b, ¬Last P l b := fun b q => by rw [(ih b).1 q] at k; cases k
        constructor
        · rintro ⟨a2, u2, e2, na2, q2, n2⟩
          cases a2 with
          | nil => cases e2; exact (h _ _).1 q2
          | cons d a2 =>
            obtain ⟨rfl, e3⟩ := List.cons.inj e2
            exact absurd ⟨a2, u2, e3, fun m => na2 (by simp [m]), q2, fun a' u' e' na' n' => n2 (c :: a') u' (by rw [e']; rfl) (by simp [na']; exact fun h => hc h.symm) (by simpa using n')⟩ (no b)
        · intro q
          refine ⟨[], _, rfl, by simp, (h _ _).2 q, fun a' u' e' na' n' b' p => ?_⟩
          cases a' with
          | nil => cases n'
          | cons d a' =>
            obtain ⟨rfl, e3⟩ := List.cons.inj e'
            have p' := (h _ _).1 p
            -- the search in l finds something, at this place or behind it
            have some_ : ∀ (a0 : T) (l0 u0 : T), l0 = a0 ++ u0 → 10 ∉ a0 → f u0 = some b' → ∃ x, lastAt f l0 = some x := by
              intro a0
              induction a0 with
              | nil =>
                intro l0 u0 e0 _ p0
                have e1 : l0 = u0 := e0
                subst e1
                cases l0 with
                | nil => exact ⟨_, p0⟩
                | cons d l0 =>
                  unfold lastAt; split
                  · exact ⟨_, rfl⟩
                  · exact ⟨_, p0⟩
              | cons d a0 ih0 =>
                intro l0 u0 e0 na0 p0
                subst e0
                obtain ⟨x, hx⟩ := ih0 _ u0 rfl (fun m => na0 (by simp [m])) p0
                rw [List.cons_append]; unfold lastAt; rw [if_neg (fun h => na0 (by simp [h])), hx]; exact ⟨x, rfl⟩
            obtain ⟨x, hx⟩ := some_ a' l u' e3 (fun m => na' (by simp [m])) p'
            rw [hx] at k; cases k

/-! ### 150, 227, 229 and 257 -/
def digit (c : Nat) : Bool := decide (48 ≤ c ∧ c ≤ 57)
def smallA (c : Nat) : Nat := if 65 ≤ c ∧ c ≤ 90 then c + 32 else c
/-- ` (d bytes)` stands at the front of u, where the letters may be capital ones. -/
def BytesOf (u d : T) : Prop := ∃ b r, u = 32 :: 40 :: (d ++ (b ++ r)) ∧ d ≠ [] ∧ (∀ c ∈ d, digit c = true) ∧ b.map smallA = cs " bytes)"
def bytesOf (u : T) : Option T := match u with
  | 32 :: 40 :: r => if r.takeWhile digit ≠ [] ∧ ((r.dropWhile digit).take 7).map smallA = cs " bytes)" then some (r.takeWhile digit) else none
  | _ => none
theorem bytesOf_iff {u d} : BytesOf u d ↔ bytesOf u = some d := by
  constructor
  · rintro ⟨b, r, rfl, hd, h, hb⟩
    have l7 : b.length = 7 := by have := congrArg List.length hb; simpa [cs] using this
    have e := run_split digit (a := d) (b := b ++ r) h (fun c hc => by
      match b, l7 with | x :: b, _ => cases hc; have this : smallA c = 32 := (List.cons.inj hb).1; unfold smallA at this; refine decide_eq_false fun q => ?_; split at this <;> omega)
    show (if _ then _ else _) = _
    rw [e.1, e.2, if_pos ⟨hd, by rw [← l7, List.take_left', hb]; rfl⟩]
  · intro h; unfold bytesOf at h; split at h
    · split at h
      · rename_i r q; cases h
        refine ⟨(r.dropWhile digit).take 7, (r.dropWhile digit).drop 7, by rw [List.take_append_drop, List.takeWhile_append_dropWhile], q.1, fun c hc => ?_, q.2⟩
        obtain ⟨a, b, e, ha, hb⟩ := run_has digit r
        rw [e, (run_split digit ha hb).1] at hc; exact ha c hc
      · cases h
    · cases h
/-- The size d in t, for the pattern 150 .* \((\d+) bytes\): the last one of the line, and a blank and any characters stand between 150 and the blank before the bracket. -/
def SizeIn (t d : T) : Prop := ∃ u, t = cs "150 " ++ u ∧ Last BytesOf u d
def sizeIn (t : T) : Option T := match t with | 49 :: 53 :: 48 :: 32 :: u => lastAt bytesOf u | _ => none
theorem sizeIn_iff {t d} : SizeIn t d ↔ sizeIn t = some d := by
  constructor
  · rintro ⟨u, rfl, h⟩; exact (last_iff (P := BytesOf) (f := bytesOf) fun _ _ => bytesOf_iff).1 h
  · intro h; unfold sizeIn at h; split at h
    · exact ⟨_, rfl, (last_iff (P := BytesOf) (f := bytesOf) fun _ _ => bytesOf_iff).2 h⟩
    · cases h
/-- t begins with the texts of digits l, with one comma between two of them, and no digit comes behind the last. -/
def Commas : List T → T → Prop
  | [], _ => False
  | [d], t => ∃ r, t = d ++ r ∧ d ≠ [] ∧ (∀ c ∈ d, digit c = true) ∧ ∀ c, r.head? = some c → digit c = false
  | d :: e :: l, t => ∃ r, t = d ++ 44 :: r ∧ d ≠ [] ∧ (∀ c ∈ d, digit c = true) ∧ Commas (e :: l) r
def commas : Nat → T → Option (List T)
  | 0, _ => none
  | 1, t => if t.takeWhile digit = [] then none else some [t.takeWhile digit]
  | n + 2, t => if t.takeWhile digit = [] then none else match t.dropWhile digit with | 44 :: r => (commas (n + 1) r).map (t.takeWhile digit :: ·) | _ => none
theorem commas_iff : ∀ {n t l}, (l.length = n ∧ Commas l t) ↔ commas n t = some l
  | 0, t, l => ⟨fun ⟨a, b⟩ => (by cases List.eq_nil_of_length_eq_zero a; exact b.elim), fun h => by cases h⟩
  | 1, t, l => by
    unfold commas
    constructor
    · rintro ⟨a, b⟩
      match l, a, b with
      | [d], _, ⟨r, e, h0, h1, h2⟩ => rw [e, (run_split digit h1 h2).1, if_neg h0]
    · intro h; split at h
      · cases h
      · rename_i q; cases h
        obtain ⟨a, b, rfl, ha, hb⟩ := run_has digit t
        rw [(run_split digit ha hb).1] at q ⊢; exact ⟨rfl, b, rfl, q, ha, hb⟩
  | n + 2, t, l => by
    unfold commas
    constructor
    · rintro ⟨a, b⟩
      match l, a, b with
      | d :: e :: l, a, ⟨r, e', h0, h1, h2⟩ =>
        have k := run_split digit (b := 44 :: r) h1 (fun c h => by cases h; rfl)
        rw [e', k.1, k.2, if_neg h0]
        show (commas (n + 1) r).map _ = _
        rw [commas_iff.1 ⟨by simpa using a, h2⟩]; rfl
    · intro h; split at h
      · cases h
      · rename_i q
        obtain ⟨a, b, rfl, ha, hb⟩ := run_has digit t
        have k := run_split digit ha hb
        rw [k.1] at q; rw [k.1, k.2] at h; split at h
        · rename_i r
          cases z : commas (n + 1) r with
          | none => rw [z] at h; cases h
          | some l' =>
            rw [z] at h; cases h
            obtain ⟨h1, h2⟩ := commas_iff.2 z
            match l', h1, h2 with
            | e :: l', h1, h2 => exact ⟨by simpa using h1, r, rfl, q, ha, h2⟩
        · cases h
/-- The first place of t with six numbers -/
def SixIn (t : T) (l : List T) : Prop := First (fun u l => l.length = 6 ∧ Commas l u) t l
theorem sixIn_iff {t l} : SixIn t l ↔ firstAt (commas 6) t = some l := first_iff (P := fun (u : T) (l : List T) => l.length = 6 ∧ Commas l u) (f := commas 6) fun _ _ => commas_iff
def cutAt (c : Nat) (t : T) : Option (T × T) := match t.dropWhile (· != c) with | _ :: r => some (t.takeWhile (· != c), r) | [] => none
theorem cutAt_iff {c t p q} : cutAt c t = some (p, q) ↔ t = p ++ c :: q ∧ c ∉ p := by
  constructor
  · intro h
    obtain ⟨a, b, rfl, ha, hb⟩ := run_has (· != c) t
    have k := run_split (· != c) ha hb
    unfold cutAt at h; rw [k.1, k.2] at h
    cases b with
    | nil => cases h
    | cons d b => have : d = c := by simpa using hb d rfl
                  subst this; cases h; exact ⟨rfl, fun m => by have := ha _ m; simp at this⟩
  · rintro ⟨rfl, n⟩
    have k := run_split (· != c) (a := p) (b := c :: q) (fun d hd => by simp; rintro rfl; exact n hd) (fun d hd => by cases hd; simp)
    unfold cutAt; rw [k.1, k.2]
/-- The port p in t: between the first '(' and the first ')' behind it stands a character c, then two texts and p, each with c behind it and without c in it. -/
def PortIn (t p : T) : Prop := ∃ a c h i r, t = a ++ 40 :: ((c :: (h ++ c :: (i ++ c :: (p ++ [c])))) ++ 41 :: r) ∧ 40 ∉ a ∧ 41 ∉ c :: (h ++ c :: (i ++ c :: (p ++ [c]))) ∧ c ∉ h ∧ c ∉ i ∧ c ∉ p
def portIn (t : T) : Option T := (cutAt 40 t).bind fun x => (cutAt 41 x.2).bind fun x => match x.1 with
  | [] => none
  | c :: m => (cutAt c m).bind fun x => (cutAt c x.2).bind fun x => (cutAt c x.2).bind fun x => if x.2 = [] then some x.1 else none
theorem portIn_iff {t p} : PortIn t p ↔ portIn t = some p := by
  constructor
  · rintro ⟨a, c, h, i, r, rfl, h1, h2, h3, h4, h5⟩
    unfold portIn
    rw [cutAt_iff.2 ⟨rfl, h1⟩, Option.bind_some, cutAt_iff.2 ⟨rfl, h2⟩, Option.bind_some]; dsimp only
    rw [cutAt_iff.2 ⟨rfl, h3⟩, Option.bind_some, cutAt_iff.2 ⟨rfl, h4⟩, Option.bind_some, cutAt_iff.2 ⟨rfl, h5⟩, Option.bind_some, if_pos rfl]
  · intro q0
    unfold portIn at q0
    obtain ⟨⟨a, x⟩, e1, q1⟩ := Option.bind_eq_some_iff.1 q0
    obtain ⟨⟨m, r⟩, e2, q2⟩ := Option.bind_eq_some_iff.1 q1
    clear q0 q1
    obtain ⟨rfl, n1⟩ := cutAt_iff.1 e1
    obtain ⟨rfl, n2⟩ := cutAt_iff.1 e2
    cases m with
    | nil => cases q2
    | cons c m =>
      dsimp only at q2
      obtain ⟨⟨h, x⟩, e3, q3⟩ := Option.bind_eq_some_iff.1 q2
      obtain ⟨⟨i, z⟩, e4, q4⟩ := Option.bind_eq_some_iff.1 q3
      obtain ⟨⟨p', l⟩, e5, q5⟩ := Option.bind_eq_some_iff.1 q4
      clear q2 q3 q4
      obtain ⟨rfl, n3⟩ := cutAt_iff.1 e3
      obtain ⟨rfl, n4⟩ := cutAt_iff.1 e4
      obtain ⟨rfl, n5⟩ := cutAt_iff.1 e5
      dsimp only at q5; split at q5
      · rename_i z; cases q5; cases z; exact ⟨a, c, h, i, r, rfl, n1, n2, n3, n4, n5⟩
      · cases q5
/-- The text with each quotation mark twice -/
def doubled (d : T) : T := d.flatMap fun c => if c = 34 then [34, 34] else [c]
/-- The name d at the front of t: with its marks twice, up to a single one or the end -/
def NameIn (t d : T) : Prop := ∃ r, t = doubled d ++ r ∧ (r = [] ∨ ∃ r', r = 34 :: r' ∧ r'.head? ≠ some 34)
def nameIn : T → T
  | [] => []
  | [c] => if c = 34 then [] else [c]
  | c :: d :: r => if c = 34 then (if d = 34 then 34 :: nameIn r else []) else c :: nameIn (d :: r)
theorem nameIn_at : ∀ d r, (r = [] ∨ ∃ r', r = 34 :: r' ∧ r'.head? ≠ some 34) → nameIn (doubled d ++ r) = d
  | [], r, h => by
    rcases h with rfl | ⟨r', rfl, h⟩
    · rfl
    · cases r' with
      | nil => rfl
      | cons x r' => show (if _ then _ else _) = _; rw [if_pos rfl, if_neg (fun e => h (by rw [e]; rfl))]
  | c :: d, r, h => by
    have ih := nameIn_at d r h
    by_cases hc : c = 34
    · subst hc; show nameIn (34 :: 34 :: (doubled d ++ r)) = _; unfold nameIn; rw [if_pos rfl, if_pos rfl, ih]
    · have e : doubled (c :: d) ++ r = c :: (doubled d ++ r) := by unfold doubled; simp [hc]
      rw [e]; cases k : doubled d ++ r with
      | nil => rw [k] at ih; unfold nameIn; rw [if_neg hc, ← ih]; rfl
      | cons x l => rw [k] at ih; unfold nameIn; rw [if_neg hc, ih]
theorem nameIn_has : ∀ t, NameIn t (nameIn t)
  | [] => ⟨[], rfl, .inl rfl⟩
  | [c] => by
    unfold nameIn; by_cases hc : c = 34
    · subst hc; rw [if_pos rfl]; exact ⟨[34], rfl, .inr ⟨[], rfl, by simp⟩⟩
    · rw [if_neg hc]; exact ⟨[], by unfold doubled; simp [hc], .inl rfl⟩
  | c :: d :: r => by
    unfold nameIn; by_cases hc : c = 34
    · subst hc; rw [if_pos rfl]; by_cases hd : d = 34
      · subst hd; rw [if_pos rfl]; obtain ⟨q, e, h⟩ := nameIn_has r
        exact ⟨q, by conv => lhs; rw [e]
                     rfl, h⟩
      · rw [if_neg hd]; exact ⟨34 :: d :: r, rfl, .inr ⟨d :: r, rfl, by simpa using hd⟩⟩
    · rw [if_neg hc]; obtain ⟨q, e, h⟩ := nameIn_has (d :: r)
      refine ⟨q, ?_, h⟩
      conv => lhs; rw [e]
      unfold doubled; simp [hc]
theorem nameIn_iff {t d} : NameIn t d ↔ d = nameIn t := ⟨fun ⟨r, e, h⟩ => by rw [e, nameIn_at d r h], fun h => h ▸ nameIn_has t⟩
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft
