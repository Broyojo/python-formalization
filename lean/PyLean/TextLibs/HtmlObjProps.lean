import PyLean.TextLibs.HtmlObj
import PyLean.TextLibs.HtmlProps

/-!
`html.escape`, `_replace_charref` and `html.unescape` (`HtmlObj.lean`): the result for every argument. Each `..Spec` is a statement
about any function `F` of the type of the mirror, and `.._unique` says that only one function satisfies it; `HtmlObjWrong.lean`
refutes wrong ones.
-/

namespace PyLean.TextLibs.Html

open PyLean

variable {σ α β : Type}

/-! ### `escape` -/

/-- `replace` for the listed characters, one call after the other, up to the first that raises. -/
def replaces (w : EWorld σ α β) : List (Nat × String) → Val α → σ → Py (Val α) × σ
  | [], v, s => (.ok v, s)
  | (c, t) :: l, v, s =>
    match callReplace w v c (codes t) s with
    | (.error e, s) => (.error e, s)
    | (.ok v, s) => replaces w l v s

/-- What `escape` writes for the character `c`; `q` is the truth of `quote`. -/
def entity (q : Bool) (c : Nat) : List Nat :=
  if c = 0x26 then codes "&amp;"
  else if c = 0x3c then codes "&lt;"
  else if c = 0x3e then codes "&gt;"
  else if c = 0x22 ∧ q = true then codes "&quot;"
  else if c = 0x27 ∧ q = true then codes "&#x27;"
  else [c]

abbrev EscapeFn := ∀ {σ α β : Type}, EWorld σ α β → Val α → Option β → σ → Py (Val α) × σ

def EscapeSpec (F : EscapeFn) : Prop :=
  ∀ (σ α β : Type) (w : EWorld σ α β) (q : Option β) (s : σ),
    -- a `str`: every character on its own, once the truth of `quote` is known
    (∀ t : List Nat,
      (∀ e s', quoteTruth w q s = (.error e, s') → F w (.str t) q s = (.error e, s')) ∧
      (∀ b s', quoteTruth w q s = (.ok b, s') → F w (.str t) q s = (.ok (.str (t.flatMap (entity b))), s'))) ∧
    -- any object: three calls of `replace`, the truth of `quote`, and two more calls when it is true
    (∀ v : Val α,
      (∀ e s1, replaces w [(0x26, "&amp;"), (0x3c, "&lt;"), (0x3e, "&gt;")] v s = (.error e, s1) → F w v q s = (.error e, s1)) ∧
      (∀ v1 s1, replaces w [(0x26, "&amp;"), (0x3c, "&lt;"), (0x3e, "&gt;")] v s = (.ok v1, s1) →
        (∀ e s2, quoteTruth w q s1 = (.error e, s2) → F w v q s = (.error e, s2)) ∧
        (∀ s2, quoteTruth w q s1 = (.ok false, s2) → F w v q s = (.ok v1, s2)) ∧
        (∀ s2, quoteTruth w q s1 = (.ok true, s2) → F w v q s = replaces w [(0x22, "&quot;"), (0x27, "&#x27;")] v1 s2)))

/-- `bytes`, and the builtin types that have no `replace`: the error of the first call, and `quote` is not looked at. -/
def EscapeBuiltin (F : EscapeFn) : Prop :=
  ∀ (σ β : Type) (truth : β → σ → Py Bool × σ) (q : Option β) (s : σ),
    F ⟨fun a _ _ s => (.error (builtinReplace a), s), truth⟩ (.obj .bytes) q s =
      (.error (.typeError "a bytes-like object is required, not 'str'"), s) ∧
    ∀ c : String, F ⟨fun a _ _ s => (.error (builtinReplace a), s), truth⟩ (.obj (.noReplace c)) q s =
      (.error (.named "AttributeError" ("'" ++ c ++ "' object has no attribute 'replace'")), s)

def EscapeAny : Prop := EscapeSpec @escapeO ∧ EscapeBuiltin @escapeO

theorem c_amp : codes "&amp;" = eAmp := by decide +kernel
theorem c_lt : codes "&lt;" = eLt := by decide +kernel
theorem c_gt : codes "&gt;" = eGt := by decide +kernel
theorem c_quot : codes "&quot;" = eQuot := by decide +kernel
theorem c_apos : codes "&#x27;" = eApos := by decide +kernel

theorem escape_eq_flatMap (t : List Nat) (b : Bool) : escape t b = t.flatMap (entity b) := by
  induction t with
  | nil => cases b <;> rfl
  | cons c r ih =>
    rw [escape_cons, ih, List.flatMap_cons]
    congr 1
    simp only [escF, entity, c_amp, c_lt, c_gt, c_quot, c_apos]
    cases b <;> simp

theorem escapeO_str (w : EWorld σ α β) (t : List Nat) (q : Option β) (s : σ) :
    escapeO w (.str t) q s = match quoteTruth w q s with
      | (.error e, s) => (.error e, s)
      | (.ok b, s) => (.ok (.str (escape t b)), s) := by
  simp only [escapeO, callReplace]
  rcases quoteTruth w q s with ⟨e | b, s'⟩
  · rfl
  · cases b <;> simp [escape]

theorem escapeSpec_escapeO : EscapeSpec @escapeO := by
  intro σ α β w q s
  refine ⟨fun t => ⟨fun e s' h => ?_, fun b s' h => ?_⟩, fun v => ?_⟩
  · rw [escapeO_str, h]
  · rw [escapeO_str, h, ← escape_eq_flatMap]
  · simp only [replaces, c_amp, c_lt, c_gt, c_quot, c_apos, escapeO]
    rcases callReplace w v 38 eAmp s with ⟨e | v, s⟩
    · simp
    dsimp only
    rcases callReplace w v 60 eLt s with ⟨e | v, s⟩
    · simp
    dsimp only
    rcases callReplace w v 62 eGt s with ⟨e | v, s⟩
    · simp
    dsimp only
    simp only [Prod.mk.injEq, reduceCtorEq, false_and, false_implies, implies_true, Except.ok.injEq, true_and, and_imp]
    rintro v1 s1 rfl rfl
    refine ⟨fun e s2 h => by rw [h], fun s2 h => by rw [h], fun s2 h => ?_⟩
    rw [h]
    dsimp only
    rcases callReplace w _ 34 eQuot s2 with ⟨e | v, s⟩
    · rfl
    dsimp only
    rcases callReplace w v 39 eApos s with ⟨e | v, s⟩ <;> rfl

theorem escapeAny_proven : EscapeAny :=
  ⟨escapeSpec_escapeO, fun _ _ _ _ _ => ⟨rfl, fun _ => rfl⟩⟩

theorem escape_unique {F : EscapeFn} (hF : EscapeSpec F) (w : EWorld σ α β) (v : Val α) (q : Option β) (s : σ) :
    F w v q s = escapeO w v q s := by
  have f := (hF σ α β w q s).2 v
  have g := (escapeSpec_escapeO σ α β w q s).2 v
  rcases h : replaces w [(0x26, "&amp;"), (0x3c, "&lt;"), (0x3e, "&gt;")] v s with ⟨e | v1, s1⟩
  · exact (f.1 e s1 h).trans (g.1 e s1 h).symm
  · have f := f.2 v1 s1 h
    have g := g.2 v1 s1 h
    rcases h2 : quoteTruth w q s1 with ⟨e | b, s2⟩
    · exact (f.1 e s2 h2).trans (g.1 e s2 h2).symm
    · cases b with
      | false => exact (f.2.1 s2 h2).trans (g.2.1 s2 h2).symm
      | true => exact (f.2.2 s2 h2).trans (g.2.2 s2 h2).symm

/-! ### `_replace_charref` -/

/-- The characters for 0x80 to 0x9f: those of windows-1252, and the control itself where that has none. -/
def win1252 : List Nat := codes "€\x81‚ƒ„…†‡ˆ‰Š‹Œ\x8dŽ\x8f\x90‘’“”•–—˜™š›œ\x9džŸ"

/-- The text for a number: U+FFFD for 0, a surrogate and a number that is too large; `win1252`; nothing for the other controls (but
tab, line feed, form feed and carriage return) and the noncharacters; else the character. -/
def charOf (n : Int) : Py (List Nat) :=
  if n < 0 then .error (.valueError "chr() arg not in range(0x110000)")
  else if n = 0 ∨ (0xD800 ≤ n ∧ n ≤ 0xDFFF) ∨ 0x10FFFF < n then .ok [0xFFFD]
  else if 0x80 ≤ n ∧ n ≤ 0x9f then .ok (win1252[(n - 0x80).toNat]?.toList)
  else if n ≤ 8 ∨ n = 0xb ∨ (0xe ≤ n ∧ n ≤ 0x1f) ∨ n = 0x7f ∨ (0xFDD0 ≤ n ∧ n ≤ 0xFDEF) ∨ 0xFFFE ≤ n % 0x10000 then .ok []
  else .ok [n.toNat]

/-- The text for a name `g`: that of `g` in the table; else that of its longest proper prefix of two or more characters that is
there, and the rest of `g`; else `&` and `g`. -/
def NameText (T : Table) (g out : List Nat) : Prop :=
  T g = some out ∨
  (T g = none ∧ ∃ y v, 2 ≤ y ∧ y < g.length ∧ T (g.take y) = some v ∧ out = v ++ g.drop y ∧ ∀ z, y < z → z < g.length → T (g.take z) = none) ∨
  (T g = none ∧ (∀ z, 2 ≤ z → z < g.length → T (g.take z) = none) ∧ out = 38 :: g)

/-- `int` applied, and `charOf` of the number. -/
def viaInt (r : Py Int) : Py (List Nat) := r.bind charOf

abbrev CharrefFn := ∀ {σ : Type}, Table → IntFn → (σ → Py (List Nat) × σ) → σ → Py (List Nat) × σ

def CharrefSpec (F : CharrefFn) : Prop :=
  ∀ (σ : Type) (T : Table) (int : IntFn) (group : σ → Py (List Nat) × σ) (s s' : σ),
    (∀ e, group s = (.error e, s') → F T int group s = (.error e, s')) ∧
    (∀ g, group s = (.ok g, s') →
      (g = [] ∨ g = codes "#" → F T int group s = (.error (.indexError "string index out of range"), s')) ∧
      (g ≠ [] → g.head? ≠ some 35 → ∃ out, NameText T g out ∧ F T int group s = (.ok out, s')) ∧
      (∀ (x : Nat) (ds : List Nat) (k : Nat), ds.getLast? ≠ some 59 →
        (x = 120 ∨ x = 88 → g = 35 :: x :: ds ++ List.replicate k 59 → F T int group s = (viaInt (int 16 ds), s')) ∧
        (ds.head? ≠ some 120 → ds.head? ≠ some 88 → ds ++ List.replicate k 59 ≠ [] → g = 35 :: ds ++ List.replicate k 59 →
          F T int group s = (viaInt (int 10 ds), s'))))

/-- The numeric references that `_charref` finds, with the builtin `int`: `#`, `x` or `X` for hexadecimal, one or more digits, at
most one `;`. -/
def CharrefDigits (F : CharrefFn) : Prop :=
  ∀ (σ : Type) (T : Table) (L : Nat) (int : IntFn), IntLaw L int → ∀ (ds semi : List Nat) (s : σ), ds ≠ [] → semi = [] ∨ semi = [59] →
    ((∀ d ∈ ds, isDigit d = true) → F T int (fun s => (.ok (35 :: ds ++ semi), s)) s =
      (if L ≠ 0 ∧ ds.length > L then .error (tooLong L ds.length) else charOf (valueOf 10 ds), s)) ∧
    ((∀ d ∈ ds, isHex d = true) → ∀ x, x = 120 ∨ x = 88 → F T int (fun s => (.ok (35 :: x :: ds ++ semi), s)) s = (charOf (valueOf 16 ds), s))

def CharrefAny : Prop := CharrefSpec @replaceCharrefO ∧ CharrefDigits @replaceCharrefO

theorem lookup_none_of : ∀ (l : List (Nat × Nat)) (n : Nat), (∀ p ∈ l, p.1 ≠ n) → l.lookup n = none
  | [], _, _ => rfl
  | (a, b) :: l, n, h => by
    have h1 : (n == a) = false := by simpa using fun e : n = a => h (a, b) (by simp) e.symm
    simp only [List.lookup, h1]
    exact lookup_none_of l n fun p hp => h p (List.mem_cons_of_mem _ hp)

theorem keys_of : ∀ p ∈ invalidCharrefs, p.1 = 0 ∨ p.1 = 13 ∨ (0x80 ≤ p.1 ∧ p.1 ≤ 0x9f) := by decide

theorem table_1252 : ∀ i : Fin 32, (invalidCharrefs.lookup (0x80 + i.val)).toList = win1252[i.val]?.toList ∧
    (invalidCharrefs.lookup (0x80 + i.val)).isSome = true := by decide +kernel

theorem other_iff (n : Nat) (h : n ≤ 0x10FFFF) : otherInvalid.contains n = true ↔ n = 0xb ∨ 0xFFFE ≤ n % 0x10000 := by
  simp only [otherInvalid, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq]
  omega

theorem numRefI_eq (n : Int) : numRefI n = charOf n := by
  by_cases h0 : n < 0
  · have h1 : ¬ ((0xD800 ≤ n ∧ n ≤ 0xDFFF) ∨ n > 0x10FFFF) := by omega
    have h2 : ¬ 0 ≤ n := by omega
    simp [numRefI, charOf, h0, h1, h2]
  · obtain ⟨m, rfl⟩ : ∃ m : Nat, n = m := ⟨n.toNat, by omega⟩
    simp only [numRefI, charOf, h0, if_false, Int.toNat_natCast]
    by_cases hz : m = 0
    · subst hz; simp [invalidCharrefs, List.lookup]
    by_cases hw : 0x80 ≤ m ∧ m ≤ 0x9f
    · obtain ⟨i, hi, rfl⟩ : ∃ i, i < 32 ∧ m = 0x80 + i := ⟨m - 0x80, by omega, by omega⟩
      obtain ⟨t1, t2⟩ := table_1252 ⟨i, hi⟩
      simp only at t1 t2
      have a1 : ¬ (((0x80 + i : Nat) : Int) = 0 ∨ (0xD800 ≤ ((0x80 + i : Nat) : Int) ∧ ((0x80 + i : Nat) : Int) ≤ 0xDFFF) ∨
        0x10FFFF < ((0x80 + i : Nat) : Int)) := by omega
      have a2 : 0x80 ≤ ((0x80 + i : Nat) : Int) ∧ ((0x80 + i : Nat) : Int) ≤ 0x9f := by omega
      have a3 : (((0x80 + i : Nat) : Int) - 0x80).toNat = i := by omega
      rw [if_neg a1, if_pos a2, a3, ← t1]
      cases hl : invalidCharrefs.lookup (0x80 + i) with
      | none => rw [hl] at t2; simp at t2
      | some c => rfl
    · by_cases h13 : m = 13
      · subst h13; simp [invalidCharrefs, List.lookup]
      · have hl : invalidCharrefs.lookup m = none := lookup_none_of _ _ fun p hp => by
          have := keys_of p hp; omega
        rw [hl]
        have a2 : ¬ (0x80 ≤ (m : Int) ∧ (m : Int) ≤ 0x9f) := by omega
        simp only [if_neg a2]
        by_cases hs : (0xD800 ≤ (m : Int) ∧ (m : Int) ≤ 0xDFFF) ∨ (m : Int) > 0x10FFFF
        · rw [if_pos hs, if_pos (by omega)]
        · rw [if_neg hs, if_neg (by omega : ¬ ((m : Int) = 0 ∨ (0xD800 ≤ (m : Int) ∧ (m : Int) ≤ 0xDFFF) ∨ 0x10FFFF < (m : Int)))]
          have ho := other_iff m (by omega)
          have : (0 ≤ (m : Int) ∧ invalidCodepoint m = true) ↔ ((m : Int) ≤ 8 ∨ (m : Int) = 0xb ∨ (0xe ≤ (m : Int) ∧ (m : Int) ≤ 0x1f) ∨
              (m : Int) = 0x7f ∨ (0xFDD0 ≤ (m : Int) ∧ (m : Int) ≤ 0xFDEF) ∨ 0xFFFE ≤ (m : Int) % 0x10000) := by
            simp only [invalidCodepoint, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ho]
            omega
          simp only [this]

theorem prefixT_none (T : Table) (s : List Nat) : ∀ x, prefixLoopT T s x = none → ∀ y, 2 ≤ y → y ≤ x → T (s.take y) = none
  | 0, _, y, h1, h2 => by omega
  | 1, _, y, h1, h2 => by omega
  | x + 2, h, y, h1, h2 => by
    simp only [prefixLoopT] at h
    split at h
    · simp at h
    · rename_i hl
      by_cases hy : y = x + 2
      · subst hy; exact hl
      · exact prefixT_none T s (x + 1) h y h1 (by omega)

theorem prefixT_some (T : Table) (s : List Nat) : ∀ x r, prefixLoopT T s x = some r → ∃ y v, 2 ≤ y ∧ y ≤ x ∧
    T (s.take y) = some v ∧ r = v ++ s.drop y ∧ ∀ z, y < z → z ≤ x → T (s.take z) = none
  | 0, r, h => by simp [prefixLoopT] at h
  | 1, r, h => by simp [prefixLoopT] at h
  | x + 2, r, h => by
    simp only [prefixLoopT] at h
    split at h
    · rename_i v hl
      simp only [Option.some.injEq] at h
      exact ⟨x + 2, v, by omega, by omega, hl, h.symm, fun z h1 h2 => by omega⟩
    · rename_i hl
      obtain ⟨y, v, h1, h2, h3, h4, h5⟩ := prefixT_some T s (x + 1) r h
      refine ⟨y, v, h1, by omega, h3, h4, fun z hz hz2 => ?_⟩
      by_cases he : z = x + 2
      · subst he; exact hl
      · exact h5 z hz (by omega)

theorem nameText_ref (T : Table) (g : List Nat) : NameText T g (namedRefT T g) := by
  unfold NameText namedRefT
  cases hl : T g with
  | some v => exact .inl rfl
  | none =>
    right
    cases hp : prefixLoopT T g (g.length - 1) with
    | some r =>
      obtain ⟨y, v, h1, h2, h3, h4, h5⟩ := prefixT_some T g _ r hp
      exact .inl ⟨rfl, y, v, h1, by omega, h3, h4, fun z h6 h7 => h5 z h6 (by omega)⟩
    | none => exact .inr ⟨rfl, fun z h1 h2 => prefixT_none T g _ hp z h1 (by omega), rfl⟩

theorem nameText_fun {T : Table} {g a b : List Nat} (ha : NameText T g a) (hb : NameText T g b) : a = b := by
  rcases ha with ha | ⟨h0, y, v, h1, h2, h3, h4, h5⟩ | ⟨h0, h1, h2⟩ <;>
    rcases hb with hb | ⟨k0, y', v', k1, k2, k3, k4, k5⟩ | ⟨k0, k1, k2⟩
  · rw [ha] at hb; exact Option.some.inj hb
  · rw [ha] at k0; cases k0
  · rw [ha] at k0; cases k0
  · rw [hb] at h0; cases h0
  · have : y = y' := by
      rcases Nat.lt_trichotomy y y' with h | h | h
      · rw [h5 y' h k2] at k3; cases k3
      · exact h
      · rw [k5 y h h2] at h3; cases h3
    subst this
    rw [h3] at k3
    cases k3
    rw [h4, k4]
  · rw [k1 y h1 h2] at h3; cases h3
  · rw [hb] at h0; cases h0
  · rw [h1 y' k1 k2] at k3; cases k3
  · rw [h2, k2]

theorem rstrip_semis (ds : List Nat) (k : Nat) (h : ds.getLast? ≠ some 59) : rstripSemi (ds ++ List.replicate k 59) = ds := by
  have hk : ∀ (k : Nat) (l : List Nat), (List.replicate k 59 ++ l).dropWhile (· == 59) = l.dropWhile (· == 59) := by
    intro k l
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, List.dropWhile_cons, ih]
  have hd : ds.reverse.dropWhile (· == 59) = ds.reverse := by
    cases he : ds.reverse with
    | nil => rfl
    | cons x t =>
      have : ds.getLast? = some x := by rw [← List.head?_reverse, he]; rfl
      have hx : x ≠ 59 := by rintro rfl; exact h this
      simp [List.dropWhile_cons, hx]
  simp [rstripSemi, hk, hd]

theorem viaInt_eq (r : Py Int) : (match r with | .error e => .error e | .ok n => numRefI n) = viaInt r := by
  cases r <;> simp [viaInt, Except.bind, numRefI_eq]

theorem replaceGroup_num (T : Table) (int : IntFn) (c : Nat) (r : List Nat) :
    replaceGroup T int (35 :: c :: r) = viaInt (if c = 120 ∨ c = 88 then int 16 (rstripSemi r) else int 10 (rstripSemi (c :: r))) := by
  rw [← viaInt_eq]; rfl

theorem replaceGroup_hex (T : Table) (int : IntFn) (x : Nat) (ds : List Nat) (k : Nat) (hx : x = 120 ∨ x = 88) (h : ds.getLast? ≠ some 59) :
    replaceGroup T int (35 :: x :: ds ++ List.replicate k 59) = viaInt (int 16 ds) := by
  have : 35 :: x :: ds ++ List.replicate k 59 = 35 :: x :: (ds ++ List.replicate k 59) := rfl
  rw [this, replaceGroup_num, if_pos hx, rstrip_semis ds k h]

theorem replaceGroup_dec (T : Table) (int : IntFn) (ds : List Nat) (k : Nat) (h : ds.getLast? ≠ some 59) (h1 : ds.head? ≠ some 120)
    (h2 : ds.head? ≠ some 88) (hne : ds ++ List.replicate k 59 ≠ []) :
    replaceGroup T int (35 :: ds ++ List.replicate k 59) = viaInt (int 10 ds) := by
  have : 35 :: ds ++ List.replicate k 59 = 35 :: (ds ++ List.replicate k 59) := rfl
  rw [this]
  have hr := rstrip_semis ds k h
  cases ds with
  | nil =>
    cases k with
    | zero => exact absurd rfl hne
    | succ k =>
      rw [List.nil_append, List.replicate_succ] at hr ⊢
      rw [replaceGroup_num, if_neg (by decide), hr]
  | cons c r =>
    rw [List.cons_append] at hr ⊢
    rw [replaceGroup_num, if_neg (by simpa using ⟨by simpa using h1, by simpa using h2⟩), hr]

theorem replaceGroup_name (T : Table) (int : IntFn) (g : List Nat) (h0 : g ≠ []) (h : g.head? ≠ some 35) :
    replaceGroup T int g = .ok (namedRefT T g) := by
  cases g with
  | nil => exact absurd rfl h0
  | cons c r =>
    have hc : c ≠ 35 := by simpa using h
    unfold replaceGroup
    split <;> first | rfl | simp_all

theorem c_hash : codes "#" = [35] := by decide +kernel

theorem charrefSpec_mirror : CharrefSpec @replaceCharrefO := by
  intro σ T int group s s'
  refine ⟨fun e h => by simp only [replaceCharrefO, h], fun g h => ?_⟩
  have key : replaceCharrefO T int group s = (replaceGroup T int g, s') := by simp only [replaceCharrefO, h]
  rw [key, c_hash]
  refine ⟨?_, fun h0 h1 => ⟨_, nameText_ref T g, by rw [replaceGroup_name T int g h0 h1]⟩, fun x ds k hl => ⟨?_, ?_⟩⟩
  · rintro (rfl | rfl) <;> rfl
  · rintro hx rfl
    rw [replaceGroup_hex T int x ds k hx hl]
  · rintro h1 h2 h3 rfl
    rw [replaceGroup_dec T int ds k hl h1 h2 h3]

theorem last_ne (p : Nat → Bool) (hp : p 59 = false) (ds : List Nat) (h : ∀ d ∈ ds, p d = true) : ds.getLast? ≠ some 59 := by
  intro e
  have := h 59 (List.mem_of_getLast? e)
  rw [hp] at this; cases this

theorem semi_rep {semi : List Nat} (h : semi = [] ∨ semi = [59]) : ∃ k, semi = List.replicate k 59 := by
  rcases h with rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩

theorem dec_group {T : Table} {L : Nat} {int : IntFn} (hi : IntLaw L int) {ds semi : List Nat} (h0 : ds ≠ []) (hs : semi = [] ∨ semi = [59])
    (hd : ∀ d ∈ ds, isDigit d = true) : replaceGroup T int (35 :: ds ++ semi) =
      if L ≠ 0 ∧ ds.length > L then .error (tooLong L ds.length) else charOf (valueOf 10 ds) := by
  obtain ⟨k, rfl⟩ := semi_rep hs
  have hh : ∀ c, isDigit c = false → ds.head? ≠ some c := by
    intro c hc e
    have := hd c (List.mem_of_head? e)
    rw [hc] at this; cases this
  rw [replaceGroup_dec T int ds k (last_ne isDigit (by decide) ds hd) (hh _ (by decide)) (hh _ (by decide)) (by simp [h0]), (hi ds h0).1 hd]
  split <;> rfl

theorem hex_group {T : Table} {L : Nat} {int : IntFn} (hi : IntLaw L int) {ds semi : List Nat} (h0 : ds ≠ []) (hs : semi = [] ∨ semi = [59])
    (hd : ∀ d ∈ ds, isHex d = true) {x : Nat} (hx : x = 120 ∨ x = 88) :
    replaceGroup T int (35 :: x :: ds ++ semi) = charOf (valueOf 16 ds) := by
  obtain ⟨k, rfl⟩ := semi_rep hs
  rw [replaceGroup_hex T int x ds k hx (last_ne isHex (by decide) ds hd), (hi ds h0).2 hd]
  rfl

theorem charrefAny_proven : CharrefAny := by
  refine ⟨charrefSpec_mirror, fun σ T L int hi ds semi s h0 hs => ⟨fun hd => ?_, fun hd x hx => ?_⟩⟩
  · simp only [replaceCharrefO, dec_group hi h0 hs hd]
  · simp only [replaceCharrefO, hex_group hi h0 hs hd hx]

/-- Every text ends in some number of `;`. -/
theorem semis_split (l : List Nat) : ∃ ds k, l = ds ++ List.replicate k 59 ∧ ds.getLast? ≠ some 59 := by
  induction h : l.length generalizing l with
  | zero => exact ⟨[], 0, by simpa using h, by simp⟩
  | succ n ih =>
    by_cases hl : l.getLast? = some 59
    · obtain ⟨m, rfl⟩ : ∃ m, l = m ++ [59] := by
        obtain ⟨m, hm⟩ := List.getLast?_eq_some_iff.1 hl
        exact ⟨m, hm⟩
      obtain ⟨ds, k, rfl, h2⟩ := ih m (by simpa using h)
      exact ⟨ds, k + 1, by rw [List.append_assoc, List.replicate_succ'], h2⟩
    · exact ⟨l, 0, by simp, hl⟩

theorem charref_unique {F : CharrefFn} (hF : CharrefSpec F) (T : Table) (int : IntFn) (group : σ → Py (List Nat) × σ) (s : σ) :
    F T int group s = replaceCharrefO T int group s := by
  rcases h : group s with ⟨e | g, s'⟩
  · exact ((hF σ T int group s s').1 e h).trans ((charrefSpec_mirror σ T int group s s').1 e h).symm
  · have f := (hF σ T int group s s').2 g h
    have m := (charrefSpec_mirror σ T int group s s').2 g h
    match g, f, m with
    | [], f, m => exact (f.1 (.inl rfl)).trans (m.1 (.inl rfl)).symm
    | c :: r, f, m =>
      by_cases hc : c = 35
      · subst hc
        cases r with
        | nil => exact (f.1 (.inr c_hash.symm)).trans (m.1 (.inr c_hash.symm)).symm
        | cons x r =>
          by_cases hx : x = 120 ∨ x = 88
          · obtain ⟨ds, k, rfl, h2⟩ := semis_split r
            exact ((f.2.2 x ds k h2).1 hx rfl).trans ((m.2.2 x ds k h2).1 hx rfl).symm
          · obtain ⟨ds, k, h1, h2⟩ := semis_split (x :: r)
            have hh : ds.head? = some x ∨ ds = [] := by
              cases ds with
              | nil => exact .inr rfl
              | cons a b => simp only [List.cons_append, List.cons.injEq] at h1; exact .inl (by rw [h1.1]; rfl)
            have a1 : ds.head? ≠ some 120 ∧ ds.head? ≠ some 88 := by
              rcases hh with e | rfl
              · rw [e]; simpa [not_or] using hx
              · simp
            have a2 : ds ++ List.replicate k 59 ≠ [] := by rw [← h1]; simp
            have a3 : 35 :: x :: r = 35 :: ds ++ List.replicate k 59 := by rw [h1]; rfl
            exact ((f.2.2 x ds k h2).2 a1.1 a1.2 a2 a3).trans ((m.2.2 x ds k h2).2 a1.1 a1.2 a2 a3).symm
      · obtain ⟨a, ha, e1⟩ := f.2.1 (by simp) (by simpa using hc)
        obtain ⟨b, hb, e2⟩ := m.2.1 (by simp) (by simpa using hc)
        exact e1.trans ((congrArg (fun x => (Except.ok x, s')) (nameText_fun ha hb)).trans e2.symm)

/-! ### `unescape` -/

/-- The characters that end a name: tab, line feed, form feed, space, `<`, `&`, `#`, `;`. -/
def nameEnd : List Nat := [9, 10, 12, 32, 60, 38, 35, 59]

/-- What `_charref` matches at an `&` followed by `r`: `r` is `g` and `rest`, and `g` is the prefix, the longest run it allows, and
the `;` if one follows. With the prefix `#` the run is of ASCII digits, with `#x` or `#X` of hexadecimal digits, and without a prefix
of at most 32 characters outside `nameEnd`; it is never empty. -/
def RefAt (r g rest : List Nat) : Prop :=
  ∃ pre run semi, g = pre ++ run ++ semi ∧ r = g ++ rest ∧ run ≠ [] ∧ (semi = [59] ∨ semi = [] ∧ rest.head? ≠ some 59) ∧
    ((pre = codes "#" ∧ (∀ c ∈ run, 48 ≤ c ∧ c ≤ 57) ∧ ∀ c, (semi ++ rest).head? = some c → ¬(48 ≤ c ∧ c ≤ 57)) ∨
     ((pre = codes "#x" ∨ pre = codes "#X") ∧ (∀ c ∈ run, c ∈ codes "0123456789abcdefABCDEF") ∧
       ∀ c, (semi ++ rest).head? = some c → c ∉ codes "0123456789abcdefABCDEF") ∨
     (pre = [] ∧ (∀ c ∈ run, c ∉ nameEnd) ∧ run.length ≤ 32 ∧
       (run.length = 32 ∨ ∀ c, (semi ++ rest).head? = some c → c ∈ nameEnd)))

/-- The text cut from left to right at the matches: a reference (without its `&`), or a character that begins none. -/
inductive Piece where
  | char (c : Nat)
  | ref (g : List Nat)
  deriving Repr, DecidableEq, Inhabited

inductive Cut : List Nat → List Piece → Prop where
  | nil : Cut [] []
  | char {c : Nat} {r : List Nat} {ps : List Piece} : (c = 38 → ∀ g rest, ¬RefAt r g rest) → Cut r ps → Cut (c :: r) (.char c :: ps)
  | ref {r g rest : List Nat} {ps : List Piece} : RefAt r g rest → Cut rest ps → Cut (38 :: r) (.ref g :: ps)

/-- The pieces, a reference replaced by what `repl` gives for it; the exception is that of the first reference with one. -/
def filled (repl : List Nat → Py (List Nat)) : List Piece → Py (List Nat)
  | [] => .ok []
  | .char c :: ps => (filled repl ps).map (c :: ·)
  | .ref g :: ps => (repl g).bind fun x => (filled repl ps).map (x ++ ·)

abbrev UnescapeFn := ∀ {σ : Type}, Table → IntFn → UArg σ → σ → Py URes × σ

def UnescapeSpec (F : UnescapeFn) : Prop :=
  ∀ (σ : Type) (T : Table) (int : IntFn) (s : σ),
    -- a `str`: the argument itself if it has no `&`, else the text with its references replaced
    (∀ t : List Nat, (38 ∉ t → F T int (.str t) s = (.ok .same, s)) ∧
      (38 ∈ t → ∀ ps, Cut t ps → F T int (.str t) s = ((filled (replaceGroup T int) ps).map .text, s))) ∧
    -- another object: `'&' in s` is asked, and when it is true `re` takes its text
    (∀ (contains : σ → Py Bool × σ) (view : View) (s' : σ),
      (∀ e, contains s = (.error e, s') → F T int (.obj contains view) s = (.error e, s')) ∧
      (contains s = (.ok false, s') → F T int (.obj contains view) s = (.ok .same, s')) ∧
      (contains s = (.ok true, s') →
        (∀ t ps, view = .text t → Cut t ps → F T int (.obj contains view) s = ((filled (replaceGroup T int) ps).map .text, s')) ∧
        (view = .buffer → F T int (.obj contains view) s = (.error (.typeError "cannot use a string pattern on a bytes-like object"), s')) ∧
        (∀ c, view = .other c → F T int (.obj contains view) s =
          (.error (.typeError ("expected string or bytes-like object, got '" ++ TypeObj.trunc 200 c ++ "'")), s'))))

/-- The statement, and that every text is cut in exactly one way. -/
def UnescapeAny : Prop := UnescapeSpec @unescapeO ∧ ∀ t, ∃ ps, Cut t ps ∧ ∀ ps', Cut t ps' → ps' = ps

theorem takeSpan_run (p : Nat → Bool) : ∀ (m : Nat) (a u : List Nat), (∀ x ∈ a, p x = true) → a.length ≤ m →
    (a.length = m ∨ ∀ c, u.head? = some c → p c = false) → takeSpan p m (a ++ u) = (a, u)
  | 0, a, u, _, h, _ => by
    have : a = [] := List.length_eq_zero_iff.1 (by omega)
    subst this; simp [takeSpan]
  | m + 1, [], u, _, _, h => by
    cases u with
    | nil => simp [takeSpan]
    | cons c u =>
      have : p c = false := by
        rcases h with h | h
        · simp at h
        · exact h c rfl
      simp [takeSpan, this]
  | m + 1, x :: a, u, hp, hl, h => by
    have ih := takeSpan_run p m a u (fun y hy => hp y (List.mem_cons_of_mem _ hy)) (by simpa using hl) (by
      rcases h with h | h
      · exact .inl (by simpa using h)
      · exact .inr h)
    simp [takeSpan, hp x (List.mem_cons_self ..), ih]

theorem takeSpan_max (p : Nat → Bool) : ∀ (m : Nat) (s : List Nat), (takeSpan p m s).1.length ≤ m ∧
    ((takeSpan p m s).1.length = m ∨ ∀ c, (takeSpan p m s).2.head? = some c → p c = false)
  | 0, s => by simp [takeSpan]
  | m + 1, [] => by simp [takeSpan]
  | m + 1, c :: r => by
    simp only [takeSpan]
    split
    · have := takeSpan_max p m r
      simpa using this
    · rename_i h
      refine ⟨by simp, .inr ?_⟩
      simpa using h

theorem optSemi_eq {b r : List Nat} (hb : b = [59] ∨ b = [] ∧ r.head? ≠ some 59) : optSemi (b ++ r) = (b, r) := by
  rcases hb with rfl | ⟨rfl, hr⟩
  · rfl
  · cases r with
    | nil => rfl
    | cons c r =>
      have hc : c ≠ 59 := by simpa using hr
      simp only [List.nil_append, optSemi]
      split
      · rename_i e; simp only [List.cons.injEq] at e; exact absurd e.1 hc
      · rfl

theorem optSemi_shape (u : List Nat) : (optSemi u).1 = [59] ∨ (optSemi u).1 = [] ∧ (optSemi u).2.head? ≠ some 59 := by
  unfold optSemi
  split
  · exact .inl rfl
  · rename_i hu
    refine .inr ⟨rfl, ?_⟩
    cases u with
    | nil => simp
    | cons c u =>
      simp only [List.head?_cons, ne_eq, Option.some.injEq]
      rintro rfl
      exact hu u rfl

theorem runSemi_iff (p : Nat → Bool) (m : Nat) (s g r : List Nat) : runSemi p m s = some (g, r) ↔
    ∃ a b, g = a ++ b ∧ s = a ++ b ++ r ∧ a ≠ [] ∧ (b = [59] ∨ b = [] ∧ r.head? ≠ some 59) ∧ (∀ x ∈ a, p x = true) ∧ a.length ≤ m ∧
      (a.length = m ∨ ∀ c, (b ++ r).head? = some c → p c = false) := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := takeSpan_spec p m s
    obtain ⟨h3, h4⟩ := takeSpan_max p m s
    generalize hx : takeSpan p m s = x at h1 h2 h3 h4
    obtain ⟨a, u⟩ := x
    simp only [runSemi, hx] at h
    split at h
    · simp at h
    · rename_i hne
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hs : (optSemi u).1 ++ (optSemi u).2 = u := (optSemi_spec u).1
      exact ⟨a, (optSemi u).1, rfl, by rw [List.append_assoc, hs]; exact h1.symm, by simpa using hne, optSemi_shape u, h2, h3,
        by rw [hs]; exact h4⟩
  · rintro ⟨a, b, rfl, rfl, hne, hb, hp, hl, hm⟩
    have h := takeSpan_run p m a (b ++ r) hp hl hm
    simp [runSemi, h, optSemi_eq hb, hne, List.append_assoc]

theorem digit_iff (c : Nat) : isDigit c = true ↔ 48 ≤ c ∧ c ≤ 57 := by simp [isDigit]

theorem digit_false (c : Nat) : isDigit c = false ↔ ¬(48 ≤ c ∧ c ≤ 57) := by
  rw [← digit_iff]; cases isDigit c <;> simp

theorem hex_iff (c : Nat) : isHex c = true ↔ c ∈ codes "0123456789abcdefABCDEF" := by
  have : codes "0123456789abcdefABCDEF" =
    [48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 97, 98, 99, 100, 101, 102, 65, 66, 67, 68, 69, 70] := by decide +kernel
  rw [this]
  simp only [isHex, isDigit, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false]
  omega

theorem hex_false (c : Nat) : isHex c = false ↔ c ∉ codes "0123456789abcdefABCDEF" := by
  rw [← hex_iff]; cases isHex c <;> simp

theorem name_iff (c : Nat) : nameChar c = true ↔ c ∉ nameEnd := by
  simp [nameChar, nameEnd, and_assoc]

theorem name_false (c : Nat) : nameChar c = false ↔ c ∈ nameEnd := by
  have := name_iff c
  cases h : nameChar c <;> simp_all

theorem matchRef_iff (r g rest : List Nat) : matchRef r = some (g, rest) ↔ RefAt r g rest := by
  have c2 : codes "#x" = [35, 120] := by decide +kernel
  have c3 : codes "#X" = [35, 88] := by decide +kernel
  unfold RefAt
  rw [c_hash, c2, c3]
  constructor
  · intro h
    unfold matchRef at h
    split at h
    · rename_i t
      split at h
      · rename_i g' r' he
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨a, b, rfl, rfl, h1, h2, h3, h4, h5⟩ := (runSemi_iff ..).1 he
        refine ⟨[35], a, b, by simp, by simp, h1, h2, .inl ⟨rfl, fun c hc => (digit_iff c).1 (h3 c hc), fun c hc => ?_⟩⟩
        rcases h5 with h5 | h5
        · have : b ++ r' = [] := List.length_eq_zero_iff.1 (by simp only [List.length_append] at h5 ⊢; omega)
          rw [this] at hc; cases hc
        · exact (digit_false c).1 (h5 c hc)
      · split at h
        · rename_i x u _
          split at h
          · rename_i hx
            split at h
            · rename_i g' r' he
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              obtain ⟨a, b, rfl, rfl, h1, h2, h3, h4, h5⟩ := (runSemi_iff ..).1 he
              refine ⟨[35, x], a, b, by simp, by simp, h1, h2, .inr (.inl ⟨by simpa using hx, fun c hc => (hex_iff c).1 (h3 c hc), fun c hc => ?_⟩)⟩
              rcases h5 with h5 | h5
              · have : b ++ r' = [] := List.length_eq_zero_iff.1 (by simp only [List.length_append] at h5 ⊢; omega)
                rw [this] at hc; cases hc
              · exact (hex_false c).1 (h5 c hc)
            · simp at h
          · simp at h
        · simp at h
    · obtain ⟨a, b, rfl, rfl, h1, h2, h3, h4, h5⟩ := (runSemi_iff ..).1 h
      refine ⟨[], a, b, by simp, by simp, h1, h2, .inr (.inr ⟨rfl, fun c hc => (name_iff c).1 (h3 c hc), h4, ?_⟩)⟩
      exact h5.imp id fun h5 c hc => (name_false c).1 (h5 c hc)
  · rintro ⟨pre, a, b, rfl, rfl, h1, h2, ⟨rfl, h3, h4⟩ | ⟨hp, h3, h4⟩ | ⟨rfl, h3, h4, h5⟩⟩
    · have := (runSemi_iff isDigit (a ++ b ++ rest).length (a ++ b ++ rest) (a ++ b) rest).2
        ⟨a, b, rfl, rfl, h1, h2, fun c hc => (digit_iff c).2 (h3 c hc), by simp only [List.length_append]; omega, .inr fun c hc => (digit_false c).2 (h4 c hc)⟩
      simp only [List.append_assoc, List.cons_append, List.nil_append] at this ⊢
      simp only [matchRef, this]
    · have := (runSemi_iff isHex (a ++ b ++ rest).length (a ++ b ++ rest) (a ++ b) rest).2
        ⟨a, b, rfl, rfl, h1, h2, fun c hc => (hex_iff c).2 (h3 c hc), by simp only [List.length_append]; omega, .inr fun c hc => (hex_false c).2 (h4 c hc)⟩
      obtain ⟨x, rfl, hx⟩ : ∃ x, pre = [35, x] ∧ (x = 120 ∨ x = 88) := by
        rcases hp with rfl | rfl
        · exact ⟨120, rfl, .inl rfl⟩
        · exact ⟨88, rfl, .inr rfl⟩
      simp only [List.append_assoc, List.cons_append, List.nil_append] at this ⊢
      have hd : runSemi isDigit (x :: (a ++ (b ++ rest))).length (x :: (a ++ (b ++ rest))) = none := by
        have : isDigit x = false := by rcases hx with rfl | rfl <;> decide
        simp [runSemi, takeSpan, this]
      have hx' : (x == 120 || x == 88) = true := by simpa using hx
      simp only [matchRef, hd, hx', if_true, this]
    · have := (runSemi_iff nameChar 32 (a ++ b ++ rest) (a ++ b) rest).2
        ⟨a, b, rfl, rfl, h1, h2, fun c hc => (name_iff c).2 (h3 c hc), h4, h5.imp id fun h5 c hc => (name_false c).2 (h5 c hc)⟩
      obtain ⟨c, u, rfl⟩ := List.exists_cons_of_ne_nil h1
      have hc : c ≠ 35 := by rintro rfl; exact h3 35 (List.mem_cons_self ..) (by decide)
      simp only [List.append_assoc, List.cons_append, List.nil_append] at this ⊢
      unfold matchRef
      split
      · rename_i e; simp only [List.cons.injEq] at e; exact absurd e.1 hc
      · exact this

theorem refAt_length {r g rest : List Nat} (h : RefAt r g rest) : rest.length ≤ r.length := by
  obtain ⟨_, _, _, _, h, _⟩ := h
  rw [h]; simp

theorem cut_total : ∀ (n : Nat) (t : List Nat), t.length ≤ n → ∃ ps, Cut t ps
  | _, [], _ => ⟨[], .nil⟩
  | 0, _ :: _, h => by simp at h
  | n + 1, c :: r, h => by
    simp only [List.length_cons] at h
    by_cases hx : c = 38 ∧ ∃ g rest, RefAt r g rest
    · obtain ⟨rfl, g, rest, hr⟩ := hx
      have := refAt_length hr
      obtain ⟨ps, hp⟩ := cut_total n rest (by omega)
      exact ⟨_, .ref hr hp⟩
    · obtain ⟨ps, hp⟩ := cut_total n r (by omega)
      exact ⟨_, .char (fun e g rest hr => hx ⟨e, g, rest, hr⟩) hp⟩

theorem refAt_fun {r g rest g' rest' : List Nat} (h : RefAt r g rest) (h' : RefAt r g' rest') : g = g' ∧ rest = rest' := by
  have a := (matchRef_iff ..).2 h
  have b := (matchRef_iff ..).2 h'
  rw [a] at b
  simpa using b

theorem cut_fun {t : List Nat} {ps ps' : List Piece} (h : Cut t ps) (h' : Cut t ps') : ps' = ps := by
  induction h generalizing ps' with
  | nil => cases h'; rfl
  | char h1 _ ih =>
    cases h' with
    | char _ h3 => rw [ih h3]
    | ref h3 _ => exact absurd h3 (h1 rfl _ _)
  | ref h1 _ ih =>
    cases h' with
    | char h3 _ => exact absurd h1 (h3 rfl _ _)
    | ref h3 h4 =>
      obtain ⟨rfl, rfl⟩ := refAt_fun h1 h3
      rw [ih h4]

theorem subWith_cut (repl : List Nat → Py (List Nat)) {t : List Nat} {ps : List Piece} (h : Cut t ps) :
    ∀ f, t.length < f → subWith repl f t = filled repl ps := by
  induction h with
  | nil => intro f hf; cases f with | zero => omega | succ f => rfl
  | @char c r ps h1 _ ih =>
    intro f hf
    cases f with
    | zero => omega
    | succ f =>
      have hm : (if c = 38 then matchRef r else none) = none := by
        split
        · rename_i hc
          cases hm : matchRef r with
          | none => rfl
          | some x => exact absurd ((matchRef_iff r x.1 x.2).1 hm) (h1 hc _ _)
        · rfl
      simp only [subWith, hm, filled, ih f (by simpa using hf)]
      cases filled repl ps <;> rfl
  | @ref r g rest ps h1 _ ih =>
    intro f hf
    cases f with
    | zero => omega
    | succ f =>
      have := refAt_length h1
      simp only [subWith, if_true, (matchRef_iff r g rest).2 h1, filled, ih f (by simp only [List.length_cons] at hf; omega)]
      cases repl g with
      | error e => rfl
      | ok x => cases filled repl ps <;> rfl

theorem subAll_cut (T : Table) (int : IntFn) {t : List Nat} {ps : List Piece} (h : Cut t ps) :
    subAll T int t = (filled (replaceGroup T int) ps).map .text := by
  simp only [subAll, subWith_cut _ h _ (Nat.lt_succ_self _)]
  cases filled (replaceGroup T int) ps <;> rfl

theorem unescapeSpec_mirror : UnescapeSpec @unescapeO := by
  intro σ T int s
  refine ⟨fun t => ⟨fun h => ?_, fun h ps hc => ?_⟩, fun contains view s' => ⟨fun e h => ?_, fun h => ?_, fun h => ⟨?_, ?_, ?_⟩⟩⟩
  · simp [unescapeO, h]
  · simp [unescapeO, h, subAll_cut T int hc]
  · simp only [unescapeO, h]
  · simp only [unescapeO, h]
  · rintro t ps rfl hc
    simp only [unescapeO, h, subAll_cut T int hc]
  · rintro rfl
    simp only [unescapeO, h]
  · rintro c rfl
    simp only [unescapeO, h]
    rfl

theorem unescapeAny_proven : UnescapeAny :=
  ⟨unescapeSpec_mirror, fun t => (cut_total _ t (Nat.le_refl _)).imp fun _ h => ⟨h, fun _ h' => cut_fun h h'⟩⟩

theorem unescape_unique {F : UnescapeFn} (hF : UnescapeSpec F) (T : Table) (int : IntFn) (a : UArg σ) (s : σ) :
    F T int a s = unescapeO T int a s := by
  have f := hF σ T int s
  have m := unescapeSpec_mirror σ T int s
  cases a with
  | str t =>
    by_cases h : 38 ∈ t
    · obtain ⟨ps, hc⟩ := cut_total _ t (Nat.le_refl _)
      exact ((f.1 t).2 h ps hc).trans ((m.1 t).2 h ps hc).symm
    · exact ((f.1 t).1 h).trans ((m.1 t).1 h).symm
  | obj contains view =>
    rcases h : contains s with ⟨e | b, s'⟩
    · exact ((f.2 contains view s').1 e h).trans ((m.2 contains view s').1 e h).symm
    · cases b with
      | false => exact ((f.2 contains view s').2.1 h).trans ((m.2 contains view s').2.1 h).symm
      | true =>
        have f := (f.2 contains view s').2.2 h
        have m := (m.2 contains view s').2.2 h
        cases view with
        | text t =>
          obtain ⟨ps, hc⟩ := cut_total _ t (Nat.le_refl _)
          exact (f.1 t ps rfl hc).trans (m.1 t ps rfl hc).symm
        | buffer => exact (f.2.1 rfl).trans (m.2.1 rfl).symm
        | other c => exact (f.2.2 c rfl).trans (m.2.2 c rfl).symm

end PyLean.TextLibs.Html
