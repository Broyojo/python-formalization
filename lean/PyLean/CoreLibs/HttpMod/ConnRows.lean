import PyLean.CoreLibs.HttpMod.Conn
import PyLean.CoreLibs.HttpMod.ReadRows

/-! What the functions of a connection do before a request: names, checks, closing, sending, connecting. Lib/http/client.py, CPython 3.15.2. -/

namespace PyLean.CoreLibs.HttpMod

open PyLean PyLean.CoreLibs.Cli
set_option linter.unusedSectionVars false

/-! ### Names and checks -/

section
variable {U σ β : Type}

/-- The last `c` of `s`: `a` is before it, and `b`, without another one, after it. -/
def LastSplit (c : Nat) (s a b : PStr) : Prop := s = a ++ c :: b ∧ c ∉ b
theorem lastSplit_of_mem (c : Nat) : ∀ s : PStr, c ∈ s → ∃ a b, LastSplit c s a b
  | [], h => by simp at h
  | x :: l, h => by
    by_cases hl : c ∈ l
    · obtain ⟨a, b, h1, h2⟩ := lastSplit_of_mem c l hl
      exact ⟨x :: a, b, by simp [h1], h2⟩
    · have : c = x := by simpa [hl] using h
      exact ⟨[], l, by simp [this], hl⟩
theorem rfind_split (c : Nat) (a b : PStr) (h : c ∉ b) : rfind c (a ++ c :: b) = a.length := by
  unfold rfind
  rw [if_pos (by simp)]
  have : (a ++ c :: b).reverse.takeWhile (· ≠ c) = b.reverse := by
    rw [List.reverse_append, List.reverse_cons, List.append_assoc, List.takeWhile_append_of_pos (by intro x hx; simp only [List.mem_reverse] at hx; simp only [ne_eq, decide_not, Bool.not_eq_true', decide_eq_false_iff_not]; rintro rfl; exact h hx)]
    simp
  rw [this]; simp; omega
theorem rfind_none (c : Nat) (s : PStr) (h : c ∉ s) : rfind c s = -1 := by unfold rfind; rw [if_neg h]
/-- Brackets around a name go: the first character is `[` and the last is `]`. -/
def unbracket (h : PStr) : PStr := if h.head? = some 91 ∧ h.getLast? = some 93 then (h.drop 1).dropLast else h
/-- `_get_hostport(host, port)`. A port that is given is taken, and the host is not looked at for one. Else, if a ':' comes after the last ']', the text after the last ':' is the port, as `int` reads it: nothing is the default port, and what is no number an InvalidURL. Else the default port. In every case brackets around the host go. -/
def HostportIs (dflt : Int) (i : PStr × Option Int) (s : σ) (R : Out (Exc U) σ β) (k : PStr × Int → σ → Prop) : Prop := match i.2 with
  | some p => k (unbracket i.1, p) s
  | none => (∀ a b, LastSplit 58 i.1 a b → 93 ∉ b → match intOfStr b with
        | some p => k (unbracket a, p) s
        | none => if b = [] then k (unbracket a, dflt) s else Raises R "InvalidURL" (cs "nonnumeric port: '" ++ b ++ cs "'") s) ∧
      ((¬ ∃ a b, LastSplit 58 i.1 a b ∧ 93 ∉ b) → k (unbracket i.1, dflt) s)
theorem hostport_iff (dflt : Int) (i : PStr × Option Int) (s : σ) (R : Out (Exc U) σ β) (k : PStr × Int → σ → Prop) : HostportIs dflt i s R k ↔ Then (hostport dflt i.1 i.2 s) R k := by
  obtain ⟨h, _ | p⟩ := i
  rotate_left
  · unfold HostportIs hostport; dsimp only; stepsR; exact Iff.rfl
  unfold HostportIs hostport; dsimp only; rw [then_bind]
  by_cases hc : ∃ a b, LastSplit 58 h a b ∧ 93 ∉ b
  · obtain ⟨a, b, ⟨rfl, hb⟩, hj⟩ := hc
    have hi := rfind_split 58 a b hb
    have hj' : rfind 93 (a ++ 58 :: b) < a.length := by
      by_cases m : 93 ∈ a
      · obtain ⟨x, y, h1, h2⟩ := lastSplit_of_mem 93 a m
        subst h1
        have := rfind_split 93 x (y ++ 58 :: b) (by simp [h2, hj])
        simp only [List.append_assoc, List.cons_append] at this ⊢
        rw [this]; simp; omega
      · rw [rfind_none _ _ (by simp [m, hj])]; omega
    have uniq : ∀ a' b', LastSplit 58 (a ++ 58 :: b) a' b' → a' = a ∧ b' = b := by
      rintro a' b' ⟨e, h'⟩
      have l : a'.length = a.length := by
        have := rfind_split 58 a' b' h'
        rw [← e, hi] at this; omega
      have := List.append_inj e l.symm
      exact ⟨this.1.symm, by have h2 := this.2; simp at h2; exact h2.symm⟩
    have e1 : (a ++ 58 :: b).drop ((a.length : Int) + 1).toNat = b := by
      have : ((a.length : Int) + 1).toNat = a.length + 1 := by omega
      rw [this, List.drop_append]; simp
    have e2 : (a ++ 58 :: b).take ((a.length : Int)).toNat = a := by simp
    rw [then_ite, hi, if_pos hj', then_bind, e1, e2]
    have : ((∀ a' b', LastSplit 58 (a ++ 58 :: b) a' b' → 93 ∉ b' → match intOfStr b' with
        | some p => k (unbracket a', p) s
        | none => if b' = [] then k (unbracket a', dflt) s else Raises R "InvalidURL" (cs "nonnumeric port: '" ++ b' ++ cs "'") s) ∧
      ((¬ ∃ a' b', LastSplit 58 (a ++ 58 :: b) a' b' ∧ 93 ∉ b') → k (unbracket (a ++ 58 :: b), dflt) s)) ↔ match intOfStr b with
        | some p => k (unbracket a, p) s
        | none => if b = [] then k (unbracket a, dflt) s else Raises R "InvalidURL" (cs "nonnumeric port: '" ++ b ++ cs "'") s := by
      constructor
      · exact fun g => g.1 a b ⟨rfl, hb⟩ hj
      · refine fun g => ⟨fun a' b' h1 _ => ?_, fun g' => absurd ⟨a, b, ⟨rfl, hb⟩, hj⟩ g'⟩
        obtain ⟨rfl, rfl⟩ := uniq a' b' h1; exact g
    rw [this]
    cases intOfStr b with
    | some p => dsimp only; stepsR; exact Iff.rfl
    | none => dsimp only; stepsR; exact Iff.rfl
  · have hle : ¬ rfind 58 h > rfind 93 h := by
      intro g
      by_cases m : 58 ∈ h
      · obtain ⟨a, b, h1, h2⟩ := lastSplit_of_mem 58 h m
        refine hc ⟨a, b, ⟨h1, h2⟩, fun hb => ?_⟩
        obtain ⟨x, y, h3, h4⟩ := lastSplit_of_mem 93 b hb
        have e1 := rfind_split 58 a b h2
        have e2 := rfind_split 93 (a ++ 58 :: x) y h4
        rw [h1, e1] at g
        rw [h3] at g
        simp only [List.append_assoc, List.cons_append] at e2
        rw [e2] at g; simp at g; omega
      · rw [rfind_none _ _ m] at g
        by_cases m' : 93 ∈ h
        · obtain ⟨a, b, h1, h2⟩ := lastSplit_of_mem 93 h m'
          rw [h1, rfind_split 93 a b h2] at g; omega
        · rw [rfind_none _ _ m'] at g; omega
    rw [then_ite, if_neg hle, then_pure, then_pure]
    constructor
    · exact fun g => g.2 hc
    · exact fun g => ⟨fun a b h1 h2 => absurd ⟨a, b, h1, h2⟩ hc, fun _ => g⟩
/-- `_wrap_ipv6(ip)`: brackets around bytes with a ':' that do not begin with '['. -/
def Wrap6 (f : Bytes → Bytes) : Prop := ∀ ip, f ip = if 58 ∈ ip ∧ ip.head? ≠ some 91 then [91] ++ ip ++ [93] else ip
theorem wrap6_is : Wrap6 wrap6 := by
  intro ip; rfl
/-- `_strip_ipv6_iface(b)`: without '%' the same bytes. Else what is before the first '%', with a ']'; if that does not begin with '[' an AssertionError, whose text is the `repr` of it. -/
def Strip6Is (b : Bytes) (s : σ) (R : Out (Exc U) σ β) (k : Bytes → σ → Prop) : Prop :=
  (37 ∉ b → k b s) ∧ ∀ h t, b = h ++ 37 :: t → 37 ∉ h → if h.head? = some 91 then k (h ++ [93]) s else Raises R "AssertionError" (brepr h) s
theorem strip6_iff (b : Bytes) (s : σ) (R : Out (Exc U) σ β) (k : Bytes → σ → Prop) : Strip6Is b s R k ↔ Then (strip6 b s) R k := by
  unfold Strip6Is strip6
  show _ ↔ Then ((if 37 ∈ b then if (b.takeWhile (· ≠ 37)).head? = some 91 then pure (b.takeWhile (· ≠ 37) ++ [93]) else errH "AssertionError" (brepr (b.takeWhile (· ≠ 37))) else pure b : XM (Exc U) σ Bytes) s) R k
  by_cases h : 37 ∈ b
  · obtain ⟨x, y, rfl, hx⟩ : ∃ x y, b = x ++ 37 :: y ∧ 37 ∉ x := by
      obtain ⟨x, y, h1, h2⟩ := List.eq_append_cons_of_mem h
      exact ⟨x, y, h1, h2⟩
    have e : (x ++ 37 :: y).takeWhile (· ≠ 37) = x := by
      rw [List.takeWhile_append_of_pos (by intro z hz; simp only [ne_eq, decide_not, Bool.not_eq_true', decide_eq_false_iff_not]; rintro rfl; exact hx hz)]; simp
    rw [if_pos h, e, then_ite, then_pure, then_errH]
    constructor
    · exact fun g => g.2 x y rfl hx
    · refine fun g => ⟨fun n => absurd h n, fun x' y' e' hx' => ?_⟩
      have : x' = x := by
        have e2 := congrArg (List.takeWhile (· ≠ 37)) e'
        rw [e, List.takeWhile_append_of_pos (by intro z hz; simp only [ne_eq, decide_not, Bool.not_eq_true', decide_eq_false_iff_not]; rintro rfl; exact hx' hz)] at e2
        simpa using e2.symm
      subst this; exact g
  · rw [if_neg h, then_pure]
    exact ⟨fun g => g.1 h, fun g => ⟨fun _ => g, fun x y e _ => absurd (by rw [e]; simp) h⟩⟩
/-- A check of a text: the first character for which `bad` holds raises, with the text and this character in the message. -/
def CheckIs (bad : Nat → Prop) (cls what : String) (t : PStr) (s : σ) (R : Out (Exc U) σ β) (k : Unit → σ → Prop) : Prop :=
  ((∀ c ∈ t, ¬ bad c) → k () s) ∧ ∀ a c b, t = a ++ c :: b → bad c → (∀ x ∈ a, ¬ bad x) → Raises R cls (cs what ++ cs " can't contain control characters. " ++ repr t ++ cs " (found at least " ++ repr [c] ++ cs ")") s
theorem check_iff (p : Nat → Bool) (bad : Nat → Prop) (hp : ∀ c, p c = true ↔ bad c) (cls what : String) (t : PStr) (s : σ) (R : Out (Exc U) σ β) (k : Unit → σ → Prop) :
    CheckIs bad cls what t s R k ↔ Then ((match t.find? p with
      | some c => errH cls (cs what ++ cs " can't contain control characters. " ++ repr t ++ cs " (found at least " ++ repr [c] ++ cs ")")
      | none => pure () : XM (Exc U) σ Unit) s) R k := by
  unfold CheckIs
  cases h : t.find? p with
  | none =>
    have n : ∀ c ∈ t, ¬ bad c := fun c hc => by have := List.find?_eq_none.1 h c hc; rwa [hp] at this
    dsimp only; rw [then_pure]
    exact ⟨fun g => g.1 n, fun g => ⟨fun _ => g, fun a c b e hc _ => absurd hc (n c (by rw [e]; simp))⟩⟩
  | some c =>
    obtain ⟨hc, a, b, e, ha⟩ := List.find?_eq_some_iff_append.1 h
    have ha' : ∀ x ∈ a, ¬ bad x := fun x hx g => by have := ha x hx; rw [(hp x).2 g] at this; simp at this
    dsimp only; rw [then_errH]
    constructor
    · exact fun g => g.2 a c b e ((hp c).1 hc) ha'
    · refine fun g => ⟨fun n => absurd ((hp c).1 hc) (n c (by rw [e]; simp)), fun a' c' b' e' h1 h2 => ?_⟩
      have : t.find? p = some c' := List.find?_eq_some_iff_append.2 ⟨(hp c').2 h1, a', b', e', fun x hx => by
        have := h2 x hx; rw [← hp] at this; simpa using this⟩
      rw [h] at this; cases this; exact g
/-- `_validate_method`: no character up to U+001F. A space, DEL and what is not ASCII pass. -/
def MethodIs : PStr → σ → Out (Exc U) σ β → (Unit → σ → Prop) → Prop := CheckIs (fun c => c ≤ 31) "ValueError" "method"
theorem method_iff (t : PStr) (s : σ) (R : Out (Exc U) σ β) (k : Unit → σ → Prop) : MethodIs t s R k ↔ Then (checkMethod t s) R k := check_iff (fun c => c ≤ 31) _ (by simp) _ _ t s R k
/-- `_validate_path` and `_validate_host`: no character up to the space, and no DEL. -/
def UrlIs : PStr → σ → Out (Exc U) σ β → (Unit → σ → Prop) → Prop := CheckIs (fun c => c ≤ 32 ∨ c = 127) "InvalidURL" "URL"
theorem url_iff (t : PStr) (s : σ) (R : Out (Exc U) σ β) (k : Unit → σ → Prop) : UrlIs t s R k ↔ Then (checkUrl t s) R k := check_iff (fun c => c ≤ 32 || c = 127) _ (by simp) _ _ t s R k
/-- `s.encode(codec)` for ASCII and Latin-1: the characters are the bytes; the first run of characters beyond the codec is in the text of the UnicodeEncodeError. -/
def EncodeIs (codec : String) (limit : Nat) (reason : PStr → PStr) (t : PStr) (s : σ) (R : Out (Exc U) σ β) (k : Bytes → σ → Prop) : Prop :=
  ((∀ c ∈ t, c < limit) → k t s) ∧ ∀ a b d, t = a ++ b ++ d → (∀ c ∈ a, c < limit) → b ≠ [] → (∀ c ∈ b, ¬ c < limit) → (∀ c ∈ d.head?, c < limit) →
    Raises R "UnicodeEncodeError" (encText codec t a.length (a.length + b.length) (reason b)) s
theorem mem_takeWhile {p : Nat → Bool} {c : Nat} : ∀ {l : List Nat}, c ∈ l.takeWhile p → p c = true
  | [], h => by simp at h
  | x :: l, h => by
    by_cases hx : p x = true
    · rw [List.takeWhile_cons_of_pos hx] at h
      rcases List.mem_cons.1 h with rfl | h
      · exact hx
      · exact mem_takeWhile h
    · rw [List.takeWhile_cons_of_neg hx] at h; simp at h
theorem head_dropWhile {p : Nat → Bool} {c : Nat} : ∀ {l : List Nat}, (l.dropWhile p).head? = some c → p c = false
  | [], h => by simp at h
  | x :: l, h => by
    by_cases hx : p x = true
    · rw [List.dropWhile_cons_of_pos hx] at h; exact head_dropWhile h
    · rw [List.dropWhile_cons_of_neg hx] at h; simp at h; subst h; simpa using hx
theorem dropWhile_nil {p : Nat → Bool} : ∀ {l : List Nat}, l.dropWhile p = [] ↔ ∀ c ∈ l, p c = true
  | [] => by simp
  | x :: l => by
    by_cases hx : p x = true
    · rw [List.dropWhile_cons_of_pos hx, dropWhile_nil]; simp [hx]
    · rw [List.dropWhile_cons_of_neg hx]; simp [hx]
theorem badRun_none {limit : Nat} {t : PStr} (h : ∀ c ∈ t, c < limit) : badRun limit t = none := by
  unfold badRun; have : t.dropWhile (· < limit) = [] := dropWhile_nil.2 (by simpa using h)
  simp [this]
theorem badRun_some {limit : Nat} {a b d : PStr} (ha : ∀ c ∈ a, c < limit) (hb : b ≠ []) (hb' : ∀ c ∈ b, ¬ c < limit) (hd : ∀ c ∈ d.head?, c < limit) : badRun limit (a ++ b ++ d) = some (a.length, a.length + b.length) := by
  obtain ⟨x, l, rfl⟩ : ∃ x l, b = x :: l := by cases b with | nil => exact absurd rfl hb | cons x l => exact ⟨x, l, rfl⟩
  have e : (a ++ (x :: l) ++ d).dropWhile (· < limit) = x :: l ++ d := by
    rw [List.append_assoc, List.dropWhile_append_of_pos (by simpa using ha)]
    have := hb' x (by simp); simp [this]
  have e2 : (x :: l ++ d).takeWhile (fun c => !(decide (c < limit))) = x :: l := by
    rw [List.takeWhile_append_of_pos (by simpa using hb')]
    cases d with
    | nil => simp
    | cons y d => have := hd y (by simp); simp [this]
  unfold badRun; dsimp only; rw [e, e2]; simp
theorem run_exists (limit : Nat) (t : PStr) (h : ¬ ∀ c ∈ t, c < limit) : ∃ a b d, t = a ++ b ++ d ∧ (∀ c ∈ a, c < limit) ∧ b ≠ [] ∧ (∀ c ∈ b, ¬ c < limit) ∧ ∀ c ∈ d.head?, c < limit := by
  refine ⟨t.takeWhile (· < limit), (t.dropWhile (· < limit)).takeWhile (fun c => !(decide (c < limit))), (t.dropWhile (· < limit)).dropWhile (fun c => !(decide (c < limit))), by simp [List.takeWhile_append_dropWhile], ?_, ?_, ?_, ?_⟩
  · intro c hc; simpa using mem_takeWhile hc
  · intro e
    cases g : t.dropWhile (· < limit) with
    | nil => exact h (by simpa using dropWhile_nil.1 g)
    | cons x l =>
      have := head_dropWhile (l := t) (p := (· < limit)) (c := x) (by rw [g]; rfl)
      rw [g, List.takeWhile_cons_of_pos (by simpa using this)] at e; simp at e
  · intro c hc; simpa using mem_takeWhile hc
  · intro c hc; simpa using head_dropWhile hc
theorem encode_iff (codec : String) (limit : Nat) (reason : PStr → PStr) (t : PStr) (s : σ) (R : Out (Exc U) σ β) (k : Bytes → σ → Prop) : EncodeIs codec limit reason t s R k ↔
    Then ((lift (match badRun limit t with | none => .ok t | some (i, j) => .error (.py "UnicodeEncodeError" (encText codec t i j (reason ((t.drop i).take (j - i))))))
      : XM (Exc U) σ Bytes) s) R k := by
  unfold EncodeIs
  by_cases h : ∀ c ∈ t, c < limit
  · rw [badRun_none h]; dsimp only; rw [then_lift_ok]
    refine ⟨fun g => g.1 h, fun g => ⟨fun _ => g, ?_⟩⟩
    rintro a b d rfl _ hb hb' _
    obtain ⟨x, l, rfl⟩ : ∃ x l, b = x :: l := by cases b with | nil => exact absurd rfl hb | cons x l => exact ⟨x, l, rfl⟩
    exact absurd (h x (by simp)) (hb' x (by simp))
  · obtain ⟨a, b, d, rfl, h1, h2, h3, h4⟩ := run_exists limit t h
    have e (a b d : PStr) : ((a ++ b ++ d).drop a.length).take (a.length + b.length - a.length) = b := by simp [List.append_assoc]
    rw [badRun_some h1 h2 h3 h4]; dsimp only; rw [then_lift_error, e]
    refine ⟨fun g => g.2 a b d rfl h1 h2 h3 h4, fun g => ⟨fun n => absurd n h, fun a' b' d' e' h1' h2' h3' h4' => ?_⟩⟩
    have r1 := badRun_some h1 h2 h3 h4
    have r2 := badRun_some h1' h2' h3' h4'
    rw [← e', r1] at r2
    simp only [Option.some.injEq, Prod.mk.injEq] at r2
    have la : a.length = a'.length := r2.1
    have lb : b.length = b'.length := by omega
    have hb : b = b' := by
      have x := e a b d; rw [e', la, lb, e a' b' d'] at x; exact x.symm
    subst hb
    unfold Raises; rw [← la]; exact g
/-- The reason of a codec. -/
def ordinal (limit : Nat) (_ : PStr) : PStr := cs "ordinal not in range(" ++ intText limit ++ cs ")"
/-- `_encode_request(request)`: ASCII. -/
def EncodeRequestIs : PStr → σ → Out (Exc U) σ β → (Bytes → σ → Prop) → Prop := EncodeIs "ascii" 128 (ordinal 128)
theorem ascii_iff (t : PStr) (s : σ) (R : Out (Exc U) σ β) (k : Bytes → σ → Prop) : EncodeIs "ascii" 128 (ordinal 128) t s R k ↔ Then ((lift (ascii t) : XM (Exc U) σ Bytes) s) R k := by
  rw [encode_iff]; unfold ascii encodeAs ordinal; cases badRun 128 t <;> rfl
theorem latin1_iff (t : PStr) (s : σ) (R : Out (Exc U) σ β) (k : Bytes → σ → Prop) : EncodeIs "latin-1" 256 (ordinal 256) t s R k ↔ Then ((lift (latin1 t) : XM (Exc U) σ Bytes) s) R k := by
  rw [encode_iff]; unfold latin1 encodeAs ordinal; cases badRun 256 t <;> rfl
/-- `_encode(data, name)`: Latin-1; the reason of the exception names `name`, with capitals, and the first 20 characters of the `repr` of what cannot be encoded, and says what to do. -/
def EncodeNamedIs (i : PStr × PStr) : σ → Out (Exc U) σ β → (Bytes → σ → Prop) → Prop := EncodeIs "latin-1" 256 (fun bad => (UnicodeObj.doTitle i.2).res ++ cs " (" ++ (repr bad).take 20 ++ cs ") is not valid Latin-1. Use " ++ i.2 ++
  cs ".encode('utf-8') if you want to send it encoded in UTF-8.") i.1
theorem encodeNamed_iff (i : PStr × PStr) (s : σ) (R : Out (Exc U) σ β) (k : Bytes → σ → Prop) : EncodeNamedIs i s R k ↔ Then (encodeNamed i.1 i.2 s) R k := by
  unfold EncodeNamedIs encodeNamed; rw [encode_iff]; cases badRun 256 i.1 <;> rfl
end

/-- A legal header name: at least one byte, no ':', CR or LF, and no white space at the start. -/
def NameLegal (b : Bytes) : Prop := (∃ c l, b = c :: l ∧ ¬ (c = 32 ∨ (9 ≤ c ∧ c ≤ 13))) ∧ ∀ c ∈ b, c ≠ 58 ∧ c ≠ 13 ∧ c ≠ 10
theorem nameLegal_iff (b : Bytes) : NameLegal b ↔ legalName b = true := by
  unfold NameLegal
  cases b with
  | nil => simp [legalName]
  | cons c l =>
    simp only [legalName, asciiWs, List.cons.injEq, List.mem_cons, forall_eq_or_imp, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not, List.all_eq_true, and_assoc]
    constructor
    · rintro ⟨⟨c', l', h⟩, h2, h3, h4, h5⟩
      obtain ⟨e1, e2, h1⟩ := h
      subst e1; subst e2
      refine ⟨h2, ?_, ?_, h5⟩ <;> omega
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨⟨c, l, rfl, rfl, by omega⟩, h1, by omega, by omega, h4⟩
/-- An illegal header value: a LF that no space or tab follows, or a CR that no space, tab or LF follows. -/
def ValueIllegal (b : Bytes) : Prop := ∃ x y, (b = x ++ 10 :: y ∧ ∀ c ∈ y.head?, c ≠ 32 ∧ c ≠ 9) ∨ (b = x ++ 13 :: y ∧ ∀ c ∈ y.head?, c ≠ 32 ∧ c ≠ 9 ∧ c ≠ 10)
theorem valueIllegal_iff : ∀ b : Bytes, ValueIllegal b ↔ illegalValue b = true
  | [] => by simp [ValueIllegal, illegalValue]
  | c :: l => by
    have ih := valueIllegal_iff l
    unfold illegalValue
    simp only [Bool.or_eq_true, ← ih]
    have h1 : (∀ x ∈ l.head?, x ≠ 32 ∧ x ≠ 9) ↔ (l.head? = some 32 || l.head? = some 9 : Bool) = false := by cases l <;> simp
    have h2 : (∀ x ∈ l.head?, x ≠ 32 ∧ x ≠ 9 ∧ x ≠ 10) ↔ ((l.head? = some 32 || l.head? = some 9) || l.head? = some 10 : Bool) = false := by cases l <;> simp [and_assoc]
    constructor
    · rintro ⟨x, y, ⟨e, h⟩ | ⟨e, h⟩⟩
      · cases x with
        | nil => obtain ⟨rfl, rfl⟩ : c = 10 ∧ l = y := by simpa using e
                 left; left; simp only [h1.1 h]; simp
        | cons z x => right; exact ⟨x, y, .inl ⟨by simpa using (List.cons.inj e).2, h⟩⟩
      · cases x with
        | nil => obtain ⟨rfl, rfl⟩ : c = 13 ∧ l = y := by simpa using e
                 left; right; have := h2.1 h; simp only [this]; simp
        | cons z x => right; exact ⟨x, y, .inr ⟨by simpa using (List.cons.inj e).2, h⟩⟩
    · rintro ((h | h) | ⟨x, y, h⟩)
      · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
        exact ⟨[], l, .inl ⟨by simp [h.1], h1.2 h.2⟩⟩
      · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
        exact ⟨[], l, .inr ⟨by simp [h.1], h2.2 h.2⟩⟩
      · refine ⟨c :: x, y, ?_⟩
        rcases h with ⟨e, h⟩ | ⟨e, h⟩
        · exact .inl ⟨by simp [e], h⟩
        · exact .inr ⟨by simp [e], h⟩

end PyLean.CoreLibs.HttpMod
