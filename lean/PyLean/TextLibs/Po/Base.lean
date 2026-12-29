import PyLean.TextLibs.Im.Log

/-! Lib/poplib.py: what its functions are made of, in the frame of Pdb/Out.lean: attributes of self, words of bytes and texts, int() of bytes, the time stamp of the greeting -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Po

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs

/-- `self.n`; a missing one is an AttributeError with the name of the class of self, cut at 100 bytes. -/
def pop (n : String) : M V := ownA ("self." ++ n) "POP3"
def Pop {β : Type} (s : S) (n : String) (y : R β) (K : V → Prop) : Prop := Own s ("self." ++ n) "POP3" y K
theorem pop_iff {β : Type} {n : String} {w : World} {s : S} {y : R β} {K : V → Prop} {k : V → S → R β} (h : ∀ v, K v ↔ y = k v s) : Pop s n y K ↔ y = Then (pop n w s) k := own_iff h
theorem pop_self {n : String} {w : World} {s} {y : R V} : Pop s n y (fun v => y = (.ok v, s)) ↔ y = pop n w s := (pop_iff (w := w) (k := fun v s => (.ok v, s)) fun _ => Iff.rfl).trans (by rw [then_id])
def protoX (t : T) : X := builtinX "error_proto" [] t
/-- `raise error_proto(resp)` for a line of the server: the line itself is the argument of the exception, which the state shows as 'the refusal'. Its text is made when somebody asks for it, and is empty here. -/
def refused (resp : V) : M V := fun _ s => (.error (protoX []), s.put [(cs "the refusal", resp)])
/-- `print(label, repr(v))` -/
def shown (label : String) (v : V) : M V := do let t ← reprN 9 v; call "print" [st label, .str t]
def Shown (label : String) (v : V) (w : World) (s : S) (y : R V) : Prop := ReprN w y 9 v s fun t s => y = w.ask "print" [st label, .str t] s
theorem shown_iff {l v w s y} : Shown l v w s y ↔ y = shown l v w s := by unfold shown; rw [bind_run]; exact reprN_iff _ _ _ _ _ fun _ _ => Iff.rfl
/-- The same when self._debugging > 1 -/
def loud2 (label : String) (v : V) : M V := do ifV (← cmpM .gt (← pop "_debugging") (.int 1)) (shown label v) (return .none)
def Loud2 (label : String) (v : V) (w : World) (s : S) (y : R V) : Prop := Pop s "_debugging" y fun d => Got (CmpAt .gt d (.int 1) w s) y fun r s => IfV r w s y (Shown label v w · y) fun s => y = (.ok .none, s)
theorem loud2_iff {l v w s y} : Loud2 l v w s y ↔ y = loud2 l v w s := by unfold loud2; simp only [bind_run]; exact pop_iff fun _ => got_iff (fun _ => cmp_iff) fun _ _ => ifV_iff (fun _ => shown_iff) fun _ => Iff.rfl
/-- The same when self._debugging is true -/
def loud1 (label : String) (v : V) : M V := do ifV (← pop "_debugging") (shown label v) (return .none)
def Loud1 (label : String) (v : V) (w : World) (s : S) (y : R V) : Prop := Pop s "_debugging" y fun d => IfV d w s y (Shown label v w · y) fun s => y = (.ok .none, s)
theorem loud1_iff {l v w s y} : Loud1 l v w s y ↔ y = loud1 l v w s := by unfold loud1; simp only [bind_run]; exact pop_iff fun _ => ifV_iff (fun _ => shown_iff) fun _ => Iff.rfl

/-- `v != t` for bytes t of the source -/
def neRaw (v : V) (t : T) : M V := if known v = true then return .bool (decide (rawOf v ≠ some t)) else call "!=" [v, bytesV t]
def NeRaw (v : V) (t : T) (w : World) (s : S) (y : R V) : Prop := (known v = true → (rawOf v = some t → y = (.ok (.bool false), s)) ∧ (¬rawOf v = some t → y = (.ok (.bool true), s))) ∧ (¬known v = true → y = w.ask "!=" [v, bytesV t] s)
theorem neRaw_iff {v t w s y} : NeRaw v t w s y ↔ y = neRaw v t w s := by
  unfold neRaw; rw [ite_run]; refine if_iff ?_ Iff.rfl
  show _ ↔ y = (.ok (.bool (decide (rawOf v ≠ some t))), s)
  by_cases h : rawOf v = some t <;> simp [h]
/-- `v.startswith(t)` for bytes t of the source -/
def startsB (t : T) (v : V) : M V := onSome (rawOf v) (fun u => return .bool (decide (t <+: u))) (if (textOf v).isSome = true then raise (typeX (cs "startswith first arg must be str or a tuple of str, not bytes")) else method "startswith" v [bytesV t])
def StartsB (t : T) (v : V) (w : World) (s : S) (y : R V) : Prop := OnSome (rawOf v) (fun u => ((∃ r, u = t ++ r) → y = (.ok (.bool true), s)) ∧ (¬(∃ r, u = t ++ r) → y = (.ok (.bool false), s)))
  (((textOf v).isSome = true → y = (.error (typeX (cs "startswith first arg must be str or a tuple of str, not bytes")), s)) ∧ (¬(textOf v).isSome = true → Method "startswith" v [bytesV t] [] w s y))
theorem startsB_iff {t v w s y} : StartsB t v w s y ↔ y = startsB t v w s := by
  refine onSome_iff (fun u => ?_) (by rw [ite_run]; exact if_iff Iff.rfl method_iff)
  have e : (∃ r, u = t ++ r) ↔ t <+: u := ⟨fun ⟨r, h⟩ => ⟨r, h.symm⟩, fun ⟨r, h⟩ => ⟨r, h.symm⟩⟩
  show _ ↔ y = (.ok (.bool (decide (t <+: u))), s)
  rw [e]; by_cases h : t <+: u <;> simp [h]
/-- `v[n]` for an index n of the source -/
def nth (n : Nat) (v : V) : M V := onSome (textOf v) (fun t => onSome t[n]? (fun c => return .str [c]) (raise (builtinX "IndexError" ["LookupError"] (cs "string index out of range")))) <|
  onSome (rawOf v) (fun t => onSome t[n]? (fun c => return .int c) (raise (builtinX "IndexError" ["LookupError"] (if v = bytesV t then cs "index out of range" else cs "bytearray index out of range")))) <|
  onSome (pairsOf v) (fun l => do onSome (← fun _ s => (.ok (findIn s (.int n) l), s)) (fun v => return v) (noKey (.int n))) (itemOf v (.int n))
def Nth (n : Nat) (v : V) (w : World) (s : S) (y : R V) : Prop := OnSome (textOf v) (fun t => OnSome t[n]? (fun c => y = (.ok (.str [c]), s)) (y = (.error (builtinX "IndexError" ["LookupError"] (cs "string index out of range")), s))) <|
  OnSome (rawOf v) (fun t => OnSome t[n]? (fun c => y = (.ok (.int c), s)) (y = (.error (builtinX "IndexError" ["LookupError"] (if v = bytesV t then cs "index out of range" else cs "bytearray index out of range")), s))) <|
  OnSome (pairsOf v) (fun l => FindIn s (.int n) l (fun v => y = (.ok v, s)) (NoKey (.int n) s y)) (ItemOfAt v (.int n) w s y)
theorem nth_iff {n v w s y} : Nth n v w s y ↔ y = nth n v w s := onSome_iff (fun _ => onSome_iff (fun _ => Iff.rfl) Iff.rfl) (onSome_iff (fun _ => onSome_iff (fun _ => Iff.rfl) Iff.rfl) (onSome_iff (fun l => by
    rw [bind_run, then_ok]
    refine (findIn_iff (fun _ => Iff.rfl) (noKey_iff (w := w))).trans (iff_of_eq (congrArg (y = ·) ?_))
    cases findIn s (.int n) l <;> rfl) itemOf_iff))

/-! ### `v.split()` and `v.decode('ascii')` -/
def blankB (c : Nat) : Bool := decide (9 ≤ c ∧ c ≤ 13) || decide (c = 32)
def blankT (c : Nat) : Bool := blankB c || (decide (28 ≤ c ∧ c ≤ 31) || ([0x85, 0xa0, 0x1680, 0x2028, 0x2029, 0x202f, 0x205f, 0x3000].contains c || decide (0x2000 ≤ c ∧ c ≤ 0x200a)))
/-- l has the words of t in their order: between two of them, and only there and at the ends, are blanks. -/
def Words (sp : Nat → Bool) : List T → T → Prop
  | [], t => ∀ c ∈ t, sp c = true
  | u :: l, t => ∃ a r, t = a ++ (u ++ r) ∧ (∀ c ∈ a, sp c = true) ∧ u ≠ [] ∧ (∀ c ∈ u, sp c = false) ∧ (∀ c, r.head? = some c → sp c = true) ∧ Words sp l r
def wordsN (sp : Nat → Bool) : Nat → T → List T
  | 0, _ => []
  | n + 1, t => match t.dropWhile sp with | [] => [] | c :: r => (c :: r).takeWhile (!sp ·) :: wordsN sp n ((c :: r).dropWhile (!sp ·))
def words (sp : Nat → Bool) (t : T) : List T := wordsN sp (t.length + 1) t
theorem words_at {sp : Nat → Bool} : ∀ n t l, t.length < n → (Words sp l t ↔ l = wordsN sp n t)
  | 0, _, _, h => absurd h (by omega)
  | n + 1, t, l, h => by
    obtain ⟨a, b, rfl, ha, hb⟩ := run_has sp t
    unfold wordsN; rw [(run_split sp ha hb).2]
    cases b with
    | nil =>
      simp only [List.append_nil]
      cases l with
      | nil => exact ⟨fun _ => rfl, fun _ => ha⟩
      | cons u l =>
        refine ⟨fun ⟨a', r, e, _, hu, hn, _⟩ => ?_, fun e => by cases e⟩
        obtain ⟨c, u, rfl⟩ := List.exists_cons_of_ne_nil hu
        have := ha c (by rw [e]; simp); rw [hn c (by simp)] at this; cases this
    | cons c b =>
      have hc : sp c = false := hb c rfl
      obtain ⟨u, r, e, hu, hr⟩ := run_has (!sp ·) (c :: b)
      dsimp only; rw [e, (run_split (!sp ·) hu hr).1, (run_split (!sp ·) hu hr).2]
      have une : u ≠ [] := by rintro rfl; have := hr c (by rw [List.nil_append] at e; rw [← e]; rfl); simp [hc] at this
      have len : r.length < n := by
        have h1 : (c :: b).length = u.length + r.length := by rw [e, List.length_append]
        have h2 : 0 < u.length := List.length_pos_iff.2 une
        rw [List.length_append, h1] at h; omega
      have ih := words_at (sp := sp) n r
      cases l with
      | nil => exact ⟨fun q => absurd (q c (by rw [← e]; simp)) (by rw [hc]; decide), fun e => by cases e⟩
      | cons u' l =>
        constructor
        · rintro ⟨a', r', e', ha', hu', hn', hr', q⟩
          obtain ⟨d, v, rfl⟩ := List.exists_cons_of_ne_nil hu'
          have s1 := run_split sp (b := d :: v ++ r') ha' (fun x hx => by cases hx; exact hn' _ (by simp))
          rw [← e', ← e] at s1
          have s0 := run_split sp (b := c :: b) ha hb
          rw [s0.1, s0.2] at s1
          have s2 := run_split (!sp ·) (a := d :: v) (b := r') (fun x hx => by simp [hn' x hx]) (fun x hx => by simp [hr' x hx])
          rw [← s1.2, e, (run_split (!sp ·) hu hr).1, (run_split (!sp ·) hu hr).2] at s2
          rw [s2.1, ← (ih l len).1 (by rw [s2.2]; exact q)]
        · intro q; cases q
          exact ⟨a, r, rfl, ha, une, fun x hx => by simpa using hu x hx, fun x hx => by simpa using hr x hx, (ih _ len).2 rfl⟩
theorem words_iff {sp t l} : Words sp l t ↔ l = words sp t := words_at _ _ _ (Nat.lt_succ_self _)
/-! ### The name of a codec -/
/-- What stays in the name of a codec: the letters and digits of ASCII and the dot -/
def nameC (c : Nat) : Bool := decide (48 ≤ c ∧ c ≤ 57) || decide (65 ≤ c ∧ c ≤ 90) || decide (97 ≤ c ∧ c ≤ 122) || decide (c = 46)
def underscored : List T → T | [] => [] | [u] => u | u :: l => u ++ 95 :: underscored l
/-- `_Py_normalize_encoding` (Objects/unicodeobject.c:3523-3566) with small letters: the runs of letters, digits and dots, with one underscore between two of them, whatever stands there. A character from 128 on is some bytes of UTF-8, of which none stays. -/
def codecName (t : T) : T := underscored ((words (!nameC ·) t).map (·.map fun c => if 65 ≤ c ∧ c ≤ 90 then c + 32 else c))
/-- The value e is a text without a zero and a lone surrogate, and its name is one of l. -/
def codecIn (l : List String) (e : V) : Bool := match textOf e with | some t => t.all (fun c => decide (c ≠ 0) && noSur c) && l.any fun n => decide (codecName t = cs n) | none => false
/-- The names that `str.encode` and `bytes.decode` know without the registry of codecs (Objects/unicodeobject.c:3592-3625, :3849-3885) -/
def utf8E (e : V) : Bool := codecIn ["utf8", "utf_8"] e
def asciiE (e : V) : Bool := codecIn ["ascii", "us_ascii"] e
def latinE (e : V) : Bool := codecIn ["latin1", "latin_1", "iso_8859_1", "iso8859_1"] e
/-- `t.encode(e)` for these names; a character that the codec has not is a UnicodeEncodeError with the name utf-8, ascii or latin-1, however e is written. -/
def codedIn (t : T) (e : V) (other : M V) : M V := if utf8E e = true then toUtf8 t else if asciiE e = true then toAscii t else if latinE e = true then codedBy "latin-1" "ordinal not in range(256)" (· < 256) id t else other
def CodedIn (t : T) (e : V) (s : S) (y : R V) (Other : Prop) : Prop := (utf8E e = true → ToUtf8 t s y) ∧ (¬utf8E e = true → (asciiE e = true → ToAscii t s y) ∧ (¬asciiE e = true →
  (latinE e = true → CodedBy "latin-1" "ordinal not in range(256)" (· < 256) id t s y) ∧ (¬latinE e = true → Other)))
theorem codedIn_iff {t e w s y} {Other : Prop} {other : M V} (h : Other ↔ y = other w s) : CodedIn t e s y Other ↔ y = codedIn t e other w s := by
  unfold codedIn; simp only [ite_run]; exact if_iff codedBy_iff (if_iff codedBy_iff (if_iff codedBy_iff h))
/-- `v.split()`: the words of a text are texts, those of bytes are bytes, and those of a bytearray are bytearrays. -/
def splitV (v : V) : M V := onSome (textOf v) (fun t => return V.list ((words blankT t).map .str)) (onSome (rawOf v) (fun t => return V.list ((words blankB t).map (if v = bytesV t then bytesV else arrayV))) (method "split" v []))
def SplitV (v : V) (w : World) (s : S) (y : R V) : Prop := OnSome (textOf v) (fun t => ∀ l, Words blankT l t → y = (.ok (V.list (l.map .str)), s)) (OnSome (rawOf v) (fun t => ∀ l, Words blankB l t →
  (v = bytesV t → y = (.ok (V.list (l.map bytesV)), s)) ∧ (¬v = bytesV t → y = (.ok (V.list (l.map arrayV)), s))) (Method "split" v [] [] w s y))
theorem splitV_iff {v w s y} : SplitV v w s y ↔ y = splitV v w s := onSome_iff (fun _ => by simp only [words_iff, forall_eq]; exact Iff.rfl) (onSome_iff (fun t => by
  simp only [words_iff, forall_eq]; show _ ↔ y = (.ok (V.list ((words blankB t).map (if v = bytesV t then bytesV else arrayV))), s)
  by_cases h : v = bytesV t
  · rw [if_pos h]; exact ⟨fun q => q.1 h, fun q => ⟨fun _ => q, fun n => absurd h n⟩⟩
  · rw [if_neg h]; exact ⟨fun q => q.2 h, fun q => ⟨fun n => absurd n h, fun _ => q⟩⟩) method_iff)
def noAscii (c i : Nat) : X := builtinX "UnicodeDecodeError" ["UnicodeError", "ValueError"] (cs "'ascii' codec can't decode byte 0x" ++ (cs (String.ofList (Nat.toDigits 16 c)) ++ (cs " in position " ++ (Bd.num i ++ cs ": ordinal not in range(128)"))))
/-- `v.decode('ascii')`: the first byte from 128 on is an error with its place. -/
def decodeA (v : V) : M V := onSome (rawOf v) (fun t => match t.dropWhile (· < 128) with | [] => return .str t | c :: _ => raise (noAscii c (t.takeWhile (· < 128)).length)) (method "decode" v [st "ascii"])
def DecodeA (v : V) (w : World) (s : S) (y : R V) : Prop := OnSome (rawOf v) (fun t => ((∀ c ∈ t, c < 128) → y = (.ok (.str t), s)) ∧ ∀ a c b, t = a ++ c :: b → (∀ d ∈ a, d < 128) → ¬c < 128 → y = (.error (noAscii c a.length), s)) (Method "decode" v [st "ascii"] [] w s y)
theorem decodeA_iff {v w s y} : DecodeA v w s y ↔ y = decodeA v w s := by
  refine onSome_iff (fun t => ?_) method_iff
  obtain ⟨a, b, rfl, ha, hb⟩ := run_has (fun c => decide (c < 128)) t
  have e := run_split (fun c => decide (c < 128)) ha hb
  rw [e.1, e.2]
  cases b with
  | nil =>
    simp only [List.append_nil]
    refine ⟨fun q => q.1 fun c hc => of_decide_eq_true (ha c hc), fun q => ⟨fun _ => q, fun a' c b e _ h => absurd (of_decide_eq_true (ha c (by rw [e]; simp))) h⟩⟩
  | cons c b =>
    have hc : ¬c < 128 := of_decide_eq_false (hb c rfl)
    refine ⟨fun q => q.2 a c b rfl (fun d hd => of_decide_eq_true (ha d hd)) hc, fun q => ⟨fun h => absurd (h c (by simp)) hc, fun a' c' b' e' h1 h2 => ?_⟩⟩
    have e2 := run_split (fun c => decide (c < 128)) (a := a') (b := c' :: b') (fun d hd => decide_eq_true (h1 d hd)) (fun d hd => by cases hd; exact decide_eq_false h2)
    rw [← e', e.1, e.2] at e2; cases e2.1; cases e2.2; exact q

/-! ### `int(v)` -/
/-- Digits, where one underscore may stand between two of them; at most 4300 -/
def Digits (d : T) : Prop := d ≠ [] ∧ (∀ c ∈ d, 48 ≤ c ∧ c ≤ 57 ∨ c = 95) ∧ d.head? ≠ some 95 ∧ d.getLast? ≠ some 95 ∧ ¬[95, 95] <:+: d ∧ (d.filter (· ≠ 95)).length ≤ 4300
instance (d : T) : Decidable (Digits d) := by unfold Digits; infer_instance
/-- The text t is the number i for int(): blanks at both ends, a sign or none, and the digits. -/
def Number (sp : Nat → Bool) (t : T) (i : Int) : Prop := ∃ a g d b, t = a ++ (g ++ (d ++ b)) ∧ (∀ c ∈ a, sp c = true) ∧ (∀ c ∈ b, sp c = true) ∧ (g = [] ∨ g = [43] ∨ g = [45]) ∧ Digits d ∧ i = (if g = [45] then -(valueOf (d.filter (· ≠ 95)) : Int) else valueOf (d.filter (· ≠ 95)))
def signed (t : T) : Bool × T := match t with | 43 :: d => (false, d) | 45 :: d => (true, d) | d => (false, d)
def trimmed (sp : Nat → Bool) (t : T) : T := ((t.dropWhile sp).reverse.dropWhile sp).reverse
def numberOf (sp : Nat → Bool) (t : T) : Option Int := let p := signed (trimmed sp t)
  if Digits p.2 then some (if p.1 = true then -(valueOf (p.2.filter (· ≠ 95)) : Int) else valueOf (p.2.filter (· ≠ 95))) else none
/-- No blank is a digit, an underscore or a sign. -/
def Plain (sp : Nat → Bool) : Prop := ∀ c, (43 ≤ c ∧ c ≤ 57 ∨ c = 95) → sp c = false
theorem blankB_plain : Plain blankB := fun c h => by unfold blankB; simp; omega
theorem trim_eq {sp : Nat → Bool} {a m b : T} (ha : ∀ c ∈ a, sp c = true) (hb : ∀ c ∈ b, sp c = true) (h1 : ∀ c, m.head? = some c → sp c = false) (h2 : ∀ c, m.getLast? = some c → sp c = false) (h0 : m ≠ []) : trimmed sp (a ++ (m ++ b)) = m := by
  unfold trimmed
  have e : ∀ d, (m ++ b).head? = some d → sp d = false := fun d h => h1 d (by cases m with | nil => exact absurd rfl h0 | cons x m => exact h)
  rw [(run_split sp ha e).2, List.reverse_append, (run_split sp (a := b.reverse) (b := m.reverse) (fun c h => hb c (List.mem_reverse.1 h)) (fun d h => h2 d (by rw [← List.head?_reverse]; exact h))).2, List.reverse_reverse]
theorem trim_has (sp : Nat → Bool) (t : T) : ∃ a b, t = a ++ (trimmed sp t ++ b) ∧ (∀ c ∈ a, sp c = true) ∧ ∀ c ∈ b, sp c = true := by
  obtain ⟨a, u, rfl, ha, hu⟩ := run_has sp t
  obtain ⟨b, v, e, hb, hv⟩ := run_has sp u.reverse
  refine ⟨a, b.reverse, ?_, ha, fun c h => hb c (List.mem_reverse.1 h)⟩
  unfold trimmed; rw [(run_split sp ha hu).2, e, (run_split sp hb hv).2, ← List.reverse_append, ← e, List.reverse_reverse]
theorem digits_ends {d : T} (h : Digits d) : (∀ c, d.head? = some c → 48 ≤ c ∧ c ≤ 57) ∧ ∀ c, d.getLast? = some c → 48 ≤ c ∧ c ≤ 57 :=
  ⟨fun c e => (h.2.1 c (List.mem_of_mem_head? e)).elim id fun q => absurd (q ▸ e) h.2.2.1, fun c e => (h.2.1 c (List.mem_of_getLast? e)).elim id fun q => absurd (q ▸ e) h.2.2.2.1⟩
theorem number_iff {sp : Nat → Bool} (hp : Plain sp) {t i} : Number sp t i ↔ numberOf sp t = some i := by
  constructor
  · rintro ⟨a, g, d, b, rfl, ha, hb, hg, hd, rfl⟩
    have ends := digits_ends hd
    have e : trimmed sp (a ++ ((g ++ d) ++ b)) = g ++ d := by
      refine trim_eq ha hb (fun c h => ?_) (fun c h => ?_) (by simp [hd.1])
      · rcases hg with rfl | rfl | rfl
        · exact hp c (.inl (by have := ends.1 c h; omega))
        · cases h; exact hp _ (.inl (by omega))
        · cases h; exact hp _ (.inl (by omega))
      · rw [show (g ++ d).getLast? = d.getLast? by rw [List.getLast?_append]; cases k : d.getLast? with | some _ => rfl | none => exact absurd (List.getLast?_eq_none_iff.1 k) hd.1] at h
        exact hp c (.inl (by have := ends.2 c h; omega))
    have e2 : signed (g ++ d) = (decide (g = [45]), d) := by
      rcases hg with rfl | rfl | rfl
      · cases d with
        | nil => exact absurd rfl hd.1
        | cons c d =>
          have := ends.1 c rfl
          unfold signed; split
          · rename_i e; cases e; omega
          · rename_i e; cases e; omega
          · rfl
      · rfl
      · rfl
    rw [← List.append_assoc g d b]
    unfold numberOf; rw [e, e2]; simp only [hd, if_true, decide_eq_true_eq]
  · intro h
    obtain ⟨a, b, e, ha, hb⟩ := trim_has sp t
    unfold numberOf at h; dsimp only at h
    split at h
    · rename_i hd
      have k : ∃ g, trimmed sp t = g ++ (signed (trimmed sp t)).2 ∧ (g = [] ∨ g = [43] ∨ g = [45]) ∧ ((signed (trimmed sp t)).1 = true ↔ g = [45]) := by
        generalize trimmed sp t = m
        unfold signed; split
        · exact ⟨[43], rfl, .inr (.inl rfl), by simp⟩
        · exact ⟨[45], rfl, .inr (.inr rfl), by simp⟩
        · exact ⟨[], rfl, .inl rfl, by simp⟩
      obtain ⟨g, e1, hg, e2⟩ := k
      refine ⟨a, g, _, b, ?_, ha, hb, hg, hd, ?_⟩
      · rw [← List.append_assoc g, ← e1]; exact e
      · rw [Option.some.injEq] at h; rw [← h]; simp only [e2]
    · cases h
/-- `int(v)`. The text of the ValueError is not looked at by anybody. A text with characters from 128 on, which may be digits too, is not said. In a text below that the blanks are those of bytes: 28 to 31, which `str.split` takes for blanks, are none here. -/
def intV (v : V) : M V := onSome (numOf v) (fun i => return .int i) (onSome (textOf v) (fun t => if ∃ c ∈ t, 128 ≤ c then raise badShape else onSome (numberOf blankB t) (fun i => return .int i) (raise (valueX "")))
  (onSome (rawOf v) (fun t => onSome (numberOf blankB t) (fun i => return .int i) (raise (valueX ""))) (if known v = true then raise (typeX (cs "int() argument must be a string, a bytes-like object or a real number, not '" ++ (kindOf v ++ cs "'"))) else call "int" [v])))
def IntIs (sp : Nat → Bool) (t : T) (s : S) (y : R V) : Prop := (∀ i, Number sp t i → y = (.ok (.int i), s)) ∧ ((∀ i, ¬Number sp t i) → y = (.error (valueX ""), s))
def IntV (v : V) (w : World) (s : S) (y : R V) : Prop := OnSome (numOf v) (fun i => y = (.ok (.int i), s)) (OnSome (textOf v) (fun t => ((∃ c ∈ t, 128 ≤ c) → y = (.error badShape, s)) ∧ (¬(∃ c ∈ t, 128 ≤ c) → IntIs blankB t s y))
  (OnSome (rawOf v) (fun t => IntIs blankB t s y) ((known v = true → y = (.error (typeX (cs "int() argument must be a string, a bytes-like object or a real number, not '" ++ (kindOf v ++ cs "'"))), s)) ∧ (¬known v = true → y = w.ask "int" [v] s))))
theorem intIs_iff {sp : Nat → Bool} (hp : Plain sp) {t w s y} : IntIs sp t s y ↔ y = (onSome (numberOf sp t) (fun i => return .int i) (raise (valueX "")) : M V) w s := by
  unfold IntIs; simp only [number_iff hp]
  refine Iff.trans (and_congr Iff.rfl ⟨fun q e => q fun i h => (by rw [e] at h; cases h), fun q h => q (by cases e : numberOf sp t with | none => rfl | some i => exact absurd e (h i))⟩) (onSome_iff (fun _ => Iff.rfl) Iff.rfl)
theorem intV_iff {v w s y} : IntV v w s y ↔ y = intV v w s := onSome_iff (fun _ => Iff.rfl) (onSome_iff (fun _ => by rw [ite_run]; exact if_iff Iff.rfl (intIs_iff blankB_plain)) (onSome_iff (fun _ => intIs_iff blankB_plain) (by rw [ite_run]; exact if_iff Iff.rfl Iff.rfl)))

/-! ### The time stamp of the greeting (:329) -/
def uptoLast (d : Nat) : T → Option T | [] => none | c :: r => match uptoLast d r with | some b => some (c :: b) | none => if c = d then some [] else none
theorem upto_iff {d : Nat} : ∀ {l b : T}, uptoLast d l = some b ↔ ∃ r, l = b ++ d :: r ∧ d ∉ r
  | [], b => ⟨fun h => (by cases h), fun ⟨r, e, _⟩ => (by simp at e)⟩
  | c :: l, b => by
    unfold uptoLast
    cases h : uptoLast d l with
    | some u =>
      obtain ⟨r, e, n⟩ := upto_iff.1 h
      constructor
      · intro q; cases q; exact ⟨r, by rw [e]; rfl, n⟩
      · rintro ⟨r', e', n'⟩
        cases b with
        | nil => cases e'; exact absurd (by rw [e]; simp) n'
        | cons x b => obtain ⟨rfl, e2⟩ := List.cons.inj e'; have := upto_iff.2 ⟨r', e2, n'⟩; rw [h] at this; cases this; rfl
    | none =>
      have no : d ∉ l := fun m => by
        obtain ⟨u, r, e, n⟩ : ∃ u r, l = u ++ d :: r ∧ d ∉ r := by
          have m' : d ∈ l.reverse := List.mem_reverse.2 m
          obtain ⟨p, v, e1, q1, q2⟩ := run_has (· != d) l.reverse
          obtain ⟨q, rfl⟩ : ∃ q, v = d :: q := by
            cases v with
            | nil => exfalso; rw [e1, List.append_nil] at m'; have := q1 _ m'; simp at this
            | cons c v => have cd : c = d := by simpa using q2 c rfl
                          exact ⟨v, by rw [cd]⟩
          have e := e1
          have n : d ∉ p := fun m => by have := q1 _ m; simp at this
          refine ⟨q.reverse, p.reverse, ?_, fun h => n (List.mem_reverse.1 h)⟩
          rw [← List.reverse_reverse l, e]; simp
        rw [upto_iff.2 ⟨r, e, n⟩] at h; cases h
      dsimp only
      by_cases cd : c = d
      · subst cd; rw [if_pos rfl]
        constructor
        · intro q; cases q; exact ⟨l, rfl, no⟩
        · rintro ⟨r', e', n'⟩
          cases b with
          | nil => rfl
          | cons x b => cases e'; exact absurd (by simp) no
      · rw [if_neg cd]
        refine ⟨fun h => (by cases h), fun ⟨r', e', _⟩ => ?_⟩
        cases b with
        | nil => cases e'; exact absurd rfl cd
        | cons x b => cases e'; exact absurd (by simp) no
/-- What the pattern \+OK.[^<]*(<.*>) finds at the beginning of t: after +OK and one more byte, which is no line feed, the first '<', and from there to the last '>' of its line -/
def Stamp (t g : T) : Prop := ∃ c a b r, t = cs "+OK" ++ c :: (a ++ 60 :: (b ++ 62 :: r)) ∧ c ≠ 10 ∧ 60 ∉ a ∧ 10 ∉ b ∧ 62 ∉ r.takeWhile (· != 10) ∧ g = 60 :: (b ++ [62])
def stampOf (t : T) : Option T := match t with
  | 43 :: 79 :: 75 :: c :: r => if c = 10 then none else (match r.dropWhile (· != 60) with | _ :: q => (uptoLast 62 (q.takeWhile (· != 10))).map fun b => 60 :: (b ++ [62]) | [] => none)
  | _ => none
theorem stamp_iff {t g} : Stamp t g ↔ stampOf t = some g := by
  constructor
  · rintro ⟨c, a, b, r, rfl, hc, ha, hb, hr, rfl⟩
    show (if c = 10 then none else _) = _
    rw [if_neg hc, (run_split (· != 60) (a := a) (b := 60 :: (b ++ 62 :: r)) (fun d hd => by simp; rintro rfl; exact ha hd) (fun d hd => by cases hd; rfl)).2]
    dsimp only
    have e : (b ++ 62 :: r).takeWhile (· != 10) = b ++ 62 :: r.takeWhile (· != 10) := by
      obtain ⟨u, v, e1, q1, q2⟩ := run_has (· != 10) r
      have k := run_split (· != 10) q1 q2
      conv => lhs; rw [e1]
      rw [e1, k.1, show b ++ 62 :: (u ++ v) = (b ++ 62 :: u) ++ v by simp]
      refine (run_split (· != 10) (fun d hd => ?_) q2).1
      rcases List.mem_append.1 hd with h | h
      · simp; rintro rfl; exact hb h
      · rcases List.mem_cons.1 h with rfl | h
        · rfl
        · exact q1 d h
    rw [e, upto_iff.2 ⟨_, rfl, hr⟩]; rfl
  · intro h
    unfold stampOf at h; split at h
    · rename_i c r
      split at h
      · cases h
      · rename_i hc
        obtain ⟨a, q, rfl, ha, hq⟩ := run_has (· != 60) r
        rw [(run_split (· != 60) ha hq).2] at h
        cases q with
        | nil => cases h
        | cons x q =>
          have hx : x = 60 := by simpa using hq x rfl
          subst hx; dsimp only at h
          obtain ⟨u, v, rfl, q1, q2⟩ := run_has (· != 10) q
          rw [(run_split (· != 10) q1 q2).1] at h
          cases k : uptoLast 62 u with
          | none => rw [k] at h; cases h
          | some b =>
            rw [k] at h; cases h
            obtain ⟨r, rfl, n⟩ := upto_iff.1 k
            refine ⟨c, a, b, r ++ v, by simp [cs], hc, fun m => by have := ha _ m; simp at this, fun m => by have := q1 10 (by simp [m]); simp at this, ?_, rfl⟩
            rw [(run_split (· != 10) (fun d hd => q1 d (by simp [hd])) q2).1]; exact n
    · cases h
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Po
