import PyLean.TextLibs.Ct.Block

/-! Lib/multiprocessing/resource_tracker.py and the files that start a process: steps that Cs/Base.lean does not have. Each has a relation, which says what happens, and a function, with a proof that they agree. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Rs

open PyLean PyLean.CoreLibs.Cli Cn Ct
open PyLean.TextLibs.Bd (T)
open PyLean.Binary64 (F64)

/-! ### `with f: ...` with something behind it -/
/-- When the answer of __exit__() is true, the exception of the block is over, and the function goes on with c. -/
def withX {α : Type} (f : V) (c : α) (m : L α) : L α := do
  if plain f = true then lift (raise (noWithX f)) else do
    let _ ← lift (call "with" [f])
    match ← tryL m ["BaseException"] with
    | .inl e => do let x ← lift (call "with end" [f, excObj e]); if (← is x) = true then return c else lift (raise e)
    | .inr v => do let _ ← lift (call "with end" [f, .none]); return v
def WithX {α β : Type} (f : V) (c : α) (A : S → R α → Prop) (w : World) (s : S) (y : R β) (K : α → S → Prop) : Prop := (plain f = true → y = (.error (builtinX "TypeError" [] (cs "'" ++ (kindName f ++ cs "' object does not support the context manager protocol (missed __exit__ method)"))), s)) ∧
  (¬plain f = true → On (w.ask "with" [f] s) y fun _ s => Caught (A s) ["BaseException"] y (fun e s => On (w.ask "with end" [f, excObj e] s) y fun x s => Truth x w s y fun b s => (b = true → K c s) ∧ (¬b = true → y = (.error e, s))) fun v s => On (w.ask "with end" [f, .none] s) y fun _ s => K v s)
theorem withX_iff {α β : Type} {f : V} {c : α} {A : S → R α → Prop} {m : L α} {k : α → L β} {w s y K} (hA : ∀ s r, A s r ↔ Gives m w s r) (h : ∀ v s, K v s ↔ Gives (k v) w s y) : WithX f c A w s y K ↔ Gives (withX f c m >>= k) w s y := by
  unfold WithX withX; rw [gives_ite]; refine gives_if raise_bind ?_
  rw [bind_bind]; refine step_iff (fun _ h => on_iff h) fun _ s => ?_
  rw [bind_bind]; refine caught_iff (hA _) (fun e s => ?_) fun v s => ?_
  · dsimp only; rw [bind_bind]; refine step_iff (fun _ h => on_iff h) fun _ _ => ?_
    rw [bind_bind]; refine step_iff (fun _ h => truth_iff h) fun _ _ => ?_
    rw [gives_ite]; exact gives_if ((h _ _).trans pure_bind') raise_bind
  · dsimp only; rw [bind_bind]; exact step_iff (fun _ h => on_iff h) fun _ _ => (h _ _).trans pure_bind'

/-! ### Texts and bytes -/
/-- A step that asks nothing and may fail -/
def out {α : Type} (x : Except X α) : M α := fun _ s => (x, s)
def Out {α β : Type} (P : Except X α → Prop) (s : S) (y : R β) (K : α → S → Prop) : Prop := ∀ x, P x → On (x, s) y K
theorem out_iff {α β : Type} {P : Except X α → Prop} {c : Except X α} {w : World} {s} {y : R β} {K} {k : α → S → R β} (g : ∀ x, P x ↔ x = c) (h : ∀ v s, K v s ↔ y = k v s) : Out P s y K ↔ y = Then (out c w s) k := by
  unfold Out; rw [one_iff g]; show On (c, s) y K ↔ y = Then (c, s) k
  cases c with
  | error e => exact ⟨fun l => l.1 e s rfl, fun l => ⟨fun _ _ q => (by cases q; exact l), fun _ _ q => by cases q⟩⟩
  | ok b => exact ⟨fun l => (h b s).1 (l.2 b s rfl), fun l => ⟨fun _ _ q => (by cases q), fun _ _ q => by cases q; exact (h b s).2 l⟩⟩

def isSur (c : Nat) : Bool := decide (0xd800 ≤ c) && decide (c ≤ 0xdfff)
/-- The surrogates U+DC80 to U+DCFF stand for the bytes 128 to 255. -/
def isEsc (c : Nat) : Bool := decide (0xdc80 ≤ c) && decide (c ≤ 0xdcff)
def escB (c : Nat) : T := if isEsc c = true then [c - 0xdc00] else UnicodeObj.utf8EncodeChar c
def goodC (c : Nat) : Bool := !isSur c || isEsc c
/-- `t.encode('utf-8', 'surrogateescape')` -/
def escapes (t : T) : Except X T := match t.dropWhile goodC with
  | [] => .ok (t.flatMap escB)
  | c :: r => .error (Sl.codeX "utf-8" "surrogates not allowed" c (t.takeWhile goodC).length (1 + (r.takeWhile isSur).length))
/-- When t has no other surrogate the bytes; else the error names the first other one and the run of surrogates that begins with it. -/
def Escapes (t : T) (x : Except X T) : Prop := ((∀ c ∈ t, isSur c = true → isEsc c = true) → x = .ok (t.flatMap escB)) ∧
  ∀ a c m b, t = a ++ c :: (m ++ b) → (∀ d ∈ a, isSur d = true → isEsc d = true) → isSur c = true → isEsc c = false → (∀ d ∈ m, isSur d = true) → (∀ d, b.head? = some d → isSur d = false) →
    x = .error (Sl.codeX "utf-8" "surrogates not allowed" c a.length (1 + m.length))
theorem goodC_iff {c} : goodC c = true ↔ (isSur c = true → isEsc c = true) := by unfold goodC; cases isSur c <;> simp
theorem badC_iff {c} : goodC c = false ↔ isSur c = true ∧ isEsc c = false := by unfold goodC; cases isSur c <;> simp
theorem escapes_iff {t x} : Escapes t x ↔ x = escapes t := by
  unfold Escapes escapes; simp only [← goodC_iff]
  obtain ⟨a, b, rfl, ha, hb⟩ := Sl.split_has goodC t
  have e := Sl.split_at _ ha hb
  rw [e.1, e.2]
  cases b with
  | nil =>
    simp only [List.append_nil]
    refine ⟨fun q => q.1 ha, fun q => ⟨fun _ => q, fun a' c m b e _ h1 h2 => ?_⟩⟩
    have := ha c (by rw [e]; simp); rw [badC_iff.2 ⟨h1, h2⟩] at this; cases this
  | cons c r =>
    have hc : goodC c = false := hb c rfl
    obtain ⟨m, b, rfl, hm, hb'⟩ := Sl.split_has isSur r
    dsimp only; rw [(Sl.split_at _ hm hb').1]
    refine ⟨fun q => q.2 a c m b rfl ha (badC_iff.1 hc).1 (badC_iff.1 hc).2 hm hb', fun q => ⟨fun h => absurd (h c (by simp)) (by rw [hc]; decide), fun a' c' m' b' f' h1 h2 h2' h3 h4 => ?_⟩⟩
    have e2 := Sl.split_at goodC (a := a') (b := c' :: (m' ++ b')) h1 (fun d e => by cases e; exact badC_iff.2 ⟨h2, h2'⟩)
    rw [← f', e.1, e.2] at e2
    obtain ⟨h5, e3⟩ := e2
    obtain ⟨h6, e4⟩ := List.cons.inj e3
    subst h5; subst h6
    have e5 := (Sl.split_at _ hm hb').1; rw [e4, (Sl.split_at _ h3 h4).1] at e5
    rw [e5]; exact q

def noByteX (c i : Nat) : X := builtinX "UnicodeDecodeError" ["UnicodeError", "ValueError"] (cs "'ascii' codec can't decode byte 0x" ++ (Sl.hexN 2 c ++ (cs " in position " ++ (Bd.num i ++ cs ": ordinal not in range(128)"))))
/-- `b.decode('ascii')` -/
def plainB (b : T) : Except X T := match b.dropWhile (· < 128) with | [] => .ok b | c :: _ => .error (noByteX c (b.takeWhile (· < 128)).length)
/-- The bytes under 128 are their characters; the error names the first other one. -/
def PlainB (b : T) (x : Except X T) : Prop := ((∀ c ∈ b, c < 128) → x = .ok b) ∧ ∀ a c r, b = a ++ c :: r → (∀ d ∈ a, d < 128) → 128 ≤ c →
  x = .error (builtinX "UnicodeDecodeError" ["UnicodeError", "ValueError"] (cs "'ascii' codec can't decode byte 0x" ++ (Sl.hexN 2 c ++ (cs " in position " ++ (Bd.num a.length ++ cs ": ordinal not in range(128)")))))
theorem plainB_iff {b x} : PlainB b x ↔ x = plainB b := by
  unfold PlainB plainB
  obtain ⟨a, r, rfl, ha, hb⟩ := Sl.split_has (· < 128) b
  have e := Sl.split_at _ ha hb
  rw [e.1, e.2]; simp only [decide_eq_true_eq] at ha
  cases r with
  | nil =>
    simp only [List.append_nil]
    refine ⟨fun q => q.1 ha, fun q => ⟨fun _ => q, fun a' c r e _ h => ?_⟩⟩
    have := ha c (by rw [e]; simp); omega
  | cons c r =>
    have hc : ¬c < 128 := by have := hb c rfl; simpa using this
    refine ⟨fun q => q.2 a c r rfl ha (by omega), fun q => ⟨fun h => absurd (h c (by simp)) hc, fun a' c' r' f h1 h2 => ?_⟩⟩
    have e2 := Sl.split_at (· < 128) (a := a') (b := c' :: r') (by simpa using h1) (fun d e => by cases e; simpa using h2)
    rw [← f, e.1, e.2] at e2; obtain ⟨h5, e3⟩ := e2; cases e3; subst h5; exact q

/-! ### JSON of a text, a number or None, as json.dumps(…, ensure_ascii=True) writes it -/
def uC (c : Nat) : T := cs "\\u" ++ Sl.hexN 4 c
/-- A character between the quotes: printable ASCII but for \" and \\ stands for itself, and one above U+FFFF becomes two surrogates. -/
def jsonC (c : Nat) : T := if c = 34 then cs "\\\"" else if c = 92 then cs "\\\\" else if 32 ≤ c ∧ c ≤ 126 then [c] else if c = 10 then cs "\\n" else if c = 13 then cs "\\r" else if c = 9 then cs "\\t" else if c = 8 then cs "\\b" else if c = 12 then cs "\\f"
  else if c < 65536 then uC c else uC (0xd800 + (c - 65536) / 1024) ++ uC (0xdc00 + (c - 65536) % 1024)
def jsonT (t : T) : T := 34 :: (t.flatMap jsonC ++ [34])
def noJsonX (v : V) : X := typeX (cs "Object of type " ++ (kindName v ++ cs " is not JSON serializable"))
def jsonA (v : V) : M T := match v with
  | .str t => return jsonT t | .none => return cs "null" | .bool b => return cs (if b then "true" else "false") | .int i => strB (.int i)
  | v => if (rawIn v).isSome = true then raise (noJsonX v) else raise badShape
def JsonA {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : T → S → Prop) : Prop := (∀ t, v = .str t → K (34 :: (t.flatMap jsonC ++ [34])) s) ∧ (v = .none → K (cs "null") s) ∧ (v = .bool true → K (cs "true") s) ∧ (v = .bool false → K (cs "false") s) ∧ (∀ i, v = .int i → StrB (.int i) w s y K) ∧
  ((rawIn v).isSome = true → y = (.error (typeX (cs "Object of type " ++ (kindName v ++ cs " is not JSON serializable"))), s)) ∧ (plain v = false → ¬((rawIn v).isSome = true) → y = (.error badShape, s))
theorem jsonA_iff {β : Type} {v w s} {y : R β} {K} {k : T → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : JsonA v w s y K ↔ y = Then (jsonA v w s) k := by
  have big : ∀ v : V, (∀ t, v ≠ .str t) → v ≠ .none → (∀ b, v ≠ .bool b) → (∀ i, v ≠ .int i) → plain v = false → (jsonA v = if (rawIn v).isSome = true then raise (noJsonX v) else raise badShape) → (JsonA v w s y K ↔ y = Then (jsonA v w s) k) := by
    intro v h1 h2 h3 h4 h5 e; unfold JsonA; rw [e, ite_run, then_ite]
    refine Iff.trans ⟨fun g => ⟨g.2.2.2.2.2.1, g.2.2.2.2.2.2 h5⟩, fun g => ⟨fun t q => absurd q (h1 t), fun q => absurd q h2, fun q => absurd q (h3 _), fun q => absurd q (h3 _), fun i q => absurd q (h4 i), g.1, fun _ => g.2⟩⟩ (if_iff Iff.rfl Iff.rfl)
  cases v with
  | str t => refine Iff.trans ⟨fun g => g.1 t rfl, fun g => ⟨fun _ e => (by cases e; exact g), nofun, nofun, nofun, nofun, fun q => (by cases q), nofun⟩⟩ (h _ _)
  | none => refine Iff.trans ⟨fun g => g.2.1 rfl, fun g => ⟨nofun, fun _ => g, nofun, nofun, nofun, fun q => (by cases q), nofun⟩⟩ (h _ _)
  | bool b => cases b with
    | true => refine Iff.trans ⟨fun g => g.2.2.1 rfl, fun g => ⟨nofun, nofun, fun _ => g, nofun, nofun, fun q => (by cases q), nofun⟩⟩ (h _ _)
    | false => refine Iff.trans ⟨fun g => g.2.2.2.1 rfl, fun g => ⟨nofun, nofun, nofun, fun _ => g, nofun, fun q => (by cases q), nofun⟩⟩ (h _ _)
  | int i => refine Iff.trans ⟨fun g => g.2.2.2.2.1 i rfl, fun g => ⟨nofun, nofun, nofun, nofun, fun _ e => (by cases e; exact g), fun q => (by cases q), nofun⟩⟩ (strB_iff h)
  | _ => exact big _ nofun nofun nofun nofun rfl rfl

/-! ### Base64 with - and _ and with = at the end (base64.urlsafe_b64encode) -/
def urlC (i : Nat) : Nat := if i < 26 then 65 + i else if i < 52 then 71 + i else if i < 62 then i - 4 else if i = 62 then 45 else 95
def b64u : T → T
  | a :: b :: c :: l => urlC (a / 4) :: urlC (a % 4 * 16 + b / 16) :: urlC (b % 16 * 4 + c / 64) :: urlC (c % 64) :: b64u l
  | [a, b] => [urlC (a / 4), urlC (a % 4 * 16 + b / 16), urlC (b % 16 * 4), 61]
  | [a] => [urlC (a / 4), urlC (a % 4 * 16), 61, 61]
  | [] => []
/-- 255 bytes, the most that _send() takes, become 340 characters. -/
theorem b64u_length : ∀ t : T, (b64u t).length = (t.length + 2) / 3 * 4
  | [] => by simp [b64u]
  | [_] => by simp [b64u]
  | [_, _] => by simp [b64u]
  | _ :: _ :: _ :: l => by simp only [b64u, List.length_cons, b64u_length l]; omega
/-- What each character stands for -/
def urlN (c : Nat) : Nat := if c = 45 then 62 else if c = 95 then 63 else if c < 58 then c + 4 else if c < 91 then c - 65 else c - 71
def unb64 : T → T
  | a :: b :: c :: d :: l => if c = 61 then [urlN a * 4 + urlN b / 16] else if d = 61 then [urlN a * 4 + urlN b / 16, urlN b % 16 * 16 + urlN c / 4] else (urlN a * 4 + urlN b / 16) :: (urlN b % 16 * 16 + urlN c / 4) :: (urlN c % 4 * 64 + urlN d) :: unb64 l
  | _ => []
theorem urlC_range {i : Nat} (h : i < 64) : urlN (urlC i) = i ∧ urlC i ≠ 61 := (by decide : ∀ i : _root_.Fin 64, urlN (urlC i) = i ∧ urlC i ≠ 61) ⟨i, h⟩
/-- No byte is lost. -/
theorem b64u_back : ∀ t : T, (∀ c ∈ t, c < 256) → unb64 (b64u t) = t
  | [], _ => rfl
  | [a], h => by
    have ha : a < 256 := h a (by simp)
    have h1 := urlC_range (i := a / 4) (by omega); have h2 := urlC_range (i := a % 4 * 16) (by omega)
    simp only [b64u, unb64, if_pos, h1.1, h2.1]; congr 1; omega
  | [a, b], h => by
    have ha : a < 256 := h a (by simp); have hb : b < 256 := h b (by simp)
    have h1 := urlC_range (i := a / 4) (by omega); have h2 := urlC_range (i := a % 4 * 16 + b / 16) (by omega); have h3 := urlC_range (i := b % 16 * 4) (by omega)
    simp only [b64u, unb64, if_pos, if_neg h3.2, h1.1, h2.1, h3.1]; congr 1; · omega
    congr 1; omega
  | a :: b :: c :: l, h => by
    have ha : a < 256 := h a (by simp); have hb : b < 256 := h b (by simp); have hc : c < 256 := h c (by simp)
    have h1 := urlC_range (i := a / 4) (by omega); have h2 := urlC_range (i := a % 4 * 16 + b / 16) (by omega); have h3 := urlC_range (i := b % 16 * 4 + c / 64) (by omega); have h4 := urlC_range (i := c % 64) (by omega)
    simp only [b64u, unb64, if_neg h3.2, if_neg h4.2, h1.1, h2.1, h3.1, h4.1]; rw [b64u_back l fun x hx => h x (by simp [hx])]
    congr 1; · omega
    congr 1; · omega
    congr 1; omega

/-! ### `t.split(c, maxsplit=1)` and `t.rsplit(c, maxsplit=1)` into two names -/
def fewX : X := builtinX "ValueError" [] (cs "not enough values to unpack (expected 2, got 1)")
def cutL (c : Nat) (t : T) : Except X (T × T) := match t.dropWhile (· ≠ c) with | [] => .error fewX | _ :: r => .ok (t.takeWhile (· ≠ c), r)
def CutL (c : Nat) (t : T) (x : Except X (T × T)) : Prop := (∀ a b, t = a ++ c :: b → c ∉ a → x = .ok (a, b)) ∧ (c ∉ t → x = .error (builtinX "ValueError" [] (cs "not enough values to unpack (expected 2, got 1)")))
theorem cutL_iff {c t x} : CutL c t x ↔ x = cutL c t := by
  unfold CutL cutL
  obtain ⟨a, r, rfl, ha, hb⟩ := Sl.split_has (· ≠ c) t
  have e := Sl.split_at _ ha hb
  rw [e.1, e.2]
  have na : c ∉ a := fun q => by simpa using ha c q
  cases r with
  | nil => simp only [List.append_nil]; exact ⟨fun g => g.2 na, fun g => ⟨fun a' b f _ => absurd (by rw [f]; simp) na, fun _ => g⟩⟩
  | cons d r =>
    have hd : d = c := by simpa using hb d rfl
    subst hd
    refine ⟨fun g => g.1 a r rfl na, fun g => ⟨fun a' b f h => ?_, fun h => absurd (by simp) h⟩⟩
    have e2 := Sl.split_at (· ≠ d) (a := a') (b := d :: b) (fun q hq => by simp; rintro rfl; exact h hq) (fun q e => by cases e; simp)
    rw [← f, e.1, e.2] at e2; obtain ⟨h5, e3⟩ := e2; cases e3; subst h5; exact g
def cutR (c : Nat) (t : T) : Except X (T × T) := match t.reverse.dropWhile (· ≠ c) with | [] => .error fewX | _ :: r => .ok (r.reverse, (t.reverse.takeWhile (· ≠ c)).reverse)
def CutR (c : Nat) (t : T) (x : Except X (T × T)) : Prop := (∀ a b, t = a ++ c :: b → c ∉ b → x = .ok (a, b)) ∧ (c ∉ t → x = .error (builtinX "ValueError" [] (cs "not enough values to unpack (expected 2, got 1)")))
theorem cutR_iff {c t x} : CutR c t x ↔ x = cutR c t := by
  have h := @cutL_iff c t.reverse (match x with | .ok (a, b) => .ok (b.reverse, a.reverse) | .error e => .error e)
  unfold CutL cutL at h; unfold CutR cutR
  constructor
  · intro g
    have := h.1 ⟨fun a b e n => by rw [g.1 b.reverse a.reverse (by rw [← List.reverse_reverse t, e]; simp) (by simpa using n)]; simp, fun n => by rw [g.2 (by simpa using n)]⟩
    revert this; cases t.reverse.dropWhile (· ≠ c) <;> rcases x with e | ⟨a, b⟩ <;> simp <;> intros <;> simp_all
    rename_i h1 h2; exact ⟨by rw [← h2]; simp, by rw [← h1]; simp⟩
  · intro g
    have := h.2 (by subst g; cases t.reverse.dropWhile (· ≠ c) <;> simp)
    refine ⟨fun a b e n => ?_, fun n => ?_⟩
    · have q := this.1 b.reverse a.reverse (by rw [e]; simp) (by simpa using n)
      rcases x with e | ⟨a', b'⟩ <;> simp at q ⊢
      exact ⟨by rw [← List.reverse_reverse a', q.2]; simp, by rw [← List.reverse_reverse b', q.1]; simp⟩
    · have q := this.2 (by simpa using n)
      rcases x with e | ⟨a', b'⟩ <;> simp at q ⊢; exact q

theorem escapes_out {β : Type} {t} {w : World} {s} {y : R β} {K} {k : _ → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Out (Escapes t) s y K ↔ y = Then (out (escapes t) w s) k := out_iff (fun _ => escapes_iff) h
theorem plainB_out {β : Type} {t} {w : World} {s} {y : R β} {K} {k : _ → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Out (PlainB t) s y K ↔ y = Then (out (plainB t) w s) k := out_iff (fun _ => plainB_iff) h
theorem cutL_out {β : Type} {c t} {w : World} {s} {y : R β} {K} {k : _ → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Out (CutL c t) s y K ↔ y = Then (out (cutL c t) w s) k := out_iff (fun _ => cutL_iff) h
theorem cutR_out {β : Type} {c t} {w : World} {s} {y : R β} {K} {k : _ → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Out (CutR c t) s y K ↔ y = Then (out (cutR c t) w s) k := out_iff (fun _ => cutR_iff) h
theorem encodeBy_out {β : Type} {codec why ok f t} {w : World} {s} {y : R β} {K} {k : _ → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Out (Sl.EncodeBy codec why ok f t) s y K ↔ y = Then (out (Sl.encodeBy codec why ok f t) w s) k := out_iff (fun _ => Sl.encodeBy_iff) h
/-- A for statement with nothing behind it -/
theorem for_last {σ : Type} {v} {a : σ} {B : σ → V → S → R σ → Prop} {b : σ → V → L σ} {w s y} (hB : ∀ a x s r, B a x s r ↔ Gives (b a x) w s r) : For v a B w s y (fun v s => y = (.ok v, s)) ↔ Gives (forL v a b) w s y := gives_ret (for_iff hB fun _ _ => gives_pure)
macro_rules | `(tactic| cz1) => `(tactic| first
  | with_reducible refine step_iff (fun _ h => jsonA_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => escapes_out h) fun _ _ => ?_
  | with_reducible exact last_iff (escapes_out fun _ _ => Iff.rfl)
  | with_reducible refine step_iff (fun _ h => plainB_out h) fun _ _ => ?_
  | with_reducible exact last_iff (plainB_out fun _ _ => Iff.rfl)
  | with_reducible refine step_iff (fun _ h => cutL_out h) fun _ _ => ?_
  | with_reducible exact last_iff (cutL_out fun _ _ => Iff.rfl)
  | with_reducible refine step_iff (fun _ h => cutR_out h) fun _ _ => ?_
  | with_reducible exact last_iff (cutR_out fun _ _ => Iff.rfl)
  | with_reducible refine step_iff (fun _ h => encodeBy_out h) fun _ _ => ?_
  | with_reducible exact last_iff (encodeBy_out fun _ _ => Iff.rfl)
  | with_reducible refine step_iff (fun _ h => leZero_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => subAt_iff h) fun _ _ => ?_
  | with_reducible refine withX_iff (fun _ _ => ?_) fun _ _ => ?_
  | with_reducible refine for_last fun _ _ _ _ => ?_
  | fail "no step")
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Rs
