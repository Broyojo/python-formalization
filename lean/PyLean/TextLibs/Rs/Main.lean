import PyLean.TextLibs.Rs.Track

/-! Lib/multiprocessing/resource_tracker.py:397-495, CPython 3.15.2: _decode_message() and main(), the process that keeps track -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Rs

open PyLean PyLean.CoreLibs.Cli Cn Ct
open PyLean.TextLibs.Bd (T)
open PyLean.Binary64 (F64)

/-- The bytes of a line; another value fails at `line.startswith(b'{')`. -/
def lineM (v : V) : M T := match rawIn v with
  | some t => return t | none => match v with
    | .str _ => raise (typeX (cs "startswith first arg must be str or a tuple of str, not bytes")) | v => if plain v = true then raise (noAttrOf v "startswith") else raise badShape
def LineAt {β : Type} (v : V) (s : S) (y : R β) (K : T → S → Prop) : Prop := (∀ t, rawIn v = some t → K t s) ∧ (∀ t, v = .str t → y = (.error (typeX (cs "startswith first arg must be str or a tuple of str, not bytes")), s)) ∧
  (rawIn v = none → (∀ t, v ≠ .str t) → (plain v = true → y = (.error (builtinX "AttributeError" [] (cs "'" ++ (typeName v ++ cs "' object has no attribute 'startswith'"))), s)) ∧ (¬plain v = true → y = (.error badShape, s)))
theorem noStart {v : V} : noAttrOf v "startswith" = builtinX "AttributeError" [] (cs "'" ++ (typeName v ++ cs "' object has no attribute 'startswith'")) := by unfold noAttrOf; rfl
theorem lineM_iff {β : Type} {v} {w : World} {s} {y : R β} {K} {k : T → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : LineAt v s y K ↔ y = Then (lineM v w s) k := by
  unfold LineAt lineM; rw [← noStart]; cases e : rawIn v with
  | some t => exact Iff.trans ⟨fun g => g.1 t rfl, fun g => ⟨fun _ q => (by cases q; exact g), fun _ q => (by subst q; cases e), nofun⟩⟩ (h _ _)
  | none => cases v with
    | str t => exact ⟨fun g => g.2.1 t rfl, fun g => ⟨nofun, fun _ _ => g, fun _ q => absurd rfl (q t)⟩⟩
    | _ => dsimp only; rw [ite_run, then_ite]; exact Iff.trans ⟨fun g => g.2.2 rfl nofun, fun g => ⟨nofun, nofun, fun _ _ => g⟩⟩ (if_iff Iff.rfl Iff.rfl)
/-- `obj[k]` for what json.loads() gives: a dict, a list, a text, a number or None; the text k is written with its quotes in a KeyError. -/
def fieldV (o : V) (k : String) : Except X V := match pairsIn o with
  | some l => (match l.find? fun p => p.1 = .str (cs k) with | some p => .ok p.2 | none => .error (builtinX "KeyError" ["LookupError"] (cs ("'" ++ k ++ "'"))))
  | none => match kdOf o with
    | .lst _ => .error (typeX (cs "list indices must be integers or slices, not str")) | .str _ => .error (typeX (cs "string indices must be integers, not 'str'"))
    | _ => if (numOf o).isSome = true ∨ (fltOf o).isSome = true ∨ o = .none then .error (typeX (cs "'" ++ (kindName o ++ cs "' object is not subscriptable"))) else .error badShape
def FieldAt (o : V) (k : String) (x : Except X V) : Prop :=
  (∀ l, pairsIn o = some l → (∀ a p b, l = a ++ p :: b → (∀ q ∈ a, q.1 ≠ .str (cs k)) → p.1 = .str (cs k) → x = .ok p.2) ∧ ((∀ q ∈ l, q.1 ≠ .str (cs k)) → x = .error (builtinX "KeyError" ["LookupError"] (cs ("'" ++ k ++ "'"))))) ∧
  (pairsIn o = none → (∀ l, kdOf o = .lst l → x = .error (typeX (cs "list indices must be integers or slices, not str"))) ∧ (∀ t, kdOf o = .str t → x = .error (typeX (cs "string indices must be integers, not 'str'"))) ∧
    ((∀ l, kdOf o ≠ .lst l) → (∀ t, kdOf o ≠ .str t) → ((numOf o).isSome = true ∨ (fltOf o).isSome = true ∨ o = .none → x = .error (typeX (cs "'" ++ (kindName o ++ cs "' object is not subscriptable")))) ∧ (¬((numOf o).isSome = true ∨ (fltOf o).isSome = true ∨ o = .none) → x = .error badShape)))
/-- The first entry with a property, and none of those before it has it -/
theorem find_at {α : Type} (p : α → Bool) : ∀ l : List α, (∃ a c b, l = a ++ c :: b ∧ (∀ q ∈ a, p q = false) ∧ p c = true ∧ l.find? p = some c) ∨ ((∀ q ∈ l, p q = false) ∧ l.find? p = none)
  | [] => .inr ⟨by simp, rfl⟩
  | x :: l => by
    cases h : p x with
    | true => exact .inl ⟨[], x, l, rfl, by simp, h, by simp [h]⟩
    | false => rcases find_at p l with ⟨a, c, b, rfl, h1, h2, h3⟩ | ⟨h1, h2⟩
               · exact .inl ⟨x :: a, c, b, rfl, by simpa [h] using h1, h2, by simp [h, h3]⟩
               · exact .inr ⟨by simpa [h] using h1, by simp [h, h2]⟩
theorem find_one {α : Type} {p : α → Bool} {a : List α} {c b} (h1 : ∀ q ∈ a, p q = false) (h2 : p c = true) : (a ++ c :: b).find? p = some c := by
  induction a with
  | nil => simp [h2]
  | cons x a ih => rw [List.cons_append, List.find?_cons, h1 x (by simp)]; exact ih fun q hq => h1 q (by simp [hq])
theorem fieldV_iff {o k x} : FieldAt o k x ↔ x = fieldV o k := by
  unfold FieldAt fieldV; cases pairsIn o with
  | some l =>
    refine Iff.trans ⟨fun g => g.1 l rfl, fun g => ⟨fun _ e => (by cases e; exact g), nofun⟩⟩ ?_
    dsimp only; rcases find_at (fun p : V × V => decide (p.1 = .str (cs k))) l with ⟨a, c, b, e, h1, h2, h3⟩ | ⟨h1, h2⟩
    · rw [h3]; exact ⟨fun g => g.1 a c b e (by simpa using h1) (by simpa using h2), fun g => ⟨fun a' p b' e' g1 g2 => (by
        have := find_one (p := fun p : V × V => decide (p.1 = .str (cs k))) (b := b') (by simpa using g1) (by simpa using g2); rw [← e', h3] at this; cases this; exact g),
        fun n => absurd (by simpa using h2) (n c (by rw [e]; simp))⟩⟩
    · rw [h2]; exact ⟨fun g => g.2 (by simpa using h1), fun g => ⟨fun a p b e _ g2 => (by have := h1 p (by rw [e]; simp); simp only [decide_eq_false_iff_not] at this; exact absurd g2 this), fun _ => g⟩⟩
  | none =>
    refine Iff.trans ⟨fun g => g.2 rfl, fun g => ⟨nofun, fun _ => g⟩⟩ ?_
    dsimp only; cases kdOf o with
    | lst l => exact ⟨fun g => g.1 l rfl, fun g => ⟨fun _ _ => g, nofun, fun n => absurd rfl (n l)⟩⟩
    | str t => exact ⟨fun g => g.2.1 t rfl, fun g => ⟨nofun, fun _ _ => g, fun _ n => absurd rfl (n t)⟩⟩
    | _ => refine Iff.trans ⟨fun g => g.2.2 nofun nofun, fun g => ⟨nofun, nofun, fun _ _ => g⟩⟩ ?_; dsimp only; split <;> simp_all
/-- `obj.get('base64_name', '')` for a dict -/
def nameField (o : V) : V := match pairsIn o with | some l => (l.find? fun p => p.1 = .str (cs "base64_name")).elim (st "") (·.2) | none => st ""
def NameFieldAt (o v : V) : Prop := ∀ l, pairsIn o = some l → (∀ a p b, l = a ++ p :: b → (∀ q ∈ a, q.1 ≠ .str (cs "base64_name")) → p.1 = .str (cs "base64_name") → v = p.2) ∧ ((∀ q ∈ l, q.1 ≠ .str (cs "base64_name")) → v = .str (cs ""))
theorem nameField_is {o : V} {l} (h : pairsIn o = some l) {v} : NameFieldAt o v ↔ v = nameField o := by
  unfold NameFieldAt nameField; rw [h]; refine Iff.trans ⟨fun g => g l rfl, fun g _ e => by cases e; exact g⟩ ?_
  dsimp only; rcases find_at (fun p : V × V => decide (p.1 = .str (cs "base64_name"))) l with ⟨a, c, b, e, h1, h2, h3⟩ | ⟨h1, h2⟩
  · rw [h3]; exact ⟨fun g => g.1 a c b e (by simpa using h1) (by simpa using h2), fun g => ⟨fun a' p b' e' g1 g2 => (by
      have := find_one (p := fun p : V × V => decide (p.1 = .str (cs "base64_name"))) (b := b') (by simpa using g1) (by simpa using g2); rw [← e', h3] at this; cases this; exact g),
      fun n => absurd (by simpa using h2) (n c (by rw [e]; simp))⟩⟩
  · rw [h2]; exact ⟨fun g => g.2 (by simpa using h1), fun g => ⟨fun a p b e _ g2 => (by have := h1 p (by rw [e]; simp); simp only [decide_eq_false_iff_not] at this; exact absurd g2 this), fun _ => g⟩⟩
/-- The three fields when each is a text -/
def threeT (a b c : V) : Option (T × T × T) := match a, b, c with | .str x, .str z, .str t => some (x, z, t) | _, _, _ => none
theorem threeT_iff {a b c r} : threeT a b c = some r ↔ a = .str r.1 ∧ b = .str r.2.1 ∧ c = .str r.2.2 := by
  constructor
  · intro h; unfold threeT at h; split at h
    · cases h; exact ⟨rfl, rfl, rfl⟩
    · cases h
  · rintro ⟨rfl, rfl, rfl⟩; rfl
/-- The bytes that base64.urlsafe_b64decode() gave, as a text: UTF-8, and a byte that is none of it is a surrogate. -/
def nameText (v : V) : Except X T := match rawIn v with | some b => (match UnicodeObj.utf8Decode b .surrogateescape with | .ok t => .ok t | .error _ => .error badShape) | none => .error badShape
def NameText (v : V) (x : Except X T) : Prop := (∀ b t, rawIn v = some b → UnicodeObj.utf8Decode b .surrogateescape = .ok t → x = .ok t) ∧ ((¬∃ b t, rawIn v = some b ∧ UnicodeObj.utf8Decode b .surrogateescape = .ok t) → x = .error badShape)
theorem nameText_iff {v x} : NameText v x ↔ x = nameText v := by
  unfold NameText nameText; cases rawIn v with
  | none => simp
  | some b => dsimp only; cases h : UnicodeObj.utf8Decode b .surrogateescape with
    | ok t => exact ⟨fun g => g.1 b t rfl h, fun g => ⟨fun _ _ e q => (by cases e; rw [h] at q; cases q; exact g), fun n => absurd ⟨b, t, rfl, h⟩ n⟩⟩
    | error e => exact ⟨fun g => g.2 fun ⟨_, _, e, q⟩ => (by cases e; rw [h] at q; cases q), fun g => ⟨fun _ _ e q => (by cases e; rw [h] at q; cases q), fun _ => g⟩⟩
/-- The white space of bytes.strip() -/
def isWs (c : Nat) : Bool := c == 32 || (9 ≤ c && c ≤ 13)
def stripB (b : T) : T := ((b.dropWhile isWs).reverse.dropWhile isWs).reverse
def StripB (b x : T) : Prop := ∃ p q, b = p ++ (x ++ q) ∧ (∀ c ∈ p, isWs c = true) ∧ (∀ c ∈ q, isWs c = true) ∧ (∀ c, x.head? = some c → isWs c = false) ∧ ∀ c, x.getLast? = some c → isWs c = false
theorem dropW {p : Nat → Bool} {a b : T} (h : ∀ c ∈ a, p c = true) (g : ∀ c, b.head? = some c → p c = false) : (a ++ b).dropWhile p = b := (Sl.split_at p h g).2
theorem stripB_iff {b x} : StripB b x ↔ x = stripB b := by
  have one : ∀ {x}, StripB b x → x = stripB b := by
    rintro x ⟨p, q, rfl, hp, hq, h1, h2⟩; unfold stripB
    by_cases e : x = []
    · subst e; rw [show p ++ ([] ++ q) = (p ++ q) ++ [] by simp, dropW (by intro c hc; rcases List.mem_append.1 hc with h | h; exact hp c h; exact hq c h) (by simp)]; rfl
    · rw [dropW hp (by intro c hc; cases x with | nil => exact absurd rfl e | cons d x => exact h1 c hc), List.reverse_append, dropW (by simpa using hq) (by simpa [List.head?_reverse] using h2)]; simp
  refine ⟨one, ?_⟩; rintro rfl
  obtain ⟨p, r, rfl, hp, hr⟩ := Sl.split_has isWs b
  obtain ⟨q, x, e, hq, hx⟩ := Sl.split_has isWs r.reverse
  have er : r = x.reverse ++ q.reverse := by rw [← List.reverse_reverse r, e]; simp
  have : StripB (p ++ r) x.reverse := ⟨p, q.reverse, by rw [er], hp, by simpa using hq, fun c hc => hr c (by rw [er]; cases h : x.reverse with | nil => rw [h] at hc; cases hc | cons d l => rw [h] at hc; exact hc), by simpa using hx⟩
  exact one this ▸ this
theorem fieldV_out {β : Type} {o} {j : String} {w : World} {s} {y : R β} {K} {k : _ → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Out (FieldAt o j) s y K ↔ y = Then (out (fieldV o j) w s) k := out_iff (fun _ => fieldV_iff) h
theorem nameText_out {β : Type} {v} {w : World} {s} {y : R β} {K} {k : _ → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Out (NameText v) s y K ↔ y = Then (out (nameText v) w s) k := out_iff (fun _ => nameText_iff) h
macro_rules | `(tactic| cz1) => `(tactic| first
  | with_reducible refine step_iff (fun _ h => lineM_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => fieldV_out h) fun _ _ => ?_
  | with_reducible exact last_iff (fieldV_out fun _ _ => Iff.rfl)
  | with_reducible refine step_iff (fun _ h => nameText_out h) fun _ _ => ?_
  | with_reducible exact last_iff (nameText_out fun _ _ => Iff.rfl)
  | fail "no step")

/-- The object of a JSON line v with the bytes b (:399-402) -/
def loadLine (v : V) (b : T) : L V := do match ← tryL (do let t ← lift (out (plainB b)); let o ← fn "json.loads" [.str t] []; return o) ["Exception"] with | .inl e => (do let r ← lift (repA v); let _ ← fn "raise from" [excObj (builtinX "ValueError" [] (cs "malformed resource_tracker message: " ++ r)), excObj e] []; fail (builtinX "ValueError" [] (cs "malformed resource_tracker message: " ++ r))) | .inr o => (return o)
def LoadLineAt (v : V) (b : T) (w : World) (s : S) (y : R V) : Prop := Caught (fun z0 : R V => Out (PlainB b) s z0 fun t s => On (w.ask "json.loads" [.str t] s []) z0 fun o s => z0 = (.ok o, s)) ["Exception"] y (fun e s => RepW w y .whole v s fun r s => On (w.ask "raise from" [excObj (builtinX "ValueError" [] (cs "malformed resource_tracker message: " ++ r)), excObj e] s []) y fun _ s => y = (.error (builtinX "ValueError" [] (cs "malformed resource_tracker message: " ++ r)), s)) fun o s => y = (.ok o, s)
theorem loadLine_iff {v b w s y} : LoadLineAt v b w s y ↔ Gives (loadLine v b) w s y := by unfold LoadLineAt loadLine; cz

/-- The name for the text c in Base64 (:411-414) -/
def nameOf (c : T) : L T := do match ← tryL (do let b ← fn "base64.urlsafe_b64decode" [.str c] []; let n ← lift (out (nameText b)); return n) ["ValueError"] with | .inl e => (do let r ← lift (repA (.str c)); let _ ← fn "raise from" [excObj (builtinX "ValueError" [] (cs "malformed resource_tracker base64_name: " ++ r)), excObj e] []; fail (builtinX "ValueError" [] (cs "malformed resource_tracker base64_name: " ++ r))) | .inr n => (return n)
def NameOfAt (c : T) (w : World) (s : S) (y : R T) : Prop := Caught (fun z1 : R T => On (w.ask "base64.urlsafe_b64decode" [.str c] s []) z1 fun b s => Out (NameText b) s z1 fun n s => z1 = (.ok n, s)) ["ValueError"] y (fun e s => RepW w y .whole (.str c) s fun r s => On (w.ask "raise from" [excObj (builtinX "ValueError" [] (cs "malformed resource_tracker base64_name: " ++ r)), excObj e] s []) y fun _ s => y = (.error (builtinX "ValueError" [] (cs "malformed resource_tracker base64_name: " ++ r)), s)) fun n s => y = (.ok n, s)
theorem nameOf_iff {c w s y} : NameOfAt c w s y ↔ Gives (nameOf c) w s y := by unfold NameOfAt nameOf; cz

/-- The check of the three fields and the name (:406-414) -/
def decodeName (o c r : V) : L (T × T × T) := match threeT c r (nameField o) with
  | some q => do let n ← nameOf q.2.2; return (q.1, q.2.1, n)
  | none => do let t ← lift (repA o); fail (builtinX "ValueError" [] (cs "malformed resource_tracker fields: " ++ t))
def DecodeNameAt (o c r : V) (w : World) (s : S) (y : R (T × T × T)) : Prop := (∀ x z t, c = .str x → r = .str z → nameField o = .str t → Behind (NameOfAt t w s) y fun n s => y = (.ok (x, z, n), s)) ∧
  ((¬∃ x z t, c = .str x ∧ r = .str z ∧ nameField o = .str t) → RepW w y .whole o s fun t s => y = (.error (builtinX "ValueError" [] (cs "malformed resource_tracker fields: " ++ t)), s))
theorem decodeName_iff {o c r w s y} : DecodeNameAt o c r w s y ↔ Gives (decodeName o c r) w s y := by
  unfold DecodeNameAt decodeName; cases e : threeT c r (nameField o) with
  | some q => obtain ⟨h1, h2, h3⟩ := threeT_iff.1 e
              exact Iff.trans ⟨fun g => g.1 _ _ _ h1 h2 h3, fun g => ⟨fun x z t e1 e2 e3 => (by rw [h1] at e1; rw [h2] at e2; rw [h3] at e3; cases e1; cases e2; cases e3; exact g), fun n => absurd ⟨_, _, _, h1, h2, h3⟩ n⟩⟩ (behind_iff (fun _ => nameOf_iff) fun _ _ => gives_pure)
  | none => have n : ¬∃ x z t, c = .str x ∧ r = .str z ∧ nameField o = .str t := fun ⟨x, z, t, h1, h2, h3⟩ => by rw [(threeT_iff (r := (x, z, t))).2 ⟨h1, h2, h3⟩] at e; cases e
            exact Iff.trans ⟨fun g => g.2 n, fun g => ⟨fun x z t h1 h2 h3 => absurd ⟨x, z, t, h1, h2, h3⟩ n, fun _ => g⟩⟩ (by cz)

/-- A JSON line (:399-414): the command, the type and the name -/
def decodeJson (v : V) (b : T) : L (T × T × T) := do let o ← loadLine v b; let c ← lift (out (fieldV o "cmd")); let r ← lift (out (fieldV o "rtype")); decodeName o c r
def DecodeJsonAt (v : V) (b : T) (w : World) (s : S) (y : R (T × T × T)) : Prop := Behind (LoadLineAt v b w s) y fun o s => Out (FieldAt o "cmd") s y fun c s => Out (FieldAt o "rtype") s y fun r s => DecodeNameAt o c r w s y
theorem decodeJson_iff {v b w s y} : DecodeJsonAt v b w s y ↔ Gives (decodeJson v b) w s y := by unfold DecodeJsonAt decodeJson; repeat' (first | cz1 | exact loadLine_iff | exact decodeName_iff | refine behind_iff (fun _ => loadLine_iff) fun _ _ => ?_ | refine behind_iff (fun _ => decodeName_iff) fun _ _ => ?_)

/-- A line of the simple format (:416-417): `cmd:name:rtype`, where the name may have colons -/
def decodeSimple (b : T) : L (T × T × T) := do let t ← lift (out (plainB (stripB b))); let p ← lift (out (cutL 58 t)); let q ← lift (out (cutR 58 p.2)); return (p.1, q.2, q.1)
def DecodeSimpleAt (b : T) (w : World) (s : S) (y : R (T × T × T)) : Prop := Out (PlainB (stripB b)) s y fun t s => Out (CutL 58 t) s y fun p s => Out (CutR 58 p.2) s y fun q s => y = (.ok (p.1, q.2, q.1), s)
theorem decodeSimple_iff {b w s y} : DecodeSimpleAt b w s y ↔ Gives (decodeSimple b) w s y := by unfold DecodeSimpleAt decodeSimple; cz

/-- What _decode_message gives: cmd, rtype and name -/
def decodeP (v : V) : L (T × T × T) := do let b ← lift (lineM v); if b.head? = some 123 then decodeJson v b else decodeSimple b
def DecodePAt (v : V) (w : World) (s : S) (y : R (T × T × T)) : Prop := LineAt v s y fun b s => (b.head? = some 123 → DecodeJsonAt v b w s y) ∧ (¬(b.head? = some 123) → DecodeSimpleAt b w s y)
theorem decodeP_iff {v w s y} : DecodePAt v w s y ↔ Gives (decodeP v) w s y := by unfold DecodePAt decodeP; repeat' (first | cz1 | exact decodeJson_iff | exact decodeSimple_iff | refine behind_iff (fun _ => decodeJson_iff) fun _ _ => ?_ | refine behind_iff (fun _ => decodeSimple_iff) fun _ _ => ?_)

/-- _decode_message (:397-418) -/
def decodeMessage (v : V) : L V := do let q ← decodeP v; return (V.list [V.str q.1, V.str q.2.1, V.str q.2.2])
def DecodeMessageAt (v : V) (w : World) (s : S) (y : R V) : Prop := Behind (DecodePAt v w s) y fun q s => y = (.ok (V.list [V.str q.1, V.str q.2.1, V.str q.2.2]), s)
theorem decodeMessage_iff {v w s y} : DecodeMessageAt v w s y ↔ Gives (decodeMessage v) w s y := by unfold DecodeMessageAt decodeMessage; repeat' (first | cz1 | exact decodeP_iff | refine behind_iff (fun _ => decodeP_iff) fun _ _ => ?_)

/-! ### main -/
/-- A resource type, its function in _CLEANUP_FUNCS, and the names that are registered, without a name twice -/
abbrev Row := T × V × List T
/-- The cache, and exit_code -/
abbrev Kept := List Row × Int
def rowOf (l : List Row) (t : T) : Option Row := l.find? fun x => decide (x.1 = t)
/-- The names of the type t go through f. -/
def upRow (l : List Row) (t : T) (f : List T → List T) : List Row := l.map fun x => if x.1 = t then (x.1, x.2.1, f x.2.2) else x
def addName (n : T) (l : List T) : List T := if n ∈ l then l else l ++ [n]

def unknownX (q : T × T × T) : X := builtinX "ValueError" [] (cs "Cannot register " ++ (q.2.2 ++ (cs " for automatic cleanup: unknown resource type " ++ q.2.1)))
/-- The type t has no function: it is not in the table, or None is there. -/
def Strange (l : List Row) (t : T) : Prop := ∀ x, rowOf l t = some x → x.2.1 = .none

/-- One message for the cache l (:444-457) -/
def message (l : List Row) (q : T × T × T) : L (List Row) := match rowOf l q.2.1 with
  | none => fail (unknownX q)
  | some x => if x.2.1 = .none then fail (unknownX q) else if q.1 = cs "REGISTER" then return upRow l q.2.1 (addName q.2.2)
    else if q.1 = cs "UNREGISTER" then (if q.2.2 ∈ x.2.2 then return upRow l q.2.1 (·.filter (· ≠ q.2.2)) else do let r ← lift (repA (.str q.2.2)); fail (builtinX "KeyError" ["LookupError"] r))
    else if q.1 = cs "PROBE" then return l else do let r ← lift (repA (.str q.1)); fail (builtinX "RuntimeError" [] (cs "unrecognized command " ++ r))

def MessageAt (l : List Row) (q : T × T × T) (w : World) (s : S) (y : R (List Row)) : Prop :=
  (Strange l q.2.1 → y = (.error (builtinX "ValueError" [] (cs "Cannot register " ++ (q.2.2 ++ (cs " for automatic cleanup: unknown resource type " ++ q.2.1)))), s)) ∧ ∀ x, rowOf l q.2.1 = some x → x.2.1 ≠ .none →
    (q.1 = cs "REGISTER" → y = (.ok (upRow l q.2.1 fun a => if q.2.2 ∈ a then a else a ++ [q.2.2]), s)) ∧
    (q.1 = cs "UNREGISTER" → (q.2.2 ∈ x.2.2 → y = (.ok (upRow l q.2.1 fun a => a.filter fun n => n ≠ q.2.2), s)) ∧ (q.2.2 ∉ x.2.2 → RepW w y .whole (.str q.2.2) s fun r s => y = (.error (builtinX "KeyError" ["LookupError"] r), s))) ∧
    (q.1 = cs "PROBE" → y = (.ok l, s)) ∧
    (q.1 ≠ cs "REGISTER" → q.1 ≠ cs "UNREGISTER" → q.1 ≠ cs "PROBE" → RepW w y .whole (.str q.1) s fun r s => y = (.error (builtinX "RuntimeError" [] (cs "unrecognized command " ++ r)), s))
theorem message_iff {l q w s y} : MessageAt l q w s y ↔ Gives (message l q) w s y := by
  have d1 : cs "REGISTER" ≠ cs "UNREGISTER" := by decide
  have d2 : cs "REGISTER" ≠ cs "PROBE" := by decide
  have d3 : cs "UNREGISTER" ≠ cs "PROBE" := by decide
  unfold MessageAt message Strange; cases e : rowOf l q.2.1 with
  | none => exact Iff.trans ⟨fun g => g.1 nofun, fun g => ⟨fun _ => g, nofun⟩⟩ gives_raise
  | some x =>
    dsimp only; by_cases h : x.2.1 = .none
    · rw [if_pos h]; exact Iff.trans ⟨fun g => g.1 fun _ e => (by cases e; exact h), fun g => ⟨fun _ => g, fun _ e n => by cases e; exact absurd h n⟩⟩ gives_raise
    rw [if_neg h]; refine Iff.trans ⟨fun g => g.2 x rfl h, fun g => ⟨fun k => absurd (k x rfl) h, fun _ e _ => by cases e; exact g⟩⟩ ?_
    by_cases h1 : q.1 = cs "REGISTER"
    · rw [if_pos h1]; exact Iff.trans ⟨fun g => g.1 h1, fun g => ⟨fun _ => g, fun k => absurd (h1.symm.trans k) d1, fun k => absurd (h1.symm.trans k) d2, fun n => absurd h1 n⟩⟩ gives_pure
    rw [if_neg h1]; by_cases h2 : q.1 = cs "UNREGISTER"
    · rw [if_pos h2]; refine Iff.trans ⟨fun g => g.2.1 h2, fun g => ⟨fun k => absurd k h1, fun _ => g, fun k => absurd (h2.symm.trans k) d3, fun _ n => absurd h2 n⟩⟩ ?_
      exact gives_if gives_pure (by cz)
    rw [if_neg h2]; by_cases h3 : q.1 = cs "PROBE"
    · rw [if_pos h3]; exact Iff.trans ⟨fun g => g.2.2.1 h3, fun g => ⟨fun k => absurd k h1, fun k => absurd k h2, fun _ => g, fun _ _ n => absurd h3 n⟩⟩ gives_pure
    rw [if_neg h3]; exact Iff.trans ⟨fun g => g.2.2.2 h1 h2 h3, fun g => ⟨fun k => absurd k h1, fun k => absurd k h2, fun k => absurd k h3, fun _ _ _ => g⟩⟩ (by cz)

/-- The body of the loop for a line v (:442-463) -/
def lineTurn (a : Kept) (v : V) : L Kept := do match ← tryL (do let q ← decodeP v; message a.1 q) ["Exception"] with | .inl e => (do match ← tryL (do let _ ← fn "sys.excepthook" [excObj e] (handling e); return V.none) ["BaseException"] with | .inl _x => (return (a.1, (3 : Int))) | .inr _v => (return (a.1, (3 : Int)))) | .inr l => (return (l, a.2))
def LineTurnAt (a : Kept) (v : V) (w : World) (s : S) (y : R Kept) : Prop := Caught (fun z3 : R (List Row) => Behind (DecodePAt v w s) z3 fun q s => MessageAt a.1 q w s z3) ["Exception"] y (fun e s => Caught (fun z2 : R V => On (w.ask "sys.excepthook" [excObj e] s (handling e)) z2 fun _ s => z2 = (.ok V.none, s)) ["BaseException"] y (fun _x s => y = (.ok (a.1, (3 : Int)), s)) fun _v s => y = (.ok (a.1, (3 : Int)), s)) fun l s => y = (.ok (l, a.2), s)
theorem lineTurn_iff {a v w s y} : LineTurnAt a v w s y ↔ Gives (lineTurn a v) w s y := by unfold LineTurnAt lineTurn; repeat' (first | cz1 | exact decodeP_iff | exact message_iff | refine behind_iff (fun _ => decodeP_iff) fun _ _ => ?_ | refine behind_iff (fun _ => message_iff) fun _ _ => ?_)

/-- One turn of `for line in f`: the end is what the cache and exit_code are then, with the exception that ended the loop when there is one. -/
def readTurn (p : Src × Kept) : L ((Src × Kept) ⊕ (Kept × Option X)) := do
  match ← tryL (lift (nextM p.1)) ["BaseException"] with
  | .inl e => return .inr (p.2, some e)
  | .inr none => return .inr (p.2, none)
  | .inr (some (v, i)) => do match ← tryL (lineTurn p.2 v) ["BaseException"] with | .inl e => return .inr (p.2, some e) | .inr a => return .inl (i, a)
def ReadTurnAt (p : Src × Kept) (w : World) (s : S) (y : R ((Src × Kept) ⊕ (Kept × Option X))) : Prop :=
  Caught (fun z : R (Option (V × Src)) => Member p.1 w s z (fun s => z = (.ok none, s)) fun v i s => z = (.ok (some (v, i)), s)) ["BaseException"] y (fun e s => y = (.ok (.inr (p.2, some e)), s)) fun o s =>
    (o = none → y = (.ok (.inr (p.2, none)), s)) ∧ ∀ v i, o = some (v, i) → Caught (LineTurnAt p.2 v w s) ["BaseException"] y (fun e s => y = (.ok (.inr (p.2, some e)), s)) fun a s => y = (.ok (.inl (i, a)), s)
theorem readTurn_iff {p w s y} : ReadTurnAt p w s y ↔ Gives (readTurn p) w s y := by
  unfold ReadTurnAt readTurn; refine caught_iff (fun _ => last_iff (member_iff (fun _ => Iff.rfl) fun _ _ _ => Iff.rfl)) (fun _ _ => gives_pure) fun o s => ?_
  cases o with
  | none => exact Iff.trans ⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, nofun⟩⟩ gives_pure
  | some q => obtain ⟨v, i⟩ := q; exact Iff.trans ⟨fun g => g.2 v i rfl, fun g => ⟨nofun, fun _ _ e => by cases e; exact g⟩⟩ (caught_iff (fun _ => lineTurn_iff) (fun _ _ => gives_pure) fun _ _ => gives_pure)

/-- `for line in f` -/
def readFile (f : V) (c : Kept) : L (Kept × Option X) := do match ← tryL (do let q ← lift (srcM f); return q) ["BaseException"] with | .inl e => (return (c, some e)) | .inr q => (loop (readTurn) (q, c))
def ReadFileAt (f : V) (c : Kept) (w : World) (s : S) (y : R (Kept × Option X)) : Prop := Caught (fun z4 : R Src => Source f w s z4 fun q s => z4 = (.ok q, s)) ["BaseException"] y (fun e s => y = (.ok (c, some e), s)) fun q s => Runs (fun p s r => ReadTurnAt p w s r) (q, c) s y
theorem readFile_iff {f c w s y} : ReadFileAt f c w s y ↔ Gives (readFile f c) w s y := by unfold ReadFileAt readFile; refine caught_iff (fun _ => last_iff (source_iff fun _ _ => Iff.rfl)) (fun _ _ => gives_pure) fun _ _ => by dsimp only; exact gives_loop (step := readTurn) fun p s y => @readTurn_iff p w s y

/-- The end of the with statement: the exception that is on its way behind it -/
def closeFile (f : V) (r : Kept × Option X) : L (Option X) := do match r.2 with | none => (do let _ ← lift (call "with end" [f, V.none]); return none) | some e => (do let x ← lift (call "with end" [f, excObj e]); let b ← is x; if b = true then return none else return some e)
def CloseFileAt (f : V) (r : Kept × Option X) (w : World) (s : S) (y : R (Option X)) : Prop := (r.2 = none → On (w.ask "with end" [f, V.none] s) y fun _ s => y = (.ok none, s)) ∧ ∀ e, r.2 = some e → On (w.ask "with end" [f, excObj e] s) y fun x s => Truth x w s y fun b s => (b = true → y = (.ok none, s)) ∧ (¬b = true → y = (.ok (some e), s))
theorem closeFile_iff {f r w s y} : CloseFileAt f r w s y ↔ Gives (closeFile f r) w s y := by
  unfold CloseFileAt closeFile; cases r.2 with
  | none => exact Iff.trans ⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, nofun⟩⟩ (by cz)
  | some e => exact Iff.trans ⟨fun g => g.2 e rfl, fun g => ⟨nofun, fun _ q => by cases q; exact g⟩⟩ (by cz)

/-- The try part of main() (:438-463), which is never left by an exception here: the exception is given -/
def mainTry (fd : V) (c : Kept) : L (Kept × Option X) := do match ← tryL (do let f ← fn "open" [fd, st "rb"] []; if plain f = true then fail (builtinX "TypeError" [] (cs "'" ++ (kindName f ++ (cs "' object does not support the context manager protocol (missed __exit__ method)")))) else do let g ← fn "with" [f] []; return (f, g)) ["BaseException"] with | .inl e => (return (c, some e)) | .inr p => (do let r ← readFile p.2 c; do match ← tryL (closeFile p.1 r) ["BaseException"] with | .inl e => (return (r.1, some e)) | .inr o => (return (r.1, o)))
def MainTryAt (fd : V) (c : Kept) (w : World) (s : S) (y : R (Kept × Option X)) : Prop := Caught (fun z6 : R (V × V) => On (w.ask "open" [fd, st "rb"] s []) z6 fun f s => (plain f = true → z6 = (.error (builtinX "TypeError" [] (cs "'" ++ (kindName f ++ (cs "' object does not support the context manager protocol (missed __exit__ method)")))), s)) ∧ (¬(plain f = true) → On (w.ask "with" [f] s []) z6 fun g s => z6 = (.ok (f, g), s))) ["BaseException"] y (fun e s => y = (.ok (c, some e), s)) fun p s => Behind (ReadFileAt p.2 c w s) y fun r s => Caught (fun z5 : R (Option X) => CloseFileAt p.1 r w s z5) ["BaseException"] y (fun e s => y = (.ok (r.1, some e), s)) fun o s => y = (.ok (r.1, o), s)
theorem mainTry_iff {fd c w s y} : MainTryAt fd c w s y ↔ Gives (mainTry fd c) w s y := by unfold MainTryAt mainTry; repeat' (first | cz1 | exact readFile_iff | exact closeFile_iff | refine behind_iff (fun _ => readFile_iff) fun _ _ => ?_ | refine behind_iff (fun _ => closeFile_iff) fun _ _ => ?_)

/-- One name (:486-493) -/
def cleanOne (h : Names) (f : V) (c : Int) (n : V) : L Int := do match ← tryL (do let _ ← app f [n] h; return c) ["Exception"] with | .inl e => (do let r ← lift (repA n); let _ ← fn "warnings.warn" [.str (cs "resource_tracker: " ++ (r ++ (cs ": " ++ e.text)))] (handling e); return (2 : Int)) | .inr c => (return c)
def CleanOneAt (h : Names) (f : V) (c : Int) (n : V) (w : World) (s : S) (y : R Int) : Prop := Caught (fun z7 : R Int => Called f [n] h w s z7 fun _ s => z7 = (.ok c, s)) ["Exception"] y (fun e s => RepW w y .whole n s fun r s => On (w.ask "warnings.warn" [.str (cs "resource_tracker: " ++ (r ++ (cs ": " ++ e.text)))] s (handling e)) y fun _ s => y = (.ok (2 : Int), s)) fun c s => y = (.ok c, s)
theorem cleanOne_iff {h f c n w s y} : CleanOneAt h f c n w s y ↔ Gives (cleanOne h f c n) w s y := by unfold CleanOneAt cleanOne; cz

/-- The names of a set in the order in which it gives them: the outside has this order. -/
abbrev inOrder (v : V) : List V := v.members.getD []

/-- The warning for a type with names that are left (:468-481); an Exception of it is dropped. -/
def warnLeak (h : Names) (o : V) (x : Row) : L Unit := do match ← tryL (do let r ← lift (repA ((inOrder o).getD 0 .none)); let u ← lift (repW (.tail (cs "}")) (V.list ((inOrder o).drop 1))); let _ ← fn "warnings.warn" [.str (cs "resource_tracker: There appear to be " ++ (Bd.num x.2.2.length ++ (cs " leaked " ++ (x.1 ++ (cs " objects to clean up at shutdown: {" ++ (r ++ u))))))] h; return ()) ["Exception"] with | .inl _e => (return ()) | .inr _v => (return ())
def WarnLeakAt (h : Names) (o : V) (x : Row) (w : World) (s : S) (y : R Unit) : Prop := Caught (fun z8 : R Unit => RepW w z8 .whole ((inOrder o).getD 0 .none) s fun r s => RepW w z8 (.tail (cs "}")) (V.list ((inOrder o).drop 1)) s fun u s => On (w.ask "warnings.warn" [.str (cs "resource_tracker: There appear to be " ++ (Bd.num x.2.2.length ++ (cs " leaked " ++ (x.1 ++ (cs " objects to clean up at shutdown: {" ++ (r ++ u))))))] s h) z8 fun _ s => z8 = (.ok (), s)) ["Exception"] y (fun _e s => y = (.ok (), s)) fun _v s => y = (.ok (), s)
theorem warnLeak_iff {h o x w s y} : WarnLeakAt h o x w s y ↔ Gives (warnLeak h o x) w s y := by unfold WarnLeakAt warnLeak; cz

/-- One type (:466-493): exit_code is 1 when it has names, whatever it was before, and 2 when a clean-up fails. -/
def cleanType (h : Names) (c : Int) (x : Row) : L Int := do if x.2.2 = [] then return c else do let o ← fn "the order of a set" [V.list (x.2.2.map .str)] []; if x.1 = cs "dummy" then do let c ← forL (V.list (inOrder o)) (1 : Int) (fun c n => cleanOne h x.2.1 c n); return c else do let _ ← warnLeak h o x; let c ← forL (V.list (inOrder o)) (1 : Int) (fun c n => cleanOne h x.2.1 c n); return c
def CleanTypeAt (h : Names) (c : Int) (x : Row) (w : World) (s : S) (y : R Int) : Prop := (x.2.2 = [] → y = (.ok c, s)) ∧ (¬(x.2.2 = []) → On (w.ask "the order of a set" [V.list (x.2.2.map .str)] s []) y fun o s => (x.1 = cs "dummy" → For (V.list (inOrder o)) (1 : Int) (fun c n s (z9 : R Int) => CleanOneAt h x.2.1 c n w s z9) w s y fun c s => y = (.ok c, s)) ∧ (¬(x.1 = cs "dummy") → Behind (WarnLeakAt h o x w s) y fun _ s => For (V.list (inOrder o)) (1 : Int) (fun c n s (z9 : R Int) => CleanOneAt h x.2.1 c n w s z9) w s y fun c s => y = (.ok c, s)))
theorem cleanType_iff {h c x w s y} : CleanTypeAt h c x w s y ↔ Gives (cleanType h c x) w s y := by unfold CleanTypeAt cleanType; repeat' (first | cz1 | exact warnLeak_iff | exact cleanOne_iff | refine behind_iff (fun _ => warnLeak_iff) fun _ _ => ?_ | refine behind_iff (fun _ => cleanOne_iff) fun _ _ => ?_)

/-- The members of a list that the program has at hand, one after the other -/
def foldL {α σ : Type} (b : σ → α → L σ) : List α → σ → L σ | [], a => return a | x :: l, a => do let a ← b a x; foldL b l a
def Fold {α σ : Type} (B : σ → α → S → R σ → Prop) : List α → σ → S → R σ → Prop | [], a, s, y => y = (.ok a, s) | x :: l, a, s, y => Behind (B a x s) y fun a s => Fold B l a s y
theorem fold_iff {α σ : Type} {B : σ → α → S → R σ → Prop} {b : σ → α → L σ} {w y} (h : ∀ a x s r, B a x s r ↔ Gives (b a x) w s r) : ∀ {l a s}, Fold B l a s y ↔ Gives (foldL b l a) w s y
  | [], _, _ => gives_pure
  | _ :: _, _, _ => behind_iff (h _ _ _) fun _ _ => fold_iff h

/-- One of the two files (:430-433) -/
def quiet (f : V) : L Unit := do match ← tryL (do let _ ← me f "close" [] []; return ()) ["Exception"] with | .inl _e => (return ()) | .inr _v => (return ())
def QuietAt (f : V) (w : World) (s : S) (y : R Unit) : Prop := Caught (fun z10 : R Unit => MethK f "close" [] [] w s z10 fun _ s => z10 = (.ok (), s)) ["Exception"] y (fun _e s => y = (.ok (), s)) fun _v s => y = (.ok (), s)
theorem quiet_iff {f w s y} : QuietAt f w s y ↔ Gives (quiet f) w s y := by unfold QuietAt quiet; cz

/-- What _HAVE_SIGMASK and _CLEANUP_FUNCS are, and fd -/
structure Job where
  mask : Bool
  table : List (T × V)
  fd : V
/-- The handled exception when there is one -/
def on (o : Option X) : Names := match o with | none => [] | some e => handling e

/-- The finally part (:464-495); r is the cache, exit_code and the exception that is on its way. -/
def mainEnd (r : Kept × Option X) : L V := do let c ← foldL (cleanType (on r.2)) r.1.1 r.1.2; let _ ← fn "sys.exit" [.int c] (on r.2); match r.2 with | none => return V.none | some e => fail e
def MainEndAt (r : Kept × Option X) (w : World) (s : S) (y : R V) : Prop := Behind (Fold (fun a x s z0 => CleanTypeAt (on r.2) a x w s z0) r.1.1 r.1.2 s) y fun c s => On (w.ask "sys.exit" [.int c] s (on r.2)) y fun _ s => (r.2 = none → y = (.ok V.none, s)) ∧ ∀ e, r.2 = some e → y = (.error e, s)
theorem mainEnd_iff {r w s y} : MainEndAt r w s y ↔ Gives (mainEnd r) w s y := by
  unfold MainEndAt mainEnd; refine behind_iff (fun _ => fold_iff (b := cleanType (on r.2)) (w := w) fun a x s z => @cleanType_iff (on r.2) a x w s z) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => ?_
  cases r.2 with
  | none => exact Iff.trans ⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, nofun⟩⟩ gives_pure
  | some e => exact Iff.trans ⟨fun g => g.2 e rfl, fun g => ⟨nofun, fun _ q => by cases q; exact g⟩⟩ gives_raise

/-- main() behind the signals (:429-495) -/
def mainIn (a : Job) : L V := do let i ← rd sysV "stdin"; let o ← rd sysV "stdout"; let _ ← quiet i; let _ ← quiet o; let r ← mainTry a.fd (a.table.map fun x => (x.1, x.2, []), 0); mainEnd r
def MainInAt (a : Job) (w : World) (s : S) (y : R V) : Prop := ReadP sysV "stdin" w s y fun i s => ReadP sysV "stdout" w s y fun o s => Behind (QuietAt i w s) y fun _ s => Behind (QuietAt o w s) y fun _ s => Behind (MainTryAt a.fd (a.table.map fun x => (x.1, x.2, []), 0) w s) y fun r s => MainEndAt r w s y
theorem mainIn_iff {a w s y} : MainInAt a w s y ↔ Gives (mainIn a) w s y := by unfold MainInAt mainIn; repeat' (first | cz1 | exact quiet_iff | exact mainTry_iff | exact mainEnd_iff | refine behind_iff (fun _ => quiet_iff) fun _ _ => ?_ | refine behind_iff (fun _ => mainTry_iff) fun _ _ => ?_ | refine behind_iff (fun _ => mainEnd_iff) fun _ _ => ?_)

/-- main (:421-495) -/
def mainP (a : Job) : L V := do let _ ← fn "signal.signal" [cls "signal.SIGINT", cls "signal.SIG_IGN"] []; let _ ← fn "signal.signal" [cls "signal.SIGTERM", cls "signal.SIG_IGN"] []; if a.mask = true then do let _ ← fn "signal.pthread_sigmask" [cls "signal.SIG_UNBLOCK", V.list [cls "signal.SIGINT", cls "signal.SIGTERM"]] []; mainIn a else mainIn a
def MainPAt (a : Job) (w : World) (s : S) (y : R V) : Prop := On (w.ask "signal.signal" [cls "signal.SIGINT", cls "signal.SIG_IGN"] s []) y fun _ s => On (w.ask "signal.signal" [cls "signal.SIGTERM", cls "signal.SIG_IGN"] s []) y fun _ s => (a.mask = true → On (w.ask "signal.pthread_sigmask" [cls "signal.SIG_UNBLOCK", V.list [cls "signal.SIGINT", cls "signal.SIGTERM"]] s []) y fun _ s => MainInAt a w s y) ∧ (¬(a.mask = true) → MainInAt a w s y)
theorem mainP_iff {a w s y} : MainPAt a w s y ↔ Gives (mainP a) w s y := by unfold MainPAt mainP; repeat' (first | cz1 | exact mainIn_iff | refine behind_iff (fun _ => mainIn_iff) fun _ _ => ?_)

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Rs
