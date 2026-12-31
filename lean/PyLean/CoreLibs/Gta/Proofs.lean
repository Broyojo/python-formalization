import PyLean.CoreLibs.Gta.Laws

/-! The laws hold for the functions as they are written. -/

namespace PyLean.CoreLibs.Gta

open PyLean.Binary64 (F64)

variable {O S : Type}

/-! ### Counts -/

theorem many_eq (w : String) (n : Int) : many w n = int n ++ ' ' :: (cs w ++ if n = 1 then [] else ['s']) := by simp [many]
theorem check_law (name : Option T) (n min max : Int) (s : St O S) : CountAt name n min max s (checkPositional_ name n min max s) := by
  have e1 : cs " argument" = ' ' :: cs "argument" := by decide
  have e2 : cs " element" = ' ' :: cs "element" := by decide
  refine ⟨fun h => ?_, fun h h1 => ?_, fun h h1 h2 => ?_⟩
  · unfold checkPositional_; rw [if_pos h]; cases name <;> by_cases q : min = max <;> simp [countText, many, q, e1, e2]
  · unfold checkPositional_; rw [if_neg (by omega)]; by_cases q : n = 0
    · rw [if_pos q]
    · rw [if_neg q, if_neg (by omega)]
  · unfold checkPositional_; rw [if_neg (by omega), if_neg h1, if_pos h2]; cases name <;> by_cases q : min = max <;> simp [countText, many, q, e1, e2]
theorem store_eq (args : List O) : ∀ (o : List Nat) (s : St O S), args.length ≤ o.length → store_ args o s = { s with mem := ((o.zip args).map fun p => (p.1, .obj p.2)).reverse ++ s.mem } := by
  induction args with
  | nil => intro o s _; simp [store_]
  | cons a l ih => intro o s h; cases o with
    | nil => simp at h
    | cons p o => simp only [store_, List.headD_cons, List.tail_cons]; rw [ih o _ (by simpa using h)]; simp [St.put]
theorem unpack_law (args : List O) (name : Option T) (min max : Int) (o : List Nat) (s : St O S) (ho : args.length ≤ max → args.length ≤ o.length) : UnpackAt args name min max o s (unpackStack_ args name min max o s) := by
  obtain ⟨a, b, c⟩ := check_law name args.length min max s
  refine ⟨fun h h1 => ?_, fun h => ?_, fun h h0 h1 => ?_⟩ <;> unfold unpackStack_
  · rw [b h (.inr h1)]; simp only [store_eq args o s (ho h1)]
  · rw [a h]
  · rw [c h (by omega) h1]
theorem empty_law (x : Option O) (exact : O → Bool) (len : O → Nat) (line : String) (file text : T) (s : St O S) (y : Bool × St O S)
    (h0 : x = none → y = (true, s)) (h : ∀ v, x = some v → y = if exact v = false then (false, s.format "SystemError" (file ++ cs line ++ cs ": bad argument to internal function")) else if len v = 0 then (true, s) else (false, s.format "TypeError" text)) :
    EmptyAt x exact len line file text s y := by
  refine ⟨h0, fun v hv => ?_⟩
  rw [h v hv]
  refine ⟨fun q => by simp [q], fun q r => by simp [q, r], fun q r => by simp [q, r]⟩

/-! ### Messages -/

theorem snp_more (a b c : B) (h : a = (c.take 511)) : more a b = (c ++ b).take 511 := by
  subst h
  unfold more snp
  rw [List.take_append, List.length_take]
  rcases Nat.le_total c.length 511 with h | h
  · simp only [Nat.min_eq_right h]; congr 2; omega
  · simp only [Nat.min_eq_left h]; have : 511 - c.length = 0 := by omega
    simp [this]
theorem levels_law (head : B) (all : List Nat) : ∀ (k : Nat) (levels done : List Nat), all = done ++ levels → done.length + k = 32 → (∀ x ∈ done, x ≠ 0) →
    (∀ l r, done = l ++ r → r ≠ [] → ((head ++ places l).take 511).length < 220) → ∃ used, IsPlaces head all used ∧ levels_ k levels ((head ++ places done).take 511) = (head ++ places used).take 511 := by
  intro k
  induction k with
  | zero => intro levels done e hk h0 h1; exact ⟨done, ⟨⟨levels, e.symm⟩, by omega, h0, h1, .inl (by omega)⟩, by cases levels <;> rfl⟩
  | succ k ih =>
    intro levels done e hk h0 h1
    cases levels with
    | nil => exact ⟨done, ⟨⟨[], e.symm⟩, by omega, h0, h1, .inr (.inl (by simp [e]))⟩, rfl⟩
    | cons l levels =>
      by_cases q : 0 < l ∧ ((head ++ places done).take 511).length < 220
      · unfold levels_
        rw [if_pos q, snp_more _ _ _ rfl]
        have e' : places (done ++ [l]) = places done ++ (b8 ", item " ++ utf8 (int (l - 1 : Int))) := by
          have : int (l - 1 : Int) = nat (l - 1) := by
            have h : ((l : Int) - 1) = ((l - 1 : Nat) : Int) := by omega
            rw [h, int, if_neg (by omega)]; rfl
          simp [places, this]
        rw [List.append_assoc, ← e']
        refine ih levels (done ++ [l]) (by simp [e]) (by simp; omega) (fun x hx => ?_) (fun a r he hr => ?_)
        · rcases List.mem_append.1 hx with hx | hx
          · exact h0 x hx
          · have := List.mem_singleton.1 hx; omega
        · rcases List.eq_nil_or_concat r with h | ⟨r', z, h⟩
          · exact absurd h hr
          · subst h
            rw [List.concat_eq_append, ← List.append_assoc] at he
            obtain ⟨he, _⟩ := List.append_inj' he rfl
            by_cases hr' : r' = []
            · subst hr'; rw [List.append_nil] at he; rw [← he]; exact q.2
            · exact h1 a r' he hr'
      · refine ⟨done, ⟨⟨l :: levels, e.symm⟩, by omega, h0, h1, ?_⟩, by unfold levels_; rw [if_neg q]⟩
        by_cases h : l = 0
        · exact .inr (.inr (.inl (by simp [e, h])))
        · exact .inr (.inr (.inr (by omega)))
theorem byParen {y s : St O S} {msg t : B} (e : y = if msg.headD 0 = 40 then s.setString "SystemError" t else s.setString "TypeError" t) :
    ((∃ r, msg = 40 :: r) → y = s.setString "SystemError" t) ∧ ((∀ r, msg ≠ 40 :: r) → y = s.setString "TypeError" t) := by
  subst e
  refine ⟨fun ⟨r, hr⟩ => by simp [hr], fun hr => ?_⟩
  rw [if_neg]
  cases msg with
  | nil => decide
  | cons c r => exact fun q => hr r (by simpa using q)
theorem text_core (i : Nat) (msg : B) (levels : List Nat) (nm : B) : ∃ used, (i = 0 → used = []) ∧ (i ≠ 0 → IsPlaces (nm ++ b8 "argument" ++ (if i = 0 then [] else 32 :: utf8 (nat i))) levels used) ∧
    more (if i ≠ 0 then levels_ 32 levels (more (nm.take 511) (b8 "argument " ++ utf8 (nat i))) else more (nm.take 511) (b8 "argument")) (32 :: msg.take 256) =
      (nm ++ b8 "argument" ++ (if i = 0 then [] else 32 :: utf8 (nat i)) ++ places used ++ 32 :: msg.take 256).take 511 := by
  by_cases hi : i = 0
  · refine ⟨[], fun _ => rfl, fun q => absurd hi q, ?_⟩
    rw [if_neg (by simp [hi]), snp_more _ _ nm rfl, snp_more _ _ _ rfl]; simp [hi, places]
  · have hh : more (nm.take 511) (b8 "argument " ++ utf8 (nat i)) = ((nm ++ b8 "argument" ++ (32 :: utf8 (nat i))) ++ places []).take 511 := by
      have : b8 "argument " = b8 "argument" ++ [32] := by decide
      rw [snp_more _ _ nm rfl, this]; simp [places]
    obtain ⟨used, hu, he⟩ := levels_law (nm ++ b8 "argument" ++ (32 :: utf8 (nat i))) levels 32 levels [] rfl rfl (by simp) (fun l r e hr => by simp at e; exact absurd e.2 hr)
    refine ⟨used, fun q => absurd q hi, fun _ => by rw [if_neg hi]; exact hu, ?_⟩
    rw [if_pos hi, if_neg hi, hh, he, snp_more _ _ _ rfl]
theorem seterror_law (i : Nat) (msg : B) (levels : List Nat) (fname message : Option T) (s : St O S) : (s.cur ≠ none → seterror_ i msg levels fname message s = s) ∧
    (s.cur = none → ∃ t, ErrText i msg levels fname message t ∧ ((∃ r, msg = 40 :: r) → seterror_ i msg levels fname message s = s.setString "SystemError" t) ∧ ((∀ r, msg ≠ 40 :: r) → seterror_ i msg levels fname message s = s.setString "TypeError" t)) := by
  refine ⟨fun h => by unfold seterror_; rw [if_pos (Option.isSome_iff_ne_none.2 h)], fun h => ?_⟩
  have h' : ¬s.cur.isSome = true := by simp [h]
  cases message with
  | some m => exact ⟨utf8 m, ⟨fun _ e => (by cases e; rfl), fun e => (by cases e)⟩, byParen <| by unfold seterror_; rw [if_neg h']⟩
  | none =>
    cases fname with
    | some f =>
      obtain ⟨used, h1, h2, h3⟩ := text_core i msg levels ((utf8 f).take 200 ++ b8 "() ")
      exact ⟨_, ⟨fun _ e => (by cases e), fun _ => ⟨_, used, rfl, h1, h2, h3⟩⟩, byParen <| by unfold seterror_; rw [if_neg h']; rfl⟩
    | none =>
      obtain ⟨used, h1, h2, h3⟩ := text_core i msg levels []
      exact ⟨_, ⟨fun _ e => (by cases e), fun _ => ⟨_, used, rfl, h1, h2, h3⟩⟩, byParen <| by unfold seterror_; rw [if_neg h']; rfl⟩
theorem converterr_law [DecidableEq O] (W : World O S) (n : Nat) (e : T) (x : O) (s : St O S) :
    (∀ r, e = '(' :: r → converterr_ W n e x s = ((utf8 e).take 100).take (n - 1)) ∧ ((∀ r, e ≠ '(' :: r) → converterr_ W n e x s = mustBe n e (called W x s)) := by
  refine ⟨fun r h => by simp [converterr_, h, snp], fun h => ?_⟩
  have : e.headD '\x00' ≠ '(' := by cases e with | nil => decide | cons c r => exact fun q => h r (by simpa using q)
  unfold converterr_; rw [if_neg this]; rfl

/-! ### Cleaning up -/

theorem cleanBuf_law (W : World O S) (p : Nat) (s : St O S) : (∀ b, p ≠ 0 → s.get p = .buf b → b.obj ≠ none → cleanupBuffer_ W p s = (W.release b s).put p .released) ∧
    ((p = 0 ∨ ∀ b, s.get p = .buf b → b.obj = none) → cleanupBuffer_ W p s = s) := by
  refine ⟨fun b h h1 h2 => by simp [cleanupBuffer_, h, h1, h2], fun h => ?_⟩
  unfold cleanupBuffer_
  by_cases q : p = 0
  · simp [q]
  · rw [if_neg q]
    have h := h.resolve_left q
    split
    · next b e => simp [h b e]
    · rfl
theorem cleanAll_eq (W : World O S) (fr : List Clean) : ∀ s, cleanAll_ W fr s = fr.foldl (fun s e => match e with | .ptr p => cleanupPtr_ p s | .buf p => cleanupBuffer_ W p s | .conv f p => (W.convert f none p s).2) s := by
  induction fr with
  | nil => intro s; rfl
  | cons e l ih => intro s; cases e <;> simp [cleanAll_, ih]

/-! ### Units -/

theorem call_i {α : Type} {r : Except (Exc O) α × St O S} {E : St O S → Prop} {K : α → St O S → Prop} (h1 : ∀ e s, r = (.error e, s) → E { s with cur := some e }) (h2 : ∀ a s, r = (.ok a, s) → K a s) : Call r E K := ⟨h1, h2⟩
theorem getbuffer_law (W : World O S) (x : O) (p : Nat) (s : St O S) : Call (W.getBuffer x false p s) (fun s' => getbuffer_ W x p s = (.error (cs "bytes-like object"), s')) fun b s' => getbuffer_ W x p s = (.ok b, s') :=
  call_i (fun _ _ h => by simp [getbuffer_, h]) fun _ _ h => by simp [getbuffer_, h]
theorem convertbuffer_law (W : World O S) (x : O) (p : Nat) (s : St O S) : BytesAt W x p (fun E s' => convertbuffer_ W x p s = (.error (cs E), s')) (fun b s' => convertbuffer_ W x p s = (.ok b, s')) s := by
  refine ⟨fun h => by simp [convertbuffer_, h], fun h => call_i (fun e s' q => by simp [convertbuffer_, h, getbuffer_, q]) fun v s' q => ⟨fun b hb => ?_, fun hb => ?_⟩⟩ <;>
    cases hv : v.obj <;> simp [convertbuffer_, h, getbuffer_, q, hb, hv]
theorem bytesAt_mono {W : World O S} {x : O} {p : Nat} {s : St O S} {E E' : String → St O S → Prop} {K K' : B → St O S → Prop} (h : BytesAt W x p E K s) (h1 : ∀ t s, (t = "read-only bytes-like object" ∨ t = "bytes-like object") → E t s → E' t s) (h2 : ∀ b s, K b s → K' b s) : BytesAt W x p E' K' s :=
  ⟨fun q => h1 _ _ (.inl rfl) (h.1 q), fun q => ⟨fun e s r => h1 _ _ (.inr rfl) ((h.2 q).1 e s r), fun v s r => ⟨fun b hb => h2 _ _ (((h.2 q).2 v s r).1 b hb), fun hb => h2 _ _ (((h.2 q).2 v s r).2 hb)⟩⟩⟩

section
variable [DecidableEq O] (W : World O S) (n : Nat) (arg : O) (va : List (VA O)) (fr : List Clean)
theorem cw {e : String} (s : St O S) (h : (cs e).headD '\x00' ≠ '(') : converterr_ W n (cs e) arg s = mustBe n (cs e) (called W arg s) :=
  (converterr_law W n _ _ _).2 fun r q => h (by simp [q])
theorem cp {e : String} (s : St O S) (h : (cs e).headD '\x00' = '(') (h1 : (b8 e).take 100 = b8 e) : converterr_ W n (cs e) arg s = (b8 e).take (n - 1) := by
  unfold converterr_; rw [if_pos h]; show snp n ((b8 e).take 100) = _; rw [h1]; rfl
theorem plainHead {g : T} {l : List Char} (h : Plain g l) {c : Char} (hc : c ∈ l) (h0 : c ≠ '\x00') : g.headD '\x00' ≠ c := by
  cases g with | nil => exact fun q => h0 q.symm | cons d g => exact fun q => h d g rfl (by have : d = c := q; exact this ▸ hc)
variable (s : St O S)
/-- What the law says for b, h and i -/
def SmallAt (ty : String) (lo hi : Int) (what : String) (g : T) (y : Got O × St O S) : Prop := Num (W.asLong arg s) (Fails fr [] y) fun v s' =>
    (v < lo → Fails fr [] y (s'.setString "OverflowError" (b8 what ++ b8 " is less than minimum"))) ∧ (hi < v → Fails fr [] y (s'.setString "OverflowError" (b8 what ++ b8 " is greater than maximum"))) ∧
    (lo ≤ v → v ≤ hi → Done va g 1 fr y (s'.put (at_ va 0) (.num ty v)))
theorem at0 : adr va = at_ va 0 := rfl
theorem at1 : adr va.tail = at_ va 1 := by simp [adr, at_]
theorem at2 : adr va.tail.tail = at_ va 2 := by simp [adr, at_, List.tail_drop]
theorem t2 {α : Type} (l : List α) : l.tail.tail = l.drop 2 := by cases l with | nil => rfl | cons a l => cases l <;> rfl
theorem t3 {α : Type} (l : List α) : l.tail.tail.tail = l.drop 3 := by rw [t2]; cases l with | nil => rfl | cons a l => cases l with | nil => rfl | cons b l => cases l <;> rfl
theorem small_key {y : Got O × St O S} {ty : String} {lo hi : Int} {what : String} {g : T} {b1 b2 : Int → Bool} {t1 t2 : String} (e : y = small_ W arg ty b1 t1 b2 t2 ⟨g, va, fr⟩ s)
      (hb : (b1 = (fun v => decide (v < lo)) ∧ b2 = (fun v => decide (v > hi)) ∧ b8 t1 = b8 what ++ b8 " is less than minimum" ∧ b8 t2 = b8 what ++ b8 " is greater than maximum") ∨
       (b1 = (fun v => decide (v > hi)) ∧ b2 = (fun v => decide (v < lo)) ∧ b8 t1 = b8 what ++ b8 " is greater than maximum" ∧ b8 t2 = b8 what ++ b8 " is less than minimum")) (hl : lo ≤ hi) : SmallAt W arg va fr s ty lo hi what g y := by
    subst e
    refine call_i (fun e s' q => by simp [small_, intCall, q, Fails, errSet]) fun v s' q => ⟨fun r => ?_, fun r => ?_⟩
    · have : v = -1 ∧ s'.cur.isSome = true := ⟨r.1, Option.isSome_iff_ne_none.2 r.2⟩
      simp only [small_, intCall, q, if_pos this, Fails, errSet]
    · have : ¬(v = -1 ∧ s'.cur.isSome = true) := fun h => r ⟨h.1, Option.isSome_iff_ne_none.1 h.2⟩
      simp only [small_, intCall, q, if_neg this, Fails, errSet, Done]
      rcases hb with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;> subst h1 h2 <;> rw [h3, h4] <;> refine ⟨fun a => ?_, fun a => ?_, fun a a' => ?_⟩
      · simp [a]
      · simp [a, show ¬v < lo by omega]
      · simp [show ¬v < lo by omega, show ¬hi < v by omega, done, at_, adr]
      · simp [a, show ¬hi < v by omega]
      · simp [a]
      · simp [show ¬v < lo by omega, show ¬hi < v by omega, done, at_, adr]
theorem small_law (c : Char) (ty : String) (lo hi : Int) (what : String) (g : T) (h : (c, ty, lo, hi, what) ∈ ranges) : SmallAt W arg va fr s ty lo hi what g (simple_ W n arg ⟨c :: g, va, fr⟩ s) := by
  simp only [ranges, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
  · exact small_key W arg va fr s rfl (.inl ⟨rfl, rfl, by decide +kernel, by decide +kernel⟩) (by decide)
  · exact small_key W arg va fr s rfl (.inl ⟨rfl, rfl, by decide +kernel, by decide +kernel⟩) (by decide)
  · exact small_key W arg va fr s rfl (.inr ⟨rfl, rfl, by decide +kernel, by decide +kernel⟩) (by decide)
theorem intCall_law {r : Except (Exc O) Int × St O S} {y : Got O × St O S} {k : Cur O} {go : Int → St O S → Got O × St O S} {K : Int → St O S → Prop} (e : y = intCall r (errSet k) go) (h : ∀ v s, y = go v s → K v s) : Num r (Fails k.fr [] y) K := by
  refine call_i (fun e' s' q => by simp [e, intCall, q, Fails, errSet]) fun v s' q => ⟨fun r => ?_, fun r => h v s' ?_⟩
  · have : v = -1 ∧ s'.cur.isSome = true := ⟨r.1, Option.isSome_iff_ne_none.2 r.2⟩
    simp only [e, intCall, q, if_pos this, Fails, errSet]
  · have : ¬(v = -1 ∧ s'.cur.isSome = true) := fun h => r ⟨h.1, Option.isSome_iff_ne_none.1 h.2⟩
    simp only [e, intCall, q, if_neg this]
theorem bits_law {y : Got O × St O S} {ty : String} {size : Nat} {g : T} (e : y = bits_ W arg ty size ⟨g, va, fr⟩ s) : BitsAt W arg va fr ty size g y s := by
  refine call_i (fun e' s' q => by simp [e, bits_, q, Fails, errSet]) fun v s' q => ⟨fun r => ?_, fun r => call_i (fun e' s2 q2 => ?_) fun _ s2 q2 => ?_⟩
  · simp [e, bits_, q, Done, done, show ¬size < v.2 by omega, at_, adr]
  · have q2 : W.warn "DeprecationWarning" (cs "integer value out of range") 1 (s'.put (adr va) (.num ty v.1)) = _ := q2
    simp only [e, bits_, q, if_pos r, q2, Fails, errSet]
  · have q2 : W.warn "DeprecationWarning" (cs "integer value out of range") 1 (s'.put (adr va) (.num ty v.1)) = _ := q2
    simp only [e, bits_, q, if_pos r, q2, Done, done]; simp
theorem float_law {y : Got O × St O S} {cell : F64 → Cell O} {g : T} (e : y = float_ W arg cell ⟨g, va, fr⟩ s) : FloatAt W arg va fr cell g y s := by
  refine call_i (fun e' s' q => by simp [e, float_, q, Fails, errSet]) fun x s' q => ⟨fun r => ?_, fun r => ?_⟩
  · have : x.bits = 0xbff0000000000000 ∧ s'.cur.isSome = true := ⟨by rw [r.1]; rfl, Option.isSome_iff_ne_none.2 r.2⟩
    simp only [e, float_, q, if_pos this, Fails, errSet]
  · have : ¬(x.bits = 0xbff0000000000000 ∧ s'.cur.isSome = true) := fun h => r ⟨by obtain ⟨b, hb⟩ := x; obtain ⟨h, _⟩ := h; simp only at h; subst h; rfl, Option.isSome_iff_ne_none.1 h.2⟩
    simp only [e, float_, q, if_neg this, Done, done]; simp [at_, adr]
theorem headNe {g : T} {l : List Char} (h : Plain g l) {c : Char} (hc : c ∈ l) (h0 : c ≠ '\x00' := by decide) : ¬g.headD '\x00' = c := plainHead h hc h0
theorem one_law {l : List Nat} {ty E what : String} {g : T} {y : Got O × St O S} (e : y = match l with
    | [b] => done { f := g, va := va.tail, fr := fr } (s.put (adr va) (.num ty b)) | l => errMsg (convertcharerr_ n (cs E) (cs what) l.length) ⟨g, va, fr⟩ s)
    (h : (b8 E).take 50 = b8 E) (h' : (b8 what).take 50 = b8 what) : OneAt n va fr l ty E what g y s := by
  subst e
  refine ⟨fun b hb => by subst hb; simp [Done, done, at_, adr], fun hl => ?_⟩
  have : convertcharerr_ n (cs E) (cs what) l.length = ((b8 "must be " ++ b8 E ++ b8 ", not " ++ b8 what ++ b8 " of length " ++ utf8 (nat l.length)).take (n - 1)) := by
    show snp n (b8 "must be " ++ (b8 E).take 50 ++ _ ++ (b8 what).take 50 ++ _ ++ _) = _; rw [h, h']; rfl
  match l with
  | [] => simp only [errMsg, Fails]; rw [← this]
  | [b] => exact absurd rfl hl
  | a :: b :: l => simp only [errMsg, Fails]; rw [← this]
theorem is_law {ok : Bool} {E : String} {g : T} {y : Got O × St O S} (e : y = typed_ W n arg ok E ⟨g, va, fr⟩ s) (h : (cs E).headD '\x00' ≠ '(') : IsAt W n arg va fr ok E g y s := by
  subst e
  refine ⟨fun q => by simp [typed_, q, Done, done, at_, adr], fun q => ?_⟩
  simp only [typed_, q, Wrong, Fails, errMsg]; rw [cw W n arg s h]; rfl
theorem star_law {g : T} {y : Got O × St O S} {c : Char} (e : y = star_ W n arg ⟨c :: g, va, fr⟩ s) : BufAt W n arg va fr g y s := by
  subst e
  refine call_i (fun e s' q => ?_) fun b s' q => ?_ <;> have q : W.getBuffer arg false (adr va) s = _ := q
  · simp only [star_, getbuffer_, q, Wrong, Fails, errMsg]; rw [cw W n arg _ (by decide)]
  · simp only [star_, getbuffer_, q, Done, done, addcleanup_]; simp [at_, adr]
theorem utf8_law {g : T} {y : Got O × St O S} {go : B → St O S → Got O × St O S} {K : B → St O S → Prop} (e : y = utf8_ W n arg ⟨g, va, fr⟩ s go) (h : ∀ b s, y = go b s → K b s) :
    Call (W.asUtf8 arg s) (Fails fr ((b8 "(unicode conversion error)").take (n - 1)) y) K := by
  refine call_i (fun e' s' q => ?_) fun b s' q => h b s' (by simp only [e, utf8_, q])
  simp only [e, utf8_, q, Fails, errMsg]; rw [cp W n arg _ (by decide) (by decide +kernel)]
theorem conv_law {g : T} {y : Got O × St O S} {go : B → St O S → Got O × St O S} {K : B → St O S → Prop} (p : Nat) (e : y = match convertbuffer_ W arg p s with
    | (.error m, s) => errMsg (converterr_ W n m arg s) ⟨g, va, fr⟩ s | (.ok b, s) => go b s) (h : ∀ b s, y = go b s → K b s) : BytesAt W arg p (fun E => Wrong W n arg fr E y) K s := by
  refine bytesAt_mono (convertbuffer_law W arg p s) (fun t s' ht q => ?_) fun b s' q => h b s' (by simp only [e, q])
  simp only [e, q, Wrong, Fails, errMsg]
  rw [cw W n arg s' (by rcases ht with rfl | rfl <;> decide)]
theorem put_law {hash : Bool} {g f : T} {b : B} {y : Got O × St O S} (hf : if hash = true then f = '#' :: g else f = g ∧ Plain g ['#'])
    (e : y = if f.headD '\x00' = '#' then
      if adr va.tail.tail = 0 then errMsg (converterr_ W n (cs "(buffer_len is NULL)") arg s) ⟨'e' :: f, va, fr⟩ s
      else if s.get (adr va.tail) = .null then
        if W.alloc (b.length + 1) s = false then errSet ⟨'e' :: f, va, fr⟩ (s.format "MemoryError" [])
        else done ⟨f.tail, va.tail.tail.tail, addcleanup_ (.ptr (adr va.tail)) fr⟩ ((s.put (adr va.tail) (.fresh b)).put (adr va.tail.tail) (.num "Py_ssize_t" b.length))
      else if (b.length : Int) + 1 > (s.get (adr va.tail.tail)).toInt then errSet ⟨'e' :: f, va, fr⟩ (s.format "ValueError" (cs "encoded string too long (" ++ int b.length ++ cs ", maximum length " ++ int ((s.get (adr va.tail.tail)).toInt - 1) ++ cs ")"))
      else done ⟨f.tail, va.tail.tail.tail, fr⟩ ((s.put (adr va.tail) (.room b)).put (adr va.tail.tail) (.num "Py_ssize_t" b.length))
    else if 0 ∈ b then errMsg (converterr_ W n (cs "encoded string without null bytes") arg s) ⟨'e' :: f, va, fr⟩ s
    else if W.alloc (b.length + 1) s = false then errSet ⟨'e' :: f, va, fr⟩ (s.format "MemoryError" [])
    else done ⟨f, va.tail.tail, addcleanup_ (.ptr (adr va.tail)) fr⟩ (s.put (adr va.tail) (.fresh b))) : PutAt W n arg va fr hash g b y s := by
  subst e
  rw [at2, at1]
  cases hash with
  | false =>
    obtain ⟨rfl, hp⟩ := hf
    rw [if_neg (headNe hp (by simp))]
    refine ⟨fun _ => ⟨fun h0 => ?_, fun h0 => ⟨fun ha => by rw [if_neg h0, if_pos ha]; rfl, fun ha => by rw [if_neg h0, if_neg (by simp [ha])]; simp [Done, done, addcleanup_, t2, t3]⟩⟩, fun h => by cases h⟩
    rw [if_pos h0]; simp only [Wrong, Fails, errMsg]; rw [cw W n arg _ (by decide)]
  | true =>
    have hf : f = '#' :: g := hf
    subst hf
    rw [if_pos (by rfl)]
    refine ⟨fun h => (by cases h), fun _ => ⟨fun hq => ?_, fun hq => ⟨fun hn => ⟨fun ha => by rw [if_neg hq, if_pos hn, if_pos ha]; rfl, fun ha => by rw [if_neg hq, if_pos hn, if_neg (by simp [ha])]; simp [Done, done, addcleanup_, t2, t3]⟩, fun hn size hs => ?_⟩⟩⟩
    · rw [if_pos hq]; simp only [Fails, errMsg]; rw [cp W n arg _ (by decide) (by decide +kernel)]
    · have hs : (s.get (at_ va 2)).toInt = size := by rw [hs]; cases s.get (at_ va 2) <;> rfl
      rw [if_neg hq, if_neg hn, hs]
      refine ⟨fun h => by rw [if_pos (by omega)]; rfl, fun h => by rw [if_neg (by omega)]; simp [Done, done, t3]⟩
theorem enc_law {hash : Bool} {c : Char} {g f : T} (hc : c = 's' ∨ c = 't') (hf : if hash = true then f = '#' :: g else f = g ∧ Plain g ['#']) : EncAt W n arg va fr (decide (c = 't')) hash g (simple_ W n arg ⟨'e' :: c :: f, va, fr⟩ s) s := by
  have e : simple_ W n arg ⟨'e' :: c :: f, va, fr⟩ s = unitE W n arg ⟨c :: f, va, fr⟩ s := rfl
  rw [e]
  have h1 : ¬(c ≠ 's' ∧ c ≠ 't') := fun h => hc.elim h.1 h.2
  have h2 : (decide (c = 's') = false) ↔ c = 't' := by rcases hc with rfl | rfl <;> decide
  have h3 : (decide (c = 's') = true) ↔ ¬c = 't' := by rcases hc with rfl | rfl <;> decide
  have enc : encName va = encoding_ va := by cases va with | nil => rfl | cons a l => cases a <;> rfl
  refine ⟨fun h => ?_, fun h => ⟨fun hr => ?_, fun hr hs => ?_, fun hr hs => ?_⟩⟩
  · unfold unitE; simp only [List.headD_cons]; rw [if_neg h1, at1, if_pos h]; simp only [Fails, errMsg]; rw [cp W n arg _ (by decide) (by decide +kernel)]
  · refine put_law W n arg va fr s hf ?_
    unfold unitE; simp only [List.headD_cons]; rw [if_neg h1, at1, if_neg h, if_pos ⟨h2.2 (by simpa using hr.1), hr.2⟩]; rfl
  · have hr : ¬(decide (c = 's') = false ∧ (W.isBytes arg s = true ∨ W.isBytearray arg s = true)) := fun q => hr ⟨by simpa using h2.1 q.1, q.2⟩
    rw [enc]
    refine call_i (fun e' s' q => ?_) fun o s' q => put_law W n arg va fr s' hf ?_
    · unfold unitE; simp only [List.headD_cons]; rw [if_neg h1, at1, if_neg h, if_neg (by exact hr), if_pos hs]; simp only [q, Fails, errMsg]; rw [cp W n arg _ (by decide) (by decide +kernel)]
    · unfold unitE; simp only [List.headD_cons]; rw [if_neg h1, at1, if_neg h, if_neg (by exact hr), if_pos hs]; simp only [q]; rfl
  · have hr : ¬(decide (c = 's') = false ∧ (W.isBytes arg s = true ∨ W.isBytearray arg s = true)) := fun q => hr ⟨by simpa using h2.1 q.1, q.2⟩
    have u : unitE W n arg ⟨c :: f, va, fr⟩ s = errMsg (converterr_ W n (if decide (c = 's') = true then cs "str" else cs "str, bytes or bytearray") arg s) ⟨c :: f, va, fr⟩ s := by
      unfold unitE; simp only [List.headD_cons]; rw [if_neg h1, at1, if_neg h, if_neg (by exact hr), if_neg (by simp [hs])]; rfl
    rw [u]; simp only [Wrong, Fails, errMsg]
    rcases hc with rfl | rfl
    · exact congrArg (fun x => (Got.bad ⟨x, []⟩ fr, s)) (cw W n arg (e := "str") s (by decide))
    · exact congrArg (fun x => (Got.bad ⟨x, []⟩ fr, s)) (cw W n arg (e := "str, bytes or bytearray") s (by decide))
theorem simple_law : UnitLaw W n arg va fr s fun f => simple_ W n arg ⟨f, va, fr⟩ s where
  small c ty lo hi what g h := small_law W n arg va fr s c ty lo hi what g h
  long _ := intCall_law (k := ⟨_, va, fr⟩) rfl fun _ _ e => by rw [e]; simp [Done, done, at_, adr]
  longlong _ := intCall_law (k := ⟨_, va, fr⟩) rfl fun _ _ e => by rw [e]; simp [Done, done, at_, adr]
  ssize g := by
    refine call_i (fun e s' q => by simp [simple_, q, Fails, errSet]) fun i s' q => ?_
    refine intCall_law (k := ⟨g, va, fr⟩) (go := fun v s => done { f := g, va := va.tail, fr := fr } (s.put (adr va) (.num "Py_ssize_t" v))) (by simp [simple_, q]) fun _ _ e => by rw [e]; simp [Done, done, at_, adr]
  bits c ty size g h := by
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> exact bits_law W arg va fr s rfl
  bitsLong c ty g h := by
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      refine ⟨fun h => by simp only [simple_, List.headD_cons, List.tail_cons, h, if_true, Wrong, Fails, errMsg]; rw [cw W n arg _ (by decide)], fun h => bits_law W arg va fr s (by simp only [simple_, List.headD_cons, List.tail_cons, h]; rfl)⟩
  float _ := float_law W arg va fr s rfl
  double _ := float_law W arg va fr s rfl
  complex g := by
    refine call_i (fun e s' q => by simp [simple_, q, Fails, errSet]) fun x s' q => ⟨fun h => ?_, fun h => ?_⟩
    · simp [simple_, q, Fails, errSet, Option.isSome_iff_ne_none.2 h]
    · simp [simple_, q, Done, done, h, at_, adr]
  truth g := call_i (fun e s' q => by simp [simple_, q, Fails, errSet]) fun x s' q => by simp [simple_, q, Done, done, at_, adr]
  char g := by
    refine ⟨fun h => ?_, fun h h1 => ?_, fun h h1 => ?_⟩
    · refine one_law n va fr s ?_ (by decide +kernel) (by decide +kernel)
      show unitC W n arg ⟨g, va, fr⟩ s = _; unfold unitC; rw [if_pos h]; generalize W.bytesOf arg s = l; match l with | [] => rfl | [_] => rfl | _ :: _ :: _ => rfl
    · refine one_law n va fr s ?_ (by decide +kernel) (by decide +kernel)
      show unitC W n arg ⟨g, va, fr⟩ s = _; unfold unitC; rw [if_neg (by simp [h]), if_pos h1]; generalize W.bytesOf arg s = l; match l with | [] => rfl | [_] => rfl | _ :: _ :: _ => rfl
    · show unitC W n arg ⟨g, va, fr⟩ s = _; unfold unitC; rw [if_neg (by simp [h]), if_neg (by simp [h1])]; simp only [errMsg]; rw [cw W n arg _ (by decide)]
  uchar g := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · refine one_law n va fr s ?_ (by decide +kernel) (by decide +kernel)
      show unitU W n arg ⟨g, va, fr⟩ s = _; unfold unitU; rw [if_neg (by simp [h])]; generalize W.chars arg s = l; match l with | [] => rfl | [_] => rfl | _ :: _ :: _ => rfl
    · show unitU W n arg ⟨g, va, fr⟩ s = _; unfold unitU; rw [if_pos h]; simp only [errMsg]; rw [cw W n arg _ (by decide)]
  bytesStar g := star_law W n arg va fr s (c := '*') rfl
  bytesHash g := conv_law W n arg va fr s (g := '#' :: g) (go := fun b s => done { f := g, va := va.tail.tail, fr := fr } (s.put (adr va.tail) (.num "Py_ssize_t" b.length))) _ (by rfl) fun b s' e => by
    rw [e, at1]; simp [Done, done, t2]
  bytes g h := by
    refine conv_law W n arg va fr s (g := g) (go := fun b s => if 0 ∈ b then errSet ⟨g, va, fr⟩ (s.setString "ValueError" (b8 "embedded null byte")) else done { f := g, va := va.tail, fr := fr } s) _ ?_ fun b s' e => ?_
    · show unitY W n arg ⟨g, va, fr⟩ s = _; unfold unitY; rw [if_neg (headNe h (by simp))]; have h2 : ¬g.headD '\x00' = '#' := headNe h (by simp)
      simp only [if_neg h2]; rfl
    · rw [e]; refine ⟨fun h => by rw [if_pos h]; rfl, fun h => by rw [if_neg h]; simp [Done, done]⟩
  textStar c g hc := by
    have e : simple_ W n arg ⟨c :: '*' :: g, va, fr⟩ s = unitS W n arg (decide (c = 'z')) ⟨'*' :: g, va, fr⟩ s := by rcases hc with rfl | rfl <;> rfl
    simp only [e]
    refine ⟨fun h1 h2 => by simp [unitS, h1, h2, Done, done, at_, adr, addcleanup_], fun h => ?_⟩
    have h : ¬(decide (c = 'z') = true ∧ arg = W.none) := by simpa using h
    refine ⟨fun hs => utf8_law W n arg va fr s (g := '*' :: g) (by unfold unitS; rw [if_pos (by rfl), if_neg h, if_pos hs]) fun b s' e => by rw [e]; simp [Done, done, at_, adr, addcleanup_],
      fun hs => star_law W n arg va fr s (c := '*') (by unfold unitS; rw [if_pos (by rfl), if_neg h, if_neg (by simp [hs])])⟩
  textHash c g hc := by
    have e : simple_ W n arg ⟨c :: '#' :: g, va, fr⟩ s = unitS W n arg (decide (c = 'z')) ⟨'#' :: g, va, fr⟩ s := by rcases hc with rfl | rfl <;> rfl
    simp only [e]
    refine ⟨fun h1 h2 => by simp [unitS, h1, h2, Done, done, at_, adr, addcleanup_, List.head?_tail, t2], fun h => ?_⟩
    have h : ¬(decide (c = 'z') = true ∧ arg = W.none) := by simpa using h
    have h0 : ¬('#' :: g).headD '\x00' = '*' := by simp
    refine ⟨fun hs => utf8_law W n arg va fr s (g := '#' :: g) (by unfold unitS; rw [if_neg h0, if_pos (by rfl), if_neg h, if_pos hs]) fun b s' e => by rw [e, at1]; simp [Done, done, at_, adr, t2],
      fun hs => conv_law W n arg va fr s (g := '#' :: g) _ (by unfold unitS; rw [if_neg h0, if_pos (by rfl), if_neg h, if_neg (by simp [hs])]; rfl) fun b s' e => by rw [e, at1]; simp [Done, done, at_, adr, t2]⟩
  text c g hc hp := by
    have e : simple_ W n arg ⟨c :: g, va, fr⟩ s = unitS W n arg (decide (c = 'z')) ⟨g, va, fr⟩ s := by rcases hc with rfl | rfl <;> rfl
    have hu : unitS W n arg (decide (c = 'z')) ⟨g, va, fr⟩ s = if decide (c = 'z') = true ∧ arg = W.none then done ⟨g, va.tail, fr⟩ (s.put (adr va) .null) else if W.isStr arg s = true then
        utf8_ W n arg ⟨g, va, fr⟩ s (fun b s => if 0 ∈ b then errSet ⟨g, va, fr⟩ (s.setString "ValueError" (b8 "embedded null character")) else done ⟨g, va.tail, fr⟩ (s.put (adr va) (.str arg b)))
        else errMsg (converterr_ W n (if decide (c = 'z') = true then cs "str or None" else cs "str") arg s) ⟨g, va, fr⟩ s := by
      unfold unitS; rw [if_neg (headNe hp (by simp)), if_neg (headNe hp (by simp))]
    simp only [e]; rw [hu]
    refine ⟨fun h1 h2 => by simp [h1, h2, Done, done, at_, adr], fun h => ?_⟩
    have h : ¬(decide (c = 'z') = true ∧ arg = W.none) := by simpa using h
    rw [if_neg h]
    refine ⟨fun hs => utf8_law W n arg va fr s (g := g) (by rw [if_pos hs]) fun b s' e => ⟨fun h => ?_, fun h => ?_⟩, fun hs => ?_⟩
    · rw [e, if_pos h]; rfl
    · rw [e, if_neg h]; simp [Done, done, at_, adr]
    · rw [if_neg (show ¬W.isStr arg s = true by simp [hs])]; unfold Wrong Fails errMsg
      rcases hc with rfl | rfl
      · exact congrArg (fun x => (Got.bad ⟨x, []⟩ fr, s)) (cw W n arg (e := "str") s (by decide))
      · exact congrArg (fun x => (Got.bad ⟨x, []⟩ fr, s)) (cw W n arg (e := "str or None") s (by decide))
  enc c g hc hp := enc_law W n arg va fr s hc (hash := false) ⟨rfl, hp⟩
  encHash c g hc := enc_law W n arg va fr s hc (hash := true) rfl
  encElse g h := by
    show unitE W n arg ⟨g, va, fr⟩ s = _; unfold unitE; rw [if_pos ⟨headNe h (by simp), headNe h (by simp)⟩]; simp only [errMsg]; rw [cp W n arg _ (by decide) (by decide +kernel)]
  isBytes _ := is_law W n arg va fr s rfl (by decide)
  isBytearray _ := is_law W n arg va fr s rfl (by decide)
  isStr _ := is_law W n arg va fr s rfl (by decide)
  object g h := by show unitO W n arg ⟨g, va, fr⟩ s = _; unfold unitO; rw [if_neg (headNe h (by simp)), if_neg (headNe h (by simp))]; simp [done, at_, adr]
  ofClass g c va' h := by
    subst h
    have e : simple_ W n arg ⟨'O' :: '!' :: g, .typ c :: va', fr⟩ s = unitO W n arg ⟨'!' :: g, .typ c :: va', fr⟩ s := rfl
    simp only [e]
    refine ⟨fun h => by simp [unitO, h, Done, done, at_, adr], fun h => ?_⟩
    simp only [unitO, List.headD_cons, if_true, h, Fails, errMsg]
    refine congrArg (fun x => (Got.bad ⟨x, []⟩ fr, s)) ?_
    by_cases q : (W.className c s).head? = some '('
    · obtain ⟨r, hr⟩ := List.head?_eq_some_iff.1 q
      rw [if_pos q]; exact (converterr_law W n _ arg s).1 r hr
    · rw [if_neg q]; exact (converterr_law W n _ arg s).2 fun r hr => q (by rw [hr]; rfl)
  convert g f va' h r s' q := by
    subst h
    have e : simple_ W n arg ⟨'O' :: '&' :: g, .conv f :: va', fr⟩ s = unitO W n arg ⟨'&' :: g, .conv f :: va', fr⟩ s := rfl
    have q : W.convert f (some arg) (adr va') s = (r, s') := by rw [← q]; simp [at_, adr]
    have hu : unitO W n arg ⟨'&' :: g, .conv f :: va', fr⟩ s = if r = 0 then errMsg (converterr_ W n (cs "(unspecified)") arg s') ⟨'&' :: g, .conv f :: va', fr⟩ s'
        else done ⟨g, va'.tail, if r = 0x20000 then addcleanup_ (.conv f (adr va')) fr else fr⟩ s' := by
      unfold unitO; rw [if_neg (by simp), if_pos (by rfl)]; simp only [VA.toFn, List.headD_cons, List.tail_cons, q]
    simp only [e, hu]
    refine ⟨fun h => ?_, fun h => ?_, fun h h1 => ?_⟩
    · rw [if_pos h]; simp only [Fails, errMsg]; rw [cp W n arg _ (by decide) (by decide +kernel)]
    · rw [if_neg (by omega), if_pos h]; simp [Done, done, at_, adr, addcleanup_]
    · rw [if_neg h, if_neg h1]; simp [Done, done, t2]
  writable g := by
    have e : simple_ W n arg ⟨'w' :: '*' :: g, va, fr⟩ s = unitW W n arg ⟨'*' :: g, va, fr⟩ s := rfl
    simp only [e]
    refine ⟨fun e s' q => ?_, fun b s' q => ?_⟩ <;> have q : W.getBuffer arg true (adr va) s = _ := q <;> unfold unitW <;> rw [if_neg (by simp)] <;> simp only [q]
    · simp only [Wrong, Fails, errMsg]; rw [cw W n arg _ (by decide)]; rfl
    · simp [Done, done, at_, adr, addcleanup_]
  writableElse g h := by
    show unitW W n arg ⟨g, va, fr⟩ s = _; unfold unitW; rw [if_pos (headNe h (by simp))]; simp only [errMsg]; rw [cp W n arg _ (by decide) (by decide +kernel)]
  other f h := by
    have fin : ∀ g, errMsg (converterr_ W n (cs "(impossible<bad format char>)") arg s) ⟨g, va, fr⟩ s = (.bad ⟨(b8 "(impossible<bad format char>)").take (n - 1), []⟩ fr, s) := fun g => by
      simp only [errMsg]; rw [cp W n arg _ (by decide) (by decide +kernel)]
    cases f with
    | nil => exact fin _
    | cons c g =>
      have h := h c g rfl
      simp only [Units, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
      refine Eq.trans ?_ (fin g)
      simp [simple_, h]

/-! ### Tuples -/

theorem inside_other {c : Char} {f : T} {l : Nat} (h1 : c ≠ '(') (h2 : c ≠ ')') (h3 : c ≠ ':') (h4 : c ≠ ';') (h5 : ∀ g, c = 'e' → f ≠ 's' :: g) (h6 : ∀ g, c = 'e' → f ≠ 't' :: g) :
    inside (c :: f) l = ((if l = 0 ∧ alpha c = true then (inside f l).1 + 1 else (inside f l).1), (inside f l).2 || decide (c ∈ ['y', 's', 'z'] ∧ f.head? ≠ some '*') || decide (c ∈ ['S', 'Y', 'U']) || decide (c = 'O' ∧ f.head? ≠ some '&')) := by
  rw [inside] <;> (intros; simp_all)
theorem count_law (N : Nat) : ∀ (f : T), f.length ≤ N → ∀ (l m : Nat) (b : Bool), count_ f l m b = (m + (inside f l).1, b || (inside f l).2) := by
  induction N with
  | zero => intro f h l m b; cases f with | nil => simp [count_, inside] | cons c f => simp at h
  | succ N ih =>
    intro f hf l m b
    cases f with
    | nil => simp [count_, inside]
    | cons c f =>
      have hf' : f.length ≤ N := by simpa using hf
      rw [count_]
      by_cases h1 : c = '('
      · subst h1; rw [if_pos rfl, ih f hf']; by_cases h : l = 0 <;> simp [inside, h]; omega
      rw [if_neg h1]
      by_cases h2 : c = ')'
      · subst h2; rw [if_pos rfl]; cases l with
        | zero => simp [inside]
        | succ l => rw [if_neg (by omega), ih f hf']; simp [inside]
      rw [if_neg h2]
      by_cases h3 : c = ':' ∨ c = ';'
      · rw [if_pos h3]; rcases h3 with rfl | rfl <;> simp [inside]
      rw [if_neg h3]
      have ae : alpha 'e' = true := by decide
      by_cases h4 : c = 'e' ∧ (f.headD '\x00' = 's' ∨ f.headD '\x00' = 't')
      · simp only [if_pos h4]
        rw [ih f.tail (by simp; omega)]
        obtain ⟨rfl, h4⟩ := h4
        cases f with
        | nil => rcases h4 with h4 | h4 <;> exact absurd h4 (by decide)
        | cons d f => rcases h4 with h4 | h4 <;> (have h4 : d = _ := h4; subst h4; by_cases h : l = 0 <;> simp [inside, h, ae]) <;> omega
      · simp only [if_neg h4]
        rw [ih f hf', inside_other h1 h2 (fun h => h3 (.inl h)) (fun h => h3 (.inr h)) (fun g h q => h4 ⟨h, by simp [q]⟩) (fun g h q => h4 ⟨h, by simp [q]⟩)]
        have hd : ∀ x : Char, x ≠ '\x00' → decide (f.headD '\x00' ≠ x) = decide (f.head? ≠ some x) := fun x hx => by cases f with
          | nil => simp [hx.symm]
          | cons d f => simp
        have h7 := hd '*' (by decide)
        have h8 := hd '&' (by decide)
        refine Prod.ext ?_ ?_
        · by_cases q : l = 0 ∧ alpha c = true <;> simp only [q, and_self, if_true, if_false] <;> omega
        · simp only [Bool.decide_and, h7, h8]
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          cases b <;> cases (inside f l).2 <;> simp [Bool.or_assoc]
theorem items_law (item : O → Step O S) (y : Got O × St O S) (l : List O) : ∀ (i : Nat) (k : Cur O) (s : St O S), y = items_ item i l k s →
    Each item id (fun i t fr s => y = (.bad ⟨t.text, i :: t.levels⟩ fr, s)) (fun k s => y = (.ok k, s)) (i + 1) l k s := by
  induction l with
  | nil => intro i k s e; exact e
  | cons a l ih =>
    intro i k s e
    refine ⟨fun m fr s' q => ?_, fun k' s' q => ih _ _ _ ?_⟩ <;> have q : item a k s = _ := q <;> rw [e, items_, q]
theorem tuple_law (item : O → Step O S) (k : Cur O) : TupleAt W n item arg k s (tuple_ W n item arg k s) := by
  have hc : count_ k.f 0 0 (W.isTuple arg s) = ((inside k.f 0).1, W.isTuple arg s || (inside k.f 0).2) := by rw [count_law _ k.f (Nat.le_refl _)]; simp
  unfold TupleAt tuple_
  simp only [hc]
  generalize inside k.f 0 = mb at *
  obtain ⟨m, b⟩ := mb
  have go : ∀ (o : O) (s : St O S) (y : Got O × St O S), (y = if (W.items o s).length ≠ m then errMsg (snp n (b8 "must be tuple of length " ++ utf8 (nat m) ++ b8 ", not " ++ utf8 (nat (W.items o s).length))) k s else items_ item 0 (W.items o s) k s) →
      ((W.items o s).length ≠ m → Fails k.fr ((b8 "must be tuple of length " ++ utf8 (nat m) ++ b8 ", not " ++ utf8 (nat (W.items o s).length)).take (n - 1)) y s) ∧
      ((W.items o s).length = m → Each item id (fun i t fr s => y = (.bad ⟨t.text, i :: t.levels⟩ fr, s)) (fun k s => y = (.ok k, s)) 1 (W.items o s) k s) := fun o s y e =>
    ⟨fun h => by rw [e, if_pos h]; rfl, fun h => items_law item y _ 0 k s (by rw [e, if_neg (by simp [h])])⟩
  refine ⟨fun h => go arg s _ (by simp [h]), fun h => ⟨fun hn => by simp only [h, Bool.false_eq_true, if_false]; rw [if_pos hn]; rfl, fun hn => ?_⟩⟩
  simp only [h, Bool.false_eq_true, if_false, Bool.false_or]
  rw [if_neg hn]
  have sized : ∀ (s : St O S) (y : Got O × St O S) (what : String), what = (if b = true then "tuple" else "sequence") →
      (y = (let (len, s) := match W.size arg s with | (.ok v, s) => (v, s) | (.error e, s) => (-1, { s with cur := some e })
        if len ≠ m then errMsg (snp n (b8 "must be " ++ b8 (if b = true then "tuple" else "sequence") ++ b8 " of length " ++ utf8 (nat m) ++ b8 ", not " ++ utf8 (int len))) k s
        else match W.toTuple arg s with
          | (.error e, s) => errSet k { s with cur := some e }
          | (.ok arg, s) => if (W.items arg s).length ≠ m then errMsg (snp n (b8 "must be tuple of length " ++ utf8 (nat m) ++ b8 ", not " ++ utf8 (nat (W.items arg s).length))) k s else items_ item 0 (W.items arg s) k s)) →
      let bad (l : Int) := Fails k.fr ((b8 "must be " ++ b8 what ++ b8 " of length " ++ utf8 (nat m) ++ b8 ", not " ++ utf8 (int l)).take (n - 1)) y
      Call (W.size arg s) (bad (-1)) fun l s => (l ≠ m → bad l s) ∧ (l = m → Call (W.toTuple arg s) (Fails k.fr [] y) fun o s =>
        ((W.items o s).length ≠ m → Fails k.fr ((b8 "must be tuple of length " ++ utf8 (nat m) ++ b8 ", not " ++ utf8 (nat (W.items o s).length)).take (n - 1)) y s) ∧
        ((W.items o s).length = m → Each item id (fun i t fr s => y = (.bad ⟨t.text, i :: t.levels⟩ fr, s)) (fun k s => y = (.ok k, s)) 1 (W.items o s) k s)) := by
    intro s y what hw e
    subst hw
    refine call_i (fun e' s' q => ?_) fun l s' q => ⟨fun hl => ?_, fun hl => call_i (fun e' s2 q2 => ?_) fun o s2 q2 => go o s2 _ ?_⟩
    · simp only [q] at e; rw [if_pos (by omega)] at e; exact e
    · simp only [q] at e; rw [if_pos hl] at e; exact e
    · simp only [q] at e; rw [if_neg (by simp [hl])] at e; simp only [q2] at e; exact e
    · simp only [q] at e; rw [if_neg (by simp [hl])] at e; simp only [q2] at e; exact e
  refine ⟨fun hb => ?_, fun hb => ?_⟩
  · have hb : b = false := hb
    subst hb
    exact sized s _ _ rfl rfl
  · have hb : b = true := hb
    subst hb
    exact call_i (fun e s' q => by simp only [q]; rfl) fun _ s' q => sized s' _ _ rfl (by simp only [q]; rfl)

/-! ### The whole format -/

theorem scan_law : ∀ (f : T) (l mx : Nat) (mn : Option Nat), scan_ f l mx mn = (wants f l).map fun w => ((w.before.map (· + mx)).getD (mn.getD (mx + w.all)), mx + w.all, w.name, w.message) := by
  intro f
  induction f with
  | nil => intro l mx mn; cases l <;> simp [scan_, scan_.close, wants, Except.map]
  | cons c f ih =>
    intro l mx mn
    rw [scan_]
    by_cases h1 : c = '('
    · subst h1; rw [if_pos rfl, wants]
      by_cases h : 30 ≤ l + 1
      · rw [if_pos h, if_neg (show ¬l < 29 by omega)]; rfl
      · rw [if_neg h, if_pos (show l < 29 by omega), ih]
        cases wants f (l + 1) with
        | error t => rfl
        | ok w => cases h0 : w.before <;> by_cases hl : l = 0 <;> simp [Except.map, hl, h0] <;> (try omega) <;> (try (rw [show mx + 1 + w.all = mx + (w.all + 1) by omega]; exact ⟨rfl, rfl⟩))
    rw [if_neg h1]
    by_cases h2 : c = ')'
    · subst h2; rw [if_pos rfl]; cases l with
      | zero => rfl
      | succ l => rw [if_neg (by omega), ih]; rfl
    rw [if_neg h2]
    by_cases h3 : c = ':'
    · subst h3; rw [if_pos rfl]; cases l <;> simp [scan_.close, wants, Except.map]
    rw [if_neg h3]
    by_cases h4 : c = ';'
    · subst h4; rw [if_pos rfl]; cases l <;> simp [scan_.close, wants, Except.map]
    rw [if_neg h4]
    by_cases h5 : c = '|'
    · subst h5; rw [if_pos rfl, ih]
      have : wants ('|' :: f) l = (wants f l).map fun w => if l = 0 ∧ w.before = none then { w with before := some 0 } else w := by cases l <;> rfl
      rw [this]
      cases wants f l with
      | error t => rfl
      | ok w => cases h0 : w.before <;> by_cases hl : l = 0 <;> simp [Except.map, hl, h0]
    rw [if_neg h5, ih]
    have : wants (c :: f) l = (wants f l).map fun w => if l = 0 ∧ alpha c = true ∧ c ≠ 'e' then { w with before := w.before.map (· + 1), all := w.all + 1 } else w := by
      cases l <;> (rw [wants] <;> simp_all)
    rw [this]
    cases wants f l with
    | error t => rfl
    | ok w => cases h0 : w.before <;> by_cases hl : l = 0 ∧ alpha c = true ∧ c ≠ 'e' <;> simp [Except.map, hl, h0] <;> (try omega) <;> (try (rw [show mx + 1 + w.all = mx + (w.all + 1) by omega]; exact ⟨rfl, rfl⟩))
theorem num_eq (n : Nat) : int (n : Int) = nat n := by unfold int; rw [if_neg (by omega)]; rfl
theorem each_mono {item : O → Step O S} {g : Cur O → Cur O} {E : Nat → Msg → List Clean → St O S → Prop} {K K' : Cur O → St O S → Prop} {l : List O} : ∀ {i : Nat} {k : Cur O} {s : St O S},
    Each item g E K i l k s → (∀ k s, K k s → K' k s) → Each item g E K' i l k s := by
  induction l with
  | nil => intro i k s h f; exact f _ _ h
  | cons a l ih => intro i k s h f; exact ⟨h.1, fun k' s' q => ih (h.2 k' s' q) f⟩
theorem args_law (d : Nat) (fname message : Option T) (y : Ret × St O S) (K : Cur O → St O S → Ret × St O S) (l : List O) : ∀ (i : Nat) (k : Cur O) (s : St O S),
    y = (match args_ W n d fname message i l k s with | .error r => toRet r | .ok (k, s) => K k s) →
    Each (item_ W n d) bar (fun i m fr s => y = (.no, (cleanreturn_ W false fr (seterror_ i m.text m.levels fname message s)).2)) (fun k s => y = K k s) (i + 1) l k s := by
  have hb : ∀ k : Cur O, (if k.f.headD '\x00' = '|' then { k with f := k.f.tail } else k) = bar k := by
    rintro ⟨f, va, fr⟩
    cases f with
    | nil => rfl
    | cons c f => by_cases h : c = '|'
                  · subst h; rfl
                  · unfold bar; split <;> simp_all
  induction l with
  | nil => intro i k s e; exact e
  | cons a l ih =>
    intro i k s e
    rw [args_] at e; simp only [hb] at e
    refine ⟨fun m fr s' q => ?_, fun k' s' q => ih _ _ _ ?_⟩
    · simp only [q] at e; rw [e]; rfl
    · simp only [q] at e; exact e
theorem impl_law (c : Option O) (args : List O) (format : T) (compat : Bool) : ImplAt fns W n c args format va compat s (impl_ W n c args format va compat s) := by
  unfold impl_
  rw [scan_law format 0 0 none]
  refine ⟨fun t h => by rw [h]; rfl, fun w h => ?_⟩
  rw [h]
  simp only [Except.map, Nat.add_zero, Nat.zero_add]
  have hm : (w.before.map fun x => x).getD ((none : Option Nat).getD w.all) = w.before.getD w.all := by cases w.before <;> rfl
  simp only [hm]
  refine ⟨fun h1 h2 => by rw [if_pos ⟨h1, h2⟩], fun h1 => ?_⟩
  rw [if_neg (fun q => h1.elim (fun h => by omega) (fun h => by simp [h] at q))]
  have hn : ∀ N, func_ N w.name = funcName N w.name := fun N => by cases w.name <;> rfl
  have nof : ∀ (s : St O S), toRet (cleanreturn_ W false [] s) = (.no, s) := fun s => rfl
  refine ⟨fun hc => ?_, fun hc => ?_⟩ <;> subst hc
  · simp only [if_true, hn, nof]
    refine ⟨fun h0 => ⟨fun ha => by rw [if_pos h0, ha], fun ha => ?_⟩, fun h0 h2 => ⟨fun ha => ?_, fun a ha => ?_⟩, fun h0 h2 => ?_⟩
    · obtain ⟨a, rfl⟩ := Option.ne_none_iff_exists'.1 ha; rw [if_pos h0]
    · have h3 : w.before.getD w.all = 1 := by rw [h0]; exact h2
      rw [if_neg (by omega), if_pos ⟨h3, h0⟩, ha]
    · have h3 : w.before.getD w.all = 1 := by rw [h0]; exact h2
      rw [if_neg (by omega), if_pos ⟨h3, h0⟩, ha]
      refine ⟨fun k s' q => ?_, fun m fr s' q => ?_⟩ <;> have q : item_ W n format.length a ⟨format, va, []⟩ s = _ := q <;> simp only [q] <;> rfl
    · rw [if_neg h0, if_neg (fun q => h2 ⟨q.2, by have := q.1; rw [q.2] at this; exact this⟩)]
  · simp only [Bool.false_eq_true, if_false, hn, nof]
    have cnt : ∀ b : Nat, cs " argument" ++ (if b = 1 then [] else ['s']) = ' ' :: (cs "argument" ++ (if (b : Int) = 1 then [] else ['s'])) := fun b => by
      have e1 : cs " argument" = ' ' :: cs "argument" := by decide
      by_cases h : b = 1 <;> simp [h, e1]; omega
    refine ⟨fun h0 => ⟨fun m hm => ?_, fun hm => ?_⟩, fun h0 h2 => ⟨fun m hm => ?_, fun hm => ?_⟩, fun h0 h2 => ?_⟩
    · rw [if_pos (.inl h0), hm]
    · rw [if_pos (.inl h0), hm]
      simp only [if_pos h0, many, num_eq, List.append_assoc, cnt, List.cons_append]
    · rw [if_pos (.inr h2), hm]
    · rw [if_pos (.inr h2), hm]
      simp only [if_neg (show ¬args.length < w.before.getD w.all by omega), many, num_eq, List.append_assoc, cnt, List.cons_append]
    · rw [if_neg (by omega)]
      have hg : ∀ k : Cur O, (k.f.head? = none ∨ ∃ c, k.f.head? = some c ∧ (alpha c = true ∨ c ∈ ['\x00', '(', '|', ':', ';'])) ↔
          ¬(k.f.headD '\x00' ≠ '\x00' ∧ alpha (k.f.headD '\x00') = false ∧ k.f.headD '\x00' ≠ '(' ∧ k.f.headD '\x00' ≠ '|' ∧ k.f.headD '\x00' ≠ ':' ∧ k.f.headD '\x00' ≠ ';') := fun k => by
        cases k.f with
        | nil => simp
        | cons c f => cases ha : alpha c <;> simp [ha] <;> exact ⟨fun h => by rcases h with rfl | rfl | rfl | rfl | rfl <;> simp, fun h => by by_cases a1 : c = '\x00' <;> by_cases a2 : c = '(' <;> by_cases a3 : c = '|' <;> by_cases a4 : c = ':' <;> simp_all⟩
      let K : Cur O → St O S → Ret × St O S := fun k s => if k.f.headD '\x00' ≠ '\x00' ∧ alpha (k.f.headD '\x00') = false ∧ k.f.headD '\x00' ≠ '(' ∧ k.f.headD '\x00' ≠ '|' ∧ k.f.headD '\x00' ≠ ':' ∧ k.f.headD '\x00' ≠ ';' then
          toRet (cleanreturn_ W false k.fr (s.format "SystemError" (cs "bad format string: " ++ cutUtf8 200 format))) else toRet (cleanreturn_ W true k.fr s)
      refine each_mono (args_law W n format.length w.name w.message _ K args 0 ⟨format, va, []⟩ s rfl) fun k s e => ⟨fun g => ?_, fun g => ?_⟩
      · refine e.trans ?_; show (if _ then _ else _) = _; rw [if_neg ((hg k).1 g)]; rfl
      · refine e.trans ?_; show (if _ then _ else _) = _; rw [if_pos (Classical.not_not.1 fun q => g ((hg k).2 q))]; rfl
theorem tupleOf_law (args : O) (format : T) : TupleOf fns W args format va s (vgetargs1_ W 256 (some args) format va false s) := by
  refine ⟨fun h => by simp [vgetargs1_, h], fun h => ?_⟩
  have : vgetargs1_ W 256 (some args) format va false s = impl_ W 256 (some args) (W.items args s) format va false s := by simp [vgetargs1_, h]
  rw [this]; exact impl_law W 256 va s _ _ _ _

theorem law : Law fns where
  checkPositional := check_law
  unpackStack a n mi ma o s h := unpack_law a n mi ma o s fun q => by omega
  unpackArray a n mi ma o s h := unpack_law a n mi ma o s fun q => by omega
  unpackTuple W a n mi ma o s h := ⟨fun q => by simp [fns, unpackTuple_, q], fun q => by
    have : fns.unpackTuple W a n mi ma o s = unpackStack_ (W.items a s) n mi ma o s := by simp [fns, unpackTuple_, q]
    rw [this]; exact unpack_law _ n mi ma o s fun q => by omega⟩
  noKeywords W f x s := empty_law x _ _ _ _ _ s _ (fun h => by simp [fns, noKeywords_, h]) fun v h => by
    have : (W.file ++ ':' :: nat 2949 : T) = W.file ++ cs ":2949" := by congr 1
    simp only [fns, noKeywords_, h, badCall, this]
  noPositional W f x s := empty_law x _ _ _ _ _ s _ (fun h => by simp [fns, noPositional_, h]) fun v h => by
    have : (W.file ++ ':' :: nat 2967 : T) = W.file ++ cs ":2967" := by congr 1
    simp only [fns, noPositional_, h, badCall, this]
  noKwnames W f x s := empty_law x _ _ _ _ _ s _ (fun h => by simp [fns, noKwnames_, h]) fun v h => by
    simp only [fns, noKwnames_, h, Bool.true_eq_false, if_false]
  validate W x s := by
    have e : (W.file ++ ':' :: nat 1642 ++ cs ": bad argument to internal function" : T) = W.file ++ cs ":1642: bad argument to internal function" := by
      rw [List.append_assoc]; congr 1
    refine ⟨fun h => ?_, fun h h1 => ?_, fun h h1 => ?_⟩
    · simp only [fns, validateKeywords_, h, if_true, badCall, e]
    · have : (W.keys x s).all (fun k => W.isStr k s) = true := List.all_eq_true.2 h1
      simp [fns, validateKeywords_, h, this]
    · have : (W.keys x s).all (fun k => W.isStr k s) = false := by obtain ⟨k, a, b⟩ := h1; exact List.all_eq_false.2 ⟨k, a, by simp [b]⟩
      simp only [fns, validateKeywords_, h, this, if_true, Bool.true_eq_false, if_false]
  badArgument _ _ _ _ _ _ := rfl
  converterr W n e x s := converterr_law W n e x s
  convertcharerr _ _ _ _ := rfl
  seterror := seterror_law
  cleanupPtr _ _ := rfl
  cleanupBuffer W p s := cleanBuf_law W p s
  addcleanup _ _ := rfl
  cleanreturn W fr s := ⟨rfl, by simp only [fns, cleanreturn_, if_true, cleanAll_eq]; rfl⟩
  getbuffer W x p s := getbuffer_law W x p s
  convertbuffer W x p s := convertbuffer_law W x p s
  simple W n arg va fr s := simple_law W n arg va fr s
  tuple W n item arg k s := tuple_law W n arg s item k
  item W n d arg f va fr s := by
    refine ⟨fun h => ?_, fun g h hd => ?_⟩
    · have : ¬f.headD '\x00' = '(' := by cases f with | nil => decide | cons c f => exact fun q => h (by simp at q; simp [q])
      cases d <;> simp only [fns, item_, if_neg this]
    · subst h
      cases d with
      | zero => simp at hd
      | succ d =>
        refine ⟨fun k s' q => ?_, fun m fr' s' q => ?_⟩ <;> have q : tuple_ W n (item_ W n d) arg ⟨g, va, fr⟩ s = _ := q <;> simp [fns, item_, q]
  impl W n c args format va compat s := impl_law W n va s c args format compat
  vgetargs1 W n args format va s := by
    refine ⟨rfl, fun h => by subst h; rfl, fun a h => ⟨fun q => ?_, fun q => ?_⟩⟩ <;> subst h <;> simp [fns, vgetargs1_, q]
  parse W args format va s := impl_law W 256 va s args [] format true
  parseSizeT W args format va s := impl_law W 256 va s args [] format true
  parseTuple W args format va s := tupleOf_law W va s args format
  parseTupleSizeT W args format va s := tupleOf_law W va s args format
  vaParse W args format va s := tupleOf_law W va s args format
  vaParseSizeT W args format va s := tupleOf_law W va s args format
  parseStack W args format va s := impl_law W 256 va s none args format false
  parseArray W args format va s := impl_law W 256 va s none args format false
end
end PyLean.CoreLibs.Gta
