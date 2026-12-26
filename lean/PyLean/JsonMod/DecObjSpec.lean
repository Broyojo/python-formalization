import PyLean.JsonMod.DecObj

/-!
What the bodies of `DecObj.lean` do, on every path and in every world.

A statement `XIs f` follows the outcome `R` of `f` from step to step: `Then (step) R fun a s => ...` says that an exception
of the step is `R`, with the state the step left, and that after a value `a` the rest holds. No step is assumed to
succeed, to be free of effects, or to give the same answer twice. `x_unique` says that the mirror is the only function
that satisfies the statement.
-/

namespace PyLean.JsonMod.DecObj

open PyLean PyLean.JsonMod

section
variable {σ O α β γ : Type}

/-- An outcome, with the state it leaves. -/
abbrev Out (σ O α : Type) := Except (Exn O) α × σ

/-- The next step gives `r`: an exception of it is the outcome `R`, and after a value `k` holds. -/
def Then (r : Out σ O α) (R : Out σ O β) (k : α → σ → Prop) : Prop :=
  (∀ e s, r = (.error e, s) → R = (.error e, s)) ∧ ∀ a s, r = (.ok a, s) → k a s

/-- The next step gives `r` inside `try: ... except StopIteration as err: ...`: after a `StopIteration`, `ks` holds of
`err.value`; any other exception is the outcome. -/
def StopThen (r : Out σ O α) (R : Out σ O β) (ks : O → σ → Prop) (k : α → σ → Prop) : Prop :=
  (∀ a s, r = (.ok a, s) → k a s) ∧ (∀ v s, r = (.error (.stop v), s) → ks v s) ∧
  ∀ e s, r = (.error e, s) → (∀ v, e ≠ .stop v) → R = (.error e, s)

theorem bind_assoc' (m : JM σ O α) (f : α → JM σ O β) (g : β → JM σ O γ) :
    (m >>= f) >>= g = m >>= fun a => f a >>= g := by
  funext s; simp only [bind_run]; rcases m s with ⟨_ | _, _⟩ <;> rfl

theorem pure_bind' (a : α) (f : α → JM σ O β) : (pure a : JM σ O α) >>= f = f a := rfl
theorem raise_bind (e : Exn O) (f : α → JM σ O β) : (raise e : JM σ O α) >>= f = raise e := rfl
theorem ite_bind (c : Prop) [Decidable c] (a b : JM σ O α) (f : α → JM σ O β) :
    (if c then a else b) >>= f = if c then a >>= f else b >>= f := by split <;> rfl

theorem then_step {m : JM σ O α} {f : α → JM σ O β} {s : σ} {R : Out σ O β} {k : α → σ → Prop} (hR : R = (m >>= f) s)
    (h : ∀ a s', R = f a s' → k a s') : Then (m s) R k := by
  subst hR
  refine ⟨fun e s' he => ?_, fun a s' ha => h a s' ?_⟩ <;> rw [bind_run, ‹m s = _›]

theorem then_det {r : Out σ O α} {R R' : Out σ O β} {k k' : α → σ → Prop} (h : Then r R k) (h' : Then r R' k')
    (hk : ∀ a s, k a s → k' a s → R = R') : R = R' := by
  rcases hm : r with ⟨e | a, s⟩
  · rw [h.1 e s hm, h'.1 e s hm]
  · exact hk a s (h.2 a s hm) (h'.2 a s hm)

theorem stop_det {r : Out σ O α} {R R' : Out σ O β} {ks ks' : O → σ → Prop} {k k' : α → σ → Prop}
    (h : StopThen r R ks k) (h' : StopThen r R' ks' k') (hs : ∀ v s, ks v s → ks' v s → R = R')
    (hk : ∀ a s, k a s → k' a s → R = R') : R = R' := by
  rcases hm : r with ⟨e | a, s⟩
  · cases e with
    | stop v => exact hs v s (h.2.1 v s hm) (h'.2.1 v s hm)
    | _ => rw [h.2.2 _ s hm (by intro v hv; cases hv), h'.2.2 _ s hm (by intro v hv; cases hv)]
  · exact hk a s (h.1 a s hm) (h'.1 a s hm)

theorem stop_step {m : JM σ O α} {g : O → JM σ O α} {f : α → JM σ O β} {s : σ} {R : Out σ O β} {ks : O → σ → Prop}
    {k : α → σ → Prop} (hR : R = (tryStop m g >>= f) s) (hs : ∀ v s', R = (g v >>= f) s' → ks v s')
    (h : ∀ a s', R = f a s' → k a s') : StopThen (m s) R ks k := by
  subst hR
  refine ⟨fun a s' ha => h a s' ?_, fun v s' hv => hs v s' ?_, fun e s' he hne => ?_⟩
  · rw [bind_run, tryStop, ha]
  · rw [bind_run, tryStop, hv]; rfl
  · rw [bind_run, tryStop, he]; cases e <;> first | rfl | exact absurd rfl (hne _)

/-! ### `JSONDecodeError.__init__` -/

/-- `n`, the third argument of `doc.count` and `doc.rfind`, is how many characters of `doc` they look at: all for `None`,
otherwise the bound of the slice `doc[:n]`, where a negative one counts from the end. -/
def upto (doc : PStr) : Option Int → Nat
  | none => doc.length
  | some i => if i < 0 then (i + doc.length).toNat else min i.toNat doc.length

/-- `j` is the index of the last `'\n'` of `t`, or `-1` when there is none. -/
def LastNl (t : PStr) (j : Int) : Prop :=
  (j = -1 ∧ 10 ∉ t) ∨ ∃ i : Nat, j = i ∧ t[i]? = some 10 ∧ ∀ k, i < k → t[k]? ≠ some 10

/-- `pos` is used as a slice bound: `None` and an int without running anything; any other object by its `__index__`, and
without one it is a `TypeError`. -/
def EndThen (W : JWorld σ O) (pos : O) (s : σ) (R : Out σ O β) (k : Option Int → σ → Prop) : Prop :=
  (W.isNone pos = true → k none s) ∧ (∀ i, W.asInt pos = some i → k (some i) s) ∧
  (W.isNone pos = false → W.asInt pos = none →
    (W.hasIndex pos = true → Then (W.index pos s) R fun i s => k (some i) s) ∧
    (W.hasIndex pos = false →
      R = (.error (.py (.typeError "slice indices must be integers or have an __index__ method")), s)))

/-- `pos - j`: a `TypeError` for `None`. -/
def SubThen (W : JWorld σ O) (pos : O) (j : Int) (s : σ) (R : Out σ O β) (k : O → σ → Prop) : Prop :=
  (W.isNone pos = true → R = (.error (.py (.typeError "unsupported operand type(s) for -: 'NoneType' and 'int'")), s)) ∧
  (∀ i, W.asInt pos = some i → k (W.int (i - j)) s) ∧
  (W.isNone pos = false → W.asInt pos = none → Then (W.sub pos j s) R k)

/-- `'%d' % o`. -/
def PercentThen (W : JWorld σ O) (n : Nat) (o : O) (s : σ) (R : Out σ O β) (k : PStr → σ → Prop) : Prop :=
  (∀ i, W.asInt o = some i →
    (∀ t, W.decInt i = .ok t → k t s) ∧ ∀ e, W.decInt i = .error e → R = (.error (.py e), s)) ∧
  (W.asInt o = none → Then (W.fmtD n o s) R k)

/-- The numbers and the text of `JSONDecodeError(msg, doc, pos)`. `lineno` is 1 and the newlines of `doc` before `pos`;
`colno` is `pos - j` for the last newline `j` before `pos`, or `-1` when there is none; `pos` is looked at once for each.
Then `msg`, `lineno`, `colno` and `pos` are formatted, in that order. -/
def JdeThen (W : JWorld σ O) (msg : O) (doc : PStr) (pos : O) (s : σ) (R : Out σ O β) (k : Int → O → PStr → σ → Prop) : Prop :=
  EndThen W pos s R fun n s =>
  EndThen W pos s R fun n' s =>
  ∃ j, LastNl (doc.take (upto doc n')) j ∧ SubThen W pos j s R fun colno s =>
  Then (W.str msg s) R fun m s =>
  let lineno : Int := 1 + (doc.take (upto doc n)).count 10
  (∀ e, W.decInt lineno = .error e → R = (.error (.py e), s)) ∧ ∀ l, W.decInt lineno = .ok l →
  PercentThen W 3 colno s R fun c s =>
  PercentThen W 4 pos s R fun p s =>
  k lineno colno (m ++ cs ": line " ++ l ++ cs " column " ++ c ++ cs " (char " ++ p ++ cs ")") s

/-- The outcome `R` is that of `raise JSONDecodeError(msg, doc, pos)`: that exception, or the one its constructor raised. -/
def Raises (W : JWorld σ O) (msg : String) (doc : PStr) (pos : O) (fromNone : Bool) (s : σ) (R : Out σ O β) : Prop :=
  JdeThen W (W.text (cs msg)) doc pos s R fun lineno colno text s =>
    R = (.error (.decode ⟨W.text (cs msg), doc, pos, lineno, colno, text⟩ fromNone), s)

/-- `f` is `JSONDecodeError.__init__`: the numbers and the text, then `ValueError.__init__(self, text)`, then the stores
of `msg`, `doc` and `pos` as they were given, and of `lineno` and `colno`. -/
def JdeInitIs (f : {σ O : Type} → JWorld σ O → O → O → PStr → O → JM σ O O) : Prop :=
  ∀ (σ O : Type) (W : JWorld σ O) (self msg : O) (doc : PStr) (pos : O) (s : σ),
    let R := f W self msg doc pos s
    JdeThen W msg doc pos s R fun lineno colno text s =>
    Then (W.valueErrorInit self text s) R fun _ s =>
    Then (W.setattr self "msg" msg s) R fun _ s =>
    Then (W.setattr self "doc" (W.text doc) s) R fun _ s =>
    Then (W.setattr self "pos" pos s) R fun _ s =>
    Then (W.setattr self "lineno" (W.int lineno) s) R fun _ s =>
    Then (W.setattr self "colno" colno s) R fun _ s => R = (.ok W.none, s)

/-- `f` is `JSONDecodeError.__reduce__`: the class of the instance, whatever subclass it is, with the `msg`, `doc` and
`pos` it has at the time of the call, each read once in this order. -/
def JdeReduceIs (f : {σ O : Type} → JWorld σ O → O → JM σ O (O × O × O × O)) : Prop :=
  ∀ (σ O : Type) (W : JWorld σ O) (self : O) (s : σ),
    let R := f W self s
    Then (W.getattr self "__class__" s) R fun c s =>
    Then (W.getattr self "msg" s) R fun m s =>
    Then (W.getattr self "doc" s) R fun d s =>
    Then (W.getattr self "pos" s) R fun p s => R = (.ok (c, m, d, p), s)

theorem upto_eq (doc : PStr) (i : Int) : pySlice doc 0 i = doc.take (upto doc (some i)) := by
  simp [pySlice, sliceBound, upto]

theorem countNl_eq (doc : PStr) (i : Int) : (countNl doc i : Int) + 1 = 1 + (doc.take (upto doc (some i))).count 10 := by
  rw [countNl, upto_eq, List.count_eq_length_filter]; omega

theorem upto_length (doc : PStr) : upto doc (some (doc.length : Int)) = upto doc none := by
  simp only [upto]; split <;> omega

theorem countTo_eq (doc : PStr) (n : Option Int) : countTo doc n + 1 = 1 + ((doc.take (upto doc n)).count 10 : Nat) := by
  cases n with
  | none =>
    have := countNl_eq doc doc.length
    rwa [upto_length] at this
  | some i => exact countNl_eq doc i

theorem lastNl_zip (t : PStr) : LastNl t (match (t.zipIdx.filter (·.1 == 10)).getLast? with
    | some (_, i) => (i : Int)
    | none => -1) := by
  generalize hr : t.reverse = r
  induction r generalizing t with
  | nil => obtain rfl : t = [] := by simpa using hr
           exact Or.inl ⟨rfl, by simp⟩
  | cons c r ih =>
    obtain rfl : t = r.reverse ++ [c] := by rw [← List.reverse_reverse t, hr]; simp
    replace ih := ih r.reverse (by simp)
    generalize r.reverse = t at ih ⊢
    rw [List.zipIdx_append, List.filter_append]
    by_cases hc : c = 10
    · subst hc
      right
      refine ⟨t.length, ?_, by simp, fun k hk => ?_⟩
      · simp
      · rw [List.getElem?_eq_none (by simp; omega)]; simp
    · have hf : List.filter (fun x => x.1 == 10) ([c].zipIdx (0 + t.length)) = [] := by simp [hc]
      rw [hf, List.append_nil]
      rcases ih with ⟨h1, h2⟩ | ⟨i, h1, h2, h3⟩
      · exact Or.inl ⟨h1, by simp [h2, Ne.symm hc]⟩
      · right
        have hi : i < t.length := (List.getElem?_eq_some_iff.mp h2).1
        refine ⟨i, h1, by rw [List.getElem?_append_left hi]; exact h2, fun k hk => ?_⟩
        by_cases hkt : k < t.length
        · rw [List.getElem?_append_left hkt]; exact h3 k hk
        · rw [List.getElem?_append_right (by omega)]
          rcases Nat.eq_zero_or_pos (k - t.length) with h0 | h0
          · rw [h0]; simp [hc]
          · rw [List.getElem?_eq_none (by simp; omega)]; simp

theorem rfindTo_last (doc : PStr) (n : Option Int) : LastNl (doc.take (upto doc n)) (rfindTo doc n) := by
  have h : ∀ i, LastNl (doc.take (upto doc (some i))) (rfindNl doc i) := by
    intro i
    rw [← upto_eq]; exact lastNl_zip _
  cases n with
  | none =>
    have h := h doc.length
    rwa [upto_length] at h
  | some i => exact h i

theorem lastNl_unique {t : PStr} {i j : Int} (h : LastNl t i) (h' : LastNl t j) : i = j := by
  rcases h with ⟨h1, h2⟩ | ⟨a, h1, h2, h3⟩ <;> rcases h' with ⟨k1, k2⟩ | ⟨b, k1, k2, k3⟩
  · omega
  · exact absurd (List.mem_of_getElem? k2) h2
  · exact absurd (List.mem_of_getElem? h2) k2
  · rcases Nat.lt_trichotomy a b with h | h | h
    · exact absurd k2 (h3 b h)
    · omega
    · exact absurd h2 (k3 a h)

theorem end_step {W : JWorld σ O} {pos : O} {f : Option Int → JM σ O β} {s : σ} {R : Out σ O β} {k : Option Int → σ → Prop}
    (hR : R = (sliceEnd W pos >>= f) s) (h : ∀ a s', R = f a s' → k a s') : EndThen W pos s R k := by
  refine ⟨fun hn => h _ _ ?_, fun i hi => h _ _ ?_, fun hn hi => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · rw [hR]; simp only [sliceEnd, hn, ite_true]; rfl
  · have hn : W.isNone pos = false := by
      cases hn : W.isNone pos
      · rfl
      · rw [W.none_int pos hn] at hi; cases hi
    rw [hR]; simp only [sliceEnd, hn, hi, Bool.false_eq_true, ite_false]; rfl
  · refine then_step (f := fun i => f (some i)) ?_ fun i s' h' => h _ _ h'
    rw [hR]; simp only [sliceEnd, hn, hi, hx, Bool.false_eq_true, ite_false, ite_true, bind_assoc', pure_bind']
  · rw [hR]; simp only [sliceEnd, hn, hi, hx, Bool.false_eq_true, ite_false]; rfl

theorem end_det {W : JWorld σ O} {pos : O} {s : σ} {R R' : Out σ O β} {k k' : Option Int → σ → Prop}
    (h : EndThen W pos s R k) (h' : EndThen W pos s R' k') (hk : ∀ a s, k a s → k' a s → R = R') : R = R' := by
  cases hn : W.isNone pos with
  | true => exact hk _ _ (h.1 hn) (h'.1 hn)
  | false =>
    cases hi : W.asInt pos with
    | some i => exact hk _ _ (h.2.1 i hi) (h'.2.1 i hi)
    | none =>
      cases hx : W.hasIndex pos with
      | true => exact then_det ((h.2.2 hn hi).1 hx) ((h'.2.2 hn hi).1 hx) fun _ _ a b => hk _ _ a b
      | false => rw [(h.2.2 hn hi).2 hx, (h'.2.2 hn hi).2 hx]

theorem sub_step {W : JWorld σ O} {pos : O} {j : Int} {f : O → JM σ O β} {s : σ} {R : Out σ O β} {k : O → σ → Prop}
    (hR : R = (subInt W pos j >>= f) s) (h : ∀ a s', R = f a s' → k a s') : SubThen W pos j s R k := by
  refine ⟨fun hn => ?_, fun i hi => h _ _ ?_, fun hn hi => then_step ?_ h⟩
  · rw [hR]; simp only [subInt, hn, W.none_int pos hn, ite_true]; rfl
  · rw [hR]; simp only [subInt, hi]; rfl
  · rw [hR]; simp only [subInt, hi, hn, Bool.false_eq_true, ite_false]

theorem sub_det {W : JWorld σ O} {pos : O} {j : Int} {s : σ} {R R' : Out σ O β} {k k' : O → σ → Prop}
    (h : SubThen W pos j s R k) (h' : SubThen W pos j s R' k') (hk : ∀ a s, k a s → k' a s → R = R') : R = R' := by
  cases hn : W.isNone pos with
  | true => rw [h.1 hn, h'.1 hn]
  | false =>
    cases hi : W.asInt pos with
    | some i => exact hk _ _ (h.2.1 i hi) (h'.2.1 i hi)
    | none => exact then_det (h.2.2 hn hi) (h'.2.2 hn hi) hk

theorem percent_step {W : JWorld σ O} {n : Nat} {o : O} {f : PStr → JM σ O β} {s : σ} {R : Out σ O β} {k : PStr → σ → Prop}
    (hR : R = (percentD W n o >>= f) s) (h : ∀ a s', R = f a s' → k a s') : PercentThen W n o s R k := by
  refine ⟨fun i hi => ⟨fun t ht => h _ _ ?_, fun e he => ?_⟩, fun hi => then_step ?_ h⟩
  · rw [hR]; simp only [percentD, hi, ht, lift]; rfl
  · rw [hR]; simp only [percentD, hi, he, lift]; rfl
  · rw [hR]; simp only [percentD, hi]

theorem percent_det {W : JWorld σ O} {n : Nat} {o : O} {s : σ} {R R' : Out σ O β} {k k' : PStr → σ → Prop}
    (h : PercentThen W n o s R k) (h' : PercentThen W n o s R' k') (hk : ∀ a s, k a s → k' a s → R = R') : R = R' := by
  cases hi : W.asInt o with
  | some i =>
    cases ht : W.decInt i with
    | ok t => exact hk _ _ ((h.1 i hi).1 t ht) ((h'.1 i hi).1 t ht)
    | error e => rw [(h.1 i hi).2 e ht, (h'.1 i hi).2 e ht]
  | none => exact then_det (h.2 hi) (h'.2 hi) hk

theorem jde_step {W : JWorld σ O} {msg : O} {doc : PStr} {pos : O} {f : Int × O × PStr → JM σ O β} {s : σ} {R : Out σ O β}
    {k : Int → O → PStr → σ → Prop} (hR : R = (jdeCompute W msg doc pos >>= f) s)
    (h : ∀ l c t s', R = f (l, c, t) s' → k l c t s') : JdeThen W msg doc pos s R k := by
  simp only [jdeCompute, bind_assoc', pure_bind'] at hR
  refine end_step hR fun n s hR => end_step hR fun n' s hR => ⟨_, rfindTo_last doc n', sub_step hR fun colno s hR =>
    then_step hR fun m s hR => ⟨fun e he => ?_, fun l hl => ?_⟩⟩
  · rw [← countTo_eq] at he; rw [hR, he]; rfl
  · have hl' := hl
    rw [← countTo_eq] at hl'; rw [hl'] at hR
    refine percent_step (by simpa only [lift, pure_bind'] using hR) fun c s hR => percent_step hR fun p s hR => ?_
    rw [← countTo_eq]; exact h _ _ _ _ hR

theorem jde_det {W : JWorld σ O} {msg : O} {doc : PStr} {pos : O} {s : σ} {R R' : Out σ O β}
    {k k' : Int → O → PStr → σ → Prop} (h : JdeThen W msg doc pos s R k) (h' : JdeThen W msg doc pos s R' k')
    (hk : ∀ l c t s, k l c t s → k' l c t s → R = R') : R = R' := by
  refine end_det h h' fun n s h h' => end_det h h' fun n' s h h' => ?_
  obtain ⟨j, hj, h⟩ := h
  obtain ⟨j', hj', h'⟩ := h'
  obtain rfl := lastNl_unique hj hj'
  refine sub_det h h' fun colno s h h' => then_det h h' fun m s h h' => ?_
  cases hl : W.decInt (1 + ((doc.take (upto doc n)).count 10 : Nat)) with
  | error e => rw [h.1 e hl, h'.1 e hl]
  | ok l => exact percent_det (h.2 l hl) (h'.2 l hl) fun c s h h' => percent_det h h' fun p s h h' => hk _ _ _ _ h h'

theorem raises_step {W : JWorld σ O} {msg : String} {doc : PStr} {pos : O} {b : Bool} {s : σ} {R : Out σ O β}
    (hR : R = raiseJde W msg doc pos b s) : Raises W msg doc pos b s R :=
  jde_step hR fun _ _ _ _ h => h

theorem raiseJde_bind (W : JWorld σ O) (msg : String) (doc : PStr) (pos : O) (b : Bool) (f : α → JM σ O β) :
    (raiseJde W msg doc pos b : JM σ O α) >>= f = raiseJde W msg doc pos b := by
  simp only [raiseJde, bind_assoc']; rfl

theorem raises_det {W : JWorld σ O} {msg : String} {doc : PStr} {pos : O} {b : Bool} {s : σ} {R R' : Out σ O β}
    (h : Raises W msg doc pos b s R) (h' : Raises W msg doc pos b s R') : R = R' :=
  jde_det h h' fun _ _ _ _ h h' => h.trans h'.symm

theorem jdeInit_is : JdeInitIs jdeInit := by
  intro σ O W self msg doc pos s
  exact jde_step rfl fun _ _ _ s h => then_step h fun _ s h => then_step h fun _ s h => then_step h fun _ s h =>
    then_step h fun _ s h => then_step h fun _ s h => then_step h fun _ s h => h

theorem jdeInit_unique {f : {σ O : Type} → JWorld σ O → O → O → PStr → O → JM σ O O} (h : JdeInitIs f) (W : JWorld σ O)
    (self msg : O) (doc : PStr) (pos : O) (s : σ) : f W self msg doc pos s = jdeInit W self msg doc pos s :=
  jde_det (h σ O W self msg doc pos s) (jdeInit_is σ O W self msg doc pos s) fun _ _ _ _ a b =>
    then_det a b fun _ _ a b => then_det a b fun _ _ a b => then_det a b fun _ _ a b => then_det a b fun _ _ a b =>
    then_det a b fun _ _ a b => then_det a b fun _ _ a b => a.trans b.symm

theorem jdeReduce_is : JdeReduceIs jdeReduce := by
  intro σ O W self s
  exact then_step rfl fun _ s h => then_step h fun _ s h => then_step h fun _ s h => then_step h fun _ s h => h

theorem jdeReduce_unique {f : {σ O : Type} → JWorld σ O → O → JM σ O (O × O × O × O)} (h : JdeReduceIs f) (W : JWorld σ O)
    (self : O) (s : σ) : f W self s = jdeReduce W self s :=
  then_det (h σ O W self s) (jdeReduce_is σ O W self s) fun _ _ a b => then_det a b fun _ _ a b =>
    then_det a b fun _ _ a b => then_det a b fun _ _ a b => a.trans b.symm

/-! ### `JSONArray` -/

/-- White space from `e` on is skipped when `s[e:e + 1]` is a white space character or empty, by a match from `e + 1`. -/
def SkipThen (s : PStr) (e : Int) (st : σ) (R : Out σ O β) (k : Int → σ → Prop) : Prop :=
  (inWsSlice (at1 s e) = true → Then (wsMatch s (e + 1) st) R k) ∧ (inWsSlice (at1 s e) = false → k e st)

/-- `scan_once(s, e)` is called and its result unpacked; a `StopIteration` of either, whoever raised it, becomes
`JSONDecodeError("Expecting value", s, err.value) from None`, or what that constructor raises. -/
def ScanThen (W : JWorld σ O) (s : PStr) (scan : O) (e : Int) (st : σ) (R : Out σ O β) (k : O × Int → σ → Prop) : Prop :=
  StopThen ((do let r ← W.call scan [W.text s, W.int e] []; W.unpackEnd r : JM σ O (O × Int)) st) R
    (fun v st => Raises W "Expecting value" s v true st R) k

/-- The value of an array: the list, or what `array_hook` makes of it; its exceptions, `StopIteration` included, pass on. -/
def ArrDone (W : JWorld σ O) (hook : O) (vs : List O) (e : Int) (st : σ) (R : Out σ O (O × Int)) : Prop :=
  (W.isNone hook = true → R = (.ok (W.list vs, e), st)) ∧
  (W.isNone hook = false → Then (W.call hook [W.list vs] [] st) R fun r st => R = (.ok (r, e), st))

/-- What `loop` does with one more unit of fuel, at an element. -/
def ArrLoopIs (W : JWorld σ O) (s : PStr) (scan hook : O) (loop : Nat → Int → List O → JM σ O (O × Int)) : Prop :=
  (∀ e vs st, loop 0 e vs st = (.error .fuel, st)) ∧ ∀ n e vs st,
    let R := loop (n + 1) e vs st
    ScanThen W s scan e st R fun (value, e) st =>
    SkipThen s e st R fun e st =>
    (at1 s e = [93] → ArrDone W hook (vs ++ [value]) (e + 1) st R) ∧
    (at1 s e ≠ [93] → at1 s e ≠ [44] → Raises W "Expecting ',' delimiter" s (W.int e) false st R) ∧
    (at1 s e = [44] →
      let (e', nc) := pyTryWs s (e + 1) [44]
      (nc = [93] → Raises W "Illegal trailing comma before end of array" s (W.int e) false st R) ∧
      (nc ≠ [93] → R = loop n e' (vs ++ [value]) st))

/-- `f` is `JSONArray`. -/
def JsonArrayIs (f : {σ O : Type} → JWorld σ O → Nat → PStr → Int → O → O → JM σ O (O × Int)) : Prop :=
  ∀ (σ O : Type) (W : JWorld σ O) (s : PStr) (scan hook : O), ∃ loop, ArrLoopIs W s scan hook loop ∧
    ∀ fuel e st, let R := f W fuel s e scan hook st
      SkipThen s e st R fun e st =>
      (at1 s e = [93] → ArrDone W hook [] (e + 1) st R) ∧
      (at1 s e ≠ [93] → R = loop fuel e [] st)

theorem skip_step {s : PStr} {e : Int} {f : Int → JM σ O β} {st : σ} {R : Out σ O β} {k : Int → σ → Prop}
    (hR : R = (skipFrom s e >>= f) st) (h : ∀ a s', R = f a s' → k a s') : SkipThen s e st R k := by
  refine ⟨fun hw => then_step ?_ h, fun hw => h _ _ ?_⟩
  · rw [hR]; simp only [skipFrom, hw, ite_true]
  · rw [hR]; simp only [skipFrom, hw, Bool.false_eq_true, ite_false]; rfl

theorem skip_det {s : PStr} {e : Int} {st : σ} {R R' : Out σ O β} {k k' : Int → σ → Prop}
    (h : SkipThen s e st R k) (h' : SkipThen s e st R' k') (hk : ∀ a s, k a s → k' a s → R = R') : R = R' := by
  cases hw : inWsSlice (at1 s e) with
  | true => exact then_det (h.1 hw) (h'.1 hw) hk
  | false => exact hk _ _ (h.2 hw) (h'.2 hw)

theorem scan_step {W : JWorld σ O} {s : PStr} {scan : O} {e : Int} {f : O × Int → JM σ O β} {st : σ} {R : Out σ O β}
    {k : O × Int → σ → Prop} (hR : R = (scanValue W s scan e >>= f) st) (h : ∀ a s', R = f a s' → k a s') :
    ScanThen W s scan e st R k :=
  stop_step hR (fun v s' h' => raises_step (by rw [h', raiseJde_bind])) h

theorem scan_det {W : JWorld σ O} {s : PStr} {scan : O} {e : Int} {st : σ} {R R' : Out σ O β} {k k' : O × Int → σ → Prop}
    (h : ScanThen W s scan e st R k) (h' : ScanThen W s scan e st R' k') (hk : ∀ a s, k a s → k' a s → R = R') : R = R' :=
  stop_det h h' (fun _ _ a b => raises_det a b) hk

theorem arrDone_step {W : JWorld σ O} {hook : O} {vs : List O} {e : Int} {st : σ} {R : Out σ O (O × Int)}
    (hR : R = (finishArr W hook vs >>= fun r => pure (r, e)) st) : ArrDone W hook vs e st R := by
  refine ⟨fun hn => ?_, fun hn => then_step (f := fun r => pure (r, e)) ?_ fun r s h => h⟩ <;>
    rw [hR] <;> simp only [finishArr, hn, ite_true, Bool.false_eq_true, ite_false]
  rfl

theorem arrDone_det {W : JWorld σ O} {hook : O} {vs : List O} {e : Int} {st : σ} {R R' : Out σ O (O × Int)}
    (h : ArrDone W hook vs e st R) (h' : ArrDone W hook vs e st R') : R = R' := by
  cases hn : W.isNone hook with
  | true => rw [h.1 hn, h'.1 hn]
  | false => exact then_det (h.2 hn) (h'.2 hn) fun _ _ a b => a.trans b.symm

theorem arrLoop_succ (W : JWorld σ O) (s : PStr) (scan hook : O) (n : Nat) (e : Int) (vs : List O) :
    arrLoop W s scan hook (n + 1) e vs = scanValue W s scan e >>= fun x => arrAfter W s x.2 >>= fun a =>
      match a with
      | .close e => finishArr W hook (vs ++ [x.1]) >>= fun r => pure (r, e)
      | .next e => arrLoop W s scan hook n e (vs ++ [x.1]) := by rw [arrLoop]; rfl

theorem arrLoop_is (W : JWorld σ O) (s : PStr) (scan hook : O) : ArrLoopIs W s scan hook (arrLoop W s scan hook) := by
  refine ⟨fun _ _ _ => rfl, fun n e vs st => scan_step (congrFun (arrLoop_succ W s scan hook n e vs) st) ?_⟩
  rintro ⟨value, e⟩ st h
  simp only [arrAfter, bind_assoc'] at h
  refine skip_step h fun e st h => ⟨fun h1 => ?_, fun h1 h2 => ?_, fun h2 => ?_⟩
  · simp only [h1, ite_true, pure_bind'] at h
    exact arrDone_step h
  · simp only [h1, h2, ite_false, ne_eq, not_false_eq_true, ite_true, raiseJde_bind] at h
    rw [show e + 1 - 1 = e by omega] at h
    exact raises_step h
  · have h1 : ¬ at1 s e = [93] := by rw [h2]; decide
    simp only [h2, show ¬ ([44] : PStr) = [93] by decide, ite_false, ne_eq, not_true_eq_false] at h
    rw [show e + 1 - 1 = e by omega] at h
    generalize pyTryWs s (e + 1) [44] = x at h ⊢
    obtain ⟨e', nc⟩ := x
    refine ⟨fun h3 => ?_, fun h3 => ?_⟩
    · simp only [h3, ite_true, raiseJde_bind] at h; exact raises_step h
    · simp only [h3, ite_false, pure_bind'] at h; exact h

theorem jsonArray_is : JsonArrayIs jsonArray := by
  intro σ O W s scan hook
  refine ⟨arrLoop W s scan hook, arrLoop_is W s scan hook, fun fuel e st => skip_step rfl fun e st h =>
    ⟨fun h1 => ?_, fun h1 => ?_⟩⟩
  · simp only [h1, ite_true] at h; exact arrDone_step h
  · simp only [h1, ite_false] at h; exact h

theorem arrLoop_unique {W : JWorld σ O} {s : PStr} {scan hook : O} {loop loop' : Nat → Int → List O → JM σ O (O × Int)}
    (h : ArrLoopIs W s scan hook loop) (h' : ArrLoopIs W s scan hook loop') : ∀ n e vs st, loop n e vs st = loop' n e vs st := by
  intro n
  induction n with
  | zero => intro e vs st; rw [h.1, h'.1]
  | succ n ih =>
    intro e vs st
    refine scan_det (h.2 n e vs st) (h'.2 n e vs st) fun (value, e) st a b => skip_det a b fun e st a b => ?_
    by_cases h1 : at1 s e = [93]
    · exact arrDone_det (a.1 h1) (b.1 h1)
    by_cases h2 : at1 s e = [44]
    · have a := a.2.2 h2
      have b := b.2.2 h2
      generalize pyTryWs s (e + 1) [44] = x at a b
      obtain ⟨e', nc⟩ := x
      by_cases h3 : nc = [93]
      · exact raises_det (a.1 h3) (b.1 h3)
      · exact (a.2 h3).trans ((ih _ _ _).trans (b.2 h3).symm)
    · exact raises_det (a.2.1 h1 h2) (b.2.1 h1 h2)

theorem jsonArray_unique {f : {σ O : Type} → JWorld σ O → Nat → PStr → Int → O → O → JM σ O (O × Int)} (h : JsonArrayIs f)
    (W : JWorld σ O) (fuel : Nat) (s : PStr) (e : Int) (scan hook : O) (st : σ) :
    f W fuel s e scan hook st = jsonArray W fuel s e scan hook st := by
  obtain ⟨l, hl, h⟩ := h σ O W s scan hook
  obtain ⟨l', hl', h'⟩ := jsonArray_is σ O W s scan hook
  refine skip_det (h fuel e st) (h' fuel e st) fun e st a b => ?_
  by_cases h1 : at1 s e = [93]
  · exact arrDone_det (a.1 h1) (b.1 h1)
  · exact (a.2 h1).trans ((arrLoop_unique hl hl' _ _ _ _).trans (b.2 h1).symm)

/-! ### `JSONObject` -/

/-- The value of an object with the pairs `ps`, in document order: `object_pairs_hook(ps)` when that hook is not `None`,
whatever `object_hook` is; else the dict of the pairs, or what `object_hook` makes of it. -/
def ObjDone (W : JWorld σ O) (ohook phook : O) (ps : List (PStr × O)) (e : Int) (st : σ) (R : Out σ O (O × Int)) : Prop :=
  (W.isNone phook = false → Then (W.call phook [W.pairs ps] [] st) R fun r st => R = (.ok (r, e), st)) ∧
  (W.isNone phook = true → W.isNone ohook = false →
    Then (W.call ohook [W.dict (dictItems ps)] [] st) R fun r st => R = (.ok (r, e), st)) ∧
  (W.isNone phook = true → W.isNone ohook = true → R = (.ok (W.dict (dictItems ps), e), st))

/-- From the end `e` of a key to its value: the `:` is at `e`, or after white space. -/
def ColonThen (W : JWorld σ O) (s : PStr) (e : Int) (st : σ) (R : Out σ O β) (k : Int → σ → Prop) : Prop :=
  (at1 s e = [58] → k (pyTryWs s (e + 1) []).1 st) ∧
  (at1 s e ≠ [58] → Then (wsMatch s e st) R fun e st =>
    (at1 s e = [58] → k (pyTryWs s (e + 1) []).1 st) ∧
    (at1 s e ≠ [58] → Raises W "Expecting ':' delimiter" s (W.int e) false st R))

/-- What `loop` does with one more unit of fuel, past the opening quote of a key. -/
def ObjLoopIs (W : JWorld σ O) (s : PStr) (strict scan ohook phook : O)
    (loop : Nat → Int → List (PStr × O) → JM σ O (O × Int)) : Prop :=
  (∀ e ps st, loop 0 e ps st = (.error .fuel, st)) ∧ ∀ n e ps st,
    let R := loop (n + 1) e ps st
    Then (W.scanstring s e strict st) R fun (key, e) st =>
    ColonThen W s e st R fun e st =>
    ScanThen W s scan e st R fun (value, e) st =>
    let (e, nc) := pyNextChar s e
    (nc = some 125 → ObjDone W ohook phook (ps ++ [(key, value)]) (e + 1) st R) ∧
    (nc ≠ some 125 → nc ≠ some 44 → Raises W "Expecting ',' delimiter" s (W.int e) false st R) ∧
    (nc = some 44 → Then (wsMatch s (e + 1) st) R fun e' st =>
      (at1 s e' = [34] → R = loop n (e' + 1) (ps ++ [(key, value)]) st) ∧
      (at1 s e' = [125] → Raises W "Illegal trailing comma before end of object" s (W.int e) false st R) ∧
      (at1 s e' ≠ [34] → at1 s e' ≠ [125] →
        Raises W "Expecting property name enclosed in double quotes" s (W.int e') false st R))

/-- `f` is `JSONObject`. -/
def JsonObjectIs (f : {σ O : Type} → JWorld σ O → Nat → PStr → Int → (_ _ _ _ : O) → JM σ O (O × Int)) : Prop :=
  ∀ (σ O : Type) (W : JWorld σ O) (s : PStr) (strict scan ohook phook : O),
    ∃ loop, ObjLoopIs W s strict scan ohook phook loop ∧
    ∀ fuel e st, let R := f W fuel s e strict scan ohook phook st
      (at1 s e = [34] → R = loop fuel (e + 1) [] st) ∧
      (at1 s e ≠ [34] →
        let rest (e : Int) (st : σ) : Prop :=
          (at1 s e = [125] → ObjDone W ohook phook [] (e + 1) st R) ∧
          (at1 s e = [34] → R = loop fuel (e + 1) [] st) ∧
          (at1 s e ≠ [125] → at1 s e ≠ [34] →
            Raises W "Expecting property name enclosed in double quotes" s (W.int e) false st R)
        (inWsSlice (at1 s e) = true → Then (wsMatch s e st) R rest) ∧ (inWsSlice (at1 s e) = false → rest e st))

theorem objDone_step {W : JWorld σ O} {ohook phook : O} {ps : List (PStr × O)} {e : Int} {st : σ} {R : Out σ O (O × Int)}
    (hR : R = (finishObj W ohook phook ps >>= fun r => pure (r, e)) st) : ObjDone W ohook phook ps e st R := by
  refine ⟨fun hp => then_step (f := fun r => pure (r, e)) ?_ fun r s h => h, fun hp ho =>
    then_step (f := fun r => pure (r, e)) ?_ fun r s h => h, fun hp ho => ?_⟩ <;>
    rw [hR] <;> simp only [finishObj, *, ite_true, Bool.false_eq_true, ite_false]
  rfl

theorem objDone_det {W : JWorld σ O} {ohook phook : O} {ps : List (PStr × O)} {e : Int} {st : σ} {R R' : Out σ O (O × Int)}
    (h : ObjDone W ohook phook ps e st R) (h' : ObjDone W ohook phook ps e st R') : R = R' := by
  cases hp : W.isNone phook with
  | false => exact then_det (h.1 hp) (h'.1 hp) fun _ _ a b => a.trans b.symm
  | true =>
    cases ho : W.isNone ohook with
    | false => exact then_det (h.2.1 hp ho) (h'.2.1 hp ho) fun _ _ a b => a.trans b.symm
    | true => rw [h.2.2 hp ho, h'.2.2 hp ho]

theorem colon_step {W : JWorld σ O} {s : PStr} {e : Int} {f : Int → JM σ O β} {st : σ} {R : Out σ O β} {k : Int → σ → Prop}
    (hR : R = (objColon W s e >>= f) st) (h : ∀ a s', R = f a s' → k a s') : ColonThen W s e st R k := by
  refine ⟨fun h1 => h _ _ ?_, fun h1 => ?_⟩
  · rw [hR]; simp only [objColon, h1, ne_eq, not_true_eq_false, ite_false]; rfl
  · simp only [objColon, h1, ne_eq, not_false_eq_true, ite_true, bind_assoc'] at hR
    refine then_step hR fun e st hR => ⟨fun h2 => h _ _ ?_, fun h2 => raises_step ?_⟩
    · rw [hR]; simp only [h2, not_true_eq_false, ite_false]; rfl
    · rw [hR]; simp only [h2, not_false_eq_true, ite_true, raiseJde_bind]

theorem colon_det {W : JWorld σ O} {s : PStr} {e : Int} {st : σ} {R R' : Out σ O β} {k k' : Int → σ → Prop}
    (h : ColonThen W s e st R k) (h' : ColonThen W s e st R' k') (hk : ∀ a s, k a s → k' a s → R = R') : R = R' := by
  by_cases h1 : at1 s e = [58]
  · exact hk _ _ (h.1 h1) (h'.1 h1)
  · refine then_det (h.2 h1) (h'.2 h1) fun e st a b => ?_
    by_cases h2 : at1 s e = [58]
    · exact hk _ _ (a.1 h2) (b.1 h2)
    · exact raises_det (a.2 h2) (b.2 h2)

theorem objLoop_succ (W : JWorld σ O) (s : PStr) (strict scan ohook phook : O) (n : Nat) (e : Int) (ps : List (PStr × O)) :
    objLoop W s strict scan ohook phook (n + 1) e ps = W.scanstring s e strict >>= fun k => objColon W s k.2 >>= fun e =>
      scanValue W s scan e >>= fun x => objAfter W s x.2 >>= fun a =>
      match a with
      | .close e => finishObj W ohook phook (ps ++ [(k.1, x.1)]) >>= fun r => pure (r, e)
      | .next e => objLoop W s strict scan ohook phook n e (ps ++ [(k.1, x.1)]) := by rw [objLoop]; rfl

theorem objLoop_is (W : JWorld σ O) (s : PStr) (strict scan ohook phook : O) :
    ObjLoopIs W s strict scan ohook phook (objLoop W s strict scan ohook phook) := by
  refine ⟨fun _ _ _ => rfl, fun n e ps st =>
    then_step (congrFun (objLoop_succ W s strict scan ohook phook n e ps) st) ?_⟩
  rintro ⟨key, e⟩ st h
  refine colon_step h fun e st h => scan_step h ?_
  rintro ⟨value, e⟩ st h
  simp only [objAfter] at h
  dsimp only
  generalize pyNextChar s e = x at h ⊢
  obtain ⟨e, nc⟩ := x
  dsimp only at h ⊢
  simp only [show e + 1 - 1 = e by omega] at h
  refine ⟨fun h1 => ?_, fun h1 h2 => ?_, fun h2 => ?_⟩
  · simp only [h1, ite_true, pure_bind'] at h; exact objDone_step h
  · simp only [h1, h2, ite_false, ne_eq, not_false_eq_true, ite_true, raiseJde_bind] at h; exact raises_step h
  · subst h2
    simp only [show ¬ (some 44 = some 125) by decide, ite_false, ne_eq, not_true_eq_false, bind_assoc'] at h
    refine then_step h fun e' st h => ⟨fun h3 => ?_, fun h3 => ?_, fun h3 h4 => ?_⟩
    · simp only [h3, not_true_eq_false, ite_false, pure_bind'] at h; exact h
    · simp only [h3, show ¬ ([125] : PStr) = [34] by decide, not_false_eq_true, ite_true, raiseJde_bind] at h
      exact raises_step h
    · simp only [h3, h4, not_false_eq_true, ite_true, ite_false, raiseJde_bind, show e' + 1 - 1 = e' by omega] at h
      exact raises_step h

theorem jsonObject_is : JsonObjectIs jsonObject := by
  intro σ O W s strict scan ohook phook
  refine ⟨objLoop W s strict scan ohook phook, objLoop_is W s strict scan ohook phook, fun fuel e st =>
    ⟨fun h1 => ?_, fun h1 => ?_⟩⟩
  · simp only [jsonObject, h1, ne_eq, not_true_eq_false, ite_false]
  · have key : ∀ (e : Int) (st : σ) (R : Out σ O (O × Int)), R = objOpen W fuel s strict scan ohook phook e st →
        (at1 s e = [125] → ObjDone W ohook phook [] (e + 1) st R) ∧
        (at1 s e = [34] → R = objLoop W s strict scan ohook phook fuel (e + 1) [] st) ∧
        (at1 s e ≠ [125] → at1 s e ≠ [34] →
          Raises W "Expecting property name enclosed in double quotes" s (W.int e) false st R) := by
      intro e st R hR
      simp only [objOpen] at hR
      refine ⟨fun h2 => ?_, fun h2 => ?_, fun h2 h3 => ?_⟩
      · simp only [h2, ite_true] at hR; exact objDone_step hR
      · simp only [h2, show ¬ ([34] : PStr) = [125] by decide, ne_eq, not_true_eq_false, ite_false] at hR; exact hR
      · simp only [h2, h3, ne_eq, not_false_eq_true, ite_true, ite_false] at hR; exact raises_step hR
    refine ⟨fun hw => then_step (f := objOpen W fuel s strict scan ohook phook) ?_ fun e st h => key e st _ h, fun hw => key _ _ _ ?_⟩
    · simp only [jsonObject, h1, hw, ne_eq, not_false_eq_true, ite_true]
    · simp only [jsonObject, h1, hw, ne_eq, not_false_eq_true, ite_true, Bool.false_eq_true, ite_false, pure_bind']

theorem objLoop_unique {W : JWorld σ O} {s : PStr} {strict scan ohook phook : O}
    {loop loop' : Nat → Int → List (PStr × O) → JM σ O (O × Int)} (h : ObjLoopIs W s strict scan ohook phook loop)
    (h' : ObjLoopIs W s strict scan ohook phook loop') : ∀ n e ps st, loop n e ps st = loop' n e ps st := by
  intro n
  induction n with
  | zero => intro e ps st; rw [h.1, h'.1]
  | succ n ih =>
    intro e ps st
    refine then_det (h.2 n e ps st) (h'.2 n e ps st) fun (key, e) st a b => colon_det a b fun e st a b =>
      scan_det a b fun (value, e) st a b => ?_
    simp only at a b
    generalize pyNextChar s e = x at a b
    obtain ⟨e, nc⟩ := x
    by_cases h1 : nc = some 125
    · exact objDone_det (a.1 h1) (b.1 h1)
    by_cases h2 : nc = some 44
    · refine then_det (a.2.2 h2) (b.2.2 h2) fun e' st a b => ?_
      by_cases h3 : at1 s e' = [34]
      · exact (a.1 h3).trans ((ih _ _ _).trans (b.1 h3).symm)
      by_cases h4 : at1 s e' = [125]
      · exact raises_det (a.2.1 h4) (b.2.1 h4)
      · exact raises_det (a.2.2 h3 h4) (b.2.2 h3 h4)
    · exact raises_det (a.2.1 h1 h2) (b.2.1 h1 h2)

theorem jsonObject_unique {f : {σ O : Type} → JWorld σ O → Nat → PStr → Int → (_ _ _ _ : O) → JM σ O (O × Int)}
    (h : JsonObjectIs f) (W : JWorld σ O) (fuel : Nat) (s : PStr) (e : Int) (strict scan ohook phook : O) (st : σ) :
    f W fuel s e strict scan ohook phook st = jsonObject W fuel s e strict scan ohook phook st := by
  obtain ⟨l, hl, h⟩ := h σ O W s strict scan ohook phook
  obtain ⟨l', hl', h'⟩ := jsonObject_is σ O W s strict scan ohook phook
  have hll := objLoop_unique hl hl'
  have a := h fuel e st
  have b := h' fuel e st
  by_cases h1 : at1 s e = [34]
  · exact (a.1 h1).trans ((hll _ _ _ _).trans (b.1 h1).symm)
  · have a := a.2 h1
    have b := b.2 h1
    have key : ∀ (e : Int) (st : σ) (R R' : Out σ O (O × Int)),
        ((at1 s e = [125] → ObjDone W ohook phook [] (e + 1) st R) ∧ (at1 s e = [34] → R = l fuel (e + 1) [] st) ∧
          (at1 s e ≠ [125] → at1 s e ≠ [34] →
            Raises W "Expecting property name enclosed in double quotes" s (W.int e) false st R)) →
        ((at1 s e = [125] → ObjDone W ohook phook [] (e + 1) st R') ∧ (at1 s e = [34] → R' = l' fuel (e + 1) [] st) ∧
          (at1 s e ≠ [125] → at1 s e ≠ [34] →
            Raises W "Expecting property name enclosed in double quotes" s (W.int e) false st R')) → R = R' := by
      intro e st R R' a b
      by_cases h2 : at1 s e = [125]
      · exact objDone_det (a.1 h2) (b.1 h2)
      by_cases h3 : at1 s e = [34]
      · exact (a.2.1 h3).trans ((hll _ _ _ _).trans (b.2.1 h3).symm)
      · exact raises_det (a.2.2 h2 h3) (b.2.2 h2 h3)
    cases hw : inWsSlice (at1 s e) with
    | true => exact then_det (a.1 hw) (b.1 hw) fun e st a b => key e st _ _ a b
    | false => exact key e st _ _ (a.2 hw) (b.2 hw)

/-! ### `JSONDecoder` -/

/-- `f` is `JSONDecoder.raw_decode`: `self.scan_once(s, idx)` unpacked into two objects, which are returned as they are;
`idx` left out is 0. A `StopIteration` on the way, with any value, becomes `JSONDecodeError("Expecting value", s, err.value)
from None`, or what that constructor raises; every other exception passes on. -/
def RawDecodeIs (f : {σ O : Type} → JWorld σ O → O → PStr → Option O → JM σ O (O × O)) : Prop :=
  ∀ (σ O : Type) (W : JWorld σ O) (self : O) (s : PStr) (idx : Option O) (st : σ),
    let R := f W self s idx st
    StopThen ((do
      let m ← W.getattr self "scan_once"
      let r ← W.call m [W.text s, match idx with
        | some i => i
        | none => W.int 0] []
      W.unpack2 r : JM σ O (O × O)) st) R
      (fun v st => Raises W "Expecting value" s v true st R) fun r st => R = (.ok r, st)

theorem rawDecode_is : RawDecodeIs rawDecode := by
  intro σ O W self s idx st
  refine stop_step (f := pure) (g := fun v => raiseJde W "Expecting value" s v true) ?_ (fun v s' h => raises_step ?_)
    fun _ _ h => h
  · have : ∀ m : JM σ O (O × O), m >>= pure = m := by
      intro m; funext s; rw [bind_run]; rcases m s with ⟨_ | _, _⟩ <;> rfl
    rw [this]
    cases idx <;> rfl
  · rw [h, raiseJde_bind]

theorem rawDecode_unique {f : {σ O : Type} → JWorld σ O → O → PStr → Option O → JM σ O (O × O)} (h : RawDecodeIs f)
    (W : JWorld σ O) (self : O) (s : PStr) (idx : Option O) (st : σ) : f W self s idx st = rawDecode W self s idx st :=
  stop_det (h σ O W self s idx st) (rawDecode_is σ O W self s idx st) (fun _ _ a b => raises_det a b)
    fun _ _ a b => a.trans b.symm

/-- `i` is the first position at or after `a` in `t` with no white space (space, tab, line feed, carriage return) before
it from `a` on, or the end of `t`. -/
def FirstNonWs (t : PStr) (a i : Nat) : Prop :=
  a ≤ i ∧ i ≤ t.length ∧ (∀ k, a ≤ k → k < i → ∃ c, t[k]? = some c ∧ (c = 32 ∨ c = 9 ∨ c = 10 ∨ c = 13)) ∧
  ∀ c, t[i]? = some c → ¬(c = 32 ∨ c = 9 ∨ c = 10 ∨ c = 13)

/-- `o` as the position argument of a match: an int within `Py_ssize_t`, else `OverflowError`; another object by its
`__index__`, and without one it is a `TypeError`. -/
def PosThen (W : JWorld σ O) (o : O) (st : σ) (R : Out σ O β) (k : Int → σ → Prop) : Prop :=
  let bounded (i : Int) (st : σ) : Prop :=
    (ssizeMin ≤ i → i ≤ ssizeMax → k i st) ∧ (i < ssizeMin ∨ i > ssizeMax →
      R = (.error (.py (.overflowError "Python int too large to convert to C ssize_t")), st))
  (∀ i, W.asInt o = some i → bounded i st) ∧
  (W.asInt o = none → (W.hasIndex o = true → Then (W.index o st) R bounded) ∧
    (W.hasIndex o = false →
      R = (.error (.py (.typeError s!"'{W.typeName o}' object cannot be interpreted as an integer")), st)))

/-- `f` is `JSONDecoder.decode`: `self.raw_decode(s, idx=i)` for the first `i` that is no white space; its exceptions pass
on. The end it gives is a position of `s`, one below 0 taken as 0 and one past the end as the end; `j` is the first
position from there that is no white space. When that is the end of `s` the object is returned as it is, else the
outcome is `JSONDecodeError("Extra data", s, j)`. -/
def DecodeIs (f : {σ O : Type} → JWorld σ O → O → PStr → JM σ O O) : Prop :=
  ∀ (σ O : Type) (W : JWorld σ O) (self : O) (s : PStr) (st : σ),
    let R := f W self s st
    ∃ i, FirstNonWs s 0 i ∧
    Then (W.getattr self "raw_decode" st) R fun m st =>
    Then (W.call m [W.text s] [("idx", W.int i)] st) R fun r st =>
    Then (W.unpack2 r st) R fun (obj, e) st =>
    PosThen W e st R fun e st =>
    ∃ j, FirstNonWs s (min e.toNat s.length) j ∧
      (j = s.length → R = (.ok obj, st)) ∧ (j ≠ s.length → Raises W "Extra data" s (W.int j) false st R)

theorem isWs_iff (c : Nat) : isWs c = true ↔ (c = 32 ∨ c = 9 ∨ c = 10 ∨ c = 13) := by
  simp [isWs, or_assoc]

theorem wsLen_spec (t : PStr) : wsLen t ≤ t.length ∧ (∀ k, k < wsLen t → ∃ c, t[k]? = some c ∧ isWs c = true) ∧
    ∀ c, t[wsLen t]? = some c → isWs c = false := by
  induction t with
  | nil => simp [wsLen]
  | cons a t ih =>
    by_cases ha : isWs a = true
    · simp only [wsLen, ha, ite_true]
      refine ⟨by simpa using ih.1, fun k hk => ?_, fun c hc => ih.2.2 c (by simpa using hc)⟩
      cases k with
      | zero => exact ⟨a, rfl, ha⟩
      | succ k => simpa using ih.2.1 k (by omega)
    · simp only [wsLen, ha]
      refine ⟨by simp, fun k hk => by simp at hk, fun c hc => ?_⟩
      simp at hc; subst hc; simpa using ha

theorem wsEnd_first {s : PStr} {a : Nat} (h : a ≤ s.length) : FirstNonWs s a (wsEnd s a) := by
  obtain ⟨h1, h2, h3⟩ := wsLen_spec (s.drop a)
  rw [List.length_drop] at h1
  refine ⟨by simp [wsEnd], by simp only [wsEnd]; omega, fun k hk hk' => ?_, fun c hc => ?_⟩
  · obtain ⟨c, hc, hw⟩ := h2 (k - a) (by simp only [wsEnd] at hk'; omega)
    rw [List.getElem?_drop, show a + (k - a) = k by omega] at hc
    exact ⟨c, hc, (isWs_iff c).1 hw⟩
  · intro hw
    have := h3 c (by rw [List.getElem?_drop]; exact hc)
    rw [(isWs_iff c).2 hw] at this; cases this

theorem first_unique {s : PStr} {a i j : Nat} (h : FirstNonWs s a i) (h' : FirstNonWs s a j) : i = j := by
  have key : ∀ {i j}, FirstNonWs s a i → FirstNonWs s a j → ¬ i < j := by
    intro i j h h' hlt
    obtain ⟨c, hc, hw⟩ := h'.2.2.1 i h.1 hlt
    exact h.2.2.2 c hc hw
  have := key h h'; have := key h' h; omega

theorem clampPos_eq (s : PStr) (e : Int) : clampPos s e = min e.toNat s.length := by
  unfold clampPos; split <;> omega

theorem wsEndPy_eq (s : PStr) (e : Int) : wsEndPy s e = (wsEnd s (min e.toNat s.length) : Nat) := by
  rw [wsEndPy, clampPos_eq]

theorem pos_step {W : JWorld σ O} {o : O} {f : Int → JM σ O β} {st : σ} {R : Out σ O β} {k : Int → σ → Prop}
    (hR : R = (toSsize W o >>= f) st) (h : ∀ a s', R = f a s' → k a s') : PosThen W o st R k := by
  have key : ∀ (i : Int) (st : σ),
      R = ((if i < ssizeMin ∨ i > ssizeMax then raise (.py ssizeErr) else pure i : JM σ O Int) >>= f) st →
      (ssizeMin ≤ i → i ≤ ssizeMax → k i st) ∧ (i < ssizeMin ∨ i > ssizeMax →
        R = (.error (.py (.overflowError "Python int too large to convert to C ssize_t")), st)) := by
    intro i st hR
    refine ⟨fun h1 h2 => h _ _ ?_, fun h1 => ?_⟩
    · rw [ite_eq_right (by omega)] at hR; exact hR
    · rw [ite_eq_left h1] at hR; exact hR
  simp only [toSsize] at hR
  refine ⟨fun i hi => key _ _ ?_, fun hi => ⟨fun hx => then_step ?_ key, fun hx => ?_⟩⟩
  · simp only [hi, pure_bind'] at hR; exact hR
  · simp only [hi, hx, ite_true, bind_assoc'] at hR; exact hR
  · simp only [hi, hx, Bool.false_eq_true, ite_false] at hR; exact hR

theorem pos_det {W : JWorld σ O} {o : O} {st : σ} {R R' : Out σ O β} {k k' : Int → σ → Prop}
    (h : PosThen W o st R k) (h' : PosThen W o st R' k') (hk : ∀ a s, k a s → k' a s → R = R') : R = R' := by
  have key : ∀ (i : Int) (st : σ),
      ((ssizeMin ≤ i → i ≤ ssizeMax → k i st) ∧ (i < ssizeMin ∨ i > ssizeMax →
        R = (.error (.py (.overflowError "Python int too large to convert to C ssize_t")), st))) →
      ((ssizeMin ≤ i → i ≤ ssizeMax → k' i st) ∧ (i < ssizeMin ∨ i > ssizeMax →
        R' = (.error (.py (.overflowError "Python int too large to convert to C ssize_t")), st))) → R = R' := by
    intro i st a b
    by_cases hb : i < ssizeMin ∨ i > ssizeMax
    · rw [a.2 hb, b.2 hb]
    · exact hk _ _ (a.1 (by omega) (by omega)) (b.1 (by omega) (by omega))
  cases hi : W.asInt o with
  | some i => exact key _ _ (h.1 i hi) (h'.1 i hi)
  | none =>
    cases hx : W.hasIndex o with
    | true => exact then_det ((h.2 hi).1 hx) ((h'.2 hi).1 hx) key
    | false => rw [(h.2 hi).2 hx, (h'.2 hi).2 hx]

theorem decode_eq (W : JWorld σ O) (self : O) (s : PStr) : decode W self s =
    W.getattr self "raw_decode" >>= fun m => W.call m [W.text s] [("idx", W.int (wsEnd s 0 : Nat))] >>= fun r =>
      W.unpack2 r >>= fun x => toSsize W x.2 >>= fun i =>
      if ((wsEnd s (min i.toNat s.length) : Nat) : Int) ≠ s.length then
        raiseJde W "Extra data" s (W.int (wsEnd s (min i.toNat s.length) : Nat)) false
      else pure x.1 := by
  have h0 : wsEndPy s 0 = (wsEnd s 0 : Nat) := by rw [wsEndPy_eq]; simp
  simp only [decode, h0, wsEndPy_eq]

theorem decode_is : DecodeIs decode := by
  intro σ O W self s st
  refine ⟨wsEnd s 0, wsEnd_first (Nat.zero_le _), then_step (congrFun (decode_eq W self s) st) fun m st h =>
    then_step h fun r st h => then_step h ?_⟩
  rintro ⟨obj, e⟩ st h
  refine pos_step h fun e st h =>
    ⟨wsEnd s (min e.toNat s.length), wsEnd_first (Nat.min_le_right _ _), fun hj => ?_, fun hj => ?_⟩
  · simp only [hj, ne_eq, not_true_eq_false, ite_false] at h; exact h
  · have : ¬ ((wsEnd s (min e.toNat s.length) : Nat) : Int) = s.length := by omega
    simp only [this, ne_eq, not_false_eq_true, ite_true] at h; exact raises_step h

theorem decode_unique {f : {σ O : Type} → JWorld σ O → O → PStr → JM σ O O} (h : DecodeIs f) (W : JWorld σ O) (self : O)
    (s : PStr) (st : σ) : f W self s st = decode W self s st := by
  obtain ⟨i, hi, a⟩ := h σ O W self s st
  obtain ⟨i', hi', b⟩ := decode_is σ O W self s st
  obtain rfl := first_unique hi hi'
  refine then_det a b fun _ _ a b => then_det a b fun _ _ a b => then_det a b fun (obj, e) st a b =>
    pos_det a b fun e st a b => ?_
  obtain ⟨j, hj, a⟩ := a
  obtain ⟨j', hj', b⟩ := b
  obtain rfl := first_unique hj hj'
  by_cases h1 : j = s.length
  · exact (a.1 h1).trans (b.1 h1).symm
  · exact raises_det (a.2 h1) (b.2 h1)

/-- `arg or dflt`: `bool(arg)` runs once, and `arg` itself is the result when it is true. -/
def OrThen (W : JWorld σ O) (arg dflt : O) (st : σ) (R : Out σ O β) (k : O → σ → Prop) : Prop :=
  Then (W.truth arg st) R fun b st => (b = true → k arg st) ∧ (b = false → k dflt st)

/-- `f` is `JSONDecoder.__init__` after its arguments are bound: the thirteen stores in this order, with the objects given
or the defaults; `strict` and the three hooks are stored as given, without a truth test, and `parse_float`, `parse_int`
and `parse_constant` when `bool()` of them is true. The last store is what `scanner.make_scanner(self)` returns, called
when the other twelve are done; the first exception is the outcome. -/
def DecoderInitIs (f : {σ O : Type} → JWorld σ O → O → InitArgs O → JM σ O O) : Prop :=
  ∀ (σ O : Type) (W : JWorld σ O) (self : O) (a : InitArgs O) (st : σ),
    let R := f W self a st
    Then (W.setattr self "object_hook" (a.objectHook.getD W.none) st) R fun _ st =>
    OrThen W (a.parseFloat.getD W.none) (W.glob "float") st R fun v st =>
    Then (W.setattr self "parse_float" v st) R fun _ st =>
    OrThen W (a.parseInt.getD W.none) (W.glob "int") st R fun v st =>
    Then (W.setattr self "parse_int" v st) R fun _ st =>
    OrThen W (a.parseConstant.getD W.none) (W.glob "_CONSTANTS.__getitem__") st R fun v st =>
    Then (W.setattr self "parse_constant" v st) R fun _ st =>
    Then (W.setattr self "strict" (a.strict.getD (W.glob "True")) st) R fun _ st =>
    Then (W.setattr self "object_pairs_hook" (a.objectPairsHook.getD W.none) st) R fun _ st =>
    Then (W.setattr self "array_hook" (a.arrayHook.getD W.none) st) R fun _ st =>
    Then (W.setattr self "parse_object" (W.glob "JSONObject") st) R fun _ st =>
    Then (W.setattr self "parse_array" (W.glob "JSONArray") st) R fun _ st =>
    Then (W.setattr self "parse_string" (W.glob "scanstring") st) R fun _ st =>
    Then (W.setattr self "memo" (W.newDict st).1 (W.newDict st).2) R fun _ st =>
    Then (W.call (W.glob "scanner.make_scanner") [self] [] st) R fun sc st =>
    Then (W.setattr self "scan_once" sc st) R fun _ st => R = (.ok W.none, st)

theorem or_step {W : JWorld σ O} {arg dflt : O} {f : O → JM σ O β} {st : σ} {R : Out σ O β} {k : O → σ → Prop}
    (hR : R = (orElse W arg dflt >>= f) st) (h : ∀ a s', R = f a s' → k a s') : OrThen W arg dflt st R k := by
  simp only [orElse, bind_assoc', pure_bind'] at hR
  refine then_step hR fun b st hR => ⟨fun hb => h _ _ ?_, fun hb => h _ _ ?_⟩ <;>
    simpa only [hb, ite_true, Bool.false_eq_true, ite_false] using hR

theorem or_det {W : JWorld σ O} {arg dflt : O} {st : σ} {R R' : Out σ O β} {k k' : O → σ → Prop}
    (h : OrThen W arg dflt st R k) (h' : OrThen W arg dflt st R' k') (hk : ∀ a s, k a s → k' a s → R = R') : R = R' := by
  refine then_det h h' fun b st a a' => ?_
  cases b with
  | true => exact hk _ _ (a.1 rfl) (a'.1 rfl)
  | false => exact hk _ _ (a.2 rfl) (a'.2 rfl)

theorem decoderInit_is : DecoderInitIs decoderInit := by
  intro σ O W self a st
  exact then_step rfl fun _ st h => or_step h fun v st h => then_step h fun _ st h => or_step h fun v st h =>
    then_step h fun _ st h => or_step h fun v st h => then_step h fun _ st h => then_step h fun _ st h =>
    then_step h fun _ st h => then_step h fun _ st h => then_step h fun _ st h => then_step h fun _ st h =>
    then_step h fun _ st h => then_step h fun _ st h => then_step h fun sc st h => then_step h fun _ st h => h

theorem decoderInit_unique {f : {σ O : Type} → JWorld σ O → O → InitArgs O → JM σ O O} (h : DecoderInitIs f)
    (W : JWorld σ O) (self : O) (a : InitArgs O) (st : σ) : f W self a st = decoderInit W self a st :=
  then_det (h σ O W self a st) (decoderInit_is σ O W self a st) fun _ _ a b => or_det a b fun _ _ a b =>
    then_det a b fun _ _ a b => or_det a b fun _ _ a b => then_det a b fun _ _ a b => or_det a b fun _ _ a b =>
    then_det a b fun _ _ a b => then_det a b fun _ _ a b => then_det a b fun _ _ a b => then_det a b fun _ _ a b =>
    then_det a b fun _ _ a b => then_det a b fun _ _ a b => then_det a b fun _ _ a b => then_det a b fun _ _ a b =>
    then_det a b fun _ _ a b => then_det a b fun _ _ a b => a.trans b.symm

end

end PyLean.JsonMod.DecObj
