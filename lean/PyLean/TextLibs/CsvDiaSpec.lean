import PyLean.TextLibs.CsvDia

/-!
What the bodies of `CsvDia.lean` do, on every path and in every world.

A statement follows the outcome `R` of the function from step to step: `Then (step) R fun a s => ...` says that an exception of
the step is `R`, with the state the step left, and that after a value `a` the rest holds. No step is assumed to succeed, to be
free of effects, or to give the same answer twice. `x_unique` says that the mirror is the only function that satisfies the
statement.
-/

namespace PyLean.TextLibs.Csv.Dia

open PyLean
open PyLean.CoreLibs.Functools.Eff (EM raise tryE bind_run pure_run raise_run ite_run tryE_run Then Stops then_run)

section
variable {σ O α β : Type}

theorem then_det {m : Py α × σ} {R R' : Py β × σ} {k k' : α → σ → Prop} (h : Then m R k) (h' : Then m R' k')
    (hk : ∀ a s, k a s → k' a s → R = R') : R = R' := by
  rcases hm : m with ⟨e | a, s⟩
  · rw [h.1 e s hm, h'.1 e s hm]
  · exact hk a s (h.2 a s hm) (h'.2 a s hm)

theorem then_step {m : EM σ α} {f : α → EM σ β} {s : σ} {R : Py β × σ} {k : α → σ → Prop} (hR : R = (m >>= f) s)
    (h : ∀ a s', R = f a s' → k a s') : Then (m s) R k := then_run hR fun a s' _ => h a s'

theorem run_pure {a : α} {f : α → EM σ β} {s : σ} : ((pure a : EM σ α) >>= f) s = f a s := rfl
theorem run_raise {e : PyExc} {f : α → EM σ β} {s : σ} : ((raise e : EM σ α) >>= f) s = (.error e, s) := rfl

/-! ### The arguments -/

/-- The next step is `PyArg_ParseTupleAndKeywords` for at most nine objects. More than nine given is a `TypeError` that counts
them. Then a keyword for a parameter that has a positional argument is one, for the first such parameter; then the first
keyword, in the order given, that names no parameter. Otherwise `k` gets the object of each parameter by its number. -/
def ArgsThen (pos : List O) (kw : List (String × O)) (hint : String → String) (s : σ) (R : Py β × σ)
    (k : (Nat → Option O) → Prop) : Prop :=
  let names := kw.map (·.1)
  (9 < pos.length + kw.length → R = (.error (.typeError
    s!"function takes at most 9 {if pos = [] then "keyword " else ""}arguments ({pos.length + kw.length} given)"), s)) ∧
  (pos.length + kw.length ≤ 9 →
    (∀ i n, i < pos.length → dialectKws[i]? = some n → n ∈ names → (∀ j m, j < i → dialectKws[j]? = some m → m ∉ names) →
      R = (.error (.typeError s!"argument for function given by name ('{n}') and position ({i + 1})"), s)) ∧
    ((∀ i n, i < pos.length → dialectKws[i]? = some n → n ∉ names) →
      (∀ a n b, names = a ++ n :: b → (∀ m ∈ a, m ∈ dialectKws) → n ∉ dialectKws →
        R = (.error (.typeError s!"this function got an unexpected keyword argument '{n}'{hint n}"), s)) ∧
      ((∀ n ∈ names, n ∈ dialectKws) → k fun i => if i < pos.length then pos[i]? else (dialectKws[i]?).bind fun n => kw.lookup n)))

theorem lookup_mem (kw : List (String × O)) (n : String) : (kw.lookup n).isSome = true ↔ n ∈ kw.map (·.1) := by
  induction kw with
  | nil => simp
  | cons p l ih =>
    obtain ⟨m, v⟩ := p
    by_cases h : n = m
    · subst h; simp
    · have hb : (n == m) = false := by simpa using h
      simp [List.lookup, hb, h, ih]

theorem kws_nodup : dialectKws.Nodup := by decide

/-- The keywords that the loop over the parameters does not use. -/
theorem left_over (kw : List (String × O)) (hn : (kw.map (·.1)).Nodup) (n : Nat) :
    kw.length - (dialectKws.drop n).countP (fun m => (kw.lookup m).isSome) > 0 ↔ ∃ m ∈ kw.map (·.1), m ∉ dialectKws.drop n := by
  have h1 : (dialectKws.drop n).countP (fun m => (kw.lookup m).isSome)
      = ((kw.map (·.1)).filter fun m => decide (m ∈ dialectKws.drop n)).length := by
    rw [List.countP_eq_length_filter]
    refine List.Perm.length_eq ((List.perm_ext_iff_of_nodup ?_ ?_).2 fun a => ?_)
    · exact (kws_nodup.sublist (List.drop_sublist _ _)).filter _
    · exact hn.filter _
    · simp only [List.mem_filter, decide_eq_true_eq]
      rw [lookup_mem]
      exact And.comm
  have h2 : kw.length = (kw.map (·.1)).length := by simp
  rw [h1, h2]
  generalize kw.map (·.1) = l
  constructor
  · intro h
    refine Classical.byContradiction fun hc => ?_
    have : l.filter (fun m => decide (m ∈ dialectKws.drop n)) = l := by
      rw [List.filter_eq_self]
      intro a ha
      refine Classical.byContradiction fun h' => hc ⟨a, ha, by simpa using h'⟩
    rw [this] at h
    omega
  · rintro ⟨m, hm, hm'⟩
    have : (l.filter fun m => decide (m ∈ dialectKws.drop n)).length < l.length :=
      List.length_filter_lt_length_iff_exists.2 ⟨m, hm, by simpa using hm'⟩
    omega

theorem mem_take_iff (n : Nat) (m : String) : m ∈ dialectKws.take n ↔ ∃ i, i < n ∧ dialectKws[i]? = some m := by
  rw [List.mem_iff_getElem?]
  constructor
  · rintro ⟨i, h⟩
    rw [List.getElem?_take] at h
    split at h
    · exact ⟨i, ‹_›, h⟩
    · cases h
  · rintro ⟨i, h, h'⟩
    exact ⟨i, by rw [List.getElem?_take, if_pos h, h']⟩

theorem args_step {pos : List O} {kw : List (String × O)} {hint : String → String} {f : (Nat → Option O) → EM σ β} {s : σ}
    {R : Py β × σ} {k : (Nat → Option O) → Prop} (hn : (kw.map (·.1)).Nodup)
    (hR : R = (parseArgs pos kw hint >>= f) s) (h : ∀ a, R = f a s → k a) : ArgsThen pos kw hint s R k := by
  subst hR
  have hl : dialectKws.length = 9 := rfl
  refine ⟨fun hc => ?_, fun hc => ⟨fun i n hi hin hmem hfirst => ?_, fun hno => ⟨fun a n b hsplit ha hnot => ?_, fun hall => h _ ?_⟩⟩⟩
  · unfold parseArgs
    simp only [hl]
    rw [if_pos hc, run_raise]
    cases pos <;> simp <;> rfl
  · unfold parseArgs
    simp only [hl]
    have hex : ∃ m ∈ kw.map (·.1), m ∉ dialectKws.drop pos.length := by
      refine ⟨n, hmem, fun hd => ?_⟩
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hd
      rw [List.getElem?_drop] at hj
      obtain ⟨hi1, hi2⟩ := List.getElem?_eq_some_iff.1 hin
      obtain ⟨hj1, hj2⟩ := List.getElem?_eq_some_iff.1 hj
      have := kws_nodup.getElem_inj.1 (hi2.trans hj2.symm)
      omega
    rw [if_neg (by omega), if_pos ((left_over kw hn _).2 hex)]
    have hf : (dialectKws.take pos.length).zipIdx.find? (fun p => (kw.lookup p.1).isSome) = some (n, i) := by
      rw [List.find?_eq_some_iff_getElem]
      refine ⟨(lookup_mem _ _).2 hmem, i, ?_, ?_, fun j hj => ?_⟩
      · have := (List.getElem?_eq_some_iff.1 hin).1
        simp; omega
      · have := (List.getElem?_eq_some_iff.1 hin).2
        simp [this]
      · have hjl : j < dialectKws.length := by have := (List.getElem?_eq_some_iff.1 hin).1; omega
        have := hfirst j dialectKws[j] hj (List.getElem?_eq_getElem hjl)
        rw [← lookup_mem] at this
        simp only [List.getElem_zipIdx, List.getElem_take, Bool.not_eq_true']
        exact Bool.eq_false_iff.2 this
    rw [hf]
    rfl
  · unfold parseArgs
    simp only [hl]
    have hex : ∃ m ∈ kw.map (·.1), m ∉ dialectKws.drop pos.length :=
      ⟨n, by rw [hsplit]; simp, fun hd => hnot (List.mem_of_mem_drop hd)⟩
    rw [if_neg (by omega), if_pos ((left_over kw hn _).2 hex)]
    have hf : (dialectKws.take pos.length).zipIdx.find? (fun p => (kw.lookup p.1).isSome) = none := by
      rw [List.find?_eq_none]
      rintro ⟨m, i⟩ hm hs
      have hm' : m ∈ dialectKws.take pos.length := by
        have := List.mem_map_of_mem (f := Prod.fst) hm
        simpa using this
      obtain ⟨j, hj, hj'⟩ := (mem_take_iff _ _).1 hm'
      exact hno j m hj hj' ((lookup_mem _ _).1 hs)
    have hg : (kw.map (·.1)).find? (fun n => !dialectKws.contains n) = some n := by
      rw [List.find?_eq_some_iff_append]
      exact ⟨by simpa using hnot, a, b, hsplit, fun m hm => by simpa using ha m hm⟩
    rw [hf, hg]
    rfl
  · unfold parseArgs
    simp only [hl]
    have hex : ¬∃ m ∈ kw.map (·.1), m ∉ dialectKws.drop pos.length := by
      rintro ⟨m, hm, hd⟩
      have h1 := hall m hm
      rw [← List.take_append_drop pos.length dialectKws, List.mem_append] at h1
      rcases h1 with h1 | h1
      · obtain ⟨j, hj, hj'⟩ := (mem_take_iff _ _).1 h1
        exact hno j m hj hj' hm
      · exact hd h1
    rw [if_neg (by omega), if_neg fun hc => hex ((left_over kw hn _).1 hc)]
    rfl

theorem args_det {pos : List O} {kw : List (String × O)} {hint : String → String} {s : σ} {R R' : Py β × σ}
    {k k' : (Nat → Option O) → Prop} (h : ArgsThen pos kw hint s R k) (h' : ArgsThen pos kw hint s R' k')
    (hk : ∀ a, k a → k' a → R = R') : R = R' := by
  by_cases hc : pos.length + kw.length ≤ 9
  · have a := h.2 hc
    have b := h'.2 hc
    by_cases hno : ∀ i n, i < pos.length → dialectKws[i]? = some n → n ∉ kw.map (·.1)
    · by_cases hall : ∀ n ∈ kw.map (·.1), n ∈ dialectKws
      · exact hk _ ((a.2 hno).2 hall) ((b.2 hno).2 hall)
      · have : ∃ n, (kw.map (·.1)).find? (fun n => !dialectKws.contains n) = some n := by
          rw [← Option.isSome_iff_exists, List.find?_isSome]
          exact Classical.byContradiction fun hx => hall fun n hn => Classical.byContradiction fun hy =>
            hx ⟨n, hn, by simpa using hy⟩
        obtain ⟨n, hf⟩ := this
        rw [List.find?_eq_some_iff_append] at hf
        obtain ⟨h1, x, y, h2, h3⟩ := hf
        have h1 : n ∉ dialectKws := by simpa using h1
        have h3 : ∀ m ∈ x, m ∈ dialectKws := fun m hm => by simpa using h3 m hm
        rw [(a.2 hno).1 x n y h2 h3 h1, (b.2 hno).1 x n y h2 h3 h1]
    · have hex : ∃ i, ∃ n, i < pos.length ∧ dialectKws[i]? = some n ∧ n ∈ kw.map (·.1) :=
        Classical.byContradiction fun hx => hno fun i n h1 h2 h3 => hx ⟨i, n, h1, h2, h3⟩
      have hmin : ∃ i, (∃ n, i < pos.length ∧ dialectKws[i]? = some n ∧ n ∈ kw.map (·.1)) ∧
          ∀ j, j < i → ¬∃ n, j < pos.length ∧ dialectKws[j]? = some n ∧ n ∈ kw.map (·.1) := by
        obtain ⟨i, hi⟩ := hex
        induction i using Nat.strongRecOn with
        | _ i ih =>
          by_cases hj : ∃ j, j < i ∧ ∃ n, j < pos.length ∧ dialectKws[j]? = some n ∧ n ∈ kw.map (·.1)
          · obtain ⟨j, hj, hj'⟩ := hj
            exact ih j hj hj'
          · exact ⟨i, hi, fun j h1 h2 => hj ⟨j, h1, h2⟩⟩
      obtain ⟨i, ⟨n, h1, h2, h3⟩, h4⟩ := hmin
      have h4 : ∀ j m, j < i → dialectKws[j]? = some m → m ∉ kw.map (·.1) := fun j m hj hm hx =>
        h4 j hj ⟨m, by omega, hm, hx⟩
      rw [a.1 i n h1 h2 h3 h4, b.1 i n h1 h2 h3 h4]
  · rw [h.1 (by omega), h'.1 (by omega)]

/-! ### The options -/

/-- The next step fills one option from the dialect argument: an option that was given stays, and the attribute is not read;
otherwise its value is used, an `AttributeError` leaves the option absent, and any other exception is the outcome. -/
def AttrThen (W : DWorld σ O) (d : O) (v : Option O) (n : String) (s : σ) (R : Py β × σ) (k : Option O → σ → Prop) : Prop :=
  (∀ x, v = some x → k (some x) s) ∧
  (v = none →
    (∀ x s', W.getattr d n s = (.ok x, s') → k (some x) s') ∧
    (∀ e s', W.getattr d n s = (.error e, s') → (W.isAttr e = true → k none s') ∧ (W.isAttr e = false → R = (.error e, s'))))

theorem attr_step {W : DWorld σ O} {d : O} {v : Option O} {n : String} {f : Option O → EM σ β} {s : σ} {R : Py β × σ}
    {k : Option O → σ → Prop} (hR : R = (attr W d v n >>= f) s) (h : ∀ a s', R = f a s' → k a s') : AttrThen W d v n s R k := by
  subst hR
  refine ⟨fun x hx => h _ _ ?_, fun hv => ⟨fun x s' hg => h _ _ ?_, fun e s' hg => ⟨fun he => h _ _ ?_, fun he => ?_⟩⟩⟩
  · subst hx; rfl
  all_goals subst hv; simp only [attr, bind_run, tryE_run, pure_run, hg]
  all_goals simp only [he, if_true, if_false, Bool.false_eq_true]

theorem attr_det {W : DWorld σ O} {d : O} {v : Option O} {n : String} {s : σ} {R R' : Py β × σ} {k k' : Option O → σ → Prop}
    (h : AttrThen W d v n s R k) (h' : AttrThen W d v n s R' k') (hk : ∀ a s, k a s → k' a s → R = R') : R = R' := by
  cases v with
  | some x => exact hk _ _ (h.1 x rfl) (h'.1 x rfl)
  | none =>
    rcases hg : W.getattr d n s with ⟨e | x, s'⟩
    · have a := (h.2 rfl).2 e s' hg
      have b := (h'.2 rfl).2 e s' hg
      cases he : W.isAttr e
      · rw [a.2 he, b.2 he]
      · exact hk _ _ (a.1 he) (b.1 he)
    · exact hk _ _ ((h.2 rfl).1 x s' hg) ((h'.2 rfl).1 x s' hg)

/-- The next steps fill the eight options in this order; without a dialect argument nothing is read. -/
def AttrsThen (W : DWorld σ O) (dia : Option O) (o : Opts O) (s : σ) (R : Py β × σ) (k : Opts O → σ → Prop) : Prop :=
  (dia = none → k o s) ∧
  ∀ d, dia = some d →
    AttrThen W d o.delimiter "delimiter" s R fun delimiter s =>
    AttrThen W d o.doublequote "doublequote" s R fun doublequote s =>
    AttrThen W d o.escapechar "escapechar" s R fun escapechar s =>
    AttrThen W d o.lineterminator "lineterminator" s R fun lineterminator s =>
    AttrThen W d o.quotechar "quotechar" s R fun quotechar s =>
    AttrThen W d o.quoting "quoting" s R fun quoting s =>
    AttrThen W d o.skipinitialspace "skipinitialspace" s R fun skipinitialspace s =>
    AttrThen W d o.strict "strict" s R fun strict s =>
      k ⟨delimiter, doublequote, escapechar, lineterminator, quotechar, quoting, skipinitialspace, strict⟩ s

theorem bind_assoc_run (m : EM σ α) {γ : Type} (f : α → EM σ γ) (g : γ → EM σ β) (s : σ) :
    ((m >>= f) >>= g) s = (m >>= fun a => f a >>= g) s := by
  simp only [bind_run]
  rcases m s with ⟨_ | _, _⟩ <;> rfl

theorem attrs_step {W : DWorld σ O} {dia : Option O} {o : Opts O} {f : Opts O → EM σ β} {s : σ} {R : Py β × σ}
    {k : Opts O → σ → Prop} (hR : R = ((match dia with
      | none => pure o
      | some d => copyAttrs W d o) >>= f) s) (h : ∀ a s', R = f a s' → k a s') : AttrsThen W dia o s R k := by
  refine ⟨fun hd => ?_, fun d hd => ?_⟩ <;> subst hd
  · exact h _ _ hR
  · simp only [copyAttrs] at hR
    rw [bind_assoc_run] at hR
    refine attr_step hR fun _ _ h1 => ?_
    rw [bind_assoc_run] at h1
    refine attr_step h1 fun _ _ h1 => ?_
    rw [bind_assoc_run] at h1
    refine attr_step h1 fun _ _ h1 => ?_
    rw [bind_assoc_run] at h1
    refine attr_step h1 fun _ _ h1 => ?_
    rw [bind_assoc_run] at h1
    refine attr_step h1 fun _ _ h1 => ?_
    rw [bind_assoc_run] at h1
    refine attr_step h1 fun _ _ h1 => ?_
    rw [bind_assoc_run] at h1
    refine attr_step h1 fun _ _ h1 => ?_
    rw [bind_assoc_run] at h1
    exact attr_step h1 fun _ _ h1 => h _ _ h1

theorem attrs_det {W : DWorld σ O} {dia : Option O} {o : Opts O} {s : σ} {R R' : Py β × σ} {k k' : Opts O → σ → Prop}
    (h : AttrsThen W dia o s R k) (h' : AttrsThen W dia o s R' k') (hk : ∀ a s, k a s → k' a s → R = R') : R = R' := by
  cases dia with
  | none => exact hk _ _ (h.1 rfl) (h'.1 rfl)
  | some d =>
    exact attr_det (h.2 d rfl) (h'.2 d rfl) fun _ _ a b => attr_det a b fun _ _ a b => attr_det a b fun _ _ a b =>
      attr_det a b fun _ _ a b => attr_det a b fun _ _ a b => attr_det a b fun _ _ a b => attr_det a b fun _ _ a b =>
      attr_det a b fun _ _ a b => hk _ _ a b

/-! ### The conversions -/

/-- The two texts of a refused character: for an object of the type `t` that is no `str`, and for a `str` of length `n`. -/
def charType (name : String) (orNone : Bool) (t : String) : String :=
  if orNone then s!"\"{name}\" must be a unicode character or None, not {t}" else s!"\"{name}\" must be a unicode character, not {t}"
def charLen (name : String) (orNone : Bool) (n : Nat) : String :=
  if orNone then s!"\"{name}\" must be a unicode character or None, not a string of length {n}"
  else s!"\"{name}\" must be a unicode character, not a string of length {n}"

/-- One character: the default when absent, `NOT_SET` for `None` where it is allowed, the character of a `str` of length one,
and otherwise a `TypeError` with the type or the length. -/
def CharThen (W : DWorld σ O) (name : String) (orNone : Bool) (src : Option O) (dflt : Nat) (s : σ) (R : Py β × σ)
    (k : Nat → Prop) : Prop :=
  (src = none → k dflt) ∧
  ∀ o, src = some o →
    (orNone = true → W.isNone o = true → k NOT_SET) ∧
    ((orNone = true → W.isNone o = false) →
      (W.text o = none → R = (.error (.typeError (charType name orNone (W.tyName o))), s)) ∧
      (∀ c, W.text o = some [c] → k c) ∧
      (∀ l, W.text o = some l → l.length ≠ 1 →
        R = (.error (.typeError (charLen name orNone l.length)), s)))

/-- The truth value, `dflt` when absent; an exception of `__bool__` is the outcome. -/
def BoolThen (W : DWorld σ O) (src : Option O) (dflt : Bool) (s : σ) (R : Py β × σ) (k : Bool → σ → Prop) : Prop :=
  (src = none → k dflt s) ∧ ∀ o, src = some o → Then (W.truth o s) R k

/-- A `str`, `'\r\n'` when absent. -/
def StrThen (W : DWorld σ O) (src : Option O) (s : σ) (R : Py β × σ) (k : List Nat → Prop) : Prop :=
  (src = none → k [13, 10]) ∧
  ∀ o, src = some o →
    (W.text o = none → R = (.error (.typeError s!"\"lineterminator\" must be a string, not {W.tyName o}"), s)) ∧
    (∀ l, W.text o = some l → k l)

/-- An exact `int` that fits a C `int`, `QUOTE_MINIMAL` when absent. -/
def IntThen (W : DWorld σ O) (src : Option O) (s : σ) (R : Py β × σ) (k : Int → Prop) : Prop :=
  (src = none → k QUOTE_MINIMAL) ∧
  ∀ o, src = some o →
    (W.exactInt o = none → R = (.error (.typeError s!"\"quoting\" must be an integer, not {W.tyName o}"), s)) ∧
    (∀ n, W.exactInt o = some n →
      (-(2 ^ 31) ≤ n → n < 2 ^ 31 → k n) ∧
      (n < -(2 ^ 31) ∨ 2 ^ 31 ≤ n → R = (.error (.overflowError "Python int too large to convert to C int"), s)))

theorem char_step {W : DWorld σ O} {name : String} {src : Option O} {dflt : Nat} {f : Nat → EM σ β} {s : σ} {R : Py β × σ}
    {k : Nat → Prop} (hR : R = (setChar W name src dflt >>= f) s) (h : ∀ a, R = f a s → k a) :
    CharThen W name false src dflt s R k := by
  subst hR
  refine ⟨fun hs => h _ ?_, fun o hs => ⟨fun hc => by simp at hc, fun _ => ⟨fun ht => ?_, fun c ht => h _ ?_, fun l ht hl => ?_⟩⟩⟩ <;>
    subst hs
  · rfl
  · simp only [setChar, ht, run_raise]; rfl
  · simp only [setChar, ht, run_pure]
  · match l, hl with
    | [], _ => simp only [setChar, ht, run_raise]; rfl
    | [c], hl => exact absurd rfl hl
    | a :: b :: t, _ => simp only [setChar, ht, run_raise]; rfl

theorem charNone_step {W : DWorld σ O} {name : String} {src : Option O} {dflt : Nat} {f : Nat → EM σ β} {s : σ} {R : Py β × σ}
    {k : Nat → Prop} (hR : R = (setCharOrNone W name src dflt >>= f) s) (h : ∀ a, R = f a s → k a) :
    CharThen W name true src dflt s R k := by
  subst hR
  refine ⟨fun hs => h _ ?_, fun o hs => ⟨fun _ hn => h _ ?_, fun hn => ⟨fun ht => ?_, fun c ht => h _ ?_, fun l ht hl => ?_⟩⟩⟩ <;>
    subst hs
  · rfl
  · simp only [setCharOrNone, hn, if_true, run_pure]
  · simp only [setCharOrNone, hn rfl, Bool.false_eq_true, if_false, ht, run_raise]; rfl
  · simp only [setCharOrNone, hn rfl, Bool.false_eq_true, if_false, ht, run_pure]
  · match l, hl with
    | [], _ => simp only [setCharOrNone, hn rfl, Bool.false_eq_true, if_false, ht, run_raise]; rfl
    | [c], hl => exact absurd rfl hl
    | a :: b :: t, _ => simp only [setCharOrNone, hn rfl, Bool.false_eq_true, if_false, ht, run_raise]; rfl

theorem bool_step {W : DWorld σ O} {src : Option O} {dflt : Bool} {f : Bool → EM σ β} {s : σ} {R : Py β × σ}
    {k : Bool → σ → Prop} (hR : R = (setBool W src dflt >>= f) s) (h : ∀ a s', R = f a s' → k a s') :
    BoolThen W src dflt s R k := by
  refine ⟨fun hs => ?_, fun o hs => ?_⟩ <;> subst hs
  · exact h _ _ hR
  · exact then_step hR h

theorem str_step {W : DWorld σ O} {src : Option O} {f : List Nat → EM σ β} {s : σ} {R : Py β × σ}
    {k : List Nat → Prop} (hR : R = (setStr W "lineterminator" src [13, 10] >>= f) s) (h : ∀ a, R = f a s → k a) :
    StrThen W src s R k := by
  subst hR
  refine ⟨fun hs => h _ ?_, fun o hs => ⟨fun ht => ?_, fun l ht => h _ ?_⟩⟩ <;> subst hs
  · rfl
  · simp only [setStr, ht, run_raise]; rfl
  · simp only [setStr, ht, run_pure]

theorem int_step {W : DWorld σ O} {src : Option O} {f : Int → EM σ β} {s : σ} {R : Py β × σ}
    {k : Int → Prop} (hR : R = (setInt W "quoting" src QUOTE_MINIMAL >>= f) s) (h : ∀ a, R = f a s → k a) :
    IntThen W src s R k := by
  subst hR
  refine ⟨fun hs => h _ ?_, fun o hs => ⟨fun ht => ?_, fun n ht => ⟨fun h1 h2 => h _ ?_, fun hb => ?_⟩⟩⟩ <;> subst hs
  · rfl
  · simp only [setInt, ht, run_raise]; rfl
  · simp only [setInt, ht]; rw [if_neg (by omega), run_pure]
  · simp only [setInt, ht]; rw [if_pos (by omega), run_raise]

theorem char_det {W : DWorld σ O} {name : String} {b : Bool} {src : Option O} {dflt : Nat} {s : σ} {R R' : Py β × σ}
    {k k' : Nat → Prop} (h : CharThen W name b src dflt s R k) (h' : CharThen W name b src dflt s R' k')
    (hk : ∀ a, k a → k' a → R = R') : R = R' := by
  cases src with
  | none => exact hk _ (h.1 rfl) (h'.1 rfl)
  | some o =>
    by_cases hn : b = true → W.isNone o = false
    · have a := (h.2 o rfl).2 hn
      have b := (h'.2 o rfl).2 hn
      cases ht : W.text o with
      | none => rw [a.1 ht, b.1 ht]
      | some l =>
        by_cases hl : l.length = 1
        · obtain ⟨c, rfl⟩ := List.length_eq_one_iff.1 hl
          exact hk _ (a.2.1 c ht) (b.2.1 c ht)
        · rw [a.2.2 l ht hl, b.2.2 l ht hl]
    · have hb : b = true := Classical.byContradiction fun hx => hn fun hy => absurd hy hx
      have ho : W.isNone o = true := by
        cases hx : W.isNone o
        · exact absurd (fun _ => hx) hn
        · rfl
      exact hk _ ((h.2 o rfl).1 hb ho) ((h'.2 o rfl).1 hb ho)

theorem bool_det {W : DWorld σ O} {src : Option O} {dflt : Bool} {s : σ} {R R' : Py β × σ} {k k' : Bool → σ → Prop}
    (h : BoolThen W src dflt s R k) (h' : BoolThen W src dflt s R' k') (hk : ∀ a s, k a s → k' a s → R = R') : R = R' := by
  cases src with
  | none => exact hk _ _ (h.1 rfl) (h'.1 rfl)
  | some o => exact then_det (h.2 o rfl) (h'.2 o rfl) hk

theorem str_det {W : DWorld σ O} {src : Option O} {s : σ} {R R' : Py β × σ} {k k' : List Nat → Prop}
    (h : StrThen W src s R k) (h' : StrThen W src s R' k') (hk : ∀ a, k a → k' a → R = R') : R = R' := by
  cases src with
  | none => exact hk _ (h.1 rfl) (h'.1 rfl)
  | some o =>
    cases ht : W.text o with
    | none => rw [(h.2 o rfl).1 ht, (h'.2 o rfl).1 ht]
    | some l => exact hk _ ((h.2 o rfl).2 l ht) ((h'.2 o rfl).2 l ht)

theorem int_det {W : DWorld σ O} {src : Option O} {s : σ} {R R' : Py β × σ} {k k' : Int → Prop}
    (h : IntThen W src s R k) (h' : IntThen W src s R' k') (hk : ∀ a, k a → k' a → R = R') : R = R' := by
  cases src with
  | none => exact hk _ (h.1 rfl) (h'.1 rfl)
  | some o =>
    cases ht : W.exactInt o with
    | none => rw [(h.2 o rfl).1 ht, (h'.2 o rfl).1 ht]
    | some n =>
      by_cases hb : n < -(2 ^ 31) ∨ 2 ^ 31 ≤ n
      · rw [((h.2 o rfl).2 n ht).2 hb, ((h'.2 o rfl).2 n ht).2 hb]
      · exact hk _ (((h.2 o rfl).2 n ht).1 (by omega) (by omega)) (((h'.2 o rfl).2 n ht).1 (by omega) (by omega))

/-! ### The checks -/

/-- The first condition of the list that holds decides: the outcome is its exception. When none holds, `ok`. -/
def FirstOf (s : σ) (R : Py β × σ) (ok : Prop) : List (Prop × PyExc) → Prop
  | [] => ok
  | (p, e) :: l => (p → R = (.error e, s)) ∧ (¬p → FirstOf s R ok l)

/-- What is refused of the converted options, in this order. A character is `NOT_SET` when there is none; `space` is whether a
space is refused. -/
def refusals (d : Dialect) : List (Prop × PyExc) :=
  let bad (c : Nat) (space : Prop) : Prop := c = 13 ∨ c = 10 ∨ (c = 32 ∧ space)
  let same (a b : Nat) : Prop := a = b ∧ a ≠ NOT_SET
  let skip : Prop := d.skipinitialspace = true
  [(d.quoting ≠ QUOTE_NONE ∧ d.quotechar = NOT_SET, .typeError "quotechar must be set if quoting enabled"),
   (bad d.delimiter False, .valueError "bad delimiter value"),
   (d.delimiter ∈ d.lineterminator, .valueError "bad delimiter or lineterminator value"),
   (bad d.escapechar skip, .valueError "bad escapechar value"),
   (d.escapechar ∈ d.lineterminator, .valueError "bad escapechar or lineterminator value"),
   (bad d.quotechar skip, .valueError "bad quotechar value"),
   (d.quotechar ∈ d.lineterminator, .valueError "bad quotechar or lineterminator value"),
   (same d.delimiter d.escapechar, .valueError "bad delimiter or escapechar value"),
   (same d.delimiter d.quotechar, .valueError "bad delimiter or quotechar value"),
   (same d.escapechar d.quotechar, .valueError "bad escapechar or quotechar value")]

theorem first_det {s : σ} {R R' : Py β × σ} {ok ok' : Prop} (hk : ok → ok' → R = R') :
    ∀ {l : List (Prop × PyExc)}, FirstOf s R ok l → FirstOf s R' ok' l → R = R'
  | [], a, b => hk a b
  | (p, _) :: _, a, b => by
    by_cases hp : p
    · rw [a.1 hp, b.1 hp]
    · exact first_det hk (a.2 hp) (b.2 hp)

/-- One check, `dialect_check_char`. -/
theorem checkChar_run (name : String) (c : Nat) (lt : List Nat) (sp : Bool) :
    checkChar name c lt sp =
      if c = 13 ∨ c = 10 ∨ (c = 32 ∧ sp = false) then .error (.valueError s!"bad {name} value")
      else if c ∈ lt then .error (.valueError s!"bad {name} or lineterminator value") else .ok () := by
  unfold checkChar
  simp

theorem py_step {x : Py α} {g : α → Py β} {f : β → EM σ γ} {s : σ} {R : Py γ × σ} (hR : R = (liftPy (x >>= g) >>= f) s) :
    (∀ e, x = .error e → R = (.error e, s)) ∧ (∀ a, x = .ok a → R = (liftPy (g a) >>= f) s) := by
  subst hR
  exact ⟨fun e h => by subst h; rfl, fun a h => by subst h; rfl⟩

/-- The next steps are the checks of `quoting` and of `refusals`; `k` gets the settings, `quoting` replaced by `QUOTE_NONE` when
`forceNone`. -/
def ChecksThen (forceNone : Bool) (d : Dialect) (s : σ) (R : Py β × σ) (k : Dialect → Prop) : Prop :=
  let d' := if forceNone then { d with quoting := QUOTE_NONE } else d
  (¬(0 ≤ d.quoting ∧ d.quoting ≤ 5) → R = (.error (.typeError "bad \"quoting\" value"), s)) ∧
  (0 ≤ d.quoting ∧ d.quoting ≤ 5 → FirstOf s R (k d') (refusals d'))

theorem checks_step {fn : Bool} {d : Dialect} {f : Dialect → EM σ β} {s : σ} {R : Py β × σ} {k : Dialect → Prop}
    (hR : R = (liftPy (validate fn d) >>= f) s) (h : ∀ a, R = f a s → k a) : ChecksThen fn d s R k := by
  unfold validate at hR
  have h0 := py_step hR
  refine ⟨fun hq => h0.1 _ (by unfold checkQuoting; rw [if_neg hq]), fun hq => ?_⟩
  have h1 := h0.2 () (by unfold checkQuoting; rw [if_pos hq])
  clear h0 hR
  dsimp only at h1
  generalize (if fn = true then { d with quoting := QUOTE_NONE } else d) = d' at h1 ⊢
  have h2 := py_step h1
  refine ⟨fun hc => h2.1 _ (if_pos hc), fun hc => ?_⟩
  have h3 := py_step (h2.2 () (if_neg hc))
  clear h1 h2
  simp only [checkChar_run] at h3
  refine ⟨fun hc => h3.1 _ (if_pos (by simpa using hc)), fun hc1 => ⟨fun hc => h3.1 _ ?_, fun hc2 => ?_⟩⟩
  · rw [if_neg (by simpa using hc1), if_pos hc]; rfl
  have h4 := py_step (h3.2 () (by rw [if_neg (by simpa using hc1), if_neg hc2]))
  clear h3 hc1 hc2
  refine ⟨fun hc => h4.1 _ (if_pos (by simpa using hc)), fun hc1 => ⟨fun hc => h4.1 _ ?_, fun hc2 => ?_⟩⟩
  · rw [if_neg (by simpa using hc1), if_pos hc]; rfl
  have h5 := py_step (h4.2 () (by rw [if_neg (by simpa using hc1), if_neg hc2]))
  clear h4 hc1 hc2
  refine ⟨fun hc => h5.1 _ (if_pos (by simpa using hc)), fun hc1 => ⟨fun hc => h5.1 _ ?_, fun hc2 => ?_⟩⟩
  · rw [if_neg (by simpa using hc1), if_pos hc]; rfl
  have h6 := py_step (h5.2 () (by rw [if_neg (by simpa using hc1), if_neg hc2]))
  clear h5 hc1 hc2
  refine ⟨fun hc => h6.1 _ (if_pos hc), fun hc => ?_⟩
  have h7 := py_step (h6.2 () (if_neg hc))
  refine ⟨fun hc => h7.1 _ (if_pos hc), fun hc => ?_⟩
  have h8 := py_step (h7.2 () (if_neg hc))
  refine ⟨fun hc => h8.1 _ (if_pos hc), fun hc => ?_⟩
  exact h _ (h8.2 () (if_neg hc))

theorem checks_det {fn : Bool} {d : Dialect} {s : σ} {R R' : Py β × σ} {k k' : Dialect → Prop}
    (h : ChecksThen fn d s R k) (h' : ChecksThen fn d s R' k') (hk : ∀ a, k a → k' a → R = R') : R = R' := by
  by_cases hq : 0 ≤ d.quoting ∧ d.quoting ≤ 5
  · exact first_det (hk _) (h.2 hq) (h'.2 hq)
  · rw [h.1 hq, h'.1 hq]

/-! ### `dialect_new` -/

/-- What `R` is once a new instance is to be made: `tp_alloc`; the options that are absent read from the dialect argument; the
eight conversions, in this order; the checks; then the new object, with these settings and the `lineterminator` object that was
given, or a new `'\r\n'`. The first exception is the outcome. -/
def FreshSpec (W : DWorld σ O) (ty : O) (dia : Option O) (o : Opts O) (R : Py O × σ) (s : σ) : Prop :=
  Then (W.alloc ty s) R fun self s =>
  AttrsThen W dia o s R fun o s =>
  CharThen W "delimiter" false o.delimiter 44 s R fun delimiter =>
  BoolThen W o.doublequote true s R fun doublequote s =>
  CharThen W "escapechar" true o.escapechar NOT_SET s R fun escapechar =>
  StrThen W o.lineterminator s R fun lineterminator =>
  CharThen W "quotechar" true o.quotechar 34 s R fun quotechar =>
  IntThen W o.quoting s R fun quoting =>
  BoolThen W o.skipinitialspace false s R fun skipinitialspace s =>
  BoolThen W o.strict false s R fun strict s =>
  ChecksThen (noneNoQuoting W o)
    { doublequote, skipinitialspace, strict, quoting, delimiter, quotechar, escapechar, lineterminator } s R fun d =>
    R = (.ok self, W.fill self d o.lineterminator s)

theorem fresh_spec {W : DWorld σ O} {ty : O} {dia : Option O} {o : Opts O} {R : Py O × σ} (s : σ) (hR : R = fresh W ty dia o s) :
    FreshSpec W ty dia o R s := by
  refine then_step hR fun self s h => attrs_step h fun o s h => ?_
  simp only [convert] at h
  rw [bind_assoc_run] at h
  refine char_step h fun _ h => ?_
  rw [bind_assoc_run] at h
  refine bool_step h fun _ _ h => ?_
  rw [bind_assoc_run] at h
  refine charNone_step h fun _ h => ?_
  rw [bind_assoc_run] at h
  refine str_step h fun _ h => ?_
  rw [bind_assoc_run] at h
  refine charNone_step h fun _ h => ?_
  rw [bind_assoc_run] at h
  refine int_step h fun _ h => ?_
  rw [bind_assoc_run] at h
  refine bool_step h fun _ _ h => ?_
  rw [bind_assoc_run] at h
  exact bool_step h fun _ _ h => checks_step h fun _ h => h

theorem fresh_det {W : DWorld σ O} {ty : O} {dia : Option O} {o : Opts O} {R R' : Py O × σ} (s : σ)
    (a : FreshSpec W ty dia o R s) (b : FreshSpec W ty dia o R' s) : R = R' :=
  then_det a b fun _ _ a b => attrs_det a b fun _ _ a b => char_det a b fun _ a b => bool_det a b fun _ _ a b =>
    char_det a b fun _ a b => str_det a b fun _ a b => char_det a b fun _ a b => int_det a b fun _ a b =>
    bool_det a b fun _ _ a b => bool_det a b fun _ _ a b => checks_det a b fun _ a b => a.trans b.symm

/-- What `R` is once the dialect argument is the object `d`: an instance of `_csv.Dialect` is returned itself when no option is
given; otherwise `FreshSpec`. -/
def UseSpec (W : DWorld σ O) (ty : O) (o : Opts O) (R : Py O × σ) (d : O) (s : σ) : Prop :=
  (W.isDialect d = true ∧ o.absent = true → R = (.ok d, s)) ∧
  (¬(W.isDialect d = true ∧ o.absent = true) → FreshSpec W ty (some d) o R s)

theorem use_spec {W : DWorld σ O} {ty : O} {o : Opts O} {R : Py O × σ} (d : O) (s : σ)
    (hR : R = (if (W.isDialect d && o.absent) = true then pure d else fresh W ty (some d) o : EM σ O) s) : UseSpec W ty o R d s :=
  ⟨fun hc => by rw [hR, if_pos (by simp [hc])]; rfl, fun hc => fresh_spec s (by rw [hR, if_neg (by simpa using hc)])⟩

theorem use_det {W : DWorld σ O} {ty : O} {o : Opts O} {R R' : Py O × σ} (d : O) (s : σ) (a : UseSpec W ty o R d s)
    (b : UseSpec W ty o R' d s) : R = R' := by
  by_cases hc : W.isDialect d = true ∧ o.absent = true
  · rw [a.1 hc, b.1 hc]
  · exact fresh_det s (a.2 hc) (b.2 hc)

/-- `f` is `dialect_new`. The arguments are parsed first (`ArgsThen`). Without a dialect a new instance is made from the options.
A `str` as the dialect is looked up in the registry: an exception of the lookup is the outcome, and a name that is not there is
`csv.Error('unknown dialect')`, before any option is looked at. An instance of `_csv.Dialect`, given or found, is returned
itself when no option is given, and otherwise gives the options that are absent (`UseSpec`). The keyword names are the keys of a dict, so they are distinct. -/
def DialectNewIs (f : {σ O : Type} → DWorld σ O → O → List O → List (String × O) → EM σ O) : Prop :=
  ∀ (σ O : Type) (W : DWorld σ O) (ty : O) (pos : List O) (kw : List (String × O)) (s : σ), (kw.map (·.1)).Nodup →
    let R := f W ty pos kw s
    ArgsThen pos kw W.hint s R fun a =>
      let o := optsOf a
      (a 0 = none → FreshSpec W ty none o R s) ∧
      ∀ d, a 0 = some d →
        (W.text d = none → UseSpec W ty o R d s) ∧
        (∀ l, W.text d = some l → Then (W.find d s) R fun r s =>
          (r = none → R = (.error (.named "Error" "unknown dialect"), s)) ∧ (∀ d, r = some d → UseSpec W ty o R d s))

theorem dialectNew_is : DialectNewIs dialectNew := by
  intro σ O W ty pos kw s hn
  refine args_step hn rfl fun a h => ⟨fun h0 => ?_, fun d h0 => ?_⟩
  · simp only [h0] at h
    exact fresh_spec s h
  · simp only [h0] at h
    refine ⟨fun ht => use_spec d s ?_, fun l ht => ?_⟩
    · exact h.trans (by rw [ht]; rfl)
    · rw [ht] at h
      simp only [fromRegistry] at h
      rw [bind_assoc_run] at h
      refine then_step h fun r s h => ⟨fun hr => ?_, fun d hr => ?_⟩ <;> subst hr
      · exact h
      · exact use_spec d s h

theorem dialectNew_unique {f : {σ O : Type} → DWorld σ O → O → List O → List (String × O) → EM σ O} (h : DialectNewIs f)
    (W : DWorld σ O) (ty : O) (pos : List O) (kw : List (String × O)) (s : σ) (hn : (kw.map (·.1)).Nodup) :
    f W ty pos kw s = dialectNew W ty pos kw s := by
  refine args_det (h σ O W ty pos kw s hn) (dialectNew_is σ O W ty pos kw s hn) fun a x y => ?_
  cases h0 : a 0 with
  | none => exact fresh_det s (x.1 h0) (y.1 h0)
  | some d =>
    have x := x.2 d h0
    have y := y.2 d h0
    cases ht : W.text d with
    | none =>
      exact use_det d s (x.1 ht) (y.1 ht)
    | some l =>
      refine then_det (x.2 l ht) (y.2 l ht) fun r s x y => ?_
      cases r with
      | none => exact (x.1 rfl).trans (y.1 rfl).symm
      | some d =>
        exact use_det d s (x.2 d rfl) (y.2 d rfl)

/-! ### `_call_dialect` -/

/-- `f` is `_call_dialect`: `dialect_new` for `_csv.Dialect` itself with the instance, if any, as the one positional argument and
the keywords; its exception is the outcome. Then the `__init__` of the type of what it returned runs, with the same arguments,
if that type has one of its own; its exception is the outcome too. The object is returned. -/
def CallDialectIs (f : {σ O : Type} → DWorld σ O → Option O → List (String × O) → EM σ O) : Prop :=
  ∀ (σ O : Type) (W : DWorld σ O) (inst : Option O) (kw : List (String × O)) (s : σ),
    let R := f W inst kw s
    Then (dialectNew W W.base inst.toList kw s) R fun d s =>
      (W.ownInit d = false → R = (.ok d, s)) ∧
      (W.ownInit d = true → Then (W.init d inst.toList kw s) R fun _ s => R = (.ok d, s))

theorem callDialect_is : CallDialectIs callDialect := by
  intro σ O W inst kw s
  have hR : callDialect W inst kw s = typeCall W inst.toList kw s := by cases inst <;> rfl
  refine then_step (hR.trans rfl) fun d s h => ⟨fun hi => ?_, fun hi => ?_⟩
  · rw [h]; simp only [hi, Bool.false_eq_true, if_false]; rfl
  · simp only [hi, if_true] at h
    exact then_step h fun _ _ h => h

theorem callDialect_unique {f : {σ O : Type} → DWorld σ O → Option O → List (String × O) → EM σ O} (h : CallDialectIs f)
    (W : DWorld σ O) (inst : Option O) (kw : List (String × O)) (s : σ) : f W inst kw s = callDialect W inst kw s := by
  refine then_det (h σ O W inst kw s) (callDialect_is σ O W inst kw s) fun d s a b => ?_
  cases hi : W.ownInit d
  · exact (a.1 hi).trans (b.1 hi).symm
  · exact then_det (a.2 hi) (b.2 hi) fun _ _ a b => a.trans b.symm

/-- The instance given, by position or as the keyword `dialect`, and no option. -/
def OneDialect (inst : Option O) (kw : List (String × O)) (d : O) : Prop :=
  (inst = some d ∧ kw = []) ∨ (inst = none ∧ kw = [("dialect", d)])

/-- What the statement gives where a dialect is reused, for the argument by position and by the keyword `dialect` alike. An
instance of `_csv.Dialect`, and a name that the registry has one for, give that object, after its own `__init__` if it has one,
with the name among the arguments; with any option as well, `dialect_new` makes a new instance or fails. -/
def CallReuse (f : {σ O : Type} → DWorld σ O → Option O → List (String × O) → EM σ O) : Prop :=
  ∀ (σ O : Type) (W : DWorld σ O) (inst : Option O) (kw : List (String × O)) (o : O) (s : σ), OneDialect inst kw o →
    let R := f W inst kw s
    let back (d : O) (s : σ) : Prop :=
      (W.ownInit d = false → R = (.ok d, s)) ∧
      (W.ownInit d = true → Then (W.init d inst.toList kw s) R fun _ s => R = (.ok d, s))
    (W.text o = none → W.isDialect o = true → back o s) ∧
    (∀ l, W.text o = some l → Then (W.find o s) R fun r s =>
      (r = none → R = (.error (.named "Error" "unknown dialect"), s)) ∧
      (∀ d, r = some d → W.isDialect d = true → back d s))

theorem callReuse_of {f : {σ O : Type} → DWorld σ O → Option O → List (String × O) → EM σ O} (h : CallDialectIs f) : CallReuse f := by
  intro σ O W inst kw o s ho
  have hnew : dialectNew W W.base inst.toList kw s = (do
      let d ← (match W.text o with
        | some _ => fromRegistry W o
        | .none => pure o)
      if W.isDialect d && (⟨none, none, none, none, none, none, none, none⟩ : Opts O).absent then pure d
      else fresh W W.base (some d) ⟨none, none, none, none, none, none, none, none⟩ : EM σ O) s := by
    rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hc := h σ O W inst kw s
  refine ⟨fun ht hd => ?_, fun l ht => ⟨fun e s' hf => ?_, fun r s' hf => ⟨fun hr => ?_, fun d hr hd => ?_⟩⟩⟩
  · refine hc.2 o s ?_
    rw [hnew, ht]
    simp only [run_pure, hd, Opts.absent, Option.isNone_none, Bool.and_self, if_true]
    rfl
  · refine hc.1 e s' ?_
    rw [hnew, ht]
    simp only [fromRegistry, bind_run, hf]
  · subst hr
    refine hc.1 _ s' ?_
    rw [hnew, ht]
    simp only [fromRegistry, bind_run, hf, raise_run]
    rfl
  · subst hr
    refine hc.2 d s' ?_
    rw [hnew, ht]
    simp only [fromRegistry, bind_run, hf, pure_run, hd, Opts.absent, Option.isNone_none, Bool.and_self, if_true]

/-! ### `csv_register_dialect` -/

/-- `f` is `register_dialect`: no argument and more than two are `TypeError`s; a name that is no `str` is one, before the
dialect is looked at; then `_call_dialect`, whose exception is the outcome, with nothing registered; then `PyDict_SetItem` on the
registry as it is then, whose exception, from `__hash__` or `__eq__`, is the outcome; then `None`. -/
def RegisterIs (f : {σ O : Type} → DWorld σ O → List O → List (String × O) → EM σ O) : Prop :=
  ∀ (σ O : Type) (W : DWorld σ O) (args : List O) (kw : List (String × O)) (s : σ),
    let R := f W args kw s
    (args = [] → R = (.error (.typeError "register_dialect expected at least 1 argument, got 0"), s)) ∧
    (2 < args.length → R = (.error (.typeError s!"register_dialect expected at most 2 arguments, got {args.length}"), s)) ∧
    ∀ name rest, args = name :: rest → rest.length ≤ 1 →
      (W.text name = none → R = (.error (.typeError "dialect name must be a string"), s)) ∧
      (∀ l, W.text name = some l →
        Then (callDialect W rest.head? kw s) R fun d s => Then (W.store name d s) R fun _ s => R = (.ok W.none, s))

theorem register_is : RegisterIs registerDialect := by
  intro σ O W args kw s
  refine ⟨fun h => by subst h; rfl, fun h => ?_, fun name rest h hr => ?_⟩
  · match args, h with
    | a :: b :: c :: l, _ => rfl
  · subst h
    have hR : registerDialect W (name :: rest) kw s = (match W.text name with
        | none => raise (.typeError "dialect name must be a string")
        | some _ => callDialect W rest.head? kw >>= fun d => W.store name d >>= fun _ => pure W.none : EM σ O) s := by
      match rest, hr with
      | [], _ => rfl
      | [b], _ => rfl
    refine ⟨fun ht => ?_, fun l ht => ?_⟩ <;> rw [ht] at hR
    · exact hR
    · exact then_step hR fun _ _ h => then_step h fun _ _ h => h

theorem register_unique {f : {σ O : Type} → DWorld σ O → List O → List (String × O) → EM σ O} (h : RegisterIs f)
    (W : DWorld σ O) (args : List O) (kw : List (String × O)) (s : σ) : f W args kw s = registerDialect W args kw s := by
  have a := h σ O W args kw s
  have b := register_is σ O W args kw s
  match args with
  | [] => exact (a.1 rfl).trans (b.1 rfl).symm
  | name :: x :: y :: l => exact (a.2.1 (by simp)).trans (b.2.1 (by simp)).symm
  | [name] =>
    have a := a.2.2 name [] rfl (by simp)
    have b := b.2.2 name [] rfl (by simp)
    cases ht : W.text name with
    | none => exact (a.1 ht).trans (b.1 ht).symm
    | some l => exact then_det (a.2 l ht) (b.2 l ht) fun _ _ a b => then_det a b fun _ _ a b => a.trans b.symm
  | [name, x] =>
    have a := a.2.2 name [x] rfl (by simp)
    have b := b.2.2 name [x] rfl (by simp)
    cases ht : W.text name with
    | none => exact (a.1 ht).trans (b.1 ht).symm
    | some l => exact then_det (a.2 l ht) (b.2 l ht) fun _ _ a b => then_det a b fun _ _ a b => a.trans b.symm

end

end PyLean.TextLibs.Csv.Dia
