import PyLean.TextLibs.CsvObj

/-!
What the bodies of `CsvObj.lean` do, on every path and in every world.

A statement `XIs f` follows the outcome `R` of `f` from step to step: `Then (step) R fun a s => ...` says that an exception
of the step is `R`, with the state the step left, and that after a value `a` the rest holds. No step is assumed to
succeed, to be free of effects, or to give the same answer twice. `x_unique` says that the mirror is the only function that
satisfies the statement.
-/

namespace PyLean.TextLibs.Csv.Obj

open PyLean
open PyLean.CoreLibs.Functools.Eff (EM raise tryE bind_run pure_run raise_run ite_run tryE_run Then Stops then_run)

section
variable {σ O α β γ : Type}

/-- The next step is `r`, inside a `try` that catches `StopIteration`: after a value `k` holds, after a `StopIteration` `kstop`,
and any other exception is the outcome. -/
def TryThen (W : CWorld σ O) (r : Py α × σ) (R : Py β × σ) (kstop : σ → Prop) (k : α → σ → Prop) : Prop :=
  (∀ a s, r = (.ok a, s) → k a s) ∧
  (∀ e s, r = (.error e, s) → (W.isStop e = true → kstop s) ∧ (W.isStop e = false → R = (.error e, s)))

/-! ### Running and comparing steps -/

theorem then_det {m : Py α × σ} {R R' : Py β × σ} {k k' : α → σ → Prop} (h : Then m R k) (h' : Then m R' k')
    (hk : ∀ a s, k a s → k' a s → R = R') : R = R' := by
  rcases hm : m with ⟨e | a, s⟩
  · rw [h.1 e s hm, h'.1 e s hm]
  · exact hk a s (h.2 a s hm) (h'.2 a s hm)

theorem try_det {W : CWorld σ O} {m : Py α × σ} {R R' : Py β × σ} {ks ks' : σ → Prop} {k k' : α → σ → Prop}
    (h : TryThen W m R ks k) (h' : TryThen W m R' ks' k') (hs : ∀ s, ks s → ks' s → R = R')
    (hk : ∀ a s, k a s → k' a s → R = R') : R = R' := by
  rcases hm : m with ⟨e | a, s⟩
  · cases he : W.isStop e
    · rw [(h.2 e s hm).2 he, (h'.2 e s hm).2 he]
    · exact hs s ((h.2 e s hm).1 he) ((h'.2 e s hm).1 he)
  · exact hk a s (h.1 a s hm) (h'.1 a s hm)

theorem then_step {m : EM σ α} {f : α → EM σ β} {s : σ} {R : Py β × σ} {k : α → σ → Prop} (hR : R = (m >>= f) s)
    (h : ∀ a s', R = f a s' → k a s') : Then (m s) R k := then_run hR fun a s' _ => h a s'

/-- `try: x = next(it) except StopIteration: <none>`. -/
theorem next_step {W : CWorld σ O} {it : O} {f : Option O → EM σ β} {s : σ} {R : Py β × σ} {ks : σ → Prop} {k : O → σ → Prop}
    (hR : R = (tryE (do let x ← W.next it; pure (some x)) W.isStop (pure none) >>= f) s)
    (hs : ∀ s', R = f none s' → ks s') (h : ∀ a s', R = f (some a) s' → k a s') : TryThen W (W.next it s) R ks k := by
  subst hR
  refine ⟨fun a s' ha => h a s' ?_, fun e s' he => ⟨fun hi => hs s' ?_, fun hi => ?_⟩⟩ <;>
    simp only [bind_run, tryE_run, pure_run, *, if_true, if_false, Bool.false_eq_true]

/-! ### `Dialect.__init__` -/

/-- `f(self)`: with `self.__class__ != Dialect` true, `self._valid = True` is stored first, and stays when the rest raises;
otherwise nothing is stored. Then `self._validate()` is called, the method of a subclass if it has one; its exception is the
outcome and its result is dropped. -/
def DialectInitIs (f : {σ O : Type} → CWorld σ O → O → EM σ O) : Prop :=
  ∀ (σ O : Type) (W : CWorld σ O) (self : O) (s : σ),
    let R := f W self s
    let validate (s : σ) : Prop :=
      Then (W.getattr self "_validate" s) R fun m s => Then (W.call m [] [] s) R fun _ s => R = (.ok W.none, s)
    Then (W.getattr self "__class__" s) R fun c s =>
    Then (W.ne c (W.glob "Dialect") s) R fun t s =>
    Then (W.truth t s) R fun b s =>
      (b = true → Then (W.setattr self "_valid" (W.bool true) s) R fun _ s => validate s) ∧ (b = false → validate s)

theorem dialectInit_is : DialectInitIs dialectInit := by
  intro σ O W self s
  refine then_step rfl fun c s h => then_step h fun t s h => then_step h fun b s h => ⟨fun hb => ?_, fun hb => ?_⟩ <;> subst hb
  · exact then_step h fun _ s h => then_step h fun m s h => then_step h fun _ s h => h
  · exact then_step h fun m s h => then_step h fun _ s h => h

theorem dialectInit_unique {f : {σ O : Type} → CWorld σ O → O → EM σ O} (h : DialectInitIs f) (W : CWorld σ O) (self : O)
    (s : σ) : f W self s = dialectInit W self s := by
  refine then_det (h σ O W self s) (dialectInit_is σ O W self s) fun _ _ a b => then_det a b fun _ _ a b =>
    then_det a b fun t _ a b => ?_
  cases t
  · exact then_det (a.2 rfl) (b.2 rfl) fun _ _ a b => then_det a b fun _ _ a b => a.trans b.symm
  · exact then_det (a.1 rfl) (b.1 rfl) fun _ _ a b => then_det a b fun _ _ a b => then_det a b fun _ _ a b => a.trans b.symm

/-! ### The constructors -/

/-- The next step makes a list of an iterator: `None` stays, without a call of `iter`; otherwise `iter(names)` runs, and when
it gives `names` itself, `list(names)` is what the rest `k` gets, and else `names`, the same object. -/
def ListThen (W : CWorld σ O) (names : O) (s : σ) (R : Py β × σ) (k : O → σ → Prop) : Prop :=
  (W.same names W.none = true → k names s) ∧
  (W.same names W.none = false → Then (W.iter names s) R fun it s =>
    (W.same it names = true → Then (W.call (W.glob "list") [names] [] s) R k) ∧ (W.same it names = false → k names s))

theorem list_step {W : CWorld σ O} {names : O} {f : O → EM σ β} {s : σ} {R : Py β × σ} {k : O → σ → Prop}
    (hR : R = (listIfIterator W names >>= f) s) (h : ∀ a s', R = f a s' → k a s') : ListThen W names s R k := by
  refine ⟨fun hn => h names s ?_, fun hn => ?_⟩
  · rw [hR]; simp only [listIfIterator, hn, if_true, bind_run, pure_run]
  · refine then_step (f := fun it => if W.same it names then W.call (W.glob "list") [names] [] >>= f else f names) ?_
      fun it s h' => ⟨fun hi => ?_, fun hi => h names s ?_⟩
    · rw [hR]; simp only [listIfIterator, hn, Bool.false_eq_true, if_false, bind_run]
      rcases W.iter names s with ⟨_ | it, s1⟩
      · rfl
      · cases hi : W.same it names <;> simp only [hi, if_true, if_false, Bool.false_eq_true, pure_run, bind_run]
    · rw [if_pos hi] at h'; exact then_step h' h
    · rw [if_neg (by simp [hi])] at h'; exact h'

theorem list_det {W : CWorld σ O} {names : O} {s : σ} {R R' : Py β × σ} {k k' : O → σ → Prop} (h : ListThen W names s R k)
    (h' : ListThen W names s R' k') (hk : ∀ a s, k a s → k' a s → R = R') : R = R' := by
  cases hn : W.same names W.none
  · refine then_det (h.2 hn) (h'.2 hn) fun it s a b => ?_
    cases hi : W.same it names
    · exact hk _ _ (a.2 hi) (b.2 hi)
    · exact then_det (a.1 hi) (b.1 hi) hk
  · exact hk _ _ (h.1 hn) (h'.1 hn)

/-- `f` is `DictReader.__init__`: the field names, an iterator turned into a list and any other object kept as it is, `restkey`
and `restval` are stored, then `reader(f, dialect, *args, **kwds)` is called, and the reader, the dialect and `line_num = 0` are
stored, in that order. The first exception is the outcome, and what was stored before it stays. Left out, `fieldnames`,
`restkey` and `restval` are `None` and `dialect` is `'excel'`. -/
def ReaderInitIs (f : {σ O : Type} → CWorld σ O → O → O → (_ _ _ _ : Option O) → List O → List (String × O) → EM σ O) : Prop :=
  ∀ (σ O : Type) (W : CWorld σ O) (self file : O) (fieldnames restkey restval dialect : Option O) (args : List O)
    (kwds : List (String × O)) (s : σ),
    let R := f W self file fieldnames restkey restval dialect args kwds s
    ListThen W (fieldnames.getD W.none) s R fun names s =>
    Then (W.setattr self "_fieldnames" names s) R fun _ s =>
    Then (W.setattr self "restkey" (restkey.getD W.none) s) R fun _ s =>
    Then (W.setattr self "restval" (restval.getD W.none) s) R fun _ s =>
    Then (W.call (W.glob "reader") (file :: dialect.getD (W.str "excel") :: args) kwds s) R fun r s =>
    Then (W.setattr self "reader" r s) R fun _ s =>
    Then (W.setattr self "dialect" (dialect.getD (W.str "excel")) s) R fun _ s =>
    Then (W.setattr self "line_num" (W.int 0) s) R fun _ s => R = (.ok W.none, s)

theorem readerInit_is : ReaderInitIs readerInit := by
  intro σ O W self file n k v d args kwds s
  exact list_step rfl fun _ _ h => then_step h fun _ _ h => then_step h fun _ _ h => then_step h fun _ _ h =>
    then_step h fun _ _ h => then_step h fun _ _ h => then_step h fun _ _ h => then_step h fun _ _ h => h

theorem readerInit_unique
    {f : {σ O : Type} → CWorld σ O → O → O → (_ _ _ _ : Option O) → List O → List (String × O) → EM σ O} (h : ReaderInitIs f)
    (W : CWorld σ O) (self file : O) (n k v d : Option O) (args : List O) (kwds : List (String × O)) (s : σ) :
    f W self file n k v d args kwds s = readerInit W self file n k v d args kwds s :=
  list_det (h σ O W self file n k v d args kwds s) (readerInit_is σ O W self file n k v d args kwds s) fun _ _ a b =>
    then_det a b fun _ _ a b => then_det a b fun _ _ a b => then_det a b fun _ _ a b => then_det a b fun _ _ a b =>
    then_det a b fun _ _ a b => then_det a b fun _ _ a b => then_det a b fun _ _ a b => a.trans b.symm

/-- `f` is `DictWriter.__init__`: the field names, an iterator turned into a list, and `restval` are stored; then
`extrasaction.lower()` is called, and unless its result is `'raise'` or `'ignore'` the outcome is a `ValueError` with that
result in the text and no writer is made; then it is stored, `writer(f, dialect, *args, **kwds)` is called and stored. The
first exception is the outcome, and what was stored before it stays. Left out, `restval` is `''`, `extrasaction` is `'raise'`
and `dialect` is `'excel'`. -/
def WriterInitIs (f : {σ O : Type} → CWorld σ O → O → O → O → (_ _ _ : Option O) → List O → List (String × O) → EM σ O) : Prop :=
  ∀ (σ O : Type) (W : CWorld σ O) (self file fieldnames : O) (restval extrasaction dialect : Option O) (args : List O)
    (kwds : List (String × O)) (s : σ),
    let R := f W self file fieldnames restval extrasaction dialect args kwds s
    ListThen W fieldnames s R fun names s =>
    Then (W.setattr self "fieldnames" names s) R fun _ s =>
    Then (W.setattr self "restval" (restval.getD (W.str "")) s) R fun _ s =>
    Then (W.getattr (extrasaction.getD (W.str "raise")) "lower" s) R fun m s =>
    Then (W.call m [] [] s) R fun action s =>
    Then (W.inTuple action [W.str "raise", W.str "ignore"] s) R fun ok s =>
      (ok = false → Then (W.percent "extrasaction (%s) must be 'raise' or 'ignore'" action s) R fun msg s =>
        R = (.error (.valueError msg), s)) ∧
      (ok = true →
        Then (W.setattr self "extrasaction" action s) R fun _ s =>
        Then (W.call (W.glob "writer") (file :: dialect.getD (W.str "excel") :: args) kwds s) R fun w s =>
        Then (W.setattr self "writer" w s) R fun _ s => R = (.ok W.none, s))

theorem writerInit_is : WriterInitIs writerInit := by
  intro σ O W self file n v x d args kwds s
  refine list_step rfl fun _ _ h => then_step h fun _ _ h => then_step h fun _ _ h => then_step h fun _ _ h =>
    then_step h fun _ _ h => then_step h fun ok _ h => ⟨fun hb => ?_, fun hb => ?_⟩ <;> subst hb
  · exact then_step h fun _ _ h => h
  · exact then_step h fun _ _ h => then_step h fun _ _ h => then_step h fun _ _ h => h

theorem writerInit_unique
    {f : {σ O : Type} → CWorld σ O → O → O → O → (_ _ _ : Option O) → List O → List (String × O) → EM σ O} (h : WriterInitIs f)
    (W : CWorld σ O) (self file n : O) (v x d : Option O) (args : List O) (kwds : List (String × O)) (s : σ) :
    f W self file n v x d args kwds s = writerInit W self file n v x d args kwds s := by
  refine list_det (h σ O W self file n v x d args kwds s) (writerInit_is σ O W self file n v x d args kwds s) fun _ _ a b =>
    then_det a b fun _ _ a b => then_det a b fun _ _ a b => then_det a b fun _ _ a b => then_det a b fun _ _ a b =>
    then_det a b fun ok _ a b => ?_
  cases ok
  · exact then_det (a.1 rfl) (b.1 rfl) fun _ _ a b => a.trans b.symm
  · exact then_det (a.2 rfl) (b.2 rfl) fun _ _ a b => then_det a b fun _ _ a b => then_det a b fun _ _ a b => a.trans b.symm

/-! ### `DictReader.fieldnames` -/

/-- The last steps of the getter: `self.line_num = self.reader.line_num`, and `self._fieldnames`, read again, is returned. -/
def FinishSpec (W : CWorld σ O) (self : O) (R : Py O × σ) (s : σ) : Prop :=
  Then (W.getattr self "reader" s) R fun r s => Then (W.getattr r "line_num" s) R fun l s =>
  Then (W.setattr self "line_num" l s) R fun _ s => R = W.getattr self "_fieldnames" s

/-- `f` is the getter of `fieldnames`. With `self._fieldnames` not `None` nothing is read. Otherwise the next row of the reader
is stored in it; `StopIteration` is swallowed and leaves it as it was; any other exception is the outcome, `line_num` not
updated. Then `FinishSpec`. -/
def FieldnamesIs (f : {σ O : Type} → CWorld σ O → O → EM σ O) : Prop :=
  ∀ (σ O : Type) (W : CWorld σ O) (self : O) (s : σ),
    let R := f W self s
    Then (W.getattr self "_fieldnames" s) R fun n s =>
      (W.same n W.none = false → FinishSpec W self R s) ∧
      (W.same n W.none = true →
        TryThen W (W.getattr self "reader" s) R (FinishSpec W self R) fun r s =>
        TryThen W (W.next r s) R (FinishSpec W self R) fun row s =>
        TryThen W (W.setattr self "_fieldnames" row s) R (FinishSpec W self R) fun _ s => FinishSpec W self R s)

theorem try3 {W : CWorld σ O} {a : Type} {b : Type} {m1 : EM σ a} {m2 : a → EM σ b} {m3 : b → EM σ Unit} {g : EM σ β} {s : σ}
    {R : Py β × σ} {k : σ → Prop}
    (hR : R = (tryE (do let x ← m1; let y ← m2 x; m3 y) W.isStop (pure ()) >>= fun _ => g) s)
    (h : ∀ s', R = g s' → k s') :
    TryThen W (m1 s) R k fun x s => TryThen W (m2 x s) R k fun y s => TryThen W (m3 y s) R k fun _ s => k s := by
  subst hR
  refine ⟨fun x s1 h1 => ⟨fun y s2 h2 => ⟨fun _ s3 h3 => h s3 ?_, fun e s3 h3 => ⟨fun he => h s3 ?_, fun he => ?_⟩⟩,
    fun e s2 h2 => ⟨fun he => h s2 ?_, fun he => ?_⟩⟩, fun e s1 h1 => ⟨fun he => h s1 ?_, fun he => ?_⟩⟩ <;>
    simp only [bind_run, tryE_run, pure_run, *, if_true, if_false, Bool.false_eq_true]

theorem finish_spec {W : CWorld σ O} {self : O} {R : Py O × σ} (s : σ) (hR : R = finishFieldnames W self s) :
    FinishSpec W self R s :=
  then_step hR fun _ _ h => then_step h fun _ _ h => then_step h fun _ _ h => h

theorem finish_det {W : CWorld σ O} {self : O} {R R' : Py O × σ} (s : σ) (a : FinishSpec W self R s)
    (b : FinishSpec W self R' s) : R = R' :=
  then_det a b fun _ _ a b => then_det a b fun _ _ a b => then_det a b fun _ _ a b => a.trans b.symm

theorem readerFieldnames_is : FieldnamesIs readerFieldnames := by
  intro σ O W self s
  refine then_step rfl fun n s1 h => ⟨fun hn => finish_spec s1 (h.trans ?_), fun hn => ?_⟩
  · simp only [hn, Bool.false_eq_true, if_false]
  · refine try3 (m1 := W.getattr self "reader") (m2 := W.next) (m3 := W.setattr self "_fieldnames")
      (g := finishFieldnames W self) (h.trans ?_) finish_spec
    simp only [hn, if_true]; rfl

theorem readerFieldnames_unique {f : {σ O : Type} → CWorld σ O → O → EM σ O} (h : FieldnamesIs f) (W : CWorld σ O) (self : O)
    (s : σ) : f W self s = readerFieldnames W self s := by
  refine then_det (h σ O W self s) (readerFieldnames_is σ O W self s) fun n s1 a b => ?_
  cases hn : W.same n W.none
  · exact finish_det _ (a.1 hn) (b.1 hn)
  · exact try_det (a.2 hn) (b.2 hn) finish_det fun _ _ a b => try_det a b finish_det fun _ _ a b =>
      try_det a b finish_det fun _ _ a b => finish_det _ a b

/-! ### `DictReader.__next__` -/

/-- The next steps are `while row == []: row = next(self.reader)`: each test compares the row with a new empty list, and only a
true result reads another row, through `self.reader` again. The rest `k` gets the first row that is not equal to `[]`. -/
def SkipThen (W : CWorld σ O) (self : O) (R : Py β × σ) (k : O → σ → Prop) : Nat → O → σ → Prop
  | 0, _, s => R = (.error .modelFuel, s)
  | fuel + 1, row, s =>
    Then (W.eq row (W.emptyList s).1 (W.emptyList s).2) R fun t s =>
    Then (W.truth t s) R fun b s =>
      (b = false → k row s) ∧
      (b = true → Then (W.getattr self "reader" s) R fun r s => Then (W.next r s) R fun row s => SkipThen W self R k fuel row s)

/-- The next steps are `for key in <it>: d[key] = self.restval`, `self.restval` read for each key. -/
def FillThen (W : CWorld σ O) (self it d : O) (R : Py β × σ) (k : σ → Prop) : Nat → σ → Prop
  | 0, s => R = (.error .modelFuel, s)
  | fuel + 1, s => TryThen W (W.next it s) R k fun key s =>
      Then (W.getattr self "restval" s) R fun v s => Then (W.setitem d key v s) R fun _ s => FillThen W self it d R k fuel s

/-- The dict `R` of the row that is not blank: `dict(zip(self.fieldnames, row))`; then, with `lf = len(self.fieldnames)` and
`lr = len(row)`, for `lf < lr` the item `self.restkey: row[lf:]` is stored, for `lf > lr` one item `key: self.restval` for each
of `self.fieldnames[lr:]`, and for equal lengths nothing. `self.fieldnames` is read each time. -/
def RowDictSpec (W : CWorld σ O) (fuel : Nat) (self row : O) (R : Py O × σ) (s : σ) : Prop :=
  Then (W.getattr self "fieldnames" s) R fun names s =>
  Then (W.call (W.glob "zip") [names, row] [] s) R fun z s =>
  Then (W.call (W.glob "dict") [z] [] s) R fun d s =>
  Then (W.getattr self "fieldnames" s) R fun names s =>
  Then (W.len names s) R fun lf s =>
  Then (W.len row s) R fun lr s =>
    (lf < lr → Then (W.sliceFrom row lf s) R fun rest s => Then (W.getattr self "restkey" s) R fun key s =>
      Then (W.setitem d key rest s) R fun _ s => R = (.ok d, s)) ∧
    (lr < lf → Then (W.getattr self "fieldnames" s) R fun names s => Then (W.sliceFrom names lr s) R fun missing s =>
      Then (W.iter missing s) R fun it s => FillThen W self it d R (fun s => R = (.ok d, s)) fuel s) ∧
    (lf = lr → R = (.ok d, s))

/-- What `R` is from the first `next(self.reader)` on: its exception, `StopIteration` for one, with `line_num` not updated;
`self.line_num = self.reader.line_num`, once, before blank rows are skipped; then the dict of the first row that is not
blank. -/
def ReadRowSpec (W : CWorld σ O) (fuel : Nat) (self : O) (R : Py O × σ) (s : σ) : Prop :=
  Then (W.getattr self "reader" s) R fun r s => Then (W.next r s) R fun row s =>
  Then (W.getattr self "reader" s) R fun r s => Then (W.getattr r "line_num" s) R fun l s =>
  Then (W.setattr self "line_num" l s) R fun _ s => SkipThen W self R (RowDictSpec W fuel self · R ·) fuel row s

/-- `f` is `DictReader.__next__`: when `self.line_num == 0`, `self.fieldnames` is read first, which may read the header, and its
exception is the outcome; then `ReadRowSpec`. -/
def ReaderNextIs (f : {σ O : Type} → CWorld σ O → Nat → O → EM σ O) : Prop :=
  ∀ (σ O : Type) (W : CWorld σ O) (fuel : Nat) (self : O) (s : σ),
    let R := f W fuel self s
    Then (W.getattr self "line_num" s) R fun l s => Then (W.eq l (W.int 0) s) R fun t s => Then (W.truth t s) R fun b s =>
      (b = true → Then (W.getattr self "fieldnames" s) R fun _ s => ReadRowSpec W fuel self R s) ∧
      (b = false → ReadRowSpec W fuel self R s)

theorem skip_step {W : CWorld σ O} {self : O} {f : O → EM σ β} {R : Py β × σ} {k : O → σ → Prop}
    (h : ∀ a s', R = f a s' → k a s') : ∀ (n : Nat) (row : O) (s : σ), R = (skipBlank W self n row >>= f) s →
    SkipThen W self R k n row s
  | 0, _, s, hR => by rw [hR]; rfl
  | n + 1, row, s, hR => by
    have hR' : R = (W.eq row (W.emptyList s).1 >>= fun t => W.truth t >>= fun b => (if b then do
        let r ← W.getattr self "reader"
        let row ← W.next r
        skipBlank W self n row
      else pure row) >>= f) (W.emptyList s).2 := by
      rw [hR]; simp only [skipBlank, bind_run, fresh_run]
      rcases W.eq row _ _ with ⟨_ | t, s1⟩
      · rfl
      dsimp only
      rcases W.truth t s1 with ⟨_ | b, s2⟩ <;> rfl
    refine then_step hR' fun t s h1 => then_step h1 fun b s h1 => ⟨fun hb => ?_, fun hb => ?_⟩ <;> subst hb
    · exact h row s h1
    · have h1 : R = (W.getattr self "reader" >>= fun r => W.next r >>= fun row => skipBlank W self n row >>= f) s := by
        rw [h1]; simp only [if_true, bind_run]
        rcases W.getattr self "reader" s with ⟨_ | r, s1⟩
        · rfl
        dsimp only
        rcases W.next r s1 with ⟨_ | b, s2⟩ <;> rfl
      exact then_step h1 fun r s h1 => then_step h1 fun row s h1 => skip_step h n row s h1

theorem fill_step {W : CWorld σ O} {self it d : O} {f : EM σ β} {R : Py β × σ} {k : σ → Prop}
    (h : ∀ s', R = f s' → k s') : ∀ (n : Nat) (s : σ), R = (fillRest W self it d n >>= fun _ => f) s →
    FillThen W self it d R k n s
  | 0, s, hR => by rw [hR]; rfl
  | n + 1, s, hR => by
    have hR' : R = (tryE (do let k ← W.next it; pure (some k)) W.isStop (pure none) >>= fun k => (match k with
        | none => pure ()
        | some key => do
          let v ← W.getattr self "restval"
          W.setitem d key v
          fillRest W self it d n) >>= fun _ => f) s := by
      rw [hR]; simp only [fillRest, bind_run]
      rcases tryE _ W.isStop (pure none) s with ⟨_ | t, s1⟩ <;> rfl
    refine next_step hR' h fun key s h1 => ?_
    have h1 : R = (W.getattr self "restval" >>= fun v => W.setitem d key v >>= fun _ => fillRest W self it d n >>= fun _ => f) s := by
      rw [h1]; simp only [bind_run]
      rcases W.getattr self "restval" s with ⟨_ | r, s1⟩
      · rfl
      dsimp only
      rcases W.setitem d key r s1 with ⟨_ | b, s2⟩ <;> rfl
    exact then_step h1 fun r s h1 => then_step h1 fun row s h1 => fill_step h n s h1

theorem rowDict_spec {W : CWorld σ O} {fuel : Nat} {self row : O} {R : Py O × σ} {s : σ} (hR : R = rowDict W fuel self row s) :
    RowDictSpec W fuel self row R s := by
  refine then_step hR fun _ _ h => then_step h fun _ _ h => then_step h fun d _ h => then_step h fun _ _ h =>
    then_step h fun lf _ h => then_step h fun lr s h => ⟨fun hl => ?_, fun hl => ?_, fun hl => ?_⟩
  · rw [if_pos hl] at h
    exact then_step h fun _ _ h => then_step h fun _ _ h => then_step h fun _ _ h => h
  · rw [if_neg (by omega), if_pos hl] at h
    exact then_step h fun _ _ h => then_step h fun _ _ h => then_step h fun _ s h => fill_step (fun _ h => h) fuel s h
  · rw [if_neg (by omega), if_neg (by omega)] at h; exact h

theorem readRow_spec {W : CWorld σ O} {fuel : Nat} {self : O} {R : Py O × σ} {s : σ} (hR : R = readRow W fuel self s) :
    ReadRowSpec W fuel self R s :=
  then_step hR fun _ _ h => then_step h fun _ _ h => then_step h fun _ _ h => then_step h fun _ _ h =>
    then_step h fun _ s h => skip_step (fun _ _ h => rowDict_spec h) fuel _ s h

theorem readerNext_is : ReaderNextIs readerNext := by
  intro σ O W fuel self s
  refine then_step rfl fun _ _ h => then_step h fun _ _ h => then_step h fun b _ h => ⟨fun hb => ?_, fun hb => ?_⟩ <;> subst hb
  · exact then_step h fun _ _ h => readRow_spec h
  · exact readRow_spec h

theorem skip_det {W : CWorld σ O} {self : O} {R R' : Py β × σ} {k k' : O → σ → Prop} (hk : ∀ a s, k a s → k' a s → R = R') :
    ∀ (n : Nat) (row : O) (s : σ), SkipThen W self R k n row s → SkipThen W self R' k' n row s → R = R'
  | 0, _, _, h, h' => h.trans h'.symm
  | n + 1, row, _, h, h' => then_det h h' fun _ _ a b => then_det a b fun t _ a b => by
    cases t
    · exact hk _ _ (a.1 rfl) (b.1 rfl)
    · exact then_det (a.2 rfl) (b.2 rfl) fun _ _ a b => then_det a b fun _ _ a b => skip_det hk n _ _ a b

theorem fill_det {W : CWorld σ O} {self it d : O} {R R' : Py β × σ} {k k' : σ → Prop} (hk : ∀ s, k s → k' s → R = R') :
    ∀ (n : Nat) (s : σ), FillThen W self it d R k n s → FillThen W self it d R' k' n s → R = R'
  | 0, _, h, h' => h.trans h'.symm
  | n + 1, _, h, h' => try_det h h' hk fun _ _ a b => then_det a b fun _ _ a b => then_det a b fun _ _ a b => fill_det hk n _ a b

theorem rowDict_det {W : CWorld σ O} {fuel : Nat} {self row : O} {R R' : Py O × σ} {s : σ} (h : RowDictSpec W fuel self row R s)
    (h' : RowDictSpec W fuel self row R' s) : R = R' := by
  refine then_det h h' fun _ _ a b => then_det a b fun _ _ a b => then_det a b fun _ _ a b => then_det a b fun _ _ a b =>
    then_det a b fun lf _ a b => then_det a b fun lr _ a b => ?_
  rcases Int.lt_trichotomy lf lr with hl | hl | hl
  · exact then_det (a.1 hl) (b.1 hl) fun _ _ a b => then_det a b fun _ _ a b => then_det a b fun _ _ a b => a.trans b.symm
  · exact (a.2.2 hl).trans (b.2.2 hl).symm
  · exact then_det (a.2.1 hl) (b.2.1 hl) fun _ _ a b => then_det a b fun _ _ a b => then_det a b fun _ _ a b =>
      fill_det (fun _ a b => a.trans b.symm) _ _ a b

theorem readRow_det {W : CWorld σ O} {fuel : Nat} {self : O} {R R' : Py O × σ} {s : σ} (h : ReadRowSpec W fuel self R s)
    (h' : ReadRowSpec W fuel self R' s) : R = R' :=
  then_det h h' fun _ _ a b => then_det a b fun _ _ a b => then_det a b fun _ _ a b => then_det a b fun _ _ a b =>
    then_det a b fun _ _ a b => skip_det (fun _ _ a b => rowDict_det a b) _ _ _ a b

theorem readerNext_unique {f : {σ O : Type} → CWorld σ O → Nat → O → EM σ O} (h : ReaderNextIs f) (W : CWorld σ O) (fuel : Nat)
    (self : O) (s : σ) : f W fuel self s = readerNext W fuel self s := by
  refine then_det (h σ O W fuel self s) (readerNext_is σ O W fuel self s) fun _ _ a b => then_det a b fun _ _ a b =>
    then_det a b fun t _ a b => ?_
  cases t
  · exact readRow_det (a.2 rfl) (b.2 rfl)
  · exact then_det (a.1 rfl) (b.1 rfl) fun _ _ a b => readRow_det a b

/-! ### `DictWriter` -/

/-- `f` is `DictWriter.writeheader`: `self.writerow(dict(zip(self.fieldnames, self.fieldnames)))`, with `self.fieldnames` read
twice, `self.writerow` looked up after the dict is made, and its result returned. -/
def WriteheaderIs (f : {σ O : Type} → CWorld σ O → O → EM σ O) : Prop :=
  ∀ (σ O : Type) (W : CWorld σ O) (self : O) (s : σ),
    let R := f W self s
    Then (W.getattr self "fieldnames" s) R fun a s => Then (W.getattr self "fieldnames" s) R fun b s =>
    Then (W.call (W.glob "zip") [a, b] [] s) R fun z s => Then (W.call (W.glob "dict") [z] [] s) R fun header s =>
    Then (W.getattr self "writerow" s) R fun m s => R = W.call m [header] [] s

theorem writeheader_is : WriteheaderIs writeheader := fun _ _ _ _ _ =>
  then_step rfl fun _ _ h => then_step h fun _ _ h => then_step h fun _ _ h => then_step h fun _ _ h => then_step h fun _ _ h => h

theorem writeheader_unique {f : {σ O : Type} → CWorld σ O → O → EM σ O} (h : WriteheaderIs f) (W : CWorld σ O) (self : O) (s : σ) :
    f W self s = writeheader W self s :=
  then_det (h σ O W self s) (writeheader_is σ O W self s) fun _ _ a b => then_det a b fun _ _ a b => then_det a b fun _ _ a b =>
    then_det a b fun _ _ a b => then_det a b fun _ _ a b => a.trans b.symm

/-- The next steps are `[repr(x) for x in <it>]`, after the texts `acc`: `repr` of each item as it comes. -/
def ReprThen (W : CWorld σ O) (it : O) (R : Py β × σ) (k : List String → σ → Prop) : Nat → List String → σ → Prop
  | 0, _, s => R = (.error .modelFuel, s)
  | fuel + 1, acc, s => TryThen W (W.next it s) R (k acc) fun x s =>
      Then (W.repr x s) R fun t s => ReprThen W it R k fuel (acc ++ [t]) s

/-- `f` is `DictWriter._dict_to_list`. When `self.extrasaction == 'raise'`, `wrong = rowdict.keys() - self.fieldnames` is
computed, and if it is true the outcome is `ValueError("dict contains fields not in fieldnames: " + ", ".join(...))` with the
`repr()` of each item of `wrong`, in the order in which it iterates. Otherwise, and with any other action without a look at
`rowdict`, `iter(self.fieldnames)` runs and the outcome is a generator over it; no value of `rowdict` has been read. The
first exception of a step is the outcome. -/
def DictToListIs (f : {σ O : Type} → CWorld σ O → Nat → O → O → EM σ O) : Prop :=
  ∀ (σ O : Type) (W : CWorld σ O) (fuel : Nat) (self rowdict : O) (s : σ),
    let R := f W fuel self rowdict s
    let gen (s : σ) : Prop := Then (W.getattr self "fieldnames" s) R fun names s => Then (W.iter names s) R fun it s =>
      R = (.ok (W.newGen self rowdict it s).1, (W.newGen self rowdict it s).2)
    Then (W.getattr self "extrasaction" s) R fun a s => Then (W.eq a (W.str "raise") s) R fun t s =>
    Then (W.truth t s) R fun b s =>
      (b = false → gen s) ∧
      (b = true →
        Then (W.getattr rowdict "keys" s) R fun m s => Then (W.call m [] [] s) R fun keys s =>
        Then (W.getattr self "fieldnames" s) R fun names s => Then (W.sub keys names s) R fun wrong s =>
        Then (W.truth wrong s) R fun any s =>
          (any = false → gen s) ∧
          (any = true → Then (W.iter wrong s) R fun it s => ReprThen W it R (fun l s =>
            R = (.error (.valueError ("dict contains fields not in fieldnames: " ++ ", ".intercalate l)), s)) fuel [] s))

/-- `f` is one `next()` of the generator of `_dict_to_list`: the next key of its iterator, whose end is its end; then
`rowdict.get`, `self.restval` and the call `get(key, restval)`, whose result is the item. An exception of any of them is the
outcome, but a `StopIteration` of the last three is a `RuntimeError`, not the end. -/
def GenStepIs (f : {σ O : Type} → CWorld σ O → O → O → O → EM σ (Option O)) : Prop :=
  ∀ (σ O : Type) (W : CWorld σ O) (self rowdict it : O) (s : σ),
    let R := f W self rowdict it s
    TryThen W (W.next it s) R (fun s => R = (.ok none, s)) fun key s0 =>
      ∃ R0 : Py O × σ, R = (match R0 with
          | (.ok x, s) => (.ok (some x), s)
          | (.error e, s) => (.error (if W.isStop e then .named "RuntimeError" "generator raised StopIteration" else e), s)) ∧
        Then (W.getattr rowdict "get" s0) R0 fun g s => Then (W.getattr self "restval" s) R0 fun v s => R0 = W.call g [key, v] [] s

theorem repr_step {W : CWorld σ O} {it : O} {f : List String → EM σ β} {R : Py β × σ} {k : List String → σ → Prop}
    (h : ∀ l s', R = f l s' → k l s') : ∀ (n : Nat) (acc : List String) (s : σ), R = (reprAll W it n acc >>= f) s →
    ReprThen W it R k n acc s
  | 0, _, s, hR => by rw [hR]; rfl
  | n + 1, acc, s, hR => by
    have hR' : R = (tryE (do let k ← W.next it; pure (some k)) W.isStop (pure none) >>= fun x => (match x with
        | none => pure acc
        | some x => do
          let t ← W.repr x
          reprAll W it n (acc ++ [t])) >>= f) s := by
      rw [hR]; simp only [reprAll, bind_run]
      rcases tryE _ W.isStop (pure none) s with ⟨_ | t, s1⟩ <;> rfl
    refine next_step hR' (h acc) fun x s h1 => ?_
    have h1 : R = (W.repr x >>= fun t => reprAll W it n (acc ++ [t]) >>= f) s := by
      rw [h1]; simp only [bind_run]
      rcases W.repr x s with ⟨_ | r, s1⟩ <;> rfl
    exact then_step h1 fun t s h1 => repr_step h n _ s h1

theorem repr_det {W : CWorld σ O} {it : O} {R R' : Py β × σ} {k k' : List String → σ → Prop}
    (hk : ∀ l s, k l s → k' l s → R = R') : ∀ (n : Nat) (acc : List String) (s : σ), ReprThen W it R k n acc s →
    ReprThen W it R' k' n acc s → R = R'
  | 0, _, _, h, h' => h.trans h'.symm
  | n + 1, _, _, h, h' => try_det h h' (hk _) fun _ _ a b => then_det a b fun _ _ a b => repr_det hk n _ _ a b

theorem dictToList_is : DictToListIs dictToList := by
  intro σ O W fuel self rowdict s
  have fin : ∀ s', dictToList W fuel self rowdict s = rowGen W self rowdict s' →
      Then (W.getattr self "fieldnames" s') (dictToList W fuel self rowdict s) fun names s1 => Then (W.iter names s1)
        (dictToList W fuel self rowdict s) fun it s1 =>
        dictToList W fuel self rowdict s = (.ok (W.newGen self rowdict it s1).1, (W.newGen self rowdict it s1).2) := fun s' h =>
    then_step h fun _ _ h => then_step h fun _ _ h => h
  refine then_step rfl fun _ _ h => then_step h fun _ _ h => then_step h fun b s1 h => ⟨fun hb => ?_, fun hb => ?_⟩ <;> subst hb
  · exact fin s1 h
  · refine then_step h fun _ _ h => then_step h fun _ _ h => then_step h fun _ _ h => then_step h fun _ _ h =>
      then_step h fun b s1 h => ⟨fun hb => ?_, fun hb => ?_⟩ <;> subst hb
    · exact fin s1 h
    · exact then_step h fun _ s h => repr_step (fun _ _ h => h) fuel [] s h

theorem dictToList_unique {f : {σ O : Type} → CWorld σ O → Nat → O → O → EM σ O} (h : DictToListIs f) (W : CWorld σ O)
    (fuel : Nat) (self rowdict : O) (s : σ) : f W fuel self rowdict s = dictToList W fuel self rowdict s := by
  refine then_det (h σ O W fuel self rowdict s) (dictToList_is σ O W fuel self rowdict s) fun _ _ a b => then_det a b fun _ _ a b =>
    then_det a b fun t _ a b => ?_
  cases t
  · exact then_det (a.1 rfl) (b.1 rfl) fun _ _ a b => then_det a b fun _ _ a b => a.trans b.symm
  · refine then_det (a.2 rfl) (b.2 rfl) fun _ _ a b => then_det a b fun _ _ a b => then_det a b fun _ _ a b =>
      then_det a b fun _ _ a b => then_det a b fun t _ a b => ?_
    cases t
    · exact then_det (a.1 rfl) (b.1 rfl) fun _ _ a b => then_det a b fun _ _ a b => a.trans b.symm
    · exact then_det (a.2 rfl) (b.2 rfl) fun _ _ a b => repr_det (fun _ _ a b => a.trans b.symm) _ _ _ a b

theorem genStep_is : GenStepIs genStep := by
  intro σ O W self rowdict it s
  refine next_step rfl (fun _ h => h) fun key s1 h => ?_
  refine ⟨(do
      let g ← W.getattr rowdict "get"
      let v ← W.getattr self "restval"
      W.call g [key, v] [] : EM σ O) s1, ?_, then_step rfl fun _ _ h => then_step h fun _ _ h => h⟩
  rw [h]; dsimp only
  rcases (do
      let g ← W.getattr rowdict "get"
      let v ← W.getattr self "restval"
      W.call g [key, v] [] : EM σ O) s1 with ⟨_ | _, _⟩ <;> rfl

theorem genStep_unique {f : {σ O : Type} → CWorld σ O → O → O → O → EM σ (Option O)} (h : GenStepIs f) (W : CWorld σ O)
    (self rowdict it : O) (s : σ) : f W self rowdict it s = genStep W self rowdict it s := by
  refine try_det (h σ O W self rowdict it s) (genStep_is σ O W self rowdict it s) (fun _ a b => a.trans b.symm) fun _ _ a b => ?_
  obtain ⟨R0, h1, h2⟩ := a
  obtain ⟨R0', h1', h2'⟩ := b
  have : R0 = R0' := then_det h2 h2' fun _ _ a b => then_det a b fun _ _ a b => a.trans b.symm
  subst this
  exact h1.trans h1'.symm

/-- `f` is `DictWriter.writerow`: `self.writer.writerow(self._dict_to_list(rowdict))`, the method of the writer looked up before
`_dict_to_list` runs. An exception of `_dict_to_list` is the outcome and the writer is not called; otherwise the outcome is
that of the writer, which gets the generator unread. -/
def WriterowIs (f : {σ O : Type} → CWorld σ O → O → O → EM σ O) : Prop :=
  ∀ (σ O : Type) (W : CWorld σ O) (self rowdict : O) (s : σ),
    let R := f W self rowdict s
    Then (W.getattr self "writer" s) R fun w s => Then (W.getattr w "writerow" s) R fun m s =>
    Then (W.getattr self "_dict_to_list" s) R fun f s => Then (W.call f [rowdict] [] s) R fun row s => R = W.call m [row] [] s

/-- `f` is `DictWriter.writerows`: `self.writer.writerows(map(self._dict_to_list, rowdicts))`. `map` calls `iter(rowdicts)`, whose
exception is the outcome and the writer is not called; `_dict_to_list` is not called by this body, but by the writer, one row
at a time. -/
def WriterowsIs (f : {σ O : Type} → CWorld σ O → O → O → EM σ O) : Prop :=
  ∀ (σ O : Type) (W : CWorld σ O) (self rowdicts : O) (s : σ),
    let R := f W self rowdicts s
    Then (W.getattr self "writer" s) R fun w s => Then (W.getattr w "writerows" s) R fun m s =>
    Then (W.getattr self "_dict_to_list" s) R fun f s => Then (W.call (W.glob "map") [f, rowdicts] [] s) R fun rows s =>
      R = W.call m [rows] [] s

theorem writerow_is : WriterowIs writerow := fun _ _ _ _ _ _ =>
  then_step rfl fun _ _ h => then_step h fun _ _ h => then_step h fun _ _ h => then_step h fun _ _ h => h
theorem writerows_is : WriterowsIs writerows := fun _ _ _ _ _ _ =>
  then_step rfl fun _ _ h => then_step h fun _ _ h => then_step h fun _ _ h => then_step h fun _ _ h => h

theorem writerow_unique {f : {σ O : Type} → CWorld σ O → O → O → EM σ O} (h : WriterowIs f) (W : CWorld σ O) (self d : O) (s : σ) :
    f W self d s = writerow W self d s :=
  then_det (h σ O W self d s) (writerow_is σ O W self d s) fun _ _ a b => then_det a b fun _ _ a b => then_det a b fun _ _ a b =>
    then_det a b fun _ _ a b => a.trans b.symm
theorem writerows_unique {f : {σ O : Type} → CWorld σ O → O → O → EM σ O} (h : WriterowsIs f) (W : CWorld σ O) (self d : O) (s : σ) :
    f W self d s = writerows W self d s :=
  then_det (h σ O W self d s) (writerows_is σ O W self d s) fun _ _ a b => then_det a b fun _ _ a b => then_det a b fun _ _ a b =>
    then_det a b fun _ _ a b => a.trans b.symm

/-! ### `Sniffer.sniff` -/

/-- The end of `sniff`: with a false delimiter `csv.Error("Could not determine delimiter")`; otherwise a new subclass of `Dialect`
with `_name = "sniffed"`, `lineterminator = '\r\n'` and `quoting = QUOTE_MINIMAL`, in which `doublequote`, `delimiter`, `quotechar`,
`'"'` for a false one, and `skipinitialspace` are stored. The class itself is the outcome, not an instance. -/
def SniffClassSpec (W : CWorld σ O) (quotechar doublequote delimiter skip : O) (R : Py O × σ) (s : σ) : Prop :=
  Then (W.truth delimiter s) R fun b s =>
    (b = false → R = (.error (.named "Error" "Could not determine delimiter"), s)) ∧
    (b = true → ∃ c s1, W.newClass "dialect" (W.glob "Dialect")
        [("_name", W.str "sniffed"), ("lineterminator", W.str "\r\n"), ("quoting", W.int 0)] s = (c, s1) ∧
      Then (W.setattr c "doublequote" doublequote s1) R fun _ s => Then (W.setattr c "delimiter" delimiter s) R fun _ s =>
      Then (W.truth quotechar s) R fun q s =>
      Then (W.setattr c "quotechar" (if q then quotechar else W.str "\"") s) R fun _ s =>
      Then (W.setattr c "skipinitialspace" skip s) R fun _ s => R = (.ok c, s))

/-- `f` is `Sniffer.sniff`. The sample is normalised with `replace('\r\n', '\n')` and then `replace('\r', '\n')`, called on the object
itself, so a sample without `replace` fails there. `self._guess_quote_and_delimiter(sample, delimiters)` comes first and its
result is unpacked into four; with a true delimiter it is used, and `self._guess_delimiter` is called, with the same
arguments, only for a false one, and then gives the delimiter and `skipinitialspace`, while `quotechar` and `doublequote`
stay those of the first. `delimiters` left out is `None`. -/
def SnifferIs (f : {σ O : Type} → CWorld σ O → O → O → Option O → EM σ O) : Prop :=
  ∀ (σ O : Type) (W : CWorld σ O) (self sample : O) (delimiters : Option O) (s : σ),
    let R := f W self sample delimiters s
    Then (W.getattr sample "replace" s) R fun m s => Then (W.call m [W.str "\r\n", W.str "\n"] [] s) R fun s1 s =>
    Then (W.getattr s1 "replace" s) R fun m s => Then (W.call m [W.str "\r", W.str "\n"] [] s) R fun data s =>
    Then (W.getattr self "_guess_quote_and_delimiter" s) R fun f s =>
    Then (W.call f [data, delimiters.getD W.none] [] s) R fun r s =>
    Then (W.unpack4 r s) R fun (quotechar, doublequote, delimiter, skip) s =>
    Then (W.truth delimiter s) R fun b s =>
      (b = true → SniffClassSpec W quotechar doublequote delimiter skip R s) ∧
      (b = false → Then (W.getattr self "_guess_delimiter" s) R fun f s =>
        Then (W.call f [data, delimiters.getD W.none] [] s) R fun r s =>
        Then (W.unpack2 r s) R fun (delimiter, skip) s => SniffClassSpec W quotechar doublequote delimiter skip R s)

theorem sniffClass_spec {W : CWorld σ O} {q dq d sk : O} {R : Py O × σ} {s : σ} (hR : R = sniffClass W q dq d sk s) :
    SniffClassSpec W q dq d sk R s := by
  refine then_step hR fun b s h => ⟨fun hb => ?_, fun hb => ⟨_, _, rfl, ?_⟩⟩ <;> subst hb
  · exact h
  · have h : R = _ := h
    exact then_step h fun _ _ h => then_step h fun _ _ h => then_step h fun _ _ h => then_step h fun _ _ h => then_step h fun _ _ h => h

theorem sniffClass_det {W : CWorld σ O} {q dq d sk : O} {R R' : Py O × σ} {s : σ} (h : SniffClassSpec W q dq d sk R s)
    (h' : SniffClassSpec W q dq d sk R' s) : R = R' := by
  refine then_det h h' fun t _ a b => ?_
  cases t
  · exact (a.1 rfl).trans (b.1 rfl).symm
  · obtain ⟨c, s1, h1, a⟩ := a.2 rfl
    obtain ⟨c', s1', h1', b⟩ := b.2 rfl
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (h1.symm.trans h1')
    exact then_det a b fun _ _ a b => then_det a b fun _ _ a b => then_det a b fun _ _ a b => then_det a b fun _ _ a b =>
      then_det a b fun _ _ a b => a.trans b.symm

theorem sniffer_is : SnifferIs sniffer := by
  intro σ O W self sample ds s
  refine then_step rfl fun _ _ h => then_step h fun _ _ h => then_step h fun _ _ h => then_step h fun _ _ h =>
    then_step h fun _ _ h => then_step h fun _ _ h => then_step h fun (_, _, _, _) _ h => then_step h fun b s h =>
    ⟨fun hb => ?_, fun hb => ?_⟩ <;> subst hb
  · exact sniffClass_spec h
  · exact then_step h fun _ _ h => then_step h fun _ _ h => then_step h fun (_, _) _ h => sniffClass_spec h

theorem sniffer_unique {f : {σ O : Type} → CWorld σ O → O → O → Option O → EM σ O} (h : SnifferIs f) (W : CWorld σ O)
    (self sample : O) (ds : Option O) (s : σ) : f W self sample ds s = sniffer W self sample ds s := by
  refine then_det (h σ O W self sample ds s) (sniffer_is σ O W self sample ds s) fun _ _ a b => then_det a b fun _ _ a b =>
    then_det a b fun _ _ a b => then_det a b fun _ _ a b => then_det a b fun _ _ a b => then_det a b fun _ _ a b =>
    then_det a b fun (_, _, _, _) _ a b => then_det a b fun t _ a b => ?_
  cases t
  · exact then_det (a.2 rfl) (b.2 rfl) fun _ _ a b => then_det a b fun _ _ a b => then_det a b fun (_, _) _ a b => sniffClass_det a b
  · exact sniffClass_det (a.1 rfl) (b.1 rfl)

end

end PyLean.TextLibs.Csv.Obj
