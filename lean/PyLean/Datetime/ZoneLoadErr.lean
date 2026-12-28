import PyLean.Datetime.ZoneMend

/-!
What `load_data` (Lib/zoneinfo/_common.py:32-132, CPython 3.15.2) raises for a file that is well formed up to one place: a
transition index that names no type, transitions that are cut short, no newline before the TZ line, and none after it.
-/

namespace PyLean.Datetime.Zone.Mend

open PyLean PyLean.Datetime PyLean.Datetime.Zone

/-- What stands in a file before the data that `load_data` reads, whose times have `s` bytes: the header of a version 1 file; or
the header of a later version with the block that it announces, whatever that block holds, and the second header. The six
counts are those of the last header. -/
def Lead (s : Nat) (lead : Bytes) (isut isstd leap timecnt typecnt charcnt : Nat) : Prop :=
  (∀ n ∈ [isut, isstd, leap, timecnt, typecnt, charcnt], n < 2 ^ 31) ∧
  ((s = 4 ∧ ∃ res : Bytes, res.length = 15 ∧ lead = header 0 res [isut, isstd, leap, timecnt, typecnt, charcnt]) ∨
   (s = 8 ∧ ∃ (v v2 : UInt8) (res1 res2 old : Bytes) (a b c d e g : Nat),
      (50 ≤ v.toNat ∧ v.toNat ≤ 57) ∧ (50 ≤ v2.toNat ∧ v2.toNat ≤ 57) ∧ res1.length = 15 ∧ res2.length = 15 ∧
      (∀ n ∈ [a, b, c, d, e, g], n < 2 ^ 31) ∧ old.length = d * 5 + e * 6 + g + c * 8 + b + a ∧
      lead = header v res1 [a, b, c, d, e, g] ++ (old ++ header v2 res2 [isut, isstd, leap, timecnt, typecnt, charcnt])))

/-- The errors of `load_data` that depend on the data:
* a transition index past the types is the ValueError with the largest index, whatever comes after the indices;
* fewer bytes than the transition times need is the `struct.error` of `unpack`;
* in a version 2 to 4 file, a byte other than a newline after the leap seconds and the indicators, or no byte at all, is the
  AssertionError with this byte (`assert c == b"\n", c`, so with `python -O` nothing is raised here);
* the TZ line without a newline up to the end of the file is the other ValueError. -/
def LoadErrOf (load : Bytes → Py TzifData) : Prop :=
  ∀ (s : Nat) (lead : Bytes) (isut isstd leap : Nat) (times : List Int),
    (∀ (idx : List Nat) (typecnt charcnt m : Nat) (rest : Bytes),
      Lead s lead isut isstd leap times.length typecnt charcnt → (∀ x ∈ times, Fits s x) → idx.length = times.length →
      (∀ i ∈ idx, i ≤ m) → m ∈ idx → m < 256 → typecnt ≤ m →
      let file := lead ++ (times.flatMap (enc s) ++ ((idx.map Int.ofNat).flatMap (enc 1) ++ rest))
      (file.length : Int) ≤ ssizeMax →
      load file = .error (.valueError s!"Invalid transition index found while reading TZif: {m}")) ∧
    (∀ (timecnt typecnt charcnt : Nat) (rest : Bytes), Lead s lead isut isstd leap timecnt typecnt charcnt →
      rest.length < timecnt * s → ((lead ++ rest).length : Int) ≤ ssizeMax →
      load (lead ++ rest) = .error (.named "error" s!"unpack requires a buffer of {timecnt * s} bytes")) ∧
    (∀ (idx : List Nat) (ts : List Ty) (chars skipped rest : Bytes),
      Lead s lead isut isstd leap times.length ts.length chars.length → s = 8 → Good s times idx ts chars →
      skipped.length = leap * 12 + isstd + isut →
      let file := lead ++ (block s times idx ts chars ++ (skipped ++ rest))
      (file.length : Int) ≤ ssizeMax →
      (rest.head? ≠ some 10 → load file = .error (.assertionError (bytesRepr (rest.take 1)))) ∧
      (∀ tz, rest = 10 :: tz → (∀ b ∈ tz, b ≠ 10) →
        load file = .error (.valueError "Invalid TZif file: unexpected end of file")))

def LoadErr : Prop := LoadErrOf loadData

/-! ## Proof -/

/-- `load_data` up to :58. -/
def start (bytes : Bytes) : Py (Nat × Header × BIO) := do
  let (header, f) ← headerFromFile ⟨bytes, 0⟩
  if header.version = 1 then pure (4, header, f) else do
    let skip := header.timecnt * 5 + header.typecnt * 6 + header.charcnt + header.leapcnt * 8 + header.isstdcnt + header.isutcnt
    let f ← f.seekCur skip
    let (h2, f) ← headerFromFile f
    pure (8, h2, f)

/-- `load_data` from :60 on. -/
def body : Nat × Header × BIO → Py TzifData := fun (timeSize, header, f) => do
  let (transUtc, transIdx, f) ← readTrans header.timecnt header.typecnt timeSize f
  let (types, f) ← readTypesStage header.typecnt f
  let (abbrChars, f) := f.read header.charcnt
  let abbr ← (types.map (·.2.2)).mapM (getAbbr abbrChars)
  let tzStr ← readFooter header f
  pure ⟨transIdx, transUtc, types.map (·.1), types.map (·.2.1), abbr, tzStr⟩

theorem loadData_eq (b : Bytes) : loadData b = (start b).bind body := by
  unfold loadData start
  simp only [bind, Except.bind, pure, Except.pure]
  cases headerFromFile ⟨b, 0⟩ with
  | error e => rfl
  | ok p =>
    dsimp only
    by_cases hv : p.1.version = 1
    · simp only [if_pos hv]; rfl
    · simp only [if_neg hv]
      cases p.2.seekCur _ with
      | error e => rfl
      | ok f =>
        dsimp only
        cases headerFromFile f with
        | error e => rfl
        | ok q => rfl

theorem fits6 {a b c d e g : Nat} (h : ∀ n ∈ [a, b, c, d, e, g], n < 2 ^ 31) :
    ∀ x ∈ ([a, b, c, d, e, g] : List Int), Fits 4 x := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h ⊢
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := h
  exact ⟨fits4 _ n1, fits4 _ n2, fits4 _ n3, fits4 _ n4, fits4 _ n5, fits4 _ n6⟩

theorem start_lead {s : Nat} {lead : Bytes} {isut isstd leap timecnt typecnt charcnt : Nat}
    (h : Lead s lead isut isstd leap timecnt typecnt charcnt) (r : Bytes) (hz : ((lead ++ r).length : Int) ≤ ssizeMax) :
    ∃ v f, start (lead ++ r) = .ok (s, ⟨v, isut, isstd, leap, timecnt, typecnt, charcnt⟩, f) ∧ At f r ∧ (s = 8 → v ≥ 2) := by
  obtain ⟨hn, h⟩ := h
  rcases h with ⟨rfl, res, hr, rfl⟩ | ⟨rfl, v, v2, res1, res2, old, a, b, c, d, e, g, hv, hv2, h1, h2, h3, h4, rfl⟩
  · obtain ⟨f1, e1, a1⟩ := headerRead_proven.1 ⟨_, 0⟩ 0 res r isut isstd leap timecnt typecnt charcnt hr
      (fits6 hn) (.inl rfl) ⟨rfl, Nat.zero_le _, hz⟩
    refine ⟨1, f1, ?_, a1, by omega⟩
    unfold start
    simp only [e1, bind, Except.bind, pure, Except.pure, if_true]
  · have hz' := hz
    simp only [List.append_assoc] at hz' ⊢
    obtain ⟨f1, e1, a1⟩ := headerRead_proven.1 ⟨_, 0⟩ v res1 _ a b c d e g h1 (fits6 h3) (.inr ⟨by omega, hv.2⟩) ⟨rfl, Nat.zero_le _, hz'⟩
    obtain ⟨f2, e2, a2⟩ := At.drop a1 (d * 5 + e * 6 + g + c * 8 + b + a) (by rw [h4]; push_cast; rfl)
    obtain ⟨f3, e3, a3⟩ := headerRead_proven.1 f2 v2 res2 _ isut isstd leap timecnt typecnt charcnt h2 (fits6 hn)
      (.inr ⟨by omega, hv2.2⟩) a2
    have hv0 : v ≠ 0 := by rintro rfl; simp at hv
    have hv20 : v2 ≠ 0 := by rintro rfl; simp at hv2
    have hv1 : ¬ ((v.toNat : Int) - 48 = 1) := by omega
    refine ⟨(v2.toNat : Int) - 48, f3, ?_, a3, fun _ => by omega⟩
    unfold start
    simp only [e1, if_neg hv0, if_neg hv1, e2, e3, if_neg hv20, bind, Except.bind, pure, Except.pure]

theorem Lead.size {s : Nat} {lead : Bytes} {a b c d e g : Nat} (h : Lead s lead a b c d e g) : s = 4 ∨ s = 8 := by
  rcases h.2 with h | h
  · exact .inl h.1
  · exact .inr h.1

theorem foldl_max_le (n : Int) : ∀ (xs : List Int) (a : Int), a ≤ n → (∀ x ∈ xs, x ≤ n) → xs.foldl max a ≤ n
  | [], _, h, _ => h
  | x :: xs, a, h, hx => foldl_max_le n xs (max a x)
      (by have := hx x List.mem_cons_self; omega) (fun y hy => hx y (List.mem_cons_of_mem _ hy))

theorem le_foldl_max : ∀ (xs : List Int) (a : Int), a ≤ xs.foldl max a ∧ ∀ x ∈ xs, x ≤ xs.foldl max a
  | [], a => ⟨Int.le_refl _, fun _ h => absurd h List.not_mem_nil⟩
  | x :: xs, a => by
    obtain ⟨h1, h2⟩ := le_foldl_max xs (max a x)
    refine ⟨by simp only [List.foldl_cons]; omega, fun y hy => ?_⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · simp only [List.foldl_cons]; omega
    · exact h2 y hy

theorem max_eq (idx : List Nat) (m : Nat) (h : ∀ i ∈ idx, i ≤ m) (hm : m ∈ idx) :
    (idx.map Int.ofNat).foldl max ((idx.map Int.ofNat).headD 0) = (m : Int) := by
  have all : ∀ x ∈ idx.map Int.ofNat, x ≤ (m : Int) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    have := h i hi
    show (i : Int) ≤ m; omega
  have h1 := (le_foldl_max (idx.map Int.ofNat) ((idx.map Int.ofNat).headD 0)).2 (m : Int) (List.mem_map.2 ⟨m, hm, rfl⟩)
  have h2 := foldl_max_le m (idx.map Int.ofNat) ((idx.map Int.ofNat).headD 0) (by
    cases hi : idx.map Int.ofNat with
    | nil => simp
    | cons y ys => rw [hi] at all; exact all y List.mem_cons_self) all
  omega

/-- A stream that has fewer bytes than asked for gives those it has. -/
theorem read_short {f : BIO} {r : Bytes} (n : Nat) (h : At f r) (hn : r.length < n) : (f.read n).1 = r := by
  obtain ⟨h1, h2, _⟩ := h
  have hl := congrArg List.length h1
  simp only [List.length_drop] at hl
  unfold BIO.read
  have hc : (n : Int) < 0 ∨ (n : Int) > (f.data.length : Int) - f.pos := by omega
  simp only [if_pos hc]
  have hc2 : ¬ ((f.data.length : Int) - f.pos < 0) := by omega
  simp only [h1]
  rw [List.take_of_length_le]
  split <;> omega

theorem loadErr_proven : LoadErr := by
  intro s lead isut isstd leap times
  refine ⟨?_, ?_, ?_⟩
  · intro idx typecnt charcnt m rest hl hf hi hm hmem h256 hle file hz
    obtain ⟨v, f, e, a, _⟩ := start_lead hl _ hz
    have hs := hl.size
    have h0 : times.length ≠ 0 := by rw [← hi]; exact fun h => by rw [List.length_eq_zero_iff.1 h] at hmem; cases hmem
    obtain ⟨f1, r1, a1⟩ := read_at (times.length * s : Int) a (by rw [flatMap_enc_length]; push_cast; rfl)
    obtain ⟨f2, r2, a2⟩ := read_at (times.length : Int) a1 (by rw [flatMap_enc_length]; simp [hi])
    have u1 := unpack_enc s (.inr hs) times hf times.length rfl
    have u2 := unpack_idx idx (fun x hx => by have := hm x hx; omega) times.length (by rw [hi])
    have : readTrans times.length typecnt s f =
        .error (.valueError s!"Invalid transition index found while reading TZif: {m}") := by
      unfold readTrans
      rw [if_pos (by omega)]
      have hge : (m : Int) ≥ typecnt := by omega
      simp only [r1, r2, u1, u2, max_eq idx m hm hmem, if_pos hge, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
      rfl
    rw [loadData_eq, e]
    simp only [body, this, bind, Except.bind]
  · intro timecnt typecnt charcnt rest hl hr hz
    obtain ⟨v, f, e, a, _⟩ := start_lead hl _ hz
    have h0 : timecnt ≠ 0 := by rintro rfl; omega
    have r1 := read_short (timecnt * s) a hr
    have : readTrans timecnt typecnt s f = .error (.named "error" s!"unpack requires a buffer of {timecnt * s} bytes") := by
      unfold readTrans
      rw [if_pos (by omega)]
      have hc : ((timecnt * s : Nat) : Int) = (timecnt : Int) * s := by push_cast; rfl
      rw [hc] at r1
      generalize f.read ((timecnt : Int) * s) = p at r1
      obtain ⟨b, f1⟩ := p
      simp only at r1
      subst r1
      have : unpackN timecnt s true b = .error (structError s!"unpack requires a buffer of {timecnt * s} bytes") := by
        unfold unpackN
        rw [if_neg (by omega), if_pos (by simp only [Int.toNat_natCast]; omega)]
        simp only [Int.toNat_natCast]
      simp only [this, bind, Except.bind]
      rfl
    rw [loadData_eq, e]
    simp only [body, this, bind, Except.bind]
  · intro idx ts chars skipped rest hl hs hg hk file hz
    subst hs
    obtain ⟨v, f, e, a, hv⟩ := start_lead hl _ hz
    have hv := hv rfl
    obtain ⟨f1, f2, f3, e1, e2, e3, a3⟩ := body_enc 8 (.inr rfl) times idx ts chars _ hg f a
    have ab := abbrs_enc chars ts hg.2.2.2.2.1
    have ab' : (ts.map ((fun x : Int × Int × Int => x.2.2) ∘ fun t => (t.utoff, t.dst, (t.idx : Int)))).mapM (getAbbr chars) =
      (.ok (ts.map Ty.name) : Py (List Bytes)) := ab
    obtain ⟨f4, e4, a4⟩ := At.drop a3 (isut + isstd + leap * 12) (by rw [hk]; push_cast; omega)
    have key : ∀ x, readFooter ⟨v, isut, isstd, leap, times.length, ts.length, chars.length⟩ f3 = .error x →
        loadData file = .error x := by
      intro x hx
      rw [loadData_eq, e]
      simp only [body, e1, e2, e3, bind, Except.bind, List.map_map, ab', hx]
    refine ⟨fun hh => key _ ?_, fun tz ht hno => key _ ?_⟩
    · have hr : (f4.read 1).1 = rest.take 1 := by
        cases rest with
        | nil => exact read_short 1 a4 (by simp)
        | cons b bs =>
          obtain ⟨f5, r5, _⟩ := read_at (a := [b]) (r := bs) 1 a4 rfl
          rw [r5]; rfl
      have hne : rest.take 1 ≠ [10] := by
        cases rest with
        | nil => simp
        | cons b bs => simpa using hh
      unfold readFooter
      rw [if_pos hv]
      simp only [e4, bind, Except.bind]
      generalize f4.read 1 = p at hr
      obtain ⟨b, f5⟩ := p
      simp only at hr
      subst hr
      simp only [if_pos hne]
      rfl
    · subst ht
      obtain ⟨f5, r5, a5⟩ := read_at (a := [10]) (r := tz) 1 a4 rfl
      have hlr : f5.readline.1 = tz := by
        unfold BIO.readline
        have : tz.findIdx? (· == 10) = none := by
          rw [List.findIdx?_eq_none_iff]; intro x hx; simpa using hno x hx
        simp only [a5.1, this, List.take_length]
      unfold readFooter
      rw [if_pos hv]
      simp only [e4, r5, bind, Except.bind, pure, Except.pure]
      generalize f5.readline = p at hlr
      obtain ⟨b, f6⟩ := p
      simp only at hlr
      subst hlr
      have hl : b.getLast? ≠ some 10 := by
        intro h
        exact hno 10 (List.mem_of_getLast? h) rfl
      simp only [ne_eq, not_true_eq_false, if_false, if_pos hl]
      rfl

/-! ## Wrong functions -/

theorem lead4 (nt nc : Nat) (h : nt < 2 ^ 31) (h2 : nc < 2 ^ 31) : Lead 4 (header 0 r15 [0, 0, 0, 1, nt, nc]) 0 0 0 1 nt nc :=
  ⟨by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; omega, .inl ⟨rfl, r15, rfl, rfl⟩⟩
def lead2 : Bytes := header 50 r15 [0, 0, 0, 0, 0, 0] ++ ([] ++ header 50 r15 [0, 0, 0, 1, 2, 8])
theorem lead8 : Lead 8 lead2 0 0 0 1 2 8 :=
  ⟨by decide, .inr ⟨rfl, 50, 50, r15, r15, [], 0, 0, 0, 0, 0, 0, by decide, by decide, rfl, rfl, by decide, rfl, rfl⟩⟩

/-- One transition, to the type 7 of 2. -/
def badIdx : Bytes := header 0 r15 [0, 0, 0, 1, 2, 8] ++ ([5].flatMap (enc 4) ++ (([7].map Int.ofNat).flatMap (enc 1) ++ []))
/-- A version 2 file whose TZ line starts with `X` where the newline should be; one that ends inside this line. -/
def noNl : Bytes := lead2 ++ (block 8 [5] [1] types chars8 ++ ([] ++ [88, 10]))
def noEnd : Bytes := lead2 ++ (block 8 [5] [1] types chars8 ++ ([] ++ [10, 88]))

def err (r : Py TzifData) : Option (String × String) := match r with
  | .error e => some (e.className, e.message)
  | _ => none

theorem badIdx_err {load : Bytes → Py TzifData} (h : LoadErrOf load) :
    load badIdx = .error (.valueError s!"Invalid transition index found while reading TZif: {(7 : Nat)}") :=
  (h 4 _ 0 0 0 [5]).1 [7] 2 8 7 [] (lead4 2 8 (by decide) (by decide)) (by unfold Fits; decide) rfl (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel)
theorem noNl_err {load : Bytes → Py TzifData} (h : LoadErrOf load) : load noNl = .error (.assertionError (bytesRepr [88])) :=
  ((h 8 _ 0 0 0 [5]).2.2 [1] types chars8 [] [88, 10] lead8 rfl (good 8 (.inr rfl)) rfl (by decide +kernel)).1 (by decide)
theorem noEnd_err {load : Bytes → Py TzifData} (h : LoadErrOf load) :
    load noEnd = .error (.valueError "Invalid TZif file: unexpected end of file") :=
  ((h 8 _ 0 0 0 [5]).2.2 [1] types chars8 [] [10, 88] lead8 rfl (good 8 (.inr rfl)) rfl (by decide +kernel)).2 [88] rfl (by decide)

/-- No check of the newline before the TZ line (the review's): what `python -O` runs. -/
def loadNoAssert (b : Bytes) : Py TzifData := match loadData b with
  | .error (.assertionError _) => .ok (result [5] [1] types (some []))
  | r => r
theorem noAssert_wrong : ¬ LoadErrOf loadNoAssert := fun h =>
  absurd (congrArg (·.toOption.isSome) (noNl_err h)) (by decide +kernel)
/-- An IndexError for a transition index out of range (the review's: another exception). -/
theorem indexError_wrong : ¬ LoadErrOf (fun b => match loadData b with
    | .error (.valueError m) => .error (.named "IndexError" m) | r => r) := fun h =>
  absurd (congrArg err (badIdx_err h)) (by decide +kernel)
/-- The index is not checked: the message of the first type instead of the largest index. -/
theorem wrongIndex_wrong : ¬ LoadErrOf (fun b => match loadData b with
    | .error (.valueError _) => .error (.valueError "Invalid transition index found while reading TZif: 2") | r => r) := fun h =>
  absurd (congrArg err (badIdx_err h)) (by decide +kernel)
/-- A TZ line without its newline is taken as it is. -/
theorem noEof_wrong : ¬ LoadErrOf (fun b => match loadData b with
    | .error (.valueError "Invalid TZif file: unexpected end of file") => loadData (b ++ [10]) | r => r) := fun h =>
  absurd (congrArg err (noEnd_err h)) (by decide +kernel)
/-- Every failure is a ValueError. -/
theorem allValue_wrong : ¬ LoadErrOf (fun b => match loadData b with
    | .error e => .error (.valueError e.message) | r => r) := fun h =>
  absurd (congrArg err (noNl_err h)) (by decide +kernel)

end PyLean.Datetime.Zone.Mend
