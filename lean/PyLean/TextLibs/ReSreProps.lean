import PyLean.TextLibs.ReSreObj

/-!
Properties of the `Modules/_sre/sre.c` layer (`TextLibs/ReSre.lean`, `TextLibs/ReSreObj.lean`),
CPython 3.15.2. Every statement quantifies over all arguments and, where an engine call is
involved, over every engine oracle `Eng`.
-/

namespace PyLean.TextLibs.Re.Sre

open PyLean PyLean.TextLibs.Re

/-- The characters or bytes of an object the model knows them for. -/
def SObj.chars : SObj → List Nat
  | .str cs _ _ | .buf cs _ _ _ => cs
  | _ => []

/-! ### `getstring` -/

/-- `getstring` (`Modules/_sre/sre.c:502-537`): a `str` is read in its own layout, the narrowest of
1, 2 and 4 bytes that holds every code point; any object whose `PyBUF_SIMPLE` buffer request works
is read as bytes, charsize 1, and its export is held; a `NULL` buffer is `ValueError`; anything else
is `TypeError` naming the type (cut to 200 characters). -/
def GetstringSpec : Prop :=
  (∀ cs e c, ∃ k, getstring (.str cs e c) = .ok ⟨cs, cs.length, false, k, false⟩ ∧
      ((k = 1 ∧ ∀ x ∈ cs, x < 256) ∨
       (k = 2 ∧ (∀ x ∈ cs, x < 65536) ∧ ∃ x ∈ cs, 256 ≤ x) ∨
       (k = 4 ∧ ∃ x ∈ cs, 65536 ≤ x))) ∧
  (∀ bs bk c, getstring (.buf bs bk false c) = .ok ⟨bs, bs.length, true, 1, true⟩) ∧
  (∀ bs bk c, getstring (.buf bs bk true c) = .error (.valueError "Buffer is NULL")) ∧
  (∀ o : SObj, o.isStr = false → (∀ bs bk n c, o ≠ .buf bs bk n c) →
     getstring o = .error (.typeError ("expected string or bytes-like object, got '" ++
       trunc 200 o.tpName ++ "'")))

theorem getstring_proven : GetstringSpec := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro cs e c
    refine ⟨kindOf cs, rfl, ?_⟩
    unfold kindOf
    split
    · rename_i h1
      left; refine ⟨rfl, ?_⟩; simpa [List.all_eq_true] using h1
    · rename_i h1
      have ⟨x, hx, hlt⟩ : ∃ x ∈ cs, ¬ x < 256 := by simpa [List.all_eq_true] using h1
      split
      · rename_i h2
        right; left
        exact ⟨rfl, by simpa [List.all_eq_true] using h2, x, hx, by omega⟩
      · rename_i h2
        have ⟨y, hy, hlt2⟩ : ∃ x ∈ cs, ¬ x < 65536 := by simpa [List.all_eq_true] using h2
        right; right
        exact ⟨rfl, y, hy, by omega⟩
  · intro bs bk c; rfl
  · intro bs bk c; rfl
  · intro o hs hb
    cases o with
    | str => simp [SObj.isStr] at hs
    | buf bs bk n c => exact absurd rfl (hb bs bk n c)
    | badbuf => rfl
    | other => rfl

/-! ### `state_init`, `state_reset` -/

/-- `state_init` (`Modules/_sre/sre.c:540-616`): `getstring`'s error first; then a `str` pattern
refuses a bytes-like subject and a `bytes` pattern a `str` (a pattern made from `None`,
`isbytes = -1`, takes both); then `pos` and `endpos` are each clamped into `[0, len]` on their own
(so `endpos < pos` stays), the search starts at `pos`, `match_all` is off and every mark is unset. -/
def StateInitSpec : Prop := ∀ (p : PatO) (o : SObj) (a b : Int),
  match getstring o with
  | .error e => stateInit p o a b = .error e
  | .ok g =>
    (g.isbytes = true → p.isbytes = 0 →
      stateInit p o a b = .error (.typeError "cannot use a string pattern on a bytes-like object")) ∧
    (g.isbytes = false → p.isbytes > 0 →
      stateInit p o a b = .error (.typeError "cannot use a bytes pattern on a string-like object")) ∧
    ((g.isbytes = true → p.isbytes ≠ 0) → (g.isbytes = false → p.isbytes ≤ 0) →
      ∃ s, stateInit p o a b = .ok s ∧ s.g = g ∧ s.string = o ∧ s.matchAll = false ∧
        s.st.ptr = s.pos ∧ s.st.start = s.pos ∧ s.st.mark = Array.replicate (2 * p.groups) none ∧
        s.st.lastmark = -1 ∧ s.st.lastindex = -1 ∧ s.st.mustAdvance = false ∧
        (a < 0 → s.pos = 0) ∧ (0 ≤ a → a ≤ g.length → (s.pos : Int) = a) ∧
        ((g.length : Int) < a → s.pos = g.length) ∧
        (b < 0 → s.endpos = 0) ∧ (0 ≤ b → b ≤ g.length → (s.endpos : Int) = b) ∧
        ((g.length : Int) < b → s.endpos = g.length))

theorem clamp_neg (n : Int) (len : Nat) (h : n < 0) : clamp n len = 0 := by
  simp [clamp, h]

theorem clamp_mid (n : Int) (len : Nat) (h0 : 0 ≤ n) (h1 : n ≤ len) : (clamp n len : Int) = n := by
  simp only [clamp]
  rw [if_neg (by omega), if_neg (by omega)]
  omega

theorem clamp_big (n : Int) (len : Nat) (h : (len : Int) < n) : clamp n len = len := by
  simp only [clamp]
  rw [if_neg (by omega), if_pos h]

theorem stateInit_proven : StateInitSpec := by
  intro p o a b
  cases hg : getstring o with
  | error e => simp [stateInit, hg, bind, Except.bind]
  | ok g =>
    simp only
    refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_⟩
    · simp [stateInit, hg, bind, Except.bind, h1, h2, throw, throwThe, MonadExceptOf.throw]
    · simp [stateInit, hg, bind, Except.bind, h1, throw, throwThe, MonadExceptOf.throw]
      intro h; omega
    · have c1 : ¬ (g.isbytes = true ∧ p.isbytes = 0) := fun ⟨x, y⟩ => h1 x y
      have c2 : ¬ ((!g.isbytes) = true ∧ p.isbytes > 0) := by
        rintro ⟨x, y⟩
        have := h2 (by simpa using x); omega
      refine ⟨⟨g, o, clamp a g.length, clamp b g.length, false,
        { ptr := clamp a g.length, start := clamp a g.length, mark := Array.replicate (2 * p.groups) none }⟩,
        ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, clamp_neg a _, clamp_mid a _,
        clamp_big a _, clamp_neg b _, clamp_mid b _, clamp_big b _⟩
      simp only [stateInit, hg, bind, Except.bind, pure, Except.pure]
      rw [if_neg c1, if_neg (by simpa using c2)]


/-! ### `getslice`, `state_getslice` -/

/-- `getslice` (`Modules/_sre/sre.c:637-651`) on a range `0 ≤ a ≤ b ≤ len` (all its callers pass
one): the characters `a..b`; the subject itself exactly when it is an exact `str` or `bytes` and the
range is all of it, else a new exact `str` or `bytes`. Outside that range: `bytes` with `b < a`
is `SystemError` (`PyBytes_FromStringAndSize`), `str` with `b < a` is a new empty `str`. -/
def GetsliceSpec : Prop :=
  (∀ (isb : Bool) (data : List Nat) (o : SObj) (a b : Int), 0 ≤ a → a ≤ b → b ≤ data.length →
    (isb = true → o.isBytes = true → o.chars = data) → (isb = false → o.isStr = true → o.chars = data) →
    ∃ v, getslice isb data o a b = .ok v ∧
      v.o.chars = (data.drop a.toNat).take (b - a).toNat ∧
      (v.id = .subject ↔ (a = 0 ∧ b = data.length ∧ (if isb then o.isExactBytes else o.isExactStr) = true)) ∧
      (v.id = .subject → v.o = o) ∧
      (v.id ≠ .subject → v.id = .fresh ∧ v.o = (if isb then mkBytes v.o.chars else mkStr v.o.chars))) ∧
  (∀ data o (a b : Int), b < a → ¬ (o.isExactBytes = true ∧ a = 0 ∧ b = data.length) →
    getslice true data o a b = .error (.named "SystemError" "Negative size passed to PyBytes_FromStringAndSize")) ∧
  (∀ data o (a b : Int), 0 ≤ b → b < a → b ≤ data.length → getslice false data o a b = .ok ⟨mkStr [], .fresh⟩)

theorem getslice_proven : GetsliceSpec := by
  refine ⟨?_, ?_, ?_⟩
  · intro isb data o a b ha hab hb hB hS
    cases isb with
    | true =>
      by_cases hf : o.isExactBytes = true ∧ a = 0 ∧ b = data.length
      · obtain ⟨he, h0, h1⟩ := hf
        refine ⟨⟨o, .subject⟩, by simp [getslice, he, h0, h1], ?_, ?_, fun _ => rfl, ?_⟩
        · have : o.isBytes = true := by
            cases o with
            | buf _ bk _ _ => cases bk <;> simp_all [SObj.isExactBytes, SObj.isBytes]
            | _ => simp [SObj.isExactBytes] at he
          simp [hB rfl this, h0, h1]
        · simp [he, h0, h1]
        · simp
      · refine ⟨⟨mkBytes (slice data a.toNat b.toNat), .fresh⟩, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [getslice, if_true]
          rw [if_neg (by simpa using hf), if_neg (by omega)]
        · simp only [SObj.chars, mkBytes, slice]; congr 1; omega
        · simp only [if_true]; constructor
          · intro h; cases h
          · intro h; exact absurd ⟨h.2.2, h.1, h.2.1⟩ hf
        · intro h; cases h
        · intro _; simp [SObj.chars, mkBytes]
    | false =>
      simp only [getslice, Bool.false_eq_true, if_false, Int.min_def, if_pos hb]
      by_cases hf : a = 0 ∧ b = data.length
      · rw [if_pos hf]
        by_cases he : o.isExactStr = true
        · refine ⟨⟨o, .subject⟩, by simp [he], ?_, ?_, fun _ => rfl, ?_⟩
          · have : o.isStr = true := by
              cases o <;> simp_all [SObj.isExactStr, SObj.isStr]
            simp [hS rfl this, hf.1, hf.2]
          · simp [hf.1, hf.2, he]
          · simp
        · refine ⟨⟨mkStr data, .fresh⟩, by simp [he], ?_, ?_, ?_, ?_⟩
          · simp [SObj.chars, mkStr, hf.1, hf.2]
          · simp [he]
          · intro h; cases h
          · intro _; simp [SObj.chars, mkStr]
      · rw [if_neg hf, if_neg (show ¬ (a < 0 ∨ b < 0) by omega)]
        by_cases hl : a ≥ (data.length : Int) ∨ b < a
        · rw [if_pos hl]
          refine ⟨⟨mkStr [], .fresh⟩, rfl, ?_, ?_, ?_, ?_⟩
          · simp only [SObj.chars, mkStr]
            have : (b - a).toNat = 0 ∨ data.length ≤ a.toNat := by omega
            rcases this with h | h
            · simp [h]
            · simp [List.drop_eq_nil_of_le h]
          · simp only [Bool.false_eq_true, if_false]
            constructor
            · intro h; cases h
            · intro h; exact absurd ⟨h.1, h.2.1⟩ hf
          · intro h; cases h
          · intro _; simp [SObj.chars, mkStr]
        · rw [if_neg hl]
          refine ⟨⟨mkStr (slice data a.toNat b.toNat), .fresh⟩, rfl, ?_, ?_, ?_, ?_⟩
          · simp only [SObj.chars, mkStr, slice]; congr 1; omega
          · simp only [Bool.false_eq_true, if_false]
            constructor
            · intro h; cases h
            · intro h; exact absurd ⟨h.1, h.2.1⟩ hf
          · intro h; cases h
          · intro _; simp [SObj.chars, mkStr]
  · intro data o a b hlt hf
    simp only [getslice, if_true]
    rw [if_neg (by simpa [and_assoc] using hf), if_pos (by omega)]
  · intro data o a b ha hlt hb
    simp only [getslice, Bool.false_eq_true, if_false, Int.min_def, if_pos hb]
    rw [if_neg (show ¬ (a = 0 ∧ b = (data.length : Int)) by omega),
      if_neg (show ¬ (a < 0 ∨ b < 0) by omega), if_pos (show a ≥ (data.length : Int) ∨ b < a by omega)]

/-- `state_getslice` (`Modules/_sre/sre.c:654-681`): group `index` is unset when `2(index-1)` is at
or past `lastmark` or either mark is unset; then it is the empty slice when `empty`, else `None`.
A set group with `start > end` is `SystemError`; otherwise it is `getslice` of the two marks. -/
def StateGetsliceSpec : Prop := ∀ (s : State) (st : SSt) (index : Nat) (empty : Bool),
  let i : Nat := (index - 1) * 2
  (((i : Int) ≥ st.lastmark ∨ markAt st i = none ∨ markAt st (i + 1) = none) →
    stateGetslice s st index empty =
      (if empty then some <$> getslice s.g.isbytes s.g.data s.string 0 0 else .ok none)) ∧
  (∀ a b, (i : Int) < st.lastmark → markAt st i = some a → markAt st (i + 1) = some b →
    (a > b → stateGetslice s st index empty = .error wrongSpan) ∧
    (a ≤ b → stateGetslice s st index empty = some <$> getslice s.g.isbytes s.g.data s.string a b))

theorem stateGetslice_proven : StateGetsliceSpec := by
  intro s st index empty
  refine ⟨fun h => ?_, fun a b hl ha hb => ⟨fun hab => ?_, fun hab => ?_⟩⟩
  · unfold stateGetslice
    dsimp only
    split
    · rfl
    · rename_i hn
      exfalso; apply hn
      rcases h with h | h | h
      · left; exact h
      · right; left; simp [h]
      · right; right; simp [h]
  · simp only [stateGetslice, ha, hb, Option.isNone_some, Option.getD_some]
    rw [if_neg (by simp; omega), if_pos hab]
  · simp only [stateGetslice, ha, hb, Option.isNone_some, Option.getD_some]
    rw [if_neg (by simp; omega), if_neg (by omega)]

/-! ### `pattern_error`, `pattern_new_match` -/

/-- `pattern_error` (`Modules/_sre/sre.c:684-707`): `SRE_ERROR_RECURSION_LIMIT` (-3) is
`RecursionError`, `SRE_ERROR_MEMORY` (-9) `MemoryError`, `SRE_ERROR_INTERRUPTED` (-10) sets nothing
(so `SystemError` from the caller's `NULL`), and every other status `RuntimeError`. -/
def PatternErrorSpec : Prop :=
  patternError (-3) = .named "RecursionError" "maximum recursion limit exceeded" ∧
  patternError (-9) = .named "MemoryError" "" ∧
  patternError (-10) = .named "SystemError" "~returned NULL without setting an exception" ∧
  ∀ n : Int, n ≠ -3 → n ≠ -9 → n ≠ -10 →
    patternError n = .named "RuntimeError" "internal error in regular expression engine"

theorem patternError_proven : PatternErrorSpec := by
  refine ⟨rfl, rfl, rfl, fun n h3 h9 h10 => ?_⟩
  simp [patternError, h3, h9, h10]

/-- Whether group `i` (from 0, i.e. the regex group `i+1`) is set in the state the engine left. -/
def groupSet (st : SSt) (i : Nat) : Prop :=
  ((2 * i : Nat) : Int) + 1 ≤ st.lastmark ∧ (markAt st (2 * i)).isSome ∧ (markAt st (2 * i + 1)).isSome

instance (st : SSt) (i : Nat) : Decidable (groupSet st i) := by unfold groupSet; infer_instance

theorem mapM_ok {α β : Type} (f : α → Py β) (g : α → β) :
    ∀ l : List α, (∀ x ∈ l, f x = .ok (g x)) → l.mapM f = .ok (l.map g)
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.mapM_cons, h x List.mem_cons_self,
      mapM_ok f g xs (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    rfl

theorem mapM_err {α β : Type} (f : α → Py β) (E : PyExc) :
    ∀ l : List α, (∀ x ∈ l, ∀ e, f x = .error e → e = E) → (∃ x ∈ l, ∃ e, f x = .error e) →
      l.mapM f = .error E
  | [], _, ⟨_, h, _⟩ => by simp at h
  | x :: xs, h, ⟨y, hy, e, he⟩ => by
    rw [List.mapM_cons]
    cases hx : f x with
    | error e' => rw [h x List.mem_cons_self e' hx]; rfl
    | ok v =>
      have hy' : y ∈ xs := by
        rcases List.mem_cons.mp hy with rfl | hy
        · rw [hx] at he; cases he
        · exact hy
      have := mapM_err f E xs (fun z hz => h z (List.mem_cons_of_mem _ hz)) ⟨y, hy', e, he⟩
      simp only [bind, Except.bind, this]

/-- The per-group step of `pattern_new_match`. -/
def gmStep (st : SSt) (i : Nat) : Py (Int × Int) :=
  let j : Nat := 2 * i
  if (j : Int) + 1 ≤ st.lastmark ∧ (markAt st j).isSome ∧ (markAt st (j + 1)).isSome then
    let a := (markAt st j).getD 0
    let b := (markAt st (j + 1)).getD 0
    if a > b then .error wrongSpan else .ok ((a : Int), (b : Int))
  else .ok (-1, -1)

theorem groupMarks_eq (p : PatO) (st : SSt) : groupMarks p st = (List.range p.groups).mapM (gmStep st) := rfl

def gmVal (st : SSt) (i : Nat) : Int × Int :=
  if groupSet st i then (((markAt st (2 * i)).getD 0 : Nat), ((markAt st (2 * i + 1)).getD 0 : Nat))
  else ((-1 : Int), (-1 : Int))

theorem gmStep_ok (st : SSt) (i : Nat)
    (h : groupSet st i → (markAt st (2 * i)).getD 0 ≤ (markAt st (2 * i + 1)).getD 0) :
    gmStep st i = .ok (gmVal st i) := by
  unfold gmStep gmVal
  by_cases hs : groupSet st i
  · have hle := h hs
    have hs' := hs
    unfold groupSet at hs'
    rw [if_pos hs', if_neg (by omega), if_pos hs]
  · have hs' := hs
    unfold groupSet at hs'
    rw [if_neg hs', if_neg hs]

theorem gmStep_err (st : SSt) (i : Nat) (e : PyExc) (h : gmStep st i = .error e) : e = wrongSpan := by
  unfold gmStep at h
  dsimp only at h
  split at h
  · split at h
    · cases h; rfl
    · cases h
  · cases h

theorem groupMarks_ok (p : PatO) (st : SSt)
    (h : ∀ i < p.groups, groupSet st i → (markAt st (2 * i)).getD 0 ≤ (markAt st (2 * i + 1)).getD 0) :
    groupMarks p st = .ok ((List.range p.groups).map (gmVal st)) := by
  rw [groupMarks_eq]
  exact mapM_ok _ _ _ (fun i hi => gmStep_ok st i (h i (List.mem_range.mp hi)))

theorem groupMarks_err (p : PatO) (st : SSt) (i : Nat) (hi : i < p.groups) (hs : groupSet st i)
    (hgt : (markAt st (2 * i + 1)).getD 0 < (markAt st (2 * i)).getD 0) :
    groupMarks p st = .error wrongSpan := by
  rw [groupMarks_eq]
  refine mapM_err _ _ _ (fun x _ e he => gmStep_err st x e he) ⟨i, List.mem_range.mpr hi, wrongSpan, ?_⟩
  have hs' := hs
  unfold groupSet at hs'
  unfold gmStep
  rw [if_pos hs', if_pos (by omega)]

/-- `pattern_new_match` (`Modules/_sre/sre.c:2726-2798`): a positive status makes a match object
whose span 0 is `(state->start, state->ptr)`, whose `pos`/`endpos` are the state's, whose
`lastindex` is the engine's, and whose group `i` is its two marks when the group is set and
`(-1, -1)` when not; a set group whose start is past its end is `SystemError` instead. Status 0
is `None`; a negative status is `pattern_error`'s exception. -/
def NewMatchSpec : Prop := ∀ (p : PatO) (s : State) (status : Int) (st : SSt),
  (status = 0 → newMatch p s status st = .ok none) ∧
  (status < 0 → newMatch p s status st = .error (patternError status)) ∧
  (0 < status → (∃ i < p.groups, groupSet st i ∧
      (markAt st (2 * i + 1)).getD 0 < (markAt st (2 * i)).getD 0) →
    newMatch p s status st = .error wrongSpan) ∧
  (0 < status → (∀ i < p.groups, groupSet st i → (markAt st (2 * i)).getD 0 ≤ (markAt st (2 * i + 1)).getD 0) →
    ∃ m, newMatch p s status st = .ok (some m) ∧ m.pat = p ∧ m.string = s.string ∧ m.pos = s.pos ∧
      m.endpos = s.endpos ∧ m.lastindex = st.lastindex ∧ m.regs = none ∧
      m.mark.length = p.groups + 1 ∧ m.mark[0]? = some ((st.start : Int), (st.ptr : Int)) ∧
      ∀ i < p.groups, m.mark[i + 1]? = some (gmVal st i))

theorem newMatch_proven : NewMatchSpec := by
  intro p s status st
  refine ⟨fun h => ?_, fun h => ?_, fun h hex => ?_, fun h hall => ?_⟩
  · simp [newMatch, h]
  · simp only [newMatch]; rw [if_neg (by omega), if_neg (by omega)]
  · obtain ⟨i, hi, hs, hgt⟩ := hex
    simp only [newMatch, if_pos h, groupMarks_err p st i hi hs hgt]
    rfl
  · refine ⟨⟨p, s.string, s.pos, s.endpos, st.lastindex,
      ((st.start : Int), (st.ptr : Int)) :: (List.range p.groups).map (gmVal st), none⟩,
      ?_, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, ?_⟩
    · simp only [newMatch, if_pos h, groupMarks_ok p st hall]
      rfl
    · simp
    · intro i hi
      simp [List.getElem?_map, List.getElem?_range hi]

/-- `state_reset` (`Modules/_sre/sre.c:488-499`): `lastmark` and `lastindex` back to `-1`, no
current repeat, the data stack dropped; the marks, the position and `must_advance` stay. Its effect on
what is read next: in the reset state every group reads as unset, both through `state_getslice`
(the empty slice when `empty`, else `None`) and through `pattern_new_match` (`(-1, -1)` for every
group), whatever marks the previous search left. The engine calls of the scanner and of the loops
start from it (`ScanStepSpec`, `Hits`). -/
def StateResetSpec : Prop := ∀ st : SSt,
  (stateReset st).lastmark = -1 ∧ (stateReset st).lastindex = -1 ∧ (stateReset st).repeat_ = none ∧
  (stateReset st).reps = #[] ∧ (stateReset st).mark = st.mark ∧ (stateReset st).ptr = st.ptr ∧
  (stateReset st).start = st.start ∧ (stateReset st).mustAdvance = st.mustAdvance ∧
  (∀ (s : State) (index : Nat) (empty : Bool), stateGetslice s (stateReset st) index empty =
      (if empty then some <$> getslice s.g.isbytes s.g.data s.string 0 0 else .ok none)) ∧
  (∀ p : PatO, groupMarks p (stateReset st) = .ok (List.replicate p.groups (-1, -1)))

theorem stateReset_proven : StateResetSpec := by
  intro st
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun s index empty => ?_, fun p => ?_⟩
  · unfold stateGetslice
    dsimp only
    rw [if_pos (Or.inl (by simp only [stateReset]; omega))]
  · rw [groupMarks_eq, mapM_ok (gmStep (stateReset st)) (fun _ => ((-1 : Int), (-1 : Int)))]
    · rw [List.map_const', List.length_range]
    · intro i _
      unfold gmStep
      dsimp only
      rw [if_neg (by simp only [stateReset]; omega)]

/-! ### The clinic `Py_ssize_t` converter -/

/-- The `Py_ssize_t` converter of the clinic wrappers (`_PyNumber_Index`, then `PyLong_AsSsize_t`):
an `int` outside `[-2**63, 2**63-1]` is `OverflowError`; `__index__` raising propagates; a
non-`int` result of `__index__`, or no `__index__`, is `TypeError`. -/
def SsizeArgSpec : Prop :=
  (∀ v : Int, (v < -2 ^ 63 ∨ 2 ^ 63 - 1 < v) →
    ssizeArg (.int v) = .error (.overflowError "Python int too large to convert to C ssize_t")) ∧
  (∀ v : Int, -2 ^ 63 ≤ v → v ≤ 2 ^ 63 - 1 → ssizeArg (.int v) = .ok v) ∧
  (∀ r, ssizeArg (.index r) = (do asSsize (← r))) ∧
  (∀ c r, ssizeArg (.indexBad c r) = .error (.typeError (c ++ ".__index__() must return an int, not " ++ r))) ∧
  (∀ c, ssizeArg (.noIndex c) =
    .error (.typeError ("'" ++ trunc 200 c ++ "' object cannot be interpreted as an integer")))

theorem ssizeArg_proven : SsizeArgSpec := by
  refine ⟨fun v h => ?_, fun v h1 h2 => ?_, fun r => rfl, fun c r => rfl, fun c => rfl⟩
  · have hc : v < -2 ^ 63 ∨ v > 2 ^ 63 - 1 := by omega
    simp only [ssizeArg, numberIndex, asSsize, PY_SSIZE_T_MIN, PY_SSIZE_T_MAX, bind, Except.bind, hc,
      ↓reduceIte]
  · have hc : ¬ (v < -2 ^ 63 ∨ v > 2 ^ 63 - 1) := by omega
    simp only [ssizeArg, numberIndex, asSsize, PY_SSIZE_T_MIN, PY_SSIZE_T_MAX, bind, Except.bind, hc,
      ↓reduceIte]

theorem stateInit_ok {p : PatO} {o : SObj} {a b : Int} {s : State} (h : stateInit p o a b = .ok s) :
    s.st.start = s.pos ∧ s.st.ptr = s.pos ∧ s.matchAll = false ∧ getstring o = .ok s.g ∧ s.string = o ∧
      s.pos = clamp a s.g.length ∧ s.endpos = clamp b s.g.length := by
  unfold stateInit at h
  cases hg : getstring o with
  | error e => rw [hg] at h; cases h
  | ok g =>
    rw [hg] at h
    simp only [bind, Except.bind] at h
    split at h
    · cases h
    · split at h
      · cases h
      · cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### `prefixmatch` (`match`), `fullmatch`, `search` -/

/-- `Pattern.prefixmatch`/`match`, `fullmatch` and `search` (`Modules/_sre/sre.c:782-811`,
`:827-857`, `:875-903`, with the clinic wrappers): `pos` is converted before `endpos`, both before
the subject is read; then exactly one engine call (number 0), a search only for `search`, with
`match_all` only for `fullmatch`, from `ptr = start = pos` clamped, on the code, the subject and the
clamped `endpos`; an exception the engine set propagates, else the status goes to
`pattern_new_match`. -/
def MatchLikeSpec : Prop := ∀ (eng : Eng) (mode : Mode) (p : PatO) (o : SObj) (pos endpos : IArg),
  (∀ e, ssizeArg pos = .error e → matchLike eng mode p o pos endpos = .error e) ∧
  (∀ a e, ssizeArg pos = .ok a → ssizeArg endpos = .error e → matchLike eng mode p o pos endpos = .error e) ∧
  (∀ a b e, ssizeArg pos = .ok a → ssizeArg endpos = .ok b → stateInit p o a b = .error e →
    matchLike eng mode p o pos endpos = .error e) ∧
  (∀ a b s, ssizeArg pos = .ok a → ssizeArg endpos = .ok b → stateInit p o a b = .ok s →
    (∀ e st, eng 0 (mode == .search) ⟨p.code, s.g.data.toArray, s.endpos, mode == .full, true⟩ s.st = .exc e st →
      matchLike eng mode p o pos endpos = .error e) ∧
    (∀ status st, eng 0 (mode == .search) ⟨p.code, s.g.data.toArray, s.endpos, mode == .full, true⟩ s.st =
        .done status st →
      matchLike eng mode p o pos endpos = newMatch p s status st) ∧
    s.st.ptr = s.pos ∧ s.st.start = s.pos)

theorem matchLike_proven : MatchLikeSpec := by
  intro eng mode p o pos endpos
  refine ⟨fun e h => ?_, fun a e h1 h2 => ?_, fun a b e h1 h2 h3 => ?_, fun a b s h1 h2 h3 => ?_⟩
  · simp [matchLike, h, bind, Except.bind]
  · simp [matchLike, h1, h2, bind, Except.bind]
  · simp [matchLike, h1, h2, h3, bind, Except.bind]
  · have hs := stateInit_ok h3
    refine ⟨fun e st he => ?_, fun status st he => ?_, hs.2.1, hs.1⟩
    · simp only [matchLike, h1, h2, h3, bind, Except.bind, State.env]
      rw [he]
    · simp only [matchLike, h1, h2, h3, bind, Except.bind, State.env]
      rw [he]
      rfl

/-! ### Scanner objects and `finditer` -/

/-- `Pattern.scanner` and `Pattern.finditer` (`Modules/_sre/sre.c:1055-1063`, `:1018-1041`) through
`pattern_scanner` (`:2957-2983`): the same argument order and errors as `search`; the new scanner
holds the state `state_init` made, starts at `pos` clamped, is not executing, and keeps the
subject's buffer export while it lives; the `finditer` iterator wraps it, not yet exhausted. -/
def ScannerSpec : Prop := ∀ (p : PatO) (o : SObj) (pos endpos : IArg),
  (∀ e, ssizeArg pos = .error e → scanner p o pos endpos = .error e ∧ (finditer p o pos endpos).toOption = none) ∧
  (∀ a e, ssizeArg pos = .ok a → ssizeArg endpos = .error e →
    scanner p o pos endpos = .error e ∧ (finditer p o pos endpos).toOption = none) ∧
  (∀ a b e, ssizeArg pos = .ok a → ssizeArg endpos = .ok b → stateInit p o a b = .error e →
    scanner p o pos endpos = .error e ∧ (finditer p o pos endpos).toOption = none) ∧
  (∀ a b s, ssizeArg pos = .ok a → ssizeArg endpos = .ok b → stateInit p o a b = .ok s →
    scanner p o pos endpos = .ok ⟨p, s, some s.pos, false, s.g.held⟩ ∧
    (finditer p o pos endpos).toOption = some ⟨⟨p, s, some s.pos, false, s.g.held⟩, false⟩)

theorem scanner_proven : ScannerSpec := by
  intro p o pos endpos
  refine ⟨fun e h => ?_, fun a e h1 h2 => ?_, fun a b e h1 h2 h3 => ?_, fun a b s h1 h2 h3 => ?_⟩
  · simp [scanner, finditer, h, bind, Except.bind, Except.toOption]
  · simp [scanner, finditer, h1, h2, bind, Except.bind, Except.toOption]
  · simp [scanner, finditer, patternScanner, h1, h2, h3, bind, Except.bind, Except.toOption]
  · have hs := stateInit_ok h3
    simp [scanner, finditer, patternScanner, h1, h2, h3, bind, Except.bind, Except.toOption, pure,
      Except.pure, hs.1]

/-- `Scanner.prefixmatch`/`match` and `Scanner.search` (`Modules/_sre/sre.c:2866-2904`,
`:2916-2954`) with `scanner_begin`/`scanner_end` (`:2834-2855`): a call while one is running is
`ValueError` and leaves the scanner as it is; an exhausted scanner returns `None` without calling the
engine; otherwise the engine runs from `start` with the state reset, an exception propagates, and a
status goes to `pattern_new_match`; status 0 exhausts the scanner, any other status moves `start` to
where the engine stopped and sets `must_advance` when that match was empty. The engine starts
from the state `state_reset` leaves (`:2882-2884`, `:2932-2934`), written out here: `ptr` and `start` at the
scanner's `start`, `lastmark` and `lastindex` `-1`, no repeat, no data stack, the marks kept. After every call that
got past the guard the scanner is no longer executing. -/
def ScanStepSpec : Prop := ∀ (eng : Eng) (k : Nat) (search : Bool) (sc : ScanO),
  (sc.executing = true →
    scanStep eng k search sc = (.error (.valueError "regular expression scanner already executing"), sc)) ∧
  (sc.executing = false → sc.start = none →
    scanStep eng k search sc = (.ok none, sc)) ∧
  (sc.executing = false → ∀ a, sc.start = some a →
    let st0 : SSt :=
      { sc.s.st with ptr := a, start := a, lastmark := -1, lastindex := -1, repeat_ := none, reps := #[] }
    (∀ e st, eng k search (sc.s.env sc.pat) st0 = .exc e st →
      (scanStep eng k search sc).1 = .error e ∧ (scanStep eng k search sc).2.executing = false ∧
      (scanStep eng k search sc).2.pat = sc.pat) ∧
    (∀ status st, eng k search (sc.s.env sc.pat) st0 = .done status st →
      (scanStep eng k search sc).1 = newMatch sc.pat sc.s status st ∧
      (scanStep eng k search sc).2.executing = false ∧ (scanStep eng k search sc).2.pat = sc.pat ∧
      (scanStep eng k search sc).2.held = sc.held ∧
      (status = 0 → (scanStep eng k search sc).2.start = none) ∧
      (status ≠ 0 → (scanStep eng k search sc).2.start = some st.ptr ∧
        (scanStep eng k search sc).2.s.st.start = st.ptr ∧
        (scanStep eng k search sc).2.s.st.mustAdvance = (st.ptr == st.start))))

theorem scanStep_proven : ScanStepSpec := by
  intro eng k search sc
  refine ⟨fun h => ?_, fun h hs => ?_, fun h a ha => ⟨fun e st he => ?_, fun status st he => ?_⟩⟩
  · simp [scanStep, scannerBegin, h]
  · cases sc
    simp_all [scanStep, scannerBegin, scannerEnd]
  · have he' : eng k search (sc.s.env sc.pat) (stateReset { sc.s.st with ptr := a, start := a }) = .exc e st := he
    simp [scanStep, scannerBegin, h, ha, he', scannerEnd]
  · have he' : eng k search (sc.s.env sc.pat) (stateReset { sc.s.st with ptr := a, start := a }) =
      .done status st := he
    simp only [scanStep, scannerBegin, h, Bool.false_eq_true, if_false, ha]
    simp only [State.env] at he' ⊢
    rw [he']
    by_cases h0 : status = 0
    · simp [h0, scannerEnd]
    · simp [h0, scannerEnd]

/-- `next()` on the `finditer` iterator (`PyCallIter_New(scanner.search, None)`,
`Objects/iterobject.c`): a `Scanner.search` call; a match is returned, `None` ends the iteration
for good (`StopIteration` now and on every later call, without another engine call), and an
exception propagates and does not end it. -/
def FinditerNextSpec : Prop := ∀ (eng : Eng) (k : Nat) (it : FIter),
  (it.done = true → finditerNext eng k it = (.error .stopIteration, it)) ∧
  (it.done = false →
    (∀ m, (scanStep eng k true it.sc).1 = .ok (some m) →
      finditerNext eng k it = (.ok m, ⟨(scanStep eng k true it.sc).2, false⟩)) ∧
    ((scanStep eng k true it.sc).1 = .ok none →
      finditerNext eng k it = (.error .stopIteration, ⟨(scanStep eng k true it.sc).2, true⟩)) ∧
    (∀ e, (scanStep eng k true it.sc).1 = .error e →
      finditerNext eng k it = (.error e, ⟨(scanStep eng k true it.sc).2, false⟩)))

theorem finditerNext_proven : FinditerNextSpec := by
  intro eng k it
  refine ⟨fun h => by simp [finditerNext, h], fun h => ⟨fun m hm => ?_, fun hm => ?_, fun e hm => ?_⟩⟩
  all_goals
    simp only [finditerNext, h, Bool.false_eq_true, if_false]
    generalize scanStep eng k true it.sc = r at hm ⊢
    obtain ⟨r1, r2⟩ := r
    simp only at hm
    subst hm
    rfl

/-! ### Templates -/

/-- The (group index, literal) pairs of a template list after its first literal. -/
def pairsOf : List TArg → List (TArg × TArg)
  | a :: b :: r => (a, b) :: pairsOf r
  | _ => []

/-- An index `PyLong_AsSsize_t` accepts and that is not negative. -/
def idxOk : TArg → Prop
  | .int v => 0 ≤ v ∧ v ≤ 2 ^ 63 - 1
  | .obj _ => False

def idxVal : TArg → Int
  | .int v => v
  | .obj _ => 0

theorem templateItems_ok : ∀ rest : List TArg, rest.length % 2 = 0 → (∀ x ∈ pairsOf rest, idxOk x.1) →
    templateItems rest = .ok ((pairsOf rest).map fun x => (idxVal x.1, if emptyLit x.2 then none else some x.2))
  | [], _, _ => rfl
  | [_], h, _ => by simp at h
  | a :: b :: r, hl, h => by
    have ha := h (a, b) (by simp [pairsOf])
    have ih := templateItems_ok r (by simp at hl; omega) (fun x hx => h x (by simp [pairsOf, hx]))
    cases a with
    | obj _ => exact absurd ha (by simp [idxOk])
    | int v =>
      simp only [idxOk] at ha
      have hc : ¬ (v < -2 ^ 63 ∨ v > 2 ^ 63 - 1) := by omega
      have hc2 : ¬ v < 0 := by omega
      simp only [templateItems, asSsize, PY_SSIZE_T_MIN, PY_SSIZE_T_MAX, bind, Except.bind, hc, hc2,
        ↓reduceIte, ih, pure, Except.pure]
      simp [pairsOf, idxVal]

theorem templateItems_err : ∀ rest : List TArg, (∃ x ∈ pairsOf rest, ¬ idxOk x.1) →
    ∃ e, templateItems rest = .error e ∧
      (e = .typeError "an integer is required" ∨ e = .typeError "invalid template" ∨
       e = .overflowError "Python int too large to convert to C ssize_t")
  | [], ⟨_, h, _⟩ => by simp [pairsOf] at h
  | [_], ⟨_, h, _⟩ => by simp [pairsOf] at h
  | a :: b :: r, ⟨x, hx, hn⟩ => by
    simp only [pairsOf, List.mem_cons] at hx
    cases a with
    | obj _ => exact ⟨_, rfl, Or.inl rfl⟩
    | int v =>
      by_cases h1 : v < -2 ^ 63 ∨ v > 2 ^ 63 - 1
      · simp only [templateItems, asSsize, PY_SSIZE_T_MIN, PY_SSIZE_T_MAX, bind, Except.bind, h1, ↓reduceIte]
        exact ⟨_, rfl, Or.inr (Or.inr rfl)⟩
      · by_cases h2 : v < 0
        · simp only [templateItems, asSsize, PY_SSIZE_T_MIN, PY_SSIZE_T_MAX, bind, Except.bind, h1, h2,
            ↓reduceIte, throw, throwThe, MonadExceptOf.throw]
          exact ⟨_, rfl, Or.inr (Or.inl rfl)⟩
        · simp only [templateItems, asSsize, PY_SSIZE_T_MIN, PY_SSIZE_T_MAX, bind, Except.bind, h1, h2,
            ↓reduceIte, pure, Except.pure]
          rcases hx with rfl | hx
          · exact absurd ⟨by omega, by omega⟩ hn
          · obtain ⟨e, he, hm⟩ := templateItems_err r ⟨x, hx, hn⟩
            exact ⟨e, by simp [he], hm⟩

theorem templateItems_app_err : ∀ pre : List TArg, pre.length % 2 = 0 → (∀ x ∈ pairsOf pre, idxOk x.1) →
    ∀ rest e, templateItems rest = .error e → templateItems (pre ++ rest) = .error e
  | [], _, _, _, _, h => h
  | [_], h, _, _, _, _ => by simp at h
  | a :: b :: r, hl, h, rest, e, he => by
    have ha := h (a, b) (by simp [pairsOf])
    have ih := templateItems_app_err r (by simp at hl; omega) (fun x hx => h x (by simp [pairsOf, hx])) rest e he
    cases a with
    | obj _ => exact absurd ha (by simp [idxOk])
    | int v =>
      simp only [idxOk] at ha
      have hc : ¬ (v < -2 ^ 63 ∨ v > 2 ^ 63 - 1) := by omega
      have hc2 : ¬ v < 0 := by omega
      simp only [List.cons_append, templateItems, asSsize, PY_SSIZE_T_MIN, PY_SSIZE_T_MAX, bind, Except.bind, hc,
        hc2, ↓reduceIte, ih]

/-- `templateImpl` on `lit :: pre ++ x :: l :: post` whose items fail at `x`. -/
theorem templateImpl_at (lit : TArg) (pre post : List TArg) (x l : TArg) (e : PyExc)
    (hpre : pre.length % 2 = 0) (hpost : post.length % 2 = 0) (hok : ∀ y ∈ pairsOf pre, idxOk y.1)
    (hx : templateItems (x :: l :: post) = .error e) :
    templateImpl (lit :: pre ++ x :: l :: post) = .error e := by
  have hlen : ¬ ((lit :: pre ++ x :: l :: post).length % 2 = 0 ∨ (lit :: pre ++ x :: l :: post).length < 1) := by
    simp only [List.cons_append, List.length_cons, List.length_append]; omega
  unfold templateImpl
  rw [if_neg hlen]
  simp only [List.cons_append, templateItems_app_err pre hpre hok _ e hx]
  rfl

/-- `_sre.template` (`_sre_template_impl`, `Modules/_sre/sre.c:1725-1774`): a list of even length
(or empty) is `TypeError('invalid template')` (`:1735-1737`). Otherwise, if every group index is an
`int` in `[0, sys.maxsize]`, the template keeps the first literal, one `(index, literal)` item per
pair with an empty `str` or `bytes` (subclasses included, not `bytearray`) literal dropped, and
`chunks` is `1 + 2n` less the dropped literals. Else the first pair, in order, whose index is bad
decides the error (`PyLong_AsSsize_t`, `:1745-1750`, then the sign test, `:1751-1754`): a non-`int`
index (an object with only `__index__` included) is `TypeError('an integer is required')`, an
`int` outside `Py_ssize_t` is `OverflowError`, and a negative `int` in range is
`TypeError('invalid template')`. -/
def TemplateImplSpec : Prop :=
  (∀ t : List TArg, t.length % 2 = 0 → templateImpl t = .error (.typeError "invalid template")) ∧
  (∀ lit rest, rest.length % 2 = 0 → (∀ x ∈ pairsOf rest, idxOk x.1) →
    templateImpl (lit :: rest) = .ok ⟨lit,
      (pairsOf rest).map (fun x => (idxVal x.1, if emptyLit x.2 then none else some x.2)),
      1 + 2 * (pairsOf rest).length - ((pairsOf rest).filter (fun x => emptyLit x.2)).length⟩) ∧
  (∀ lit pre x l post, pre.length % 2 = 0 → post.length % 2 = 0 → (∀ y ∈ pairsOf pre, idxOk y.1) →
    (∀ o, x = .obj o → templateImpl (lit :: pre ++ x :: l :: post) = .error (.typeError "an integer is required")) ∧
    (∀ v : Int, x = .int v → (v < -2 ^ 63 ∨ 2 ^ 63 - 1 < v) →
      templateImpl (lit :: pre ++ x :: l :: post) =
        .error (.overflowError "Python int too large to convert to C ssize_t")) ∧
    (∀ v : Int, x = .int v → -2 ^ 63 ≤ v → v < 0 →
      templateImpl (lit :: pre ++ x :: l :: post) = .error (.typeError "invalid template"))) ∧
  (∀ e c, emptyLit (.obj (.str [] e c)) = true) ∧
  (∀ bk n c, bk ≠ .other → emptyLit (.obj (.buf [] bk n c)) = true) ∧
  (∀ n c, emptyLit (.obj (.buf [] .other n c)) = false) ∧
  (∀ o, o.chars ≠ [] → emptyLit (.obj o) = false)

theorem templateImpl_proven : TemplateImplSpec := by
  refine ⟨fun t h => ?_, fun lit rest hl h => ?_, fun lit pre x l post hpre hpost hok => ⟨fun o hx => ?_,
    fun v hx hv => ?_, fun v hx h1 h2 => ?_⟩, fun e c => rfl, fun bk n c hb => ?_, fun n c => rfl, fun o ho => ?_⟩
  · simp [templateImpl, h]
  · have hlen : ¬ ((lit :: rest).length % 2 = 0 ∨ (lit :: rest).length < 1) := by simp; omega
    unfold templateImpl
    rw [if_neg hlen]
    simp only [templateItems_ok rest hl h, bind, Except.bind, pure, Except.pure]
    have hf : (((pairsOf rest).map (fun x => (idxVal x.1, if emptyLit x.2 then none else some x.2))).filter
        (fun x => x.2.isNone)).length = ((pairsOf rest).filter (fun x => emptyLit x.2)).length := by
      rw [List.filter_map, List.length_map]
      congr 2
      funext x
      simp only [Function.comp_apply]
      split <;> simp_all
    rw [hf, List.length_map]
  · subst hx
    exact templateImpl_at lit pre post _ l _ hpre hpost hok rfl
  · subst hx
    have hc : v < -2 ^ 63 ∨ v > 2 ^ 63 - 1 := by omega
    refine templateImpl_at lit pre post _ l _ hpre hpost hok ?_
    simp only [templateItems, asSsize, PY_SSIZE_T_MIN, PY_SSIZE_T_MAX, bind, Except.bind, hc, ↓reduceIte]
  · subst hx
    have hc : ¬ (v < -2 ^ 63 ∨ v > 2 ^ 63 - 1) := by omega
    refine templateImpl_at lit pre post _ l _ hpre hpost hok ?_
    simp only [templateItems, asSsize, PY_SSIZE_T_MIN, PY_SSIZE_T_MAX, bind, Except.bind, hc, h2, ↓reduceIte,
      throw, throwThe, MonadExceptOf.throw]
  · cases bk <;> simp_all [emptyLit, SObj.isBytes]
  · cases o with
    | str cs _ _ => cases cs <;> simp_all [emptyLit, SObj.chars]
    | buf bs _ _ _ => cases bs <;> simp_all [emptyLit, SObj.chars]
    | badbuf => simp [emptyLit, SObj.isBytes]
    | other => simp [emptyLit, SObj.isBytes]

/-- `compile_template` (`Modules/_sre/sre.c:1169-1223`): `re._compile_template(pattern, repl)` is
called; on `TypeError` only, a `str` subclass is retried as an exact `str` copy and any other buffer
exporter that is not exactly `bytes` as `bytes(repl)` (whose own failure propagates), and an exact
`str`, exact `bytes` or non-buffer keeps the `TypeError`; any other exception propagates; a result
that is not a template is `RuntimeError` naming its type. -/
def CompileTemplateSpec : Prop := ∀ (ct : SObj → Py CTOut) (o : SObj),
  (∀ t, ct o = .ok (.tpl t) → compileTemplate ct o = .ok t) ∧
  (∀ c, ct o = .ok (.other c) → compileTemplate ct o =
    .error (.named "RuntimeError" ("the result of compiling a replacement string is " ++ trunc 200 c))) ∧
  (∀ e, ct o = .error e → (∀ m, e ≠ .typeError m) → compileTemplate ct o = .error e) ∧
  (∀ m, ct o = .error (.typeError m) →
    (∀ cs c, o = .str cs false c → compileTemplate ct o = compileTemplate ct (mkStr cs)) ∧
    (∀ bs bk n c, o = .buf bs bk n c → bk ≠ .bytes → compileTemplate ct o = compileTemplate ct (mkBytes bs)) ∧
    (∀ c cp, o = .badbuf c cp → compileTemplate ct o = (do compileTemplate ct (mkBytes (← cp)))) ∧
    ((∀ cs c, o ≠ .str cs false c) → (∀ bs bk n c, o = .buf bs bk n c → bk = .bytes) →
      (∀ c cp, o ≠ .badbuf c cp) → compileTemplate ct o = .error (.typeError m)))

theorem compileTemplate_proven : CompileTemplateSpec := by
  intro ct o
  refine ⟨fun t h => ?_, fun c h => ?_, fun e h hn => ?_, fun m h => ⟨?_, ?_, ?_, ?_⟩⟩
  · simp [compileTemplate, h, bind, Except.bind, pure, Except.pure]
  · simp [compileTemplate, h, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
  · unfold compileTemplate
    rw [h]
    cases e with
    | typeError m => exact absurd rfl (hn m)
    | _ => rfl
  · intro cs c ho
    subst ho
    unfold compileTemplate
    rw [h]
    simp only [bind, Except.bind]
    conv => rhs; unfold compileTemplate
    cases hc : ct (mkStr cs) with
    | error e =>
      cases e <;> simp [hc, mkStr]
    | ok r => simp [hc]
  · intro bs bk n c ho hb
    subst ho
    unfold compileTemplate
    rw [h]
    simp only [bind, Except.bind, bne_iff_ne, ne_eq, hb, not_false_eq_true, if_true]
    conv => rhs; unfold compileTemplate
    cases hc : ct (mkBytes bs) with
    | error e =>
      cases e <;> simp [hc, mkBytes]
    | ok r => simp [hc]
  · intro c cp ho
    subst ho
    unfold compileTemplate
    rw [h]
    cases cp with
    | error e => rfl
    | ok bs =>
      simp only [bind, Except.bind]
      conv => rhs; unfold compileTemplate
      cases hc : ct (mkBytes bs) with
      | error e =>
        cases e <;> simp [hc, mkBytes]
      | ok r => simp [hc]
  · intro h1 h2 h3
    unfold compileTemplate
    rw [h]
    cases o with
    | str cs e c =>
      cases e with
      | false => exact absurd rfl (h1 cs c)
      | true => rfl
    | buf bs bk n c =>
      have := h2 bs bk n c rfl
      subst this
      rfl
    | badbuf c cp => exact absurd rfl (h3 c cp)
    | other => rfl


/-! ### `pattern_hash`, `pattern_richcompare` -/

/-- `pattern_hash` (`Modules/_sre/sre.c:3089-3111`): `hash(self.pattern)` raising propagates;
otherwise the 64-bit XOR of that hash, `Py_HashBuffer` of the code words, `flags`, `isbytes` and
the code size, with `-1` mapped to `-2`; so two patterns with the same flags, kind and code and
patterns of equal hash hash equally, and the hash is never `-1`. -/
def PatternHashSpec : Prop := ∀ (hb : List Nat → Int) (p : PatO) (hp : Py Int),
  (∀ e, hp = .error e → patternHash hb p hp = .error e) ∧
  (∀ h, hp = .ok h →
    patternHash hb p hp = .ok (if xor64 (xor64 (xor64 (xor64 h (hb (codeBytes p.code))) p.flags) p.isbytes)
        p.code.size = -1 then -2
      else xor64 (xor64 (xor64 (xor64 h (hb (codeBytes p.code))) p.flags) p.isbytes) p.code.size) ∧
    patternHash hb p hp ≠ .ok (-1) ∧
    ∀ q : PatO, q.flags = p.flags → q.isbytes = p.isbytes → q.code = p.code →
      patternHash hb q (.ok h) = patternHash hb p hp)

theorem patternHash_proven : PatternHashSpec := by
  intro hb p hp
  refine ⟨fun e h => by simp [patternHash, h, bind, Except.bind], fun h hh => ⟨?_, ?_, ?_⟩⟩
  · subst hh; rfl
  · subst hh
    simp only [patternHash, bind, Except.bind, pure, Except.pure, ne_eq, Except.ok.injEq]
    split <;> omega
  · intro q h1 h2 h3
    subst hh
    simp [patternHash, h1, h2, h3]

/-- `pattern_richcompare` (`Modules/_sre/sre.c:3114-3160`): only `==` and `!=` between two pattern
objects are implemented (`NotImplemented` otherwise); the same object is equal without looking at
its pattern; otherwise equal means same flags, kind and code words and then
`self.pattern == other.pattern` (identity first, which may raise), and `!=` is its negation. -/
def RichcompareSpec : Prop := ∀ (a : PatO) (b : Other) (op : CmpOp) (peq : Py Bool),
  (op ≠ .eq → op ≠ .ne → patternRichcompare a b op peq = .ok none) ∧
  patternRichcompare a .other op peq = .ok none ∧
  (∀ q : PatO, a.id = q.id →
    patternRichcompare a (.pat q) .eq peq = .ok (some true) ∧
    patternRichcompare a (.pat q) .ne peq = .ok (some false)) ∧
  (∀ q : PatO, a.id ≠ q.id → ¬ (a.flags = q.flags ∧ a.isbytes = q.isbytes ∧ a.code = q.code) →
    patternRichcompare a (.pat q) .eq peq = .ok (some false) ∧
    patternRichcompare a (.pat q) .ne peq = .ok (some true)) ∧
  (∀ q : PatO, a.id ≠ q.id → a.flags = q.flags → a.isbytes = q.isbytes → a.code = q.code →
    patternRichcompare a (.pat q) .eq peq = (fun x => some x) <$> peq ∧
    patternRichcompare a (.pat q) .ne peq = (fun x => some (!x)) <$> peq)

theorem patternRichcompare_proven : RichcompareSpec := by
  intro a b op peq
  refine ⟨fun h1 h2 => ?_, ?_, fun q hq => ?_, fun q hq hn => ?_, fun q hq h1 h2 h3 => ?_⟩
  · simp [patternRichcompare, h1, h2]
  · unfold patternRichcompare; split <;> rfl
  · simp [patternRichcompare, hq]
  · have : ¬ (a.flags = q.flags ∧ a.isbytes = q.isbytes ∧ a.code.size = q.code.size ∧ a.code = q.code) := by
      rintro ⟨x, y, _, z⟩; exact hn ⟨x, y, z⟩
    simp only [patternRichcompare, hq, if_false, ne_eq, reduceCtorEq, not_false_eq_true, and_self,
      not_true_eq_false, and_false, ↓reduceIte, bind, Except.bind, pure, Except.pure]
    constructor <;> (simp; try (intro x y _ z; exact absurd ⟨x, y, z⟩ hn))
  · simp only [patternRichcompare, hq, if_false, ne_eq, reduceCtorEq, not_false_eq_true, and_self,
      not_true_eq_false, and_false, ↓reduceIte, h1, h2, h3, true_and, bind, Except.bind, pure, Except.pure]
    constructor
    · cases peq <;> rfl
    · cases peq <;> rfl

/-! ### `_sre.compile`, `groupindex` -/

/-- One item of `code` (`Modules/_sre/sre.c:1654-1666` with `PyLong_AsUnsignedLong`): a negative
`int`, one past `unsigned long`, one past 32 bits, and a non-`int` are each refused with their own
message; every other value is the code word. -/
def CodeWordSpec : Prop :=
  (∀ v : Int, v < 0 → codeWord (.int v) = .error (.overflowError "can't convert negative value to unsigned int")) ∧
  (∀ v : Int, 2 ^ 64 ≤ v →
    codeWord (.int v) = .error (.overflowError "Python int too large to convert to C unsigned long")) ∧
  (∀ v : Int, 2 ^ 32 ≤ v → v < 2 ^ 64 →
    codeWord (.int v) = .error (.overflowError "regular expression code size limit exceeded")) ∧
  (∀ v : Int, 0 ≤ v → v < 2 ^ 32 → codeWord (.int v) = .ok v.toNat) ∧
  (∀ c, codeWord (.other c) = .error (.typeError "an integer is required"))

theorem codeWord_proven : CodeWordSpec := by
  refine ⟨fun v h => ?_, fun v h => ?_, fun v h1 h2 => ?_, fun v h1 h2 => ?_, fun c => rfl⟩ <;>
  · simp only [codeWord]
    repeat' split
    all_goals first | rfl | omega

/-- `_sre.compile` (`_sre_compile_impl`, `Modules/_sre/sre.c:1627-1710`, and its clinic wrapper):
`flags` (C `int`), `code` (a `list`), `groups` (`Py_ssize_t`), `groupindex` (a `dict`) and
`indexgroup` (a `tuple`) are checked in that order, then the code words in order, then the pattern
(`None` gives `isbytes = -1`, else `getstring` decides), then the validator; the pattern keeps the
`groupindex` dict only when it is not empty, and `indexgroup` only with it. So `p.groupindex` is a
live read-only view of that dict, or a new empty `dict`. -/
def SreCompileSpec : Prop := ∀ (id : Nat) (pattern : Option SObj) (flags : IArg) (code : Typed (List CodeItem))
    (groups : IArg) (gi : Typed (Nat × List (List Nat × Int))) (ig : Typed (List IGItem)),
  (∀ e, intArg flags = .error e → sreCompile id pattern flags code groups gi ig = .error e) ∧
  (∀ f cls, intArg flags = .ok f → code = .error cls →
    sreCompile id pattern flags code groups gi ig = .error (badArg "argument 'code'" "list" cls)) ∧
  (∀ f c e, intArg flags = .ok f → code = .ok c → ssizeArg groups = .error e →
    sreCompile id pattern flags code groups gi ig = .error e) ∧
  (∀ f c g cls, intArg flags = .ok f → code = .ok c → ssizeArg groups = .ok g → gi = .error cls →
    sreCompile id pattern flags code groups gi ig = .error (badArg "argument 'groupindex'" "dict" cls)) ∧
  (∀ f c g d cls, intArg flags = .ok f → code = .ok c → ssizeArg groups = .ok g → gi = .ok d →
    ig = .error cls →
    sreCompile id pattern flags code groups gi ig = .error (badArg "argument 'indexgroup'" "tuple" cls)) ∧
  (∀ f c g d t, intArg flags = .ok f → code = .ok c → ssizeArg groups = .ok g → gi = .ok d → ig = .ok t →
    (∀ e, c.mapM codeWord = .error e → sreCompile id pattern flags code groups gi ig = .error e) ∧
    (∀ w, c.mapM codeWord = .ok w →
      (∀ o e, pattern = some o → getstring o = .error e → sreCompile id pattern flags code groups gi ig = .error e) ∧
      ((∀ o, pattern = some o → (getstring o).toOption.isSome) →
        (∀ e, validate w.toArray g = .error e → sreCompile id pattern flags code groups gi ig = .error e) ∧
        (validate w.toArray g = .ok () →
          ∃ q, sreCompile id pattern flags code groups gi ig = .ok q ∧ q.flags = f ∧ q.code = w.toArray ∧
            q.groups = g.toNat ∧ q.pattern = pattern ∧
            (pattern = none → q.isbytes = -1) ∧
            (∀ o g', pattern = some o → getstring o = .ok g' → q.isbytes = if g'.isbytes then 1 else 0) ∧
            (d.2 = [] → patternGroupindex q = .newEmpty ∧ q.indexgroup = none) ∧
            (d.2 ≠ [] → patternGroupindex q = .proxy d.1 d.2 ∧ q.indexgroup = if t = [] then none else some t)))))

theorem sreCompile_proven : SreCompileSpec := by
  intro id pattern flags code groups gi ig
  refine ⟨fun e h => ?_, fun f cls h1 h2 => ?_, fun f c e h1 h2 h3 => ?_, fun f c g cls h1 h2 h3 h4 => ?_,
    fun f c g d cls h1 h2 h3 h4 h5 => ?_, fun f c g d t h1 h2 h3 h4 h5 => ⟨fun e he => ?_, fun w hw => ⟨?_, ?_⟩⟩⟩
  · simp [sreCompile, h, bind, Except.bind]
  · simp [sreCompile, h1, h2, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
  · simp [sreCompile, h1, h2, h3, bind, Except.bind, pure, Except.pure]
  · simp [sreCompile, h1, h2, h3, h4, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
  · simp [sreCompile, h1, h2, h3, h4, h5, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw]
  · simp [sreCompile, h1, h2, h3, h4, h5, he, bind, Except.bind, pure, Except.pure]
  · intro o e ho hg
    subst ho
    simp [sreCompile, h1, h2, h3, h4, h5, hw, hg, bind, Except.bind, pure, Except.pure]
  · intro hpat
    have hiso : ∃ ib : Int, (match pattern with
        | none => (pure (-1 : Int) : Py Int)
        | some o => do
          let g ← getstring o
          pure (if g.isbytes then 1 else 0)) = .ok ib ∧ (pattern = none → ib = -1) ∧
        (∀ o g', pattern = some o → getstring o = .ok g' → ib = if g'.isbytes then 1 else 0) := by
      cases pattern with
      | none => exact ⟨-1, rfl, fun _ => rfl, fun o g' h => by cases h⟩
      | some o =>
        have := hpat o rfl
        cases hg : getstring o with
        | error e => rw [hg] at this; simp [Except.toOption] at this
        | ok g' =>
          refine ⟨if g'.isbytes then 1 else 0, (by simp [hg, bind, Except.bind, pure, Except.pure]),
            (fun h => by cases h), ?_⟩
          intro o' g'' ho hg'
          cases ho; rw [hg] at hg'; cases hg'; rfl
    obtain ⟨ib, hib, hn, hs⟩ := hiso
    have base : sreCompile id pattern flags code groups gi ig = (do
        let ib ← (match pattern with
          | none => (pure (-1 : Int) : Py Int)
          | some o => do
            let g ← getstring o
            pure (if g.isbytes then 1 else 0))
        validate w.toArray g
        return (⟨id, pattern, f, w.toArray, g.toNat, if d.2.isEmpty then none else some d,
          if d.2.isEmpty ∨ t.isEmpty then none else some t, ib⟩ : PatO)) := by
      unfold sreCompile
      rw [h1, h2, h3, h4, h5]
      simp only [bind, Except.bind, pure, Except.pure, hw]
      cases pattern with
      | none => rfl
      | some o =>
        dsimp only
        cases getstring o <;> rfl
    constructor
    · intro e hv
      rw [base, hib]; simp [hv, bind, Except.bind]
    · intro hv
      refine ⟨⟨id, pattern, f, w.toArray, g.toNat, if d.2.isEmpty then none else some d,
          if d.2.isEmpty ∨ t.isEmpty then none else some t, ib⟩,
        (by rw [base, hib]; simp only [bind, Except.bind, hv, pure, Except.pure]), rfl, rfl, rfl, rfl, hn, hs, ?_, ?_⟩
      · intro hd; simp [patternGroupindex, hd]
      · intro hd
        have : d.2.isEmpty = false := by cases h : d.2 <;> simp_all
        refine ⟨by simp [patternGroupindex, this], ?_⟩
        simp only [this, Bool.false_eq_true, false_or]
        cases t <;> simp

/-! ### `Match` getters -/

/-- `Match.lastindex` and `Match.lastgroup` (`Modules/_sre/sre.c:2675-2696`): the index when the
engine set one (`>= 0`), else `None`; the name is the `indexgroup` item of that index when the
pattern has an `indexgroup` (named groups) and the index is inside it, else `None`. -/
def LastSpec : Prop := ∀ m : MObj,
  (0 ≤ m.lastindex → matchLastindex m = some m.lastindex) ∧
  (m.lastindex < 0 → matchLastindex m = none) ∧
  (m.pat.indexgroup = none → matchLastgroup m = none) ∧
  (∀ ig, m.pat.indexgroup = some ig → (m.lastindex < 0 ∨ ig.length ≤ m.lastindex) → matchLastgroup m = none) ∧
  (∀ ig, m.pat.indexgroup = some ig → 0 ≤ m.lastindex → m.lastindex < ig.length →
    matchLastgroup m = ig[m.lastindex.toNat]?.getD none)

theorem last_proven : LastSpec := by
  intro m
  refine ⟨fun h => by simp [matchLastindex, h], fun h => ?_, fun h => by simp [matchLastgroup, h],
    fun ig h hr => ?_, fun ig h h1 h2 => ?_⟩
  · simp only [matchLastindex]; rw [if_neg (by omega)]
  · simp only [matchLastgroup, h]; rw [if_neg (by omega)]
  · simp only [matchLastgroup, h]; rw [if_pos ⟨h1, h2⟩]; simp [List.getD_eq_getElem?_getD]

theorem gmStep_val (st : SSt) (i : Nat) (v : Int × Int) (h : gmStep st i = .ok v) : v = gmVal st i := by
  unfold gmStep at h
  unfold gmVal groupSet
  dsimp only at h
  split at h
  · rename_i hs
    split at h
    · cases h
    · cases h; rw [if_pos hs]
  · rename_i hs
    cases h; rw [if_neg hs]

theorem mapM_ok_eq {α β : Type} (f : α → Py β) (g : α → β) (hf : ∀ x v, f x = .ok v → v = g x) :
    ∀ (l : List α) (r : List β), l.mapM f = .ok r → r = l.map g
  | [], r, h => by cases h; rfl
  | x :: xs, r, h => by
    rw [List.mapM_cons] at h
    cases hx : f x with
    | error e => rw [hx] at h; cases h
    | ok v =>
      rw [hx] at h
      cases hr : xs.mapM f with
      | error e => simp only [hr, bind, Except.bind] at h; cases h
      | ok vs =>
        simp only [hr, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
        subst h
        rw [hf x v hx, mapM_ok_eq f g hf xs vs hr]
        rfl

/-- A match object `pattern_new_match` made: its marks are the span `(state->start, state->ptr)`,
then each group's `gmVal` (its two marks when set, `(-1, -1)` when not), and no `regs` yet. -/
theorem newMatch_marks {p : PatO} {s : State} {status : Int} {st : SSt} {m : MObj}
    (h : newMatch p s status st = .ok (some m)) :
    m.regs = none ∧ m.mark = ((st.start : Int), (st.ptr : Int)) :: (List.range p.groups).map (gmVal st) := by
  unfold newMatch at h
  split at h
  · simp only [bind, Except.bind] at h
    split at h
    · cases h
    · rename_i gm hgm
      simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at h
      subst h
      refine ⟨rfl, ?_⟩
      rw [groupMarks_eq] at hgm
      simp only [mapM_ok_eq (gmStep st) (gmVal st) (gmStep_val st) _ _ hgm]
  · split at h
    · cases h
    · cases h

/-- `Match.regs` (`match_regs_get` and `match_regs`, `Modules/_sre/sre.c:2699-2706`, `:2614-2636`,
with `_pair`, `:2574-2587`): item `i` of the tuple is `_pair` of group `i`'s two marks, start first;
the first access makes the tuple and caches it, and every later access returns that same object.
For a match `pattern_new_match` made, item 0 is `(start, end)` of the match and item `i + 1` is
group `i + 1`'s `(start, end)` when the group is set and `(-1, -1)` when it is not. -/
def RegsSpec : Prop :=
  (∀ i1 i2 : Int, pair i1 i2 = (i1, i2)) ∧
  ∀ m : MObj,
  (m.regs = none → matchRegsGet m = ((matchRegs m, false), { m with regs := some (matchRegs m) })) ∧
  (∀ r, m.regs = some r → matchRegsGet m = ((r, true), m)) ∧
  (matchRegs m).length = m.mark.length ∧
  (∀ (i : Nat) (a b : Int), m.mark[i]? = some (a, b) → (matchRegs m)[i]? = some (a, b)) ∧
  ((matchRegsGet (matchRegsGet m).2).1 = ((matchRegsGet m).1.1, true)) ∧
  (matchRegsGet (matchRegsGet m).2).2 = (matchRegsGet m).2 ∧
  (∀ p s status st, newMatch p s status st = .ok (some m) →
    (matchRegsGet m).1.1.length = p.groups + 1 ∧
    (matchRegsGet m).1.1[0]? = some ((st.start : Int), (st.ptr : Int)) ∧
    ∀ i < p.groups, (matchRegsGet m).1.1[i + 1]? = some
      (if groupSet st i then ((((markAt st (2 * i)).getD 0 : Nat) : Int), (((markAt st (2 * i + 1)).getD 0 : Nat) : Int))
       else ((-1 : Int), (-1 : Int))))

theorem regs_proven : RegsSpec := by
  refine ⟨fun _ _ => rfl, fun m => ⟨fun h => by simp [matchRegsGet, h], fun r h => by simp [matchRegsGet, h],
    by simp [matchRegs], fun i a b h => by simp [matchRegs, pair, h], ?_, ?_, ?_⟩⟩
  · cases h : m.regs <;> simp [matchRegsGet, h]
  · cases h : m.regs <;> simp [matchRegsGet, h]
  · intro p s status st hm
    obtain ⟨hr, hmk⟩ := newMatch_marks hm
    simp only [matchRegsGet, hr, matchRegs, hmk, pair]
    refine ⟨by simp, by simp, fun i hi => ?_⟩
    simp [List.getElem?_map, List.getElem?_range hi, gmVal]

/-- `Match.__repr__` (`match_repr`, `Modules/_sre/sre.c:2709-2722`): the span of group 0 and the
`repr` of the matched text cut to 50 characters, for a `str` and a bytes subject alike. -/
def MatchReprSpec : Prop := ∀ (m : MObj) (v : Val),
  getsliceByIndex m 0 = .ok (some v) →
  matchRepr m = .ok (asciiNats "<re.Match object; span=(" ++ decNats (m.mark.getD 0 (-1, -1)).1 ++
    asciiNats ", " ++ decNats (m.mark.getD 0 (-1, -1)).2 ++ asciiNats "), match=" ++
    (match v.o with
      | .str cs _ _ => PyLean.UnicodeObj.unicodeRepr cs
      | .buf bs _ _ _ => bytesRepr bs
      | _ => []).take 50 ++ asciiNats ">")

theorem matchRepr_proven : MatchReprSpec := by
  intro m v h
  simp only [matchRepr, h, bind, Except.bind, pure, Except.pure]
  obtain ⟨o, i⟩ := v
  cases o <;> rfl

/-! ### The case helpers -/

/-- `_sre.unicode_tolower` and `_sre.unicode_iscased` (`Modules/_sre/sre.c:450-455`, `:481-485`,
through `sre_lower_unicode`/`sre_upper_unicode`, `:173-181`): the argument goes through
`PyLong_AsInt` (C `int` range, `__index__`); on ASCII they agree with their ASCII twins
`_sre.ascii_tolower`/`_sre.ascii_iscased`; a value that is not a code point (negative, or at least
`0x110000`) is returned unchanged and is not cased. -/
def UnicodeCaseSpec : Prop :=
  (∀ a e, intArg a = .error e → unicodeTolowerF a = .error e ∧ unicodeIscasedF a = .error e) ∧
  (∀ v : Int, (v < -2 ^ 31 ∨ 2 ^ 31 - 1 < v) →
    unicodeTolowerF (.int v) = .error (.overflowError "Python int too large to convert to C int") ∧
    unicodeIscasedF (.int v) = .error (.overflowError "Python int too large to convert to C int")) ∧
  (∀ c : Nat, c < 128 → unicodeTolower c = asciiTolower c ∧ unicodeIscased c = asciiIscased c) ∧
  (∀ c : Int, -2 ^ 31 ≤ c → c ≤ 2 ^ 31 - 1 → (c < 0 ∨ 0x110000 ≤ c) →
    unicodeTolower c = c ∧ unicodeIscased c = false) ∧
  (∀ c : Nat, c < 0x110000 → unicodeTolower c = cInt (PyLean.UnicodeObj.toLowercase c))

theorem asciiAgree : ∀ c : Fin 128, unicodeTolower c.val = asciiTolower c.val ∧
    unicodeIscased c.val = asciiIscased c.val := by decide +kernel

theorem rec0 : PyLean.UnicodeObj.recordAt 0 = ⟨0, 0, 0, 0, 0, 0⟩ := by decide +kernel

theorem lower_out (ch : Nat) (h : 0x110000 ≤ ch) (h2 : ch < 2 ^ 32) :
    PyLean.UnicodeObj.toLowercase ch = ch ∧ PyLean.UnicodeObj.toUppercase ch = ch := by
  have hg : PyLean.UnicodeObj.gettyperecord ch = ⟨0, 0, 0, 0, 0, 0⟩ := by
    simp only [PyLean.UnicodeObj.gettyperecord]; rw [if_pos h, rec0]
  simp only [PyLean.UnicodeObj.toLowercase, PyLean.UnicodeObj.toUppercase, hg, PyLean.UnicodeObj.hasFlag,
    PyLean.UnicodeObj.addUCS4]
  constructor <;> (simp; omega)

theorem unicodeCase_proven : UnicodeCaseSpec := by
  refine ⟨fun a e h => ?_, fun v h => ?_, fun c hc => ?_, fun c h1 h2 h3 => ?_, fun c hc => ?_⟩
  · simp [unicodeTolowerF, unicodeIscasedF, h, bind, Except.bind]
  · have : v < -2147483648 ∨ 2147483647 < v := by omega
    simp [unicodeTolowerF, unicodeIscasedF, intArg, numberIndex, this, bind, Except.bind]
  · exact asciiAgree ⟨c, hc⟩
  · have hu : cUint c = (if c < 0 then c + 2 ^ 32 else c).toNat := by
      simp only [cUint]; split <;> omega
    have hr : 0x110000 ≤ cUint c ∧ cUint c < 2 ^ 32 := by rw [hu]; split <;> omega
    obtain ⟨hl, hup⟩ := lower_out (cUint c) hr.1 hr.2
    refine ⟨?_, ?_⟩
    · simp only [unicodeTolower, sreLowerUnicode]
      rw [hl]
      simp only [cInt, hu]
      split <;> split <;> omega
    · simp [unicodeIscased, sreLowerUnicode, sreUpperUnicode, hl, hup]
  · have : cUint (c : Int) = c := by simp only [cUint]; omega
    simp [unicodeTolower, sreLowerUnicode, this]

end PyLean.TextLibs.Re.Sre
