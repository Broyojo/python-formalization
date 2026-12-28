import PyLean.PyIO.BufCReadOps

/-! Which raw calls `_bufferedreader_read_generic` (Modules/_io/bufferedio.c:1800-1891) makes, with
which sizes, and which answer ends the read. -/

namespace PyLean.PyIO

open PyLean

namespace BC2

/-- One call `raw.readinto(b)` with `len(b) = k`, logged: the raw afterwards and its answer. -/
def ask (r : Raw) (k : Int) : Raw × RRes := (r.enter (.readinto k)).1.readinto k.toNat

/-- `cs` lists calls of `raw.readinto` one after another, each with the size asked for and the answer
that the raw stream gives to it; `r'` is the raw stream after the last one. -/
def Answers : Raw → List (Int × RRes) → Raw → Prop
  | r, [], r' => r' = r
  | r, c :: cs, r' => (ask r c.1).2 = c.2 ∧ Answers (ask r c.1).1 cs r'

/-- The bytes that an answer stored. -/
def ansBytes : RRes → List Nat
  | .data d => d
  | _ => []

/-- The answers after which the read goes on: at least one byte, or an exception with `errno`
`EINTR`. `None`, no byte, any other exception and an answer that is no count end it. -/
def goesOn : RRes → Bool
  | .data d => !d.isEmpty
  | .exc _ eno mro => trapEintr eno mro
  | _ => false

/-- The bytes that the calls `cs` gave, in order. -/
def gotBytes (cs : List (Int × RRes)) : List Nat := (cs.map fun c => ansBytes c.2).flatten
/-- Their number. -/
def got (cs : List (Int × RRes)) : Int := (gotBytes cs).length

/-- Of the bytes that `cs` gave, those that came when fewer than `size` were missing of `need`:
they lie in the buffer of the object. -/
def late (size : Int) : Int → List (Int × RRes) → Int
  | _, [] => 0
  | need, c :: cs =>
    (if need < size then ((ansBytes c.2).length : Int) else 0) + late size (need - (ansBytes c.2).length) cs

/-- The size of the next call after `cs`: while a whole buffer or more is missing, all the whole
buffers that fit in what is missing; then the room that is left in the object's buffer. -/
def nextSize (size need : Int) (cs : List (Int × RRes)) : Int :=
  let missing := need - got cs
  if size ≤ missing then size * (missing / size) else size - late size need cs

/-- What the last answer makes of the read, with the bytes `out` so far, if they are too few. -/
def stopWith (out : List Nat) (k : Int) : RRes → Py Val
  | .none => .ok (if out = [] then .none else .bytes out)
  | .exc e _ _ => .error e
  | .wrong => .error (osError "raw readinto() failed")
  | .bad v => .error (if InSsize v then
      osError s!"raw readinto() returned invalid length {v} (should have been between 0 and {k})"
      else osError "raw readinto() failed")
  | _ => .ok (.bytes out)

/-- The result of a read that still needs `need` bytes after `out`, from the calls `cs` it made. -/
def outcome (need : Int) (out : List Nat) (cs : List (Int × RRes)) : Py Val :=
  if need ≤ got cs then .ok (.bytes (out ++ (gotBytes cs).take need.toNat))
  else match cs.getLast? with
    | some c => stopWith (out ++ gotBytes cs) c.1 c.2
    | none => .ok (.bytes out)

/-- The calls of a read that needs `need` bytes beyond those read ahead:
* a call is made only while bytes are missing, with the size `nextSize`;
* the call after it is made only if the answer had a byte or was the exception with `EINTR`;
* the last call either completes the `need` bytes or has an answer that ends the read. -/
def CallsFor (size need : Int) (cs : List (Int × RRes)) : Prop :=
  (∀ pre c post, cs = pre ++ c :: post →
    got pre < need ∧ c.1 = nextSize size need pre ∧ (post ≠ [] → goesOn c.2 = true)) ∧
  (got cs < need → ∃ pre c, cs = pre ++ [c] ∧ goesOn c.2 = false)

/-! ### One call -/

theorem ask_kept (r : Raw) (k : Int) (h : r.hooks = []) : RawKept r (ask r k).1 := by
  unfold ask Raw.enter Raw.readinto
  by_cases hc : r.closed = true
  · simp only [hc, if_true]
    exact ⟨rfl, h, by simp [hc], rfl, fun _ h => h, Nat.le_refl _⟩
  · simp only [hc]
    rcases hrs : r.rs with _ | ⟨x, t⟩
    · refine ⟨rfl, h, by simp at hc; simp [hc], rfl, ?_, ?_⟩ <;> simp [hrs]
    · cases x <;> refine ⟨rfl, h, by simp at hc; simp [hc], rfl, ?_, ?_⟩ <;> simp [hrs] <;> intro x hx <;> exact .inr hx

theorem ask_log (r : Raw) (k : Int) : (ask r k).1.log = r.log ++ [.readinto k] := by
  unfold ask Raw.enter Raw.readinto
  by_cases hc : r.closed = true
  · simp [hc]
  · rcases hrs : r.rs with _ | ⟨x, t⟩
    · simp [hc]
    · cases x <;> simp [hc]

theorem ask_data (r : Raw) (k : Int) (d : List Nat) (h : (ask r k).2 = .data d) : d.length ≤ k.toNat := by
  unfold ask Raw.enter Raw.readinto at h
  by_cases hc : r.closed = true
  · simp [hc] at h
  · rcases hrs : r.rs with _ | ⟨x, t⟩
    · simp [hc, hrs] at h; subst h; simp; omega
    · cases x <;> simp [hc, hrs] at h
      subst h; simp; omega

theorem ask_count (r : Raw) (k : Int) (n : Nat) : (ask r k).2 ≠ .count n := by
  unfold ask Raw.enter Raw.readinto
  by_cases hc : r.closed = true
  · simp [hc]
  · rcases hrs : r.rs with _ | ⟨x, t⟩
    · simp [hc]
    · cases x <;> simp [hc]

theorem ask_bad (r : Raw) (k v : Int) (h : (ask r k).2 = .bad v) : .bad v ∈ r.rs := by
  unfold ask Raw.enter Raw.readinto at h
  by_cases hc : r.closed = true
  · simp [hc] at h
  · rcases hrs : r.rs with _ | ⟨x, t⟩
    · simp [hc, hrs] at h
    · cases x <;> simp [hc, hrs] at h
      subst h; simp

theorem ask_eintr (r : Raw) (k : Int) (e : PyExc) (eno : Option Nat) (mro : List String) (h : (ask r k).2 = .exc e eno mro)
    (ht : trapEintr eno mro = true) : (ask r k).1.rs.length < r.rs.length := by
  unfold ask Raw.enter Raw.readinto at h ⊢
  by_cases hc : r.closed = true
  · simp [hc] at h
    obtain ⟨-, rfl, -⟩ := h
    simp [trapEintr] at ht
  · rcases hrs : r.rs with _ | ⟨x, t⟩
    · simp [hc, hrs] at h
    · cases x <;> simp [hc, hrs] at h ⊢

theorem answers_append : ∀ (cs ds : List (Int × RRes)) (r r' r'' : Raw), Answers r cs r' → Answers r' ds r'' → Answers r (cs ++ ds) r''
  | [], _, _, _, _, h, g => by cases h; exact g
  | c :: cs, ds, r, r', r'', h, g => ⟨h.1, answers_append cs ds _ r' r'' h.2 g⟩

/-- `_bufferedreader_raw_read` (:1622-1670) as it hands an answer back. -/
def handed (k : Int) : RRes → Py (Int × List Nat)
  | .data d => .ok ((d.length : Int), d)
  | .none => .ok (-2, [])
  | .count n => .ok ((n : Int), [])
  | .exc e _ _ => .error e
  | .wrong => .error (osError "raw readinto() failed")
  | .bad v => .error (if InSsize v then
      osError s!"raw readinto() returned invalid length {v} (should have been between 0 and {k})"
      else osError "raw readinto() failed")

/-- One raw read is any number of calls answered by `EINTR` and one other call, all of the same size. -/
theorem rawRead_asks (m : Int) (gen : Option Nat) (len : Int) (hm : len ≤ m) (R : CH) : ∀ (fuel : Nat) (s : BufS),
    s.rawNull = false → s.raw.hooks = [] → (∀ x ∈ s.raw.rs, Honest m x) → 0 ≤ len →
    (gen = none ∨ gen = some s.bufGen) → s.raw.rs.length < fuel →
    ∃ es a r ab, (∀ c ∈ es, c.1 = len ∧ goesOn c.2 = true ∧ ansBytes c.2 = []) ∧ Answers s.raw (es ++ [(len, a)]) r ∧
      RawKept s.raw r ∧ (∀ d, a = .data d → (d.length : Int) ≤ len) ∧ (∀ e eno mro, a = .exc e eno mro → trapEintr eno mro = false) ∧
      (∀ n, a ≠ .count n) ∧
      rawRead none gen len fuel R s = ({ s with raw := r, absPos := ab }, handed len a) := by
  intro fuel
  induction fuel with
  | zero => intro s _ _ _ _ _ h; omega
  | succ fuel ih =>
    intro s hn hh ho hl hg hf
    have key := onRaw_nohook (.readinto len) (fun r => r.readinto len.toNat) R s hn hh
    have h0 : ¬ len < 0 := by omega
    have hk := ask_kept s.raw len hh
    have hkey : onRaw (.readinto len) (fun r => r.readinto len.toNat) R s = ({ s with raw := (ask s.raw len).1 }, .ok (ask s.raw len).2) := key
    unfold rawRead
    have hnn : ((none : Option Int) = some 0) = False := by simp
    simp only [hnn, if_false, h0, bind_def, pure_apply, hkey]
    rcases ha : (ask s.raw len).2 with d | n | _ | v | _ | ⟨e, eno, mro⟩
    · -- bytes
      have hs : staleStore gen d R { s with raw := (ask s.raw len).1 } = ({ s with raw := (ask s.raw len).1 }, .ok ()) := by
        unfold staleStore
        rcases hg with rfl | rfl <;> simp
      refine ⟨[], .data d, (ask s.raw len).1, if d.length > 0 ∧ s.absPos ≠ -1 then s.absPos + d.length else s.absPos,
        by simp, ⟨ha, rfl⟩, hk, ?_, by simp, by simp, ?_⟩
      · intro d' hd'; cases hd'; have := ask_data _ _ _ ha; omega
      · simp only [bind_def, nullAccess_none, hs]
        by_cases hd : d.length > 0
        · by_cases ha : s.absPos ≠ -1 <;> simp [hd, ha, mod, bind_def, pure_apply, handed]
        · simp [hd, pure_apply, handed]
    · exact absurd ha (ask_count _ _ _)
    · exact ⟨[], .none, _, s.absPos, by simp, ⟨ha, rfl⟩, hk, by simp, by simp, by simp, rfl⟩
    · have hv : v < 0 ∨ v > len := (ho _ (ask_bad _ _ _ ha)).imp id (by intro (h : m < v); omega)
      refine ⟨[], .bad v, _, s.absPos, by simp, ⟨ha, rfl⟩, hk, by simp, by simp, by simp, ?_⟩
      by_cases hi : InSsize v
      · simp only [hi, hv, decide_true, Bool.not_true, Bool.false_eq_true, if_false, if_true, handed]; rfl
      · simp only [hi, decide_false, Bool.not_false, if_true, if_false, handed]; rfl
    · exact ⟨[], .wrong, _, s.absPos, by simp, ⟨ha, rfl⟩, hk, by simp, by simp, by simp, rfl⟩
    · by_cases ht : trapEintr eno mro = true
      · obtain ⟨es, a, r, ab, h1, h2, h3, h4, h5, h6, h7⟩ := ih { s with raw := (ask s.raw len).1 } hn hk.hooks
          (fun x hx => ho x (hk.rs x hx)) hl hg (by have := ask_eintr _ _ _ _ _ ha ht; dsimp only; omega)
        refine ⟨(len, .exc e eno mro) :: es, a, r, ab, ?_, ⟨ha, h2⟩, hk.trans h3, h4, h5, h6, ?_⟩
        · intro c hc
          rcases List.mem_cons.1 hc with rfl | hc
          · exact ⟨rfl, ht, rfl⟩
          · exact h1 c hc
        · simp only [ht, if_true, h7]
      · refine ⟨[], .exc e eno mro, _, s.absPos, by simp, ⟨ha, rfl⟩, hk, by simp, ?_, by simp, ?_⟩
        · intro e' eno' mro' h; cases h; simpa using ht
        · simp only [ht]; rfl

/-! ### The two loops as one -/

/-- `CallsFor` step by step: `need` is what is missing and `f` how much is in the object's buffer. -/
def Runs (size : Int) : Int → Int → List (Int × RRes) → Prop
  | need, _, [] => need ≤ 0
  | need, f, c :: cs =>
    0 < need ∧ c.1 = (if size ≤ need then size * (need / size) else size - f) ∧
    if goesOn c.2 then
      Runs size (need - (ansBytes c.2).length) (if size ≤ need then 0 else f + (ansBytes c.2).length) cs
    else cs = []

theorem got_nil : got [] = 0 := rfl
theorem got_cons (c : Int × RRes) (cs : List (Int × RRes)) : got (c :: cs) = (ansBytes c.2).length + got cs := by
  simp [got, gotBytes]
theorem gotBytes_append (a b : List (Int × RRes)) : gotBytes (a ++ b) = gotBytes a ++ gotBytes b := by simp [gotBytes]
theorem got_append (a b : List (Int × RRes)) : got (a ++ b) = got a + got b := by simp [got, gotBytes_append]

theorem runs_calls (size : Int) (hs : 0 < size) : ∀ (cs : List (Int × RRes)) (need f : Int), (size ≤ need → f = 0) → Runs size need f cs →
    (∀ pre c post, cs = pre ++ c :: post → got pre < need ∧
      c.1 = (if size ≤ need - got pre then size * ((need - got pre) / size) else size - (f + late size need pre)) ∧
      (post ≠ [] → goesOn c.2 = true)) ∧
    (got cs < need → ∃ pre c, cs = pre ++ [c] ∧ goesOn c.2 = false)
  | [], need, f, _, h => by
    refine ⟨fun pre c post h => by simp at h, fun h' => ?_⟩
    have h : need ≤ 0 := h
    rw [got_nil] at h'; omega
  | c :: cs, need, f, hf, h => by
    obtain ⟨h1, h2, h3⟩ := h
    by_cases hg : goesOn c.2 = true
    · rw [if_pos hg] at h3
      have hf' : size ≤ need - ((ansBytes c.2).length : Int) → (if size ≤ need then 0 else f + ((ansBytes c.2).length : Int)) = 0 := by
        intro h; rw [if_pos (by omega)]
      obtain ⟨ih1, ih2⟩ := runs_calls size hs cs _ _ hf' h3
      refine ⟨?_, ?_⟩
      · intro pre c' post he
        rcases pre with _ | ⟨p, pre⟩
        · obtain ⟨rfl, rfl⟩ : c = c' ∧ cs = post := by simpa using he
          refine ⟨by rw [got_nil]; exact h1, ?_, fun _ => hg⟩
          rw [h2, got_nil]; simp [late]
        · obtain ⟨rfl, rfl⟩ : c = p ∧ cs = pre ++ c' :: post := by simpa using he
          obtain ⟨a1, a2, a3⟩ := ih1 pre c' post rfl
          refine ⟨by rw [got_cons]; omega, ?_, a3⟩
          rw [a2, got_cons]
          have e : need - (((ansBytes c.2).length : Int) + got pre) = need - ((ansBytes c.2).length : Int) - got pre := by omega
          rw [e]
          by_cases hc : size ≤ need - ((ansBytes c.2).length : Int) - got pre
          · rw [if_pos hc, if_pos hc]
          · rw [if_neg hc, if_neg hc, late]
            by_cases hn : size ≤ need
            · rw [if_pos hn, if_neg (by omega), hf hn]; omega
            · rw [if_neg hn, if_pos (by omega)]; omega
      · intro hlt
        rw [got_cons] at hlt
        obtain ⟨pre, c', rfl, hc'⟩ := ih2 (by omega)
        exact ⟨c :: pre, c', rfl, hc'⟩
    · rw [if_neg hg] at h3
      subst h3
      refine ⟨?_, fun _ => ⟨[], c, rfl, by simpa using hg⟩⟩
      intro pre c' post he
      rcases pre with _ | ⟨p, pre⟩
      · obtain ⟨rfl, rfl⟩ : c = c' ∧ [] = post := by simpa using he
        refine ⟨by rw [got_nil]; exact h1, ?_, fun h => absurd rfl h⟩
        rw [h2, got_nil]; simp [late]
      · simp at he

theorem runs_callsFor (size need : Int) (hs : 0 < size) (cs : List (Int × RRes)) (h : Runs size need 0 cs) : CallsFor size need cs := by
  obtain ⟨a, b⟩ := runs_calls size hs cs need 0 (fun _ => rfl) h
  refine ⟨fun pre c post he => ?_, b⟩
  obtain ⟨h1, h2, h3⟩ := a pre c post he
  exact ⟨h1, by rw [h2]; simp [nextSize], h3⟩

/-- Calls that `EINTR` answers change nothing. -/
theorem runs_eintr (size need f : Int) (h0 : 0 < need) (hf : size ≤ need → f = 0) (cs : List (Int × RRes)) (k : Int)
    (hk : k = (if size ≤ need then size * (need / size) else size - f)) (h : Runs size need f cs) :
    ∀ es : List (Int × RRes), (∀ c ∈ es, c.1 = k ∧ goesOn c.2 = true ∧ ansBytes c.2 = []) → Runs size need f (es ++ cs)
  | [], _ => h
  | c :: es, he => by
    obtain ⟨h1, h2, h3⟩ := he c (by simp)
    refine ⟨h0, h1.trans hk, ?_⟩
    rw [if_pos h2, h3]
    have e : (if size ≤ need then 0 else f + (([] : List Nat).length : Int)) = f := by
      by_cases hn : size ≤ need
      · rw [if_pos hn, hf hn]
      · rw [if_neg hn]; simp
    rw [e]
    simpa using runs_eintr size need f h0 hf cs k hk h es (fun c hc => he c (List.mem_cons_of_mem _ hc))

theorem eintr_got (k : Int) : ∀ es : List (Int × RRes), (∀ c ∈ es, c.1 = k ∧ goesOn c.2 = true ∧ ansBytes c.2 = []) → gotBytes es = []
  | [], _ => rfl
  | c :: es, he => by
    have h := eintr_got k es (fun c hc => he c (List.mem_cons_of_mem _ hc))
    have h2 := (he c (by simp)).2.2
    simp only [gotBytes, List.map_cons, List.flatten_cons, h2, List.nil_append]
    exact h

theorem outcome_append (need : Int) (out : List Nat) (es cs : List (Int × RRes)) (h : got es ≤ need)
    (hc : cs ≠ [] ∨ need = got es) : outcome need out (es ++ cs) = outcome (need - got es) (out ++ gotBytes es) cs := by
  have hg : got es = ((gotBytes es).length : Int) := rfl
  unfold outcome
  by_cases hn : need ≤ got (es ++ cs)
  · have hn' : need - got es ≤ got cs := by rw [got_append] at hn; omega
    rw [if_pos hn, if_pos hn', gotBytes_append, List.append_assoc]
    congr 3
    rw [List.take_append, List.take_of_length_le (by omega)]
    congr 2; omega
  · have hn' : ¬ need - got es ≤ got cs := by rw [got_append] at hn; omega
    have hcs : cs ≠ [] := by
      rcases hc with h | h
      · exact h
      · rintro rfl; rw [got_nil] at hn'; omega
    rw [if_neg hn, if_neg hn', gotBytes_append, List.append_assoc, List.getLast?_append]
    obtain ⟨c, hc⟩ : ∃ c, cs.getLast? = some c := by
      cases hx : cs.getLast? with
      | none => exact absurd (List.getLast?_eq_none_iff.1 hx) hcs
      | some c => exact ⟨c, rfl⟩
    rw [hc]; rfl

theorem runs_ne (size need f : Int) (h0 : 0 < need) (cs : List (Int × RRes)) (h : Runs size need f cs) : cs ≠ [] := by
  rintro rfl; have h : need ≤ 0 := h; omega

/-- The loop that reads whole blocks (:1831-1850). -/
theorem blocks_asks (m : Int) (R : CH) : ∀ (fuel : Nat) (s : BufS) (rem : Int) (out : List Nat),
    Quiet m s → 0 ≤ rem → rem ≤ m → rem.toNat < fuel →
    ∃ r a cs, RawKept s.raw r ∧ Answers s.raw cs r ∧
      ((genericBlocks fuel rem out R s = ({ s with raw := r, absPos := a }, .ok (rem - got cs, out ++ gotBytes cs, none)) ∧
          0 ≤ rem - got cs ∧ rem - got cs < s.size ∧
          ∀ ds, Runs s.size (rem - got cs) 0 ds → Runs s.size rem 0 (cs ++ ds)) ∨
       (∃ x y v, genericBlocks fuel rem out R s = ({ s with raw := r, absPos := a }, .ok (x, y, some v)) ∧
          Runs s.size rem 0 cs ∧ outcome rem out cs = .ok v) ∨
       (∃ e, genericBlocks fuel rem out R s = ({ s with raw := r, absPos := a }, .error e) ∧
          Runs s.size rem 0 cs ∧ outcome rem out cs = .error e)) := by
  intro fuel
  induction fuel with
  | zero => intro s rem out _ _ _ h; omega
  | succ fuel ih =>
    intro s rem out q h0 hrm hf
    have hs := q.size
    unfold genericBlocks
    by_cases hr : rem > 0
    · by_cases hsz : s.size ≤ rem
      · -- whole blocks are missing
        have hmb : minusLastBlock s rem R s = (s, .ok (s.size * (rem / s.size))) := by
          unfold minusLastBlock
          have h1 := Int.emod_add_mul_ediv rem s.size
          rcases q.mask with h | h
          · rw [if_neg (by simp [h]), if_neg (by omega), Int.tdiv_eq_ediv_of_nonneg h0]; rfl
          · by_cases hm : s.mask = 0
            · rw [if_neg (by simp [hm]), if_neg (by omega), Int.tdiv_eq_ediv_of_nonneg h0]; rfl
            · rw [if_pos hm, h, pure_apply]; congr 2; omega
        have hd1 : 1 ≤ rem / s.size := (Int.le_ediv_iff_mul_le hs).2 (by omega)
        have hb0 : 0 < s.size * (rem / s.size) := Int.mul_pos hs (by omega)
        have hb1 : s.size * (rem / s.size) ≤ rem := Int.mul_ediv_self_le (by omega)
        generalize hbk : s.size * (rem / s.size) = k at hmb hb0 hb1
        obtain ⟨es, a, r, ab, h1, h2, h3, h4, h5, h6, h7⟩ := rawRead_asks m none k (by omega) R (fuelOf s) s q.raw q.hooks q.honest
          (by omega) (.inl rfl) (fuel_rs s)
        have hge : gotBytes es = [] := eintr_got k es h1
        have hge' : got es = 0 := by unfold got; rw [hge]; rfl
        have hrun : ∀ ds, Runs s.size rem 0 ds → Runs s.size rem 0 (es ++ ds) := fun ds hd =>
          runs_eintr s.size rem 0 hr (fun _ => rfl) ds k (by rw [if_pos hsz, hbk]) hd es h1
        have hout : ∀ c, outcome rem out (es ++ [c]) = outcome rem out [c] := fun c => by
          rw [outcome_append rem out es [c] (by omega) (.inl (by simp)), hge, hge']; simp
        have hkz : ¬ k = 0 := by omega
        simp only [hr, if_true, bind_def, get_apply, hmb, hkz, if_false, h7]
        have stop : goesOn a = false → Runs s.size rem 0 (es ++ [(k, a)]) := fun hg =>
          hrun _ ⟨hr, by rw [if_pos hsz, hbk], by rw [hg]; simp⟩
        have hnot : ansBytes a = [] → ¬ rem ≤ got [(k, a)] := fun h => by rw [got_cons, got_nil]; simp only [h]; simp; omega
        rcases a with d | n | _ | v | _ | ⟨e, eno, mro⟩
        · by_cases hd0 : d = []
          · subst hd0
            refine ⟨r, ab, _, h3, h2, .inr (.inl ⟨rem, out, .bytes out, by simp [handed, pure_apply], stop rfl, ?_⟩)⟩
            rw [hout, outcome, if_neg (hnot rfl)]; simp [stopWith, gotBytes, ansBytes]
          · have hlen : 0 < d.length := List.length_pos_iff.2 hd0
            have hc : ¬ ((d.length : Int) = 0 ∨ (d.length : Int) = -2) := by omega
            have hdk := h4 d rfl
            simp only [handed, hc, if_false, pad_self]
            have hk' : Kept s { s with raw := r, absPos := ab } := ⟨rfl, h3, rfl⟩
            have hg1 : goesOn (.data d) = true := by simp [goesOn, hd0]
            have hgb : gotBytes (es ++ [(k, .data d)]) = d := by rw [gotBytes_append, hge]; simp [gotBytes, ansBytes]
            have hgl : got (es ++ [(k, .data d)]) = d.length := by unfold got; rw [hgb]
            have hstep : ∀ ds, Runs s.size (rem - d.length) 0 ds → Runs s.size rem 0 ((es ++ [(k, .data d)]) ++ ds) := by
              intro ds hd
              rw [List.append_assoc]
              refine hrun _ ⟨hr, by rw [if_pos hsz, hbk], ?_⟩
              rw [hg1, if_pos rfl, if_pos hsz]; exact hd
            obtain ⟨r2, a2, cs, k2, an, hh⟩ := ih { s with raw := r, absPos := ab } (rem - d.length) (out ++ d) (hk'.quiet q)
              (by omega) (by omega) (by omega)
            have hoa : cs ≠ [] ∨ rem - (d.length : Int) = 0 → outcome rem out ((es ++ [(k, .data d)]) ++ cs) = outcome (rem - d.length) (out ++ d) cs := by
              intro hc
              rw [outcome_append rem out _ cs (by rw [hgl]; omega) (hc.imp id (by rw [hgl]; omega)), hgb, hgl]
            have hne : Runs s.size (rem - d.length) 0 cs → cs ≠ [] ∨ rem - (d.length : Int) = 0 := by
              intro hr'
              by_cases hz : rem - (d.length : Int) = 0
              · exact .inr hz
              · exact .inl (runs_ne _ _ _ (by omega) cs hr')
            refine ⟨r2, a2, (es ++ [(k, .data d)]) ++ cs, h3.trans k2, answers_append _ _ _ _ _ h2 an, ?_⟩
            rcases hh with ⟨e1, e2, e3, e4⟩ | ⟨x, y, v, e1, e2, e3⟩ | ⟨e, e1, e2, e3⟩
            · refine .inl ⟨?_, ?_, ?_, ?_⟩
              · rw [e1, got_append, hgl, gotBytes_append, hgb, List.append_assoc]; congr 3; omega
              · rw [got_append, hgl]; omega
              · rw [got_append, hgl]; dsimp only at e3; omega
              · intro ds hd
                rw [List.append_assoc]
                refine hstep _ (e4 ds ?_)
                rw [got_append, hgl] at hd
                rwa [Int.sub_sub]
            · exact .inr (.inl ⟨x, y, v, e1, hstep _ e2, by rw [hoa (hne e2)]; exact e3⟩)
            · exact .inr (.inr ⟨e, e1, hstep _ e2, by rw [hoa (hne e2)]; exact e3⟩)
        · exact absurd rfl (h6 n)
        · refine ⟨r, ab, _, h3, h2, .inr (.inl ⟨rem, out, if out = [] then .none else .bytes out, ?_, stop rfl, ?_⟩)⟩
          · by_cases ho : out = []
            · simp [handed, ho, pure_apply]
            · have : 0 < out.length := List.length_pos_iff.2 ho
              simp [handed, ho, this, pure_apply]
          · rw [hout, outcome, if_neg (hnot rfl)]; simp [stopWith, gotBytes, ansBytes]
        · refine ⟨r, ab, _, h3, h2, .inr (.inr ⟨_, by simp only [handed]; rfl, stop rfl, ?_⟩)⟩
          rw [hout, outcome, if_neg (hnot rfl)]; simp [stopWith]
        · refine ⟨r, ab, _, h3, h2, .inr (.inr ⟨_, by simp only [handed]; rfl, stop rfl, ?_⟩)⟩
          rw [hout, outcome, if_neg (hnot rfl)]; simp [stopWith]
        · refine ⟨r, ab, _, h3, h2, .inr (.inr ⟨_, by simp only [handed]; rfl, stop (h5 _ _ _ rfl), ?_⟩)⟩
          rw [hout, outcome, if_neg (hnot rfl)]; simp [stopWith]
      · obtain ⟨r0, hm, hm0, hmn, hmz⟩ := block_facts m s q rem h0 R
        have hz : r0 = 0 := by
          unfold minusLastBlock at hm
          rcases q.mask with h | h
          · rw [if_neg (by simp [h]), if_neg (by omega), Int.tdiv_eq_ediv_of_nonneg h0, Int.ediv_eq_zero_of_lt h0 (by omega), pure_apply] at hm
            simpa using hm.symm
          · by_cases hk : s.mask = 0
            · omega
            · rw [if_pos hk, h, Int.emod_eq_of_lt h0 (by omega), pure_apply] at hm
              simpa using hm.symm
        subst hz
        refine ⟨s.raw, s.absPos, [], .refl q.hooks, rfl, .inl ⟨?_, by simpa [got_nil] using h0, by rw [got_nil]; omega, ?_⟩⟩
        · simp only [hr, if_true, bind_def, get_apply, hm, pure_apply]; simp [gotBytes, got_nil]
        · intro ds hd; rw [got_nil, Int.sub_zero] at hd; exact hd
    · refine ⟨s.raw, s.absPos, [], .refl q.hooks, rfl, .inl ⟨?_, by simpa [got_nil] using h0, by rw [got_nil]; omega, ?_⟩⟩
      · simp [hr, pure_apply, gotBytes, got_nil]
      · intro ds hd; rw [got_nil, Int.sub_zero] at hd; exact hd

/-- The loop that reads through the buffer (:1858-1884). -/
theorem fill_asks (m : Int) (R : CH) : ∀ (fuel : Nat) (s : BufS) (rem : Int) (out : List Nat),
    Quiet m s → 0 ≤ rem → rem.toNat < fuel → 0 ≤ s.pos → s.readEnd = s.pos → rem + s.pos ≤ s.size → rem < s.size →
    ∃ w cs, Answers s.raw cs w.raw ∧ Runs s.size rem s.pos cs ∧ genericFill fuel rem out R s = (w, outcome rem out cs) := by
  intro fuel
  induction fuel with
  | zero => intro s rem out _ _ h; omega
  | succ fuel ih =>
    intro s rem out q h0 hf hp he hsz hlt
    have hs := q.size
    have hv : validRead s = true := by simp [validRead, q.readable]; omega
    unfold genericFill
    by_cases hr : rem > 0
    · have hc : rem > 0 ∧ s.readEnd < s.size := by omega
      simp only [bind_def, get_apply]
      rw [if_pos hc]
      simp only [bind_def]
      obtain ⟨es, a, r, ab, h1, h2, h3, h4, h5, h6, h7⟩ := rawRead_asks m (some s.bufGen) (s.size - s.readEnd) (by have := q.max; omega) R
        (fuelOf s) s q.raw q.hooks q.honest (by omega) (.inr rfl) (fuel_rs s)
      have hbp : bufPtr s s.readEnd = none := by simp [bufPtr, q.buf]
      have hge : gotBytes es = [] := eintr_got _ es h1
      have hge' : got es = 0 := by unfold got; rw [hge]; rfl
      have hns : ¬ s.size ≤ rem := by omega
      have hrun : ∀ ds, Runs s.size rem s.pos ds → Runs s.size rem s.pos (es ++ ds) := fun ds hd =>
        runs_eintr s.size rem s.pos hr (fun h => absurd h hns) ds _ (by rw [if_neg hns, he]) hd es h1
      have hout : ∀ c, outcome rem out (es ++ [c]) = outcome rem out [c] := fun c => by
        rw [outcome_append rem out es [c] (by omega) (.inl (by simp)), hge, hge']; simp
      have stop : goesOn a = false → Runs s.size rem s.pos (es ++ [(s.size - s.readEnd, a)]) := fun hg =>
        hrun _ ⟨hr, by rw [if_neg hns, he], by rw [hg]; simp⟩
      have hnot : ansBytes a = [] → ¬ rem ≤ got [(s.size - s.readEnd, a)] := fun h => by
        rw [got_cons, got_nil]; simp only [h]; simp; omega
      have hfill : fillBuffer R s = (match handed (s.size - s.readEnd) a with
          | .error e => ({ s with raw := r, absPos := ab }, .error e)
          | .ok (n, d) => if n ≤ 0 then ({ s with raw := r, absPos := ab }, .ok n) else
              ({ s with raw := r, absPos := ab, buffer := writeAt s.buffer s.readEnd.toNat d, readEnd := s.readEnd + n, rawPos := s.readEnd + n }, .ok n)) := by
        unfold fillBuffer
        simp only [bind_def, get_apply, hv, if_true, hbp, h7]
        cases handed (s.size - s.readEnd) a with
        | error e => rfl
        | ok p =>
          obtain ⟨n, d⟩ := p
          by_cases hn : n ≤ 0
          · simp only [hn, if_true]; rfl
          · simp only [hn, if_false]; rfl
      rw [hfill]
      rcases a with d | n | _ | v | _ | ⟨e, eno, mro⟩
      · by_cases hd0 : d = []
        · subst hd0
          refine ⟨{ s with raw := r, absPos := ab }, _, h2, stop rfl, ?_⟩
          rw [hout, outcome, if_neg (hnot rfl)]; simp [stopWith, gotBytes, ansBytes, handed, pure_apply]
        · have hlen : 0 < d.length := List.length_pos_iff.2 hd0
          have hdk := h4 d rfl
          have hbl := q.len
          have hsl := slice_writeAt s.buffer d s.readEnd.toNat
          have hwl : (writeAt s.buffer s.readEnd.toNat d).length = s.buffer.length := by simp [writeAt]; omega
          have hn : ¬ ((d.length : Int) ≤ 0) := by omega
          have hc2 : ¬ ((d.length : Int) = 0 ∨ (d.length : Int) = -2) := by omega
          simp only [handed, hn, if_false, hc2, bufCopy, bind_def, get_apply]
          have hbp : bufPtr { s with raw := r, absPos := ab, buffer := writeAt s.buffer s.readEnd.toNat d, readEnd := s.readEnd + d.length, rawPos := s.readEnd + d.length } s.pos = none := by simp [bufPtr, q.buf]
          simp only [hbp, nullAccess_none, mod]
          have hg1 : goesOn (.data d) = true := by simp [goesOn, hd0]
          have hgb : gotBytes (es ++ [(s.size - s.readEnd, .data d)]) = d := by rw [gotBytes_append, hge]; simp [gotBytes, ansBytes]
          have hgl : got (es ++ [(s.size - s.readEnd, .data d)]) = d.length := by unfold got; rw [hgb]
          have hstep : ∀ ds, Runs s.size (rem - d.length) (s.pos + d.length) ds → Runs s.size rem s.pos ((es ++ [(s.size - s.readEnd, .data d)]) ++ ds) := by
            intro ds hd
            rw [List.append_assoc]
            refine hrun _ ⟨hr, by rw [if_neg hns, he], ?_⟩
            rw [hg1, if_pos rfl, if_neg hns]; exact hd
          by_cases hm : (d.length : Int) < rem
          · have hmin : min (d.length : Int) rem = d.length := by omega
            have hrem : ¬ (rem - (d.length : Int) = 0) := by omega
            simp only [hmin, hrem, if_false]
            have hsd : slice (writeAt s.buffer s.readEnd.toNat d) s.pos.toNat (d.length : Int).toNat = d := by
              rw [← he, hsl _ (by omega) (by omega)]; simp
            simp only [hsd]
            have hk' : Kept s { s with raw := r, absPos := ab, buffer := writeAt s.buffer s.readEnd.toNat d, readEnd := s.readEnd + d.length, rawPos := s.readEnd + d.length, pos := s.pos + d.length } :=
              ⟨rfl, h3, hwl⟩
            obtain ⟨w, cs, k1, k2, k3⟩ := ih _ (rem - d.length) (out ++ d) (hk'.quiet q) (by omega) (by omega)
              (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
            refine ⟨w, (es ++ [(s.size - s.readEnd, .data d)]) ++ cs, answers_append _ _ _ _ _ h2 k1, hstep _ k2, ?_⟩
            rw [k3, outcome_append rem out _ cs (by rw [hgl]; omega) (.inl (runs_ne _ _ _ (by omega) cs k2)), hgb, hgl]
          · have hmin : min (d.length : Int) rem = rem := by omega
            simp only [hmin, Int.sub_self, if_true, pure_apply]
            have hsd : slice (writeAt s.buffer s.readEnd.toNat d) s.pos.toNat rem.toNat = d.take rem.toNat := by
              rw [← he, hsl _ (by omega) (by omega)]
            refine ⟨{ s with raw := r, absPos := ab, buffer := writeAt s.buffer s.readEnd.toNat d, readEnd := s.readEnd + d.length, rawPos := s.readEnd + d.length, pos := s.pos + rem }, _, h2, by simpa using hstep [] (show _ ≤ _ by omega), ?_⟩
            rw [outcome, if_pos (by rw [hgl]; omega), hgb, hsd]
      · exact absurd rfl (h6 n)
      · refine ⟨{ s with raw := r, absPos := ab }, _, h2, stop rfl, ?_⟩
        rw [hout, outcome, if_neg (hnot rfl)]
        by_cases ho : out = []
        · simp [stopWith, gotBytes, ansBytes, handed, pure_apply, ho]
        · have : 0 < out.length := List.length_pos_iff.2 ho
          simp [stopWith, gotBytes, ansBytes, handed, pure_apply, ho, this]
      · refine ⟨{ s with raw := r, absPos := ab }, _, h2, stop rfl, ?_⟩
        rw [hout, outcome, if_neg (hnot rfl)]; simp [stopWith, handed]
      · refine ⟨{ s with raw := r, absPos := ab }, _, h2, stop rfl, ?_⟩
        rw [hout, outcome, if_neg (hnot rfl)]; simp [stopWith, handed]
      · refine ⟨{ s with raw := r, absPos := ab }, _, h2, stop (h5 _ _ _ rfl), ?_⟩
        rw [hout, outcome, if_neg (hnot rfl)]; simp [stopWith, handed]
    · have hz : rem = 0 := by omega
      refine ⟨s, [], rfl, show rem ≤ 0 by omega, ?_⟩
      simp [bind_def, get_apply, pure_apply, hz, outcome, got_nil]

/-- For every quiet raw stream (as in `GenericOf`), a read of `n` bytes with fewer read ahead: the
calls `cs` of `raw.readinto` after the flush, which are all the callbacks there are, and the result
that their answers give. -/
def GenericCallsOf (f : Int → BM Val) : Prop :=
  ∀ (m n : Int) (R : CH) (s t : BufS), s.hasBuf = true → 0 ≤ readahead s → readahead s < n → n ≤ m →
    allocBytes n = .ok () →
    (s.writable = true ∧ flushRewind R (passed s) = (t, .ok ()) ∨ s.writable = false ∧ t = passed s) →
    Quiet m t →
    ∃ w cs, Answers t.raw cs w.raw ∧ w.raw.log = t.raw.log ++ cs.map (fun c => .readinto c.1) ∧
      CallsFor t.size (n - ahead s) cs ∧
      f n R s = (w, outcome (n - ahead s) (aheadBytes s) cs)

theorem answers_log : ∀ (cs : List (Int × RRes)) (r r' : Raw), Answers r cs r' → r'.log = r.log ++ cs.map (fun c => .readinto c.1)
  | [], _, _, h => by cases h; simp
  | c :: cs, r, r', h => by rw [answers_log cs _ _ h.2, ask_log]; simp

theorem tail_asks (m rem : Int) (out : List Nat) (R : CH) (t : BufS) (q : Quiet m t) (h0 : 0 ≤ rem) (hm : rem ≤ m) :
    ∃ w cs, Answers t.raw cs w.raw ∧ Runs t.size rem 0 cs ∧ genericTail rem out R t = (w, outcome rem out cs) := by
  have k0 : Kept t { t with readEnd := -1 } := ⟨rfl, .refl q.hooks, rfl⟩
  obtain ⟨r, a, cs, hk, an, h⟩ := blocks_asks m R (fuelOf { t with readEnd := -1 } + rem.toNat) _ rem out (k0.quiet q) h0 hm
    (by unfold fuelOf; omega)
  unfold genericTail
  simp only [bind_def, get_apply, resetRead, mod]
  rcases h with ⟨h, e1, e2, e3⟩ | ⟨x, y, v, h, e1, e2⟩ | ⟨e, h, e1, e2⟩
  · rw [h]
    have k2 : Kept t { t with raw := r, absPos := a, pos := 0, rawPos := 0, readEnd := 0 } := ⟨rfl, hk, rfl⟩
    obtain ⟨w, ds, f1, f2, f3⟩ := fill_asks m R (fuelOf { t with raw := r, absPos := a, pos := 0, rawPos := 0, readEnd := 0 } + (rem - got cs).toNat)
      _ (rem - got cs) (out ++ gotBytes cs) (k2.quiet q) e1 (by unfold fuelOf; omega) (Int.le_refl _) rfl
      (by dsimp only at e2 ⊢; omega) (by dsimp only at e2 ⊢; omega)
    refine ⟨w, cs ++ ds, answers_append _ _ _ _ _ an f1, e3 ds f2, ?_⟩
    rw [outcome_append rem out cs ds (by omega) ?_]
    · exact f3
    · by_cases hz : rem = got cs
      · exact .inr hz
      · exact .inl (runs_ne _ _ _ (by omega) ds f2)
  · rw [h]; exact ⟨_, cs, an, e1, by rw [e2]; rfl⟩
  · rw [h]; exact ⟨_, cs, an, e1, by rw [e2]⟩

theorem generic_calls : GenericCallsOf readGeneric := by
  intro m n R s t hb h0 h hm ha hf q
  have hah : (ahead s : Int) = readahead s := by unfold ahead; omega
  have hrun : readGeneric n R s = genericTail (n - ahead s) (aheadBytes s) R t := by
    rw [generic_run n R s hb h0 h ha]
    rcases hf with ⟨hw, hf⟩ | ⟨hw, rfl⟩
    · simp only [hw, if_true, bind_def, hf]
    · simp only [hw, Bool.false_eq_true, if_false]
  obtain ⟨w, cs, an, ru, e⟩ := tail_asks m (n - ahead s) (aheadBytes s) R t q (by omega) (by omega)
  exact ⟨w, cs, an, answers_log cs _ _ an, runs_callsFor _ _ q.size cs ru, by rw [hrun, e]⟩

def GenericCallsSpec : Prop := GenericCallsOf readGeneric
theorem genericCallsSpec_proven : GenericCallsSpec := generic_calls

/-! ### The statement leaves no choice of calls or result -/

theorem calls_unique (size need : Int) : ∀ (cs ds pre : List (Int × RRes)) (r r1 r2 : Raw), Answers r cs r1 → Answers r ds r2 →
    CallsFor size need (pre ++ cs) → CallsFor size need (pre ++ ds) → cs = ds
  | [], [], _, _, _, _, _, _, _, _ => rfl
  | [], d :: ds, pre, _, _, _, _, _, h, g => by
    have h1 := (g.1 pre d ds rfl).1
    obtain ⟨p, c, he, hc⟩ := h.2 (by simpa using h1)
    rw [List.append_nil] at he; subst he
    have := (g.1 p c (d :: ds) (by simp)).2.2 (by simp)
    rw [hc] at this; cases this
  | c :: cs, [], pre, _, _, _, _, _, h, g => by
    have h1 := (h.1 pre c cs rfl).1
    obtain ⟨p, d, he, hc⟩ := g.2 (by simpa using h1)
    rw [List.append_nil] at he; subst he
    have := (h.1 p d (c :: cs) (by simp)).2.2 (by simp)
    rw [hc] at this; cases this
  | c :: cs, d :: ds, pre, r, r1, r2, a1, a2, h, g => by
    have e1 := (h.1 pre c cs rfl).2.1
    have e2 := (g.1 pre d ds rfl).2.1
    obtain ⟨k, a⟩ := c
    obtain ⟨k', a'⟩ := d
    dsimp only at e1 e2
    obtain rfl : k = k' := e1.trans e2.symm
    obtain rfl : a = a' := a1.1.symm.trans a2.1
    rw [calls_unique size need cs ds (pre ++ [(k, a)]) _ r1 r2 a1.2 a2.2 (by simpa using h) (by simpa using g)]

theorem answers_unique : ∀ (cs : List (Int × RRes)) (r r1 r2 : Raw), Answers r cs r1 → Answers r cs r2 → r1 = r2
  | [], _, _, _, h, g => by cases h; cases g; rfl
  | _ :: cs, _, _, _, h, g => answers_unique cs _ _ _ h.2 g.2

theorem genericCalls_only {f : Int → BM Val} (h : GenericCallsOf f) (m n : Int) (R : CH) (s t : BufS) (hb : s.hasBuf = true)
    (h0 : 0 ≤ readahead s) (h1 : readahead s < n) (hm : n ≤ m) (ha : allocBytes n = .ok ())
    (hf : s.writable = true ∧ flushRewind R (passed s) = (t, .ok ()) ∨ s.writable = false ∧ t = passed s) (q : Quiet m t) :
    (f n R s).1.raw = (readGeneric n R s).1.raw ∧ (f n R s).2 = (readGeneric n R s).2 := by
  obtain ⟨w, cs, a1, -, a2, a3⟩ := h m n R s t hb h0 h1 hm ha hf q
  obtain ⟨v, ds, b1, -, b2, b3⟩ := generic_calls m n R s t hb h0 h1 hm ha hf q
  obtain rfl := calls_unique t.size _ cs ds [] _ _ _ a1 b1 a2 b2
  rw [a3, b3]
  exact ⟨answers_unique cs _ _ _ a1 b1, rfl⟩

end BC2

end PyLean.PyIO
