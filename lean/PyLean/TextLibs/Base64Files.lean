import PyLean.TextLibs.Base64Laws

/-!
`base64.encode` and `base64.decode` on files: which writes are made, and what is left when a read, a conversion or a
write fails.

A file here is any object of any world whose `read` hands out the next bytes, as many as it likes, and whose `write` takes
note of what it is given. The bodies on every other object are `EncodeBody` and `DecodeBody` of Base64Spec.lean. `fuel`
bounds the passes of a loop; the statements hold for every `fuel` above the length of the input, so they also say that
the loops end.
-/

namespace PyLean.TextLibs.Base64

open PyLean PyLean.TextLibs.Binascii
open PyLean.CoreLibs.Functools.Eff (EM Ref raise tryE lift bind_run pure_run raise_run ite_run tryE_run lift_run)

variable {σ : Type}

/-- What the end of the input does: `none` gives `b''`, `some e` raises. -/
def atEnd (stop : Option PyExc) : Py Val :=
  match stop with
  | none => .ok (.bytes [])
  | some e => .error e

/-- `input.read(n)`: `src s` are the bytes the file still gives before its end or its failure. A read gives at least one
of them and at most `n`, so short reads are allowed anywhere. -/
def Reads (W : BWorld σ) (input : Val) (src : σ → List Nat) (out : σ → List (List Nat)) (stop : Option PyExc) : Prop :=
  ∀ (n : Nat) (s : σ), 0 < n →
    (src s = [] → ∃ s', W.read input n s = (atEnd stop, s') ∧ src s' = [] ∧ out s' = out s) ∧
    (src s ≠ [] → ∃ k s', 0 < k ∧ k ≤ n ∧ W.read input n s = (.ok (.bytes ((src s).take k)), s') ∧
      src s' = (src s).drop k ∧ out s' = out s)

/-- `input.readline()`: `src s` are the lines still to come. -/
def ReadsLines (W : BWorld σ) (input : Val) (src : σ → List (List Nat)) (out : σ → List (List Nat))
    (stop : Option PyExc) : Prop :=
  ∀ s : σ, ∃ s', src s' = (src s).tail ∧ out s' = out s ∧ W.readline input s = (match src s with
    | [] => atEnd stop
    | l :: _ => .ok (.bytes l), s')

/-- `output.write(b)`: `out s` are the arguments of the calls so far, and call number `k` raises `e` when
`wr k = some e`. -/
def Writes {α : Type} (W : BWorld σ) (output : Val) (src : σ → α) (out : σ → List (List Nat))
    (wr : Nat → Option PyExc) : Prop :=
  ∀ (b : List Nat) (s : σ), ∃ s', src s' = src s ∧ out s' = out s ++ [b] ∧
    W.write output (.bytes b) s = (match wr (out s).length with
      | none => .ok ()
      | some e => .error e, s')

/-- The outcome and the writes from call number `k` on, for the values to write: one call for each, up to the first
failure of a value or a call. A failed value is not written; a failed call was made. -/
def runItems (wr : Nat → Option PyExc) (stop : Option PyExc) : Nat → List (Py (List Nat)) → Py Unit × List (List Nat)
  | _, [] => (match stop with | none => .ok () | some e => .error e, [])
  | _, .error e :: _ => (.error e, [])
  | k, .ok b :: r =>
    match wr k with
    | some e => (.error e, [b])
    | none => ((runItems wr stop (k + 1) r).1, b :: (runItems wr stop (k + 1) r).2)

/-- When reading fails, the bytes of an unfinished line are lost. -/
def whole (stop : Option PyExc) (d : List Nat) : List Nat :=
  match stop with
  | none => d
  | some _ => d.take (d.length / 57 * 57)

/-- `encode`: one write for each 57 bytes of the input, its base64 and a newline, whatever the sizes of the reads. After a
failed write the bytes of the later lines are still unread. -/
def EncodeFileLaw : Prop :=
  ∀ (σ : Type) (W : BWorld σ) (input output : Val) (src : σ → List Nat) (out : σ → List (List Nat)) (stop : Option PyExc)
    (wr : Nat → Option PyExc) (fuel : Nat) (s : σ),
    Reads W input src out stop → Writes W output src out wr → (∀ x ∈ src s, x < 256) → (src s).length < fuel →
    let r := runItems wr stop (out s).length ((pieces (whole stop (src s))).map fun d => .ok (line64 d))
    ∃ s', encodeE W fuel input output s = (r.1, s') ∧ out s' = out s ++ r.2 ∧
      (stop = none → src s' = (src s).drop (57 * r.2.length))

/-- `decode`: one write for each line, what `a2b_base64` gives for it with the default options, up to the first empty
line. -/
def DecodeFileLaw : Prop :=
  ∀ (σ : Type) (W : BWorld σ) (input output : Val) (src out : σ → List (List Nat)) (stop : Option PyExc)
    (wr : Nat → Option PyExc) (fuel : Nat) (s : σ),
    ReadsLines W input src out stop → Writes W output src out wr → (src s).length < fuel →
    let r := runItems wr (if [] ∈ src s then none else stop) (out s).length
      (((src s).takeWhile (· ≠ [])).map (dec64 b64Alpha false true [] false))
    ∃ s', decodeE W fuel input output s = (r.1, s') ∧ out s' = out s ++ r.2

theorem truth_bytes (W : BWorld σ) (l : List Nat) (s : σ) : W.truth (.bytes l) s = (.ok (!l.isEmpty), s) :=
  W.truth_v _ s rfl

/-- The inner loop fills the line to 57 bytes, or ends or fails with the input. -/
theorem fill_run (W : BWorld σ) (input : Val) (src : σ → List Nat) (out : σ → List (List Nat)) (stop : Option PyExc)
    (hr : Reads W input src out stop) : ∀ (f : Nat) (acc : List Nat) (s : σ), acc.length ≤ 57 → (src s).length < f →
    ∃ s', out s' = out s ∧ src s' = (src s).drop (57 - acc.length) ∧ whileE (fillPass W input) f (.bytes acc) s =
      (match (generalizing := false) stop with
        | none => .ok (.bytes (acc ++ (src s).take (57 - acc.length)))
        | some e => if acc.length + (src s).length < 57 then .error e
          else .ok (.bytes (acc ++ (src s).take (57 - acc.length))), s') := by
  intro f
  induction f with
  | zero => intro acc s _ h; omega
  | succ f ih =>
    intro acc s ha hf
    by_cases hl : acc.length = 57
    · refine ⟨s, rfl, by simp [hl], ?_⟩
      have h1 : ¬ ((acc.length : Int) < 57) := by omega
      have h2 : ¬ (acc.length + (src s).length < 57) := by omega
      simp only [whileE, fillPass, bind_run, W.len_bytes, ite_run, h1, h2, if_false, pure_run]
      cases stop <;> simp [hl]
    · have h1 : ((acc.length : Int) < 57) := by omega
      have e1 : (57 - (acc.length : Int)) = ((57 - acc.length : Nat) : Int) := by omega
      by_cases hs : src s = []
      · obtain ⟨s', h, h2, h3⟩ := (hr (57 - acc.length) s (by omega)).1 hs
        refine ⟨s', h3, by simp [h2, hs], ?_⟩
        simp only [whileE, fillPass, bind_run, W.len_bytes, ite_run, h1, if_true, e1, h, atEnd]
        cases stop with
        | none => simp [truth_bytes, pure_run, hs]
        | some e => simp [hs]; omega
      · obtain ⟨k, s1, hk, hk2, h, h2, h3⟩ := (hr (57 - acc.length) s (by omega)).2 hs
        have hp := List.length_pos_iff.2 hs
        have ne : ((src s).take k).isEmpty = false := by
          rw [List.isEmpty_eq_false_iff, ne_eq, List.take_eq_nil_iff]
          rintro (h | h)
          · omega
          · exact hs h
        have len1 : (acc ++ (src s).take k).length = acc.length + min k (src s).length := by simp
        obtain ⟨s', h4, h5, h6⟩ := ih (acc ++ (src s).take k) s1 (by omega) (by rw [h2]; simp; omega)
        refine ⟨s', h4.trans h3, ?_, ?_⟩
        · rw [h5, h2, List.drop_drop, len1]
          by_cases hm : k ≤ (src s).length
          · congr 1; omega
          · rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)]
        · have step : whileE (fillPass W input) (f + 1) (.bytes acc) s =
              whileE (fillPass W input) f (.bytes (acc ++ (src s).take k)) s1 := by
            simp only [whileE, fillPass, bind_run, W.len_bytes, ite_run, h1, if_true, e1, h, truth_bytes, ne, Bool.not_false,
              W.iadd_bytes, pure_run]
          have e2 : acc ++ (src s).take k ++ (src s1).take (57 - (acc ++ (src s).take k).length) =
              acc ++ (src s).take (57 - acc.length) := by
            rw [h2, len1, List.append_assoc, List.append_cancel_left_eq]
            by_cases hm : k ≤ (src s).length
            · rw [show 57 - acc.length = k + (57 - (acc.length + min k (src s).length)) by omega, List.take_add]
            · rw [List.drop_eq_nil_of_le (by omega), List.take_nil, List.append_nil, List.take_of_length_le (by omega),
                List.take_of_length_le (by omega)]
          have e3 : (acc ++ (src s).take k).length + (src s1).length = acc.length + (src s).length := by
            rw [len1, h2, List.length_drop]; omega
          rw [step, h6, e2, e3]

theorem pieces_cons (d : List Nat) (h : d ≠ []) : pieces d = d.take 57 :: pieces (d.drop 57) := by
  rw [pieces, dif_neg h]

theorem pieces_whole (stop : Option PyExc) (d : List Nat) (h : d ≠ []) (h2 : stop = none ∨ 57 ≤ d.length) :
    pieces (whole stop d) = d.take 57 :: pieces (whole stop (d.drop 57)) := by
  have hp := List.length_pos_iff.2 h
  cases stop with
  | none => exact pieces_cons d h
  | some e =>
    have h3 : 57 ≤ d.length := h2.resolve_left (by simp)
    have h4 : whole (some e) d ≠ [] := by
      simp only [whole, ne_eq, List.take_eq_nil_iff, not_or]
      exact ⟨by omega, h⟩
    rw [pieces_cons _ h4]
    simp only [whole, List.take_take, List.drop_take, List.length_drop]
    rw [show min 57 (d.length / 57 * 57) = 57 by omega, show d.length / 57 * 57 - 57 = (d.length - 57) / 57 * 57 by omega]

theorem encodeFileLaw_proven : EncodeFileLaw := by
  intro σ W input output src out stop wr fuel s hr hw hb hf
  have main : ∀ (f : Nat) (s : σ), (∀ x ∈ src s, x < 256) → (src s).length < f → (src s).length < fuel →
      let r := runItems wr stop (out s).length ((pieces (whole stop (src s))).map fun d => .ok (line64 d))
      ∃ s', whileE (encodePass W fuel input output) f () s = (r.1, s') ∧ out s' = out s ++ r.2 ∧
        (stop = none → src s' = (src s).drop (57 * r.2.length)) := by
    intro f
    induction f with
    | zero => intro s _ h _; omega
    | succ f ih =>
      intro s hb hf hF
      by_cases hs : src s = []
      · obtain ⟨s', h, h2, h3⟩ := (hr 57 s (by omega)).1 hs
        have h' : W.read input 57 s = (atEnd stop, s') := h
        have e : pieces (whole stop (src s)) = [] := by
          rw [hs]; cases stop <;> simp [whole, pieces]
        simp only [e, List.map_nil, runItems]
        refine ⟨s', ?_, by simp [h3], by simp [h2, hs]⟩
        simp only [whileE, encodePass, bind_run, h', atEnd]
        cases stop with
        | none => simp [truth_bytes, pure_run]
        | some e => rfl
      · obtain ⟨k, s1, hk, hk2, h, h2, h3⟩ := (hr 57 s (by omega)).2 hs
        have h' : W.read input 57 s = (.ok (.bytes ((src s).take k)), s1) := h
        have hp := List.length_pos_iff.2 hs
        have ne : ((src s).take k).isEmpty = false := by
          rw [List.isEmpty_eq_false_iff, ne_eq, List.take_eq_nil_iff]
          rintro (h | h)
          · omega
          · exact hs h
        have len1 : ((src s).take k).length = min k (src s).length := by simp
        obtain ⟨s2, h4, h5, h6⟩ := fill_run W input src out stop hr fuel ((src s).take k) s1 (by omega)
          (by rw [h2, List.length_drop]; omega)
        have e2 : (src s).take k ++ (src s1).take (57 - ((src s).take k).length) = (src s).take 57 := by
          rw [h2, len1]
          by_cases hm : k ≤ (src s).length
          · conv => rhs; rw [show 57 = k + (57 - min k (src s).length) by omega, List.take_add]
          · rw [List.drop_eq_nil_of_le (by omega), List.take_nil, List.append_nil, List.take_of_length_le (by omega),
              List.take_of_length_le (by omega)]
        have e3 : ((src s).take k).length + (src s1).length = (src s).length := by rw [len1, h2, List.length_drop]; omega
        have e4 : src s2 = (src s).drop 57 := by
          rw [h5, h2, List.drop_drop, len1]
          by_cases hm : k ≤ (src s).length
          · congr 1; omega
          · rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)]
        rw [e2, e3] at h6
        by_cases hc : stop = none ∨ 57 ≤ (src s).length
        · have h7 : whileE (fillPass W input) fuel (.bytes ((src s).take k)) s1 = (.ok (.bytes ((src s).take 57)), s2) := by
            rw [h6]
            cases stop with
            | none => rfl
            | some e =>
              have : 57 ≤ (src s).length := hc.resolve_left (by simp)
              simp only [if_neg (show ¬ (src s).length < 57 by omega)]
          have hline : b2aBase64E W (.bytes ((src s).take 57)) none none none none s2 =
              (.ok (line64 ((src s).take 57)), s2) := by
            have := b2aB64_eq ((src s).take 57) (fun x hx => hb x (List.mem_of_mem_take hx)) true
            simp only [b2aBase64E, bind_run, W.buffer_bytes, optE, pure_run, now_run]
            exact congrArg (·, s2) this
          obtain ⟨s3, h8, h9, h10⟩ := hw (line64 ((src s).take 57)) s2
          rw [h4, h3] at h9 h10
          rw [pieces_whole stop _ hs hc]
          simp only [List.map_cons, runItems]
          cases hwr : wr (out s).length with
          | some e =>
            refine ⟨s3, ?_, by simp [h9], by simp [h8, e4]⟩
            simp only [whileE, encodePass, bind_run, h', truth_bytes, ne, Bool.not_false, if_true, h7, hline, h10, hwr]
          | none =>
            obtain ⟨s4, h11, h12, h13⟩ := ih s3 (by rw [h8, e4]; exact fun x hx => hb x (List.mem_of_mem_drop hx))
              (by rw [h8, e4, List.length_drop]; omega) (by rw [h8, e4, List.length_drop]; omega)
            have e5 : (out s3).length = (out s).length + 1 := by rw [h9]; simp
            rw [h8, e4, e5] at h11 h12 h13
            refine ⟨s4, ?_, ?_, fun h => ?_⟩
            · simp only [whileE, encodePass, bind_run, h', truth_bytes, ne, Bool.not_false, if_true, h7, hline, h10, hwr, pure_run]
              exact h11
            · rw [h12, h9]; simp
            · rw [h13 h, List.drop_drop, List.length_cons]; congr 1; omega
        · obtain ⟨e, rfl⟩ := Option.ne_none_iff_exists'.1 (fun h => hc (Or.inl h))
          have hlt : (src s).length < 57 := by
            rcases Nat.lt_or_ge (src s).length 57 with h | h
            · exact h
            · exact absurd (Or.inr h) hc
          have e6 : pieces (whole (some e) (src s)) = [] := by
            simp only [whole, show (src s).length / 57 * 57 = 0 by omega, List.take_zero]; rw [pieces]; rfl
          simp only [e6, List.map_nil, runItems]
          refine ⟨s2, ?_, by simp [h4, h3], by simp⟩
          simp only [if_pos hlt] at h6
          simp only [whileE, encodePass, bind_run, h', truth_bytes, ne, Bool.not_false, if_true, h6]
  exact main fuel s hb hf hf

theorem decodeFileLaw_proven : DecodeFileLaw := by
  intro σ W input output src out stop wr fuel s hr hw hf
  have main : ∀ (f : Nat) (s : σ), (src s).length < f →
      let r := runItems wr (if [] ∈ src s then none else stop) (out s).length
        (((src s).takeWhile (· ≠ [])).map (dec64 b64Alpha false true [] false))
      ∃ s', whileE (decodePass W input output) f () s = (r.1, s') ∧ out s' = out s ++ r.2 := by
    intro f
    induction f with
    | zero => intro s h; omega
    | succ f ih =>
      intro s hf
      obtain ⟨s1, h1, h2, h3⟩ := hr s
      cases hs : src s with
      | nil =>
        rw [hs] at h3
        simp only [List.takeWhile_nil, List.map_nil, runItems, List.not_mem_nil, if_false]
        refine ⟨s1, ?_, by simp [h2]⟩
        simp only [whileE, decodePass, bind_run, h3, atEnd]
        cases stop with
        | none => simp [truth_bytes, pure_run]
        | some e => rfl
      | cons l ls =>
        rw [hs] at h3
        by_cases hl : l = []
        · subst hl
          refine ⟨s1, ?_, by simp [h2, runItems]⟩
          simp [whileE, decodePass, bind_run, h3, truth_bytes, pure_run, runItems]
        · have ne : l.isEmpty = false := by simpa using hl
          have hd : a2bBase64E W (.bytes l) none none none none none s1 = (dec64 b64Alpha false true [] false l, s1) := by
            simp only [a2bBase64E, bind_run, asciiBuf_text W _ _ (Or.inl rfl), optE, alphaE, pure_run, now_run]
            exact congrArg (·, s1) (dec64_default l)
          have mem : ([] ∈ l :: ls) = ([] ∈ ls) := by simp [Ne.symm hl]
          have tw : (l :: ls).takeWhile (· ≠ []) = l :: ls.takeWhile (· ≠ []) := by simp [hl]
          simp only [mem, tw, List.map_cons]
          cases hb : dec64 b64Alpha false true [] false l with
          | error e =>
            simp only [runItems]
            refine ⟨s1, ?_, by simp [h2]⟩
            simp only [whileE, decodePass, bind_run, h3, truth_bytes, ne, Bool.not_false, if_true, hd, hb]
          | ok b =>
            obtain ⟨s2, h4, h5, h6⟩ := hw b s1
            rw [h2] at h5 h6
            simp only [runItems]
            cases hwr : wr (out s).length with
            | some e =>
              refine ⟨s2, ?_, by simp [h5]⟩
              simp only [whileE, decodePass, bind_run, h3, truth_bytes, ne, Bool.not_false, if_true, hd, hb, h6, hwr]
            | none =>
              have e4 : src s2 = ls := by rw [h4, h1, hs]; rfl
              obtain ⟨s3, h7, h8⟩ := ih s2 (by rw [e4]; rw [hs] at hf; simp only [List.length_cons] at hf; omega)
              have e5 : (out s2).length = (out s).length + 1 := by rw [h5]; simp
              rw [e4, e5] at h7 h8
              refine ⟨s3, ?_, by rw [h8, h5]; simp⟩
              simp only [whileE, decodePass, bind_run, h3, truth_bytes, ne, Bool.not_false, if_true, hd, hb, h6, hwr, pure_run]
              exact h7
  exact main fuel s hf

end PyLean.TextLibs.Base64
