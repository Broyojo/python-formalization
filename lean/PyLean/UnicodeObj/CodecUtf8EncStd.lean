import PyLean.UnicodeObj.CodecUtf8EncProps

/-!
The UTF-8 encoder with each handler C writes out inline, in closed form over the whole string;
the first-error statements for `strict`; the twin `_Py_EncodeUTF8Ex`; and the round trip through
the decoder of CodecUtf8Dec.lean.
-/

namespace PyLean.UnicodeObj

open PyLean

/-! ## A handler that writes `f` of each surrogate -/

theorem take_drop_run {input : Str} {i ch : Nat} {rest : List Nat} (hd : input.drop i = ch :: rest) :
    input.drop (i + 1 + surRunLen rest) = (ch :: rest).drop (surRunLen rest + 1) := by
  rw [← hd, List.drop_drop]; congr 1; omega

/-- When every run step is `.go` with the history unchanged, writing `f` of each surrogate of the
run, the loop writes `f` of each surrogate and Table 3-6 of every other character. -/
theorem closed_out (H : EH) (nameOf : Nat → Option Str) (input : Str) (mcs : Nat) (f : Nat → Bytes)
    (hstep : ∀ hist i ch rest, input.drop i = ch :: rest → isSurrogate ch = true →
      ∃ ops, surStep H nameOf input mcs hist i rest = .go hist (i + 1 + surRunLen rest) ops ∧
        opsBytes ops = ((input.drop i).take (i + 1 + surRunLen rest - i)).flatMap f) :
    ∀ fuel hist i, (input.drop i).length < fuel →
      u8Out H nameOf input mcs fuel hist i =
        .ok ((input.drop i).flatMap (fun c => if isSurrogate c then f c else specUtf8 c)) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ h; omega
  | succ fuel ih =>
    intro hist i hf
    rw [List.length_drop] at hf
    cases hd : input.drop i with
    | nil => rw [out_end _ _ _ _ _ _ _ hd]; rfl
    | cons ch rest =>
      have hl : rest.length + 1 = input.length - i := by
        have := congrArg List.length hd
        rw [List.length_drop] at this
        simp only [List.length_cons] at this
        omega
      by_cases hs : isSurrogate ch = true
      · obtain ⟨ops, h1, h2⟩ := hstep hist i ch rest hd hs
        rw [out_sur _ _ _ _ _ _ _ ch rest hd hs, h1]
        dsimp only
        have hrl : surRunLen rest ≤ rest.length := takeWhile_len_le _ _
        rw [ih hist (i + 1 + surRunLen rest) (by rw [List.length_drop]; omega), h2, take_drop_run hd,
          hd, show i + 1 + surRunLen rest - i = surRunLen rest + 1 by omega]
        simp only [Except.map, Except.ok.injEq]
        conv => rhs; rw [← List.take_append_drop (surRunLen rest + 1) (ch :: rest)]
        rw [List.flatMap_append]
        congr 1
        apply flatMap_congr'
        intro c hc
        have hc' : c ∈ ch :: rest.takeWhile isSurrogate := by
          rw [← run_eq hd, hd, show i + 1 + surRunLen rest - i = surRunLen rest + 1 by omega]; exact hc
        simp [run_sur hs c hc']
      · have hs' : isSurrogate ch = false := by simpa using hs
        rw [out_plain _ _ _ _ _ _ _ ch rest hd hs', ih hist (i + 1) (by rw [List.length_drop]; omega),
          drop_succ_of hd]
        simp [Except.map, hs', specUtf8_eq]

/-! ## The size check of the two helpers -/

theorem replSize_some (incr : Nat → Nat) (hi : ∀ c, incr c ≤ 10) :
    ∀ (l : List Nat) (acc : Nat), (acc : Int) + 10 * l.length ≤ ssizeMax → ∃ n, replSize incr l acc = .ok n
  | [], acc, _ => ⟨acc, rfl⟩
  | c :: t, acc, h => by
    unfold replSize
    have := hi c
    simp only [List.length_cons] at h
    push_cast at h
    rw [if_neg (by omega)]
    exact replSize_some incr hi t (acc + incr c) (by push_cast; omega)

theorem bsIncr_le (c : Nat) : bsIncr c ≤ 10 := by unfold bsIncr; split <;> (try split) <;> omega
theorem xmlIncr_le (c : Nat) : xmlIncr c ≤ 10 := by unfold xmlIncr; repeat (first | omega | split)

/-! ## The run steps of the inline handlers -/

theorem flatMap_const (a : Nat) : ∀ (l : List Nat), l.flatMap (fun _ => [a]) = List.replicate l.length a
  | [] => rfl
  | _ :: t => by simp [flatMap_const a t, List.replicate_succ]

theorem run_take_len {input : Str} {i ch : Nat} {rest : List Nat} (hd : input.drop i = ch :: rest) :
    ((input.drop i).take (i + 1 + surRunLen rest - i)).length ≤ input.length := by
  rw [run_len hd]
  have := congrArg List.length hd
  rw [List.length_drop] at this
  simp only [List.length_cons] at this
  have : surRunLen rest ≤ rest.length := takeWhile_len_le _ _
  omega

theorem run_mem {input : Str} {i ch : Nat} {rest : List Nat} {x : Nat}
    (hx : x ∈ (input.drop i).take (i + 1 + surRunLen rest - i)) : x ∈ input :=
  List.mem_of_mem_drop (List.mem_of_mem_take hx)

theorem step_replace (nameOf : Nat → Option Str) (input : Str) (mcs : Nat) :
    ∀ hist i ch rest, input.drop i = ch :: rest → isSurrogate ch = true →
      ∃ ops, surStep (.std .replace) nameOf input mcs hist i rest = .go hist (i + 1 + surRunLen rest) ops ∧
        opsBytes ops = ((input.drop i).take (i + 1 + surRunLen rest - i)).flatMap (fun _ => [63]) := by
  intro hist i ch rest hd _
  refine ⟨_, rfl, ?_⟩
  simp only [opsBytes, List.append_nil, flatMap_const, run_len hd]

theorem step_ignore (nameOf : Nat → Option Str) (input : Str) (mcs : Nat) :
    ∀ hist i ch rest, input.drop i = ch :: rest → isSurrogate ch = true →
      ∃ ops, surStep (.std .ignore) nameOf input mcs hist i rest = .go hist (i + 1 + surRunLen rest) ops ∧
        opsBytes ops = ((input.drop i).take (i + 1 + surRunLen rest - i)).flatMap (fun _ => []) := by
  intro hist i ch rest _ _
  exact ⟨_, rfl, by simp [opsBytes]⟩

theorem step_pass (nameOf : Nat → Option Str) (input : Str) (mcs : Nat) :
    ∀ hist i ch rest, input.drop i = ch :: rest → isSurrogate ch = true →
      ∃ ops, surStep (.std .surrogatepass) nameOf input mcs hist i rest = .go hist (i + 1 + surRunLen rest) ops ∧
        opsBytes ops = ((input.drop i).take (i + 1 + surRunLen rest - i)).flatMap (surrogatePassBytes .utf8) := by
  intro hist i ch rest _ _
  exact ⟨_, rfl, by simp [opsBytes]⟩

theorem step_bs (nameOf : Nat → Option Str) (input : Str) (mcs : Nat)
    (hbig : 10 * (input.length : Int) ≤ ssizeMax) :
    ∀ hist i ch rest, input.drop i = ch :: rest → isSurrogate ch = true →
      ∃ ops, surStep (.std .backslashreplace) nameOf input mcs hist i rest = .go hist (i + 1 + surRunLen rest) ops ∧
        opsBytes ops = ((input.drop i).take (i + 1 + surRunLen rest - i)).flatMap escapeEncodeChar := by
  intro hist i ch rest hd _
  have hl := run_take_len hd
  obtain ⟨n, hn⟩ := replSize_some bsIncr bsIncr_le ((input.drop i).take (i + 1 + surRunLen rest - i)) 0
    (by push_cast; omega)
  refine ⟨[.shrink (mcs * (i + 1 + surRunLen rest - i)), .grow n,
    .put (((input.drop i).take (i + 1 + surRunLen rest - i)).flatMap escapeEncodeChar)], ?_, by simp [opsBytes]⟩
  unfold surStep; dsimp only; rw [hn]

theorem step_xml (nameOf : Nat → Option Str) (input : Str) (mcs : Nat)
    (hbig : 10 * (input.length : Int) ≤ ssizeMax) :
    ∀ hist i ch rest, input.drop i = ch :: rest → isSurrogate ch = true →
      ∃ ops, surStep (.std .xmlcharrefreplace) nameOf input mcs hist i rest = .go hist (i + 1 + surRunLen rest) ops ∧
        opsBytes ops = ((input.drop i).take (i + 1 + surRunLen rest - i)).flatMap xmlRef := by
  intro hist i ch rest hd _
  have hl := run_take_len hd
  obtain ⟨n, hn⟩ := replSize_some xmlIncr xmlIncr_le ((input.drop i).take (i + 1 + surRunLen rest - i)) 0
    (by push_cast; omega)
  refine ⟨[.shrink (mcs * (i + 1 + surRunLen rest - i)), .grow n,
    .put (((input.drop i).take (i + 1 + surRunLen rest - i)).flatMap xmlRef)], ?_, by simp [opsBytes]⟩
  unfold surStep; dsimp only; rw [hn]

theorem takeWhile_all (p : Nat → Bool) : ∀ (l : List Nat), (∀ x ∈ l, p x = true) → l.takeWhile p = l
  | [], _ => rfl
  | a :: t, h => by
    simp only [List.takeWhile_cons, h a List.mem_cons_self, if_true]
    rw [takeWhile_all p t (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem map_flat (g : Nat → Nat) : ∀ (l : List Nat), l.map g = l.flatMap (fun c => [g c])
  | [] => rfl
  | a :: t => by simp [map_flat g t]

theorem step_se (nameOf : Nat → Option Str) (input : Str) (mcs : Nat)
    (hesc : ∀ c ∈ input, isSurrogate c = true → escapable c = true) :
    ∀ hist i ch rest, input.drop i = ch :: rest → isSurrogate ch = true →
      ∃ ops, surStep (.std .surrogateescape) nameOf input mcs hist i rest = .go hist (i + 1 + surRunLen rest) ops ∧
        opsBytes ops = ((input.drop i).take (i + 1 + surRunLen rest - i)).flatMap (fun c => [c - 0xdc00]) := by
  intro hist i ch rest hd hs
  have hrs := run_sur (rest := rest) hs
  rw [← run_eq hd] at hrs
  have hall : ∀ x ∈ (input.drop i).take (i + 1 + surRunLen rest - i), escapable x = true :=
    fun x hx => hesc x (run_mem (ch := ch) hx) (hrs x hx)
  have hrl := run_len hd
  have hk := takeWhile_all escapable _ hall
  refine ⟨[.put (((input.drop i).take (i + 1 + surRunLen rest - i)).map (· % 256))], ?_, ?_⟩
  · unfold surStep
    dsimp only
    have hc : i + ((input.drop i).take (i + 1 + surRunLen rest - i)).length ≥ i + 1 + surRunLen rest := by
      omega
    simp only [hk, List.take_length, hc, ↓reduceIte]
  · simp only [opsBytes, List.append_nil]
    rw [take_esc _ hall, map_flat]

end PyLean.UnicodeObj
