import PyLean.UnicodeObj.CodecUcs1Buf

/-!
What the 3.15 Latin-1/ASCII encoder (CodecUcs1.lean) writes from a position on: characters below
`limit` one by one, and at the first unencodable run one handler step (`u1_run_step`), stated in
terms of the handler: C's own refusals (`u1Inline`), then the handler's call and the same loop
from the position it returned (`u1AfterCall`).
-/

namespace PyLean.UnicodeObj

open PyLean

theorem u1Out_def (H : EH) (nameOf : Nat → Option Str) (input : Str) (limit fuel : Nat)
    (hist : List EncView) (i : Nat) : u1Out H nameOf input limit fuel hist i =
      (u1Loop H nameOf input limit fuel hist i { out := [], size := 0 }).2.map
        (fun _ => (u1Loop H nameOf input limit fuel hist i { out := [], size := 0 }).1.out) := rfl

theorem u1_out_plain (H : EH) (nameOf : Nat → Option Str) (input : Str) (limit fuel : Nat)
    (hist : List EncView) (i ch : Nat) (rest : List Nat) (hd : input.drop i = ch :: rest) (hs : ch < limit) :
    u1Out H nameOf input limit (fuel + 1) hist i =
      (u1Out H nameOf input limit fuel hist (i + 1)).map ([ch] ++ ·) := by
  rw [u1Out_def]
  simp only [u1Loop, hd, hs, if_true]
  rw [loop_u1Out]
  simp [U8W.put]

theorem u1_out_bad (H : EH) (nameOf : Nat → Option Str) (input : Str) (limit fuel : Nat)
    (hist : List EncView) (i ch : Nat) (rest : List Nat) (hd : input.drop i = ch :: rest) (hs : ¬ ch < limit) :
    u1Out H nameOf input limit (fuel + 1) hist i =
      match u1Step H nameOf input limit hist i rest with
      | .stop e _ => .error e
      | .go h j ops => (u1Out H nameOf input limit fuel h j).map (opsBytes ops ++ ·) := by
  rw [u1Out_def, u1_loop_bad H nameOf input limit fuel hist i ch rest _ hd hs]
  cases u1Step H nameOf input limit hist i rest with
  | stop e ops => rfl
  | go h j ops =>
    dsimp only
    rw [loop_u1Out, applyOps_out]
    rfl

theorem u1_out_end (H : EH) (nameOf : Nat → Option Str) (input : Str) (limit fuel : Nat)
    (hist : List EncView) (i : Nat) (hd : input.drop i = []) :
    u1Out H nameOf input limit (fuel + 1) hist i = .ok [] := by
  rw [u1Out_def]; simp [u1Loop, hd]; rfl

/-- Characters below `limit` are copied one by one. -/
theorem u1_out_prefix (H : EH) (nameOf : Nat → Option Str) (input : Str) (limit : Nat) (hist : List EncView) :
    ∀ (pre r : List Nat) (fuel i : Nat), input.drop i = pre ++ r → (∀ c ∈ pre, c < limit) →
      pre.length ≤ fuel →
      u1Out H nameOf input limit fuel hist i =
        (u1Out H nameOf input limit (fuel - pre.length) hist (i + pre.length)).map (pre ++ ·) := by
  intro pre
  induction pre with
  | nil => intro r fuel i _ _ _; simp; cases u1Out H nameOf input limit fuel hist i <;> rfl
  | cons c t ih =>
    intro r fuel i hd hs hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    rw [u1_out_plain H nameOf input limit f hist i c (t ++ r) hd (hs c List.mem_cons_self)]
    rw [ih r f (i + 1) (by rw [drop_succ_of hd]; rfl) (fun x hx => hs x (List.mem_cons_of_mem _ hx))
      (by simp at hf; omega)]
    rw [except_map_map]
    simp only [List.length_cons]
    have e1 : f + 1 - (t.length + 1) = f - t.length := by omega
    have e2 : i + 1 + t.length = i + (t.length + 1) := by omega
    rw [e1, e2]
    congr 1

/-- A tail of characters below `limit` is copied as it is. -/
theorem u1_out_clean (H : EH) (nameOf : Nat → Option Str) (input : Str) (limit : Nat) (hist : List EncView)
    (i fuel : Nat) (hs : ∀ c ∈ input.drop i, c < limit) (hf : (input.drop i).length < fuel) :
    u1Out H nameOf input limit fuel hist i = .ok (input.drop i) := by
  rw [u1_out_prefix H nameOf input limit hist (input.drop i) [] fuel i (by simp) hs (by omega)]
  obtain ⟨k, hk⟩ : ∃ k, fuel - (input.drop i).length = k + 1 := ⟨fuel - (input.drop i).length - 1, by omega⟩
  rw [hk, u1_out_end H nameOf input limit k hist _ (by rw [← List.drop_drop]; simp; omega)]
  simp [Except.map]

/-! ## The handler step -/

/-- What C refuses on its own at the run `p..e`, before or instead of the handler: the size check of
the `backslashreplace` and `xmlcharrefreplace` helpers (unicodeobject.c:788-792, :863-867), and
`surrogateescape` reaching a character outside U+DC80..U+DCFF (:7335-7351), which it hands to the
registered handler from that character on, which refuses it. -/
def u1Inline (H : EH) (input : Str) (limit p e : Nat) : Option PyExc :=
  let run := (input.drop p).take (e - p)
  match H with
  | .std .backslashreplace =>
    match replSize bsIncr run 0 with
    | .error x => some x
    | .ok _ => none
  | .std .xmlcharrefreplace =>
    match replSize xmlIncr run 0 with
    | .error x => some x
    | .ok _ => none
  | .std .surrogateescape =>
    let k := (run.takeWhile escapable).length
    if k < run.length then some (encodeError (u1Enc limit) input (p + k) e (u1Reason limit)) else none
  | _ => none

/-- The replacement check of unicodeobject.c:7376-7396: `bytes` as they are, a `str` only below
`limit`. -/
def u1RepOk (limit : Nat) : EncRep → Bool
  | .bytes _ => true
  | .str r => r.all (· < limit)

/-- One call of the handler over `p..e` (`unicode_encode_call_errorhandler`,
unicodeobject.c:7189-7242), then the same loop from the position it returned, with its history. -/
def u1AfterCall (H : EH) (nameOf : Nat → Option Str) (input : Str) (limit fuel : Nat)
    (hist : List EncView) (p e : Nat) : Py Bytes :=
  match encHandlerStep H nameOf (u1Enc limit) .unknown (u1Reason limit) input hist p e with
  | .error x => .error x
  | .ok (hist', rep, newpos) =>
    if u1RepOk limit rep then (u1Out H nameOf input limit fuel hist' newpos).map (u8RepBytes rep ++ ·)
    else .error (encodeError (u1Enc limit) input p e (u1Reason limit))

theorem u1_run_len {input : Str} {i ch limit : Nat} {rest : List Nat} (hd : input.drop i = ch :: rest) :
    ((input.drop i).take (i + 1 + u1RunLen limit rest - i)).length = i + 1 + u1RunLen limit rest - i := by
  have := takeWhile_len_le (fun c => decide (limit ≤ c)) rest
  unfold u1RunLen at *
  rw [hd, List.length_take]; simp; omega

/-- The run step, in terms of the handler: `u1Inline`, then `u1AfterCall`. -/
theorem u1_run_step (H : EH) (nameOf : Nat → Option Str) (input : Str) (limit fuel : Nat)
    (hl : 128 ≤ limit) (hist : List EncView) (i ch : Nat) (rest : List Nat) (hd : input.drop i = ch :: rest)
    (hs : ¬ ch < limit) :
    u1Out H nameOf input limit (fuel + 1) hist i =
      match u1Inline H input limit i (i + 1 + u1RunLen limit rest) with
      | some x => .error x
      | none => u1AfterCall H nameOf input limit fuel hist i (i + 1 + u1RunLen limit rest) := by
  rw [u1_out_bad H nameOf input limit fuel hist i ch rest hd hs]
  have hrl := u1_run_len (limit := limit) hd
  unfold u1Step u1Inline
  dsimp only
  generalize hR : (input.drop i).take (i + 1 + u1RunLen limit rest - i) = run at hrl ⊢
  generalize i + 1 + u1RunLen limit rest = e at hrl hR ⊢
  have flim : ∀ (g : Nat → Bytes), (∀ c, ∀ x ∈ g c, x < 128) → (run.flatMap g).all (· < limit) = true := by
    intro g hg
    simp only [List.all_eq_true, decide_eq_true_eq, List.mem_flatMap]
    intro x ⟨c, _, hx⟩
    exact Nat.lt_of_lt_of_le (hg c x hx) hl
  -- the default branch
  have via : ∀ (H : EH) (pre : List Op), opsBytes pre = [] →
      (match u1ViaStep H nameOf input limit hist i e pre with
        | .stop x _ => (.error x : Py Bytes)
        | .go h j ops => (u1Out H nameOf input limit fuel h j).map (opsBytes ops ++ ·)) =
      u1AfterCall H nameOf input limit fuel hist i e := by
    intro H pre hpre
    unfold u1ViaStep u1AfterCall
    cases encHandlerStep H nameOf (u1Enc limit) .unknown (u1Reason limit) input hist i e with
    | error x => rfl
    | ok v =>
      obtain ⟨hist', rep, newpos⟩ := v
      cases rep with
      | bytes b =>
        simp only [u1RepOk, u8RepBytes, if_true]
        congr 1; funext y; split <;> simp [opsBytes_append, opsBytes, hpre]
      | str r =>
        simp only [u1RepOk, u8RepBytes]
        by_cases hr : r.all (· < limit) = true
        · simp only [hr, if_true]; congr 1; funext y; split <;> simp [opsBytes_append, opsBytes, hpre]
        · simp [hr]
  cases H with
  | std h =>
    cases h with
    | strict => simp [u1AfterCall, encHandlerStep, encodeHandlerCall]
    | replace =>
      simp only [u1AfterCall, encHandlerStep, encodeHandlerCall, hR, hrl, u1RepOk, u8RepBytes,
        opsBytes, List.append_nil]
      have hx : ((List.replicate (e - i) 63).all fun x => decide (x < limit)) = true := by
        simp [List.all_eq_true, List.mem_replicate]; omega
      simp only [hx, ↓reduceIte]
    | ignore =>
      simp only [u1AfterCall, encHandlerStep, encodeHandlerCall, u1RepOk, u8RepBytes, opsBytes,
        List.all_nil, if_true, List.nil_append]
    | backslashreplace =>
      cases replSize bsIncr run 0 with
      | error x => rfl
      | ok m =>
        simp only [u1AfterCall, encHandlerStep, encodeHandlerCall, hR, u1RepOk, u8RepBytes, opsBytes,
          List.append_nil]
        simp only [flim _ (fun c => (replacementsAscii_proven c).1), ↓reduceIte]
    | xmlcharrefreplace =>
      cases replSize xmlIncr run 0 with
      | error x => rfl
      | ok m =>
        simp only [u1AfterCall, encHandlerStep, encodeHandlerCall, hR, u1RepOk, u8RepBytes, opsBytes,
          List.append_nil]
        simp only [flim _ (fun c => (replacementsAscii_proven c).2), ↓reduceIte]
    | surrogateescape =>
      have hkl : (run.takeWhile escapable).length ≤ run.length := takeWhile_len_le _ _
      by_cases hk : (run.takeWhile escapable).length < run.length
      · rw [if_neg (show ¬ (i + (run.takeWhile escapable).length ≥ e) by omega), if_pos hk]
        obtain ⟨y, t, hyt, hy⟩ := drop_takeWhile_head escapable run hk
        have hrun2 : (input.drop (i + (run.takeWhile escapable).length)).take
            (e - (i + (run.takeWhile escapable).length)) = run.drop (run.takeWhile escapable).length := by
          rw [← hR, List.drop_take, List.drop_drop]
          congr 1 <;> first | omega | (congr 1; omega) | rfl
        have hbad : (run.drop (run.takeWhile escapable).length).all
            (fun c => decide (0xdc80 ≤ c) && decide (c ≤ 0xdcff)) = false := by
          rw [hyt]; simp only [escapable] at hy; simp [hy]
        unfold u1ViaStep
        simp only [encHandlerStep, encodeHandlerCall, hrun2, hbad, Bool.false_eq_true, if_false]
      · rw [if_pos (show i + (run.takeWhile escapable).length ≥ e by omega), if_neg hk]
        have hl' : (run.takeWhile escapable).length = run.length := by omega
        have hall := all_takeWhile escapable run hl'
        simp only [u1AfterCall, encHandlerStep, encodeHandlerCall, hR]
        have : (run.all fun c => decide (0xdc80 ≤ c) && decide (c ≤ 0xdcff)) = true := hall
        simp only [this, ↓reduceIte]
        simp only [u1RepOk, u8RepBytes, if_true, opsBytes, List.append_nil, hl', List.take_length]
    | surrogatepass => exact via (.std .surrogatepass) [] rfl
    | namereplace => exact via (.std .namereplace) [] rfl
  | custom cb => exact via (.custom cb) [] rfl
  | missing nm => exact via (.missing nm) [] rfl

/-! ## A handler that writes `f` of each unencodable character -/

/-- The bytes of `c`: itself below `limit`, `f c` otherwise. -/
def u1G (limit : Nat) (f : Nat → Bytes) (c : Nat) : Bytes := if c < limit then [c] else f c

theorem u1_take_drop_run {input : Str} {i ch limit : Nat} {rest : List Nat} (hd : input.drop i = ch :: rest) :
    input.drop (i + 1 + u1RunLen limit rest) = (ch :: rest).drop (u1RunLen limit rest + 1) := by
  rw [← hd, List.drop_drop]; congr 1; omega

theorem u1_run_ge {input : Str} {i ch limit : Nat} {rest : List Nat} (hd : input.drop i = ch :: rest)
    (hs : ¬ ch < limit) : ∀ x ∈ (input.drop i).take (i + 1 + u1RunLen limit rest - i), limit ≤ x := by
  rw [u1_run_eq hd]
  intro x hx
  rcases List.mem_cons.1 hx with rfl | hx
  · omega
  · have := mem_takeWhile hx; simpa using this

/-- When every run step is `.go` with the history unchanged, writing `f` of each character of the
run, the loop writes `f` of each unencodable character and every other character as it is. -/
theorem u1_closed_out (H : EH) (nameOf : Nat → Option Str) (input : Str) (limit : Nat) (f : Nat → Bytes)
    (hstep : ∀ hist i ch rest, input.drop i = ch :: rest → ¬ ch < limit →
      ∃ ops, u1Step H nameOf input limit hist i rest = .go hist (i + 1 + u1RunLen limit rest) ops ∧
        opsBytes ops = ((input.drop i).take (i + 1 + u1RunLen limit rest - i)).flatMap f) :
    ∀ fuel hist i, (input.drop i).length < fuel →
      u1Out H nameOf input limit fuel hist i = .ok ((input.drop i).flatMap (u1G limit f)) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ h; omega
  | succ fuel ih =>
    intro hist i hf
    rw [List.length_drop] at hf
    cases hd : input.drop i with
    | nil => rw [u1_out_end _ _ _ _ _ _ _ hd]; rfl
    | cons ch rest =>
      have hl : rest.length + 1 = input.length - i := by
        have := congrArg List.length hd
        rw [List.length_drop] at this
        simp only [List.length_cons] at this
        omega
      by_cases hs : ch < limit
      · rw [u1_out_plain _ _ _ _ _ _ _ ch rest hd hs, ih hist (i + 1) (by rw [List.length_drop]; omega),
          drop_succ_of hd]
        simp [Except.map, hs, u1G]
      · obtain ⟨ops, h1, h2⟩ := hstep hist i ch rest hd hs
        have hge := u1_run_ge hd hs
        rw [u1_out_bad _ _ _ _ _ _ _ ch rest hd hs, h1]
        dsimp only
        have hrl : u1RunLen limit rest ≤ rest.length := takeWhile_len_le _ _
        rw [ih hist (i + 1 + u1RunLen limit rest) (by rw [List.length_drop]; omega), h2, u1_take_drop_run hd,
          hd, show i + 1 + u1RunLen limit rest - i = u1RunLen limit rest + 1 by omega]
        rw [hd, show i + 1 + u1RunLen limit rest - i = u1RunLen limit rest + 1 by omega] at hge
        simp only [Except.map, Except.ok.injEq]
        conv => rhs; rw [← List.take_append_drop (u1RunLen limit rest + 1) (ch :: rest)]
        rw [List.flatMap_append]
        congr 1
        apply flatMap_congr'
        intro c hc
        have := hge c hc
        simp only [u1G]
        rw [if_neg (by omega)]

theorem u1_run_take_len {input : Str} {i ch limit : Nat} {rest : List Nat} (hd : input.drop i = ch :: rest) :
    ((input.drop i).take (i + 1 + u1RunLen limit rest - i)).length ≤ input.length := by
  rw [u1_run_len hd]
  have := congrArg List.length hd
  rw [List.length_drop] at this
  simp only [List.length_cons] at this
  have : u1RunLen limit rest ≤ rest.length := takeWhile_len_le _ _
  omega

theorem u1_run_mem {input : Str} {i limit : Nat} {rest : List Nat} {x : Nat}
    (hx : x ∈ (input.drop i).take (i + 1 + u1RunLen limit rest - i)) : x ∈ input :=
  List.mem_of_mem_drop (List.mem_of_mem_take hx)

theorem u1_step_replace (nameOf : Nat → Option Str) (input : Str) (limit : Nat) :
    ∀ hist i ch rest, input.drop i = ch :: rest → ¬ ch < limit →
      ∃ ops, u1Step (.std .replace) nameOf input limit hist i rest = .go hist (i + 1 + u1RunLen limit rest) ops ∧
        opsBytes ops = ((input.drop i).take (i + 1 + u1RunLen limit rest - i)).flatMap (fun _ => [63]) := by
  intro hist i ch rest hd _
  refine ⟨_, rfl, ?_⟩
  simp only [opsBytes, List.append_nil, flatMap_const, u1_run_len hd]

theorem u1_step_ignore (nameOf : Nat → Option Str) (input : Str) (limit : Nat) :
    ∀ hist i ch rest, input.drop i = ch :: rest → ¬ ch < limit →
      ∃ ops, u1Step (.std .ignore) nameOf input limit hist i rest = .go hist (i + 1 + u1RunLen limit rest) ops ∧
        opsBytes ops = ((input.drop i).take (i + 1 + u1RunLen limit rest - i)).flatMap (fun _ => []) := by
  intro hist i ch rest _ _
  exact ⟨_, rfl, by simp [opsBytes]⟩

theorem u1_step_bs (nameOf : Nat → Option Str) (input : Str) (limit : Nat)
    (hbig : 10 * (input.length : Int) ≤ ssizeMax) :
    ∀ hist i ch rest, input.drop i = ch :: rest → ¬ ch < limit →
      ∃ ops, u1Step (.std .backslashreplace) nameOf input limit hist i rest = .go hist (i + 1 + u1RunLen limit rest) ops ∧
        opsBytes ops = ((input.drop i).take (i + 1 + u1RunLen limit rest - i)).flatMap escapeEncodeChar := by
  intro hist i ch rest hd _
  have hl := u1_run_take_len (limit := limit) hd
  obtain ⟨n, hn⟩ := replSize_some bsIncr bsIncr_le ((input.drop i).take (i + 1 + u1RunLen limit rest - i)) 0
    (by push_cast; omega)
  refine ⟨[.shrink (i + 1 + u1RunLen limit rest - i), .grow n,
    .put (((input.drop i).take (i + 1 + u1RunLen limit rest - i)).flatMap escapeEncodeChar)], ?_, by simp [opsBytes]⟩
  unfold u1Step; dsimp only; rw [hn]

theorem u1_step_xml (nameOf : Nat → Option Str) (input : Str) (limit : Nat)
    (hbig : 10 * (input.length : Int) ≤ ssizeMax) :
    ∀ hist i ch rest, input.drop i = ch :: rest → ¬ ch < limit →
      ∃ ops, u1Step (.std .xmlcharrefreplace) nameOf input limit hist i rest = .go hist (i + 1 + u1RunLen limit rest) ops ∧
        opsBytes ops = ((input.drop i).take (i + 1 + u1RunLen limit rest - i)).flatMap xmlRef := by
  intro hist i ch rest hd _
  have hl := u1_run_take_len (limit := limit) hd
  obtain ⟨n, hn⟩ := replSize_some xmlIncr xmlIncr_le ((input.drop i).take (i + 1 + u1RunLen limit rest - i)) 0
    (by push_cast; omega)
  refine ⟨[.shrink (i + 1 + u1RunLen limit rest - i), .grow n,
    .put (((input.drop i).take (i + 1 + u1RunLen limit rest - i)).flatMap xmlRef)], ?_, by simp [opsBytes]⟩
  unfold u1Step; dsimp only; rw [hn]

theorem u1_step_se (nameOf : Nat → Option Str) (input : Str) (limit : Nat)
    (hesc : ∀ c ∈ input, limit ≤ c → escapable c = true) :
    ∀ hist i ch rest, input.drop i = ch :: rest → ¬ ch < limit →
      ∃ ops, u1Step (.std .surrogateescape) nameOf input limit hist i rest = .go hist (i + 1 + u1RunLen limit rest) ops ∧
        opsBytes ops = ((input.drop i).take (i + 1 + u1RunLen limit rest - i)).flatMap (fun c => [c - 0xdc00]) := by
  intro hist i ch rest hd hs
  have hge := u1_run_ge hd hs
  have hall : ∀ x ∈ (input.drop i).take (i + 1 + u1RunLen limit rest - i), escapable x = true :=
    fun x hx => hesc x (u1_run_mem hx) (hge x hx)
  have hrl := u1_run_len (limit := limit) hd
  have hk := takeWhile_all escapable _ hall
  refine ⟨[.put (((input.drop i).take (i + 1 + u1RunLen limit rest - i)).map (· - 0xdc00))], ?_, ?_⟩
  · unfold u1Step
    dsimp only
    have hc : i + ((input.drop i).take (i + 1 + u1RunLen limit rest - i)).length ≥ i + 1 + u1RunLen limit rest := by
      omega
    simp only [hk, List.take_length, hc, ↓reduceIte]
  · simp only [opsBytes, List.append_nil]
    rw [map_flat]

/-- What `namereplace` writes for `c` (Python/codecs.c): `\N{name}`, or the escape when the
character has no name. -/
def nameRep (nameOf : Nat → Option Str) (c : Nat) : Str :=
  match nameOf c with
  | some n => [92, 78, 123] ++ n ++ [125]
  | none => escapeEncodeChar c

theorem u1_step_name (nameOf : Nat → Option Str) (input : Str) (limit : Nat) (hl : 128 ≤ limit)
    (hn : ∀ c n, nameOf c = some n → ∀ x ∈ n, x < 128) :
    ∀ hist i ch rest, input.drop i = ch :: rest → ¬ ch < limit →
      ∃ ops, u1Step (.std .namereplace) nameOf input limit hist i rest = .go hist (i + 1 + u1RunLen limit rest) ops ∧
        opsBytes ops = ((input.drop i).take (i + 1 + u1RunLen limit rest - i)).flatMap (nameRep nameOf) := by
  intro hist i ch rest hd _
  have hall : (((input.drop i).take (i + 1 + u1RunLen limit rest - i)).flatMap (nameRep nameOf)).all
      (· < limit) = true := by
    simp only [List.all_eq_true, decide_eq_true_eq, List.mem_flatMap]
    intro x ⟨c, _, hx⟩
    unfold nameRep at hx
    cases hc : nameOf c with
    | none =>
      rw [hc] at hx
      exact Nat.lt_of_lt_of_le ((replacementsAscii_proven c).1 x hx) hl
    | some n =>
      rw [hc] at hx
      simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with ((h | h | h) | h) | h
      · omega
      · omega
      · omega
      · exact Nat.lt_of_lt_of_le (hn c n hc x h) hl
      · omega
  unfold u1Step
  dsimp only
  unfold u1ViaStep
  simp only [encHandlerStep, encodeHandlerCall]
  split
  · refine ⟨_, rfl, ?_⟩
    rw [if_neg (by omega)]
    show [] ++ ([] ++ (_ ++ [])) = _
    simp only [List.nil_append, List.append_nil]
    apply flatMap_congr'
    intro c _
    unfold nameRep
    cases h : nameOf c <;> simp [h]
  · rename_i hno
    exact absurd hall hno

end PyLean.UnicodeObj
