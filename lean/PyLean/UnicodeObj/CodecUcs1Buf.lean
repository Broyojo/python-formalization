import PyLean.UnicodeObj.CodecUcs1

/-!
The writer of the 3.15 Latin-1/ASCII encoder (CodecUcs1.lean) never writes past `writer->size`,
whatever the error handler does.

`u1Step` restates what one round of `u1Loop` does at an unencodable character as the writer
operations it performs (`Op`, CodecUtf8EncBuf.lean) and where it goes next; `loop_bad` proves the
restatement equal to the loop. It is a proof device: every theorem is about `u1Loop` itself.
-/

namespace PyLean.UnicodeObj

open PyLean

/-- The `default:` branch from `sp`, after the operations `pre`. -/
def u1ViaStep (H : EH) (nameOf : Nat → Option Str) (input : Str) (limit : Nat) (hist : List EncView)
    (sp ep : Nat) (pre : List Op) : SurStep :=
  match encHandlerStep H nameOf (u1Enc limit) .unknown (u1Reason limit) input hist sp ep with
  | .error e => .stop e pre
  | .ok (hist', rep, newpos) =>
    let adj := if newpos < sp then Op.grow (sp - newpos) else Op.shrink (newpos - sp)
    match rep with
    | .bytes b => .go hist' newpos (pre ++ [adj, .grow b.length, .put b])
    | .str r =>
      if r.all (· < limit) then .go hist' newpos (pre ++ [adj, .grow r.length, .put r])
      else .stop (encodeError (u1Enc limit) input sp ep (u1Reason limit)) (pre ++ [adj])

/-- One round of `u1Loop` at an unencodable character at `i`, followed by `rest`. -/
def u1Step (H : EH) (nameOf : Nat → Option Str) (input : Str) (limit : Nat) (hist : List EncView)
    (i : Nat) (rest : List Nat) : SurStep :=
  let endpos := i + 1 + u1RunLen limit rest
  let run := (input.drop i).take (endpos - i)
  match H with
  | .std .strict => .stop (encodeError (u1Enc limit) input i endpos (u1Reason limit)) []
  | .std .replace => .go hist endpos [.put (List.replicate (endpos - i) 63)]
  | .std .ignore => .go hist endpos []
  | .std .backslashreplace =>
    match replSize bsIncr run 0 with
    | .error e => .stop e []
    | .ok n => .go hist endpos [.shrink (endpos - i), .grow n, .put (run.flatMap escapeEncodeChar)]
  | .std .xmlcharrefreplace =>
    match replSize xmlIncr run 0 with
    | .error e => .stop e []
    | .ok n => .go hist endpos [.shrink (endpos - i), .grow n, .put (run.flatMap xmlRef)]
  | .std .surrogateescape =>
    let k := (run.takeWhile escapable).length
    if i + k ≥ endpos then .go hist endpos [.put ((run.take k).map (· - 0xdc00))]
    else u1ViaStep H nameOf input limit hist (i + k) endpos [.put ((run.take k).map (· - 0xdc00))]
  | _ => u1ViaStep H nameOf input limit hist i endpos []

theorem u1_loop_via (H : EH) (nameOf : Nat → Option Str) (input : Str) (limit fuel : Nat)
    (hist : List EncView) (sp ep : Nat) (pre : List Op) (w : U8W) :
    (match encHandlerStep H nameOf (u1Enc limit) .unknown (u1Reason limit) input hist sp ep with
      | .error e => (applyOps pre w, Except.error e)
      | .ok (hist', rep, newpos) =>
        let w := if newpos < sp then (applyOps pre w).grow (sp - newpos)
          else (applyOps pre w).shrink (newpos - sp)
        match rep with
        | .bytes b => u1Loop H nameOf input limit fuel hist' newpos ((w.grow b.length).put b)
        | .str r =>
          if r.all (· < limit) then u1Loop H nameOf input limit fuel hist' newpos ((w.grow r.length).put r)
          else (w, .error (encodeError (u1Enc limit) input sp ep (u1Reason limit)))) =
    match u1ViaStep H nameOf input limit hist sp ep pre with
    | .stop e ops => (applyOps ops w, .error e)
    | .go h j ops => u1Loop H nameOf input limit fuel h j (applyOps ops w) := by
  unfold u1ViaStep
  cases encHandlerStep H nameOf (u1Enc limit) .unknown (u1Reason limit) input hist sp ep with
  | error e => rfl
  | ok v =>
    obtain ⟨hist', rep, newpos⟩ := v
    dsimp only
    by_cases hn : newpos < sp
    · cases rep with
      | bytes b => simp [hn, applyOps_append, applyOps, Op.apply]
      | str r => by_cases hr : r.all (· < limit) = true <;> simp [hn, hr, applyOps_append, applyOps, Op.apply]
    · cases rep with
      | bytes b => simp [hn, applyOps_append, applyOps, Op.apply]
      | str r => by_cases hr : r.all (· < limit) = true <;> simp [hn, hr, applyOps_append, applyOps, Op.apply]

/-- `u1Loop` at an unencodable character is `u1Step`. -/
theorem u1_loop_bad (H : EH) (nameOf : Nat → Option Str) (input : Str) (limit fuel : Nat)
    (hist : List EncView) (i : Nat) (ch : Nat) (rest : List Nat) (w : U8W)
    (hd : input.drop i = ch :: rest) (hs : ¬ ch < limit) :
    u1Loop H nameOf input limit (fuel + 1) hist i w =
      match u1Step H nameOf input limit hist i rest with
      | .stop e ops => (applyOps ops w, .error e)
      | .go h j ops => u1Loop H nameOf input limit fuel h j (applyOps ops w) := by
  have via := fun sp pre w => u1_loop_via H nameOf input limit fuel hist sp (i + 1 + u1RunLen limit rest) pre w
  simp only [u1Loop, hd, hs, if_false]
  unfold u1Step
  simp only [hd]
  cases H with
  | std h =>
    cases h with
    | strict | replace | ignore => rfl
    | backslashreplace =>
      dsimp only
      unfold replWrite
      cases replSize bsIncr ((ch :: rest).take (i + 1 + u1RunLen limit rest - i)) 0 <;> rfl
    | xmlcharrefreplace =>
      dsimp only
      unfold replWrite
      cases replSize xmlIncr ((ch :: rest).take (i + 1 + u1RunLen limit rest - i)) 0 <;> rfl
    | surrogateescape =>
      dsimp only
      generalize (List.takeWhile escapable ((ch :: rest).take (i + 1 + u1RunLen limit rest - i))).length = K
      by_cases hk : i + K ≥ i + 1 + u1RunLen limit rest
      · rw [if_pos hk, if_pos hk]; rfl
      · rw [if_neg hk, if_neg hk]; exact via _ [.put _] w
    | surrogatepass => exact via i [] w
    | namereplace => exact via i [] w
  | custom cb => exact via i [] w
  | missing n => exact via i [] w

/-! ## What the loop writes does not depend on the writer -/

theorem u1_loop_out (H : EH) (nameOf : Nat → Option Str) (input : Str) (limit : Nat) :
    ∀ (fuel : Nat) (hist : List EncView) (i : Nat) (w1 w2 : U8W),
      (u1Loop H nameOf input limit fuel hist i w1).2 = (u1Loop H nameOf input limit fuel hist i w2).2 ∧
      ∃ X, (u1Loop H nameOf input limit fuel hist i w1).1.out = w1.out ++ X ∧
        (u1Loop H nameOf input limit fuel hist i w2).1.out = w2.out ++ X := by
  intro fuel
  induction fuel with
  | zero => intro hist i w1 w2; exact ⟨by simp [u1Loop], [], by simp [u1Loop], by simp [u1Loop]⟩
  | succ fuel ih =>
    intro hist i w1 w2
    have R : ∀ (hist : List EncView) (i : Nat) (ops : List Op),
        (u1Loop H nameOf input limit fuel hist i (applyOps ops w1)).2 =
          (u1Loop H nameOf input limit fuel hist i (applyOps ops w2)).2 ∧
        ∃ X, (u1Loop H nameOf input limit fuel hist i (applyOps ops w1)).1.out = w1.out ++ X ∧
          (u1Loop H nameOf input limit fuel hist i (applyOps ops w2)).1.out = w2.out ++ X := by
      intro hist i ops
      obtain ⟨e, X, h3, h4⟩ := ih hist i (applyOps ops w1) (applyOps ops w2)
      refine ⟨e, opsBytes ops ++ X, ?_, ?_⟩
      · rw [h3, applyOps_out, List.append_assoc]
      · rw [h4, applyOps_out, List.append_assoc]
    cases hd : input.drop i with
    | nil => simp only [u1Loop, hd]; exact ⟨by simp, [], by simp, by simp⟩
    | cons ch rest =>
      by_cases hs : ch < limit
      · simp only [u1Loop, hd, hs, if_true]
        exact R hist (i + 1) [.put [ch]]
      · rw [u1_loop_bad H nameOf input limit fuel hist i ch rest w1 hd hs,
          u1_loop_bad H nameOf input limit fuel hist i ch rest w2 hd hs]
        cases u1Step H nameOf input limit hist i rest with
        | stop e ops => exact ⟨rfl, opsBytes ops, applyOps_out ops w1, applyOps_out ops w2⟩
        | go h j ops => exact R h j ops

/-- The loop's result and the bytes it writes from position `i` on. -/
def u1Out (H : EH) (nameOf : Nat → Option Str) (input : Str) (limit fuel : Nat) (hist : List EncView)
    (i : Nat) : Py Bytes :=
  (u1Loop H nameOf input limit fuel hist i { out := [], size := 0 }).2.map
    (fun _ => (u1Loop H nameOf input limit fuel hist i { out := [], size := 0 }).1.out)

theorem loop_u1Out (H : EH) (nameOf : Nat → Option Str) (input : Str) (limit fuel : Nat)
    (hist : List EncView) (i : Nat) (w : U8W) :
    (u1Loop H nameOf input limit fuel hist i w).2.map (fun _ => (u1Loop H nameOf input limit fuel hist i w).1.out) =
      (u1Out H nameOf input limit fuel hist i).map (w.out ++ ·) := by
  obtain ⟨e, X, h1, h2⟩ := u1_loop_out H nameOf input limit fuel hist i w { out := [], size := 0 }
  unfold u1Out
  rw [h1, h2, e]
  cases (u1Loop H nameOf input limit fuel hist i { out := [], size := 0 }).2 <;> rfl

/-! ## The budget -/

/-- `decChars` writes `k + 1` digits for a number of `k + 1` digits. -/
theorem decChars_len : ∀ (k f n : Nat) (acc : List Nat), n < 10 ^ (k + 1) → (k = 0 ∨ 10 ^ k ≤ n) →
    (decChars (f + k + 1) n acc).length = acc.length + k + 1 := by
  intro k
  induction k with
  | zero =>
    intro f n acc h1 _
    rw [decChars_succ, if_pos (by simp at h1; omega)]
    simp
  | succ k ih =>
    intro f n acc h1 h2
    have h2' : 10 ^ (k + 1) ≤ n := h2.elim (fun h => by omega) id
    have hp : 1 ≤ 10 ^ k := Nat.one_le_pow _ _ (by omega)
    have e1 : 10 ^ (k + 1) = 10 ^ k * 10 := by rw [Nat.pow_succ]
    have e2 : 10 ^ (k + 1 + 1) = 10 ^ (k + 1) * 10 := by rw [Nat.pow_succ]
    rw [show f + (k + 1) + 1 = (f + k + 1) + 1 by omega, decChars_succ, if_neg (by omega)]
    rw [ih f (n / 10) _ (by rw [Nat.div_lt_iff_lt_mul (by omega)]; omega)
      (Or.inr (by rw [Nat.le_div_iff_mul_le (by omega)]; omega))]
    simp; omega

/-- `xmlcharrefreplace`'s size per character (unicodeobject.c:846-862) is the length of what it
writes, for every code point. -/
theorem xml_len (c : Nat) (hc : c ≤ maxUnicode) : (xmlRef c).length = xmlIncr c := by
  unfold maxUnicode at hc
  unfold xmlRef xmlIncr
  simp only [List.length_append, List.length_cons, List.length_nil]
  by_cases a1 : c < 10
  · rw [show c + 1 = c + 0 + 1 by omega, decChars_len 0 c c [] (by simp; omega) (Or.inl rfl), if_pos a1]
    simp
  by_cases a2 : c < 100
  · rw [show c + 1 = (c - 1) + 1 + 1 by omega, decChars_len 1 (c - 1) c [] (by simp; omega) (Or.inr (by simp; omega)),
      if_neg a1, if_pos a2]
    simp
  by_cases a3 : c < 1000
  · rw [show c + 1 = (c - 2) + 2 + 1 by omega, decChars_len 2 (c - 2) c [] (by simp; omega) (Or.inr (by simp; omega)),
      if_neg a1, if_neg a2, if_pos a3]
    simp
  by_cases a4 : c < 10000
  · rw [show c + 1 = (c - 3) + 3 + 1 by omega, decChars_len 3 (c - 3) c [] (by simp; omega) (Or.inr (by simp; omega)),
      if_neg a1, if_neg a2, if_neg a3, if_pos a4]
    simp
  by_cases a5 : c < 100000
  · rw [show c + 1 = (c - 4) + 4 + 1 by omega, decChars_len 4 (c - 4) c [] (by simp; omega) (Or.inr (by simp; omega)),
      if_neg a1, if_neg a2, if_neg a3, if_neg a4, if_pos a5]
    simp
  by_cases a6 : c < 1000000
  · rw [show c + 1 = (c - 5) + 5 + 1 by omega, decChars_len 5 (c - 5) c [] (by simp; omega) (Or.inr (by simp; omega)),
      if_neg a1, if_neg a2, if_neg a3, if_neg a4, if_neg a5, if_pos a6]
    simp
  · rw [show c + 1 = (c - 6) + 6 + 1 by omega, decChars_len 6 (c - 6) c [] (by simp; omega) (Or.inr (by simp; omega)),
      if_neg a1, if_neg a2, if_neg a3, if_neg a4, if_neg a5, if_neg a6]
    simp

/-- The invariant: every write so far fit, and what is left of `writer->size` covers one byte for
each character not yet encoded. -/
def U1Inv (L i : Nat) (w : U8W) : Prop :=
  w.fits = true ∧ ((w.out.length + (L - i) : Nat) : Int) ≤ w.size

theorem u1_newpos_le {H : EH} {nameOf : Nat → Option Str} {input : Str} {hist hist' : List EncView}
    {enc reason : String} {sp ep newpos : Nat} {rep : EncRep} (hep : ep ≤ input.length)
    (hh : encHandlerStep H nameOf enc .unknown reason input hist sp ep = .ok (hist', rep, newpos)) :
    newpos ≤ input.length := by
  cases H with
  | std h =>
    simp only [encHandlerStep] at hh
    split at hh
    · cases hh
    · rename_i r np heq
      simp only [Except.ok.injEq, Prod.mk.injEq] at hh
      obtain ⟨-, -, rfl⟩ := hh
      have : np = ep := by
        cases h <;> simp only [encodeHandlerCall] at heq
        all_goals (repeat' split at heq)
        all_goals (cases heq)
        all_goals rfl
      omega
  | custom cb => exact (encodeCallbackPosition_proven cb _ _ _ _ _ _ _ _ _ hh).1
  | missing n => simp [encHandlerStep] at hh

theorem u1_via_budget (H : EH) (nameOf : Nat → Option Str) (input : Str) (limit : Nat) (hist : List EncView)
    (sp ep : Nat) (pre : List Op) (w : U8W) (hep : ep ≤ input.length) (hsp : sp ≤ input.length)
    (hw : U1Inv input.length sp (applyOps pre w)) :
    match u1ViaStep H nameOf input limit hist sp ep pre with
    | .stop _ ops => (applyOps ops w).fits = true ∧ ((applyOps ops w).out.length : Int) ≤ (applyOps ops w).size
    | .go _ j ops => j ≤ input.length ∧ U1Inv input.length j (applyOps ops w) := by
  obtain ⟨hf, hb⟩ := hw
  unfold u1ViaStep
  cases hh : encHandlerStep H nameOf (u1Enc limit) .unknown (u1Reason limit) input hist sp ep with
  | error e => exact ⟨hf, by omega⟩
  | ok val =>
    obtain ⟨hist', rep, newpos⟩ := val
    have hnp := u1_newpos_le hep hh
    dsimp only
    generalize hv : applyOps pre w = v at hf hb
    have key : ∀ (b : Bytes), newpos ≤ input.length ∧
        U1Inv input.length newpos (applyOps [if newpos < sp then Op.grow (sp - newpos)
          else Op.shrink (newpos - sp), .grow b.length, .put b] v) := by
      intro b
      refine ⟨hnp, ?_⟩
      by_cases hn : newpos < sp
      · simp only [hn, if_true, applyOps, Op.apply, U8W.put, U8W.grow, U1Inv, Bool.and_eq_true,
          decide_eq_true_eq, List.length_append]
        exact ⟨⟨hf, by omega⟩, by omega⟩
      · simp only [hn, if_false, applyOps, Op.apply, U8W.put, U8W.grow, U8W.shrink, U1Inv, Bool.and_eq_true,
          decide_eq_true_eq, List.length_append]
        exact ⟨⟨hf, by omega⟩, by omega⟩
    cases rep with
    | bytes b => dsimp only; rw [applyOps_append, hv]; exact key b
    | str r =>
      dsimp only
      by_cases hr : r.all (· < limit) = true
      · simp only [hr, if_true]; rw [applyOps_append, hv]; exact key r
      · simp only [hr, Bool.false_eq_true, if_false]
        rw [applyOps_append, hv]
        by_cases hn : newpos < sp
        · simp only [hn, if_true, applyOps, Op.apply, U8W.grow]
          exact ⟨hf, by omega⟩
        · simp only [hn, if_false, applyOps, Op.apply, U8W.shrink]
          exact ⟨hf, by omega⟩

/-- The run of `u1Step`: the character and the unencodable ones after it. -/
theorem u1_run_eq {input : Str} {i ch limit : Nat} {rest : List Nat} (hd : input.drop i = ch :: rest) :
    (input.drop i).take (i + 1 + u1RunLen limit rest - i) = ch :: rest.takeWhile (fun c => decide (limit ≤ c)) := by
  rw [hd, show i + 1 + u1RunLen limit rest - i = u1RunLen limit rest + 1 by omega, List.take_succ_cons]
  unfold u1RunLen
  rw [take_takeWhile]

theorem u1_bad_budget (H : EH) (nameOf : Nat → Option Str) (input : Str) (limit : Nat) (hist : List EncView)
    (i ch : Nat) (rest : List Nat) (w : U8W) (hd : input.drop i = ch :: rest)
    (hv : ∀ c ∈ input, c ≤ maxUnicode) (hw : U1Inv input.length i w) :
    match u1Step H nameOf input limit hist i rest with
    | .stop _ ops => (applyOps ops w).fits = true ∧ ((applyOps ops w).out.length : Int) ≤ (applyOps ops w).size
    | .go _ j ops => j ≤ input.length ∧ U1Inv input.length j (applyOps ops w) := by
  have hL := lt_of_drop hd
  have hr := u1_run_eq (limit := limit) hd
  have hrv : ∀ x ∈ ch :: rest.takeWhile (fun c => decide (limit ≤ c)), x ≤ maxUnicode := by
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hv _ (mem_of_drop hd).1
    · exact hv _ ((mem_of_drop hd).2 x ((List.takeWhile_sublist _).subset hx))
  have hrl : u1RunLen limit rest ≤ rest.length := takeWhile_len_le _ _
  have hrunl : (ch :: rest.takeWhile (fun c => decide (limit ≤ c))).length = u1RunLen limit rest + 1 := by
    simp only [List.length_cons]; rfl
  generalize hn : u1RunLen limit rest = n at hr hrl hrunl
  generalize hrun : ch :: rest.takeWhile (fun c => decide (limit ≤ c)) = run at hr hrv hrunl
  obtain ⟨hf, hb⟩ := hw
  have e0 : i + 1 + n - i = n + 1 := by omega
  have hep : i + 1 + n ≤ input.length := by omega
  have hr2 : (input.drop i).take (n + 1) = run := by rw [← e0]; exact hr
  unfold u1Step
  simp only [hn, e0, hr2]
  cases H with
  | std h =>
    cases h with
    | strict => exact ⟨hf, by simp only [applyOps]; omega⟩
    | replace =>
      dsimp only
      refine ⟨hep, ?_⟩
      simp only [applyOps, Op.apply, U8W.put, U1Inv, Bool.and_eq_true, decide_eq_true_eq,
        List.length_append, List.length_replicate]
      exact ⟨⟨hf, by omega⟩, by omega⟩
    | ignore =>
      dsimp only
      exact ⟨hep, hf, by simp only [applyOps]; omega⟩
    | backslashreplace =>
      dsimp only
      cases hrs' : replSize bsIncr run 0 with
      | error e => exact ⟨hf, by simp only [applyOps]; omega⟩
      | ok m =>
        have hm := replSize_ok _ _ _ _ hrs'
        have hl := flat_len escapeEncodeChar bsIncr run (fun c _ => u8_escape_len c)
        dsimp only
        refine ⟨hep, ?_⟩
        simp only [applyOps, Op.apply, U8W.put, U8W.grow, U8W.shrink, U1Inv, Bool.and_eq_true,
          decide_eq_true_eq, List.length_append]
        rw [hl, hm]
        exact ⟨⟨hf, decide_eq_true (by omega)⟩, by omega⟩
    | xmlcharrefreplace =>
      dsimp only
      cases hrs' : replSize xmlIncr run 0 with
      | error e => exact ⟨hf, by simp only [applyOps]; omega⟩
      | ok m =>
        have hm := replSize_ok _ _ _ _ hrs'
        have hl := flat_len xmlRef xmlIncr run (fun c hc => xml_len c (hrv c hc))
        dsimp only
        refine ⟨hep, ?_⟩
        simp only [applyOps, Op.apply, U8W.put, U8W.grow, U8W.shrink, U1Inv, Bool.and_eq_true,
          decide_eq_true_eq, List.length_append]
        rw [hl, hm]
        exact ⟨⟨hf, decide_eq_true (by omega)⟩, by omega⟩
    | surrogateescape =>
      dsimp only
      generalize hk : (run.takeWhile escapable).length = k
      have hkl : k ≤ n + 1 := by rw [← hk, ← hrunl]; exact takeWhile_len_le _ _
      have hpl : ((run.take k).map (· - 0xdc00)).length = k := by simp [hrunl]; omega
      have hput : U1Inv input.length (i + k) (applyOps [.put ((run.take k).map (· - 0xdc00))] w) := by
        simp only [applyOps, Op.apply, U8W.put, U1Inv, Bool.and_eq_true, decide_eq_true_eq,
          List.length_append, hpl]
        exact ⟨⟨hf, by omega⟩, by omega⟩
      by_cases hc : i + k ≥ i + 1 + n
      · rw [if_pos hc]
        dsimp only
        refine ⟨hep, ?_⟩
        obtain ⟨h1, h2⟩ := hput
        exact ⟨h1, by omega⟩
      · rw [if_neg hc]
        exact u1_via_budget (.std .surrogateescape) nameOf input limit hist (i + k) (i + 1 + n) _ w hep
          (by omega) hput
    | surrogatepass =>
      dsimp only; exact u1_via_budget (.std .surrogatepass) nameOf input limit hist i (i + 1 + n) [] w hep (by omega) ⟨hf, hb⟩
    | namereplace =>
      dsimp only; exact u1_via_budget (.std .namereplace) nameOf input limit hist i (i + 1 + n) [] w hep (by omega) ⟨hf, hb⟩
  | custom cb => dsimp only; exact u1_via_budget (.custom cb) nameOf input limit hist i (i + 1 + n) [] w hep (by omega) ⟨hf, hb⟩
  | missing nm => dsimp only; exact u1_via_budget (.missing nm) nameOf input limit hist i (i + 1 + n) [] w hep (by omega) ⟨hf, hb⟩

/-- The loop keeps the invariant, so it ends within `writer->size`. -/
theorem u1_loop_fits (H : EH) (nameOf : Nat → Option Str) (input : Str) (limit : Nat)
    (hv : ∀ c ∈ input, c ≤ maxUnicode) :
    ∀ (fuel : Nat) (hist : List EncView) (i : Nat) (w : U8W), i ≤ input.length →
      U1Inv input.length i w →
      (u1Loop H nameOf input limit fuel hist i w).1.fits = true ∧
      ((u1Loop H nameOf input limit fuel hist i w).1.out.length : Int) ≤
        (u1Loop H nameOf input limit fuel hist i w).1.size := by
  intro fuel
  induction fuel with
  | zero =>
    intro hist i w _ ⟨hf, hb⟩
    simp only [u1Loop]; exact ⟨hf, by omega⟩
  | succ fuel ih =>
    intro hist i w hi hw
    cases hd : input.drop i with
    | nil =>
      simp only [u1Loop, hd]
      obtain ⟨hf, hb⟩ := hw
      exact ⟨hf, by omega⟩
    | cons ch rest =>
      have hL := lt_of_drop hd
      by_cases hs : ch < limit
      · simp only [u1Loop, hd, hs, if_true]
        apply ih hist (i + 1) _ (by omega)
        obtain ⟨hf, hb⟩ := hw
        simp only [U8W.put, U1Inv, Bool.and_eq_true, decide_eq_true_eq, List.length_append, List.length_singleton]
        exact ⟨⟨hf, by omega⟩, by omega⟩
      · rw [u1_loop_bad H nameOf input limit fuel hist i ch rest w hd hs]
        have := u1_bad_budget H nameOf input limit hist i ch rest w hd hv hw
        revert this
        cases u1Step H nameOf input limit hist i rest with
        | stop e ops => exact id
        | go h j ops => intro ⟨hj, hinv⟩; exact ih h j _ hj hinv

/-- `unicode_encode_ucs1`'s loop never writes past `writer->size`, for every string of code points
and every error handler. -/
theorem ucs1Encoder_fits (s : Str) (limit : Nat) (H : EH) (nameOf : Nat → Option Str) (fuel : Nat)
    (hv : ∀ c ∈ s, c ≤ maxUnicode) :
    (ucs1Encoder s limit H nameOf fuel).1.fits = true ∧
      ((ucs1Encoder s limit H nameOf fuel).1.out.length : Int) ≤ (ucs1Encoder s limit H nameOf fuel).1.size := by
  unfold ucs1Encoder
  apply u1_loop_fits H nameOf s limit hv fuel [] 0 _ (Nat.zero_le _)
  simp [U1Inv]

end PyLean.UnicodeObj
