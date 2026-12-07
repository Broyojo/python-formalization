import PyLean.UnicodeObj.CodecUtf8Enc

/-!
The writer of the 3.15 UTF-8 encoder (CodecUtf8Enc.lean) never writes past `writer->size`,
whatever the error handler does.

`surStep` restates what one round of `u8EncLoop` does at a surrogate as the writer operations it
performs (`Op`) and where it goes next; `loop_sur` proves the restatement equal to the loop. It is a
proof device: every theorem below is about `u8EncLoop` itself.
-/

namespace PyLean.UnicodeObj

open PyLean

/-- A writer operation. -/
inductive Op where
  | put (b : Bytes)
  | grow (n : Nat)
  | shrink (n : Nat)

def Op.apply : Op → U8W → U8W
  | .put b, w => w.put b
  | .grow n, w => w.grow n
  | .shrink n, w => w.shrink n

def applyOps : List Op → U8W → U8W
  | [], w => w
  | o :: os, w => applyOps os (o.apply w)

/-- The bytes a list of operations writes. -/
def opsBytes : List Op → Bytes
  | [] => []
  | .put b :: os => b ++ opsBytes os
  | _ :: os => opsBytes os

theorem applyOps_out : ∀ (ops : List Op) (w : U8W), (applyOps ops w).out = w.out ++ opsBytes ops := by
  intro ops
  induction ops with
  | nil => intro w; simp [applyOps, opsBytes]
  | cons o os ih =>
    intro w
    cases o <;> simp [applyOps, opsBytes, Op.apply, ih, U8W.put, U8W.grow, U8W.shrink]

/-- What one round at a surrogate does. -/
inductive SurStep where
  | stop (e : PyExc) (ops : List Op)
  | go (hist : List EncView) (j : Nat) (ops : List Op)

/-- The `default:` branch from `startpos`, after the operations `pre`. -/
def viaStep (H : EH) (nameOf : Nat → Option Str) (input : Str) (mcs : Nat) (hist : List EncView)
    (startpos endpos : Nat) (pre : List Op) : SurStep :=
  match encHandlerStep H nameOf "utf-8" .utf8 "surrogates not allowed" input hist startpos endpos with
  | .error e => .stop e pre
  | .ok (hist', rep, newpos) =>
    let adj := if newpos < startpos then Op.grow (mcs * (startpos - newpos))
      else Op.shrink (mcs * (newpos - startpos))
    match rep with
    | .bytes b => .go hist' newpos (pre ++ [adj, .grow b.length, .put b])
    | .str r =>
      if r.all (· < 128) then .go hist' newpos (pre ++ [adj, .grow r.length, .put r])
      else .stop (encodeError "utf-8" input startpos endpos "surrogates not allowed") (pre ++ [adj])

/-- One round of `u8EncLoop` at a surrogate at `i`, followed by `rest`. -/
def surStep (H : EH) (nameOf : Nat → Option Str) (input : Str) (mcs : Nat) (hist : List EncView)
    (i : Nat) (rest : List Nat) : SurStep :=
  let endpos := i + 1 + surRunLen rest
  let run := (input.drop i).take (endpos - i)
  match H with
  | .std .replace => .go hist endpos [.put (List.replicate (endpos - i) 63)]
  | .std .ignore => .go hist endpos []
  | .std .surrogatepass => .go hist endpos [.put (run.flatMap (surrogatePassBytes .utf8))]
  | .std .backslashreplace =>
    match replSize bsIncr run 0 with
    | .error e => .stop e []
    | .ok n => .go hist endpos [.shrink (mcs * (endpos - i)), .grow n, .put (run.flatMap escapeEncodeChar)]
  | .std .xmlcharrefreplace =>
    match replSize xmlIncr run 0 with
    | .error e => .stop e []
    | .ok n => .go hist endpos [.shrink (mcs * (endpos - i)), .grow n, .put (run.flatMap xmlRef)]
  | .std .surrogateescape =>
    let k := (run.takeWhile escapable).length
    if i + k ≥ endpos then .go hist endpos [.put ((run.take k).map (· % 256))]
    else viaStep H nameOf input mcs hist (i + k) endpos [.put ((run.take k).map (· % 256))]
  | _ => viaStep H nameOf input mcs hist i endpos []

theorem loop_via (H : EH) (nameOf : Nat → Option Str) (input : Str) (mcs fuel : Nat)
    (hist : List EncView) (sp ep : Nat) (pre : List Op) (w : U8W) :
    (match encHandlerStep H nameOf "utf-8" .utf8 "surrogates not allowed" input hist sp ep with
      | .error e => (applyOps pre w, Except.error e)
      | .ok (hist', rep, newpos) =>
        let w := if newpos < sp then (applyOps pre w).grow (mcs * (sp - newpos))
          else (applyOps pre w).shrink (mcs * (newpos - sp))
        match rep with
        | .bytes b => u8EncLoop H nameOf input mcs fuel hist' newpos ((w.grow b.length).put b)
        | .str r =>
          if r.all (· < 128) then u8EncLoop H nameOf input mcs fuel hist' newpos ((w.grow r.length).put r)
          else (w, .error (encodeError "utf-8" input sp ep "surrogates not allowed"))) =
    match viaStep H nameOf input mcs hist sp ep pre with
    | .stop e ops => (applyOps ops w, .error e)
    | .go h j ops => u8EncLoop H nameOf input mcs fuel h j (applyOps ops w) := by
  have app : ∀ (a b : List Op) (w : U8W), applyOps (a ++ b) w = applyOps b (applyOps a w) := by
    intro a; induction a with
    | nil => intro b w; rfl
    | cons o os ih => intro b w; exact ih b _
  unfold viaStep
  cases encHandlerStep H nameOf "utf-8" .utf8 "surrogates not allowed" input hist sp ep with
  | error e => rfl
  | ok v =>
    obtain ⟨hist', rep, newpos⟩ := v
    dsimp only
    by_cases hn : newpos < sp
    · cases rep with
      | bytes b => simp [hn, app, applyOps, Op.apply]
      | str r => by_cases hr : r.all (· < 128) = true <;> simp [hn, hr, app, applyOps, Op.apply]
    · cases rep with
      | bytes b => simp [hn, app, applyOps, Op.apply]
      | str r => by_cases hr : r.all (· < 128) = true <;> simp [hn, hr, app, applyOps, Op.apply]

/-- `u8EncLoop` at a surrogate is `surStep`. -/
theorem loop_sur (H : EH) (nameOf : Nat → Option Str) (input : Str) (mcs fuel : Nat)
    (hist : List EncView) (i : Nat) (ch : Nat) (rest : List Nat) (w : U8W)
    (hd : input.drop i = ch :: rest) (hs : isSurrogate ch = true) :
    u8EncLoop H nameOf input mcs (fuel + 1) hist i w =
      match surStep H nameOf input mcs hist i rest with
      | .stop e ops => (applyOps ops w, .error e)
      | .go h j ops => u8EncLoop H nameOf input mcs fuel h j (applyOps ops w) := by
  have via := fun sp pre w => loop_via H nameOf input mcs fuel hist sp (i + 1 + surRunLen rest) pre w
  simp only [u8EncLoop, hd, hs, Bool.not_true, Bool.false_eq_true, if_false]
  unfold surStep
  simp only [hd]
  cases H with
  | std h =>
    cases h with
    | replace | ignore | surrogatepass => rfl
    | backslashreplace =>
      dsimp only
      unfold replWrite
      cases replSize bsIncr ((ch :: rest).take (i + 1 + surRunLen rest - i)) 0 <;> rfl
    | xmlcharrefreplace =>
      dsimp only
      unfold replWrite
      cases replSize xmlIncr ((ch :: rest).take (i + 1 + surRunLen rest - i)) 0 <;> rfl
    | surrogateescape =>
      dsimp only
      generalize (List.takeWhile escapable ((ch :: rest).take (i + 1 + surRunLen rest - i))).length = K
      by_cases hk : i + K ≥ i + 1 + surRunLen rest
      · rw [if_pos hk, if_pos hk]; rfl
      · rw [if_neg hk, if_neg hk]; exact via _ [.put _] w
    | strict => exact via i [] w
    | namereplace => exact via i [] w
  | custom cb => exact via i [] w
  | missing n => exact via i [] w

/-! ## What the loop writes does not depend on the writer -/

theorem loop_out (H : EH) (nameOf : Nat → Option Str) (input : Str) (mcs : Nat) :
    ∀ (fuel : Nat) (hist : List EncView) (i : Nat) (w1 w2 : U8W),
      (u8EncLoop H nameOf input mcs fuel hist i w1).2 = (u8EncLoop H nameOf input mcs fuel hist i w2).2 ∧
      ∃ X, (u8EncLoop H nameOf input mcs fuel hist i w1).1.out = w1.out ++ X ∧
        (u8EncLoop H nameOf input mcs fuel hist i w2).1.out = w2.out ++ X := by
  intro fuel
  induction fuel with
  | zero => intro hist i w1 w2; exact ⟨by simp [u8EncLoop], [], by simp [u8EncLoop], by simp [u8EncLoop]⟩
  | succ fuel ih =>
    intro hist i w1 w2
    have R : ∀ (hist : List EncView) (i : Nat) (ops : List Op),
        (u8EncLoop H nameOf input mcs fuel hist i (applyOps ops w1)).2 =
          (u8EncLoop H nameOf input mcs fuel hist i (applyOps ops w2)).2 ∧
        ∃ X, (u8EncLoop H nameOf input mcs fuel hist i (applyOps ops w1)).1.out = w1.out ++ X ∧
          (u8EncLoop H nameOf input mcs fuel hist i (applyOps ops w2)).1.out = w2.out ++ X := by
      intro hist i ops
      obtain ⟨e, X, h3, h4⟩ := ih hist i (applyOps ops w1) (applyOps ops w2)
      refine ⟨e, opsBytes ops ++ X, ?_, ?_⟩
      · rw [h3, applyOps_out, List.append_assoc]
      · rw [h4, applyOps_out, List.append_assoc]
    cases hd : input.drop i with
    | nil => simp only [u8EncLoop, hd]; exact ⟨by simp, [], by simp, by simp⟩
    | cons ch rest =>
      by_cases hs : isSurrogate ch = true
      · rw [loop_sur H nameOf input mcs fuel hist i ch rest w1 hd hs,
          loop_sur H nameOf input mcs fuel hist i ch rest w2 hd hs]
        cases surStep H nameOf input mcs hist i rest with
        | stop e ops => exact ⟨rfl, opsBytes ops, applyOps_out ops w1, applyOps_out ops w2⟩
        | go h j ops => exact R h j ops
      · simp only [u8EncLoop, hd, hs, Bool.not_false, if_true]
        exact R hist (i + 1) [.put (utf8EncodeChar ch)]

/-- The loop's result and the bytes it writes, from an empty writer. -/
def u8Out (H : EH) (nameOf : Nat → Option Str) (input : Str) (mcs fuel : Nat) (hist : List EncView)
    (i : Nat) : Py Bytes :=
  (u8EncLoop H nameOf input mcs fuel hist i { out := [], size := 0 }).2.map
    (fun _ => (u8EncLoop H nameOf input mcs fuel hist i { out := [], size := 0 }).1.out)

theorem loop_u8Out (H : EH) (nameOf : Nat → Option Str) (input : Str) (mcs fuel : Nat)
    (hist : List EncView) (i : Nat) (w : U8W) :
    (u8EncLoop H nameOf input mcs fuel hist i w).2.map (fun _ => (u8EncLoop H nameOf input mcs fuel hist i w).1.out) =
      (u8Out H nameOf input mcs fuel hist i).map (w.out ++ ·) := by
  obtain ⟨e, X, h1, h2⟩ := loop_out H nameOf input mcs fuel hist i w { out := [], size := 0 }
  unfold u8Out
  rw [h1, h2, e]
  cases (u8EncLoop H nameOf input mcs fuel hist i { out := [], size := 0 }).2 <;> rfl

/-! ## The budget -/

theorem drop_succ_of {input : Str} {i ch : Nat} {rest : List Nat} (hd : input.drop i = ch :: rest) :
    input.drop (i + 1) = rest := by
  rw [← List.drop_drop, hd]; rfl

theorem lt_of_drop {input : Str} {i ch : Nat} {rest : List Nat} (hd : input.drop i = ch :: rest) :
    i + 1 + rest.length = input.length := by
  have := congrArg List.length hd
  simp at this; omega

theorem mem_of_drop {input : Str} {i ch : Nat} {rest : List Nat} (hd : input.drop i = ch :: rest) :
    ch ∈ input ∧ ∀ x ∈ rest, x ∈ input := by
  have h : ∀ x ∈ ch :: rest, x ∈ input := fun x hx => List.mem_of_mem_drop (hd ▸ hx)
  exact ⟨h ch List.mem_cons_self, fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

theorem takeWhile_len_le (p : Nat → Bool) (l : List Nat) : (l.takeWhile p).length ≤ l.length :=
  List.Sublist.length_le (List.takeWhile_sublist p)

theorem take_takeWhile (p : Nat → Bool) : ∀ (l : List Nat), l.take (l.takeWhile p).length = l.takeWhile p := by
  intro l
  induction l with
  | nil => rfl
  | cons a t ih => by_cases h : p a = true <;> simp [List.takeWhile_cons, h, ih]

theorem mem_takeWhile {p : Nat → Bool} : ∀ {l : List Nat} {x : Nat}, x ∈ l.takeWhile p → p x = true := by
  intro l
  induction l with
  | nil => intro x h; simp at h
  | cons a t ih =>
    intro x h
    by_cases hp : p a = true
    · simp only [List.takeWhile_cons, hp, if_true, List.mem_cons] at h
      rcases h with rfl | h
      · exact hp
      · exact ih h
    · simp [List.takeWhile_cons, hp] at h

/-- The run of `surStep`: the surrogate and the surrogates after it. -/
theorem run_eq {input : Str} {i ch : Nat} {rest : List Nat} (hd : input.drop i = ch :: rest) :
    (input.drop i).take (i + 1 + surRunLen rest - i) = ch :: rest.takeWhile isSurrogate := by
  rw [hd, show i + 1 + surRunLen rest - i = surRunLen rest + 1 by omega, List.take_succ_cons]
  unfold surRunLen
  rw [take_takeWhile]

theorem run_sur {rest : List Nat} {ch : Nat} (hs : isSurrogate ch = true) :
    ∀ x ∈ ch :: rest.takeWhile isSurrogate, isSurrogate x = true := by
  intro x hx
  rcases List.mem_cons.1 hx with rfl | hx
  · exact hs
  · exact mem_takeWhile hx

theorem replSize_ok (incr : Nat → Nat) : ∀ (l : List Nat) (acc n : Nat), replSize incr l acc = .ok n →
    n = acc + (l.map incr).sum := by
  intro l
  induction l with
  | nil => intro acc n h; simp [replSize] at h; simp [h]
  | cons c t ih =>
    intro acc n h
    simp only [replSize] at h
    split at h
    · cases h
    · rw [ih _ _ h]; simp; omega

theorem flat_len (gen : Nat → Bytes) (incr : Nat → Nat) : ∀ (l : List Nat), (∀ c ∈ l, (gen c).length = incr c) →
    (l.flatMap gen).length = (l.map incr).sum := by
  intro l
  induction l with
  | nil => intro; rfl
  | cons c t ih =>
    intro h
    simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
    rw [h c List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem u8_escape_len (c : Nat) : (escapeEncodeChar c).length = bsIncr c := by
  unfold escapeEncodeChar bsIncr
  by_cases h1 : c ≤ 0xff
  · have h2 : c < 0x100 := by omega
    simp [h1, h2, hexDigits]
  · by_cases h2 : c ≤ 0xffff
    · have h3 : ¬ c < 0x100 := by omega
      have h4 : c < 0x10000 := by omega
      simp [h1, h2, h3, h4, hexDigits]
    · have h3 : ¬ c < 0x100 := by omega
      have h4 : ¬ c < 0x10000 := by omega
      simp [h1, h2, h3, h4, hexDigits]

theorem decChars_succ (f n : Nat) (acc : List Nat) : decChars (f + 1) n acc =
    if n / 10 = 0 then (48 + n % 10) :: acc else decChars f (n / 10) ((48 + n % 10) :: acc) := rfl

theorem decChars5 (f n : Nat) (acc : List Nat) (h1 : 10000 ≤ n) (h2 : n < 100000) :
    (decChars (f + 5) n acc).length = acc.length + 5 := by
  rw [show f + 5 = f + 4 + 1 from rfl, decChars_succ, if_neg (by omega),
    show f + 4 = f + 3 + 1 from rfl, decChars_succ, if_neg (by omega),
    show f + 3 = f + 2 + 1 from rfl, decChars_succ, if_neg (by omega),
    show f + 2 = f + 1 + 1 from rfl, decChars_succ, if_neg (by omega),
    decChars_succ, if_pos (by omega)]
  simp

theorem xml_len_sur (c : Nat) (hs : isSurrogate c = true) : (xmlRef c).length = xmlIncr c := by
  simp only [isSurrogate, Bool.and_eq_true, decide_eq_true_eq] at hs
  unfold xmlRef xmlIncr
  rw [show c + 1 = (c - 4) + 5 by omega]
  simp only [List.length_append, List.length_cons, List.length_nil, decChars5 _ c [] (by omega) (by omega)]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]

/-- The bytes of a character fit the encoder's `max_char_size`, and a string with a surrogate has
`max_char_size` at least 3. -/
theorem char_fits (s : Str) (c : Nat) (hc : c ∈ s) :
    (utf8EncodeChar c).length ≤ mcsOf (canonicalKind s) ∧
      (isSurrogate c = true → 3 ≤ mcsOf (canonicalKind s)) := by
  have hm : c ≤ maxCharOf s := foldl_max_mem s 0 c hc
  have hk : mcsOf (canonicalKind s) =
      if maxCharOf s < 256 then 2 else if maxCharOf s < 65536 then 3 else 4 := by
    unfold canonicalKind kindOfMax
    by_cases a : maxCharOf s < 128 <;> by_cases b : maxCharOf s < 256 <;>
      by_cases d : maxCharOf s < 65536 <;> simp [a, b, d, mcsOf] <;> omega
  have hl : (utf8EncodeChar c).length =
      if c < 0x80 then 1 else if c < 0x800 then 2 else if c < 0x10000 then 3 else 4 := by
    unfold utf8EncodeChar
    by_cases a : c < 0x80 <;> by_cases b : c < 0x800 <;> by_cases d : c < 0x10000 <;> simp [a, b, d]
  rw [hk, hl]
  constructor
  · split <;> split <;> (try split) <;> (try split) <;> (try split) <;> omega
  · intro hs
    simp only [isSurrogate, Bool.and_eq_true, decide_eq_true_eq] at hs
    split <;> (try split) <;> omega

/-- The invariant: every write so far fit, and what is left of `writer->size` covers
`max_char_size` for each character not yet encoded. -/
def U8Inv (mcs L i : Nat) (w : U8W) : Prop :=
  w.fits = true ∧ ((w.out.length + mcs * (L - i) : Nat) : Int) ≤ w.size

theorem newpos_le {H : EH} {nameOf : Nat → Option Str} {input : Str} {hist hist' : List EncView}
    {sp ep newpos : Nat} {rep : EncRep} (hep : ep ≤ input.length)
    (hh : encHandlerStep H nameOf "utf-8" .utf8 "surrogates not allowed" input hist sp ep =
      .ok (hist', rep, newpos)) : newpos ≤ input.length := by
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

theorem applyOps_append : ∀ (a b : List Op) (w : U8W), applyOps (a ++ b) w = applyOps b (applyOps a w) := by
  intro a; induction a with
  | nil => intro b w; rfl
  | cons o os ih => intro b w; exact ih b _

theorem via_budget (H : EH) (nameOf : Nat → Option Str) (input : Str) (mcs : Nat) (hist : List EncView)
    (sp ep : Nat) (pre : List Op) (w : U8W) (hep : ep ≤ input.length) (hsp : sp ≤ input.length)
    (hw : U8Inv mcs input.length sp (applyOps pre w)) :
    match viaStep H nameOf input mcs hist sp ep pre with
    | .stop _ ops => (applyOps ops w).fits = true ∧ ((applyOps ops w).out.length : Int) ≤ (applyOps ops w).size
    | .go _ j ops => j ≤ input.length ∧ U8Inv mcs input.length j (applyOps ops w) := by
  obtain ⟨hf, hb⟩ := hw
  unfold viaStep
  cases hh : encHandlerStep H nameOf "utf-8" .utf8 "surrogates not allowed" input hist sp ep with
  | error e => exact ⟨hf, by omega⟩
  | ok val =>
    obtain ⟨hist', rep, newpos⟩ := val
    have hnp := newpos_le hep hh
    dsimp only
    generalize hv : applyOps pre w = v at hf hb
    have m1 : mcs * (newpos - sp) ≤ mcs * (input.length - sp) := Nat.mul_le_mul_left _ (by omega)
    have key : ∀ (b : Bytes), newpos ≤ input.length ∧
        U8Inv mcs input.length newpos (applyOps [if newpos < sp then Op.grow (mcs * (sp - newpos))
          else Op.shrink (mcs * (newpos - sp)), .grow b.length, .put b] v) := by
      intro b
      refine ⟨hnp, ?_⟩
      by_cases hn : newpos < sp
      · have e1 : mcs * (input.length - newpos) = mcs * (input.length - sp) + mcs * (sp - newpos) := by
          rw [← Nat.mul_add]; congr 1; omega
        simp only [hn, if_true, applyOps, Op.apply, U8W.put, U8W.grow, U8Inv, Bool.and_eq_true,
          decide_eq_true_eq, List.length_append]
        generalize mcs * (input.length - newpos) = A at *
        generalize mcs * (input.length - sp) = B at *
        generalize mcs * (sp - newpos) = C at *
        exact ⟨⟨hf, by omega⟩, by omega⟩
      · have e1 : mcs * (input.length - sp) = mcs * (input.length - newpos) + mcs * (newpos - sp) := by
          rw [← Nat.mul_add]; congr 1; omega
        simp only [hn, if_false, applyOps, Op.apply, U8W.put, U8W.grow, U8W.shrink, U8Inv, Bool.and_eq_true,
          decide_eq_true_eq, List.length_append]
        generalize mcs * (input.length - newpos) = A at *
        generalize mcs * (input.length - sp) = B at *
        generalize mcs * (newpos - sp) = C at *
        exact ⟨⟨hf, by omega⟩, by omega⟩
    cases rep with
    | bytes b => dsimp only; rw [applyOps_append, hv]; exact key b
    | str r =>
      dsimp only
      by_cases hr : r.all (· < 128) = true
      · simp only [hr, if_true]; rw [applyOps_append, hv]; exact key r
      · simp only [hr, Bool.false_eq_true, if_false]
        rw [applyOps_append, hv]
        by_cases hn : newpos < sp
        · simp only [hn, if_true, applyOps, Op.apply, U8W.grow]
          exact ⟨hf, by omega⟩
        · simp only [hn, if_false, applyOps, Op.apply, U8W.shrink]
          exact ⟨hf, by omega⟩

theorem flat_pass_len : ∀ (l : List Nat), (l.flatMap (surrogatePassBytes .utf8)).length = 3 * l.length := by
  intro l
  induction l with
  | nil => rfl
  | cons c t ih => simp only [List.flatMap_cons, List.length_append, ih, List.length_cons]; simp [surrogatePassBytes]; omega

theorem sur_budget (H : EH) (nameOf : Nat → Option Str) (input : Str) (mcs : Nat) (hist : List EncView)
    (i ch : Nat) (rest : List Nat) (w : U8W) (hd : input.drop i = ch :: rest) (hs : isSurrogate ch = true)
    (h3 : 3 ≤ mcs) (hw : U8Inv mcs input.length i w) :
    match surStep H nameOf input mcs hist i rest with
    | .stop _ ops => (applyOps ops w).fits = true ∧ ((applyOps ops w).out.length : Int) ≤ (applyOps ops w).size
    | .go _ j ops => j ≤ input.length ∧ U8Inv mcs input.length j (applyOps ops w) := by
  have hL := lt_of_drop hd
  have hr := run_eq hd
  have hrs := run_sur (rest := rest) hs
  have hrl : surRunLen rest ≤ rest.length := takeWhile_len_le _ _
  have hrunl : (ch :: rest.takeWhile isSurrogate).length = surRunLen rest + 1 := by
    simp only [List.length_cons]; rfl
  generalize hn : surRunLen rest = n at hr hrl hrunl
  generalize hrun : ch :: rest.takeWhile isSurrogate = run at hr hrs hrunl
  obtain ⟨hf, hb⟩ := hw
  have e0 : i + 1 + n - i = n + 1 := by omega
  have e1 : mcs * (input.length - i) = mcs * (input.length - (i + 1 + n)) + mcs * (n + 1) := by
    rw [← Nat.mul_add]; congr 1; omega
  have e2 : n + 1 ≤ mcs * (n + 1) := Nat.le_mul_of_pos_left _ (by omega)
  have e3 : 3 * (n + 1) ≤ mcs * (n + 1) := Nat.mul_le_mul_right _ h3
  have hep : i + 1 + n ≤ input.length := by omega
  have hr2 : (input.drop i).take (n + 1) = run := by rw [← e0]; exact hr
  unfold surStep
  simp only [hn, e0, hr2]
  cases H with
  | std h =>
    cases h with
    | replace =>
      dsimp only
      refine ⟨hep, ?_⟩
      simp only [applyOps, Op.apply, U8W.put, U8Inv, Bool.and_eq_true, decide_eq_true_eq,
        List.length_append, List.length_replicate]
      generalize mcs * (input.length - i) = A at *
      generalize mcs * (input.length - (i + 1 + n)) = B at *
      generalize mcs * (n + 1) = N at *
      exact ⟨⟨hf, by omega⟩, by omega⟩
    | ignore =>
      dsimp only
      refine ⟨hep, hf, ?_⟩
      simp only [applyOps]
      generalize mcs * (input.length - i) = A at *
      generalize mcs * (input.length - (i + 1 + n)) = B at *
      generalize mcs * (n + 1) = N at *
      omega
    | surrogatepass =>
      dsimp only
      refine ⟨hep, ?_⟩
      simp only [applyOps, Op.apply, U8W.put, U8Inv, Bool.and_eq_true, decide_eq_true_eq,
        List.length_append, flat_pass_len, hrunl]
      generalize mcs * (input.length - i) = A at *
      generalize mcs * (input.length - (i + 1 + n)) = B at *
      generalize mcs * (n + 1) = N at *
      exact ⟨⟨hf, by omega⟩, by omega⟩
    | backslashreplace =>
      dsimp only
      cases hrs' : replSize bsIncr run 0 with
      | error e => exact ⟨hf, by simp only [applyOps]; omega⟩
      | ok m =>
        have hm := replSize_ok _ _ _ _ hrs'
        have hl := flat_len escapeEncodeChar bsIncr run (fun c _ => u8_escape_len c)
        dsimp only
        refine ⟨hep, ?_⟩
        simp only [applyOps, Op.apply, U8W.put, U8W.grow, U8W.shrink, U8Inv, Bool.and_eq_true,
          decide_eq_true_eq, List.length_append, e0]
        generalize mcs * (input.length - i) = A at *
        generalize mcs * (input.length - (i + 1 + n)) = B at *
        have hs1 : mcs * (i + 1 + n - i) = mcs * (n + 1) := by rw [e0]
        rw [hl, hm]
        generalize mcs * (i + 1 + n - i) = D at *
        generalize mcs * (n + 1) = N at *
        generalize (run.map bsIncr).sum = S at *
        exact ⟨⟨hf, decide_eq_true (by omega)⟩, by omega⟩
    | xmlcharrefreplace =>
      dsimp only
      cases hrs' : replSize xmlIncr run 0 with
      | error e => exact ⟨hf, by simp only [applyOps]; omega⟩
      | ok m =>
        have hm := replSize_ok _ _ _ _ hrs'
        have hl := flat_len xmlRef xmlIncr run (fun c hc => xml_len_sur c (hrs c hc))
        dsimp only
        refine ⟨hep, ?_⟩
        simp only [applyOps, Op.apply, U8W.put, U8W.grow, U8W.shrink, U8Inv, Bool.and_eq_true,
          decide_eq_true_eq, List.length_append, e0]
        generalize mcs * (input.length - i) = A at *
        generalize mcs * (input.length - (i + 1 + n)) = B at *
        have hs1 : mcs * (i + 1 + n - i) = mcs * (n + 1) := by rw [e0]
        rw [hl, hm]
        generalize mcs * (i + 1 + n - i) = D at *
        generalize mcs * (n + 1) = N at *
        generalize (run.map xmlIncr).sum = S at *
        exact ⟨⟨hf, decide_eq_true (by omega)⟩, by omega⟩
    | surrogateescape =>
      dsimp only
      generalize hk : (run.takeWhile escapable).length = k
      have hkl : k ≤ n + 1 := by rw [← hk, ← hrunl]; exact takeWhile_len_le _ _
      have hpl : ((run.take k).map (· % 256)).length = k := by simp [hrunl]; omega
      have hput : U8Inv mcs input.length (i + k) (applyOps [.put ((run.take k).map (· % 256))] w) := by
        have e4 : mcs * (input.length - i) = mcs * (input.length - (i + k)) + mcs * k := by
          rw [← Nat.mul_add]; congr 1; omega
        have e5 : k ≤ mcs * k := Nat.le_mul_of_pos_left _ (by omega)
        simp only [applyOps, Op.apply, U8W.put, U8Inv, Bool.and_eq_true, decide_eq_true_eq,
          List.length_append, hpl]
        generalize mcs * (input.length - i) = A at *
        generalize mcs * (input.length - (i + k)) = B at *
        generalize mcs * k = K at *
        exact ⟨⟨hf, by omega⟩, by omega⟩
      by_cases hc : i + k ≥ i + 1 + n
      · rw [if_pos hc]
        dsimp only
        refine ⟨hep, ?_⟩
        obtain ⟨h1, h2⟩ := hput
        refine ⟨h1, ?_⟩
        have : mcs * (input.length - (i + 1 + n)) ≤ mcs * (input.length - (i + k)) :=
          Nat.mul_le_mul_left _ (by omega)
        generalize mcs * (input.length - (i + 1 + n)) = B at *
        generalize mcs * (input.length - (i + k)) = C at *
        omega
      · rw [if_neg hc]
        exact via_budget (.std .surrogateescape) nameOf input mcs hist (i + k) (i + 1 + n) _ w hep (by omega) hput
    | strict => dsimp only; exact via_budget (.std .strict) nameOf input mcs hist i (i + 1 + n) [] w hep (by omega) ⟨hf, hb⟩
    | namereplace => dsimp only; exact via_budget (.std .namereplace) nameOf input mcs hist i (i + 1 + n) [] w hep (by omega) ⟨hf, hb⟩
  | custom cb => dsimp only; exact via_budget (.custom cb) nameOf input mcs hist i (i + 1 + n) [] w hep (by omega) ⟨hf, hb⟩
  | missing nm => dsimp only; exact via_budget (.missing nm) nameOf input mcs hist i (i + 1 + n) [] w hep (by omega) ⟨hf, hb⟩

/-- The loop keeps the invariant, so it ends within `writer->size`. -/
theorem loop_fits (H : EH) (nameOf : Nat → Option Str) (input : Str) (mcs : Nat)
    (hc : ∀ c ∈ input, (utf8EncodeChar c).length ≤ mcs)
    (h3 : ∀ c ∈ input, isSurrogate c = true → 3 ≤ mcs) :
    ∀ (fuel : Nat) (hist : List EncView) (i : Nat) (w : U8W), i ≤ input.length →
      U8Inv mcs input.length i w →
      (u8EncLoop H nameOf input mcs fuel hist i w).1.fits = true ∧
      ((u8EncLoop H nameOf input mcs fuel hist i w).1.out.length : Int) ≤
        (u8EncLoop H nameOf input mcs fuel hist i w).1.size := by
  intro fuel
  induction fuel with
  | zero =>
    intro hist i w _ ⟨hf, hb⟩
    simp only [u8EncLoop]; exact ⟨hf, by omega⟩
  | succ fuel ih =>
    intro hist i w hi hw
    cases hd : input.drop i with
    | nil =>
      simp only [u8EncLoop, hd]
      obtain ⟨hf, hb⟩ := hw
      exact ⟨hf, by omega⟩
    | cons ch rest =>
      obtain ⟨hmem, -⟩ := mem_of_drop hd
      have hL := lt_of_drop hd
      by_cases hs : isSurrogate ch = true
      · rw [loop_sur H nameOf input mcs fuel hist i ch rest w hd hs]
        have := sur_budget H nameOf input mcs hist i ch rest w hd hs (h3 ch hmem hs) hw
        revert this
        cases surStep H nameOf input mcs hist i rest with
        | stop e ops => exact id
        | go h j ops => intro ⟨hj, hinv⟩; exact ih h j _ hj hinv
      · simp only [u8EncLoop, hd, hs, Bool.not_false, if_true]
        apply ih hist (i + 1) _ (by omega)
        obtain ⟨hf, hb⟩ := hw
        have hcl := hc ch hmem
        have e1 : mcs * (input.length - i) = mcs * (input.length - (i + 1)) + mcs := by
          rw [show input.length - i = (input.length - (i + 1)) + 1 by omega, Nat.mul_succ]
        simp only [U8W.put, U8Inv, Bool.and_eq_true, decide_eq_true_eq, List.length_append]
        generalize mcs * (input.length - i) = A at *
        generalize mcs * (input.length - (i + 1)) = B at *
        exact ⟨⟨hf, by omega⟩, by omega⟩

/-- `STRINGLIB(utf8_encoder)` never writes past `writer->size`, for every string and every error
handler: a registered function may be called any number of times, return any replacement and any
position, behind the error included, and the writer still covers every write. -/
theorem utf8Encoder_fits (s : Str) (H : EH) (nameOf : Nat → Option Str) (fuel : Nat) :
    (utf8Encoder s H nameOf fuel).1.fits = true ∧
      ((utf8Encoder s H nameOf fuel).1.out.length : Int) ≤ (utf8Encoder s H nameOf fuel).1.size := by
  unfold utf8Encoder
  dsimp only
  split
  · exact ⟨rfl, by simp⟩
  · apply loop_fits H nameOf s _ (fun c hc => (char_fits s c hc).1) (fun c hc => (char_fits s c hc).2)
      fuel [] 0 _ (Nat.zero_le _)
    simp [U8Inv]

end PyLean.UnicodeObj
