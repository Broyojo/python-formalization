import PyLean.UnicodeObj.CodecUtf8EncBuf
import PyLean.UnicodeObj.CodecDispatch

/-!
What the 3.15 UTF-8 encoder (CodecUtf8Enc.lean) writes, for every string and every error handler,
against Table 3-6 of the Unicode Standard (`specUtf8`, CodecUtf8Spec.lean).

`Utf8EncodeResume` is the handler-level statement: at the first run of surrogates the encoder
calls the error handler once over the whole run, and either fails with what the handler raised,
refuses a non-ASCII `str` replacement, or writes the replacement and goes on, from the returned
position and with the handler's history, with the same loop. The handlers C writes out inline give
what the registered handler of the same name returns for that call, except for the refusals C makes
on its own (`u8Inline`): the size overflow of the `backslashreplace`/`xmlcharrefreplace` helpers,
and `surrogateescape` stopping at the first surrogate outside U+DC80..U+DCFF.
-/

namespace PyLean.UnicodeObj

open PyLean

theorem except_map_map {α β γ : Type} (f : β → γ) (g : α → β) (x : Py α) :
    (x.map g).map f = x.map (f ∘ g) := by cases x <;> rfl

theorem u8Out_def (H : EH) (nameOf : Nat → Option Str) (input : Str) (mcs fuel : Nat)
    (hist : List EncView) (i : Nat) : u8Out H nameOf input mcs fuel hist i =
      (u8EncLoop H nameOf input mcs fuel hist i { out := [], size := 0 }).2.map
        (fun _ => (u8EncLoop H nameOf input mcs fuel hist i { out := [], size := 0 }).1.out) := rfl

/-- A character that is not a surrogate. -/
theorem out_plain (H : EH) (nameOf : Nat → Option Str) (input : Str) (mcs fuel : Nat)
    (hist : List EncView) (i ch : Nat) (rest : List Nat) (hd : input.drop i = ch :: rest)
    (hs : isSurrogate ch = false) :
    u8Out H nameOf input mcs (fuel + 1) hist i =
      (u8Out H nameOf input mcs fuel hist (i + 1)).map (utf8EncodeChar ch ++ ·) := by
  rw [u8Out_def]
  simp only [u8EncLoop, hd, hs, Bool.not_false, if_true]
  rw [loop_u8Out]
  simp [U8W.put]

/-- A run of surrogates: `surStep`. -/
theorem out_sur (H : EH) (nameOf : Nat → Option Str) (input : Str) (mcs fuel : Nat)
    (hist : List EncView) (i ch : Nat) (rest : List Nat) (hd : input.drop i = ch :: rest)
    (hs : isSurrogate ch = true) :
    u8Out H nameOf input mcs (fuel + 1) hist i =
      match surStep H nameOf input mcs hist i rest with
      | .stop e _ => .error e
      | .go h j ops => (u8Out H nameOf input mcs fuel h j).map (opsBytes ops ++ ·) := by
  rw [u8Out_def, loop_sur H nameOf input mcs fuel hist i ch rest _ hd hs]
  cases surStep H nameOf input mcs hist i rest with
  | stop e ops => rfl
  | go h j ops =>
    dsimp only
    rw [loop_u8Out, applyOps_out]
    rfl

theorem out_end (H : EH) (nameOf : Nat → Option Str) (input : Str) (mcs fuel : Nat)
    (hist : List EncView) (i : Nat) (hd : input.drop i = []) :
    u8Out H nameOf input mcs (fuel + 1) hist i = .ok [] := by
  rw [u8Out_def]; simp [u8EncLoop, hd]; rfl

/-- Characters that are not surrogates go through one by one. -/
theorem out_prefix (H : EH) (nameOf : Nat → Option Str) (input : Str) (mcs : Nat) (hist : List EncView) :
    ∀ (pre r : List Nat) (fuel i : Nat), input.drop i = pre ++ r → (∀ c ∈ pre, isSurrogate c = false) →
      pre.length ≤ fuel →
      u8Out H nameOf input mcs fuel hist i =
        (u8Out H nameOf input mcs (fuel - pre.length) hist (i + pre.length)).map (pre.flatMap utf8EncodeChar ++ ·) := by
  intro pre
  induction pre with
  | nil => intro r fuel i _ _ _; simp; cases u8Out H nameOf input mcs fuel hist i <;> rfl
  | cons c t ih =>
    intro r fuel i hd hs hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    rw [out_plain H nameOf input mcs f hist i c (t ++ r) hd (hs c List.mem_cons_self)]
    rw [ih r f (i + 1) (by rw [drop_succ_of hd]; rfl) (fun x hx => hs x (List.mem_cons_of_mem _ hx))
      (by simp at hf; omega)]
    rw [except_map_map]
    simp only [List.length_cons, List.flatMap_cons]
    have e1 : f + 1 - (t.length + 1) = f - t.length := by omega
    have e2 : i + 1 + t.length = i + (t.length + 1) := by omega
    rw [e1, e2]
    congr 1
    funext x
    simp

/-! ## The handler call -/

/-- The replacement checks of codecs.h:415-424: `bytes` are taken as they are, a `str` must be
ASCII. -/
def u8RepOk : EncRep → Bool
  | .bytes _ => true
  | .str r => r.all (· < 128)

def u8RepBytes : EncRep → Bytes
  | .bytes b => b
  | .str r => r

/-- What C refuses on its own, before or instead of the handler: the size check of the
`backslashreplace` and `xmlcharrefreplace` helpers (unicodeobject.c:788-792, :863-867), and
`surrogateescape` reaching a surrogate outside U+DC80..U+DCFF (codecs.h:372-385), which it hands to
the registered handler from that surrogate on, which refuses it. -/
def u8Inline (H : EH) (input : Str) (p e : Nat) : Option PyExc :=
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
    if k < run.length then some (encodeError "utf-8" input (p + k) e "surrogates not allowed") else none
  | _ => none

/-- One call of the handler over `p..e`, then the same loop from the position it returned, with its
history (`unicode_encode_call_errorhandler`, unicodeobject.c:7189-7242). -/
def u8AfterCall (H : EH) (nameOf : Nat → Option Str) (input : Str) (mcs fuel : Nat)
    (hist : List EncView) (p e : Nat) : Py Bytes :=
  match encHandlerStep H nameOf "utf-8" .utf8 "surrogates not allowed" input hist p e with
  | .error x => .error x
  | .ok (hist', rep, newpos) =>
    if u8RepOk rep then (u8Out H nameOf input mcs fuel hist' newpos).map (u8RepBytes rep ++ ·)
    else .error (encodeError "utf-8" input p e "surrogates not allowed")

theorem flat_ascii (g : Nat → Bytes) (hg : ∀ c, ∀ x ∈ g c, x < 128) (l : List Nat) :
    (l.flatMap g).all (· < 128) = true := by
  simp only [List.all_eq_true, decide_eq_true_eq, List.mem_flatMap]
  intro x ⟨c, _, hx⟩
  exact hg c x hx

theorem run_len {input : Str} {i ch : Nat} {rest : List Nat} (hd : input.drop i = ch :: rest) :
    ((input.drop i).take (i + 1 + surRunLen rest - i)).length = i + 1 + surRunLen rest - i := by
  have := takeWhile_len_le isSurrogate rest
  unfold surRunLen
  rw [hd, List.length_take]; simp; omega

theorem all_takeWhile (p : Nat → Bool) (l : List Nat) (h : (l.takeWhile p).length = l.length) :
    l.all p = true := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    by_cases ha : p a = true
    · simp only [List.takeWhile_cons, ha, if_true, List.length_cons, Nat.add_right_cancel_iff] at h
      simp [ha, ih h]
    · simp [List.takeWhile_cons, ha] at h

theorem take_esc (l : List Nat) (h : ∀ x ∈ l, escapable x = true) :
    l.map (· % 256) = l.map (· - 0xdc00) := by
  apply List.map_congr_left
  intro x hx
  have := h x hx
  simp only [escapable, Bool.and_eq_true, decide_eq_true_eq] at this
  omega

theorem drop_takeWhile_head (p : Nat → Bool) : ∀ (l : List Nat),
    (l.takeWhile p).length < l.length → ∃ y t, l.drop (l.takeWhile p).length = y :: t ∧ p y = false := by
  intro l
  induction l with
  | nil => intro h; simp at h
  | cons a t ih =>
    intro h
    by_cases ha : p a = true
    · simp only [List.takeWhile_cons, ha, if_true, List.length_cons] at h ⊢
      obtain ⟨y, t', h1, h2⟩ := ih (by omega)
      exact ⟨y, t', by simpa using h1, h2⟩
    · simp only [List.takeWhile_cons, ha, Bool.false_eq_true, if_false, List.length_nil, List.drop_zero]
      exact ⟨a, t, rfl, by simpa using ha⟩

theorem opsBytes_append : ∀ (a b : List Op), opsBytes (a ++ b) = opsBytes a ++ opsBytes b
  | [], _ => rfl
  | o :: os, b => by cases o <;> simp [opsBytes, opsBytes_append os b]

theorem map_id' {α : Type} (x : Py α) : x.map (fun y => y) = x := by cases x <;> rfl

/-- The run step, in terms of the handler: `u8Inline`, then `u8AfterCall`. -/
theorem run_step (H : EH) (nameOf : Nat → Option Str) (input : Str) (mcs fuel : Nat)
    (hist : List EncView) (i ch : Nat) (rest : List Nat) (hd : input.drop i = ch :: rest)
    (hs : isSurrogate ch = true) :
    u8Out H nameOf input mcs (fuel + 1) hist i =
      match u8Inline H input i (i + 1 + surRunLen rest) with
      | some x => .error x
      | none => u8AfterCall H nameOf input mcs fuel hist i (i + 1 + surRunLen rest) := by
  rw [out_sur H nameOf input mcs fuel hist i ch rest hd hs]
  have hrl := run_len hd
  have hrs := run_sur (rest := rest) hs
  rw [← run_eq hd] at hrs
  unfold surStep u8Inline
  dsimp only
  generalize hR : (input.drop i).take (i + 1 + surRunLen rest - i) = run at hrl hrs ⊢
  generalize i + 1 + surRunLen rest = e at hrl hR ⊢
  -- the default branch
  have via : ∀ (H : EH) (pre : List Op), opsBytes pre = [] →
      (match viaStep H nameOf input mcs hist i e pre with
        | .stop x _ => (.error x : Py Bytes)
        | .go h j ops => (u8Out H nameOf input mcs fuel h j).map (opsBytes ops ++ ·)) =
      u8AfterCall H nameOf input mcs fuel hist i e := by
    intro H pre hpre
    unfold viaStep u8AfterCall
    cases encHandlerStep H nameOf "utf-8" .utf8 "surrogates not allowed" input hist i e with
    | error x => rfl
    | ok v =>
      obtain ⟨hist', rep, newpos⟩ := v
      cases rep with
      | bytes b =>
        simp only [u8RepOk, u8RepBytes, if_true]
        congr 1; funext y; split <;> simp [opsBytes_append, opsBytes, hpre]
      | str r =>
        simp only [u8RepOk, u8RepBytes]
        by_cases hr : r.all (· < 128) = true
        · simp only [hr, if_true]; congr 1; funext y; split <;> simp [opsBytes_append, opsBytes, hpre]
        · simp [hr]
  cases H with
  | std h =>
    cases h with
    | replace =>
      simp only [u8AfterCall, encHandlerStep, encodeHandlerCall, hR, hrl, u8RepOk, u8RepBytes,
        opsBytes, List.append_nil]
      have hx : ((List.replicate (e - i) 63).all fun x => decide (x < 128)) = true := by
        simp [List.all_eq_true, List.mem_replicate]
      simp only [hx, ↓reduceIte]
    | ignore =>
      simp only [u8AfterCall, encHandlerStep, encodeHandlerCall, u8RepOk, u8RepBytes, opsBytes,
        List.all_nil, if_true, List.nil_append]
    | surrogatepass =>
      have hall : run.all isSurrogate = true := by simpa using hrs
      simp [u8AfterCall, encHandlerStep, encodeHandlerCall, hR, hall, u8RepOk, u8RepBytes, opsBytes]
    | backslashreplace =>
      cases replSize bsIncr run 0 with
      | error x => rfl
      | ok m =>
        simp only [u8AfterCall, encHandlerStep, encodeHandlerCall, hR, u8RepOk, u8RepBytes, opsBytes,
          List.append_nil]
        simp only [flat_ascii _ (fun c => (replacementsAscii_proven c).1) run, ↓reduceIte]
    | xmlcharrefreplace =>
      cases replSize xmlIncr run 0 with
      | error x => rfl
      | ok m =>
        simp only [u8AfterCall, encHandlerStep, encodeHandlerCall, hR, u8RepOk, u8RepBytes, opsBytes,
          List.append_nil]
        simp only [flat_ascii _ (fun c => (replacementsAscii_proven c).2) run, ↓reduceIte]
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
        unfold viaStep
        simp only [encHandlerStep, encodeHandlerCall, hrun2, hbad, Bool.false_eq_true, if_false]
      · rw [if_pos (show i + (run.takeWhile escapable).length ≥ e by omega), if_neg hk]
        have hl : (run.takeWhile escapable).length = run.length := by omega
        have hall := all_takeWhile escapable run hl
        have hall' : ∀ x ∈ run, escapable x = true := by simpa using hall
        simp only [u8AfterCall, encHandlerStep, encodeHandlerCall, hR]
        have : (run.all fun c => decide (0xdc80 ≤ c) && decide (c ≤ 0xdcff)) = true := hall
        simp only [this, ↓reduceIte]
        simp only [u8RepOk, u8RepBytes, if_true, opsBytes, List.append_nil, hl, List.take_length]
        rw [take_esc run hall']
    | strict => exact via (.std .strict) [] rfl
    | namereplace => exact via (.std .namereplace) [] rfl
  | custom cb => exact via (.custom cb) [] rfl
  | missing nm => exact via (.missing nm) [] rfl

/-! ## The encoder from the start -/

/-- `max_char_size` of the string, and whether `size > PY_SSIZE_T_MAX / max_char_size`
(codecs.h:282). -/
def u8Mcs (s : Str) : Nat := mcsOf (canonicalKind s)
def u8TooBig (s : Str) : Bool := decide ((s.length : Int) > ssizeMax / (u8Mcs s : Int))

theorem finish_eq (w : U8W) (r : Py Unit) (h : (w.out.length : Int) ≤ w.size) :
    u8Finish w r = r.map (fun _ => w.out) := by
  cases r with
  | error e => rfl
  | ok u => cases u; simp only [u8Finish, h, if_true]; rfl

/-- When there is no cache, `unicode_encode_utf8` is the loop from the start: the size check, and
otherwise what the loop writes, since `PyBytesWriter_FinishWithPointer` never refuses
(`utf8Encoder_fits`). -/
theorem encode_loop (s : Str) (filled : Bool) (H : EH) (nameOf : Nat → Option Str) (fuel : Nat)
    (hc : utf8CacheOf s filled = none) :
    unicodeEncodeUtf8 (.str s filled) H nameOf fuel =
      if u8TooBig s then .error wideMemoryError else u8Out H nameOf s (u8Mcs s) fuel [] 0 := by
  have hfits := utf8Encoder_fits s H nameOf fuel
  unfold unicodeEncodeUtf8
  simp only [hc]
  revert hfits
  unfold utf8Encoder u8TooBig u8Mcs
  dsimp only
  by_cases hb : (s.length : Int) > ssizeMax / (mcsOf (canonicalKind s) : Int)
  · simp only [hb, if_true, decide_true]; intro _; rfl
  · simp only [hb, if_false, decide_false, Bool.false_eq_true]
    intro ⟨_, hle⟩
    rw [finish_eq _ _ hle, loop_u8Out]
    simp only [List.nil_append]
    exact map_id' _

theorem clean_out (H : EH) (nameOf : Nat → Option Str) (input : Str) (mcs : Nat) (hist : List EncView)
    (i fuel : Nat) (hs : ∀ c ∈ input.drop i, isSurrogate c = false) (hf : (input.drop i).length < fuel) :
    u8Out H nameOf input mcs fuel hist i = .ok ((input.drop i).flatMap specUtf8) := by
  rw [out_prefix H nameOf input mcs hist (input.drop i) [] fuel i (by simp) hs (by omega)]
  obtain ⟨k, hk⟩ : ∃ k, fuel - (input.drop i).length = k + 1 := ⟨fuel - (input.drop i).length - 1, by omega⟩
  rw [hk, out_end H nameOf input mcs k hist _ (by rw [← List.drop_drop]; simp; omega)]
  simp only [Except.map, List.append_nil]
  congr 1
  all_goals exact flatMap_congr' (fun c _ => (specUtf8_eq c).symm)

/-- `unicode_fill_utf8` on a string with no surrogate: the cache is Table 3-6 of each character, or
MemoryError when the size check fails. -/
theorem fill_clean (s : Str) (hs : ∀ c ∈ s, isSurrogate c = false) :
    unicodeFillUtf8 s = if u8TooBig s then .error wideMemoryError else .ok (s.flatMap specUtf8) := by
  unfold unicodeFillUtf8 utf8Encoder u8TooBig u8Mcs
  dsimp only
  by_cases hb : (s.length : Int) > ssizeMax / (mcsOf (canonicalKind s) : Int)
  · simp only [hb, if_true, decide_true]
  · simp only [hb, if_false, decide_false, Bool.false_eq_true]
    have hc := clean_out (.std .strict) (fun _ => none) s (mcsOf (canonicalKind s)) [] 0 (s.length + 1)
      (by simpa using hs) (by simp)
    have key := loop_u8Out (.std .strict) (fun _ => none) s (mcsOf (canonicalKind s)) (s.length + 1) [] 0
      { out := [], size := ((mcsOf (canonicalKind s) * s.length : Nat) : Int) }
    rw [hc] at key
    simp only [List.drop_zero] at key
    generalize u8EncLoop (.std .strict) (fun _ => none) s (mcsOf (canonicalKind s)) (s.length + 1) [] 0
      { out := [], size := ((mcsOf (canonicalKind s) * s.length : Nat) : Int) } = q at key ⊢
    obtain ⟨w, r⟩ := q
    cases r with
    | error e => simp [Except.map] at key
    | ok u =>
      cases u
      simp only [Except.map, Except.ok.injEq, List.nil_append] at key
      simp [key]

theorem ascii_clean {s : Str} (h : canonicalKind s = .ascii) : ∀ c ∈ s, isSurrogate c = false ∧ specUtf8 c = [c] := by
  intro c hc
  have hm := foldl_max_mem s 0 c hc
  unfold canonicalKind kindOfMax at h
  have : maxCharOf s < 128 := by
    by_cases a : maxCharOf s < 128
    · exact a
    · rw [if_neg a] at h; split at h <;> (try split at h) <;> cases h
  unfold maxCharOf at this
  refine ⟨by simp [isSurrogate]; omega, by simp [specUtf8]; omega⟩

/-- `unicode_encode_utf8` writes Table 3-6 of each character of a string with no surrogate,
whatever the handler and whether or not its UTF-8 cache was filled before; only a string above
`PY_SSIZE_T_MAX / max_char_size` characters that is not ASCII gets `MemoryError` instead. -/
def Utf8EncodeExact : Prop :=
  ∀ (s : Str) (filled : Bool) (H : EH) (nameOf : Nat → Option Str) (fuel : Nat), s.length < fuel →
    (∀ c ∈ s, isSurrogate c = false) →
    unicodeEncodeUtf8 (.str s filled) H nameOf fuel =
      if canonicalKind s ≠ .ascii ∧ u8TooBig s then .error wideMemoryError else .ok (s.flatMap specUtf8)

theorem utf8EncodeExact_proven : Utf8EncodeExact := by
  intro s filled H nameOf fuel hf hs
  by_cases ha : canonicalKind s = .ascii
  · have hc : utf8CacheOf s filled = some s := by simp [utf8CacheOf, ha]
    simp only [unicodeEncodeUtf8, hc, ha, ne_eq, not_true_eq_false, false_and, if_false]
    congr 1
    have := ascii_clean ha
    have : s.flatMap specUtf8 = s.flatMap (fun c => [c]) := flatMap_congr' (fun c hc => (this c hc).2)
    rw [this]; simp
  · have hnone : ∀ (b : Bool), u8TooBig s = b → unicodeEncodeUtf8 (.str s filled) H nameOf fuel =
        if b then .error wideMemoryError else .ok (s.flatMap specUtf8) := by
      intro b hb
      by_cases hc : utf8CacheOf s filled = none
      · rw [encode_loop s filled H nameOf fuel hc, hb]
        cases b
        · simp only [Bool.false_eq_true, if_false]
          exact clean_out H nameOf s _ [] 0 fuel (by simpa using hs) (by simpa using hf)
        · rfl
      · obtain ⟨c, hc'⟩ := Option.ne_none_iff_exists'.1 hc
        unfold utf8CacheOf at hc'
        simp only [ha, if_false] at hc'
        cases filled
        · simp at hc'
        · simp only [if_true, fill_clean s hs, hb] at hc'
          cases b
          · simp only [Bool.false_eq_true, if_false, Option.some.injEq] at hc'
            simp [unicodeEncodeUtf8, utf8CacheOf, ha, fill_clean s hs, hb]
          · simp at hc'
    rw [hnone (u8TooBig s) rfl]
    simp [ha]

theorem not_ascii_of_sur {s : Str} {c : Nat} (hc : c ∈ s) (hs : isSurrogate c = true) : canonicalKind s ≠ .ascii := by
  intro h
  rw [(ascii_clean h c hc).1] at hs
  cases hs

/-- A string with a surrogate never has a cache. -/
theorem cache_none_sur (s : Str) (filled : Bool) {c : Nat} (hc : c ∈ s) (hs : isSurrogate c = true)
    (hfill : ∀ b, unicodeFillUtf8 s ≠ .ok b) : utf8CacheOf s filled = none := by
  unfold utf8CacheOf
  rw [if_neg (not_ascii_of_sur hc hs)]
  cases filled
  · rfl
  · simp only [if_true]
    cases h : unicodeFillUtf8 s with
    | error _ => rfl
    | ok b => exact absurd h (hfill b)

end PyLean.UnicodeObj
