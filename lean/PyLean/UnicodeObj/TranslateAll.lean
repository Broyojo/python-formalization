import PyLean.UnicodeObj.TextTranslateX

/-!
`PyUnicode_Translate` (Objects/unicodeobject.c:9505-9512), `_PyUnicode_TranslateCharmap`
(:9388-9502), `unicode_fast_translate` (:9337-9385), `unicode_translate_call_errorhandler`
(:9125-9174) and `make_translate_exception` (:9098-9118), for every handler.

The mirror is in TextTranslate.lean (lookups, the fast lookup and the fast loop) and
TextTranslateX.lean (the loops with the history of lookups and of handler calls,
`translateCallback`). The table here has no state (`pureH m`, a `__getitem__` whose answer is a
function of the key, raising or not); a table with state is the refuted
`TranslateStatefulFastSlow`. A handler is any function of the history of calls, so it may raise,
return junk, return any position, or count its calls.

What each lookup means is written out afresh in `trSpec`, from the `str.translate` docs and the
three errors of `charmaptranslate_lookup` (:9182-9233): a missing key or `LookupError` keeps the
character, `None` deletes it, an `int` in `range(0x110000)` or a `str` replaces it, an `int` out of
range raises `ValueError('character mapping must be in range(0x110000)')` (a huge `int` too:
`PyLong_AsLong`'s `OverflowError` is replaced), any other type
`TypeError('character mapping must return integer, None or str')`, and any other exception of
`__getitem__` comes through.

Scope: `MemoryError` is not modelled; a handler that assigns `exc.object` sees its own assignment
later (C never resets it), which the view does not record, as in the encoders (CodecCallback.lean).
-/

namespace PyLean.UnicodeObj.TrAll

open PyLean

/-- `PyUnicode_Translate`'s first argument: a `str`, or an object of another type, given by what
`%T` prints of that type (`TpN.full`: the fully qualified name, with no length limit), the only use
of it (`_PyUnicode_EnsureUnicode`). -/
inductive TrArg where
  | str (s : Str)
  | other (fq : String)

/-- `_PyUnicode_TranslateCharmap` with its NULL-mapping refusal (:9405-9408). -/
def translateCharmapC (m : Option MapH) (H : TH) (input : Str) (fuel : Nat) : Py Str :=
  match m with
  | none => .error (.typeError "bad argument type for built-in operation")
  | some m => translateCharmapX m H input fuel

/-- `PyUnicode_Translate`, :9505-9512, with `_PyUnicode_EnsureUnicode`
(Include/internal/pycore_unicodeobject.h:96-105). -/
def pyUnicodeTranslateC (str : TrArg) (m : Option MapH) (H : TH) (fuel : Nat) : Py Str :=
  match str with
  | .other tp => .error (.typeError s!"must be str, not {tp}")
  | .str s => translateCharmapC m H s fuel

/-! ## What a lookup means -/

inductive TrOut where
  | chars (w : Str)
  | deleted
  | raise (e : PyExc)
  deriving DecidableEq

/-- The meaning of the table's answer for `c`. -/
def trSpec (c : Nat) : MapItem → TrOut
  | .missing => .chars [c]
  | .pyNone => .deleted
  | .int v => if 0 ≤ v ∧ v ≤ 0x10FFFF then .chars [v.toNat]
      else .raise (.valueError "character mapping must be in range(0x110000)")
  | .str s => .chars s
  | .wrong => .raise (.typeError "character mapping must return integer, None or str")
  | .raises e l => if excMatchesLookup e l then .chars [c] else .raise e

/-- `c` maps to `None`. -/
def isDel (m : Mapping) (c : Nat) : Bool := trSpec c (m c) == .deleted

/-- What the fast path can keep: an ASCII character, or (under `ignore`) a deletion. -/
def fastOk (ignore : Bool) : TrOut → Bool
  | .chars [a] => decide (a < 128)
  | .deleted => ignore
  | _ => false

/-- The characters an answer writes. -/
def trImg : TrOut → Str
  | .chars w => w
  | _ => []

theorem output_eq (m : Mapping) (c : Nat) :
    charmaptranslateOutput m c =
      match trSpec c (m c) with
      | .chars w => .ok (some w)
      | .deleted => .ok none
      | .raise e => .error e := by
  unfold charmaptranslateOutput charmaptranslateLookup
  cases h : m c with
  | missing => rfl
  | pyNone => rfl
  | str s => rfl
  | wrong => rfl
  | raises e l => cases hl : excMatchesLookup e l <;> simp [trSpec, hl] <;> rfl
  | int v =>
    simp only [trSpec]
    by_cases hv : v < 0 ∨ v > (maxUnicode : Int)
    · have h2 : ¬ (0 ≤ v ∧ v ≤ 0x10FFFF) := by simp only [maxUnicode] at hv; omega
      rw [if_pos hv, if_neg h2]; rfl
    · have h2 : (0 ≤ v ∧ v ≤ 0x10FFFF) := by simp only [maxUnicode] at hv; omega
      rw [if_neg hv, if_pos h2]; rfl

/-- The lookup alone, as the run collection (:9464-9474) uses it. -/
theorem lookup_cases (m : Mapping) (c : Nat) :
    match trSpec c (m c) with
    | .raise e => charmaptranslateLookup m c = .error e
    | .deleted => charmaptranslateLookup m c = .ok .pyNone
    | .chars _ => ∃ l, charmaptranslateLookup m c = .ok l ∧ l ≠ .pyNone := by
  unfold charmaptranslateLookup
  cases h : m c with
  | missing => exact ⟨_, rfl, by simp⟩
  | pyNone => rfl
  | str s => exact ⟨_, rfl, by simp⟩
  | wrong => rfl
  | raises e l =>
    cases hl : excMatchesLookup e l
    · simp [trSpec, hl]
    · simp only [trSpec, hl, if_true]; exact ⟨_, rfl, by simp⟩
  | int v =>
    simp only [trSpec]
    by_cases hv : v < 0 ∨ v > (maxUnicode : Int)
    · have h2 : ¬ (0 ≤ v ∧ v ≤ 0x10FFFF) := by simp only [maxUnicode] at hv; omega
      rw [if_pos hv, if_neg h2]
    · have h2 : (0 ≤ v ∧ v ≤ 0x10FFFF) := by simp only [maxUnicode] at hv; omega
      rw [if_neg hv, if_pos h2]; exact ⟨_, rfl, by simp⟩

theorem del_iff (m : Mapping) (c : Nat) : isDel m c = true ↔ trSpec c (m c) = .deleted := by
  simp [isDel]

/-! ## The run of deletions (:9464-9474) -/

theorem tw_le (p : Nat → Bool) : ∀ l : List Nat, (l.takeWhile p).length ≤ l.length
  | [] => by simp
  | x :: xs => by
    have := tw_le p xs
    by_cases h : p x = true
    · simp only [List.takeWhile_cons, h, if_true, List.length_cons]; omega
    · have h' : p x = false := by simpa using h
      simp [List.takeWhile_cons, h']

theorem collect_eq (m : Mapping) : ∀ (cs hist : List Nat),
    collectUndefinedX (pureH m) cs hist =
      match cs.drop (cs.takeWhile (isDel m)).length with
      | [] => .ok ([], hist ++ cs)
      | c :: r =>
        match trSpec c (m c) with
        | .raise e => .error e
        | _ => .ok (c :: r, hist ++ cs.take ((cs.takeWhile (isDel m)).length + 1))
  | [], hist => by simp [collectUndefinedX]
  | c :: cs, hist => by
    have hl := lookup_cases m c
    simp only [collectUndefinedX, atCall_pure, lookup_at, bind, Except.bind]
    cases hs : trSpec c (m c) with
    | raise e =>
      rw [hs] at hl
      have hd : isDel m c = false := by simp [isDel, hs]
      simp only at hl
      rw [hl]
      simp [List.takeWhile_cons, hd, hs]
    | chars w =>
      rw [hs] at hl
      obtain ⟨l, hl, hne⟩ := hl
      have hd : isDel m c = false := by simp [isDel, hs]
      rw [hl]
      cases l with
      | pyNone => exact absurd rfl hne
      | null => simp [List.takeWhile_cons, hd, hs]
      | long r => simp [List.takeWhile_cons, hd, hs]
      | str s => simp [List.takeWhile_cons, hd, hs]
    | deleted =>
      rw [hs] at hl
      have hd : isDel m c = true := by simp [isDel, hs]
      simp only at hl
      rw [hl]
      simp only [List.takeWhile_cons, hd, if_true, List.length_cons, List.drop_succ_cons,
        List.take_succ_cons]
      rw [collect_eq m cs (hist ++ [c])]
      split
      · simp
      · split <;> simp

/-! ## One round of the general loop -/

/-- What the general loop does after a run of deletions over `i..collend`, :9476-9491. -/
def trResume (m : Mapping) (H : TH) (input : Str) (fuel i collend : Nat) (rest out hist : List Nat)
    (th : List TransView) : Py Str :=
  match H with
  | .ignore => translateLoopX (pureH m) H input fuel collend rest out hist th
  | .strict => .error (translateError input i collend)
  | .named name found => do
    let (th', rep, newpos) ← translateCallErrorhandler name found th input i collend
    translateLoopX (pureH m) H input fuel newpos (input.drop newpos) (out ++ rep) hist th'

/-- One round of `_PyUnicode_TranslateCharmap`'s loop (:9438-9492), for every table with no state,
every handler and every history: a character that maps to characters writes them; one whose lookup
raises is the result; one that maps to `None` starts a run, which takes every following character
that maps to `None` (the first one after it whose lookup raises is the result), and then `ignore`
goes on after the run, `strict` raises `UnicodeTranslateError` over the run, a name with nothing
registered raises `LookupError` (`translateLookupHandler`), and any other handler is called once over the run and the loop resumes
where it says with its replacement written. -/
def TranslateStep : Prop :=
  ∀ (m : Mapping) (H : TH) (input : Str) (fuel i ch : Nat) (cs out hist : List Nat)
    (th : List TransView),
    input.drop i = ch :: cs →
    translateLoopX (pureH m) H input (fuel + 1) i (ch :: cs) out hist th =
      match trSpec ch (m ch) with
      | .raise e => .error e
      | .chars w => translateLoopX (pureH m) H input fuel (i + 1) cs (out ++ w) (hist ++ [ch]) th
      | .deleted =>
        match cs.drop (cs.takeWhile (isDel m)).length with
        | [] => trResume m H input fuel i (i + 1 + cs.length) [] out (hist ++ ch :: cs) th
        | c :: r =>
          match trSpec c (m c) with
          | .raise e => .error e
          | _ =>
            trResume m H input fuel i (i + 1 + (cs.takeWhile (isDel m)).length) (c :: r) out
              (hist ++ ch :: cs.take ((cs.takeWhile (isDel m)).length + 1)) th

theorem translateStep_proven : TranslateStep := by
  intro m H input fuel i ch cs out hist th hdrop
  have hlen : input.length = i + 1 + cs.length := by
    have := congrArg List.length hdrop
    simp only [List.length_drop, List.length_cons] at this
    omega
  simp only [translateLoopX, atCall_pure, output_at, output_eq, bind, Except.bind]
  cases hs : trSpec ch (m ch) with
  | raise e => rfl
  | chars w => rfl
  | deleted =>
    simp only
    rw [collect_eq]
    have hn := tw_le (isDel m) cs
    generalize hk : (cs.takeWhile (isDel m)).length = n at hn ⊢
    cases hd : cs.drop n with
    | nil =>
      have : cs.length ≤ n := by
        have := congrArg List.length hd
        simp only [List.length_drop, List.length_nil] at this
        omega
      simp only [List.length_nil, Nat.sub_zero, hlen, List.append_assoc, List.singleton_append]
      cases H <;> rfl
    | cons c r =>
      have hcr : (c :: r).length = cs.length - n := by rw [← hd, List.length_drop]
      have hcol : input.length - (c :: r).length = i + 1 + n := by rw [hcr, hlen]; omega
      dsimp only
      cases hc : trSpec c (m c) with
      | raise e => rfl
      | chars w =>
        dsimp only
        simp only [hcol, List.append_assoc, List.singleton_append]
        cases H <;> rfl
      | deleted =>
        dsimp only
        simp only [hcol, List.append_assoc, List.singleton_append]
        cases H <;> rfl

/-! ## The history of a table with no state does not matter -/

theorem loop_hist (m : Mapping) (H : TH) (input : Str) : ∀ (fuel i : Nat) (rest out hist hist' : List Nat)
    (th : List TransView),
    translateLoopX (pureH m) H input fuel i rest out hist th =
      translateLoopX (pureH m) H input fuel i rest out hist' th := by
  intro fuel
  induction fuel with
  | zero => intros; rfl
  | succ fuel ih =>
    intro i rest out hist hist' th
    cases rest with
    | nil => rfl
    | cons ch cs =>
      simp only [translateLoopX, atCall_pure, output_at, bind, Except.bind]
      cases charmaptranslateOutput m ch with
      | error e => rfl
      | ok w =>
        cases w with
        | some w => exact ih ..
        | none =>
          have e1 := collectUndefinedX_pure m cs (hist ++ [ch])
          have e2 := collectUndefinedX_pure m cs (hist' ++ [ch])
          rw [← e2] at e1
          simp only
          cases h1 : collectUndefinedX (pureH m) cs (hist ++ [ch]) with
          | error a =>
            cases h2 : collectUndefinedX (pureH m) cs (hist' ++ [ch]) with
            | error b => rw [h1, h2] at e1; simp only [Except.map, Except.error.injEq] at e1; subst e1; rfl
            | ok p => rw [h1, h2] at e1; simp [Except.map] at e1
          | ok p1 =>
            cases h2 : collectUndefinedX (pureH m) cs (hist' ++ [ch]) with
            | error b => rw [h1, h2] at e1; simp [Except.map] at e1
            | ok p2 =>
              rw [h1, h2] at e1
              simp only [Except.map, Except.ok.injEq] at e1
              obtain ⟨r1, k1⟩ := p1
              obtain ⟨r2, k2⟩ := p2
              simp only at e1
              subst e1
              simp only
              cases H with
              | ignore => exact ih ..
              | strict => rfl
              | named name found =>
                simp only
                split
                · rfl
                · exact ih ..

/-! ## The fast path -/

/-- `ascii_table` agrees with the table wherever it is set. -/
def TabOk (m : Mapping) (t : AsciiTable) : Prop :=
  ∀ c, t c ≠ 0xff → (t c = 0xfe ∧ trSpec c (m c) = .deleted) ∨ (t c < 128 ∧ trSpec c (m c) = .chars [t c])

theorem tabOk_set {m : Mapping} {t : AsciiTable} {ch v : Nat} (h : TabOk m t)
    (hv : (v = 0xfe ∧ trSpec ch (m ch) = .deleted) ∨ (v < 128 ∧ trSpec ch (m ch) = .chars [v])) :
    TabOk m (tableSet t ch v) := by
  intro c hc
  simp only [tableSet] at hc ⊢
  by_cases e : c = ch
  · subst e; simpa using hv
  · simp only [e, if_false] at hc ⊢; exact h c hc

/-- The fast loop's answer for a string: `k` characters it can keep, then the result. -/
def fastSpec (m : Mapping) (ignore : Bool) (s : Str) (out : Str) (pos : Nat) : Py (Bool × Str × Nat) :=
  let k := (s.takeWhile fun c => fastOk ignore (trSpec c (m c))).length
  let w := (s.take k).flatMap fun c => trImg (trSpec c (m c))
  match s.drop k with
  | [] => .ok (true, out ++ w, pos + k)
  | c :: _ =>
    match trSpec c (m c) with
    | .raise e => .error e
    | _ => .ok (false, out ++ w, pos + k)

theorem fastSpec_keep (m : Mapping) (ignore : Bool) (c : Nat) (cs : Str) (out : Str) (pos : Nat)
    (h : fastOk ignore (trSpec c (m c)) = true) :
    fastSpec m ignore (c :: cs) out pos =
      fastSpec m ignore cs (out ++ trImg (trSpec c (m c))) (pos + 1) := by
  simp only [fastSpec, List.takeWhile_cons, h, if_true, List.length_cons, List.drop_succ_cons,
    List.take_succ_cons, List.flatMap_cons, List.append_assoc]
  split <;> (try split) <;> simp [Nat.add_assoc, Nat.add_comm 1]

theorem fastSpec_stop (m : Mapping) (ignore : Bool) (c : Nat) (cs : Str) (out : Str) (pos : Nat)
    (h : fastOk ignore (trSpec c (m c)) = false) :
    fastSpec m ignore (c :: cs) out pos =
      match trSpec c (m c) with
      | .raise e => .error e
      | _ => .ok (false, out, pos) := by
  simp only [fastSpec, List.takeWhile_cons, h, Bool.false_eq_true, if_false, List.length_nil,
    List.drop_zero, List.take_zero, List.flatMap_nil, List.append_nil, Nat.add_zero]

theorem fast_eq (m : Mapping) (ignore : Bool) : ∀ (s : List Nat) (t : AsciiTable) (out : Str) (pos : Nat),
    (∀ c ∈ s, c < 128) → TabOk m t →
    fastTranslateLoop m ignore s t out pos = fastSpec m ignore s out pos
  | [], _, _, _, _, _ => by simp [fastTranslateLoop, fastSpec]
  | c :: cs, t, out, pos, hs, ht => by
    have hc := hs c List.mem_cons_self
    have hcs : ∀ x ∈ cs, x < 128 := fun x hx => hs x (List.mem_cons_of_mem _ hx)
    -- `step` of the loop, once `ascii_table[c]` is set
    have step : ∀ t', TabOk m t' → t' c ≠ 0xff →
        (if t' c = 0xfe then
           (if ignore then fastTranslateLoop m ignore cs t' out (pos + 1) else .ok (false, out, pos))
         else fastTranslateLoop m ignore cs t' (out ++ [t' c]) (pos + 1)) =
          fastSpec m ignore (c :: cs) out pos := by
      intro t' ht' hne
      rcases ht' c hne with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [if_pos h1]
        cases ignore with
        | false =>
          rw [fastSpec_stop m false c cs out pos (by simp [fastOk, h2]), h2]
          rfl
        | true =>
          rw [fastSpec_keep m true c cs out pos (by simp [fastOk, h2]), h2, if_pos rfl,
            fast_eq m true cs t' out (pos + 1) hcs ht']
          simp [trImg]
      · rw [if_neg (by omega), fastSpec_keep m ignore c cs out pos (by simp [fastOk, h2, h1]), h2,
          fast_eq m ignore cs t' _ (pos + 1) hcs ht']
        rfl
    simp only [fastTranslateLoop, bind, Except.bind]
    by_cases hff : t c = 0xff
    · rw [if_pos hff]
      -- `unicode_fast_translate_lookup`, :9285-9331
      unfold fastTranslateLookup charmaptranslateLookup
      cases hm : m c with
      | missing =>
        simp only [bind, Except.bind, Bool.not_true, Bool.false_eq_true, if_false]
        exact step _ (tabOk_set ht (Or.inr ⟨hc, by simp [trSpec, hm]⟩)) (by simp [tableSet]; omega)
      | pyNone =>
        simp only [bind, Except.bind, Bool.not_true, Bool.false_eq_true, if_false]
        exact step _ (tabOk_set ht (Or.inl ⟨rfl, by simp [trSpec, hm]⟩)) (by simp [tableSet])
      | raises e l =>
        cases hl : excMatchesLookup e l with
        | true =>
          simp only [hl, if_true, bind, Except.bind, Bool.not_true, Bool.false_eq_true, if_false]
          exact step _ (tabOk_set ht (Or.inr ⟨hc, by simp [trSpec, hm, hl]⟩)) (by simp [tableSet]; omega)
        | false =>
          rw [fastSpec_stop m ignore c cs out pos (by simp [fastOk, trSpec, hm, hl])]
          simp [trSpec, hm, hl, bind, Except.bind]
      | wrong =>
        rw [fastSpec_stop m ignore c cs out pos (by simp [fastOk, trSpec, hm])]
        simp [trSpec, hm, bind, Except.bind]
      | int v =>
        dsimp only
        by_cases hv : v < 0 ∨ v > (maxUnicode : Int)
        · have h2 : ¬ (0 ≤ v ∧ v ≤ 0x10FFFF) := by simp only [maxUnicode] at hv; omega
          rw [if_pos hv, fastSpec_stop m ignore c cs out pos (by simp only [fastOk, trSpec, hm, h2, if_false])]
          simp only [trSpec, hm, h2, if_false]
          rfl
        · have h2 : (0 ≤ v ∧ v ≤ 0x10FFFF) := by simp only [maxUnicode] at hv; omega
          have hsp : trSpec c (m c) = .chars [v.toNat] := by simp only [trSpec, hm]; rw [if_pos h2]
          rw [if_neg hv]
          simp only [bind, Except.bind]
          by_cases hr : v.toNat > 127
          · rw [if_pos hr]
            simp only [Bool.not_false, ite_true]
            rw [fastSpec_stop m ignore c cs out pos (by rw [hsp]; simp [fastOk]; omega), hsp]
          · rw [if_neg hr]
            simp only [Bool.not_true, Bool.false_eq_true, if_false]
            exact step _ (tabOk_set ht (Or.inr ⟨by omega, hsp⟩)) (by simp [tableSet]; omega)
      | str w =>
        simp only [bind, Except.bind]
        match w, hm with
        | [], hm =>
          rw [fastSpec_stop m ignore c cs out pos (by simp [fastOk, trSpec, hm])]
          simp [trSpec, hm]
        | a :: b :: l, hm =>
          rw [fastSpec_stop m ignore c cs out pos (by simp [fastOk, trSpec, hm])]
          simp [trSpec, hm]
        | [r], hm =>
          by_cases hr : r > 127
          · simp only [if_pos hr]
            rw [fastSpec_stop m ignore c cs out pos (by simp [fastOk, trSpec, hm]; omega)]
            simp [trSpec, hm]
          · simp only [if_neg hr, Bool.not_true, Bool.false_eq_true, if_false]
            exact step _ (tabOk_set ht (Or.inr ⟨by omega, by simp [trSpec, hm]⟩))
              (by simp [tableSet]; omega)
    · rw [if_neg hff]
      exact step t ht hff

/-- `unicode_fast_translate` (:9337-9385) for every table with no state, both values of `ignore`
and every ASCII string: it keeps the longest prefix of characters that map to one ASCII character
(or, under `ignore`, to `None`), writing their images, and then returns 1 at the end of the string,
the exception of a lookup that raises, or 0 with the position of the first character it cannot keep
(a deletion without `ignore`, an ordinal or one-character string past ASCII, a string of another
length); caching in `ascii_table` changes nothing. -/
def FastTranslateExact : Prop :=
  ∀ (m : Mapping) (ignore : Bool) (s : Str), (∀ c ∈ s, c < 128) →
    (fastTranslateLoopX (pureH m) ignore s (fun _ => 0xff) [] 0 []).map
        (fun r => (r.1, r.2.1, r.2.2.1)) = fastSpec m ignore s [] 0

theorem fastTranslateExact_proven : FastTranslateExact := by
  intro m ignore s hs
  rw [fastLoopX_pure, fast_eq m ignore s _ [] 0 hs (fun c h => absurd rfl h)]

/-! ## The fast path hands over to the general loop without a trace -/

theorem tw_cases (p : Nat → Bool) : ∀ l : List Nat,
    (l.drop (l.takeWhile p).length = [] ∧ ∀ x ∈ l, p x = true) ∨
    ∃ x Q, l.drop (l.takeWhile p).length = x :: Q ∧ p x = false
  | [] => Or.inl ⟨rfl, by simp⟩
  | x :: xs => by
    by_cases h : p x = true
    · simp only [List.takeWhile_cons, h, if_true, List.length_cons, List.drop_succ_cons]
      rcases tw_cases p xs with ⟨h1, h2⟩ | ⟨y, Q, h1, h2⟩
      · refine Or.inl ⟨h1, fun z hz => ?_⟩
        rcases List.mem_cons.1 hz with e | hz
        · subst e; exact h
        · exact h2 z hz
      · exact Or.inr ⟨y, Q, h1, h2⟩
    · have h' : p x = false := by simpa using h
      simp only [List.takeWhile_cons, h', Bool.false_eq_true, if_false, List.length_nil, List.drop_zero]
      exact Or.inr ⟨x, xs, rfl, h'⟩

theorem tw_mem (p : Nat → Bool) : ∀ (l : List Nat) (x : Nat), x ∈ l.take (l.takeWhile p).length → p x = true
  | [], _, h => by simp at h
  | y :: ys, x, h => by
    by_cases hy : p y = true
    · simp only [List.takeWhile_cons, hy, if_true, List.length_cons, List.take_succ_cons] at h
      rcases List.mem_cons.1 h with e | h
      · subst e; exact hy
      · exact tw_mem p ys x h
    · have hy' : p y = false := by simpa using hy
      simp [List.takeWhile_cons, hy'] at h

theorem tw_app_stop (p : Nat → Bool) : ∀ (l R : List Nat) (x : Nat) (Q : List Nat),
    l.drop (l.takeWhile p).length = x :: Q → p x = false →
    ((l ++ R).takeWhile p).length = (l.takeWhile p).length
  | [], _, _, _, h, _ => by simp at h
  | y :: ys, R, x, Q, h, hx => by
    by_cases hy : p y = true
    · simp only [List.takeWhile_cons, hy, if_true, List.length_cons, List.drop_succ_cons,
        List.cons_append] at h ⊢
      rw [tw_app_stop p ys R x Q h hx]
    · have hy' : p y = false := by simpa using hy
      simp [List.takeWhile_cons, hy']

theorem tw_app_all (p : Nat → Bool) : ∀ (l R : List Nat), (∀ x ∈ l, p x = true) →
    ((l ++ R).takeWhile p).length = l.length + (R.takeWhile p).length
  | [], _, _ => by simp
  | y :: ys, R, h => by
    have hy := h y List.mem_cons_self
    simp only [List.cons_append, List.takeWhile_cons, hy, if_true, List.length_cons]
    rw [tw_app_all p ys R (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    omega

/-- The general loop over characters the fast path keeps. -/
theorem loop_prefix (m : Mapping) (H : TH) (input : Str) :
    ∀ (n : Nat) (P R : List Nat) (i : Nat) (out hist : List Nat) (th : List TransView),
    P.length ≤ n →
    input.drop i = P ++ R →
    (∀ c ∈ P, fastOk H.isIgnore (trSpec c (m c)) = true) →
    (H.isIgnore = true → ∀ c r, R = c :: r → trSpec c (m c) ≠ .deleted) →
    ∃ j ≤ P.length, ∀ F,
      translateLoopX (pureH m) H input (F + 1 + j) i (P ++ R) out hist th =
        translateLoopX (pureH m) H input (F + 1) (i + P.length) R
          (out ++ P.flatMap fun c => trImg (trSpec c (m c))) [] th := by
  intro n
  induction n with
  | zero =>
    intro P R i out hist th hP _ _ _
    have : P = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    exact ⟨0, by simp, fun F => by simpa using loop_hist m H input _ _ _ _ _ _ th⟩
  | succ n ih =>
    intro P R i out hist th hP hdrop hok hnd
    cases P with
    | nil => exact ⟨0, by simp, fun F => by simpa using loop_hist m H input _ _ _ _ _ _ th⟩
    | cons c P' =>
      have hc := hok c List.mem_cons_self
      have hP' : ∀ x ∈ P', fastOk H.isIgnore (trSpec x (m x)) = true :=
        fun x hx => hok x (List.mem_cons_of_mem _ hx)
      have hd' : input.drop i = c :: (P' ++ R) := by simpa using hdrop
      cases hs : trSpec c (m c) with
      | raise e => rw [hs] at hc; simp [fastOk] at hc
      | chars w =>
        have hw : ∃ a, w = [a] := by
          rw [hs] at hc
          match w, hc with
          | [a], _ => exact ⟨a, rfl⟩
        obtain ⟨a, rfl⟩ := hw
        have hd1 : input.drop (i + 1) = P' ++ R := by
          rw [← List.drop_drop, hd']; rfl
        obtain ⟨j, hj, hF⟩ := ih P' R (i + 1) (out ++ [a]) (hist ++ [c]) th
          (by simp at hP; omega) hd1 hP' hnd
        refine ⟨j + 1, by simp; omega, fun F => ?_⟩
        rw [show F + 1 + (j + 1) = (F + 1 + j) + 1 by omega, List.cons_append,
          translateStep_proven m H input _ i c _ out hist th hd', hs]
        simp only
        rw [hF F]
        simp [hs, trImg, Nat.add_assoc, Nat.add_comm 1]
      | deleted =>
        have hig : H.isIgnore = true := by rw [hs] at hc; simpa [fastOk] using hc
        have hH : H = .ignore := by cases H <;> simp_all [TH.isIgnore]
        subst hH
        rcases tw_cases (isDel m) P' with ⟨hrest, hall⟩ | ⟨x, Q, hrest, hx⟩
        · -- every character of `P'` maps to `None`: the run ends where `R` starts
          have hrun : ((P' ++ R).takeWhile (isDel m)).length = P'.length := by
            rw [tw_app_all (isDel m) P' R hall]
            cases R with
            | nil => simp
            | cons d r =>
              have : isDel m d = false := by
                have := hnd hig d r rfl
                simpa [isDel] using this
              simp [List.takeWhile_cons, this]
          have himg : (c :: P').flatMap (fun c => trImg (trSpec c (m c))) = [] := by
            simp only [List.flatMap_cons, hs, trImg, List.nil_append]
            rw [List.flatMap_eq_nil_iff]
            intro y hy
            have := (del_iff m y).1 (hall y hy)
            simp [this, trImg]
          refine ⟨1, by simp, fun F => ?_⟩
          rw [List.cons_append, translateStep_proven m _ input _ i c _ out hist th hd', hs]
          simp only
          rw [hrun, List.drop_left, himg, List.append_nil]
          cases R with
          | nil =>
            simp only [List.length_append, List.length_nil, Nat.add_zero, trResume, List.length_cons]
            rw [show i + 1 + P'.length = i + (P'.length + 1) by omega]
            exact loop_hist m _ input _ _ _ _ _ _ th
          | cons d r =>
            have hdr : input.drop (i + (c :: P').length) = d :: r := by
              rw [← List.drop_drop, hdrop]; simp
            cases hd : trSpec d (m d) with
            | raise e =>
              simp only
              rw [translateStep_proven m _ input F _ d r out [] th hdr, hd]
            | chars w =>
              simp only [trResume, List.length_cons, hd]
              rw [show i + 1 + P'.length = i + (P'.length + 1) by omega]
              exact loop_hist m _ input _ _ _ _ _ _ th
            | deleted =>
              exact absurd hd (hnd hig d r rfl)
        · -- the run stops at `x`, inside `P'`
          have hdl : (P'.takeWhile (isDel m)).length ≤ P'.length := tw_le _ _
          generalize hdd : (P'.takeWhile (isDel m)).length = d at hrest hdl
          have hrun : ((P' ++ R).takeWhile (isDel m)).length = d := by
            rw [tw_app_stop (isDel m) P' R x Q (by rw [hdd]; exact hrest) hx, hdd]
          have hlenP : P'.length = d + (x :: Q).length := by
            have := congrArg List.length hrest
            simp only [List.length_drop, List.length_cons] at this ⊢
            omega
          have hdrop2 : (P' ++ R).drop d = x :: (Q ++ R) := by
            rw [List.drop_append_of_le_length hdl, hrest]; rfl
          have hxP : x ∈ P' := by
            have : x ∈ P'.drop d := by rw [hrest]; exact List.mem_cons_self
            exact List.mem_of_mem_drop this
          have hxok := hP' x hxP
          have hxs : ∃ a, trSpec x (m x) = .chars [a] := by
            have hxd : trSpec x (m x) ≠ .deleted := fun e => by simp [isDel, e] at hx
            revert hxok hxd
            cases trSpec x (m x) with
            | chars w =>
              intro hxok _
              match w, hxok with
              | [a], _ => exact ⟨a, rfl⟩
            | deleted => intro _ h; exact absurd rfl h
            | raise e => intro h; simp [fastOk] at h
          obtain ⟨a, hxa⟩ := hxs
          have hdi : input.drop (i + 1 + d) = (x :: Q) ++ R := by
            rw [show i + 1 + d = i + (1 + d) by omega, ← List.drop_drop, hd',
              show 1 + d = d + 1 by omega, List.drop_succ_cons, hdrop2]; simp
          have hQok : ∀ y ∈ x :: Q, fastOk true (trSpec y (m y)) = true := by
            intro y hy
            apply hP' y
            have : y ∈ P'.drop d := by rw [hrest]; exact hy
            exact List.mem_of_mem_drop this
          obtain ⟨j, hj, hF⟩ := ih (x :: Q) R (i + 1 + d) out
            (hist ++ c :: (P' ++ R).take (d + 1)) th
            (by have := hlenP; simp only [List.length_cons] at hP this ⊢; omega) hdi hQok hnd
          refine ⟨j + 1, by simp; omega, fun F => ?_⟩
          rw [show F + 1 + (j + 1) = (F + 1 + j) + 1 by omega, List.cons_append,
            translateStep_proven m _ input _ i c _ out hist th hd', hs]
          simp only
          rw [hrun, hdrop2]
          dsimp only
          rw [hxa]
          simp only [trResume]
          have hF' := hF F
          simp only [List.cons_append] at hF'
          rw [hF']
          have himg : (c :: P').flatMap (fun c => trImg (trSpec c (m c))) =
              (x :: Q).flatMap (fun c => trImg (trSpec c (m c))) := by
            have hsp : P' = P'.take d ++ x :: Q := by rw [← hrest, List.take_append_drop]
            conv => lhs; rw [hsp]
            simp only [List.flatMap_cons, hs, List.flatMap_append]
            rw [show trImg TrOut.deleted = [] from rfl, List.nil_append]
            have : (P'.take d).flatMap (fun c => trImg (trSpec c (m c))) = [] := by
              rw [List.flatMap_eq_nil_iff]
              intro y hy
              have := (del_iff m y).1 (tw_mem (isDel m) P' y (by rw [hdd]; exact hy))
              simp [this, trImg]
            rw [this, List.nil_append]
          rw [himg, show i + 1 + d + (x :: Q).length = i + (c :: P').length by
            simp only [List.length_cons] at hlenP ⊢; omega]

theorem tw_stop (p : Nat → Bool) (l : List Nat) (c : Nat) (r : List Nat)
    (h : l.drop (l.takeWhile p).length = c :: r) : p c = false := by
  rcases tw_cases p l with ⟨h1, _⟩ | ⟨x, Q, h1, h2⟩
  · rw [h1] at h; cases h
  · rw [h1] at h; simp only [List.cons.injEq] at h; rw [← h.1]; exact h2

/-- `_PyUnicode_TranslateCharmap` (:9388-9502) for every table with no state and every handler:
whatever the ASCII fast path does (finish, raise, or hand over at any character), the result is
what the general loop alone gives with a little more fuel. Fuel is not a Python outcome: this says
the fast path is invisible. -/
def TranslateFastSlowAll : Prop :=
  ∀ (m : Mapping) (H : TH) (s : Str) (F : Nat), ∃ j ≤ s.length + 1,
    translateCharmapX (pureH m) H s (F + 1) = translateSlowX (pureH m) H s (F + 1 + j)

theorem translateFastSlowAll_proven : TranslateFastSlowAll := by
  intro m H s F
  unfold translateCharmapX translateSlowX
  by_cases h0 : s.length = 0
  · exact ⟨0, by omega, by simp [h0]⟩
  simp only [h0, if_false]
  by_cases ha : isAscii s = true
  · simp only [ha, if_true]
    have hs : ∀ c ∈ s, c < 128 := fun c hc => mem_ascii ha hc
    have hf := fastTranslateExact_proven m H.isIgnore s hs
    simp only [fastSpec] at hf
    generalize hk : (s.takeWhile fun c => fastOk H.isIgnore (trSpec c (m c))).length = k at hf
    have hP : ∀ c ∈ s.take k, fastOk H.isIgnore (trSpec c (m c)) = true := by
      intro c hc
      rw [← hk] at hc
      exact tw_mem (fun c => fastOk H.isIgnore (trSpec c (m c))) s c hc
    have hsplit : s = s.take k ++ s.drop k := (List.take_append_drop k s).symm
    have hkl : (s.take k).length = k := by
      have := tw_le (fun c => fastOk H.isIgnore (trSpec c (m c))) s
      simp only [List.length_take]; omega
    have hnd : H.isIgnore = true → ∀ c r, s.drop k = c :: r → trSpec c (m c) ≠ .deleted := by
      intro hig c r hcr hdel
      have := tw_stop (fun c => fastOk H.isIgnore (trSpec c (m c))) s c r (by rw [hk]; exact hcr)
      simp [hdel, fastOk, hig] at this
    obtain ⟨j, hj, hF⟩ := loop_prefix m H s (s.take k).length (s.take k) (s.drop k) 0 [] [] []
      (Nat.le_refl _) (by simp) hP hnd
    have hjl : j ≤ s.length + 1 := by
      have : (s.take k).length ≤ s.length := by simp only [List.length_take]; omega
      omega
    refine ⟨j, hjl, ?_⟩
    have hslow := hF F
    rw [← hsplit, hkl, Nat.zero_add, List.nil_append] at hslow
    rw [hslow]
    cases hx : fastTranslateLoopX (pureH m) H.isIgnore s (fun _ => 0xff) [] 0 [] with
    | error e =>
      rw [hx] at hf
      simp only [Except.map] at hf
      cases hd : s.drop k with
      | nil => rw [hd] at hf; dsimp only at hf; cases hf
      | cons c r =>
        rw [hd] at hf
        dsimp only at hf
        cases hc : trSpec c (m c) with
        | raise e' =>
          rw [hc] at hf
          simp only [Except.error.injEq] at hf
          subst hf
          simp only [bind, Except.bind]
          have hdr : s.drop k = c :: r := hd
          rw [translateStep_proven m H s F k c r _ [] [] hdr, hc]
        | chars w => rw [hc] at hf; cases hf
        | deleted => rw [hc] at hf; cases hf
    | ok v =>
      obtain ⟨res, out, i, hist⟩ := v
      rw [hx] at hf
      simp only [Except.map] at hf
      simp only [bind, Except.bind]
      cases hd : s.drop k with
      | nil =>
        rw [hd] at hf
        dsimp only at hf
        simp only [Except.ok.injEq, Prod.mk.injEq] at hf
        obtain ⟨rfl, rfl, rfl⟩ := hf
        simp only [ite_true, List.nil_append]
        rfl
      | cons c r =>
        rw [hd] at hf
        dsimp only at hf
        cases hc : trSpec c (m c) with
        | raise e' => rw [hc] at hf; cases hf
        | chars w =>
          rw [hc] at hf
          simp only [Except.ok.injEq, Prod.mk.injEq] at hf
          obtain ⟨rfl, rfl, rfl⟩ := hf
          simp only [Bool.false_eq_true, ite_false, List.nil_append, Nat.zero_add]
          rw [hd]
          exact loop_hist m H s _ _ _ _ _ _ _
        | deleted =>
          rw [hc] at hf
          simp only [Except.ok.injEq, Prod.mk.injEq] at hf
          obtain ⟨rfl, rfl, rfl⟩ := hf
          simp only [Bool.false_eq_true, ite_false, List.nil_append, Nat.zero_add]
          rw [hd]
          exact loop_hist m H s _ _ _ _ _ _ _
  · simp only [ha, Bool.false_eq_true, if_false]
    exact ⟨0, by omega, rfl⟩

/-- `_PyUnicode_TranslateCharmap`, the whole function (:9388-9502): a NULL mapping is refused
with `PyErr_BadArgument` before anything else, the empty string is returned as it is, the fast
path is invisible (`TranslateFastSlowAll`), the loop ends with what it wrote, and each round of the general loop does what
`TranslateStep` says, for every table with no state and every handler; after a run, a name with
nothing registered raises `LookupError` with the name as `%.400s` prints it (Python/codecs.c:658;
see `cfmtS400_spec`), and `strict` raises `UnicodeTranslateError` over the run.

Wrong functions this rejects (3.15.2): the untruncated or character-truncated name in the
unknown-handler message (see `TranslateCallbackExact`); a handler lookup at entry rather than at
the first run (`PyUnicode_Translate('abc', {}, b'nosuch')` returns `'abc'`); `strict` that skips
the run collection (`'a\x01\x01b'` with `{1: None}` reports the run 1..3). -/
def TranslateCharmapWhole : Prop :=
  (∀ (H : TH) (s : Str) (fuel : Nat),
    translateCharmapC none H s fuel = .error (.typeError "bad argument type for built-in operation")) ∧
  (∀ (m : MapH) (H : TH) (fuel : Nat), translateCharmapC (some m) H [] fuel = .ok []) ∧
  TranslateFastSlowAll ∧ TranslateStep ∧
  (∀ (m : Mapping) (H : TH) (input : Str) (fuel i : Nat) (out hist : List Nat) (th : List TransView),
    translateLoopX (pureH m) H input (fuel + 1) i [] out hist th = .ok out) ∧
  (∀ (m : Mapping) (input : Str) (fuel i collend : Nat) (rest out hist : List Nat)
    (th : List TransView) (name : String),
    trResume m (.named name none) input fuel i collend rest out hist th =
      .error (.named "LookupError" s!"unknown error handler name '{cfmtS400 name}'")) ∧
  (∀ (m : Mapping) (input : Str) (fuel i collend : Nat) (rest out hist : List Nat)
    (th : List TransView),
    trResume m .strict input fuel i collend rest out hist th = .error (translateError input i collend))

theorem translateCharmapWhole_proven : TranslateCharmapWhole :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => by simp [translateCharmapC, translateCharmapX],
    translateFastSlowAll_proven, translateStep_proven, fun _ _ _ _ _ _ _ _ => rfl,
    fun _ _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ => rfl⟩

/-- `PyUnicode_Translate(str, mapping, errors)` (:9505-9512): an object that is not a `str` is
refused with `TypeError('must be str, not T')` before the mapping is looked at; otherwise, for
every table with no state and every handler, the result is what the general loop of
`_PyUnicode_TranslateCharmap` alone gives, and under `errors='ignore'` it is the per-character
reading `translateSpec` (the first lookup that raises decides; otherwise each character's image). -/
def PyUnicodeTranslateExact : Prop :=
  (∀ (tp : String) (m : Option MapH) (H : TH) (fuel : Nat),
    pyUnicodeTranslateC (.other tp) m H fuel = .error (.typeError s!"must be str, not {tp}")) ∧
  (∀ (s : Str) (H : TH) (fuel : Nat),
    pyUnicodeTranslateC (.str s) none H fuel =
      .error (.typeError "bad argument type for built-in operation")) ∧
  (∀ (m : Mapping) (H : TH) (s : Str) (F : Nat), ∃ j ≤ s.length + 1,
    pyUnicodeTranslateC (.str s) (some (pureH m)) H (F + 1) = translateSlowX (pureH m) H s (F + 1 + j)) ∧
  (∀ (m : Mapping) (s : Str),
    pyUnicodeTranslateC (.str s) (some (pureH m)) .ignore (s.length + 1) = translateSpec m s)

theorem pyUnicodeTranslateExact_proven : PyUnicodeTranslateExact := by
  refine ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun m H s F => ?_, fun m s => ?_⟩
  · exact translateFastSlowAll_proven m H s F
  · simp only [pyUnicodeTranslateC, translateCharmapC]
    rw [translateCharmapX_pure, translateFastSlow_proven]

/-! ## The handler call -/

/-- `unicode_translate_call_errorhandler` (:9125-9174) with `make_translate_exception`
(:9098-9118), for every handler name, every registry answer and every history of calls. With
nothing registered under the name, `PyCodec_LookupError` (:9138-9142, Python/codecs.c:646-662)
raises `LookupError("unknown error handler name '%.400s'")` (:658) before any exception object is
made or anything is called, and what `%.400s` prints is the longest prefix of the name before its
first NUL whose UTF-8 encoding fits in 400 bytes (`cfmtS400_spec`; a character straddling byte 400
is dropped). Otherwise the handler found sees the history with one more view (the string, the run,
'character maps to <undefined>'); what it raises comes through; anything but a `(str, int)` tuple
is `TypeError('translating error handler must return (str, int) tuple')`; a position outside the C
`Py_ssize_t` range is `OverflowError`; a position below `-len` or above `len` is `IndexError`
naming the position after a negative one is counted from the end; otherwise the replacement and
that position.

Wrong functions this rejects, each checked on 3.15.2 through `PyUnicode_Translate`: the whole
name in the message (a 401-byte ASCII name prints 400 bytes); 400 characters instead of 400 bytes
(500 bytes of `é` print 200 characters); a cut at byte 400 that replaces a straddling character by
U+FFFD (`'a'*399 + 'é'` prints `'a'*399`, no U+FFFD); a message ignoring the NUL (`'ab\0cd'` prints
`ab`); a lookup done before the call regardless of `found` (a registered handler runs). -/
def TranslateCallbackExact : Prop :=
  (∀ (name : String) (hist : List TransView) (input : Str) (start stop : Nat),
    translateCallErrorhandler name none hist input start stop =
      .error (.named "LookupError" s!"unknown error handler name '{cfmtS400 name}'")) ∧
  (∀ name : String, ∃ k, (cfmtS400 name).toList = (name.toList.takeWhile (· ≠ '\x00')).take k ∧
      utf8LenC ((name.toList.takeWhile (· ≠ '\x00')).take k) ≤ 400 ∧
      (k ≥ (name.toList.takeWhile (· ≠ '\x00')).length ∨
        400 < utf8LenC ((name.toList.takeWhile (· ≠ '\x00')).take (k + 1)))) ∧
  ∀ (name : String) (cb : TransCB) (hist : List TransView) (input : Str) (start stop : Nat),
    translateCallErrorhandler name (some cb) hist input start stop =
      match cb (hist ++ [{ object := input, start, stop, reason := "character maps to <undefined>" }]) with
      | .raises e => .error e
      | .bad => .error (.typeError "translating error handler must return (str, int) tuple")
      | .ret rep p =>
        if p > ssizeMax ∨ p < ssizeMin then
          .error (.overflowError "Python int too large to convert to C ssize_t")
        else if p < -(input.length : Int) then
          .error (.indexError s!"position {(input.length : Int) + p} from error handler out of bounds")
        else if p > input.length then
          .error (.indexError s!"position {p} from error handler out of bounds")
        else
          .ok (hist ++ [{ object := input, start, stop, reason := "character maps to <undefined>" }],
            rep, if p < 0 then input.length - p.natAbs else p.toNat)

theorem translateCallbackExact_proven : TranslateCallbackExact := by
  refine ⟨fun _ _ _ _ _ => rfl, cfmtS400_spec, ?_⟩
  intro name cb hist input start stop
  unfold translateCallErrorhandler translateLookupHandler translateCallback
  simp only [bind, Except.bind]
  cases cb (hist ++ [{ object := input, start, stop, reason := "character maps to <undefined>" }]) with
  | raises e => rfl
  | bad => rfl
  | ret rep p =>
    simp only [ssizeOfIndex]
    by_cases ho : p > ssizeMax ∨ p < ssizeMin
    · rw [if_pos ho, if_pos ho]
    · rw [if_neg ho, if_neg ho]
      simp only
      by_cases hn : p < 0
      · rw [if_pos hn]
        by_cases hl : p < -(input.length : Int)
        · rw [if_pos (by omega), if_pos hl]
        · rw [if_neg (by omega), if_neg hl, if_neg (by omega), if_pos hn]
          congr
          omega
      · rw [if_neg hn]
        by_cases hl : p > input.length
        · rw [if_pos (by omega), if_neg (by omega), if_pos hl]
        · rw [if_neg (by omega), if_neg (by omega), if_neg hl, if_neg hn]

end PyLean.UnicodeObj.TrAll
