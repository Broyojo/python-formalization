import PyLean.UnicodeObj.TextCtypeFlags
import PyLean.UnicodeObj.ConcatFillProps

/-!
`unicode_repr`, Objects/unicodeobject.c:12707-12795 (CPython 3.15.2), as a whole: the first
pass with its `OverflowError` (:12717-12749), the quote choice (:12751-12762), `PyUnicode_New`
(:12764-12766) and the second pass (:12770-12789, `STRINGLIB(repr)`, Objects/stringlib/repr.h:8-95).
The per-character pieces `reprScanStep`, `reprQuote`, `reprChar` and `stringlibRepr` are those of
`Repr.lean`. `Py_UNICODE_ISPRINTABLE` is `isPrintable`, the `PRINTABLE_MASK` flag of the
Unicode database records (Objects/unicodetype_db.h, `Ctype.lean`), read from the table itself.

The result is the kind of the new object and its code points: `PyUnicode_New(osize, maxch)`
picks the kind from `maxch`, and the writes `PyUnicode_WRITE` / `STRINGLIB_CHAR` store each
code point cast to that kind's unit (`copyUnits`).

Scope: `PyObject_Malloc` failing is not modelled (`newObj … true`). The two additions after the
loop, `osize += squote` (:12757) and `osize += 2` (:12762), are signed `Py_ssize_t` additions
with no check; when they pass `PY_SSIZE_T_MAX` the behaviour is undefined, which the model marks
with `modelFuel` (never a Python outcome). That needs a string of more than 2^62 code points.
-/

namespace PyLean.UnicodeObj.SubRepr

open PyLean PyLean.UnicodeObj PyLean.UnicodeObj.CatFill

def reprOverflow : PyExc := .overflowError "string is too long to generate repr"

/-- The first loop of `unicode_repr`, :12717-12749: `reprScanStep` is the `switch`
(:12719-12742) with its `incr` (`reprIncr`), checked against `PY_SSIZE_T_MAX` before it is
added (:12743-12748). -/
def reprLoop : Str → ReprScan → Py ReprScan
  | [], a => .ok a
  | ch :: cs, a =>
    if (a.osize : Int) > ssizeMax - (reprIncr ch) then .error reprOverflow   -- :12743-12747
    else reprLoop cs (reprScanStep a ch)                                      -- :12748

/-- `unicode_repr(unicode)`, :12707-12795. -/
def unicodeReprPy (s : Str) : Py (Kind × Str) :=
  match reprLoop s {} with                                                  -- :12709-12749
  | .error e => .error e
  | .ok a =>
    let quote := reprQuote a.squote a.dquote                                -- :12751, :12753-12760
    let changed := a.osize != s.length || a.squote != 0                     -- :12752-12754
    let osize : Int :=
      (if a.squote ≠ 0 ∧ a.dquote ≠ 0 then a.osize + a.squote else a.osize) + 2  -- :12755-12762
    if osize > ssizeMax then .error .modelFuel                              -- signed overflow (UB)
    else match newObj osize.toNat a.maxch true with                         -- :12764-12766
      | .error e => .error e
      | .ok k =>
        let out := if !changed then [quote] ++ s ++ [quote]                 -- :12770-12777
          else stringlibRepr s quote                                        -- :12778-12789
        .ok (k, copyUnits k out)

/-! ## The documented reading -/

/-- How `repr` shows one character when `q` is the quote (Python language reference,
"String and Bytes literals"; `str.isprintable`: "a character is printable if repr() may use it
in its output"): the quote and the backslash escaped, `\t` `\n` `\r`, every other printable
character as itself, every other non-printable one as `\xhh`, `\uhhhh` or `\Uhhhhhhhh`, the
shortest that holds it. -/
def reprEsc (q c : Nat) : Str :=
  if c = q ∨ c = 92 then [92, c]
  else if c = 9 then [92, 116]
  else if c = 10 then [92, 110]
  else if c = 13 then [92, 114]
  else if isPrintable c then [c]
  else if c < 0x100 then [92, 120] ++ hexDigits 2 c
  else if c < 0x10000 then [92, 117] ++ hexDigits 4 c
  else [92, 85] ++ hexDigits 8 c

/-- The quote: `"` when the string holds `'` and no `"`, else `'`. -/
def reprQuoteDoc (s : Str) : Nat := if 39 ∈ s ∧ 34 ∉ s then 34 else 39

/-- `repr(s)` as documented. -/
def reprDoc (s : Str) : Str :=
  let q := reprQuoteDoc s
  [q] ++ s.flatMap (reprEsc q) ++ [q]

/-- The length of the escapes with each quote character counted as one: what may not exceed
`PY_SSIZE_T_MAX`. `0x110000` is no character, so no quote is escaped. -/
def reprCost (s : Str) : Nat := (s.map fun c => (reprEsc 0x110000 c).length).sum

/-- What `unicode_repr` does, for every string: `OverflowError` when the escapes (each quote
counted once) exceed `PY_SSIZE_T_MAX`; undefined behaviour when only the quotes push the length
past it; `PyUnicode_New`'s `MemoryError` for a length it cannot allocate; otherwise the
documented `repr`, in the canonical kind of its characters. -/
def reprSpec (s : Str) : Py (Kind × Str) :=
  let out := reprDoc s
  if (reprCost s : Int) > ssizeMax then .error reprOverflow
  else if (out.length : Int) > ssizeMax then .error .modelFuel
  else do
    pyUnicodeNew out.length (max 127 (maxCharOf out))
    .ok (canonicalKind out, out)

/-! ## Lemmas -/

theorem printable_ascii (c : Nat) (h : c < 128) : isPrintable c = decide (32 ≤ c ∧ c < 127) := by
  rw [latin1_printable c (by omega)]
  unfold latin1Printable
  by_cases h1 : 32 ≤ c ∧ c < 127 <;> simp only [h1, decide_true, decide_false] <;> simp <;> omega

theorem reprIncr_eq (c : Nat) (hc : c ≤ maxUnicode) :
    reprIncr c = (reprEsc 0x110000 c).length := by
  unfold maxUnicode at hc
  unfold reprIncr reprScanStep reprEsc
  by_cases hlt : c < 128
  · have hp := printable_ascii c hlt
    (repeat' split) <;> simp_all [hexDigits_length] <;> omega
  · (repeat' split) <;> simp_all [hexDigits_length] <;> omega

theorem reprChar_eq (q c : Nat) (hq : q = 39 ∨ q = 34) : reprChar q c = reprEsc q c := by
  unfold reprChar reprEsc
  by_cases hlt : c < 128
  · have hp := printable_ascii c hlt
    (repeat' split) <;> simp_all <;> omega
  · (repeat' split) <;> simp_all <;> omega

theorem reprIncr_pos' (c : Nat) : 1 ≤ reprIncr c := reprIncr_pos c

/-- The loop raises exactly when the total passes `PY_SSIZE_T_MAX`. -/
theorem reprLoop_eq (s : Str) (a : ReprScan) (ha : (a.osize : Int) ≤ ssizeMax) :
    reprLoop s a =
      if (a.osize : Int) + ((s.map reprIncr).sum : Nat) > ssizeMax then .error reprOverflow
      else .ok (s.foldl reprScanStep a) := by
  induction s generalizing a with
  | nil => simp only [reprLoop, List.map_nil, List.sum_nil]; rw [if_neg (by omega)]; rfl
  | cons c cs ih =>
    have hf := (reprStep_fields a c).1
    have hpos := reprIncr_pos c
    simp only [reprLoop, List.map_cons, List.sum_cons, List.foldl_cons]
    by_cases h : (a.osize : Int) > ssizeMax - (reprIncr c)
    · rw [if_pos h, if_pos (by push_cast; omega)]
    · rw [if_neg h, ih _ (by rw [hf]; push_cast; omega), hf]
      push_cast
      by_cases h2 : (a.osize : Int) + (reprIncr c : Int) + (((cs.map reprIncr).sum : Nat) : Int) > ssizeMax
      · rw [if_pos h2, if_pos (by omega)]
      · rw [if_neg h2, if_neg (by omega)]

/-- `maxch` is the one it started with or a printable non-ASCII character of the string. -/
theorem maxch_src (s : Str) (a : ReprScan) :
    (s.foldl reprScanStep a).maxch = a.maxch ∨
      ((s.foldl reprScanStep a).maxch ∈ s ∧ isPrintable (s.foldl reprScanStep a).maxch = true ∧
        128 ≤ (s.foldl reprScanStep a).maxch) := by
  induction s generalizing a with
  | nil => left; rfl
  | cons c cs ih =>
    simp only [List.foldl_cons]
    have hstep : (reprScanStep a c).maxch = a.maxch ∨
        ((reprScanStep a c).maxch = c ∧ isPrintable c = true ∧ 128 ≤ c) := by
      unfold reprScanStep
      split; · left; rfl
      split; · left; rfl
      split; · left; rfl
      split; · left; rfl
      split; · left; rfl
      split
      · rename_i h1 h2 h3 h4 h5 h6
        simp only
        by_cases hm : c ≤ a.maxch
        · left; omega
        · right; exact ⟨by omega, h6, by omega⟩
      all_goals (left; (repeat' split) <;> rfl)
    rcases ih (reprScanStep a c) with h | h
    · rcases hstep with h2 | h2
      · left; rw [h, h2]
      · right; rw [h, h2.1]; exact ⟨List.mem_cons_self, h2.2⟩
    · right; exact ⟨List.mem_cons_of_mem _ h.1, h.2⟩

theorem esc_one (c : Nat) (h1 : reprIncr c = 1) (h39 : c ≠ 39) (hc : c ≤ maxUnicode) :
    reprEsc 39 c = [c] := by
  have hl := reprIncr_eq c hc
  rw [h1] at hl
  have he : reprEsc 39 c = reprEsc 0x110000 c := by
    unfold reprEsc
    simp only [show (c = 39 ∨ c = 92) ↔ (c = 0x110000 ∨ c = 92) by unfold maxUnicode at hc; omega]
  rw [he]
  revert hl
  unfold reprEsc
  repeat' split
  all_goals simp [hexDigits_length]

theorem flatMap_esc (s : Str) (h : ∀ c ∈ s, reprEsc 39 c = [c]) : s.flatMap (reprEsc 39) = s := by
  induction s with
  | nil => rfl
  | cons c cs ih =>
    rw [List.flatMap_cons, h c List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    rfl

theorem flatMap_char (s : Str) (q : Nat) (hq : q = 39 ∨ q = 34) :
    s.flatMap (reprChar q) = s.flatMap (reprEsc q) := by
  induction s with
  | nil => rfl
  | cons c cs ih => rw [List.flatMap_cons, List.flatMap_cons, ih, reprChar_eq q c hq]

theorem reprQuote_doc (s : Str) : reprQuote (s.count 39) (s.count 34) = reprQuoteDoc s := by
  unfold reprQuote reprQuoteDoc
  by_cases h1 : 39 ∈ s <;> by_cases h2 : 34 ∈ s <;>
    simp [h1, h2, List.count_eq_zero, List.count_pos_iff]

/-- The facts about the second pass that the whole-body theorem needs. -/
theorem reprFinish_facts (s : Str) (hv : Str.Valid s) :
    (reprFinish s (s.foldl reprScanStep {})).1 = reprDoc s ∧
    (reprFinish s (s.foldl reprScanStep {})).2.1 = (reprDoc s).length ∧
    (s.foldl reprScanStep {}).maxch = max 127 (maxCharOf (reprDoc s)) ∧
    (s.foldl reprScanStep {}).maxch ≤ 0x10FFFF := by
  generalize ha : s.foldl reprScanStep {} = a
  obtain ⟨e1, e2, e3⟩ := reprScan_fields s {}
  rw [ha] at e1 e2 e3
  simp only [Nat.zero_add] at e1 e2 e3
  have htp := reprTwoPasses_proven s
  simp only [unicodeReprFull, reprScan, ha] at htp
  have hq : reprQuote a.squote a.dquote = reprQuoteDoc s := by
    rw [e2, e3]; exact reprQuote_doc s
  have hout : (reprFinish s a).1 = reprDoc s := by
    simp only [reprFinish]
    rw [hq]
    by_cases hc : (a.osize != s.length || a.squote != 0) = true
    · simp only [hc, Bool.not_true, Bool.false_eq_true, if_false, stringlibRepr, reprDoc]
      have hq' : reprQuoteDoc s = 39 ∨ reprQuoteDoc s = 34 := by
        unfold reprQuoteDoc; split <;> simp
      rw [flatMap_char s _ hq']
    · simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hc
      obtain ⟨c1, c2⟩ := hc
      have hn : (!(a.osize != s.length || a.squote != 0)) = true := by simp [c1, c2]
      simp only [hn, if_true, reprDoc]
      have h39 : 39 ∉ s := by
        rw [← List.count_eq_zero, ← e2, c2]
      have hqd : reprQuoteDoc s = 39 := by unfold reprQuoteDoc; simp [h39]
      rw [hqd, flatMap_esc s]
      intro c hcs
      exact esc_one c (sum_one s (by rw [← e1]; exact c1) c hcs)
        (fun h => h39 (h ▸ hcs)) (hv c hcs)
  rw [hout] at htp
  obtain ⟨hlen, hle⟩ := htp
  have hmono : 127 ≤ a.maxch := by
    have := maxch_mono s {}
    rw [ha] at this
    exact this
  have hsrc := maxch_src s {}
  rw [ha] at hsrc
  have hmem : a.maxch = 127 ∨ a.maxch ∈ reprDoc s := by
    rcases hsrc with h | ⟨h1, h2, h3⟩
    · left; exact h
    · right
      simp only [reprDoc, List.mem_append, List.mem_cons, List.mem_flatMap]
      left; right
      refine ⟨a.maxch, h1, ?_⟩
      have hq' : reprQuoteDoc s ≤ 39 := by unfold reprQuoteDoc; split <;> omega
      have : reprEsc (reprQuoteDoc s) a.maxch = [a.maxch] := by
        unfold reprEsc
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h2]
      rw [this]; exact List.mem_singleton_self _
  have hmax : a.maxch ≤ 0x10FFFF := by
    rcases hsrc with h | ⟨h1, -, -⟩
    · rw [h]; decide
    · exact hv _ h1
  refine ⟨hout, hlen.symm, ?_, hmax⟩
  have h1 : maxCharOf (reprDoc s) ≤ a.maxch :=
    foldl_max_le _ 0 _ (Nat.zero_le _) hle
  rcases hmem with h | h
  · omega
  · have h2 := foldl_max_mem (reprDoc s) 0 a.maxch h
    simp only [maxCharOf] at h1 ⊢
    omega

/-- `unicode_repr` is the documented `repr` for every string (type invariant: code points up
to U+10FFFF): `OverflowError('string is too long to generate repr')` exactly when the escapes,
each quote counted once, exceed `PY_SSIZE_T_MAX`; otherwise the quote is `"` only for a string
with `'` and no `"`; the chosen quote and the backslash are escaped, `\t` `\n` `\r` written as
such, every other printable character copied and every other one escaped as `\xhh` (below
U+0100), `\uhhhh` (below U+10000) or `\Uhhhhhhhh`; the new object has the canonical kind of
those characters (ASCII unless a printable non-ASCII character is copied), with no character cut
by the kind of the buffer; or `PyUnicode_New`'s `MemoryError` for a length it cannot allocate.
Outside: the undefined signed overflow of the two additions after the loop (`modelFuel`). -/
def ReprExact : Prop := ∀ s : Str, Str.Valid s → unicodeReprPy s = reprSpec s

theorem newObj_true (n m : Nat) :
    newObj n m true = match pyUnicodeNew n m with
      | .error e => .error e
      | .ok _ => .ok (newKind n m) := by
  unfold newObj
  cases pyUnicodeNew n m <;> simp [bind, Except.bind, pure, Except.pure]

theorem reprExact_proven : ReprExact := by
  intro s hv
  have h0 : ((({} : ReprScan).osize : Nat) : Int) ≤ ssizeMax := by decide
  have hcost : (s.map reprIncr).sum = reprCost s := by
    unfold reprCost
    congr 1
    exact List.map_congr_left (fun c hc => reprIncr_eq c (hv c hc))
  unfold unicodeReprPy reprSpec
  rw [reprLoop_eq s {} h0, hcost]
  simp only [show ((({} : ReprScan).osize : Nat) : Int) = 0 from rfl, Int.zero_add]
  by_cases hov : (reprCost s : Int) > ssizeMax
  · rw [if_pos hov, if_pos hov]
  rw [if_neg hov, if_neg hov]
  obtain ⟨hout, hlen, hmx, hm⟩ := reprFinish_facts s hv
  generalize ha : s.foldl reprScanStep {} = a at hout hlen hmx hm
  have hos : ((if a.squote ≠ 0 ∧ a.dquote ≠ 0 then a.osize + a.squote else a.osize) + 2 : Int) =
      ((reprDoc s).length : Int) := by
    rw [← hlen]; simp only [reprFinish]; split <;> push_cast <;> rfl
  have hout' : (if !(a.osize != s.length || a.squote != 0) then
      [reprQuote a.squote a.dquote] ++ s ++ [reprQuote a.squote a.dquote]
      else stringlibRepr s (reprQuote a.squote a.dquote)) = reprDoc s := hout
  simp only
  rw [hos]
  by_cases hbig : ((reprDoc s).length : Int) > ssizeMax
  · rw [if_pos hbig, if_pos hbig]
  rw [if_neg hbig, if_neg hbig, Int.toNat_natCast, newObj_true, hmx]
  cases hn : pyUnicodeNew ((reprDoc s).length) (max 127 (maxCharOf (reprDoc s))) with
  | error e => rfl
  | ok u =>
    simp only [bind, Except.bind, pure, Except.pure]
    rw [hout']
    have hne : (reprDoc s).length ≠ 0 := by simp [reprDoc]
    have hk : newKind (reprDoc s).length (max 127 (maxCharOf (reprDoc s))) = canonicalKind (reprDoc s) := by
      simp only [newKind, hne, if_false, canonicalKind, kindOfMax]
      by_cases h : maxCharOf (reprDoc s) < 128
      · rw [if_pos (by omega), if_pos h]
      · rw [show max 127 (maxCharOf (reprDoc s)) = maxCharOf (reprDoc s) by omega]
    rw [hk]
    have hcu : copyUnits (canonicalKind (reprDoc s)) (reprDoc s) = reprDoc s := by
      apply copyUnits_id
      intro c hc
      have h1 := foldl_max_mem (reprDoc s) 0 c hc
      have h2 : maxCharOf (reprDoc s) ≤ 0x10FFFF := by
        have := hm; rw [hmx] at this; omega
      simp only [maxCharOf] at h2
      simp only [canonicalKind, maxCharOf]
      generalize List.foldl max 0 (reprDoc s) = M at *
      unfold kindOfMax
      (repeat' split) <;> simp only [Kind.maxChar] <;> omega
    rw [hcu]

end PyLean.UnicodeObj.SubRepr
