import PyLean.UnicodeObj.DedentTextwrap
import PyLean.UnicodeObj.CapiNewProps
import PyLean.UnicodeObj.CodecUtf8EncThm

/-!
`_PyUnicode_Dedent` (Objects/unicodeobject.c:13651-13721) against `textwrap.dedent`
(Lib/textwrap.py:416-444), over the whole C function `DedentObj.pyDedent`, encoder included.

The C function starts with `PyUnicode_AsUTF8AndSize(unicode, &src_len)` (:13654-13657): a string
holding a lone surrogate has no UTF-8 form and the call raises `UnicodeEncodeError`, which
`_PyUnicode_Dedent` passes on, while `textwrap.dedent` (`str.split`, `str.isspace`, slicing) never
fails on a `str`. For a string without surrogates the encoder gives `s.flatMap specUtf8`; the loops
only compare bytes with `'\n'`, `' '` and `'\t'`, which no byte of a multi-byte sequence equals
(every such byte is `>= 0x80`), the margin is made of ASCII bytes only, and
`PyUnicode_FromStringAndSize` (:13718) decodes the copy back. `pyDedent_cp` proves this: on such a
string, `pyDedent` is `pyUnicodeDedent` (the C loops on code points) followed by the decoder, and
`DedentVsTextwrap` is stated over `pyDedent`.
-/

namespace PyLean.UnicodeObj.DedentTextwrap

open PyLean PyLean.UnicodeObj PyLean.UnicodeObj.CapiNew PyLean.UnicodeObj.CapiWide
open PyLean.UnicodeObj.DedentObj

/-! ## UTF-8 bytes of a code-point list -/

/-- The UTF-8 bytes of the code points `s` (what `PyUnicode_AsUTF8AndSize` gives for a string
without surrogates, `CapiWide.asU8_clean`). -/
def enc (s : List Nat) : List Nat := s.flatMap specUtf8

theorem enc_cons (c : Nat) (s : List Nat) : enc (c :: s) = specUtf8 c ++ enc s := by
  simp [enc]

theorem enc_append (a b : List Nat) : enc (a ++ b) = enc a ++ enc b := by
  simp [enc]

theorem spec_ascii (c : Nat) (h : c < 128) : specUtf8 c = [c] := by
  unfold specUtf8
  simp only [Nat.reducePow]
  rw [if_pos h]

theorem spec_hi (c : Nat) (h : 128 ≤ c) : ∀ x ∈ specUtf8 c, 128 ≤ x := by
  intro x hx
  unfold specUtf8 at hx
  simp only [Nat.reducePow] at hx
  split at hx <;> (try split at hx) <;> (try split at hx) <;> simp at hx <;> omega

theorem spec_ne (c : Nat) : specUtf8 c ≠ [] := by
  unfold specUtf8
  split <;> (try split) <;> (try split) <;> simp

theorem spec_len (c : Nat) : (specUtf8 c).length ≤ 4 := by
  unfold specUtf8
  split <;> (try split) <;> (try split) <;> simp

/-- An ASCII unit `k` is in the encoding of `c` only when `c = k`. -/
theorem spec_no (c k : Nat) (hk : k < 128) (hc : c ≠ k) : k ∉ specUtf8 c := by
  intro hm
  by_cases h : c < 128
  · rw [spec_ascii c h] at hm
    simp at hm
    exact hc hm.symm
  · have := spec_hi c (by omega) k hm
    omega

theorem enc_ascii : ∀ l : List Nat, (∀ c ∈ l, c < 128) → enc l = l
  | [], _ => rfl
  | c :: l, h => by
    rw [enc_cons, spec_ascii c (h c (by simp)), enc_ascii l (fun x hx => h x (by simp [hx]))]
    rfl

theorem enc_len : ∀ l : List Nat, (enc l).length ≤ 4 * l.length
  | [] => by simp [enc]
  | c :: l => by
    rw [enc_cons, List.length_append, List.length_cons]
    have := spec_len c
    have := enc_len l
    omega

theorem enc_flatten : ∀ ls : List (List Nat), enc ls.flatten = (ls.map enc).flatten
  | [] => rfl
  | l :: ls => by
    rw [List.flatten_cons, enc_append, enc_flatten ls]
    rfl

theorem ws_ascii (c : Nat) (h : isWs c = true) : c < 128 := by
  simp only [isWs, Bool.or_eq_true, beq_iff_eq] at h
  omega

theorem nonws_hi (c : Nat) (h : 128 ≤ c) : isWs c = false := by
  simp only [isWs, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
  omega

/-! ## The C loops commute with the encoding -/

theorem nextLine_app : ∀ (l X : List Nat), 10 ∉ l →
    nextLine (l ++ X) = (l ++ (nextLine X).1, (nextLine X).2.1, (nextLine X).2.2)
  | [], X, _ => by simp
  | c :: l, X, h => by
    have hc : c ≠ 10 := fun e => h (by simp [e])
    have hl : 10 ∉ l := fun e => h (by simp [e])
    rw [List.cons_append, nextLine_cons c _ hc, nextLine_app l X hl]
    simp

theorem nextLine_enc : ∀ s : List Nat,
    nextLine (enc s) = (enc (nextLine s).1, (nextLine s).2.1, enc (nextLine s).2.2)
  | [] => rfl
  | c :: s => by
    by_cases hc : c = 10
    · subst hc
      rw [enc_cons, spec_ascii 10 (by decide)]
      simp [nextLine, enc]
    · rw [enc_cons, nextLine_app _ _ (spec_no c 10 (by decide) hc), nextLine_enc s,
        nextLine_cons c s hc, enc_cons]

theorem splitLines_enc : ∀ (f f' : Nat) (s : List Nat), s.length < f → (enc s).length < f' →
    splitLines f' (enc s) = (splitLines f s).map (fun p => (enc p.1, p.2))
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | f + 1, f' + 1, [], _, _ => by simp [splitLines, enc]
  | f + 1, f' + 1, c :: s, hf, hf' => by
    have hne : enc (c :: s) ≠ [] := by
      rw [enc_cons]; intro h; exact spec_ne c (List.append_eq_nil_iff.1 h).1
    have hl := nextLine_len (c :: s) (by simp)
    have hn := nextLine_enc (c :: s)
    have hl' := nextLine_len (enc (c :: s)) hne
    generalize hq : nextLine (c :: s) = q at hl hn
    obtain ⟨line, nl, r⟩ := q
    simp only at hl hn
    rw [hn] at hl'
    simp only at hl'
    have hs1 : splitLines (f + 1) (c :: s) = (line, nl) :: splitLines f r := by
      simp [splitLines, hq]
    obtain ⟨b, bs, hb⟩ := List.exists_cons_of_ne_nil hne
    have hs2 : splitLines (f' + 1) (enc (c :: s)) = (enc line, nl) :: splitLines f' (enc r) := by
      rw [hb] at hn ⊢
      simp [splitLines, hn]
    rw [hs1, hs2, List.map_cons,
      splitLines_enc f f' r (by simp only [List.length_cons] at hf hl; omega) (by omega)]

theorem splitLines_mem : ∀ (f : Nat) (s : List Nat), ∀ p ∈ splitLines f s, ∀ c ∈ p.1, c ∈ s
  | 0, _ => by simp [splitLines]
  | f + 1, [] => by simp [splitLines]
  | f + 1, c :: s => by
    have hsp := nextLine_spec (c :: s)
    generalize hq : nextLine (c :: s) = q at hsp
    obtain ⟨line, nl, r⟩ := q
    obtain ⟨hd, _, hr⟩ := hsp
    simp only at hd hr
    have hs1 : splitLines (f + 1) (c :: s) = (line, nl) :: splitLines f r := by
      simp [splitLines, hq]
    rw [hs1]
    intro p hp x hx
    rw [hd]
    rcases List.mem_cons.1 hp with rfl | hp
    · exact List.mem_append_left _ hx
    · have := splitLines_mem f r p hp x hx
      apply List.mem_append_right
      cases nl with
      | false => rw [hr rfl] at this; simp at this
      | true => simp only [if_true]; exact List.mem_cons_of_mem _ this

theorem blankC_enc : ∀ l : List Nat, blankC (enc l) = blankC l
  | [] => rfl
  | c :: l => by
    have ih := blankC_enc l
    simp only [blankC] at ih ⊢
    rw [enc_cons]
    by_cases h : c < 128
    · rw [spec_ascii c h, List.singleton_append, List.all_cons, List.all_cons, ih]
    · obtain ⟨b, bs, hb⟩ := List.exists_cons_of_ne_nil (spec_ne c)
      have hbw : isWs b = false := nonws_hi b (spec_hi c (by omega) b (by rw [hb]; simp))
      rw [hb, List.cons_append, List.all_cons, List.all_cons, hbw, nonws_hi c (by omega)]
      rfl

theorem wsOf_enc : ∀ l : List Nat, wsOf (enc l) = wsOf l
  | [] => rfl
  | c :: l => by
    have ih := wsOf_enc l
    simp only [wsOf] at ih ⊢
    rw [enc_cons]
    by_cases h : c < 128
    · rw [spec_ascii c h, List.singleton_append, List.takeWhile_cons, List.takeWhile_cons, ih]
    · obtain ⟨b, bs, hb⟩ := List.exists_cons_of_ne_nil (spec_ne c)
      have hbw : isWs b = false := nonws_hi b (spec_hi c (by omega) b (by rw [hb]; simp))
      rw [hb, List.cons_append, List.takeWhile_cons, List.takeWhile_cons, hbw,
        nonws_hi c (by omega)]
      rfl

theorem filt_enc : ∀ L : List (List Nat × Bool),
    ((L.map (fun p => (enc p.1, p.2))).filter (fun p => !blankC p.1)).map (fun p => wsOf p.1) =
      (L.filter (fun p => !blankC p.1)).map (fun p => wsOf p.1)
  | [] => rfl
  | p :: L => by
    simp only [List.map_cons, List.filter_cons, blankC_enc]
    by_cases hb : (!blankC p.1) = true
    · rw [if_pos hb, if_pos hb, List.map_cons, List.map_cons, wsOf_enc, filt_enc L]
    · rw [if_neg hb, if_neg hb, filt_enc L]

/-- The margin of the UTF-8 bytes is the margin of the code points. -/
theorem marginSpec_enc (s : List Nat) : marginSpec (enc s) = marginSpec s := by
  unfold marginSpec
  rw [splitLines_enc (s.length + 1) ((enc s).length + 1) s (by omega) (by omega), filt_enc]

theorem outLine_ascii (m : Nat) (l : List Nat) (nl : Bool) (ha : ∀ c ∈ l, c < 128) :
    (outLine m (l, nl)).map enc = outLine m (l, nl) := by
  unfold outLine
  split
  · simp [enc, spec_ascii]
  · split
    · rfl
    · simp only [Option.map_some]
      rw [enc_ascii]
      intro c hc
      rcases List.mem_append.1 hc with hc | hc
      · exact ha c (List.mem_of_mem_drop hc)
      · split at hc <;> simp at hc; omega

theorem outLine_enc (m : Nat) (l : List Nat) (nl : Bool)
    (h : blankC l = true ∨ m ≤ (wsOf l).length) :
    outLine m (enc l, nl) = (outLine m (l, nl)).map enc := by
  cases hb : blankC l with
  | true =>
    have ha : ∀ c ∈ l, c < 128 := fun c hc => ws_ascii c (List.all_eq_true.1 hb c hc)
    rw [enc_ascii l ha, outLine_ascii m l nl ha]
  | false =>
    have hm : m ≤ (wsOf l).length := by
      rcases h with h | h
      · rw [hb] at h; cases h
      · exact h
    have hsplit : wsOf l ++ l.dropWhile isWs = l := List.takeWhile_append_dropWhile
    have hwa : ∀ c ∈ wsOf l, c < 128 :=
      fun c hc => ws_ascii c (List.all_eq_true.1 (wsOf_all l) c hc)
    have he : enc l = wsOf l ++ enc (l.dropWhile isWs) := by
      conv => lhs; rw [← hsplit]
      rw [enc_append, enc_ascii _ hwa]
    have hbe : blankC (enc l) = false := by rw [blankC_enc, hb]
    have hl1 : ¬ (enc l).length < m := by rw [he, List.length_append]; omega
    have hl2 : ¬ l.length < m := by
      have := congrArg List.length hsplit
      rw [List.length_append] at this
      omega
    unfold outLine
    dsimp only
    simp only [hbe, hb, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hl1, hl2, Option.map_some]
    rw [enc_append, he, List.drop_append_of_le_length hm]
    conv => rhs; rw [← hsplit]
    rw [List.drop_append_of_le_length hm, enc_append,
      enc_ascii ((wsOf l).drop m) (fun c hc => hwa c (List.mem_of_mem_drop hc))]
    have hx : enc (if nl = true then [10] else []) = (if nl = true then [10] else []) := by
      cases nl <;> rfl
    rw [hx, List.append_assoc]

theorem mapM_enc (m : Nat) : ∀ L : List (List Nat × Bool),
    (∀ p ∈ L, blankC p.1 = true ∨ m ≤ (wsOf p.1).length) →
    (L.map (fun p => (enc p.1, p.2))).mapM (outLine m) = (L.mapM (outLine m)).map (List.map enc)
  | [], _ => rfl
  | (l, nl) :: L, h => by
    simp only [List.map_cons, List.mapM_cons]
    rw [outLine_enc m l nl (h (l, nl) (by simp)),
      mapM_enc m L (fun q hq => h q (List.mem_cons_of_mem _ hq))]
    cases outLine m (l, nl) <;> cases List.mapM (outLine m) L <;> rfl

theorem margin_cond (s : List Nat) : ∀ p ∈ splitLines (s.length + 1) s,
    blankC p.1 = true ∨ marginSpec s ≤ (wsOf p.1).length := by
  intro p hp
  cases hb : blankC p.1
  · right
    unfold marginSpec
    apply margin_le
    exact List.mem_map.2 ⟨p, List.mem_filter.2 ⟨hp, by simp [hb]⟩, rfl⟩
  · left; rfl

/-- The copy of the UTF-8 bytes at the code points' margin is the encoding of the copy. -/
theorem outSpec_enc (s : List Nat) :
    outSpec (marginSpec s) (enc s) = (outSpec (marginSpec s) s).map enc := by
  unfold outSpec
  rw [splitLines_enc (s.length + 1) ((enc s).length + 1) s (by omega) (by omega),
    mapM_enc _ _ (margin_cond s)]
  cases (splitLines (s.length + 1) s).mapM (outLine (marginSpec s)) with
  | none => rfl
  | some ls => simp only [Option.map_some, Option.map]; rw [enc_flatten]

/-! ## The copy: length and characters -/

theorem loop_facts : ∀ (m f : Nat) (src out t : List Nat), dedentLoop m f src out = some t →
    t.length ≤ out.length + src.length ∧ ∀ x ∈ t, x ∈ out ∨ x ∈ src
  | _, 0, src, out, t, h => by
    simp only [dedentLoop, Option.some.injEq] at h
    subst h
    exact ⟨by omega, fun x hx => .inl hx⟩
  | _, _ + 1, [], out, t, h => by
    simp only [dedentLoop, Option.some.injEq] at h
    subst h
    exact ⟨by simp, fun x hx => .inl hx⟩
  | m, f + 1, c :: rest, out, t, h => by
    have hsp := nextLine_spec (c :: rest)
    generalize hn : nextLine (c :: rest) = q at hsp
    obtain ⟨line, nl, r⟩ := q
    obtain ⟨hd, _, hr⟩ := hsp
    simp only at hd hr
    have hlen : (c :: rest).length = line.length + (if nl then r.length + 1 else 0) := by
      rw [hd]; cases nl <;> simp
    have hmL : ∀ x ∈ line, x ∈ c :: rest := by
      intro x hx; rw [hd]; exact List.mem_append_left _ hx
    have hmR : nl = true → ∀ x ∈ 10 :: r, x ∈ c :: rest := by
      intro e x hx; rw [hd, e]; exact List.mem_append_right _ (by simpa using hx)
    unfold dedentLoop at h
    simp only [hn] at h
    split at h
    · next hc =>
      have hnl : nl = true := (Bool.and_eq_true _ _ ▸ hc).2
      obtain ⟨h1, h2⟩ := loop_facts m f r _ t h
      simp only [hnl, ↓reduceIte] at hlen
      simp only [List.length_append, List.length_singleton] at h1
      refine ⟨by omega, fun x hx => ?_⟩
      rcases h2 x hx with h | h
      · rcases List.mem_append.1 h with h | h
        · exact .inl h
        · exact .inr (hmR hnl x (by simp at h; simp [h]))
      · exact .inr (hmR hnl x (List.mem_cons_of_mem _ h))
    · split at h
      · cases h
      · obtain ⟨h1, h2⟩ := loop_facts m f r _ t h
        cases nl with
        | false =>
          rw [hr rfl] at h1 h2
          simp only [Bool.false_eq_true, ↓reduceIte] at hlen h1
          simp only [List.append_nil, List.length_append, List.length_drop, List.length_nil] at h1
          refine ⟨by omega, fun x hx => ?_⟩
          rcases h2 x hx with h | h
          · rcases List.mem_append.1 h with h | h
            · rcases List.mem_append.1 h with h | h
              · exact .inl h
              · exact .inr (hmL x (List.mem_of_mem_drop h))
            · simp at h
          · simp at h
        | true =>
          simp only [↓reduceIte] at hlen h1
          simp only [List.length_append, List.length_drop, List.length_singleton] at h1
          refine ⟨by omega, fun x hx => ?_⟩
          rcases h2 x hx with h | h
          · rcases List.mem_append.1 h with h | h
            · rcases List.mem_append.1 h with h | h
              · exact .inl h
              · exact .inr (hmL x (List.mem_of_mem_drop h))
            · exact .inr (hmR rfl x (by simp at h; simp [h]))
          · exact .inr (hmR rfl x (List.mem_cons_of_mem _ h))

theorem out_facts (s t : List Nat) (h : outSpec (marginSpec s) s = some t) :
    t.length ≤ s.length ∧ ∀ x ∈ t, x ∈ s := by
  rw [← (dedentSpec_proven s).2] at h
  obtain ⟨h1, h2⟩ := loop_facts _ _ s [] t h
  refine ⟨by simpa using h1, fun x hx => ?_⟩
  rcases h2 x hx with h | h
  · cases h
  · exact h

/-! ## The decoder gives the code points back -/

theorem decSpec_enc (t : Str) (ht : Scalar t) (fuel : Nat) (hf : (enc t).length < fuel) :
    decSpec (enc t) fuel = .ok (t, canonicalKind t) := by
  have hv : Bytes.Valid (enc t) := by
    intro x hx
    unfold enc at hx
    obtain ⟨c, hc, hx⟩ := List.mem_flatMap.1 hx
    exact spec_lt256 c (ht.1 c hc) x hx
  obtain ⟨s', r, hs', hsr, hno, heq⟩ := utf8DecodeExact_proven (enc t) (.std .strict) true fuel hv hf
  have hnil : ∀ k, wfSeq (([] : List Nat).take k) = false := by
    intro k; simp only [List.take_nil]; decide
  obtain ⟨h1, h2⟩ := utf8_split_unique ht hs' (by rw [List.append_nil]; exact hsr) hnil hno
  subst h1; subst h2
  simp only [Bool.not_true] at heq
  unfold decSpec
  rw [heq]
  simp [bad8]

theorem size_ok (n : Nat) (h : n < 2 ^ 59) : ¬ ssizeMax - compactStructSize < (n : Int) := by
  unfold ssizeMax compactStructSize
  omega

theorem fits_ok (n : Nat) (h : n < 2 ^ 59) : fits .ucs4 (n : Int) = true := by
  rw [fits_iff]
  have hw : ((Kind.ucs4.width : Nat) : Int) = 4 := rfl
  have hs : structSizeOf .ucs4 = 56 := rfl
  have hm : ssizeMax = 9223372036854775807 := by unfold ssizeMax; omega
  rw [hw, hs, hm]
  omega

theorem fromSS_enc (t : Str) (ht : Scalar t) (hlen : (enc t).length < 2 ^ 59) :
    fromStringAndSize (some (enc t)) ((enc t).length : Int) ((enc t).length + 2) =
      .ok (t, canonicalKind t) := by
  have hf : ((enc t).length : Int) < (((enc t).length + 2 : Nat) : Int) := by omega
  rw [fromStringAndSizeExact_proven (some (enc t)) _ _ hf ?_]
  · have h1 : ¬ ((enc t).length : Int) < 0 := Int.not_lt.2 (Int.natCast_nonneg _)
    rw [if_neg h1]
    simp only
    rw [if_neg (size_ok _ hlen), Int.toNat_natCast, List.take_length]
    exact decSpec_enc t ht _ (Nat.lt_succ_of_lt (Nat.lt_succ_self _))
  · intro b hb _
    cases hb
    exact ⟨Int.le_refl _, fits_ok _ hlen⟩

theorem not_big (s : Str) (h : s.length < 2 ^ 56) : u8TooBig s = false := by
  unfold u8TooBig u8Mcs
  cases canonicalKind s <;> simp [mcsOf, ssizeMax] <;> omega

/-! ## `pyDedent` on a string without surrogates -/

/-- `_PyUnicode_Dedent` on a `str` without surrogates (`Scalar`: code points, no surrogate) that
fits in memory: `PyUnicode_AsUTF8AndSize` succeeds, and the result is the C loops run on the code
points (`pyUnicodeDedent`), decoded: the argument itself at margin 0, `MemoryError` when
`PyMem_Malloc` fails, else a new `str` of the canonical kind. -/
theorem pyDedent_cp (s : Str) (filled ok : Bool) (hs : Scalar s) (hlen : s.length < 2 ^ 56) :
    pyDedent (.str s filled) ok =
      if marginSpec s = 0 then some (.ok .same)
      else if !ok then some (.error memoryError)
      else (pyUnicodeDedent s).map fun t => .ok (.fresh t (canonicalKind t)) := by
  have hr : (asUtf8AndSize (.str s filled) true).r = .ok (enc s) := by
    rw [(asU8_clean s filled true hs.2).1, not_big s hlen]
    simp [enc]
  rw [dedentObjSpec_proven.2.2 _ ok _ hr, marginSpec_enc]
  by_cases h0 : marginSpec s = 0
  · simp [h0]
  · rw [if_neg h0, if_neg h0]
    cases ok
    · rfl
    · simp only [Bool.not_true, Bool.false_eq_true, if_false]
      rw [outSpec_enc s]
      have hne : s.length ≠ 0 := by
        intro h
        apply h0
        rw [List.length_eq_zero_iff.1 h]
        simp [marginSpec, splitLines, marginFrom]
      have hp : pyUnicodeDedent s = outSpec (marginSpec s) s := by
        obtain ⟨h1, h2⟩ := dedentSpec_proven s
        simp only [pyUnicodeDedent, hne, if_false, h1, h0, h2]
      rw [hp]
      cases ho : outSpec (marginSpec s) s with
      | none => rfl
      | some t =>
        obtain ⟨hl, hm⟩ := out_facts s t ho
        have ht : Scalar t := ⟨fun x hx => hs.1 x (hm x hx), fun x hx => hs.2 x (hm x hx)⟩
        have hb : (enc t).length < 2 ^ 59 := by have := enc_len t; omega
        simp only [Option.map_some]
        rw [fromSS_enc t ht hb]

/-! ## The property -/

/-- `'  a\udc80\n'`: two spaces, `a`, a lone surrogate, a newline. -/
def wsur : Str := [32, 32, 97, 0xDC80, 10]

theorem dedent_sur_witness :
    textwrapDedent wsur = [97, 0xDC80, 10] ∧ surRunLen [10] = 0 := by
  decide

/-- `_PyUnicode_Dedent` against `textwrap.dedent`, as the 3.15.2 comment states their difference
("Unlike `textwrap.dedent`, this only supports spaces and tabs and doesn't normalize empty lines",
unicodeobject.c:13646-13647), over the whole C function (`DedentObj.pyDedent`, encoder included),
for a `str` argument that fits in memory (type invariant: at most 2^56 characters):

* where the input has no lone surrogate (`Scalar`), ends in `'\n'` (what `pymain_run_command`
  passes, Modules/main.c:260) and holds no `str.isspace` character but `' '`, `'\t'` and `'\n'`
  (so "only spaces and tabs" changes nothing): at a positive margin, when `PyMem_Malloc` succeeds,
  the C function returns a new `str` equal to `textwrap.dedent`'s result; at margin 0 it returns
  its argument itself, while `textwrap.dedent` returns it with every line of only spaces and tabs
  made empty (`normBlank`): blank-line normalisation is the only difference;
* a lone surrogate anywhere: the C function raises the UTF-8 encoder's
  `UnicodeEncodeError('utf-8', s, i, j, 'surrogates not allowed')` for the first run of
  surrogates (:13654-13657) whatever the margin and the allocator do, where `textwrap.dedent`
  returns a `str`: for `'  a\udc80\n'` the C function raises "'utf-8' codec can't encode character
  '\udc80' in position 3: surrogates not allowed", and `textwrap.dedent` gives `'a\udc80\n'`;
* "only supports spaces and tabs": a line holding a form feed is blank to `textwrap.dedent`
  (`str.isspace`) but not to the C code, which with `w1` finds a line with no indent and returns
  the command unchanged (on 3.15.2 the command fails with `IndentationError`; `textwrap.dedent`
  would give a runnable program printing `[10, 10]`), and with `w2` keeps the form feed
  (`[10, 12, 10]`, `textwrap.dedent`: `[10, 10]`);
* "doesn't normalize empty lines": `w3`, margin 0 with a line of two spaces, runs unchanged
  (`[10, 32, 32, 10]`), where `textwrap.dedent` empties the line (`[10, 10]`).

Rejected: the C function equal to `textwrap.dedent` (the 3.14.7 comment; fails `w1`, `w3`, and
the surrogate clause), the loops without the encoder (`pyUnicodeDedent` returning a value: fails
the surrogate clause and `wsur`), the identity (fails the agreement at a positive margin), blank
lines normalised at margin 0 (fails the second clause and `w3`), a form feed counted as
indentation or as blank (fails `w1`, `w2`), the error at the surrogate's byte offset or only for
an indented input (fails `wsur`, position 3, and the surrogate clause at margin 0). -/
def DedentVsTextwrap : Prop :=
  (∀ (src : Str) (filled ok : Bool), Scalar src → src.length < 2 ^ 56 →
    src.getLast? = some 10 → OnlySpTab src →
    (0 < marginSpec src → pyDedent (.str src filled) true =
        some (.ok (.fresh (textwrapDedent src) (canonicalKind (textwrapDedent src))))) ∧
    (marginSpec src = 0 → pyDedent (.str src filled) ok = some (.ok .same) ∧
        textwrapDedent src = normBlank src)) ∧
  (∀ (pre : Str) (c : Nat) (r : Str) (filled ok : Bool),
    (∀ x ∈ pre, isSurrogate x = false) → isSurrogate c = true →
    (pre ++ c :: r).length < 2 ^ 56 →
    pyDedent (.str (pre ++ c :: r) filled) ok =
      some (.error (encodeError "utf-8" (pre ++ c :: r) pre.length
        (pre.length + 1 + surRunLen r) "surrogates not allowed"))) ∧
  (∀ filled ok, pyDedent (.str wsur filled) ok =
      some (.error (encodeError "utf-8" wsur 3 4 "surrogates not allowed")) ∧
    textwrapDedent wsur = [97, 0xDC80, 10]) ∧
  (∀ filled ok, pyDedent (.str w1 filled) ok = some (.ok .same) ∧ textwrapDedent w1 = tw) ∧
  (∀ filled, pyDedent (.str w2 filled) true = some (.ok (.fresh r2 .ascii)) ∧
    textwrapDedent w2 = tw) ∧
  (∀ filled ok, pyDedent (.str w3 filled) ok = some (.ok .same) ∧ textwrapDedent w3 = tw ∧
    tw ≠ w3)

theorem dedentVsTextwrap_proven : DedentVsTextwrap := by
  have hsur : ∀ (pre : Str) (c : Nat) (r : Str) (filled ok : Bool),
      (∀ x ∈ pre, isSurrogate x = false) → isSurrogate c = true →
      (pre ++ c :: r).length < 2 ^ 56 →
      pyDedent (.str (pre ++ c :: r) filled) ok =
        some (.error (encodeError "utf-8" (pre ++ c :: r) pre.length
          (pre.length + 1 + surRunLen r) "surrogates not allowed")) :=
    fun pre c r filled ok hp hc hl =>
      dedentObjSpec_proven.2.1 pre c r filled ok hp hc (not_big _ hl)
  obtain ⟨⟨e1, t1⟩, ⟨e2, t2⟩, ⟨e3, t3, n3⟩⟩ := dedent_textwrap_witnesses
  have m1 : marginSpec w1 = 0 := by decide
  have m2 : marginSpec w2 ≠ 0 := by decide
  have m3 : marginSpec w3 = 0 := by decide
  have s1 : Scalar w1 := ⟨by unfold Str.Valid; decide, by decide⟩
  have s2 : Scalar w2 := ⟨by unfold Str.Valid; decide, by decide⟩
  have s3 : Scalar w3 := ⟨by unfold Str.Valid; decide, by decide⟩
  have k2 : canonicalKind r2 = .ascii := by decide
  refine ⟨fun src filled ok hs hl he hsp => ?_, hsur, fun filled ok => ?_,
    fun filled ok => ?_, fun filled => ?_, fun filled ok => ?_⟩
  · have hne : src.length ≠ 0 := by
      intro h; rw [List.length_eq_zero_iff.1 h] at he; simp at he
    obtain ⟨hsearch, hloop⟩ := dedentSpec_proven src
    obtain ⟨_, hfacts⟩ := split_facts (src.length + 1) src (Nat.lt_succ_self _) (.inr he)
    rw [pyDedent_cp src filled _ hs hl, pyDedent_cp src filled _ hs hl]
    refine ⟨fun hpos => ?_, fun h0 => ⟨by simp [h0], ?_⟩⟩
    · have hm0 : marginSpec src ≠ 0 := by omega
      rw [if_neg hm0]
      simp only [Bool.not_true, Bool.false_eq_true, if_false]
      have : pyUnicodeDedent src = some (textwrapDedent src) := by
        simp only [pyUnicodeDedent, hne, if_false, hsearch, hm0, hloop]
        rw [tw_eq src hsp he]
        unfold outSpec
        rw [mapM_some (outLine (marginSpec src))
          (fun p => (if blankC p.1 then [] else p.1.drop (marginSpec src)) ++ [10]) _ ?_]
        · rfl
        · intro p hp
          obtain ⟨hnl, _, _⟩ := hfacts p hp
          obtain ⟨l, nl⟩ := p
          simp only at hnl
          subst hnl
          unfold outLine
          cases hb : blankC l
          · have hlt := wsOf_lt l hb
            have hle : marginSpec src ≤ (wsOf l).length := by
              unfold marginSpec
              apply margin_le
              exact List.mem_map.2 ⟨(l, true), List.mem_filter.2 ⟨hp, by simp [hb]⟩, rfl⟩
            have : ¬ l.length < marginSpec src := by omega
            simp [this]
          · simp
      rw [this]
      rfl
    · rw [tw_eq src hsp he, h0]
      unfold normBlank
      congr 1
      apply List.map_congr_left
      intro p hp
      obtain ⟨hnl, _, _⟩ := hfacts p hp
      simp [hnl]
  · refine ⟨?_, dedent_sur_witness.1⟩
    have := hsur [32, 32, 97] 0xDC80 [10] filled ok (by decide) (by decide) (by decide)
    rw [dedent_sur_witness.2] at this
    exact this
  · refine ⟨?_, t1⟩
    rw [pyDedent_cp w1 filled ok s1 (by decide), if_pos m1]
  · refine ⟨?_, t2⟩
    rw [pyDedent_cp w2 filled true s2 (by decide), if_neg m2, e2]
    simp [k2]
  · refine ⟨?_, t3, n3⟩
    rw [pyDedent_cp w3 filled ok s3 (by decide), if_pos m3]

end PyLean.UnicodeObj.DedentTextwrap
