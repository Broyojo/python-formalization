import PyLean.UnicodeObj.WriterCoreSucceed

/-!
# `_PyUnicodeWriter_InitWithBuffer` through its caller `PyUnicode_DecodeASCII`

`PyUnicode_DecodeASCII` (unicodeobject.c:7452-7549) is the caller of `_PyUnicodeWriter_InitWithBuffer`
the difftest reaches: it allocates `size` ASCII characters, copies the ASCII prefix, hands the str to
the writer (:7481-7483) and then writes into it through the writer's cached `kind` and `data`, with no
`Prepare` for an ASCII byte (:7490-7497) and a `PrepareKind(2)` before a replacement character
(:7506-7521). So the writer must own the buffer, be writable, and have the buffer's kind and size,
or those writes go wrong. `CoreDecodeAscii` says the result is the decoding, for the handlers that do
not call back into Python.
-/

namespace PyLean.UnicodeObj.WCore

/-- What `bytes.decode('ascii', h)` gives for `h` in `replace`, `surrogateescape`, `ignore`. -/
def asciiOut (h : String) : Bytes → Str
  | [] => []
  | c :: t => (if c < 128 then [c] else if h = "ignore" then [] else
      if h = "replace" then [0xfffd] else [c + 0xdc00]) ++ asciiOut h t

def DecOut (h : String) (b : Bytes) : Py SObj → Prop
  | .error e => e = noMem
  | .ok o => o.chars = asciiOut h b ∧ kindOfMax o.maxv = kindOfMax (maxCharOf o.chars)

instance (h : String) (b : Bytes) : (r : Py SObj) → Decidable (DecOut h b r)
  | .error e => inferInstanceAs (Decidable (e = noMem))
  | .ok o => inferInstanceAs (Decidable (o.chars = asciiOut h b ∧
      kindOfMax o.maxv = kindOfMax (maxCharOf o.chars)))

/-- **`PyUnicode_DecodeASCII` with the writer.** For the handlers `replace`, `surrogateescape` and
`ignore`, the result is the decoding with the canonical kind, or `MemoryError`; with an allocator
that never fails and a small input it is the decoding. -/
def CoreDecodeAscii (F : Fns) : Prop :=
  (∀ (A : Alloc) (b : Bytes) (h : String), (h = "replace" ∨ h = "surrogateescape" ∨ h = "ignore") →
    (∀ c ∈ b, c < 256) → (b.length : Int) ≤ 2 ^ 58 → DecOut h b (decodeAscii F A b h)) ∧
  (∀ (b : Bytes) (h : String), (h = "replace" ∨ h = "surrogateescape" ∨ h = "ignore") →
    (∀ c ∈ b, c < 256) → (b.length : Int) ≤ 2 ^ 58 → okP (decodeAscii F noFail b h) = true)

/-! ## The loop -/

theorem rw_of {w : CW} (hw : Inv w) (hr : w.readonly = false) (hb : w.buffer ≠ none) :
    ∃ b, w.buffer = some b ∧ BufOK b ∧ w.maxchar = b.maxv ∧ RW w b := by
  rcases hw.buf with ⟨h, _⟩ | ⟨b, h1, h2, h3, ⟨h4, _⟩ | h4⟩
  · exact absurd h hb
  · rw [hr] at h4; cases h4
  · exact ⟨b, h1, h2, h3, h4⟩

theorem buf_of_pos {w : CW} (hw : Inv w) (hp : 0 < w.pos) : w.buffer ≠ none := by
  rcases hw.buf with ⟨_, h, _⟩ | ⟨b, h1, _⟩
  · omega
  · rw [h1]; simp

/-- What the loop keeps true. -/
structure LoopOK (w w' : CW) : Prop where
  inv : Inv w'
  ro : w'.readonly = false
  canon : Canon w'
  buf : w'.buffer ≠ none
  size : w'.size = w.size
  minLength : w'.minLength = w.minLength

theorem loop_spec (A : Alloc) (h : String)
    (hh : h = "replace" ∨ h = "surrogateescape" ∨ h = "ignore") :
    ∀ (rest : Bytes) (w : CW), Inv w → w.readonly = false → Canon w → w.buffer ≠ none →
      w.pos + rest.length ≤ w.size → (∀ c ∈ rest, c < 256) →
      ((decodeAsciiLoop Bodies.real.link A h w rest).2 = .error noMem ∧
          (A = noFail → 2 ^ 58 < w.size ∨ 2 ^ 58 < w.minLength)) ∨
      ((decodeAsciiLoop Bodies.real.link A h w rest).2 = .ok () ∧
        LoopOK w (decodeAsciiLoop Bodies.real.link A h w rest).1 ∧
        text (decodeAsciiLoop Bodies.real.link A h w rest).1 = text w ++ asciiOut h rest) := by
  intro rest
  induction rest with
  | nil =>
    intro w hw hr hc hb _ _
    right
    exact ⟨rfl, ⟨hw, hr, hc, hb, rfl, rfl⟩, by simp [decodeAsciiLoop, asciiOut]⟩
  | cons c rest ih =>
    intro w hw hr hc hb hroom hall
    have hc256 := hall c List.mem_cons_self
    have hrest : ∀ x ∈ rest, x < 256 := fun x hx => hall x (List.mem_cons_of_mem _ hx)
    obtain ⟨bf, hbf, hbok, hmx, _, hk, hsz, hpl, _⟩ := rw_of hw hr hb
    have hlv : LimitVal w.maxchar := by rw [hmx]; exact hbok.lim
    have hp := hw.pos
    simp only [List.length_cons] at hroom
    by_cases hlt : c < 128
    · -- :7492-7497
      obtain ⟨w', hput, hinv, ht, hmx', hsz', hro', _, hml', _, _, hpos'⟩ :=
        put_spec hw hr (s := [c]) (by simp) (by simp; omega)
          (by intro x hx; simp at hx; subst hx; have := hlv.ge; omega)
      have hcan' : Canon w' := canon_extend hw hc ht (by
        rw [hmx', maxCharOf_single, limitOf_eq c]; simp [hlt]; have := hlv.ge; omega)
      have hb' : w'.buffer ≠ none := buf_of_pos hinv (by rw [hpos']; simp; omega)
      have e : decodeAsciiLoop Bodies.real.link A h w (c :: rest) =
          decodeAsciiLoop Bodies.real.link A h w' rest := by
        simp only [decodeAsciiLoop, hlt, ↓reduceIte, hput]
      rw [e]
      rcases ih w' hinv hro' hcan' hb' (by rw [hpos', hsz']; simp; omega) hrest with
        ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
      · left; exact ⟨h1, by rw [← hsz', ← hml']; exact h2⟩
      · right
        refine ⟨h1, ⟨h2.inv, h2.ro, h2.canon, h2.buf, by rw [h2.size, hsz'],
          by rw [h2.minLength, hml']⟩, ?_⟩
        rw [h3, ht]; simp [asciiOut, hlt]
    · by_cases hig : h = "ignore"
      · -- :7523-7525
        have e : decodeAsciiLoop Bodies.real.link A h w (c :: rest) =
            decodeAsciiLoop Bodies.real.link A h w rest := by
          simp only [decodeAsciiLoop, hlt, ↓reduceIte, hig]
        rw [e]
        rcases ih w hw hr hc hb (by omega) hrest with h1 | ⟨h1, h2, h3⟩
        · left; exact h1
        · right; refine ⟨h1, h2, ?_⟩
          rw [h3]; simp [asciiOut, hlt, hig]
      · -- :7506-7521
        obtain ⟨ch, hchdef⟩ : ∃ ch, ch = (if h = "replace" then 0xfffd else c + 0xdc00) := ⟨_, rfl⟩
        have hch : 256 ≤ ch ∧ ch ≤ 0xffff := by
          rw [hchdef]; split <;> omega
        have hlch : limitOf ch = 0xffff := by
          rw [limitOf_eq]
          simp only [show ¬ ch < 128 by omega, show ¬ ch < 256 by omega, show ch < 65536 by omega,
            ↓reduceIte]
        -- the `PrepareKind(2)`
        have hpk : (prepareKindM Bodies.real.link.prepareKindInternal A w 2 = (w, .error noMem) ∧
              (A = noFail → 2 ^ 58 < w.size ∨ 2 ^ 58 < w.minLength)) ∨
            ((prepareKindM Bodies.real.link.prepareKindInternal A w 2).2 = .ok () ∧
              Inv (prepareKindM Bodies.real.link.prepareKindInternal A w 2).1 ∧
              (prepareKindM Bodies.real.link.prepareKindInternal A w 2).1.readonly = false ∧
              text (prepareKindM Bodies.real.link.prepareKindInternal A w 2).1 = text w ∧
              (prepareKindM Bodies.real.link.prepareKindInternal A w 2).1.pos = w.pos ∧
              (prepareKindM Bodies.real.link.prepareKindInternal A w 2).1.size = w.size ∧
              (prepareKindM Bodies.real.link.prepareKindInternal A w 2).1.minLength = w.minLength ∧
              (prepareKindM Bodies.real.link.prepareKindInternal A w 2).1.maxchar =
                max w.maxchar 0xffff) := by
          show (prepareKindM (prepareKindInternalB (prepareInternalB update)) A w 2 = _ ∧ _) ∨ _
          unfold prepareKindM
          split
          · rename_i hk2
            right
            have : 0xffff ≤ w.maxchar := by
              rw [hk] at hk2; unfold kindOf at hk2
              unfold LimitVal at hlv
              split at hk2
              · omega
              · omega
            exact ⟨rfl, hw, hr, rfl, rfl, rfl, rfl, by show w.maxchar = _; omega⟩
          · rw [show Bodies.real.link.prepareKindInternal A w 2 = prepareInternalB update A w 0 0xffff
              from rfl]
            rcases prep_spec A hw (length := 0) (maxchar := 0xffff) (by omega) (by decide) with
              ⟨hok, hpo⟩ | he
            · right
              have hs0 : (prepareInternalB update A w 0 0xffff).1.size = w.size := by
                rw [hpo.size, if_neg (by rw [hbf]; simp; omega)]
              refine ⟨hok, hpo.inv, hpo.ro, hpo.text, hpo.pos, hs0, hpo.minLength, ?_⟩
              have hmm : max 0xffff w.minChar = 0xffff := Nat.max_eq_left (by have := hw.minChar; omega)
              rw [hpo.wide (by rw [hs0]; omega), hmm, show limitOf 0xffff = 0xffff by decide]
            · left
              refine ⟨he, fun hA => ?_⟩
              subst hA
              by_cases h1 : 2 ^ 58 < w.size
              · exact Or.inl h1
              by_cases h2 : 2 ^ 58 < w.minLength
              · exact Or.inr h2
              exact absurd (by rw [he]) (prep_noFail hw (n := 0) (m := 0xffff) (Int.le_refl _)
                (by omega) ⟨by omega, by omega, by omega⟩)
        rcases hpk with ⟨he, hA⟩ | ⟨hok, hinv1, hr1, ht1, hpos1, hsz1, hml1, hmx1⟩
        · left
          refine ⟨?_, hA⟩
          simp only [decodeAsciiLoop, hlt, ↓reduceIte, hig, he]
        · generalize hq : prepareKindM Bodies.real.link.prepareKindInternal A w 2 = q at hok hinv1 hr1 ht1 hpos1 hsz1 hml1 hmx1
          obtain ⟨w1, r1⟩ := q
          simp only at hok hinv1 hr1 ht1 hpos1 hsz1 hml1 hmx1
          subst hok
          have hlv1 : 0xffff ≤ w1.maxchar := by rw [hmx1]; omega
          obtain ⟨w', hput, hinv, ht, hmx', hsz', hro', _, hml', _, _, hpos'⟩ :=
            put_spec hinv1 hr1 (s := [ch]) (by simp) (by simp; omega)
              (by intro x hx; simp at hx; subst hx; omega)
          have hcan' : Canon w' := canon_extend hw hc (s := [ch]) (by rw [ht, ht1])
            (by rw [hmx', hmx1, maxCharOf_single, hlch])
          have hb' : w'.buffer ≠ none := buf_of_pos hinv (by rw [hpos']; simp; omega)
          have e : decodeAsciiLoop Bodies.real.link A h w (c :: rest) =
              decodeAsciiLoop Bodies.real.link A h w' rest := by
            simp only [decodeAsciiLoop, hlt, ↓reduceIte, hig, hq, ← hchdef, hput]
          rw [e]
          rcases ih w' hinv hro' hcan' hb' (by rw [hpos', hsz', hpos1, hsz1]; simp; omega) hrest
            with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
          · left; exact ⟨h1, by rw [← hsz1, ← hsz', ← hml1, ← hml']; exact h2⟩
          · right
            refine ⟨h1, ⟨h2.inv, h2.ro, h2.canon, h2.buf, by rw [h2.size, hsz', hsz1],
              by rw [h2.minLength, hml', hml1]⟩, ?_⟩
            rw [h3, ht, ht1, hchdef]
            by_cases hrep : h = "replace" <;> simp [asciiOut, hlt, hig, hrep]

theorem asciiOut_append (h : String) (p q : Bytes) :
    asciiOut h (p ++ q) = asciiOut h p ++ asciiOut h q := by
  induction p with
  | nil => rfl
  | cons c t ih => simp only [List.cons_append, asciiOut, ih, List.append_assoc]

theorem asciiOut_ascii (h : String) {p : Bytes} (hp : ∀ c ∈ p, c < 128) : asciiOut h p = p := by
  induction p with
  | nil => rfl
  | cons c t ih =>
    simp only [asciiOut, hp c List.mem_cons_self, ↓reduceIte,
      ih (fun x hx => hp x (List.mem_cons_of_mem _ hx)), List.singleton_append]

theorem canon_kind {o : SObj} {t : Str} {m : Nat} (hc : m = limitOf (maxCharOf t) ∨ t = [])
    (h1 : (o.chars, kindOfMax o.maxv) = (⟨t, m⟩ : UWriter).finish) :
    kindOfMax o.maxv = kindOfMax (maxCharOf o.chars) := by
  have hch : o.chars = t := by
    have := congrArg Prod.fst h1; simp only at this; rw [this, finish_fst]
  have hk := congrArg Prod.snd h1
  simp only at hk
  rw [hk, hch]
  rcases hc with hc | hc
  · rw [hc, finish_kind_canon]
  · subst hc; rfl

theorem writer_branch (A : Alloc) (h : String)
    (hh : h = "replace" ∨ h = "surrogateescape" ∨ h = "ignore") (u : SObj) (rest out0 : Bytes)
    {L : Nat} (hu : ∀ c ∈ u.chars, c ≤ 127) (hlen : u.chars.length = L) (hroom : out0.length + rest.length ≤ L)
    (hL : (L : Int) ≤ 2 ^ 58) (ht : u.chars.take out0.length = out0) (hall : ∀ c ∈ rest, c < 256)
    (hu127 : u.maxv = 127 := by rfl) (huo : u.origin = .fresh := by rfl) :
    ((match decodeAsciiLoop Bodies.real.link A h
          { Bodies.real.link.initWithBuffer u with pos := (out0.length : Int) } rest with
        | (_, .error e) => (.error e : Py SObj)
        | (w, .ok ()) => (Bodies.real.link.finish A w).2) = .error noMem ∧ A ≠ noFail) ∨
    ∃ o, (match decodeAsciiLoop Bodies.real.link A h
          { Bodies.real.link.initWithBuffer u with pos := (out0.length : Int) } rest with
        | (_, .error e) => (.error e : Py SObj)
        | (w, .ok ()) => (Bodies.real.link.finish A w).2) = .ok o ∧
      o.chars = out0 ++ asciiOut h rest ∧ kindOfMax o.maxv = kindOfMax (maxCharOf o.chars) := by
  have hw0 : { Bodies.real.link.initWithBuffer u with pos := (out0.length : Int) } =
      CW.mk (some u) (kindOf u.maxv) u.maxv u.chars.length out0.length u.chars.length 0 false
        false := rfl
  rw [hw0]
  generalize hw0d : CW.mk (some u) (kindOf u.maxv) u.maxv u.chars.length out0.length
    u.chars.length 0 false false = w0
  have hpos0 : w0.pos = out0.length := by rw [← hw0d]
  have hsz0 : w0.size = L := by rw [← hw0d, hlen]
  have hml0 : w0.minLength = L := by rw [← hw0d, hlen]
  have hout0 : ∀ c ∈ out0, c ≤ 127 := by
    intro c hc; rw [← ht] at hc; exact hu c (List.mem_of_mem_take hc)
  have hinv0 : Inv w0 := by
    rw [← hw0d]
    refine ⟨by simp, by simp, by simp only; rw [ssizeMax_eq]; omega, Nat.zero_le _,
      Or.inr ⟨u, rfl, ⟨by rw [hu127]; exact Or.inl rfl, by rw [hu127]; exact hu,
        by rw [hlen, ssizeMax_eq]; omega⟩, rfl, Or.inr ⟨rfl, rfl, rfl, by simp only; omega,
        Or.inl huo⟩⟩⟩
  have hr0 : w0.readonly = false := by rw [← hw0d]
  have hb0 : w0.buffer ≠ none := by rw [← hw0d]; simp
  have htext0 : text w0 = out0 := by
    rw [← hw0d]; simp only [text]; rw [show ((out0.length : Int)).toNat = out0.length by omega, ht]
  have hc0 : Canon w0 := by
    right
    rw [htext0, ← hw0d]
    show u.maxv = _
    rw [hu127, limitOf_eq]
    have := maxCharOf_le hout0
    simp [show maxCharOf out0 < 128 by omega]
  rcases loop_spec A h hh rest w0 hinv0 hr0 hc0 hb0 (by rw [hpos0, hsz0]; omega) hall with
    ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · generalize hq : decodeAsciiLoop Bodies.real.link A h w0 rest = q at h1
    obtain ⟨w', r'⟩ := q
    simp only at h1; subst h1
    left
    refine ⟨rfl, fun hA => ?_⟩
    rcases h2 hA with h | h <;> omega
  · generalize hq : decodeAsciiLoop Bodies.real.link A h w0 rest = q at h1 h2 h3
    obtain ⟨w', r'⟩ := q
    simp only at h1 h2 h3; subst h1
    show ((finish A w').2 = .error noMem ∧ A ≠ noFail) ∨
      ∃ o, (finish A w').2 = .ok o ∧ o.chars = out0 ++ asciiOut h rest ∧
        kindOfMax o.maxv = kindOfMax (maxCharOf o.chars)
    obtain ⟨bf, _, _, _, _, _, hszf, hplf, _⟩ := rw_of h2.inv h2.ro h2.buf
    obtain ⟨_, hf⟩ := finish_spec A h2.inv
    rcases hf with hf | ⟨o, ho, ho1, _, _⟩
    · left
      refine ⟨hf, fun hA => ?_⟩
      subst hA
      exact finish_noFail h2.inv (by have := h2.size; omega) hf
    · right
      refine ⟨o, ho, ?_, ?_⟩
      · have := congrArg Prod.fst ho1; simp only at this; rw [this, finish_fst, h3, htext0]
      · rcases h2.canon with hc | hc
        · exact absurd hc h2.buf
        · exact canon_kind (Or.inl hc) ho1

theorem coreDecodeAscii_proven : CoreDecodeAscii Bodies.real.link := by
  have main : ∀ (A : Alloc) (b : Bytes) (h : String),
      (h = "replace" ∨ h = "surrogateescape" ∨ h = "ignore") → (∀ c ∈ b, c < 256) →
      (b.length : Int) ≤ 2 ^ 58 →
      (decodeAscii Bodies.real.link A b h = .error noMem ∧ A ≠ noFail) ∨
      ∃ o, decodeAscii Bodies.real.link A b h = .ok o ∧ DecOut h b (.ok o) := by
    intro A b h hh hb hl
    unfold decodeAscii
    split
    · rename_i h0
      right; refine ⟨_, rfl, ?_, ?_⟩
      · rw [List.eq_nil_of_length_eq_zero h0]; rfl
      · rfl
    split
    · rename_i h1
      obtain ⟨c, hc⟩ : ∃ c, b = [c] := by
        match b, h1.1 with
        | [c], _ => exact ⟨c, rfl⟩
      subst hc
      right; refine ⟨_, rfl, ?_, ?_⟩
      · have hc : c < 128 := h1.2
        simp [latin1Obj, asciiOut, hc]
      · simp only [latin1Obj, List.headD, maxCharOf_single, kindOfMax_limitOf]
    rename_i h0 h1
    have hL : (b.length : Int) ≤ 2 ^ 60 := by omega
    split
    · rename_i e he
      left
      have hn : e = noMem := by
        rcases pyNew_cases A (n := b.length) (m := 127) (by omega) (by decide) with
          ⟨h0', _⟩ | h2 | ⟨_, h2⟩
        · simp at h0'; exact absurd (by simp [h0']) h0
        · rw [h2] at he; cases he; rfl
        · rw [h2] at he; cases he
      subst hn
      refine ⟨rfl, fun hA => ?_⟩
      subst hA; exact pyNew_noFail hL he
    · rename_i u hu
      have hu' : u = ⟨List.replicate b.length 0, 127, .fresh⟩ := by
        rcases pyNew_cases A (n := b.length) (m := 127) (by omega) (by decide) with
          ⟨h0', _⟩ | h2 | ⟨_, h2⟩
        · simp at h0'; exact absurd (by simp [h0']) h0
        · rw [h2] at hu; cases hu
        · rw [h2] at hu; cases hu; simp [limitOf_eq]
      subst hu'
      dsimp only
      have hpre : ∀ c ∈ b.takeWhile (· < 128), c < 128 := by
        intro c hc; simpa using List.all_eq_true.1 List.all_takeWhile c hc
      have hsplit : b = b.takeWhile (· < 128) ++ b.drop (b.takeWhile (· < 128)).length := by
        obtain ⟨t, ht⟩ := List.takeWhile_prefix (fun x => decide (x < 128)) (l := b)
        calc b = b.takeWhile (· < 128) ++ t := ht.symm
          _ = b.takeWhile (· < 128) ++ (b.takeWhile (· < 128) ++ t).drop
              (b.takeWhile (· < 128)).length := by rw [List.drop_left]
          _ = _ := by rw [ht]
      have hplen : (b.takeWhile (· < 128)).length ≤ b.length := (List.takeWhile_sublist _).length_le
      have hout : asciiOut h b = b.takeWhile (· < 128) ++
          asciiOut h (b.drop (b.takeWhile (· < 128)).length) := by
        conv => lhs; rw [hsplit]
        rw [asciiOut_append, asciiOut_ascii h hpre]
      have hu'ok : ∀ c ∈ b.takeWhile (· < 128) ++ (List.replicate b.length 0).drop
          (b.takeWhile (· < 128)).length, c ≤ 127 := by
        intro c hc
        simp only [List.mem_append] at hc
        rcases hc with hc | hc
        · have := hpre c hc; omega
        · have := List.mem_of_mem_drop hc; simp at this; omega
      split
      · rename_i hall
        right; refine ⟨_, rfl, ?_, ?_⟩
        · have hd : b.drop (b.takeWhile (· < 128)).length = [] := by
            simp only [List.drop_eq_nil_iff]; omega
          show b.takeWhile (· < 128) ++ (List.replicate b.length 0).drop
            (b.takeWhile (· < 128)).length = _
          rw [List.drop_eq_nil_of_le (by simp; omega), List.append_nil, hout, hd]; simp [asciiOut]
        · show kindOfMax 127 = kindOfMax (maxCharOf (b.takeWhile (· < 128) ++
            (List.replicate b.length 0).drop (b.takeWhile (· < 128)).length))
          have := maxCharOf_le hu'ok
          unfold kindOfMax; split <;> (try split) <;> (try split) <;> first | rfl | omega
      · -- the writer, :7481-7542
        rename_i hne
        have hlen' : (b.takeWhile (· < 128) ++ (List.replicate b.length 0).drop
            (b.takeWhile (· < 128)).length).length = b.length := by simp; omega
        rcases writer_branch (L := b.length) A h hh
          ⟨b.takeWhile (· < 128) ++ (List.replicate b.length 0).drop
            (b.takeWhile (· < 128)).length, 127, .fresh⟩
          (b.drop (b.takeWhile (· < 128)).length) (b.takeWhile (· < 128)) hu'ok hlen'
          (by simp only [List.length_drop]; omega) (by simpa using hl) (by
            rw [List.take_left' (by rfl)]) (fun c hc => hb c (List.mem_of_mem_drop hc)) with
          hl1 | ⟨o, ho, h1, h2⟩
        · left; exact hl1
        · right; refine ⟨o, ho, ?_, h2⟩
          rw [h1, hout]
  refine ⟨fun A b h hh hb hl => ?_, fun b h hh hb hl => ?_⟩
  · rcases main A b h hh hb hl with ⟨he, _⟩ | ⟨o, ho, hd⟩
    · rw [he]; exact rfl
    · rw [ho]; exact hd
  · rcases main noFail b h hh hb hl with ⟨_, hA⟩ | ⟨o, ho, _⟩
    · exact absurd rfl hA
    · rw [ho]; rfl

def RealCoreDecodeAscii : Prop := CoreDecodeAscii Bodies.real.link
theorem realCoreDecodeAscii_proven : RealCoreDecodeAscii := coreDecodeAscii_proven

end PyLean.UnicodeObj.WCore
