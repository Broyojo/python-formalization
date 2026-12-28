import PyLean.TextLibs.EmailFoldMime
import PyLean.TextLibs.EmailParams
import PyLean.TextLibs.Em.FoldText

/-! The lines that `_fold_mime_parameters` (Lib/email/_header_value_parser.py:3143-3216) writes, said by what they hold: every parameter once, whole or in sections whose parts are its value -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Email.Fr

open PyLean.UnicodeObj PyLean.TextLibs.Email

/-- The texts `name*0*=...`, `name*1*=...` of the sections k, k+1, ... of a value cut into the pieces ws, each written by `urllib.parse.quote`; `extra` (the charset and two apostrophes) only in the first -/
def SecTxt (name : Str) (esc : Bool) : Nat → Str → List Str → List Str → Prop
  | _, _, [], [] => True
  | k, extra, w :: ws, t :: ts => w ≠ [] ∧ (∃ e, pctQuote esc w = .ok e ∧ t = name ++ S "*" ++ natStr k ++ S "*=" ++ extra ++ e) ∧ SecTxt name esc (k + 1) [] ws ts
  | _, _, _, _ => False
/-- The texts of one parameter: `name="value"`, or `name*=charset''value` if the value cannot be encoded; or, if that is too long for a line, sections, whose pieces put together are the value -/
def ParTxt (enc : Str) (ml : Nat) (p : Str × Str) (ts : List Str) : Prop := ∃ t, TstrOf enc p.1 p.2 t ∧
  ((ts = [t] ∧ t.length + 2 ≤ ml) ∨ (ml < t.length + 2 ∧ ∃ ws, ws.flatten = p.2 ∧ SecTxt p.1 (mpEsc enc p.2) 0 (mpCharset enc p.2 ++ S "''") ws ts))
/-- The texts, each with a blank in front, and semicolons between them -/
def glue : List Str → Str
  | [] => []
  | [t] => 32 :: t
  | t :: r => 32 :: t ++ 59 :: glue r
/-- There is room for the sections: for the name, a section number, the charset and one character -/
def ParRoom (enc : Str) (ml : Nat) (p : Str × Str) : Prop :=
  (∀ k ≤ p.2.length, p.1.length + (natStr k).length + 31 ≤ 78 ∧ p.1.length + (natStr k).length + 31 ≤ ml) ∧ p.2.any (badC (p.2.any isSurr)) = false
/-- Not a blank and not a semicolon at the end -/
def Tight (t : Str) : Prop := ∃ m c, t = m ++ [c] ∧ isSpace c = false ∧ c ≠ 59
def okq (c : Nat) : Bool := decide (33 ≤ c) && decide (c < 127) && c != 59
theorem okq_sp {c : Nat} (h : okq c = true) : isSpace c = false ∧ c ≠ 59 := by
  unfold okq at h; simp at h
  refine ⟨?_, h.2⟩
  have : ∀ c < 127, 33 ≤ c → isSpace c = false := by decide
  exact this c h.1.2 h.1.1
theorem tight_add (x : Str) {c : Nat} (hc : okq c = true) (y : Str) (hy : ∀ c ∈ y, okq c = true) : Tight (x ++ [c] ++ y) := by
  rcases List.eq_nil_or_concat y with rfl | ⟨m, d, rfl⟩
  · exact ⟨x, c, by simp, okq_sp hc⟩
  · exact ⟨x ++ [c] ++ m, d, by simp, okq_sp (hy d (by simp))⟩
theorem pct_okq : ∀ b < 256, ((pctByte b).all okq) = true := bytes_all _ (by decide +kernel)
theorem hexU_ok (b : Nat) (h : b < 16) : okq (hexU b) = true := by revert b; decide
theorem go_lt (esc : Bool) (s : Str) : ∀ (f i : Nat) (cs : Str) (bs : List Nat), encodeUtf8.go esc s f i cs = .ok bs → (∀ c ∈ cs, c < 0x110000) → ∀ b ∈ bs, b < 256
  | 0, _, _, _, h, _ => by simp [encodeUtf8.go, throw, throwThe, MonadExceptOf.throw] at h
  | f + 1, i, [], bs, h, _ => by simp [encodeUtf8.go, pure, Except.pure] at h; subst h; simp
  | f + 1, i, c :: cs, bs, h, hc => by
    unfold encodeUtf8.go at h
    split at h
    · dsimp only at h
      split at h
      · split at h
        · simp [throw, throwThe, MonadExceptOf.throw] at h
        · cases e : encodeUtf8.go esc s f (i + ((c :: cs).takeWhile isSurr).length) ((c :: cs).drop ((c :: cs).takeWhile isSurr).length) with
          | error x => rw [e] at h; simp [bind, Except.bind] at h
          | ok r =>
            rw [e] at h; simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
            subst h; intro b hb
            rcases List.mem_append.mp hb with hb | hb
            · obtain ⟨y, _, rfl⟩ := List.mem_map.mp hb; exact Nat.mod_lt _ (by decide)
            · exact go_lt esc s f _ _ _ e (fun y hy => hc y (List.mem_of_mem_drop hy)) b hb
      · simp [throw, throwThe, MonadExceptOf.throw] at h
    · cases e : encodeUtf8.go esc s f (i + 1) cs with
      | error x => rw [e] at h; simp [bind, Except.bind] at h
      | ok r =>
        rw [e] at h; simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
        subst h; intro b hb
        rcases List.mem_append.mp hb with hb | hb
        · exact utf8Of_lt c (hc c (.head _)) b hb
        · exact go_lt esc s f _ _ _ e (fun y hy => hc y (.tail _ hy)) b hb
theorem quote_ok {esc : Bool} {w e : Str} (hf : ∀ c ∈ w, c < 0x110000) (h : pctQuote esc w = .ok e) : ∀ c ∈ e, okq c = true := by
  unfold pctQuote at h
  split at h
  · simp [pure, Except.pure] at h; subst h; simp
  · cases g : encodeUtf8 esc w with
    | error x => rw [g] at h; simp [bind, Except.bind] at h
    | ok bs =>
      rw [g] at h; simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
      subst h; intro c hc
      obtain ⟨b, hb, hc⟩ := List.mem_flatMap.mp hc
      exact List.all_eq_true.mp (pct_okq b (go_lt esc w _ _ _ _ g hf b hb)) c hc
theorem semi_tight {l : Str} (h : Tight l) : semi l = l ++ [59] := by
  obtain ⟨m, c, rfl, s, n⟩ := h
  unfold semi rstrip; simp [s, n]
theorem mpCs_ok (enc v : Str) (he : enc = S "us-ascii" ∨ enc = S "utf-8") : (∀ c ∈ mpCharset enc v ++ S "''", okq c = true) ∧ (mpCharset enc v ++ S "''").length ≤ 14 := by
  unfold mpCharset mpCs
  rcases he with rfl | rfl <;> split <;> (try split) <;> decide
theorem tstr_tight {enc n v t : Str} (hf : ∀ c ∈ v, c < 0x110000) (h : TstrOf enc n v t) : Tight t := by
  unfold TstrOf at h
  split at h
  · subst h; exact ⟨n ++ [61] ++ ([34] ++ makeQuotedPairs v), 34, by simp [quoteString], by decide, by decide⟩
  · obtain ⟨q, hq, rfl⟩ := h
    have : n ++ S "*=" ++ mpCs v ++ S "''" ++ q = (n ++ [42]) ++ [61] ++ (mpCs v ++ S "''" ++ q) := by simp [S]
    rw [this]
    refine tight_add _ (by decide) _ fun c hc => ?_
    rcases List.mem_append.mp hc with hc | hc
    · have a : ∀ x, (x = S "unknown-8bit" ∨ x = S "utf-8") → ∀ c ∈ x ++ S "''", okq c = true := by rintro x (rfl | rfl) <;> decide
      exact a (mpCs v) (by unfold mpCs; split <;> simp) c hc
    · exact quote_ok hf hq c hc
theorem glue_cons (t : Str) (r : List Str) (h : r ≠ []) : glue (t :: r) = 32 :: t ++ 59 :: glue r := by cases r <;> simp_all [glue]
theorem glue_app : ∀ (a b : List Str), a ≠ [] → b ≠ [] → glue (a ++ b) = glue a ++ 59 :: glue b
  | [], _, h, _ => absurd rfl h
  | [t], b, _, h => by rw [List.singleton_append, glue_cons t b h]; simp [glue]
  | t :: u :: r, b, _, h => by
    rw [List.cons_append, glue_cons t _ (by simp), glue_cons t _ (by simp), glue_app (u :: r) b (by simp) h]; simp

/-- What the sections give: lines that hold the texts of the pieces -/
theorem secs_txt (name : Str) (esc : Bool) (ml : Nat) (h78 : 0 < ml) : ∀ (out : List Str) (k : Nat) (extra value : Str) (m' : Nat), value ≠ [] → (∀ c ∈ value, c < 0x110000) → (∀ c ∈ extra, okq c = true) → extra.length ≤ 14 →
    (∀ j < k + value.length, name.length + (natStr j).length + 31 ≤ ml) → value.any (badC esc) = false → Secs name esc ml k extra value out m' →
    m' = ml ∧ ∃ ws ts, ws.flatten = value ∧ SecTxt name esc k extra ws ts ∧ ts ≠ [] ∧ out.flatten = glue ts ∧ (∀ l ∈ out, l.length ≤ ml ∧ headIs isWsp l = true) ∧ ∃ I l, out = I ++ [l] ∧ Tight l ∧ l.length + 1 ≤ ml
  | [], k, extra, value, m', hv, _, _, _, _, _, h => by
    cases value with
    | nil => exact absurd rfl hv
    | cons a v => exact h.elim
  | l :: out, k, extra, value, m', hv, hf, hx, hxl, room, hb, h => by
    cases value with
    | nil => exact absurd rfl hv
    | cons a v =>
      have r0 := room k (by simp)
      unfold Secs at h
      dsimp only at h
      rw [if_neg (by omega)] at h
      obtain ⟨c2, w, e, ⟨pw, wl, qe, el, mx⟩, hl, rest⟩ := h
      have hwf : ∀ c ∈ w, c < 0x110000 := fun c hc => hf c (by rw [pw] at hc; exact List.mem_of_mem_take hc)
      have wne : w ≠ [] := by
        rintro rfl
        obtain ⟨e', h1, h2⟩ := mx 1 (by simp) (by omega) (by simp)
        obtain ⟨q, g1, g2⟩ := pctQuote_okb esc ((a :: v).take 1) (by simp at hb ⊢; exact hb.1)
        rw [g1] at h1; cases h1
        simp at g2; omega
      have wp := List.length_pos_iff.mpr wne
      have ql := quote_ok hwf qe
      have form : S " " ++ name ++ S "*" ++ natStr k ++ S "*=" ++ extra ++ e = (32 :: name ++ S "*" ++ natStr k ++ [42]) ++ [61] ++ (extra ++ e) := by simp [S]
      have ti : Tight (S " " ++ name ++ S "*" ++ natStr k ++ S "*=" ++ extra ++ e) := by
        rw [form]; exact tight_add _ (by decide) _ fun c hc => by
          rcases List.mem_append.mp hc with hc | hc
          · exact hx c hc
          · exact ql c hc
      have len : (S " " ++ name ++ S "*" ++ natStr k ++ S "*=" ++ extra ++ e).length + 1 ≤ ml := by
        simp only [List.length_append, show (S " ").length = 1 from by decide, show (S "*").length = 1 from by decide, show (S "*=").length = 2 from by decide]; omega
      by_cases dn : (a :: v).drop w.length = []
      · rw [if_pos dn, List.append_nil] at hl
        rw [dn] at rest
        have rr : out = [] ∧ m' = ml := by cases out <;> (unfold Secs at rest; exact rest)
        obtain ⟨rfl, rfl⟩ := rr
        have wv : w = a :: v := by
          have := List.take_append_drop w.length (a :: v); rw [dn, List.append_nil] at this; rw [← this]; exact pw
        subst hl
        exact ⟨rfl, [w], [name ++ S "*" ++ natStr k ++ S "*=" ++ extra ++ e], by simpa using wv, ⟨wne, ⟨e, qe, rfl⟩, trivial⟩, by simp, by simp [glue, S], by
          intro l hl; rw [List.mem_singleton.mp hl]; exact ⟨by omega, by simp [S, headIs, isWsp]⟩, [], _, by simp, ti, len⟩
      · rw [if_neg dn] at hl
        have dl : ((a :: v).drop w.length).length + w.length ≤ (a :: v).length := by
          have := List.length_pos_iff.mpr dn
          simp only [List.length_drop] at *; omega
        obtain ⟨m, ws, ts, g1, g2, g3, g4, g5, I, l', g6, g7, g8⟩ := secs_txt name esc ml h78 out (k + 1) [] ((a :: v).drop w.length) m' dn (fun c hc => hf c (List.mem_of_mem_drop hc)) (by simp) (by simp) (fun j hj => room j (by omega)) (by
          rw [List.any_eq_false] at hb ⊢; exact fun c hc => hb c (List.mem_of_mem_drop hc)) rest
        subst hl
        refine ⟨m, w :: ws, (name ++ S "*" ++ natStr k ++ S "*=" ++ extra ++ e) :: ts, ?_, ⟨wne, ⟨e, qe, rfl⟩, g2⟩, by simp, ?_, ?_, (S " " ++ name ++ S "*" ++ natStr k ++ S "*=" ++ extra ++ e ++ [59]) :: I, l', by rw [g6]; simp, g7, g8⟩
        · rw [List.flatten_cons, g1]; conv => lhs; arg 1; rw [pw]
          exact List.take_append_drop _ _
        · rw [glue_cons _ _ g3, List.flatten_cons, g4]; simp [S]
        · intro l hl
          rcases List.mem_cons.mp hl with rfl | hl
          · exact ⟨by simp only [List.length_append, List.length_singleton] at len ⊢; omega, by simp [S, headIs, isWsp]⟩
          · exact g5 l hl

/-- R holds for the members of the two lists, one by one -/
def AllOf {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | [], [] => True
  | a :: as, b :: bs => R a b ∧ AllOf R as bs
  | _, _ => False
def TailB (L : List Str) : Prop := ∀ x ∈ L.tail, headIs isWsp x = true
theorem tailB_more {I M : List Str} {l l' : Str} (h : TailB (I ++ [l])) (hl : headIs isWsp l = true → headIs isWsp l' = true) (hM : ∀ x ∈ M, headIs isWsp x = true) : TailB (I ++ [l'] ++ M) := by
  cases I with
  | nil => simpa [TailB] using hM
  | cons i r =>
    intro x hx
    simp only [List.cons_append, List.tail_cons, List.mem_append, List.mem_singleton] at hx
    rcases hx with (hx | rfl) | hx
    · exact h x (by simp [hx])
    · exact hl (h l (by simp))
    · exact hM x hx
theorem semi_pre (l : Str) : ∃ x, semi l = l ++ x := by
  unfold semi; split
  · exact ⟨[], by simp⟩
  · exact ⟨_, rfl⟩
theorem semi_ne (l : Str) : 0 < (semi l).length := by
  unfold semi; split
  · next h => cases l with
    | nil => simp [rstrip] at h
    | cons _ _ => simp
  · simp
theorem tstr_ex {enc n v : Str} (h : v.any (badC (v.any isSurr)) = false) : ∃ t, TstrOf enc n v t := by
  unfold TstrOf; split
  · exact ⟨_, rfl⟩
  · obtain ⟨q, h, _⟩ := pctQuote_okb _ v h; exact ⟨_, q, h, rfl⟩
theorem tstr_one {enc n v t t' : Str} (h : TstrOf enc n v t) (h' : TstrOf enc n v t') : t = t' := by
  have := (mpTstr_ok _ _ _ _ h).symm.trans (mpTstr_ok _ _ _ _ h'); cases this; rfl
theorem glue_le : ∀ t (ts : List Str), t.length + 1 ≤ (glue (t :: ts)).length
  | t, [] => by simp [glue]
  | t, _ :: _ => by simp only [glue, List.length_append, List.length_cons]; omega
theorem partxt_ne {enc : Str} {ml : Nat} {p : Str × Str} {ts : List Str} (r : ParRoom enc ml p) (h : ParTxt enc ml p ts) : ts ≠ [] := by
  rintro rfl
  obtain ⟨t, ht, ⟨h, _⟩ | ⟨h1, ws, h2, h3⟩⟩ := h
  · simp at h
  · cases ws with
    | cons _ _ => exact h3.elim
    | nil =>
      simp only [List.flatten_nil] at h2
      have r0 := (r.1 0 (by omega)).2
      have : encodable enc [] = true := by unfold encodable; split <;> rfl
      unfold TstrOf at ht; rw [← h2, if_pos this] at ht
      rw [ht] at h1; simp [quoteString, makeQuotedPairs] at h1; omega
/-- What `_fold_mime_parameters` leaves, the last line of the lines at the start being l: every parameter once, in order, each text behind a blank and with a semicolon in between; no line over the limit; every new line starts with a blank; and one line if there is room for all -/
def ParOut (enc : Str) (ml : Nat) (ps : List (Str × Str)) (I : List Str) (l : Str) (out : List Str) : Prop :=
  (∃ tss, AllOf (ParTxt enc ml) ps tss ∧ out.flatten = (I ++ [semi l]).flatten ++ glue tss.flatten) ∧ (∀ x ∈ out, x.length ≤ ml) ∧ TailB out ∧
  ∀ ts, AllOf (fun p t => TstrOf enc p.1 p.2 t) ps ts → (semi l ++ glue ts).length < ml → out = I ++ [semi l ++ glue ts]
theorem par_loop (cfg : Cfg) (part : Tok) (fuel ml : Nat) (enc : Str) (he : enc = S "us-ascii" ∨ enc = S "utf-8") : ∀ (ps : List (Str × Str)) (I : List Str) (l : Str), ps ≠ [] →
    (∀ p ∈ ps, ParRoom enc ml p ∧ (∀ c ∈ p.2, c < 0x110000) ∧ p.2.length < fuel) → (∀ x ∈ I ++ [semi l], x.length ≤ ml) → TailB (I ++ [l]) →
    ∃ out, foldMimeParams (withParams cfg ps none) fuel part (I ++ [l]) ml enc = .ok out ∧ ParOut enc ml ps I l out
  | [], _, _, h, _, _, _ => absurd rfl h
  | (n, v) :: ps, I, l, _, hp, hl, hT => by
    obtain ⟨⟨room, nb⟩, hf, hfu⟩ := hp _ (.head _)
    simp only at room nb hf hfu
    obtain ⟨t, ht⟩ := tstr_ex (enc := enc) (n := n) nb
    have r0 := room 0 (by omega)
    have tt := tstr_tight hf ht
    obtain ⟨sx, se⟩ := semi_pre l
    have hsemi : headIs isWsp l = true → headIs isWsp (semi l) = true := fun h => by rw [se]; exact head_add h _
    have sl := semi_ne l
    obtain ⟨M1, M2, _, M4, _⟩ := mimeParamsSpec_proven
    -- what is left to do when one parameter is written
    have next : ∀ (I' : List Str) (l' : Str) (ts : List Str), Tight l' → l'.length + 1 ≤ ml → (∀ x ∈ I', x.length ≤ ml) → TailB (I' ++ [l']) → ts ≠ [] → ParTxt enc ml (n, v) ts → (I' ++ [l']).flatten = (I ++ [semi l]).flatten ++ glue ts →
        ((semi l).length + t.length + 1 < ml → I' = I ∧ l' = semi l ++ [32] ++ t) → (¬ (semi l).length + t.length + 1 < ml → ml ≤ (semi l).length + t.length + 1) →
        ∃ out, foldMimeParams (withParams cfg ps none) fuel part (I' ++ [l']) ml enc = .ok out ∧ ParOut enc ml ((n, v) :: ps) I l out := by
      intro I' l' ts tl ll hI hTT tne pt fl one _
      have sm := semi_tight tl
      by_cases ep : ps = []
      · subst ep
        refine ⟨_, (M1 cfg fuel part (I' ++ [l']) ml enc).1, ⟨[ts], ⟨pt, trivial⟩, by simpa using fl⟩, fun x hx => ?_, hTT, fun tz hz hlen => ?_⟩
        · rcases List.mem_append.mp hx with hx | hx
          · exact hI x hx
          · rw [List.mem_singleton.mp hx]; omega
        · match tz, hz with
          | [t'], hz =>
            have := tstr_one ht hz.1; subst this
            simp only [glue, List.length_append, List.length_cons] at hlen
            obtain ⟨rfl, rfl⟩ := one (by omega)
            simp [glue]
      · obtain ⟨out, g, ⟨tss, a1, a2⟩, a3, a4, a5⟩ := par_loop cfg part fuel ml enc he ps I' l' ep (fun p h => hp p (.tail _ h)) (fun x hx => by
          rcases List.mem_append.mp hx with hx | hx
          · exact hI x hx
          · rw [List.mem_singleton.mp hx, sm]; simpa using ll) hTT
        have nn : tss.flatten ≠ [] := by
          match ps, tss, ep, a1, hp with
          | p :: ps, ts' :: tss, _, a1, hp =>
            have := partxt_ne (hp p (.tail _ (.head _))).1 a1.1
            simp [this]
        refine ⟨out, g, ⟨ts :: tss, ⟨pt, a1⟩, ?_⟩, a3, a4, fun tz hz hlen => ?_⟩
        · rw [a2, sm, List.flatten_cons, glue_app _ _ tne nn]
          have : (I' ++ [l' ++ [59]]).flatten = (I' ++ [l']).flatten ++ [59] := by simp
          rw [this, fl]; simp
        · match tz, hz with
          | t' :: tz, hz =>
            have := tstr_one ht hz.1; subst this
            have zn : tz ≠ [] := by
              rintro rfl
              cases ps with
              | nil => exact ep rfl
              | cons _ _ => exact hz.2.elim
            rw [glue_cons _ _ zn] at hlen ⊢
            obtain ⟨rfl, rfl⟩ := one (by simp only [List.length_append, List.length_cons] at hlen; omega)
            have := a5 tz hz.2 (by rw [sm]; simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega)
            rw [this, sm]; simp
    obtain ⟨b1, b2, _⟩ := M2 cfg fuel part (I ++ [l]) ml enc n v t ps none (by simp) ht
    have b4 := M4 cfg fuel part (I ++ [l]) ml enc n v t ps none (by simp) ht
    simp only [last_app, drop_app] at b1 b2 b4
    obtain ⟨tm, tc, te, ts1, ts2⟩ := tt
    by_cases f1 : (semi l).length + t.length + 1 < ml
    · rw [b1 f1]
      exact next I (semi l ++ [32] ++ t) [t] ⟨semi l ++ [32] ++ tm, tc, by rw [te]; simp, ts1, ts2⟩ (by simp; omega) (fun x hx => hl x (List.mem_append_left _ hx)) (by
        have := tailB_more (M := []) (l' := semi l ++ [32] ++ t) hT (fun h => head_add (head_add (hsemi h) _) _) (by simp); simpa using this) (by simp) ⟨t, ht, .inl ⟨rfl, by omega⟩⟩ (by simp [glue]) (fun _ => ⟨rfl, rfl⟩) (by omega)
    · by_cases f2 : t.length + 2 ≤ ml
      · rw [b2 (by omega) f2]
        have := next (I ++ [semi l]) ([32] ++ t) [t] ⟨[32] ++ tm, tc, by rw [te]; simp, ts1, ts2⟩ (by simp; omega) hl (tailB_more (M := [[32] ++ t]) hT hsemi (by simp [headIs, isWsp])) (by simp) ⟨t, ht, .inl ⟨rfl, f2⟩⟩ (by simp [glue]) (fun h => absurd h f1) (by omega)
        simpa using this
      · have mc := mpCs_ok enc v he
        have sr : SecRoom n (mpCharset enc v ++ S "''") ml v.length := fun k hk => by
          have := room k hk; have := mc.2; unfold secChrome
          constructor
          · split <;> omega
          · right; split <;> omega
        obtain ⟨secs, m', sc, e⟩ := b4 (by omega) (by omega) hfu sr
        rw [e]
        have vne : v ≠ [] := by
          rintro rfl
          have : encodable enc [] = true := by unfold encodable; split <;> rfl
          unfold TstrOf at ht; rw [if_pos this] at ht
          rw [ht] at f2; simp [quoteString, makeQuotedPairs] at f2; omega
        obtain ⟨mq, ws, ts, g1, g2, g3, g4, g5, J, l', g6, g7, g8⟩ := secs_txt n (mpEsc enc v) ml (by omega) secs 0 _ v m' vne hf mc.1 mc.2 (fun j hj => (room j (by omega)).2) (noBad_of_tstr ht) sc
        rw [mq]
        subst g6
        have := next (I ++ [semi l] ++ J) l' ts g7 g8 (fun x hx => by
            rcases List.mem_append.mp hx with hx | hx
            · exact hl x hx
            · exact (g5 x (List.mem_append_left _ hx)).1) (by
          have := tailB_more (M := J ++ [l']) hT hsemi (fun x hx => (g5 x hx).2); simpa using this) g3 ⟨t, ht, .inr ⟨by omega, ws, g1, g2⟩⟩ (by rw [← g4]; simp) (fun h => absurd h f1) (by omega)
        simpa using this
end PyLean.TextLibs.Email.Fr
