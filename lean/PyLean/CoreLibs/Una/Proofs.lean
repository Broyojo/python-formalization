import PyLean.CoreLibs.Una.Find

/-! getname(), getcode() and what is around them. -/

namespace PyLean.CoreLibs.Una
open PyLean.CoreLibs PyLean.CoreLibs.Loop
set_option maxRecDepth 40000
variable {T : Tables} {names : List (List Nat)}

theorem ends_const {α : Type} (r : α) : Ends' (fun _ => some r) r := ⟨0, fun _ => rfl⟩
theorem ends_all {α : Type} {f : Nat → Option α} {r : α} (h : ∀ n, f n = some r) : Ends' f r := ⟨0, fun _ => h _⟩
theorem ends_map {α β : Type} {f : Nat → Option α} {g : Nat → Option β} {r : α} {q : β} (h : Ends' f r) (k : ∀ n, f n = some r → g n = some q) : Ends' g q := by
  obtain ⟨n, a⟩ := h; exact ⟨n, fun m => k _ (a m)⟩

/-! getname() -/
theorem hidden_iff (self : Self) (c : Nat) (withAll : Bool) :
    ((withAll = false ∧ (isAlias c ∨ isSeq c)) ∨ refuses self c = true) ↔ Hidden self withAll c := by
  unfold Hidden refuses
  cases self with
  | none => simp [and_comm]
  | some old =>
    simp only [Bool.or_eq_true, decide_eq_true_eq, Option.isSome_some, or_true, and_true, Option.some.injEq, exists_eq_left']
    constructor
    · rintro (h | h | h)
      · exact .inl h.2
      · exact .inl h
      · exact .inr h
    · rintro (h | h)
      · exact .inr (.inl h)
      · exact .inr (.inr h)
theorem named_small (tg : Together T names) {c : Nat} {s : List Nat} (h : Named T names c s) : c < 0x110000 := by
  rcases named_prefix h with ⟨i, _, b, _⟩ | ⟨p, a, b, _⟩
  · have := prefix_range _ _ b; omega
  · rw [b]; exact (tg.code p a).1
theorem getucname_law (tg : Together T names) (self : Self) (c buflen : Nat) (withAll : Bool) (hb : 1 ≤ buflen) : ∃ r, Ends' (fun n => getucname T self n c buflen withAll) r ∧ Tells T names self c buflen withAll r := by
  by_cases h1 : c ≥ 0x110000
  · refine ⟨(false, []), by unfold getucname; simp only [h1, if_true]; exact ends_const _, by simp, fun s n => ?_, by simp⟩
    have := named_small tg n; omega
  by_cases h2 : Hidden self withAll c
  · refine ⟨(false, []), ?_, by simp, fun _ _ n => absurd h2 n, by simp⟩
    have e : ∀ n, getucname T self n c buflen withAll = some (false, []) := by
      intro n; unfold getucname; rw [if_neg h1]
      by_cases a : withAll = false ∧ (isAlias c ∨ isSeq c)
      · rw [if_pos a]
      · rw [if_neg a, if_pos (((hidden_iff self c withAll).2 h2).resolve_left a)]
    exact ⟨0, fun _ => e _⟩
  have open' : ∀ n, getucname T self n c buflen withAll = (let prefixid := findPrefix c ranges
      if prefixid = 0 then (if buflen < 27 then some (false, []) else some (true, prefixes.getD 0 [] ++ syl 0 ((c - 0xAC00) / 588) ++ syl 1 ((c - 0xAC00) % 588 / 28) ++ syl 2 ((c - 0xAC00) % 28) ++ [0]))
      else if prefixid > 0 then
        let s := prefixes.getD prefixid.toNat [] ++ fmt04X c
        let written := if buflen = 0 then [] else s.take (buflen - 1) ++ [0]
        if s.length ≥ buflen then some (false, written) else some (true, written)
      else if T.pos2 (T.pos1 (c / 256) * 256 + c % 256) = NOTFOUND then some (false, []) else inverseDawg T.B n buflen (T.pos2 (T.pos1 (c / 256) * 256 + c % 256))) := by
    intro n
    unfold getucname
    rw [if_neg h1, if_neg fun a => h2 ((hidden_iff self c withAll).1 (.inl a)), if_neg fun a => h2 ((hidden_iff self c withAll).1 (.inr a))]
    have s1 : ∀ a, a <<< 8 = a * 256 := fun a => Nat.shiftLeft_eq a 8
    have s2 : c >>> 8 = c / 256 := Nat.shiftRight_eq_div_pow c 8
    have s3 : c &&& 255 = c % 256 := Nat.and_two_pow_sub_one_eq_mod c 8
    simp only [s1, s2, s3]; rfl
  rcases prefix_cases c with p | ⟨i, p⟩
  · -- the packed table
    have q (n : Nat) := open' n
    simp only [p, show ¬ ((-1 : Int) = 0) by decide, show ¬ ((-1 : Int) > 0) by decide, if_false] at q
    have only' : ∀ s, Named T names c s → ∃ k, k < names.length ∧ c = T.code k ∧ s = names.getD k [] := fun s h => by
      rcases named_prefix h with ⟨i, _, b, _⟩ | x
      · rw [p] at b; omega
      · exact x
    rcases tg.pos c (by omega) p with z | ⟨z1, z2⟩
    · refine ⟨(false, []), ends_all fun _ => by rw [q, if_pos z], by simp, fun s h => ?_, by simp⟩
      obtain ⟨k, k1, k2, _⟩ := only' s h
      have := (tg.code k k1).2.2; rw [← k2, z] at this
      have := tg.small; omega
    · generalize hk : T.pos2 (T.pos1 (c / 256) * 256 + c % 256) = k at *
      obtain ⟨r, a, b, d⟩ := inverse_law T.B tg.spells buflen k hb
      have nn : ¬ k = NOTFOUND := by have := tg.small; omega
      refine ⟨r, ends_map a fun n e => by rw [q, if_neg nn]; exact e, b, ?_, ?_⟩
      all_goals rw [List.getElem?_eq_getElem z1] at d; dsimp only at d
      · intro s h _ l _
        obtain ⟨k', k1, k2, k3⟩ := only' s h
        have := (tg.code k' k1).2.2; rw [← k2, hk] at this; subst this
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem k1] at k3
        have k3 : s = names[k] := k3
        rw [← k3, if_pos l] at d; exact d
      · intro t
        split at d
        · refine ⟨names[k], ?_, h2, by rw [d]⟩
          have := Named.table (T := T) z1
          rw [z2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem z1] at this; exact this
        · rw [d] at t; simp at t
  · have q (n : Nat) := open' n
    have rg := prefix_range _ _ p
    by_cases i0 : i = 0
    · subst i0
      have hc := (prefix_zero c).1 p
      simp only [p, Int.ofNat_zero, if_true, show ((0 : Nat) : Int) = 0 from rfl] at q
      have nm : Named T names c (prefixes.getD 0 [] ++ syl 0 ((c - 0xAC00) / 588) ++ syl 1 ((c - 0xAC00) % 588 / 28) ++ syl 2 ((c - 0xAC00) % 28)) := by
        have := Named.hangul (T := T) (names := names) (l := (c - 0xAC00) / 588) (v := (c - 0xAC00) % 588 / 28) (t := (c - 0xAC00) % 28) (by omega) (by omega) (by omega)
        rwa [show 0xAC00 + ((c - 0xAC00) / 588 * 21 + (c - 0xAC00) % 588 / 28) * 28 + (c - 0xAC00) % 28 = c by omega] at this
      by_cases l : buflen < 27
      · refine ⟨(false, []), ends_all fun _ => by rw [q, if_pos l], by simp, fun _ _ _ _ k => ?_, by simp⟩
        have := k hc; omega
      · have len : ∀ x y z, (prefixes.getD 0 [] ++ syl 0 x ++ syl 1 y ++ syl 2 z).length ≤ 23 := by
          intro x y z
          have bound : ∀ column, column < 3 → ∀ s ∈ syllables column, s.length ≤ (if column = 0 then 2 else if column = 1 then 3 else 2) := by decide +kernel
          have at' (column n : Nat) (h : column < 3) : (syl column n).length ≤ (if column = 0 then 2 else if column = 1 then 3 else 2) := by
            by_cases w : n < (syllables column).length
            · exact bound column h _ (syl_mem column n w)
            · unfold syl; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; exact Nat.zero_le _
          have a := at' 0 x (by decide); have b := at' 1 y (by decide); have d := at' 2 z (by decide)
          have e : (prefixes.getD 0 []).length = 16 := by decide +kernel
          simp only [List.length_append, e]; simp at a b d; omega
        refine ⟨(true, prefixes.getD 0 [] ++ syl 0 ((c - 0xAC00) / 588) ++ syl 1 ((c - 0xAC00) % 588 / 28) ++ syl 2 ((c - 0xAC00) % 28) ++ [0]), ends_all fun _ => by rw [q, if_neg l], ?_, fun s h _ _ _ => ?_, fun _ => ⟨_, nm, h2, rfl⟩⟩
        · have := len ((c - 0xAC00) / 588) ((c - 0xAC00) % 588 / 28) ((c - 0xAC00) % 28)
          rw [List.length_append]; simp only [List.length_cons, List.length_nil]; omega
        · rw [(back_law tg h).1 _ nm]
    · simp only [p, show ¬ ((i : Int) = 0) by omega, show (i : Int) > 0 by omega, if_false, if_true, show ¬ buflen = 0 by omega, Int.toNat_natCast] at q
      have nm : Named T names c (prefixes.getD i [] ++ fmt04X c) := .derived (by omega) p
      generalize prefixes.getD i [] ++ fmt04X c = s at *
      by_cases l : s.length ≥ buflen
      · refine ⟨(false, s.take (buflen - 1) ++ [0]), ends_all fun _ => by rw [q, if_pos l], by simp; omega, fun x h _ k => ?_, by simp⟩
        rw [(back_law tg nm).1 _ h] at k; omega
      · refine ⟨(true, s.take (buflen - 1) ++ [0]), ends_all fun _ => by rw [q, if_neg l], by simp; omega, fun x h _ _ _ => ?_, fun _ => ⟨s, nm, h2, ?_⟩⟩
        · rw [(back_law tg nm).1 _ h, List.take_of_length_le (by omega)]
        · rw [List.take_of_length_le (by omega)]

/-! getcode() -/
theorem finds_one (tg : Together T names) {c : Nat} {s : List Nat} (h : Named T names c s) : Finds T names s (some c) := fun d => by
  constructor
  · intro e; injection e with e; subst e; exact h
  · intro k; rw [(back_law tg h).2 d k]
theorem text_drop (name : Nat → Nat) (a n : Nat) (h : a ≤ n) : (text name n).drop a = text (fun i => name (a + i)) (n - a) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = a + m := ⟨n - a, by omega⟩
  rw [text_split, List.drop_left' (text_length _ _), Nat.add_sub_cancel_left]
theorem getcode_law (tg : Together T names) (name : Nat → Nat) (n : Nat) (e : Ends (name n)) : ∃ r, Ends' (fun f => getcode T f name n) r ∧ Finds T names (text name n) r := by
  have st (i : Nat) (h : i < 7) : same name (prefixes.getD i []) = true ↔ prefixes.getD i [] <+: text name n := by
    have pl := prefixes_plain _ (prefix_mem i h); exact same_text name n _ pl.1 e pl.2
  cases w : prefixes.findIdx? fun p => same name p with
  | none =>
    have no : ∀ i, i < 7 → ¬ prefixes.getD i [] <+: text name n := by
      intro i h k
      rw [List.findIdx?_eq_none_iff] at w
      have := w _ (prefix_mem i h); rw [(st i h).2 k] at this; simp at this
    have q : ∀ f, getcode T f name n = match lookupDawg T.B f name n with | none => none | some position => if position < 0 then some none else some (some (T.code position.toNat)) := by
      intro f; unfold getcode; rw [w]; rfl
    have l := lookup_law T.B name n tg.spells
    cases u : names.findIdx? (· == text name n) with
    | none =>
      rw [u] at l
      refine ⟨none, ends_map l fun f h => by rw [q, h]; rfl, fun c => ⟨by simp, fun h => ?_⟩⟩
      exfalso
      rcases named_prefix h with ⟨i, a, _, b⟩ | ⟨p, a, _, b⟩
      · exact no i a b
      · rw [List.findIdx?_eq_none_iff] at u
        have := u _ (name_mem a); rw [b] at this; simp at this
    | some p =>
      rw [u] at l
      rw [List.findIdx?_eq_some_iff_getElem] at u
      obtain ⟨u1, u2, _⟩ := u
      have u2 : names[p] = text name n := by simpa using u2
      have nm := Named.table (T := T) u1
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem u1] at nm
      have nm : Named T names (T.code p) names[p] := nm
      rw [u2] at nm
      exact ⟨some (T.code p), ends_map l fun f h => by rw [q, h]; dsimp only; rw [if_neg (by omega), Int.toNat_natCast], finds_one tg nm⟩
  | some i =>
    rw [List.findIdx?_eq_some_iff_getElem] at w
    obtain ⟨w1, w2, _⟩ := w
    have w1' : i < 7 := w1
    have gi : prefixes.getD i [] = prefixes[i] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem w1]; rfl
    have pre := (st i w1').1 (by rw [gi]; exact w2)
    have w : (prefixes.findIdx? fun p => same name p) = some i := by rw [List.findIdx?_eq_some_iff_getElem]; exact ⟨w1, w2, by assumption⟩
    have le : (prefixes.getD i []).length ≤ n := by have := pre.length_le; rwa [text_length] at this
    obtain ⟨y, hy⟩ := pre
    have dy : y = (text name n).drop (prefixes.getD i []).length := by rw [← hy, List.drop_left]
    rw [text_drop _ _ _ le] at dy
    -- only the characters with this prefix can have the name
    have only' : ∀ c, Named T names c (text name n) → findPrefix c ranges = i := by
      intro c h
      rcases named_prefix h with ⟨j, a, b, d⟩ | ⟨p, a, _, b⟩
      · rw [prefixes_one _ i j w1' a ⟨y, hy⟩ d]; exact b
      · exact absurd (by rw [← b]; exact ⟨y, hy⟩) (tg.plain _ (name_mem a) _ (prefix_mem i w1'))
    by_cases i0 : i = 0
    · subst i0
      have l16 : (prefixes.getD 0 []).length = 16 := by decide +kernel
      rw [l16] at le dy
      -- the three searches are those in the text
      have f0 := find_text (fun j => name (16 + j)) (n - 16) 0 (by decide) (by rw [show 16 + (n - 16) = n by omega]; exact e)
      rw [← dy] at f0
      have part (x : List Nat) (column a : Nat) (h : a ≤ x.length) : (let r := findL (x.drop a) (syllables column).length column; if r.1 = -1 then 0 else r.1.toNat) ≤ x.length - a := by
        have := findL_some (x.drop a) column
        dsimp only at this ⊢
        rcases this with z | ⟨j, _, _, z, z'⟩
        · rw [z]; simp
        · have := z'.length_le; rw [List.length_drop] at this; rw [if_neg (by omega), z]; simpa using this
      have ly : y.length = n - 16 := by rw [dy, text_length]
      let a := if (findL y 19 0).1 = -1 then 0 else (findL y 19 0).1.toNat
      have la : a ≤ n - 16 := by have := part y 0 0 (by omega); rw [List.drop_zero, Nat.sub_zero, ly] at this; exact this
      have y1 : y.drop a = text (fun j => name (16 + a + j)) (n - 16 - a) := by rw [dy, text_drop _ _ _ la]; congr 1; funext j; rw [Nat.add_assoc]
      have f1 := find_text (fun j => name (16 + a + j)) (n - 16 - a) 1 (by decide) (by rw [show 16 + a + (n - 16 - a) = n by omega]; exact e)
      rw [← y1] at f1
      let b := if (findL (y.drop a) 21 1).1 = -1 then 0 else (findL (y.drop a) 21 1).1.toNat
      have lb : b ≤ n - 16 - a := by have := part y 1 a (by omega); rw [ly] at this; exact this
      have y2 : y.drop (a + b) = text (fun j => name (16 + a + b + j)) (n - 16 - a - b) := by
        rw [dy, text_drop _ _ _ (by omega)]; congr 1
        · funext j; congr 1; omega
        · omega
      have f2 := find_text (fun j => name (16 + a + b + j)) (n - 16 - a - b) 2 (by decide) (by rw [show 16 + a + b + (n - 16 - a - b) = n by omega]; exact e)
      rw [← y2] at f2
      let d := if (findL (y.drop (a + b)) 28 2).1 = -1 then 0 else (findL (y.drop (a + b)) 28 2).1.toNat
      have sc : scan3 y = (a + b + d, (findL y 19 0).2, (findL (y.drop a) 21 1).2, (findL (y.drop (a + b)) 28 2).2) := rfl
      have q : ∀ f, getcode T f name n = if (scan3 y).2.1 ≠ -1 ∧ (scan3 y).2.2.1 ≠ -1 ∧ (scan3 y).2.2.2 ≠ -1 ∧ 16 + (scan3 y).1 = n then some (some (0xAC00 + ((scan3 y).2.1 * 21 + (scan3 y).2.2.1) * 28 + (scan3 y).2.2.2).toNat) else some none := by
        intro f
        have f0 : findSyllable (fun j => name (16 + j)) 19 0 (-1) = (a, (findL y 19 0).2) := f0
        have f1 : findSyllable (fun j => name (16 + a + j)) 21 1 (-1) = (b, (findL (y.drop a) 21 1).2) := f1
        have f2 : findSyllable (fun j => name (16 + a + b + j)) 28 2 (-1) = (d, (findL (y.drop (a + b)) 28 2).2) := f2
        unfold getcode
        rw [w]
        simp only [Option.getD_some, if_true]
        rw [f0]; dsimp only; rw [f1]; dsimp only; rw [f2, sc]; dsimp only
        simp only [show 16 + a + b + d = 16 + (a + b + d) by omega]
      by_cases z : (scan3 y).2.1 ≠ -1 ∧ (scan3 y).2.2.1 ≠ -1 ∧ (scan3 y).2.2.2 ≠ -1 ∧ 16 + (scan3 y).1 = n
      · obtain ⟨l, v, t, l1, v1, t1, x1, x2⟩ := scan_sound y z.1 z.2.1 z.2.2.1 (by omega)
        refine ⟨some (0xAC00 + (l * 21 + v) * 28 + t), ends_all fun f => ?_, ?_⟩
        · rw [q, if_pos z, x1]; dsimp only; congr 2
        · apply finds_one tg; rw [← hy, x2]
          have := Named.hangul (T := T) (names := names) l1 v1 t1; simpa only [List.append_assoc] using this
      · refine ⟨none, ends_all fun _ => by rw [q, if_neg z], fun c => ⟨by simp, fun h => ?_⟩⟩
        exfalso; apply z
        have pc := only' c h
        generalize hs : text name n = s at h
        cases h with
        | @hangul l v t l1 v1 t1 =>
          rw [hs] at hy
          simp only [List.append_assoc] at hy
          have hy := List.append_cancel_left hy
          have sa := scan_all l l1 v v1 t t1
          rw [List.append_assoc, ← hy] at sa
          rw [sa]; dsimp only; exact ⟨by omega, by omega, by omega, by omega⟩
        | derived f g => rw [pc] at g; omega
        | table p => have := (tg.code _ p).2.1; rw [pc] at this; omega
    · have q : ∀ f, getcode T f name n = match parseHex (fun j => name ((prefixes.getD i []).length + j)) ((n : Int) - (prefixes.getD i []).length) with
          | none => if findPrefix 0xFFFFFFFF ranges ≠ i then some none else some (some 0xFFFFFFFF)
          | some v => if findPrefix v ranges ≠ i then some none else some (some v) := by
        intro f; unfold getcode; rw [w]; simp only [Option.getD_some, i0, if_false, show i < prefixes.length from w1, if_true]; rfl
      rw [show (n : Int) - (prefixes.getD i []).length = ((n - (prefixes.getD i []).length : Nat) : Int) by omega] at q
      have named : ∀ c, Named T names c (text name n) ↔ findPrefix c ranges = i ∧ y = fmt04X c := by
        intro c
        constructor
        · intro h
          have pc := only' c h
          refine ⟨pc, ?_⟩
          generalize hs : text name n = s at h
          cases h with
          | hangul => rw [(prefix_zero _).2 (by omega)] at pc; omega
          | @derived _ j f g => rw [pc] at g; have := Int.ofNat.inj g; subst this; rw [hs] at hy; exact List.append_cancel_left hy
          | table p => have := (tg.code _ p).2.1; rw [pc] at this; omega
        · rintro ⟨a, b⟩; rw [← hy, b]; exact .derived (by omega) a
      have pz : findPrefix 0xFFFFFFFF ranges ≠ i := by intro h; have := prefix_range _ _ h; omega
      cases r : parseHex (fun j => name ((prefixes.getD i []).length + j)) ((n - (prefixes.getD i []).length : Nat) : Int) with
      | none =>
        refine ⟨none, ends_all fun _ => by rw [q, r]; dsimp only; rw [if_pos pz], fun c => ⟨by simp, fun h => ?_⟩⟩
        obtain ⟨a, b⟩ := (named c).1 h
        have rc := prefix_range _ _ a
        rw [(parse_code _ _ c (by omega) (by omega)).2 (by rw [← dy]; exact b)] at r; simp at r
      | some v =>
        by_cases pv : findPrefix v ranges = i
        · have rv := prefix_range _ _ pv
          have yv := (parse_code _ _ v (by omega) (by omega)).1 r
          rw [← dy] at yv
          exact ⟨some v, ends_all fun _ => by rw [q, r]; dsimp only; rw [if_neg (by simpa using pv)], finds_one tg ((named v).2 ⟨pv, yv⟩)⟩
        · refine ⟨none, ends_all fun _ => by rw [q, r]; dsimp only; rw [if_pos pv], fun c => ⟨by simp, fun h => ?_⟩⟩
          obtain ⟨a, b⟩ := (named c).1 h
          have rc := prefix_range _ _ a
          rw [(parse_code _ _ c (by omega) (by omega)).2 (by rw [← dy]; exact b)] at r
          injection r with r; rw [r] at a; exact absurd a pv

/-! The functions of the module and of the capsule -/
theorem check_law (T : Tables) (c : Nat) (withSeq : Bool) : checkAlias T c withSeq = (!(isSeq c && !withSeq), if isAlias c then T.alias (c - 0xf0000) else c) := by
  have apart : isSeq c = true → isAlias c = false := by unfold isSeq isAlias; simp; omega
  unfold checkAlias
  cases withSeq <;> cases a : isSeq c <;> cases b : isAlias c <;> simp_all
theorem capi_law (tg : Together T names) (name : Nat → Nat) (n : Nat) (withSeq : Bool) (e : Ends (name n)) : ∃ r, Ends' (fun f => capiGetcode T f name n withSeq) r ∧
    (∀ c, Named T names c (text name n) → r = (!(isSeq c && !withSeq), some (if isAlias c then T.alias (c - 0xf0000) else c))) ∧ ((∀ c, ¬ Named T names c (text name n)) → r = (false, none)) := by
  obtain ⟨r, a, b⟩ := getcode_law tg name n e
  cases r with
  | none => exact ⟨(false, none), ends_map a fun f h => by unfold capiGetcode; rw [h], fun c h => by have := (b c).2 h; simp at this, fun _ => rfl⟩
  | some d =>
    refine ⟨_, ends_map a fun f h => by unfold capiGetcode; rw [h], fun c h => ?_, fun h => absurd ((b d).1 rfl) (h d)⟩
    have := (b c).2 h; injection this with this; subst this; rw [check_law]
theorem named_bytes (ok : ∀ n ∈ names, n.length < 255 ∧ 0 ∉ n) {c : Nat} {s : List Nat} (h : Named T names c s) : s.length < 255 ∧ 0 ∉ s := by
  have syls (column i : Nat) (h : column < 3) : 0 ∉ syl column i ∧ (syl column i).length ≤ 3 := by
    have bound : ∀ column, column < 3 → ∀ s ∈ syllables column, 0 ∉ s ∧ s.length ≤ 3 := by decide +kernel
    by_cases w : i < (syllables column).length
    · exact bound column h _ (syl_mem column i w)
    · unfold syl; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; simp
  have pre : ∀ p ∈ prefixes, 0 ∉ p ∧ p.length ≤ 40 := by unfold prefixes; decide +kernel
  cases h with
  | @hangul l v t =>
    have a := syls 0 l (by decide); have b := syls 1 v (by decide); have d := syls 2 t (by decide); have e := pre _ (prefix_mem 0 (by decide))
    constructor
    · simp only [List.length_append]; omega
    · simp only [List.mem_append, not_or]; exact ⟨⟨⟨e.1, a.1⟩, b.1⟩, d.1⟩
  | @derived c i a b =>
    have rc := prefix_range _ _ b
    have e := pre _ (prefix_mem i rc.2.2)
    rw [fmt_eq c (by omega) (by omega)]
    have hx := hexd_value 8 c (by omega) (by decide)
    have l := hexd_length c (by omega) (by omega)
    constructor
    · rw [List.length_append]; omega
    · rw [List.mem_append, not_or]; refine ⟨e.1, fun h => ?_⟩
      have := hx.2.1 0 h; unfold Hex at this; omega
  | @table p a => exact ok _ (name_mem a)
theorem cstring_zero (s : List Nat) (h : 0 ∉ s) : cstring (s ++ [0]) = s := by
  unfold cstring
  induction s with
  | nil => rfl
  | cons c s ih =>
    simp only [List.mem_cons, not_or] at h
    rw [List.cons_append, List.takeWhile_cons, if_pos (by simpa using Ne.symm h.1), ih h.2]
theorem name_law (tg : Together T names) (self : Self) (chr : Int) (hasDefault : Bool) (ok : ∀ n ∈ names, n.length < 255 ∧ 0 ∉ n) : ∃ r, Ends' (fun n => name T self n chr hasDefault) r ∧
    (∀ s, Named T names (chr % 2 ^ 32).toNat s → ¬ Hidden self false (chr % 2 ^ 32).toNat → r = .bytes s) ∧
    ((∀ s, Named T names (chr % 2 ^ 32).toNat s → Hidden self false (chr % 2 ^ 32).toNat) → r = if hasDefault then .default else .valueError "no such name") := by
  obtain ⟨⟨b, w⟩, a, _, t1, t2⟩ := getucname_law tg self (chr % 2 ^ 32).toNat 256 false (by decide)
  cases b with
  | false =>
    refine ⟨_, ends_map a fun n h => by unfold name; rw [show Ucd.ucs4 chr = (chr % 2 ^ 32).toNat from rfl, h], fun s h k => ?_, fun _ => rfl⟩
    have := t1 s h k (by have := (named_bytes ok h).1; omega) (by omega); simp at this
  | true =>
    obtain ⟨s, s1, s2, s3⟩ := t2 rfl
    have s3 : w = s ++ [0] := s3
    refine ⟨.bytes s, ends_map a fun n h => by unfold name; rw [show Ucd.ucs4 chr = (chr % 2 ^ 32).toNat from rfl, h]; dsimp only; rw [s3, cstring_zero s (named_bytes ok s1).2], fun x h _ => ?_, fun h => absurd (h s s1) s2⟩
    rw [(back_law tg s1).1 x h]
theorem lookup_text (s : List Nat) : text (fun i => s.getD i 0) s.length = s.map up := by
  apply List.ext_getElem (by simp [text])
  intro i h1 h2
  have h : i < s.length := by simpa using h2
  simp [text, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
theorem look_out (T : Tables) (self : Self) (n : Nat) (s : List Nat) (d : Nat) (l : ¬ s.length > 256) (h : getcode T n (fun i => s.getD i 0) s.length = some (some d)) :
    lookup T self n s = some (if self.isSome ∧ (isAlias d ∨ isSeq d) then .keyError "undefined character name '%s'" (cstring s) else if isSeq d then .chars (T.seqs (d - 0xf0200)) else if isAlias d then .chars [T.alias (d - 0xf0000)] else .chars [d]) := by
  unfold lookup; rw [if_neg l, h]; dsimp only
  split
  · rfl
  · split
    · rfl
    · split <;> rfl
theorem lookup_all (tg : Together T names) (self : Self) (s : List Nat) (hs : s.length ≤ 256) : ∃ r, Ends' (fun n => lookup T self n s) r ∧
    (∀ c, Named T names c (s.map up) → r = if isSeq c then (if self.isSome then .keyError "undefined character name '%s'" (s.takeWhile (· ≠ 0)) else .chars (T.seqs (c - 0xf0200)))
      else if isAlias c then (if self.isSome then .keyError "undefined character name '%s'" (s.takeWhile (· ≠ 0)) else .chars [T.alias (c - 0xf0000)]) else .chars [c]) ∧
    ((∀ c, ¬ Named T names c (s.map up)) → r = .keyError "undefined character name '%s'" (s.takeWhile (· ≠ 0))) := by
  obtain ⟨r, a, b⟩ := getcode_law tg (fun i => s.getD i 0) s.length (.inl (by simp))
  rw [lookup_text] at b
  have l : ¬ s.length > 256 := by omega
  cases r with
  | none => exact ⟨_, ends_map a fun n h => by unfold lookup; rw [if_neg l, h]; rfl, fun c h => by have := (b c).2 h; simp at this, fun _ => rfl⟩
  | some d =>
    refine ⟨if self.isSome ∧ (isAlias d ∨ isSeq d) then .keyError "undefined character name '%s'" (cstring s) else if isSeq d then .chars (T.seqs (d - 0xf0200)) else if isAlias d then .chars [T.alias (d - 0xf0000)] else .chars [d], ends_map a fun n h => look_out T self n s d l h, ?_, fun h => absurd ((b d).1 rfl) (h d)⟩
    intro c h
    have := (b c).2 h; injection this with this; subst this
    have apart : isSeq d = true → isAlias d = false := by unfold isSeq isAlias; simp; omega
    unfold cstring
    cases self.isSome <;> cases a : isSeq d <;> cases b : isAlias d <;> simp_all
theorem law : Law fns where
  findPrefix c i := prefix_law c i ranges ranges_order
  varint B i n j h := varint_law B h
  matchEdge B name namelen s label pos a b d := match_law B name namelen s label pos a b d
  decodeNode B i n j h := node_law B h
  isFinal B i n j h := final_law B h
  descendants B i n j h := count_law B h
  noEdge B prev i j h := no_edge B h
  decodeEdge B isFirst prev i n j s lo a b d := edge_law B a b d
  lookupDawg B names name namelen h := lookup_law B name namelen h
  inverseDawg B names buflen pos h k := inverse_law B h buflen pos k
  findSyllable str column pos := syllable_law str column pos
  parseHex name n v := parse_law name n v
  parseNone name n h := by show parseHex name n = none; unfold parseHex; rw [if_pos (by omega)]
  getucname T names self c buflen withAll tg h := getucname_law tg self c buflen withAll h
  capiGetucname T names c buflen withAll tg h := getucname_law tg none c buflen withAll h
  getcode T names name n tg e := getcode_law tg name n e
  checkAlias := check_law
  capiGetcode T names name n withSeq tg e := capi_law tg name n withSeq e
  name T names self chr hasDefault tg ok := name_law tg self chr hasDefault ok
  lookupLong T self s n h := by show lookup T self n s = _; unfold lookup; rw [if_pos h]
  lookup T names self s tg h := lookup_all tg self s h
  back T names c s tg h := back_law tg h

end PyLean.CoreLibs.Una
