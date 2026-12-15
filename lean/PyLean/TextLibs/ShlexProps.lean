import PyLean.TextLibs.ShlexObj

/-! Properties of `shlex`. The round trip walks the state machine over what `quote` writes. -/

namespace PyLean.TextLibs.Shlex

open PyLean

set_option linter.unusedSimpArgs false

attribute [local simp] disp dbg Dbg.ofInt

/-- The lexer of `split(s)`, with `wordchars` left free: the walk does not depend on it. -/
def scOf (W : List Nat) : Cfg :=
  { posix := true, commenters := [], wordchars := W, whitespace := [32, 9, 13, 10], whitespaceSplit := true,
    quotes := [39, 34], escape := [92], escapedquotes := [34], punct := [] }


/-- A lexer in a plain state. -/
def M (d : List Nat) (st : Option Nat) (t : List Nat) (n : Nat) : Lx :=
  { src := { data := d }, state := st, token := t, lineno := n }

def nl (c n : Nat) : Nat := if c == 10 then n + 1 else n

section
variable (W : List Nat) (f : Nat) (q : Bool) (e : Nat) (d t : List Nat) (n : Nat)

theorem rt_read (c : Nat) (st : Option Nat) : readToken (scOf W) (f + 1) q e (M (c :: d) st t n) =
    step (scOf W) (readToken (scOf W) f) q e (M d st t n) (some c) := by
  simp only [readToken, scOf, List.isEmpty_nil, Bool.not_true, Bool.false_and, Bool.false_eq_true, if_false]
  rfl

theorem rt_eof (st : Option Nat) : readToken (scOf W) (f + 1) q e (M [] st t n) =
    step (scOf W) (readToken (scOf W) f) q e (M [] st t n) none := by
  simp only [readToken, scOf, List.isEmpty_nil, Bool.not_true, Bool.false_and, Bool.false_eq_true, if_false]
  rfl

theorem safe_plain (c : Nat) (h : safeChar c = true) :
    c ≠ 32 ∧ c ≠ 9 ∧ c ≠ 13 ∧ c ≠ 10 ∧ c ≠ 39 ∧ c ≠ 34 ∧ c ≠ 92 := by
  simp only [safeChar, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  omega

theorem word_step (c : Nat) (h : safeChar c = true) :
    readToken (scOf W) (f + 1) q e (M (c :: d) (some 97) t n) =
      readToken (scOf W) f q e (M d (some 97) (t ++ [c]) n) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := safe_plain c h
  rw [rt_read, step]
  simp [scOf, M, h1, h2, h3, h4, h5, h6, h7]

theorem word_start (c : Nat) (h : safeChar c = true) :
    readToken (scOf W) (f + 1) q e (M (c :: d) (some 32) [] n) =
      readToken (scOf W) f q e (M d (some 97) [c] n) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := safe_plain c h
  rw [rt_read, step]
  by_cases hw : W.contains c = true <;> simp [scOf, M, h1, h2, h3, h4, h5, h6, h7, hw]

theorem open_quote (hW : W.contains 39 = false) : readToken (scOf W) (f + 1) q e (M (39 :: d) (some 32) [] n) =
    readToken (scOf W) f q e (M d (some 39) [] n) := by
  have hw' : 39 ∉ W := by simpa using hW
  rw [rt_read, step]
  simp [scOf, M, hw']

theorem body_step (c : Nat) (h : c ≠ 39) :
    readToken (scOf W) (f + 1) q e (M (c :: d) (some 39) t n) =
      readToken (scOf W) f true e (M d (some 39) (t ++ [c]) (nl c n)) := by
  rw [rt_read, step]
  by_cases h10 : c = 10
  · subst h10
    simp [scOf, M, nl]
  · simp [scOf, M, nl, h, h10]

theorem close_quote : readToken (scOf W) (f + 1) q e (M (39 :: d) (some 39) t n) =
    readToken (scOf W) f true e (M d (some 97) t n) := by
  rw [rt_read, step]
  simp [scOf, M]

/-- `'"'"'` inside a quoted string is one `'`. -/
theorem five_step : readToken (scOf W) (f + 5) q e (M (39 :: 34 :: 39 :: 34 :: 39 :: d) (some 39) t n) =
    readToken (scOf W) f true e (M d (some 39) (t ++ [39]) n) := by
  rw [show f + 5 = (f + 4) + 1 from rfl, close_quote]
  have a : readToken (scOf W) (f + 3 + 1) true e (M (34 :: 39 :: 34 :: 39 :: d) (some 97) t n) =
      readToken (scOf W) (f + 3) true e (M (39 :: 34 :: 39 :: d) (some 34) t n) := by
    rw [rt_read, step]
    simp [scOf, M]
  have b : readToken (scOf W) (f + 2 + 1) true e (M (39 :: 34 :: 39 :: d) (some 34) t n) =
      readToken (scOf W) (f + 2) true e (M (34 :: 39 :: d) (some 34) (t ++ [39]) n) := by
    rw [rt_read, step]
    simp [scOf, M]
  have c : readToken (scOf W) (f + 1 + 1) true e (M (34 :: 39 :: d) (some 34) (t ++ [39]) n) =
      readToken (scOf W) (f + 1) true e (M (39 :: d) (some 97) (t ++ [39]) n) := by
    rw [rt_read, step]
    simp [scOf, M]
  have g : readToken (scOf W) (f + 1) true e (M (39 :: d) (some 97) (t ++ [39]) n) =
      readToken (scOf W) f true e (M d (some 39) (t ++ [39]) n) := by
    rw [rt_read, step]
    simp [scOf, M]
  rw [a, b, c, g]

/-- The end of a token, at a space. -/
theorem end_space (hq : !t.isEmpty || q = true) :
    readToken (scOf W) (f + 1) q e (M (32 :: d) (some 97) t n) =
      (M d (some 32) [] n, .ok (if !q && t.isEmpty then none else some t)) := by
  rw [rt_read, step]
  have h1 : (!t.isEmpty || q) = true := hq
  simp [scOf, M, finish, h1]

/-- The end of a token, at the end of the text. -/
theorem end_eof : readToken (scOf W) (f + 1) q e (M [] (some 97) t n) =
    (M [] none [] n, .ok (if !q && t.isEmpty then none else some t)) := by
  rw [rt_eof, step]
  simp [scOf, M, finish]

/-- After the end of the text, `read_token` gives `None`, the `eof` of POSIX mode. -/
theorem past_end : readToken (scOf W) (f + 1) false e (M [] none [] n) = (M [] none [] n, .ok none) := by
  rw [rt_eof, step]
  simp [scOf, M, finish]

theorem blank_end : readToken (scOf W) (f + 1) false e (M [] (some 32) [] n) = (M [] none [] n, .ok none) := by
  rw [rt_eof, step]
  simp [scOf, M, finish]

end

/-- The safe run: to the end of the characters. -/
theorem safe_run (W : List Nat) (e : Nat) : ∀ (s t d : List Nat) (f n : Nat) (q : Bool), s.all safeChar = true →
    readToken (scOf W) (f + s.length) q e (M (s ++ d) (some 97) t n) =
      readToken (scOf W) f q e (M d (some 97) (t ++ s) n) := by
  intro s
  induction s with
  | nil => intro t d f n q _; simp
  | cons c r ih =>
    intro t d f n q h
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [List.length_cons, show f + (r.length + 1) = (f + r.length) + 1 by omega, List.cons_append,
      word_step W _ q e _ t n c h.1, ih _ _ _ _ _ h.2]
    simp

/-- The quoted body, by `quoteBody`: the lexer stays in the quote and ends with `s` added. -/
theorem body_run (W : List Nat) (e : Nat) : ∀ (s t d : List Nat) (f n : Nat) (q : Bool),
    ∃ n', ∃ q', (s = [] ∨ q' = true) ∧ (q = true → q' = true) ∧
      readToken (scOf W) (f + (quoteBody s).length) q e (M (quoteBody s ++ d) (some 39) t n) =
        readToken (scOf W) f q' e (M d (some 39) (t ++ s) n') := by
  intro s
  induction s with
  | nil =>
    intro t d f n q
    exact ⟨n, q, .inl rfl, id, by simp [quoteBody]⟩
  | cons c r ih =>
    intro t d f n q
    have hb : quoteBody (c :: r) = (if c == 39 then [39, 34, 39, 34, 39] else [c]) ++ quoteBody r := by
      simp [quoteBody]
    by_cases h : c = 39
    · subst h
      obtain ⟨n', q', _, h2, h3⟩ := ih (t ++ [39]) d f n true
      refine ⟨n', q', .inr (h2 rfl), fun _ => h2 rfl, ?_⟩
      rw [hb]
      simp only [beq_self_eq_true, if_true, List.cons_append, List.nil_append, List.length_cons]
      rw [show f + ((quoteBody r).length + 1 + 1 + 1 + 1 + 1) = (f + (quoteBody r).length) + 5 by omega,
        five_step, h3]
      simp
    · have hne : (c == 39) = false := by simpa using h
      obtain ⟨n', q', _, h2, h3⟩ := ih (t ++ [c]) d f (nl c n) true
      refine ⟨n', q', .inr (h2 rfl), fun _ => h2 rfl, ?_⟩
      rw [hb]
      simp only [hne, Bool.false_eq_true, if_false, List.cons_append, List.nil_append, List.length_cons]
      rw [show f + ((quoteBody r).length + 1) = (f + (quoteBody r).length) + 1 by omega,
        body_step W _ q e _ t n c h, h3]
      simp

/-- One token of `quote`'s output, from the start of a token to just past it. `end_` is what follows:
a space, or the end of the text. -/
theorem token_go (W : List Nat) (hW : W.contains 39 = false) (a : List Nat) (e n f : Nat)
    (hf : (quoteS a).length + 2 ≤ f) :
    (∀ d, ∃ n', readToken (scOf W) f false e (M (quoteS a ++ 32 :: d) (some 32) [] n) =
      (M d (some 32) [] n', .ok (some a))) ∧
    (∃ n', readToken (scOf W) f false e (M (quoteS a) (some 32) [] n) = (M [] none [] n', .ok (some a))) := by
  by_cases h0 : a.isEmpty = true
  · have ha : a = [] := by simpa using h0
    subst ha
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 3 + 1 := ⟨f - 4, by simp [quoteS] at hf; omega⟩
    have hq : quoteS [] = [39, 39] := rfl
    rw [hq]
    constructor
    · intro d
      refine ⟨n, ?_⟩
      show readToken (scOf W) (g + 3 + 1) false e (M (39 :: 39 :: 32 :: d) (some 32) [] n) = _
      rw [open_quote W _ _ _ _ _ hW, show g + 3 = (g + 2) + 1 from rfl, close_quote,
        show g + 2 = (g + 1) + 1 from rfl, end_space W _ _ _ _ _ _ (by simp)]
      simp
    · refine ⟨n, ?_⟩
      show readToken (scOf W) (g + 3 + 1) false e (M (39 :: 39 :: []) (some 32) [] n) = _
      rw [open_quote W _ _ _ _ _ hW, show g + 3 = (g + 2) + 1 from rfl, close_quote,
        show g + 2 = (g + 1) + 1 from rfl, end_eof]
      simp
  · have hne : a.isEmpty = false := by simpa using h0
    by_cases hs : a.all safeChar = true
    · have hq : quoteS a = a := by simp [quoteS, hne, hs]
      rw [hq] at hf ⊢
      match a, hs, hne, hf with
      | c :: r, hs, _, hf =>
        simp only [List.all_cons, Bool.and_eq_true] at hs
        simp only [List.length_cons] at hf
        obtain ⟨g, rfl⟩ : ∃ g, f = (g + 1) + r.length + 1 := ⟨f - r.length - 2, by omega⟩
        constructor
        · intro d
          refine ⟨n, ?_⟩
          rw [List.cons_append, word_start W _ _ e _ n c hs.1, safe_run W e r _ _ _ _ _ hs.2,
            end_space W _ _ _ _ _ _ (by simp)]
          simp
        · refine ⟨n, ?_⟩
          have := word_start W ((g + 1) + r.length) false e r n c hs.1
          rw [this]
          have h2 := safe_run W e r [c] [] (g + 1) n false hs.2
          rw [List.append_nil] at h2
          rw [h2, end_eof]
          simp
    · have hq : quoteS a = 39 :: quoteBody a ++ [39] := by simp [quoteS, hne, hs]
      rw [hq] at hf ⊢
      simp only [List.cons_append, List.length_cons, List.length_append, List.length_nil] at hf ⊢
      obtain ⟨g, rfl⟩ : ∃ g, f = (g + 1 + 1 + 1 - 1 + 0) + (quoteBody a).length + 1 := ⟨f - (quoteBody a).length - 3, by omega⟩
      have hr : ∀ d : List Nat, ∃ n' , ∃ q', q' = true ∧
          readToken (scOf W) ((g + 2) + (quoteBody a).length + 1) false e (M (39 :: (quoteBody a ++ 39 :: d)) (some 32) [] n) =
            readToken (scOf W) (g + 1) true e (M d (some 97) a n') := by
        intro d
        obtain ⟨n', q', h1, _, h3⟩ := body_run W e a [] (39 :: d) (g + 2) n false
        have hq' : q' = true := by
          rcases h1 with h1 | h1
          · subst h1
            simp at hne
          · exact h1
        subst hq'
        refine ⟨n', true, rfl, ?_⟩
        rw [open_quote W _ _ _ _ _ hW, h3, show g + 2 = (g + 1) + 1 from rfl, close_quote]
        simp
      constructor
      · intro d
        obtain ⟨n', _, _, h⟩ := hr (32 :: d)
        refine ⟨n', ?_⟩
        rw [List.append_assoc]
        simp only [List.cons_append, List.nil_append]
        rw [show g + 1 + 1 + 1 - 1 + 0 = g + 2 by omega, h, end_space W _ _ _ _ _ _ (by simp)]
        simp [hne]
      · obtain ⟨n', _, _, h⟩ := hr []
        refine ⟨n', ?_⟩
        rw [show g + 1 + 1 + 1 - 1 + 0 = g + 2 by omega, h, end_eof]
        simp [hne]

/-- A plain lexer object of `split`'s kind. -/
def OS (W d : List Nat) (st : Option Nat) (t : List Nat) (n : Nat) : Obj :=
  { c := scOf W, l := M d st t n, infile := .none, eof := none }

/-- With no pushback, no `source`, no stacked file and `debug` false at 1, `get_token` is
`read_token`. -/
theorem getTok_plain (H : Hook) (F : Nat) (o : Obj) (h1 : o.l.pushback = []) (h2 : o.source = none)
    (h3 : o.filestack = []) (hd : o.c.debug.ge 1 = .ok false) : getTok H (F + 1) o = readTokO F o := by
  rw [getTok, h1]
  simp only
  unfold readTokO
  rcases hr : readToken o.c F false 32 o.l with ⟨l, r⟩
  rcases r with e | raw
  · rfl
  · simp only [h2, Option.isSome_none, Bool.false_eq_true, if_false]
    cases F with
    | zero =>
      rw [eofLoop]
      by_cases he : (raw == o.eof) = true
      · simp only [he, if_true, h3, List.isEmpty_nil]
        have : raw = o.eof := by simpa using he
        rw [this]
      · simp [he, tokTail, hd]
    | succ g =>
      rw [eofLoop]
      by_cases he : (raw == o.eof) = true
      · simp only [he, if_true, h3]
        have : raw = o.eof := by simpa using he
        rw [this]
      · simp [he, tokTail, hd]

theorem getTok_OS (H : Hook) (W : List Nat) (F : Nat) (d : List Nat) (st : Option Nat) (t : List Nat) (n : Nat) :
    getTok H (F + 1) (OS W d st t n) =
      ({ OS W d st t n with l := (readToken (scOf W) F false 32 (M d st t n)).1 },
        (readToken (scOf W) F false 32 (M d st t n)).2) := by
  rw [getTok_plain H F _ rfl rfl rfl rfl]
  rfl

theorem listAll_succ (H : Hook) (F calls : Nat) (o : Obj) : listAll H F (calls + 1) o =
    match nextTok H F o with
    | (_, .error .stopIteration) => .ok []
    | (_, .error e) => .error e
    | (o, .ok t) =>
      match listAll H F calls o with
      | .error e => .error e
      | .ok r => .ok (t :: r) := by
  rw [listAll]
  rfl

/-- `list(lex)` walks the tokens of `join`. -/
theorem lex_go (H : Hook) (W : List Nat) (hW : W.contains 39 = false) (F : Nat) : ∀ (args : List (List Nat))
    (calls n : Nat) (hd : List Nat),
    (∀ a ∈ hd :: args, (quoteS a).length + 2 ≤ F) → args.length + 2 ≤ calls → 2 ≤ F →
    listAll H (F + 1) calls (OS W (List.intercalate [32] ((hd :: args).map quoteS)) (some 32) [] n) =
      .ok ((hd :: args).map some) := by
  intro args
  induction args with
  | nil =>
    intro calls n hd hf hc h2
    obtain ⟨c2, rfl⟩ : ∃ c, calls = c + 1 + 1 := ⟨calls - 2, by simp at hc; omega⟩
    obtain ⟨n', h⟩ := (token_go W hW hd 32 n F (hf hd (by simp))).2
    obtain ⟨g, rfl⟩ : ∃ g, F = g + 1 := ⟨F - 1, by omega⟩
    have h1 : nextTok H (g + 1 + 1) (OS W (quoteS hd) (some 32) [] n) = (OS W [] none [] n', .ok (some hd)) := by
      rw [nextTok, getTok_OS, h]
      rfl
    have h3 : nextTok H (g + 1 + 1) (OS W [] none [] n') = (OS W [] none [] n', .error .stopIteration) := by
      rw [nextTok, getTok_OS, past_end W g 32 n']
      rfl
    simp only [List.map_cons, List.map_nil, List.intercalate_singleton]
    rw [listAll_succ, h1]
    simp only
    rw [listAll_succ, h3]
  | cons b rest ih =>
    intro calls n hd hf hc h2
    obtain ⟨c2, rfl⟩ : ∃ c, calls = c + 1 := ⟨calls - 1, by simp at hc; omega⟩
    have hj : List.intercalate [32] ((hd :: b :: rest).map quoteS) =
        quoteS hd ++ 32 :: List.intercalate [32] ((b :: rest).map quoteS) := by
      simp [List.intercalate_cons_cons]
    obtain ⟨n', h⟩ := (token_go W hW hd 32 n F (hf hd (by simp))).1 (List.intercalate [32] ((b :: rest).map quoteS))
    have h1 : nextTok H (F + 1) (OS W (quoteS hd ++ 32 :: List.intercalate [32] ((b :: rest).map quoteS)) (some 32) [] n) =
        (OS W (List.intercalate [32] ((b :: rest).map quoteS)) (some 32) [] n', .ok (some hd)) := by
      rw [nextTok, getTok_OS, h]
      rfl
    rw [hj, listAll_succ, h1]
    have hr := ih c2 n' b (fun a ha => hf a (List.mem_cons_of_mem _ ha)) (by simp at hc ⊢; omega) h2
    simp only
    rw [hr]
    rfl

theorem quote_ne (a : List Nat) : 1 ≤ (quoteS a).length := by
  unfold quoteS
  split
  · simp
  · split
    · cases a with
      | nil => simp_all
      | cons x t => simp
    · simp

/-- The sizes of what `join` writes. -/
theorem join_len : ∀ (args : List (List Nat)) (hd : List Nat),
    (hd :: args).length ≤ (List.intercalate [32] ((hd :: args).map quoteS)).length ∧
    ∀ a ∈ hd :: args, (quoteS a).length ≤ (List.intercalate [32] ((hd :: args).map quoteS)).length := by
  intro args
  induction args with
  | nil =>
    intro hd
    simp only [List.map_cons, List.map_nil, List.intercalate_singleton, List.length_cons, List.length_nil]
    exact ⟨by have := quote_ne hd; omega, fun a ha => by simp at ha; rw [ha]; exact Nat.le_refl _⟩
  | cons b rest ih =>
    intro hd
    have hj : List.intercalate [32] ((hd :: b :: rest).map quoteS) =
        quoteS hd ++ 32 :: List.intercalate [32] ((b :: rest).map quoteS) := by
      simp [List.intercalate_cons_cons]
    obtain ⟨h1, h2⟩ := ih b
    have hq := quote_ne hd
    rw [hj]
    simp only [List.length_append, List.length_cons] at h1 ⊢
    refine ⟨by omega, fun a ha => ?_⟩
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · omega
    · have := h2 a (List.mem_cons.2 ha)
      omega

/-- `shlex.split(shlex.join(args)) == args`, the round trip the docs give `join` for, for every list
of strings: spaces, quotes, newlines, backslashes, empty strings and non-ASCII text included. -/
def JoinRoundTrip : Prop :=
  ∀ args : List (List Nat), split (some (.str (joinS args))) false true = .ok (args.map some)

/-- The words of POSIX mode hold no `'`. -/
theorem word_no_quote : (wordcharsOf true).contains 39 = false := by
  decide +kernel

theorem split_obj (s : List Nat) : splitObj {data := []} (.str s) false true = OS (wordcharsOf true) s (some 32) [] 1 := rfl

theorem joinRoundTrip_proven : JoinRoundTrip := by
  intro args
  unfold split joinS
  simp only [splitFuel]
  rw [split_obj]
  match args with
  | [] =>
    show listAll _ (0 * 2 + 7 + 1) (0 + 2) (OS _ [] (some 32) [] 1) = _
    rw [listAll_succ]
    have h : nextTok (fun o _ => (o, .ok none)) (0 * 2 + 7 + 1) (OS (wordcharsOf true) [] (some 32) [] 1) =
        (OS (wordcharsOf true) [] none [] 1, .error .stopIteration) := by
      rw [nextTok, getTok_OS, show (7 : Nat) = 6 + 1 from rfl, blank_end]
      rfl
    rw [h]
    rfl
  | hd :: rest =>
    obtain ⟨h1, h2⟩ := join_len rest hd
    generalize hT : List.intercalate [32] ((hd :: rest).map quoteS) = T at *
    have := lex_go (fun o _ => (o, .ok none)) (wordcharsOf true) word_no_quote (T.length * 2 + 7) rest (T.length + 2) 1 hd
      (fun a ha => by have := h2 a ha; omega) (by simp at h1; omega) (by omega)
    rw [hT] at this
    exact this

/-- `quote` is for strings, and raises `TypeError` for anything else. A false object gets past that
check, because `if not s` comes first. -/
def QuoteRejectsNonStr : Prop :=
  ∀ (cls : String) (b : Bool), ∃ m, quote (.other cls (.ok b)) = .error (.typeError m)

theorem quoteRejectsNonStr_refuted : ¬QuoteRejectsNonStr := by
  intro h
  obtain ⟨m, hm⟩ := h "NoneType" false
  cases hm

/-- A stream that raises stops the lexer with that exception, on the first read it reaches, with
the lexer as it was. -/
def StreamFailurePasses : Prop :=
  ∀ (c : Cfg) (f : Nat) (q : Bool) (e0 : Nat) (e : PyExc) (l : Lx),
    l.src.closed = false → l.src.failAt = some (0, e) → l.chars = [] →
    readToken c (f + 1) q e0 l = (l, .error e)

theorem streamFailurePasses_proven : StreamFailurePasses := by
  intro c f q e0 e l h0 h1 h2
  rw [readToken]
  simp [h0, h1, h2, Src.read1]

/-- A closing quote is required in either mode, and its absence is the `ValueError` the docs of
`split` imply: an open quote at the end of the text raises, whatever was read, and the partial
token, the state and the line stay for the caller to examine. -/
def OpenQuoteRaises : Prop :=
  ∀ (W t : List Nat) (f n : Nat) (q : Bool) (e : Nat),
    readToken (scOf W) (f + 1) q e (M [] (some 39) t n) = (M [] (some 39) t n, .error (.valueError "No closing quotation"))

theorem openQuoteRaises_proven : OpenQuoteRaises := by
  intro W t f n q e
  rw [rt_eof, step]
  simp [scOf, M]

/-! ### `quote` and `join` -/

/-- `safe_chars`, `Lib/shlex.py:329-331`, as the source lists them. -/
def safeChars : List Nat :=
  toCps "%+,-./0123456789:=@ABCDEFGHIJKLMNOPQRSTUVWXYZ_abcdefghijklmnopqrstuvwxyz"

theorem safeChar_small : ∀ c, c < 128 → (safeChar c = true ↔ c ∈ safeChars) := by
  decide +kernel

theorem safeChars_lt : ∀ c ∈ safeChars, c < 128 := by
  decide +kernel

theorem safeChar_iff (c : Nat) : safeChar c = true ↔ c ∈ safeChars := by
  by_cases h : c < 128
  · exact safeChar_small c h
  · constructor
    · intro hs
      simp only [safeChar, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hs
      omega
    · intro hm
      exact absurd (safeChars_lt c hm) h

/-- `quote(s)`, `Lib/shlex.py:320-338`: a false object gives `''` before any type check (the error
of its `__bool__` raised), and a true object that is not a `str` raises `TypeError` naming its
class. A `str`: empty gives `''`; one whose every character is in `safe_chars` (ASCII letters,
digits and `%+,-./:=@_`, nothing else, so no non-ASCII letter) comes back unchanged; any other is
put in single quotes with each `'` written `'"'"'`. The witnesses, run on 3.15.2: `é` is quoted,
and `a-b_c.d/e:f,g=h+i@j%k` is not. -/
def QuoteSpec : Prop :=
  (∀ cls e, quote (.other cls (.error e)) = .error e) ∧
  (∀ cls, quote (.other cls (.ok false)) = .ok (toCps "''")) ∧
  (∀ cls, quote (.other cls (.ok true)) = .error (.typeError s!"expected string object, got '{cls}'")) ∧
  quote (.str []) = .ok (toCps "''") ∧
  (∀ s, s ≠ [] → (∀ c ∈ s, c ∈ safeChars) → quote (.str s) = .ok s) ∧
  (∀ s, (∃ c ∈ s, c ∉ safeChars) →
    quote (.str s) = .ok ([39] ++ s.flatMap (fun c => if c = 39 then toCps "'\"'\"'" else [c]) ++ [39])) ∧
  quote (.str [233]) = .ok (toCps "'é'") ∧
  quote (.str (toCps "a-b_c.d/e:f,g=h+i@j%k")) = .ok (toCps "a-b_c.d/e:f,g=h+i@j%k")

theorem quoteSpec_proven : QuoteSpec := by
  refine ⟨fun cls e => rfl, fun cls => rfl, fun cls => rfl, rfl, fun s hs ha => ?_, fun s ⟨c, hc, hn⟩ => ?_,
    by decide +kernel, by decide +kernel⟩
  · have h1 : s.isEmpty = false := by cases s <;> simp_all
    have h2 : s.all safeChar = true := by
      simp only [List.all_eq_true]
      exact fun c hc => (safeChar_iff c).2 (ha c hc)
    simp [quote, quoteS, h1, h2]
  · have h1 : s.isEmpty = false := by cases s <;> simp_all
    have h2 : s.all safeChar = false := by
      rw [Bool.eq_false_iff]
      intro h
      simp only [List.all_eq_true] at h
      exact hn ((safeChar_iff c).1 (h c hc))
    have hq : toCps "'\"'\"'" = [39, 34, 39, 34, 39] := by decide
    simp only [quote, quoteS, h1, h2, quoteBody, hq, Bool.false_eq_true, if_false, List.cons_append,
      List.nil_append, beq_iff_eq]

/-- `join(split_command)`, `Lib/shlex.py:315-317`: each item is quoted in order (`QuoteSpec`), the
first error of `quote` is raised, then the iterable's own error, and otherwise the quoted items are
joined with one space. For a list of strings, `split` gives the list back (`JoinRoundTrip`). The
witness, run on 3.15.2: `join(['a b', "it's", '', 'x', 'é'])` is `'a b' 'it'"'"'s' '' x 'é'`. -/
def JoinSpec : Prop :=
  QuoteSpec ∧ JoinRoundTrip ∧
  (∀ items qs, items.mapM quote = .ok qs → join items none = .ok (List.intercalate [32] qs)) ∧
  (∀ items qs e, items.mapM quote = .ok qs → join items (some e) = .error e) ∧
  (∀ pre x rest stop e, (∀ y ∈ pre, ∃ q, quote y = .ok q) → quote x = .error e →
    join (pre ++ x :: rest) stop = .error e) ∧
  (∀ ss : List (List Nat), (ss.map QArg.str).mapM quote = .ok (ss.map quoteS)) ∧
  join ([toCps "a b", toCps "it's", [], toCps "x", [233]].map QArg.str) none =
    .ok (toCps "'a b' 'it'\"'\"'s' '' x 'é'")

theorem mapM_quote_err : ∀ (pre : List QArg) (x : QArg) (rest : List QArg) (e : PyExc),
    (∀ y ∈ pre, ∃ q, quote y = .ok q) → quote x = .error e → (pre ++ x :: rest).mapM quote = .error e := by
  intro pre
  induction pre with
  | nil =>
    intro x rest e _ hx
    simp [List.mapM_cons, hx]
    rfl
  | cons y t ih =>
    intro x rest e hp hx
    obtain ⟨q, hq⟩ := hp y (by simp)
    have := ih x rest e (fun z hz => hp z (by simp [hz])) hx
    simp only [List.cons_append, List.mapM_cons, hq, this]
    rfl

theorem mapM_quote_str : ∀ ss : List (List Nat), (ss.map QArg.str).mapM quote = .ok (ss.map quoteS) := by
  intro ss
  induction ss with
  | nil => rfl
  | cons s t ih =>
    simp only [List.map_cons, List.mapM_cons, ih]
    rfl

theorem joinSpec_proven : JoinSpec := by
  refine ⟨quoteSpec_proven, joinRoundTrip_proven, fun items qs h => ?_, fun items qs e h => ?_,
    fun pre x rest stop e hp hx => ?_, mapM_quote_str, by decide +kernel⟩
  · simp [join, h]
  · simp [join, h]
  · simp [join, mapM_quote_err pre x rest e hp hx]

end PyLean.TextLibs.Shlex
