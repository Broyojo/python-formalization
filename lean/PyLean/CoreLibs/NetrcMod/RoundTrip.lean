import PyLean.CoreLibs.NetrcMod.Laws

/-! What `__repr__` writes is read back. -/

namespace PyLean.CoreLibs.NetrcMod

open PyLean PyLean.CoreLibs.Cli

section
variable {K A : Type} [DecidableEq K]
theorem put_new (k : K) (v : A) : ∀ l : List (K × A), (∀ p ∈ l, p.1 ≠ k) → put k v l = l ++ [(k, v)]
  | [], _ => rfl
  | (a, b) :: l, h => by
    unfold put; rw [if_neg (h (a, b) (by simp)), put_new k v l fun p hp => h p (by simp [hp])]; rfl
theorem put_last (k : K) (v w : A) : ∀ l : List (K × A), (∀ p ∈ l, p.1 ≠ k) → put k v (l ++ [(k, w)]) = l ++ [(k, v)]
  | [], _ => by simp [put]
  | (a, b) :: l, h => by
    simp only [List.cons_append]
    unfold put; rw [if_neg (h (a, b) (by simp)), put_last k v w l fun p hp => h p (by simp [hp])]
theorem lookup_last [BEq K] [LawfulBEq K] (k : K) (w : A) : ∀ l : List (K × A), (∀ p ∈ l, p.1 ≠ k) → (l ++ [(k, w)]).lookup k = some w
  | [], _ => by simp [List.lookup]
  | (a, b) :: l, h => by
    have : (k == a) = false := by simpa using fun e => h (a, b) (by simp) e.symm
    simp only [List.cons_append, List.lookup, this]
    exact lookup_last k w l fun p hp => h p (by simp [hp])
end

/-- A line of a macro as the parser makes them: it ends at its only newline, and is not empty before it. -/
def IsLine (l : PStr) : Prop := ∃ b : PStr, b ≠ [] ∧ 10 ∉ b ∧ l = b ++ [10]
/-- An entry with values that need no quotes; there may be no account. -/
def PlainHost (p : PStr × Entry) : Prop := Plain p.1 ∧ ∃ l a w, p.2 = .auth l a w ∧ Plain l ∧ (a = [] ∨ Plain a) ∧ Plain w
def PlainMacro (p : Option PStr × List PStr) : Prop := (∃ n, p.1 = some n ∧ Plain n) ∧ ∀ l ∈ p.2, IsLine l

theorem line_body (x : PStr) : ∀ b : PStr, 10 ∉ b → line (b ++ 10 :: x) = (b ++ [10], x)
  | [], _ => by simp [line]
  | c :: b, h => by
    simp only [List.mem_cons, not_or] at h
    simp only [List.cons_append, line]
    rw [if_neg (fun e => h.1 e.symm), line_body x b h.2]

section
variable {V F : Type} (W : World PStr V F) {fp : F} (hr : Reads W fp) (file : V)

/-- What the loop does with a token that is no comment. -/
def body (n k : Nat) (tt : Option PStr) (lx : Lex) : M PStr V Unit :=
  match tt with
  | none => return ()
  | some tt =>
    if tt = cs "machine" then do
      let (name, lx) ← getToken W fp n lx
      let lx ← host W file fp n tt name lx
      top W file fp n k lx
    else if tt = cs "default" then do
      let lx ← host W file fp n tt (some (cs "default")) lx
      top W file fp n k lx
    else if tt = cs "macdef" then do
      let (name, lx) ← getToken W fp n lx
      setMacro name []
      macroLines W file fp name lx.lineno n
      top W file fp n k lx
    else bad W (cs "bad toplevel token " ++ repr tt) file (W.int lx.lineno)
theorem top_step (n k : Nat) (lx lx1 : Lex) (s s1 : St PStr) (tt : Option PStr) (h : getToken W fp n lx s = (.ok (tt, lx1), s1))
    (hc : ∀ t, tt = some t → t.head? ≠ some 35) : top W file fp n (k + 1) lx s = body W (fp := fp) file n k tt lx1 s1 := by
  rw [top.eq_def]
  dsimp only
  rw [bind_run, h]
  dsimp only
  cases tt with
  | none => rfl
  | some t => dsimp only [body]; rw [if_neg (hc t rfl)]
include hr
theorem macro_text (name : Option PStr) (l0 : Nat) (H : List (PStr × Entry)) (M : List (Option PStr × List PStr)) (hM : ∀ p ∈ M, p.1 ≠ name) (x : PStr) :
    ∀ (ls : List PStr) (n : Nat) (acc : List PStr), (∀ l ∈ ls, IsLine l) → ls.length < n →
    macroLines W file fp name l0 n ⟨H, M ++ [(name, acc)], ls.flatten ++ 10 :: x⟩ = (.ok (), ⟨H, M ++ [(name, acc ++ ls)], x⟩)
  | _, 0, _, _, hn => absurd hn (Nat.not_lt_zero _)
  | [], n + 1, acc, _, _ => by
    unfold macroLines
    rw [bind_run, hr.readline]
    simp [line, pure]
  | l :: ls, n + 1, acc, h, hn => by
    obtain ⟨b, hb, hb2, rfl⟩ := h _ (List.mem_cons_self ..)
    unfold macroLines
    rw [bind_run, hr.readline]
    have e : ((b ++ [10]) :: ls).flatten ++ 10 :: x = b ++ 10 :: (ls.flatten ++ 10 :: x) := by simp
    dsimp only
    rw [e, line_body _ b hb2]
    dsimp only
    rw [if_neg (by simp), if_neg (by simpa using hb), bind_run]
    unfold addLine
    dsimp only
    rw [lookup_last name acc M hM]
    dsimp only
    rw [put_last name _ _ M hM, macro_text name l0 H M hM x ls n _ (fun l hl => h l (by simp [hl])) (by simp at hn; omega)]
    simp

/-- The token that is next in `x`. -/
def At (n : Nat) (lx : Lex) (s : St PStr) (H : List (PStr × Entry)) (M : List (Option PStr × List PStr)) (x : PStr) : Prop :=
  ∃ l, getToken W fp n lx s = (.ok ((readToken x).1, ⟨l, []⟩), ⟨H, M, (readToken x).2⟩)
omit hr in
theorem lines_len : ∀ ls : List PStr, (∀ l ∈ ls, IsLine l) → ls.length ≤ ls.flatten.length
  | [], _ => by simp
  | a :: ls, h => by
    obtain ⟨b, hb, _, rfl⟩ := h a (by simp)
    have := lines_len ls fun l hl => h l (by simp [hl])
    simp only [List.flatten_cons, List.length_append, List.length_cons, List.length_nil]; omega
omit hr in
theorem cs_macdef : cs "macdef " = cs "macdef" ++ [32] := by decide
theorem macros_text (n : Nat) (H : List (PStr × Entry)) : ∀ (ms : List (Option PStr × List PStr)) (M : List (Option PStr × List PStr)) (k : Nat) (lx : Lex) (s : St PStr),
    (∀ p ∈ ms, PlainMacro p) → ((M ++ ms).map (·.1)).Nodup → ms.length < k → (ms.map macroText).flatten.length < n →
    At W (fp := fp) n lx s H M (ms.map macroText).flatten → top W file fp n k lx s = (.ok (), ⟨H, M ++ ms, []⟩)
  | _, _, 0, _, _, _, _, hk, _, _ => absurd hk (Nat.not_lt_zero _)
  | [], M, k + 1, lx, s, _, _, _, _, ⟨l, hA⟩ => by
    rw [top_step W file n k lx _ s _ _ hA (by simp [readToken])]
    simp [readToken, body, pure]
  | (name, ls) :: ms, M, k + 1, lx, s, hp, hd, hk, hn, ⟨l, hA⟩ => by
    obtain ⟨⟨nm, rfl, hnm⟩, hls⟩ := hp _ (List.mem_cons_self ..)
    have hM : ∀ p ∈ M, p.1 ≠ some nm := by
      intro p hp e
      simp only [List.map_append, List.map_cons] at hd
      exact (List.nodup_append.1 hd).2.2 p.1 (List.mem_map_of_mem hp) (some nm) (by simp) e
    let rest := (ms.map macroText).flatten
    have ex : (((some nm, ls) :: ms).map macroText).flatten = cs "macdef" ++ 32 :: (nm ++ 10 :: (ls.flatten ++ 10 :: rest)) := by
      simp [macroText, cs_macdef, rest, show cs "\n" = [10] by decide]
    rw [ex] at hA hn
    rw [token_plain (cs "macdef") (by decide) 32 (by simp)] at hA
    rw [top_step W file n k lx _ s _ _ hA (by simp; decide)]
    dsimp only [body]
    simp only [List.length_append, List.length_cons] at hn
    obtain ⟨l1, _, h1⟩ := token_text W hr H M n (nm ++ 10 :: (ls.flatten ++ 10 :: rest)) l (by simp only [List.length_append, List.length_cons]; omega)
    rw [if_neg (by decide), if_neg (by decide), if_pos rfl, bind_run, h1, token_plain nm hnm 10 (by simp)]
    dsimp only
    rw [bind_run]
    dsimp only [setMacro]
    have hl := lines_len ls hls
    rw [put_new _ _ M hM, bind_run, macro_text W hr file (some nm) l1 H M hM rest ls n [] hls (by omega)]
    dsimp only
    obtain ⟨l2, _, h2⟩ := token_text W hr H (M ++ [(some nm, ls)]) n rest l1 (by omega)
    have := macros_text n H ms (M ++ [(some nm, ls)]) k ⟨l1, []⟩ ⟨H, M ++ [(some nm, ls)], rest⟩ (fun p hq => hp p (by simp [hq])) (by simpa using hd) (by simp at hk; omega)
      (by show rest.length < n; omega) ⟨l2, h2⟩
    simpa using this

/-- One line of an entry: the word, and its value. -/
theorem word_text (n l : Nat) (H : List (PStr × Entry)) (M : List (Option PStr × List PStr)) (w v y : PStr) (hw : Plain w) (hv : Plain v)
    (hn : (9 :: (w ++ 32 :: (v ++ 10 :: y))).length < n) :
    ∃ l1 l2, getToken W fp n ⟨l, []⟩ ⟨H, M, 9 :: (w ++ 32 :: (v ++ 10 :: y))⟩ = (.ok (some w, ⟨l1, []⟩), ⟨H, M, v ++ 10 :: y⟩) ∧
      getToken W fp n ⟨l1, []⟩ ⟨H, M, v ++ 10 :: y⟩ = (.ok (some v, ⟨l2, []⟩), ⟨H, M, y⟩) := by
  obtain ⟨l1, _, h1⟩ := token_text W hr H M n _ l hn
  obtain ⟨l2, _, h2⟩ := token_text W hr H M n (v ++ 10 :: y) l1 (by simp at hn ⊢; omega)
  rw [token_space 9 (by simp), token_plain w hw 32 (by simp)] at h1
  rw [token_plain v hv 10 (by simp)] at h2
  exact ⟨l1, l2, h1, h2⟩
/-- The lines of an entry, up to the first word of what follows. -/
theorem entry_text (n l : Nat) (H : List (PStr × Entry)) (M : List (Option PStr × List PStr)) (nm u a w rest : PStr) (hu : Plain u) (ha : a = [] ∨ Plain a) (hw : Plain w)
    (hrest : (readToken rest).1 ∈ [none, some (cs "machine"), some (cs "default"), some (cs "macdef")]) (hn5 : 5 ≤ n)
    (hn : (9 :: (cs "login" ++ 32 :: (u ++ 10 :: ((if a ≠ [] then 9 :: (cs "account" ++ 32 :: (a ++ [10])) else []) ++ 9 :: (cs "password" ++ 32 :: (w ++ 10 :: rest)))))).length < n) :
    ∃ l1, follow W file fp n nm n ⟨l, []⟩ [] [] []
      ⟨H, M, 9 :: (cs "login" ++ 32 :: (u ++ 10 :: ((if a ≠ [] then 9 :: (cs "account" ++ 32 :: (a ++ [10])) else []) ++ 9 :: (cs "password" ++ 32 :: (w ++ 10 :: rest)))))⟩ =
      (.ok ⟨l1, [(readToken rest).1]⟩, ⟨put nm (.auth u a w) H, M, (readToken rest).2⟩) := by
  have last : ∀ (k l : Nat), (9 :: (cs "password" ++ 32 :: (w ++ 10 :: rest))).length < n → ∃ l1, follow W file fp n nm (k + 2) ⟨l, []⟩ u a []
      ⟨H, M, 9 :: (cs "password" ++ 32 :: (w ++ 10 :: rest))⟩ = (.ok ⟨l1, [(readToken rest).1]⟩, ⟨put nm (.auth u a w) H, M, (readToken rest).2⟩) := by
    intro k l hn
    obtain ⟨l1, l2, h1, h2⟩ := word_text W hr n l H M (cs "password") w rest (by decide) hw hn
    obtain ⟨l3, _, h3⟩ := token_text W hr H M n rest l2 (by simp at hn; omega)
    unfold follow
    rw [bind_run, h1]
    dsimp only
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl, bind_run, h2]
    dsimp only
    unfold follow
    rw [bind_run, h3]
    dsimp only
    refine ⟨l3, ?_⟩
    have nc : ¬ ((readToken rest).1.any (·.head? = some 35)) = true := by
      revert hrest; generalize (readToken rest).1 = t
      intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl <;> decide
    rw [if_neg nc, if_pos hrest]
    rfl
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  obtain ⟨l1, l2, h1, h2⟩ := word_text W hr (k + 4) l H M (cs "login") u _ (by decide) hu hn
  simp only [List.length_append, List.length_cons] at hn
  suffices h : ∃ l1, follow W file fp (k + 4) nm (k + 3) ⟨l2, []⟩ u [] []
      ⟨H, M, (if a ≠ [] then 9 :: (cs "account" ++ 32 :: (a ++ [10])) else []) ++ 9 :: (cs "password" ++ 32 :: (w ++ 10 :: rest))⟩ =
      (.ok ⟨l1, [(readToken rest).1]⟩, ⟨put nm (.auth u a w) H, M, (readToken rest).2⟩) by
    obtain ⟨l3, h⟩ := h
    refine ⟨l3, ?_⟩
    rw [follow.eq_def]
    dsimp only
    rw [bind_run, h1]
    dsimp only
    rw [if_neg (by decide), if_neg (by decide), if_pos (Or.inl rfl), bind_run, h2]
    exact h
  rcases ha with rfl | ha
  · simp only [ne_eq, not_true_eq_false, ite_false, List.nil_append] at hn ⊢
    exact last (k + 1) l2 (by simp; omega)
  · have : a ≠ [] := ha.1
    simp only [ne_eq, this, not_false_eq_true, ite_true, List.cons_append, List.append_assoc, List.nil_append, List.length_append, List.length_cons] at hn ⊢
    obtain ⟨l3, l4, h3, h4⟩ := word_text W hr (k + 4) l2 H M (cs "account") a (9 :: (cs "password" ++ 32 :: (w ++ 10 :: rest))) (by decide) ha (by simp; omega)
    obtain ⟨l5, h5⟩ := last k l4 (by simp; omega)
    refine ⟨l5, ?_⟩
    rw [follow.eq_def]
    dsimp only
    rw [bind_run, h3]
    dsimp only
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl, bind_run, h4]
    exact h5

omit hr in
theorem text_host (h : PStr) (l a p : PStr) : hostText (h, .auth l a p) = .ok (cs "machine" ++ 32 :: (h ++ 10 :: 9 :: (cs "login" ++ 32 :: (l ++ 10 ::
    ((if a ≠ [] then 9 :: (cs "account" ++ 32 :: (a ++ [10])) else []) ++ 9 :: (cs "password" ++ 32 :: (p ++ [10]))))))) := by
  simp only [hostText, show cs "machine " = cs "machine" ++ [32] by decide, show cs "\n\tlogin " = 10 :: 9 :: (cs "login" ++ [32]) by decide,
    show cs "\taccount " = 9 :: (cs "account" ++ [32]) by decide, show cs "\tpassword " = 9 :: (cs "password" ++ [32]) by decide, show cs "\n" = [10] by decide]
  split <;> simp
theorem hosts_text (n : Nat) (hn5 : 5 ≤ n) (ms : List (Option PStr × List PStr)) (hms : ∀ p ∈ ms, PlainMacro p) (hmd : (ms.map (·.1)).Nodup) :
    ∀ (hs : List (PStr × Entry)) (H : List (PStr × Entry)) (t : PStr) (k : Nat) (lx : Lex) (s : St PStr),
    (∀ p ∈ hs, PlainHost p) → ((H ++ hs).map (·.1)).Nodup → hostTexts hs = .ok t → hs.length + ms.length < k → (t ++ (ms.map macroText).flatten).length < n →
    At W (fp := fp) n lx s H [] (t ++ (ms.map macroText).flatten) → top W file fp n k lx s = (.ok (), ⟨H ++ hs, ms, []⟩)
  | [], H, t, k, lx, s, _, _, ht, hk, hn, hA => by
    simp only [hostTexts, Except.ok.injEq] at ht; subst ht
    simpa using macros_text W hr file n H ms [] k lx s hms (by simpa using hmd) (by simpa using hk) (by simpa using hn) hA
  | _ :: _, _, _, 0, _, _, _, _, _, hk, _, _ => absurd hk (Nat.not_lt_zero _)
  | (nm, e) :: hs, H, t, k + 1, lx, s, hp, hd, ht, hk, hn, ⟨l, hA⟩ => by
    obtain ⟨hnm, u, a, w, he, hu, ha, hw⟩ := hp _ (List.mem_cons_self ..)
    dsimp only at hnm he; subst he
    have hM : ∀ p ∈ H, p.1 ≠ nm := by
      intro p hp e
      simp only [List.map_append, List.map_cons] at hd
      exact (List.nodup_append.1 hd).2.2 p.1 (List.mem_map_of_mem hp) nm (by simp) e
    simp only [hostTexts, text_host, bind, Except.bind] at ht
    cases ht2 : hostTexts hs with
    | error e => rw [ht2] at ht; simp at ht
    | ok t2 =>
      rw [ht2] at ht
      simp only [pure, Except.pure, Except.ok.injEq] at ht
      let rest := t2 ++ (ms.map macroText).flatten
      let ent := 9 :: (cs "login" ++ 32 :: (u ++ 10 :: ((if a ≠ [] then 9 :: (cs "account" ++ 32 :: (a ++ [10])) else []) ++ 9 :: (cs "password" ++ 32 :: (w ++ 10 :: rest)))))
      have ex : t ++ (ms.map macroText).flatten = cs "machine" ++ 32 :: (nm ++ 10 :: ent) := by
        subst ht; simp only [ent, rest]; split <;> simp
      rw [ex] at hA hn
      rw [token_plain (cs "machine") (by decide) 32 (by simp)] at hA
      rw [top_step W file n k lx _ s _ _ hA (by simp; decide)]
      dsimp only [body]
      simp only [List.length_append, List.length_cons] at hn
      obtain ⟨l1, _, h1⟩ := token_text W hr H [] n (nm ++ 10 :: ent) l (by simp only [List.length_append, List.length_cons]; omega)
      rw [if_pos rfl, bind_run, h1, token_plain nm hnm 10 (by simp)]
      dsimp only
      have hrest : (readToken rest).1 ∈ [none, some (cs "machine"), some (cs "default"), some (cs "macdef")] := by
        cases hs with
        | cons q hs =>
          obtain ⟨n2, e2⟩ := q
          obtain ⟨_, u2, a2, w2, he2, _⟩ := hp (n2, e2) (by simp)
          dsimp only at he2; subst he2
          simp only [hostTexts, text_host, bind, Except.bind] at ht2
          split at ht2
          · simp at ht2
          · simp only [pure, Except.pure, Except.ok.injEq] at ht2
            simp only [rest, ← ht2, List.append_assoc, List.cons_append]
            rw [token_plain (cs "machine") (by decide) 32 (by simp)]; simp
        | nil =>
          simp only [hostTexts, Except.ok.injEq] at ht2
          simp only [rest, ← ht2, List.nil_append]
          cases ms with
          | nil => simp [readToken]
          | cons q ms =>
            obtain ⟨⟨n2, e2, _⟩, _⟩ := hms q (by simp)
            obtain ⟨q1, q2⟩ := q
            dsimp only at e2; subst e2
            simp only [List.map_cons, List.flatten_cons, macroText, cs_macdef, List.append_assoc, List.cons_append, List.nil_append]
            rw [token_plain (cs "macdef") (by decide) 32 (by simp)]; simp
      have hh : ∃ l2, host W file fp n (cs "machine") (some nm) ⟨l1, []⟩ ⟨H, [], ent⟩ = (.ok ⟨l2, [(readToken rest).1]⟩, ⟨H ++ [(nm, .auth u a w)], [], (readToken rest).2⟩) := by
        obtain ⟨l2, h2⟩ := entry_text W hr file n l1 (H ++ [(nm, .empty)]) [] nm u a w rest hu ha hw hrest hn5 (by show ent.length < n; omega)
        refine ⟨l2, ?_⟩
        rw [put_last _ _ _ H hM] at h2
        rw [← h2]
        cases nm with
        | nil => exact absurd rfl hnm.1
        | cons c nm =>
          dsimp only [host]
          rw [bind_run]
          dsimp only [setHost]
          rw [put_new _ _ H hM]
      obtain ⟨l2, h2⟩ := hh
      rw [bind_run, h2]
      dsimp only
      have hr2 : rest.length < n := by
        have : rest.length ≤ ent.length := by simp only [ent, List.length_cons, List.length_append]; omega
        omega
      have := hosts_text n hn5 ms hms hmd hs (H ++ [(nm, .auth u a w)]) t2 k ⟨l2, [(readToken rest).1]⟩ ⟨H ++ [(nm, .auth u a w)], [], (readToken rest).2⟩
        (fun p hq => hp p (by simp [hq])) (by simpa using hd) ht2 (by simp at hk; omega) hr2 ⟨l2, rfl⟩
      simpa using this
end

/-- `_parse` of the text that `__repr__` gives makes the same `hosts` and `macros` again, in the same order, from an object without entries. -/
def RoundTripLaw : Prop := ∀ {V F : Type} (W : World PStr V F) (fp : F), Reads W fp →
  ∀ (can : Bool), (∀ s, canCheck W s = (.ok can, s)) →
  ∀ (hosts : List (PStr × Entry)) (macros : List (Option PStr × List PStr)), (∀ p ∈ hosts, PlainHost p) → (∀ p ∈ macros, PlainMacro p) →
    (hosts.map (·.1)).Nodup → (macros.map (·.1)).Nodup →
  ∃ x, reprOf hosts macros = .ok x ∧ ∀ (n : Nat) (file : V), x.length + 5 ≤ n → parse W n file fp false ⟨[], [], x⟩ = (.ok (), ⟨hosts, macros, []⟩)
theorem hostTexts_ok : ∀ hs : List (PStr × Entry), (∀ p ∈ hs, PlainHost p) → ∃ t, hostTexts hs = .ok t ∧ hs.length ≤ t.length
  | [], _ => ⟨[], rfl, by simp⟩
  | (nm, e) :: hs, h => by
    obtain ⟨_, u, a, w, he, _⟩ := h _ (List.mem_cons_self ..)
    dsimp only at he; subst he
    obtain ⟨t, h1, h2⟩ := hostTexts_ok hs fun p hp => h p (by simp [hp])
    refine ⟨_, by simp only [hostTexts, text_host, h1, bind, Except.bind, pure, Except.pure]; rfl, ?_⟩
    simp only [List.length_append, List.length_cons]; omega
theorem macros_len : ∀ ms : List (Option PStr × List PStr), ms.length ≤ (ms.map macroText).flatten.length
  | [] => by simp
  | (m, l) :: ms => by
    have := macros_len ms
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons, macroText, show (cs "\n").length = 1 by decide]; omega
theorem roundTripLaw_proven : RoundTripLaw := by
  intro V F W fp hr can hcan hosts macros hh hm hhd hmd
  obtain ⟨t, h1, h2⟩ := hostTexts_ok hosts hh
  refine ⟨t ++ (macros.map macroText).flatten, by simp only [reprOf, h1, bind, Except.bind, pure, Except.pure], fun n file hn => ?_⟩
  have hl := macros_len macros
  simp only [List.length_append] at hn
  obtain ⟨l, _, hA⟩ := token_text W hr [] [] n (t ++ (macros.map macroText).flatten) 1 (by rw [List.length_append]; omega)
  have := hosts_text W hr file n (by omega) macros hm hmd hosts [] t n lexInit _ hh (by simpa using hhd) h1 (by omega) (by rw [List.length_append]; omega) ⟨l, hA⟩
  unfold parse
  rw [bind_run, this]
  dsimp only
  rw [bind_run, hcan]
  cases can <;> rfl
end PyLean.CoreLibs.NetrcMod
