import PyLean.CoreLibs.ValMod.Words
import PyLean.TextLibs.UrlSpecQuote

/-! `join_header_words`, Lib/http/cookiejar.py:434-459, and what `split_header_words` reads of its text -/

namespace PyLean.CoreLibs.ValMod.Wo

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.NetMod
open PyLean.CoreLibs.EmailMod (overE)
open PyLean.CoreLibs.Cli (raise cs bind_run pure_run raise_run)

abbrev joinT (sep : T) (l : List T) : T := TextLibs.Url.joinWith sep l
/-- ``[!#$%&'*+\-.^_`|~0-9A-Za-z]`` -/
def isJt (c : Nat) : Bool := (cs "!#$%&'*+-.^_`|~0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz").contains c
def jtM (t : T) : V := if t ≠ [] ∧ t.all isJt = true then .mat t 0 t.length [] else .none
/-- `HEADER_JOIN_ESCAPE_RE.sub(r"\\\1", t)`: a backslash before each quote and each backslash -/
def escq (t : T) : T := t.flatMap fun c => if c = 34 ∨ c = 92 then [92, c] else [c]
structure Jo where
  outer : List V
  inner : List V
  heads : Option (List T)
  attr : Option (List T)
def joT (n : String) (a : List V) : Option (M Jo V V) := match n, a with
  | "[]", [] => some fun s => match s.heads with | none => (.ok (.name "headers"), { s with heads := some [] }) | some _ => (.ok (.name "attr"), { s with attr := some [] })
  | "iter(_)", [.lst l] => some fun s => match s.attr with | none => (.ok (.name "lists"), { s with outer := l }) | some _ => (.ok (.name "pairs"), { s with inner := l })
  | "HEADER_JOIN_TOKEN_RE.fullmatch(_)", [.str t] => some (pure (jtM t))
  | "HEADER_JOIN_ESCAPE_RE.sub(_, _)", [.str _, .str t] => some (pure (.str (escq t)))
  | "'\"%s\"' % _", [.str t] => some (pure (.str (34 :: (t ++ [34]))))
  | "'%s=%s' % (_, _)", [.str t, .str u] => some (pure (.str (t ++ 61 :: u)))
  | "_.append(_)", [.name "attr", .str t] => some fun s => match s.attr with | some l => (.ok .none, { s with attr := some (l ++ [t]) }) | none => unmodelled s
  | "_.append(_)", [.name "headers", .str t] => some fun s => match s.heads with | some l => (.ok .none, { s with heads := some (l ++ [t]) }) | none => unmodelled s
  | "'; '.join(_)", [.name "attr"] => some fun s => match s.attr with | some l => (.ok (.str (joinT (cs "; ") l)), s) | none => unmodelled s
  | "', '.join(_)", [.name "headers"] => some fun s => match s.heads with | some l => (.ok (.str (joinT (cs ", ") l)), s) | none => unmodelled s
  | _, _ => none
def Wjo : World Jo V := { vW joT cmps with
  truth := fun v s => match v with | .name "attr" => (match s.attr with | some l => (.ok !l.isEmpty, s) | none => unmodelled s) | v => (.ok (truthV v), s)
  next := fun v s => match v with
    | .name "lists" => (match s.outer with | x :: r => (.ok (some x), { s with outer := r }) | [] => (.ok none, s))
    | _ => (match s.inner with | x :: r => (.ok (some x), { s with inner := r }) | [] => (.ok none, s)) }
section
variable (t u : T) (o i : List V) (l a : List T) (h : Option (List T)) (v : V)
@[vrun ↓] theorem jo_new0 : Wjo.call "[]" [] ⟨o, i, none, h⟩ = (.ok (.name "headers"), ⟨o, i, some [], h⟩) := rfl
@[vrun ↓] theorem jo_new : Wjo.call "[]" [] ⟨o, i, some l, h⟩ = (.ok (.name "attr"), ⟨o, i, some l, some []⟩) := rfl
@[vrun] theorem jo_full : Wjo.call "HEADER_JOIN_TOKEN_RE.fullmatch(_)" [.str t] = pure (jtM t) := rfl
@[vrun] theorem jo_esc : Wjo.call "HEADER_JOIN_ESCAPE_RE.sub(_, _)" [.str u, .str t] = pure (.str (escq t)) := rfl
@[vrun] theorem jo_quo : Wjo.call "'\"%s\"' % _" [.str t] = pure (.str (34 :: (t ++ [34]))) := rfl
@[vrun] theorem jo_eq : Wjo.call "'%s=%s' % (_, _)" [.str t, .str u] = pure (.str (t ++ 61 :: u)) := rfl
@[vrun ↓] theorem jo_app : Wjo.call "_.append(_)" [.name "attr", .str t] ⟨o, i, h, some a⟩ = (.ok .none, ⟨o, i, h, some (a ++ [t])⟩) := rfl
@[vrun ↓] theorem jo_app2 : Wjo.call "_.append(_)" [.name "headers", .str t] ⟨o, i, some l, h⟩ = (.ok .none, ⟨o, i, some (l ++ [t]), h⟩) := rfl
@[vrun ↓] theorem jo_join : Wjo.call "'; '.join(_)" [.name "attr"] ⟨o, i, h, some a⟩ = (.ok (.str (joinT (cs "; ") a)), ⟨o, i, h, some a⟩) := rfl
@[vrun ↓] theorem jo_join2 : Wjo.call "', '.join(_)" [.name "headers"] ⟨o, i, some l, h⟩ = (.ok (.str (joinT (cs ", ") l)), ⟨o, i, some l, h⟩) := rfl
@[vrun ↓] theorem jo_attr : Wjo.truth (.name "attr") ⟨o, i, h, some a⟩ = (.ok !a.isEmpty, ⟨o, i, h, some a⟩) := rfl
@[vrun] theorem jo_tn : Wjo.truth .none = pure false := rfl
@[vrun] theorem jo_tm (x y : Nat) (g : List V) : Wjo.truth (.mat t x y g) = pure true := rfl
@[vrun] theorem jo_none : Wjo.none = .none := rfl
@[vrun] theorem jo_isNone : Wjo.isNone v = isNoneV v := id rfl
@[vrun] theorem jo_s (n : String) : World.s Wjo n = .str (cs n) := rfl
@[vrun] theorem jo_items : Wjo.items v = itemsV v := rfl
end
/-- A name, `name=value` for a value that is a token, else `name="value"` with a backslash before each quote and backslash -/
def showP (p : T × Option T) : T := match p.2 with | none => p.1 | some v => if v ≠ [] ∧ v.all isJt = true then p.1 ++ 61 :: v else p.1 ++ 61 :: 34 :: (escq v ++ [34])
def joinText (ls : List (List (T × Option T))) : T := joinT (cs ", ") ((ls.filter (· ≠ [])).map fun l => joinT (cs "; ") (l.map showP))
theorem join_v (n : Nat) (ls : List (List (T × Option T))) (hn : ls.length < n) (hl : ∀ l ∈ ls, l.length < n) :
    ∃ s', joinHeaderWords Wjo n (.lst (ls.map lV)) ⟨[], [], none, none⟩ = (.ok (.str (joinText ls)), s') := by
  unfold joinHeaderWords
  run []
  generalize hR : overE Wjo n _ _ _ _ _ = R
  have key : R.1 = .ok () ∧ R.2.heads = some ((ls.filter (· ≠ [])).map fun l => joinT (cs "; ") (l.map showP)) := by
    rw [← hR]
    refine for_rel (G := List V × Option (List T) × Option (List T)) Wjo (.lst (ls.map lV)) (.name "lists") ⟨[], [], some [], none⟩ (fun l g => ⟨l, g.1, g.2.1, g.2.2⟩) (ls.map lV) ([], some [], none) rfl (fun _ _ _ => rfl) (fun _ => rfl) _ _
      (fun l _ g => ∃ (ys o : List (List (T × Option T))), l = ys.map lV ∧ (∀ x ∈ ys, x.length < n) ∧ g.2.1 = some ((o.filter (· ≠ [])).map fun l => joinT (cs "; ") (l.map showP)) ∧ o ++ ys = ls)
      (fun r s => r = .ok () ∧ s.heads = some ((ls.filter (· ≠ [])).map fun l => joinT (cs "; ") (l.map showP))) ?_ ?_ n (by simpa using hn) () ⟨ls, [], rfl, hl, rfl, rfl⟩
    · rintro _ ⟨g1, g2, g3⟩ x r ⟨ys, o, h1, h2, h3, h4⟩
      cases ys with
      | nil => cases h1
      | cons y ys =>
        injection h1 with h1 h5; subst h1 h5
        dsimp only at h3; subst h3
        run []
        generalize hR2 : overE Wjo n _ _ _ _ _ = R2
        generalize hH : List.map (fun l => joinT (cs "; ") (l.map showP)) (o.filter (· ≠ [])) = H at hR2
        have hw : ∃ (v : V × V), R2.1 = .ok v ∧ R2.2 = ⟨ys.map lV, [], some H, some (y.map showP)⟩ := by
          rw [← hR2]
          refine for_rel (G := List T) Wjo (lV y) (.name "pairs") ⟨ys.map lV, g1, some H, some []⟩ (fun l g => ⟨ys.map lV, l, some H, some g⟩) (y.map pV) [] rfl (fun _ _ _ => rfl) (fun _ => rfl) _ _
            (fun l _ g => ∃ (zs p : List (T × Option T)), l = zs.map pV ∧ g = p.map showP ∧ p ++ zs = y)
            (fun r s => ∃ (v : V × V), r = .ok v ∧ s = ⟨ys.map lV, [], some H, some (y.map showP)⟩) ?_ ?_ n (by simpa using h2 y (by simp)) (V.none, V.none) ⟨y, [], rfl, rfl, rfl⟩
          · rintro ⟨b1, b2⟩ g x r ⟨zs, p, h5, rfl, h7⟩
            cases zs with
            | nil => cases h5
            | cons z zs =>
              injection h5 with h5 h6; subst h5 h6
              obtain ⟨nm, v⟩ := z
              cases v with
              | none =>
                run2 [pV]
                exact ⟨_, rfl, zs, p ++ [(nm, none)], rfl, by simp [showP], by simp [← h7]⟩
              | some v =>
                by_cases hv : v ≠ [] ∧ v.all isJt = true
                · have e : jtM v = .mat v 0 v.length [] := ite_eq_left hv
                  run2 [pV, e]
                  exact ⟨_, rfl, zs, p ++ [(nm, some v)], rfl, by simp only [List.map_append, List.map_cons, List.map_nil, showP, ite_eq_left hv], by simp [← h7]⟩
                · have e : jtM v = .none := ite_eq_right hv
                  run2 [pV, e]
                  exact ⟨_, rfl, zs, p ++ [(nm, some v)], rfl, by simp only [List.map_append, List.map_cons, List.map_nil, showP, ite_eq_right hv], by simp [← h7]⟩
          · rintro ⟨b1, b2⟩ g ⟨zs, p, h5, rfl, h7⟩
            cases zs with
            | cons _ _ => cases h5
            | nil => rw [List.append_nil] at h7; subst h7; exact ⟨_, rfl, rfl⟩
        obtain ⟨v, h5, h6⟩ := hw
        rcases R2 with ⟨r2, s2⟩
        dsimp only at h5 h6; subst h5 h6
        by_cases hy : y = []
        · subst hy
          have b1 : (!(([] : List (T × Option T)).map showP).isEmpty) = false := rfl
          run2 [b1]
          exact ⟨(_, _, _), rfl, ys, o ++ [[]], rfl, fun x hx => h2 x (by simp [hx]), by simp [← hH], by simp [← h4]⟩
        · have b1 : (!(y.map showP).isEmpty) = true := by cases y with | nil => exact absurd rfl hy | cons _ _ => rfl
          run2 [b1]
          exact ⟨(_, _, _), rfl, ys, o ++ [y], rfl, fun x hx => h2 x (by simp [hx]), by simp [← hH, hy], by simp [← h4]⟩
    · rintro _ ⟨g1, g2, g3⟩ ⟨ys, o, h1, h2, h3, h4⟩
      cases ys with
      | cons y ys => cases h1
      | nil => rw [List.append_nil] at h4; subst h4; exact ⟨rfl, h3⟩
  rcases R with ⟨r, ⟨o, i, h, a⟩⟩
  dsimp only at key
  obtain ⟨rfl, rfl⟩ := key
  run2 []
  exact ⟨_, rfl⟩

/-! ### split of join -/

theorem escq_quo (t : T) : Quo (escq t) t := by
  induction t with
  | nil => exact .nil
  | cons c t ih =>
    unfold escq at ih ⊢; rw [List.flatMap_cons]
    by_cases h : c = 34 ∨ c = 92
    · rw [ite_eq_left h]; exact .esc (by omega) ih
    · rw [ite_eq_right h]; exact .char (by omega) (by omega) ih
theorem jt_facts {c : Nat} (h : isJt c = true) : isVal c = true ∧ c ≠ 34 ∧ isSpace c = false := by
  have : ∀ c ∈ cs "!#$%&'*+-.^_`|~0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz", isVal c = true ∧ c ≠ 34 ∧ isSpace c = false := by decide
  exact this c (by unfold isJt at h; simpa using h)
/-- What may follow a pair: nothing, a semicolon or a comma -/
def Stop (r : T) : Prop := r = [] ∨ r.head? = some 59 ∨ r.head? = some 44
theorem stop_eq {r e s : T} (h : Stop r) (h1 : r = e ++ s) : ¬Eq1 e s := by
  rintro ⟨a, b, rfl, h2, -, -⟩
  subst h1
  cases a with
  | nil => rcases h with h | h | h <;> simp at h
  | cons c a => have := h2 c (by simp); rcases h with h | h | h <;> simp at h <;> subst h <;> revert this <;> decide
theorem show_first (p : T × Option T) (hn : p.1 ≠ []) (ht : ∀ c ∈ p.1, isTok c = true) (a r : T) (ha : ∀ c ∈ a, isSpace c = true) (hr : Stop r) : First (a ++ (showP p ++ r)) (.pair p.1 p.2) r := by
  obtain ⟨nm, v⟩ := p
  dsimp only at hn ht
  have e61 : ∀ x : T, (∀ c, x.head? = some c → isSpace c = false) → Eq1 [61] x := fun x hx => ⟨[], [], rfl, by simp, by simp, hx⟩
  have h61 : ∀ (x : T) (c : Nat), (61 :: x).head? = some c → isTok c = false := fun x c hc => by simp at hc; subst hc; decide
  have hs : ∀ {c : Nat}, r.head? = some c → c = 59 ∨ c = 44 := fun {c} hc => by rcases hr with h | h | h <;> rw [h] at hc <;> simp at hc <;> omega
  cases v with
  | none =>
    exact .pair ha hn ht (fun c hc => by rcases hs hc with rfl | rfl <;> decide) (.lone fun e s h => stop_eq hr h)
  | some v =>
    unfold showP; dsimp only
    by_cases hv : v ≠ [] ∧ v.all isJt = true
    · rw [ite_eq_left hv, List.append_assoc, List.cons_append]
      have hall := List.all_eq_true.1 hv.2
      refine .pair ha hn ht (h61 _) (Val.plain (e := [61]) (e61 _ ?_) (fun c hc => (jt_facts (hall c hc)).1) (fun c hc => by rcases hs hc with rfl | rfl <;> decide) ?_)
      · intro c hc
        cases v with
        | nil => exact absurd rfl hv.1
        | cons d v => simp at hc; subst hc; exact (jt_facts (hall _ (by simp))).2.2
      · intro q w s h
        cases v with
        | nil => exact absurd rfl hv.1
        | cons d v => injection h with h; exact absurd h (jt_facts (hall _ (by simp))).2.1
    · rw [ite_eq_right hv]
      have := First.pair (a := a) (n := nm) ha hn ht (h61 _) (Val.quoted (e := [61]) (q := escq v) (v := v) (r := r) (e61 _ (by intro c hc; simp at hc; subst hc; decide)) (escq_quo v))
      simpa using this
theorem joinW_cons (sep a : T) (l : List T) (h : l ≠ []) : joinT sep (a :: l) = a ++ (sep ++ joinT sep l) := by
  cases l with
  | nil => exact absurd rfl h
  | cons b l => simp [joinT, TextLibs.Url.joinWith]
theorem reads_pairs (l : List (T × Option T)) (hl : l ≠ []) (hp : ∀ p ∈ l, p.1 ≠ [] ∧ ∀ c ∈ p.1, isTok c = true) (a r : T) (ha : ∀ c ∈ a, isSpace c = true) (hr : Stop r) (k : List Item) (hk : Reads r k) :
    ∃ is, Reads (a ++ (joinT (cs "; ") (l.map showP) ++ r)) is ∧ ∀ cur, bunch is cur = bunch k (cur ++ l) := by
  induction l generalizing a with
  | nil => exact absurd rfl hl
  | cons p l ih =>
    have hne : ∀ x : T, a ++ (showP p ++ x) ≠ [] := by
      intro x h
      have h1 := (hp p (by simp)).1
      have : (a ++ (showP p ++ x)).length = 0 := by rw [h]; rfl
      have h2 : 0 < p.1.length := List.length_pos_iff.2 h1
      have h3 : p.1.length ≤ (showP p).length := by unfold showP; split <;> (try split) <;> simp
      simp only [List.length_append] at this; omega
    obtain ⟨q1, q2⟩ := hp p (by simp)
    by_cases h : l = []
    · subst h
      refine ⟨.pair p.1 p.2 :: k, .cons (hne r) (show_first p q1 q2 a r ha hr) hk, fun cur => rfl⟩
    · obtain ⟨is, h1, h2⟩ := ih h (fun p hp' => hp p (by simp [hp'])) [32] (by decide)
      rw [List.map_cons, joinW_cons _ _ _ (by simpa using h)]
      have e : a ++ (showP p ++ (cs "; " ++ joinT (cs "; ") (l.map showP)) ++ r) = a ++ (showP p ++ (59 :: ([32] ++ (joinT (cs "; ") (l.map showP) ++ r)))) := by simp [cs]
      rw [e]
      generalize hw : joinT (cs "; ") (l.map showP) ++ r = w at h1 ⊢
      have hw1 : ∃ c w', w = c :: w' ∧ isTok c = true := by
        cases l with
        | nil => exact absurd rfl h
        | cons p2 l =>
          obtain ⟨q3, q4⟩ := hp p2 (by simp)
          obtain ⟨n2, v2⟩ := p2
          cases n2 with
          | nil => exact absurd rfl q3
          | cons c n2 =>
            refine ⟨c, w.tail, ?_, q4 c (by simp)⟩
            rw [← hw]
            by_cases hl2 : l = []
            · subst hl2; cases v2 <;> simp [joinT, TextLibs.Url.joinWith, showP]; split <;> rfl
            · rw [List.map_cons, joinW_cons _ _ _ (by simpa using hl2)]; cases v2 <;> simp [showP]; split <;> rfl
      obtain ⟨c, w', rfl, hc⟩ := hw1
      have hread2 : Reads (c :: w') is := by
        cases h1 with
        | cons h3 h4 h5 =>
          have e1 := next_of h4
          have e2 : Item × T := next (c :: w')
          have : next ([32] ++ c :: w') = next (c :: w') := by
            unfold next tokM valOf; rfl
          rw [this] at e1
          have h6 := next_is (c :: w') (by simp)
          rw [e1] at h6; exact .cons (by simp) h6 h5
      refine ⟨.pair p.1 p.2 :: .junk :: is, .cons (hne _) (show_first p q1 q2 a _ ha (.inr (.inl rfl))) (.cons (by simp) ?_ hread2), fun cur => ?_⟩
      · exact First.junk (j := [59, 32]) (r := c :: w') (by simp) (by decide) (by intro d hd; simp at hd; subst hd; have := tok_facts hc; simp [isJunk, this]) (.inr (.inl (by simp)))
      · show bunch is (cur ++ [(p.1, p.2)]) = _; rw [h2]; simp
theorem reads_join (ls : List (List (T × Option T))) (hl : ∀ l ∈ ls, l ≠ []) (hp : ∀ l ∈ ls, ∀ p ∈ l, p.1 ≠ [] ∧ ∀ c ∈ p.1, isTok c = true) (a : T) (ha : ∀ c ∈ a, isSpace c = true) (hls : ls ≠ []) :
    ∃ is, Reads (a ++ joinT (cs ", ") (ls.map fun l => joinT (cs "; ") (l.map showP))) is ∧ bunch is [] = ls := by
  induction ls generalizing a with
  | nil => exact absurd rfl hls
  | cons l ls ih =>
    by_cases h : ls = []
    · subst h
      obtain ⟨is, h1, h2⟩ := reads_pairs l (hl l (by simp)) (hp l (by simp)) a [] ha (.inl rfl) [] .nil
      rw [List.append_nil] at h1
      exact ⟨is, h1, by rw [h2]; simp [bunch, hl l (by simp)]⟩
    · obtain ⟨is, h1, h2⟩ := ih (fun l h => hl l (by simp [h])) (fun l h => hp l (by simp [h])) [32] (by decide) h
      obtain ⟨is2, h3, h4⟩ := reads_pairs l (hl l (by simp)) (hp l (by simp)) a (44 :: ([32] ++ joinT (cs ", ") (ls.map fun l => joinT (cs "; ") (l.map showP)))) ha (.inr (.inr rfl)) (.comma :: is) (.cons (by simp) (First.comma (a := []) (by simp)) h1)
      refine ⟨is2, ?_, ?_⟩
      · rw [List.map_cons, joinW_cons _ _ _ (by simpa using h)]; simpa [cs] using h3
      · rw [h4]; show (if [] ++ l = [] then _ else _) = _; rw [List.nil_append, ite_eq_right (hl l (by simp)), h2]
/-- `split_header_words([join_header_words(ls)])` is `ls` without its empty lists, for names that are tokens and any values. -/
theorem split_join (ls : List (List (T × Option T))) (hp : ∀ l ∈ ls, ∀ p ∈ l, p.1 ≠ [] ∧ ∀ c ∈ p.1, isTok c = true) :
    ∃ is, Reads (joinText ls) is ∧ bunch is [] = ls.filter (· ≠ []) := by
  unfold joinText
  by_cases h : ls.filter (· ≠ []) = []
  · rw [h]; exact ⟨[], .nil, rfl⟩
  · exact reads_join _ (fun l hl => by simpa using (List.mem_filter.1 hl).2) (fun l hl => hp l (List.mem_filter.1 hl).1) [] (by simp) h
end PyLean.CoreLibs.ValMod.Wo
