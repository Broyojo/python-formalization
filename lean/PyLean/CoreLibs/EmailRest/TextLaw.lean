import PyLean.CoreLibs.EmailRest.ContentLaw

/-! `_encode_text` can be undone: the payload, decoded by its encoding and by the charset, is the lines of the text. -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.EmailRest

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.Cli (raise tryX bind_run pure_run raise_run cs)

/-- A codec that writes one character after the other, `\n` and `\r` as they are, and these two bytes for nothing else, as utf-8 and latin-1 do -/
structure Plain (e : Nat → T) (dec : T → T) : Prop where
  back : ∀ t, dec (t.flatMap e) = t
  lf : e 10 = [10]
  cr : e 13 = [13]
  other : ∀ c, c ≠ 10 → c ≠ 13 → ∀ b ∈ e c, b ≠ 10 ∧ b ≠ 13
/-- Is `x` free of line ends? -/
def NoEnd (x : T) : Prop := ∀ b ∈ x, b ≠ 10 ∧ b ≠ 13
/-- The payload `p` decoded by the encoding `c` -/
def undo (unqp unb64 : T → T) (c : String) (p : T) : T := if c = "quoted-printable" then unqp p else if c = "base64" then unb64 p else p
/-- For every charset that is `Plain`, every text and policy with `linesep` `\n` or `\r\n`, and `cte` None or one of the four names: `_encode_text` gives an encoding, the one that was asked for, and a payload; the payload decoded by the encoding and by the charset is the lines of the text (they end at `\n`, `\r\n` or `\r`), each with `\n` after it, or each with the `linesep`. Only for `7bit` and a text that is not ascii it is a UnicodeDecodeError. The conditions on the limit, base64 and quoted-printable are those of `PicksOf`; what they write can be read, where quoted-printable gives `\n` for either line end. -/
def TextBackOf (f : ∀ {U O : Type}, World U O → Nat → O × O × O × O → M U O O) : Prop := ∀ (K : Enc) (e : Nat → T) (dec unqp unb64 : T → T) (text charset : T) (cte : Option String) (n : Nat) (s : T),
  Plain e dec → (∀ t, K.enc charset t = t.flatMap e) → K.split = bLines [] → K.enc (cs "ascii") K.linesep = K.linesep → (K.linesep = [10] ∨ K.linesep = [13, 10]) →
  (∀ i, K.max = some i → 0 ≤ i) → (K.split (K.enc charset text)).length < n →
  (∀ t, Within K.lim 0 (K.qp t K.lim)) → (∀ t, Within K.lim 0 (K.b64 t (some K.lim))) → (∀ t w, (K.b64 t w).any (· ≥ 128) = false) →
  (∀ t w, unb64 (K.b64 t w) = t) → (∀ l sep, (∀ x ∈ l, NoEnd x) → sep = [10] ∨ sep = [13, 10] → unqp (K.qp (joinB sep l ++ sep) K.lim) = joinB [10] l ++ [10]) →
  (∀ c, cte = some c → c = "7bit" ∨ c = "8bit" ∨ c = "quoted-printable" ∨ c = "base64") →
  let r := (f (encOut K).W n (.str text, .str charset, (match cte with | some c => .str (cs c) | none => .none), .obj "policy") ⟨s, []⟩).1
  let l := bLines [] text
  (∃ c p, r = .ok (.tup [.str (cs c), .str p]) ∧ (∀ c', cte = some c' → c = c') ∧ (dec (undo unqp unb64 c p) = joinB [10] l ++ [10] ∨ dec (undo unqp unb64 c p) = joinB K.linesep l ++ K.linesep)) ∨
  (cte = some "7bit" ∧ (text.flatMap e).any (· ≥ 128) = true ∧ r = .error (.exc "UnicodeDecodeError" []))
def TextBackLaw : Prop := TextBackOf encodeText

section
variable {e : Nat → T} {dec : T → T} (P : Plain e dec)
include P
theorem Plain.ne (c : Nat) : e c ≠ [] := by
  intro h
  have h1 := P.back [c]; have h0 := P.back []
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, h] at h1 h0
  rw [h0] at h1; cases h1
omit P in
theorem bLines_skip : ∀ (x cur r : T), NoEnd x → bLines cur (x ++ r) = bLines (cur ++ x) r
  | [], cur, r, _ => by simp
  | c :: x, cur, r, h => by
    have hc := h c (by simp)
    have : bLines cur (c :: (x ++ r)) = bLines (cur ++ [c]) (x ++ r) := by
      rw [bLines]
      · simp [hc.1, hc.2]
      · intro r' h1 _; exact hc.2 h1
    rw [List.cons_append, this, bLines_skip x _ r fun b hb => h b (by simp [hb])]; simp
theorem lines_enc (t cur : T) : bLines (cur.flatMap e) (t.flatMap e) = (bLines cur t).map (·.flatMap e) := by
  induction cur, t using bLines.induct with
  | case1 => simp [bLines]
  | case2 cur h =>
    have h : cur ≠ [] := fun e => h e
    have : cur.flatMap e ≠ [] := by
      cases cur with
      | nil => exact absurd rfl h
      | cons c r => simp [P.ne c]
    rw [bLines.eq_2 _ h]
    rw [List.flatMap_nil, bLines.eq_2 _ this]; rfl
  | case3 cur r ih =>
    simp only [List.flatMap_cons, P.cr, P.lf, List.cons_append, List.nil_append]
    rw [bLines, bLines]; simpa using ih
  | case4 cur c r hne hc ih =>
    have he : e c = [c] := by rcases hc with rfl | rfl; exact P.lf; exact P.cr
    have h2 : ∀ r', c = 13 → r.flatMap e = 10 :: r' → False := by
      intro r' h1 h3
      cases r with
      | nil => cases h3
      | cons d r2 =>
        by_cases hd : d = 10
        · exact hne r2 h1 (by rw [hd])
        · by_cases hd3 : d = 13
          · rw [List.flatMap_cons, hd3, P.cr] at h3; cases h3
          · have hn := P.ne d; have ho := P.other d hd hd3
            rw [List.flatMap_cons] at h3
            cases hx : e d with
            | nil => exact hn hx
            | cons b x => rw [hx] at h3 ho; exact (ho b (by simp)).1 (by injection h3)
    rw [List.flatMap_cons, he, List.singleton_append, bLines, bLines, ite_eq_left hc, ite_eq_left hc, List.map_cons]
    · congr 1
    · exact hne
    · exact h2
  | case5 cur c r hne hc ih =>
    have hc' : c ≠ 10 ∧ c ≠ 13 := ⟨fun h => hc (.inl h), fun h => hc (.inr h)⟩
    rw [List.flatMap_cons, bLines_skip _ _ _ (P.other c hc'.1 hc'.2)]
    have : bLines cur (c :: r) = bLines (cur ++ [c]) r := by
      rw [bLines]
      · simp [hc'.1, hc'.2]
      · intro r' h1 _; exact hc'.2 h1
    rw [this, ← ih]; simp
theorem join_enc {sep : T} (hs : sep.flatMap e = sep) : ∀ l : List T, joinB sep (l.map (·.flatMap e)) = (joinB sep l).flatMap e
  | [] => rfl
  | [x] => rfl
  | x :: y :: r => by
    show x.flatMap e ++ sep ++ joinB sep ((y :: r).map (·.flatMap e)) = (x ++ sep ++ joinB sep (y :: r)).flatMap e
    rw [join_enc hs (y :: r), List.flatMap_append, List.flatMap_append, hs]
theorem dec_join {sep : T} (hs : sep.flatMap e = sep) (t : T) : dec (joinB sep (bLines [] (t.flatMap e)) ++ sep) = joinB sep (bLines [] t) ++ sep := by
  have := lines_enc P t []
  rw [List.flatMap_nil] at this
  rw [this, join_enc P hs]
  conv => lhs; rw [← hs]
  rw [hs, show (joinB sep (bLines [] t)).flatMap e ++ sep = (joinB sep (bLines [] t) ++ sep).flatMap e by rw [List.flatMap_append, hs], P.back]
end
theorem bLines_clean (cur t : T) : NoEnd cur → ∀ x ∈ bLines cur t, NoEnd x := by
  induction cur, t using bLines.induct with
  | case1 => intro _ x hx; simp [bLines] at hx
  | case2 cur h => intro hc x hx; rw [bLines.eq_2 _ (fun e => h e)] at hx; simp at hx; rw [hx]; exact hc
  | case3 cur r ih =>
    intro hc x hx; rw [bLines] at hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hc
    · exact ih (by intro b hb; cases hb) x hx
  | case4 cur c r hne hc ih =>
    intro hn x hx; rw [bLines, ite_eq_left hc] at hx
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact hn
      · exact ih (by intro b hb; cases hb) x hx
    · exact hne
  | case5 cur c r hne hc ih =>
    intro hn x hx; rw [bLines, ite_eq_right hc] at hx
    · refine ih ?_ x hx
      intro b hb; rcases List.mem_append.1 hb with hb | hb
      · exact hn b hb
      · simp at hb; subst hb; exact ⟨fun h => hc (.inl h), fun h => hc (.inr h)⟩
    · exact hne
theorem by7 (K : Enc) (l : List T) (m : Val) (u : Store T) : encodeBy (encOut K).W (.lst (l.map .str)) (sepV K) m (.str (cs "7bit")) u =
    (if (K.normal l).any (· ≥ 128) = true then (.error (.exc "UnicodeDecodeError" []), u) else (.ok (pairV "7bit" (K.normal l)), u)) := by
  have e : encodeBy (encOut K).W (.lst (l.map .str)) (sepV K) m (.str (cs "7bit")) u = (do
      let y ← (encOut K).W.call "_.decode(_)" [.str (K.normal l), (encOut K).W.s "ascii"]
      return Val.tup [.str (cs "7bit"), y]) u := by rw [normal_eq]; rfl
  rw [e, bind_run]
  by_cases h : (K.normal l).any (· ≥ 128) = true
  · rw [dec_err K h, ite_eq_left h]
  · rw [dec_ok K (by simpa using h), ite_eq_right h]; rfl
theorem by8 (K : Enc) (l : List T) (m : Val) (u : Store T) : encodeBy (encOut K).W (.lst (l.map .str)) (sepV K) m (.str (cs "8bit")) u = (.ok (pairV "8bit" (K.normal l)), u) := by
  rw [normal_eq]; rfl
theorem joinB_any : ∀ l : List T, (joinB [10] l).any (· ≥ 128) = l.any (·.any (· ≥ 128))
  | [] => rfl
  | [x] => by simp [joinB]
  | x :: y :: r => by
    show (x ++ [10] ++ joinB [10] (y :: r)).any _ = _
    rw [List.any_append, List.any_append, joinB_any (y :: r)]; simp
theorem bLines_any (cur t : T) : (bLines cur t).any (·.any (· ≥ 128)) = (cur ++ t).any (· ≥ 128) := by
  induction cur, t using bLines.induct with
  | case1 => rfl
  | case2 cur h => rw [bLines.eq_2 _ (fun e => h e)]; simp
  | case3 cur r ih => rw [bLines, List.any_cons, ih]; simp [List.any_append]
  | case4 cur c r hne hc ih =>
    rw [bLines, ite_eq_left hc, List.any_cons, ih]
    · rcases hc with rfl | rfl <;> simp [List.any_append]
    · exact hne
  | case5 cur c r hne hc ih =>
    rw [bLines, ite_eq_right hc, ih]
    · simp [List.any_append]
    · exact hne
theorem textBackLaw_proven : TextBackLaw := by
  intro K e dec unqp unb64 text charset cte n s P he hsp hse hs hi hn hq hb ha h64 hqp hc r l
  have hs' : K.linesep.flatMap e = K.linesep := by rcases hs with h | h <;> rw [h] <;> simp [P.lf, P.cr]
  have hL : K.split (K.enc charset text) = bLines [] (text.flatMap e) := by rw [hsp, he]
  have hcl : ∀ x ∈ K.split (K.enc charset text), NoEnd x := by rw [hL]; exact bLines_clean _ _ (by intro b hb; cases hb)
  have d1 : dec (K.normal (K.split (K.enc charset text))) = joinB [10] l ++ [10] := by
    unfold Enc.normal; rw [hL]; exact dec_join P (by simp [P.lf]) text
  have d2 : dec (K.embedded (K.split (K.enc charset text))) = joinB K.linesep l ++ K.linesep := by
    unfold Enc.embedded; rw [hL, hse]; exact dec_join P hs' text
  have q1 : unqp (K.qp (K.normal (K.split (K.enc charset text))) K.lim) = K.normal (K.split (K.enc charset text)) := hqp _ [10] hcl (.inl rfl)
  have q2 : unqp (K.qp (K.embedded (K.split (K.enc charset text))) K.lim) = K.normal (K.split (K.enc charset text)) := by unfold Enc.embedded; rw [hse]; exact hqp _ _ hcl hs
  cases cte with
  | none =>
    left
    obtain ⟨c, p, h, -, hk⟩ := picksLaw_proven K text charset n s hi hn hq hb ha
    refine ⟨c, p, h, (fun c' (h' : none = some c') => nomatch h'), ?_⟩
    rcases hk with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl d1
    · exact .inl d1
    · left; show dec (unqp _) = _; rw [q1, d1]
    · left; show dec (unqp _) = _; rw [q2, d1]
    · right; show dec (unb64 _) = _; rw [h64, d2]
  | some c =>
    obtain ⟨m, hl, e1⟩ := encodeText_run K text charset (.str (cs c)) n s
    rw [ite_eq_left (show (encOut K).W.isNone (Val.str (cs c)) = false from rfl)] at e1
    have hr : r = (encodeBy (encOut K).W (.lst ((K.split (K.enc charset text)).map .str)) (sepV K) m (.str (cs c)) ⟨s, []⟩).1 := congrArg Prod.fst e1
    rcases hc c rfl with rfl | rfl | rfl | rfl
    · rw [by7] at hr
      by_cases h : (K.normal (K.split (K.enc charset text))).any (· ≥ 128) = true
      · right
        rw [ite_eq_left h] at hr
        refine ⟨rfl, ?_, hr⟩
        unfold Enc.normal at h; rw [List.any_append, joinB_any, hL, bLines_any] at h; simpa using h
      · left; rw [ite_eq_right h] at hr
        exact ⟨"7bit", _, hr, fun c' h => by injection h, .inl d1⟩
    · left; rw [by8] at hr; exact ⟨"8bit", _, hr, fun c' h => by injection h, .inl d1⟩
    · left; rw [byQp K hl] at hr
      refine ⟨"quoted-printable", _, hr, fun c' h => by injection h, .inl ?_⟩
      show dec (unqp _) = _; rw [q1, d1]
    · left; rw [by64 K ha hl] at hr
      refine ⟨"base64", _, hr, fun c' h => by injection h, .inr ?_⟩
      show dec (unb64 _) = _; rw [h64, d2]
/-- as `encodeText`, but without the line feed after the last line -/
def etNoEnd {U O : Type} (W : World U O) (n : Nat) : O × O × O × O → M U O O := fun (string, charset, cte, policy) => do
  let maxlen ← PyLean.TextLibs.Lg.orV W (← W.attr "max_line_length" policy) (return W.glob "sys.maxsize")
  let lines ← W.call "_.splitlines()" [← W.call "_.encode(_)" [string, charset]]
  if W.isNone cte = false then return W.tup [cte, ← W.call "_.decode(_, _)" [← W.call "_.join(_)" [W.glob "b'\\n'", lines], W.s "ascii", W.s "surrogateescape"]]
  else encodeBest W n lines (W.s "") maxlen policy
/-! An encoding for the refutation, that has short lines and can be read: `c` times the line `1`, then the line `0`. It also shows that the hypotheses of the law can hold. -/
def oneChar : Nat → T | 0 => [0, 10] | c + 1 => 1 :: 10 :: oneChar c
def wr (t : T) : T := t.flatMap oneChar
def rd : Nat → T → T | k, 1 :: 10 :: r => rd (k + 1) r | k, 0 :: 10 :: r => k :: rd 0 r | _, _ => []
theorem rd_one : ∀ (c k : Nat) (r : T), rd k (oneChar c ++ r) = (k + c) :: rd 0 r
  | 0, _, _ => rfl
  | c + 1, k, r => by show rd (k + 1) (oneChar c ++ r) = _; rw [rd_one c]; congr 1; omega
theorem rd_wr (t : T) : rd 0 (wr t) = t := by
  induction t with
  | nil => rfl
  | cons c r ih => show rd 0 (oneChar c ++ wr r) = _; rw [rd_one, ih, Nat.zero_add]
theorem one_within {m : Int} (h : 1 ≤ m) : ∀ (c : Nat) (r : T), Within m 0 r → Within m 0 (oneChar c ++ r)
  | 0, r, hr => by simp only [oneChar, List.cons_append, List.nil_append, Within]; simpa using ⟨h, hr⟩
  | c + 1, r, hr => by simp only [oneChar, List.cons_append, Within]; simpa using ⟨h, one_within h c r hr⟩
theorem wr_within {m : Int} (h : 1 ≤ m) (t : T) : Within m 0 (wr t) := by
  induction t with
  | nil => trivial
  | cons c r ih => exact one_within h c _ ih
theorem one_ascii : ∀ c, (oneChar c).any (· ≥ 128) = false
  | 0 => rfl
  | c + 1 => by simp only [oneChar, List.any_cons, one_ascii c]; rfl
theorem wr_ascii (t : T) : (wr t).any (· ≥ 128) = false := by
  induction t with
  | nil => rfl
  | cons c r ih => show (oneChar c ++ wr r).any _ = _; rw [List.any_append, one_ascii, ih]; rfl
def noCr (t : T) : T := t.filter (· ≠ 13)
theorem noCr_line {x : T} (h : NoEnd x) : noCr x = x := List.filter_eq_self.2 fun b hb => by simpa using (h b hb).2
theorem noCr_join {sep : T} (hs : sep = [10] ∨ sep = [13, 10]) : ∀ l : List T, (∀ x ∈ l, NoEnd x) → noCr (joinB sep l ++ sep) = joinB [10] l ++ [10]
  | [], _ => by rcases hs with rfl | rfl <;> rfl
  | [x], h => by
    show noCr (x ++ sep) = x ++ [10]
    rw [show noCr (x ++ sep) = noCr x ++ noCr sep from List.filter_append .., noCr_line (h x (by simp))]
    rcases hs with rfl | rfl <;> rfl
  | x :: y :: r, h => by
    have ih := noCr_join hs (y :: r) fun z hz => h z (List.mem_cons_of_mem _ hz)
    show noCr (x ++ sep ++ joinB sep (y :: r) ++ sep) = x ++ [10] ++ joinB [10] (y :: r) ++ [10]
    rw [List.append_assoc, List.append_assoc, show noCr (x ++ (sep ++ (joinB sep (y :: r) ++ sep))) = noCr x ++ (noCr sep ++ noCr (joinB sep (y :: r) ++ sep)) by simp only [noCr, List.filter_append], ih, noCr_line (h x (by simp))]
    rcases hs with rfl | rfl <;> simp [noCr]
def small : Enc := { enc := fun _ t => t, split := bLines [], qp := fun t _ => wr (noCr t), b64 := fun t _ => wr t, max := some 1, linesep := [10], eight := true }
theorem plain_id : Plain (fun c => [c]) id := ⟨fun t => by simp, rfl, rfl, fun c h h' b hb => by simp at hb; subst hb; exact ⟨h, h'⟩⟩
/-- The law is false for a function that does not end the last line. -/
theorem etNoEnd_law_wrong : ¬TextBackOf @etNoEnd := by
  intro h
  have := h small (fun c => [c]) id (rd 0) (rd 0) [97] [] (some "8bit") 5 [] plain_id (fun t => by simp [small]) rfl rfl (.inl rfl) (by intro i hi; cases hi; decide) (by decide)
    (fun t => wr_within (by decide) _) (fun t => wr_within (by decide) _) (fun t _ => wr_ascii t) (fun t _ => rd_wr t) (fun l sep hl hs => by show rd 0 (wr (noCr _)) = _; rw [rd_wr, noCr_join hs l hl]) (by intro c hc; cases hc; simp)
  have e : (etNoEnd (encOut small).W 5 (.str [97], .str [], .str (cs "8bit"), .obj "policy") ⟨[], []⟩).1 = .ok (.tup [.str (cs "8bit"), .str [97]]) := by rfl
  rcases this with ⟨c, p, hr, hc, hd⟩ | ⟨h7, -⟩
  · have hc := hc "8bit" rfl; subst hc
    have hr : (Except.ok (Val.tup [.str (cs "8bit"), .str [97]]) : Except Val Val) = .ok (.tup [.str (cs "8bit"), .str p]) := e.symm.trans hr
    have hp : p = [97] := by injection hr with hr; injection hr with hr; simp at hr; exact hr.symm
    subst hp
    rcases hd with hd | hd <;> exact absurd hd (by decide)
  · exact absurd h7 (by decide)
end PyLean.CoreLibs.EmailRest
