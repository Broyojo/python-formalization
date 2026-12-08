import PyLean.TextLibs.EmailNameAddr

/-!
`get_mailbox` (:1842-1861) of `Lib/email/_header_value_parser.py` (CPython 3.15.2) against its
grammar, over the name-addrs of `EmailNameAddr.lean` and the addr-specs of `EmailAngle.lean`
(no obs-local-part branch: the scope of gh-152519).
-/

namespace PyLean.TextLibs.Email

open PyLean.UnicodeObj

/-- `Mailbox().token_type`, set to `'invalid-mailbox'` when the token holds an
`InvalidHeaderDefect` anywhere (:1856-1858). -/
def mbTy (tok : Tok) : String :=
  if tok.allDefects.any (·.cls == "InvalidHeaderDefect") then "invalid-mailbox" else "mailbox"

def mbTok (tok : Tok) : Tok := .node .mailbox (mbTy tok) [tok] [] []

theorem getMailbox_na (cfg : Cfg) (n : Nat) {v r : Str} {tok : Tok}
    (h : getNameAddr cfg n v = .ok (tok, r)) : getMailbox cfg n v = .ok (mbTok tok, r) := by
  unfold getMailbox mbTok mbTy
  rw [h]
  simp only [bind, Except.bind, pure, Except.pure]
  split <;> rfl

theorem getMailbox_as (cfg : Cfg) (n : Nat) {v r : Str} {e : EExc} {tok : Tok}
    (h : getNameAddr cfg n v = .error e) (he : e.isHpe = true) (h2 : getAddrSpec cfg n v = .ok (tok, r)) :
    getMailbox cfg n v = .ok (mbTok tok, r) := by
  unfold getMailbox mbTok mbTy
  rw [h]
  simp only [he, Bool.not_true, Bool.false_eq_true, ↓reduceIte, h2, bind, Except.bind, pure, Except.pure]
  split <;> rfl

theorem getMailbox_fail (cfg : Cfg) (n : Nat) {v : Str} {e e2 : EExc}
    (h : getNameAddr cfg n v = .error e) (he : e.isHpe = true) (h2 : getAddrSpec cfg n v = .error e2)
    (he2 : e2.isHpe = true) :
    getMailbox cfg n v = .error (.hpe (S "expected mailbox but found '" ++ v ++ S "'")) := by
  unfold getMailbox
  rw [h]
  simp only [he, Bool.not_true, Bool.false_eq_true, ↓reduceIte, h2, he2]
  rfl

/-! ## A dot-atom local part read as a phrase -/

/-- The phrase pieces of the runs after the first: `.` and an atom for each, the last one with
the local part's trailing CFWS. -/
def runPieces : List Str → List Seg → List PP
  | [], _ => []
  | x :: xs, post => .dot :: .atom [] x (if xs = [] then post else []) :: runPieces xs post

/-- The first run as the phrase's first word. -/
def runWord (w : Str) (xs : List Str) (post : List Seg) : PW :=
  .atom [] w (if xs = [] then post else [])

theorem runPieces_text (post : List Seg) : ∀ (w : Str) (xs : List Str),
    (runWord w xs post).text ++ ppsText (runPieces xs post) = joinDots w xs ++ segsText post
  | w, [] => by simp [runWord, PW.text, runPieces, ppsText, joinDots, segsText]
  | w, x :: xs => by
    have ih := runPieces_text post x xs
    simp only [runWord, PW.text, segsText, List.nil_append, reduceCtorEq, ↓reduceIte, List.append_nil]
      at ih ⊢
    simp only [runPieces, ppsText, PP.text, joinDots, segsText, List.nil_append, List.cons_append,
      List.append_assoc]
    rw [← ih]
    simp

theorem atext_optNil {m : Str} (hm : AtextRun m) : OptCfws [] m := by
  refine .inl ⟨rfl, ?_⟩
  obtain ⟨c, t, hct, _, _, hl⟩ := atext_head hm []
  simp only [List.append_nil] at hct; rw [hct]; simpa [headIs] using hl

theorem runPieces_ok (cfg : Cfg) (post : List Seg) (V : Str) (hV : headIs (· == 64) V = true)
    (hpost : OptCfws post V) :
    ∀ (xs : List Str), (∀ x ∈ xs, AtextRun x) → (∀ x ∈ xs, startsWith x (S "=?") = false) →
      PPOk cfg (runPieces xs post) V
  | [], _, _ => by
    simp only [runPieces, PPOk]
    cases V with
    | nil => simp [headIs] at hV
    | cons c t => simp only [headIs] at hV ⊢; simp at hV; subst hV; exact .inr (by decide)
  | x :: xs, hx, hs => by
    have ih := runPieces_ok cfg post V hV hpost xs (fun y hy => hx y (by simp [hy]))
      (fun y hy => hs y (by simp [hy]))
    have hV' : headIs isAtomEnd V = true := by
      cases V with
      | nil => simp [headIs] at hV
      | cons c t => simp only [headIs] at hV ⊢; simp at hV; subst hV; decide
    refine ⟨atext_optNil (hx x (by simp)), hx x (by simp), .inl (hs x (by simp)), ?_, ?_, ih⟩
    · cases xs with
      | nil => simpa [runPieces, ppsText] using hpost
      | cons y ys => exact .inl ⟨rfl, by simp [runPieces, ppsText, PP.text, headIs]; decide⟩
    · intro _
      cases xs with
      | nil => right; simpa [runPieces, ppsText] using hV'
      | cons y ys => right; simp [runPieces, ppsText, PP.text, headIs]; decide

theorem runPieces_len (post : List Seg) : ∀ (xs : List Str), (runPieces xs post).length = 2 * xs.length
  | [] => rfl
  | x :: xs => by simp [runPieces, runPieces_len post xs]; omega

theorem joinDots_len : ∀ (w : Str) (xs : List Str), w ≠ [] → (∀ x ∈ xs, AtextRun x) →
    2 * xs.length + 1 ≤ (joinDots w xs).length
  | w, [], hw, _ => by cases w <;> simp_all [joinDots]
  | w, x :: xs, hw, h => by
    have := joinDots_len x xs (h x (by simp)).1 (fun y hy => h y (by simp [hy]))
    have : 1 ≤ w.length := by cases w <;> simp_all
    simp only [joinDots, List.length_append, List.length_cons]
    omega

theorem runPieces_mem {post : List Seg} : ∀ {xs : List Str} {pre : List Seg} {m : Str} {p : List Seg},
    PP.atom pre m p ∈ runPieces xs post → pre = [] ∧ (p = [] ∨ p = post)
  | [], _, _, _, h => by simp [runPieces] at h
  | x :: xs, pre, m, p, h => by
    simp only [runPieces, List.mem_cons, reduceCtorEq, false_or] at h
    rcases h with h | h
    · simp only [PP.atom.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      refine ⟨rfl, ?_⟩
      split <;> simp
    · exact runPieces_mem h

theorem optCfws_sameHead {pre : List Seg} {X Y : Str} (hX : X ≠ []) (hY : Y ≠ [])
    (hh : X.head? = Y.head?) (h : OptCfws pre X) : OptCfws pre Y := by
  obtain ⟨c, X', rfl⟩ := List.exists_cons_of_ne_nil hX
  obtain ⟨d, Y', rfl⟩ := List.exists_cons_of_ne_nil hY
  simp only [List.head?_cons, Option.some.injEq] at hh
  subst hh
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3 | ⟨h3, h4⟩⟩
  · exact .inl ⟨h1, by simpa [headIs] using h2⟩
  · cases h3
  · exact .inr ⟨h1, h2, .inr ⟨by simpa [headIs] using h3, fun hl => by simpa [headIs] using h4 hl⟩⟩

/-- The local parts whose later runs do not start with `=?` (a phrase would try them as
encoded words). -/
def LpPlain : LP → Prop
  | .runs _ _ xs _ => ∀ x ∈ xs, startsWith x (S "=?") = false
  | .ew .. => True

/-- `get_name_addr` refuses an addr-spec: its local part read as a display name is followed by
`@`, and `get_angle_addr` refuses that. -/
theorem na_lp (cfg : Cfg) (n : Nat) (p : LP) (Z : Str) (hl : p.Ok cfg (64 :: Z)) (hp : LpPlain p)
    (hn : (p.text ++ 64 :: Z).length < n) :
    ∃ e, getNameAddr cfg n (p.text ++ 64 :: Z) = .error e ∧ e.isHpe = true := by
  have hV : headIs (fun c => isPhraseEnd c && c != 60) (64 :: Z) = true := by
    simp only [headIs]; decide
  cases hlp : p with
  | runs pre w xs post =>
    rw [hlp] at hl hp
    obtain ⟨h1, h2, h3, h4, h5⟩ := hl
    have htext := runPieces_text post w xs
    have hjl := joinDots_len w xs h2.1 h3
    have hlen : (p.text ++ 64 :: Z).length = (segsText pre).length + (joinDots w xs).length +
        (segsText post).length + 1 + Z.length := by
      simp [hlp, LP.text]; omega
    have hw : (runWord w xs post).Ok cfg (ppsText (runPieces xs post) ++ 64 :: Z) := by
      refine ⟨atext_optNil h2, h2, ?_, ?_, ?_⟩
      · rcases h4 with h4 | ⟨e, he, hh⟩
        · left
          cases xs with
          | nil => simpa [joinDots] using h4
          | cons y ys =>
            have : startsWith (joinDots w (y :: ys)) (S "=?") = startsWith w (S "=?") := by
              simp only [joinDots]; exact startsWith_run h2 (.inr (dot_atomEnd _))
            rw [← this]; exact h4
        · right; refine ⟨e, ?_, hh⟩
          have := congrArg (· ++ 64 :: Z) htext
          simp only [runWord, PW.text, segsText, List.nil_append, List.append_assoc] at this he ⊢
          rw [this]; exact he
      · cases xs with
        | nil => simpa [runPieces, ppsText] using h5
        | cons y ys => exact .inl ⟨rfl, by simp [runPieces, ppsText, PP.text, headIs]; decide⟩
      · intro _
        cases xs with
        | nil => right; simp [runPieces, ppsText, headIs]; decide
        | cons y ys => right; simp [runPieces, ppsText, PP.text, headIs]; decide
    have hps := runPieces_ok cfg post (64 :: Z) (by simp only [headIs]; decide) h5 xs h3 hp
    have hf : phraseFuel (runWord w xs post) (runPieces xs post) n := by
      refine ⟨?_, ?_, ?_⟩
      · simp only [runWord, PW.fuel, segsText, List.nil_append]
        split <;> (try simp only [segsText, List.length_nil]) <;> omega
      · rw [runPieces_len]; omega
      · intro pre' m' p' hm
        obtain ⟨rfl, hp'⟩ := runPieces_mem hm
        rw [runPieces_len]
        rcases hp' with rfl | rfl <;> simp [segsText] <;> omega
    have hpre : OptCfws pre (runWord w xs post).text := by
      cases w with
      | nil => exact absurd rfl h2.1
      | cons c' w' =>
        refine optCfws_sameHead (X := joinDots (c' :: w') xs) ?_ ?_ ?_ h1
        · cases xs <;> simp [joinDots]
        · simp [runWord, PW.text, segsText]
        · cases xs <;> simp [joinDots, runWord, PW.text, segsText]
    have e := nameAddrSpec_proven.2.2.2.2.2.2.2 cfg n pre (runWord w xs post) (runPieces xs post)
      (64 :: Z) hpre rfl hw hps hf (by omega) hV
    refine ⟨.hpe (S "expected angle-addr but found '" ++ 64 :: Z ++ S "'"), ?_, rfl⟩
    have ht : p.text ++ 64 :: Z = segsText pre ++ (runWord w xs post).text ++ ppsText (runPieces xs post) ++
        64 :: Z := by
      simp only [hlp, LP.text, List.append_assoc]
      rw [← List.append_assoc (runWord w xs post).text, htext]
      simp
    rw [← hlp, ht, e]
  | ew pre e post =>
    rw [hlp] at hl
    obtain ⟨h1, h2, ⟨t, h3⟩, h4⟩ := hl
    have hlen : (p.text ++ 64 :: Z).length = (segsText pre).length + e.length + (segsText post).length + 1 +
        Z.length := by
      simp [hlp, LP.text]; omega
    have hw : (PW.ew [] e post).Ok cfg (ppsText [] ++ 64 :: Z) := by
      obtain ⟨e', rfl⟩ := startsWith_eq_head h2
      exact ⟨.inl ⟨rfl, rfl⟩, h2, ⟨t, by simpa [ppsText] using h3⟩, by simpa [ppsText] using h4⟩
    have hpre : OptCfws pre (PW.ew [] e post).text := by
      obtain ⟨e', rfl⟩ := startsWith_eq_head h2
      exact optCfws_sameHead (by simp) (by simp [PW.text, segsText]) (by simp [PW.text, segsText]) h1
    have ex := nameAddrSpec_proven.2.2.2.2.2.2.2 cfg n pre (PW.ew [] e post) []
      (64 :: Z) hpre rfl hw (.inr (by simp only [headIs]; decide))
      ⟨by simp [PW.fuel, segsText]; omega, by simp; omega, by simp⟩ (by omega) hV
    refine ⟨.hpe (S "expected angle-addr but found '" ++ 64 :: Z ++ S "'"), ?_, rfl⟩
    have ht : p.text ++ 64 :: Z = segsText pre ++ (PW.ew [] e post).text ++ ppsText [] ++
        64 :: Z := by
      simp [hlp, LP.text, PW.text, segsText, ppsText]
    rw [← hlp, ht, ex]

/-- `get_name_addr` refuses an addr-spec (`na_lp` before its domain). -/
theorem na_addr (cfg : Cfg) (n : Nat) (a : Addr) (R : Str) (ha : a.Ok cfg R) (hp : LpPlain a.lp)
    (hn : (a.text ++ R).length < n) :
    ∃ e, getNameAddr cfg n (a.text ++ R) = .error e ∧ e.isHpe = true := by
  have ht : a.text ++ R = a.lp.text ++ 64 :: (a.dom.text ++ R) := by simp [Addr.text]
  rw [ht] at hn ⊢
  exact na_lp cfg n a.lp (a.dom.text ++ R) ha.1 hp hn

/-- An encoded-word local part with no domain, read as a display name with nothing after it:
`get_name_addr` refuses it. -/
theorem na_ewNoDomain (cfg : Cfg) (n : Nat) (pre : List Seg) (e : Str) (post : List Seg)
    (hp : (LP.ew pre e post).Ok cfg []) (hn : (LP.ew pre e post).text.length < n) :
    ∃ x, getNameAddr cfg n (LP.ew pre e post).text = .error x ∧ x.isHpe = true := by
  obtain ⟨h1, h2, ⟨t, h3⟩, h4⟩ := hp
  obtain ⟨e', rfl⟩ := startsWith_eq_head h2
  have hw : (PW.ew [] (61 :: 63 :: e') post).Ok cfg (ppsText []) :=
    ⟨.inl ⟨rfl, rfl⟩, h2, ⟨t, by simpa [ppsText] using h3⟩, by simpa [ppsText] using h4⟩
  have hpre : OptCfws pre (PW.ew [] (61 :: 63 :: e') post).text :=
    optCfws_sameHead (by simp) (by simp [PW.text, segsText]) (by simp [PW.text, segsText]) h1
  have hlen : (LP.ew pre (61 :: 63 :: e') post).text.length =
      (segsText pre).length + (e'.length + 2) + (segsText post).length := by
    simp [LP.text]; omega
  obtain ⟨t0, ts, ex, -⟩ := nameAddrSpec_proven.2.2.2.2.2.2.1 cfg n pre (PW.ew [] (61 :: 63 :: e') post) []
    hpre rfl hw (.inl rfl) ⟨by simp [PW.fuel, segsText]; omega, by simp; omega, by simp⟩ (by omega)
  refine ⟨.hpe (S "expected name-addr but found '" ++ strs (t0 :: ts) ++ S "'"), ?_, rfl⟩
  have ht : (LP.ew pre (61 :: 63 :: e') post).text =
      segsText pre ++ (PW.ew [] (61 :: 63 :: e') post).text ++ ppsText [] := by
    simp [LP.text, PW.text, segsText, ppsText]
  rw [ht, ex]

/-- `mailbox = name-addr / addr-spec` (docstring :1843), tried in that order (:1849-1856). For
every `_ew.decode` (`cfg`):
* whatever `get_name_addr` returns, `get_mailbox` returns it in a `Mailbox`, typed
  `'invalid-mailbox'` when the token holds an `InvalidHeaderDefect` (:1857-1860); in particular,
  for optional CFWS and `<` addr-spec `>` (`NameAddrSpec`), the `Mailbox` of that `NameAddr`;
* an addr-spec (`Addr`, `AddrSpecSpec`) whose later local-part runs do not start with `=?`
  (`LpPlain`) and rest `R`: `get_name_addr` refuses it (`get_angle_addr` refuses the `@`), and
  `get_mailbox` gives `R` and the `Mailbox` of the `AddrSpec` (:1851-1853);
* an encoded-word local part with no domain: `get_name_addr` refuses it (a display name with
  nothing after it), `get_addr_spec` gives an `AddrSpec` with "addr-spec local part with no
  domain", and the `Mailbox` is typed `'invalid-mailbox'` (:1857-1859);
* CFWS alone (or nothing), or CFWS and then a `PHRASE_ENDS` character other than `<` and `\`:
  both refuse, and it raises "expected mailbox but found '<value>'" (:1854-1855);
* an encoded word at the start whose decoder raises an exception other than
  `HeaderParseError`: it propagates from `get_name_addr` (:1850).
Scope: addr-specs without the obs-local-part branch (`LpEnd` in `Addr.Ok`), where gh-152519
does not arise; `textlibs-email-angle-addr-rest` refutes the remainder contract there. Not pinned:
`get_addr_spec` raising another exception after `get_name_addr` refused (:1853). -/
def MailboxSpec : Prop :=
  (∀ (cfg : Cfg) (n : Nat) (v r : Str) (tok : Tok), getNameAddr cfg n v = .ok (tok, r) →
    getMailbox cfg n v = .ok (.node .mailbox (mbTy tok) [tok] [] [], r)) ∧
  (∀ (cfg : Cfg) (n : Nat) (pre : List Seg) (a : Addr) (post : List Seg) (r : Str),
    PreLt pre → a.Ok cfg (62 :: (segsText post ++ r)) → OptCfws post r → a.fuel < n →
    (segsText pre ++ segsText post).length < n →
    ∃ kpre tok kpost, getMailbox cfg n (segsText pre ++ AngleAfter cfg a post r) =
        .ok (mbTok (mkL .nameAddr [.node .angleAddr "angle-addr" (kpre ++ aaStart :: tok :: aaEnd :: kpost) [] []]), r) ∧
      CfwsToks pre kpre ∧ a.Is cfg (62 :: (segsText post ++ r)) tok ∧ CfwsToks post kpost) ∧
  (∀ (cfg : Cfg) (n : Nat) (a : Addr) (R : Str), a.Ok cfg R → LpPlain a.lp → a.fuel < n →
    (a.text ++ R).length < n →
    ∃ tok, getMailbox cfg n (a.text ++ R) = .ok (.node .mailbox (mbTy tok) [tok] [] [], R) ∧ a.Is cfg R tok) ∧
  (∀ (cfg : Cfg) (n : Nat) (pre : List Seg) (e : Str) (post : List Seg),
    (LP.ew pre e post).Ok cfg [] → (LP.ew pre e post).fuel < n → (LP.ew pre e post).text.length < n →
    ∃ lt, getMailbox cfg n (LP.ew pre e post).text =
        .ok (.node .mailbox "invalid-mailbox"
          [.node .addrSpec "addr-spec" [lt] [invalidHeader (S "addr-spec local part with no domain")] []] [] [], []) ∧
      (LP.ew pre e post).Is cfg [] lt) ∧
  (∀ (cfg : Cfg) (n : Nat) (pre : List Seg), OptCfws pre [] → (segsText pre).length < n →
    getMailbox cfg n (segsText pre) = .error (.hpe (S "expected mailbox but found '" ++ segsText pre ++ S "'"))) ∧
  (∀ (cfg : Cfg) (n : Nat) (pre : List Seg) (u : Str), OptCfws pre u → (segsText pre).length < n →
    headIs (fun c => isPhraseEnd c && c != 60 && c != 92) u = true →
    getMailbox cfg n (segsText pre ++ u) =
      .error (.hpe (S "expected mailbox but found '" ++ segsText pre ++ u ++ S "'"))) ∧
  (∀ (cfg : Cfg) (n : Nat) (pre : List Seg) (u : Str) (e : EExc), OptCfws pre u →
    startsWith u (S "=?") = true → getEncodedWord cfg u "vtext" = .error e → e.isHpe = false →
    (segsText pre).length < n → getMailbox cfg n (segsText pre ++ u) = .error e)

theorem mailboxSpec_proven : MailboxSpec := by
  refine ⟨fun cfg n v r tok h => getMailbox_na cfg n h, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro cfg n pre a post r hpre ha hpost hfa hn
    obtain ⟨kpre, tok, kpost, e1, e2, e3, e4⟩ :=
      nameAddrSpec_proven.2.2.2.2.2.1 cfg n pre a post r hpre ha hpost hfa hn
    exact ⟨kpre, tok, kpost, getMailbox_na cfg n e1, e2, e3, e4⟩
  · intro cfg n a R ha hp hfa hn
    obtain ⟨x, hx, hhx⟩ := na_addr cfg n a R ha hp hn
    obtain ⟨tok, e1, e2⟩ := addrSpecSpec_proven.1 cfg n a R ha hfa
    exact ⟨tok, getMailbox_as cfg n hx hhx e1, e2⟩
  · intro cfg n pre e post hp hf hn
    obtain ⟨x, hx, hhx⟩ := na_ewNoDomain cfg n pre e post hp hn
    obtain ⟨lt, e1, e2⟩ := addrSpecSpec_proven.2.1 cfg n (LP.ew pre e post) [] hp (.inl rfl) rfl hf
    simp only [List.append_nil] at e1
    refine ⟨lt, ?_, e2⟩
    rw [getMailbox_as cfg n hx hhx e1]
    simp only [mbTok, mbTy, Tok.allDefects, allDefectsL, invalidHeader, List.cons_append, List.any_cons]
    rfl
  · intro cfg n pre hpre hn
    rcases hpre with ⟨rfl, _⟩ | ⟨hne, hok, hf⟩
    · exact getMailbox_fail cfg n (nameAddrSpec_proven.1 cfg n) rfl
        (by simpa [segsText] using addrSpecSpec_proven.2.2.1 cfg n [] (.inl ⟨rfl, rfl⟩) (by simp [segsText]; omega)) rfl
    · exact getMailbox_fail cfg n (nameAddrSpec_proven.2.1 cfg n pre hne hok hf hn) rfl
        (by simpa using addrSpecSpec_proven.2.2.1 cfg n pre (.inr ⟨hne, hok, hf⟩) hn) rfl
  · intro cfg n pre u hpre hn hu
    have h1 : headIs (fun c => isPhraseEnd c && c != 60) u = true := by
      cases u with
      | nil => simp [headIs] at hu
      | cons c t => simp only [headIs, Bool.and_eq_true] at hu ⊢; exact hu.1
    have h2 : headIs (fun c => c != 92 && isPhraseEnd c) u = true := by
      cases u with
      | nil => simp [headIs] at hu
      | cons c t => simp only [headIs, Bool.and_eq_true] at hu ⊢; exact ⟨hu.2, hu.1.1⟩
    rw [getMailbox_fail cfg n (nameAddrSpec_proven.2.2.1 cfg n pre u hpre hn h1) rfl
      (addrSpecSpec_proven.2.2.2.1 cfg n pre u hpre hn h2) rfl]
    simp [List.append_assoc]
  · intro cfg n pre u e hpre hs hew he hn
    have hc : u ≠ [] := by rintro rfl; simp [startsWith, S] at hs
    obtain ⟨u', rfl⟩ := startsWith_eq_head hs
    obtain ⟨kpre, _, h⟩ := getNameAddr_pre cfg n hpre hc hn
    have hp := phraseSpec_proven.2.2 cfg n [] (61 :: 63 :: u') e (.inl ⟨rfl, rfl⟩) hs hew he
      (by simp [segsText]; omega)
    simp only [segsText, List.nil_append] at hp
    have hna : getNameAddr cfg n (segsText pre ++ 61 :: 63 :: u') = .error e := by
      rw [h]
      unfold naBody
      simp only [show (61 != 60) = true from rfl, show isPhraseEnd 61 = false from rfl,
        Bool.false_eq_true, ↓reduceIte]
      unfold getDisplayName
      rw [hp]
      rfl
    unfold getMailbox
    rw [hna]
    simp only [he, Bool.not_false, ↓reduceIte]
    rfl

end PyLean.TextLibs.Email
