import PyLean.TextLibs.EmailMbList

/-!
`get_mailbox_list` (:1881-1935) of `Lib/email/_header_value_parser.py` (CPython 3.15.2): valid
mailboxes (addr-specs, scope as `EmailAngle.lean`: no obs-local-part branch, gh-152519), text
after a mailbox, empty elements, and invalid mailboxes.
-/

namespace PyLean.TextLibs.Email

open PyLean.UnicodeObj

/-- An element of a mailbox list:
* `mb a crap`: an addr-spec, then `crap` items `get_invalid_mailbox` reads (none for a valid
  mailbox);
* `empty gs`: CFWS alone (`gs = []`: nothing, before a `,`);
* `bad gs c is`: optional CFWS, a `PHRASE_ENDS` character `c` other than `,`, `;`, `<`, `\`
  (on which `get_mailbox` refuses), and more items. -/
inductive ME where
  | mb (a : Addr) (crap : List IM)
  | empty (gs : List Seg)
  | bad (gs : List Seg) (c : Nat) (is : List IM)

def ME.text : ME → Str
  | .mb a crap => a.text ++ imText crap
  | .empty gs => segsText gs
  | .bad gs c is => segsText gs ++ c :: imText is

def badChar (c : Nat) : Bool := isPhraseEnd c && c != 44 && c != 59 && c != 60 && c != 92

/-- The element is well formed before `X` (what follows it: nothing, `,` or `;`). -/
def MEOk (cfg : Cfg) : ME → Str → Prop
  | .mb a crap, X => a.Ok cfg (imText crap ++ X) ∧ LpPlain a.lp ∧ IMOk cfg commaSemi crap X
  | .empty gs, X => (gs = [] ∧ headIs (· == 44) X = true) ∨ (gs ≠ [] ∧ SegsOk gs ∧ Follows gs X)
  | .bad gs c is, X => OptCfws gs (c :: (imText is ++ X)) ∧ badChar c = true ∧ IMOk cfg commaSemi is X

/-- The elements the iteration appends: the `Mailbox` (`'invalid-mailbox'` and extended by the
`InvalidMailbox`'s elements when text follows it, :1923-1930), the CFWSList of an empty element,
or the `InvalidMailbox` with the CFWS spliced in. -/
def MEIs (cfg : Cfg) : ME → Str → List Tok → Prop
  | .mb a [], X, ks => ∃ tok, ks = [.node .mailbox (mbTy tok) [tok] [] []] ∧ a.Is cfg X tok
  | .mb a (i :: is), X, ks => ∃ tok ts, ks = [.node .mailbox "invalid-mailbox" (tok :: ts) [] []] ∧
      a.Is cfg (imText (i :: is) ++ X) tok ∧ IMIs cfg (i :: is) X ts
  | .empty [], _, ks => ks = []
  | .empty (g :: gs), _, ks => ∃ cs, ks = [.node .cfws "cfws" cs [] []] ∧ SegToks (g :: gs) cs
  | .bad gs c is, X, ks => ∃ kpre ts,
      ks = [.node .invalidMailbox "invalid-mailbox" (kpre ++ VT [c] "misplaced-special" :: ts) [] []] ∧
      CfwsToks gs kpre ∧ IMIs cfg is X ts

def invMbD : Defect := invalidHeader (S "invalid mailbox in mailbox-list")
def emptyMbD : Defect := obsoleteHeader (S "empty element in mailbox-list")

def meDefects : ME → List Defect
  | .mb _ [] => []
  | .mb _ (_ :: _) => [invMbD]
  | .empty _ => [emptyMbD]
  | .bad .. => [invMbD]

def meFuel : ME → Nat → Prop
  | .mb a crap, m => a.fuel < m ∧ imFuel crap m
  | .empty gs, m => (segsText gs).length < m
  | .bad gs c is, m => (segsText gs).length < m ∧ imFuel (.sp c :: is) m

theorem imFuel_mono {is : List IM} {a b : Nat} (h : imFuel is a) (hab : a ≤ b) : imFuel is b :=
  ⟨by have := h.1; omega, fun w ps hm => by
    obtain ⟨h1, h2⟩ := h.2 w ps hm; exact ⟨by omega, pqFuel_mono h2 (by omega)⟩⟩

theorem meFuel_mono {e : ME} {a b : Nat} (h : meFuel e a) (hab : a ≤ b) : meFuel e b := by
  cases e with
  | mb a crap => exact ⟨by have := h.1; omega, imFuel_mono h.2 hab⟩
  | empty gs => simp only [meFuel] at h ⊢; omega
  | bad gs c is => exact ⟨by have := h.1; omega, imFuel_mono h.2 hab⟩

theorem commaSemi_pe : ∀ c, commaSemi c = true → isPhraseEnd c = true := by
  intro c h
  simp only [commaSemi, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | rfl <;> rfl

/-- After the iteration's own branches: the "crap after mailbox" check is false and the `,` is
consumed (:1931-1934). -/
def mlNext (cfg : Cfg) (m : Nat) (X : Str) (ml : Tok) : EPy (Tok × Str) :=
  match X with
  | 44 :: Y => mailboxListLoop cfg m Y (ml.push ListSeparator)
  | _ => mailboxListLoop cfg m X ml

theorem mlTail (cfg : Cfg) (m : Nat) {X : Str} (hX : X = [] ∨ headIs commaSemi X = true) (ml : Tok) :
    (do
      let (ml, value) ←
        (if headIs (fun c => !commaSemi c) X then
          match ml.kids.getLast? with
          | none => throw listIndexError
          | some mb => do
            let (tok, v) ← getInvalidMailbox cfg m X commaSemi
            let mb' := (mb.setTy "invalid-mailbox").pushAll tok.kids
            pure ((ml.setKids (ml.kids.dropLast ++ [mb'])).addDefect
              (invalidHeader (S "invalid mailbox in mailbox-list")), v)
        else pure (ml, X) : EPy (Tok × Str))
      match value with
      | 44 :: v => mailboxListLoop cfg m v (ml.push ListSeparator)
      | _ => mailboxListLoop cfg m value ml) = mlNext cfg m X ml := by
  have h : headIs (fun c => !commaSemi c) X = false := by
    rcases hX with rfl | hX
    · rfl
    · cases X with
      | nil => rfl
      | cons c t => simp only [headIs] at hX ⊢; simp [hX]
  simp only [h, Bool.false_eq_true, ↓reduceIte, pure_bind]
  rfl


theorem ml_empty0 (cfg : Cfg) (m : Nat) (Y : Str) (K : List Tok) (D : List Defect) (hm : 0 < m) :
    mailboxListLoop cfg (m + 1) (44 :: Y) (.node .mailboxList "mailbox-list" K D []) =
      mlNext cfg m (44 :: Y) (.node .mailboxList "mailbox-list" K (D ++ [emptyMbD]) []) := by
  have hmb := mailboxSpec_proven.2.2.2.2.2.1 cfg m [] (44 :: Y) (.inl ⟨rfl, rfl⟩) (by simp [segsText]; omega)
    (by simp only [headIs]; decide)
  simp only [segsText, List.nil_append] at hmb
  unfold mailboxListLoop
  simp only [show (44 == 59) = false from rfl, Bool.false_eq_true, ↓reduceIte, hmb]
  simp [EExc.isHpe, isCfwsLeader, isWsp, headIs, commaSemi, mlNext, Tok.addDefect, Tok.push, emptyMbD]


theorem notCommaSemi {X : Str} (hX : X = [] ∨ headIs commaSemi X = true) :
    headIs (fun c => !commaSemi c) X = false := by
  rcases hX with rfl | hX
  · rfl
  · cases X with
    | nil => rfl
    | cons c t => simp only [headIs] at hX ⊢; simp [hX]

theorem cs_mbFail {X : Str} (hX : headIs commaSemi X = true) :
    headIs (fun c => isPhraseEnd c && c != 60 && c != 92) X = true := by
  cases X with
  | nil => simp [headIs] at hX
  | cons c t =>
    simp only [headIs, commaSemi, Bool.or_eq_true, beq_iff_eq] at hX ⊢
    rcases hX with rfl | rfl <;> rfl

theorem ml_mb (cfg : Cfg) (m : Nat) (a : Addr) (X : Str) (K : List Tok) (D : List Defect)
    (ha : a.Ok cfg X) (hp : LpPlain a.lp) (hf : a.fuel < m) (hlen : (a.text ++ X).length < m)
    (hX : X = [] ∨ headIs commaSemi X = true) :
    ∃ tok, mailboxListLoop cfg (m + 1) (a.text ++ X) (.node .mailboxList "mailbox-list" K D []) =
      mlNext cfg m X (.node .mailboxList "mailbox-list" (K ++ [.node .mailbox (mbTy tok) [tok] [] []]) D []) ∧
      a.Is cfg X tok := by
  obtain ⟨tok, h1, h2⟩ := mailboxSpec_proven.2.2.1 cfg m a X ha hp hf hlen
  obtain ⟨h59, hne⟩ := addr_head cfg ha (q := (· == 59)) (leader_ne 59 rfl) rfl (atomEnd_ne 59 rfl) X
  obtain ⟨c, t, hct⟩ := List.exists_cons_of_ne_nil hne
  refine ⟨tok, ?_, h2⟩
  have hc : (c == 59) = false := by rw [hct] at h59; simpa [headIs] using h59
  rw [hct] at h1 ⊢
  have hXn := notCommaSemi hX
  unfold mailboxListLoop
  simp only [hc, Bool.false_eq_true, ↓reduceIte, h1]
  simp [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw, hXn, mlNext, Tok.push]
  try rfl

theorem im_head {cfg : Cfg} {i : IM} {is : List IM} {X : Str} (h : IMOk cfg commaSemi (i :: is) X) :
    headIs (fun c => !commaSemi c) (imText (i :: is) ++ X) = true := by
  cases i with
  | sp c => simp only [IMOk] at h; simp [imText, IM.text, headIs, h.2.1]
  | ph w ps =>
    obtain ⟨h1, -⟩ := h
    obtain ⟨c, t, hct, hc⟩ := pw_head' cfg h1
    have hcs : commaSemi c = false := by
      cases h : commaSemi c
      · rfl
      · rw [commaSemi_pe c h] at hc; cases hc
    have : imText (.ph w ps :: is) ++ X = c :: t := by
      have h' : w.text ++ (pqText ps ++ (imText is ++ X)) = c :: t := hct
      rw [← h']; simp [imText, IM.text]
    rw [this]; simp [headIs, hcs]

theorem ml_crap (cfg : Cfg) (m : Nat) (a : Addr) (i : IM) (is : List IM) (X : Str) (K : List Tok)
    (D : List Defect) (ha : a.Ok cfg (imText (i :: is) ++ X)) (hp : LpPlain a.lp)
    (hi : IMOk cfg commaSemi (i :: is) X) (hf : a.fuel < m) (hfi : imFuel (i :: is) m)
    (hlen : (a.text ++ (imText (i :: is) ++ X)).length < m) (hX : X = [] ∨ headIs commaSemi X = true) :
    ∃ tok ts, mailboxListLoop cfg (m + 1) (a.text ++ (imText (i :: is) ++ X)) (.node .mailboxList "mailbox-list" K D []) =
      mlNext cfg m X (.node .mailboxList "mailbox-list"
        (K ++ [.node .mailbox "invalid-mailbox" (tok :: ts) [] []]) (D ++ [invMbD]) []) ∧
      a.Is cfg (imText (i :: is) ++ X) tok ∧ IMIs cfg (i :: is) X ts := by
  obtain ⟨tok, h1, h2⟩ := mailboxSpec_proven.2.2.1 cfg m a _ ha hp hf hlen
  obtain ⟨ts, g1, g2⟩ := invalidMailboxSpec_proven.1 cfg m commaSemi (i :: is) X commaSemi_pe hi hX hfi
  obtain ⟨h59, hne⟩ := addr_head cfg ha (q := (· == 59)) (leader_ne 59 rfl) rfl (atomEnd_ne 59 rfl)
    (imText (i :: is) ++ X)
  obtain ⟨c, t, hct⟩ := List.exists_cons_of_ne_nil hne
  refine ⟨tok, ts, ?_, h2, g2⟩
  have hc : (c == 59) = false := by rw [hct] at h59; simpa [headIs] using h59
  rw [hct] at h1 ⊢
  have hXn := notCommaSemi hX
  have hcr := im_head hi
  unfold mailboxListLoop
  simp only [hc, Bool.false_eq_true, ↓reduceIte, h1]
  simp [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw, hXn, hcr, mlNext, Tok.push, g1, mbTy, Tok.setTy, Tok.pushAll, Tok.setKids, Tok.addDefect,
    Tok.kids, invMbD]
  try rfl

theorem ml_emptyCfws (cfg : Cfg) (m : Nat) (gs : List Seg) (X : Str) (K : List Tok) (D : List Defect)
    (hne : gs ≠ []) (hok : SegsOk gs) (hfo : Follows gs X) (hf : (segsText gs).length < m)
    (hX : X = [] ∨ headIs commaSemi X = true) :
    ∃ cs, mailboxListLoop cfg (m + 1) (segsText gs ++ X) (.node .mailboxList "mailbox-list" K D []) =
      mlNext cfg m X (.node .mailboxList "mailbox-list" (K ++ [.node .cfws "cfws" cs [] []]) (D ++ [emptyMbD]) []) ∧
      SegToks gs cs := by
  obtain ⟨cs, c1, c2, _⟩ := cfwsSpec_proven.1 m gs X hne hok hfo hf
  obtain ⟨c, t, hct, hc⟩ := segs_head hne hok X
  have hmb : ∃ msg, getMailbox cfg m (segsText gs ++ X) = .error (.hpe msg) := by
    rcases hX with rfl | hX
    · exact ⟨_, by simpa using mailboxSpec_proven.2.2.2.2.1 cfg m gs (.inr ⟨hne, hok, hfo⟩) (by simpa using hf)⟩
    · exact ⟨_, mailboxSpec_proven.2.2.2.2.2.1 cfg m gs X (.inr ⟨hne, hok, hfo⟩) hf (cs_mbFail hX)⟩
  obtain ⟨msg, hmb⟩ := hmb
  refine ⟨cs, ?_, c2⟩
  have h59 : (c == 59) = false := by
    cases h : (c == 59)
    · rfl
    · simp at h; subst h; cases hc
  rw [hct] at hmb c1 ⊢
  have hXn := notCommaSemi hX
  have hXe : (X.isEmpty || headIs commaSemi X) = true := by
    rcases hX with rfl | hX
    · rfl
    · simp [hX]
  unfold mailboxListLoop
  simp only [h59, Bool.false_eq_true, ↓reduceIte, hmb]
  simp [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw, EExc.isHpe, hc, c1, hXe, hXn, mlNext, Tok.push, Tok.addDefect, emptyMbD]
  try rfl

theorem ml_bad (cfg : Cfg) (m : Nat) (gs : List Seg) (c : Nat) (is : List IM) (X : Str) (K : List Tok)
    (D : List Defect) (hgs : OptCfws gs (c :: (imText is ++ X))) (hc : badChar c = true)
    (hi : IMOk cfg commaSemi is X) (hf : (segsText gs).length < m) (hfi : imFuel (.sp c :: is) m)
    (hX : X = [] ∨ headIs commaSemi X = true) :
    ∃ kpre ts, mailboxListLoop cfg (m + 1) (segsText gs ++ c :: (imText is ++ X)) (.node .mailboxList "mailbox-list" K D []) =
      mlNext cfg m X (.node .mailboxList "mailbox-list"
        (K ++ [.node .invalidMailbox "invalid-mailbox" (kpre ++ VT [c] "misplaced-special" :: ts) [] []])
        (D ++ [invMbD]) []) ∧
      CfwsToks gs kpre ∧ IMIs cfg is X ts := by
  simp only [badChar, Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
  obtain ⟨⟨⟨⟨hpe, h44⟩, h59⟩, h60⟩, h92⟩ := hc
  have hcs : commaSemi c = false := by simp [commaSemi, h44, h59]
  obtain ⟨ts0, g1, g2⟩ := invalidMailboxSpec_proven.1 cfg m commaSemi (.sp c :: is) X commaSemi_pe
    ⟨hpe, hcs, hi⟩ hX hfi
  obtain ⟨ts, rfl, g3⟩ := g2
  have hmb := mailboxSpec_proven.2.2.2.2.2.1 cfg m gs (c :: (imText is ++ X)) hgs hf
    (by simp [headIs, hpe, h60, h92])
  have hXn := notCommaSemi hX
  have hcl : isCfwsLeader c = false := (phraseEnd_facts hpe).2.2.1
  simp only [imText, IM.text, List.cons_append, List.nil_append] at g1
  rcases hgs with ⟨rfl, _⟩ | ⟨hne, hok, hfo⟩
  · refine ⟨[], ts, ?_, rfl, g3⟩
    simp only [segsText, List.nil_append] at hmb ⊢
    unfold mailboxListLoop
    have h59' : (c == 59) = false := by simp [h59]
    have h44' : (c == 44) = false := by simp [h44]
    simp only [h59', Bool.false_eq_true, ↓reduceIte, hmb]
    simp [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw, EExc.isHpe, hcl, h44', g1, hXn, mlNext, Tok.push, Tok.addDefect, invMbD]
    try rfl
  · obtain ⟨cs, c1, c2, _⟩ := cfwsSpec_proven.1 m gs _ hne hok hfo hf
    obtain ⟨c0, t0, hct, hc0⟩ := segs_head hne hok (c :: (imText is ++ X))
    refine ⟨[.node .cfws "cfws" cs [] []], ts, ?_, ?_, g3⟩
    · have h59' : (c0 == 59) = false := by
        cases h : (c0 == 59)
        · rfl
        · simp at h; subst h; cases hc0
      have hcs' : headIs commaSemi (c :: (imText is ++ X)) = false := by simp [headIs, hcs]
      rw [hct] at hmb c1 ⊢
      unfold mailboxListLoop
      simp only [h59', Bool.false_eq_true, ↓reduceIte, hmb]
      simp [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw, EExc.isHpe, hc0, c1, hcs', g1, hXn, mlNext, Tok.push, Tok.prepend, Tok.addDefect, invMbD]
      try rfl
    · cases gs with
      | nil => exact absurd rfl hne
      | cons g gs => exact ⟨cs, rfl, c2⟩

theorem meStep (cfg : Cfg) (m : Nat) (e : ME) (X : Str) (K : List Tok) (D : List Defect)
    (hok : MEOk cfg e X) (hf : meFuel e m) (hlen : (e.text ++ X).length < m)
    (hX : X = [] ∨ headIs commaSemi X = true) :
    ∃ ks, mailboxListLoop cfg (m + 1) (e.text ++ X) (.node .mailboxList "mailbox-list" K D []) =
        mlNext cfg m X (.node .mailboxList "mailbox-list" (K ++ ks) (D ++ meDefects e) []) ∧
      MEIs cfg e X ks := by
  cases e with
  | mb a crap =>
    obtain ⟨ha, hp, hi⟩ := hok
    cases crap with
    | nil =>
      simp only [imText, List.nil_append] at ha
      obtain ⟨tok, h1, h2⟩ := ml_mb cfg m a X K D ha hp hf.1 (by simpa [ME.text, imText] using hlen) hX
      exact ⟨_, by simpa [ME.text, imText, meDefects] using h1, tok, rfl, h2⟩
    | cons i is =>
      obtain ⟨tok, ts, h1, h2, h3⟩ := ml_crap cfg m a i is X K D ha hp hi hf.1 hf.2
        (by simpa [ME.text, List.append_assoc] using hlen) hX
      exact ⟨_, by simpa [ME.text, List.append_assoc, meDefects] using h1, tok, ts, rfl, h2, h3⟩
  | empty gs =>
    rcases hok with ⟨rfl, h44⟩ | ⟨hne, hok, hfo⟩
    · cases X with
      | nil => simp [headIs] at h44
      | cons c Y =>
        simp only [headIs, beq_iff_eq] at h44; subst h44
        refine ⟨[], ?_, rfl⟩
        have := ml_empty0 cfg m Y K D (by simp [ME.text, segsText] at hlen; omega)
        simpa [ME.text, segsText, meDefects] using this
    · obtain ⟨cs, h1, h2⟩ := ml_emptyCfws cfg m gs X K D hne hok hfo hf hX
      refine ⟨_, by simpa [ME.text, meDefects] using h1, ?_⟩
      cases gs with
      | nil => exact absurd rfl hne
      | cons g gs => exact ⟨cs, rfl, h2⟩
  | bad gs c is =>
    obtain ⟨hgs, hc, hi⟩ := hok
    obtain ⟨kpre, ts, h1, h2, h3⟩ := ml_bad cfg m gs c is X K D hgs hc hi hf.1 hf.2 hX
    exact ⟨_, by simpa [ME.text, List.append_assoc, meDefects] using h1, kpre, ts, rfl, h2, h3⟩

/-! ## The list -/

/-- Elements each followed by `,`. -/
def esText : List ME → Str
  | [] => []
  | e :: es => e.text ++ 44 :: esText es

def MEsOk (cfg : Cfg) : List ME → Str → Prop
  | [], _ => True
  | e :: es, R => MEOk cfg e (44 :: (esText es ++ R)) ∧ MEsOk cfg es R

/-- Each element's tokens, then `ListSeparator`. -/
def MEsIs (cfg : Cfg) : List ME → Str → List Tok → Prop
  | [], _, ks => ks = []
  | e :: es, R, ks => ∃ k1 k2, ks = k1 ++ ListSeparator :: k2 ∧ MEIs cfg e (44 :: (esText es ++ R)) k1 ∧
      MEsIs cfg es R k2

def esDefects : List ME → List Defect
  | [] => []
  | e :: es => meDefects e ++ esDefects es

theorem esLoop (cfg : Cfg) (R : Str) :
    ∀ (es : List ME) (n : Nat) (K : List Tok) (D : List Defect), MEsOk cfg es R →
      (∀ e ∈ es, meFuel e (n - es.length)) → (esText es ++ R).length + es.length < n →
      ∃ ks, mailboxListLoop cfg n (esText es ++ R) (.node .mailboxList "mailbox-list" K D []) =
          mailboxListLoop cfg (n - es.length) R (.node .mailboxList "mailbox-list" (K ++ ks) (D ++ esDefects es) []) ∧
        MEsIs cfg es R ks
  | [], n, K, D, _, _, _ => ⟨[], by simp [esText, esDefects], rfl⟩
  | e :: es, n, K, D, ⟨he, hes⟩, hf, hl => by
    simp only [List.length_cons] at hf hl
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨k1, h1, h2⟩ := meStep cfg m e (44 :: (esText es ++ R)) K D he
      (meFuel_mono (hf e (by simp)) (by omega)) (by simp [esText] at hl ⊢; omega)
      (.inr (by simp [headIs, commaSemi]))
    obtain ⟨k2, f1, f2⟩ := esLoop cfg R es m (K ++ k1 ++ [ListSeparator]) (D ++ meDefects e) hes
      (fun x hx => meFuel_mono (hf x (by simp [hx])) (by omega)) (by simp [esText] at hl ⊢; omega)
    refine ⟨k1 ++ ListSeparator :: k2, ?_, k1, k2, rfl, h2, f2⟩
    have ht : esText (e :: es) ++ R = e.text ++ 44 :: (esText es ++ R) := by simp [esText]
    rw [ht, h1]
    simp only [mlNext, Tok.push]
    rw [f1]
    simp [esDefects]

theorem mlEnd (cfg : Cfg) {k : Nat} (hk : 0 < k) {r : Str} (hr : r = [] ∨ headIs (· == 59) r = true)
    (ml : Tok) : mailboxListLoop cfg k r ml = .ok (ml, r) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rcases hr with rfl | hr
  · rfl
  · cases r with
    | nil => rfl
    | cons c t =>
      simp only [headIs, beq_iff_eq] at hr; subst hr
      rfl

def finText : Option ME → Str
  | none => []
  | some e => e.text

def finDefects : Option ME → List Defect
  | none => []
  | some e => meDefects e

def FinIs (cfg : Cfg) : Option ME → Str → List Tok → Prop
  | none, _, ks => ks = []
  | some e, r, ks => MEIs cfg e r ks

def FinOk (cfg : Cfg) : Option ME → Str → Prop
  | none, _ => True
  | some e, r => MEOk cfg e r

/-- `mailbox-list = (mailbox *("," mailbox)) / obs-mbox-list`, `obs-mbox-list = *([CFWS] ",")
mailbox *("," [mailbox / CFWS])` (docstring :1882-1883), read "outside the formal grammar ... to
improve error handling" (:1885-1890). For every `_ew.decode` (`cfg`), elements `es` each followed
by `,`, an optional last element, and a rest `r` that is empty or starts with `;` (the list ends
only there, :1887-1888), each element (`ME`) one of
* an addr-spec mailbox (`Addr`, its later local-part runs not starting with `=?`): its `Mailbox`
  (:1896-1897); followed by more text before the next `,`/`;` (items `get_invalid_mailbox` reads),
  that `Mailbox` typed `'invalid-mailbox'` and extended by the `InvalidMailbox`'s elements, with
  "invalid mailbox in mailbox-list" (:1923-1930: "the mailbox info will still be available");
* nothing before a `,`: "empty element in mailbox-list" and no element (:1912-1914);
* CFWS alone: its CFWSList and "empty element in mailbox-list" (:1901-1905);
* optional CFWS and a `PHRASE_ENDS` character other than `,;<\` (and more items): the
  `InvalidMailbox` with the CFWSList spliced in and "invalid mailbox in mailbox-list"
  (:1906-1911, :1915-1921),
`get_mailbox_list` gives `r` and the `MailboxList` of the elements' tokens with `ListSeparator`
after each `,`, and the elements' defects in order. When, after such elements, `get_mailbox`
raises another exception than `HeaderParseError` (a local part, `@` and an encoded word whose
decoder raises it, `MailboxRaiseSpec`), it propagates (:1898 catches only `HeaderParseError`). -/
def MailboxListSpec : Prop :=
  (∀ (cfg : Cfg) (n : Nat) (es : List ME) (fin : Option ME) (r : Str),
    (r = [] ∨ headIs (· == 59) r = true) → MEsOk cfg es (finText fin ++ r) → FinOk cfg fin r →
    (∀ e ∈ es, meFuel e (n - es.length - 1)) → (∀ e, fin = some e → meFuel e (n - es.length - 1)) →
    (esText es ++ finText fin ++ r).length + es.length + 2 < n →
    ∃ ks kf, getMailboxList cfg n (esText es ++ finText fin ++ r) =
        .ok (.node .mailboxList "mailbox-list" (ks ++ kf) (esDefects es ++ finDefects fin) [], r) ∧
      MEsIs cfg es (finText fin ++ r) ks ∧ FinIs cfg fin r kf) ∧
  (∀ (cfg : Cfg) (n : Nat) (es : List ME) (p : LP) (q : List Seg) (u : Str) (e : EExc),
    MEsOk cfg es (p.text ++ 64 :: (segsText q ++ u)) → (∀ x ∈ es, meFuel x (n - es.length)) →
    p.Ok cfg (64 :: (segsText q ++ u)) → LpPlain p → OptCfws q u → startsWith u (S "=?") = true →
    getEncodedWord cfg u "vtext" = .error e → e.isHpe = false → p.fuel + es.length + 1 < n →
    (esText es ++ p.text ++ 64 :: (segsText q ++ u)).length + es.length + 1 < n →
    getMailboxList cfg n (esText es ++ p.text ++ 64 :: (segsText q ++ u)) = .error e)

theorem mailboxListSpec_proven : MailboxListSpec := by
  refine ⟨?_, ?_⟩
  · intro cfg n es fin r hr hes hfin hf hff hl
    obtain ⟨ks, f1, f2⟩ := esLoop cfg (finText fin ++ r) es n [] [] hes
      (fun e he => meFuel_mono (hf e he) (by omega)) (by simp at hl ⊢; omega)
    unfold getMailboxList
    simp only [mkL, LC.defTy, List.append_assoc]
    rw [f1]
    cases fin with
    | none =>
      refine ⟨ks, [], ?_, f2, rfl⟩
      simp only [finText, List.nil_append, finDefects, List.append_nil]
      rw [mlEnd cfg (by simp at hl; omega) hr]
      try simp
    | some e =>
      obtain ⟨m, hm⟩ : ∃ m, n - es.length = m + 1 := ⟨n - es.length - 1, by omega⟩
      have hr' : r = [] ∨ headIs commaSemi r = true := by
        rcases hr with h | h
        · exact .inl h
        · right; cases r with
          | nil => simp [headIs] at h
          | cons c t => simp only [headIs, beq_iff_eq] at h ⊢; subst h; rfl
      obtain ⟨kf, g1, g2⟩ := meStep cfg m e r ([] ++ ks) ([] ++ esDefects es) hfin
        (meFuel_mono (hff e rfl) (by omega)) (by simp [finText] at hl ⊢; omega) hr'
      refine ⟨ks, kf, ?_, f2, g2⟩
      simp only [finText] at g1 ⊢
      rw [hm, g1]
      have : mlNext cfg m r (.node .mailboxList "mailbox-list" ([] ++ ks ++ kf) ([] ++ esDefects es ++ meDefects e) []) =
          mailboxListLoop cfg m r (.node .mailboxList "mailbox-list" ([] ++ ks ++ kf) ([] ++ esDefects es ++ meDefects e) []) := by
        unfold mlNext
        split
        · rcases hr with h | h
          · simp_all
          · simp_all [headIs]
        · rfl
      rw [this, mlEnd cfg (by simp [finText] at hl; omega) hr]
      simp [finDefects]
  · intro cfg n es p q u e hes hf hp hpl hq hs hew he hpf hl
    obtain ⟨ks, f1, -⟩ := esLoop cfg _ es n [] [] hes hf (by simp at hl ⊢; omega)
    obtain ⟨m, hm⟩ : ∃ m, n - es.length = m + 1 := ⟨n - es.length - 1, by omega⟩
    have hmb := mailboxRaiseSpec_proven cfg m p q u e hp hpl hq hs hew he (by omega)
      (by simp at hl ⊢; omega)
    obtain ⟨h59, hne⟩ := lp_head cfg hp (q := (· == 59)) (leader_ne 59 rfl) rfl (atomEnd_ne 59 rfl)
      (64 :: (segsText q ++ u))
    obtain ⟨c, t, hct⟩ := List.exists_cons_of_ne_nil hne
    have hc : (c == 59) = false := by rw [hct] at h59; simpa [headIs] using h59
    unfold getMailboxList
    simp only [mkL, LC.defTy, List.append_assoc]
    rw [f1, hm]
    rw [hct] at hmb ⊢
    unfold mailboxListLoop
    simp only [hc, Bool.false_eq_true, ↓reduceIte, hmb, he]
    rfl

end PyLean.TextLibs.Email
