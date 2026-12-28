import PyLean.TextLibs.Em.HvMime

/-! `get_msg_id`, `parse_message_id` and `parse_message_ids` (Lib/email/_header_value_parser.py:2109-2222), and the headers that call them -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Email

open PyLean.UnicodeObj

/-! ### One message id -/
def obsLeft : Defect := obsoleteHeader (S "obsolete id-left in msg-id")
def obsRight : Defect := obsoleteHeader (S "obsolete id-right in msg-id")
def noRight : Defect := invalidHeader (S "msg-id with no id-right")
def noEnd : Defect := invalidHeader (S "missing trailing '>' on msg-id")
/-- What a reader makes of a: it reads a token, or refuses with a HeaderParseError, or raises something else -/
def Refuses (r : EPy (Tok × Str)) : Prop := ∃ e, r = .error e ∧ e.isHpe = true
def Raises (r : EPy (Tok × Str)) (e : EExc) : Prop := r = .error e ∧ e.isHpe = false
/-- The part before the `@`: a dot-atom-text; if there is none, a local part in the obsolete form, which is a defect -/
inductive Left (cfg : Cfg) (n : Nat) (a : Str) : Except EExc (Tok × Str × List Defect) → Prop
  | dot {t r} (h : getDotAtomText n a = .ok (t, r)) : Left cfg n a (.ok (t, r, []))
  | obs {t r} (h : Refuses (getDotAtomText n a)) (h2 : getObsLocalPart cfg n a = .ok (t, r)) : Left cfg n a (.ok (t, r, [obsLeft]))
  | none (h : Refuses (getDotAtomText n a)) (h2 : Refuses (getObsLocalPart cfg n a)) : Left cfg n a (.error (.hpe (S "expected dot-atom-text or obs-id-left but found '" ++ a ++ S "'")))
  | exc1 {e} (h : Raises (getDotAtomText n a) e) : Left cfg n a (.error e)
  | exc2 {e} (h : Refuses (getDotAtomText n a)) (h2 : Raises (getObsLocalPart cfg n a) e) : Left cfg n a (.error e)
/-- The part behind the `@`: a dot-atom-text; if there is none, a literal in brackets; if there is none, a domain, which is a defect -/
inductive Right (cfg : Cfg) (n : Nat) (a : Str) : Except EExc (Tok × Str × List Defect) → Prop
  | dot {t r} (h : getDotAtomText n a = .ok (t, r)) : Right cfg n a (.ok (t, r, []))
  | lit {t r} (h : Refuses (getDotAtomText n a)) (h2 : getNoFoldLiteral a = .ok (t, r)) : Right cfg n a (.ok (t, r, []))
  | dom {t r} (h : Refuses (getDotAtomText n a)) (h2 : Refuses (getNoFoldLiteral a)) (h3 : getDomain cfg n a = .ok (t, r)) : Right cfg n a (.ok (t, r, [obsRight]))
  | none (h : Refuses (getDotAtomText n a)) (h2 : Refuses (getNoFoldLiteral a)) (h3 : Refuses (getDomain cfg n a)) :
      Right cfg n a (.error (.hpe (S "expected dot-atom-text, no-fold-literal or obs-id-right but found '" ++ a ++ S "'")))
  | exc1 {e} (h : Raises (getDotAtomText n a) e) : Right cfg n a (.error e)
  | exc2 {e} (h : Refuses (getDotAtomText n a)) (h2 : Raises (getNoFoldLiteral a) e) : Right cfg n a (.error e)
  | exc3 {e} (h : Refuses (getDotAtomText n a)) (h2 : Refuses (getNoFoldLiteral a)) (h3 : Raises (getDomain cfg n a) e) : Right cfg n a (.error e)
def idTok (ks : List Tok) (ds : List Defect) : Tok := .node .msgId "msg-id" ks ds []
def LT_ : Tok := VT [60] "msg-id-start"
def AT_ : Tok := VT [64] "address-at-symbol"
def GT_ : Tok := VT [62] "msg-id-end"
def afterGt (e : Str) : Str := if headIs (· == 62) e then e.drop 1 else e
abbrev GetN := Cfg → Nat → Str → EPy (Tok × Str)
/-- `get_msg_id(v)`: optional CFWS and `<`, else a HeaderParseError with what stands there. Then the left part. Without `@` behind it the id ends there, with a defect and with the `>` if it stands there; the CFWS behind it is not read. With `@` the right part follows; the token for `>` is there in each case, and a defect says if the text has none; then optional CFWS. The defects are listed in the order left part, right part, `>`. If a part is missing, or raises something else, that error leaves the function. For actual texts: two dot-atom-texts, and a literal in brackets. -/
def MsgIdLaw (f : GetN) : Prop := ∀ cfg n,
  (∀ v k r, Skip n v k r → headIs (· == 60) r = false → f cfg n v = .error (.hpe (S "expected msg-id but found '" ++ r ++ S "'"))) ∧
  (∀ v k a, Skip n v k (60 :: a) →
    (∀ e, Left cfg n a (.error e) → f cfg n v = .error e) ∧
    (∀ L b d, Left cfg n a (.ok (L, b, d)) →
      (headIs (· == 64) b = false → f cfg n v = .ok (idTok (k ++ [LT_, L] ++ opt (headIs (· == 62) b) GT_) (d ++ [noRight]), afterGt b)) ∧
      (∀ c e, b = 64 :: c → Right cfg n c (.error e) → f cfg n v = .error e) ∧
      (∀ c R e d2 k2 r, b = 64 :: c → Right cfg n c (.ok (R, e, d2)) → Skip n (afterGt e) k2 r →
        f cfg n v = .ok (idTok (k ++ [LT_, L, AT_, R, GT_] ++ k2) (d ++ d2 ++ opt (!headIs (· == 62) e) noEnd), r)))) ∧
  (∀ w xs y ys r, AtextRun w → (∀ x ∈ xs, AtextRun x) → AtextRun y → (∀ x ∈ ys, AtextRun x) → xs.length + 1 < n → ys.length + 1 < n → headIs isCfwsLeader r = false →
    ∃ k1 k2, DatKids w xs k1 ∧ DatKids y ys k2 ∧ f cfg n (60 :: (joinDots w xs ++ 64 :: (joinDots y ys ++ 62 :: r))) =
      .ok (idTok [LT_, .node .dotAtomText "dot-atom-text" k1 [] [], AT_, .node .dotAtomText "dot-atom-text" k2 [] [], GT_] [], r)) ∧
  (∀ w xs l s r, AtextRun w → (∀ x ∈ xs, AtextRun x) → xs.length + 1 < n → headIs isWsp s = false → Reads isBr s l false (93 :: 62 :: r) → headIs isCfwsLeader r = false →
    ∃ k1, DatKids w xs k1 ∧ f cfg n (60 :: (joinDots w xs ++ 64 :: 91 :: s)) =
      .ok (idTok [LT_, .node .dotAtomText "dot-atom-text" k1 [] [], AT_, .node .noFoldLiteral "no-fold-literal" [VT [91] "no-fold-literal-start", dtextTok l, VT [93] "no-fold-literal-end"] [] [], GT_] [], r))
/-! The body cut at its steps -/
def idLeft (cfg : Cfg) (n : Nat) (m : Tok) (value : Str) : EPy (Tok × Tok × Str) :=
  match getDotAtomText n value with
  | .ok (t, v) => .ok (m, t, v)
  | .error e => if !e.isHpe then .error e else match getObsLocalPart cfg n value with
    | .ok (t, v) => .ok (m.addDefect obsLeft, t, v)
    | .error e2 => if e2.isHpe then .error (.hpe (S "expected dot-atom-text or obs-id-left but found '" ++ value ++ S "'")) else .error e2
def idRight (cfg : Cfg) (n : Nat) (m : Tok) (value : Str) : EPy (Tok × Tok × Str) :=
  match getDotAtomText n value with
  | .ok (t, v) => .ok (m, t, v)
  | .error e => if !e.isHpe then .error e else match getNoFoldLiteral value with
    | .ok (t, v) => .ok (m, t, v)
    | .error e2 => if !e2.isHpe then .error e2 else match getDomain cfg n value with
      | .ok (t, v) => .ok (m.addDefect obsRight, t, v)
      | .error e3 => if e3.isHpe then .error (.hpe (S "expected dot-atom-text, no-fold-literal or obs-id-right but found '" ++ value ++ S "'")) else .error e3
def idEnd (n : Nat) (m : Tok) (value : Str) : EPy (Tok × Str) :=
  let p := match value with | 62 :: v => (m, v) | _ => (m.addDefect noEnd, value)
  optCfws n (p.1.push GT_) p.2
def idMid (cfg : Cfg) (n : Nat) (m : Tok) (value : Str) : EPy (Tok × Str) :=
  match value with
  | 64 :: value => idRight cfg n (m.push AT_) value >>= fun p => idEnd n (p.1.push p.2.1) p.2.2
  | _ => match value with
    | 62 :: v => .ok ((m.addDefect noRight).push GT_, v)
    | _ => .ok (m.addDefect noRight, value)
theorem idTail_eq (cfg : Cfg) (n : Nat) (m : Tok) (value : Str) : (do
    match value with
    | 64 :: value =>
      let m := m.push (VT [64] "address-at-symbol")
      let (m, tok, value) ←
        match getDotAtomText n value with
        | .ok (t, v) => pure (m, t, v)
        | .error e =>
          if !e.isHpe then throw e
          else match getNoFoldLiteral value with
            | .ok (t, v) => pure (m, t, v)
            | .error e2 =>
              if !e2.isHpe then throw e2
              else match getDomain cfg n value with
                | .ok (t, v) => pure (m.addDefect (obsoleteHeader (S "obsolete id-right in msg-id")), t, v)
                | .error e3 =>
                  if e3.isHpe then
                    throw (.hpe (S "expected dot-atom-text, no-fold-literal or obs-id-right but found '"
                      ++ value ++ S "'"))
                  else throw e3
      let m := m.push tok
      let (m, value) := match value with
        | 62 :: v => (m, v)
        | _ => (m.addDefect (invalidHeader (S "missing trailing '>' on msg-id")), value)
      optCfws n (m.push (VT [62] "msg-id-end")) value
    | _ =>
      let m := m.addDefect (invalidHeader (S "msg-id with no id-right"))
      match value with
      | 62 :: v => pure (m.push (VT [62] "msg-id-end"), v)
      | _ => pure (m, value) : EPy (Tok × Str)) = idMid cfg n m value := by
  unfold idMid
  split
  · next w =>
    unfold idRight
    cases h1 : getDotAtomText n w with
    | ok p => obtain ⟨t, u⟩ := p; rfl
    | error e =>
      simp only [bind, Except.bind]
      cases h2 : e.isHpe with
      | false => rfl
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, if_false]
        cases h3 : getNoFoldLiteral w with
        | ok p => obtain ⟨t, u⟩ := p; rfl
        | error e2 =>
          dsimp only
          cases h4 : e2.isHpe with
          | false => rfl
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, if_false]
            cases h5 : getDomain cfg n w with
            | ok p => obtain ⟨t, u⟩ := p; rfl
            | error e3 => dsimp only; cases h6 : e3.isHpe <;> rfl
  · split <;> rfl
theorem msgId_eq (cfg : Cfg) (n : Nat) (v : Str) : getMsgId cfg n v = optCfws n (mkL .msgId) v >>= fun p =>
    match p.2 with
    | 60 :: value => idLeft cfg n (p.1.push LT_) value >>= fun q => idMid cfg n (q.1.push q.2.1) q.2.2
    | value => .error (.hpe (S "expected msg-id but found '" ++ value ++ S "'")) := by
  unfold getMsgId
  cases optCfws n (mkL .msgId) v with
  | error e => rfl
  | ok p =>
    obtain ⟨m, value⟩ := p
    show (match value with | 60 :: value => _ | _ => _) = _
    split
    · next w =>
      show _ = idLeft cfg n (m.push LT_) w >>= _
      unfold idLeft
      cases h1 : getDotAtomText n w with
      | ok p => obtain ⟨t, u⟩ := p; exact idTail_eq cfg n _ _
      | error e =>
        dsimp only
        cases h2 : e.isHpe with
        | false => rfl
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, if_false]
          cases h3 : getObsLocalPart cfg n w with
          | ok p => obtain ⟨t, u⟩ := p; exact idTail_eq cfg n _ _
          | error e2 => dsimp only; cases h4 : e2.isHpe <;> rfl
    · next h => 
      show _ = (match value with | 60 :: value => _ | value => _)
      split
      · exact absurd rfl (h _)
      · rfl
theorem idLeft_ok {cfg : Cfg} {n : Nat} {a L b : Str} {t : Tok} {d : List Defect} (h : Left cfg n a (.ok (t, b, d))) (ks : List Tok) (ds : List Defect) :
    idLeft cfg n (idTok ks ds) a = .ok (idTok ks (ds ++ d), t, b) := by
  unfold idLeft
  cases h with
  | dot h => rw [h]; simp
  | obs h h2 => obtain ⟨e, h, q⟩ := h; rw [h]; simp only [q, h2]; rfl
theorem idLeft_err {cfg : Cfg} {n : Nat} {a : Str} {e : EExc} (h : Left cfg n a (.error e)) (m : Tok) : idLeft cfg n m a = .error e := by
  unfold idLeft
  cases h with
  | none h h2 => obtain ⟨e, h, q⟩ := h; obtain ⟨e2, h2, q2⟩ := h2; rw [h]; simp only [q, h2, q2]; rfl
  | exc1 h => rw [h.1]; simp only [h.2]; rfl
  | exc2 h h2 => obtain ⟨e, h, q⟩ := h; rw [h]; simp only [q, h2.1, h2.2]; rfl
theorem idRight_ok {cfg : Cfg} {n : Nat} {a b : Str} {t : Tok} {d : List Defect} (h : Right cfg n a (.ok (t, b, d))) (ks : List Tok) (ds : List Defect) :
    idRight cfg n (idTok ks ds) a = .ok (idTok ks (ds ++ d), t, b) := by
  unfold idRight
  cases h with
  | dot h => rw [h]; simp
  | lit h h2 => obtain ⟨e, h, q⟩ := h; rw [h]; simp only [q, h2]; simp
  | dom h h2 h3 => obtain ⟨e, h, q⟩ := h; obtain ⟨e2, h2, q2⟩ := h2; rw [h]; simp only [q, h2, q2, h3]; rfl
theorem idRight_err {cfg : Cfg} {n : Nat} {a : Str} {e : EExc} (h : Right cfg n a (.error e)) (m : Tok) : idRight cfg n m a = .error e := by
  unfold idRight
  cases h with
  | none h h2 h3 => obtain ⟨e, h, q⟩ := h; obtain ⟨e2, h2, q2⟩ := h2; obtain ⟨e3, h3, q3⟩ := h3; rw [h]; simp only [q, h2, q2, h3, q3]; rfl
  | exc1 h => rw [h.1]; simp only [h.2]; rfl
  | exc2 h h2 => obtain ⟨e, h, q⟩ := h; rw [h]; simp only [q, h2.1, h2.2]; rfl
  | exc3 h h2 h3 => obtain ⟨e, h, q⟩ := h; obtain ⟨e2, h2, q2⟩ := h2; rw [h]; simp only [q, h2, q2, h3.1, h3.2]; rfl
theorem idEnd_no (n : Nat) (m : Tok) {e : Str} (q : headIs (· == 62) e = false) : idEnd n m e = optCfws n ((m.addDefect noEnd).push GT_) e := by
  unfold idEnd
  split
  · cases q
  · rfl
theorem at_ends {c : Nat} (h : c = 64 ∨ c = 62) (r : Str) : (c :: r = [] ∨ (headIs isAtomEnd (c :: r) = true ∧ headIs (· == 46) (c :: r) = false)) := by
  rcases h with rfl | rfl <;> exact .inr ⟨rfl, rfl⟩
theorem msgIdLaw_proven : MsgIdLaw getMsgId := by
  intro cfg n
  have p1 : ∀ v k r, Skip n v k r → headIs (· == 60) r = false → getMsgId cfg n v = .error (.hpe (S "expected msg-id but found '" ++ r ++ S "'")) := by
    intro v k r h h2
    rw [msgId_eq, show mkL .msgId = .node .msgId "msg-id" [] [] [] from rfl, skip_opt h]
    show (match r with | 60 :: value => _ | value => _) = _
    split
    · cases h2
    · rfl
  have p2 : ∀ v k a, Skip n v k (60 :: a) →
    (∀ e, Left cfg n a (.error e) → getMsgId cfg n v = .error e) ∧
    (∀ L b d, Left cfg n a (.ok (L, b, d)) →
      (headIs (· == 64) b = false → getMsgId cfg n v = .ok (idTok (k ++ [LT_, L] ++ opt (headIs (· == 62) b) GT_) (d ++ [noRight]), afterGt b)) ∧
      (∀ c e, b = 64 :: c → Right cfg n c (.error e) → getMsgId cfg n v = .error e) ∧
      (∀ c R e d2 k2 r, b = 64 :: c → Right cfg n c (.ok (R, e, d2)) → Skip n (afterGt e) k2 r →
        getMsgId cfg n v = .ok (idTok (k ++ [LT_, L, AT_, R, GT_] ++ k2) (d ++ d2 ++ opt (!headIs (· == 62) e) noEnd), r))) := by
    intro v k a h
    have st : getMsgId cfg n v = idLeft cfg n (idTok (k ++ [LT_]) []) a >>= fun q => idMid cfg n (q.1.push q.2.1) q.2.2 := by
      rw [msgId_eq, show mkL .msgId = .node .msgId "msg-id" [] [] [] from rfl, skip_opt h]; rfl
    refine ⟨fun e he => by rw [st, idLeft_err he]; rfl, fun L b d hl => ?_⟩
    have st2 : getMsgId cfg n v = idMid cfg n (idTok (k ++ [LT_] ++ [L]) d) b := by
      rw [st, idLeft_ok (L := a) hl]; rfl
    refine ⟨fun hb => ?_, fun c e hb he => ?_, fun c R e d2 k2 r hb hr hs => ?_⟩
    · rw [st2]; unfold idMid
      split
      · cases hb
      · split
        · simp [idTok, Tok.addDefect, Tok.push, opt, afterGt, headIs]
        · next h => 
          have : headIs (· == 62) b = false := by
            cases b with
            | nil => rfl
            | cons x t => simp only [headIs, beq_eq_false_iff_ne]; intro e; subst e; exact h _ rfl
          simp [idTok, Tok.addDefect, opt, afterGt, this]
    · subst hb; rw [st2]; show (idRight cfg n _ c >>= _) = _; rw [idRight_err he]; rfl
    · subst hb; rw [st2]
      show (idRight cfg n (idTok (k ++ [LT_] ++ [L] ++ [AT_]) d) c >>= _) = _
      rw [idRight_ok hr]
      show idEnd n (idTok (k ++ [LT_] ++ [L] ++ [AT_] ++ [R]) (d ++ d2)) e = _
      by_cases q : headIs (· == 62) e = true
      · obtain ⟨t, rfl⟩ : ∃ t, e = 62 :: t := by
          cases e with
          | nil => cases q
          | cons x t => simp only [headIs, beq_iff_eq] at q; subst q; exact ⟨_, rfl⟩
        show optCfws n (.node .msgId "msg-id" (k ++ [LT_] ++ [L] ++ [AT_] ++ [R] ++ [GT_]) (d ++ d2) []) t = _
        have hs : Skip n t k2 r := hs
        rw [skip_opt hs]; simp [idTok, opt, headIs]
      · have q : headIs (· == 62) e = false := by simpa using q
        rw [idEnd_no n _ q]
        unfold afterGt at hs; rw [if_neg (by rw [q]; simp)] at hs
        show optCfws n (.node .msgId "msg-id" (k ++ [LT_] ++ [L] ++ [AT_] ++ [R] ++ [GT_]) (d ++ d2 ++ [noEnd]) []) e = _
        rw [skip_opt hs]; simp [idTok, opt, q]
  refine ⟨p1, p2, fun w xs y ys r hw hx hy hz l1 l2 hr => ?_, fun w xs l s r hw hx l1 hs R hr => ?_⟩
  · obtain ⟨k1, a, b⟩ := dotAtomTextSpec_proven.1 n w xs (64 :: (joinDots y ys ++ 62 :: r)) hw hx (at_ends (.inl rfl) _) l1
    obtain ⟨k2, c, d⟩ := dotAtomTextSpec_proven.1 n y ys (62 :: r) hy hz (at_ends (.inr rfl) _) l2
    refine ⟨k1, k2, b, d, ?_⟩
    exact ((p2 _ [] _ (noskip rfl)).2 _ _ _ (.dot a)).2.2 _ _ _ _ [] r rfl (.dot c) (noskip hr)
  · obtain ⟨k1, a, b⟩ := dotAtomTextSpec_proven.1 n w xs (64 :: 91 :: s) hw hx (at_ends (.inl rfl) _) l1
    refine ⟨k1, b, ?_⟩
    have c : Refuses (getDotAtomText n (91 :: s)) := ⟨_, dotAtomTextSpec_proven.2.2 n _ (.inr rfl), rfl⟩
    have d := noFoldLaw_proven.2.2.2 s l false _ hs R
    exact ((p2 _ [] _ (noskip rfl)).2 _ _ _ (.dot a)).2.2 _ _ _ _ [] r rfl (.lit c d) (noskip hr)

/-! ### `parse_message_id` and `parse_message_ids` -/
def badId (e : EExc) : Defect := invalidHeader (S "Invalid msg-id: " ++ excRepr e)
def commaD : Defect := invalidHeader (S "comma in msg-id list")
def commaT : Tok := WT [32] "invalid-comma-replacement"
abbrev Whole := Cfg → Nat → Str → EPy Tok
/-- `parse_message_id(v)`: the token that get_msg_id reads is the only element, and text that it leaves is no element but is named in a defect. If get_msg_id refuses v, the elements are those that get_unstructured makes of the whole v, and the defect names the refusal; other exceptions leave the function. -/
def ParseIdLaw (f : Whole) : Prop := ∀ cfg n v,
  (∀ t r, getMsgId cfg n v = .ok (t, r) → f cfg n v = .ok (.node .messageId "message-id" [t] (opt (!r.isEmpty) (invalidHeader (S "Unexpected " ++ unicodeRepr r))) [])) ∧
  (∀ e, Raises (getMsgId cfg n v) e → f cfg n v = .error e) ∧
  (∀ e, getMsgId cfg n v = .error e → e.isHpe = true →
    (∀ u, getUnstructured cfg n v = .ok u → f cfg n v = .ok (.node .invalidMessageId "invalid-message-id" u.kids [badId e] [])) ∧
    (∀ e2, getUnstructured cfg n v = .error e2 → f cfg n v = .error e2))
theorem parseIdLaw_proven : ParseIdLaw parseMessageId := by
  intro cfg n v
  refine ⟨fun t r h => ?_, fun e h => ?_, fun e h q => ⟨fun u hu => ?_, fun e2 hu => ?_⟩⟩
  · unfold parseMessageId; rw [h]; cases r <;> rfl
  · unfold parseMessageId; rw [h.1]; simp only [h.2]; rfl
  · unfold parseMessageId; rw [h]; simp only [q, if_true, hu]; rfl
  · unfold parseMessageId; rw [h]; simp only [q, if_true, hu]; rfl
/-- How `parse_message_ids` reads v: a comma is one element (a blank) and a defect; else get_msg_id reads one id; if it refuses, everything from there on is one InvalidMessageID, and the list ends; if it raises something else, so does the function. n only bounds the loops. -/
inductive Ids (cfg : Cfg) : Nat → Str → Except EExc (List Tok × List Defect) → Prop
  | nil {n} : Ids cfg (n + 1) [] (.ok ([], []))
  | comma {n v l d} (h : Ids cfg n v (.ok (l, d))) : Ids cfg (n + 1) (44 :: v) (.ok (commaT :: l, commaD :: d))
  | commaE {n v e} (h : Ids cfg n v (.error e)) : Ids cfg (n + 1) (44 :: v) (.error e)
  | id {n v t r l d} (h0 : v ≠ []) (h1 : headIs (· == 44) v = false) (h2 : getMsgId cfg n v = .ok (t, r)) (h : Ids cfg n r (.ok (l, d))) : Ids cfg (n + 1) v (.ok (t :: l, d))
  | idE {n v t r e} (h0 : v ≠ []) (h1 : headIs (· == 44) v = false) (h2 : getMsgId cfg n v = .ok (t, r)) (h : Ids cfg n r (.error e)) : Ids cfg (n + 1) v (.error e)
  | bad {n v e u} (h0 : v ≠ []) (h1 : headIs (· == 44) v = false) (h2 : getMsgId cfg n v = .error e) (h3 : e.isHpe = true) (h4 : getUnstructured cfg n v = .ok u) :
      Ids cfg (n + 1) v (.ok ([.node .invalidMessageId "invalid-message-id" u.kids [] []], [badId e]))
  | badE {n v e e2} (h0 : v ≠ []) (h1 : headIs (· == 44) v = false) (h2 : getMsgId cfg n v = .error e) (h3 : e.isHpe = true) (h4 : getUnstructured cfg n v = .error e2) : Ids cfg (n + 1) v (.error e2)
  | exc {n v e} (h0 : v ≠ []) (h1 : headIs (· == 44) v = false) (h2 : Raises (getMsgId cfg n v) e) : Ids cfg (n + 1) v (.error e)
def idList (l : List Tok) (d : List Defect) : Tok := .node .messageIdList (LC.defTy .messageIdList) l d []
/-- `parse_message_ids(v)` is the list that this reading gives; and each v has a reading, unless the bound of the model runs out -/
def ParseIdsLaw (f : Whole) : Prop := ∀ cfg n v,
  (∀ l d, Ids cfg n v (.ok (l, d)) → f cfg n v = .ok (idList l d)) ∧ (∀ e, Ids cfg n v (.error e) → f cfg n v = .error e) ∧ (f cfg n v = .error .fuel ∨ ∃ r, Ids cfg n v r)
theorem head44 {v : Str} (h0 : v ≠ []) (h1 : headIs (· == 44) v = false) (cfg : Cfg) (n : Nat) (l : Tok) :
    messageIdsLoop cfg (n + 1) v l = match getMsgId cfg n v with
      | .ok (tok, v) => messageIdsLoop cfg n v (l.push tok)
      | .error e => if e.isHpe then (match getUnstructured cfg n v with | .ok tok => .ok ((l.push (mkL .invalidMessageId tok.kids)).addDefect (badId e)) | .error e2 => .error e2) else .error e := by
  rw [messageIdsLoop]
  · cases getMsgId cfg n v with
    | ok p => rfl
    | error e =>
      dsimp only
      cases h : e.isHpe with
      | false => rfl
      | true => simp only [if_true]; cases getUnstructured cfg n v <;> rfl
  · exact h0
  · intro w e; subst e; cases h1
theorem ids_ok {cfg : Cfg} {n : Nat} {v : Str} {r : Except EExc (List Tok × List Defect)} (h : Ids cfg n v r) : ∀ L D,
    messageIdsLoop cfg n v (idList L D) = match r with | .ok (l, d) => .ok (idList (L ++ l) (D ++ d)) | .error e => .error e := by
  induction h with
  | nil => intro L D; simp [messageIdsLoop]; rfl
  | comma h ih => intro L D; show messageIdsLoop cfg _ _ (idList (L ++ [commaT]) (D ++ [commaD])) = _; rw [ih]; simp
  | commaE h ih => intro L D; show messageIdsLoop cfg _ _ (idList (L ++ [commaT]) (D ++ [commaD])) = _; rw [ih]
  | id h0 h1 h2 h ih => intro L D; rw [head44 h0 h1, h2]; show messageIdsLoop cfg _ _ (idList (L ++ [_]) D) = _; rw [ih]; simp
  | idE h0 h1 h2 h ih => intro L D; rw [head44 h0 h1, h2]; show messageIdsLoop cfg _ _ (idList (L ++ [_]) D) = _; rw [ih]
  | bad h0 h1 h2 h3 h4 => intro L D; rw [head44 h0 h1, h2]; simp only [h3, if_true, h4]; rfl
  | badE h0 h1 h2 h3 h4 => intro L D; rw [head44 h0 h1, h2]; simp only [h3, if_true, h4]
  | exc h0 h1 h2 => intro L D; rw [head44 h0 h1, h2.1]; simp only [h2.2]; rfl
theorem ids_ex (cfg : Cfg) : ∀ n v L, messageIdsLoop cfg n v L = .error .fuel ∨ ∃ r, Ids cfg n v r
  | 0, _, _ => .inl rfl
  | n + 1, [], _ => .inr ⟨_, .nil⟩
  | n + 1, c :: v, L => by
    by_cases hc : c = 44
    · subst hc
      rcases ids_ex cfg n v ((L.addDefect commaD).push commaT) with h | ⟨r, h⟩
      · exact .inl h
      · cases r with
        | ok p => exact .inr ⟨_, .comma h⟩
        | error e => exact .inr ⟨_, .commaE h⟩
    · have h0 : c :: v ≠ [] := by simp
      have h1 : headIs (· == 44) (c :: v) = false := by simpa [headIs] using hc
      cases h2 : getMsgId cfg n (c :: v) with
      | ok p =>
        obtain ⟨t, r⟩ := p
        rcases ids_ex cfg n r (L.push t) with h | ⟨x, h⟩
        · left; rw [head44 h0 h1, h2]; exact h
        · cases x with
          | ok p => exact .inr ⟨_, .id h0 h1 h2 h⟩
          | error e => exact .inr ⟨_, .idE h0 h1 h2 h⟩
      | error e =>
        cases h3 : e.isHpe with
        | false => exact .inr ⟨_, .exc h0 h1 ⟨h2, h3⟩⟩
        | true =>
          cases h4 : getUnstructured cfg n (c :: v) with
          | ok u => exact .inr ⟨_, .bad h0 h1 h2 h3 h4⟩
          | error e2 => exact .inr ⟨_, .badE h0 h1 h2 h3 h4⟩
theorem parseIdsLaw_proven : ParseIdsLaw parseMessageIds := by
  intro cfg n v
  have e : parseMessageIds cfg n v = messageIdsLoop cfg n v (idList [] []) := rfl
  exact ⟨fun l d h => by rw [e, ids_ok h]; simp, fun x h => by rw [e, ids_ok h], by rw [e]; exact ids_ex cfg n v _⟩

/-! ### The headers Message-ID and References -/
/-- `MessageIDHeader.parse`, :528-532 -/
def midParse (cfg : Cfg) (n : Nat) (v : Str) (d0 : List Defect) : Kw :=
  match parseMessageId cfg n v with
  | .ok t => (treeKw d0 t, Option.none)
  | .error e => ([("defects", .defs d0)], some e)
/-- `ReferencesHeader.parse`, :540-544 -/
def refParse (cfg : Cfg) (n : Nat) (v : Str) (d0 : List Defect) : Kw :=
  match parseMessageIds cfg n v with
  | .ok t => (treeKw d0 t, Option.none)
  | .error e => ([("defects", .defs d0)], some e)
/-- `MessageIDHeader.parse(v, kwds)`: decoded is the text of the id that is read, without the text behind it, which only a defect names; of a v that is no id, decoded is the text of get_unstructured, which is v if no encoded word in it decodes. The defects are added to those that are there: first the one of parse_message_id, then those of the id, then those of its elements. -/
def MidHeaderLaw (f : Cfg → Nat → Str → List Defect → Kw) : Prop := ∀ cfg n v d0,
  (∀ ks ds r, getMsgId cfg n v = .ok (idTok ks ds, r) → f cfg n v d0 =
    ([("defects", .defs (d0 ++ (opt (!r.isEmpty) (invalidHeader (S "Unexpected " ++ unicodeRepr r)) ++ (ds ++ allDefectsL ks)))), ("parse_tree", .tree (.node .messageId "message-id" [idTok ks ds] (opt (!r.isEmpty) (invalidHeader (S "Unexpected " ++ unicodeRepr r))) [])), ("decoded", .text (strs ks))], Option.none)) ∧
  (∀ e u, getMsgId cfg n v = .error e → e.isHpe = true → getUnstructured cfg n v = .ok u → f cfg n v d0 =
    ([("defects", .defs (d0 ++ (badId e :: allDefectsL u.kids))), ("parse_tree", .tree (.node .invalidMessageId "invalid-message-id" u.kids [badId e] [])), ("decoded", .text (strs u.kids))], Option.none)) ∧
  (∀ e, getMsgId cfg n v = .error e → e.isHpe = true → (∀ s, cfg.dec s = .caught) → v.length < n → (f cfg n v d0).1.drop 2 = [("decoded", .text v)]) ∧
  (∀ e, (Raises (getMsgId cfg n v) e ∨ (Refuses (getMsgId cfg n v) ∧ getUnstructured cfg n v = .error e)) → f cfg n v d0 = ([("defects", .defs d0)], some e))
theorem str_kids (u : Tok) (h : ∃ ty ks ds a, u = .node .unstructured ty ks ds a) : strs u.kids = u.str := by obtain ⟨_, _, _, _, rfl⟩ := h; simp [Tok.kids, Tok.str]
theorem midHeaderLaw_proven : MidHeaderLaw midParse := by
  intro cfg n v d0
  obtain ⟨a, b, c⟩ := parseIdLaw_proven cfg n v
  have hb : ∀ e u, getMsgId cfg n v = .error e → e.isHpe = true → getUnstructured cfg n v = .ok u → midParse cfg n v d0 =
    ([("defects", .defs (d0 ++ (badId e :: allDefectsL u.kids))), ("parse_tree", .tree (.node .invalidMessageId "invalid-message-id" u.kids [badId e] [])), ("decoded", .text (strs u.kids))], Option.none) := fun e u h1 h2 h3 => by
    unfold midParse; rw [(c e h1 h2).1 u h3]; simp [treeKw, Tok.allDefects, Tok.str]
  refine ⟨fun ks ds r h => ?_, hb, fun e h1 h2 h3 h4 => ?_, fun e h => ?_⟩
  · unfold midParse; rw [a _ _ h]; simp [treeKw, Tok.allDefects, allDefectsL, Tok.str, strs, idTok]
  · obtain ⟨u, hu⟩ := unstructuredSpec_proven.1 cfg v n (fun s c m e => by rw [h3 s] at e; cases e) h4
    rw [hb e u h1 h2 hu, ← (unstructuredSpec_proven.2 cfg v n u h3 hu).1, ← str_kids u ?_]; rfl
    obtain ⟨ks', e, _⟩ := unstructLoop_caught h3 n _ _ _ _ _ u hu
    exact ⟨_, _, _, _, e⟩
  · unfold midParse
    rcases h with h | ⟨⟨e1, h, q⟩, h2⟩
    · rw [b e h]
    · rw [(c e1 h q).2 e h2]
/-- `ReferencesHeader.parse(v, kwds)` for the reading of v: decoded is the text of the ids one after another, with a blank for each comma; the defects of the list come first, then those of the ids. -/
def RefHeaderLaw (f : Cfg → Nat → Str → List Defect → Kw) : Prop := ∀ cfg n v d0,
  (∀ l d, Ids cfg n v (.ok (l, d)) → f cfg n v d0 = ([("defects", .defs (d0 ++ (d ++ allDefectsL l))), ("parse_tree", .tree (idList l d)), ("decoded", .text (strs l))], Option.none)) ∧
  (∀ e, Ids cfg n v (.error e) → f cfg n v d0 = ([("defects", .defs d0)], some e)) ∧ ((f cfg n v d0).2 = some .fuel ∨ ∃ r, Ids cfg n v r)
theorem refHeaderLaw_proven : RefHeaderLaw refParse := by
  intro cfg n v d0
  obtain ⟨a, b, c⟩ := parseIdsLaw_proven cfg n v
  refine ⟨fun l d h => by unfold refParse; rw [a l d h]; simp [treeKw, idList, Tok.allDefects, Tok.str], fun e h => by unfold refParse; rw [b e h], ?_⟩
  rcases c with c | c
  · left; unfold refParse; rw [c]
  · exact .inr c

/-! ### Wrong functions -/
def atT (s : Str) : Tok := .node .dotAtomText "dot-atom-text" [.term .val s "atext" []] [] []
theorem left_a (r : Str) (h : getDotAtomText 9 (97 :: r) = .ok (atT [97], r)) : Left cfgCaught 9 (97 :: r) (.ok (atT [97], r, [])) := .dot h
/-- UnboundLocalError for each v that is no plain id (the function of the note) -/
theorem id_wrong1 : ¬ MsgIdLaw (fun cfg n v => match getMsgId cfg n v with | .error (.hpe _) => .error unboundPos | r => r) := by
  intro h; exact absurd (congrArg view ((h cfgCaught 9).1 [] [] [] (noskip rfl) rfl)) (by decide +kernel)
/-- An id without a right part is refused -/
theorem id_wrong2 : ¬ MsgIdLaw (fun cfg n v => match getMsgId cfg n v with | .ok (.node c ty ks ds a, r) => if noRight ∈ ds then .error (.hpe (S "msg-id with no id-right")) else .ok (.node c ty ks ds a, r) | r => r) := by
  intro h
  have := (((h cfgCaught 9).2.1 (S "<a>") [] (S "a>") (noskip rfl)).2 _ _ _ (left_a [62] (by rfl))).1 rfl
  exact absurd (congrArg view this) (by decide +kernel)
/-- Without `>` at the end there is no token for it -/
theorem id_wrong3 : ¬ MsgIdLaw (fun cfg n v => match getMsgId cfg n v with | .ok (.node c ty ks ds a, r) => .ok (.node c ty (if noEnd ∈ ds then ks.dropLast else ks) ds a, r) | r => r) := by
  intro h
  have := (((h cfgCaught 9).2.1 (S "<a@b") [] (S "a@b") (noskip rfl)).2 _ _ _ (left_a (S "@b") (by rfl))).2.2 (S "b") (atT [98]) [] [] [] [] rfl (.dot (by rfl)) (noskip rfl)
  exact absurd (congrArg view this) (by decide +kernel)
/-- The text behind the id is dropped -/
theorem id_wrong4 : ¬ MsgIdLaw (fun cfg n v => match getMsgId cfg n v with | .ok (t, _) => .ok (t, []) | r => r) := by
  intro h
  have := (((h cfgCaught 9).2.1 (S "<a@b>x") [] (S "a@b>x") (noskip rfl)).2 _ _ _ (left_a (S "@b>x") (by rfl))).2.2 (S "b>x") (atT [98]) (S ">x") [] [] (S "x") rfl (.dot (by rfl)) (noskip rfl)
  exact absurd (congrArg view this) (by decide +kernel)
/-- A literal in brackets is the obsolete form -/
theorem id_wrong5 : ¬ MsgIdLaw (fun cfg n v => match getMsgId cfg n v with | .ok (.node c ty ks ds a, r) => .ok (.node c ty ks (if (ks.any (·.ty == "no-fold-literal")) then ds ++ [obsRight] else ds) a, r) | r => r) := by
  intro h
  obtain ⟨k1, -, e⟩ := (h cfgCaught 9).2.2.2 [97] [] [.c 98] (S "b]>") [] ⟨by decide, by decide +kernel⟩ (by simp) (by decide) rfl ⟨by decide, by decide, .inr (.inr ⟨rfl, rfl⟩)⟩ rfl
  have e := congrArg (fun x : EPy (Tok × Str) => match x with | .ok (t, _) => t.ds | _ => [obsLeft]) e
  exact absurd (e.trans (rfl : _ = ([] : List Defect))) (by decide +kernel)
def abTok : Tok := idTok [LT_, atT [97], AT_, atT [98], GT_] []
theorem ab_x : getMsgId cfgCaught 9 (S "<a@b>x") = .ok (abTok, [120]) := by rfl
theorem ab_ : getMsgId cfgCaught 9 (S "<a@b>") = .ok (abTok, []) := by rfl
def eX : EExc := .hpe (S "expected msg-id but found 'x'")
theorem ex_x : getMsgId cfgCaught 9 [120] = .error eX := by rfl
theorem un_x : ∃ u, getUnstructured cfgCaught 9 [120] = .ok u := unstructuredSpec_proven.1 cfgCaught [120] 9 (fun s c m e => by cases e) (by decide)
/-- The text behind the id is passed over without a defect -/
theorem pid_wrong1 : ¬ ParseIdLaw (fun cfg n v => match getMsgId cfg n v with | .ok (t, _) => .ok (.node .messageId "message-id" [t] [] []) | _ => parseMessageId cfg n v) := by
  intro h; exact absurd (congrArg mview ((h cfgCaught 9 (S "<a@b>x")).1 _ _ ab_x)) (by decide +kernel)
/-- A text that is no id is refused -/
theorem pid_wrong2 : ¬ ParseIdLaw (fun cfg n v => match getMsgId cfg n v with | .error e => .error e | _ => parseMessageId cfg n v) := by
  intro h; obtain ⟨u, hu⟩ := un_x
  have := ((h cfgCaught 9 [120]).2.2 _ ex_x rfl).1 u hu
  dsimp only at this; rw [ex_x] at this; cases this
/-- The defect names only the message of the refusal -/
theorem pid_wrong3 : ¬ ParseIdLaw (fun cfg n v => match getMsgId cfg n v, getUnstructured cfg n v with
    | .error (.hpe m), .ok u => .ok (.node .invalidMessageId "invalid-message-id" u.kids [invalidHeader (S "Invalid msg-id: " ++ m)] []) | _, _ => parseMessageId cfg n v) := by
  intro h; obtain ⟨u, hu⟩ := un_x
  have := ((h cfgCaught 9 [120]).2.2 _ ex_x rfl).1 u hu
  dsimp only at this; rw [ex_x, hu] at this
  injection this with this; injection this with _ _ _ d
  exact absurd d (by decide +kernel)
/-- A comma between ids has no defect -/
theorem pids_wrong1 : ¬ ParseIdsLaw (fun cfg n v => match parseMessageIds cfg n v with | .ok (.node c ty ks ds a) => .ok (.node c ty ks (ds.filter (· != commaD)) a) | r => r) := by
  intro h; exact absurd (congrArg mview ((h cfgCaught 9 [44]).1 _ _ (.comma .nil))) (by decide +kernel)
/-- An element that is no id ends the function with its error -/
theorem pids_wrong2 : ¬ ParseIdsLaw (fun cfg n v => match n, v with | n + 1, [120] => (match getMsgId cfg n [120] with | .error e => .error e | _ => .ok default) | n, v => parseMessageIds cfg n v) := by
  intro h; obtain ⟨u, hu⟩ := un_x
  have := (h cfgCaught 10 [120]).1 _ _ (.bad (by decide) rfl ex_x rfl hu)
  have this : (.error eX : EPy Tok) = .ok (idList [.node .invalidMessageId "invalid-message-id" u.kids [] []] [badId eX]) := this
  cases this
/-- Only the first id is read -/
theorem pids_wrong3 : ¬ ParseIdsLaw (fun cfg n v => match parseMessageIds cfg n v with | .ok (.node c ty ks ds a) => .ok (.node c ty (ks.take 1) ds a) | r => r) := by
  intro h
  exact absurd (congrArg mview ((h cfgCaught 11 (44 :: S "<a@b>")).1 _ _ (.comma (.id (by decide) rfl ab_ .nil)))) (by decide +kernel)
/-- decoded is the text as it was given -/
theorem mid_wrong1 : ¬ MidHeaderLaw (fun cfg n v d0 => let k := midParse cfg n v d0; (k.1.map fun x => match x.2 with | .text _ => (x.1, .text v) | _ => x, k.2)) := by
  intro h; exact absurd (congrArg kwView ((h cfgCaught 9 (S "<a@b>x") []).1 _ _ _ ab_x)) (by decide +kernel)
/-- The defects that were there are lost -/
theorem mid_wrong2 : ¬ MidHeaderLaw (fun cfg n v _ => midParse cfg n v []) := by
  intro h; exact absurd (congrArg kwView ((h cfgCaught 9 (S "<a@b>") [excess]).1 _ _ _ ab_)) (by decide +kernel)
/-- A text that is no id has an empty decoded text -/
theorem mid_wrong3 : ¬ MidHeaderLaw (fun cfg n v d0 => match getMsgId cfg n v with | .error _ => ([("defects", .defs d0), ("parse_tree", .tree default), ("decoded", .text [])], Option.none) | _ => midParse cfg n v d0) := by
  intro h
  have := (h cfgCaught 9 [120] []).2.2.1 _ ex_x rfl caught_all (by decide)
  dsimp only at this; rw [ex_x] at this
  exact absurd (congrArg (fun l => (kwView (l, Option.none)).1) this) (by decide +kernel)
/-- decoded keeps the commas -/
theorem ref_wrong1 : ¬ RefHeaderLaw (fun cfg n v d0 => let k := refParse cfg n v d0; (k.1.map fun x => match x.2 with | .text _ => (x.1, .text v) | _ => x, k.2)) := by
  intro h; exact absurd (congrArg kwView ((h cfgCaught 9 [44] []).1 _ _ (.comma .nil))) (by decide +kernel)
/-- The defects that were there are lost -/
theorem ref_wrong2 : ¬ RefHeaderLaw (fun cfg n v _ => refParse cfg n v []) := by
  intro h; exact absurd (congrArg kwView ((h cfgCaught 9 [44] [excess]).1 _ _ (.comma .nil))) (by decide +kernel)
/-- The defects of the list are not added -/
theorem ref_wrong3 : ¬ RefHeaderLaw (fun cfg n v d0 => match parseMessageIds cfg n v with | .ok t => ([("defects", .defs (d0 ++ allDefectsL t.kids)), ("parse_tree", .tree t), ("decoded", .text t.str)], Option.none) | .error e => ([("defects", .defs d0)], some e)) := by
  intro h; exact absurd (congrArg kwView ((h cfgCaught 9 [44] []).1 _ _ (.comma .nil))) (by decide +kernel)

def MsgIdLawHere : Prop := MsgIdLaw getMsgId
def ParseIdLawHere : Prop := ParseIdLaw parseMessageId
def ParseIdsLawHere : Prop := ParseIdsLaw parseMessageIds
def MidHeaderLawHere : Prop := MidHeaderLaw midParse
def RefHeaderLawHere : Prop := RefHeaderLaw refParse
theorem msgIdLawHere : MsgIdLawHere := msgIdLaw_proven
theorem parseIdLawHere : ParseIdLawHere := parseIdLaw_proven
theorem parseIdsLawHere : ParseIdsLawHere := parseIdsLaw_proven
theorem midHeaderLawHere : MidHeaderLawHere := midHeaderLaw_proven
theorem refHeaderLawHere : RefHeaderLawHere := refHeaderLaw_proven
end PyLean.TextLibs.Email
