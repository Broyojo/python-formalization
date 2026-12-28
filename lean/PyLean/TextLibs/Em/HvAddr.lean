import PyLean.TextLibs.Em.HvMime
import PyLean.TextLibs.EmailAccessGen
import PyLean.TextLibs.EmailAngle
import PyLean.TextLibs.EmailAddrList

/-! `Address.__init__` and `AddressHeader.value_parser` (Lib/email/headerregistry.py:12-55, 329-333) on actual texts -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Email

open PyLean.UnicodeObj

/-- What `Address()` raises: an own error, an exception of the parser, or the first defect -/
inductive AExc
  | value (m : Str) | type (m : Str) | parser (e : EExc) | defect (d : Defect)
  deriving DecidableEq
def crlf (s : Str) : Bool := s.contains 13 || s.contains 10
def tr : Option Str → Bool | some s => !s.isEmpty | none => false
abbrev AInit := Cfg → Nat → Option Str → Option Str → Option Str → Option Str → Except AExc (Option Str × Option Str × Option Str)
def badChars : AExc := .value (S "invalid arguments; address parts cannot contain CR or LF")
def bothGiven : AExc := .type (S "addrspec specified when username and/or domain also specified")
def leftOver (t : Str) (a : Str) : AExc := .value (S "Invalid addr_spec; only '" ++ t ++ S "' could be parsed from '" ++ a ++ S "'")
/-- After the test for CR and LF -/
def addrRest : AInit := fun cfg n dn us dm as_ =>
  match as_ with
  | none => .ok (dn, us, dm)
  | some a =>
    if tr us || tr dm then .error bothGiven else
    match getAddrSpec cfg n a with
    | .error e => .error (.parser e)
    | .ok (t, rest) =>
      if !rest.isEmpty then .error (leftOver t.str a) else
      match t.allDefects with
      | d :: _ => .error (.defect d)
      | [] => match t.localPart with
        | .error e => .error (.parser e)
        | .ok u => match t.domain with
          | .error e => .error (.parser e)
          | .ok d => .ok (dn, u, d)
/-- `Address.__init__(self, display_name, username, domain, addr_spec)`: the three attributes that are set last -/
def addrInit : AInit := fun cfg n dn us dm as_ =>
  let inputs := (([dn, us, dm, as_].filterMap id).filter (fun s => !s.isEmpty)).flatten
  if inputs.contains 13 || inputs.contains 10 then .error badChars else
  addrRest cfg n dn us dm as_
/-- The checks of addr_spec that can fail, in their order -/
def specErrs (t : Tok) (rest a : Str) : List AExc := opt (!rest.isEmpty) (leftOver t.str a) ++ t.allDefects.map .defect
/-- `Address(display_name, username, domain, addr_spec)`; each is a text or None. A CR or LF in any of them is refused first. Without addr_spec (None) the other three are taken as they are, without any test. With addr_spec, a username or domain that is not empty is a TypeError; then get_addr_spec reads it: its exceptions leave the call, text that it leaves is a ValueError that shows both texts, and then the first defect of the tree is raised. Else username and domain are the local part and the domain of what was read. For a dot-atom-text, `@` and a dot-atom-text these are the two texts (the domain without blanks of the kind that such a text can have). -/
def AddrInitLaw (f : AInit) : Prop := ∀ cfg n dn us dm as_,
  ((∃ s ∈ [dn, us, dm, as_], ∃ t, s = some t ∧ crlf t = true) → f cfg n dn us dm as_ = .error badChars) ∧
  ((∀ s ∈ [dn, us, dm, as_], ∀ t, s = some t → crlf t = false) →
    (as_ = none → f cfg n dn us dm as_ = .ok (dn, us, dm)) ∧
    (∀ a, as_ = some a → (tr us = true ∨ tr dm = true) → f cfg n dn us dm as_ = .error bothGiven) ∧
    (∀ a, as_ = some a → tr us = false → tr dm = false →
      (∀ e, getAddrSpec cfg n a = .error e → f cfg n dn us dm as_ = .error (.parser e)) ∧
      (∀ t rest, getAddrSpec cfg n a = .ok (t, rest) →
        (∀ e, (specErrs t rest a).head? = some e → f cfg n dn us dm as_ = .error e) ∧
        (specErrs t rest a = [] → (∀ u d, t.localPart = .ok u → t.domain = .ok d → f cfg n dn us dm as_ = .ok (dn, u, d)) ∧
          (∀ e, t.localPart = .error e → f cfg n dn us dm as_ = .error (.parser e)) ∧ (∀ u e, t.localPart = .ok u → t.domain = .error e → f cfg n dn us dm as_ = .error (.parser e))))) ∧
    (∀ w xs y ys, AtextRun w → (∀ x ∈ xs, AtextRun x) → AtextRun y → (∀ x ∈ ys, AtextRun x) → startsWith (joinDots w xs) (S "=?") = false → startsWith (joinDots y ys) (S "=?") = false →
      (∀ c ∈ joinDots w xs ++ joinDots y ys, isNonPrintable c = false ∧ isSurrogate c = false) → xs.length + ys.length + 2 < n → tr us = false → tr dm = false →
      as_ = some (joinDots w xs ++ 64 :: joinDots y ys) → f cfg n dn us dm as_ = .ok (dn, some (joinDots w xs), some (joinSplit (joinDots y ys)))))
theorem inputs_crlf (l : List (Option Str)) (c : Nat) : (((l.filterMap id).filter (fun s => !s.isEmpty)).flatten.contains c) = l.any fun s => match s with | some t => t.contains c | none => false := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases a with
    | none => simpa using ih
    | some t =>
      simp only [List.filterMap_cons, id, List.any_cons, ← ih]
      cases t with
      | nil => simp
      | cons x t => simp only [List.filter_cons, List.isEmpty_cons, Bool.not_false, if_true, List.flatten_cons]; rw [Bool.eq_iff_iff]; simp [or_assoc]
theorem datKids_val : ∀ (xs : List Str) (w : Str) (ks : List Tok) (m : Nat) (acc : Str), DatKids w xs ks →
    ks.foldlM (fun acc t => do pure (acc ++ (← valueF (m + 1) t))) acc = (.ok (acc ++ joinDots w xs) : EPy Str)
  | [], w, ks, m, acc, h => by obtain ⟨ds, rfl, _⟩ := h; rfl
  | x :: xs, w, ks, m, acc, h => by
    obtain ⟨ds, ks', rfl, _, h⟩ := h
    have ih := datKids_val xs x ks' m (acc ++ w ++ [46]) h
    show (ks'.foldlM _ (acc ++ w ++ [46]) : EPy Str) = _
    rw [ih]; simp [joinDots]
theorem atom_def {w : Str} {ds : List Defect} (h : XtextDefects w ds) (q : ∀ c ∈ w, isNonPrintable c = false ∧ isSurrogate c = false) : ds = [] := by
  obtain ⟨a, b, c, _⟩ := h
  cases ds with
  | nil => rfl
  | cons d ds =>
    rcases c d (.head _) with e | e
    · obtain ⟨x, hx, hy⟩ := a.1 ⟨d, .head _, by rw [e]; rfl⟩; rw [(q x hx).1] at hy; cases hy
    · obtain ⟨x, hx, hy⟩ := b.1 ⟨d, .head _, by rw [e]; rfl⟩; rw [(q x hx).2] at hy; cases hy
theorem datKids_def : ∀ (xs : List Str) (w : Str) (ks : List Tok), DatKids w xs ks → (∀ c ∈ joinDots w xs, isNonPrintable c = false ∧ isSurrogate c = false) → allDefectsL ks = []
  | [], w, ks, h, q => by
    obtain ⟨ds, rfl, h⟩ := h
    cases atom_def h q; rfl
  | x :: xs, w, ks, h, q => by
    obtain ⟨ds, ks', rfl, h, h2⟩ := h
    have a := atom_def h fun c hc => q c (by simp [joinDots, hc])
    have b := datKids_def xs x ks' h2 fun c hc => q c (by simp [joinDots, hc])
    subst a; simp only [allDefectsL, Tok.allDefects, List.append_nil, List.nil_append, b]; rfl
def dotNode (ks : List Tok) : Tok := .node .dotAtom "dot-atom" [.node .dotAtomText "dot-atom-text" ks [] []] [] []
def datNode (ks : List Tok) : Tok := .node .dotAtomText "dot-atom-text" ks [] []
theorem val_dat {xs : List Str} {w : Str} {ks : List Tok} (h : DatKids w xs ks) (m : Nat) : valueF (m + 2) (datNode ks) = .ok (joinDots w xs) := by
  show (ks.foldlM (fun acc t => do pure (acc ++ (← valueF (m + 1) t))) [] : EPy Str) = _
  rw [datKids_val _ _ _ _ _ h]; rfl
theorem size_pos (t : Tok) : 0 < t.size := by cases t <;> simp [Tok.size]
theorem vj_dat {xs : List Str} {w : Str} {ks : List Tok} (h : DatKids w xs ks) : valuesJoin [datNode ks] = .ok (joinDots w xs) := by
  obtain ⟨m, hm⟩ : ∃ m, (plainL [datNode ks]).size = m + 2 := ⟨(plainL [datNode ks]).size - 2, by have := size_pos (datNode ks); simp [plainL, mkL, Tok.size, sizeL] at * <;> omega⟩
  show valueF ((plainL [datNode ks]).size + 1) _ = _
  rw [hm]
  show ([datNode ks].foldlM (fun acc t => do pure (acc ++ (← valueF (m + 2) t))) [] : EPy Str) = _
  simp only [List.foldlM_cons, List.foldlM_nil, val_dat h]; rfl
theorem vj_dots {xs : List Str} {w : Str} {ks : List Tok} (h : DatKids w xs ks) : valuesJoin [dotNode ks] = .ok (joinDots w xs) := by
  obtain ⟨m, hm⟩ : ∃ m, (plainL [dotNode ks]).size = m + 3 := ⟨(plainL [dotNode ks]).size - 3, by have := size_pos (datNode ks); simp [plainL, mkL, dotNode, datNode, Tok.size, sizeL] at * <;> omega⟩
  show valueF ((plainL [dotNode ks]).size + 1) _ = _
  rw [hm]
  show ([dotNode ks].foldlM (fun acc t => do pure (acc ++ (← valueF (m + 3) t))) [] : EPy Str) = _
  have : valueF (m + 3) (dotNode ks) = .ok (joinDots w xs) := by
    show ([datNode ks].foldlM (fun acc t => do pure (acc ++ (← valueF (m + 2) t))) [] : EPy Str) = _
    simp only [List.foldlM_cons, List.foldlM_nil, val_dat h]; rfl
  simp only [List.foldlM_cons, List.foldlM_nil, this]; rfl
theorem lp_dots {xs : List Str} {w : Str} {ks : List Tok} (h : DatKids w xs ks) : localPartLP [dotNode ks] = .ok (joinDots w xs) := by
  unfold dotNode
  rw [localPartLP_plain _ _ _ _ _ _ (datNode ks) [] rfl (by simp [datNode, Tok.ty])]
  have : trailLast (lpLead (datNode ks)) [] = [datNode ks] := by
    have a : lpLead (datNode ks) = datNode ks := by
      unfold lpLead; rw [if_neg]
      cases xs with
      | nil => obtain ⟨_, rfl, _⟩ := h; simp [datNode, Tok.kids, Tok.ty]
      | cons x xs => obtain ⟨_, _, rfl, _⟩ := h; simp [datNode, Tok.kids, Tok.ty]
    have b : lpTrail (datNode ks) = datNode ks := by
      unfold lpTrail; rw [if_neg]
      obtain ⟨w', ds', e⟩ := datKids_last _ _ _ h
      simp [datNode, Tok.kids, e, Tok.ty]
    rw [a]; show [lpTrail _] = _; rw [b]
  rw [this, vj_dat h]
theorem addrInitLaw_proven : AddrInitLaw addrInit := by
  intro cfg n dn us dm as_
  have cr : (let inputs := (([dn, us, dm, as_].filterMap id).filter (fun s => !s.isEmpty)).flatten; inputs.contains 13 || inputs.contains 10) = [dn, us, dm, as_].any fun s => match s with | some t => crlf t | none => false := by
    dsimp only; rw [inputs_crlf, inputs_crlf]
    generalize [dn, us, dm, as_] = l
    induction l with
    | nil => rfl
    | cons a l ih => simp only [List.any_cons, ← ih]; cases a <;> simp [crlf]; ac_rfl
  refine ⟨fun ⟨s, hs, t, e, h⟩ => ?_, fun h => ?_⟩
  · unfold addrInit; dsimp only at cr ⊢; rw [cr, if_pos]; exact List.any_eq_true.2 ⟨s, hs, by rw [e]; exact h⟩
  · have no : ([dn, us, dm, as_].any fun s => match s with | some t => crlf t | none => false) = false := by
      rw [List.any_eq_false]; intro s hs
      cases s with
      | none => simp
      | some t => simp [h _ hs t rfl]
    have st : addrInit cfg n dn us dm as_ = addrRest cfg n dn us dm as_ := by
      unfold addrInit; dsimp only at cr ⊢; rw [cr, no]; rfl
    have key : ∀ a, as_ = some a → tr us = false → tr dm = false →
      (∀ e, getAddrSpec cfg n a = .error e → addrInit cfg n dn us dm as_ = .error (.parser e)) ∧
      (∀ t rest, getAddrSpec cfg n a = .ok (t, rest) →
        (∀ e, (specErrs t rest a).head? = some e → addrInit cfg n dn us dm as_ = .error e) ∧
        (specErrs t rest a = [] → (∀ u d, t.localPart = .ok u → t.domain = .ok d → addrInit cfg n dn us dm as_ = .ok (dn, u, d)) ∧
          (∀ e, t.localPart = .error e → addrInit cfg n dn us dm as_ = .error (.parser e)) ∧ (∀ u e, t.localPart = .ok u → t.domain = .error e → addrInit cfg n dn us dm as_ = .error (.parser e)))) := by
      intro a ha h1 h2; subst ha
      refine ⟨fun e he => by rw [st]; unfold addrRest; dsimp only; rw [h1, h2, he]; rfl, fun t rest ht => ⟨fun e he => ?_, fun he => ?_⟩⟩
      · rw [st]; unfold addrRest; dsimp only; rw [h1, h2, ht]; unfold specErrs opt at he
        cases rest with
        | cons x r => simp at he; subst he; rfl
        | nil => 
          cases hd : t.allDefects with
          | nil => rw [hd] at he; simp at he
          | cons d ds => rw [hd] at he; simp at he; subst he; simp [hd]
      · rw [st]; unfold addrRest; dsimp only; rw [h1, h2, ht]; unfold specErrs opt at he
        cases rest with
        | cons x r => simp at he
        | nil =>
          have : t.allDefects = [] := by simpa using he
          exact ⟨fun u d hu hd => by simp [this, hu, hd], fun e hu => by simp [this, hu], fun u e hu hd => by simp [this, hu, hd]⟩
    refine ⟨fun ha => by subst ha; rw [st]; rfl, fun a ha q => by subst ha; rw [st]; unfold addrRest; dsimp only; rw [if_pos (by simpa using q)], key, ?_⟩
    intro w xs y ys hw hx hy hz e1 e2 hc hn h1 h2 ha
    let A : Addr := ⟨.runs [] w xs [], .runs [] y ys []⟩
    have tx : A.text = joinDots w xs ++ 64 :: joinDots y ys := by simp [A, Addr.text, LP.text, Dom.text, segsText]
    have ok : A.Ok cfg [] := by
      refine ⟨⟨optCfws_nil_joinDots xs hw, hw, hx, .inl e1, .inl ⟨rfl, rfl⟩⟩, optCfws_nil_joinDots ys hy, hy, hz, e2, .inl ⟨rfl, rfl⟩, fun _ => ?_, rfl, rfl⟩
      exact .inl rfl
    obtain ⟨tok, g, lt, dt, rfl, ⟨ks, kp, kq, rfl, k1, k2, k3⟩, ks', kp', kq', rfl, k1', k2', k3'⟩ := addrSpecSpec_proven.1 cfg n A [] ok (by simp [A, Addr.fuel, LP.fuel, Dom.fuel, segsText]; omega)
    cases k2; cases k3; cases k2'; cases k3'
    rw [tx, List.append_nil] at g
    refine (((key _ ha h1 h2).2 _ _ g).2 ?_).1 _ _ ?_ ?_
    · have a := datKids_def _ _ _ k1 fun c h => hc c (by simp [h])
      have b := datKids_def _ _ _ k1' fun c h => hc c (by simp [h])
      simp [specErrs, opt, Tok.allDefects, allDefectsL, a, b, VT]
    · show (some <$> localPartLP _ : EPy _) = _
      have : localPartLP [dotNode ks] = .ok (joinDots w xs) := lp_dots k1
      exact congrArg (fun x : EPy Str => some <$> x) this
    · show ((some ∘ joinSplit) <$> valuesJoin [dotNode ks'] : EPy _) = _
      have : valuesJoin [dotNode ks'] = .ok (joinDots y ys) := vj_dots k1'
      rw [this]; rfl

/-! ### `AddressHeader.value_parser` -/
theorem alLoop_rest (cfg : Cfg) : ∀ (n : Nat) (v : Str) (al t : Tok) (r : Str), addressListLoop cfg n v al = .ok (t, r) → r = []
  | 0, _, _, _, _, h => by cases h
  | n + 1, v, al, t, r, h => by
    have ih := alLoop_rest cfg n
    unfold addressListLoop at h
    split at h
    · cases h; rfl
    · simp only [bind, Except.bind, pure, Except.pure] at h
      repeat' split at h
      all_goals first | cases h | exact ih _ _ _ _ h
/-- `AddressHeader.value_parser(value)` -/
def addrValueParser (cfg : Cfg) (n : Nat) (v : Str) : EPy Tok :=
  match getAddressList cfg n v with
  | .ok (t, r) => if r.isEmpty then .ok t else .error (.assertionError (S "this should not happen"))
  | .error e => .error e
/-- `AddressHeader.value_parser(v)` for every text v is the tree of get_address_list: the assertion never fails, since nothing is left. For a list of elements, each with a comma behind it or not behind the last, that is the list of their tokens and commas, with one defect for each element that is empty, has no content or is no address; an exception of an element leaves the function. -/
def ValueParserLaw (f : Cfg → Nat → Str → EPy Tok) : Prop := ∀ cfg n,
  (∀ v, f cfg n v = (getAddressList cfg n v).map (·.1)) ∧
  (∀ es, AEsOk cfg n es [] → es.length < n → f cfg n (aesText es) = .ok (AL (aesToks es) (aesDefs es))) ∧
  (∀ es g, AEsOk cfg n es g.text → es.length + 1 < n → AEOk cfg (n - es.length - 1) g [] → g.text ≠ [] → f cfg n (aesText es ++ g.text) = .ok (AL (aesToks es ++ g.toks) (aesDefs es ++ g.defs))) ∧
  (∀ es v e, AEsOk cfg n es v → es.length < n → v ≠ [] → StepRaises cfg (n - es.length - 1) v e → f cfg n (aesText es ++ v) = .error e)
theorem valueParserLaw_proven : ValueParserLaw addrValueParser := by
  intro cfg n
  have a : ∀ v, addrValueParser cfg n v = (getAddressList cfg n v).map (·.1) := fun v => by
    unfold addrValueParser
    cases h : getAddressList cfg n v with
    | error e => rfl
    | ok p => obtain ⟨t, r⟩ := p; cases alLoop_rest cfg n v _ t r h; rfl
  obtain ⟨p, q, r, _⟩ := addressListSpec_proven
  exact ⟨a, fun es h1 h2 => by rw [a, p cfg n es h1 h2]; rfl, fun es g h1 h2 h3 h4 => by rw [a, q cfg n es g h1 h2 h3 h4]; rfl, fun es v e h1 h2 h3 h4 => by rw [a, r cfg n es v e h1 h2 h3 h4]; rfl⟩

/-! ### Wrong functions -/
def isOkB {α β : Type} : Except α β → Bool | .ok _ => true | _ => false
/-- Without addr_spec nothing is tested -/
theorem ai_wrong1 : ¬ AddrInitLaw (fun cfg n dn us dm as_ => addrRest cfg n dn us dm as_) := by
  intro h
  have := (h cfgCaught 9 (some [97, 10]) none none none).1 ⟨_, .head _, _, rfl, by decide⟩
  exact absurd this (by unfold addrRest; simp)
/-- addr_spec wins over a username -/
theorem ai_wrong2 : ¬ AddrInitLaw (fun cfg n dn us dm as_ => match as_ with | some a => addrInit cfg n dn none none (some a) | none => addrInit cfg n dn us dm none) := by
  intro h
  have := ((h cfgCaught 9 none (some [117]) none (some (S "a@b"))).2 (by decide)).2.1 _ rfl (.inl rfl)
  exact absurd (congrArg isOkB this) (by decide +kernel)
/-- An empty username counts as given -/
theorem ai_wrong3 : ¬ AddrInitLaw (fun cfg n dn us dm as_ => if us.isSome && as_.isSome then .error bothGiven else addrInit cfg n dn us dm as_) := by
  intro h
  have := ((h cfgCaught 9 none (some []) none (some (S "a@b"))).2 (by decide)).2.2.2 [97] [] [98] [] ⟨by decide, by decide +kernel⟩ (by simp) ⟨by decide, by decide +kernel⟩ (by simp) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
  exact absurd (congrArg isOkB this) (by decide)
def abSpec : Tok := .node .addrSpec "addr-spec" [.node .localPart "local-part" [dotNode [.term .val [97] "atext" []]] [] [], VT [64] "address-at-symbol", .node .domain "domain" [dotNode [.term .val [98] "atext" []]] [] []] [] []
/-- Text behind the address is dropped -/
theorem ai_wrong4 : ¬ AddrInitLaw (fun cfg n dn us dm as_ => match as_ with | some [97, 64, 98, 62] => .ok (dn, some [97], some [98]) | as_ => addrInit cfg n dn us dm as_) := by
  intro h
  have := ((((h cfgCaught 9 none none none (some (S "a@b>"))).2 (by decide)).2.2.1 _ rfl rfl rfl).2 abSpec [62] (by rfl)).1 _ rfl
  exact absurd (congrArg isOkB this) (by decide +kernel)
/-- An address without a domain is taken, with None as domain -/
theorem ai_wrong5 : ¬ AddrInitLaw (fun cfg n dn us dm as_ => match as_ with | some [97] => .ok (dn, some [97], none) | as_ => addrInit cfg n dn us dm as_) := by
  intro h
  have := ((((h cfgCaught 9 none none none (some [97])).2 (by decide)).2.2.1 _ rfl rfl rfl).2 (.node .addrSpec "addr-spec" [.node .localPart "local-part" [dotNode [.term .val [97] "atext" []]] [] []] [invalidHeader (S "addr-spec local part with no domain")] []) [] (by rfl)).1 _ rfl
  exact absurd (congrArg isOkB this) (by decide +kernel)
theorem al_comma : getAddressList cfgCaught 9 [44] = .ok (AL [ListSeparator] [emptyElemD], []) := by rfl
def tview (r : EPy Tok) : Option (Nat × List Defect) := match r with | .ok t => some (t.kids.length, t.ds) | _ => none
/-- A list with an empty element is refused -/
theorem vp_wrong1 : ¬ ValueParserLaw (fun cfg n v => match addrValueParser cfg n v with | .ok t => if t.ds = [] then .ok t else .error (.hpe []) | e => e) := by
  intro h; exact absurd (congrArg tview ((h cfgCaught 9).1 [44])) (by decide +kernel)
/-- Empty elements have no defect -/
theorem vp_wrong2 : ¬ ValueParserLaw (fun cfg n v => match addrValueParser cfg n v with | .ok (.node c ty ks ds a) => .ok (.node c ty ks (ds.filter (· != emptyElemD)) a) | e => e) := by
  intro h; exact absurd (congrArg tview ((h cfgCaught 9).1 [44])) (by decide +kernel)
/-- The commas are left out -/
theorem vp_wrong3 : ¬ ValueParserLaw (fun cfg n v => match addrValueParser cfg n v with | .ok (.node c ty ks ds a) => .ok (.node c ty (ks.filter (·.ty == "address")) ds a) | e => e) := by
  intro h; exact absurd (congrArg tview ((h cfgCaught 9).1 [44])) (by decide +kernel)
def AddrInitLawHere : Prop := AddrInitLaw addrInit
def ValueParserLawHere : Prop := ValueParserLaw addrValueParser
theorem addrInitLawHere : AddrInitLawHere := addrInitLaw_proven
theorem valueParserLawHere : ValueParserLawHere := valueParserLaw_proven
end PyLean.TextLibs.Email
