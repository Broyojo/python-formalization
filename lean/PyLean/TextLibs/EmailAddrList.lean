import PyLean.TextLibs.EmailGroup

/-!
`get_address_list` (:2034-2084) of `Lib/email/_header_value_parser.py` (CPython 3.15.2), over
any list of elements, each described by what the functions the loop calls (`get_address`,
`get_cfws`, `get_invalid_mailbox`) return on it with the fuel the loop passes; every branch of
the loop body is one kind of element. Scope: elements whose `get_address` remainder is a suffix
of the input (the re-parse defect of gh-152519 makes it not one; refuted in
`textlibs-email-address-rest`).
-/

namespace PyLean.TextLibs.Email

open PyLean.UnicodeObj

/-- `AddressList(ks)` with defects `ds`. -/
def AL (ks : List Tok) (ds : List Defect) : Tok := .node .addressList "address-list" ks ds []

def invAddrD : Defect := invalidHeader (S "invalid address in address-list")
def noContentD : Defect := obsoleteHeader (S "address-list entry with no content")
def emptyElemD : Defect := obsoleteHeader (S "empty element in address-list")

/-- An element of an address list, one per branch of the loop body:
* `addr t tok`: `get_address` reads `t` to `tok` (:2047-2048);
* `crap t tok u itok`: `get_address` reads `t` to `tok`, then `u` (not starting with ',') is
  read by `get_invalid_mailbox(u, ',')` to `itok` (:2074-2080);
* `cfwsOnly t ct`: `get_address` refuses, `t` starts with a CFWS leader and `get_cfws` reads it
  to `ct`, and nothing or ',' follows (:2051-2056);
* `cfwsBad t ct u itok`: as `cfwsOnly`, but `u` follows, read by `get_invalid_mailbox` to
  `itok` (:2057-2063);
* `none`: nothing before a ',' (:2064-2066);
* `bad u itok`: `get_address` refuses, `u` starts with neither a CFWS leader nor ',', read by
  `get_invalid_mailbox` to `itok` (:2067-2073). -/
inductive AE where
  | addr (t : Str) (tok : Tok)
  | crap (t : Str) (tok : Tok) (u : Str) (itok : Tok)
  | cfwsOnly (t : Str) (ct : Tok)
  | cfwsBad (t : Str) (ct : Tok) (u : Str) (itok : Tok)
  | none
  | bad (u : Str) (itok : Tok)

def AE.text : AE → Str
  | .addr t _ => t
  | .crap t _ u _ => t ++ u
  | .cfwsOnly t _ => t
  | .cfwsBad t _ u _ => t ++ u
  | .none => []
  | .bad u _ => u

/-- The elements the iteration appends: the `Address`; it and `Address([InvalidMailbox])`; the
CFWSList; `Address([InvalidMailbox])` with the CFWSList spliced in front; nothing;
`Address([InvalidMailbox])`. -/
def AE.toks : AE → List Tok
  | .addr _ tok => [tok]
  | .crap _ tok _ itok => [tok, AD itok]
  | .cfwsOnly _ ct => [ct]
  | .cfwsBad _ ct _ itok => [AD (itok.prepend ct)]
  | .none => []
  | .bad _ itok => [AD itok]

def AE.defs : AE → List Defect
  | .addr .. => []
  | .crap .. => [invAddrD]
  | .cfwsOnly .. => [noContentD]
  | .cfwsBad .. => [invAddrD]
  | .none => [emptyElemD]
  | .bad .. => [invAddrD]

/-- Refused: `get_address` raises `HeaderParseError`. -/
def Refused (cfg : Cfg) (m : Nat) (v : Str) : Prop :=
  ∃ e, getAddress cfg m v = .error e ∧ e.isHpe = true

/-- The element, followed by `X` (nothing or ','), read with fuel `m`. -/
def AEOk (cfg : Cfg) (m : Nat) : AE → Str → Prop
  | .addr t tok, X => t ≠ [] ∧ getAddress cfg m (t ++ X) = .ok (tok, X)
  | .crap t tok u itok, X => (∃ d w, u = d :: w ∧ d ≠ 44) ∧
      getAddress cfg m (t ++ u ++ X) = .ok (tok, u ++ X) ∧
      getInvalidMailbox cfg m (u ++ X) isComma = .ok (itok, X)
  | .cfwsOnly t ct, X => (∃ c w, t = c :: w ∧ isCfwsLeader c = true) ∧ Refused cfg m (t ++ X) ∧
      getCfws m (t ++ X) = .ok (ct, X)
  | .cfwsBad t ct u itok, X => (∃ c w, t = c :: w ∧ isCfwsLeader c = true) ∧
      (∃ d w, u = d :: w ∧ d ≠ 44) ∧ Refused cfg m (t ++ u ++ X) ∧
      getCfws m (t ++ u ++ X) = .ok (ct, u ++ X) ∧
      getInvalidMailbox cfg m (u ++ X) isComma = .ok (itok, X)
  | .none, X => (∃ Y, X = 44 :: Y) ∧ Refused cfg m X
  | .bad u itok, X => (∃ d w, u = d :: w ∧ d ≠ 44 ∧ isCfwsLeader d = false) ∧ Refused cfg m (u ++ X) ∧
      getInvalidMailbox cfg m (u ++ X) isComma = .ok (itok, X)

/-- Elements each followed by ','. -/
def aesText : List AE → Str
  | [] => []
  | e :: es => e.text ++ 44 :: aesText es

def aesToks : List AE → List Tok
  | [] => []
  | e :: es => e.toks ++ ListSeparator :: aesToks es

def aesDefs : List AE → List Defect
  | [] => []
  | e :: es => e.defs ++ aesDefs es

/-- Each element read with the fuel the loop passes it, followed by ',' and the rest, then `T`. -/
def AEsOk (cfg : Cfg) : Nat → List AE → Str → Prop
  | _, [], _ => True
  | 0, _ :: _, _ => False
  | m + 1, e :: es, T => AEOk cfg m e (44 :: (aesText es ++ T)) ∧ AEsOk cfg m es T

/-- One iteration of the loop raising `e` on `v` (fuel `m`), in each place it can:
`get_address` raising something other than `HeaderParseError` (:2047); after its refusal,
`get_cfws` (:2052), or `get_invalid_mailbox` after the CFWS (:2058) or without it (:2068);
`get_invalid_mailbox` on the text after an address (:2077). -/
def StepRaises (cfg : Cfg) (m : Nat) (v : Str) (e : EExc) : Prop :=
  (getAddress cfg m v = .error e ∧ e.isHpe = false) ∨
  (Refused cfg m v ∧ headIs isCfwsLeader v = true ∧ getCfws m v = .error e) ∨
  (Refused cfg m v ∧ headIs isCfwsLeader v = true ∧
    ∃ ct d w, getCfws m v = .ok (ct, d :: w) ∧ d ≠ 44 ∧ getInvalidMailbox cfg m (d :: w) isComma = .error e) ∨
  (Refused cfg m v ∧ ∃ d w, v = d :: w ∧ isCfwsLeader d = false ∧ d ≠ 44 ∧
    getInvalidMailbox cfg m v isComma = .error e) ∨
  (∃ tok d w, getAddress cfg m v = .ok (tok, d :: w) ∧ d ≠ 44 ∧
    getInvalidMailbox cfg m (d :: w) isComma = .error e)

theorem isComma_44 : isComma 44 = true := rfl

/-- The end of an iteration (:2081-2083): a ',' is consumed into a `ListSeparator`. -/
def alNext (cfg : Cfg) (m : Nat) (X : Str) (al : Tok) : EPy (Tok × Str) :=
  match X with
  | [] => addressListLoop cfg m [] al
  | _ :: v => addressListLoop cfg m v (al.push ListSeparator)

theorem hXc_of {X : Str} (hX : X = [] ∨ ∃ Y, X = 44 :: Y) : headIs (fun c => !isComma c) X = false := by
  rcases hX with rfl | ⟨Y, rfl⟩ <;> rfl

theorem alNext_eq (cfg : Cfg) (m : Nat) (X : Str) (al : Tok) :
    (match X with
      | [] => addressListLoop cfg m [] al
      | _ :: v => addressListLoop cfg m v (al.push ListSeparator)) = alNext cfg m X al := rfl

theorem al_step (cfg : Cfg) (m : Nat) (e : AE) (X : Str) (K : List Tok) (D : List Defect)
    (h : AEOk cfg m e X) (hX : X = [] ∨ ∃ Y, X = 44 :: Y) :
    addressListLoop cfg (m + 1) (e.text ++ X) (AL K D) = alNext cfg m X (AL (K ++ e.toks) (D ++ e.defs)) := by
  have hXc := hXc_of hX
  cases e with
  | addr t tok =>
    obtain ⟨hne, ha⟩ := h
    obtain ⟨c, w, rfl⟩ := List.exists_cons_of_ne_nil hne
    simp only [AE.text, List.cons_append] at ha ⊢
    simp only [addressListLoop, ha, bind, Except.bind, pure, Except.pure, hXc, Bool.false_eq_true,
      ↓reduceIte, alNext_eq]
    cases X <;> simp [alNext, AL, Tok.push, AE.toks, AE.defs]
  | crap t tok u itok =>
    obtain ⟨⟨d, w, rfl, hd⟩, ha, hi⟩ := h
    have hdc : headIs (fun c => !isComma c) (d :: (w ++ X)) = true := by
      simp [headIs, isComma, hd]
    simp only [AE.text, List.append_assoc, List.cons_append] at ha hi ⊢
    obtain ⟨c, v, hcv⟩ : ∃ c v, t ++ d :: (w ++ X) = c :: v := by cases t <;> simp
    rw [hcv]
    simp only [addressListLoop]
    rw [← hcv, ha]
    simp only [bind, Except.bind, pure, Except.pure, hdc, ↓reduceIte, hi, hXc, Bool.false_eq_true]
    cases X <;> simp [alNext, AL, Tok.push, Tok.addDefect, AE.toks, AE.defs, AD, mkL, LC.defTy, invAddrD]
  | cfwsOnly t ct =>
    obtain ⟨⟨c, w, rfl, hc⟩, ⟨er, ha, hh⟩, hcf⟩ := h
    simp only [AE.text, List.cons_append] at ha hcf ⊢
    have hX' : (X.isEmpty || headIs isComma X) = true := by
      rcases hX with rfl | ⟨Y, rfl⟩ <;> rfl
    simp only [addressListLoop, ha, hh, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind,
      Except.bind, hcf, hX', pure, Except.pure, hXc, alNext_eq]
    cases X <;> simp [alNext, AL, Tok.push, Tok.addDefect, AE.toks, AE.defs, noContentD]
  | cfwsBad t ct u itok =>
    obtain ⟨⟨c, w, rfl, hc⟩, ⟨d, w', rfl, hd⟩, ⟨er, ha, hh⟩, hcf, hi⟩ := h
    simp only [AE.text, List.cons_append, List.append_assoc] at ha hcf hi ⊢
    have hX' : ((d :: (w' ++ X)).isEmpty || headIs isComma (d :: (w' ++ X))) = false := by
      simp [headIs, isComma, hd]
    simp only [addressListLoop, ha, hh, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind,
      Except.bind, hcf, hX', pure, Except.pure, hi, hXc, alNext_eq]
    cases X <;> simp [alNext, AL, Tok.push, Tok.addDefect, AE.toks, AE.defs, AD, mkL, LC.defTy, invAddrD]
  | none =>
    obtain ⟨⟨Y, rfl⟩, ⟨er, ha, hh⟩⟩ := h
    simp only [AE.text, List.nil_append] at ha ⊢
    have h44 : isCfwsLeader 44 = false := rfl
    simp only [addressListLoop, ha, hh, h44, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind,
      Except.bind, pure, Except.pure, hXc, alNext_eq, beq_self_eq_true]
    simp [alNext, AL, Tok.push, Tok.addDefect, AE.toks, AE.defs, emptyElemD]
  | bad u itok =>
    obtain ⟨⟨d, w, rfl, hd, hl⟩, ⟨er, ha, hh⟩, hi⟩ := h
    simp only [AE.text, List.cons_append] at ha hi ⊢
    have hd' : (d == 44) = false := by simpa using hd
    simp only [addressListLoop, ha, hh, hl, hd', Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      bind, Except.bind, pure, Except.pure, hi, hXc, alNext_eq]
    cases X <;> simp [alNext, AL, Tok.push, Tok.addDefect, AE.toks, AE.defs, AD, mkL, LC.defTy, invAddrD]

theorem aes_loop (cfg : Cfg) (T : Str) : ∀ (es : List AE) (m : Nat) (K : List Tok) (D : List Defect),
    AEsOk cfg m es T →
    addressListLoop cfg m (aesText es ++ T) (AL K D) =
      addressListLoop cfg (m - es.length) T (AL (K ++ aesToks es) (D ++ aesDefs es))
  | [], m, K, D, _ => by simp [aesText, aesToks, aesDefs]
  | e :: es, 0, K, D, h => by simp [AEsOk] at h
  | e :: es, m + 1, K, D, h => by
    obtain ⟨h1, h2⟩ := h
    have hst := al_step cfg m e (44 :: (aesText es ++ T)) K D h1 (.inr ⟨_, rfl⟩)
    simp only [aesText, List.append_assoc, List.cons_append] at hst ⊢
    rw [hst]
    show addressListLoop cfg m (aesText es ++ T) (AL (K ++ e.toks ++ [ListSeparator]) (D ++ e.defs)) = _
    rw [aes_loop cfg T es m _ _ h2]
    simp [aesToks, aesDefs, List.append_assoc, AL]

/-- `get_address`'s rest with fuel 99. -/
def restA (v : Str) : Option Str := (getAddress cfgCaught 99 v).toOption.map (·.2)
/-- `get_invalid_mailbox(v, ',')`'s rest with fuel 99. -/
def restIM (v : Str) : Option Str := (getInvalidMailbox cfgCaught 99 v isComma).toOption.map (·.2)
/-- `get_address` raises `HeaderParseError` with fuel 99. -/
def refusedB (v : Str) : Bool :=
  match getAddress cfgCaught 99 v with
  | .error e => e.isHpe
  | .ok _ => false

/-- `get_address_list` (:2034-2084), for every `_ew.decode` and fuel `n`, and elements `es`
(`AE`, one per branch of the loop body) each followed by ',':
1. then nothing: the `AddressList` of, per element, its tokens and `ListSeparator`, and per
   element its defect ('invalid address in address-list', 'address-list entry with no
   content', 'empty element in address-list' or none), in order, and the rest '';
2. then a last element `f` and nothing: the same, then `f`'s tokens and defect;
3. then text `v` on which one iteration raises (`StepRaises`): that exception.
The fuel `n` covers one iteration per element and the final empty one. On 3.15.2:
'a@b, c@d' -> address, ',', address; 'a@b c, (x) , ,@,' -> address, address, ',', cfws, ',',
cfws, ',', address, ',' with 'invalid address', 'no content' twice, 'invalid address';
' (x) ' -> cfws with 'no content'; ',' -> ',' with 'empty element'; 'g: a@b;, c@d' ->
address, ',', address; '@x , y' -> address, ',', address with 'invalid address'. -/
def AddressListSpec : Prop :=
  (∀ (cfg : Cfg) (n : Nat) (es : List AE), AEsOk cfg n es [] → es.length < n →
    getAddressList cfg n (aesText es) = .ok (AL (aesToks es) (aesDefs es), [])) ∧
  (∀ (cfg : Cfg) (n : Nat) (es : List AE) (f : AE), AEsOk cfg n es f.text → es.length + 1 < n →
    AEOk cfg (n - es.length - 1) f [] → f.text ≠ [] →
    getAddressList cfg n (aesText es ++ f.text) =
      .ok (AL (aesToks es ++ f.toks) (aesDefs es ++ f.defs), [])) ∧
  (∀ (cfg : Cfg) (n : Nat) (es : List AE) (v : Str) (e : EExc), AEsOk cfg n es v → es.length < n →
    v ≠ [] → StepRaises cfg (n - es.length - 1) v e →
    getAddressList cfg n (aesText es ++ v) = .error e) ∧
  runOf getAddressList (S "a@b, c@d") = .inl (some (("address-list",
    ["address", "list-separator", "address"], []), [])) ∧
  runOf getAddressList (S "a@b c, (x) , ,@,") = .inl (some (("address-list",
    ["address", "address", "list-separator", "cfws", "list-separator", "cfws", "list-separator",
     "address", "list-separator"], [invAddrD, noContentD, noContentD, invAddrD]), [])) ∧
  runOf getAddressList (S " (x) ") = .inl (some (("address-list", ["cfws"], [noContentD]), [])) ∧
  runOf getAddressList (S ",") = .inl (some (("address-list", ["list-separator"], [emptyElemD]), [])) ∧
  runOf getAddressList (S "g: a@b;, c@d") = .inl (some (("address-list",
    ["address", "list-separator", "address"], []), [])) ∧
  runOf getAddressList (S "@x , y") = .inl (some (("address-list",
    ["address", "list-separator", "address"], [invAddrD]), [])) ∧
  -- the element kinds occur: the callee outcomes AEOk asks for, on 'a@b, c@d' (addr),
  -- 'a@b c, d' (crap, u = 'c'), ' (x) , y' (cfwsOnly), ',' (none), '@x , y' (bad)
  restA (S "a@b, c@d") = some (S ", c@d") ∧
  restA (S "a@b c, d") = some (S "c, d") ∧ restIM (S "c, d") = some (S ", d") ∧
  refusedB (S " (x) , y") = true ∧ (getCfws 99 (S " (x) , y")).toOption.map (·.2) = some (S ", y") ∧
  refusedB (S ", y") = true ∧
  refusedB (S "@x , y") = true ∧ restIM (S "@x , y") = some (S ", y")

theorem addressListSpec_proven : AddressListSpec := by
  refine ⟨?_, ?_, ?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩
  · intro cfg n es h hn
    have := aes_loop cfg [] es n [] [] h
    simp only [List.append_nil, List.nil_append] at this
    unfold getAddressList
    simp only [mkL, LC.defTy]
    have h0 : (Tok.node .addressList "address-list" [] [] []) = AL [] [] := rfl
    rw [h0, this]
    obtain ⟨k, hk⟩ : ∃ k, n - es.length = k + 1 := ⟨n - es.length - 1, by omega⟩
    rw [hk]
    simp [addressListLoop, AL, pure, Except.pure]
  · intro cfg n es f h hn hf hne
    have := aes_loop cfg f.text es n [] [] h
    simp only [List.nil_append] at this
    unfold getAddressList
    have h0 : (Tok.node .addressList "address-list" [] [] []) = AL [] [] := rfl
    simp only [mkL, LC.defTy]
    rw [h0, this]
    obtain ⟨k, hk⟩ : ∃ k, n - es.length = k + 1 + 1 := ⟨n - es.length - 2, by omega⟩
    rw [hk]
    have hk' : n - es.length - 1 = k + 1 := by omega
    rw [hk'] at hf
    have hst := al_step cfg (k + 1) f [] (aesToks es) (aesDefs es) hf (.inl rfl)
    simp only [List.append_nil] at hst
    rw [hst]
    rfl
  · intro cfg n es v e h hn hv hr
    have := aes_loop cfg v es n [] [] h
    unfold getAddressList
    have h0 : (Tok.node .addressList "address-list" [] [] []) = AL [] [] := rfl
    simp only [mkL, LC.defTy]
    rw [h0, this]
    obtain ⟨k, hk⟩ : ∃ k, n - es.length = k + 1 := ⟨n - es.length - 1, by omega⟩
    rw [hk]
    have hk' : n - es.length - 1 = k := by omega
    rw [hk'] at hr
    obtain ⟨c0, v0, rfl⟩ := List.exists_cons_of_ne_nil hv
    unfold addressListLoop
    simp only
    rcases hr with ⟨ha, hh⟩ | ⟨⟨er, ha, hh⟩, hl, hc⟩ | ⟨⟨er, ha, hh⟩, hl, ct, d, w, hc, hd, hi⟩ |
        ⟨⟨er, ha, hh⟩, d, w, hdw, hl, hd, hi⟩ | ⟨tok, d, w, ha, hd, hi⟩
    · rw [ha]; simp only [hh, bind, Except.bind, Bool.not_false, ↓reduceIte]; rfl
    · rw [ha]
      simp only [headIs] at hl
      simp only [hh, hl, hc, bind, Except.bind, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    · rw [ha]
      simp only [headIs] at hl
      have hX2 : headIs isComma (d :: w) = false := by simp [headIs, isComma, hd]
      simp only [hh, hl, hc, hX2, hi, bind, Except.bind, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, List.isEmpty_cons, Bool.or_false]
    · obtain ⟨rfl, rfl⟩ := List.cons.inj hdw
      rw [ha]
      have hd' : (c0 == 44) = false := by simpa using hd
      simp only [hh, hl, hd', hi, bind, Except.bind, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    · rw [ha]
      have hdc : headIs (fun c => !isComma c) (d :: w) = true := by simp [headIs, isComma, hd]
      simp only [hdc, hi, bind, Except.bind, pure, Except.pure, ↓reduceIte]

end PyLean.TextLibs.Email
