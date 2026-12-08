import PyLean.TextLibs.EmailAddrRest

/-!
`get_group_list` (:1938-1973), `get_group` (:1975-2003) and `get_address` (:2005-2032) of
`Lib/email/_header_value_parser.py` (CPython 3.15.2), stated over what the functions they call
return (`get_cfws`, `get_mailbox_list`, `get_display_name`, `get_mailbox`, each with its own
reviewed spec), so every branch is stated for every input. The re-parse defect of gh-152519
(`textlibs-email-local-part-decoded-reparse`; the remainders refuted in
`textlibs-email-group-list-rest` and `textlibs-email-address-rest`) lives in those callees;
these statements take their results as given.
-/

namespace PyLean.TextLibs.Email

open PyLean.UnicodeObj

/-- `GroupList(ks)` with defects `ds`. -/
def GL (ks : List Tok) (ds : List Defect) : Tok := .node .groupList "group-list" ks ds []

def eohBeforeGL : Defect := invalidHeader (S "end of header before group-list")
def eohInGL : Defect := invalidHeader (S "end of header in group-list")
def emptyEntriesGL : Defect := obsoleteHeader (S "group-list with empty entries")

/-- `MailboxList.all_mailboxes` (:363-366) is empty: no element is typed 'mailbox' or
'invalid-mailbox'. -/
def NoMailbox (ml : Tok) : Prop := ∀ x ∈ ml.kids, x.ty ≠ "mailbox" ∧ x.ty ≠ "invalid-mailbox"

theorem mailboxListAll_nil {ml : Tok} : mailboxListAll ml = [] ↔ NoMailbox ml := by
  unfold mailboxListAll NoMailbox
  rw [List.filter_eq_nil_iff]
  simp only [Bool.or_eq_true, beq_iff_eq, not_or]

/-- A token's type, its elements' types and its defects. -/
def shapeOf (t : Tok) : String × List String × List Defect := (t.ty, t.kids.map Tok.ty, t.ds)

/-- A parser run at fuel 100 with `_ew.decode` refusing everything: the shape of the token and
the rest, or the exception. -/
def runOf (f : Cfg → Nat → Str → EPy (Tok × Str)) (v : Str) :
    Option ((String × List String × List Defect) × Str) ⊕ Option EExc :=
  match f cfgCaught 100 v with
  | .ok (t, r) => .inl (some (shapeOf t, r))
  | .error e => .inr (some e)

/-- `get_group_list` (:1938-1973), for every `_ew.decode`, fuel and value:
1. `''`: an empty `GroupList` with 'end of header before group-list' (:1944-1947);
2. a CFWS leader that `get_cfws` reads to the end: `[leader]` with 'end of header in group-list'
   (:1949-1958);
3. a CFWS leader followed by ';': `[leader]`, the rest from the ';' (:1959-1961);
4. otherwise (after the leader, if any) `get_mailbox_list`'s list `ml` and rest: when no element
   of `ml` is typed 'mailbox' or 'invalid-mailbox', the leader and `ml`'s elements (not `ml`
   itself, nor its defects) with 'group-list with empty entries' (:1962-1969); else `[ml]` with
   the leader spliced in front of `ml`'s elements (:1970-1973);
5. an exception of `get_cfws` or `get_mailbox_list` propagates.
Through the model on 3.15.2's outputs: '' -> [] with the first defect; ' (c)' -> [cfws] with
the second; ' ;x' -> [cfws], ';x'; ' , ,;x' -> cfws, ',', cfws, ',' with the third, ';x';
';x' -> [] with the third; 'a@b, c@d;x' and ' a@b;x' -> [mailbox-list], ';x'. -/
def GroupListSpec : Prop :=
  (∀ (cfg : Cfg) (n : Nat), getGroupList cfg n [] = .ok (GL [] [eohBeforeGL], [])) ∧
  (∀ (cfg : Cfg) (n : Nat) (c : Nat) (v : Str) (l : Tok), isCfwsLeader c = true →
    getCfws n (c :: v) = .ok (l, []) → getGroupList cfg n (c :: v) = .ok (GL [l] [eohInGL], [])) ∧
  (∀ (cfg : Cfg) (n : Nat) (c : Nat) (v r : Str) (l : Tok), isCfwsLeader c = true →
    getCfws n (c :: v) = .ok (l, 59 :: r) → getGroupList cfg n (c :: v) = .ok (GL [l] [], 59 :: r)) ∧
  (∀ (cfg : Cfg) (n : Nat) (c : Nat) (v : Str) (l : Tok) (d : Nat) (w r : Str) (ml : Tok),
    isCfwsLeader c = true → getCfws n (c :: v) = .ok (l, d :: w) → d ≠ 59 →
    getMailboxList cfg n (d :: w) = .ok (ml, r) →
    (NoMailbox ml → getGroupList cfg n (c :: v) = .ok (GL (l :: ml.kids) [emptyEntriesGL], r)) ∧
    (¬ NoMailbox ml → getGroupList cfg n (c :: v) = .ok (GL [ml.prepend l] [], r))) ∧
  (∀ (cfg : Cfg) (n : Nat) (c : Nat) (v r : Str) (ml : Tok),
    isCfwsLeader c = false → getMailboxList cfg n (c :: v) = .ok (ml, r) →
    (NoMailbox ml → getGroupList cfg n (c :: v) = .ok (GL ml.kids [emptyEntriesGL], r)) ∧
    (¬ NoMailbox ml → getGroupList cfg n (c :: v) = .ok (GL [ml] [], r))) ∧
  (∀ (cfg : Cfg) (n : Nat) (c : Nat) (v : Str) (e : EExc), isCfwsLeader c = true →
    getCfws n (c :: v) = .error e → getGroupList cfg n (c :: v) = .error e) ∧
  (∀ (cfg : Cfg) (n : Nat) (c : Nat) (v : Str) (l : Tok) (d : Nat) (w : Str) (e : EExc),
    isCfwsLeader c = true → getCfws n (c :: v) = .ok (l, d :: w) → d ≠ 59 →
    getMailboxList cfg n (d :: w) = .error e → getGroupList cfg n (c :: v) = .error e) ∧
  (∀ (cfg : Cfg) (n : Nat) (c : Nat) (v : Str) (e : EExc), isCfwsLeader c = false →
    getMailboxList cfg n (c :: v) = .error e → getGroupList cfg n (c :: v) = .error e) ∧
  runOf getGroupList [] = .inl (some (("group-list", [], [eohBeforeGL]), [])) ∧
  runOf getGroupList (S " (c)") = .inl (some (("group-list", ["cfws"], [eohInGL]), [])) ∧
  runOf getGroupList (S " ;x") = .inl (some (("group-list", ["cfws"], []), S ";x")) ∧
  runOf getGroupList (S " , ,;x") = .inl (some (("group-list",
    ["cfws", "list-separator", "cfws", "list-separator"], [emptyEntriesGL]), S ";x")) ∧
  runOf getGroupList (S ";x") = .inl (some (("group-list", [], [emptyEntriesGL]), S ";x")) ∧
  runOf getGroupList (S "a@b, c@d;x") = .inl (some (("group-list", ["mailbox-list"], []), S ";x")) ∧
  runOf getGroupList (S " a@b;x") = .inl (some (("group-list", ["mailbox-list"], []), S ";x"))

theorem groupListSpec_proven : GroupListSpec := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · intro cfg n; rfl
  · intro cfg n c v l hc hl
    simp [getGroupList, headIs, hc, hl, bind, Except.bind, pure, Except.pure, GL, mkL, LC.defTy,
      Tok.addDefect, Tok.push, eohInGL]
  · intro cfg n c v r l hc hl
    simp [getGroupList, headIs, hc, hl, bind, Except.bind, pure, Except.pure, GL, mkL, LC.defTy, Tok.push]
  · intro cfg n c v l d w r ml hc hl hd hm
    have hd' : (d == 59) = false := by simpa using hd
    constructor
    · intro hn
      have := mailboxListAll_nil.mpr hn
      simp [getGroupList, headIs, hc, hl, hd', hm, bind, Except.bind, pure, Except.pure, GL, mkL,
        LC.defTy, Tok.push, Tok.pushAll, Tok.addDefect, this, emptyEntriesGL]
    · intro hn
      have : (mailboxListAll ml).isEmpty = false := by
        cases h : mailboxListAll ml with
        | nil => exact absurd (mailboxListAll_nil.mp h) hn
        | cons _ _ => rfl
      simp [getGroupList, headIs, hc, hl, hd', hm, bind, Except.bind, pure, Except.pure, GL, mkL,
        LC.defTy, Tok.push, this]
  · intro cfg n c v r ml hc hm
    constructor
    · intro hn
      have := mailboxListAll_nil.mpr hn
      simp [getGroupList, headIs, hc, hm, bind, Except.bind, pure, Except.pure, GL, mkL,
        LC.defTy, Tok.pushAll, Tok.addDefect, this, emptyEntriesGL]
    · intro hn
      have : (mailboxListAll ml).isEmpty = false := by
        cases h : mailboxListAll ml with
        | nil => exact absurd (mailboxListAll_nil.mp h) hn
        | cons _ _ => rfl
      simp [getGroupList, headIs, hc, hm, bind, Except.bind, pure, Except.pure, GL, mkL,
        LC.defTy, Tok.push, this]
  · intro cfg n c v e hc hl
    simp [getGroupList, headIs, hc, hl, bind, Except.bind]
  · intro cfg n c v l d w e hc hl hd hm
    have hd' : (d == 59) = false := by simpa using hd
    simp [getGroupList, headIs, hc, hl, hd', hm, bind, Except.bind, pure, Except.pure]
  · intro cfg n c v e hc hm
    simp [getGroupList, headIs, hc, hm, bind, Except.bind, pure, Except.pure]

/-! ## `get_group` -/

/-- `Group(ks)` with defects `ds`. -/
def GR (ks : List Tok) (ds : List Defect) : Tok := .node .group "group" ks ds []
def grColon : Tok := VT [58] "group-display-name-terminator"
def grSemi : Tok := VT [59] "group-terminator"
def eohInGroup : Defect := invalidHeader (S "end of header in group")

/-- `get_group` (:1975-2003), for every `_ew.decode`, fuel and value, after `get_display_name`
returns a display name `dn` and a rest:
1. a rest that is empty or does not start with ':' raises
   "expected ':' at end of group display name but found '<rest>'" (:1981-1983);
2. ':' then ';' gives `[dn, ':', ';']` and what follows the ';', with no CFWS read (:1987-1989);
3. otherwise `get_group_list` reads what follows the ':' to a group list `gl` and a rest:
   empty: `[dn, ':', gl, ';']` (the ';' appended anyway) with 'end of header in group'
   (:1992-1994, :1998); starting with a character other than ';': raises
   "expected ';' at end of group but found <rest>" (no quotes, :1995-1997); ';' then `w`:
   `[dn, ':', gl, ';']` and `w`, or, when `w` starts with a CFWS leader, `get_cfws(w)`'s token
   appended and its rest (:1998-2002);
4. an exception of `get_display_name`, `get_group_list` or that `get_cfws` propagates.
On 3.15.2: 'g:;x' -> display-name, ':', ';' and 'x'; 'g: a@b;  (c) x' -> ..., group-list, ';',
cfws and 'x'; 'g: a@b' -> ..., ';' with 'end of header in group'; 'g' raises
"expected ':' at end of group display name but found ''". -/
def GroupSpec : Prop :=
  (∀ (cfg : Cfg) (n : Nat) (v : Str) (e : EExc), getDisplayName cfg n v = .error e →
    getGroup cfg n v = .error e) ∧
  (∀ (cfg : Cfg) (n : Nat) (v : Str) (dn : Tok) (r : Str), getDisplayName cfg n v = .ok (dn, r) →
    headIs (· == 58) r = false →
    getGroup cfg n v = .error (.hpe (S "expected ':' at end of group display name but found '" ++ r ++ S "'"))) ∧
  (∀ (cfg : Cfg) (n : Nat) (v : Str) (dn : Tok) (r : Str), getDisplayName cfg n v = .ok (dn, 58 :: 59 :: r) →
    getGroup cfg n v = .ok (GR [dn, grColon, grSemi] [], r)) ∧
  (∀ (cfg : Cfg) (n : Nat) (v : Str) (dn : Tok) (u : Str), getDisplayName cfg n v = .ok (dn, 58 :: u) →
    headIs (· == 59) u = false →
    (∀ e, getGroupList cfg n u = .error e → getGroup cfg n v = .error e) ∧
    (∀ gl, getGroupList cfg n u = .ok (gl, []) →
      getGroup cfg n v = .ok (GR [dn, grColon, gl, grSemi] [eohInGroup], [])) ∧
    (∀ gl c w, getGroupList cfg n u = .ok (gl, c :: w) → c ≠ 59 →
      getGroup cfg n v = .error (.hpe (S "expected ';' at end of group but found " ++ c :: w))) ∧
    (∀ gl w, getGroupList cfg n u = .ok (gl, 59 :: w) → headIs isCfwsLeader w = false →
      getGroup cfg n v = .ok (GR [dn, grColon, gl, grSemi] [], w)) ∧
    (∀ gl w t r, getGroupList cfg n u = .ok (gl, 59 :: w) → headIs isCfwsLeader w = true →
      getCfws n w = .ok (t, r) → getGroup cfg n v = .ok (GR [dn, grColon, gl, grSemi, t] [], r)) ∧
    (∀ gl w e, getGroupList cfg n u = .ok (gl, 59 :: w) → headIs isCfwsLeader w = true →
      getCfws n w = .error e → getGroup cfg n v = .error e)) ∧
  runOf getGroup (S "g:;x") = .inl (some (("group",
    ["display-name", "group-display-name-terminator", "group-terminator"], []), S "x")) ∧
  runOf getGroup (S "g: a@b;  (c) x") = .inl (some (("group",
    ["display-name", "group-display-name-terminator", "group-list", "group-terminator", "cfws"], []), S "x")) ∧
  runOf getGroup (S "g: a@b") = .inl (some (("group",
    ["display-name", "group-display-name-terminator", "group-list", "group-terminator"], [eohInGroup]), [])) ∧
  runOf getGroup (S "g") = .inr (some (.hpe (S "expected ':' at end of group display name but found ''")))

theorem groupSpec_proven : GroupSpec := by
  refine ⟨?_, ?_, ?_, ?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · intro cfg n v e h
    simp [getGroup, h, bind, Except.bind]
  · intro cfg n v dn r h hr
    unfold getGroup
    simp only [h, bind, Except.bind]
    split
    · rename_i u
      simp [headIs] at hr
    · rfl
  · intro cfg n v dn r h
    simp [getGroup, h, bind, Except.bind, pure, Except.pure, GR, grColon, grSemi, mkL, LC.defTy, Tok.push]
  · intro cfg n v dn u h hu
    have hsplit : getGroup cfg n v = (do
        let (tok, value) ← getGroupList cfg n u
        let g := ((mkL .group).push dn).push (VT [58] "group-display-name-terminator") |>.push tok
        let g ← match value with
          | [] => pure (g.addDefect (invalidHeader (S "end of header in group")))
          | c :: _ =>
            if c != 59 then throw (.hpe (S "expected ';' at end of group but found " ++ value))
            else pure g
        optCfws n (g.push (VT [59] "group-terminator")) (value.drop 1)) := by
      unfold getGroup
      simp only [h, bind, Except.bind]
      cases u with
      | nil => rfl
      | cons c t =>
        have : c ≠ 59 := by simpa [headIs] using hu
        split <;> first | rfl | (exfalso; simp_all)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e he; rw [hsplit]; simp [he, bind, Except.bind]
    · intro gl hg; rw [hsplit]
      simp [hg, bind, Except.bind, pure, Except.pure, optCfws, headIs, GR, grColon, grSemi, mkL,
        LC.defTy, Tok.push, Tok.addDefect, eohInGroup]
    · intro gl c w hg hc; rw [hsplit]
      have : (c != 59) = true := by simpa using hc
      simp [hg, bind, Except.bind, this]
      rfl
    · intro gl w hg hw; rw [hsplit]
      simp [hg, bind, Except.bind, pure, Except.pure, optCfws, hw, GR, grColon, grSemi, mkL,
        LC.defTy, Tok.push]
    · intro gl w t r hg hw hc; rw [hsplit]
      simp [hg, bind, Except.bind, pure, Except.pure, optCfws, hw, hc, GR, grColon, grSemi, mkL,
        LC.defTy, Tok.push]
    · intro gl w e hg hw hc; rw [hsplit]
      simp [hg, bind, Except.bind, pure, Except.pure, optCfws, hw, hc]

/-! ## `get_address` -/

def AD (t : Tok) : Tok := .node .address "address" [t] [] []

/-- `get_address` (:2005-2032), for every `_ew.decode`, fuel and value: `get_group` first; its
group and rest in an `Address` when it succeeds; any exception but `HeaderParseError`
propagates; on `HeaderParseError`, `get_mailbox`'s mailbox and rest in an `Address`, its
exception other than `HeaderParseError` propagated, and its `HeaderParseError` replaced by
"expected address but found '<value>'" (:2023-2031). On 3.15.2: 'a@b' -> Address[Mailbox];
'g: a@b;' -> Address[Group]; ',' raises "expected address but found ','"; '' raises
IndexError (get_group's get_display_name; get_address_list never passes ''). -/
def AddressSpec : Prop :=
  (∀ (cfg : Cfg) (n : Nat) (v : Str) (g : Tok) (r : Str), getGroup cfg n v = .ok (g, r) →
    getAddress cfg n v = .ok (AD g, r)) ∧
  (∀ (cfg : Cfg) (n : Nat) (v : Str) (e : EExc), getGroup cfg n v = .error e → e.isHpe = false →
    getAddress cfg n v = .error e) ∧
  (∀ (cfg : Cfg) (n : Nat) (v : Str) (e : EExc), getGroup cfg n v = .error e → e.isHpe = true →
    (∀ m r, getMailbox cfg n v = .ok (m, r) → getAddress cfg n v = .ok (AD m, r)) ∧
    (∀ e2, getMailbox cfg n v = .error e2 → e2.isHpe = true →
      getAddress cfg n v = .error (.hpe (S "expected address but found '" ++ v ++ S "'"))) ∧
    (∀ e2, getMailbox cfg n v = .error e2 → e2.isHpe = false → getAddress cfg n v = .error e2)) ∧
  runOf getAddress (S "a@b") = .inl (some (("address", ["mailbox"], []), [])) ∧
  runOf getAddress (S "g: a@b;") = .inl (some (("address", ["group"], []), [])) ∧
  runOf getAddress (S ",") = .inr (some (.hpe (S "expected address but found ','"))) ∧
  runOf getAddress [] = .inr (some strIndexError)

theorem addressSpec_proven : AddressSpec := by
  refine ⟨?_, ?_, ?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · intro cfg n v g r h
    simp [getAddress, h, bind, Except.bind, pure, Except.pure, AD, mkL, LC.defTy, Tok.push]
  · intro cfg n v e h he
    simp [getAddress, h, he, bind, Except.bind]
    rfl
  · intro cfg n v e h he
    refine ⟨?_, ?_, ?_⟩
    · intro m r hm
      simp [getAddress, h, he, hm, bind, Except.bind, pure, Except.pure, AD, mkL, LC.defTy, Tok.push]
    · intro e2 hm h2
      simp [getAddress, h, he, hm, h2, bind, Except.bind]
      rfl
    · intro e2 hm h2
      simp [getAddress, h, he, hm, h2, bind, Except.bind]
      rfl

end PyLean.TextLibs.Email
