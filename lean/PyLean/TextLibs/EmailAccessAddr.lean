import PyLean.TextLibs.EmailAccessSpec

/-!
Properties of the address accessors of `Lib/email/_header_value_parser.py` (CPython 3.15.2):
`mailboxes`/`all_mailboxes`/`addresses`, `display_name`, `local_part`, `domain`, `route`,
`addr_spec`, `ObsRoute.domains`, `AddrSpec`, `LocalPart.local_part`, `Domain`/`DomainLiteral`,
`Parameter.section_number`, `MsgID.fold`, `MessageIDList.message_ids` and `get_obs_local_part`.
Runs are checked against 3.15.2.
-/

namespace PyLean.TextLibs.Email

open PyLean.UnicodeObj

-- The run views below are tuples of up to five options; their `DecidableEq` needs a larger instance.
set_option synthInstance.maxSize 1024

/-! ## `mailboxes` and `all_mailboxes` -/

/-- `mailboxes` (second) is `all_mailboxes` (first) without the elements of type
'invalid-mailbox', every element of `all_mailboxes` is of type 'mailbox' or 'invalid-mailbox',
and one raises iff the other does. -/
def MbRel : EPy (List Tok) → EPy (List Tok) → Prop
  | .ok xs, .ok ys => ys = xs.filter (·.ty == "mailbox") ∧ ∀ x ∈ xs, x.ty = "mailbox" ∨ x.ty = "invalid-mailbox"
  | .error _, .error _ => True
  | _, _ => False

theorem mbRel_app {a a' b b' : EPy (List Tok)} (h1 : MbRel a a') (h2 : MbRel b b') :
    MbRel (do let x ← a; let y ← b; pure (x ++ y)) (do let x ← a'; let y ← b'; pure (x ++ y)) := by
  cases a <;> cases a' <;> cases b <;> cases b' <;>
    simp_all [MbRel, bind, Except.bind, pure, Except.pure, List.filter_append]
  rename_i xs ys zs ws
  intro x hx; rcases hx with hx | hx
  · exact h1.2 x hx
  · exact h2.2 x hx

theorem mbRel_err (e e' : EExc) : MbRel (.error e) (.error e') := trivial

mutual
theorem mbs_rel : ∀ t : Tok, MbRel (t.mbs true) (t.mbs false)
  | .term .. => by simp [Tok.mbs, MbRel, Except.instMonad, throw, throwThe, MonadExceptOf.throw]
  | .node c ty ks ds a => by
    cases c
    case addressList => exact mbsAddrs_rel ks
    case group => exact mbsAt2_rel ks
    case mailboxList =>
      simp only [Tok.mbs, Bool.true_and, Bool.false_and, Bool.or_false]
      refine ⟨?_, fun x hx => ?_⟩
      · rw [List.filter_filter]
        congr 1; funext x
        cases h : (x.ty == "mailbox") <;> simp [h]
      · have := (List.mem_filter.mp hx).2
        simp at this; rcases this with h | h <;> simp [h]
    case groupList =>
      match ks with
      | [] => simp [Tok.mbs, MbRel, pure, Except.pure]
      | k :: _ =>
        have ih := mbs_rel k
        by_cases h : k.ty = "mailbox-list"
        · simpa [Tok.mbs, h] using ih
        · simp [Tok.mbs, h, MbRel, pure, Except.pure]
    case address =>
      match ks with
      | [] => exact trivial
      | k :: _ =>
        have ih := mbs_rel k
        by_cases h1 : k.ty = "mailbox"
        · simp [Tok.mbs, h1, MbRel, pure, Except.pure]
        · by_cases h2 : k.ty = "invalid-mailbox"
          · simp [Tok.mbs, h1, h2, MbRel, pure, Except.pure]
          · simpa [Tok.mbs, h1, h2] using ih
    all_goals exact trivial
theorem mbsAddrs_rel : ∀ ks : List Tok, MbRel (mbsAddrs true ks) (mbsAddrs false ks)
  | [] => by simp [mbsAddrs, MbRel, pure, Except.pure]
  | k :: ks => by
    have ih1 := mbs_rel k
    have ih2 := mbsAddrs_rel ks
    by_cases h : k.ty = "address"
    · simp only [mbsAddrs, h, beq_self_eq_true, ↓reduceIte]
      exact mbRel_app ih1 ih2
    · simpa [mbsAddrs, h] using ih2
theorem mbsAt2_rel : ∀ ks : List Tok, MbRel (mbsAt2 true ks) (mbsAt2 false ks)
  | [] => trivial
  | [_] => trivial
  | [_, _] => trivial
  | _ :: _ :: k :: _ => by
    have ih := mbs_rel k
    by_cases h : k.ty = "group-list"
    · simpa [mbsAt2, h] using ih
    · simp [mbsAt2, h, MbRel, pure, Except.pure]
end

/-- `get_address_list(v)[0]`. -/
def alOf (v : String) : Option Tok :=
  match getAddressList cfgCaught 400 (S v) with
  | .ok (t, _) => some t
  | .error _ => none

/-- The `addr_spec` of each of a list of mailboxes. -/
def specsOf (r : EPy (List Tok)) : Option (List (String × Option Str)) :=
  match r with
  | .ok ms => (ms.mapM (fun (m : Tok) => (fun s => (m.ty, s)) <$> m.addrSpec)).toOption
  | .error _ => none

/-- `AddressList.mailboxes`/`all_mailboxes`/`addresses` (:316-327), `Address.mailboxes`/
`all_mailboxes` (:339-353), `MailboxList.mailboxes`/`all_mailboxes` (:359-366),
`GroupList.mailboxes`/`all_mailboxes` (:373-383) and `Group.mailboxes`/`all_mailboxes`
(:390-400): for every tree, `mailboxes` is `all_mailboxes` without the invalid mailboxes (type
'invalid-mailbox', which `get_mailbox` gives a `Mailbox` with a defect, :1935-1938), every
element of `all_mailboxes` is of type 'mailbox' or 'invalid-mailbox', and one raises iff the
other does; an address list's are those of its addresses, in order. On 3.15.2,
`get_address_list('a@b, x y, g: c@d, bad, e@f;, h@i')[0]` has the mailboxes a@b, c@d, e@f, h@i,
all_mailboxes a@b, the invalid '"x y"', c@d, the invalid 'bad', e@f, h@i (by addr_spec), four
addresses; `get_group('g:;')[0]` has none of either. -/
def MailboxesSpec : Prop :=
  (∀ t : Tok, MbRel (t.mbs true) (t.mbs false)) ∧
  (∀ (all : Bool) (ty : String) (ks : List Tok) (ds : List Defect) (a : List (String × AV)),
    (Tok.node .addressList ty ks ds a).mbs all = mbsAddrs all ks ∧
    (∀ k, k ∈ addressesOf ks ↔ k ∈ ks ∧ k.ty = "address")) ∧
  ((alOf "a@b, x y, g: c@d, bad, e@f;, h@i").bind (fun t => specsOf (t.mbs false)) =
    some [("mailbox", some (S "a@b")), ("mailbox", some (S "c@d")), ("mailbox", some (S "e@f")),
      ("mailbox", some (S "h@i"))]) ∧
  ((alOf "a@b, x y, g: c@d, bad, e@f;, h@i").bind (fun t => specsOf (t.mbs true)) =
    some [("mailbox", some (S "a@b")), ("invalid-mailbox", some (S "\"x y\"")), ("mailbox", some (S "c@d")),
      ("invalid-mailbox", some (S "bad")), ("mailbox", some (S "e@f")), ("mailbox", some (S "h@i"))]) ∧
  ((alOf "a@b, x y, g: c@d, bad, e@f;, h@i").map (fun t => (addressesOf t.kids).length) = some 4) ∧
  ((match getGroup cfgCaught 100 (S "g:;") with
    | .ok (g, _) => specsOf (g.mbs false)
    | .error _ => none) = some []) ∧
  ((match getGroup cfgCaught 100 (S "g:;") with
    | .ok (g, _) => specsOf (g.mbs true)
    | .error _ => none) = some [])

theorem mailboxesSpec_proven : MailboxesSpec := by
  refine ⟨mbs_rel, fun all ty ks ds a => ⟨rfl, fun k => by simp [addressesOf]⟩, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ## `display_name` -/

/-- `x.display_name` of a parse, `None` as `none`. -/
def dnOf (p : Str → EPy (Tok × Str)) (v : String) : Option (Option Str) :=
  match p (S v) with
  | .ok (t, _) => t.dispName.toOption
  | .error _ => none

/-- `Address.display_name` (:335-337), `Group.display_name` (:403-404),
`NameAddr.display_name` (:412-415), `Mailbox.display_name` (:483-485) and
`InvalidMailbox.display_name` (:510-511), for every element list: an address answers its group's
display name and `None` for anything else first; a group answers its first element's; a name-addr
`None` when it has one element (the angle-addr alone) and otherwise its first element's; a mailbox
its name-addr's and `None` for a bare addr-spec; an invalid mailbox `None`; an empty address,
group, name-addr or mailbox raises IndexError. On 3.15.2: the addresses of
`get_address_list('a@b, x y, g: c@d, bad, e@f;, h@i')` have display names None, None, 'g', None;
`get_mailbox('Foo Bar <@r1,@r2:a.b@[1.2.3.4]>')` 'Foo Bar'; `get_mailbox('a@b')` None;
`get_group('g:;')` 'g'. -/
def DisplayNameSpec : Prop :=
  (∀ (ty : String) (k : Tok) (ks : List Tok) (ds : List Defect) (a : List (String × AV)),
    (Tok.node .address ty (k :: ks) ds a).dispName = (if k.ty == "group" then k.dispName else .ok none) ∧
    (Tok.node .group ty (k :: ks) ds a).dispName = k.dispName ∧
    (Tok.node .mailbox ty (k :: ks) ds a).dispName = (if k.ty == "name-addr" then k.dispName else .ok none) ∧
    (Tok.node .nameAddr ty [k] ds a).dispName = .ok none ∧
    (ks ≠ [] → (Tok.node .nameAddr ty (k :: ks) ds a).dispName = k.dispName) ∧
    (Tok.node .invalidMailbox ty ks ds a).dispName = .ok none) ∧
  (∀ (c : LC) (ty : String) (ds : List Defect) (a : List (String × AV)),
    c = .address ∨ c = .group ∨ c = .mailbox ∨ c = .nameAddr →
    (Tok.node c ty [] ds a).dispName = .error listIndexError) ∧
  ((alOf "a@b, x y, g: c@d, bad, e@f;, h@i").bind (fun t => ((addressesOf t.kids).mapM Tok.dispName).toOption) =
    some [none, none, some (S "g"), none]) ∧
  dnOf (getMailbox cfgCaught 100) "Foo Bar <@r1,@r2:a.b@[1.2.3.4]>" = some (some (S "Foo Bar")) ∧
  dnOf (getMailbox cfgCaught 100) "a@b" = some none ∧
  dnOf (getGroup cfgCaught 100) "g:;" = some (some (S "g"))

theorem displayNameSpec_proven : DisplayNameSpec := by
  refine ⟨?_, ?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · intro ty k ks ds a
    refine ⟨?_, rfl, ?_, rfl, ?_, rfl⟩
    · by_cases h : k.ty = "group" <;> simp [Tok.dispName, dnFirst, h, pure, Except.pure]
    · by_cases h : k.ty = "name-addr" <;> simp [Tok.dispName, dnFirst, h, pure, Except.pure]
    · intro hne
      match ks, hne with
      | _ :: _, _ => rfl
  · intro c ty ds a h
    rcases h with rfl | rfl | rfl | rfl <;> rfl

/-! ## `local_part`, `domain`, `route`, `addr_spec` of mailboxes -/

theorem lpLast_eq : ∀ ks : List Tok, lpLast ks =
    match ks.getLast? with | some k => k.localPart | none => throw listIndexError
  | [] => rfl
  | [_] => by simp [lpLast]
  | k :: k2 :: ks => by
    rw [lpLast, lpLast_eq (k2 :: ks)]; simp
theorem dLast_eq : ∀ ks : List Tok, dLast ks =
    match ks.getLast? with | some k => k.domain | none => throw listIndexError
  | [] => rfl
  | [_] => by simp [dLast]
  | k :: k2 :: ks => by
    rw [dLast, dLast_eq (k2 :: ks)]; simp
theorem rLast_eq : ∀ ks : List Tok, rLast ks =
    match ks.getLast? with | some k => k.route | none => throw listIndexError
  | [] => rfl
  | [_] => by simp [rLast]
  | k :: k2 :: ks => by
    rw [rLast, rLast_eq (k2 :: ks)]; simp
theorem asLast_eq : ∀ ks : List Tok, asLast ks =
    match ks.getLast? with | some k => k.addrSpec | none => throw listIndexError
  | [] => rfl
  | [_] => by simp [asLast]
  | k :: k2 :: ks => by
    rw [asLast, asLast_eq (k2 :: ks)]; simp

theorem lpFind_eq : ∀ ks : List Tok, lpFind ks =
    match ks.find? (·.ty == "addr-spec") with | some x => x.localPart | none => pure none
  | [] => rfl
  | k :: ks => by
    by_cases h : k.ty = "addr-spec" <;> simp [lpFind, h, lpFind_eq ks, List.find?_cons]
theorem dFind_eq : ∀ ks : List Tok, dFind ks =
    match ks.find? (·.ty == "addr-spec") with | some x => x.domain | none => pure none
  | [] => rfl
  | k :: ks => by
    by_cases h : k.ty = "addr-spec" <;> simp [dFind, h, dFind_eq ks, List.find?_cons]
theorem rFind_eq : ∀ ks : List Tok, rFind ks =
    match ks.find? (·.ty == "obs-route") with | some x => some <$> domainsOf x | none => pure none
  | [] => rfl
  | k :: ks => by
    by_cases h : k.ty = "obs-route" <;> simp [rFind, h, rFind_eq ks, List.find?_cons]

/-- What `AngleAddr.addr_spec` (:461-464) answers for its first 'addr-spec' element `x`. -/
def angleOut (x : Tok) : EPy (Option Str) := do
  let lp ← x.localPart
  if (match lp with | some s => !s.isEmpty | none => false) then x.addrSpec
  else do
    let a ← x.addrSpec
    match a with
    | some a => pure (some (quoteString (pyStrOpt lp) ++ a))
    | none => throw (typeErr "can only concatenate str (not \"NoneType\") to str")

theorem asAngle_eq : ∀ ks : List Tok, asAngle ks =
    match ks.find? (·.ty == "addr-spec") with | some x => angleOut x | none => pure (some (S "<>"))
  | [] => rfl
  | k :: ks => by
    by_cases h : k.ty = "addr-spec"
    · simp [asAngle, h, angleOut]; rfl
    · simp [asAngle, h, asAngle_eq ks]

/-- `(display_name, local_part, domain, route, addr_spec)` of a parse. -/
def mbViewOf (p : Str → EPy (Tok × Str)) (v : String) :
    Option (Option Str × Option Str × Option Str × Option (List (Option Str)) × Option Str) :=
  match p (S v) with
  | .ok (t, _) =>
    (do pure (← t.dispName, ← t.localPart, ← t.domain, ← t.route, ← t.addrSpec) : EPy _).toOption
  | .error _ => none

/-- `(local_part, domain, route, addr_spec)` of a parse, for classes without `display_name`. -/
def aaViewOf (p : Str → EPy (Tok × Str)) (v : String) :
    Option (Option Str × Option Str × Option (List (Option Str)) × Option Str) :=
  match p (S v) with
  | .ok (t, _) => (do pure (← t.localPart, ← t.domain, ← t.route, ← t.addrSpec) : EPy _).toOption
  | .error _ => none

/-- `NameAddr.local_part`/`domain`/`route`/`addr_spec` (:418-431), `AngleAddr.local_part`/
`domain`/`route`/`addr_spec` (:440-466), `ObsRoute.domains` (:474-475), `Mailbox.local_part`/
`domain`/`route`/`addr_spec` (:488-502) and the `InvalidMailbox` aliases (:515), for every element
list: a name-addr answers its last element's (IndexError when empty); an angle-addr its first
'addr-spec' element's local part and domain (`None` without one), its first 'obs-route' element's
`domains` as the route (`None` without one, `AttributeError` for a class other than `ObsRoute`),
and as `addr_spec` that element's `addr_spec` when its local part is truthy, else
`quote_string(local_part) + addr_spec`, and '<>' without one; a mailbox its first element's (the
route only of a 'name-addr', else `None`); an invalid mailbox `None` for all four; an obs-route's
`domains` are the `domain` of each 'domain' element, in order. On 3.15.2:
`get_mailbox('Foo Bar <@r1,@r2:a.b@[1.2.3.4]>')` gives ('Foo Bar', 'a.b', '[1.2.3.4]',
['r1', 'r2'], 'a.b@[1.2.3.4]'); `get_mailbox('a@b')` (None, 'a', 'b', None, 'a@b');
`get_mailbox('<""@x>')` the local part '' and the addr_spec '""@x' (the empty local part quoted);
`get_angle_addr('<>')` (None, None, None, '<>'). -/
def MailboxPartsSpec : Prop :=
  (∀ (ty : String) (ks : List Tok) (ds : List Defect) (a : List (String × AV)),
    (Tok.node .nameAddr ty ks ds a).localPart = (match ks.getLast? with | some k => k.localPart | none => throw listIndexError) ∧
    (Tok.node .nameAddr ty ks ds a).domain = (match ks.getLast? with | some k => k.domain | none => throw listIndexError) ∧
    (Tok.node .nameAddr ty ks ds a).route = (match ks.getLast? with | some k => k.route | none => throw listIndexError) ∧
    (Tok.node .nameAddr ty ks ds a).addrSpec = (match ks.getLast? with | some k => k.addrSpec | none => throw listIndexError) ∧
    (Tok.node .angleAddr ty ks ds a).localPart = (match ks.find? (·.ty == "addr-spec") with | some x => x.localPart | none => pure none) ∧
    (Tok.node .angleAddr ty ks ds a).domain = (match ks.find? (·.ty == "addr-spec") with | some x => x.domain | none => pure none) ∧
    (Tok.node .angleAddr ty ks ds a).route = (match ks.find? (·.ty == "obs-route") with | some x => some <$> domainsOf x | none => pure none) ∧
    (Tok.node .angleAddr ty ks ds a).addrSpec = (match ks.find? (·.ty == "addr-spec") with | some x => angleOut x | none => pure (some (S "<>"))) ∧
    (Tok.node .invalidMailbox ty ks ds a).localPart = .ok none ∧ (Tok.node .invalidMailbox ty ks ds a).domain = .ok none ∧
    (Tok.node .invalidMailbox ty ks ds a).route = .ok none ∧ (Tok.node .invalidMailbox ty ks ds a).addrSpec = .ok none ∧
    domainsOf (.node .obsRoute ty ks ds a) = (ks.filter (·.ty == "domain")).mapM Tok.domain) ∧
  (∀ (ty : String) (k : Tok) (ks : List Tok) (ds : List Defect) (a : List (String × AV)),
    (Tok.node .mailbox ty (k :: ks) ds a).localPart = k.localPart ∧
    (Tok.node .mailbox ty (k :: ks) ds a).domain = k.domain ∧
    (Tok.node .mailbox ty (k :: ks) ds a).route = (if k.ty == "name-addr" then k.route else .ok none) ∧
    (Tok.node .mailbox ty (k :: ks) ds a).addrSpec = k.addrSpec) ∧
  mbViewOf (getMailbox cfgCaught 100) "Foo Bar <@r1,@r2:a.b@[1.2.3.4]>" =
    some (some (S "Foo Bar"), some (S "a.b"), some (S "[1.2.3.4]"), some [some (S "r1"), some (S "r2")],
      some (S "a.b@[1.2.3.4]")) ∧
  mbViewOf (getMailbox cfgCaught 100) "a@b" = some (none, some (S "a"), some (S "b"), none, some (S "a@b")) ∧
  mbViewOf (getMailbox cfgCaught 100) "<\"\"@x>" = some (none, some [], some (S "x"), none, some (S "\"\"@x")) ∧
  aaViewOf (getAngleAddr cfgCaught 100) "<>" = some (none, none, none, some (S "<>"))

theorem mailboxPartsSpec_proven : MailboxPartsSpec := by
  refine ⟨?_, ?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · intro ty ks ds a
    exact ⟨lpLast_eq ks, dLast_eq ks, rLast_eq ks, asLast_eq ks, lpFind_eq ks, dFind_eq ks, rFind_eq ks,
      asAngle_eq ks, rfl, rfl, rfl, rfl, rfl⟩
  · intro ty k ks ds a
    refine ⟨rfl, rfl, ?_, rfl⟩
    by_cases h : k.ty = "name-addr" <;> simp [Tok.route, h, pure, Except.pure]

/-! ## `AddrSpec`, `Domain`, `DomainLiteral` -/

/-- `get_addr_spec(v)[0]`: `(addr_spec, local_part, domain, value)`. -/
def asViewOf (v : String) : Option (Option Str × Option Str × Option Str × Str) :=
  match getAddrSpec cfgCaught 100 (S v) with
  | .ok (t, _) => (do pure (← t.addrSpec, ← t.localPart, ← t.domain, ← t.value) : EPy _).toOption
  | .error _ => none

/-- `AddrSpec.local_part` (:546-547), `AddrSpec.domain` (:550-553), `AddrSpec.value`
(:556-559), `AddrSpec.addr_spec` (:562-570), `Domain.domain` (:522-523), `DomainLiteral.domain`
(:669-670) and `DomainLiteral.ip` (:673-676), for every element list: an addr-spec's local part is
its first element's (IndexError when empty); its domain `None` with fewer than three elements and
otherwise the last element's; its value the first element's value, or with three elements or
more `self[0].value.rstrip() + self[1].value + self[2].value.lstrip()` (with any fuel);
`addr_spec` is `TypeError` for a `None` local part, else the local part, put through
`quote_string` iff it holds a `DOT_ATOM_ENDS` character, followed by '@' and the domain unless
that is `None`; a domain's and a domain literal's `domain` is their `TokenList.value` without its
whitespace, so it never holds whitespace; `ip` the value of the first 'ptext' element, `None`
without one. On 3.15.2 `get_addr_spec` of '"a b"@x' gives ('"a b"@x', 'a b', 'x', '"a b"@x'),
of '"a.b"@x' ('a.b@x', 'a.b', 'x', '"a.b"@x'), of 'a' ('a', 'a', None, 'a'), of 'a (c) @ (d) b'
('a@b', 'a', 'b', 'a@b'); `get_domain(' a . b (c)')` has the domain 'a.b';
`get_domain_literal('[ 1.2.3.4 ]')` the domain '[1.2.3.4]' and the ip '1.2.3.4'. -/
def AddrSpecPartsSpec : Prop :=
  (∀ (ty : String) (ks : List Tok) (ds : List Defect) (a : List (String × AV)),
    (Tok.node .addrSpec ty ks ds a).localPart = (match ks with | k :: _ => k.localPart | [] => throw listIndexError) ∧
    (Tok.node .addrSpec ty ks ds a).domain =
      (if ks.length < 3 then pure none else match ks.getLast? with | some k => k.domain | none => throw listIndexError)) ∧
  (∀ (n : Nat) (ty : String) (k0 k1 k2 : Tok) (ks : List Tok) (ds : List Defect) (a : List (String × AV)),
    valueF (n + 1) (.node .addrSpec ty (k0 :: k1 :: k2 :: ks) ds a) =
      (do let x ← valueF n k0; let y ← valueF n k1; let z ← valueF n k2; pure (rstrip x ++ y ++ lstrip z))) ∧
  (∀ (t : Tok), (∃ ty ks ds a, t = .node .addrSpec ty ks ds a) →
    (t.localPart = .ok none → t.addrSpec = .error (typeErr "'NoneType' object is not iterable")) ∧
    (∀ s d, t.localPart = .ok (some s) → t.domain = .ok d →
      t.addrSpec = .ok (some ((if s.any isDotAtomEnd then quoteString s else s) ++
        (match d with | some d => [64] ++ d | none => []))))) ∧
  (∀ (c : LC) (ty : String) (ks : List Tok) (ds : List Defect) (a : List (String × AV)),
    (c = .domain ∨ c = .domainLiteral) →
    (Tok.node c ty ks ds a).domain = (some ∘ joinSplit) <$> valuesJoin ks ∧
    ∀ d, (Tok.node c ty ks ds a).domain = .ok (some d) → ∀ x ∈ d, isSpace x = false) ∧
  (∀ ks : List Tok, domainIp ks = match ks.find? (·.ty == "ptext") with | some x => some <$> x.value | none => pure none) ∧
  asViewOf "\"a b\"@x" = some (some (S "\"a b\"@x"), some (S "a b"), some (S "x"), S "\"a b\"@x") ∧
  asViewOf "\"a.b\"@x" = some (some (S "a.b@x"), some (S "a.b"), some (S "x"), S "\"a.b\"@x") ∧
  asViewOf "a" = some (some (S "a"), some (S "a"), none, S "a") ∧
  asViewOf "a (c) @ (d) b" = some (some (S "a@b"), some (S "a"), some (S "b"), S "a@b") ∧
  (match getDomain cfgCaught 100 (S " a . b (c)") with
    | .ok (t, _) => t.domain.toOption | .error _ => none) = some (some (S "a.b")) ∧
  (match getDomainLiteral 100 (S "[ 1.2.3.4 ]") with
    | .ok (t, _) => (do pure (← t.domain, ← domainIp t.kids) : EPy _).toOption | .error _ => none) =
    some (some (S "[1.2.3.4]"), some (S "1.2.3.4"))

theorem joinSplit_noSpace (s : Str) : ∀ x ∈ joinSplit s, isSpace x = false := by
  intro x hx
  simp [joinSplit] at hx
  simpa using hx.2

theorem addrSpecPartsSpec_proven : AddrSpecPartsSpec := by
  refine ⟨?_, fun _ _ _ _ _ _ _ _ => rfl, ?_, ?_, ?_, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩
  · intro ty ks ds a
    refine ⟨?_, ?_⟩
    · match ks with
      | [] => rfl
      | _ :: _ => rfl
    · by_cases h : ks.length < 3
      · simp [Tok.domain, h]
      · simp [Tok.domain, h, dLast_eq]
  · rintro t ⟨ty, ks, ds, a, rfl⟩
    refine ⟨fun h => ?_, fun s d h1 h2 => ?_⟩
    · simp only [Tok.addrSpec, addrSpecAS]
      rw [h]; rfl
    · simp only [Tok.addrSpec, addrSpecAS]
      rw [h1]
      simp only [bind, Except.bind]
      rw [h2]
      cases d <;> simp [Functor.map, Except.map, pure, Except.pure]
  · intro c ty ks ds a hc
    have heq : (Tok.node c ty ks ds a).domain = (some ∘ joinSplit) <$> valuesJoin ks := by
      rcases hc with rfl | rfl <;> rfl
    refine ⟨heq, fun d hd x hx => ?_⟩
    rw [heq] at hd
    cases hv : valuesJoin ks with
    | error e => rw [hv] at hd; cases hd
    | ok v =>
      rw [hv] at hd
      simp [Functor.map, Except.map] at hd
      subst hd
      exact joinSplit_noSpace v x hx
  · intro ks; rfl

/-! ## Round trip of `addr_spec` -/

def asFuel (v : Str) : Nat := 8 * v.length + 64

/-- Whether `get_addr_spec(v)` round-trips: when it parses `v` without defects and has an
`addr_spec`, `get_addr_spec(addr_spec)` parses it whole, without defects, to the same local part
and domain. -/
def roundTrips (v : Str) : Bool :=
  match getAddrSpec cfgCaught (asFuel v) v with
  | .ok (a, _) =>
    match a.addrSpec with
    | .ok (some s) =>
      !a.allDefects.isEmpty ||
        match getAddrSpec cfgCaught (asFuel s) s with
        | .ok (b, r) => r.isEmpty && b.localPart.toOption == a.localPart.toOption &&
            b.domain.toOption == a.domain.toOption && b.allDefects.isEmpty
        | .error _ => false
    | _ => true
  | .error _ => true

/-- `AddrSpec.addr_spec` (:562-570) promises what `headerregistry.Address.addr_spec` is documented
to give ("The username@domain portion of the address, correctly quoted for use as a bare address
specification", Doc/library/email.headerregistry.rst; the parser's `Mailbox.addr_spec` is what
`headerregistry` hands on): for every value without encoded words (`_ew.decode` is never reached
or fails) whose addr-spec `get_addr_spec` parses without defects, `get_addr_spec(addr_spec)`
parses all of it, without defects, to the same local part and domain. -/
def AddrSpecRoundTrip : Prop := ∀ v : Str, roundTrips v = true

/-- '""@x': the empty quoted local part is written bare, '@x', which `get_addr_spec` rejects. -/
theorem addrSpec_empty_lp : roundTrips (S "\"\"@x") = false := by decide +kernel
/-- '"."@x': the local part '.' holds no `DOT_ATOM_ENDS` character, so it is written bare, '.@x',
which parses with three defects ('local-part is not dot-atom...', leading and trailing '.'). -/
theorem addrSpec_dot_lp : roundTrips (S "\".\"@x") = false := by decide +kernel
/-- '"a..b"@x' gives 'a..b@x' (repeated '.'). -/
theorem addrSpec_dots_lp : roundTrips (S "\"a..b\"@x") = false := by decide +kernel

theorem addrSpecRoundTrip_refuted : ¬ AddrSpecRoundTrip := fun h => by
  have := h (S "\"\"@x"); rw [addrSpec_empty_lp] at this; exact Bool.false_ne_true this

/-! ## `LocalPart.local_part` -/

theorem lpLoop_cfws : ∀ (pre rest res : List Tok) (last : Tok) (b : Bool), (∀ x ∈ pre, x.ty = "cfws") →
    lpLoop (pre ++ rest) res last b = lpLoop rest res last b
  | [], _, _, _, _, _ => rfl
  | x :: pre, rest, res, last, b, h => by
    have hx : (x.ty == "cfws") = true := by simpa using h x (by simp)
    simp only [List.cons_append, lpLoop, hx, ↓reduceIte]
    exact lpLoop_cfws pre rest res last b (fun y hy => h y (by simp [hy]))

/-- The word step of `LocalPart.local_part`'s loop: after the leading `DOT`, a token list that
is not CFWS and does not start with CFWS is appended unchanged. -/
theorem lpLoop_word (wc : LC) (wty : String) (wks : List Tok) (wds : List Defect)
    (wa : List (String × AV)) (rest : List Tok) (hc : wty ≠ "cfws")
    (hh : (wks.head?.map Tok.ty) ≠ some "cfws") :
    lpLoop (Tok.node wc wty wks wds wa :: rest) [DOT] DOT false =
      lpLoop rest [DOT, Tok.node wc wty wks wds wa] (Tok.node wc wty wks wds wa) true := by
  have hc' : (wty == "cfws") = false := by simpa using hc
  cases wks with
  | nil => simp [lpLoop, Tok.ty, hc', tokTruthy, Tok.isList, pure, Except.pure, bind, Except.bind]
  | cons k ks =>
    have hk : (k.ty == "cfws") = false := by simpa using hh
    have hty : (Tok.node wc wty (k :: ks) wds wa).ty = wty := rfl
    have hdt : DOT.ty = "dot" := rfl
    simp [lpLoop, hty, hdt, hc', tokTruthy, Tok.isList, Tok.kids, hk, pure, Except.pure, bind, Except.bind]

/-- The closing step: the trailing `DOT` after a token list `w` not ending in CFWS. -/
theorem lpLoop_close (wc : LC) (wty : String) (wks : List Tok) (wds : List Defect)
    (wa : List (String × AV)) (hl : (wks.getLast?.map Tok.ty) ≠ some "cfws") :
    lpLoop [DOT] [DOT, Tok.node wc wty wks wds wa] (Tok.node wc wty wks wds wa) true =
      pure [DOT, Tok.node wc wty wks wds wa, DOT] := by
  cases h : wks.getLast? with
  | none =>
    have : wks = [] := by simpa using h
    subst this
    simp [lpLoop, DOT, VT, Tok.ty, tokTruthy, Tok.isList, pure, Except.pure, bind, Except.bind]
  | some l =>
    have hne : wks ≠ [] := by intro e; subst e; simp at h
    have hlt : (l.ty == "cfws") = false := by simpa [h] using hl
    have ht : wks.isEmpty = false := by simpa using hne
    have hdt : DOT.ty = "dot" := rfl
    have hdl : DOT.isList = false := rfl
    simp [lpLoop, hdt, hdl, tokTruthy, lastElemTy, h, hlt, ht, pure, Except.pure,
      bind, Except.bind]

/-- `get_local_part(v)[0].local_part`. -/
def lpOf (v : String) : Option Str :=
  match getLocalPart cfgCaught 100 (S v) with
  | .ok (t, _) => (localPartLP t.kids).toOption
  | .error _ => none

/-- `LocalPart.local_part`, :640-660 ("Strip whitespace from front, back, and around dots"). For
every local part whose first element is a token list holding, apart from CFWS anywhere, one token
list `w` (not CFWS, not a dot) that neither starts nor ends with CFWS (what `get_dot_atom` and
`get_quoted_string` give: `dot-atom = [CFWS] dot-atom-text [CFWS]`, `quoted-string = [CFWS]
bare-quoted-string [CFWS]`), the local part is `w`'s value: the CFWS is dropped and a quoted
string gives its unquoted content. An empty local part raises IndexError, a terminal first
element `TypeError` (`str + list`). On 3.15.2 (obsolete local parts, whose words carry their own
CFWS): `get_local_part(' a (c) . (d) b (e) ')` has the local part 'a.b' (value ' a . b '),
'"a b"' 'a b', 'x y' 'x y' (no dot: the CFWS between the words stays, as one space), 'a\\b.c'
'a\\b.c', '"a\\"b"' 'a"b'. -/
def LocalPartSpec : Prop :=
  (∀ (c : LC) (ty : String) (pre post : List Tok) (w : Tok) (ds : List Defect) (a : List (String × AV))
      (rest : List Tok), (∀ x ∈ pre ++ post, x.ty = "cfws") → w.isList = true → w.ty ≠ "cfws" → w.ty ≠ "dot" →
    (w.kids.head?.map Tok.ty) ≠ some "cfws" → (w.kids.getLast?.map Tok.ty) ≠ some "cfws" →
    localPartLP (.node c ty (pre ++ w :: post) ds a :: rest) = valuesJoin [w]) ∧
  localPartLP [] = .error listIndexError ∧
  (∀ (c : TC) (s : Str) (ty : String) (ds : List Defect) (rest : List Tok),
    localPartLP (.term c s ty ds :: rest) = .error (typeErr "can only concatenate str (not \"list\") to str")) ∧
  lpOf " a (c) . (d) b (e) " = some (S "a.b") ∧
  lpOf "\"a b\"" = some (S "a b") ∧
  lpOf "x y" = some (S "x y") ∧
  lpOf "a\\b.c" = some (S "a\\b.c") ∧
  lpOf "\"a\\\"b\"" = some (S "a\"b")

theorem localPartSpec_proven : LocalPartSpec := by
  refine ⟨?_, rfl, fun _ _ _ _ _ => rfl, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩
  intro c ty pre post w ds a rest hcf hl hc hd hh hlast
  obtain ⟨wc, wty, wks, wds, wa, rfl⟩ : ∃ wc wty wks wds wa, w = .node wc wty wks wds wa := by
    cases w with
    | term => simp [Tok.isList] at hl
    | node wc wty wks wds wa => exact ⟨wc, wty, wks, wds, wa, rfl⟩
  have hpre : ∀ x ∈ pre, x.ty = "cfws" := fun x hx => hcf x (by simp [hx])
  have hpost : ∀ x ∈ post, x.ty = "cfws" := fun x hx => hcf x (by simp [hx])
  have e1 : pre ++ Tok.node wc wty wks wds wa :: post ++ [DOT] =
      pre ++ (Tok.node wc wty wks wds wa :: (post ++ [DOT])) := by simp
  show (do let res ← lpLoop (pre ++ Tok.node wc wty wks wds wa :: post ++ [DOT]) [DOT] DOT false
           valuesJoin (res.drop 1).dropLast) = _
  rw [e1, lpLoop_cfws pre _ _ _ _ hpre, lpLoop_word wc wty wks wds wa _ hc hh,
    lpLoop_cfws post _ _ _ _ hpost, lpLoop_close wc wty wks wds wa hlast]
  rfl

/-! ## `Parameter.section_number` -/

/-- `section_number` of `get_parameter(v)[0]`. -/
def secOf (v : String) : Option (Option AV) :=
  match getParameter cfgCaught 100 (S v) with
  | .ok (p, _) => (sectionNumberE p).toOption
  | .error _ => none

/-- `Parameter.section_number`, :694-697 ("the second token is always the section if there is
one"): for every parameter, 0 when it is not sectioned, whatever its elements; when it is,
IndexError with fewer than two elements, the instance attribute `number` of the second element
when set (and then the `section_number` that `MimeParameters.params` reads, `sectionNumber`),
`None` for a `Section` without one, `AttributeError` for another class. On 3.15.2
`get_parameter('a*2=x')[0].section_number` is 2 and of 'a=x' and 'a*0*=x' 0. -/
def SectionNumberSpec : Prop :=
  (∀ p : Tok, (p.getAttr "sectioned" = none ∨ p.getAttr "sectioned" = some (.b false)) →
    sectionNumberE p = .ok (some (.n 0))) ∧
  (∀ (c : LC) (ty : String) (ks : List Tok) (ds : List Defect) (a : List (String × AV)),
    let p := Tok.node c ty ks ds a
    p.getAttr "sectioned" = some (.b true) →
    (ks.length < 2 → sectionNumberE p = .error listIndexError) ∧
    (∀ k0 k rest m, ks = k0 :: k :: rest → k.getAttr "number" = some (.n m) →
      sectionNumberE p = .ok (some (.n m)) ∧ sectionNumber p = m) ∧
    (∀ k0 sty sks sds rest, ks = k0 :: .node .section sty sks sds [] :: rest → sectionNumberE p = .ok none)) ∧
  secOf "a*2=x" = some (some (.n 2)) ∧ secOf "a=x" = some (some (.n 0)) ∧ secOf "a*0*=x" = some (some (.n 0))

theorem secE_sectioned (p : Tok) (h : p.getAttr "sectioned" = some (.b true)) :
    sectionNumberE p = (match p.kids with
      | _ :: k :: _ =>
        match k.getAttr "number" with
        | some v => pure (some v)
        | none =>
          match k with
          | .node .section .. => pure none
          | t => throw (attrErr t.clsName "number")
      | _ => throw listIndexError) := by
  unfold sectionNumberE; rw [h]; rfl

theorem sectionNumberSpec_proven : SectionNumberSpec := by
  refine ⟨?_, ?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · intro p h
    rcases h with h | h <;> simp [sectionNumberE, h, pure, Except.pure]
  · intro c ty ks ds a
    dsimp only
    intro h
    refine ⟨fun hl => ?_, fun k0 k rest m hk hm => ?_, fun k0 sty sks sds rest hk => ?_⟩
    · rw [secE_sectioned _ h]
      match ks, hl with
      | [], _ => rfl
      | [_], _ => rfl
    · subst hk
      refine ⟨?_, ?_⟩
      · rw [secE_sectioned _ h]
        simp only [Tok.kids, hm]
        rfl
      · unfold sectionNumber
        rw [h]
        show (match k.getAttr "number" with | some (.n k) => k | _ => 0) = m
        rw [hm]
    · subst hk
      rw [secE_sectioned _ h]
      rfl

/-! ## Message ids -/

/-- `MsgID.fold`, :878-880 ("message-id tokens may not be folded"), inherited by `MessageID` and
`InvalidMessageID`: for every msg-id and every `policy.linesep`, `str()` and the line separator,
whatever its length (`TokenList.fold` would refold); and `MessageIDList.message_ids` (:894-895),
the 'msg-id' elements in order. On 3.15.2 `parse_message_id('<a@b> (' + 'x '*50 + ')')` folds,
under `policy.default`, to the 108-character `str()` and '\n' on one line (where
`TokenList.fold` breaks it after 78 characters), and
`parse_message_ids('<a@b> junk <c@d>').message_ids` is the one msg-id '<a@b> ' (the rest is an
invalid-message-id). -/
def MsgIdSpec : Prop :=
  (∀ (c : LC) (ty : String) (ks : List Tok) (ds : List Defect) (a : List (String × AV)) (sep : Str),
    (c = .msgId ∨ c = .messageId ∨ c = .invalidMessageId) →
    msgIdFold sep (.node c ty ks ds a) = strs ks ++ sep) ∧
  (∀ ks : List Tok, ∀ k, k ∈ messageIdsOf ks ↔ k ∈ ks ∧ k.ty = "msg-id") ∧
  (match parseMessageId cfgCaught 400 (S ("<a@b> (" ++ String.join (List.replicate 50 "x ") ++ ")")) with
    | .ok t => some (msgIdFold [10] t) | .error _ => none) =
    some (S ("<a@b> (" ++ String.join (List.replicate 50 "x ") ++ ")\n")) ∧
  (match parseMessageIds cfgCaught 200 (S "<a@b> junk <c@d>") with
    | .ok t => some ((messageIdsOf t.kids).map Tok.str) | .error _ => none) = some [S "<a@b> "]

theorem msgIdSpec_proven : MsgIdSpec := by
  refine ⟨?_, fun ks k => by simp [messageIdsOf], by decide +kernel, by decide +kernel⟩
  intro c ty ks ds a sep hc
  rcases hc with rfl | rfl | rfl <;> rfl

/-! ## `get_obs_local_part` -/

/-- An obs-local-part under construction: an `ObsLocalPart` of type 'obs-local-part' with no
instance attributes. -/
def IsOlp (o : Tok) : Prop := ∃ ks ds, o = .node .obsLocalPart "obs-local-part" ks ds []

theorem isOlp_push {o : Tok} (h : IsOlp o) (t : Tok) : IsOlp (o.push t) := by
  obtain ⟨ks, ds, rfl⟩ := h; exact ⟨_, _, rfl⟩

theorem isOlp_addDefect {o : Tok} (h : IsOlp o) (d : Defect) : IsOlp (o.addDefect d) := by
  obtain ⟨ks, ds, rfl⟩ := h; exact ⟨_, _, rfl⟩

theorem isOlp_ite {o : Tok} (h : IsOlp o) (c : Prop) [Decidable c] (d : Defect) :
    IsOlp (if c then o.addDefect d else o) := by
  split
  · exact isOlp_addDefect h d
  · exact h

theorem isOlp_missing {o : Tok} (h : IsOlp o) :
    IsOlp (match o.kids.getLast? with
      | some l => if l.ty != "dot" then o.addDefect (invalidHeader (S "missing '.' between words")) else o
      | none => o) := by
  split
  · exact isOlp_ite h _ _
  · exact h

theorem obsLoop_shape (cfg : Cfg) : ∀ (n : Nat) (v : Str) (o : Tok) (b : Bool) (o' : Tok) (r : Str),
    IsOlp o → obsLocalLoop cfg n v o b = .ok (o', r) → IsOlp o'
  | 0, _, _, _, _, _, _, h => by simp [obsLocalLoop, throw, throwThe, MonadExceptOf.throw] at h
  | n + 1, [], o, b, o', r, ho, h => by
    simp only [obsLocalLoop, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1]; exact ho
  | n + 1, c :: rest, o, b, o', r, ho, h => by
    simp only [obsLocalLoop] at h
    by_cases h1 : (!(c == 92 || !isPhraseEnd c)) = true
    · simp only [h1, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      rw [← h.1]; exact ho
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h2 : (c == 46) = true
      · simp only [h2, ↓reduceIte] at h
        exact obsLoop_shape cfg n _ _ _ o' r (isOlp_push (isOlp_ite ho _ _) _) h
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
        by_cases h3 : (c == 92) = true
        · simp only [h3, ↓reduceIte] at h
          exact obsLoop_shape cfg n _ _ _ o' r (isOlp_addDefect (isOlp_push ho _) _) h
        · simp only [h3, Bool.false_eq_true, ↓reduceIte] at h
          cases hw : getWord cfg n (c :: rest) with
          | ok p =>
            obtain ⟨tok, v⟩ := p
            simp only [hw] at h
            exact obsLoop_shape cfg n _ _ _ o' r (isOlp_push (isOlp_missing ho) _) h
          | error e =>
            simp only [hw] at h
            by_cases h4 : (e.isHpe && isCfwsLeader c) = true
            · simp only [h4, ↓reduceIte] at h
              cases hc : getCfws n (c :: rest) with
              | error e' => rw [hc] at h; exact absurd h (by simp [bind, Except.bind])
              | ok p =>
                obtain ⟨tok, v⟩ := p
                rw [hc] at h
                exact obsLoop_shape cfg n v _ b o' r (isOlp_push (isOlp_missing ho) tok) h
            · simp only [h4, Bool.false_eq_true, ↓reduceIte] at h
              exact absurd h (by simp [throw, throwThe, MonadExceptOf.throw])

theorem olp_final (ks : List Tok) (o : Tok) (h : ∃ ds, o = .node .obsLocalPart "obs-local-part" ks ds [])
    (hne : ks ≠ []) : ∃ ty ks' ds', (if o.ds.isEmpty then o else o.setTy "invalid-obs-local-part") =
      .node .obsLocalPart ty ks' ds' [] ∧ ks' ≠ [] ∧
      ty = (if ds'.isEmpty then "obs-local-part" else "invalid-obs-local-part") := by
  obtain ⟨ds, rfl⟩ := h
  cases hd : ds.isEmpty
  · exact ⟨"invalid-obs-local-part", ks, ds, by simp [Tok.ds, hd, Tok.setTy], hne, by simp [hd]⟩
  · exact ⟨"obs-local-part", ks, ds, by simp [Tok.ds, hd], hne, by simp [hd]⟩

theorem olpK_ite {ks : List Tok} {o : Tok} (h : ∃ ds, o = .node .obsLocalPart "obs-local-part" ks ds [])
    (c : Prop) [Decidable c] (d : Defect) :
    ∃ ds, (if c then o.addDefect d else o) = .node .obsLocalPart "obs-local-part" ks ds [] := by
  obtain ⟨ds, rfl⟩ := h
  split
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

def olpOf (v : String) : Option (String × List Str) :=
  match getObsLocalPart cfgCaught 100 (S v) with
  | .ok (o, _) => some (o.ty, o.ds.map (·.msg))
  | .error _ => none

/-- `get_obs_local_part`, :1529-1579 (`obs-local-part = word *("." word)`). For every
`_ew.decode` and value: what it returns is a non-empty `ObsLocalPart` whose type is
'obs-local-part' when it has no defects and 'invalid-obs-local-part' when it has some (:1577-1578);
when the loop takes nothing it raises "expected obs-local-part but found '<rest>'"
(:1562-1564). The defects of the loop (:1534-1561) and of the edges (:1565-1576) are pinned by the
runs on 3.15.2: 'a.b' none; 'a..b' and 'a. .b' "invalid repeated '.'" (CFWS between the dots does
not reset it); '.a' and ' .a' "Invalid leading '.' in local part"; 'a.' "Invalid trailing '.' in
local part"; 'a b' "missing '.' between words"; '\\a' "'\\' character outside of
quoted-string/ccontent" then "missing '.' between words"; each consumes all of its value. -/
def ObsLocalPartSpec : Prop :=
  (∀ (cfg : Cfg) (n : Nat) (v : Str) (o : Tok) (r : Str), getObsLocalPart cfg n v = .ok (o, r) →
    (∃ ty ks ds, o = .node .obsLocalPart ty ks ds [] ∧ ks ≠ [] ∧
      (ty = (if ds.isEmpty then "obs-local-part" else "invalid-obs-local-part")))) ∧
  (∀ (cfg : Cfg) (n : Nat) (v : Str) (ds : List Defect) (r : Str),
    obsLocalLoop cfg n v (mkL .obsLocalPart) false = .ok (.node .obsLocalPart "obs-local-part" [] ds [], r) →
    getObsLocalPart cfg n v = .error (.hpe (S "expected obs-local-part but found '" ++ r ++ S "'"))) ∧
  olpOf "a.b" = some ("obs-local-part", []) ∧
  olpOf "a..b" = some ("invalid-obs-local-part", [S "invalid repeated '.'"]) ∧
  olpOf "a. .b" = some ("invalid-obs-local-part", [S "invalid repeated '.'"]) ∧
  olpOf ".a" = some ("invalid-obs-local-part", [S "Invalid leading '.' in local part"]) ∧
  olpOf " .a" = some ("invalid-obs-local-part", [S "Invalid leading '.' in local part"]) ∧
  olpOf "a." = some ("invalid-obs-local-part", [S "Invalid trailing '.' in local part"]) ∧
  olpOf "a b" = some ("invalid-obs-local-part", [S "missing '.' between words"]) ∧
  olpOf "\\a" = some ("invalid-obs-local-part",
    [S "'\\' character outside of quoted-string/ccontent", S "missing '.' between words"])

theorem obsLocalPartSpec_proven : ObsLocalPartSpec := by
  refine ⟨?_, ?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · intro cfg n v o r h
    unfold getObsLocalPart at h
    cases hl : obsLocalLoop cfg n v (mkL .obsLocalPart) false with
    | error e => rw [hl] at h; exact absurd h (by simp [bind, Except.bind])
    | ok p =>
      obtain ⟨o0, r0⟩ := p
      obtain ⟨ks, ds, rfl⟩ := obsLoop_shape cfg n v _ false o0 r0 ⟨[], [], rfl⟩ hl
      rw [hl] at h
      simp only [bind, Except.bind, Tok.kids] at h
      by_cases hk : ks.isEmpty = true
      · simp only [hk, ↓reduceIte] at h
        exact absurd h (by simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind])
      · have hne : ks ≠ [] := by simpa using hk
        simp only [hk, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq,
          Prod.mk.injEq] at h
        obtain ⟨h1, -⟩ := h
        rw [← h1]
        exact olp_final ks _ (olpK_ite (olpK_ite ⟨ds, rfl⟩ _ _) _ _) hne
  · intro cfg n v ds r h
    unfold getObsLocalPart
    rw [h]
    rfl

end PyLean.TextLibs.Email
