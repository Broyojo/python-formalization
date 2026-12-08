import PyLean.TextLibs.EmailAccess

/-!
Properties of the generic token methods of `Lib/email/_header_value_parser.py` (CPython 3.15.2):
`Terminal` construction and copying, `startswith_fws` of terminals, `all_defects`,
`contains_token_type`, `comments`, `QuotedString.content`/`quoted_value`, the whitespace
`value`s, `repr`, `_pp`, `ppstr` and `pprint`. Runs are checked against 3.15.2.
-/

namespace PyLean.TextLibs.Email

open PyLean.UnicodeObj

/-! ## Terminals: construction and copying -/

/-- `Terminal.__new__` (:911-915) and `Terminal.__getnewargs__` (:947-948): for every terminal
class, text and type, a new terminal is that text and type with no defects; for every
terminal of class `WhiteSpaceTerminal` or `ValueTerminal` (any text, type, defects),
`copy.copy` / pickling gives back the same class, text, type and defects (`__getnewargs__`
must give `__new__` both of its arguments, in order); for an `EWWhiteSpaceTerminal`, whose
`__str__` is `''` (:977-978), the copy keeps the class, type and defects but its text is `''`
(on 3.15.2 the ' ' between two encoded words copies to '', and `ew == copy.copy(ew)` is
False). -/
def TerminalCopySpec : Prop :=
  (∀ (c : TC) (s : Str) (ty : String),
    termNew c s ty = .term c s ty [] ∧ (termNew c s ty).allDefects = []) ∧
  (∀ (c : TC) (s : Str) (ty : String) (ds : List Defect), c ≠ .ewws →
    termCopy (.term c s ty ds) = some (.term c s ty ds)) ∧
  (∀ (s : Str) (ty : String) (ds : List Defect),
    termCopy (.term .ewws s ty ds) = some (.term .ewws [] ty ds))

theorem terminalCopySpec_proven : TerminalCopySpec := by
  refine ⟨fun c s ty => ⟨rfl, rfl⟩, ?_, ?_⟩
  · intro c s ty ds hc
    cases c <;> first | exact absurd rfl hc | rfl
  · intro s ty ds; rfl

/-- `WhiteSpaceTerminal.startswith_fws` (:957-958, also `EWWhiteSpaceTerminal`) and
`ValueTerminal.startswith_fws` (:967-968), for every text, type and defects: a
`ValueTerminal` answers False, even for ' '; a whitespace terminal with an empty text answers
itself (the empty `str`, not False), and otherwise whether its first character is a space or a
tab, reading its text even when `__str__` hides it (`EWWhiteSpaceTerminal`); and the truth value
is what the folder's `Tok.startsFws` (EmailFold.lean, :2888 and :3016) uses. On 3.15.2
`WhiteSpaceTerminal('', 'fws').startswith_fws()` is `WhiteSpaceTerminal('')`,
`ValueTerminal(' ', 'x').startswith_fws()` is False and `WhiteSpaceTerminal('\t', 'fws')`'s is
True. -/
def TerminalStartsFwsSpec : Prop :=
  (∀ (s : Str) (ty : String) (ds : List Defect), termStartsFws (.term .val s ty ds) = some (.inr false)) ∧
  (∀ (c : TC) (ty : String) (ds : List Defect), c ≠ .val →
    termStartsFws (.term c [] ty ds) = some (.inl (.term c [] ty ds))) ∧
  (∀ (c : TC) (x : Nat) (s : Str) (ty : String) (ds : List Defect), c ≠ .val →
    termStartsFws (.term c (x :: s) ty ds) = some (.inr (x == 32 || x == 9))) ∧
  (∀ (c : TC) (s : Str) (ty : String) (ds : List Defect) (r : Sum Tok Bool),
    termStartsFws (.term c s ty ds) = some r → (Tok.term c s ty ds).startsFws = pure (fwsTruthy r))

theorem terminalStartsFwsSpec_proven : TerminalStartsFwsSpec := by
  refine ⟨fun _ _ _ => rfl, ?_, ?_, ?_⟩
  · intro c ty ds hc; cases c <;> first | exact absurd rfl hc | rfl
  · intro c x s ty ds hc; cases c <;> first | exact absurd rfl hc | rfl
  · intro c s ty ds r h
    cases c <;> cases s <;> simp [termStartsFws] at h <;> subst h <;> rfl

/-! ## `all_defects` and `TokenList.__init__` -/

mutual
theorem allDefects_sub : ∀ t : Tok, t.allDefects = t.sub.flatMap Tok.ds
  | .term .. => by simp [Tok.allDefects, Tok.sub, Tok.ds]
  | .node _ _ ks _ _ => by simp [Tok.allDefects, Tok.sub, Tok.ds, allDefectsL_sub ks]
theorem allDefectsL_sub : ∀ ks : List Tok, allDefectsL ks = (subL ks).flatMap Tok.ds
  | [] => by simp [allDefectsL, subL]
  | k :: ks => by simp [allDefectsL, subL, allDefects_sub k, allDefectsL_sub ks]
end

/-- `get_address_list(v)[0].all_defects`. -/
def allDefectsOf (v : String) : Option (List Defect) :=
  match getAddressList cfgCaught 400 (S v) with
  | .ok (t, _) => some t.allDefects
  | .error _ => none

/-- `TokenList.all_defects` (:154-155) and `Terminal.all_defects` (:924-925): for every tree,
the defects of every token in it, each token's own list in order, the tokens in preorder (the
tree first, then each element's tree); `TokenList.__init__` (:138-140, `mkL`) gives every new
token list of every class an empty `defects` list of its own, so `TokenList(x[1:])` (as
`DisplayName.display_name` and `LocalPart.local_part` build) keeps the elements' defects and
none of `x`'s. On 3.15.2 `get_address_list('x y')[0].all_defects` is
[InvalidHeaderDefect('addr-spec local part with no domain'), InvalidHeaderDefect('local-part is
not dot-atom, quoted-string, or obs-local-part'), InvalidHeaderDefect("missing '.' between
words")] (addr-spec, then its local part, then the obs-local-part inside it). -/
def AllDefectsSpec : Prop :=
  (∀ t : Tok, t.allDefects = t.sub.flatMap Tok.ds) ∧
  (∀ (c : LC) (xs : List Tok), (mkL c xs).ds = [] ∧ (mkL c xs).kids = xs ∧
    (mkL c xs).allDefects = (subL xs).flatMap Tok.ds) ∧
  allDefectsOf "x y" = some [invalidHeader (S "addr-spec local part with no domain"),
    invalidHeader (S "local-part is not dot-atom, quoted-string, or obs-local-part"),
    invalidHeader (S "missing '.' between words")]

theorem allDefectsSpec_proven : AllDefectsSpec := by
  refine ⟨allDefects_sub, fun c xs => ⟨rfl, rfl, ?_⟩, by decide +kernel⟩
  simp [mkL, Tok.allDefects, allDefectsL_sub]

/-! ## `contains_token_type` -/

mutual
theorem containsTy_sub (tys : List String) : ∀ t : Tok, t.containsTy tys = t.sub.any (tyIn tys)
  | .term .. => by simp [Tok.containsTy, Tok.sub]
  | .node c ty ks ds a => by
    have ih := containsL_sub tys ks
    cases h : tyIn tys (.node c ty ks ds a) <;> simp [Tok.containsTy, Tok.sub, h, ih]
theorem containsL_sub (tys : List String) : ∀ ks : List Tok, containsL tys ks = (subL ks).any (tyIn tys)
  | [] => by simp [containsL, subL]
  | k :: ks => by
    have ih1 := containsTy_sub tys k
    have ih2 := containsL_sub tys ks
    cases h : k.containsTy tys <;> simp [containsL, subL, h, ← ih1, ih2]
end

mutual
theorem containsTy_hasTy (ty : String) (hn : ty ≠ "None") : ∀ t : Tok, t.containsTy [ty] = t.hasTy ty
  | .term _ _ ty' _ => by
    simp only [Tok.containsTy, tyIn, Tok.hasTy, List.contains_cons, List.contains_nil, Bool.or_false]
    try exact Bool.beq_comm
  | .node c ty' ks ds a => by
    have ih := containsL_hasTyL ty hn ks
    simp only [Tok.containsTy, Tok.hasTy, tyIn, List.contains_cons, List.contains_nil, Bool.or_false, ih]
    by_cases h : ty' = ty
    · subst h; simp [hn]
    · have h1 : (ty' == ty) = false := by simpa using h
      have h2 : (ty == ty') = false := by simpa using Ne.symm h
      simp [h1, h2]
theorem containsL_hasTyL (ty : String) (hn : ty ≠ "None") : ∀ ks : List Tok, containsL [ty] ks = hasTyL ty ks
  | [] => rfl
  | k :: ks => by
    have ih1 := containsTy_hasTy ty hn k
    have ih2 := containsL_hasTyL ty hn ks
    cases h : k.hasTy ty <;> simp [containsL, hasTyL, ih1, ih2, h]
end

/-- `contains_token_type(*tys)` of a parse. -/
def containsOf (p : Str → EPy (Tok × Str)) (v : String) (tys : List String) : Option Bool :=
  match p (S v) with
  | .ok (t, _) => some (t.containsTy tys)
  | .error _ => none

/-- `TokenList.contains_token_type` (:169-175, new in 3.15) and
`Terminal.contains_token_type` (:944-945): for every tree and every list of type names, True
iff some token of the tree (itself included) has one of those types (a `TokenList` whose type
is `None` has none of them); for one type other than 'None' it is the folder's `Tok.hasTy`
(EmailFold.lean, `part.contains_token_type('vtext')` at :2930). On 3.15.2
`get_domain_literal('[1.2.3.4]')[0]` contains 'ptext', not 'atext', and contains one of
('domain-literal', 'x'); `get_address_list('a@b')[0]` contains 'mailbox' and not 'group'. -/
def ContainsTySpec : Prop :=
  (∀ (tys : List String) (t : Tok), t.containsTy tys = t.sub.any (tyIn tys)) ∧
  (∀ (ty : String) (t : Tok), ty ≠ "None" → t.containsTy [ty] = t.hasTy ty) ∧
  containsOf (fun v => getDomainLiteral 100 v) "[1.2.3.4]" ["ptext"] = some true ∧
  containsOf (fun v => getDomainLiteral 100 v) "[1.2.3.4]" ["atext"] = some false ∧
  containsOf (fun v => getDomainLiteral 100 v) "[1.2.3.4]" ["domain-literal", "x"] = some true ∧
  containsOf (getAddressList cfgCaught 100) "a@b" ["mailbox"] = some true ∧
  containsOf (getAddressList cfgCaught 100) "a@b" ["group"] = some false

theorem containsTySpec_proven : ContainsTySpec :=
  ⟨containsTy_sub, fun ty t h => containsTy_hasTy ty h t, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ## `comments` -/

mutual
/-- The contents of the outermost comments of a tree, in order (a comment's nested comments are
part of its content, not listed again). -/
def Tok.outer : Tok → List Str
  | .term .. => []
  | .node .comment _ ks _ _ => [strs ks]
  | .node _ _ ks _ _ => outerL ks
def outerL : List Tok → List Str
  | [] => []
  | k :: ks => k.outer ++ outerL ks
end

/-- An element of a `CFWSList` as `get_cfws` builds it (:1308-1323): a terminal (not of type
'comment') or a `Comment` of type 'comment'. -/
def cfwsKidOk : Tok → Bool
  | .term _ _ ty _ => ty != "comment"
  | .node .comment ty _ _ _ => ty == "comment"
  | _ => false

mutual
/-- Every `CFWSList` of the tree (outside comments) holds only what `get_cfws` puts there. -/
def Tok.wc : Tok → Bool
  | .term .. => true
  | .node .comment .. => true
  | .node .cfws _ ks _ _ => ks.all cfwsKidOk
  | .node _ _ ks _ _ => wcL ks
def wcL : List Tok → Bool
  | [] => true
  | k :: ks => k.wc && wcL ks
end

theorem wsComments_outer : ∀ ks : List Tok, ks.all cfwsKidOk = true →
    wsComments ks = .ok ((outerL ks).map some)
  | [], _ => rfl
  | k :: ks, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have ih := wsComments_outer ks h.2
    match k, h.1 with
    | .term _ _ ty _, hk =>
      have : (ty == "comment") = false := by simpa [cfwsKidOk] using hk
      simp [wsComments, Tok.ty, this, ih, outerL, Tok.outer]
    | .node .comment ty cks _ _, hk =>
      have : ty = "comment" := by simpa [cfwsKidOk] using hk
      subst this
      simp [wsComments, Tok.ty, ih, outerL, Tok.outer, contentOf, bind, Except.bind, pure, Except.pure]

mutual
theorem comments_outer : ∀ t : Tok, t.wc = true → t.comments = .ok (t.outer.map some)
  | .term .., _ => rfl
  | .node c ty ks ds a, h => by
    have ih := commentsL_outer ks
    cases c
    case comment => rfl
    case cfws => exact wsComments_outer ks (by simpa [Tok.wc] using h)
    all_goals
      simp only [Tok.wc] at h
      simp only [Tok.comments, Tok.outer]
      exact ih h
theorem commentsL_outer : ∀ ks : List Tok, wcL ks = true → commentsL ks = .ok ((outerL ks).map some)
  | [], _ => rfl
  | k :: ks, h => by
    simp only [wcL, Bool.and_eq_true] at h
    have h1 := comments_outer k h.1
    have h2 := commentsL_outer ks h.2
    simp [commentsL, outerL, h1, h2, bind, Except.bind, pure, Except.pure]
end

/-- `x.comments` of a parse. -/
def commentsOf (p : Str → EPy (Tok × Str)) (v : String) : Option (List (Option Str)) :=
  match p (S v) with
  | .ok (t, _) => t.comments.toOption
  | .error _ => none

/-- `TokenList.comments` (:163-167), `WhiteSpaceTokenList.comments` (:211-212),
`Comment.comments` (:308-309) and `Terminal.comments` (:941-942): for every tree whose CFWS
lists hold only what `get_cfws` puts in them (`Tok.wc`), `comments` is the content of each
outermost comment, in order (a nested comment is part of the content of the comment around it,
`Comment.content`, :303-305); and for every element list, a `CFWSList` reads `content` of its
'comment' elements only, a `Comment` answers its own content without looking inside, a terminal
none. On 3.15.2 `get_cfws(' (a(b)c) (d) x')[0].comments` is ['a(b)c', 'd'] and
`get_phrase('a (x) b (y)')[0].comments` is ['x', 'y']. -/
def CommentsSpec : Prop :=
  (∀ t : Tok, t.wc = true → t.comments = .ok (t.outer.map some)) ∧
  (∀ (ty : String) (ks : List Tok) (ds : List Defect) (a : List (String × AV)),
    (Tok.node .cfws ty ks ds a).comments = wsComments ks ∧
    (Tok.node .comment ty ks ds a).comments = .ok [some (strs ks)]) ∧
  (∀ (c : TC) (s : Str) (ty : String) (ds : List Defect), (Tok.term c s ty ds).comments = .ok []) ∧
  commentsOf (getCfws 100) " (a(b)c) (d) x" = some [some (S "a(b)c"), some (S "d")] ∧
  commentsOf (getPhrase cfgCaught 100) "a (x) b (y)" = some [some (S "x"), some (S "y")]

theorem commentsSpec_proven : CommentsSpec :=
  ⟨comments_outer, fun _ _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ _ => rfl, by decide +kernel, by decide +kernel⟩

/-! ## `QuotedString.content`, `quoted_value`; `LocalPart.value` -/

/-- An optional CFWS element. -/
def CfwsOpt (l : List Tok) : Prop :=
  l = [] ∨ ∃ (ks : List Tok) (ds : List Defect) (a : List (String × AV)), l = [.node .cfws "cfws" ks ds a]

def spOf (l : List Tok) : Str := if l.isEmpty then [] else [32]

theorem quotedValue_cfws {pre : List Tok} (h : CfwsOpt pre) (acc : Str) :
    pre.foldlM (fun acc x => do
      let a ← if x.ty == "bare-quoted-string" then pure x.str else x.value
      pure (acc ++ a)) acc = (.ok (acc ++ spOf pre) : EPy Str) := by
  rcases h with rfl | ⟨ks, ds, a, rfl⟩
  · simp [spOf, pure, Except.pure]
  · simp [spOf, Tok.ty, Tok.value, valueF, bind, Except.bind, pure, Except.pure]

/-- `get_quoted_string(v)[0]` and `get_local_part(v)[0]`. -/
def qsOf (v : String) : Option (Option (Option Str) × Option Str) :=
  match getQuotedString cfgCaught 100 (S v) with
  | .ok (t, _) => some ((contentOf t).toOption, (quotedValue t.kids).toOption)
  | .error _ => none

def lpValueOf (v : String) : Option Str :=
  match getLocalPart cfgCaught 100 (S v) with
  | .ok (t, _) => (localPartValue t.kids).toOption
  | .error _ => none

/-- `QuotedString.content` (:250-254), `QuotedString.quoted_value` (:257-264) and
`LocalPart.value` (:633-637). For every quoted string of the grammar's shape
(`quoted-string = [CFWS] DQUOTE *([FWS] qcontent) [FWS] DQUOTE [CFWS]`, docstring :1281-1283:
an optional `CFWSList`, a bare quoted string, an optional `CFWSList`), whatever the bare quoted
string holds: `content` is its text (`''.join(str(x) ...)`, the unquoted content) and
`quoted_value` is `quote_string` of that text with each CFWS as one space. Without a
'bare-quoted-string' element `content` is `None`; a class other than
`QuotedString`/`BareQuotedString` has no `content`. `LocalPart.value` is `self[0].quoted_value`
for a 'quoted-string' first element (`AttributeError` on a class without it), else
`self[0].value`. On 3.15.2: `get_quoted_string(' "a\\"b" (c)')[0]` has content 'a"b' and
quoted_value ' "a\\"b" '; `get_local_part('"a\\"b"')[0].value` is '"a\\"b"' and of
'"a b"' is '"a b"'. -/
def QuotedStringSpec : Prop :=
  (∀ (ty : String) (pre post bks : List Tok) (bds ds : List Defect) (ba a : List (String × AV)),
    CfwsOpt pre → CfwsOpt post →
    quotedValue (pre ++ .node .bareQuotedString "bare-quoted-string" bks bds ba :: post) =
      .ok (spOf pre ++ quoteString (strs bks) ++ spOf post) ∧
    contentOf (.node .quotedString ty (pre ++ .node .bareQuotedString "bare-quoted-string" bks bds ba :: post) ds a) =
      .ok (some (strs bks))) ∧
  (∀ (c : LC) (ty : String) (ks : List Tok) (ds : List Defect) (a : List (String × AV)),
    (c = .quotedString ∨ c = .bareQuotedString) → (∀ k ∈ ks, k.ty ≠ "bare-quoted-string") →
    contentOf (.node c ty ks ds a) = .ok none) ∧
  (∀ (ks : List Tok), (∀ k ∈ ks, k.ty ≠ "quoted-string") →
    ks ≠ [] → localPartValue ks = (ks.headD default).value) ∧
  localPartValue [] = .error listIndexError ∧
  qsOf " \"a\\\"b\" (c)" = some (some (some (S "a\"b")), some (S " \"a\\\"b\" ")) ∧
  lpValueOf "\"a\\\"b\"" = some (S "\"a\\\"b\"") ∧
  lpValueOf "\"a b\"" = some (S "\"a b\"")

theorem quotedStringSpec_proven : QuotedStringSpec := by
  refine ⟨?_, ?_, ?_, rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · intro ty pre post bks bds ds ba a hpre hpost
    constructor
    · unfold quotedValue
      rw [List.foldlM_append, quotedValue_cfws hpre]
      have hb : ((Tok.node .bareQuotedString "bare-quoted-string" bks bds ba).ty == "bare-quoted-string") = true :=
        rfl
      have hs : (Tok.node .bareQuotedString "bare-quoted-string" bks bds ba).str = quoteString (strs bks) := by
        simp [Tok.str]
      have := quotedValue_cfws hpost ([] ++ spOf pre ++ quoteString (strs bks))
      simp only [List.foldlM_cons, hb, ↓reduceIte, hs, bind, Except.bind, pure, Except.pure] at this ⊢
      rw [this]; simp
    · have hf : (pre ++ Tok.node .bareQuotedString "bare-quoted-string" bks bds ba :: post).find?
          (·.ty == "bare-quoted-string") = some (.node .bareQuotedString "bare-quoted-string" bks bds ba) := by
        rw [List.find?_append]
        have : pre.find? (·.ty == "bare-quoted-string") = none := by
          rcases hpre with rfl | ⟨ks, ds, a, rfl⟩ <;> rfl
        rw [this]; simp [Tok.ty]
      simp only [contentOf]
      rw [hf]
      rfl
  · intro c ty ks ds a hc hk
    have hf : ks.find? (·.ty == "bare-quoted-string") = none := by
      rw [List.find?_eq_none]; intro x hx; simpa using hk x hx
    rcases hc with rfl | rfl <;> simp [contentOf, hf, pure, Except.pure]
  · intro ks hk hne
    match ks, hne with
    | k :: ks, _ =>
      have : (k.ty == "quoted-string") = false := by simpa using hk k (by simp)
      simp [localPartValue, this]

/-! ## Whitespace values -/

/-- `WhiteSpaceTokenList.value` (:207-208, `CFWSList` and `Comment`) is ' ' whatever the
elements, and `EWWhiteSpaceTerminal.value` (:974-975) is '' whatever the text (as its `str()`,
:977-978), so a token list's value has one space per CFWS run and nothing between adjacent
encoded words (RFC 2047 section 6.2); a `WhiteSpaceTerminal` stays ' '. On 3.15.2
`get_phrase('a (x)  b')[0].value` is 'a b' and `TokenList([ValueTerminal('a', 'x'),
EWWhiteSpaceTerminal(' ', 'fws'), ValueTerminal('b', 'x')]).value` is 'ab'. -/
def WhitespaceValueSpec : Prop :=
  (∀ (c : LC) (ty : String) (ks : List Tok) (ds : List Defect) (a : List (String × AV)),
    (c = .cfws ∨ c = .comment) → (Tok.node c ty ks ds a).value = .ok [32]) ∧
  (∀ (s : Str) (ty : String) (ds : List Defect),
    (Tok.term .ewws s ty ds).value = .ok [] ∧ (Tok.term .ewws s ty ds).str = []) ∧
  (∀ (s : Str) (ty : String) (ds : List Defect), (Tok.term .ws s ty ds).value = .ok [32]) ∧
  (match getPhrase cfgCaught 100 (S "a (x)  b") with
    | .ok (t, _) => t.value.toOption
    | .error _ => none) = some (S "a b") ∧
  (plainL [VT (S "a") "x", .term .ewws (S " ") "fws" [], VT (S "b") "x"]).value.toOption = some (S "ab")

theorem whitespaceValueSpec_proven : WhitespaceValueSpec := by
  refine ⟨?_, fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ => rfl, by decide +kernel, by decide +kernel⟩
  intro c ty ks ds a hc
  rcases hc with rfl | rfl <;> rfl

/-! ## `repr`, `_pp`, `ppstr`, `pprint` -/

mutual
def Tok.lines : Tok → Nat
  | .term .. => 1
  | .node _ _ ks _ _ => linesL ks + 2
def linesL : List Tok → Nat
  | [] => 0
  | k :: ks => k.lines + linesL ks
end

mutual
theorem pp_length (i : Str) : ∀ t : Tok, (t.pp i).length = t.lines
  | .term .. => by simp [Tok.pp, Tok.lines]
  | .node _ _ ks _ _ => by simp [Tok.pp, Tok.lines, ppL_length (i ++ S "    ") ks] <;> omega
theorem ppL_length (i : Str) : ∀ ks : List Tok, (ppL i ks).length = linesL ks
  | [] => rfl
  | k :: ks => by simp [ppL, linesL, pp_length i k, ppL_length i ks]
end

mutual
theorem pp_prefix : ∀ (i : Str) (t : Tok), ∀ l ∈ t.pp i, i.IsPrefix l
  | i, .term .., l, h => by
    simp only [Tok.pp, List.mem_cons, List.not_mem_nil, or_false] at h
    subst h; simp only [List.append_assoc]; exact List.prefix_append _ _
  | i, .node _ _ ks _ _, l, h => by
    simp only [Tok.pp, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h
    rcases h with rfl | h | rfl
    · simp only [List.append_assoc]; exact List.prefix_append _ _
    · exact (List.prefix_append i _).trans (ppL_prefix (i ++ S "    ") ks l h)
    · simp only [List.append_assoc]; exact List.prefix_append _ _
theorem ppL_prefix : ∀ (i : Str) (ks : List Tok), ∀ l ∈ ppL i ks, i.IsPrefix l
  | _, [], l, h => by simp [ppL] at h
  | i, k :: ks, l, h => by
    simp only [ppL, List.mem_append] at h
    rcases h with h | h
    · exact pp_prefix i k l h
    · exact ppL_prefix i ks l h
end

def ppOf (v : String) : Option Str :=
  match getObsLocalPart cfgCaught 100 (S v) with
  | .ok (t, _) => some (ppstr [] t)
  | .error _ => none

/-- `TokenList._pp` (:186-201), `ppstr` (:183-184), `pprint` (:180-181), `Terminal._pp`
(:927-934), `Terminal.pprint` (:920-921), `TokenList.__repr__` (:145-147) and
`Terminal.__repr__` (:917-918): for every tree and indent, `_pp` gives one line per terminal and
two per token list (its opening and closing lines), every line starting with the indent; the
exact text is pinned by the runs on 3.15.2: `get_obs_local_part('a..b')[0].ppstr()` is
"ObsLocalPart/invalid-obs-local-part(\n    Atom/atom(\n        ValueTerminal/atext('a')\n    )\n
    ValueTerminal/dot('.')\n    ValueTerminal/dot('.')\n    Atom/atom(\n
ValueTerminal/atext('b')\n    )\n) Defects: [InvalidHeaderDefect(\"invalid repeated '.'\")]",
`get_unstructured('a\x01b')`'s terminal line carries ` [NonPrintableDefect(['\x01'])]`,
`ValueTerminal('a', 'atext').pprint()` writes 'ValueTerminal/atext\n' and `get_dot_atom('a')`'s
pprint writes "DotAtom/dot-atom(\n    DotAtomText/dot-atom-text(\n
ValueTerminal/atext('a')\n    )\n)\n"; `repr(get_dot_atom('a.b')[0])` is
"DotAtom([DotAtomText([ValueTerminal('a'), ValueTerminal('.'), ValueTerminal('b')])])". -/
def PpSpec : Prop :=
  (∀ (i : Str) (t : Tok), (t.pp i).length = t.lines ∧ ∀ l ∈ t.pp i, i.IsPrefix l) ∧
  ppOf "a..b" = some (S ("ObsLocalPart/invalid-obs-local-part(\n    Atom/atom(\n        ValueTerminal/atext('a')\n    )\n" ++
    "    ValueTerminal/dot('.')\n    ValueTerminal/dot('.')\n    Atom/atom(\n        ValueTerminal/atext('b')\n    )\n" ++
    ") Defects: [InvalidHeaderDefect(\"invalid repeated '.'\")]")) ∧
  (match getUnstructured cfgCaught 100 (S "a\x01b") with
    | .ok t => some (ppstr [] t)
    | .error _ => none) =
    some (S "UnstructuredTokenList/unstructured(\n    ValueTerminal/utext('a\\x01b') [NonPrintableDefect(['\\x01'])]\n)") ∧
  pprintOut [] (VT (S "a") "atext") = S "ValueTerminal/atext\n" ∧
  (match getDotAtom cfgCaught 100 (S "a") with
    | .ok (t, _) => some (pprintOut [] t)
    | .error _ => none) =
    some (S "DotAtom/dot-atom(\n    DotAtomText/dot-atom-text(\n        ValueTerminal/atext('a')\n    )\n)\n") ∧
  (match getDotAtom cfgCaught 100 (S "a.b") with
    | .ok (t, _) => some t.repr
    | .error _ => none) =
    some (S "DotAtom([DotAtomText([ValueTerminal('a'), ValueTerminal('.'), ValueTerminal('b')])])")

theorem ppSpec_proven : PpSpec :=
  ⟨fun i t => ⟨pp_length i t, pp_prefix i t⟩, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

end PyLean.TextLibs.Email
