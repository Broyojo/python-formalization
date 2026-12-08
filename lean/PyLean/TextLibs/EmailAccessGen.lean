import PyLean.TextLibs.EmailAccessAddr

/-!
General properties of token methods of `Lib/email/_header_value_parser.py` (CPython 3.15.2) that
earlier entries pinned only by runs: `TokenList.__init__` over a fallible iterable, `__repr__`,
`ppstr`/`pprint` at every indent, the order of `addresses` and `message_ids`, what tells
`WhiteSpaceTokenList.comments` apart from the inherited `TokenList.comments`, the dot branches of
`LocalPart.local_part`, both halves of `get_obs_local_part`'s edge checks, the short path of
`AddrSpec.value` and the quoted path of `LocalPart.value`. Runs are checked against 3.15.2.
-/

namespace PyLean.TextLibs.Email

open PyLean.UnicodeObj

set_option synthInstance.maxSize 1024

/-! ## `TokenList.__init__` -/

theorem drainSteps_ok {α : Type} : ∀ xs : List α, drainSteps (xs.map pure) = (.ok xs : EPy (List α))
  | [] => rfl
  | x :: xs => by
    simp only [List.map_cons, drainSteps, drainSteps_ok xs]; rfl

theorem drainSteps_err {α : Type} (e : EExc) (rest : List (EPy α)) :
    ∀ pre : List α, drainSteps (pre.map pure ++ .error e :: rest) = (.error e : EPy (List α))
  | [] => rfl
  | x :: xs => by
    simp only [List.map_cons, List.cons_append, drainSteps, drainSteps_err e rest xs]; rfl

/-- `TokenList.__init__` (:138-140) with `list.__init__` (Objects/clinic/listobject.c.h:411-434,
Objects/listobject.c:3544-3565, :1478-1531, :1301-1359), for every element type, every class
(none defines `__new__`) and every argument list: any keyword argument raises
`TypeError('list() takes no keyword arguments')` before anything else, even with too many
positional arguments; two or more positional arguments raise
`TypeError('list expected at most 1 argument, got <n>')`; no argument gives an empty token list.
For one iterable: when `iter()` raises, that exception, and nothing else is asked; when the length
hint raises, that exception, and no item is taken; when the iterator yields `xs` and stops, the
elements are exactly `xs` in order; when it yields `pre` and then raises `e`, the exception `e`
whatever would follow. The new instance's `defects` is empty (it does not take the defects of a
token list it copies), and for an exact list `xs` this is the parser's `mkL c xs` of every class.
On 3.15.2 `TokenList(1, 2)` and `TokenList(1, 2, x=1)` raise as above, `TokenList(1)` raises
"'int' object is not iterable", and a generator yielding one terminal then raising
`ValueError('boom')` raises it. -/
def TokenListInitSpec : Prop :=
  (∀ (α : Type) (args : List (PyIterable α)) (k : String) (kw : List String),
    tokenListInit args (k :: kw) = .error (typeErr "list() takes no keyword arguments")) ∧
  (∀ (α : Type) (a b : PyIterable α) (rest : List (PyIterable α)),
    tokenListInit (a :: b :: rest) [] =
      .error (typeErr s!"list expected at most 1 argument, got {rest.length + 2}")) ∧
  (∀ (α : Type), tokenListInit ([] : List (PyIterable α)) [] = .ok ([], [])) ∧
  (∀ (α : Type) (e : EExc) (h : EPy Unit) (st : List (EPy α)),
    tokenListInit [⟨.error e, h, st⟩] [] = .error e) ∧
  (∀ (α : Type) (e : EExc) (st : List (EPy α)),
    tokenListInit [⟨pure (), .error e, st⟩] [] = .error e) ∧
  (∀ (α : Type) (xs : List α),
    tokenListInit [⟨pure (), pure (), xs.map pure⟩] [] = .ok (xs, [])) ∧
  (∀ (α : Type) (pre : List α) (e : EExc) (rest : List (EPy α)),
    tokenListInit [⟨pure (), pure (), pre.map pure ++ .error e :: rest⟩] [] = .error e) ∧
  (∀ (c : LC) (xs : List Tok),
    tokenListInit [PyIterable.ofList xs] [] = .ok ((mkL c xs).kids, (mkL c xs).ds))

theorem tokenListInitSpec_proven : TokenListInitSpec := by
  refine ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ => rfl, fun _ _ _ _ => rfl,
    fun _ _ _ => rfl, ?_, ?_, ?_⟩
  · intro α xs
    simp only [tokenListInit, listExtend, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, drainSteps_ok]; rfl
  · intro α pre e rest
    simp only [tokenListInit, listExtend, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, drainSteps_err]; rfl
  · intro c xs
    simp only [tokenListInit, listExtend, PyIterable.ofList, List.isEmpty_nil, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, drainSteps_ok]; rfl

/-! ## `__repr__` -/

/-- `list.__repr__` of elements whose reprs are `rs` (Objects/listobject.c:602-668): '[]' for an
empty list, else '[' + ', '.join(rs) + ']'. -/
def listReprOf (rs : List Str) : Str := [91] ++ (S ", ").intercalate rs ++ [93]

theorem reprs_eq : ∀ ks : List Tok, reprs ks = (S ", ").intercalate (ks.map Tok.repr)
  | [] => rfl
  | [t] => by simp [reprs]
  | t :: t' :: ts => by
    show t.repr ++ S ", " ++ reprs (t' :: ts) = _
    rw [reprs_eq (t' :: ts)]
    simp [List.intercalate_cons_cons, List.append_assoc]

def reprOfAt (p : Str → EPy (Tok × Str)) (v : String) : Option Str :=
  match p (S v) with
  | .ok (t, _) => some t.repr
  | .error _ => none

/-- `TokenList.__repr__` (:145-147) and `Terminal.__repr__` (:917-918), for every tree: a token
list is `'<Class>(' + list.__repr__(self) + ')'`, so '<Class>([])' when empty and its elements'
reprs joined by ', ' in brackets otherwise; a terminal of every class is
`'<Class>(' + str.__repr__(self) + ')'`, the `repr` of its text (quotes chosen and characters
escaped as `str.__repr__` does, `unicodeRepr`), not of its `__str__`. On 3.15.2
`repr(TokenList())` is 'TokenList([])', `repr(TokenList([TokenList(), ValueTerminal('a', 'x')]))`
is "TokenList([TokenList([]), ValueTerminal('a')])", `repr(ValueTerminal("it's\n", 'x'))` is
`ValueTerminal("it's\n")`, `repr(EWWhiteSpaceTerminal(' ', 'fws'))` is
"EWWhiteSpaceTerminal(' ')" (whose `str()` is ''), `repr(get_cfws(' (a)')[0])` is
"CFWSList([WhiteSpaceTerminal(' '), Comment([WhiteSpaceTerminal('a')])])". Scope: a token list is never
its own element here (`Py_ReprEnter`'s '[...]'). -/
def ReprSpec : Prop :=
  (∀ (c : LC) (ty : String) (ks : List Tok) (ds : List Defect) (a : List (String × AV)),
    (Tok.node c ty ks ds a).repr = S c.name ++ [40] ++ listReprOf (ks.map Tok.repr) ++ [41]) ∧
  (∀ (c : TC) (s : Str) (ty : String) (ds : List Defect),
    (Tok.term c s ty ds).repr = S c.name ++ [40] ++ unicodeRepr s ++ [41]) ∧
  (plainL []).repr = S "TokenList([])" ∧
  (plainL [plainL [], VT (S "a") "x"]).repr = S "TokenList([TokenList([]), ValueTerminal('a')])" ∧
  (VT (S "it's\n") "x").repr = S "ValueTerminal(\"it's\\n\")" ∧
  (Tok.term .ewws (S " ") "fws" []).repr = S "EWWhiteSpaceTerminal(' ')" ∧
  reprOfAt (getCfws 100) " (a)" = some (S "CFWSList([WhiteSpaceTerminal(' '), Comment([WhiteSpaceTerminal('a')])])")

theorem reprSpec_proven : ReprSpec := by
  refine ⟨?_, fun _ _ _ _ => rfl, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩
  intro c ty ks ds a
  have h1 : S "([" = [40, 91] := by decide
  have h2 : S "])" = [93, 41] := by decide
  simp only [Tok.repr, listReprOf, reprs_eq, h1, h2, List.append_assoc, List.cons_append, List.nil_append]

/-! ## `ppstr`, `pprint` -/

mutual
theorem pp_append (i : Str) : ∀ (j : Str) (t : Tok), t.pp (i ++ j) = (t.pp j).map (i ++ ·)
  | j, .term .. => by simp [Tok.pp, List.append_assoc]
  | j, .node _ _ ks _ _ => by
    simp only [Tok.pp, List.map_cons, List.map_append, List.map_nil, List.append_assoc]
    rw [ppL_append i (j ++ S "    ") ks]
theorem ppL_append (i : Str) : ∀ (j : Str) (ks : List Tok), ppL (i ++ j) ks = (ppL j ks).map (i ++ ·)
  | _, [] => rfl
  | j, k :: ks => by
    simp only [ppL, List.map_append]
    rw [pp_append i j k, ppL_append i j ks]
end

theorem pp_indent (i : Str) (t : Tok) : t.pp i = (t.pp []).map (i ++ ·) := by
  have := pp_append i [] t
  simpa using this

/-- `ppstr(indent)` of a parse, and what `pprint(indent)` writes. -/
def ppIndOf (v : String) (i : String) : Option (Str × Str) :=
  match getDotAtom cfgCaught 100 (S v) with
  | .ok (t, _) => some (ppstr (S i) t, pprintOut (S i) t)
  | .error _ => none

/-- `TokenList.ppstr` (:183-184), `TokenList.pprint` (:180-181) and `Terminal.pprint`
(:920-921), for every tree and every indent: every line of `_pp(indent)` is the indent followed
by the line of `_pp('')` (so the indent shifts the whole tree, nested lines keep their four
spaces per level); `ppstr(indent)` is those lines joined by '\n', and `pprint(indent)` of a token
list writes that and a newline. `Terminal.pprint()` takes no indent and writes
'<Class>/<token_type>' and a newline for every terminal class, text and defects (unlike
`Terminal._pp`, without the text). On 3.15.2 `get_dot_atom('a')[0].ppstr('  ')` is
"  DotAtom/dot-atom(\n      DotAtomText/dot-atom-text(\n          ValueTerminal/atext('a')\n
     )\n  )", its `pprint('>')` writes ">DotAtom/dot-atom(\n>    DotAtomText/dot-atom-text(\n>
       ValueTerminal/atext('a')\n>    )\n>)\n", `EWWhiteSpaceTerminal(' ', 'fws').pprint()`
writes 'EWWhiteSpaceTerminal/fws\n' (and `ValueTerminal('a', 'x').pprint('  ')` raises
TypeError, outside this model). -/
def PpIndentSpec : Prop :=
  (∀ (i : Str) (t : Tok), t.pp i = (t.pp []).map (i ++ ·)) ∧
  (∀ (i : Str) (t : Tok), ppstr i t = [10].intercalate ((t.pp []).map (i ++ ·))) ∧
  (∀ (i : Str) (c : LC) (ty : String) (ks : List Tok) (ds : List Defect) (a : List (String × AV)),
    pprintOut i (.node c ty ks ds a) =
      [10].intercalate (((Tok.node c ty ks ds a).pp []).map (i ++ ·)) ++ [10]) ∧
  (∀ (c : TC) (s : Str) (ty : String) (ds : List Defect),
    pprintOut [] (.term c s ty ds) = S c.name ++ [47] ++ S ty ++ [10]) ∧
  (ppIndOf "a" "  ").map (·.1) =
    some (S "  DotAtom/dot-atom(\n      DotAtomText/dot-atom-text(\n          ValueTerminal/atext('a')\n      )\n  )") ∧
  (ppIndOf "a" ">").map (·.2) =
    some (S ">DotAtom/dot-atom(\n>    DotAtomText/dot-atom-text(\n>        ValueTerminal/atext('a')\n>    )\n>)\n") ∧
  pprintOut [] (.term .ewws (S " ") "fws" []) = S "EWWhiteSpaceTerminal/fws\n"

theorem ppIndentSpec_proven : PpIndentSpec := by
  refine ⟨pp_indent, fun i t => by rw [ppstr, pp_indent], fun i c ty ks ds a => by
    simp only [pprintOut, ppstr]; rw [pp_indent], fun _ _ _ _ => rfl, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

/-! ## `addresses`, `message_ids` -/

/-- The elements of `xs` that satisfy `p`, in order, each as often as it occurs, and nothing
else: a list is `filter p xs` iff it is a sublist of `xs` (order kept), all its elements satisfy
`p`, and it has as many elements as `xs` has satisfying `p`. -/
theorem filter_iff {α : Type} (p : α → Bool) (xs l : List α) :
    l = xs.filter p ↔ (l.Sublist xs ∧ (∀ x ∈ l, p x = true) ∧ l.length = xs.countP p) := by
  constructor
  · rintro rfl
    exact ⟨List.filter_sublist, fun x hx => (List.mem_filter.mp hx).2,
      (List.countP_eq_length_filter).symm⟩
  · rintro ⟨h1, h2, h3⟩
    have hf : l.filter p = l := List.filter_eq_self.2 h2
    have hs : l.Sublist (xs.filter p) := by rw [← hf]; exact h1.filter p
    exact hs.eq_of_length (by rw [h3, List.countP_eq_length_filter])

/-- `str()` of each of `addresses` / `message_ids` of a parse. -/
def addrStrsOf (v : String) : Option (List Str) :=
  (alOf v).map (fun t => (addressesOf t.kids).map Tok.str)

def msgIdStrsOf (v : String) : Option (List Str) :=
  match parseMessageIds cfgCaught 200 (S v) with
  | .ok t => some ((messageIdsOf t.kids).map Tok.str)
  | .error _ => none

/-- `AddressList.addresses` (:316-317) and `MessageIDList.message_ids` (:894-895), for every
element list: the result is a list `l` iff `l` keeps the order of the elements (a sublist), holds
only elements of type 'address' (resp. 'msg-id'), and has as many as there are such elements: every
'address' element once, in order. On 3.15.2 `get_address_list('a@b, c@d, x y')[0].addresses` are
'a@b', ' c@d', ' x y' (by `str`), and `parse_message_ids('<a@b> <c@d>').message_ids` '<a@b> ',
'<c@d>'. -/
def AddrMsgIdsSpec : Prop :=
  (∀ (ks l : List Tok), l = addressesOf ks ↔
    (l.Sublist ks ∧ (∀ x ∈ l, x.ty = "address") ∧ l.length = ks.countP (·.ty == "address"))) ∧
  (∀ (ks l : List Tok), l = messageIdsOf ks ↔
    (l.Sublist ks ∧ (∀ x ∈ l, x.ty = "msg-id") ∧ l.length = ks.countP (·.ty == "msg-id"))) ∧
  addrStrsOf "a@b, c@d, x y" = some [S "a@b", S " c@d", S " x y"] ∧
  msgIdStrsOf "<a@b> <c@d>" = some [S "<a@b> ", S "<c@d>"]

theorem addrMsgIdsSpec_proven : AddrMsgIdsSpec := by
  refine ⟨fun ks l => ?_, fun ks l => ?_, by decide +kernel, by decide +kernel⟩
  · rw [addressesOf, filter_iff]; simp
  · rw [messageIdsOf, filter_iff]; simp

/-! ## `WhiteSpaceTokenList.comments` -/

theorem wsComments_eq : ∀ ks : List Tok, wsComments ks = (ks.filter (·.ty == "comment")).mapM contentOf
  | [] => rfl
  | k :: ks => by
    by_cases h : k.ty = "comment"
    · simp [wsComments, h, wsComments_eq ks, List.filter_cons]
    · simp [wsComments, h, wsComments_eq ks, List.filter_cons]

/-- Whether a result is the exception `e`. -/
def errIs {α : Type} (r : EPy α) (e : EExc) : Bool :=
  match r with
  | .error e' => e' == e
  | .ok _ => false

/-- `Comment(['x'])`. -/
def cmX : Tok := .node .comment "comment" [VT (S "x") "ctext"] [] []

/-- `WhiteSpaceTokenList.comments` (:211-212), inherited by `CFWSList`, for every element list:
the `content` of each element whose `token_type` is 'comment', in order (by type, not class: an
element of another type is skipped, a 'comment' element without `content` raises
`AttributeError`), where `TokenList.comments` (:163-167) asks every element for its `comments`.
The two differ: on 3.15.2 `CFWSList([CFWSList([Comment(['x'])])]).comments` is [] while
`TokenList([CFWSList([Comment(['x'])])]).comments` is ['x'], and
`CFWSList([ValueTerminal('x', 'comment')]).comments` raises "'ValueTerminal' object has no
attribute 'content'" while `TokenList([...])` gives []. (The trees `get_cfws` builds hold only
terminals and `Comment`s, where both agree: `CommentsSpec`.) -/
def WsCommentsSpec : Prop :=
  (∀ (ty : String) (ks : List Tok) (ds : List Defect) (a : List (String × AV)),
    (Tok.node .cfws ty ks ds a).comments = (ks.filter (·.ty == "comment")).mapM contentOf) ∧
  (mkL .cfws [mkL .cfws [cmX]]).comments.toOption = some [] ∧
  (plainL [mkL .cfws [cmX]]).comments.toOption = some [some (S "x")] ∧
  errIs (mkL .cfws [VT (S "x") "comment"]).comments (attrErr "ValueTerminal" "content") = true ∧
  (plainL [VT (S "x") "comment"]).comments.toOption = some []

theorem wsCommentsSpec_proven : WsCommentsSpec :=
  ⟨fun _ ks _ _ => wsComments_eq ks, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

/-! ## `LocalPart.local_part` -/

/-- Top-level CFWS elements are skipped (:645-646) wherever they are. -/
theorem lpLoop_filter : ∀ (toks res : List Tok) (last : Tok) (b : Bool),
    lpLoop toks res last b = lpLoop (toks.filter (·.ty != "cfws")) res last b
  | [], _, _, _ => rfl
  | tok :: toks, res, last, b => by
    by_cases h : tok.ty = "cfws"
    · simp only [lpLoop, h, beq_self_eq_true, ↓reduceIte, List.filter_cons, bne_self_eq_false,
        Bool.false_eq_true]
      exact lpLoop_filter toks res last b
    · have h1 : (tok.ty == "cfws") = false := by simpa using h
      have h2 : (tok.ty != "cfws") = true := by simpa using h
      simp only [List.filter_cons, h2, ↓reduceIte]
      simp only [lpLoop, h1, Bool.false_eq_true, ↓reduceIte]
      simp only [lpLoop_filter toks]

/-- The loop raises nothing: `last[-1]` (:648) is read only when the previous kept element was a
token list (`last_is_tl`) and is not empty. -/
theorem lpLoop_total : ∀ (toks res : List Tok) (last : Tok) (b : Bool), (b = true → last.isList = true) →
    ∃ r, lpLoop toks res last b = .ok r
  | [], res, _, _, _ => ⟨res, rfl⟩
  | tok :: toks, res, last, b, h => by
    by_cases hc : tok.ty = "cfws"
    · simp only [lpLoop, hc, beq_self_eq_true, ↓reduceIte]
      exact lpLoop_total toks res last b h
    · have hc' : (tok.ty == "cfws") = false := by simpa using hc
      by_cases hg : (b && tok.ty == "dot" && tokTruthy last) = true
      · have hb : b = true := by revert hg; cases b <;> simp
        have hl := h hb
        have ht : tokTruthy last = true := by revert hg; cases tokTruthy last <;> simp
        obtain ⟨xc, xty, xks, xds, xa, rfl⟩ : ∃ xc xty xks xds xa, last = .node xc xty xks xds xa := by
          cases last with
          | term => simp [Tok.isList] at hl
          | node xc xty xks xds xa => exact ⟨_, _, _, _, _, rfl⟩
        cases hk : xks.getLast? with
        | none =>
          have : xks = [] := by simpa using hk
          subst this; simp [tokTruthy] at ht
        | some l =>
          simp only [lpLoop, hc', Bool.false_eq_true, ↓reduceIte, hg, lastElemTy, hk, bind, Except.bind,
            pure, Except.pure]
          apply lpLoop_total
          intro hi
          split <;> simp_all [plainL, mkL, Tok.isList]
      · simp only [Bool.not_eq_true] at hg
        simp only [lpLoop, hc', Bool.false_eq_true, ↓reduceIte, hg, bind, Except.bind, pure, Except.pure]
        apply lpLoop_total
        intro hi
        split <;> simp_all [plainL, mkL, Tok.isList]

/-- What `local_part` keeps of a word between two dots (or the ends): `TokenList(w[1:])` when it
starts with CFWS (:652-654), then without its last element when that is CFWS (:648-650). -/
def lpLead (w : Tok) : Tok :=
  if tokTruthy w && (w.kids.headD default).ty == "cfws" then plainL w.kids.tail else w
def lpTrail (w : Tok) : Tok :=
  if tokTruthy w && (w.kids.getLast?.map Tok.ty) == some "cfws" then plainL w.kids.dropLast else w
def lpWord (w : Tok) : Tok := lpTrail (lpLead w)

/-- A word: a token list other than CFWS. A dot: a terminal of type 'dot'. -/
def IsWord (w : Tok) : Prop := w.isList = true ∧ w.ty ≠ "cfws"
def IsDot (d : Tok) : Prop := ∃ c s ds, d = .term c s "dot" ds

theorem lpLead_isList {w : Tok} (h : w.isList = true) : (lpLead w).isList = true := by
  unfold lpLead; split
  · rfl
  · exact h

theorem lpLoop_word (w : Tok) (hw : IsWord w) (rest res : List Tok) (ld : Tok) (hd : ld.ty = "dot") :
    lpLoop (w :: rest) res ld false = lpLoop rest (res ++ [lpLead w]) (lpLead w) true := by
  obtain ⟨hl, hc⟩ := hw
  have hc' : (w.ty == "cfws") = false := by simpa using hc
  simp only [lpLoop, hc', Bool.false_eq_true, ↓reduceIte, Bool.false_and]
  simp only [pure, Except.pure, bind, Except.bind, hl, hd, beq_self_eq_true, Bool.true_and, lpLead]

theorem lpLoop_dot (d : Tok) (hd : IsDot d) (rest res : List Tok) (x : Tok) (hx : x.isList = true) :
    lpLoop (d :: rest) (res ++ [x]) x true = lpLoop rest (res ++ [lpTrail x, d]) d false := by
  obtain ⟨c, s, ds, rfl⟩ := hd
  match x, hx with
  | .node xc xty xks xds xa, _ =>
    cases hk : xks.getLast? with
    | none =>
      have : xks = [] := by simpa using hk
      subst this
      simp [lpLoop, Tok.ty, tokTruthy, lpTrail, Tok.isList, pure, Except.pure, bind, Except.bind]
    | some l =>
      have hne : xks ≠ [] := by intro e; subst e; simp at hk
      have hdt : (Tok.term c s "dot" ds).ty = "dot" := rfl
      have hnt : (Tok.node xc xty xks xds xa).isList = true := rfl
      by_cases hl : l.ty = "cfws"
      · simp [lpLoop, hdt, hnt, tokTruthy, hne, lastElemTy, hk, hl, lpTrail, Tok.kids, Tok.isList, pure,
          Except.pure, bind, Except.bind]
      · simp [lpLoop, hdt, hnt, tokTruthy, hne, lastElemTy, hk, hl, lpTrail, Tok.kids, Tok.isList, pure,
          Except.pure, bind, Except.bind]

/-- Words separated by dots. -/
def dotted (w0 : Tok) (ps : List (Tok × Tok)) : List Tok := w0 :: ps.flatMap (fun p => [p.1, p.2])
def dottedOut (w0 : Tok) (ps : List (Tok × Tok)) : List Tok :=
  lpWord w0 :: ps.flatMap (fun p => [p.1, lpWord p.2])

theorem DOT_isDot : IsDot DOT := ⟨.val, [46], [], rfl⟩

theorem lpLoop_dotted : ∀ (ps : List (Tok × Tok)) (w0 : Tok) (res : List Tok) (ld : Tok),
    IsWord w0 → (∀ p ∈ ps, IsDot p.1 ∧ IsWord p.2) → ld.ty = "dot" →
    lpLoop (dotted w0 ps ++ [DOT]) res ld false = .ok (res ++ dottedOut w0 ps ++ [DOT])
  | [], w0, res, ld, hw, _, hd => by
    simp only [dotted, List.flatMap_nil, List.cons_append, List.nil_append]
    rw [lpLoop_word w0 hw _ _ _ hd, lpLoop_dot DOT DOT_isDot [] res _ (lpLead_isList hw.1)]
    simp [lpLoop, dottedOut, lpWord, pure, Except.pure]
  | (d, w) :: ps, w0, res, ld, hw, hps, hd => by
    have h1 := hps (d, w) (by simp)
    have hrest : ∀ p ∈ ps, IsDot p.1 ∧ IsWord p.2 := fun p hp => hps p (by simp [hp])
    simp only [dotted, List.flatMap_cons, List.cons_append, List.nil_append, List.append_assoc]
    rw [lpLoop_word w0 hw _ _ _ hd, lpLoop_dot d h1.1 _ res _ (lpLead_isList hw.1)]
    have hdt : d.ty = "dot" := by obtain ⟨c, s, ds, rfl⟩ := h1.1; rfl
    have := lpLoop_dotted ps w (res ++ [lpTrail (lpLead w0), d]) d h1.2 hrest hdt
    simp only [dotted, List.cons_append] at this
    rw [this]
    simp [dottedOut, lpWord, List.append_assoc]

theorem lp_filter_dot (k0s : List Tok) :
    lpLoop (k0s ++ [DOT]) [DOT] DOT false = lpLoop (k0s.filter (·.ty != "cfws") ++ [DOT]) [DOT] DOT false := by
  rw [lpLoop_filter, List.filter_append]
  simp [DOT, VT, Tok.ty]

/-- A terminal is never a token list, so `lpLead`/`lpTrail` leave it alone. -/
theorem lpLead_term (c : TC) (s : Str) (ty : String) (ds : List Defect) :
    lpLead (.term c s ty ds) = .term c s ty ds := by
  have h : (default : Tok).ty = "" := rfl
  simp [lpLead, Tok.kids, h]

theorem lpTrail_term (c : TC) (s : Str) (ty : String) (ds : List Defect) :
    lpTrail (.term c s ty ds) = .term c s ty ds := by
  simp [lpTrail, Tok.kids]

theorem lpLead_isList_eq : ∀ w : Tok, (lpLead w).isList = w.isList
  | .term c s ty ds => by rw [lpLead_term]
  | .node .. => by unfold lpLead; split <;> rfl

theorem lpLead_ty_ne {w : Tok} (h : w.ty ≠ "dot") : (lpLead w).ty ≠ "dot" := by
  unfold lpLead; split
  · simp [plainL, mkL, Tok.ty, LC.defTy]
  · exact h

/-- One step of the loop (:645-657) on an element that is neither CFWS nor a dot, for every
state: it is appended, without a leading CFWS element (`TokenList(tok[1:])`, :652-654) only when
the previous kept element is a dot (`last.token_type == 'dot'`, :652), and it becomes `last`. -/
theorem lpLoop_nondot (tok : Tok) (h1 : tok.ty ≠ "cfws") (h2 : tok.ty ≠ "dot") (rest res : List Tok)
    (last : Tok) (b : Bool) :
    lpLoop (tok :: rest) res last b =
      lpLoop rest (res ++ [if last.ty = "dot" then lpLead tok else tok])
        (if last.ty = "dot" then lpLead tok else tok) tok.isList := by
  have h1' : (tok.ty == "cfws") = false := by simpa using h1
  have h2' : (tok.ty == "dot") = false := by simpa using h2
  cases tok with
  | term c s ty ds =>
    by_cases hd : last.ty = "dot" <;>
      simp [lpLoop, h1', h2', hd, lpLead_term, Tok.isList, pure, Except.pure, bind, Except.bind]
  | node c ty ks ds a =>
    by_cases hd : last.ty = "dot" <;>
      simp [lpLoop, h1', h2', hd, lpLead, Tok.isList, Tok.kids, pure, Except.pure, bind, Except.bind]

/-- The final `DOT` of `self[0] + [DOT]` strips one trailing CFWS element of the last kept token
list (:647-650). -/
theorem lpLoop_end (pre : List Tok) : ∀ last : Tok,
    lpLoop [DOT] (pre ++ [last]) last last.isList = .ok (pre ++ [lpTrail last, DOT])
  | .node c ty ks ds a => by
    exact (lpLoop_dot DOT DOT_isDot [] pre _ rfl).trans rfl
  | .term c s ty ds => by
    simp [lpLoop, DOT, VT, Tok.ty, Tok.isList, lpTrail_term, pure, Except.pure, bind, Except.bind]

/-- The kept elements with the last one's trailing CFWS stripped. -/
def trailLast : Tok → List Tok → List Tok
  | l, [] => [lpTrail l]
  | l, e :: es => l :: trailLast e es

theorem lpLoop_plain : ∀ (es pre : List Tok) (last : Tok), last.ty ≠ "dot" →
    (∀ e ∈ es, e.ty ≠ "cfws" ∧ e.ty ≠ "dot") →
    lpLoop (es ++ [DOT]) (pre ++ [last]) last last.isList = .ok (pre ++ trailLast last es ++ [DOT])
  | [], pre, last, _, _ => by simpa [trailLast] using lpLoop_end pre last
  | e :: es, pre, last, hl, he => by
    have h := he e (by simp)
    rw [List.cons_append, lpLoop_nondot e h.1 h.2, if_neg hl,
      lpLoop_plain es (pre ++ [last]) e h.2 (fun x hx => he x (by simp [hx]))]
    simp [trailLast]

theorem localPartLP_plain (c : LC) (ty : String) (k0s : List Tok) (ds : List Defect)
    (a : List (String × AV)) (rest : List Tok) (e0 : Tok) (es : List Tok)
    (hf : k0s.filter (·.ty != "cfws") = e0 :: es) (he : ∀ e ∈ e0 :: es, e.ty ≠ "cfws" ∧ e.ty ≠ "dot") :
    localPartLP (.node c ty k0s ds a :: rest) = valuesJoin (trailLast (lpLead e0) es) := by
  show (do let res ← lpLoop (k0s ++ [DOT]) [DOT] DOT false
           valuesJoin (res.drop 1).dropLast) = _
  have h0 := he e0 (by simp)
  have hD : DOT.ty = "dot" := rfl
  rw [lp_filter_dot, hf, List.cons_append, lpLoop_nondot e0 h0.1 h0.2, if_pos hD,
    ← lpLead_isList_eq e0,
    lpLoop_plain es [DOT] (lpLead e0) (lpLead_ty_ne h0.2) (fun e he' => he e (by simp [he']))]
  simp [bind, Except.bind]

/-- `LocalPart.local_part`, :640-660 ("Strip whitespace from front, back, and around dots"), for
every local part whose first element is a token list:
(1) its top-level CFWS elements never matter (:645-646), wherever they are;
(2) the loop raises nothing, whatever the elements (`last[-1]` at :648 is read only after a token
list, `last_is_tl`, that is not empty), so `local_part` raises only what the `.value` of a kept
element raises;
(3) when, apart from CFWS, the elements are words (token lists) separated by terminals of type
'dot', each word loses one leading CFWS element (`TokenList(tok[1:])`, :652-654) and then one
trailing CFWS element (`res[-1] = TokenList(last[:-1])`, :648-650) and the result is the value of
the words and dots in order;
(4) for every state of the loop, an element that is neither CFWS nor a dot is kept, without its
leading CFWS element only when the previous kept element is a dot (`last.token_type == 'dot'`,
:652), and becomes `last`;
(5) when, apart from CFWS, no element is a dot, only the first element loses a leading CFWS
element (it follows the initial `DOT`), every later one keeps it (it follows a non-dot), and the
last token list loses one trailing CFWS element.
An empty local part raises IndexError, a terminal first element `TypeError` (`str + list`).
On 3.15.2 (obsolete local parts, whose words carry their own CFWS): `get_local_part(v)[0].local_part`
is 'a.b' for ' a (c) . (d) b (e) ', 'a..b' for 'a..b' (a dot after a dot: no `last[-1]`), 'a.b'
for 'a.(c)b' and for '"a" . b', 'a b' for '"a b"', 'x y' for 'x y' (no dot: the CFWS between the
words stays as one space), 'a\\b.c' for 'a\\b.c', 'a"b' for '"a\\"b"'; where a word starting with
CFWS follows a misplaced backslash (no dot before it, so it keeps the CFWS): '\\ y' for '\\ y',
'\\ y z' for '\\ y z', '\\ y' for '\\(c)y', '\\a' for '\\a (c)'. -/
def LocalPartSpec : Prop :=
  (∀ (k0s : List Tok), lpLoop (k0s ++ [DOT]) [DOT] DOT false =
    lpLoop (k0s.filter (·.ty != "cfws") ++ [DOT]) [DOT] DOT false) ∧
  (∀ (c : LC) (ty : String) (k0s : List Tok) (ds : List Defect) (a : List (String × AV)) (rest : List Tok),
    ∃ r, lpLoop (k0s ++ [DOT]) [DOT] DOT false = .ok r ∧
      localPartLP (.node c ty k0s ds a :: rest) = valuesJoin ((r.drop 1).dropLast)) ∧
  (∀ (c : LC) (ty : String) (k0s : List Tok) (ds : List Defect) (a : List (String × AV)) (rest : List Tok)
      (w0 : Tok) (ps : List (Tok × Tok)),
    k0s.filter (·.ty != "cfws") = dotted w0 ps → IsWord w0 → (∀ p ∈ ps, IsDot p.1 ∧ IsWord p.2) →
    localPartLP (.node c ty k0s ds a :: rest) = valuesJoin (dottedOut w0 ps)) ∧
  (∀ (tok : Tok) (rest res : List Tok) (last : Tok) (b : Bool), tok.ty ≠ "cfws" → tok.ty ≠ "dot" →
    lpLoop (tok :: rest) res last b =
      lpLoop rest (res ++ [if last.ty = "dot" then lpLead tok else tok])
        (if last.ty = "dot" then lpLead tok else tok) tok.isList) ∧
  (∀ (c : LC) (ty : String) (k0s : List Tok) (ds : List Defect) (a : List (String × AV)) (rest : List Tok)
      (e0 : Tok) (es : List Tok),
    k0s.filter (·.ty != "cfws") = e0 :: es → (∀ e ∈ e0 :: es, e.ty ≠ "cfws" ∧ e.ty ≠ "dot") →
    localPartLP (.node c ty k0s ds a :: rest) = valuesJoin (trailLast (lpLead e0) es)) ∧
  localPartLP [] = .error listIndexError ∧
  (∀ (c : TC) (s : Str) (ty : String) (ds : List Defect) (rest : List Tok),
    localPartLP (.term c s ty ds :: rest) = .error (typeErr "can only concatenate str (not \"list\") to str")) ∧
  lpOf " a (c) . (d) b (e) " = some (S "a.b") ∧
  lpOf "a..b" = some (S "a..b") ∧
  lpOf "a.(c)b" = some (S "a.b") ∧
  lpOf "\"a\" . b" = some (S "a.b") ∧
  lpOf "\"a b\"" = some (S "a b") ∧
  lpOf "x y" = some (S "x y") ∧
  lpOf "a\\b.c" = some (S "a\\b.c") ∧
  lpOf "\"a\\\"b\"" = some (S "a\"b") ∧
  lpOf "\\ y" = some (S "\\ y") ∧
  lpOf "\\ y z" = some (S "\\ y z") ∧
  lpOf "\\(c)y" = some (S "\\ y") ∧
  lpOf "\\a (c)" = some (S "\\a")

theorem localPartSpec_proven : LocalPartSpec := by
  refine ⟨lp_filter_dot, ?_, ?_,
    fun tok rest res last b h1 h2 => lpLoop_nondot tok h1 h2 rest res last b, localPartLP_plain,
    rfl, fun _ _ _ _ _ => rfl, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · intro c ty k0s ds a rest
    obtain ⟨r, hr⟩ := lpLoop_total (k0s ++ [DOT]) [DOT] DOT false (by simp)
    refine ⟨r, hr, ?_⟩
    show (do let res ← lpLoop (k0s ++ [DOT]) [DOT] DOT false
             valuesJoin (res.drop 1).dropLast) = _
    rw [hr]; rfl
  · intro c ty k0s ds a rest w0 ps hf hw hps
    show (do let res ← lpLoop (k0s ++ [DOT]) [DOT] DOT false
             valuesJoin (res.drop 1).dropLast) = _
    rw [lp_filter_dot, hf, lpLoop_dotted ps w0 [DOT] DOT hw hps rfl]
    simp [bind, Except.bind]

/-! ## `get_obs_local_part`: the edge checks -/

def olpLeadD : Defect := invalidHeader (S "Invalid leading '.' in local part")
def olpTrailD : Defect := invalidHeader (S "Invalid trailing '.' in local part")

/-- The type of the `i`-th element (`obs_local_part[i].token_type`). -/
def tyAt (ks : List Tok) (i : Nat) : String := (ks.getD i default).ty

/-- :1565-1568: the first element is a dot, or CFWS followed by a dot. -/
def olpLead (ks : List Tok) : Bool :=
  tyAt ks 0 == "dot" || (tyAt ks 0 == "cfws" && decide (ks.length > 1) && tyAt ks 1 == "dot")
/-- :1571-1574: the last element is a dot, or CFWS preceded by a dot. -/
def olpTrail (ks : List Tok) : Bool :=
  tyAt ks (ks.length - 1) == "dot" ||
    (tyAt ks (ks.length - 1) == "cfws" && decide (ks.length > 1) && tyAt ks (ks.length - 2) == "dot")

/-- A partial obs-local-part whose defects are only the loop's. -/
def IsOlpL (o : Tok) : Prop :=
  ∃ ks ds, o = .node .obsLocalPart "obs-local-part" ks ds [] ∧ ∀ d ∈ ds, d ≠ olpLeadD ∧ d ≠ olpTrailD

theorem isOlpL_push {o : Tok} (h : IsOlpL o) (t : Tok) : IsOlpL (o.push t) := by
  obtain ⟨ks, ds, rfl, hd⟩ := h; exact ⟨_, _, rfl, hd⟩

theorem isOlpL_add {o : Tok} (h : IsOlpL o) (d : Defect) (h1 : d ≠ olpLeadD) (h2 : d ≠ olpTrailD) :
    IsOlpL (o.addDefect d) := by
  obtain ⟨ks, ds, rfl, hd⟩ := h
  refine ⟨_, _, rfl, fun x hx => ?_⟩
  simp only [List.mem_append, List.mem_singleton] at hx
  rcases hx with hx | rfl
  · exact hd x hx
  · exact ⟨h1, h2⟩

theorem isOlpL_ite {o : Tok} (h : IsOlpL o) (c : Prop) [Decidable c] (d : Defect)
    (h1 : d ≠ olpLeadD) (h2 : d ≠ olpTrailD) : IsOlpL (if c then o.addDefect d else o) := by
  split
  · exact isOlpL_add h d h1 h2
  · exact h

theorem isOlpL_missing {o : Tok} (h : IsOlpL o) :
    IsOlpL (match o.kids.getLast? with
      | some l => if l.ty != "dot" then o.addDefect (invalidHeader (S "missing '.' between words")) else o
      | none => o) := by
  split
  · exact isOlpL_ite h _ _ (by decide) (by decide)
  · exact h

theorem obsLoop_defects (cfg : Cfg) : ∀ (n : Nat) (v : Str) (o : Tok) (b : Bool) (o' : Tok) (r : Str),
    IsOlpL o → obsLocalLoop cfg n v o b = .ok (o', r) → IsOlpL o'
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
        exact obsLoop_defects cfg n _ _ _ o' r
          (isOlpL_push (isOlpL_ite ho _ _ (by decide) (by decide)) _) h
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
        by_cases h3 : (c == 92) = true
        · simp only [h3, ↓reduceIte] at h
          exact obsLoop_defects cfg n _ _ _ o' r
            (isOlpL_add (isOlpL_push ho _) _ (by decide) (by decide)) h
        · simp only [h3, Bool.false_eq_true, ↓reduceIte] at h
          cases hw : getWord cfg n (c :: rest) with
          | ok p =>
            obtain ⟨tok, v⟩ := p
            simp only [hw] at h
            exact obsLoop_defects cfg n _ _ _ o' r (isOlpL_push (isOlpL_missing ho) _) h
          | error e =>
            simp only [hw] at h
            by_cases h4 : (e.isHpe && isCfwsLeader c) = true
            · simp only [h4, ↓reduceIte] at h
              cases hc : getCfws n (c :: rest) with
              | error e' => rw [hc] at h; exact absurd h (by simp [bind, Except.bind])
              | ok p =>
                obtain ⟨tok, v⟩ := p
                rw [hc] at h
                exact obsLoop_defects cfg n v _ b o' r (isOlpL_push (isOlpL_missing ho) tok) h
            · simp only [h4, Bool.false_eq_true, ↓reduceIte] at h
              exact absurd h (by simp [throw, throwThe, MonadExceptOf.throw])

/-- `get_obs_local_part`, :1529-1579, the edge checks (:1565-1576), for every `_ew.decode` and
every value it parses: the result's defects are the loop's (:1534-1561, none of which is an edge
defect), then "Invalid leading '.' in local part" exactly when the first element is a dot or CFWS
followed by a dot, then "Invalid trailing '.' in local part" exactly when the last element is a
dot or CFWS preceded by a dot; so each edge defect is present iff its condition holds. On 3.15.2
'a. ' and 'a.(c)' (elements atom, dot, cfws) and 'a .' get the trailing defect, '(c).a' the
leading one, 'a.b' neither. -/
def ObsLocalEdgeSpec : Prop :=
  ∀ (cfg : Cfg) (n : Nat) (v : Str) (o : Tok) (r : Str), getObsLocalPart cfg n v = .ok (o, r) →
    ∃ ds0, o.ds = ds0 ++ (if olpLead o.kids then [olpLeadD] else []) ++
        (if olpTrail o.kids then [olpTrailD] else []) ∧
      (∀ d ∈ ds0, d ≠ olpLeadD ∧ d ≠ olpTrailD) ∧
      (olpLeadD ∈ o.ds ↔ olpLead o.kids = true) ∧ (olpTrailD ∈ o.ds ↔ olpTrail o.kids = true)

/-- What `get_obs_local_part` does after its loop (:1565-1578). -/
def olpFinish (o : Tok) : Tok :=
  let o1 := if olpLead o.kids then o.addDefect olpLeadD else o
  let o2 := if olpTrail o.kids then o1.addDefect olpTrailD else o1
  if o2.ds.isEmpty then o2 else o2.setTy "invalid-obs-local-part"

theorem getObsLocalPart_eq (cfg : Cfg) (n : Nat) (value : Str) : getObsLocalPart cfg n value = (do
    let (o, value) ← obsLocalLoop cfg n value (mkL .obsLocalPart) false
    let ks := o.kids
    if ks.isEmpty then throw (.hpe (S "expected obs-local-part but found '" ++ value ++ S "'"))
    pure (olpFinish o, value)) := rfl

theorem setTyIf (x : Tok) (t : String) :
    (if x.ds.isEmpty then x else x.setTy t).kids = x.kids ∧
    (if x.ds.isEmpty then x else x.setTy t).ds = x.ds := by
  by_cases h : x.ds.isEmpty = true
  · simp [h]
  · simp only [h, Bool.false_eq_true, ↓reduceIte]; cases x <;> exact ⟨rfl, rfl⟩

theorem olpFinish_eq (ty : String) (ks : List Tok) (ds : List Defect) (a : List (String × AV)) :
    (olpFinish (.node .obsLocalPart ty ks ds a)).kids = ks ∧
    (olpFinish (.node .obsLocalPart ty ks ds a)).ds =
      ds ++ (if olpLead ks then [olpLeadD] else []) ++ (if olpTrail ks then [olpTrailD] else []) := by
  unfold olpFinish
  dsimp only
  rw [(setTyIf _ _).1, (setTyIf _ _).2]
  by_cases hL : olpLead ks = true <;> by_cases hT : olpTrail ks = true <;>
    simp [hL, hT, Tok.addDefect, Tok.kids, Tok.ds]

theorem obsLocalEdgeSpec_proven : ObsLocalEdgeSpec := by
  intro cfg n v o r h
  rw [getObsLocalPart_eq] at h
  cases hl : obsLocalLoop cfg n v (mkL .obsLocalPart) false with
  | error e => rw [hl] at h; exact absurd h (by simp [bind, Except.bind])
  | ok p =>
    obtain ⟨o0, r0⟩ := p
    obtain ⟨ks, ds, rfl, hd⟩ := obsLoop_defects cfg n v _ false o0 r0 ⟨[], [], rfl, by simp⟩ hl
    rw [hl] at h
    simp only [bind, Except.bind, Tok.kids] at h
    by_cases hk : ks.isEmpty = true
    · simp only [hk, ↓reduceIte] at h
      exact absurd h (by simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind])
    · simp only [hk, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      obtain ⟨hk1, hk2⟩ := olpFinish_eq "obs-local-part" ks ds []
      rw [hk1, hk2]
      refine ⟨ds, rfl, hd, ⟨fun hm => ?_, fun hc => by simp [hc]⟩, ⟨fun hm => ?_, fun hc => by simp [hc]⟩⟩
      · simp only [List.mem_append] at hm
        rcases hm with (hm | hm) | hm
        · exact absurd rfl (hd _ hm).1
        · by_cases hc : olpLead ks = true
          · exact hc
          · simp [hc] at hm
        · by_cases hc : olpTrail ks = true
          · simp only [hc, ↓reduceIte, List.mem_singleton] at hm; exact absurd hm (by decide)
          · simp [hc] at hm
      · simp only [List.mem_append] at hm
        rcases hm with (hm | hm) | hm
        · exact absurd rfl (hd _ hm).2
        · by_cases hc : olpLead ks = true
          · simp only [hc, ↓reduceIte, List.mem_singleton] at hm; exact absurd hm (by decide)
          · simp [hc] at hm
        · by_cases hc : olpTrail ks = true
          · exact hc
          · simp [hc] at hm

/-- Runs of the edge checks on 3.15.2. -/
def ObsLocalEdgeRuns : Prop :=
  olpOf "a. " = some ("invalid-obs-local-part", [S "Invalid trailing '.' in local part"]) ∧
  olpOf "a.(c)" = some ("invalid-obs-local-part", [S "Invalid trailing '.' in local part"]) ∧
  olpOf "a ." = some ("invalid-obs-local-part", [S "Invalid trailing '.' in local part"]) ∧
  olpOf "(c).a" = some ("invalid-obs-local-part", [S "Invalid leading '.' in local part"])

theorem obsLocalEdgeRuns_proven : ObsLocalEdgeRuns :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ## `get_obs_local_part`: repeated dots -/

theorem bind_ok_inv {α β : Type} {m : EPy α} {f : α → EPy β} {b : β} (h : (m >>= f) = .ok b) :
    ∃ x, m = .ok x ∧ f x = .ok b := by
  cases m with
  | error e => exact absurd h (by simp [bind, Except.bind])
  | ok x => exact ⟨x, rfl, h⟩

theorem push_ty (x y : Tok) : (x.push y).ty = x.ty := by cases x <;> rfl
theorem prepend_ty (x y : Tok) : (x.prepend y).ty = x.ty := by cases x <;> rfl

theorem optCfws_ty {n : Nat} {x : Tok} {v : Str} {y : Tok} {r : Str} (h : optCfws n x v = .ok (y, r)) :
    y.ty = x.ty := by
  unfold optCfws at h
  split at h
  · obtain ⟨⟨tok, v'⟩, -, h⟩ := bind_ok_inv h
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1, push_ty]
  · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1]

theorem getQuotedString_ty {cfg : Cfg} {n : Nat} {v : Str} {t : Tok} {r : Str}
    (h : getQuotedString cfg n v = .ok (t, r)) : t.ty = "quoted-string" := by
  unfold getQuotedString at h
  obtain ⟨⟨q, v3⟩, hq, h⟩ := bind_ok_inv h
  obtain ⟨⟨b, v4⟩, -, h⟩ := bind_ok_inv h
  rw [optCfws_ty h, push_ty, optCfws_ty hq]; rfl

theorem getAtom_ty {cfg : Cfg} {n : Nat} {v : Str} {p : Tok × Str}
    (h : getAtom cfg n v = .ok p) : p.1.ty = "atom" := by
  unfold getAtom at h
  obtain ⟨⟨a, v3⟩, ha, h⟩ := bind_ok_inv h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals first
    | (rw [optCfws_ty h, push_ty, optCfws_ty ha]; rfl)
    | (simp [throw, throwThe, MonadExceptOf.throw] at h; done)
    | (simp at h; done)

theorem getQuotedString_ty2 {cfg : Cfg} {n : Nat} {v : Str} {p : Tok × Str}
    (h : getQuotedString cfg n v = .ok p) : p.1.ty = "quoted-string" := getQuotedString_ty h

theorem getWord_ty {cfg : Cfg} {n : Nat} {v : Str} {t : Tok} {r : Str} (h : getWord cfg n v = .ok (t, r)) :
    t.ty = "atom" ∨ t.ty = "quoted-string" := by
  unfold getWord at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals first
    | (simp [throw, throwThe, MonadExceptOf.throw] at *; done)
    | (simp only [Except.ok.injEq, Prod.mk.injEq] at h
       obtain ⟨rfl, -⟩ := h
       first
        | (left; rw [prepend_ty]; exact getAtom_ty ‹getAtom _ _ _ = _›)
        | (right; rw [prepend_ty]; exact getQuotedString_ty2 ‹getQuotedString _ _ _ = _›)
        | (left; exact getAtom_ty ‹getAtom _ _ _ = _›)
        | (right; exact getQuotedString_ty2 ‹getQuotedString _ _ _ = _›))
    | (simp at h; done)

theorem cfwsLoop_ty : ∀ (n : Nat) (v : Str) (t t' : Tok) (r : Str), cfwsLoop n v t = .ok (t', r) → t'.ty = t.ty
  | 0, _, _, _, _, h => by simp [cfwsLoop, throw, throwThe, MonadExceptOf.throw] at h
  | n + 1, [], t, t', r, h => by
    simp only [cfwsLoop, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1]
  | n + 1, c :: rest, t, t', r, h => by
    simp only [cfwsLoop] at h
    split at h
    · split at h
      · rw [cfwsLoop_ty n _ _ _ _ h, push_ty]
      · obtain ⟨⟨tok, v⟩, -, h⟩ := bind_ok_inv h
        rw [cfwsLoop_ty n _ _ _ _ h, push_ty]
    · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      rw [← h.1]

theorem getCfws_ty {n : Nat} {v : Str} {p : Tok × Str} (h : getCfws n v = .ok p) : p.1.ty = "cfws" :=
  (cfwsLoop_ty n v _ p.1 p.2 h).trans rfl

def rdD : Defect := invalidHeader (S "invalid repeated '.'")

def rdCount : Bool → List Tok → Nat
  | _, [] => 0
  | b, t :: ts =>
    if t.ty = "dot" then (if b then 1 else 0) + rdCount true ts
    else if t.ty = "cfws" then rdCount b ts else rdCount false ts

theorem count_rd_add (ds : List Defect) (d : Defect) (h : d ≠ rdD) :
    (ds ++ [d]).count rdD = ds.count rdD := by
  simp [List.count_append, List.count_singleton]; exact h

/-- The "missing '.'" check of :1551-1553. -/
def olpMissing (o : Tok) : Tok :=
  match o.kids.getLast? with
  | some l => if l.ty != "dot" then o.addDefect (invalidHeader (S "missing '.' between words")) else o
  | none => o

theorem olpMissing_props (o : Tok) : (olpMissing o).kids = o.kids ∧
    (olpMissing o).ds.count rdD = o.ds.count rdD ∧ (olpMissing o).isList = o.isList := by
  unfold olpMissing
  split
  · split
    · cases o <;> simp [Tok.addDefect, Tok.kids, Tok.ds, Tok.isList, count_rd_add _ _ (by decide : invalidHeader (S "missing '.' between words") ≠ rdD)]
    · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩

theorem push_props {o : Tok} (h : o.isList = true) (y : Tok) :
    (o.push y).kids = o.kids ++ [y] ∧ (o.push y).ds = o.ds ∧ (o.push y).isList = true := by
  cases o with
  | term => simp [Tok.isList] at h
  | node => exact ⟨rfl, rfl, rfl⟩

theorem addD_props (o : Tok) (d : Defect) :
    (o.addDefect d).kids = o.kids ∧ (o.addDefect d).ds = o.ds ++ [d] ∧ (o.addDefect d).isList = o.isList := by
  cases o <;> exact ⟨rfl, rfl, rfl⟩

theorem obsLoop_rd (cfg : Cfg) : ∀ (n : Nat) (v : Str) (o : Tok) (b : Bool) (o' : Tok) (r : Str),
    o.isList = true → obsLocalLoop cfg n v o b = .ok (o', r) →
    ∃ new, o'.kids = o.kids ++ new ∧ o'.ds.count rdD = o.ds.count rdD + rdCount b new ∧ o'.isList = true
  | 0, _, _, _, _, _, _, h => by simp [obsLocalLoop, throw, throwThe, MonadExceptOf.throw] at h
  | n + 1, [], o, b, o', r, ho, h => by
    simp only [obsLocalLoop, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1]; exact ⟨[], by simp, by simp [rdCount], ho⟩
  | n + 1, ch :: rest, o, b, o', r, ho, h => by
    simp only [obsLocalLoop] at h
    by_cases h1 : (!(ch == 92 || !isPhraseEnd ch)) = true
    · simp only [h1, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      rw [← h.1]; exact ⟨[], by simp, by simp [rdCount], ho⟩
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h2 : (ch == 46) = true
      · simp only [h2, ↓reduceIte] at h
        cases b with
        | true =>
          have hA := addD_props o rdD
          have hP := push_props (hA.2.2.trans ho) DOT
          obtain ⟨new, hk, hc, hl⟩ := obsLoop_rd cfg n rest ((o.addDefect rdD).push DOT) true o' r hP.2.2 h
          refine ⟨DOT :: new, by rw [hk, hP.1, hA.1]; simp, ?_, hl⟩
          rw [hc, hP.2.1, hA.2.1, List.count_append]
          simp [rdCount, DOT, VT, Tok.ty]; omega
        | false =>
          have hP := push_props ho DOT
          obtain ⟨new, hk, hc, hl⟩ := obsLoop_rd cfg n rest (o.push DOT) true o' r hP.2.2 h
          refine ⟨DOT :: new, by rw [hk, hP.1]; simp, ?_, hl⟩
          rw [hc, hP.2.1]
          simp [rdCount, DOT, VT, Tok.ty]
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
        by_cases h3 : (ch == 92) = true
        · simp only [h3, ↓reduceIte] at h
          have hP := push_props ho (VT [92] "misplaced-special")
          have hA := addD_props (o.push (VT [92] "misplaced-special"))
            (invalidHeader (S "'\\' character outside of quoted-string/ccontent"))
          obtain ⟨new, hk, hc, hl⟩ := obsLoop_rd cfg n rest _ false o' r (hA.2.2.trans hP.2.2) h
          refine ⟨VT [92] "misplaced-special" :: new, by rw [hk, hA.1, hP.1]; simp, ?_, hl⟩
          rw [hc, hA.2.1, count_rd_add _ _ (by decide), hP.2.1]
          simp [rdCount, VT, Tok.ty]
        · simp only [h3, Bool.false_eq_true, ↓reduceIte] at h
          have hM := olpMissing_props o
          cases hw : getWord cfg n (ch :: rest) with
          | ok p =>
            obtain ⟨tok, v⟩ := p
            simp only [hw] at h
            have hP := push_props (hM.2.2.trans ho) tok
            obtain ⟨new, hk, hc, hl⟩ := obsLoop_rd cfg n v ((olpMissing o).push tok) false o' r hP.2.2 h
            refine ⟨tok :: new, by rw [hk, hP.1, hM.1]; simp, ?_, hl⟩
            have hty := getWord_ty hw
            have hd : tok.ty ≠ "dot" := by rcases hty with h | h <;> rw [h] <;> decide
            have hcf : tok.ty ≠ "cfws" := by rcases hty with h | h <;> rw [h] <;> decide
            rw [hc, hP.2.1, hM.2.1]; simp [rdCount, hd, hcf]
          | error e =>
            simp only [hw] at h
            by_cases h4 : (e.isHpe && isCfwsLeader ch) = true
            · simp only [h4, ↓reduceIte] at h
              obtain ⟨⟨tok, v⟩, hcw, h⟩ := bind_ok_inv h
              have hP := push_props (hM.2.2.trans ho) tok
              obtain ⟨new, hk, hc, hl⟩ := obsLoop_rd cfg n v ((olpMissing o).push tok) b o' r hP.2.2 h
              refine ⟨tok :: new, by rw [hk, hP.1, hM.1]; simp, ?_, hl⟩
              have hty : tok.ty = "cfws" := getCfws_ty hcw
              rw [hc, hP.2.1, hM.2.1]; simp [rdCount, hty]
            · simp only [h4, Bool.false_eq_true, ↓reduceIte] at h
              exact absurd h (by simp [throw, throwThe, MonadExceptOf.throw])

/-- `get_obs_local_part`, :1529-1579, the loop's "invalid repeated '.'" (:1536-1538), for every
`_ew.decode` and every value it parses: the result carries that defect exactly once for each of
its dots whose previous non-CFWS element is a dot (so a word or a misplaced backslash between two
dots clears it, CFWS does not), and never otherwise; so it has the defect iff some dot follows a
dot across only CFWS (docstring: `obs-local-part = word *("." word)`). On 3.15.2 'a.b.c',
'a. b. c' and 'a.b.c.d' have no defect, 'a.b..c', 'a..b.c' and 'a.(c).b' one "invalid repeated
'.'", '\\.a.b' and 'a.\\.b' (a backslash between two dots) only the backslash defect. -/
def ObsLocalRepeatSpec : Prop :=
  (∀ (cfg : Cfg) (n : Nat) (v : Str) (o : Tok) (r : Str), getObsLocalPart cfg n v = .ok (o, r) →
    o.ds.count rdD = rdCount false o.kids) ∧
  olpOf "a.b.c" = some ("obs-local-part", []) ∧
  olpOf "a. b. c" = some ("obs-local-part", []) ∧
  olpOf "a.b.c.d" = some ("obs-local-part", []) ∧
  olpOf "a.b..c" = some ("invalid-obs-local-part", [S "invalid repeated '.'"]) ∧
  olpOf "a..b.c" = some ("invalid-obs-local-part", [S "invalid repeated '.'"]) ∧
  olpOf "a.(c).b" = some ("invalid-obs-local-part", [S "invalid repeated '.'"]) ∧
  olpOf "\\.a.b" = some ("invalid-obs-local-part", [S "'\\' character outside of quoted-string/ccontent"]) ∧
  olpOf "a.\\.b" = some ("invalid-obs-local-part", [S "'\\' character outside of quoted-string/ccontent"])

theorem obsLocalRepeatSpec_proven : ObsLocalRepeatSpec := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  intro cfg n v o r h
  rw [getObsLocalPart_eq] at h
  cases hl : obsLocalLoop cfg n v (mkL .obsLocalPart) false with
  | error e => rw [hl] at h; exact absurd h (by simp [bind, Except.bind])
  | ok p =>
    obtain ⟨o0, r0⟩ := p
    obtain ⟨new, hk0, hc, -⟩ := obsLoop_rd cfg n v (mkL .obsLocalPart) false o0 r0 rfl hl
    obtain ⟨ks, ds, rfl⟩ := obsLoop_shape cfg n v _ false o0 r0 ⟨[], [], rfl⟩ hl
    simp only [Tok.kids, Tok.ds, mkL, List.nil_append, List.count_nil, Nat.zero_add] at hk0 hc
    rw [← hk0] at hc
    rw [hl] at h
    simp only [bind, Except.bind, Tok.kids] at h
    by_cases hk : ks.isEmpty = true
    · simp only [hk, ↓reduceIte] at h
      exact absurd h (by simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind])
    · simp only [hk, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      obtain ⟨hk1, hk2⟩ := olpFinish_eq "obs-local-part" ks ds []
      rw [hk1, hk2, List.count_append, List.count_append, hc]
      have e1 : (if olpLead ks = true then [olpLeadD] else []).count rdD = 0 := by
        split <;> decide
      have e2 : (if olpTrail ks = true then [olpTrailD] else []).count rdD = 0 := by
        split <;> decide
      rw [e1, e2]; rfl

def mdD : Defect := invalidHeader (S "missing '.' between words")

/-- The number of "missing '.' between words" defects :1551-1553 adds while building `ks`, read
off the elements: every element that is neither a dot nor a misplaced backslash (a word or CFWS,
the elements the check runs before) counts once when `b`, there is a previous element and it is not
a dot; after an element, `b` is "it is not a dot". -/
def mdCount : Bool → List Tok → Nat
  | _, [] => 0
  | b, t :: ts =>
    if t.ty = "dot" then mdCount false ts
    else if t.ty = "misplaced-special" then mdCount true ts
    else (if b then 1 else 0) + mdCount true ts

/-- `obs_local_part and obs_local_part[-1].token_type != 'dot'` (:1551). -/
def lastND (ks : List Tok) : Bool :=
  match ks.getLast? with
  | some l => l.ty != "dot"
  | none => false

theorem lastND_concat (ks : List Tok) (t : Tok) : lastND (ks ++ [t]) = (t.ty != "dot") := by
  simp [lastND]

theorem count_md_add (ds : List Defect) (d : Defect) (h : d ≠ mdD) :
    (ds ++ [d]).count mdD = ds.count mdD := by
  simp [List.count_append, List.count_singleton]; exact h

theorem olpMissing_md (o : Tok) :
    (olpMissing o).ds.count mdD = o.ds.count mdD + (if lastND o.kids then 1 else 0) := by
  unfold olpMissing lastND
  split
  · rename_i l _
    by_cases hl : (l.ty != "dot") = true
    · simp only [hl, ↓reduceIte]
      cases o <;> simp [Tok.addDefect, Tok.ds, List.count_append, mdD]
    · simp only [hl, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  · rfl

theorem obsLoop_md (cfg : Cfg) : ∀ (n : Nat) (v : Str) (o : Tok) (b : Bool) (o' : Tok) (r : Str),
    o.isList = true → obsLocalLoop cfg n v o b = .ok (o', r) →
    ∃ new, o'.kids = o.kids ++ new ∧ o'.ds.count mdD = o.ds.count mdD + mdCount (lastND o.kids) new
  | 0, _, _, _, _, _, _, h => by simp [obsLocalLoop, throw, throwThe, MonadExceptOf.throw] at h
  | n + 1, [], o, b, o', r, ho, h => by
    simp only [obsLocalLoop, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1]; exact ⟨[], by simp, by simp [mdCount]⟩
  | n + 1, ch :: rest, o, b, o', r, ho, h => by
    simp only [obsLocalLoop] at h
    by_cases h1 : (!(ch == 92 || !isPhraseEnd ch)) = true
    · simp only [h1, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      rw [← h.1]; exact ⟨[], by simp, by simp [mdCount]⟩
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h2 : (ch == 46) = true
      · simp only [h2, ↓reduceIte] at h
        cases b with
        | true =>
          have hA := addD_props o rdD
          have hP := push_props (hA.2.2.trans ho) DOT
          obtain ⟨new, hk, hc⟩ := obsLoop_md cfg n rest ((o.addDefect rdD).push DOT) true o' r hP.2.2 h
          refine ⟨DOT :: new, by rw [hk, hP.1, hA.1]; simp, ?_⟩
          rw [hc, hP.2.1, hA.2.1, count_md_add _ _ (by decide), hP.1, hA.1, lastND_concat]
          simp [mdCount, DOT, VT, Tok.ty]
        | false =>
          have hP := push_props ho DOT
          obtain ⟨new, hk, hc⟩ := obsLoop_md cfg n rest (o.push DOT) true o' r hP.2.2 h
          refine ⟨DOT :: new, by rw [hk, hP.1]; simp, ?_⟩
          rw [hc, hP.2.1, hP.1, lastND_concat]
          simp [mdCount, DOT, VT, Tok.ty]
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
        by_cases h3 : (ch == 92) = true
        · simp only [h3, ↓reduceIte] at h
          have hP := push_props ho (VT [92] "misplaced-special")
          have hA := addD_props (o.push (VT [92] "misplaced-special"))
            (invalidHeader (S "'\\' character outside of quoted-string/ccontent"))
          obtain ⟨new, hk, hc⟩ := obsLoop_md cfg n rest _ false o' r (hA.2.2.trans hP.2.2) h
          refine ⟨VT [92] "misplaced-special" :: new, by rw [hk, hA.1, hP.1]; simp, ?_⟩
          rw [hc, hA.2.1, count_md_add _ _ (by decide), hP.2.1, hA.1, hP.1, lastND_concat]
          simp [mdCount, VT, Tok.ty]
        · simp only [h3, Bool.false_eq_true, ↓reduceIte] at h
          have hM := olpMissing_props o
          have hMd := olpMissing_md o
          cases hw : getWord cfg n (ch :: rest) with
          | ok p =>
            obtain ⟨tok, v⟩ := p
            simp only [hw] at h
            have hP := push_props (hM.2.2.trans ho) tok
            obtain ⟨new, hk, hc⟩ := obsLoop_md cfg n v ((olpMissing o).push tok) false o' r hP.2.2 h
            refine ⟨tok :: new, by rw [hk, hP.1, hM.1]; simp, ?_⟩
            have hty := getWord_ty hw
            have hd : tok.ty ≠ "dot" := by rcases hty with h | h <;> rw [h] <;> decide
            have hms : tok.ty ≠ "misplaced-special" := by rcases hty with h | h <;> rw [h] <;> decide
            have hb : (tok.ty != "dot") = true := by simpa using hd
            rw [hc, hP.2.1, hMd, hP.1, hM.1, lastND_concat, hb]
            simp only [mdCount, hd, hms, ↓reduceIte]
            omega
          | error e =>
            simp only [hw] at h
            by_cases h4 : (e.isHpe && isCfwsLeader ch) = true
            · simp only [h4, ↓reduceIte] at h
              obtain ⟨⟨tok, v⟩, hcw, h⟩ := bind_ok_inv h
              have hP := push_props (hM.2.2.trans ho) tok
              obtain ⟨new, hk, hc⟩ := obsLoop_md cfg n v ((olpMissing o).push tok) b o' r hP.2.2 h
              refine ⟨tok :: new, by rw [hk, hP.1, hM.1]; simp, ?_⟩
              have hty : tok.ty = "cfws" := getCfws_ty hcw
              rw [hc, hP.2.1, hMd, hP.1, hM.1, lastND_concat]
              simp only [mdCount, hty]
              simp; omega
            · simp only [h4, Bool.false_eq_true, ↓reduceIte] at h
              exact absurd h (by simp [throw, throwThe, MonadExceptOf.throw])

/-- `get_obs_local_part`, :1529-1579, the loop's "missing '.' between words" (:1551-1553), for
every `_ew.decode` and every value it parses, at every position: the result carries that defect
exactly once for each word or CFWS element (the elements the check runs before; a dot or a
misplaced backslash is appended without it) whose previous element exists and is not a dot (a word,
CFWS or a misplaced backslash), and never otherwise (docstring: `obs-local-part = word *("." word)`).
On 3.15.2 'a.b c' (elements atom, dot, atom, atom) has one such defect, 'a b c' and 'a.b c.d e'
two, 'a (c) b' one (the comment is the first word's trailing CFWS), '"a"b' one, '\\(c)' and
'a.\\b' the backslash defect then one (after a misplaced backslash), 'a.b.c', 'a.(c)b', '(c)a'
and 'a (c).b' none, 'a.(c)' only the trailing-dot defect (CFWS after a dot). -/
def ObsLocalMissingSpec : Prop :=
  (∀ (cfg : Cfg) (n : Nat) (v : Str) (o : Tok) (r : Str), getObsLocalPart cfg n v = .ok (o, r) →
    o.ds.count mdD = mdCount false o.kids) ∧
  olpOf "a.b c" = some ("invalid-obs-local-part", [S "missing '.' between words"]) ∧
  olpOf "a b c" = some ("invalid-obs-local-part",
    [S "missing '.' between words", S "missing '.' between words"]) ∧
  olpOf "a.b c.d e" = some ("invalid-obs-local-part",
    [S "missing '.' between words", S "missing '.' between words"]) ∧
  olpOf "a (c) b" = some ("invalid-obs-local-part", [S "missing '.' between words"]) ∧
  olpOf "\"a\"b" = some ("invalid-obs-local-part", [S "missing '.' between words"]) ∧
  olpOf "\\(c)" = some ("invalid-obs-local-part",
    [S "'\\' character outside of quoted-string/ccontent", S "missing '.' between words"]) ∧
  olpOf "a.\\b" = some ("invalid-obs-local-part",
    [S "'\\' character outside of quoted-string/ccontent", S "missing '.' between words"]) ∧
  olpOf "a.b.c" = some ("obs-local-part", []) ∧
  olpOf "a.(c)b" = some ("obs-local-part", []) ∧
  olpOf "(c)a" = some ("obs-local-part", []) ∧
  olpOf "a (c).b" = some ("obs-local-part", []) ∧
  olpOf "a.(c)" = some ("invalid-obs-local-part", [S "Invalid trailing '.' in local part"])

theorem obsLocalMissingSpec_proven : ObsLocalMissingSpec := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩
  intro cfg n v o r h
  rw [getObsLocalPart_eq] at h
  cases hl : obsLocalLoop cfg n v (mkL .obsLocalPart) false with
  | error e => rw [hl] at h; exact absurd h (by simp [bind, Except.bind])
  | ok p =>
    obtain ⟨o0, r0⟩ := p
    obtain ⟨new, hk0, hc⟩ := obsLoop_md cfg n v (mkL .obsLocalPart) false o0 r0 rfl hl
    obtain ⟨ks, ds, rfl⟩ := obsLoop_shape cfg n v _ false o0 r0 ⟨[], [], rfl⟩ hl
    simp only [Tok.kids, Tok.ds, mkL, List.nil_append, List.count_nil, Nat.zero_add] at hk0 hc
    rw [← hk0] at hc
    rw [hl] at h
    simp only [bind, Except.bind, Tok.kids] at h
    by_cases hk : ks.isEmpty = true
    · simp only [hk, ↓reduceIte] at h
      exact absurd h (by simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind])
    · simp only [hk, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      obtain ⟨hk1, hk2⟩ := olpFinish_eq "obs-local-part" ks ds []
      rw [hk1, hk2, List.count_append, List.count_append, hc]
      have e1 : (if olpLead ks = true then [olpLeadD] else []).count mdD = 0 := by
        split <;> decide
      have e2 : (if olpTrail ks = true then [olpTrailD] else []).count mdD = 0 := by
        split <;> decide
      rw [e1, e2]; simp [lastND]

/-! ## `AddrSpec.value`, `LocalPart.value` -/

def asValueOf (v : String) : Option Str :=
  match getAddrSpec cfgCaught 100 (S v) with
  | .ok (t, _) => t.value.toOption
  | .error _ => none

/-- `AddrSpec.value`, :556-559, for every element list and fuel: with one or two elements the
value is `self[0].value` unchanged (with one element exactly `self[0].value` of the model's
`Tok.value`); with three or more `self[0].value.rstrip() + self[1].value + self[2].value.lstrip()`
(later elements ignored); empty, IndexError. On 3.15.2 `get_addr_spec('a (c)')[0].value` is 'a '
(the short path keeps the trailing space) and `get_addr_spec('a (c) @ (d) b')[0].value` 'a@b'. -/
def AddrSpecValueSpec : Prop :=
  (∀ (n : Nat) (ty : String) (k : Tok) (ds : List Defect) (a : List (String × AV)),
    valueF (n + 1) (.node .addrSpec ty [k] ds a) = valueF n k) ∧
  (∀ (ty : String) (k : Tok) (ds : List Defect) (a : List (String × AV)),
    (Tok.node .addrSpec ty [k] ds a).value = k.value) ∧
  (∀ (n : Nat) (ty : String) (k k1 : Tok) (ds : List Defect) (a : List (String × AV)),
    valueF (n + 1) (.node .addrSpec ty [k, k1] ds a) = valueF n k) ∧
  (∀ (n : Nat) (ty : String) (k0 k1 k2 : Tok) (ks : List Tok) (ds : List Defect) (a : List (String × AV)),
    valueF (n + 1) (.node .addrSpec ty (k0 :: k1 :: k2 :: ks) ds a) =
      (do let x ← valueF n k0; let y ← valueF n k1; let z ← valueF n k2; pure (rstrip x ++ y ++ lstrip z))) ∧
  (∀ (n : Nat) (ty : String) (ds : List Defect) (a : List (String × AV)),
    valueF (n + 1) (.node .addrSpec ty [] ds a) = .error listIndexError) ∧
  asValueOf "a (c)" = some (S "a ") ∧
  asValueOf "a (c) @ (d) b" = some (S "a@b")

theorem addrSpecValueSpec_proven : AddrSpecValueSpec := by
  refine ⟨fun _ _ _ _ _ => rfl, ?_, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl,
    fun _ _ _ _ => rfl, by decide +kernel, by decide +kernel⟩
  intro ty k ds a
  show valueF (sizeL [k] + 1 + 1) _ = valueF (k.size + 1) k
  simp [sizeL, valueF]

/-- `get_local_part(v)[0]`: `LocalPart.value` and `Tok.value` of it. -/
def lpValuesOf (v : String) : Option (Option Str × Option Str) :=
  match getLocalPart cfgCaught 100 (S v) with
  | .ok (t, _) => some ((localPartValue t.kids).toOption, t.value.toOption)
  | .error _ => none

/-- A fold over `[CFWS] bare [CFWS]` whose step gives ' ' for a CFWS and `q` for the bare string. -/
theorem fold_qs (f : Str → Tok → EPy Str) {pre post : List Tok} (b : Tok) (q : Str)
    (hpre : CfwsOpt pre) (hpost : CfwsOpt post)
    (hc : ∀ acc ks ds a, f acc (.node .cfws "cfws" ks ds a) = .ok (acc ++ [32]))
    (hb : ∀ acc, f acc b = .ok (acc ++ q)) :
    (do let init ← pre.foldlM f []; (b :: post).foldlM f init) = (.ok (spOf pre ++ q ++ spOf post) : EPy Str) := by
  rcases hpre with rfl | ⟨ks, ds, a, rfl⟩ <;> rcases hpost with rfl | ⟨ks', ds', a', rfl⟩ <;>
    simp [List.foldlM_cons, hc, hb, spOf, bind, Except.bind, pure, Except.pure]

/-- A `QuotedString` of the grammar's shape: `[CFWS] bare-quoted-string [CFWS]`. -/
def qsNode (pre bks post : List Tok) (bds qds : List Defect) (ba qa : List (String × AV)) : Tok :=
  .node .quotedString "quoted-string" (pre ++ .node .bareQuotedString "bare-quoted-string" bks bds ba :: post) qds qa

/-- `LocalPart.value`, :633-637, for every local part whose first element is a `QuotedString` of
the grammar's shape (an optional CFWS, a bare quoted string, an optional CFWS; docstring
:1281-1283), whatever the bare string holds and whatever follows: the value is
`self[0].quoted_value`, the quoted text (`quote_string` of the content) with each CFWS as one space
(not `quote_string(content)` alone), and `Tok.value`'s `LocalPart` branch, which every enclosing
value uses, gives the same at every fuel. A first element of type 'quoted-string' of a class
without `quoted_value` raises `AttributeError`; any other first element gives its own `.value`.
Every branch of :634-637 for every input: an empty local part raises `IndexError` (`self[0]`),
both through `LocalPart.value` and through `Tok.value`'s `LocalPart` branch; a first element of
type 'quoted-string' of class `QuotedString` or `BareQuotedString` gives its `quoted_value`
whatever it holds (`quotedValue`, :257-264), so a 'quoted-string' first element never falls to
`.value`.
On 3.15.2 `get_local_part(' "a b" (c)')[0].value` is ' "a b" ', of '(c) "a" ' ' "a" ', of '"a"'
'"a"'; `LocalPart().value` raises `IndexError('list index out of range')`. -/
def LocalPartValueSpec : Prop :=
  (∀ (ty : String) (pre post bks rest : List Tok) (bds qds ds : List Defect) (ba qa a : List (String × AV)),
    CfwsOpt pre → CfwsOpt post →
    localPartValue (qsNode pre bks post bds qds ba qa :: rest) = .ok (spOf pre ++ quoteString (strs bks) ++ spOf post) ∧
    ∀ m, valueF (m + 2) (.node .localPart ty (qsNode pre bks post bds qds ba qa :: rest) ds a) =
      localPartValue (qsNode pre bks post bds qds ba qa :: rest)) ∧
  (∀ (c : LC) (ks rest : List Tok) (ds : List Defect) (a : List (String × AV)),
    c ≠ .quotedString → c ≠ .bareQuotedString →
    localPartValue (.node c "quoted-string" ks ds a :: rest) = .error (attrErr c.name "quoted_value")) ∧
  (∀ (k : Tok) (rest : List Tok), k.ty ≠ "quoted-string" → localPartValue (k :: rest) = k.value) ∧
  (∀ (c : LC) (qs rest : List Tok) (ds : List Defect) (a : List (String × AV)),
    (c = .quotedString ∨ c = .bareQuotedString) →
    localPartValue (.node c "quoted-string" qs ds a :: rest) = quotedValue qs) ∧
  localPartValue [] = .error listIndexError ∧
  (∀ (m : Nat) (ty : String) (ds : List Defect) (a : List (String × AV)),
    valueF (m + 1) (.node .localPart ty [] ds a) = .error listIndexError) ∧
  lpValuesOf " \"a b\" (c)" = some (some (S " \"a b\" "), some (S " \"a b\" ")) ∧
  lpValuesOf "(c) \"a\" " = some (some (S " \"a\" "), some (S " \"a\" ")) ∧
  lpValuesOf "\"a\"" = some (some (S "\"a\""), some (S "\"a\""))

theorem localPartValueSpec_proven : LocalPartValueSpec := by
  refine ⟨?_, ?_, ?_, ?_, rfl, fun _ _ _ _ => rfl, by decide +kernel, by decide +kernel,
    by decide +kernel⟩
  · intro ty pre post bks rest bds qds ds ba qa a hpre hpost
    have hq := (quotedStringSpec_proven.1 "quoted-string" pre post bks bds qds ba qa hpre hpost).1
    refine ⟨?_, fun m => ?_⟩
    · simp only [qsNode, localPartValue, Tok.ty, beq_self_eq_true, ↓reduceIte]; exact hq
    · simp only [qsNode, localPartValue, Tok.ty, beq_self_eq_true, ↓reduceIte, Tok.kids]
      rw [hq]
      simp only [valueF, Tok.ty, beq_self_eq_true, ↓reduceIte, Tok.kids, List.foldlM_append]
      exact fold_qs _ _ _ hpre hpost
        (fun acc ks ds a => by simp [Tok.ty, valueF, pure, Except.pure, bind, Except.bind])
        (fun acc => by simp [Tok.ty, Tok.str, pure, Except.pure, bind, Except.bind])
  · intro c ks rest ds a h1 h2
    cases c <;> first | exact absurd rfl h1 | exact absurd rfl h2 | rfl
  · intro k rest hk
    have : (k.ty == "quoted-string") = false := by simpa using hk
    simp [localPartValue, this]
  · intro c qs rest ds a h
    rcases h with rfl | rfl <;> rfl

/-- `get_obs_local_part` (:1529-1579): `ObsLocalPartSpec` (shape, type, the empty-loop message,
the loop's defects through runs), `ObsLocalEdgeSpec` (both edge checks for every value) and the
edge runs, `ObsLocalRepeatSpec` ("invalid repeated '.'" for every value) and `ObsLocalMissingSpec`
("missing '.' between words" for every value, at every position). -/
def ObsLocalPartFull : Prop :=
  ObsLocalPartSpec ∧ ObsLocalEdgeSpec ∧ ObsLocalEdgeRuns ∧ ObsLocalRepeatSpec ∧ ObsLocalMissingSpec

theorem obsLocalPartFull_proven : ObsLocalPartFull :=
  ⟨obsLocalPartSpec_proven, obsLocalEdgeSpec_proven, obsLocalEdgeRuns_proven, obsLocalRepeatSpec_proven,
    obsLocalMissingSpec_proven⟩

end PyLean.TextLibs.Email
