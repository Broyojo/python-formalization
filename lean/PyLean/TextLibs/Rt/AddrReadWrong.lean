import PyLean.TextLibs.Rt.AddrReal

/-! Wrong versions of the methods of `AddrlistClass`, each with a text for which its result is another one. -/

set_option linter.unusedVariables false
namespace PyLean.TextLibs.Rt.Adr

open PyLean PyLean.JsonMod PyLean.JsonMod.Any PyLean.TextLibs.Gp PyLean.TextLibs.Ck PyLean.TextLibs.Em
open PyLean.JsonMod.DecObj (JM Exn Out Then raise lift bind_run pure_run raise_run ite_run)

local macro "no" h:term : term => `(absurd $h (by decide +kernel))
/-- The parser with some methods in `M` that are not the ones of the module, and with other attributes or operators, `T`. -/
abbrev Other := Nat → XWorld Ps V → String → List V → Option (JM Ps V V)
def wW (T : XWorld Ps V → XWorld Ps V) (M : Other) (F : Nat) : Nat → XWorld Ps V
  | 0 => adAt fun _ _ => raise .fuel
  | n + 1 => T (adAt fun name a => (M F (wW T M F n) name a).getD (methods F (wW T M F n) name a))
def bad (T : XWorld Ps V → XWorld Ps V) (M : Other) (name : String) : Meth := fun F n a => (M F (wW T M F n) name a).getD (methods F (wW T M F n) name a)
def none_ : Other := fun _ _ _ _ => none
def attr (k : String) (t : String) (W : XWorld Ps V) : XWorld Ps V := { W with getattr := fun o n => if n = k ∧ o = me then pure (.str (cs t)) else W.getattr o n }
/-- Another body for one method -/
def meth (name : String) (f : Nat → XWorld Ps V → List V → JM Ps V V) : Other := fun F W n a => if n = name then some (f F W a) else none
/-- What is there after the method, changed: by the value and the parser before and after it -/
def after (name : String) (g : Ps → V → Ps → V × Ps) : Other := meth name fun F W a s => match methods F W name a s with
  | (.ok v, s') => let r := g s v s'; (.ok r.1, r.2)
  | r => r

/-- Value, rest and comments -/
def seen (o : Out Ps V V) : Option (V × PStr × List V) := match o with | (.ok v, s) => some (v, rest s, comments s) | _ => none
def seen2 (o : Out Ps V V) : Option (V × PStr) := match o with | (.ok v, s) => some (v, rest s) | _ => none
theorem Leaves.seen {s o v r k} (h : Leaves s o v r k) : seen o = some (v, r, comments s ++ strs k) := by
  obtain ⟨s', rfl, _, e, c⟩ := h; simp [Adr.seen, e, c]
def st (t : String) : Ps := { field := cs t }
theorem fits (t : String) (h : (cs t).length ≤ 29) : Fits 60 600 (st t) :=
  ⟨by show ((cs t).length : Int) ≤ ssizeMax; unfold ssizeMax; omega, by show 2 * (cs t).length + 2 ≤ 60; omega, by show 20 * (cs t).length + 6 ≤ 600; omega, Int.le_refl _, show 0 < 1 by decide⟩
theorem rest_st (t : String) : rest (st t) = cs t := rfl

theorem atom_at {f : Meth} (h : AtomLaw f) (t a r : String) (ht : (cs t).length ≤ 29) (e : cs t = cs a ++ cs r) (f1 : ∀ c ∈ cs a, c ∉ cs "()<>@,:;.\"[] \t\r\n") (f2 : ((cs r).take 1).all (cs "()<>@,:;.\"[] \t\r\n").contains) :
    seen (f 60 600 [] (st t)) = some (.str (cs a), cs r, []) := by
  have st' : Stops (cs "()<>@,:;.\"[] \t\r\n") (cs r) := fun c u q => by
    rw [q] at f2; simpa using f2
  exact ((h 60 600 _ (fits t ht) (cs a) (cs r)).2 e f1 st').seen
/-- The end character is read too -/
def oneMore (_ : Ps) (v : V) (s : Ps) : V × Ps := match v with | .str t => (.str (t ++ (rest s).take 1), { s with pos := s.pos + 1 }) | v => (v, s)
theorem atom_wrong : ¬AtomLaw (bad (attr "atomends" "()<>@,:;\"[] \t\r\n") none_ "getatom") ∧ ¬AtomLaw (bad (attr "atomends" "()<>,:;.\"[] \t\r\n") none_ "getatom") ∧ ¬AtomLaw (bad id (after "getatom" oneMore) "getatom") ∧
    ¬AtomLaw (bad id (meth "getatom" fun F W _ => getatomP F W (me, .none)) "getatom") := by
  refine ⟨fun h => no atom_at h "a.b" "a" ".b" (by decide) (by decide) (by decide) (by decide), fun h => no atom_at h "a@b" "a" "@b" (by decide) (by decide) (by decide) (by decide),
    fun h => no atom_at h "a b" "a" " b" (by decide) (by decide) (by decide) (by decide), fun h => ?_⟩
  -- the argument is not looked at
  have := ((h 60 600 _ (fits "a.b@" (by decide)) (cs "a.b") (cs "@")).1 (cs "@") (by decide) (by decide) (fun c u q => by cases q; decide)).seen
  exact no this

/-- `delimPass` with mistakes: the backslash stays; the closing character is not passed; a comment inside keeps its parentheses. -/
def delimBad (keep stay par : Bool) (F : Nat) (W : XWorld Ps V) (a : List V) : JM Ps V V := match a with
  | [b, e, n] => do
    if ← cmpB W "!=" (← cur W me) b then return W.str [] else
    adv W me
    let l ← whileX (fun (v : List V × Bool) => do
      if ← posCmp W "<" me then
        if v.2 then let x ← cur W me; adv W me; return .inl (v.1 ++ [x], false)
        else if ← curIn W me e then (if stay then return .inr v.1 else do adv W me; return .inr v.1)
        else if ← (do if ← W.truth n then isCh W me "(" else pure false) then
          let t ← self1 W me "getcomment"
          return .inl (v.1 ++ if par then [W.str [40], t, W.str [41]] else [t], false)
        else if ← isCh W me "\\" then adv W me; return .inl (if keep then v.1 ++ [W.str [92]] else v.1, true)
        else let x ← cur W me; adv W me; return .inl (v.1 ++ [x], false)
      else return .inr v.1 : List V × Bool → JM Ps V ((List V × Bool) ⊕ List V)) F ([W.str []], false)
    joinE W l
  | _ => raise .fuel
/-- `getdelimited` with other arguments -/
def swapArgs (g : List V → List V) : Other := meth "getdelimited" fun F W a => methods F W "getdelimited" (g a)

theorem delim_at {f : Meth} (h : DelimLaw f) (b c : Nat) (e : String) (nest : Bool) (t : String) (u : PStr) (ht : (cs t).length ≤ 29) (er : cs t = c :: u) (h1 : 92 ∉ cs e) (h2 : 40 ∉ cs e) :
    seen (f 60 600 [.str [b], .str (cs e), .bool nest] (st t)) = seen (real "getdelimited" 60 600 [.str [b], .str (cs e), .bool nest] (st t)) := by
  have g := fits t ht
  by_cases hc : c = b
  · obtain ⟨v, r, d⟩ := frag_total _ (cs e) nest u h1 h2 (Nat.le_refl _)
    exact ((h 60 600 _ g b _ nest c u er).1 v r hc d).seen.trans ((delimReal_proven.1 60 600 _ g b _ nest c u er).1 v r hc d).seen.symm
  · exact ((h 60 600 _ g b _ nest c u er).2 hc).seen.trans ((delimReal_proven.1 60 600 _ g b _ nest c u er).2 hc).seen.symm
theorem delim_wrong : ¬DelimLaw (bad id (meth "getdelimited" (delimBad true false false)) "getdelimited") ∧ ¬DelimLaw (bad id (meth "getdelimited" (delimBad false true false)) "getdelimited") ∧
    ¬DelimLaw (bad id (meth "getdelimited" (delimBad false false true)) "getdelimited") ∧ ¬DelimLaw (bad id (swapArgs fun a => a.take 2 ++ [.bool true]) "getdelimited") :=
  ⟨fun h => no delim_at h 34 34 "\"" false "\"a\\\"b\"" _ (by decide) rfl (by decide) (by decide), fun h => no delim_at h 34 34 "\"" false "\"a\"" _ (by decide) rfl (by decide) (by decide),
    fun h => no delim_at h 40 40 ")" true "(a(b))" _ (by decide) rfl (by decide) (by decide), fun h => no delim_at h 34 34 "\"" false "\"a(b)\"" _ (by decide) rfl (by decide) (by decide)⟩

theorem quote_at {f : Meth} (h : QuoteLaw f) (t : String) (u : PStr) (ht : (cs t).length ≤ 29) (er : cs t = 34 :: u) : seen (f 60 600 [] (st t)) = seen (real "getquote" 60 600 [] (st t)) := by
  obtain ⟨v, r, d⟩ := quoted_total u
  exact ((h 60 600 _ (fits t ht)).1 u v r er d).seen.trans ((quoteReal_proven.1 60 600 _ (fits t ht)).1 u v r er d).seen.symm
/-- Parentheses begin a comment in it; a CR does not end it; the backslashes stay -/
theorem quote_wrong : ¬QuoteLaw (bad id (swapArgs fun a => a.take 2 ++ [.bool true]) "getquote") ∧ ¬QuoteLaw (bad id (swapArgs fun a => a.set 1 (.str [34])) "getquote") ∧
    ¬QuoteLaw (bad id (meth "getdelimited" (delimBad true false false)) "getquote") :=
  ⟨fun h => no quote_at h "\"a(b)\"" _ (by decide) rfl, fun h => no quote_at h "\"a\rb\"" _ (by decide) rfl, fun h => no quote_at h "\"a\\\"b\"" _ (by decide) rfl⟩
theorem comment_at {f : Meth} (h : CommentLaw f) (t : String) (u : PStr) (ht : (cs t).length ≤ 29) (er : cs t = 40 :: u) : seen (f 60 600 [] (st t)) = seen (real "getcomment" 60 600 [] (st t)) := by
  obtain ⟨v, r, d⟩ := paren_total u
  exact ((h 60 600 _ (fits t ht)).1 u v r er d).seen.trans ((commentReal_proven.1 60 600 _ (fits t ht)).1 u v r er d).seen.symm
/-- The first `)` ends it, also that of a comment inside; a CR does not end it; the parentheses inside stay -/
theorem comment_wrong : ¬CommentLaw (bad id (swapArgs fun a => a.take 2 ++ [.bool false]) "getcomment") ∧ ¬CommentLaw (bad id (swapArgs fun a => a.set 1 (.str [41])) "getcomment") ∧
    ¬CommentLaw (bad id (meth "getdelimited" (delimBad false false true)) "getcomment") :=
  ⟨fun h => no comment_at h "(a(b)c)" _ (by decide) rfl, fun h => no comment_at h "(a\rb)" _ (by decide) rfl, fun h => no comment_at h "(a(b)c)" _ (by decide) rfl⟩
theorem literal_at {f : Meth} (h : LiteralLaw f) (t : String) (u : PStr) (ht : (cs t).length ≤ 29) (er : cs t = 91 :: u) : seen (f 60 600 [] (st t)) = seen (real "getdomainliteral" 60 600 [] (st t)) := by
  obtain ⟨v, r, d⟩ := literal_total u
  exact ((h 60 600 _ (fits t ht)).1 u v r er d).seen.trans ((literalReal_proven.1 60 600 _ (fits t ht)).1 u v r er d).seen.symm
/-- Without the brackets; parentheses begin a comment in it; the closing bracket is left -/
theorem literal_wrong : ¬LiteralLaw (bad id (meth "getdomainliteral" fun F W _ => W.op (.meth "getdelimited") [me, .str [91], .str (cs "]\r"), .bool false]) "getdomainliteral") ∧
    ¬LiteralLaw (bad id (swapArgs fun a => a.take 2 ++ [.bool true]) "getdomainliteral") ∧ ¬LiteralLaw (bad id (meth "getdelimited" (delimBad false true false)) "getdomainliteral") :=
  ⟨fun h => no literal_at h "[1.2]" _ (by decide) rfl, fun h => no literal_at h "[1(2)]" _ (by decide) rfl, fun h => no literal_at h "[1.2]" _ (by decide) rfl⟩

theorem next_at {f : Meth} (h : NextLaw f) (t : String) (ht : (cs t).length ≤ 29) : seen (f 60 600 [] (st t)) = seen (real "gotonext" 60 600 [] (st t)) := by
  obtain ⟨b, k, r, d⟩ := skip_total (cs t)
  exact (h 60 600 _ (fits t ht) b k r d).seen.trans (nextReal_proven.1 60 600 _ (fits t ht) b k r d).seen.symm
/-- The comments are not kept; no blank is given; a tab ends it; a line end is given too -/
def forget (s : Ps) (v : V) (s' : Ps) : V × Ps := (v, { s' with heap := s.heap })
theorem next_wrong : ¬NextLaw (bad id (after "gotonext" forget) "gotonext") ∧ ¬NextLaw (bad id (after "gotonext" fun _ _ s => (.str [], s)) "gotonext") ∧
    ¬NextLaw (bad id (after "gotonext" fun s v s' => if (rest s).contains 9 then (v, s) else (v, s')) "gotonext") ∧
    ¬NextLaw (bad id (after "gotonext" fun s v s' => if (rest s).contains 40 then (v, s') else (.str ((rest s).take ((rest s).length - (rest s').length)), s')) "gotonext") :=
  ⟨fun h => no next_at h " (c) a" (by decide), fun h => no next_at h "  a" (by decide), fun h => no next_at h " \ta" (by decide), fun h => no next_at h "\r\n a" (by decide)⟩
theorem phrase_at {f : Meth} (h : PhraseLaw f) (t : String) (ht : (cs t).length ≤ 29) : seen (f 60 600 [] (st t)) = seen (real "getphraselist" 60 600 [] (st t)) := by
  obtain ⟨b, k, r, d⟩ := words_total (cs t)
  exact (h 60 600 _ (fits t ht) b k r d).seen.trans (phraseReal_proven.1 60 600 _ (fits t ht) b k r d).seen.symm
/-- A dot ends the phrase; the backslashes of a quoted word stay; the comments are not kept -/
theorem phrase_wrong : ¬PhraseLaw (bad (attr "phraseends" "()<>@,:;.\"[] \t\r\n") none_ "getphraselist") ∧ ¬PhraseLaw (bad id (meth "getdelimited" (delimBad true false false)) "getphraselist") ∧
    ¬PhraseLaw (bad id (after "getphraselist" forget) "getphraselist") :=
  ⟨fun h => no phrase_at h "J. Doe <" (by decide), fun h => no phrase_at h "\"a\\\"b\" c<" (by decide), fun h => no phrase_at h "a (b) c<" (by decide)⟩
theorem domain_at {f : Meth} (h : DomainLaw f) (t : String) (ht : (cs t).length ≤ 29) : seen (f 60 600 [] (st t)) = seen (real "getdomain" 60 600 [] (st t)) := by
  obtain ⟨b, k, r, d⟩ := domain_total (cs t)
  exact (h 60 600 _ (fits t ht) b k r d).seen.trans (domainReal_proven.1 60 600 _ (fits t ht) b k r d).seen.symm
/-- A second `@` only ends the domain; a blank ends it; a literal loses its brackets; the comments are not kept -/
theorem domain_wrong : ¬DomainLaw (bad id (after "getdomain" fun s v s' => if (rest s').head? = some 64 then (.str ((rest s).takeWhile (· ≠ 64)), s') else (v, s')) "getdomain") ∧
    ¬DomainLaw (bad (attr "LWS" "") none_ "getdomain") ∧ ¬DomainLaw (bad id (meth "getdomainliteral" fun F W _ => W.op (.meth "getdelimited") [me, .str [91], .str (cs "]\r"), .bool false]) "getdomain") ∧
    ¬DomainLaw (bad id (after "getdomain" forget) "getdomain") :=
  ⟨fun h => no domain_at h "b@c" (by decide), fun h => no domain_at h "b .c" (by decide), fun h => no domain_at h "[1.2]" (by decide), fun h => no domain_at h "b(x)" (by decide)⟩

theorem tame (t : String) (h : (cs t).all fun c => !UnicodeObj.isSpace c || (cs " \t\r\n").contains c) : Tame (cs t) := fun c m e => by
  have := List.all_eq_true.1 h c m; rw [e] at this; simpa using this
theorem spec_at {f : Meth} (h : SpecLaw f) (t : String) (ht : (cs t).length ≤ 29) (q : (cs t).all fun c => !UnicodeObj.isSpace c || (cs " \t\r\n").contains c) :
    seen (f 60 600 [] (st t)) = seen (real "getaddrspec" 60 600 [] (st t)) := by
  obtain ⟨b, k, r, d⟩ := specReal_proven.2 (cs t) (tame t q)
  exact (h 60 600 _ (fits t ht) b k r d).seen.trans (specReal_proven.1 60 600 _ (fits t ht) b k r d).seen.symm
/-- A quoted local part is not quoted again; blanks beside a dot stay; an address without a domain is `a@` -/
theorem spec_wrong : ¬SpecLaw (bad (fun W => { W with call := fun f a => match f, a with | .glob "quote", [v] => pure v | _, _ => W.call f a }) none_ "getaddrspec") ∧
    ¬SpecLaw (bad (fun W => { W with op := fun o a => match o, a with | .meth "strip", _ => pure (.str [1]) | _, _ => W.op o a }) none_ "getaddrspec") ∧
    ¬SpecLaw (bad (fun W => { W with truth := fun _ => pure true }) none_ "getaddrspec") :=
  ⟨fun h => no spec_at h "\"a\\\"\"@b" (by decide) (by decide +kernel), fun h => no spec_at h "a .c@b" (by decide) (by decide +kernel), fun h => no spec_at h "a@>" (by decide) (by decide +kernel)⟩
theorem route_at {f : Meth} (h : RouteLaw f) (t : String) (u : PStr) (ht : (cs t).length ≤ 29) (er : cs t = 60 :: u) (q : (cs t).all fun c => !UnicodeObj.isSpace c || (cs " \t\r\n").contains c) :
    seen (f 60 600 [] (st t)) = seen (real "getrouteaddr" 60 600 [] (st t)) := by
  obtain ⟨b, k, v, d⟩ := skip_total u
  have qu : Tame u := (tame t q).of (er ▸ List.suffix_cons _ _)
  obtain ⟨a, k2, r, R⟩ := routeReal_proven.2 v (qu.of d.suf)
  exact ((h 60 600 _ (fits t ht)).1 u b k v a k2 r er d R).seen.trans ((routeReal_proven.1 60 600 _ (fits t ht)).1 u b k v a k2 r er d R).seen.symm
/-- The `>` is left; `<>` gives None; the comments are not kept; the colon ends the search, so that a route gives no address -/
theorem route_wrong : ¬RouteLaw (bad id (after "getrouteaddr" fun _ v s => (v, { s with pos := s.pos - 1 })) "getrouteaddr") ∧
    ¬RouteLaw (bad id (after "getrouteaddr" fun _ v s => (if v = .str [] then .none else v, s)) "getrouteaddr") ∧ ¬RouteLaw (bad id (after "getrouteaddr" forget) "getrouteaddr") ∧
    ¬RouteLaw (bad id (after "getrouteaddr" fun s v s' => if (rest s).contains 58 then (.str [], s') else (v, s')) "getrouteaddr") :=
  ⟨fun h => no route_at h "<a@b>" _ (by decide) rfl (by decide +kernel), fun h => no route_at h "<>" _ (by decide) rfl (by decide +kernel), fun h => no route_at h "<(c)a@b>" _ (by decide) rfl (by decide +kernel),
    fun h => no route_at h "<@r:a@b>" _ (by decide) rfl (by decide +kernel)⟩

theorem address_at {f : Meth} (h : AddressLaw f) (t : String) (ht : (cs t).length ≤ 29) (q : (cs t).all fun c => !UnicodeObj.isSpace c || (cs " \t\r\n").contains c) :
    seen2 (f 60 600 [] (st t)) = seen2 (real "getaddress" 60 600 [] (st t)) := by
  obtain ⟨m, r, A⟩ := addressReal_proven.2 (cs t) (tame t q)
  obtain ⟨s1, e1, _, r1⟩ := h 60 600 _ (fits t ht) m r A
  obtain ⟨s2, e2, _, r2⟩ := addressReal_proven.1 60 600 _ (fits t ht) m r A
  rw [e1, e2]; simp [seen2, r1, r2]
/-- The words of the name without blanks between them -/
def tight (W : XWorld Ps V) : XWorld Ps V := { W with op := fun o a => match o, a with | .meth "join", [.str [32], x] => W.op o [.str [], x] | _, _ => W.op o a }
/-- The comments without parentheses -/
def bare (W : XWorld Ps V) : XWorld Ps V := { W with str := fun t => if t = cs " (" then .str [32] else if t = cs ")" then .str [] else .str t }
/-- Without a domain the last word is the address, not the first -/
def lastWord (W : XWorld Ps V) : XWorld Ps V := { W with op := fun o a => match o, a with | .item, [.list l, .int 0] => pure (l.items.getLast?.getD .none) | _, _ => W.op o a }
theorem address_wrong : ¬AddressLaw (bad tight none_ "getaddress") ∧ ¬AddressLaw (bad bare none_ "getaddress") ∧ ¬AddressLaw (bad lastWord none_ "getaddress") ∧
    ¬AddressLaw (bad id (after "getaddress" fun s v s' => if (s.field.getD (s'.pos.toNat - 1) 0) = 44 then (v, { s' with pos := s'.pos - 1 }) else (v, s')) "getaddress") :=
  ⟨fun h => no address_at h "A B <a@b>" (by decide) (by decide +kernel), fun h => no address_at h "A (x) <a@b>" (by decide) (by decide +kernel), fun h => no address_at h "a b, c" (by decide) (by decide +kernel),
    fun h => no address_at h "a@b, c" (by decide) (by decide +kernel)⟩
theorem list_at {f : Meth} (h : ListLaw f) (t : String) (ht : (cs t).length ≤ 29) (q : (cs t).all fun c => !UnicodeObj.isSpace c || (cs " \t\r\n").contains c) :
    seen2 (f 60 600 [] (st t)) = seen2 (real "getaddrlist" 60 600 [] (st t)) := by
  obtain ⟨m, L⟩ := listReal_proven.2 (cs t) (tame t q)
  obtain ⟨s1, e1, _, r1⟩ := h 60 600 _ (fits t ht) m L
  obtain ⟨s2, e2, _, r2⟩ := listReal_proven.1 60 600 _ (fits t ht) m L
  rw [e1, e2]; simp [seen2, r1, r2]
/-- What gives no address is left out; only the first address is read; a group counts as one address -/
theorem list_wrong : ¬ListLaw (bad id (after "getaddrlist" fun _ v s => (match v with | .list l => .list (.chain (l.items.filter fun x => x ≠ .tup (.chain [.str [], .str []]))) | v => v, s)) "getaddrlist") ∧
    ¬ListLaw (bad id (meth "getaddrlist" fun F W _ => self1 W me "getaddress") "getaddrlist") ∧
    ¬ListLaw (bad id (after "getaddress" fun s v s' => if (rest s).contains 58 then (match v with | .list l => .list (.chain (l.items.take 1)) | v => v, s') else (v, s')) "getaddrlist") :=
  ⟨fun h => no list_at h "a@b,,c@d" (by decide) (by decide +kernel), fun h => no list_at h "a@b,c@d" (by decide) (by decide +kernel), fun h => no list_at h "g:a@b,c@d;" (by decide) (by decide +kernel)⟩
end PyLean.TextLibs.Rt.Adr
