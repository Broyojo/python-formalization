import PyLean.CoreLibs.ValMod.Host

/-!
`strip_quotes`, `unmatched`, the functions of a request and `escape_path` of Lib/http/cookiejar.py on actual values.

A request is an object with its URL (`get_full_url()` gives it), its `host`, its `origin_req_host` and the value of its header Host, if it has one. `urlparse` and `urlsplit` are the project's model of urllib.parse (TextLibs/UrlModel.lean), for every result `nf` of `unicodedata.normalize('NFKC', _)` and `ip` of `ipaddress.ip_address`, which decide only whether a host is refused. `quote` is the model there too.
-/

namespace PyLean.CoreLibs.ValMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.NetMod
open PyLean.CoreLibs.Cli (raise cs bind_run pure_run raise_run)

variable {U : Type}

/-! ### strip_quotes, unmatched -/

theorem isPre1 (c : Nat) (t : T) : List.isPrefixOf [c] t = decide (t.head? = some c) := by
  cases t with
  | nil => rfl
  | cons d t => by_cases h : d = c
                · subst h; simp
                · simp [List.isPrefixOf, h, beq_eq_false_iff_ne.2 (Ne.symm h)]
theorem isSuf1 (c : Nat) (t : T) : List.isSuffixOf [c] t = decide (t.getLast? = some c) := by
  unfold List.isSuffixOf; rw [show [c].reverse = [c] from rfl, isPre1, List.head?_reverse]
/-- The text without a quotation mark at its start, and without one at the end of what is left -/
def Stripped (t r : T) : Prop := ∃ a b, t = a ++ r ++ b ∧ (a = [34] ∨ a = [] ∧ t.head? ≠ some 34) ∧ (b = [34] ∨ b = [] ∧ r.getLast? ≠ some 34)
def unq (t : T) : T := let u := if t.head? = some 34 then t.tail else t; if u.getLast? = some 34 then u.dropLast else u
theorem unq_is (t : T) : Stripped t (unq t) := by
  have key : ∀ u : T, ∃ b, u = (if u.getLast? = some 34 then u.dropLast else u) ++ b ∧ (b = [34] ∨ b = [] ∧ (if u.getLast? = some 34 then u.dropLast else u).getLast? ≠ some 34) := by
    intro u; by_cases h : u.getLast? = some 34
    · obtain ⟨v, rfl⟩ := List.getLast?_eq_some_iff.1 h; exact ⟨[34], by simp, .inl rfl⟩
    · exact ⟨[], by simp [h], .inr ⟨rfl, by simpa [h] using h⟩⟩
  unfold unq
  by_cases h : t.head? = some 34
  · cases t with
    | nil => cases h
    | cons c t => cases h
                  obtain ⟨b, h1, h2⟩ := key t
                  refine ⟨[34], b, ?_, .inl rfl, ?_⟩
                  · simp only [List.head?_cons, ite_true, List.tail_cons]; conv => lhs; rw [h1]
                    simp
                  · simpa using h2
  · obtain ⟨b, h1, h2⟩ := key t
    refine ⟨[], b, ?_, .inr ⟨rfl, h⟩, ?_⟩
    · simp only [h, ite_false, List.nil_append]; exact h1
    · simpa only [h, ite_false] using h2
theorem quote_cs : cs "\"" = [34] := rfl
theorem take_last (t : T) : t.take (bound t.length (-1)) = t.dropLast := by
  unfold bound; rw [ite_eq_right (by omega), List.dropLast_eq_take]; congr 1; omega
theorem drop_one (t : T) : t.drop (bound t.length 1) = t.tail := by
  cases t with
  | nil => simp
  | cons c t => exact bound_tail _ _ _
theorem stripQuotes_v (s : U) (t : T) : stripQuotes W0 (.str t) s = (.ok (.str (unq t)), s) := by
  unfold stripQuotes unq
  run [quote_cs, isPre1]
  by_cases h : t.head? = some 34
  · run [h, drop_one, isSuf1, take_last, decide_true, ite_true]
    by_cases h2 : t.tail.getLast? = some 34 <;> simp [h2]
  · run [h, isSuf1, take_last, decide_false, ite_false]
    by_cases h2 : t.getLast? = some 34 <;> simp [h2]

/-- `match.span(0)` and `match.group(i)` -/
def matT (n : String) (a : List V) : Option (M U V V) := match n, a with
  | "_.span(_)", [.mat _ i j _, .int 0] => some (pure (.tup [.int i, .int j]))
  | "_.group(_)", [.mat _ _ _ g, .int 1] => some (match g with | v :: _ => pure v | _ => unmodelled)
  | "'%%%s' % _", [.str t] => some (pure (.str (37 :: t)))
  | _, _ => none
table matT
/-- `match.string` -/
abbrev Wm : World U V := { vW (also matT txt) cmps with attr := fun n v => match n, v with | "string", .mat t _ _ _ => pure (.str t) | _, _ => unmodelled }
theorem unmatched_v (s : U) (a m b : T) (g : List V) : unmatched Wm (.mat (a ++ m ++ b) a.length (a.length + m.length) g) s = (.ok (.str (a ++ b)), s) := by
  have h1 : bound (a ++ m ++ b).length ((a.length : Nat) : Int) = a.length := by unfold bound; rw [ite_eq_left (by omega)]; simp
  have h2 : bound (a ++ m ++ b).length ((a.length + m.length : Nat) : Int) = a.length + m.length := by unfold bound; rw [ite_eq_left (by omega)]; simp; omega
  unfold unmatched
  simp only [Wm]
  run [h1, h2]
  simp [List.append_assoc]
theorem upperChar_v (s : U) (t m : T) (i j : Nat) (g : List V) : uppercaseEscapedChar Wm (.mat m i j (.str t :: g)) s = (.ok (.str (37 :: upper t)), s) := by
  unfold uppercaseEscapedChar
  run []

/-! ### escape_path -/

/-- `HTTP_PATH_SAFE` -/
def pathSafe : T := cs "%/;:@&=+$,!~*'()"
def isHex (c : Nat) : Bool := TextLibs.Url.isHex c
def upH (c : Nat) : Nat := UnicodeObj.pyToUpper c
/-- `ESCAPED_CHAR_RE.sub(f, t)` for `%([0-9a-fA-F][0-9a-fA-F])`: from left to right, `f` gives the text for each match. -/
def subEsc (f : V → M U V V) : T → M U V T
  | [] => pure []
  | c :: r => match r with
    | a :: b :: r' => if c = 37 ∧ isHex a = true ∧ isHex b = true then do
        match ← f (.mat [c, a, b] 0 3 [.str [a, b]]) with
        | .str x => do let y ← subEsc f r'; pure (x ++ y)
        | _ => unmodelled
      else do let y ← subEsc f (a :: b :: r'); pure (c :: y)
    | [a] => do let y ← subEsc f [a]; pure (c :: y)
    | [] => pure [c]
def excOf (e : PyExc) : V := .exc e.className [.str (cs e.message)]
/-- The UnicodeEncodeError of `t.encode("utf-8")`: its place is the first run of surrogates. -/
def encErr (t : T) : V :=
  let a := (t.takeWhile fun c => !UnicodeObj.isSurrogate c).length
  .exc "UnicodeEncodeError" [.str (cs "utf-8"), .str t, .int a, .int (a + ((t.drop a).takeWhile UnicodeObj.isSurrogate).length : Nat), .str (cs "surrogates not allowed")]
def pathT (n : String) (a : List V) : Option (M U V V) := match n, a with
  | "urllib.parse.quote(_, _)", [.str t, .str safe] => some (match TextLibs.Url.quote (.str t) (.str safe) none none with | .ok r => pure (.str r) | .error _ => raise (encErr t))
  | "ESCAPED_CHAR_RE.sub(_, _)", [.name "uppercase_escaped_char", .str t] => some (do let y ← subEsc (uppercaseEscapedChar Wm) t; pure (.str y))
  | _, _ => none
table pathT
abbrev Wp : World U V := vW (also pathT txt) cmps [("HTTP_PATH_SAFE", .str pathSafe)]

/-- Every escape in upper case, in one pass -/
def upEsc : T → T
  | [] => []
  | c :: r => match r with
    | a :: b :: r' => if c = 37 ∧ isHex a = true ∧ isHex b = true then 37 :: upH a :: upH b :: upEsc r' else c :: upEsc (a :: b :: r')
    | [a] => c :: upEsc [a]
    | [] => [c]
/-- What becomes of the bytes of a path, in one pass: `%` and two hexadecimal digits stay an escape, with the digits in upper case; every other byte that is an unreserved character or in HTTP_PATH_SAFE stays, a `%` alone too, and the others are written as `%` and two digits in upper case. -/
def escaped : List Nat → T
  | [] => []
  | c :: r => match r with
    | a :: b :: r' => if c = 37 ∧ isHex a = true ∧ isHex b = true then 37 :: upH a :: upH b :: escaped r' else TextLibs.Url.quoteSpec pathSafe c ++ escaped (a :: b :: r')
    | [a] => TextLibs.Url.quoteSpec pathSafe c ++ escaped [a]
    | [] => TextLibs.Url.quoteSpec pathSafe c

theorem hex_small : ∀ c, isHex c = true → c < 128 := by
  intro c h; simp [isHex, TextLibs.Url.isHex, TextLibs.Url.isAsciiDigit] at h; omega
theorem upper_hex {a b : Nat} (ha : isHex a = true) (hb : isHex b = true) : upper [a, b] = [upH a, upH b] := by
  have h1 := hex_small a ha
  have h2 := hex_small b hb
  have : UnicodeObj.isAscii [a, b] = true := by simp [UnicodeObj.isAscii]; omega
  simp only [upper, UnicodeObj.unicodeUpper, this, ite_true, UnicodeObj.asciiUpperOrLower, Bool.false_eq_true, ite_false, List.map_cons, List.map_nil, upH]
theorem subEsc_eq (s : U) : ∀ t : T, subEsc (uppercaseEscapedChar Wm) t s = (.ok (upEsc t), s)
  | [] => rfl
  | [c] => rfl
  | [c, a] => rfl
  | c :: a :: b :: r => by
    unfold subEsc upEsc
    by_cases h : c = 37 ∧ isHex a = true ∧ isHex b = true
    · simp only [h, and_self, ite_true, bind_run, upperChar_v, upper_hex h.2.1 h.2.2, subEsc_eq s r, pure_run, List.cons_append, List.nil_append]
    · simp only [h, ite_false, bind_run, subEsc_eq s (a :: b :: r), pure_run]
theorem up_digit : ∀ d < 16, isHex (TextLibs.Url.hexUpper.getD d 0) = true ∧ upH (TextLibs.Url.hexUpper.getD d 0) = TextLibs.Url.hexUpper.getD d 0 := by decide
set_option maxRecDepth 20000 in
theorem quote_shape (c : Nat) (hc : c < 256) : TextLibs.Url.quoteSpec pathSafe c = [c] ∨ (c ≠ 37 ∧ isHex c = false ∧ ∃ x y, TextLibs.Url.quoteSpec pathSafe c = [37, x, y] ∧ isHex x = true ∧ isHex y = true ∧ upH x = x ∧ upH y = y) := by
  unfold TextLibs.Url.quoteSpec
  by_cases h : c ∈ TextLibs.Url.alwaysSafeSet ∨ c ∈ pathSafe
  · left; simp [h]
  · right
    have h1 := up_digit (c / 16) (by omega)
    have h2 := up_digit (c % 16) (by omega)
    refine ⟨?_, ?_, _, _, by rw [ite_eq_right h], h1.1, h2.1, h1.2, h2.2⟩
    · rintro rfl; exact h (.inr (by decide))
    · cases h3 : isHex c with
      | false => rfl
      | true => exfalso; apply h; left
                have h4 := hex_small c h3
                have : ∀ c < 128, isHex c = true → c ∈ TextLibs.Url.alwaysSafeSet := by decide
                exact this c h4 h3
theorem quote_hex {c : Nat} (h : isHex c = true) : TextLibs.Url.quoteSpec pathSafe c = [c] := by
  rcases quote_shape c (by have := hex_small c h; omega) with h1 | ⟨_, h1, _⟩
  · exact h1
  · rw [h] at h1; cases h1
theorem upEsc_cons {c : Nat} {y : T} (h : ¬(c = 37 ∧ ∃ a b r, y = a :: b :: r ∧ isHex a = true ∧ isHex b = true)) : upEsc (c :: y) = c :: upEsc y := by
  match y with
  | [] => rfl
  | [a] => rfl
  | a :: b :: r => rw [upEsc]; rw [ite_eq_right]; rintro ⟨h1, h2, h3⟩; exact h ⟨h1, a, b, r, rfl, h2, h3⟩
theorem escaped_cons {c : Nat} {y : T} (h : ¬(c = 37 ∧ ∃ a b r, y = a :: b :: r ∧ isHex a = true ∧ isHex b = true)) : escaped (c :: y) = TextLibs.Url.quoteSpec pathSafe c ++ escaped y := by
  match y with
  | [] => simp [escaped]
  | [a] => rfl
  | a :: b :: r => rw [escaped]; rw [ite_eq_right]; rintro ⟨h1, h2, h3⟩; exact h ⟨h1, a, b, r, rfl, h2, h3⟩
/-- A hexadecimal digit at the start of a quoted text is the first byte itself. -/
theorem quoted_hex {l : List Nat} (hl : ∀ c ∈ l, c < 256) {a : Nat} {r : T} (h : l.flatMap (TextLibs.Url.quoteSpec pathSafe) = a :: r) (ha : isHex a = true) :
    ∃ l', l = a :: l' ∧ r = l'.flatMap (TextLibs.Url.quoteSpec pathSafe) := by
  cases l with
  | nil => cases h
  | cons c l =>
    rw [List.flatMap_cons] at h
    rcases quote_shape c (hl c (by simp)) with h1 | ⟨_, _, x, y, h1, _⟩
    · rw [h1] at h; simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact ⟨l, rfl, rfl⟩
    · rw [h1] at h; simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, _⟩ := h; exact absurd ha (by decide)
theorem escaped_eq' : ∀ (n : Nat) (l : List Nat), l.length ≤ n → (∀ c ∈ l, c < 256) → upEsc (l.flatMap (TextLibs.Url.quoteSpec pathSafe)) = escaped l
  | _, [], _, _ => rfl
  | 0, _ :: _, h, _ => by simp at h
  | n + 1, c :: l, hn, hl => by
    simp only [List.length_cons] at hn
    have hl' : ∀ x ∈ l, x < 256 := fun x hx => hl x (by simp [hx])
    have ih := escaped_eq' n l (by omega) hl'
    rw [List.flatMap_cons]
    by_cases h : c = 37 ∧ ∃ a b r, l = a :: b :: r ∧ isHex a = true ∧ isHex b = true
    · obtain ⟨rfl, a, b, r, rfl, h2, h3⟩ := h
      have h4 : TextLibs.Url.quoteSpec pathSafe 37 = [37] := by decide
      have ih' := escaped_eq' n r (by simp at hn; omega) (fun x hx => hl' x (by simp [hx]))
      rw [h4, List.flatMap_cons, List.flatMap_cons, quote_hex h2, quote_hex h3]
      simp only [List.cons_append, List.nil_append]
      rw [upEsc, escaped]; simp [h2, h3, ih']
    · rw [escaped_cons h, ← ih]
      rcases quote_shape c (hl c (by simp)) with h1 | ⟨h0, _, x, y, h1, h2, h3, h4, h5⟩
      · rw [h1]; simp only [List.cons_append, List.nil_append]
        apply upEsc_cons
        rintro ⟨rfl, a, b, r, e, h2, h3⟩
        obtain ⟨l1, rfl, e1⟩ := quoted_hex hl' e h2
        obtain ⟨l2, rfl, _⟩ := quoted_hex (fun x hx => hl' x (by simp [hx])) e1.symm h3
        exact h ⟨rfl, a, b, l2, rfl, h2, h3⟩
      · rw [h1]; simp only [List.cons_append, List.nil_append]
        rw [upEsc]; simp [h2, h3, h4, h5]
theorem escaped_eq (l : List Nat) (h : ∀ c ∈ l, c < 256) : upEsc (l.flatMap (TextLibs.Url.quoteSpec pathSafe)) = escaped l := escaped_eq' _ l (Nat.le_refl _) h

/-- The bytes of a text in UTF-8 -/
def utf8 (t : T) : List Nat := t.flatMap UnicodeObj.utf8EncodeChar
/-- A str without a surrogate -/
def Clean (t : T) : Prop := ∀ c ∈ t, c ≤ UnicodeObj.maxUnicode ∧ UnicodeObj.isSurrogate c = false
theorem quote_clean {t : T} (h : Clean t) : TextLibs.Url.quote (.str t) (.str pathSafe) none none = .ok ((utf8 t).flatMap (TextLibs.Url.quoteSpec pathSafe)) := by
  have hb : ∀ b ∈ utf8 t, b < 256 := TextLibs.Url.bytesOf_lt .utf8 t h
  cases t with
  | nil => rfl
  | cons c r =>
    have he : TextLibs.Url.encodeWith .utf8 .strict (c :: r) = .ok (utf8 (c :: r)) := TextLibs.Url.encodeWith_fits .utf8 .strict (c :: r) h
    have hq := TextLibs.Url.quoteFromBytes_eq (utf8 (c :: r)) false (.str pathSafe) pathSafe (by decide)
    rw [TextLibs.Url.flatMap_quoteSpec _ _ hb] at hq
    simp only [TextLibs.Url.quote, List.isEmpty_cons, Bool.false_eq_true, ite_false, Option.getD_none, he, bind, Except.bind]
    exact hq
theorem escapePath_v (s : U) {t : T} (h : Clean t) : escapePath Wp (.str t) s = (.ok (.str (escaped (utf8 t))), s) := by
  unfold escapePath
  run [quote_clean h, subEsc_eq, escaped_eq (utf8 t) (TextLibs.Url.bytesOf_lt .utf8 t h)]
theorem escapePath_bad (s : U) {t : T} (h : ∃ c ∈ t, UnicodeObj.isSurrogate c = true) : escapePath Wp (.str t) s = (.error (encErr t), s) := by
  obtain ⟨e, he, hc⟩ := TextLibs.Url.quote_str_raises t (.str pathSafe) none none (by obtain ⟨c, h, _⟩ := h; intro e; subst e; cases h) h (.inl rfl)
  unfold escapePath
  run [he]

/-! ### The functions of a request -/

/-- What the functions ask of a request: the URL that `get_full_url()` gives, its attributes `host` and `origin_req_host`, and the value of its header Host -/
structure Req where
  url : T
  host : T
  origin : T
  hostHeader : Option T
def Req.v (r : Req) : V := .obj "Request" [("full_url", .str r.url), ("host", .str r.host), ("origin_req_host", .str r.origin), ("Host", match r.hostHeader with | some h => .str h | none => .none)]
/-- The fields of `urlparse(u)` and `urlsplit(u)`, or the exception -/
def fieldsV (r : Py TextLibs.Url.Res) : M U V V := match r with
  | .ok r => pure (.tup (r.fields.map fun o => .str (o.getD [])))
  | .error e => raise (excOf e)
def portText : T := cs "80"
section
variable (nf : T → T) (ip : T → Option Bool)
/-- `int(t)` for a text: a number, or a ValueError -/
def intV (t : T) : M U V V := match HttpMod.intOfStr t with | some n => pure (.int n) | none => raise (intErr t)
def reqT (n : String) (a : List V) : Option (M U V V) := match n, a with
  | "_.get_full_url()", [v] => some (attrV "full_url" v)
  | "_.get_header(_, _)", [.obj c l, .str n, .str d] => some (if n = cs "Host" then (do let h ← attrV "Host" (.obj c l); pure (if isNoneV h then .str d else h)) else unmodelled)
  | "urllib.parse.urlparse(_)", [.str u] => some (fieldsV (TextLibs.Url.urlparse nf ip (.str u) (.str []) true false))
  | "urllib.parse.urlsplit(_)", [.str u] => some (do match ← fieldsV (TextLibs.Url.urlsplit nf ip (.str u) (.str []) true false) with
      | .tup [a, b, c, d, e] => pure (.obj "SplitResult" [("scheme", a), ("netloc", b), ("path", c), ("query", d), ("fragment", e)])
      | _ => unmodelled)
  | "escape_path(_)", [t] => some (escapePath Wp t)
  | "int(_)", [.str t] => some (intV t)
  | "_debug(_, _)", [_, _] => some (pure .none)
  | _, _ => none
table reqT
abbrev W2 : World U V := vW (also (reqT nf ip) (also hostRe txt)) cmps [("DEFAULT_HTTP_PORT", .str portText)]
def reqFns (n : String) (a : List V) : Option (M U V V) := match n, a with
  | "request_host(_)", [r] => some (requestHost (W2 nf ip) r)
  | "reach(_)", [h] => some (reach W1 h)
  | "domain_match(_, _)", [a, b] => some (domainMatch W1 (a, b))
  | _, _ => none
table reqFns
abbrev W3 : World U V := vW (also (reqFns nf ip) txt) cmps

/-- The check of the host by urllib.parse: `none` if it is accepted, else the ValueError -/
def refused (u : T) : Option PyExc := match TextLibs.Url.netlocChk nf ip (TextLibs.Url.splitPure u true).2.1 with | .ok _ => none | .error e => some e
/-- The authority and the path of a URL, by the grammar of urlsplit (TextLibs/UrlSplitProps.lean) -/
def netlocOf (u : T) : T := (TextLibs.Url.splitPure u true).2.1.getD []
def pathOf (u : T) : T := (TextLibs.Url.splitPure u true).2.2.1
/-- The host with its port, if any: of the URL, else of the header Host -/
def authority (r : Req) : T := if netlocOf r.url = [] then r.hostHeader.getD [] else netlocOf r.url

theorem parse_v {u : T} : (fieldsV (TextLibs.Url.urlparse nf ip (.str u) (.str []) true false) : M U V V) = match refused nf ip u with
    | some e => raise (excOf e)
    | none => pure (.tup ((TextLibs.Url.parseRes u (some []) true false).fields.map fun o => .str (o.getD []))) := by
  rw [show TextLibs.Url.Arg.str [] = TextLibs.Url.toArgStr (some []) from rfl, TextLibs.Url.urlparse_eq]
  unfold refused
  cases TextLibs.Url.netlocChk nf ip (TextLibs.Url.splitPure u true).2.1 <;> rfl
theorem split_v {u : T} : (fieldsV (TextLibs.Url.urlsplit nf ip (.str u) (.str []) true false) : M U V V) = match refused nf ip u with
    | some e => raise (excOf e)
    | none => pure (.tup ((TextLibs.Url.splitRes u (some []) true false).fields.map fun o => .str (o.getD []))) := by
  rw [show TextLibs.Url.Arg.str [] = TextLibs.Url.toArgStr (some []) from rfl, TextLibs.Url.urlsplit_eq]
  unfold refused
  cases TextLibs.Url.netlocChk nf ip (TextLibs.Url.splitPure u true).2.1 <;> rfl
theorem fill_getD (x : Option T) : (TextLibs.Url.fillMissing false x).getD [] = x.getD [] := by cases x <;> rfl
def hostOf (r : Req) : T := lower (cutPort (authority r))
theorem requestHost_v (s : U) (r : Req) : requestHost (W2 nf ip) r.v s = match refused nf ip r.url with
    | some e => (.error (excOf e), s)
    | none => (.ok (.str (hostOf r)), s) := by
  unfold requestHost Req.v
  run [parse_v]
  cases h : refused nf ip r.url with
  | some e => rfl
  | none =>
    run [TextLibs.Url.parseRes, List.map_cons, Int.reduceLE, Int.reduceToNat, List.getElem?_cons_succ, List.getElem?_cons_zero, fill_getD]
    unfold hostOf authority netlocOf
    by_cases h2 : (TextLibs.Url.splitPure r.url true).2.1.getD [] = []
    · run [h2, show cs "" = [] from rfl, beq_self_eq_true, ite_true]
      cases r.hostHeader <;> run [Option.getD_some, Option.getD_none]
    · run [h2, show cs "" = [] from rfl, beq_eq_false_iff_ne.2 h2, ite_false]
theorem effRequestHost_v (s : U) (r : Req) : effRequestHost (W3 nf ip) r.v s = match refused nf ip r.url with
    | some e => (.error (excOf e), s)
    | none => (.ok (.tup [.str (hostOf r), .str (if dot ∈ hostOf r then hostOf r else hostOf r ++ cs ".local")]), s) := by
  unfold effRequestHost
  run [requestHost_v]
  cases h : refused nf ip r.url with
  | some e => rfl
  | none =>
    run [dot_cs]
    have : hasSub [dot] (hostOf r) = decide (dot ∈ hostOf r) := by
      rw [Bool.eq_iff_iff, decide_eq_true_iff, ← sub_dot]
      unfold hasSub find
      cases h : (List.range ((hostOf r).length + 1)).find? (At [dot] (hostOf r)) with
      | none => simpa [foundAt] using h
      | some i => have := List.find?_some h; have h' := List.mem_of_find?_eq_some h
                  simp only [foundAt, List.any_eq_true]; constructor
                  · intro _; omega
                  · intro _; exact ⟨i, h', this⟩
    rw [this]
    by_cases h2 : dot ∈ hostOf r <;> run [h2, decide_true, decide_false, ite_true, ite_false]
/-- What a path of a URL becomes: escaped, with a slash at its start -/
def slashed (t : T) : T := if t.head? = some 47 then t else 47 :: t
theorem requestPath_v (s : U) (r : Req) (hc : Clean (pathOf r.url)) : requestPath (W2 nf ip) r.v s = match refused nf ip r.url with
    | some e => (.error (excOf e), s)
    | none => (.ok (.str (slashed (escaped (utf8 (pathOf r.url))))), s) := by
  unfold requestPath Req.v
  run [split_v]
  cases h : refused nf ip r.url with
  | some e => rfl
  | none =>
    run [TextLibs.Url.splitRes, List.map_cons, List.map_nil, fill_getD, escapePath_v s hc, show cs "/" = [47] from rfl, isPre1, slashed, pathOf]
    unfold pathOf at hc
    run [escapePath_v s hc, isPre1]
    by_cases h2 : (escaped (utf8 (TextLibs.Url.splitPure r.url true).2.2.1)).head? = some 47 <;> run [h2, decide_true, decide_false, ite_true, ite_false, List.cons_append, List.nil_append]
/-- The port of a request, a text: 80 if `host` has no colon; else what follows the first colon, if `int()` takes it -/
theorem requestPort_v (s : U) (r : Req) : requestPort (W2 nf ip) r.v s = (.ok (if 58 ∈ r.host then
      (if (HttpMod.intOfStr (r.host.dropWhile (· ≠ 58)).tail).isSome then .str (r.host.dropWhile (· ≠ 58)).tail else .none) else .str portText), s) := by
  unfold requestPort Req.v
  run [show cs ":" = [58] from rfl]
  rcases find_chr 58 (s := r.host) with ⟨hn, hf⟩ | ⟨a, b, ha, e, hf⟩
  · rw [hf]; simp [hn, pure_run, sumE]
  · have hge : (0 : Int) ≤ find r.host [58] := by rw [hf]; omega
    have hd : r.host.dropWhile (· ≠ 58) = 58 :: b := by
      rw [e]; exact dropWhile_all (by intro x hx; simp; rintro rfl; exact ha hx) (by simp)
    have hdrop : r.host.drop (bound r.host.length (find r.host [58] + 1)) = b := by
      have : bound r.host.length (find r.host [58] + 1) = a.length + 1 := by
        unfold bound; rw [ite_eq_left (by omega), hf, e]; simp
      rw [this, e]; simp
    have hm : 58 ∈ r.host := by rw [e]; simp
    simp only [ge_iff_le, hge, decide_true, ite_true, hdrop, hd, List.tail_cons, hm, intV]
    cases h : HttpMod.intOfStr b <;> run [Option.isSome_none, Option.isSome_some, isExcV, beq_self_eq_true, Bool.true_or, ite_true, ite_false]
theorem isThirdParty_v (s : U) (r : Req) : isThirdParty (W3 nf ip) r.v s = match refused nf ip r.url with
    | some e => (.error (excOf e), s)
    | none => (.ok (.bool (decide ¬Matches isIp (lower (hostOf r)) (lower (reachOf r.origin)))), s) := by
  unfold isThirdParty
  run [requestHost_v]
  cases h : refused nf ip r.url with
  | some e => rfl
  | none =>
    unfold Req.v
    run [reach_v, domainMatch_v]
    by_cases h2 : Matches isIp (lower (hostOf r)) (lower (reachOf r.origin)) <;> simp [h2]
end
end PyLean.CoreLibs.ValMod
