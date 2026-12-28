import PyLean.CoreLibs.ValMod.UqProxy
import PyLean.CoreLibs.ValMod.UuVal
import PyLean.TextLibs.Pl.Text
import PyLean.TextLibs.UrlFinishMisc

/-! # `request_host`, the URL of a `Request`, `data:` URLs and paths of `Lib/urllib/request.py`, on actual texts -/

namespace PyLean.CoreLibs.ValMod.Uq

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (cs)
open PyLean.TextLibs.Url (splitPure quoteSpec part StripOf scan)

/-! ## `request_host` (`:269-283`) -/

/-- `nf` and `ip` are NFKC and `ip_address`, as in the model of urllib.parse; `hd` is the header Host. -/
def requestHostU (nf : T → T) (ip : T → Option Bool) (url : T) (hd : Option T) : Except V T := do
  let parts ← (match TextLibs.Url.urlparse nf ip (.str url) (.str []) true false with
    | .ok r => .ok r.fields | .error e => .error (excOf e) : Except V (List (Option T)))
  let host := ((parts[1]?).getD none).getD []
  let host := if host = [] then hd.getD [] else host
  return lower (cutPort host)

/-- **`request_host(request)`**: the authority of the URL, or, if this is empty, the header Host, in
lower case, without a colon and digits at its end (a line feed after them stays). -/
def RequestHostSpec (F : (T → T) → (T → Option Bool) → T → Option T → Except V T) : Prop := ∀ nf ip url hd,
  (∀ e, refused nf ip url = some e → F nf ip url hd = .error (excOf e)) ∧
  ∀ a, a = (if netlocOf url = [] then hd.getD [] else netlocOf url) → refused nf ip url = none →
    (∀ b d e, a = b ++ 58 :: (d ++ e) → d ≠ [] → (∀ x ∈ d, digit x = true) → (e = [] ∨ e = [10]) → F nf ip url hd = .ok (lower (b ++ e))) ∧
    (¬EndsNum 58 a → F nf ip url hd = .ok (lower a))

theorem cutPort_at {b d e : T} (h1 : d ≠ []) (h2 : ∀ x ∈ d, digit x = true) (h3 : e = [] ∨ e = [10]) : cutPort (b ++ 58 :: (d ++ e)) = b ++ e := by
  unfold cutPort
  rw [(tailNum_iff (c := 58) (by decide) _ b.length).2 ⟨b, d, e, rfl, rfl, h1, h2, h3⟩]
  dsimp only
  rw [List.take_left]
  rcases h3 with rfl | rfl
  · obtain ⟨d', x, rfl⟩ : ∃ d' x, d = d' ++ [x] := ⟨d.dropLast, d.getLast h1, (List.dropLast_concat_getLast h1).symm⟩
    have hx := h2 x (by simp)
    rw [if_neg]
    rw [show b ++ 58 :: (d' ++ [x] ++ []) = (b ++ 58 :: d') ++ [x] by simp, List.getLast?_concat]
    intro e; injection e with e; subst e; exact absurd hx (by decide)
  · rw [if_pos]
    rw [show b ++ 58 :: (d ++ [10]) = (b ++ 58 :: d) ++ [10] by simp, List.getLast?_concat]
theorem cutPort_no {a : T} (h : ¬EndsNum 58 a) : cutPort a = a := by
  unfold cutPort
  cases h1 : tailNum 58 a with
  | none => rfl
  | some i => exact absurd ((endsNum_iff (c := 58) (by decide) a).2 (by rw [h1]; rfl)) h
theorem parse_e (nf : T → T) (ip : T → Option Bool) (u : T) : TextLibs.Url.urlparse nf ip (.str u) (.str []) true false = match refused nf ip u with
    | some e => .error e | none => .ok (TextLibs.Url.parseRes u (some []) true false) := by
  rw [show TextLibs.Url.Arg.str [] = TextLibs.Url.toArgStr (some []) from rfl, TextLibs.Url.urlparse_eq]
  unfold refused
  cases TextLibs.Url.netlocChk nf ip (splitPure u true).2.1 <;> rfl
theorem split_e (nf : T → T) (ip : T → Option Bool) (u : T) : TextLibs.Url.urlsplit nf ip (.str u) (.str []) true false = match refused nf ip u with
    | some e => .error e | none => .ok (TextLibs.Url.splitRes u (some []) true false) := by
  rw [show TextLibs.Url.Arg.str [] = TextLibs.Url.toArgStr (some []) from rfl, TextLibs.Url.urlsplit_eq]
  unfold refused
  cases TextLibs.Url.netlocChk nf ip (splitPure u true).2.1 <;> rfl

theorem requestHost_spec : RequestHostSpec requestHostU := by
  intro nf ip url hd
  refine ⟨fun e h => by unfold requestHostU; rw [parse_e, h]; rfl, fun a ha h => ?_⟩
  have : requestHostU nf ip url hd = .ok (lower (cutPort a)) := by
    unfold requestHostU; rw [parse_e, h, ha]
    show Except.ok (lower (cutPort (if (TextLibs.Url.fillMissing false (splitPure url true).2.1).getD [] = [] then _ else _))) = _
    rw [fill_getD]; rfl
  rw [this]
  exact ⟨fun b d e h1 h2 h3 h4 => by rw [h1, cutPort_at h2 h3 h4], fun h1 => by rw [cutPort_no h1]⟩

/-! ## The setter of `Request.full_url` (`:312-316`), before `_parse` -/

/-- `_full_url` and `fragment` -/
def fullUrl (url : T) : T × Option T :=
  let u := TextLibs.Url.unwrap url
  TextLibs.Url.splittag u

/-- `c` is the URL in `t`: without white space at the ends, then without `<` and `>` around it and white
space inside them, then without `URL:` in front and white space after that. -/
def Inner (t c : T) : Prop := ∃ x z, StripOf t x ∧
  ((∃ y, x = 60 :: (y ++ [62]) ∧ StripOf y z) ∨ ((¬∃ y, x = 60 :: (y ++ [62])) ∧ z = x)) ∧
  ((∃ w, z = cs "URL:" ++ w ∧ StripOf w c) ∨ ((¬∃ w, z = cs "URL:" ++ w) ∧ c = z))
/-- **`request.full_url = url`**: `_full_url` is the URL in the text up to its last `#`, and `fragment`
what follows it; without one it is the whole URL and None. There is exactly one URL in a text. -/
def FullUrlSpec (F : T → T × Option T) : Prop := ∀ t, (∃ c, Inner t c) ∧ ∀ c, Inner t c →
  (35 ∉ c → F t = (c, none)) ∧ ∀ a f, c = a ++ 35 :: f → 35 ∉ f → F t = (a, some f)

theorem wrapped_iff (x : T) : (x.take 1 == [60] && x.reverse.take 1 == [62]) = true ↔ ∃ y, x = 60 :: (y ++ [62]) := by
  simp only [Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨h1, h2⟩
    cases x with
    | nil => simp at h1
    | cons a x =>
      simp at h1; subst h1
      rcases List.eq_nil_or_concat x with rfl | ⟨y, b, rfl⟩
      · simp at h2
      · simp at h2; subst h2; exact ⟨y, by simp⟩
  · rintro ⟨y, rfl⟩; simp
theorem pre4_iff (z : T) : (z.take 4 == cs "URL:") = true ↔ ∃ w, z = cs "URL:" ++ w := by
  rw [beq_iff_eq]
  constructor
  · intro h; exact ⟨z.drop 4, by rw [← h, List.take_append_drop]⟩
  · rintro ⟨w, rfl⟩; rfl
theorem inner_iff (t c : T) : Inner t c ↔ TextLibs.Url.unwrap t = c := by
  unfold Inner TextLibs.Url.unwrap
  simp only [TextLibs.Url.stripOf_iff, show TextLibs.Url.cs "URL:" = cs "URL:" from rfl]
  generalize TextLibs.Url.stripWs t = x
  constructor
  · rintro ⟨x, z, rfl, h1, h2⟩
    have hz : (if (x.take 1 == [60] && x.reverse.take 1 == [62]) = true then TextLibs.Url.stripWs ((x.drop 1).dropLast) else x) = z := by
      rcases h1 with ⟨y, rfl, h1⟩ | ⟨h1, rfl⟩
      · rw [if_pos ((wrapped_iff _).2 ⟨y, rfl⟩)]; simpa using h1
      · rw [if_neg (fun h => h1 ((wrapped_iff _).1 h))]
    rw [hz]
    rcases h2 with ⟨w, rfl, h2⟩ | ⟨h2, rfl⟩
    · rw [if_pos ((pre4_iff _).2 ⟨w, rfl⟩)]; exact h2
    · rw [if_neg (fun h => h2 ((pre4_iff _).1 h))]
  · intro h
    refine ⟨x, if (x.take 1 == [60] && x.reverse.take 1 == [62]) = true then TextLibs.Url.stripWs ((x.drop 1).dropLast) else x, rfl, ?_, ?_⟩
    · by_cases h1 : (x.take 1 == [60] && x.reverse.take 1 == [62]) = true
      · obtain ⟨y, rfl⟩ := (wrapped_iff x).1 h1
        exact .inl ⟨y, rfl, by rw [if_pos h1]; simp⟩
      · exact .inr ⟨fun h2 => h1 ((wrapped_iff x).2 h2), by rw [if_neg h1]⟩
    · revert h
      generalize (if (x.take 1 == [60] && x.reverse.take 1 == [62]) = true then TextLibs.Url.stripWs ((x.drop 1).dropLast) else x) = z
      intro h
      by_cases h1 : (z.take 4 == cs "URL:") = true
      · obtain ⟨w, rfl⟩ := (pre4_iff z).1 h1
        rw [if_pos h1] at h; exact .inl ⟨w, rfl, h⟩
      · rw [if_neg h1] at h; exact .inr ⟨fun h2 => h1 ((pre4_iff z).2 h2), h.symm⟩
theorem fullUrl_spec : FullUrlSpec fullUrl := by
  intro t
  refine ⟨⟨_, (inner_iff t _).2 rfl⟩, fun c h => ?_⟩
  have h := (inner_iff t c).1 h
  unfold fullUrl TextLibs.Url.splittag
  simp only [h]
  refine ⟨fun h1 => by rw [TextLibs.Url.rpart_absent 35 c h1], ?_⟩
  rintro a f rfl h1; rw [TextLibs.Url.rpart_of 35 a f h1]

/-! ## `DataHandler.data_open` (`:1636-1668`) -/

/-- `unquote_to_bytes` of a text, and `base64.decodebytes` -/
def utf8S (t : T) : Except V (List Nat) := if t.any UnicodeObj.isSurrogate then .error (encErr t) else .ok (utf8 t)
def b64D (b : List Nat) : Except V (List Nat) := match TextLibs.Binascii.a2bBase64Bytes false b with | .ok r => .ok r | .error e => .error (.exc "binascii.Error" [.str (Uu.msgOf e)])
def unpack : V := .exc "ValueError" [.str (cs "not enough values to unpack (expected 2, got 1)")]
def ctl (c : Nat) : Bool := decide (c < 32) || c == 127
/-- The text for `message_from_string`, and the bytes of the response; its URL is that of the request. -/
def dataOpen (b64 : List Nat → Except V (List Nat)) (url : T) : Except V (T × List Nat) :=
  match part 58 url with
  | (_, none) => .error unpack
  | (_, some data) => match part 44 data with
    | (_, none) => .error unpack
    | (mediatype, some data) => do
      if mediatype.any ctl then throw (.exc "ValueError" [.str (cs "Control characters not allowed in data: mediatype")])
      let data := scan (← utf8S data)
      let (mediatype, data) ← (if (cs ";base64").isSuffixOf mediatype then do return (mediatype.take (mediatype.length - 7), ← b64 data) else return (mediatype, data) : Except V (T × List Nat))
      let mediatype := if mediatype = [] then cs "text/plain;charset=US-ASCII" else mediatype
      return (cs "Content-type: " ++ mediatype ++ cs "\nContent-length: " ++ cs (toString data.length) ++ cs "\n", data)

/-- The headers for the media type `m`, which has a default, and `n` bytes -/
def dataHead (m : T) (n : Nat) : T := cs "Content-type: " ++ (if m = [] then cs "text/plain;charset=US-ASCII" else m) ++ cs "\nContent-length: " ++ cs (toString n) ++ cs "\n"
/-- **`data_open(req)`** for `scheme:mediatype,data`, cut at the first colon and at the first comma after
it: the bytes are the UTF-8 of the data with `%XX` read, and those that base64 decodes from them if the
media type ends in `;base64`, which is then cut off. ValueError for a URL of another form, and for a
control character in the media type. Any bytes that are written with `quote` are read back. -/
def DataOpenSpec (F : (List Nat → Except V (List Nat)) → T → Except V (T × List Nat)) : Prop := ∀ b64,
  (∀ u, (58 ∉ u ∨ ∃ s m, u = s ++ 58 :: m ∧ 58 ∉ s ∧ 44 ∉ m) → F b64 u = .error unpack) ∧
  (∀ s m d, 58 ∉ s → 44 ∉ m →
    ((∃ c ∈ m, c < 32 ∨ c = 127) → F b64 (s ++ 58 :: (m ++ 44 :: d)) = .error (.exc "ValueError" [.str (cs "Control characters not allowed in data: mediatype")])) ∧
    ((∀ c ∈ m, ¬(c < 32 ∨ c = 127)) →
      (∀ e, utf8S d = .error e → F b64 (s ++ 58 :: (m ++ 44 :: d)) = .error e) ∧
      ∀ b, utf8S d = .ok b →
        ((¬∃ m0, m = m0 ++ cs ";base64") → F b64 (s ++ 58 :: (m ++ 44 :: d)) = .ok (dataHead m (scan b).length, scan b)) ∧
        ∀ m0, m = m0 ++ cs ";base64" →
          (∀ e, b64 (scan b) = .error e → F b64 (s ++ 58 :: (m ++ 44 :: d)) = .error e) ∧
          ∀ r, b64 (scan b) = .ok r → F b64 (s ++ 58 :: (m ++ 44 :: d)) = .ok (dataHead m0 r.length, r))) ∧
  ∀ s m b, 58 ∉ s → 44 ∉ m → (∀ c ∈ m, ¬(c < 32 ∨ c = 127)) → (¬∃ m0, m = m0 ++ cs ";base64") → (∀ x ∈ b, x < 256) →
    F b64 (s ++ 58 :: (m ++ 44 :: b.flatMap (quoteSpec []))) = .ok (dataHead m b.length, b)

theorem cut_at {c : Nat} : ∀ {a b : T}, c ∉ a → part c (a ++ c :: b) = (a, some b)
  | [], b, _ => by simp [part]
  | x :: a, b, h => by
    simp only [List.mem_cons, not_or] at h
    rw [List.cons_append, part, cut_at h.2]; simp [Ne.symm h.1]
theorem cut_no {c : Nat} : ∀ {a : T}, c ∉ a → part c a = (a, none)
  | [], _ => rfl
  | x :: a, h => by
    simp only [List.mem_cons, not_or] at h
    rw [part, cut_no h.2]; simp [Ne.symm h.1]
/-- What `quote` writes -/
theorem quoted_set {sb : T} {b : List Nat} (hb : ∀ x ∈ b, x < 256) : ∀ c ∈ b.flatMap (quoteSpec sb), c ∈ TextLibs.Url.alwaysSafeSet ∨ c ∈ sb ∨ c = 37 := by
  have hh : ∀ n < 16, TextLibs.Url.hexUpper.getD n 0 ∈ TextLibs.Url.alwaysSafeSet := by decide +kernel
  intro c hc
  obtain ⟨x, hx, h⟩ := List.mem_flatMap.1 hc
  have := hb x hx
  unfold quoteSpec at h
  split at h
  · rename_i h1; simp at h; subst h; rcases h1 with h1 | h1; exact .inl h1; exact .inr (.inl h1)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact .inr (.inr rfl)
    · exact .inl (hh _ (by omega))
    · exact .inl (hh _ (by omega))
theorem utf8S_ascii {t : T} (h : ∀ c ∈ t, c < 128) : utf8S t = .ok t := by
  unfold utf8S
  rw [if_neg, utf8, TextLibs.Url.flatMap_utf8_ascii t h]
  simp only [List.any_eq_true, not_exists, not_and]
  intro c hc h1; have := h c hc; simp [UnicodeObj.isSurrogate] at h1; omega

theorem dataOpen_spec : DataOpenSpec dataOpen := by
  intro b64
  have main : ∀ s m d, 58 ∉ s → 44 ∉ m → dataOpen b64 (s ++ 58 :: (m ++ 44 :: d)) = (do
      if m.any ctl then throw (.exc "ValueError" [.str (cs "Control characters not allowed in data: mediatype")])
      let data := scan (← utf8S d)
      let (mediatype, data) ← (if (cs ";base64").isSuffixOf m then do return (m.take (m.length - 7), ← b64 data) else return (m, data) : Except V (T × List Nat))
      return (dataHead mediatype data.length, data)) := by
    intro s m d h1 h2; unfold dataOpen; simp only [cut_at h1, cut_at h2]; rfl
  have hc : ∀ m : T, m.any ctl = true ↔ ∃ c ∈ m, c < 32 ∨ c = 127 := fun m => by simp [ctl]
  have hs : ∀ m : T, (cs ";base64").isSuffixOf m = true ↔ ∃ m0, m = m0 ++ cs ";base64" := fun m => by
    rw [List.isSuffixOf_iff_suffix]; exact ⟨fun ⟨a, h⟩ => ⟨a, h.symm⟩, fun ⟨a, h⟩ => ⟨a, h.symm⟩⟩
  have two : ∀ s m d, 58 ∉ s → 44 ∉ m → (∀ c ∈ m, ¬(c < 32 ∨ c = 127)) → ∀ b, utf8S d = .ok b → (¬∃ m0, m = m0 ++ cs ";base64") →
      dataOpen b64 (s ++ 58 :: (m ++ 44 :: d)) = .ok (dataHead m (scan b).length, scan b) := by
    intro s m d h1 h2 h3 b h4 h5
    rw [main s m d h1 h2, if_neg (fun h => by obtain ⟨c, h6, h7⟩ := (hc m).1 h; exact h3 c h6 h7), h4]
    simp only [bind, Except.bind, pure, Except.pure]
    rw [if_neg (fun h => h5 ((hs m).1 h))]
  refine ⟨?_, fun s m d h1 h2 => ⟨fun h3 => ?_, fun h3 => ⟨fun e h4 => ?_, fun b h4 => ⟨two s m d h1 h2 h3 b h4, ?_⟩⟩⟩, ?_⟩
  · rintro u (h | ⟨s, m, rfl, h1, h2⟩)
    · unfold dataOpen; rw [cut_no h]
    · unfold dataOpen; rw [cut_at h1]; dsimp only; rw [cut_no h2]
  · rw [main s m d h1 h2, if_pos ((hc m).2 h3)]; rfl
  · rw [main s m d h1 h2, if_neg (fun h => by obtain ⟨c, h6, h7⟩ := (hc m).1 h; exact h3 c h6 h7), h4]; rfl
  · rintro m0 rfl
    have e0 : (m0 ++ cs ";base64").take ((m0 ++ cs ";base64").length - 7) = m0 := by
      rw [List.length_append, show (cs ";base64").length = 7 from rfl, Nat.add_sub_cancel, List.take_left]
    have e1 := main s (m0 ++ cs ";base64") d h1 h2
    rw [if_neg (fun h => by obtain ⟨c, h6, h7⟩ := (hc _).1 h; exact h3 c h6 h7), h4] at e1
    simp only [bind, Except.bind, pure, Except.pure] at e1
    rw [if_pos ((hs _).2 ⟨m0, rfl⟩), e0] at e1
    exact ⟨fun e h => by rw [e1, h], fun r h => by rw [e1, h]⟩
  · intro s m b h1 h2 h3 h4 h5
    have hq := quoted_set (sb := []) h5
    have ha : ∀ c ∈ b.flatMap (quoteSpec []), c < 128 := fun c hc => by
      rcases hq c hc with h | h | h
      · exact TextLibs.Url.alwaysSafeSet_lt c h
      · cases h
      · omega
    have e2 : scan (b.flatMap (quoteSpec [])) = b := by rw [← TextLibs.Url.flatMap_quoteSpec [] b h5]; exact TextLibs.Url.scan_quote [] (by simp) b h5
    have := two s m _ h1 h2 h3 _ (utf8S_ascii ha) h4
    rw [e2] at this; exact this

/-! ## `pathname2url` (`:1712-1744`) and `url2pathname` (`:1673-1709`) on POSIX -/

/-- The encoding of file names: `/` is one byte, and only `/` gives this byte in the first place. -/
structure Codec (enc : T → Except V (List Nat)) : Prop where
  nil : enc [] = .ok []
  slash : ∀ t b, enc t = .ok b → enc (47 :: t) = .ok (47 :: b)
  bad : ∀ t e, enc t = .error e → ∃ e', enc (47 :: t) = .error e'
  first : ∀ t b, enc t = .ok (47 :: b) → ∃ t', t = 47 :: t'
  byte : ∀ t b, enc t = .ok b → ∀ x ∈ b, x < 256
def quoteE (enc : T → Except V (List Nat)) (t : T) : Except V T := if t = [] then .ok [] else (enc t).map fun b => b.flatMap (quoteSpec [47])
/-- On POSIX `splitroot` gives no drive. -/
def pathToUrl (enc : T → Except V (List Nat)) (path : T) (add : Bool) : Except V T := do
  let scheme := if add then cs "file:" else []
  let (drive, root, tail) := TextLibs.Pl.Text.splitroot false path
  let root := if root ≠ [] then cs "//" ++ root else root
  let tail ← quoteE enc tail
  return scheme ++ drive ++ root ++ tail
/-- `loc a` is `_is_local_authority(a, resolve_host)`, `unq` is `unquote` with the encoding of file names. -/
def urlToPath (nf : T → T) (ip : T → Option Bool) (loc : T → Bool) (unq : T → T) (url : T) (need : Bool) : Except V T := do
  let url := if !need then cs "file:" ++ url else url
  let parts ← (match TextLibs.Url.urlsplit nf ip (.str url) (.str []) true false with
    | .ok r => .ok r.fields | .error e => .error (excOf e) : Except V (List (Option T)))
  let scheme := ((parts[0]?).getD none).getD []; let authority := ((parts[1]?).getD none).getD []; let url := ((parts[2]?).getD none).getD []
  if scheme ≠ cs "file" then throw (.exc "URLError" [.str (cs "URL is missing a 'file:' scheme")])
  if !loc authority then throw (.exc "URLError" [.str (cs "file:// scheme is supported only on localhost")])
  return unq url

/-- **`pathname2url(path, add_scheme=add)`**: `file:` if it is asked for, `//` before an absolute path, and
the bytes of the path, each one that is no letter, digit or one of `_.-~/` as `%XX`. -/
def PathToUrlSpec (F : (T → Except V (List Nat)) → T → Bool → Except V T) : Prop := ∀ enc, Codec enc → ∀ path add,
  (∀ b, enc path = .ok b → F enc path add = .ok ((if add then cs "file:" else []) ++ (if path.head? = some 47 then cs "//" else []) ++ b.flatMap (quoteSpec [47]))) ∧
  ((∃ e, enc path = .error e) → ∃ e, F enc path add = .error e)
/-- **`url2pathname(url, require_scheme=need)`**: of the URL, or of `file:` and it, the path, unquoted;
the ValueError of urlsplit, URLError for another scheme, and for an authority that is not local. -/
def UrlToPathSpec (F : (T → T) → (T → Option Bool) → (T → Bool) → (T → T) → T → Bool → Except V T) : Prop := ∀ nf ip loc unq url need,
  ∀ u, u = (if need then url else cs "file:" ++ url) →
    (∀ e, refused nf ip u = some e → F nf ip loc unq url need = .error (excOf e)) ∧
    (refused nf ip u = none →
      ((splitPure u true).1 ≠ some (cs "file") → F nf ip loc unq url need = .error (.exc "URLError" [.str (cs "URL is missing a 'file:' scheme")])) ∧
      ((splitPure u true).1 = some (cs "file") →
        (loc (netlocOf u) = false → F nf ip loc unq url need = .error (.exc "URLError" [.str (cs "file:// scheme is supported only on localhost")])) ∧
        (loc (netlocOf u) = true → F nf ip loc unq url need = .ok (unq (pathOf u)))))
/-- **`url2pathname` reads back what `pathname2url` writes**, with and without the scheme, for every path
that can be encoded, if `unquote` reads back the quoted bytes and an empty authority is local. -/
def PathBackSpec (P : (T → Except V (List Nat)) → T → Bool → Except V T) (F : (T → T) → (T → Option Bool) → (T → Bool) → (T → T) → T → Bool → Except V T) : Prop :=
  ∀ enc, Codec enc → ∀ nf ip loc unq, loc [] = true → (∀ t b, enc t = .ok b → unq (b.flatMap (quoteSpec [47])) = t) →
    ∀ path b add, enc path = .ok b → ∃ u, P enc path add = .ok u ∧ F nf ip loc unq u add = .ok path

theorem quoted_slash (b : List Nat) : (47 :: b).flatMap (quoteSpec [47]) = 47 :: b.flatMap (quoteSpec [47]) := by
  rw [List.flatMap_cons]; simp [quoteSpec]
theorem quoteE_of {enc : T → Except V (List Nat)} (hE : Codec enc) (t : T) : quoteE enc t = (enc t).map fun b => b.flatMap (quoteSpec [47]) := by
  unfold quoteE; split
  · rename_i h; rw [h, hE.nil]; rfl
  · rfl
theorem root_is (path : T) : ∃ r t, TextLibs.Pl.Text.splitroot false path = ([], r, t) ∧ path = r ++ t ∧ ((r = [] ∧ path.head? ≠ some 47) ∨ r = [47] ∨ r = [47, 47]) := by
  show ∃ r t, TextLibs.Path.splitrootP path = _ ∧ _
  unfold TextLibs.Path.splitrootP
  split
  · exact ⟨_, _, rfl, rfl, .inr (.inl rfl)⟩
  · exact ⟨_, _, rfl, rfl, .inr (.inr rfl)⟩
  · exact ⟨_, _, rfl, rfl, .inr (.inl rfl)⟩
  · rename_i h; refine ⟨_, _, rfl, rfl, .inl ⟨rfl, fun e => ?_⟩⟩
    cases path with
    | nil => cases e
    | cons c t => obtain rfl : c = 47 := by simpa using e
                  exact h t rfl
theorem pathToUrl_spec : PathToUrlSpec pathToUrl := by
  intro enc hE path add
  obtain ⟨r, t, h1, h2, h3⟩ := root_is path
  have key : pathToUrl enc path add = (enc t).map fun b => (if add then cs "file:" else []) ++ (if r ≠ [] then cs "//" ++ r else r) ++ b.flatMap (quoteSpec [47]) := by
    unfold pathToUrl; rw [h1]; simp only [quoteE_of hE, List.append_nil]; cases enc t <;> rfl
  rw [key]
  cases ht : enc t with
  | error e =>
    refine ⟨fun b hb => ?_, fun _ => ⟨e, rfl⟩⟩
    exfalso
    obtain ⟨e1, h4⟩ := hE.bad t e ht
    rcases h3 with ⟨rfl, _⟩ | rfl | rfl
    · rw [h2] at hb; rw [List.nil_append, ht] at hb; cases hb
    · rw [h2, List.singleton_append, h4] at hb; cases hb
    · obtain ⟨e2, h5⟩ := hE.bad _ e1 h4
      rw [h2] at hb; simp only [List.cons_append, List.nil_append] at hb; rw [h5] at hb; cases hb
  | ok b =>
    have h4 := hE.slash t b ht
    have h5 := hE.slash _ _ h4
    rcases h3 with ⟨rfl, h3⟩ | rfl | rfl
    · rw [List.nil_append] at h2; subst h2
      rw [ht]
      refine ⟨fun b' hb => ?_, fun ⟨e, h⟩ => by cases h⟩
      injection hb with hb; subst hb; rw [if_neg h3]; simp [Except.map]
    · rw [List.singleton_append] at h2; subst h2
      rw [h4]
      refine ⟨fun b' hb => ?_, fun ⟨e, h⟩ => by cases h⟩
      injection hb with hb; subst hb; rw [quoted_slash]; simp [Except.map]
    · simp only [List.cons_append, List.nil_append] at h2; subst h2
      rw [h5]
      refine ⟨fun b' hb => ?_, fun ⟨e, h⟩ => by cases h⟩
      injection hb with hb; subst hb; rw [quoted_slash, quoted_slash]; simp [Except.map]

theorem urlToPath_spec : UrlToPathSpec urlToPath := by
  intro nf ip loc unq url need u hu
  have key : urlToPath nf ip loc unq url need = (do
      let parts ← (match TextLibs.Url.urlsplit nf ip (.str u) (.str []) true false with
        | .ok r => .ok r.fields | .error e => .error (excOf e) : Except V (List (Option T)))
      let scheme := ((parts[0]?).getD none).getD []; let authority := ((parts[1]?).getD none).getD []; let url := ((parts[2]?).getD none).getD []
      if scheme ≠ cs "file" then throw (.exc "URLError" [.str (cs "URL is missing a 'file:' scheme")])
      if !loc authority then throw (.exc "URLError" [.str (cs "file:// scheme is supported only on localhost")])
      return unq url) := by subst hu; unfold urlToPath; cases need <;> rfl
  rw [key, split_e]
  refine ⟨fun e h => by rw [h]; rfl, fun h => ?_⟩
  rw [h]
  have e0 : ∀ s, (TextLibs.Url.fillMissing false (TextLibs.Url.schemeWith (splitPure u true).1 (some []))).getD [] = s ↔ (splitPure u true).1.getD [] = s := by
    intro s; rw [fill_getD]; cases (splitPure u true).1 <;> rfl
  simp only [bind, Except.bind, TextLibs.Url.splitRes, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, fill_getD]
  have e1 : (TextLibs.Url.schemeWith (splitPure u true).1 (some [])).getD [] = (splitPure u true).1.getD [] := by cases (splitPure u true).1 <;> rfl
  rw [e1]
  constructor
  · intro h1
    rw [if_pos]; rfl
    intro h2; apply h1
    cases h3 : (splitPure u true).1 with
    | none => rw [h3] at h2; exact absurd h2 (by decide)
    | some s => rw [h3] at h2; rw [← h2]; rfl
  · intro h1
    rw [h1, if_neg (by simp)]
    constructor
    · intro h2; unfold netlocOf at h2; simp only [h2]; rfl
    · intro h2; unfold netlocOf at h2; simp only [h2]; rfl

/-- The split of `file:`, an empty authority if `r` begins with `//`, and a path of quoted signs -/
theorem split_file {q : T} (h : ∀ c ∈ q, c ∈ TextLibs.Url.alwaysSafeSet ∨ c ∈ ([47] : T) ∨ c = 37) (abs : Bool) (ha : abs = true ↔ q.head? = some 47) :
    splitPure (cs "file:" ++ ((if abs then cs "//" else []) ++ q)) true = (some (cs "file"), if abs then some [] else none, q, none, none) := by
  have safe : ∀ c ∈ TextLibs.Url.alwaysSafeSet, c ≠ 35 ∧ c ≠ 63 ∧ c ≠ 9 ∧ c ≠ 10 ∧ c ≠ 13 := by decide +kernel
  have hq : ∀ c ∈ q, c ≠ 35 ∧ c ≠ 63 ∧ c ≠ 9 ∧ c ≠ 10 ∧ c ≠ 13 := fun c hc => by
    rcases h c hc with h | h | h
    · exact safe c h
    · simp at h; subst h; decide
    · subst h; decide
  have hr : TextLibs.Url.removeUnsafe q = q := by
    unfold TextLibs.Url.removeUnsafe
    rw [List.filter_filter, List.filter_filter, List.filter_eq_self]
    intro c hc; obtain ⟨_, _, h1, h2, h3⟩ := hq c hc; simp [h1, h2, h3]
  have h35 : 35 ∉ q := fun hc => (hq 35 hc).1 rfl
  have h63 : 63 ∉ q := fun hc => (hq 63 hc).2.1 rfl
  have f1 : TextLibs.Url.fragStage true q = (q, none) := by unfold TextLibs.Url.fragStage; rw [if_neg (by simpa using h35)]
  have f2 : TextLibs.Url.queryStage q = (q, none) := by unfold TextLibs.Url.queryStage; rw [if_neg (by simpa using h63)]
  have e0 : TextLibs.Url.removeUnsafe (TextLibs.Url.lstripC0 (cs "file:" ++ ((if abs then cs "//" else []) ++ q))) = cs "file:" ++ ((if abs then cs "//" else []) ++ q) := by
    have : TextLibs.Url.lstripC0 (cs "file:" ++ ((if abs then cs "//" else []) ++ q)) = cs "file:" ++ ((if abs then cs "//" else []) ++ q) := rfl
    rw [this]; conv => rhs; rw [← hr]
    unfold TextLibs.Url.removeUnsafe; simp only [List.filter_append]; cases abs <;> rfl
  have e1 : ∀ r, TextLibs.Url.schemeOf (cs "file:" ++ r) = (some (cs "file"), r) := fun r => rfl
  have e2 : TextLibs.Url.netPure ((if abs then cs "//" else []) ++ q) = (if abs then some [] else none, q) := by
    cases abs with
    | true =>
      cases q with
      | nil => simp at ha
      | cons c q => obtain rfl : c = 47 := by simpa using ha
                    rfl
    | false =>
      unfold TextLibs.Url.netPure
      simp only [Bool.false_eq_true, if_false, List.nil_append]
      rw [if_neg]
      intro h; have : q.head? = some 47 := by cases q <;> simp_all
      exact absurd (ha.2 this) (by simp)
  unfold splitPure TextLibs.Url.restOf
  simp only [e0, e1, e2, f1, f2]

theorem pathBack_spec : PathBackSpec pathToUrl urlToPath := by
  intro enc hE nf ip loc unq hl hu path b add hb
  refine ⟨_, (pathToUrl_spec enc hE path add).1 b hb, ?_⟩
  have hs := quoted_set (sb := [47]) (hE.byte _ _ hb)
  have e0 : (if add then (if add then cs "file:" else []) ++ (if path.head? = some 47 then cs "//" else []) ++ b.flatMap (quoteSpec [47])
      else cs "file:" ++ ((if add then cs "file:" else []) ++ (if path.head? = some 47 then cs "//" else []) ++ b.flatMap (quoteSpec [47]))) =
      cs "file:" ++ ((if decide (path.head? = some 47) then cs "//" else []) ++ b.flatMap (quoteSpec [47])) := by
    cases add <;> simp
  have hh : decide (path.head? = some 47) = true ↔ (b.flatMap (quoteSpec [47])).head? = some 47 := by
    rw [decide_eq_true_iff]
    constructor
    · intro h
      cases path with
      | nil => cases h
      | cons c t =>
        obtain rfl : c = 47 := by simpa using h
        cases ht : enc t with
        | error e => obtain ⟨e', h2⟩ := hE.bad t e ht; rw [h2] at hb; cases hb
        | ok b' => rw [hE.slash t b' ht] at hb; injection hb with hb; subst hb; rw [quoted_slash]; rfl
    · intro h
      cases b with
      | nil => simp at h
      | cons x b =>
        have : x = 47 := by
          rw [List.flatMap_cons] at h
          unfold quoteSpec at h
          split at h <;> simp at h
          exact h
        subst this
        obtain ⟨t, rfl⟩ := hE.first _ _ hb; rfl
  have sp := split_file hs _ hh
  have r := urlToPath_spec nf ip loc unq _ add _ e0.symm
  have hr : refused nf ip (cs "file:" ++ ((if decide (path.head? = some 47) then cs "//" else []) ++ b.flatMap (quoteSpec [47]))) = none := by
    unfold refused; rw [sp]; dsimp only; cases decide (path.head? = some 47) <;> rfl
  have hnl : netlocOf (cs "file:" ++ ((if decide (path.head? = some 47) then cs "//" else []) ++ b.flatMap (quoteSpec [47]))) = [] := by
    unfold netlocOf; rw [sp]; dsimp only; split <;> rfl
  have := ((r.2 hr).2 (by rw [sp])).2 (by rw [hnl]; exact hl)
  rw [this]; unfold pathOf; rw [sp]; dsimp only; rw [hu _ _ hb]

/-! ## `urlretrieve` (`:194-252`) -/

/-- What happens to the response and to the file: `open` with the name, or `none` for a new temporary file -/
inductive Rev | openFile (name : Option T) | hook (n : Nat) (bs size : Int) | write (b : List Nat) | closeFile | closeResponse
deriving DecidableEq
def hookIf (hook : Bool) (n : Nat) (size : Int) : List Rev := if hook then [.hook n 8192 size] else []
/-- `while block := fp.read(bs)`: `blocks` are the answers of `read`; after them it gives nothing. -/
def blocksLoop (hook : Bool) (size : Int) : List (List Nat) → (read blocknum : Nat) → List Rev → Nat × List Rev
  | [], read, _, log => (read, log)
  | block :: r, read, blocknum, log =>
    if block = [] then (read, log)
    else blocksLoop hook size r (read + block.length) (blocknum + 1) (log ++ [.write block] ++ hookIf hook (blocknum + 1) size)
/-- `clen` is `int(headers["Content-Length"])`, if there is one; `tmp` the name of the temporary file. The
result is the name in it, with the headers of the response. -/
def urlretrieve (urlType : Option T) (normpath tmp : T) (filename : Option T) (hook : Bool) (clen : Option (Except V Int)) (blocks : List (List Nat)) : List Rev × Except V T :=
  if urlType = some (cs "file") ∧ filename.getD [] = [] then ([.closeResponse], .ok normpath)
  else
    let (log, name) := if filename.getD [] ≠ [] then ([.openFile filename], filename.getD []) else ([.openFile none], tmp)
    match clen.getD (.ok (-1)) with
    | .error e => (log ++ [.closeFile, .closeResponse], .error e)
    | .ok size =>
      let log := log ++ hookIf hook 0 size
      let (read, log) := blocksLoop hook size blocks 0 0 log
      let log := log ++ [.closeFile, .closeResponse]
      if size ≥ 0 ∧ (read : Int) < size then
        (log, .error (.exc "ContentTooShortError" [.str (cs ("retrieval incomplete: got only " ++ toString read ++ " out of " ++ toString size ++ " bytes")), .str name]))
      else (log, .ok name)

/-- **`urlretrieve(url, filename, reporthook)`**: for a `file:` URL and no name (None or empty) the path,
and nothing is written. Else into the file of the name, or a new temporary one, every block up to the
first empty one is written, in order; the hook, if there is one, is called with 0 before them and with
the number of the block after each, always with 8192 and the Content-Length, -1 if there is none; then
both files are closed. ContentTooShortError if the blocks are shorter together than the Content-Length;
else the name of the file. -/
def RetrieveSpec (F : Option T → T → T → Option T → Bool → Option (Except V Int) → List (List Nat) → List Rev × Except V T) : Prop :=
  ∀ urlType normpath tmp filename hook clen blocks,
    ((urlType = some (cs "file") ∧ (filename = none ∨ filename = some [])) → F urlType normpath tmp filename hook clen blocks = ([.closeResponse], .ok normpath)) ∧
    ∀ f name, ((filename = none ∨ filename = some []) → f = none ∧ name = tmp ∧ urlType ≠ some (cs "file")) → (∀ n, filename = some n → n ≠ [] → f = some n ∧ name = n) →
      (∀ e, clen = some (.error e) → F urlType normpath tmp filename hook clen blocks = ([.openFile f, .closeFile, .closeResponse], .error e)) ∧
      ∀ size, (clen = none ∧ size = -1) ∨ clen = some (.ok size) →
        ∀ full rest, blocks = full ++ rest → [] ∉ full → (rest = [] ∨ ∃ r, rest = [] :: r) →
          let calls := fun n => if hook then [Rev.hook n 8192 size] else []
          (F urlType normpath tmp filename hook clen blocks).1 =
            .openFile f :: calls 0 ++ ((full.zipIdx 1).flatMap fun p => .write p.1 :: calls p.2) ++ [.closeFile, .closeResponse] ∧
          ((full.flatten.length : Int) < size → (F urlType normpath tmp filename hook clen blocks).2 = .error (.exc "ContentTooShortError"
            [.str (cs ("retrieval incomplete: got only " ++ toString full.flatten.length ++ " out of " ++ toString size ++ " bytes")), .str name])) ∧
          (size ≤ full.flatten.length → (F urlType normpath tmp filename hook clen blocks).2 = .ok name)

theorem blocks_all (hook : Bool) (size : Int) (rest : List (List Nat)) (hr : rest = [] ∨ ∃ r, rest = [] :: r) : ∀ (full : List (List Nat)) (read n : Nat) (log : List Rev), [] ∉ full →
    blocksLoop hook size (full ++ rest) read n log = (read + full.flatten.length, log ++ (full.zipIdx (n + 1)).flatMap fun p => .write p.1 :: hookIf hook p.2 size)
  | [], read, n, log, _ => by
    rcases hr with rfl | ⟨r, rfl⟩ <;> simp [blocksLoop]
  | b :: full, read, n, log, h => by
    simp only [List.mem_cons, not_or] at h
    rw [List.cons_append, blocksLoop, if_neg (Ne.symm h.1), blocks_all hook size rest hr full _ _ _ h.2]
    simp [List.zipIdx_cons, Nat.add_assoc]
theorem retrieve_spec : RetrieveSpec urlretrieve := by
  intro urlType normpath tmp filename hook clen blocks
  have hg : filename.getD [] = [] ↔ filename = none ∨ filename = some [] := by cases filename <;> simp
  refine ⟨fun h => by unfold urlretrieve; rw [if_pos ⟨h.1, hg.2 h.2⟩], fun f name h1 h2 => ?_⟩
  have key : urlretrieve urlType normpath tmp filename hook clen blocks = match clen.getD (.ok (-1)) with
      | .error e => ([.openFile f] ++ [.closeFile, .closeResponse], .error e)
      | .ok size =>
        let (read, log) := blocksLoop hook size blocks 0 0 ([.openFile f] ++ hookIf hook 0 size)
        let log := log ++ [.closeFile, .closeResponse]
        if size ≥ 0 ∧ (read : Int) < size then
          (log, .error (.exc "ContentTooShortError" [.str (cs ("retrieval incomplete: got only " ++ toString read ++ " out of " ++ toString size ++ " bytes")), .str name]))
        else (log, .ok name) := by
    unfold urlretrieve
    by_cases h3 : filename.getD [] = []
    · obtain ⟨rfl, rfl, h4⟩ := h1 (hg.1 h3)
      rw [if_neg (fun h => h4 h.1)]; simp only [h3, ne_eq, not_true, if_false]
    · obtain ⟨n, rfl⟩ : ∃ n, filename = some n := by cases filename with | none => exact absurd rfl h3 | some n => exact ⟨n, rfl⟩
      obtain ⟨rfl, rfl⟩ := h2 n rfl h3
      rw [if_neg (fun h => h3 h.2)]; simp only [h3, ne_eq, not_false_iff, if_true]; rfl
  rw [key]
  refine ⟨fun e h => by rw [h]; rfl, fun size hs full rest hb hf hr => ?_⟩
  have hz : clen.getD (.ok (-1)) = .ok size := by rcases hs with ⟨rfl, rfl⟩ | rfl <;> rfl
  rw [hz, hb]
  simp only [blocks_all hook size rest hr full _ _ _ hf, Nat.zero_add]
  by_cases h3 : (full.flatten.length : Int) < size
  · rw [if_pos ⟨by omega, h3⟩]
    exact ⟨by simp [hookIf], fun _ => rfl, fun h => absurd h (by omega)⟩
  · rw [if_neg (fun h => h3 h.2)]
    exact ⟨by simp [hookIf], fun h => absurd h h3, fun _ => rfl⟩

end PyLean.CoreLibs.ValMod.Uq
