import PyLean.CoreLibs.ValMod.UqPath

/-! # Wrong bodies for `UqPath.lean`, each refuted on actual values; the closed statements -/

namespace PyLean.CoreLibs.ValMod.Uq.PathWrong

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (cs)
open PyLean.CoreLibs.ValMod.Uq
open PyLean.TextLibs.Url (quoteSpec splitPure)

def okT (r : Except V T) : Option T := r.toOption
def ip0 : T → Option Bool := fun _ => none

/-! `request_host` -/
abbrev RhF := (T → T) → (T → Option Bool) → T → Option T → Except V T
/-- The port stays. -/
def rhPort : RhF := fun nf ip u h => (requestHostU nf ip u h).map fun _ => lower (if netlocOf u = [] then h.getD [] else netlocOf u)
/-- The header Host before the URL. -/
def rhHeader : RhF := fun nf ip u h => match h with | some h => .ok (lower (cutPort h)) | none => requestHostU nf ip u h
/-- Not in lower case. -/
def rhCase : RhF := fun nf ip u h => (requestHostU nf ip u h).map fun _ => cutPort (if netlocOf u = [] then h.getD [] else netlocOf u)
/-- Cut at the first colon. -/
def rhColon : RhF := fun nf ip u h => (requestHostU nf ip u h).map fun r => r.takeWhile (· ≠ 58)
theorem rh_no (F : RhF) (u : T) (h : Option T) (hr : refused id ip0 u = none) (hd : okT (F id ip0 u h) ≠ okT (requestHostU id ip0 u h)) : ¬RequestHostSpec F := fun hF => by
  have h1 := (hF id ip0 u h).2 _ rfl hr
  have h2 := (requestHost_spec id ip0 u h).2 _ rfl hr
  by_cases e : EndsNum 58 (if netlocOf u = [] then h.getD [] else netlocOf u)
  · obtain ⟨b, d, x, e1, e2, e3, e4⟩ := e
    exact hd (by rw [h1.1 b d x e1 e2 e3 e4, h2.1 b d x e1 e2 e3 e4])
  · exact hd (by rw [h1.2 e, h2.2 e])
theorem not_rhPort : ¬RequestHostSpec rhPort := rh_no _ (cs "http://h:80/") none (by rfl) (by decide +kernel)
theorem not_rhHeader : ¬RequestHostSpec rhHeader := rh_no _ (cs "http://h/") (some (cs "g")) (by rfl) (by decide +kernel)
theorem not_rhCase : ¬RequestHostSpec rhCase := rh_no _ (cs "http://H/") none (by rfl) (by decide +kernel)
theorem not_rhColon : ¬RequestHostSpec rhColon := rh_no _ (cs "http://h:80x/") none (by rfl) (by decide +kernel)

/-! `Request.full_url` -/
/-- Cut at the first `#`. -/
def fuFirst : T → T × Option T := fun t => TextLibs.Url.part 35 (TextLibs.Url.unwrap t)
/-- The fragment stays in the URL. -/
def fuKeep : T → T × Option T := fun t => (TextLibs.Url.unwrap t, (fullUrl t).2)
/-- `URL:` stays. -/
def fuUrl : T → T × Option T := fun t =>
  let x := TextLibs.Url.stripWs t
  TextLibs.Url.splittag (if x.take 1 == [60] && x.reverse.take 1 == [62] then TextLibs.Url.stripWs ((x.drop 1).dropLast) else x)
/-- An empty fragment is none. -/
def fuEmpty : T → T × Option T := fun t => let r := fullUrl t; (r.1, if r.2 = some [] then none else r.2)
theorem fu_no (F : T → T × Option T) (t : T) (hd : F t ≠ fullUrl t) : ¬FullUrlSpec F := fun hF => by
  obtain ⟨⟨c, hc⟩, h⟩ := hF t
  have h1 := h c hc; have h2 := (fullUrl_spec t).2 c hc
  by_cases e : 35 ∈ c
  · rcases hr : TextLibs.Url.rpart 35 c with ⟨_ | a, f⟩
    · exact (TextLibs.Url.rpart_none hr).2 e
    · obtain ⟨e1, e2⟩ := TextLibs.Url.rpart_some hr
      exact hd (by rw [h1.2 a f e1 e2, h2.2 a f e1 e2])
  · exact hd (by rw [h1.1 e, h2.1 e])
theorem not_fuFirst : ¬FullUrlSpec fuFirst := fu_no _ (cs "a#b#c") (by decide +kernel)
theorem not_fuKeep : ¬FullUrlSpec fuKeep := fu_no _ (cs "a#b") (by decide +kernel)
theorem not_fuUrl : ¬FullUrlSpec fuUrl := fu_no _ (cs "<URL:a>") (by decide +kernel)
theorem not_fuEmpty : ¬FullUrlSpec fuEmpty := fu_no _ (cs "a#") (by decide +kernel)

/-! `data_open` -/
abbrev DaF := (List Nat → Except V (List Nat)) → T → Except V (T × List Nat)
def okD (r : Except V (T × List Nat)) : Option (T × List Nat) := r.toOption
/-- Cut at the last comma. -/
def daLast : DaF := fun b u => match TextLibs.Url.rpart 44 u with
  | (some a, d) => (dataOpen b (a.takeWhile (· ≠ 58) ++ 58 :: 44 :: d)).map fun r => (dataHead ((a.dropWhile (· ≠ 58)).drop 1) r.2.length, r.2)
  | _ => .error unpack
/-- `%XX` is left. -/
def daQuote : DaF := fun b u => dataOpen b (u.flatMap fun c => if c = 37 then cs "%25" else [c])
/-- `;base64` stays in the media type. -/
def daType : DaF := fun b u => (dataOpen b u).map fun r => (dataHead ((TextLibs.Url.part 44 ((u.dropWhile (· ≠ 58)).drop 1)).1) r.2.length, r.2)
/-- The length of the text instead of the bytes. -/
def daLength : DaF := fun b u => (dataOpen b u).map fun r => (dataHead ((TextLibs.Url.part 44 ((u.dropWhile (· ≠ 58)).drop 1)).1) ((u.dropWhile (· ≠ 44)).drop 1).length, r.2)
theorem da_no (F : DaF) (m d : T) (hm : 44 ∉ m) (hc : ∀ c ∈ m, ¬(c < 32 ∨ c = 127)) (b : List Nat) (hb : okD (.ok (dataHead m (TextLibs.Url.scan b).length, TextLibs.Url.scan b)) ≠ okD (F .ok (cs "data" ++ 58 :: (m ++ 44 :: d))))
    (h64 : ¬∃ m0, m = m0 ++ cs ";base64") (hu : utf8S d = .ok b) : ¬DataOpenSpec F := fun hF =>
  hb (by rw [((((hF .ok).2.1 (cs "data") m d (by decide) hm).2 hc).2 b hu).1 h64])
theorem no64 {m : T} (h : (cs ";base64").isSuffixOf m = false) : ¬∃ m0, m = m0 ++ cs ";base64" := by
  rintro ⟨a, rfl⟩; rw [Bool.eq_false_iff] at h; exact h (List.isSuffixOf_iff_suffix.2 ⟨a, rfl⟩)
theorem not_daLast : ¬DataOpenSpec daLast := da_no _ [] (cs "a,b") (by decide) (by decide) (cs "a,b") (by decide +kernel) (no64 (by decide)) (utf8S_ascii (by decide))
theorem not_daQuote : ¬DataOpenSpec daQuote := da_no _ [] (cs "%41") (by decide) (by decide) (cs "%41") (by decide +kernel) (no64 (by decide)) (utf8S_ascii (by decide))
theorem not_daLength : ¬DataOpenSpec daLength := da_no _ (cs "a/b") (cs "%41") (by decide) (by decide) (cs "%41") (by decide +kernel) (no64 (by decide)) (utf8S_ascii (by decide))
theorem not_daType : ¬DataOpenSpec daType := fun hF => by
  have := ((((hF .ok).2.1 (cs "data") (cs "a/b;base64") [] (by decide) (by decide)).2 (by decide)).2 [] (utf8S_ascii (by simp))).2 (cs "a/b") rfl |>.2 [] (by rw [TextLibs.Url.scan_nil])
  exact absurd (congrArg okD this) (by decide +kernel)

/-! `pathname2url`, with an encoding for ASCII -/
def enc0 (t : T) : Except V (List Nat) := if t.all (· < 128) then .ok t else .error .none
theorem codec0 : Codec enc0 := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · intro t b h; unfold enc0 at h ⊢; split at h
    · rename_i h1; injection h with h; subst h; rw [if_pos (by simpa using h1)]
    · cases h
  · intro t e h; unfold enc0 at h ⊢; split at h
    · cases h
    · rename_i h1; exact ⟨_, if_neg (by simpa using h1)⟩
  · intro t b h; unfold enc0 at h; split at h
    · injection h with h; exact ⟨b, h⟩
    · cases h
  · intro t b h x hx; unfold enc0 at h; split at h
    · rename_i h1; injection h with h; subst h; have := List.all_eq_true.1 h1 x hx; simp at this; omega
    · cases h
abbrev PuF := (T → Except V (List Nat)) → T → Bool → Except V T
/-- No empty authority: `//a` would be one. -/
def puAbs : PuF := fun enc p add => (enc p).map fun b => (if add then cs "file:" else []) ++ b.flatMap (quoteSpec [47])
/-- `/` is quoted too. -/
def puSlash : PuF := fun enc p add => (enc p).map fun b => (if add then cs "file:" else []) ++ (if p.head? = some 47 then cs "//" else []) ++ b.flatMap (quoteSpec [])
/-- `file://` before every path. -/
def puRel : PuF := fun enc p add => (enc p).map fun b => (if add then cs "file://" else []) ++ b.flatMap (quoteSpec [47])
theorem pu_no (F : PuF) (p : T) (add : Bool) (hp : enc0 p = .ok p)
    (hd : okT (F enc0 p add) ≠ some ((if add then cs "file:" else []) ++ (if p.head? = some 47 then cs "//" else []) ++ p.flatMap (quoteSpec [47]))) : ¬PathToUrlSpec F := fun hF =>
  hd (by rw [(hF enc0 codec0 p add).1 p hp]; rfl)
theorem not_puAbs : ¬PathToUrlSpec puAbs := pu_no _ (cs "/a") false rfl (by decide +kernel)
theorem not_puSlash : ¬PathToUrlSpec puSlash := pu_no _ (cs "a/b") false rfl (by decide +kernel)
theorem not_puRel : ¬PathToUrlSpec puRel := pu_no _ (cs "a") true rfl (by decide +kernel)

/-! `url2pathname` -/
abbrev UpF := (T → T) → (T → Option Bool) → (T → Bool) → (T → T) → T → Bool → Except V T
/-- The query stays in the path. -/
def upQuery : UpF := fun nf ip l q u n => (urlToPath nf ip l q u n).map fun p => match (splitPure (if n then u else cs "file:" ++ u) true).2.2.2.1 with | some x => p ++ 63 :: q x | none => p
/-- Every authority is taken for local. -/
def upLocal : UpF := fun nf ip _ q u n => urlToPath nf ip (fun _ => true) q u n
/-- Not unquoted. -/
def upQuoted : UpF := fun nf ip l _ u n => urlToPath nf ip l id u n
/-- Any scheme goes. -/
def upScheme : UpF := fun nf ip l q u n => if n && !(cs "file:").isPrefixOf u then .ok (q (pathOf u)) else urlToPath nf ip l q u n
theorem up_ok (F : UpF) (q : T → T) (u : T) (hr : refused id ip0 (cs "file:" ++ u) = none) (hs : (splitPure (cs "file:" ++ u) true).1 = some (cs "file"))
    (hd : okT (F id ip0 (fun _ => true) q u false) ≠ some (q (pathOf (cs "file:" ++ u)))) : ¬UrlToPathSpec F := fun hF =>
  hd (by rw [(((hF id ip0 (fun _ => true) q u false _ rfl).2 hr).2 hs).2 rfl]; rfl)
theorem not_upQuery : ¬UrlToPathSpec upQuery := up_ok _ id (cs "a?b") rfl rfl (by decide +kernel)
theorem not_upQuoted : ¬UrlToPathSpec upQuoted := up_ok _ TextLibs.Url.scan (cs "%41") rfl rfl (by
  rw [show TextLibs.Url.scan (pathOf (cs "file:" ++ cs "%41")) = [65] by rw [show pathOf (cs "file:" ++ cs "%41") = cs "%41" by rfl]; simp [TextLibs.Url.scan.eq_def, cs, TextLibs.Url.isHex, TextLibs.Url.hexVal, TextLibs.Url.isAsciiDigit]]
  decide +kernel)
theorem not_upLocal : ¬UrlToPathSpec upLocal := fun hF => by
  have := (((hF id ip0 (fun a => a = []) id (cs "//h/a") false _ rfl).2 rfl).2 rfl).1 rfl
  exact absurd (congrArg okT this) (by decide +kernel)
theorem not_upScheme : ¬UrlToPathSpec upScheme := fun hF => by
  have := ((hF id ip0 (fun _ => true) id (cs "http:/a") true _ rfl).2 rfl).1 (by decide +kernel)
  exact absurd (congrArg okT this) (by decide +kernel)

/-! `urlretrieve` -/
abbrev RvF := Option T → T → T → Option T → Bool → Option (Except V Int) → List (List Nat) → List Rev × Except V T
/-- The hook gets the number of the block before. -/
def rvHook : RvF := fun u n t f h c b => let r := urlretrieve u n t f h c b; (r.1.map fun e => match e with | .hook k bs s => .hook (k - 1) bs s | e => e, r.2)
/-- A block shorter than 8192 is taken for the last. -/
def rvShort : RvF := fun u n t f h c b => let l := b.takeWhile fun x => x.length == 8192; urlretrieve u n t f h c (l ++ (b.drop l.length).take 1)
/-- Too many bytes are an error too. -/
def rvLong : RvF := fun u n t f h c b => let r := urlretrieve u n t f h c b; match c with
  | some (.ok s) => if (b.flatten.length : Int) > s then (r.1, .error unpack) else r
  | _ => r
/-- An empty name is a name. -/
def rvName : RvF := fun u n t f h c b => if f = some [] then let r := urlretrieve none n t (some [120]) h c b; (r.1.map fun e => match e with | .openFile _ => .openFile (some []) | e => e, r.2.map fun _ => []) else urlretrieve u n t f h c b
theorem rv_log (F : RvF) (h : Bool) (l : List (List Nat)) (hl : [] ∉ l)
    (hd : (F none [] [116] none h none l).1 ≠ .openFile none :: (if h then [Rev.hook 0 8192 (-1)] else []) ++ ((l.zipIdx 1).flatMap fun p => .write p.1 :: (if h then [Rev.hook p.2 8192 (-1)] else [])) ++ [.closeFile, .closeResponse]) :
    ¬RetrieveSpec F := fun hF =>
  hd (((hF none [] [116] none h none l).2 none [116] (fun _ => ⟨rfl, rfl, by simp⟩) (by simp)).2 (-1) (.inl ⟨rfl, rfl⟩) l [] (by simp) hl (.inl rfl)).1
theorem not_rvHook : ¬RetrieveSpec rvHook := rv_log _ true [[1]] (by decide) (by decide +kernel)
theorem not_rvShort : ¬RetrieveSpec rvShort := rv_log _ false [[1], [2]] (by decide) (by decide +kernel)
theorem not_rvLong : ¬RetrieveSpec rvLong := fun hF => by
  have := (((hF none [] [116] none false (some (.ok 1)) [[1, 2]]).2 none [116] (fun _ => ⟨rfl, rfl, by simp⟩) (by simp)).2 1 (.inr rfl) [[1, 2]] [] rfl (by decide) (.inl rfl)).2.2 (by decide)
  exact absurd (congrArg okT this) (by decide +kernel)
theorem not_rvName : ¬RetrieveSpec rvName := fun hF => by
  have := (((hF none [] [116] (some []) false none []).2 none [116] (fun _ => ⟨rfl, rfl, by simp⟩) (by simp)).2 (-1) (.inl ⟨rfl, rfl⟩) [] [] rfl (by decide) (.inl rfl)).2.2 (by decide)
  exact absurd (congrArg okT this) (by decide +kernel)

end PyLean.CoreLibs.ValMod.Uq.PathWrong

namespace PyLean.CoreLibs.ValMod.Uq

def UrlTextValues : Prop := RequestHostSpec requestHostU ∧ FullUrlSpec fullUrl
theorem urlTextValues : UrlTextValues := ⟨requestHost_spec, fullUrl_spec⟩
def DataOpenValues : Prop := DataOpenSpec dataOpen
theorem dataOpenValues : DataOpenValues := dataOpen_spec
def PathValues : Prop := PathToUrlSpec pathToUrl ∧ UrlToPathSpec urlToPath ∧ PathBackSpec pathToUrl urlToPath
theorem pathValues : PathValues := ⟨pathToUrl_spec, urlToPath_spec, pathBack_spec⟩
def RetrieveValues : Prop := RetrieveSpec urlretrieve
theorem retrieveValues : RetrieveValues := retrieve_spec

end PyLean.CoreLibs.ValMod.Uq
