import PyLean.TextLibs.Dom.BuilderRun

/-! `xml.dom.xmlbuilder`: the baseURI of `DOMEntityResolver.resolveEntity` as a text (Lib/xml/dom/xmlbuilder.py:215-235), and functions that the laws of BuilderRun.lean refuse. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Dom.Bld

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Dom PyLean.UnicodeObj

/-- The schemes whose URIs can have params (`uses_params`, Lib/urllib/parse.py:64-66) -/
def schemes : List T := ["ftp", "hdl", "prospero", "http", "imap", "https", "shttp", "rtsp", "rtsps", "rtspu", "sip", "sips", "mms", "sftp", "tel"].map cs
/-- No tab, line feed or carriage return, which urlsplit takes out, and none of the characters l -/
def Free (l : List Nat) (t : T) : Prop := ∀ c ∈ t, c ≠ 9 ∧ c ≠ 10 ∧ c ≠ 13 ∧ c ∉ l
/-- A mark and the text behind it, or nothing -/
abbrev mark := Url.opt
theorem part_hit (c : Nat) (a b : T) (h : c ∉ a) : Url.part c (a ++ c :: b) = (a, some b) := by
  induction a with
  | nil => simp [Url.part]
  | cons x a ih => simp only [List.mem_cons, not_or] at h; rw [List.cons_append, Url.part_cons, if_neg (Ne.symm h.1), ih h.2]
theorem part_miss (c : Nat) (a : T) (h : c ∉ a) : Url.part c a = (a, none) := by
  induction a with
  | nil => rfl
  | cons x a ih => simp only [List.mem_cons, not_or] at h; rw [Url.part_cons, if_neg (Ne.symm h.1), ih h.2]
theorem part_opt (c : Nat) (a : T) (x : Option T) (h : c ∉ a) : Url.part c (a ++ mark c x) = (a, x) := by
  cases x with
  | none => simpa [mark, Url.opt] using part_miss c a h
  | some b => simpa [mark, Url.opt] using part_hit c a b h
theorem free_opt {l : List Nat} {c : Nat} (hc : c ≠ 9 ∧ c ≠ 10 ∧ c ≠ 13) {x : Option T} (h : ∀ y, x = some y → Free l y) : Free [] (mark c x) := by
  cases x with
  | none => simp [mark, Url.opt, Free]
  | some b =>
    intro d hd; simp only [mark, Url.opt, List.singleton_append, List.mem_cons] at hd
    rcases hd with rfl | hd
    · simp [hc]
    · have := h b rfl d hd; simp [this]
theorem free_mem {l : List Nat} {t : T} (h : Free l t) {c : Nat} (hc : c ∈ l) : c ∉ t := fun m => (h c m).2.2.2 hc
theorem free_nil {l : List Nat} {t : T} (h : Free l t) : Free [] t := fun c m => by have := h c m; simp [this]
theorem free_app {a b : T} (h : Free [] a) (k : Free [] b) : Free [] (a ++ b) := fun c m => (List.mem_append.1 m).elim (h c) (k c)
theorem remove_free {t : T} (h : Free [] t) : Url.removeUnsafe t = t := by
  unfold Url.removeUnsafe
  rw [List.filter_filter, List.filter_filter, List.filter_eq_self]
  intro c m; have := h c m; simp [this]
theorem mark_no (c d : Nat) (hc : c ≠ d) {l : List Nat} (hl : d ∈ l) {x : Option T} (h : ∀ y, x = some y → Free l y) : d ∉ mark c x := by
  cases x with
  | none => simp [mark, Url.opt]
  | some b => simp only [mark, Url.opt, List.singleton_append, List.mem_cons, not_or]; exact ⟨hc.symm, free_mem (h b rfl) hl⟩
/-- urlsplit of a text with all six parts -/
theorem split_text {s n p' : T} {a q f : Option T} (hs : s ∈ schemes) (hn : Free [47, 63, 35] n) (hp : Free [63, 35] (47 :: p')) (ha : ∀ y, a = some y → Free [47, 63, 35] y) (hq : ∀ y, q = some y → Free [35] y) (hf : ∀ y, f = some y → Free [] y) :
    Url.splitPure (s ++ cs "://" ++ n ++ (47 :: p') ++ mark 59 a ++ mark 63 q ++ mark 35 f) true = (some s, some n, (47 :: p') ++ mark 59 a, q, f) := by
  have S : ∀ s ∈ schemes, s ≠ [] ∧ 58 ∉ s ∧ Free [] s ∧ Url.isC0Space (s.headD 0) = false ∧ Url.isAsciiAlpha (s.headD 0) = true ∧ s.all Url.isSchemeChar = true ∧ s.map UnicodeObj.pyToLower = s := by unfold Free; decide +kernel
  obtain ⟨s0, s1, s2, s3, s4, s5, s6⟩ := S s hs
  obtain ⟨c, r, rfl⟩ : ∃ c r, s = c :: r := by cases s with | nil => exact absurd rfl s0 | cons c r => exact ⟨c, r, rfl⟩
  have F : Free [] ((c :: r) ++ cs "://" ++ n ++ (47 :: p') ++ mark 59 a ++ mark 63 q ++ mark 35 f) :=
    free_app (free_app (free_app (free_app (free_app (free_app s2 (by unfold Free; decide)) (free_nil hn)) (free_nil hp)) (free_opt (by decide) ha)) (free_opt (by decide) hq)) (free_opt (by decide) hf)
  have L : Url.lstripC0 ((c :: r) ++ cs "://" ++ n ++ (47 :: p') ++ mark 59 a ++ mark 63 q ++ mark 35 f) = (c :: r) ++ cs "://" ++ n ++ (47 :: p') ++ mark 59 a ++ mark 63 q ++ mark 35 f := by
    unfold Url.lstripC0; simp only [List.cons_append, List.dropWhile_cons]; rw [if_neg (by simpa using s3)]
  unfold Url.splitPure; rw [L, remove_free F]
  have E : (c :: r) ++ cs "://" ++ n ++ (47 :: p') ++ mark 59 a ++ mark 63 q ++ mark 35 f = (c :: r) ++ 58 :: (47 :: 47 :: (n ++ 47 :: (p' ++ mark 59 a ++ mark 63 q ++ mark 35 f))) := by
    rw [show cs "://" = [58, 47, 47] from by decide]; simp
  have H : Url.schemeOf ((c :: r) ++ cs "://" ++ n ++ (47 :: p') ++ mark 59 a ++ mark 63 q ++ mark 35 f) = (some (c :: r), 47 :: 47 :: (n ++ 47 :: (p' ++ mark 59 a ++ mark 63 q ++ mark 35 f))) := by
    rw [E]; unfold Url.schemeOf; rw [Url.findIdx_prefix _ _ _ s1]; dsimp only
    rw [if_pos (by simp only [List.take_left']; simpa using ⟨by simpa using s4, by simpa using s5⟩), List.take_left' rfl, s6]
    congr 1
    rw [show (c :: r) ++ 58 :: (47 :: 47 :: (n ++ 47 :: (p' ++ mark 59 a ++ mark 63 q ++ mark 35 f))) = ((c :: r) ++ [58]) ++ (47 :: 47 :: (n ++ 47 :: (p' ++ mark 59 a ++ mark 63 q ++ mark 35 f))) from by simp]
    exact List.drop_left' (by simp)
  rw [H]; dsimp only
  have N : Url.netPure (47 :: 47 :: (n ++ 47 :: (p' ++ mark 59 a ++ mark 63 q ++ mark 35 f))) = (some n, ((47 :: p') ++ mark 59 a ++ mark 63 q) ++ mark 35 f) := by
    unfold Url.netPure; rw [if_pos (by simp)]
    have : ∀ c ∈ n, Url.notDelim c = true := fun c m => by have := (hn c m).2.2.2; simp at this; simp [Url.notDelim, Url.isDelim, this]
    simp only [List.drop_succ_cons, List.drop_zero]
    rw [List.takeWhile_append_of_pos this, List.dropWhile_append_of_pos this]
    simp [Url.notDelim, Url.isDelim]
  unfold Url.restOf; rw [N]; dsimp only
  have p1 : 35 ∉ (47 :: p') ++ mark 59 a := by
    rw [List.mem_append, not_or]; exact ⟨free_mem hp (by simp), mark_no 59 35 (by decide) (by simp) ha⟩
  have p2 : 63 ∉ (47 :: p') ++ mark 59 a := by
    rw [List.mem_append, not_or]; exact ⟨free_mem hp (by simp), mark_no 59 63 (by decide) (by simp) ha⟩
  have p3 : 35 ∉ (47 :: p') ++ mark 59 a ++ mark 63 q := by
    rw [List.mem_append, not_or]; exact ⟨p1, mark_no 63 35 (by decide) (by simp) hq⟩
  unfold Url.fragStage Url.queryStage; simp only [Bool.true_and, Url.part_if]
  rw [part_opt 35 _ f p3]; dsimp only
  rw [part_opt 63 _ q p2]
/-- The systemId is `s://n` and a path that ends with a name, then `;params`, `?query` and `#fragment`, each there or not. Then the baseURI is the same text with `Dir` of the path for the path; an empty params, query or fragment loses its mark. Any state, any answers of the three calls. Each path has just one `Dir`. -/
def BaseLaw (f : Opens) : Prop := (∀ p, ∃ d, Dir p d ∧ ∀ d', Dir p d' → d' = d) ∧ ∀ (σ : Type) (w : World σ) (z : σ) (pub o b c : V) (z1 z2 z3 : σ) (s n p' g last : T) (a q x : Option T),
  s ∈ schemes → n ≠ [] → Free [47, 63, 35, 91, 93] n → (∀ d ∈ n, d < 128) → Free [63, 35] (47 :: p') → 47 :: p' = g ++ 47 :: last → last ≠ [] → 47 ∉ last → 59 ∉ last →
  (∀ y, a = some y → Free [47, 63, 35] y) → (∀ y, q = some y → Free [35] y) → (∀ y, x = some y → Free [] y) →
  let t := s ++ cs "://" ++ n ++ (47 :: p') ++ mark 59 a ++ mark 63 q ++ mark 35 x
  ∃ d, Dir (47 :: p') d ∧ Follows w (f.resolve w pub (.str t)) z [(.getOpener, o, z1), (.open_ o (.str t), b, z2), (.guess { byteStream := b, publicId := pub, systemId := .str t }, c, z3)]
    (.ok { byteStream := b, encoding := c, publicId := pub, systemId := .str t, baseURI := .str (s ++ cs "://" ++ n ++ d ++ mark 59 (Url.dropE a) ++ mark 63 (Url.dropE q) ++ mark 35 (Url.dropE x)) })
/-- A path with a slash is of one of the two forms in `Dir`. -/
theorem slash_form (p : T) (h : 47 ∈ p) : (∃ k t, 47 ∉ t ∧ p = List.replicate (k + 1) 47 ++ t) ∨ ∃ h c k t, 47 ∉ t ∧ c ≠ 47 ∧ p = h ++ [c] ++ List.replicate (k + 1) 47 ++ t := by
  induction p with
  | nil => simp at h
  | cons x r ih =>
    by_cases m : 47 ∈ r
    · rcases ih m with ⟨k, t, a, e⟩ | ⟨h, c, k, t, a, b, e⟩
      · by_cases q : x = 47
        · exact .inl ⟨k + 1, t, a, by rw [q, e, List.replicate_succ (n := k + 1)]; rfl⟩
        · exact .inr ⟨[], x, k, t, a, q, by rw [e]; simp⟩
      · exact .inr ⟨x :: h, c, k, t, a, b, by rw [e]; simp⟩
    · rcases List.mem_cons.1 h with q | q
      · exact .inl ⟨0, r, m, by rw [← q]; rfl⟩
      · exact absurd q m
theorem dir_unique {p d d' : T} (h : Dir p d) (k : Dir p d') : d = d' := by
  by_cases m : 47 ∈ p
  · rcases slash_form p m with ⟨i, t, a, e⟩ | ⟨g, c, i, t, a, b, e⟩
    · rw [h.2.1 i t a e, k.2.1 i t a e]
    · rw [h.2.2 g c i t a b e, k.2.2 g c i t a b e]
  · rw [h.1 m, k.1 m]
theorem dir_head {p d : T} (h : Dir (47 :: p) d) : ∃ r, d = 47 :: r := by
  rcases slash_form (47 :: p) (by simp) with ⟨i, t, a, e⟩ | ⟨g, c, i, t, a, b, e⟩
  · exact ⟨_, h.2.1 i t a e⟩
  · cases g with
    | nil => simp only [List.nil_append, List.singleton_append, List.cons_append, List.cons.injEq] at e; exact absurd e.1.symm b
    | cons y g => simp only [List.cons_append, List.cons.injEq] at e; exact ⟨g ++ [c, 47], by rw [h.2.2 (y :: g) c i t a b (by rw [e.2, ← e.1]; simp), ← e.1]; rfl⟩
theorem baseLaw_of {f : Opens} (H : OpenLaw f) : BaseLaw f := by
  refine ⟨fun p => ⟨_, dir_ok p, fun d' h => dir_unique h (dir_ok p)⟩, ?_⟩
  intro σ w z pub o b c z1 z2 z3 s n p' g last a q x hs n0 hn n1 hp hg l0 l1 l2 ha hq hx
  dsimp only
  have h := (H σ w z).2.2.2.2 pub (s ++ cs "://" ++ n ++ (47 :: p') ++ mark 59 a ++ mark 63 q ++ mark 35 x) o b c z1 z2 z3
  rw [split_text hs (fun c m => by have := hn c m; simp at this; simp [this]) hp ha hq hx] at h
  dsimp only at h
  have U : ∀ s ∈ schemes, Url.usesParams.contains s = true ∧ s ≠ [] := by decide +kernel
  obtain ⟨u1, u2⟩ := U s hs
  have P : Url.pathParams (some s) ((47 :: p') ++ mark 59 a) = (47 :: p', a) := by
    unfold Url.pathParams; simp only [Option.getD_some, u1, Bool.true_and]
    have J := Url.splitparamsSpec_proven ((47 :: p') ++ mark 59 a) true
    cases a with
    | none =>
      simp only [mark, Url.opt, List.append_nil] at J ⊢
      split
      · rw [(J.1 g last hg l1).1 l2]; rfl
      · rfl
    | some y =>
      simp only [mark, Url.opt, List.singleton_append] at J ⊢
      have e : ((47 :: p') ++ 59 :: y).contains 59 = true := by simp
      simp only [e, if_true]
      exact by
        have := (J.1 g (last ++ 59 :: y) (by rw [hg]; simp) (by
          simp only [List.mem_append, List.mem_cons, not_or]; exact ⟨l1, by decide, free_mem (ha y rfl) (by simp)⟩)).2 last y rfl l2
        rw [this, hg]
  rw [P] at h; dsimp only at h
  have K : Url.NetlocOk w.nfkc w.ipk (some n) := by
    rw [← Url.netlocChk_iff]
    have b1 : 91 ∉ n := free_mem hn (by simp)
    have b2 : 93 ∉ n := free_mem hn (by simp)
    unfold Url.netlocChk Url.bracketChk Url.checknetloc
    simp only [b1, b2, false_and, or_self, if_false, Except.bind]
    rw [if_pos (by simp only [Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq]; exact .inr n1)]
  obtain ⟨last', y, e⟩ : ∃ l y, last = l ++ [y] := ⟨last.dropLast, last.getLast l0, (List.dropLast_concat_getLast l0).symm⟩
  obtain ⟨d, D, F⟩ := (h.2 K).2 (g ++ 47 :: last') y (by rw [hg, e]; simp) (fun y0 => l1 (by rw [e, y0]; simp))
  refine ⟨d, D, ?_⟩
  obtain ⟨r, rfl⟩ := dir_head D
  have : uri (some s) (some n) (47 :: r) a q x = s ++ cs "://" ++ n ++ (47 :: r) ++ mark 59 (Url.dropE a) ++ mark 63 (Url.dropE q) ++ mark 35 (Url.dropE x) := by
    unfold uri
    obtain ⟨c1, s', rfl⟩ : ∃ c r, s = c :: r := by cases s with | nil => exact absurd rfl u2 | cons c r => exact ⟨c, r, rfl⟩
    obtain ⟨c2, n', rfl⟩ : ∃ c r, n = c :: r := by cases n with | nil => exact absurd rfl n0 | cons c r => exact ⟨c, r, rfl⟩
    rw [show Url.dropE (some (c1 :: s')) = some (c1 :: s') from rfl, show Url.fixN (some (c1 :: s')) (some (c2 :: n')) (47 :: r) = some (c2 :: n') from rfl]
    unfold Url.unsplitPure
    rw [show cs "://" = [58, 47, 47] from by decide]
    cases Url.dropE q <;> cases Url.dropE x <;> simp [mark, Url.opt]
  rw [← this]; exact F
theorem baseLaw_proven : BaseLaw opens := baseLaw_of openLaw_proven

/-! ### Wrong functions -/
/-- Every call gives the same answer v and leaves the state. -/
def same (v : V) : World σ := { ans := fun b _ _ => (.ok v, b) }
theorem run_of {w : World σ} {f : P σ α} {b : σ} {S : List (Call × V × σ)} {r : Except E α} (F : Follows w f b S r) (h : ∀ p ∈ S, p.2.2 = b) (k : ∀ p ∈ S, ∀ l, w.ans b l p.1 = (.ok p.2.1, b)) : f b [] = (r, b, S.map (·.1)) := by
  have E : ∀ S : List (Call × V × σ), (∀ p ∈ S, p.2.2 = b) → endS b S = b := by
    intro S; induction S with
    | nil => intro _; rfl
    | cons p S ih => intro h; show endS p.2.2 S = b; rw [h p (by simp)]; exact ih fun q m => h q (by simp [m])
  have := (F []).1 fun a c v s t e => by
    have m : (c, v, s) ∈ S := by rw [e]; simp
    rw [E a fun p q => h p (by rw [e]; simp [q])]
    have := k _ m ([] ++ a.map (·.1)); rw [this, ← h _ m]
  rw [E S h] at this; simpa using this
def b0 : Builder := ⟨look defaults, .int 5, .int 6, .none⟩
def names : Log → List Nat := fun l => l.map fun | .attr _ _ => 0 | .assign _ _ => 1 | .own _ => 2 | .newResolver => 3 | .resolve .. => 4 | .urlopen _ => 5 | .maker _ => 6 | .parseFile .. => 7 | _ => 8
def optsAt (n : T) : Log → List (Option V) := fun l => l.filterMap fun | .maker o => some (o n) | _ => none
theorem parse_run {f : Bodies} (H : ParseLaw f) (v : V) (hv : v ≠ .none) : ∃ o, With b0 o ∧ f.parse (same v) .none b0 [] = (.ok v, b0, [.attr .none "byteStream", .maker o, .parseFile v v]) := by
  obtain ⟨o, W, F⟩ := H.2.1 (same v) b0 .none
  refine ⟨o, W, ?_⟩
  have := run_of (F v v v v v v fun _ => b0) (by unfold parseSteps; rw [if_neg hv, if_neg (fun x => hv x.1)]; simp) (by unfold parseSteps; rw [if_neg hv, if_neg (fun x => hv x.1)]; simp [same])
  rw [this]; unfold parseSteps; rw [if_neg hv, if_neg (fun x => hv x.1)]; rfl
/-- the filter of the builder is not handed on -/
theorem parse_wrong1 : ¬ ParseLaw { bodies with parse := fun w i b l => let (r, _, l) := parse w i { b with filter := .none } l; (r, b, l) } := fun H => by
  obtain ⟨o, W, e⟩ := parse_run H (.int 1) (by decide)
  have := congrArg (fun x => optsAt (cs "filter") x.2.2) e
  simp only [optsAt, List.filterMap_cons, List.filterMap_nil, W.1] at this
  revert this; decide +kernel
/-- the stream is opened from the systemId also when there is a byteStream -/
theorem parse_wrong2 : ¬ ParseLaw { bodies with parse := fun w i => do
    let b ← state
    let s ← call w (.attr i "systemId")
    let fp ← call w (.urlopen s)
    parseBytes w fp (ownOptions b) } := fun H => by
  obtain ⟨o, W, e⟩ := parse_run H (.int 1) (by decide)
  have : names (_ : Except E V × Builder × Log).2.2 = [0, 6, 7] := congrArg (fun x => names x.2.2) e; revert this; decide +kernel
/-- parseURI does not ask the entityResolver of the builder -/
theorem parse_wrong3 : ¬ ParseLaw { bodies with uri := fun w u => do let r ← call w .newResolver; let i ← call w (.resolve r .none u); parse w i } := fun H => by
  obtain ⟨o, W, F⟩ := H.2.2 (same (.int 1)) { b0 with entityResolver := .obj 7 true } .none (.int 1) (.int 1) { b0 with entityResolver := .obj 7 true } { b0 with entityResolver := .obj 7 true }
  have := run_of ((F (.int 1) (.int 1) (.int 1) (.int 1) (.int 1) (.int 1) fun _ => { b0 with entityResolver := .obj 7 true }).1 (by decide)) (by simp [parseSteps]) (by simp [parseSteps, same])
  have : names (_ : Except E V × Builder × Log).2.2 = [4, 0, 6, 7] := congrArg (fun x => names x.2.2) this; revert this; decide +kernel
/-- no copy: the filter and the errorHandler are written into the options of the builder -/
theorem parse_wrong4 : ¬ ParseLaw { bodies with parse := fun w i => do let b ← state; put_ { b with options := ownOptions b }; parse w i } := fun H => by
  obtain ⟨o, W, e⟩ := parse_run H (.int 1) (by decide)
  have : (_ : Except E V × Builder × Log).2.1.options (cs "filter") = some V.none := congrArg (fun x => x.2.1.options (cs "filter")) e; revert this; decide +kernel
/-- the first answer of a call that raises is passed over: with no opener yet, None -/
theorem open_wrong1 : ¬ OpenLaw { opens with getOpener := fun w b l => match call w (.own "_opener") b l with | (.error _, b, l) => (.ok .none, b, l) | r => r } := fun H => by
  have h := ((H Unit { ans := fun _ _ _ => (.error ⟨"KeyError", []⟩, ()) } ()).2.1 []).2 _ () rfl
  have := congrArg (fun x : Except E V × Unit × Log => x.1.toOption) (h.1 (by decide)); revert this; decide
/-- the new opener is not kept -/
theorem open_wrong2 : ¬ OpenLaw { opens with getOpener := fun w b l => match call w (.own "_opener") b l with | (.error e, b, l) => if e.cls = "AttributeError" then call w .createOpener b l else (.error e, b, l) | r => r } := fun H => by
  let w : World Unit := { ans := fun _ l _ => (if l.length = 0 then .error ⟨"AttributeError", []⟩ else .ok (.int 1), ()) }
  obtain ⟨g, e, F⟩ := (((H Unit w ()).2.1 []).2 ⟨"AttributeError", []⟩ () rfl).2 rfl
  have q := (F (.int 1) (.int 1) (.int 1) () () () ([] ++ [.own "_opener"])).1 (fun a c v b t h => by
    have hv : v = .int 1 := by
      have : (c, v, b) ∈ [(Call.createOpener, V.int 1, ()), (.assign "_opener" (.int 1), .int 1, ()), (.own "_opener", .int 1, ())] := by rw [h]; simp
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
      rcases this with x | x | x <;> exact x.2.1
    subst hv; dsimp only [w]; rw [if_neg (by simp)])
  rw [← e] at q
  have := congrArg (fun x : Except E V × Unit × Log => x.2.2.length) q
  revert this; decide +kernel
/-- the encoding is not in lower case -/
theorem open_wrong3 : ¬ OpenLaw { opens with guess := fun w s => do let b ← call w (.attr s "byteStream"); let i ← call w (.info b); call w (.getParam i "charset") } := fun H => by
  have := run_of ((H Unit (same (.int 1)) ()).2.2.1 .none (.int 1) (.int 1) (.int 1) (.int 1) () () () ()) (by simp) (by simp [same])
  have := congrArg (fun x => names x.2.2) this; revert this; decide +kernel
/-- What a resolveEntity f gives for the text t as systemId, all calls giving 1: the baseURI and the state after it -/
theorem base_run {f : Opens} (H : BaseLaw f) (s n p' g last : String) (a q x : Option T) (d : T) (hd : dirSlash (47 :: cs p') = d)
    (h : cs s ∈ schemes ∧ cs n ≠ [] ∧ Free [47, 63, 35, 91, 93] (cs n) ∧ (∀ d ∈ cs n, d < 128) ∧ Free [63, 35] (47 :: cs p') ∧ 47 :: cs p' = cs g ++ 47 :: cs last ∧ cs last ≠ [] ∧ 47 ∉ cs last ∧ 59 ∉ cs last)
    (ha : ∀ y, a = some y → Free [47, 63, 35] y) (hq : ∀ y, q = some y → Free [35] y) (hx : ∀ y, x = some y → Free [] y) :
    let r := f.resolve (same (.int 1)) .none (.str (cs s ++ cs "://" ++ cs n ++ (47 :: cs p') ++ mark 59 a ++ mark 63 q ++ mark 35 x)) false []
    r.1.toOption.map (·.baseURI) = some (V.str (cs s ++ cs "://" ++ cs n ++ d ++ mark 59 (Url.dropE a) ++ mark 63 (Url.dropE q) ++ mark 35 (Url.dropE x))) ∧ r.2.1 = false := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  obtain ⟨e, D, F⟩ := H.2 Bool (same (.int 1)) false .none (.int 1) (.int 1) (.int 1) false false false (cs s) (cs n) (cs p') (cs g) (cs last) a q x h1 h2 h3 h4 h5 h6 h7 h8 h9 ha hq hx
  have := run_of F (by simp) (by simp [same])
  rw [← hd, ← dir_unique D (dir_ok _)]
  exact ⟨congrArg (fun r : Except E Source × Bool × Log => r.1.toOption.map (·.baseURI)) this, congrArg (fun r : Except E Source × Bool × Log => r.2.1) this⟩
theorem free1 : Free [35] (cs "q=1") ∧ Free [] (cs "f") := by unfold Free; decide
/-- the baseURI is the whole systemId -/
theorem open_wrong4 : ¬ BaseLaw { opens with resolve := fun w pub sys => do let s ← resolveEntity w pub sys; return { s with baseURI := sys } } := fun H => by
  have := (base_run H "http" "h" "a/b" "/a" "b" none (some (cs "q=1")) (some (cs "f")) _ rfl (by unfold Free; decide +kernel) (by simp) (fun y e => by cases e; exact free1.1) (fun y e => by cases e; exact free1.2)).1
  revert this; decide +kernel
/-- params, query and fragment are not in the baseURI -/
def noTail : V → V | .str t => .str (t.takeWhile fun c => c ≠ 59 ∧ c ≠ 63 ∧ c ≠ 35) | v => v
theorem open_wrong5 : ¬ BaseLaw { opens with resolve := fun w pub sys => do let s ← resolveEntity w pub sys; return { s with baseURI := noTail s.baseURI } } := fun H => by
  have := (base_run H "http" "h" "a/b" "/a" "b" none (some (cs "q=1")) (some (cs "f")) _ rfl (by unfold Free; decide +kernel) (by simp) (fun y e => by cases e; exact free1.1) (fun y e => by cases e; exact free1.2)).1
  revert this; decide +kernel
open Classical in
/-- the state is changed besides the calls -/
theorem open_wrong6 : ¬ BaseLaw { opens with resolve := fun {σ} w pub sys z l => let r := resolveEntity w pub sys z l; (r.1, (if h : σ = Bool then cast h.symm true else r.2.1), r.2.2) } := fun H => by
  have := (base_run H "http" "h" "a/b" "/a" "b" none none none _ rfl (by unfold Free; decide +kernel) (by simp) (by simp) (by simp)).2
  simp at this

/-- For a text `http://` with a host and one name behind the root, the baseURI has the path `/`. -/
def RootBase : Prop := ∀ (σ : Type) (w : World σ) (z z' : σ) (pub : V) (n x : T) (l l' : Log) (s : Source), n ≠ [] → Free [47, 63, 35, 91, 93] n → (∀ d ∈ n, d < 128) → x ≠ [] → Free [47, 59, 63, 35] x →
  resolveEntity w pub (.str (cs "http://" ++ n ++ 47 :: x)) z l = (.ok s, z', l') → s.baseURI = .str (cs "http://" ++ n ++ [47])
/-- Refuted: it is `//`, as `posixpath.dirname` leaves the root as `/` and a slash is added. -/
theorem rootBase_refuted : ¬ RootBase := fun H => by
  have h := (base_run baseLaw_proven "http" "h" "x" "" "x" none none none _ rfl (by unfold Free; decide +kernel) (by simp) (by simp) (by simp)).1
  revert h
  generalize e : opens.resolve (same (.int 1)) .none (.str (cs "http" ++ cs "://" ++ cs "h" ++ (47 :: cs "x") ++ mark 59 none ++ mark 63 none ++ mark 35 none)) false [] = r
  obtain ⟨r, z', l'⟩ := r
  cases r with
  | error _ => intro h; cases h
  | ok s =>
    have := H Bool (same (.int 1)) false z' .none (cs "h") (cs "x") [] l' s (by decide) (by unfold Free; decide) (by decide) (by decide) (by unfold Free; decide) (by rw [← e]; rfl)
    intro h; have h := Option.some.inj h; dsimp only at h; rw [this] at h; revert h; decide +kernel
end PyLean.TextLibs.Dom.Bld
