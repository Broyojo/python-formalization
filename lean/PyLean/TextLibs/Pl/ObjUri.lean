import PyLean.TextLibs.Pl.ObjLaws
import PyLean.TextLibs.Pl.Outer
import PyLean.TextLibs.UrlSpecSplit
import PyLean.TextLibs.UrlRoundTrip

/-! `Path.from_uri(p.as_uri()) == p` on POSIX: the two bodies, with `pathname2url` and `url2pathname` made of the models of Lib/urllib/parse.py -/

namespace PyLean.TextLibs.Pl.Obj

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (raise tryX cs bind_run pure_run raise_run)
open PyLean.TextLibs.Pl.Text (cut splitroot sepOf Parts parse show_)
open PyLean.TextLibs.Url (quote unquote urlsplit quoteByte hexU alwaysSafe splitPure toArgStr)

/-- `pathname2url(t, add_scheme=add)` where `os.name` is 'posix' and the file system encoding is UTF-8, with any handler for errors, Lib/urllib/request.py:1712-1745. No path has a drive there. -/
def toUrl (h : UnicodeObj.ErrHandler) (add : Bool) (t : T) : Py T := do
  let r := splitroot false t
  let root := if r.2.1.isEmpty then r.2.1 else [47, 47] ++ r.2.1
  let tail ← quote (.str r.2.2) (.str [47]) (some .utf8) (some h)
  pure ((if add then cs "file:" else []) ++ r.1 ++ root ++ tail)
/-- `url2pathname(u, require_scheme=req)` there, :1673-1709; none for URLError. `local_` says of an authority that is neither empty nor 'localhost' whether it is that of this computer. -/
def ofUrl (nfkc : T → T) (ipk : T → Option Bool) (local_ : T → Bool) (h : UnicodeObj.ErrHandler) (req : Bool) (u : T) : Py (Option T) := do
  let r ← urlsplit nfkc ipk (.str (if req then u else cs "file:" ++ u)) (.str []) true false
  let f := fun i => (r.fields.getD i none).getD []
  if f 0 != cs "file" then pure none else
  if !((f 1).isEmpty || f 1 == cs "localhost" || local_ (f 1)) then pure none else
  let t ← unquote (.str (f 2)) (some .utf8) (some h)
  pure (some t)

theorem hexU_ne (n : Nat) {d : Nat} (h : d < 48 ∨ d = 63) : hexU n ≠ d := by unfold hexU; split <;> omega
/-- A character that is not safe and no digit is not in a quoted text. -/
theorem quoted_no {d : Nat} (hd : alwaysSafe d = false) (h47 : d ≠ 47) (h37 : d ≠ 37) (h : d < 48 ∨ d = 63) (l : T) : d ∉ l.flatMap (quoteByte [47]) := by
  intro m; obtain ⟨b, hb, m⟩ := List.mem_flatMap.1 m
  unfold quoteByte at m; split at m
  · next k => simp at m; subst m; simp [hd] at k; exact h47 k
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with m | m | m
    · exact h37 m
    · exact hexU_ne _ h m.symm
    · exact hexU_ne _ h m.symm
/-- How a URL 'file:///...' without '?', '#', tabs and line ends is split -/
theorem split_file (R : T) (h : ∀ c ∈ ([9, 10, 13, 35, 63] : List Nat), c ∉ R) : splitPure (cs "file:" ++ 47 :: 47 :: 47 :: R) true = (some (cs "file"), some [], 47 :: R, none, none) := by
  have ne : ∀ c ∈ ([9, 10, 13, 35, 63] : List Nat), ∀ x ∈ R, x ≠ c := fun c hc x hx e => h c hc (e ▸ hx)
  have F : ∀ c ∈ ([9, 10, 13, 35, 63] : List Nat), R.filter (· != c) = R := fun c hc => List.filter_eq_self.2 fun x hx => bne_iff_ne.2 (ne c hc x hx)
  have hR : Url.removeUnsafe R = R := by unfold Url.removeUnsafe; rw [F 9 (by simp), F 13 (by simp), F 10 (by simp)]
  have e1 : Url.lstripC0 (cs "file:" ++ 47 :: 47 :: 47 :: R) = cs "file:" ++ 47 :: 47 :: 47 :: R := rfl
  have e2 : Url.removeUnsafe (cs "file:" ++ 47 :: 47 :: 47 :: R) = cs "file:" ++ 47 :: 47 :: 47 :: Url.removeUnsafe R := rfl
  have e3 : Url.schemeOf (cs "file:" ++ 47 :: 47 :: 47 :: R) = (some (cs "file"), 47 :: 47 :: 47 :: R) := by
    have : (cs "file:" ++ 47 :: 47 :: 47 :: R).findIdx? (· == 58) = some 4 := rfl
    unfold Url.schemeOf; rw [this]; rfl
  have e4 : Url.netPure (47 :: 47 :: 47 :: R) = (some [], 47 :: R) := rfl
  have e5 : Url.fragStage true (47 :: R) = (47 :: R, none) := by
    unfold Url.fragStage; rw [ite_eq_right]; simp only [Bool.true_and, List.contains_iff_mem]; intro m; cases m with | tail _ m => exact h 35 (by simp) m
  have e6 : Url.queryStage (47 :: R) = (47 :: R, none) := by
    unfold Url.queryStage; rw [ite_eq_right]; simp only [List.contains_iff_mem]; intro m; cases m with | tail _ m => exact h 63 (by simp) m
  unfold splitPure Url.restOf; rw [e1, e2, hR, e3]; dsimp only; rw [e4]; dsimp only; rw [e5]; dsimp only; rw [e6]
/-- What the encoding has: no surrogate -/
def Plain (t : T) : Prop := ∀ c ∈ t, Url.Enc.fits .utf8 c
theorem bytes_append (a b : T) : Url.Enc.bytesOf .utf8 (a ++ b) = Url.Enc.bytesOf .utf8 a ++ Url.Enc.bytesOf .utf8 b := by unfold Url.Enc.bytesOf; exact List.flatMap_append
/-- The URL of a text with a root, and back -/
theorem url_back (nfkc : T → T) (ipk : T → Option Bool) (local_ : T → Bool) (h h' : UnicodeObj.ErrHandler) {r y : T} (hr : r = [47] ∨ r = [47, 47]) (hy : Text.Rel y) (hp : Plain (r ++ y)) :
    ∃ u, toUrl h true (r ++ y) = .ok u ∧ ofUrl nfkc ipk local_ h' true u = .ok (some (r ++ y)) := by
  have sb : Url.safeBytes (.str [47]) = some [47] := rfl
  have pr : ∀ c ∈ y, Url.Enc.fits .utf8 c := fun c m => hp c (List.mem_append_right _ m)
  have sr : splitroot false (r ++ y) = ([], r, y) := by
    show Path.splitrootP (r ++ y) = _
    cases y with
    | nil => rcases hr with rfl | rfl <;> rfl
    | cons c t => have := hy c t rfl; rcases hr with rfl | rfl <;> simp [Path.splitrootP, this]
  have q := (Url.quoteStrRoundTrip_proven (some .utf8) y (.str [47]) [47] (some h) (some h') pr sb).1
  simp only [Option.getD_some] at q
  have back := (Url.quoteStrRoundTrip_proven (some .utf8) (r ++ y) (.str [47]) [47] (some h) (some h') hp sb)
  obtain ⟨z, z1, z2⟩ := back.2 (by decide)
  rw [back.1] at z1; cases z1
  simp only [Option.getD_some, bytes_append, List.flatMap_append] at z2
  have er : (Url.Enc.bytesOf .utf8 r).flatMap (quoteByte [47]) = r := by rcases hr with rfl | rfl <;> decide +kernel
  rw [er] at z2
  let Q := (Url.Enc.bytesOf .utf8 y).flatMap (quoteByte [47])
  have nq : ∀ c ∈ ([9, 10, 13, 35, 63] : List Nat), c ∉ Q := by
    intro c hc
    have : alwaysSafe c = false ∧ c ≠ 47 ∧ c ≠ 37 ∧ (c < 48 ∨ c = 63) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl | rfl | rfl | rfl | rfl <;> decide
    exact quoted_no this.1 this.2.1 this.2.2.1 this.2.2.2 _
  obtain ⟨R, eR, nR⟩ : ∃ R, r ++ Q = 47 :: R ∧ ∀ c ∈ ([9, 10, 13, 35, 63] : List Nat), c ∉ R := by
    rcases hr with rfl | rfl
    · exact ⟨Q, rfl, nq⟩
    · refine ⟨47 :: Q, rfl, fun c hc m => ?_⟩
      cases m with
      | head => revert hc; decide
      | tail _ m => exact nq c hc m
  refine ⟨cs "file:" ++ 47 :: 47 :: 47 :: R, ?_, ?_⟩
  · unfold toUrl; rw [sr]; dsimp only; rw [q]
    have ne : r.isEmpty = false := by rcases hr with rfl | rfl <;> rfl
    rw [ne]; show Except.ok (cs "file:" ++ [] ++ ([47, 47] ++ r) ++ Q) = _
    rw [← eR]; simp
  · unfold ofUrl
    have U := Url.urlsplit_eq nfkc ipk (cs "file:" ++ 47 :: 47 :: 47 :: R) (some []) true false
    have ck : Url.netlocChk nfkc ipk (some []) = .ok () := rfl
    rw [split_file R nR] at U; dsimp only at U; rw [ck] at U
    have ea : toArgStr (some []) = .str [] := rfl
    rw [ea] at U
    simp only [ite_true]; rw [U]
    simp only [Except.map, bind, Except.bind, Url.splitRes, split_file R nR]
    have z2 : unquote (.str (47 :: R)) (some .utf8) (some h') = .ok (r ++ y) := by rw [← eR]; exact z2
    have fs : Url.fillMissing false (Url.schemeWith (some (cs "file")) (some [])) = some (cs "file") := by decide +kernel
    rw [fs]
    simp [Url.fillMissing, z2, pure, Except.pure]

/-! ### The bodies -/

/-- The outside of Pl/Obj.lean and the three calls that `as_uri` and `from_uri` have besides -/
def uriStep (E : Env) (nfkc : T → T) (ipk : T → Option Bool) (local_ : T → Bool) (h : UnicodeObj.ErrHandler) (W : World PS Ob) : World PS Ob :=
  { step E W with
    call := fun n a => match n with
      | "pathname2url(_, add_scheme=_)" => (match a with
        | [.str t, .bool b] => (match toUrl h b t with | .ok u => pure (.str u) | .error _ => raise (.exc "UnicodeEncodeError" []))
        | _ => wrong)
      | "url2pathname(_, require_scheme=_)" => (match a with
        | [.str u, .bool b] => (match ofUrl nfkc ipk local_ h b u with | .ok (some t) => pure (.str t) | .ok none => raise (.exc "URLError" []) | .error _ => raise (.exc "ValueError" []))
        | _ => wrong)
      | "_(_)" => (match a with | [c, x] => make W c [x] | _ => wrong)
      | "from urllib.request import pathname2url" | "from urllib.error import URLError" | "from urllib.request import url2pathname" => pure .none
      | n => callS E W n a }
section
variable {E : Env} {W : World PS Ob} {s : PS} {i : Nat} {raw : List T}
theorem root_abs (raw : List T) : (raw.any fun t => t.head? == some 47) = true ↔ (pts false raw).2.1 ≠ [] := by
  suffices ∀ l : List T, (l.reverse.any fun t => t.head? == some 47) = true ↔ (pts false l.reverse).2.1 ≠ [] by simpa using this raw.reverse
  intro l; induction l with
  | nil => simp [pts, rawText, parse]
  | cons t l ih =>
    rw [List.reverse_cons, pts_snoc, List.any_append, Bool.or_eq_true, ih]; unfold Text.over
    by_cases h : t.head? = some 47
    · rw [ite_eq_left h]; simp [h, parse_abs h]
    · rw [ite_eq_right h]; simp [h]
/-- `is_absolute()` on POSIX: whether the path has a root -/
theorem isAbsolute_run (D : Deep E 1 W) (h : Is E s false i raw) : Val E (isAbsolute W (.path false i)) s (.bool (!(pts false raw).2.1.isEmpty)) := by
  obtain ⟨W', rfl⟩ := D.one
  unfold isAbsolute; prim [beq_self_eq_true]
  refine vb (s_raws h) fun s1 l1 => ?_
  prim []
  have K : ∀ (l : List T) (s : PS), Val E (seekX (fun (_ : Unit) p => do let a ← (step E W').call "_.startswith(_)" [p, .str (cs "/")]; if (← (step E W').truth a) = true then return .inr () else return .inl ()) (ofT l) ()) s (if (l.any fun t => t.head? == some 47) = true then some () else none) := by
    intro l; induction l with
    | nil => intro s; exact val_pure _
    | cons t l ih =>
      intro s
      show Val E (seekX _ (Ob.str t :: ofT l) ()) s _
      unfold seekX
      have e : cs "/" = [47] := rfl
      rw [List.any_cons]; prim [e, prefix_head]
      rw [e] at ih
      cases (t.head? == some 47) with
      | true => exact val_pure _
      | false => exact ih s
  refine vb (K raw s1) fun s2 _ => (val_pure _).of ?_
  congr 1
  have := root_abs raw
  cases r : raw.any fun t => t.head? == some 47 with
  | true => rw [r] at this; have := this.1 rfl; cases x : (pts false raw).2.1 with
    | nil => exact absurd x this
    | cons a l => rfl
  | false =>
    rw [r] at this
    have : (pts false raw).2.1 = [] := Classical.byContradiction fun c => by cases this.2 c
    rw [this]; rfl
/-- POSIX, UTF-8: `Path.from_uri(p.as_uri()) == p` for each path with a root and without surrogates in its text; for a path without a root `as_uri` raises ValueError with this text. -/
def LawUriB (asU : B1) (frU : B2) : Prop := ∀ (E : Env) (nfkc : T → T) (ipk : T → Option Bool) (local_ : T → Bool) (h : UnicodeObj.ErrHandler) (n : Nat) (s : PS) (i : Nat) (raw : List T), 12 ≤ n → Is E s false i raw →
  let W := uriStep E nfkc ipk local_ h (world E n); let p := Ob.path false i
  if (pts false raw).2.1 = [] then Er E (asU W p) s (.exc "ValueError" [.str (cs "relative paths can't be expressed as file URIs")])
  else Plain (show_ false (pts false raw)) → Val E (do let u ← asU W p; let q ← frU W (.cls false, u); pureEq W (q, p)) s (.bool true)
theorem lawUriB_proven : LawUriB asUri fromUri := by
  intro E nfkc ipk local_ hd n s i raw hn h W p
  have A := fun {s i raw} (h : Is E s false i raw) => isAbsolute_run (W := world E n) (E := E) (deep hn) h
  have a1 : ∀ i, asks W "_.is_absolute()" [.path false i] = (do let v ← isAbsolute (world E n) (.path false i); truthS v) := fun _ => rfl
  have a2 : W.call "str(_)" [p] = pureStr (world E n) p := rfl
  split
  · next r =>
    unfold asUri; rw [a1, bb]
    refine ve (A h) fun s1 l1 => ?_
    rw [r]; exact er_raise _
  · next r =>
    intro pl
    have px := px_pts raw
    rw [Text.show_body px] at pl
    obtain ⟨u, u1, u2⟩ := url_back nfkc ipk local_ hd hd (px.2.1.resolve_left r) (Text.body_rel px) pl
    rw [← Text.show_body px] at u1 u2
    have b1 : W.call "pathname2url(_, add_scheme=_)" [.str (show_ false (pts false raw)), W.bool true] = pure (.str u) := by
      show (match toUrl hd true (show_ false (pts false raw)) with | .ok u => pure (.str u) | .error _ => raise (.exc "UnicodeEncodeError" []) : PM Ob) = _
      rw [u1]
    have b2 : W.call "url2pathname(_, require_scheme=_)" [.str u, W.bool true] = pure (.str (show_ false (pts false raw))) := by
      show (match ofUrl nfkc ipk local_ hd true u with | .ok (some t) => pure (.str t) | .ok none => raise (.exc "URLError" []) | .error _ => raise (.exc "ValueError" []) : PM Ob) = _
      rw [u2]
    have b3 : ∀ t, W.call "_(_)" [.cls false, .str t] = make (world E n) (.cls false) [.str t] := fun _ => rfl
    have ne : (!(pts false raw).2.1.isEmpty) = true := by cases x : (pts false raw).2.1 with | nil => exact absurd x r | cons a l => rfl
    have V1 : Val E (asUri W p) s (.str u) := by
      unfold asUri; rw [a1, bb]
      refine vb (A h) fun s1 l1 => ?_
      rw [ne]; show Val E (do let _ ← (pure .none : PM Ob); W.call "pathname2url(_, add_scheme=_)" [← W.call "str(_)" [p], W.bool true]) s1 _
      rw [pb, a2]; refine vb (pureStr_run (deep hn) (h.le l1)) fun s2 l2 => ?_
      rw [b1]; exact val_pure _
    have V2 : ∀ s, New E (fromUri W (.cls false, .str u)) s false [show_ false (pts false raw)] := by
      intro s; unfold fromUri
      have d1 : do_ W "from urllib.error import URLError" [] = pure () := rfl
      have d2 : do_ W "from urllib.request import url2pathname" [] = pure () := rfl
      dsimp only; rw [d1, d2, pb, pb, b2, pb, b3]
      refine nb (To.try_ (make_run (deep hn) (.str _ .nil))) fun j s1 l1 hj => ?_
      rw [a1, bb]; refine vb (A hj) fun s2 l2 => ?_
      rw [pts_one, Text.real_round (pts_real false raw), ne]
      exact to_pure ⟨j, rfl, hj.le l2⟩
    refine vb V1 fun s1 l1 => nb (V2 s1) fun j s2 l2 hj => ?_
    have := pureEq_px (E := E) (W := step E (world E n)) (s := s2) (i := j) (j := i) ⟨_, rfl, deep hn⟩ hj ((h.le l1).le l2)
    refine this.of ?_
    rw [pts_one, Text.real_round (pts_real false raw)]; simp
end
end PyLean.TextLibs.Pl.Obj
