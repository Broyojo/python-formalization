import PyLean.TextLibs.Em.HvMsg

/-! `parse_content_type_header` and `parse_content_disposition_header` (Lib/email/_header_value_parser.py:2703-2787) -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Email.Ct

open PyLean.UnicodeObj PyLean.TextLibs.Email

def SEP : Tok := VT [59] "parameter-separator"
def SL : Tok := VT [47] "content-type-separator"
/-- What is found in a text r that ought not to be there: words and special characters, one element for each, up to the first `;` or the end; behind a `;` the parameters, which parse_mime_parameters reads. P holds of the elements, or of the exception of the parser of parameters or of an encoded word. -/
def Finds (cfg : Cfg) (n : Nat) (r : Str) (P : EPy (List Tok) → Prop) : Prop :=
  (∀ is, r = imText is → IMOk cfg (· == 59) is [] → imFuel is n → ∃ ts, IMIs cfg is [] ts ∧ P (.ok ts)) ∧
  (∀ is w, r = imText is ++ 59 :: w → IMOk cfg (· == 59) is (59 :: w) → imFuel is n → ∃ ts, IMIs cfg is (59 :: w) ts ∧
    (∀ mp, parseMimeParameters cfg n w = .ok mp → P (.ok (ts ++ [SEP, mp]))) ∧ (∀ e, parseMimeParameters cfg n w = .error e → P (.error e))) ∧
  (∀ is pre u e, r = imText is ++ segsText pre ++ u → IMOk cfg (· == 59) is (segsText pre ++ u) → imFuel is n → OptCfws pre u → startsWith u (S "=?") = true →
    getEncodedWord cfg u "vtext" = .error e → e.isHpe = false → (segsText pre).length + is.length + 1 < n → P (.error e))
/-- A tree of the class c with the elements K before what is found -/
def grow (c : LC) (K : List Tok) (ds : List Defect) (a : List (String × AV)) : EPy (List Tok) → EPy Tok
  | .ok ts => .ok (.node c c.defTy (K ++ ts) ds a)
  | .error e => .error e
def expected (what : String) (v : Str) : Defect := invalidHeader (S ("Expected content " ++ what ++ " but found ") ++ unicodeRepr v)
def onlyP (what : String) (v : Str) : Defect := invalidHeader (S ("Only parameters are valid after content " ++ what ++ ", but found ") ++ unicodeRepr v)
def noSlash : Defect := invalidHeader (S "Invalid content type")
/-- The end of a good value: nothing, or `;` and the parameters. Else the defect ds, the attributes a', and what is found -/
def After (cfg : Cfg) (n : Nat) (c : LC) (K : List Tok) (a a' : List (String × AV)) (what : String) (r : Str) (x : EPy Tok) : Prop :=
  (r = [] → x = .ok (.node c c.defTy K [] a)) ∧
  (∀ w, r = 59 :: w → (∀ mp, parseMimeParameters cfg n w = .ok mp → x = .ok (.node c c.defTy (K ++ [SEP, mp]) [] a)) ∧ (∀ e, parseMimeParameters cfg n w = .error e → x = .error e)) ∧
  (r ≠ [] → headIs (· == 59) r = false → Finds cfg n r fun o => x = grow c K [onlyP what r] a' o)
/-- `parse_content_disposition_header(v)`. An empty v is a missing value. Without a token at the start there is one defect with v, no content_disposition of its own, and the elements are those found in v. Else content_disposition is the value of the token without white space at its ends and in lower case; `;` and parameters may follow; for anything else there is one defect with the rest, and the elements found in it. -/
def DispHdrLaw (f : Cfg → Nat → Str → EPy Tok) : Prop := ∀ cfg n v,
  (v = [] → f cfg n v = .ok (.node .contentDisposition "content-disposition" [] [missingValue (S "Missing content disposition")] [])) ∧
  (∀ e, v ≠ [] → getToken n v = .error e → (e.isHpe = false → f cfg n v = .error e) ∧
    (e.isHpe = true → Finds cfg n v fun o => f cfg n v = grow .contentDisposition [] [expected "disposition" v] [] o)) ∧
  (∀ tok r nm, v ≠ [] → getToken n v = .ok (tok, r) → tokenName tok = .ok nm →
    After cfg n .contentDisposition [tok] [("content_disposition", .s nm)] [("content_disposition", .s nm)] "disposition" r (f cfg n v))
/-- `parse_content_type_header(v)`. An empty v is a missing value; without a token at the start there is one defect with v. If no `/` follows the token, one defect, and the elements found in the rest; maintype is not set. Behind the `/`: without a token one defect with the rest, and maintype alone is set. With one, maintype and subtype are the values of the two tokens without white space at their ends and in lower case; `;` and parameters may follow; for anything else there is one defect with the rest, the elements found in it, and neither maintype nor subtype is set. What is not set is that of the class, text and plain. -/
def TypeHdrLaw (f : Cfg → Nat → Str → EPy Tok) : Prop := ∀ cfg n v,
  (v = [] → f cfg n v = .ok (.node .contentType "content-type" [] [missingValue (S "Missing content type specification")] [])) ∧
  (∀ e, v ≠ [] → getToken n v = .error e → (e.isHpe = false → f cfg n v = .error e) ∧
    (e.isHpe = true → Finds cfg n v fun o => f cfg n v = grow .contentType [] [expected "maintype" v] [] o)) ∧
  (∀ tok r, v ≠ [] → getToken n v = .ok (tok, r) →
    (r = [] → f cfg n v = .ok (.node .contentType "content-type" [tok] [noSlash] [])) ∧
    (r ≠ [] → headIs (· == 47) r = false → Finds cfg n r fun o => f cfg n v = grow .contentType [tok] [noSlash] [] o) ∧
    (∀ w mt, r = 47 :: w → tokenName tok = .ok mt →
      (∀ e, getToken n w = .error e → (e.isHpe = false → f cfg n v = .error e) ∧
        (e.isHpe = true → Finds cfg n w fun o => f cfg n v = grow .contentType [tok, SL] [expected "subtype" w] [("maintype", .s mt)] o)) ∧
      (∀ t2 r2 st, getToken n w = .ok (t2, r2) → tokenName t2 = .ok st →
        After cfg n .contentType [tok, SL, t2] [("maintype", .s mt), ("subtype", .s st)] [] "type" r2 (f cfg n v))))

theorem finds_mono {cfg : Cfg} {n : Nat} {r : Str} {P Q : EPy (List Tok) → Prop} (h : Finds cfg n r P) (i : ∀ o, P o → Q o) : Finds cfg n r Q :=
  ⟨fun is a b c => let ⟨ts, x, y⟩ := h.1 is a b c; ⟨ts, x, i _ y⟩,
   fun is w a b c => let ⟨ts, x, y, z⟩ := h.2.1 is w a b c; ⟨ts, x, fun mp q => i _ (y mp q), fun e q => i _ (z e q)⟩,
   fun is pre u e a b c d j k l m => i _ (h.2.2 is pre u e a b c d j k l m)⟩
theorem finds_fmp (cfg : Cfg) (n : Nat) (c : LC) (K : List Tok) (ds : List Defect) (a : List (String × AV)) (r : Str) :
    Finds cfg n r fun o => findMimeParameters cfg n (.node c c.defTy K ds a) r = grow c K ds a o := by
  obtain ⟨s1, s2, s3, _⟩ := findMimeParamsSpec_proven
  refine ⟨fun is e h1 h2 => ?_, fun is w e h1 h2 => ?_, fun is pre u e hr h1 h2 h3 h4 h5 h6 h7 => ?_⟩
  · subst e; obtain ⟨ts, x, y⟩ := s1 cfg n c c.defTy K ds a is h1 h2; exact ⟨ts, y, x⟩
  · subst e; obtain ⟨ts, x, y⟩ := s2 cfg n c c.defTy K ds a is w h1 h2
    refine ⟨ts, y, fun mp q => ?_, fun e q => ?_⟩ <;> rw [x, q] <;> simp [grow, SEP, bind, Except.bind, pure, Except.pure]
  · subst hr; exact s3 cfg n c c.defTy K ds a is pre u e h1 h2 h3 h4 h5 h6 h7
theorem dispHdrLaw_proven : DispHdrLaw parseContentDispositionHeader := by
  intro cfg n v
  refine ⟨fun h => by subst h; rfl, fun e hv h => ?_, fun tok r nm hv h h2 => ?_⟩
  · have hv' : v.isEmpty = false := by cases v <;> simp_all
    refine ⟨fun q => ?_, fun q => finds_mono (finds_fmp cfg n .contentDisposition [] [expected "disposition" v] [] v) fun o ho => ?_⟩ <;>
      unfold parseContentDispositionHeader <;> simp only [hv', Bool.false_eq_true, if_false, h, q, Bool.not_true, Bool.not_false, if_true]
    · rfl
    · exact ho
  · have hv' : v.isEmpty = false := by cases v <;> simp_all
    refine ⟨fun q => ?_, fun w q => ?_, fun q q2 => finds_mono (finds_fmp cfg n .contentDisposition [tok] [onlyP "disposition" r] [("content_disposition", .s nm)] r) fun o ho => ?_⟩
    · subst q; unfold parseContentDispositionHeader; simp only [hv', Bool.false_eq_true, if_false, h, h2, bind, Except.bind]; rfl
    · subst q; refine ⟨fun mp q => ?_, fun e q => ?_⟩ <;> unfold parseContentDispositionHeader <;> simp only [hv', Bool.false_eq_true, if_false, h, h2, bind, Except.bind, q] <;> rfl
    · unfold parseContentDispositionHeader; simp only [hv', Bool.false_eq_true, if_false, h, h2, bind, Except.bind]
      split
      · exact absurd rfl q
      · cases q2
      · exact ho
theorem typeHdrLaw_proven : TypeHdrLaw parseContentTypeHeader := by
  intro cfg n v
  refine ⟨fun h => by subst h; rfl, fun e hv h => ?_, fun tok r hv h => ?_⟩
  · have hv' : v.isEmpty = false := by cases v <;> simp_all
    refine ⟨fun q => ?_, fun q => finds_mono (finds_fmp cfg n .contentType [] [expected "maintype" v] [] v) fun o ho => ?_⟩ <;>
      unfold parseContentTypeHeader <;> simp only [hv', Bool.false_eq_true, if_false, h, q, Bool.not_true, Bool.not_false, if_true]
    · rfl
    · exact ho
  · have hv' : v.isEmpty = false := by cases v <;> simp_all
    refine ⟨fun q => ?_, fun q q2 => finds_mono (finds_fmp cfg n .contentType [tok] [noSlash] [] r) fun o ho => ?_, fun w mt q hm => ⟨fun e h3 => ?_, fun t2 r2 st h3 h4 => ?_⟩⟩
    · subst q; unfold parseContentTypeHeader; simp only [hv', Bool.false_eq_true, if_false, h]; rfl
    · unfold parseContentTypeHeader; simp only [hv', Bool.false_eq_true, if_false, h]
      split
      · cases q2
      · rw [if_neg (by cases r <;> simp_all)]; exact ho
    · subst q
      refine ⟨fun q => ?_, fun q => finds_mono (finds_fmp cfg n .contentType [tok, SL] [expected "subtype" w] [("maintype", .s mt)] w) fun o ho => ?_⟩ <;>
        unfold parseContentTypeHeader <;> simp only [hv', Bool.false_eq_true, if_false, h, hm, h3, q, bind, Except.bind, Bool.not_true, Bool.not_false, if_true]
      · rfl
      · exact ho
    · subst q
      refine ⟨fun q => ?_, fun p q => ?_, fun q q2 => finds_mono (finds_fmp cfg n .contentType [tok, SL, t2] [onlyP "type" r2] [] r2) fun o ho => ?_⟩
      · subst q; unfold parseContentTypeHeader; simp only [hv', Bool.false_eq_true, if_false, h, hm, h3, h4, bind, Except.bind]; rfl
      · subst q; refine ⟨fun mp q => ?_, fun e q => ?_⟩ <;> unfold parseContentTypeHeader <;> simp only [hv', Bool.false_eq_true, if_false, h, hm, h3, h4, bind, Except.bind, q] <;> rfl
      · unfold parseContentTypeHeader; simp only [hv', Bool.false_eq_true, if_false, h, hm, h3, h4, bind, Except.bind]
        split
        · exact absurd rfl q
        · cases q2
        · exact ho

/-! ### Wrong functions -/
def tk (s : Str) : Tok := .node .token "token" [.term .val s "ttext" []] [] []
def hv (r : EPy Tok) : Option (List String × List Defect × Option AV × Option AV × Option AV) := match r with
  | .ok t => some (t.kids.map (·.ty), t.ds, t.getAttr "maintype", t.getAttr "subtype", t.getAttr "content_disposition") | .error _ => none
/-- Always an IndexError (the function of the note) -/
theorem cd_wrong1 : ¬ DispHdrLaw (fun _ _ _ => .error listIndexError) := by
  intro h; exact absurd (congrArg hv ((h cfgCaught 9 []).1 rfl)) (by decide +kernel)
/-- content_disposition keeps its capitals -/
theorem cd_wrong2 : ¬ DispHdrLaw (fun cfg n v => if v = S "Ab" then .ok (.node .contentDisposition "content-disposition" [tk (S "Ab")] [] [("content_disposition", .s (S "Ab"))]) else parseContentDispositionHeader cfg n v) := by
  intro h; exact absurd (congrArg hv (((h cfgCaught 9 (S "Ab")).2.2 (tk (S "Ab")) [] (S "ab") (by decide) (by rfl) (by rfl)).1 rfl)) (by decide +kernel)
/-- Other text behind the token is no defect -/
theorem cd_wrong3 : ¬ DispHdrLaw (fun cfg n v => match parseContentDispositionHeader cfg n v with | .ok (.node c ty ks ds a) => .ok (.node c ty ks (ds.filter fun d => !startsWith d.msg (S "Only")) a) | r => r) := by
  intro h
  obtain ⟨ts, a, b⟩ := (((h cfgCaught 9 (S "a@")).2.2 (tk (S "a")) [64] (S "a") (by decide) (by rfl) (by rfl)).2.2 (by decide) (by decide)).1 [.sp 64] rfl ⟨by decide, by decide, trivial⟩ ⟨by decide, by simp⟩
  obtain ⟨ts', rfl, a⟩ := a; cases a
  exact absurd (congrArg hv b) (by decide +kernel)
/-- A value without a token at the start is refused -/
theorem cd_wrong4 : ¬ DispHdrLaw (fun cfg n v => match getToken n v with | .error e => if v = [] then parseContentDispositionHeader cfg n v else .error e | _ => parseContentDispositionHeader cfg n v) := by
  intro h
  obtain ⟨ts, a, b⟩ := (((h cfgCaught 9 [64]).2.1 (.hpe (S "expected token but found '@'")) (by decide) (by rfl)).2 rfl).1 [.sp 64] rfl ⟨by decide, by decide, trivial⟩ ⟨by decide, by simp⟩
  obtain ⟨ts', rfl, a⟩ := a; cases a
  exact absurd (congrArg hv b) (by decide +kernel)
/-- text and plain without a defect for every value (the function of the note) -/
theorem ct_wrong1 : ¬ TypeHdrLaw (fun _ _ _ => .ok (.node .contentType "content-type" [] [] [("maintype", .s (S "text")), ("subtype", .s (S "plain"))])) := by
  intro h; exact absurd (congrArg hv ((h cfgCaught 9 []).1 rfl)) (by decide +kernel)
/-- maintype is set although no `/` follows -/
theorem ct_wrong2 : ¬ TypeHdrLaw (fun cfg n v => match parseContentTypeHeader cfg n v, getToken n v with | .ok (.node c ty ks ds []), .ok (t, []) => .ok (.node c ty ks ds [("maintype", .s t.str)]) | r, _ => r) := by
  intro h; exact absurd (congrArg hv (((h cfgCaught 9 [97]).2.2 (tk [97]) [] (by decide) (by rfl)).1 rfl)) (by decide +kernel)
/-- maintype and subtype stay when other text follows them -/
theorem ct_wrong3 : ¬ TypeHdrLaw (fun cfg n v => match parseContentTypeHeader cfg n v with | .ok (.node c ty (a :: b :: d :: ks) ds []) => .ok (.node c ty (a :: b :: d :: ks) ds [("maintype", .s a.str), ("subtype", .s d.str)]) | r => r) := by
  intro h
  obtain ⟨ts, a, b⟩ := (((((h cfgCaught 9 (S "a/b@")).2.2 (tk [97]) (S "/b@") (by decide) (by rfl)).2.2 (S "b@") [97] rfl (by rfl)).2 (tk [98]) [64] [98] (by rfl) (by rfl)).2.2 (by decide) (by decide)).1 [.sp 64] rfl ⟨by decide, by decide, trivial⟩ ⟨by decide, by simp⟩
  obtain ⟨ts', rfl, a⟩ := a; cases a
  exact absurd (congrArg hv b) (by decide +kernel)
/-- A missing subtype is no defect -/
theorem ct_wrong4 : ¬ TypeHdrLaw (fun cfg n v => match parseContentTypeHeader cfg n v with | .ok (.node c ty ks ds a) => .ok (.node c ty ks (ds.filter (· != expected "subtype" [])) a) | r => r) := by
  intro h
  obtain ⟨ts, a, b⟩ := (((((h cfgCaught 9 (S "a/")).2.2 (tk [97]) (S "/") (by decide) (by rfl)).2.2 [] [97] rfl (by rfl)).1 (.hpe (S "expected ttext but found ''")) (by rfl)).2 rfl).1 [] rfl trivial ⟨by decide, by simp⟩
  cases a
  exact absurd (congrArg hv b) (by decide +kernel)
def DispHdrLawHere : Prop := DispHdrLaw parseContentDispositionHeader
def TypeHdrLawHere : Prop := TypeHdrLaw parseContentTypeHeader
theorem dispHdrLawHere : DispHdrLawHere := dispHdrLaw_proven
theorem typeHdrLawHere : TypeHdrLawHere := typeHdrLaw_proven
end PyLean.TextLibs.Email.Ct
