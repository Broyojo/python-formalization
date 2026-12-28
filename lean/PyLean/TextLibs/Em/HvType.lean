import PyLean.TextLibs.Em.HvMsg

/-! `parse_content_type_header` and `parse_content_disposition_header` (Lib/email/_header_value_parser.py:2703-2787) -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Email.Ct

open PyLean.UnicodeObj PyLean.TextLibs.Email

def SEP : Tok := VT [59] "parameter-separator"
def SL : Tok := VT [47] "content-type-separator"
/-- What _find_mime_parameters finds in a text r that ought not to be there: the elements that it gives to an empty token list, or the exception that leaves it. Every text r has this outcome. -/
def found (cfg : Cfg) (n : Nat) (r : Str) : EPy (List Tok) := (findMimeParameters cfg n (mkL .plain) r).map Tok.kids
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
  (r ≠ [] → headIs (· == 59) r = false → x = grow c K [onlyP what r] a' (found cfg n r))
/-- `parse_content_disposition_header(v)`. An empty v is a missing value. Without a token at the start there is one defect with v, no content_disposition of its own, and the elements are those found in v. Else content_disposition is the value of the token without white space at its ends and in lower case; `;` and parameters may follow; for anything else there is one defect with the rest, and the elements found in it. -/
def DispHdrLaw (f : Cfg → Nat → Str → EPy Tok) : Prop := ∀ cfg n v,
  (v = [] → f cfg n v = .ok (.node .contentDisposition "content-disposition" [] [missingValue (S "Missing content disposition")] [])) ∧
  (∀ e, v ≠ [] → getToken n v = .error e → (e.isHpe = false → f cfg n v = .error e) ∧
    (e.isHpe = true → f cfg n v = grow .contentDisposition [] [expected "disposition" v] [] (found cfg n v))) ∧
  (∀ tok r nm, v ≠ [] → getToken n v = .ok (tok, r) → tokenName tok = .ok nm →
    After cfg n .contentDisposition [tok] [("content_disposition", .s nm)] [("content_disposition", .s nm)] "disposition" r (f cfg n v))
/-- `parse_content_type_header(v)`. An empty v is a missing value; without a token at the start there is one defect with v. If no `/` follows the token, one defect, and the elements found in the rest; maintype is not set. Behind the `/`: without a token one defect with the rest, and maintype alone is set. With one, maintype and subtype are the values of the two tokens without white space at their ends and in lower case; `;` and parameters may follow; for anything else there is one defect with the rest, the elements found in it, and neither maintype nor subtype is set. What is not set is that of the class, text and plain. -/
def TypeHdrLaw (f : Cfg → Nat → Str → EPy Tok) : Prop := ∀ cfg n v,
  (v = [] → f cfg n v = .ok (.node .contentType "content-type" [] [missingValue (S "Missing content type specification")] [])) ∧
  (∀ e, v ≠ [] → getToken n v = .error e → (e.isHpe = false → f cfg n v = .error e) ∧
    (e.isHpe = true → f cfg n v = grow .contentType [] [expected "maintype" v] [] (found cfg n v))) ∧
  (∀ tok r, v ≠ [] → getToken n v = .ok (tok, r) →
    (r = [] → f cfg n v = .ok (.node .contentType "content-type" [tok] [noSlash] [])) ∧
    (r ≠ [] → headIs (· == 47) r = false → f cfg n v = grow .contentType [tok] [noSlash] [] (found cfg n r)) ∧
    (∀ w mt, r = 47 :: w → tokenName tok = .ok mt →
      (∀ e, getToken n w = .error e → (e.isHpe = false → f cfg n v = .error e) ∧
        (e.isHpe = true → f cfg n v = grow .contentType [tok, SL] [expected "subtype" w] [("maintype", .s mt)] (found cfg n w))) ∧
      (∀ t2 r2 st, getToken n w = .ok (t2, r2) → tokenName t2 = .ok st →
        After cfg n .contentType [tok, SL, t2] [("maintype", .s mt), ("subtype", .s st)] [] "type" r2 (f cfg n v))))

/-- The loop only appends: the list that it is given decides nothing else -/
theorem loop_grow (cfg : Cfg) (c c' : LC) (ty ty' : String) (K : List Tok) (ds ds' : List Defect) (a a' : List (String × AV)) : ∀ (n : Nat) (r : Str) (L : List Tok),
    findParamsLoop cfg n r (.node c ty (K ++ L) ds a) = (findParamsLoop cfg n r (.node c' ty' L ds' a')).map fun x => (.node c ty (K ++ x.1.kids) ds a, x.2)
  | 0, _, _ => rfl
  | n + 1, [], L => rfl
  | n + 1, x :: r, L => by
    unfold findParamsLoop
    dsimp only
    split
    · rfl
    · split
      · have := loop_grow cfg c c' ty ty' K ds ds' a a' n r (L ++ [VT [x] "misplaced-special"])
        simpa [Tok.push] using this
      · cases getPhrase cfg n (x :: r) with
        | error e => rfl
        | ok y =>
          have := loop_grow cfg c c' ty ty' K ds ds' a a' n y.2 (L ++ [y.1])
          simpa [Tok.push, bind, Except.bind] using this
theorem loop_node (cfg : Cfg) (c : LC) (ty : String) (ds : List Defect) (a : List (String × AV)) (n : Nat) (r : Str) (L : List Tok) (x : Tok × Str)
    (h : findParamsLoop cfg n r (.node c ty L ds a) = .ok x) : ∃ M, x.1 = .node c ty M ds a := by
  have := loop_grow cfg c c ty ty L ds ds a a n r []
  rw [List.append_nil, h] at this
  cases h2 : findParamsLoop cfg n r (.node c ty [] ds a) with
  | error e => rw [h2] at this; cases this
  | ok y => rw [h2] at this; exact ⟨_, congrArg Prod.fst (Except.ok.inj this)⟩
theorem fmp_found (cfg : Cfg) (n : Nat) (c : LC) (K : List Tok) (ds : List Defect) (a : List (String × AV)) (r : Str) :
    findMimeParameters cfg n (.node c c.defTy K ds a) r = grow c K ds a (found cfg n r) := by
  have h := loop_grow cfg c .plain c.defTy LC.plain.defTy K ds [] a [] n r []
  rw [List.append_nil] at h
  unfold found findMimeParameters mkL
  rw [h]
  cases h2 : findParamsLoop cfg n r (.node .plain LC.plain.defTy [] [] []) with
  | error e => rfl
  | ok x =>
    obtain ⟨M, e⟩ := loop_node _ _ _ _ _ _ _ _ _ h2
    obtain ⟨t, w⟩ := x
    dsimp only at e; subst e
    cases w with
    | nil => rfl
    | cons y w =>
      simp only [bind, Except.bind, Except.map]
      cases parseMimeParameters cfg n w with
      | error e => rfl
      | ok mp => simp [pure, Except.pure, Tok.push, Tok.kids, grow]
theorem dispHdrLaw_proven : DispHdrLaw parseContentDispositionHeader := by
  intro cfg n v
  refine ⟨fun h => by subst h; rfl, fun e hv h => ?_, fun tok r nm hv h h2 => ?_⟩
  · have hv' : v.isEmpty = false := by cases v <;> simp_all
    refine ⟨fun q => ?_, fun q => Eq.trans ?_ (fmp_found cfg n .contentDisposition [] [expected "disposition" v] [] v)⟩ <;>
      unfold parseContentDispositionHeader <;> simp only [hv', Bool.false_eq_true, if_false, h, q, Bool.not_true, Bool.not_false, if_true]
    · rfl
    · rfl
  · have hv' : v.isEmpty = false := by cases v <;> simp_all
    refine ⟨fun q => ?_, fun w q => ?_, fun q q2 => Eq.trans ?_ (fmp_found cfg n .contentDisposition [tok] [onlyP "disposition" r] [("content_disposition", .s nm)] r)⟩
    · subst q; unfold parseContentDispositionHeader; simp only [hv', Bool.false_eq_true, if_false, h, h2, bind, Except.bind]; rfl
    · subst q; refine ⟨fun mp q => ?_, fun e q => ?_⟩ <;> unfold parseContentDispositionHeader <;> simp only [hv', Bool.false_eq_true, if_false, h, h2, bind, Except.bind, q] <;> rfl
    · unfold parseContentDispositionHeader; simp only [hv', Bool.false_eq_true, if_false, h, h2, bind, Except.bind]
      split
      · exact absurd rfl q
      · cases q2
      · rfl
theorem typeHdrLaw_proven : TypeHdrLaw parseContentTypeHeader := by
  intro cfg n v
  refine ⟨fun h => by subst h; rfl, fun e hv h => ?_, fun tok r hv h => ?_⟩
  · have hv' : v.isEmpty = false := by cases v <;> simp_all
    refine ⟨fun q => ?_, fun q => Eq.trans ?_ (fmp_found cfg n .contentType [] [expected "maintype" v] [] v)⟩ <;>
      unfold parseContentTypeHeader <;> simp only [hv', Bool.false_eq_true, if_false, h, q, Bool.not_true, Bool.not_false, if_true]
    · rfl
    · rfl
  · have hv' : v.isEmpty = false := by cases v <;> simp_all
    refine ⟨fun q => ?_, fun q q2 => Eq.trans ?_ (fmp_found cfg n .contentType [tok] [noSlash] [] r), fun w mt q hm => ⟨fun e h3 => ?_, fun t2 r2 st h3 h4 => ?_⟩⟩
    · subst q; unfold parseContentTypeHeader; simp only [hv', Bool.false_eq_true, if_false, h]; rfl
    · unfold parseContentTypeHeader; simp only [hv', Bool.false_eq_true, if_false, h]
      split
      · cases q2
      · rw [if_neg (by cases r <;> simp_all)]; rfl
    · subst q
      refine ⟨fun q => ?_, fun q => Eq.trans ?_ (fmp_found cfg n .contentType [tok, SL] [expected "subtype" w] [("maintype", .s mt)] w)⟩ <;>
        unfold parseContentTypeHeader <;> simp only [hv', Bool.false_eq_true, if_false, h, hm, h3, q, bind, Except.bind, Bool.not_true, Bool.not_false, if_true]
      · rfl
      · rfl
    · subst q
      refine ⟨fun q => ?_, fun p q => ?_, fun q q2 => Eq.trans ?_ (fmp_found cfg n .contentType [tok, SL, t2] [onlyP "type" r2] [] r2)⟩
      · subst q; unfold parseContentTypeHeader; simp only [hv', Bool.false_eq_true, if_false, h, hm, h3, h4, bind, Except.bind]; rfl
      · subst q; refine ⟨fun mp q => ?_, fun e q => ?_⟩ <;> unfold parseContentTypeHeader <;> simp only [hv', Bool.false_eq_true, if_false, h, hm, h3, h4, bind, Except.bind, q] <;> rfl
      · unfold parseContentTypeHeader; simp only [hv', Bool.false_eq_true, if_false, h, hm, h3, h4, bind, Except.bind]
        split
        · exact absurd rfl q
        · cases q2
        · rfl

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
  exact absurd (congrArg hv (((h cfgCaught 9 (S "a@")).2.2 (tk (S "a")) [64] (S "a") (by decide) (by rfl) (by rfl)).2.2 (by decide) (by decide))) (by decide +kernel)
/-- A value without a token at the start is refused -/
theorem cd_wrong4 : ¬ DispHdrLaw (fun cfg n v => match getToken n v with | .error e => if v = [] then parseContentDispositionHeader cfg n v else .error e | _ => parseContentDispositionHeader cfg n v) := by
  intro h
  exact absurd (congrArg hv (((h cfgCaught 9 [64]).2.1 (.hpe (S "expected token but found '@'")) (by decide) (by rfl)).2 rfl)) (by decide +kernel)
/-- text and plain without a defect for every value (the function of the note) -/
theorem ct_wrong1 : ¬ TypeHdrLaw (fun _ _ _ => .ok (.node .contentType "content-type" [] [] [("maintype", .s (S "text")), ("subtype", .s (S "plain"))])) := by
  intro h; exact absurd (congrArg hv ((h cfgCaught 9 []).1 rfl)) (by decide +kernel)
/-- maintype is set although no `/` follows -/
theorem ct_wrong2 : ¬ TypeHdrLaw (fun cfg n v => match parseContentTypeHeader cfg n v, getToken n v with | .ok (.node c ty ks ds []), .ok (t, []) => .ok (.node c ty ks ds [("maintype", .s t.str)]) | r, _ => r) := by
  intro h; exact absurd (congrArg hv (((h cfgCaught 9 [97]).2.2 (tk [97]) [] (by decide) (by rfl)).1 rfl)) (by decide +kernel)
/-- maintype and subtype stay when other text follows them -/
theorem ct_wrong3 : ¬ TypeHdrLaw (fun cfg n v => match parseContentTypeHeader cfg n v with | .ok (.node c ty (a :: b :: d :: ks) ds []) => .ok (.node c ty (a :: b :: d :: ks) ds [("maintype", .s a.str), ("subtype", .s d.str)]) | r => r) := by
  intro h
  exact absurd (congrArg hv (((((h cfgCaught 9 (S "a/b@")).2.2 (tk [97]) (S "/b@") (by decide) (by rfl)).2.2 (S "b@") [97] rfl (by rfl)).2 (tk [98]) [64] [98] (by rfl) (by rfl)).2.2 (by decide) (by decide))) (by decide +kernel)
/-- A missing subtype is no defect -/
theorem ct_wrong4 : ¬ TypeHdrLaw (fun cfg n v => match parseContentTypeHeader cfg n v with | .ok (.node c ty ks ds a) => .ok (.node c ty ks (ds.filter (· != expected "subtype" [])) a) | r => r) := by
  intro h
  exact absurd (congrArg hv (((((h cfgCaught 9 (S "a/")).2.2 (tk [97]) (S "/") (by decide) (by rfl)).2.2 [] [97] rfl (by rfl)).1 (.hpe (S "expected ttext but found ''")) (by rfl)).2 rfl)) (by decide +kernel)
/-- A file name behind a blank instead of a `;`: the value is refused (the function of the note) -/
def missSemi : Str := S "a b=\"x\""
theorem cd_wrong5 : ¬ DispHdrLaw (fun cfg n v => if v = missSemi then .error listIndexError else parseContentDispositionHeader cfg n v) := by
  intro h
  exact absurd (congrArg hv (((h cfgCaught 30 missSemi).2.2 _ (S "b=\"x\"") (S "a") (by decide) (by rfl) (by rfl)).2.2 (by decide) (by decide))) (by decide +kernel)
/-- The same text without a defect (the function of the note) -/
theorem cd_wrong6 : ¬ DispHdrLaw (fun cfg n v => match parseContentDispositionHeader cfg n v with | .ok (.node c ty ks ds a) => if v = missSemi then .ok (.node c ty ks [] a) else .ok (.node c ty ks ds a) | r => r) := by
  intro h
  exact absurd (congrArg hv (((h cfgCaught 30 missSemi).2.2 _ (S "b=\"x\"") (S "a") (by decide) (by rfl) (by rfl)).2.2 (by decide) (by decide))) (by decide +kernel)
/-- maintype stays, and there is no defect, for a quoted string behind the subtype (the function of the note) -/
theorem ct_wrong5 : ¬ TypeHdrLaw (fun cfg n v => match parseContentTypeHeader cfg n v with | .ok (.node c ty ks ds a) => if v = S "a/b \"x\"" then .ok (.node c ty ks [] [("maintype", .s [97])]) else .ok (.node c ty ks ds a) | r => r) := by
  intro h
  exact absurd (congrArg hv (((((h cfgCaught 30 (S "a/b \"x\"")).2.2 (tk [97]) (S "/b \"x\"") (by decide) (by rfl)).2.2 (S "b \"x\"") [97] rfl (by rfl)).2 _ (S "\"x\"") [98] (by rfl) (by rfl)).2.2 (by decide) (by decide))) (by decide +kernel)
def DispHdrLawHere : Prop := DispHdrLaw parseContentDispositionHeader
def TypeHdrLawHere : Prop := TypeHdrLaw parseContentTypeHeader
theorem dispHdrLawHere : DispHdrLawHere := dispHdrLaw_proven
theorem typeHdrLawHere : TypeHdrLawHere := typeHdrLaw_proven
end PyLean.TextLibs.Email.Ct
