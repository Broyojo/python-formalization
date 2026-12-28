import PyLean.TextLibs.Em.HvLex
import PyLean.TextLibs.EmailAccess
import PyLean.TextLibs.EmailMimeSpec
import PyLean.TextLibs.EmailUnstruct

/-! `parse_mime_version` (Lib/email/_header_value_parser.py:2232-2298) for every text, and the `parse` methods of headerregistry.py that hand their text to one parser -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Email

open PyLean.UnicodeObj

/-! ### MIME-Version -/
/-- An optional CFWS at the start of v: the elements it gives, and the rest -/
def Skip (n : Nat) (v : Str) (k : List Tok) (r : Str) : Prop :=
  (headIs isCfwsLeader v = false ∧ k = [] ∧ r = v) ∨ (headIs isCfwsLeader v = true ∧ ∃ t, getCfws n v = .ok (t, r) ∧ k = [t])
/-- What stands for a number: a run of characters up to a blank, a tab, `(` (and up to the first `.` for the major number) -/
def Run (stop : Nat → Bool) (d s : Str) : Prop := (∀ c ∈ d, stop c = false) ∧ (s = [] ∨ headIs stop s = true)
/-- The number of the run: int() of it if all of it is digits, else none -/
def Num (cfg : Cfg) (d : Str) (m : Option Nat) : Prop :=
  (isdigitStr d = false ∧ m = none) ∨ (isdigitStr d = true ∧ ∃ k, pyInt cfg.maxd d = .ok k ∧ m = some k)
def numTok (d : Str) : Tok := VT d (if isdigitStr d then "digits" else "xtext")
def numAttr (a : String) (m : Option Nat) : List (String × AV) := match m with | some k => [(a, .n k)] | none => []
def badNum (what : String) (d : Str) : List Defect := if isdigitStr d then [] else [invalidHeader (S ("Expected MIME " ++ what ++ " version number but found ") ++ unicodeRepr d)]
def onlyCfws : Defect := missingValue (S "Expected MIME version number but found only CFWS")
def onlyMajor : Defect := invalidHeader (S "Incomplete MIME version; found only major number")
def excess : Defect := invalidHeader (S "Excess non-CFWS text after MIME version")
def stopMaj (c : Nat) : Bool := c == 46 || isCfwsLeader c
def stopMin (c : Nat) : Bool := isCfwsLeader c
def opt {α : Type} (b : Bool) (x : α) : List α := if b then [x] else []
/-- v up to the point: CFWS k1, the run d1 that stands for the major number, CFWS k2, and the rest s2; m1 is the major number -/
structure Upto (cfg : Cfg) (n : Nat) (v : Str) (k1 : List Tok) (d1 s1 : Str) (k2 : List Tok) (s2 : Str) (m1 : Option Nat) : Prop where
  ne : v ≠ []
  a : Skip n v k1 (d1 ++ s1)
  b : Run stopMaj d1 s1
  c : Skip n s1 k2 s2
  d : Num cfg d1 m1
/-- The defects of the major number -/
def majDefects (d1 s1 : Str) : List Defect := opt (d1 ++ s1).isEmpty onlyCfws ++ badNum "major" d1
def mvTok (ks : List Tok) (ds : List Defect) (a : List (String × AV)) : Tok := .node .mimeVersion "mime-version" ks ds a
/-- `parse_mime_version(v)` for a v that is cut in its parts: the elements are the parts in their order, the point as well; major and minor are set exactly if their run is all digits; the defects are listed in the order in which the parts stand. -/
def MimeVersionLaw (f : Cfg → Nat → Str → EPy Tok) : Prop := ∀ cfg n,
  f cfg n [] = .ok (mvTok [] [missingValue (S "Missing MIME version number (eg: 1.0)")] []) ∧
  (∀ v k1 d1 s1 k2 s2 m1, Upto cfg n v k1 d1 s1 k2 s2 m1 →
    (headIs (· == 46) s2 = false →
      f cfg n v = .ok (mvTok (k1 ++ [numTok d1] ++ k2 ++ opt (!s2.isEmpty) (VT s2 "xtext")) (majDefects d1 s1 ++ opt m1.isSome onlyMajor) (numAttr "major" m1))) ∧
    (∀ t k3, s2 = 46 :: t → Skip n t k3 [] →
      f cfg n v = .ok (mvTok (k1 ++ [numTok d1] ++ k2 ++ [VT [46] "version-separator"] ++ k3) (majDefects d1 s1 ++ opt m1.isSome onlyMajor) (numAttr "major" m1))) ∧
    (∀ t k3 d2 s3, s2 = 46 :: t → Skip n t k3 (d2 ++ s3) → d2 ++ s3 ≠ [] → Run stopMin d2 s3 →
      (∀ k4 x m2, Skip n s3 k4 x → Num cfg d2 m2 →
        f cfg n v = .ok (mvTok (k1 ++ [numTok d1] ++ k2 ++ [VT [46] "version-separator"] ++ k3 ++ [numTok d2] ++ k4 ++ opt (!x.isEmpty) (VT x "xtext"))
          (majDefects d1 s1 ++ badNum "minor" d2 ++ opt (!x.isEmpty) excess) (numAttr "major" m1 ++ numAttr "minor" m2))) ∧
      (∀ e, isdigitStr d2 = true → pyInt cfg.maxd d2 = .error e → f cfg n v = .error e))) ∧
  (∀ v k1 d1 s1 e, v ≠ [] → Skip n v k1 (d1 ++ s1) → Run stopMaj d1 s1 → isdigitStr d1 = true → pyInt cfg.maxd d1 = .error e → f cfg n v = .error e)
theorem skip_opt {n : Nat} {v : Str} {k : List Tok} {r : Str} (h : Skip n v k r) (c : LC) (ty : String) (K : List Tok) (ds : List Defect) (a : List (String × AV)) :
    optCfws n (.node c ty K ds a) v = .ok (.node c ty (K ++ k) ds a, r) := by
  unfold optCfws
  rcases h with ⟨h, rfl, rfl⟩ | ⟨h, t, e, rfl⟩
  · rw [h]; simp; rfl
  · rw [h, e]; rfl
theorem run_cut {stop p : Nat → Bool} (hp : ∀ c, p c = !stop c) {d s : Str} (h : Run stop d s) : (d ++ s).takeWhile p = d :=
  take_run p (fun c hc => by rw [hp, h.1 c hc]; rfl) (by
    rcases h.2 with rfl | h
    · rfl
    · cases s with
      | nil => cases h
      | cons x t => have : stop x = true := h
                    simp [headIs, hp, this])
/-! The body cut at its steps -/
def mvEnd (mv : Tok) (value : Str) : EPy Tok :=
  if value.isEmpty then .ok mv else .ok ((mv.addDefect excess).push (VT value "xtext"))
def mvNum (cfg : Cfg) (what : String) (d : Str) (mv : Tok) : EPy Tok :=
  if !isdigitStr d then .ok ((mv.addDefect (invalidHeader (S ("Expected MIME " ++ what ++ " version number but found ") ++ unicodeRepr d))).push (VT d "xtext"))
  else match pyInt cfg.maxd d with
    | .ok k => .ok ((mv.setAttr what (.n k)).push (VT d "digits"))
    | .error e => .error e
def mvMinor (cfg : Cfg) (n : Nat) (mv : Tok) (value : Str) : EPy Tok :=
  let d := value.takeWhile (fun c => !isCfwsLeader c)
  mvNum cfg "minor" d mv >>= fun mv => optCfws n mv (value.drop d.length) >>= fun p => mvEnd p.1 p.2
def mvAfter (cfg : Cfg) (n : Nat) (mv : Tok) (value : Str) : EPy Tok :=
  let mv' := if (mv.getAttr "major").isSome then mv.addDefect onlyMajor else mv
  match value with
  | 46 :: value => optCfws n (mv.push (VT [46] "version-separator")) value >>= fun p =>
      if p.2.isEmpty then .ok (if (mv.getAttr "major").isSome then p.1.addDefect onlyMajor else p.1) else mvMinor cfg n p.1 p.2
  | value => .ok (if value.isEmpty then mv' else mv'.push (VT value "xtext"))
def mvMajor (cfg : Cfg) (n : Nat) (mv : Tok) (value : Str) : EPy Tok :=
  let d := value.takeWhile (fun c => c != 46 && !isCfwsLeader c)
  mvNum cfg "major" d mv >>= fun mv => optCfws n mv (value.drop d.length) >>= fun p => mvAfter cfg n p.1 p.2
def mvFirst (n : Nat) (v : Str) : EPy (Tok × Str) :=
  if headIs isCfwsLeader v then getCfws n v >>= fun p => .ok (if p.2.isEmpty then ((mkL .mimeVersion).push p.1).addDefect onlyCfws else (mkL .mimeVersion).push p.1, p.2) else .ok (mkL .mimeVersion, v)
theorem mv_minor (cfg : Cfg) (n : Nat) (mv : Tok) (value : Str) :
    (do let digits := value.takeWhile (fun c => !isCfwsLeader c)
        let value := value.drop digits.length
        let mv ← if !isdigitStr digits then
            pure ((mv.addDefect (invalidHeader (S "Expected MIME minor version number but found " ++ unicodeRepr digits))).push (VT digits "xtext"))
          else do
            let k ← pyInt cfg.maxd digits
            pure ((mv.setAttr "minor" (.n k)).push (VT digits "digits"))
        let (mv, value) ← optCfws n mv value
        if value.isEmpty then return mv
        return (mv.addDefect (invalidHeader (S "Excess non-CFWS text after MIME version"))).push (VT value "xtext") : EPy Tok) = mvMinor cfg n mv value := by
  unfold mvMinor mvNum mvEnd
  dsimp only
  split
  · simp only [bind, Except.bind, pure, Except.pure]; rfl
  · cases pyInt cfg.maxd (value.takeWhile (fun c => !isCfwsLeader c)) <;> simp only [bind, Except.bind, pure, Except.pure] <;> rfl
theorem mv_after (cfg : Cfg) (n : Nat) (mv : Tok) (value : Str) :
    (match value with
      | 46 :: value => do
        let (mv', value) ← optCfws n (mv.push (VT [46] "version-separator")) value
        if value.isEmpty then return (if (mv.getAttr "major").isSome then mv'.addDefect onlyMajor else mv')
        mvMinor cfg n mv' value
      | _ => do
        let mv := if (mv.getAttr "major").isSome then mv.addDefect onlyMajor else mv
        return (if value.isEmpty then mv else mv.push (VT value "xtext")) : EPy Tok) = mvAfter cfg n mv value := by
  unfold mvAfter
  split <;> rfl
theorem mv_eq (cfg : Cfg) (n : Nat) (v : Str) (hv : v.isEmpty = false) : parseMimeVersion cfg n v = mvFirst n v >>= fun p => mvMajor cfg n p.1 p.2 := by
  have maj : ∀ (p : Tok × Str), (do
      let (mv, value) := p
      let digits := value.takeWhile (fun c => c != 46 && !isCfwsLeader c)
      let value := value.drop digits.length
      let mv ← if !isdigitStr digits then
          pure ((mv.addDefect (invalidHeader (S "Expected MIME major version number but found " ++ unicodeRepr digits))).push (VT digits "xtext"))
        else do
          let k ← pyInt cfg.maxd digits
          pure ((mv.setAttr "major" (.n k)).push (VT digits "digits"))
      let (mv, value) ← optCfws n mv value
      mvAfter cfg n mv value : EPy Tok) = mvMajor cfg n p.1 p.2 := by
    intro p
    unfold mvMajor mvNum
    dsimp only
    split
    · simp only [bind, Except.bind, pure, Except.pure]; rfl
    · cases pyInt cfg.maxd (p.2.takeWhile (fun c => c != 46 && !isCfwsLeader c)) <;> simp only [bind, Except.bind, pure, Except.pure] <;> rfl
  unfold parseMimeVersion mvFirst
  simp only [hv, Bool.false_eq_true, if_false]
  simp only [← maj, ← mv_after, ← mv_minor]
  by_cases h : headIs isCfwsLeader v = true
  · simp only [h, if_true]
    cases getCfws n v <;> rfl
  · simp only [h, if_false]; rfl
theorem first_eq {n : Nat} {v : Str} {k1 : List Tok} {r : Str} (hv : v.isEmpty = false) (h : Skip n v k1 r) :
    mvFirst n v = .ok (mvTok k1 (opt r.isEmpty onlyCfws) [], r) := by
  unfold mvFirst
  rcases h with ⟨h, rfl, rfl⟩ | ⟨h, t, e, rfl⟩
  · rw [h, hv]; rfl
  · rw [h, e]; cases hr : r.isEmpty <;> simp [bind, Except.bind, hr, opt] <;> rfl
theorem num_eq (cfg : Cfg) (what : String) {d : Str} {m : Option Nat} (h : Num cfg d m) (K : List Tok) (D : List Defect) (A : List (String × AV)) (ha : A.any (·.1 == what) = false) :
    mvNum cfg what d (mvTok K D A) = .ok (mvTok (K ++ [numTok d]) (D ++ badNum what d) (A ++ numAttr what m)) := by
  unfold mvNum badNum numTok
  rcases h with ⟨q, rfl⟩ | ⟨q, k, e, rfl⟩
  · rw [q]; simp [mvTok, Tok.addDefect, Tok.push, numAttr]
  · rw [q, e]; simp only [mvTok, Tok.setAttr, ha, Tok.push, numAttr]; simp
theorem num_err (cfg : Cfg) (what : String) {d : Str} {e : EExc} (h : isdigitStr d = true) (h2 : pyInt cfg.maxd d = .error e) (mv : Tok) : mvNum cfg what d mv = .error e := by
  unfold mvNum; rw [h, h2]; rfl
theorem attr_major (K : List Tok) (D : List Defect) (m : Option Nat) : ((mvTok K D ([] ++ numAttr "major" m)).getAttr "major").isSome = m.isSome := by
  cases m <;> rfl
theorem mimeVersionLaw_proven : MimeVersionLaw parseMimeVersion := by
  intro cfg n
  have hs1 : ∀ c, (c != 46 && !isCfwsLeader c) = !stopMaj c := fun c => by unfold stopMaj; cases h : c == 46 <;> simp [bne, h]
  have hs2 : ∀ c, (!isCfwsLeader c) = !stopMin c := fun c => rfl
  have ne : ∀ {v : Str}, v ≠ [] → v.isEmpty = false := fun {v} h => by cases v; exact absurd rfl h; rfl
  refine ⟨rfl, fun v k1 d1 s1 k2 s2 m1 U => ?_, fun v k1 d1 s1 e hv ha hb hd he => ?_⟩
  · obtain ⟨hv, ha, hb, hc, hd⟩ := U
    have st : parseMimeVersion cfg n v = mvAfter cfg n (mvTok (k1 ++ [numTok d1] ++ k2) (majDefects d1 s1) ([] ++ numAttr "major" m1)) s2 := by
      rw [mv_eq _ _ _ (ne hv), first_eq (ne hv) ha]
      show mvMajor _ _ _ _ = _
      unfold mvMajor; dsimp only
      rw [run_cut hs1 hb, List.drop_left, num_eq cfg "major" hd _ _ _ rfl]
      show (optCfws n _ s1 >>= _) = _
      unfold mvTok; rw [skip_opt hc]; rfl
    rw [st]
    refine ⟨fun h2 => ?_, fun t k3 e2 h3 => ?_, fun t k3 d2 s3 e2 h3 h4 h5 => ?_⟩
    · unfold mvAfter; dsimp only
      split
      · cases h2
      · rw [attr_major]; cases m1 <;> cases s2 <;> simp [opt, mvTok, Tok.addDefect, Tok.push]
    · subst e2; unfold mvAfter; dsimp only; rw [attr_major]; unfold mvTok; simp only [Tok.push]; rw [skip_opt h3]
      cases m1 <;> simp [opt, bind, Except.bind, Tok.addDefect]
    · have st2 : mvAfter cfg n (mvTok (k1 ++ [numTok d1] ++ k2) (majDefects d1 s1) ([] ++ numAttr "major" m1)) s2 =
          mvMinor cfg n (mvTok (k1 ++ [numTok d1] ++ k2 ++ [VT [46] "version-separator"] ++ k3) (majDefects d1 s1) ([] ++ numAttr "major" m1)) (d2 ++ s3) := by
        subst e2; unfold mvAfter; dsimp only; unfold mvTok; simp only [Tok.push]; rw [skip_opt h3]
        simp only [bind, Except.bind, ne h4, Bool.false_eq_true, if_false]
      rw [st2]
      refine ⟨fun k4 x m2 h6 h7 => ?_, fun e h6 h7 => ?_⟩
      · unfold mvMinor; dsimp only
        rw [run_cut hs2 h5, List.drop_left, num_eq cfg "minor" h7 _ _ _ (by cases m1 <;> rfl)]
        show (optCfws n _ s3 >>= _) = _
        unfold mvTok; rw [skip_opt h6]
        show mvEnd _ x = _
        unfold mvEnd; cases x <;> simp [opt, Tok.addDefect, Tok.push]
      · unfold mvMinor; dsimp only
        rw [run_cut hs2 h5, num_err cfg "minor" h6 h7]; rfl
  · rw [mv_eq _ _ _ (ne hv), first_eq (ne hv) ha]
    show mvMajor _ _ _ _ = _
    unfold mvMajor; dsimp only
    rw [run_cut hs1 hb, num_err cfg "major" hd he]; rfl

/-! ### Wrong functions for `parse_mime_version` -/
def attrN (a : List (String × AV)) : List (String × Nat) := a.map fun x => (x.1, match x.2 with | .n k => k + 1 | _ => 0)
def mview : EPy Tok → Option EExc × List (Str × List Defect) × List Defect × List (String × Nat)
  | .error e => (some e, [], [], [])
  | .ok (.node _ _ ks ds a) => (none, ks.map (fun k => (k.str, k.ds)), ds, attrN a)
  | .ok (.term _ s _ ds) => (none, [(s, [])], ds, [])
theorem noskip {n : Nat} {v : Str} (h : headIs isCfwsLeader v = false) : Skip n v [] v := .inl ⟨h, rfl, rfl⟩
/-- `d1.d2` with nothing else -/
theorem mv_plain {f : Cfg → Nat → Str → EPy Tok} (h : MimeVersionLaw f) (n : Nat) {d1 d2 x : Str} {m1 m2 : Option Nat} (h1 : Run stopMaj d1 (46 :: (d2 ++ x))) (hl : headIs isCfwsLeader (d1 ++ 46 :: (d2 ++ x)) = false)
    (h2 : Run stopMin d2 x) (h3 : headIs isCfwsLeader (d2 ++ x) = false) (hn : d2 ++ x ≠ []) (q1 : Num cfgCaught d1 m1) (q2 : Num cfgCaught d2 m2) (hx : headIs isCfwsLeader x = false) :
    f cfgCaught n (d1 ++ 46 :: (d2 ++ x)) = .ok (mvTok ([numTok d1, VT [46] "version-separator", numTok d2] ++ opt (!x.isEmpty) (VT x "xtext")) (badNum "major" d1 ++ badNum "minor" d2 ++ opt (!x.isEmpty) excess) (numAttr "major" m1 ++ numAttr "minor" m2)) := by
  have U : Upto cfgCaught n (d1 ++ 46 :: (d2 ++ x)) [] d1 (46 :: (d2 ++ x)) [] (46 :: (d2 ++ x)) m1 := ⟨by simp, noskip hl, h1, noskip rfl, q1⟩
  have := (((h cfgCaught n).2.1 _ _ _ _ _ _ _ U).2.2 _ [] d2 x rfl (noskip h3) hn h2).1 [] x m2 (noskip hx) q2
  have e : majDefects d1 (46 :: (d2 ++ x)) = badNum "major" d1 := by unfold majDefects; cases d1 <;> rfl
  rw [this, e]; simp
instance (stop : Nat → Bool) (d s : Str) : Decidable (Run stop d s) := inferInstanceAs (Decidable (_ ∧ _))
/-- Always the error of int() (the function of the note) -/
theorem mv_wrong1 : ¬ MimeVersionLaw (fun _ _ _ => .error (.valueError [])) := by
  intro h; exact absurd (congrArg mview (h cfgCaught 9).1) (by decide +kernel)
/-- A major number that is no number is passed over and the minor one is dropped -/
theorem mv_wrong2 : ¬ MimeVersionLaw (fun cfg n v => match parseMimeVersion cfg n v with | .ok (.node c ty ks ds a) => .ok (.node c ty ks ds (if a.any (·.1 == "major") then a else [])) | e => e) := by
  intro h
  have := mv_plain h 9 (d1 := [120]) (d2 := [53]) (x := []) (m1 := none) (m2 := some 5) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide) (.inl ⟨by decide +kernel, rfl⟩) (.inr ⟨by decide +kernel, 5, by rfl, rfl⟩) rfl
  exact absurd (congrArg mview this) (by decide +kernel)
/-- A version without a minor number is complete -/
theorem mv_wrong3 : ¬ MimeVersionLaw (fun cfg n v => match parseMimeVersion cfg n v with | .ok (.node c ty ks ds a) => .ok (.node c ty ks (ds.filter (· != onlyMajor)) a) | e => e) := by
  intro h
  have := ((h cfgCaught 9).2.1 [49] [] [49] [] [] [] (some 1) ⟨by decide, noskip (by decide), by decide +kernel, noskip rfl, .inr ⟨by decide +kernel, 1, by rfl, rfl⟩⟩).1 rfl
  exact absurd (congrArg mview this) (by decide +kernel)
/-- The minor number ends at a second point, as the major one does -/
theorem mv_wrong4 : ¬ MimeVersionLaw (fun cfg n v => if v = S "1.0.1" then .ok (mvTok [numTok [49], VT [46] "version-separator", numTok [48], VT (S ".1") "xtext"] [excess] [("major", .n 1), ("minor", .n 0)]) else parseMimeVersion cfg n v) := by
  intro h
  have := mv_plain h 9 (d1 := [49]) (d2 := S "0.1") (x := []) (m1 := some 1) (m2 := none) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide) (.inr ⟨by decide +kernel, 1, by rfl, rfl⟩) (.inl ⟨by decide +kernel, rfl⟩) rfl
  exact absurd (congrArg mview this) (by decide +kernel)

/-! ### The `parse` methods -/
/-- What the kwds hold -/
inductive KV
  | defs (l : List Defect) | tree (t : Tok) | text (s : Str) | num (m : Option AV) | pairs (d : List (Str × Str)) | none
/-- The kwds in the order in which they were set, and what was raised -/
abbrev Kw := List (String × KV) × Option EExc
/-- `kwds['parse_tree'] = parse_tree = cls.value_parser(value)`, `kwds['decoded'] = str(parse_tree)`, `kwds['defects'].extend(parse_tree.all_defects)` -/
def treeKw (d0 : List Defect) (t : Tok) : List (String × KV) := [("defects", .defs (d0 ++ t.allDefects)), ("parse_tree", .tree t), ("decoded", .text t.str)]
/-- `ContentTransferEncodingHeader.parse`, :508-512 -/
def cteParse (cfg : Cfg) (n : Nat) (v : Str) (d0 : List Defect) : Kw :=
  match parseCteHeader cfg n v with
  | .ok t => (treeKw d0 t, Option.none)
  | .error e => ([("defects", .defs d0)], some e)
/-- `UnstructuredHeader.parse`, :263-266: the defects of the tree are not handed on -/
def unstrParse (cfg : Cfg) (n : Nat) (v : Str) (d0 : List Defect) : Kw :=
  match getUnstructured cfg n v with
  | .ok t => ([("defects", .defs d0), ("parse_tree", .tree t), ("decoded", .text t.str)], Option.none)
  | .error e => ([("defects", .defs d0)], some e)
/-- `'{}'.format(x)` of a number or None -/
def fmt : Option AV → Str
  | some (.n k) => S (toString k)
  | _ => S "None"
/-- `MIMEVersionHeader.parse`, :406-416 -/
def mvParse (cfg : Cfg) (n : Nat) (v : Str) (d0 : List Defect) : Kw :=
  match parseMimeVersion cfg n v with
  | .ok t =>
    let major := if (t.getAttr "minor").isNone then Option.none else t.getAttr "major"
    let minor := t.getAttr "minor"
    (treeKw d0 t ++ [("major", .num major), ("minor", .num minor),
      ("version", if minor.isSome then .text (fmt major ++ [46] ++ fmt minor) else .none)], Option.none)
  | .error e => ([("defects", .defs d0)], some e)
def numS (m : Option Nat) : Str := match m with | some k => S (toString k) | Option.none => S "None"
/-- `MIMEVersionHeader.parse(v, kwds)` for the same parts of v: the defects of the tree are added to those that are there; major, minor and version are None unless there is a minor number; with one, major is the major number, or None if its run was no number, and then the version is the text `None.` and the minor number. -/
def MvHeaderLaw (f : Cfg → Nat → Str → List Defect → Kw) : Prop := ∀ cfg n d0,
  (∀ v e, parseMimeVersion cfg n v = .error e → f cfg n v d0 = ([("defects", .defs d0)], some e)) ∧
  (∀ v t, parseMimeVersion cfg n v = .ok t → (f cfg n v d0).2 = Option.none ∧ (f cfg n v d0).1.take 3 = treeKw d0 t) ∧
  (∀ v k1 d1 s1 k2 s2 m1, Upto cfg n v k1 d1 s1 k2 s2 m1 → (headIs (· == 46) s2 = false ∨ ∃ t k3, s2 = 46 :: t ∧ Skip n t k3 []) →
    (f cfg n v d0).1.drop 3 = [("major", .num Option.none), ("minor", .num Option.none), ("version", .none)]) ∧
  (∀ v k1 d1 s1 k2 m1 t k3 d2 s3 k4 x m2, Upto cfg n v k1 d1 s1 k2 (46 :: t) m1 → Skip n t k3 (d2 ++ s3) → d2 ++ s3 ≠ [] → Run stopMin d2 s3 → Skip n s3 k4 x → Num cfg d2 m2 →
    (f cfg n v d0).1.drop 3 = match m2 with
      | some k => [("major", .num (m1.map .n)), ("minor", .num (some (.n k))), ("version", .text (numS m1 ++ [46] ++ numS m2))]
      | Option.none => [("major", .num Option.none), ("minor", .num Option.none), ("version", .none)]) ∧
  (∀ d1 d2, Ascii d1 → Ascii d2 → d1.length ≤ 640 → d2.length ≤ 640 → f cfg n (d1 ++ 46 :: d2) d0 =
    ([("defects", .defs d0), ("parse_tree", .tree (mvTok [VT d1 "digits", VT [46] "version-separator", VT d2 "digits"] [] [("major", .n (decVal d1)), ("minor", .n (decVal d2))])), ("decoded", .text (d1 ++ 46 :: d2)),
      ("major", .num (some (.n (decVal d1)))), ("minor", .num (some (.n (decVal d2)))), ("version", .text (S (toString (decVal d1)) ++ [46] ++ S (toString (decVal d2))))], Option.none))
theorem ascii_digit {d : Str} (h : Ascii d) : isdigitStr d = true := by
  have dg : ∀ c, 48 ≤ c → c ≤ 57 → isDigit c = true := fun c a b => by
    have : c = 48 ∨ c = 49 ∨ c = 50 ∨ c = 51 ∨ c = 52 ∨ c = 53 ∨ c = 54 ∨ c = 55 ∨ c = 56 ∨ c = 57 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  unfold isdigitStr
  have : d.all isDigit = true := List.all_eq_true.2 fun c hc => dg c (h.2 c hc).1 (h.2 c hc).2
  rw [this]; cases d; exact absurd rfl h.1; rfl
theorem ascii_lead {c : Nat} (a : 48 ≤ c) (b : c ≤ 57) : isCfwsLeader c = false ∧ (c == 46) = false := by
  have : c = 48 ∨ c = 49 ∨ c = 50 ∨ c = 51 ∨ c = 52 ∨ c = 53 ∨ c = 54 ∨ c = 55 ∨ c = 56 ∨ c = 57 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
theorem ascii_head {d x : Str} (h : Ascii d) : headIs isCfwsLeader (d ++ x) = false := by
  cases d with
  | nil => exact absurd rfl h.1
  | cons c t => exact (ascii_lead (h.2 c (.head _)).1 (h.2 c (.head _)).2).1
theorem mvHeaderLaw_proven : MvHeaderLaw mvParse := by
  intro cfg n d0
  refine ⟨fun v e h => by unfold mvParse; rw [h], fun v t h => by unfold mvParse; rw [h]; exact ⟨rfl, rfl⟩, fun v k1 d1 s1 k2 s2 m1 U h => ?_, fun v k1 d1 s1 k2 m1 t k3 d2 s3 k4 x m2 U h3 h4 h5 h6 h7 => ?_, fun d1 d2 a1 a2 l1 l2 => ?_⟩
  · obtain ⟨p, q, _⟩ := (mimeVersionLaw_proven cfg n).2.1 _ _ _ _ _ _ _ U
    rcases h with h | ⟨t, k3, e, h⟩
    · unfold mvParse; rw [p h]; cases m1 <;> rfl
    · unfold mvParse; rw [q t k3 e h]; cases m1 <;> rfl
  · obtain ⟨_, _, r⟩ := (mimeVersionLaw_proven cfg n).2.1 _ _ _ _ _ _ _ U
    unfold mvParse; rw [(r t k3 d2 s3 rfl h3 h4 h5).1 k4 x m2 h6 h7]; cases m1 <;> cases m2 <;> rfl
  · have R1 : Run stopMaj d1 (46 :: d2) := ⟨fun c hc => by have := ascii_lead (a1.2 c hc).1 (a1.2 c hc).2; unfold stopMaj; rw [this.1, this.2]; rfl, .inr rfl⟩
    have R2 : Run stopMin d2 [] := ⟨fun c hc => (ascii_lead (a2.2 c hc).1 (a2.2 c hc).2).1, .inl rfl⟩
    have U : Upto cfg n (d1 ++ 46 :: d2) [] d1 (46 :: d2) [] (46 :: d2) (some (decVal d1)) := ⟨by simp, noskip (ascii_head a1), R1, noskip rfl, .inr ⟨ascii_digit a1, _, pyInt_ascii _ a1 l1, rfl⟩⟩
    have hd2 : headIs isCfwsLeader (d2 ++ []) = false := ascii_head a2
    have := (((mimeVersionLaw_proven cfg n).2.1 _ _ _ _ _ _ _ U).2.2 d2 [] d2 [] rfl (by simpa using noskip hd2) (by simpa using a2.1) R2).1 [] [] (some (decVal d2)) (noskip rfl) (.inr ⟨ascii_digit a2, _, pyInt_ascii _ a2 l2, rfl⟩)
    have e : majDefects d1 (46 :: d2) = [] := by unfold majDefects badNum; rw [ascii_digit a1]; cases d1 <;> rfl
    unfold mvParse; rw [this, e]
    simp only [badNum, numTok, ascii_digit a1, ascii_digit a2, if_true]
    simp [treeKw, mvTok, VT, opt, numAttr, Tok.allDefects, allDefectsL, Tok.str, strs, Tok.getAttr, fmt, List.find?]
/-- `UnstructuredHeader.parse(v, kwds)`: the tree is what get_unstructured gives for v, decoded is its text, and the defects that are there stay as they are: those of the tree are not added. Without a word that decodes, decoded is v. If the decoder of encoded words raises only ValueError and KeyError, nothing is raised. -/
def UnstrHeaderLaw (f : Cfg → Nat → Str → List Defect → Kw) : Prop := ∀ cfg v n d0,
  (∀ t, getUnstructured cfg n v = .ok t → f cfg n v d0 = ([("defects", .defs d0), ("parse_tree", .tree t), ("decoded", .text t.str)], Option.none)) ∧
  (∀ e, getUnstructured cfg n v = .error e → f cfg n v d0 = ([("defects", .defs d0)], some e)) ∧
  (DecSafe cfg → v.length < n → (f cfg n v d0).2 = Option.none) ∧
  ((∀ s, cfg.dec s = .caught) → v.length < n → ∃ t, f cfg n v d0 = ([("defects", .defs d0), ("parse_tree", .tree t), ("decoded", .text v)], Option.none) ∧ t.value = .ok (collapse v))
theorem unstrHeaderLaw_proven : UnstrHeaderLaw unstrParse := by
  intro cfg v n d0
  have a : ∀ t, getUnstructured cfg n v = .ok t → unstrParse cfg n v d0 = ([("defects", .defs d0), ("parse_tree", .tree t), ("decoded", .text t.str)], Option.none) := fun t h => by unfold unstrParse; rw [h]
  refine ⟨a, fun e h => by unfold unstrParse; rw [h], fun h l => ?_, fun h l => ?_⟩
  · obtain ⟨t, ht⟩ := unstructuredSpec_proven.1 cfg v n h l
    rw [a t ht]
  · obtain ⟨t, ht⟩ := unstructuredSpec_proven.1 cfg v n (fun s c m e => by rw [h s] at e; cases e) l
    obtain ⟨p, q⟩ := unstructuredSpec_proven.2 cfg v n t h ht
    exact ⟨t, by rw [a t ht, p], q⟩
/-- `ContentTransferEncodingHeader.parse(v, kwds)`: the defects of the tree are added to those that are there, first its own and then those of its elements; decoded is the text of the elements. The tree has the token that get_token reads and one element for each word or character of the rest, each with a defect; without a token the elements are those of the whole v and the first defect names v. -/
def CteHeaderLaw (f : Cfg → Nat → Str → List Defect → Kw) : Prop := ∀ cfg n d0,
  f cfg n [] d0 = ([("defects", .defs (d0 ++ [missingValue (S "Missing content transfer encoding")])), ("parse_tree", .tree ((mkL .cte).addDefect (missingValue (S "Missing content transfer encoding")))), ("decoded", .text [])], Option.none) ∧
  (∀ v tok is nm, v ≠ [] → getToken n v = .ok (tok, imText is) → IMOk cfg (fun _ => false) is [] → imFuel is n → tokenName tok = .ok nm → ∃ ts, IMIs cfg is [] ts ∧
    f cfg n v d0 = ([("defects", .defs (d0 ++ (List.replicate is.length extraCte ++ (tok.allDefects ++ allDefectsL ts)))), ("parse_tree", .tree (.node .cte "content-transfer-encoding" (tok :: ts) (List.replicate is.length extraCte) [("cte", .s nm)])), ("decoded", .text (tok.str ++ strs ts))], Option.none)) ∧
  (∀ e is, imText is ≠ [] → getToken n (imText is) = .error e → e.isHpe = true → IMOk cfg (fun _ => false) is [] → imFuel is n → ∃ ts, IMIs cfg is [] ts ∧
    let ds := invalidHeader (S "Expected content transfer encoding but found " ++ unicodeRepr (imText is)) :: List.replicate is.length extraCte
    f cfg n (imText is) d0 = ([("defects", .defs (d0 ++ (ds ++ allDefectsL ts))), ("parse_tree", .tree (.node .cte "content-transfer-encoding" ts ds [])), ("decoded", .text (strs ts))], Option.none)) ∧
  (∀ v e, v ≠ [] → getToken n v = .error e → e.isHpe = false → f cfg n v d0 = ([("defects", .defs d0)], some e)) ∧
  -- every text: the tree or the exception of parse_content_transfer_encoding_header
  (∀ v e, parseCteHeader cfg n v = .error e → f cfg n v d0 = ([("defects", .defs d0)], some e)) ∧
  (∀ v t, parseCteHeader cfg n v = .ok t → f cfg n v d0 = (treeKw d0 t, Option.none) ∧
    -- and that tree has one defect for each element behind the token
    (∀ tok r nm, v ≠ [] → getToken n v = .ok (tok, r) → tokenName tok = .ok nm → ∃ ts, t = .node .cte "content-transfer-encoding" (tok :: ts) (List.replicate ts.length extraCte) [("cte", .s nm)]) ∧
    (∀ e, v ≠ [] → getToken n v = .error e → ∃ ts, t = .node .cte "content-transfer-encoding" ts (invalidHeader (S "Expected content transfer encoding but found " ++ unicodeRepr v) :: List.replicate ts.length extraCte) []))
theorem cteLoop_shape (cfg : Cfg) (c : LC) (ty : String) (a : List (String × AV)) : ∀ (n : Nat) (v : Str) (K : List Tok) (ds : List Defect) (t : Tok), cteLoop cfg n v (.node c ty K ds a) = .ok t →
    ∃ ts, t = .node c ty (K ++ ts) (ds ++ List.replicate ts.length extraCte) a
  | 0, _, _, _, _, h => by cases h
  | n + 1, [], K, ds, t, h => ⟨[], by cases h; simp⟩
  | n + 1, x :: r, K, ds, t, h => by
    have key : ∀ (k : Tok) (w : Str), cteLoop cfg n w (.node c ty (K ++ [k]) (ds ++ [extraCte]) a) = .ok t → ∃ ts, t = .node c ty (K ++ ts) (ds ++ List.replicate ts.length extraCte) a := fun k w h => by
      obtain ⟨ts, e⟩ := cteLoop_shape cfg c ty a n w _ _ t h
      exact ⟨k :: ts, by rw [e]; simp [List.replicate_succ]⟩
    unfold cteLoop at h
    dsimp only at h
    split at h
    · exact key _ _ h
    · cases hp : getPhrase cfg n (x :: r) with
      | error e => rw [hp] at h; cases h
      | ok y => rw [hp] at h; exact key _ _ h
theorem cteHeaderLaw_proven : CteHeaderLaw cteParse := by
  intro cfg n d0
  obtain ⟨c1, c2, c3, c4, _⟩ := cteSpec_proven
  refine ⟨?_, fun v tok is nm hv h1 h2 h3 h4 => ?_, fun e is h1 h2 h3 h4 h5 => ?_, fun v e h1 h2 h3 => ?_, fun v e h => by unfold cteParse; rw [h],
    fun v t h => ⟨by unfold cteParse; rw [h], fun tok r nm hv h1 h2 => ?_, fun e hv h1 => ?_⟩⟩
  · unfold cteParse; rw [c1]; rfl
  · obtain ⟨ts, a, b⟩ := c2 cfg n v tok is hv h1 h2 h3
    rw [h4] at a
    refine ⟨ts, b, ?_⟩
    unfold cteParse; rw [a]; simp only [bind, Except.bind, pure, Except.pure]; rfl
  · obtain ⟨ts, a, b⟩ := c3 cfg n e is h1 h2 h3 h4 h5
    refine ⟨ts, b, ?_⟩
    unfold cteParse; rw [a]; rfl
  · unfold cteParse; rw [c4 cfg n v e h1 h2 h3]
  · have hv' : v.isEmpty = false := by cases v <;> simp_all
    unfold parseCteHeader at h
    simp only [hv', Bool.false_eq_true, if_false, h1, h2, bind, Except.bind, pure, Except.pure] at h
    obtain ⟨ts, e⟩ := cteLoop_shape cfg .cte "content-transfer-encoding" _ n r [tok] [] t h
    exact ⟨ts, by simpa using e⟩
  · have hv' : v.isEmpty = false := by cases v <;> simp_all
    unfold parseCteHeader at h
    cases he : e.isHpe with
    | false => simp only [hv', Bool.false_eq_true, if_false, h1, he, bind, Except.bind, pure, Except.pure, Bool.not_false, if_true, throw, throwThe, MonadExceptOf.throw] at h; cases h
    | true =>
      simp only [hv', Bool.false_eq_true, if_false, h1, he, bind, Except.bind, pure, Except.pure, Bool.not_true] at h
      obtain ⟨ts, e⟩ := cteLoop_shape cfg .cte "content-transfer-encoding" _ n v [] _ t h
      exact ⟨ts, by simpa using e⟩

/-! ### Wrong functions for the `parse` methods -/
def kvView : KV → List Defect × Str
  | .defs l => (l, []) | .tree _ => ([], []) | .text s => ([], s) | .num m => ([], fmt m) | .pairs d => ([], d.flatMap fun x => x.1 ++ [61] ++ x.2 ++ [59]) | .none => ([], [0])
def kwView (k : Kw) : List (String × List Defect × Str) × Option EExc := (k.1.map fun x => (x.1, kvView x.2), k.2)
theorem dig1 : Ascii [49] := ⟨by decide, by decide⟩
/-- The major number stands although there is no minor one -/
theorem mvh_wrong1 : ¬ MvHeaderLaw (fun cfg n v d0 => match parseMimeVersion cfg n v with
    | .ok t => (treeKw d0 t ++ [("major", .num (t.getAttr "major")), ("minor", .num (t.getAttr "minor")), ("version", if (t.getAttr "minor").isSome then .text (fmt (t.getAttr "major") ++ [46] ++ fmt (t.getAttr "minor")) else .none)], Option.none)
    | .error e => ([("defects", .defs d0)], some e)) := by
  intro h
  have := (h cfgCaught 9 []).2.2.1 [49] [] [49] [] [] [] (some 1) ⟨by decide, noskip (by decide), by decide +kernel, noskip rfl, .inr ⟨by decide +kernel, 1, by rfl, rfl⟩⟩ (.inl rfl)
  exact absurd (congrArg (fun l => (kwView (l, Option.none)).1) this) (by decide +kernel)
/-- A version needs both numbers -/
theorem mvh_wrong2 : ¬ MvHeaderLaw (fun cfg n v d0 => let k := mvParse cfg n v d0; (k.1.map fun x => if (x.1 == "version" && (match parseMimeVersion cfg n v with | .ok t => (t.getAttr "major").isNone | _ => false)) = true then (x.1, .none) else x, k.2)) := by
  intro h
  have := (h cfgCaught 9 []).2.2.2.1 (S "x.5") [] [120] (S ".5") [] none [53] [] [53] [] [] [] (some 5) ⟨by decide, noskip (by decide), by decide +kernel, noskip rfl, .inl ⟨by decide +kernel, rfl⟩⟩ (noskip (by decide)) (by decide) (by decide +kernel) (noskip rfl) (.inr ⟨by decide +kernel, 5, by rfl, rfl⟩)
  exact absurd (congrArg (fun l => (kwView (l, Option.none)).1) this) (by decide +kernel)
/-- The version is the text as it was written -/
theorem mvh_wrong3 : ¬ MvHeaderLaw (fun cfg n v d0 => let k := mvParse cfg n v d0; (k.1.map fun x => if x.1 = "version" then (x.1, .text v) else x, k.2)) := by
  intro h
  exact absurd (congrArg kwView ((h cfgCaught 9 []).2.2.2.2 [48, 49] [49] ⟨by decide, by decide⟩ dig1 (by decide) (by decide))) (by decide +kernel)
/-- The defects that were there are lost -/
theorem mvh_wrong4 : ¬ MvHeaderLaw (fun cfg n v _ => mvParse cfg n v []) := by
  intro h
  exact absurd (congrArg kwView ((h cfgCaught 9 [excess]).2.2.2.2 [49] [49] dig1 dig1 (by decide) (by decide))) (by decide +kernel)
def defsOf (k : Kw) : List Defect := match k.1 with | (_, .defs l) :: _ => l | _ => []
def textOf (k : Kw) : Str := match k.1 with | [_, _, (_, .text s)] => s | _ => []
theorem caught_all : ∀ s, cfgCaught.dec s = .caught := fun _ => rfl
/-- The defects of the tree are added, as the other headers do it -/
theorem uh_wrong1 : ¬ UnstrHeaderLaw (fun cfg n v d0 => match getUnstructured cfg n v with | .ok t => (treeKw d0 t, Option.none) | .error e => ([("defects", .defs d0)], some e)) := by
  intro h
  obtain ⟨t, e, _⟩ := (h cfgCaught [7] 9 []).2.2.2 caught_all (by decide)
  have e := congrArg defsOf e
  exact absurd (e.trans (rfl : _ = ([] : List Defect))) (by decide +kernel)
/-- decoded is the value of the tree, with single blanks -/
theorem uh_wrong2 : ¬ UnstrHeaderLaw (fun cfg n v d0 => match getUnstructured cfg n v with | .ok t => ([("defects", .defs d0), ("parse_tree", .tree t), ("decoded", .text (t.value.toOption.getD []))], Option.none) | .error e => ([("defects", .defs d0)], some e)) := by
  intro h
  obtain ⟨t, e, _⟩ := (h cfgCaught (S "a  b") 9 []).2.2.2 caught_all (by decide)
  have e := congrArg textOf e
  exact absurd (e.trans (rfl : _ = S "a  b")) (by decide +kernel)
/-- decoded has no blanks at its ends -/
theorem uh_wrong3 : ¬ UnstrHeaderLaw (fun cfg n v d0 => let k := unstrParse cfg n v d0; (k.1.map fun x => match x.2 with | .text s => (x.1, .text (strip s)) | _ => x, k.2)) := by
  intro h
  obtain ⟨t, e, _⟩ := (h cfgCaught (S " a ") 9 []).2.2.2 caught_all (by decide)
  have e := congrArg textOf e
  exact absurd (e.trans (rfl : _ = S " a ")) (by decide +kernel)
/-- The defects that were there are lost -/
theorem ch_wrong1 : ¬ CteHeaderLaw (fun cfg n v _ => cteParse cfg n v []) := by
  intro h; exact absurd (congrArg kwView (h cfgCaught 9 [excess]).1) (by decide +kernel)
/-- An empty value is 7bit without a defect -/
theorem ch_wrong2 : ¬ CteHeaderLaw (fun cfg n v d0 => if v = [] then (treeKw d0 (mkL .cte), Option.none) else cteParse cfg n v d0) := by
  intro h; exact absurd (congrArg kwView (h cfgCaught 9 []).1) (by decide +kernel)
/-- decoded is in lower case, as cte is -/
theorem ch_wrong3 : ¬ CteHeaderLaw (fun cfg n v d0 => let k := cteParse cfg n v d0; (k.1.map fun x => match x.2 with | .text s => (x.1, .text (lower s)) | _ => x, k.2)) := by
  intro h
  obtain ⟨ts, a, b⟩ := (h cfgCaught 9 []).2.1 (S "Bit") (.node .token "token" [.term .val (S "Bit") "ttext" []] [] []) [] (S "bit") (by decide) (by rfl) trivial ⟨by decide, by simp⟩ (by rfl)
  cases a
  exact absurd (congrArg kwView b) (by decide +kernel)
/-- A value without a token is refused -/
theorem ch_wrong4 : ¬ CteHeaderLaw (fun cfg n v d0 => match getToken n v with | .error e => if v = [] then cteParse cfg n v d0 else ([("defects", .defs d0)], some e) | _ => cteParse cfg n v d0) := by
  intro h
  obtain ⟨ts, a, b⟩ := (h cfgCaught 9 []).2.2.1 (.hpe (S "expected token but found ';'")) [.sp 59] (by decide) (by rfl) rfl ⟨by decide, rfl, trivial⟩ ⟨by decide, by simp⟩
  obtain ⟨ts', rfl, a⟩ := a
  cases a
  exact absurd (congrArg kwView b) (by decide +kernel)
/-- A quoted string behind the token: the earlier defects are lost (the function of the note) -/
theorem ch_wrong5 : ¬ CteHeaderLaw (fun cfg n v d0 => if 34 ∈ v then cteParse cfg n v [] else cteParse cfg n v d0) := by
  intro h
  obtain ⟨t, ht⟩ : ∃ t, parseCteHeader cfgCaught 30 (S "a \"x\"") = .ok t := ⟨_, by rfl⟩
  have := congrArg (fun k => (defsOf k).length) ((h cfgCaught 30 [excess]).2.2.2.2.2 _ t ht).1
  dsimp only at this
  rw [if_pos (by decide)] at this
  unfold cteParse at this
  rw [ht] at this
  simp only [treeKw, defsOf, List.length_append, List.length_cons, List.length_nil] at this
  omega
/-- The same text raises (the function of the note) -/
theorem ch_wrong6 : ¬ CteHeaderLaw (fun cfg n v d0 => if 34 ∈ v then ([("defects", .defs d0)], some listIndexError) else cteParse cfg n v d0) := by
  intro h
  obtain ⟨t, ht⟩ : ∃ t, parseCteHeader cfgCaught 30 (S "a \"x\"") = .ok t := ⟨_, by rfl⟩
  have := congrArg Prod.snd ((h cfgCaught 30 []).2.2.2.2.2 _ t ht).1
  dsimp only at this
  rw [if_pos (by decide)] at this
  cases this

def MimeVersionLawHere : Prop := MimeVersionLaw parseMimeVersion
def MvHeaderLawHere : Prop := MvHeaderLaw mvParse
def UnstrHeaderLawHere : Prop := UnstrHeaderLaw unstrParse
def CteHeaderLawHere : Prop := CteHeaderLaw cteParse
theorem mimeVersionLawHere : MimeVersionLawHere := mimeVersionLaw_proven
theorem mvHeaderLawHere : MvHeaderLawHere := mvHeaderLaw_proven
theorem unstrHeaderLawHere : UnstrHeaderLawHere := unstrHeaderLaw_proven
theorem cteHeaderLawHere : CteHeaderLawHere := cteHeaderLaw_proven
end PyLean.TextLibs.Email
