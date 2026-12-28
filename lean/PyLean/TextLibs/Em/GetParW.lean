import PyLean.TextLibs.Em.GetPar

/-! The common forms of a parameter as texts, and wrong functions for get_parameter -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Email.Gp

open PyLean.UnicodeObj PyLean.TextLibs.Email

/-- the end, or a semicolon -/
def End (r : Str) : Prop := r = [] ∨ ∃ w, r = 59 :: w
/-- a run of characters that an extended value may have -/
def ERun (m : Str) : Prop := m ≠ [] ∧ ∀ c ∈ m, isExtAttributeEnd c = false
def nameT (m : Str) : Tok := attr1 (attrT m)
def valT (x : Str) : Tok := val (attr1 (extT x))
def secT (ds : Str) : Tok := .node .section "section" [VT [42] "section-marker", VT ds "digits"] (if ds.head? = some 48 ∧ ds.length ≠ 1 then [zeroDefect] else []) [("number", .n (decVal ds))]
def optT (s : Str) (t : Tok) : List Tok := if s = [] then [] else [t]
def optA (k : String) (s : Str) : Attrs := if s = [] then [] else [(k, .s s)]
/-- charset ' language ', each may be empty -/
def csText (cs lg : Str) : Str := cs ++ 39 :: (lg ++ [39])
def csToks (cs lg : Str) : List Tok := optT cs (attr1 (extT cs)) ++ QT :: (optT lg (attrT lg) ++ [QT])
def csAttrs (cs lg : Str) : Attrs := optA "charset" cs ++ optA "lang" lg
def Opt (s : Str) : Prop := s = [] ∨ Run s
def SECT : String × AV := ("sectioned", .b true)
def EXTD : String × AV := ("extended", .b true)
/-- The forms of RFC 2045 and RFC 2231, with r the end or a semicolon and what follows -/
def FormLaw (f : GetN) : Prop := ∀ cfg n m x r, Run m → ERun x → End r →
  f cfg n (m ++ 61 :: (x ++ r)) = .ok (par [nameT m, EQ, valT x] [] [], r) ∧
  (∀ y q w, headIs (· == 34) y = true → getQuotedString cfg n y = .ok (q, w) → headIs isAp w = false → f cfg n (m ++ 61 :: y) = .ok (par [nameT m, EQ, val q] [] [], w)) ∧
  (∀ cs lg, Opt cs → Opt lg → f cfg n (m ++ 42 :: 61 :: (csText cs lg ++ (x ++ r))) = .ok (par (nameT m :: STAR :: EQ :: csToks cs lg ++ [valT x]) [] (EXTD :: csAttrs cs lg), r)) ∧
  (∀ ds, Ascii ds → ds.length ≤ 640 → f cfg n (m ++ 42 :: (ds ++ 61 :: (x ++ r))) = .ok (par [nameT m, secT ds, EQ, valT x] [] [SECT], r)) ∧
  (∀ ds, Ascii ds → ds.length ≤ 640 → decVal ds ≠ 0 → f cfg n (m ++ 42 :: (ds ++ 42 :: 61 :: (x ++ r))) = .ok (par [nameT m, secT ds, STAR, EQ, valT x] [] [SECT, EXTD], r)) ∧
  (∀ ds cs lg, Ascii ds → ds.length ≤ 640 → decVal ds = 0 → Opt cs → Opt lg →
    f cfg n (m ++ 42 :: (ds ++ 42 :: 61 :: (csText cs lg ++ (x ++ r)))) = .ok (par (nameT m :: secT ds :: STAR :: EQ :: csToks cs lg ++ [valT x]) [] (SECT :: EXTD :: csAttrs cs lg), r)) ∧
  (f cfg n (m ++ r) = .ok (par [nameT m] [noValue (nameT m)] [], r))

theorem run_ext {m : Str} (h : Run m) : ERun m := ⟨h.1, fun c hc => by simp [isExtAttributeEnd, h.2 c hc]⟩
theorem end_ext {r : Str} (h : End r) : (r = [] ∨ headIs isExtAttributeEnd r = true) ∧ headIs isCfwsLeader r = false ∧ headIs isAp r = false ∧ (r = [] ∨ headIs (· == 59) r = true) ∧ (r = [] ∨ headIs isAttributeEnd r = true) := by
  rcases h with rfl | ⟨w, rfl⟩
  · exact ⟨.inl rfl, rfl, rfl, .inl rfl, .inl rfl⟩
  · exact ⟨.inr (show isExtAttributeEnd 59 = true by decide), show isCfwsLeader 59 = false by decide, rfl, .inr rfl, .inr (show isAttributeEnd 59 = true by decide)⟩
theorem name_get (n : Nat) {m r : Str} (h : Run m) (h1 : r = [] ∨ headIs isAttributeEnd r = true) (h2 : headIs isCfwsLeader r = false) : getAttribute n (m ++ r) = .ok (nameT m, r) := by
  have l := leader_ends leader_attributeEnd (x := r) h.1 h.2
  unfold getAttribute; simp only [optCfws, l.1, l.2, attr_run h h1, h2, Bool.false_eq_true, if_false, bind, Except.bind, pure, Except.pure]; rfl
theorem run_no {m : Str} (h : ERun m) (r : Str) (c : Nat) (hc : isExtAttributeEnd c = true) : headIs (· == c) (m ++ r) = false := by
  obtain ⟨a, b⟩ := h
  cases m with
  | nil => exact absurd rfl a
  | cons d m => have := b d (.head _); simp only [List.cons_append, headIs, beq_eq_false_iff_ne]; rintro rfl; rw [this] at hc; cases hc
theorem val_get (cfg : Cfg) (n : Nat) {x r : Str} (h : ERun x) (h1 : r = [] ∨ headIs isExtAttributeEnd r = true) (h2 : headIs isCfwsLeader r = false) : getValue cfg n (x ++ r) = .ok (valT x, r) := by
  have l := leader_ends leader_extAttributeEnd (x := r) h.1 h.2
  have e : (x ++ r).isEmpty = false := by have := h.1; cases x; exact absurd rfl this; rfl
  unfold getValue getExtendedAttribute; simp only [optCfws, l.1, l.2, ext_run h h1, h2, e, run_no h r 34 (by decide), Bool.false_eq_true, if_false, bind, Except.bind, pure, Except.pure]; rfl
theorem lang_text {lg : Str} (h : Opt lg) (r : Str) : Lang (39 :: (lg ++ 39 :: r)) (.ok (QT :: (optT lg (attrT lg) ++ [QT]), if lg = [] then none else some lg, r)) := by
  rcases h with rfl | h
  · exact .no r
  · have := Lang.yes lg r h; simpa [optT, h.1] using this
theorem langA_eq (lg : Str) : langA (if lg = [] then none else some lg) = optA "lang" lg := by unfold optA; split <;> rfl
theorem ini_text (cfg : Cfg) (n : Nat) {cs lg : Str} (h : Opt cs) (h2 : Opt lg) (r : Str) : Ini cfg n (csText cs lg ++ r) (.ok (csToks cs lg, csAttrs cs lg, r)) := by
  have l := lang_text h2 r
  have e : csText cs lg ++ r = cs ++ 39 :: (lg ++ 39 :: r) := by simp [csText]
  rw [e]
  rcases h with rfl | h
  · have := Ini.noCs (cfg := cfg) (n := n) _ _ rfl l; simpa [Except.map, csToks, csAttrs, optT, optA, langA_eq] using this
  · have := Ini.cs (cfg := cfg) (n := n) (cs ++ 39 :: (lg ++ 39 :: r)) (attr1 (extT cs)) _ cs _ (run_no (run_ext h) _ 39 (by decide)) (val_get cfg n (run_ext h) (.inr (show isExtAttributeEnd 39 = true by decide)) (show isCfwsLeader 39 = false by decide)) (by simp)
      (by rfl) l
    simpa [Except.map, csToks, csAttrs, optT, optA, langA_eq, h.1] using this
theorem sec_get (cfg : Cfg) {ds r : Str} (h : Ascii ds) (h2 : ds.length ≤ 640) (h3 : headIs isDigit r = false) : getSection cfg (42 :: (ds ++ r)) = .ok (secT ds, r) :=
  ((sectionLaw_proven cfg).2.2 ds r h.1 (fun c hc => by
    have := h.2 c hc
    have : ∀ c, 48 ≤ c → c ≤ 57 → isDigit c = true := by
      intro c a b
      have : c = 48 ∨ c = 49 ∨ c = 50 ∨ c = 51 ∨ c = 52 ∨ c = 53 ∨ c = 54 ∨ c = 55 ∨ c = 56 ∨ c = 57 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    exact this c (h.2 c hc).1 (h.2 c hc).2) h3).2 _ (.inr ⟨h, h2, rfl⟩)
theorem forms_of {f : GetN} (H : ParLaw f) : FormLaw f := by
  intro cfg n m x r hm hx hr
  obtain ⟨r1, r2, r3, r4, r5⟩ := end_ext hr
  have q := fun {v R} h => (H cfg n v).2 R h
  have vx := val_get cfg n hx r1 r2
  have na : ∀ c w, isAttributeEnd c = true → isCfwsLeader c = false → getAttribute n (m ++ c :: w) = .ok (nameT m, c :: w) := fun c w a b => name_get n hm (.inr a) b
  have e61 : isAttributeEnd 61 = true ∧ isCfwsLeader 61 = false := by decide
  have e42 : isAttributeEnd 42 = true ∧ isCfwsLeader 42 = false := by decide
  have xl : headIs isCfwsLeader (x ++ r) = false := (leader_ends leader_extAttributeEnd hx.1 hx.2).1
  have x34 := run_no hx r 34 (by decide)
  have x39 := run_no hx r 39 (by decide)
  have csl : ∀ {cs lg : Str} (s : Str), Opt cs → headIs isCfwsLeader (csText cs lg ++ s) = false ∧ headIs (· == 34) (csText cs lg ++ s) = false := by
    intro cs lg s h
    rcases h with rfl | h
    · exact ⟨show isCfwsLeader 39 = false by decide, rfl⟩
    · rw [csText, List.append_assoc]; exact ⟨(leader_ends leader_attributeEnd h.1 h.2).1, run_no (run_ext h) _ 34 (by decide)⟩
  have d61 : headIs isDigit (61 :: (x ++ r)) = false := show isDigit 61 = false by decide +kernel
  have d42 : ∀ w, headIs isDigit (42 :: w) = false := fun w => show isDigit 42 = false by decide +kernel
  have star : ∀ w, ∃ e, getSection cfg (42 :: 61 :: w) = .error e ∧ e.isHpe = true := fun w => ⟨_, (sectionLaw_proven cfg).2.1 (61 :: w) (show isDigit 61 = false by decide +kernel), rfl⟩
  have num : ∀ ds, (secT ds).getAttr "number" = some (.n (decVal ds)) := fun _ => rfl
  refine ⟨?_, fun y t w hy hq hw => ?_, fun cs lg h1 h2 => ?_, fun ds h1 h2 => ?_, fun ds h1 h2 h3 => ?_, fun ds cs lg h1 h2 h3 h4 h5 => ?_, ?_⟩
  · exact q (.value _ _ _ _ _ _ _ _ _ _ (na _ _ e61.1 e61.2) (by simp) rfl (.none _ rfl) (.no xl) (.plain _ _ _ rfl x39 vx r3))
  · obtain ⟨u, rfl⟩ : ∃ u, y = 34 :: u := by
      cases y with
      | nil => cases hy
      | cons c w => have : c = 34 := by simpa [headIs] using hy
                    exact ⟨w, by rw [this]⟩
    have g : getValue cfg n (34 :: u) = .ok (val t, w) := by
      unfold getValue; simp only [List.isEmpty_cons, show headIs isCfwsLeader (34 :: u) = false from (show isCfwsLeader 34 = false by decide), show headIs (· == 34) (34 :: u) = true from rfl, hq, if_true, Bool.false_eq_true, if_false, bind, Except.bind, pure, Except.pure]; rfl
    exact q (.value _ _ _ _ _ _ _ _ _ _ (na _ _ e61.1 e61.2) (by simp) rfl (.none _ rfl) (.no (show headIs isCfwsLeader (34 :: u) = false from (show isCfwsLeader 34 = false by decide))) (.plain _ _ _ rfl rfl g hw))
  · obtain ⟨e, s1, s2⟩ := star (csText cs lg ++ (x ++ r))
    have V : Value cfg n 0 true (csText cs lg ++ (x ++ r)) (.ok (csToks cs lg ++ [valT x], if (true && 0 == 0) = true then [] else [apparent], csAttrs cs lg, r)) := by
      unfold Value; rw [if_neg (by rw [(csl _ h1).2]; simp)]; exact .ext _ _ _ _ _ _ (.inl rfl) (ini_text cfg n h1 h2 _) vx
    exact q (.value _ _ _ _ _ _ _ _ _ _ (na _ _ e42.1 e42.2) (by simp) rfl (.star _ e s1 s2) (.no (csl _ h1).1) V)
  · have V : Value cfg n (decVal ds) false (x ++ r) (.ok ([valT x], [], [], r)) := by unfold Value; rw [if_neg (by simp)]; exact .plain _ _ _ rfl x39 vx r3
    exact q (.value _ _ _ _ _ _ _ _ _ _ (na _ _ e42.1 e42.2) (by simp) rfl (.sec _ _ _ _ rfl (sec_get cfg h1 h2 d61) (num ds) (by simp) rfl) (.no xl) V)
  · have V : Value cfg n (decVal ds) true (x ++ r) (.ok ([valT x], [], [], r)) := by unfold Value; rw [if_neg (by rw [x34]; simp)]; exact .plain _ _ _ (by simpa using h3) x39 vx r3
    exact q (.value _ _ _ _ _ _ _ _ _ _ (na _ _ e42.1 e42.2) (by simp) rfl (.secStar _ _ _ _ rfl (sec_get cfg h1 h2 (d42 _)) (num ds)) (.no xl) V)
  · have V : Value cfg n (decVal ds) true (csText cs lg ++ (x ++ r)) (.ok (csToks cs lg ++ [valT x], if (true && decVal ds == 0) = true then [] else [apparent], csAttrs cs lg, r)) := by
      unfold Value; rw [if_neg (by rw [(csl _ h4).2]; simp)]; exact .ext _ _ _ _ _ _ (.inl (by simp [h3])) (ini_text cfg n h4 h5 _) vx
    have := q (.value _ _ _ _ _ _ _ _ _ _ (na _ _ e42.1 e42.2) (by simp) rfl (.secStar _ _ _ _ rfl (sec_get cfg h1 h2 (d42 _)) (num ds)) (.no (csl _ h4).1) V)
    simpa [Except.map, h3, SECT, EXTD] using this
  · exact q (.noVal _ _ (name_get n hm r5 r2) r4)

/-! ### Wrong functions -/
theorem parLaw_eq {f : GetN} (H : ParLaw f) (cfg n v) : f cfg n v = getParameter cfg n v := by
  obtain ⟨R, h⟩ := (H cfg n v).1; rw [(H cfg n v).2 R h, (parLaw_proven cfg n v).2 R h]
set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 200000 in
instance : DecidableEq ((Option EExc × Str × List (Str × List Defect) × List Defect) × Bool × List Str × Option Str) := inferInstance
def look (r : EPy (Tok × Str)) : (Option EExc × Str × List (Str × List Defect) × List Defect) × Bool × List Str × Option Str :=
  (view r, match r with
    | .ok (t, _) => ((t.getAttr "extended").isSome, t.kids.map (fun k => strs k.kids), (match t.getAttr "charset" with | some (.s c) => some c | _ => none))
    | .error _ => (false, [], none))
theorem gpRefute {f : GetN} (v : String) (h : look (f cfgCaught 60 (S v)) ≠ look (getParameter cfgCaught 60 (S v))) : ¬ ParLaw f := fun H => h (by rw [parLaw_eq H])
def onPar (g : List Tok → List Defect → Attrs → Tok) : EPy (Tok × Str) → EPy (Tok × Str)
  | .ok (.node _ _ K D A, r) => .ok (g K D A, r)
  | x => x
/-- no defect for any value -/
theorem gp_wrong1 : ¬ ParLaw (fun cfg n v => onPar (fun K _ A => par K [] A) (getParameter cfg n v)) := gpRefute "a" (by decide +kernel)
/-- the charset is read and forgotten -/
theorem gp_wrong2 : ¬ ParLaw (fun cfg n v => onPar (fun K D A => par K D (A.filter fun a => a.1 != "charset")) (getParameter cfg n v)) := gpRefute "a*=utf-8''b" (by decide +kernel)
/-- `a*` is refused with a HeaderParseError -/
theorem gp_wrong3 : ¬ ParLaw (fun cfg n v => match getParameter cfg n v with | .error e => .error (if e.isHpe then e else .hpe (S "Incomplete parameter")) | x => x) := gpRefute "a*" (by decide +kernel)
/-- a quoted extended value has no charset: only the defect is noted -/
theorem gp_wrong4 : ¬ ParLaw (fun cfg n v => onPar (fun K D A => par K (if A.any (·.1 == "extended") && v.contains 34 then [nonEnc] else D) A) (getParameter cfg n v)) := gpRefute "a*=\"utf-8''b\"" (by decide +kernel)
/-- a later section without quote marks is searched for a charset as the first is -/
theorem gp_wrong5 : ¬ ParLaw (fun cfg n v => onPar (fun K D A => par K (if A.any (·.1 == "extended") && !(A.any (·.1 == "charset")) then D ++ [missing] else D) A) (getParameter cfg n v)) := gpRefute "a*1*=b" (by decide +kernel)
/-- the text behind the quoted string is lost -/
theorem gp_wrong6 : ¬ ParLaw (fun cfg n v => match getParameter cfg n v with | .ok (t, r) => .ok (t, if v.contains 34 && v.contains 42 then [] else r) | x => x) := gpRefute "a*=\"''b\";c" (by decide +kernel)

def ParLawHere : Prop := ParLaw getParameter ∧ FormLaw getParameter
theorem parLawHere : ParLawHere := ⟨parLaw_proven, forms_of parLaw_proven⟩
end PyLean.TextLibs.Email.Gp
