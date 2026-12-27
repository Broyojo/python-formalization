import PyLean.TextLibs.Hp.ParserSpec

/-! The bodies of Lib/html/parser.py are the only functions with the outcomes of ParserSpec.lean. -/

namespace PyLean.TextLibs.Hp

open PyLean PyLean.CoreLibs.Cli

/-! ### Attribute values -/

theorem replaceAttr_eq (ref : T) : replaceAttrCharref ref = attrRef ref := by
  have hn : ∀ (A B : Prop) [Decidable A] [Decidable B] (x y : Py T), (if A then x else if B then x else y) = if A ∨ B then x else y := by
    intro A B _ _ x y; by_cases hA : A <;> by_cases hB : B <;> simp [hA, hB]
  exact hn _ _ _ _

theorem subRx_fuel (p : Rx) (f : T → Py T) : ∀ (n m : Nat) (s : T), s.length < n → s.length < m → subRx p f n s = subRx p f m s
  | 0, _, _, h, _ => by omega
  | _, 0, _, _, h => by omega
  | n + 1, m + 1, [], _, _ => rfl
  | n + 1, m + 1, c :: r, h, h' => by
    simp only [List.length_cons] at h h'
    have e1 : ∀ k, 1 ≤ k → subRx p f n ((c :: r).drop k) = subRx p f m ((c :: r).drop k) := fun k hk =>
      subRx_fuel p f n m _ (by simp only [List.length_drop, List.length_cons]; omega) (by simp only [List.length_drop, List.length_cons]; omega)
    have e2 := subRx_fuel p f n m r (by omega) (by omega)
    simp only [subRx]
    cases rmatch p (c :: r) 0 with
    | none => simp only [e2]
    | some x => simp only [e1 (max x.stop 1) (by omega)]

theorem sub_steps (p : Rx) (f : T → Py T) : SubSteps p f fun s => subRx p f (s.length + 1) s := by
  refine ⟨rfl, fun c r => ?_⟩
  have h1 : ∀ k, 1 ≤ k → subRx p f (r.length + 1) ((c :: r).drop k) = subRx p f (((c :: r).drop k).length + 1) ((c :: r).drop k) := fun k hk =>
    subRx_fuel p f _ _ _ (by simp only [List.length_drop, List.length_cons]; omega) (by omega)
  show subRx p f (r.length + 1 + 1) (c :: r) = _
  rw [subRx]
  cases rmatch p (c :: r) 0 with
  | none => simp only []; cases subRx p f (r.length + 1) r <;> rfl
  | some x =>
    simp only [h1 (max x.stop 1) (by omega)]
    cases f ((c :: r).take x.stop) with
    | error e => rfl
    | ok a => simp only [Except.bind, bind]; cases subRx p f _ ((c :: r).drop (max x.stop 1)) <;> rfl

theorem sub_unique (p : Rx) (f g h : T → Py T) (hg : SubSteps p f g) (hh : SubSteps p f h) : ∀ (n : Nat) (s : T), s.length < n → g s = h s
  | 0, _, hn => by omega
  | n + 1, [], _ => by rw [hg.1, hh.1]
  | n + 1, c :: r, hn => by
    simp only [List.length_cons] at hn
    rw [hg.2, hh.2]
    cases rmatch p (c :: r) 0 with
    | none => simp only []; rw [sub_unique p f g h hg hh n r (by omega)]
    | some x => simp only []; rw [sub_unique p f g h hg hh n _ (by simp only [List.length_drop, List.length_cons]; omega)]

/-- `_unescape_attrvalue`: left to right, each reference is replaced and every other character kept; no other function does this. -/
theorem unescapeAttr_only : SubSteps attrCharrefRx attrRef unescapeAttrvalue ∧ ∀ g, SubSteps attrCharrefRx attrRef g → g = unescapeAttrvalue := by
  have e : replaceAttrCharref = attrRef := funext replaceAttr_eq
  have h : SubSteps attrCharrefRx attrRef unescapeAttrvalue := by
    have := sub_steps attrCharrefRx attrRef
    unfold unescapeAttrvalue; rw [e]; exact this
  exact ⟨h, fun g hg => funext fun s => sub_unique _ _ _ _ hg h _ s (Nat.lt_succ_self _)⟩

theorem attrValue_eq (m : Mt) : attrVal m = attrValue (m.group 2) (m.group 3) := by
  unfold attrVal attrValue
  cases m.group 2 with
  | none => rfl
  | some r => cases r with
    | nil => rfl
    | cons c r =>
      simp only [Option.getD_some, reduceCtorEq, if_false]
      cases unquote ((m.group 3).getD []) with
      | nil => rfl
      | cons d v => simp only []; cases unescapeAttrvalue (d :: v) <;> rfl

theorem attrRun_det {raw : T} {endpos k : Int} {a : Attrs} {r r' : Py (Int × Attrs)} (h : AttrRun raw endpos k a r) (h' : AttrRun raw endpos k a r') : r = r' := by
  induction h with
  | past h => cases h' with
    | past => rfl
    | _ => contradiction
  | stop h m => cases h' with
    | past => contradiction
    | stop => rfl
    | err _ m' => simp [m] at m'
    | more _ m' => simp [m] at m'
  | err h m v => cases h' with
    | past => contradiction
    | stop _ m' => simp [m] at m'
    | err _ m' v' => rw [m] at m'; cases m'; rw [v] at v'; cases v'; rfl
    | more _ m' v' => rw [m] at m'; cases m'; rw [v] at v'; cases v'
  | more h m v _ ih => cases h' with
    | past => contradiction
    | stop _ m' => simp [m] at m'
    | err _ m' v' => rw [m] at m'; cases m'; rw [v] at v'; cases v'
    | more _ m' v' r' => rw [m] at m'; cases m'; rw [v] at v'; cases v'; exact ih r'

theorem attrLoop_run (raw : T) (endpos : Int) : ∀ (n : Nat) (k : Int) (a : Attrs) (r : Py (Int × Attrs)), attrLoop raw endpos n k a = r → r ≠ .error .modelFuel →
    AttrRun raw endpos k a r
  | 0, k, a, r, h, hr => absurd h.symm hr
  | n + 1, k, a, r, h, hr => by
    rw [attrLoop] at h
    by_cases hk : k < endpos
    · simp only [hk, if_true] at h
      cases hm : rmatch attrfindRx raw k with
      | none => simp only [hm] at h; subst h; exact .stop hk hm
      | some m =>
        simp only [hm, attrValue_eq] at h
        cases hv : attrValue (m.group 2) (m.group 3) with
        | error e => simp only [hv, bind, Except.bind] at h; subst h; exact .err hk hm hv
        | ok v => simp only [hv, bind, Except.bind] at h; exact .more hk hm hv (attrLoop_run raw endpos n _ _ r h hr)
    · simp only [hk, if_false] at h; subst h; exact .past hk

/-! ### The state -/

section
variable {U : Type}

theorem gaText_run (raw : T) (i : Int) (s : PS U) : gaText raw i s = (.ok (dataEnd raw s i), s) := by
  unfold gaText dataEnd
  simp only [bind_run, get]
  by_cases h : s.convert = true ∧ cdataOn s = false
  · simp only [h.1, h.2, Bool.not_false, Bool.and_self, if_true, and_self]
    split
    · cases rfind raw 38 (max i (raw.length - 34)) raw.length with
      | none => rfl
      | some a => simp only []; cases rsearch (.set fun c => sp c || c == 59) raw a <;> rfl
    · rfl
  · have h' : (s.convert && !cdataOn s) = false := by cases h1 : s.convert <;> cases h2 : cdataOn s <;> simp_all
    simp only [h', h, if_false, Bool.false_eq_true]
    show (match rsearch s.interesting.rx raw i with
      | some m => (pure (some m.start) : M U (Option Int))
      | none => (get cdataOn : M U Bool) >>= fun b => if b = true then pure none else pure (some raw.length)) s = _
    cases rsearch s.interesting.rx raw i with
    | none =>
      simp only [bind_run, get]
      cases cdataOn s <;> rfl
    | some m => rfl

theorem reset_run (s : PS U) : resetB s = (.ok (), fresh s) := rfl
theorem baseReset_run (s : PS U) : baseReset s = (.ok (), { s with lineno := 1, offset := 0 }) := rfl

set_option allowUnsafeReducibility true in
attribute [local reducible] XM

theorem init_only (S : Meths U) : Only (InitSteps S) (fun a => initB S a.1 a.2) := by
  intro a s R; exact Iff.rfl

theorem feed_only (S : Meths U) : Only (FeedSteps S) (feedB S) := by
  intro d s R
  rw [← then_last]
  steps [feedB, FeedSteps]
  refine ite_iff Iff.rfl ?_
  by_cases h : s.pending = []
  · simp only [h, if_true, List.flatten_nil, List.append_nil]
    refine then_congr fun _ s1 => ?_
    split <;> rfl
  · simp only [h, if_false, List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
    refine then_congr fun _ s1 => ?_
    split <;> rfl

theorem close_only (S : Meths U) : Only (CloseSteps S) (fun _ => closeB S) := by
  intro a s R
  rw [← then_last]
  steps [closeB, CloseSteps, ne_eq, ite_not]
  by_cases h : s.pending = []
  · simp only [h, if_true]; exact (then_last _ _).symm
  · simp only [h, if_false]; exact (then_last _ _).symm

theorem setCdata_only : Only (SetCdataSteps (U := U)) (fun a => setCdataModeB a.1 a.2) := by
  intro a s R
  rw [← then_last]
  steps [setCdataModeB, SetCdataSteps]
  by_cases h : lower a.1 = cs "plaintext"
  · simp only [h, if_true]
  · simp only [h, if_false]
    cases a.2 <;> cases s.convert <;> simp

theorem clearCdata_only : Only (ClearCdataSteps (U := U)) (fun _ => clearCdataModeB) := by
  intro a s R; exact Iff.rfl
theorem support_only : Only (SupportSteps (U := U)) setSupportCdata := by
  intro a s R; exact Iff.rfl

/-! ### `goahead` -/

theorem gaData_iff (S : Meths U) (t : T) (R : Res U Unit) (s : PS U) (k : PS U → Prop) : Data S t R s k ↔ Then (gaData S t s) R fun _ s => k s := by
  steps [gaData, Data, liftP]
  by_cases h : s.convert = true ∧ s.escapable = true
  · simp only [h, and_self, Bool.and_self, if_true]
    cases Html.unescape t with
    | error e => simp only [then_error]
    | ok t => simp only [then_ok]
  · have h' : (s.convert && s.escapable) = false := by cases h1 : s.convert <;> cases h2 : s.escapable <;> simp_all
    simp only [h, h', if_false, Bool.false_eq_true]

theorem unfinished_iff (S : Meths U) (raw : T) (i : Int) (R : Res U Unit) (s : PS U) (k : PS U → Prop) :
    Unfinished S raw i R s k ↔ Then (gaUnfinished S raw i s) R fun _ s => k s := by
  steps [gaUnfinished, Unfinished, Bool.and_eq_true]

theorem gaMarkup_iff (S : Meths U) (raw : T) (end_ : Bool) (R : Res U Unit) (i : Int) (s : PS U) (again done : Int → PS U → Prop) :
    GaMarkup S raw end_ R i s again done ↔ Then (gaMarkup S raw end_ i s) R (onward again done) := by
  steps [gaMarkup, GaMarkup, Move, ← unfinished_iff]
  unfold construct
  by_cases a1 : (rmatch starttagopenRx raw i).isSome = true
  · simp only [a1, if_true]; cases end_ <;> simp
  · by_cases a2 : startsAt raw (cs "</") i = true
    · simp only [a1, a2, if_true, if_false]; cases end_ <;> simp
    · by_cases a3 : startsAt raw (cs "<!--") i = true
      · simp only [a1, a2, a3, if_true, if_false]; cases end_ <;> simp
      · by_cases a4 : startsAt raw (cs "<?") i = true
        · simp only [a1, a2, a3, a4, if_true, if_false]; cases end_ <;> simp
        · by_cases a5 : startsAt raw (cs "<!") i = true
          · simp only [a1, a2, a3, a4, a5, if_true, if_false]; cases end_ <;> simp
          · simp only [a1, a2, a3, a4, a5, if_false]; cases end_ <;> simp

theorem gaCharref_iff (S : Meths U) (raw : T) (end_ : Bool) (R : Res U Unit) (i : Int) (s : PS U) (again done : Int → PS U → Prop) :
    GaCharref S raw end_ R i s again done ↔ Then (gaCharref S raw end_ i s) R (onward again done) := by
  steps [gaCharref, GaCharref, Move]
  cases rmatch charrefRx raw i <;> steps []

theorem gaEntityref_iff (S : Meths U) (raw : T) (end_ : Bool) (R : Res U Unit) (i : Int) (s : PS U) (again done : Int → PS U → Prop) :
    GaEntityref S raw end_ R i s again done ↔ Then (gaEntityref S raw end_ i s) R (onward again done) := by
  steps [gaEntityref, GaEntityref, Move]
  cases rmatch entityrefRx raw i <;> steps []

theorem gaPass_iff (S : Meths U) (raw : T) (end_ : Bool) (R : Res U Unit) (i : Int) (s : PS U) (again done : Int → PS U → Prop) :
    GaPass S raw end_ R i s again done ↔ Then (gaPass S raw end_ i s) R (onward again done) := by
  steps [gaPass, GaPass, gaText_run, then_ok, gaMarkup_iff, gaCharref_iff, gaEntityref_iff, Move]
  refine ite_iff ?_ Iff.rfl
  cases dataEnd raw s i with
  | none => steps []
  | some j =>
    steps [gaData_iff]

theorem goahead_only (S : Meths U) (fuel : Nat) : Only (GoaheadSteps S fuel) (goaheadB S fuel) := by
  intro e s R
  rw [← then_last]
  steps [goaheadB, GoaheadSteps]
  refine Iff.trans (loop_iff (fun i s again => gaPass_iff S _ e R i s again _) fuel _ _) (then_congr fun i s1 => ?_)
  by_cases h : e = true ∧ i < s.rawdata.length
  · simp only [h, and_self, if_true, gaData_iff]
  · simp only [h, if_false]

/-! ### The constructs -/

theorem find_neg (raw p : T) (i : Int) : find raw p i < 0 ↔ find raw p i = -1 := by
  unfold find; split <;> omega

theorem htmlDecl_only (S : Meths U) : Only (HtmlDeclSteps S) (parseHtmlDeclarationB S) := by
  intro i s R
  rw [← then_last]
  steps [parseHtmlDeclarationB, HtmlDeclSteps, Bool.and_eq_true, beq_iff_eq, find_neg]
  refine ite_iff Iff.rfl (ite_iff (then_last _ _).symm (ite_iff Iff.rfl (ite_iff Iff.rfl (then_last _ _).symm)))

theorem htmlComment_only (S : Meths U) : Only (HtmlCommentSteps S) (fun a => parseCommentH S a.1 a.2) := by
  intro a s R
  rw [← then_last]
  steps [parseCommentH, HtmlCommentSteps, Bool.not_eq_true']
  refine ite_iff Iff.rfl ?_
  cases rmatch commentabruptcloseRx s.rawdata (a.1 + 4) with
  | some m => simp only [Option.orElse]; steps []
  | none => cases rsearch commentcloseRx' s.rawdata (a.1 + 4) <;> simp only [Option.orElse] <;> steps []

theorem bogus_only (S : Meths U) : Only (BogusSteps S) (fun a => parseBogusCommentB S a.1 a.2) := by
  intro a s R
  rw [← then_last]
  steps [parseBogusCommentB, BogusSteps, not_or]

theorem pi_only (S : Meths U) : Only (PiSteps S) (parsePiB S) := by
  intro i s R
  rw [← then_last]
  steps [parsePiB, PiSteps]
  refine ite_iff Iff.rfl ?_
  cases rsearch picloseRx s.rawdata (i + 2) <;> steps []

theorem whole_only : Only (WholeSteps (U := U)) checkWholeB := by
  intro i s R
  rw [← then_last]
  steps [checkWholeB, WholeSteps]
  cases rmatch locatetagendRx s.rawdata (i + 1) <;> steps [ne_eq, ite_not]

theorem starttag_only (S : Meths U) : Only (StarttagSteps S) (parseStarttagB S) := by
  intro i s R
  rw [← then_last]
  steps [parseStarttagB, StarttagSteps]
  refine then_congr fun e s1 => ite_iff Iff.rfl ?_
  cases rmatch tagfindRx s1.rawdata (i + 1) with
  | none => steps []
  | some m =>
    steps [liftP]
    cases attrLoop s1.rawdata e (s1.rawdata.length + 1) m.stop [] with
    | error e => simp only [then_error]
    | ok r =>
      simp only [then_ok]
      by_cases h1 : strip (sl s1.rawdata r.1 e) = cs ">"
      · have h3 : cs ">" ≠ cs "/>" := by decide
        simp only [h1, h3, ne_eq, not_true_eq_false, false_and, if_true, if_false]
        refine then_congr fun _ s2 => ?_
        unfold rawMode
        by_cases a1 : lower ((m.group 1).getD []) ∈ s2.cdataElements
        · simp [a1]
        · by_cases a2 : s2.scripting = true ∧ lower ((m.group 1).getD []) = cs "noscript"
          · simp [a1, a2.1, a2.2]
          · have a2' : (s2.scripting && lower ((m.group 1).getD []) == cs "noscript") = false := by
              cases h : s2.scripting <;> simp_all
            by_cases a3 : lower ((m.group 1).getD []) = cs "plaintext"
            · simp only [List.contains_iff_mem, a1, a2', a3, if_true, if_false, or_true, Bool.false_eq_true]
              simp only [a3] at a1
              simp [a1]
            · by_cases a4 : lower ((m.group 1).getD []) ∈ s2.rcdataElements
              · simp [a1, a2, a2', a3, a4]
              · simp [a1, a2, a2', a3, a4]
      · by_cases h2 : strip (sl s1.rawdata r.1 e) = cs "/>"
        · have h3 : cs "/>" ≠ cs ">" := by decide
          simp only [h2, h3, ne_eq, not_true_eq_false, and_false, if_true, if_false]
        · simp only [h1, h2, ne_eq, not_false_eq_true, and_self, if_true, if_false]

theorem endtag_only (S : Meths U) : Only (EndtagSteps S) (parseEndtagB S) := by
  intro i s R
  rw [← then_last]
  steps [parseEndtagB, EndtagSteps]
  refine ite_iff Iff.rfl (ite_iff Iff.rfl ?_)
  cases h : rmatch endtagopenRx s.rawdata i with
  | none =>
    simp only [Option.isSome_none, Option.isNone_none, Bool.false_eq_true, if_false, if_true]
    exact ite_iff Iff.rfl (then_last _ _).symm
  | some x =>
    simp only [Option.isSome_some, Option.isNone_some, Bool.false_eq_true, if_false, if_true]
    cases rmatch locatetagendRx s.rawdata (i + 2) with
    | none => steps []
    | some m =>
      steps [ne_eq, ite_not]
      refine ite_iff ?_ Iff.rfl
      cases rmatch tagfindRx s.rawdata (i + 2) <;> steps []

theorem startend_only (S : Meths U) : Only (StartendSteps S) (fun a => handleStartendtagB S a.1 a.2) := by
  intro a s R
  rw [← then_last]
  steps [handleStartendtagB, StartendSteps]
  exact then_congr fun _ _ => (then_last _ _).symm
end

end PyLean.TextLibs.Hp
