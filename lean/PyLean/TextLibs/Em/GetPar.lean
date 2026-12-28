import PyLean.TextLibs.Em.HvQuo

/-! `get_parameter` (Lib/email/_header_value_parser.py:2494-2633) as a grammar: a name, the marks of RFC 2231, `=`, and a value that is plain, extended, or an extended one between quote marks -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Email.Gp

open PyLean.UnicodeObj PyLean.TextLibs.Email

abbrev Attrs := List (String × AV)
def QT : Tok := VT [39] "RFC2231-delimiter"
def STAR : Tok := VT [42] "extended-parameter-marker"
def EQ : Tok := VT [61] "parameter-separator"
def attrT (m : Str) : Tok := .term .val m "attrtext" (textDefects m)
def extT (m : Str) : Tok := .term .val m "extended-attrtext" (textDefects m)
/-- a Value with the one element k -/
def val (k : Tok) : Tok := .node .value "value" [k] [] []
def attr1 (k : Tok) : Tok := .node .attribute "attribute" [k] [] []
def delim (t : Str) : EExc := .hpe (S "Expected RFC2231 char/lang encoding delimiter, but found " ++ t)
def noAttr (t : Str) : EExc := .hpe (S "expected attrtext but found " ++ unicodeRepr t)
def isAp (c : Nat) : Bool := c == 39
/-- a run of characters that a name may have -/
def Run (m : Str) : Prop := m ≠ [] ∧ ∀ c ∈ m, isAttributeEnd c = false
def langA : Option Str → Attrs | none => [] | some l => [("lang", .s l)]

/-- The language between two apostrophes, from the first of them on: the elements, the language if one stands there, and the text behind. A text that ends with the first apostrophe is read as if it had both. -/
inductive Lang : Str → EPy (List Tok × Option Str × Str) → Prop
  | no (r : Str) : Lang (39 :: 39 :: r) (.ok ([QT, QT], none, r))
  | cut : Lang [39] (.ok ([QT, QT], none, []))
  | yes (m r : Str) : Run m → Lang (39 :: (m ++ 39 :: r)) (.ok ([QT, attrT m, QT], some m, r))
  | open_ (m r : Str) : Run m → r = [] ∨ headIs isAttributeEnd r = true → headIs isAp r = false → Lang (39 :: (m ++ r)) (.error (delim r))
  | bad (r : Str) : headIs isAttributeEnd r = true → headIs isAp r = false → Lang (39 :: r) (.error (noAttr r))
  | none_ (r : Str) : headIs isAp r = false → Lang r (.error (delim (unicodeRepr r)))
/-- The charset, which is a value and may be missing, and the language: the elements, the two attributes, and the text behind -/
inductive Ini (cfg : Cfg) (n : Nat) : Str → EPy (List Tok × Attrs × Str) → Prop
  | noCs (y : Str) R : headIs isAp y = true → Lang y R → Ini cfg n y (R.map fun q => (q.1, langA q.2.1, q.2.2))
  | cs (y : Str) (k : Tok) (w c : Str) R : headIs isAp y = false → getValue cfg n y = .ok (val k, w) → w ≠ [] → k.value = .ok c → Lang w R →
      Ini cfg n y (R.map fun q => (k :: q.1, ("charset", .s c) :: langA q.2.1, q.2.2))
  | csE (y : Str) (k : Tok) (w : Str) e : headIs isAp y = false → getValue cfg n y = .ok (val k, w) → w ≠ [] → k.value = .error e → Ini cfg n y (.error e)
/-- An apostrophe stands at the start or behind the first value -/
def Marked (cfg : Cfg) (n : Nat) (y : Str) : Prop := headIs isAp y = true ∨ ∃ t w, getValue cfg n y = .ok (t, w) ∧ headIs isAp w = true
/-- elements, defects, attributes, rest -/
abbrev Out := List Tok × List Defect × Attrs × Str
/-- The value behind `=`. `first`: the parameter has the mark `*` and no section, or section 0 -/
inductive Val (cfg : Cfg) (n : Nat) (first : Bool) : Str → EPy Out → Prop
  | err (y : Str) e : headIs isAp y = false → getValue cfg n y = .error e → Val cfg n first y (.error e)
  /-- a value without charset and language where none is wanted -/
  | plain (y : Str) t r : first = false → headIs isAp y = false → getValue cfg n y = .ok (t, r) → headIs isAp r = false → Val cfg n first y (.ok ([t], [], [], r))
  /-- where they are wanted, and nothing follows -/
  | bare (y : Str) t : first = true → headIs isAp y = false → getValue cfg n y = .ok (t, []) → Val cfg n first y (.ok ([t], [missing], [], []))
  /-- charset, language and value -/
  | ext (y : Str) L A u t r : first = true ∨ Marked cfg n y → Ini cfg n y (.ok (L, A, u)) → getValue cfg n u = .ok (t, r) → Val cfg n first y (.ok (L ++ [t], if first = true then [] else [apparent], A, r))
  | extV (y : Str) L A u e : first = true ∨ Marked cfg n y → Ini cfg n y (.ok (L, A, u)) → getValue cfg n u = .error e → Val cfg n first y (.error e)
  | extE (y : Str) e : first = true ∨ Marked cfg n y → Ini cfg n y (.error e) → Val cfg n first y (.error e)
/-- The text behind the language between quote marks: white space, quote marks, and other text as get_qcontent reads it -/
inductive Rem : Nat → Str → EPy (List Tok) → Prop
  | bound u : Rem 0 u (.error .fuel)
  | nil n : Rem (n + 1) [] (.ok [])
  | ws n u R : headIs isWsp u = true → Rem n (u.dropWhile isSpace) R → Rem (n + 1) u (R.map fun K => WT (u.takeWhile isSpace) "fws" :: K)
  | quo n u R : Rem n u R → Rem (n + 1) (34 :: u) (R.map fun K => VT [34] "DQUOTE" :: K)
  | text n u l lone w R : u ≠ [] → headIs isWsp u = false → headIs isDq u = false → Reads isDq u l lone w → Rem n w R →
      Rem (n + 1) u (R.map fun K => .term .val (l.map Pr.val) "ptext" (textDefects (l.map Pr.val)) :: K)
/-- the quoted string with ks between the quote marks and T behind them -/
def quoT (ks : List Tok) (D : List Defect) (T : List Tok) : Tok := .node .quotedString "quoted-string" (.node .bareQuotedString "bare-quoted-string" ks D [] :: T) [] []
/-- The text between the quote marks is one that an extended value can be: in section 0 it has characters of a name, or none, and an apostrophe; in another section it has only characters of an extended value -/
def Semi (num : Nat) (t : Str) : Prop := if num = 0 then ∃ m r, t = m ++ 39 :: r ∧ ∀ c ∈ m, isAttributeEnd c = false else t ≠ [] ∧ ∀ c ∈ t, isExtAttributeEnd c = false
/-- An extended value that begins with a quote mark -/
inductive Quot (cfg : Cfg) (n : Nat) (num : Nat) (y : Str) : EPy Out → Prop
  | err e : getQuotedString cfg n y = .error e → Quot cfg n num y (.error e)
  | later ks D T r : getQuotedString cfg n y = .ok (quoT ks D T, r) → 0 < num → Semi num (strs ks) → Quot cfg n num y (.ok ([quoT [val (attr1 (extT (strs ks)))] D T], [quotedInv], [], r))
  | first ks D T r L A u R : getQuotedString cfg n y = .ok (quoT ks D T, r) → num = 0 → Semi num (strs ks) → Ini cfg n (strs ks) (.ok (L, A, u)) → Rem n u R →
      Quot cfg n num y (R.map fun K => ([quoT (L ++ [.node .value "value" K [] []]) D T], [quotedInv], A, r))
  | firstE ks D T r e : getQuotedString cfg n y = .ok (quoT ks D T, r) → num = 0 → Semi num (strs ks) → Ini cfg n (strs ks) (.error e) → Quot cfg n num y (.error e)
  /-- get_attrtext refuses the text, and nothing catches this -/
  | refused ks D T r : getQuotedString cfg n y = .ok (quoT ks D T, r) → num = 0 → strs ks = [] ∨ headIs isAttributeEnd (strs ks) = true → headIs isAp (strs ks) = false → Quot cfg n num y (.error (noAttr (strs ks)))
  /-- it is a value like others -/
  | other ks D T r R : getQuotedString cfg n y = .ok (quoT ks D T, r) → ¬ Semi num (strs ks) → (num = 0 → strs ks ≠ [] ∧ headIs isAttributeEnd (strs ks) = false) → Val cfg n (num == 0) y R →
      Quot cfg n num y (R.map fun q => (q.1, nonEnc :: q.2.1, q.2.2))
/-- What stands between the name and `=`: elements, attributes, the number of the section (0 without one), whether there is the mark `*`, and the rest -/
inductive Marks (cfg : Cfg) : Str → EPy (List Tok × Attrs × Nat × Bool × Str) → Prop
  | none w : headIs (· == 42) w = false → Marks cfg w (.ok ([], [], 0, false, w))
  | sec w s k u : headIs (· == 42) w = true → getSection cfg w = .ok (s, u) → s.getAttr "number" = some (.n k) → u ≠ [] → headIs (· == 42) u = false → Marks cfg w (.ok ([s], [("sectioned", .b true)], k, false, u))
  | secStar w s k u : headIs (· == 42) w = true → getSection cfg w = .ok (s, 42 :: u) → s.getAttr "number" = some (.n k) → Marks cfg w (.ok ([s, STAR], [("sectioned", .b true), ("extended", .b true)], k, true, u))
  | star w e : getSection cfg (42 :: w) = .error e → e.isHpe = true → Marks cfg (42 :: w) (.ok ([STAR], [("extended", .b true)], 0, true, w))
  | cut w s : headIs (· == 42) w = true → getSection cfg w = .ok (s, []) → Marks cfg w (.error (.hpe (S "Incomplete parameter")))
  | err w e : headIs (· == 42) w = true → getSection cfg w = .error e → e.isHpe = false → Marks cfg w (.error e)
/-- An optional CFWS -/
inductive Lead (n : Nat) (x : Str) : EPy (List Tok × Str) → Prop
  | no : headIs isCfwsLeader x = false → Lead n x (.ok ([], x))
  | yes R : headIs isCfwsLeader x = true → getCfws n x = R → Lead n x (R.map fun q => ([q.1], q.2))
def par (K : List Tok) (D : List Defect) (A : Attrs) : Tok := .node .parameter "parameter" K D A
/-- The value, by the mark and what it begins with -/
def Value (cfg : Cfg) (n : Nat) (num : Nat) (ext : Bool) (y : Str) (R : EPy Out) : Prop :=
  if ext = true ∧ headIs (· == 34) y = true then Quot cfg n num y R else Val cfg n (ext && num == 0) y R
inductive Par (cfg : Cfg) (n : Nat) (v : Str) : EPy (Tok × Str) → Prop
  | nameE e : getAttribute n v = .error e → Par cfg n v (.error e)
  | noVal a w : getAttribute n v = .ok (a, w) → w = [] ∨ headIs (· == 59) w = true → Par cfg n v (.ok (par [a] [noValue a] [], w))
  | marksE a w e : getAttribute n v = .ok (a, w) → w ≠ [] → headIs (· == 59) w = false → Marks cfg w (.error e) → Par cfg n v (.error e)
  /-- the text ends behind the mark `*`: value[0] of an empty text -/
  | endE a w M A num ext : getAttribute n v = .ok (a, w) → w ≠ [] → headIs (· == 59) w = false → Marks cfg w (.ok (M, A, num, ext, [])) → Par cfg n v (.error strIndexError)
  | noEq a w M A num ext u : getAttribute n v = .ok (a, w) → w ≠ [] → headIs (· == 59) w = false → Marks cfg w (.ok (M, A, num, ext, u)) → u ≠ [] → headIs (· == 61) u = false → Par cfg n v (.error (.hpe (S "Parameter not followed by '='")))
  | leadE a w M A num ext u e : getAttribute n v = .ok (a, w) → w ≠ [] → headIs (· == 59) w = false → Marks cfg w (.ok (M, A, num, ext, 61 :: u)) → Lead n u (.error e) → Par cfg n v (.error e)
  | value a w M A num ext u C y R : getAttribute n v = .ok (a, w) → w ≠ [] → headIs (· == 59) w = false → Marks cfg w (.ok (M, A, num, ext, 61 :: u)) → Lead n u (.ok (C, y)) → Value cfg n num ext y R →
      Par cfg n v (R.map fun q => (par (a :: M ++ EQ :: C ++ q.1) q.2.1 (A ++ q.2.2.1), q.2.2.2))
/-- Every text has a reading, and f gives what it says -/
def ParLaw (f : GetN) : Prop := ∀ cfg n v, (∃ R, Par cfg n v R) ∧ ∀ R, Par cfg n v R → f cfg n v = R


/-! ### Steps -/
theorem headIs_ap (v : Str) : headIs (· == 39) v = headIs isAp v := rfl
theorem ap_cases {v : Str} (h : headIs isAp v = true) : ∃ w, v = 39 :: w := by
  cases v with
  | nil => cases h
  | cons c w => have : c = 39 := by simpa [headIs, isAp] using h
                exact ⟨w, by rw [this]⟩
theorem validate_any (s : Str) (ty : String) : validateXtext (VT s ty) = .term .val s ty (textDefects s) := by
  unfold validateXtext textDefects VT
  have e1 : nonPrintables s = s.filter isNonPrintable := rfl
  have e2 : hasSurrogates s = s.any isSurrogate := rfl
  dsimp only; rw [e1, e2]
  by_cases a : s.filter isNonPrintable = [] <;> by_cases b : ∃ c ∈ s, isSurrogate c = true
  all_goals (have b' := b; rw [← List.any_eq_true] at b'; simp [a, b, b', Tok.addDefect]; try rfl)
theorem attr_run {m r : Str} (h : Run m) (hr : r = [] ∨ headIs isAttributeEnd r = true) : getAttrtext (m ++ r) = .ok (attrT m, r) := by
  unfold getAttrtext; rw [run_take (ends := isAttributeEnd) h.2 hr]
  have : m.isEmpty = false := by have := h.1; cases m; exact absurd rfl this; rfl
  simp only [this, Bool.false_eq_true, if_false, List.drop_left, validate_any]; rfl
theorem attr_no {r : Str} (h : r = [] ∨ headIs isAttributeEnd r = true) : getAttrtext r = .error (noAttr r) := by
  unfold getAttrtext; rw [run_take_nil (ends := isAttributeEnd) h]; rfl
theorem ext_run {m r : Str} (h : m ≠ [] ∧ ∀ c ∈ m, isExtAttributeEnd c = false) (hr : r = [] ∨ headIs isExtAttributeEnd r = true) : getExtendedAttrtext (m ++ r) = .ok (extT m, r) := by
  unfold getExtendedAttrtext; rw [run_take (ends := isExtAttributeEnd) h.2 hr]
  have : m.isEmpty = false := by have := h.1; cases m; exact absurd rfl this; rfl
  simp only [this, Bool.false_eq_true, if_false, List.drop_left, validate_any]; rfl
theorem split_run (ends : Nat → Bool) (v : Str) : ∃ m r, v = m ++ r ∧ (∀ c ∈ m, ends c = false) ∧ (r = [] ∨ headIs ends r = true) := by
  refine ⟨v.takeWhile (fun c => !ends c), v.dropWhile (fun c => !ends c), (List.takeWhile_append_dropWhile).symm, fun c hc => by simpa using all_takeWhile _ c hc, ?_⟩
  cases h : v.dropWhile (fun c => !ends c) with
  | nil => exact .inl rfl
  | cons c w => right; have := List.head_dropWhile_not (fun c => !ends c) (l := v) (by rw [h]; simp); simpa [h, headIs] using this
theorem ap_end : isAttributeEnd 39 = true := by decide

/-- The parameter while elements go in: kf puts them into the parameter or its quoted string -/
structure Hole (b : Bool) (kf : List Tok → List Tok) : Prop where
  put : ∀ L x D A, appendTo b x (par (kf L) D A) = par (kf (L ++ [x])) D A
theorem setA {k : String} {v : AV} {K D A} (h : A.any (·.1 == k) = false) : (par K D A).setAttr k v = par K D (A ++ [(k, v)]) := by simp [par, Tok.setAttr, h]
theorem lang_ok {b kf} (H : Hole b kf) {v : Str} {R} (h : Lang v R) (L : List Tok) (D : List Defect) (A : Attrs) (hA : A.any (·.1 == "lang") = false) :
    langPart b (par (kf L) D A) v = R.map fun q => (par (kf (L ++ q.1)) D (A ++ langA q.2.1), q.2.2) := by
  have q : VT [39] "RFC2231-delimiter" = QT := rfl
  have tv : ∀ m, (attrT m).value = .ok m := fun m => rfl
  cases h with
  | no r => simp [langPart, headIs, H.put, q, Except.map, langA, bind, Except.bind, pure, Except.pure]
  | cut => simp [langPart, headIs, H.put, q, Except.map, langA, bind, Except.bind, pure, Except.pure]
  | yes m r hm =>
    have hd : headIs (fun c => c != 39) (m ++ 39 :: r) = true := by
      obtain ⟨ne, e⟩ := hm
      cases m with
      | nil => exact absurd rfl ne
      | cons c m => have := e c (.head _); simp only [List.cons_append, headIs, bne_iff_ne]; rintro rfl; rw [ap_end] at this; cases this
    simp [langPart, show headIs (fun c => c == 39) (39 :: (m ++ 39 :: r)) = true from rfl, hd, attr_run hm (.inr (show headIs isAttributeEnd (39 :: r) = true from ap_end)), tv, show headIs (fun c => c == 39) (39 :: r) = true from rfl, H.put, q, setA hA, Except.map, langA, bind, Except.bind, pure, Except.pure]
  | open_ m r hm hr hn =>
    have hd : headIs (fun c => c != 39) (m ++ r) = true := by
      obtain ⟨ne, e⟩ := hm
      cases m with
      | nil => exact absurd rfl ne
      | cons c m => have := e c (.head _); simp only [List.cons_append, headIs, bne_iff_ne]; rintro rfl; rw [ap_end] at this; cases this
    simp [langPart, show headIs (fun c => c == 39) (39 :: (m ++ r)) = true from rfl, hd, attr_run hm hr, tv, show headIs (fun c => c == 39) r = false from hn, H.put, q, setA hA, Except.map, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
    rfl
  | bad r h hn =>
    have hd : headIs (fun c => c != 39) r = true := by
      cases r with
      | nil => cases h
      | cons c r => simpa [headIs, isAp] using hn
    simp [langPart, show headIs (fun c => c == 39) (39 :: r) = true from rfl, hd, attr_no (.inr h), Except.map, bind, Except.bind]
  | none_ r hn =>
    simp [langPart, show headIs (fun c => c == 39) v = false from hn, Except.map, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
    rfl
theorem lang_ex (v : Str) : ∃ R, Lang v R := by
  by_cases h : headIs isAp v = true
  · obtain ⟨w, rfl⟩ := ap_cases h
    obtain ⟨m, r, rfl, hm, hr⟩ := split_run isAttributeEnd w
    by_cases hn : headIs isAp r = true
    · obtain ⟨r, rfl⟩ := ap_cases hn
      by_cases e : m = []
      · subst e; exact ⟨_, .no r⟩
      · exact ⟨_, .yes m r ⟨e, hm⟩⟩
    · by_cases e : m = []
      · subst e; rcases hr with rfl | hr
        · exact ⟨_, .cut⟩
        · exact ⟨_, .bad r hr (by simpa using hn)⟩
      · exact ⟨_, .open_ m r ⟨e, hm⟩ hr (by simpa using hn)⟩
  · exact ⟨_, .none_ v (by simpa using h)⟩
theorem opt_kid {n : Nat} {p q : Tok × Str} {c ty K D A} {v : Str} (h : optCfws n (.node c ty K D A) v = .ok q) : ∃ T, q.1 = .node c ty (K ++ T) D A := by
  unfold optCfws at h; split at h
  · cases e : getCfws n v with
    | error e' => rw [e] at h; cases h
    | ok x => rw [e] at h; cases h; exact ⟨[x.1], rfl⟩
  · cases h; exact ⟨[], by simp⟩
def withLead (l : Option Tok) (t : Tok) : Tok := match l with | some l => t.prepend l | none => t
/-- a value has one element, and this is a quoted string or an attribute -/
theorem value_kid {cfg : Cfg} {n : Nat} {v w : Str} {t : Tok} (h : getValue cfg n v = .ok (t, w)) : ∃ k, t = val k ∧ (k.ty == "extended-attrtext") = false := by
  have G : ∀ {v w : Str} {t : Tok}, (if headIs (· == 34) v then getQuotedString cfg n v else getExtendedAttribute n v) = .ok (t, w) → ∃ c ty K, t = .node c ty K [] [] ∧ (ty == "extended-attrtext") = false := by
    intro v w t h
    split at h
    · unfold getQuotedString at h
      cases a : optCfws n (mkL .quotedString) v with
      | error e => rw [a] at h; cases h
      | ok x =>
        obtain ⟨T, e⟩ := opt_kid (p := x) a
        rw [a] at h; simp only [bind, Except.bind] at h
        cases b : getBareQuotedString cfg n x.2 with
        | error e => rw [b] at h; cases h
        | ok y =>
          rw [b, e] at h
          obtain ⟨T, e⟩ := opt_kid (p := x) h
          exact ⟨_, _, _, e, rfl⟩
    · unfold getExtendedAttribute at h
      cases a : optCfws n (mkL .attribute) v with
      | error e => rw [a] at h; cases h
      | ok x =>
        obtain ⟨T, e⟩ := opt_kid (p := x) a
        rw [a] at h; simp only [bind, Except.bind] at h
        split at h
        · cases h
        · cases b : getExtendedAttrtext x.2 with
          | error e => rw [b] at h; cases h
          | ok y =>
            rw [b, e] at h
            obtain ⟨T, e⟩ := opt_kid (p := x) h
            exact ⟨_, _, _, e, rfl⟩
  have H : ∀ (l : Option Tok) (v : Str), (do
      if v.isEmpty then throw (.hpe (S "Expected value but found only " ++ ((l.map Tok.str).getD (S "None"))))
      let (tok, value) ← if headIs (· == 34) v then getQuotedString cfg n v else getExtendedAttribute n v
      let tok := match l with
        | some l => tok.prepend l
        | none => tok
      pure ((mkL .value).push tok, value) : EPy (Tok × Str)) = .ok (t, w) → ∃ k, t = val k ∧ (k.ty == "extended-attrtext") = false := by
    intro l v h
    cases he : v.isEmpty with
    | true => rw [he] at h; cases h
    | false =>
      rw [he] at h; simp only [Bool.false_eq_true, if_false, bind, Except.bind, pure, Except.pure] at h
      have K : ∀ y : EPy (Tok × Str), (if headIs (· == 34) v then getQuotedString cfg n v else getExtendedAttribute n v) = y →
          (match y with | .ok y => .ok ((mkL .value).push (withLead l y.1), y.2) | .error e => .error e : EPy (Tok × Str)) = .ok (t, w) → ∃ k, t = val k ∧ (k.ty == "extended-attrtext") = false := by
        intro y b h
        cases y with
        | error e => cases h
        | ok y =>
          obtain ⟨c, ty, K, e, hty⟩ := G (t := y.1) (w := y.2) b
          cases h
          rw [e]
          cases l with
          | none => exact ⟨_, rfl, hty⟩
          | some l => exact ⟨_, rfl, hty⟩
      cases q : headIs (· == 34) v with
      | true =>
        simp only [q, if_true] at h K
        refine K _ rfl ?_; rw [← h]; cases getQuotedString cfg n v <;> rfl
      | false =>
        simp only [q, Bool.false_eq_true, if_false] at h K
        refine K _ rfl ?_; rw [← h]; cases getExtendedAttribute n v <;> rfl
  unfold getValue at h
  cases he : v.isEmpty with
  | true => rw [he] at h; cases h
  | false =>
    cases hl : headIs isCfwsLeader v with
    | false => rw [he, hl] at h; exact H none v h
    | true =>
      rw [he, hl] at h
      cases c : getCfws n v with
      | error e => rw [c] at h; cases h
      | ok x => rw [c] at h; exact H (some x.1) x.2 h

/-! ### Charset and language -/
theorem tok_none (cfg : Cfg) (n : Nat) {y : Str} (h : headIs isAp y = true) : tokPart cfg n y = .ok (none, y) := by unfold tokPart; rw [headIs_ap, h]; rfl
theorem tok_some {cfg : Cfg} {n : Nat} {y : Str} (h : headIs isAp y = false) {r} (g : getValue cfg n y = r) : tokPart cfg n y = r.map fun q => (some q.1, q.2) := by
  unfold tokPart; rw [headIs_ap, h, g]; cases r <;> rfl
theorem cs_ok {b kf} (H : Hole b kf) {k : Tok} (hk : (k.ty == "extended-attrtext") = false) {c : Str} (hc : k.value = .ok c) (L D A) (hA : A.any (·.1 == "charset") = false) :
    csPart b (some (val k)) (par (kf L) D A) = .ok (par (kf (L ++ [k])) D (A ++ [("charset", .s c)])) := by
  unfold csPart val; simp only [Tok.kids, List.find?, hk, List.getLast?_singleton, hc, bind, Except.bind, H.put, setA hA]; rfl
theorem cs_err {b} {k : Tok} (hk : (k.ty == "extended-attrtext") = false) {e : EExc} (hc : k.value = .error e) (p : Tok) : csPart b (some (val k)) p = .error e := by
  unfold csPart val; simp only [Tok.kids, List.find?, hk, List.getLast?_singleton, hc, bind, Except.bind]
/-- What the charset and the language do to the parameter -/
def IniRun (cfg : Cfg) (n : Nat) (y : Str) (b : Bool) (kf : List Tok → List Tok) (R : EPy (List Tok × Attrs × Str)) : Prop :=
  ∃ tok w, tokPart cfg n y = .ok (tok, w) ∧ w ≠ [] ∧ (Marked cfg n y → headIs isAp w = true) ∧ ∀ D A, A.any (·.1 == "charset") = false → A.any (·.1 == "lang") = false →
    (∃ e, csPart b tok (par (kf []) D A) = .error e ∧ R = .error e) ∨ ∃ p, csPart b tok (par (kf []) D A) = .ok p ∧ langPart b p w = R.map fun q => (par (kf q.1) D (A ++ q.2.1), q.2.2)
theorem ini_run {cfg n y b kf} (H : Hole b kf) {R} (h : Ini cfg n y R) : IniRun cfg n y b kf R := by
  have mk : ∀ {t : Tok} {w : Str}, headIs isAp y = false → getValue cfg n y = .ok (t, w) → Marked cfg n y → headIs isAp w = true := by
    rintro t w h g (m | ⟨t', w', g', m⟩)
    · rw [h] at m; cases m
    · rw [g] at g'; cases g'; exact m
  cases h with
  | noCs R hy hl =>
    refine ⟨none, y, tok_none cfg n hy, (by rintro rfl; cases hy), fun _ => hy, fun D A a1 a2 => .inr ⟨_, rfl, ?_⟩⟩
    rw [lang_ok H hl [] D A a2]; cases R <;> simp [Except.map]
  | cs k w c R hy hg hw hc hl =>
    obtain ⟨k', e, hk⟩ := value_kid hg; cases e
    refine ⟨_, w, tok_some hy hg, hw, mk hy hg, fun D A a1 a2 => .inr ⟨_, cs_ok H hk hc [] D A a1, ?_⟩⟩
    rw [lang_ok H hl _ D _ (by rw [List.any_append, a2]; rfl)]; cases R <;> simp [Except.map]
  | csE k w e hy hg hw hc =>
    obtain ⟨k', e', hk⟩ := value_kid hg; cases e'
    exact ⟨_, w, tok_some hy hg, hw, mk hy hg, fun D A a1 a2 => .inl ⟨_, cs_err hk hc _, rfl⟩⟩
theorem ini_ex (cfg : Cfg) (n : Nat) (y : Str) (h : headIs isAp y = true ∨ ∃ t w, getValue cfg n y = .ok (t, w) ∧ w ≠ []) : ∃ R, Ini cfg n y R := by
  by_cases hy : headIs isAp y = true
  · obtain ⟨R, l⟩ := lang_ex y; exact ⟨_, .noCs y R hy l⟩
  · have hy : headIs isAp y = false := by simpa using hy
    rcases h with h | ⟨t, w, g, hw⟩
    · rw [hy] at h; cases h
    · obtain ⟨k, rfl, _⟩ := value_kid g
      cases c : k.value with
      | error e => exact ⟨_, .csE y k w e hy g hw c⟩
      | ok c' => obtain ⟨R, l⟩ := lang_ex w; exact ⟨_, .cs y k w c' R hy g hw c l⟩

/-! ### The value -/
def NoCs (A : Attrs) : Prop := A.any (·.1 == "charset") = false ∧ A.any (·.1 == "lang") = false
theorem ap_isEmpty {w : Str} (h : w ≠ []) : w.isEmpty = false := by cases w; exact absurd rfl h; rfl
theorem addD (K D A d) : (par K D A).addDefect d = par K (D ++ [d]) A := rfl
/-- The body from the charset on, for a rest w -/
theorem tail_ext {cfg : Cfg} {n : Nat} {ni b : Bool} {kf : List Tok → List Tok} {rm : Option Str} {y w : Str} {tok : Option Tok} {D A} (ht : tokPart cfg n y = .ok (tok, w)) (hw : w ≠ []) (hn : ni = true → headIs isAp w = true) :
    tail cfg n ni b rm (par (kf []) D A) y = (do
      let param ← csPart b tok (par (kf []) (D ++ if ni = true then [apparent] else []) A)
      let (param, value) ← langPart b param w
      let (t, value) ← match rm with
        | some _ => remainderLoop n value (mkL .value)
        | none => getValue cfg n value
      fin rm (appendTo b t param) value) := by
  unfold tail; rw [ht]; simp only [bind, Except.bind, ap_isEmpty hw]
  cases ni with
  | false => simp; rfl
  | true => have := hn rfl; rw [headIs_ap, this]; simp [addD]; rfl
theorem tail_val {cfg n first b kf y R} (H : Hole b kf) (h : Val cfg n first y R) (D A) (hA : NoCs A) :
    tail cfg n (!first) b none (par (kf []) D A) y = R.map fun q => (par (kf q.1) (D ++ q.2.1) (A ++ q.2.2.1), q.2.2.2) := by
  have ex : ∀ {T}, Ini cfg n y T → (first = true ∨ Marked cfg n y) → ∃ x : EPy (List Tok × Attrs × Str), x = T ∧ tail cfg n (!first) b none (par (kf []) D A) y = (do
      let (L, A', u) ← x
      let (t, r) ← getValue cfg n u
      pure (par (kf (L ++ [t])) (D ++ if first = true then [] else [apparent]) (A ++ A'), r)) := by
    intro T hT hm
    obtain ⟨tok, w, h1, h2, h3, h4⟩ := ini_run H hT
    refine ⟨T, rfl, ?_⟩
    rw [tail_ext h1 h2 (fun q => h3 (by rcases hm with m | m; · rw [m] at q; cases q
                                        · exact m))]
    rcases h4 (D ++ if (!first) = true then [apparent] else []) A hA.1 hA.2 with ⟨e, a, rfl⟩ | ⟨p, a, c⟩
    · rw [a]; rfl
    · rw [a]; simp only [bind, Except.bind]; rw [c]
      cases T with
      | error e => rfl
      | ok q =>
        simp only [Except.map]
        cases getValue cfg n q.2.2 with
        | error e => rfl
        | ok z => simp only [H.put, fin]; cases first <;> rfl
  cases h with
  | err e hy hg => unfold tail; rw [tok_some hy hg]; rfl
  | plain t r hf hy hg hr =>
    subst hf; unfold tail; rw [tok_some hy hg]; simp only [Except.map, bind, Except.bind, headIs_ap, hr]
    simp [addT, H.put, fin, bind, Except.bind, pure, Except.pure]
  | bare t hf hy hg =>
    subst hf; unfold tail; rw [tok_some hy hg]; simp only [Except.map, bind, Except.bind]
    simp [addT, H.put, fin, bind, Except.bind, pure, Except.pure, addD]
  | ext L A' u t r hm hi hg => obtain ⟨x, rfl, e⟩ := ex hi hm; rw [e]; simp only [bind, Except.bind, hg]; rfl
  | extV L A' u e hm hi hg => obtain ⟨x, rfl, e⟩ := ex hi hm; rw [e]; simp only [bind, Except.bind, hg]; rfl
  | extE e hm hi => obtain ⟨x, rfl, e⟩ := ex hi hm; rw [e]; rfl
theorem val_ex (cfg : Cfg) (n : Nat) (first : Bool) (y : Str) : ∃ R, Val cfg n first y R := by
  have E : (first = true ∨ Marked cfg n y) → (∃ R, Ini cfg n y R) → ∃ R, Val cfg n first y R := by
    rintro m ⟨R, h⟩
    cases R with
    | error e => exact ⟨_, .extE y e m h⟩
    | ok q => cases g : getValue cfg n q.2.2 with
      | error e => exact ⟨_, .extV y q.1 q.2.1 q.2.2 e m h g⟩
      | ok z => exact ⟨_, .ext y q.1 q.2.1 q.2.2 z.1 z.2 m h g⟩
  by_cases hy : headIs isAp y = true
  · exact E (.inr (.inl hy)) (ini_ex cfg n y (.inl hy))
  · have hy : headIs isAp y = false := by simpa using hy
    cases g : getValue cfg n y with
    | error e => exact ⟨_, .err y e hy g⟩
    | ok z =>
      obtain ⟨t, w⟩ := z
      by_cases hm : headIs isAp w = true
      · exact E (.inr (.inr ⟨t, w, g, hm⟩)) (ini_ex cfg n y (.inr ⟨t, w, g, by rintro rfl; cases hm⟩))
      · cases first with
        | false => exact ⟨_, .plain y t w rfl hy g (by simpa using hm)⟩
        | true =>
          by_cases hw : w = []
          · subst hw; exact ⟨_, .bare y t rfl hy g⟩
          · exact E (.inl rfl) (ini_ex cfg n y (.inr ⟨t, w, g, hw⟩))

/-! ### The value between quote marks -/
theorem drop_ws (v : Str) : getFws v = (WT (v.takeWhile isSpace) "fws", v.dropWhile isSpace) := Prod.ext (getFws_fst v) (getFws_snd v)
theorem rem_ok {n : Nat} {u : Str} {R} (h : Rem n u R) : ∀ K, remainderLoop n u (.node .value "value" K [] []) = R.map fun K' => (.node .value "value" (K ++ K') [] [], []) := by
  have mm : ∀ (R : EPy (List Tok)) (k : Tok) (K : List Tok), (R.map fun K' => k :: K').map (fun K' => ((.node .value "value" (K ++ K') [] [], []) : Tok × Str)) = R.map fun K' => (.node .value "value" ((K ++ [k]) ++ K') [] [], []) := by
    intro R k K; cases R <;> simp [Except.map]
  induction h with
  | bound u => intro K; rfl
  | nil n => intro K; simp [remainderLoop, Except.map]; rfl
  | ws n u R hw _ ih =>
    intro K; rw [mm, ← ih]
    cases u with
    | nil => cases hw
    | cons c w => have hc : isWsp c = true := hw
                  rw [remainderLoop]; simp only [hc, if_true, drop_ws]; rfl
  | quo n u R _ ih => intro K; rw [mm, ← ih, remainderLoop]; rfl
  | text n u l lone w R h0 hw hd hr _ ih =>
    intro K; rw [mm, ← ih]
    have q := (qcontentLaw_proven.2 u hw).2 l lone w hr
    cases u with
    | nil => exact absurd rfl h0
    | cons c v => have hc : isWsp c = false := hw
                  have hd : (c == 34) = false := hd
                  rw [remainderLoop]; simp only [hc, hd, Bool.false_eq_true, if_false, q]; rfl
theorem rem_ex : ∀ (n : Nat) (u : Str), ∃ R, Rem n u R
  | 0, u => ⟨_, .bound u⟩
  | n + 1, u => by
    by_cases h0 : u = []
    · subst h0; exact ⟨_, .nil n⟩
    by_cases hw : headIs isWsp u = true
    · obtain ⟨R, h⟩ := rem_ex n (u.dropWhile isSpace); exact ⟨_, .ws n u R hw h⟩
    have hw : headIs isWsp u = false := by simpa using hw
    by_cases hd : headIs isDq u = true
    · obtain ⟨w, rfl⟩ : ∃ w, u = 34 :: w := by
        cases u with
        | nil => cases hd
        | cons c w => have : c = 34 := by simpa [headIs, isDq] using hd
                      exact ⟨w, by rw [this]⟩
      obtain ⟨R, h⟩ := rem_ex n w; exact ⟨_, .quo n w R h⟩
    · obtain ⟨l, lone, w, r⟩ := (qcontentLaw_proven.2 u hw).1
      obtain ⟨R, h⟩ := rem_ex n w; exact ⟨_, .text n u l lone w R h0 hw (by simpa using hd) r h⟩
theorem bqs_push {n : Nat} {cfg : Cfg} : ∀ {v ks D A x}, bqsLoop cfg n v (.node .bareQuotedString "bare-quoted-string" ks D A) = .ok x → ∃ ks' D' , x.1 = .node .bareQuotedString "bare-quoted-string" ks' D' A := by
  induction n with
  | zero => intro v ks D A x h; cases h
  | succ n ih =>
    intro v ks D A x h
    have C : ∀ (b : Tok) (q : Bool), (∃ ks D, b = .node .bareQuotedString "bare-quoted-string" ks D A) → ∃ ks D, bqsCollapse b q = .node .bareQuotedString "bare-quoted-string" ks D A := by
      rintro b q ⟨ks, D, rfl⟩; unfold bqsCollapse; dsimp only; split
      · exact ⟨_, _, rfl⟩
      · exact ⟨_, _, rfl⟩
    cases v with
    | nil => cases h; exact ⟨_, _, rfl⟩
    | cons c w =>
      rw [bqsLoop] at h
      split at h
      · cases h; exact ⟨_, _, rfl⟩
      · split at h
        · exact ih h
        · split at h
          · cases e : bqsEw cfg (c :: w) (.node .bareQuotedString "bare-quoted-string" ks D A) with
            | error e' => rw [e] at h; cases h
            | ok q =>
              have hb : ∃ ks D, q.2.2.1 = .node .bareQuotedString "bare-quoted-string" ks D A := by
                unfold bqsEw at e
                split at e
                · cases e; exact ⟨_, _, rfl⟩
                · split at e
                  · cases g : getQcontent (c :: w) with
                    | error e' => rw [g] at e; cases e
                    | ok z => rw [g] at e; cases e; exact ⟨_, _, rfl⟩
                  · cases e
              obtain ⟨ks', D', e'⟩ := C _ q.2.2.2 hb
              rw [e] at h; simp only [bind, Except.bind] at h; rw [e'] at h
              exact ih h
          · cases g : getQcontent (c :: w) with
            | error e' => rw [g] at h; cases h
            | ok z => rw [g] at h; exact ih h
/-- a text that begins with a quote mark is read as a quoted string of a bare one and what stands behind -/
theorem quo_shape {cfg : Cfg} {n : Nat} {y : Str} (hy : headIs (· == 34) y = true) {t : Tok} {r : Str} (h : getQuotedString cfg n y = .ok (t, r)) : ∃ ks D T, t = quoT ks D T := by
  obtain ⟨w, rfl⟩ : ∃ w, y = 34 :: w := by
    cases y with
    | nil => cases hy
    | cons c w => have : c = 34 := by simpa [headIs] using hy
                  exact ⟨w, by rw [this]⟩
  have lead : headIs isCfwsLeader (34 :: w) = false := by simp [headIs]; decide
  unfold getQuotedString at h
  rw [show optCfws n (mkL .quotedString) (34 :: w) = .ok (mkL .quotedString, 34 :: w) by unfold optCfws; rw [lead]; rfl] at h
  simp only [bind, Except.bind] at h
  cases b : getBareQuotedString cfg n (34 :: w) with
  | error e => rw [b] at h; cases h
  | ok x =>
    rw [b] at h
    have hb : ∃ ks D, x.1 = .node .bareQuotedString "bare-quoted-string" ks D [] := by
      unfold getBareQuotedString at b
      split at b
      · split at b
        · cases b; exact ⟨_, _, rfl⟩
        · next v' he u _ =>
          cases g : bqsLoop cfg n v' (mkL .bareQuotedString) with
          | error e => rw [g] at b; cases b
          | ok z =>
            obtain ⟨ks, D, e⟩ := bqs_push (x := z) g
            rw [g] at b; simp only [bind, Except.bind] at b
            split at b
            · cases b; rw [e]; exact ⟨_, _, rfl⟩
            · cases b; exact ⟨_, _, e⟩
      · next q => exact absurd rfl (q w)
    obtain ⟨ks, D, e⟩ := hb
    dsimp only at h; rw [e] at h
    obtain ⟨T, e⟩ := opt_kid (p := (t, r)) h
    exact ⟨ks, D, T, e⟩
theorem quo_find (ks D T) : bareText (quoT ks D T) = strs ks := rfl
theorem quo_mod (ks D T) : modBqs (·.setKids []) (quoT ks D T) = quoT [] D T := rfl
theorem semi_true {num t} (h : Semi num t) : semiPart num t = .ok true := by
  unfold Semi at h; unfold semiPart
  by_cases e : num = 0
  · subst e; rw [if_pos rfl] at h; obtain ⟨m, r, rfl, hm⟩ := h
    simp only [beq_self_eq_true, if_true]
    cases m with
    | nil => rfl
    | cons c m =>
      have hc : headIs (· == 39) ((c :: m) ++ 39 :: r) = false := by
        have := hm c (.head _); simp only [List.cons_append, headIs, beq_eq_false_iff_ne]; rintro rfl; rw [ap_end] at this; cases this
      rw [hc, attr_run ⟨by simp, hm⟩ (.inr (show headIs isAttributeEnd (39 :: r) = true from ap_end))]; rfl
  · rw [if_neg e] at h
    have : (num == 0) = false := by simpa using e
    rw [this]; have q := ext_run (r := []) h (.inl rfl); rw [List.append_nil] at q; simp only [Bool.false_eq_true, if_false, q]; rfl
theorem semi_ref {t} (h : t = [] ∨ headIs isAttributeEnd t = true) (h2 : headIs isAp t = false) : semiPart 0 t = .error (noAttr t) := by
  unfold semiPart; simp only [beq_self_eq_true, if_true]; rw [headIs_ap, h2, attr_no h]; rfl
theorem semi_false {num t} (h : ¬ Semi num t) (h2 : num = 0 → t ≠ [] ∧ headIs isAttributeEnd t = false) : semiPart num t = .ok false := by
  unfold Semi at h; unfold semiPart
  by_cases e : num = 0
  · subst e; rw [if_pos rfl] at h; obtain ⟨a, b⟩ := h2 rfl
    obtain ⟨m, r, rfl, hm, hr⟩ := split_run isAttributeEnd t
    have mne : m ≠ [] := by rintro rfl; rcases hr with rfl | hr; exact a rfl; rw [List.nil_append, hr] at b; cases b
    have hc : headIs (· == 39) (m ++ r) = false := by
      cases m with
      | nil => exact absurd rfl mne
      | cons c m => have := hm c (.head _); simp only [List.cons_append, headIs, beq_eq_false_iff_ne]; rintro rfl; rw [ap_end] at this; cases this
    have hn : headIs isAp r = false := by
      cases q : headIs isAp r with
      | false => rfl
      | true => obtain ⟨w, rfl⟩ := ap_cases q; exact absurd ⟨m, w, rfl, hm⟩ h
    simp only [beq_self_eq_true, if_true]; rw [hc, attr_run ⟨mne, hm⟩ hr]; simp only [bind, Except.bind, headIs_ap, hn]; rfl
  · rw [if_neg e] at h
    have : (num == 0) = false := by simpa using e
    rw [this]; simp only [Bool.false_eq_true, if_false]
    obtain ⟨m, r, rfl, hm, hr⟩ := split_run isExtAttributeEnd t
    by_cases m0 : m = []
    · subst m0
      have : getExtendedAttrtext r = .error (.hpe (S "expected extended attrtext but found " ++ unicodeRepr r)) := by unfold getExtendedAttrtext; rw [run_take_nil (ends := isExtAttributeEnd) hr]; rfl
      rw [List.nil_append, this]; rfl
    · rw [ext_run ⟨m0, hm⟩ hr]
      cases r with
      | nil => exact absurd ⟨by simpa using m0, by simpa using hm⟩ h
      | cons c r => rfl
/-- What the parameter knows of its marks -/
structure Knows (p : Tok) (num : Nat) (ext : Bool) : Prop where
  num : sectionNumber p = num
  ext : (p.getAttr "extended" == some (.b true)) = ext
theorem knows_push {K D A num ext} (h : Knows (par K D A) num ext) (hK : 2 ≤ K.length) (L D') : Knows (par (K ++ L) D' A) num ext := by
  refine ⟨?_, h.ext⟩
  rw [← h.num]; unfold sectionNumber
  have : (K ++ L).getD 1 default = K.getD 1 default := by simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (show 1 < K.length by omega)]
  simp only [par, Tok.kids, Tok.getAttr] at this ⊢; rw [this]; rfl
theorem hole_plain (K : List Tok) : Hole false (fun L => K ++ L) := ⟨fun L x D A => by simp [appendTo, par, Tok.push]⟩
theorem hole_quo (K : List Tok) (D' T) : Hole true (fun L => K ++ [quoT L D' T]) := ⟨fun L x D A => by
  simp [appendTo, par, Tok.setKids, Tok.kids, quoT, modBqs, modBqs.go, Tok.ty, Tok.push]⟩
theorem first_eq (ext : Bool) (num : Nat) : (!ext || decide (num > 0)) = !(ext && num == 0) := by cases ext <;> simp; cases num <;> simp
theorem value_ok {cfg n num ext y R} (h : Value cfg n num ext y R) {K D A} (hk : Knows (par K D A) num ext) (hK : 2 ≤ K.length) (hA : NoCs A) :
    valPart cfg n (par K D A) y = R.map fun q => (par (K ++ q.1) (D ++ q.2.1) (A ++ q.2.2.1), q.2.2.2) := by
  unfold Value at h
  by_cases c : ext = true ∧ headIs (· == 34) y = true
  · rw [if_pos c] at h; obtain ⟨rfl, hy⟩ := c
    have run : ∀ {ks D' T r}, getQuotedString cfg n y = .ok (quoT ks D' T, r) → semiPart num (strs ks) = .ok true →
        (∀ K' b, K' = K → b = true → valPart cfg n (par K D A) y =
          tail cfg n (!(num == 0)) b (some r) (par (K' ++ [quoT [] D' T]) (D ++ [quotedInv]) A) (strs ks)) := by
      rintro ks D' T r g s K' b rfl rfl
      unfold valPart; rw [hk.ext, hk.num]; simp only [hy, Bool.and_self, if_true]
      rw [g]; simp only [bind, Except.bind, quo_find, s, if_true]
      have e : ((par K' D A).addDefect quotedInv).push (quoT ks D' T) = par (K' ++ [quoT ks D' T]) (D ++ [quotedInv]) A := rfl
      have a : (quoT ks D' T).kids.any (·.ty == "bare-quoted-string") = true := rfl
      rw [a, e, quo_mod]; simp only [if_true]
      have e2 : (par (K' ++ [quoT ks D' T]) (D ++ [quotedInv]) A).setKids ((par (K' ++ [quoT ks D' T]) (D ++ [quotedInv]) A).kids.dropLast ++ [quoT [] D' T]) = par (K' ++ [quoT [] D' T]) (D ++ [quotedInv]) A := by simp [par, Tok.setKids, Tok.kids]
      rw [e2, (knows_push hk hK _ _).num, first_eq]; rfl
    cases h with
    | err e g => unfold valPart; rw [hk.ext, hk.num]; simp only [hy, Bool.and_self, if_true]; rw [g]; rfl
    | later ks D' T r g h0 hs =>
      rw [run g (semi_true hs) K true rfl rfl]
      have n0 : (num == 0) = false := by simp; omega
      unfold Semi at hs; rw [if_neg (by omega)] at hs
      have H := hole_quo K D' T
      have hh : headIs isAp (strs ks) = false ∧ headIs isExtAttributeEnd (strs ks) = false ∧ headIs isCfwsLeader (strs ks) = false ∧ headIs (· == 34) (strs ks) = false ∧ (strs ks).isEmpty = false := by
        obtain ⟨a, b⟩ := hs
        cases q : strs ks with
        | nil => exact absurd q a
        | cons c w =>
          have hc := b c (by rw [q]; exact .head _)
          refine ⟨?_, hc, ?_, ?_, rfl⟩
          · simp only [headIs, isAp, beq_eq_false_iff_ne]; rintro rfl; exact absurd hc (by decide)
          · simp only [headIs]; cases l : isCfwsLeader c with
            | false => rfl
            | true => rw [leader_extAttributeEnd c l] at hc; cases hc
          · simp only [headIs, beq_eq_false_iff_ne]; rintro rfl; exact absurd hc (by decide)
      have x := ext_run (r := []) hs (.inl rfl); rw [List.append_nil] at x
      have gv : getValue cfg n (strs ks) = .ok (val (attr1 (extT (strs ks))), []) := by
        unfold getValue getExtendedAttribute; simp only [hh.2.2.1, hh.2.2.2.1, hh.2.2.2.2, optCfws, hh.2.1, x, Bool.false_eq_true, if_false, bind, Except.bind, pure, Except.pure]; rfl
      unfold tail; rw [tok_some hh.1 gv, n0]; simp only [Except.map, bind, Except.bind]
      simp [addT, fin, pure, Except.pure, bind, Except.bind, H.put [] _ _ _]
    | first ks D' T r L A' u R g h0 hs hi hr =>
      rw [run g (semi_true hs) K true rfl rfl]; subst h0
      have H := hole_quo K D' T
      obtain ⟨tok, w, h1, h2, h3, h4⟩ := ini_run H hi
      have t := tail_ext (cfg := cfg) (n := n) (ni := !(0 == 0)) (b := true) (kf := fun L => K ++ [quoT L D' T]) (rm := some r) (D := D ++ [quotedInv]) (A := A) h1 h2 (by simp)
      rw [t]
      rcases h4 ((D ++ [quotedInv]) ++ if (!(0 == 0)) = true then [apparent] else []) A hA.1 hA.2 with ⟨e, a, b⟩ | ⟨p, a, c⟩
      · cases b
      · rw [a]; simp only [bind, Except.bind]; rw [c]; simp only [Except.map]
        rw [show (mkL .value) = .node .value "value" [] [] [] from rfl, rem_ok hr []]
        cases R with
        | error e => rfl
        | ok K' => simp only [Except.map, H.put, fin]; simp [pure, Except.pure]
    | firstE ks D' T r e g h0 hs hi =>
      rw [run g (semi_true hs) K true rfl rfl]; subst h0
      have H := hole_quo K D' T
      obtain ⟨tok, w, h1, h2, h3, h4⟩ := ini_run H hi
      have t := tail_ext (cfg := cfg) (n := n) (ni := !(0 == 0)) (b := true) (kf := fun L => K ++ [quoT L D' T]) (rm := some r) (D := D ++ [quotedInv]) (A := A) h1 h2 (by simp)
      rw [t]
      rcases h4 ((D ++ [quotedInv]) ++ if (!(0 == 0)) = true then [apparent] else []) A hA.1 hA.2 with ⟨e, a, b⟩ | ⟨p, a, c⟩
      · rw [a]; cases b; rfl
      · rw [a]; simp only [bind, Except.bind]; rw [c]; rfl
    | refused ks D' T r g h0 h1 h2 => subst h0; unfold valPart; rw [hk.ext, hk.num]; simp only [hy, Bool.and_self, if_true]; rw [g]; simp only [bind, Except.bind, quo_find, semi_ref h1 h2]; rfl
    | other ks D' T r R g hs h1 hv =>
      unfold valPart; rw [hk.ext, hk.num]; simp only [hy, Bool.and_self, if_true]; rw [g]; simp only [bind, Except.bind, quo_find, semi_false hs h1, Bool.false_eq_true, if_false]
      have kn := (knows_push hk hK [] (D ++ [nonEnc])).num; rw [List.append_nil] at kn
      have e : (!true || decide (sectionNumber ((par K D A).addDefect nonEnc) > 0)) = !(num == 0) := by
        have : sectionNumber ((par K D A).addDefect nonEnc) = num := kn
        simp only [this]; exact first_eq true num
      rw [e, addD]
      have := tail_val (hole_plain K) hv (D ++ [nonEnc]) A hA
      simp only [List.append_nil] at this; rw [this]; cases R <;> simp [Except.map]
  · rw [if_neg c] at h
    have : (ext && headIs (· == 34) y) = false := by cases ext <;> simp at c ⊢; exact c
    unfold valPart; rw [hk.ext, hk.num]; simp only [this, Bool.false_eq_true, if_false]
    have := tail_val (hole_plain K) h D A hA
    simp only [List.append_nil] at this; rw [first_eq, this]
theorem value_ex (cfg n num ext y) : ∃ R, Value cfg n num ext y R := by
  unfold Value; split
  · next c =>
    cases g : getQuotedString cfg n y with
    | error e => exact ⟨_, .err e g⟩
    | ok z =>
      obtain ⟨t, r⟩ := z; obtain ⟨ks, D, T, rfl⟩ := quo_shape c.2 g
      by_cases hs : Semi num (strs ks)
      · by_cases h0 : num = 0
        · have : ∃ R, Ini cfg n (strs ks) R := by
            subst h0; unfold Semi at hs; rw [if_pos rfl] at hs; obtain ⟨m, w, e, hm⟩ := hs
            by_cases m0 : m = []
            · exact ini_ex _ _ _ (.inl (by rw [e, m0]; rfl))
            · by_cases a : headIs isAp (strs ks) = true
              · exact ini_ex _ _ _ (.inl a)
              · have hm' : m ≠ [] ∧ ∀ c ∈ m, isExtAttributeEnd c = false := ⟨m0, fun c hc => by simp [isExtAttributeEnd, hm c hc]⟩
                have x := ext_run (r := 39 :: w) hm' (.inr (show isExtAttributeEnd 39 = true by decide))
                refine ini_ex _ _ _ (.inr ⟨val (attr1 (extT m)), 39 :: w, ?_, by simp⟩)
                rw [e]
                have ld := leader_ends leader_extAttributeEnd (x := 39 :: w) m0 hm'.2
                have h34 : headIs (· == 34) (m ++ 39 :: w) = false := by
                  cases m with
                  | nil => exact absurd rfl m0
                  | cons c m => have := hm c (.head _); simp only [List.cons_append, headIs, beq_eq_false_iff_ne]; rintro rfl; exact absurd this (by decide)
                have emp : (m ++ 39 :: w).isEmpty = false := by simp
                have ld2 : headIs isCfwsLeader (39 :: w) = false := by show isCfwsLeader 39 = false; decide
                unfold getValue getExtendedAttribute; simp only [ld.1, ld.2, h34, emp, optCfws, x, ld2, Bool.false_eq_true, if_false, bind, Except.bind, pure, Except.pure]; rfl
          obtain ⟨R, hi⟩ := this
          cases R with
          | error e => exact ⟨_, .firstE ks D T r e g h0 hs hi⟩
          | ok q => obtain ⟨R, hr⟩ := rem_ex n q.2.2; exact ⟨_, .first ks D T r q.1 q.2.1 q.2.2 R g h0 hs hi hr⟩
        · exact ⟨_, .later ks D T r g (by omega) hs⟩
      · by_cases h1 : num = 0 → strs ks ≠ [] ∧ headIs isAttributeEnd (strs ks) = false
        · obtain ⟨R, hv⟩ := val_ex cfg n (num == 0) y; exact ⟨_, .other ks D T r R g hs h1 hv⟩
        · obtain ⟨h0, h1⟩ := Classical.not_imp.1 h1
          refine ⟨_, .refused ks D T r g h0 ?_ ?_⟩
          · by_cases e : strs ks = []
            · exact .inl e
            · right; simpa [e] using h1
          · cases q : headIs isAp (strs ks) with
            | false => rfl
            | true => obtain ⟨w, e⟩ := ap_cases q; exact absurd (by unfold Semi; rw [if_pos h0]; exact ⟨[], w, e, by simp⟩) hs
  · exact val_ex cfg n _ y

/-! ### The whole -/
theorem sec_num {cfg w s u} (h : getSection cfg w = .ok (s, u)) : ∃ k, s.getAttr "number" = some (.n k) := by
  unfold getSection at h
  split at h
  · next v =>
    dsimp only at h
    split at h
    · cases h
    · cases q : pyInt cfg.maxd (v.takeWhile isDigit) with
      | error e => rw [q] at h; cases h
      | ok k =>
        rw [q] at h; simp only [bind, Except.bind] at h
        split at h <;> (cases h; exact ⟨k, rfl⟩)
  · cases h
theorem marks_ok {cfg w R} (h : Marks cfg w R) (a : Tok) : marksPart cfg (par [a] [] []) w = R.map (fun q => (par (a :: q.1) [] q.2.1, q.2.2.2.2)) ∧
    ∀ M A num ext u, R = .ok (M, A, num, ext, u) → NoCs A ∧ ∀ C, Knows (par ((a :: M) ++ C) [] A) num ext := by
  have s42 : ∀ {w}, headIs (· == 42) w = true → ∃ v, w = 42 :: v := by
    intro w h
    cases w with
    | nil => cases h
    | cons c w => have : c = 42 := by simpa [headIs] using h
                  exact ⟨w, by rw [this]⟩
  cases h with
  | none w h => refine ⟨by unfold marksPart; rw [h]; rfl, ?_⟩; rintro _ _ _ _ _ ⟨⟩; exact ⟨⟨rfl, rfl⟩, fun C => ⟨rfl, rfl⟩⟩
  | sec w s k u h hs hk hu h2 =>
    refine ⟨?_, ?_⟩
    · unfold marksPart; rw [h, hs]; simp only [if_true, bind, Except.bind, pure, Except.pure, ap_isEmpty hu, Bool.false_eq_true, if_false]
      split
      · next e => simp [headIs] at h2
      · rfl
    · rintro _ _ _ _ _ ⟨⟩; refine ⟨⟨rfl, rfl⟩, fun C => ⟨?_, rfl⟩⟩
      unfold sectionNumber; simp [par, Tok.kids, Tok.getAttr] at hk ⊢; rw [hk]
  | secStar w s k u h hs hk =>
    refine ⟨?_, ?_⟩
    · unfold marksPart; rw [h, hs]; rfl
    · rintro _ _ _ _ _ ⟨⟩; refine ⟨⟨rfl, rfl⟩, fun C => ⟨?_, rfl⟩⟩
      unfold sectionNumber; simp [par, Tok.kids, Tok.getAttr] at hk ⊢; rw [hk]
  | star w e hs he =>
    refine ⟨?_, ?_⟩
    · unfold marksPart; rw [hs]; simp only [headIs, he, beq_self_eq_true, if_true]; rfl
    · rintro _ _ _ _ _ ⟨⟩; exact ⟨⟨rfl, rfl⟩, fun C => ⟨rfl, rfl⟩⟩
  | cut w s h hs => refine ⟨by unfold marksPart; rw [h, hs]; rfl, ?_⟩; rintro _ _ _ _ _ ⟨⟩
  | err w e h hs he => refine ⟨by unfold marksPart; rw [h, hs]; simp only [he, if_true, Bool.false_eq_true, if_false]; rfl, ?_⟩; rintro _ _ _ _ _ ⟨⟩
theorem marks_ex (cfg : Cfg) (w : Str) (hw : w ≠ []) : ∃ R, Marks cfg w R := by
  by_cases h : headIs (· == 42) w = true
  · cases hs : getSection cfg w with
    | error e =>
      by_cases he : e.isHpe = true
      · cases w with
        | nil => cases h
        | cons c w => have : c = 42 := by simpa [headIs] using h
                      subst this; exact ⟨_, .star w e hs he⟩
      · exact ⟨_, .err w e h hs (by simpa using he)⟩
    | ok z =>
      obtain ⟨s, u⟩ := z; obtain ⟨k, hk⟩ := sec_num hs
      cases u with
      | nil => exact ⟨_, .cut w s h hs⟩
      | cons c u =>
        by_cases e : c = 42
        · subst e; exact ⟨_, .secStar w s k u h hs hk⟩
        · exact ⟨_, .sec w s k _ h hs hk (by simp) (by simpa [headIs] using e)⟩
  · exact ⟨_, .none w (by simpa using h)⟩
theorem lead_ok {n x R} (h : Lead n x R) (K : List Tok) (D A) : optCfws n (par K D A) x = R.map fun q => (par (K ++ q.1) D A, q.2) := by
  unfold optCfws
  cases h with
  | no h => rw [h]; simp [Except.map]; rfl
  | yes R h g => rw [h, g]; cases R <;> rfl
theorem lead_ex (n x) : ∃ R, Lead n x R := by
  by_cases h : headIs isCfwsLeader x = true
  · exact ⟨_, .yes _ h rfl⟩
  · exact ⟨_, .no (by simpa using h)⟩
theorem parLaw_proven : ParLaw getParameter := by
  intro cfg n v
  refine ⟨?_, ?_⟩
  · cases ha : getAttribute n v with
    | error e => exact ⟨_, .nameE e ha⟩
    | ok z =>
      obtain ⟨a, w⟩ := z
      by_cases hw : w = [] ∨ headIs (· == 59) w = true
      · exact ⟨_, .noVal a w ha hw⟩
      · obtain ⟨w0, w1⟩ := not_or.1 hw; have w1 : headIs (· == 59) w = false := by simpa using w1
        obtain ⟨R, hm⟩ := marks_ex cfg w w0
        cases R with
        | error e => exact ⟨_, .marksE a w e ha w0 w1 hm⟩
        | ok q =>
          obtain ⟨M, A, num, ext, u⟩ := q
          cases u with
          | nil => exact ⟨_, .endE a w M A num ext ha w0 w1 hm⟩
          | cons c u =>
            by_cases e : c = 61
            · subst e; obtain ⟨R, hl⟩ := lead_ex n u
              cases R with
              | error e => exact ⟨_, .leadE a w M A num ext u e ha w0 w1 hm hl⟩
              | ok q => obtain ⟨R, hv⟩ := value_ex cfg n num ext q.2; exact ⟨_, .value a w M A num ext u q.1 q.2 R ha w0 w1 hm hl hv⟩
            · exact ⟨_, .noEq a w M A num ext _ ha w0 w1 hm (by simp) (by simpa [headIs] using e)⟩
  · have P : ∀ a : Tok, (mkL .parameter).push a = par [a] [] [] := fun _ => rfl
    intro R h
    have st : ∀ {a w R}, getAttribute n v = .ok (a, w) → w ≠ [] → headIs (· == 59) w = false → Marks cfg w R → ∃ x, x = R ∧ getParameter cfg n v = (do
        let q ← x
        let c ← match q.2.2.2.2 with
          | c :: _ => pure c
          | [] => throw strIndexError
        if c != 61 then throw (.hpe (S "Parameter not followed by '='"))
        let (param, value) ← optCfws n (par ((a :: q.1) ++ [EQ]) [] q.2.1) (q.2.2.2.2.drop 1)
        valPart cfg n param value) := by
      intro a w R ha w0 w1 hm
      refine ⟨R, rfl, ?_⟩
      unfold getParameter; rw [ha]; simp only [bind, Except.bind, ap_isEmpty w0, w1, Bool.or_self, Bool.false_eq_true, if_false, P, (marks_ok hm a).1]
      cases R <;> rfl
    cases h with
    | nameE e ha => unfold getParameter; rw [ha]; rfl
    | noVal a w ha hw =>
      unfold getParameter; rw [ha]
      have : (w.isEmpty || headIs (· == 59) w) = true := by rcases hw with rfl | h; rfl; rw [h, Bool.or_true]
      simp only [bind, Except.bind, this, if_true]; rfl
    | marksE a w e ha w0 w1 hm => obtain ⟨x, rfl, e⟩ := st ha w0 w1 hm; rw [e]; rfl
    | endE a w M A num ext ha w0 w1 hm => obtain ⟨x, rfl, e⟩ := st ha w0 w1 hm; rw [e]; rfl
    | noEq a w M A num ext u ha w0 w1 hm u0 u1 =>
      obtain ⟨x, rfl, e⟩ := st ha w0 w1 hm; rw [e]
      cases u with
      | nil => exact absurd rfl u0
      | cons c u => have : (c != 61) = true := by simpa [headIs] using u1
                    simp only [bind, Except.bind, pure, Except.pure, this, if_true]; rfl
    | leadE a w M A num ext u e ha w0 w1 hm hl =>
      obtain ⟨x, rfl, e'⟩ := st ha w0 w1 hm; rw [e']
      simp only [bind, Except.bind, pure, Except.pure, bne_self_eq_false, Bool.false_eq_true, if_false, List.drop_succ_cons, List.drop_zero]
      rw [lead_ok hl]; rfl
    | value a w M A num ext u C y R ha w0 w1 hm hl hv =>
      obtain ⟨x, rfl, e'⟩ := st ha w0 w1 hm; rw [e']
      simp only [bind, Except.bind, pure, Except.pure, bne_self_eq_false, Bool.false_eq_true, if_false, List.drop_succ_cons, List.drop_zero]
      rw [lead_ok hl]; simp only [Except.map]
      obtain ⟨nc, kn⟩ := (marks_ok hm a).2 _ _ _ _ _ rfl
      have := kn (EQ :: C)
      rw [show (a :: M) ++ [EQ] ++ C = (a :: M) ++ EQ :: C by simp]
      rw [value_ok hv this (by simp; omega) nc]
      cases R <;> simp [Except.map]
end PyLean.TextLibs.Email.Gp
