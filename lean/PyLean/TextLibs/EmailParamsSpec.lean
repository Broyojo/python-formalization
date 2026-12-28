import PyLean.TextLibs.EmailParams
import PyLean.TextLibs.EmailRefute

/-!
Properties of `MimeParameters.params` (Lib/email/_header_value_parser.py:755-827, CPython
3.15.2) and `MimeParameters.__str__` (:829-837), over parameters described by what `params`
reads of them (`PView`), and two refutations.
-/

namespace PyLean.TextLibs.Email

open PyLean.UnicodeObj

/-- What `params` reads of a parameter: an element whose type ends in `parameter`, whose first
element is an `Attribute` with `.value` `v` and `v.strip()` = `name` (:764-768), its
`section_number` (:694-697), `extended` and `param_value` (:699-711). -/
def PView (p : Tok) (name : Str) (sec : Nat) (ext : Bool) (pv : Option Str) : Prop :=
  ∃ c ty k0 ks ds a v, p = .node c ty (k0 :: ks) ds a ∧ endsW ty "parameter" = true ∧
    k0.ty = "attribute" ∧ k0.value = .ok v ∧ strip v = name ∧ sectionNumber p = sec ∧
    isExtended p = ext ∧ paramValue p = .ok pv

theorem group_view {p : Tok} {name : Str} {sec : Nat} {ext : Bool} {pv : Option Str}
    (h : PView p name sec ext pv) (ts : List Tok) (i : Nat) (acc : List (Str × List (Nat × Nat))) :
    groupLoop (p :: ts) i acc = groupLoop ts (i + 1)
      (if acc.any (·.1 == name) then
        acc.map (fun q => if q.1 == name then (q.1, q.2 ++ [(sec, i)]) else q)
       else acc ++ [(name, [(sec, i)])]) := by
  obtain ⟨c, ty, k0, ks, ds, a, v, rfl, hty, hk, hv, hn, hs, -, -⟩ := h
  subst hn
  rw [← hs]
  have hty' : endsW (Tok.node c ty (k0 :: ks) ds a).ty "parameter" = true := hty
  simp [groupLoop, hty', hk, hv, bind, Except.bind, pure, Except.pure]
  all_goals rfl

theorem group_skip {t : Tok} (h : endsW t.ty "parameter" = false) (ts : List Tok) (i : Nat)
    (acc : List (Str × List (Nat × Nat))) : groupLoop (t :: ts) i acc = groupLoop ts (i + 1) acc := by
  simp [groupLoop, h]

theorem view_node {p : Tok} {name : Str} {sec : Nat} {ext : Bool} {pv : Option Str}
    (h : PView p name sec ext pv) : ∃ c ty ks ds a, p = .node c ty ks ds a := by
  obtain ⟨c, ty, k0, ks, ds, a, _, rfl, -⟩ := h
  exact ⟨c, ty, k0 :: ks, ds, a, rfl⟩

/-- A single extended section decodes, as :802-824 do it: `none` from `unquoteToBytes` is the
latin-1 path. -/
theorem decodeExt_some (cfg : Cfg) (cs v : Str) :
    decodeExt cfg cs (some v) =
      match utf8Enc v with
      | none => .ok (unquoteLatin1 v, false)
      | some bs =>
        match cfg.codec cs (pctDecode bs) with
        | .ok s => .ok (s, s.any isSurr)
        | .caught => .ok (asciiSE (pctDecode bs), (asciiSE (pctDecode bs)).any isSurr)
        | .raise c m => .error (.decRaise c m) := by
  rcases h : utf8Enc v with _ | bs
  · simp [decodeExt, unquoteToBytes, h, pure, Except.pure]
  · simp only [decodeExt, unquoteToBytes, h, Option.map_some]
    cases cfg.codec cs (pctDecode bs) <;> rfl

/-- `MimeParameters.params` keeps the promises of its comments (:757-761, :776-778: "the
RFC 2231 pieces can come in any order", "we output them in the order that we first see a given
name", "ignore duplicate parameters ... ignore gaps") and decodes as :802-824 do; for every
`_ew.decode` and codec (`cfg`), every `MimeParameters`-like node (any class, type, defects,
attributes) and parameters described by `PView`:
1. one unencoded section 0: `(name, param_value)`, the tree unchanged;
2. one extended section 0 (`name*=charset'lang'value`) whose value encodes in UTF-8: the codec's
   text for `charset` (of that parameter) and the percent-decoded bytes, with an
   `UndecodableBytesDefect` on the parameter iff the text holds a surrogate; a caught codec error
   (`LookupError`, `UnicodeEncodeError`) gives the bytes as `us-ascii` with `surrogateescape`
   (the defect iff a byte is >= 0x80); any other codec exception propagates and nothing is
   yielded; a value holding a surrogate is `unquote(value, encoding='latin-1')`, no defect;
3. two unencoded parameters of one name, both section 0: the first's value, and
   'duplicate parameter name; duplicate(s) ignored' on the second (:779-783);
4. unencoded sections 0 and 1: their values joined (RFC 2231 continuations);
5. extended sections given as 1 then 0: decoded in section order, both with the charset of
   section 0, and joined ("any order");
6. extended sections 0 and 2 (a gap): joined, with 'inconsistent RFC2231 parameter numbering'
   on section 2 (:797-799);
7. one unencoded section k != 0: the value is '' and the parameter gets 'duplicate parameter
   name; duplicate ignored' (:793-796);
8. two names: both, in order of first appearance;
9. an element whose type does not end in `parameter` (a ';' separator) is skipped (:764-765);
10. `__str__` (:829-837): ` name="value"` (quote_string), ` name` for an empty value, and the
   generator's exception propagates. -/
def MimeParametersSpec : Prop :=
  -- 1
  (∀ (cfg : Cfg) (c0 : LC) (ty0 : String) (ds0 : List Defect) (a0 : List (String × AV)) (p : Tok)
      (name pv : Str),
    PView p name 0 false (some pv) →
    mimeParams cfg (.node c0 ty0 [p] ds0 a0) = ([(name, pv)], none, .node c0 ty0 [p] ds0 a0)) ∧
  -- 2
  (∀ (cfg : Cfg) (c0 : LC) (ty0 : String) (ds0 : List Defect) (a0 : List (String × AV)) (p : Tok)
      (name pv : Str) (bs : List Nat) (s : Str),
    PView p name 0 true (some pv) → utf8Enc pv = some bs →
    cfg.codec (charsetOfP p) (pctDecode bs) = .ok s →
    mimeParams cfg (.node c0 ty0 [p] ds0 a0) =
      ([(name, s)], none, .node c0 ty0 [if s.any isSurr then p.addDefect undecodableD else p] ds0 a0)) ∧
  (∀ (cfg : Cfg) (c0 : LC) (ty0 : String) (ds0 : List Defect) (a0 : List (String × AV)) (p : Tok)
      (name pv : Str) (bs : List Nat),
    PView p name 0 true (some pv) → utf8Enc pv = some bs →
    cfg.codec (charsetOfP p) (pctDecode bs) = .caught →
    mimeParams cfg (.node c0 ty0 [p] ds0 a0) =
      ([(name, asciiSE (pctDecode bs))], none,
        .node c0 ty0 [if (asciiSE (pctDecode bs)).any isSurr then p.addDefect undecodableD else p] ds0 a0)) ∧
  (∀ (cfg : Cfg) (c0 : LC) (ty0 : String) (ds0 : List Defect) (a0 : List (String × AV)) (p : Tok)
      (name pv : Str) (bs : List Nat) (c : String) (m : Str),
    PView p name 0 true (some pv) → utf8Enc pv = some bs →
    cfg.codec (charsetOfP p) (pctDecode bs) = .raise c m →
    mimeParams cfg (.node c0 ty0 [p] ds0 a0) = ([], some (.decRaise c m), .node c0 ty0 [p] ds0 a0)) ∧
  (∀ (cfg : Cfg) (c0 : LC) (ty0 : String) (ds0 : List Defect) (a0 : List (String × AV)) (p : Tok)
      (name pv : Str),
    PView p name 0 true (some pv) → utf8Enc pv = none →
    mimeParams cfg (.node c0 ty0 [p] ds0 a0) =
      ([(name, unquoteLatin1 pv)], none, .node c0 ty0 [p] ds0 a0)) ∧
  -- 3
  (∀ (cfg : Cfg) (c0 : LC) (ty0 : String) (ds0 : List Defect) (a0 : List (String × AV)) (p q : Tok)
      (name pv : Str) (e : Bool) (pq : Option Str),
    PView p name 0 false (some pv) → PView q name 0 e pq →
    mimeParams cfg (.node c0 ty0 [p, q] ds0 a0) =
      ([(name, pv)], none, .node c0 ty0 [p, q.addDefect dupsIgnored] ds0 a0)) ∧
  -- 4
  (∀ (cfg : Cfg) (c0 : LC) (ty0 : String) (ds0 : List Defect) (a0 : List (String × AV)) (p q : Tok)
      (name pv qv : Str),
    PView p name 0 false (some pv) → PView q name 1 false (some qv) →
    mimeParams cfg (.node c0 ty0 [p, q] ds0 a0) = ([(name, pv ++ qv)], none, .node c0 ty0 [p, q] ds0 a0)) ∧
  -- 5
  (∀ (cfg : Cfg) (c0 : LC) (ty0 : String) (ds0 : List Defect) (a0 : List (String × AV)) (p q : Tok)
      (name pv qv : Str) (bp bq : List Nat) (sp sq : Str),
    PView q name 1 true (some qv) → PView p name 0 true (some pv) →
    utf8Enc pv = some bp → utf8Enc qv = some bq →
    cfg.codec (charsetOfP p) (pctDecode bp) = .ok sp → cfg.codec (charsetOfP p) (pctDecode bq) = .ok sq →
    sp.any isSurr = false → sq.any isSurr = false →
    mimeParams cfg (.node c0 ty0 [q, p] ds0 a0) = ([(name, sp ++ sq)], none, .node c0 ty0 [q, p] ds0 a0)) ∧
  -- 6
  (∀ (cfg : Cfg) (c0 : LC) (ty0 : String) (ds0 : List Defect) (a0 : List (String × AV)) (p q : Tok)
      (name pv qv : Str) (bp bq : List Nat) (sp sq : Str),
    PView p name 0 true (some pv) → PView q name 2 true (some qv) →
    utf8Enc pv = some bp → utf8Enc qv = some bq →
    cfg.codec (charsetOfP p) (pctDecode bp) = .ok sp → cfg.codec (charsetOfP p) (pctDecode bq) = .ok sq →
    sp.any isSurr = false → sq.any isSurr = false →
    mimeParams cfg (.node c0 ty0 [p, q] ds0 a0) =
      ([(name, sp ++ sq)], none, .node c0 ty0 [p, q.addDefect inconsistentNum] ds0 a0)) ∧
  -- 7
  (∀ (cfg : Cfg) (c0 : LC) (ty0 : String) (ds0 : List Defect) (a0 : List (String × AV)) (p : Tok)
      (name : Str) (k : Nat) (pv : Option Str),
    PView p name k false pv → k ≠ 0 →
    mimeParams cfg (.node c0 ty0 [p] ds0 a0) = ([(name, [])], none, .node c0 ty0 [p.addDefect dupIgnored] ds0 a0)) ∧
  -- 8
  (∀ (cfg : Cfg) (c0 : LC) (ty0 : String) (ds0 : List Defect) (a0 : List (String × AV)) (p q : Tok)
      (n1 n2 v1 v2 : Str),
    PView p n1 0 false (some v1) → PView q n2 0 false (some v2) → n1 ≠ n2 →
    mimeParams cfg (.node c0 ty0 [p, q] ds0 a0) = ([(n1, v1), (n2, v2)], none, .node c0 ty0 [p, q] ds0 a0)) ∧
  -- 9
  (∀ (cfg : Cfg) (c0 : LC) (ty0 : String) (ds0 : List Defect) (a0 : List (String × AV)) (t p : Tok)
      (name pv : Str),
    endsW t.ty "parameter" = false → PView p name 0 false (some pv) →
    mimeParams cfg (.node c0 ty0 [t, p] ds0 a0) = ([(name, pv)], none, .node c0 ty0 [t, p] ds0 a0)) ∧
  -- 10
  (∀ (cfg : Cfg) (c0 : LC) (ty0 : String) (ds0 : List Defect) (a0 : List (String × AV)) (p : Tok)
      (name pv : Str),
    PView p name 0 false (some pv) →
    mimeParamsStr cfg (.node c0 ty0 [p] ds0 a0) =
      .ok (if name = [] ∧ pv = [] then [] else [32] ++ (if pv.isEmpty then name else name ++ [61] ++ quoteString pv))) ∧
  (∀ (cfg : Cfg) (c0 : LC) (ty0 : String) (ds0 : List Defect) (a0 : List (String × AV)) (p : Tok)
      (name pv : Str) (bs : List Nat) (c : String) (m : Str),
    PView p name 0 true (some pv) → utf8Enc pv = some bs →
    cfg.codec (charsetOfP p) (pctDecode bs) = .raise c m →
    mimeParamsStr cfg (.node c0 ty0 [p] ds0 a0) = .error (.decRaise c m))

/-- `p.addDefect d` keeps what `params` reads. -/
theorem view_addDefect {p : Tok} {name : Str} {sec : Nat} {ext : Bool} {pv : Option Str}
    (h : PView p name sec ext pv) (d : Defect) : PView (p.addDefect d) name sec ext pv := by
  obtain ⟨c, ty, k0, ks, ds, a, v, rfl, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨c, ty, k0, ks, ds ++ [d], a, v, rfl, h1, h2, h3, h4, h5, h6, h7⟩

theorem view_parts {p : Tok} {name : Str} {sec : Nat} {ext : Bool} {pv : Option Str}
    (h : PView p name sec ext pv) : isExtended p = ext ∧ paramValue p = .ok pv := by
  obtain ⟨_, _, _, _, _, _, _, -, -, -, -, -, -, h6, h7⟩ := h
  exact ⟨h6, h7⟩

theorem mimeParametersSpec_proven : MimeParametersSpec := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- 1
  · intro cfg c0 ty0 ds0 a0 p name pv h
    obtain ⟨he, hp⟩ := view_parts h
    simp [mimeParams, Tok.kids, group_view h, groupLoop, namesLoop, nameValue, sortParts, insByKey,
      partsLoop, he, hp, joinParts, Tok.setKids, pure, Except.pure, Except.bind]
  -- 2
  · intro cfg c0 ty0 ds0 a0 p name pv bs s h hb hc
    obtain ⟨he, hp⟩ := view_parts h
    obtain ⟨c, ty, ks, ds, a, rfl⟩ := view_node h
    simp [mimeParams, Tok.kids, group_view h, groupLoop, namesLoop, nameValue, sortParts, insByKey,
      partsLoop, he, hp, joinParts, Tok.setKids, pure, Except.pure, Except.bind, decodeExt_some, hb, hc, addDefectAt]
    split <;> simp_all
  · intro cfg c0 ty0 ds0 a0 p name pv bs h hb hc
    obtain ⟨he, hp⟩ := view_parts h
    obtain ⟨c, ty, ks, ds, a, rfl⟩ := view_node h
    simp [mimeParams, Tok.kids, group_view h, groupLoop, namesLoop, nameValue, sortParts, insByKey,
      partsLoop, he, hp, joinParts, Tok.setKids, pure, Except.pure, Except.bind, decodeExt_some, hb, hc, addDefectAt]
    split <;> simp_all
  · intro cfg c0 ty0 ds0 a0 p name pv bs c m h hb hc
    obtain ⟨he, hp⟩ := view_parts h
    simp [mimeParams, Tok.kids, group_view h, groupLoop, namesLoop, nameValue, sortParts, insByKey,
      partsLoop, he, hp, joinParts, Tok.setKids, pure, Except.pure, Except.bind, decodeExt_some, hb, hc]
  · intro cfg c0 ty0 ds0 a0 p name pv h hb
    obtain ⟨he, hp⟩ := view_parts h
    simp [mimeParams, Tok.kids, group_view h, groupLoop, namesLoop, nameValue, sortParts, insByKey,
      partsLoop, he, hp, joinParts, Tok.setKids, pure, Except.pure, Except.bind, decodeExt_some, hb]
  -- 3
  · intro cfg c0 ty0 ds0 a0 p q name pv e pq h hq
    obtain ⟨he, hp⟩ := view_parts h
    have hg : groupLoop [p, q] 0 [] = .ok [(name, [(0, 0), (0, 1)])] := by
      rw [group_view h, group_view hq]; simp [groupLoop, pure, Except.pure]
    simp [mimeParams, Tok.kids, hg, namesLoop, nameValue, sortParts, insByKey, partsLoop, joinParts, Tok.setKids, pure, Except.pure, Except.bind, List.findIdx?_cons, he, hp, addDefectAt]
  -- 4
  · intro cfg c0 ty0 ds0 a0 p q name pv qv h hq
    obtain ⟨he, hp⟩ := view_parts h
    obtain ⟨he', hp'⟩ := view_parts hq
    have hg : groupLoop [p, q] 0 [] = .ok [(name, [(0, 0), (1, 1)])] := by
      rw [group_view h, group_view hq]; simp [groupLoop, pure, Except.pure]
    simp [mimeParams, Tok.kids, hg, namesLoop, nameValue, sortParts, insByKey, partsLoop, joinParts, Tok.setKids, pure, Except.pure, Except.bind, List.findIdx?_cons, he, hp, he', hp']
  -- 5
  · intro cfg c0 ty0 ds0 a0 p q name pv qv bp bq sp sq hq h hbp hbq hcp hcq hsp hsq
    obtain ⟨he, hp⟩ := view_parts h
    obtain ⟨he', hp'⟩ := view_parts hq
    have hg : groupLoop [q, p] 0 [] = .ok [(name, [(1, 0), (0, 1)])] := by
      rw [group_view hq, group_view h]; simp [groupLoop, pure, Except.pure]
    simp [mimeParams, Tok.kids, hg, namesLoop, nameValue, sortParts, insByKey, partsLoop, joinParts, Tok.setKids, pure, Except.pure, Except.bind, List.findIdx?_cons, he, hp, he', hp', decodeExt_some, hbp, hbq, hcp, hcq, hsp, hsq]
  -- 6
  · intro cfg c0 ty0 ds0 a0 p q name pv qv bp bq sp sq h hq hbp hbq hcp hcq hsp hsq
    obtain ⟨he, hp⟩ := view_parts h
    obtain ⟨he', hp'⟩ := view_parts hq
    have hg : groupLoop [p, q] 0 [] = .ok [(name, [(0, 0), (2, 1)])] := by
      rw [group_view h, group_view hq]; simp [groupLoop, pure, Except.pure]
    simp [mimeParams, Tok.kids, hg, namesLoop, nameValue, sortParts, insByKey, partsLoop, joinParts, Tok.setKids, pure, Except.pure, Except.bind, List.findIdx?_cons, he, hp, he', hp', decodeExt_some, hbp, hbq, hcp, hcq, hsp, hsq, addDefectAt]
  -- 7
  · intro cfg c0 ty0 ds0 a0 p name k pv h hk
    obtain ⟨he, hp⟩ := view_parts h
    have hg : groupLoop [p] 0 [] = .ok [(name, [(k, 0)])] := by
      rw [group_view h]; simp [groupLoop, pure, Except.pure]
    simp [mimeParams, Tok.kids, hg, namesLoop, nameValue, sortParts, insByKey, partsLoop, joinParts, Tok.setKids, pure, Except.pure, Except.bind, List.findIdx?_cons, he, hp, addDefectAt, hk]
  -- 8
  · intro cfg c0 ty0 ds0 a0 p q n1 n2 v1 v2 h hq hn
    obtain ⟨he, hp⟩ := view_parts h
    obtain ⟨he', hp'⟩ := view_parts hq
    have hg : groupLoop [p, q] 0 [] = .ok [(n1, [(0, 0)]), (n2, [(0, 1)])] := by
      rw [group_view h, group_view hq]; simp [groupLoop, pure, Except.pure, Ne.symm hn, hn]
    simp [mimeParams, Tok.kids, hg, namesLoop, nameValue, sortParts, insByKey, partsLoop, joinParts, Tok.setKids, pure, Except.pure, Except.bind, List.findIdx?_cons, he, hp, he', hp']
  -- 9
  · intro cfg c0 ty0 ds0 a0 t p name pv ht h
    obtain ⟨he, hp⟩ := view_parts h
    have hg : groupLoop [t, p] 0 [] = .ok [(name, [(0, 1)])] := by
      rw [group_skip ht, group_view h]; simp [groupLoop, pure, Except.pure]
    simp [mimeParams, Tok.kids, hg, namesLoop, nameValue, sortParts, insByKey, partsLoop, joinParts, Tok.setKids, pure, Except.pure, Except.bind, List.findIdx?_cons, he, hp]
  -- 10
  · intro cfg c0 ty0 ds0 a0 p name pv h
    obtain ⟨he, hp⟩ := view_parts h
    simp [mimeParamsStr, mimeParams, Tok.kids, group_view h, groupLoop, namesLoop, nameValue,
      sortParts, insByKey, partsLoop, he, hp, joinParts, Tok.setKids, pure, Except.pure, Except.bind]
    by_cases hpv : pv = [] <;> simp [hpv]
  · intro cfg c0 ty0 ds0 a0 p name pv bs c m h hb hc
    obtain ⟨he, hp⟩ := view_parts h
    simp [mimeParamsStr, mimeParams, Tok.kids, group_view h, groupLoop, namesLoop, nameValue,
      sortParts, insByKey, partsLoop, he, hp, joinParts, Tok.setKids, pure, Except.pure, Except.bind, decodeExt_some, hb, hc]
    rfl

/-! ## Runs through the parser -/

/-- `list(parse_mime_parameters(v).params)`. -/
def paramsOf (cfg : Cfg) (v : Str) : Option (List (Str × Str) × Option EExc) :=
  match parseMimeParameters cfg 200 v with
  | .ok mp => let (o, e, _) := mimeParams cfg mp; some (o, e)
  | .error _ => none

/-- Checked on 3.15.2: `a*1=x; a*0=y` -> [('a', 'yx')]; `a=1; a=2` -> [('a', '1')];
`a*0*=us-ascii''%41; a*1*=%42` -> [('a', 'AB')] (codec us-ascii as CPython's). -/
theorem params_runs :
    paramsOf cfgCaught (S "a*1=x; a*0=y") = some ([(S "a", S "yx")], none) ∧
    paramsOf cfgCaught (S "a=1; a=2") = some ([(S "a", S "1")], none) ∧
    paramsOf { cfgCaught with codec := fun _ bs => .ok bs } (S "a*0*=us-ascii''%41; a*1*=%42") =
      some ([(S "a", S "AB")], none) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ## Refutations -/

/-- "The parser should not, insofar as practical, raise any errors. Defects should be added to
the list instead." (headerregistry.py:169-174, the contract of every `value_parser`). For every
`_ew.decode` and every codec that raises only what :817 catches, `list(mp.params)` of what
`parse_mime_parameters` returns raises nothing. -/
def MimeParamsNoRaise : Prop :=
  ∀ (cfg : Cfg) (n : Nat) (v : Str) (mp : Tok), DecSafe cfg → (∀ cs bs c m, cfg.codec cs bs ≠ .raise c m) →
    parseMimeParameters cfg n v = .ok mp → (mimeParams cfg mp).2.1 = none

/-- `a*="''"`: the quoted extended value has the charset and language delimiters and nothing
after them, so `get_parameter` builds an empty `Value` (:2614-2624); `param_value` hands it to
`Value.stripped_value`, whose `self[0]` (:741) raises `IndexError`. -/
theorem params_emptyQuoted :
    (mimeParams cfgCaught ((parseMimeParameters cfgCaught 100 (S "a*=\"''\"")).toOption.getD default)).2.1 =
      some listIndexError ∧
    (parseMimeParameters cfgCaught 100 (S "a*=\"''\"")).toOption.isSome = true := by
  constructor <;> decide +kernel

theorem mimeParamsNoRaise_refuted : ¬ MimeParamsNoRaise := by
  intro h
  obtain ⟨h1, h2⟩ := params_emptyQuoted
  cases hp : parseMimeParameters cfgCaught 100 (S "a*=\"''\"") with
  | error e => rw [hp] at h2; cases h2
  | ok mp =>
    have := h cfgCaught 100 _ mp cfgCaught_safe (by intro cs bs c m hc; cases hc) hp
    rw [hp] at h1
    simp only [Except.toOption, Option.getD_some] at h1
    rw [this] at h1
    cases h1

/-- The fallback of :817-822 and the defect of :823-824 make an undecodable value a defect,
not an exception ("there should really be a custom defect for unknown character set"): for every
`_ew.decode` and every codec, `list(mp.params)` of what `parse_mime_parameters` returns raises
nothing. -/
def MimeParamsCodecNoRaise : Prop :=
  ∀ (cfg : Cfg) (n : Nat) (v : Str) (mp : Tok), DecSafe cfg →
    parseMimeParameters cfg n v = .ok mp → (mimeParams cfg mp).2.1 = none

set_option quotPrecheck false in
/-- CPython's `utf-16` codec on `b'a'`: `b'a'.decode('utf-16', 'surrogateescape')` raises
`UnicodeDecodeError: 'utf-16-le' codec can't decode byte 0x61 in position 0: truncated data`
(surrogateescape cannot replace a byte below 0x80); every other call is a caught error here.
A notation rather than a `def`: the kernel check of `params_utf16` stalls on the `def`.
`params_utf16` states the one codec call this input makes (`charset`, bytes) = (`utf-16`, `b'a'`)
and its CPython outcome, and that `_ew.decode` is safe; the refutation uses nothing else. -/
local notation "cfgUtf16" => ({ cfgCaught with codec := fun cs bs => if cs == S "utf-16" && bs == [97] then .raise "UnicodeDecodeError" (S "'utf-16-le' codec can't decode byte 0x61 in position 0: truncated data") else .caught } : Cfg)

theorem params_utf16 :
    ∃ cfg : Cfg, DecSafe cfg ∧ cfg.codec (S "utf-16") [97] = .raise "UnicodeDecodeError"
        (S "'utf-16-le' codec can't decode byte 0x61 in position 0: truncated data") ∧
      (mimeParams cfg ((parseMimeParameters cfg 100 (S "a*=utf-16''a")).toOption.getD default)).2.1 =
        some (.decRaise "UnicodeDecodeError"
          (S "'utf-16-le' codec can't decode byte 0x61 in position 0: truncated data")) ∧
      (parseMimeParameters cfg 100 (S "a*=utf-16''a")).toOption.isSome = true := by
  refine ⟨cfgUtf16, fun s c m => cfgCaught_safe s c m, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem mimeParamsCodecNoRaise_refuted : ¬ MimeParamsCodecNoRaise := by
  intro h
  obtain ⟨cfg, hs, -, h1, h2⟩ := params_utf16
  cases hp : parseMimeParameters cfg 100 (S "a*=utf-16''a") with
  | error e => rw [hp] at h2; cases h2
  | ok mp =>
    have := h cfg 100 _ mp hs hp
    rw [hp] at h1
    simp only [Except.toOption, Option.getD_some] at h1
    rw [this] at h1
    cases h1

end PyLean.TextLibs.Email
