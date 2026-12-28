import PyLean.TextLibs.Em.HvType
import PyLean.TextLibs.EmailParamsGen
import PyLean.UnicodeObj.CodecProps

/-! `ParameterizedMIMEHeader.parse` (Lib/email/headerregistry.py:444-455) with the value parsers of Content-Type and Content-Disposition

The parameters are read twice, by `str(parse_tree)` and then by the loop over `parse_tree.params`; each time defects are added to the parameters. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Email

open PyLean.UnicodeObj (utf8Encode utf8Decode)

/-! ### The body -/
def pyE : Py Str → EPy Str
  | .ok s => .ok s
  | .error (.named c m) => .error (.decRaise c (S m))
  | .error _ => .error .fuel
/-- `utils._sanitize`, Lib/email/utils.py:60-66 -/
def san (s : Str) : EPy Str := pyE (do utf8Decode (← utf8Encode s .surrogateescape) .replace)
def isMp : Tok → Bool | .node .mimeParameters .. => true | _ => false
/-- The text of a MimeParameters with these pairs, _header_value_parser.py:830-837 -/
def mpText (o : List (Str × Str)) : Str :=
  let ps := o.map (fun (n, v) => if v.isEmpty then n else n ++ [61] ++ quoteString v)
  let j := (ps.intersperse (S "; ")).flatten
  if j.isEmpty then [] else [32] ++ j
/-- `''.join(str(x) for x in self)`; the text of a MimeParameters reads its params, which adds defects to its elements -/
def strKids (cfg : Cfg) : List Tok → List Tok × EPy Str
  | [] => ([], .ok [])
  | t :: ts =>
    if isMp t = true then
      match (mimeParams cfg t).2.1 with
      | some e => ((mimeParams cfg t).2.2 :: ts, .error e)
      | none => ((mimeParams cfg t).2.2 :: (strKids cfg ts).1, (strKids cfg ts).2.map (mpText (mimeParams cfg t).1 ++ ·))
    else (t :: (strKids cfg ts).1, (strKids cfg ts).2.map (t.str ++ ·))
/-- `d[k] = v` -/
def put (d : List (Str × Str)) (k v : Str) : List (Str × Str) :=
  if d.any (·.1 == k) = true then d.map (fun x => if x.1 == k then (k, v) else x) else d ++ [(k, v)]
/-- `{_sanitize(name).lower(): _sanitize(value) for name, value in mp.params}`: the generator goes on only when the pair before is stored, _header_value_parser.py:772-827 -/
def dictLoop (cfg : Cfg) : List (Str × List (Nat × Nat)) → List Tok → List (Str × Str) → List Tok × EPy (List (Str × Str))
  | [], ks, d => (ks, .ok d)
  | (name, parts) :: gs, ks, d => match nameValue cfg parts ks with
    | (ks', .error e) => (ks', .error e)
    | (ks', .ok v) => match san name with
      | .error e => (ks', .error e)
      | .ok a => match san v with
        | .error e => (ks', .error e)
        | .ok b => dictLoop cfg gs ks' (put d (lower a) b)
def dictMp (cfg : Cfg) (mp : Tok) : Tok × EPy (List (Str × Str)) :=
  match groupLoop mp.kids 0 [] with
  | .error e => (mp, .error e)
  | .ok gs => (mp.setKids (dictLoop cfg gs mp.kids []).1, (dictLoop cfg gs mp.kids []).2)
/-- `for token in reversed(self): if token.token_type == 'mime-parameters': return token.params`, :846-851, and what f does with it -/
def lastMp {α : Type} (f : Tok → Tok × α) : List Tok → Option (List Tok × α)
  | [] => none
  | t :: ts => match lastMp f ts with
    | some (ts', r) => some (t :: ts', r)
    | none => if t.ty = "mime-parameters" then some ((f t).1 :: ts, (f t).2) else none
/-- `ParameterizedMIMEHeader.parse` with the value parser p. `params` is a generator or `{}`, never None. -/
def paramParse (p : Cfg → Nat → Str → EPy Tok) (cfg : Cfg) (n : Nat) (v : Str) (d0 : List Defect) : Kw :=
  match p cfg n v with
  | .error e => ([("defects", .defs d0)], some e)
  | .ok t =>
    let r := strKids cfg t.kids
    let t := t.setKids r.1
    match r.2 with
    | .error e => ([("defects", .defs d0), ("parse_tree", .tree t)], some e)
    | .ok s =>
      let base (t' : Tok) : List (String × KV) := [("defects", .defs (d0 ++ t.allDefects)), ("parse_tree", .tree t'), ("decoded", .text s)]
      match lastMp (dictMp cfg) t.kids with
      | none => (base t ++ [("params", .pairs [])], none)
      | some (ks, .ok d) => (base (t.setKids ks) ++ [("params", .pairs d)], none)
      | some (ks, .error e) => (base (t.setKids ks), some e)

/-! ### The law -/
def NoMp (ks : List Tok) : Prop := ∀ k ∈ ks, isMp k = false ∧ k.ty ≠ "mime-parameters"
/-- A token without its own defects -/
def er : Tok → Tok
  | .term c s t _ => .term c s t []
  | .node c t ks _ a => .node c t ks [] a
/-- m is mp, but for the defects of its elements -/
def SameBut (mp m : Tok) : Prop := ∃ ks, m = mp.setKids ks ∧ ks.map er = mp.kids.map er
/-- Lists of one length whose elements are related one by one -/
inductive All2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : All2 R [] []
  | cons {a b l m} : R a b → All2 R l m → All2 R (a :: l) (b :: m)
/-- The pairs with both texts made clean, and the name in lower case -/
def Cleaned : List (Str × Str) → List (Str × Str) → Prop := All2 fun x q => (∃ a, san x.1 = .ok a ∧ q.1 = lower a) ∧ san x.2 = .ok q.2
/-- What stops at a pair: its name, or else its value, has a surrogate that stands for no byte -/
def Bad (x : Str × Str) (e : EExc) : Prop := san x.1 = .error e ∨ (∃ a, san x.1 = .ok a) ∧ san x.2 = .error e
/-- d is the dict of the pairs qs: each name once, where it first stands, with the value of the last pair that has it -/
def DictOf (qs d : List (Str × Str)) : Prop :=
  d.map (·.1) = firstNames (qs.map (·.1)) ∧ ∀ y ∈ d, ∃ pre post, qs = pre ++ y :: post ∧ ∀ z ∈ post, z.1 ≠ y.1
def ParamLaw (f : (Cfg → Nat → Str → EPy Tok) → Cfg → Nat → Str → List Defect → Kw) : Prop :=
  ∀ p, (p = parseContentTypeHeader ∨ p = parseContentDispositionHeader) → ∀ cfg n v d0,
  (∀ e, p cfg n v = .error e → f p cfg n v d0 = ([("defects", .defs d0)], some e)) ∧
  (∀ t, p cfg n v = .ok t →
    (NoMp t.kids ∧ f p cfg n v d0 = ([("defects", .defs (d0 ++ t.allDefects)), ("parse_tree", .tree t), ("decoded", .text (strs t.kids)), ("params", .pairs [])], none)) ∨
    ∃ c ty K ds a mp, let tree (m : Tok) : Tok := .node c ty (K ++ [Ct.SEP, m]) ds a
      t = tree mp ∧ NoMp K ∧ isMp mp = true ∧
      (∀ ps e m1, mimeParams cfg mp = (ps, some e, m1) → f p cfg n v d0 = ([("defects", .defs d0), ("parse_tree", .tree (tree m1))], some e)) ∧
      (∀ ps m1, mimeParams cfg mp = (ps, none, m1) →
        let base (m : Tok) : List (String × KV) := [("defects", .defs (d0 ++ (tree m1).allDefects)), ("parse_tree", .tree (tree m)), ("decoded", .text (strs K ++ [59] ++ mpText ps))]
        (∃ qs d, Cleaned ps qs ∧ DictOf qs d ∧ f p cfg n v d0 = (base (mimeParams cfg m1).2.2 ++ [("params", .pairs d)], none)) ∨
        (∃ pre x post e m, ps = pre ++ x :: post ∧ (∃ qs, Cleaned pre qs) ∧ Bad x e ∧ SameBut mp m ∧ f p cfg n v d0 = (base m, some e))))

/-! ### The defects of the elements decide nothing in the parameters -/
theorem er_ty (t : Tok) : (er t).ty = t.ty := by cases t <;> rfl
theorem er_ext (t : Tok) : isExtended (er t) = isExtended t := by cases t <;> rfl
theorem er_cs (t : Tok) : charsetOfP (er t) = charsetOfP t := by cases t <;> rfl
theorem er_pv (t : Tok) : paramValue (er t) = paramValue t := by cases t <;> rfl
theorem er_sec (t : Tok) : sectionNumber (er t) = sectionNumber t := by cases t <;> rfl
theorem er_add (d : Defect) (t : Tok) : er (t.addDefect d) = er t := by cases t <;> rfl
theorem er_at (d : Defect) : ∀ (ks : List Tok) (i : Nat), (addDefectAt i d ks).map er = ks.map er
  | [], i => by simp [addDefectAt]
  | t :: ts, 0 => by simp [addDefectAt, er_add]
  | t :: ts, i + 1 => by have := er_at d ts i; simpa [addDefectAt] using this
theorem er_get : ∀ (ks ks' : List Tok) (i : Nat), ks.map er = ks'.map er → er (ks.getD i default) = er (ks'.getD i default)
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | a :: as, b :: bs, 0, h => by simpa using (List.cons.inj h).1
  | a :: as, b :: bs, i + 1, h => by simpa using er_get as bs i (List.cons.inj h).2
theorem group_er : ∀ (ks ks' : List Tok) (i : Nat) (acc : List (Str × List (Nat × Nat))), ks.map er = ks'.map er → groupLoop ks i acc = groupLoop ks' i acc
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by cases h
  | _ :: _, [], _, _, h => by cases h
  | a :: as, b :: bs, i, acc, h => by
    obtain ⟨h1, h2⟩ := List.cons.inj h
    have ih := fun i acc => group_er as bs i acc h2
    have e1 := congrArg Tok.ty h1; rw [er_ty, er_ty] at e1
    have e2 := congrArg sectionNumber h1; rw [er_sec, er_sec] at e2
    cases a with
    | term c s t ds => cases b with
      | node => cases h1
      | term c' s' t' ds' => cases h1; unfold groupLoop; simp only [ih, Tok.ty]; rfl
    | node c t ks ds at_ => cases b with
      | term => cases h1
      | node c' t' ks' ds' at_' => cases h1; unfold groupLoop; simp only [ih, e2, Tok.ty]; cases ks <;> rfl
theorem parts_er (cfg : Cfg) (cs : Str) : ∀ (ps : List (Nat × Nat)) (ks ks' : List Tok) (i : Nat) (vs : List (Option Str)), ks.map er = ks'.map er →
    (partsLoop cfg cs ps ks i vs).2 = (partsLoop cfg cs ps ks' i vs).2 ∧ (partsLoop cfg cs ps ks i vs).1.map er = ks.map er
  | [], _, _, _, _, _ => ⟨rfl, rfl⟩
  | (sec, idx) :: ps, ks, ks', i, vs, h => by
    have g := er_get ks ks' idx h
    have e1 := congrArg isExtended g; rw [er_ext, er_ext] at e1
    have e2 := congrArg paramValue g; rw [er_pv, er_pv] at e2
    have key : ∀ (a a' : List Tok), a.map er = ks.map er → a'.map er = ks'.map er → a.map er = a'.map er := fun a a' x y => by rw [x, y, h]
    unfold partsLoop
    simp only [e1, e2]
    split
    · obtain ⟨p, q⟩ := parts_er cfg cs ps (addDefectAt idx dupIgnored ks) (addDefectAt idx dupIgnored ks') i vs (key _ _ (er_at _ _ _) (er_at _ _ _))
      exact ⟨p, q.trans (er_at _ _ _)⟩
    · have b : ∀ l : List Tok, (if (sec != i) = true then addDefectAt idx inconsistentNum l else l).map er = l.map er := fun l => by split; exact er_at _ _ _; rfl
      cases paramValue (ks'.getD idx default) with
      | error e => exact ⟨rfl, b ks⟩
      | ok pv =>
        dsimp only
        split
        · cases decodeExt cfg cs pv with
          | error e => exact ⟨rfl, b ks⟩
          | ok r =>
            obtain ⟨v, u⟩ := r
            dsimp only
            have b2 : ∀ l : List Tok, (if u = true then addDefectAt idx undecodableD (if (sec != i) = true then addDefectAt idx inconsistentNum l else l) else (if (sec != i) = true then addDefectAt idx inconsistentNum l else l)).map er = l.map er := fun l => by
              split
              · exact (er_at _ _ _).trans (b l)
              · exact b l
            obtain ⟨p, q⟩ := parts_er cfg cs ps _ _ (i + 1) (vs ++ [some v]) (key _ _ (b2 ks) (b2 ks'))
            exact ⟨p, q.trans (b2 ks)⟩
        · obtain ⟨p, q⟩ := parts_er cfg cs ps _ _ (i + 1) (vs ++ [pv]) (key _ _ (b ks) (b ks'))
          exact ⟨p, q.trans (b ks)⟩
theorem name_er (cfg : Cfg) (ps : List (Nat × Nat)) (ks ks' : List Tok) (h : ks.map er = ks'.map er) :
    (nameValue cfg ps ks).2 = (nameValue cfg ps ks').2 ∧ (nameValue cfg ps ks).1.map er = ks.map er := by
  have g := er_get ks ks' ((sortParts ps).headD (0, 0)).2 h
  have e1 := congrArg isExtended g; rw [er_ext, er_ext] at e1
  have e2 := congrArg charsetOfP g; rw [er_cs, er_cs] at e2
  unfold nameValue
  simp only [e1, e2]
  have plain := fun qs => parts_er cfg (charsetOfP (ks'.getD ((sortParts ps).headD (0, 0)).2 default)) qs ks ks' 0 [] h
  split
  · split
    · rename_i j _ _
      obtain ⟨p, q⟩ := parts_er cfg (charsetOfP (ks'.getD ((sortParts ps).headD (0, 0)).2 default)) ((sortParts ps).take 1) (addDefectAt j dupsIgnored ks) (addDefectAt j dupsIgnored ks') 0 [] (by rw [er_at, er_at, h])
      exact ⟨by dsimp only; rw [p], q.trans (er_at _ _ _)⟩
    · exact ⟨by dsimp only; rw [(plain _).1], (plain _).2⟩
  · exact ⟨by dsimp only; rw [(plain _).1], (plain _).2⟩
theorem names_er (cfg : Cfg) : ∀ (gs : List (Str × List (Nat × Nat))) (ks ks' : List Tok) (out : List (Str × Str)), ks.map er = ks'.map er →
    (namesLoop cfg gs ks out).1 = (namesLoop cfg gs ks' out).1 ∧ (namesLoop cfg gs ks out).2.1 = (namesLoop cfg gs ks' out).2.1 ∧ (namesLoop cfg gs ks out).2.2.map er = ks.map er
  | [], _, _, _, _ => ⟨rfl, rfl, rfl⟩
  | (name, parts) :: gs, ks, ks', out, h => by
    obtain ⟨p, q⟩ := name_er cfg parts ks ks' h
    obtain ⟨_, q'⟩ := name_er cfg parts ks' ks h.symm
    unfold namesLoop
    cases h1 : nameValue cfg parts ks with
    | mk k1 r1 => cases h2 : nameValue cfg parts ks' with
      | mk k2 r2 =>
        rw [h1] at p q; rw [h2] at p q'
        dsimp only at p q q'
        subst p
        cases r1 with
        | error e => exact ⟨rfl, rfl, q⟩
        | ok v =>
          obtain ⟨a, b, c⟩ := names_er cfg gs k1 k2 (out ++ [(name, v)]) (by rw [q, q', h])
          exact ⟨a, b, c.trans q⟩

/-! ### The dict -/
theorem dict_names (cfg : Cfg) : ∀ (gs : List (Str × List (Nat × Nat))) (ks : List Tok) (d out : List (Str × Str)), (namesLoop cfg gs ks out).2.1 = none →
    ∃ ps, (namesLoop cfg gs ks out).1 = out ++ ps ∧
      ((∃ qs, Cleaned ps qs ∧ dictLoop cfg gs ks d = ((namesLoop cfg gs ks out).2.2, .ok (qs.foldl (fun d q => put d q.1 q.2) d))) ∨
       (∃ pre x post e k', ps = pre ++ x :: post ∧ (∃ qs, Cleaned pre qs) ∧ Bad x e ∧ k'.map er = ks.map er ∧ dictLoop cfg gs ks d = (k', .error e)))
  | [], ks, d, out, _ => ⟨[], by simp [namesLoop], .inl ⟨[], All2.nil, rfl⟩⟩
  | (name, parts) :: gs, ks, d, out, h => by
    have q := (name_er cfg parts ks ks rfl).2
    unfold namesLoop at h ⊢
    unfold dictLoop
    cases h1 : nameValue cfg parts ks with
    | mk k1 r1 =>
      rw [h1] at h q
      cases r1 with
      | error e => cases h
      | ok v =>
        dsimp only at h q ⊢
        cases ha : san name with
        | error e =>
          obtain ⟨ps, e1, _⟩ := dict_names cfg gs k1 d (out ++ [(name, v)]) h
          exact ⟨(name, v) :: ps, by rw [e1]; simp, .inr ⟨[], (name, v), ps, e, k1, rfl, ⟨[], All2.nil⟩, .inl ha, q, rfl⟩⟩
        | ok a => cases hb : san v with
          | error e =>
            obtain ⟨ps, e1, _⟩ := dict_names cfg gs k1 d (out ++ [(name, v)]) h
            exact ⟨(name, v) :: ps, by rw [e1]; simp, .inr ⟨[], (name, v), ps, e, k1, rfl, ⟨[], All2.nil⟩, .inr ⟨⟨a, ha⟩, hb⟩, q, rfl⟩⟩
          | ok b =>
            obtain ⟨ps, e1, r⟩ := dict_names cfg gs k1 (put d (lower a) b) (out ++ [(name, v)]) h
            refine ⟨(name, v) :: ps, by rw [e1]; simp, ?_⟩
            rcases r with ⟨qs, c, e2⟩ | ⟨pre, x, post, e, k', e2, ⟨qs, c⟩, b', q', e3⟩
            · exact .inl ⟨(lower a, b) :: qs, All2.cons ⟨⟨a, ha, rfl⟩, hb⟩ c, e2⟩
            · exact .inr ⟨(name, v) :: pre, x, post, e, k', by rw [e2]; rfl, ⟨(lower a, b) :: qs, All2.cons ⟨⟨a, ha, rfl⟩, hb⟩ c⟩, b', q'.trans q, e3⟩
theorem any_key (k : Str) : ∀ d : List (Str × Str), d.any (·.1 == k) = (d.map (·.1)).contains k
  | [] => rfl
  | x :: d => by
    have : (x.1 == k) = (k == x.1) := BEq.comm
    rw [List.any_cons, any_key k d, List.map_cons, List.contains_cons, this]
theorem put_step (qs d : List (Str × Str)) (q : Str × Str) (h : DictOf qs d) : DictOf (qs ++ [q]) (put d q.1 q.2) := by
  obtain ⟨h1, h2⟩ := h
  have hc : d.any (·.1 == q.1) = (firstNames (qs.map (·.1))).contains q.1 := by
    rw [← h1]; exact any_key q.1 d
  have hf : firstNames ((qs ++ [q]).map (·.1)) = if (firstNames (qs.map (·.1))).contains q.1 then firstNames (qs.map (·.1)) else firstNames (qs.map (·.1)) ++ [q.1] := by
    simp [firstNames, List.foldl_append]
  have old : ∀ y ∈ d, y.1 ≠ q.1 → ∃ pre post, qs ++ [q] = pre ++ y :: post ∧ ∀ z ∈ post, z.1 ≠ y.1 := fun y hy hn => by
    obtain ⟨pre, post, e, hp⟩ := h2 y hy
    exact ⟨pre, post ++ [q], by rw [e]; simp, fun z hz => by
      rcases List.mem_append.1 hz with hz | hz
      · exact hp z hz
      · rw [List.mem_singleton.1 hz]; exact Ne.symm hn⟩
  have new : ∃ pre post, qs ++ [q] = pre ++ (q.1, q.2) :: post ∧ ∀ z ∈ post, z.1 ≠ q.1 := ⟨qs, [], rfl, by simp⟩
  unfold put DictOf
  rw [hf, hc]
  split
  · refine ⟨?_, fun y hy => ?_⟩
    · rw [← h1, List.map_map]
      apply List.map_congr_left
      intro x hx
      by_cases hq : x.1 = q.1 <;> simp [hq]
    · obtain ⟨x, hx, e⟩ := List.mem_map.1 hy
      by_cases hq : x.1 = q.1
      · simp [hq] at e; subst e; exact new
      · simp [hq] at e; subst e; exact old _ hx hq
  · rename_i hn
    refine ⟨by simp [h1], fun y hy => ?_⟩
    rcases List.mem_append.1 hy with hy | hy
    · refine old y hy fun e => hn ?_
      rw [← h1, ← e]; simp only [List.contains_iff_mem]; exact List.mem_map_of_mem hy
    · rw [List.mem_singleton.1 hy]; exact new
theorem put_all : ∀ (r qs d : List (Str × Str)), DictOf qs d → DictOf (qs ++ r) (r.foldl (fun d q => put d q.1 q.2) d)
  | [], qs, d, h => by simpa using h
  | q :: r, qs, d, h => by have := put_all r (qs ++ [q]) _ (put_step qs d q h); simpa using this

/-! ### The trees that the two parsers make -/
def IsN (c : LC) (t : Tok) : Prop := ∃ ks ds a, t = .node c c.defTy ks ds a
theorem isn_push {c : LC} {t : Tok} (y : Tok) (h : IsN c t) : IsN c (t.push y) := by obtain ⟨ks, ds, a, rfl⟩ := h; exact ⟨_, _, _, rfl⟩
theorem isn_def {c : LC} {t : Tok} (y : Defect) (h : IsN c t) : IsN c (t.addDefect y) := by obtain ⟨ks, ds, a, rfl⟩ := h; exact ⟨_, _, _, rfl⟩
theorem isn_kids {c : LC} {t : Tok} (y : List Tok) (h : IsN c t) : IsN c (t.setKids y) := by obtain ⟨ks, ds, a, rfl⟩ := h; exact ⟨_, _, _, rfl⟩
theorem isn_mk (c : LC) : IsN c (mkL c) := ⟨_, _, _, rfl⟩
theorem opt_isn {c : LC} {n : Nat} {x : Tok} {v : Str} {r : Tok × Str} (h : optCfws n x v = .ok r) (hx : IsN c x) : IsN c r.1 := by
  unfold optCfws at h
  split at h
  · cases hg : getCfws n v with
    | error e => rw [hg] at h; cases h
    | ok y => rw [hg] at h; cases h; exact isn_push _ hx
  · cases h; exact hx
theorem token_isn {n : Nat} {v : Str} {r : Tok × Str} (h : getToken n v = .ok r) : IsN .token r.1 := by
  unfold getToken at h
  cases h1 : optCfws n (mkL .token) v with
  | error e => rw [h1] at h; cases h
  | ok y =>
    rw [h1] at h
    simp only [bind, Except.bind] at h
    split at h
    · cases h
    · cases h2 : getTtext y.2 with
      | error e => rw [h2] at h; cases h
      | ok z => rw [h2] at h; exact opt_isn h (isn_push _ (opt_isn h1 (isn_mk _)))
theorem phraseLoop_isn (cfg : Cfg) : ∀ (n : Nat) (v : Str) (p : Tok) (r : Tok × Str), phraseLoop cfg n v p = .ok r → IsN .phrase p → IsN .phrase r.1
  | 0, _, _, _, h, _ => by cases h
  | n + 1, v, p, r, h, hp => by
    unfold phraseLoop at h
    split at h
    · cases h; exact hp
    · split at h
      · cases h; exact hp
      · split at h
        · exact phraseLoop_isn cfg n _ _ r h (isn_def _ (isn_push _ hp))
        · split at h
          · rename_i tok v' _
            simp only [bind, Except.bind, pure, Except.pure] at h
            cases he : ewAfterEw tok p.kids with
            | error e => rw [he] at h; cases h
            | ok b =>
              rw [he] at h
              cases b
              · exact phraseLoop_isn cfg n _ _ r h (isn_push _ hp)
              · exact phraseLoop_isn cfg n _ _ r h (isn_push _ (isn_kids _ hp))
          · split at h
            · rename_i c _ _ _ _ _ _ _
              cases hg : getCfws n (c :: _) with
              | error e => rw [hg] at h; cases h
              | ok y => rw [hg] at h; exact phraseLoop_isn cfg n _ _ r h (isn_push _ (isn_def _ hp))
            · cases h
theorem phrase_isn {cfg : Cfg} {n : Nat} {v : Str} {r : Tok × Str} (h : getPhrase cfg n v = .ok r) : IsN .phrase r.1 := by
  unfold getPhrase at h
  split at h
  · exact phraseLoop_isn _ _ _ _ _ h (isn_push _ (isn_mk _))
  · split at h
    · exact phraseLoop_isn _ _ _ _ _ h (isn_def _ (isn_mk _))
    · cases h
def J (c : LC) (t : Tok) : Prop := ∃ ks ds a, t = .node c c.defTy ks ds a ∧ NoMp ks
theorem nomp_add {ks : List Tok} {k : Tok} (h : NoMp ks) (a : isMp k = false) (b : k.ty ≠ "mime-parameters") : NoMp (ks ++ [k]) := fun x hx => by
  rcases List.mem_append.1 hx with hx | hx
  · exact h x hx
  · rw [List.mem_singleton.1 hx]; exact ⟨a, b⟩
theorem nomp_nil : NoMp [] := fun _ h => by cases h
theorem j_mk (c : LC) : J c (mkL c) := ⟨_, _, _, rfl, nomp_nil⟩
theorem j_push {c : LC} {t k : Tok} (h : J c t) (a : isMp k = false) (b : k.ty ≠ "mime-parameters") : J c (t.push k) := by
  obtain ⟨ks, ds, a', rfl, h⟩ := h; exact ⟨_, _, _, rfl, nomp_add h a b⟩
theorem j_def {c : LC} {t : Tok} (d : Defect) (h : J c t) : J c (t.addDefect d) := by obtain ⟨ks, ds, a, rfl, h⟩ := h; exact ⟨_, _, _, rfl, h⟩
theorem j_attr {c : LC} {t : Tok} (k : String) (x : AV) (h : J c t) : J c (t.setAttr k x) := by
  obtain ⟨ks, ds, a, rfl, h⟩ := h; unfold Tok.setAttr; dsimp only; repeat' split
  all_goals exact ⟨_, _, _, rfl, h⟩
theorem j_isn {c c' : LC} {t k : Tok} (h : J c t) (g : IsN c' k) (n : c' ≠ .mimeParameters) (m : c'.defTy ≠ "mime-parameters") : J c (t.push k) := by
  obtain ⟨ks, ds, a, rfl⟩ := g
  refine j_push h ?_ m
  unfold isMp; split
  · rename_i e; cases e; exact absurd rfl n
  · rfl
theorem find_j (cfg : Cfg) (c : LC) : ∀ (n : Nat) (v : Str) (t : Tok) (r : Tok × Str), findParamsLoop cfg n v t = .ok r → J c t → J c r.1
  | 0, _, _, _, h, _ => by cases h
  | n + 1, v, t, r, h, ht => by
    unfold findParamsLoop at h
    split at h
    · cases h; exact ht
    · split at h
      · cases h; exact ht
      · split at h
        · exact find_j cfg c n _ _ r h (j_push ht rfl (by show ("misplaced-special" : String) ≠ _; decide))
        · rename_i c' rest _ _
          cases hg : getPhrase cfg n (c' :: rest) with
          | error e => rw [hg] at h; cases h
          | ok y => rw [hg] at h; exact find_j cfg c n _ _ r h (j_isn ht (phrase_isn hg) (by decide) (by decide))
theorem mime_isn (cfg : Cfg) : ∀ (n : Nat) (v : Str) (p t : Tok), mimeParamsLoop cfg n v p = .ok t → IsN .mimeParameters p → IsN .mimeParameters t
  | 0, _, _, _, h, _ => by cases h
  | n + 1, v, p, t, h, hp => by
    unfold mimeParamsLoop at h
    split at h
    · cases h; exact hp
    · rename_i c rest
      simp only [bind, Except.bind, pure, Except.pure] at h
      split at h
      · cases h
      · rename_i x hx
        have key : (∀ q, x = .inl q → IsN .mimeParameters q) ∧ (∀ q, x = .inr q → IsN .mimeParameters q.1) := by
          repeat' split at hx
          all_goals first
            | (cases hx; done)
            | (cases hx; refine ⟨fun q e => ?_, fun q e => ?_⟩ <;> cases e <;> first | exact isn_push _ hp | exact hp | exact isn_def _ (isn_push _ hp) | exact isn_def _ hp)
        split at h
        · cases h; exact key.1 _ rfl
        · rename_i q r
          have hq := key.2 _ rfl
          have fin : ∀ (y : Tok) (l : Str), IsN .mimeParameters y → (match l with | [] => (.ok y : EPy Tok) | _ :: v => mimeParamsLoop cfg n v (y.push (VT [59] "parameter-separator"))) = .ok t → IsN .mimeParameters t := fun y l hy he => by
            cases l with
            | nil => cases he; exact hy
            | cons _ l => exact mime_isn cfg n _ _ t he (isn_push _ hy)
          split at h
          · split at h
            · cases h
            · cases hg : getInvalidParameter cfg n r with
              | error e => rw [hg] at h; cases h
              | ok y => rw [hg] at h; exact fin _ y.2 (isn_def _ (isn_kids _ hq)) h
          · exact fin _ r hq h
/-- The two forms of a tree -/
def Shape (c : LC) (t : Tok) : Prop := J c t ∨ ∃ K ds a mp, t = .node c c.defTy (K ++ [Ct.SEP, mp]) ds a ∧ NoMp K ∧ IsN .mimeParameters mp
theorem fmp_shape {cfg : Cfg} {n : Nat} {c : LC} {t t' : Tok} {v : Str} (h : findMimeParameters cfg n t v = .ok t') (ht : J c t) : Shape c t' := by
  unfold findMimeParameters at h
  cases h1 : findParamsLoop cfg n v t with
  | error e => rw [h1] at h; cases h
  | ok y =>
    rw [h1] at h
    obtain ⟨t1, r⟩ := y
    have hj := find_j cfg c n v t _ h1 ht
    cases r with
    | nil => cases h; exact .inl hj
    | cons x r =>
      simp only [bind, Except.bind] at h
      cases h2 : parseMimeParameters cfg n r with
      | error e => rw [h2] at h; cases h
      | ok mp =>
        rw [h2] at h; cases h
        obtain ⟨ks, ds, a, e, hk⟩ := hj
        dsimp only at e; subst e
        exact .inr ⟨ks, ds, a, mp, by simp [Tok.push, Ct.SEP], hk, mime_isn cfg n r _ _ h2 (isn_mk _)⟩
theorem params_shape {cfg : Cfg} {n : Nat} {c : LC} {t t' : Tok} {v : Str} (h : parseMimeParameters cfg n v = .ok t') (ht : J c t) : Shape c ((t.push Ct.SEP).push t') := by
  obtain ⟨ks, ds, a, rfl, hk⟩ := ht
  exact .inr ⟨ks, ds, a, t', by simp [Tok.push], hk, mime_isn cfg n v _ _ h (isn_mk _)⟩
theorem after_shape {cfg : Cfg} {n : Nat} {c : LC} {K : List Tok} {a a' : List (String × AV)} {w : String} {r : Str} {t : Tok} (h : Ct.After cfg n c K a a' w r (.ok t)) (hK : NoMp K) : Shape c t := by
  obtain ⟨h1, h2, h3⟩ := h
  cases r with
  | nil => cases h1 rfl; exact .inl ⟨_, _, _, rfl, hK⟩
  | cons x r =>
    by_cases hx : x = 59
    · subst hx
      obtain ⟨p, q⟩ := h2 r rfl
      cases hm : parseMimeParameters cfg n r with
      | error e => cases q e hm
      | ok mp => cases p mp hm; exact .inr ⟨K, _, _, mp, rfl, hK, mime_isn cfg n r _ _ hm (isn_mk _)⟩
    · have := h3 (by simp) (by simp [headIs, hx])
      rw [← Ct.fmp_found] at this
      exact fmp_shape this.symm ⟨_, _, _, rfl, hK⟩
theorem tok_nomp {n : Nat} {v : Str} {r : Tok × Str} (h : getToken n v = .ok r) : isMp r.1 = false ∧ r.1.ty ≠ "mime-parameters" := by
  obtain ⟨ks, ds, a, e⟩ := token_isn h; rw [e]; exact ⟨rfl, by show LC.token.defTy ≠ _; decide⟩
theorem grow_shape {cfg : Cfg} {n : Nat} {c : LC} {K : List Tok} {ds : List Defect} {a : List (String × AV)} {r : Str} {t : Tok} (h : (.ok t : EPy Tok) = Ct.grow c K ds a (Ct.found cfg n r)) (hK : NoMp K) : Shape c t := by
  rw [← Ct.fmp_found] at h; exact fmp_shape h.symm ⟨_, _, _, rfl, hK⟩
theorem disp_shape {cfg : Cfg} {n : Nat} {v : Str} {t : Tok} (h : parseContentDispositionHeader cfg n v = .ok t) : Shape .contentDisposition t := by
  obtain ⟨h1, h2, h3⟩ := Ct.dispHdrLaw_proven cfg n v
  rw [h] at h1 h2 h3
  by_cases hv : v = []
  · cases h1 hv; exact .inl ⟨_, _, _, rfl, nomp_nil⟩
  · cases hg : getToken n v with
    | error e =>
      obtain ⟨p, q⟩ := h2 e hv hg
      cases he : e.isHpe with
      | false => cases p he
      | true => exact grow_shape (q he) nomp_nil
    | ok y =>
      obtain ⟨tok, r⟩ := y
      have hk : NoMp [tok] := nomp_add nomp_nil (tok_nomp hg).1 (tok_nomp hg).2
      cases hn : tokenName tok with
      | ok nm => exact after_shape (h3 tok r nm hv hg hn) hk
      | error e =>
        exfalso
        have hv' : v.isEmpty = false := by cases v <;> simp_all
        unfold parseContentDispositionHeader at h
        simp [hv', hg, hn, bind, Except.bind, pure, Except.pure] at h
theorem type_shape {cfg : Cfg} {n : Nat} {v : Str} {t : Tok} (h : parseContentTypeHeader cfg n v = .ok t) : Shape .contentType t := by
  obtain ⟨h1, h2, h3⟩ := Ct.typeHdrLaw_proven cfg n v
  rw [h] at h1 h2 h3
  by_cases hv : v = []
  · cases h1 hv; exact .inl ⟨_, _, _, rfl, nomp_nil⟩
  · cases hg : getToken n v with
    | error e =>
      obtain ⟨p, q⟩ := h2 e hv hg
      cases he : e.isHpe with
      | false => cases p he
      | true => exact grow_shape (q he) nomp_nil
    | ok y =>
      obtain ⟨tok, r⟩ := y
      have hk : NoMp [tok] := nomp_add nomp_nil (tok_nomp hg).1 (tok_nomp hg).2
      obtain ⟨p1, p2, p3⟩ := h3 tok r hv hg
      cases r with
      | nil => cases p1 rfl; exact .inl ⟨_, _, _, rfl, hk⟩
      | cons x w =>
        by_cases hx : x = 47
        · subst hx
          have hv' : v.isEmpty = false := by cases v <;> simp_all
          cases hn : tokenName tok with
          | error e =>
            exfalso
            unfold parseContentTypeHeader at h
            simp [hv', hg, hn, bind, Except.bind, pure, Except.pure] at h
          | ok mt =>
            obtain ⟨q1, q2⟩ := p3 w mt rfl hn
            have hs : NoMp [tok, Ct.SL] := nomp_add hk rfl (by decide)
            cases hg2 : getToken n w with
            | error e =>
              obtain ⟨a, b⟩ := q1 e hg2
              cases he : e.isHpe with
              | false => cases a he
              | true => exact grow_shape (b he) hs
            | ok y =>
              obtain ⟨t2, r2⟩ := y
              have hs2 : NoMp [tok, Ct.SL, t2] := nomp_add hs (tok_nomp hg2).1 (tok_nomp hg2).2
              cases hn2 : tokenName t2 with
              | ok st => exact after_shape (q2 t2 r2 st hg2 hn2) hs2
              | error e =>
                exfalso
                unfold parseContentTypeHeader at h
                simp [hv', hg, hn, hg2, hn2, bind, Except.bind, pure, Except.pure] at h
        · exact grow_shape (p2 (by simp) (by simp [headIs, hx])) hk

/-! ### The law holds -/
theorem str_plain (cfg : Cfg) : ∀ (ks : List Tok), NoMp ks → strKids cfg ks = (ks, .ok (strs ks))
  | [], _ => rfl
  | k :: ks, h => by
    have ih := str_plain cfg ks fun x hx => h x (.tail _ hx)
    unfold strKids; rw [(h k (.head _)).1, ih]; simp [strs, Except.map]
theorem str_mp (cfg : Cfg) (mp m1 : Tok) (ps : List (Str × Str)) (o : Option EExc) (hm : isMp mp = true) (h : mimeParams cfg mp = (ps, o, m1)) : ∀ (K : List Tok), NoMp K →
    strKids cfg (K ++ [Ct.SEP, mp]) = (K ++ [Ct.SEP, m1], match o with | some e => .error e | none => .ok (strs K ++ [59] ++ mpText ps))
  | [], _ => by
    have hs : isMp Ct.SEP = false := rfl
    show strKids cfg [Ct.SEP, mp] = _
    simp only [strKids, hs, hm, h]
    cases o <;> simp [Except.map, strs, Ct.SEP, VT, Tok.str]
  | k :: K, hk => by
    have ih := str_mp cfg mp m1 ps o hm h K fun x hx => hk x (.tail _ hx)
    rw [List.cons_append]; unfold strKids; rw [(hk k (.head _)).1, ih]
    cases o <;> simp [strs, Except.map]
theorem last_plain {α : Type} (f : Tok → Tok × α) : ∀ (ks : List Tok), NoMp ks → lastMp f ks = none
  | [], _ => rfl
  | k :: ks, h => by unfold lastMp; rw [last_plain f ks fun x hx => h x (.tail _ hx)]; simp [(h k (.head _)).2]
theorem last_mp {α : Type} (f : Tok → Tok × α) (m : Tok) (hm : m.ty = "mime-parameters") : ∀ (K : List Tok), lastMp f (K ++ [Ct.SEP, m]) = some (K ++ [Ct.SEP, (f m).1], (f m).2)
  | [] => by simp [lastMp, hm]
  | k :: K => by rw [List.cons_append]; unfold lastMp; rw [last_mp f m hm K]; rfl
theorem mp_kids {mp : Tok} (h : IsN .mimeParameters mp) (ks : List Tok) : (mp.setKids ks).kids = ks := by obtain ⟨_, _, _, rfl⟩ := h; rfl
theorem mp_twice {mp : Tok} (h : IsN .mimeParameters mp) (ks l : List Tok) : (mp.setKids ks).setKids l = mp.setKids l := by obtain ⟨_, _, _, rfl⟩ := h; rfl
theorem dict_mp {cfg : Cfg} {mp m1 : Tok} {ps : List (Str × Str)} (hn : IsN .mimeParameters mp) (h : mimeParams cfg mp = (ps, none, m1)) :
    IsN .mimeParameters m1 ∧
    ((∃ qs d, Cleaned ps qs ∧ DictOf qs d ∧ dictMp cfg m1 = ((mimeParams cfg m1).2.2, .ok d)) ∨
     (∃ pre x post e m, ps = pre ++ x :: post ∧ (∃ qs, Cleaned pre qs) ∧ Bad x e ∧ SameBut mp m ∧ dictMp cfg m1 = (m, .error e))) := by
  unfold mimeParams at h
  cases hg : groupLoop mp.kids 0 [] with
  | error e => rw [hg] at h; cases h
  | ok gs =>
    rw [hg] at h
    dsimp only at h
    obtain ⟨n1, n2, n3⟩ := names_er cfg gs mp.kids mp.kids [] rfl
    have e1 := congrArg (·.1) h; have e2 := congrArg (·.2.1) h; have e3 := congrArg (·.2.2) h
    dsimp only at e1 e2 e3
    generalize hk : (namesLoop cfg gs mp.kids []).2.2 = k1 at *
    subst e3
    have g1 : groupLoop (mp.setKids k1).kids 0 [] = .ok gs := by rw [mp_kids hn, group_er k1 mp.kids 0 [] n3, hg]
    obtain ⟨a1, a2, a3⟩ := names_er cfg gs k1 mp.kids [] n3
    have hd := dict_names cfg gs k1 [] [] (a2.trans e2)
    refine ⟨isn_kids _ hn, ?_⟩
    obtain ⟨ps', b, r⟩ := hd
    have : ps' = ps := by rw [a1, e1] at b; simpa using b.symm
    subst this
    unfold dictMp mimeParams
    rw [g1]; simp only [mp_kids hn, mp_twice hn]
    rcases r with ⟨qs, c, e⟩ | ⟨pre, x, post, e, k', c1, c2, c3, c4, c5⟩
    · exact .inl ⟨qs, _, c, by simpa using put_all qs [] [] ⟨rfl, by simp⟩, by rw [e]⟩
    · exact .inr ⟨pre, x, post, e, mp.setKids k', c1, c2, c3, ⟨k', rfl, c4.trans n3⟩, by rw [c5]⟩
theorem paramLaw_proven : ParamLaw paramParse := by
  intro p hp cfg n v d0
  refine ⟨fun e h => by unfold paramParse; rw [h], fun t h => ?_⟩
  have hs : ∃ c, Shape c t := by
    rcases hp with rfl | rfl
    · exact ⟨_, type_shape h⟩
    · exact ⟨_, disp_shape h⟩
  obtain ⟨c, ⟨ks, ds, a, rfl, hk⟩ | ⟨K, ds, a, mp, rfl, hK, hm⟩⟩ := hs
  · refine .inl ⟨hk, ?_⟩
    unfold paramParse; rw [h]; simp only [Tok.kids, Tok.setKids, str_plain cfg ks hk, last_plain (dictMp cfg) ks hk]; rfl
  · have hm' : isMp mp = true := by obtain ⟨_, _, _, rfl⟩ := hm; rfl
    refine .inr ⟨c, _, K, ds, a, mp, rfl, hK, hm', fun ps e m1 h1 => ?_, fun ps m1 h1 => ?_⟩
    · unfold paramParse; rw [h]; simp only [Tok.kids, Tok.setKids, str_mp cfg mp m1 ps _ hm' h1 K hK]
    · obtain ⟨i1, r⟩ := dict_mp hm h1
      have ht : m1.ty = "mime-parameters" := by obtain ⟨_, _, _, rfl⟩ := i1; rfl
      rcases r with ⟨qs, d, c1, c2, e⟩ | ⟨pre, x, post, e, m, c1, c2, c3, c4, e'⟩
      · refine .inl ⟨qs, d, c1, c2, ?_⟩
        unfold paramParse; rw [h]; simp only [Tok.kids, Tok.setKids, str_mp cfg mp m1 ps _ hm' h1 K hK, last_mp (dictMp cfg) m1 ht K, e]
      · refine .inr ⟨pre, x, post, e, m, c1, c2, c3, c4, ?_⟩
        unfold paramParse; rw [h]; simp only [Tok.kids, Tok.setKids, str_mp cfg mp m1 ps _ hm' h1 K hK, last_mp (dictMp cfg) m1 ht K, e']

/-! ### The law leaves one result -/
theorem all2_unique {α β : Type} {R : α → β → Prop} (hR : ∀ a b c, R a b → R a c → b = c) : ∀ {l : List α} {m m' : List β}, All2 R l m → All2 R l m' → m = m'
  | [], _, _, .nil, .nil => rfl
  | _ :: _, _, _, .cons a h, .cons b h' => by rw [hR _ _ _ a b, all2_unique hR h h']
theorem cleaned_unique {ps q q' : List (Str × Str)} (h : Cleaned ps q) (h' : Cleaned ps q') : q = q' := by
  refine all2_unique (fun a b c h h' => ?_) h h'
  obtain ⟨⟨x, e1, e2⟩, e3⟩ := h; obtain ⟨⟨y, f1, f2⟩, f3⟩ := h'
  rw [e1] at f1; cases f1; rw [e3] at f3
  exact Prod.ext (e2.trans f2.symm) (Except.ok.inj f3)
theorem last_unique (y z : Str × Str) (hk : y.1 = z.1) : ∀ (p p' q q' : List (Str × Str)), p ++ y :: q = p' ++ z :: q' → (∀ x ∈ q, x.1 ≠ y.1) → (∀ x ∈ q', x.1 ≠ z.1) → y = z
  | [], [], _, _, e, _, _ => (List.cons.inj e).1
  | [], x :: p', q, q', e, h, _ => by
    obtain ⟨_, e⟩ := List.cons.inj e
    exact absurd hk.symm (h z (by rw [e]; simp))
  | x :: p, [], q, q', e, _, h => by
    obtain ⟨_, e⟩ := List.cons.inj e
    exact absurd hk (h y (by rw [← e]; simp))
  | x :: p, x' :: p', q, q', e, h, h' => last_unique y z hk p p' q q' (List.cons.inj e).2 h h'
theorem same_list : ∀ (d d' : List (Str × Str)), d.map (·.1) = d'.map (·.1) → (∀ y ∈ d, ∀ z ∈ d', y.1 = z.1 → y = z) → d = d'
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by cases h
  | _ :: _, [], h, _ => by cases h
  | a :: d, b :: d', h, g => by
    obtain ⟨h1, h2⟩ := List.cons.inj h
    rw [g a (.head _) b (.head _) h1, same_list d d' h2 fun y hy z hz => g y (.tail _ hy) z (.tail _ hz)]
theorem dict_unique {qs d d' : List (Str × Str)} (h : DictOf qs d) (h' : DictOf qs d') : d = d' :=
  same_list d d' (h.1.trans h'.1.symm) fun y hy z hz hk => by
    obtain ⟨p, q, e, a⟩ := h.2 y hy
    obtain ⟨p', q', e', a'⟩ := h'.2 z hz
    exact last_unique y z hk p p' q q' (e.symm.trans e') a a'
theorem bad_clean : ∀ (pre : List (Str × Str)) (x : Str × Str) (post qs : List (Str × Str)) (e : EExc), Cleaned (pre ++ x :: post) qs → Bad x e → False
  | [], x, _, _, e, .cons ⟨⟨a, h1, _⟩, h2⟩ _, b => by
    rcases b with b | ⟨_, b⟩
    · rw [h1] at b; cases b
    · rw [h2] at b; cases b
  | _ :: pre, x, post, _, e, .cons _ h, b => bad_clean pre x post _ e h b
/-- Whatever fits the law gives what CPython gives. Only where a pair cannot be cleaned, which leaves three entries, the defects of the tree are open. -/
theorem law_eq {f : (Cfg → Nat → Str → EPy Tok) → Cfg → Nat → Str → List Defect → Kw} (h : ParamLaw f) {p : Cfg → Nat → Str → EPy Tok} (hp : p = parseContentTypeHeader ∨ p = parseContentDispositionHeader)
    (cfg : Cfg) (n : Nat) (v : Str) (d0 : List Defect) (h3 : (paramParse p cfg n v d0).1.length ≠ 3) : f p cfg n v d0 = paramParse p cfg n v d0 := by
  obtain ⟨a1, a2⟩ := h p hp cfg n v d0
  obtain ⟨b1, b2⟩ := paramLaw_proven p hp cfg n v d0
  cases ht : p cfg n v with
  | error e => rw [a1 e ht, b1 e ht]
  | ok t =>
    have no : ∀ {K : List Tok} {c ty ds a mp}, t = .node c ty (K ++ [Ct.SEP, mp]) ds a → isMp mp = true → ¬ NoMp t.kids := fun e hm hn => by
      subst e; rename_i mp; have := (hn mp (by simp [Tok.kids])).1; rw [hm] at this; cases this
    rcases a2 t ht with ⟨hn, e⟩ | ⟨c, ty, K, ds, a, mp, e, _, hm, f1, f2⟩
    · rcases b2 t ht with ⟨_, e'⟩ | ⟨c, ty, K, ds, a, mp, e', _, hm, _, _⟩
      · rw [e, e']
      · exact absurd hn (no e' hm)
    · rcases b2 t ht with ⟨hn, _⟩ | ⟨c', ty', K', ds', a', mp', e', _, hm', g1, g2⟩
      · exact absurd hn (no e hm)
      · rw [e] at e'
        injection e' with q1 q2 q3 q4 q5
        subst q1; subst q2; subst q4; subst q5
        obtain ⟨q3, q6⟩ := List.append_inj' q3 rfl
        injection q6 with _ q6; injection q6 with q6 _
        subst q3; subst q6
        cases hq : mimeParams cfg mp with
        | mk ps r => cases r with
          | mk o m1 => cases o with
            | some x => rw [f1 _ _ _ hq, g1 _ _ _ hq]
            | none =>
              rcases g2 _ _ hq with ⟨qs', d', c1', c2', e4⟩ | ⟨_, _, _, _, _, _, _, _, _, e4⟩
              · rcases f2 _ _ hq with ⟨qs, d, c1, c2, e3⟩ | ⟨pre, x, post, e3, m, c1, _, c2, _, _⟩
                · cases cleaned_unique c1 c1'; rw [e3, e4, dict_unique c2 c2']
                · exfalso
                  subst c1
                  exact bad_clean pre x post qs' e3 c1' c2
              · rw [e4] at h3; exact absurd rfl h3

/-! ### Wrong functions -/
abbrev PF := (Cfg → Nat → Str → EPy Tok) → Cfg → Nat → Str → List Defect → Kw
def CTH := parseContentTypeHeader
theorem refute {f : PF} (v : Str) (d0 : List Defect) (h3 : (paramParse CTH cfgCaught 99 v d0).1.length ≠ 3) (hn : kwView (f CTH cfgCaught 99 v d0) ≠ kwView (paramParse CTH cfgCaught 99 v d0)) : ¬ ParamLaw f :=
  fun h => hn (congrArg kwView (law_eq h (.inl rfl) cfgCaught 99 v d0 h3))
/-- The params are made from the pairs by g -/
def withPairs (g : List (Str × Str) → List (Str × Str)) : PF := fun p cfg n v d0 =>
  let k := paramParse p cfg n v d0
  match p cfg n v with
  | .ok t => match t.kids.getLast? with
    | some mp => (k.1.map fun x => match x.2 with | .pairs _ => (x.1, .pairs (g (mimeParams cfg mp).1)) | _ => x, k.2)
    | none => k
  | _ => k
def sanD (s : Str) : Str := (san s).toOption.getD []
def twoA : Str := S "x/y; a=1; A=2"
def dupA : Str := S "x/y; a=1; a=2"
/-- The first value of a name wins -/
theorem ph_wrong1 : ¬ ParamLaw (withPairs fun ps => ps.foldl (fun d x => if d.any (·.1 == lower (sanD x.1)) then d else d ++ [(lower (sanD x.1), sanD x.2)]) []) := refute twoA [] (by decide +kernel) (by decide +kernel)
/-- The names stay as they are written -/
theorem ph_wrong2 : ¬ ParamLaw (withPairs fun ps => ps.foldl (fun d x => put d (sanD x.1) (sanD x.2)) []) := refute twoA [] (by decide +kernel) (by decide +kernel)
/-- The bytes that surrogates stand for are not decoded -/
theorem ph_wrong3 : ¬ ParamLaw (withPairs fun ps => ps.foldl (fun d x => put d (lower x.1) x.2) []) := refute (S "x/y; a=" ++ [0xdcc3, 0xdca9]) [] (by decide +kernel) (by decide +kernel)
/-- The defects of the tree are read before its text -/
theorem ph_wrong4 : ¬ ParamLaw (fun p cfg n v d0 => let k := paramParse p cfg n v d0; match p cfg n v with
    | .ok t => (k.1.map fun x => match x.2 with | .defs _ => (x.1, .defs (d0 ++ t.allDefects)) | _ => x, k.2)
    | _ => k) := refute dupA [] (by decide +kernel) (by decide +kernel)
/-- The defects that were there are lost -/
theorem ph_wrong5 : ¬ ParamLaw (fun p cfg n v _ => paramParse p cfg n v []) := refute (S "x/y") [excess] (by decide +kernel) (by decide +kernel)
/-- Without parameters there is no entry for them -/
theorem ph_wrong6 : ¬ ParamLaw (fun p cfg n v d0 => let k := paramParse p cfg n v d0; (k.1.filter fun x => match x.2 with | .pairs [] => false | _ => true, k.2)) := refute (S "x/y") [] (by decide +kernel) (by decide +kernel)
/-- decoded is the text that was given -/
theorem ph_wrong7 : ¬ ParamLaw (fun p cfg n v d0 => let k := paramParse p cfg n v d0; (k.1.map fun x => match x.2 with | .text _ => (x.1, .text v) | _ => x, k.2)) := refute (S "x/y;a=b") [] (by decide +kernel) (by decide +kernel)

/-! ### Values -/
theorem san_plain (s : Str) (h : ∀ c ∈ s, c ≤ PyLean.UnicodeObj.maxUnicode ∧ PyLean.UnicodeObj.isSurrogate c = false) : san s = .ok s := by
  have a := PyLean.UnicodeObj.utf8EncodeLoop_plain s .surrogateescape s (fun c hc => (h c hc).2) (s.length + 1) 0 [] (by omega)
  have b := PyLean.UnicodeObj.utf8Loop_flatMap (s.flatMap PyLean.UnicodeObj.utf8EncodeChar) .replace false s h ((s.flatMap PyLean.UnicodeObj.utf8EncodeChar).length + 1) 0 [] (by have := PyLean.UnicodeObj.length_le_flatMap s; omega)
  unfold san PyLean.UnicodeObj.utf8Encode PyLean.UnicodeObj.utf8Decode
  rw [a]; simp only [List.nil_append, bind, Except.bind]; rw [b]; simp [pyE]
/-- A text without surrogates is clean as it is. `a/b; Charset=utf-8; a=1; A=2` has the params charset, with the value utf-8, and a, with 2. A name that is given twice counts with its first value, and has one defect in kwds and two in the tree. -/
def ParamHeaderLaw (f : PF) : Prop := ParamLaw f ∧
  (∀ s : Str, (∀ c ∈ s, c ≤ PyLean.UnicodeObj.maxUnicode ∧ PyLean.UnicodeObj.isSurrogate c = false) → san s = .ok s) ∧
  kwView (f parseContentTypeHeader cfgCaught 99 (S "a/b; Charset=utf-8; a=1; A=2") []) = kwView ([("defects", .defs []), ("parse_tree", .tree default), ("decoded", .text (S "a/b; Charset=\"utf-8\"; a=\"1\"; A=\"2\"")), ("params", .pairs [(S "charset", S "utf-8"), (S "a", S "2")])], none) ∧
  kwView (f parseContentDispositionHeader cfgCaught 99 (S "b; a=1; a=2") []) = kwView ([("defects", .defs [dupsIgnored]), ("parse_tree", .tree default), ("decoded", .text (S "b; a=\"1\"")), ("params", .pairs [(S "a", S "1")])], none)
def ParamHeaderLawHere : Prop := ParamHeaderLaw paramParse
theorem paramHeaderLawHere : ParamHeaderLawHere := ⟨paramLaw_proven, san_plain, by decide +kernel, by decide +kernel⟩
end PyLean.TextLibs.Email
