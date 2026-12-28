import PyLean.TextLibs.Rt.HtmlOut

/-! What `_serialize_html` writes for a tree that HTML can write, read by the reader of HtmlOut.lean, is the tree. And wrong versions of the function. -/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace PyLean.TextLibs.Rt.Ht

open PyLean PyLean.TextLibs.Sh PyLean.TextLibs.Et
open PyLean.TextLibs.Op (over)
open PyLean.CoreLibs.Cli (raise tryX cs bind_run pure_run)

abbrev Hat := Key × Option Key
/-- The text of a tree when each name is written as itself -/
def H.htm (t : H) : T := (t.toks some []).flatMap Tok.out
def htms (l : List H) : T := l.flatMap H.htm
theorem no13 {l : List (Nat × T)} (hl : ∀ p ∈ l, 13 ∉ p.2) {t : T} (ht : 13 ∉ t) : 13 ∉ t.flatMap (esc1 l) := by
  intro h; obtain ⟨x, hx, h⟩ := List.mem_flatMap.1 h
  unfold esc1 at h; split at h
  · next r e => exact hl _ (lookup_mem e) h
  · simp at h; subst h; exact ht hx
theorem upToEnd_run : ∀ {t : T} (r : T), noEnd t = true → upToEnd (t ++ 60 :: 47 :: r) = (t, 60 :: 47 :: r)
  | [], r, _ => rfl
  | [x], r, _ => by
    by_cases h : x = 60
    · subst h; rfl
    · show upToEnd (x :: 60 :: 47 :: r) = _
      rw [upToEnd.eq_def]; split
      · next e => cases e
      · next e => simp only [List.cons.injEq] at e; exact absurd e.1 h
      · next e => simp only [List.cons.injEq] at e; obtain ⟨rfl, rfl⟩ := e; rfl
  | x :: y :: t, r, h => by
    have h' : ¬(x = 60 ∧ y = 47) := by rintro ⟨rfl, rfl⟩; cases h
    have hn : noEnd (y :: t) = true := by
      rw [noEnd.eq_def] at h; split at h
      · next e => cases e
      · next e => cases h
      · next e => simp only [List.cons.injEq] at e; obtain ⟨rfl, rfl⟩ := e; exact h
    have ih := upToEnd_run r hn
    show upToEnd (x :: (y :: t ++ 60 :: 47 :: r)) = _
    rw [upToEnd.eq_def]; split
    · next e => cases e
    · next e => simp only [List.cons_append, List.cons.injEq] at e; exact absurd ⟨e.1, e.2.1⟩ h'
    · next e => simp only [List.cons.injEq] at e; obtain ⟨rfl, rfl⟩ := e; rw [ih]
def attrOk (a : Hat) : Prop := ∃ k, a.1 = .str k ∧ Name k ∧ (a.2 = none ∨ ∃ v, a.2 = some (.str v) ∧ 13 ∉ v)
def attrW (a : Hat) : T := attrH (nameOf some a.1, avOf some a.2)
theorem rdAttrsH_run (rest : T) : ∀ (l : List Hat) (n : Nat), l.length < n → (∀ x ∈ l, attrOk x) → rdAttrsH n (l.flatMap attrW ++ 62 :: rest) = some (l, 62 :: rest)
  | [], n + 1, _, _ => rfl
  | (k, v) :: l, n + 1, hn, h => by
    obtain ⟨k, rfl, hk, hv⟩ := h (k, v) List.mem_cons_self
    have ih := rdAttrsH_run rest l n (by simpa using hn) fun x hx => h x (List.mem_cons_of_mem _ hx)
    dsimp only at hv
    rcases hv with rfl | ⟨v, rfl, hv⟩
    · have e : ((Key.str k, (none : Option Key)) :: l).flatMap attrW ++ 62 :: rest = 32 :: (k ++ (l.flatMap attrW ++ 62 :: rest)) := by
        rw [List.flatMap_cons, show attrW (.str k, none) = 32 :: k by simp [attrW, attrH, avOf, nameOf, Key.text]]; simp
      have hs : ∀ x r, l.flatMap attrW ++ 62 :: rest = x :: r → x = 32 ∨ x = 62 := by
        intro x r e
        cases l with
        | nil => simp at e; exact .inr e.1.symm
        | cons a l => rw [List.flatMap_cons] at e; simp only [attrW, attrH, List.cons_append, List.cons.injEq] at e; exact .inl e.1.symm
      rw [e, rdAttrsH]
      rw [upTo_run (a := k) (fun x r e => by rcases hs x r e with rfl | rfl <;> decide) hk.2]
      dsimp only; rw [if_neg hk.1]
      generalize hR : l.flatMap attrW ++ 62 :: rest = R at ih hs
      split
      · next r _ => exact absurd (hs _ _ rfl) (by decide)
      · rw [ih]; rfl
    · generalize hE : v.flatMap (esc1 htmlT) = ev
      have hq : 34 ∉ ev := by rw [← hE]; exact not_in_esc rfl (by decide) v
      have h13 : 13 ∉ ev := by rw [← hE]; exact no13 (by decide) hv
      have hu : unesc ev = some v := by rw [← hE]; exact unesc_esc refs_html v
      have e : ((Key.str k, some (Key.str v)) :: l).flatMap attrW ++ 62 :: rest = 32 :: (k ++ (61 :: 34 :: (ev ++ (34 :: (l.flatMap attrW ++ 62 :: rest))))) := by
        rw [List.flatMap_cons, show attrW (.str k, some (.str v)) = 32 :: k ++ ([61, 34] ++ v.flatMap (esc1 htmlT) ++ [34]) by simp [attrW, attrH, avOf, nameOf, Key.text], hE]; simp
      rw [e, rdAttrsH]
      rw [upTo_run (a := k) (by intro x r e; simp only [List.cons.injEq] at e; rw [← e.1]; decide) hk.2]
      dsimp only; rw [if_neg hk.1]
      have hv := upTo_run (stop := [34]) (rest := 34 :: (l.flatMap attrW ++ 62 :: rest)) (a := ev) (by intro x r e; simp only [List.cons.injEq] at e; rw [← e.1]; decide) (fun x hx => by simp only [List.mem_singleton]; rintro rfl; exact hq hx)
      generalize ev ++ 34 :: (l.flatMap attrW ++ 62 :: rest) = V at hv
      show (match (upTo [34] V).2 with
        | 34 :: r' => (unesc (ends (upTo [34] V).1)).bind fun v => (rdAttrsH n r').bind fun l => some ((Key.str k, some (Key.str v)) :: l.1, l.2)
        | _ => none) = _
      rw [hv]; dsimp only
      rw [ends_id h13, hu]
      show (rdAttrsH n (l.flatMap attrW ++ 62 :: rest)).bind _ = _
      rw [ih]; rfl
theorem opt_plain {o : Option T} (h : Plain o) : opt (o.getD []) = o ∧ 13 ∉ o.getD [] := by
  cases o with
  | none => exact ⟨rfl, by simp⟩
  | some t => obtain ⟨a, b⟩ := h t rfl; exact ⟨if_neg a, b⟩
theorem attrs_lenH (l : List Hat) (r : T) : l.length ≤ (l.flatMap attrW ++ r).length := by
  induction l with
  | nil => simp
  | cons x l ih => rw [List.flatMap_cons]; simp only [List.length_append, List.length_cons, attrW, attrH] at ih ⊢; omega
def H.size : H → Nat | .el _ _ _ _ l => 1 + sizes l | _ => 1
where sizes : List H → Nat | [] => 0 | x :: r => size x + sizes r
theorem htms_eq (l : List H) : (H.toks.tokss some l).flatMap Tok.out = htms l := tokss_map some l
/-- The text of an element with a name -/
theorem htm_el (tag : T) (text tail : Option T) (attrs : List Hat) (kids : List H) : H.htm (.el (some (.str tag)) text tail attrs kids) =
    60 :: (tag ++ (attrs.flatMap attrW ++ 62 :: ((if isRaw tag = true then text.getD [] else escT (text.getD [])) ++ (htms kids ++ ((if isVoid tag = true then [] else 60 :: 47 :: (tag ++ [62])) ++ escT (tail.getD [])))))) := by
  unfold H.htm
  simp only [H.toks, show nameOf some (.str tag) = tag from rfl, List.flatMap_cons, List.flatMap_append, htms_eq, List.flatMap_nil, Tok.out, List.cons_append, List.append_assoc]
  rw [show (attrs.map fun a => (nameOf some a.1, avOf some a.2)).flatMap attrH = attrs.flatMap attrW from List.flatMap_map ..]
  cases isRaw tag <;> cases isVoid tag <;> simp [Tok.out, show cs "</" = [60, 47] from rfl]
theorem rdKidsH_run : ∀ (n : Nat) (l : List H) (rest : T), H.size.sizes l < n → H.Legal.legals l → (rest = [] ∨ ∃ r, rest = 60 :: 47 :: r) → rdKidsH n (htms l ++ rest) = some (l, rest) := by
  intro n; induction n with
  | zero => intro _ _ h; omega
  | succ n ih =>
    intro l rest hn hl hr
    have stops : Stops rest := by rintro x r rfl; rcases hr with h | ⟨r, h⟩ <;> simp at h; exact h.1
    have hstops : ∀ (l : List H) (rest : T), H.Legal.legals l → Stops rest → Stops (htms l ++ rest) := by
      intro l rest hl hs y z e
      cases l with
      | nil => exact hs y z e
      | cons x r => match x, hl with
        | .el (some (.str tag)) text tail attrs kids, _ => rw [htms, List.flatMap_cons, htm_el] at e; simp at e; exact e.1.symm
    cases l with
    | nil => rcases hr with rfl | ⟨r, rfl⟩ <;> rfl
    | cons x r => match x, hl with
      | .el (some (.str tag)) text tail attrs kids, hl =>
        rw [H.Legal.legals, H.Legal] at hl
        obtain ⟨⟨ht, ha, hx, hy, hvoid, hraw, hk⟩, hl⟩ := hl
        rw [H.size.sizes, H.size] at hn
        obtain ⟨ox, nx⟩ := opt_plain hx
        obtain ⟨oy, ny⟩ := opt_plain hy
        obtain ⟨c, tag', htag⟩ : ∃ c k', tag = c :: k' := by cases tag with | nil => exact absurd rfl ht.1 | cons c k' => exact ⟨c, k', rfl⟩
        have hc : c ≠ 47 := by rintro rfl; exact ht.2 47 (by simp [htag]) (by decide)
        have hmore := ih r rest (by omega) hl hr
        have htail := rdText_run ny (hstops r rest hl stops)
        generalize hI : (if isRaw tag = true then text.getD [] else escT (text.getD [])) = inner
        generalize hC : (if isVoid tag = true then [] else 60 :: 47 :: (tag ++ [62])) = close
        generalize hU : escT (tail.getD []) ++ (htms r ++ rest) = U at htail
        have e : htms (.el (some (.str tag)) text tail attrs kids :: r) ++ rest = 60 :: (tag ++ (attrs.flatMap attrW ++ 62 :: (inner ++ (htms kids ++ (close ++ U))))) := by
          rw [htms, List.flatMap_cons, htm_el, hI, hC, ← hU]; simp [htms]
        rw [e]
        have hname := upTo_run (stop := nameEnd) (a := tag) (rest := attrs.flatMap attrW ++ 62 :: (inner ++ (htms kids ++ (close ++ U)))) (by
          intro y z e
          cases attrs with
          | nil => simp at e; rw [← e.1]; decide
          | cons a l => rw [List.flatMap_cons] at e; simp only [attrW, attrH, List.cons_append, List.cons.injEq] at e; rw [← e.1]; decide) ht.2
        have hat := rdAttrsH_run (inner ++ (htms kids ++ (close ++ U))) attrs ((attrs.flatMap attrW ++ 62 :: (inner ++ (htms kids ++ (close ++ U)))).length + 1) (by have := attrs_lenH attrs (62 :: (inner ++ (htms kids ++ (close ++ U)))); omega) ha
        have hp : (60 :: 47 :: tag ++ [62]).isPrefixOf (60 :: 47 :: (tag ++ 62 :: U)) = true := by rw [List.isPrefixOf_iff_prefix]; exact ⟨U, by simp⟩
        have hd : (60 :: 47 :: (tag ++ 62 :: U)).drop (tag.length + 3) = U := by
          rw [show 60 :: 47 :: (tag ++ 62 :: U) = (60 :: 47 :: tag ++ [62]) ++ U by simp]
          exact List.drop_left' (by simp)
        have hb : rdBodyH (rdKidsH n) tag (62 :: (inner ++ (htms kids ++ (close ++ U)))) = some (text, kids, U) := by
          rw [rdBodyH]
          by_cases v : isVoid tag = true
          · obtain ⟨rfl, rfl⟩ := hvoid v
            rw [if_pos v] at hC ⊢; subst hC
            have : inner = [] := by rw [← hI]; split <;> rfl
            rw [this]; rfl
          · rw [if_neg v] at hC ⊢; subst hC
            by_cases w : isRaw tag = true
            · obtain ⟨ne, rfl⟩ := hraw w
              rw [if_pos w] at hI ⊢; subst hI
              have : upToEnd (text.getD [] ++ (htms [] ++ (60 :: 47 :: (tag ++ [62]) ++ U))) = (text.getD [], 60 :: 47 :: (tag ++ 62 :: U)) := by
                rw [show text.getD [] ++ (htms [] ++ (60 :: 47 :: (tag ++ [62]) ++ U)) = text.getD [] ++ 60 :: 47 :: (tag ++ 62 :: U) by simp [htms]]; exact upToEnd_run _ ne
              rw [this]; dsimp only
              rw [if_pos hp, hd, ends_id nx, ox]
            · rw [if_neg w] at hI ⊢; subst hI
              rw [show htms kids ++ (60 :: 47 :: (tag ++ [62]) ++ U) = htms kids ++ 60 :: 47 :: (tag ++ 62 :: U) by simp]
              have hs : Stops (htms kids ++ 60 :: 47 :: (tag ++ 62 :: U)) := hstops kids _ hk (by intro x r e; simp at e; exact e.1.symm)
              rw [rdText_run nx hs]
              refine (congrArg (fun o => Option.bind o _) (ih kids _ (by omega) hk (.inr ⟨_, rfl⟩))).trans ?_
              show (if _ then _ else _) = _
              rw [if_pos hp, hd, ox]
        rw [rdKidsH]
        rw [if_neg (by rw [htag]; simpa using hc), hname]
        dsimp only; rw [if_neg ht.1, hat]
        refine (congrArg (fun o => Option.bind o _) hb).trans ?_
        refine (congrArg (fun o => Option.bind o _) htail).trans ?_
        refine (congrArg (fun o => Option.bind o _) hmore).trans ?_
        show some _ = _
        rw [oy]
mutual
theorem size_htm : ∀ t : H, t.Legal → t.size ≤ t.htm.length
  | .el (some (.str tag)) text tail attrs kids, h => by
    rw [H.Legal] at h
    have := sizes_htm kids h.2.2.2.2.2.2
    rw [H.size, htm_el]; simp only [List.length_append, List.length_cons]; omega
theorem sizes_htm : ∀ l : List H, H.Legal.legals l → H.size.sizes l ≤ (htms l).length
  | [], _ => by simp [H.size.sizes]
  | x :: r, h => by
    rw [H.Legal.legals] at h
    have := size_htm x h.1; have := sizes_htm r h.2; rw [H.size.sizes, htms, List.flatMap_cons, List.length_append]; unfold htms at this; omega
end
/-- Only the names of the tree are looked up. -/
theorem toks_names (q q' : T → Option T) (decls : List (T × T)) : ∀ t : H, (∀ x ∈ t.names, q x = q' x) → t.toks q decls = t.toks q' decls := by
  have key : ∀ (n : Nat) (t : H) (decls : List (T × T)), t.big ≤ n → (∀ x ∈ t.names, q x = q' x) → t.toks q decls = t.toks q' decls := by
    intro n; induction n with
    | zero => intro t _ h; have := hbig_pos t; omega
    | succ n ih =>
      intro t decls hb h
      cases t with
      | note _ _ => rfl
      | pi _ _ => rfl
      | el tag text tail attrs kids =>
        rw [H.big] at hb
        have hk : ∀ (l : List H), H.big.bigs l ≤ n → (∀ x ∈ H.names.namess l, q x = q' x) → H.toks.tokss q l = H.toks.tokss q' l := by
          intro l; induction l with
          | nil => intro _ _; rfl
          | cons x r ihl =>
            intro hb h
            rw [H.big.bigs] at hb; rw [H.names.namess] at h
            rw [H.toks.tokss, H.toks.tokss, ih x [] (by omega) (fun y hy => h y (List.mem_append_left _ hy)), ihl (by omega) (fun y hy => h y (List.mem_append_right _ hy))]
        have hk := hk kids (by omega) (fun x hx => h x (by cases tag <;> simp only [H.names, List.mem_append] <;> exact .inr hx))
        cases tag with
        | none => simp only [H.toks]; rw [hk]
        | some k =>
          have h1 : nameOf q k = nameOf q' k := by unfold nameOf; rw [h _ (by simp [H.names])]
          have h2 : (attrs.map fun a => (nameOf q a.1, avOf q a.2)) = attrs.map fun a => (nameOf q' a.1, avOf q' a.2) := by
            apply List.map_congr_left
            intro a ha
            have hn : ∀ x ∈ attrNames a, q x = q' x := fun x hx => h x (by simp only [H.names, List.cons_append, List.mem_cons, List.mem_append, List.mem_flatMap]; exact .inr (.inl ⟨a, ha, hx⟩))
            obtain ⟨a, b⟩ := a
            have e1 : nameOf q a = nameOf q' a := by unfold nameOf; rw [hn _ (by simp [attrNames])]
            have e2 : avOf q b = avOf q' b := by
              rcases b with _ | ⟨t⟩ | ⟨t⟩
              · rfl
              · rfl
              · simp only [avOf]; unfold nameOf; rw [show q (Key.qname t).text = q' (Key.qname t).text from hn _ (by simp [attrNames, Key.text])]
            rw [e1, e2]
          simp only [H.toks]; rw [h1, h2, hk]
  exact fun t h => key t.big t decls (Nat.le_refl _) h
theorem htmReads_proven : HtmReads := by
  intro t q hl hq
  rw [toks_names q some [] t hq]
  have h := rdKidsH_run (t.htm.length + 1) [t] [] (by have := size_htm t hl; simp only [H.size.sizes]; omega) ⟨hl, trivial⟩ (.inl rfl)
  rw [show htms [t] ++ [] = t.htm by simp [htms]] at h
  show readHtml t.htm = _
  unfold readHtml; rw [h]
theorem htmReal_proven : HtmReal := ⟨fun q n d t ns nss s r h1 h2 h3 h4 h5 => htm_run q n d t ns nss s r h1 h2 h3 h4 h5, htmReads_proven⟩

/-! ### Wrong versions -/

local macro "no" h:term : term => `(absurd $h (by decide +kernel))
def wrote (r : Res (Q T) Z Unit) : Option T := match r with | (.ok _, s) => some s.1 | _ => none
/-- Without namespaces the text is that of the pieces. -/
theorem htm_at {f : HtmFn} (h : HtmLaw f) (t : H) (hb : t.big ≤ 9) : wrote (f some 9 9 (.the "write", t.z, .the "qnames", .none, .none) ([], [])) = some t.htm := by
  obtain ⟨l, p, _, e⟩ := h some 9 9 t [] .none [] [] (.inr ⟨rfl, rfl⟩) hb hb (by decide) (fun _ _ => rfl)
  have : l = [] := by simpa using p
  subst this
  rw [e]; rfl
/-- The same body with some other steps, also for the children -/
def htmB (c : String → List Z → Option (M (Q T) Z Z)) (t : String → List Z → Option (M (Q T) Z Bool)) : (T → Option T) → Nat → Nat → World (Q T) Z
  | q, n, 0 => htmW q n 0
  | q, n, d + 1 => { htmW q n (d + 1) with
    call := fun m a => match m, a with
      | "_serialize_html(_, _, _, _)", [w, e, qn, nss] => do serializeHtml (htmB c t q n d) n (w, e, qn, nss, .none); return .none
      | m, a => (c m a).getD ((htmW q n (d + 1)).call m a)
    test := fun m a => (t m a).getD ((htmW q n (d + 1)).test m a) }
def htmBad (c : String → List Z → Option (M (Q T) Z Z)) (t : String → List Z → Option (M (Q T) Z Bool)) : HtmFn := fun q n d => serializeHtml (htmB c t q n d) n
def elem (tag : String) (text : Option T) (attrs : List Hat) (kids : List H) : H := .el (some (.str (cs tag))) text none attrs kids
/-- The text of a script is escaped; `br` gets an end tag; the name is compared without small letters, so SCRIPT is no script; the values are escaped as in XML; a value None is the name again; the children of an element are left out -/
theorem htm_wrong :
    ¬HtmLaw (htmBad (fun _ _ => none) fun m _ => if m = "_ in _CDATA_CONTENT_ELEMENTS" then some (give false) else none) ∧
    ¬HtmLaw (htmBad (fun _ _ => none) fun m _ => if m = "_ in HTML_EMPTY" then some (give false) else none) ∧
    ¬HtmLaw (htmBad (fun m a => match m, a with | "_.lower()", [x] => some (give x) | _, _ => none) fun _ _ => none) ∧
    ¬HtmLaw (htmBad (fun m a => match m, a with | "_escape_attrib_html(_)", [x] => some (escapeAttrib (escW T) x) | _, _ => none) fun _ _ => none) ∧
    ¬HtmLaw (htmBad (fun m a => match m, a with | "_ % _", [_, .str k] => some (give (.str (32 :: k ++ [61, 34] ++ k ++ [34]))) | _, _ => none) fun _ _ => none) ∧
    ¬HtmLaw (htmBad (fun m a => match m, a with | "iter(_)", [.tup [.the "Element", _, _, _, _, _]] => some (push []) | _, _ => none) fun _ _ => none) :=
  ⟨fun h => no (htm_at h (elem "script" (some (cs "a<b")) [] []) (by decide)), fun h => no (htm_at h (elem "p" none [] [elem "br" none [] []]) (by decide)),
   fun h => no (htm_at h (elem "SCRIPT" (some (cs "a<b")) [] []) (by decide)), fun h => no (htm_at h (elem "p" none [(.str (cs "a"), some (.str (cs "x\ny")))] []) (by decide)),
   fun h => no (htm_at h (elem "input" none [(.str (cs "checked"), none)] []) (by decide)), fun h => no (htm_at h (elem "p" none [] [elem "b" none [] []]) (by decide))⟩
end PyLean.TextLibs.Rt.Ht
