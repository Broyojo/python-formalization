import PyLean.TextLibs.Et.EscLaw

/-! What `_serialize_xml` writes for a tree, read back, is the tree. The reader is defined here from the XML grammar, not from the writer. -/

namespace PyLean.TextLibs.Et

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Op (over)
open PyLean.CoreLibs.Cli (raise tryX cs bind_run pure_run)

/-! ### A small reader of XML -/

/-- Line ends as a parser must read them (XML 1.0, 2.11): CR LF and CR alone become LF. -/
def ends : T → T
  | [] => []
  | 13 :: 10 :: r => 10 :: ends r
  | x :: r => (if x = 13 then 10 else x) :: ends r
/-- The characters up to the first one that is in `stop`, and the rest -/
def upTo (stop : List Nat) : T → T × T
  | [] => ([], [])
  | x :: r => if x ∈ stop then ([], x :: r) else (x :: (upTo stop r).1, (upTo stop r).2)
/-- Text up to the next `<`, with its line ends and references read; it must not have `]]>` in it, which is not looked at. -/
def rdText (s : T) : Option (T × T) := (unesc (ends (upTo [60] s).1)).map fun t => (t, (upTo [60] s).2)
/-- A name ends before white space, `=`, `/`, `>`, `<` and quotes. -/
def nameEnd : List Nat := cs " \t\r\n=/><\"'"
/-- ` name="value"` as often as it comes. A literal tab, LF or CR in a value is read as a space (XML 1.0, 3.3.3); a `<` is an error. -/
def rdAttrs : Nat → T → Option (List (T × T) × T)
  | 0, _ => none
  | n + 1, s => match s with
    | 32 :: r => if r.head? = some 47 then some ([], s) else
      let name := (upTo nameEnd r).1
      if name = [] then none else match (upTo nameEnd r).2 with
      | 61 :: 34 :: r => if 60 ∈ (upTo [34] r).1 then none else match (upTo [34] r).2 with
        | 34 :: r' => do
          let v ← unesc ((ends (upTo [34] r).1).map fun x => if x = 9 ∨ x = 10 ∨ x = 13 then 32 else x)
          let l ← rdAttrs n r'
          return ((name, v) :: l.1, l.2)
        | _ => none
      | _ => none
    | _ => some ([], s)
/-- The rest of an element after its attributes: ` />`, or `>` with text, children and the end tag with the same name -/
def rdBody (kids : T → Option (List N × T)) (tag : T) : T → Option (T × List N × T)
  | 32 :: 47 :: 62 :: r => some ([], [], r)
  | 62 :: r => do
    let x ← rdText r
    let l ← kids x.2
    if (60 :: 47 :: tag ++ [62]).isPrefixOf l.2 = true then some (x.1, l.1, l.2.drop (tag.length + 3)) else none
  | _ => none
/-- Elements one after the other, each with the text that follows it, up to `</` or the end -/
def rdKids : Nat → T → Option (List N × T)
  | 0, _ => none
  | n + 1, s => match s with
    | [] => some ([], [])
    | 60 :: r => if r.head? = some 47 then some ([], s) else
      let tag := (upTo nameEnd r).1
      if tag = [] then none else do
        let a ← rdAttrs ((upTo nameEnd r).2.length + 1) (upTo nameEnd r).2
        let b ← rdBody (rdKids n) tag a.2
        let t ← rdText b.2.2
        let l ← rdKids n t.2
        return (.mk tag b.1 t.1 a.1 b.2.1 :: l.1, l.2)
    | _ => none

/-! ### What is written -/

def escT (t : T) : T := t.flatMap (esc1 cdataT)
def attrT (x : T × T) : T := 32 :: x.1 ++ [61, 34] ++ x.2.flatMap (esc1 attribT) ++ [34]
/-- An element is short if it has no text and no children, and `short` allows it. -/
def N.ser (short : Bool) : N → T
  | .mk tag text tail attrs kids => 60 :: tag ++ attrs.flatMap attrT ++ (if (text.isEmpty && kids.isEmpty && short) = true then [32, 47, 62] else 62 :: escT text ++ sers kids ++ [60, 47] ++ tag ++ [62]) ++ escT tail
where sers : List N → T | [] => [] | x :: r => x.ser short ++ sers r
theorem sers_eq (short : Bool) (l : List N) : N.ser.sers short l = l.flatMap (N.ser short) := by induction l with | nil => rfl | cons x r ih => rw [N.ser.sers, ih]; rfl
/-- The names of the tags and attributes -/
def N.names : N → List T | .mk tag _ _ attrs kids => tag :: attrs.map (·.1) ++ namess kids
where namess : List N → List T | [] => [] | x :: r => names x ++ namess r
theorem mem_names {k : N} {l : List N} (h : k ∈ l) {x : T} (hx : x ∈ k.names) : x ∈ N.names.namess l := by
  induction l with
  | nil => cases h
  | cons y r ih =>
    rw [N.names.namess, List.mem_append]
    rcases List.mem_cons.1 h with rfl | h
    · exact .inl hx
    · exact .inr (ih h)

/-! ### The run -/

/-- The world of `_serialize_xml` for a dict `qn` of names: it writes to the state; `_escape_cdata` and `_escape_attrib` run their own bodies, and `_serialize_xml` for a child runs the same body again, at most `d` levels deep. -/
def serW (qn : T → Option T) (n : Nat) : Nat → World (Q T) Z
  | 0 => base _
  | d + 1 => { base _ with
    call := fun m a => match m, a with
      | "_(_)", [.the "write", .str t] => fun s => (.ok .none, (s.1 ++ t, s.2))
      | "_escape_cdata(_)", [x] => escapeCdata (escW T) x
      | "_escape_attrib(_)", [x] => escapeAttrib (escW T) x
      | "_[_]", [.the "qnames", .str t] => match qn t with | some t => give (.str t) | none => no "KeyError"
      | "_serialize_xml(_, _, _, _, short_empty_elements=_)", [w, e, q, nss, short] => do serializeXml (serW qn n d) n (w, e, q, nss, short, .none); return .none
      | m, a => (base _).call m a }
section
variable (qn : T → Option T) (n d : Nat)
theorem put_run (t s : T) (q) : writeTo (serW qn n (d + 1)) (.the "write") (.str t) (s, q) = (.ok (), (s ++ t, q)) := rfl
theorem writeText_run (t s : T) (q) : writeText (serW qn n (d + 1)) (.the "write") (.str t) (s, q) = (.ok (), (s ++ escT t, q)) := by
  unfold writeText
  cases t with
  | nil => rw [show escT [] = [] from rfl, List.append_nil]; rfl
  | cons x t =>
    refine (bind_ok (s' := (s, q)) (a := true) rfl).trans ?_
    rw [ite_eq_left rfl]
    refine (bind_ok (s' := (s, q)) (a := Z.str (escT (x :: t))) ?_).trans rfl
    exact cdata_run (x :: t) (s, q)
theorem writeTail_run (t : N) (s : T) (q) : writeTail (serW qn n (d + 1)) (.the "write") (.node t) (s, q) = (.ok (), (s ++ escT t.tail, q)) := by
  have := writeText_run qn n d t.tail s q
  unfold writeText at this; unfold writeTail
  exact (bind_ok (s' := (s, q)) (a := Z.str t.tail) rfl).trans this
theorem xmlAttr_run (x : T × T) (h : qn x.1 = some x.1) (s : T) (q) : xmlAttr (serW qn n (d + 1)) (.the "write") (.the "qnames") (.tup [.str x.1, .str x.2]) (s, q) = (.ok (), (s ++ attrT x, q)) := by
  unfold xmlAttr
  have h1 : idx (serW qn n (d + 1)) (.the "qnames") (.str x.1) (s, q) = (.ok (.str x.1), (s, q)) := by
    show (match qn x.1 with | some t => give (.str t) | none => no "KeyError" : M (Q T) Z Z) (s, q) = _; rw [h]; rfl
  refine (bind_ok (s' := (s, q)) (a := (Z.str x.1, Z.str x.2)) rfl).trans ?_
  refine (bind_ok (s' := (s, q)) (a := false) rfl).trans ?_
  refine (bind_ok (s' := (s, q)) (a := Z.str x.1) rfl).trans ?_
  refine (bind_ok (s' := (s, q)) (a := false) rfl).trans ?_
  refine (bind_ok (s' := (s, q)) (a := Z.str (x.2.flatMap (esc1 attribT))) (attrib_run x.2 (s, q))).trans ?_
  refine (bind_ok h1).trans ?_
  refine (bind_ok (s' := (s, q)) (a := x.1) rfl).trans ((bind_ok (s' := (s, q)) (a := x.2.flatMap (esc1 attribT)) rfl).trans ?_)
  refine (put_run qn n d _ s q).trans ?_
  rw [show cs " " = [32] from rfl, show cs "=\"" = [61, 34] from rfl, show cs "\"" = [34] from rfl]; simp [attrT]
end
/-- The number of elements and attributes -/
def N.big : N → Nat | .mk _ _ _ attrs l => 1 + attrs.length + bigs l
where bigs : List N → Nat | [] => 0 | x :: r => big x + bigs r
theorem N.big_pos : ∀ t : N, 0 < big t | .mk .. => by unfold big; omega
theorem mem_big {x : N} : ∀ {l : List N}, x ∈ l → x.big ≤ N.big.bigs l
  | y :: r, h => by
    unfold N.big.bigs
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := mem_big h; omega
theorem len_big : ∀ l : List N, l.length ≤ N.big.bigs l
  | [] => by simp [N.big.bigs]
  | x :: r => by have := len_big r; have := x.big_pos; simp only [N.big.bigs, List.length_cons]; omega
/-- For any tree and any dict of names that takes each name of the tree to itself, without namespaces: `_serialize_xml` writes `ser`. -/
theorem ser_run (qn : T → Option T) (short : Bool) (n : Nat) : ∀ (d : Nat) (t : N) (nss kw : Z) (s : T) (q), nss.truth = false → t.big ≤ d → t.big ≤ n → (∀ x ∈ t.names, qn x = some x) →
    serializeXml (serW qn n d) n (.the "write", .node t, .the "qnames", nss, .bo short, kw) (s, q) = (.ok (), (s ++ t.ser short, q)) := by
  intro d; induction d with
  | zero => intro t _ _ _ _ _ h; have := t.big_pos; omega
  | succ d ih =>
    intro t nss kw s q hns hd hn hq
    obtain ⟨tag, text, tail, attrs, kids⟩ := t
    have hb : N.big (.mk tag text tail attrs kids) = 1 + attrs.length + N.big.bigs kids := by rw [N.big]
    rw [hb] at hd hn
    have hkl := len_big kids
    have hnames : ∀ x, x ∈ N.names (.mk tag text tail attrs kids) ↔ x = tag ∨ (x ∈ attrs.map (·.1)) ∨ x ∈ N.names.namess kids := by intro x; rw [N.names]; simp
    have htag : qn tag = some tag := hq _ ((hnames _).2 (.inl rfl))
    have hkids (s : T) (q) : over (serW qn n (d + 1)) n (.node (.mk tag text tail attrs kids)) () (fun _ e => do_ (serW qn n (d + 1)) "_serialize_xml(_, _, _, _, short_empty_elements=_)" [.the "write", e, .the "qnames", (serW qn n (d + 1)).none, .bo short]) (s, q)
        = (.ok (), (s ++ N.ser.sers short kids, q)) := by
      rw [sers_eq]
      refine over_add (l := kids) rfl Z.node rfl _ (by omega) ?_
      intro k hk c q
      have hs := mem_big hk
      have := ih k .none .none c q rfl (by omega) (by omega) (fun x hx => hq x ((hnames x).2 (.inr (.inr (mem_names hk hx)))))
      exact (bind_ok (a := Z.none) (s' := (c ++ k.ser short, q)) ((bind_ok this).trans rfl)).trans rfl
    have hattrs (s : T) (q) : writeAttrs (serW qn n (d + 1)) n (.the "write") nss (.node (.mk tag text tail attrs kids)) (xmlAttr (serW qn n (d + 1)) (.the "write") (.the "qnames")) (s, q) = (.ok (), (s ++ attrs.flatMap attrT, q)) := by
      unfold writeAttrs
      refine (bind_ok (s' := (s, q)) (a := pairsZ attrs) rfl).trans ((bind_ok (s' := (s, q)) (a := pairsZ attrs) rfl).trans ?_)
      cases hA : attrs with
      | nil =>
        refine (bind_ok (s' := (s, q)) (a := false) rfl).trans ?_
        rw [ite_eq_right Bool.false_ne_true]
        refine (bind_ok (s' := (s, q)) (a := false) ?_).trans ?_
        · show (Except.ok nss.truth, _) = _; rw [hns]
        · dsimp only; rw [ite_eq_right Bool.false_ne_true, List.flatMap_nil, List.append_nil]; rfl
      | cons a l =>
        refine (bind_ok (s' := (s, q)) (a := true) rfl).trans ?_
        rw [ite_eq_left rfl]
        refine (bind_ok (s' := (s, q)) (a := true) rfl).trans ?_
        dsimp only; rw [ite_eq_left rfl]
        refine (bind_ok (s' := (s, q)) (a := false) ?_).trans ?_
        · show (Except.ok nss.truth, _) = _; rw [hns]
        rw [ite_eq_right Bool.false_ne_true, ← hA]
        refine over_add (l := attrs) rfl (fun x : T × T => Z.tup [.str x.1, .str x.2]) rfl _ (by omega) ?_
        intro x hx c q
        exact xmlAttr_run qn n d x (hq _ ((hnames _).2 (.inr (.inl (List.mem_map_of_mem hx))))) c q
    have hidx (s : T) (q) : idx (serW qn n (d + 1)) (.the "qnames") (.str tag) (s, q) = (.ok (.str tag), (s, q)) := by
      show (match qn tag with | some t => give (.str t) | none => no "KeyError" : M (Q T) Z Z) (s, q) = _; rw [htag]; rfl
    have hlong (s : T) (q) : isLong (serW qn n (d + 1)) (.str text) (.node (.mk tag text tail attrs kids)) (.bo short) (s, q) = (.ok (!(text.isEmpty && kids.isEmpty && short)), (s, q)) := by
      unfold isLong
      cases text with
      | cons a t => rfl
      | nil =>
        cases kids with
        | cons a t =>
          refine (bind_ok (s' := (s, q)) (a := false) rfl).trans ?_
          rw [ite_eq_right Bool.false_ne_true]
          refine (bind_ok (s' := (s, q)) (a := ((a :: t).length : Int)) rfl).trans ?_
          rw [ite_eq_left (by simp; omega)]; rfl
        | nil => cases short <;> rfl
    unfold serializeXml writeNode; dsimp only
    refine (bind_ok (s' := (s, q)) (a := Z.str tag) rfl).trans ((bind_ok (s' := (s, q)) (a := Z.str text) rfl).trans ?_)
    rw [ite_eq_right (show ¬(serW qn n (d + 1)).same (.str tag) ((serW qn n (d + 1)).glob "Comment") = true from Bool.false_ne_true),
      ite_eq_right (show ¬(serW qn n (d + 1)).same (.str tag) ((serW qn n (d + 1)).glob "ProcessingInstruction") = true from Bool.false_ne_true)]
    have hw := writeTail_run qn n d (.mk tag text tail attrs kids)
    rw [N.ser, show escT tail = escT (N.mk tag text tail attrs kids).tail from rfl, ← List.append_assoc]
    refine (bind_ok (a := ()) ?_).trans (hw _ q)
    refine (bind_ok (hidx s q)).trans ?_
    rw [ite_eq_right (show ¬(serW qn n (d + 1)).isNone (.str tag) = true from Bool.false_ne_true)]
    refine (bind_ok (s' := (s, q)) (a := Z.str (60 :: tag)) rfl).trans ?_
    refine (bind_ok (put_run qn n d _ s q)).trans ((bind_ok (hattrs _ q)).trans ((bind_ok (hlong _ q)).trans ?_))
    cases hl : (text.isEmpty && kids.isEmpty && short) with
    | true =>
      rw [ite_eq_right (by simp), ite_eq_left rfl]
      refine (put_run qn n d _ _ q).trans ?_
      rw [show cs " />" = [32, 47, 62] from rfl]; simp
    | false =>
      rw [ite_eq_left (by simp), ite_eq_right Bool.false_ne_true]
      refine (bind_ok (put_run qn n d _ _ q)).trans ((bind_ok (writeText_run qn n d text _ q)).trans ((bind_ok (hkids _ q)).trans ?_))
      unfold writeEnd
      refine (bind_ok (s' := (_, q)) (a := Z.str (cs "</" ++ tag)) rfl).trans ((bind_ok (s' := (_, q)) (a := Z.str (cs "</" ++ tag ++ cs ">")) rfl).trans ?_)
      refine (put_run qn n d _ _ q).trans ?_
      rw [show cs "</" = [60, 47] from rfl, show cs ">" = [62] from rfl]; simp

/-! ### Reading it back -/

theorem upTo_run {stop : List Nat} {rest : T} (hr : ∀ x r, rest = x :: r → x ∈ stop) : ∀ {a : T}, (∀ x ∈ a, x ∉ stop) → upTo stop (a ++ rest) = (a, rest)
  | [], _ => by
    cases rest with
    | nil => rfl
    | cons x r => rw [List.nil_append, upTo, ite_eq_left (hr x r rfl)]
  | y :: a, h => by
    rw [List.cons_append, upTo, ite_eq_right (h y List.mem_cons_self), upTo_run hr fun x hx => h x (List.mem_cons_of_mem _ hx)]
theorem ends_id : ∀ {t : T}, 13 ∉ t → ends t = t
  | [], _ => rfl
  | x :: r, h => by
    simp only [List.mem_cons, not_or] at h
    have hx : x ≠ 13 := fun e => h.1 e.symm
    rw [ends.eq_def]; split
    · next e => cases e
    · next e => simp only [List.cons.injEq] at e; exact absurd e.1 hx
    · next e => simp only [List.cons.injEq] at e; obtain ⟨rfl, rfl⟩ := e; rw [ite_eq_right hx, ends_id h.2]
/-- After a text comes the end or a `<`. -/
def Stops (rest : T) : Prop := ∀ x r, rest = x :: r → x = 60
theorem rdText_run {t rest : T} (ht : 13 ∉ t) (hr : Stops rest) : rdText (escT t ++ rest) = some (t, rest) := by
  have h60 : 60 ∉ escT t := not_in_esc rfl (by decide) t
  have h13 : 13 ∉ escT t := by
    intro h; obtain ⟨x, hx, h⟩ := List.mem_flatMap.1 h
    unfold esc1 at h; split at h
    · next r e => exact (by decide : ∀ p ∈ cdataT, 13 ∉ p.2) _ (lookup_mem e) h
    · simp at h; subst h; exact ht hx
  unfold rdText
  rw [upTo_run (fun x r e => by simp [hr x r e]) (fun x hx => by simp only [List.mem_singleton]; rintro rfl; exact h60 hx)]
  dsimp only; rw [ends_id h13]; unfold escT; rw [unesc_esc refs_cdata]; rfl
/-- A name: not empty, without white space, `=`, `/`, `>`, `<` and quotes. All names of XML are of this kind. -/
def Name (t : T) : Prop := t ≠ [] ∧ ∀ x ∈ t, x ∉ nameEnd
theorem rdAttrs_run {rest : T} (hr : rest.head? = some 62 ∨ ∃ r, rest = 32 :: 47 :: r) : ∀ (l : List (T × T)) (n : Nat), l.length < n → (∀ x ∈ l, Name x.1) → rdAttrs n (l.flatMap attrT ++ rest) = some (l, rest)
  | [], n + 1, _, _ => by
    rcases hr with h | ⟨r, rfl⟩
    · cases rest with
      | nil => simp at h
      | cons x r => simp at h; subst h; rfl
    · rfl
  | (k, v) :: l, n + 1, hn, h => by
    have hk := h (k, v) List.mem_cons_self
    obtain ⟨c, k', hk'⟩ : ∃ c k', k = c :: k' := by cases k with | nil => exact absurd rfl hk.1 | cons c k' => exact ⟨c, k', rfl⟩
    have ih := rdAttrs_run hr l n (by simpa using hn) fun x hx => h x (List.mem_cons_of_mem _ hx)
    have hv := none_in_esc (l := attribT) (out := cs "<\"\t\n\r") (by decide) v
    generalize hE : v.flatMap (esc1 attribT) = ev at hv
    have hu : unesc ev = some v := by rw [← hE]; exact unesc_esc refs_attrib v
    have hm (c : Nat) (hc : c ∈ cs "<\"\t\n\r") : c ∉ ev := hv c hc
    have e : ((k, v) :: l).flatMap attrT ++ rest = 32 :: (k ++ (61 :: 34 :: (ev ++ (34 :: (l.flatMap attrT ++ rest))))) := by
      rw [List.flatMap_cons]; unfold attrT; rw [hE]; simp
    have hc : c ≠ 47 := by rintro rfl; exact hk.2 47 (by simp [hk']) (by decide)
    rw [e, rdAttrs]
    rw [ite_eq_right (by rw [hk']; simpa using hc)]
    rw [upTo_run (a := k) (by intro x r e; simp only [List.cons.injEq] at e; rw [← e.1]; decide) hk.2]
    dsimp only; rw [ite_eq_right hk.1]
    have hv := upTo_run (stop := [34]) (rest := 34 :: (l.flatMap attrT ++ rest)) (a := ev) (by intro x r e; simp only [List.cons.injEq] at e; rw [← e.1]; decide) (fun x hx => by simp only [List.mem_singleton]; rintro rfl; exact hm 34 (by decide) hx)
    generalize hV : ev ++ 34 :: (l.flatMap attrT ++ rest) = V at hv
    show (if 60 ∈ (upTo [34] V).1 then _ else _) = _
    rw [hv]; dsimp only
    rw [ite_eq_right (hm 60 (by decide)), ends_id (hm 13 (by decide))]
    show Option.bind _ _ = _
    have : (ev.map fun x => if x = 9 ∨ x = 10 ∨ x = 13 then 32 else x) = ev := by
      conv => rhs; rw [← List.map_id ev]
      apply List.map_congr_left; intro x hx
      rw [ite_eq_right]; rfl
      rintro (rfl | rfl | rfl)
      · exact hm 9 (by decide) hx
      · exact hm 10 (by decide) hx
      · exact hm 13 (by decide) hx
    rw [this, hu, ih]; rfl
/-- What the law asks of a tree: tags and names of attributes are names, and no text and tail has a CR. Values of attributes are any texts. -/
def N.Legal : N → Prop | .mk tag text tail attrs kids => Name tag ∧ (∀ x ∈ attrs, Name x.1) ∧ 13 ∉ text ∧ 13 ∉ tail ∧ legals kids
where legals : List N → Prop | [] => True | x :: r => Legal x ∧ legals r
theorem attrs_len (l : List (T × T)) (r : T) : l.length ≤ (l.flatMap attrT ++ r).length := by
  induction l with
  | nil => simp
  | cons x l ih => rw [List.flatMap_cons]; simp only [List.length_append, List.length_cons, attrT] at ih ⊢; omega
theorem rdKids_run (short : Bool) : ∀ (n : Nat) (l : List N) (rest : T), N.size.sizes l < n → N.Legal.legals l → (rest = [] ∨ ∃ r, rest = 60 :: 47 :: r) → rdKids n (N.ser.sers short l ++ rest) = some (l, rest) := by
  intro n; induction n with
  | zero => intro _ _ h; omega
  | succ n ih =>
    intro l rest hn hl hr
    have stops : Stops rest := by rintro x r rfl; rcases hr with h | ⟨r, h⟩ <;> simp at h; exact h.1
    cases l with
    | nil => rcases hr with rfl | ⟨r, rfl⟩ <;> rfl
    | cons x r =>
      obtain ⟨tag, text, tail, attrs, kids⟩ := x
      rw [N.Legal.legals, N.Legal] at hl
      obtain ⟨⟨ht, ha, hx, hy, hk⟩, hl⟩ := hl
      rw [N.size.sizes, N.size] at hn
      obtain ⟨c, tag', htag⟩ : ∃ c k', tag = c :: k' := by cases tag with | nil => exact absurd rfl ht.1 | cons c k' => exact ⟨c, k', rfl⟩
      have hc : c ≠ 47 := by rintro rfl; exact ht.2 47 (by simp [htag]) (by decide)
      have hmore := ih r rest (by omega) hl hr
      have hstop : Stops (N.ser.sers short r ++ rest) := by
        intro y z e
        cases r with
        | nil => exact stops y z e
        | cons x r => cases x; rw [N.ser.sers, N.ser] at e; simp at e; exact e.1.symm
      have htail := rdText_run hy hstop
      rw [N.ser.sers, N.ser]
      generalize hB : (if (text.isEmpty && kids.isEmpty && short) = true then [32, 47, 62] else 62 :: escT text ++ N.ser.sers short kids ++ [60, 47] ++ tag ++ [62]) = body
      have e : 60 :: tag ++ attrs.flatMap attrT ++ body ++ escT tail ++ N.ser.sers short r ++ rest = 60 :: (tag ++ (attrs.flatMap attrT ++ (body ++ (escT tail ++ (N.ser.sers short r ++ rest))))) := by simp
      rw [e]
      have hbody : (body ++ (escT tail ++ (N.ser.sers short r ++ rest))).head? = some 62 ∨ ∃ z, body ++ (escT tail ++ (N.ser.sers short r ++ rest)) = 32 :: 47 :: z := by
        rw [← hB]; split
        · exact .inr ⟨_, rfl⟩
        · exact .inl rfl
      have hname := upTo_run (stop := nameEnd) (a := tag) (rest := attrs.flatMap attrT ++ (body ++ (escT tail ++ (N.ser.sers short r ++ rest)))) (by
        intro y z e
        cases attrs with
        | nil =>
          rcases hbody with h | ⟨z', h⟩
          · rw [List.flatMap_nil, List.nil_append] at e; rw [e] at h; simp at h; subst h; decide
          · rw [List.flatMap_nil, List.nil_append, h] at e; simp only [List.cons.injEq] at e; rw [← e.1]; decide
        | cons a l => rw [List.flatMap_cons] at e; simp only [attrT, List.cons_append, List.cons.injEq] at e; rw [← e.1]; decide) ht.2
      have hat := rdAttrs_run hbody attrs ((attrs.flatMap attrT ++ (body ++ (escT tail ++ (N.ser.sers short r ++ rest)))).length + 1) (by have := attrs_len attrs (body ++ (escT tail ++ (N.ser.sers short r ++ rest))); omega) ha
      have hb : rdBody (rdKids n) tag (body ++ (escT tail ++ (N.ser.sers short r ++ rest))) = some (text, kids, escT tail ++ (N.ser.sers short r ++ rest)) := by
        rw [← hB]; split
        · next h => simp only [Bool.and_eq_true, List.isEmpty_iff] at h; obtain ⟨⟨rfl, rfl⟩, _⟩ := h; rfl
        · have e : 62 :: escT text ++ N.ser.sers short kids ++ [60, 47] ++ tag ++ [62] ++ (escT tail ++ (N.ser.sers short r ++ rest)) = 62 :: (escT text ++ (N.ser.sers short kids ++ (60 :: 47 :: (tag ++ (62 :: (escT tail ++ (N.ser.sers short r ++ rest))))))) := by simp
          have hs : Stops (N.ser.sers short kids ++ (60 :: 47 :: (tag ++ (62 :: (escT tail ++ (N.ser.sers short r ++ rest)))))) := by
            intro y z e
            cases kids with
            | nil => rw [N.ser.sers] at e; simp at e; exact e.1.symm
            | cons x r => cases x; rw [N.ser.sers, N.ser] at e; simp at e; exact e.1.symm
          rw [e, rdBody, rdText_run hx hs]
          refine (congrArg (fun o => Option.bind o _) (ih kids _ (by omega) hk (.inr ⟨_, rfl⟩))).trans ?_
          have hp : (60 :: 47 :: tag ++ [62]).isPrefixOf (60 :: 47 :: (tag ++ 62 :: (escT tail ++ (N.ser.sers short r ++ rest)))) = true := by
            rw [List.isPrefixOf_iff_prefix]; exact ⟨escT tail ++ (N.ser.sers short r ++ rest), by simp⟩
          have hd : (60 :: 47 :: (tag ++ 62 :: (escT tail ++ (N.ser.sers short r ++ rest)))).drop (tag.length + 3) = escT tail ++ (N.ser.sers short r ++ rest) := by
            rw [show 60 :: 47 :: (tag ++ 62 :: (escT tail ++ (N.ser.sers short r ++ rest))) = (60 :: 47 :: tag ++ [62]) ++ (escT tail ++ (N.ser.sers short r ++ rest)) by simp]
            exact List.drop_left' (by simp)
          show (if _ then _ else _) = _
          rw [ite_eq_left hp, hd]
      rw [rdKids]
      rw [ite_eq_right (by rw [htag]; simpa using hc), hname]
      dsimp only; rw [ite_eq_right ht.1, hat]
      refine (congrArg (fun o => Option.bind o _) hb).trans ?_
      refine (congrArg (fun o => Option.bind o _) htail).trans ?_
      refine (congrArg (fun o => Option.bind o _) hmore).trans rfl
/-- The document that is read: elements with the text after each -/
def readXml (s : T) : Option (List N) := match rdKids (s.length + 1) s with | some (l, []) => some l | _ => none
mutual
theorem size_ser (short : Bool) : ∀ t : N, t.size ≤ (t.ser short).length
  | .mk tag text tail attrs kids => by
    have := sizes_ser short kids
    rw [N.size, N.ser]; split
    · next h => simp only [Bool.and_eq_true, List.isEmpty_iff] at h; obtain ⟨⟨_, rfl⟩, _⟩ := h; simp [N.size.sizes]
    · simp only [List.length_append, List.length_cons]; omega
theorem sizes_ser (short : Bool) : ∀ l : List N, N.size.sizes l ≤ (N.ser.sers short l).length
  | [] => by simp [N.size.sizes]
  | x :: r => by have := size_ser short x; have := sizes_ser short r; rw [N.size.sizes, N.ser.sers, List.length_append]; omega
end
/-- For any legal tree, any dict of names that takes each name of the tree to itself, with no namespaces, and both values of `short_empty_elements`: `_serialize_xml` writes a text, and reading that gives exactly the tree, its tail included. -/
def SerLaw : Prop := ∀ (t : N) (qn : T → Option T) (short : Bool) (nss kw : Z) (n d : Nat), t.Legal → (∀ x ∈ t.names, qn x = some x) → nss.truth = false → t.big ≤ d → t.big ≤ n →
  ∃ s : T, serializeXml (serW qn n d) n (.the "write", .node t, .the "qnames", nss, .bo short, kw) ([], []) = (.ok (), (s, [])) ∧ readXml s = some [t]
theorem serLaw_proven : SerLaw := by
  intro t qn short nss kw n d hl hq hns hd hn
  refine ⟨t.ser short, by rw [ser_run qn short n d t nss kw [] [] hns hd hn hq, List.nil_append], ?_⟩
  have h := rdKids_run short ((t.ser short).length + 1) [t] [] (by have := size_ser short t; simp only [N.size.sizes]; omega) ⟨hl, trivial⟩ (.inl rfl)
  rw [show N.ser.sers short [t] ++ [] = t.ser short by simp [N.ser.sers]] at h
  unfold readXml; rw [h]
end PyLean.TextLibs.Et
