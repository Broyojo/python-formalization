import PyLean.TextLibs.Et.EscLaw
import PyLean.TextLibs.Et.C14n

/-! What a canonical start tag is, and that the order in which the attributes were added has no part in it. -/

namespace PyLean.TextLibs.Et

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Op (over)
open PyLean.CoreLibs.Cli (raise tryX cs bind_run pure_run)

/-- The dict of parsed names, the list that becomes the attributes, and the written text -/
structure Can where
  dict : T → Option Z
  out : List (T × T)
  text : T
def tupZ (x : T × T) : Z := .tup [.str x.1, .str x.2]
/-- What the world is made of: the attributes `l` in the order in which they were added, `fn` for `_qname` (the name with its prefix, the name without, the URI), `srt` for the sort of pairs of texts, `names` for the sort of a set of names -/
structure CanIn where
  l : List (T × T)
  fn : T → T × T × T
  srt : List (T × T) → List (T × T)
  names : List T → List T
/-- The world of `C14NWriterTarget._start` for a target without lists of excluded or qname-aware attributes. The attribute dict gives its keys and items in the order in which they were added, if a body asks for them. -/
def canW (c : CanIn) : World (Q Can) Z := { base _ with
  attr := fun m o => match m, o with
    | "_exclude_attrs", .self | "_find_qname_aware_attrs", .self => give .none
    | "_qname", .self => give (.the "qname")
    | "_preserve_space", .self => give (.the "keep")
    | "_write", .self => give (.the "write")
    | "_ns_stack", .self => give (.the "ns")
    | m, _ => no m
  setattr := fun m o _ => match m, o with | "_root_seen", .self => give () | m, _ => no m
  truth := fun o => match o with
    | .the "attrs" => give !c.l.isEmpty
    | .the "out" => fun s => (.ok (!s.1.out.isEmpty), s)
    | o => give o.truth
  triple := fun o => match o with | .tup [a, b, c] => give (a, b, c) | _ => no "TypeError"
  call := fun m a => match m, a with
    | "iter(_)", [.the "attrs"] => push (c.l.map fun x => .str x.1)
    | "iter(_)", [.the "items"] => push (c.l.map tupZ)
    | "iter(_)", [.the "out"] => fun s => push (s.1.out.map tupZ) s
    | "_.items()", [.the "attrs"] => give (.the "items")
    | "sorted(_)", [.the "items"] => give (.list ((c.srt c.l).map tupZ))
    | "{_, *_}", [.str t, .the "attrs"] => give (.tup [.the "set", .str t])
    | "sorted(_, key=lambda n: n.split('}', 1))", [.tup [.the "set", .str t]] => give (.list ((c.names (t :: c.l.map (·.1))).map .str))
    | "{}", [] => give (.the "dict")
    | "[]", [] => fun s => (.ok (.the "out"), ({ s.1 with out := [] }, s.2))
    | "_(_)", [.the "qname", .str t] => give (.tup [.str (c.fn t).1, .str (c.fn t).2.1, .str (c.fn t).2.2])
    | "_(_)", [.the "write", .str t] => fun s => (.ok .none, ({ s.1 with text := s.1.text ++ t }, s.2))
    | "_[_] = _", [.the "dict", .str t, v] => fun s => (.ok .none, ({ s.1 with dict := fun x => if x = t then some v else s.1.dict x }, s.2))
    | "_[_]", [.the "dict", .str t] => fun s => match s.1.dict t with | some v => (.ok v, s) | none => no "KeyError" s
    | "_[_]", [.tup (a :: _), .int 0] => give a
    | "_.append(_)", [.the "out", .tup [.str a, .str b]] => fun s => (.ok .none, ({ s.1 with out := s.1.out ++ [(a, b)] }, s.2))
    | "_.append(_)", [.the "ns", _] | "_.append(_)", [.the "keep", _] => give .none
    | "_.sort()", [.the "out"] => fun s => (.ok .none, ({ s.1 with out := c.srt s.1.out }, s.2))
    | "_.get(_)", [.the "attrs", .str t] => give (match c.l.lookup t with | some v => .str v | none => .none)
    | "_ == _", [.str a, .str b] => give (.bo (decide (a = b)))
    | "_[-1]", [.the "keep"] => give (.bo false)
    | "_escape_attrib_c14n(_)", [x] => escapeAttribC14n (escW Can) x
    | m, a => (base _).call m a }
/-- ` name="value"` with the escapes of C14N -/
def canPair (x : T × T) : T := 32 :: x.1 ++ [61, 34] ++ x.2.flatMap (esc1 attribC) ++ [34]
/-- A namespace `(uri, prefix)` as an attribute -/
def declPair (x : T × T) : T × T := (if x.2 = [] then cs "xmlns" else cs "xmlns:" ++ x.2, x.1)
/-- An attribute with its written name -/
def namePair (fn : T → T × T × T) (x : T × T) : T × T := (if (fn x.1).2.2 = [] then (fn x.1).2.1 else (fn x.1).1, x.2)
/-- The canonical start tag: the declarations sorted, then the attributes sorted -/
def canon (c : CanIn) (tag : T) (new : List (T × T)) : T :=
  60 :: (c.fn tag).1 ++ (c.srt (new.map declPair) ++ (c.srt c.l).map (namePair c.fn)).flatMap canPair ++ [62]
theorem over_st {β : Type} {W : World (Q Can) Z} (hn : W.next = next_) {o : Z} {l : List Z} {body : β → Z → M (Q Can) Z β} (f : β → Z → Can → β × Can) (P : β → Can → Prop)
    {n : Nat} {b : β} {c : Can} {r : List (List Z)} (hi : W.call "iter(_)" [o] (c, r) = (.ok .it, (c, l :: r))) (hl : l.length < n) (hp : P b c)
    (hb : ∀ x ∈ l, ∀ b c q, P b c → body b x (c, q) = (.ok (f b x c).1, ((f b x c).2, q)) ∧ P (f b x c).1 (f b x c).2) :
    over W n o b body (c, r) = (.ok (l.foldl (fun p x => f p.1 x p.2) (b, c)).1, ((l.foldl (fun p x => f p.1 x p.2) (b, c)).2, r)) := by
  unfold over; rw [bind_ok hi]; exact (for_run hn f P l n b c r hl hp hb).1
section
variable (c : CanIn)
def parsedZ (fn : T → T × T × T) (t : T) : Z := .tup [.str (fn t).1, .str (fn t).2.1, .str (fn t).2.2]
theorem parsed_run (tag : T) (n : Nat) (hn : (c.names (tag :: c.l.map (·.1))).length < n) (s : Can) (q) :
    ∃ d : T → Option Z, parsedQnames (canW c) n .self (.tup [.the "set", .str tag]) (s, q) = (.ok (.the "dict"), ({ s with dict := d }, q)) ∧ ∀ t ∈ c.names (tag :: c.l.map (·.1)), d t = some (parsedZ c.fn t) := by
  let f : Unit → Z → Can → Unit × Can := fun _ x s => ((), match x with | .str t => { s with dict := fun y => if y = t then some (parsedZ c.fn t) else s.dict y } | _ => s)
  have hl := over_st (W := canW c) rfl (o := .list ((c.names (tag :: c.l.map (·.1))).map .str)) (body := fun (_ : Unit) x => do do_ (canW c) "_[_] = _" [.the "dict", x, ← (canW c).call "_(_)" [.the "qname", x]]) f (fun _ _ => True) (n := n) (b := ()) (c := s) (r := q) rfl (by simpa using hn) trivial (by
    intro x hx b s q _; obtain ⟨t, _, rfl⟩ := List.mem_map.1 hx; exact ⟨rfl, trivial⟩)
  have hf : ∀ (l : List T) (s : Can), ∃ d, ((l.map Z.str).foldl (fun p x => f p.1 x p.2) ((), s)).2 = { s with dict := d } ∧ ∀ t, (t ∈ l ∨ s.dict t = some (parsedZ c.fn t)) → d t = some (parsedZ c.fn t) := by
    intro l; induction l with
    | nil => intro s; exact ⟨s.dict, rfl, by simp⟩
    | cons a l ih =>
      intro s; obtain ⟨d, h1, h2⟩ := ih (f () (.str a) s).2
      refine ⟨d, h1, fun t ht => h2 t ?_⟩
      by_cases hta : t = a
      · right; subst hta; show (if t = t then _ else _) = _; rw [ite_eq_left rfl]
      · rcases ht with ht | ht
        · exact .inl ((List.mem_cons.1 ht).resolve_left hta)
        · right; show (if t = a then _ else _) = _; rw [ite_eq_right hta]; exact ht
  obtain ⟨d, h1, h2⟩ := hf (c.names (tag :: c.l.map (·.1))) s
  refine ⟨d, ?_, fun t ht => h2 t (.inl ht)⟩
  unfold parsedQnames
  refine (bind_ok (a := Z.the "qname") (s' := (s, q)) rfl).trans ((bind_ok (a := Z.list ((c.names (tag :: c.l.map (·.1))).map .str)) (s' := (s, q)) rfl).trans ((bind_ok (a := Z.the "dict") (s' := (s, q)) rfl).trans ((bind_ok hl).trans ?_)))
  rw [h1]; rfl
theorem decl_run (new : List (T × T)) (n : Nat) (hn : new.length < n) (hs : c.srt [] = []) (s : Can) (q) :
    declList (canW c) n (.list (new.map tupZ)) (s, q) = (.ok (.the "out"), ({ s with out := c.srt (new.map declPair) }, q)) := by
  unfold declList
  cases new with
  | nil => rw [show List.map declPair [] = [] from rfl, hs]; rfl
  | cons a new =>
    generalize hN : a :: new = N at hn
    refine (bind_ok (a := true) (s' := (s, q)) (by rw [← hN]; rfl)).trans ?_
    rw [ite_eq_left rfl]
    refine Eq.trans (bind_ok (m := (canW c).call "[]" []) (a := Z.the "out") (s' := ({ s with out := [] }, q)) rfl) ?_
    let f : Unit → Z → Can → Unit × Can := fun _ x s => ((), match x with | .tup [.str a, .str b] => { s with out := s.out ++ [declPair (a, b)] } | _ => s)
    have hf : ∀ (l : List (T × T)) (s : Can), ((l.map tupZ).foldl (fun p x => f p.1 x p.2) ((), s)).2 = { s with out := s.out ++ l.map declPair } := by
      intro l; induction l with
      | nil => intro s; simp
      | cons a l ih => intro s; exact (ih _).trans (by simp [tupZ])
    refine (bind_ok (over_st (W := canW c) rfl (l := N.map tupZ) f (fun _ _ => True) rfl (by simpa using hn) trivial ?_)).trans ?_
    · intro x hx b s q _; obtain ⟨⟨u, p⟩, _, rfl⟩ := List.mem_map.1 hx
      refine ⟨?_, trivial⟩
      cases p <;> rfl
    · rw [hf, List.nil_append]; rfl
theorem put_attrs (n : Nat) (hn : (c.srt c.l).length < n) (hs : (c.srt c.l).Perm c.l) (s : Can) (q) (hd : ∀ x ∈ c.l, s.dict x.1 = some (parsedZ c.fn x.1)) :
    putAttrs (canW c) n (.the "attrs") .none (.the "dict") (.the "dict") (.the "out") (s, q) = (.ok (), ({ s with out := s.out ++ (c.srt c.l).map (namePair c.fn) }, q)) := by
  unfold putAttrs
  refine (bind_ok (a := !c.l.isEmpty) (s' := (s, q)) rfl).trans ?_
  cases hl : c.l with
  | nil =>
    rw [ite_eq_right (by simp)]
    rw [hl] at hs; rw [List.Perm.eq_nil hs]; simp; rfl
  | cons a l =>
    rw [ite_eq_left (by simp), ← hl]
    refine (bind_ok (a := Z.the "items") (s' := (s, q)) rfl).trans ((bind_ok (a := Z.list ((c.srt c.l).map tupZ)) (s' := (s, q)) rfl).trans ?_)
    let f : Unit → Z → Can → Unit × Can := fun _ x s => ((), match x with | .tup [.str a, .str b] => { s with out := s.out ++ [namePair c.fn (a, b)] } | _ => s)
    have hf : ∀ (l : List (T × T)) (s : Can), ((l.map tupZ).foldl (fun p x => f p.1 x p.2) ((), s)).2 = { s with out := s.out ++ l.map (namePair c.fn) } := by
      intro l; induction l with
      | nil => intro s; simp
      | cons a l ih => intro s; exact (ih _).trans (by simp [tupZ])
    refine (over_st (W := canW c) rfl (l := (c.srt c.l).map tupZ) f (fun _ s => ∀ x ∈ c.l, s.dict x.1 = some (parsedZ c.fn x.1)) rfl (by simpa using hn) hd ?_).trans ?_
    · intro x hx0 b s q hd; obtain ⟨⟨k, v⟩, hx, rfl⟩ := List.mem_map.1 hx0
      refine ⟨?_, hd⟩
      have h := hd _ (hs.mem_iff.1 hx)
      have h1 : idx (canW c) (.the "dict") (.str k) (s, q) = (.ok (parsedZ c.fn k), (s, q)) := by
        show (match s.dict k with | some v => _ | none => _) = _; rw [h]
      unfold putAttr
      refine (bind_ok (a := (Z.str k, Z.str v)) (s' := (s, q)) rfl).trans ((bind_ok (a := false) (s' := (s, q)) rfl).trans ?_)
      dsimp only; rw [ite_eq_right Bool.false_ne_true]
      refine (bind_ok (a := Z.str v) (s' := (s, q)) rfl).trans ((bind_ok h1).trans ((bind_ok (a := (Z.str (c.fn k).1, Z.str (c.fn k).2.1, Z.str (c.fn k).2.2)) (s' := (s, q)) rfl).trans ?_))
      show _ = (Except.ok (), ({ s with out := s.out ++ [(if (c.fn k).2.2 = [] then (c.fn k).2.1 else (c.fn k).1, v)] }, q))
      cases (c.fn k).2.2 <;> rfl
    · rw [hf]
theorem write_run (tag : T) (n : Nat) (s : Can) (q) (hn : s.out.length < n) (hd : s.dict tag = some (parsedZ c.fn tag)) :
    writeStart (canW c) n (.the "write") (.the "dict") (.str tag) (.the "out") (.the "dict") .none (s, q) = (.ok (), ({ s with text := s.text ++ (60 :: (c.fn tag).1 ++ s.out.flatMap canPair ++ [62]) }, q)) := by
  unfold writeStart
  have h1 : idx (canW c) (.the "dict") (.str tag) (s, q) = (.ok (parsedZ c.fn tag), (s, q)) := by
    show (match s.dict tag with | some v => _ | none => _) = _; rw [hd]
  refine (bind_ok h1).trans ((bind_ok (a := Z.str (c.fn tag).1) (s' := (s, q)) rfl).trans ((bind_ok (a := Z.str (60 :: (c.fn tag).1)) (s' := (s, q)) rfl).trans ?_))
  refine Eq.trans (bind_ok (a := ()) (s' := ({ s with text := s.text ++ 60 :: (c.fn tag).1 }, q)) rfl) ?_
  refine Eq.trans (bind_ok (m := (canW c).truth (.the "out")) (a := !s.out.isEmpty) (s' := ({ s with text := s.text ++ 60 :: (c.fn tag).1 }, q)) rfl) ?_
  cases ho : s.out with
  | nil =>
    rw [ite_eq_right (by simp)]
    refine Eq.trans (bind_ok (m := writeTo (canW c) (.the "write") (.str [62])) (a := ()) (s' := ({ s with out := [], text := s.text ++ 60 :: (c.fn tag).1 ++ [62] }, q)) rfl) ?_
    simp only [List.flatMap_nil, List.append_nil, List.append_assoc]; rw [← ho]; rfl
  | cons a l =>
    rw [ite_eq_left (by simp), ← ho]
    let f : T → Z → Can → T × Can := fun t x s => (match x with | .tup [.str a, .str b] => t ++ canPair (a, b) | _ => t, s)
    have hf : ∀ (l : List (T × T)) (t : T) (s : Can), ((l.map tupZ).foldl (fun p x => f p.1 x p.2) (t, s)) = (t ++ l.flatMap canPair, s) := by
      intro l; induction l with
      | nil => intro t s; simp
      | cons a l ih => intro t s; exact (ih _ _).trans (by simp [tupZ])
    refine (bind_ok (over_st (W := canW c) rfl (l := s.out.map tupZ) f (fun _ _ => True) rfl (by simpa using hn) trivial ?_)).trans ?_
    · intro x hx t s q _; obtain ⟨⟨k, v⟩, _, rfl⟩ := List.mem_map.1 hx
      refine ⟨?_, trivial⟩
      refine (bind_ok (a := (Z.str k, Z.str v)) (s' := (s, q)) rfl).trans ((bind_ok (a := k) (s' := (s, q)) rfl).trans ((bind_ok (attribC_run v (s, q))).trans ((bind_ok (a := v.flatMap (esc1 attribC)) (s' := (s, q)) rfl).trans ?_)))
      show _ = (Except.ok (t ++ canPair (k, v)), (s, q))
      unfold canPair; rw [show cs " " = [32] from rfl, show cs "=\"" = [61, 34] from rfl, show cs "\"" = [34] from rfl]
      simp only [List.cons_append, List.nil_append]; rfl
    · rw [hf, List.nil_append]
      refine Eq.trans (bind_ok (m := writeTo (canW c) (.the "write") (.str (s.out.flatMap canPair))) (a := ()) (s' := ({ s with text := s.text ++ 60 :: (c.fn tag).1 ++ s.out.flatMap canPair }, q)) rfl) ?_
      refine Eq.trans (bind_ok (m := writeTo (canW c) (.the "write") (.str [62])) (a := ()) (s' := ({ s with text := s.text ++ 60 :: (c.fn tag).1 ++ s.out.flatMap canPair ++ [62] }, q)) rfl) ?_
      simp only [List.append_assoc, List.cons_append]; rfl
end
/-- The sorts give a permutation of their input, and `srt` the same for two orders of the same items. -/
def CanIn.Sorts (c : CanIn) : Prop := (∀ l, (c.srt l).Perm l) ∧ (∀ l l', l.Perm l' → c.srt l = c.srt l') ∧ ∀ l, (c.names l).Perm l
/-- For any tag, any attributes `l`, any new namespaces, any function in the place of `_qname`, no `qname_aware_attrs`, no `exclude_attrs` and no text that waits: `_start` writes exactly `canon`, whose attributes are sorted; and it writes the same text when the attributes were added in another order. -/
def CanonLaw : Prop := ∀ (c : CanIn) (tag : T) (new : List (T × T)) (n : Nat) (s : Can), c.Sorts → c.l.length + new.length + 1 < n →
  (∃ s', c14nStartTag (canW c) n (.self, .str tag, .the "attrs", .list (new.map tupZ), none) (s, []) = (.ok (), (s', [])) ∧ s'.text = s.text ++ canon c tag new) ∧
  ∀ l', c.l.Perm l' → ∃ s', c14nStartTag (canW { c with l := l' }) n (.self, .str tag, .the "attrs", .list (new.map tupZ), none) (s, []) = (.ok (), (s', [])) ∧ s'.text = s.text ++ canon c tag new
theorem start_run (c : CanIn) (tag : T) (new : List (T × T)) (n : Nat) (s : Can) (hc : c.Sorts) (hn : c.l.length + new.length + 1 < n) :
    ∃ s', c14nStartTag (canW c) n (.self, .str tag, .the "attrs", .list (new.map tupZ), none) (s, []) = (.ok (), (s', [])) ∧ s'.text = s.text ++ canon c tag new := by
  obtain ⟨h1, h2, h3⟩ := hc
  have hlen := (h1 c.l).length_eq
  have hlen' := (h1 (new.map declPair)).length_eq
  have hnil : c.srt [] = [] := (h1 []).eq_nil
  obtain ⟨d, hp, hd⟩ := parsed_run c tag n (by rw [(h3 _).length_eq]; simp; omega) s []
  have hin (t : T) (ht : t ∈ tag :: c.l.map (·.1)) : d t = some (parsedZ c.fn t) := hd t ((h3 _).mem_iff.2 ht)
  have h4 := decl_run c new n (by omega) hnil { s with dict := d } []
  have h5 := put_attrs c n (by omega) (h1 _) { s with dict := d, out := c.srt (new.map declPair) } [] fun x hx => hin _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hx))
  have h6 := write_run c tag n { s with dict := d, out := c.srt (new.map declPair) ++ (c.srt c.l).map (namePair c.fn) } [] (by simp only [List.length_append, hlen, hlen', List.length_map]; omega) (hin _ List.mem_cons_self)
  have h7 (s : Can) (q) : spaceMode (canW c) .self (.the "attrs") (s, q) = (.ok (), (s, q)) := by
    unfold spaceMode
    refine (bind_ok (a := match c.l.lookup (cs "{http://www.w3.org/XML/1998/namespace}space") with | some v => Z.str v | none => Z.none) (s' := (s, q)) rfl).trans ?_
    cases c.l.lookup (cs "{http://www.w3.org/XML/1998/namespace}space") with
    | none => rfl
    | some v => cases v <;> rfl
  refine ⟨{ s with dict := d, out := [], text := s.text ++ canon c tag new }, ?_, rfl⟩
  unfold c14nStartTag; dsimp only
  refine (bind_ok (a := Z.the "attrs") (s' := (s, [])) rfl).trans ((bind_ok (a := Z.tup [.the "set", .str tag]) (s' := (s, [])) rfl).trans ((bind_ok (a := Z.the "dict") (s' := (s, [])) rfl).trans ?_))
  refine (bind_ok (a := ()) (s' := (s, [])) rfl).trans ((bind_ok (a := Z.none) (s' := (s, [])) rfl).trans ?_)
  refine (bind_ok hp).trans ((bind_ok h4).trans ((bind_ok h5).trans ((bind_ok (h7 _ _)).trans ?_)))
  refine (bind_ok (a := Z.the "write") (s' := (_, [])) rfl).trans ((bind_ok h6).trans ?_)
  rfl
theorem canonLaw_proven : CanonLaw := by
  intro c tag new n s hc hn
  refine ⟨start_run c tag new n s hc hn, fun l' hl => ?_⟩
  obtain ⟨s', h, h'⟩ := start_run { c with l := l' } tag new n s hc (by have := hl.length_eq; dsimp only; omega)
  refine ⟨s', h, h'.trans ?_⟩
  unfold canon; dsimp only; rw [hc.2.1 _ _ hl]
end PyLean.TextLibs.Et
