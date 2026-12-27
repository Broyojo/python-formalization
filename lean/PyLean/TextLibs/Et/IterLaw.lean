import PyLean.TextLibs.Et.LawBase

/-! `iter` gives every element of a tree once, in document order; `itertext` gives its text. -/

namespace PyLean.TextLibs.Et

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Op (over)
open PyLean.TextLibs.Lh (ite_run)
open PyLean.CoreLibs.Cli (raise tryX cs bind_run pure_run)

/-! ### Places -/

/-- The place of an element: which child to take at each level, from the root on. The element there: -/
def N.at : N → List Nat → Option N
  | t, [] => some t
  | t, i :: p => match t.kids[i]? with | some k => k.at p | none => none
/-- `p` comes before `q` in the document: it is an ancestor, or at the first level where they differ it takes an earlier child. -/
def before : List Nat → List Nat → Prop
  | _, [] => False
  | [], _ :: _ => True
  | i :: p, j :: q => i < j ∨ i = j ∧ before p q

/-! ### The run -/

/-- The world of `iter` and `itertext`: `e.iter(tag)` and `e.itertext()` make generators; `yield from` one runs the same body one level deeper, at most `d` levels. The state is the list of all that was yielded. -/
def walkW (n : Nat) : Nat → World (Q (List Z)) Z
  | 0 => base _
  | d + 1 => { base _ with
    call := fun m a => match m, a with
      | "_.iter(_)", [.node t, tag] => give (.gen "iter" t tag)
      | "_.itertext()", [.node t] => give (.gen "itertext" t .none)
      | "yield", [x] => fun s => (.ok .none, (s.1 ++ [x], s.2))
      | "yield from _", [.gen "iter" t tag] => do elemIter (walkW n d) n (.node t, some tag); return .none
      | "yield from _", [.gen "itertext" t _] => do elemItertext (walkW n d) n (.node t); return .none
      | m, a => (base _).call m a }
/-- The elements in document order: an element, and then its children with all that is below each -/
def N.pre : N → List N | .mk a b c d l => .mk a b c d l :: pres l
where pres : List N → List N | [] => [] | x :: r => pre x ++ pres r
theorem pres_eq (l : List N) : N.pre.pres l = l.flatMap N.pre := by induction l with | nil => rfl | cons x r ih => rw [N.pre.pres, ih]; rfl
theorem pre_eq (t : N) : t.pre = t :: t.kids.flatMap N.pre := by cases t; rw [N.pre, pres_eq]; rfl
/-- The tags that a search for `tag` takes: all for None and `*` -/
def wants (tag : Option T) (t : N) : Bool := match tag with | none => true | some x => decide (x = cs "*") || decide (t.tag = x)
def tagZ : Option T → Z | none => .none | some t => .str t
/-- The tag that is passed on: None for `*` -/
def norm (tag : Option T) : Option T := if tag = some (cs "*") then none else tag
theorem wants_norm (tag : Option T) (t : N) : wants (norm tag) t = wants tag t := by
  unfold norm; split
  · next h => subst h; simp [wants]
  · rfl
theorem iter_run (n : Nat) : ∀ (d : Nat) (t : N) (tag : Option T) (s : List Z) (q : List (List Z)), t.size ≤ d → t.size ≤ n →
    elemIter (walkW n d) n (.node t, some (tagZ tag)) (s, q) = (.ok (), (s ++ (t.pre.filter (wants tag)).map .node, q)) := by
  intro d; induction d with
  | zero => intro t _ _ _ h; have := t.size_pos; omega
  | succ d ih =>
    intro t tag s q hd hn
    unfold elemIter; dsimp only
    have h1 : isText (walkW n (d + 1)) (tagZ tag) "*" (s, q) = (.ok (decide (tag = some (cs "*"))), (s, q)) := by
      cases tag with
      | none => rfl
      | some x => show (Except.ok (decide (x = cs "*")), _) = _; simp
    rw [Option.getD_some, bind_ok h1]
    have h2 : (if decide (tag = some (cs "*")) = true then (walkW n (d + 1)).none else tagZ tag) = tagZ (norm tag) := by
      unfold norm; by_cases h : tag = some (cs "*")
      · rw [ite_eq_left (by simpa using h), ite_eq_left h]; rfl
      · rw [ite_eq_right (by simpa using h), ite_eq_right h]
    simp only [h2]
    have hy (s : List Z) (q) : yield_ (walkW n (d + 1)) (.node t) (s, q) = (.ok (), (s ++ [.node t], q)) := rfl
    have hloop (s : List Z) (q) : (do
        let l ← (walkW n (d + 1)).attr "_children" (.node t)
        over (walkW n (d + 1)) n l () fun _ e => do yieldFrom (walkW n (d + 1)) (← (walkW n (d + 1)).call "_.iter(_)" [e, tagZ (norm tag)]) : M (Q (List Z)) Z Unit) (s, q)
        = (.ok (), (s ++ t.kids.flatMap (fun k => (k.pre.filter (wants (norm tag))).map .node), q)) := by
      refine (bind_ok (s' := (s, q)) (a := Z.list (t.kids.map .node)) rfl).trans ?_
      refine over_add (l := t.kids) rfl Z.node rfl _ (by have := t.width_lt; omega) ?_
      intro k hk c q
      have hs := N.kids_lt hk
      refine (bind_ok (s' := (c, q)) (a := Z.gen "iter" k (tagZ (norm tag))) rfl).trans ?_
      have := ih k (norm tag) c q (by omega) (by omega)
      show (do let _ ← (do elemIter (walkW n d) n (.node k, some (tagZ (norm tag))); return Z.none : M (Q (List Z)) Z Z); return () : M (Q (List Z)) Z Unit) (c, q) = _
      exact (bind_ok (a := Z.none) (s' := (c ++ (k.pre.filter (wants (norm tag))).map Z.node, q)) ((bind_ok this).trans rfl)).trans rfl
    have hfin : (t.pre.filter (wants tag)).map Z.node = (if wants (norm tag) t = true then [Z.node t] else []) ++ t.kids.flatMap (fun k => (k.pre.filter (wants (norm tag))).map .node) := by
      rw [pre_eq, List.filter_cons, wants_norm, show wants (norm tag) = wants tag from funext (wants_norm tag)]
      by_cases h : wants tag t = true
      · rw [ite_eq_left h, ite_eq_left h, List.map_cons, List.filter_flatMap, List.map_flatMap]; rfl
      · rw [ite_eq_right h, ite_eq_right h, List.filter_flatMap, List.map_flatMap]; rfl
    rw [hfin, ← List.append_assoc]
    cases ht : norm tag with
    | none =>
      rw [ht] at hloop
      rw [ite_eq_left (show (walkW n (d + 1)).isNone (tagZ none) = true from rfl), ite_eq_left (show wants none t = true from rfl)]
      exact (bind_ok (hy s q)).trans (hloop _ _)
    | some x =>
      rw [ht] at hloop
      have hx : x ≠ cs "*" := by unfold norm at ht; split at ht <;> simp_all
      rw [ite_eq_right (show ¬(walkW n (d + 1)).isNone (tagZ (some x)) = true by simp [walkW, base, tagZ, Z.isNone])]
      have h3 : (walkW n (d + 1)).test "_ == _" [.str t.tag, .str x] (s, q) = (.ok (decide (t.tag = x)), (s, q)) := rfl
      have hw : wants (some x) t = decide (t.tag = x) := by simp [wants, hx]
      rw [hw]
      refine (bind_ok (s' := (s, q)) (a := Z.str t.tag) rfl).trans ((bind_ok h3).trans ?_)
      by_cases h : t.tag = x
      · rw [ite_eq_left (by simpa using h), ite_eq_left (by simpa using h)]; exact (bind_ok (hy s q)).trans (hloop _ _)
      · rw [ite_eq_right (by simpa using h), ite_eq_right (by simpa using h), List.append_nil]; exact hloop _ _

/-! ### The places in order -/

mutual
def N.places : N → List (List Nat) | .mk _ _ _ _ l => [] :: N.placesL 0 l
def N.placesL : Nat → List N → List (List Nat) | _, [] => [] | i, x :: r => x.places.map (i :: ·) ++ N.placesL (i + 1) r
end
theorem placesL_mem : ∀ (l : List N) (i : Nat) (p : List Nat), p ∈ N.placesL i l ↔ ∃ j q k, p = (i + j) :: q ∧ l[j]? = some k ∧ q ∈ k.places
  | [], i, p => by simp [N.placesL]
  | x :: r, i, p => by
    rw [N.placesL, List.mem_append, List.mem_map, placesL_mem r (i + 1) p]
    constructor
    · rintro (⟨q, h, rfl⟩ | ⟨j, q, k, rfl, h, h'⟩)
      · exact ⟨0, q, x, rfl, rfl, h⟩
      · exact ⟨j + 1, q, k, by rw [Nat.add_assoc, Nat.add_comm 1 j], h, h'⟩
    · rintro ⟨j, q, k, rfl, h, h'⟩
      cases j with
      | zero => simp at h; subst h; exact .inl ⟨q, h', rfl⟩
      | succ j => exact .inr ⟨j, q, k, by rw [Nat.add_assoc, Nat.add_comm 1 j], by simpa using h, h'⟩
theorem places_mem : ∀ (p : List Nat) (t : N), p ∈ t.places ↔ (t.at p).isSome = true
  | [], .mk .. => by simp [N.places, N.at]
  | i :: p, .mk _ _ _ _ l => by
    rw [N.places, List.mem_cons, placesL_mem, N.at]
    simp only [N.kids]
    constructor
    · rintro (h | ⟨j, q, k, h, h1, h2⟩)
      · cases h
      · simp only [Nat.zero_add, List.cons.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        rw [h1]; exact (places_mem p k).1 h2
    · intro h
      cases e : l[i]? with
      | none => rw [e] at h; simp at h
      | some k => rw [e] at h; exact .inr ⟨i, p, k, by simp, e, (places_mem p k).2 h⟩
mutual
theorem places_sorted : ∀ t : N, t.places.Pairwise before
  | .mk _ _ _ _ l => by
    rw [N.places, List.pairwise_cons]
    refine ⟨fun p h => ?_, placesL_sorted l 0⟩
    obtain ⟨j, q, k, rfl, _⟩ := (placesL_mem l 0 p).1 h; trivial
theorem placesL_sorted : ∀ (l : List N) (i : Nat), (N.placesL i l).Pairwise before
  | [], _ => by rw [N.placesL]; exact .nil
  | x :: r, i => by
    rw [N.placesL, List.pairwise_append]
    refine ⟨?_, placesL_sorted r (i + 1), ?_⟩
    · rw [List.pairwise_map]; exact (places_sorted x).imp fun h => .inr ⟨rfl, h⟩
    · intro p hp q hq
      obtain ⟨p, _, rfl⟩ := List.mem_map.1 hp
      obtain ⟨j, q, k, rfl, _⟩ := (placesL_mem r (i + 1) q).1 hq
      exact .inl (by omega)
end
mutual
theorem places_pre : ∀ t : N, t.places.filterMap t.at = t.pre
  | .mk a b c d l => by
    rw [N.places, N.pre, List.filterMap_cons]; simp only [N.at]; rw [List.cons.injEq]; refine ⟨rfl, ?_⟩
    have := placesL_pre l 0 (.mk a b c d l) (fun j => by simp [N.kids]); exact this
theorem placesL_pre : ∀ (l : List N) (i : Nat) (t : N), (∀ j, t.kids[i + j]? = l[j]?) → (N.placesL i l).filterMap t.at = N.pre.pres l
  | [], _, _, _ => by rw [N.placesL, N.pre.pres]; rfl
  | x :: r, i, t, h => by
    rw [N.placesL, N.pre.pres, List.filterMap_append, List.filterMap_map, placesL_pre r (i + 1) t (fun j => by have := h (j + 1); rw [Nat.add_assoc, Nat.add_comm 1 j]; simpa using this)]
    congr 1
    rw [← places_pre x]; congr 1; funext p
    have := h 0; simp only [Nat.add_zero, List.getElem?_cons_zero] at this
    simp only [Function.comp, N.at, this]
end

/-! ### The law of iter -/

/-- For any tree and any tag, None and `*` included, `iter` yields the elements at places `l`: exactly the places of the elements with a tag that is wanted, in document order. Two places never come in both orders, so each comes once and `l` is the only such list. The tree has at most `n` and `d` elements: at most `n` passes of a loop, at most `d` calls in one another. -/
def IterLaw : Prop := (∀ p q : List Nat, before p q → ¬before q p) ∧
  ∀ (t : N) (tag : Option T) (n d : Nat), t.size ≤ d → t.size ≤ n → ∃ l : List (List Nat), l.Pairwise before ∧ (∀ p, p ∈ l ↔ ∃ e, t.at p = some e ∧ wants tag e = true) ∧
    elemIter (walkW n d) n (.node t, some (tagZ tag)) ([], []) = (.ok (), ((l.filterMap t.at).map .node, []))
theorem before_asymm : ∀ p q : List Nat, before p q → ¬before q p
  | [], [], h, _ => by simp [before] at h
  | _ :: _, [], h, _ => by simp [before] at h
  | [], _ :: _, _, h => by simp [before] at h
  | i :: p, j :: q, h, h' => by
    rcases h with h | ⟨h, a⟩ <;> rcases h' with h' | ⟨h', b⟩
    · omega
    · omega
    · omega
    · exact before_asymm p q a b
theorem iterLaw_proven : IterLaw := by
  refine ⟨before_asymm, fun t tag n d hd hn => ⟨t.places.filter fun p => match t.at p with | some e => wants tag e | none => false, (places_sorted t).filter _, fun p => ?_, ?_⟩⟩
  · rw [List.mem_filter, places_mem]
    cases t.at p <;> simp
  · rw [iter_run n d t tag [] [] hd hn, ← places_pre t, List.nil_append]
    congr 3
    induction t.places with
    | nil => rfl
    | cons p r ih =>
      rw [List.filterMap_cons, List.filter_cons]
      cases e : t.at p with
      | none => simpa using ih
      | some x =>
        by_cases h : wants tag x = true
        · simp only [h, ite_true, List.filterMap_cons, e, List.filter_cons]; rw [ih]
        · simp only [h, List.filter_cons]; simpa using ih

/-! ### itertext -/

/-- All text in the element, without its own tail -/
def N.content : N → T | .mk _ b _ _ l => b ++ contents l
where contents : List N → T | [] => [] | x :: r => content x ++ x.tail ++ contents r
def N.words : N → List T | .mk _ b _ _ l => (if b = [] then [] else [b]) ++ wordss l
where wordss : List N → List T | [] => [] | x :: r => words x ++ (if x.tail = [] then [] else [x.tail]) ++ wordss r
theorem wordss_eq (l : List N) : N.words.wordss l = l.flatMap fun x => x.words ++ if x.tail = [] then [] else [x.tail] := by induction l with | nil => rfl | cons x r ih => rw [N.words.wordss, ih]; rfl
theorem words_eq (t : N) : t.words = (if t.text = [] then [] else [t.text]) ++ t.kids.flatMap fun x => x.words ++ if x.tail = [] then [] else [x.tail] := by cases t; rw [N.words, wordss_eq]; rfl
theorem yieldTrue_run (n d : Nat) (x : T) (s : List Z) (q) : yieldTrue (walkW n (d + 1)) (.str x) (s, q) = (.ok (), (s ++ (if x = [] then [] else [x]).map .str, q)) := by
  cases x with
  | nil => simp only [ite_true, List.map_nil, List.append_nil]; rfl
  | cons a x => rfl
theorem itertext_run (n : Nat) : ∀ (d : Nat) (t : N) (s : List Z) (q : List (List Z)), t.size ≤ d → t.size ≤ n → elemItertext (walkW n d) n (.node t) (s, q) = (.ok (), (s ++ t.words.map .str, q)) := by
  intro d; induction d with
  | zero => intro t _ _ h; have := t.size_pos; omega
  | succ d ih =>
    intro t s q hd hn
    unfold elemItertext
    refine (bind_ok (s' := (s, q)) (a := Z.str t.tag) rfl).trans ((bind_ok (s' := (s, q)) (a := true) rfl).trans ?_)
    rw [ite_eq_left rfl]
    refine (bind_ok (s' := (s, q)) (a := false) rfl).trans ?_
    dsimp only; rw [ite_eq_right Bool.false_ne_true]
    refine (bind_ok (s' := (s, q)) (a := Z.str t.text) rfl).trans ((bind_ok (yieldTrue_run n d t.text s q)).trans ?_)
    rw [words_eq, List.map_append, ← List.append_assoc, List.map_flatMap]
    refine over_add (l := t.kids) rfl Z.node rfl _ (by have := t.width_lt; omega) ?_
    intro k hk c q
    have hs := N.kids_lt hk
    refine (bind_ok (s' := (c, q)) (a := Z.gen "itertext" k .none) rfl).trans ?_
    have := ih k c q (by omega) (by omega)
    have h1 : yieldFrom (walkW n (d + 1)) (.gen "itertext" k .none) (c, q) = (.ok (), (c ++ k.words.map .str, q)) := by
      show (do let _ ← (do elemItertext (walkW n d) n (.node k); return Z.none : M (Q (List Z)) Z Z); return () : M (Q (List Z)) Z Unit) (c, q) = _
      exact (bind_ok (a := Z.none) (s' := (c ++ k.words.map Z.str, q)) ((bind_ok this).trans rfl)).trans rfl
    refine (bind_ok h1).trans ((bind_ok (s' := (c ++ k.words.map Z.str, q)) (a := Z.str k.tail) rfl).trans ((yieldTrue_run n d k.tail _ q).trans ?_))
    rw [List.map_append, List.append_assoc]
mutual
theorem words_content : ∀ t : N, t.words.flatten = t.content
  | .mk a b c d l => by
    rw [N.words, N.content, List.flatten_append, wordss_content l]; congr 1; split <;> simp_all
theorem wordss_content : ∀ l : List N, (N.words.wordss l).flatten = N.content.contents l
  | [] => rfl
  | x :: r => by
    rw [N.words.wordss, N.content.contents, List.flatten_append, List.flatten_append, words_content x, wordss_content r]; congr 2; split <;> simp_all
end
/-- For any tree `itertext` yields texts, none of them empty, that together are the text of the element, then for each child in turn its own content and its tail; the tail of the element itself is left out. -/
def ItertextLaw : Prop := ∀ (t : N) (n d : Nat), t.size ≤ d → t.size ≤ n → ∃ l : List T, l.flatten = t.content ∧ [] ∉ l ∧ elemItertext (walkW n d) n (.node t) ([], []) = (.ok (), (l.map .str, []))
mutual
theorem words_full : ∀ t : N, [] ∉ t.words
  | .mk a b c d l => by
    rw [N.words, List.mem_append, not_or]; refine ⟨?_, wordss_full l⟩; split
    · simp
    · next h => simpa using h
theorem wordss_full : ∀ l : List N, [] ∉ N.words.wordss l
  | [] => by simp [N.words.wordss]
  | x :: r => by
    rw [N.words.wordss, List.mem_append, List.mem_append, not_or, not_or]; refine ⟨⟨words_full x, ?_⟩, wordss_full r⟩; split
    · simp
    · next h => simpa using h
end
theorem itertextLaw_proven : ItertextLaw := fun t n d hd hn => ⟨t.words, words_content t, words_full t, by rw [itertext_run n d t [] [] hd hn, List.nil_append]⟩
end PyLean.TextLibs.Et
